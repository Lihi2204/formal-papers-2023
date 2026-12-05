module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergei Iakunin, Luis Vega, "Reconnection of
   infinitely thin antiparallel vortices and coherent structures", arXiv:2305.08613,
   https://arxiv.org/abs/2305.08613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import PaperLib.NumericalAnalysis.TimeIntegration.EmbeddedRungeKutta
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2305_08613.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Numerical Stability, Embedded Runge–Kutta Scheme, and Coupled `(X, T)` Evolution

Section 5 of Iakunin and Vega (`arXiv:2305.08613v2`) under standard Lean axioms:
1. **Semi-implicit Klein–Majda scheme & Von Neumann stability**: `semiImplicitStep`, exact and
   `O(δ²)` Fourier linearization via `kmErrorMatrix`, `det = 1`, `charpoly`, eigenvalue stability
   `‖ν‖ ≤ 1 ↔ 0 ≤ λ²ζ² + λζμ ≤ 4`, quadratic resolution, and Nyquist time-step bounds.
2. **Embedded Runge–Kutta & Fehlberg 4(5)**: `rkf45Tableau` (`EmbeddedButcherTableau 6`),
   `printedRkf45Tableau`, explicit slope-form equivalence with
   `ButcherTableau.explicitStagesNonauto` / `explicitStepNonauto` and autonomous `explicitStages` /
   `explicitStep` (`EmbeddedButcherTableau.errorEstimate`), all 8 order-4 Butcher rooted-tree
   conditions, all 17 order-5 Butcher rooted-tree conditions, $\tau^5$ local error estimator on
   `x' = a x`, and counterexample to the 5-column printed truncation.
3. **Coupled `(X, T)` PDE & tangent-modulus derivative**: `(X, T)` form of `∂_t X`, repaired `∂_t T`
   retaining `T₁ = x_{1,s}`, and logarithmic spatial derivative of `‖T(s, t)‖`.

## Source correspondence & errata

* `numerics.tex` (`arXiv:2305.08613v1`), lines 10–136.
* Lines 51–54 (`\label{eq:tau_x_condition}`): outside `|x₀| ≤ r_c`, long-wave modes can have
  `kmStabilityRadicand < 0` (`errata_kmStabilityRadicand_neg_counterexample`), while the upper
  bound `λ²ζ² + λζμ ≤ 4` holds for all `(ω, x₀)` (`kmStability_uniform_of_tau_le`).
* Lines 104, 111: the 5-column `{c|c c c c c}` tabular truncates Fehlberg's 6th weight `6 / 25`
  (`errata_printedRkfWeights5_counterexample`).
* Lines 122–125 (`\label{eq:num_system_T}`): differentiating `x₁ / (x₁² + r_c²)` in `s` yields a
  factor `T₁ = x_{1,s}` omitted in the printed display (`errata_numSystemT_counterexample`).
-/

public section

namespace Papers.arxiv_2305_08613

/-! ### 1. Semi-Implicit Klein–Majda Scheme and Von Neumann Stability -/

section VonNeumannStability

/-- Explicit first-component update `x_n^{(k+1)} = x_n^{(k)} - (τ / h²) (y_{n+1} - 2 y_n + y_{n-1})`
of the semi-implicit Klein–Majda discretization. -/
noncomputable def semiImplicitStepX (τ h : ℝ) (x y : ℤ → ℝ) (n : ℤ) : ℝ :=
  x n - (τ / h ^ 2) * (y (n + 1) - 2 * y n + y (n - 1))

lemma semiImplicitStepX_def (τ h : ℝ) (x y : ℤ → ℝ) (n : ℤ) :
    semiImplicitStepX τ h x y n = x n - (τ / h ^ 2) * (y (n + 1) - 2 * y n + y (n - 1)) := by rfl

/-- Semi-implicit second-component update using `xNext = x^{(k+1)}`. -/
noncomputable def semiImplicitStepY (τ h ε r_c : ℝ) (xNext y : ℤ → ℝ) (n : ℤ) : ℝ :=
  y n + (τ / h ^ 2) * (xNext (n + 1) - 2 * xNext n + xNext (n - 1)) -
    ε * τ * (xNext n / (xNext n ^ 2 + r_c ^ 2))

lemma semiImplicitStepY_def (τ h ε r_c : ℝ) (xNext y : ℤ → ℝ) (n : ℤ) :
    semiImplicitStepY τ h ε r_c xNext y n =
      y n + (τ / h ^ 2) * (xNext (n + 1) - 2 * xNext n + xNext (n - 1)) -
        ε * τ * (xNext n / (xNext n ^ 2 + r_c ^ 2)) := by rfl

/-- One full time step `(x^{(k)}, y^{(k)}) ↦ (x^{(k+1)}, y^{(k+1)})` of the semi-implicit scheme. -/
noncomputable def semiImplicitStep (τ h ε r_c : ℝ) (x y : ℤ → ℝ) : (ℤ → ℝ) × (ℤ → ℝ) :=
  let xNext := semiImplicitStepX τ h x y
  (xNext, semiImplicitStepY τ h ε r_c xNext y)

lemma semiImplicitStep_def (τ h ε r_c : ℝ) (x y : ℤ → ℝ) :
    semiImplicitStep τ h ε r_c x y =
      let xNext := semiImplicitStepX τ h x y
      (xNext, semiImplicitStepY τ h ε r_c xNext y) := by rfl

/-- Parabolic mesh ratio `λ = τ / h²`. -/
noncomputable def kmMeshRatio (τ h : ℝ) : ℝ := τ / h ^ 2

lemma kmMeshRatio_def (τ h : ℝ) : kmMeshRatio τ h = τ / h ^ 2 := by rfl

/-- Linearized antiparallel interaction slope `μ = ε τ (r_c² - x₀²) / (r_c² + x₀²)²`. -/
noncomputable def kmInteractionSlope (ε τ r_c x₀ : ℝ) : ℝ :=
  ε * τ * (r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2

lemma kmInteractionSlope_def (ε τ r_c x₀ : ℝ) :
    kmInteractionSlope ε τ r_c x₀ = ε * τ * (r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2 := by rfl

/-- Discrete negative-Laplacian Fourier symbol `ζ(ω) = 2 (1 - cos ω)`. -/
noncomputable def kmFourierSymbol (ω : ℝ) : ℝ := 2 * (1 - Real.cos ω)

lemma kmFourierSymbol_def (ω : ℝ) : kmFourierSymbol ω = 2 * (1 - Real.cos ω) := by rfl

/-- Nonnegativity `0 ≤ kmFourierSymbol ω` for all `ω : ℝ`. -/
lemma kmFourierSymbol_nonneg (ω : ℝ) : 0 ≤ kmFourierSymbol ω := by
  unfold kmFourierSymbol; linarith [Real.cos_le_one ω]

/-- Upper bound `kmFourierSymbol ω ≤ 4` for all `ω : ℝ`. -/
lemma kmFourierSymbol_le_four (ω : ℝ) : kmFourierSymbol ω ≤ 4 := by
  unfold kmFourierSymbol; linarith [Real.neg_one_le_cos ω]

/-- At `ω = 0`, `kmFourierSymbol 0 = 0`. -/
@[simp] lemma kmFourierSymbol_zero : kmFourierSymbol 0 = 0 := by simp [kmFourierSymbol]

/-- At the Nyquist frequency `ω = π`, `kmFourierSymbol π = 4`. -/
@[simp] lemma kmFourierSymbol_pi : kmFourierSymbol Real.pi = 4 := by
  simp [kmFourierSymbol, Real.cos_pi]; norm_num

/-- Discrete second-difference eigenrelation for cosine modes `cos(ω n)`. -/
theorem cos_secondDiff_eq (ω : ℝ) (n : ℤ) :
    Real.cos (ω * ((n + 1 : ℤ) : ℝ)) - 2 * Real.cos (ω * (n : ℝ)) +
        Real.cos (ω * ((n - 1 : ℤ) : ℝ)) =
      -kmFourierSymbol ω * Real.cos (ω * (n : ℝ)) := by
  push_cast
  rw [mul_add, mul_sub, mul_one, Real.cos_add, Real.cos_sub]
  unfold kmFourierSymbol; ring

/-- Two-by-two Von Neumann error amplification matrix for a single Fourier mode. -/
def kmErrorMatrix (lam mu zeta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 0, 1 => lam * zeta
    | 1, 0 => -(lam * zeta + mu)
    | 1, 1 => 1 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu

lemma kmErrorMatrix_def (lam mu zeta : ℝ) :
    kmErrorMatrix lam mu zeta =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 1
        | 0, 1 => lam * zeta
        | 1, 0 => -(lam * zeta + mu)
        | 1, 1 => 1 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu := by rfl

/-- `(0, 0)` entry of `kmErrorMatrix`. -/
@[simp] lemma kmErrorMatrix_00 (lam mu zeta : ℝ) : kmErrorMatrix lam mu zeta 0 0 = 1 := by rfl

/-- `(0, 1)` entry of `kmErrorMatrix`. -/
@[simp] lemma kmErrorMatrix_01 (lam mu zeta : ℝ) :
    kmErrorMatrix lam mu zeta 0 1 = lam * zeta := by rfl

/-- `(1, 0)` entry of `kmErrorMatrix`. -/
@[simp] lemma kmErrorMatrix_10 (lam mu zeta : ℝ) :
    kmErrorMatrix lam mu zeta 1 0 = -(lam * zeta + mu) := by rfl

/-- `(1, 1)` entry of `kmErrorMatrix`. -/
@[simp] lemma kmErrorMatrix_11 (lam mu zeta : ℝ) :
    kmErrorMatrix lam mu zeta 1 1 = 1 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu := by rfl

/-- Exact Fourier-mode perturbation response of `semiImplicitStepX` around `(x₀, y₀)`. -/
theorem semiImplicitStepX_perturbation_eq (τ h ε r_c x₀ y₀ δ δx δy ω : ℝ) (n : ℤ) :
    semiImplicitStepX τ h (fun m ↦ x₀ + δ * δx * Real.cos (ω * (m : ℝ)))
        (fun m ↦ y₀ + δ * δy * Real.cos (ω * (m : ℝ))) n -
      semiImplicitStepX τ h (fun _ ↦ x₀) (fun _ ↦ y₀) n =
    δ * ((kmErrorMatrix (kmMeshRatio τ h) (kmInteractionSlope ε τ r_c x₀)
      (kmFourierSymbol ω)).mulVec ![δx, δy] 0) * Real.cos (ω * (n : ℝ)) := by
  have hdiff : (y₀ + δ * δy * Real.cos (ω * ((n + 1 : ℤ) : ℝ))) -
      2 * (y₀ + δ * δy * Real.cos (ω * (n : ℝ))) +
      (y₀ + δ * δy * Real.cos (ω * ((n - 1 : ℤ) : ℝ))) =
      -δ * δy * kmFourierSymbol ω * Real.cos (ω * (n : ℝ)) := by
    linear_combination δ * δy * cos_secondDiff_eq ω n
  simp only [semiImplicitStepX, kmMeshRatio, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, kmErrorMatrix_00, kmErrorMatrix_01, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hdiff]; ring

/-- Second-order (`O(δ²)`) Fourier-mode linearization of `semiImplicitStepY` around `(x₀, y₀)`. -/
theorem semiImplicitStepY_perturbation_isBigO (τ h ε r_c x₀ y₀ δx δy ω : ℝ) (n : ℤ)
    (hrc : r_c ^ 2 + x₀ ^ 2 ≠ 0) :
    (fun δ : ℝ ↦
      (semiImplicitStep τ h ε r_c (fun m ↦ x₀ + δ * δx * Real.cos (ω * (m : ℝ)))
          (fun m ↦ y₀ + δ * δy * Real.cos (ω * (m : ℝ)))).2 n -
        (semiImplicitStep τ h ε r_c (fun _ ↦ x₀) (fun _ ↦ y₀)).2 n -
        δ * ((kmErrorMatrix (kmMeshRatio τ h) (kmInteractionSlope ε τ r_c x₀)
          (kmFourierSymbol ω)).mulVec ![δx, δy] 1) * Real.cos (ω * (n : ℝ))) =O[nhds 0]
      (fun δ : ℝ ↦ δ ^ 2) := by
  let S : ℝ := δx + kmMeshRatio τ h * kmFourierSymbol ω * δy
  let A : ℝ := S * Real.cos (ω * (n : ℝ))
  let D₀ : ℝ := r_c ^ 2 + x₀ ^ 2
  let R : ℝ → ℝ := fun δ ↦
    -ε * τ * A ^ 2 * (x₀ ^ 3 - 3 * x₀ * r_c ^ 2 - (r_c ^ 2 - x₀ ^ 2) * (δ * A)) /
      (((x₀ + δ * A) ^ 2 + r_c ^ 2) * D₀ ^ 2)
  have hD₀_pos : (x₀ + 0 * A) ^ 2 + r_c ^ 2 ≠ 0 := by rw [zero_mul, add_zero, add_comm]; exact hrc
  have hR_cont : ContinuousAt R 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero hD₀_pos (pow_ne_zero 2 hrc))
  have hd_cont : ContinuousAt (fun δ : ℝ ↦ (x₀ + δ * A) ^ 2 + r_c ^ 2) 0 := by fun_prop
  have hev : ∀ᶠ δ : ℝ in nhds 0,
      (semiImplicitStep τ h ε r_c (fun m ↦ x₀ + δ * δx * Real.cos (ω * (m : ℝ)))
          (fun m ↦ y₀ + δ * δy * Real.cos (ω * (m : ℝ)))).2 n -
        (semiImplicitStep τ h ε r_c (fun _ ↦ x₀) (fun _ ↦ y₀)).2 n -
        δ * ((kmErrorMatrix (kmMeshRatio τ h) (kmInteractionSlope ε τ r_c x₀)
          (kmFourierSymbol ω)).mulVec ![δx, δy] 1) * Real.cos (ω * (n : ℝ)) = δ ^ 2 * R δ := by
    filter_upwards [hd_cont.eventually_ne hD₀_pos] with δ hδ_ne
    let xP : ℤ → ℝ := fun k ↦ x₀ + δ * δx * Real.cos (ω * (k : ℝ))
    let yP : ℤ → ℝ := fun k ↦ y₀ + δ * δy * Real.cos (ω * (k : ℝ))
    have hx_step : ∀ m : ℤ, semiImplicitStepX τ h xP yP m = x₀ + δ * S * Real.cos (ω * (m : ℝ)) :=
      fun m ↦ by
        have hm := semiImplicitStepX_perturbation_eq τ h ε r_c x₀ y₀ δ δx δy ω m
        have hb : semiImplicitStepX τ h (fun _ ↦ x₀) (fun _ ↦ y₀) m = x₀ := by
          dsimp only [semiImplicitStepX]; ring
        dsimp only [xP, yP]; rw [hb, sub_eq_iff_eq_add] at hm; rw [hm]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, kmErrorMatrix_00,
          kmErrorMatrix_01, Matrix.cons_val_zero, Matrix.cons_val_one, S]
        ring
    have hx_diff : semiImplicitStepX τ h xP yP (n + 1) - 2 * semiImplicitStepX τ h xP yP n +
        semiImplicitStepX τ h xP yP (n - 1) =
          -δ * S * kmFourierSymbol ω * Real.cos (ω * (n : ℝ)) := by
      rw [hx_step (n + 1), hx_step n, hx_step (n - 1)]
      linear_combination δ * S * cos_secondDiff_eq ω n
    have hy_base : (semiImplicitStep τ h ε r_c (fun _ ↦ x₀) (fun _ ↦ y₀)).2 n =
        y₀ - ε * τ * (x₀ / D₀) := by
      have hb : semiImplicitStepX τ h (fun _ ↦ x₀) (fun _ ↦ y₀) = fun _ ↦ x₀ := by
        ext; dsimp only [semiImplicitStepX]; ring
      dsimp only [semiImplicitStep, semiImplicitStepY, D₀]
      rw [hb]; ring
    have hx_n : semiImplicitStepX τ h xP yP n = x₀ + δ * A := by
      rw [hx_step n]; dsimp only [A]; ring
    change semiImplicitStepY τ h ε r_c (semiImplicitStepX τ h xP yP) yP n - _ - _ = _
    rw [hy_base, semiImplicitStepY, hx_diff, hx_n]
    simp only [yP, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, kmErrorMatrix_10,
      kmErrorMatrix_11, Matrix.cons_val_zero, Matrix.cons_val_one, kmInteractionSlope]
    rw [show τ / h ^ 2 = kmMeshRatio τ h from rfl, show r_c ^ 2 + x₀ ^ 2 = D₀ from rfl]
    have hD₀_ne : D₀ ≠ 0 := hrc
    dsimp only [R]
    field_simp [hδ_ne, hD₀_ne]
    dsimp only [D₀, A, S]; ring
  have hbig : (fun δ : ℝ ↦ δ ^ 2 * R δ) =O[nhds 0] (fun δ : ℝ ↦ δ ^ 2 * (1 : ℝ)) :=
    (Asymptotics.isBigO_refl (fun δ : ℝ ↦ δ ^ 2) (nhds 0)).mul (hR_cont.isBigO (F := ℝ))
  simpa only [mul_one] using (Asymptotics.isBigO_congr hev Filter.EventuallyEq.rfl).mpr hbig

/-- The amplification matrix `kmErrorMatrix lam mu zeta` has determinant `1`. -/
@[simp]
theorem det_kmErrorMatrix (lam mu zeta : ℝ) : (kmErrorMatrix lam mu zeta).det = 1 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- Trace of `kmErrorMatrix lam mu zeta`. -/
@[simp]
theorem trace_kmErrorMatrix (lam mu zeta : ℝ) :
    (kmErrorMatrix lam mu zeta).trace = 2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu := by
  simp [Matrix.trace, Fin.sum_univ_two]; ring

/-- Characteristic polynomial `ν² - (2 - λ² ζ² - λ ζ μ) ν + 1` of `kmErrorMatrix`. -/
theorem charpoly_kmErrorMatrix (lam mu zeta : ℝ) :
    (kmErrorMatrix lam mu zeta).charpoly =
      Polynomial.X ^ 2 - Polynomial.C (2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu) * Polynomial.X +
        1 := by
  rw [Matrix.charpoly_fin_two, trace_kmErrorMatrix, det_kmErrorMatrix, map_one]

private lemma hasEigenvalue_kmErrorMatrix_iff (lam mu zeta : ℝ) (ν : ℂ) :
    Module.End.HasEigenvalue (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) ν ↔
      ν ^ 2 - ((2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu : ℝ) : ℂ) * ν + 1 = 0 := by
  have hmap : (kmErrorMatrix lam mu zeta).map Complex.ofReal =
      (kmErrorMatrix lam mu zeta).map (algebraMap ℝ ℂ) := rfl
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin', hmap,
    Matrix.charpoly_map, charpoly_kmErrorMatrix]
  simp [Polynomial.IsRoot, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]

private lemma quad_complex_factor {T d : ℝ} (hd : d ^ 2 = 4 - T ^ 2) (ν : ℂ) :
    (ν - ⟨T / 2, d / 2⟩) * (ν - ⟨T / 2, -d / 2⟩) = ν ^ 2 - (T : ℂ) * ν + 1 := by
  apply Complex.ext
  · simp [pow_two]; linear_combination hd / 4
  · simp [pow_two]; ring

/-- **Von Neumann stability criterion**: every complex eigenvalue `ν` of `kmErrorMatrix lam mu zeta`
satisfies `‖ν‖ ≤ 1` if and only if `0 ≤ λ² ζ² + λ ζ μ ≤ 4`. -/
theorem kmErrorMatrix_eigenvalues_le_one_iff (lam mu zeta : ℝ) :
    (∀ ν : ℂ, Module.End.HasEigenvalue
        (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) ν → ‖ν‖ ≤ 1) ↔
      0 ≤ lam ^ 2 * zeta ^ 2 + lam * zeta * mu ∧ lam ^ 2 * zeta ^ 2 + lam * zeta * mu ≤ 4 := by
  set T : ℝ := 2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu
  constructor
  · intro hall
    by_contra hnot
    have hT2 : 4 < T ^ 2 := by
      rcases not_and_or.mp hnot with h1 | h2 <;> { push Not at *; nlinarith }
    let r : ℝ := Real.sqrt (T ^ 2 - 4)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
    have hr_sq : r ^ 2 = T ^ 2 - 4 := Real.sq_sqrt (by linarith)
    let sgn : ℝ := if 0 ≤ T then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    let ν₀ : ℝ := (T + sgn * r) / 2
    have hroot : ((ν₀ : ℂ)) ^ 2 - (T : ℂ) * (ν₀ : ℂ) + 1 = 0 := by
      exact_mod_cast (by
        dsimp only [ν₀]
        linear_combination (r ^ 2 * hsgn_sq + hr_sq) / 4 : ν₀ ^ 2 - T * ν₀ + 1 = 0)
    have heig : Module.End.HasEigenvalue
        (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) (ν₀ : ℂ) :=
      (hasEigenvalue_kmErrorMatrix_iff lam mu zeta (ν₀ : ℂ)).mpr hroot
    have hle := hall (ν₀ : ℂ) heig
    rw [Complex.norm_real, Real.norm_eq_abs] at hle
    have habs : 1 < |ν₀| := by
      dsimp only [ν₀, sgn]; split_ifs with hT0
      · have : 2 < T := by nlinarith
        rw [abs_of_pos (by linarith)]; linarith
      · have : T < -2 := by nlinarith
        rw [abs_of_neg (by linarith)]; linarith
    linarith
  · rintro ⟨hS0, hS4⟩ ν hν
    rw [hasEigenvalue_kmErrorMatrix_iff] at hν
    have hT2 : T ^ 2 ≤ 4 := by nlinarith
    let d : ℝ := Real.sqrt (4 - T ^ 2)
    have hd_sq : d ^ 2 = 4 - T ^ 2 := Real.sq_sqrt (by linarith)
    rw [← quad_complex_factor hd_sq ν] at hν
    have hnsq : ∀ b : ℝ, b ^ 2 = d ^ 2 → ‖(⟨T / 2, b / 2⟩ : ℂ)‖ ≤ 1 := fun b hb ↦ by
      have hsq : ‖(⟨T / 2, b / 2⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; linear_combination (hb.trans hd_sq) / 4
      nlinarith [norm_nonneg (⟨T / 2, b / 2⟩ : ℂ)]
    rcases mul_eq_zero.mp hν with h1 | h2
    · rw [sub_eq_zero.mp h1]; exact hnsq d rfl
    · rw [sub_eq_zero.mp h2]; exact hnsq (-d) (neg_sq d)

/-- Strict non-real unit-modulus eigenvalues occur if and only if `0 < λ² ζ² + λ ζ μ < 4`. -/
theorem kmErrorMatrix_eigenvalues_nonreal_unit_iff (lam mu zeta : ℝ) :
    ((∃ ν : ℂ, Module.End.HasEigenvalue
          (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) ν ∧ ν.im ≠ 0) ∧
      ∀ ν : ℂ, Module.End.HasEigenvalue
          (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) ν →
        ν.im ≠ 0 ∧ ‖ν‖ = 1) ↔
      0 < lam ^ 2 * zeta ^ 2 + lam * zeta * mu ∧ lam ^ 2 * zeta ^ 2 + lam * zeta * mu < 4 := by
  set T : ℝ := 2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu
  constructor
  · rintro ⟨_, hall⟩
    have hle := (kmErrorMatrix_eigenvalues_le_one_iff lam mu zeta).mp fun ν hν ↦ (hall ν hν).2.le
    refine ⟨lt_of_le_of_ne hle.1 fun h0 ↦ ?_, lt_of_le_of_ne hle.2 fun h4 ↦ ?_⟩
    · have h1 : Module.End.HasEigenvalue
          (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) 1 := by
        rw [hasEigenvalue_kmErrorMatrix_iff,
          show 2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu = 2 by linarith]
        norm_num
      exact (hall 1 h1).1 Complex.one_im
    · have hm1 : Module.End.HasEigenvalue
          (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) (-1) := by
        rw [hasEigenvalue_kmErrorMatrix_iff,
          show 2 - lam ^ 2 * zeta ^ 2 - lam * zeta * mu = -2 by linarith]
        norm_num
      exact (hall (-1) hm1).1 (by simp)
  · rintro ⟨hS0, hS4⟩
    have hT2 : T ^ 2 < 4 := by nlinarith
    let d : ℝ := Real.sqrt (4 - T ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd_sq : d ^ 2 = 4 - T ^ 2 := Real.sq_sqrt (by linarith)
    have hr₁_eig : Module.End.HasEigenvalue
        (Matrix.toLin' ((kmErrorMatrix lam mu zeta).map Complex.ofReal)) ⟨T / 2, d / 2⟩ := by
      rw [hasEigenvalue_kmErrorMatrix_iff, ← quad_complex_factor hd_sq, sub_self, zero_mul]
    refine ⟨⟨⟨T / 2, d / 2⟩, hr₁_eig, by simp; linarith⟩, fun ν hν ↦ ?_⟩
    rw [hasEigenvalue_kmErrorMatrix_iff, ← quad_complex_factor hd_sq ν] at hν
    have hnorm : ∀ b : ℝ, b ^ 2 = d ^ 2 → ‖(⟨T / 2, b / 2⟩ : ℂ)‖ = 1 := fun b hb ↦ by
      have hsq : ‖(⟨T / 2, b / 2⟩ : ℂ)‖ ^ 2 = 1 ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_mk]; linear_combination (hb.trans hd_sq) / 4
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rcases mul_eq_zero.mp hν with h1 | h2
    · rw [sub_eq_zero.mp h1]; exact ⟨by simp; linarith, hnorm d rfl⟩
    · rw [sub_eq_zero.mp h2]; exact ⟨by simp; linarith, hnorm (-d) (neg_sq d)⟩

private lemma kmUpper_factor {lam mu zeta : ℝ} (hlam : 0 ≤ lam) (hzeta : 0 ≤ zeta) :
    0 < lam * zeta + (mu + Real.sqrt (mu ^ 2 + 16)) / 2 ∧
      lam ^ 2 * zeta ^ 2 + lam * zeta * mu - 4 =
        (lam * zeta - (-mu + Real.sqrt (mu ^ 2 + 16)) / 2) *
          (lam * zeta + (mu + Real.sqrt (mu ^ 2 + 16)) / 2) := by
  have hu_nn : 0 ≤ lam * zeta := mul_nonneg hlam hzeta
  have hsq : Real.sqrt (mu ^ 2 + 16) ^ 2 = mu ^ 2 + 16 := Real.sq_sqrt (by positivity)
  have habs : |mu| < Real.sqrt (mu ^ 2 + 16) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg mu) (by linarith)
  exact ⟨by linarith [neg_le_abs mu], by linear_combination hsq / 4⟩

/-- Strict quadratic upper-bound resolution `λ² ζ² + λ ζ μ < 4 ↔ λ ζ < (-μ + √(μ² + 16)) / 2`. -/
theorem kmUpperCondition_lt_iff {lam mu zeta : ℝ} (hlam : 0 ≤ lam) (hzeta : 0 ≤ zeta) :
    lam ^ 2 * zeta ^ 2 + lam * zeta * mu < 4 ↔
      lam * zeta < (-mu + Real.sqrt (mu ^ 2 + 16)) / 2 := by
  obtain ⟨hpos, hid⟩ := kmUpper_factor (mu := mu) hlam hzeta
  constructor <;> intro h
  · nlinarith
  · linarith [mul_neg_of_neg_of_pos
      (by linarith : lam * zeta - (-mu + Real.sqrt (mu ^ 2 + 16)) / 2 < 0) hpos]

/-- Non-strict quadratic upper-bound resolution
`λ² ζ² + λ ζ μ ≤ 4 ↔ λ ζ ≤ (-μ + √(μ² + 16)) / 2`. -/
theorem kmUpperCondition_le_iff {lam mu zeta : ℝ} (hlam : 0 ≤ lam) (hzeta : 0 ≤ zeta) :
    lam ^ 2 * zeta ^ 2 + lam * zeta * mu ≤ 4 ↔
      lam * zeta ≤ (-mu + Real.sqrt (mu ^ 2 + 16)) / 2 := by
  obtain ⟨hpos, hid⟩ := kmUpper_factor (mu := mu) hlam hzeta
  constructor <;> intro h
  · nlinarith
  · linarith [mul_nonpos_of_nonpos_of_nonneg
      (by linarith : lam * zeta - (-mu + Real.sqrt (mu ^ 2 + 16)) / 2 ≤ 0) hpos.le]

/-- Radicand `ζ(ω)² + ε h² ζ(ω) (r_c² - x₀²) / (r_c² + x₀²)²` governing mode-by-mode stability. -/
noncomputable def kmStabilityRadicand (ε h r_c ω x₀ : ℝ) : ℝ :=
  kmFourierSymbol ω ^ 2 +
    ε * h ^ 2 * kmFourierSymbol ω * ((r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2)

lemma kmStabilityRadicand_def (ε h r_c ω x₀ : ℝ) :
    kmStabilityRadicand ε h r_c ω x₀ =
      kmFourierSymbol ω ^ 2 +
        ε * h ^ 2 * kmFourierSymbol ω * ((r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2) := by rfl

/-- Exact scaling `λ² ζ² + λ ζ μ = (τ² / h⁴) * kmStabilityRadicand ε h r_c ω x₀` for `h ≠ 0`. -/
theorem kmQuadraticExpr_eq_radicand {ε τ h r_c ω x₀ : ℝ} (hh : h ≠ 0) :
    kmMeshRatio τ h ^ 2 * kmFourierSymbol ω ^ 2 +
        kmMeshRatio τ h * kmFourierSymbol ω * kmInteractionSlope ε τ r_c x₀ =
      (τ ^ 2 / h ^ 4) * kmStabilityRadicand ε h r_c ω x₀ := by
  unfold kmMeshRatio kmInteractionSlope kmStabilityRadicand; field_simp [hh]

/-- Mode-by-mode step-size equivalence when `0 < kmStabilityRadicand ε h r_c ω x₀`. -/
theorem kmStability_tau_x_iff {ε τ h r_c ω x₀ : ℝ}
    (hh : 0 < h) (hτ : 0 ≤ τ) (hrad : 0 < kmStabilityRadicand ε h r_c ω x₀) :
    (0 ≤ kmMeshRatio τ h ^ 2 * kmFourierSymbol ω ^ 2 +
          kmMeshRatio τ h * kmFourierSymbol ω * kmInteractionSlope ε τ r_c x₀ ∧
        kmMeshRatio τ h ^ 2 * kmFourierSymbol ω ^ 2 +
          kmMeshRatio τ h * kmFourierSymbol ω * kmInteractionSlope ε τ r_c x₀ ≤ 4) ↔
      τ ≤ 2 * h ^ 2 / Real.sqrt (kmStabilityRadicand ε h r_c ω x₀) := by
  rw [kmQuadraticExpr_eq_radicand hh.ne']
  have hsq_pos : 0 < Real.sqrt (kmStabilityRadicand ε h r_c ω x₀) := Real.sqrt_pos.mpr hrad
  have hnn : 0 ≤ (τ ^ 2 / h ^ 4) * kmStabilityRadicand ε h r_c ω x₀ := by positivity
  rw [and_iff_right hnn, le_div_iff₀ hsq_pos]
  constructor <;> intro hcond
  · have hsq_le : (τ * Real.sqrt (kmStabilityRadicand ε h r_c ω x₀)) ^ 2 ≤ (2 * h ^ 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hrad.le]
      have h1 := (div_mul_eq_mul_div (τ ^ 2) (h ^ 4) _).symm.trans_le hcond
      rw [div_le_iff₀ (pow_pos hh 4)] at h1; linarith
    have h2 := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h2
  · have hsq_le := pow_le_pow_left₀ (by positivity) hcond 2
    rw [mul_pow, Real.sq_sqrt hrad.le] at hsq_le
    rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hh 4)]; linarith

/-- Inside the core `|x₀| ≤ r_c`, every nontrivial Fourier mode has `0 < kmStabilityRadicand`. -/
theorem kmStabilityRadicand_pos_of_abs_le {ε h r_c ω x₀ : ℝ}
    (hε : 0 ≤ ε) (hrc : 0 < r_c) (hx₀ : |x₀| ≤ r_c) (hζ : kmFourierSymbol ω ≠ 0) :
    0 < kmStabilityRadicand ε h r_c ω x₀ := by
  have hζ_pos : 0 < kmFourierSymbol ω := lt_of_le_of_ne (kmFourierSymbol_nonneg ω) (Ne.symm hζ)
  have hx_sq : x₀ ^ 2 ≤ r_c ^ 2 := by
    rw [← sq_abs x₀, ← sq_abs r_c, abs_of_pos hrc]; exact pow_le_pow_left₀ (abs_nonneg x₀) hx₀ 2
  have hnum : 0 ≤ r_c ^ 2 - x₀ ^ 2 := sub_nonneg.mpr hx_sq
  unfold kmStabilityRadicand; exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hζ_pos) (by positivity)

/-- **Domain counterexample outside `|x₀| ≤ r_c`**: at `ε = 1, h = 2, r_c = 1, x₀ = 2`, and
`ω = arccos(9 / 10)`, `kmStabilityRadicand = -7 / 125 < 0` and every `τ > 0` yields an eigenvalue
`ν : ℂ` with `1 < ‖ν‖`. -/
theorem errata_kmStabilityRadicand_neg_counterexample :
    kmStabilityRadicand 1 2 1 (Real.arccos (9 / 10)) 2 = -7 / 125 ∧
    kmStabilityRadicand 1 2 1 (Real.arccos (9 / 10)) 2 < 0 ∧
    ∀ τ : ℝ, 0 < τ → ∃ ν : ℂ,
      Module.End.HasEigenvalue (Matrix.toLin' ((kmErrorMatrix (kmMeshRatio τ 2)
        (kmInteractionSlope 1 τ 1 2) (kmFourierSymbol (Real.arccos (9 / 10)))).map
          Complex.ofReal)) ν ∧ 1 < ‖ν‖ := by
  have hcos : Real.cos (Real.arccos (9 / 10 : ℝ)) = 9 / 10 :=
    Real.cos_arccos (by norm_num) (by norm_num)
  have hrad : kmStabilityRadicand 1 2 1 (Real.arccos (9 / 10)) 2 = -7 / 125 := by
    unfold kmStabilityRadicand kmFourierSymbol; rw [hcos]; norm_num
  refine ⟨hrad, by rw [hrad]; norm_num, fun τ hτ ↦ ?_⟩
  by_contra hno; push Not at hno
  have hcond := (kmErrorMatrix_eigenvalues_le_one_iff _ _ _).mp hno
  rw [kmQuadraticExpr_eq_radicand two_ne_zero, hrad] at hcond
  linarith [hcond.1, mul_neg_of_pos_of_neg (by positivity : 0 < τ ^ 2 / 2 ^ 4)
    (by norm_num : (-7 / 125 : ℝ) < 0)]

/-- **Nyquist stability criterion at `x₀ = 0`**: at `(ω, x₀) = (π, 0)`, Von Neumann stability holds
if and only if `τ ≤ h² / √(4 + ε (h² / r_c²))`. -/
theorem kmStability_nyquist_zero_iff {ε τ h r_c : ℝ}
    (hε : 0 ≤ ε) (hh : 0 < h) (hrc : 0 < r_c) (hτ : 0 ≤ τ) :
    (∀ ν : ℂ, Module.End.HasEigenvalue (Matrix.toLin'
        ((kmErrorMatrix (kmMeshRatio τ h) (kmInteractionSlope ε τ r_c 0)
          (kmFourierSymbol Real.pi)).map Complex.ofReal)) ν → ‖ν‖ ≤ 1) ↔
      τ ≤ h ^ 2 / Real.sqrt (4 + ε * (h ^ 2 / r_c ^ 2)) := by
  have hrad_eq : kmStabilityRadicand ε h r_c Real.pi 0 = 4 * (4 + ε * (h ^ 2 / r_c ^ 2)) := by
    unfold kmStabilityRadicand; rw [kmFourierSymbol_pi]; field_simp [hrc.ne']; ring
  have hrad_pos : 0 < kmStabilityRadicand ε h r_c Real.pi 0 := by rw [hrad_eq]; positivity
  have hsqrt4 : Real.sqrt 4 = 2 :=
    (sq_eq_sq₀ (Real.sqrt_nonneg 4) zero_le_two).mp (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
  rw [kmErrorMatrix_eigenvalues_le_one_iff, kmStability_tau_x_iff hh hτ hrad_pos, hrad_eq,
    Real.sqrt_mul (by norm_num), hsqrt4, mul_div_mul_left (h ^ 2) _ two_ne_zero]

/-- **Uniform upper stability and core Von Neumann stability** under
`τ ≤ h² / √(4 + ε (h² / r_c²))`. -/
theorem kmStability_uniform_of_tau_le {ε τ h r_c : ℝ}
    (hε : 0 ≤ ε) (hh : 0 < h) (hrc : 0 < r_c) (hτ : 0 ≤ τ)
    (hstep : τ ≤ h ^ 2 / Real.sqrt (4 + ε * (h ^ 2 / r_c ^ 2))) :
    (∀ ω x₀ : ℝ, kmMeshRatio τ h ^ 2 * kmFourierSymbol ω ^ 2 +
        kmMeshRatio τ h * kmFourierSymbol ω * kmInteractionSlope ε τ r_c x₀ ≤ 4) ∧
    (∀ ω x₀ : ℝ, |x₀| ≤ r_c → ∀ ν : ℂ, Module.End.HasEigenvalue (Matrix.toLin'
        ((kmErrorMatrix (kmMeshRatio τ h) (kmInteractionSlope ε τ r_c x₀)
          (kmFourierSymbol ω)).map Complex.ofReal)) ν → ‖ν‖ ≤ 1) := by
  have hden_pos : 0 < 4 + ε * (h ^ 2 / r_c ^ 2) := by positivity
  have hτ_sq : τ ^ 2 / h ^ 4 ≤ (4 + ε * (h ^ 2 / r_c ^ 2))⁻¹ := by
    have hsq := pow_le_pow_left₀ hτ hstep 2
    rw [div_pow, Real.sq_sqrt hden_pos.le, ← pow_mul] at hsq
    rw [div_le_iff₀ (pow_pos hh 4), inv_mul_eq_div]; exact hsq
  have hrad_le : ∀ ω x₀ : ℝ, kmStabilityRadicand ε h r_c ω x₀ ≤ 4 * (4 + ε * (h ^ 2 / r_c ^ 2)) :=
    fun ω x₀ ↦ by
      have hζ0 := kmFourierSymbol_nonneg ω; have hζ4 := kmFourierSymbol_le_four ω
      have hfrac : (r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2 ≤ 1 / r_c ^ 2 := by
        rw [div_le_div_iff₀ (pow_pos (by positivity : 0 < r_c ^ 2 + x₀ ^ 2) 2) (sq_pos_of_pos hrc)]
        nlinarith [sq_nonneg x₀, sq_nonneg r_c]
      have ht2 : ε * h ^ 2 * kmFourierSymbol ω * ((r_c ^ 2 - x₀ ^ 2) / (r_c ^ 2 + x₀ ^ 2) ^ 2) ≤
          ε * h ^ 2 * 4 * (1 / r_c ^ 2) :=
        (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hζ4 (by positivity))
            (by positivity))
      unfold kmStabilityRadicand
      linarith [show kmFourierSymbol ω ^ 2 ≤ 16 by nlinarith,
        show 16 + ε * h ^ 2 * 4 * (1 / r_c ^ 2) = 4 * (4 + ε * (h ^ 2 / r_c ^ 2)) by ring]
  have hupper : ∀ ω x₀ : ℝ, kmMeshRatio τ h ^ 2 * kmFourierSymbol ω ^ 2 +
      kmMeshRatio τ h * kmFourierSymbol ω * kmInteractionSlope ε τ r_c x₀ ≤ 4 := fun ω x₀ ↦ by
    rw [kmQuadraticExpr_eq_radicand hh.ne']
    by_cases hr0 : kmStabilityRadicand ε h r_c ω x₀ ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hr0).trans (by norm_num)
    · push Not at hr0
      exact (mul_le_mul hτ_sq (hrad_le ω x₀) hr0.le (by positivity)).trans_eq
        (by field_simp [hden_pos.ne'])
  refine ⟨hupper, fun ω x₀ hx₀ ↦ (kmErrorMatrix_eigenvalues_le_one_iff _ _ _).mpr ⟨?_, hupper ω x₀⟩⟩
  rw [kmQuadraticExpr_eq_radicand hh.ne']
  by_cases hζ : kmFourierSymbol ω = 0
  · simp [kmStabilityRadicand, hζ]
  · exact mul_nonneg (by positivity) (kmStabilityRadicand_pos_of_abs_le hε hrc hx₀ hζ).le

end VonNeumannStability

/-! ### 2. Explicit Embedded Runge–Kutta and Fehlberg 4(5) Scheme -/

section EmbeddedRungeKutta

/-- Canonical 6-stage Runge–Kutta–Fehlberg 4(5) embedded Butcher tableau
(`numerics.tex`, lines 104–112, with the complete 6th 5th-order weight `6 / 25`). -/
@[expose] noncomputable def rkf45Tableau : EmbeddedButcherTableau 6 where
  matrix := Matrix.of fun i j : Fin 6 ↦
    match i.1, j.1 with
    | 1, 0 => 2 / 9
    | 2, 0 => 1 / 12
    | 2, 1 => 1 / 4
    | 3, 0 => 69 / 128
    | 3, 1 => -243 / 128
    | 3, 2 => 135 / 64
    | 4, 0 => -17 / 12
    | 4, 1 => 27 / 4
    | 4, 2 => -27 / 5
    | 4, 3 => 16 / 15
    | 5, 0 => 65 / 432
    | 5, 1 => -5 / 16
    | 5, 2 => 13 / 16
    | 5, 3 => 4 / 27
    | 5, 4 => 5 / 144
    | _, _ => 0
  weights := ![1 / 9, 0, 9 / 20, 16 / 45, 1 / 12, 0]
  nodes := ![0, 2 / 9, 1 / 3, 3 / 4, 1, 5 / 6]
  embeddedWeights := ![47 / 450, 0, 12 / 25, 32 / 225, 1 / 30, 6 / 25]

/-- Printed 5-column truncated Fehlberg tableau from `numerics.tex` lines 104–112
(`embeddedWeights 5 = 0`). -/
@[expose] noncomputable def printedRkf45Tableau : EmbeddedButcherTableau 6 where
  toButcherTableau := rkf45Tableau.toButcherTableau
  embeddedWeights := ![47 / 450, 0, 12 / 25, 32 / 225, 1 / 30, 0]

private lemma rkf45Matrix_1_0 : rkf45Tableau.matrix 1 0 = 2 / 9 := rfl
private lemma rkf45Matrix_2_0 : rkf45Tableau.matrix 2 0 = 1 / 12 := rfl
private lemma rkf45Matrix_2_1 : rkf45Tableau.matrix 2 1 = 1 / 4 := rfl
private lemma rkf45Matrix_3_0 : rkf45Tableau.matrix 3 0 = 69 / 128 := rfl
private lemma rkf45Matrix_3_1 : rkf45Tableau.matrix 3 1 = -243 / 128 := rfl
private lemma rkf45Matrix_3_2 : rkf45Tableau.matrix 3 2 = 135 / 64 := rfl
private lemma rkf45Matrix_4_0 : rkf45Tableau.matrix 4 0 = -17 / 12 := rfl
private lemma rkf45Matrix_4_1 : rkf45Tableau.matrix 4 1 = 27 / 4 := rfl
private lemma rkf45Matrix_4_2 : rkf45Tableau.matrix 4 2 = -27 / 5 := rfl
private lemma rkf45Matrix_4_3 : rkf45Tableau.matrix 4 3 = 16 / 15 := rfl
private lemma rkf45Matrix_5_0 : rkf45Tableau.matrix 5 0 = 65 / 432 := rfl
private lemma rkf45Matrix_5_1 : rkf45Tableau.matrix 5 1 = -5 / 16 := rfl
private lemma rkf45Matrix_5_2 : rkf45Tableau.matrix 5 2 = 13 / 16 := rfl
private lemma rkf45Matrix_5_3 : rkf45Tableau.matrix 5 3 = 4 / 27 := rfl
private lemma rkf45Matrix_5_4 : rkf45Tableau.matrix 5 4 = 5 / 144 := rfl
private lemma rkf45Matrix_zero_of_le {i j : Fin 6} (hij : i ≤ j) : rkf45Tableau.matrix i j = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl

private lemma rkf45_w0 : rkf45Tableau.weights 0 = 1 / 9 := rfl
private lemma rkf45_w1 : rkf45Tableau.weights 1 = 0 := rfl
private lemma rkf45_w2 : rkf45Tableau.weights 2 = 9 / 20 := rfl
private lemma rkf45_w3 : rkf45Tableau.weights 3 = 16 / 45 := rfl
private lemma rkf45_w4 : rkf45Tableau.weights 4 = 1 / 12 := rfl
private lemma rkf45_w5 : rkf45Tableau.weights 5 = 0 := rfl

private lemma rkf45_c0 : rkf45Tableau.nodes 0 = 0 := rfl
private lemma rkf45_c1 : rkf45Tableau.nodes 1 = 2 / 9 := rfl
private lemma rkf45_c2 : rkf45Tableau.nodes 2 = 1 / 3 := rfl
private lemma rkf45_c3 : rkf45Tableau.nodes 3 = 3 / 4 := rfl
private lemma rkf45_c4 : rkf45Tableau.nodes 4 = 1 := rfl
private lemma rkf45_c5 : rkf45Tableau.nodes 5 = 5 / 6 := rfl

private lemma rkf45_e0 : rkf45Tableau.embeddedWeights 0 = 47 / 450 := rfl
private lemma rkf45_e1 : rkf45Tableau.embeddedWeights 1 = 0 := rfl
private lemma rkf45_e2 : rkf45Tableau.embeddedWeights 2 = 12 / 25 := rfl
private lemma rkf45_e3 : rkf45Tableau.embeddedWeights 3 = 32 / 225 := rfl
private lemma rkf45_e4 : rkf45Tableau.embeddedWeights 4 = 1 / 30 := rfl
private lemma rkf45_e5 : rkf45Tableau.embeddedWeights 5 = 6 / 25 := rfl

private lemma printed_e0 : printedRkf45Tableau.embeddedWeights 0 = 47 / 450 := rfl
private lemma printed_e1 : printedRkf45Tableau.embeddedWeights 1 = 0 := rfl
private lemma printed_e2 : printedRkf45Tableau.embeddedWeights 2 = 12 / 25 := rfl
private lemma printed_e3 : printedRkf45Tableau.embeddedWeights 3 = 32 / 225 := rfl
private lemma printed_e4 : printedRkf45Tableau.embeddedWeights 4 = 1 / 30 := rfl
private lemma printed_e5 : printedRkf45Tableau.embeddedWeights 5 = 0 := rfl

private lemma rkf45_mat_row (i : Fin 6) (f : Fin 6 → ℝ) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * f j) =
      if i = 0 then 0
      else if i = 1 then (2 / 9 : ℝ) * f 0
      else if i = 2 then (1 / 12 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1
      else if i = 3 then (69 / 128 : ℝ) * f 0 + (-243 / 128 : ℝ) * f 1 + (135 / 64 : ℝ) * f 2
      else if i = 4 then (-17 / 12 : ℝ) * f 0 + (27 / 4 : ℝ) * f 1 + (-27 / 5 : ℝ) * f 2 +
        (16 / 15 : ℝ) * f 3
      else (65 / 432 : ℝ) * f 0 + (-5 / 16 : ℝ) * f 1 + (13 / 16 : ℝ) * f 2 +
        (4 / 27 : ℝ) * f 3 + (5 / 144 : ℝ) * f 4 := by
  fin_cases i <;> rw [Fin.sum_univ_six] <;> simp [rkf45Tableau, Matrix.of_apply]

/-- Slope-form recursion `q_i = f(t₀ + c_i τ, x₀ + τ ∑_{l < i} a_{il} q_l)` matching the
slope equations `(61)–(62)` of `numerics.tex` lines 88–89. -/
def rkSlopes {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t₀ τ : ℝ) (x₀ : E) (i : Fin s) : E :=
  f (t₀ + τ * T.nodes i) (T.explicitStagesNonauto f t₀ τ x₀ i)

lemma rkSlopes_eq {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (_hT : T.IsExplicit) (f : ℝ → E → E) (t₀ τ : ℝ) (x₀ : E) (i : Fin s) :
    rkSlopes T f t₀ τ x₀ i = f (t₀ + τ * T.nodes i)
      (x₀ + τ • ∑ j ∈ Finset.univ.filter (· < i), T.matrix i j • rkSlopes T f t₀ τ x₀ j) := by
  rw [rkSlopes, ButcherTableau.explicitStagesNonauto_apply]
  congr 3
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j < i
  · have hji : j.1 < i.1 := hj
    simp only [hj, ↓reduceIte, hji, rkSlopes]
  · have hji : ¬ (j.1 < i.1) := fun hlt ↦ hj hlt
    simp [hj, hji]

/-- Identification of the slope-sum step `x₀ + τ ∑_i b_i q_i` with
`ButcherTableau.explicitStepNonauto`. -/
theorem explicitStepNonauto_eq_slopeSum {s : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : ButcherTableau s) (f : ℝ → E → E) (t₀ τ : ℝ) (x₀ : E) :
    T.explicitStepNonauto f t₀ τ x₀ =
      x₀ + τ • ∑ i : Fin s, T.weights i • rkSlopes T f t₀ τ x₀ i :=
  T.explicitStepNonauto_eq_add_smul f t₀ τ x₀

/-- The Fehlberg tableau `rkf45Tableau.toButcherTableau` is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem rkf45Tableau_isExplicit : rkf45Tableau.IsExplicit :=
  fun _ _ hij ↦ rkf45Matrix_zero_of_le hij

/-- Row-sum consistency `c_i = ∑_j a_{ij}` for all 6 stages of `rkf45Tableau`. -/
theorem rkf45Tableau_isNodeConsistent : rkf45Tableau.IsNodeConsistent := by
  intro i
  have hr := rkf45_mat_row i (fun _ ↦ 1)
  simp only [mul_one] at hr
  rw [hr]
  fin_cases i <;> simp [rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5] <;> norm_num

/-- Order-4 Butcher conditions (`8` rooted trees of orders `1` to `4`) for a `ButcherTableau s`. -/
def IsOrderFour {s : ℕ} (T : ButcherTableau s) : Prop :=
  T.IsOrderThree ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 3) = 1 / 4 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j) = 1 / 8 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 2) = 1 / 12 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 24

/-- Order-5 Butcher conditions (`17` rooted trees of orders `1` to `5`) for a `ButcherTableau s`. -/
def IsOrderFive {s : ℕ} (T : ButcherTableau s) : Prop :=
  IsOrderFour T ∧
    (∑ i : Fin s, T.weights i * T.nodes i ^ 4) = 1 / 5 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i ^ 2 * T.matrix i j * T.nodes j) =
      1 / 10 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.nodes j * T.matrix i k * T.nodes k) = 1 / 20 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.nodes i * T.matrix i j * T.nodes j ^ 2) =
      1 / 15 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.nodes i * T.matrix i j * T.matrix j k * T.nodes k) = 1 / 30 ∧
    (∑ i : Fin s, ∑ j : Fin s, T.weights i * T.matrix i j * T.nodes j ^ 3) = 1 / 20 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.nodes j * T.matrix j k * T.nodes k) = 1 / 40 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.nodes k ^ 2) = 1 / 60 ∧
    (∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin s, ∑ l : Fin s,
      T.weights i * T.matrix i j * T.matrix j k * T.matrix k l * T.nodes l) = 1 / 120

private lemma rkf45_Ac (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j) =
      if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 / 18
      else if i = 3 then 9 / 32 else if i = 4 then 1 / 2 else 25 / 72 := by
  rw [rkf45_mat_row]
  fin_cases i <;> simp [rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4] <;> norm_num

private lemma rkf45_Ac2 (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 2) =
      if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 1 / 81
      else if i = 3 then 9 / 64 else if i = 4 then 1 / 3 else 125 / 648 := by
  rw [rkf45_mat_row]
  fin_cases i <;> simp [rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4] <;> norm_num

private lemma rkf45_Ac3 (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 3) =
      if i = 0 then 0 else if i = 1 then 0 else if i = 2 then 2 / 729
      else if i = 3 then 11 / 192 else if i = 4 then 35 / 108 else 1445 / 11664 := by
  rw [rkf45_mat_row]
  fin_cases i <;> simp [rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4] <;> norm_num

private lemma rkf45_AAc (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j *
      ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k) =
      if i = 3 then 15 / 128 else if i = 5 then 5 / 48 else 0 := by
  simp_rw [rkf45_Ac, rkf45_mat_row]
  fin_cases i <;> simp <;> norm_num

private lemma rkf45_cAc (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j *
      ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k) =
      if i = 3 then 5 / 128 else if i = 4 then 1 / 8 else if i = 5 then 55 / 864 else 0 := by
  have hrw : ∀ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j *
      (∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k) =
      rkf45Tableau.matrix i j * (rkf45Tableau.nodes j *
        ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k) := fun _ ↦ mul_assoc _ _ _
  simp_rw [hrw, rkf45_Ac, rkf45_mat_row]
  fin_cases i <;> simp [rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4] <;> norm_num

private lemma rkf45_AAc2 (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j *
      ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k ^ 2) =
      if i = 3 then 5 / 192 else if i = 4 then 1 / 12 else if i = 5 then 55 / 1296 else 0 := by
  simp_rw [rkf45_Ac2, rkf45_mat_row]
  fin_cases i <;> simp <;> norm_num

private lemma rkf45_AAAc (i : Fin 6) :
    (∑ j : Fin 6, rkf45Tableau.matrix i j * ∑ k : Fin 6, rkf45Tableau.matrix j k *
      ∑ l : Fin 6, rkf45Tableau.matrix k l * rkf45Tableau.nodes l) =
      if i = 4 then 1 / 8 else if i = 5 then 5 / 288 else 0 := by
  simp_rw [rkf45_AAc, rkf45_mat_row]
  fin_cases i <;> simp <;> norm_num

/-- `rkf45Tableau.toButcherTableau` satisfies `HasQuadratureOrder 4` and `IsOrderThree`
(`PaperLib`), as well as all 8 classical order-4 Butcher rooted-tree conditions (`IsOrderFour`),
and fails the 5th-order condition (`(∑ i, b_i c_i^4) ≠ 1 / 5`). -/
theorem rkf45Tableau_orderFour :
    rkf45Tableau.HasQuadratureOrder 4 ∧ rkf45Tableau.IsOrderThree ∧
      IsOrderFour rkf45Tableau.toButcherTableau ∧ ¬ IsOrderFive rkf45Tableau.toButcherTableau := by
  have hquad : rkf45Tableau.HasQuadratureOrder 4 := by
    intro k hk1 hk4
    interval_cases k <;> rw [Fin.sum_univ_six] <;>
      simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
        rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5] <;>
      norm_num
  have htree3 : (∑ i : Fin 6, rkf45Tableau.weights i *
      (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j)) = 1 / 6 := by
    simp_rw [rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5]
    norm_num
  have ho3 : rkf45Tableau.IsOrderThree := hquad.isOrderThree (by omega) htree3
  have hc3 : (∑ i : Fin 6, rkf45Tableau.weights i * rkf45Tableau.nodes i ^ 3) = 1 / 4 := by
    rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  have hcAc : (∑ i : Fin 6, ∑ j : Fin 6, rkf45Tableau.weights i * rkf45Tableau.nodes i *
      rkf45Tableau.matrix i j * rkf45Tableau.nodes j) = 1 / 8 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.weights i * rkf45Tableau.nodes i *
        rkf45Tableau.matrix i j * rkf45Tableau.nodes j) =
        rkf45Tableau.weights i * rkf45Tableau.nodes i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    simp_rw [hr, rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]
    norm_num
  have hAc2 : (∑ i : Fin 6, ∑ j : Fin 6, rkf45Tableau.weights i * rkf45Tableau.matrix i j *
      rkf45Tableau.nodes j ^ 2) = 1 / 12 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.weights i * rkf45Tableau.matrix i j *
        rkf45Tableau.nodes j ^ 2) = rkf45Tableau.weights i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 2 := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; ring
    simp_rw [hr, rkf45_Ac2]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5]
    norm_num
  have hAAc : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.weights i *
      rkf45Tableau.matrix i j * rkf45Tableau.matrix j k * rkf45Tableau.nodes k) = 1 / 24 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.weights i *
        rkf45Tableau.matrix i j * rkf45Tableau.matrix j k * rkf45Tableau.nodes k) =
        rkf45Tableau.weights i * ∑ j : Fin 6, rkf45Tableau.matrix i j *
          ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext k; ring
    simp_rw [hr, rkf45_AAc]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5]
    norm_num
  have hno5 : ¬ IsOrderFive rkf45Tableau.toButcherTableau := by
    intro h5; have h4 := h5.2.1; rw [Fin.sum_univ_six] at h4
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5] at h4
    norm_num at h4
  exact ⟨hquad, ho3, ⟨ho3, hc3, hcAc, hAc2, hAAc⟩, hno5⟩

/-- The repaired embedded tableau `rkf45Tableau.embeddedTableau` satisfies `HasQuadratureOrder 5`
and `IsOrderThree` (`PaperLib`), as well as all 17 classical order-5 Butcher rooted-tree
conditions (`IsOrderFive`). -/
theorem rkf45Tableau_embedded_orderFive :
    rkf45Tableau.embeddedTableau.HasQuadratureOrder 5 ∧
      rkf45Tableau.embeddedTableau.IsOrderThree ∧
      IsOrderFive rkf45Tableau.embeddedTableau := by
  have hquad : rkf45Tableau.embeddedTableau.HasQuadratureOrder 5 := by
    intro k hk1 hk5
    interval_cases k <;> rw [Fin.sum_univ_six] <;>
      simp only [Fin.isValue, EmbeddedButcherTableau.embeddedTableau_weights,
        EmbeddedButcherTableau.embeddedTableau_nodes, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3,
        rkf45_e4, rkf45_e5, rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5] <;>
      norm_num
  have htree3 : (∑ i : Fin 6, rkf45Tableau.embeddedTableau.weights i *
      (∑ j : Fin 6, rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.nodes j)) = 1 / 6 := by
    simp only [EmbeddedButcherTableau.embeddedTableau_matrix,
      EmbeddedButcherTableau.embeddedTableau_nodes]
    simp_rw [rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, EmbeddedButcherTableau.embeddedTableau_weights,
      rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  have ho3 : rkf45Tableau.embeddedTableau.IsOrderThree := hquad.isOrderThree (by omega) htree3
  have hc3 : (∑ i : Fin 6, rkf45Tableau.embeddedTableau.weights i *
      rkf45Tableau.embeddedTableau.nodes i ^ 3) = 1 / 4 := by
    rw [Fin.sum_univ_six]
    simp only [Fin.isValue, EmbeddedButcherTableau.embeddedTableau_weights,
      EmbeddedButcherTableau.embeddedTableau_nodes, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3,
      rkf45_e4, rkf45_e5, rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  have hcAc : (∑ i : Fin 6, ∑ j : Fin 6,
      rkf45Tableau.embeddedTableau.weights i * rkf45Tableau.embeddedTableau.nodes i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.nodes j) =
      1 / 8 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.nodes i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.nodes j) = rkf45Tableau.embeddedWeights i *
        rkf45Tableau.nodes i * ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j :=
      fun i ↦ by rw [Finset.mul_sum]; congr 1; ext j; dsimp; ring
    simp_rw [hr, rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  have hAc2 : (∑ i : Fin 6, ∑ j : Fin 6,
      rkf45Tableau.embeddedTableau.weights i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.nodes j ^ 2) = 1 / 12 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.nodes j ^ 2) =
        rkf45Tableau.embeddedWeights i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 2 := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; dsimp; ring
    simp_rw [hr, rkf45_Ac2]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  have hAAc : (∑ i : Fin 6, ∑ j : Fin 6, ∑ k : Fin 6,
      rkf45Tableau.embeddedTableau.weights i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.matrix j k * rkf45Tableau.embeddedTableau.nodes k) =
      1 / 24 := by
    have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.matrix j k *
        rkf45Tableau.embeddedTableau.nodes k) = rkf45Tableau.embeddedWeights i *
        ∑ j : Fin 6, rkf45Tableau.matrix i j *
          ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]
      congr 1; ext k; dsimp; ring
    simp_rw [hr, rkf45_AAc]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  refine ⟨hquad, ho3, ⟨ho3, hc3, hcAc, hAc2, hAAc⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_six]
    simp only [Fin.isValue, EmbeddedButcherTableau.embeddedTableau_weights,
      EmbeddedButcherTableau.embeddedTableau_nodes, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3,
      rkf45_e4, rkf45_e5, rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.nodes i ^ 2 * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.nodes j) = rkf45Tableau.embeddedWeights i *
        rkf45Tableau.nodes i ^ 2 *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; dsimp; ring
    simp_rw [hr, rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.nodes j *
        rkf45Tableau.embeddedTableau.matrix i k * rkf45Tableau.embeddedTableau.nodes k) =
        rkf45Tableau.embeddedWeights i *
          (∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j) ^ 2 := fun i ↦ by
      rw [sq, Finset.sum_mul, Finset.mul_sum]; congr 1; ext j
      rw [Finset.mul_sum, Finset.mul_sum]; congr 1; ext k; dsimp; ring
    simp_rw [hr, rkf45_Ac]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.nodes i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.nodes j ^ 2) = rkf45Tableau.embeddedWeights i *
        rkf45Tableau.nodes i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 2 := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; dsimp; ring
    simp_rw [hr, rkf45_Ac2]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.nodes i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.matrix j k * rkf45Tableau.embeddedTableau.nodes k) =
        rkf45Tableau.embeddedWeights i * rkf45Tableau.nodes i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j *
            ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]
      congr 1; ext k; dsimp; ring
    simp_rw [hr, rkf45_AAc]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.nodes j ^ 3) =
        rkf45Tableau.embeddedWeights i *
          ∑ j : Fin 6, rkf45Tableau.matrix i j * rkf45Tableau.nodes j ^ 3 := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; dsimp; ring
    simp_rw [hr, rkf45_Ac3]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.nodes j *
        rkf45Tableau.embeddedTableau.matrix j k * rkf45Tableau.embeddedTableau.nodes k) =
        rkf45Tableau.embeddedWeights i * ∑ j : Fin 6, rkf45Tableau.matrix i j *
          rkf45Tableau.nodes j * ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k :=
      fun i ↦ by
        rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]
        congr 1; ext k; dsimp; ring
    simp_rw [hr, rkf45_cAc]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, rkf45Tableau.embeddedTableau.weights i *
        rkf45Tableau.embeddedTableau.matrix i j * rkf45Tableau.embeddedTableau.matrix j k *
        rkf45Tableau.embeddedTableau.nodes k ^ 2) = rkf45Tableau.embeddedWeights i *
        ∑ j : Fin 6, rkf45Tableau.matrix i j *
          ∑ k : Fin 6, rkf45Tableau.matrix j k * rkf45Tableau.nodes k ^ 2 := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]
      congr 1; ext k; dsimp; ring
    simp_rw [hr, rkf45_AAc2]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num
  · have hr : ∀ i : Fin 6, (∑ j : Fin 6, ∑ k : Fin 6, ∑ l : Fin 6,
        rkf45Tableau.embeddedTableau.weights i * rkf45Tableau.embeddedTableau.matrix i j *
        rkf45Tableau.embeddedTableau.matrix j k * rkf45Tableau.embeddedTableau.matrix k l *
        rkf45Tableau.embeddedTableau.nodes l) = rkf45Tableau.embeddedWeights i *
        ∑ j : Fin 6, rkf45Tableau.matrix i j * ∑ k : Fin 6, rkf45Tableau.matrix j k *
          ∑ l : Fin 6, rkf45Tableau.matrix k l * rkf45Tableau.nodes l := fun i ↦ by
      rw [Finset.mul_sum]; congr 1; ext j; rw [Finset.mul_sum, Finset.mul_sum]
      congr 1; ext k; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; ext l; dsimp; ring
    simp_rw [hr, rkf45_AAAc]; rw [Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]; norm_num

private lemma explicitStages_eq_sum_of_isExplicit {s : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) (f : E → E) (τ : ℝ) (x₀ : E)
    (i : Fin s) :
    T.explicitStages f τ x₀ i =
      x₀ + τ • ∑ j : Fin s, T.matrix i j • f (T.explicitStages f τ x₀ j) := by
  rw [ButcherTableau.explicitStages_apply]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [hT i j (Nat.le_of_not_lt h), zero_smul]

private lemma rkf45_linear_explicitStages {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a τ : ℝ) (x₀ : E) :
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 0 = x₀ ∧
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 1 =
      (1 + (2 / 9) * (τ * a)) • x₀ ∧
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 2 =
      (1 + (1 / 3) * (τ * a) + (1 / 18) * (τ * a) ^ 2) • x₀ ∧
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 3 =
      (1 + (3 / 4) * (τ * a) + (9 / 32) * (τ * a) ^ 2 + (15 / 128) * (τ * a) ^ 3) • x₀ ∧
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 4 =
      (1 + τ * a + (1 / 2) * (τ * a) ^ 2 + (1 / 8) * (τ * a) ^ 4) • x₀ ∧
    rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 5 =
      (1 + (5 / 6) * (τ * a) + (25 / 72) * (τ * a) ^ 2 + (5 / 48) * (τ * a) ^ 3 +
        (5 / 288) * (τ * a) ^ 4 + (5 / 1152) * (τ * a) ^ 5) • x₀ := by
  have hs0 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 0 = x₀ :=
    ButcherTableau.explicitStages_zero _ _ _ _
  have hs1 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 1 =
      (1 + (2 / 9) * (τ * a)) • x₀ := by
    rw [explicitStages_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 1),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 2),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 5),
      rkf45Matrix_1_0, hs0, zero_smul, add_zero]
    module
  have hs2 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 2 =
      (1 + (1 / 3) * (τ * a) + (1 / 18) * (τ * a) ^ 2) • x₀ := by
    rw [explicitStages_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 2),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 5),
      rkf45Matrix_2_0, rkf45Matrix_2_1, hs0, hs1, zero_smul, add_zero]
    module
  have hs3 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 3 =
      (1 + (3 / 4) * (τ * a) + (9 / 32) * (τ * a) ^ 2 + (15 / 128) * (τ * a) ^ 3) • x₀ := by
    rw [explicitStages_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 5),
      rkf45Matrix_3_0, rkf45Matrix_3_1, rkf45Matrix_3_2, hs0, hs1, hs2, zero_smul, add_zero]
    module
  have hs4 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 4 =
      (1 + τ * a + (1 / 2) * (τ * a) ^ 2 + (1 / 8) * (τ * a) ^ 4) • x₀ := by
    rw [explicitStages_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (4 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (4 : Fin 6) ≤ 5),
      rkf45Matrix_4_0, rkf45Matrix_4_1, rkf45Matrix_4_2, rkf45Matrix_4_3,
      hs0, hs1, hs2, hs3, zero_smul, add_zero]
    module
  have hs5 : rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀ 5 =
      (1 + (5 / 6) * (τ * a) + (25 / 72) * (τ * a) ^ 2 + (5 / 48) * (τ * a) ^ 3 +
        (5 / 288) * (τ * a) ^ 4 + (5 / 1152) * (τ * a) ^ 5) • x₀ := by
    rw [explicitStages_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (5 : Fin 6) ≤ 5),
      rkf45Matrix_5_0, rkf45Matrix_5_1, rkf45Matrix_5_2, rkf45Matrix_5_3, rkf45Matrix_5_4,
      hs0, hs1, hs2, hs3, hs4, zero_smul, add_zero]
    module
  exact ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩

/-- Exact state-dependent amplification polynomials and `O(τ⁵)` / `O(τ⁶)` truncation on the
autonomous linear ODE `x'(t) = a • x(t)` for `rkf45Tableau`, plus exact `τ⁵`-leading error
estimator `EmbeddedButcherTableau.errorEstimate` exercising `rkf45Tableau.matrix`. -/
theorem rkf45Tableau_linear_step_and_errorEstimate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a τ : ℝ) (x₀ : E) :
    let z := τ * a
    let Y := rkf45Tableau.toButcherTableau.explicitStages (fun y ↦ a • y) τ x₀
    rkf45Tableau.toButcherTableau.explicitStep (fun y ↦ a • y) τ x₀ =
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + (1 / 96 : ℝ) * z ^ 5) • x₀ ∧
    rkf45Tableau.embeddedTableau.explicitStep (fun y ↦ a • y) τ x₀ =
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
        (1 / 960 : ℝ) * z ^ 6) • x₀ ∧
    rkf45Tableau.errorEstimate (fun y ↦ a • y) τ x₀ Y =
      ((1 / 960 : ℝ) * z ^ 6 - (1 / 480 : ℝ) * z ^ 5) • x₀ := by
  intro z Y
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩ := rkf45_linear_explicitStages a τ x₀
  have hY4 : rkf45Tableau.toButcherTableau.explicitStep (fun y ↦ a • y) τ x₀ =
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + (1 / 96 : ℝ) * z ^ 5) • x₀ := by
    rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
      hs0, hs1, hs2, hs3, hs4, hs5, z]
    module
  have hY5 : rkf45Tableau.embeddedTableau.explicitStep (fun y ↦ a • y) τ x₀ =
      (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120 +
        (1 / 960 : ℝ) * z ^ 6) • x₀ := by
    have hst : rkf45Tableau.embeddedTableau.explicitStages (fun y ↦ a • y) τ x₀ = Y :=
      ButcherTableau.explicitStages_congr τ x₀ (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)
    rw [ButcherTableau.explicitStep_eq_add_smul, hst]
    change x₀ + τ • ∑ i : Fin 6, rkf45Tableau.embeddedWeights i • (a • Y i) = _
    rw [Fin.sum_univ_six]; dsimp only [Y]; rw [hs0, hs1, hs2, hs3, hs4, hs5]
    simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5, z]
    module
  have herr : rkf45Tableau.errorEstimate (fun y ↦ a • y) τ x₀ Y =
      ((1 / 960 : ℝ) * z ^ 6 - (1 / 480 : ℝ) * z ^ 5) • x₀ := by
    rw [EmbeddedButcherTableau.errorEstimate_apply, ← ButcherTableau.explicitStep_apply,
      ← show rkf45Tableau.embeddedTableau.explicitStep (fun y ↦ a • y) τ x₀ =
          rkf45Tableau.embeddedStageOut (fun y ↦ a • y) τ x₀ Y by
        rw [EmbeddedButcherTableau.embeddedStageOut_def, ButcherTableau.explicitStep_apply]
        exact congrArg (rkf45Tableau.embeddedTableau.stageOut (fun y ↦ a • y) τ x₀)
          (ButcherTableau.explicitStages_congr τ x₀ (fun _ _ _ ↦ rfl) (fun _ ↦ rfl)),
      hY5, hY4, ← sub_smul]
    congr 1; ring
  exact ⟨hY4, hY5, herr⟩

private lemma explicitStagesNonauto_eq_sum_of_isExplicit {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit)
    (f : ℝ → E → E) (t₀ τ : ℝ) (x₀ : E) (i : Fin s) :
    T.explicitStagesNonauto f t₀ τ x₀ i =
      x₀ + τ • ∑ j : Fin s,
        T.matrix i j • f (t₀ + τ * T.nodes j) (T.explicitStagesNonauto f t₀ τ x₀ j) := by
  rw [ButcherTableau.explicitStagesNonauto_apply]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with h
  · rfl
  · rw [hT i j (Nat.le_of_not_lt h), zero_smul]

/-- Non-autonomous `τ⁵`-decay witness on `rkf45Tableau` for the linear time-dependent ODE
`x'(t) = (t + x(t))` from `(0, 1)`, evaluated via `ButcherTableau.explicitStepNonauto` and
exercising `rkf45Tableau.matrix`. -/
theorem rkf45Tableau_nonauto_error_diff (τ : ℝ) :
    let f : ℝ → ℝ → ℝ := fun t x ↦ t + x
    rkf45Tableau.embeddedTableau.explicitStepNonauto f 0 τ 1 -
      rkf45Tableau.toButcherTableau.explicitStepNonauto f 0 τ 1 =
      (1 / 480 : ℝ) * τ ^ 6 - (1 / 240 : ℝ) * τ ^ 5 := by
  intro f
  have h0 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 0 = 1 :=
    ButcherTableau.explicitStagesNonauto_zero _ f 0 τ 1
  have h1 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 1 = 1 + (2 / 9) * τ := by
    rw [explicitStagesNonauto_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 1),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 2),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (1 : Fin 6) ≤ 5),
      rkf45Matrix_1_0, rkf45_c0, h0, smul_eq_mul, zero_mul, add_zero, f]; ring
  have h2 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 2 =
      1 + (1 / 3) * τ + (1 / 9) * τ ^ 2 := by
    rw [explicitStagesNonauto_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 2),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (2 : Fin 6) ≤ 5),
      rkf45Matrix_2_0, rkf45Matrix_2_1, rkf45_c0, rkf45_c1,
      h0, h1, smul_eq_mul, zero_mul, add_zero, f]; ring
  have h3 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 3 =
      1 + (3 / 4) * τ + (9 / 16) * τ ^ 2 + (15 / 64) * τ ^ 3 := by
    rw [explicitStagesNonauto_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 3),
      rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (3 : Fin 6) ≤ 5),
      rkf45Matrix_3_0, rkf45Matrix_3_1, rkf45Matrix_3_2,
      rkf45_c0, rkf45_c1, rkf45_c2, h0, h1, h2, smul_eq_mul, zero_mul, add_zero, f]; ring
  have h4 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 4 =
      1 + τ + τ ^ 2 + (1 / 4) * τ ^ 4 := by
    rw [explicitStagesNonauto_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (4 : Fin 6) ≤ 4),
      rkf45Matrix_zero_of_le (by decide : (4 : Fin 6) ≤ 5),
      rkf45Matrix_4_0, rkf45Matrix_4_1, rkf45Matrix_4_2, rkf45Matrix_4_3,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, h0, h1, h2, h3,
      smul_eq_mul, zero_mul, add_zero, f]; ring
  have h5 : rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 5 =
      1 + (5 / 6) * τ + (25 / 36) * τ ^ 2 + (5 / 24) * τ ^ 3 +
        (5 / 144) * τ ^ 4 + (5 / 576) * τ ^ 5 := by
    rw [explicitStagesNonauto_eq_sum_of_isExplicit rkf45Tableau_isExplicit, Fin.sum_univ_six]
    simp only [Fin.isValue, rkf45Matrix_zero_of_le (by decide : (5 : Fin 6) ≤ 5),
      rkf45Matrix_5_0, rkf45Matrix_5_1, rkf45Matrix_5_2, rkf45Matrix_5_3, rkf45Matrix_5_4,
      rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, h0, h1, h2, h3, h4,
      smul_eq_mul, zero_mul, add_zero, f]; ring
  have hst : rkf45Tableau.embeddedTableau.explicitStagesNonauto f 0 τ 1 =
      rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 := by
    ext i
    suffices hrec : ∀ k : ℕ, ∀ m : Fin 6, m.1 = k →
        rkf45Tableau.embeddedTableau.explicitStagesNonauto f 0 τ 1 m =
          rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 m from hrec i.1 i rfl
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro m hm
      rw [ButcherTableau.explicitStagesNonauto_apply, ButcherTableau.explicitStagesNonauto_apply]
      congr 2
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < m.1
      · simp only [hj, ↓reduceIte, EmbeddedButcherTableau.embeddedTableau_matrix,
          EmbeddedButcherTableau.embeddedTableau_nodes, ih j.1 (hm ▸ hj) j rfl]
      · simp [hj]
  rw [ButcherTableau.explicitStepNonauto_eq_add_smul,
    ButcherTableau.explicitStepNonauto_eq_add_smul, hst]
  change (1 + τ * ∑ i : Fin 6, rkf45Tableau.embeddedWeights i *
      f (0 + τ * rkf45Tableau.nodes i)
        (rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 i)) -
    (1 + τ * ∑ i : Fin 6, rkf45Tableau.weights i *
      f (0 + τ * rkf45Tableau.nodes i)
        (rkf45Tableau.toButcherTableau.explicitStagesNonauto f 0 τ 1 i)) = _
  rw [Fin.sum_univ_six, Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]
  simp only [Fin.isValue, rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5,
    rkf45_w0, rkf45_w1, rkf45_w2, rkf45_w3, rkf45_w4, rkf45_w5,
    rkf45_c0, rkf45_c1, rkf45_c2, rkf45_c3, rkf45_c4, rkf45_c5, f]
  ring

/-- Order-1 inconsistency of the 5-column truncated row: `printedRkf45Tableau.embeddedWeights`
sums to `19 / 25 ≠ 1` (`¬ IsOrderOne`), yielding `19 / 25 ≠ 1` on `x'(t) = 1` with `τ = 1`,
whereas `rkf45Tableau.embeddedTableau` is order-1 consistent (`1`). -/
theorem errata_printedRkfWeights5_counterexample :
    ¬ printedRkf45Tableau.embeddedTableau.IsOrderOne ∧
    (∑ i : Fin 6, printedRkf45Tableau.embeddedWeights i) = 19 / 25 ∧
    printedRkf45Tableau.embeddedTableau.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 = 19 / 25 ∧
    rkf45Tableau.embeddedTableau.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 = 1 ∧
    printedRkf45Tableau.embeddedTableau.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 ≠ 1 := by
  have hsum : (∑ i : Fin 6, printedRkf45Tableau.embeddedWeights i) = 19 / 25 := by
    rw [Fin.sum_univ_six]
    simp only [Fin.isValue, printed_e0, printed_e1, printed_e2, printed_e3, printed_e4, printed_e5]
    norm_num
  have hno1 : ¬ printedRkf45Tableau.embeddedTableau.IsOrderOne := by
    rw [ButcherTableau.isOrderOne_iff, EmbeddedButcherTableau.embeddedTableau_weights, hsum]
    norm_num
  have hpr : printedRkf45Tableau.embeddedTableau.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 =
      19 / 25 := by
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul]; simpa using hsum
  have hrep : rkf45Tableau.embeddedTableau.explicitStepNonauto (fun _ _ ↦ (1 : ℝ)) 0 1 0 = 1 := by
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_six]
    simp only [Fin.isValue, EmbeddedButcherTableau.embeddedTableau_weights,
      rkf45_e0, rkf45_e1, rkf45_e2, rkf45_e3, rkf45_e4, rkf45_e5]
    norm_num
  exact ⟨hno1, hsum, hpr, hrep, by rw [hpr]; norm_num⟩

end EmbeddedRungeKutta

/-! ### 3. Coupled `(X, T)` Evolution System and Tangent-Modulus Spatial Derivative -/

section CoupledTangentSystem

private lemma hasDerivAt_mixed_partial_comm_num {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℝ → ℝ → E} {s t : ℝ} (hX : ContDiffAt ℝ 2 (Function.uncurry X) (s, t)) :
    deriv (fun τ ↦ deriv (fun q ↦ X q τ) s) t = deriv (fun q ↦ deriv (fun τ ↦ X q τ) t) s := by
  let F : ℝ × ℝ → E := Function.uncurry X
  have hsymm : IsSymmSndFDerivAt ℝ F (s, t) := hX.isSymmSndFDerivAt (by simp)
  have hF_ev : ∀ᶠ p : ℝ × ℝ in nhds (s, t), DifferentiableAt ℝ F p := by
    obtain ⟨U, hU_mem, hU_cd⟩ := hX.contDiffOn (m := 2) le_rfl (by simp)
    rcases mem_nhds_iff.mp hU_mem with ⟨V, hVU, hVo, hstV⟩
    filter_upwards [hVo.mem_nhds hstV] with p hp
    exact ((hU_cd.mono hVU p hp).contDiffAt (hVo.mem_nhds hp)).differentiableAt two_ne_zero
  have hF1 : DifferentiableAt ℝ (fderiv ℝ F) (s, t) :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs_eq : ∀ᶠ τ in nhds t, deriv (fun q ↦ X q τ) s = fderiv ℝ F (s, τ) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hF_ev]
      with τ (hτ : DifferentiableAt ℝ F (s, τ))
    exact (hτ.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s τ))).deriv
  have ht_eq : ∀ᶠ q in nhds s, deriv (fun τ ↦ X q τ) t = fderiv ℝ F (q, t) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hF_ev]
      with q (hq : DifferentiableAt ℝ F (q, t))
    exact (hq.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t q) (hasDerivAt_id t))).deriv
  have hd0_st := (ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp_hasDerivAt t
    (hF1.hasFDerivAt.comp_hasDerivAt t
      (HasDerivAt.prodMk (hasDerivAt_const t s) (hasDerivAt_id t)))
  have hd0_ts := (ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp_hasDerivAt s
    (hF1.hasFDerivAt.comp_hasDerivAt s
      (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s t)))
  rw [(hd0_st.congr_of_eventuallyEq hs_eq).deriv, (hd0_ts.congr_of_eventuallyEq ht_eq).deriv]
  simp only [ContinuousLinearMap.apply_apply]; exact hsymm (0, 1) (1, 0)

/-- Equivalence of `SatisfiesAntiparallelVortexPDE` with the `(X, T)` position evolution equation
`∂_t X = (T ∧ T_s) / ‖T‖³ - (ε x₁ / (x₁² + r_c²)) (T ∧ e₁) / ‖T‖`. -/
theorem satisfiesAntiparallelVortexPDE_tangent_iff (ε r_c : ℝ)
    (X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    SatisfiesAntiparallelVortexPDE ε r_c X s t ↔
      let T := deriv (fun q ↦ X q t)
      deriv (fun τ ↦ X s τ) t =
        (‖T s‖ ^ 3)⁻¹ • vec3Cross (T s) (deriv T s) -
          (ε * X s t 0 / ((X s t 0 ^ 2 + r_c ^ 2) * ‖T s‖)) • vec3Cross (T s) e₁ := by
  dsimp only
  rw [satisfiesAntiparallelVortexPDE_iff, antiparallelFilamentRHS_def, liaVelocity_def,
    interactionVelocity_def, interactionFactor_def, div_div, sub_eq_add_neg, neg_smul]

/-- **Repaired coupled tangent-vector evolution equation** for `T(s, t) = ∂_s X(s, t)` along smooth
solutions of the antiparallel vortex filament PDE, retaining `T₁ = x_{1,s}`. -/
theorem deriv_t_tangent_coupled_eq {ε r_c : ℝ} {X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} {s t : ℝ}
    (hX_st : ContDiffAt ℝ 2 (Function.uncurry X) (s, t))
    (hX_s : ContDiffAt ℝ 3 (fun q ↦ X q t) s)
    (hT : deriv (fun q ↦ X q t) s ≠ 0) (hrc : X s t 0 ^ 2 + r_c ^ 2 ≠ 0)
    (hpde : ∀ᶠ q in nhds s, SatisfiesAntiparallelVortexPDE ε r_c X q t) :
    let T := deriv (fun q ↦ X q t)
    let dNorm := deriv (fun q ↦ ‖T q‖) s
    deriv (fun τ ↦ deriv (fun q ↦ X q τ) s) t =
      (‖T s‖ ^ 3)⁻¹ • vec3Cross (T s) (deriv (deriv T) s) -
        (3 * dNorm / ‖T s‖ ^ 4) • vec3Cross (T s) (deriv T s) -
        (ε / ((X s t 0 ^ 2 + r_c ^ 2) * ‖T s‖)) •
          (X s t 0 • vec3Cross (deriv T s) e₁ +
            (T s 0 * (r_c ^ 2 - X s t 0 ^ 2) / (X s t 0 ^ 2 + r_c ^ 2) -
              (X s t 0 / ‖T s‖) * dNorm) • vec3Cross (T s) e₁) := by
  dsimp only
  let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ X q t
  let T : ℝ → EuclideanSpace ℝ (Fin 3) := deriv γ
  have hnorm_ne : ‖T s‖ ≠ 0 := norm_ne_zero_iff.mpr hT
  have hdT_cd : ContDiffAt ℝ 2 T s := hX_s.derivWithin (by norm_num)
  have hdT1 := hdT_cd.differentiableAt two_ne_zero
  have hdT2 := (hdT_cd.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_norm : HasDerivAt (fun q ↦ ‖T q‖) (deriv (fun q ↦ ‖T q‖) s) s :=
    (hdT1.norm ℝ hT).hasDerivAt
  have hd_inv3 : HasDerivAt (fun q ↦ (‖T q‖ ^ 3)⁻¹) (-3 * deriv (fun q ↦ ‖T q‖) s / ‖T s‖ ^ 4) s :=
    ((hd_norm.pow 3).inv (pow_ne_zero 3 hnorm_ne)).congr_deriv
      (by dsimp only [Pi.pow_apply]; push_cast; field_simp [hnorm_ne])
  have hd_cr1 : HasDerivAt (fun q ↦ vec3Cross (T q) (deriv T q))
      (vec3Cross (T s) (deriv (deriv T) s)) s :=
    (hasDerivAt_vec3Cross hdT1.hasDerivAt hdT2.hasDerivAt).congr_deriv
      (by rw [vec3Cross_self, zero_add])
  have hd_lia : HasDerivAt (liaVelocity γ)
      ((‖T s‖ ^ 3)⁻¹ • vec3Cross (T s) (deriv (deriv T) s) -
        (3 * deriv (fun q ↦ ‖T q‖) s / ‖T s‖ ^ 4) • vec3Cross (T s) (deriv T s)) s := by
    rw [funext (liaVelocity_def γ)]
    exact (hd_inv3.smul hd_cr1).congr_deriv
      (by ext i; simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hd_x0 : HasDerivAt (fun q ↦ γ q 0) (T s 0) s :=
    hasDerivAt_vec3_apply (hX_s.differentiableAt (by norm_num)).hasDerivAt 0
  have hd_D : HasDerivAt (fun q ↦ γ q 0 ^ 2 + r_c ^ 2) (2 * γ s 0 * T s 0) s :=
    ((hd_x0.pow 2).add_const (r_c ^ 2)).congr_deriv (by push_cast; ring)
  have hrc_γ : γ s 0 ^ 2 + r_c ^ 2 ≠ 0 := hrc
  have hd_scalar : HasDerivAt (fun q ↦ -(interactionFactor ε r_c (γ q 0) / ‖T q‖))
      (-(ε / ((γ s 0 ^ 2 + r_c ^ 2) * ‖T s‖)) *
        (T s 0 * (r_c ^ 2 - γ s 0 ^ 2) / (γ s 0 ^ 2 + r_c ^ 2) -
          (γ s 0 / ‖T s‖) * deriv (fun q ↦ ‖T q‖) s)) s := by
    have heq : (fun q ↦ -(interactionFactor ε r_c (γ q 0) / ‖T q‖)) =
        fun q ↦ -(ε * γ q 0) / ((γ q 0 ^ 2 + r_c ^ 2) * ‖T q‖) := by
      ext q; rw [interactionFactor_def, div_div, neg_div]
    rw [heq]
    refine (((hd_x0.const_mul ε).neg).div (hd_D.mul hd_norm)
      (mul_ne_zero hrc_γ hnorm_ne)).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Pi.neg_apply]
    field_simp [hrc_γ, hnorm_ne]; ring
  have hd_int : HasDerivAt (interactionVelocity ε r_c γ)
      (-(ε / ((γ s 0 ^ 2 + r_c ^ 2) * ‖T s‖)) •
        (γ s 0 • vec3Cross (deriv T s) e₁ +
          (T s 0 * (r_c ^ 2 - γ s 0 ^ 2) / (γ s 0 ^ 2 + r_c ^ 2) -
            (γ s 0 / ‖T s‖) * deriv (fun q ↦ ‖T q‖) s) • vec3Cross (T s) e₁)) s := by
    rw [funext (interactionVelocity_def ε r_c γ)]
    refine (hd_scalar.smul (hasDerivAt_vec3Cross hdT1.hasDerivAt
      (hasDerivAt_const s e₁))).congr_deriv ?_
    rw [vec3Cross_zero_right, add_zero, interactionFactor_def]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hrc_γ, hnorm_ne]; ring
  have hpde_eq : (fun q ↦ deriv (fun τ ↦ X q τ) t) =ᶠ[nhds s] antiparallelFilamentRHS ε r_c γ := by
    filter_upwards [hpde] with q hq using (satisfiesAntiparallelVortexPDE_iff _ _ _ _ _).mp hq
  have hd_rhs := (hd_lia.add hd_int).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (antiparallelFilamentRHS_def ε r_c γ))
  rw [hasDerivAt_mixed_partial_comm_num hX_st, hpde_eq.deriv_eq, hd_rhs.deriv]
  simp only [γ, T, neg_smul, sub_eq_add_neg]

/-- Printed right-hand side of the coupled `T_t` display omitting `T₁ = x_{1,s}`. -/
noncomputable def printedNumSystemTRHS (ε r_c : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  let T := deriv X
  let dNorm := deriv (fun q ↦ ‖T q‖) s
  (‖T s‖ ^ 3)⁻¹ • vec3Cross (T s) (deriv (deriv T) s) -
    (3 * dNorm / ‖T s‖ ^ 4) • vec3Cross (T s) (deriv T s) -
    (ε / ((X s 0 ^ 2 + r_c ^ 2) * ‖T s‖)) •
      (X s 0 • vec3Cross (deriv T s) e₁ +
        ((r_c ^ 2 - X s 0 ^ 2) / (X s 0 ^ 2 + r_c ^ 2) -
          (X s 0 / ‖T s‖) * dNorm) • vec3Cross (T s) e₁)

lemma printedNumSystemTRHS_def (ε r_c : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    printedNumSystemTRHS ε r_c X s =
      let T := deriv X
      let dNorm := deriv (fun q ↦ ‖T q‖) s
      (‖T s‖ ^ 3)⁻¹ • vec3Cross (T s) (deriv (deriv T) s) -
        (3 * dNorm / ‖T s‖ ^ 4) • vec3Cross (T s) (deriv T s) -
        (ε / ((X s 0 ^ 2 + r_c ^ 2) * ‖T s‖)) •
          (X s 0 • vec3Cross (deriv T s) e₁ +
            ((r_c ^ 2 - X s 0 ^ 2) / (X s 0 ^ 2 + r_c ^ 2) -
              (X s 0 / ‖T s‖) * dNorm) • vec3Cross (T s) e₁) := by rfl

/-- **Errata counterexample on a translating straight antiparallel vortex**: `X(s, t) = 2 e₁ -
(2 / 5) t e₂ + s e₃` (`ε = 1, r_c = 1, b = 2`) solves `SatisfiesAntiparallelVortexPDE 1 1 X s t`
everywhere with `∂_t T(0, 0) = 0`, whereas `printedNumSystemTRHS = (3 / 25) e₂ ≠ 0`. -/
theorem errata_numSystemT_counterexample :
    let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun s t ↦ (2 : ℝ) • e₁ - ((2 / 5 : ℝ) * t) • e₂ + s • e₃
    (∀ s t : ℝ, SatisfiesAntiparallelVortexPDE 1 1 X s t) ∧
    deriv (fun q ↦ X q 0) 0 = e₃ ∧
    deriv (fun τ ↦ deriv (fun q ↦ X q τ) 0) 0 = 0 ∧
    printedNumSystemTRHS 1 1 (fun q ↦ X q 0) 0 = (3 / 25 : ℝ) • e₂ ∧
    deriv (fun τ ↦ deriv (fun q ↦ X q τ) 0) 0 ≠
      printedNumSystemTRHS 1 1 (fun q ↦ X q 0) 0 := by
  let X : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s t ↦ (2 : ℝ) • e₁ - ((2 / 5 : ℝ) * t) • e₂ + s • e₃
  have hd_s : ∀ t : ℝ, deriv (fun q ↦ X q t) = fun _ ↦ e₃ := fun t ↦ by
    ext q i
    have hd : HasDerivAt (fun r : ℝ ↦ X r t) e₃ q := by
      dsimp only [X]
      exact (((hasDerivAt_const q ((2 : ℝ) • e₁ - ((2 / 5 : ℝ) * t) • e₂)).add
        ((hasDerivAt_id q).smul_const e₃))).congr_deriv (by simp)
    rw [hd.deriv]
  have hd_t : ∀ s t : ℝ, deriv (fun τ ↦ X s τ) t = -(2 / 5 : ℝ) • e₂ := fun s t ↦ by
    have hd : HasDerivAt (fun τ : ℝ ↦ X s τ) (-(2 / 5 : ℝ) • e₂) t := by
      dsimp only [X]
      exact (((hasDerivAt_const t ((2 : ℝ) • e₁)).sub
        (((hasDerivAt_id t).const_mul (2 / 5 : ℝ)).smul_const e₂)).add
        (hasDerivAt_const t (s • e₃))).congr_deriv (by simp)
    exact hd.deriv
  have hpde : ∀ s t : ℝ, SatisfiesAntiparallelVortexPDE 1 1 X s t := fun s t ↦ by
    rw [satisfiesAntiparallelVortexPDE_iff, hd_t s t, antiparallelFilamentRHS_def,
      liaVelocity_def, interactionVelocity_def, interactionFactor_def, hd_s t]
    have hx0 : X s t 0 = 2 := by simp [X]
    rw [hx0, deriv_const]; apply vec3_ext <;> simp; norm_num
  have hTt : deriv (fun τ ↦ deriv (fun q ↦ X q τ) 0) 0 = 0 := by
    rw [show (fun τ ↦ deriv (fun q ↦ X q τ) 0) = fun _ ↦ e₃ from funext fun τ ↦ by rw [hd_s τ]]
    exact deriv_const 0 e₃
  have hpr : printedNumSystemTRHS 1 1 (fun q ↦ X q 0) 0 = (3 / 25 : ℝ) • e₂ := by
    dsimp only [printedNumSystemTRHS]; rw [hd_s 0]
    have hx0 : X 0 0 0 = 2 := by simp [X]
    rw [hx0, deriv_const, deriv_const]; apply vec3_ext <;> simp; norm_num
  refine ⟨hpde, by rw [hd_s 0], hTt, hpr, ?_⟩
  rw [hTt, hpr]; intro h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
  simp at h1; norm_num at h1

/-- **Spatial derivative of the stretched tangent modulus**: along any curve satisfying
`‖X'(q)‖ = L₀(q) (x₁(q)² + r_c²)^{-ε / 2}` near `s` with `L₀(s) ≠ 0` and `0 < x₁(s)² + r_c²`,
`∂_s ‖T(s)‖ = (L₀'(s) / L₀(s) - ε x₁(s) T₁(s) / (x₁(s)² + r_c²)) ‖T(s)‖`. -/
theorem deriv_s_stretchedModulus {ε r_c : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 3)} {L₀ : ℝ → ℝ} {s : ℝ}
    (hL : DifferentiableAt ℝ L₀ s) (hX : DifferentiableAt ℝ X s)
    (hL0 : L₀ s ≠ 0) (hrc : 0 < X s 0 ^ 2 + r_c ^ 2)
    (hmod : ∀ᶠ q in nhds s, ‖deriv X q‖ = L₀ q * (X q 0 ^ 2 + r_c ^ 2) ^ (-ε / 2)) :
    deriv (fun q ↦ ‖deriv X q‖) s =
      (deriv L₀ s / L₀ s - ε * (X s 0 * deriv X s 0) / (X s 0 ^ 2 + r_c ^ 2)) * ‖deriv X s‖ := by
  have hd_x0 : HasDerivAt (fun q ↦ X q 0) (deriv X s 0) s := hasDerivAt_vec3_apply hX.hasDerivAt 0
  have hd_u : HasDerivAt (fun q ↦ X q 0 ^ 2 + r_c ^ 2) (2 * X s 0 * deriv X s 0) s :=
    ((hd_x0.pow 2).add_const (r_c ^ 2)).congr_deriv (by push_cast; ring)
  have hd_lhs := (hL.hasDerivAt.mul
    (hd_u.rpow_const (p := -ε / 2) (Or.inl hrc.ne'))).congr_of_eventuallyEq hmod
  rw [hd_lhs.deriv, hmod.self_of_nhds]
  dsimp only [Pi.pow_apply, Pi.add_apply]
  rw [show -ε / 2 - 1 = (-ε / 2) - 1 by ring, Real.rpow_sub hrc, Real.rpow_one]
  field_simp [hL0, hrc.ne']; ring

end CoupledTangentSystem

end Papers.arxiv_2305_08613

end
