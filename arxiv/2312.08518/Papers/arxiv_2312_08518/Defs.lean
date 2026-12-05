module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ridvan Ozdemir, Junshan Lin, "A rigorous
   mathematical theory for topological phases and edge modes in spring-mass mechanical systems",
   arXiv:2312.08518, https://arxiv.org/abs/2312.08518, DOI:
   https://doi.org/10.1098/rspa.2023.0910. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Tactic.Ring

/-!
# Definitions for Topological Phases and Edge Modes in Spring-Mass Systems

Shared mathematical definitions and API lemmas for the one-dimensional dimer spring-mass chain and
two-dimensional honeycomb spring-mass lattice studied in `arXiv:2312.08518`.

## Main declarations

* 1D periodic system: `springConstant1`, `springConstant2`, `blochCoeff1D`, `blochMatrix1D`,
  `band1DMinus`, `band1DPlus`, `blochEigvec1DPlus`, `blochEigvec1DMinus`, `bandGap1D`, `zakPhase`,
  `discreteZakPhase`.
* 1D interface system: `IsJoint1DSolution`, `IsEdgeMode1D`, `commonBandGap1D`,
  `transferMatrix1DR`, `transferMatrix1DL`, `transferEig1DRPlus`, `transferEig1DRMinus`,
  `transferEig1DLPlus`, `transferEig1DLMinus`, `transferVec1DR`, `transferVec1DL`.
* 2D periodic honeycomb system: `latticeVec1`, `latticeVec2`, `recipVec1`, `recipVec2`,
  `brillouinVertex`, `honeycombCoupling`, `honeycombMatrix`, `band2DMinus`, `band2DPlus`,
  `weightedInner2D`, `honeycombEigvecPlus`, `honeycombEigvecMinus`, `IsDiracPoint2D`,
  `continuousBerryPhase2D`, `discreteBerryPhaseCircle`, `discreteValleyChern`,
  `discreteBerryPhaseLoop`, `chernHelperF`, `chernRadiusR`.
* 2D interface honeycomb system: `IsJoint2DSolution`, `IsEdgeMode2D`, `bandGap2DLineVec`,
  `bandGap2DMinus`, `bandGap2DPlus`, `tau2D`, `sigma2D`, `z2D`, `xi2D`,
  `transferMatrix2DR`, `transferMatrix2DL`, `omegaSq1`, `omegaSq2`, `omegaSq3`, `omegaSq4`.

## Source correspondence

* Section 1 (`paper.tex:95-476`): 1D spring-mass chain, Zak phase, and 1D transfer matrices.
* Section 2 (`paper.tex:478-1092`): 2D honeycomb lattice, Dirac points, valley Chern numbers, and
  2D interface transfer matrices.

## Formalization notes

* `paperTransferMatrix1DL` records the literal `(2,2)` sign typo at `paper.tex:365`, whereas
  `transferMatrix1DL` uses the mathematically consistent `- (1 + γL) / (1 - γL)`.
* `IsLeftBulk2DLiteral` records the literal `- k(...)` sign and `p ≥ 1` indexing typos at
  `paper.tex:759-765`, whereas `IsJoint2DSolution` uses the physically consistent Hooke restoring
  signs (`+ k(...)`) for bulk indices `p ≥ 2` and `U_{-(p-1), q}^a`.
* `weightedInner2D` makes explicit the mass-weighted inner product from `paper.tex:555-559` used in
  the Berry phase and discrete valley Chern overlap formulas (`paper.tex:650, 716`).
* `discreteValleyChern` interprets `pmod 2π` in `paper.tex:650` as the centered principal residue
  `Real.Angle.toReal` in `(-π, π]`.
-/

public section

namespace Papers.arxiv_2312_08518

open Complex Real Matrix

/-! ### Helper constructors for 2D Euclidean vectors and 2x2 matrices -/

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from planar coordinates `(x, y)`. -/
noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma vec2_def (x y : ℝ) :
    vec2 x y = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y] := by rfl

@[simp]
lemma vec2_apply_zero (x y : ℝ) : vec2 x y 0 = x := by rfl

@[simp]
lemma vec2_apply_one (x y : ℝ) : vec2 x y 1 = y := by rfl

@[simp]
lemma vec2_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ + vec2 x₂ y₂ = vec2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec2_neg (x y : ℝ) : -vec2 x y = vec2 (-x) (-y) := by
  ext i
  fin_cases i <;> simp

@[simp]
lemma vec2_smul (c x y : ℝ) : c • vec2 x y = vec2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> simp [smul_eq_mul]

@[simp]
lemma vec2_inner (x₁ y₁ x₂ y₂ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

@[simp]
lemma vec2_norm_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, sq]

/-- Construct a `2 × 2` complex matrix from its entries without `!![...]` notation. -/
def mat2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

lemma mat2_def (a b c d : ℂ) :
    mat2 a b c d = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by rfl

@[simp]
lemma mat2_apply_00 (a b c d : ℂ) : mat2 a b c d 0 0 = a := by rfl

@[simp]
lemma mat2_apply_01 (a b c d : ℂ) : mat2 a b c d 0 1 = b := by rfl

@[simp]
lemma mat2_apply_10 (a b c d : ℂ) : mat2 a b c d 1 0 = c := by rfl

@[simp]
lemma mat2_apply_11 (a b c d : ℂ) : mat2 a b c d 1 1 = d := by rfl

@[simp]
lemma mat2_det (a b c d : ℂ) : (mat2 a b c d).det = a * d - b * c := by
  simp [Matrix.det_fin_two]

@[simp]
lemma mat2_mulVec_zero (a b c d : ℂ) (v : Fin 2 → ℂ) :
    (mat2 a b c d *ᵥ v) 0 = a * v 0 + b * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
lemma mat2_mulVec_one (a b c d : ℂ) (v : Fin 2 → ℂ) :
    (mat2 a b c d *ᵥ v) 1 = c * v 0 + d * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Construct a vector in `Fin 2 → ℂ` from two entries. -/
def cvec2 (u₀ u₁ : ℂ) : Fin 2 → ℂ := ![u₀, u₁]

lemma cvec2_def (u₀ u₁ : ℂ) : cvec2 u₀ u₁ = ![u₀, u₁] := by rfl

@[simp]
lemma cvec2_zero (u₀ u₁ : ℂ) : cvec2 u₀ u₁ 0 = u₀ := by rfl

@[simp]
lemma cvec2_one (u₀ u₁ : ℂ) : cvec2 u₀ u₁ 1 = u₁ := by rfl

@[simp]
lemma cvec2_smul (c u₀ u₁ : ℂ) : c • cvec2 u₀ u₁ = cvec2 (c * u₀) (c * u₁) := by
  ext i
  fin_cases i <;> simp

/-! ### Section 1: One-Dimensional Periodic Mechanical System -/

/-- Intra-cell spring constant `k₁ = k * (1 + γ)`. -/
def springConstant1 (k γ : ℝ) : ℝ := k * (1 + γ)

lemma springConstant1_def (k γ : ℝ) : springConstant1 k γ = k * (1 + γ) := by rfl

/-- Inter-cell spring constant `k₂ = k * (1 - γ)`. -/
def springConstant2 (k γ : ℝ) : ℝ := k * (1 - γ)

lemma springConstant2_def (k γ : ℝ) : springConstant2 k γ = k * (1 - γ) := by rfl

/-- Complex coupling coefficient `a(μ) = -(1 + γ) - (1 - γ) e^{i μ}` for the 1D Bloch system. -/
noncomputable def blochCoeff1D (γ μ : ℝ) : ℂ :=
  -((1 + γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * Complex.exp (Complex.I * μ)

lemma blochCoeff1D_def (γ μ : ℝ) :
    blochCoeff1D γ μ =
      -((1 + γ : ℝ) : ℂ) - ((1 - γ : ℝ) : ℂ) * Complex.exp (Complex.I * μ) := by rfl

/-- Bloch dynamical matrix `M(μ)` in the 1D eigenvalue problem `M(μ) v = ω² v`. -/
noncomputable def blochMatrix1D (γ μ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 2 (star (blochCoeff1D γ μ)) (blochCoeff1D γ μ) 2

lemma blochMatrix1D_def (γ μ : ℝ) :
    blochMatrix1D γ μ = mat2 2 (star (blochCoeff1D γ μ)) (blochCoeff1D γ μ) 2 := by rfl

/-- Lower frequency-squared band `λ₋(μ) = 2 - |a(μ)|` of the 1D system. -/
noncomputable def band1DMinus (γ μ : ℝ) : ℝ := 2 - ‖blochCoeff1D γ μ‖

lemma band1DMinus_def (γ μ : ℝ) : band1DMinus γ μ = 2 - ‖blochCoeff1D γ μ‖ := by rfl

/-- Upper frequency-squared band `λ₊(μ) = 2 + |a(μ)|` of the 1D system. -/
noncomputable def band1DPlus (γ μ : ℝ) : ℝ := 2 + ‖blochCoeff1D γ μ‖

lemma band1DPlus_def (γ μ : ℝ) : band1DPlus γ μ = 2 + ‖blochCoeff1D γ μ‖ := by rfl

/-- Normalized upper-band Bloch eigenvector `v₊(μ)` of the 1D system. -/
noncomputable def blochEigvec1DPlus (γ μ : ℝ) : Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    cvec2 (star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ)) 1

lemma blochEigvec1DPlus_def (γ μ : ℝ) :
    blochEigvec1DPlus γ μ = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      cvec2 (star (blochCoeff1D γ μ) / (‖blochCoeff1D γ μ‖ : ℂ)) 1 := by rfl

/-- Normalized lower-band Bloch eigenvector `v₋(μ)` of the 1D system. -/
noncomputable def blochEigvec1DMinus (γ μ : ℝ) : Fin 2 → ℂ :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    cvec2 (star (blochCoeff1D γ μ) / (-(‖blochCoeff1D γ μ‖ : ℂ))) 1

lemma blochEigvec1DMinus_def (γ μ : ℝ) :
    blochEigvec1DMinus γ μ = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      cvec2 (star (blochCoeff1D γ μ) / (-(‖blochCoeff1D γ μ‖ : ℂ))) 1 := by rfl

/-- Open band gap interval `I(γ) = (√(2(1 - |γ|)), √(2(1 + |γ|)))` of the 1D system. -/
noncomputable def bandGap1D (γ : ℝ) : Set ℝ :=
  Set.Ioo (Real.sqrt (2 * (1 - |γ|))) (Real.sqrt (2 * (1 + |γ|)))

lemma bandGap1D_def (γ : ℝ) :
    bandGap1D γ = Set.Ioo (Real.sqrt (2 * (1 - |γ|))) (Real.sqrt (2 * (1 + |γ|))) := by rfl

/-- Closed band gap interval `[√(2(1 - |γ|)), √(2(1 + |γ|))]` of the 1D system. -/
noncomputable def bandGap1DClosed (γ : ℝ) : Set ℝ :=
  Set.Icc (Real.sqrt (2 * (1 - |γ|))) (Real.sqrt (2 * (1 + |γ|)))

lemma bandGap1DClosed_def (γ : ℝ) :
    bandGap1DClosed γ = Set.Icc (Real.sqrt (2 * (1 - |γ|))) (Real.sqrt (2 * (1 + |γ|))) := by rfl

/-- Continuous Zak phase `θ^{Zak} = ∫_{-π}^π Re(i v(μ)^H v'(μ)) dμ`. -/
noncomputable def zakPhase (v : ℝ → (Fin 2 → ℂ)) : ℝ :=
  ∫ μ in (-Real.pi)..Real.pi,
    (Complex.I * (∑ i : Fin 2, star (v μ i) * deriv (fun x ↦ v x i) μ)).re

lemma zakPhase_def (v : ℝ → (Fin 2 → ℂ)) :
    zakPhase v = ∫ μ in (-Real.pi)..Real.pi,
      (Complex.I * (∑ i : Fin 2, star (v μ i) * deriv (fun x ↦ v x i) μ)).re := by rfl

/-- Discrete Zak phase `θ_N^{Zak} = - ∑_{n=-N}^{N-1} Im(log(v(μ_n)^H v(μ_{n+1})))`. -/
noncomputable def discreteZakPhase (v : ℝ → (Fin 2 → ℂ)) (N : ℕ) : ℝ :=
  -∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
    (Complex.log (∑ i : Fin 2,
      star (v ((n : ℝ) * Real.pi / N) i) * v (((n + 1 : ℤ) : ℝ) * Real.pi / N) i)).im

lemma discreteZakPhase_def (v : ℝ → (Fin 2 → ℂ)) (N : ℕ) :
    discreteZakPhase v N = -∑ n ∈ Finset.Ico (-(N : ℤ)) (N : ℤ),
      (Complex.log (∑ i : Fin 2,
        star (v ((n : ℝ) * Real.pi / N) i) *
          v (((n + 1 : ℤ) : ℝ) * Real.pi / N) i)).im := by rfl

/-! ### Section 1.2: 1D Joint Mechanical System and Transfer Matrices -/

/-- Common open band gap `I = I(γ_R) ∩ I(γ_L)` of two glued 1D periodic systems. -/
noncomputable def commonBandGap1D (γL γR : ℝ) : Set ℝ :=
  bandGap1D γR ∩ bandGap1D γL

lemma commonBandGap1D_def (γL γR : ℝ) :
    commonBandGap1D γL γR = bandGap1D γR ∩ bandGap1D γL := by rfl

/-- Common closed band gap `bandGap1DClosed γR ∩ bandGap1DClosed γL`. -/
noncomputable def commonBandGap1DClosed (γL γR : ℝ) : Set ℝ :=
  bandGap1DClosed γR ∩ bandGap1DClosed γL

lemma commonBandGap1DClosed_def (γL γR : ℝ) :
    commonBandGap1DClosed γL γR = bandGap1DClosed γR ∩ bandGap1DClosed γL := by rfl

/-- Governing ODE system for the 1D glued spring-mass chain (left bulk, right bulk, interface). -/
def IsJoint1DSolution (m k γL γR : ℝ) (Ua Ub : ℤ → ℝ → ℂ) : Prop :=
  let k1L : ℂ := springConstant1 k γL
  let k2L : ℂ := springConstant2 k γL
  let k1R : ℂ := springConstant1 k γR
  let k2R : ℂ := springConstant2 k γR
  let mc : ℂ := m
  (∀ j : ℤ, j ≠ 0 → Differentiable ℝ (Ua j) ∧ Differentiable ℝ (deriv (Ua j)) ∧
    Differentiable ℝ (Ub j) ∧ Differentiable ℝ (deriv (Ub j))) ∧
  (∀ j : ℤ, 2 ≤ j → ∀ t : ℝ,
    mc * deriv (deriv (Ua (-j + 1))) t + k1L * (Ua (-j + 1) t - Ub (-j + 1) t) +
      k2L * (Ua (-j + 1) t - Ub (-j) t) = 0 ∧
    mc * deriv (deriv (Ub (-j))) t + k2L * (Ub (-j) t - Ua (-j + 1) t) +
      k1L * (Ub (-j) t - Ua (-j) t) = 0) ∧
  (∀ j : ℤ, 2 ≤ j → ∀ t : ℝ,
    mc * deriv (deriv (Ua j)) t + k1R * (Ua j t - Ub j t) +
      k2R * (Ua j t - Ub (j - 1) t) = 0 ∧
    mc * deriv (deriv (Ub (j - 1))) t + k2R * (Ub (j - 1) t - Ua j t) +
      k1R * (Ub (j - 1) t - Ua (j - 1) t) = 0) ∧
  (∀ t : ℝ,
    mc * deriv (deriv (Ua 1)) t + k1R * (Ua 1 t - Ub 1 t) +
      k2L * (Ua 1 t - Ub (-1) t) = 0 ∧
    mc * deriv (deriv (Ub (-1))) t + k2L * (Ub (-1) t - Ua 1 t) +
      k1L * (Ub (-1) t - Ua (-1) t) = 0)

lemma isJoint1DSolution_def (m k γL γR : ℝ) (Ua Ub : ℤ → ℝ → ℂ) :
    IsJoint1DSolution m k γL γR Ua Ub ↔
      let k1L : ℂ := springConstant1 k γL
      let k2L : ℂ := springConstant2 k γL
      let k1R : ℂ := springConstant1 k γR
      let k2R : ℂ := springConstant2 k γR
      let mc : ℂ := m
      (∀ j : ℤ, j ≠ 0 → Differentiable ℝ (Ua j) ∧ Differentiable ℝ (deriv (Ua j)) ∧
        Differentiable ℝ (Ub j) ∧ Differentiable ℝ (deriv (Ub j))) ∧
      (∀ j : ℤ, 2 ≤ j → ∀ t : ℝ,
        mc * deriv (deriv (Ua (-j + 1))) t + k1L * (Ua (-j + 1) t - Ub (-j + 1) t) +
          k2L * (Ua (-j + 1) t - Ub (-j) t) = 0 ∧
        mc * deriv (deriv (Ub (-j))) t + k2L * (Ub (-j) t - Ua (-j + 1) t) +
          k1L * (Ub (-j) t - Ua (-j) t) = 0) ∧
      (∀ j : ℤ, 2 ≤ j → ∀ t : ℝ,
        mc * deriv (deriv (Ua j)) t + k1R * (Ua j t - Ub j t) +
          k2R * (Ua j t - Ub (j - 1) t) = 0 ∧
        mc * deriv (deriv (Ub (j - 1))) t + k2R * (Ub (j - 1) t - Ua j t) +
          k1R * (Ub (j - 1) t - Ua (j - 1) t) = 0) ∧
      (∀ t : ℝ,
        mc * deriv (deriv (Ua 1)) t + k1R * (Ua 1 t - Ub 1 t) +
          k2L * (Ua 1 t - Ub (-1) t) = 0 ∧
        mc * deriv (deriv (Ub (-1))) t + k2L * (Ub (-1) t - Ua 1 t) +
          k1L * (Ub (-1) t - Ua (-1) t) = 0) := Iff.rfl

/-- Edge mode of the 1D glued system: a nontrivial joint solution decaying as `j → ±∞`. -/
def IsEdgeMode1D (m k γL γR : ℝ) (Ua Ub : ℤ → ℝ → ℂ) : Prop :=
  IsJoint1DSolution m k γL γR Ua Ub ∧
  (∃ j : ℤ, j ≠ 0 ∧ ∃ t : ℝ, Ua j t ≠ 0 ∨ Ub j t ≠ 0) ∧
  (∀ t : ℝ,
    Filter.Tendsto (fun j : ℕ ↦ ‖Ua j t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun j : ℕ ↦ ‖Ub j t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun j : ℕ ↦ ‖Ua (-(j : ℤ)) t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun j : ℕ ↦ ‖Ub (-(j : ℤ)) t‖) Filter.atTop (nhds 0))

lemma isEdgeMode1D_def (m k γL γR : ℝ) (Ua Ub : ℤ → ℝ → ℂ) :
    IsEdgeMode1D m k γL γR Ua Ub ↔
      IsJoint1DSolution m k γL γR Ua Ub ∧
      (∃ j : ℤ, j ≠ 0 ∧ ∃ t : ℝ, Ua j t ≠ 0 ∨ Ub j t ≠ 0) ∧
      (∀ t : ℝ,
        Filter.Tendsto (fun j : ℕ ↦ ‖Ua j t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun j : ℕ ↦ ‖Ub j t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun j : ℕ ↦ ‖Ua (-(j : ℤ)) t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun j : ℕ ↦ ‖Ub (-(j : ℤ)) t‖) Filter.atTop (nhds 0)) := Iff.rfl

/-- Right-half 1D transfer matrix `T_R` satisfying `T_R u_{j-1} = u_j`. -/
noncomputable def transferMatrix1DR (γR ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let om : ℂ := 2 - ω ^ 2
  let gR : ℂ := γR
  mat2
    (-(1 + gR) / (1 - gR)) (om / (1 - gR))
    (-om / (1 - gR)) ((om ^ 2 - (1 - gR) ^ 2) / (1 - gR ^ 2))

lemma transferMatrix1DR_def (γR ω : ℝ) :
    transferMatrix1DR γR ω =
      let om : ℂ := 2 - ω ^ 2
      let gR : ℂ := γR
      mat2
        (-(1 + gR) / (1 - gR)) (om / (1 - gR))
        (-om / (1 - gR)) ((om ^ 2 - (1 - gR) ^ 2) / (1 - gR ^ 2)) := by rfl

/-- Left-half 1D transfer matrix `T_L` satisfying `T_L u_{-j+1} = u_{-j}` (with repaired `(2,2)`
sign `-(1 + γ_L) / (1 - γ_L)`). -/
noncomputable def transferMatrix1DL (γL ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let om : ℂ := 2 - ω ^ 2
  let gL : ℂ := γL
  mat2
    ((om ^ 2 - (1 - gL) ^ 2) / (1 - gL ^ 2)) (-om / (1 - gL))
    (om / (1 - gL)) (-(1 + gL) / (1 - gL))

lemma transferMatrix1DL_def (γL ω : ℝ) :
    transferMatrix1DL γL ω =
      let om : ℂ := 2 - ω ^ 2
      let gL : ℂ := γL
      mat2
        ((om ^ 2 - (1 - gL) ^ 2) / (1 - gL ^ 2)) (-om / (1 - gL))
        (om / (1 - gL)) (-(1 + gL) / (1 - gL)) := by rfl

/-- Literal 1D left transfer matrix printed in the source (`+(1 + γ_L) / (1 - γ_L)` typo). -/
noncomputable def paperTransferMatrix1DL (γL ω : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let om : ℂ := 2 - ω ^ 2
  let gL : ℂ := γL
  mat2
    ((om ^ 2 - (1 - gL) ^ 2) / (1 - gL ^ 2)) (-om / (1 - gL))
    (om / (1 - gL)) ((1 + gL) / (1 - gL))

lemma paperTransferMatrix1DL_def (γL ω : ℝ) :
    paperTransferMatrix1DL γL ω =
      let om : ℂ := 2 - ω ^ 2
      let gL : ℂ := γL
      mat2
        ((om ^ 2 - (1 - gL) ^ 2) / (1 - gL ^ 2)) (-om / (1 - gL))
        (om / (1 - gL)) ((1 + gL) / (1 - gL)) := by rfl

/-- Real eigenvalue `λ_{+,R}` (with `|λ_{+,R}| < 1` in the band gap) of `T_R`. -/
noncomputable def transferEig1DRPlus (γR ω : ℝ) : ℝ :=
  ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2 +
    Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2))) / (2 * (1 - γR ^ 2))

lemma transferEig1DRPlus_def (γR ω : ℝ) :
    transferEig1DRPlus γR ω =
      ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2 +
        Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2))) /
      (2 * (1 - γR ^ 2)) := by rfl

/-- Real eigenvalue `λ_{-,R}` of `T_R`. -/
noncomputable def transferEig1DRMinus (γR ω : ℝ) : ℝ :=
  ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2 -
    Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2))) / (2 * (1 - γR ^ 2))

lemma transferEig1DRMinus_def (γR ω : ℝ) :
    transferEig1DRMinus γR ω =
      ((2 - ω ^ 2) ^ 2 - (1 - γR) ^ 2 - (1 + γR) ^ 2 -
        Real.sqrt (ω ^ 2 * (ω ^ 2 - 4) * ((2 - ω ^ 2) ^ 2 - 4 * γR ^ 2))) /
      (2 * (1 - γR ^ 2)) := by rfl

/-- Real eigenvalue `λ_{+,L}` (with `|λ_{+,L}| < 1` in the band gap) of `T_L`. -/
noncomputable def transferEig1DLPlus (γL ω : ℝ) : ℝ :=
  transferEig1DRPlus γL ω

lemma transferEig1DLPlus_def (γL ω : ℝ) :
    transferEig1DLPlus γL ω = transferEig1DRPlus γL ω := by rfl

/-- Real eigenvalue `λ_{-,L}` of `T_L`. -/
noncomputable def transferEig1DLMinus (γL ω : ℝ) : ℝ :=
  transferEig1DRMinus γL ω

lemma transferEig1DLMinus_def (γL ω : ℝ) :
    transferEig1DLMinus γL ω = transferEig1DRMinus γL ω := by rfl

/-- Right decaying eigenvector `e_R` of `T_R` corresponding to `transferEig1DRPlus`. -/
noncomputable def transferVec1DR (γR ω : ℝ) : Fin 2 → ℂ :=
  cvec2 (2 - ω ^ 2 : ℝ) (1 + γR + (1 - γR) * transferEig1DRPlus γR ω : ℝ)

lemma transferVec1DR_def (γR ω : ℝ) :
    transferVec1DR γR ω =
      cvec2 (2 - ω ^ 2 : ℝ) (1 + γR + (1 - γR) * transferEig1DRPlus γR ω : ℝ) := by rfl

/-- Left decaying eigenvector `e_L` of `T_L` corresponding to `transferEig1DLPlus`. -/
noncomputable def transferVec1DL (γL ω : ℝ) : Fin 2 → ℂ :=
  cvec2 (1 + γL + (1 - γL) * transferEig1DLPlus γL ω : ℝ) (2 - ω ^ 2 : ℝ)

lemma transferVec1DL_def (γL ω : ℝ) :
    transferVec1DL γL ω =
      cvec2 (1 + γL + (1 - γL) * transferEig1DLPlus γL ω : ℝ) (2 - ω ^ 2 : ℝ) := by rfl

/-! ### Section 2.1: Two-Dimensional Honeycomb Lattice, Dirac Points, and Valley Chern Number -/

/-- Direct lattice vector `a₁ = a (1, 0)`. -/
noncomputable def latticeVec1 (a : ℝ) : EuclideanSpace ℝ (Fin 2) := vec2 a 0

lemma latticeVec1_def (a : ℝ) : latticeVec1 a = vec2 a 0 := by rfl

/-- Direct lattice vector `a₂ = a (1/2, √3/2)`. -/
noncomputable def latticeVec2 (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (a / 2) (a * Real.sqrt 3 / 2)

lemma latticeVec2_def (a : ℝ) : latticeVec2 a = vec2 (a / 2) (a * Real.sqrt 3 / 2) := by rfl

/-- Reciprocal lattice vector `b₁ = (2π/a) (1, -1/√3)`. -/
noncomputable def recipVec1 (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 (2 * Real.pi / a) (-(2 * Real.pi / (a * Real.sqrt 3)))

lemma recipVec1_def (a : ℝ) :
    recipVec1 a = vec2 (2 * Real.pi / a) (-(2 * Real.pi / (a * Real.sqrt 3))) := by rfl

/-- Reciprocal lattice vector `b₂ = (2π/a) (0, 2/√3)`. -/
noncomputable def recipVec2 (a : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  vec2 0 (4 * Real.pi / (a * Real.sqrt 3))

lemma recipVec2_def (a : ℝ) :
    recipVec2 a = vec2 0 (4 * Real.pi / (a * Real.sqrt 3)) := by rfl

/-- Six vertices `K₁, ..., K₆` (indexed `0..5`) of the hexagonal Brillouin zone. -/
noncomputable def brillouinVertex (a : ℝ) : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => vec2 (4 * Real.pi / (3 * a)) 0
  | 1 => vec2 (2 * Real.pi / (3 * a)) (2 * Real.pi / (a * Real.sqrt 3))
  | 2 => vec2 (-(2 * Real.pi / (3 * a))) (2 * Real.pi / (a * Real.sqrt 3))
  | 3 => vec2 (-(4 * Real.pi / (3 * a))) 0
  | 4 => vec2 (-(2 * Real.pi / (3 * a))) (-(2 * Real.pi / (a * Real.sqrt 3)))
  | 5 => vec2 (2 * Real.pi / (3 * a)) (-(2 * Real.pi / (a * Real.sqrt 3)))

lemma brillouinVertex_def (a : ℝ) :
    brillouinVertex a = fun
      | 0 => vec2 (4 * Real.pi / (3 * a)) 0
      | 1 => vec2 (2 * Real.pi / (3 * a)) (2 * Real.pi / (a * Real.sqrt 3))
      | 2 => vec2 (-(2 * Real.pi / (3 * a))) (2 * Real.pi / (a * Real.sqrt 3))
      | 3 => vec2 (-(4 * Real.pi / (3 * a))) 0
      | 4 => vec2 (-(2 * Real.pi / (3 * a))) (-(2 * Real.pi / (a * Real.sqrt 3)))
      | 5 => vec2 (2 * Real.pi / (3 * a)) (-(2 * Real.pi / (a * Real.sqrt 3))) := by rfl

/-- Honeycomb Bloch coupling `d(κ) = -1 - e^{i κ·a₁} - e^{i κ·a₂}`. -/
noncomputable def honeycombCoupling (a : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  -1 - Complex.exp (Complex.I * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec1 a)) -
    Complex.exp (Complex.I * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec2 a))

lemma honeycombCoupling_def (a : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombCoupling a κ =
      -1 - Complex.exp (Complex.I * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec1 a)) -
        Complex.exp (Complex.I * @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ κ (latticeVec2 a)) := by rfl

/-- Honeycomb Bloch dynamical matrix `M(κ)` with mass contrast `β ∈ (-1, 1)`. -/
noncomputable def honeycombMatrix (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  mat2
    ((3 / (1 + β) : ℝ) : ℂ) (star (honeycombCoupling a κ) / ((1 + β : ℝ) : ℂ))
    (honeycombCoupling a κ / ((1 - β : ℝ) : ℂ)) ((3 / (1 - β) : ℝ) : ℂ)

lemma honeycombMatrix_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombMatrix a β κ = mat2
      ((3 / (1 + β) : ℝ) : ℂ) (star (honeycombCoupling a κ) / ((1 + β : ℝ) : ℂ))
      (honeycombCoupling a κ / ((1 - β : ℝ) : ℂ)) ((3 / (1 - β) : ℝ) : ℂ) := by rfl

/-- Lower eigenvalue band `λ₋(κ)` of the 2D honeycomb Bloch matrix. -/
noncomputable def band2DMinus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 / (1 - β ^ 2) -
    Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2))

lemma band2DMinus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    band2DMinus a β κ = 3 / (1 - β ^ 2) -
      Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2)) := by rfl

/-- Upper eigenvalue band `λ₊(κ)` of the 2D honeycomb Bloch matrix. -/
noncomputable def band2DPlus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 / (1 - β ^ 2) +
    Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2))

lemma band2DPlus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    band2DPlus a β κ = 3 / (1 - β ^ 2) +
      Real.sqrt (9 * β ^ 2 / (1 - β ^ 2) ^ 2 + ‖honeycombCoupling a κ‖ ^ 2 / (1 - β ^ 2)) := by rfl

/-- Mass-weighted inner product `⟨u, v⟩_{W_β} = (1 + β) u₀^* v₀ + (1 - β) u₁^* v₁`. -/
def weightedInner2D (β : ℝ) (u v : Fin 2 → ℂ) : ℂ :=
  ((1 + β : ℝ) : ℂ) * star (u 0) * v 0 + ((1 - β : ℝ) : ℂ) * star (u 1) * v 1

lemma weightedInner2D_def (β : ℝ) (u v : Fin 2 → ℂ) :
    weightedInner2D β u v =
      ((1 + β : ℝ) : ℂ) * star (u 0) * v 0 + ((1 - β : ℝ) : ℂ) * star (u 1) * v 1 := by rfl

/-- Unnormalized upper-band eigenvector before `χ₊` scaling. -/
noncomputable def honeycombRawVecPlus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  cvec2 (-(star (honeycombCoupling a κ)) / ((3 - band2DPlus a β κ * (1 + β) : ℝ) : ℂ)) 1

lemma honeycombRawVecPlus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombRawVecPlus a β κ =
      cvec2 (-(star (honeycombCoupling a κ)) / ((3 - band2DPlus a β κ * (1 + β) : ℝ) : ℂ)) 1 := by
  rfl

/-- Unnormalized lower-band eigenvector before `χ₋` scaling. -/
noncomputable def honeycombRawVecMinus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  cvec2 (-(star (honeycombCoupling a κ)) / ((3 - band2DMinus a β κ * (1 + β) : ℝ) : ℂ)) 1

lemma honeycombRawVecMinus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombRawVecMinus a β κ =
      cvec2 (-(star (honeycombCoupling a κ)) / ((3 - band2DMinus a β κ * (1 + β) : ℝ) : ℂ)) 1 := by
  rfl

/-- Positive normalization constant `χ₊(κ)` enforcing `⟨v₊(κ), v₊(κ)⟩_{W_β} = 1`. -/
noncomputable def honeycombNormConstPlus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (weightedInner2D β (honeycombRawVecPlus a β κ) (honeycombRawVecPlus a β κ)).re

lemma honeycombNormConstPlus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombNormConstPlus a β κ =
      Real.sqrt (weightedInner2D β (honeycombRawVecPlus a β κ) (honeycombRawVecPlus a β κ)).re := by
  rfl

/-- Positive normalization constant `χ₋(κ)` enforcing `⟨v₋(κ), v₋(κ)⟩_{W_β} = 1`. -/
noncomputable def honeycombNormConstMinus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (weightedInner2D β (honeycombRawVecMinus a β κ) (honeycombRawVecMinus a β κ)).re

lemma honeycombNormConstMinus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombNormConstMinus a β κ =
      Real.sqrt
        (weightedInner2D β (honeycombRawVecMinus a β κ) (honeycombRawVecMinus a β κ)).re := by
  rfl

/-- Normalized upper-band eigenvector `v₊(κ)` with `⟨v₊(κ), v₊(κ)⟩_{W_β} = 1`. -/
noncomputable def honeycombEigvecPlus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  ((1 / honeycombNormConstPlus a β κ : ℝ) : ℂ) • honeycombRawVecPlus a β κ

lemma honeycombEigvecPlus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombEigvecPlus a β κ =
      ((1 / honeycombNormConstPlus a β κ : ℝ) : ℂ) • honeycombRawVecPlus a β κ := by rfl

/-- Normalized lower-band eigenvector `v₋(κ)` with `⟨v₋(κ), v₋(κ)⟩_{W_β} = 1`. -/
noncomputable def honeycombEigvecMinus (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  ((1 / honeycombNormConstMinus a β κ : ℝ) : ℂ) • honeycombRawVecMinus a β κ

lemma honeycombEigvecMinus_def (a β : ℝ) (κ : EuclideanSpace ℝ (Fin 2)) :
    honeycombEigvecMinus a β κ =
      ((1 / honeycombNormConstMinus a β κ : ℝ) : ℂ) • honeycombRawVecMinus a β κ := by rfl

/-- Dirac point condition for `(κ*, λ*)`: conical intersection of `λ₊`, `λ₋` of multiplicity 2. -/
def IsDiracPoint2D (a β : ℝ) (κStar : EuclideanSpace ℝ (Fin 2)) (lamStar : ℝ) : Prop :=
  band2DPlus a β κStar = lamStar ∧
  band2DMinus a β κStar = lamStar ∧
  (∃ α > 0,
    Asymptotics.IsBigO (nhds κStar)
      (fun κ ↦ band2DPlus a β κ - lamStar - α * ‖κ - κStar‖)
      (fun κ ↦ ‖κ - κStar‖ ^ 2) ∧
    Asymptotics.IsBigO (nhds κStar)
      (fun κ ↦ band2DMinus a β κ - lamStar + α * ‖κ - κStar‖)
      (fun κ ↦ ‖κ - κStar‖ ^ 2)) ∧
  honeycombMatrix a β κStar = (lamStar : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)

lemma isDiracPoint2D_def (a β : ℝ) (κStar : EuclideanSpace ℝ (Fin 2)) (lamStar : ℝ) :
    IsDiracPoint2D a β κStar lamStar ↔
      band2DPlus a β κStar = lamStar ∧
      band2DMinus a β κStar = lamStar ∧
      (∃ α > 0,
        Asymptotics.IsBigO (nhds κStar)
          (fun κ ↦ band2DPlus a β κ - lamStar - α * ‖κ - κStar‖)
          (fun κ ↦ ‖κ - κStar‖ ^ 2) ∧
        Asymptotics.IsBigO (nhds κStar)
          (fun κ ↦ band2DMinus a β κ - lamStar + α * ‖κ - κStar‖)
          (fun κ ↦ ‖κ - κStar‖ ^ 2)) ∧
      honeycombMatrix a β κStar = (lamStar : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by rfl

/-- Continuous Berry phase along a parameterized curve `γ : ℝ → ℝ²` on `[t₀, t₁]`. -/
noncomputable def continuousBerryPhase2D (β : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁,
    (Complex.I * weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)).re

lemma continuousBerryPhase2D_def (β : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ) (t₀ t₁ : ℝ) :
    continuousBerryPhase2D β γ v t₀ t₁ = ∫ t in t₀..t₁,
      (Complex.I * weightedInner2D β (v (γ t)) (fun i ↦ deriv (fun s ↦ v (γ s) i) t)).re := by
  rfl

/-- Sampling offset `κ_j = r (cos θ_j, sin θ_j)` with `θ_j = -π + (j - 1) 2π / N` (`1`-indexed
as in the source formula, so `j = 1` corresponds to `-π`). -/
noncomputable def circleOffset (r : ℝ) (N j : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  let θ := -Real.pi + ((j : ℝ) - 1) * (2 * Real.pi / N)
  vec2 (r * Real.cos θ) (r * Real.sin θ)

lemma circleOffset_def (r : ℝ) (N j : ℕ) :
    circleOffset r N j =
      let θ := -Real.pi + ((j : ℝ) - 1) * (2 * Real.pi / N)
      vec2 (r * Real.cos θ) (r * Real.sin θ) := by rfl

/-- Raw discrete Berry phase sum around a circle of radius `r` centered at `K`. -/
noncomputable def discreteBerryPhaseCircle (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 N,
    (Complex.log (weightedInner2D β
      (v (K + circleOffset r N j)) (v (K + circleOffset r N (j + 1))))).im

lemma discreteBerryPhaseCircle_def (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    discreteBerryPhaseCircle β v K r N =
      ∑ j ∈ Finset.Icc 1 N,
        (Complex.log (weightedInner2D β
          (v (K + circleOffset r N j)) (v (K + circleOffset r N (j + 1))))).im := by rfl

/-- Discrete valley Chern number `C^N_{K,ν} = -(Im(∑ log ⟨v_j, v_{j+1}⟩) mod 2π) / (2π)`, where
`mod 2π` denotes the centered principal residue in `(-π, π]`. -/
noncomputable def discreteValleyChern (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) : ℝ :=
  -(((discreteBerryPhaseCircle β v K r N : Real.Angle).toReal) / (2 * Real.pi))

lemma discreteValleyChern_def (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N : ℕ) :
    discreteValleyChern β v K r N =
      -(((discreteBerryPhaseCircle β v K r N : Real.Angle).toReal) / (2 * Real.pi)) := by rfl

/-- Discrete Berry phase around an arbitrary `N`-point closed loop `pts`. -/
noncomputable def discreteBerryPhaseLoop (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (pts : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) : ℝ :=
  -∑ j ∈ Finset.range N, (Complex.log (weightedInner2D β (v (pts j)) (v (pts (j + 1))))).im

lemma discreteBerryPhaseLoop_def (β : ℝ) (v : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℂ)
    (pts : ℕ → EuclideanSpace ℝ (Fin 2)) (N : ℕ) :
    discreteBerryPhaseLoop β v pts N =
      -∑ j ∈ Finset.range N,
        (Complex.log (weightedInner2D β (v (pts j)) (v (pts (j + 1))))).im := by rfl

/-- Positive function `f_j(β)` in the overlap formula for adjacent eigenvectors on a circle. -/
noncomputable def chernHelperF (a β : ℝ) (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ) : ℝ :=
  let d₁ := honeycombCoupling a (K + circleOffset r N j)
  let d₂ := honeycombCoupling a (K + circleOffset r N (j + 1))
  ((3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₁‖ ^ 2)) *
    (3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₂‖ ^ 2))) / (‖d₁‖ * ‖d₂‖)

lemma chernHelperF_def (a β : ℝ) (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ) :
    chernHelperF a β K r N j =
      let d₁ := honeycombCoupling a (K + circleOffset r N j)
      let d₂ := honeycombCoupling a (K + circleOffset r N (j + 1))
      ((3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₁‖ ^ 2)) *
        (3 * β + Real.sqrt (9 * β ^ 2 + (1 - β ^ 2) * ‖d₂‖ ^ 2))) / (‖d₁‖ * ‖d₂‖) := by rfl

/-- Ratio `r_j(β) = (1 - β²) / f_j(β)` controlling the phase shift in the overlap identity. -/
noncomputable def chernRadiusR (a β : ℝ) (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ) : ℝ :=
  (1 - β ^ 2) / chernHelperF a β K r N j

lemma chernRadiusR_def (a β : ℝ) (K : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (N j : ℕ) :
    chernRadiusR a β K r N j = (1 - β ^ 2) / chernHelperF a β K r N j := by rfl

/-! ### Section 2.2: Two-Dimensional Glued Honeycomb Interface System -/

/-- Governing ODE system for the 2D glued honeycomb lattice with mass contrast `β` (repaired
Hooke signs `+ k` in the left bulk for `p ≥ 2` and `U_{-(p-1), q}^a`). -/
def IsJoint2DSolution (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) : Prop :=
  let ma : ℂ := m * (1 + β)
  let mb : ℂ := m * (1 - β)
  let kc : ℂ := k
  (∀ p q : ℤ, p ≠ 0 → Differentiable ℝ (Ua p q) ∧ Differentiable ℝ (deriv (Ua p q)) ∧
    Differentiable ℝ (Ub p q) ∧ Differentiable ℝ (deriv (Ub p q))) ∧
  (∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
    ma * deriv (deriv (Ua (-p) q)) t +
      kc * (Ua (-p) q t - Ub (-p) q t) +
      kc * (Ua (-p) q t - Ub (-(p - 1)) q t) +
      kc * (Ua (-p) q t - Ub (-p) (q + 1) t) = 0 ∧
    mb * deriv (deriv (Ub (-(p - 1)) q)) t +
      kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) q t) +
      kc * (Ub (-(p - 1)) q t - Ua (-p) q t) +
      kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) (q - 1) t) = 0) ∧
  (∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
    ma * deriv (deriv (Ua p q)) t +
      kc * (Ua p q t - Ub (p - 1) q t) +
      kc * (Ua p q t - Ub p (q - 1) t) +
      kc * (Ua p q t - Ub p q t) = 0 ∧
    mb * deriv (deriv (Ub (p - 1) q)) t +
      kc * (Ub (p - 1) q t - Ua (p - 1) q t) +
      kc * (Ub (p - 1) q t - Ua p q t) +
      kc * (Ub (p - 1) q t - Ua (p - 1) (q + 1) t) = 0) ∧
  (∀ q : ℤ, ∀ t : ℝ,
    ma * deriv (deriv (Ua 1 q)) t +
      kc * (Ua 1 q t - Ua (-1) q t) +
      kc * (Ua 1 q t - Ub 1 (q - 1) t) +
      kc * (Ua 1 q t - Ub 1 q t) = 0 ∧
    ma * deriv (deriv (Ua (-1) q)) t +
      kc * (Ua (-1) q t - Ua 1 q t) +
      kc * (Ua (-1) q t - Ub (-1) (q + 1) t) +
      kc * (Ua (-1) q t - Ub (-1) q t) = 0)

lemma isJoint2DSolution_def (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) :
    IsJoint2DSolution m k β Ua Ub ↔
      let ma : ℂ := m * (1 + β)
      let mb : ℂ := m * (1 - β)
      let kc : ℂ := k
      (∀ p q : ℤ, p ≠ 0 → Differentiable ℝ (Ua p q) ∧ Differentiable ℝ (deriv (Ua p q)) ∧
        Differentiable ℝ (Ub p q) ∧ Differentiable ℝ (deriv (Ub p q))) ∧
      (∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
        ma * deriv (deriv (Ua (-p) q)) t +
          kc * (Ua (-p) q t - Ub (-p) q t) +
          kc * (Ua (-p) q t - Ub (-(p - 1)) q t) +
          kc * (Ua (-p) q t - Ub (-p) (q + 1) t) = 0 ∧
        mb * deriv (deriv (Ub (-(p - 1)) q)) t +
          kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) q t) +
          kc * (Ub (-(p - 1)) q t - Ua (-p) q t) +
          kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) (q - 1) t) = 0) ∧
      (∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
        ma * deriv (deriv (Ua p q)) t +
          kc * (Ua p q t - Ub (p - 1) q t) +
          kc * (Ua p q t - Ub p (q - 1) t) +
          kc * (Ua p q t - Ub p q t) = 0 ∧
        mb * deriv (deriv (Ub (p - 1) q)) t +
          kc * (Ub (p - 1) q t - Ua (p - 1) q t) +
          kc * (Ub (p - 1) q t - Ua p q t) +
          kc * (Ub (p - 1) q t - Ua (p - 1) (q + 1) t) = 0) ∧
      (∀ q : ℤ, ∀ t : ℝ,
        ma * deriv (deriv (Ua 1 q)) t +
          kc * (Ua 1 q t - Ua (-1) q t) +
          kc * (Ua 1 q t - Ub 1 (q - 1) t) +
          kc * (Ua 1 q t - Ub 1 q t) = 0 ∧
        ma * deriv (deriv (Ua (-1) q)) t +
          kc * (Ua (-1) q t - Ua 1 q t) +
          kc * (Ua (-1) q t - Ub (-1) (q + 1) t) +
          kc * (Ua (-1) q t - Ub (-1) q t) = 0) := by rfl

/-- Literal left-bulk equations as printed in `paper.tex:762-763` (with `- k(...)` signs). -/
def IsLeftBulk2DLiteral (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) : Prop :=
  let ma : ℂ := m * (1 + β)
  let mb : ℂ := m * (1 - β)
  let kc : ℂ := k
  ∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
    ma * deriv (deriv (Ua (-p) q)) t +
      kc * (Ua (-p) q t - Ub (-p) q t) -
      kc * (Ua (-p) q t - Ub (-(p - 1)) q t) -
      kc * (Ua (-p) q t - Ub (-p) (q + 1) t) = 0 ∧
    mb * deriv (deriv (Ub (-(p - 1)) q)) t +
      kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) (q - 1) t) -
      kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) q t) -
      kc * (Ub (-(p - 1)) q t - Ua (-p) q t) = 0

lemma isLeftBulk2DLiteral_def (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) :
    IsLeftBulk2DLiteral m k β Ua Ub ↔
      let ma : ℂ := m * (1 + β)
      let mb : ℂ := m * (1 - β)
      let kc : ℂ := k
      ∀ p : ℤ, 2 ≤ p → ∀ q : ℤ, ∀ t : ℝ,
        ma * deriv (deriv (Ua (-p) q)) t +
          kc * (Ua (-p) q t - Ub (-p) q t) -
          kc * (Ua (-p) q t - Ub (-(p - 1)) q t) -
          kc * (Ua (-p) q t - Ub (-p) (q + 1) t) = 0 ∧
        mb * deriv (deriv (Ub (-(p - 1)) q)) t +
          kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) (q - 1) t) -
          kc * (Ub (-(p - 1)) q t - Ua (-(p - 1)) q t) -
          kc * (Ub (-(p - 1)) q t - Ua (-p) q t) = 0 := by rfl

/-- Edge mode of the 2D glued honeycomb system: nontrivial joint solution decaying as
`p → ±∞`. -/
def IsEdgeMode2D (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) : Prop :=
  IsJoint2DSolution m k β Ua Ub ∧
  (∃ p q : ℤ, p ≠ 0 ∧ ∃ t : ℝ, Ua p q t ≠ 0 ∨ Ub p q t ≠ 0) ∧
  (∀ q : ℤ, ∀ t : ℝ,
    Filter.Tendsto (fun p : ℕ ↦ ‖Ua p q t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun p : ℕ ↦ ‖Ub p q t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun p : ℕ ↦ ‖Ua (-(p : ℤ)) q t‖) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun p : ℕ ↦ ‖Ub (-(p : ℤ)) q t‖) Filter.atTop (nhds 0))

lemma isEdgeMode2D_def (m k β : ℝ) (Ua Ub : ℤ → ℤ → ℝ → ℂ) :
    IsEdgeMode2D m k β Ua Ub ↔
      IsJoint2DSolution m k β Ua Ub ∧
      (∃ p q : ℤ, p ≠ 0 ∧ ∃ t : ℝ, Ua p q t ≠ 0 ∨ Ub p q t ≠ 0) ∧
      (∀ q : ℤ, ∀ t : ℝ,
        Filter.Tendsto (fun p : ℕ ↦ ‖Ua p q t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun p : ℕ ↦ ‖Ub p q t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun p : ℕ ↦ ‖Ua (-(p : ℤ)) q t‖) Filter.atTop (nhds 0) ∧
        Filter.Tendsto (fun p : ℕ ↦ ‖Ub (-(p : ℤ)) q t‖) Filter.atTop (nhds 0)) := by rfl

/-- Wavevector line `κ̃(k₁) = k₁ b₁ + (k_|| a² / (2π)) b₂` parallel to `b₁`. -/
noncomputable def bandGap2DLineVec (a kPar k₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  k₁ • recipVec1 a + (kPar * a ^ 2 / (2 * Real.pi)) • recipVec2 a

lemma bandGap2DLineVec_def (a kPar k₁ : ℝ) :
    bandGap2DLineVec a kPar k₁ =
      k₁ • recipVec1 a + (kPar * a ^ 2 / (2 * Real.pi)) • recipVec2 a := by rfl

/-- Projected lower band maximum `λ₋(k_||) = sup_{k₁ ∈ (0,1)} λ₋(κ̃(k₁))`. -/
noncomputable def bandGap2DMinus (a β kPar : ℝ) : ℝ :=
  sSup ((fun k₁ ↦ band2DMinus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1)

lemma bandGap2DMinus_def (a β kPar : ℝ) :
    bandGap2DMinus a β kPar =
      sSup ((fun k₁ ↦ band2DMinus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1) := by rfl

/-- Projected upper band minimum `λ₊(k_||) = inf_{k₁ ∈ (0,1)} λ₊(κ̃(k₁))`. -/
noncomputable def bandGap2DPlus (a β kPar : ℝ) : ℝ :=
  sInf ((fun k₁ ↦ band2DPlus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1)

lemma bandGap2DPlus_def (a β kPar : ℝ) :
    bandGap2DPlus a β kPar =
      sInf ((fun k₁ ↦ band2DPlus a β (bandGap2DLineVec a kPar k₁)) '' Set.Ioo 0 1) := by rfl

/-- Shorthand `τ = 3 - (1 + β) ω²`. -/
def tau2D (β ωSq : ℝ) : ℝ := 3 - (1 + β) * ωSq

lemma tau2D_def (β ωSq : ℝ) : tau2D β ωSq = 3 - (1 + β) * ωSq := by rfl

/-- Shorthand `σ = 3 - (1 - β) ω²`. -/
def sigma2D (β ωSq : ℝ) : ℝ := 3 - (1 - β) * ωSq

lemma sigma2D_def (β ωSq : ℝ) : sigma2D β ωSq = 3 - (1 - β) * ωSq := by rfl

/-- Interface coupling `z(k_||) = 1 + e^{i k_|| a²}`. -/
noncomputable def z2D (a kPar : ℝ) : ℂ :=
  1 + Complex.exp (Complex.I * (kPar * a ^ 2))

lemma z2D_def (a kPar : ℝ) :
    z2D a kPar = 1 + Complex.exp (Complex.I * (kPar * a ^ 2)) := by rfl

/-- Shorthand `ξ = τ σ - 1 - |z|²`. -/
noncomputable def xi2D (β a kPar ωSq : ℝ) : ℝ :=
  tau2D β ωSq * sigma2D β ωSq - 1 - ‖z2D a kPar‖ ^ 2

lemma xi2D_def (β a kPar ωSq : ℝ) :
    xi2D β a kPar ωSq = tau2D β ωSq * sigma2D β ωSq - 1 - ‖z2D a kPar‖ ^ 2 := by rfl

/-- Right 2D transfer matrix `T_R(k_||)` (`z ≠ 0`). -/
noncomputable def transferMatrix2DR (β a kPar ωSq : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z := z2D a kPar
  let zb := star z
  let τ : ℂ := tau2D β ωSq
  let σ : ℂ := sigma2D β ωSq
  (1 / zb) • mat2 (-((‖z‖ ^ 2 : ℝ) : ℂ)) (zb * σ) (-z * τ) (τ * σ - 1)

lemma transferMatrix2DR_def (β a kPar ωSq : ℝ) :
    transferMatrix2DR β a kPar ωSq =
      let z := z2D a kPar
      let zb := star z
      let τ : ℂ := tau2D β ωSq
      let σ : ℂ := sigma2D β ωSq
      (1 / zb) • mat2 (-((‖z‖ ^ 2 : ℝ) : ℂ)) (zb * σ) (-z * τ) (τ * σ - 1) := by rfl

/-- Left 2D transfer matrix `T_L(k_||)` (`z ≠ 0`). -/
noncomputable def transferMatrix2DL (β a kPar ωSq : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let z := z2D a kPar
  let zb := star z
  let τ : ℂ := tau2D β ωSq
  let σ : ℂ := sigma2D β ωSq
  (1 / z) • mat2 (-((‖z‖ ^ 2 : ℝ) : ℂ)) (z * σ) (-zb * τ) (τ * σ - 1)

lemma transferMatrix2DL_def (β a kPar ωSq : ℝ) :
    transferMatrix2DL β a kPar ωSq =
      let z := z2D a kPar
      let zb := star z
      let τ : ℂ := tau2D β ωSq
      let σ : ℂ := sigma2D β ωSq
      (1 / z) • mat2 (-((‖z‖ ^ 2 : ℝ) : ℂ)) (z * σ) (-zb * τ) (τ * σ - 1) := by rfl

/-- Candidate edge-mode squared frequency `ω₁²(k_||)` (genuine mode for `β < 0`). -/
noncomputable def omegaSq1 (β a kPar : ℝ) : ℝ :=
  (2 + Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2)

lemma omegaSq1_def (β a kPar : ℝ) :
    omegaSq1 β a kPar =
      (2 + Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2) := by rfl

/-- Candidate edge-mode squared frequency `ω₂²(k_||)` (genuine mode for `β > 0`). -/
noncomputable def omegaSq2 (β a kPar : ℝ) : ℝ :=
  (4 - Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2)

lemma omegaSq2_def (β a kPar : ℝ) :
    omegaSq2 β a kPar =
      (4 - Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2) := by rfl

/-- Candidate squared frequency `ω₃²(k_||)` (lies below `λ₋(k_||)`). -/
noncomputable def omegaSq3 (β a kPar : ℝ) : ℝ :=
  (2 - Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2)

lemma omegaSq3_def (β a kPar : ℝ) :
    omegaSq3 β a kPar =
      (2 - Real.sqrt (4 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2) := by rfl

/-- Candidate squared frequency `ω₄²(k_||)` (lies above `λ₊(k_||)`). -/
noncomputable def omegaSq4 (β a kPar : ℝ) : ℝ :=
  (4 + Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2)

lemma omegaSq4_def (β a kPar : ℝ) :
    omegaSq4 β a kPar =
      (4 + Real.sqrt (16 * β ^ 2 + (1 - β ^ 2) * ‖z2D a kPar‖ ^ 2)) / (1 - β ^ 2) := by rfl

end Papers.arxiv_2312_08518
