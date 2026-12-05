module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandeep Kumar, "Pseudorandomness of the
   Schr\"odinger map equation", arXiv:2311.01611 (v1), https://arxiv.org/abs/2311.01611.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2311_01611.SchrodingerMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.LinearCombination

/-!
# Polygonal Corner Transitions, Frame Chains, and Piecewise-Linear Curves

This module formalizes the local rigid corner transition matrices in $\mathrm{SO}(3)$ and
$\mathrm{SO}^+(1,2)$ together with their Lie algebra generators and one-parameter matrix ODEs,
doubly-infinite generalized Frenet frame chains across polygon corners, adjacent-edge geometric
angle and rapidity identities, the Banica--Vega conservation-law corner angle and rapidity at
rational-time denominator $q$, consecutive-corner scalar and triple product invariants, and
continuous piecewise-linear polygonal space curves with exact interior and one-sided vertex
derivatives under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2311.01611».euclidCornerMatrix`, `Papers.«arxiv-2311.01611».euclidCornerGen`,
  `Papers.«arxiv-2311.01611».euclidCornerMatrix_mem_specialOrthogonalGroup`,
  `Papers.«arxiv-2311.01611».euclidCornerMatrix_add`,
  `Papers.«arxiv-2311.01611».deriv_euclidCornerMatrix`
* `Papers.«arxiv-2311.01611».hypCornerMatrix`, `Papers.«arxiv-2311.01611».hypCornerGen`,
  `Papers.«arxiv-2311.01611».isSO12_hypCornerMatrix`,
  `Papers.«arxiv-2311.01611».hypCornerMatrix_add`,
  `Papers.«arxiv-2311.01611».deriv_hypCornerMatrix`
* `Papers.«arxiv-2311.01611».euclidFrameChain`, `Papers.«arxiv-2311.01611».hypFrameChain`,
  `Papers.«arxiv-2311.01611».frameTangent`,
  `Papers.«arxiv-2311.01611».dotProduct_euclidFrameChain_succ`,
  `Papers.«arxiv-2311.01611».minkowskiDot_hypFrameChain_succ`
* `Papers.«arxiv-2311.01611».activeCornerMultiplicity`,
  `Papers.«arxiv-2311.01611».euclidConservedAngle`,
  `Papers.«arxiv-2311.01611».hypConservedRapidity`,
  `Papers.«arxiv-2311.01611».cos_half_euclidConservedAngle_pow`,
  `Papers.«arxiv-2311.01611».cosh_half_hypConservedRapidity_pow`
* `Papers.«arxiv-2311.01611».euclidTripleProduct_frameChain`,
  `Papers.«arxiv-2311.01611».euclidDot_frameChain`,
  `Papers.«arxiv-2311.01611».minkowskiTripleProduct_frameChain`,
  `Papers.«arxiv-2311.01611».minkowskiDot_frameChain`
* `Papers.«arxiv-2311.01611».polygonalVertex`, `Papers.«arxiv-2311.01611».polygonalCurve`,
  `Papers.«arxiv-2311.01611».continuous_polygonalCurve`,
  `Papers.«arxiv-2311.01611».deriv_polygonalCurve_on_edge`,
  `Papers.«arxiv-2311.01611».derivWithin_Iic_polygonalCurve`,
  `Papers.«arxiv-2311.01611».derivWithin_Ici_polygonalCurve`

## Source correspondence

* `PseduorandomSME.tex` (`arXiv:2311.01611v1`), Section 2: integration of generalized Frenet frames
  across Dirac-comb corners via transition matrices in $\mathrm{SO}(3)$ and $\mathrm{SO}^+(1,2)$,
  conservation-law side angle/rapidity $\rho_q$, invariance of consecutive-tangent scalar and triple
  products under rigid movements, and reconstruction of continuous piecewise-linear polygonal curves
  $\mathbf{X}(\cdot, t_{pq})$.
-/

public section

namespace Papers.arxiv_2311_01611

open scoped Matrix

/-! ### Corner transition matrices, Lie algebra generators, and matrix ODEs -/

/-- The Euclidean corner rotation matrix $M(\rho, \zeta) \in \mathrm{SO}(3)$ rotating a generalized
Frenet frame by angle $\rho$ across a corner with normal-plane azimuth $\zeta$. -/
noncomputable def euclidCornerMatrix (ρ ζ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cos ρ, Real.sin ρ * Real.cos ζ, Real.sin ρ * Real.sin ζ],
      ![-Real.sin ρ * Real.cos ζ, 1 + (Real.cos ρ - 1) * Real.cos ζ ^ 2,
          (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ],
      ![-Real.sin ρ * Real.sin ζ, (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ,
          1 + (Real.cos ρ - 1) * Real.sin ζ ^ 2]]

/-- Unfolding formula for `euclidCornerMatrix`. -/
theorem euclidCornerMatrix_def (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ =
      Matrix.of
        ![![Real.cos ρ, Real.sin ρ * Real.cos ζ, Real.sin ρ * Real.sin ζ],
          ![-Real.sin ρ * Real.cos ζ, 1 + (Real.cos ρ - 1) * Real.cos ζ ^ 2,
              (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ],
          ![-Real.sin ρ * Real.sin ζ, (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ,
              1 + (Real.cos ρ - 1) * Real.sin ζ ^ 2]] := by rfl

@[simp, grind =] theorem euclidCornerMatrix_apply_zero_zero (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 0 0 = Real.cos ρ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_zero_one (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 0 1 = Real.sin ρ * Real.cos ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_zero_two (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 0 2 = Real.sin ρ * Real.sin ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_one_zero (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 1 0 = -Real.sin ρ * Real.cos ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_one_one (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 1 1 = 1 + (Real.cos ρ - 1) * Real.cos ζ ^ 2 := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_one_two (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 1 2 = (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_two_zero (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 2 0 = -Real.sin ρ * Real.sin ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_two_one (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 2 1 = (Real.cos ρ - 1) * Real.cos ζ * Real.sin ζ := by rfl
@[simp, grind =] theorem euclidCornerMatrix_apply_two_two (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ 2 2 = 1 + (Real.cos ρ - 1) * Real.sin ζ ^ 2 := by rfl

/-- The infinitesimal Lie algebra generator $\mathfrak{m}(\zeta) \in \mathfrak{so}(3)$ of
`euclidCornerMatrix`. -/
noncomputable def euclidCornerGen (ζ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, Real.cos ζ, Real.sin ζ], ![-Real.cos ζ, 0, 0], ![-Real.sin ζ, 0, 0]]

/-- Unfolding formula for `euclidCornerGen`. -/
theorem euclidCornerGen_def (ζ : ℝ) :
    euclidCornerGen ζ =
      Matrix.of ![![0, Real.cos ζ, Real.sin ζ], ![-Real.cos ζ, 0, 0], ![-Real.sin ζ, 0, 0]] := by
  rfl

/-- Skew-symmetry of `euclidCornerGen`, confirming membership in $\mathfrak{so}(3)$. -/
theorem euclidCornerGen_transpose (ζ : ℝ) : (euclidCornerGen ζ)ᵀ = -euclidCornerGen ζ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [euclidCornerGen_def]

/-- The hyperbolic corner boost matrix $H(\rho, \zeta) \in \mathrm{SO}^+(1,2)$ boosting a
generalized Minkowski Frenet frame by rapidity $\rho$ in the normal direction at azimuth $\zeta$. -/
noncomputable def hypCornerMatrix (ρ ζ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![Real.cosh ρ, Real.sinh ρ * Real.cos ζ, Real.sinh ρ * Real.sin ζ],
      ![Real.sinh ρ * Real.cos ζ, 1 + (Real.cosh ρ - 1) * Real.cos ζ ^ 2,
          (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ],
      ![Real.sinh ρ * Real.sin ζ, (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ,
          1 + (Real.cosh ρ - 1) * Real.sin ζ ^ 2]]

/-- Unfolding formula for `hypCornerMatrix`. -/
theorem hypCornerMatrix_def (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ =
      Matrix.of
        ![![Real.cosh ρ, Real.sinh ρ * Real.cos ζ, Real.sinh ρ * Real.sin ζ],
          ![Real.sinh ρ * Real.cos ζ, 1 + (Real.cosh ρ - 1) * Real.cos ζ ^ 2,
              (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ],
          ![Real.sinh ρ * Real.sin ζ, (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ,
              1 + (Real.cosh ρ - 1) * Real.sin ζ ^ 2]] := by rfl

@[simp, grind =] theorem hypCornerMatrix_apply_zero_zero (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 0 0 = Real.cosh ρ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_zero_one (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 0 1 = Real.sinh ρ * Real.cos ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_zero_two (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 0 2 = Real.sinh ρ * Real.sin ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_one_zero (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 1 0 = Real.sinh ρ * Real.cos ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_one_one (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 1 1 = 1 + (Real.cosh ρ - 1) * Real.cos ζ ^ 2 := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_one_two (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 1 2 = (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_two_zero (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 2 0 = Real.sinh ρ * Real.sin ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_two_one (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 2 1 = (Real.cosh ρ - 1) * Real.cos ζ * Real.sin ζ := by rfl
@[simp, grind =] theorem hypCornerMatrix_apply_two_two (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ 2 2 = 1 + (Real.cosh ρ - 1) * Real.sin ζ ^ 2 := by rfl

/-- The infinitesimal Lie algebra generator $\mathfrak{h}(\zeta) \in \mathfrak{so}(1,2)$ of
`hypCornerMatrix`. -/
noncomputable def hypCornerGen (ζ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, Real.cos ζ, Real.sin ζ], ![Real.cos ζ, 0, 0], ![Real.sin ζ, 0, 0]]

/-- Unfolding formula for `hypCornerGen`. -/
theorem hypCornerGen_def (ζ : ℝ) :
    hypCornerGen ζ =
      Matrix.of ![![0, Real.cos ζ, Real.sin ζ], ![Real.cos ζ, 0, 0], ![Real.sin ζ, 0, 0]] := by
  rfl

/-- Infinitesimal Lorentz invariance $\mathfrak{h}(\zeta)^\top \eta + \eta \mathfrak{h}(\zeta) = 0$
in signature $(+1, -1, -1)$, confirming $\mathfrak{h}(\zeta) \in \mathfrak{so}(1,2)$. -/
theorem hypCornerGen_lie_so12 (ζ : ℝ) :
    (hypCornerGen ζ)ᵀ * minkowskiMetric + minkowskiMetric * hypCornerGen ζ = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hypCornerGen_def, minkowskiMetric_def, Matrix.mul_apply, Fin.sum_univ_three]

@[simp, grind =] theorem euclidCornerMatrix_zero_left (ζ : ℝ) : euclidCornerMatrix 0 ζ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem hypCornerMatrix_zero_left (ζ : ℝ) : hypCornerMatrix 0 ζ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma sin_cube_eq (ζ : ℝ) : Real.sin ζ ^ 3 = Real.sin ζ * (1 - Real.cos ζ ^ 2) := by
  rw [show Real.sin ζ ^ 3 = Real.sin ζ * Real.sin ζ ^ 2 by ring, Real.sin_sq]

private lemma sin_fourth_eq (ζ : ℝ) : Real.sin ζ ^ 4 = (1 - Real.cos ζ ^ 2) ^ 2 := by
  rw [show Real.sin ζ ^ 4 = (Real.sin ζ ^ 2) ^ 2 by ring, Real.sin_sq]

/-- Every Euclidean corner transition matrix belongs to the canonical group $\mathrm{SO}(3)$. -/
theorem euclidCornerMatrix_mem_specialOrthogonalGroup (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_fin3_iff]
  have hsc_ρ : Real.cos ρ ^ 2 + Real.sin ρ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ρ]
  have hsc_ζ : Real.cos ζ ^ 2 + Real.sin ζ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ζ]
  refine ⟨?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_three]
        ring_nf; simp only [Real.sin_sq, sin_cube_eq, sin_fourth_eq]; ring
  · simp [Matrix.det_fin_three]
    linear_combination (Real.cos ρ ^ 2 + Real.sin ρ ^ 2 - Real.cos ρ) * hsc_ζ + hsc_ρ

/-- One-parameter group composition of Euclidean corner matrices at fixed azimuth $\zeta$. -/
theorem euclidCornerMatrix_add (ρ₁ ρ₂ ζ : ℝ) :
    euclidCornerMatrix (ρ₁ + ρ₂) ζ = euclidCornerMatrix ρ₁ ζ * euclidCornerMatrix ρ₂ ζ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add]
      ring_nf; simp only [Real.sin_sq ζ, sin_cube_eq ζ, sin_fourth_eq ζ]; ring

@[simp, grind =] theorem euclidCornerMatrix_neg_mul (ρ ζ : ℝ) :
    euclidCornerMatrix (-ρ) ζ * euclidCornerMatrix ρ ζ = 1 := by
  rw [← euclidCornerMatrix_add, neg_add_cancel, euclidCornerMatrix_zero_left]

@[simp, grind =] theorem euclidCornerMatrix_mul_neg (ρ ζ : ℝ) :
    euclidCornerMatrix ρ ζ * euclidCornerMatrix (-ρ) ζ = 1 := by
  rw [← euclidCornerMatrix_add, add_neg_cancel, euclidCornerMatrix_zero_left]

/-- Every Euclidean corner matrix satisfies the linear matrix differential equation
$\frac{d}{d\rho} M(\rho, \zeta) = \mathfrak{m}(\zeta) M(\rho, \zeta)$. -/
theorem deriv_euclidCornerMatrix (ρ ζ : ℝ) (i j : Fin 3) :
    deriv (fun r ↦ euclidCornerMatrix r ζ i j) ρ =
      (euclidCornerGen ζ * euclidCornerMatrix ρ ζ) i j := by
  have hsc_ζ : Real.cos ζ ^ 2 + Real.sin ζ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ζ]
  have hcos := (Real.hasDerivAt_cos ρ).deriv
  have hsin_c := ((Real.hasDerivAt_sin ρ).mul_const (Real.cos ζ)).deriv
  have hsin_s := ((Real.hasDerivAt_sin ρ).mul_const (Real.sin ζ)).deriv
  have hc_c2 :=
    ((((Real.hasDerivAt_cos ρ).sub_const 1).mul_const (Real.cos ζ ^ 2)).const_add 1).deriv
  have hc_cs :=
    ((((Real.hasDerivAt_cos ρ).sub_const 1).mul_const (Real.cos ζ)).mul_const (Real.sin ζ)).deriv
  have hc_s2 :=
    ((((Real.hasDerivAt_cos ρ).sub_const 1).mul_const (Real.sin ζ ^ 2)).const_add 1).deriv
  fin_cases i <;> fin_cases j
  · simp [hcos, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination Real.sin ρ * hsc_ζ
  · simp [hsin_c, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (1 - Real.cos ρ) * Real.cos ζ * hsc_ζ
  · simp [hsin_s, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (1 - Real.cos ρ) * Real.sin ζ * hsc_ζ
  · simp [euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hc_c2, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hc_cs, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hc_cs, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hc_s2, euclidCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- Every hyperbolic corner transition matrix belongs to $\mathrm{SO}^+(1,2)$ in signature
$(+1, -1, -1)$. -/
theorem isSO12_hypCornerMatrix (ρ ζ : ℝ) : IsSO12 (hypCornerMatrix ρ ζ) := by
  rw [isSO12_def]
  have hsh_ρ := Real.cosh_sq_sub_sinh_sq ρ
  have hsc_ζ : Real.cos ζ ^ 2 + Real.sin ζ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ζ]
  have hsh_ρ_sq : Real.sinh ρ ^ 2 = Real.cosh ρ ^ 2 - 1 := by linarith
  refine ⟨?_, ?_, by simp [Real.cosh_pos ρ]⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      · simp [minkowskiMetric_def, Matrix.mul_apply, Fin.sum_univ_three]
        ring_nf; simp only [hsh_ρ_sq, Real.sin_sq ζ, sin_cube_eq ζ, sin_fourth_eq ζ]; ring
  · simp [Matrix.det_fin_three]
    linear_combination (Real.cosh ρ ^ 2 - Real.sinh ρ ^ 2 - Real.cosh ρ) * hsc_ζ + hsh_ρ

/-- One-parameter group composition of hyperbolic corner matrices at fixed azimuth $\zeta$. -/
theorem hypCornerMatrix_add (ρ₁ ρ₂ ζ : ℝ) :
    hypCornerMatrix (ρ₁ + ρ₂) ζ = hypCornerMatrix ρ₁ ζ * hypCornerMatrix ρ₂ ζ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    · simp [Matrix.mul_apply, Fin.sum_univ_three, Real.cosh_add, Real.sinh_add]
      ring_nf; simp only [Real.sin_sq ζ, sin_cube_eq ζ, sin_fourth_eq ζ]; ring

@[simp, grind =] theorem hypCornerMatrix_neg_mul (ρ ζ : ℝ) :
    hypCornerMatrix (-ρ) ζ * hypCornerMatrix ρ ζ = 1 := by
  rw [← hypCornerMatrix_add, neg_add_cancel, hypCornerMatrix_zero_left]

@[simp, grind =] theorem hypCornerMatrix_mul_neg (ρ ζ : ℝ) :
    hypCornerMatrix ρ ζ * hypCornerMatrix (-ρ) ζ = 1 := by
  rw [← hypCornerMatrix_add, add_neg_cancel, hypCornerMatrix_zero_left]

/-- Every hyperbolic corner matrix satisfies the linear matrix differential equation
$\frac{d}{d\rho} H(\rho, \zeta) = \mathfrak{h}(\zeta) H(\rho, \zeta)$. -/
theorem deriv_hypCornerMatrix (ρ ζ : ℝ) (i j : Fin 3) :
    deriv (fun r ↦ hypCornerMatrix r ζ i j) ρ =
      (hypCornerGen ζ * hypCornerMatrix ρ ζ) i j := by
  have hsc_ζ : Real.cos ζ ^ 2 + Real.sin ζ ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq ζ]
  have hcosh := (Real.hasDerivAt_cosh ρ).deriv
  have hsinh_c := ((Real.hasDerivAt_sinh ρ).mul_const (Real.cos ζ)).deriv
  have hsinh_s := ((Real.hasDerivAt_sinh ρ).mul_const (Real.sin ζ)).deriv
  have hch_c2 :=
    ((((Real.hasDerivAt_cosh ρ).sub_const 1).mul_const (Real.cos ζ ^ 2)).const_add 1).deriv
  have hch_cs :=
    ((((Real.hasDerivAt_cosh ρ).sub_const 1).mul_const (Real.cos ζ)).mul_const (Real.sin ζ)).deriv
  have hch_s2 :=
    ((((Real.hasDerivAt_cosh ρ).sub_const 1).mul_const (Real.sin ζ ^ 2)).const_add 1).deriv
  fin_cases i <;> fin_cases j
  · simp [hcosh, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination -Real.sinh ρ * hsc_ζ
  · simp [hsinh_c, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (1 - Real.cosh ρ) * Real.cos ζ * hsc_ζ
  · simp [hsinh_s, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]
    linear_combination (1 - Real.cosh ρ) * Real.sin ζ * hsc_ζ
  · simp [hsinh_c, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hch_c2, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hch_cs, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hsinh_s, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hch_cs, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring
  · simp [hch_s2, hypCornerGen_def, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-! ### Doubly-infinite frame chains, edge angles/rapidities, and Banica--Vega conservation -/

private noncomputable def euclidFrameChainNat (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => F₀
  | n + 1 => euclidCornerMatrix ρ (ζ n) * euclidFrameChainNat ρ ζ F₀ n

private noncomputable def euclidFrameChainNeg (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => euclidCornerMatrix (-ρ) (ζ (-1)) * F₀
  | n + 1 => euclidCornerMatrix (-ρ) (ζ (-(n + 2 : ℤ))) * euclidFrameChainNeg ρ ζ F₀ n

/-- Doubly-infinite Euclidean frame chain with initial frame `F₀` at index `0` and corner
transitions $F_{k+1} = M(\rho, \zeta_k) F_k$ for every $k \in \mathbb{Z}$. -/
noncomputable def euclidFrameChain (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℤ → Matrix (Fin 3) (Fin 3) ℝ
  | Int.ofNat n => euclidFrameChainNat ρ ζ F₀ n
  | Int.negSucc n => euclidFrameChainNeg ρ ζ F₀ n

private noncomputable def hypFrameChainNat (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => F₀
  | n + 1 => hypCornerMatrix ρ (ζ n) * hypFrameChainNat ρ ζ F₀ n

private noncomputable def hypFrameChainNeg (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => hypCornerMatrix (-ρ) (ζ (-1)) * F₀
  | n + 1 => hypCornerMatrix (-ρ) (ζ (-(n + 2 : ℤ))) * hypFrameChainNeg ρ ζ F₀ n

/-- Doubly-infinite Minkowski frame chain with initial frame `F₀` at index `0` and corner
transitions $F_{k+1} = H(\rho, \zeta_k) F_k$ for every $k \in \mathbb{Z}$. -/
noncomputable def hypFrameChain (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    ℤ → Matrix (Fin 3) (Fin 3) ℝ
  | Int.ofNat n => hypFrameChainNat ρ ζ F₀ n
  | Int.negSucc n => hypFrameChainNeg ρ ζ F₀ n

@[simp, grind =] theorem euclidFrameChain_zero (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    euclidFrameChain ρ ζ F₀ 0 = F₀ := by rfl

@[simp, grind =] theorem hypFrameChain_zero (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    hypFrameChain ρ ζ F₀ 0 = F₀ := by rfl

/-- Step recurrence for the doubly-infinite Euclidean frame chain across all integers $k$. -/
theorem euclidFrameChain_succ (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    euclidFrameChain ρ ζ F₀ (k + 1) = euclidCornerMatrix ρ (ζ k) * euclidFrameChain ρ ζ F₀ k := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change F₀ = euclidCornerMatrix ρ (ζ (-1)) * (euclidCornerMatrix (-ρ) (ζ (-1)) * F₀)
      rw [← Matrix.mul_assoc, euclidCornerMatrix_mul_neg, Matrix.one_mul]
    | succ m =>
      have hidx : (Int.negSucc (m + 1) : ℤ) + 1 = Int.negSucc m := by omega
      have hneg : (Int.negSucc (m + 1) : ℤ) = -((m : ℤ) + 2) := by omega
      rw [hidx]
      change euclidFrameChainNeg ρ ζ F₀ m = euclidCornerMatrix ρ (ζ (Int.negSucc (m + 1))) *
        (euclidCornerMatrix (-ρ) (ζ (-((m : ℤ) + 2))) * euclidFrameChainNeg ρ ζ F₀ m)
      rw [hneg, ← Matrix.mul_assoc, euclidCornerMatrix_mul_neg, Matrix.one_mul]

/-- Backward recurrence for `euclidFrameChain` across all integers $k$. -/
theorem euclidFrameChain_pred (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    euclidFrameChain ρ ζ F₀ (k - 1) =
      euclidCornerMatrix (-ρ) (ζ (k - 1)) * euclidFrameChain ρ ζ F₀ k := by
  have h := euclidFrameChain_succ ρ ζ F₀ (k - 1)
  rw [sub_add_cancel] at h; rw [h, ← Matrix.mul_assoc, euclidCornerMatrix_neg_mul, Matrix.one_mul]

/-- Step recurrence for the doubly-infinite Minkowski frame chain across all integers $k$. -/
theorem hypFrameChain_succ (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    hypFrameChain ρ ζ F₀ (k + 1) = hypCornerMatrix ρ (ζ k) * hypFrameChain ρ ζ F₀ k := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change F₀ = hypCornerMatrix ρ (ζ (-1)) * (hypCornerMatrix (-ρ) (ζ (-1)) * F₀)
      rw [← Matrix.mul_assoc, hypCornerMatrix_mul_neg, Matrix.one_mul]
    | succ m =>
      have hidx : (Int.negSucc (m + 1) : ℤ) + 1 = Int.negSucc m := by omega
      have hneg : (Int.negSucc (m + 1) : ℤ) = -((m : ℤ) + 2) := by omega
      rw [hidx]
      change hypFrameChainNeg ρ ζ F₀ m = hypCornerMatrix ρ (ζ (Int.negSucc (m + 1))) *
        (hypCornerMatrix (-ρ) (ζ (-((m : ℤ) + 2))) * hypFrameChainNeg ρ ζ F₀ m)
      rw [hneg, ← Matrix.mul_assoc, hypCornerMatrix_mul_neg, Matrix.one_mul]

/-- Backward recurrence for `hypFrameChain` across all integers $k$. -/
theorem hypFrameChain_pred (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    hypFrameChain ρ ζ F₀ (k - 1) = hypCornerMatrix (-ρ) (ζ (k - 1)) * hypFrameChain ρ ζ F₀ k := by
  have h := hypFrameChain_succ ρ ζ F₀ (k - 1)
  rw [sub_add_cancel] at h; rw [h, ← Matrix.mul_assoc, hypCornerMatrix_neg_mul, Matrix.one_mul]

/-- Every frame in `euclidFrameChain` belongs to $\mathrm{SO}(3)$ when $F_0 \in \mathrm{SO}(3)$. -/
theorem euclidFrameChain_mem_specialOrthogonalGroup (ρ : ℝ) (ζ : ℤ → ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    euclidFrameChain ρ ζ F₀ k ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact hF₀
    | succ m ih =>
      exact Submonoid.mul_mem _ (euclidCornerMatrix_mem_specialOrthogonalGroup ρ (ζ m)) ih
  | negSucc n =>
    induction n with
    | zero =>
      exact Submonoid.mul_mem _ (euclidCornerMatrix_mem_specialOrthogonalGroup (-ρ) (ζ (-1))) hF₀
    | succ m ih =>
      exact Submonoid.mul_mem _
        (euclidCornerMatrix_mem_specialOrthogonalGroup (-ρ) (ζ (-(m + 2 : ℤ)))) ih

/-- Every frame in `hypFrameChain` belongs to $\mathrm{SO}^+(1,2)$ when
$F_0 \in \mathrm{SO}^+(1,2)$. -/
theorem isSO12_hypFrameChain (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) : IsSO12 (hypFrameChain ρ ζ F₀ k) := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => exact hF₀
    | succ m ih => exact (isSO12_hypCornerMatrix ρ (ζ m)).mul ih
  | negSucc n =>
    induction n with
    | zero => exact (isSO12_hypCornerMatrix (-ρ) (ζ (-1))).mul hF₀
    | succ m ih => exact (isSO12_hypCornerMatrix (-ρ) (ζ (-(m + 2 : ℤ)))).mul ih

/-- The tangent vector extracted as row $0$ of a $3 \times 3$ generalized Frenet frame matrix. -/
def frameTangent (F : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := F 0

/-- Unfolding formula for `frameTangent`. -/
theorem frameTangent_def (F : Matrix (Fin 3) (Fin 3) ℝ) : frameTangent F = F 0 := by rfl

@[simp, grind =] theorem frameTangent_mul (A F : Matrix (Fin 3) (Fin 3) ℝ) :
    frameTangent (A * F) = A 0 ᵥ* F := by
  ext j; simp [frameTangent_def, Matrix.mul_apply, Matrix.vecMul, dotProduct]

private lemma frameTangent_eq_single_vecMul (F : Matrix (Fin 3) (Fin 3) ℝ) :
    frameTangent F = Pi.single (0 : Fin 3) (1 : ℝ) ᵥ* F := by
  ext j; simp [frameTangent_def, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

/-- Every tangent vector of `euclidFrameChain` maps into $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem euclidFrameChain_tangent_toLp_mem_sphere (ρ : ℝ) (ζ : ℤ → ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    WithLp.toLp 2 (frameTangent (euclidFrameChain ρ ζ F₀ k)) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  row_zero_toLp_mem_sphere (euclidFrameChain_mem_specialOrthogonalGroup ρ ζ hF₀ k)

/-- Every tangent vector of `euclidFrameChain` has unit Euclidean norm squared. -/
theorem dotProduct_euclidFrameChain_self (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    frameTangent (euclidFrameChain ρ ζ F₀ k) ⬝ᵥ frameTangent (euclidFrameChain ρ ζ F₀ k) = 1 :=
  toLp_mem_sphere_iff.mp (euclidFrameChain_tangent_toLp_mem_sphere ρ ζ hF₀ k)

/-- Every tangent vector of `hypFrameChain` lies on the upper hyperbolic sheet $\mathbb{H}^2$. -/
theorem hypFrameChain_tangent_mem_hyperbolicSheet2 (ρ : ℝ) (ζ : ℤ → ℝ)
    {F₀ : Matrix (Fin 3) (Fin 3) ℝ} (hF₀ : IsSO12 F₀) (k : ℤ) :
    frameTangent (hypFrameChain ρ ζ F₀ k) ∈ hyperbolicSheet2 :=
  (isSO12_hypFrameChain ρ ζ hF₀ k).row_zero_mem_hyperbolicSheet2

/-- Every tangent vector of `hypFrameChain` has unit Minkowski norm squared. -/
theorem minkowskiDot_hypFrameChain_self (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) :
    minkowskiDot (frameTangent (hypFrameChain ρ ζ F₀ k))
      (frameTangent (hypFrameChain ρ ζ F₀ k)) = 1 :=
  (mem_hyperbolicSheet2_iff.mp (hypFrameChain_tangent_mem_hyperbolicSheet2 ρ ζ hF₀ k)).1

/-- Along any $\mathrm{SO}(3)$ Euclidean frame chain, the Euclidean dot product of consecutive
edge tangents $T_k$ and $T_{k+1}$ equals $\cos \rho$, confirming $\rho$ is the geometric angle
between adjacent polygon sides. -/
theorem dotProduct_euclidFrameChain_succ (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    frameTangent (euclidFrameChain ρ ζ F₀ k) ⬝ᵥ
      frameTangent (euclidFrameChain ρ ζ F₀ (k + 1)) = Real.cos ρ := by
  have hF := euclidFrameChain_mem_specialOrthogonalGroup ρ ζ hF₀ k
  rw [euclidFrameChain_succ, frameTangent_mul,
    frameTangent_eq_single_vecMul (euclidFrameChain ρ ζ F₀ k),
    dotProduct_vecMul_of_mem_specialOrthogonalGroup hF]
  simp [dotProduct, Fin.sum_univ_three]

/-- Along any $\mathrm{SO}^+(1,2)$ Minkowski frame chain, the Minkowski bilinear pairing of
consecutive edge tangents $T_k$ and $T_{k+1}$ equals $\cosh \rho$, confirming $\rho$ is the
hyperbolic rapidity between adjacent polygon sides. -/
theorem minkowskiDot_hypFrameChain_succ (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) :
    minkowskiDot (frameTangent (hypFrameChain ρ ζ F₀ k))
      (frameTangent (hypFrameChain ρ ζ F₀ (k + 1))) = Real.cosh ρ := by
  have hF := isSO12_hypFrameChain ρ ζ hF₀ k
  rw [hypFrameChain_succ, frameTangent_mul, frameTangent_eq_single_vecMul (hypFrameChain ρ ζ F₀ k),
    hF.minkowskiDot_vecMul, minkowskiDot_def]
  simp

/-- Multiplicity of active Gauss-sum corners per initial polygon side at rational-time denominator
$q$: equal to $q$ when $q$ is odd and $q / 2$ when $q$ is even. -/
def activeCornerMultiplicity (q : ℕ) : ℕ := if Odd q then q else q / 2

/-- Unfolding formula for `activeCornerMultiplicity`. -/
theorem activeCornerMultiplicity_def (q : ℕ) :
    activeCornerMultiplicity q = if Odd q then q else q / 2 := by rfl

@[simp] theorem activeCornerMultiplicity_of_odd {q : ℕ} (hq : Odd q) :
    activeCornerMultiplicity q = q := by
  rw [activeCornerMultiplicity_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]

@[simp] theorem activeCornerMultiplicity_of_even {q : ℕ} (hq : Even q) :
    activeCornerMultiplicity q = q / 2 := by
  rw [activeCornerMultiplicity_def,
    ite_eq_right_iff.mpr fun hodd ↦ absurd hodd (Nat.not_odd_iff_even.mpr hq)]

/-- For every denominator $q \ge 2$, the active corner multiplicity is strictly positive. -/
theorem activeCornerMultiplicity_pos {q : ℕ} (hq : 2 ≤ q) : 0 < activeCornerMultiplicity q := by
  rw [activeCornerMultiplicity_def]; split_ifs with hodd <;> omega

/-- The Banica--Vega conserved Euclidean inter-edge angle
$\rho_q = 2 \arccos((\cos(\rho_0 / 2))^{1 / m_q})$ at denominator $q$, where $m_q$ is
`activeCornerMultiplicity q`. -/
noncomputable def euclidConservedAngle (ρ₀ : ℝ) (q : ℕ) : ℝ :=
  2 * Real.arccos ((Real.cos (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ)))

/-- Unfolding formula for `euclidConservedAngle`. -/
theorem euclidConservedAngle_def (ρ₀ : ℝ) (q : ℕ) :
    euclidConservedAngle ρ₀ q =
      2 * Real.arccos ((Real.cos (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ))) := by rfl

private lemma cos_half_mem_Ioo {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo 0 Real.pi) :
    Real.cos (ρ₀ / 2) ∈ Set.Ioo 0 1 := by
  have hlt_pi2 : ρ₀ / 2 < Real.pi / 2 := by linarith [hρ₀.2]
  have hpos_half : 0 < ρ₀ / 2 := by linarith [hρ₀.1]
  refine ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hlt_pi2⟩, ?_⟩
  rw [← Real.cos_zero]
  exact Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩
    ⟨hpos_half.le, by linarith [Real.pi_pos]⟩ hpos_half

/-- For any non-degenerate initial corner angle $\rho_0 \in (0, \pi)$ and denominator $q \ge 2$,
the conserved Euclidean angle $\rho_q$ lies strictly in $(0, \pi)$. -/
theorem euclidConservedAngle_mem_Ioo {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo 0 Real.pi)
    {q : ℕ} (hq : 2 ≤ q) :
    euclidConservedAngle ρ₀ q ∈ Set.Ioo 0 Real.pi := by
  rw [euclidConservedAngle_def]
  have hcos := cos_half_mem_Ioo hρ₀
  have hm : 0 < (activeCornerMultiplicity q : ℝ) :=
    Nat.cast_pos.mpr (activeCornerMultiplicity_pos hq)
  set x := (Real.cos (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hcos.1 _
  have hx_lt_one : x < 1 := Real.rpow_lt_one hcos.1.le hcos.2 (one_div_pos.mpr hm)
  have harc_ne_zero : Real.arccos x ≠ 0 := by rw [ne_eq, Real.arccos_eq_zero]; linarith
  have harc_pos : 0 < Real.arccos x := lt_of_le_of_ne (Real.arccos_nonneg x) harc_ne_zero.symm
  have harc_lt : Real.arccos x < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hx_pos
  exact ⟨by linarith, by linarith⟩

/-- For $\rho_0 \in (0, \pi)$ and $q \ge 2$, $\sin(\rho_q) > 0$. -/
theorem sin_euclidConservedAngle_pos {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo 0 Real.pi)
    {q : ℕ} (hq : 2 ≤ q) : 0 < Real.sin (euclidConservedAngle ρ₀ q) :=
  Real.sin_pos_of_mem_Ioo (euclidConservedAngle_mem_Ioo hρ₀ hq)

/-- For $\rho_0 \in (0, \pi)$ and $q \ge 2$, $\sin(\rho_q) \ne 0$, guaranteeing a non-degenerate
circle radius $\sin^2(\rho_q) > 0$ for the polygonal invariant $z_{q,m}(p)$. -/
theorem sin_euclidConservedAngle_ne_zero {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo 0 Real.pi)
    {q : ℕ} (hq : 2 ≤ q) : Real.sin (euclidConservedAngle ρ₀ q) ≠ 0 :=
  (sin_euclidConservedAngle_pos hρ₀ hq).ne'

/-- Banica--Vega Euclidean conservation identity: $(\cos(\rho_q / 2))^{m_q} = \cos(\rho_0 / 2)$
for $\rho_0 \in (0, \pi)$ and $q \ge 2$. -/
theorem cos_half_euclidConservedAngle_pow {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Set.Ioo 0 Real.pi)
    {q : ℕ} (hq : 2 ≤ q) :
    (Real.cos (euclidConservedAngle ρ₀ q / 2)) ^ activeCornerMultiplicity q =
      Real.cos (ρ₀ / 2) := by
  have hcos := cos_half_mem_Ioo hρ₀
  have hm_pos : 0 < (activeCornerMultiplicity q : ℝ) :=
    Nat.cast_pos.mpr (activeCornerMultiplicity_pos hq)
  set x := (Real.cos (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ))
  have hx_pos : 0 < x := Real.rpow_pos_of_pos hcos.1 _
  have hx_le_one : x ≤ 1 := (Real.rpow_lt_one hcos.1.le hcos.2 (one_div_pos.mpr hm_pos)).le
  have hhalf : euclidConservedAngle ρ₀ q / 2 = Real.arccos x := by
    rw [euclidConservedAngle_def]; ring
  rw [hhalf, Real.cos_arccos (by linarith) hx_le_one, ← Real.rpow_natCast,
    ← Real.rpow_mul hcos.1.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one]

/-- The Banica--Vega conserved hyperbolic inter-edge rapidity
$\rho_q = 2 \, \mathrm{arcosh}((\cosh(\rho_0 / 2))^{1 / m_q})$ at denominator $q$, where $m_q$ is
`activeCornerMultiplicity q`. -/
noncomputable def hypConservedRapidity (ρ₀ : ℝ) (q : ℕ) : ℝ :=
  2 * Real.arcosh ((Real.cosh (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ)))

/-- Unfolding formula for `hypConservedRapidity`. -/
theorem hypConservedRapidity_def (ρ₀ : ℝ) (q : ℕ) :
    hypConservedRapidity ρ₀ q =
      2 * Real.arcosh ((Real.cosh (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ))) := by rfl

/-- For any nonzero initial rapidity $\rho_0 \ne 0$ and denominator $q \ge 2$, the conserved
hyperbolic rapidity $\rho_q$ is strictly positive. -/
theorem hypConservedRapidity_pos {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {q : ℕ} (hq : 2 ≤ q) :
    0 < hypConservedRapidity ρ₀ q := by
  rw [hypConservedRapidity_def]
  have hcosh : 1 < Real.cosh (ρ₀ / 2) := Real.one_lt_cosh.mpr (div_ne_zero hρ₀ two_ne_zero)
  have hm : 0 < (activeCornerMultiplicity q : ℝ) :=
    Nat.cast_pos.mpr (activeCornerMultiplicity_pos hq)
  exact mul_pos two_pos (Real.arcosh_pos (Real.one_lt_rpow hcosh (one_div_pos.mpr hm)))

/-- For $\rho_0 \ne 0$ and $q \ge 2$, the conserved hyperbolic rapidity is nonzero. -/
theorem hypConservedRapidity_ne_zero {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {q : ℕ} (hq : 2 ≤ q) :
    hypConservedRapidity ρ₀ q ≠ 0 := (hypConservedRapidity_pos hρ₀ hq).ne'

/-- For $\rho_0 \ne 0$ and $q \ge 2$, $\sinh(\rho_q) > 0$. -/
theorem sinh_hypConservedRapidity_pos {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {q : ℕ} (hq : 2 ≤ q) :
    0 < Real.sinh (hypConservedRapidity ρ₀ q) :=
  Real.sinh_pos_iff.mpr (hypConservedRapidity_pos hρ₀ hq)

/-- For $\rho_0 \ne 0$ and $q \ge 2$, $\sinh(\rho_q) \ne 0$, guaranteeing a non-degenerate circle
radius $\sinh^2(\rho_q) > 0$ for the Minkowski polygonal invariant $z_{q,m}(p)$. -/
theorem sinh_hypConservedRapidity_ne_zero {ρ₀ : ℝ} (hρ₀ : ρ₀ ≠ 0) {q : ℕ} (hq : 2 ≤ q) :
    Real.sinh (hypConservedRapidity ρ₀ q) ≠ 0 := (sinh_hypConservedRapidity_pos hρ₀ hq).ne'

/-- Banica--Vega hyperbolic conservation identity: $(\cosh(\rho_q / 2))^{m_q} = \cosh(\rho_0 / 2)$
for all $\rho_0 \in \mathbb{R}$ and $q \ge 2$. -/
theorem cosh_half_hypConservedRapidity_pow (ρ₀ : ℝ) {q : ℕ} (hq : 2 ≤ q) :
    (Real.cosh (hypConservedRapidity ρ₀ q / 2)) ^ activeCornerMultiplicity q =
      Real.cosh (ρ₀ / 2) := by
  have hcosh_ge : 1 ≤ Real.cosh (ρ₀ / 2) := Real.one_le_cosh (ρ₀ / 2)
  have hm_pos : 0 < (activeCornerMultiplicity q : ℝ) :=
    Nat.cast_pos.mpr (activeCornerMultiplicity_pos hq)
  set y := (Real.cosh (ρ₀ / 2)) ^ (1 / (activeCornerMultiplicity q : ℝ))
  have hy_ge : 1 ≤ y := Real.one_le_rpow hcosh_ge (one_div_nonneg.mpr hm_pos.le)
  have hhalf : hypConservedRapidity ρ₀ q / 2 = Real.arcosh y := by
    rw [hypConservedRapidity_def]; ring
  rw [hhalf, Real.cosh_arcosh hy_ge, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith), one_div_mul_cancel hm_pos.ne', Real.rpow_one]

/-! ### Consecutive-corner triple and scalar product identities -/

private lemma euclidFrameChain_add_two (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ)
    (k : ℤ) :
    frameTangent (euclidFrameChain ρ ζ F₀ (k + 2)) =
      (euclidCornerMatrix ρ (ζ (k + 1)) * euclidCornerMatrix ρ (ζ k)) 0 ᵥ*
        euclidFrameChain ρ ζ F₀ k := by
  rw [show k + 2 = (k + 1) + 1 by ring, euclidFrameChain_succ, euclidFrameChain_succ,
    ← Matrix.mul_assoc, frameTangent_mul]

private lemma hypFrameChain_add_two (ρ : ℝ) (ζ : ℤ → ℝ) (F₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    frameTangent (hypFrameChain ρ ζ F₀ (k + 2)) =
      (hypCornerMatrix ρ (ζ (k + 1)) * hypCornerMatrix ρ (ζ k)) 0 ᵥ*
        hypFrameChain ρ ζ F₀ k := by
  rw [show k + 2 = (k + 1) + 1 by ring, hypFrameChain_succ, hypFrameChain_succ,
    ← Matrix.mul_assoc, frameTangent_mul]

/-- For any $\mathrm{SO}(3)$ Euclidean frame chain, the scalar triple product of three consecutive
tangent vectors equals $\sin^2 \rho \, \sin(\zeta_{k+1} - \zeta_k)$, independent of the initial
frame $F_0 \in \mathrm{SO}(3)$. -/
theorem euclidTripleProduct_frameChain (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    let T := fun j ↦ frameTangent (euclidFrameChain ρ ζ F₀ j)
    euclidTripleProduct (T k) (T (k + 1)) (T (k + 2)) =
      Real.sin ρ ^ 2 * Real.sin (ζ (k + 1) - ζ k) := by
  intro T; dsimp only [T]
  have hF := euclidFrameChain_mem_specialOrthogonalGroup ρ ζ hF₀ k
  rw [euclidFrameChain_add_two, euclidFrameChain_succ, frameTangent_mul,
    frameTangent_eq_single_vecMul (euclidFrameChain ρ ζ F₀ k),
    euclidTripleProduct_vecMul_of_mem_specialOrthogonalGroup hF, euclidTripleProduct_eq_det,
    Matrix.det_fin_three, Real.sin_sub]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- For any $\mathrm{SO}(3)$ Euclidean frame chain, the Euclidean scalar product of $T_k$ and
$T_{k+2}$ equals $\cos^2 \rho - \sin^2 \rho \, \cos(\zeta_{k+1} - \zeta_k)$, independent of the
initial frame $F_0 \in \mathrm{SO}(3)$. -/
theorem euclidDot_frameChain (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    let T := fun j ↦ frameTangent (euclidFrameChain ρ ζ F₀ j)
    T k ⬝ᵥ T (k + 2) = Real.cos ρ ^ 2 - Real.sin ρ ^ 2 * Real.cos (ζ (k + 1) - ζ k) := by
  intro T; dsimp only [T]
  have hF := euclidFrameChain_mem_specialOrthogonalGroup ρ ζ hF₀ k
  rw [euclidFrameChain_add_two, frameTangent_eq_single_vecMul (euclidFrameChain ρ ζ F₀ k),
    dotProduct_vecMul_of_mem_specialOrthogonalGroup hF, Real.cos_sub]
  simp [dotProduct, Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- For any $\mathrm{SO}^+(1,2)$ Minkowski frame chain, the Minkowski scalar triple product of
three consecutive tangent vectors equals $\sinh^2 \rho \, \sin(\zeta_{k+1} - \zeta_k)$, independent
of the initial frame $F_0 \in \mathrm{SO}^+(1,2)$. -/
theorem minkowskiTripleProduct_frameChain (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) :
    let T := fun j ↦ frameTangent (hypFrameChain ρ ζ F₀ j)
    minkowskiTripleProduct (T k) (T (k + 1)) (T (k + 2)) =
      Real.sinh ρ ^ 2 * Real.sin (ζ (k + 1) - ζ k) := by
  intro T; dsimp only [T]
  have hF := isSO12_hypFrameChain ρ ζ hF₀ k
  rw [hypFrameChain_add_two, hypFrameChain_succ, frameTangent_mul,
    frameTangent_eq_single_vecMul (hypFrameChain ρ ζ F₀ k), hF.minkowskiTripleProduct_vecMul,
    minkowskiTripleProduct_eq_det, Matrix.det_fin_three, Real.sin_sub]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-- For any $\mathrm{SO}^+(1,2)$ Minkowski frame chain in signature $(+1, -1, -1)$, the Minkowski
scalar product $T_k \circ_- T_{k+2}$ equals $\cosh^2 \rho + \sinh^2 \rho \, \cos(\zeta_{k+1} -
\zeta_k)$, independent of the initial frame $F_0 \in \mathrm{SO}^+(1,2)$. -/
theorem minkowskiDot_frameChain (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) :
    let T := fun j ↦ frameTangent (hypFrameChain ρ ζ F₀ j)
    minkowskiDot (T k) (T (k + 2)) =
      Real.cosh ρ ^ 2 + Real.sinh ρ ^ 2 * Real.cos (ζ (k + 1) - ζ k) := by
  intro T; dsimp only [T]
  have hF := isSO12_hypFrameChain ρ ζ hF₀ k
  rw [hypFrameChain_add_two, frameTangent_eq_single_vecMul (hypFrameChain ρ ζ F₀ k),
    hF.minkowskiDot_vecMul, minkowskiDot_def, Real.cos_sub]
  simp [Matrix.mul_apply, Fin.sum_univ_three]; ring

/-! ### Continuous piecewise-linear polygonal space curves -/

private def polygonalVertexNat (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => X₀
  | n + 1 => polygonalVertexNat X₀ Δs T n + Δs • T n

private def polygonalVertexNeg (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) : ℕ → Fin 3 → ℝ
  | 0 => X₀ - Δs • T (-1)
  | n + 1 => polygonalVertexNeg X₀ Δs T n - Δs • T (-(n + 2 : ℤ))

/-- Vertex positions $V_k$ of the doubly-infinite polygonal space curve with basepoint $X_0$ at
index $k = 0$, uniform edge parameter length $\Delta s$, and constant edge tangents $T_k$. -/
def polygonalVertex (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) : ℤ → Fin 3 → ℝ
  | Int.ofNat n => polygonalVertexNat X₀ Δs T n
  | Int.negSucc n => polygonalVertexNeg X₀ Δs T n

@[simp, grind =] theorem polygonalVertex_zero (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) :
    polygonalVertex X₀ Δs T 0 = X₀ := by rfl

/-- Forward step recurrence $V_{k+1} = V_k + \Delta s \, T_k$ for `polygonalVertex`. -/
theorem polygonalVertex_succ (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    polygonalVertex X₀ Δs T (k + 1) = polygonalVertex X₀ Δs T k + Δs • T k := by
  cases k with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero => change X₀ = (X₀ - Δs • T (-1)) + Δs • T (-1); abel
    | succ m =>
      have hidx : (Int.negSucc (m + 1) : ℤ) + 1 = Int.negSucc m := by omega
      have hneg : (Int.negSucc (m + 1) : ℤ) = -((m : ℤ) + 2) := by omega
      rw [hidx]
      change polygonalVertexNeg X₀ Δs T m =
        (polygonalVertexNeg X₀ Δs T m - Δs • T (-((m : ℤ) + 2))) + Δs • T (Int.negSucc (m + 1))
      rw [hneg]; abel

/-- Backward step recurrence $V_{k-1} = V_k - \Delta s \, T_{k-1}$ for `polygonalVertex`. -/
theorem polygonalVertex_pred (X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    polygonalVertex X₀ Δs T (k - 1) = polygonalVertex X₀ Δs T k - Δs • T (k - 1) := by
  have h := polygonalVertex_succ X₀ Δs T (k - 1)
  rw [sub_add_cancel] at h; rw [h, add_sub_cancel_right]

/-- The continuous piecewise-linear polygonal curve parametrized with uniform edge length
$\Delta s$, anchored at vertex $X_0$ when $s = s_0$, with constant tangent $T_k$ on each open edge
$(s_0 + k \Delta s, s_0 + (k + 1) \Delta s)$. -/
noncomputable def polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ Δs : ℝ) (T : ℤ → Fin 3 → ℝ) (s : ℝ) :
    Fin 3 → ℝ :=
  let k : ℤ := ⌊(s - s₀) / Δs⌋
  polygonalVertex X₀ Δs T k + (s - (s₀ + (k : ℝ) * Δs)) • T k

/-- Unfolding formula for `polygonalCurve`. -/
theorem polygonalCurve_def (X₀ : Fin 3 → ℝ) (s₀ Δs : ℝ) (T : ℤ → Fin 3 → ℝ) (s : ℝ) :
    polygonalCurve X₀ s₀ Δs T s =
      polygonalVertex X₀ Δs T ⌊(s - s₀) / Δs⌋ +
        (s - (s₀ + (⌊(s - s₀) / Δs⌋ : ℝ) * Δs)) • T ⌊(s - s₀) / Δs⌋ := by rfl

private lemma floor_eq_of_mem_Ico {s₀ Δs s : ℝ} {k : ℤ} (hΔ : 0 < Δs)
    (hs : s ∈ Set.Ico (s₀ + (k : ℝ) * Δs) (s₀ + ((k + 1 : ℤ) : ℝ) * Δs)) :
    ⌊(s - s₀) / Δs⌋ = k := by
  rw [Int.floor_eq_iff]
  refine ⟨(le_div_iff₀ hΔ).mpr (by linarith [hs.1]), (div_lt_iff₀ hΔ).mpr ?_⟩
  have h1 := hs.2; push_cast at h1; linarith

/-- Evaluation of `polygonalCurve` at each corner node $s_0 + k \Delta s$ recovers vertex $V_k$. -/
theorem polygonalCurve_at_vertex (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ} (hΔ : 0 < Δs)
    (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    polygonalCurve X₀ s₀ Δs T (s₀ + (k : ℝ) * Δs) = polygonalVertex X₀ Δs T k := by
  have hdiv : (s₀ + (k : ℝ) * Δs - s₀) / Δs = (k : ℝ) := by field_simp [hΔ.ne']; ring
  rw [polygonalCurve_def, hdiv, Int.floor_intCast, sub_self, zero_smul, add_zero]

/-- On each closed edge $[s_0 + k \Delta s, s_0 + (k + 1) \Delta s]$, `polygonalCurve` agrees with
the affine segment $V_k + (s - (s_0 + k \Delta s)) T_k$. -/
theorem polygonalCurve_eq_on_Icc {X₀ : Fin 3 → ℝ} {s₀ Δs : ℝ} {T : ℤ → Fin 3 → ℝ} {k : ℤ}
    (hΔ : 0 < Δs)
    {s : ℝ} (hs : s ∈ Set.Icc (s₀ + (k : ℝ) * Δs) (s₀ + ((k + 1 : ℤ) : ℝ) * Δs)) :
    polygonalCurve X₀ s₀ Δs T s =
      polygonalVertex X₀ Δs T k + (s - (s₀ + (k : ℝ) * Δs)) • T k := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [polygonalCurve_at_vertex X₀ s₀ hΔ T (k + 1), polygonalVertex_succ]
    have hsub : s₀ + ((k + 1 : ℤ) : ℝ) * Δs - (s₀ + (k : ℝ) * Δs) = Δs := by push_cast; ring
    rw [hsub]
  · rw [polygonalCurve_def, floor_eq_of_mem_Ico hΔ ⟨hs.1, hlt⟩]

/-- Rigid-movement equivariance of `polygonalVertex` under translation by $c$ and right linear
transformation by $R$. -/
theorem polygonalVertex_rigid (c X₀ : Fin 3 → ℝ) (Δs : ℝ) (T : ℤ → Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (k : ℤ) :
    polygonalVertex (c + X₀ ᵥ* R) Δs (fun j ↦ T j ᵥ* R) k =
      c + polygonalVertex X₀ Δs T k ᵥ* R := by
  cases k with
  | ofNat n =>
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [Int.ofNat_eq_natCast] at ih ⊢; push_cast
      rw [polygonalVertex_succ, polygonalVertex_succ, ih, Matrix.add_vecMul, Matrix.smul_vecMul,
        add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      change (c + X₀ ᵥ* R) - Δs • (T (-1) ᵥ* R) = c + (X₀ - Δs • T (-1)) ᵥ* R
      rw [Matrix.sub_vecMul, Matrix.smul_vecMul]; abel
    | succ m ih =>
      have hneg : (Int.negSucc (m + 1) : ℤ) = Int.negSucc m - 1 := by omega
      rw [hneg, polygonalVertex_pred, polygonalVertex_pred, ih, Matrix.sub_vecMul,
        Matrix.smul_vecMul]; abel

/-- Rigid-movement equivariance of `polygonalCurve` under $X \mapsto c + X R$. -/
theorem polygonalCurve_rigid (c X₀ : Fin 3 → ℝ) (s₀ Δs : ℝ) (T : ℤ → Fin 3 → ℝ)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) :
    polygonalCurve (c + X₀ ᵥ* R) s₀ Δs (fun j ↦ T j ᵥ* R) s =
      c + polygonalCurve X₀ s₀ Δs T s ᵥ* R := by
  rw [polygonalCurve_def, polygonalCurve_def, polygonalVertex_rigid, Matrix.add_vecMul,
    Matrix.smul_vecMul, add_assoc]

private lemma hasDerivAt_affine_edge (v w : Fin 3 → ℝ) (a s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ v + (u - a) • w) w s := by
  simpa using (((hasDerivAt_id' s).sub_const a).smul_const w).const_add v

private lemma hasDerivWithinAt_Iic_polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    HasDerivWithinAt (polygonalCurve X₀ s₀ Δs T) (T (k - 1))
      (Set.Iic (s₀ + (k : ℝ) * Δs)) (s₀ + (k : ℝ) * Δs) := by
  let a : ℝ := s₀ + (k : ℝ) * Δs
  have hlt : s₀ + ((k - 1 : ℤ) : ℝ) * Δs < a := by simp only [a]; push_cast; linarith
  have hev : polygonalCurve X₀ s₀ Δs T =ᶠ[nhdsWithin a (Set.Iic a)]
      fun u ↦ polygonalVertex X₀ Δs T (k - 1) +
        (u - (s₀ + ((k - 1 : ℤ) : ℝ) * Δs)) • T (k - 1) := by
    filter_upwards [Ioc_mem_nhdsLE hlt] with u hu
    refine polygonalCurve_eq_on_Icc hΔ ⟨hu.1.le, ?_⟩
    rw [sub_add_cancel]; exact hu.2
  exact (hasDerivAt_affine_edge _ _ _ a).hasDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin Set.self_mem_Iic)

private lemma hasDerivWithinAt_Ici_polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    HasDerivWithinAt (polygonalCurve X₀ s₀ Δs T) (T k)
      (Set.Ici (s₀ + (k : ℝ) * Δs)) (s₀ + (k : ℝ) * Δs) := by
  let a : ℝ := s₀ + (k : ℝ) * Δs
  have hlt : a < s₀ + ((k + 1 : ℤ) : ℝ) * Δs := by simp only [a]; push_cast; linarith
  have hev : polygonalCurve X₀ s₀ Δs T =ᶠ[nhdsWithin a (Set.Ici a)]
      fun u ↦ polygonalVertex X₀ Δs T k + (u - a) • T k := by
    filter_upwards [Ico_mem_nhdsGE hlt] with u hu
    exact polygonalCurve_eq_on_Icc hΔ ⟨hu.1, hu.2.le⟩
  exact (hasDerivAt_affine_edge _ _ _ a).hasDerivWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin Set.self_mem_Ici)

/-- The piecewise-linear polygonal curve is globally continuous on $\mathbb{R}$. -/
theorem continuous_polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ} (hΔ : 0 < Δs)
    (T : ℤ → Fin 3 → ℝ) : Continuous (polygonalCurve X₀ s₀ Δs T) := by
  rw [continuous_iff_continuousAt]; intro s
  let k : ℤ := ⌊(s - s₀) / Δs⌋
  have hlo : s₀ + (k : ℝ) * Δs ≤ s := by
    have hk := (le_div_iff₀ hΔ).mp (Int.floor_le ((s - s₀) / Δs)); linarith
  have hhi : s < s₀ + ((k + 1 : ℤ) : ℝ) * Δs := by
    have hk := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one ((s - s₀) / Δs)); push_cast; linarith
  rcases eq_or_lt_of_le hlo with hs_eq | hlt_lo
  · rw [← hs_eq, continuousAt_iff_continuous_left_right]
    exact ⟨(hasDerivWithinAt_Iic_polygonalCurve X₀ s₀ hΔ T k).continuousWithinAt,
      (hasDerivWithinAt_Ici_polygonalCurve X₀ s₀ hΔ T k).continuousWithinAt⟩
  · have hev : polygonalCurve X₀ s₀ Δs T =ᶠ[nhds s]
        fun u ↦ polygonalVertex X₀ Δs T k + (u - (s₀ + (k : ℝ) * Δs)) • T k := by
      filter_upwards [Ioo_mem_nhds hlt_lo hhi] with u hu
      exact polygonalCurve_eq_on_Icc hΔ ⟨hu.1.le, hu.2.le⟩
    exact (hasDerivAt_affine_edge _ _ _ s).continuousAt.congr hev.symm

/-- On each open edge $(s_0 + k \Delta s, s_0 + (k + 1) \Delta s)$, the derivative of
`polygonalCurve` equals the constant edge tangent vector $T_k$. -/
theorem deriv_polygonalCurve_on_edge (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ} (hΔ : 0 < Δs)
    (T : ℤ → Fin 3 → ℝ) (k : ℤ) {s : ℝ}
    (hs : s ∈ Set.Ioo (s₀ + (k : ℝ) * Δs) (s₀ + ((k + 1 : ℤ) : ℝ) * Δs)) :
    deriv (polygonalCurve X₀ s₀ Δs T) s = T k := by
  have hev : polygonalCurve X₀ s₀ Δs T =ᶠ[nhds s]
      fun u ↦ polygonalVertex X₀ Δs T k + (u - (s₀ + (k : ℝ) * Δs)) • T k := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
    exact polygonalCurve_eq_on_Icc hΔ ⟨hu.1.le, hu.2.le⟩
  exact ((hasDerivAt_affine_edge _ _ _ s).congr_of_eventuallyEq hev).deriv

/-- At each vertex $s_0 + k \Delta s$, the left-hand derivative $\mathbf{T}(s_k^-)$ of
`polygonalCurve` equals $T_{k-1}$. -/
theorem derivWithin_Iic_polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ} (hΔ : 0 < Δs)
    (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    derivWithin (polygonalCurve X₀ s₀ Δs T) (Set.Iic (s₀ + (k : ℝ) * Δs)) (s₀ + (k : ℝ) * Δs) =
      T (k - 1) :=
  (hasDerivWithinAt_Iic_polygonalCurve X₀ s₀ hΔ T k).derivWithin
    (uniqueDiffOn_Iic _ _ Set.self_mem_Iic)

/-- At each vertex $s_0 + k \Delta s$, the right-hand derivative $\mathbf{T}(s_k^+)$ of
`polygonalCurve` equals $T_k$. -/
theorem derivWithin_Ici_polygonalCurve (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ} (hΔ : 0 < Δs)
    (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    derivWithin (polygonalCurve X₀ s₀ Δs T) (Set.Ici (s₀ + (k : ℝ) * Δs)) (s₀ + (k : ℝ) * Δs) =
      T k :=
  (hasDerivWithinAt_Ici_polygonalCurve X₀ s₀ hΔ T k).derivWithin
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici)

/-- Matching of one-sided corner tangents across an edge: $\mathbf{T}(s_k^+) =
\mathbf{T}(s_{k+1}^-)$ for `polygonalCurve`. -/
theorem derivWithin_Ici_eq_derivWithin_Iic_succ (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (T : ℤ → Fin 3 → ℝ) (k : ℤ) :
    derivWithin (polygonalCurve X₀ s₀ Δs T) (Set.Ici (s₀ + (k : ℝ) * Δs)) (s₀ + (k : ℝ) * Δs) =
      derivWithin (polygonalCurve X₀ s₀ Δs T)
        (Set.Iic (s₀ + ((k + 1 : ℤ) : ℝ) * Δs)) (s₀ + ((k + 1 : ℤ) : ℝ) * Δs) := by
  rw [derivWithin_Ici_polygonalCurve X₀ s₀ hΔ T k,
    derivWithin_Iic_polygonalCurve X₀ s₀ hΔ T (k + 1), add_sub_cancel_right]

/-- For the Euclidean polygonal curve integrated from `euclidFrameChain`, the scalar triple product
and dot product of one-sided vertex tangents $(\mathbf{T}(s_{k+1}^-), \mathbf{T}(s_{k+1}^+),
\mathbf{T}(s_{k+2}^+))$ depend only on $\rho$ and $\zeta_{k+1} - \zeta_k$, independent of global
rigid movements $(X_0, F_0)$. -/
theorem polygonalCurve_euclid_corner_invariants (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : F₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (k : ℤ) :
    let X := polygonalCurve X₀ s₀ Δs (fun j ↦ frameTangent (euclidFrameChain ρ ζ F₀ j))
    let s₁ := s₀ + ((k + 1 : ℤ) : ℝ) * Δs
    let s₂ := s₀ + ((k + 2 : ℤ) : ℝ) * Δs
    euclidTripleProduct (derivWithin X (Set.Iic s₁) s₁) (derivWithin X (Set.Ici s₁) s₁)
        (derivWithin X (Set.Ici s₂) s₂) = Real.sin ρ ^ 2 * Real.sin (ζ (k + 1) - ζ k) ∧
      derivWithin X (Set.Iic s₁) s₁ ⬝ᵥ derivWithin X (Set.Ici s₂) s₂ =
        Real.cos ρ ^ 2 - Real.sin ρ ^ 2 * Real.cos (ζ (k + 1) - ζ k) := by
  intro X s₁ s₂; dsimp only [X, s₁, s₂]
  rw [derivWithin_Iic_polygonalCurve X₀ s₀ hΔ _ (k + 1), add_sub_cancel_right,
    derivWithin_Ici_polygonalCurve X₀ s₀ hΔ _ (k + 1),
    derivWithin_Ici_polygonalCurve X₀ s₀ hΔ _ (k + 2)]
  exact ⟨euclidTripleProduct_frameChain ρ ζ hF₀ k, euclidDot_frameChain ρ ζ hF₀ k⟩

/-- For the Minkowski polygonal curve integrated from `hypFrameChain`, the Minkowski triple product
and scalar product of one-sided vertex tangents $(\mathbf{T}(s_{k+1}^-), \mathbf{T}(s_{k+1}^+),
\mathbf{T}(s_{k+2}^+))$ depend only on $\rho$ and $\zeta_{k+1} - \zeta_k$, independent of global
Lorentz rigid movements $(X_0, F_0)$. -/
theorem polygonalCurve_minkowski_corner_invariants (X₀ : Fin 3 → ℝ) (s₀ : ℝ) {Δs : ℝ}
    (hΔ : 0 < Δs) (ρ : ℝ) (ζ : ℤ → ℝ) {F₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hF₀ : IsSO12 F₀) (k : ℤ) :
    let X := polygonalCurve X₀ s₀ Δs (fun j ↦ frameTangent (hypFrameChain ρ ζ F₀ j))
    let s₁ := s₀ + ((k + 1 : ℤ) : ℝ) * Δs
    let s₂ := s₀ + ((k + 2 : ℤ) : ℝ) * Δs
    minkowskiTripleProduct (derivWithin X (Set.Iic s₁) s₁) (derivWithin X (Set.Ici s₁) s₁)
        (derivWithin X (Set.Ici s₂) s₂) = Real.sinh ρ ^ 2 * Real.sin (ζ (k + 1) - ζ k) ∧
      minkowskiDot (derivWithin X (Set.Iic s₁) s₁) (derivWithin X (Set.Ici s₂) s₂) =
        Real.cosh ρ ^ 2 + Real.sinh ρ ^ 2 * Real.cos (ζ (k + 1) - ζ k) := by
  intro X s₁ s₂; dsimp only [X, s₁, s₂]
  rw [derivWithin_Iic_polygonalCurve X₀ s₀ hΔ _ (k + 1), add_sub_cancel_right,
    derivWithin_Ici_polygonalCurve X₀ s₀ hΔ _ (k + 1),
    derivWithin_Ici_polygonalCurve X₀ s₀ hΔ _ (k + 2)]
  exact ⟨minkowskiTripleProduct_frameChain ρ ζ hF₀ k, minkowskiDot_frameChain ρ ζ hF₀ k⟩

end Papers.arxiv_2311_01611
