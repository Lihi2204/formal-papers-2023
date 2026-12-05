module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Lin He and Lisa Wang,
   "A representation for the Expected Signature of Brownian motion up to the first exit time of
   the planar unit disc", arXiv:2311.03279v1, https://arxiv.org/abs/2311.03279v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.MvPolynomial.Laplacian

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Planar Unit-Disc Geometry, Polar Coordinate Calculus, and Polynomial Poisson Solver

This module develops the planar unit-disc calculus and algebraic-analytic Poisson foundation on
`EuclideanSpace ℝ (Fin 2)` underlying the Lyons–Ni boundary value problem and its polar reduction:

- the open unit disc `unitDisc`, closed unit disc `closedUnitDisc`, boundary circle `unitCircle`,
  polar coordinate parameterization `polarPoint`, and exact planar rotation linear isometries
  `rotEuclidean`,
- exact polar coordinate differentiation formulas (`deriv_polar_r`, `deriv_polar_theta`,
  `partialZ_zero_polar`, `partialZ_one_polar`, and `laplacian_polar`) together with rotational
  transformation identities for first partial derivatives and the Euclidean Laplacian,
- the exact polynomial Dirichlet Poisson solver `discPoissonPoly` on `MvPolynomial (Fin 2) ℝ`
  solving $\Delta u = f$ with $u = (1 - x^2 - y^2) q$, total-degree bounds, radial polynomial
  restriction `polyAtRadial`, and analytic Dirichlet uniqueness on `closedUnitDisc`.

## Main declarations

- `Papers.arxiv_2311_03279.unitDisc`, `Papers.arxiv_2311_03279.closedUnitDisc`,
  `Papers.arxiv_2311_03279.unitCircle`, `Papers.arxiv_2311_03279.polarPoint`,
  `Papers.arxiv_2311_03279.rotEuclidean`, `Papers.arxiv_2311_03279.exists_polarPoint`.
- `Papers.arxiv_2311_03279.partialZ`, `Papers.arxiv_2311_03279.deriv_polar_r`,
  `Papers.arxiv_2311_03279.deriv_polar_theta`, `Papers.arxiv_2311_03279.partialZ_zero_polar`,
  `Papers.arxiv_2311_03279.partialZ_one_polar`, `Papers.arxiv_2311_03279.laplacian_polar`,
  `Papers.arxiv_2311_03279.laplacian_comp_rotEuclidean`.
- `Papers.arxiv_2311_03279.discFactor`, `Papers.arxiv_2311_03279.exists_unique_discPoissonPoly`,
  `Papers.arxiv_2311_03279.discPoissonPoly`, `Papers.arxiv_2311_03279.laplacian_discPoissonPoly`,
  `Papers.arxiv_2311_03279.totalDegree_discPoissonPoly_le`,
  `Papers.arxiv_2311_03279.discPoissonPoly_unique_eval`, `Papers.arxiv_2311_03279.polyAtRadial`,
  `Papers.arxiv_2311_03279.eval_pderiv_eq_partialZ`.

## Source correspondence

- `main.tex` (`arXiv:2311.03279v1`, Sections 2–3):
  - Section 2 (Lyons–Ni PDE and boundary condition): `unitDisc`, `closedUnitDisc`, `unitCircle`,
    `discPoissonPoly`, `laplacian_discPoissonPoly`, `discPoissonPoly_unique_eval`.
  - Lemma 3.1, Corollary 3.2: `polarPoint`, `rotEuclidean`, `rotEuclidean_polarPoint`,
    `laplacian_comp_rotEuclidean`.
  - Lemma 3.3 (polar Lyons–Ni PDE and radial ODE): `partialZ`, `partialZ_zero_polar`,
    `partialZ_one_polar`, `laplacian_polar`, `polyAtRadial`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2311_03279

/-! ### 1. Planar Unit Disc and Polar Coordinate Geometry -/

/-- Open planar unit disc $\mathbb{D} = \{z \in \mathbb{R}^2 : \|z\| < 1\}$. -/
def unitDisc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

/-- Closed planar unit disc $\overline{\mathbb{D}} = \{z \in \mathbb{R}^2 : \|z\| \le 1\}$. -/
def closedUnitDisc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- Unit circle $\partial\mathbb{D} = \{z \in \mathbb{R}^2 : \|z\| = 1\}$. -/
def unitCircle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

theorem unitDisc_def : unitDisc = Metric.ball 0 1 := rfl
theorem closedUnitDisc_def : closedUnitDisc = Metric.closedBall 0 1 := rfl
theorem unitCircle_def : unitCircle = Metric.sphere 0 1 := rfl

@[simp] theorem mem_unitDisc_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unitDisc ↔ ‖z‖ < 1 := by simp [unitDisc_def]

@[simp] theorem mem_closedUnitDisc_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ closedUnitDisc ↔ ‖z‖ ≤ 1 := by simp [closedUnitDisc_def]

@[simp] theorem mem_unitCircle_iff {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ unitCircle ↔ ‖z‖ = 1 := by simp [unitCircle_def]

/-- Polar coordinate point $(r \cos\theta, r \sin\theta) \in \mathbb{R}^2$. -/
def polarPoint (r θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r * Real.cos θ, r * Real.sin θ]

theorem polarPoint_def (r θ : ℝ) : polarPoint r θ = !₂[r * Real.cos θ, r * Real.sin θ] := rfl

@[simp] theorem polarPoint_apply_zero (r θ : ℝ) : polarPoint r θ 0 = r * Real.cos θ := rfl
@[simp] theorem polarPoint_apply_one (r θ : ℝ) : polarPoint r θ 1 = r * Real.sin θ := rfl

@[simp] theorem polarPoint_zero_left (θ : ℝ) : polarPoint 0 θ = 0 := by
  ext i; fin_cases i <;> simp [polarPoint_def]

/-- At angle $0$, `polarPoint r 0` lies on the horizontal axis at $(r, 0)$. -/
@[simp] theorem polarPoint_zero_angle (r : ℝ) : polarPoint r 0 = !₂[r, 0] := by
  ext i; fin_cases i <;> simp [polarPoint_def]

/-- Counterclockwise planar rotation by angle $\theta$ as a linear isometry equivalence on
`EuclideanSpace ℝ (Fin 2)`. -/
def rotEuclidean (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := !₂[Real.cos θ * z 0 - Real.sin θ * z 1, Real.sin θ * z 0 + Real.cos θ * z 1]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
  invFun z := !₂[Real.cos (-θ) * z 0 - Real.sin (-θ) * z 1,
    Real.sin (-θ) * z 0 + Real.cos (-θ) * z 1]
  left_inv z := by
    ext i; fin_cases i
    · simp; linear_combination z 0 * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination z 1 * Real.cos_sq_add_sin_sq θ
  right_inv z := by
    ext i; fin_cases i
    · simp; linear_combination z 0 * Real.cos_sq_add_sin_sq θ
    · simp; linear_combination z 1 * Real.cos_sq_add_sin_sq θ
  norm_map' z := by
    have hsq :
        ‖(!₂[Real.cos θ * z 0 - Real.sin θ * z 1,
          Real.sin θ * z 0 + Real.cos θ * z 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.cos_sq_add_sin_sq θ
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

theorem rotEuclidean_def (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotEuclidean θ z =
      !₂[Real.cos θ * z 0 - Real.sin θ * z 1, Real.sin θ * z 0 + Real.cos θ * z 1] := rfl

@[simp] theorem rotEuclidean_apply_zero (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotEuclidean θ z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := rfl

@[simp] theorem rotEuclidean_apply_one (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotEuclidean θ z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := rfl

/-- Rotation by $0$ is the identity linear isometry equivalence. -/
@[simp] theorem rotEuclidean_zero :
    rotEuclidean 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)) := by
  ext z i; fin_cases i <;> simp [rotEuclidean_def]

/-- Planar rotations compose by angle addition. -/
theorem rotEuclidean_add (θ φ : ℝ) :
    rotEuclidean (θ + φ) = (rotEuclidean φ).trans (rotEuclidean θ) := by
  ext z i; fin_cases i <;> simp [rotEuclidean_def, Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rotEuclidean_apply_rotEuclidean (θ φ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    rotEuclidean θ (rotEuclidean φ z) = rotEuclidean (θ + φ) z := by
  rw [rotEuclidean_add, LinearIsometryEquiv.trans_apply]

/-- The inverse of `rotEuclidean θ` is `rotEuclidean (-θ)`. -/
@[simp] theorem rotEuclidean_symm (θ : ℝ) :
    (rotEuclidean θ).symm = rotEuclidean (-θ) := by ext z i; rfl

/-- Rotation by $\pi$ is negation on `EuclideanSpace ℝ (Fin 2)`. -/
theorem rotEuclidean_pi_eq_neg (z : EuclideanSpace ℝ (Fin 2)) :
    rotEuclidean Real.pi z = -z := by ext i; fin_cases i <;> simp [rotEuclidean_def]

/-- Rotating `polarPoint r φ` by angle `θ` shifts the angle to `θ + φ`. -/
@[simp] theorem rotEuclidean_polarPoint (θ r φ : ℝ) :
    rotEuclidean θ (polarPoint r φ) = polarPoint r (θ + φ) := by
  ext i; fin_cases i <;> simp [rotEuclidean_def, polarPoint_def, Real.cos_add, Real.sin_add] <;>
    ring

/-- Rotating the radial point `(r, 0)` by angle `θ` yields `polarPoint r θ`. -/
theorem rotEuclidean_radial (θ r : ℝ) :
    rotEuclidean θ (polarPoint r 0) = polarPoint r θ := by
  rw [rotEuclidean_polarPoint, add_zero]

/-- Euclidean norm of `polarPoint r θ`. -/
@[simp] theorem norm_polarPoint (r θ : ℝ) : ‖polarPoint r θ‖ = |r| := by
  refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
  simp only [Fin.isValue, polarPoint_apply_zero, polarPoint_apply_one]
  linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ

/-- `polarPoint r θ` belongs to `unitDisc` iff `|r| < 1`. -/
theorem polarPoint_mem_unitDisc_iff {r θ : ℝ} :
    polarPoint r θ ∈ unitDisc ↔ |r| < 1 := by rw [mem_unitDisc_iff, norm_polarPoint]

/-- `polarPoint r θ` belongs to `closedUnitDisc` iff `|r| ≤ 1`. -/
theorem polarPoint_mem_closedUnitDisc_iff {r θ : ℝ} :
    polarPoint r θ ∈ closedUnitDisc ↔ |r| ≤ 1 := by rw [mem_closedUnitDisc_iff, norm_polarPoint]

/-- `polarPoint r θ` belongs to `unitCircle` iff `|r| = 1`. -/
theorem polarPoint_mem_unitCircle_iff {r θ : ℝ} :
    polarPoint r θ ∈ unitCircle ↔ |r| = 1 := by rw [mem_unitCircle_iff, norm_polarPoint]

/-- Every point `z : EuclideanSpace ℝ (Fin 2)` admits polar coordinates with `r = ‖z‖ ≥ 0`. -/
theorem exists_polarPoint (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ r ≥ 0, ∃ θ : ℝ, z = polarPoint r θ ∧ r = ‖z‖ := by
  let w : ℂ := ⟨z 0, z 1⟩
  have hw : ‖w‖ = ‖z‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [Complex.sq_norm, Complex.normSq_mk, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; ring
  refine ⟨‖z‖, norm_nonneg z, w.arg, ?_, rfl⟩
  ext i; fin_cases i
  · simpa [polarPoint_apply_zero, w, hw] using (Complex.norm_mul_cos_arg w).symm
  · simpa [polarPoint_apply_one, w, hw] using (Complex.norm_mul_sin_arg w).symm

/-- Polar coordinate decomposition on the open unit disc `unitDisc` with `r ∈ [0, 1)`. -/
theorem exists_polarPoint_of_mem_unitDisc {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ unitDisc) :
    ∃ r ∈ Set.Ico (0 : ℝ) 1, ∃ θ : ℝ, z = polarPoint r θ ∧ r = ‖z‖ := by
  obtain ⟨r, hr0, θ, hzpolar, hrnorm⟩ := exists_polarPoint z
  exact ⟨r, ⟨hr0, hrnorm ▸ mem_unitDisc_iff.mp hz⟩, θ, hzpolar, hrnorm⟩

/-- Polar coordinate decomposition on the unit circle `unitCircle` with `r = 1`. -/
theorem exists_polarPoint_of_mem_unitCircle {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ unitCircle) :
    ∃ θ : ℝ, z = polarPoint 1 θ := by
  obtain ⟨r, _, θ, hzpolar, hrnorm⟩ := exists_polarPoint z
  exact ⟨θ, by rw [hzpolar, hrnorm, mem_unitCircle_iff.mp hz]⟩

/-! ### 2. Polar Coordinate Calculus and Rotational Transformation -/

/-- Directional partial derivative $\partial_{z_i} g(z)$ along the $i$-th standard basis vector of
`EuclideanSpace ℝ (Fin 2)`. -/
def partialZ (i : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ g z (EuclideanSpace.single i 1)

theorem partialZ_def (i : Fin 2) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    partialZ i g z = fderiv ℝ g z (EuclideanSpace.single i 1) := rfl

private lemma vec_eq_linear_comb (v : EuclideanSpace ℝ (Fin 2)) :
    v = v 0 • EuclideanSpace.single 0 1 + v 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma fderiv_apply_eq_partialZ (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ g z v = v 0 * partialZ 0 g z + v 1 * partialZ 1 g z := by
  conv_lhs => rw [vec_eq_linear_comb v]
  simp [partialZ_def]

private lemma polarPoint_eq_smul (r θ : ℝ) : polarPoint r θ = r • polarPoint 1 θ := by
  ext i; fin_cases i <;> simp [polarPoint_def]

private lemma hasDerivAt_polarPoint_r (r θ : ℝ) :
    HasDerivAt (fun ρ ↦ polarPoint ρ θ) (polarPoint 1 θ) r := by
  rw [show (fun ρ : ℝ ↦ polarPoint ρ θ) = fun ρ ↦ ρ • polarPoint 1 θ from
    funext fun ρ ↦ polarPoint_eq_smul ρ θ]
  simpa using (hasDerivAt_id r).smul_const (polarPoint 1 θ)

private lemma contDiff_polarPoint_r (θ : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun ρ : ℝ ↦ polarPoint ρ θ) := by
  rw [show (fun ρ : ℝ ↦ polarPoint ρ θ) = fun ρ ↦ ρ • polarPoint 1 θ from
    funext fun ρ ↦ polarPoint_eq_smul ρ θ]
  exact contDiff_id.smul contDiff_const

private lemma hasDerivAt_polarPoint_theta (r θ : ℝ) :
    HasDerivAt (fun φ ↦ polarPoint r φ) (r • polarPoint 1 (θ + Real.pi / 2)) θ := by
  rw [show (fun φ : ℝ ↦ polarPoint r φ) =
      fun φ ↦ (r * Real.cos φ) • EuclideanSpace.single 0 1 +
        (r * Real.sin φ) • EuclideanSpace.single 1 1 from
    funext fun φ ↦ vec_eq_linear_comb (polarPoint r φ)]
  refine ((((Real.hasDerivAt_cos θ).const_mul r).smul_const _).add
    (((Real.hasDerivAt_sin θ).const_mul r).smul_const _)).congr_deriv ?_
  ext i; fin_cases i <;> simp [polarPoint_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

private lemma contDiff_polarPoint_theta (r : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun φ : ℝ ↦ polarPoint r φ) := by
  rw [show (fun φ : ℝ ↦ polarPoint r φ) =
      fun φ ↦ (r * Real.cos φ) • EuclideanSpace.single 0 1 +
        (r * Real.sin φ) • EuclideanSpace.single 1 1 from
    funext fun φ ↦ vec_eq_linear_comb (polarPoint r φ)]
  exact ((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
    ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)

private lemma iteratedDeriv_two_polarPoint_theta (r θ : ℝ) :
    iteratedDeriv 2 (fun φ ↦ polarPoint r φ) θ = -polarPoint r θ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hderiv : deriv (fun φ ↦ polarPoint r φ) = fun φ ↦ polarPoint r (φ + Real.pi / 2) :=
    funext fun φ ↦ by rw [(hasDerivAt_polarPoint_theta r φ).deriv, ← polarPoint_eq_smul]
  rw [hderiv, ((hasDerivAt_polarPoint_theta r (θ + Real.pi / 2)).comp_add_const θ
    (Real.pi / 2)).deriv]
  ext i; have hangle : θ + Real.pi / 2 + Real.pi / 2 = θ + Real.pi := by ring
  fin_cases i <;> simp [polarPoint_def, hangle, Real.cos_add_pi, Real.sin_add_pi]

/-- Radial derivative $\partial_r (g(r\cos\theta, r\sin\theta))$ in terms of Cartesian partials. -/
theorem deriv_polar_r {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hg : DifferentiableAt ℝ g (polarPoint r θ)) :
    deriv (fun ρ ↦ g (polarPoint ρ θ)) r =
      Real.cos θ * partialZ 0 g (polarPoint r θ) +
        Real.sin θ * partialZ 1 g (polarPoint r θ) := by
  have hd := hg.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_polarPoint_r r θ)
  rw [← Function.comp_def, hd.deriv, fderiv_apply_eq_partialZ]; simp [polarPoint_def]

/-- Angular derivative $\partial_\theta (g(r\cos\theta, r\sin\theta))$ in terms of Cartesian
partials. -/
theorem deriv_polar_theta {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hg : DifferentiableAt ℝ g (polarPoint r θ)) :
    deriv (fun φ ↦ g (polarPoint r φ)) θ =
      r * (-Real.sin θ * partialZ 0 g (polarPoint r θ) +
        Real.cos θ * partialZ 1 g (polarPoint r θ)) := by
  have hd := hg.hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_polarPoint_theta r θ)
  rw [← Function.comp_def, hd.deriv, map_smul, smul_eq_mul, fderiv_apply_eq_partialZ]
  simp [polarPoint_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Inverse polar formula for $\partial_{z_1} g$ at `polarPoint r θ` when `r ≠ 0`. -/
theorem partialZ_zero_polar {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hg : DifferentiableAt ℝ g (polarPoint r θ)) (hr : r ≠ 0) :
    partialZ 0 g (polarPoint r θ) =
      Real.cos θ * deriv (fun ρ ↦ g (polarPoint ρ θ)) r -
        (Real.sin θ / r) * deriv (fun φ ↦ g (polarPoint r φ)) θ := by
  rw [deriv_polar_r hg, deriv_polar_theta hg]
  have hsr : Real.sin θ / r * (r * (-Real.sin θ * partialZ 0 g (polarPoint r θ) +
      Real.cos θ * partialZ 1 g (polarPoint r θ))) =
      Real.sin θ * (-Real.sin θ * partialZ 0 g (polarPoint r θ) +
        Real.cos θ * partialZ 1 g (polarPoint r θ)) := by field_simp
  rw [hsr]; linear_combination -partialZ 0 g (polarPoint r θ) * Real.cos_sq_add_sin_sq θ

/-- Inverse polar formula for $\partial_{z_2} g$ at `polarPoint r θ` when `r ≠ 0`. -/
theorem partialZ_one_polar {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hg : DifferentiableAt ℝ g (polarPoint r θ)) (hr : r ≠ 0) :
    partialZ 1 g (polarPoint r θ) =
      Real.sin θ * deriv (fun ρ ↦ g (polarPoint ρ θ)) r +
        (Real.cos θ / r) * deriv (fun φ ↦ g (polarPoint r φ)) θ := by
  rw [deriv_polar_r hg, deriv_polar_theta hg]
  have hcr : Real.cos θ / r * (r * (-Real.sin θ * partialZ 0 g (polarPoint r θ) +
      Real.cos θ * partialZ 1 g (polarPoint r θ))) =
      Real.cos θ * (-Real.sin θ * partialZ 0 g (polarPoint r θ) +
        Real.cos θ * partialZ 1 g (polarPoint r θ)) := by field_simp
  rw [hcr]; linear_combination -partialZ 1 g (polarPoint r θ) * Real.cos_sq_add_sin_sq θ

/-- Polar coordinate representation of the planar Euclidean Laplacian at `polarPoint r θ`
for `r ≠ 0`:
$\Delta g = \partial_r^2 g + \frac{1}{r}\partial_r g + \frac{1}{r^2}\partial_\theta^2 g$. -/
theorem laplacian_polar {g : EuclideanSpace ℝ (Fin 2) → ℝ} {r θ : ℝ}
    (hg : ContDiffAt ℝ 2 g (polarPoint r θ)) (hr : r ≠ 0) :
    Laplacian.laplacian g (polarPoint r θ) =
      iteratedDeriv 2 (fun ρ ↦ g (polarPoint ρ θ)) r +
        (1 / r) * deriv (fun ρ ↦ g (polarPoint ρ θ)) r +
        (1 / r ^ 2) * iteratedDeriv 2 (fun φ ↦ g (polarPoint r φ)) θ := by
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).map (rotEuclidean θ)
  have hb0 : b 0 = polarPoint 1 θ := by
    ext i; fin_cases i <;> simp [b, rotEuclidean_def, polarPoint_def]
  have hb1 : b 1 = polarPoint 1 (θ + Real.pi / 2) := by
    ext i; fin_cases i <;>
      simp [b, rotEuclidean_def, polarPoint_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have hlap : Laplacian.laplacian g (polarPoint r θ) =
      fderiv ℝ (fderiv ℝ g) (polarPoint r θ) (polarPoint 1 θ) (polarPoint 1 θ) +
        fderiv ℝ (fderiv ℝ g) (polarPoint r θ)
          (polarPoint 1 (θ + Real.pi / 2)) (polarPoint 1 (θ + Real.pi / 2)) := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b)
      (polarPoint r θ), Fin.sum_univ_two, hb0, hb1, iteratedFDeriv_two_apply,
      iteratedFDeriv_two_apply]
    simp
  have hγr_iter2 : iteratedDeriv 2 (fun ρ ↦ polarPoint ρ θ) r = 0 := by
    have hfun : (fun ρ : ℝ ↦ polarPoint ρ θ) = fun ρ ↦ 0 + ρ • polarPoint 1 θ :=
      funext fun ρ ↦ by rw [zero_add, polarPoint_eq_smul]
    rw [hfun, TauCeti.iteratedDeriv_two_const_add_smul]; rfl
  have hr2 : iteratedDeriv 2 (fun ρ ↦ g (polarPoint ρ θ)) r =
      fderiv ℝ (fderiv ℝ g) (polarPoint r θ) (polarPoint 1 θ) (polarPoint 1 θ) := by
    simpa [Function.comp_def, (hasDerivAt_polarPoint_r r θ).deriv, hγr_iter2] using
      TauCeti.iteratedDeriv_two_comp (f := g) (γ := fun ρ ↦ polarPoint ρ θ) (t := r)
        hg (contDiff_polarPoint_r θ).contDiffAt
  have hθ2 : iteratedDeriv 2 (fun φ ↦ g (polarPoint r φ)) θ =
      r ^ 2 * fderiv ℝ (fderiv ℝ g) (polarPoint r θ)
        (polarPoint 1 (θ + Real.pi / 2)) (polarPoint 1 (θ + Real.pi / 2)) -
      r * deriv (fun ρ ↦ g (polarPoint ρ θ)) r := by
    have h := TauCeti.iteratedDeriv_two_comp (f := g) (γ := fun φ ↦ polarPoint r φ) (t := θ)
      hg (contDiff_polarPoint_theta r).contDiffAt
    have hdr := ((hg.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_polarPoint_r r θ)).deriv
    have hrad : fderiv ℝ g (polarPoint r θ) (-polarPoint r θ) =
        -(r * deriv (fun ρ ↦ g (polarPoint ρ θ)) r) := by
      rw [congrArg Neg.neg (polarPoint_eq_smul r θ), map_neg, map_smul, smul_eq_mul, ← hdr,
        Function.comp_def]
    simp only [Function.comp_def, (hasDerivAt_polarPoint_theta r θ).deriv,
      iteratedDeriv_two_polarPoint_theta, map_smul, smul_apply, smul_eq_mul, hrad] at h
    linarith
  rw [hlap, ← hr2]
  have hθ2_div : (1 / r ^ 2) * iteratedDeriv 2 (fun φ ↦ g (polarPoint r φ)) θ =
      fderiv ℝ (fderiv ℝ g) (polarPoint r θ)
        (polarPoint 1 (θ + Real.pi / 2)) (polarPoint 1 (θ + Real.pi / 2)) -
      (1 / r) * deriv (fun ρ ↦ g (polarPoint ρ θ)) r := by rw [hθ2]; field_simp
  linarith

/-- Rotational invariance of the planar Euclidean Laplacian under `rotEuclidean θ`. -/
@[simp] theorem laplacian_comp_rotEuclidean (θ : ℝ) (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    Laplacian.laplacian (g ∘ rotEuclidean θ) z = Laplacian.laplacian g (rotEuclidean θ z) :=
  congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right (rotEuclidean θ) g) z

/-- Chain rule for $\partial_{z_1}(g \circ R(\theta))$. -/
theorem partialZ_comp_rotEuclidean_zero (θ : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g (rotEuclidean θ z)) :
    partialZ 0 (g ∘ rotEuclidean θ) z =
      Real.cos θ * partialZ 0 g (rotEuclidean θ z) +
        Real.sin θ * partialZ 1 g (rotEuclidean θ z) := by
  have hd := hg.hasFDerivAt.comp z (rotEuclidean θ).toContinuousLinearMap.hasFDerivAt
  rw [partialZ_def, hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (rotEuclidean θ z) (rotEuclidean θ (EuclideanSpace.single 0 1)) = _
  rw [fderiv_apply_eq_partialZ]; simp [rotEuclidean_def]

/-- Chain rule for $\partial_{z_2}(g \circ R(\theta))$. -/
theorem partialZ_comp_rotEuclidean_one (θ : ℝ) {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z : EuclideanSpace ℝ (Fin 2)} (hg : DifferentiableAt ℝ g (rotEuclidean θ z)) :
    partialZ 1 (g ∘ rotEuclidean θ) z =
      -Real.sin θ * partialZ 0 g (rotEuclidean θ z) +
        Real.cos θ * partialZ 1 g (rotEuclidean θ z) := by
  have hd := hg.hasFDerivAt.comp z (rotEuclidean θ).toContinuousLinearMap.hasFDerivAt
  rw [partialZ_def, hd.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ g (rotEuclidean θ z) (rotEuclidean θ (EuclideanSpace.single 1 1)) = _
  rw [fderiv_apply_eq_partialZ]; simp [rotEuclidean_def]

/-! ### 3. Exact Polynomial Poisson Solver on the Planar Unit Disc -/

/-- Boundary-vanishing quadratic factor $1 - x^2 - y^2 \in \mathbb{R}[X_0, X_1]$ of the unit
disc. -/
def discFactor : MvPolynomial (Fin 2) ℝ := 1 - MvPolynomial.normSq (Fin 2) ℝ

theorem discFactor_def : discFactor = 1 - MvPolynomial.normSq (Fin 2) ℝ := rfl

/-- Explicit monomial expansion $1 - X_0^2 - X_1^2$ of `discFactor`. -/
theorem discFactor_eq : discFactor = 1 - MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 := by
  rw [discFactor_def, MvPolynomial.normSq_def, Fin.sum_univ_two, sub_sub]

/-- Evaluating `discFactor` at `z : EuclideanSpace ℝ (Fin 2)` yields `1 - ‖z‖ ^ 2`. -/
@[simp] theorem eval_discFactor (z : EuclideanSpace ℝ (Fin 2)) :
    MvPolynomial.eval z discFactor = 1 - ‖z‖ ^ 2 := by
  rw [discFactor_def, map_sub, map_one, MvPolynomial.eval_normSq, EuclideanSpace.real_norm_sq_eq]

/-- `discFactor` vanishes on the unit circle `unitCircle`. -/
theorem eval_discFactor_eq_zero_of_mem_unitCircle {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ unitCircle) :
    MvPolynomial.eval z discFactor = 0 := by
  rw [eval_discFactor, mem_unitCircle_iff.mp hz, one_pow, sub_self]

private lemma totalDegree_discFactor_le : discFactor.totalDegree ≤ 2 := by
  rw [discFactor_def]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (max_le (by simp) (MvPolynomial.isHomogeneous_normSq (Fin 2) ℝ).totalDegree_le)

private lemma homogeneousComponent_laplacian_eq_zero_of_ne (q : MvPolynomial (Fin 2) ℝ)
    {k i : ℕ} (hi : i ≠ k + 2) :
    MvPolynomial.homogeneousComponent k
      (MvPolynomial.laplacian (MvPolynomial.homogeneousComponent i q)) = 0 := by
  rcases lt_or_ge i 2 with hi2 | hi2
  · rw [(MvPolynomial.homogeneousComponent_isHomogeneous i q).laplacian_eq_zero_of_le_one
      (by omega), map_zero]
  · rw [MvPolynomial.homogeneousComponent_of_mem
      (MvPolynomial.homogeneousComponent_isHomogeneous i q).laplacian,
      ite_eq_right_iff.2 (by omega)]

private lemma homogeneousComponent_laplacian_normSq_mul_eq_zero_of_ne
    (q : MvPolynomial (Fin 2) ℝ) {k i : ℕ} (hi : i ≠ k) :
    MvPolynomial.homogeneousComponent k
      (MvPolynomial.laplacian
        (MvPolynomial.normSq (Fin 2) ℝ * MvPolynomial.homogeneousComponent i q)) = 0 := by
  have hihom : (MvPolynomial.laplacian
      (MvPolynomial.normSq (Fin 2) ℝ * MvPolynomial.homogeneousComponent i q)).IsHomogeneous i := by
    simpa using ((MvPolynomial.isHomogeneous_normSq (Fin 2) ℝ).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous i q)).laplacian
  rw [MvPolynomial.homogeneousComponent_of_mem hihom, ite_eq_right_iff.2 (fun h ↦ absurd h.symm hi)]

private lemma laplacian_sub_normSq_mul_homogeneousComponent (q : MvPolynomial (Fin 2) ℝ) (k : ℕ) :
    MvPolynomial.homogeneousComponent k (MvPolynomial.laplacian (discFactor * q)) =
      MvPolynomial.laplacian (MvPolynomial.homogeneousComponent (k + 2) q) -
        MvPolynomial.laplacian
          (MvPolynomial.normSq (Fin 2) ℝ * MvPolynomial.homogeneousComponent k q) := by
  have hmul : discFactor * q =
      (∑ i ∈ Finset.range (q.totalDegree + 1), MvPolynomial.homogeneousComponent i q) -
      ∑ i ∈ Finset.range (q.totalDegree + 1),
        MvPolynomial.normSq (Fin 2) ℝ * MvPolynomial.homogeneousComponent i q := by
    rw [← Finset.mul_sum, MvPolynomial.sum_homogeneousComponent q, discFactor_def, sub_mul,
      one_mul]
  rw [hmul, map_sub, map_sum, map_sum, map_sub, map_sum, map_sum]
  congr 1
  · by_cases hk : k + 2 ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single (k + 2)
        (fun i _ hi ↦ homogeneousComponent_laplacian_eq_zero_of_ne q hi) (fun h ↦ absurd hk h)]
      exact MvPolynomial.homogeneousComponent_eq_self
        (by simpa using (MvPolynomial.homogeneousComponent_isHomogeneous (k + 2) q).laplacian)
    · have hgt : q.totalDegree < k + 2 := by simpa [Finset.mem_range] using hk
      rw [MvPolynomial.homogeneousComponent_eq_zero (k + 2) q hgt, map_zero]
      exact Finset.sum_eq_zero fun i hi ↦ homogeneousComponent_laplacian_eq_zero_of_ne q
        (by have := Finset.mem_range.mp hi; omega)
  · by_cases hk : k ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single k
        (fun i _ hi ↦ homogeneousComponent_laplacian_normSq_mul_eq_zero_of_ne q hi)
        (fun h ↦ absurd hk h)]
      exact MvPolynomial.homogeneousComponent_eq_self (by
        simpa using ((MvPolynomial.isHomogeneous_normSq (Fin 2) ℝ).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous k q)).laplacian)
    · have hgt : q.totalDegree < k := by simpa [Finset.mem_range] using hk
      rw [MvPolynomial.homogeneousComponent_eq_zero k q hgt, mul_zero, map_zero]
      exact Finset.sum_eq_zero fun i hi ↦
        homogeneousComponent_laplacian_normSq_mul_eq_zero_of_ne q
          (by have := Finset.mem_range.mp hi; omega)

/-- Injectivity of $q \mapsto \Delta((1 - x^2 - y^2) q)$ on `MvPolynomial (Fin 2) ℝ`. -/
theorem eq_zero_of_laplacian_discFactor_mul_eq_zero (q : MvPolynomial (Fin 2) ℝ)
    (h : MvPolynomial.laplacian (discFactor * q) = 0) : q = 0 := by
  suffices ∀ m : ℕ, ∀ k : ℕ, q.totalDegree - k ≤ m → MvPolynomial.homogeneousComponent k q = 0 by
    rw [← MvPolynomial.sum_homogeneousComponent q]
    exact Finset.sum_eq_zero fun k _ ↦ this (q.totalDegree - k) k le_rfl
  intro m
  induction m with
  | zero =>
    intro k hk
    by_cases hle : q.totalDegree < k
    · exact MvPolynomial.homogeneousComponent_eq_zero k q hle
    · have hcomp := (laplacian_sub_normSq_mul_homogeneousComponent q k).symm
      rw [h, map_zero, MvPolynomial.homogeneousComponent_eq_zero (k + 2) q (by omega), map_zero,
        zero_sub, neg_eq_zero] at hcomp
      exact MvPolynomial.eq_zero_of_laplacian_normSq_mul_eq_zero hcomp
  | succ m ih =>
    intro k hk
    by_cases hle : q.totalDegree < k
    · exact MvPolynomial.homogeneousComponent_eq_zero k q hle
    · have hcomp := (laplacian_sub_normSq_mul_homogeneousComponent q k).symm
      rw [h, map_zero, ih (k + 2) (by omega), map_zero, zero_sub, neg_eq_zero] at hcomp
      exact MvPolynomial.eq_zero_of_laplacian_normSq_mul_eq_zero hcomp

private lemma laplacian_discFactor_mul_mem_restrictTotalDegree (d : ℕ)
    {q : MvPolynomial (Fin 2) ℝ} (hq : q ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :
    MvPolynomial.laplacian (discFactor * q) ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ d := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hq ⊢
  rw [MvPolynomial.laplacian_apply]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  have hp1 : ∀ p : MvPolynomial (Fin 2) ℝ, (MvPolynomial.pderiv i p).totalDegree ≤
      p.totalDegree - 1 := fun p ↦ by
    have hpsum : MvPolynomial.pderiv i p =
        ∑ k ∈ Finset.range (p.totalDegree + 1),
          MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent k p) := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent p]
      rw [map_sum]
    rw [hpsum]
    refine MvPolynomial.totalDegree_finsetSum_le fun k hk ↦ ?_
    exact ((MvPolynomial.homogeneousComponent_isHomogeneous k p).pderiv).totalDegree_le.trans
      (Nat.sub_le_sub_right (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) 1)
  calc (MvPolynomial.pderiv i (MvPolynomial.pderiv i (discFactor * q))).totalDegree
      ≤ (MvPolynomial.pderiv i (discFactor * q)).totalDegree - 1 := hp1 _
    _ ≤ (discFactor * q).totalDegree - 1 - 1 := Nat.sub_le_sub_right (hp1 _) 1
    _ ≤ (discFactor.totalDegree + q.totalDegree) - 2 := by
        have := MvPolynomial.totalDegree_mul discFactor q; omega
    _ ≤ (2 + d) - 2 := by have := totalDegree_discFactor_le; omega
    _ = d := by omega

private theorem exists_discPoissonQuotient_of_totalDegree_le (d : ℕ)
    {f : MvPolynomial (Fin 2) ℝ} (hf : f.totalDegree ≤ d) :
    ∃ q : MvPolynomial (Fin 2) ℝ,
      q.totalDegree ≤ d ∧ MvPolynomial.laplacian (discFactor * q) = f := by
  have : FiniteDimensional ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :=
    Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin 2) ℝ d)
  let T : Module.End ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ d) :=
    (MvPolynomial.laplacian ∘ₗ LinearMap.mulLeft ℝ discFactor).restrict
      (fun q hq ↦ laplacian_discFactor_mul_mem_restrictTotalDegree d hq)
  have hTinj : Function.Injective T :=
    (injective_iff_map_eq_zero T).2 fun q hq ↦
      Subtype.ext (eq_zero_of_laplacian_discFactor_mul_eq_zero q.1 (congrArg Subtype.val hq))
  obtain ⟨q, hq⟩ := LinearMap.injective_iff_surjective.1 hTinj
    ⟨f, (MvPolynomial.mem_restrictTotalDegree (Fin 2) d f).2 hf⟩
  exact ⟨q.1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) d q.1).1 q.2, congrArg Subtype.val hq⟩

/-- Every polynomial $f \in \mathbb{R}[X_0, X_1]$ is uniquely of the form
$\Delta((1 - X_0^2 - X_1^2) q)$ for a polynomial $q \in \mathbb{R}[X_0, X_1]$. -/
theorem exists_unique_discPoissonPoly (f : MvPolynomial (Fin 2) ℝ) :
    ∃! q : MvPolynomial (Fin 2) ℝ, MvPolynomial.laplacian (discFactor * q) = f := by
  obtain ⟨q, _, hq⟩ := exists_discPoissonQuotient_of_totalDegree_le f.totalDegree le_rfl
  refine ⟨q, hq, fun q' hq' ↦ sub_eq_zero.mp (eq_zero_of_laplacian_discFactor_mul_eq_zero _ ?_)⟩
  rw [mul_sub, map_sub, hq', hq, sub_self]

/-- Exact polynomial solution $u = (1 - X_0^2 - X_1^2) q$ of the Dirichlet Poisson problem
$\Delta u = f$ on the planar unit disc with $u|_{\partial\mathbb{D}} = 0$. -/
def discPoissonPoly (f : MvPolynomial (Fin 2) ℝ) : MvPolynomial (Fin 2) ℝ :=
  discFactor * (exists_unique_discPoissonPoly f).choose

theorem discPoissonPoly_def (f : MvPolynomial (Fin 2) ℝ) :
    discPoissonPoly f = discFactor * (exists_unique_discPoissonPoly f).choose := rfl

/-- The formal polynomial Laplacian of `discPoissonPoly f` equals `f`. -/
@[simp] theorem laplacian_discPoissonPoly (f : MvPolynomial (Fin 2) ℝ) :
    MvPolynomial.laplacian (discPoissonPoly f) = f :=
  (exists_unique_discPoissonPoly f).choose_spec.1

/-- Uniqueness characterization of `discPoissonPoly f` among polynomials divisible by
`discFactor`. -/
theorem eq_discPoissonPoly_of_laplacian_eq {f q : MvPolynomial (Fin 2) ℝ}
    (h : MvPolynomial.laplacian (discFactor * q) = f) :
    discFactor * q = discPoissonPoly f := by
  rw [discPoissonPoly_def, (exists_unique_discPoissonPoly f).choose_spec.2 q h]

/-- The polynomial Poisson solution for zero right-hand side is identically zero. -/
@[simp] theorem discPoissonPoly_zero : discPoissonPoly 0 = 0 := by
  symm; simpa using eq_discPoissonPoly_of_laplacian_eq (f := 0) (q := 0) (by simp)

/-- `discPoissonPoly f` vanishes identically on the unit circle `unitCircle`. -/
theorem eval_discPoissonPoly_eq_zero_of_mem_unitCircle (f : MvPolynomial (Fin 2) ℝ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ unitCircle) :
    MvPolynomial.eval z (discPoissonPoly f) = 0 := by
  rw [discPoissonPoly_def, map_mul, eval_discFactor_eq_zero_of_mem_unitCircle hz, zero_mul]

/-- Total-degree bound $\deg(\mathrm{discPoissonPoly}(f)) \le \deg(f) + 2$. -/
theorem totalDegree_discPoissonPoly_le (f : MvPolynomial (Fin 2) ℝ) :
    (discPoissonPoly f).totalDegree ≤ f.totalDegree + 2 := by
  obtain ⟨q, hqdeg, hqΔ⟩ := exists_discPoissonQuotient_of_totalDegree_le f.totalDegree le_rfl
  rw [← eq_discPoissonPoly_of_laplacian_eq hqΔ]
  exact (MvPolynomial.totalDegree_mul _ _).trans
    ((add_le_add totalDegree_discFactor_le hqdeg).trans_eq (add_comm _ _))

/-- Analytic Dirichlet uniqueness on `closedUnitDisc`: any
$C^2(\mathbb{D}) \cap C(\overline{\mathbb{D}})$ solution of $\Delta u = f$ in `unitDisc` with
$u = 0$ on `unitCircle` equals evaluation of `discPoissonPoly f` throughout `closedUnitDisc`. -/
theorem discPoissonPoly_unique_eval (f : MvPolynomial (Fin 2) ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hcd : ContDiffOn ℝ 2 u unitDisc)
    (hcont : ContinuousOn u closedUnitDisc)
    (hlap : ∀ z ∈ unitDisc, Laplacian.laplacian u z = MvPolynomial.eval z f)
    (hbdry : ∀ z ∈ unitCircle, u z = 0) :
    ∀ z ∈ closedUnitDisc, u z = MvPolynomial.eval z (discPoissonPoly f) := by
  have hv_smooth : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 2) ↦
      MvPolynomial.eval z (discPoissonPoly f)) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin 2) ℝ).toContinuousLinearMap (discPoissonPoly f)).contDiff
  have hint : interior closedUnitDisc = unitDisc := by
    rw [closedUnitDisc_def, unitDisc_def, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      one_ne_zero]
  have hfront : frontier closedUnitDisc = unitCircle := by
    rw [closedUnitDisc_def, unitCircle_def, frontier_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      one_ne_zero]
  refine TauCeti.eqOn_of_laplacian_eqOn_of_eqOn_frontier
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    hcont hv_smooth.continuous.continuousOn
    (fun z hz ↦ by rw [hint] at hz; exact hcd.contDiffAt (Metric.isOpen_ball.mem_nhds hz))
    (fun _ _ ↦ hv_smooth.contDiffAt)
    (fun z hz ↦ by rw [hint] at hz; rw [hlap z hz]; simp [MvPolynomial.laplacian_eval_euclidean])
    (fun z hz ↦ by
      rw [hfront] at hz; rw [hbdry z hz, eval_discPoissonPoly_eq_zero_of_mem_unitCircle f hz])

/-- Restriction of a bivariate polynomial $p \in \mathbb{R}[X_0, X_1]$ to the horizontal ray
$(r, 0)$ as a univariate polynomial in $\mathbb{R}[X]$. -/
def polyAtRadial (p : MvPolynomial (Fin 2) ℝ) : Polynomial ℝ :=
  MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) p

theorem polyAtRadial_def (p : MvPolynomial (Fin 2) ℝ) :
    polyAtRadial p = MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) p :=
  rfl

/-- Evaluating `polyAtRadial p` at `r` agrees with evaluating `p` at `polarPoint r 0`. -/
@[simp] theorem eval_polyAtRadial (p : MvPolynomial (Fin 2) ℝ) (r : ℝ) :
    Polynomial.eval r (polyAtRadial p) = MvPolynomial.eval (polarPoint r 0) p := by
  rw [polyAtRadial_def]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => fin_cases i <;> simp [hp, polarPoint_def]

/-- The univariate degree of `polyAtRadial p` is bounded by `p.totalDegree`. -/
theorem natDegree_polyAtRadial_le (p : MvPolynomial (Fin 2) ℝ) :
    (polyAtRadial p).natDegree ≤ p.totalDegree := by
  have hp := (MvPolynomial.mem_restrictTotalDegree (Fin 2) p.totalDegree p).2 le_rfl
  rw [MvPolynomial.restrictTotalDegree_eq_span] at hp; rw [polyAtRadial_def]
  refine Submodule.span_induction (p := fun q _ ↦
      (MvPolynomial.aeval (fun i : Fin 2 ↦ if i = 0 then Polynomial.X else 0) q).natDegree ≤
        p.totalDegree) ?_ (by simp) (fun a b _ _ ha hb ↦ by
      rw [map_add]; exact (Polynomial.natDegree_add_le _ _).trans (max_le ha hb))
    (fun c a _ ha ↦ by rw [map_smul]; exact (Polynomial.natDegree_smul_le c _).trans ha) hp
  rintro _ ⟨s, hs, rfl⟩
  rw [MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]
  refine (Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ ?_).trans hs)
  exact Polynomial.natDegree_pow_le.trans (by split_ifs <;> simp)

/-- Analytic coordinate partial derivative `partialZ i` of polynomial evaluation agrees with
evaluating the formal partial derivative `MvPolynomial.pderiv i p`. -/
@[simp] theorem eval_pderiv_eq_partialZ (p : MvPolynomial (Fin 2) ℝ) (i : Fin 2)
    (z : EuclideanSpace ℝ (Fin 2)) :
    partialZ i (fun x ↦ MvPolynomial.eval x p) z =
      MvPolynomial.eval z (MvPolynomial.pderiv i p) := by
  rw [partialZ_def, MvPolynomial.fderiv_eval_euclidean_single]

end Papers.arxiv_2311_03279
