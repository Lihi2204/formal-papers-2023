module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin,
Shing-Tung Yau, "A Robust Hessian-based Trust Region Algorithm for Spherical Conformal
Parameterizations", arXiv:2311.18474 (v1), https://arxiv.org/abs/2311.18474. Original paper
copyright (c) 2023 Zhong-Heng Tan, Tiexiang Li, Wen-Wei Lin, Shing-Tung Yau, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2311_18474.CotangentLaplacian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Coordinates, Coordinate Jacobians, and Conformal Energy Hessian Carriers

This module defines the spherical coordinate representation of unit-sphere vertex maps, its tangent
frames and coordinate Jacobians, the Fréchet derivative of edge cotangent weights, and the
Cartesian and spherical gradient/Hessian matrices of the discrete conformal energy under standard
Lean axioms.

## Main declarations

* `sphCoordPoint`, `sphTangentThetaPoint`, `sphTangentPhiPoint`, `rotZSO3`, `sphCoordMap`, `sphX`,
  `sphY`, `sphZ`, `sphU`, `sphV`, `sphW`: spherical coordinate map onto $\mathbb{S}^2 \subset
  \mathbb{R}^3$, surjectivity from $[0, 2\pi] \times [0, \pi]$, $2\pi$-periodicity, $z$-axis
  rotation equivariance, and tangent partial-derivative vectors.
* `hasDerivAt_sphCoordPoint_theta`, `hasDerivAt_sphCoordPoint_phi`, `sphericalJacobian`,
  `gradSphX`, `gradSphY`, `gradSphZ`, `gradSphU`, `gradSphV`, `gradSphW`: coordinate derivatives
  and stacked $3|V| \times 2|V|$ Jacobian matrix
  $[\nabla \mathbf{x}^\top, \nabla \mathbf{y}^\top, \nabla \mathbf{z}^\top]^\top$.
* `triCotOppVertexGrad`, `cotWeightGrad`, `hasFDerivAt_cotWeight`, `cartesianL2Block`,
  `cartesianHessianL1`, `cartesianHessianL2`, `cartesianHessian`: edge cotangent weight Fréchet
  derivatives and the $3|V| \times 3|V|$ Cartesian Hessian matrices $L_1$, $L_2$, and $L_1 - L_2$.
* `sphP`, `sphQ`, `sphR`, `sphericalConformalEnergy`, `sphericalGradTheta`, `sphericalGradPhi`,
  `sphericalGrad`, `sphericalHessianH1`, `sphericalHessianH2`, `sphericalHessianK`,
  `sphericalHessian`, `hessianBlockTT`, `hessianBlockTP`, `hessianBlockPT`, `hessianBlockPP`:
  spherical conformal energy, gradient vector $\mathbf{g}$, and $2|V| \times 2|V|$ spherical
  Hessian matrix $H = H_1 - H_2 - K$ with its four $|V| \times |V|$ coordinate blocks.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 3 (`\label{sec:Hessian}`, lines 242–391):
* `\label{eq:xyz}`, `\label{eq:uvw}`, `\label{eq:nablaxyzuvw}`: `sphCoordPoint`, `sphCoordMap`,
  `sphX`, `sphY`, `sphZ`, `sphU`, `sphV`, `sphW`, `gradSphX`, `gradSphY`, `gradSphZ`, `gradSphU`,
  `gradSphV`, `gradSphW`, `hasDerivAt_sphCoordPoint_theta`, `hasDerivAt_sphCoordPoint_phi`,
  `sphericalJacobian`.
* `\label{eq:pqr}`, `\label{eq:gradientE}`: `sphP`, `sphQ`, `sphR`, `sphericalConformalEnergy`,
  `sphericalGradTheta`, `sphericalGradPhi`, `sphericalGrad`.
* `\label{eq:HessianE0}`, `\label{eq:chain}`, `\label{eq:HessianE}`, `\label{eq:HessianE=2}`,
  `\label{eq:L1L2}`: `cotWeightGrad`, `cartesianL2Block`, `cartesianHessianL1`,
  `cartesianHessianL2`, `cartesianHessian`, `sphericalHessianH1`, `sphericalHessianH2`,
  `sphericalHessianK`, `sphericalHessian`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2311_18474

open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Pointwise Spherical Coordinates and Tangent Frame -/

section PointwiseSpherical

/-- Spherical coordinate parameterization $(\theta, \phi) \mapsto (\cos\theta\sin\phi,
\sin\theta\sin\phi, \cos\phi) \in \mathbb{R}^3$ with azimuth $\theta$ and polar/colatitude angle
$\phi$. -/
noncomputable def sphCoordPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.sin φ, Real.sin θ * Real.sin φ, Real.cos φ]

lemma sphCoordPoint_def (θ φ : ℝ) :
    sphCoordPoint θ φ =
      WithLp.toLp 2 ![Real.cos θ * Real.sin φ, Real.sin θ * Real.sin φ, Real.cos φ] := rfl

@[simp, grind =]
lemma sphCoordPoint_zero (θ φ : ℝ) : sphCoordPoint θ φ 0 = Real.cos θ * Real.sin φ := rfl

@[simp, grind =]
lemma sphCoordPoint_one (θ φ : ℝ) : sphCoordPoint θ φ 1 = Real.sin θ * Real.sin φ := rfl

@[simp, grind =]
lemma sphCoordPoint_two (θ φ : ℝ) : sphCoordPoint θ φ 2 = Real.cos φ := rfl

/-- Azimuthal partial-derivative vector $\partial_\theta \mathbf{f}(\theta, \phi) =
(-\sin\theta\sin\phi, \cos\theta\sin\phi, 0)$. -/
noncomputable def sphTangentThetaPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-(Real.sin θ * Real.sin φ), Real.cos θ * Real.sin φ, 0]

lemma sphTangentThetaPoint_def (θ φ : ℝ) :
    sphTangentThetaPoint θ φ =
      WithLp.toLp 2 ![-(Real.sin θ * Real.sin φ), Real.cos θ * Real.sin φ, 0] := rfl

@[simp, grind =]
lemma sphTangentThetaPoint_zero (θ φ : ℝ) :
    sphTangentThetaPoint θ φ 0 = -(Real.sin θ * Real.sin φ) := rfl

@[simp, grind =]
lemma sphTangentThetaPoint_one (θ φ : ℝ) :
    sphTangentThetaPoint θ φ 1 = Real.cos θ * Real.sin φ := rfl

@[simp, grind =]
lemma sphTangentThetaPoint_two (θ φ : ℝ) : sphTangentThetaPoint θ φ 2 = 0 := rfl

/-- Elevation/polar partial-derivative vector $\partial_\phi \mathbf{f}(\theta, \phi) =
(\cos\theta\cos\phi, \sin\theta\cos\phi, -\sin\phi)$. -/
noncomputable def sphTangentPhiPoint (θ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, -Real.sin φ]

lemma sphTangentPhiPoint_def (θ φ : ℝ) :
    sphTangentPhiPoint θ φ =
      WithLp.toLp 2 ![Real.cos θ * Real.cos φ, Real.sin θ * Real.cos φ, -Real.sin φ] := rfl

@[simp, grind =]
lemma sphTangentPhiPoint_zero (θ φ : ℝ) :
    sphTangentPhiPoint θ φ 0 = Real.cos θ * Real.cos φ := rfl

@[simp, grind =]
lemma sphTangentPhiPoint_one (θ φ : ℝ) :
    sphTangentPhiPoint θ φ 1 = Real.sin θ * Real.cos φ := rfl

@[simp, grind =]
lemma sphTangentPhiPoint_two (θ φ : ℝ) : sphTangentPhiPoint θ φ 2 = -Real.sin φ := rfl

/-- Every `sphCoordPoint θ φ` has unit Euclidean norm. -/
@[simp]
theorem norm_sphCoordPoint (θ φ : ℝ) : ‖sphCoordPoint θ φ‖ = 1 := by
  have hsq : ‖sphCoordPoint θ φ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two]
    calc (Real.cos θ * Real.sin φ) ^ 2 + (Real.sin θ * Real.sin φ) ^ 2 + Real.cos φ ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = 1 * Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [Real.sin_sq_add_cos_sq]
      _ = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by ring
      _ = 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Squared norm of `sphTangentThetaPoint θ φ` equals $\sin^2\phi$. -/
theorem norm_sq_sphTangentThetaPoint (θ φ : ℝ) :
    ‖sphTangentThetaPoint θ φ‖ ^ 2 = Real.sin φ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two]
  calc (-(Real.sin θ * Real.sin φ)) ^ 2 + (Real.cos θ * Real.sin φ) ^ 2 + 0 ^ 2
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.sin φ ^ 2 := by ring
    _ = Real.sin φ ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_mul]

/-- Every `sphTangentPhiPoint θ φ` has unit Euclidean norm. -/
@[simp]
theorem norm_sphTangentPhiPoint (θ φ : ℝ) : ‖sphTangentPhiPoint θ φ‖ = 1 := by
  have hsq : ‖sphTangentPhiPoint θ φ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two]
    calc (Real.cos θ * Real.cos φ) ^ 2 + (Real.sin θ * Real.cos φ) ^ 2 + (-Real.sin φ) ^ 2
        = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * Real.cos φ ^ 2 + Real.sin φ ^ 2 := by ring
      _ = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

@[simp]
lemma inner_sphCoordPoint_sphTangentThetaPoint (θ φ : ℝ) :
    ⟪sphCoordPoint θ φ, sphTangentThetaPoint θ φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two,
    sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two,
    RCLike.inner_apply, conj_trivial]
  ring

@[simp]
lemma inner_sphCoordPoint_sphTangentPhiPoint (θ φ : ℝ) :
    ⟪sphCoordPoint θ φ, sphTangentPhiPoint θ φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphCoordPoint_zero, sphCoordPoint_one, sphCoordPoint_two,
    sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
    RCLike.inner_apply, conj_trivial]
  calc Real.cos θ * Real.cos φ * (Real.cos θ * Real.sin φ) +
        Real.sin θ * Real.cos φ * (Real.sin θ * Real.sin φ) + -Real.sin φ * Real.cos φ
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (Real.cos φ * Real.sin φ) -
          Real.sin φ * Real.cos φ := by ring
    _ = 1 * (Real.cos φ * Real.sin φ) - Real.sin φ * Real.cos φ := by rw [Real.sin_sq_add_cos_sq]
    _ = 0 := by ring

@[simp]
lemma inner_sphTangentThetaPoint_sphTangentPhiPoint (θ φ : ℝ) :
    ⟪sphTangentThetaPoint θ φ, sphTangentPhiPoint θ φ⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [sphTangentThetaPoint_zero, sphTangentThetaPoint_one, sphTangentThetaPoint_two,
    sphTangentPhiPoint_zero, sphTangentPhiPoint_one, sphTangentPhiPoint_two,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Azimuthal $2\pi$-periodicity of `sphCoordPoint`. -/
@[simp]
theorem sphCoordPoint_add_two_pi_left (θ φ : ℝ) :
    sphCoordPoint (θ + 2 * Real.pi) φ = sphCoordPoint θ φ := by
  ext c; fin_cases c <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Polar $2\pi$-periodicity of `sphCoordPoint`. -/
@[simp]
theorem sphCoordPoint_add_two_pi_right (θ φ : ℝ) :
    sphCoordPoint θ (φ + 2 * Real.pi) = sphCoordPoint θ φ := by
  ext c; fin_cases c <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Surjectivity of `sphCoordPoint` from $[0, 2\pi] \times [0, \pi]$ onto the unit sphere
$\mathbb{S}^2 \subset \mathbb{R}^3$. -/
theorem exists_sphCoordPoint_of_norm_eq_one {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), ∃ φ ∈ Set.Icc 0 Real.pi, sphCoordPoint θ φ = p := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    have h1 : ‖p‖ ^ 2 = 1 := by rw [hp, one_pow]
    rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] at h1
  have hp2_le : p 2 ≤ 1 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  have hp2_ge : -1 ≤ p 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  set φ := Real.arccos (p 2)
  have hφ_mem : φ ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg (p 2), Real.arccos_le_pi (p 2)⟩
  have hcosφ : Real.cos φ = p 2 := Real.cos_arccos hp2_ge hp2_le
  have hsinφ_nonneg : 0 ≤ Real.sin φ := Real.sin_arccos (p 2) ▸ Real.sqrt_nonneg _
  have hsinφ_sq : Real.sin φ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    have := Real.sin_sq_add_cos_sq φ
    rw [hcosφ] at this; linarith
  by_cases hr : Real.sin φ = 0
  · have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), hr]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), hr]
    refine ⟨0, ⟨le_rfl, by positivity⟩, φ, hφ_mem, ?_⟩
    ext c; fin_cases c <;> simp [hr, hp0, hp1, hcosφ]
  · have hr_pos : 0 < Real.sin φ := lt_of_le_of_ne hsinφ_nonneg (Ne.symm hr)
    let z : ℂ := ⟨p 0 / Real.sin φ, p 1 / Real.sin φ⟩
    have hz_norm : ‖z‖ = 1 := by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have hdiv : (p 0 / Real.sin φ) ^ 2 + (p 1 / Real.sin φ) ^ 2 = 1 := by
        field_simp [hr]; linarith [hsinφ_sq]
      rw [hdiv, Real.sqrt_one]
    let α := Complex.arg z
    let θ := if 0 ≤ α then α else α + 2 * Real.pi
    have hθ_mem : θ ∈ Set.Icc 0 (2 * Real.pi) := by
      dsimp [θ]; split_ifs with hα
      · exact ⟨hα, le_trans (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
      · push Not at hα
        exact ⟨by linarith [Complex.neg_pi_lt_arg z], by linarith⟩
    have hcosθ : Real.cos θ = p 0 / Real.sin φ := by
      have hc : Real.cos α = p 0 / Real.sin φ := by
        have hz_ne : z ≠ 0 := by
          intro hz0; rw [hz0, norm_zero] at hz_norm; norm_num at hz_norm
        have := Complex.cos_arg hz_ne
        rwa [hz_norm, div_one] at this
      dsimp [θ]; split_ifs <;> simp [hc, Real.cos_add_two_pi]
    have hsinθ : Real.sin θ = p 1 / Real.sin φ := by
      have hs : Real.sin α = p 1 / Real.sin φ := by
        have := Complex.sin_arg z
        rwa [hz_norm, div_one] at this
      dsimp [θ]; split_ifs <;> simp [hs, Real.sin_add_two_pi]
    refine ⟨θ, hθ_mem, φ, hφ_mem, ?_⟩
    ext c; fin_cases c
    · simp [hcosθ]; field_simp [hr]
    · simp [hsinθ]; field_simp [hr]
    · simp [hcosφ]

/-- Rotation matrix in $\mathrm{SO}(3)$ around the $z$-axis by angle $c \in \mathbb{R}$. -/
noncomputable def rotZSO3 (c : ℝ) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨Matrix.of ![![Real.cos c, -Real.sin c, 0], ![Real.sin c, Real.cos c, 0], ![0, 0, 1]], by
    refine ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three]
      · nlinarith [Real.cos_sq_add_sin_sq c]
      · ring
      · ring
      · nlinarith [Real.cos_sq_add_sin_sq c]
    · simp [Matrix.det_fin_three]
      nlinarith [Real.cos_sq_add_sin_sq c]⟩

@[simp]
lemma rotZSO3_apply_sphCoordPoint (c θ φ : ℝ) :
    Matrix.toEuclideanLin (rotZSO3 c).1 (sphCoordPoint θ φ) = sphCoordPoint (θ + c) φ := by
  ext k
  fin_cases k
  · simp [rotZSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Real.cos_add]; ring
  · simp [rotZSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three, Real.sin_add]; ring
  · simp [rotZSO3, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_three]

private lemma euclidean3_eq_sum (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ c : Fin 3, v c • EuclideanSpace.single c (1 : ℝ) := by
  ext k
  fin_cases k <;> simp [Fin.sum_univ_three]

private lemma hasDerivAt_euclidean3 {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t₀ : ℝ}
    (h : ∀ c : Fin 3, HasDerivAt (fun t ↦ f t c) (f' c) t₀) :
    HasDerivAt f f' t₀ := by
  have hsum : HasDerivAt (fun t ↦ ∑ c : Fin 3, f t c • EuclideanSpace.single c (1 : ℝ))
      (∑ c : Fin 3, f' c • EuclideanSpace.single c (1 : ℝ)) t₀ :=
    HasDerivAt.fun_sum fun c _ ↦ (h c).smul_const (EuclideanSpace.single c (1 : ℝ))
  rw [← euclidean3_eq_sum f'] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ euclidean3_eq_sum (f t))

private lemma hasFDerivAt_euclidean3 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G → EuclideanSpace ℝ (Fin 3)} {f' : G →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : G}
    (h : ∀ c : Fin 3, HasFDerivAt (fun y ↦ f y c) ((EuclideanSpace.proj c).comp f') x) :
    HasFDerivAt f f' x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ c : Fin 3, f y c • EuclideanSpace.single c (1 : ℝ))
      (∑ c : Fin 3,
        ((EuclideanSpace.proj c).comp f').smulRight (EuclideanSpace.single c (1 : ℝ))) x :=
    HasFDerivAt.fun_sum fun c _ ↦ (h c).smul_const (EuclideanSpace.single c (1 : ℝ))
  have hf' : (∑ c : Fin 3,
      ((EuclideanSpace.proj c).comp f').smulRight (EuclideanSpace.single c (1 : ℝ))) = f' := by
    ext v k
    fin_cases k <;> simp [Fin.sum_univ_three]
  rw [hf'] at hsum
  exact hsum.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ euclidean3_eq_sum (f y))

/-- Partial derivative of `sphCoordPoint` with respect to $\theta$. -/
theorem hasDerivAt_sphCoordPoint_theta (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphCoordPoint t φ) (sphTangentThetaPoint θ φ) θ := by
  refine hasDerivAt_euclidean3 fun c ↦ ?_
  fin_cases c
  · simpa [sphCoordPoint_zero, sphTangentThetaPoint_zero, neg_mul] using
      (Real.hasDerivAt_cos θ).mul_const (Real.sin φ)
  · simpa [sphCoordPoint_one, sphTangentThetaPoint_one] using
      (Real.hasDerivAt_sin θ).mul_const (Real.sin φ)
  · simpa [sphCoordPoint_two, sphTangentThetaPoint_two] using hasDerivAt_const θ (Real.cos φ)

/-- Partial derivative of `sphCoordPoint` with respect to $\phi$. -/
theorem hasDerivAt_sphCoordPoint_phi (θ φ : ℝ) :
    HasDerivAt (fun t ↦ sphCoordPoint θ t) (sphTangentPhiPoint θ φ) φ := by
  refine hasDerivAt_euclidean3 fun c ↦ ?_
  fin_cases c
  · simpa [sphCoordPoint_zero, sphTangentPhiPoint_zero] using
      (Real.hasDerivAt_sin φ).const_mul (Real.cos θ)
  · simpa [sphCoordPoint_one, sphTangentPhiPoint_one] using
      (Real.hasDerivAt_sin φ).const_mul (Real.sin θ)
  · simpa [sphCoordPoint_two, sphTangentPhiPoint_two] using Real.hasDerivAt_cos φ

/-- Joint Fréchet derivative of `sphCoordPoint` along differentiable curves $(\theta(t), \phi(t))$.
-/
theorem hasFDerivAt_sphCoordPoint_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {θ φ : G → ℝ} {θ' φ' : G →L[ℝ] ℝ} {x : G}
    (hθ : HasFDerivAt θ θ' x) (hφ : HasFDerivAt φ φ' x) :
    HasFDerivAt (fun y ↦ sphCoordPoint (θ y) (φ y))
      (θ'.smulRight (sphTangentThetaPoint (θ x) (φ x)) +
        φ'.smulRight (sphTangentPhiPoint (θ x) (φ x))) x := by
  refine hasFDerivAt_euclidean3 fun c ↦ ?_
  have hcθ := ((Real.hasDerivAt_cos (θ x)).comp_hasFDerivAt x hθ)
  have hsθ := ((Real.hasDerivAt_sin (θ x)).comp_hasFDerivAt x hθ)
  have hcφ := ((Real.hasDerivAt_cos (φ x)).comp_hasFDerivAt x hφ)
  have hsφ := ((Real.hasDerivAt_sin (φ x)).comp_hasFDerivAt x hφ)
  fin_cases c
  · refine (hcθ.mul hsφ).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  · refine (hsθ.mul hsφ).congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  · refine hcφ.congr_fderiv ?_
    ext v; simp [ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring

end PointwiseSpherical

/-! ### Vertex-Wise Spherical Coordinates and Coordinate Jacobians -/

section VertexSpherical

variable {V : Type*}

/-- Vertex-wise spherical coordinate map $\mathbf{f}(\boldsymbol{\theta}, \boldsymbol{\phi})_i =
\mathrm{sphCoordPoint}(\theta_i, \phi_i)$. -/
noncomputable def sphCoordMap (θ φ : V → ℝ) (i : V) : EuclideanSpace ℝ (Fin 3) :=
  sphCoordPoint (θ i) (φ i)

lemma sphCoordMap_def (θ φ : V → ℝ) :
    sphCoordMap θ φ = fun i ↦ sphCoordPoint (θ i) (φ i) := rfl

@[simp, grind =]
lemma sphCoordMap_apply (θ φ : V → ℝ) (i : V) :
    sphCoordMap θ φ i = sphCoordPoint (θ i) (φ i) := rfl

/-- Every spherical coordinate map satisfies the unit-sphere vertex constraint
$\|\mathbf{f}_i\| = 1$. -/
theorem isUnitSphereMap_sphCoordMap (θ φ : V → ℝ) : IsUnitSphereMap (sphCoordMap θ φ) :=
  fun i ↦ norm_sphCoordPoint (θ i) (φ i)

/-- Uniform azimuthal shift $\boldsymbol{\theta} + c\mathbf{1}$ acts on `sphCoordMap` as the global
$z$-axis rotation `rotZSO3 c`. -/
theorem sphCoordMap_add_const_theta (θ φ : V → ℝ) (c : ℝ) :
    sphCoordMap (fun i ↦ θ i + c) φ = rotateMap (rotZSO3 c).1 (sphCoordMap θ φ) := by
  ext i k; simp [ ← rotZSO3_apply_sphCoordPoint]

/-- Cartesian coordinate vector $\mathbf{x} = \cos\boldsymbol{\theta} \odot \sin\boldsymbol{\phi}$.
-/
noncomputable def sphX (θ φ : V → ℝ) (i : V) : ℝ := Real.cos (θ i) * Real.sin (φ i)

/-- Cartesian coordinate vector $\mathbf{y} = \sin\boldsymbol{\theta} \odot \sin\boldsymbol{\phi}$.
-/
noncomputable def sphY (θ φ : V → ℝ) (i : V) : ℝ := Real.sin (θ i) * Real.sin (φ i)

/-- Cartesian coordinate vector $\mathbf{z} = \cos\boldsymbol{\phi}$. -/
noncomputable def sphZ (φ : V → ℝ) (i : V) : ℝ := Real.cos (φ i)

/-- Auxiliary spherical vector $\mathbf{u} = \cos\boldsymbol{\theta} \odot \cos\boldsymbol{\phi}$.
-/
noncomputable def sphU (θ φ : V → ℝ) (i : V) : ℝ := Real.cos (θ i) * Real.cos (φ i)

/-- Auxiliary spherical vector $\mathbf{v} = \sin\boldsymbol{\theta} \odot \cos\boldsymbol{\phi}$.
-/
noncomputable def sphV (θ φ : V → ℝ) (i : V) : ℝ := Real.sin (θ i) * Real.cos (φ i)

/-- Auxiliary spherical vector $\mathbf{w} = \sin\boldsymbol{\phi}$. -/
noncomputable def sphW (φ : V → ℝ) (i : V) : ℝ := Real.sin (φ i)

@[simp, grind =] lemma sphX_apply (θ φ : V → ℝ) (i : V) :
    sphX θ φ i = Real.cos (θ i) * Real.sin (φ i) := rfl
@[simp, grind =] lemma sphY_apply (θ φ : V → ℝ) (i : V) :
    sphY θ φ i = Real.sin (θ i) * Real.sin (φ i) := rfl
@[simp, grind =] lemma sphZ_apply (φ : V → ℝ) (i : V) : sphZ φ i = Real.cos (φ i) := rfl
@[simp, grind =] lemma sphU_apply (θ φ : V → ℝ) (i : V) :
    sphU θ φ i = Real.cos (θ i) * Real.cos (φ i) := rfl
@[simp, grind =] lemma sphV_apply (θ φ : V → ℝ) (i : V) :
    sphV θ φ i = Real.sin (θ i) * Real.cos (φ i) := rfl
@[simp, grind =] lemma sphW_apply (φ : V → ℝ) (i : V) : sphW φ i = Real.sin (φ i) := rfl

lemma sphCoordMap_coord_zero (θ φ : V → ℝ) (i : V) : sphCoordMap θ φ i 0 = sphX θ φ i := rfl
lemma sphCoordMap_coord_one (θ φ : V → ℝ) (i : V) : sphCoordMap θ φ i 1 = sphY θ φ i := rfl
lemma sphCoordMap_coord_two (θ φ : V → ℝ) (i : V) : sphCoordMap θ φ i 2 = sphZ φ i := rfl

/-- Coordinate Jacobian $\nabla \mathbf{x} =
[-\mathrm{diag}(\mathbf{y}), \mathrm{diag}(\mathbf{u})]$ indexed by `V` and `Fin 2 × V`. -/
noncomputable def gradSphX [DecidableEq V] (θ φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then -sphY θ φ i else sphU θ φ i) else 0

/-- Coordinate Jacobian $\nabla \mathbf{y} =
[\mathrm{diag}(\mathbf{x}), \mathrm{diag}(\mathbf{v})]$. -/
noncomputable def gradSphY [DecidableEq V] (θ φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then sphX θ φ i else sphV θ φ i) else 0

/-- Coordinate Jacobian $\nabla \mathbf{z} = [\mathbf{0}, -\mathrm{diag}(\mathbf{w})]$. -/
noncomputable def gradSphZ [DecidableEq V] (φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then 0 else -sphW φ i) else 0

/-- Coordinate Jacobian $\nabla \mathbf{u} =
[-\mathrm{diag}(\mathbf{v}), -\mathrm{diag}(\mathbf{x})]$. -/
noncomputable def gradSphU [DecidableEq V] (θ φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then -sphV θ φ i else -sphX θ φ i) else 0

/-- Coordinate Jacobian $\nabla \mathbf{v} =
[\mathrm{diag}(\mathbf{u}), -\mathrm{diag}(\mathbf{y})]$. -/
noncomputable def gradSphV [DecidableEq V] (θ φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then sphU θ φ i else -sphY θ φ i) else 0

/-- Coordinate Jacobian $\nabla \mathbf{w} = [\mathbf{0}, \mathrm{diag}(\mathbf{z})]$. -/
noncomputable def gradSphW [DecidableEq V] (φ : V → ℝ) : Matrix V (Fin 2 × V) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then (if p.1 = 0 then 0 else sphZ φ i) else 0

@[simp] lemma gradSphX_apply [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphX θ φ i p = if i = p.2 then (if p.1 = 0 then -sphY θ φ i else sphU θ φ i) else 0 := rfl
@[simp] lemma gradSphY_apply [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphY θ φ i p = if i = p.2 then (if p.1 = 0 then sphX θ φ i else sphV θ φ i) else 0 := rfl
@[simp] lemma gradSphZ_apply [DecidableEq V] (φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphZ φ i p = if i = p.2 then (if p.1 = 0 then 0 else -sphW φ i) else 0 := rfl
@[simp] lemma gradSphU_apply [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphU θ φ i p = if i = p.2 then (if p.1 = 0 then -sphV θ φ i else -sphX θ φ i) else 0 := rfl
@[simp] lemma gradSphV_apply [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphV θ φ i p = if i = p.2 then (if p.1 = 0 then sphU θ φ i else -sphY θ φ i) else 0 := rfl
@[simp] lemma gradSphW_apply [DecidableEq V] (φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    gradSphW φ i p = if i = p.2 then (if p.1 = 0 then 0 else sphZ φ i) else 0 := rfl

/-- Stacked $3|V| \times 2|V|$ spherical Jacobian matrix
$J(\boldsymbol{\theta}, \boldsymbol{\phi}) = [\nabla\mathbf{x}^\top, \nabla\mathbf{y}^\top,
\nabla\mathbf{z}^\top]^\top$. -/
noncomputable def sphericalJacobian [DecidableEq V] (θ φ : V → ℝ) :
    Matrix (Fin 3 × V) (Fin 2 × V) ℝ :=
  Matrix.of fun q p ↦
    if q.2 = p.2 then
      if p.1 = 0 then sphTangentThetaPoint (θ q.2) (φ q.2) q.1
      else sphTangentPhiPoint (θ q.2) (φ q.2) q.1
    else 0

lemma sphericalJacobian_def [DecidableEq V] (θ φ : V → ℝ) :
    sphericalJacobian θ φ = Matrix.of fun q p ↦
      if q.2 = p.2 then
        if p.1 = 0 then sphTangentThetaPoint (θ q.2) (φ q.2) q.1
        else sphTangentPhiPoint (θ q.2) (φ q.2) q.1
      else 0 := rfl

@[simp, grind =]
lemma sphericalJacobian_apply [DecidableEq V] (θ φ : V → ℝ) (q : Fin 3 × V) (p : Fin 2 × V) :
    sphericalJacobian θ φ q p =
      if q.2 = p.2 then
        if p.1 = 0 then sphTangentThetaPoint (θ q.2) (φ q.2) q.1
        else sphTangentPhiPoint (θ q.2) (φ q.2) q.1
      else 0 := rfl

lemma sphericalJacobian_zero_row [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    sphericalJacobian θ φ (0, i) p = gradSphX θ φ i p := by
  simp [sphericalJacobian_apply, gradSphX_apply]

lemma sphericalJacobian_one_row [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    sphericalJacobian θ φ (1, i) p = gradSphY θ φ i p := by
  simp [sphericalJacobian_apply, gradSphY_apply]

lemma sphericalJacobian_two_row [DecidableEq V] (θ φ : V → ℝ) (i : V) (p : Fin 2 × V) :
    sphericalJacobian θ φ (2, i) p = gradSphZ φ i p := by
  simp [sphericalJacobian_apply, gradSphZ_apply]

end VertexSpherical

/-! ### Cotangent Weight Gradient, Cartesian Hessian, and Spherical Hessian -/

section HessianCarriers

variable {V : Type*} [DecidableEq V]

/-- Vertex-wise gradient of a single opposite-edge cotangent `triCotOpp (f i) (f ℓ) (f k)` with
respect to `f : V → EuclideanSpace ℝ (Fin 3)` evaluated at vertex `j`. -/
noncomputable def triCotOppVertexGrad (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ k j : V) :
    EuclideanSpace ℝ (Fin 3) :=
  (if j = i then triCotOppGradI (f i) (f ℓ) (f k) else 0) +
    (if j = ℓ then triCotOppGradJ (f i) (f ℓ) (f k) else 0) +
    (if j = k then triCotOppGradK (f i) (f ℓ) (f k) else 0)

lemma triCotOppVertexGrad_def (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ k j : V) :
    triCotOppVertexGrad f i ℓ k j =
      (if j = i then triCotOppGradI (f i) (f ℓ) (f k) else 0) +
        (if j = ℓ then triCotOppGradJ (f i) (f ℓ) (f k) else 0) +
        (if j = k then triCotOppGradK (f i) (f ℓ) (f k) else 0) := rfl

@[simp]
lemma triCotOppVertexGrad_apply (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ k j : V) :
    triCotOppVertexGrad f i ℓ k j =
      (if j = i then triCotOppGradI (f i) (f ℓ) (f k) else 0) +
        (if j = ℓ then triCotOppGradJ (f i) (f ℓ) (f k) else 0) +
        (if j = k then triCotOppGradK (f i) (f ℓ) (f k) else 0) := rfl

private lemma face_eq_triple_of_card3 {F : Finset V} (hcard : F.card = 3)
    {a b c : V} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) : F = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_).symm
  · rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hb
      · exact Finset.mem_singleton.mp hx ▸ hc
  · rw [hcard, Finset.card_insert_of_notMem (by simp [hab, hca.symm]),
      Finset.card_pair hcb.symm]

variable [Fintype V]

/-- Fréchet derivative of `g ↦ triCotOpp (g i) (g ℓ) (g k)` on `V → EuclideanSpace ℝ (Fin 3)`. -/
theorem hasFDerivAt_triCotOpp_vertex {f : V → EuclideanSpace ℝ (Fin 3)} {i ℓ k : V}
    (hnd : IsNonDegenerateTri (f i) (f ℓ) (f k)) :
    HasFDerivAt (fun g : V → EuclideanSpace ℝ (Fin 3) ↦ triCotOpp (g i) (g ℓ) (g k))
      (vertexGradCLM (triCotOppVertexGrad f i ℓ k)) f := by
  have h := hasFDerivAt_triCotOpp_cross
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) i).hasFDerivAt)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) ℓ).hasFDerivAt)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ EuclideanSpace ℝ (Fin 3)) k).hasFDerivAt)
    hnd
  refine h.congr_fderiv ?_
  ext df
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.proj_apply, vertexGradCLM_apply, triCotOppVertexGrad_apply,
    inner_add_left]
  simp only [Finset.sum_add_distrib]
  have h1 : (∑ j : V, ⟪if j = i then triCotOppGradI (f i) (f ℓ) (f k) else 0, df j⟫_ℝ) =
      ⟪triCotOppGradI (f i) (f ℓ) (f k), df i⟫_ℝ := by
    have : ∀ j : V, ⟪if j = i then triCotOppGradI (f i) (f ℓ) (f k) else 0, df j⟫_ℝ =
        if j = i then ⟪triCotOppGradI (f i) (f ℓ) (f k), df j⟫_ℝ else 0 :=
      fun j ↦ by split_ifs <;> simp
    simp_rw [this]
    simp
  have h2 : (∑ j : V, ⟪if j = ℓ then triCotOppGradJ (f i) (f ℓ) (f k) else 0, df j⟫_ℝ) =
      ⟪triCotOppGradJ (f i) (f ℓ) (f k), df ℓ⟫_ℝ := by
    have : ∀ j : V, ⟪if j = ℓ then triCotOppGradJ (f i) (f ℓ) (f k) else 0, df j⟫_ℝ =
        if j = ℓ then ⟪triCotOppGradJ (f i) (f ℓ) (f k), df j⟫_ℝ else 0 :=
      fun j ↦ by split_ifs <;> simp
    simp_rw [this]
    simp
  have h3 : (∑ j : V, ⟪if j = k then triCotOppGradK (f i) (f ℓ) (f k) else 0, df j⟫_ℝ) =
      ⟪triCotOppGradK (f i) (f ℓ) (f k), df k⟫_ℝ := by
    have : ∀ j : V, ⟪if j = k then triCotOppGradK (f i) (f ℓ) (f k) else 0, df j⟫_ℝ =
        if j = k then ⟪triCotOppGradK (f i) (f ℓ) (f k), df j⟫_ℝ else 0 :=
      fun j ↦ by split_ifs <;> simp
    simp_rw [this]
    simp
  rw [h1, h2, h3]

/-- Vertex-wise gradient $\nabla_{\mathbf{f}_j} w_{i\ell}(f)$ of the edge cotangent weight
`cotWeight T f i ℓ`. -/
noncomputable def cotWeightGrad (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ j : V) : EuclideanSpace ℝ (Fin 3) :=
  if s(i, ℓ) ∈ T.edges then
    ∑ k ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) • triCotOppVertexGrad f i ℓ k j
  else 0

lemma cotWeightGrad_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ j : V) :
    cotWeightGrad T f i ℓ j =
      if s(i, ℓ) ∈ T.edges then
        ∑ k ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) • triCotOppVertexGrad f i ℓ k j
      else 0 := rfl

@[simp]
lemma cotWeightGrad_apply (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (i ℓ j : V) :
    cotWeightGrad T f i ℓ j =
      if s(i, ℓ) ∈ T.edges then
        ∑ k ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) • triCotOppVertexGrad f i ℓ k j
      else 0 := rfl

lemma cotWeightGrad_of_notMem (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) {i ℓ : V} (h : s(i, ℓ) ∉ T.edges) (j : V) :
    cotWeightGrad T f i ℓ j = 0 := by simp [h]

/-- Fréchet derivative of `g ↦ cotWeight T g i ℓ` at any non-degenerate embedding `f`. -/
theorem hasFDerivAt_cotWeight (T : DiscreteConformal.TriangulatedSurface V)
    {f : V → EuclideanSpace ℝ (Fin 3)} (hf : IsNonDegenerateEmbedding T f) (i ℓ : V) :
    HasFDerivAt (fun g ↦ cotWeight T g i ℓ) (vertexGradCLM (cotWeightGrad T f i ℓ)) f := by
  by_cases he : s(i, ℓ) ∈ T.edges
  · have hfn : (fun g ↦ cotWeight T g i ℓ) =
        fun g ↦ ∑ k ∈ T.oppositeVerts i ℓ, (1 / 2 : ℝ) * triCotOpp (g i) (g ℓ) (g k) := by
      ext g; simp [cotWeight_def, he]
    rw [hfn]
    have hiℓ : i ≠ ℓ := T.ne_of_mem_edges he
    have hterm : ∀ k ∈ T.oppositeVerts i ℓ,
        HasFDerivAt (fun g : V → EuclideanSpace ℝ (Fin 3) ↦
            (1 / 2 : ℝ) * triCotOpp (g i) (g ℓ) (g k))
          ((1 / 2 : ℝ) • vertexGradCLM (triCotOppVertexGrad f i ℓ k)) f := by
      intro k hk
      rw [DiscreteConformal.TriangulatedSurface.oppositeVerts_def, Finset.mem_biUnion] at hk
      obtain ⟨F, hFinc, hkF⟩ := hk
      have hFmem := (T.mem_incidentFaces_iff s(i, ℓ) F).mp hFinc
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hkF)
      have hkℓ : k ≠ ℓ := Finset.ne_of_mem_erase hkF
      have hFeq := face_eq_triple_of_card3 (T.face_card F hFmem.1) hiℓ hki hkℓ
        (hFmem.2 i (Sym2.mem_mk_left i ℓ)) (hFmem.2 ℓ (Sym2.mem_mk_right i ℓ))
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hkF))
      exact (hasFDerivAt_triCotOpp_vertex (hf.tri hiℓ hki.symm hkℓ.symm (hFeq ▸ hFmem.1))).const_mul
        (1 / 2 : ℝ)
    refine (HasFDerivAt.fun_sum hterm).congr_fderiv ?_
    ext df
    simp only [sum_apply, smul_apply, smul_eq_mul, vertexGradCLM_apply, cotWeightGrad_apply,
      he, ↓reduceIte]
    simp_rw [Finset.mul_sum, sum_inner, inner_smul_left, RCLike.conj_to_real]
    exact Finset.sum_comm
  · have hfn : (fun g ↦ cotWeight T g i ℓ) = fun _ ↦ 0 := by ext g; simp [cotWeight_def, he]
    rw [hfn]
    refine (hasFDerivAt_const (0 : ℝ) f).congr_fderiv ?_
    ext df
    simp [vertexGradCLM_apply, he]

/-- Coordinate subblock $\sum_{\ell = 1}^n \mathbf{a}_\ell \nabla_{\mathbf{b}}(L(f)\mathbf{e}_\ell)
= \bigl(\sum_{\ell \in \mathcal{N}(i)} (f_{i,a} - f_{\ell,a}) \partial_{f_{j,b}} w_{i\ell}(f)\bigr)$
of the Cartesian Hessian matrix $L_2$. -/
noncomputable def cartesianL2Block (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ ∑ ℓ ∈ T.graph.neighborFinset i, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b

lemma cartesianL2Block_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) :
    cartesianL2Block T f a b = Matrix.of fun i j ↦
      ∑ ℓ ∈ T.graph.neighborFinset i, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b := rfl

@[simp, grind =]
lemma cartesianL2Block_apply (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (a b : Fin 3) (i j : V) :
    cartesianL2Block T f a b i j =
      ∑ ℓ ∈ T.graph.neighborFinset i, (f i a - f ℓ a) * cotWeightGrad T f i ℓ j b := rfl

/-- Block-diagonal difference Laplacian $L_1 = \mathrm{diag}(D(f), D(f), D(f))$ indexed by
`Fin 3 × V`. -/
noncomputable def cartesianHessianL1 (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3 × V) (Fin 3 × V) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then diffLaplacian T v f p.2 q.2 else 0

lemma cartesianHessianL1_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    cartesianHessianL1 T v f =
      Matrix.of fun p q ↦ if p.1 = q.1 then diffLaplacian T v f p.2 q.2 else 0 := rfl

@[simp, grind =]
lemma cartesianHessianL1_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (p q : Fin 3 × V) :
    cartesianHessianL1 T v f p q = if p.1 = q.1 then diffLaplacian T v f p.2 q.2 else 0 := rfl

/-- Second-derivative cotangent matrix $L_2 \in \mathbb{R}^{3|V| \times 3|V|}$ stacked from the nine
coordinate subblocks `cartesianL2Block T f a b`. -/
noncomputable def cartesianHessianL2 (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3 × V) (Fin 3 × V) ℝ :=
  Matrix.of fun p q ↦ cartesianL2Block T f p.1 q.1 p.2 q.2

lemma cartesianHessianL2_def (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) :
    cartesianHessianL2 T f = Matrix.of fun p q ↦ cartesianL2Block T f p.1 q.1 p.2 q.2 := rfl

@[simp, grind =]
lemma cartesianHessianL2_apply (T : DiscreteConformal.TriangulatedSurface V)
    (f : V → EuclideanSpace ℝ (Fin 3)) (p q : Fin 3 × V) :
    cartesianHessianL2 T f p q = cartesianL2Block T f p.1 q.1 p.2 q.2 := rfl

/-- Full $3|V| \times 3|V|$ Cartesian Hessian matrix $L_1 - L_2$ of the discrete conformal energy
$E_C(f)$ with respect to $[\mathbf{x}^\top, \mathbf{y}^\top, \mathbf{z}^\top]^\top$. -/
noncomputable def cartesianHessian (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3 × V) (Fin 3 × V) ℝ :=
  cartesianHessianL1 T v f - cartesianHessianL2 T f

lemma cartesianHessian_def (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) :
    cartesianHessian T v f = cartesianHessianL1 T v f - cartesianHessianL2 T f := rfl

@[simp, grind =]
lemma cartesianHessian_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v f : V → EuclideanSpace ℝ (Fin 3)) (p q : Fin 3 × V) :
    cartesianHessian T v f p q = cartesianHessianL1 T v f p q - cartesianHessianL2 T f p q := rfl

/-- Difference-Laplacian image $\mathbf{p} = D(f)\mathbf{x}$ of the first Cartesian coordinate
vector. -/
noncomputable def sphP (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : V → ℝ :=
  diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphX θ φ

/-- Difference-Laplacian image $\mathbf{q} = D(f)\mathbf{y}$ of the second Cartesian coordinate
vector. -/
noncomputable def sphQ (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : V → ℝ :=
  diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphY θ φ

/-- Difference-Laplacian image $\mathbf{r} = D(f)\mathbf{z}$ of the third Cartesian coordinate
vector. -/
noncomputable def sphR (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : V → ℝ :=
  diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphZ φ

lemma sphP_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphP T v θ φ = diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphX θ φ := rfl
lemma sphQ_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphQ T v θ φ = diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphY θ φ := rfl
lemma sphR_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphR T v θ φ = diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphZ φ := rfl

@[simp] lemma sphP_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphP T v θ φ i = (diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphX θ φ) i := rfl
@[simp] lemma sphQ_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphQ T v θ φ i = (diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphY θ φ) i := rfl
@[simp] lemma sphR_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphR T v θ φ i = (diffLaplacian T v (sphCoordMap θ φ) *ᵥ sphZ φ) i := rfl

/-- Spherical conformal energy $E_C(\boldsymbol{\theta}, \boldsymbol{\phi}) =
E_C(\mathbf{f}(\boldsymbol{\theta}, \boldsymbol{\phi}))$ in spherical coordinates. -/
noncomputable def sphericalConformalEnergy (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : ℝ :=
  discreteConformalEnergy T v (sphCoordMap θ φ)

lemma sphericalConformalEnergy_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalConformalEnergy T v θ φ = discreteConformalEnergy T v (sphCoordMap θ φ) := rfl

/-- Azimuthal gradient component $(\nabla_{\boldsymbol{\theta}} E_C)_i = -y_i p_i + x_i q_i$. -/
noncomputable def sphericalGradTheta (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) : ℝ :=
  -sphY θ φ i * sphP T v θ φ i + sphX θ φ i * sphQ T v θ φ i

/-- Polar gradient component $(\nabla_{\boldsymbol{\phi}} E_C)_i = u_i p_i + v_i q_i - w_i r_i$. -/
noncomputable def sphericalGradPhi (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) : ℝ :=
  sphU θ φ i * sphP T v θ φ i + sphV θ φ i * sphQ T v θ φ i - sphW φ i * sphR T v θ φ i

@[simp, grind =]
lemma sphericalGradTheta_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphericalGradTheta T v θ φ i =
      -sphY θ φ i * sphP T v θ φ i + sphX θ φ i * sphQ T v θ φ i := rfl

@[simp, grind =]
lemma sphericalGradPhi_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i : V) :
    sphericalGradPhi T v θ φ i =
      sphU θ φ i * sphP T v θ φ i + sphV θ φ i * sphQ T v θ φ i - sphW φ i * sphR T v θ φ i := rfl

/-- Stacked $2|V|$-dimensional spherical gradient vector $\mathbf{g} =
[\nabla_{\boldsymbol{\theta}} E_C^\top, \nabla_{\boldsymbol{\phi}} E_C^\top]^\top$ indexed by
`Fin 2 × V`. -/
noncomputable def sphericalGrad (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p : Fin 2 × V) : ℝ :=
  if p.1 = 0 then sphericalGradTheta T v θ φ p.2 else sphericalGradPhi T v θ φ p.2

lemma sphericalGrad_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalGrad T v θ φ = fun p ↦
      if p.1 = 0 then sphericalGradTheta T v θ φ p.2 else sphericalGradPhi T v θ φ p.2 := rfl

@[simp, grind =]
lemma sphericalGrad_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p : Fin 2 × V) :
    sphericalGrad T v θ φ p =
      if p.1 = 0 then sphericalGradTheta T v θ φ p.2 else sphericalGradPhi T v θ φ p.2 := rfl

/-- First quadratic term $H_1 = J^\top L_1 J$ of the spherical Hessian. -/
noncomputable def sphericalHessianH1 (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  (sphericalJacobian θ φ)ᵀ * cartesianHessianL1 T v (sphCoordMap θ φ) * sphericalJacobian θ φ

/-- Second quadratic term $H_2 = J^\top L_2 J$ of the spherical Hessian. -/
noncomputable def sphericalHessianH2 (T : DiscreteConformal.TriangulatedSurface V)
    (θ φ : V → ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  (sphericalJacobian θ φ)ᵀ * cartesianHessianL2 T (sphCoordMap θ φ) * sphericalJacobian θ φ

/-- Diagonal-block curvature correction matrix $K$ of the spherical Hessian. -/
noncomputable def sphericalHessianK (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  Matrix.of fun p q ↦
    if p.2 = q.2 then
      let i := p.2
      if p.1 = 0 then
        if q.1 = 0 then sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i
        else sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i
      else
        if q.1 = 0 then sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i
        else sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i +
          sphR T v θ φ i * sphZ φ i
    else 0

/-- Full $2|V| \times 2|V|$ spherical Hessian matrix $H = H_1 - H_2 - K$ of the spherical conformal
energy. -/
noncomputable def sphericalHessian (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  sphericalHessianH1 T v θ φ - sphericalHessianH2 T θ φ - sphericalHessianK T v θ φ

lemma sphericalHessianH1_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalHessianH1 T v θ φ =
      (sphericalJacobian θ φ)ᵀ * cartesianHessianL1 T v (sphCoordMap θ φ) *
        sphericalJacobian θ φ := rfl

lemma sphericalHessianH2_def (T : DiscreteConformal.TriangulatedSurface V) (θ φ : V → ℝ) :
    sphericalHessianH2 T θ φ =
      (sphericalJacobian θ φ)ᵀ * cartesianHessianL2 T (sphCoordMap θ φ) *
        sphericalJacobian θ φ := rfl

@[simp, grind =]
lemma sphericalHessianK_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p q : Fin 2 × V) :
    sphericalHessianK T v θ φ p q =
      if p.2 = q.2 then
        let i := p.2
        if p.1 = 0 then
          if q.1 = 0 then sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i
          else sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i
        else
          if q.1 = 0 then sphP T v θ φ i * sphV θ φ i - sphQ T v θ φ i * sphU θ φ i
          else sphP T v θ φ i * sphX θ φ i + sphQ T v θ φ i * sphY θ φ i +
            sphR T v θ φ i * sphZ φ i
      else 0 := rfl

lemma sphericalHessian_def (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) :
    sphericalHessian T v θ φ =
      sphericalHessianH1 T v θ φ - sphericalHessianH2 T θ φ - sphericalHessianK T v θ φ := rfl

@[simp]
lemma sphericalHessian_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (p q : Fin 2 × V) :
    sphericalHessian T v θ φ p q =
      sphericalHessianH1 T v θ φ p q - sphericalHessianH2 T θ φ p q -
        sphericalHessianK T v θ φ p q := rfl

/-- $(\boldsymbol{\theta}, \boldsymbol{\theta})$ subblock
$H_{\boldsymbol{\theta}\boldsymbol{\theta}}$ of `sphericalHessian`. -/
noncomputable def hessianBlockTT (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ sphericalHessian T v θ φ (0, i) (0, j)

/-- $(\boldsymbol{\theta}, \boldsymbol{\phi})$ subblock $H_{\boldsymbol{\theta}\boldsymbol{\phi}}$
of `sphericalHessian`. -/
noncomputable def hessianBlockTP (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ sphericalHessian T v θ φ (0, i) (1, j)

/-- $(\boldsymbol{\phi}, \boldsymbol{\theta})$ subblock $H_{\boldsymbol{\phi}\boldsymbol{\theta}}$
of `sphericalHessian`. -/
noncomputable def hessianBlockPT (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ sphericalHessian T v θ φ (1, i) (0, j)

/-- $(\boldsymbol{\phi}, \boldsymbol{\phi})$ subblock $H_{\boldsymbol{\phi}\boldsymbol{\phi}}$
of `sphericalHessian`. -/
noncomputable def hessianBlockPP (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ sphericalHessian T v θ φ (1, i) (1, j)

@[simp] lemma hessianBlockTT_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i j : V) :
    hessianBlockTT T v θ φ i j = sphericalHessian T v θ φ (0, i) (0, j) := rfl
@[simp] lemma hessianBlockTP_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i j : V) :
    hessianBlockTP T v θ φ i j = sphericalHessian T v θ φ (0, i) (1, j) := rfl
@[simp] lemma hessianBlockPT_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i j : V) :
    hessianBlockPT T v θ φ i j = sphericalHessian T v θ φ (1, i) (0, j) := rfl
@[simp] lemma hessianBlockPP_apply (T : DiscreteConformal.TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (θ φ : V → ℝ) (i j : V) :
    hessianBlockPP T v θ φ i j = sphericalHessian T v θ φ (1, i) (1, j) := rfl

end HessianCarriers

end Papers.arxiv_2311_18474
