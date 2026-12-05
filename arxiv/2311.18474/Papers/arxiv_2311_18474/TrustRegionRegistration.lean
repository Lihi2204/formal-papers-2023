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

public import Papers.arxiv_2311_18474.TrustRegionAlgorithm
public import Papers.arxiv_2311_18474.SurfaceRegistration

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Registration HBTR Algorithm 3: Calculus, Coercivity, and Convergence

This module formalizes Section 6 (`\label{sec:registration}`) of `arXiv:2311.18474v1` under
standard Lean axioms: the combined spherical conformal registration objective
$E_B = E_C + \lambda E_{\mathrm{reg}}$ (`\eqref{opt:reg}`), its exact spherical gradient and
symmetric Hessian preserving the cotangent-graph sparsity pattern, $C^\infty$ smoothness and local
coercivity neighborhoods, elimination of the azimuthal `latitudeNullVec` kernel by nonempty aligned
landmarks, the second-order necessary condition at unconstrained local minima, explicit coercivity
non-vacuity on `regularSphericalTetrahedron`, monotone energy convergence of Algorithm 3
(`\label{alg:TRREG}`) with optional optimal $\mathrm{SO}(3)$ landmark rotation, local Q-quadratic
and Q-superlinear convergence, and bijective composite registration onto $\mathbb{S}^2$.

## Main declarations

* `sphericalRegEnergy`, `sphericalRegGrad`, `sphericalRegHessian`, `sphericalRegGradCLM`,
  `sphericalRegHessianCLM`: combined objective $E_B = E_C + \lambda E_{\mathrm{reg}}$, gradient, and
  symmetric sparse Hessian.
* `sphericalRegHessian_eq_zero_of_not_adj`, `hasFDerivAt_sphericalRegEnergy`,
  `hasFDerivAt_sphericalRegGrad`, `contDiffAt_sphericalRegHessian_entry`: cotangent-graph sparsity
  preservation, exact first/second Fréchet derivatives, and $C^\infty$ smoothness.
* `sphericalRegEnergyLP`, `sphericalRegGradVec`, `sphericalRegHessianLP`,
  `hasGradientAt_sphericalRegEnergyLP`, `hasFDerivAt_sphericalRegGradVec`,
  `exists_ball_lipschitz_coercive_sphericalRegHessian`: Euclidean-space calculus and local
  Lipschitz/coercivity neighborhoods.
* `latitudeNullVec_quadForm_sphericalRegHessian`,
  `sphericalRegHessian_mulVec_latitudeNullVec_ne_zero`, `posSemidef_hessian_of_isLocalMin`,
  `tetSphPhi_sin_sq_eq`, `sphericalRegHessianLP_tet_coercive`: breaking the rotational null space
  and proving explicit coercivity $\mu_0 = \lambda / 6$ on `regularSphericalTetrahedron`.
* `hbtrRegNextAngles`, `hbtrRegOptimalRotatedStep`, `hbtrRegNextAnglesWithRot`, `hbtrRegNextLP`,
  `hbtrReg_energy_antitone_and_tendsto`, `hbtrReg_local_qQuadratic_and_qSuperlinear`,
  `hbtrReg_tet_local_convergence`, `algTRREG_composite_registration`: Algorithm 3
  (`\label{alg:TRREG}`) monotone descent, local Q-quadratic/Q-superlinear convergence, tetrahedron
  non-vacuity, and bijective composite surface registration.

## Source correspondence

Corresponds to `arXiv:2311.18474v1`, Section 6 (`\label{sec:registration}`, lines 1403–1445):
* `\label{opt:reg}`, lines 1406–1416: `sphericalRegEnergy`, `sphericalRegGrad`,
  `sphericalRegHessian`, `sphericalRegHessian_eq_zero_of_not_adj`,
  `hasFDerivAt_sphericalRegEnergy`, `hasFDerivAt_sphericalRegGrad`,
  `sphericalRegHessian_mulVec_latitudeNullVec_ne_zero`, `sphericalRegHessianLP_tet_coercive`.
* Algorithm 3 (`\label{alg:TRREG}`), lines 1418–1445: `hbtrRegNextAngles`,
  `hbtrRegOptimalRotatedStep`, `hbtrRegNextAnglesWithRot`, `hbtrRegNextLP`,
  `hbtrReg_energy_antitone_and_tendsto`, `hbtrReg_local_qQuadratic_and_qSuperlinear`,
  `hbtrReg_tet_local_convergence`, `algTRREG_composite_registration`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2311_18474

open DiscreteConformal Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Combined Spherical Registration Objective (`\label{opt:reg}`): Calculus and Sparsity -/

section RegistrationCalculus

/-- Combined spherical conformal registration objective
$E_B(\boldsymbol{\theta}, \boldsymbol{\phi}) = E_C(\boldsymbol{\theta}, \boldsymbol{\phi}) +
\lambda E_{\mathrm{reg}}(\boldsymbol{\theta}, \boldsymbol{\phi})$ (`\eqref{opt:reg}`). -/
noncomputable def sphericalRegEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) : ℝ :=
  sphericalConformalEnergy T v θ φ + lam * sphericalLandmarkRegLoss S_L f₀ θ φ

/-- Definitional unfolding of `sphericalRegEnergy`. -/
theorem sphericalRegEnergy_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    sphericalRegEnergy T v S_L f₀ lam θ φ =
      sphericalConformalEnergy T v θ φ + lam * sphericalLandmarkRegLoss S_L f₀ θ φ := by rfl

/-- For a non-degenerate base mesh `v` and non-negative weight `0 ≤ lam`, `sphericalRegEnergy` is
non-negative. -/
theorem sphericalRegEnergy_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {v : V → EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateEmbedding T v) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    {lam : ℝ} (hlam : 0 ≤ lam) (θ φ : V → ℝ) :
    0 ≤ sphericalRegEnergy T v S_L f₀ lam θ φ :=
  add_nonneg (discreteConformalEnergy_nonneg T hv (sphCoordMap θ φ))
    (mul_nonneg hlam (sphericalLandmarkRegLoss_nonneg S_L f₀ θ φ))

/-- Vertex-wise integer-$2\pi$ periodicity of `sphericalRegEnergy`. -/
theorem sphericalRegEnergy_add_two_pi {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (k m : V → ℤ) :
    sphericalRegEnergy T v S_L f₀ lam (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))
        (fun i ↦ φ i + (m i : ℝ) * (2 * Real.pi)) =
      sphericalRegEnergy T v S_L f₀ lam θ φ := by
  have hmap : sphCoordMap (fun i ↦ θ i + (k i : ℝ) * (2 * Real.pi))
      (fun i ↦ φ i + (m i : ℝ) * (2 * Real.pi)) = sphCoordMap θ φ := by
    ext i c; fin_cases c <;>
      simp [sphCoordMap_apply, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  rw [sphericalRegEnergy_def, sphericalRegEnergy_def, sphericalConformalEnergy_def,
    sphericalConformalEnergy_def, hmap, sphericalLandmarkRegLoss_add_two_pi]

/-- Combined spherical gradient $\mathbf{g}_B = \nabla E_C + \lambda \nabla E_{\mathrm{reg}}$ on
`Fin 2 × V → ℝ`. -/
noncomputable def sphericalRegGrad {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) : Fin 2 × V → ℝ :=
  sphericalGrad T v θ φ + lam • sphericalLandmarkGrad S_L f₀ θ φ

/-- Definitional unfolding of `sphericalRegGrad`. -/
theorem sphericalRegGrad_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    sphericalRegGrad T v S_L f₀ lam θ φ =
      sphericalGrad T v θ φ + lam • sphericalLandmarkGrad S_L f₀ θ φ := by rfl

/-- Pointwise evaluation of `sphericalRegGrad`. -/
@[simp, grind =] theorem sphericalRegGrad_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (p : Fin 2 × V) :
    sphericalRegGrad T v S_L f₀ lam θ φ p =
      sphericalGrad T v θ φ p + lam * sphericalLandmarkGrad S_L f₀ θ φ p := by rfl

/-- Combined $2|V| \times 2|V|$ spherical Hessian
$H_B = H_C + \lambda H_{\mathrm{reg}}$ of `sphericalRegEnergy`. -/
noncomputable def sphericalRegHessian {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
  sphericalHessian T v θ φ + lam • sphericalLandmarkHessian S_L f₀ θ φ

/-- Definitional unfolding of `sphericalRegHessian`. -/
theorem sphericalRegHessian_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    sphericalRegHessian T v S_L f₀ lam θ φ =
      sphericalHessian T v θ φ + lam • sphericalLandmarkHessian S_L f₀ θ φ := by rfl

/-- Entrywise evaluation of `sphericalRegHessian`. -/
@[simp, grind =] theorem sphericalRegHessian_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (p q : Fin 2 × V) :
    sphericalRegHessian T v S_L f₀ lam θ φ p q =
      sphericalHessian T v θ φ p q + lam * sphericalLandmarkHessian S_L f₀ θ φ p q := by rfl

/-- Symmetry of `sphericalRegHessian` at any non-degenerate spherical map. -/
theorem sphericalRegHessian_isSymm {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    (sphericalRegHessian T v S_L f₀ lam θ φ).IsSymm := by
  rw [sphericalRegHessian_def]
  exact (sphericalHessian_isSymm T v hf).add
    ((sphericalLandmarkHessian_isSymm S_L f₀ θ φ).smul lam)

/-- Sparsity preservation in `\eqref{opt:reg}`: adding the vertex-diagonal landmark Hessian
$\lambda H_{\mathrm{reg}}$ preserves the exact cotangent-graph sparsity pattern of $H_C$. -/
theorem sphericalRegHessian_eq_zero_of_not_adj {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (a b : Fin 2) {i j : V}
    (hij : i ≠ j) (hnadj : s(i, j) ∉ T.edges) :
    sphericalRegHessian T v S_L f₀ lam θ φ (a, i) (b, j) = 0 := by
  rw [sphericalRegHessian_apply, sphericalHessian_eq_zero_of_not_adj T v θ φ a b hij hnadj,
    sphericalLandmarkHessian_eq_zero_of_ne S_L f₀ θ φ hij, mul_zero, add_zero]

/-- Continuous linear functional `dω ↦ sphericalRegGrad ... ⬝ᵥ dω`. -/
noncomputable def sphericalRegGradCLM {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] ℝ :=
  sphericalGradCLM T v θ φ + lam • sphericalLandmarkGradCLM S_L f₀ θ φ

lemma sphericalRegGradCLM_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    sphericalRegGradCLM T v S_L f₀ lam θ φ =
      sphericalGradCLM T v θ φ + lam • sphericalLandmarkGradCLM S_L f₀ θ φ := by rfl

@[simp, grind =] lemma sphericalRegGradCLM_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalRegGradCLM T v S_L f₀ lam θ φ dω =
      sphericalRegGrad T v S_L f₀ lam θ φ ⬝ᵥ dω := by
  rw [sphericalRegGradCLM_def, add_apply, smul_apply,
    sphericalGradCLM_apply, sphericalLandmarkGradCLM_apply, smul_eq_mul,
    sphericalRegGrad_def, add_dotProduct, smul_dotProduct, smul_eq_mul]

/-- Continuous linear map `dω ↦ sphericalRegHessian ... *ᵥ dω`. -/
noncomputable def sphericalRegHessianCLM {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    (Fin 2 × V → ℝ) →L[ℝ] (Fin 2 × V → ℝ) :=
  sphericalHessianCLM T v θ φ + lam • sphericalLandmarkHessianCLM S_L f₀ θ φ

lemma sphericalRegHessianCLM_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) :
    sphericalRegHessianCLM T v S_L f₀ lam θ φ =
      sphericalHessianCLM T v θ φ + lam • sphericalLandmarkHessianCLM S_L f₀ θ φ := by rfl

@[simp, grind =] lemma sphericalRegHessianCLM_apply {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (θ φ : V → ℝ) (dω : Fin 2 × V → ℝ) :
    sphericalRegHessianCLM T v S_L f₀ lam θ φ dω =
      sphericalRegHessian T v S_L f₀ lam θ φ *ᵥ dω := by
  rw [sphericalRegHessianCLM_def, add_apply, smul_apply,
    sphericalHessianCLM_apply, sphericalLandmarkHessianCLM_apply,
    sphericalRegHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec]

/-- Exact first Fréchet derivative of `sphericalRegEnergy` with respect to stacked spherical
coordinates $\omega = (\boldsymbol{\theta}, \boldsymbol{\phi})$. -/
theorem hasFDerivAt_sphericalRegEnergy {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦
        sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω))
      (sphericalRegGradCLM T v S_L f₀ lam θ φ) (sphAnglesPack θ φ) := by
  have hC := hasFDerivAt_sphericalConformalEnergy T v hf
  have hL := (hasFDerivAt_sphericalLandmarkRegLoss S_L f₀ θ φ).const_smul lam
  exact hC.add hL

/-- Exact second Fréchet derivative of `sphericalRegEnergy` (first Fréchet derivative of
`sphericalRegGrad`), realized by `sphericalRegHessianCLM`. -/
theorem hasFDerivAt_sphericalRegGrad {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) {θ φ : V → ℝ}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ)) :
    HasFDerivAt
      (fun ω : Fin 2 × V → ℝ ↦
        sphericalRegGrad T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω))
      (sphericalRegHessianCLM T v S_L f₀ lam θ φ) (sphAnglesPack θ φ) := by
  have hC := hasFDerivAt_sphericalGrad T v hf
  have hL := (hasFDerivAt_sphericalLandmarkGrad S_L f₀ θ φ).const_smul lam
  exact hC.add hL

/-- Entrywise $C^n$ smoothness of `sphericalRegHessian` on `EuclideanSpace ℝ (Fin 2 × V)` around
any non-degenerate spherical map. -/
theorem contDiffAt_sphericalRegHessian_entry {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) {ω : EuclideanSpace ℝ (Fin 2 × V)}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)))
    (n : WithTop ℕ∞) (p q : Fin 2 × V) :
    ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphericalRegHessian T v S_L f₀ lam (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
  have hC := contDiffAt_sphericalHessian_entry T v hf n p q
  have hAng (r : Fin 2 × V) : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦ z r) ω :=
    ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] ℝ).contDiff.contDiffAt).of_le
      le_top
  have hL : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphericalLandmarkHessian S_L f₀ (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) ω := by
    by_cases hpq : p.2 = q.2 ∧ p.2 ∈ S_L
    · set i := p.2
      have hX : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphX (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
        ((Real.contDiff_cos.contDiffAt.of_le le_top).comp ω (hAng (0, i))).mul
          ((Real.contDiff_sin.contDiffAt.of_le le_top).comp ω (hAng (1, i)))
      have hY : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphY (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
        ((Real.contDiff_sin.contDiffAt.of_le le_top).comp ω (hAng (0, i))).mul
          ((Real.contDiff_sin.contDiffAt.of_le le_top).comp ω (hAng (1, i)))
      have hZ : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphZ (sphPhiOf z.ofLp) i) ω :=
        (Real.contDiff_cos.contDiffAt.of_le le_top).comp ω (hAng (1, i))
      have hU : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphU (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
        ((Real.contDiff_cos.contDiffAt.of_le le_top).comp ω (hAng (0, i))).mul
          ((Real.contDiff_cos.contDiffAt.of_le le_top).comp ω (hAng (1, i)))
      have hV : ContDiffAt ℝ n (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphV (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i) ω :=
        ((Real.contDiff_sin.contDiffAt.of_le le_top).comp ω (hAng (0, i))).mul
          ((Real.contDiff_cos.contDiffAt.of_le le_top).comp ω (hAng (1, i)))
      have hEq : (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphericalLandmarkHessian S_L f₀ (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) =
          fun z ↦ (1 / (S_L.card : ℝ)) *
            if p.1 = 0 then
              if q.1 = 0 then
                f₀ i 0 * sphX (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i +
                  f₀ i 1 * sphY (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i
              else
                f₀ i 0 * sphV (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i -
                  f₀ i 1 * sphU (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i
            else
              if q.1 = 0 then
                f₀ i 0 * sphV (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i -
                  f₀ i 1 * sphU (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i
              else
                f₀ i 0 * sphX (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i +
                  f₀ i 1 * sphY (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) i +
                  f₀ i 2 * sphZ (sphPhiOf z.ofLp) i :=
        funext fun z ↦ by rw [sphericalLandmarkHessian_apply, ite_eq_left hpq]
      rw [hEq]
      refine contDiffAt_const.mul ?_
      by_cases hp0 : p.1 = 0 <;> by_cases hq0 : q.1 = 0 <;> simp only [hp0, hq0, ↓reduceIte]
      · exact (contDiffAt_const.mul hX).add (contDiffAt_const.mul hY)
      · exact (contDiffAt_const.mul hV).sub (contDiffAt_const.mul hU)
      · exact (contDiffAt_const.mul hV).sub (contDiffAt_const.mul hU)
      · exact ((contDiffAt_const.mul hX).add (contDiffAt_const.mul hY)).add
          (contDiffAt_const.mul hZ)
    · have hEq : (fun z : EuclideanSpace ℝ (Fin 2 × V) ↦
          sphericalLandmarkHessian S_L f₀ (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) p q) =
          fun _ ↦ 0 := funext fun z ↦ by rw [sphericalLandmarkHessian_apply, ite_eq_right hpq]
      rw [hEq]; exact contDiffAt_const
  simpa only [sphericalRegHessian_apply] using hC.add (contDiffAt_const.mul hL)

end RegistrationCalculus

/-! ### Lifted Euclidean-Space Operators and Coercivity Neighborhoods -/

section LiftedOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Combined registration objective $E_B$ lifted to `EuclideanSpace ℝ (Fin 2 × V)`. -/
noncomputable def sphericalRegEnergyLP (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin 2 × V)) : ℝ :=
  sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)

lemma sphericalRegEnergyLP_def (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2 × V)) :
    sphericalRegEnergyLP T v S_L f₀ lam ω =
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) := by rfl

/-- Combined spherical gradient vector $\mathbf{g}_B$ in `EuclideanSpace ℝ (Fin 2 × V)`. -/
noncomputable def sphericalRegGradVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin 2 × V)) : EuclideanSpace ℝ (Fin 2 × V) :=
  WithLp.toLp 2 (sphericalRegGrad T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))

lemma sphericalRegGradVec_def (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3))
    (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    (ω : EuclideanSpace ℝ (Fin 2 × V)) :
    sphericalRegGradVec T v S_L f₀ lam ω =
      WithLp.toLp 2 (sphericalRegGrad T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) := by
  rfl

/-- Combined spherical Hessian CLM on `EuclideanSpace ℝ (Fin 2 × V)`. -/
noncomputable def sphericalRegHessianLP (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω : EuclideanSpace ℝ (Fin 2 × V)) :
    EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] EuclideanSpace ℝ (Fin 2 × V) :=
  (Matrix.toEuclideanLin
    (sphericalRegHessian T v S_L f₀ lam (sphThetaOf ω.ofLp)
      (sphPhiOf ω.ofLp))).toContinuousLinearMap

@[simp, grind =] lemma sphericalRegHessianLP_apply (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω h : EuclideanSpace ℝ (Fin 2 × V)) :
    sphericalRegHessianLP T v S_L f₀ lam ω h =
      WithLp.toLp 2
        (sphericalRegHessian T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) *ᵥ h.ofLp) := by
  rfl

/-- Exact gradient of `sphericalRegEnergyLP` at any non-degenerate spherical map. -/
theorem hasGradientAt_sphericalRegEnergyLP (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) {ω : EuclideanSpace ℝ (Fin 2 × V)}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))) :
    HasGradientAt (sphericalRegEnergyLP T v S_L f₀ lam)
      (sphericalRegGradVec T v S_L f₀ lam ω) ω := by
  let E := (EuclideanSpace.equiv (Fin 2 × V) ℝ).toContinuousLinearMap
  have hE_pt : E ω = sphAnglesPack (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) := by
    ext ⟨a, i⟩; fin_cases a <;> rfl
  have hbase := hE_pt ▸ hasFDerivAt_sphericalRegEnergy T v S_L f₀ lam hf
  have hcomp := hbase.comp ω E.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [ContinuousLinearMap.comp_apply, E, sphericalRegGradCLM_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    sphericalRegGradVec_def]
  rw [dotProduct_comm]
  rfl

/-- Exact Fréchet derivative of `sphericalRegGradVec` realized by `sphericalRegHessianLP`. -/
theorem hasFDerivAt_sphericalRegGradVec (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) {ω : EuclideanSpace ℝ (Fin 2 × V)}
    (hf : IsNonDegenerateEmbedding T (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))) :
    HasFDerivAt (sphericalRegGradVec T v S_L f₀ lam)
      (sphericalRegHessianLP T v S_L f₀ lam ω) ω := by
  let E := (EuclideanSpace.equiv (Fin 2 × V) ℝ).toContinuousLinearMap
  let R := (EuclideanSpace.equiv (Fin 2 × V) ℝ).symm.toContinuousLinearMap
  have hE_pt : E ω = sphAnglesPack (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) := by
    ext ⟨a, i⟩; fin_cases a <;> rfl
  have hbase := hE_pt ▸ hasFDerivAt_sphericalRegGrad T v S_L f₀ lam hf
  have hcomp := R.hasFDerivAt.comp ω (hbase.comp ω E.hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  ext h p
  simp only [ContinuousLinearMap.comp_apply, R, E, sphericalRegHessianCLM_apply,
    sphericalRegHessianLP_apply]
  rfl

/-- Local Lipschitz continuity and strict coercivity persistence for `sphericalRegHessianLP` around
a non-degenerate coercive point `ωStar`. -/
theorem exists_ball_lipschitz_coercive_sphericalRegHessian (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) {ωStar : EuclideanSpace ℝ (Fin 2 × V)} {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf ωStar.ofLp) (sphPhiOf ωStar.ofLp)))
    (hCoerc : ∀ h : EuclideanSpace ℝ (Fin 2 × V),
      μ₀ * ‖h‖ ^ 2 ≤ ⟪h, sphericalRegHessianLP T v S_L f₀ lam ωStar h⟫_ℝ) :
    ∃ (r : ℝ) (K : NNReal), 0 < r ∧
      (∀ ω ∈ Metric.ball ωStar r, IsNonDegenerateEmbedding T
        (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))) ∧
      LipschitzOnWith K (sphericalRegHessianLP T v S_L f₀ lam) (Metric.ball ωStar r) ∧
      ∀ ω ∈ Metric.ball ωStar r, ∀ h : EuclideanSpace ℝ (Fin 2 × V),
        (μ₀ / 2) * ‖h‖ ^ 2 ≤ ⟪h, sphericalRegHessianLP T v S_L f₀ lam ω h⟫_ℝ := by
  let M : EuclideanSpace ℝ (Fin 2 × V) → Matrix (Fin 2 × V) (Fin 2 × V) ℝ :=
    fun ω ↦ sphericalRegHessian T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)
  obtain ⟨r₁, K, hr₁, hLip, hCoercBall⟩ :=
    exists_ball_lipschitz_coercive_of_contDiffAt (M := M) hμ₀
      (fun p q ↦ contDiffAt_sphericalRegHessian_entry T v S_L f₀ lam hf 1 p q) hCoerc
  have hcont_map : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦
      sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) := by
    refine continuous_pi fun i ↦ ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
    have hθi : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦ sphThetaOf ω.ofLp i) :=
      (EuclideanSpace.proj (0, i) : EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] ℝ).continuous
    have hφi : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × V) ↦ sphPhiOf ω.ofLp i) :=
      (EuclideanSpace.proj (1, i) : EuclideanSpace ℝ (Fin 2 × V) →L[ℝ] ℝ).continuous
    fin_cases c
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_cos.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_sin.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def] using Real.continuous_cos.comp hφi
  have hnd_nhds : {ω : EuclideanSpace ℝ (Fin 2 × V) | IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))} ∈ 𝓝 ωStar :=
    (isOpen_nonDegenerateEmbedding T).preimage hcont_map |>.mem_nhds hf
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hnd_nhds
  refine ⟨min r₁ r₂, K, lt_min hr₁ hr₂,
    fun ω hω ↦ hr₂_sub (Metric.ball_subset_ball (min_le_right _ _) hω),
    hLip.mono (Metric.ball_subset_ball (min_le_left _ _)),
    fun ω hω h ↦ hCoercBall ω (Metric.ball_subset_ball (min_le_left _ _) hω) h⟩

end LiftedOperators

/-! ### Latitude Null-Space Breaking, Second-Order Condition, and Tetrahedron Coercivity -/

section CoercivityAndNullSpaceBreaking

/-- At an aligned landmark configuration $\mathbf{f}_{0,i} = \mathbf{f}(\theta_i, \phi_i)$ on
`S_L`, the quadratic form of `sphericalRegHessian` on `latitudeNullVec` equals
$\frac{\lambda}{|S_L|} \sum_{i \in S_L} \sin^2\phi_i$. -/
theorem latitudeNullVec_quadForm_sphericalRegHessian {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    {f₀ : V → EuclideanSpace ℝ (Fin 3)} {θ φ : V → ℝ} (lam : ℝ)
    (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ))
    (hAlign : ∀ i ∈ S_L, f₀ i = sphCoordPoint (θ i) (φ i)) :
    latitudeNullVec ⬝ᵥ (sphericalRegHessian T v S_L f₀ lam θ φ *ᵥ latitudeNullVec) =
      (lam / (S_L.card : ℝ)) * ∑ i ∈ S_L, Real.sin (φ i) ^ 2 := by
  rw [sphericalRegHessian_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, sphericalHessian_mulVec_latitudeNullVec T v hf, dotProduct_zero, zero_add,
    sphericalLandmarkHessian_aligned_quadratic_form S_L hAlign latitudeNullVec]
  simp only [latitudeNullVec_apply, Fin.isValue, ↓reduceIte, one_ne_zero, one_pow, mul_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, smul_eq_mul]
  ring

/-- Symmetry breaking of global latitude rotation: when `lam ≠ 0`, landmarks `S_L` are nonempty
and aligned, and at least one landmark is not at a pole (`Real.sin (φ i) ≠ 0`),
`latitudeNullVec` is no longer in the kernel of `sphericalRegHessian` (so Algorithm 3 solves
$H \mathbf{s} = -\mathbf{g}$ directly without pinning an azimuthal coordinate). -/
theorem sphericalRegHessian_mulVec_latitudeNullVec_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) {S_L : Finset V}
    (hSL : S_L.Nonempty) {f₀ : V → EuclideanSpace ℝ (Fin 3)} {θ φ : V → ℝ} {lam : ℝ}
    (hlam : lam ≠ 0) (hf : IsNonDegenerateEmbedding T (sphCoordMap θ φ))
    (hAlign : ∀ i ∈ S_L, f₀ i = sphCoordPoint (θ i) (φ i))
    (hNonPole : ∃ i ∈ S_L, Real.sin (φ i) ≠ 0) :
    sphericalRegHessian T v S_L f₀ lam θ φ *ᵥ latitudeNullVec ≠ 0 := by
  intro h0
  have hquad := latitudeNullVec_quadForm_sphericalRegHessian T v S_L lam hf hAlign
  rw [h0, dotProduct_zero] at hquad
  obtain ⟨i₀, hi₀, hsin⟩ := hNonPole
  have hsum_pos : 0 < ∑ i ∈ S_L, Real.sin (φ i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hsin)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (Real.sin (φ j))) hi₀)
  have hcard_pos : (0 : ℝ) < (S_L.card : ℝ) := Nat.cast_pos.mpr hSL.card_pos
  have hcoef_ne : (lam / (S_L.card : ℝ)) ≠ 0 := div_ne_zero hlam hcard_pos.ne'
  rcases mul_eq_zero.mp hquad.symm with hc | hs
  · exact hcoef_ne hc
  · exact hsum_pos.ne' hs

/-- Second-order necessary condition at an unconstrained local minimum: if `F` has a local minimum
at `xStar`, has gradient `G` on `Metric.ball xStar r`, and `G` has Fréchet derivative `H₀` at
`xStar`, then `0 ≤ ⟪h, H₀ h⟫_ℝ` for every direction `h`. -/
theorem posSemidef_hessian_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {G : E → E} {H₀ : E →L[ℝ] E}
    {xStar : E} {r : ℝ} (hr : 0 < r) (hMin : IsLocalMin F xStar)
    (hGrad : ∀ z ∈ Metric.ball xStar r, HasGradientAt F (G z) z)
    (hHess : HasFDerivAt G H₀ xStar) (h : E) : 0 ≤ ⟪h, H₀ h⟫_ℝ := by
  by_cases hh : h = 0
  · simp [hh]
  have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem hMin (Metric.ball_mem_nhds xStar hr))
  let g : ℝ → ℝ := fun τ ↦ F (xStar + τ • h)
  let g' : ℝ → ℝ := fun τ ↦ ⟪G (xStar + τ • h), h⟫_ℝ
  let ε : ℝ := δ / ‖h‖
  have hε_pos : 0 < ε := div_pos hδ_pos hh_pos
  have hball_of : ∀ {τ : ℝ}, |τ| < ε → xStar + τ • h ∈ Metric.ball xStar δ := fun {τ} hτ ↦ by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    exact (lt_div_iff₀ hh_pos).mp hτ
  have hline (τ : ℝ) : HasDerivAt (fun s : ℝ ↦ xStar + s • h) h τ := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id τ).smul_const h).const_add xStar
  have hg_deriv : ∀ {τ : ℝ}, |τ| < ε → HasDerivAt g (g' τ) τ := fun {τ} hτ ↦ by
    have hmem : xStar + τ • h ∈ Metric.ball xStar r := (hδ_sub (hball_of hτ)).2
    have hgrad := (hGrad (xStar + τ • h) hmem).hasFDerivAt.comp_hasDerivAt τ (hline τ)
    simpa only [Function.comp_def, g, g', InnerProductSpace.toDual_apply_apply] using hgrad
  have hg0 : g' 0 = 0 := by
    have hloc : IsLocalMin g 0 := by
      rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
      refine ⟨Set.Ioo (-ε) ε, Ioo_mem_nhds (neg_lt_zero.mpr hε_pos) hε_pos, fun τ hτ ↦ ?_⟩
      simpa only [g, zero_smul, add_zero, Set.mem_ofPred_eq] using
        (hδ_sub (hball_of (abs_lt.mpr hτ))).1
    exact hloc.hasDerivAt_eq_zero (hg_deriv (by simpa [abs_zero] using hε_pos))
  have hg'0 : HasDerivAt g' ⟪h, H₀ h⟫_ℝ 0 := by
    have hHess0 : HasFDerivAt G H₀ (xStar + (0 : ℝ) • h) := by
      simpa only [zero_smul, add_zero] using hHess
    have hdual := (InnerProductSpace.toDual ℝ E h).hasFDerivAt.comp_hasDerivAt 0
      (hHess0.comp_hasDerivAt 0 (hline 0))
    refine hdual.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
    simp only [Function.comp_def, InnerProductSpace.toDual_apply_apply, g', real_inner_comm]
  let t : ℕ → ℝ := fun n ↦ (ε / 2) / (n + 1 : ℝ)
  have ht_pos (n : ℕ) : 0 < t n := div_pos (half_pos hε_pos) (by positivity)
  have ht_lt (n : ℕ) : t n < ε := by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : (ε / 2) / (n + 1 : ℝ) ≤ ε / 2 := div_le_self (half_pos hε_pos).le hn1
    linarith [hε_pos]
  have hslope_seq : ∀ n : ℕ, ∃ ξ : ℝ,
      ξ ∈ Set.Ioo 0 (t n) ∧ 0 ≤ ξ⁻¹ * (g' ξ - g' 0) := fun n ↦ by
    have hcont : ContinuousOn g (Set.Icc 0 (t n)) := fun τ hτ ↦ by
      have habs : |τ| < ε := by
        rw [abs_of_nonneg hτ.1]; exact hτ.2.trans_lt (ht_lt n)
      exact (hg_deriv habs).continuousAt.continuousWithinAt
    have hdiff : ∀ τ ∈ Set.Ioo 0 (t n), HasDerivAt g (g' τ) τ := fun τ hτ ↦ by
      have habs : |τ| < ε := by
        rw [abs_of_nonneg hτ.1.le]; exact hτ.2.trans (ht_lt n)
      exact hg_deriv habs
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g g' (ht_pos n) hcont hdiff
    have hle : g 0 ≤ g (t n) := by
      simpa only [g, zero_smul, add_zero, Set.mem_ofPred_eq] using
        (hδ_sub (hball_of (by rw [abs_of_pos (ht_pos n)]; exact ht_lt n))).1
    have hξ_nonneg : 0 ≤ g' ξ := by
      rw [hξ_eq, sub_zero]; exact div_nonneg (sub_nonneg.mpr hle) (ht_pos n).le
    refine ⟨ξ, hξ, ?_⟩
    rw [hg0, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr hξ.1.le) hξ_nonneg
  choose ξ hξ_mem hξ_nonneg using hslope_seq
  have ht_tendsto : Tendsto t atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hξ_tendsto : Tendsto ξ atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hξ_mem n).1.le) (fun n ↦ (hξ_mem n).2.le) ht_tendsto
  have hξ_within : Tendsto ξ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within ξ hξ_tendsto
      (Filter.Eventually.of_forall fun n ↦ (hξ_mem n).1.ne')
  have hderiv_tendsto := (hasDerivAt_iff_tendsto_slope_zero.mp hg'0).comp hξ_within
  have hslope_tendsto : Tendsto (fun n : ℕ ↦ (ξ n)⁻¹ * (g' (ξ n) - g' 0)) atTop
      (𝓝 ⟪h, H₀ h⟫_ℝ) := by
    simpa only [Function.comp_def, zero_add, smul_eq_mul] using hderiv_tendsto
  exact ge_of_tendsto hslope_tendsto (Filter.Eventually.of_forall hξ_nonneg)

/-- On `regularSphericalTetrahedron`, every polar angle satisfies $\sin^2(\mathrm{tetSphPhi}_i)
= 2/3$. -/
theorem tetSphPhi_sin_sq_eq (i : Fin 4) : Real.sin (tetSphPhi i) ^ 2 = 2 / 3 := by
  have hlt : 1 / Real.sqrt 3 < 1 := by
    rw [div_lt_one (by positivity), ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hcos_sq : Real.cos (tetSphPhi i) ^ 2 = 1 / 3 := by
    have hp : (0 : ℝ) < 1 / Real.sqrt 3 := by positivity
    rw [tetSphPhi_def]; fin_cases i <;> dsimp
    · rw [Real.cos_arccos (by linarith) hlt.le, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    · rw [neg_div, Real.cos_arccos (by linarith) (by linarith), neg_pow, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    · rw [neg_div, Real.cos_arccos (by linarith) (by linarith), neg_pow, div_pow,
        Real.sq_sqrt (by norm_num)]; norm_num
    · rw [Real.cos_arccos (by linarith) hlt.le, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  linarith [Real.sin_sq_add_cos_sq (tetSphPhi i)]

/-- Explicit coercivity non-vacuity on `regularSphericalTetrahedron`: with all 4 vertices as
landmarks ($S_L = \mathrm{univ}$, $\mathbf{f}_0 = \mathrm{regularSphericalTetrahedron}$) and any
$\lambda > 0$, the combined Hessian `sphericalRegHessianLP` at `(tetSphTheta, tetSphPhi)` is
strictly positive definite with coercivity constant $\mu_0 = \lambda / 6 > 0$. -/
theorem sphericalRegHessianLP_tet_coercive {lam : ℝ} (hlam : 0 < lam)
    (h : EuclideanSpace ℝ (Fin 2 × Fin 4)) :
    let ωTet : EuclideanSpace ℝ (Fin 2 × Fin 4) :=
      WithLp.toLp 2 (sphAnglesPack tetSphTheta tetSphPhi)
    (lam / 6) * ‖h‖ ^ 2 ≤
      ⟪h, sphericalRegHessianLP tetrahedronSurface regularSphericalTetrahedron Finset.univ
        regularSphericalTetrahedron lam ωTet h⟫_ℝ := by
  intro ωTet
  have hfTet : IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap tetSphTheta tetSphPhi) := by
    rw [sphCoordMap_tetSph]; exact isNonDegenerateEmbedding_regularSphericalTetrahedron
  have hMinC : IsLocalMin (fun ω : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦
      sphericalConformalEnergy tetrahedronSurface regularSphericalTetrahedron
        (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) ωTet := by
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have h0 : sphericalConformalEnergy tetrahedronSurface regularSphericalTetrahedron
        (sphThetaOf ωTet.ofLp) (sphPhiOf ωTet.ofLp) = 0 := by
      rw [sphericalConformalEnergy_def]
      simp only [ωTet, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack, sphCoordMap_tetSph]
      exact discreteConformalEnergy_regularSphericalTetrahedron_self
    change sphericalConformalEnergy tetrahedronSurface regularSphericalTetrahedron
        (sphThetaOf ωTet.ofLp) (sphPhiOf ωTet.ofLp) ≤
      sphericalConformalEnergy tetrahedronSurface regularSphericalTetrahedron
        (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)
    rw [h0, sphericalConformalEnergy_def]
    exact discreteConformalEnergy_nonneg tetrahedronSurface
      isNonDegenerateEmbedding_regularSphericalTetrahedron _
  let E := (EuclideanSpace.equiv (Fin 2 × Fin 4) ℝ).toContinuousLinearMap
  let R := (EuclideanSpace.equiv (Fin 2 × Fin 4) ℝ).symm.toContinuousLinearMap
  let G_C : EuclideanSpace ℝ (Fin 2 × Fin 4) → EuclideanSpace ℝ (Fin 2 × Fin 4) := fun ω ↦
    WithLp.toLp 2 (sphericalGrad tetrahedronSurface regularSphericalTetrahedron
      (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))
  let H_C : EuclideanSpace ℝ (Fin 2 × Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2 × Fin 4) :=
    (Matrix.toEuclideanLin (sphericalHessian tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi)).toContinuousLinearMap
  have hcont_map : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦
      sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) := by
    refine continuous_pi fun i ↦ ?_
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun c ↦ ?_)
    have hθi : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦ sphThetaOf ω.ofLp i) :=
      (EuclideanSpace.proj (0, i) : EuclideanSpace ℝ (Fin 2 × Fin 4) →L[ℝ] ℝ).continuous
    have hφi : Continuous (fun ω : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦ sphPhiOf ω.ofLp i) :=
      (EuclideanSpace.proj (1, i) : EuclideanSpace ℝ (Fin 2 × Fin 4) →L[ℝ] ℝ).continuous
    fin_cases c
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_cos.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def, Pi.mul_def] using
        (Real.continuous_sin.comp hθi).mul (Real.continuous_sin.comp hφi)
    · simpa [Function.comp_def] using Real.continuous_cos.comp hφi
  have hnd_nhds : {ω : EuclideanSpace ℝ (Fin 2 × Fin 4) | IsNonDegenerateEmbedding
      tetrahedronSurface (sphCoordMap (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp))} ∈ 𝓝 ωTet :=
    (isOpen_nonDegenerateEmbedding tetrahedronSurface).preimage hcont_map |>.mem_nhds <| by
      simpa [ωTet] using hfTet
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnd_nhds
  have hGradC : ∀ z ∈ Metric.ball ωTet r,
      HasGradientAt (fun ω : EuclideanSpace ℝ (Fin 2 × Fin 4) ↦
        sphericalConformalEnergy tetrahedronSurface regularSphericalTetrahedron
          (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) (G_C z) z := fun z hz ↦ by
    have hE_pt : E z = sphAnglesPack (sphThetaOf z.ofLp) (sphPhiOf z.ofLp) := by
      ext ⟨a, i⟩; fin_cases a <;> rfl
    have hbase := hE_pt ▸ hasFDerivAt_sphericalConformalEnergy tetrahedronSurface
      regularSphericalTetrahedron (hr_sub hz)
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (hbase.comp z E.hasFDerivAt).congr_fderiv ?_
    ext x
    simp only [ContinuousLinearMap.comp_apply, E, sphericalGradCLM_apply,
      InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      G_C]
    rw [dotProduct_comm]
    rfl
  have hHessC : HasFDerivAt G_C H_C ωTet := by
    have hE_pt : E ωTet = sphAnglesPack tetSphTheta tetSphPhi := by
      ext p; simp [E, ωTet]
    have hbase := hE_pt ▸ hasFDerivAt_sphericalGrad tetrahedronSurface
      regularSphericalTetrahedron hfTet
    refine (R.hasFDerivAt.comp ωTet (hbase.comp ωTet E.hasFDerivAt)).congr_fderiv ?_
    ext x p
    simp only [ContinuousLinearMap.comp_apply, R, E, sphericalHessianCLM_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, H_C]
    rfl
  have hHC_psd : 0 ≤ ⟪h, H_C h⟫_ℝ := posSemidef_hessian_of_isLocalMin hr_pos hMinC hGradC hHessC h
  have hAlign : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      regularSphericalTetrahedron i = sphCoordPoint (tetSphTheta i) (tetSphPhi i) := fun i _ ↦ by
    rw [← sphCoordMap_tetSph]; rfl
  have hL_quad := sphericalLandmarkHessian_aligned_quadratic_form
    (Finset.univ : Finset (Fin 4)) hAlign h.ofLp
  have hL_coerc : (1 / 6 : ℝ) * ‖h‖ ^ 2 ≤ h.ofLp ⬝ᵥ
      (sphericalLandmarkHessian Finset.univ regularSphericalTetrahedron
        tetSphTheta tetSphPhi *ᵥ h.ofLp) := by
    rw [hL_quad, Finset.card_univ, Fintype.card_fin]
    have hsum_le : ∑ i : Fin 4, ((2 / 3 : ℝ) * (h.ofLp (0, i) ^ 2 + h.ofLp (1, i) ^ 2)) ≤
        ∑ i : Fin 4, (Real.sin (tetSphPhi i) ^ 2 * h.ofLp (0, i) ^ 2 + h.ofLp (1, i) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        rw [tetSphPhi_sin_sq_eq i]; nlinarith [sq_nonneg (h.ofLp (1, i))]
    have hnorm_sq : ‖h‖ ^ 2 = ∑ i : Fin 4, (h.ofLp (0, i) ^ 2 + h.ofLp (1, i) ^ 2) := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, ← hnorm_sq] at hsum_le
    norm_num at hsum_le ⊢
    linarith
  have hsplit : ⟪h, sphericalRegHessianLP tetrahedronSurface regularSphericalTetrahedron
      Finset.univ regularSphericalTetrahedron lam ωTet h⟫_ℝ =
      ⟪h, H_C h⟫_ℝ + lam * (h.ofLp ⬝ᵥ
        (sphericalLandmarkHessian Finset.univ regularSphericalTetrahedron
          tetSphTheta tetSphPhi *ᵥ h.ofLp)) := by
    simp only [sphericalRegHessianLP_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      ωTet, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack, sphericalRegHessian_def,
      Matrix.add_mulVec, Matrix.smul_mulVec, add_dotProduct, smul_dotProduct, smul_eq_mul,
      H_C, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply]
    rw [dotProduct_comm h.ofLp]
  rw [hsplit]
  nlinarith [hHC_psd, hL_coerc]

end CoercivityAndNullSpaceBreaking

/-! ### HBTR Algorithm 3 (`\label{alg:TRREG}`): Monotone Descent, Convergence, and Registration -/

section Algorithm3Convergence

/-- Energy-acceptance update for Algorithm 3 (`\label{alg:TRREG}`) on stacked spherical
coordinates `ω : Fin 2 × V → ℝ`. -/
noncomputable def hbtrRegNextAngles {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : Fin 2 × V → ℝ) : Fin 2 × V → ℝ :=
  if sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω + d)) (sphPhiOf (ω + d)) <
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω)
  then ω + d else ω

lemma hbtrRegNextAngles_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω d : Fin 2 × V → ℝ) :
    hbtrRegNextAngles T v S_L f₀ lam ω d =
      if sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω + d)) (sphPhiOf (ω + d)) <
          sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω)
      then ω + d else ω := by rfl

/-- `hbtrRegNextAngles` never increases `sphericalRegEnergy`. -/
theorem hbtrRegNextAngles_energy_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : Fin 2 × V → ℝ) :
    sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (hbtrRegNextAngles T v S_L f₀ lam ω d))
        (sphPhiOf (hbtrRegNextAngles T v S_L f₀ lam ω d)) ≤
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω) := by
  rw [hbtrRegNextAngles_def]; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]

/-- Canonical $[0, 2\pi]^V \times [0, \pi]^V$ angle vector realizing an optimal $\mathrm{SO}(3)$
landmark alignment of `sphCoordMap (sphThetaOf (ω + d)) (sphPhiOf (ω + d))` (Algorithm 3 line 9,
`\label{alg:TRREG}`). -/
noncomputable def hbtrRegOptimalRotatedStep {V : Type*} (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (ω d : Fin 2 × V → ℝ) : Fin 2 × V → ℝ :=
  let h := exists_optimal_so3_sphericalLandmarkRegLoss S_L f₀
    (sphThetaOf (ω + d)) (sphPhiOf (ω + d))
  sphAnglesPack h.choose_spec.choose h.choose_spec.choose_spec.choose

/-- `hbtrRegOptimalRotatedStep` decreases or preserves `sphericalRegEnergy` whenever `0 ≤ lam`. -/
theorem hbtrRegOptimalRotatedStep_energy_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) {lam : ℝ} (hlam : 0 ≤ lam) (ω d : Fin 2 × V → ℝ) :
    let ω' := hbtrRegOptimalRotatedStep S_L f₀ ω d
    (∀ i : V, sphThetaOf ω' i ∈ Set.Icc 0 (2 * Real.pi) ∧
      sphPhiOf ω' i ∈ Set.Icc 0 Real.pi) ∧
    sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω') (sphPhiOf ω') ≤
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω + d)) (sphPhiOf (ω + d)) := by
  dsimp only [hbtrRegOptimalRotatedStep]
  set h := exists_optimal_so3_sphericalLandmarkRegLoss S_L f₀
    (sphThetaOf (ω + d)) (sphPhiOf (ω + d))
  have hspec := h.choose_spec.choose_spec.choose_spec
  refine ⟨fun i ↦ ?_, ?_⟩
  · simpa only [sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack] using hspec.1 i
  · simpa only [sphericalRegEnergy_def, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack] using
      (hspec.2.2.2.2 T v).2 hlam

/-- Algorithm 3 (`\label{alg:TRREG}`) combined $\mathrm{SO}(3)$-rotation and energy-acceptance
update. -/
noncomputable def hbtrRegNextAnglesWithRot {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : Fin 2 × V → ℝ) : Fin 2 × V → ℝ :=
  let ω' := hbtrRegOptimalRotatedStep S_L f₀ ω d
  if sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω') (sphPhiOf ω') <
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω)
  then ω' else ω

lemma hbtrRegNextAnglesWithRot_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : Fin 2 × V → ℝ) :
    hbtrRegNextAnglesWithRot T v S_L f₀ lam ω d =
      let ω' := hbtrRegOptimalRotatedStep S_L f₀ ω d
      if sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω') (sphPhiOf ω') <
          sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω)
      then ω' else ω := by rfl

/-- `hbtrRegNextAnglesWithRot` never increases `sphericalRegEnergy`. -/
theorem hbtrRegNextAnglesWithRot_energy_le {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : Fin 2 × V → ℝ) :
    sphericalRegEnergy T v S_L f₀ lam
        (sphThetaOf (hbtrRegNextAnglesWithRot T v S_L f₀ lam ω d))
        (sphPhiOf (hbtrRegNextAnglesWithRot T v S_L f₀ lam ω d)) ≤
      sphericalRegEnergy T v S_L f₀ lam (sphThetaOf ω) (sphPhiOf ω) := by
  rw [hbtrRegNextAnglesWithRot_def]; dsimp only; split_ifs with hlt <;> [exact hlt.le; exact le_rfl]

/-- Algorithm 3 (`\label{alg:TRREG}`) energy-acceptance update in `EuclideanSpace ℝ (Fin 2 × V)`.
-/
noncomputable def hbtrRegNextLP {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) (ω d : EuclideanSpace ℝ (Fin 2 × V)) :
    EuclideanSpace ℝ (Fin 2 × V) :=
  if sphericalRegEnergyLP T v S_L f₀ lam (ω + d) < sphericalRegEnergyLP T v S_L f₀ lam ω
  then ω + d else ω

lemma hbtrRegNextLP_def {V : Type*} [Fintype V] [DecidableEq V] (T : TriangulatedSurface V)
    (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    (lam : ℝ) (ω d : EuclideanSpace ℝ (Fin 2 × V)) :
    hbtrRegNextLP T v S_L f₀ lam ω d =
      if sphericalRegEnergyLP T v S_L f₀ lam (ω + d) < sphericalRegEnergyLP T v S_L f₀ lam ω
      then ω + d else ω := by rfl

/-- Algorithm 3 (`\label{alg:TRREG}`) monotone energy convergence: any sequence of iterates updated
by `hbtrRegNextAngles` or `hbtrRegNextAnglesWithRot` produces an antitone combined energy sequence
converging to a non-negative limit $E_B^* \ge 0$. -/
theorem hbtrReg_energy_antitone_and_tendsto {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {v : V → EuclideanSpace ℝ (Fin 3)}
    (hv : IsNonDegenerateEmbedding T v) (S_L : Finset V) (f₀ : V → EuclideanSpace ℝ (Fin 3))
    {lam : ℝ} (hlam : 0 ≤ lam) (ω : ℕ → Fin 2 × V → ℝ)
    (hstep : ∀ k : ℕ, ∃ d : Fin 2 × V → ℝ,
      ω (k + 1) = hbtrRegNextAngles T v S_L f₀ lam (ω k) d ∨
      ω (k + 1) = hbtrRegNextAnglesWithRot T v S_L f₀ lam (ω k) d) :
    let E := fun k : ℕ ↦ sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω k)) (sphPhiOf (ω k))
    Antitone E ∧ (∀ k : ℕ, 0 ≤ E k) ∧ ∃ EStar : ℝ, 0 ≤ EStar ∧ Tendsto E atTop (𝓝 EStar) := by
  intro E
  have hanti : Antitone E := antitone_nat_of_succ_le fun k ↦ by
    obtain ⟨d, hd | hd⟩ := hstep k
    · change sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω (k + 1))) (sphPhiOf (ω (k + 1))) ≤
        sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω k)) (sphPhiOf (ω k))
      rw [hd]; exact hbtrRegNextAngles_energy_le T v S_L f₀ lam (ω k) d
    · change sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω (k + 1))) (sphPhiOf (ω (k + 1))) ≤
        sphericalRegEnergy T v S_L f₀ lam (sphThetaOf (ω k)) (sphPhiOf (ω k))
      rw [hd]; exact hbtrRegNextAnglesWithRot_energy_le T v S_L f₀ lam (ω k) d
  have hnonneg : ∀ k : ℕ, 0 ≤ E k := fun k ↦
    sphericalRegEnergy_nonneg T hv S_L f₀ hlam (sphThetaOf (ω k)) (sphPhiOf (ω k))
  refine ⟨hanti, hnonneg, ⨅ k : ℕ, E k, le_ciInf hnonneg, ?_⟩
  exact tendsto_atTop_ciInf hanti ⟨0, Set.forall_mem_range.mpr hnonneg⟩

/-- Full Algorithm 3 (`\label{alg:TRREG}`) local Q-quadratic and Q-superlinear convergence around
any non-degenerate coercive stationary point `ωStar` of `sphericalRegEnergyLP`: every 2D-subspace
trust-region step satisfies `E_B(ω + d) < E_B(ω)` when `ω ≠ ωStar`, equals the full Newton step
`H_B s = -g_B`, converges Q-quadratically and Q-superlinearly to `ωStar`, and controls
`hbtrStepError` by `‖ω (k + 1) - ω k‖ ^ 2`. -/
theorem hbtrReg_local_qQuadratic_and_qSuperlinear {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (v : V → EuclideanSpace ℝ (Fin 3)) (S_L : Finset V)
    (f₀ : V → EuclideanSpace ℝ (Fin 3)) (lam : ℝ)
    {ωStar : EuclideanSpace ℝ (Fin 2 × V)} {μ₀ Δ_min : ℝ} (hμ₀ : 0 < μ₀) (hΔ_min : 0 < Δ_min)
    (hStat : sphericalRegGrad T v S_L f₀ lam (sphThetaOf ωStar.ofLp) (sphPhiOf ωStar.ofLp) = 0)
    (hf : IsNonDegenerateEmbedding T
      (sphCoordMap (sphThetaOf ωStar.ofLp) (sphPhiOf ωStar.ofLp)))
    (hCoerc : ∀ h : EuclideanSpace ℝ (Fin 2 × V),
      μ₀ * ‖h‖ ^ 2 ≤ ⟪h, sphericalRegHessianLP T v S_L f₀ lam ωStar h⟫_ℝ) :
    ∃ (δ : ℝ) (K : NNReal), 0 < δ ∧
      (∀ ω ∈ Metric.ball ωStar δ, ∃! s : Fin 2 × V → ℝ,
        sphericalRegHessian T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) *ᵥ s =
          -sphericalRegGrad T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) ∧
      ∀ (ω : ℕ → EuclideanSpace ℝ (Fin 2 × V)) (s : ℕ → Fin 2 × V → ℝ) (Δ : ℕ → ℝ),
        ω 0 ∈ Metric.ball ωStar δ → (∀ k : ℕ, Δ_min ≤ Δ k) →
        (∀ k : ℕ,
          sphericalRegHessian T v S_L f₀ lam (sphThetaOf (ω k).ofLp)
              (sphPhiOf (ω k).ofLp) *ᵥ s k =
            -sphericalRegGrad T v S_L f₀ lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp)) →
        (∀ k : ℕ, ∃ d : Fin 2 × V → ℝ,
          d ∈ subspaceTrFeasible (s k)
            (sphericalRegGrad T v S_L f₀ lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
            (Δ k) ∧
          IsMinOn (Optimization.trQuadModel
              (sphericalRegHessian T v S_L f₀ lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
              (sphericalRegGrad T v S_L f₀ lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp)))
            (subspaceTrFeasible (s k)
              (sphericalRegGrad T v S_L f₀ lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
              (Δ k)) d ∧
          ω (k + 1) = hbtrRegNextLP T v S_L f₀ lam (ω k) (WithLp.toLp 2 d)) →
        (∀ k : ℕ, ω (k + 1) = ω k + WithLp.toLp 2 (s k)) ∧
        (∀ k : ℕ, ω k ∈ Metric.ball ωStar δ) ∧
        (∀ k : ℕ, ω k ≠ ωStar →
          sphericalRegEnergyLP T v S_L f₀ lam (ω (k + 1)) <
            sphericalRegEnergyLP T v S_L f₀ lam (ω k)) ∧
        (∀ k : ℕ, ‖ω (k + 1) - ωStar‖ ≤ ((K : ℝ) / μ₀) * ‖ω k - ωStar‖ ^ 2) ∧
        Optimization.ConvergesQSuperlinearlyTo ω ωStar ∧
        (∀ k : ℕ, hbtrStepError (ω (k + 1)).ofLp (ω k).ofLp ≤ ‖ω (k + 1) - ω k‖ ^ 2) := by
  obtain ⟨r, K, hr, hnd, hLip, hCoercBall⟩ :=
    exists_ball_lipschitz_coercive_sphericalRegHessian T v S_L f₀ lam hμ₀ hf hCoerc
  let G : EuclideanSpace ℝ (Fin 2 × V) → Fin 2 × V → ℝ := fun ω ↦
    sphericalRegGrad T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)
  let H : EuclideanSpace ℝ (Fin 2 × V) → Matrix (Fin 2 × V) (Fin 2 × V) ℝ := fun ω ↦
    sphericalRegHessian T v S_L f₀ lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)
  have hDiff : ∀ ω ∈ Metric.ball ωStar r,
      HasGradientAt (sphericalRegEnergyLP T v S_L f₀ lam) (WithLp.toLp 2 (G ω)) ω ∧
        HasFDerivAt (fun z ↦ WithLp.toLp 2 (G z))
          ((Matrix.toEuclideanLin (H ω)).toContinuousLinearMap) ω := fun ω hω ↦
    ⟨hasGradientAt_sphericalRegEnergyLP T v S_L f₀ lam (hnd ω hω),
      hasFDerivAt_sphericalRegGradVec T v S_L f₀ lam (hnd ω hω)⟩
  obtain ⟨δ, hδ_pos, -, huniq, hconv⟩ := hbtr_conditional_accept_local_qQuadratic_and_qSuperlinear
    (F := sphericalRegEnergyLP T v S_L f₀ lam) (G := G) (H := H)
    hr (half_pos hμ₀) hΔ_min hStat hDiff hLip hCoercBall
  refine ⟨δ, K, hδ_pos, huniq, fun ω s Δ hω0 hΔ hs hd_step ↦ ?_⟩
  obtain ⟨hseq, hball, hdec, hquad, hsup⟩ := hconv ω s Δ hω0 hΔ hs (fun k ↦ by
    obtain ⟨d, hd_feas, hd_min, hxeq⟩ := hd_step k
    exact ⟨d, hd_feas, hd_min, by rwa [hbtrRegNextLP_def] at hxeq⟩)
  refine ⟨hseq, hball, hdec, fun k ↦ ?_, hsup, fun k ↦ ?_⟩
  · simpa only [show (K : ℝ) / (2 * (μ₀ / 2)) = (K : ℝ) / μ₀ by ring] using hquad k
  · exact (hbtrStepError_le_norm_sq _ _).trans_eq rfl

/-- Non-vacuity instantiation of Algorithm 3 (`\label{alg:TRREG}`) local convergence on
`regularSphericalTetrahedron`: with all four vertices as landmarks (`S_L = Finset.univ`) and any
`0 < lam`, `0 < Δ_min`, every hypothesis of `hbtrReg_local_qQuadratic_and_qSuperlinear` holds at
`ωTet = (tetSphTheta, tetSphPhi)` with coercivity constant `lam / 6 > 0`. -/
theorem hbtrReg_tet_local_convergence {lam Δ_min : ℝ} (hlam : 0 < lam) (hΔ_min : 0 < Δ_min) :
    let ωTet : EuclideanSpace ℝ (Fin 2 × Fin 4) :=
      WithLp.toLp 2 (sphAnglesPack tetSphTheta tetSphPhi)
    ∃ (δ : ℝ) (K : NNReal), 0 < δ ∧
      (∀ ω ∈ Metric.ball ωTet δ, ∃! s : Fin 2 × Fin 4 → ℝ,
        sphericalRegHessian tetrahedronSurface regularSphericalTetrahedron Finset.univ
          regularSphericalTetrahedron lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp) *ᵥ s =
          -sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
            regularSphericalTetrahedron lam (sphThetaOf ω.ofLp) (sphPhiOf ω.ofLp)) ∧
      ∀ (ω : ℕ → EuclideanSpace ℝ (Fin 2 × Fin 4)) (s : ℕ → Fin 2 × Fin 4 → ℝ) (Δ : ℕ → ℝ),
        ω 0 ∈ Metric.ball ωTet δ → (∀ k : ℕ, Δ_min ≤ Δ k) →
        (∀ k : ℕ,
          sphericalRegHessian tetrahedronSurface regularSphericalTetrahedron Finset.univ
              regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp)
              (sphPhiOf (ω k).ofLp) *ᵥ s k =
            -sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
              regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp)) →
        (∀ k : ℕ, ∃ d : Fin 2 × Fin 4 → ℝ,
          d ∈ subspaceTrFeasible (s k)
            (sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
              regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
            (Δ k) ∧
          IsMinOn (Optimization.trQuadModel
              (sphericalRegHessian tetrahedronSurface regularSphericalTetrahedron Finset.univ
                regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
              (sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
                regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp)))
            (subspaceTrFeasible (s k)
              (sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
                regularSphericalTetrahedron lam (sphThetaOf (ω k).ofLp) (sphPhiOf (ω k).ofLp))
              (Δ k)) d ∧
          ω (k + 1) = hbtrRegNextLP tetrahedronSurface regularSphericalTetrahedron Finset.univ
            regularSphericalTetrahedron lam (ω k) (WithLp.toLp 2 d)) →
        (∀ k : ℕ, ω (k + 1) = ω k + WithLp.toLp 2 (s k)) ∧
        (∀ k : ℕ, ω k ∈ Metric.ball ωTet δ) ∧
        (∀ k : ℕ, ω k ≠ ωTet →
          sphericalRegEnergyLP tetrahedronSurface regularSphericalTetrahedron Finset.univ
            regularSphericalTetrahedron lam (ω (k + 1)) <
            sphericalRegEnergyLP tetrahedronSurface regularSphericalTetrahedron Finset.univ
              regularSphericalTetrahedron lam (ω k)) ∧
        (∀ k : ℕ, ‖ω (k + 1) - ωTet‖ ≤ ((6 * (K : ℝ)) / lam) * ‖ω k - ωTet‖ ^ 2) ∧
        Optimization.ConvergesQSuperlinearlyTo ω ωTet := by
  intro ωTet
  have hD : diffLaplacian tetrahedronSurface regularSphericalTetrahedron
      (sphCoordMap tetSphTheta tetSphPhi) = 0 := by
    rw [sphCoordMap_tetSph, diffLaplacian_def, sub_self]
  have hGC : sphericalGrad tetrahedronSurface regularSphericalTetrahedron
      tetSphTheta tetSphPhi = 0 := by
    ext ⟨a, i⟩; fin_cases a <;>
      simp [sphericalGrad_apply, sphericalGradTheta_apply, sphericalGradPhi_apply,
        sphP_apply, sphQ_apply, sphR_apply, hD]
  have hGL : sphericalLandmarkGrad Finset.univ regularSphericalTetrahedron
      tetSphTheta tetSphPhi = 0 := by
    have hAlign : ∀ i : Fin 4, sphCoordPoint (tetSphTheta i) (tetSphPhi i) =
        regularSphericalTetrahedron i := fun i ↦ by rw [← sphCoordMap_tetSph]; rfl
    ext ⟨a, i⟩; fin_cases a <;>
      simp [sphericalLandmarkGrad_apply, sphericalLandmarkGradTheta_apply,
        sphericalLandmarkGradPhi_apply, hAlign i]
  have hStat : sphericalRegGrad tetrahedronSurface regularSphericalTetrahedron Finset.univ
      regularSphericalTetrahedron lam (sphThetaOf ωTet.ofLp) (sphPhiOf ωTet.ofLp) = 0 := by
    simp [ωTet, sphericalRegGrad_def, hGC, hGL]
  have hf : IsNonDegenerateEmbedding tetrahedronSurface
      (sphCoordMap (sphThetaOf ωTet.ofLp) (sphPhiOf ωTet.ofLp)) := by
    simp only [ωTet, sphThetaOf_sphAnglesPack, sphPhiOf_sphAnglesPack, sphCoordMap_tetSph]
    exact isNonDegenerateEmbedding_regularSphericalTetrahedron
  obtain ⟨δ, K, hδ_pos, huniq, hconv⟩ := hbtrReg_local_qQuadratic_and_qSuperlinear
    tetrahedronSurface regularSphericalTetrahedron Finset.univ regularSphericalTetrahedron lam
    (div_pos hlam (by norm_num)) hΔ_min hStat hf (sphericalRegHessianLP_tet_coercive hlam)
  refine ⟨δ, K, hδ_pos, huniq, fun ω s Δ hω0 hΔ hs hd_step ↦ ?_⟩
  obtain ⟨hseq, hball, hdec, hquad, hsup, -⟩ := hconv ω s Δ hω0 hΔ hs hd_step
  refine ⟨hseq, hball, hdec, fun k ↦ ?_, hsup⟩
  simpa only [show (K : ℝ) / (lam / 6) = (6 * (K : ℝ)) / lam by ring] using hquad k

/-- Algorithm 3 (`\label{alg:TRREG}`, lines 1405 and 1441–1443) bijective composite registration
onto `M₀`: given a bijective conformal parameterization
$f_0 : M_0 \to \mathbb{S}^2$ and a bijective spherical registration map
$f_{\mathrm{reg}, t} : V \to \mathbb{S}^2$ induced by `sphCoordMap θ φ`, the composite map
$\tilde{f}_{\mathrm{reg}, t} = f_0^{-1} \circ f_{\mathrm{reg}, t} : V \to M_0$ is bijective,
lifts $f_{\mathrm{reg}, t}$ through $f_0$, and maps each landmark $i \in S_L$ to $y_i \in M_0$
whenever `sphericalLandmarkRegLoss` vanishes on nonempty $S_L$. -/
theorem algTRREG_composite_registration {M₀ V : Type*}
    (f₀ : M₀ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hf₀ : Function.Bijective f₀)
    {θ φ : V → ℝ}
    (hfReg : Function.Bijective (fun i : V ↦
      (⟨sphCoordMap θ φ i, by simp [norm_sphCoordPoint]⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)))
    (S_L : Finset V) (y : V → M₀) :
    let fRegSphere : V → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun i ↦ ⟨sphCoordMap θ φ i, by simp [norm_sphCoordPoint]⟩
    let fTilde : V → M₀ := composeSurfaceRegistration f₀ hf₀ fRegSphere
    Function.Bijective fTilde ∧
      (∀ i : V, (f₀ (fTilde i) : EuclideanSpace ℝ (Fin 3)) = sphCoordMap θ φ i) ∧
      (S_L.Nonempty →
        sphericalLandmarkRegLoss S_L (fun i ↦ (f₀ (y i) : EuclideanSpace ℝ (Fin 3))) θ φ = 0 →
        ∀ i ∈ S_L, fTilde i = y i) := by
  intro fRegSphere fTilde
  refine ⟨bijective_composeSurfaceRegistration hf₀ hfReg, fun i ↦ ?_, fun hSL h0 i hi ↦ ?_⟩
  · exact congrArg Subtype.val (apply_composeSurfaceRegistration f₀ hf₀ fRegSphere i)
  · have hAlign := (sphericalLandmarkRegLoss_eq_zero_iff hSL).mp h0 i hi
    exact (composeSurfaceRegistration_eq_iff f₀ hf₀ fRegSphere i (y i)).mpr
      (Subtype.ext hAlign)

end Algorithm3Convergence

end Papers.arxiv_2311_18474
