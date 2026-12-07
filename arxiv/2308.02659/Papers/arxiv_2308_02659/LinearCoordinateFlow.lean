module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Dektor, Daniele Venturi,
   "Coordinate-adaptive integration of PDEs on tensor manifolds", arXiv:2308.02659,
   https://arxiv.org/abs/2308.02659. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_02659.Benchmarks
public import Papers.arxiv_2308_02659.CoordinateFlow
public import Papers.arxiv_2308_02659.TensorManifoldTDVP
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Linear Coordinate Flows, Tensor Ridge Functions, and $d^2 \times d^2$ TDVP Systems

Formalization of Section 2.2.1 ("Linear coordinate flows",
Eq. (25)--Eq. (36) and Proposition 2.2) of
Alec Dektor and Daniele Venturi, *"Coordinate-adaptive integration of PDEs on tensor manifolds"*
(`arXiv:2308.02659`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_02659.linearFlow`, `linearFlowGL`, `linearFlowGLInv`, `linearDiffeomorph`,
  `isCoordFlow_linearFlowGL`, `timeDerivFlow_linearFlow`, `timeDerivFlow_linearFlowGL_eq_sigma`,
  `tensorRidgeAnsatz`, `spatialGrad_linear_comp`: linear coordinate transformations
  $\bm y(\bm x, t) = \bm \Gamma(t)\bm x$ with $\bm \Gamma(t) \in \mathrm{GL}_d(\mathbb{R})$,
  time-dependent tensor ridge functions, velocity relation $\dot{\bm y} = \bm \Sigma(t)\bm y$,
  and spatial gradient transformation law (Eq. (25)--
  Eq. (26)).
- `Papers.arxiv_2308_02659.linearBasisFunc`, `linearAdvOp`, `linearTdvpCost`,
  `convexOn_linearTdvpCost`, `hasDerivAt_linearTdvpCost_single`: linear TDVP cost functional
  $C(\dot{\bm \Gamma}\bm y)$ on $M_{d \times d}(\mathbb{R})$ (Eq. (27)).
- `Papers.arxiv_2308_02659.vecMatrix`, `linearTdvpMatrix`, `linearTdvpRhs`,
  `linearTdvpMatrix_isSymm`, `linearTdvpMatrix_quadForm_nonneg`,
  `isMinOn_linearTdvpCost_iff_scalar`, `isMinOn_linearTdvpCost_iff_matrix`,
  `linearTdvpSystem_of_eulerLagrange`: Proposition 2.2, deriving the symmetric positive
  semidefinite $d^2 \times d^2$ linear system $\bm A\,\mathrm{vec}(\bm \Sigma) = \bm b$ both by
  direct matrix-entry differentiation and by testing Eq. (21) against $y_j$
  (Eq. (28)--Eq. (32)).
- `Papers.arxiv_2308_02659.linearTotalDerivCost`,
  `linearTotalDerivCost_eq_tangential_add_normal`, `linearTotalDerivMatrix`,
  `linearTotalDerivRhs`, `isMinOn_linearTotalDerivCost_iff_matrix`,
  `linearTotalDerivMatrix_posDef_iff_injective`, `eq_of_isMinOn_linearTotalDerivCost`:
  alternative functional $C_2(\dot{\bm \Gamma}\bm y) = \|Q_{\bm y}(v_{\bm r})\|_{L^2}^2$,
  normal equations (Eq. (33)), positive definiteness, and minimizer uniqueness.
- `Papers.arxiv_2308_02659.IsLinearCoordFlowMDE`, `expMatrixCurve_isLinearCoordFlowMDE`,
  `exp_smul_mul_exp_neg_smul`, `linearCoordFlowMDE_left_inv`, `linearFlowPDE_evolution`,
  `isCoordFlow_ridgeFlowMatrix3D`, `liouvilleOp3D_comp_ridgeFlow`,
  `tensorRidgeSoln3D_isSolutionIBVP_and_flowPDE`, `liouvillePullback3DOp`,
  `ridgeLinearRecovery3D`, `ridgeLinearRecovery3D_unique_nonvacuity`,
  `ridgeLinearRecovery3D_gaussian_nonvacuity`: MDE (Eq. (35)), coupled
  PDE (Eq. (36)), pullback-invariant 3D Liouville ridge recovery,
  and unconditional non-vacuity witnesses.

## Source correspondence

- Eq. (25)--Eq. (26): `linearFlow`, `linearFlowGL`,
  `isCoordFlow_linearFlowGL`, `tensorRidgeAnsatz`
- Eq. (27): `linearTdvpCost`, `convexOn_linearTdvpCost`
- Proposition 2.2, Eq. (28),
  Eq. (32): `linearTdvpMatrix`, `linearTdvpRhs`,
  `isMinOn_linearTdvpCost_iff_scalar`, `isMinOn_linearTdvpCost_iff_matrix`,
  `linearTdvpSystem_of_eulerLagrange`
- Eq. (33): `linearTotalDerivCost`, `linearTotalDerivCost_eq_tangential_add_normal`,
  `linearTotalDerivMatrix`, `linearTotalDerivRhs`, `isMinOn_linearTotalDerivCost_iff_matrix`,
  `linearTotalDerivMatrix_posDef_iff_injective`, `eq_of_isMinOn_linearTotalDerivCost`
- Eq. (35)--Eq. (36), Sec. 3.1.2:
  `IsLinearCoordFlowMDE`, `expMatrixCurve_isLinearCoordFlowMDE`, `linearCoordFlowMDE_left_inv`,
  `linearFlowPDE_evolution`, `liouvillePullback3DOp`, `ridgeLinearRecovery3D`

## Formalization Notes

For a rank-1 single Gaussian IC (`gaussianProductIC`), $\bm A_2$ is singular; strict uniqueness
holds whenever `linearAdvOp` is injective ($\bm A_2 \succ 0$,
`ridgeLinearRecovery3D_unique_nonvacuity`).
-/

public section

open scoped Manifold InnerProductSpace Matrix Matrix.Norms.Operator MeasureTheory

namespace Papers.arxiv_2308_02659

/-! ### Linear Coordinate Flows and Time-Dependent Tensor Ridge Functions -/

section LinearFlowGeometry

/-- Linear coordinate flow $\bm y(\bm x, t) = \bm \Gamma(t)\bm x$ generated by a time-dependent
$d \times d$ matrix family $\bm \Gamma(t)$ (Eq. (25)). -/
noncomputable def linearFlow {d : ℕ} (Γ : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (z : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  (Γ t).toEuclideanLin z

/-- Linear coordinate flow $\bm y(\bm x, t) = \bm \Gamma(t)\bm x$ for an invertible curve
$\bm \Gamma(t) \in \mathrm{GL}_d(\mathbb{R})$ (Eq. (25)). -/
noncomputable def linearFlowGL {d : ℕ} (Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (z : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  ((Γ t : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z

/-- Inverse linear coordinate flow $\bm x(\bm y, t) = \bm \Gamma(t)^{-1}\bm y$ for
$\bm \Gamma(t) \in \mathrm{GL}_d(\mathbb{R})$. -/
noncomputable def linearFlowGLInv {d : ℕ} (Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (w : EuclidSpace d) (t : ℝ) : EuclidSpace d :=
  (((Γ t)⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w

theorem linearFlowGL_left_inv {d : ℕ} (Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (z : EuclidSpace d) (t : ℝ) :
    linearFlowGLInv Γ (linearFlowGL Γ z t) t = z := by
  ext i
  simp [linearFlowGL, linearFlowGLInv, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

theorem linearFlowGL_right_inv {d : ℕ} (Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (w : EuclidSpace d) (t : ℝ) :
    linearFlowGL Γ (linearFlowGLInv Γ w t) t = w := by
  ext i
  simp [linearFlowGL, linearFlowGLInv, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Each invertible matrix $g \in \mathrm{GL}_d(\mathbb{R})$ defines a global $C^1$
diffeomorphism $\bm x \mapsto g \bm x$ of $\mathbb{R}^d$. -/
noncomputable def linearDiffeomorph {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Diffeomorph 𝓘(ℝ, EuclidSpace d) 𝓘(ℝ, EuclidSpace d) (EuclidSpace d) (EuclidSpace d) 1 where
  toEquiv :=
    { toFun := fun z ↦ (g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z
      invFun := fun w ↦ ((g⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ).toEuclideanLin w
      left_inv := fun z ↦ by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec]
      right_inv := fun w ↦ by
        ext i
        simp [Matrix.toEuclideanLin, Matrix.mulVec_mulVec] }
  contMDiff_toFun :=
    ((g : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap.contDiff.of_le
      le_top).contMDiff
  contMDiff_invFun :=
    (((g⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
      Matrix (Fin d) (Fin d) ℝ).toEuclideanLin.toContinuousLinearMap.contDiff.of_le
      le_top).contMDiff

/-- A $C^1$ curve $\bm \Gamma : \mathbb{R} \to \mathrm{GL}_d(\mathbb{R})$ with
$\bm \Gamma(0) = \bm I_d$ induces a diffeomorphic coordinate flow `IsCoordFlow` on any spatial
domain $\Omega \subseteq \mathbb{R}^d$ and time horizon $T$. -/
theorem isCoordFlow_linearFlowGL {d : ℕ} (Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ)
    (Ω : Set (EuclidSpace d)) (T : ℝ)
    (h0 : Γ 0 = 1)
    (hforw : ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ linearFlowGL Γ p.1 p.2))
    (hinv : ContDiff ℝ 1 (fun p : EuclidSpace d × ℝ ↦ linearFlowGLInv Γ p.1 p.2)) :
    IsCoordFlow (linearFlowGL Γ) (linearFlowGLInv Γ) Ω T := by
  refine IsCoordFlow.ofDiffeomorph (fun t ↦ linearDiffeomorph (Γ t)) Ω T ?_ hforw hinv
  intro z
  change linearFlowGL Γ z 0 = z
  simp [linearFlowGL, h0]

/-- Time derivative of a linear coordinate flow: if $\dot{\bm \Gamma}(t) = d\bm \Gamma/dt$, then
$\dot{\bm y}(\bm z, t) = \dot{\bm \Gamma}(t)\bm z$. -/
theorem timeDerivFlow_linearFlow {d : ℕ} {Γ : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {Γdot : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hΓ : HasDerivAt Γ Γdot t) (z : EuclidSpace d) :
    timeDerivFlow (linearFlow Γ) z t = Γdot.toEuclideanLin z := by
  let evalZ : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] EuclidSpace d :=
    (LinearMap.applyₗ z).comp
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).toLinearMap
  have hd : HasDerivAt (fun s : ℝ ↦ (Γ s).toEuclideanLin z) (Γdot.toEuclideanLin z) t :=
    evalZ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hΓ
  rw [timeDerivFlow_def]
  exact hd.deriv

/-- Velocity in Eulerian coordinates: for $\bm y(\bm z, t) = \bm \Gamma(t)\bm z$ with
$\bm \Gamma(t) \in \mathrm{GL}_d(\mathbb{R})$ and
$\dot{\bm \Gamma}(t) = \bm \Sigma(t)\bm \Gamma(t)$,
we have $\dot{\bm y}(\bm z, t) = \bm \Sigma(t)\bm y(\bm z, t)$
(Eq. (25)--Eq. (36)). -/
theorem timeDerivFlow_linearFlowGL_eq_sigma {d : ℕ}
    {Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ} {S : Matrix (Fin d) (Fin d) ℝ} {t : ℝ}
    (hΓ : HasDerivAt (fun s ↦ (Γ s : Matrix (Fin d) (Fin d) ℝ))
      (S * (Γ t : Matrix (Fin d) (Fin d) ℝ)) t)
    (z : EuclidSpace d) :
    timeDerivFlow (linearFlowGL Γ) z t = S.toEuclideanLin (linearFlowGL Γ z t) := by
  have hd := timeDerivFlow_linearFlow hΓ z
  change timeDerivFlow (linearFlowGL Γ) z t =
    (S * (Γ t : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin z at hd
  rw [hd]
  ext i
  simp [linearFlowGL, Matrix.toEuclideanLin, Matrix.mulVec_mulVec]

/-- Time-dependent generalized tensor ridge function $v_{\bm r}(\bm \Gamma(t)\bm x, t)$
(Eq. (26)). -/
noncomputable def tensorRidgeAnsatz {d : ℕ} (v_r : EuclidSpace d → ℝ → ℝ)
    (Γ : ℝ → Matrix (Fin d) (Fin d) ℝ) (z : EuclidSpace d) (t : ℝ) : ℝ :=
  v_r (linearFlow Γ z t) t

/-- Chain rule for spatial gradients under a linear change of coordinates $\bm y = \bm A \bm z$:
$\nabla_{\bm z}(v(\bm A \bm z, t)) = \bm A^{\mathsf{T}} \nabla_{\bm y} v(\bm A \bm z, t)$. -/
theorem spatialGrad_linear_comp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {v : EuclidSpace d → ℝ → ℝ} {z : EuclidSpace d} {t : ℝ}
    (hv : DifferentiableAt ℝ (fun w ↦ v w t) (A.toEuclideanLin z)) :
    spatialGrad (fun z' s ↦ v (A.toEuclideanLin z') s) z t =
      A.transpose.toEuclideanLin (spatialGrad v (A.toEuclideanLin z) t) := by
  let LA : EuclidSpace d →L[ℝ] EuclidSpace d := A.toEuclideanLin.toContinuousLinearMap
  have hcomp : HasFDerivAt ((fun w ↦ v w t) ∘ LA)
      ((fderiv ℝ (fun w ↦ v w t) (LA z)).comp LA) z :=
    hv.hasFDerivAt.comp z LA.hasFDerivAt
  have hgrad : HasGradientAt (fun w ↦ v (A.toEuclideanLin w) t)
      (A.transpose.toEuclideanLin (spatialGrad v (A.toEuclideanLin z) t)) z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have heq : (InnerProductSpace.toDual ℝ (EuclidSpace d))
        (A.transpose.toEuclideanLin (spatialGrad v (A.toEuclideanLin z) t)) =
        (fderiv ℝ (fun w ↦ v w t) (LA z)).comp LA := by
      ext h
      rw [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, spatialGrad_def]
      have hadj : ⟪A.transpose.toEuclideanLin (gradient (fun w ↦ v w t) (A.toEuclideanLin z)),
          h⟫_ℝ =
          ⟪gradient (fun w ↦ v w t) (A.toEuclideanLin z), A.toEuclideanLin h⟫_ℝ := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hadj, ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
      rfl
    rw [heq]
    exact hcomp
  rw [spatialGrad_def]
  exact hgrad.gradient

end LinearFlowGeometry

/-! ### Linear TDVP Variational Problem and $d^2 \times d^2$ Linear System (Proposition 2.2) -/

section LinearTDVPSystem

variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
variable (gradVr : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
variable (hgrad_meas : MeasureTheory.AEStronglyMeasurable gradVr (MeasureTheory.volume.restrict Ω))
variable {M : ℝ} (hgrad_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖gradVr y‖ ≤ M)
variable {R : ℝ} (hdom_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖y‖ ≤ R)
variable (hfin : Fact (MeasureTheory.volume Ω < ⊤))

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Square-integrability of the linear-flow basis functions
$c_{ij}(\bm y) = \frac{\partial v_{\bm r}(\bm y, t)}{\partial y_i} y_j$
(Eq. (28)) on a bounded finite-measure domain $\Omega_y(t)$. -/
theorem memLp_linearBasis (i j : Fin d) :
    MeasureTheory.MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ gradVr y i * y j) 2
      (MeasureTheory.volume.restrict Ω) := by
  have hy_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) (MeasureTheory.volume.restrict Ω) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).aestronglyMeasurable
  have hy_mem : MeasureTheory.MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) 2
      (MeasureTheory.volume.restrict Ω) := by
    refine (MeasureTheory.memLp_const (1 : ℝ)).of_le_mul (c := |R|) hy_meas ?_
    refine hdom_bdd.mono fun y hy ↦ ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
    exact ((PiLp.norm_apply_le y j).trans hy).trans (le_abs_self R)
  have hcomp_meas : MeasureTheory.AEStronglyMeasurable (fun y ↦ gradVr y i)
      (MeasureTheory.volume.restrict Ω) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_aestronglyMeasurable hgrad_meas
  have hprod_meas : MeasureTheory.AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin d) ↦ gradVr y i * y j) (MeasureTheory.volume.restrict Ω) :=
    hcomp_meas.mul hy_meas
  refine hy_mem.of_le_mul (c := |M|) hprod_meas ?_
  refine hgrad_bdd.mono fun y hy ↦ ?_
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  have hi : |gradVr y i| ≤ |M| := ((PiLp.norm_apply_le (gradVr y) i).trans hy).trans (le_abs_self M)
  exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Basis element $c_{ij}(\bm y) = \frac{\partial v_{\bm r}(\bm y, t)}{\partial y_i} y_j \in
L^2(\Omega)$ spanning the linear-coordinate-flow advection subspace (Proposition 2.2). -/
noncomputable def linearBasisFunc (i j : Fin d) : L2Domain Ω :=
  (memLp_linearBasis Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j).toLp
    (fun y : EuclideanSpace ℝ (Fin d) ↦ gradVr y i * y j)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
theorem linearBasisFunc_ae (i j : Fin d) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j :
        EuclideanSpace ℝ (Fin d) → ℝ) y = gradVr y i * y j :=
  MeasureTheory.MemLp.coeFn_toLp
    (memLp_linearBasis Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Linear advection operator $\dot{\bm \Gamma} \mapsto (\dot{\bm \Gamma}\bm y) \cdot
\nabla_{\bm y} v_{\bm r} = \sum_{i,j=1}^d \dot{\Gamma}_{ij} c_{ij}$ mapping
$M_{d \times d}(\mathbb{R})$ linearly into $L^2(\Omega)$ (Eq. (27)). -/
noncomputable def linearAdvOp : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] L2Domain Ω where
  toFun S := ∑ i : Fin d, ∑ j : Fin d,
    S i j • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j
  map_add' S₁ S₂ := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c S := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

include hgrad_meas hgrad_bdd hdom_bdd hfin in
theorem linearAdvOp_single (i j : Fin d) :
    linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin (Matrix.single i j (1 : ℝ)) =
      linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j := by
  classical
  simp only [linearAdvOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Matrix.single]
    · intro q _ hqj
      simp [Matrix.single, hqj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro k _ hki
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    simp [Matrix.single, hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Almost-everywhere pointwise representation
$\mathrm{linearAdvOp}(\bm \Sigma)(\bm y) = \langle \bm \Sigma \bm y, \nabla_{\bm y} v_{\bm r}(\bm y)
\rangle_{\mathbb{R}^d}$ on $\Omega$. -/
theorem linearAdvOp_ae (S : Matrix (Fin d) (Fin d) ℝ) :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S :
        EuclideanSpace ℝ (Fin d) → ℝ) y =
        ⟪S.toEuclideanLin y, gradVr y⟫_ℝ := by
  have hall_i : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ∀ i : Fin d, ∀ j : Fin d,
      (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j :
        EuclideanSpace ℝ (Fin d) → ℝ) y = gradVr y i * y j :=
    MeasureTheory.ae_all_iff.mpr fun i ↦
      MeasureTheory.ae_all_iff.mpr fun j ↦
        linearBasisFunc_ae Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j
  have hsum : ∀ (s : Finset (Fin d)) (f : Fin d → L2Domain Ω),
      ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
        ((∑ i ∈ s, f i : L2Domain Ω) : EuclideanSpace ℝ (Fin d) → ℝ) y =
          ∑ i ∈ s, (f i : EuclideanSpace ℝ (Fin d) → ℝ) y := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro f
      simp only [Finset.sum_empty]
      filter_upwards [MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict Ω)] with y hy
      exact hy
    | insert a s ha ih =>
      intro f
      simp only [Finset.sum_insert ha]
      filter_upwards [MeasureTheory.Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih f] with y hadd hs
      rw [hadd, Pi.add_apply, hs]
  have houter := hsum Finset.univ (fun i ↦ ∑ j : Fin d,
    S i j • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j)
  have hinner : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ∀ i : Fin d,
      ((∑ j : Fin d, S i j • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j :
        L2Domain Ω) : EuclideanSpace ℝ (Fin d) → ℝ) y =
        ∑ j : Fin d, S i j * (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j :
          EuclideanSpace ℝ (Fin d) → ℝ) y := by
    refine MeasureTheory.ae_all_iff.mpr fun i ↦ ?_
    filter_upwards [hsum Finset.univ (fun j ↦
        S i j • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j),
      MeasureTheory.ae_all_iff.mpr fun j ↦ MeasureTheory.Lp.coeFn_smul (S i j)
        (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j)] with y hs hsm
    rw [hs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj := hsm j
    simp only [Pi.smul_apply, smul_eq_mul] at hj
    exact hj
  filter_upwards [hall_i, houter, hinner] with y hbas ho hi
  change ((∑ i : Fin d, ∑ j : Fin d,
    S i j • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j :
    L2Domain Ω) : EuclideanSpace ℝ (Fin d) → ℝ) y = _
  rw [ho]
  simp_rw [hi, hbas]
  have hinner_eq : ⟪S.toEuclideanLin y, gradVr y⟫_ℝ =
      ∑ i : Fin d, (∑ j : Fin d, S i j * y j) * gradVr y i := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hrow : (S.toEuclideanLin y) i = ∑ j : Fin d, S i j * y j := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [hrow, mul_comm]
  rw [hinner_eq]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Linear TDVP cost functional $C(\dot{\bm \Gamma}\bm y)$ on $M_{d \times d}(\mathbb{R})$
(Eq. (27)). -/
noncomputable def linearTdvpCost (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  tdvpCost T G_y (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin) S

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Convexity of the linear-coordinate-flow TDVP objective $C(\dot{\bm \Gamma}\bm y)$ on
$M_{d \times d}(\mathbb{R})$ (Eq. (27), Proposition 2.2). -/
theorem convexOn_linearTdvpCost (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) :
    ConvexOn ℝ Set.univ
      (linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y) :=
  convexOn_tdvpCost T G_y (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Entrywise partial derivative
$\frac{\partial C(\dot{\bm \Gamma}\bm y)}{\partial \dot{\Gamma}_{ij}}$
computed in the proof of Proposition 2.2 (lines 753--762). -/
theorem hasDerivAt_linearTdvpCost_single (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    HasDerivAt (fun ε : ℝ ↦
        linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y
          (S + ε • Matrix.single i j (1 : ℝ)))
      (-2 * ⟪normalProj T (G_y -
          linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S),
        linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j⟫_ℝ) 0 := by
  have hd := hasDerivAt_tdvpCost T G_y
    (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin) S (Matrix.single i j (1 : ℝ))
  rwa [linearAdvOp_single] at hd

/-- Vectorization $\mathrm{vec}(\bm \Sigma) \in \mathbb{R}^{d^2}$ indexing matrix entries by
pairs `(i, j) : Fin d × Fin d` (Eq. (28)). -/
def vecMatrix {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) : Fin d × Fin d → ℝ :=
  fun p ↦ S p.1 p.2

@[simp]
theorem vecMatrix_apply {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (p : Fin d × Fin d) :
    vecMatrix S p = S p.1 p.2 := by
  rfl

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- The $d^2 \times d^2$ system matrix $\bm A$ in Eq. (28) with entries
$$A_{(i,j),(k,p)} = \int_{\Omega_y} \mathcal{P}_N(v_{\bm r})[c_{kp}]\,c_{ij}\,d\bm y
= \langle \mathcal{P}_N c_{kp}, c_{ij} \rangle_{L^2(\Omega_y)}.$$ -/
noncomputable def linearTdvpMatrix (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q : Fin d × Fin d ↦
    ⟪normalProj T (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin q.1 q.2),
      linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2⟫_ℝ

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- The $d^2$-dimensional right-hand side vector $\bm b$ in Eq. (28) with
entries
$$b_{(i,j)} = \int_{\Omega_y} \mathcal{P}_N(v_{\bm r})[G_{\bm y}(v_{\bm r})]\,c_{ij}\,d\bm y
= \langle \mathcal{P}_N G_{\bm y}, c_{ij} \rangle_{L^2(\Omega_y)}.$$ -/
noncomputable def linearTdvpRhs (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (G_y : L2Domain Ω) : Fin d × Fin d → ℝ :=
  fun p : Fin d × Fin d ↦
    ⟪normalProj T G_y,
      linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2⟫_ℝ

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Symmetry of the $d^2 \times d^2$ matrix $\bm A$ in Proposition 2.2
(Eq. (28), lines 720 and 808). -/
theorem linearTdvpMatrix_isSymm (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection] :
    (linearTdvpMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, linearTdvpMatrix, Matrix.of_apply]
  rw [inner_normalProj_left_eq_right, real_inner_comm]

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Positive semidefiniteness $\bm \xi^{\mathsf{T}} \bm A \bm \xi =
\|\mathcal{P}_N(\sum_{k,p} \xi_{(k,p)} c_{kp})\|_{L^2(\Omega)}^2 \ge 0$ of $\bm A$. -/
theorem linearTdvpMatrix_quadForm_nonneg (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (ξ : Fin d × Fin d → ℝ) :
    0 ≤ dotProduct ξ
      ((linearTdvpMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T).mulVec ξ) := by
  set w : L2Domain Ω := ∑ q : Fin d × Fin d,
    ξ q • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin q.1 q.2
  have hid : dotProduct ξ
      ((linearTdvpMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T).mulVec ξ) =
      ‖normalProj T w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [dotProduct, Matrix.mulVec, linearTdvpMatrix, Matrix.of_apply, w,
      map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [inner_normalProj_left_eq_right, normalProj_idem]
    ring
  rw [hid]
  exact sq_nonneg _

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- **Proposition 2.2 (Scalar normal equations, Eq. (32))**:
$\bm \Sigma \in M_{d \times d}(\mathbb{R})$ minimizes the linear TDVP cost Eq. (27) if
and only if for all $i, j \in \{1, \dots, d\}$,
$$\sum_{k,p=1}^d \Sigma_{kp} \int_{\Omega} \mathcal{P}_N[c_{kp}]\,c_{ij}\,d\bm y
= \int_{\Omega} \mathcal{P}_N[G_{\bm y}]\,c_{ij}\,d\bm y.$$ -/
theorem isMinOn_linearTdvpCost_iff_scalar (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMinOn (linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y) Set.univ S ↔
      ∀ i j : Fin d,
        ∑ k : Fin d, ∑ p : Fin d, S k p *
          ⟪normalProj T (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin k p),
            linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j⟫_ℝ =
          ⟪normalProj T G_y,
            linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j⟫_ℝ := by
  set adv := linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
  set c := linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
  unfold linearTdvpCost
  rw [isMinOn_tdvpCost_iff]
  constructor
  · intro horth i j
    have hij := horth (Matrix.single i j (1 : ℝ))
    rw [linearAdvOp_single] at hij
    have hexpand : ⟪normalProj T (G_y - adv S), c i j⟫_ℝ =
        ⟪normalProj T G_y, c i j⟫_ℝ -
          ∑ k : Fin d, ∑ p : Fin d, S k p * ⟪normalProj T (c k p), c i j⟫_ℝ := by
      have hadv_eq : adv S = ∑ k : Fin d, ∑ p : Fin d, S k p • c k p := rfl
      rw [map_sub, inner_sub_left, hadv_eq, map_sum, sum_inner]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_sum, sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_smul, inner_smul_left, RCLike.conj_to_real]
    linarith
  · intro hsys η
    have hη_eq : adv η = ∑ i : Fin d, ∑ j : Fin d, η i j • c i j := rfl
    rw [hη_eq, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right]
    have hsub : ⟪normalProj T (G_y - adv S), c i j⟫_ℝ = 0 := by
      have hadv_eq : adv S = ∑ k : Fin d, ∑ p : Fin d, S k p • c k p := rfl
      rw [map_sub, inner_sub_left, hadv_eq, map_sum, sum_inner]
      have hsum_eq : ∑ k : Fin d, ⟪normalProj T (∑ p : Fin d, S k p • c k p), c i j⟫_ℝ =
          ∑ k : Fin d, ∑ p : Fin d, S k p * ⟪normalProj T (c k p), c i j⟫_ℝ := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_sum, sum_inner]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [map_smul, inner_smul_left, RCLike.conj_to_real]
      rw [hsum_eq]
      linarith [hsys i j]
    rw [hsub, mul_zero]

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- **Proposition 2.2 (Vectorized $d^2 \times d^2$ linear system, Eq. (28))**:
$\bm \Sigma \in M_{d \times d}(\mathbb{R})$ solves the linear TDVP problem Eq. (27) if
and only if $\bm A\,\mathrm{vec}(\bm \Sigma) = \bm b$. -/
theorem isMinOn_linearTdvpCost_iff_matrix (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMinOn (linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y) Set.univ S ↔
      (linearTdvpMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T).mulVec (vecMatrix S) =
        linearTdvpRhs Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y := by
  rw [isMinOn_linearTdvpCost_iff_scalar, funext_iff, Prod.forall]
  refine forall₂_congr fun i j ↦ ?_
  simp only [Matrix.mulVec, dotProduct, linearTdvpMatrix, Matrix.of_apply, vecMatrix_apply,
    linearTdvpRhs, Fintype.sum_prod_type]
  refine Iff.of_eq (congrArg (· = _) ?_)
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  ring

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Alternative derivation (Section 2.2.1, lines 799--803): testing the pointwise Euler--Lagrange
equations Eq. (21) (`tdvp_eulerLagrange_scalar`) against the linear coordinate $y_j$
and integrating over $\Omega_y$ directly yields Eq. (32). -/
theorem linearTdvpSystem_of_eulerLagrange (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ)
    (hEL : ∀ i : Fin d, ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω),
      (normalProj T (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S) :
        EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i =
        (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i)
    (i j : Fin d) :
    ∑ k : Fin d, ∑ p : Fin d, S k p *
      ⟪normalProj T (linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin k p),
        linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j⟫_ℝ =
      ⟪normalProj T G_y,
        linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j⟫_ℝ := by
  set μ := MeasureTheory.volume.restrict Ω
  set adv := linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
  set c := linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
  have hae_mul :
      (fun y : EuclideanSpace ℝ (Fin d) ↦
        (normalProj T (adv S) : EuclideanSpace ℝ (Fin d) → ℝ) y * (c i j :
          EuclideanSpace ℝ (Fin d) → ℝ) y) =ᵐ[μ]
      fun y : EuclideanSpace ℝ (Fin d) ↦
        (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * (c i j :
          EuclideanSpace ℝ (Fin d) → ℝ) y := by
    filter_upwards [hEL i,
      linearBasisFunc_ae Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin i j] with y h1 h2
    rw [h2]
    calc (normalProj T (adv S) : EuclideanSpace ℝ (Fin d) → ℝ) y * (gradVr y i * y j)
      _ = ((normalProj T (adv S) : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) * y j := by ring
      _ = ((normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * gradVr y i) * y j := by rw [h1]
      _ = (normalProj T G_y : EuclideanSpace ℝ (Fin d) → ℝ) y * (gradVr y i * y j) := by ring
  have hinner_eq : ⟪normalProj T (adv S), c i j⟫_ℝ = ⟪normalProj T G_y, c i j⟫_ℝ := by
    rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hae_mul] with y hy
    simpa [RCLike.inner_apply] using hy
  have hadv_eq : adv S = ∑ k : Fin d, ∑ p : Fin d, S k p • c k p := rfl
  rw [hadv_eq, map_sum, sum_inner] at hinner_eq
  rw [← hinner_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]

/-! ### Alternative Total-Time-Derivative Functional $C_2$ (Eq. (33)) -/

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Alternative linear-coordinate-flow cost functional (Eq. (33), lines 834--844)
$$C_2(\dot{\bm \Gamma}\bm y) = \left\| Q_{\bm y}(v_{\bm r}, \dot{\bm \Gamma}\bm y)
\right\|_{L^2(\Omega_y)}^2 = \left\| G_{\bm y}(v_{\bm r}) -
\mathrm{linearAdvOp}(\dot{\bm \Gamma}) \right\|_{L^2(\Omega_y)}^2.$$ -/
noncomputable def linearTotalDerivCost (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ‖G_y - linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S‖ ^ 2

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Orthogonal decomposition of $C_2(\dot{\bm \Gamma}\bm y)$ into tangential and normal parts
(Eq. (33), third equality):
$$C_2(\dot{\bm \Gamma}\bm y) = \|\mathcal{P}_T Q_{\bm y}\|^2 + \|\mathcal{P}_N Q_{\bm y}\|^2.$$ -/
theorem linearTotalDerivCost_eq_tangential_add_normal (T : Submodule ℝ (L2Domain Ω))
    [T.HasOrthogonalProjection] (G_y : L2Domain Ω) (S : Matrix (Fin d) (Fin d) ℝ) :
    linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y S =
      ‖tangentProj T (G_y - linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S)‖ ^ 2 +
        linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y S := by
  rw [linearTotalDerivCost, linearTdvpCost, tdvpCost_def]
  exact norm_sq_eq_tangentProj_add_normalProj T _

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Gram matrix $\bm A_2$ for the alternative functional $C_2$ (Eq. (28) with
Eq. (33), line 860):
$(A_2)_{(i,j),(k,p)} = \int_{\Omega_y} c_{kp}(\bm y) c_{ij}(\bm y)\,d\bm y$. -/
noncomputable def linearTotalDerivMatrix :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  Matrix.of fun p q : Fin d × Fin d ↦
    ⟪linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin q.1 q.2,
      linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2⟫_ℝ

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Right-hand side vector $\bm b_2$ for $C_2$ (line 861):
$(b_2)_{(i,j)} = \int_{\Omega_y} G_{\bm y}(v_{\bm r})(\bm y) c_{ij}(\bm y)\,d\bm y$. -/
noncomputable def linearTotalDerivRhs (G_y : L2Domain Ω) : Fin d × Fin d → ℝ :=
  fun p : Fin d × Fin d ↦
    ⟪G_y, linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2⟫_ℝ

include hgrad_meas hgrad_bdd hdom_bdd hfin in
theorem linearTotalDerivMatrix_isSymm :
    (linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).IsSymm := by
  ext p q
  simp only [Matrix.transpose_apply, linearTotalDerivMatrix, Matrix.of_apply, real_inner_comm]

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Optimality characterization for $C_2$ (Eq. (33), lines 854--863):
$\bm \Sigma$ minimizes $C_2$ over $M_{d \times d}(\mathbb{R})$ iff
$\bm A_2\,\mathrm{vec}(\bm \Sigma) = \bm b_2$. -/
theorem isMinOn_linearTotalDerivCost_iff_matrix (G_y : L2Domain Ω)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y) Set.univ S ↔
      (linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).mulVec (vecMatrix S) =
        linearTotalDerivRhs Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y := by
  have hbot_proj : ∀ w : L2Domain Ω, normalProj (⊥ : Submodule ℝ (L2Domain Ω)) w = w := by
    intro w
    rw [normalProj_def]
    exact Submodule.starProjection_eq_self_iff.mpr
      (by rw [Submodule.bot_orthogonal_eq_top]; exact Submodule.mem_top)
  have hcost_eq : linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y =
      linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin ⊥ G_y := by
    ext M'
    simp only [linearTotalDerivCost, linearTdvpCost, tdvpCost_def, hbot_proj]
  have hmat_eq : linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin =
      linearTdvpMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin ⊥ := by
    ext p q
    simp only [linearTotalDerivMatrix, linearTdvpMatrix, Matrix.of_apply, hbot_proj]
  have hrhs_eq : linearTotalDerivRhs Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y =
      linearTdvpRhs Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin ⊥ G_y := by
    ext p
    simp only [linearTotalDerivRhs, linearTdvpRhs, hbot_proj]
  rw [hcost_eq, hmat_eq, hrhs_eq]
  exact isMinOn_linearTdvpCost_iff_matrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin ⊥ G_y S

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Quadratic form of the $C_2$ Gram matrix $\bm A_2$:
$\bm \xi^{\mathsf{T}} \bm A_2 \bm \xi =
\|\mathrm{linearAdvOp}(\bm M_\xi)\|_{L^2(\Omega)}^2 \ge 0$. -/
theorem linearTotalDerivMatrix_quadForm_eq (ξ : Fin d × Fin d → ℝ) :
    dotProduct ξ
      ((linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).mulVec ξ) =
      ‖linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
        (Matrix.of fun i j ↦ ξ (i, j))‖ ^ 2 := by
  let M_ξ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ξ (i, j)
  set c := linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
  have hadv : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin M_ξ =
      ∑ p : Fin d × Fin d, ξ p • c p.1 p.2 := by
    change (∑ i : Fin d, ∑ j : Fin d, M_ξ i j • c i j) = _
    rw [Fintype.sum_prod_type]
    rfl
  calc dotProduct ξ
        ((linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).mulVec ξ)
    _ = ∑ p : Fin d × Fin d, ξ p *
          ∑ q : Fin d × Fin d, ⟪c q.1 q.2, c p.1 p.2⟫_ℝ * ξ q := by
        simp only [dotProduct, Matrix.mulVec, linearTotalDerivMatrix, Matrix.of_apply]
        rfl
    _ = ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          ⟪ξ p • c p.1 p.2, ξ q • c q.1 q.2⟫_ℝ := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_comm]
        ring
    _ = ⟪∑ p : Fin d × Fin d, ξ p • c p.1 p.2,
          ∑ q : Fin d × Fin d, ξ q • c q.1 q.2⟫_ℝ := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [inner_sum]
    _ = ‖linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin M_ξ‖ ^ 2 := by
        rw [← hadv, real_inner_self_eq_norm_sq]

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Positive semidefiniteness of $\bm A_2$. -/
theorem linearTotalDerivMatrix_quadForm_nonneg (ξ : Fin d × Fin d → ℝ) :
    0 ≤ dotProduct ξ
      ((linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).mulVec ξ) := by
  rw [linearTotalDerivMatrix_quadForm_eq]
  exact sq_nonneg _

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- `linearAdvOp` is injective if and only if the $d^2$ basis functions $c_{ij}(\bm y)$ are
linearly independent in $L^2(\Omega)$. -/
theorem linearAdvOp_injective_iff_linearIndependent :
    Function.Injective (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin) ↔
      LinearIndependent ℝ (fun p : Fin d × Fin d ↦
        linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2) := by
  rw [injective_iff_map_eq_zero, Fintype.linearIndependent_iff]
  constructor
  · intro hinj g hg
    let S : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ g (i, j)
    have hS : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S = 0 := by
      have hS_def : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S =
          ∑ p : Fin d × Fin d,
            S p.1 p.2 • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2 :=
        (Fintype.sum_prod_type fun p : Fin d × Fin d ↦
          S p.1 p.2 • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2).symm
      rw [hS_def]
      exact hg
    have hzero : S = 0 := hinj S hS
    intro p
    exact congrFun (congrFun hzero p.1) p.2
  · intro hli S hS
    have hS_def : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin S =
        ∑ p : Fin d × Fin d,
          S p.1 p.2 • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2 :=
      (Fintype.sum_prod_type fun p : Fin d × Fin d ↦
        S p.1 p.2 • linearBasisFunc Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin p.1 p.2).symm
    rw [hS_def] at hS
    have hzero := hli (fun p ↦ S p.1 p.2) hS
    ext i j
    exact hzero (i, j)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- The $d^2 \times d^2$ Gram matrix $\bm A_2$ is positive definite if and only if `linearAdvOp`
is injective (equivalently, $\{c_{ij}\}$ are linearly independent in $L^2(\Omega)$). -/
theorem linearTotalDerivMatrix_posDef_iff_injective :
    (linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).PosDef ↔
      Function.Injective (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin) := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · intro ⟨_, hpos⟩
    rw [injective_iff_map_eq_zero]
    intro S hS
    by_contra hne
    let ξ : Fin d × Fin d → ℝ := vecMatrix S
    have hξ : ξ ≠ 0 := by
      intro h0
      apply hne
      ext i j
      exact congrFun h0 (i, j)
    have hlt := hpos hξ
    simp only [star_trivial] at hlt
    rw [linearTotalDerivMatrix_quadForm_eq] at hlt
    have hmat_eq : (Matrix.of fun i j ↦ ξ (i, j)) = S := by
      ext i j
      rfl
    rw [hmat_eq, hS, norm_zero, sq, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  · intro hinj
    refine ⟨linearTotalDerivMatrix_isSymm Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin,
      fun {ξ} hξ ↦ ?_⟩
    simp only [star_trivial]
    rw [linearTotalDerivMatrix_quadForm_eq]
    have hne : (Matrix.of fun i j ↦ ξ (i, j)) ≠ 0 := by
      intro h0
      apply hξ
      ext ⟨i, j⟩
      exact congrFun (congrFun h0 i) j
    have hadv_ne : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
        (Matrix.of fun i j ↦ ξ (i, j)) ≠ 0 := by
      intro h0
      apply hne
      exact hinj (h0.trans (map_zero _).symm)
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hadv_ne)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Uniqueness of the $C_2$ minimizer (Eq. (33)): whenever `linearAdvOp` is
injective (equivalently $\bm A_2 \succ 0$), any two global minimizers of `linearTotalDerivCost`
are equal. -/
theorem eq_of_isMinOn_linearTotalDerivCost
    (hinj : Function.Injective (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin))
    {G_y : L2Domain Ω} {S₁ S₂ : Matrix (Fin d) (Fin d) ℝ}
    (h₁ : IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y)
      Set.univ S₁)
    (h₂ : IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y)
      Set.univ S₂) :
    S₁ = S₂ := by
  have hm₁ := (isMinOn_linearTotalDerivCost_iff_matrix Ω gradVr hgrad_meas hgrad_bdd
    hdom_bdd hfin G_y S₁).mp h₁
  have hm₂ := (isMinOn_linearTotalDerivCost_iff_matrix Ω gradVr hgrad_meas hgrad_bdd
    hdom_bdd hfin G_y S₂).mp h₂
  have hdiff : (linearTotalDerivMatrix Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin).mulVec
      (vecMatrix (S₁ - S₂)) = 0 := by
    have hvec : vecMatrix (S₁ - S₂) = vecMatrix S₁ - vecMatrix S₂ := rfl
    rw [hvec, Matrix.mulVec_sub, hm₁, hm₂, sub_self]
  have hnorm : ‖linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin (S₁ - S₂)‖ ^ 2 = 0 := by
    have hq := linearTotalDerivMatrix_quadForm_eq Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin
      (vecMatrix (S₁ - S₂))
    have hmat_eq : (Matrix.of fun i j ↦ vecMatrix (S₁ - S₂) (i, j)) = S₁ - S₂ := by
      ext i j
      rfl
    rw [hmat_eq, hdiff, dotProduct_zero] at hq
    exact hq.symm
  have hadv : linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin (S₁ - S₂) = 0 := by
    rw [sq_eq_zero_iff, norm_eq_zero] at hnorm
    exact hnorm
  exact sub_eq_zero.mp (hinj (hadv.trans (map_zero _).symm))

end LinearTDVPSystem

/-! ### Matrix Differential Equation (Eq. (35)) and Coupled Linear-Flow PDE -/

section MatrixDifferentialEquation

/-- Matrix differential equation Eq. (35) governing the linear coordinate
transformation $\bm \Gamma(t)$:
$$\frac{d\bm \Gamma(t)}{dt} = \bm \Sigma(t)\bm \Gamma(t), \qquad \bm \Gamma(0) = \bm I_d.$$ -/
def IsLinearCoordFlowMDE {d : ℕ} (S : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (Γ : ℝ → Matrix (Fin d) (Fin d) ℝ) (T : ℝ) : Prop :=
  (∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Γ (S t * Γ t) t) ∧ Γ 0 = 1

/-- Left-multiplication form of the derivative of $t \mapsto e^{t \bm S}$. -/
theorem hasDerivAt_exp_smul_const_left {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • S)) (S * NormedSpace.exp (t • S)) t := by
  have hd : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • S))
      (NormedSpace.exp (t • S) * S) t :=
    hasDerivAt_exp_smul_const S t
  have hcomm : NormedSpace.exp (t • S) * S = S * NormedSpace.exp (t • S) :=
    ((Commute.refl S).smul_left t).exp_left.eq
  rwa [hcomm] at hd

/-- For a constant generator $\bm \Sigma$, the matrix exponential $\bm \Gamma(t) = e^{t \bm \Sigma}$
solves Eq. (35) on $[0, T]$ for every $T \in \mathbb{R}$. -/
theorem expMatrixCurve_isLinearCoordFlowMDE {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    IsLinearCoordFlowMDE (fun _ ↦ S) (fun t ↦ NormedSpace.exp (t • S)) T :=
  ⟨fun t _ ↦ hasDerivAt_exp_smul_const_left S t, by simp [NormedSpace.exp_zero]⟩

/-- Conjugation / pullback invariance of a constant matrix generator under its exponential flow:
$e^{t \bm B} \bm B e^{-t \bm B} = \bm B$ for all $t \in \mathbb{R}$. -/
theorem exp_smul_mul_exp_neg_smul {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    NormedSpace.exp (t • B) * B * NormedSpace.exp (-(t • B)) = B := by
  have hcomm : NormedSpace.exp (t • B) * B = B * NormedSpace.exp (t • B) :=
    ((Commute.refl B).smul_left t).exp_left.eq
  rw [hcomm, Matrix.mul_assoc, Matrix.exp_mul_exp_neg, Matrix.mul_one]

/-- Fundamental-matrix inverse conservation for Eq. (35): if
$\dot{\bm \Gamma}(t) = \bm \Sigma(t)\bm \Gamma(t)$ and
$\dot{\bm \Psi}(t) = -\bm \Psi(t)\bm \Sigma(t)$
on $[0, T]$ with $\bm \Gamma(0) = \bm \Psi(0) = \bm I_d$, then $\bm \Psi(t)\bm \Gamma(t) = \bm I_d$
for all $t \in [0, T]$. -/
theorem linearCoordFlowMDE_left_inv {d : ℕ} {S Γ Ψ : ℝ → Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    (hΓ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Γ (S t * Γ t) t)
    (hΨ : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt Ψ (-(Ψ t * S t)) t)
    (hΓ0 : Γ 0 = 1) (hΨ0 : Ψ 0 = 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    Ψ t * Γ t = 1 := by
  have hderiv_zero : ∀ s ∈ Set.Icc (0 : ℝ) T, HasDerivAt (fun r ↦ Ψ r * Γ r) 0 s := by
    intro s hs
    have hd := (hΨ s hs).mul (hΓ s hs)
    have hzero : -(Ψ s * S s) * Γ s + Ψ s * (S s * Γ s) = 0 := by
      simp [Matrix.mul_assoc]
    rwa [hzero] at hd
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hle : ‖Ψ t * Γ t - Ψ 0 * Γ 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun s hs ↦ (hderiv_zero s hs).differentiableAt)
      (fun s hs ↦ by rw [(hderiv_zero s hs).deriv, norm_zero]) h0_mem ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  calc Ψ t * Γ t = Ψ 0 * Γ 0 := hle
    _ = 1 * 1 := by rw [hΨ0, hΓ0]
    _ = 1 := mul_one 1

/-- Coupled PDE evolution along a linear coordinate flow (Eq. (36)):
if $u(\bm z, t) = v(\bm \Gamma(t)\bm z, t)$ solves Eq. (1) and $\bm \Gamma(t) \in
\mathrm{GL}_d(\mathbb{R})$ solves Eq. (35) with generator $\bm \Sigma(t)$, then
$v$ satisfies
$$\frac{\partial v(\bm w, t)}{\partial t} = G_{\bm y}(v)(\bm w, t) -
(\bm \Sigma(t)\bm w) \cdot \nabla_{\bm w} v(\bm w, t)$$
for all $\bm w \in \Omega_y(t)$ and $t \in [0, T]$. -/
theorem linearFlowPDE_evolution {d : ℕ}
    {G_x G_y : (EuclidSpace d → ℝ → ℝ) → EuclidSpace d → ℝ → ℝ}
    {u v : EuclidSpace d → ℝ → ℝ}
    {Γ : ℝ → Matrix.GeneralLinearGroup (Fin d) ℝ}
    {S : ℝ → Matrix (Fin d) (Fin d) ℝ}
    {u₀ : EuclidSpace d → ℝ} {Ω : Set (EuclidSpace d)} {T : ℝ}
    (hflow : IsCoordFlow (linearFlowGL Γ) (linearFlowGLInv Γ) Ω T)
    (hMDE : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (Γ s : Matrix (Fin d) (Fin d) ℝ))
        (S t * (Γ t : Matrix (Fin d) (Fin d) ℝ)) t)
    (huv : ∀ z ∈ Ω, ∀ s, u z s = v (linearFlowGL Γ z s) s)
    (hu_sol : IsSolutionIBVP G_x u₀ Ω T u)
    (hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      G_y v (linearFlowGL Γ z t) t = G_x u z t)
    (hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun p : EuclidSpace d × ℝ ↦ v p.1 p.2) (linearFlowGL Γ z t, t)) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ w ∈ flowDomain (linearFlowGL Γ) Ω t,
      timeDerivScalar v w t =
        G_y v w t - ⟪(S t).toEuclideanLin w, spatialGrad v w t⟫_ℝ := by
  have hsol_flow := (isSolutionIBVP_iff_isSolutionFlowPDE hflow huv hG_equiv hv_diff).mp hu_sol
  intro t ht w hw
  have hp := (isSolutionFlowPDE_iff.mp hsol_flow).1 t ht w hw
  rw [coordFlowOperator_def] at hp
  rcases mem_flowDomain_iff.mp hw with ⟨z, hz, rfl⟩
  have hinv : linearFlowGLInv Γ (linearFlowGL Γ z t) t = z :=
    hflow.left_inv hz ht
  rw [hinv, timeDerivFlow_linearFlowGL_eq_sigma (hMDE t ht) z] at hp
  exact hp

/-! ### Exact Linear-Coordinate-Flow Recovery on the 3D Liouville Ridge Benchmark -/

private theorem coe_ridgeFlowMatrix3D_inv (t : ℝ) :
    (((ridgeFlowMatrix3D t)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) = NormedSpace.exp (-(t • driftMatrix3D)) := by
  have h1 : (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (-(t • driftMatrix3D)) = 1 := by
    rw [coe_ridgeFlowMatrix3D]; exact Matrix.exp_mul_exp_neg (t • driftMatrix3D)
  have h2 : (((ridgeFlowMatrix3D t)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ) * (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ) = 1 :=
    (ridgeFlowMatrix3D t).inv_mul
  calc _ = _ * 1 := (Matrix.mul_one _).symm
    _ = (_ * (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)) *
          NormedSpace.exp (-(t • driftMatrix3D)) := by rw [← h1, Matrix.mul_assoc]
    _ = NormedSpace.exp (-(t • driftMatrix3D)) := by rw [h2, Matrix.one_mul]

/-- Pullback invariance along the 3D ridge coordinate flow $\bm \Gamma(t) = e^{t \bm B}$
(`ridgeFlowMatrix3D`): $e^{t \bm B} \bm B e^{-t \bm B} = \bm B$. -/
theorem ridgeFlowMatrix3D_conj_driftMatrix3D (t : ℝ) :
    (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ) * driftMatrix3D *
      (((ridgeFlowMatrix3D t)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ) = driftMatrix3D := by
  rw [coe_ridgeFlowMatrix3D, coe_ridgeFlowMatrix3D_inv]
  exact exp_smul_mul_exp_neg_smul driftMatrix3D t

private theorem contDiff_linearFlow_exp (B : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    ContDiff ℝ 1 (fun p : EuclidSpace 3 × ℝ ↦
      (NormedSpace.exp ((c * p.2) • B)).toEuclideanLin p.1) := by
  let toCLM : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] (EuclidSpace 3 →L[ℝ] EuclidSpace 3) :=
    { toFun := fun A ↦ A.toEuclideanLin.toContinuousLinearMap
      map_add' := fun A₁ A₂ ↦ by
        ext x i
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      map_smul' := fun r A ↦ by
        ext x i
        simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Finset.mul_sum] }
  have hexp_cd : ContDiff ℝ ⊤
      (fun p : EuclidSpace 3 × ℝ ↦ NormedSpace.exp ((c * p.2) • B)) := by
    have hsmul : ContDiff ℝ ⊤ (fun p : EuclidSpace 3 × ℝ ↦ (c * p.2) • B) :=
      (contDiff_const.mul contDiff_snd).smul contDiff_const
    have hexp : ContDiff ℝ ⊤
        (NormedSpace.exp : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ) :=
      contDiff_iff_contDiffAt.mpr fun A ↦ (NormedSpace.exp_analytic A).contDiffAt
    exact hexp.comp hsmul
  have hclm : ContDiff ℝ ⊤ (fun p : EuclidSpace 3 × ℝ ↦
      toCLM.toContinuousLinearMap (NormedSpace.exp ((c * p.2) • B))) :=
    toCLM.toContinuousLinearMap.contDiff.comp hexp_cd
  exact (hclm.clm_apply contDiff_fst).of_le (by simp)

/-- The 3D ridge matrix exponential flow $\bm \Gamma(t) = e^{t \bm B}$ (`ridgeFlowMatrix3D`)
induces a smooth diffeomorphic linear coordinate flow `IsCoordFlow` on any $\Omega \subseteq
\mathbb{R}^3$ and time horizon $T$. -/
theorem isCoordFlow_ridgeFlowMatrix3D (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    IsCoordFlow (linearFlowGL ridgeFlowMatrix3D) (linearFlowGLInv ridgeFlowMatrix3D) Ω T := by
  refine isCoordFlow_linearFlowGL ridgeFlowMatrix3D Ω T ?_ ?_ ?_
  · ext i j
    rw [coe_ridgeFlowMatrix3D, zero_smul, NormedSpace.exp_zero]
    rfl
  · simpa [linearFlowGL, coe_ridgeFlowMatrix3D, one_mul] using
      contDiff_linearFlow_exp driftMatrix3D 1
  · have hneg : (fun p : EuclidSpace 3 × ℝ ↦
        linearFlowGLInv ridgeFlowMatrix3D p.1 p.2) =
        fun p : EuclidSpace 3 × ℝ ↦
          (NormedSpace.exp (((-1 : ℝ) * p.2) • driftMatrix3D)).toEuclideanLin p.1 := by
      funext p
      change (((ridgeFlowMatrix3D p.2)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
        Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin p.1 = _
      rw [coe_ridgeFlowMatrix3D_inv, neg_one_mul, neg_smul]
    rw [hneg]
    exact contDiff_linearFlow_exp driftMatrix3D (-1)

/-- Pointwise pullback invariance of the 3D Liouville advection operator along $\bm \Gamma(t) =
e^{t \bm B}$:
$$\langle \bm B(e^{-t\bm B}\bm y), (e^{t\bm B})^{\mathsf{T}} \bm g \rangle_{\mathbb{R}^3}
= \langle \bm B \bm y, \bm g \rangle_{\mathbb{R}^3}.$$ -/
theorem liouville3D_pullback_pointwise (t : ℝ) (y g : EuclideanSpace ℝ (Fin 3)) :
    ⟪driftField3D (linearFlowGLInv ridgeFlowMatrix3D y t),
        (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.toEuclideanLin g⟫_ℝ =
      ⟪driftField3D y, g⟫_ℝ := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)
  let Ginv : Matrix (Fin 3) (Fin 3) ℝ :=
    (((ridgeFlowMatrix3D t)⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) :
      Matrix (Fin 3) (Fin 3) ℝ)
  have hadj : ∀ u : EuclideanSpace ℝ (Fin 3),
      ⟪u, Gᵀ.toEuclideanLin g⟫_ℝ = ⟪G.toEuclideanLin u, g⟫_ℝ := by
    intro u
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hadj]
  have hd : ∀ z : EuclideanSpace ℝ (Fin 3),
      driftField3D z = driftMatrix3D.toEuclideanLin z := driftField3D_def
  have hcomp : G.toEuclideanLin (driftField3D (linearFlowGLInv ridgeFlowMatrix3D y t)) =
      (G * driftMatrix3D * Ginv).toEuclideanLin y := by
    rw [hd]
    ext i
    simp [G, Ginv, linearFlowGLInv, Matrix.toEuclideanLin,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hcomp, ridgeFlowMatrix3D_conj_driftMatrix3D t, hd]

/-- Pullback identity for the 3D Liouville differential operator along $\bm y(\bm x, t) =
e^{t \bm B}\bm x$: if $u(\bm x, t) = v(e^{t \bm B}\bm x, t)$ with $v(\cdot, t)$ differentiable at
$e^{t \bm B}\bm x$, then
$$\bm f(\bm x) \cdot \nabla_{\bm x} u(\bm x, t)
= \bm f(\bm y) \cdot \nabla_{\bm y} v(\bm y, t)$$
at $\bm y = e^{t \bm B}\bm x$. -/
theorem liouvilleOp3D_comp_ridgeFlow {u v : EuclidSpace 3 → ℝ → ℝ}
    {x : EuclidSpace 3} {t : ℝ}
    (huv : ∀ z s, u z s = v (linearFlowGL ridgeFlowMatrix3D z s) s)
    (hv : DifferentiableAt ℝ (fun w ↦ v w t) (linearFlowGL ridgeFlowMatrix3D x t)) :
    ⟪driftField3D x, spatialGrad u x t⟫_ℝ =
      ⟪driftField3D (linearFlowGL ridgeFlowMatrix3D x t),
        spatialGrad v (linearFlowGL ridgeFlowMatrix3D x t) t⟫_ℝ := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)
  have hu_eq : (fun z ↦ u z t) = fun z ↦ v (G.toEuclideanLin z) t := by
    ext z
    exact huv z t
  have hgrad : spatialGrad u x t =
      Gᵀ.toEuclideanLin (spatialGrad v (linearFlowGL ridgeFlowMatrix3D x t) t) := by
    have hsp : spatialGrad u x t = spatialGrad (fun z' s ↦ v (G.toEuclideanLin z') s) x t := by
      simp only [spatialGrad_def, hu_eq]
    rw [hsp]
    exact spatialGrad_linear_comp G hv
  rw [hgrad]
  have hleft : x = linearFlowGLInv ridgeFlowMatrix3D (linearFlowGL ridgeFlowMatrix3D x t) t :=
    (linearFlowGL_left_inv ridgeFlowMatrix3D x t).symm
  nth_rw 1 [hleft]
  exact liouville3D_pullback_pointwise t (linearFlowGL ridgeFlowMatrix3D x t)
    (spatialGrad v (linearFlowGL ridgeFlowMatrix3D x t) t)

/-- Complete PDE & coordinate-flow verification for Section 3.1.2
(Eq. (42)--Eq. (43), Eq. (36)):
for any differentiable initial condition $u_0 : \mathbb{R}^3 \to \mathbb{R}$,
$u(\bm x, t) = u_0(e^{t \bm B}\bm x)$ solves the 3D Liouville IBVP, while the stationary
moving-frame function $v(\bm y, t) = u_0(\bm y)$ solves the transformed coordinate-flow PDE along
$\bm \Gamma(t) = e^{t \bm B}$ with vanishing reduced right-hand side
$Q_{\bm y}(v, \bm B\bm y) = 0$. -/
theorem tensorRidgeSoln3D_isSolutionIBVP_and_flowPDE
    {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hu₀ : Differentiable ℝ u₀)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))) (T : ℝ) :
    let G : (EuclidSpace 3 → ℝ → ℝ) → EuclidSpace 3 → ℝ → ℝ :=
      fun f z t ↦ ⟪driftField3D z, spatialGrad f z t⟫_ℝ
    let v : EuclidSpace 3 → ℝ → ℝ := fun w _ ↦ u₀ w
    IsSolutionIBVP G u₀ Ω T (tensorRidgeSoln3D u₀) ∧
      IsSolutionFlowPDE G (linearFlowGL ridgeFlowMatrix3D) (linearFlowGLInv ridgeFlowMatrix3D)
        u₀ Ω T v ∧
      (∀ t w, coordFlowOperator G (linearFlowGLInv ridgeFlowMatrix3D)
        (timeDerivFlow (linearFlowGL ridgeFlowMatrix3D)) v w t = 0) := by
  intro G v
  have hu_sol : IsSolutionIBVP G u₀ Ω T (tensorRidgeSoln3D u₀) :=
    isSolutionIBVP_iff.mpr ⟨fun z _ t _ ↦ by
      dsimp only [G]; rw [timeDerivScalar_def, spatialGrad_def]
      exact (tensorRidgeSoln3D_solves_liouville hu₀ z t).deriv,
      fun z _ ↦ tensorRidgeSoln3D_zero u₀ z⟩
  have hflow := isCoordFlow_ridgeFlowMatrix3D Ω T
  have huv : ∀ z ∈ Ω, ∀ s, tensorRidgeSoln3D u₀ z s = v (linearFlowGL ridgeFlowMatrix3D z s) s :=
    fun z _ s ↦ by rw [tensorRidgeSoln3D_def, linearFlowGL, coe_ridgeFlowMatrix3D]
  have hG_equiv : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      G v (linearFlowGL ridgeFlowMatrix3D z t) t = G (tensorRidgeSoln3D u₀) z t := fun z _ t _ ↦
    (liouvilleOp3D_comp_ridgeFlow (u := tensorRidgeSoln3D u₀) (v := v)
      (fun w s ↦ by rw [tensorRidgeSoln3D_def, linearFlowGL, coe_ridgeFlowMatrix3D])
      (hu₀ _)).symm
  have hv_diff : ∀ z ∈ Ω, ∀ t ∈ Set.Icc (0 : ℝ) T,
      DifferentiableAt ℝ (fun p : EuclidSpace 3 × ℝ ↦ v p.1 p.2)
        (linearFlowGL ridgeFlowMatrix3D z t, t) :=
    fun z _ t _ ↦ (hu₀.comp differentiable_fst) _
  have hv_sol : IsSolutionFlowPDE G (linearFlowGL ridgeFlowMatrix3D)
      (linearFlowGLInv ridgeFlowMatrix3D) u₀ Ω T v :=
    (isSolutionIBVP_iff_isSolutionFlowPDE hflow huv hG_equiv hv_diff).mp hu_sol
  have hQ_zero : ∀ t w, coordFlowOperator G (linearFlowGLInv ridgeFlowMatrix3D)
      (timeDerivFlow (linearFlowGL ridgeFlowMatrix3D)) v w t = 0 := by
    intro t w
    rw [coordFlowOperator_def]
    have hder : HasDerivAt (fun s ↦ (ridgeFlowMatrix3D s : Matrix (Fin 3) (Fin 3) ℝ))
        (driftMatrix3D * (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)) t := by
      simp only [coe_ridgeFlowMatrix3D]
      exact hasDerivAt_exp_smul_const_left driftMatrix3D t
    have hvel : timeDerivFlow (linearFlowGL ridgeFlowMatrix3D)
        (linearFlowGLInv ridgeFlowMatrix3D w t) t = driftField3D w := by
      rw [timeDerivFlow_linearFlowGL_eq_sigma hder, linearFlowGL_right_inv, driftField3D_def]
    rw [hvel]
    exact sub_self _
  exact ⟨hu_sol, hv_sol, hQ_zero⟩

section LiouvillePullback3D

variable (Ω : Set (EuclideanSpace ℝ (Fin 3)))
variable (gradVr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
variable (hgrad_meas : MeasureTheory.AEStronglyMeasurable gradVr (MeasureTheory.volume.restrict Ω))
variable {M : ℝ} (hgrad_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖gradVr y‖ ≤ M)
variable {R : ℝ} (hdom_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖y‖ ≤ R)
variable (hfin : Fact (MeasureTheory.volume Ω < ⊤))

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Square-integrability of the pulled-back 3D Liouville operator along
$\bm \Gamma(t) = e^{t\bm B}$:
$$\bm y \mapsto \left\langle \bm B (e^{-t \bm B}\bm y),\;
(e^{t \bm B})^{\mathsf{T}} \nabla v_{\bm r}(\bm y) \right\rangle_{\mathbb{R}^3}.$$ -/
theorem memLp_liouvillePullback3D (t : ℝ) :
    MeasureTheory.MemLp (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪driftField3D (linearFlowGLInv ridgeFlowMatrix3D y t),
        (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.toEuclideanLin (gradVr y)⟫_ℝ) 2
      (MeasureTheory.volume.restrict Ω) := by
  have h_eq : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪driftField3D (linearFlowGLInv ridgeFlowMatrix3D y t),
        (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.toEuclideanLin (gradVr y)⟫_ℝ) =
      fun y ↦ ⟪driftMatrix3D.toEuclideanLin y, gradVr y⟫_ℝ := by
    ext y
    rw [← driftField3D_def]
    exact liouville3D_pullback_pointwise t y (gradVr y)
  rw [h_eq]
  have hae : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D :
        EuclideanSpace ℝ (Fin 3) → ℝ) y) =ᵐ[MeasureTheory.volume.restrict Ω]
      fun y ↦ ⟪driftMatrix3D.toEuclideanLin y, gradVr y⟫_ℝ :=
    linearAdvOp_ae Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D
  exact (MeasureTheory.Lp.memLp _).ae_eq hae

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- Pulled-back 3D Liouville PDE operator $G_{\bm y}(v_{\bm r})$ in $L^2(\Omega)$ at time $t$
along $\bm \Gamma(t) = e^{t \bm B}$, defined directly from $\bm f(\bm x) = \bm B \bm x$ via the
coordinate transformation $\bm x = e^{-t \bm B}\bm y$ and gradient pullback
$\nabla_{\bm x} = (e^{t \bm B})^{\mathsf{T}}\nabla_{\bm y}$. -/
noncomputable def liouvillePullback3DOp (t : ℝ) : L2Domain Ω :=
  (memLp_liouvillePullback3D Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin t).toLp
    (fun y ↦ ⟪driftField3D (linearFlowGLInv ridgeFlowMatrix3D y t),
      (ridgeFlowMatrix3D t : Matrix (Fin 3) (Fin 3) ℝ)ᵀ.toEuclideanLin (gradVr y)⟫_ℝ)

include hgrad_meas hgrad_bdd hdom_bdd hfin in
/-- By pullback invariance $e^{t \bm B} \bm B e^{-t \bm B} = \bm B$, the transformed 3D Liouville
operator `liouvillePullback3DOp t` coincides in $L^2(\Omega)$ with
`linearAdvOp driftMatrix3D`. -/
theorem liouvillePullback3DOp_eq_linearAdvOp (t : ℝ) :
    liouvillePullback3DOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin t =
      linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D := by
  ext1
  refine (MeasureTheory.MemLp.coeFn_toLp _).trans ?_
  filter_upwards
    [linearAdvOp_ae Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D] with y hy
  rw [hy, ← driftField3D_def]
  exact liouville3D_pullback_pointwise t y (gradVr y)

end LiouvillePullback3D

/-- Exact optimality verification for Section 3.1.2
(Eq. (42)--Eq. (43)):
on any bounded measurable domain $\Omega_y \subset \mathbb{R}^3$ and at any time $t \in \mathbb{R}$,
pulling back the 3D Liouville operator $\bm f(\bm x) \cdot \nabla_{\bm x}$ along the ridge
coordinate flow $\bm \Gamma(t) = e^{t \bm B}$ (`liouvillePullback3DOp`) yields
$G_{\bm y} = \mathrm{linearAdvOp}(\bm B)$ by conjugation invariance
$e^{t \bm B}\bm B e^{-t \bm B} = \bm B$. Consequently $\bm \Sigma = \bm B$ makes
$Q_{\bm y}(v, \bm B \bm y) = 0$ identically, achieving $C_2(\bm B) = 0$ (Eq. (33)),
$C(\bm B) = 0$ (Eq. (27)), global optimality for both functionals, and uniqueness
of the $C_2$-minimizer whenever `linearAdvOp` is injective (equivalently $\bm A_2 \succ 0$). -/
theorem ridgeLinearRecovery3D (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (T : Submodule ℝ (L2Domain Ω)) [T.HasOrthogonalProjection]
    (gradVr : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hgrad_meas : MeasureTheory.AEStronglyMeasurable gradVr (MeasureTheory.volume.restrict Ω))
    {M : ℝ} (hgrad_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖gradVr y‖ ≤ M)
    {R : ℝ} (hdom_bdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict Ω), ‖y‖ ≤ R)
    (hfin : Fact (MeasureTheory.volume Ω < ⊤)) (t : ℝ) :
    let G_y := liouvillePullback3DOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin t
    G_y = linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D ∧
      linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y driftMatrix3D = 0 ∧
      linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y driftMatrix3D = 0 ∧
      IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y)
        Set.univ driftMatrix3D ∧
      IsMinOn (linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y)
        Set.univ driftMatrix3D ∧
      (Function.Injective (linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin) →
        ∀ S : Matrix (Fin 3) (Fin 3) ℝ,
          IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y)
            Set.univ S → S = driftMatrix3D) := by
  intro G_y
  have hpull : G_y = linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin driftMatrix3D :=
    liouvillePullback3DOp_eq_linearAdvOp Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin t
  have hc2 : linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y
      driftMatrix3D = 0 := by simp [linearTotalDerivCost, hpull]
  have hc1 : linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y
      driftMatrix3D = 0 := by simp [linearTdvpCost, tdvpCost_def, hpull]
  have hmin2 : IsMinOn (linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y)
      Set.univ driftMatrix3D := fun S' _ ↦ by
    change linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin G_y driftMatrix3D ≤ _
    rw [hc2]; exact sq_nonneg _
  have hmin1 : IsMinOn (linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y)
      Set.univ driftMatrix3D := fun S' _ ↦ by
    change linearTdvpCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin T G_y driftMatrix3D ≤ _
    rw [hc1, linearTdvpCost, tdvpCost_def]; exact sq_nonneg _
  refine ⟨hpull, hc2, hc1, hmin2, hmin1, fun hinj S hS ↦
    eq_of_isMinOn_linearTotalDerivCost Ω gradVr hgrad_meas hgrad_bdd hdom_bdd hfin hinj hS hmin2⟩

/-! ### Unconditional Non-Vacuity Witnesses for 3D Ridge Recovery -/

section RidgeNonVacuity3D

/-- The three-dimensional unit cube $\Omega = [0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCube3 : Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i : Fin 3, y i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCube3_measurableSet : MeasurableSet unitCube3 := by
  rw [show unitCube3 = ⋂ i : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) ⁻¹' Set.Icc 0 1
    from Set.ext fun y ↦ by simp [unitCube3]]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).measurable

theorem unitCube3_subset_closedBall :
    unitCube3 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := fun y hy ↦ by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖y i‖ ^ 2 ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_abs]; nlinarith [(hy i).1, (hy i).2]
      _ ≤ 2 ^ 2 := by norm_num
  nlinarith [norm_nonneg y]

theorem unitCube3_measure_lt_top : MeasureTheory.volume unitCube3 < ⊤ :=
  (MeasureTheory.measure_mono unitCube3_subset_closedBall).trans_lt
    (Metric.isBounded_closedBall.measure_lt_top)

theorem unitCube3_ae_bound :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube3), ‖y‖ ≤ 2 := by
  rw [MeasureTheory.ae_restrict_iff' unitCube3_measurableSet]
  exact Filter.Eventually.of_forall fun y hy ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using unitCube3_subset_closedBall hy

/-- Concrete smooth gradient field $\nabla v(\bm y) = (1, 2y_1, 3y_2^2)$ on $[0, 1]^3$ whose
$9$ linear-flow basis functions $c_{ij}(\bm y) = y_j \partial_{y_i} v(\bm y)$ are linearly
independent in $L^2([0, 1]^3)$. -/
noncomputable def unitCube3PolyGrad (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1, 2 * y 1, 3 * (y 2) ^ 2]

theorem unitCube3PolyGrad_continuous : Continuous unitCube3PolyGrad := by
  have heq : unitCube3PolyGrad = fun y : EuclideanSpace ℝ (Fin 3) ↦
      (1 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (2 * y 1) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        (3 * (y 2) ^ 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    ext y i; fin_cases i <;> simp [unitCube3PolyGrad, EuclideanSpace.single]
  rw [heq]
  have hy1 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 1) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1
  have hy2 : Continuous (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2
  have hc1 : Continuous (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) := continuous_const
  exact ((hc1.smul continuous_const).add
    ((continuous_const.mul hy1).smul continuous_const)).add
    ((continuous_const.mul (hy2.pow 2)).smul continuous_const)

theorem unitCube3PolyGrad_aestronglyMeasurable :
    MeasureTheory.AEStronglyMeasurable unitCube3PolyGrad
      (MeasureTheory.volume.restrict unitCube3) :=
  unitCube3PolyGrad_continuous.aestronglyMeasurable

theorem unitCube3PolyGrad_bound :
    ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube3), ‖unitCube3PolyGrad y‖ ≤ 4 := by
  rw [MeasureTheory.ae_restrict_iff' unitCube3_measurableSet]
  refine Filter.Eventually.of_forall fun y hy ↦ ?_
  have hsq : ‖unitCube3PolyGrad y‖ ^ 2 ≤ (4 : ℝ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h0 : ‖unitCube3PolyGrad y 0‖ ^ 2 = 1 := by simp [unitCube3PolyGrad]
    have h1 : ‖unitCube3PolyGrad y 1‖ ^ 2 ≤ 4 := by
      rw [show unitCube3PolyGrad y 1 = 2 * y 1 by simp [unitCube3PolyGrad],
        Real.norm_eq_abs, sq_abs]; nlinarith [(hy 1).1, (hy 1).2]
    have h2 : ‖unitCube3PolyGrad y 2‖ ^ 2 ≤ 9 := by
      rw [show unitCube3PolyGrad y 2 = 3 * (y 2) ^ 2 by simp [unitCube3PolyGrad],
        Real.norm_eq_abs, sq_abs]
      have hy2 : (y 2) ^ 2 ≤ 1 := by nlinarith [(hy 2).1, (hy 2).2]
      nlinarith [sq_nonneg (y 2)]
    linarith
  nlinarith [norm_nonneg (unitCube3PolyGrad y)]

theorem unitCube3PolyGrad_linearAdvOp_injective :
    let _ : Fact (MeasureTheory.volume unitCube3 < ⊤) := ⟨unitCube3_measure_lt_top⟩
    Function.Injective (linearAdvOp unitCube3 unitCube3PolyGrad
      unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
      ⟨unitCube3_measure_lt_top⟩) := by
  let hfin : Fact (MeasureTheory.volume unitCube3 < ⊤) := ⟨unitCube3_measure_lt_top⟩
  rw [injective_iff_map_eq_zero]
  intro S hS
  have hae0 : (fun y : EuclideanSpace ℝ (Fin 3) ↦
      ⟪S.toEuclideanLin y, unitCube3PolyGrad y⟫_ℝ) =ᵐ[MeasureTheory.volume.restrict unitCube3]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [linearAdvOp_ae unitCube3 unitCube3PolyGrad
      unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
      hfin S,
      MeasureTheory.Lp.coeFn_zero ℝ 2 (MeasureTheory.volume.restrict unitCube3)] with y hy h0
    rw [← hy, hS]; exact h0
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ⟪S.toEuclideanLin y, unitCube3PolyGrad y⟫_ℝ
  have hg_cont : Continuous g :=
    (S.toEuclideanLin.toContinuousLinearMap.continuous).inner unitCube3PolyGrad_continuous
  let openCube3 : Set (EuclideanSpace ℝ (Fin 3)) := {y | ∀ i : Fin 3, y i ∈ Set.Ioo (0 : ℝ) 1}
  have hopen : IsOpen openCube3 := by
    rw [show openCube3 = ⋂ i : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) ⁻¹' Set.Ioo 0 1
      from Set.ext fun y ↦ by simp [openCube3]]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
  have hpt : ∀ y ∈ openCube3, g y = 0 := by
    intro y hy; by_contra hne
    let U : Set (EuclideanSpace ℝ (Fin 3)) := openCube3 ∩ {z | g z ≠ 0}
    have hU_open : IsOpen U := hopen.inter (isOpen_ne.preimage hg_cont)
    have hU_pos : 0 < MeasureTheory.volume U :=
      hU_open.measure_pos MeasureTheory.volume ⟨y, hy, hne⟩
    have hU_sub : U ⊆ unitCube3 :=
      Set.inter_subset_left.trans fun z hz i ↦ Set.Ioo_subset_Icc_self (hz i)
    have h1 : MeasureTheory.volume.restrict unitCube3 U = MeasureTheory.volume U := by
      rw [MeasureTheory.Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_self_of_subset_left hU_sub]
    have hU_zero : MeasureTheory.volume U = 0 := by
      rw [← h1]
      exact MeasureTheory.measure_mono_null Set.inter_subset_right (MeasureTheory.ae_iff.mp hae0)
    exact (ne_of_gt hU_pos) hU_zero
  have hpoly : ∀ a b c : ℝ, a ∈ Set.Ioo (0 : ℝ) 1 → b ∈ Set.Ioo (0 : ℝ) 1 →
      c ∈ Set.Ioo (0 : ℝ) 1 →
      (S 0 0 * a + S 0 1 * b + S 0 2 * c) +
        (S 1 0 * a + S 1 1 * b + S 1 2 * c) * (2 * b) +
        (S 2 0 * a + S 2 1 * b + S 2 2 * c) * (3 * c ^ 2) = 0 := by
    intro a b c ha hb hc
    let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]
    have hg0 := hpt y (fun i ↦ by fin_cases i <;> simp [y, ha, hb, hc])
    have hval : g y =
        (S 0 0 * a + S 0 1 * b + S 0 2 * c) +
          (S 1 0 * a + S 1 1 * b + S 1 2 * c) * (2 * b) +
          (S 2 0 * a + S 2 1 * b + S 2 2 * c) * (3 * c ^ 2) := by
      simp only [g, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        unitCube3PolyGrad]
      simp [y]; ring
    linarith
  have hi0 (b c : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
      S 0 0 + S 1 0 * (2 * b) + S 2 0 * (3 * c ^ 2) = 0 := by
    have p1 := hpoly (1 / 4) b c (by norm_num) hb hc
    have p2 := hpoly (1 / 2) b c (by norm_num) hb hc; linarith
  have h10 : S 1 0 = 0 := by
    linarith [hi0 (1 / 4) (1 / 2) (by norm_num) (by norm_num),
      hi0 (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  have h20 : S 2 0 = 0 := by
    linarith [hi0 (1 / 2) (1 / 4) (by norm_num) (by norm_num),
      hi0 (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  have h00 : S 0 0 = 0 := by linarith [hi0 (1 / 2) (1 / 2) (by norm_num) (by norm_num)]
  have hbc (b c : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
      (S 0 1 + S 1 2 * (2 * c) + S 2 1 * (3 * c ^ 2)) * b +
        2 * S 1 1 * b ^ 2 + (S 0 2 * c + S 2 2 * (3 * c ^ 3)) = 0 := by
    have p := hpoly (1 / 2) b c (by norm_num) hb hc; rw [h00, h10, h20] at p; linarith
  have h11 : S 1 1 = 0 := by
    linarith [hbc (1 / 4) (1 / 2) (by norm_num) (by norm_num),
      hbc (1 / 2) (1 / 2) (by norm_num) (by norm_num),
      hbc (3 / 4) (1 / 2) (by norm_num) (by norm_num)]
  have hb_lin (c : ℝ) (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
      S 0 1 + S 1 2 * (2 * c) + S 2 1 * (3 * c ^ 2) = 0 := by
    have r1 := hbc (1 / 4) c (by norm_num) hc
    have r2 := hbc (1 / 2) c (by norm_num) hc; rw [h11] at r1 r2; linarith
  have h21 : S 2 1 = 0 := by
    linarith [hb_lin (1 / 4) (by norm_num), hb_lin (1 / 2) (by norm_num),
      hb_lin (3 / 4) (by norm_num)]
  have h12 : S 1 2 = 0 := by
    have s1 := hb_lin (1 / 4) (by norm_num); have s2 := hb_lin (1 / 2) (by norm_num)
    rw [h21] at s1 s2; linarith
  have h01 : S 0 1 = 0 := by
    have s1 := hb_lin (1 / 2) (by norm_num); rw [h12, h21] at s1; linarith
  have h22 : S 2 2 = 0 := by
    have t1 := hbc (1 / 2) (1 / 4) (by norm_num) (by norm_num)
    have t2 := hbc (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    rw [h01, h11, h12, h21] at t1 t2; linarith
  have h02 : S 0 2 = 0 := by
    have t1 := hbc (1 / 2) (1 / 2) (by norm_num) (by norm_num)
    rw [h01, h11, h12, h21, h22] at t1; linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22]

/-- Unconditional non-vacuity witness for `ridgeLinearRecovery3D` with a strictly positive-definite
$C_2$ Gram matrix $\bm A_2 \succ 0$: on $\Omega = [0, 1]^3$ with gradient field
`unitCube3PolyGrad`, the pulled-back 3D Liouville operator along $\bm \Gamma(t) = e^{t \bm B}$
equals `linearAdvOp driftMatrix3D`, both costs vanish at `driftMatrix3D`, and `driftMatrix3D` is
the **unique** global minimizer of $C_2$. -/
theorem ridgeLinearRecovery3D_unique_nonvacuity (t : ℝ) :
    let _ : Fact (MeasureTheory.volume unitCube3 < ⊤) := ⟨unitCube3_measure_lt_top⟩
    let G_y := liouvillePullback3DOp unitCube3 unitCube3PolyGrad
      unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
      ⟨unitCube3_measure_lt_top⟩ t
    (linearTotalDerivMatrix unitCube3 unitCube3PolyGrad
      unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
      ⟨unitCube3_measure_lt_top⟩).PosDef ∧
      linearTotalDerivCost unitCube3 unitCube3PolyGrad
        unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
        ⟨unitCube3_measure_lt_top⟩ G_y driftMatrix3D = 0 ∧
      (∀ S : Matrix (Fin 3) (Fin 3) ℝ,
        IsMinOn (linearTotalDerivCost unitCube3 unitCube3PolyGrad
          unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
          ⟨unitCube3_measure_lt_top⟩ G_y) Set.univ S ↔ S = driftMatrix3D) := by
  have hfin : Fact (MeasureTheory.volume unitCube3 < ⊤) := ⟨unitCube3_measure_lt_top⟩
  have hrec := ridgeLinearRecovery3D unitCube3 ⊥ unitCube3PolyGrad
    unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound hfin t
  have hinj := unitCube3PolyGrad_linearAdvOp_injective
  refine ⟨(linearTotalDerivMatrix_posDef_iff_injective unitCube3 unitCube3PolyGrad
      unitCube3PolyGrad_aestronglyMeasurable unitCube3PolyGrad_bound unitCube3_ae_bound
      hfin).mpr hinj, hrec.2.1, fun S ↦ ⟨fun hS ↦ hrec.2.2.2.2.2 hinj S hS, ?_⟩⟩
  rintro rfl; exact hrec.2.2.2.1

/-- Unconditional non-vacuity witness on the actual Section 3.1.2 Gaussian product initial condition
(`gaussianProductIC` with $\bm \beta = [4, 1/4, 4]$, $\bm t_0 = [1, -1, 1]$) on $[0, 1]^3$:
the pulled-back 3D Liouville operator along $\bm \Gamma(t) = e^{t \bm B}$ achieves
$C_2(\bm B) = 0$ and global optimality at every time $t \in \mathbb{R}$. -/
theorem ridgeLinearRecovery3D_gaussian_nonvacuity (t : ℝ) :
    let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ :=
      gaussianProductIC ![4, 1 / 4, 4] ![1, -1, 1]
    let gradU₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := gradient u₀
    ∃ (hm : MeasureTheory.AEStronglyMeasurable gradU₀ (MeasureTheory.volume.restrict unitCube3))
      (M : ℝ) (hb : ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube3), ‖gradU₀ y‖ ≤ M),
      let G_y := liouvillePullback3DOp unitCube3 gradU₀ hm hb unitCube3_ae_bound
        ⟨unitCube3_measure_lt_top⟩ t
      linearTotalDerivCost unitCube3 gradU₀ hm hb unitCube3_ae_bound
        ⟨unitCube3_measure_lt_top⟩ G_y driftMatrix3D = 0 ∧
        IsMinOn (linearTotalDerivCost unitCube3 gradU₀ hm hb unitCube3_ae_bound
          ⟨unitCube3_measure_lt_top⟩ G_y) Set.univ driftMatrix3D := by
  let β : Fin 3 → ℝ := ![4, 1 / 4, 4]
  let t₀ : Fin 3 → ℝ := ![1, -1, 1]
  let u₀ : EuclideanSpace ℝ (Fin 3) → ℝ := gaussianProductIC β t₀
  let gradU₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := gradient u₀
  have hcd_sum : ContDiff ℝ 1
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ -∑ j : Fin 3, (β j)⁻¹ * (x j + t₀ j) ^ 2) := by
    refine ContDiff.neg (ContDiff.sum fun j _ ↦ ?_)
    let hj_lin : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      { toFun := fun x ↦ x j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j }
    exact contDiff_const.mul ((hj_lin.contDiff.add contDiff_const).pow 2)
  have hcd : ContDiff ℝ 1 u₀ := by
    rw [show u₀ = fun x ↦ (gaussianNormFactor β)⁻¹ *
        Real.exp (-∑ j : Fin 3, (β j)⁻¹ * (x j + t₀ j) ^ 2)
      from funext fun x ↦ gaussianProductIC_def β t₀ x]
    exact contDiff_const.mul hcd_sum.exp
  have hgrad_cont : Continuous gradU₀ := by
    have hdual : gradU₀ = fun y ↦ (InnerProductSpace.toDual ℝ (EuclidSpace 3)).symm
        (fderiv ℝ u₀ y) := by ext y i; rfl
    rw [hdual]
    exact (InnerProductSpace.toDual ℝ (EuclidSpace 3)).symm.continuous.comp
      (hcd.continuous_fderiv one_ne_zero)
  have hmeas : MeasureTheory.AEStronglyMeasurable gradU₀
      (MeasureTheory.volume.restrict unitCube3) := hgrad_cont.aestronglyMeasurable
  have hcompact : IsCompact unitCube3 := by
    have hclosed : IsClosed unitCube3 := by
      rw [show unitCube3 = ⋂ i : Fin 3, (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i) ⁻¹' Set.Icc 0 1
        from Set.ext fun y ↦ by simp [unitCube3]]
      exact isClosed_iInter fun i ↦
        isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i)
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2).of_isClosed_subset
      hclosed unitCube3_subset_closedBall
  obtain ⟨M, hM⟩ := hcompact.exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hbdd : ∀ᵐ y ∂(MeasureTheory.volume.restrict unitCube3), ‖gradU₀ y‖ ≤ M :=
    (MeasureTheory.ae_restrict_iff' unitCube3_measurableSet).mpr
      (Filter.Eventually.of_forall hM)
  have hrec := ridgeLinearRecovery3D unitCube3 ⊥ gradU₀ hmeas hbdd unitCube3_ae_bound
    ⟨unitCube3_measure_lt_top⟩ t
  exact ⟨hmeas, M, hbdd, hrec.2.1, hrec.2.2.2.1⟩

end RidgeNonVacuity3D

end MatrixDifferentialEquation

end Papers.arxiv_2308_02659
