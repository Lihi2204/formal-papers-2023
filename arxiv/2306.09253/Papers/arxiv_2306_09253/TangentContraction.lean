module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Winfried Lohmiller, Philipp Gassert,
   Jean-Jacques Slotine, "MinMax Networks", arXiv:2306.09253 (v1),
   https://arxiv.org/abs/2306.09253v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09253.ConstrainedStep
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Tangent-Space Contraction, Matrix Congruence, and Path Integrals

This module formalizes the active tangent subspace, orthonormal tangent bases, reduced virtual
displacements, Loewner-order matrix-congruence conditions, and
piecewise-$C^1$ path-integral / geodesic metric lower bounds (Theorem 1)
from Section 2 of Lohmiller, Gassert, and Slotine, "MinMax Networks"
(`arXiv:2306.09253v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_09253.activeTangentSubspace`, `IsTangentBasis`, `exists_isTangentBasis`,
  `virtual_displacement_mem_activeTangentSubspace`, `exists_reduced_virtual_displacement`,
  `IsTangentMetricUpperContracting`, `IsTangentMetricContracting`,
  `isTangentMetricContracting_iff_basis`, `isTangentMetricContracting_iff_matrix_basis`, and
  `isTangentMetricContracting_iff_posSemidef`.
- `Papers.arxiv_2306_09253.posSemidef_inner_symm`, `posSemidef_inner_nonneg`,
  `posSemidef_cauchy_schwarz`, `fin_sum_sub_vec`, and `norm_fderiv_le_of_tangent`.
- `Papers.arxiv_2306_09253.virtual_displacement_metric_upper_bound`,
  `virtual_displacement_metric_two_sided`, `path_integral_contraction`,
  `piecewise_path_constrained_contraction`, `metric_path_integral_ge_norm`, and
  `metric_geodesic_distance_eq_norm`.
-/

public section

namespace Papers.arxiv_2306_09253

open scoped RealInnerProductSpace Matrix

section TangentAndMetric

variable {ι κ : Type*}

/-- Constrained tangent subspace $T_{\mathcal{A}}(i) = \{ \delta {\bf x} \mid
\forall l \in \mathcal{A},\; \langle {\bf g}_l(i), \delta {\bf x} \rangle = 0 \}$ orthogonal to
the active constraint normals. -/
def activeTangentSubspace [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ) :
    Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {v | ∀ l ∈ A, ⟪g i l, v⟫ = 0}
  zero_mem' l _ := inner_zero_right _
  add_mem' {u v} hu hv l hl := by rw [inner_add_right, hu l hl, hv l hl, add_zero]
  smul_mem' c {v} hv l hl := by rw [inner_smul_right, hv l hl, mul_zero]

@[simp]
theorem mem_activeTangentSubspace_iff [Fintype ι] (g : ℕ → κ → EuclideanSpace ℝ ι)
    (i : ℕ) (A : Finset κ) (v : EuclideanSpace ℝ ι) :
    v ∈ activeTangentSubspace g i A ↔ ∀ l ∈ A, ⟪g i l, v⟫ = 0 :=
  Iff.rfl

/-- Any normal vector ${\bf g}_l(i)$ with $l \in \mathcal{A}$ lies in the orthogonal complement
of `activeTangentSubspace g i A`. -/
theorem normal_mem_orthogonal_activeTangentSubspace [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) {A : Finset κ} {l : κ} (hl : l ∈ A) :
    g i l ∈ (activeTangentSubspace g i A)ᗮ := by
  rw [Submodule.mem_orthogonal']
  exact fun _ hv ↦ hv l hl

/-- Orthogonal projection onto `activeTangentSubspace g i A` annihilates any linear combination
$\sum_{l \in \mathcal{A}} c_l {\bf g}_l(i)$ of active constraint normals. -/
theorem starProjection_activeTangent_sum_normals [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ) (c : κ → ℝ) :
    (activeTangentSubspace g i A).starProjection (∑ l ∈ A, c l • g i l) = 0 := by
  rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
    Submodule.orthogonalProjectionOnto_eq_zero_iff]
  exact Submodule.sum_mem _ fun l hl ↦
    Submodule.smul_mem _ _ (normal_mem_orthogonal_activeTangentSubspace g i hl)

/-- Orthogonal projection onto `activeTangentSubspace` does not increase Euclidean norm. -/
theorem norm_starProjection_activeTangent_le [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ) (v : EuclideanSpace ℝ ι) :
    ‖(activeTangentSubspace g i A).starProjection v‖ ≤ ‖v‖ := by
  rw [Submodule.norm_starProjection_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem (zero_mem _)).trans_eq (dist_zero_right v)

/-- Orthonormal basis matrix ${\bf G}_\parallel$ spanning `activeTangentSubspace g i A`:
${\bf G}_\parallel^T {\bf G}_\parallel = {\bf I}$ and
$\mathrm{range}({\bf G}_\parallel) = T_{\mathcal{A}}(i)$. -/
def IsTangentBasis {m : ℕ} [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ)
    (Gpar : Matrix ι (Fin m) ℝ) : Prop :=
  Gparᵀ * Gpar = 1 ∧
  LinearMap.range (Matrix.toEuclideanLin Gpar) = activeTangentSubspace g i A

@[simp]
theorem isTangentBasis_iff {m : ℕ} [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ)
    (Gpar : Matrix ι (Fin m) ℝ) :
    IsTangentBasis g i A Gpar ↔
      Gparᵀ * Gpar = 1 ∧
      LinearMap.range (Matrix.toEuclideanLin Gpar) = activeTangentSubspace g i A :=
  Iff.rfl

/-- Every reduced virtual displacement $\delta {\bf x} = {\bf G}_\parallel \delta {\bf x}^*$
lies in `activeTangentSubspace g i A`. -/
theorem tangentBasis_mulVec_mem_activeTangentSubspace {m : ℕ} [Fintype ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {i : ℕ} {A : Finset κ} {Gpar : Matrix ι (Fin m) ℝ}
    (hG : IsTangentBasis g i A Gpar) (dxStar : EuclideanSpace ℝ (Fin m)) :
    Matrix.toEuclideanLin Gpar dxStar ∈ activeTangentSubspace g i A :=
  hG.2 ▸ LinearMap.mem_range_self _ dxStar

/-- Every column of an orthonormal tangent basis matrix ${\bf G}_\parallel$ is orthogonal to
every active constraint normal ${\bf g}_l(i)$. -/
theorem tangentBasis_inner_normal_eq_zero {m : ℕ} [Fintype ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {i : ℕ} {A : Finset κ} {Gpar : Matrix ι (Fin m) ℝ}
    (hG : IsTangentBasis g i A Gpar) {l : κ} (hl : l ∈ A) (a : Fin m) :
    ⟪g i l, Matrix.toEuclideanLin Gpar (EuclideanSpace.single a 1)⟫ = 0 :=
  tangentBasis_mulVec_mem_activeTangentSubspace hG (EuclideanSpace.single a 1) l hl

/-- Existence of an orthonormal tangent basis ${\bf G}_\parallel$ of column dimension
`Module.finrank ℝ (activeTangentSubspace g i A)` via `stdOrthonormalBasis`. -/
theorem exists_isTangentBasis [Fintype ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (i : ℕ) (A : Finset κ) :
    ∃ Gpar : Matrix ι (Fin (Module.finrank ℝ (activeTangentSubspace g i A))) ℝ,
      IsTangentBasis g i A Gpar := by
  let T := activeTangentSubspace g i A
  let b := stdOrthonormalBasis ℝ T
  let Gpar : Matrix ι (Fin (Module.finrank ℝ T)) ℝ :=
    Matrix.of fun r a ↦ (b a : EuclideanSpace ℝ ι) r
  have happly : ∀ dxStar : EuclideanSpace ℝ (Fin (Module.finrank ℝ T)),
      Matrix.toEuclideanLin Gpar dxStar =
        ∑ a : Fin (Module.finrank ℝ T), dxStar a • (b a : EuclideanSpace ℝ ι) := fun dxStar ↦ by
    ext r
    change (Gpar.mulVec dxStar.ofLp) r =
      (∑ a : Fin (Module.finrank ℝ T), dxStar a • (b a : EuclideanSpace ℝ ι)) r
    simp [Matrix.mulVec, dotProduct, Gpar, mul_comm]
  refine ⟨Gpar, ?_, le_antisymm ?_ ?_⟩
  · ext a c
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, Gpar, Matrix.of_apply]
    have hinner : (∑ r : ι, (b a : EuclideanSpace ℝ ι) r * (b c : EuclideanSpace ℝ ι) r) =
        ⟪b a, b c⟫ := by
      rw [Submodule.coe_inner, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    rw [hinner, b.inner_eq_ite]
  · rintro _ ⟨dxStar, rfl⟩
    rw [happly]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (b a).2
  · intro v hv
    refine ⟨b.repr ⟨v, hv⟩, ?_⟩
    rw [happly]
    simpa using congr_arg Subtype.val (b.sum_repr ⟨v, hv⟩)

/-- Any virtual displacement $\delta {\bf x}$ along a differentiable curve staying on the active
constraints $A$ at time $i + 1$ lies in `activeTangentSubspace g (i + 1) A`. -/
theorem virtual_displacement_mem_activeTangentSubspace [Fintype ι] [Fintype κ]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {i : ℕ} {A : Finset κ}
    {γ : ℝ → EuclideanSpace ℝ ι} {dx : EuclideanSpace ℝ ι}
    (hderiv : HasDerivAt γ dx 0)
    (hact : ∀ τ : ℝ, ∀ l ∈ A, l ∈ activeConstraints g h (i + 1) (γ τ)) :
    dx ∈ activeTangentSubspace g (i + 1) A := by
  intro l hl
  let ψ : ℝ → ℝ := fun τ ↦ linearConstraintVal g h (i + 1) (γ τ) l
  have hψ0 : ψ = fun _ ↦ 0 := funext fun τ ↦
    (mem_activeConstraints_iff g h (i + 1) (γ τ) l).mp (hact τ l hl)
  have hd0 : HasDerivAt ψ 0 0 := hψ0 ▸ hasDerivAt_const (0 : ℝ) (0 : ℝ)
  have hcomp : HasDerivAt
      ((fun x : EuclideanSpace ℝ ι ↦ innerSL ℝ (g (i + 1) l) x + h (i + 1) l) ∘ γ)
      ((innerSL ℝ (g (i + 1) l)) dx) 0 :=
    ((innerSL ℝ (g (i + 1) l)).hasFDerivAt.add_const (h (i + 1) l)).comp_hasDerivAt 0 hderiv
  have heq : (fun x : EuclideanSpace ℝ ι ↦ innerSL ℝ (g (i + 1) l) x + h (i + 1) l) ∘ γ = ψ :=
    funext fun τ ↦ (linearConstraintVal_apply g h (i + 1) (γ τ) l).symm
  have hd1 : HasDerivAt ψ ⟪g (i + 1) l, dx⟫ 0 := by
    rw [heq] at hcomp
    exact hcomp
  exact hd1.unique hd0

/-- Under an orthonormal tangent basis ${\bf G}_\parallel$ for `activeTangentSubspace g (i + 1) A`,
any virtual displacement along active constraints $A$ admits a reduced coordinate representation
$\delta {\bf x} = {\bf G}_\parallel \delta {\bf x}^*$. -/
theorem exists_reduced_virtual_displacement {m : ℕ} [Fintype ι] [Fintype κ]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ} {i : ℕ} {A : Finset κ}
    {Gpar : Matrix ι (Fin m) ℝ} (hG : IsTangentBasis g (i + 1) A Gpar)
    {γ : ℝ → EuclideanSpace ℝ ι} {dx : EuclideanSpace ℝ ι}
    (hderiv : HasDerivAt γ dx 0)
    (hact : ∀ τ : ℝ, ∀ l ∈ A, l ∈ activeConstraints g h (i + 1) (γ τ)) :
    ∃ dxStar : EuclideanSpace ℝ (Fin m), dx = Matrix.toEuclideanLin Gpar dxStar := by
  have hmem := virtual_displacement_mem_activeTangentSubspace hderiv hact
  rw [← hG.2] at hmem
  obtain ⟨dxStar, hEq⟩ := LinearMap.mem_range.mp hmem
  exact ⟨dxStar, hEq.symm⟩

/-- Upper differential metric contraction on `activeTangentSubspace`:
$\langle {\bf J} \delta {\bf x}, {\bf M}^{i+1} {\bf J} \delta {\bf x} \rangle \le
\sigma_{\max}^2 \langle \delta {\bf x}, {\bf M}^i \delta {\bf x} \rangle$. -/
def IsTangentMetricUpperContracting [Fintype ι] [DecidableEq ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (M : ℕ → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (i : ℕ) (A : Finset κ) (σMax : ℝ) : Prop :=
  ∀ dx : EuclideanSpace ℝ ι, dx ∈ activeTangentSubspace g i A →
    ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ≤
      σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫

@[simp]
theorem isTangentMetricUpperContracting_iff [Fintype ι] [DecidableEq ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (M : ℕ → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (i : ℕ) (A : Finset κ) (σMax : ℝ) :
    IsTangentMetricUpperContracting g M J i A σMax ↔
      ∀ dx : EuclideanSpace ℝ ι, dx ∈ activeTangentSubspace g i A →
        ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ≤
          σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ :=
  Iff.rfl

/-- Two-sided differential metric contraction on `activeTangentSubspace`:
$\sigma_{\min}^2 \langle \delta {\bf x}, {\bf M}^i \delta {\bf x} \rangle \le
\langle {\bf J} \delta {\bf x}, {\bf M}^{i+1} {\bf J} \delta {\bf x} \rangle \le
\sigma_{\max}^2 \langle \delta {\bf x}, {\bf M}^i \delta {\bf x} \rangle$. -/
def IsTangentMetricContracting [Fintype ι] [DecidableEq ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (M : ℕ → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (i : ℕ) (A : Finset κ) (σMin σMax : ℝ) : Prop :=
  ∀ dx : EuclideanSpace ℝ ι, dx ∈ activeTangentSubspace g i A →
    σMin ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ ≤
      ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ∧
    ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ≤
      σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫

@[simp]
theorem isTangentMetricContracting_iff [Fintype ι] [DecidableEq ι]
    (g : ℕ → κ → EuclideanSpace ℝ ι) (M : ℕ → Matrix ι ι ℝ)
    (J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι)
    (i : ℕ) (A : Finset κ) (σMin σMax : ℝ) :
    IsTangentMetricContracting g M J i A σMin σMax ↔
      ∀ dx : EuclideanSpace ℝ ι, dx ∈ activeTangentSubspace g i A →
        σMin ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ ≤
          ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ∧
        ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ ≤
          σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ :=
  Iff.rfl

/-- Projection from two-sided tangent metric contraction to its upper bound. -/
theorem IsTangentMetricContracting.upper [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A : Finset κ} {σMin σMax : ℝ}
    (hJ : IsTangentMetricContracting g M J i A σMin σMax) :
    IsTangentMetricUpperContracting g M J i A σMax :=
  fun dx hdx ↦ (hJ dx hdx).2

/-- Equivalent reduced-coordinate formulation of `IsTangentMetricContracting` via an orthonormal
tangent basis ${\bf G}_\parallel$. -/
theorem isTangentMetricContracting_iff_basis {m : ℕ} [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A : Finset κ} {σMin σMax : ℝ} {Gpar : Matrix ι (Fin m) ℝ}
    (hG : IsTangentBasis g i A Gpar) :
    IsTangentMetricContracting g M J i A σMin σMax ↔
      ∀ dxStar : EuclideanSpace ℝ (Fin m),
        σMin ^ 2 * ⟪dxStar, Matrix.toEuclideanLin (Gparᵀ * M i * Gpar) dxStar⟫ ≤
          ⟪J (Matrix.toEuclideanLin Gpar dxStar),
            Matrix.toEuclideanLin (M (i + 1)) (J (Matrix.toEuclideanLin Gpar dxStar))⟫ ∧
        ⟪J (Matrix.toEuclideanLin Gpar dxStar),
          Matrix.toEuclideanLin (M (i + 1)) (J (Matrix.toEuclideanLin Gpar dxStar))⟫ ≤
          σMax ^ 2 * ⟪dxStar, Matrix.toEuclideanLin (Gparᵀ * M i * Gpar) dxStar⟫ := by
  have hcongr : ∀ dxStar : EuclideanSpace ℝ (Fin m),
      ⟪Matrix.toEuclideanLin Gpar dxStar,
        Matrix.toEuclideanLin (M i) (Matrix.toEuclideanLin Gpar dxStar)⟫ =
      ⟪dxStar, Matrix.toEuclideanLin (Gparᵀ * M i * Gpar) dxStar⟫ := fun dxStar ↦ by
    rw [Matrix.inner_toEuclideanLin_toEuclideanLin, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun hJ dxStar ↦ by
    simpa only [hcongr dxStar] using hJ _ (tangentBasis_mulVec_mem_activeTangentSubspace hG dxStar),
    fun hred dx hdx ↦ ?_⟩
  obtain ⟨dxStar, rfl⟩ := show dx ∈ LinearMap.range (Matrix.toEuclideanLin Gpar) by rwa [hG.2]
  simpa only [hcongr dxStar] using hred dxStar

/-- Matrix-congruence equivalence of `IsTangentMetricContracting` in reduced tangent coordinates
${\bf G}_\parallel$. -/
theorem isTangentMetricContracting_iff_matrix_basis {m : ℕ} [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A : Finset κ} {σMin σMax : ℝ} {Gpar : Matrix ι (Fin m) ℝ}
    (hG : IsTangentBasis g i A Gpar) :
    IsTangentMetricContracting g M J i A σMin σMax ↔
      let Jmat : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm J
      ∀ dxStar : EuclideanSpace ℝ (Fin m),
        σMin ^ 2 * ⟪dxStar, Matrix.toEuclideanLin (Gparᵀ * M i * Gpar) dxStar⟫ ≤
          ⟪dxStar, Matrix.toEuclideanLin
            (Gparᵀ * Jmatᵀ * M (i + 1) * Jmat * Gpar) dxStar⟫ ∧
        ⟪dxStar, Matrix.toEuclideanLin
          (Gparᵀ * Jmatᵀ * M (i + 1) * Jmat * Gpar) dxStar⟫ ≤
          σMax ^ 2 * ⟪dxStar, Matrix.toEuclideanLin (Gparᵀ * M i * Gpar) dxStar⟫ := by
  rw [isTangentMetricContracting_iff_basis hG]
  dsimp only
  have hquad : ∀ dxStar : EuclideanSpace ℝ (Fin m),
      ⟪J (Matrix.toEuclideanLin Gpar dxStar),
        Matrix.toEuclideanLin (M (i + 1)) (J (Matrix.toEuclideanLin Gpar dxStar))⟫ =
      ⟪dxStar, Matrix.toEuclideanLin
        (Gparᵀ * (Matrix.toEuclideanLin.symm J)ᵀ * M (i + 1) *
          Matrix.toEuclideanLin.symm J * Gpar) dxStar⟫ := fun dxStar ↦ by
    have hcomp : J (Matrix.toEuclideanLin Gpar dxStar) =
        Matrix.toEuclideanLin (Matrix.toEuclideanLin.symm J * Gpar) dxStar := by
      rw [Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, Matrix.toEuclideanLin.apply_symm_apply]
    rw [hcomp, Matrix.inner_toEuclideanLin_toEuclideanLin,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  simp only [hquad]

/-- Loewner positive-semidefinite matrix equivalence of `IsTangentMetricContracting` in reduced
tangent coordinates ${\bf G}_\parallel$ (`\label{eg:genJacdis}`, `MinMaxNetworks.tex:372`). -/
theorem isTangentMetricContracting_iff_posSemidef {m : ℕ} [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ} {i : ℕ}
    (hMi : (M i).IsHermitian) (hMi1 : (M (i + 1)).IsHermitian)
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {A : Finset κ} {σMin σMax : ℝ} {Gpar : Matrix ι (Fin m) ℝ}
    (hG : IsTangentBasis g i A Gpar) :
    IsTangentMetricContracting g M J i A σMin σMax ↔
      let Jmat : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm J
      (Gparᵀ * Jmatᵀ * M (i + 1) * Jmat * Gpar - σMin ^ 2 • (Gparᵀ * M i * Gpar)).PosSemidef ∧
      (σMax ^ 2 • (Gparᵀ * M i * Gpar) - Gparᵀ * Jmatᵀ * M (i + 1) * Jmat * Gpar).PosSemidef := by
  rw [isTangentMetricContracting_iff_matrix_basis hG]
  dsimp only
  set Jmat : Matrix ι ι ℝ := Matrix.toEuclideanLin.symm J
  set B₁ : Matrix (Fin m) (Fin m) ℝ := Gparᵀ * M i * Gpar
  set B₂ : Matrix (Fin m) (Fin m) ℝ := Gparᵀ * Jmatᵀ * M (i + 1) * Jmat * Gpar
  have hHerm : ∀ {P : Matrix ι (Fin m) ℝ} {N : Matrix ι ι ℝ},
      N.IsHermitian → (Pᵀ * N * P).IsHermitian := fun {P N} hN ↦ by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.conjTranspose_eq_transpose_of_trivial N, hN.eq, Matrix.mul_assoc]
  have hB₁_herm : B₁.IsHermitian := hHerm hMi
  have hB₂_herm : B₂.IsHermitian := by
    have hB₂_eq : B₂ = (Jmat * Gpar)ᵀ * M (i + 1) * (Jmat * Gpar) := by
      simp only [B₂, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hB₂_eq]
    exact hHerm hMi1
  have hLo_herm : (B₂ - σMin ^ 2 • B₁).IsHermitian :=
    hB₂_herm.sub (hB₁_herm.smul (isSelfAdjoint_iff.mpr rfl))
  have hHi_herm : (σMax ^ 2 • B₁ - B₂).IsHermitian :=
    (hB₁_herm.smul (isSelfAdjoint_iff.mpr rfl)).sub hB₂_herm
  have hdot : ∀ (Q : Matrix (Fin m) (Fin m) ℝ) (dxStar : EuclideanSpace ℝ (Fin m)),
      star dxStar.ofLp ⬝ᵥ (Q *ᵥ dxStar.ofLp) = ⟪dxStar, Matrix.toEuclideanLin Q dxStar⟫ :=
    fun Q dxStar ↦ by
      simp [PiLp.inner_apply, dotProduct, mul_comm]
  have hpsd_iff : ∀ (Q : Matrix (Fin m) (Fin m) ℝ), Q.IsHermitian →
      (Q.PosSemidef ↔ ∀ dxStar : EuclideanSpace ℝ (Fin m),
        0 ≤ ⟪dxStar, Matrix.toEuclideanLin Q dxStar⟫) := fun Q hQ ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨fun ⟨_, h⟩ dxStar ↦ by rw [← hdot]; exact h dxStar.ofLp,
      fun h ↦ ⟨hQ, fun x ↦ ?_⟩⟩
    simpa only [hdot Q (WithLp.toLp 2 x)] using h (WithLp.toLp 2 x)
  rw [hpsd_iff _ hLo_herm, hpsd_iff _ hHi_herm, ← forall_and]
  refine forall_congr' fun dxStar ↦ ?_
  have hsub1 : ⟪dxStar, Matrix.toEuclideanLin (B₂ - σMin ^ 2 • B₁) dxStar⟫ =
      ⟪dxStar, Matrix.toEuclideanLin B₂ dxStar⟫ -
        σMin ^ 2 * ⟪dxStar, Matrix.toEuclideanLin B₁ dxStar⟫ := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right]
  have hsub2 : ⟪dxStar, Matrix.toEuclideanLin (σMax ^ 2 • B₁ - B₂) dxStar⟫ =
      σMax ^ 2 * ⟪dxStar, Matrix.toEuclideanLin B₁ dxStar⟫ -
        ⟪dxStar, Matrix.toEuclideanLin B₂ dxStar⟫ := by
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
      inner_smul_right]
  rw [hsub1, hsub2, sub_nonneg, sub_nonneg]

/-- Symmetry of the bilinear form induced by a real positive-semidefinite matrix. -/
lemma posSemidef_inner_symm [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫ = ⟪v, Matrix.toEuclideanLin A u⟫ := by
  have hadj : LinearMap.adjoint (Matrix.toEuclideanLin A) = Matrix.toEuclideanLin A := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hA.isHermitian.eq]
  nth_rw 1 [← hadj]
  rw [LinearMap.adjoint_inner_right, real_inner_comm]

/-- Nonnegativity of the quadratic form induced by a real positive-semidefinite matrix. -/
lemma posSemidef_inner_nonneg [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (z : EuclideanSpace ℝ ι) :
    0 ≤ ⟪z, Matrix.toEuclideanLin A z⟫ := by
  simpa [PiLp.inner_apply, dotProduct, mul_comm] using hA.dotProduct_mulVec_nonneg z.ofLp

/-- Cauchy–Schwarz inequality for the quadratic form induced by a positive-semidefinite matrix. -/
lemma posSemidef_cauchy_schwarz [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (u v : EuclideanSpace ℝ ι) :
    ⟪u, Matrix.toEuclideanLin A v⟫ ^ 2 ≤
      ⟪u, Matrix.toEuclideanLin A u⟫ * ⟪v, Matrix.toEuclideanLin A v⟫ := by
  let auu := ⟪u, Matrix.toEuclideanLin A u⟫
  let auv := ⟪u, Matrix.toEuclideanLin A v⟫
  let avv := ⟪v, Matrix.toEuclideanLin A v⟫
  have hquad : ∀ t : ℝ, 0 ≤ auu + 2 * t * auv + t ^ 2 * avv := fun t ↦ by
    have hnn := posSemidef_inner_nonneg hA (u + t • v)
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      posSemidef_inner_symm hA v u] at hnn
    dsimp [auu, auv, avv]; linarith
  have havv_nn : 0 ≤ avv := posSemidef_inner_nonneg hA v
  rcases eq_or_lt_of_le havv_nn with havv0 | havv_pos
  · have hauv0 : auv = 0 := by
      by_contra hne
      have hbad := hquad (-(auu + 1) / (2 * auv))
      rw [← havv0, show 2 * (-(auu + 1) / (2 * auv)) * auv = -(auu + 1) by field_simp [hne]]
        at hbad
      linarith
    rw [show ⟪u, Matrix.toEuclideanLin A v⟫ = auv from rfl, hauv0, sq, mul_zero]
    exact mul_nonneg (posSemidef_inner_nonneg hA u) havv_nn
  · have hmul := mul_nonneg havv_pos.le (hquad (-auv / avv))
    have hid : avv * (auu + 2 * (-auv / avv) * auv + (-auv / avv) ^ 2 * avv) =
        auu * avv - auv ^ 2 := by field_simp [havv_pos.ne']; ring
    linarith

/-- Upper metric contraction bound for constrained virtual displacements. -/
theorem virtual_displacement_metric_upper_bound [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A A' : Finset κ} {σMax : ℝ} (hM_psd : (M (i + 1)).PosSemidef)
    (hJ : IsTangentMetricUpperContracting g M J i A σMax)
    {dx dxNext : EuclideanSpace ℝ ι} {c : κ → ℝ} (hdx : dx ∈ activeTangentSubspace g i A)
    (hrel : dxNext = J dx + ∑ l ∈ A', c l • g (i + 1) l)
    (horth : ∀ l ∈ A', ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) (g (i + 1) l)⟫ = 0) :
    ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) dxNext⟫ ≤
      σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ := by
  have himp : ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) (∑ l ∈ A', c l • g (i + 1) l)⟫ = 0 := by
    rw [map_sum, inner_sum]
    exact Finset.sum_eq_zero fun l hl ↦ by rw [map_smul, inner_smul_right, horth l hl, mul_zero]
  have himp' :
      ⟪∑ l ∈ A', c l • g (i + 1) l, Matrix.toEuclideanLin (M (i + 1)) dxNext⟫ = 0 := by
    rw [posSemidef_inner_symm hM_psd, himp]
  have hJdx_eq : J dx = dxNext - ∑ l ∈ A', c l • g (i + 1) l := eq_sub_of_add_eq hrel.symm
  have hquad :
      ⟪J dx, Matrix.toEuclideanLin (M (i + 1)) (J dx)⟫ =
        ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) dxNext⟫ +
        ⟪∑ l ∈ A', c l • g (i + 1) l,
          Matrix.toEuclideanLin (M (i + 1)) (∑ l ∈ A', c l • g (i + 1) l)⟫ := by
    rw [hJdx_eq, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, himp, himp',
      sub_zero, zero_sub, sub_neg_eq_add]
  have hpsd_term := posSemidef_inner_nonneg hM_psd (∑ l ∈ A', c l • g (i + 1) l)
  linarith [hJ dx hdx]

/-- Two-sided metric contraction when the constraint-normal impulse vanishes. -/
theorem virtual_displacement_metric_two_sided [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {M : ℕ → Matrix ι ι ℝ}
    {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A : Finset κ} {σMin σMax : ℝ}
    (hJ : IsTangentMetricContracting g M J i A σMin σMax)
    {dx dxNext : EuclideanSpace ℝ ι} (hdx : dx ∈ activeTangentSubspace g i A)
    (hrel : dxNext = J dx) :
    σMin ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ ≤
      ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) dxNext⟫ ∧
    ⟪dxNext, Matrix.toEuclideanLin (M (i + 1)) dxNext⟫ ≤
      σMax ^ 2 * ⟪dx, Matrix.toEuclideanLin (M i) dx⟫ := by
  rw [hrel]; exact hJ dx hdx

/-- Telescoping finite sum of differences in an additive commutative group. -/
lemma fin_sum_sub_vec {E : Type*} [AddCommGroup E] {K : ℕ} (a : Fin (K + 1) → E) :
    ∑ r : Fin K, (a r.succ - a r.castSucc) = a (Fin.last K) - a 0 := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j ↦ a j.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at h ⊢
    change ∑ x : Fin K, (a x.castSucc.succ - a x.castSucc.castSucc) +
        (a (Fin.last (K + 1)) - a (Fin.last K).castSucc) = a (Fin.last (K + 1)) - a 0
    rw [h]; abel

/-- Piecewise-$C^1$ path-integral contraction lemma along a partition
$0 = t_0 \le \dots \le t_K = 1$. -/
theorem path_integral_contraction [Fintype ι] {K : ℕ}
    (φ φ' : ℝ → EuclideanSpace ℝ ι) (t : Fin (K + 1) → ℝ)
    (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1) (ht_mono : Monotone t) {C : ℝ}
    (hderiv : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ),
      HasDerivWithinAt φ (φ' s) (Set.Icc (t r.castSucc) (t r.succ)) s)
    (hbound : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ), ‖φ' s‖ ≤ C) :
    ‖φ 1 - φ 0‖ ≤ C := by
  have htel : φ 1 - φ 0 = ∑ r : Fin K, (φ (t r.succ) - φ (t r.castSucc)) := by
    rw [fin_sum_sub_vec (fun j ↦ φ (t j)), ht0, htK]
  rw [htel]
  calc
    ‖∑ r : Fin K, (φ (t r.succ) - φ (t r.castSucc))‖
        ≤ ∑ r : Fin K, ‖φ (t r.succ) - φ (t r.castSucc)‖ := norm_sum_le _ _
    _ ≤ ∑ r : Fin K, C * (t r.succ - t r.castSucc) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hle : t r.castSucc ≤ t r.succ := ht_mono (Fin.castSucc_le_succ r)
      have hseg :=
        (convex_Icc (t r.castSucc) (t r.succ)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (hderiv r) (hbound r) (Set.left_mem_Icc.mpr hle) (Set.right_mem_Icc.mpr hle)
      rwa [Real.norm_of_nonneg (sub_nonneg.mpr hle)] at hseg
    _ = C * ∑ r : Fin K, (t r.succ - t r.castSucc) := by rw [← Finset.mul_sum]
    _ = C * (t (Fin.last K) - t 0) := by rw [fin_sum_sub_vec t]
    _ = C := by rw [htK, ht0]; ring

/-- Tangent-subspace Euclidean operator norm bound from `IsTangentMetricUpperContracting` with
unit metric. -/
lemma norm_fderiv_le_of_tangent [Fintype ι] [DecidableEq ι]
    {g : ℕ → κ → EuclideanSpace ℝ ι} {J : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι}
    {i : ℕ} {A : Finset κ} {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hJ : IsTangentMetricUpperContracting g (fun _ ↦ 1) J i A σMax)
    {v : EuclideanSpace ℝ ι} (hv : v ∈ activeTangentSubspace g i A) :
    ‖J v‖ ≤ σMax * ‖v‖ := by
  have h2 := hJ v hv
  have hone : ∀ w : EuclideanSpace ℝ ι,
      ⟪w, Matrix.toEuclideanLin (1 : Matrix ι ι ℝ) w⟫ = ‖w‖ ^ 2 := fun w ↦ by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  rw [hone (J v), hone v] at h2
  have hsq : ‖J v‖ ^ 2 ≤ (σMax * ‖v‖) ^ 2 := by
    linarith [show σMax ^ 2 * ‖v‖ ^ 2 = (σMax * ‖v‖) ^ 2 by ring]
  nlinarith [norm_nonneg (J v), mul_nonneg hσ (norm_nonneg v)]

/-- Piecewise-$C^1$ path contraction along tangent trajectories inside `feasibleSet g h i`:
under Euclidean tangent contraction, $\|{\bf f}(\varphi(1), i) - {\bf f}(\varphi(0), i)\| \le
\sigma_{\max} C$ when $\|\varphi'(s)\| \le C$. -/
theorem piecewise_path_constrained_contraction [Fintype ι] [DecidableEq ι] [Fintype κ] {K : ℕ}
    {f : EuclideanSpace ℝ ι → ℕ → EuclideanSpace ℝ ι}
    {g : ℕ → κ → EuclideanSpace ℝ ι} {h : ℕ → κ → ℝ}
    {i : ℕ} {σMax : ℝ} (hσ : 0 ≤ σMax)
    (hf_diff : ∀ z : EuclideanSpace ℝ ι,
      IsFeasibleState g h i z → DifferentiableAt ℝ (fun w ↦ f w i) z)
    (hJ : ∀ z : EuclideanSpace ℝ ι, IsFeasibleState g h i z →
      IsTangentMetricUpperContracting g (fun _ ↦ 1) (fderiv ℝ (fun w ↦ f w i) z)
        i (activeConstraints g h i z) σMax)
    (φ φ' : ℝ → EuclideanSpace ℝ ι) (t : Fin (K + 1) → ℝ)
    (ht0 : t 0 = 0) (htK : t (Fin.last K) = 1) (ht_mono : Monotone t)
    (hφ_feas : ∀ s ∈ Set.Icc (0 : ℝ) 1, IsFeasibleState g h i (φ s))
    (hderiv : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ),
      HasDerivWithinAt φ (φ' s) (Set.Icc (t r.castSucc) (t r.succ)) s)
    (htang : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ),
      φ' s ∈ activeTangentSubspace g i (activeConstraints g h i (φ s)))
    {C : ℝ} (hbound : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ), ‖φ' s‖ ≤ C) :
    ‖f (φ 1) i - f (φ 0) i‖ ≤ σMax * C := by
  have hs_Icc : ∀ r : Fin K, ∀ s ∈ Set.Icc (t r.castSucc) (t r.succ), s ∈ Set.Icc (0 : ℝ) 1 :=
    fun r s hs ↦ ⟨ht0 ▸ (ht_mono (Fin.zero_le r.castSucc)).trans hs.1,
      hs.2.trans ((ht_mono (Fin.le_last r.succ)).trans_eq htK)⟩
  refine path_integral_contraction (fun s ↦ f (φ s) i)
    (fun s ↦ fderiv ℝ (fun w ↦ f w i) (φ s) (φ' s)) t ht0 htK ht_mono
    (fun r s hs ↦ (hf_diff (φ s) (hφ_feas s (hs_Icc r s hs))).hasFDerivAt.comp_hasDerivWithinAt s
      (hderiv r s hs))
    (fun r s hs ↦ (norm_fderiv_le_of_tangent hσ (hJ (φ s) (hφ_feas s (hs_Icc r s hs)))
      (htang r s hs)).trans (mul_le_mul_of_nonneg_left (hbound r s hs) hσ))

/-- For any positive-semidefinite constant metric ${\bf M}$, the ${\bf M}$-length of any $C^1$
curve $\gamma : [0, 1] \to \mathbb{R}^n$ connecting ${\bf x}_1 = \gamma(0)$ to
${\bf x}_2 = \gamma(1)$ is at least the straight-line ${\bf M}$-distance
$\sqrt{\langle {\bf x}_2 - {\bf x}_1, {\bf M} ({\bf x}_2 - {\bf x}_1) \rangle}$
(Theorem 1, `MinMaxNetworks.tex:370`). -/
theorem metric_path_integral_ge_norm [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {x₁ x₂ : EuclideanSpace ℝ ι} {γ : ℝ → EuclideanSpace ℝ ι}
    (hγ : ContDiff ℝ (1 : ℕ∞) γ) (hγ0 : γ 0 = x₁) (hγ1 : γ 1 = x₂) :
    Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin M (x₂ - x₁)⟫ ≤
      ∫ s in (0 : ℝ)..1, Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin M (deriv γ s)⟫ := by
  let w := x₂ - x₁
  set r := Real.sqrt ⟪w, Matrix.toEuclideanLin M w⟫
  by_cases hr0 : r = 0
  · rw [hr0]
    exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      fun s _ ↦ Real.sqrt_nonneg _
  · have hr_pos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
    let Mclm : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
      (Matrix.toEuclideanLin M).toContinuousLinearMap
    let L : EuclideanSpace ℝ ι →L[ℝ] ℝ := (innerSL ℝ w).comp Mclm
    let ψ : ℝ → ℝ := fun s ↦ L (γ s)
    let q : ℝ → ℝ := fun s ↦ Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin M (deriv γ s)⟫
    have hγ'_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
    have hγ_diff : Differentiable ℝ γ := hγ.differentiable (by decide)
    have hL_cont : Continuous (fun s : ℝ ↦ L (deriv γ s)) := L.continuous.comp hγ'_cont
    have hq_cont : Continuous q :=
      (hγ'_cont.inner (Mclm.continuous.comp hγ'_cont)).sqrt
    have hftc : (∫ s in (0 : ℝ)..1, L (deriv γ s)) = r ^ 2 := by
      have hderiv : ∀ s : ℝ, HasDerivAt ψ (L (deriv γ s)) s := fun s ↦
        L.hasFDerivAt.comp_hasDerivAt s (hγ_diff s).hasDerivAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hL_cont.intervalIntegrable 0 1)]
      have hsub : ψ 1 - ψ 0 = ⟪w, Matrix.toEuclideanLin M w⟫ := by
        simp only [ψ, hγ1, hγ0, ← map_sub]
        rfl
      rw [hsub, Real.sq_sqrt (posSemidef_inner_nonneg hM w)]
    have hpt : ∀ s : ℝ, L (deriv γ s) ≤ r * q s := fun s ↦ by
      have hcs := posSemidef_cauchy_schwarz hM w (deriv γ s)
      have hsq_r : r ^ 2 = ⟪w, Matrix.toEuclideanLin M w⟫ :=
        Real.sq_sqrt (posSemidef_inner_nonneg hM w)
      have hsq_q : q s ^ 2 = ⟪deriv γ s, Matrix.toEuclideanLin M (deriv γ s)⟫ :=
        Real.sq_sqrt (posSemidef_inner_nonneg hM (deriv γ s))
      have hle_sq : (L (deriv γ s)) ^ 2 ≤ (r * q s) ^ 2 := by
        rw [mul_pow, hsq_r, hsq_q]
        exact hcs
      have hrq_nn : 0 ≤ r * q s := mul_nonneg hr_pos.le (Real.sqrt_nonneg _)
      exact (abs_le_of_sq_le_sq' hle_sq hrq_nn).2
    have hmono := intervalIntegral.integral_mono (μ := MeasureTheory.volume)
      (by norm_num : (0 : ℝ) ≤ 1)
      (hL_cont.intervalIntegrable 0 1)
      ((continuous_const.mul hq_cont).intervalIntegrable 0 1) hpt
    rw [hftc] at hmono
    change r ^ 2 ≤ ∫ s in (0 : ℝ)..1, r * q s at hmono
    rw [intervalIntegral.integral_const_mul] at hmono
    have hmul : r * r ≤ r * ∫ s in (0 : ℝ)..1, q s := by
      linarith [show r * r = r ^ 2 by ring]
    exact le_of_mul_le_mul_left hmul hr_pos

/-- For any positive-semidefinite constant metric ${\bf M}$, the straight-line path
$\gamma(s) = (1 - s){\bf x}_1 + s {\bf x}_2$ achieves the ${\bf M}$-distance
$\sqrt{\langle {\bf x}_2 - {\bf x}_1, {\bf M} ({\bf x}_2 - {\bf x}_1) \rangle}$, and this
value is the exact minimum (`IsLeast`) of the ${\bf M}$-path integral over all $C^1$ curves
connecting ${\bf x}_1$ to ${\bf x}_2$ (Theorem 1,
`MinMaxNetworks.tex:370`). -/
theorem metric_geodesic_distance_eq_norm [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x₁ x₂ : EuclideanSpace ℝ ι) :
    let γ : ℝ → EuclideanSpace ℝ ι := fun s ↦ (1 - s) • x₁ + s • x₂
    (∫ s in (0 : ℝ)..1, Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin M (deriv γ s)⟫) =
      Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin M (x₂ - x₁)⟫ ∧
    IsLeast
      {L : ℝ | ∃ η : ℝ → EuclideanSpace ℝ ι,
        ContDiff ℝ (1 : ℕ∞) η ∧ η 0 = x₁ ∧ η 1 = x₂ ∧
        L = ∫ s in (0 : ℝ)..1, Real.sqrt ⟪deriv η s, Matrix.toEuclideanLin M (deriv η s)⟫}
      (Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin M (x₂ - x₁)⟫) := by
  intro γ
  have hγ_deriv : ∀ s : ℝ, deriv γ s = x₂ - x₁ := fun s ↦ by
    have h1 := ((hasDerivAt_id s).const_sub (1 : ℝ)).smul_const x₁
    have h2 := (hasDerivAt_id s).smul_const x₂
    have hadd := h1.add h2
    have hfn : ((fun y ↦ (1 - id y) • x₁) + fun y ↦ id y • x₂) = γ := rfl
    have hder : (-1 : ℝ) • x₁ + (1 : ℝ) • x₂ = x₂ - x₁ := by
      rw [neg_smul, one_smul, one_smul, neg_add_eq_sub]
    rw [hfn, hder] at hadd
    exact hadd.deriv
  have hint :
      (∫ s in (0 : ℝ)..1, Real.sqrt ⟪deriv γ s, Matrix.toEuclideanLin M (deriv γ s)⟫) =
        Real.sqrt ⟪x₂ - x₁, Matrix.toEuclideanLin M (x₂ - x₁)⟫ := by
    simp_rw [hγ_deriv]
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hγ_cd : ContDiff ℝ (1 : ℕ∞) γ :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  refine ⟨hint, ⟨γ, hγ_cd, by simp [γ], by simp [γ], hint.symm⟩, ?_⟩
  rintro _ ⟨η, hη, hη0, hη1, rfl⟩
  exact metric_path_integral_ge_norm hM hη hη0 hη1

end TangentAndMetric

end Papers.arxiv_2306_09253
