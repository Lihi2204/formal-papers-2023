module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Kolar-Požun, Mitja Jančič, Miha
   Rot, Gregor Kosec, "Oscillatory behaviour of the RBF-FD approximation accuracy under
   increasing stencil size", arXiv:2303.02252, https://arxiv.org/abs/2303.02252, DOI:
   https://doi.org/10.1007/978-3-031-36027-5_40. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.RbfFd
public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Planar Disk Poisson Problem, Nearest-Neighbour Stencils, and Cubic PHS RBF-FD

This module formalizes the geometric domain, analytical benchmark Poisson boundary-value problem,
nearest-neighbour stencil selection, and cubic polyharmonic spline (PHS) RBF-FD discretization
from Sections 1--3 of Kolar-Požun, Jančič, Rot, and Kosec, *Oscillatory behaviour of the RBF-FD
approximation accuracy under increasing stencil size* (`arXiv:2303.02252`):

1. **Planar disk domain and two-region radial decomposition**: the closed disk
   $\Omega = \{\mathbf{x} \in \mathbb{R}^2 : \|\mathbf{x} - (0.5, 0.5)\| \le 0.5\}$
   (`poissonDisk`), its topological interior $\mathring{\Omega}$, boundary $\partial\Omega$,
   compactness, convexity, coordinate box bounds $[0, 1]^2$, and the two-region partition into
   `interiorCoreRegion` ($\|\mathbf{x} - (0.5, 0.5)\| \le 0.4$) and `nearBoundaryRegion`
   ($\|\mathbf{x} - (0.5, 0.5)\| > 0.4$).
2. **Analytical benchmark Poisson problem and classical uniqueness**: the benchmark solution
   $u(x, y) = \sin(\pi x)\sin(\pi y)$ (`analyticSolution`) and forcing
   $f(x, y) = -2\pi^2\sin(\pi x)\sin(\pi y)$ (`poissonForcing`), $C^\infty$ regularity, the exact
   Euclidean PDE $\Delta u = f$ (`laplacian_analyticSolution`), sign/extremum properties on
   $\Omega$, and classical Dirichlet uniqueness (`eqOn_poissonDisk_analyticSolution_of_dirichlet`).
3. **$n$-nearest-neighbour stencils and two-region stencil assignment**: the predicate
   `IsNearestNeighbourStencil`, unconditional existence for $n \le |\kappa|$, center membership
   for $n \ge 1$, uniqueness under a strict radial gap, stencil radius monotonicity in $n$, and
   the two-region stencil-size selector `regionStencilSize`.
4. **Cubic PHS ($\phi(r) = r^3$, $m = 3$) RBF-FD discretization and $O(h^2)$ consistency**: local
   stencil weights `cubicPhsStencilWeights`, sparse row weights `cubicPhsRowWeights`, discrete
   Laplacian `discreteCubicPhsLaplacian`, saddle-point invertibility and exact reproduction of
   degree-3 polynomials, global sparse collocation matrix `poissonCollocationMatrix` and right-hand
   side `poissonCollocationRhs` with row-sparsity bounds, and the $O(h^2)$ stencil-refinement
   truncation bound with stencil-dependent proportionality constant
   (`abs_cubicPhsLaplacian_sub_laplacian_le` and
   `exists_cubicPhsLaplacian_analyticSolution_error_le_sq`).

## Main declarations

* Domain and regions: `poissonCenter`, `poissonDisk`, `interior_poissonDisk`,
  `frontier_poissonDisk`, `nearBoundaryRegion`, `interiorCoreRegion`,
  `nearBoundaryRegion_union_interiorCoreRegion`, `disjoint_nearBoundaryRegion_interiorCoreRegion`.
* Poisson benchmark: `analyticSolution`, `poissonForcing`, `laplacian_analyticSolution`,
  `eqOn_poissonDisk_analyticSolution_of_dirichlet`.
* Stencils: `IsNearestNeighbourStencil`, `exists_isNearestNeighbourStencil`,
  `mem_self_of_isNearestNeighbourStencil`, `eq_of_isNearestNeighbourStencil_of_strict_gap`,
  `stencilRadius`, `stencilRadius_mono_of_isNearestNeighbourStencil`, `regionStencilSize`.
* Cubic PHS RBF-FD and convergence: `cubicPhsProfile_eq`, `ten_le_card_of_cubicUnisolvent`,
  `cubicPhsStencilWeights`, `cubicPhsRowWeights`, `discreteCubicPhsLaplacian`,
  `isUnit_cubicPhsSaddleMatrix_iff`, `discreteCubicPhsLaplacian_eq_laplacian_of_mem_cubicPoly`,
  `poissonCollocationMatrix`, `poissonCollocationRhs`,
  `card_support_row_poissonCollocationMatrix_le_of_mem_interior`,
  `abs_cubicPhsLaplacian_sub_laplacian_le`,
  `exists_cubicPhsLaplacian_analyticSolution_error_le_sq`.

## Source correspondence

`paper.tex`:
* Section 2 (lines 46, 53, 81) and Section 3 (line 108, Figure 4): `poissonCenter`,
  `poissonDisk`, `nearBoundaryRegion`, `interiorCoreRegion`, `regionStencilSize`.
* Section 2 (Equation (1), lines 42--60, Figure 1): `analyticSolution`,
  `poissonForcing`, `laplacian_analyticSolution`,
  `eqOn_poissonDisk_analyticSolution_of_dirichlet`.
* Section 1 (line 32) and Section 2 (line 56): `IsNearestNeighbourStencil`,
  `exists_isNearestNeighbourStencil`, `stencilRadius`,
  `stencilRadius_mono_of_isNearestNeighbourStencil`.
* Section 1 (lines 34--36), Section 2 (lines 56--57), and Section 3 (line 99, Figure 2):
  `cubicPhsProfile_eq`, `ten_le_card_of_cubicUnisolvent`, `cubicPhsStencilWeights`,
  `discreteCubicPhsLaplacian`, `poissonCollocationMatrix`, `poissonCollocationRhs`,
  `abs_cubicPhsLaplacian_sub_laplacian_le`,
  `exists_cubicPhsLaplacian_analyticSolution_error_le_sq`.
-/

@[expose] public section

open Function Matrix Set Filter Topology InnerProductSpace Laplacian
open scoped Matrix InnerProductSpace ContDiff

namespace Papers.arxiv_2303_02252

/-! ### 1. Planar Disk Domain and Two-Region Decomposition -/

section Domain

/-- Center $(1/2, 1/2)$ of the unit-diameter planar disk $\Omega \subset \mathbb{R}^2$. -/
noncomputable def poissonCenter : EuclideanSpace ℝ (Fin 2) :=
  !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)]

/-- Definitional formula for `poissonCenter`. -/
theorem poissonCenter_def : poissonCenter = !₂[(1 / 2 : ℝ), (1 / 2 : ℝ)] := rfl

/-- First coordinate of `poissonCenter`. -/
@[simp, grind =]
theorem poissonCenter_apply_zero : poissonCenter 0 = (1 / 2 : ℝ) := rfl

/-- Second coordinate of `poissonCenter`. -/
@[simp, grind =]
theorem poissonCenter_apply_one : poissonCenter 1 = (1 / 2 : ℝ) := rfl

/-- Every coordinate of `poissonCenter` equals `1 / 2`. -/
theorem poissonCenter_apply (i : Fin 2) : poissonCenter i = (1 / 2 : ℝ) := by
  fin_cases i <;> rfl

/-- The closed planar disk $\Omega = \{x \in \mathbb{R}^2 : \|x - (1/2, 1/2)\| \le 1/2\}$. -/
def poissonDisk : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ‖x - poissonCenter‖ ≤ (1 / 2 : ℝ)}

/-- Definitional formula for `poissonDisk`. -/
theorem poissonDisk_def :
    poissonDisk = {x : EuclideanSpace ℝ (Fin 2) | ‖x - poissonCenter‖ ≤ (1 / 2 : ℝ)} := rfl

/-- Membership characterization of `poissonDisk`. -/
@[simp, grind =]
theorem mem_poissonDisk_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ poissonDisk ↔ ‖x - poissonCenter‖ ≤ (1 / 2 : ℝ) := Iff.rfl

/-- `poissonDisk` as a closed metric ball centered at `poissonCenter` of radius `1 / 2`. -/
theorem poissonDisk_eq_closedBall :
    poissonDisk = Metric.closedBall poissonCenter (1 / 2 : ℝ) := by
  ext x
  simp [Metric.mem_closedBall, dist_eq_norm]

/-- The topological interior of `poissonDisk` is the open ball of radius `1 / 2` around
`poissonCenter`. -/
@[simp]
theorem interior_poissonDisk :
    interior poissonDisk = Metric.ball poissonCenter (1 / 2 : ℝ) := by
  rw [poissonDisk_eq_closedBall, interior_closedBall _ (by norm_num)]

/-- The topological frontier of `poissonDisk` is the sphere of radius `1 / 2` around
`poissonCenter`. -/
@[simp]
theorem frontier_poissonDisk :
    frontier poissonDisk = Metric.sphere poissonCenter (1 / 2 : ℝ) := by
  rw [poissonDisk_eq_closedBall, frontier_closedBall _ (by norm_num)]

/-- The closure of `interior poissonDisk` equals `poissonDisk`. -/
theorem closure_interior_poissonDisk : closure (interior poissonDisk) = poissonDisk := by
  rw [interior_poissonDisk, poissonDisk_eq_closedBall, closure_ball _ (by norm_num)]

/-- The frontier of `interior poissonDisk` equals `frontier poissonDisk`. -/
theorem frontier_interior_poissonDisk :
    frontier (interior poissonDisk) = frontier poissonDisk := by
  rw [interior_poissonDisk, frontier_poissonDisk, frontier_ball _ (by norm_num)]

/-- Decomposition of `poissonDisk` into its interior and frontier. -/
theorem poissonDisk_eq_interior_union_frontier :
    poissonDisk = interior poissonDisk ∪ frontier poissonDisk := by
  rw [interior_poissonDisk, frontier_poissonDisk, Metric.ball_union_sphere,
    ← poissonDisk_eq_closedBall]

/-- The interior and frontier of `poissonDisk` are disjoint. -/
theorem disjoint_interior_frontier_poissonDisk :
    Disjoint (interior poissonDisk) (frontier poissonDisk) :=
  disjoint_interior_frontier

/-- `poissonDisk` is convex over $\mathbb{R}$. -/
theorem convex_poissonDisk : Convex ℝ poissonDisk := by
  rw [poissonDisk_eq_closedBall]
  exact convex_closedBall _ _

/-- `poissonDisk` is compact. -/
theorem isCompact_poissonDisk : IsCompact poissonDisk := by
  rw [poissonDisk_eq_closedBall]
  exact isCompact_closedBall _ _

/-- `poissonCenter` lies in `interior poissonDisk`. -/
theorem poissonCenter_mem_interior_poissonDisk : poissonCenter ∈ interior poissonDisk := by
  rw [interior_poissonDisk]
  exact Metric.mem_ball_self (by norm_num)

/-- `interior poissonDisk` is nonempty. -/
theorem nonempty_interior_poissonDisk : (interior poissonDisk).Nonempty :=
  ⟨poissonCenter, poissonCenter_mem_interior_poissonDisk⟩

/-- Every point of `poissonDisk` has coordinates in $[0, 1]$. -/
theorem apply_mem_Icc_of_mem_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ poissonDisk) (i : Fin 2) : x i ∈ Set.Icc (0 : ℝ) 1 := by
  have hnorm : ‖(x - poissonCenter) i‖ ≤ ‖x - poissonCenter‖ :=
    PiLp.norm_apply_le (x - poissonCenter) i
  have hle : |x i - (1 / 2 : ℝ)| ≤ (1 / 2 : ℝ) := by
    have h1 : |x i - (1 / 2 : ℝ)| = ‖(x - poissonCenter) i‖ := by
      simp [PiLp.sub_apply, poissonCenter_apply, Real.norm_eq_abs]
    exact h1.symm ▸ hnorm.trans (mem_poissonDisk_iff.mp hx)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hle
  exact ⟨by linarith, by linarith⟩

/-- First coordinate enclosure $x_0 \in [0, 1]$ on `poissonDisk`. -/
theorem zero_mem_Icc_of_mem_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ poissonDisk) : x 0 ∈ Set.Icc (0 : ℝ) 1 :=
  apply_mem_Icc_of_mem_poissonDisk hx 0

/-- Second coordinate enclosure $x_1 \in [0, 1]$ on `poissonDisk`. -/
theorem one_mem_Icc_of_mem_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ poissonDisk) : x 1 ∈ Set.Icc (0 : ℝ) 1 :=
  apply_mem_Icc_of_mem_poissonDisk hx 1

/-- Every point of `interior poissonDisk` has coordinates in $(0, 1)$. -/
theorem apply_mem_Ioo_of_mem_interior_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior poissonDisk) (i : Fin 2) : x i ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [interior_poissonDisk, Metric.mem_ball, dist_eq_norm] at hx
  have hnorm : ‖(x - poissonCenter) i‖ ≤ ‖x - poissonCenter‖ :=
    PiLp.norm_apply_le (x - poissonCenter) i
  have hlt : |x i - (1 / 2 : ℝ)| < (1 / 2 : ℝ) := by
    have h1 : |x i - (1 / 2 : ℝ)| = ‖(x - poissonCenter) i‖ := by
      simp [PiLp.sub_apply, poissonCenter_apply, Real.norm_eq_abs]
    exact h1.symm ▸ hnorm.trans_lt hx
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlt
  exact ⟨by linarith, by linarith⟩

/-- First coordinate enclosure $x_0 \in (0, 1)$ on `interior poissonDisk`. -/
theorem zero_mem_Ioo_of_mem_interior_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior poissonDisk) : x 0 ∈ Set.Ioo (0 : ℝ) 1 :=
  apply_mem_Ioo_of_mem_interior_poissonDisk hx 0

/-- Second coordinate enclosure $x_1 \in (0, 1)$ on `interior poissonDisk`. -/
theorem one_mem_Ioo_of_mem_interior_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior poissonDisk) : x 1 ∈ Set.Ioo (0 : ℝ) 1 :=
  apply_mem_Ioo_of_mem_interior_poissonDisk hx 1

/-- The near-boundary annulus $\{x \in \Omega : 2 / 5 < \|x - (1/2, 1/2)\|\}$. -/
def nearBoundaryRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ poissonDisk | (2 / 5 : ℝ) < ‖x - poissonCenter‖}

/-- Definitional formula for `nearBoundaryRegion`. -/
theorem nearBoundaryRegion_def :
    nearBoundaryRegion =
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ poissonDisk ∧ (2 / 5 : ℝ) < ‖x - poissonCenter‖} :=
  rfl

/-- Membership characterization of `nearBoundaryRegion`. -/
@[simp, grind =]
theorem mem_nearBoundaryRegion_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ nearBoundaryRegion ↔ x ∈ poissonDisk ∧ (2 / 5 : ℝ) < ‖x - poissonCenter‖ := Iff.rfl

/-- The interior core disk $\{x \in \Omega : \|x - (1/2, 1/2)\| \le 2 / 5\}$. -/
def interiorCoreRegion : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x ∈ poissonDisk | ‖x - poissonCenter‖ ≤ (2 / 5 : ℝ)}

/-- Definitional formula for `interiorCoreRegion`. -/
theorem interiorCoreRegion_def :
    interiorCoreRegion =
      {x : EuclideanSpace ℝ (Fin 2) | x ∈ poissonDisk ∧ ‖x - poissonCenter‖ ≤ (2 / 5 : ℝ)} :=
  rfl

/-- Membership characterization of `interiorCoreRegion`. -/
@[simp, grind =]
theorem mem_interiorCoreRegion_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ interiorCoreRegion ↔ x ∈ poissonDisk ∧ ‖x - poissonCenter‖ ≤ (2 / 5 : ℝ) := Iff.rfl

/-- `interiorCoreRegion` equals the closed ball of radius `2 / 5` around `poissonCenter`. -/
theorem interiorCoreRegion_eq_closedBall :
    interiorCoreRegion = Metric.closedBall poissonCenter (2 / 5 : ℝ) := by
  ext x
  simp only [mem_interiorCoreRegion_iff, mem_poissonDisk_iff, Metric.mem_closedBall, dist_eq_norm]
  constructor
  · exact fun h ↦ h.2
  · intro h
    exact ⟨h.trans (by norm_num), h⟩

/-- `interiorCoreRegion` is contained in `interior poissonDisk`. -/
theorem interiorCoreRegion_subset_interior_poissonDisk :
    interiorCoreRegion ⊆ interior poissonDisk := by
  intro x hx
  rw [interior_poissonDisk, Metric.mem_ball, dist_eq_norm]
  exact ((mem_interiorCoreRegion_iff.mp hx).2).trans_lt (by norm_num)

/-- `frontier poissonDisk` is contained in `nearBoundaryRegion`. -/
theorem frontier_poissonDisk_subset_nearBoundaryRegion :
    frontier poissonDisk ⊆ nearBoundaryRegion := by
  intro x hx
  rw [frontier_poissonDisk, Metric.mem_sphere, dist_eq_norm] at hx
  refine ⟨mem_poissonDisk_iff.mpr hx.le, ?_⟩
  linarith

/-- Union of `nearBoundaryRegion` and `interiorCoreRegion` covers `poissonDisk`. -/
theorem nearBoundaryRegion_union_interiorCoreRegion :
    nearBoundaryRegion ∪ interiorCoreRegion = poissonDisk := by
  ext x
  simp only [Set.mem_union, mem_nearBoundaryRegion_iff, mem_interiorCoreRegion_iff]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro hx
    rcases lt_or_ge (2 / 5 : ℝ) ‖x - poissonCenter‖ with hlt | hle
    · exact Or.inl ⟨hx, hlt⟩
    · exact Or.inr ⟨hx, hle⟩

/-- `nearBoundaryRegion` and `interiorCoreRegion` are disjoint. -/
theorem disjoint_nearBoundaryRegion_interiorCoreRegion :
    Disjoint nearBoundaryRegion interiorCoreRegion := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hgt := (mem_nearBoundaryRegion_iff.mp hx1).2
  have hle := (mem_interiorCoreRegion_iff.mp hx2).2
  linarith

end Domain

/-! ### 2. Analytical Benchmark Poisson Problem and Classical Uniqueness -/

section PoissonBenchmark

/-- Benchmark analytical solution $u(x_0, x_1) = \sin(\pi x_0)\sin(\pi x_1)$ on $\mathbb{R}^2$. -/
noncomputable def analyticSolution (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional formula for `analyticSolution`. -/
theorem analyticSolution_def :
    analyticSolution = fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Evaluation formula for `analyticSolution`. -/
theorem analyticSolution_apply (x : EuclideanSpace ℝ (Fin 2)) :
    analyticSolution x = Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Benchmark Poisson forcing $f(x_0, x_1) = -2\pi^2 \sin(\pi x_0)\sin(\pi x_1)$ on
$\mathbb{R}^2$. -/
noncomputable def poissonForcing (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1)

/-- Definitional formula for `poissonForcing`. -/
theorem poissonForcing_def :
    poissonForcing = fun x : EuclideanSpace ℝ (Fin 2) ↦
      -2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) := rfl

/-- Evaluation formula for `poissonForcing`. -/
theorem poissonForcing_apply (x : EuclideanSpace ℝ (Fin 2)) :
    poissonForcing x = -2 * Real.pi ^ 2 * Real.sin (Real.pi * x 0) * Real.sin (Real.pi * x 1) :=
  rfl

/-- `poissonForcing` is the constant multiple $-2\pi^2$ of `analyticSolution`. -/
theorem poissonForcing_eq_mul_analyticSolution (x : EuclideanSpace ℝ (Fin 2)) :
    poissonForcing x = (-2 * Real.pi ^ 2) * analyticSolution x := by
  simp only [poissonForcing_apply, analyticSolution_apply]
  ring

/-- `analyticSolution` is $C^\infty$ smooth everywhere on $\mathbb{R}^2$. -/
theorem contDiff_analyticSolution : ContDiff ℝ ∞ analyticSolution := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hp0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * x 0) :=
    contDiff_const.mul (p0.contDiff (n := ∞))
  have hp1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * x 1) :=
    contDiff_const.mul (p1.contDiff (n := ∞))
  exact (Real.contDiff_sin.comp hp0).mul (Real.contDiff_sin.comp hp1)

/-- `poissonForcing` is $C^\infty$ smooth everywhere on $\mathbb{R}^2$. -/
theorem contDiff_poissonForcing : ContDiff ℝ ∞ poissonForcing := by
  have hfun : poissonForcing = fun x ↦ (-2 * Real.pi ^ 2) * analyticSolution x :=
    funext poissonForcing_eq_mul_analyticSolution
  rw [hfun]
  exact contDiff_const.mul contDiff_analyticSolution

private lemma hasFDerivAt_sin_pi_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * z i))
      ((Real.pi * Real.cos (Real.pi * y i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * z i)
      (Real.pi • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul Real.pi
  have hsin : HasDerivAt Real.sin (Real.cos (Real.pi * y i)) (Real.pi * y i) :=
    Real.hasDerivAt_sin (Real.pi * y i)
  have heq : (Real.pi * Real.cos (Real.pi * y i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      Real.cos (Real.pi * y i) • Real.pi •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [smul_smul, mul_comm]
  rw [heq]
  exact hsin.comp_hasFDerivAt y hp

private lemma hasFDerivAt_cos_pi_proj (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * z i))
      ((-Real.pi * Real.sin (Real.pi * y i)) •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y := by
  have hp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.pi * z i)
      (Real.pi • (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) i :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.const_mul Real.pi
  have hcos : HasDerivAt Real.cos (-Real.sin (Real.pi * y i)) (Real.pi * y i) :=
    Real.hasDerivAt_cos (Real.pi * y i)
  have heq : (-Real.pi * Real.sin (Real.pi * y i)) •
      (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) =
      (-Real.sin (Real.pi * y i)) • Real.pi •
        (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    rw [smul_smul]
    congr 1
    ring
  rw [heq]
  exact hcos.comp_hasFDerivAt y hp

private lemma proj_basisFun (i j : Fin 2) :
    (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (EuclideanSpace.basisFun (Fin 2) ℝ j) = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.basisFun_apply]

/-- **Exact planar Poisson identity**: $\Delta u(x) = f(x)$ everywhere on $\mathbb{R}^2$. -/
theorem laplacian_analyticSolution (x : EuclideanSpace ℝ (Fin 2)) :
    Δ analyticSolution x = poissonForcing x := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h2 : ContDiff ℝ 2 analyticSolution :=
    contDiff_analyticSolution.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)
  have hdiff2 : DifferentiableAt ℝ (fderiv ℝ analyticSolution) x :=
    (h2.contDiffAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff2]
  have hfderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ analyticSolution y =
        (Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) •
          (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := by
    intro y
    have hm := (hasFDerivAt_sin_pi_proj 0 y).mul (hasFDerivAt_sin_pi_proj 1 y)
    have hfn : analyticSolution =
        (fun z ↦ Real.sin (Real.pi * z 0)) * (fun z ↦ Real.sin (Real.pi * z 1)) := rfl
    rw [hfn, hm.fderiv]
    ext v
    change Real.sin (Real.pi * y 0) * ((Real.pi * Real.cos (Real.pi * y 1)) * v 1) +
        Real.sin (Real.pi * y 1) * ((Real.pi * Real.cos (Real.pi * y 0)) * v 0) =
        (Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) * v 0 +
        (Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) * v 1
    ring
  have hdir0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ analyticSolution y (b 0)) =
      fun y ↦ Real.pi * (((fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * z 0)) *
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * z 1))) y) := by
    ext y
    rw [hfderiv y]
    change ((Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (b 0) +
      ((Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (b 0) = _
    dsimp [b]
    simp only [smul_apply, smul_eq_mul, proj_basisFun]
    norm_num
    ring
  have hdir1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ analyticSolution y (b 1)) =
      fun y ↦ Real.pi * (((fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (Real.pi * z 0)) *
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (Real.pi * z 1))) y) := by
    ext y
    rw [hfderiv y]
    change ((Real.pi * Real.cos (Real.pi * y 0) * Real.sin (Real.pi * y 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (b 1) +
      ((Real.pi * Real.sin (Real.pi * y 0) * Real.cos (Real.pi * y 1)) •
        (EuclideanSpace.proj (𝕜 := ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) (b 1) = _
    dsimp [b]
    simp only [smul_apply, smul_eq_mul, proj_basisFun]
    norm_num
    ring
  have hd0 := ((hasFDerivAt_cos_pi_proj 0 x).mul (hasFDerivAt_sin_pi_proj 1 x)).const_mul Real.pi
  have hd1 := ((hasFDerivAt_sin_pi_proj 0 x).mul (hasFDerivAt_cos_pi_proj 1 x)).const_mul Real.pi
  rw [Fin.sum_univ_two, hdir0, hdir1, hd0.fderiv, hd1.fderiv]
  dsimp [b]
  simp only [add_apply, smul_apply, smul_eq_mul, proj_basisFun]
  norm_num
  rw [poissonForcing_apply]
  ring

/-- `analyticSolution` is strictly positive on `interior poissonDisk`. -/
theorem analyticSolution_pos_of_mem_interior {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior poissonDisk) : 0 < analyticSolution x := by
  have hx0 := zero_mem_Ioo_of_mem_interior_poissonDisk hx
  have hx1 := one_mem_Ioo_of_mem_interior_poissonDisk hx
  have hs0 : 0 < Real.sin (Real.pi * x 0) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx0.1)
      (by nlinarith [Real.pi_pos, hx0.2])
  have hs1 : 0 < Real.sin (Real.pi * x 1) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx1.1)
      (by nlinarith [Real.pi_pos, hx1.2])
  rw [analyticSolution_apply]
  exact mul_pos hs0 hs1

/-- `analyticSolution` is nonnegative on `poissonDisk`. -/
theorem analyticSolution_nonneg_of_mem_poissonDisk {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ poissonDisk) : 0 ≤ analyticSolution x := by
  have hx0 := zero_mem_Icc_of_mem_poissonDisk hx
  have hx1 := one_mem_Icc_of_mem_poissonDisk hx
  have hs0 : 0 ≤ Real.sin (Real.pi * x 0) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx0.1)
      (by nlinarith [Real.pi_pos, hx0.2])
  have hs1 : 0 ≤ Real.sin (Real.pi * x 1) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx1.1)
      (by nlinarith [Real.pi_pos, hx1.2])
  rw [analyticSolution_apply]
  exact mul_nonneg hs0 hs1

/-- Global upper bound `analyticSolution x ≤ 1`. -/
theorem analyticSolution_le_one (x : EuclideanSpace ℝ (Fin 2)) : analyticSolution x ≤ 1 := by
  rw [analyticSolution_apply]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Maximum value `analyticSolution poissonCenter = 1` at the disk center. -/
@[simp]
theorem analyticSolution_poissonCenter : analyticSolution poissonCenter = 1 := by
  rw [analyticSolution_apply, poissonCenter_apply_zero, poissonCenter_apply_one]
  rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two, mul_one]

/-- `poissonForcing` is strictly negative on `interior poissonDisk`. -/
theorem poissonForcing_neg_of_mem_interior {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ interior poissonDisk) : poissonForcing x < 0 := by
  rw [poissonForcing_eq_mul_analyticSolution]
  exact mul_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, sq_pos_of_pos Real.pi_pos])
    (analyticSolution_pos_of_mem_interior hx)

/-- **Classical Dirichlet uniqueness on `poissonDisk`**: any function `v` that is $C^2$ on
`interior poissonDisk`, continuous on `poissonDisk`, satisfies $\Delta v = f$ on
`interior poissonDisk`, and agrees with `analyticSolution` on `frontier poissonDisk` agrees with
`analyticSolution` throughout `poissonDisk`. -/
theorem eqOn_poissonDisk_analyticSolution_of_dirichlet
    {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hv_diff : ContDiffOn ℝ 2 v (interior poissonDisk))
    (hv_cont : ContinuousOn v poissonDisk)
    (hv_lap : ∀ x ∈ interior poissonDisk, Δ v x = poissonForcing x)
    (hv_bdry : Set.EqOn v analyticSolution (frontier poissonDisk)) :
    Set.EqOn v analyticSolution poissonDisk := by
  have hbounded : Bornology.IsBounded (interior poissonDisk) := by
    rw [interior_poissonDisk]
    exact Metric.isBounded_ball
  have hcl := TauCeti.eqOn_closure_of_laplacian_eq_of_eqOn_frontier
    isOpen_interior hbounded hv_diff
    (contDiff_analyticSolution.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffOn
    (by rwa [closure_interior_poissonDisk])
    contDiff_analyticSolution.continuous.continuousOn
    (fun x hx ↦ (hv_lap x hx).trans (laplacian_analyticSolution x).symm)
    (by rwa [frontier_interior_poissonDisk])
  rwa [closure_interior_poissonDisk] at hcl

end PoissonBenchmark

/-! ### 3. Nearest-Neighbour Stencils and Two-Region Stencil Assignment -/

section NearestNeighbourStencil

/-- A finite subset `S : Finset κ` is an `n`-nearest-neighbour stencil of `i` under node map `x`
if `S.card = n` and no point outside `S` is strictly closer to `x i` than any point in `S`. -/
def IsNearestNeighbourStencil {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) (n : ℕ)
    (S : Finset κ) : Prop :=
  S.card = n ∧ ∀ j ∈ S, ∀ k ∉ S, ‖x j - x i‖ ≤ ‖x k - x i‖

/-- Definitional formula for `IsNearestNeighbourStencil`. -/
theorem isNearestNeighbourStencil_def {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2))
    (i : κ) (n : ℕ) (S : Finset κ) :
    IsNearestNeighbourStencil x i n S =
      (S.card = n ∧ ∀ j ∈ S, ∀ k ∉ S, ‖x j - x i‖ ≤ ‖x k - x i‖) := rfl

/-- Characterization of `IsNearestNeighbourStencil`. -/
@[simp, grind =]
theorem isNearestNeighbourStencil_iff {κ : Type*} {x : κ → EuclideanSpace ℝ (Fin 2)}
    {i : κ} {n : ℕ} {S : Finset κ} :
    IsNearestNeighbourStencil x i n S ↔
      S.card = n ∧ ∀ j ∈ S, ∀ k ∉ S, ‖x j - x i‖ ≤ ‖x k - x i‖ := Iff.rfl

/-- **Existence of an $n$-nearest-neighbour stencil** for every `n ≤ Fintype.card κ`. -/
theorem exists_isNearestNeighbourStencil {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) {n : ℕ} (hn : n ≤ Fintype.card κ) :
    ∃ S : Finset κ, IsNearestNeighbourStencil x i n S := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp [IsNearestNeighbourStencil]⟩
  | succ n ih =>
    obtain ⟨S, hcard, hmin⟩ := ih (Nat.le_of_succ_le hn)
    have hne : (Finset.univ \ S).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
      have hle : Fintype.card κ ≤ S.card := by simpa using Finset.card_le_card h
      omega
    obtain ⟨k₀, hk₀_mem, hk₀_min⟩ :=
      (Finset.univ \ S).exists_min_image (fun k ↦ ‖x k - x i‖) hne
    have hk₀_not : k₀ ∉ S := (Finset.mem_sdiff.mp hk₀_mem).2
    refine ⟨insert k₀ S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hk₀_not, hcard]
    · intro j hj k hk
      have hk_not : k ∉ S := fun hkS ↦ hk (Finset.mem_insert_of_mem hkS)
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · exact hk₀_min k (Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_not⟩)
      · exact hmin j hjS k hk_not

/-- Under injective node positions, every nearest-neighbour stencil of size `n ≥ 1` contains its
center node `i`. -/
theorem mem_self_of_isNearestNeighbourStencil {κ : Type*}
    {x : κ → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    {i : κ} {n : ℕ} (hn : 1 ≤ n) {S : Finset κ}
    (hS : IsNearestNeighbourStencil x i n S) : i ∈ S := by
  by_contra hi
  have hne : S.Nonempty := Finset.card_pos.mp (hS.1.symm ▸ hn)
  obtain ⟨j, hj⟩ := hne
  have hle := hS.2 j hj i hi
  rw [sub_self, norm_zero] at hle
  have hxeq : x j = x i := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  exact hi (hx hxeq ▸ hj)

/-- **Uniqueness under strict radial separation**: if every node in `S₁` is strictly closer to
`x i` than every node outside `S₁`, then `S₁` is the unique `n`-nearest-neighbour stencil of `i`. -/
theorem eq_of_isNearestNeighbourStencil_of_strict_gap {κ : Type*}
    {x : κ → EuclideanSpace ℝ (Fin 2)} {i : κ} {n : ℕ} {S₁ S₂ : Finset κ}
    (h₁ : IsNearestNeighbourStencil x i n S₁) (h₂ : IsNearestNeighbourStencil x i n S₂)
    (hgap : ∀ j ∈ S₁, ∀ k ∉ S₁, ‖x j - x i‖ < ‖x k - x i‖) : S₂ = S₁ := by
  refine Finset.eq_of_subset_of_card_le (fun k hkS₂ ↦ ?_) (by rw [h₁.1, h₂.1])
  by_contra hkS₁
  have hnot_sub : ¬ S₁ ⊆ S₂ := by
    intro hsub
    have hlt : S₁.card < S₂.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hkS₁ (heq ▸ hkS₂)⟩)
    rw [h₁.1, h₂.1] at hlt
    exact absurd hlt (lt_irrefl _)
  obtain ⟨j, hjS₁, hjS₂⟩ := Finset.not_subset.mp hnot_sub
  exact absurd (h₂.2 k hkS₂ j hjS₂) (not_le_of_gt (hgap j hjS₁ k hkS₁))

/-- Radius of a stencil `S` centered at `x i`, defined as the supremum distance
$\sup_{j \in S} \|x_j - x_i\|$. -/
noncomputable def stencilRadius {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ)
    (S : Finset κ) : ℝ :=
  sSup ((fun j ↦ ‖x j - x i‖) '' (S : Set κ))

/-- Definitional formula for `stencilRadius`. -/
theorem stencilRadius_def {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ)
    (S : Finset κ) :
    stencilRadius x i S = sSup ((fun j ↦ ‖x j - x i‖) '' (S : Set κ)) := rfl

/-- Nonnegativity of `stencilRadius`. -/
theorem stencilRadius_nonneg {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ)
    (S : Finset κ) : 0 ≤ stencilRadius x i S := by
  rw [stencilRadius_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨j, -, rfl⟩
  exact norm_nonneg _

/-- Every stencil member distance is bounded by `stencilRadius`. -/
theorem norm_sub_le_stencilRadius {κ : Type*} (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ)
    {S : Finset κ} {j : κ} (hj : j ∈ S) : ‖x j - x i‖ ≤ stencilRadius x i S :=
  le_csSup ((S.finite_toSet.image _).bddAbove) ⟨j, hj, rfl⟩

/-- **Monotonicity of stencil radius in stencil size**: for nearest-neighbour stencils of sizes
`1 ≤ n₁ ≤ n₂`, the stencil radius is nondecreasing. -/
theorem stencilRadius_mono_of_isNearestNeighbourStencil {κ : Type*}
    {x : κ → EuclideanSpace ℝ (Fin 2)} {i : κ} {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₁₂ : n₁ ≤ n₂)
    {S₁ S₂ : Finset κ} (h₁ : IsNearestNeighbourStencil x i n₁ S₁)
    (h₂ : IsNearestNeighbourStencil x i n₂ S₂) :
    stencilRadius x i S₁ ≤ stencilRadius x i S₂ := by
  have hne₁ : S₁.Nonempty := Finset.card_pos.mp (h₁.1.symm ▸ hn₁)
  rw [stencilRadius_def]
  refine csSup_le ((Finset.coe_nonempty.mpr hne₁).image _) ?_
  rintro _ ⟨j, hjS₁, rfl⟩
  by_cases hjS₂ : j ∈ S₂
  · exact norm_sub_le_stencilRadius x i hjS₂
  · have hnot_sub : ¬ S₂ ⊆ S₁ := by
      intro hsub
      have hlt : S₂.card < S₁.card :=
        Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hjS₂ (heq.symm ▸ hjS₁)⟩)
      rw [h₁.1, h₂.1] at hlt
      omega
    obtain ⟨k, hkS₂, hkS₁⟩ := Finset.not_subset.mp hnot_sub
    exact (h₁.2 j hjS₁ k hkS₁).trans (norm_sub_le_stencilRadius x i hkS₂)

/-- Two-region stencil-size selector assigning `nCore` on `interiorCoreRegion` and `nBnd`
elsewhere. -/
noncomputable def regionStencilSize (nCore nBnd : ℕ) (x : EuclideanSpace ℝ (Fin 2)) : ℕ := by
  classical exact if x ∈ interiorCoreRegion then nCore else nBnd

/-- Definitional formula for `regionStencilSize`. -/
theorem regionStencilSize_def (nCore nBnd : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    regionStencilSize nCore nBnd x =
      by classical exact if x ∈ interiorCoreRegion then nCore else nBnd := rfl

/-- On `interiorCoreRegion`, `regionStencilSize` returns `nCore`. -/
@[simp, grind =]
theorem regionStencilSize_of_mem_interiorCoreRegion {nCore nBnd : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ interiorCoreRegion) :
    regionStencilSize nCore nBnd x = nCore := by
  unfold regionStencilSize
  split_ifs
  rfl

/-- On `nearBoundaryRegion`, `regionStencilSize` returns `nBnd`. -/
@[simp, grind =]
theorem regionStencilSize_of_mem_nearBoundaryRegion {nCore nBnd : ℕ}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ nearBoundaryRegion) :
    regionStencilSize nCore nBnd x = nBnd := by
  have hnot : x ∉ interiorCoreRegion :=
    Set.disjoint_left.mp disjoint_nearBoundaryRegion_interiorCoreRegion hx
  unfold regionStencilSize
  split_ifs
  rfl

/-- Uniform specialization of `regionStencilSize` when both regions share stencil size `n`. -/
@[simp, grind =]
theorem regionStencilSize_same (n : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    regionStencilSize n n x = n := by
  unfold regionStencilSize
  split_ifs <;> rfl

end NearestNeighbourStencil

/-! ### 4. Cubic PHS RBF-FD Discretization and $O(h^2)$ Truncation Consistency -/

section CubicPhsRbfFd

/-- The order-`3` polyharmonic radial profile equals the cubic monomial $r^3$. -/
@[simp, grind =]
theorem cubicPhsProfile_eq (r : ℝ) : RadialBasis.polyharmonicProfile 3 r = r ^ 3 :=
  RadialBasis.polyharmonicProfile_of_odd (by decide) r

/-- The degree-`3` bivariate polynomial basis on $\mathbb{R}^2$ has cardinality $10$. -/
theorem card_principalLattice_two_three :
    Fintype.card (MvPolynomial.PrincipalLattice 2 3) = 10 := by
  rw [MvPolynomial.card_principalLattice]
  decide

/-- Any finite node family in $\mathbb{R}^2$ that is unisolvent for cubic polynomials has at
least $10$ nodes. -/
theorem ten_le_card_of_cubicUnisolvent {ι : Type*} [Fintype ι]
    {ξ : ι → EuclideanSpace ℝ (Fin 2)} (huni : RadialBasis.IsPolyUnisolventOn 2 3 ξ) :
    10 ≤ Fintype.card ι := by
  have h := RadialBasis.choose_le_card_of_isPolyUnisolventOn huni
  have h10 : (2 + 3).choose 3 = 10 := by decide
  omega

/-- Local cubic PHS RBF-FD Laplacian weights on stencil `S` at node `i`, augmented with bivariate
polynomials of total degree at most `3`. -/
noncomputable def cubicPhsStencilWeights {κ : Type*} [DecidableEq κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) (S : Finset κ) : S → ℝ :=
  RadialBasis.phsLaplacianWeights 2 3 3 (fun j : S ↦ x j.1) (x i)

/-- Definitional formula for `cubicPhsStencilWeights`. -/
theorem cubicPhsStencilWeights_def {κ : Type*} [DecidableEq κ]
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) (S : Finset κ) :
    cubicPhsStencilWeights x i S =
      RadialBasis.phsLaplacianWeights 2 3 3 (fun j : S ↦ x j.1) (x i) := rfl

/-- Global sparse row weights for the cubic PHS RBF-FD discrete Laplacian, extending
`cubicPhsStencilWeights` by `0` outside `S i`. -/
noncomputable def cubicPhsRowWeights {κ : Type*} [DecidableEq κ] (S : κ → Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i j : κ) : ℝ :=
  if hj : j ∈ S i then cubicPhsStencilWeights x i (S i) ⟨j, hj⟩ else 0

/-- Definitional formula for `cubicPhsRowWeights`. -/
theorem cubicPhsRowWeights_def {κ : Type*} [DecidableEq κ] (S : κ → Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i j : κ) :
    cubicPhsRowWeights S x i j =
      if hj : j ∈ S i then cubicPhsStencilWeights x i (S i) ⟨j, hj⟩ else 0 := rfl

/-- Evaluation of `cubicPhsRowWeights` on a stencil member. -/
@[simp, grind =]
theorem cubicPhsRowWeights_of_mem {κ : Type*} [DecidableEq κ] (S : κ → Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) {i j : κ} (hj : j ∈ S i) :
    cubicPhsRowWeights S x i j = cubicPhsStencilWeights x i (S i) ⟨j, hj⟩ := by
  simp [cubicPhsRowWeights_def, hj]

/-- Vanishing of `cubicPhsRowWeights` outside the stencil `S i`. -/
@[simp, grind =]
theorem cubicPhsRowWeights_of_notMem {κ : Type*} [DecidableEq κ] (S : κ → Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) {i j : κ} (hj : j ∉ S i) :
    cubicPhsRowWeights S x i j = 0 := by
  simp [cubicPhsRowWeights_def, hj]

/-- The discrete cubic PHS RBF-FD Laplacian operator $\tilde{\nabla}^2 u(\mathbf{x}_i)$. -/
noncomputable def discreteCubicPhsLaplacian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : κ) : ℝ :=
  ∑ j : κ, cubicPhsRowWeights S x i j * u (x j)

/-- Definitional formula for `discreteCubicPhsLaplacian`. -/
theorem discreteCubicPhsLaplacian_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : κ) :
    discreteCubicPhsLaplacian S x u i = ∑ j : κ, cubicPhsRowWeights S x i j * u (x j) := rfl

/-- Reduction of `discreteCubicPhsLaplacian` to a sum over the local stencil `S i`. -/
theorem discreteCubicPhsLaplacian_eq_stencil_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) (i : κ) :
    discreteCubicPhsLaplacian S x u i =
      ∑ j : S i, cubicPhsStencilWeights x i (S i) j * u (x j.1) := by
  rw [discreteCubicPhsLaplacian_def]
  have hsub : ∑ j : κ, cubicPhsRowWeights S x i j * u (x j) =
      ∑ j ∈ S i, cubicPhsRowWeights S x i j * u (x j) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ (S i)) ?_
    intro j _ hj
    simp [hj]
  rw [hsub, ← Finset.sum_coe_sort (S i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cubicPhsRowWeights_of_mem S x j.2]

/-- Invertibility of the cubic PHS saddle-point matrix on pairwise distinct stencil points in
$\mathbb{R}^2$ is equivalent to cubic polynomial unisolvency. -/
theorem isUnit_cubicPhsSaddleMatrix_iff {κ : Type*} [DecidableEq κ]
    {x : κ → EuclideanSpace ℝ (Fin 2)} {S : Finset κ}
    (hx : Function.Injective (fun j : S ↦ x j.1)) :
    IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 (fun j : S ↦ x j.1)) ↔
      RadialBasis.IsPolyUnisolventOn 2 3 (fun j : S ↦ x j.1) :=
  RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn (by norm_num) (by norm_num) hx

/-- **Exact cubic polynomial reproduction**: on any injective cubic-unisolvent stencil `S i`,
`discreteCubicPhsLaplacian` reproduces `Δ p (x i)` identically for every bivariate polynomial `p`
of total degree at most `3`. -/
theorem discreteCubicPhsLaplacian_eq_laplacian_of_mem_cubicPoly {κ : Type*} [Fintype κ]
    [DecidableEq κ] {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {i : κ}
    (hx : Function.Injective (fun j : S i ↦ x j.1))
    (huni : RadialBasis.IsPolyUnisolventOn 2 3 (fun j : S i ↦ x j.1))
    {p : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hp : p ∈ RadialBasis.euclideanPolySubspace 2 3) :
    discreteCubicPhsLaplacian S x p i = Δ p (x i) := by
  rw [discreteCubicPhsLaplacian_eq_stencil_sum]
  exact RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace
    ((isUnit_cubicPhsSaddleMatrix_iff hx).mpr huni) (x i) hp

/-- **Zero-sum property of cubic PHS RBF-FD weights**: on any injective cubic-unisolvent stencil
`S i`, the row weights sum to `0`. -/
theorem sum_cubicPhsRowWeights_eq_zero {κ : Type*} [Fintype κ] [DecidableEq κ]
    {S : κ → Finset κ} {x : κ → EuclideanSpace ℝ (Fin 2)} {i : κ}
    (hx : Function.Injective (fun j : S i ↦ x j.1))
    (huni : RadialBasis.IsPolyUnisolventOn 2 3 (fun j : S i ↦ x j.1)) :
    ∑ j : κ, cubicPhsRowWeights S x i j = 0 := by
  have h := discreteCubicPhsLaplacian_eq_laplacian_of_mem_cubicPoly hx huni
    (RadialBasis.const_mem_euclideanPolySubspace 2 3 1)
  have hconst : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (x i) = 0 := by
    simp [TauCeti.laplacian_eq_traceL]
  simpa [discreteCubicPhsLaplacian_def, hconst] using h

/-- Global sparse collocation matrix for the Dirichlet-Poisson problem on `poissonDisk`: interior
rows carry `cubicPhsRowWeights` and non-interior rows carry the identity row. -/
noncomputable def poissonCollocationMatrix {κ : Type*} [DecidableEq κ] (S : κ → Finset κ)
    (x : κ → EuclideanSpace ℝ (Fin 2)) : Matrix κ κ ℝ := by
  classical
  exact RadialBasis.rbfFdGlobalMatrix (fun i ↦ x i ∈ interior poissonDisk)
    (cubicPhsRowWeights S x)

/-- Entry of `poissonCollocationMatrix` on an interior row. -/
theorem poissonCollocationMatrix_apply_of_mem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i j : κ}
    (hx : x i ∈ interior poissonDisk) :
    poissonCollocationMatrix S x i j = cubicPhsRowWeights S x i j := by
  unfold poissonCollocationMatrix
  rw [RadialBasis.rbfFdGlobalMatrix_def]
  split_ifs
  rfl

/-- Entry of `poissonCollocationMatrix` on a boundary or exterior row. -/
theorem poissonCollocationMatrix_apply_of_notMem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i j : κ}
    (hx : x i ∉ interior poissonDisk) :
    poissonCollocationMatrix S x i j = if i = j then 1 else 0 := by
  unfold poissonCollocationMatrix
  rw [RadialBasis.rbfFdGlobalMatrix_def]
  split_ifs <;> simp_all

/-- Global right-hand side vector for the Dirichlet-Poisson collocation problem: `poissonForcing`
on `interior poissonDisk` and Dirichlet boundary values `analyticSolution` elsewhere. -/
noncomputable def poissonCollocationRhs {κ : Type*}
    (x : κ → EuclideanSpace ℝ (Fin 2)) (i : κ) : ℝ := by
  classical
  exact if x i ∈ interior poissonDisk then poissonForcing (x i) else analyticSolution (x i)

/-- Value of `poissonCollocationRhs` on an interior node. -/
theorem poissonCollocationRhs_of_mem_interior {κ : Type*}
    (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ} (hx : x i ∈ interior poissonDisk) :
    poissonCollocationRhs x i = poissonForcing (x i) := by
  unfold poissonCollocationRhs
  split_ifs
  rfl

/-- Value of `poissonCollocationRhs` on a non-interior node. -/
theorem poissonCollocationRhs_of_notMem_interior {κ : Type*}
    (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ} (hx : x i ∉ interior poissonDisk) :
    poissonCollocationRhs x i = analyticSolution (x i) := by
  unfold poissonCollocationRhs
  split_ifs
  rfl

/-- Matrix-vector product of `poissonCollocationMatrix` at an interior node. -/
theorem poissonCollocationMatrix_mulVec_of_mem_interior {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) (v : κ → ℝ) {i : κ}
    (hx : x i ∈ interior poissonDisk) :
    (poissonCollocationMatrix S x *ᵥ v) i = ∑ j : κ, cubicPhsRowWeights S x i j * v j := by
  unfold poissonCollocationMatrix
  rw [RadialBasis.rbfFdGlobalMatrix_mulVec_apply]
  split_ifs
  rfl

/-- Matrix-vector product of `poissonCollocationMatrix` at a non-interior node. -/
theorem poissonCollocationMatrix_mulVec_of_notMem_interior {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) (v : κ → ℝ) {i : κ}
    (hx : x i ∉ interior poissonDisk) :
    (poissonCollocationMatrix S x *ᵥ v) i = v i := by
  unfold poissonCollocationMatrix
  rw [RadialBasis.rbfFdGlobalMatrix_mulVec_apply]
  split_ifs
  rfl

/-- Row support containment for `poissonCollocationMatrix` on interior rows. -/
theorem support_row_poissonCollocationMatrix_subset_of_mem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ}
    (hx : x i ∈ interior poissonDisk) :
    Function.support (poissonCollocationMatrix S x i) ⊆ (S i : Set κ) := by
  intro j hj
  by_contra hjS
  apply hj
  rw [poissonCollocationMatrix_apply_of_mem_interior S x hx, cubicPhsRowWeights_of_notMem S x hjS]

/-- Row sparsity bound on interior rows of `poissonCollocationMatrix`. -/
theorem card_support_row_poissonCollocationMatrix_le_of_mem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ}
    (hx : x i ∈ interior poissonDisk) :
    (Function.support (poissonCollocationMatrix S x i)).ncard ≤ (S i).card := by
  calc
    (Function.support (poissonCollocationMatrix S x i)).ncard
        ≤ ((S i : Set κ)).ncard :=
          Set.ncard_le_ncard
            (support_row_poissonCollocationMatrix_subset_of_mem_interior S x hx)
            (S i).finite_toSet
    _ = (S i).card := Set.ncard_coe_finset (S i)

/-- Row support containment for `poissonCollocationMatrix` on non-interior rows. -/
theorem support_row_poissonCollocationMatrix_subset_of_notMem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ}
    (hx : x i ∉ interior poissonDisk) :
    Function.support (poissonCollocationMatrix S x i) ⊆ ({i} : Set κ) := by
  intro j hj
  by_contra hji
  apply hj
  rw [poissonCollocationMatrix_apply_of_notMem_interior S x hx]
  have hij : i ≠ j := fun h ↦ hji (Set.mem_singleton_iff.mpr h.symm)
  simp [hij]

/-- Row sparsity bound on non-interior rows of `poissonCollocationMatrix`: at most `1` nonzero
entry. -/
theorem card_support_row_poissonCollocationMatrix_le_of_notMem_interior {κ : Type*} [DecidableEq κ]
    (S : κ → Finset κ) (x : κ → EuclideanSpace ℝ (Fin 2)) {i : κ}
    (hx : x i ∉ interior poissonDisk) :
    (Function.support (poissonCollocationMatrix S x i)).ncard ≤ 1 := by
  calc
    (Function.support (poissonCollocationMatrix S x i)).ncard
        ≤ ({i} : Set κ).ncard :=
          Set.ncard_le_ncard
            (support_row_poissonCollocationMatrix_subset_of_notMem_interior S x hx)
            (Set.finite_singleton i)
    _ = 1 := Set.ncard_singleton i

private lemma second_deriv_eq_zero_of_abs_le_mul_pow_four {g : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g 0) {C : ℝ} (hb : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| ≤ C * t ^ 4) :
    deriv (deriv g) 0 = 0 := by
  obtain ⟨U, hU_mem, hU_cd⟩ := hg.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_mem hb)
  have hg_cd : ContDiffOn ℝ 2 g (Metric.ball 0 r) :=
    hU_cd.mono (hball.trans Set.inter_subset_left)
  have hg_diff : ∀ t ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ g t := fun t ht ↦
    (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).differentiableAt (by norm_num)
  have hg'_cd : ∀ t ∈ Metric.ball (0 : ℝ) r, ContDiffAt ℝ 1 (deriv g) t := fun t ht ↦ by
    have hf1 : ContDiffAt ℝ 1 (fderiv ℝ g) t :=
      (hg_cd.contDiffAt (Metric.isOpen_ball.mem_nhds ht)).fderiv_right (m := 1) (by norm_num)
    have hfun : deriv g = fun y ↦ fderiv ℝ g y 1 := funext fun _ ↦ rfl
    rw [hfun]
    exact hf1.clm_apply contDiffAt_const
  have hg'_diff : ∀ t ∈ Metric.ball (0 : ℝ) r, DifferentiableAt ℝ (deriv g) t := fun t ht ↦
    (hg'_cd t ht).differentiableAt (by norm_num)
  have hg''_cont : ContinuousAt (deriv (deriv g)) 0 := by
    have hf2 : ContDiffAt ℝ 0 (fderiv ℝ (deriv g)) 0 :=
      (hg'_cd 0 (Metric.mem_ball_self hr)).fderiv_right (m := 0) (by norm_num)
    have hfun : deriv (deriv g) = fun y ↦ fderiv ℝ (deriv g) y 1 := funext fun _ ↦ rfl
    rw [hfun]
    exact (hf2.clm_apply contDiffAt_const).continuousAt
  have hg_bound : ∀ t ∈ Metric.ball (0 : ℝ) r, |g t| ≤ C * t ^ 4 := fun t ht ↦
    (hball ht).2
  have hg0 : g 0 = 0 := by
    have h0 := hg_bound 0 (Metric.mem_ball_self hr)
    norm_num at h0
    exact h0
  let s : ℕ → ℝ := fun n ↦ (r / 2) / ((n : ℝ) + 1)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by positivity
  have hs_lt : ∀ n : ℕ, s n < r := fun n ↦ by
    dsimp [s]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : (r / 2) / ((n : ℝ) + 1) ≤ r / 2 := div_le_self (by positivity) h1
    linarith
  have hs_ball : ∀ t, 0 ≤ t → t < r → t ∈ Metric.ball (0 : ℝ) r := fun t ht0 htr ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact htr
  have hs_tend : Tendsto s atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hg'0 : deriv g 0 = 0 := by
    have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (g (0 + t) - g 0)) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
      simpa [smul_eq_mul] using (hg_diff 0 (Metric.mem_ball_self hr)).hasDerivAt.tendsto_slope_zero
    have hsub : Tendsto (fun n : ℕ ↦ (s n)⁻¹ * g (s n)) atTop (𝓝 (deriv g 0)) := by
      have hs_ne : ∀ᶠ n in atTop, s n ∈ ({0}ᶜ : Set ℝ) :=
        Filter.Eventually.of_forall fun n ↦ (hs_pos n).ne'
      have hc :=
        hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tend hs_ne)
      simpa [Function.comp_def, hg0, zero_add, sub_zero] using hc
    have hnorm : Tendsto (fun n : ℕ ↦ (s n)⁻¹ * g (s n)) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (hs_tend.pow 3).const_mul C) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (hs_pos n)]
      have hbd := hg_bound (s n) (hs_ball (s n) (hs_pos n).le (hs_lt n))
      calc
        (s n)⁻¹ * |g (s n)| ≤ (s n)⁻¹ * (C * s n ^ 4) :=
          mul_le_mul_of_nonneg_left hbd (by positivity)
        _ = C * s n ^ 3 := by
          have hne := (hs_pos n).ne'
          field_simp [hne]
    exact tendsto_nhds_unique hsub hnorm
  have hd_exists : ∀ n : ℕ, ∃ d ∈ Set.Ioo 0 (s n),
      deriv (deriv g) d = 2 * g (s n) / (s n) ^ 2 := by
    intro n
    set t := s n
    have ht0 : 0 < t := hs_pos n
    have htr : t < r := hs_lt n
    set A : ℝ := g t / t ^ 2
    let φ : ℝ → ℝ := fun u ↦ g u - A * u ^ 2
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) := fun u hu ↦
      ((hg_diff u (hs_ball u hu.1 (hu.2.trans_lt htr))).continuousAt.sub
        (continuousAt_const.mul (continuousAt_id.pow 2))).continuousWithinAt
    have hφ_eq : φ 0 = φ t := by
      dsimp [φ, A]
      have htne : t ≠ 0 := ht0.ne'
      rw [hg0]
      field_simp [htne]
      ring
    have hφ_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt φ (deriv g u - 2 * A * u) u := by
      intro u hu
      have hgu := (hg_diff u (hs_ball u hu.1.le (hu.2.trans htr))).hasDerivAt
      have hsq : HasDerivAt (fun v : ℝ ↦ A * v ^ 2) (2 * A * u) u := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          ((hasDerivAt_pow 2 u).const_mul A)
      exact hgu.sub hsq
    obtain ⟨c, hc, hc_zero⟩ := exists_hasDerivAt_eq_zero ht0 hφ_cont hφ_eq hφ_deriv
    have hc_eq : deriv g c = 2 * A * c := sub_eq_zero.mp hc_zero
    let ψ : ℝ → ℝ := fun u ↦ deriv g u - 2 * A * u
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 c) := fun u hu ↦
      ((hg'_diff u (hs_ball u hu.1 ((hu.2.trans_lt hc.2).trans htr))).continuousAt.sub
        (continuousAt_const.mul continuousAt_id)).continuousWithinAt
    have hψ_eq : ψ 0 = ψ c := by
      dsimp [ψ]
      rw [hg'0, hc_eq]
      ring
    have hψ_deriv : ∀ u ∈ Set.Ioo 0 c, HasDerivAt ψ (deriv (deriv g) u - 2 * A) u := by
      intro u hu
      have hgu := (hg'_diff u (hs_ball u hu.1.le ((hu.2.trans hc.2).trans htr))).hasDerivAt
      have hlin : HasDerivAt (fun v : ℝ ↦ 2 * A * v) (2 * A) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * A)
      exact hgu.sub hlin
    obtain ⟨d, hd, hd_zero⟩ := exists_hasDerivAt_eq_zero hc.1 hψ_cont hψ_eq hψ_deriv
    refine ⟨d, ⟨hd.1, hd.2.trans hc.2⟩, ?_⟩
    have hdd : deriv (deriv g) d = 2 * A := sub_eq_zero.mp hd_zero
    rw [hdd]
    dsimp [A]
    ring
  choose d hd_mem hd_eq using hd_exists
  have hd_tend : Tendsto d atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs_tend
      (fun n ↦ (hd_mem n).1.le) (fun n ↦ (hd_mem n).2.le)
  have hlim1 : Tendsto (fun n : ℕ ↦ deriv (deriv g) (d n)) atTop (𝓝 (deriv (deriv g) 0)) :=
    hg''_cont.tendsto.comp hd_tend
  have hlim2 : Tendsto (fun n : ℕ ↦ deriv (deriv g) (d n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hs_tend.pow 2).const_mul (2 * C)) (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [hd_eq n, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_pow, abs_of_pos (hs_pos n)]
    have hbd := hg_bound (s n) (hs_ball (s n) (hs_pos n).le (hs_lt n))
    calc
      2 * |g (s n)| / s n ^ 2 ≤ 2 * (C * s n ^ 4) / s n ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (by norm_num)) (sq_nonneg _)
      _ = 2 * C * s n ^ 2 := by
        have hne := (hs_pos n).ne'
        field_simp [hne]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma abs_sub_taylorPolyWithin_four_le {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ U) (hint : (interior U).Nonempty) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffOn ℝ 4 u U) {M : ℝ}
    (hM : ∀ w ∈ U, ‖iteratedFDerivWithin ℝ 4 u U w‖ ≤ M)
    {z₀ w : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ U) (hw : w ∈ U) :
    |u w - RadialBasis.taylorPolyWithin 3 U z₀ u w| ≤ (M / 24) * ‖w - z₀‖ ^ 4 := by
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM z₀ hz₀)
  have heq := RadialBasis.sub_taylorPolyWithin_eq_integral (by decide : 1 ≤ 4) hconv hint hu hz₀ hw
  have hsub : (4 : ℕ) - 1 = 3 := rfl
  rw [hsub] at heq
  rw [heq, abs_mul, abs_of_nonneg (by positivity)]
  set B : ℝ := M * ‖w - z₀‖ ^ 4
  have hpoint : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(1 - t) ^ 3 * iteratedFDerivWithin ℝ 4 u U (z₀ + t • (w - z₀)) (fun _ ↦ w - z₀)‖ ≤
        (1 - t) ^ 3 * B := fun t ht ↦ by
    have hcomb : z₀ + t • (w - z₀) = (1 - t) • z₀ + t • w := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmem : z₀ + t • (w - z₀) ∈ U := by
      rw [hcomb]
      exact hconv hz₀ hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have h1t : 0 ≤ (1 - t) ^ 3 := pow_nonneg (sub_nonneg.mpr ht.2) 3
    have hnorm := (iteratedFDerivWithin ℝ 4 u U (z₀ + t • (w - z₀))).le_opNorm (fun _ ↦ w - z₀)
    have hprod : ∏ _ : Fin 4, ‖w - z₀‖ = ‖w - z₀‖ ^ 4 := by simp
    rw [hprod] at hnorm
    have hop : ‖iteratedFDerivWithin ℝ 4 u U (z₀ + t • (w - z₀)) (fun _ ↦ w - z₀)‖ ≤ B :=
      hnorm.trans (mul_le_mul_of_nonneg_right (hM _ hmem) (pow_nonneg (norm_nonneg _) 4))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hop h1t
  have hint_le : ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 3 *
      iteratedFDerivWithin ℝ 4 u U (z₀ + t • (w - z₀)) (fun _ ↦ w - z₀)‖ ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * B := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 3 * B).intervalIntegrable 0 1)
    filter_upwards with t ht
    exact hpoint t (Set.Ioc_subset_Icc_self ht)
  have hint_eval : (∫ t in (0 : ℝ)..1, (1 - t) ^ 3 * B) = (1 / 4 : ℝ) * B := by
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ -(1 / 4 : ℝ) * (1 - s) ^ 4) ((1 - t) ^ 3) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 1
      convert (h1.pow 4).const_mul (-(1 / 4 : ℝ)) using 1
      ring
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 3).intervalIntegrable 0 1)]
    norm_num
  rw [← Real.norm_eq_abs]
  calc
    ((3 : ℕ).factorial : ℝ)⁻¹ * ‖∫ t in (0 : ℝ)..1, (1 - t) ^ 3 *
        iteratedFDerivWithin ℝ 4 u U (z₀ + t • (w - z₀)) (fun _ ↦ w - z₀)‖
        ≤ ((3 : ℕ).factorial : ℝ)⁻¹ * ((1 / 4 : ℝ) * B) :=
          mul_le_mul_of_nonneg_left (hint_le.trans_eq hint_eval) (by positivity)
    _ = (M / 24) * ‖w - z₀‖ ^ 4 := by
          norm_num [Nat.factorial_succ, B]
          ring

private lemma laplacian_taylorPolyWithin_three_eq {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ U) {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : ContDiffOn ℝ 4 u U) {M : ℝ}
    (hM : ∀ w ∈ U, ‖iteratedFDerivWithin ℝ 4 u U w‖ ≤ M)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ interior U) :
    Δ (RadialBasis.taylorPolyWithin 3 U z₀ u) z₀ = Δ u z₀ := by
  let T := RadialBasis.taylorPolyWithin 3 U z₀ u
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := u - T
  have hu_cd : ContDiffAt ℝ 2 u z₀ :=
    (hu.of_le (by norm_num)).contDiffAt
      (mem_of_superset (isOpen_interior.mem_nhds hz₀) interior_subset)
  have hT_cd : ContDiffAt ℝ 2 T z₀ :=
    (RadialBasis.contDiff_of_mem_euclideanPolySubspace
      (RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace 3 U z₀ u) 2).contDiffAt
  have hf_cd : ContDiffAt ℝ 2 f z₀ := hu_cd.sub hT_cd
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM z₀ (interior_subset hz₀))
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hdir : ∀ i : Fin 2, fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) z₀ (b i) = 0 := by
    intro i
    let g : ℝ → ℝ := fun t ↦ f (z₀ + t • b i)
    have h0 : z₀ + (0 : ℝ) • b i = z₀ := by simp
    have hγ_cd : ContDiff ℝ 2 (fun t : ℝ ↦ z₀ + t • b i) :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hf_cd0 : ContDiffAt ℝ 2 f (z₀ + (0 : ℝ) • b i) := by
      rw [h0]
      exact hf_cd
    have hg_cd : ContDiffAt ℝ 2 g 0 := hf_cd0.comp 0 hγ_cd.contDiffAt
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hg_bound : ∀ᶠ t in 𝓝 (0 : ℝ), |g t| ≤ (M / 24) * t ^ 4 := by
      have hcont : ContinuousAt (fun t : ℝ ↦ z₀ + t • b i) 0 := hγ_cd.continuous.continuousAt
      have hz₀_0 : (fun t : ℝ ↦ z₀ + t • b i) 0 ∈ interior U := by
        simpa [h0] using hz₀
      have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), z₀ + t • b i ∈ interior U :=
        hcont.eventually (isOpen_interior.mem_nhds hz₀_0)
      filter_upwards [hmem] with t ht
      have hrem := abs_sub_taylorPolyWithin_four_le hconv ⟨z₀, hz₀⟩ hu hM
        (interior_subset hz₀) (interior_subset ht)
      have hnorm : ‖(z₀ + t • b i) - z₀‖ = |t| := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hb_norm, mul_one]
      have hpow : |t| ^ 4 = t ^ 4 := by
        calc
          |t| ^ 4 = (|t| ^ 2) ^ 2 := by ring
          _ = (t ^ 2) ^ 2 := by rw [sq_abs]
          _ = t ^ 4 := by ring
      rw [hnorm, hpow] at hrem
      exact hrem
    have hg''0 : deriv (deriv g) 0 = 0 :=
      second_deriv_eq_zero_of_abs_le_mul_pow_four hg_cd hg_bound
    have hderiv_ev : deriv g =ᶠ[𝓝 0] fun t ↦ fderiv ℝ f (z₀ + t • b i) (b i) := by
      have hf_diff_ev : ∀ᶠ y in 𝓝 z₀, DifferentiableAt ℝ f y :=
        (hf_cd.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
      have hf_diff_ev0 : ∀ᶠ y in 𝓝 (z₀ + (0 : ℝ) • b i), DifferentiableAt ℝ f y := by
        rw [h0]
        exact hf_diff_ev
      have hcont : ContinuousAt (fun t : ℝ ↦ z₀ + t • b i) 0 := hγ_cd.continuous.continuousAt
      filter_upwards [hcont.eventually hf_diff_ev0] with t ht
      have hγ : HasDerivAt (fun s : ℝ ↦ z₀ + s • b i) (b i) t := by
        simpa using ((hasDerivAt_id t).smul_const (b i)).const_add z₀
      exact (ht.hasFDerivAt.comp_hasDerivAt t hγ).deriv
    have hderiv2 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (z₀ + t • b i) (b i))
        (fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) z₀ (b i)) 0 := by
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) z₀ :=
        (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      have hH : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (b i)) z₀ :=
        hf'.clm_apply (differentiableAt_const (b i))
      have hH0 : DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (b i)) (z₀ + (0 : ℝ) • b i) := by
        rw [h0]
        exact hH
      have hγ0 : HasDerivAt (fun s : ℝ ↦ z₀ + s • b i) (b i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b i)).const_add z₀
      have hcomp := hH0.hasFDerivAt.comp_hasDerivAt 0 hγ0
      rw [h0] at hcomp
      exact hcomp
    have hderiv_eq : deriv (deriv g) 0 = fderiv ℝ (fun y ↦ fderiv ℝ f y (b i)) z₀ (b i) := by
      rw [hderiv_ev.deriv_eq]
      exact hderiv2.deriv
    exact hderiv_eq.symm.trans hg''0
  have hf_lap : Δ f z₀ = 0 := by
    have hf' : DifferentiableAt ℝ (fderiv ℝ f) z₀ :=
      (hf_cd.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hf']
    exact Finset.sum_eq_zero fun i _ ↦ hdir i
  have hsub : Δ (u - T) z₀ = Δ u z₀ - Δ T z₀ := hu_cd.laplacian_sub hT_cd
  have hf_sub : Δ f z₀ = Δ u z₀ - Δ T z₀ := hsub
  linarith

private lemma isPolyUnisolventOn_add_smul {d deg : ℕ} {ι : Type*}
    {ξ : ι → EuclideanSpace ℝ (Fin d)} (huni : RadialBasis.IsPolyUnisolventOn d deg ξ)
    (z₀ : EuclideanSpace ℝ (Fin d)) {h : ℝ} (hh : h ≠ 0) :
    RadialBasis.IsPolyUnisolventOn d deg (fun j ↦ z₀ + h • ξ j) := by
  let S : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun v ↦ h • v
      map_add' := fun u v ↦ smul_add h u v
      map_smul' := fun c v ↦ by rw [RingHom.id_apply, smul_comm]
      invFun := fun v ↦ h⁻¹ • v
      left_inv := fun v ↦ by simp [smul_smul, hh]
      right_inv := fun v ↦ by simp [smul_smul, hh] }
  have heq : (fun j ↦ z₀ + h • ξ j) = fun j ↦ S (ξ j) + z₀ := by
    ext j k
    simp [S, add_comm]
  rw [heq]
  exact (RadialBasis.isPolyUnisolventOn_comp_linearEquiv_add S z₀).mpr huni

/-- **$O(h^2)$ stencil-refinement truncation consistency** for cubic PHS ($\phi(r) = r^3$,
$m = 3$) RBF-FD on any injective cubic-unisolvent normalized stencil $\xi$ of any size
$|\iota| \ge 10$, with an explicit stencil-dependent proportionality constant proportional to the
fourth-derivative bound $M$. -/
theorem abs_cubicPhsLaplacian_sub_laplacian_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ : ι → EuclideanSpace ℝ (Fin 2)} (hξ : Function.Injective ξ)
    (huni : RadialBasis.IsPolyUnisolventOn 2 3 ξ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hconv : Convex ℝ U) (hz₀ : z₀ ∈ interior U)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : ContDiffOn ℝ 4 u U) {M : ℝ}
    (hM : ∀ w ∈ U, ‖iteratedFDerivWithin ℝ 4 u U w‖ ≤ M)
    {h : ℝ} (hh : 0 < h) (hsten : ∀ j : ι, z₀ + h • ξ j ∈ U) :
    |(∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
        u (z₀ + h • ξ j)) - Δ u z₀| ≤
      ((M / 24) * ∑ j : ι, |RadialBasis.phsLaplacianWeights 2 3 3 ξ 0 j| * ‖ξ j‖ ^ 4) *
        h ^ 2 := by
  let T := RadialBasis.taylorPolyWithin 3 U z₀ u
  have hT_mem : T ∈ RadialBasis.euclideanPolySubspace 2 3 :=
    RadialBasis.taylorPolyWithin_mem_euclideanPolySubspace 3 U z₀ u
  have hunit : IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 ξ) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn
      (by norm_num) (by norm_num) hξ).mpr huni
  have hunit_h : IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 (fun k ↦ h • ξ k)) :=
    (RadialBasis.isUnit_phsSaddleMatrix_smul_of_odd (by decide) hh).mpr hunit
  have hξ_zh : Function.Injective (fun j ↦ z₀ + h • ξ j) := by
    intro a b hab
    exact hξ (smul_right_injective _ hh.ne' (add_left_cancel hab))
  have huni_zh : RadialBasis.IsPolyUnisolventOn 2 3 (fun j ↦ z₀ + h • ξ j) :=
    isPolyUnisolventOn_add_smul huni z₀ hh.ne'
  have hunit_zh : IsUnit (RadialBasis.phsSaddleMatrix 2 3 3 (fun k ↦ z₀ + h • ξ k)) :=
    (RadialBasis.isUnit_phsSaddleMatrix_iff_isPolyUnisolventOn
      (by norm_num) (by norm_num) hξ_zh).mpr huni_zh
  have hw : ∀ j : ι,
      RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j =
        (h ^ 2)⁻¹ * RadialBasis.phsLaplacianWeights 2 3 3 ξ 0 j := fun j ↦ by
    have htr := RadialBasis.phsLaplacianWeights_add hunit_h z₀ 0 j
    simp only [zero_add] at htr
    have hcomm : (fun k ↦ h • ξ k + z₀) = fun k ↦ z₀ + h • ξ k :=
      funext fun k ↦ add_comm _ _
    rw [hcomm] at htr
    have hsm := RadialBasis.phsLaplacianWeights_smul hunit hh 0 j
    rw [smul_zero] at hsm
    exact htr.trans hsm
  have hT_exact :
      ∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
        T (z₀ + h • ξ j) = Δ T z₀ :=
    RadialBasis.sum_phsLaplacianWeights_mul_eq_laplacian_of_mem_euclideanPolySubspace
      hunit_zh z₀ hT_mem
  have hΔ_eq : Δ T z₀ = Δ u z₀ := laplacian_taylorPolyWithin_three_eq hconv hu hM hz₀
  have hdiff :
      (∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
          u (z₀ + h • ξ j)) - Δ u z₀ =
        ∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
          (u (z₀ + h • ξ j) - T (z₀ + h • ξ j)) := by
    rw [← hΔ_eq, ← hT_exact, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  calc
    |∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
        (u (z₀ + h • ξ j) - T (z₀ + h • ξ j))|
        ≤ ∑ j : ι, |RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
            (u (z₀ + h • ξ j) - T (z₀ + h • ξ j))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : ι, ((h ^ 2)⁻¹ * |RadialBasis.phsLaplacianWeights 2 3 3 ξ 0 j|) *
          ((M / 24) * (h * ‖ξ j‖) ^ 4) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, hw j, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (h ^ 2)⁻¹)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hrem := abs_sub_taylorPolyWithin_four_le hconv ⟨z₀, hz₀⟩ hu hM
            (interior_subset hz₀) (hsten j)
          have hnorm : ‖(z₀ + h • ξ j) - z₀‖ = h * ‖ξ j‖ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
          rw [hnorm] at hrem
          exact hrem
    _ = ((M / 24) * ∑ j : ι, |RadialBasis.phsLaplacianWeights 2 3 3 ξ 0 j| * ‖ξ j‖ ^ 4) *
          h ^ 2 := by
          have hhne : h ≠ 0 := hh.ne'
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hhne]

/-- **Specialization of $O(h^2)$ consistency to `analyticSolution` on `poissonDisk`**: for every
cubic-unisolvent normalized stencil $\xi$ and interior point $z_0 \in \mathring{\Omega}$, the
discrete cubic PHS Laplacian error against `poissonForcing z₀` is $O(h^2)$. -/
theorem exists_cubicPhsLaplacian_analyticSolution_error_le_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ξ : ι → EuclideanSpace ℝ (Fin 2)} (hξ : Function.Injective ξ)
    (huni : RadialBasis.IsPolyUnisolventOn 2 3 ξ)
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hz₀ : z₀ ∈ interior poissonDisk) :
    ∃ C ≥ 0, ∀ ⦃h : ℝ⦄, 0 < h → (∀ j : ι, z₀ + h • ξ j ∈ poissonDisk) →
      |(∑ j : ι, RadialBasis.phsLaplacianWeights 2 3 3 (fun k ↦ z₀ + h • ξ k) z₀ j *
          analyticSolution (z₀ + h • ξ j)) - poissonForcing z₀| ≤ C * h ^ 2 := by
  have hU : UniqueDiffOn ℝ poissonDisk :=
    uniqueDiffOn_convex convex_poissonDisk nonempty_interior_poissonDisk
  have hu : ContDiffOn ℝ 4 analyticSolution poissonDisk :=
    (contDiff_analyticSolution.of_le (by simp : (4 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have hcont : ContinuousOn
      (fun w : EuclideanSpace ℝ (Fin 2) ↦ ‖iteratedFDerivWithin ℝ 4 analyticSolution poissonDisk w‖)
      poissonDisk :=
    (hu.continuousOn_iteratedFDerivWithin le_rfl hU).norm
  obtain ⟨w₀, hw₀_mem, hw₀_max⟩ := isCompact_poissonDisk.exists_isMaxOn
    ⟨z₀, interior_subset hz₀⟩ hcont
  let M : ℝ := ‖iteratedFDerivWithin ℝ 4 analyticSolution poissonDisk w₀‖
  have hM : ∀ w ∈ poissonDisk, ‖iteratedFDerivWithin ℝ 4 analyticSolution poissonDisk w‖ ≤ M :=
    fun w hw ↦ hw₀_max hw
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  refine ⟨(M / 24) * ∑ j : ι, |RadialBasis.phsLaplacianWeights 2 3 3 ξ 0 j| * ‖ξ j‖ ^ 4,
    by positivity, fun h hh hsten ↦ ?_⟩
  rw [← laplacian_analyticSolution z₀]
  exact abs_cubicPhsLaplacian_sub_laplacian_le hξ huni convex_poissonDisk hz₀ hu hM hh hsten

end CubicPhsRbfFd

end Papers.arxiv_2303_02252
