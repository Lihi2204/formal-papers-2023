module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Bünger, Roland Herzog, Andreas
   Naumann, and Martin Stoll, "Uncertainty Propagation of Initial Conditions in Thermal Models",
   arXiv:2306.12736 (v1), https://arxiv.org/abs/2306.12736. Original paper copyright (c) 2023
   Alexandra Bünger, Roland Herzog, Andreas Naumann, and Martin Stoll, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.BarycentricCalculus.Basic
public import Papers.arxiv_2306_12736.CoupledThermalModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Three-Dimensional Three-Part $P_1$ Tetrahedral Finite-Element Thermal Model

This module complements `Papers.arxiv_2306_12736.CoupledThermalModel` and
`Papers.arxiv_2306_12736.CoupledThermalPDE3D` by formalizing a concrete three-dimensional,
three-component $P_1$ tetrahedral finite-element instantiation of `ThermalGalerkin` on spatial
domains $\Omega^{(i)} \subset \mathbb{R}^3$, matching `main.tex` (`arXiv:2306.12736v1`, Section 2,
eqs. `(2.1)`–`(2.5)`):

* Instantiates `ThermalGalerkin` on three interior-disjoint 3D tetrahedra
  $\Omega^{(0)}, \Omega^{(1)}, \Omega^{(2)} \subset \mathbb{R}^3$ (machine bed, column, and
  spindle sledge) sharing exact 2D triangular coupling interfaces in $\{x_0 = 0\}$ and $\{x_1 = 0\}$
  and an environmental boundary triangle in $\{x_2 = 0\}$, over $L^2(\Omega^{(i)})$,
  $C^1(\mathbb{R}^3)$ trial spaces, 2D triangular boundary/interface $L^2$ trace spaces, and
  barycentric $P_1$ nodal bases (`12` total DOFs), with exact 3D mass matrix entries (`1 / 60`
  diagonal, `1 / 120` off-diagonal) and symmetric positive definiteness of mass, physical mass,
  and coupled stiffness matrices.

## Main declarations

* `Papers.arxiv_2306_12736.contDiffOneSubmodule3D`,
  `Papers.arxiv_2306_12736.diagSignIso3D`,
  `Papers.arxiv_2306_12736.threePartSimplex3D`,
  `Papers.arxiv_2306_12736.toSimplexL2`,
  `Papers.arxiv_2306_12736.p1TetBasis`,
  `Papers.arxiv_2306_12736.tetDiffForm`,
  `Papers.arxiv_2306_12736.TriangleTraceL2`,
  `Papers.arxiv_2306_12736.faceTraceLinear`,
  `Papers.arxiv_2306_12736.coupledThreePartModel3D`: concrete 3D three-component $P_1$ tetrahedral
  `ThermalGalerkin` machine-tool model (`12` total DOFs).
* `Papers.arxiv_2306_12736.volume_real_threePartSimplex3D`,
  `Papers.arxiv_2306_12736.pairwise_disjoint_openSimplex_threePartSimplex3D`,
  `Papers.arxiv_2306_12736.faceEmbed_mem_closedSimplex`: geometric volume, interior disjointness,
  and shared-face containment of the three 3D tetrahedra.
* `Papers.arxiv_2306_12736.card_dof_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.comp_massMatrix_eq_integral_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.comp_massMatrix_diag_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.comp_massMatrix_offDiag_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.posDef_massMatrix_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.posDef_physMassMatrix_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.posDef_stiffnessMatrix_coupledThreePartModel3D`,
  `Papers.arxiv_2306_12736.coupledForm_coupledThreePartModel3D_eq`,
  `Papers.arxiv_2306_12736.existsUnique_ivp_coupledThreePartModel3D`: 3D mass matrix evaluation,
  symmetric positive definiteness, surface-integral expansion, and IVP well-posedness.
-/

public section

open Matrix MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2306_12736

attribute [local instance] ThermalComponent.instNormedH ThermalComponent.instInnerH
  ThermalComponent.instAddCommGroupV ThermalComponent.instModuleV
  ThermalComponent.instNormedGEnv ThermalComponent.instInnerGEnv
  ThermalInterface.instNormedG ThermalInterface.instInnerG

section ConcreteThreePartModel3D

private lemma affineMap_contDiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) :
    ContDiff ℝ 1 (f : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have heq : (f : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun x ↦ f.linear.toContinuousLinearMap x + f 0 := by
    ext x
    have h := f.map_vadd 0 x
    simp only [vadd_eq_add, add_zero] at h
    exact h
  rw [heq]
  exact f.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- $C^1(\mathbb{R}^3; \mathbb{R})$ function space as a real submodule of
`EuclideanSpace ℝ (Fin 3) → ℝ`. -/
def contDiffOneSubmodule3D : Submodule ℝ (EuclideanSpace ℝ (Fin 3) → ℝ) where
  carrier := { f : EuclideanSpace ℝ (Fin 3) → ℝ | ContDiff ℝ 1 f }
  add_mem' {f g} hf hg := by
    change ContDiff ℝ 1 (fun x ↦ f x + g x)
    exact ContDiff.add hf hg
  zero_mem' := by
    change ContDiff ℝ 1 (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (0 : ℝ))
    exact contDiff_const
  smul_mem' r f hf := by
    change ContDiff ℝ 1 ((fun _ : EuclideanSpace ℝ (Fin 3) ↦ r) • f)
    exact ContDiff.smul contDiff_const hf

/-- Definitional unfolding of membership in `contDiffOneSubmodule3D`. -/
theorem contDiffOneSubmodule3D_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    f ∈ contDiffOneSubmodule3D ↔ ContDiff ℝ 1 f := by exact Iff.rfl

private lemma contDiff_of_mem_contDiffOneSubmodule3D (u : contDiffOneSubmodule3D) :
    ContDiff ℝ 1 (u : EuclideanSpace ℝ (Fin 3) → ℝ) :=
  (contDiffOneSubmodule3D_def (u : EuclideanSpace ℝ (Fin 3) → ℝ)).mp u.2

private lemma continuous_gradient_of_contDiffOne3D (u : contDiffOneSubmodule3D) :
    Continuous (∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ)) := by
  have hc := (contDiff_of_mem_contDiffOneSubmodule3D u).continuous_fderiv one_ne_zero
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp hc

private lemma grad_eq_zero_of_affine_const_on_simplex
    {d : ℕ} (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : Fin (d + 1) → ℝ)
    (hgrad : ∀ x : EuclideanSpace ℝ (Fin d),
      ∇ (fun y ↦ ∑ k : Fin (d + 1), c k * FiniteElement.barycentricCoord σ k y) x = 0) :
    ∀ k l : Fin (d + 1), c k = c l := by
  let g : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ :=
    ∑ k : Fin (d + 1), c k • FiniteElement.barycentricCoord σ k
  have hg_coe : (g : EuclideanSpace ℝ (Fin d) → ℝ) =
      fun y ↦ ∑ k : Fin (d + 1), c k * FiniteElement.barycentricCoord σ k y := by
    ext y; simp [g, smul_eq_mul]
  have hfd_zero : ∀ x, fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x ↦ by
    have hx := hgrad x
    rw [← hg_coe, gradient] at hx
    simpa [LinearIsometryEquiv.map_eq_zero_iff] using hx
  have hg_const : ∀ x y, g x = g y := fun x y ↦
    is_const_of_fderiv_eq_zero (affineMap_contDiff g).differentiable_one hfd_zero x y
  intro k l
  have hpt (m : Fin (d + 1)) : g (σ.points m) = c m := by
    rw [hg_coe]
    simp [FiniteElement.barycentricCoord_apply_vertex]
  rw [← hpt k, ← hpt l]
  exact hg_const (σ.points k) (σ.points l)

/-- Orthogonal coordinate sign-flip linear isometry equivalence on $\mathbb{R}^3$. -/
def diagSignIso3D (s : Fin 3 → ℝ) (hs : ∀ k : Fin 3, s k = 1 ∨ s k = -1) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 fun k ↦ s k * x k
  invFun x := WithLp.toLp 2 fun k ↦ s k * x k
  left_inv x := by
    ext k
    rcases hs k with h | h <;> simp [h]
  right_inv x := by
    ext k
    rcases hs k with h | h <;> simp [h]
  map_add' x y := by ext k; simp [mul_add]
  map_smul' r x := by ext k; simp; ring
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hs k with h | h <;> simp [h]

@[simp, grind =]
theorem diagSignIso3D_apply (s : Fin 3 → ℝ) (hs : ∀ k : Fin 3, s k = 1 ∨ s k = -1)
    (x : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    diagSignIso3D s hs x k = s k * x k := by rfl

private lemma sign_col_valid (k : Fin 3) : (![-1, 1, 1] : Fin 3 → ℝ) k = 1 ∨
    (![-1, 1, 1] : Fin 3 → ℝ) k = -1 := by fin_cases k <;> simp

private lemma sign_sledge_valid (k : Fin 3) : (![-1, -1, 1] : Fin 3 → ℝ) k = 1 ∨
    (![-1, -1, 1] : Fin 3 → ℝ) k = -1 := by fin_cases k <;> simp

/-- Three concrete interior-disjoint 3D tetrahedra in $\mathbb{R}^3$:
- component `0` (bed): `stdEuclideanSimplex 3`
  ($\mathrm{conv}\{0, e_0, e_1, e_2\} \subset \{x_0, x_1, x_2 \ge 0\}$),
- component `1` (column): reflection across $\{x_0 = 0\}$
  ($\mathrm{conv}\{0, -e_0, e_1, e_2\} \subset \{x_0 \le 0, x_1, x_2 \ge 0\}$),
- component `2` (spindle sledge): reflection across $\{x_0 = 0, x_1 = 0\}$
  ($\mathrm{conv}\{0, -e_0, -e_1, e_2\} \subset \{x_0 \le 0, x_1 \le 0, x_2 \ge 0\}$). -/
noncomputable def threePartSimplex3D :
    Fin 3 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3
  | ⟨0, _⟩ => Affine.Simplex.stdEuclideanSimplex 3
  | ⟨1, _⟩ =>
      (Affine.Simplex.stdEuclideanSimplex 3).map
        (diagSignIso3D ![-1, 1, 1] sign_col_valid).toAffineIsometryEquiv.toAffineMap
        (diagSignIso3D ![-1, 1, 1] sign_col_valid).injective
  | ⟨2, _⟩ =>
      (Affine.Simplex.stdEuclideanSimplex 3).map
        (diagSignIso3D ![-1, -1, 1] sign_sledge_valid).toAffineIsometryEquiv.toAffineMap
        (diagSignIso3D ![-1, -1, 1] sign_sledge_valid).injective

private lemma volume_real_stdEuclideanSimplex_three :
    volume.real (Affine.Simplex.stdEuclideanSimplex 3).closedSimplex = 1 / 6 := by
  rw [SimplexSpline.volume_real_closedSimplex, ← Affine.Simplex.orientationDet_def,
    Affine.Simplex.orientationDet_stdEuclideanSimplex]
  norm_num [Nat.factorial]

private lemma volume_real_diagSign_stdEuclideanSimplex
    (s : Fin 3 → ℝ) (hs : ∀ k : Fin 3, s k = 1 ∨ s k = -1) :
    volume.real ((Affine.Simplex.stdEuclideanSimplex 3).map
      (diagSignIso3D s hs).toAffineIsometryEquiv.toAffineMap
      (diagSignIso3D s hs).injective).closedSimplex = 1 / 6 := by
  let e := diagSignIso3D s hs
  let σ := (Affine.Simplex.stdEuclideanSimplex 3).map
    e.toAffineIsometryEquiv.toAffineMap e.injective
  change volume.real σ.closedSimplex = 1 / 6
  rw [SimplexSpline.volume_real_closedSimplex]
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  have hmat : LinearMap.toMatrix b b σ.coordLinear = Matrix.diagonal s := by
    ext k j
    rw [LinearMap.toMatrix_apply, PiLp.basisFun_repr, PiLp.basisFun_apply]
    rw [Affine.Simplex.coordLinear_single]
    have hpts : σ.points j.succ - σ.points 0 = e (EuclideanSpace.single j (1 : ℝ)) := by
      change e (EuclideanSpace.single j (1 : ℝ)) - e 0 = e (EuclideanSpace.single j (1 : ℝ))
      rw [map_zero, sub_zero]
    rw [hpts, one_smul]
    dsimp only [e]
    rw [diagSignIso3D_apply, Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; simp [EuclideanSpace.single]
    · simp [hkj, EuclideanSpace.single]
  have hdet : LinearMap.det σ.coordLinear = ∏ k : Fin 3, s k := by
    rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]
  have habs : |LinearMap.det σ.coordLinear| = 1 := by
    rw [hdet, Finset.abs_prod]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    rcases hs k with hk | hk <;> simp [hk]
  rw [habs]
  norm_num [Nat.factorial]

/-- Every component tetrahedron in `threePartSimplex3D` has Euclidean volume `1 / 6`. -/
theorem volume_real_threePartSimplex3D (i : Fin 3) :
    volume.real (threePartSimplex3D i).closedSimplex = 1 / 6 := by
  fin_cases i
  · exact volume_real_stdEuclideanSimplex_three
  · exact volume_real_diagSign_stdEuclideanSimplex ![-1, 1, 1] sign_col_valid
  · exact volume_real_diagSign_stdEuclideanSimplex ![-1, -1, 1] sign_sledge_valid

/-- Pairwise open-interior disjointness of the three 3D component tetrahedra
`threePartSimplex3D`. -/
theorem pairwise_disjoint_openSimplex_threePartSimplex3D :
    Pairwise (fun i j : Fin 3 ↦
      Disjoint (threePartSimplex3D i).openSimplex (threePartSimplex3D j).openSimplex) := by
  have hmem0 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (threePartSimplex3D 0).openSimplex) :
      0 < x 0 ∧ 0 < x 1 := by
    rw [Affine.Simplex.mem_openSimplex_iff] at hx
    obtain ⟨α, hα, _, hx_eq⟩ := hx
    have hst : (Affine.Simplex.stdEuclideanSimplex 3).coordMap α = α :=
      Affine.Simplex.stdEuclideanSimplex_coordMap_apply α
    rw [show threePartSimplex3D 0 = Affine.Simplex.stdEuclideanSimplex 3 from rfl, hst] at hx_eq
    subst hx_eq
    exact ⟨hα 0, hα 1⟩
  have hmem1 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (threePartSimplex3D 1).openSimplex) :
      x 0 < 0 ∧ 0 < x 1 := by
    let e := diagSignIso3D ![-1, 1, 1] sign_col_valid
    have hs : x ∈ e '' (Affine.Simplex.stdEuclideanSimplex 3).openSimplex := by
      have hx' : x ∈ interior (e.toHomeomorph ''
          (Affine.Simplex.stdEuclideanSimplex 3).closedSimplex) := by
        simpa [threePartSimplex3D, Affine.Simplex.openSimplex_def,
          Affine.Simplex.map_closedSimplex] using hx
      rw [← e.toHomeomorph.image_interior] at hx'
      exact hx'
    obtain ⟨y, hy, rfl⟩ := hs
    have hy0 := hmem0 hy
    refine ⟨?_, ?_⟩
    · rw [diagSignIso3D_apply]
      change (-1 : ℝ) * y 0 < 0
      linarith [hy0.1]
    · rw [diagSignIso3D_apply]
      change (1 : ℝ) * y 1 > 0
      linarith [hy0.2]
  have hmem2 {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (threePartSimplex3D 2).openSimplex) :
      x 0 < 0 ∧ x 1 < 0 := by
    let e := diagSignIso3D ![-1, -1, 1] sign_sledge_valid
    have hs : x ∈ e '' (Affine.Simplex.stdEuclideanSimplex 3).openSimplex := by
      have hx' : x ∈ interior (e.toHomeomorph ''
          (Affine.Simplex.stdEuclideanSimplex 3).closedSimplex) := by
        simpa [threePartSimplex3D, Affine.Simplex.openSimplex_def,
          Affine.Simplex.map_closedSimplex] using hx
      rw [← e.toHomeomorph.image_interior] at hx'
      exact hx'
    obtain ⟨y, hy, rfl⟩ := hs
    have hy0 := hmem0 hy
    refine ⟨?_, ?_⟩
    · rw [diagSignIso3D_apply]
      change (-1 : ℝ) * y 0 < 0
      linarith [hy0.1]
    · rw [diagSignIso3D_apply]
      change (-1 : ℝ) * y 1 < 0
      linarith [hy0.2]
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · linarith [(hmem0 hxi).1, (hmem1 hxj).1]
  · linarith [(hmem0 hxi).1, (hmem2 hxj).1]
  · linarith [(hmem1 hxi).1, (hmem0 hxj).1]
  · exact absurd rfl hij
  · linarith [(hmem1 hxi).2, (hmem2 hxj).2]
  · linarith [(hmem2 hxi).1, (hmem0 hxj).1]
  · linarith [(hmem2 hxi).2, (hmem1 hxj).2]
  · exact absurd rfl hij

private lemma memLp_two_closedSimplex {d : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Continuous g) :
    MemLp g 2 (volume.restrict σ.closedSimplex) := by
  have _ : Fact (volume σ.closedSimplex < ⊤) := ⟨σ.isCompact_closedSimplex.measure_lt_top⟩
  obtain ⟨C, hC⟩ := σ.isCompact_closedSimplex.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem σ.isClosed_closedSimplex.measurableSet] with x hx
  exact hC x hx

/-- Canonical linear embedding of `contDiffOneSubmodule3D` into $L^2(\sigma)$ for any 3D
tetrahedron $\sigma \subset \mathbb{R}^3$. -/
noncomputable def toSimplexL2 (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    contDiffOneSubmodule3D →ₗ[ℝ] Lp ℝ 2 (volume.restrict σ.closedSimplex) where
  toFun u :=
    (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D u).continuous).toLp
      (u : EuclideanSpace ℝ (Fin 3) → ℝ)
  map_add' u v :=
    MemLp.toLp_add
      (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D u).continuous)
      (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D v).continuous)
  map_smul' r u := by
    simpa using MemLp.toLp_const_smul r
      (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D u).continuous)

/-- The $L^2(\sigma)$ inner product of `toSimplexL2 σ u` and `toSimplexL2 σ v` equals the
Lebesgue integral $\int_\sigma u(x) v(x)\,\mathrm{d}x$. -/
theorem inner_toSimplexL2 (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (u v : contDiffOneSubmodule3D) :
    ⟪toSimplexL2 σ u, toSimplexL2 σ v⟫ =
      ∫ x in σ.closedSimplex,
        (u : EuclideanSpace ℝ (Fin 3) → ℝ) x * (v : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
  dsimp only [toSimplexL2, LinearMap.coe_mk, AddHom.coe_mk]
  rw [L2.inner_def]
  have hu :=
    (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D u).continuous).coeFn_toLp
  have hv :=
    (memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D v).continuous).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with x hxu hxv
  simp [hxu, hxv, mul_comm]

/-- $P_1$ barycentric nodal basis functions $\varphi_k(x) = \lambda_k(x)$ (`k : Fin 4`) on a 3D
tetrahedron $\sigma$, packaged as elements of `contDiffOneSubmodule3D`. -/
noncomputable def p1TetBasis (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (k : Fin 4) : contDiffOneSubmodule3D :=
  ⟨FiniteElement.barycentricCoord σ k,
    (contDiffOneSubmodule3D_def _).mpr (affineMap_contDiff (FiniteElement.barycentricCoord σ k))⟩

@[simp, grind =]
theorem p1TetBasis_apply (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (k : Fin 4) (x : EuclideanSpace ℝ (Fin 3)) :
    (p1TetBasis σ k : EuclideanSpace ℝ (Fin 3) → ℝ) x =
      FiniteElement.barycentricCoord σ k x := by rfl

/-- Linear independence of the four barycentric $P_1$ basis functions on a 3D tetrahedron. -/
theorem linearIndependent_p1TetBasis (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    LinearIndependent ℝ (p1TetBasis σ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have hval := congrArg (fun u : contDiffOneSubmodule3D ↦ (u : EuclideanSpace ℝ (Fin 3) → ℝ)
    (σ.points k)) hc
  have hsum :
      (∑ i : Fin 4, c i * FiniteElement.barycentricCoord σ i (σ.points k)) = 0 := by
    simpa [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul] using hval
  simpa [FiniteElement.barycentricCoord_apply_vertex] using hsum

/-- Injectivity of `toSimplexL2 σ` restricted to the span of `p1TetBasis σ`. -/
theorem injective_toSimplexL2_p1TetBasis (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    Function.Injective
      ((toSimplexL2 σ).domRestrict (Submodule.span ℝ (Set.range (p1TetBasis σ)))) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨w, hw⟩ hker
  have hw0 : toSimplexL2 σ w = 0 := by simpa using hker
  have hw_mem := memLp_two_closedSimplex σ (contDiff_of_mem_contDiffOneSubmodule3D w).continuous
  have hae : (w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict σ.closedSimplex] 0 := by
    have hcoe : (toSimplexL2 σ w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict σ.closedSimplex]
        (w : EuclideanSpace ℝ (Fin 3) → ℝ) := hw_mem.coeFn_toLp
    have h0 : (toSimplexL2 σ w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[volume.restrict σ.closedSimplex]
        0 := by
      have hz := Lp.coeFn_zero ℝ 2 (volume.restrict σ.closedSimplex)
      rw [← hw0] at hz
      exact hz
    exact hcoe.symm.trans h0
  have hcont : Continuous (w : EuclideanSpace ℝ (Fin 3) → ℝ) :=
    (contDiff_of_mem_contDiffOneSubmodule3D w).continuous
  have hzero_open : ∀ x ∈ σ.openSimplex, (w : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    intro x hx
    by_contra hne
    have hopen_nz : IsOpen (σ.openSimplex ∩ {y | (w : EuclideanSpace ℝ (Fin 3) → ℝ) y ≠ 0}) :=
      σ.isOpen_openSimplex.inter (isOpen_ne_fun hcont continuous_const)
    have hmeas_pos :
        0 < volume (σ.openSimplex ∩ {y | (w : EuclideanSpace ℝ (Fin 3) → ℝ) y ≠ 0}) :=
      hopen_nz.measure_pos volume ⟨x, hx, hne⟩
    have hnull :
        volume (σ.closedSimplex ∩ {y | (w : EuclideanSpace ℝ (Fin 3) → ℝ) y ≠ 0}) = 0 := by
      have h1 : volume.restrict σ.closedSimplex
          {y | (w : EuclideanSpace ℝ (Fin 3) → ℝ) y ≠ 0} = 0 := ae_iff.mp hae
      rwa [Measure.restrict_apply (isOpen_ne_fun hcont continuous_const).measurableSet,
        Set.inter_comm] at h1
    exact hmeas_pos.ne' (measure_mono_null
      (inter_subset_inter_left _ σ.openSimplex_subset_closedSimplex) hnull)
  have hzero_closed : ∀ x ∈ σ.closedSimplex, (w : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    rw [← σ.closure_openSimplex]
    exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr hzero_open
  rw [Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨c, rfl⟩ := hw
  have hc0 : ∀ k : Fin 4, c k = 0 := fun k ↦ by
    have hk := hzero_closed (σ.points k) (σ.point_mem_closedSimplex k)
    simpa [Submodule.coe_sum, SetLike.val_smul, smul_eq_mul,
      FiniteElement.barycentricCoord_apply_vertex] using hk
  ext x
  simp [hc0]

/-- Three-dimensional interior conductive diffusion bilinear form
$(u, v) \mapsto \int_\sigma \lambda \langle \nabla u(x), \nabla v(x) \rangle\,\mathrm{d}x$ on
`contDiffOneSubmodule3D`. -/
noncomputable def tetDiffForm (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (lam : ℝ) :
    contDiffOneSubmodule3D →ₗ[ℝ] contDiffOneSubmodule3D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun u v ↦ ∫ x in σ.closedSimplex,
      lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x, ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ)
    (fun u₁ u₂ v ↦ by
      have hu₁d := (contDiff_of_mem_contDiffOneSubmodule3D u₁).differentiable one_ne_zero
      have hu₂d := (contDiff_of_mem_contDiffOneSubmodule3D u₂).differentiable one_ne_zero
      have hi₁ : IntegrableOn (fun x ↦ lam * ⟪∇ (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) σ.closedSimplex :=
        ((continuous_const.mul ((continuous_gradient_of_contDiffOne3D u₁).inner
          (continuous_gradient_of_contDiffOne3D v))).continuousOn).integrableOn_compact
            σ.isCompact_closedSimplex
      have hi₂ : IntegrableOn (fun x ↦ lam * ⟪∇ (u₂ : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) σ.closedSimplex :=
        ((continuous_const.mul ((continuous_gradient_of_contDiffOne3D u₂).inner
          (continuous_gradient_of_contDiffOne3D v))).continuousOn).integrableOn_compact
            σ.isCompact_closedSimplex
      rw [← integral_add hi₁ hi₂]
      refine setIntegral_congr_fun σ.isClosed_closedSimplex.measurableSet fun x _ ↦ ?_
      have hgu : ∇ ((u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) + (u₂ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
          ∇ (u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x +
            ∇ (u₂ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        simp only [gradient, fderiv_add (hu₁d x) (hu₂d x), map_add]
      change lam *
        ⟪∇ ((u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) + (u₂ : EuclideanSpace ℝ (Fin 3) → ℝ)) x,
          ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ = _
      rw [hgu, inner_add_left]
      ring)
    (fun r u v ↦ by
      have hud := (contDiff_of_mem_contDiffOneSubmodule3D u).differentiable one_ne_zero
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun σ.isClosed_closedSimplex.measurableSet fun x _ ↦ ?_
      have hgu : ∇ (r • (u : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
          r • ∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        simp only [gradient, fderiv_const_smul (hud x), map_smul]
      change lam * ⟪∇ (r • (u : EuclideanSpace ℝ (Fin 3) → ℝ)) x,
        ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ = _
      rw [hgu, real_inner_smul_left]
      ring)
    (fun u v₁ v₂ ↦ by
      have hv₁d := (contDiff_of_mem_contDiffOneSubmodule3D v₁).differentiable one_ne_zero
      have hv₂d := (contDiff_of_mem_contDiffOneSubmodule3D v₂).differentiable one_ne_zero
      have hi₁ : IntegrableOn (fun x ↦ lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          ∇ (v₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) σ.closedSimplex :=
        ((continuous_const.mul ((continuous_gradient_of_contDiffOne3D u).inner
          (continuous_gradient_of_contDiffOne3D v₁))).continuousOn).integrableOn_compact
            σ.isCompact_closedSimplex
      have hi₂ : IntegrableOn (fun x ↦ lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          ∇ (v₂ : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) σ.closedSimplex :=
        ((continuous_const.mul ((continuous_gradient_of_contDiffOne3D u).inner
          (continuous_gradient_of_contDiffOne3D v₂))).continuousOn).integrableOn_compact
            σ.isCompact_closedSimplex
      rw [← integral_add hi₁ hi₂]
      refine setIntegral_congr_fun σ.isClosed_closedSimplex.measurableSet fun x _ ↦ ?_
      have hgv : ∇ ((v₁ : EuclideanSpace ℝ (Fin 3) → ℝ) + (v₂ : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
          ∇ (v₁ : EuclideanSpace ℝ (Fin 3) → ℝ) x +
            ∇ (v₂ : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        simp only [gradient, fderiv_add (hv₁d x) (hv₂d x), map_add]
      change lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        ∇ ((v₁ : EuclideanSpace ℝ (Fin 3) → ℝ) + (v₂ : EuclideanSpace ℝ (Fin 3) → ℝ)) x⟫_ℝ = _
      rw [hgv, inner_add_right]
      ring)
    (fun r u v ↦ by
      have hvd := (contDiff_of_mem_contDiffOneSubmodule3D v).differentiable one_ne_zero
      rw [smul_eq_mul, ← integral_const_mul]
      refine setIntegral_congr_fun σ.isClosed_closedSimplex.measurableSet fun x _ ↦ ?_
      have hgv : ∇ (r • (v : EuclideanSpace ℝ (Fin 3) → ℝ)) x =
          r • ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x := by
        simp only [gradient, fderiv_const_smul (hvd x), map_smul]
      change lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        ∇ (r • (v : EuclideanSpace ℝ (Fin 3) → ℝ)) x⟫_ℝ = _
      rw [hgv, real_inner_smul_right]
      ring)

@[simp, grind =]
theorem tetDiffForm_apply (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (lam : ℝ)
    (u v : contDiffOneSubmodule3D) :
    tetDiffForm σ lam u v = ∫ x in σ.closedSimplex,
      lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
        ∇ (v : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ := by rfl

/-- Canonical 2D triangular boundary/interface $L^2$ trace space $L^2(\Delta_2)$ on the reference
2-simplex `stdEuclideanSimplex 2`. -/
abbrev TriangleTraceL2 : Type :=
  Lp ℝ 2 (volume.restrict (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex)

private lemma memLp_faceTrace
    (ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (hι : Continuous ι)
    (u : contDiffOneSubmodule3D) :
    MemLp (fun y ↦ (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y)) 2
      (volume.restrict (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex) :=
  memLp_two_closedSimplex (Affine.Simplex.stdEuclideanSimplex 2)
    ((contDiff_of_mem_contDiffOneSubmodule3D u).continuous.comp hι)

/-- Linear trace map `u ↦ (y ↦ u (ι y))` into `TriangleTraceL2` along a continuous 2D face
parametrization `ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def faceTraceLinear
    (ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (hι : Continuous ι) :
    contDiffOneSubmodule3D →ₗ[ℝ] TriangleTraceL2 where
  toFun u := (memLp_faceTrace ι hι u).toLp (fun y ↦ (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y))
  map_add' u v := MemLp.toLp_add (memLp_faceTrace ι hι u) (memLp_faceTrace ι hι v)
  map_smul' r u := MemLp.toLp_const_smul r (memLp_faceTrace ι hι u)

/-- Inner product of two `faceTraceLinear` boundary/interface traces as a 2D reference-triangle
Lebesgue integral. -/
theorem inner_faceTraceLinear
    (ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (hι : Continuous ι)
    (u v : contDiffOneSubmodule3D) :
    ⟪faceTraceLinear ι hι u, faceTraceLinear ι hι v⟫ =
      ∫ y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
        (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y) *
          (v : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y) := by
  rw [L2.inner_def]
  have hu := (memLp_faceTrace ι hι u).coeFn_toLp
  have hv := (memLp_faceTrace ι hι v).coeFn_toLp
  refine integral_congr_ae ?_
  filter_upwards [hu, hv] with y hyu hyv
  change ⟪(faceTraceLinear ι hι u : EuclideanSpace ℝ (Fin 2) → ℝ) y,
      (faceTraceLinear ι hι v : EuclideanSpace ℝ (Fin 2) → ℝ) y⟫ = _
  dsimp only [faceTraceLinear, LinearMap.coe_mk, AddHom.coe_mk] at hyu hyv ⊢
  simp [hyu, hyv, mul_comm]

/-- 2D boundary parametrization of the environmental outer face
$\{x_2 = 0\} \subset \partial \sigma_0$. -/
def faceEnvEmbed (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![y 0, y 1, 0]

/-- 2D interface parametrization of the shared bed–column face
$\{x_0 = 0\} \subset \partial \sigma_0 \cap \partial \sigma_1$. -/
def face01Embed (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, y 0, y 1]

/-- 2D interface parametrization of the shared column–sledge face
$\{x_1 = 0\} \subset \partial \sigma_1 \cap \partial \sigma_2$. -/
def face12Embed (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-y 0, 0, y 1]

private lemma continuous_faceEnvEmbed : Continuous faceEnvEmbed := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  · exact continuous_const

private lemma continuous_face01Embed : Continuous face01Embed := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

private lemma continuous_face12Embed : Continuous face12Embed := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp ?_
  refine continuous_pi fun k ↦ ?_
  fin_cases k
  · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).neg
  · exact continuous_const
  · exact PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1

/-- Geometric face membership: `faceEnvEmbed` maps `(stdEuclideanSimplex 2).closedSimplex` into
component `0` (`threePartSimplex3D 0`), `face01Embed` maps into the shared interface of
components `0` and `1`, and `face12Embed` maps into the shared interface of components `1` and `2`.
-/
theorem faceEmbed_mem_closedSimplex
    {y : EuclideanSpace ℝ (Fin 2)}
    (hy : y ∈ (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex) :
    faceEnvEmbed y ∈ (threePartSimplex3D 0).closedSimplex ∧
      face01Embed y ∈
        (threePartSimplex3D 0).closedSimplex ∩ (threePartSimplex3D 1).closedSimplex ∧
      face12Embed y ∈
        (threePartSimplex3D 1).closedSimplex ∩ (threePartSimplex3D 2).closedSimplex := by
  rw [Affine.Simplex.stdEuclideanSimplex_closedSimplex, TauCeti.mem_fullSimplex_iff] at hy
  obtain ⟨hy_nonneg, hy_sum⟩ := hy
  rw [Fin.sum_univ_two] at hy_sum
  have hy0 : 0 ≤ y 0 := hy_nonneg 0
  have hy1 : 0 ≤ y 1 := hy_nonneg 1
  have h0_mem : ∀ z : EuclideanSpace ℝ (Fin 3),
      (∀ k : Fin 3, 0 ≤ z k) → ∑ k : Fin 3, z k ≤ 1 →
        z ∈ (threePartSimplex3D 0).closedSimplex := by
    intro z hz hsum
    change z ∈ (Affine.Simplex.stdEuclideanSimplex 3).closedSimplex
    rw [Affine.Simplex.stdEuclideanSimplex_closedSimplex, TauCeti.mem_fullSimplex_iff]
    exact ⟨hz, hsum⟩
  have hmap1 :
      (threePartSimplex3D 1).closedSimplex =
        (diagSignIso3D ![-1, 1, 1] sign_col_valid) '' (threePartSimplex3D 0).closedSimplex :=
    Affine.Simplex.map_closedSimplex (Affine.Simplex.stdEuclideanSimplex 3)
      (diagSignIso3D ![-1, 1, 1] sign_col_valid).toAffineIsometryEquiv.toAffineMap
      (diagSignIso3D ![-1, 1, 1] sign_col_valid).injective
  have hmap2 :
      (threePartSimplex3D 2).closedSimplex =
        (diagSignIso3D ![-1, -1, 1] sign_sledge_valid) '' (threePartSimplex3D 0).closedSimplex :=
    Affine.Simplex.map_closedSimplex (Affine.Simplex.stdEuclideanSimplex 3)
      (diagSignIso3D ![-1, -1, 1] sign_sledge_valid).toAffineIsometryEquiv.toAffineMap
      (diagSignIso3D ![-1, -1, 1] sign_sledge_valid).injective
  have h_env : faceEnvEmbed y ∈ (threePartSimplex3D 0).closedSimplex := by
    refine h0_mem (faceEnvEmbed y) ?_ ?_
    · intro k; fin_cases k <;> simp [faceEnvEmbed, hy0, hy1]
    · simp [faceEnvEmbed, Fin.sum_univ_three, hy_sum]
  have h_01_0 : face01Embed y ∈ (threePartSimplex3D 0).closedSimplex := by
    refine h0_mem (face01Embed y) ?_ ?_
    · intro k; fin_cases k <;> simp [face01Embed, hy0, hy1]
    · simp [face01Embed, Fin.sum_univ_three, hy_sum]
  have h_01_1 : face01Embed y ∈ (threePartSimplex3D 1).closedSimplex := by
    rw [hmap1]
    refine ⟨face01Embed y, h_01_0, ?_⟩
    ext k
    fin_cases k <;> simp [face01Embed, diagSignIso3D_apply]
  let z12 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![y 0, 0, y 1]
  have hz12_0 : z12 ∈ (threePartSimplex3D 0).closedSimplex := by
    refine h0_mem z12 ?_ ?_
    · intro k; fin_cases k <;> simp [z12, hy0, hy1]
    · simp [z12, Fin.sum_univ_three, hy_sum]
  have h_12_1 : face12Embed y ∈ (threePartSimplex3D 1).closedSimplex := by
    rw [hmap1]
    refine ⟨z12, hz12_0, ?_⟩
    ext k
    fin_cases k <;> simp [z12, face12Embed, diagSignIso3D_apply]
  have h_12_2 : face12Embed y ∈ (threePartSimplex3D 2).closedSimplex := by
    rw [hmap2]
    refine ⟨z12, hz12_0, ?_⟩
    ext k
    fin_cases k <;> simp [z12, face12Embed, diagSignIso3D_apply]
  exact ⟨h_env, ⟨h_01_0, h_01_1⟩, ⟨h_12_1, h_12_2⟩⟩

private lemma volume_real_stdEuclideanSimplex_two :
    volume.real (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex = 1 / 2 := by
  rw [SimplexSpline.volume_real_closedSimplex, ← Affine.Simplex.orientationDet_def,
    Affine.Simplex.orientationDet_stdEuclideanSimplex]
  norm_num [Nat.factorial]

/-- Single 3D tetrahedral $P_1$ thermal component on $\sigma \subset \mathbb{R}^3$ with material
parameters `ρ`, `cp`, `lam` and environmental 2D face Robin cooling with coefficient `αEnv`. -/
noncomputable def mkP1TetComponent (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (ρ cp lam αEnv : ℝ) (hρ : 0 < ρ) (hcp : 0 < cp) (hlam : 0 < lam) (hαEnv : 0 ≤ αEnv) :
    ThermalComponent where
  H := Lp ℝ 2 (volume.restrict σ.closedSimplex)
  V := contDiffOneSubmodule3D
  ιL2 := toSimplexL2 σ
  dof := 4
  Φ := p1TetBasis σ
  basisLI := linearIndependent_p1TetBasis σ
  injOnSpan := injective_toSimplexL2_p1TetBasis σ
  ρ := ρ
  cp := cp
  ρ_pos := hρ
  cp_pos := hcp
  diffForm := tetDiffForm σ lam
  diffForm_symm u v := by
    rw [tetDiffForm_apply, tetDiffForm_apply]
    exact setIntegral_congr_fun σ.isClosed_closedSimplex.measurableSet fun x _ ↦ by
      rw [real_inner_comm]
  diffForm_nonneg u := by
    rw [tetDiffForm_apply]
    refine setIntegral_nonneg_of_ae (Eventually.of_forall fun x ↦ ?_)
    change 0 ≤ lam * ⟪∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x,
      ∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ
    exact mul_nonneg hlam.le real_inner_self_nonneg
  GEnv := TriangleTraceL2
  traceEnv := faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed
  αEnv := αEnv
  αEnv_nonneg := hαEnv

/-- Three distinct 3D machine-tool tetrahedral components (`0`: bed, `1`: column, `2`: spindle
sledge) with positive densities `1, 2, 3`, heat capacities `2, 3, 4`, and conductivities `1, 2, 3`,
and environmental Robin cooling `αEnv = 1` on the outer face $\{x_2 = 0\}$ of component `0`. -/
noncomputable def threePartComp3D : Fin 3 → ThermalComponent
  | ⟨0, _⟩ => mkP1TetComponent (threePartSimplex3D 0) 1 2 1 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨1, _⟩ => mkP1TetComponent (threePartSimplex3D 1) 2 3 2 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  | ⟨2, _⟩ => mkP1TetComponent (threePartSimplex3D 2) 3 4 3 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Two internal 2D triangular coupling interfaces in $\mathbb{R}^3$:
- bed↔column (`0 ↔ 1`, `αCoupling = 1`) along $\{x_0 = 0\}$,
- column↔spindle sledge (`1 ↔ 2`, `αCoupling = 2`) along $\{x_1 = 0\}$. -/
noncomputable def threePartIface3D : Fin 2 → ThermalInterface threePartComp3D
  | ⟨0, _⟩ =>
    { left := 0, right := 1, G := TriangleTraceL2,
      traceLeft := faceTraceLinear face01Embed continuous_face01Embed,
      traceRight := faceTraceLinear face01Embed continuous_face01Embed,
      αCoupling := 1, αCoupling_nonneg := by norm_num }
  | ⟨1, _⟩ =>
    { left := 1, right := 2, G := TriangleTraceL2,
      traceLeft := faceTraceLinear face12Embed continuous_face12Embed,
      traceRight := faceTraceLinear face12Embed continuous_face12Embed,
      αCoupling := 2, αCoupling_nonneg := by norm_num }

/-- Concrete 3D three-component (bed, column, spindle sledge) $P_1$ tetrahedral finite-element
`ThermalGalerkin` machine-tool model on $\mathbb{R}^3$ (`4` nodal DOFs per tetrahedron, `12` total
DOFs, genuine 3D $L^2(\Omega^{(i)})$ spaces, and 2D triangular boundary/interface $L^2$ trace
spaces). -/
noncomputable def coupledThreePartModel3D : ThermalGalerkin where
  nComp := 3
  nIface := 2
  comp := threePartComp3D
  iface := threePartIface3D

/-- Definitional unfolding of `coupledThreePartModel3D`. -/
theorem coupledThreePartModel3D_def :
    coupledThreePartModel3D =
      { nComp := 3, nIface := 2, comp := threePartComp3D, iface := threePartIface3D } := by rfl

/-- Total spatial degree-of-freedom count of `coupledThreePartModel3D` is $3 \times 4 = 12$. -/
theorem card_dof_coupledThreePartModel3D :
    Fintype.card coupledThreePartModel3D.Dof = 12 := by
  change Fintype.card (Σ i : Fin 3, Fin (threePartComp3D i).dof) = 12
  rw [Fintype.card_sigma, Fin.sum_univ_three]
  rfl

/-- Every component mass matrix entry of `coupledThreePartModel3D` equals the exact 3D
tetrahedral $L^2(\Omega^{(i)})$ integral
$\int_{\sigma_i} \lambda_k^{(i)}(x)\lambda_l^{(i)}(x)\,\mathrm{d}x$. -/
theorem comp_massMatrix_eq_integral_coupledThreePartModel3D
    (i : Fin coupledThreePartModel3D.nComp)
    (k : Fin (coupledThreePartModel3D.comp i).dof)
    (l : Fin (coupledThreePartModel3D.comp i).dof) :
    (coupledThreePartModel3D.comp i).massMatrix k l =
      ∫ x in (threePartSimplex3D
          (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel3D_def) i)).closedSimplex,
        FiniteElement.barycentricCoord (threePartSimplex3D
            (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel3D_def) i))
            (Fin.cast (by fin_cases i <;> rfl) k) x *
          FiniteElement.barycentricCoord (threePartSimplex3D
              (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel3D_def) i))
            (Fin.cast (by fin_cases i <;> rfl) l) x := by
  fin_cases i <;>
    · rw [ThermalComponent.massMatrix_apply]
      change ⟪toSimplexL2 _ (p1TetBasis _ _), toSimplexL2 _ (p1TetBasis _ _)⟫ = _
      rw [real_inner_comm, inner_toSimplexL2]
      rfl

private lemma integral_barycentric_tet_diag (i : Fin 3) (k : Fin 4) :
    ∫ x in (threePartSimplex3D i).closedSimplex,
        FiniteElement.barycentricCoord (threePartSimplex3D i) k x *
          FiniteElement.barycentricCoord (threePartSimplex3D i) k x = 1 / 60 := by
  let μ : Fin 4 → ℕ := fun m ↦ if m = k then 2 else 0
  have hprod : ∀ x,
      FiniteElement.barycentricCoord (threePartSimplex3D i) k x *
        FiniteElement.barycentricCoord (threePartSimplex3D i) k x =
      ∏ m : Fin 4, (FiniteElement.barycentricCoord (threePartSimplex3D i) m x) ^ (μ m) := by
    intro x
    rw [Finset.prod_eq_single k]
    · simp [μ, sq]
    · intro m _ hm; simp [μ, hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  simp_rw [hprod]
  rw [FiniteElement.integral_prod_barycentricCoord_pow_closedSimplex (threePartSimplex3D i) μ,
    volume_real_threePartSimplex3D i]
  have hfac_prod : (∏ m : Fin 4, ((μ m).factorial : ℝ)) = 2 := by
    rw [Finset.prod_eq_single k]
    · simp [μ]
    · intro m _ hm; simp [μ, hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hsum_mu : (∑ m : Fin 4, μ m) = 2 := by
    rw [Finset.sum_eq_single k]
    · simp [μ]
    · intro m _ hm; simp [μ, hm]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hfac_prod, hsum_mu]
  norm_num [Nat.factorial]

private lemma integral_barycentric_tet_offDiag (i : Fin 3) {k l : Fin 4} (hkl : k ≠ l) :
    ∫ x in (threePartSimplex3D i).closedSimplex,
        FiniteElement.barycentricCoord (threePartSimplex3D i) k x *
          FiniteElement.barycentricCoord (threePartSimplex3D i) l x = 1 / 120 := by
  let μ : Fin 4 → ℕ := fun m ↦ if m = k ∨ m = l then 1 else 0
  have hprod : ∀ x,
      FiniteElement.barycentricCoord (threePartSimplex3D i) k x *
        FiniteElement.barycentricCoord (threePartSimplex3D i) l x =
      ∏ m : Fin 4, (FiniteElement.barycentricCoord (threePartSimplex3D i) m x) ^ (μ m) := by
    intro x
    have hmul : (∏ m : Fin 4, (FiniteElement.barycentricCoord (threePartSimplex3D i) m x) ^ (μ m)) =
        ∏ m ∈ ({k, l} : Finset (Fin 4)),
          (FiniteElement.barycentricCoord (threePartSimplex3D i) m x) ^ (μ m) := by
      rw [← Finset.prod_subset (Finset.subset_univ {k, l})]
      intro m _ hm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [μ, hm.1, hm.2]
    rw [hmul, Finset.prod_pair hkl]
    simp [μ]
  simp_rw [hprod]
  rw [FiniteElement.integral_prod_barycentricCoord_pow_closedSimplex (threePartSimplex3D i) μ,
    volume_real_threePartSimplex3D i]
  have hfac_prod : (∏ m : Fin 4, ((μ m).factorial : ℝ)) = 1 := by
    refine Finset.prod_eq_one fun m _ ↦ ?_
    by_cases hm : m = k ∨ m = l <;> simp [μ, hm]
  have hsum_mu : (∑ m : Fin 4, μ m) = 2 := by
    have hsub : (∑ m : Fin 4, μ m) = ∑ m ∈ ({k, l} : Finset (Fin 4)), μ m := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun m _ hm ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      simp [μ, hm.1, hm.2]
    rw [hsub, Finset.sum_pair hkl]
    simp [μ]
  rw [hfac_prod, hsum_mu]
  norm_num [Nat.factorial]

/-- Diagonal entries of each 3D tetrahedral $P_1$ component mass matrix in `coupledThreePartModel3D`
equal `1 / 60`. -/
theorem comp_massMatrix_diag_coupledThreePartModel3D
    (i : Fin coupledThreePartModel3D.nComp)
    (k : Fin (coupledThreePartModel3D.comp i).dof) :
    (coupledThreePartModel3D.comp i).massMatrix k k = 1 / 60 := by
  rw [comp_massMatrix_eq_integral_coupledThreePartModel3D]
  exact integral_barycentric_tet_diag _ _

/-- Off-diagonal entries of each 3D tetrahedral $P_1$ component mass matrix in
`coupledThreePartModel3D` equal `1 / 120`. -/
theorem comp_massMatrix_offDiag_coupledThreePartModel3D
    (i : Fin coupledThreePartModel3D.nComp)
    {k l : Fin (coupledThreePartModel3D.comp i).dof} (hkl : k ≠ l) :
    (coupledThreePartModel3D.comp i).massMatrix k l = 1 / 120 := by
  rw [comp_massMatrix_eq_integral_coupledThreePartModel3D]
  exact integral_barycentric_tet_offDiag _ fun heq ↦
    hkl (Fin.ext (by simpa using congrArg Fin.val heq))

/-- Symmetric positive definiteness of the global $L^2$ mass matrix of `coupledThreePartModel3D`. -/
theorem posDef_massMatrix_coupledThreePartModel3D :
    coupledThreePartModel3D.massMatrix.PosDef :=
  coupledThreePartModel3D.posDef_massMatrix

/-- Symmetric positive definiteness of the global physical heat-capacity mass matrix of
`coupledThreePartModel3D`. -/
theorem posDef_physMassMatrix_coupledThreePartModel3D :
    coupledThreePartModel3D.physMassMatrix.PosDef :=
  coupledThreePartModel3D.posDef_physMassMatrix

private lemma eq_zero_of_tetDiffForm_zero
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (lam : ℝ) (hlam : 0 < lam)
    (c : Fin 4 → ℝ)
    (h0 : tetDiffForm σ lam (∑ k : Fin 4, c k • p1TetBasis σ k)
        (∑ k : Fin 4, c k • p1TetBasis σ k) = 0) :
    ∀ k l : Fin 4, c k = c l := by
  let u : contDiffOneSubmodule3D := ∑ k : Fin 4, c k • p1TetBasis σ k
  have hu_cont : Continuous (fun x ↦ lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) :=
    continuous_const.mul ((continuous_gradient_of_contDiffOne3D u).norm.pow 2)
  have hu_eq :
      (∫ x in σ.closedSimplex, lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) = 0 := by
    rw [tetDiffForm_apply] at h0
    simpa [u, real_inner_self_eq_norm_sq] using h0
  have hzero_open : ∀ x ∈ σ.openSimplex,
      lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 = 0 := by
    intro x hx
    by_contra hne
    have hpos : 0 < lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2 :=
      lt_of_le_of_ne (mul_nonneg hlam.le (sq_nonneg _)) (Ne.symm hne)
    have hi : IntegrableOn (fun y ↦ lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2)
        σ.closedSimplex := hu_cont.continuousOn.integrableOn_compact σ.isCompact_closedSimplex
    have hhalf_open : IsOpen (σ.openSimplex ∩
        {y | (lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) / 2 <
          lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2}) :=
      σ.isOpen_openSimplex.inter (isOpen_lt continuous_const hu_cont)
    let S := σ.openSimplex ∩
      {y | (lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) / 2 <
        lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2}
    have hS_sub : S ⊆ σ.closedSimplex :=
      inter_subset_left.trans σ.openSimplex_subset_closedSimplex
    have hS_meas_pos : 0 < volume.real S := by
      have hne0 : volume S ≠ 0 := (hhalf_open.measure_pos volume ⟨x, hx, half_lt_self hpos⟩).ne'
      have hlt : volume S < ⊤ :=
        (measure_mono hS_sub).trans_lt σ.isCompact_closedSimplex.measure_lt_top
      exact ENNReal.toReal_pos hne0 hlt.ne
    have hlow : (lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) / 2 * volume.real S ≤
        ∫ y in S, lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2 := by
      have hiS :
          IntegrableOn (fun y ↦ lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2) S :=
        hi.mono_set hS_sub
      have hconst : (lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) / 2 * volume.real S =
          ∫ _y in S, (lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ ^ 2) / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [hconst]
      refine setIntegral_mono_on (integrableOn_const (hs :=
        ((measure_mono hS_sub).trans_lt σ.isCompact_closedSimplex.measure_lt_top).ne))
        hiS hhalf_open.measurableSet fun y hy ↦ (hy.2).le
    have hmono : ∫ y in S, lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2 ≤
        ∫ y in σ.closedSimplex, lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y‖ ^ 2 :=
      setIntegral_mono_set hi (Eventually.of_forall fun y ↦ mul_nonneg hlam.le (sq_nonneg _))
        (Eventually.of_forall fun y hy ↦ hS_sub hy)
    nlinarith
  have hgrad_zero_univ : ∀ x : EuclideanSpace ℝ (Fin 3),
      ∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x = 0 := by
    let g : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
      ∑ k : Fin 4, c k • FiniteElement.barycentricCoord σ k
    have hg_coe : (u : EuclideanSpace ℝ (Fin 3) → ℝ) = (g : EuclideanSpace ℝ (Fin 3) → ℝ) := by
      ext y
      have hsum_aff (s : Finset (Fin 4)) :
          (∑ k ∈ s, c k • FiniteElement.barycentricCoord σ k) y =
            ∑ k ∈ s, c k * FiniteElement.barycentricCoord σ k y := by
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [ha, ih, smul_eq_mul]
      simp only [u, g, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, p1TetBasis_apply]
      exact (hsum_aff Finset.univ).symm
    have hfd_const : ∀ x y, fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x =
        fderiv ℝ (u : EuclideanSpace ℝ (Fin 3) → ℝ) y := fun x y ↦ by
      rw [hg_coe]
      have hx_at : HasFDerivAt (fun z ↦ g.linear.toContinuousLinearMap z + g 0)
          g.linear.toContinuousLinearMap x :=
        g.linear.toContinuousLinearMap.hasFDerivAt.add_const (g 0)
      have hy_at : HasFDerivAt (fun z ↦ g.linear.toContinuousLinearMap z + g 0)
          g.linear.toContinuousLinearMap y :=
        g.linear.toContinuousLinearMap.hasFDerivAt.add_const (g 0)
      have hge : (g : EuclideanSpace ℝ (Fin 3) → ℝ) =
          fun z ↦ g.linear.toContinuousLinearMap z + g 0 := by
        ext z
        have h := g.map_vadd 0 z
        simp only [vadd_eq_add, add_zero] at h
        exact h
      rw [hge, hx_at.fderiv, hy_at.fderiv]
    obtain ⟨x₀, hx₀⟩ := σ.openSimplex_nonempty
    have h0x₀ : lam * ‖∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x₀‖ ^ 2 = 0 := hzero_open x₀ hx₀
    have hgx₀ : ∇ (u : EuclideanSpace ℝ (Fin 3) → ℝ) x₀ = 0 := by
      rw [mul_eq_zero] at h0x₀
      rcases h0x₀ with hl | hnorm
      · exact absurd hl hlam.ne'
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    intro x
    rw [gradient, hfd_const x x₀]
    exact hgx₀
  refine grad_eq_zero_of_affine_const_on_simplex σ c fun x ↦ ?_
  have hu_fun : (u : EuclideanSpace ℝ (Fin 3) → ℝ) =
      fun y ↦ ∑ k : Fin 4, c k * FiniteElement.barycentricCoord σ k y := by
    ext y
    simp [u, Pi.smul_apply, smul_eq_mul]
  rw [← hu_fun]
  exact hgrad_zero_univ x

private lemma inner_faceTraceLinear_const (ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hι : Continuous ι) (u : contDiffOneSubmodule3D) (c : ℝ)
    (hu : ∀ x : EuclideanSpace ℝ (Fin 3), (u : EuclideanSpace ℝ (Fin 3) → ℝ) x = c) :
    ⟪faceTraceLinear ι hι u, faceTraceLinear ι hι u⟫ = (1 / 2 : ℝ) * c ^ 2 := by
  rw [inner_faceTraceLinear]
  have hcongr : (∫ y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
      (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y) *
        (u : EuclideanSpace ℝ (Fin 3) → ℝ) (ι y)) =
      ∫ _y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex, c ^ 2 := by
    refine setIntegral_congr_fun
      (Affine.Simplex.stdEuclideanSimplex 2).isClosed_closedSimplex.measurableSet fun y _ ↦ ?_
    rw [hu (ι y), sq]
  rw [hcongr, setIntegral_const, smul_eq_mul, volume_real_stdEuclideanSimplex_two]

/-- Symmetric positive definiteness of the global coupled thermal stiffness matrix of
`coupledThreePartModel3D`, combining component interior 3D diffusion, environmental 2D-face Robin
cooling on component `0`, and positive heat exchange across both 2D internal triangular interfaces.
-/
theorem posDef_stiffnessMatrix_coupledThreePartModel3D :
    coupledThreePartModel3D.stiffnessMatrix.PosDef := by
  refine coupledThreePartModel3D.posDef_stiffnessMatrix_of_pos fun u hu hne ↦ ?_
  rw [Submodule.mem_span_range_iff_exists_fun] at hu
  obtain ⟨c, rfl⟩ := hu
  let w := ∑ p : coupledThreePartModel3D.Dof, c p • coupledThreePartModel3D.globalBasis p
  let i0 : Fin coupledThreePartModel3D.nComp := ⟨0, by decide⟩
  let i1 : Fin coupledThreePartModel3D.nComp := ⟨1, by decide⟩
  let i2 : Fin coupledThreePartModel3D.nComp := ⟨2, by decide⟩
  have hw_comp : ∀ i : Fin coupledThreePartModel3D.nComp,
      w i = ∑ k : Fin (coupledThreePartModel3D.comp i).dof,
        c ⟨i, k⟩ • (coupledThreePartModel3D.comp i).Φ k := by
    intro i
    dsimp [w]
    simp only [Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · simp [ThermalGalerkin.globalBasis_apply_same]
    · exact fun j _ hji ↦ Finset.sum_eq_zero fun k _ ↦ by
        rw [ThermalGalerkin.globalBasis_apply_ne _ hji.symm, smul_zero]
    · exact fun hi ↦ absurd (Finset.mem_univ i) hi
  let c0 : Fin 4 → ℝ := fun k ↦ c ⟨i0, k⟩
  let c1 : Fin 4 → ℝ := fun k ↦ c ⟨i1, k⟩
  let c2 : Fin 4 → ℝ := fun k ↦ c ⟨i2, k⟩
  let w0 : contDiffOneSubmodule3D := ∑ k : Fin 4, c0 k • p1TetBasis (threePartSimplex3D 0) k
  let w1 : contDiffOneSubmodule3D := ∑ k : Fin 4, c1 k • p1TetBasis (threePartSimplex3D 1) k
  let w2 : contDiffOneSubmodule3D := ∑ k : Fin 4, c2 k • p1TetBasis (threePartSimplex3D 2) k
  have hform_split :
      coupledThreePartModel3D.coupledForm w w =
        (tetDiffForm (threePartSimplex3D 0) 1 w0 w0 +
          tetDiffForm (threePartSimplex3D 1) 2 w1 w1 +
          tetDiffForm (threePartSimplex3D 2) 3 w2 w2) +
        (1 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0,
            faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0⟫ +
          1 * ⟪faceTraceLinear face01Embed continuous_face01Embed w0 -
            faceTraceLinear face01Embed continuous_face01Embed w1,
            faceTraceLinear face01Embed continuous_face01Embed w0 -
            faceTraceLinear face01Embed continuous_face01Embed w1⟫ +
          2 * ⟪faceTraceLinear face12Embed continuous_face12Embed w1 -
            faceTraceLinear face12Embed continuous_face12Embed w2,
            faceTraceLinear face12Embed continuous_face12Embed w1 -
            faceTraceLinear face12Embed continuous_face12Embed w2⟫) := by
    have hw0 : w i0 = w0 := hw_comp i0
    have hw1 : w i1 = w1 := hw_comp i1
    have hw2 : w i2 = w2 := hw_comp i2
    rw [ThermalGalerkin.coupledForm_def]
    change (∑ i : Fin 3, _) + (∑ e : Fin 2, _) = _
    rw [Fin.sum_univ_three, Fin.sum_univ_two]
    change ((tetDiffForm (threePartSimplex3D 0) 1 (w i0) (w i0) +
        1 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i0),
          faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i0)⟫) +
        (tetDiffForm (threePartSimplex3D 1) 2 (w i1) (w i1) +
        0 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i1),
          faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i1)⟫) +
        (tetDiffForm (threePartSimplex3D 2) 3 (w i2) (w i2) +
        0 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i2),
          faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (w i2)⟫)) +
      (1 * ⟪faceTraceLinear face01Embed continuous_face01Embed (w i0) -
          faceTraceLinear face01Embed continuous_face01Embed (w i1),
          faceTraceLinear face01Embed continuous_face01Embed (w i0) -
          faceTraceLinear face01Embed continuous_face01Embed (w i1)⟫ +
        2 * ⟪faceTraceLinear face12Embed continuous_face12Embed (w i1) -
          faceTraceLinear face12Embed continuous_face12Embed (w i2),
          faceTraceLinear face12Embed continuous_face12Embed (w i1) -
          faceTraceLinear face12Embed continuous_face12Embed (w i2)⟫) = _
    rw [hw0, hw1, hw2]
    ring
  change 0 < coupledThreePartModel3D.coupledForm w w
  by_contra hle; push Not at hle
  rw [hform_split] at hle
  have hd0 : 0 ≤ tetDiffForm (threePartSimplex3D 0) 1 w0 w0 :=
    (threePartComp3D 0).diffForm_nonneg w0
  have hd1 : 0 ≤ tetDiffForm (threePartSimplex3D 1) 2 w1 w1 :=
    (threePartComp3D 1).diffForm_nonneg w1
  have hd2 : 0 ≤ tetDiffForm (threePartSimplex3D 2) 3 w2 w2 :=
    (threePartComp3D 2).diffForm_nonneg w2
  have he0 : 0 ≤ 1 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0,
      faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0⟫ := by
    rw [one_mul]; exact real_inner_self_nonneg
  have hi01 : 0 ≤ 1 * ⟪faceTraceLinear face01Embed continuous_face01Embed w0 -
      faceTraceLinear face01Embed continuous_face01Embed w1,
      faceTraceLinear face01Embed continuous_face01Embed w0 -
      faceTraceLinear face01Embed continuous_face01Embed w1⟫ := by
    rw [one_mul]; exact real_inner_self_nonneg
  have hi12 : 0 ≤ 2 * ⟪faceTraceLinear face12Embed continuous_face12Embed w1 -
      faceTraceLinear face12Embed continuous_face12Embed w2,
      faceTraceLinear face12Embed continuous_face12Embed w1 -
      faceTraceLinear face12Embed continuous_face12Embed w2⟫ := by
    have : (0 : ℝ) ≤ ⟪faceTraceLinear face12Embed continuous_face12Embed w1 -
        faceTraceLinear face12Embed continuous_face12Embed w2,
        faceTraceLinear face12Embed continuous_face12Embed w1 -
        faceTraceLinear face12Embed continuous_face12Embed w2⟫ := real_inner_self_nonneg
    linarith
  have hd0_eq : tetDiffForm (threePartSimplex3D 0) 1 w0 w0 = 0 := by linarith
  have hd1_eq : tetDiffForm (threePartSimplex3D 1) 2 w1 w1 = 0 := by linarith
  have hd2_eq : tetDiffForm (threePartSimplex3D 2) 3 w2 w2 = 0 := by linarith
  have he0_eq : ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0,
      faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed w0⟫ = 0 := by linarith
  have hi01_eq : ⟪faceTraceLinear face01Embed continuous_face01Embed w0 -
      faceTraceLinear face01Embed continuous_face01Embed w1,
      faceTraceLinear face01Embed continuous_face01Embed w0 -
      faceTraceLinear face01Embed continuous_face01Embed w1⟫ = 0 := by linarith
  have hi12_eq : ⟪faceTraceLinear face12Embed continuous_face12Embed w1 -
      faceTraceLinear face12Embed continuous_face12Embed w2,
      faceTraceLinear face12Embed continuous_face12Embed w1 -
      faceTraceLinear face12Embed continuous_face12Embed w2⟫ = 0 := by linarith
  have hc0_const := eq_zero_of_tetDiffForm_zero (threePartSimplex3D 0) 1 one_pos c0 hd0_eq
  have hc1_const := eq_zero_of_tetDiffForm_zero (threePartSimplex3D 1) 2 (by norm_num) c1 hd1_eq
  have hc2_const := eq_zero_of_tetDiffForm_zero (threePartSimplex3D 2) 3 (by norm_num) c2 hd2_eq
  have hw0_const (x : EuclideanSpace ℝ (Fin 3)) :
      (w0 : EuclideanSpace ℝ (Fin 3) → ℝ) x = c0 0 := by
    dsimp only [w0]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      p1TetBasis_apply]
    have hsum : (∑ k : Fin 4, c0 k * FiniteElement.barycentricCoord (threePartSimplex3D 0) k x) =
        ∑ k : Fin 4, c0 0 * FiniteElement.barycentricCoord (threePartSimplex3D 0) k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hc0_const k 0]
    rw [hsum, ← Finset.mul_sum, FiniteElement.sum_barycentricCoord, mul_one]
  have hw1_const (x : EuclideanSpace ℝ (Fin 3)) :
      (w1 : EuclideanSpace ℝ (Fin 3) → ℝ) x = c1 0 := by
    dsimp only [w1]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      p1TetBasis_apply]
    have hsum : (∑ k : Fin 4, c1 k * FiniteElement.barycentricCoord (threePartSimplex3D 1) k x) =
        ∑ k : Fin 4, c1 0 * FiniteElement.barycentricCoord (threePartSimplex3D 1) k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hc1_const k 0]
    rw [hsum, ← Finset.mul_sum, FiniteElement.sum_barycentricCoord, mul_one]
  have hw2_const (x : EuclideanSpace ℝ (Fin 3)) :
      (w2 : EuclideanSpace ℝ (Fin 3) → ℝ) x = c2 0 := by
    dsimp only [w2]
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      p1TetBasis_apply]
    have hsum : (∑ k : Fin 4, c2 k * FiniteElement.barycentricCoord (threePartSimplex3D 2) k x) =
        ∑ k : Fin 4, c2 0 * FiniteElement.barycentricCoord (threePartSimplex3D 2) k x :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hc2_const k 0]
    rw [hsum, ← Finset.mul_sum, FiniteElement.sum_barycentricCoord, mul_one]
  have hc00_sq := inner_faceTraceLinear_const faceEnvEmbed continuous_faceEnvEmbed w0 (c0 0)
    hw0_const
  rw [he0_eq] at hc00_sq
  have hc00 : c0 0 = 0 := sq_eq_zero_iff.mp (by linarith)
  have hdiff01_const (x : EuclideanSpace ℝ (Fin 3)) :
      ((w0 - w1 : contDiffOneSubmodule3D) : EuclideanSpace ℝ (Fin 3) → ℝ) x = c0 0 - c1 0 := by
    change (w0 : EuclideanSpace ℝ (Fin 3) → ℝ) x - (w1 : EuclideanSpace ℝ (Fin 3) → ℝ) x = _
    rw [hw0_const x, hw1_const x]
  have h01_sq := inner_faceTraceLinear_const face01Embed continuous_face01Embed (w0 - w1)
    (c0 0 - c1 0) hdiff01_const
  rw [map_sub] at h01_sq
  rw [hi01_eq] at h01_sq
  have hc10 : c1 0 = 0 := by
    have hsub0 : c0 0 - c1 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith
  have hdiff12_const (x : EuclideanSpace ℝ (Fin 3)) :
      ((w1 - w2 : contDiffOneSubmodule3D) : EuclideanSpace ℝ (Fin 3) → ℝ) x = c1 0 - c2 0 := by
    change (w1 : EuclideanSpace ℝ (Fin 3) → ℝ) x - (w2 : EuclideanSpace ℝ (Fin 3) → ℝ) x = _
    rw [hw1_const x, hw2_const x]
  have h12_sq := inner_faceTraceLinear_const face12Embed continuous_face12Embed (w1 - w2)
    (c1 0 - c2 0) hdiff12_const
  rw [map_sub] at h12_sq
  rw [hi12_eq] at h12_sq
  have hc20 : c2 0 = 0 := by
    have hsub0 : c1 0 - c2 0 = 0 := sq_eq_zero_iff.mp (by linarith)
    linarith
  have hc_zero : c = 0 := by
    funext ⟨i, k⟩
    fin_cases i
    · change c0 k = 0; rw [hc0_const k 0, hc00]
    · change c1 k = 0; rw [hc1_const k 0, hc10]
    · change c2 k = 0; rw [hc2_const k 0, hc20]
  exact hne (by simp [hc_zero])

/-- Exact 3D volume and 2D triangular surface-integral representation of
`coupledThreePartModel3D.coupledForm`. -/
theorem coupledForm_coupledThreePartModel3D_eq
    (u v : Fin 3 → contDiffOneSubmodule3D) :
    coupledThreePartModel3D.coupledForm
        (fun i ↦ (show (coupledThreePartModel3D.comp i).V = contDiffOneSubmodule3D by
          rcases i with ⟨k, hk⟩
          simp only [coupledThreePartModel3D_def] at hk ⊢
          interval_cases k <;> rfl).symm ▸
            u (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel3D_def) i))
        (fun i ↦ (show (coupledThreePartModel3D.comp i).V = contDiffOneSubmodule3D by
          rcases i with ⟨k, hk⟩
          simp only [coupledThreePartModel3D_def] at hk ⊢
          interval_cases k <;> rfl).symm ▸
            v (Fin.cast (congrArg ThermalGalerkin.nComp coupledThreePartModel3D_def) i)) =
      ((∫ x in (threePartSimplex3D 0).closedSimplex,
          1 * ⟪∇ (u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x,
            ∇ (v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
        (∫ x in (threePartSimplex3D 1).closedSimplex,
          2 * ⟪∇ (u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x,
            ∇ (v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
        (∫ x in (threePartSimplex3D 2).closedSimplex,
          3 * ⟪∇ (u 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x,
            ∇ (v 2 : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) +
        ∫ y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
          1 * (u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y) *
            (v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y)) +
        ((∫ y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
            1 * ((u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
                (u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y)) *
              ((v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
                (v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y))) +
          ∫ y in (Affine.Simplex.stdEuclideanSimplex 2).closedSimplex,
            2 * ((u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
                (u 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y)) *
              ((v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
                (v 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y))) := by
  rw [ThermalGalerkin.coupledForm_def]
  change (∑ i : Fin 3, _) + (∑ e : Fin 2, _) = _
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  change ((tetDiffForm (threePartSimplex3D 0) 1 (u 0) (v 0) +
      1 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (u 0),
        faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (v 0)⟫) +
      (tetDiffForm (threePartSimplex3D 1) 2 (u 1) (v 1) +
      0 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (u 1),
        faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (v 1)⟫) +
      (tetDiffForm (threePartSimplex3D 2) 3 (u 2) (v 2) +
      0 * ⟪faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (u 2),
        faceTraceLinear faceEnvEmbed continuous_faceEnvEmbed (v 2)⟫)) +
    (1 * ⟪faceTraceLinear face01Embed continuous_face01Embed (u 0) -
        faceTraceLinear face01Embed continuous_face01Embed (u 1),
        faceTraceLinear face01Embed continuous_face01Embed (v 0) -
        faceTraceLinear face01Embed continuous_face01Embed (v 1)⟫ +
      2 * ⟪faceTraceLinear face12Embed continuous_face12Embed (u 1) -
        faceTraceLinear face12Embed continuous_face12Embed (u 2),
        faceTraceLinear face12Embed continuous_face12Embed (v 1) -
        faceTraceLinear face12Embed continuous_face12Embed (v 2)⟫) = _
  rw [tetDiffForm_apply, tetDiffForm_apply, tetDiffForm_apply, zero_mul, add_zero, zero_mul,
    add_zero, inner_faceTraceLinear,
    ← map_sub (faceTraceLinear face01Embed continuous_face01Embed),
    ← map_sub (faceTraceLinear face01Embed continuous_face01Embed),
    inner_faceTraceLinear,
    ← map_sub (faceTraceLinear face12Embed continuous_face12Embed),
    ← map_sub (faceTraceLinear face12Embed continuous_face12Embed),
    inner_faceTraceLinear]
  simp only [Submodule.coe_sub, Pi.sub_apply, ← integral_const_mul]
  have h1 : ∀ y, 1 * ((u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y) *
      (v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y)) =
      1 * (u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y) *
        (v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (faceEnvEmbed y) := fun y ↦ by ring
  have h2 : ∀ y, 1 * (((u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
      (u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y)) *
      ((v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
      (v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y))) =
      1 * ((u 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
        (u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y)) *
        ((v 0 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y) -
        (v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face01Embed y)) := fun y ↦ by ring
  have h3 : ∀ y, 2 * (((u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
      (u 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y)) *
      ((v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
      (v 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y))) =
      2 * ((u 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
        (u 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y)) *
        ((v 1 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y) -
        (v 2 : EuclideanSpace ℝ (Fin 3) → ℝ) (face12Embed y)) := fun y ↦ by ring
  simp_rw [h1, h2, h3]
  ring

/-- Existence and uniqueness of the semi-discrete Galerkin IVP trajectory for
`coupledThreePartModel3D` and any continuous forcing input `u : ℝ → nu → ℝ`. -/
theorem existsUnique_ivp_coupledThreePartModel3D {nu : Type*} [Fintype nu]
    (N : Matrix coupledThreePartModel3D.Dof nu ℝ) {u : ℝ → nu → ℝ} (hu : Continuous u)
    (x0 : coupledThreePartModel3D.Dof → ℝ) :
    ∃! x : ℝ → coupledThreePartModel3D.Dof → ℝ,
      Differentiable ℝ x ∧
      (∀ t : ℝ,
        coupledThreePartModel3D.physMassMatrix *ᵥ deriv x t =
          -(coupledThreePartModel3D.stiffnessMatrix *ᵥ x t) + N *ᵥ u t) ∧
      x 0 = x0 :=
  existsUnique_galerkin_ivp coupledThreePartModel3D N hu x0

end ConcreteThreePartModel3D

end Papers.arxiv_2306_12736
