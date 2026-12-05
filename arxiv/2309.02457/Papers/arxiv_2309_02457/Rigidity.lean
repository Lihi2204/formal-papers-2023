module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Xu, Chao Zheng, "Rigidity of generalized
   Thurston's sphere packings on 3-dimensional manifolds with boundary", arXiv:2309.02457,
   https://arxiv.org/abs/2309.02457, DOI: https://doi.org/10.1142/s0219199724500354. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.DihedralJacobian
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2309_02457.Concavity
public import Papers.arxiv_2309_02457.Defs
public import Papers.arxiv_2309_02457.EnergyHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Infinitesimal and Local Rigidity of Generalized Thurston's Sphere Packings

This module assembles the main rigidity theorems of Xu and Zheng for generalized Thurston's
sphere packing metrics on ideally triangulated compact $3$-dimensional manifolds with boundary:
the symmetry and strict positive definiteness of Luo's hyperideal dihedral-angle Jacobian, the
path-connectedness and contractibility of the hyperideal length space, local rigidity of the
combinatorial scalar curvature, the tangential zero-weight specialization, local rigidity under
nonnegative combinatorial Ricci curvature, and both differential and continuous-deformation
infinitesimal rigidity for combinatorial Ricci curvature, together with joint non-vacuity
witnesses on `boundaryFourSimplex` (`Fin 5`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2309_02457.theorem_3_1_dihedral_jacobian_posDef`,
  `Papers.arxiv_2309_02457.remark_3_2_lengthSpace_topology`: symmetry and strict positive
  definiteness of the hyperideal dihedral Jacobian `∂β/∂ℓ` and topology of `lengthSpace`.
- `Papers.arxiv_2309_02457.local_rigidity_of_isHalfPiWeight`,
  `Papers.arxiv_2309_02457.theorem_1_6_local_rigidity`,
  `Papers.arxiv_2309_02457.remark_1_7_zero_weight_local_rigidity`,
  `Papers.arxiv_2309_02457.corollary_1_8_local_rigidity_nonneg_ricci`: local strict concavity
  of `energyG` and local injectivity of `scalarCurvature`.
- `Papers.arxiv_2309_02457.ricci_local_rigidity_of_isHalfPiWeight`,
  `Papers.arxiv_2309_02457.theorem_3_3_ricci_local_rigidity`,
  `Papers.arxiv_2309_02457.infinitesimal_rigidity_differential_of_isHalfPiWeight`,
  `Papers.arxiv_2309_02457.theorem_1_3_infinitesimal_rigidity_differential`,
  `Papers.arxiv_2309_02457.no_iso_ricci_deformation_of_isHalfPiWeight`,
  `Papers.arxiv_2309_02457.theorem_1_3_no_iso_ricci_deformation`: local strict concavity of
  `shiftedEnergyG`, local Ricci rigidity, injectivity of the Ricci differential, and absence of
  non-constant continuous iso-Ricci deformations.
- `Papers.arxiv_2309_02457.nonvacuity_theorem_1_6`,
  `Papers.arxiv_2309_02457.nonvacuity_theorem_1_3_and_3_3`,
  `Papers.arxiv_2309_02457.nonvacuity_remark_1_7`: joint non-vacuity instantiations on
  `boundaryFourSimplex` (`Fin 5`).

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`):
  - Section 1, Theorem 1.3 (`Thm: infinitesimal rigidity`, lines 207--211):
    `theorem_1_3_infinitesimal_rigidity_differential`, `theorem_1_3_no_iso_ricci_deformation`.
  - Section 1, Theorem 1.6 (`Thm: local rigidity`, lines 239--244):
    `local_rigidity_of_isHalfPiWeight`, `theorem_1_6_local_rigidity`.
  - Section 1, Remark 1.7 (lines 247--253): `remark_1_7_zero_weight_local_rigidity`,
    `remark_1_7_no_iso_scalar_deformation`.
  - Section 1, Corollary 1.8 (lines 256--261): `corollary_1_8_local_rigidity_nonneg_ricci`.
  - Section 3, Theorem 3.1 (`Thm: positive definite`, lines 932--934):
    `theorem_3_1_dihedral_jacobian_posDef`.
  - Section 3, Remark 3.2 (lines 936--938): `remark_3_2_lengthSpace_topology`.
  - Section 3, Theorem 3.3 (`Thm: infinitesimal rigidity 2`, lines 1026--1030):
    `ricci_local_rigidity_of_isHalfPiWeight`, `theorem_3_3_ricci_local_rigidity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Dihedral-Angle Jacobian and Hyperideal Length Space -/

/-- For every edge-length vector `ℓ` of a non-degenerate compactly truncated hyperideal
tetrahedron, the `6 × 6` dihedral-angle Jacobian `∂β/∂ℓ` is symmetric and strictly positive
definite. -/
theorem theorem_3_1_dihedral_jacobian_posDef {ℓ : Fin 6 → ℝ}
    (hℓ : ℓ ∈ HyperidealTetrahedron.lengthSpace) :
    (HyperidealTetrahedron.dihedralJacobian ℓ).IsSymm ∧
      ∀ v : Fin 6 → ℝ, v ≠ 0 →
        0 < dotProduct v ((HyperidealTetrahedron.dihedralJacobian ℓ).mulVec v) :=
  ⟨HyperidealTetrahedron.isSymm_dihedralJacobian hℓ,
    fun _ hv ↦ HyperidealTetrahedron.dihedralJacobian_posDef hℓ hv⟩

/-- The space `HyperidealTetrahedron.lengthSpace` of admissible edge-length vectors of compactly
truncated hyperideal tetrahedra is path-connected and contractible (hence simply connected). -/
theorem remark_3_2_lengthSpace_topology :
    IsPathConnected HyperidealTetrahedron.lengthSpace ∧
      ContractibleSpace HyperidealTetrahedron.lengthSpace :=
  ⟨HyperidealTetrahedron.isPathConnected_lengthSpace,
    HyperidealTetrahedron.contractibleSpace_lengthSpace⟩

/-! ### Local Rigidity of Combinatorial Scalar Curvature -/

/-- Local rigidity of combinatorial scalar curvature for `[0, π / 2]`-valued edge weights: if `r₀`
is an admissible sphere packing metric satisfying `0 ≤ K_e(r₀) sin² Φ_e` on every edge `e`, then
there exists an open convex neighborhood `U ⊆ admissibleSpace T Φ` of `r₀` on which `energyG`
is strictly concave and `scalarCurvature` is injective. -/
theorem local_rigidity_of_isHalfPiWeight {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ)
    (hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ r₀ e * Real.sin (Φ e) ^ 2) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (energyG T Φ) ∧ Set.InjOn (scalarCurvature T Φ) U :=
  exists_open_convex_nhds_injOn_grad
    (isOpen_admissibleSpace T Φ)
    hr₀
    (fun _ hr ↦ hasFDerivAt_energyG hr)
    (fun _ hr i ↦ hasFDerivAt_scalarCurvature hr i)
    (continuousAt_hessEnergyG hr₀)
    (isNegDefMatrix_hessEnergyG hΦ hr₀ hK)

/-- Local rigidity of generalized Thurston's sphere packing metrics with `[0, arccos (1 / 3)]`
edge weights: if `r₀ ∈ admissibleSpace T Φ` satisfies `0 ≤ K_e(r₀) sin² Φ_e` on every edge `e`,
then `r₀` has an open convex admissible neighborhood `U` on which `energyG` is strictly concave
and the sphere packing metric is uniquely determined by its combinatorial scalar curvature. -/
theorem theorem_1_6_local_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ)
    (hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ r₀ e * Real.sin (Φ e) ^ 2) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (energyG T Φ) ∧ Set.InjOn (scalarCurvature T Φ) U :=
  local_rigidity_of_isHalfPiWeight hΦ.isHalfPiWeight hr₀ hK

/-- Tangential specialization: when the edge weight vanishes identically (`Φ e = 0` for all
edges `e`), no sign restriction on `ricciCurvature` is needed and every admissible sphere packing
metric `r₀` is locally determined by its combinatorial scalar curvature. -/
theorem remark_1_7_zero_weight_local_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : ∀ e ∈ T.edges, Φ e = 0) (hr₀ : r₀ ∈ admissibleSpace T Φ) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (energyG T Φ) ∧ Set.InjOn (scalarCurvature T Φ) U := by
  have hΦ' : IsArccosOneThirdWeight T Φ := isArccosOneThirdWeight_iff.mpr fun e he ↦ by
    rw [hΦ e he]
    exact ⟨le_rfl, Real.arccos_nonneg _⟩
  have hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ r₀ e * Real.sin (Φ e) ^ 2 := fun e he ↦ by
    rw [hΦ e he, Real.sin_zero]
    norm_num
  exact theorem_1_6_local_rigidity hΦ' hr₀ hK

/-- Local rigidity under nonnegative combinatorial Ricci curvature: if `Φ` is
`[0, arccos (1 / 3)]`-valued and `0 ≤ K_e(r₀)` on every edge `e`, then `r₀` has an open convex
admissible neighborhood `U` on which `energyG` is strictly concave and `scalarCurvature` is
injective. -/
theorem corollary_1_8_local_rigidity_nonneg_ricci {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ)
    (hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ r₀ e) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (energyG T Φ) ∧ Set.InjOn (scalarCurvature T Φ) U :=
  theorem_1_6_local_rigidity hΦ hr₀ fun e he ↦ mul_nonneg (hK e he) (sq_nonneg _)

/-- Local rigidity of combinatorial scalar curvature implies infinitesimal rigidity along
continuous iso-scalar-curvature deformations: any continuous admissible path keeping
`scalarCurvature` fixed and starting at a metric with `0 ≤ K_e(γ 0) sin² Φ_e` is constant. -/
theorem remark_1_7_no_iso_scalar_deformation {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) {γ : ℝ → V → ℝ}
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ admissibleSpace T Φ)
    (hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ (γ 0) e * Real.sin (Φ e) ^ 2)
    (hiso : ∀ t ∈ Set.Icc (0 : ℝ) 1, scalarCurvature T Φ (γ t) = scalarCurvature T Φ (γ 0)) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨U, hU_open, -, h0U, -, -, hU_inj⟩ :=
    theorem_1_6_local_rigidity hΦ (hmem 0 h0_mem) hK
  let g : Set.Icc (0 : ℝ) 1 → V → ℝ := fun t ↦ γ t.1
  have hg : Continuous g := hcont.domRestrict
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | g t = γ 0}
  have hS_closed : IsClosed S := isClosed_eq hg continuous_const
  have hS_eq : S = g ⁻¹' U := by
    ext t
    constructor
    · intro ht
      change g t ∈ U
      rwa [ht]
    · intro ht
      exact hU_inj ht h0U (hiso t.1 t.2)
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact hU_open.preimage hg
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, h0_mem⟩, rfl⟩
  intro t ht
  have htS : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hS_univ.symm ▸ Set.mem_univ _
  exact htS

/-! ### Infinitesimal and Local Rigidity for Combinatorial Ricci Curvature -/

/-- Local rigidity for combinatorial Ricci curvature under `[0, π / 2]`-valued edge weights:
every admissible metric `r₀` admits an open convex admissible neighborhood `U` on which the
shifted energy `shiftedEnergyG T Φ r₀` is strictly concave and `r₀` is the unique metric in `U`
with its combinatorial Ricci curvature vector. -/
theorem ricci_local_rigidity_of_isHalfPiWeight {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (shiftedEnergyG T Φ r₀) ∧
      ∀ r ∈ U, (∀ e ∈ T.edges, ricciCurvature T Φ r e = ricciCurvature T Φ r₀ e) →
        r = r₀ := by
  obtain ⟨U, hU_open, hU_conv, hr₀U, hU_sub, hU_conc, hU_inj⟩ :=
    exists_open_convex_nhds_injOn_grad
      (isOpen_admissibleSpace T Φ)
      hr₀
      (fun _ hr ↦ hasFDerivAt_shiftedEnergyG r₀ hr)
      (fun _ hr i ↦ hasFDerivAt_shiftedGrad r₀ hr i)
      (continuousAt_hessShiftedEnergyG r₀ hr₀)
      (isNegDefMatrix_hessShiftedEnergyG_self hΦ hr₀)
  refine ⟨U, hU_open, hU_conv, hr₀U, hU_sub, hU_conc, fun r hrU hK ↦ ?_⟩
  apply hU_inj hrU hr₀U
  dsimp only
  rw [shiftedGrad_eq_zero_of_ricci_eq hK, shiftedGrad_self]

/-- Local rigidity for combinatorial Ricci curvature with `[0, arccos (1 / 3)]`-valued edge
weights: every admissible metric `r₀` has an open convex admissible neighborhood `U` on which
`shiftedEnergyG T Φ r₀` is strictly concave and no other metric in `U` shares the combinatorial
Ricci curvatures of `r₀` on all edges. -/
theorem theorem_3_3_ricci_local_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧ U ⊆ admissibleSpace T Φ ∧
      StrictConcaveOn ℝ U (shiftedEnergyG T Φ r₀) ∧
      ∀ r ∈ U, (∀ e ∈ T.edges, ricciCurvature T Φ r e = ricciCurvature T Φ r₀ e) →
        r = r₀ :=
  ricci_local_rigidity_of_isHalfPiWeight hΦ.isHalfPiWeight hr₀

/-- First-order infinitesimal rigidity for `[0, π / 2]`-valued edge weights: at any admissible
metric `r₀`, the differential of the combinatorial Ricci curvature map is injective. -/
theorem infinitesimal_rigidity_differential_of_isHalfPiWeight {V : Type*} [Fintype V]
    [DecidableEq V] {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ) (v : V → ℝ)
    (hv : ∀ e ∈ T.edges, fderiv ℝ (fun x ↦ ricciCurvature T Φ x e) r₀ v = 0) :
    v = 0 := by
  by_contra hv_ne
  have hmul : (hessShiftedEnergyG T Φ r₀ r₀).mulVec v = 0 := by
    funext i
    rw [hessShiftedEnergyG_self_mulVec_apply hr₀ v i, Pi.zero_apply]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [hv {i, j} (T.mem_neighbors_iff.mp hj), zero_mul]
  have hquad : ∑ i : V, ∑ j : V, v i * hessShiftedEnergyG T Φ r₀ r₀ i j * v j = 0 := by
    have hdot : dotProduct v ((hessShiftedEnergyG T Φ r₀ r₀).mulVec v) =
        ∑ i : V, ∑ j : V, v i * hessShiftedEnergyG T Φ r₀ r₀ i j * v j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [← hdot, hmul, dotProduct_zero]
  have hneg := isNegDefMatrix_iff.mp
    (isNegDefMatrix_hessShiftedEnergyG_self hΦ hr₀) v hv_ne
  linarith

/-- First-order infinitesimal rigidity for generalized Thurston's sphere packing metrics with
`[0, arccos (1 / 3)]`-valued edge weights: any tangent vector `v : V → ℝ` annihilated by the
Fréchet derivative of every edge Ricci curvature at `r₀` vanishes. -/
theorem theorem_1_3_infinitesimal_rigidity_differential {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r₀ : V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ) (v : V → ℝ)
    (hv : ∀ e ∈ T.edges, fderiv ℝ (fun x ↦ ricciCurvature T Φ x e) r₀ v = 0) :
    v = 0 :=
  infinitesimal_rigidity_differential_of_isHalfPiWeight hΦ.isHalfPiWeight hr₀ v hv

/-- Continuous-deformation infinitesimal rigidity for `[0, π / 2]`-valued edge weights: any
continuous path of admissible sphere packing metrics on `[0, 1]` that preserves the combinatorial
Ricci curvature along every edge is constant. -/
theorem no_iso_ricci_deformation_of_isHalfPiWeight {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) {γ : ℝ → V → ℝ}
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ admissibleSpace T Φ)
    (hiso : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ T.edges,
      ricciCurvature T Φ (γ t) e = ricciCurvature T Φ (γ 0) e) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨U, hU_open, -, h0U, -, -, hU_rig⟩ :=
    ricci_local_rigidity_of_isHalfPiWeight hΦ (hmem 0 h0_mem)
  let g : Set.Icc (0 : ℝ) 1 → V → ℝ := fun t ↦ γ t.1
  have hg : Continuous g := hcont.domRestrict
  let S : Set (Set.Icc (0 : ℝ) 1) := {t | g t = γ 0}
  have hS_closed : IsClosed S := isClosed_eq hg continuous_const
  have hS_eq : S = g ⁻¹' U := by
    ext t
    constructor
    · intro ht
      change g t ∈ U
      rwa [ht]
    · intro ht
      exact hU_rig (γ t.1) ht (hiso t.1 t.2)
  have hS_open : IsOpen S := by
    rw [hS_eq]
    exact hU_open.preimage hg
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) := Subtype.connectedSpace (isConnected_Icc zero_le_one)
  have hS_univ : S = Set.univ :=
    IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨⟨0, h0_mem⟩, rfl⟩
  intro t ht
  have htS : (⟨t, ht⟩ : Set.Icc (0 : ℝ) 1) ∈ S := hS_univ.symm ▸ Set.mem_univ _
  exact htS

/-- Infinitesimal rigidity against continuous iso-Ricci deformations: a generalized Thurston's
sphere packing metric with `[0, arccos (1 / 3)]`-valued edge weights cannot be continuously
deformed in `admissibleSpace T Φ` while keeping the combinatorial Ricci curvatures along all
edges fixed. -/
theorem theorem_1_3_no_iso_ricci_deformation {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (hΦ : IsArccosOneThirdWeight T Φ) {γ : ℝ → V → ℝ}
    (hcont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ admissibleSpace T Φ)
    (hiso : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ e ∈ T.edges,
      ricciCurvature T Φ (γ t) e = ricciCurvature T Φ (γ 0) e) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = γ 0 :=
  no_iso_ricci_deformation_of_isHalfPiWeight hΦ.isHalfPiWeight hcont hmem hiso

/-! ### Joint Non-Vacuity Witnesses on `boundaryFourSimplex` (`Fin 5`) -/

/-- Joint non-vacuity witness for scalar-curvature local rigidity on `boundaryFourSimplex`: for
every constant weight `ϕ ∈ [0, arccos (1 / 3)]` and constant radius `r₀ ≡ 1`, all hypotheses of
the local rigidity theorem and its nonnegative-Ricci corollary hold simultaneously, yielding an
open convex admissible neighborhood on which `energyG` is strictly concave and `scalarCurvature`
is injective. -/
theorem nonvacuity_theorem_1_6 {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 (Real.arccos (1 / 3))) :
    let Φ : Finset (Fin 5) → ℝ := fun _ ↦ ϕ
    let r₀ : Fin 5 → ℝ := fun _ ↦ (1 : ℝ)
    IsArccosOneThirdWeight boundaryFourSimplex Φ ∧
      r₀ ∈ admissibleSpace boundaryFourSimplex Φ ∧
      (∀ e ∈ boundaryFourSimplex.edges, 0 < ricciCurvature boundaryFourSimplex Φ r₀ e) ∧
      (∀ e ∈ boundaryFourSimplex.edges,
        0 ≤ ricciCurvature boundaryFourSimplex Φ r₀ e * Real.sin (Φ e) ^ 2) ∧
      ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧
        U ⊆ admissibleSpace boundaryFourSimplex Φ ∧
        StrictConcaveOn ℝ U (energyG boundaryFourSimplex Φ) ∧
        Set.InjOn (scalarCurvature boundaryFourSimplex Φ) U := by
  dsimp only
  have hΦ := boundaryFourSimplex_isArccosOneThirdWeight hϕ
  have hr₀ := boundaryFourSimplex_const_one_mem hϕ
  have hKpos : ∀ e ∈ boundaryFourSimplex.edges,
      0 < ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e :=
    fun _ he ↦ boundaryFourSimplex_ricciCurvature_pos hϕ he
  have hKsin : ∀ e ∈ boundaryFourSimplex.edges,
      0 ≤ ricciCurvature boundaryFourSimplex (fun _ ↦ ϕ) (fun _ ↦ (1 : ℝ)) e *
        Real.sin ϕ ^ 2 :=
    fun _ he ↦ boundaryFourSimplex_ricci_mul_sin_sq_nonneg hϕ he
  exact ⟨hΦ, hr₀, hKpos, hKsin,
    corollary_1_8_local_rigidity_nonneg_ricci hΦ hr₀ fun e he ↦ (hKpos e he).le⟩

/-- Joint non-vacuity witness for Ricci local rigidity and first-order infinitesimal rigidity on
`boundaryFourSimplex` at the maximal constant weight `Φ ≡ arccos (1 / 3)` and constant radius
`r₀ ≡ 1`. -/
theorem nonvacuity_theorem_1_3_and_3_3 :
    let Φ : Finset (Fin 5) → ℝ := fun _ ↦ Real.arccos (1 / 3)
    let r₀ : Fin 5 → ℝ := fun _ ↦ (1 : ℝ)
    IsArccosOneThirdWeight boundaryFourSimplex Φ ∧
      r₀ ∈ admissibleSpace boundaryFourSimplex Φ ∧
      (∃ U : Set (Fin 5 → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧
        U ⊆ admissibleSpace boundaryFourSimplex Φ ∧
        StrictConcaveOn ℝ U (shiftedEnergyG boundaryFourSimplex Φ r₀) ∧
        ∀ r ∈ U, (∀ e ∈ boundaryFourSimplex.edges,
          ricciCurvature boundaryFourSimplex Φ r e =
            ricciCurvature boundaryFourSimplex Φ r₀ e) → r = r₀) ∧
      (∀ v : Fin 5 → ℝ,
        (∀ e ∈ boundaryFourSimplex.edges,
          fderiv ℝ (fun x ↦ ricciCurvature boundaryFourSimplex Φ x e) r₀ v = 0) →
        v = 0) := by
  dsimp only
  have hϕ : Real.arccos (1 / 3) ∈ Set.Icc 0 (Real.arccos (1 / 3)) :=
    ⟨Real.arccos_nonneg _, le_rfl⟩
  have hΦ := boundaryFourSimplex_isArccosOneThirdWeight hϕ
  have hr₀ := boundaryFourSimplex_const_one_mem hϕ
  exact ⟨hΦ, hr₀, theorem_3_3_ricci_local_rigidity hΦ hr₀,
    fun v hv ↦ theorem_1_3_infinitesimal_rigidity_differential hΦ hr₀ v hv⟩

/-- Joint non-vacuity witness for the tangential zero-weight specialization on
`boundaryFourSimplex` at `Φ ≡ 0` and `r₀ ≡ 1`. -/
theorem nonvacuity_remark_1_7 :
    let Φ : Finset (Fin 5) → ℝ := fun _ ↦ (0 : ℝ)
    let r₀ : Fin 5 → ℝ := fun _ ↦ (1 : ℝ)
    (∀ e ∈ boundaryFourSimplex.edges, Φ e = 0) ∧
      r₀ ∈ admissibleSpace boundaryFourSimplex Φ ∧
      ∃ U : Set (Fin 5 → ℝ), IsOpen U ∧ Convex ℝ U ∧ r₀ ∈ U ∧
        U ⊆ admissibleSpace boundaryFourSimplex Φ ∧
        StrictConcaveOn ℝ U (energyG boundaryFourSimplex Φ) ∧
        Set.InjOn (scalarCurvature boundaryFourSimplex Φ) U := by
  dsimp only
  have hϕ : (0 : ℝ) ∈ Set.Icc 0 (Real.arccos (1 / 3)) := ⟨le_rfl, Real.arccos_nonneg _⟩
  have hΦ : ∀ e ∈ boundaryFourSimplex.edges, (fun _ : Finset (Fin 5) ↦ (0 : ℝ)) e = 0 :=
    fun _ _ ↦ rfl
  have hr₀ := boundaryFourSimplex_const_one_mem hϕ
  exact ⟨hΦ, hr₀, remark_1_7_zero_weight_local_rigidity hΦ hr₀⟩

end Papers.arxiv_2309_02457
