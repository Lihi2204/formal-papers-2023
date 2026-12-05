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
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2309_02457.Concavity
public import Papers.arxiv_2309_02457.Defs
import PaperLib.Geometry.Hyperbolic.HyperidealTetrahedron.Schlafli
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First and Second Derivatives and Hessian Negativity of the Section 3 Energy Functionals

Differential calculus and Hessian analysis for the Section 3 energy functionals `energyG` and
`shiftedEnergyG` on `admissibleSpace T Φ`: exact Fréchet derivatives of edge lengths, tetrahedral
lengths, dihedral angles, combinatorial Ricci curvature, `energyG` (`Eq: F10`), and
`shiftedEnergyG`; explicit symmetric continuous Hessians `hessEnergyG` and `hessShiftedEnergyG`
(`Eq: Hess G`); exact second-derivative identities; and strict negative definiteness under
standard Lean axioms.

## Source correspondence

- `intersectant_sphere_packing0416.tex` (`arXiv:2309.02457`):
  - Section 3, `Eq: F10` (lines 869--894): `hasFDerivAt_energyG`.
  - Section 3, `Eq: Hess G` and Hessian negativity (lines 895--998): `tetraPullbackMat`,
    `edgeHessMat`, `hessEnergyG`, `hasFDerivAt_scalarCurvature`, `sum_tetraPullbackMat_posDef`,
    `edgeHessMat_quad_nonpos`, `isNegDefMatrix_hessEnergyG`.
  - Section 3, shifted energy functional (lines 1039--1056): `shiftedGrad`,
    `hasFDerivAt_shiftedEnergyG`, `hessShiftedEnergyG`, `hasFDerivAt_shiftedGrad`,
    `hessShiftedEnergyG_self_mulVec_apply`, `isNegDefMatrix_hessShiftedEnergyG_self`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_02457

/-! ### Private Combinatorial and Algebraic Helpers -/

private theorem tetraEdgePair_eq_fst_snd (k : Fin 6) :
    tetraEdgePair k = (tetraEdgeFst k, tetraEdgeSnd k) := by fin_cases k <;> simp

private theorem tetraEdgeFst_ne_snd (k : Fin 6) : tetraEdgeFst k ≠ tetraEdgeSnd k := by
  have h := tetraEdgePair_ne k; rwa [tetraEdgePair_eq_fst_snd] at h

private theorem tetraEdge_eq_fst_snd_pair {V : Type*} [DecidableEq V]
    {σ : Finset V} (hσ : σ.card = 4) (k : Fin 6) :
    tetraEdge hσ k = {tetraVertex hσ (tetraEdgeFst k), tetraVertex hσ (tetraEdgeSnd k)} := by
  rw [tetraEdge_eq_pair, tetraEdgePair_eq_fst_snd]

private theorem mem_lengthSpace_of_admissible {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) :
    tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r ∈ HyperidealTetrahedron.lengthSpace :=
  (isSpherePackingMetric_iff.mp (mem_admissibleSpace_iff.mp hr)).2.2 σ hσ

private theorem tetraEdgeCosh_gt_one {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) (k : Fin 6) :
    1 < tetraEdgeCosh (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ)
      (tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r) k :=
  ((mem_tetraGeometricSpace_iff _ _).mp
    ((mem_admissibleSpace_iff_forall_tetra.mp hr) σ hσ)).2.1 k

private theorem spEdgeCosh_gt_one_of_mem_neighbors {V : Type*} [Fintype V] [DecidableEq V]
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {i j : V} (hj : j ∈ T.neighbors i) :
    1 < spEdgeCosh (Φ {i, j}) (r i) (r j) :=
  (isSpherePackingMetric_iff.mp (mem_admissibleSpace_iff.mp hr)).2.1
    {i, j} (T.mem_neighbors_iff.mp hj) i j rfl (T.ne_of_mem_neighbors hj).symm

private theorem sum_pair_erase {V : Type*} [DecidableEq V] {i j : V} (hij : i ≠ j)
    (F : V → V → ℝ) :
    ∑ x ∈ ({i, j} : Finset V), ∑ y ∈ ({i, j} : Finset V).erase x, F x y = F i j + F j i := by
  have h1 : ({i, j} : Finset V).erase i = {j} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_left hx, fun h ↦ ⟨h ▸ hij.symm, Or.inr h⟩⟩
  have h2 : ({i, j} : Finset V).erase j = {i} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, h⟩ ↦ h.resolve_right hx, fun h ↦ ⟨h ▸ hij, Or.inl h⟩⟩
  rw [Finset.sum_pair hij, h1, h2, Finset.sum_singleton, Finset.sum_singleton]

private theorem sum_neighbors_swap_pair {V : Type*} [Fintype V] [DecidableEq V]
    (T : IdealTriangulation3 V) (F : Finset V → V → V → ℝ) :
    ∑ i : V, ∑ j ∈ T.neighbors i, F {i, j} j i = ∑ i : V, ∑ j ∈ T.neighbors i, F {i, j} i j := by
  have hfilt : ∀ G : V → V → ℝ, ∑ i : V, ∑ j ∈ T.neighbors i, G i j =
      ∑ i : V, ∑ j : V, if j ∈ T.neighbors i then G i j else 0 := fun G ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_filter]; congr 1; ext j; simp
  rw [hfilt, hfilt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [T.mem_neighbors_comm (i := i) (j := j), Finset.pair_comm i j]

private theorem continuousAt_sum_finset {X ι : Type*} [TopologicalSpace X] {x₀ : X}
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, ContinuousAt (f i) x₀) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) x₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem dotProduct_mulVec_eq_sum {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (v : V → ℝ) :
    dotProduct v (A.mulVec v) = ∑ i : V, ∑ j : V, v i * A i j * v j := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-! ### First Derivatives of Edge Lengths, Tetrahedral Lengths, Dihedral Angles, and Ricci -/

/-- Exact Fréchet derivative of an unordered edge length `x ↦ edgeLength Φ x {i, j}` at a radius
vector `r` satisfying the ultraparallel condition `1 < spEdgeCosh (Φ {i, j}) (r i) (r j)`. -/
theorem hasFDerivAt_edgeLength_pair {V : Type*} [Finite V] [DecidableEq V]
    (Φ : Finset V → ℝ) {r : V → ℝ} {i j : V} (hij : i ≠ j)
    (hcosh : 1 < spEdgeCosh (Φ {i, j}) (r i) (r j)) :
    HasFDerivAt (fun x : V → ℝ ↦ edgeLength Φ x {i, j})
      (vertexCoshTheta Φ r i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i +
        vertexCoshTheta Φ r j i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
  have := Fintype.ofFinite V
  have hfun : (fun x : V → ℝ ↦ edgeLength Φ x {i, j}) =
      fun x : V → ℝ ↦ spEdgeLength (Φ {i, j}) (x i) (x j) :=
    funext fun x ↦ edgeLength_pair Φ x hij
  have hcoord : HasFDerivAt (fun x : V → ℝ ↦ (x i, x j))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) r :=
    (hasFDerivAt_apply i r).prodMk (hasFDerivAt_apply j r)
  rw [hfun]
  refine ((hasFDerivAt_spEdgeLength hcosh).comp r hcoord).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, vertexCoshTheta_apply, Finset.pair_comm j i]

private theorem hasFDerivAt_vertexCoshTheta {V : Type*} [Finite V] [DecidableEq V]
    (Φ : Finset V → ℝ) {r : V → ℝ} {i j : V}
    (hcosh : 1 < spEdgeCosh (Φ {i, j}) (r i) (r j)) :
    HasFDerivAt (fun x : V → ℝ ↦ vertexCoshTheta Φ x i j)
      (spEdgeHessDiag (Φ {i, j}) (r i) (r j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i +
        spEdgeHessOff (Φ {i, j}) (r i) (r j) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
  have := Fintype.ofFinite V
  have hfun : (fun x : V → ℝ ↦ vertexCoshTheta Φ x i j) =
      fun x : V → ℝ ↦ coshTheta (Φ {i, j}) (x i) (x j) :=
    funext fun x ↦ vertexCoshTheta_apply Φ x i j
  have hcoord : HasFDerivAt (fun x : V → ℝ ↦ (x i, x j))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i).prod
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j)) r :=
    (hasFDerivAt_apply i r).prodMk (hasFDerivAt_apply j r)
  rw [hfun]
  refine ((hasFDerivAt_coshTheta hcosh).comp r hcoord).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]

section TetraPullbackDef

variable {V : Type*} [DecidableEq V]

/-- Pullback of the positive-definite `4 × 4` tetrahedral matrix `J_σ * B_σ * J_σᵀ` to the global
vertex space `Matrix V V ℝ`, where `J_σ = tetraEdgeJacobian` and `B_σ = dihedralJacobian`. -/
noncomputable def tetraPullbackMat {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦ ∑ a : Fin 4, ∑ b : Fin 4,
    if tetraVertex hσ a = i ∧ tetraVertex hσ b = j then
      (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r) *
        HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
        (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) a b
    else 0

/-- Definitional equation for `tetraPullbackMat`. -/
theorem tetraPullbackMat_def {σ : Finset V} (hσ : σ.card = 4) (Φ : Finset V → ℝ) (r : V → ℝ) :
    tetraPullbackMat hσ Φ r = fun i j ↦ ∑ a : Fin 4, ∑ b : Fin 4,
      if tetraVertex hσ a = i ∧ tetraVertex hσ b = j then
        (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r) *
          HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
          (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) a b
      else 0 := by rfl

/-- Pointwise evaluation of `tetraPullbackMat`. -/
@[simp]
theorem tetraPullbackMat_apply {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r : V → ℝ) (i j : V) :
    tetraPullbackMat hσ Φ r i j = ∑ a : Fin 4, ∑ b : Fin 4,
      if tetraVertex hσ a = i ∧ tetraVertex hσ b = j then
        (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r) *
          HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
          (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) a b
      else 0 := by rfl

/-- Symmetry of `tetraPullbackMat hσ Φ r` whenever `tetraLengths hσ Φ r ∈ lengthSpace`. -/
theorem isSymm_tetraPullbackMat {σ : Finset V} {hσ : σ.card = 4} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hℓ : tetraLengths hσ Φ r ∈ HyperidealTetrahedron.lengthSpace) :
    (tetraPullbackMat hσ Φ r).IsSymm := by
  set J := tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)
  set B := HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r)
  have hM : (J * B * J.transpose).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (HyperidealTetrahedron.isSymm_dihedralJacobian hℓ).eq, Matrix.mul_assoc]
  ext i j
  rw [Matrix.transpose_apply, tetraPullbackMat_apply, tetraPullbackMat_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hba : (J * B * J.transpose) b a = (J * B * J.transpose) a b := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM.eq a) b
  by_cases h : tetraVertex hσ a = i ∧ tetraVertex hσ b = j
  · simp only [h.1, h.2, and_self, ↓reduceIte]; exact hba
  · have h' : ¬(tetraVertex hσ b = j ∧ tetraVertex hσ a = i) := fun ⟨h1, h2⟩ ↦ h ⟨h2, h1⟩
    simp only [h, h', ↓reduceIte]

end TetraPullbackDef

section FintypeSection

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact Fréchet derivative of the `k`-th tetrahedral edge length `x ↦ tetraLengths hσ Φ x k`
at an admissible sphere packing metric `r ∈ admissibleSpace T Φ`. -/
theorem hasFDerivAt_tetraLengths_apply {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) (k : Fin 6) :
    HasFDerivAt (fun x : V → ℝ ↦ tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ x k)
      (∑ a : Fin 4,
        tetraEdgeJacobian (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ)
          (tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r) a k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          (tetraVertex (T.mem_tetrahedra_iff.mp hσ).2 a)) r := by
  set hcard := (T.mem_tetrahedra_iff.mp hσ).2
  have hne := tetraEdgeFst_ne_snd k
  have hvne := (tetraVertex_injective hcard).ne hne
  have hcosh : 1 < spEdgeCosh (Φ {tetraVertex hcard (tetraEdgeFst k),
      tetraVertex hcard (tetraEdgeSnd k)}) (r (tetraVertex hcard (tetraEdgeFst k)))
      (r (tetraVertex hcard (tetraEdgeSnd k))) := by
    have hc := tetraEdgeCosh_gt_one hr hσ k
    rwa [tetraEdgeCosh_apply, tetraWeight_apply, tetraRadii_apply, tetraRadii_apply,
      tetraEdge_eq_fst_snd_pair] at hc
  have hfun : (fun x : V → ℝ ↦ tetraLengths hcard Φ x k) = fun x : V → ℝ ↦
      edgeLength Φ x {tetraVertex hcard (tetraEdgeFst k), tetraVertex hcard (tetraEdgeSnd k)} :=
    funext fun x ↦ by rw [← tetraEdge_eq_fst_snd_pair hcard k, edgeLength_tetraEdge Φ x hcard k]
  rw [hfun]
  refine (hasFDerivAt_edgeLength_pair Φ hvne hcosh).congr_fderiv ?_
  ext v
  simp only [add_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_add (tetraEdgeFst k) (tetraEdgeSnd k) hne]
  · simp only [tetraEdgeJacobian_apply, ↓reduceIte, hne.symm, tetraWeight_apply,
      tetraRadii_apply, vertexCoshTheta_apply, tetraEdge_eq_fst_snd_pair,
      Finset.pair_comm (tetraVertex hcard (tetraEdgeSnd k))]
  · intro a _ ha; simp only [tetraEdgeJacobian_apply, ha.1, ha.2, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Exact Fréchet derivative of the six-edge tetrahedral length map
`x ↦ tetraLengths hσ Φ x : Fin 6 → ℝ` at an admissible metric `r ∈ admissibleSpace T Φ`. -/
theorem hasFDerivAt_tetraLengths {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) :
    HasFDerivAt (fun x : V → ℝ ↦ tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ x)
      (ContinuousLinearMap.pi fun k : Fin 6 ↦
        ∑ a : Fin 4,
          tetraEdgeJacobian (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ)
            (tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r) a k •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            (tetraVertex (T.mem_tetrahedra_iff.mp hσ).2 a)) r :=
  hasFDerivAt_pi'.mpr fun k ↦ hasFDerivAt_tetraLengths_apply hr hσ k

private theorem hasFDerivAt_dihedralMap_tetraLengths
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) (k : Fin 6) :
    HasFDerivAt
      (fun x : V → ℝ ↦
        HyperidealTetrahedron.dihedralMap (tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ x) k)
      (∑ a : Fin 4,
        (HyperidealTetrahedron.dihedralJacobian
            (tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r) *
          (tetraEdgeJacobian (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ)
            (tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r)).transpose) k a •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
          (tetraVertex (T.mem_tetrahedra_iff.mp hσ).2 a)) r := by
  refine ((HyperidealTetrahedron.hasFDerivAt_dihedralMap_apply
    (mem_lengthSpace_of_admissible hr hσ) k).comp r
    (hasFDerivAt_tetraLengths hr hσ)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

/-- Exact Fréchet derivative of the dihedral angle `x ↦ tetraDihedralAngle Φ x σ e` at an
admissible sphere packing metric `r ∈ admissibleSpace T Φ` for `σ ∈ T.tetrahedra`. -/
theorem hasFDerivAt_tetraDihedralAngle {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) (e : Finset V) :
    HasFDerivAt (fun x : V → ℝ ↦ tetraDihedralAngle Φ x σ e)
      (∑ k : Fin 6,
        if tetraEdge (T.mem_tetrahedra_iff.mp hσ).2 k = e then
          ∑ a : Fin 4,
            (HyperidealTetrahedron.dihedralJacobian
                (tetraLengths (T.mem_tetrahedra_iff.mp hσ).2 Φ r) *
              (tetraEdgeJacobian (tetraWeight (T.mem_tetrahedra_iff.mp hσ).2 Φ)
                (tetraRadii (T.mem_tetrahedra_iff.mp hσ).2 r)).transpose) k a •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
              (tetraVertex (T.mem_tetrahedra_iff.mp hσ).2 a)
        else 0) r := by
  set hcard := (T.mem_tetrahedra_iff.mp hσ).2
  have hfun : (fun x : V → ℝ ↦ tetraDihedralAngle Φ x σ e) = fun x : V → ℝ ↦
      ∑ k : Fin 6, if tetraEdge hcard k = e then
        HyperidealTetrahedron.dihedralMap (tetraLengths hcard Φ x) k else 0 :=
    funext fun x ↦ by simp only [tetraDihedralAngle_apply, hcard, ↓reduceDIte]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  by_cases hke : tetraEdge hcard k = e
  · simp only [hke, ↓reduceIte]; exact hasFDerivAt_dihedralMap_tetraLengths hr hσ k
  · simp only [hke, ↓reduceIte]; exact hasFDerivAt_const (0 : ℝ) r

/-- Exact Fréchet derivative of the combinatorial Ricci curvature
`x ↦ ricciCurvature T Φ x e` at an admissible metric `r ∈ admissibleSpace T Φ`. -/
theorem hasFDerivAt_ricciCurvature {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (e : Finset V) :
    HasFDerivAt (fun x : V → ℝ ↦ ricciCurvature T Φ x e)
      (-(∑ σ ∈ (T.incidentTetrahedra e).attach,
          let hcard := (T.mem_tetrahedra_iff.mp (T.mem_incidentTetrahedra_iff.mp σ.2).1).2
          ∑ k : Fin 6,
            if tetraEdge hcard k = e then
              ∑ a : Fin 4,
                (HyperidealTetrahedron.dihedralJacobian (tetraLengths hcard Φ r) *
                  (tetraEdgeJacobian (tetraWeight hcard Φ) (tetraRadii hcard r)).transpose) k a •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) (tetraVertex hcard a)
            else 0)) r := by
  have hfun : (fun x : V → ℝ ↦ ricciCurvature T Φ x e) = fun x : V → ℝ ↦
      2 * Real.pi - ∑ σ ∈ (T.incidentTetrahedra e).attach, tetraDihedralAngle Φ x σ.1 e :=
    funext fun x ↦ by
      rw [ricciCurvature_apply, Finset.sum_attach (s := T.incidentTetrahedra e)
        (f := fun σ ↦ tetraDihedralAngle Φ x σ e)]
  rw [hfun]
  have hsum := HasFDerivAt.fun_sum (u := (T.incidentTetrahedra e).attach) fun σ _ ↦
    hasFDerivAt_tetraDihedralAngle hr (T.mem_incidentTetrahedra_iff.mp σ.2).1 e
  simpa only [zero_sub] using (hasFDerivAt_const (2 * Real.pi) r).fun_sub hsum

/-- Differentiability of `x ↦ ricciCurvature T Φ x e` at `r ∈ admissibleSpace T Φ`. -/
theorem differentiableAt_ricciCurvature {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (e : Finset V) :
    DifferentiableAt ℝ (fun x : V → ℝ ↦ ricciCurvature T Φ x e) r :=
  (hasFDerivAt_ricciCurvature hr e).differentiableAt

/-- Continuity of `x ↦ ricciCurvature T Φ x e` at `r ∈ admissibleSpace T Φ`. -/
theorem continuousAt_ricciCurvature {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (e : Finset V) :
    ContinuousAt (fun x : V → ℝ ↦ ricciCurvature T Φ x e) r :=
  (differentiableAt_ricciCurvature hr e).continuousAt

/-! ### Exact Gradients of `energyG` and `shiftedEnergyG` -/

private theorem hasFDerivAt_sum_weighted_edgeLengths
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (w : Finset V → ℝ) :
    HasFDerivAt (fun x : V → ℝ ↦ ∑ e ∈ T.edges, w e * edgeLength Φ x e)
      (∑ i : V, (∑ j ∈ T.neighbors i, w {i, j} * vertexCoshTheta Φ r i j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r := by
  have hfun : (fun x : V → ℝ ↦ ∑ e ∈ T.edges, w e * edgeLength Φ x e) = fun x : V → ℝ ↦
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ T.neighbors i, w {i, j} * edgeLength Φ x {i, j} :=
    funext fun x ↦ by linarith [T.two_mul_sum_edges_eq (fun e ↦ w e * edgeLength Φ x e)]
  rw [hfun]
  have hinner := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasFDerivAt.fun_sum (u := T.neighbors i) fun j hj ↦
      (hasFDerivAt_edgeLength_pair Φ (T.ne_of_mem_neighbors hj).symm
        (spEdgeCosh_gt_one_of_mem_neighbors hr hj)).const_mul (w {i, j})
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, sum_apply, add_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    mul_add, Finset.sum_add_distrib]
  rw [sum_neighbors_swap_pair T (fun e a b ↦ w e * (vertexCoshTheta Φ r a b * v a))]
  have hfac : ∑ i : V, (∑ j ∈ T.neighbors i, w {i, j} * vertexCoshTheta Φ r i j) * v i =
      ∑ i : V, ∑ j ∈ T.neighbors i, w {i, j} * (vertexCoshTheta Φ r i j * v i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac]; ring

private theorem hasFDerivAt_sum_covolume
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) :
    HasFDerivAt
      (fun x : V → ℝ ↦
        ∑ σ ∈ T.tetrahedra.attach,
          HyperidealTetrahedron.covolume (tetraLengths (T.mem_tetrahedra_iff.mp σ.2).2 Φ x))
      (∑ i : V,
        (∑ j ∈ T.neighbors i,
          (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) *
            vertexCoshTheta Φ r i j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r := by
  have hsum := HasFDerivAt.fun_sum (u := T.tetrahedra.attach) fun σ _ ↦
    (HyperidealTetrahedron.hasFDerivAt_covolume (mem_lengthSpace_of_admissible hr σ.2)).comp r
      (hasFDerivAt_tetraLengths hr σ.2)
  refine hsum.congr_fderiv ?_
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.pi_apply, smul_eq_mul]
  let dEdge : Finset V → ℝ := fun e ↦ ∑ i ∈ e, ∑ j ∈ e.erase i, vertexCoshTheta Φ r i j * v i
  have hlhs_tet : ∀ σ : {σ // σ ∈ T.tetrahedra},
      let hcard := (T.mem_tetrahedra_iff.mp σ.2).2
      ∑ k : Fin 6, HyperidealTetrahedron.dihedralMap (tetraLengths hcard Φ r) k *
          ∑ a : Fin 4, tetraEdgeJacobian (tetraWeight hcard Φ) (tetraRadii hcard r) a k *
            v (tetraVertex hcard a) =
        ∑ e ∈ σ.1.powersetCard 2, tetraDihedralAngle Φ r σ.1 e * dEdge e := fun σ ↦ by
    set hcard := (T.mem_tetrahedra_iff.mp σ.2).2
    rw [sum_powersetCard_two_eq_sum_fin6 hcard]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [tetraDihedralAngle_tetraEdge Φ r hcard k]; congr 1
    have hne := tetraEdgeFst_ne_snd k
    rw [Finset.sum_eq_add (tetraEdgeFst k) (tetraEdgeSnd k) hne]
    · simp only [tetraEdgeJacobian_apply, ↓reduceIte, hne.symm, tetraWeight_apply,
        tetraRadii_apply, tetraEdge_eq_fst_snd_pair, dEdge]
      rw [sum_pair_erase ((tetraVertex_injective hcard).ne hne)
        (fun x y ↦ vertexCoshTheta Φ r x y * v x)]
      simp only [vertexCoshTheta_apply, Finset.pair_comm (tetraVertex hcard (tetraEdgeSnd k))]
    · intro a _ ha; simp only [tetraEdgeJacobian_apply, ha.1, ha.2, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun σ _ ↦ hlhs_tet σ,
    Finset.sum_attach (s := T.tetrahedra)
      (f := fun σ ↦ ∑ e ∈ σ.powersetCard 2, tetraDihedralAngle Φ r σ e * dEdge e),
    ← T.sum_edges_incidentTetrahedra_eq (fun e σ ↦ tetraDihedralAngle Φ r σ e * dEdge e)]
  have h1 : ∑ e ∈ T.edges, ∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e * dEdge e =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ T.neighbors i,
        (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) *
          (vertexCoshTheta Φ r i j * v i + vertexCoshTheta Φ r j i * v j) := by
    have h2 := T.two_mul_sum_edges_eq
      (fun e ↦ (∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e) * dEdge e)
    have hstep : ∑ e ∈ T.edges, ∑ σ ∈ T.incidentTetrahedra e,
        tetraDihedralAngle Φ r σ e * dEdge e =
        ∑ e ∈ T.edges, (∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e) * dEdge e :=
      Finset.sum_congr rfl fun e _ ↦ (Finset.sum_mul ..).symm
    have hpair : ∑ i : V, ∑ j ∈ T.neighbors i,
        (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) * dEdge {i, j} =
        ∑ i : V, ∑ j ∈ T.neighbors i,
          (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) *
            (vertexCoshTheta Φ r i j * v i + vertexCoshTheta Φ r j i * v j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
        simp only [dEdge, sum_pair_erase (T.ne_of_mem_neighbors hj).symm
          (fun x y ↦ vertexCoshTheta Φ r x y * v x)]
    linarith
  rw [h1]
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [sum_neighbors_swap_pair T (fun e a b ↦
    (∑ σ ∈ T.incidentTetrahedra e, tetraDihedralAngle Φ r σ e) * (vertexCoshTheta Φ r a b * v a))]
  have hfac : ∑ i : V, (∑ j ∈ T.neighbors i,
      (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) *
        vertexCoshTheta Φ r i j) * v i =
      ∑ i : V, ∑ j ∈ T.neighbors i,
        (∑ σ ∈ T.incidentTetrahedra {i, j}, tetraDihedralAngle Φ r σ {i, j}) *
          (vertexCoshTheta Φ r i j * v i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hfac]; ring

/-- **Gradient of `energyG` (`Eq: F10`)**: at every admissible metric `r ∈ admissibleSpace T Φ`,
the Fréchet derivative of `energyG T Φ` is `∑ i, scalarCurvature T Φ r i • proj i`. -/
theorem hasFDerivAt_energyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) :
    HasFDerivAt (energyG T Φ)
      (∑ i : V, scalarCurvature T Φ r i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r := by
  have hfun : energyG T Φ = fun x : V → ℝ ↦
      (∑ e ∈ T.edges, (2 * Real.pi) * edgeLength Φ x e) -
        ∑ σ ∈ T.tetrahedra.attach,
          HyperidealTetrahedron.covolume (tetraLengths (T.mem_tetrahedra_iff.mp σ.2).2 Φ x) :=
    funext fun x ↦ by
      rw [energyG_eq_sum_covolume_fin6, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [HyperidealTetrahedron.covolume_def]; congr 1
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hfun]
  refine ((hasFDerivAt_sum_weighted_edgeLengths hr (fun _ ↦ 2 * Real.pi)).fun_sub
    (hasFDerivAt_sum_covolume hr)).congr_fderiv ?_
  ext v
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    scalarCurvature_apply, ricciCurvature_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_mul, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Gradient vector `∇G̃(r)` of the shifted energy functional `shiftedEnergyG T Φ r₀` at `r`,
with components `∑_{j ∈ N(i)} (K_{ij}(r) - K_{ij}(r₀)) cosh θ_{ij}(r)`. -/
noncomputable def shiftedGrad (T : IdealTriangulation3 V) (Φ : Finset V → ℝ)
    (r₀ r : V → ℝ) : V → ℝ :=
  fun i ↦ ∑ j ∈ T.neighbors i,
    (ricciCurvature T Φ r {i, j} - ricciCurvature T Φ r₀ {i, j}) * vertexCoshTheta Φ r i j

/-- Definitional equation for `shiftedGrad`. -/
theorem shiftedGrad_def (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ r : V → ℝ) :
    shiftedGrad T Φ r₀ r = fun i ↦ ∑ j ∈ T.neighbors i,
      (ricciCurvature T Φ r {i, j} - ricciCurvature T Φ r₀ {i, j}) *
        vertexCoshTheta Φ r i j := by rfl

/-- Pointwise evaluation of `shiftedGrad`. -/
@[simp]
theorem shiftedGrad_apply (T : IdealTriangulation3 V) (Φ : Finset V → ℝ)
    (r₀ r : V → ℝ) (i : V) :
    shiftedGrad T Φ r₀ r i = ∑ j ∈ T.neighbors i,
      (ricciCurvature T Φ r {i, j} - ricciCurvature T Φ r₀ {i, j}) *
        vertexCoshTheta Φ r i j := by rfl

/-- The shifted gradient vanishes at the anchor metric `r₀`. -/
@[simp]
theorem shiftedGrad_self (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ : V → ℝ) :
    shiftedGrad T Φ r₀ r₀ = 0 := by
  funext i; simp [shiftedGrad_apply]

/-- The shifted gradient vanishes whenever `r` and `r₀` have the same combinatorial Ricci
curvature on every edge of `T`. -/
theorem shiftedGrad_eq_zero_of_ricci_eq {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {r₀ r : V → ℝ} (hK : ∀ e ∈ T.edges, ricciCurvature T Φ r e = ricciCurvature T Φ r₀ e) :
    shiftedGrad T Φ r₀ r = 0 := by
  funext i; rw [shiftedGrad_apply, Pi.zero_apply]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [hK {i, j} (T.mem_neighbors_iff.mp hj), sub_self, zero_mul]

/-- **Gradient of `shiftedEnergyG`**: at every admissible metric `r ∈ admissibleSpace T Φ`, the
Fréchet derivative of `shiftedEnergyG T Φ r₀` is `∑ i, shiftedGrad T Φ r₀ r i • proj i`. -/
theorem hasFDerivAt_shiftedEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (r₀ : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) :
    HasFDerivAt (shiftedEnergyG T Φ r₀)
      (∑ i : V, shiftedGrad T Φ r₀ r i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) i) r := by
  have hfun : shiftedEnergyG T Φ r₀ = fun x : V → ℝ ↦
      energyG T Φ x - ∑ e ∈ T.edges, ricciCurvature T Φ r₀ e * edgeLength Φ x e :=
    funext fun x ↦ shiftedEnergyG_apply T Φ r₀ x
  rw [hfun]
  refine ((hasFDerivAt_energyG hr).fun_sub
    (hasFDerivAt_sum_weighted_edgeLengths hr (ricciCurvature T Φ r₀))).congr_fderiv ?_
  ext v
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    scalarCurvature_apply, shiftedGrad_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sub_mul, ← Finset.sum_sub_distrib]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-! ### Explicit Hessian Matrices (`Eq: Hess G`) -/

/-- Quadratic form identity for `tetraPullbackMat`:
`vᵀ (tetraPullbackMat hσ Φ r) v = (J_σᵀ v_σ)ᵀ B_σ (J_σᵀ v_σ)`. -/
theorem dotProduct_tetraPullbackMat_mulVec {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r v : V → ℝ) :
    dotProduct v ((tetraPullbackMat hσ Φ r).mulVec v) =
      dotProduct
        ((tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose.mulVec
          (tetraRadii hσ v))
        ((HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r)).mulVec
          ((tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose.mulVec
            (tetraRadii hσ v))) := by
  set J := tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)
  set B := HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r)
  set vσ := tetraRadii hσ v
  have hlhs : dotProduct v ((tetraPullbackMat hσ Φ r).mulVec v) =
      dotProduct vσ ((J * B * J.transpose).mulVec vσ) := by
    rw [dotProduct_mulVec_eq_sum, dotProduct_mulVec_eq_sum]
    simp_rw [tetraPullbackMat_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single (tetraVertex hσ a)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single (tetraVertex hσ b)]
      · simp only [and_self, ↓reduceIte, vσ, tetraRadii_apply]; rfl
      · intro j _ hj; simp only [hj.symm, and_false, ↓reduceIte, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      exact Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp only [hi.symm, false_and, ↓reduceIte, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]

/-- Continuity of `x ↦ tetraPullbackMat hσ Φ x` at `r ∈ admissibleSpace T Φ`. -/
theorem continuousAt_tetraPullbackMat {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) {σ : Finset V} (hσ : σ ∈ T.tetrahedra) :
    ContinuousAt (fun x : V → ℝ ↦ tetraPullbackMat (T.mem_tetrahedra_iff.mp hσ).2 Φ x) r := by
  set hcard := (T.mem_tetrahedra_iff.mp hσ).2
  have hJ_cont : ∀ a : Fin 4, ∀ k : Fin 6, ContinuousAt
      (fun x : V → ℝ ↦ tetraEdgeJacobian (tetraWeight hcard Φ) (tetraRadii hcard x) a k) r := by
    intro a k
    simp only [tetraEdgeJacobian_apply, tetraWeight_apply, tetraRadii_apply]
    have hcosh : 1 < spEdgeCosh (Φ (tetraEdge hcard k))
        (r (tetraVertex hcard (tetraEdgeFst k))) (r (tetraVertex hcard (tetraEdgeSnd k))) := by
      simpa only [tetraEdgeCosh_apply, tetraWeight_apply, tetraRadii_apply] using
        tetraEdgeCosh_gt_one hr hσ k
    have hpair : ∀ u w : V, ContinuousAt (fun x : V → ℝ ↦ (x u, x w)) r := fun u w ↦
      ((continuous_apply u).prodMk (continuous_apply w)).continuousAt
    by_cases h1 : a = tetraEdgeFst k
    · simp only [h1, ↓reduceIte]
      exact (continuousAt_coshTheta hcosh).comp_of_eq (hpair _ _) rfl
    · by_cases h2 : a = tetraEdgeSnd k
      · simp only [h2, (tetraEdgeFst_ne_snd k).symm, ↓reduceIte]
        have hcosh' : 1 < spEdgeCosh (Φ (tetraEdge hcard k))
            (r (tetraVertex hcard (tetraEdgeSnd k))) (r (tetraVertex hcard (tetraEdgeFst k))) := by
          rwa [spEdgeCosh_comm]
        exact (continuousAt_coshTheta hcosh').comp_of_eq (hpair _ _) rfl
      · simp only [h1, h2, ↓reduceIte]; exact continuousAt_const
  have hB_mat_cont := (HyperidealTetrahedron.continuousOn_dihedralJacobian.continuousAt
    (HyperidealTetrahedron.isOpen_lengthSpace.mem_nhds
      (mem_lengthSpace_of_admissible hr hσ))).comp (hasFDerivAt_tetraLengths hr hσ).continuousAt
  have hB_cont : ∀ k l : Fin 6, ContinuousAt
      (fun x : V → ℝ ↦ HyperidealTetrahedron.dihedralJacobian (tetraLengths hcard Φ x) k l) r :=
    fun k l ↦ (continuous_id.matrix_elem k l).continuousAt.comp hB_mat_cont
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_sum_finset Finset.univ _ fun a _ ↦
      continuousAt_sum_finset Finset.univ _ fun b _ ↦ ?_
  by_cases hab : tetraVertex hcard a = i ∧ tetraVertex hcard b = j
  · simp only [hab, and_self, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
    exact continuousAt_sum_finset Finset.univ _ fun l _ ↦
      (continuousAt_sum_finset Finset.univ _ fun k _ ↦
        (hJ_cont a k).mul (hB_cont k l)).mul (hJ_cont b l)
  · simp only [hab, ↓reduceIte]; exact continuousAt_const

/-- Weighted sum of the `2 × 2` edge-length Hessians `∑_{e ∈ E} w_e Hess_r(l_e)` assembled as a
global `V × V` symmetric matrix. -/
noncomputable def edgeHessMat (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ)
    (r : V → ℝ) : Matrix V V ℝ :=
  fun i j ↦
    if i = j then ∑ k ∈ T.neighbors i, w {i, k} * spEdgeHessDiag (Φ {i, k}) (r i) (r k)
    else if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j)
    else 0

/-- Definitional equation for `edgeHessMat`. -/
theorem edgeHessMat_def (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ) (r : V → ℝ) :
    edgeHessMat T Φ w r = fun i j ↦
      if i = j then ∑ k ∈ T.neighbors i, w {i, k} * spEdgeHessDiag (Φ {i, k}) (r i) (r k)
      else if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j)
      else 0 := by rfl

/-- Pointwise evaluation of `edgeHessMat`. -/
@[simp]
theorem edgeHessMat_apply (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ)
    (r : V → ℝ) (i j : V) :
    edgeHessMat T Φ w r i j =
      if i = j then ∑ k ∈ T.neighbors i, w {i, k} * spEdgeHessDiag (Φ {i, k}) (r i) (r k)
      else if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j)
      else 0 := by rfl

/-- Unconditional symmetry of `edgeHessMat T Φ w r`. -/
theorem isSymm_edgeHessMat (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ) (r : V → ℝ) :
    (edgeHessMat T Φ w r).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, edgeHessMat_apply, edgeHessMat_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte, T.mem_neighbors_comm (i := j) (j := i)]
    split_ifs
    · rw [Finset.pair_comm j i, spEdgeHessOff_comm]
    · rfl

/-- Action of `edgeHessMat T Φ w r` on a vector `v : V → ℝ`. -/
theorem edgeHessMat_mulVec_apply (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ)
    (r v : V → ℝ) (i : V) :
    (edgeHessMat T Φ w r).mulVec v i =
      ∑ j ∈ T.neighbors i,
        w {i, j} *
          (spEdgeHessDiag (Φ {i, j}) (r i) (r j) * v i +
            spEdgeHessOff (Φ {i, j}) (r i) (r j) * v j) := by
  rw [Matrix.mulVec, dotProduct,
    ← Finset.add_sum_erase Finset.univ (fun j ↦ edgeHessMat T Φ w r i j * v j) (Finset.mem_univ i)]
  simp only [edgeHessMat_apply, ↓reduceIte]
  have hoff : ∑ j ∈ (Finset.univ : Finset V).erase i,
      (if i = j then ∑ k ∈ T.neighbors i, w {i, k} * spEdgeHessDiag (Φ {i, k}) (r i) (r k)
        else if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j)
        else 0) * v j =
      ∑ j ∈ T.neighbors i, w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j) * v j := by
    have hc : ∀ j ∈ (Finset.univ : Finset V).erase i,
        (if i = j then ∑ k ∈ T.neighbors i, w {i, k} * spEdgeHessDiag (Φ {i, k}) (r i) (r k)
          else if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j)
          else 0) * v j =
        if j ∈ T.neighbors i then w {i, j} * spEdgeHessOff (Φ {i, j}) (r i) (r j) * v j else 0 :=
      fun j hj ↦ by simp only [(Finset.mem_erase.mp hj).1.symm, ↓reduceIte]; split_ifs <;> simp
    rw [Finset.sum_congr rfl hc, ← Finset.sum_filter]; congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨T.ne_of_mem_neighbors hj, hj⟩⟩
  rw [hoff, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Quadratic form identity for `edgeHessMat`: `vᵀ (edgeHessMat T Φ w r) v` equals half the
ordered-neighbor sum of `w {i, j} * spEdgeHessQuad (Φ {i, j}) (r i) (r j) (v i) (v j)`. -/
theorem dotProduct_edgeHessMat_mulVec (T : IdealTriangulation3 V) (Φ w : Finset V → ℝ)
    (r v : V → ℝ) :
    dotProduct v ((edgeHessMat T Φ w r).mulVec v) =
      (1 / 2 : ℝ) * ∑ i : V, ∑ j ∈ T.neighbors i,
        w {i, j} * spEdgeHessQuad (Φ {i, j}) (r i) (r j) (v i) (v j) := by
  have h1 : dotProduct v ((edgeHessMat T Φ w r).mulVec v) =
      (∑ i : V, ∑ j ∈ T.neighbors i,
          w {i, j} * (spEdgeHessDiag (Φ {i, j}) (r i) (r j) * v i ^ 2)) +
        ∑ i : V, ∑ j ∈ T.neighbors i,
          w {i, j} * (spEdgeHessOff (Φ {i, j}) (r i) (r j) * v i * v j) := by
    simp only [dotProduct, edgeHessMat_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hquad : ∑ i : V, ∑ j ∈ T.neighbors i,
      w {i, j} * spEdgeHessQuad (Φ {i, j}) (r i) (r j) (v i) (v j) =
      (∑ i : V, ∑ j ∈ T.neighbors i,
          w {i, j} * (spEdgeHessDiag (Φ {i, j}) (r i) (r j) * v i ^ 2)) +
        2 * (∑ i : V, ∑ j ∈ T.neighbors i,
          w {i, j} * (spEdgeHessOff (Φ {i, j}) (r i) (r j) * v i * v j)) +
        (∑ i : V, ∑ j ∈ T.neighbors i,
          w {i, j} * (spEdgeHessDiag (Φ {i, j}) (r j) (r i) * v j ^ 2)) := by
    simp only [spEdgeHessQuad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hquad,
    sum_neighbors_swap_pair T (fun e a b ↦ w e * (spEdgeHessDiag (Φ e) (r a) (r b) * v a ^ 2))]
  ring

/-- Continuity of `x ↦ edgeHessMat T Φ (w x) x` at `r ∈ admissibleSpace T Φ` whenever every
edge weight function `x ↦ w x e` (`e ∈ T.edges`) is continuous at `r`. -/
theorem continuousAt_edgeHessMat {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {w : (V → ℝ) → Finset V → ℝ} {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ)
    (hw : ∀ e ∈ T.edges, ContinuousAt (fun x ↦ w x e) r) :
    ContinuousAt (fun x : V → ℝ ↦ edgeHessMat T Φ (w x) x) r := by
  have hpair : ∀ u v : V, ContinuousAt (fun x : V → ℝ ↦ (x u, x v)) r := fun u v ↦
    ((continuous_apply u).prodMk (continuous_apply v)).continuousAt
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  simp only [edgeHessMat_apply]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    exact continuousAt_sum_finset (T.neighbors j) _ fun k hk ↦
      (hw _ (T.mem_neighbors_iff.mp hk)).mul
        ((continuousAt_spEdgeHessDiag (spEdgeCosh_gt_one_of_mem_neighbors hr hk)).comp_of_eq
          (hpair j k) rfl)
  · simp only [hij, ↓reduceIte]
    by_cases hnb : j ∈ T.neighbors i
    · simp only [hnb, ↓reduceIte]
      exact (hw _ (T.mem_neighbors_iff.mp hnb)).mul
        ((continuousAt_spEdgeHessOff (spEdgeCosh_gt_one_of_mem_neighbors hr hnb)).comp_of_eq
          (hpair i j) rfl)
    · simp only [hnb, ↓reduceIte]; exact continuousAt_const

private theorem isSymm_sum_tetraPullbackMat {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) :
    (∑ σ ∈ T.tetrahedra.attach,
      tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl fun σ _ ↦
    (isSymm_tetraPullbackMat (mem_lengthSpace_of_admissible hr σ.2)).eq

private theorem continuousAt_sum_tetraPullbackMat {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) :
    ContinuousAt (fun x : V → ℝ ↦
      ∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ x) r := by
  refine continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ ?_
  simp only [Matrix.sum_apply]
  exact continuousAt_sum_finset T.tetrahedra.attach _ fun σ _ ↦
    (continuous_id.matrix_elem i j).continuousAt.comp (continuousAt_tetraPullbackMat hr σ.2)

/-- Explicit Hessian matrix `Hess_r(G)` (`Eq: Hess G`) of `energyG T Φ` at `r`. -/
noncomputable def hessEnergyG (T : IdealTriangulation3 V) (Φ : Finset V → ℝ)
    (r : V → ℝ) : Matrix V V ℝ :=
  -(∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
    edgeHessMat T Φ (ricciCurvature T Φ r) r

/-- Definitional equation for `hessEnergyG`. -/
theorem hessEnergyG_def (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r : V → ℝ) :
    hessEnergyG T Φ r =
      -(∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
        edgeHessMat T Φ (ricciCurvature T Φ r) r := by rfl

/-- Symmetry of `hessEnergyG T Φ r` at `r ∈ admissibleSpace T Φ`. -/
theorem isSymm_hessEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) : (hessEnergyG T Φ r).IsSymm :=
  (isSymm_sum_tetraPullbackMat hr).neg.add (isSymm_edgeHessMat T Φ (ricciCurvature T Φ r) r)

/-- Continuity of `x ↦ hessEnergyG T Φ x` at `r ∈ admissibleSpace T Φ`. -/
theorem continuousAt_hessEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) : ContinuousAt (hessEnergyG T Φ) r :=
  (continuousAt_sum_tetraPullbackMat hr).neg.add
    (continuousAt_edgeHessMat hr fun e _ ↦ continuousAt_ricciCurvature hr e)

/-- Explicit Hessian matrix `Hess_r(G̃)` of the shifted energy functional `shiftedEnergyG T Φ r₀`
at `r`. -/
noncomputable def hessShiftedEnergyG (T : IdealTriangulation3 V) (Φ : Finset V → ℝ)
    (r₀ r : V → ℝ) : Matrix V V ℝ :=
  -(∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
    edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - ricciCurvature T Φ r₀ e) r

/-- Definitional equation for `hessShiftedEnergyG`. -/
theorem hessShiftedEnergyG_def (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ r : V → ℝ) :
    hessShiftedEnergyG T Φ r₀ r =
      -(∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
        edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - ricciCurvature T Φ r₀ e) r := by rfl

/-- At the anchor point `r = r₀`, the edge-Hessian term vanishes and
`hessShiftedEnergyG T Φ r₀ r₀ = -∑_σ tetraPullbackMat hσ Φ r₀`. -/
@[simp]
theorem hessShiftedEnergyG_self (T : IdealTriangulation3 V) (Φ : Finset V → ℝ) (r₀ : V → ℝ) :
    hessShiftedEnergyG T Φ r₀ r₀ =
      -(∑ σ ∈ T.tetrahedra.attach, tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r₀) := by
  rw [hessShiftedEnergyG_def]
  have h0 : edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r₀ e - ricciCurvature T Φ r₀ e) r₀ = 0 := by
    ext i j; simp [edgeHessMat_apply]
  rw [h0, add_zero]

/-- Symmetry of `hessShiftedEnergyG T Φ r₀ r` at `r ∈ admissibleSpace T Φ`. -/
theorem isSymm_hessShiftedEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (r₀ : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) :
    (hessShiftedEnergyG T Φ r₀ r).IsSymm :=
  (isSymm_sum_tetraPullbackMat hr).neg.add
    (isSymm_edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - ricciCurvature T Φ r₀ e) r)

/-- Continuity of `x ↦ hessShiftedEnergyG T Φ r₀ x` at `r ∈ admissibleSpace T Φ`. -/
theorem continuousAt_hessShiftedEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (r₀ : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) :
    ContinuousAt (hessShiftedEnergyG T Φ r₀) r :=
  (continuousAt_sum_tetraPullbackMat hr).neg.add
    (continuousAt_edgeHessMat hr fun e _ ↦
      (continuousAt_ricciCurvature hr e).sub continuousAt_const)

/-! ### Exact Second Derivatives of `energyG` and `shiftedEnergyG` -/

private theorem tetraPullbackMat_mulVec_apply_of_mem {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r v : V → ℝ) {i : V} (hi : i ∈ σ) :
    (tetraPullbackMat hσ Φ r).mulVec v i =
      ∑ j ∈ σ.erase i,
        (∑ k : Fin 6,
          if tetraEdge hσ k = {i, j} then
            ∑ b : Fin 4,
              (HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
                (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) k b *
                v (tetraVertex hσ b)
          else 0) * vertexCoshTheta Φ r i j := by
  set J := tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)
  set B := HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r)
  set a : Fin 4 := (tetraEquiv hσ).symm ⟨i, hi⟩
  have ha : tetraVertex hσ a = i := by
    rw [tetraVertex_apply]; exact congrArg Subtype.val ((tetraEquiv hσ).apply_symm_apply ⟨i, hi⟩)
  have hlhs : (tetraPullbackMat hσ Φ r).mulVec v i =
      ∑ k : Fin 6, J a k * ∑ b : Fin 4, (B * J.transpose) k b * v (tetraVertex hσ b) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [tetraPullbackMat_apply, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single a]
    · rw [Finset.sum_comm]
      have hinner : ∑ b : Fin 4, ∑ m : V,
            (if tetraVertex hσ a = i ∧ tetraVertex hσ b = m then
              (J * B * J.transpose) a b else 0) * v m =
          ∑ b : Fin 4, (J * B * J.transpose) a b * v (tetraVertex hσ b) :=
        Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.sum_eq_single (tetraVertex hσ b)]
          · simp only [ha, and_self, ↓reduceIte]
          · intro m _ hm; simp only [hm.symm, and_false, ↓reduceIte, zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hmul : ∀ b : Fin 4,
          (J * B * J.transpose) a b = ∑ k : Fin 6, J a k * (B * J.transpose) k b := fun b ↦ by
        rw [Matrix.mul_assoc, Matrix.mul_apply]
      rw [hinner]; simp_rw [hmul, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    · intro a' _ ha'
      have hne : tetraVertex hσ a' ≠ i := fun h ↦ ha' (tetraVertex_injective hσ (h.trans ha.symm))
      exact Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun b _ ↦ by
        simp only [hne, false_and, ↓reduceIte, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs]
  have hrhs_swap : ∑ j ∈ σ.erase i,
      (∑ k : Fin 6, if tetraEdge hσ k = {i, j} then
        ∑ b : Fin 4, (B * J.transpose) k b * v (tetraVertex hσ b) else 0) *
        vertexCoshTheta Φ r i j =
      ∑ k : Fin 6,
        (∑ j ∈ σ.erase i, if tetraEdge hσ k = {i, j} then vertexCoshTheta Φ r i j else 0) *
          ∑ b : Fin 4, (B * J.transpose) k b * v (tetraVertex hσ b) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hrhs_swap]
  have hsum_single : ∀ {e : Finset V} {x : V}, x ∈ σ.erase i → e = {i, x} →
      (∑ j ∈ σ.erase i, if e = {i, j} then vertexCoshTheta Φ r i j else 0) =
        vertexCoshTheta Φ r i x := fun {e x} hx he ↦ by
    rw [Finset.sum_eq_single x]
    · simp only [he, ↓reduceIte]
    · intro j hj hne
      refine ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
      have hj_in : j ∈ ({i, x} : Finset V) := by
        rw [← he, heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
      rcases Finset.mem_insert.mp hj_in with rfl | hjs
      · exact (Finset.mem_erase.mp hj).1 rfl
      · exact hne (Finset.mem_singleton.mp hjs)
    · intro h; exact absurd hx h
  refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  have hne_k := tetraEdgeFst_ne_snd k
  by_cases h1 : a = tetraEdgeFst k
  · have hm : tetraVertex hσ (tetraEdgeSnd k) ∈ σ.erase i :=
      Finset.mem_erase.mpr
        ⟨fun heq ↦ hne_k (h1.symm.trans (tetraVertex_injective hσ (ha.trans heq.symm))),
          tetraVertex_mem hσ _⟩
    have hedge : tetraEdge hσ k = {i, tetraVertex hσ (tetraEdgeSnd k)} := by
      rw [tetraEdge_eq_fst_snd_pair, ← h1, ha]
    rw [hsum_single hm hedge]
    simp only [J, tetraEdgeJacobian_apply, h1, ↓reduceIte, hedge, tetraWeight_apply,
      tetraRadii_apply, vertexCoshTheta_apply]
    rw [← h1, ha]
  · by_cases h2 : a = tetraEdgeSnd k
    · have hm : tetraVertex hσ (tetraEdgeFst k) ∈ σ.erase i :=
        Finset.mem_erase.mpr
          ⟨fun heq ↦ hne_k ((tetraVertex_injective hσ (heq.trans ha.symm)).trans h2),
            tetraVertex_mem hσ _⟩
      have hedge : tetraEdge hσ k = {i, tetraVertex hσ (tetraEdgeFst k)} := by
        rw [tetraEdge_eq_fst_snd_pair, ← h2, ha, Finset.pair_comm]
      rw [hsum_single hm hedge]
      simp only [J, tetraEdgeJacobian_apply, h2, hne_k.symm, ↓reduceIte, hedge, tetraWeight_apply,
        tetraRadii_apply, vertexCoshTheta_apply]
      rw [← h2, ha]
    · simp only [J, tetraEdgeJacobian_apply, h1, h2, ↓reduceIte]; symm
      refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun hedge ↦ False.elim ?_
      have hi_in : i ∈ tetraEdge hσ k := hedge ▸ Finset.mem_insert_self i {j}
      rw [tetraEdge_eq_fst_snd_pair] at hi_in
      rcases Finset.mem_insert.mp hi_in with hif | his
      · exact h1 (tetraVertex_injective hσ (ha.trans hif))
      · exact h2 (tetraVertex_injective hσ (ha.trans (Finset.mem_singleton.mp his)))

private theorem tetraPullbackMat_mulVec_apply_of_notMem {σ : Finset V} (hσ : σ.card = 4)
    (Φ : Finset V → ℝ) (r v : V → ℝ) {i : V} (hi : i ∉ σ) :
    (tetraPullbackMat hσ Φ r).mulVec v i = 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [tetraPullbackMat_apply]
  have h0 : ∑ a : Fin 4, ∑ b : Fin 4, (if tetraVertex hσ a = i ∧ tetraVertex hσ b = j then
      (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r) *
        HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
        (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) a b else 0) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      ite_eq_right_iff.mpr fun ⟨ha, _⟩ ↦ (hi (ha ▸ tetraVertex_mem hσ a)).elim
  rw [h0, zero_mul]

private theorem hasFDerivAt_weighted_ricci_coshTheta
    {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (c : Finset V → ℝ) (i : V) :
    HasFDerivAt
      (fun x : V → ℝ ↦
        ∑ j ∈ T.neighbors i, (ricciCurvature T Φ x {i, j} - c {i, j}) * vertexCoshTheta Φ x i j)
      (∑ j : V,
        (-(∑ σ ∈ T.tetrahedra.attach,
              tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
            edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - c e) r) i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
  have hsum := HasFDerivAt.fun_sum (u := T.neighbors i) fun j hj ↦
    ((hasFDerivAt_ricciCurvature hr {i, j}).fun_sub (hasFDerivAt_const (c {i, j}) r)).fun_mul
      (hasFDerivAt_vertexCoshTheta Φ (spEdgeCosh_gt_one_of_mem_neighbors hr hj))
  refine hsum.congr_fderiv ?_
  ext v
  have hrhs_eval :
      (∑ j : V, (-(∑ σ ∈ T.tetrahedra.attach,
            tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r) +
          edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - c e) r) i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) v =
      -(∑ σ ∈ T.tetrahedra.attach,
          (tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v i) +
        (edgeHessMat T Φ (fun e ↦ ricciCurvature T Φ r e - c e) r).mulVec v i := by
    simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply, Matrix.mulVec, dotProduct,
      add_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
  rw [hrhs_eval, edgeHessMat_mulVec_apply]
  simp only [sum_apply, add_apply, smul_apply, neg_apply, sub_zero, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · let tetTerm : V → Finset V → ℝ := fun j σ ↦
      (if hσ : σ.card = 4 then
        ∑ k : Fin 6, if tetraEdge hσ k = {i, j} then
          ∑ b : Fin 4,
            (HyperidealTetrahedron.dihedralJacobian (tetraLengths hσ Φ r) *
              (tetraEdgeJacobian (tetraWeight hσ Φ) (tetraRadii hσ r)).transpose) k b *
              v (tetraVertex hσ b)
        else 0
      else 0) * vertexCoshTheta Φ r i j
    have hpull_eq : ∑ σ ∈ T.tetrahedra.attach,
        (tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v i =
        ∑ σ ∈ T.incidentTetrahedra {i}, ∑ j ∈ σ.erase i, tetTerm j σ := by
      have hfilt : ∑ σ ∈ T.tetrahedra.attach,
          (tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v i =
          ∑ σ ∈ T.tetrahedra, if {i} ⊆ σ then ∑ j ∈ σ.erase i, tetTerm j σ else 0 := by
        rw [← Finset.sum_attach (s := T.tetrahedra)]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        by_cases hiσ : i ∈ σ.1
        · have hsub : ({i} : Finset V) ⊆ σ.1 := Finset.singleton_subset_iff.mpr hiσ
          simp only [hsub, ↓reduceIte, tetTerm, (T.mem_tetrahedra_iff.mp σ.2).2, ↓reduceDIte]
          exact tetraPullbackMat_mulVec_apply_of_mem _ Φ r v hiσ
        · have hnsub : ¬(({i} : Finset V) ⊆ σ.1) := by
            simpa [Finset.singleton_subset_iff] using hiσ
          simp only [hnsub, ↓reduceIte]
          exact tetraPullbackMat_mulVec_apply_of_notMem _ Φ r v hiσ
      rw [hfilt, ← Finset.sum_filter]; congr 1; ext σ; simp
    rw [hpull_eq, ← T.sum_neighbors_incidentTetrahedra_eq i tetTerm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_attach (s := T.incidentTetrahedra {i, j})]
    simp only [mul_neg, neg_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hcard := (T.mem_tetrahedra_iff.mp (T.mem_incidentTetrahedra_iff.mp σ.2).1).2
    simp only [tetTerm, hcard, ↓reduceDIte]
    rw [mul_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]

/-- **Exact second derivative of `energyG` (`Eq: Hess G`)**: for every `r ∈ admissibleSpace T Φ`
and `i : V`, the Fréchet derivative of `x ↦ scalarCurvature T Φ x i` is given by the `i`-th row
of `hessEnergyG T Φ r`. -/
theorem hasFDerivAt_scalarCurvature {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ) (i : V) :
    HasFDerivAt (fun x : V → ℝ ↦ scalarCurvature T Φ x i)
      (∑ j : V, hessEnergyG T Φ r i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
  simpa only [sub_zero, scalarCurvature_apply, hessEnergyG_def] using
    hasFDerivAt_weighted_ricci_coshTheta hr (fun _ ↦ (0 : ℝ)) i

/-- **Exact second derivative of `shiftedEnergyG`**: for every `r₀ : V → ℝ`,
`r ∈ admissibleSpace T Φ`, and `i : V`, the Fréchet derivative of `x ↦ shiftedGrad T Φ r₀ x i`
is given by the `i`-th row of `hessShiftedEnergyG T Φ r₀ r`. -/
theorem hasFDerivAt_shiftedGrad {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    (r₀ : V → ℝ) {r : V → ℝ} (hr : r ∈ admissibleSpace T Φ) (i : V) :
    HasFDerivAt (fun x : V → ℝ ↦ shiftedGrad T Φ r₀ x i)
      (∑ j : V, hessShiftedEnergyG T Φ r₀ r i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ) j) r := by
  simpa only [shiftedGrad_apply, hessShiftedEnergyG_def] using
    hasFDerivAt_weighted_ricci_coshTheta hr (ricciCurvature T Φ r₀) i

/-- Action of `hessShiftedEnergyG T Φ r₀ r₀` on a tangent vector `v : V → ℝ`: at the anchor
metric `r₀`, `(Hess G̃(r₀) v)_i = ∑_{j ∈ N(i)} (dK_{ij}(r₀) v) cosh θ_{ij}(r₀)`. -/
theorem hessShiftedEnergyG_self_mulVec_apply {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {r₀ : V → ℝ} (hr₀ : r₀ ∈ admissibleSpace T Φ) (v : V → ℝ) (i : V) :
    (hessShiftedEnergyG T Φ r₀ r₀).mulVec v i =
      ∑ j ∈ T.neighbors i,
        fderiv ℝ (fun x : V → ℝ ↦ ricciCurvature T Φ x {i, j}) r₀ v *
          vertexCoshTheta Φ r₀ i j := by
  have h2 : HasFDerivAt (fun x : V → ℝ ↦ shiftedGrad T Φ r₀ x i)
      (∑ j ∈ T.neighbors i, vertexCoshTheta Φ r₀ i j •
        fderiv ℝ (fun x : V → ℝ ↦ ricciCurvature T Φ x {i, j}) r₀) r₀ := by
    refine HasFDerivAt.fun_sum fun j hj ↦ ?_
    have hK := ((differentiableAt_ricciCurvature hr₀ {i, j}).hasFDerivAt).fun_sub
      (hasFDerivAt_const (ricciCurvature T Φ r₀ {i, j}) r₀)
    simp only [sub_zero] at hK
    simpa only [sub_self, zero_smul, zero_add] using
      hK.fun_mul (hasFDerivAt_vertexCoshTheta Φ (spEdgeCosh_gt_one_of_mem_neighbors hr₀ hj))
  have heq :=
    congrArg (fun L : (V → ℝ) →L[ℝ] ℝ ↦ L v) ((hasFDerivAt_shiftedGrad r₀ hr₀ i).unique h2)
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul] at heq
  rw [Matrix.mulVec, dotProduct, heq]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-! ### Strict Negative Definiteness of `hessEnergyG` and `hessShiftedEnergyG` -/

/-- Strict positive definiteness of the global tetrahedral pullback sum
`∑_{σ ∈ T} tetraPullbackMat hσ Φ r` under `IsHalfPiWeight T Φ` and `r ∈ admissibleSpace T Φ`. -/
theorem sum_tetraPullbackMat_posDef {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) (hr : r ∈ admissibleSpace T Φ) {v : V → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v
      ((∑ σ ∈ T.tetrahedra.attach,
        tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v) := by
  have hsum : dotProduct v ((∑ σ ∈ T.tetrahedra.attach,
        tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v) =
      ∑ σ ∈ T.tetrahedra.attach,
        dotProduct v ((tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  rw [hsum]
  have hnonneg : ∀ σ ∈ T.tetrahedra.attach,
      0 ≤ dotProduct v ((tetraPullbackMat (T.mem_tetrahedra_iff.mp σ.2).2 Φ r).mulVec v) := by
    intro σ _
    rw [dotProduct_tetraPullbackMat_mulVec]
    set u := (tetraEdgeJacobian (tetraWeight (T.mem_tetrahedra_iff.mp σ.2).2 Φ)
      (tetraRadii (T.mem_tetrahedra_iff.mp σ.2).2 r)).transpose.mulVec
      (tetraRadii (T.mem_tetrahedra_iff.mp σ.2).2 v)
    by_cases hu : u = 0
    · simp [hu]
    · exact (HyperidealTetrahedron.dihedralJacobian_posDef
        (mem_lengthSpace_of_admissible hr σ.2) hu).le
  have hex : ∃ i₀ : V, v i₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  obtain ⟨σ₀, hσ₀, hi₀σ₀⟩ := T.exists_tetrahedron_of_vertex i₀
  refine Finset.sum_pos' hnonneg ⟨⟨σ₀, hσ₀⟩, Finset.mem_attach _ _, ?_⟩
  rw [dotProduct_tetraPullbackMat_mulVec]
  set hcard := (T.mem_tetrahedra_iff.mp hσ₀).2
  have hvσ_ne : tetraRadii hcard v ≠ 0 := fun h0 ↦ by
    let a₀ : Fin 4 := (tetraEquiv hcard).symm ⟨i₀, hi₀σ₀⟩
    have ha₀ : tetraVertex hcard a₀ = i₀ := by
      rw [tetraVertex_apply]; exact congrArg Subtype.val ((tetraEquiv hcard).apply_symm_apply _)
    have hval := congrFun h0 a₀
    rw [tetraRadii_apply, ha₀, Pi.zero_apply] at hval; exact hi₀ hval
  have hcos : ∀ k : Fin 6, 0 ≤ Real.cos (tetraWeight hcard Φ k) := fun k ↦ by
    have hk := tetraWeight_mem_Icc_halfPi hΦ hσ₀ k
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hk.1, Real.pi_pos], hk.2⟩
  have hrad : ∀ a : Fin 4, 0 < tetraRadii hcard r a := fun a ↦ by
    rw [tetraRadii_apply]
    exact (isSpherePackingMetric_iff.mp (mem_admissibleSpace_iff.mp hr)).1 (tetraVertex hcard a)
  have hu_ne : (tetraEdgeJacobian (tetraWeight hcard Φ) (tetraRadii hcard r)).transpose.mulVec
      (tetraRadii hcard v) ≠ 0 := fun h0 ↦
    hvσ_ne (tetraEdgeJacobian_transpose_injective hcos hrad (tetraEdgeCosh_gt_one hr hσ₀) h0)
  exact HyperidealTetrahedron.dihedralJacobian_posDef (mem_lengthSpace_of_admissible hr hσ₀) hu_ne

/-- Negative semi-definiteness of `edgeHessMat T Φ w r` whenever `r ∈ admissibleSpace T Φ` and
`0 ≤ w e * Real.sin (Φ e) ^ 2` for every edge `e ∈ T.edges`. -/
theorem edgeHessMat_quad_nonpos {T : IdealTriangulation3 V} {Φ w : Finset V → ℝ} {r : V → ℝ}
    (hr : r ∈ admissibleSpace T Φ)
    (hw : ∀ e ∈ T.edges, 0 ≤ w e * Real.sin (Φ e) ^ 2) (v : V → ℝ) :
    dotProduct v ((edgeHessMat T Φ w r).mulVec v) ≤ 0 := by
  rw [dotProduct_edgeHessMat_mulVec]
  have hsum : ∑ i : V, ∑ j ∈ T.neighbors i,
      w {i, j} * spEdgeHessQuad (Φ {i, j}) (r i) (r j) (v i) (v j) ≤ 0 := by
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j hj ↦ ?_
    by_cases hsin : Real.sin (Φ {i, j}) = 0
    · simp [spEdgeHessQuad_apply, spEdgeHessDiag_apply, spEdgeHessOff_apply, hsin]
    · exact mul_nonpos_of_nonneg_of_nonpos
        (nonneg_of_mul_nonneg_left (hw _ (T.mem_neighbors_iff.mp hj)) (sq_pos_of_ne_zero hsin))
        (spEdgeHessQuad_nonpos (spEdgeCosh_gt_one_of_mem_neighbors hr hj) (v i) (v j))
  linarith

/-- Strict negative definiteness of `hessEnergyG T Φ r` under `IsHalfPiWeight T Φ`,
`r ∈ admissibleSpace T Φ`, and `0 ≤ ricciCurvature T Φ r e * Real.sin (Φ e) ^ 2` on all edges. -/
theorem isNegDefMatrix_hessEnergyG {T : IdealTriangulation3 V} {Φ : Finset V → ℝ} {r : V → ℝ}
    (hΦ : IsHalfPiWeight T Φ) (hr : r ∈ admissibleSpace T Φ)
    (hK : ∀ e ∈ T.edges, 0 ≤ ricciCurvature T Φ r e * Real.sin (Φ e) ^ 2) :
    IsNegDefMatrix (hessEnergyG T Φ r) := by
  rw [isNegDefMatrix_iff]
  intro v hv
  rw [← dotProduct_mulVec_eq_sum, hessEnergyG_def, Matrix.add_mulVec, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_neg]
  linarith [sum_tetraPullbackMat_posDef hΦ hr hv, edgeHessMat_quad_nonpos hr hK v]

/-- Strict negative definiteness of `hessShiftedEnergyG T Φ r₀ r₀` at the anchor metric
`r₀ ∈ admissibleSpace T Φ` under `IsHalfPiWeight T Φ` (with no curvature sign condition). -/
theorem isNegDefMatrix_hessShiftedEnergyG_self {T : IdealTriangulation3 V} {Φ : Finset V → ℝ}
    {r₀ : V → ℝ} (hΦ : IsHalfPiWeight T Φ) (hr₀ : r₀ ∈ admissibleSpace T Φ) :
    IsNegDefMatrix (hessShiftedEnergyG T Φ r₀ r₀) := by
  rw [isNegDefMatrix_iff]
  intro v hv
  rw [← dotProduct_mulVec_eq_sum, hessShiftedEnergyG_self, Matrix.neg_mulVec, dotProduct_neg]
  linarith [sum_tetraPullbackMat_posDef hΦ hr₀ hv]

end FintypeSection

end Papers.arxiv_2309_02457
