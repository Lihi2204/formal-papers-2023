module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.CurvilinearMesh

/-!
# Discontinuous Scalar and Tangential Vector Function Spaces on Curvilinear Meshes

Formalization of the physical element domains $\Omega^m$, GLL collocation nodes and nodal geometric
quantities, the discontinuous scalar finite element space $S$, arbitrary tangent-plane frames, and
the discontinuous tangential vector space $V$ with its canonical GLL nodal evaluation and
change-of-frame linear isomorphisms for `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Main declarations

- **Element domains and nodal geometry** (`ElemDomain`, `gllPhysNode`, `nodalJacobian`,
  `nodalJacobian_pos`, `nodalSurfNormal`, `nodalCov1`, `nodalCov2`, `nodalContra1`, `nodalContra2`,
  `surfNormalField`, `contraFrame1`, `contraFrame2`, `covFrame1`, `covFrame2`): physical element
  patches $\Omega^m \subset \mathbb{R}^3$, GLL collocation points, and collocated/continuous metric
  frames.
- **Discontinuous scalar space** (`dgScalarSpace`, `const_mem_dgScalarSpace`, `nodalScalar`,
  `dgScalar_eq_sum_gllBasis2D`, `dgScalarNodalEquiv`): broken polynomial scalar space $S$, element
  Lagrange basis expansion, and GLL nodal evaluation isomorphism.
- **Discontinuous tangential vector space and collocated frame independence** (`IsTangentFrame`,
  `isTangentFrame_contra`, `isTangentFrame_cov`, `dgVectorSpaceWithFrame`, `dgVectorSpace`,
  `nodalTangentSubmodule`, `dgVectorNodalEquivWithFrame`, `dgVectorNodalEquiv`,
  `dgVectorSpaceFrameEquiv`, `nodalVec`, `nodalVec_dot_nodalSurfNormal`): broken tangential vector
  spaces, canonical GLL nodal evaluation isomorphism onto `nodalTangentSubmodule`, and canonical
  collocated change-of-frame linear isomorphism `dgVectorSpaceFrameEquiv`.

## Source correspondence

- Section 3.1 of `arXiv:2310.16237v3` (Spaces $S$ and $V$, Eqs. (37)–(40)): `ElemDomain`,
  `dgScalarSpace`, `nodalScalar`, `dgScalar_eq_sum_gllBasis2D`, `dgScalarNodalEquiv`,
  `IsTangentFrame`, `isTangentFrame_contra`, `isTangentFrame_cov`, `dgVectorSpaceWithFrame`,
  `dgVectorSpace`, `nodalTangentSubmodule`, `dgVectorNodalEquivWithFrame`, `dgVectorNodalEquiv`,
  `dgVectorSpaceFrameEquiv`, `nodalVec` (in collocated DG-SEM, frame independence of $V$ across
  general smooth non-polynomial frames such as $(\mathbf{g}^1, \mathbf{g}^2)$ and
  $(\mathbf{g}_1, \mathbf{g}_2)$ holds as the canonical GLL-node-preserving linear isomorphism
  `dgVectorSpaceFrameEquiv` induced by `dgVectorNodalEquivWithFrame`).
-/

public section

namespace Papers.arxiv_2310_16237

open scoped Matrix
open NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.SummationByParts

/-! ### Physical Nodal Geometry -/

/-- Physical quadrilateral element domain $\Omega^m = r^{-1}([-1, 1]^2; m) \subset \mathbb{R}^3$. -/
@[expose] def ElemDomain {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) : Set (Fin 3 → ℝ) :=
  M.invRefMap m '' refSquare

/-- Physical GLL collocation point $r^{-1}(\xi_i, \eta_j; m) \in \Omega^m$. -/
@[expose] noncomputable def gllPhysNode {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : ElemDomain M m :=
  ⟨M.invRefMap m (gllPoint2D p i j), ⟨gllPoint2D p i j, gllPoint2D_mem_refSquare p i j, rfl⟩⟩

/-- Underlying physical coordinates of `gllPhysNode`. -/
@[simp, grind =]
theorem gllPhysNode_coe {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    (gllPhysNode M m i j : Fin 3 → ℝ) = M.invRefMap m (gllPoint2D p i j)  := by rfl

/-- Mapping `gllPhysNode M m i j` back to reference coordinates recovers `gllPoint2D p i j`. -/
theorem refMap_gllPhysNode {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    M.refMap m (gllPhysNode M m i j).1 = gllPoint2D p i j :=
  M.left_inv_refMap m (gllPoint2D_mem_refSquare p i j)

/-- For every $x \in \Omega^m$, $r(x; m) \in [-1, 1]^2$ and $r^{-1}(r(x; m); m) = x$. -/
theorem refMap_mem_refSquare_and_inv {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) :
    M.refMap m x.1 ∈ refSquare ∧ M.invRefMap m (M.refMap m x.1) = x.1 := by
  rcases x.2 with ⟨ξ, hξ, hEq⟩
  have hr : M.refMap m x.1 = ξ := by rw [← hEq]; exact M.left_inv_refMap m hξ
  rw [hr]; exact ⟨hξ, hEq⟩

/-- Nodal Jacobian $J_{ij}^m$ at GLL node $(i, j)$ of element $m$. -/
@[expose] noncomputable def nodalJacobian {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : ℝ :=
  elemJacobian (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalJacobian`. -/
theorem nodalJacobian_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalJacobian M m i j = elemJacobian (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- Strict positivity $J_{ij}^m > 0$ of `nodalJacobian` at every GLL collocation node. -/
theorem nodalJacobian_pos {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    0 < nodalJacobian M m i j :=
  elemJacobian_pos (M.cross_ne_zero m (gllPoint2D_mem_refSquare p i j))

/-- Nodal unit surface normal $\mathbf{k}_{ij}^m$ at GLL node $(i, j)$ of element $m$. -/
@[expose] noncomputable def nodalSurfNormal {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  elemUnitNormal (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalSurfNormal`. -/
theorem nodalSurfNormal_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalSurfNormal M m i j = elemUnitNormal (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- First covariant basis vector $(\mathbf{g}_1)_{ij}^m$ at GLL node $(i, j)$ of element $m$. -/
@[expose] noncomputable def nodalCov1 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  covVec1 (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalCov1`. -/
theorem nodalCov1_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalCov1 M m i j = covVec1 (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- Second covariant basis vector $(\mathbf{g}_2)_{ij}^m$ at GLL node $(i, j)$ of element $m$. -/
@[expose] noncomputable def nodalCov2 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  covVec2 (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalCov2`. -/
theorem nodalCov2_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalCov2 M m i j = covVec2 (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- First contravariant basis vector $(\mathbf{g}^1)_{ij}^m$ at GLL node $(i, j)$ of element $m$. -/
noncomputable def nodalContra1 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  contraVec1 (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalContra1`. -/
theorem nodalContra1_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalContra1 M m i j = contraVec1 (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- Second contravariant basis vector $(\mathbf{g}^2)_{ij}^m$ at GLL node $(i, j)$ of element $m$.
-/
noncomputable def nodalContra2 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  contraVec2 (M.invRefMap m) (gllPoint2D p i j)

/-- Definitional expansion of `nodalContra2`. -/
theorem nodalContra2_def {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalContra2 M m i j = contraVec2 (M.invRefMap m) (gllPoint2D p i j)  := by rfl

/-- Pointwise unit surface normal field $\mathbf{k}$ on $\Omega^m$. -/
@[expose] noncomputable def surfNormalField {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) : Fin 3 → ℝ :=
  elemUnitNormal (M.invRefMap m) (M.refMap m x.1)

/-- Pointwise first contravariant tangent vector field $\mathbf{g}^1$ on $\Omega^m$. -/
noncomputable def contraFrame1 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) : Fin 3 → ℝ :=
  contraVec1 (M.invRefMap m) (M.refMap m x.1)

/-- Pointwise second contravariant tangent vector field $\mathbf{g}^2$ on $\Omega^m$. -/
noncomputable def contraFrame2 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) : Fin 3 → ℝ :=
  contraVec2 (M.invRefMap m) (M.refMap m x.1)

/-- Pointwise first covariant tangent vector field $\mathbf{g}_1$ on $\Omega^m$. -/
noncomputable def covFrame1 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) : Fin 3 → ℝ :=
  covVec1 (M.invRefMap m) (M.refMap m x.1)

/-- Pointwise second covariant tangent vector field $\mathbf{g}_2$ on $\Omega^m$. -/
noncomputable def covFrame2 {p : ℕ} (M : CurvilinearDGMesh p) (m : M.Elem)
    (x : ElemDomain M m) : Fin 3 → ℝ :=
  covVec2 (M.invRefMap m) (M.refMap m x.1)

/-! ### Discontinuous Scalar Space $S$ -/

/-- Discontinuous scalar finite element space
$S = \{\phi : \forall m,\; \phi(r^{-1}(\xi, \eta; m)) \in P_p\}$. -/
@[expose] noncomputable def dgScalarSpace {p : ℕ} (M : CurvilinearDGMesh p) :
    Submodule ℝ (∀ m : M.Elem, ElemDomain M m → ℝ) where
  carrier := {ϕ | ∀ m : M.Elem, ∃ q ∈ refPolySpace p, ∀ x : ElemDomain M m,
    ϕ m x = q (M.refMap m x.1)}
  zero_mem' _ := ⟨0, Submodule.zero_mem _, fun _ ↦ rfl⟩
  add_mem' {ϕ₁ ϕ₂} h₁ h₂ m := by
    obtain ⟨q₁, hq₁, h₁x⟩ := h₁ m; obtain ⟨q₂, hq₂, h₂x⟩ := h₂ m
    exact ⟨q₁ + q₂, Submodule.add_mem _ hq₁ hq₂, fun x ↦ by simp [h₁x x, h₂x x]⟩
  smul_mem' c {ϕ} h m := by
    obtain ⟨q, hq, hx⟩ := h m
    exact ⟨c • q, Submodule.smul_mem _ c hq, fun x ↦ by simp [hx x]⟩

/-- Membership criterion for `dgScalarSpace M`. -/
@[simp, grind =]
theorem mem_dgScalarSpace_iff {p : ℕ} (M : CurvilinearDGMesh p)
    (ϕ : ∀ m : M.Elem, ElemDomain M m → ℝ) :
    ϕ ∈ dgScalarSpace M ↔
      ∀ m : M.Elem, ∃ q ∈ refPolySpace p, ∀ x : ElemDomain M m, ϕ m x = q (M.refMap m x.1) :=
  by rfl

/-- Constant scalar functions belong to `dgScalarSpace M`. -/
theorem const_mem_dgScalarSpace {p : ℕ} (M : CurvilinearDGMesh p) (a : ℝ) :
    (fun (_ : M.Elem) (_ : ElemDomain M _) ↦ a) ∈ dgScalarSpace M := fun _ ↦
  ⟨fun _ ↦ a, const_mem_refPolySpace p a, fun _ ↦ rfl⟩

/-- Nodal values $\phi_{ijm} = \phi(r^{-1}(\xi_i, \eta_j; m))$ of a scalar field $\phi \in S$. -/
@[expose] noncomputable def nodalScalar {p : ℕ} (M : CurvilinearDGMesh p) (ϕ : dgScalarSpace M)
    (m : M.Elem) (i j : Fin (p + 1)) : ℝ :=
  ϕ.1 m (gllPhysNode M m i j)

/-- Pointwise evaluation of `nodalScalar` at GLL node `(i, j)` of element `m`. -/
@[simp, grind =]
theorem nodalScalar_apply {p : ℕ} (M : CurvilinearDGMesh p) (ϕ : dgScalarSpace M)
    (m : M.Elem) (i j : Fin (p + 1)) :
    nodalScalar M ϕ m i j = ϕ.1 m (gllPhysNode M m i j)  := by rfl

/-- Within each element $\Omega^m$, every $\phi \in S$ expands uniquely in the GLL Lagrange basis:
$\phi(\mathbf{x}) = \sum_{i,j} \phi_{ijm}\,\ell_i(\xi)\,\ell_j(\eta)$ where
$(\xi, \eta) = r(\mathbf{x}; m)$. -/
theorem dgScalar_eq_sum_gllBasis2D {p : ℕ} (M : CurvilinearDGMesh p) (ϕ : dgScalarSpace M)
    (m : M.Elem) (x : ElemDomain M m) :
    ϕ.1 m x = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1),
      nodalScalar M ϕ m i j * gllBasis2D p i j (M.refMap m x.1) := by
  obtain ⟨q, hq, hqx⟩ := ϕ.2 m
  have hnodal : (fun i j ↦ nodalScalar M ϕ m i j) = fun i j ↦ q (gllPoint2D p i j) := by
    ext i j; rw [nodalScalar_apply, hqx (gllPhysNode M m i j), refMap_gllPhysNode]
  rw [hqx x, ← eq_gllExpandLin_of_mem_refPolySpace hq, ← hnodal, gllExpandLin_apply]

/-- Canonical linear isomorphism between $S$ and element-wise $(p + 1) \times (p + 1)$ GLL arrays.
-/
@[expose] noncomputable def dgScalarNodalEquiv {p : ℕ} (M : CurvilinearDGMesh p) :
    dgScalarSpace M ≃ₗ[ℝ] (M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) where
  toFun ϕ := nodalScalar M ϕ
  invFun c := ⟨fun m x ↦ gllExpandLin p (c m) (M.refMap m x.1),
    fun m ↦ ⟨gllExpandLin p (c m), ⟨c m, rfl⟩, fun _ ↦ rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv ϕ := by ext m x; exact (dgScalar_eq_sum_gllBasis2D M ϕ m x).symm
  right_inv c := by
    ext m i j
    change gllExpandLin p (c m) (M.refMap m (gllPhysNode M m i j).1) = c m i j
    rw [refMap_gllPhysNode, gllExpandLin_gllPoint2D]

/-- Forward action of `dgScalarNodalEquiv` equals `nodalScalar`. -/
@[simp, grind =]
theorem dgScalarNodalEquiv_apply {p : ℕ} (M : CurvilinearDGMesh p) (ϕ : dgScalarSpace M) :
    dgScalarNodalEquiv M ϕ = nodalScalar M ϕ  := by rfl

/-- Evaluating `nodalScalar` on `(dgScalarNodalEquiv M).symm c` recovers `c`. -/
@[simp, grind =]
theorem nodalScalar_dgScalarNodalEquiv_symm {p : ℕ} (M : CurvilinearDGMesh p)
    (c : M.Elem → Fin (p + 1) → Fin (p + 1) → ℝ) :
    nodalScalar M ((dgScalarNodalEquiv M).symm c) = c :=
  (dgScalarNodalEquiv M).apply_symm_apply c

/-! ### Discontinuous Tangential Vector Space $V$ and Collocated Frame Independence -/

private theorem dotProduct_self_nonneg_fin3 (u : Fin 3 → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)

private theorem dotProduct_self_pos_of_ne_zero_fin3 {u : Fin 3 → ℝ} (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_fin3 u) fun hzero ↦ hu ?_
  have hsum : ∑ i : Fin 3, u i * u i = 0 := hzero.symm
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (u i))] at hsum
  ext i; exact mul_self_eq_zero.mp (hsum i (Finset.mem_univ i))

private theorem vec3_basis_expansion {a b n : Fin 3 → ℝ} (hn : n ⬝ᵥ crossProduct a b ≠ 0)
    (v : Fin 3 → ℝ) :
    v = ((v ⬝ᵥ crossProduct b n) / (n ⬝ᵥ crossProduct a b)) • a +
        ((v ⬝ᵥ crossProduct n a) / (n ⬝ᵥ crossProduct a b)) • b +
        ((v ⬝ᵥ crossProduct a b) / (n ⬝ᵥ crossProduct a b)) • n := by
  have key : (n ⬝ᵥ crossProduct a b) • v =
      (v ⬝ᵥ crossProduct b n) • a + (v ⬝ᵥ crossProduct n a) • b +
        (v ⬝ᵥ crossProduct a b) • n := by
    ext i; fin_cases i <;>
    · simp only [cross_apply, Matrix.vec3_dotProduct, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
  ext i
  have hi := congr_fun key i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
  field_simp [hn]; linarith

private theorem k_dot_cross_ne_zero {v₁ v₂ k : Fin 3 → ℝ}
    (hv₁ : v₁ ⬝ᵥ k = 0) (hv₂ : v₂ ⬝ᵥ k = 0) (hk : k ⬝ᵥ k = 1)
    (hcross : crossProduct v₁ v₂ ≠ 0) : k ⬝ᵥ crossProduct v₁ v₂ ≠ 0 := by
  intro h0
  have hpar : crossProduct (crossProduct v₁ v₂) k = 0 := by
    rw [cross_cross_eq_smul_sub_smul, hv₁, hv₂, zero_smul, zero_smul, sub_self]
  have hnorm : crossProduct v₁ v₂ ⬝ᵥ crossProduct v₁ v₂ = 0 := by
    have h1 := cross_dot_cross (crossProduct v₁ v₂) k (crossProduct v₁ v₂) k
    rw [hpar, zero_dotProduct, hk, mul_one, dotProduct_comm (crossProduct v₁ v₂) k, h0,
      mul_zero, sub_zero] at h1
    exact h1.symm
  exact (dotProduct_self_pos_of_ne_zero_fin3 hcross).ne' hnorm

/-- First dual tangent vector $(\mathbf{k} \cdot (\mathbf{v}_1 \times \mathbf{v}_2))^{-1}
(\mathbf{v}_2 \times \mathbf{k})$ biorthogonal to $(\mathbf{v}_1, \mathbf{v}_2)$. -/
noncomputable def dualTangent1 (v₁ v₂ k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (k ⬝ᵥ crossProduct v₁ v₂)⁻¹ • crossProduct v₂ k

/-- Second dual tangent vector $(\mathbf{k} \cdot (\mathbf{v}_1 \times \mathbf{v}_2))^{-1}
(\mathbf{k} \times \mathbf{v}_1)$ biorthogonal to $(\mathbf{v}_1, \mathbf{v}_2)$. -/
noncomputable def dualTangent2 (v₁ v₂ k : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (k ⬝ᵥ crossProduct v₁ v₂)⁻¹ • crossProduct k v₁

private theorem dualTangent_props {v₁ v₂ k : Fin 3 → ℝ}
    (hv₁ : v₁ ⬝ᵥ k = 0) (hv₂ : v₂ ⬝ᵥ k = 0) (hk : k ⬝ᵥ k = 1)
    (hcross : crossProduct v₁ v₂ ≠ 0) :
    dualTangent1 v₁ v₂ k ⬝ᵥ k = 0 ∧ dualTangent2 v₁ v₂ k ⬝ᵥ k = 0 ∧
      dualTangent1 v₁ v₂ k ⬝ᵥ v₁ = 1 ∧ dualTangent1 v₁ v₂ k ⬝ᵥ v₂ = 0 ∧
      dualTangent2 v₁ v₂ k ⬝ᵥ v₁ = 0 ∧ dualTangent2 v₁ v₂ k ⬝ᵥ v₂ = 1 := by
  have hck := k_dot_cross_ne_zero hv₁ hv₂ hk hcross
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dualTangent1, smul_dotProduct, dotProduct_comm (crossProduct v₂ k) k, dot_cross_self,
      smul_zero]
  · rw [dualTangent2, smul_dotProduct, dotProduct_comm (crossProduct k v₁) k, dot_self_cross,
      smul_zero]
  · rw [dualTangent1, smul_dotProduct, dotProduct_comm (crossProduct v₂ k) v₁,
      ← triple_product_permutation k v₁ v₂, smul_eq_mul, inv_mul_cancel₀ hck]
  · rw [dualTangent1, smul_dotProduct, dotProduct_comm (crossProduct v₂ k) v₂, dot_self_cross,
      smul_zero]
  · rw [dualTangent2, smul_dotProduct, dotProduct_comm (crossProduct k v₁) v₁, dot_cross_self,
      smul_zero]
  · rw [dualTangent2, smul_dotProduct, dotProduct_comm (crossProduct k v₁) v₂,
      triple_product_permutation v₂ k v₁, smul_eq_mul, inv_mul_cancel₀ hck]

private theorem tangent_reconstruct_dual {v₁ v₂ k w : Fin 3 → ℝ}
    (hv₁ : v₁ ⬝ᵥ k = 0) (hv₂ : v₂ ⬝ᵥ k = 0) (hk : k ⬝ᵥ k = 1)
    (hcross : crossProduct v₁ v₂ ≠ 0) (hwk : w ⬝ᵥ k = 0) :
    w = (w ⬝ᵥ v₁) • dualTangent1 v₁ v₂ k + (w ⬝ᵥ v₂) • dualTangent2 v₁ v₂ k := by
  have hck := k_dot_cross_ne_zero hv₁ hv₂ hk hcross
  have hp := dualTangent_props hv₁ hv₂ hk hcross
  set u := (w ⬝ᵥ v₁) • dualTangent1 v₁ v₂ k + (w ⬝ᵥ v₂) • dualTangent2 v₁ v₂ k
  have hu_k : (w - u) ⬝ᵥ k = 0 := by
    simp only [u, sub_dotProduct, add_dotProduct, smul_dotProduct, hp.1, hp.2.1, hwk, smul_zero,
      add_zero, sub_self]
  have hu_1 : (w - u) ⬝ᵥ v₁ = 0 := by
    simp only [u, sub_dotProduct, add_dotProduct, smul_dotProduct, hp.2.2.1, hp.2.2.2.2.1,
      smul_eq_mul, mul_one, mul_zero, add_zero, sub_self]
  have hu_2 : (w - u) ⬝ᵥ v₂ = 0 := by
    simp only [u, sub_dotProduct, add_dotProduct, smul_dotProduct, hp.2.2.2.1, hp.2.2.2.2.2,
      smul_eq_mul, mul_zero, mul_one, zero_add, sub_self]
  have hexp_diff := vec3_basis_expansion hck (w - u)
  have hdot : (w - u) ⬝ᵥ (w - u) = 0 := by
    calc
      (w - u) ⬝ᵥ (w - u)
        = (w - u) ⬝ᵥ ((((w - u) ⬝ᵥ crossProduct v₂ k) / (k ⬝ᵥ crossProduct v₁ v₂)) • v₁ +
            (((w - u) ⬝ᵥ crossProduct k v₁) / (k ⬝ᵥ crossProduct v₁ v₂)) • v₂ +
            (((w - u) ⬝ᵥ crossProduct v₁ v₂) / (k ⬝ᵥ crossProduct v₁ v₂)) • k) :=
          congrArg ((w - u) ⬝ᵥ ·) hexp_diff
      _ = 0 := by
          rw [dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul,
            hu_1, hu_2, hu_k, smul_zero, smul_zero, smul_zero, add_zero, add_zero]
  have hz : w - u = 0 := by
    by_contra hne; exact (dotProduct_self_pos_of_ne_zero_fin3 hne).ne' hdot
  exact sub_eq_zero.mp hz

/-- Predicate asserting that $(\mathbf{v}_1, \mathbf{v}_2)$ is a pointwise linearly independent
tangent-plane frame on $\Omega$. -/
def IsTangentFrame {p : ℕ} (M : CurvilinearDGMesh p)
    (v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) : Prop :=
  ∀ (m : M.Elem) (x : ElemDomain M m),
    v₁ m x ⬝ᵥ surfNormalField M m x = 0 ∧
      v₂ m x ⬝ᵥ surfNormalField M m x = 0 ∧
      crossProduct (v₁ m x) (v₂ m x) ≠ 0

/-- Pointwise characterization of `IsTangentFrame`. -/
@[simp, grind =]
theorem isTangentFrame_iff {p : ℕ} (M : CurvilinearDGMesh p)
    (v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) :
    IsTangentFrame M v₁ v₂ ↔
      ∀ (m : M.Elem) (x : ElemDomain M m),
        v₁ m x ⬝ᵥ surfNormalField M m x = 0 ∧
          v₂ m x ⬝ᵥ surfNormalField M m x = 0 ∧
          crossProduct (v₁ m x) (v₂ m x) ≠ 0 := by rfl

/-- The contravariant basis $(\mathbf{g}^1, \mathbf{g}^2)$ is a valid tangent frame on $\Omega$. -/
theorem isTangentFrame_contra {p : ℕ} (M : CurvilinearDGMesh p) :
    IsTangentFrame M (contraFrame1 M) (contraFrame2 M) := fun m x ↦
  ⟨contraVec1_dot_elemUnitNormal _ _, contraVec2_dot_elemUnitNormal _ _,
   crossProduct_contraVec_ne_zero (M.cross_ne_zero m (refMap_mem_refSquare_and_inv M m x).1)⟩

/-- The covariant basis $(\mathbf{g}_1, \mathbf{g}_2)$ is a valid tangent frame on $\Omega$. -/
theorem isTangentFrame_cov {p : ℕ} (M : CurvilinearDGMesh p) :
    IsTangentFrame M (covFrame1 M) (covFrame2 M) := fun m x ↦
  ⟨covVec1_dot_elemUnitNormal _ _, covVec2_dot_elemUnitNormal _ _,
   M.cross_ne_zero m (refMap_mem_refSquare_and_inv M m x).1⟩

/-- Discontinuous tangential vector space $V = \{\mathbf{w} : \mathbf{w} \cdot \mathbf{k} = 0,\;
\mathbf{w} \cdot \mathbf{v}_i \in S,\; i = 1, 2\}$ associated with frame $(\mathbf{v}_1,
\mathbf{v}_2)$. -/
@[expose] noncomputable def dgVectorSpaceWithFrame {p : ℕ} (M : CurvilinearDGMesh p)
    (v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) :
    Submodule ℝ (∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) where
  carrier := {w | (∀ m x, w m x ⬝ᵥ surfNormalField M m x = 0) ∧
    (fun m x ↦ w m x ⬝ᵥ v₁ m x) ∈ dgScalarSpace M ∧
    (fun m x ↦ w m x ⬝ᵥ v₂ m x) ∈ dgScalarSpace M}
  zero_mem' := ⟨fun _ _ ↦ zero_dotProduct _,
    by convert (dgScalarSpace M).zero_mem; exact zero_dotProduct _,
    by convert (dgScalarSpace M).zero_mem; exact zero_dotProduct _⟩
  add_mem' {w₁ w₂} hw₁ hw₂ := ⟨fun m x ↦ by
      rw [Pi.add_apply, Pi.add_apply, add_dotProduct, hw₁.1 m x, hw₂.1 m x, add_zero],
    by
      have hEq : (fun m x ↦ (w₁ + w₂) m x ⬝ᵥ v₁ m x) =
          (fun m x ↦ w₁ m x ⬝ᵥ v₁ m x) + (fun m x ↦ w₂ m x ⬝ᵥ v₁ m x) := by
        ext m x; exact add_dotProduct (w₁ m x) (w₂ m x) (v₁ m x)
      rw [hEq]; exact (dgScalarSpace M).add_mem hw₁.2.1 hw₂.2.1,
    by
      have hEq : (fun m x ↦ (w₁ + w₂) m x ⬝ᵥ v₂ m x) =
          (fun m x ↦ w₁ m x ⬝ᵥ v₂ m x) + (fun m x ↦ w₂ m x ⬝ᵥ v₂ m x) := by
        ext m x; exact add_dotProduct (w₁ m x) (w₂ m x) (v₂ m x)
      rw [hEq]; exact (dgScalarSpace M).add_mem hw₁.2.2 hw₂.2.2⟩
  smul_mem' c {w} hw := ⟨fun m x ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, smul_dotProduct, hw.1 m x, smul_zero],
    by
      have hEq : (fun m x ↦ (c • w) m x ⬝ᵥ v₁ m x) = c • (fun m x ↦ w m x ⬝ᵥ v₁ m x) := by
        ext m x; exact smul_dotProduct c (w m x) (v₁ m x)
      rw [hEq]; exact (dgScalarSpace M).smul_mem c hw.2.1,
    by
      have hEq : (fun m x ↦ (c • w) m x ⬝ᵥ v₂ m x) = c • (fun m x ↦ w m x ⬝ᵥ v₂ m x) := by
        ext m x; exact smul_dotProduct c (w m x) (v₂ m x)
      rw [hEq]; exact (dgScalarSpace M).smul_mem c hw.2.2⟩

/-- Membership criterion for `dgVectorSpaceWithFrame`. -/
@[simp, grind =]
theorem mem_dgVectorSpaceWithFrame_iff {p : ℕ} (M : CurvilinearDGMesh p)
    (v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ))
    (w : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) :
    w ∈ dgVectorSpaceWithFrame M v₁ v₂ ↔
      (∀ m x, w m x ⬝ᵥ surfNormalField M m x = 0) ∧
        (fun m x ↦ w m x ⬝ᵥ v₁ m x) ∈ dgScalarSpace M ∧
        (fun m x ↦ w m x ⬝ᵥ v₂ m x) ∈ dgScalarSpace M := by rfl

/-- Canonical discontinuous tangential vector space $V$ defined in the contravariant basis. -/
@[expose] noncomputable def dgVectorSpace {p : ℕ} (M : CurvilinearDGMesh p) :
    Submodule ℝ (∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)) :=
  dgVectorSpaceWithFrame M (contraFrame1 M) (contraFrame2 M)

/-- Submodule of GLL nodal vector arrays tangential at every GLL collocation node. -/
@[expose] noncomputable def nodalTangentSubmodule {p : ℕ} (M : CurvilinearDGMesh p) :
    Submodule ℝ (M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) where
  carrier := {W | ∀ m i j, W m i j ⬝ᵥ nodalSurfNormal M m i j = 0}
  zero_mem' _ _ _ := zero_dotProduct _
  add_mem' {W₁ W₂} h₁ h₂ m i j := by
    simp only [Pi.add_apply, add_dotProduct, h₁ m i j, h₂ m i j, add_zero]
  smul_mem' c {W} h m i j := by
    simp only [Pi.smul_apply, smul_dotProduct, h m i j, smul_zero]

/-- Membership criterion for `nodalTangentSubmodule`. -/
@[simp, grind =]
theorem mem_nodalTangentSubmodule_iff {p : ℕ} (M : CurvilinearDGMesh p)
    (W : M.Elem → Fin (p + 1) → Fin (p + 1) → (Fin 3 → ℝ)) :
    W ∈ nodalTangentSubmodule M ↔ ∀ m i j, W m i j ⬝ᵥ nodalSurfNormal M m i j = 0 := by rfl

/-- **Collocated frame-independence of $V$**: for every `IsTangentFrame M v₁ v₂`, GLL nodal
evaluation gives a canonical linear isomorphism onto `nodalTangentSubmodule M`. -/
@[expose] noncomputable def dgVectorNodalEquivWithFrame {p : ℕ} (M : CurvilinearDGMesh p)
    {v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)} (hfr : IsTangentFrame M v₁ v₂) :
    dgVectorSpaceWithFrame M v₁ v₂ ≃ₗ[ℝ] nodalTangentSubmodule M where
  toFun w := ⟨fun m i j ↦ w.1 m (gllPhysNode M m i j), fun m i j ↦ by
    simpa only [surfNormalField, refMap_gllPhysNode, nodalSurfNormal] using
      w.2.1 m (gllPhysNode M m i j)⟩
  invFun W := ⟨fun m x ↦
      gllExpandLin p (fun i j ↦ W.1 m i j ⬝ᵥ v₁ m (gllPhysNode M m i j)) (M.refMap m x.1) •
        dualTangent1 (v₁ m x) (v₂ m x) (surfNormalField M m x) +
      gllExpandLin p (fun i j ↦ W.1 m i j ⬝ᵥ v₂ m (gllPhysNode M m i j)) (M.refMap m x.1) •
        dualTangent2 (v₁ m x) (v₂ m x) (surfNormalField M m x), by
    have hp : ∀ m x,
        dualTangent1 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ surfNormalField M m x = 0 ∧
        dualTangent2 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ surfNormalField M m x = 0 ∧
        dualTangent1 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ v₁ m x = 1 ∧
        dualTangent1 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ v₂ m x = 0 ∧
        dualTangent2 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ v₁ m x = 0 ∧
        dualTangent2 (v₁ m x) (v₂ m x) (surfNormalField M m x) ⬝ᵥ v₂ m x = 1 := fun m x ↦ by
      have hfx := hfr m x
      exact dualTangent_props hfx.1 hfx.2.1
        (elemUnitNormal_dot_self (M.cross_ne_zero m (refMap_mem_refSquare_and_inv M m x).1))
        hfx.2.2
    refine ⟨fun m x ↦ ?_,
      fun m ↦ ⟨gllExpandLin p (fun i j ↦ W.1 m i j ⬝ᵥ v₁ m (gllPhysNode M m i j)),
        ⟨fun i j ↦ W.1 m i j ⬝ᵥ v₁ m (gllPhysNode M m i j), rfl⟩, fun x ↦ ?_⟩,
      fun m ↦ ⟨gllExpandLin p (fun i j ↦ W.1 m i j ⬝ᵥ v₂ m (gllPhysNode M m i j)),
        ⟨fun i j ↦ W.1 m i j ⬝ᵥ v₂ m (gllPhysNode M m i j), rfl⟩, fun x ↦ ?_⟩⟩
    · simp only [add_dotProduct, smul_dotProduct, (hp m x).1, (hp m x).2.1, smul_zero, add_zero]
    · simp only [add_dotProduct, smul_dotProduct, (hp m x).2.2.1, (hp m x).2.2.2.2.1,
        smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [add_dotProduct, smul_dotProduct, (hp m x).2.2.2.1, (hp m x).2.2.2.2.2,
        smul_eq_mul, mul_zero, mul_one, zero_add]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv w := by
    ext m x k
    have hfx := hfr m x
    have hrec := tangent_reconstruct_dual hfx.1 hfx.2.1
      (elemUnitNormal_dot_self (M.cross_ne_zero m (refMap_mem_refSquare_and_inv M m x).1))
      hfx.2.2 (w.2.1 m x)
    have h1 := dgScalar_eq_sum_gllBasis2D M ⟨_, w.2.2.1⟩ m x
    have h2 := dgScalar_eq_sum_gllBasis2D M ⟨_, w.2.2.2⟩ m x
    simp only [nodalScalar_apply] at h1 h2
    change (gllExpandLin p (fun i j ↦ w.1 m (gllPhysNode M m i j) ⬝ᵥ v₁ m (gllPhysNode M m i j))
          (M.refMap m x.1) • dualTangent1 (v₁ m x) (v₂ m x) (surfNormalField M m x) +
        gllExpandLin p (fun i j ↦ w.1 m (gllPhysNode M m i j) ⬝ᵥ v₂ m (gllPhysNode M m i j))
          (M.refMap m x.1) • dualTangent2 (v₁ m x) (v₂ m x) (surfNormalField M m x)) k =
      w.1 m x k
    rw [gllExpandLin_apply, gllExpandLin_apply, ← h1, ← h2, ← hrec]
  right_inv W := by
    ext m i j k
    have hfx := hfr m (gllPhysNode M m i j)
    have hW_tan : W.1 m i j ⬝ᵥ surfNormalField M m (gllPhysNode M m i j) = 0 := by
      simpa only [surfNormalField, refMap_gllPhysNode, nodalSurfNormal_def] using W.2 m i j
    have hrec := tangent_reconstruct_dual hfx.1 hfx.2.1
      (elemUnitNormal_dot_self (M.cross_ne_zero m
        (refMap_mem_refSquare_and_inv M m (gllPhysNode M m i j)).1))
      hfx.2.2 hW_tan
    change (gllExpandLin p (fun i' j' ↦ W.1 m i' j' ⬝ᵥ v₁ m (gllPhysNode M m i' j'))
          (M.refMap m (gllPhysNode M m i j).1) •
          dualTangent1 (v₁ m (gllPhysNode M m i j)) (v₂ m (gllPhysNode M m i j))
            (surfNormalField M m (gllPhysNode M m i j)) +
        gllExpandLin p (fun i' j' ↦ W.1 m i' j' ⬝ᵥ v₂ m (gllPhysNode M m i' j'))
          (M.refMap m (gllPhysNode M m i j).1) •
          dualTangent2 (v₁ m (gllPhysNode M m i j)) (v₂ m (gllPhysNode M m i j))
            (surfNormalField M m (gllPhysNode M m i j))) k = W.1 m i j k
    rw [refMap_gllPhysNode, gllExpandLin_gllPoint2D, gllExpandLin_gllPoint2D, ← hrec]

/-- Canonical GLL nodal evaluation isomorphism on `dgVectorSpace M`. -/
@[expose] noncomputable def dgVectorNodalEquiv {p : ℕ} (M : CurvilinearDGMesh p) :
    dgVectorSpace M ≃ₗ[ℝ] nodalTangentSubmodule M :=
  dgVectorNodalEquivWithFrame M (isTangentFrame_contra M)

/-- Nodal vector array $\mathbf{w}_{ijm} = \mathbf{w}(r^{-1}(\xi_i, \eta_j; m))$ of $\mathbf{w}
\in V$. -/
@[expose] noncomputable def nodalVec {p : ℕ} (M : CurvilinearDGMesh p) (w : dgVectorSpace M)
    (m : M.Elem) (i j : Fin (p + 1)) : Fin 3 → ℝ :=
  w.1 m (gllPhysNode M m i j)

/-- Pointwise evaluation of `nodalVec` at GLL node `(i, j)` of element `m`. -/
@[simp, grind =]
theorem nodalVec_apply {p : ℕ} (M : CurvilinearDGMesh p) (w : dgVectorSpace M)
    (m : M.Elem) (i j : Fin (p + 1)) :
    nodalVec M w m i j = w.1 m (gllPhysNode M m i j)  := by rfl

/-- Evaluating `nodalVec` on `(dgVectorNodalEquiv M).symm W` recovers `W.1`. -/
@[simp, grind =]
theorem nodalVec_dgVectorNodalEquiv_symm {p : ℕ} (M : CurvilinearDGMesh p)
    (W : nodalTangentSubmodule M) :
    nodalVec M ((dgVectorNodalEquiv M).symm W) = W.1 :=
  congrArg Subtype.val ((dgVectorNodalEquiv M).apply_symm_apply W)

/-- Every vector $\mathbf{w} \in V$ is orthogonal to `nodalSurfNormal` at every GLL node. -/
theorem nodalVec_dot_nodalSurfNormal {p : ℕ} (M : CurvilinearDGMesh p) (w : dgVectorSpace M)
    (m : M.Elem) (i j : Fin (p + 1)) :
    nodalVec M w m i j ⬝ᵥ nodalSurfNormal M m i j = 0 :=
  (dgVectorNodalEquiv M w).2 m i j

/-- Canonical collocated change-of-frame linear isomorphism between `dgVectorSpaceWithFrame M v₁ v₂`
and `dgVectorSpace M` preserving physical vector values at all GLL collocation nodes. -/
noncomputable def dgVectorSpaceFrameEquiv {p : ℕ} (M : CurvilinearDGMesh p)
    {v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)} (hfr : IsTangentFrame M v₁ v₂) :
    dgVectorSpaceWithFrame M v₁ v₂ ≃ₗ[ℝ] dgVectorSpace M :=
  (dgVectorNodalEquivWithFrame M hfr).trans (dgVectorNodalEquiv M).symm

/-- `dgVectorSpaceFrameEquiv` preserves physical vector values at every GLL collocation node. -/
theorem nodalVec_dgVectorSpaceFrameEquiv {p : ℕ} (M : CurvilinearDGMesh p)
    {v₁ v₂ : ∀ m : M.Elem, ElemDomain M m → (Fin 3 → ℝ)} (hfr : IsTangentFrame M v₁ v₂)
    (w : dgVectorSpaceWithFrame M v₁ v₂) (m : M.Elem) (i j : Fin (p + 1)) :
    nodalVec M (dgVectorSpaceFrameEquiv M hfr w) m i j = w.1 m (gllPhysNode M m i j) := by
  change nodalVec M ((dgVectorNodalEquiv M).symm (dgVectorNodalEquivWithFrame M hfr w)) m i j = _
  rw [nodalVec_dgVectorNodalEquiv_symm]
  rfl

end Papers.arxiv_2310_16237
