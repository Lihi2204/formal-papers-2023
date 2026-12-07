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

public import PaperLib.NumericalAnalysis.SummationByParts.CurvilinearTensor
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Reference GLL Space, Curvilinear Surface Bases, and Conforming Quadrilateral Mesh

Formalization of the two-dimensional Gauss–Lobatto–Legendre (GLL) Lagrange polynomial space on the
reference square $[-1, 1]^2$, covariant and contravariant curvilinear surface tangent bases,
boundary arc-length metric factors and outward conormals, and conforming periodic quadrilateral
meshes for `arXiv:2310.16237v3`, proved under standard Lean axioms.

## Main declarations

- **Reference GLL polynomial space** (`refSquare`, `gllPoint2D`, `gllBasis2D`, `gllExpandLin`,
  `refPolySpace`, `gllBasis2D_gllPoint2D`, `sum_gllBasis2D`, `one_mem_refPolySpace`,
  `refPolyNodalEquiv`): tensor-product Lagrange polynomial space $P_p$ on $[-1, 1]^2$ collocated at
  $(p + 1) \times (p + 1)$ GLL nodes and its canonical nodal evaluation isomorphism.
- **Curvilinear surface bases and boundary geometry** (`covVec1`, `covVec2`, `elemJacobian`,
  `elemUnitNormal`, `contraVec1`, `contraVec2`, `outwardConormal`, `edgeMetricFactor`,
  `bdryUnitTangent`): covariant and contravariant tangent vectors, Jacobian $J = |\mathbf{g}_1
  \times \mathbf{g}_2|$, unit surface normal $\mathbf{k}$, duality and tangent-plane reconstruction
  identities, outward edge conormals, arc-length metric factors, and metric-conormal identities.
- **Conforming periodic curvilinear mesh** (`bdryRefIdx`, `bdryRefPoint`, `CurvilinearDGMesh`,
  `bdryPhysPoint`, `bdrySurfNormal`, `bdryMetricFactor`, `bdryConormal`, `bdryTangent`,
  `CurvilinearDGMesh.bdryTangent_seam`): quadrilateral manifold mesh in $\mathbb{R}^3$ (allowing
  periodic translation offsets across domain boundaries) with $C^1$ local parameterizations and
  involutive conforming seam pairings.

## Source correspondence

- Section 3.1 of `arXiv:2310.16237v3` (Spaces, Eqs. (37)–(39)): `refSquare`, `gllPoint2D`,
  `gllBasis2D`, `gllExpandLin`, `refPolySpace`, `refPolyNodalEquiv`, `CurvilinearDGMesh`.
- Section 3.2 of `arXiv:2310.16237v3` (Curvilinear basis vectors, Eqs. (41)–(43)): `covVec1`,
  `covVec2`, `elemJacobian`, `elemUnitNormal`, `contraVec1`, `contraVec2` (note: Eq. (42) prints
  subscript $\mathbf{g}_2 = \nabla\eta$ for the second contravariant vector $\mathbf{g}^2$).
- Section 3.3 of `arXiv:2310.16237v3` (Boundary geometry and seam pairings, Eq. (52),
  `main.tex:463–467`): `edgeMetricFactor`, `outwardConormal`, `bdryUnitTangent`, `bdryPhysPoint`,
  `bdrySurfNormal`, `bdryMetricFactor`, `bdryConormal`, `bdryTangent`,
  `CurvilinearDGMesh.bdryTangent_seam` (note: Eq. (52) writes $|\mathbf{g}_1|$ on the
  constant-$\xi$ edges and $|\mathbf{g}_2|$ on the constant-$\eta$ edges; `edgeMetricFactor` uses
  the physical arc-length factors $|\mathbf{g}_2|$ on $s = 0, 1$ and $|\mathbf{g}_1|$ on
  $s = 2, 3$, matching the metric-conormal identities).
-/

public section

namespace Papers.arxiv_2310_16237

open scoped Matrix
open NumericalAnalysis.DiscontinuousGalerkin
open NumericalAnalysis.SummationByParts

/-! ### Reference Square and Tensor-Product GLL Polynomial Space -/

/-- Reference square $[-1, 1]^2 \subset \mathbb{R}^2$. -/
@[expose] def refSquare : Set (Fin 2 → ℝ) :=
  {ξ : Fin 2 → ℝ | ξ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ξ 1 ∈ Set.Icc (-1 : ℝ) 1}

/-- Membership in `refSquare` holds iff both coordinates lie in $[-1, 1]$. -/
@[simp, grind =]
theorem mem_refSquare_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ refSquare ↔ ξ 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ ξ 1 ∈ Set.Icc (-1 : ℝ) 1  := by rfl

/-- Two-dimensional GLL collocation point $(\xi_i, \eta_j) \in [-1, 1]^2$. -/
noncomputable def gllPoint2D (p : ℕ) (i j : Fin (p + 1)) : Fin 2 → ℝ :=
  ![gllRefNodes p i, gllRefNodes p j]

/-- Definitional expansion of `gllPoint2D`. -/
theorem gllPoint2D_def (p : ℕ) (i j : Fin (p + 1)) :
    gllPoint2D p i j = ![gllRefNodes p i, gllRefNodes p j]  := by rfl

/-- First coordinate of `gllPoint2D p i j`. -/
@[simp, grind =]
theorem gllPoint2D_zero (p : ℕ) (i j : Fin (p + 1)) : gllPoint2D p i j 0 = gllRefNodes p i  := by
  rfl

/-- Second coordinate of `gllPoint2D p i j`. -/
@[simp, grind =]
theorem gllPoint2D_one (p : ℕ) (i j : Fin (p + 1)) : gllPoint2D p i j 1 = gllRefNodes p j  := by rfl

/-- Every 2D GLL collocation node lies in $[-1, 1]^2$. -/
theorem gllPoint2D_mem_refSquare (p : ℕ) (i j : Fin (p + 1)) : gllPoint2D p i j ∈ refSquare :=
  ⟨gllRefNodes_mem_Icc p i, gllRefNodes_mem_Icc p j⟩

/-- Tensor-product 2D GLL Lagrange basis function $\ell_i(\xi)\,\ell_j(\eta)$ on $\mathbb{R}^2$. -/
noncomputable def gllBasis2D (p : ℕ) (i j : Fin (p + 1)) (ξ : Fin 2 → ℝ) : ℝ :=
  tensorLagrange2D (gllRefNodes p) (gllRefNodes p) (i, j) (ξ 0) (ξ 1)

/-- Pointwise evaluation formula for `gllBasis2D` as a product of 1D Lagrange basis polynomials. -/
@[simp, grind =]
theorem gllBasis2D_apply (p : ℕ) (i j : Fin (p + 1)) (ξ : Fin 2 → ℝ) :
    gllBasis2D p i j ξ =
      (Lagrange.basis Finset.univ (gllRefNodes p) i).eval (ξ 0) *
        (Lagrange.basis Finset.univ (gllRefNodes p) j).eval (ξ 1)  := by rfl

/-- Cardinal Kronecker-delta interpolation property of `gllBasis2D` at `gllPoint2D`. -/
theorem gllBasis2D_gllPoint2D (p : ℕ) (i j k l : Fin (p + 1)) :
    gllBasis2D p i j (gllPoint2D p k l) = if i = k ∧ j = l then 1 else 0 := by
  have h := tensorLagrange2D_node (injective_gllRefNodes p) (injective_gllRefNodes p) (i, j) (k, l)
  simpa only [gllBasis2D, gllPoint2D_zero, gllPoint2D_one, Prod.mk.injEq] using h

/-- Partition of unity $\sum_{i, j} \ell_i(\xi)\,\ell_j(\eta) = 1$ for `gllBasis2D`. -/
theorem sum_gllBasis2D (p : ℕ) (ξ : Fin 2 → ℝ) :
    (∑ i : Fin (p + 1), ∑ j : Fin (p + 1), gllBasis2D p i j ξ) = 1 := by
  have h := sum_tensorLagrange2D (injective_gllRefNodes p) (injective_gllRefNodes p) (ξ 0) (ξ 1)
  rwa [Fintype.sum_prod_type] at h

/-- Linear map expanding $(p + 1) \times (p + 1)$ nodal values in the 2D GLL Lagrange basis. -/
@[expose] noncomputable def gllExpandLin (p : ℕ) :
    (Fin (p + 1) → Fin (p + 1) → ℝ) →ₗ[ℝ] ((Fin 2 → ℝ) → ℝ) where
  toFun c ξ := ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), c i j * gllBasis2D p i j ξ
  map_add' c₁ c₂ := by ext ξ; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a c := by
    ext ξ; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

/-- Pointwise expansion formula for `gllExpandLin`. -/
theorem gllExpandLin_apply (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) (ξ : Fin 2 → ℝ) :
    gllExpandLin p c ξ = ∑ i : Fin (p + 1), ∑ j : Fin (p + 1), c i j * gllBasis2D p i j ξ  := by rfl

/-- Evaluating `gllExpandLin p c` at `gllPoint2D p k l` recovers `c k l`. -/
@[simp, grind =]
theorem gllExpandLin_gllPoint2D (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) (k l : Fin (p + 1)) :
    gllExpandLin p c (gllPoint2D p k l) = c k l := by
  have h := nodalExpansion2D_node (injective_gllRefNodes p) (injective_gllRefNodes p)
    (fun ij ↦ c ij.1 ij.2) (k, l)
  rwa [nodalExpansion2D_apply, Fintype.sum_prod_type] at h

/-- Expanding a constant nodal array reproduces the constant function on $\mathbb{R}^2$. -/
theorem gllExpandLin_const (p : ℕ) (a : ℝ) : gllExpandLin p (fun _ _ ↦ a) = fun _ ↦ a := by
  ext ξ; simp only [gllExpandLin_apply, ← Finset.mul_sum, sum_gllBasis2D, mul_one]

/-- Reference tensor-product polynomial space $P_p = \mathrm{span}_{i,j} \ell_i(\xi)\ell_j(\eta)$.
-/
@[expose] noncomputable def refPolySpace (p : ℕ) : Submodule ℝ ((Fin 2 → ℝ) → ℝ) :=
  LinearMap.range (gllExpandLin p)

/-- Membership in `refPolySpace p` holds iff the function is in the range of `gllExpandLin p`. -/
@[simp, grind =]
theorem mem_refPolySpace_iff (p : ℕ) (q : (Fin 2 → ℝ) → ℝ) :
    q ∈ refPolySpace p ↔ ∃ c : Fin (p + 1) → Fin (p + 1) → ℝ, gllExpandLin p c = q  := by rfl

/-- Constant functions belong to `refPolySpace p` for every polynomial order $p$. -/
theorem const_mem_refPolySpace (p : ℕ) (a : ℝ) : (fun _ : Fin 2 → ℝ ↦ a) ∈ refPolySpace p :=
  ⟨fun _ _ ↦ a, gllExpandLin_const p a⟩

/-- The constant function $1$ belongs to `refPolySpace p` for every polynomial order $p$. -/
theorem one_mem_refPolySpace (p : ℕ) : (1 : (Fin 2 → ℝ) → ℝ) ∈ refPolySpace p :=
  const_mem_refPolySpace p 1

/-- Any function in `refPolySpace p` is uniquely determined by its values at `gllPoint2D p`. -/
theorem eq_gllExpandLin_of_mem_refPolySpace {p : ℕ} {q : (Fin 2 → ℝ) → ℝ}
    (hq : q ∈ refPolySpace p) :
    gllExpandLin p (fun i j ↦ q (gllPoint2D p i j)) = q := by
  obtain ⟨c, rfl⟩ := hq
  congr 1; ext i j; exact gllExpandLin_gllPoint2D p c i j

/-- Canonical linear isomorphism between $P_p$ and $(p + 1) \times (p + 1)$ GLL nodal arrays. -/
noncomputable def refPolyNodalEquiv (p : ℕ) :
    refPolySpace p ≃ₗ[ℝ] (Fin (p + 1) → Fin (p + 1) → ℝ) where
  toFun q i j := q.1 (gllPoint2D p i j)
  invFun c := ⟨gllExpandLin p c, c, rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv q := Subtype.ext (eq_gllExpandLin_of_mem_refPolySpace q.2)
  right_inv c := by ext i j; exact gllExpandLin_gllPoint2D p c i j

/-- Forward evaluation of `refPolyNodalEquiv` at node `(i, j)`. -/
@[simp, grind =]
theorem refPolyNodalEquiv_apply (p : ℕ) (q : refPolySpace p) (i j : Fin (p + 1)) :
    refPolyNodalEquiv p q i j = q.1 (gllPoint2D p i j)  := by rfl

/-- Underlying function of `(refPolyNodalEquiv p).symm c` equals `gllExpandLin p c`. -/
@[simp, grind =]
theorem refPolyNodalEquiv_symm_coe (p : ℕ) (c : Fin (p + 1) → Fin (p + 1) → ℝ) :
    ((refPolyNodalEquiv p).symm c : (Fin 2 → ℝ) → ℝ) = gllExpandLin p c  := by rfl

/-! ### Curvilinear Covariant/Contravariant Surface Bases and Boundary Geometry -/

/-- First covariant basis vector $\mathbf{g}_1 = \partial \mathbf{x} / \partial \xi$. -/
@[expose] noncomputable def covVec1 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ fderiv ℝ (fun s ↦ rInv s k) ξ (Pi.single 0 1)

/-- Component evaluation of `covVec1`. -/
@[simp, grind =]
theorem covVec1_apply (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) (k : Fin 3) :
    covVec1 rInv ξ k = fderiv ℝ (fun s ↦ rInv s k) ξ (Pi.single 0 1)  := by rfl

/-- Second covariant basis vector $\mathbf{g}_2 = \partial \mathbf{x} / \partial \eta$. -/
@[expose] noncomputable def covVec2 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  fun k ↦ fderiv ℝ (fun s ↦ rInv s k) ξ (Pi.single 1 1)

/-- Component evaluation of `covVec2`. -/
@[simp, grind =]
theorem covVec2_apply (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) (k : Fin 3) :
    covVec2 rInv ξ k = fderiv ℝ (fun s ↦ rInv s k) ξ (Pi.single 1 1)  := by rfl

/-- Surface area Jacobian $J = |\mathbf{g}_1 \times \mathbf{g}_2|$. -/
@[expose] noncomputable def elemJacobian (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) : ℝ :=
  Real.sqrt (crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ⬝ᵥ
    crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ))

/-- Definitional expansion of `elemJacobian`. -/
theorem elemJacobian_def (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    elemJacobian rInv ξ =
      Real.sqrt (crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ⬝ᵥ
        crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ))  := by rfl

/-- Unit surface normal $\mathbf{k} = J^{-1} (\mathbf{g}_1 \times \mathbf{g}_2)$. -/
@[expose] noncomputable def elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    Fin 3 → ℝ :=
  (elemJacobian rInv ξ)⁻¹ • crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ)

/-- Definitional expansion of `elemUnitNormal`. -/
theorem elemUnitNormal_def (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    elemUnitNormal rInv ξ =
      (elemJacobian rInv ξ)⁻¹ • crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ)  := by rfl

/-- First contravariant tangent vector $\mathbf{g}^1 = J^{-1} (\mathbf{g}_2 \times \mathbf{k})$. -/
noncomputable def contraVec1 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (elemJacobian rInv ξ)⁻¹ • crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ)

/-- Definitional expansion of `contraVec1`. -/
theorem contraVec1_def (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec1 rInv ξ =
      (elemJacobian rInv ξ)⁻¹ • crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ)  := by rfl

/-- Second contravariant tangent vector $\mathbf{g}^2 = J^{-1} (\mathbf{k} \times \mathbf{g}_1)$. -/
noncomputable def contraVec2 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (elemJacobian rInv ξ)⁻¹ • crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ)

/-- Definitional expansion of `contraVec2`. -/
theorem contraVec2_def (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec2 rInv ξ =
      (elemJacobian rInv ξ)⁻¹ • crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ)  := by rfl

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

/-- Strict positivity of `elemJacobian` whenever $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$. -/
theorem elemJacobian_pos {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) : 0 < elemJacobian rInv ξ :=
  Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero_fin3 hcross)

/-- Squaring `elemJacobian` gives $|\mathbf{g}_1 \times \mathbf{g}_2|^2$. -/
theorem elemJacobian_sq (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    elemJacobian rInv ξ ^ 2 =
      crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ⬝ᵥ
        crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) :=
  Real.sq_sqrt (dotProduct_self_nonneg_fin3 _)

/-- Unit length $\mathbf{k} \cdot \mathbf{k} = 1$ of `elemUnitNormal` when nondegenerate. -/
theorem elemUnitNormal_dot_self {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) :
    elemUnitNormal rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 1 := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  rw [elemUnitNormal_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← elemJacobian_sq]
  field_simp [hJ]

/-- Orthogonality $\mathbf{g}_1 \cdot \mathbf{k} = 0$. -/
theorem covVec1_dot_elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    covVec1 rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
  rw [elemUnitNormal_def, dotProduct_smul, dot_self_cross, smul_zero]

/-- Orthogonality $\mathbf{g}_2 \cdot \mathbf{k} = 0$. -/
theorem covVec2_dot_elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    covVec2 rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
  rw [elemUnitNormal_def, dotProduct_smul, dot_cross_self, smul_zero]

/-- Orthogonality $\mathbf{g}^1 \cdot \mathbf{k} = 0$. -/
theorem contraVec1_dot_elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec1 rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
  rw [contraVec1_def, smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]

/-- Orthogonality $\mathbf{g}^2 \cdot \mathbf{k} = 0$. -/
theorem contraVec2_dot_elemUnitNormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec2 rInv ξ ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
  rw [contraVec2_def, smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]

/-- Duality $\mathbf{g}^1 \cdot \mathbf{g}_1 = 1$ when $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$. -/
theorem contraVec1_dot_covVec1 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) :
    contraVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ = 1 := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  rw [contraVec1_def, elemUnitNormal_def, map_smul, dotProduct_comm, dotProduct_smul,
    dotProduct_smul, ← triple_product_permutation, ← elemJacobian_sq, smul_eq_mul, smul_eq_mul]
  field_simp [hJ]

/-- Duality $\mathbf{g}^1 \cdot \mathbf{g}_2 = 0$. -/
theorem contraVec1_dot_covVec2 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec1 rInv ξ ⬝ᵥ covVec2 rInv ξ = 0 := by
  rw [contraVec1_def, dotProduct_comm, dotProduct_smul, dot_self_cross, smul_zero]

/-- Duality $\mathbf{g}^2 \cdot \mathbf{g}_1 = 0$. -/
theorem contraVec2_dot_covVec1 (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    contraVec2 rInv ξ ⬝ᵥ covVec1 rInv ξ = 0 := by
  rw [contraVec2_def, dotProduct_comm, dotProduct_smul, dot_cross_self, smul_zero]

/-- Duality $\mathbf{g}^2 \cdot \mathbf{g}_2 = 1$ when $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$. -/
theorem contraVec2_dot_covVec2 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) :
    contraVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ = 1 := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  rw [contraVec2_def, elemUnitNormal_def, LinearMap.map_smul₂, dotProduct_comm, dotProduct_smul,
    dotProduct_smul, triple_product_permutation, ← elemJacobian_sq, smul_eq_mul, smul_eq_mul]
  field_simp [hJ]

/-- Nonvanishing cross product $\mathbf{g}^1 \times \mathbf{g}^2 \ne 0$ of contravariant vectors. -/
theorem crossProduct_contraVec_ne_zero {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) :
    crossProduct (contraVec1 rInv ξ) (contraVec2 rInv ξ) ≠ 0 := by
  intro h0
  have hd : elemUnitNormal rInv ξ ⬝ᵥ crossProduct (contraVec1 rInv ξ) (contraVec2 rInv ξ) =
      (elemJacobian rInv ξ)⁻¹ := by
    have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
    have hdotk : covVec2 rInv ξ ⬝ᵥ crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ) =
        elemJacobian rInv ξ := by
      rw [triple_product_permutation, elemUnitNormal_def, smul_dotProduct, ← elemJacobian_sq,
        smul_eq_mul]
      field_simp [hJ]
    rw [contraVec1_def, contraVec2_def, LinearMap.map_smul₂, map_smul, dotProduct_smul,
      dotProduct_smul, triple_product_permutation, cross_dot_cross,
      covVec2_dot_elemUnitNormal, elemUnitNormal_dot_self hcross, hdotk, smul_eq_mul, smul_eq_mul]
    field_simp [hJ]; ring
  rw [h0, dotProduct_zero] at hd
  exact (inv_ne_zero (elemJacobian_pos hcross).ne') hd.symm

/-- Reconstruction of any tangent vector $\mathbf{v}$ ($\mathbf{v} \cdot \mathbf{k} = 0$) in the
covariant basis: $\mathbf{v} = (\mathbf{v} \cdot \mathbf{g}^1)\mathbf{g}_1 +
(\mathbf{v} \cdot \mathbf{g}^2)\mathbf{g}_2$. -/
theorem tangent_eq_cov_comb {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0)
    {v : Fin 3 → ℝ} (hv : v ⬝ᵥ elemUnitNormal rInv ξ = 0) :
    v = (v ⬝ᵥ contraVec1 rInv ξ) • covVec1 rInv ξ +
        (v ⬝ᵥ contraVec2 rInv ξ) • covVec2 rInv ξ := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  have hnk : elemUnitNormal rInv ξ ⬝ᵥ crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) =
      elemJacobian rInv ξ := by
    rw [elemUnitNormal_def, smul_dotProduct, ← elemJacobian_sq, smul_eq_mul]; field_simp [hJ]
  have hvn : v ⬝ᵥ crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) = 0 := by
    have h1 : elemUnitNormal rInv ξ =
        (elemJacobian rInv ξ)⁻¹ • crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ)  := by rfl
    rw [h1, dotProduct_smul, smul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hJ)
  have hexp := vec3_basis_expansion (a := covVec1 rInv ξ) (b := covVec2 rInv ξ)
    (n := elemUnitNormal rInv ξ) (by rw [hnk]; exact hJ) v
  rw [hnk, hvn, zero_div, zero_smul, add_zero] at hexp
  rw [contraVec1_def, contraVec2_def, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    inv_mul_eq_div, inv_mul_eq_div]
  exact hexp

/-- Reconstruction of any tangent vector $\mathbf{v}$ ($\mathbf{v} \cdot \mathbf{k} = 0$) in the
contravariant basis: $\mathbf{v} = (\mathbf{v} \cdot \mathbf{g}_1)\mathbf{g}^1 +
(\mathbf{v} \cdot \mathbf{g}_2)\mathbf{g}^2$. -/
theorem tangent_eq_contra_comb {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0)
    {v : Fin 3 → ℝ} (hv : v ⬝ᵥ elemUnitNormal rInv ξ = 0) :
    v = (v ⬝ᵥ covVec1 rInv ξ) • contraVec1 rInv ξ +
        (v ⬝ᵥ covVec2 rInv ξ) • contraVec2 rInv ξ := by
  set w := (v ⬝ᵥ covVec1 rInv ξ) • contraVec1 rInv ξ +
    (v ⬝ᵥ covVec2 rInv ξ) • contraVec2 rInv ξ
  have hw : w ⬝ᵥ elemUnitNormal rInv ξ = 0 := by
    simp only [w, add_dotProduct, smul_dotProduct, contraVec1_dot_elemUnitNormal,
      contraVec2_dot_elemUnitNormal, smul_zero, add_zero]
  have hd1 : (v - w) ⬝ᵥ covVec1 rInv ξ = 0 := by
    simp only [w, sub_dotProduct, add_dotProduct, smul_dotProduct, contraVec1_dot_covVec1 hcross,
      contraVec2_dot_covVec1, smul_eq_mul, mul_one, mul_zero, add_zero, sub_self]
  have hd2 : (v - w) ⬝ᵥ covVec2 rInv ξ = 0 := by
    simp only [w, sub_dotProduct, add_dotProduct, smul_dotProduct, contraVec1_dot_covVec2,
      contraVec2_dot_covVec2 hcross, smul_eq_mul, mul_zero, mul_one, zero_add, sub_self]
  have hdk : (v - w) ⬝ᵥ elemUnitNormal rInv ξ = 0 := by rw [sub_dotProduct, hv, hw, sub_zero]
  have hrec := tangent_eq_cov_comb hcross hdk
  have hnorm : (v - w) ⬝ᵥ (v - w) = 0 := by
    calc
      (v - w) ⬝ᵥ (v - w)
        = (v - w) ⬝ᵥ (((v - w) ⬝ᵥ contraVec1 rInv ξ) • covVec1 rInv ξ +
            ((v - w) ⬝ᵥ contraVec2 rInv ξ) • covVec2 rInv ξ) := congrArg ((v - w) ⬝ᵥ ·) hrec
      _ = 0 := by
            rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hd1, hd2, smul_zero, smul_zero,
              add_zero]
  have hzero : v - w = 0 := by
    by_contra hne; exact (dotProduct_self_pos_of_ne_zero_fin3 hne).ne' hnorm
  exact sub_eq_zero.mp hzero

/-- Edge arc-length metric factor $|\mathbf{g}_\perp|$ along boundary side $s \in \mathrm{Fin}\;4$:
$|\mathbf{g}_2|$ on $s = 0, 1$ ($\xi = \pm 1$) and $|\mathbf{g}_1|$ on $s = 2, 3$ ($\eta = \pm 1$).
-/
@[expose] noncomputable def edgeMetricFactor (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (s : Fin 4)
    (ξ : Fin 2 → ℝ) : ℝ :=
  match s with
  | 0 => Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ)
  | 1 => Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ)
  | 2 => Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ)
  | 3 => Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ)

/-- `edgeMetricFactor` on side $s = 0$ ($\xi = +1$) equals $|\mathbf{g}_2|$. -/
@[simp, grind =]
theorem edgeMetricFactor_zero (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    edgeMetricFactor rInv 0 ξ = Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ)  := by rfl

/-- `edgeMetricFactor` on side $s = 1$ ($\xi = -1$) equals $|\mathbf{g}_2|$. -/
@[simp, grind =]
theorem edgeMetricFactor_one (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    edgeMetricFactor rInv 1 ξ = Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ)  := by rfl

/-- `edgeMetricFactor` on side $s = 2$ ($\eta = +1$) equals $|\mathbf{g}_1|$. -/
@[simp, grind =]
theorem edgeMetricFactor_two (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    edgeMetricFactor rInv 2 ξ = Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ)  := by rfl

/-- `edgeMetricFactor` on side $s = 3$ ($\eta = -1$) equals $|\mathbf{g}_1|$. -/
@[simp, grind =]
theorem edgeMetricFactor_three (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    edgeMetricFactor rInv 3 ξ = Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ)  := by rfl

/-- Outward unit tangent-plane conormal $\mathbf{n}$ along boundary side $s \in \mathrm{Fin}\;4$:
$\pm |\mathbf{g}_2|^{-1}(\mathbf{g}_2 \times \mathbf{k})$ on $s = 0, 1$ ($\xi = \pm 1$) and
$\pm |\mathbf{g}_1|^{-1}(\mathbf{k} \times \mathbf{g}_1)$ on $s = 2, 3$ ($\eta = \pm 1$). -/
@[expose] noncomputable def outwardConormal (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (s : Fin 4)
    (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  match s with
  | 0 => (Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ))⁻¹ •
      crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ)
  | 1 => -((Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ))⁻¹ •
      crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ))
  | 2 => (Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ))⁻¹ •
      crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ)
  | 3 => -((Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ))⁻¹ •
      crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ))

/-- `outwardConormal` formula on side $s = 0$ ($\xi = +1$). -/
@[simp, grind =]
theorem outwardConormal_zero (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    outwardConormal rInv 0 ξ =
      (Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ))⁻¹ •
        crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ)  := by rfl

/-- `outwardConormal` formula on side $s = 1$ ($\xi = -1$). -/
@[simp, grind =]
theorem outwardConormal_one (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    outwardConormal rInv 1 ξ =
      -((Real.sqrt (covVec2 rInv ξ ⬝ᵥ covVec2 rInv ξ))⁻¹ •
        crossProduct (covVec2 rInv ξ) (elemUnitNormal rInv ξ))  := by rfl

/-- `outwardConormal` formula on side $s = 2$ ($\eta = +1$). -/
@[simp, grind =]
theorem outwardConormal_two (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    outwardConormal rInv 2 ξ =
      (Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ))⁻¹ •
        crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ)  := by rfl

/-- `outwardConormal` formula on side $s = 3$ ($\eta = -1$). -/
@[simp, grind =]
theorem outwardConormal_three (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (ξ : Fin 2 → ℝ) :
    outwardConormal rInv 3 ξ =
      -((Real.sqrt (covVec1 rInv ξ ⬝ᵥ covVec1 rInv ξ))⁻¹ •
        crossProduct (elemUnitNormal rInv ξ) (covVec1 rInv ξ))  := by rfl

/-- Counter-clockwise oriented unit boundary tangent $\mathbf{t} = \mathbf{n} \times \mathbf{k}$. -/
noncomputable def bdryUnitTangent (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (s : Fin 4)
    (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  crossProduct (outwardConormal rInv s ξ) (elemUnitNormal rInv ξ)

private theorem covVec1_ne_zero_of_cross {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) : covVec1 rInv ξ ≠ 0 :=
  fun h0 ↦ by rw [h0, map_zero, LinearMap.zero_apply] at hcross; exact hcross rfl

private theorem covVec2_ne_zero_of_cross {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) : covVec2 rInv ξ ≠ 0 :=
  fun h0 ↦ by rw [h0, map_zero] at hcross; exact hcross rfl

/-- Strict positivity of `edgeMetricFactor` when $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$. -/
theorem edgeMetricFactor_pos {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (s : Fin 4) :
    0 < edgeMetricFactor rInv s ξ := by
  fin_cases s
  · exact Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero_fin3 (covVec2_ne_zero_of_cross hcross))
  · exact Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero_fin3 (covVec2_ne_zero_of_cross hcross))
  · exact Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero_fin3 (covVec1_ne_zero_of_cross hcross))
  · exact Real.sqrt_pos.mpr (dotProduct_self_pos_of_ne_zero_fin3 (covVec1_ne_zero_of_cross hcross))

/-- Metric-conormal identity on right edge ($s = 0$, $\xi = +1$):
$J (\mathbf{w} \cdot \mathbf{g}^1) = |\mathbf{g}_2| (\mathbf{w} \cdot \mathbf{n}_0)$. -/
theorem jacobian_mul_contraVec1_eq_edge0 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (w : Fin 3 → ℝ) :
    elemJacobian rInv ξ * (w ⬝ᵥ contraVec1 rInv ξ) =
      edgeMetricFactor rInv 0 ξ * (w ⬝ᵥ outwardConormal rInv 0 ξ) := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  have hg2 : edgeMetricFactor rInv 0 ξ ≠ 0 := (edgeMetricFactor_pos hcross 0).ne'
  rw [contraVec1_def, outwardConormal_zero, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← edgeMetricFactor_zero]
  field_simp [hJ, hg2]

/-- Metric-conormal identity on left edge ($s = 1$, $\xi = -1$):
$-J (\mathbf{w} \cdot \mathbf{g}^1) = |\mathbf{g}_2| (\mathbf{w} \cdot \mathbf{n}_1)$. -/
theorem neg_jacobian_mul_contraVec1_eq_edge1 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (w : Fin 3 → ℝ) :
    -(elemJacobian rInv ξ * (w ⬝ᵥ contraVec1 rInv ξ)) =
      edgeMetricFactor rInv 1 ξ * (w ⬝ᵥ outwardConormal rInv 1 ξ) := by
  rw [jacobian_mul_contraVec1_eq_edge0 hcross, edgeMetricFactor_zero, ← edgeMetricFactor_one,
    outwardConormal_one, ← outwardConormal_zero, dotProduct_neg, mul_neg]

/-- Metric-conormal identity on top edge ($s = 2$, $\eta = +1$):
$J (\mathbf{w} \cdot \mathbf{g}^2) = |\mathbf{g}_1| (\mathbf{w} \cdot \mathbf{n}_2)$. -/
theorem jacobian_mul_contraVec2_eq_edge2 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (w : Fin 3 → ℝ) :
    elemJacobian rInv ξ * (w ⬝ᵥ contraVec2 rInv ξ) =
      edgeMetricFactor rInv 2 ξ * (w ⬝ᵥ outwardConormal rInv 2 ξ) := by
  have hJ : elemJacobian rInv ξ ≠ 0 := (elemJacobian_pos hcross).ne'
  have hg1 : edgeMetricFactor rInv 2 ξ ≠ 0 := (edgeMetricFactor_pos hcross 2).ne'
  rw [contraVec2_def, outwardConormal_two, dotProduct_smul, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← edgeMetricFactor_two]
  field_simp [hJ, hg1]

/-- Metric-conormal identity on bottom edge ($s = 3$, $\eta = -1$):
$-J (\mathbf{w} \cdot \mathbf{g}^2) = |\mathbf{g}_1| (\mathbf{w} \cdot \mathbf{n}_3)$. -/
theorem neg_jacobian_mul_contraVec2_eq_edge3 {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)} {ξ : Fin 2 → ℝ}
    (hcross : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0) (w : Fin 3 → ℝ) :
    -(elemJacobian rInv ξ * (w ⬝ᵥ contraVec2 rInv ξ)) =
      edgeMetricFactor rInv 3 ξ * (w ⬝ᵥ outwardConormal rInv 3 ξ) := by
  rw [jacobian_mul_contraVec2_eq_edge2 hcross, edgeMetricFactor_two, ← edgeMetricFactor_three,
    outwardConormal_three, ← outwardConormal_two, dotProduct_neg, mul_neg]

/-! ### Conforming Periodic Curvilinear Quadrilateral Mesh -/

/-- Reference 2D GLL index pair $(i, j)$ for node $j$ on boundary side $s \in \mathrm{Fin}\;4$:
$0 \mapsto (p, j)$, $1 \mapsto (0, j)$, $2 \mapsto (j, p)$, and $3 \mapsto (j, 0)$. -/
@[expose] def bdryRefIdx (p : ℕ) (s : Fin 4) (j : Fin (p + 1)) : Fin (p + 1) × Fin (p + 1) :=
  match s with
  | 0 => (Fin.last p, j)
  | 1 => (0, j)
  | 2 => (j, Fin.last p)
  | 3 => (j, 0)

/-- `bdryRefIdx` on side $s = 0$ ($\xi = +1$). -/
@[simp, grind =]
theorem bdryRefIdx_zero (p : ℕ) (j : Fin (p + 1)) : bdryRefIdx p 0 j = (Fin.last p, j)  := by rfl

/-- `bdryRefIdx` on side $s = 1$ ($\xi = -1$). -/
@[simp, grind =]
theorem bdryRefIdx_one (p : ℕ) (j : Fin (p + 1)) : bdryRefIdx p 1 j = (0, j)  := by rfl

/-- `bdryRefIdx` on side $s = 2$ ($\eta = +1$). -/
@[simp, grind =]
theorem bdryRefIdx_two (p : ℕ) (j : Fin (p + 1)) : bdryRefIdx p 2 j = (j, Fin.last p)  := by rfl

/-- `bdryRefIdx` on side $s = 3$ ($\eta = -1$). -/
@[simp, grind =]
theorem bdryRefIdx_three (p : ℕ) (j : Fin (p + 1)) : bdryRefIdx p 3 j = (j, 0)  := by rfl

/-- Reference 2D GLL point on boundary side $s \in \mathrm{Fin}\;4$ at boundary node $j$. -/
@[expose] noncomputable def bdryRefPoint (p : ℕ) (s : Fin 4) (j : Fin (p + 1)) : Fin 2 → ℝ :=
  gllPoint2D p (bdryRefIdx p s j).1 (bdryRefIdx p s j).2

/-- Definitional expansion of `bdryRefPoint`. -/
theorem bdryRefPoint_def (p : ℕ) (s : Fin 4) (j : Fin (p + 1)) :
    bdryRefPoint p s j = gllPoint2D p (bdryRefIdx p s j).1 (bdryRefIdx p s j).2  := by rfl

/-- Every boundary reference GLL point lies in `refSquare`. -/
theorem bdryRefPoint_mem_refSquare (p : ℕ) (s : Fin 4) (j : Fin (p + 1)) :
    bdryRefPoint p s j ∈ refSquare :=
  gllPoint2D_mem_refSquare p _ _

/-- Conforming closed/periodic curvilinear quadrilateral mesh in $\mathbb{R}^3$ for order-$p$
collocated DG-SEM (`seamOffset = 0` on closed embedded surfaces such as the cubed sphere, and equal
to the lattice period vector across unwrapped periodic planar boundaries). -/
structure CurvilinearDGMesh (p : ℕ) where
  /-- Finite index type of quadrilateral mesh elements. -/
  Elem : Type
  /-- Fintype instance on mesh elements. -/
  instFintype : Fintype Elem
  /-- Decidable equality on mesh elements. -/
  instDecidableEq : DecidableEq Elem
  /-- Nonemptiness of the element set. -/
  nonempty_elem : Nonempty Elem
  /-- Element-wise reference-to-physical map $r^{-1}(\cdot; m) : [-1, 1]^2 \to \mathbb{R}^3$. -/
  invRefMap : Elem → (Fin 2 → ℝ) → (Fin 3 → ℝ)
  /-- Element-wise physical-to-reference inverse map $r(\cdot; m) : \mathbb{R}^3 \to \mathbb{R}^2$.
  -/
  refMap : Elem → (Fin 3 → ℝ) → (Fin 2 → ℝ)
  /-- Smoothness $C^1$ of every element parameterization `invRefMap m`. -/
  contDiff_invRefMap (m : Elem) : ContDiff ℝ 1 (invRefMap m)
  /-- Left-inverse property $r(r^{-1}(\xi; m); m) = \xi$ on `refSquare`. -/
  left_inv_refMap (m : Elem) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ refSquare) :
    refMap m (invRefMap m ξ) = ξ
  /-- Nonvanishing surface normal cross product $\mathbf{g}_1 \times \mathbf{g}_2 \ne 0$ on
  `refSquare`. -/
  cross_ne_zero (m : Elem) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ refSquare) :
    crossProduct (covVec1 (invRefMap m) ξ) (covVec2 (invRefMap m) ξ) ≠ 0
  /-- Pairing map sending each directed element edge $(m, s)$ to its conforming neighbor edge. -/
  seam : Elem × Fin 4 → Elem × Fin 4
  /-- Boundary GLL node index bijection from edge $e$ to its paired edge `seam e`. -/
  nodeMap : Elem × Fin 4 → Fin (p + 1) → Fin (p + 1)
  /-- Periodic translation offset from edge $e$ to `seam e` (`0` on closed embedded surfaces). -/
  seamOffset : Elem × Fin 4 → Fin 3 → ℝ
  /-- Orientation tag selecting one `+`-side representative from each paired interface. -/
  isPlusSide : Elem × Fin 4 → Bool
  /-- Involutivity of the edge pairing `seam`. -/
  seam_involutive (e : Elem × Fin 4) : seam (seam e) = e
  /-- Absence of self-paired boundary edges. -/
  seam_ne_self (e : Elem × Fin 4) : seam e ≠ e
  /-- Paired edges carry opposite `+`/`-` interface tags. -/
  isPlusSide_seam (e : Elem × Fin 4) : isPlusSide (seam e) = !isPlusSide e
  /-- Involutivity of `nodeMap` across paired edges. -/
  nodeMap_involutive (e : Elem × Fin 4) (j : Fin (p + 1)) :
    nodeMap (seam e) (nodeMap e j) = j
  /-- Preservation of 1D GLL quadrature weights under `nodeMap`. -/
  weight_nodeMap (e : Elem × Fin 4) (j : Fin (p + 1)) :
    gllRefWeights p (nodeMap e j) = gllRefWeights p j
  /-- Antisymmetry of periodic translation offsets across paired edges. -/
  seamOffset_seam (e : Elem × Fin 4) : seamOffset (seam e) = -seamOffset e
  /-- Physical GLL boundary nodes match across paired edges up to `seamOffset`. -/
  seam_invRefMap_eq (e : Elem × Fin 4) (j : Fin (p + 1)) :
    invRefMap e.1 (bdryRefPoint p e.2 j) + seamOffset e =
      invRefMap (seam e).1 (bdryRefPoint p (seam e).2 (nodeMap e j))
  /-- Agreement of the unit surface normal $\mathbf{k}$ across paired boundary GLL nodes. -/
  seam_elemUnitNormal_eq (e : Elem × Fin 4) (j : Fin (p + 1)) :
    elemUnitNormal (invRefMap e.1) (bdryRefPoint p e.2 j) =
      elemUnitNormal (invRefMap (seam e).1) (bdryRefPoint p (seam e).2 (nodeMap e j))
  /-- Agreement of boundary arc-length metric factors across paired boundary GLL nodes. -/
  seam_edgeMetricFactor_eq (e : Elem × Fin 4) (j : Fin (p + 1)) :
    edgeMetricFactor (invRefMap e.1) e.2 (bdryRefPoint p e.2 j) =
      edgeMetricFactor (invRefMap (seam e).1) (seam e).2
        (bdryRefPoint p (seam e).2 (nodeMap e j))
  /-- Outward unit conormals are opposite across paired boundary GLL nodes. -/
  seam_outwardConormal_neg (e : Elem × Fin 4) (j : Fin (p + 1)) :
    outwardConormal (invRefMap (seam e).1) (seam e).2
        (bdryRefPoint p (seam e).2 (nodeMap e j)) =
      -outwardConormal (invRefMap e.1) e.2 (bdryRefPoint p e.2 j)

scoped[Papers.arxiv_2310_16237] attribute [instance] CurvilinearDGMesh.instFintype
scoped[Papers.arxiv_2310_16237] attribute [instance] CurvilinearDGMesh.instDecidableEq
scoped[Papers.arxiv_2310_16237] attribute [instance] CurvilinearDGMesh.nonempty_elem

/-- Physical boundary GLL node on edge $e = (m, s)$ at index $j$. -/
noncomputable def bdryPhysPoint {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : Fin 3 → ℝ :=
  M.invRefMap e.1 (bdryRefPoint p e.2 j)

/-- Definitional expansion of `bdryPhysPoint`. -/
theorem bdryPhysPoint_def {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : bdryPhysPoint M e j = M.invRefMap e.1 (bdryRefPoint p e.2 j)  := by rfl

/-- Unit manifold surface normal $\mathbf{k}$ on edge $e = (m, s)$ at boundary node $j$. -/
noncomputable def bdrySurfNormal {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : Fin 3 → ℝ :=
  elemUnitNormal (M.invRefMap e.1) (bdryRefPoint p e.2 j)

/-- Definitional expansion of `bdrySurfNormal`. -/
theorem bdrySurfNormal_def {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) :
    bdrySurfNormal M e j = elemUnitNormal (M.invRefMap e.1) (bdryRefPoint p e.2 j)  := by rfl

/-- Boundary arc-length metric factor $|\mathbf{g}_\perp|$ on edge $e = (m, s)$ at node $j$. -/
@[expose] noncomputable def bdryMetricFactor {p : ℕ} (M : CurvilinearDGMesh p)
    (e : M.Elem × Fin 4) (j : Fin (p + 1)) : ℝ :=
  edgeMetricFactor (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)

/-- Definitional expansion of `bdryMetricFactor`. -/
theorem bdryMetricFactor_def {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) :
    bdryMetricFactor M e j = edgeMetricFactor (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j) :=
  by rfl

/-- Outward unit conormal $\mathbf{n}$ on edge $e = (m, s)$ at boundary node $j$. -/
@[expose] noncomputable def bdryConormal {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : Fin 3 → ℝ :=
  outwardConormal (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)

/-- Definitional expansion of `bdryConormal`. -/
theorem bdryConormal_def {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) :
    bdryConormal M e j = outwardConormal (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)  := by rfl

/-- Oriented unit boundary tangent $\mathbf{t} = \mathbf{n} \times \mathbf{k}$ on edge $e$ at $j$.
-/
noncomputable def bdryTangent {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) : Fin 3 → ℝ :=
  bdryUnitTangent (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)

/-- Definitional expansion of `bdryTangent`. -/
theorem bdryTangent_def {p : ℕ} (M : CurvilinearDGMesh p) (e : M.Elem × Fin 4)
    (j : Fin (p + 1)) :
    bdryTangent M e j = bdryUnitTangent (M.invRefMap e.1) e.2 (bdryRefPoint p e.2 j)  := by rfl

namespace CurvilinearDGMesh

variable {p : ℕ} (M : CurvilinearDGMesh p)

/-- Conforming boundary node matching `bdryPhysPoint M e j + M.seamOffset e` across `M.seam e`. -/
theorem seam_point_eq (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdryPhysPoint M e j + M.seamOffset e = bdryPhysPoint M (M.seam e) (M.nodeMap e j) :=
  M.seam_invRefMap_eq e j

/-- Conforming equality of `bdrySurfNormal` across `M.seam e`. -/
theorem seam_unitNormal_eq (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdrySurfNormal M e j = bdrySurfNormal M (M.seam e) (M.nodeMap e j) :=
  M.seam_elemUnitNormal_eq e j

/-- Conforming equality of `bdryMetricFactor` across `M.seam e`. -/
theorem seam_metricFactor_eq (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdryMetricFactor M e j = bdryMetricFactor M (M.seam e) (M.nodeMap e j) :=
  M.seam_edgeMetricFactor_eq e j

/-- Opposite orientation of `bdryConormal` across `M.seam e`. -/
theorem seam_conormal_neg (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdryConormal M (M.seam e) (M.nodeMap e j) = -bdryConormal M e j :=
  M.seam_outwardConormal_neg e j

/-- Across any paired conforming seam, the oriented unit boundary tangents are opposite:
$\mathbf{t}(\mathrm{seam}(e), \mathrm{nodeMap}(e, j)) = -\mathbf{t}(e, j)$. -/
theorem bdryTangent_seam (e : M.Elem × Fin 4) (j : Fin (p + 1)) :
    bdryTangent M (M.seam e) (M.nodeMap e j) = -bdryTangent M e j := by
  change crossProduct (bdryConormal M (M.seam e) (M.nodeMap e j))
      (bdrySurfNormal M (M.seam e) (M.nodeMap e j)) =
    -crossProduct (bdryConormal M e j) (bdrySurfNormal M e j)
  rw [M.seam_conormal_neg e j, ← M.seam_unitNormal_eq e j, LinearMap.map_neg₂]

end CurvilinearDGMesh

end Papers.arxiv_2310_16237
