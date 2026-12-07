module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joannes Vermant, Klara Stokes, "Structural
   rigidity and flexibility using graphs of groups", arXiv:2305.07588 (v3),
   https://arxiv.org/abs/2305.07588v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Papers.arxiv_2305_07588.Defs
public import Papers.arxiv_2305_07588.Groupoid
public import Papers.arxiv_2305_07588.LieRigidity
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Functor
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Geometry.Manifold.Algebra.Quotient

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear

/-!
# Projective Subspace Configurations, Lie Structure of $PGL(n, \mathbb{R})$, and Duality

Formalizes Section 4.2 (`sec:proj`, L1155–1260) of Vermant and Stokes (`arXiv:2305.07588v3`):
orthogonal complement (`orthoComplement`), $PGL(n, \mathbb{R})$ subspace stabilizers
(`pglSubspaceStab`), the Lie group `PGLReal n` $\cong SL^{\pm}(n, \mathbb{R})/\{\pm I_n\}$
with Lie algebra $\mathfrak{sl}_n(\mathbb{R})$ (`pglRealLieEquivSL`), exact stabilizer codimensions
$k(n-k)$, $\ell(n-\ell)$, and $k(n-k) + (\ell-k)(n-\ell)$, general and $\mathbb{R}P^2$ Maxwell
bounds (`projectiveSubspace_maxwell_bound`, `projectivePlane_pointLine_maxwell_bound`), and
projective duality (`pglDualAut`, `map_pglDualAut_pglSubspaceStab`, `projectiveDualityFunctor`).

## Formalization Notes

None.
-/

public section

open CategoryTheory Manifold Matrix TauCeti.Lie
open scoped ContDiff InnerProductSpace LinearAlgebra.Projectivization Manifold Matrix
open scoped Matrix.Norms.Operator MatrixGroups Topology

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

namespace Papers.arxiv_2305_07588

/-! ### Orthogonal complement on $\mathbb{R}^n$ with respect to the standard inner product -/

section OrthoComplement

/-- The orthogonal complement $U^* = \{v \in \mathbb{R}^n \mid \langle v, x \rangle = 0\ \forall
x \in U\}$ with respect to the standard dot product on `Fin n → ℝ` (L1229). -/
def orthoComplement {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) where
  carrier := { v : Fin n → ℝ | ∀ x ∈ U, dotProduct v x = 0 }
  add_mem' {v₁ v₂} h₁ h₂ x hx := by rw [add_dotProduct, h₁ x hx, h₂ x hx, add_zero]
  zero_mem' x _ := zero_dotProduct x
  smul_mem' c {v} hv x hx := by rw [smul_dotProduct, hv x hx, smul_zero]

/-- Definitional unfolding of `orthoComplement`. -/
theorem orthoComplement_def {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    (orthoComplement U : Set (Fin n → ℝ)) = { v : Fin n → ℝ | ∀ x ∈ U, dotProduct v x = 0 } := by
  rfl

@[simp] theorem mem_orthoComplement_iff {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} :
    v ∈ orthoComplement U ↔ ∀ x ∈ U, dotProduct v x = 0 := by rfl

theorem orthoComplement_antitone {n : ℕ} {U W : Submodule ℝ (Fin n → ℝ)} (h : U ≤ W) :
    orthoComplement W ≤ orthoComplement U := fun _ hv x hx ↦ hv x (h hx)

private theorem inner_toLp_eq_dotProduct {n : ℕ} (v x : Fin n → ℝ) :
    ⟪WithLp.toLp 2 v, WithLp.toLp 2 x⟫_ℝ = dotProduct v x := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem orthoComplement_eq_comap_orthogonal {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    orthoComplement U =
      (U.map (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap)ᗮ.comap
        (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearMap := by
  ext v
  simp only [mem_orthoComplement_iff, Submodule.mem_comap, Submodule.mem_orthogonal,
    Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro hv _ ⟨x, hx, rfl⟩
    change ⟪WithLp.toLp 2 x, WithLp.toLp 2 v⟫_ℝ = 0
    rw [inner_toLp_eq_dotProduct, dotProduct_comm]; exact hv x hx
  · intro hv x hx
    have h := hv (WithLp.toLp 2 x) ⟨x, hx, rfl⟩
    change ⟪WithLp.toLp 2 x, WithLp.toLp 2 v⟫_ℝ = 0 at h
    rwa [inner_toLp_eq_dotProduct, dotProduct_comm] at h

@[simp] theorem orthoComplement_orthoComplement {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    orthoComplement (orthoComplement U) = U := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hmap : (orthoComplement U).map e.toLinearMap = (U.map e.toLinearMap)ᗮ := by
    rw [orthoComplement_eq_comap_orthogonal, Submodule.map_comap_eq_of_surjective e.surjective]
  rw [orthoComplement_eq_comap_orthogonal, hmap, Submodule.orthogonal_orthogonal,
    Submodule.comap_map_eq_of_injective e.injective]

theorem finrank_orthoComplement_add_finrank {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (orthoComplement U) + Module.finrank ℝ U = n := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hmap : (orthoComplement U).map e.toLinearMap = (U.map e.toLinearMap)ᗮ := by
    rw [orthoComplement_eq_comap_orthogonal, Submodule.map_comap_eq_of_surjective e.surjective]
  have h1 : Module.finrank ℝ (orthoComplement U) = Module.finrank ℝ ↥(U.map e.toLinearMap)ᗮ := by
    rw [← hmap]; exact (e.submoduleMap (orthoComplement U)).finrank_eq
  have h2 : Module.finrank ℝ U = Module.finrank ℝ ↥(U.map e.toLinearMap) :=
    (e.submoduleMap U).finrank_eq
  have hadd := Submodule.finrank_add_finrank_orthogonal (U.map e.toLinearMap)
  rw [finrank_euclideanSpace_fin] at hadd; omega

theorem finrank_orthoComplement {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (orthoComplement U) = n - Module.finrank ℝ U := by
  have h := finrank_orthoComplement_add_finrank U; omega

end OrthoComplement

/-! ### Action of $PGL(n, \mathbb{R})$ on subspaces and stabilizers -/

section PGLSubspaceAction

/-- The action of $\mathrm{GL}_n(\mathbb{R})$ on subspaces of $\mathbb{R}^n$ via
$g \cdot W = g(W)$. -/
def glSubspaceActionHom (n : ℕ) :
    GL (Fin n) ℝ →* Equiv.Perm (Submodule ℝ (Fin n → ℝ)) where
  toFun g :=
    { toFun := fun W ↦ W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ))
      invFun := fun W ↦ W.map (Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))
      left_inv := fun W ↦ by
        change (W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ))).map
            (Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) = W
        rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.toLin'_one, Submodule.map_id]
      right_inv := fun W ↦ by
        change (W.map (Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ))).map
            (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) = W
        rw [← Submodule.map_comp, ← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.toLin'_one, Submodule.map_id] }
  map_one' := by ext W x; simp
  map_mul' g₁ g₂ := by
    ext W x
    change x ∈ W.map (Matrix.toLin' ((g₁ * g₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) ↔
      x ∈ (W.map (Matrix.toLin' (g₂ : Matrix (Fin n) (Fin n) ℝ))).map
        (Matrix.toLin' (g₁ : Matrix (Fin n) (Fin n) ℝ))
    rw [Units.val_mul, Matrix.toLin'_mul, Submodule.map_comp]

theorem glSubspaceActionHom_apply {n : ℕ} (g : GL (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) :
    glSubspaceActionHom n g W = W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) := by rfl

private theorem glSubspaceActionHom_scalar (n : ℕ) (u : ℝˣ) :
    glSubspaceActionHom n (Matrix.GeneralLinearGroup.scalar (Fin n) u) = 1 := by
  ext W x
  rw [glSubspaceActionHom_apply, Equiv.Perm.one_apply, Submodule.mem_map]
  have hsmul : ∀ y : Fin n → ℝ,
      Matrix.toLin' ((Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) ℝ) :
        Matrix (Fin n) (Fin n) ℝ) y = (u : ℝ) • y := fun y ↦ by
    simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.toLin'_apply]
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hsmul y ▸ W.smul_mem (u : ℝ) hy, fun hx ↦
    ⟨(u⁻¹ : ℝˣ) • x, W.smul_mem ((u⁻¹ : ℝˣ) : ℝ) hx, by
      rw [hsmul, Units.smul_def, smul_smul, Units.mul_inv, one_smul]⟩⟩

/-- The induced action homomorphism of $PGL(n, \mathbb{R})$ on subspaces of $\mathbb{R}^n$. -/
def pglSubspaceActionHom (n : ℕ) :
    PGL(Fin n, ℝ) →* Equiv.Perm (Submodule ℝ (Fin n → ℝ)) :=
  Matrix.ProjGenLinGroup.lift (glSubspaceActionHom n)
    (MonoidHom.ext fun u ↦ glSubspaceActionHom_scalar n u)

/-- The action of $g \in PGL(n, \mathbb{R})$ on a vector subspace $W \le \mathbb{R}^n$. -/
def pglActSubspace {n : ℕ} (g : PGL(Fin n, ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin n → ℝ) := pglSubspaceActionHom n g W

/-- Definitional unfolding of `pglActSubspace`. -/
theorem pglActSubspace_def {n : ℕ} (g : PGL(Fin n, ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    pglActSubspace g W = pglSubspaceActionHom n g W := by rfl

@[simp] theorem pglActSubspace_one {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    pglActSubspace (1 : PGL(Fin n, ℝ)) W = W := by
  rw [pglActSubspace_def, map_one, Equiv.Perm.one_apply]

@[simp] theorem pglActSubspace_mul {n : ℕ} (g₁ g₂ : PGL(Fin n, ℝ))
    (W : Submodule ℝ (Fin n → ℝ)) :
    pglActSubspace (g₁ * g₂) W = pglActSubspace g₁ (pglActSubspace g₂ W) := by
  rw [pglActSubspace_def, map_mul, Equiv.Perm.mul_apply]; rfl

@[simp] theorem pglActSubspace_mk {n : ℕ} (g : GL (Fin n) ℝ) (W : Submodule ℝ (Fin n → ℝ)) :
    pglActSubspace (Matrix.ProjGenLinGroup.mk g) W =
      W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- The stabilizer $\mathrm{Stab}_{PGL(n, \mathbb{R})}(W)$ of a subspace $W \le \mathbb{R}^n$. -/
def pglSubspaceStab {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) : Subgroup (PGL(Fin n, ℝ)) where
  carrier := { g : PGL(Fin n, ℝ) | pglActSubspace g W = W }
  one_mem' := pglActSubspace_one W
  mul_mem' {g₁ g₂} h₁ h₂ := by rw [Set.mem_ofPred_eq, pglActSubspace_mul, h₂, h₁]
  inv_mem' {g} hg := by
    change pglActSubspace g⁻¹ W = W
    conv_lhs => rw [← hg]
    rw [← pglActSubspace_mul, inv_mul_cancel, pglActSubspace_one]

/-- Definitional unfolding of `pglSubspaceStab`. -/
theorem pglSubspaceStab_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    (pglSubspaceStab W : Set (PGL(Fin n, ℝ))) = { g : PGL(Fin n, ℝ) | pglActSubspace g W = W } := by
  rfl

@[simp] theorem mem_pglSubspaceStab_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {g : PGL(Fin n, ℝ)} : g ∈ pglSubspaceStab W ↔ pglActSubspace g W = W := by rfl

/-- A matrix $g \in \mathrm{GL}_n(\mathbb{R})$ represents an element of $\mathrm{Stab}_{PGL}(W)$
iff $g W \subseteq W$. -/
theorem mem_pglSubspaceStab_mk_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {g : GL (Fin n) ℝ} :
    Matrix.ProjGenLinGroup.mk g ∈ pglSubspaceStab W ↔
      ∀ x ∈ W, (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ∈ W := by
  rw [mem_pglSubspaceStab_iff, pglActSubspace_mk]
  refine ⟨fun h x hx ↦ by
      simpa [Matrix.toLin'_apply] using (h ▸ Submodule.mem_map_of_mem hx :
        Matrix.toLin' (g : Matrix _ _ ℝ) x ∈ W), fun h ↦ ?_⟩
  have hle : W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)) ≤ W := by
    rintro _ ⟨x, hx, rfl⟩; simpa [Matrix.toLin'_apply] using h x hx
  let eg : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ) with
      invFun := Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
      left_inv := fun x ↦ by
        change Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
          (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]
      right_inv := fun x ↦ by
        change Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ)
          (Matrix.toLin' ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, Matrix.toLin'_one, LinearMap.id_apply] }
  have hdim : Module.finrank ℝ (W.map (Matrix.toLin' (g : Matrix (Fin n) (Fin n) ℝ))) =
      Module.finrank ℝ W := (eg.submoduleMap W).finrank_eq.symm
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

end PGLSubspaceAction

/-! ### Lie-group structure on $PGL(n, \mathbb{R})$ via $SL^{\pm}(n, \mathbb{R}) / \{\pm I_n\}$ -/

section PGLRealLieGroup

private noncomputable def projMatrixEntryCLM {n : ℕ} (i j : Fin n) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem projMatrixEntryCLM_apply {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) ℝ) :
    projMatrixEntryCLM i j M = M i j :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) M

private theorem continuous_matrix_det_op (n : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) := by
  have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.det) =
      fun M ↦ ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, projMatrixEntryCLM (σ i) i M := by
    funext M; rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [projMatrixEntryCLM_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  exact continuous_finsetSum _ fun σ _ ↦
    continuous_const.mul (continuous_finsetProd _ fun i _ ↦ (projMatrixEntryCLM (σ i) i).continuous)

/-- The closed subgroup $SL^{\pm}(n, \mathbb{R}) = \{A \in \mathrm{GL}_n(\mathbb{R}) \mid
|\det A| = 1\}$ of $\mathrm{GL}_n(\mathbb{R})$. -/
def slpmSubgroup (n : ℕ) : Subgroup (GL (Fin n) ℝ) where
  carrier := { g : GL (Fin n) ℝ | |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 }
  one_mem' := by simp
  mul_mem' {g₁ g₂} h₁ h₂ := by
    change |((g₁ * g₂ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1
    rw [Units.val_mul, Matrix.det_mul, abs_mul, h₁, h₂, mul_one]
  inv_mem' {g} hg := by
    change |((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1
    have hmul : |(g : Matrix (Fin n) (Fin n) ℝ).det| *
        |((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by
      rw [← abs_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.det_one, abs_one]
    rw [hg, one_mul] at hmul; exact hmul

/-- Definitional unfolding of `slpmSubgroup`. -/
theorem slpmSubgroup_def (n : ℕ) :
    (slpmSubgroup n : Set (GL (Fin n) ℝ)) =
      { g : GL (Fin n) ℝ | |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 } := by rfl

@[simp] theorem mem_slpmSubgroup_iff {n : ℕ} {g : GL (Fin n) ℝ} :
    g ∈ slpmSubgroup n ↔ |(g : Matrix (Fin n) (Fin n) ℝ).det| = 1 := by rfl

/-- $SL^{\pm}(n, \mathbb{R})$ is a closed subgroup of $\mathrm{GL}_n(\mathbb{R})$. -/
theorem isClosed_slpmSubgroup (n : ℕ) :
    IsClosed (slpmSubgroup n : Set (GL (Fin n) ℝ)) :=
  isClosed_eq (continuous_abs.comp ((continuous_matrix_det_op n).comp Units.continuous_val))
    continuous_const

/-- By Cartan's closed-subgroup theorem, `slpmSubgroup n` is an embedded Lie subgroup of
$\mathrm{GL}_n(\mathbb{R})$. -/
theorem isEmbeddedLieSubgroup_slpmSubgroup (n : ℕ) :
    IsEmbeddedLieSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n) :=
  isEmbeddedLieSubgroup_of_isClosed (isClosed_slpmSubgroup n)

/-- Model vector space for the embedded Lie-group structure on `SLpmGroup n` and `PGLReal n`. -/
@[expose] def SLpmLieModel (n : ℕ) : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n)).toSubmodule

noncomputable instance instNormedAddCommGroupSLpmLieModel (n : ℕ) :
    NormedAddCommGroup (SLpmLieModel n) :=
  inferInstanceAs (NormedAddCommGroup (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n)).toSubmodule)

noncomputable instance instNormedSpaceSLpmLieModel (n : ℕ) :
    NormedSpace ℝ (SLpmLieModel n) :=
  inferInstanceAs (NormedSpace ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n)).toSubmodule)

instance instFiniteDimensionalSLpmLieModel (n : ℕ) :
    FiniteDimensional ℝ (SLpmLieModel n) :=
  inferInstanceAs (FiniteDimensional ℝ (lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n)).toSubmodule)

/-- Embedded Lie-subgroup data for $SL^{\pm}(n, \mathbb{R}) \le \mathrm{GL}_n(\mathbb{R})$. -/
noncomputable def slpmEmbeddedData (n : ℕ) :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) (slpmSubgroup n) (SLpmLieModel n) :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ))
    (isClosed_slpmSubgroup n)

/-- The closed matrix Lie group $SL^{\pm}(n, \mathbb{R}) = \{A \in \mathrm{GL}_n(\mathbb{R}) \mid
|\det A| = 1\}$. -/
@[expose] def SLpmGroup (n : ℕ) : Type := slpmSubgroup n

instance instGroupSLpmGroup (n : ℕ) : Group (SLpmGroup n) :=
  inferInstanceAs (Group (slpmSubgroup n))

noncomputable instance instTopologicalSpaceSLpmGroup (n : ℕ) : TopologicalSpace (SLpmGroup n) :=
  inferInstanceAs (TopologicalSpace (slpmSubgroup n))

instance instT2SpaceSLpmGroup (n : ℕ) : T2Space (SLpmGroup n) :=
  inferInstanceAs (T2Space (slpmSubgroup n))

instance instIsTopologicalGroupSLpmGroup (n : ℕ) : IsTopologicalGroup (SLpmGroup n) :=
  inferInstanceAs (IsTopologicalGroup (slpmSubgroup n))

noncomputable instance instChartedSpaceSLpmGroup (n : ℕ) :
    ChartedSpace (SLpmLieModel n) (SLpmGroup n) :=
  (slpmEmbeddedData n).chartedSpace

noncomputable instance instLieGroupSLpmGroup (n : ℕ) :
    LieGroup 𝓘(ℝ, SLpmLieModel n) ∞ (SLpmGroup n) :=
  (slpmEmbeddedData n).lieGroup

/-- The element $-I_n \in SL^{\pm}(n, \mathbb{R})$. -/
def slpmNegOne (n : ℕ) : SLpmGroup n :=
  ⟨Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ), by
    rw [mem_slpmSubgroup_iff, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      Matrix.det_diagonal]
    simp⟩

theorem slpmNegOne_mul_self (n : ℕ) : slpmNegOne n * slpmNegOne n = 1 := by
  apply Subtype.ext
  change Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ) *
      Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ) = 1
  rw [← map_mul]; simp

theorem slpmNegOne_inv (n : ℕ) : (slpmNegOne n)⁻¹ = slpmNegOne n := by
  rw [inv_eq_iff_mul_eq_one]; exact slpmNegOne_mul_self n

/-- The central finite subgroup $\{\pm I_n\} \trianglelefteq SL^{\pm}(n, \mathbb{R})$. -/
def signScalarSubgroup (n : ℕ) : Subgroup (SLpmGroup n) where
  carrier := { g : SLpmGroup n | g = 1 ∨ g = slpmNegOne n }
  one_mem' := Or.inl rfl
  mul_mem' {a b} ha hb := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (slpmNegOne_mul_self n)
  inv_mem' {a} ha := by
    rcases ha with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (slpmNegOne_inv n)

theorem signScalarSubgroup_def (n : ℕ) :
    (signScalarSubgroup n : Set (SLpmGroup n)) = { g : SLpmGroup n | g = 1 ∨ g = slpmNegOne n } :=
  by rfl

@[simp] theorem mem_signScalarSubgroup_iff {n : ℕ} {g : SLpmGroup n} :
    g ∈ signScalarSubgroup n ↔ g = 1 ∨ g = slpmNegOne n := by rfl

instance instNormalSignScalarSubgroup (n : ℕ) : (signScalarSubgroup n).Normal where
  conj_mem a ha g := by
    rcases ha with rfl | rfl
    · exact Or.inl (by simp)
    · refine Or.inr (Subtype.ext ?_)
      let gGL : GL (Fin n) ℝ := (slpmSubgroup n).subtype g
      change gGL * Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ) * gGL⁻¹ =
        Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ)
      have hcent : Matrix.GeneralLinearGroup.scalar (Fin n) (-1 : ℝˣ) ∈
          Subgroup.center (GL (Fin n) ℝ) := by
        rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨-1, rfl⟩
      rw [Subgroup.mem_center_iff.mp hcent gGL, mul_assoc, mul_inv_cancel, mul_one]

instance instFiniteSignScalarSubgroup (n : ℕ) : Finite (signScalarSubgroup n) := by
  have hsub : (signScalarSubgroup n : Set (SLpmGroup n)) = ({1, slpmNegOne n} : Set (SLpmGroup n))
      := by ext g; simp
  exact Set.Finite.to_subtype (hsub ▸ (Set.finite_singleton (slpmNegOne n)).insert 1)

instance instDiscreteTopologySignScalarSubgroup (n : ℕ) :
    DiscreteTopology (signScalarSubgroup n) := Finite.instDiscreteTopology

/-- The real projective general linear Lie group
$PGL(n, \mathbb{R}) \cong SL^{\pm}(n, \mathbb{R}) / \{\pm I_n\}$, carrying the smooth quotient
Lie-group structure from `Subgroup.instLieGroupDiscreteQuotient`. -/
@[expose] def PGLReal (n : ℕ) : Type := SLpmGroup n ⧸ signScalarSubgroup n

instance instGroupPGLReal (n : ℕ) : Group (PGLReal n) :=
  inferInstanceAs (Group (SLpmGroup n ⧸ signScalarSubgroup n))

noncomputable instance instTopologicalSpacePGLReal (n : ℕ) : TopologicalSpace (PGLReal n) :=
  inferInstanceAs (TopologicalSpace (SLpmGroup n ⧸ signScalarSubgroup n))

instance instIsTopologicalGroupPGLReal (n : ℕ) : IsTopologicalGroup (PGLReal n) :=
  inferInstanceAs (IsTopologicalGroup (SLpmGroup n ⧸ signScalarSubgroup n))

noncomputable instance instChartedSpacePGLReal (n : ℕ) :
    ChartedSpace (SLpmLieModel n) (PGLReal n) :=
  Subgroup.instChartedSpaceDiscreteQuotient (signScalarSubgroup n)

noncomputable instance instLieGroupPGLReal (n : ℕ) :
    LieGroup 𝓘(ℝ, SLpmLieModel n) ∞ (PGLReal n) :=
  Subgroup.instLieGroupDiscreteQuotient (signScalarSubgroup n)

instance instT2SpacePGLReal (n : ℕ) : T2Space (PGLReal n) :=
  (𝓘(ℝ, SLpmLieModel n)).t2Space_of_lieGroup ∞

/-- The quotient covering projection $SL^{\pm}(n, \mathbb{R}) \to PGL_{\mathbb{R}}(n)$. -/
def pglRealQuotProj (n : ℕ) : SLpmGroup n →* PGLReal n :=
  QuotientGroup.mk' (signScalarSubgroup n)

theorem pglRealQuotProj_surjective (n : ℕ) : Function.Surjective (pglRealQuotProj n) :=
  QuotientGroup.mk_surjective

private def slpmToPGL (n : ℕ) : SLpmGroup n →* PGL(Fin n, ℝ) :=
  { toFun := fun g ↦ Matrix.ProjGenLinGroup.mk g.1
    map_one' := Matrix.ProjGenLinGroup.mk_one
    map_mul' := fun _ _ ↦ map_mul Matrix.ProjGenLinGroup.mk _ _ }

private theorem ker_slpmToPGL (n : ℕ) : (slpmToPGL n).ker = signScalarSubgroup n := by
  ext g
  change Matrix.ProjGenLinGroup.mk g.1 = 1 ↔ g ∈ signScalarSubgroup n
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Matrix.GeneralLinearGroup.center_eq_range_scalar,
    MonoidHom.mem_range, mem_signScalarSubgroup_iff]
  constructor
  · rintro ⟨u, hu⟩
    cases n with
    | zero => left; apply Subtype.ext; apply Units.ext; ext i; exact Fin.elim0 i
    | succ m =>
      have hdet : |(u : ℝ)| ^ (m + 1) = 1 := by
        have hg := mem_slpmSubgroup_iff.mp g.2
        rw [← hu, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
          Matrix.det_diagonal] at hg
        simpa [abs_pow] using hg
      have habs : |(u : ℝ)| = 1 :=
        (pow_eq_one_iff_of_nonneg (abs_nonneg (u : ℝ)) (Nat.succ_ne_zero m)).mp hdet
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp habs with h1 | hm1
      · left; apply Subtype.ext; rw [← hu, show u = 1 from Units.ext h1, map_one]; rfl
      · right; apply Subtype.ext; rw [← hu, show u = -1 from Units.ext hm1]; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, rfl⟩

private theorem slpmToPGL_surjective (n : ℕ) : Function.Surjective (slpmToPGL n) := by
  intro q
  induction q using Matrix.ProjGenLinGroup.induction_on with | mk A =>
  cases n with
  | zero =>
    refine ⟨1, ?_⟩
    have h1 : A = 1 := by apply Units.ext; ext i; exact Fin.elim0 i
    change Matrix.ProjGenLinGroup.mk (1 : GL (Fin 0) ℝ) = Matrix.ProjGenLinGroup.mk A
    rw [h1]
  | succ m =>
    set d : ℝ := |(A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det|
    have hd_pos : 0 < d := abs_pos.mpr (Matrix.GeneralLinearGroup.det A).ne_zero
    set r : ℝ := (Real.rpow d ((1 : ℝ) / ((m + 1 : ℕ) : ℝ)))⁻¹
    have hr_pos : 0 < r := inv_pos.mpr (Real.rpow_pos_of_pos hd_pos _)
    let u : ℝˣ := Units.mk0 r hr_pos.ne'
    let B : GL (Fin (m + 1)) ℝ := A * Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u
    have hBmem : B ∈ slpmSubgroup (m + 1) := by
      rw [mem_slpmSubgroup_iff]
      change |((A * Matrix.GeneralLinearGroup.scalar (Fin (m + 1)) u : GL (Fin (m + 1)) ℝ) :
        Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det| = 1
      rw [Units.val_mul, Matrix.det_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
        Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, abs_mul,
        abs_pow, show |(u : ℝ)| = r from abs_of_pos hr_pos]
      have hpow : r ^ (m + 1) = d⁻¹ := by
        rw [inv_pow]
        congr 1
        have h1 : (d ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) =
            (d ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (((m + 1 : ℕ) : ℝ)) :=
          (Real.rpow_natCast _ (m + 1)).symm
        have hne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        change (d ^ ((1 : ℝ) / ((m + 1 : ℕ) : ℝ))) ^ (m + 1) = d
        rw [h1, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hne, Real.rpow_one]
      rw [hpow, mul_inv_cancel₀ hd_pos.ne']
    refine ⟨⟨B, hBmem⟩, ?_⟩
    change Matrix.ProjGenLinGroup.mk B = Matrix.ProjGenLinGroup.mk A
    rw [map_mul, Matrix.ProjGenLinGroup.mk_scalar, mul_one]

/-- Canonical group isomorphism $PGL_{\mathbb{R}}(n) \simeq^* PGL(n, \mathbb{R})$ identifying the
smooth quotient Lie group $SL^{\pm}(n, \mathbb{R}) / \{\pm I_n\}$ with Mathlib's
`Matrix.ProjGenLinGroup (Fin n) ℝ`. -/
noncomputable def pglRealEquivPGL (n : ℕ) : PGLReal n ≃* PGL(Fin n, ℝ) :=
  MulEquiv.ofBijective
    (QuotientGroup.lift (signScalarSubgroup n) (slpmToPGL n) (le_of_eq (ker_slpmToPGL n).symm))
    ⟨(QuotientGroup.injective_lift_iff _ _ _).mpr (ker_slpmToPGL n).symm, by
      intro q; obtain ⟨g, rfl⟩ := slpmToPGL_surjective n q; exact ⟨pglRealQuotProj n g, rfl⟩⟩

@[simp] theorem pglRealEquivPGL_mk (n : ℕ) (g : SLpmGroup n) :
    pglRealEquivPGL n (pglRealQuotProj n g) = Matrix.ProjGenLinGroup.mk g.1 := by rfl

/-- Subspace stabilizer pulled back to the Lie group `PGLReal n`. -/
noncomputable def pglRealSubspaceStab {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    Subgroup (PGLReal n) :=
  (pglSubspaceStab W).comap (pglRealEquivPGL n).toMonoidHom

theorem pglRealSubspaceStab_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    pglRealSubspaceStab W = (pglSubspaceStab W).comap (pglRealEquivPGL n).toMonoidHom := by rfl

@[simp] theorem mem_pglRealSubspaceStab_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)} {g : PGLReal n} :
    g ∈ pglRealSubspaceStab W ↔ pglRealEquivPGL n g ∈ pglSubspaceStab W := by rfl

theorem mem_pglRealSubspaceStab_mk_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {g : SLpmGroup n} :
    pglRealQuotProj n g ∈ pglRealSubspaceStab W ↔
      ∀ x ∈ W, (g.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ∈ W := by
  rw [mem_pglRealSubspaceStab_iff, pglRealEquivPGL_mk, mem_pglSubspaceStab_mk_iff]

private noncomputable def dotMulVecCLM {n : ℕ} (u x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M : Matrix (Fin n) (Fin n) ℝ ↦ dotProduct u (M *ᵥ x)
      map_add' := fun M₁ M₂ ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl }

private theorem dotMulVecCLM_apply {n : ℕ} (u x : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    dotMulVecCLM u x M = dotProduct u (M *ᵥ x) :=
  congrFun (LinearMap.coe_toContinuousLinearMap' _) M

/-- Every subspace stabilizer in `PGLReal n` is a closed subgroup (L1167). -/
theorem isClosed_pglRealSubspaceStab {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    IsClosed (pglRealSubspaceStab W : Set (PGLReal n)) := by
  have hqm : Topology.IsQuotientMap
      (QuotientGroup.mk : SLpmGroup n → SLpmGroup n ⧸ signScalarSubgroup n) :=
    QuotientGroup.isQuotientMap_mk (signScalarSubgroup n)
  let S : Set (SLpmGroup n ⧸ signScalarSubgroup n) := (pglRealSubspaceStab W : Set (PGLReal n))
  change IsClosed S
  rw [← hqm.isClosed_preimage]
  have hpre : (QuotientGroup.mk (s := signScalarSubgroup n)) ⁻¹' S =
      ⋂ x : W, ⋂ u : orthoComplement W,
        { g : SLpmGroup n | dotProduct u.1 ((g.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.1) = 0 } := by
    ext g
    simp only [S, Set.mem_iInter, Set.mem_ofPred_eq]
    change pglRealQuotProj n g ∈ pglRealSubspaceStab W ↔ _
    rw [mem_pglRealSubspaceStab_mk_iff]
    refine ⟨fun hg x u ↦ u.2 ((g.1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x.1) (hg x.1 x.2),
      fun h x hx ↦ ?_⟩
    rw [← orthoComplement_orthoComplement W, mem_orthoComplement_iff]
    intro u hu; rw [dotProduct_comm]; exact h ⟨x, hx⟩ ⟨u, hu⟩
  rw [hpre]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun u ↦
    isClosed_eq ((dotMulVecCLM u.1 x.1).continuous.comp
      (Units.continuous_val.comp continuous_subtype_val)) continuous_const

end PGLRealLieGroup

/-! ### Lie algebra $\mathfrak{sl}_n(\mathbb{R})$ of `PGLReal n` and stabilizer dimensions -/

section PGLRealLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The trace-zero matrix subspace $\mathfrak{sl}_n(\mathbb{R}) \le M_n(\mathbb{R})$. -/
def slSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℝ ℝ)

theorem slSubmodule_def (n : ℕ) :
    slSubmodule n = LinearMap.ker (Matrix.traceLinearMap (Fin n) ℝ ℝ) := by
  rfl

@[simp]
theorem mem_slSubmodule_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ slSubmodule n ↔ A.trace = 0 := by
  rfl

/-- The Lie subalgebra of $SL^{\pm}(n, \mathbb{R})$ inside $\mathfrak{gl}_n(\mathbb{R})$ consists
precisely of trace-zero matrices. -/
theorem mem_lieSubalgebraOfSubgroup_slpmSubgroup_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n) ↔
      A.trace = 0 := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff (isClosed_slpmSubgroup n)]
  have hdet_eq : ∀ t : ℝ, (NormedSpace.exp (t • A)).det = Real.exp (t • A).trace := fun t ↦ by
    have h := Matrix.det_exp (t • A)
    rwa [← Real.exp_eq_exp_ℝ] at h
  have habs : ∀ t : ℝ, |(NormedSpace.exp (t • A)).det| = (NormedSpace.exp (t • A)).det := fun t ↦ by
    rw [hdet_eq t]; exact abs_of_pos (Real.exp_pos _)
  simp only [mem_slpmSubgroup_iff, TauCeti.expUnit_coe, habs]
  have hiff := Matrix.forall_det_exp_smul_eq_one_iff_mem_sl A
  rw [LieAlgebra.SpecialLinear.mem_sl_iff] at hiff
  exact hiff

/-- Smooth quotient morphism $SL^{\pm}(n, \mathbb{R}) \to PGL_{\mathbb{R}}(n)$. -/
noncomputable def pglRealQuotMorphism (n : ℕ) :
    ContMDiffMonoidMorphism 𝓘(ℝ, SLpmLieModel n) 𝓘(ℝ, SLpmLieModel n) ∞
      (SLpmGroup n) (PGLReal n) where
  toMonoidHom := pglRealQuotProj n
  contMDiff_toFun :=
    (Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, SLpmLieModel n)) (n := ∞)
      (signScalarSubgroup n)).contMDiff

private theorem isLocalDiffeomorphAt_pglRealQuotMorphism (n : ℕ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, SLpmLieModel n) 𝓘(ℝ, SLpmLieModel n) ∞
      (pglRealQuotMorphism n) 1 :=
  Subgroup.isLocalDiffeomorph_quotientMk (I := 𝓘(ℝ, SLpmLieModel n)) (n := ∞)
    (signScalarSubgroup n) 1

/-- Lie-algebra isomorphism $\mathrm{Lie}(SL^{\pm}(n, \mathbb{R})) \simeq_{\mathrm{Lie}}
\mathrm{Lie}(PGL_{\mathbb{R}}(n))$ induced by the covering projection. -/
noncomputable def slpmLieEquivPGLReal (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (SLpmGroup n) ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n) :=
  TauCeti.Lie.lieEquivOfIsLocalDiffeomorphAt (pglRealQuotMorphism n)
    (isLocalDiffeomorphAt_pglRealQuotMorphism n)

private noncomputable def slpmAmbientLieEquivSL (n : ℕ) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ)) (slpmSubgroup n)).toSubmodule
      ≃ₗ[ℝ] slSubmodule n where
  toFun X :=
    ⟨unitsLieAlgebraEquiv (R := Matrix (Fin n) (Fin n) ℝ) X.1, by
      rw [mem_slSubmodule_iff, ← mem_lieSubalgebraOfSubgroup_slpmSubgroup_iff,
        unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]
      exact X.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  invFun A :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A.1,
      (mem_lieSubalgebraOfSubgroup_slpmSubgroup_iff A.1).mpr (mem_slSubmodule_iff.mp A.2)⟩
  left_inv X := by
    apply Subtype.ext
    change (unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm
      (unitsLieAlgebraEquiv (R := Matrix (Fin n) (Fin n) ℝ) X.1) = X.1
    rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv A := by
    apply Subtype.ext
    change unitsLieAlgebraEquiv
      ((unitsLieAlgebraLieEquiv (R := Matrix (Fin n) (Fin n) ℝ)).symm A.1) = A.1
    rw [unitsLieAlgebraLieEquiv_symm_apply, LinearEquiv.apply_symm_apply]

/-- Canonical $\mathbb{R}$-linear equivalence identifying the Lie algebra of `PGLReal n` with
the trace-zero matrix space `slSubmodule n` ($\mathfrak{sl}_n(\mathbb{R})$). -/
noncomputable def pglRealLieEquivSL (n : ℕ) :
    LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n) ≃ₗ[ℝ] slSubmodule n :=
  ((slpmLieEquivPGLReal n).symm.toLinearEquiv.trans
    (slpmEmbeddedData n).lieEquivLieSubalgebraOfSubgroup.toLinearEquiv).trans
    (slpmAmbientLieEquivSL n)

private theorem slpm_coe_lieExp_smul_eq_exp {n : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) (t : ℝ) :
    let Y := (slpmLieEquivPGLReal n).symm X
    ((lieExp (I := 𝓘(ℝ, SLpmLieModel n)) (t • Y) : SLpmGroup n).1 :
      Matrix (Fin n) (Fin n) ℝ) =
      NormedSpace.exp (t • (pglRealLieEquivSL n X).1) := by
  intro Y
  have hcoe := (slpmEmbeddedData n).coe_lieExp_smul Y t
  rw [EmbeddedLieSubgroupData.subtypeVal_apply] at hcoe
  have hmat : unitsLieAlgebraEquiv ((slpmEmbeddedData n).lieMapSubtypeVal Y) =
      (pglRealLieEquivSL n X).1 := by
    change unitsLieAlgebraEquiv ((slpmEmbeddedData n).lieMapSubtypeVal Y) =
      unitsLieAlgebraEquiv ((slpmEmbeddedData n).lieEquivLieSubalgebraOfSubgroup Y).1
    rw [(slpmEmbeddedData n).lieEquivLieSubalgebraOfSubgroup_apply Y]
  rw [hmat] at hcoe; exact hcoe

private theorem pglRealQuotProj_lieExp_symm {n : ℕ}
    (X : LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) (t : ℝ) :
    pglRealQuotProj n (lieExp (I := 𝓘(ℝ, SLpmLieModel n)) (t • (slpmLieEquivPGLReal n).symm X)) =
      lieExp (I := 𝓘(ℝ, SLpmLieModel n)) (t • X) := by
  have h := map_lieExp (pglRealQuotMorphism n) (t • (slpmLieEquivPGLReal n).symm X)
  change pglRealQuotProj n
      (lieExp (I := 𝓘(ℝ, SLpmLieModel n)) (t • (slpmLieEquivPGLReal n).symm X)) =
    lieExp (I := 𝓘(ℝ, SLpmLieModel n))
      (lieMap (pglRealQuotMorphism n) (t • (slpmLieEquivPGLReal n).symm X)) at h
  rw [map_smul] at h
  have hcancel : lieMap (pglRealQuotMorphism n) ((slpmLieEquivPGLReal n).symm X) = X :=
    lieMap_lieEquivOfIsLocalDiffeomorphAt_symm_apply (pglRealQuotMorphism n)
      (isLocalDiffeomorphAt_pglRealQuotMorphism n) X
  rwa [hcancel] at h

private theorem pow_mulVec_mem_of_invariant {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ x ∈ W, A *ᵥ x ∈ W) :
    ∀ (m : ℕ) {x : Fin n → ℝ}, x ∈ W → (A ^ m) *ᵥ x ∈ W := by
  intro m; induction m with
  | zero => intro x hx; simpa using hx
  | succ k ih => intro x hx; rw [pow_succ', ← Matrix.mulVec_mulVec]; exact hA _ (ih hx)

private theorem exp_mulVec_mem_of_invariant {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : ∀ x ∈ W, A *ᵥ x ∈ W) {x : Fin n → ℝ} (hx : x ∈ W) :
    NormedSpace.exp A *ᵥ x ∈ W := by
  rw [← orthoComplement_orthoComplement W, mem_orthoComplement_iff]
  intro u hu; rw [dotProduct_comm]
  have hL := (dotMulVecCLM u x).hasSum (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A)
  rw [dotMulVecCLM_apply] at hL
  have hzero : HasSum (fun m : ℕ ↦ dotMulVecCLM u x ((m.factorial : ℝ)⁻¹ • A ^ m)) 0 := by
    have hfun : (fun m : ℕ ↦ dotMulVecCLM u x ((m.factorial : ℝ)⁻¹ • A ^ m)) = fun _ ↦ (0 : ℝ) := by
      funext m
      rw [dotMulVecCLM_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        hu _ (pow_mulVec_mem_of_invariant hA m hx), mul_zero]
    rw [hfun]; exact hasSum_zero
  exact hL.unique hzero

/-- Under `pglRealLieEquivSL n`, the Lie subalgebra of `pglRealSubspaceStab W` consists precisely
of trace-zero matrices leaving $W$ invariant. -/
theorem mem_lieSubalgebra_pglRealSubspaceStab_iff {n : ℕ} (W : Submodule ℝ (Fin n → ℝ))
    (X : LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) :
    X ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n)) (pglRealSubspaceStab W) ↔
      ∀ x ∈ W, (pglRealLieEquivSL n X).1 *ᵥ x ∈ W := by
  rw [mem_lieSubalgebraOfSubgroup (isClosed_pglRealSubspaceStab W)]
  set A : Matrix (Fin n) (Fin n) ℝ := (pglRealLieEquivSL n X).1
  have hiff : ∀ t : ℝ,
      lieExp (I := 𝓘(ℝ, SLpmLieModel n)) (t • X) ∈ pglRealSubspaceStab W ↔
        ∀ x ∈ W, NormedSpace.exp (t • A) *ᵥ x ∈ W := fun t ↦ by
    rw [← pglRealQuotProj_lieExp_symm X t, mem_pglRealSubspaceStab_mk_iff,
      slpm_coe_lieExp_smul_eq_exp X t]
  simp_rw [hiff]
  constructor
  · intro hexp x hx
    rw [← orthoComplement_orthoComplement W, mem_orthoComplement_iff]
    intro u hu; rw [dotProduct_comm]
    have hconst : (fun t : ℝ ↦ dotProduct u (NormedSpace.exp (t • A) *ᵥ x)) = fun _ ↦ 0 := by
      funext t; exact hu _ (hexp t x hx)
    have hd1 : HasDerivAt (fun t : ℝ ↦ dotProduct u (NormedSpace.exp (t • A) *ᵥ x))
        (dotProduct u (A *ᵥ x)) 0 := by
      have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
      simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h1
      simpa only [Function.comp_def, dotMulVecCLM_apply] using
        (dotMulVecCLM u x).hasFDerivAt.comp_hasDerivAt 0 h1
    exact hd1.unique (hconst.symm ▸ hasDerivAt_const 0 (0 : ℝ))
  · intro hA t x hx
    exact exp_mulVec_mem_of_invariant (fun y hy ↦ by
      rw [Matrix.smul_mulVec]; exact W.smul_mem t (hA y hy)) hx

/-- The subspace $\{A \in M_n(\mathbb{R}) \mid A W \subseteq W\}$ of matrices stabilizing $W$. -/
def glSubspaceStabSubmodule {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := { A : Matrix (Fin n) (Fin n) ℝ | ∀ x ∈ W, A *ᵥ x ∈ W }
  add_mem' {A B} hA hB x hx := by rw [Matrix.add_mulVec]; exact W.add_mem (hA x hx) (hB x hx)
  zero_mem' x _ := by rw [Matrix.zero_mulVec]; exact W.zero_mem
  smul_mem' c {A} hA x hx := by rw [Matrix.smul_mulVec]; exact W.smul_mem c (hA x hx)

theorem glSubspaceStabSubmodule_def {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    (glSubspaceStabSubmodule W : Set (Matrix (Fin n) (Fin n) ℝ)) =
      { A : Matrix (Fin n) (Fin n) ℝ | ∀ x ∈ W, A *ᵥ x ∈ W } := by rfl

@[simp] theorem mem_glSubspaceStabSubmodule_iff {n : ℕ} {W : Submodule ℝ (Fin n → ℝ)}
    {A : Matrix (Fin n) (Fin n) ℝ} :
    A ∈ glSubspaceStabSubmodule W ↔ ∀ x ∈ W, A *ᵥ x ∈ W := by rfl

private theorem finrank_inf_slSubmodule_add_one {n : ℕ} (hn : 1 ≤ n)
    {S : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ)} (h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ S) :
    Module.finrank ℝ ↥(S ⊓ slSubmodule n) + 1 = Module.finrank ℝ S := by
  set trS : S →ₗ[ℝ] ℝ := (Matrix.traceLinearMap (Fin n) ℝ ℝ).comp S.subtype
  have hsurj : Function.Surjective trS := fun r ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨⟨(r / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ), S.smul_mem _ h1⟩, ?_⟩
    change ((r / (n : ℝ)) • (1 : Matrix (Fin n) (Fin n) ℝ)).trace = r
    simp [Matrix.trace_one, hn0]
  have hrn := LinearMap.finrank_range_add_finrank_ker trS
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at hrn
  have hker : LinearMap.ker trS ≃ₗ[ℝ] ↥(S ⊓ slSubmodule n) :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun y ↦ ⟨⟨y.1, y.2.1⟩, y.2.2⟩, left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl,
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [hker.finrank_eq] at hrn; omega

/-- Dimension of $\mathfrak{sl}_n(\mathbb{R})$ for $n \ge 1$: $\dim \mathfrak{sl}_n(\mathbb{R}) =
n^2 - 1$. -/
theorem finrank_slSubmodule {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (slSubmodule n) = n ^ 2 - 1 := by
  have h := finrank_inf_slSubmodule_add_one hn (S := ⊤) Submodule.mem_top
  rw [top_inf_eq, finrank_top, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self,
    mul_one, ← sq] at h
  omega

/-- Dimension of the Lie algebra of `PGLReal n`: $\dim PGL(n, \mathbb{R}) = n^2 - 1$ for
$n \ge 1$ (L1167, L1205). -/
theorem finrank_pglRealLieAlgebra {n : ℕ} (hn : 1 ≤ n) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) = n ^ 2 - 1 := by
  rw [(pglRealLieEquivSL n).finrank_eq, finrank_slSubmodule hn]

private theorem finrank_linearMap_eq_mul {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [FiniteDimensional ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] [FiniteDimensional ℝ V₂] :
    Module.finrank ℝ (V₁ →ₗ[ℝ] V₂) = Module.finrank ℝ V₁ * Module.finrank ℝ V₂ := by
  rw [Module.finrank_linearMap]

/-- Exact dimension of $\{A \in M_n(\mathbb{R}) \mid A W \subseteq W\}$:
$n^2 - \dim(W)(n - \dim(W))$. -/
theorem finrank_glSubspaceStabSubmodule {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (glSubspaceStabSubmodule W) =
      n ^ 2 - Module.finrank ℝ W * (n - Module.finrank ℝ W) := by
  obtain ⟨C, hWC⟩ := Submodule.exists_isCompl W
  let e : (W × C) ≃ₗ[ℝ] (Fin n → ℝ) := Submodule.prodEquivOfIsCompl W C hWC
  have heW : ∀ w : W, e (w, 0) = (w : Fin n → ℝ) := fun w ↦ by simp [e]
  have he_mem : ∀ x : Fin n → ℝ, x ∈ W ↔ (e.symm x).2 = 0 := fun x ↦ by
    constructor
    · intro hx; rw [show x = e (⟨x, hx⟩, 0) from (heW ⟨x, hx⟩).symm, e.symm_apply_apply]
    · intro h2
      have hxe : x = e ((e.symm x).1, 0) := by
        conv_lhs => rw [← e.apply_symm_apply x]
        congr 1; exact Prod.ext rfl h2
      rw [hxe, heW]; exact (e.symm x).1.2
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (W →ₗ[ℝ] C) :=
    { toFun := fun A ↦ (LinearMap.snd ℝ W C).comp
        (e.symm.toLinearMap.comp ((Matrix.toLin' A).comp (e.toLinearMap.comp
          (LinearMap.inl ℝ W C))))
      map_add' := fun A B ↦ by ext x; simp [Matrix.toLin'_apply, map_add]
      map_smul' := fun c A ↦ by ext x; simp [Matrix.toLin'_apply, map_smul] }
  have hker : LinearMap.ker Φ = glSubspaceStabSubmodule W := by
    ext A
    rw [LinearMap.mem_ker, mem_glSubspaceStabSubmodule_iff, LinearMap.ext_iff]
    constructor
    · intro h x hx
      have h0 := h ⟨x, hx⟩
      rw [he_mem]; simpa [Φ, Matrix.toLin'_apply, heW] using h0
    · intro h w
      have h0 := (he_mem (A *ᵥ (w : Fin n → ℝ))).mp (h w.1 w.2)
      simpa [Φ, Matrix.toLin'_apply, heW] using h0
  have hsurj : Function.Surjective Φ := fun g ↦ by
    let L : (W × C) →ₗ[ℝ] (W × C) :=
      { toFun := fun p ↦ (0, g p.1)
        map_add' := fun p q ↦ by simp [map_add]
        map_smul' := fun c p ↦ by simp [map_smul] }
    refine ⟨Matrix.toLin'.symm (e.toLinearMap.comp (L.comp e.symm.toLinearMap)), ?_⟩
    ext w; simp [Φ, L]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, ← sq, finrank_linearMap_eq_mul] at hrn
  have hCdim : Module.finrank ℝ C = n - Module.finrank ℝ W := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hWC
    rw [Module.finrank_pi, Fintype.card_fin] at hadd; omega
  rw [hCdim] at hrn; omega

/-- Exact dimension of $\{A \in M_n(\mathbb{R}) \mid A W \subseteq W \land A U \subseteq U\}$ for
a nested flag $W \le U \le \mathbb{R}^n$:
$n^2 - \dim(W)(n - \dim(W)) - (\dim(U) - \dim(W))(n - \dim(U))$. -/
theorem finrank_glFlagStabSubmodule {n : ℕ} {W U : Submodule ℝ (Fin n → ℝ)} (hWU : W ≤ U) :
    Module.finrank ℝ ↥(glSubspaceStabSubmodule W ⊓ glSubspaceStabSubmodule U) =
      n ^ 2 - Module.finrank ℝ W * (n - Module.finrank ℝ W) -
        (Module.finrank ℝ U - Module.finrank ℝ W) * (n - Module.finrank ℝ U) := by
  obtain ⟨C₂, hUC₂⟩ := Submodule.exists_isCompl U
  obtain ⟨C₁', hWC₁'⟩ := Submodule.exists_isCompl (W.comap U.subtype)
  let eWsub : W ≃ₗ[ℝ] ↥(W.comap U.subtype) :=
    { toFun := fun w ↦ ⟨⟨w.1, hWU w.2⟩, w.2⟩
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun w ↦ ⟨w.1.1, w.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eU : (W × C₁') ≃ₗ[ℝ] U :=
    (LinearEquiv.prodCongr eWsub (LinearEquiv.refl ℝ C₁')).trans
      (Submodule.prodEquivOfIsCompl _ _ hWC₁')
  let e : ((W × C₁') × C₂) ≃ₗ[ℝ] (Fin n → ℝ) :=
    (LinearEquiv.prodCongr eU (LinearEquiv.refl ℝ C₂)).trans
      (Submodule.prodEquivOfIsCompl U C₂ hUC₂)
  have he_W : ∀ w : W, e ((w, 0), 0) = (w : Fin n → ℝ) := fun w ↦ by simp [e, eU, eWsub]
  have he_C₁ : ∀ c₁ : C₁', e ((0, c₁), 0) = (c₁.1 : Fin n → ℝ) := fun c₁ ↦ by simp [e, eU, eWsub]
  have he_symm_W : ∀ x : Fin n → ℝ, x ∈ W ↔ (e.symm x).1.2 = 0 ∧ (e.symm x).2 = 0 := fun x ↦ by
    constructor
    · intro hx
      rw [show x = e ((⟨x, hx⟩, 0), 0) from (he_W ⟨x, hx⟩).symm, e.symm_apply_apply]
      exact ⟨rfl, rfl⟩
    · rintro ⟨hc₁, hc₂⟩
      have hxe : x = e (((e.symm x).1.1, 0), 0) := by
        conv_lhs => rw [← e.apply_symm_apply x]
        congr 1; exact Prod.ext (Prod.ext rfl hc₁) hc₂
      rw [hxe, he_W]; exact (e.symm x).1.1.2
  have he_symm_U : ∀ x : Fin n → ℝ, x ∈ U ↔ (e.symm x).2 = 0 := fun x ↦ by
    constructor
    · intro hx
      have hx' : x = e (eU.symm ⟨x, hx⟩, 0) := by simp [e]
      rw [hx', e.symm_apply_apply]
    · intro hc₂
      have hxe : x = e ((e.symm x).1, 0) := by
        conv_lhs => rw [← e.apply_symm_apply x]
        congr 1; exact Prod.ext rfl hc₂
      rw [hxe]
      have hU0 : e ((e.symm x).1, 0) = ((eU (e.symm x).1 : U) : Fin n → ℝ) := by simp [e]
      rw [hU0]; exact (eU (e.symm x).1).2
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((W →ₗ[ℝ] C₁') × (W →ₗ[ℝ] C₂) × (C₁' →ₗ[ℝ] C₂)) :=
    { toFun := fun A ↦
        let f := e.symm.toLinearMap.comp ((Matrix.toLin' A).comp e.toLinearMap)
        (LinearMap.snd ℝ W C₁' |>.comp (LinearMap.fst ℝ (W × C₁') C₂) |>.comp f |>.comp
            ((LinearMap.inl ℝ (W × C₁') C₂).comp (LinearMap.inl ℝ W C₁')),
         LinearMap.snd ℝ (W × C₁') C₂ |>.comp f |>.comp
            ((LinearMap.inl ℝ (W × C₁') C₂).comp (LinearMap.inl ℝ W C₁')),
         LinearMap.snd ℝ (W × C₁') C₂ |>.comp f |>.comp
            ((LinearMap.inl ℝ (W × C₁') C₂).comp (LinearMap.inr ℝ W C₁')))
      map_add' := fun A B ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext; simp [Matrix.toLin'_apply, map_add])
      map_smul' := fun c A ↦ by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext; simp [Matrix.toLin'_apply, map_smul]) }
  have hker : LinearMap.ker Φ = glSubspaceStabSubmodule W ⊓ glSubspaceStabSubmodule U := by
    ext A
    rw [LinearMap.mem_ker, Submodule.mem_inf, mem_glSubspaceStabSubmodule_iff,
      mem_glSubspaceStabSubmodule_iff]
    constructor
    · intro h
      have h1 : ∀ w : W, (e.symm (A *ᵥ (w : Fin n → ℝ))).1.2 = 0 := fun w ↦ by
        have := congrArg (fun p ↦ p.1 w) h
        simpa [Φ, Matrix.toLin'_apply, he_W] using this
      have h2 : ∀ w : W, (e.symm (A *ᵥ (w : Fin n → ℝ))).2 = 0 := fun w ↦ by
        have := congrArg (fun p ↦ p.2.1 w) h
        simpa [Φ, Matrix.toLin'_apply, he_W] using this
      have h3 : ∀ c₁ : C₁', (e.symm (A *ᵥ (c₁.1 : Fin n → ℝ))).2 = 0 := fun c₁ ↦ by
        have := congrArg (fun p ↦ p.2.2 c₁) h
        simpa [Φ, Matrix.toLin'_apply, he_C₁] using this
      refine ⟨fun x hx ↦ (he_symm_W _).mpr ⟨h1 ⟨x, hx⟩, h2 ⟨x, hx⟩⟩, fun x hx ↦ ?_⟩
      rcases hq : eU.symm ⟨x, hx⟩ with ⟨w, c₁⟩
      have hdecomp : x = (w : Fin n → ℝ) + (c₁.1 : Fin n → ℝ) := by
        have h := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)
        rw [hq] at h; simpa [eU, eWsub] using h.symm
      rw [hdecomp, Matrix.mulVec_add]
      exact U.add_mem (hWU ((he_symm_W _).mpr ⟨h1 w, h2 w⟩)) ((he_symm_U _).mpr (h3 c₁))
    · rintro ⟨hW, hU⟩
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · apply LinearMap.ext; intro w
        have h := ((he_symm_W _).mp (hW w.1 w.2)).1
        simpa [Φ, Matrix.toLin'_apply, he_W] using h
      · apply LinearMap.ext; intro w
        have h := ((he_symm_W _).mp (hW w.1 w.2)).2
        simpa [Φ, Matrix.toLin'_apply, he_W] using h
      · apply LinearMap.ext; intro c₁
        have h := (he_symm_U _).mp (hU c₁.1.1 c₁.1.2)
        simpa [Φ, Matrix.toLin'_apply, he_C₁] using h
  have hsurj : Function.Surjective Φ := by
    rintro ⟨g₁, g₂, g₃⟩
    let L : ((W × C₁') × C₂) →ₗ[ℝ] ((W × C₁') × C₂) :=
      { toFun := fun p ↦ ((0, g₁ p.1.1), g₂ p.1.1 + g₃ p.1.2)
        map_add' := fun p q ↦ by simp [map_add]; abel
        map_smul' := fun c p ↦ by simp [map_smul] }
    refine ⟨Matrix.toLin'.symm (e.toLinearMap.comp (L.comp e.symm.toLinearMap)), ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext w; simp [Φ, L]
    · ext w; simp [Φ, L]
    · ext c₁; simp [Φ, L]
  have hrn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hker, Module.finrank_matrix,
    Fintype.card_fin, Module.finrank_self, mul_one, ← sq, Module.finrank_prod, Module.finrank_prod,
    finrank_linearMap_eq_mul, finrank_linearMap_eq_mul, finrank_linearMap_eq_mul] at hrn
  have hC₂dim : Module.finrank ℝ C₂ = n - Module.finrank ℝ U := by
    have hadd := Submodule.finrank_add_eq_of_isCompl hUC₂
    rw [Module.finrank_pi, Fintype.card_fin] at hadd; omega
  have hC₁dim : Module.finrank ℝ C₁' = Module.finrank ℝ U - Module.finrank ℝ W := by
    have hadd := eU.finrank_eq; rw [Module.finrank_prod] at hadd; omega
  have hWleU : Module.finrank ℝ W ≤ Module.finrank ℝ U := Submodule.finrank_mono hWU
  have hUlen : Module.finrank ℝ U ≤ n := by
    simpa [Module.finrank_pi] using Submodule.finrank_le U
  rw [hC₁dim, hC₂dim] at hrn
  have hmul : Module.finrank ℝ W * (Module.finrank ℝ U - Module.finrank ℝ W) +
      Module.finrank ℝ W * (n - Module.finrank ℝ U) =
      Module.finrank ℝ W * (n - Module.finrank ℝ W) := by
    rw [← Nat.mul_add]; congr 1; omega
  omega

/-- Exact dimension of the Lie algebra of $\mathrm{Stab}_{PGL(n, \mathbb{R})}(W)$ for $n \ge 1$:
$n^2 - \dim(W)(n - \dim(W)) - 1$ (L1205). -/
theorem finrank_lieSubalgebra_pglRealSubspaceStab {n : ℕ} (hn : 1 ≤ n)
    (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n)) (pglRealSubspaceStab W)) =
      n ^ 2 - Module.finrank ℝ W * (n - Module.finrank ℝ W) - 1 := by
  have heq : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
      (pglRealSubspaceStab W)).toSubmodule ≃ₗ[ℝ]
      ↥(glSubspaceStabSubmodule W ⊓ slSubmodule n) :=
    { toFun := fun X ↦ ⟨(pglRealLieEquivSL n X.1).1,
        (mem_lieSubalgebra_pglRealSubspaceStab_iff W X.1).mp X.2,
        (pglRealLieEquivSL n X.1).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul])
      invFun := fun A ↦ ⟨(pglRealLieEquivSL n).symm ⟨A.1, A.2.2⟩,
        (mem_lieSubalgebra_pglRealSubspaceStab_iff W _).mpr (by
          simpa using A.2.1)⟩
      left_inv := fun X ↦ Subtype.ext ((pglRealLieEquivSL n).symm_apply_apply X.1)
      right_inv := fun A ↦ Subtype.ext (by simp) }
  change Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
    (pglRealSubspaceStab W)).toSubmodule = _
  rw [heq.finrank_eq]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈ glSubspaceStabSubmodule W :=
    fun x hx ↦ by simpa using hx
  have htr := finrank_inf_slSubmodule_add_one hn h1
  rw [finrank_glSubspaceStabSubmodule W] at htr; omega

private theorem nat_mul_sub_add_one_le_sq {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    k * (n - k) + 1 ≤ n ^ 2 := by
  have h : k * (n - k) ≤ n * (n - 1) := by
    by_cases hk0 : k = 0
    · subst hk0; simp
    · calc k * (n - k) ≤ n * (n - k) := Nat.mul_le_mul_right _ hk
        _ ≤ n * (n - 1) := Nat.mul_le_mul_left _ (by omega)
  have hsq : n * (n - 1) + n = n ^ 2 := by
    calc n * (n - 1) + n = n * (n - 1 + 1) := by rw [Nat.mul_add, mul_one]
      _ = n * n := by rw [Nat.sub_add_cancel hn]
      _ = n ^ 2 := (sq n).symm
  omega

/-- Exact codimension of $\mathrm{Lie}(\mathrm{Stab}_{PGL(n, \mathbb{R})}(W))$ in
$\mathfrak{pgl}_n(\mathbb{R})$: $\dim(W)(n - \dim(W))$ (L1205, L1219). -/
theorem finrank_quot_lieSubalgebra_pglRealSubspaceStab {n : ℕ} (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n)) (pglRealSubspaceStab W)).toSubmodule) =
      Module.finrank ℝ W * (n - Module.finrank ℝ W) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) :=
    Module.Finite.equiv (pglRealLieEquivSL n).symm
  have hq := Submodule.finrank_quotient_add_finrank
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n)) (pglRealSubspaceStab W)).toSubmodule
  cases n with
  | zero =>
    have hW0 : Module.finrank ℝ W = 0 := by
      have hle : Module.finrank ℝ W ≤ 0 := by
        simpa [Module.finrank_pi] using Submodule.finrank_le W
      omega
    have h0 : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel 0) (PGLReal 0)) = 0 := by
      rw [(pglRealLieEquivSL 0).finrank_eq]
      have hle : Module.finrank ℝ (slSubmodule 0) ≤ 0 := by
        simpa [Module.finrank_matrix] using Submodule.finrank_le (slSubmodule 0)
      omega
    rw [h0] at hq; rw [hW0]; omega
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hG := finrank_pglRealLieAlgebra hn
    have hH := finrank_lieSubalgebra_pglRealSubspaceStab hn W
    have hWle : Module.finrank ℝ W ≤ m + 1 := by
      simpa [Module.finrank_pi] using Submodule.finrank_le W
    have hsq := nat_mul_sub_add_one_le_sq hn hWle
    change Module.finrank ℝ (_ ⧸ _) + Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel (m + 1))) (pglRealSubspaceStab W)) = _ at hq
    rw [hG, hH] at hq; omega

/-- Exact dimension of the Lie algebra of the incident flag stabilizer
$\mathrm{Stab}_{PGL}(W) \cap \mathrm{Stab}_{PGL}(U)$ for $W \le U$ and $n \ge 1$:
$n^2 - \dim(W)(n - \dim(W)) - (\dim(U) - \dim(W))(n - \dim(U)) - 1$ (L1207). -/
theorem finrank_lieSubalgebra_pglRealFlagStab {n : ℕ} (hn : 1 ≤ n)
    {W U : Submodule ℝ (Fin n → ℝ)} (hWU : W ≤ U) :
    Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
        (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)) =
      n ^ 2 - Module.finrank ℝ W * (n - Module.finrank ℝ W) -
        (Module.finrank ℝ U - Module.finrank ℝ W) * (n - Module.finrank ℝ U) - 1 := by
  have hinf := TauCeti.Lie.lieSubalgebraOfSubgroup_inf (I := 𝓘(ℝ, SLpmLieModel n))
    (isClosed_pglRealSubspaceStab W) (isClosed_pglRealSubspaceStab U)
  have heq : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
      (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)).toSubmodule ≃ₗ[ℝ]
      ↥((glSubspaceStabSubmodule W ⊓ glSubspaceStabSubmodule U) ⊓ slSubmodule n) :=
    { toFun := fun X ↦
        have hX : X.1 ∈ lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
            (pglRealSubspaceStab W) ⊓
            lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n)) (pglRealSubspaceStab U) :=
          hinf ▸ X.2
        ⟨(pglRealLieEquivSL n X.1).1,
          ⟨(mem_lieSubalgebra_pglRealSubspaceStab_iff W X.1).mp hX.1,
           (mem_lieSubalgebra_pglRealSubspaceStab_iff U X.1).mp hX.2⟩,
          (pglRealLieEquivSL n X.1).2⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [map_add])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [map_smul])
      invFun := fun A ↦ ⟨(pglRealLieEquivSL n).symm ⟨A.1, A.2.2⟩, by
        rw [LieSubalgebra.mem_toSubmodule, hinf]
        exact ⟨(mem_lieSubalgebra_pglRealSubspaceStab_iff W _).mpr (by simpa using A.2.1.1),
               (mem_lieSubalgebra_pglRealSubspaceStab_iff U _).mpr (by simpa using A.2.1.2)⟩⟩
      left_inv := fun X ↦ Subtype.ext ((pglRealLieEquivSL n).symm_apply_apply X.1)
      right_inv := fun A ↦ Subtype.ext (by simp) }
  change Module.finrank ℝ (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
    (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)).toSubmodule = _
  rw [heq.finrank_eq]
  have h1 : (1 : Matrix (Fin n) (Fin n) ℝ) ∈
      glSubspaceStabSubmodule W ⊓ glSubspaceStabSubmodule U :=
    ⟨fun x hx ↦ by simpa using hx, fun x hx ↦ by simpa using hx⟩
  have htr := finrank_inf_slSubmodule_add_one hn h1
  rw [finrank_glFlagStabSubmodule hWU] at htr; omega

private theorem nat_flag_codim_add_one_le_sq {n k l : ℕ} (hn : 1 ≤ n) (hkl : k ≤ l) (hln : l ≤ n) :
    k * (n - k) + (l - k) * (n - l) + 1 ≤ n ^ 2 := by
  have hz : (k : ℤ) * ((n : ℤ) - k) + ((l : ℤ) - k) * ((n : ℤ) - l) + 1 ≤ (n : ℤ) ^ 2 := by
    have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    have hlk : (0 : ℤ) ≤ (l : ℤ) - k := by omega
    have hnl : (0 : ℤ) ≤ (n : ℤ) - l := by omega
    have hpos : (1 : ℤ) ≤ (k : ℤ) ^ 2 + ((l : ℤ) - k) ^ 2 + ((n : ℤ) - l) ^ 2 := by
      have hcases : (1 : ℤ) ≤ k ∨ (1 : ℤ) ≤ (l : ℤ) - k ∨ (1 : ℤ) ≤ (n : ℤ) - l := by omega
      rcases hcases with h | h | h <;> nlinarith
    have hid : (n : ℤ) ^ 2 - ((k : ℤ) * ((n : ℤ) - k) + ((l : ℤ) - k) * ((n : ℤ) - l)) =
        (k : ℤ) ^ 2 + ((l : ℤ) - k) ^ 2 + ((n : ℤ) - l) ^ 2 +
          (k : ℤ) * ((l : ℤ) - k) + (k : ℤ) * ((n : ℤ) - l) + ((l : ℤ) - k) * ((n : ℤ) - l) := by
      ring
    nlinarith
  zify [hkl, hln, le_trans hkl hln]
  exact hz

/-- Exact codimension of the incident flag stabilizer Lie algebra in $\mathfrak{pgl}_n(\mathbb{R})$:
$\dim(W)(n - \dim(W)) + (\dim(U) - \dim(W))(n - \dim(U))$ (L1207). -/
theorem finrank_quot_lieSubalgebra_pglRealFlagStab {n : ℕ}
    {W U : Submodule ℝ (Fin n → ℝ)} (hWU : W ≤ U) :
    Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n) ⧸
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
        (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)).toSubmodule) =
      Module.finrank ℝ W * (n - Module.finrank ℝ W) +
        (Module.finrank ℝ U - Module.finrank ℝ W) * (n - Module.finrank ℝ U) := by
  have : FiniteDimensional ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n)) :=
    Module.Finite.equiv (pglRealLieEquivSL n).symm
  have hq := Submodule.finrank_quotient_add_finrank
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
      (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)).toSubmodule
  cases n with
  | zero =>
    have hW0 : Module.finrank ℝ W = 0 := by
      have hle : Module.finrank ℝ W ≤ 0 := by simpa [Module.finrank_pi] using Submodule.finrank_le W
      omega
    have hU0 : Module.finrank ℝ U = 0 := by
      have hle : Module.finrank ℝ U ≤ 0 := by simpa [Module.finrank_pi] using Submodule.finrank_le U
      omega
    have h0 : Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel 0) (PGLReal 0)) = 0 := by
      rw [(pglRealLieEquivSL 0).finrank_eq]
      have hle : Module.finrank ℝ (slSubmodule 0) ≤ 0 := by
        simpa [Module.finrank_matrix] using Submodule.finrank_le (slSubmodule 0)
      omega
    rw [h0] at hq; rw [hW0, hU0]; omega
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hG := finrank_pglRealLieAlgebra hn
    have hH := finrank_lieSubalgebra_pglRealFlagStab hn hWU
    have hWleU : Module.finrank ℝ W ≤ Module.finrank ℝ U := Submodule.finrank_mono hWU
    have hUlen : Module.finrank ℝ U ≤ m + 1 := by
      simpa [Module.finrank_pi] using Submodule.finrank_le U
    have hsum := nat_flag_codim_add_one_le_sq hn hWleU hUlen
    change Module.finrank ℝ (_ ⧸ _) + Module.finrank ℝ
      (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel (m + 1)))
        (pglRealSubspaceStab W ⊓ pglRealSubspaceStab U)) = _ at hq
    rw [hG, hH] at hq; omega

end PGLRealLieAlgebra

/-! ### Projective subspace realisations and Maxwell bounds (L1166–1222) -/

section ProjectiveConfigurations

variable {V E : Type*}

/-- Graph-of-groups realisation $\rho(\Gamma)$ in $PGL(n, \mathbb{R})$ associated to an assignment
of subspaces $W_v, U_e \le \mathbb{R}^n$ (L1192–1202). -/
def projectiveSubspaceRealisation {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) :
    Realisation Γ (PGL(Fin n, ℝ)) where
  subgroup | Sum.inl v => pglSubspaceStab (W v) | Sum.inr e => pglSubspaceStab (U e)

theorem projectiveSubspaceRealisation_def {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) :
    projectiveSubspaceRealisation Γ W U =
      ⟨fun | Sum.inl v => pglSubspaceStab (W v) | Sum.inr e => pglSubspaceStab (U e)⟩ := by rfl

@[simp] theorem projectiveSubspaceRealisation_subgroup_inl {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) (v : V) :
    (projectiveSubspaceRealisation Γ W U).subgroup (Sum.inl v) = pglSubspaceStab (W v) := by rfl

@[simp] theorem projectiveSubspaceRealisation_subgroup_inr {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) (e : E) :
    (projectiveSubspaceRealisation Γ W U).subgroup (Sum.inr e) = pglSubspaceStab (U e) := by rfl

/-- Graph-of-groups Lie realisation $\rho(\Gamma)$ in `PGLReal n` associated to subspaces
$W_v, U_e \le \mathbb{R}^n$. -/
noncomputable def projectiveSubspaceLieRealisation {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) :
    Realisation Γ (PGLReal n) where
  subgroup | Sum.inl v => pglRealSubspaceStab (W v) | Sum.inr e => pglRealSubspaceStab (U e)

theorem projectiveSubspaceLieRealisation_def {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) :
    projectiveSubspaceLieRealisation Γ W U =
      ⟨fun | Sum.inl v => pglRealSubspaceStab (W v) | Sum.inr e => pglRealSubspaceStab (U e)⟩ := by
  rfl

@[simp] theorem projectiveSubspaceLieRealisation_subgroup_inl {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) (v : V) :
    (projectiveSubspaceLieRealisation Γ W U).subgroup (Sum.inl v) =
      pglRealSubspaceStab (W v) := by rfl

@[simp] theorem projectiveSubspaceLieRealisation_subgroup_inr {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) (e : E) :
    (projectiveSubspaceLieRealisation Γ W U).subgroup (Sum.inr e) =
      pglRealSubspaceStab (U e) := by rfl

/-- Every projective subspace configuration yields a Lie graph-of-groups realisation in
`PGLReal n` (L1167). -/
theorem isLieRealisation_projectiveSubspaceLieRealisation {n : ℕ} (Γ : IncidenceHypergraph V E)
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ)) :
    IsLieRealisation (projectiveSubspaceLieRealisation Γ W U) := by
  rw [isLieRealisation_iff]; intro x
  cases x with
  | inl v => exact isClosed_pglRealSubspaceStab (W v)
  | inr e => exact isClosed_pglRealSubspaceStab (U e)

/-- Pushing `projectiveSubspaceLieRealisation` forward along `pglRealEquivPGL` yields
`projectiveSubspaceRealisation`. -/
theorem mapRealisation_pglRealEquivPGL_projectiveSubspaceLieRealisation {n : ℕ}
    (Γ : IncidenceHypergraph V E) (W : V → Submodule ℝ (Fin n → ℝ))
    (U : E → Submodule ℝ (Fin n → ℝ)) :
    mapRealisation (pglRealEquivPGL n).toMonoidHom (projectiveSubspaceLieRealisation Γ W U) =
      projectiveSubspaceRealisation Γ W U := by
  apply Realisation.ext; funext x
  cases x with
  | inl v =>
    rw [mapRealisation_subgroup, projectiveSubspaceLieRealisation_subgroup_inl,
      projectiveSubspaceRealisation_subgroup_inl, pglRealSubspaceStab_def]
    exact Subgroup.map_comap_eq_self_of_surjective (pglRealEquivPGL n).surjective _
  | inr e =>
    rw [mapRealisation_subgroup, projectiveSubspaceLieRealisation_subgroup_inr,
      projectiveSubspaceRealisation_subgroup_inr, pglRealSubspaceStab_def]
    exact Subgroup.map_comap_eq_self_of_surjective (pglRealEquivPGL n).surjective _

/-- General Maxwell-type lower bound for configurations of $k$- and $\ell$-dimensional subspaces
of $\mathbb{R}^n$ (i.e. $(k-1)$- and $(\ell-1)$-dimensional subspaces of $\mathbb{R}P^{n-1}$):
$k(n - k)|V| + \ell(n - \ell)|E| - k(n - \ell)|I| \le \dim(\pi(A))$ (L1218–1220). -/
theorem projectiveSubspace_maxwell_bound [Fintype V] [Fintype E] {n k l : ℕ}
    (Γ : IncidenceHypergraph V E) [Fintype (Incidence Γ)]
    (W : V → Submodule ℝ (Fin n → ℝ)) (U : E → Submodule ℝ (Fin n → ℝ))
    (hW : ∀ v : V, Module.finrank ℝ (W v) = k)
    (hU : ∀ e : E, Module.finrank ℝ (U e) = l)
    (hinc : ∀ (v : V) (e : E), Γ.inc v e → W v ≤ U e) :
    ((k * (n - k) : ℕ) : ℤ) * (Fintype.card V : ℤ) +
      ((l * (n - l) : ℕ) : ℤ) * (Fintype.card E : ℤ) -
      ((k * (n - l) : ℕ) : ℤ) * (Fintype.card (Incidence Γ) : ℤ) ≤
      Module.finrank ℝ
        (lieInfMotionSpace 𝓘(ℝ, SLpmLieModel n) (projectiveSubspaceLieRealisation Γ W U)) := by
  refine maxwellincLie_const_codim (I := 𝓘(ℝ, SLpmLieModel n))
    (projectiveSubspaceLieRealisation Γ W U) (k₁ := ((k * (n - k) : ℕ) : ℤ))
    (k₂ := ((l * (n - l) : ℕ) : ℤ)) (lam := ((k * (n - l) : ℕ) : ℤ)) ?_ ?_ ?_
  · intro v
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl,
      projectiveSubspaceLieRealisation_subgroup_inl]
    have h := finrank_quot_lieSubalgebra_pglRealSubspaceStab (W v)
    rw [hW v] at h; exact_mod_cast h
  · intro e
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inl,
      projectiveSubspaceLieRealisation_subgroup_inr]
    have h := finrank_quot_lieSubalgebra_pglRealSubspaceStab (U e)
    rw [hU e] at h; exact_mod_cast h
  · intro i
    rw [lieSubalgebraAt_apply, Realisation.subgroupAt_inr,
      projectiveSubspaceLieRealisation_subgroup_inl, projectiveSubspaceLieRealisation_subgroup_inr]
    have hWU : W i.vertex ≤ U i.edge := hinc i.vertex i.edge i.inc_mem
    have hkl : k ≤ l := by rw [← hW i.vertex, ← hU i.edge]; exact Submodule.finrank_mono hWU
    have h := finrank_quot_lieSubalgebra_pglRealFlagStab hWU
    rw [hW i.vertex, hU i.edge] at h
    have hnat : k * (n - k) + (l - k) * (n - l) + k * (n - l) =
        k * (n - k) + l * (n - l) := by
      have : (l - k) * (n - l) + k * (n - l) = l * (n - l) := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hkl]
      omega
    have hz : (Module.finrank ℝ (LeftInvariantDerivation 𝓘(ℝ, SLpmLieModel n) (PGLReal n) ⧸
        (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, SLpmLieModel n))
          (pglRealSubspaceStab (W i.vertex) ⊓ pglRealSubspaceStab (U i.edge))).toSubmodule) : ℤ) =
        ((k * (n - k) + (l - k) * (n - l) : ℕ) : ℤ) := by exact_mod_cast h
    rw [hz]
    have hnat_z : ((k * (n - k) + (l - k) * (n - l) : ℕ) : ℤ) + ((k * (n - l) : ℕ) : ℤ) =
        ((k * (n - k) : ℕ) : ℤ) + ((l * (n - l) : ℕ) : ℤ) := by exact_mod_cast hnat
    linarith

/-- Specialization to point and line configurations in $\mathbb{R}P^2$ ($n = 3, k = 1, \ell = 2$):
$2|V| + 2|E| - |I| \le \dim(\pi(A))$ (L1174, L1222). -/
theorem projectivePlane_pointLine_maxwell_bound [Fintype V] [Fintype E]
    (Γ : IncidenceHypergraph V E) [Fintype (Incidence Γ)]
    (p : V → ℙ ℝ (Fin 3 → ℝ)) (L : E → Projectivization.Subspace ℝ (Fin 3 → ℝ))
    (hL : ∀ e : E, Module.finrank ℝ (Projectivization.Subspace.submodule (L e)) = 2)
    (hinc : ∀ (v : V) (e : E), Γ.inc v e → p v ∈ L e) :
    2 * (Fintype.card V : ℤ) + 2 * (Fintype.card E : ℤ) - (Fintype.card (Incidence Γ) : ℤ) ≤
      Module.finrank ℝ (lieInfMotionSpace 𝓘(ℝ, SLpmLieModel 3)
        (projectiveSubspaceLieRealisation Γ (fun v ↦ (p v).submodule)
          (fun e ↦ Projectivization.Subspace.submodule (L e)))) := by
  have h := projectiveSubspace_maxwell_bound (n := 3) (k := 1) (l := 2) Γ
    (fun v ↦ (p v).submodule) (fun e ↦ Projectivization.Subspace.submodule (L e))
    (fun v ↦ (p v).finrank_submodule) hL (fun v e hve ↦ by
      have hp : p v ∈ L e := hinc v e hve
      rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
      intro hne
      rw [Projectivization.Subspace.mem_carrier_iff, Projectivization.mk_rep]; exact hp)
  simpa only [Nat.reduceSub, mul_one, one_mul, Nat.cast_ofNat, Nat.cast_one] using h

end ProjectiveConfigurations

/-! ### Projective duality involution and groupoid isomorphism (L1224–1260) -/

section ProjectiveDuality

/-- The contragredient automorphism $A \mapsto (A^T)^{-1}$ of $\mathrm{GL}_n(\mathbb{R})$. -/
def glDualAut (n : ℕ) : GL (Fin n) ℝ ≃* GL (Fin n) ℝ where
  toFun g :=
    { val := ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ
      inv := (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one] }
  invFun g :=
    { val := ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ
      inv := (g : Matrix (Fin n) (Fin n) ℝ)ᵀ
      val_inv := by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        Matrix.transpose_one]
      inv_val := by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.transpose_one] }
  left_inv g := Units.ext (Matrix.transpose_transpose _)
  right_inv g := Units.ext (Matrix.transpose_transpose _)
  map_mul' g₁ g₂ := Units.ext <| by
    change (((g₁ * g₂)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      ((g₁⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ *
        ((g₂⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.transpose_mul]

@[simp] theorem glDualAut_val {n : ℕ} (g : GL (Fin n) ℝ) :
    (glDualAut n g : Matrix (Fin n) (Fin n) ℝ) =
      ((g⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rfl

theorem glDualAut_inv_val {n : ℕ} (g : GL (Fin n) ℝ) :
    (((glDualAut n g)⁻¹ : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) =
      (g : Matrix (Fin n) (Fin n) ℝ)ᵀ := by rfl

@[simp] theorem glDualAut_involutive (n : ℕ) (g : GL (Fin n) ℝ) :
    glDualAut n (glDualAut n g) = g := (glDualAut n).left_inv g

private def pglDualAutHom (n : ℕ) : PGL(Fin n, ℝ) →* PGL(Fin n, ℝ) :=
  Matrix.ProjGenLinGroup.lift (Matrix.ProjGenLinGroup.mk.comp (glDualAut n).toMonoidHom) <| by
    ext u
    change Matrix.ProjGenLinGroup.mk (glDualAut n (Matrix.GeneralLinearGroup.scalar (Fin n) u)) = 1
    have hsc : glDualAut n (Matrix.GeneralLinearGroup.scalar (Fin n) u) =
        Matrix.GeneralLinearGroup.scalar (Fin n) u⁻¹ := by
      apply Units.ext
      rw [glDualAut_val, ← map_inv, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
      ext i j; simp [Matrix.transpose_apply, Matrix.diagonal_apply, eq_comm]
    rw [hsc, Matrix.ProjGenLinGroup.mk_scalar]

/-- The involutive projective duality automorphism $D \colon PGL(n, \mathbb{R}) \xrightarrow{\sim}
PGL(n, \mathbb{R})$, $A \mapsto (A^T)^{-1}$ (L1226). -/
def pglDualAut (n : ℕ) : PGL(Fin n, ℝ) ≃* PGL(Fin n, ℝ) where
  toFun := pglDualAutHom n
  invFun := pglDualAutHom n
  left_inv g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    change Matrix.ProjGenLinGroup.mk (glDualAut n (glDualAut n A)) = Matrix.ProjGenLinGroup.mk A
    rw [glDualAut_involutive]
  right_inv g := by
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    change Matrix.ProjGenLinGroup.mk (glDualAut n (glDualAut n A)) = Matrix.ProjGenLinGroup.mk A
    rw [glDualAut_involutive]
  map_mul' := (pglDualAutHom n).map_mul

@[simp] theorem pglDualAut_mk (n : ℕ) (A : GL (Fin n) ℝ) :
    pglDualAut n (Matrix.ProjGenLinGroup.mk A) = Matrix.ProjGenLinGroup.mk (glDualAut n A) := by rfl

@[simp] theorem pglDualAut_involutive (n : ℕ) (g : PGL(Fin n, ℝ)) :
    pglDualAut n (pglDualAut n g) = g := (pglDualAut n).left_inv g

@[simp] theorem pglDualAut_symm (n : ℕ) : (pglDualAut n).symm = pglDualAut n := by rfl

/-- Projective duality maps the stabilizer of $U$ onto the stabilizer of $U^\perp$:
$D(\mathrm{Stab}(U)) = \mathrm{Stab}(U^*)$ (L1233–1235). -/
theorem map_pglDualAut_pglSubspaceStab {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    (pglSubspaceStab U).map (pglDualAut n).toMonoidHom = pglSubspaceStab (orthoComplement U) := by
  have hmem : ∀ A : GL (Fin n) ℝ,
      Matrix.ProjGenLinGroup.mk A ∈ pglSubspaceStab U ↔
        Matrix.ProjGenLinGroup.mk (glDualAut n A) ∈ pglSubspaceStab (orthoComplement U) := by
    intro A
    have hinv : Matrix.ProjGenLinGroup.mk (glDualAut n A) ∈ pglSubspaceStab (orthoComplement U) ↔
        Matrix.ProjGenLinGroup.mk (glDualAut n A)⁻¹ ∈ pglSubspaceStab (orthoComplement U) := by
      rw [map_inv, Subgroup.inv_mem_iff]
    rw [hinv, mem_pglSubspaceStab_mk_iff, mem_pglSubspaceStab_mk_iff, glDualAut_inv_val]
    constructor
    · intro h v hv x hx
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose, dotProduct_comm]
      exact hv _ (h x hx)
    · intro h x hx
      rw [← orthoComplement_orthoComplement U, mem_orthoComplement_iff]
      intro v hv
      have h' := h v hv x hx
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.transpose_transpose] at h'
      exact h'
  ext g
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨h, hh, rfl⟩
    induction h using Matrix.ProjGenLinGroup.induction_on with | mk A => exact (hmem A).mp hh
  · intro hg
    refine ⟨pglDualAut n g, ?_, pglDualAut_involutive n g⟩
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk A =>
    rw [pglDualAut_mk]
    have h1 := (hmem (glDualAut n A)).mpr
    rw [glDualAut_involutive] at h1
    exact h1 hg

/-- Pushing a projective subspace realisation forward along the duality automorphism $D$ replaces
every subspace by its orthogonal complement (L1247–1258). -/
theorem mapRealisation_pglDualAut_projectiveSubspaceRealisation {V E : Type*} {n : ℕ}
    (Γ : IncidenceHypergraph V E) (W : V → Submodule ℝ (Fin n → ℝ))
    (U : E → Submodule ℝ (Fin n → ℝ)) :
    mapRealisation (pglDualAut n).toMonoidHom (projectiveSubspaceRealisation Γ W U) =
      projectiveSubspaceRealisation Γ
        (fun v ↦ orthoComplement (W v)) (fun e ↦ orthoComplement (U e)) := by
  apply Realisation.ext; funext x
  cases x with
  | inl v =>
    rw [mapRealisation_subgroup, projectiveSubspaceRealisation_subgroup_inl,
      projectiveSubspaceRealisation_subgroup_inl, map_pglDualAut_pglSubspaceStab]
  | inr e =>
    rw [mapRealisation_subgroup, projectiveSubspaceRealisation_subgroup_inr,
      projectiveSubspaceRealisation_subgroup_inr, map_pglDualAut_pglSubspaceStab]

/-- The duality groupoid isomorphism $\mathcal{M}_\Gamma(PGL(n, \mathbb{R})) \xrightarrow{\sim}
\mathcal{M}_{\Gamma^*}(PGL(n, \mathbb{R}))$ obtained by combining Proposition `GroupHom`
(`mapRealisationFunctor` for $D$) and Lemma `Dualhypergraph` (`dualRealisationFunctor`)
(L1259). -/
def projectiveDualityFunctor {V E : Type*} (Γ : IncidenceHypergraph V E) (n : ℕ) :
    Realisation Γ (PGL(Fin n, ℝ)) ⥤ Realisation (dualHypergraph Γ) (PGL(Fin n, ℝ)) :=
  mapRealisationFunctor Γ (pglDualAut n).toMonoidHom ⋙ dualRealisationFunctor Γ (PGL(Fin n, ℝ))

/-- Inverse of `projectiveDualityFunctor`. -/
def projectiveDualityInvFunctor {V E : Type*} (Γ : IncidenceHypergraph V E) (n : ℕ) :
    Realisation (dualHypergraph Γ) (PGL(Fin n, ℝ)) ⥤ Realisation Γ (PGL(Fin n, ℝ)) :=
  dualRealisationInvFunctor Γ (PGL(Fin n, ℝ)) ⋙
    mapRealisationFunctor Γ (pglDualAut n).toMonoidHom

/-- `projectiveDualityFunctor` and `projectiveDualityInvFunctor` are strict inverses on
`Realisation Γ (PGL(Fin n, ℝ))` (L1259). -/
theorem projectiveDualityFunctor_comp_inv {V E : Type*} (Γ : IncidenceHypergraph V E) (n : ℕ) :
    projectiveDualityFunctor Γ n ⋙ projectiveDualityInvFunctor Γ n =
      𝟭 (Realisation Γ (PGL(Fin n, ℝ))) := by
  unfold projectiveDualityFunctor projectiveDualityInvFunctor
  rw [Functor.assoc, ← Functor.assoc (dualRealisationFunctor Γ _),
    dualRealisationFunctor_comp_inv, Functor.id_comp]
  simpa only [pglDualAut_symm] using mapRealisationFunctor_mulEquiv_comp_symm Γ (pglDualAut n)

/-- `projectiveDualityInvFunctor` and `projectiveDualityFunctor` are strict inverses on
`Realisation (dualHypergraph Γ) (PGL(Fin n, ℝ))` (L1259). -/
theorem projectiveDualityInvFunctor_comp {V E : Type*} (Γ : IncidenceHypergraph V E) (n : ℕ) :
    projectiveDualityInvFunctor Γ n ⋙ projectiveDualityFunctor Γ n =
      𝟭 (Realisation (dualHypergraph Γ) (PGL(Fin n, ℝ))) := by
  unfold projectiveDualityFunctor projectiveDualityInvFunctor
  rw [Functor.assoc, ← Functor.assoc (mapRealisationFunctor Γ _)]
  have hmap : mapRealisationFunctor Γ (pglDualAut n).toMonoidHom ⋙
      mapRealisationFunctor Γ (pglDualAut n).toMonoidHom =
      𝟭 (Realisation Γ (PGL(Fin n, ℝ))) := by
    simpa only [pglDualAut_symm] using mapRealisationFunctor_mulEquiv_comp_symm Γ (pglDualAut n)
  rw [hmap, Functor.id_comp, dualRealisationInvFunctor_comp]

/-- Action of `projectiveDualityFunctor` on a projective subspace configuration: it carries
$\rho(\Gamma)$ for $(W_v, U_e)$ to the dual configuration $\rho^*(\Gamma^*)$ for
$(U_e^\perp, W_v^\perp)$ (L1247–1259). -/
theorem projectiveDualityFunctor_obj_projectiveSubspaceRealisation {V E : Type*} {n : ℕ}
    (Γ : IncidenceHypergraph V E) (W : V → Submodule ℝ (Fin n → ℝ))
    (U : E → Submodule ℝ (Fin n → ℝ)) :
    (projectiveDualityFunctor Γ n).obj (projectiveSubspaceRealisation Γ W U) =
      projectiveSubspaceRealisation (dualHypergraph Γ)
        (fun e ↦ orthoComplement (U e)) (fun v ↦ orthoComplement (W v)) := by
  rw [projectiveDualityFunctor, Functor.comp_obj, mapRealisationFunctor_obj,
    dualRealisationFunctor_obj, mapRealisation_pglDualAut_projectiveSubspaceRealisation]
  apply Realisation.ext; funext x
  cases x <;> simp

end ProjectiveDuality

end Papers.arxiv_2305_07588
