module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Wong, "Edge modes, extended TQFT,
   and measurement based quantum computation", arXiv:2312.00605 (v1),
   https://arxiv.org/abs/2312.00605v1, DOI: https://doi.org/10.1007/JHEP06(2025)205. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cobordism.HomotopyFieldTheory.TwistedFrobeniusCoproduct
public import PaperLib.CategoryTheory.Dagger.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Contraction
public import Papers.arxiv_2312_00605.TuraevAlgebra

import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Section 4: Extended Equivariant TQFT, Teleportation, and MPS Intertwiners

Formalization of Sections 4.1–4.3 (`sec:ETQFT`) of Gabriel Wong's *"Edge modes, extended TQFT,
and measurement based quantum computation"* (`arXiv:2312.00605v1`) under standard Lean axioms
(with Section 5.1 formalized in `Papers/arxiv_2312_00605/CoproductEncoding.lean`):
1. **Sec. 4.1**: Boundary category `BoundarySpace` as a `CategoryTheory.DaggerCategory`, open
   interval Hilbert space `Dual ℂ (EuclideanSpace ℂ a.ι) ⊗[ℂ] EuclideanSpace ℂ b.ι`, matrix
   identification `openHomMatrixEquiv`, open fusion `openFusion`, and the single-qubit boundary
   instantiation `qubitBoundary` (`Fin 2`) with `peterWeylKleinFourEquiv`.
2. **Sec. 4.2**: Projective matrix-coefficient intertwiners (`dualTensorMatrixCoeff`,
   `matrixCoeffMap`) for general finite groups and `KleinFour` MPS evaluation (`mpsMat`,
   `mpsTensorKet`, `mpsEval`, `mpsKetEval`, `mpsBraEval`) with left/right regular actions.
3. **Sec. 4.3**: Two-qubit Bell basis `bellKet`, 3-qubit quantum teleportation `teleportProject`,
   the 1D pairing/copairing zigzag identity, and the closed-to-open `zipperIso`.
-/

public section

namespace Papers.arxiv_2312_00605

open scoped TensorProduct Matrix InnerProductSpace CategoryTheory.DaggerCategory

/-! ### Section 4.1: Boundary Category as a Dagger Category -/

section BoundaryCategory
open CategoryTheory

universe u

/-- Object in the boundary category: a finite-dimensional complex Hilbert space indexed by `ι`. -/
@[ext]
structure BoundarySpace : Type (u + 1) where
  /-- Index type of the boundary edge-mode basis. -/
  ι : Type u
  /-- Finiteness of the boundary basis index type. -/
  [fintype : Fintype ι]
  /-- Decidable equality on the boundary basis index type. -/
  [decEq : DecidableEq ι]

instance instFintypeBoundarySpace (a : BoundarySpace.{u}) : Fintype a.ι := a.fintype
instance instDecidableEqBoundarySpace (a : BoundarySpace.{u}) : DecidableEq a.ι := a.decEq

/-- Underlying Hilbert space `EuclideanSpace ℂ a.ι` of a boundary condition `a`. -/
abbrev BoundaryHilb (a : BoundarySpace.{u}) : Type u := EuclideanSpace ℂ a.ι

/-- Boundary category `ℬ` with morphisms `Hom a b = BoundaryHilb a →ₗ[ℂ] BoundaryHilb b`. -/
@[instance_reducible]
noncomputable instance instCategoryBoundarySpace :
    Category.{u, u + 1} BoundarySpace.{u} where
  Hom a b := EuclideanSpace ℂ a.ι →ₗ[ℂ] EuclideanSpace ℂ b.ι
  id _ := LinearMap.id
  comp f g := g ∘ₗ f

theorem boundarySpace_id_def (a : BoundarySpace.{u}) :
    (𝟙 a : a ⟶ a) = LinearMap.id := by rfl

theorem boundarySpace_comp_def {a b c : BoundarySpace.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    f ≫ g = g ∘ₗ f := by rfl

/-- Dagger structure on `BoundarySpace` via the Hilbert-space adjoint `LinearMap.adjoint`. -/
@[instance_reducible]
noncomputable instance instDaggerCategoryBoundarySpace :
    DaggerCategory.{u, u + 1} BoundarySpace.{u} where
  dagger f := f.adjoint
  dagger_id _ := LinearMap.adjoint_id
  dagger_comp f g := LinearMap.adjoint_comp g f
  dagger_dagger f := LinearMap.adjoint_adjoint f

@[simp] theorem boundarySpace_dagger_eq {a b : BoundarySpace.{u}} (f : a ⟶ b) :
    f† = f.adjoint := by rfl

/-- Canonical matrix representation `(BoundaryHilb a →ₗ[ℂ] BoundaryHilb b) ≃ₗ[ℂ]
Matrix b.ι a.ι ℂ`. -/
noncomputable def openHomMatrixEquiv (a b : BoundarySpace.{u}) :
    (BoundaryHilb a →ₗ[ℂ] BoundaryHilb b) ≃ₗ[ℂ] Matrix b.ι a.ι ℂ :=
  Matrix.toEuclideanLin.symm

theorem openHomMatrixEquiv_def (a b : BoundarySpace.{u}) :
    openHomMatrixEquiv a b = Matrix.toEuclideanLin.symm := by rfl

@[simp] theorem openHomMatrixEquiv_symm_apply {a b : BoundarySpace.{u}} (M : Matrix b.ι a.ι ℂ) :
    (openHomMatrixEquiv a b).symm M = M.toEuclideanLin := by rfl

@[simp] theorem openHomMatrixEquiv_id (a : BoundarySpace.{u}) :
    openHomMatrixEquiv a a (𝟙 a) = 1 := by
  rw [openHomMatrixEquiv_def, LinearEquiv.symm_apply_eq, boundarySpace_id_def,
    Matrix.toLpLin_one]

theorem openHomMatrixEquiv_comp {a b c : BoundarySpace.{u}} (f : a ⟶ b) (g : b ⟶ c) :
    openHomMatrixEquiv a c (f ≫ g) = openHomMatrixEquiv b c g * openHomMatrixEquiv a b f := by
  simp only [openHomMatrixEquiv_def]
  rw [LinearEquiv.symm_apply_eq, boundarySpace_comp_def,
    Matrix.toLpLin_mul 2 2 2, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem openHomMatrixEquiv_dagger {a b : BoundarySpace.{u}} (f : a ⟶ b) :
    openHomMatrixEquiv b a (f†) = (openHomMatrixEquiv a b f)ᴴ := by
  simp only [openHomMatrixEquiv_def]
  rw [LinearEquiv.symm_apply_eq, boundarySpace_dagger_eq,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearEquiv.apply_symm_apply]

/-- Underlying `ℂ`-linear map of a morphism `f : a ⟶ b` in `BoundarySpace`. -/
def BoundarySpace.toLinearMap {a b : BoundarySpace.{u}} (f : a ⟶ b) :
    BoundaryHilb a →ₗ[ℂ] BoundaryHilb b := f

theorem BoundarySpace.toLinearMap_def {a b : BoundarySpace.{u}} (f : a ⟶ b) :
    BoundarySpace.toLinearMap f = f := by rfl

theorem boundarySpace_isIsometry_iff {a b : BoundarySpace.{u}} (f : a ⟶ b) :
    DaggerCategory.IsIsometry f ↔
      ∀ x y : BoundaryHilb a,
        ⟪BoundarySpace.toLinearMap f x, BoundarySpace.toLinearMap f y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [DaggerCategory.isIsometry_iff, boundarySpace_comp_def,
    boundarySpace_dagger_eq, boundarySpace_id_def]
  constructor
  · intro h x y
    have hxy := congrArg (fun u ↦ ⟪u, y⟫_ℂ) (LinearMap.congr_fun h x)
    simpa [BoundarySpace.toLinearMap_def, LinearMap.adjoint_inner_left] using hxy
  · intro h
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    simpa [BoundarySpace.toLinearMap_def, LinearMap.adjoint_inner_left] using h x y

theorem boundarySpace_isUnitary_iff_mem_unitaryGroup {a : BoundarySpace.{u}} (f : a ⟶ a) :
    DaggerCategory.IsUnitary f ↔
      openHomMatrixEquiv a a f ∈ Matrix.unitaryGroup a.ι ℂ := by
  have hL : (f ≫ f† = 𝟙 a) ↔
      (openHomMatrixEquiv a a f)ᴴ * openHomMatrixEquiv a a f = 1 := by
    rw [← openHomMatrixEquiv_dagger, ← openHomMatrixEquiv_comp, ← openHomMatrixEquiv_id]
    exact (openHomMatrixEquiv a a).injective.eq_iff.symm
  have hR : (f† ≫ f = 𝟙 a) ↔
      openHomMatrixEquiv a a f * (openHomMatrixEquiv a a f)ᴴ = 1 := by
    rw [← openHomMatrixEquiv_dagger, ← openHomMatrixEquiv_comp, ← openHomMatrixEquiv_id]
    exact (openHomMatrixEquiv a a).injective.eq_iff.symm
  constructor
  · intro hf
    rw [DaggerCategory.isUnitary_iff] at hf
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← hR]
    exact hf.2
  · intro hU
    rw [DaggerCategory.isUnitary_iff]
    refine ⟨hL.mpr ?_, hR.mpr ?_⟩
    · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
    · simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU

/-- State-channel isomorphism $\mathcal{H}_{ab} = \mathcal{V}_a^* \otimes \mathcal{V}_b
\simeq \mathrm{Hom}(a, b)$ (Eq. 857). -/
noncomputable def openDualTensorEquiv (a b : BoundarySpace.{u}) :
    Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb b ≃ₗ[ℂ]
      (BoundaryHilb a →ₗ[ℂ] BoundaryHilb b) :=
  dualTensorHomEquiv ℂ (BoundaryHilb a) (BoundaryHilb b)

theorem openDualTensorEquiv_def (a b : BoundarySpace.{u}) :
    openDualTensorEquiv a b =
      dualTensorHomEquiv ℂ (BoundaryHilb a) (BoundaryHilb b) := by rfl

@[simp] theorem openDualTensorEquiv_tmul {a b : BoundarySpace.{u}}
    (φ : Module.Dual ℂ (BoundaryHilb a)) (v : BoundaryHilb b) (x : BoundaryHilb a) :
    openDualTensorEquiv a b (φ ⊗ₜ[ℂ] v) x = φ x • v := by rfl

/-- Open-string fusion $\mathcal{H}_{ab} \otimes \mathcal{H}_{bc} \to \mathcal{H}_{ac}$
(Eq. 816, 865). -/
noncomputable def openFusion (a b c : BoundarySpace.{u}) :
    (Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb b) →ₗ[ℂ]
      (Module.Dual ℂ (BoundaryHilb b) ⊗[ℂ] BoundaryHilb c) →ₗ[ℂ]
        (Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb c) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦
      (openDualTensorEquiv a c).symm
        (openDualTensorEquiv b c y ∘ₗ openDualTensorEquiv a b x))
    (fun x₁ x₂ y ↦ by simp [LinearMap.comp_add])
    (fun r x y ↦ by simp [LinearMap.comp_smul])
    (fun x y₁ y₂ ↦ by simp [LinearMap.add_comp])
    (fun r x y ↦ by simp [LinearMap.smul_comp])

theorem openFusion_def (a b c : BoundarySpace.{u})
    (x : Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb b)
    (y : Module.Dual ℂ (BoundaryHilb b) ⊗[ℂ] BoundaryHilb c) :
    openFusion a b c x y =
      (openDualTensorEquiv a c).symm
        (openDualTensorEquiv b c y ∘ₗ openDualTensorEquiv a b x) := by
  rfl

@[simp] theorem openDualTensorEquiv_openFusion {a b c : BoundarySpace.{u}}
    (x : Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb b)
    (y : Module.Dual ℂ (BoundaryHilb b) ⊗[ℂ] BoundaryHilb c) :
    openDualTensorEquiv a c (openFusion a b c x y) =
      openDualTensorEquiv b c y ∘ₗ openDualTensorEquiv a b x := by
  rw [openFusion_def, LinearEquiv.apply_symm_apply]

theorem openFusion_assoc {a b c d : BoundarySpace.{u}}
    (x : Module.Dual ℂ (BoundaryHilb a) ⊗[ℂ] BoundaryHilb b)
    (y : Module.Dual ℂ (BoundaryHilb b) ⊗[ℂ] BoundaryHilb c)
    (z : Module.Dual ℂ (BoundaryHilb c) ⊗[ℂ] BoundaryHilb d) :
    openFusion a c d (openFusion a b c x y) z = openFusion a b d x (openFusion b c d y z) := by
  apply (openDualTensorEquiv a d).injective
  simp only [openDualTensorEquiv_openFusion, LinearMap.comp_assoc]

/-- Computational basis ket $|i\rangle$ in `EuclideanSpace ℂ a.ι`. -/
noncomputable def boundaryKet (a : BoundarySpace.{u}) (i : a.ι) : EuclideanSpace ℂ a.ι :=
  EuclideanSpace.single i 1

theorem boundaryKet_def (a : BoundarySpace.{u}) (i : a.ι) :
    boundaryKet a i = EuclideanSpace.single i 1 := by rfl

@[simp] theorem boundaryKet_apply (a : BoundarySpace.{u}) (i j : a.ι) :
    (boundaryKet a i).ofLp j = if j = i then 1 else 0 := by
  rw [boundaryKet_def, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]

/-- Dual basis bra $\langle i| = e_i^*$ on `EuclideanSpace ℂ a.ι`. -/
noncomputable def boundaryBra (a : BoundarySpace.{u}) (i : a.ι) :
    Module.Dual ℂ (EuclideanSpace ℂ a.ι) :=
  (EuclideanSpace.basisFun a.ι ℂ).toBasis.coord i

theorem boundaryBra_def (a : BoundarySpace.{u}) (i : a.ι) :
    boundaryBra a i = (EuclideanSpace.basisFun a.ι ℂ).toBasis.coord i := by rfl

@[simp] theorem boundaryBra_apply (a : BoundarySpace.{u}) (i : a.ι)
    (v : EuclideanSpace ℂ a.ι) :
    boundaryBra a i v = v.ofLp i := by
  rw [boundaryBra_def, Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr]

theorem boundaryBra_boundaryKet (a : BoundarySpace.{u}) (i j : a.ι) :
    boundaryBra a i (boundaryKet a j) = if i = j then 1 else 0 := by
  rw [boundaryBra_apply, boundaryKet_apply]

/-- Open fusion on basis operators $|j\rangle\langle i|$ and $|l\rangle\langle k|$ (Eq. 865). -/
theorem openFusion_basis_tmul (a b c : BoundarySpace.{u}) (i : a.ι) (j k : b.ι) (l : c.ι) :
    openFusion a b c (boundaryBra a i ⊗ₜ[ℂ] boundaryKet b j)
        (boundaryBra b k ⊗ₜ[ℂ] boundaryKet c l) =
      (if j = k then (1 : ℂ) else 0) • (boundaryBra a i ⊗ₜ[ℂ] boundaryKet c l) := by
  apply (openDualTensorEquiv a c).injective
  ext x r
  simp only [openDualTensorEquiv_openFusion, LinearMap.comp_apply, openDualTensorEquiv_tmul,
    map_smul, boundaryBra_boundaryKet, smul_smul, eq_comm]
  split_ifs with hjk <;> simp

theorem openHomMatrixEquiv_openDualTensorEquiv_basis (a b : BoundarySpace.{u})
    (i : a.ι) (j : b.ι) :
    openHomMatrixEquiv a b (openDualTensorEquiv a b (boundaryBra a i ⊗ₜ[ℂ] boundaryKet b j)) =
      Matrix.single j i 1 := by
  rw [openHomMatrixEquiv_def, LinearEquiv.symm_apply_eq]
  ext x r
  change (boundaryBra a i x • boundaryKet b j).ofLp r =
    ((Matrix.single j i (1 : ℂ)).toEuclideanLin x).ofLp r
  rw [Matrix.toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    boundaryBra_apply, boundaryKet_apply]
  by_cases hr : r = j
  · subst hr; simp [Matrix.mulVec, dotProduct, Matrix.single_apply]
  · simp [Matrix.mulVec, dotProduct, hr, Ne.symm hr]

/-- Canonical single-qubit boundary object over `Fin 2`. -/
abbrev qubitBoundary : BoundarySpace.{0} := { ι := Fin 2 }

end BoundaryCategory

/-! ### Section 4.2: $G$-Equivariant Open-Closed TQFT & MPS Intertwiners -/

section MPSIntertwiners
open TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

section GeneralGroup
variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  {ρ : G → V ≃ₗ[ℂ] V} {b : G → G → ℂˣ}

/-- Left-regular MPS intertwining law `lg.pdf`: `(1 ⊗ ρ(h))` maps to `leftMul h`. -/
theorem mpsIntertwiner_left (hρ : IsProjectiveRep ρ b) (h : G) :
    let := hρ.isFactorSet
    PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ ∘ₗ
        (ρ h : V →ₗ[ℂ] V).lTensor (Module.Dual ℂ V) =
      leftMul ℂ G b h ∘ₗ PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ :=
  PaperLib.IsProjectiveRep.dualTensorMatrixCoeff_comp_lTensor hρ h

/-- Right-regular MPS intertwining law `RGG1.pdf`: `(ρ*(h) ⊗ 1)` maps to `rightInvMul h`. -/
theorem mpsIntertwiner_right (hρ : IsProjectiveRep ρ b) (h : G) :
    let := hρ.isFactorSet
    PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ ∘ₗ
        (dualProjectiveRep ρ h : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V).rTensor V =
      rightInvMul ℂ G b h ∘ₗ PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ :=
  PaperLib.IsProjectiveRep.dualTensorMatrixCoeff_comp_rTensor_dualProjectiveRep hρ h

/-- Operator matrix-coefficient left law `lg.pdf`: `Ψ(ρ(h) ∘ f) = leftMul h (Ψ f)`. -/
theorem mpsMatrixCoeff_left (hρ : IsProjectiveRep ρ b) (h : G) (f : Module.End ℂ V) :
    let := hρ.isFactorSet
    PaperLib.IsProjectiveRep.matrixCoeffMap hρ ((ρ h : V →ₗ[ℂ] V) ∘ₗ f) =
      leftMul ℂ G b h (PaperLib.IsProjectiveRep.matrixCoeffMap hρ f) :=
  PaperLib.IsProjectiveRep.matrixCoeffMap_mul_left hρ h f

/-- Operator matrix-coefficient right law `RGG1.pdf`: `Ψ(f ∘ ρ(h)⁻¹) = rightInvMul h (Ψ f)`. -/
theorem mpsMatrixCoeff_right (hρ : IsProjectiveRep ρ b) (h : G) (f : Module.End ℂ V) :
    let := hρ.isFactorSet
    PaperLib.IsProjectiveRep.matrixCoeffMap hρ (f ∘ₗ ((ρ h).symm : V →ₗ[ℂ] V)) =
      rightInvMul ℂ G b h (PaperLib.IsProjectiveRep.matrixCoeffMap hρ f) :=
  PaperLib.IsProjectiveRep.matrixCoeffMap_mul_right_symm hρ h f

theorem mpsMatrixCoeff_comp_dualTensorHom [Module.Free ℂ V] [Module.Finite ℂ V]
    (hρ : IsProjectiveRep ρ b) :
    let := hρ.isFactorSet
    PaperLib.IsProjectiveRep.matrixCoeffMap hρ ∘ₗ dualTensorHom ℂ V V =
      PaperLib.IsProjectiveRep.dualTensorMatrixCoeff hρ :=
  PaperLib.IsProjectiveRep.matrixCoeffMap_comp_dualTensorHom hρ

end GeneralGroup

section KleinFourMPS

/-- Normalized `KleinFour` MPS tensor matrices $A_g = \frac{1}{2} V_g$ (Eq. 951, 1126). -/
noncomputable def mpsMat (g : KleinFour) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • pauliBasisMat g

theorem mpsMat_def (g : KleinFour) : mpsMat g = (1 / 2 : ℂ) • pauliBasisMat g := by rfl

@[simp] theorem mpsMat_apply (g : KleinFour) (i j : Fin 2) :
    mpsMat g i j = (1 / 2 : ℂ) * pauliBasisMat g i j := by rfl

theorem mpsMat_mul (g₁ g₂ : KleinFour) :
    mpsMat g₁ * mpsMat g₂ =
      (1 / 2 : ℂ) • ((kleinFourCocycle ℂ g₁ g₂ : ℂ) • mpsMat (g₁ * g₂)) := by
  simp only [mpsMat_def, Matrix.smul_mul, Matrix.mul_smul, pauliBasisMat_mul, smul_smul]
  ring_nf

/-- Boundary-conditioned MPS state $|A_{ij}\rangle = \sum_g \langle i|A_g|j\rangle |V_g\rangle$
(Eq. 947). -/
noncomputable def mpsTensorKet (i j : Fin 2) :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) :=
  ∑ g : KleinFour, mpsMat g i j • capKet (kleinFourCocycle ℂ) g

theorem mpsTensorKet_def (i j : Fin 2) :
    mpsTensorKet i j = ∑ g : KleinFour, mpsMat g i j • capKet (kleinFourCocycle ℂ) g := by rfl

@[simp] theorem coeff_mpsTensorKet (i j : Fin 2) (g : KleinFour) :
    coeff (mpsTensorKet i j) g = mpsMat g i j := by
  classical
  rw [mpsTensorKet_def, coeff_def, ← Module.Basis.coord_apply, map_sum]
  simp only [map_smul, Module.Basis.coord_apply, ← coeff_def, capKet_def, coeff_of, smul_eq_mul]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hh; simp [hh]
  · simp

private lemma kleinPauliRep_symm_finTwoProd (g : KleinFour) (i : Fin 2) :
    (kleinPauliRep ℂ g).symm ((Module.Basis.finTwoProd ℂ) i) =
      (pauliBasisMat g i 0, pauliBasisMat g i 1) := by
  rw [LinearEquiv.symm_apply_eq]
  have hg : g = 1 ∨ g = Multiplicative.ofAdd (1, 0) ∨
      g = Multiplicative.ofAdd (0, 1) ∨ g = Multiplicative.ofAdd (1, 1) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases a <;> fin_cases b <;> [left; right; right; right] <;> decide
  rcases hg with rfl | rfl | rfl | rfl <;> fin_cases i <;>
    simp [mul_apply_eq_comp, Matrix.mul_apply, Fin.sum_univ_two]

private lemma kleinPauliRep_symm_finTwoProd_coord (g : KleinFour) (i j : Fin 2) :
    (Module.Basis.finTwoProd ℂ).coord j
        ((kleinPauliRep ℂ g).symm ((Module.Basis.finTwoProd ℂ) i)) =
      pauliBasisMat g i j := by
  rw [kleinPauliRep_symm_finTwoProd, Module.Basis.coord_apply]
  fin_cases j <;> simp

theorem mpsTensorKet_eq_dualTensorMatrixCoeff (i j : Fin 2) :
    mpsTensorKet i j = (1 / 2 : ℂ) •
      PaperLib.IsProjectiveRep.dualTensorMatrixCoeff (isProjectiveRep_kleinPauliRep ℂ)
        ((Module.Basis.finTwoProd ℂ).coord j ⊗ₜ[ℂ] (Module.Basis.finTwoProd ℂ) i) := by
  rw [mpsTensorKet_def, PaperLib.IsProjectiveRep.dualTensorMatrixCoeff_tmul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [smul_smul, kleinPauliRep_symm_finTwoProd_coord, mpsMat_apply, capKet_def]

/-- Operator-valued MPS algebra evaluation `twistedMonoidAlgebra ℂ KleinFour b →ₐ[ℂ] M₂(ℂ)`. -/
noncomputable def mpsEval :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  turaevEquivMatrix.toAlgHom

theorem mpsEval_def : mpsEval = turaevEquivMatrix.toAlgHom := by rfl

@[simp] theorem mpsEval_capKet (g : KleinFour) :
    mpsEval (capKet (kleinFourCocycle ℂ) g) = pauliBasisMat g :=
  turaevEquivMatrix_of g

/-- Linear MPS evaluation `|V_g⟩ ↦ A_g = \frac{1}{2} V_g`. -/
noncomputable def mpsKetEval :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • turaevEquivMatrix.toLinearMap

theorem mpsKetEval_def : mpsKetEval = (1 / 2 : ℂ) • turaevEquivMatrix.toLinearMap := by rfl

@[simp] theorem mpsKetEval_capKet (g : KleinFour) :
    mpsKetEval (capKet (kleinFourCocycle ℂ) g) = mpsMat g := by
  simp [mpsKetEval_def, mpsMat_def, capKet_def]

/-- Conjugate-bra MPS evaluation $\langle \psi | A \rangle = \sum_g \psi_g^* A_g$ (Eq. 951). -/
noncomputable def mpsBraEval :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₛₗ[starRingEnd ℂ]
      Matrix (Fin 2) (Fin 2) ℂ where
  toFun ψ := ∑ g : KleinFour, starRingEnd ℂ (coeff ψ g) • mpsMat g
  map_add' x y := by
    simp only [coeff_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [coeff_smul, map_mul, ← smul_smul, ← Finset.smul_sum]

theorem mpsBraEval_def (ψ : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsBraEval ψ = ∑ g : KleinFour, starRingEnd ℂ (coeff ψ g) • mpsMat g := by rfl

@[simp] theorem mpsBraEval_capKet (g : KleinFour) :
    mpsBraEval (capKet (kleinFourCocycle ℂ) g) = mpsMat g := by
  classical
  rw [mpsBraEval_def, capKet_def]
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hh; simp [coeff_of, hh.symm]
  · simp

theorem turaevInner_mpsTensorKet_eq_mpsBraEval
    (ψ : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) (i j : Fin 2) :
    turaevInner ψ (mpsTensorKet i j) = mpsBraEval ψ i j := by
  rw [turaevInner_def, mpsBraEval_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [coeff_mpsTensorKet, Matrix.smul_apply, smul_eq_mul]

private lemma star_kleinFourCocycle (g h : KleinFour) :
    starRingEnd ℂ (kleinFourCocycle ℂ g h : ℂ) = (kleinFourCocycle ℂ g h : ℂ) := by
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
  rw [kleinFourCocycle_ofAdd]
  split_ifs <;> simp

private lemma inv_kleinFourCocycle_eq (g h : KleinFour) :
    (((kleinFourCocycle ℂ g h)⁻¹ : ℂˣ) : ℂ) = (kleinFourCocycle ℂ g h : ℂ) :=
  congrArg Units.val (inv_eq_of_mul_eq_one_left (by rw [← sq, kleinFourCocycle_sq]))

theorem turaevEquivMatrix_leftMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    turaevEquivMatrix (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      pauliBasisMat h * turaevEquivMatrix x := by
  rw [leftMul_apply, map_mul, turaevEquivMatrix_of]

theorem turaevEquivMatrix_rightInvMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    turaevEquivMatrix (rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      turaevEquivMatrix x * (pauliBasisMat h)⁻¹ := by
  rw [rightInvMul_apply, map_mul]
  congr 1
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← turaevEquivMatrix_of, ← map_mul, dualOf_mul_of_self, map_one]

theorem mpsEval_leftMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsEval (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h x) = pauliBasisMat h * mpsEval x :=
  turaevEquivMatrix_leftMul h x

theorem mpsEval_rightInvMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsEval (rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      mpsEval x * (pauliBasisMat h)⁻¹ :=
  turaevEquivMatrix_rightInvMul h x

theorem mpsKetEval_leftMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsKetEval (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      pauliBasisMat h * mpsKetEval x := by
  simp only [mpsKetEval_def, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
    turaevEquivMatrix_leftMul, Matrix.mul_smul]

theorem mpsKetEval_rightInvMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsKetEval (rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      mpsKetEval x * (pauliBasisMat h)⁻¹ := by
  simp only [mpsKetEval_def, LinearMap.smul_apply, AlgEquiv.toLinearMap_apply,
    turaevEquivMatrix_rightInvMul, Matrix.smul_mul]

theorem mpsBraEval_leftMul (h : KleinFour)
    (ψ : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsBraEval (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h ψ) =
      pauliBasisMat h * mpsBraEval ψ := by
  rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr ψ]
  simp only [basis_apply, map_sum, map_smul, map_smulₛₗ, Matrix.mul_sum, Matrix.mul_smul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  rw [leftMul_of, map_smulₛₗ, star_kleinFourCocycle]
  simp_rw [← capKet_def, mpsBraEval_capKet, mpsMat_def]
  rw [Matrix.mul_smul, pauliBasisMat_mul, smul_comm]

theorem mpsBraEval_rightInvMul (h : KleinFour)
    (ψ : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    mpsBraEval (rightInvMul ℂ KleinFour (kleinFourCocycle ℂ) h ψ) =
      mpsBraEval ψ * (pauliBasisMat h)⁻¹ := by
  rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr ψ]
  simp only [basis_apply, map_sum, map_smul, map_smulₛₗ, Matrix.sum_mul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  rw [rightInvMul_of, map_smulₛₗ, inv_kleinFourCocycle_eq, star_kleinFourCocycle]
  simp_rw [← capKet_def, mpsBraEval_capKet, mpsMat_def]
  rw [Matrix.smul_mul, smul_comm ((kleinFourCocycle ℂ (g * h⁻¹) h : ℂ)) (1 / 2 : ℂ)]
  congr 1
  have hinv : (pauliBasisMat h)⁻¹ = (pauliBasisMat h)ᴴ :=
    Matrix.inv_eq_left_inv (pauliBasisMat_conjTranspose_mul_self h)
  have hg : (g * h⁻¹) * h = g := inv_mul_cancel_right g h
  calc (kleinFourCocycle ℂ (g * h⁻¹) h : ℂ) • pauliBasisMat (g * h⁻¹)
      = (kleinFourCocycle ℂ (g * h⁻¹) h : ℂ) •
          (pauliBasisMat (g * h⁻¹) * (pauliBasisMat h * (pauliBasisMat h)⁻¹)) := by
          rw [hinv, pauliBasisMat_mul_conjTranspose_self, mul_one]
    _ = ((kleinFourCocycle ℂ (g * h⁻¹) h : ℂ) •
          (pauliBasisMat (g * h⁻¹) * pauliBasisMat h)) * (pauliBasisMat h)⁻¹ := by
          rw [← mul_assoc, smul_mul_assoc]
    _ = pauliBasisMat g * (pauliBasisMat h)⁻¹ := by
          rw [pauliBasisMat_mul, hg, smul_smul, ← Units.val_mul, ← sq, kleinFourCocycle_sq,
            Units.val_one, one_smul]

end KleinFourMPS
end MPSIntertwiners

/-! ### Section 4.3: Bell Teleportation, Zigzag Identity & Closed-to-Open Zipper -/

section BellTeleportation
open QuantumInformation TauCeti TauCeti.TwistedMonoidAlgebra PaperLib PaperLib.TwistedMonoidAlgebra

/-- Standard Bell pair $|\beta_{00}\rangle = \frac{1}{\sqrt{2}}(|00\rangle + |11\rangle)$
in `QubitSpace 2`. -/
noncomputable def bellKet00 : QubitSpace 2 :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket ![false, false] + ket ![true, true])

theorem bellKet00_def :
    bellKet00 = ((Real.sqrt 2 : ℂ)⁻¹) • (ket ![false, false] + ket ![true, true]) := by rfl

@[simp] theorem bellKet00_apply (x : Fin 2 → Bool) :
    bellKet00.ofLp x = if x 0 = x 1 then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  rw [bellKet00_def, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ket_apply, ket_apply]
  have h00 : (x = ![false, false]) ↔ x 0 = false ∧ x 1 = false := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  have h11 : (x = ![true, true]) ↔ x 0 = true ∧ x 1 = true := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1⟩; ext i; fin_cases i <;> assumption
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [h00, h11, hx0, hx1]

theorem bellKet00_eq_bellState (x : Fin 2 → Bool) :
    bellKet00.ofLp x =
      Matrix.bellState (finTwoProdEquiv.symm (twoQubitIndexEquiv x)) := by
  rw [bellKet00_apply, Matrix.bellState_apply, twoQubitIndexEquiv_apply, Equiv.symm_apply_apply]
  simp only [Complex.ofReal_inv]
  cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [finTwoEquiv]

theorem isNormalizedState_bellKet00 : IsNormalizedState bellKet00 := by
  rw [isNormalizedState_iff]
  have hsq : ‖bellKet00‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum : ∀ f : (Fin 2 → Bool) → ℝ, ∑ x : Fin 2 → Bool, f x =
        f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
      intro f
      have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
          {![false, false], ![false, true], ![true, false], ![true, true]} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [funext_iff, Fin.forall_fin_two, hx0, hx1]
      rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
    rw [hsum]
    simp [bellKet00_apply, abs_of_nonneg (Real.sqrt_nonneg 2)]
    norm_num
  nlinarith [norm_nonneg bellKet00]

/-- Bell basis states $|\beta_{s_1 s_2}\rangle = X^{s_2} Z^{s_1} |\beta_{00}\rangle$ (Eq. 969). -/
noncomputable def bellKet (s₁ s₂ : Bool) : QubitSpace 2 :=
  (if s₂ then pauliXOp 0 else LinearMap.id)
    ((if s₁ then pauliZOp 0 else LinearMap.id) bellKet00)

theorem bellKet_def (s₁ s₂ : Bool) :
    bellKet s₁ s₂ = (if s₂ then pauliXOp 0 else LinearMap.id)
      ((if s₁ then pauliZOp 0 else LinearMap.id) bellKet00) := by rfl

@[simp] theorem bellKet_false_false : bellKet false false = bellKet00 := by rfl

@[simp] theorem bellKet_apply (s₁ s₂ : Bool) (x : Fin 2 → Bool) :
    (bellKet s₁ s₂).ofLp x =
      (if s₁ then (bitSpin (xor s₂ (x 0)) : ℂ) else 1) *
        (if xor s₂ (x 0) = x 1 then ((Real.sqrt 2 : ℂ)⁻¹) else 0) := by
  rw [bellKet_def]
  cases s₁ <;> cases s₂ <;>
    simp [pauliXOp_apply, pauliZOp_apply, bitFlip_eval, bellKet00_apply]

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
  rw [sq, inv_sqrt_two_mul_inv_sqrt_two]

@[simp] theorem inner_bellKet (s₁ s₂ t₁ t₂ : Bool) :
    ⟪bellKet s₁ s₂, bellKet t₁ t₂⟫_ℂ = if s₁ = t₁ ∧ s₂ = t₂ then 1 else 0 := by
  rw [PiLp.inner_apply]
  have hsum : ∀ f : (Fin 2 → Bool) → ℂ, ∑ x : Fin 2 → Bool, f x =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp [funext_iff, Fin.forall_fin_two, hx0, hx1]
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  rw [hsum]
  simp only [bellKet_apply, bitSpin_def]
  cases s₁ <;> cases s₂ <;> cases t₁ <;> cases t₂ <;>
    norm_num [abs_of_nonneg (Real.sqrt_nonneg 2), inv_sqrt_two_mul_inv_sqrt_two,
      ← Complex.ofReal_pow]

theorem isNormalizedState_bellKet (s₁ s₂ : Bool) : IsNormalizedState (bellKet s₁ s₂) := by
  rw [isNormalizedState_iff]
  have hsq : ‖bellKet s₁ s₂‖ ^ 2 = 1 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_bellKet]
    simp
  nlinarith [norm_nonneg (bellKet s₁ s₂)]

/-- Projective `KleinFour` action on qubit `0` of `QubitSpace 2`: $X^{g_1} Z^{g_2}$. -/
noncomputable def bellSite0Op (g : KleinFour) : QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
  (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id) ∘ₗ
    (if g.toAdd.2 = 1 then pauliZOp 0 else LinearMap.id)

theorem bellSite0Op_def (g : KleinFour) :
    bellSite0Op g = (if g.toAdd.1 = 1 then pauliXOp 0 else LinearMap.id) ∘ₗ
      (if g.toAdd.2 = 1 then pauliZOp 0 else LinearMap.id) := by rfl

@[simp] theorem bellSite0Op_bellKet00 (g : KleinFour) :
    bellSite0Op g bellKet00 = bellKet (decide (g.toAdd.2 = 1)) (decide (g.toAdd.1 = 1)) := by
  rw [bellSite0Op_def, LinearMap.comp_apply, bellKet_def]
  simp

private lemma bellSite0Op_mul (h g : KleinFour) :
    bellSite0Op h ∘ₗ bellSite0Op g =
      (kleinFourCocycle ℂ h g : ℂ) • bellSite0Op (h * g) := by
  have hzx0 : pauliZOp (0 : Fin 2) ∘ₗ pauliXOp (0 : Fin 2) =
      -(pauliXOp (0 : Fin 2) ∘ₗ pauliZOp (0 : Fin 2)) := by
    ext ψ x
    simp [pauliZOp_apply, pauliXOp_apply, bitSpin_def]
    cases x 0 <;> simp
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  let px : ZMod 2 → QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
    fun a ↦ if a = 1 then pauliXOp 0 else LinearMap.id
  let pz : ZMod 2 → QubitSpace 2 →ₗ[ℂ] QubitSpace 2 :=
    fun b ↦ if b = 1 then pauliZOp 0 else LinearMap.id
  have hpx : ∀ a₁ a₂, px a₁ ∘ₗ px a₂ = px (a₁ + a₂) := fun a₁ a₂ ↦ by
    rcases h2 a₁ with rfl | rfl <;> rcases h2 a₂ with rfl | rfl
    · simp [px, h01]
    · simp [px, h01]
    · simp [px, h01]
    · simp [px, h11, h01, pauliXOp_comp_self]
  have hpz : ∀ b₁ b₂, pz b₁ ∘ₗ pz b₂ = pz (b₁ + b₂) := fun b₁ b₂ ↦ by
    rcases h2 b₁ with rfl | rfl <;> rcases h2 b₂ with rfl | rfl
    · simp [pz, h01]
    · simp [pz, h01]
    · simp [pz, h01]
    · simp [pz, h11, h01, pauliZOp_comp_self]
  have hzx : ∀ b a, pz b ∘ₗ px a =
      (if b = 1 ∧ a = 1 then (-1 : ℂ) else 1) • (px a ∘ₗ pz b) := fun b a ↦ by
    rcases h2 b with rfl | rfl <;> rcases h2 a with rfl | rfl
    · simp [px, pz, h01]
    · simp [px, pz, h01]
    · simp [px, pz, h01]
    · simp [px, pz, hzx0]
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  rw [bellSite0Op_def, bellSite0Op_def, bellSite0Op_def, toAdd_ofAdd, toAdd_ofAdd,
    kleinFourCocycle_ofAdd, ← ofAdd_add, Prod.mk_add_mk, toAdd_ofAdd]
  change (px a₁ ∘ₗ pz b₁) ∘ₗ (px a₂ ∘ₗ pz b₂) = _ • (px (a₁ + a₂) ∘ₗ pz (b₁ + b₂))
  rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc (pz b₂) (px a₂) (pz b₁), hzx,
    LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.comp_assoc (pz b₂) (pz b₁) (px a₂),
    hpz, ← LinearMap.comp_assoc _ (px a₂) (px a₁), hpx]
  split_ifs <;> simp

private lemma bellKet_coord_orthog (ψ : QubitSpace 2) :
    ∑ g : KleinFour, ⟪bellSite0Op g bellKet00, ψ⟫_ℂ • bellSite0Op g bellKet00 = ψ := by
  have huniv : (Finset.univ : Finset KleinFour) =
      {1, Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
        Multiplicative.ofAdd (1, 1)} := by decide
  ext x
  rw [WithLp.ofLp_sum, Finset.sum_apply, huniv, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, bellSite0Op_bellKet00]
  have hsum2 : ∀ f : (Fin 2 → Bool) → ℂ, ∑ y : Fin 2 → Bool, f y =
      f ![false, false] + f ![false, true] + f ![true, false] + f ![true, true] := by
    intro f
    have h2 : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![false, false], ![false, true], ![true, false], ![true, true]} := by
      ext z; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hz0 : z 0 <;> cases hz1 : z 1 <;> simp [funext_iff, Fin.forall_fin_two, hz0, hz1]
    rw [h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc, add_assoc]
  simp only [PiLp.inner_apply, hsum2, bellKet_apply]
  rcases (show x = ![false, false] ∨ x = ![false, true] ∨ x = ![true, false] ∨
      x = ![true, true] from by
    cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [funext_iff, Fin.forall_fin_two, hx0, hx1]) with rfl | rfl | rfl | rfl <;>
    · simp [bitSpin_false, bitSpin_true]
      ring_nf
      simp only [inv_sqrt_two_sq]
      ring

private noncomputable def kleinFourToBellFun :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₗ[ℂ] QubitSpace 2 :=
  (basis ℂ KleinFour (kleinFourCocycle ℂ)).constr ℂ fun g ↦ bellSite0Op g bellKet00

private noncomputable def kleinFourToBellInv :
    QubitSpace 2 →ₗ[ℂ] twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) where
  toFun ψ := ∑ g : KleinFour, ⟪bellSite0Op g bellKet00, ψ⟫_ℂ • of g
  map_add' x y := by
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, ← smul_smul, ← Finset.smul_sum]

/-- Identification $|g\rangle \mapsto V(g)|\beta_{00}\rangle$ between $\mathbb{C}_b[V_4]$ and
the two-qubit Bell basis `QubitSpace 2` (Eq. 981). -/
noncomputable def kleinFourToBell :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ≃ₗ[ℂ] QubitSpace 2 :=
  LinearEquiv.ofLinearMap kleinFourToBellFun kleinFourToBellInv
    (LinearMap.ext fun ψ ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, kleinFourToBellFun,
        kleinFourToBellInv, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, ← basis_apply,
        Module.Basis.constr_basis]
      exact bellKet_coord_orthog ψ)
    ((basis ℂ KleinFour (kleinFourCocycle ℂ)).ext fun g ↦ by
      classical
      simp only [LinearMap.comp_apply, LinearMap.id_apply, kleinFourToBellFun,
        kleinFourToBellInv, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.constr_basis,
        bellSite0Op_bellKet00, inner_bellKet]
      rw [Finset.sum_eq_single g]
      · simp
      · intro h _ hh
        have hzero : (if decide (h.toAdd.2 = 1) = decide (g.toAdd.2 = 1) ∧
            decide (h.toAdd.1 = 1) = decide (g.toAdd.1 = 1) then (1 : ℂ) else 0) = 0 := by
          rw [ite_eq_right_iff]
          intro ⟨h2, h1⟩
          exfalso; apply hh
          obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
          obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
          fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
            first | rfl | exact absurd h1 (by decide) | exact absurd h2 (by decide)
        rw [hzero, zero_smul]
      · simp)

@[simp] theorem kleinFourToBell_capKet (g : KleinFour) :
    kleinFourToBell (capKet (kleinFourCocycle ℂ) g) = bellSite0Op g bellKet00 := by
  change kleinFourToBellFun (of g) = bellSite0Op g bellKet00
  rw [kleinFourToBellFun, ← basis_apply, Module.Basis.constr_basis]

theorem kleinFourToBell_leftMul (h : KleinFour)
    (x : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    kleinFourToBell (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h x) =
      bellSite0Op h (kleinFourToBell x) := by
  rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr x]
  change kleinFourToBell.toLinearMap _ = bellSite0Op h (kleinFourToBell.toLinearMap _)
  simp only [basis_apply, map_sum, map_smul, LinearEquiv.coe_toLinearMap]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1
  change kleinFourToBell.toLinearMap (leftMul ℂ KleinFour (kleinFourCocycle ℂ) h (of g)) = _
  rw [leftMul_of, map_smul, LinearEquiv.coe_toLinearMap, ← capKet_def, ← capKet_def,
    kleinFourToBell_capKet, kleinFourToBell_capKet, ← LinearMap.comp_apply, bellSite0Op_mul,
    LinearMap.smul_apply]

private lemma coeff_sum {K G ι : Type*} [CommSemiring K] [Monoid G] (b : G → G → Kˣ)
    [IsFactorSet b] (s : Finset ι) (f : ι → twistedMonoidAlgebra K G b) (g : G) :
    coeff (∑ i ∈ s, f i) g = ∑ i ∈ s, coeff (f i) g := by
  classical induction s using Finset.induction_on <;> simp [*, coeff_zero, coeff_add]

theorem inner_kleinFourToBell
    (x y : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    ⟪kleinFourToBell x, kleinFourToBell y⟫_ℂ = turaevInner x y := by
  rw [← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr x,
    ← (basis ℂ KleinFour (kleinFourCocycle ℂ)).sum_repr y]
  change ⟪kleinFourToBell.toLinearMap _, kleinFourToBell.toLinearMap _⟫_ℂ = _
  simp only [basis_apply, map_sum, map_smul, LinearEquiv.coe_toLinearMap, inner_sum,
    sum_inner, inner_smul_left, inner_smul_right, ← capKet_def, kleinFourToBell_capKet,
    bellSite0Op_bellKet00, inner_bellKet, turaevInner_def, coeff_sum, coeff_smul]
  classical
  simp only [capKet_def, coeff_of, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  have h1 : ∀ h g : KleinFour,
      (decide (h.toAdd.2 = 1) = decide (g.toAdd.2 = 1) ∧
        decide (h.toAdd.1 = 1) = decide (g.toAdd.1 = 1)) ↔ h = g := by
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    intro h g
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Multiplicative.ofAdd.surjective h
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    rcases h2 a₁ with rfl | rfl <;> rcases h2 b₁ with rfl | rfl <;>
      rcases h2 a₂ with rfl | rfl <;> rcases h2 b₂ with rfl | rfl <;> decide
  simp only [h1, apply_ite (starRingEnd ℂ), map_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  exact Finset.sum_congr rfl fun g _ ↦ mul_comm _ _

/-- Initial 3-qubit teleportation state $|\mathrm{in}\rangle_0 \otimes |\beta_{00}\rangle_{1,2}$
(Fig. `teleport1.pdf`). -/
noncomputable def teleportInitial : QubitSpace 1 →ₗ[ℂ] QubitSpace 3 where
  toFun ψ := WithLp.toLp 2 (fun x : Fin 3 → Bool ↦
    ψ.ofLp (fun _ ↦ x 0) * bellKet00.ofLp ![x 1, x 2])
  map_add' ψ₁ ψ₂ := PiLp.ext fun x ↦ by simp; split_ifs <;> ring
  map_smul' c ψ := PiLp.ext fun x ↦ by simp [mul_assoc]

theorem teleportInitial_def (ψ : QubitSpace 1) :
    teleportInitial ψ = WithLp.toLp 2 (fun x : Fin 3 → Bool ↦
      ψ.ofLp (fun _ ↦ x 0) * bellKet00.ofLp ![x 1, x 2]) := by rfl

@[simp] theorem teleportInitial_apply (ψ : QubitSpace 1) (x : Fin 3 → Bool) :
    (teleportInitial ψ).ofLp x = ψ.ofLp (fun _ ↦ x 0) * bellKet00.ofLp ![x 1, x 2] := by rfl

/-- Projective Bell measurement on qubits `(0, 1)` against $\langle \varphi|$ leaving qubit `2`
in `QubitSpace 1`. -/
noncomputable def bellProject01 (φ : QubitSpace 2) : QubitSpace 3 →ₗ[ℂ] QubitSpace 1 where
  toFun Φ := WithLp.toLp 2 (fun z : Fin 1 → Bool ↦
    ∑ a : Bool, ∑ b : Bool, starRingEnd ℂ (φ.ofLp ![a, b]) * Φ.ofLp ![a, b, z 0])
  map_add' Φ₁ Φ₂ := PiLp.ext fun z ↦ by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Φ := PiLp.ext fun z ↦ by
    simp; ring

@[simp] theorem bellProject01_apply (φ : QubitSpace 2) (Φ : QubitSpace 3) (z : Fin 1 → Bool) :
    (bellProject01 φ Φ).ofLp z =
      ∑ a : Bool, ∑ b : Bool, starRingEnd ℂ (φ.ofLp ![a, b]) * Φ.ofLp ![a, b, z 0] := by rfl

/-- Teleportation branch map $(\langle \beta_{s_1 s_2}|_{0,1} \otimes I_2)(|\psi\rangle_0 \otimes
|\beta_{00}\rangle_{1,2})$ (Eq. 973, `teleport1.pdf`). -/
noncomputable def teleportProject (s₁ s₂ : Bool) : QubitSpace 1 →ₗ[ℂ] QubitSpace 1 :=
  bellProject01 (bellKet s₁ s₂) ∘ₗ teleportInitial

theorem teleportProject_def (s₁ s₂ : Bool) :
    teleportProject s₁ s₂ = bellProject01 (bellKet s₁ s₂) ∘ₗ teleportInitial := by rfl

@[simp] theorem teleportProject_apply (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    teleportProject s₁ s₂ ψ = bellProject01 (bellKet s₁ s₂) (teleportInitial ψ) := by rfl

theorem teleportProject_eq (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    teleportProject s₁ s₂ ψ =
      (1 / 2 : ℂ) • ((if s₁ then pauliZOp 0 else LinearMap.id)
        ((if s₂ then pauliXOp 0 else LinearMap.id) ψ)) := by
  ext z
  simp only [teleportProject_apply, bellProject01_apply, teleportInitial_apply,
    Fintype.sum_bool, bellKet_apply, bellKet00_apply, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul]
  have hz0 : z = fun _ : Fin 1 ↦ z 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hzf : bitFlip 0 z = fun _ : Fin 1 ↦ !z 0 := funext fun i ↦ by
    rw [Fin.eq_zero i]; simp
  cases s₁ <;> cases s₂
  · simp only [↓reduceIte, Bool.false_eq_true, LinearMap.id_apply]
    conv_rhs => rw [hz0]
    cases h : z 0 <;> (simp; ring_nf; rw [inv_sqrt_two_sq]; ring)
  · simp only [↓reduceIte, Bool.false_eq_true, LinearMap.id_apply, pauliXOp_apply, hzf]
    cases h : z 0 <;> (simp; ring_nf; rw [inv_sqrt_two_sq]; ring)
  · simp only [↓reduceIte, Bool.false_eq_true, LinearMap.id_apply, pauliZOp_apply]
    conv_rhs => rw [hz0]
    cases h : z 0 <;> (simp [bitSpin_false, bitSpin_true]; ring_nf; rw [inv_sqrt_two_sq]; ring)
  · simp only [↓reduceIte, pauliZOp_apply, pauliXOp_apply, hzf]
    cases h : z 0 <;> (simp [bitSpin_false, bitSpin_true]; ring_nf; rw [inv_sqrt_two_sq]; ring)

theorem singleQubitSpaceEquiv_teleportProject (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    singleQubitSpaceEquiv (teleportProject s₁ s₂ ψ) =
      (1 / 2 : ℂ) • Matrix.toEuclideanLin
        ((if s₁ then pauliZMatC else 1) * (if s₂ then pauliXMatC else 1))
        (singleQubitSpaceEquiv ψ) := by
  rw [teleportProject_eq, map_smul]
  congr 1
  have hZ : ∀ v : QubitSpace 1,
      singleQubitSpaceEquiv (pauliZOp 0 v) =
        Matrix.toEuclideanLin pauliZMatC (singleQubitSpaceEquiv v) := fun v ↦ by
    have h := LinearMap.congr_fun singleQubitSpaceEquiv_pauliZOp (singleQubitSpaceEquiv v)
    simpa [LinearMap.comp_apply, pauliZMatC_def] using h
  have hX : ∀ v : QubitSpace 1,
      singleQubitSpaceEquiv (pauliXOp 0 v) =
        Matrix.toEuclideanLin pauliXMatC (singleQubitSpaceEquiv v) := fun v ↦ by
    have h := LinearMap.congr_fun singleQubitSpaceEquiv_pauliXOp (singleQubitSpaceEquiv v)
    simpa [LinearMap.comp_apply, pauliXMatC_def] using h
  cases s₁ <;> cases s₂
  · simp [Matrix.toLpLin_one]
  · simpa using hX ψ
  · simpa using hZ ψ
  · simp only [↓reduceIte, Matrix.toLpLin_mul 2 2 2, LinearMap.comp_apply, hZ, hX]

theorem teleport_recovery (s₁ s₂ : Bool) (ψ : QubitSpace 1) :
    (if s₂ then pauliXOp 0 else LinearMap.id)
      ((if s₁ then pauliZOp 0 else LinearMap.id) (teleportProject s₁ s₂ ψ)) =
        (1 / 2 : ℂ) • ψ := by
  rw [teleportProject_eq, map_smul, map_smul]
  congr 1
  cases s₁ <;> cases s₂ <;> simp [pauliZOp_apply_pauliZOp, pauliXOp_apply_pauliXOp]

/-- 1D TQFT bilinear pairing (`cap`): $\langle i | \otimes | j \rangle \mapsto \delta_{ij}$. -/
noncomputable def pairing1D (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun v w ↦ ∑ i : ι, v.ofLp i * w.ofLp i)
    (fun v₁ v₂ w ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun v w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun c v w ↦ by simp [mul_left_comm, Finset.mul_sum]))

@[simp] theorem pairing1D_tmul {ι : Type*} [Fintype ι] (v w : EuclideanSpace ℂ ι) :
    pairing1D ι (v ⊗ₜ[ℂ] w) = ∑ i : ι, v.ofLp i * w.ofLp i := by rfl

/-- 1D TQFT copairing (`cup`): $1 \mapsto \sum_i |i\rangle \otimes |i\rangle$
(`1Dteleport.pdf`). -/
noncomputable def copairing1D (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ℂ →ₗ[ℂ] EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toSpanSingleton ℂ (EuclideanSpace ℂ ι ⊗[ℂ] EuclideanSpace ℂ ι)
    (∑ i : ι, EuclideanSpace.single i 1 ⊗ₜ[ℂ] EuclideanSpace.single i 1)

@[simp] theorem copairing1D_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    copairing1D ι 1 = ∑ i : ι, EuclideanSpace.single i 1 ⊗ₜ[ℂ] EuclideanSpace.single i 1 := by
  simp [copairing1D]

/-- 1D TQFT zigzag / dualizability snake identity (`1Dteleport.pdf`). -/
theorem zigzag_1D (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (TensorProduct.lid ℂ (EuclideanSpace ℂ ι)).toLinearMap ∘ₗ
      (pairing1D ι).rTensor (EuclideanSpace ℂ ι) ∘ₗ
      (TensorProduct.assoc ℂ _ _ _).symm.toLinearMap ∘ₗ
      (copairing1D ι).lTensor (EuclideanSpace ℂ ι) ∘ₗ
      (TensorProduct.rid ℂ (EuclideanSpace ℂ ι)).symm.toLinearMap = LinearMap.id := by
  refine LinearMap.ext fun v ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.rid_symm_apply,
    LinearMap.lTensor_tmul, copairing1D_one, TensorProduct.tmul_sum, map_sum,
    TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, pairing1D_tmul,
    TensorProduct.lid_tmul, LinearMap.id_apply]
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  have hsingle : ∀ a b : ι, (EuclideanSpace.single a (1 : ℂ)).ofLp b =
      if b = a then 1 else 0 := fun a b ↦ by
    rw [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hinner : ∀ i : ι,
      (∑ k : ι, v.ofLp k * (EuclideanSpace.single i (1 : ℂ)).ofLp k) = v.ofLp i := by
    intro i
    simp_rw [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp_rw [hinner]
  have houter : ∀ i : ι,
      v.ofLp i * (EuclideanSpace.single i (1 : ℂ)).ofLp j = if j = i then v.ofLp i else 0 := by
    intro i
    rw [hsingle]
    split_ifs with h
    · subst h; simp
    · simp
  simp only [houter, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem zigzag_bellKet00 (ψ : QubitSpace 1) :
    (2 : ℂ) • teleportProject false false ψ = ψ := by
  rw [teleportProject_eq]
  simp [smul_smul]

/-- Closed-to-open zipper isomorphism $\mathcal{H}_{S^1} \simeq_{\mathbb{C}} M_2(\mathbb{C})$
(Eq. 998–1014). -/
noncomputable def zipperIso :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  turaevEquivMatrix

theorem zipperIso_def : zipperIso = turaevEquivMatrix := by rfl

@[simp] theorem zipperIso_capKet (g : KleinFour) :
    zipperIso (capKet (kleinFourCocycle ℂ) g) = pauliBasisMat g :=
  turaevEquivMatrix_of g

theorem zipperIso_mul (x y : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    zipperIso (x * y) = zipperIso x * zipperIso y :=
  map_mul zipperIso x y

theorem zipperIso_capKet_mul (g₁ g₂ : KleinFour) :
    zipperIso (capKet (kleinFourCocycle ℂ) g₁ * capKet (kleinFourCocycle ℂ) g₂) =
      (kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliBasisMat (g₁ * g₂) := by
  rw [zipperIso_mul, zipperIso_capKet, zipperIso_capKet, pauliBasisMat_mul]

theorem zipperIso_inner (x y : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    turaevInner x y = (1 / 2 : ℂ) * ((zipperIso x)ᴴ * zipperIso y).trace := by
  have hx : x = capState (zipperIso x) := by
    rw [capState_def, zipperIso_def, AlgEquiv.symm_apply_apply]
  have hy : y = capState (zipperIso y) := by
    rw [capState_def, zipperIso_def, AlgEquiv.symm_apply_apply]
  conv_lhs => rw [hx, hy]
  exact turaevInner_capState _ _

/-- Hilbert-Schmidt isometric normalization `1 / √2 • zipperIso` (= `√2 • mpsKetEval`,
Eq. 999). -/
noncomputable def zipperStateNorm :
    twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • zipperIso.toLinearMap

theorem zipperStateNorm_def :
    zipperStateNorm = ((Real.sqrt 2 : ℂ)⁻¹) • zipperIso.toLinearMap := by rfl

@[simp] theorem zipperStateNorm_capKet (g : KleinFour) :
    zipperStateNorm (capKet (kleinFourCocycle ℂ) g) =
      ((Real.sqrt 2 : ℂ)⁻¹) • pauliBasisMat g := by
  simp [zipperStateNorm_def]

theorem zipperStateNorm_capKet_eq_sqrt_two_mpsMat (g : KleinFour) :
    zipperStateNorm (capKet (kleinFourCocycle ℂ) g) = (Real.sqrt 2 : ℂ) • mpsMat g := by
  rw [zipperStateNorm_capKet, mpsMat_def, smul_smul]
  congr 1
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    norm_cast; exact (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hne]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem zipperStateNorm_inner (x y : twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ)) :
    ((zipperStateNorm x)ᴴ * zipperStateNorm y).trace = turaevInner x y := by
  rw [zipperStateNorm_def, LinearMap.smul_apply, LinearMap.smul_apply]
  simp_rw [AlgEquiv.toLinearMap_apply]
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    show star ((Real.sqrt 2 : ℂ)⁻¹) = (Real.sqrt 2 : ℂ)⁻¹ by simp,
    ← mul_assoc, inv_sqrt_two_mul_inv_sqrt_two, zipperIso_inner]

theorem qubitBoundary_isUnitary_pauliBasisMat (g : KleinFour) :
    CategoryTheory.DaggerCategory.IsUnitary (X := qubitBoundary) (Y := qubitBoundary)
      ((openHomMatrixEquiv qubitBoundary qubitBoundary).symm (pauliBasisMat g)) := by
  rw [boundarySpace_isUnitary_iff_mem_unitaryGroup, LinearEquiv.apply_symm_apply]
  exact pauliBasisMat_mem_unitaryGroup g

theorem openFusion_pauliBasis (g₁ g₂ : KleinFour) :
    openHomMatrixEquiv qubitBoundary qubitBoundary
      (openDualTensorEquiv qubitBoundary qubitBoundary
        (openFusion qubitBoundary qubitBoundary qubitBoundary
          ((openDualTensorEquiv qubitBoundary qubitBoundary).symm
            ((openHomMatrixEquiv qubitBoundary qubitBoundary).symm (pauliBasisMat g₂)))
          ((openDualTensorEquiv qubitBoundary qubitBoundary).symm
            ((openHomMatrixEquiv qubitBoundary qubitBoundary).symm (pauliBasisMat g₁))))) =
      (kleinFourCocycle ℂ g₁ g₂ : ℂ) • pauliBasisMat (g₁ * g₂) := by
  rw [openDualTensorEquiv_openFusion, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    openHomMatrixEquiv_symm_apply, openHomMatrixEquiv_symm_apply, ← Matrix.toLpLin_mul 2 2 2,
    pauliBasisMat_mul, openHomMatrixEquiv_def]
  exact Matrix.toEuclideanLin.symm_apply_apply _

/-- Projective Peter–Weyl equivalence $\mathcal{V}^* \otimes \mathcal{V} \simeq_{\mathbb{C}}
\mathbb{C}_b[V_4]$ on `qubitBoundary` (Eq. 897–898, 998–1000). -/
noncomputable def peterWeylKleinFourEquiv :
    (Module.Dual ℂ (EuclideanSpace ℂ (Fin 2)) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗ[ℂ]
      twistedMonoidAlgebra ℂ KleinFour (kleinFourCocycle ℂ) :=
  (openDualTensorEquiv qubitBoundary qubitBoundary).trans
    ((openHomMatrixEquiv qubitBoundary qubitBoundary).trans zipperIso.symm.toLinearEquiv)

theorem peterWeylKleinFourEquiv_def :
    peterWeylKleinFourEquiv = (openDualTensorEquiv qubitBoundary qubitBoundary).trans
      ((openHomMatrixEquiv qubitBoundary qubitBoundary).trans zipperIso.symm.toLinearEquiv) := by
  rfl

@[simp] theorem peterWeylKleinFourEquiv_apply
    (t : Module.Dual ℂ (EuclideanSpace ℂ (Fin 2)) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    peterWeylKleinFourEquiv t =
      zipperIso.symm (openHomMatrixEquiv qubitBoundary qubitBoundary
        (openDualTensorEquiv qubitBoundary qubitBoundary t)) := by
  rfl

private lemma pauliCoeff_single_one (g : KleinFour) (i j : Fin 2) :
    pauliCoeff (Matrix.single i j (1 : ℂ)) g = mpsMat g i j := by
  rw [pauliCoeff_def, mpsMat_apply]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
    Fin.sum_univ_two]
  have hg : g = 1 ∨ g = Multiplicative.ofAdd (1, 0) ∨
      g = Multiplicative.ofAdd (0, 1) ∨ g = Multiplicative.ofAdd (1, 1) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    fin_cases a <;> fin_cases b <;> [left; right; right; right] <;> decide
  rcases hg with rfl | rfl | rfl | rfl
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem peterWeylKleinFourEquiv_basis_tmul (i j : Fin 2) :
    peterWeylKleinFourEquiv (boundaryBra qubitBoundary j ⊗ₜ[ℂ] boundaryKet qubitBoundary i) =
      mpsTensorKet i j := by
  rw [peterWeylKleinFourEquiv_apply, openHomMatrixEquiv_openDualTensorEquiv_basis]
  change zipperIso.symm (Matrix.single i j (1 : ℂ)) = mpsTensorKet i j
  rw [zipperIso_def, ← capState_def, capState_eq_sum, mpsTensorKet_def]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [pauliCoeff_single_one]

theorem mpsTensorKet_eq_sum_boundary (i j : Fin 2) :
    mpsTensorKet i j =
      peterWeylKleinFourEquiv (boundaryBra qubitBoundary j ⊗ₜ[ℂ] boundaryKet qubitBoundary i) :=
  (peterWeylKleinFourEquiv_basis_tmul i j).symm

end BellTeleportation

end Papers.arxiv_2312_00605
