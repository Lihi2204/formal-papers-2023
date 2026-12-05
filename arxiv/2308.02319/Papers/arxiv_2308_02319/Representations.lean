module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Bridges, Kathrin Bringmann, Johann
   Franke, "On the number of irreducible representations of $\mathfrak{su}(3)$",
   arXiv:2308.02319, https://arxiv.org/abs/2308.02319, DOI:
   https://doi.org/10.4064/aa230813-9-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.BaseChange
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2308_02319.HyperbolaLattice
public import Papers.arxiv_2308_02319.Sl3Weights

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.TensorProduct.Lift
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.DirectSum
import TauCeti.Algebra.Lie.HighestWeight.Decomposition
import TauCeti.Algebra.Lie.HighestWeight.Irreducible
import TauCeti.Algebra.Lie.HighestWeight.Verma
import TauCeti.Algebra.Lie.Multiplicity
import TauCeti.Algebra.Lie.Schur

/-!
# Representation Theory of $\mathfrak{su}(3)$ and Classification of $W_{j,k}$

This module formalizes $\mathfrak{su}(3)$, its complexification isomorphism
$\mathbb{C} \otimes_{\mathbb{R}} \mathfrak{su}(3) \cong \mathfrak{sl}(3, \mathbb{C})$, the
correspondence of complex representations, the irreducible representations $W_{j,k}$ ($j, k \ge 1$)
of dimension $jk(j + k)/2$, Hall Theorem 6.27, the dimension count `varrho n`, the zero-dimension
erratum witness, and the direct-sum multiplicity bijection for $r(n)$, all under standard Lean
axioms.
-/

public section

namespace Papers.arxiv_2308_02319

open LieAlgebra LieModule Module TauCeti
open scoped TensorProduct Matrix DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### The real Lie algebra $\mathfrak{su}(3)$ and its complexification -/

section SU3

/-- The real Lie algebra $\mathfrak{su}(3)$ of $3 \times 3$ skew-Hermitian traceless complex
matrices. -/
def su3LieAlgebra : LieSubalgebra ℝ (Matrix (Fin 3) (Fin 3) ℂ) where
  carrier := {X : Matrix (Fin 3) (Fin 3) ℂ | Xᴴ = -X ∧ X.trace = 0}
  zero_mem' := ⟨by simp, Matrix.trace_zero _ _⟩
  add_mem' {X Y} hX hY :=
    ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add],
     by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' r {X} hX :=
    ⟨by rw [Matrix.conjTranspose_smul, star_trivial, hX.1, smul_neg],
     by rw [Matrix.trace_smul, hX.2, smul_zero]⟩
  lie_mem' {X Y} hX hY := by
    refine ⟨?_, LieAlgebra.matrix_trace_commutator_zero _ _ X Y⟩
    rw [LieRing.of_associative_ring_bracket, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.1, hY.1]
    simp [sub_eq_add_neg]

/-- Membership characterization for `su3LieAlgebra`. -/
@[simp]
theorem mem_su3LieAlgebra (X : Matrix (Fin 3) (Fin 3) ℂ) :
    X ∈ su3LieAlgebra ↔ Xᴴ = -X ∧ X.trace = 0 :=
  Iff.rfl

private def su3ToSlLinear : su3LieAlgebra →ₗ[ℝ] SpecialLinear.sl (Fin 3) ℂ where
  toFun X := ⟨X.1, ((mem_su3LieAlgebra X.1).mp X.2).2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma su3ToSlLinear_lie (X Y : su3LieAlgebra) :
    su3ToSlLinear ⁅X, Y⁆ = ⁅su3ToSlLinear X, su3ToSlLinear Y⁆ :=
  Subtype.ext rfl

private lemma su3Complexification_fwd_map_lie (x y : ℂ ⊗[ℝ] su3LieAlgebra) :
    su3ToSlLinear.liftBaseChange ℂ ⁅x, y⁆ =
      ⁅su3ToSlLinear.liftBaseChange ℂ x, su3ToSlLinear.liftBaseChange ℂ y⁆ := by
  induction x with
  | add x₁ x₂ h₁ h₂ => simp only [add_lie, map_add, h₁, h₂]
  | tmul a X =>
    induction y with
    | add y₁ y₂ h₁ h₂ => simp only [lie_add, map_add, h₁, h₂]
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_lie, lie_smul,
        smul_smul, su3ToSlLinear_lie]

private noncomputable def su3RealPart (Z : SpecialLinear.sl (Fin 3) ℂ) : su3LieAlgebra :=
  ⟨(1 / 2 : ℂ) • (Z.1 - Z.1ᴴ), (mem_su3LieAlgebra _).mpr ⟨by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have hstar : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp
    rw [hstar, ← smul_neg, neg_sub], by
    have htr : Z.1.trace = 0 := LinearMap.mem_ker.mp Z.2
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, htr]
    simp⟩⟩

private noncomputable def su3ImagPart (Z : SpecialLinear.sl (Fin 3) ℂ) : su3LieAlgebra :=
  ⟨(-(Complex.I / 2)) • (Z.1 + Z.1ᴴ), (mem_su3LieAlgebra _).mpr ⟨by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose]
    have hstar : star (-(Complex.I / 2)) = Complex.I / 2 := by
      rw [star_neg, Complex.star_def, map_div₀, Complex.conj_I, map_ofNat]; ring
    rw [hstar, add_comm, neg_smul, neg_neg], by
    have htr : Z.1.trace = 0 := LinearMap.mem_ker.mp Z.2
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, htr]
    simp⟩⟩

private noncomputable def su3ComplexificationInv (Z : SpecialLinear.sl (Fin 3) ℂ) :
    ℂ ⊗[ℝ] su3LieAlgebra :=
  (1 : ℂ) ⊗ₜ[ℝ] su3RealPart Z + Complex.I ⊗ₜ[ℝ] su3ImagPart Z

private lemma su3ComplexificationInv_add (Z₁ Z₂ : SpecialLinear.sl (Fin 3) ℂ) :
    su3ComplexificationInv (Z₁ + Z₂) =
      su3ComplexificationInv Z₁ + su3ComplexificationInv Z₂ := by
  have h1 : su3RealPart (Z₁ + Z₂) = su3RealPart Z₁ + su3RealPart Z₂ := Subtype.ext <| by
    change (1 / 2 : ℂ) • ((Z₁.1 + Z₂.1) - (Z₁.1 + Z₂.1)ᴴ) =
      (1 / 2 : ℂ) • (Z₁.1 - Z₁.1ᴴ) + (1 / 2 : ℂ) • (Z₂.1 - Z₂.1ᴴ)
    rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
  have h2 : su3ImagPart (Z₁ + Z₂) = su3ImagPart Z₁ + su3ImagPart Z₂ := Subtype.ext <| by
    change (-(Complex.I / 2)) • ((Z₁.1 + Z₂.1) + (Z₁.1 + Z₂.1)ᴴ) =
      (-(Complex.I / 2)) • (Z₁.1 + Z₁.1ᴴ) + (-(Complex.I / 2)) • (Z₂.1 + Z₂.1ᴴ)
    rw [Matrix.conjTranspose_add, ← smul_add]; congr 1; abel
  dsimp [su3ComplexificationInv]
  rw [h1, h2, TensorProduct.tmul_add, TensorProduct.tmul_add]
  abel

private lemma su3Complexification_left_inv (u : ℂ ⊗[ℝ] su3LieAlgebra) :
    su3ComplexificationInv (su3ToSlLinear.liftBaseChange ℂ u) = u := by
  induction u with
  | add u₁ u₂ h₁ h₂ => rw [map_add, su3ComplexificationInv_add, h₁, h₂]
  | tmul c X =>
    have hX : (X : Matrix (Fin 3) (Fin 3) ℂ)ᴴ = -(X : Matrix (Fin 3) (Fin 3) ℂ) :=
      ((mem_su3LieAlgebra _).mp X.2).1
    have h1 : su3RealPart (c • su3ToSlLinear X) = c.re • X := Subtype.ext <| by
      change (1 / 2 : ℂ) • (c • X.1 - (c • X.1)ᴴ) = c.re • X.1
      rw [Matrix.conjTranspose_smul, hX, smul_neg, sub_neg_eq_add, ← add_smul, smul_smul]
      have hre : (1 / 2 : ℂ) * (c + star c) = (c.re : ℂ) := by apply Complex.ext <;> simp; ring
      rw [hre]; rfl
    have h2 : su3ImagPart (c • su3ToSlLinear X) = c.im • X := Subtype.ext <| by
      change (-(Complex.I / 2)) • (c • X.1 + (c • X.1)ᴴ) = c.im • X.1
      rw [Matrix.conjTranspose_smul, hX, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
      have him : (-(Complex.I / 2)) * (c - star c) = (c.im : ℂ) := by
        apply Complex.ext <;> simp; ring
      rw [him]; rfl
    dsimp [su3ComplexificationInv]
    rw [h1, h2, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, Complex.real_smul,
      Complex.real_smul, mul_one, ← TensorProduct.add_tmul, Complex.re_add_im]

private lemma su3Complexification_right_inv (Z : SpecialLinear.sl (Fin 3) ℂ) :
    su3ToSlLinear.liftBaseChange ℂ (su3ComplexificationInv Z) = Z := by
  apply Subtype.ext
  dsimp [su3ComplexificationInv, su3ToSlLinear]
  simp only [map_add, LinearMap.liftBaseChange_tmul, one_smul]
  ext i j
  change ((1 / 2 : ℂ) • (Z.1 - Z.1ᴴ) +
    Complex.I • ((-(Complex.I / 2)) • (Z.1 + Z.1ᴴ))) i j = Z.1 i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  linear_combination (Z.1 i j + (Z.1ᴴ) i j) * (-1 / 2 : ℂ) * Complex.I_sq

/-- The complexification $\mathbb{C} \otimes_{\mathbb{R}} \mathfrak{su}(3)$ is isomorphic as a
complex Lie algebra to $\mathfrak{sl}(3, \mathbb{C})$. -/
noncomputable def su3ComplexificationEquiv :
    (ℂ ⊗[ℝ] su3LieAlgebra) ≃ₗ⁅ℂ⁆ SpecialLinear.sl (Fin 3) ℂ :=
  { toLinearMap := su3ToSlLinear.liftBaseChange ℂ
    map_lie' := fun {x y} ↦ su3Complexification_fwd_map_lie x y
    invFun := su3ComplexificationInv
    left_inv := su3Complexification_left_inv
    right_inv := su3Complexification_right_inv }

private theorem su3ComplexificationEquiv_tmul_aux (c : ℂ) (X : su3LieAlgebra) :
    (su3ComplexificationEquiv (c ⊗ₜ[ℝ] X) : Matrix (Fin 3) (Fin 3) ℂ) =
      c • (X : Matrix (Fin 3) (Fin 3) ℂ) :=
  rfl

/-- Action of `su3ComplexificationEquiv` on pure tensors `c ⊗ₜ[ℝ] X`. -/
@[simp]
theorem su3ComplexificationEquiv_tmul (c : ℂ) (X : su3LieAlgebra) :
    (su3ComplexificationEquiv (c ⊗ₜ[ℝ] X) : Matrix (Fin 3) (Fin 3) ℂ) =
      c • (X : Matrix (Fin 3) (Fin 3) ℂ) :=
  su3ComplexificationEquiv_tmul_aux c X

end SU3

/-! ### Correspondence of complex representations -/

section RepEquiv

private lemma su3ComplexRepFwdAux_map_lie {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) (x y : ℂ ⊗[ℝ] su3LieAlgebra) :
    (ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ ⁅x, y⁆ =
      ⁅(ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ x,
        (ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ y⁆ := by
  induction x with
  | add x₁ x₂ h₁ h₂ => rw [add_lie, map_add, map_add, add_lie, h₁, h₂]
  | tmul a X =>
    induction y with
    | add y₁ y₂ h₁ h₂ => rw [lie_add, map_add, map_add, lie_add, h₁, h₂]
    | tmul b Y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.liftBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, smul_lie, lie_smul,
        smul_smul]
      exact congrArg ((a * b) • ·) (ρ.map_lie (x := X) (y := Y))

private noncomputable def su3ComplexRepFwd {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) :
    SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M :=
  ({ toLinearMap := (ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ
     map_lie' := fun {x y} ↦ su3ComplexRepFwdAux_map_lie ρ x y } :
      (ℂ ⊗[ℝ] su3LieAlgebra) →ₗ⁅ℂ⁆ Module.End ℂ M).comp su3ComplexificationEquiv.symm.toLieHom

private lemma su3ComplexRepFwd_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) (Z : SpecialLinear.sl (Fin 3) ℂ) :
    su3ComplexRepFwd ρ Z =
      (ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ
        (su3ComplexificationEquiv.symm Z) :=
  rfl

private def su3ComplexRepBwd {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M where
  toFun X := ρℂ (su3ToSlLinear X)
  map_add' X Y := by
    change ρℂ (su3ToSlLinear (X + Y)) = ρℂ (su3ToSlLinear X) + ρℂ (su3ToSlLinear Y)
    rw [su3ToSlLinear.map_add, map_add]
  map_smul' r X := by
    change ρℂ ((r : ℂ) • su3ToSlLinear X) = r • ρℂ (su3ToSlLinear X)
    rw [map_smul]; rfl
  map_lie' {X Y} := by rw [su3ToSlLinear_lie, ρℂ.map_lie]

private lemma su3ComplexRepBwd_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (X : su3LieAlgebra) :
    su3ComplexRepBwd ρℂ X = ρℂ (su3ToSlLinear X) :=
  rfl

/-- Bijection between real Lie algebra representations of $\mathfrak{su}(3)$ on a complex vector
space `M` and complex Lie algebra representations of $\mathfrak{sl}(3, \mathbb{C})$ on `M`. -/
noncomputable def su3ComplexRepEquiv (M : Type*) [AddCommGroup M] [Module ℂ M] :
    (su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) ≃
      (SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) where
  toFun := su3ComplexRepFwd
  invFun := su3ComplexRepBwd
  left_inv ρ := by
    ext X m
    rw [su3ComplexRepBwd_apply, su3ComplexRepFwd_apply]
    have hsymm : su3ComplexificationEquiv.symm (su3ToSlLinear X) = (1 : ℂ) ⊗ₜ[ℝ] X := by
      rw [LieEquiv.symm_apply_eq]
      exact Subtype.ext (by rw [su3ComplexificationEquiv_tmul, one_smul]; rfl)
    rw [hsymm, LinearMap.liftBaseChange_one_tmul]
    rfl
  right_inv ρℂ := by
    ext Z m
    rw [su3ComplexRepFwd_apply]
    have hgen : ∀ u : ℂ ⊗[ℝ] su3LieAlgebra,
        (su3ComplexRepBwd ρℂ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ u =
          ρℂ (su3ComplexificationEquiv u) := by
      intro u
      induction u with
      | add u₁ u₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
      | tmul c X =>
        have h1 : su3ComplexificationEquiv (c ⊗ₜ[ℝ] X) = c • su3ToSlLinear X :=
          Subtype.ext (su3ComplexificationEquiv_tmul c X)
        rw [LinearMap.liftBaseChange_tmul, h1, map_smul, LieHom.coe_toLinearMap,
          su3ComplexRepBwd_apply]
    rw [hgen (su3ComplexificationEquiv.symm Z), su3ComplexificationEquiv.apply_symm_apply]

private theorem su3ComplexRepEquiv_symm_apply_aux {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (X : su3LieAlgebra) :
    (su3ComplexRepEquiv M).symm ρℂ X =
      ρℂ ⟨(X : Matrix (Fin 3) (Fin 3) ℂ), ((mem_su3LieAlgebra _).mp X.2).2⟩ :=
  rfl

/-- Evaluation of the inverse of `su3ComplexRepEquiv` on an element of $\mathfrak{su}(3)$. -/
@[simp]
theorem su3ComplexRepEquiv_symm_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) (X : su3LieAlgebra) :
    (su3ComplexRepEquiv M).symm ρℂ X =
      ρℂ ⟨(X : Matrix (Fin 3) (Fin 3) ℂ), ((mem_su3LieAlgebra _).mp X.2).2⟩ :=
  su3ComplexRepEquiv_symm_apply_aux ρℂ X

/-- Evaluation of `su3ComplexRepEquiv M ρ` on an element of $\mathfrak{su}(3)$ inside
$\mathfrak{sl}(3, \mathbb{C})$. -/
@[simp]
theorem su3ComplexRepEquiv_apply_su3 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) (X : su3LieAlgebra) :
    su3ComplexRepEquiv M ρ
        ⟨(X : Matrix (Fin 3) (Fin 3) ℂ), ((mem_su3LieAlgebra _).mp X.2).2⟩ = ρ X := by
  have h : (su3ComplexRepEquiv M).symm (su3ComplexRepEquiv M ρ) X = ρ X :=
    congrArg (fun f ↦ f X) ((su3ComplexRepEquiv M).left_inv ρ)
  rwa [su3ComplexRepEquiv_symm_apply] at h

/-- Equivariant isomorphism between two complex representations of $\mathfrak{su}(3)$. -/
def SU3RepIso {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₁)
    (ρ₂ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₂) : Prop :=
  ∃ e : M₁ ≃ₗ[ℂ] M₂, ∀ x m, e (ρ₁ x m) = ρ₂ x (e m)

/-- Characterization of `SU3RepIso`. -/
theorem su3RepIso_iff {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₁)
    (ρ₂ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₂) :
    SU3RepIso ρ₁ ρ₂ ↔ ∃ e : M₁ ≃ₗ[ℂ] M₂, ∀ x m, e (ρ₁ x m) = ρ₂ x (e m) :=
  Iff.rfl

/-- Irreducibility of a complex representation of $\mathfrak{su}(3)$. -/
def SU3RepIsIrreducible {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) : Prop :=
  Nontrivial M ∧ ∀ S : Submodule ℂ M, (∀ x m, m ∈ S → ρ x m ∈ S) → S = ⊥ ∨ S = ⊤

/-- Characterization of `SU3RepIsIrreducible`. -/
theorem su3RepIsIrreducible_iff {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) :
    SU3RepIsIrreducible ρ ↔
      Nontrivial M ∧ ∀ S : Submodule ℂ M, (∀ x m, m ∈ S → ρ x m ∈ S) → S = ⊥ ∨ S = ⊤ :=
  Iff.rfl

private def Sl3Action {M : Type*} [AddCommGroup M] [Module ℂ M]
    (_ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) : Type _ :=
  M

private instance {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    AddCommGroup (Sl3Action ρℂ) :=
  inferInstanceAs (AddCommGroup M)

private instance {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    Module ℂ (Sl3Action ρℂ) :=
  inferInstanceAs (Module ℂ M)

private instance {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    LieRingModule (SpecialLinear.sl (Fin 3) ℂ) (Sl3Action ρℂ) :=
  LieRingModule.compLieHom M ρℂ

private instance {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) (Sl3Action ρℂ) :=
  LieModule.compLieHom M ρℂ

private instance sl3Action_finiteDimensional {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    FiniteDimensional ℂ (Sl3Action ρℂ) :=
  inferInstanceAs (FiniteDimensional ℂ M)

private def sl3ActionLinearEquiv {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρℂ : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ M) :
    Sl3Action ρℂ ≃ₗ[ℂ] M :=
  LinearEquiv.refl ℂ M

private def sl3ActionToSelfEquiv {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M]
    [LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) M] :
    Sl3Action (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) M) ≃ₗ⁅ℂ,
      SpecialLinear.sl (Fin 3) ℂ⁆ M where
  __ := LinearEquiv.refl ℂ M
  map_lie' {Z x} := by
    let y : M := x
    exact LieModule.toEnd_apply_apply ℂ (SpecialLinear.sl (Fin 3) ℂ) M Z y

private lemma su3Rep_invariant_iff_sl3 {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) (S : Submodule ℂ M) :
    (∀ x m, m ∈ S → ρ x m ∈ S) ↔ ∀ z m, m ∈ S → su3ComplexRepEquiv M ρ z m ∈ S := by
  constructor
  · intro h z m hm
    have h' : ∀ v : ℂ ⊗[ℝ] su3LieAlgebra, ∀ m ∈ S,
        (ρ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M).liftBaseChange ℂ v m ∈ S := by
      intro v
      induction v with
      | add v₁ v₂ h₁ h₂ =>
        intro m hm; rw [map_add, LinearMap.add_apply]; exact S.add_mem (h₁ m hm) (h₂ m hm)
      | tmul c x =>
        intro m hm; rw [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply]
        exact S.smul_mem c (h x m hm)
    exact h' (su3ComplexificationEquiv.symm z) m hm
  · intro h x m hm
    rw [← su3ComplexRepEquiv_apply_su3 ρ x]
    exact h _ m hm

private lemma su3RepIsIrreducible_iff_sl3Action {M : Type*} [AddCommGroup M] [Module ℂ M]
    (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M) :
    SU3RepIsIrreducible ρ ↔
      LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ)
        (Sl3Action (su3ComplexRepEquiv M ρ)) := by
  let ρℂ := su3ComplexRepEquiv M ρ
  let e := sl3ActionLinearEquiv ρℂ
  rw [su3RepIsIrreducible_iff]
  constructor
  · rintro ⟨hnt, hS⟩
    have : Nontrivial (Sl3Action ρℂ) := hnt
    refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
    let S : Submodule ℂ M := N.toSubmodule.map e.toLinearMap
    have hSinv : ∀ x m, m ∈ S → ρ x m ∈ S := by
      rw [su3Rep_invariant_iff_sl3]
      rintro z _ ⟨w, hw, rfl⟩
      exact ⟨⁅z, w⁆, N.lie_mem hw, rfl⟩
    rcases hS S hSinv with hbot | htop
    · exfalso; apply hN; refine (LieSubmodule.eq_bot_iff N).mpr fun w hw ↦ ?_
      have hw' : e w ∈ (⊥ : Submodule ℂ M) := hbot ▸ ⟨w, hw, rfl⟩
      exact e.injective (by simpa using hw')
    · refine eq_top_iff.mpr fun w _ ↦ ?_
      obtain ⟨w', hw', hww'⟩ := (htop ▸ trivial : e w ∈ S)
      rwa [e.injective hww'] at hw'
  · intro hirr
    have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) (Sl3Action ρℂ) := hirr
    have hnt1 : Nontrivial (Sl3Action ρℂ) :=
      LieModule.nontrivial_of_isIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) (Sl3Action ρℂ)
    refine ⟨hnt1, fun S hS ↦ ?_⟩
    rw [su3Rep_invariant_iff_sl3] at hS
    let N : LieSubmodule ℂ (SpecialLinear.sl (Fin 3) ℂ) (Sl3Action ρℂ) :=
      { S.comap e.toLinearMap with
        lie_mem := fun {z w} hw ↦ by
          change (su3ComplexRepEquiv M ρ) z (e w) ∈ S; exact hS z (e w) hw }
    rcases IsSimpleOrder.eq_bot_or_eq_top N with hbot | htop
    · left; refine (Submodule.eq_bot_iff S).mpr fun m hm ↦ ?_
      have hm' : e.symm m ∈ N := by simpa [N] using hm
      rw [hbot] at hm'
      simpa using congrArg e ((LieSubmodule.mem_bot _).mp hm')
    · right; refine eq_top_iff.mpr fun m _ ↦ ?_
      simpa [N] using (htop ▸ LieSubmodule.mem_top (e.symm m) : e.symm m ∈ N)

private lemma isIrreducible_of_lieModuleEquiv {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁]
    [AddCommGroup M₂] [Module ℂ M₂] [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M₁]
    [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M₂]
    (e : M₁ ≃ₗ⁅ℂ,SpecialLinear.sl (Fin 3) ℂ⁆ M₂)
    (h₁ : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) M₁) :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) M₂ := by
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) M₁ := h₁
  have : Nontrivial M₁ := LieModule.nontrivial_of_isIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) M₁
  have : Nontrivial M₂ := e.symm.toEquiv.nontrivial
  refine LieModule.IsIrreducible.mk fun N hN ↦ ?_
  let f : M₁ →ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ M₂ := e
  have hN' : N.comap f ≠ ⊥ := fun hbot ↦ hN <| (LieSubmodule.eq_bot_iff N).mpr fun m hm ↦ by
    have hm' : e.symm m ∈ N.comap f := by simpa [f] using hm
    rw [hbot] at hm'
    simpa using congrArg e ((LieSubmodule.mem_bot _).mp hm')
  have htop := (IsSimpleOrder.eq_bot_or_eq_top (N.comap f)).resolve_left hN'
  exact eq_top_iff.mpr fun m _ ↦ by
    simpa [f] using (htop ▸ LieSubmodule.mem_top (e.symm m) : e.symm m ∈ N.comap f)

/-- Equivalence between irreducibility as an $\mathfrak{su}(3)$-representation and
irreducibility as an $\mathfrak{sl}(3, \mathbb{C})$-module for a complex Lie module `M`. -/
theorem su3RepIsIrreducible_iff_isIrreducible {M : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M]
    [LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) M] :
    SU3RepIsIrreducible ((su3ComplexRepEquiv M).symm
        (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) M)) ↔
      LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) M := by
  rw [su3RepIsIrreducible_iff_sl3Action, Equiv.apply_symm_apply]
  exact ⟨isIrreducible_of_lieModuleEquiv sl3ActionToSelfEquiv,
    isIrreducible_of_lieModuleEquiv sl3ActionToSelfEquiv.symm⟩

private lemma su3RepIso_iff_nonempty_sl3Action_equiv {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    (ρ₁ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₁)
    (ρ₂ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M₂) :
    SU3RepIso ρ₁ ρ₂ ↔
      Nonempty (Sl3Action (su3ComplexRepEquiv M₁ ρ₁) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
        Sl3Action (su3ComplexRepEquiv M₂ ρ₂)) := by
  rw [su3RepIso_iff]
  constructor
  · rintro ⟨e, he⟩
    let e' : Sl3Action (su3ComplexRepEquiv M₁ ρ₁) ≃ₗ[ℂ] Sl3Action (su3ComplexRepEquiv M₂ ρ₂) :=
      (sl3ActionLinearEquiv _).trans (e.trans (sl3ActionLinearEquiv _).symm)
    refine ⟨{ __ := e', map_lie' := fun {z w} ↦ ?_ }⟩
    have hext : ∀ u : ℂ ⊗[ℝ] su3LieAlgebra, ∀ m : M₁,
        e ((ρ₁ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M₁).liftBaseChange ℂ u m) =
          (ρ₂ : su3LieAlgebra →ₗ[ℝ] Module.End ℂ M₂).liftBaseChange ℂ u (e m) := by
      intro u
      induction u with
      | add u₁ u₂ h₁ h₂ => intro m; simp only [map_add, LinearMap.add_apply, h₁, h₂]
      | tmul c x =>
        intro m; simp only [LinearMap.liftBaseChange_tmul, LinearMap.smul_apply, map_smul]
        exact congrArg (c • ·) (he x m)
    exact hext (su3ComplexificationEquiv.symm z) w
  · rintro ⟨e⟩
    let e' : M₁ ≃ₗ[ℂ] M₂ :=
      (sl3ActionLinearEquiv _).symm.trans (e.toLinearEquiv.trans (sl3ActionLinearEquiv _))
    refine ⟨e', fun x m ↦ ?_⟩
    have hlie := e.map_lie
      ⟨(x : Matrix (Fin 3) (Fin 3) ℂ), ((mem_su3LieAlgebra _).mp x.2).2⟩ m
    change e (su3ComplexRepEquiv M₁ ρ₁ ⟨↑x, _⟩ m) =
      su3ComplexRepEquiv M₂ ρ₂ ⟨↑x, _⟩ (e m) at hlie
    rwa [su3ComplexRepEquiv_apply_su3, su3ComplexRepEquiv_apply_su3] at hlie

end RepEquiv

/-! ### Irreducible representations $W_{j,k}$ and Hall Theorem 6.27 -/

section IrredReps

/-- The irreducible representation $W_{j,k}$ ($j, k \ge 1$) of $\mathfrak{su}(3)$ with highest
weight $(j - 1)\omega_0 + (k - 1)\omega_1$. -/
noncomputable def su3IrredRep (j k : ℕ+) : Type :=
  irreducibleQuotient (slThreePositiveBase ℂ)
    ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
      (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)

noncomputable instance (j k : ℕ+) : AddCommGroup (su3IrredRep j k) :=
  inferInstanceAs (AddCommGroup (irreducibleQuotient (slThreePositiveBase ℂ)
    ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
      (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)))

noncomputable instance (j k : ℕ+) : Module ℂ (su3IrredRep j k) :=
  inferInstanceAs (Module ℂ (irreducibleQuotient (slThreePositiveBase ℂ)
    ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
      (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)))

noncomputable instance (j k : ℕ+) :
    LieRingModule (SpecialLinear.sl (Fin 3) ℂ) (su3IrredRep j k) :=
  inferInstanceAs (LieRingModule (SpecialLinear.sl (Fin 3) ℂ)
    (irreducibleQuotient (slThreePositiveBase ℂ)
      ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
        (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)))

noncomputable instance (j k : ℕ+) :
    LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) (su3IrredRep j k) :=
  inferInstanceAs (LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ)
    (irreducibleQuotient (slThreePositiveBase ℂ)
      ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
        (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)))

instance (j k : ℕ+) :
    LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ) (su3IrredRep j k) :=
  inferInstanceAs (LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ)
    (irreducibleQuotient (slThreePositiveBase ℂ)
      ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
        (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)))

instance (j k : ℕ+) : FiniteDimensional ℂ (su3IrredRep j k) :=
  finiteDimensional_irreducibleQuotient_of_isDominantIntegral
    (isDominantIntegral_slThreeWeight (K := ℂ) ((j : ℕ) - 1) ((k : ℕ) - 1))

private noncomputable def su3IrredRepToQuotient (j k : ℕ+) :
    su3IrredRep j k ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
      irreducibleQuotient (slThreePositiveBase ℂ)
        ((((j : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
          (((k : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1) where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {_ _} := rfl

/-- The canonical $\mathfrak{su}(3)$-representation homomorphism on `su3IrredRep j k`. -/
noncomputable def su3IrredRepHom (j k : ℕ+) :
    su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ (su3IrredRep j k) :=
  (su3ComplexRepEquiv (su3IrredRep j k)).symm
    (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) (su3IrredRep j k))

/-- Each representation `su3IrredRepHom j k` is irreducible. -/
theorem isIrreducible_su3IrredRep (j k : ℕ+) : SU3RepIsIrreducible (su3IrredRepHom j k) :=
  (su3RepIsIrreducible_iff_isIrreducible (M := su3IrredRep j k)).mpr inferInstance

/-- Dimension formula for the irreducible $\mathfrak{su}(3)$-representation $W_{j,k}$:
$\dim_{\mathbb{C}} W_{j,k} = jk(j + k)/2$. -/
theorem finrank_su3IrredRep (j k : ℕ+) :
    Module.finrank ℂ (su3IrredRep j k) = (j : ℕ) * k * (j + k) / 2 := by
  have hfin := (su3IrredRepToQuotient j k).toLinearEquiv.finrank_eq
  rw [hfin, finrank_irreducibleQuotient_slThree (K := ℂ) ((j : ℕ) - 1) ((k : ℕ) - 1)]
  have hj : 1 ≤ (j : ℕ) := j.pos
  have hk : 1 ≤ (k : ℕ) := k.pos
  have h1 : ((j : ℕ) - 1) + 1 = j := by omega
  have h2 : ((k : ℕ) - 1) + 1 = k := by omega
  have h3 : ((j : ℕ) - 1) + ((k : ℕ) - 1) + 2 = (j : ℕ) + k := by omega
  rw [h1, h2, h3]

/-- **Hall Theorem 6.27**: every finite-dimensional irreducible complex representation of
$\mathfrak{su}(3)$ is isomorphic to $W_{j,k}$ for a unique pair $(j, k) \in \mathbb{N}_{\ge 1}^2$.
-/
theorem existsUnique_equiv_su3IrredRep {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M)
    (hρ : SU3RepIsIrreducible ρ) :
    ∃! p : ℕ+ × ℕ+, SU3RepIso ρ (su3IrredRepHom p.1 p.2) := by
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 3) ℂ)
      (Sl3Action (su3ComplexRepEquiv M ρ)) :=
    (su3RepIsIrreducible_iff_sl3Action ρ).mp hρ
  obtain ⟨⟨m₀, m₁⟩, ⟨e⟩, huniq⟩ :=
    existsUnique_equiv_irreducibleQuotient_slThree (K := ℂ)
      (M := Sl3Action (su3ComplexRepEquiv M ρ))
  let p₀ : ℕ+ × ℕ+ := (⟨m₀ + 1, Nat.succ_pos _⟩, ⟨m₁ + 1, Nat.succ_pos _⟩)
  have hiso_iff : ∀ p : ℕ+ × ℕ+,
      SU3RepIso ρ (su3IrredRepHom p.1 p.2) ↔
        Nonempty (Sl3Action (su3ComplexRepEquiv M ρ) ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
          irreducibleQuotient (slThreePositiveBase ℂ)
            ((((p.1 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
              (((p.2 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1)) := by
    intro p
    rw [su3RepIso_iff_nonempty_sl3Action_equiv]
    have hrew : su3ComplexRepEquiv (su3IrredRep p.1 p.2) (su3IrredRepHom p.1 p.2) =
        LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) (su3IrredRep p.1 p.2) :=
      (su3ComplexRepEquiv _).apply_symm_apply _
    rw [hrew]
    let e_rhs := sl3ActionToSelfEquiv.trans (su3IrredRepToQuotient p.1 p.2)
    exact ⟨fun ⟨f⟩ ↦ ⟨f.trans e_rhs⟩, fun ⟨f⟩ ↦ ⟨f.trans e_rhs.symm⟩⟩
  refine ⟨p₀, (hiso_iff p₀).mpr ⟨e⟩, fun q hq ↦ ?_⟩
  have heq := huniq ((q.1 : ℕ) - 1, (q.2 : ℕ) - 1) ((hiso_iff q).mp hq)
  have hj : (q.1 : ℕ) - 1 = m₀ := congrArg Prod.fst heq
  have hk : (q.2 : ℕ) - 1 = m₁ := congrArg Prod.snd heq
  have hq1 : 1 ≤ (q.1 : ℕ) := q.1.pos
  have hq2 : 1 ≤ (q.2 : ℕ) := q.2.pos
  exact Prod.ext (PNat.coe_inj.mp (by dsimp [p₀]; omega))
    (PNat.coe_inj.mp (by dsimp [p₀]; omega))

/-- The number of isomorphism classes of $n$-dimensional irreducible complex representations of
$\mathfrak{su}(3)$ equals `varrho n`. -/
theorem card_su3IrredRep_classes_eq_varrho (n : ℕ) :
    Nat.card {p : ℕ+ × ℕ+ // Module.finrank ℂ (su3IrredRep p.1 p.2) = n} = varrho n := by
  let S := (Finset.Icc 1 (2 * n) ×ˢ Finset.Icc 1 (2 * n)).filter
    fun p : ℕ × ℕ ↦ p.1 * p.2 * (p.1 + p.2) / 2 = n
  let e : {p : ℕ+ × ℕ+ // Module.finrank ℂ (su3IrredRep p.1 p.2) = n} ≃ S :=
    { toFun := fun ⟨⟨j, k⟩, hjk⟩ ↦ ⟨((j : ℕ), (k : ℕ)), by
        rw [finrank_su3IrredRep] at hjk
        have hmul : (j : ℕ) * k * (j + k) = 2 * n := by
          calc (j : ℕ) * k * (j + k) = 2 * ((j : ℕ) * k * (j + k) / 2) :=
                (Nat.mul_div_cancel' (two_dvd_mul_mul_add j k)).symm
            _ = 2 * n := by rw [hjk]
        have hj_pos : 1 ≤ (j : ℕ) := j.pos
        have hk_pos : 1 ≤ (k : ℕ) := k.pos
        have hj_le : (j : ℕ) ≤ 2 * n := by
          calc (j : ℕ) = (j : ℕ) * 1 * 1 := by ring
            _ ≤ (j : ℕ) * k * (j + k) := by gcongr; omega
            _ = 2 * n := hmul
        have hk_le : (k : ℕ) ≤ 2 * n := by
          calc (k : ℕ) = 1 * (k : ℕ) * 1 := by ring
            _ ≤ (j : ℕ) * k * (j + k) := by gcongr; omega
            _ = 2 * n := hmul
        simp [S, hj_pos, hj_le, hk_pos, hk_le, hjk]⟩
      invFun := fun ⟨⟨j, k⟩, hmem⟩ ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hmem
        exact ⟨(⟨j, hmem.1.1.1⟩, ⟨k, hmem.1.2.1⟩), by rw [finrank_su3IrredRep]; exact hmem.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_filter,
    Finset.sum_product, varrho_apply]

/-- Erratum witness for the paper's `j, k ∈ ℕ₀` phrasing: no irreducible complex representation of
$\mathfrak{su}(3)$ has dimension $0$ (either in the finite-dimensional `finrank` sense or the
general `rank` sense), whereas taking `j = 0` or `k = 0` in `j * k * (j + k) / 2` gives `0`. -/
theorem not_exists_zero_dim_irreducible_rep :
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
      (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M),
      SU3RepIsIrreducible ρ → Module.finrank ℂ M ≠ 0) ∧
    (∀ (M : Type) [AddCommGroup M] [Module ℂ M]
      (ρ : su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ M),
      SU3RepIsIrreducible ρ → Module.rank ℂ M ≠ 0) ∧
    (∀ j k : ℕ, (j = 0 ∨ k = 0) → j * k * (j + k) / 2 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _ _ _ ρ hρ
    have : Nontrivial M := ((su3RepIsIrreducible_iff ρ).mp hρ).1
    exact (Module.finrank_pos (R := ℂ) (M := M)).ne'
  · intro M _ _ ρ hρ
    have hnt : Nontrivial M := ((su3RepIsIrreducible_iff ρ).mp hρ).1
    exact (rank_pos_iff_nontrivial (R := ℂ) (M := M).mpr hnt).ne'
  · rintro j k (rfl | rfl) <;> simp

end IrredReps

/-! ### Unrestricted $n$-dimensional representations $r(n)$ and direct sums -/

section UnrestrictedReps

/-- The type of $n$-dimensional complex representations of $\mathfrak{su}(3)$ on `Fin n → ℂ`. -/
abbrev SU3ComplexRep (n : ℕ) : Type :=
  su3LieAlgebra →ₗ⁅ℝ⁆ Module.End ℂ (Fin n → ℂ)

/-- Equivalence of $n$-dimensional complex representations of $\mathfrak{su}(3)$ up to
`SU3RepIso`. -/
def su3RepSetoid (n : ℕ) : Setoid (SU3ComplexRep n) where
  r ρ₁ ρ₂ := SU3RepIso ρ₁ ρ₂
  iseqv :=
    { refl := fun _ ↦ (su3RepIso_iff _ _).mpr ⟨LinearEquiv.refl ℂ _, fun _ _ ↦ rfl⟩
      symm := fun {ρ₁ ρ₂} h ↦ by
        obtain ⟨e, he⟩ := (su3RepIso_iff ρ₁ ρ₂).mp h
        refine (su3RepIso_iff ρ₂ ρ₁).mpr ⟨e.symm, fun x m ↦ ?_⟩
        simpa using (congrArg e.symm (he x (e.symm m))).symm
      trans := fun {ρ₁ ρ₂ ρ₃} h₁ h₂ ↦ by
        obtain ⟨e₁, he₁⟩ := (su3RepIso_iff ρ₁ ρ₂).mp h₁
        obtain ⟨e₂, he₂⟩ := (su3RepIso_iff ρ₂ ρ₃).mp h₂
        exact (su3RepIso_iff ρ₁ ρ₃).mpr ⟨e₁.trans e₂, fun x m ↦ by simp [he₁, he₂]⟩ }

@[simp]
theorem su3RepSetoid_rel {n : ℕ} (ρ₁ ρ₂ : SU3ComplexRep n) :
    (su3RepSetoid n).r ρ₁ ρ₂ ↔ SU3RepIso ρ₁ ρ₂ :=
  Iff.rfl

/-- The number $r(n)$ of isomorphism classes of unrestricted $n$-dimensional complex
representations of $\mathfrak{su}(3)$. -/
noncomputable def unrestrictedRepCount (n : ℕ) : ℕ :=
  Nat.card (Quotient (su3RepSetoid n))

/-- The dimension `j * k * (j + k) / 2` of the irreducible representation $W_{j,k}$ for
`p = (j, k) : ℕ+ × ℕ+`. -/
def irredDim (p : ℕ+ × ℕ+) : ℕ :=
  (p.1 : ℕ) * p.2 * (p.1 + p.2) / 2

private theorem irredDim_apply_aux (p : ℕ+ × ℕ+) :
    irredDim p = (p.1 : ℕ) * p.2 * (p.1 + p.2) / 2 :=
  rfl

/-- Evaluation of `irredDim`. -/
@[simp]
theorem irredDim_apply (p : ℕ+ × ℕ+) :
    irredDim p = (p.1 : ℕ) * p.2 * (p.1 + p.2) / 2 :=
  irredDim_apply_aux p

/-- Every irreducible representation $W_{j,k}$ has positive dimension. -/
theorem irredDim_pos (p : ℕ+ × ℕ+) : 0 < irredDim p := by
  rw [irredDim_apply]
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have hp2 : 1 ≤ (p.2 : ℕ) := p.2.pos
  have h2 : 2 ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by
    calc 2 = 1 * 1 * (1 + 1) := by norm_num
      _ ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by gcongr
  omega

/-- Coordinate bound `p.1 ≤ 2 * irredDim p`. -/
theorem fst_le_two_mul_irredDim (p : ℕ+ × ℕ+) : (p.1 : ℕ) ≤ 2 * irredDim p := by
  rw [irredDim_apply, Nat.mul_div_cancel' (two_dvd_mul_mul_add p.1 p.2)]
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have hp2 : 1 ≤ (p.2 : ℕ) := p.2.pos
  calc (p.1 : ℕ) = (p.1 : ℕ) * 1 * 1 := by ring
    _ ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by gcongr; omega

/-- Coordinate bound `p.2 ≤ 2 * irredDim p`. -/
theorem snd_le_two_mul_irredDim (p : ℕ+ × ℕ+) : (p.2 : ℕ) ≤ 2 * irredDim p := by
  rw [irredDim_apply, Nat.mul_div_cancel' (two_dvd_mul_mul_add p.1 p.2)]
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have hp2 : 1 ≤ (p.2 : ℕ) := p.2.pos
  calc (p.2 : ℕ) = 1 * (p.2 : ℕ) * 1 := by ring
    _ ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by gcongr; omega

private noncomputable def multOfSl3Mod {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M]
    [LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) M] : ℕ+ × ℕ+ →₀ ℕ := by
  classical
  let m : ℕ+ × ℕ+ → ℕ := fun p ↦
    LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ) M (su3IrredRep p.1 p.2)
  let B := Finset.Icc 1 (2 * Module.finrank ℂ M) ×ˢ Finset.Icc 1 (2 * Module.finrank ℂ M)
  have hle_of_ne : ∀ p : ℕ+ × ℕ+, m p ≠ 0 → ((p.1 : ℕ), (p.2 : ℕ)) ∈ B := by
    intro p hp
    have hnz : ¬ Subsingleton (su3IrredRep p.1 p.2 →ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ M) :=
      fun _ ↦ hp (by dsimp [m]; rw [LieModule.isotypicMultiplicity_def]; exact
        Module.finrank_zero_of_subsingleton)
    have : Nontrivial (su3IrredRep p.1 p.2 →ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ M) :=
      not_subsingleton_iff_nontrivial.mp hnz
    obtain ⟨f, hf⟩ := exists_ne (0 : su3IrredRep p.1 p.2 →ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ M)
    have hker : f.ker = ⊥ :=
      (IsSimpleOrder.eq_bot_or_eq_top f.ker).resolve_right fun htop ↦ hf <|
        LieModuleHom.ext fun x ↦ by simpa using (htop ▸ LieSubmodule.mem_top x : x ∈ f.ker)
    have hle := LinearMap.finrank_le_finrank_of_injective
      (f := (f : su3IrredRep p.1 p.2 →ₗ[ℂ] M)) ((LieModuleHom.ker_eq_bot f).mp hker)
    rw [finrank_su3IrredRep, ← irredDim_apply] at hle
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨p.1.pos, (fst_le_two_mul_irredDim p).trans
      (Nat.mul_le_mul_left 2 hle)⟩, Finset.mem_Icc.mpr ⟨p.2.pos,
      (snd_le_two_mul_irredDim p).trans (Nat.mul_le_mul_left 2 hle)⟩⟩
  have hfin : Set.Finite {p : ℕ+ × ℕ+ | m p ≠ 0} := by
    refine Set.Finite.of_finite_image (f := fun p : ℕ+ × ℕ+ ↦ ((p.1 : ℕ), (p.2 : ℕ)))
      (B.finite_toSet.subset (fun _ ⟨p, hp, hq⟩ ↦ hq ▸ hle_of_ne p hp)) fun p _ q _ heq ↦
      Prod.ext (PNat.coe_inj.mp (congrArg Prod.fst heq))
        (PNat.coe_inj.mp (congrArg Prod.snd heq))
  exact Finsupp.onFinset hfin.toFinset m fun p hp ↦ hfin.mem_toFinset.mpr hp

private lemma multOfSl3Mod_apply {M : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M]
    [LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) M] (p : ℕ+ × ℕ+) :
    multOfSl3Mod (M := M) p =
      LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ) M (su3IrredRep p.1 p.2) :=
  rfl

private lemma su3IrredRep_equiv_iff (p q : ℕ+ × ℕ+) :
    Nonempty (su3IrredRep p.1 p.2 ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆ su3IrredRep q.1 q.2) ↔
      p = q := by
  constructor
  · rintro ⟨e⟩
    let e' := (su3IrredRepToQuotient p.1 p.2).symm.trans
      (e.trans (su3IrredRepToQuotient q.1 q.2))
    have hwt := (nonempty_lieModuleEquiv_iff_eq_of_isHighestWeightVector
      (isHighestWeightVector_irreducibleQuotientGenerator (slThreePositiveBase ℂ) _)
      (isHighestWeightVector_irreducibleQuotientGenerator (slThreePositiveBase ℂ) _)).mp ⟨e'⟩
    obtain ⟨h0, h1⟩ := slThreeWeight_injective hwt
    have hp1 := p.1.pos; have hp2 := p.2.pos; have hq1 := q.1.pos; have hq2 := q.2.pos
    exact Prod.ext (PNat.coe_inj.mp (by omega)) (PNat.coe_inj.mp (by omega))
  · rintro rfl; exact ⟨LieModuleEquiv.refl⟩

private noncomputable abbrev directSumOfFinsupp (μ : ℕ+ × ℕ+ →₀ ℕ) : Type :=
  ⨁ r : (Σ p : μ.support, Fin (μ p.1)), su3IrredRep r.1.1.1 r.1.1.2

private instance finiteDimensional_directSumOfFinsupp (μ : ℕ+ × ℕ+ →₀ ℕ) :
    FiniteDimensional ℂ (directSumOfFinsupp μ) := by
  classical
  exact (DirectSum.linearEquivFunOnFintype ℂ _
    (fun r : (Σ p : μ.support, Fin (μ p.1)) ↦ su3IrredRep r.1.1.1 r.1.1.2)).symm.finiteDimensional

private lemma finrank_directSumOfFinsupp (μ : ℕ+ × ℕ+ →₀ ℕ) :
    Module.finrank ℂ (directSumOfFinsupp μ) = ∑ p ∈ μ.support, μ p * irredDim p := by
  classical
  rw [Module.finrank_directSum (R := ℂ), Fintype.sum_sigma]
  simp only [finrank_su3IrredRep, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, irredDim_apply]
  exact Finset.sum_attach μ.support fun p ↦ μ p * ((p.1 : ℕ) * p.2 * (p.1 + p.2) / 2)

private noncomputable def irreducibleQuotientCongr
    {w₁ w₂ : Dual ℂ (specialLinearDiagonalCartan 2 ℂ)} (h : w₁ = w₂) :
    irreducibleQuotient (slThreePositiveBase ℂ) w₁ ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
      irreducibleQuotient (slThreePositiveBase ℂ) w₂ := by
  subst h; exact LieModuleEquiv.refl

private lemma sigma_fin_ext {α : Type*} {m : α → ℕ} {a₁ a₂ : α} (ha : a₁ = a₂)
    {i₁ : Fin (m a₁)} {i₂ : Fin (m a₂)} (hv : i₁.1 = i₂.1) :
    (⟨a₁, i₁⟩ : Σ a, Fin (m a)) = ⟨a₂, i₂⟩ := by
  subst ha; congr 1; exact Fin.ext hv

private lemma nonempty_sl3Mod_equiv_directSum (M : Type*) [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [LieRingModule (SpecialLinear.sl (Fin 3) ℂ) M]
    [LieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) M] :
    Nonempty (M ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
      directSumOfFinsupp (multOfSl3Mod (M := M))) := by
  classical
  obtain ⟨e₀⟩ := TauCeti.nonempty_lieModuleEquiv_directSum_irreducibleQuotient
    (K := ℂ) (L := SpecialLinear.sl (Fin 3) ℂ) (M := M) (slThreePositiveBase ℂ)
  let μ := multOfSl3Mod (M := M)
  let W := {l : Dual ℂ (specialLinearDiagonalCartan 2 ℂ) //
    IsDominantIntegral (slThreePositiveBase ℂ) l}
  let ι := Σ lam : W, Fin (LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ) M
    (irreducibleQuotient (slThreePositiveBase ℂ) lam.1))
  let κ := Σ p : μ.support, Fin (μ p.1)
  have hwt_bij : ∃ eW : W ≃ ℕ+ × ℕ+, ∀ lam : W,
      lam.1 = ((((eW lam).1 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
        ((((eW lam).2 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1 := by
    let toP : W → ℕ+ × ℕ+ := fun lam ↦
      (⟨Classical.choose (isDominantIntegral_slThreePositiveBase_iff.mp lam.2) + 1,
        Nat.succ_pos _⟩,
       ⟨Classical.choose (Classical.choose_spec
        (isDominantIntegral_slThreePositiveBase_iff.mp lam.2)) + 1, Nat.succ_pos _⟩)
    have htoP : ∀ lam : W,
        lam.1 = ((((toP lam).1 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
          ((((toP lam).2 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1 := fun lam ↦ by
      simpa [toP] using Classical.choose_spec
        (Classical.choose_spec (isDominantIntegral_slThreePositiveBase_iff.mp lam.2))
    let invP : ℕ+ × ℕ+ → W := fun p ↦
      ⟨(((p.1 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
        (((p.2 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1,
        isDominantIntegral_slThreeWeight ((p.1 : ℕ) - 1) ((p.2 : ℕ) - 1)⟩
    let eW : W ≃ ℕ+ × ℕ+ :=
      { toFun := toP
        invFun := invP
        left_inv := fun lam ↦ Subtype.ext (htoP lam).symm
        right_inv := fun p ↦ by
          have h := slThreeWeight_injective (K := ℂ) (htoP (invP p)).symm
          have hp1 := p.1.pos; have hp2 := p.2.pos
          have ht1 := (toP (invP p)).1.pos; have ht2 := (toP (invP p)).2.pos
          exact Prod.ext (PNat.coe_inj.mp (by omega)) (PNat.coe_inj.mp (by omega)) }
    exact ⟨eW, htoP⟩
  obtain ⟨eW, heW⟩ := hwt_bij
  have hmult : ∀ lam : W,
      LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ) M
        (irreducibleQuotient (slThreePositiveBase ℂ) lam.1) = μ (eW lam) := fun lam ↦ by
    rw [multOfSl3Mod_apply]
    exact LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv_type
      ((irreducibleQuotientCongr (heW lam)).trans
        (su3IrredRepToQuotient (eW lam).1 (eW lam).2).symm)
  let h_idx : ι ≃ κ :=
    { toFun := fun ⟨lam, i⟩ ↦
        have hnz : μ (eW lam) ≠ 0 := hmult lam ▸ (Fin.pos i).ne'
        ⟨⟨eW lam, Finsupp.mem_support_iff.mpr hnz⟩,
          ⟨i.1, Nat.lt_of_lt_of_eq i.2 (hmult lam)⟩⟩
      invFun := fun ⟨⟨p, hp⟩, i⟩ ↦
        ⟨eW.symm p, ⟨i.1, Nat.lt_of_lt_of_eq i.2
          ((hmult (eW.symm p)).trans (congrArg μ (eW.apply_symm_apply p))).symm⟩⟩
      left_inv := fun ⟨lam, i⟩ ↦ by
        dsimp only
        exact sigma_fin_ext
          (m := fun q : W ↦ LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ) M
            (irreducibleQuotient (slThreePositiveBase ℂ) q.1))
          (eW.symm_apply_apply lam) rfl
      right_inv := fun ⟨⟨p, hp⟩, i⟩ ↦ by
        dsimp only
        exact sigma_fin_ext (m := fun q : μ.support ↦ μ q.1)
          (Subtype.ext (eW.apply_symm_apply p)) rfl }
  have e₁ : (⨁ q : ι, irreducibleQuotient (slThreePositiveBase ℂ) q.1.1) ≃ₗ⁅ℂ,
      SpecialLinear.sl (Fin 3) ℂ⁆ ⨁ r : κ, irreducibleQuotient (slThreePositiveBase ℂ)
      (h_idx.symm r).1.1 :=
    DirectSum.lieModuleEquivCongrLeft ℂ (SpecialLinear.sl (Fin 3) ℂ) h_idx
  have e₂ : (⨁ r : κ, irreducibleQuotient (slThreePositiveBase ℂ) (h_idx.symm r).1.1) ≃ₗ⁅ℂ,
      SpecialLinear.sl (Fin 3) ℂ⁆ directSumOfFinsupp μ := by
    refine DirectSum.lieModuleEquivCongrRight fun r ↦ ?_
    have heq : (h_idx.symm r).1.1 =
        ((((r.1.1.1 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 0 +
          (((r.1.1.2 : ℕ) - 1 : ℕ) : ℂ) • specialLinearFundamentalWeight 2 ℂ 1) := by
      have h' := heW (h_idx.symm r).1
      rcases r with ⟨⟨p, hp⟩, i⟩
      have hr : eW (h_idx.symm ⟨⟨p, hp⟩, i⟩).1 = p := eW.apply_symm_apply p
      rwa [hr] at h'
    exact (irreducibleQuotientCongr heq).trans (su3IrredRepToQuotient r.1.1.1 r.1.1.2).symm
  exact ⟨e₀.trans (e₁.trans e₂)⟩

private lemma isotypicMultiplicity_directSumOfFinsupp (μ : ℕ+ × ℕ+ →₀ ℕ) (p : ℕ+ × ℕ+) :
    LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ)
      (directSumOfFinsupp μ) (su3IrredRep p.1 p.2) = μ p := by
  classical
  have hfin : ∀ r : (Σ q : μ.support, Fin (μ q.1)),
      FiniteDimensional ℂ (su3IrredRep p.1 p.2 →ₗ⁅ℂ, SpecialLinear.sl (Fin 3) ℂ⁆
        su3IrredRep r.1.1.1 r.1.1.2) := fun _ ↦
    TauCeti.LieModule.finite_lieModuleHom_of_isIrreducible
  rw [LieModule.isotypicMultiplicity_directSum _ hfin, Fintype.sum_sigma]
  have hterm : ∀ q : μ.support,
      LieModule.isotypicMultiplicity ℂ (SpecialLinear.sl (Fin 3) ℂ)
        (su3IrredRep q.1.1 q.1.2) (su3IrredRep p.1 p.2) = if p = q.1 then 1 else 0 := fun q ↦ by
    rw [LieModule.isotypicMultiplicity_def,
      TauCeti.LieModule.finrank_lieModuleHom ℂ (SpecialLinear.sl (Fin 3) ℂ)]
    simp only [su3IrredRep_equiv_iff]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  by_cases hp : p ∈ μ.support
  · rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro q _ hqp
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Subtype.ext h.symm) hqp
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hzero : ∀ q : μ.support, ¬ p = q.1 := fun q h ↦ hp (h ▸ q.2)
    calc ∑ x : μ.support, (if p = x.1 then μ x.1 else 0)
        = ∑ _ : μ.support, 0 :=
          Finset.sum_congr rfl fun q _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hzero q)
      _ = 0 := Finset.sum_const_zero
      _ = μ p := (Finsupp.notMem_support_iff.mp hp).symm

private noncomputable def sl3ToFinsupp {n : ℕ} (ρ : SU3ComplexRep n) :
    {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = n} :=
  let M := Sl3Action (su3ComplexRepEquiv (Fin n → ℂ) ρ)
  ⟨multOfSl3Mod (M := M), by
    obtain ⟨e⟩ := nonempty_sl3Mod_equiv_directSum (M := M)
    have hdim := e.toLinearEquiv.finrank_eq
    rw [finrank_directSumOfFinsupp] at hdim
    have hm : Module.finrank ℂ M = n := by
      rw [(sl3ActionLinearEquiv _).finrank_eq, Module.finrank_fin_fun]
    exact hdim.symm.trans hm⟩

private lemma sl3ToFinsupp_val {n : ℕ} (ρ : SU3ComplexRep n) :
    (sl3ToFinsupp ρ).1 = multOfSl3Mod (M := Sl3Action (su3ComplexRepEquiv (Fin n → ℂ) ρ)) :=
  rfl

private noncomputable def sl3LinEquivOfFinsupp {n : ℕ} (μ : ℕ+ × ℕ+ →₀ ℕ)
    (hμ : ∑ p ∈ μ.support, μ p * irredDim p = n) : directSumOfFinsupp μ ≃ₗ[ℂ] (Fin n → ℂ) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_directSumOfFinsupp, hμ, Module.finrank_fin_fun])

private noncomputable def sl3RepOfFinsupp {n : ℕ} (μ : ℕ+ × ℕ+ →₀ ℕ)
    (hμ : ∑ p ∈ μ.support, μ p * irredDim p = n) : SU3ComplexRep n :=
  (su3ComplexRepEquiv (Fin n → ℂ)).symm
    ((sl3LinEquivOfFinsupp μ hμ).lieConj.toLieHom.comp
      (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) (directSumOfFinsupp μ)))

private lemma sl3Action_sl3RepOfFinsupp_equiv {n : ℕ} (μ : ℕ+ × ℕ+ →₀ ℕ)
    (hμ : ∑ p ∈ μ.support, μ p * irredDim p = n) :
    Nonempty (Sl3Action (su3ComplexRepEquiv (Fin n → ℂ) (sl3RepOfFinsupp μ hμ)) ≃ₗ⁅ℂ,
      SpecialLinear.sl (Fin 3) ℂ⁆ directSumOfFinsupp μ) := by
  let e_lin := sl3LinEquivOfFinsupp μ hμ
  let ρℂ := e_lin.lieConj.toLieHom.comp
    (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 3) ℂ) (directSumOfFinsupp μ))
  refine ⟨{ __ := (sl3ActionLinearEquiv _).trans e_lin.symm, map_lie' := fun {z w} ↦ ?_ }⟩
  apply e_lin.injective
  let y : Fin n → ℂ := w
  have hact : su3ComplexRepEquiv (Fin n → ℂ) (sl3RepOfFinsupp μ hμ) z y = ρℂ z y := by
    dsimp only [sl3RepOfFinsupp]
    exact congrArg (fun f : SpecialLinear.sl (Fin 3) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin n → ℂ) ↦ f z y)
      ((su3ComplexRepEquiv (Fin n → ℂ)).apply_symm_apply ρℂ)
  change e_lin (e_lin.symm (su3ComplexRepEquiv (Fin n → ℂ) (sl3RepOfFinsupp μ hμ) z y)) =
    e_lin ⁅z, e_lin.symm y⁆
  rw [hact, e_lin.apply_symm_apply]
  simp only [ρℂ, LieHom.comp_apply, LieEquiv.coe_toLieHom, LinearEquiv.lieConj_apply,
    LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LieModule.toEnd_apply_apply]

/-- Bijection between isomorphism classes of unrestricted $n$-dimensional complex representations
of $\mathfrak{su}(3)$ and finitely supported multiplicity functions $\mu : \mathbb{N}_{\ge 1}^2
\to_0 \mathbb{N}$ satisfying $\sum_{p} \mu(p) \dim W_p = n$. -/
theorem nonempty_quotient_su3RepSetoid_equiv (n : ℕ) :
    Nonempty (Quotient (su3RepSetoid n) ≃
      {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = n}) := by
  have hwd : ∀ ρ₁ ρ₂ : SU3ComplexRep n, (su3RepSetoid n).r ρ₁ ρ₂ →
      sl3ToFinsupp ρ₁ = sl3ToFinsupp ρ₂ := fun ρ₁ ρ₂ h ↦ by
    obtain ⟨e⟩ := (su3RepIso_iff_nonempty_sl3Action_equiv ρ₁ ρ₂).mp h
    refine Subtype.ext <| Finsupp.ext fun p ↦ ?_
    change (sl3ToFinsupp ρ₁).1 p = (sl3ToFinsupp ρ₂).1 p
    rw [sl3ToFinsupp_val, sl3ToFinsupp_val, multOfSl3Mod_apply, multOfSl3Mod_apply]
    exact LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv e
  refine ⟨{ toFun := Quotient.lift sl3ToFinsupp hwd
            invFun := fun ⟨μ, hμ⟩ ↦ Quotient.mk (su3RepSetoid n) (sl3RepOfFinsupp μ hμ)
            left_inv := fun q ↦ Quotient.inductionOn q fun ρ ↦ Quotient.sound <| by
              change SU3RepIso (sl3RepOfFinsupp (sl3ToFinsupp ρ).1 (sl3ToFinsupp ρ).2) ρ
              rw [su3RepIso_iff_nonempty_sl3Action_equiv]
              obtain ⟨eM⟩ := nonempty_sl3Mod_equiv_directSum
                (M := Sl3Action (su3ComplexRepEquiv (Fin n → ℂ) ρ))
              obtain ⟨e_lhs⟩ := sl3Action_sl3RepOfFinsupp_equiv
                (sl3ToFinsupp ρ).1 (sl3ToFinsupp ρ).2
              exact ⟨e_lhs.trans eM.symm⟩
            right_inv := fun ⟨μ, hμ⟩ ↦ Subtype.ext <| Finsupp.ext fun p ↦ by
              change (sl3ToFinsupp (sl3RepOfFinsupp μ hμ)).1 p = μ p
              rw [sl3ToFinsupp_val, multOfSl3Mod_apply]
              obtain ⟨e_lhs⟩ := sl3Action_sl3RepOfFinsupp_equiv μ hμ
              rw [LieModule.isotypicMultiplicity_eq_of_lieModuleEquiv e_lhs,
                isotypicMultiplicity_directSumOfFinsupp] }⟩

/-- The unrestricted representation count `unrestrictedRepCount n` equals the number of finitely
supported multiplicity functions `μ : ℕ+ × ℕ+ →₀ ℕ` with weighted dimension sum `n`. -/
theorem unrestrictedRepCount_eq_card_finsupp (n : ℕ) :
    unrestrictedRepCount n =
      Nat.card {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = n} :=
  let ⟨e⟩ := nonempty_quotient_su3RepSetoid_equiv n
  Nat.card_congr e

/-- There is a unique $0$-dimensional representation of $\mathfrak{su}(3)$: $r(0) = 1$. -/
theorem unrestrictedRepCount_zero : unrestrictedRepCount 0 = 1 := by
  rw [unrestrictedRepCount_eq_card_finsupp 0]
  have : Nonempty {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = 0} :=
    ⟨⟨0, by simp⟩⟩
  have : Subsingleton {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = 0} := by
    refine ⟨fun ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ ↦ ?_⟩
    have hzero : ∀ μ : ℕ+ × ℕ+ →₀ ℕ, ∑ p ∈ μ.support, μ p * irredDim p = 0 → μ = 0 := by
      intro μ h; ext p; by_contra hp
      rcases mul_eq_zero.mp (Finset.sum_eq_zero_iff.mp h p (Finsupp.mem_support_iff.mpr hp)) with
        h0 | h0
      · exact hp h0
      · exact (irredDim_pos p).ne' h0
    exact Subtype.ext ((hzero μ₁ h₁).trans (hzero μ₂ h₂).symm)
  exact Nat.card_unique

/-- There is a unique $1$-dimensional representation of $\mathfrak{su}(3)$: $r(1) = 1$. -/
theorem unrestrictedRepCount_one : unrestrictedRepCount 1 = 1 := by
  rw [unrestrictedRepCount_eq_card_finsupp 1]
  let μ₀ : ℕ+ × ℕ+ →₀ ℕ := Finsupp.single (1, 1) 1
  have : Nonempty {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = 1} :=
    ⟨⟨μ₀, by simp [μ₀, irredDim_apply]⟩⟩
  have : Subsingleton {μ : ℕ+ × ℕ+ →₀ ℕ // ∑ p ∈ μ.support, μ p * irredDim p = 1} := by
    refine ⟨fun ⟨μ₁, h₁⟩ ⟨μ₂, h₂⟩ ↦ ?_⟩
    have heq_single : ∀ μ : ℕ+ × ℕ+ →₀ ℕ, ∑ p ∈ μ.support, μ p * irredDim p = 1 → μ = μ₀ := by
      intro μ h
      have hmem_one : ∀ p ∈ μ.support, μ p = 1 ∧ irredDim p = 1 := fun p hp ↦ by
        have hpos : 1 ≤ μ p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
        have hle := h ▸ Finset.single_le_sum (f := fun q ↦ μ q * irredDim q)
          (fun _ _ ↦ Nat.zero_le _) hp
        have hdim := irredDim_pos p
        exact mul_eq_one.mp (by nlinarith)
      have hdim_eq_one : ∀ p : ℕ+ × ℕ+, irredDim p = 1 → p = (1, 1) := fun p hp ↦ by
        have hp1 : 1 ≤ (p.1 : ℕ) := p.1.pos
        have hp2 : 1 ≤ (p.2 : ℕ) := p.2.pos
        rw [irredDim_apply] at hp
        have hmul : (p.1 : ℕ) * p.2 * (p.1 + p.2) = 2 := by
          calc (p.1 : ℕ) * p.2 * (p.1 + p.2) = 2 * ((p.1 : ℕ) * p.2 * (p.1 + p.2) / 2) :=
                (Nat.mul_div_cancel' (two_dvd_mul_mul_add p.1 p.2)).symm
            _ = 2 := by rw [hp]
        have hj1 : (p.1 : ℕ) = 1 := by
          by_contra hne
          have h2 : 2 ≤ (p.1 : ℕ) := by omega
          have h6 : 6 ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by
            calc 6 = 2 * 1 * (2 + 1) := by norm_num
              _ ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by gcongr
          omega
        have hk1 : (p.2 : ℕ) = 1 := by
          by_contra hne
          have h2 : 2 ≤ (p.2 : ℕ) := by omega
          have h6 : 6 ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by
            calc 6 = 1 * 2 * (1 + 2) := by norm_num
              _ ≤ (p.1 : ℕ) * p.2 * (p.1 + p.2) := by gcongr
          omega
        exact Prod.ext (PNat.coe_inj.mp hj1) (PNat.coe_inj.mp hk1)
      have h11 : (1, 1) ∈ μ.support := by
        by_contra hnot
        have hempty : μ.support = ∅ := Finset.eq_empty_of_forall_notMem fun p hp ↦
          hnot (hdim_eq_one p (hmem_one p hp).2 ▸ hp)
        rw [hempty, Finset.sum_empty] at h; omega
      ext p
      by_cases hp : p = (1, 1)
      · subst hp; simp [μ₀, (hmem_one (1, 1) h11).1]
      · have hnot : p ∉ μ.support := fun hmem ↦ hp (hdim_eq_one p (hmem_one p hmem).2)
        simp [μ₀, hp, Finsupp.notMem_support_iff.mp hnot]
    exact Subtype.ext ((heq_single μ₁ h₁).trans (heq_single μ₂ h₂).symm)
  exact Nat.card_unique

end UnrestrictedReps

end Papers.arxiv_2308_02319
