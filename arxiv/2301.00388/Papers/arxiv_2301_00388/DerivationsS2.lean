module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2301_00388.AutomorphismsS2Char23
public import TauCeti.Algebra.Lie.Derivation.Basic

import all Papers.arxiv_2301_00388.KantorAlgebras
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.DualNumber.Basic

/-!
# Subsection 2.1 (Part 3): Group Scheme $\mathbf{Aut}(S_2)$ and Lie Algebra $\mathfrak{Der}(S_2)$

Formalization of scalar extension, the group functor isomorphism
$\mathbf{Aut}(S_2) \cong \mathbf{Aff}_2$ (Theorem `\label{analuf}`), and the dual-number Lie
algebra isomorphism $\mathfrak{Der}(S_2) \cong \mathfrak{aff}_2(\mathbb{F})$ (Corollary at
`main.tex:651`) of Subsection 2.1 (*Conservative algebra $S_2$*, `arXiv:2301.00388v1`, lines
621–655) by Ivan Kaygorodov, Dolores Martín Barquero, and Cándido Martín González, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_00388.s2ScalarExtensionEquiv`,
  `Papers.arxiv_2301_00388.s2RightTensorRingEquiv`: scalar extension equivalences
  `R ⊗[F] S2 F ≃ₙₐ[R] S2 R` and `S2 F ⊗[F] R ≃+* S2 R`.
- `Papers.arxiv_2301_00388.s2AutMap`, `Papers.arxiv_2301_00388.autFunctorS2`,
  `Papers.arxiv_2301_00388.autFunctorS2IsoAff2`: Theorem `\label{analuf}`.
- `Papers.arxiv_2301_00388.IsDualNumberAutTangent`,
  `Papers.arxiv_2301_00388.isDualNumberAutTangent_iff_mem_derivationLieAlgebra`,
  `Papers.arxiv_2301_00388.autOfDerivation`, `Papers.arxiv_2301_00388.dualMatPerturb`:
  dual-number tangent-space bridge.
- `Papers.arxiv_2301_00388.derivationLieAlgebraS2EquivAff2`:
  `TauCeti.derivationLieAlgebra F (S2 F) ≃ₗ⁅F⁆ aff2LieSubalgebra F`.
-/

public section

namespace Papers.arxiv_2301_00388

open Matrix NonAssocAlgebra

/-! ### 1. Scalar extension and group scheme isomorphism Theorem `\label{analuf}` -/

section GroupScheme

/-- Coordinatewise pushforward of `S2 R` along a commutative ring homomorphism `α : R →+* S`. -/
def s2RingMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) : S2 R →ₙ+* S2 S where
  toFun x := ⟨fun i ↦ α (x.toFun i)⟩
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
  map_mul' x y := by ext i; fin_cases i <;> simp [map_sub, map_add, map_neg, map_mul, map_ofNat]

@[simp]
theorem s2RingMap_toFun {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) (x : S2 R)
    (i : Fin 4) : (s2RingMap α x).toFun i = α (x.toFun i) := (rfl)

theorem s2RingMap_s2Basis {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (i : Fin 4) : s2RingMap α (s2Basis R i) = s2Basis S i := by
  ext j; fin_cases i <;> fin_cases j <;> simp

private def s2ScalarLift (F R : Type*) [CommRing F] [CommRing R] [Algebra F R] :
    TensorProduct F R (S2 F) →+ S2 R :=
  TensorProduct.liftAddHom
    { toFun := fun r ↦
        { toFun := fun x ↦ r • s2RingMap (algebraMap F R) x
          map_zero' := by simp [map_zero, smul_zero]
          map_add' := fun x y ↦ by simp [map_add, smul_add] }
      map_zero' := AddMonoidHom.ext fun x ↦ by ext i; simp
      map_add' := fun r₁ r₂ ↦ AddMonoidHom.ext fun x ↦ by ext i; simp [add_mul] }
    (fun c r x ↦ by
      ext i; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, S2.smul_toFun, s2RingMap_toFun,
        Algebra.smul_def, map_mul]; ring)

/-- Canonical non-unital `R`-algebra isomorphism `R ⊗[F] S2 F ≃ₙₐ[R] S2 R` identifying `S2 R`
with the scalar extension of `S2 F` along `algebraMap F R`. -/
noncomputable def s2ScalarExtensionEquiv (F R : Type*) [CommRing F] [CommRing R] [Algebra F R] :
    TensorProduct F R (S2 F) ≃ₙₐ[R] S2 R where
  toFun := s2ScalarLift F R
  invFun y := ∑ i : Fin 4, y.toFun i ⊗ₜ[F] s2Basis F i
  left_inv z := by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      rw [s2ScalarLift, TensorProduct.liftAddHom_tmul]
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, S2.smul_toFun, s2RingMap_toFun]
      have hstep : ∀ i : Fin 4, (r * algebraMap F R (x.toFun i)) ⊗ₜ[F] s2Basis F i =
            r ⊗ₜ[F] (x.toFun i • s2Basis F i) := fun i ↦ by
        rw [show r * algebraMap F R (x.toFun i) = x.toFun i • r by
          rw [Algebra.smul_def, mul_comm], TensorProduct.smul_tmul]
      simp_rw [hstep, ← TensorProduct.tmul_sum, ← s2_eq_sum_basis]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add, S2.add_toFun, TensorProduct.add_tmul, Finset.sum_add_distrib, h₁, h₂]
  right_inv y := by
    ext k; simp only [map_sum, s2ScalarLift, TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, s2RingMap_s2Basis]
    fin_cases k <;> simp [Fin.sum_univ_four]
  map_add' := (s2ScalarLift F R).map_add
  map_smul' s z := by
    induction z using TensorProduct.inductionOn with
    | tmul r x =>
      simp only [TensorProduct.smul_tmul', smul_eq_mul, s2ScalarLift,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mul_smul]
    | add z₁ z₂ h₁ h₂ => simp [smul_add, map_add, h₁, h₂]
  map_mul' z₁ z₂ := by
    induction z₁ using TensorProduct.inductionOn with
    | tmul r₁ x₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | tmul r₂ x₂ =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, s2ScalarLift,
          TensorProduct.liftAddHom_tmul, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
          smul_mul_smul_comm]
      | add w₁ w₂ h₁ h₂ => simp [mul_add, map_add, h₁, h₂]
    | add w₁ w₂ h₁ h₂ => simp [add_mul, map_add, h₁, h₂]

@[simp]
theorem s2ScalarExtensionEquiv_tmul (F R : Type*) [CommRing F] [CommRing R] [Algebra F R]
    (r : R) (x : S2 F) :
    s2ScalarExtensionEquiv F R (r ⊗ₜ[F] x) = r • ⟨fun i ↦ algebraMap F R (x.toFun i)⟩ := by
  change s2ScalarLift F R (r ⊗ₜ[F] x) = _
  rw [s2ScalarLift, TensorProduct.liftAddHom_tmul]; rfl

@[simp]
theorem s2ScalarExtensionEquiv_symm_apply (F R : Type*) [CommRing F] [CommRing R] [Algebra F R]
    (y : S2 R) :
    (s2ScalarExtensionEquiv F R).symm y = ∑ i : Fin 4, y.toFun i ⊗ₜ[F] s2Basis F i := (rfl)

/-- Companion ring equivalence `S2 F ⊗[F] R ≃+* S2 R` matching the paper's tensor-factor order
$(S_2)_R := S_2 \otimes_F R$. -/
noncomputable def s2RightTensorRingEquiv (F R : Type*) [CommRing F] [CommRing R] [Algebra F R] :
    TensorProduct F (S2 F) R ≃+* S2 R :=
  let c : TensorProduct F (S2 F) R ≃+* TensorProduct F R (S2 F) :=
    { toEquiv := (TensorProduct.comm F (S2 F) R).toEquiv
      map_add' := (TensorProduct.comm F (S2 F) R).map_add
      map_mul' := fun z₁ z₂ ↦ by
        induction z₁ using TensorProduct.inductionOn with
        | tmul x₁ r₁ =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul x₂ r₂ => simp [Algebra.TensorProduct.tmul_mul_tmul]
          | add w₁ w₂ h₁ h₂ =>
            dsimp only [LinearEquiv.coe_toEquiv, Equiv.toFun_as_coe] at h₁ h₂ ⊢
            rw [mul_add, map_add, h₁, h₂, map_add, mul_add]
        | add w₁ w₂ h₁ h₂ =>
          dsimp only [LinearEquiv.coe_toEquiv, Equiv.toFun_as_coe] at h₁ h₂ ⊢
          rw [add_mul, map_add, h₁, h₂, map_add, add_mul] }
  c.trans (s2ScalarExtensionEquiv F R).toRingEquiv

@[simp]
theorem s2RightTensorRingEquiv_tmul (F R : Type*) [CommRing F] [CommRing R] [Algebra F R]
    (x : S2 F) (r : R) :
    s2RightTensorRingEquiv F R (x ⊗ₜ[F] r) = r • ⟨fun i ↦ algebraMap F R (x.toFun i)⟩ := by
  change s2ScalarExtensionEquiv F R (TensorProduct.comm F (S2 F) R (x ⊗ₜ[F] r)) = _; simp

theorem s2RightTensorRingEquiv_tmul_mul (F R : Type*) [CommRing F] [CommRing R] [Algebra F R]
    (x : S2 F) (r s : R) :
    s2RightTensorRingEquiv F R (x ⊗ₜ[F] (r * s)) =
      r • s2RightTensorRingEquiv F R (x ⊗ₜ[F] s) := by
  simp [smul_smul]

private lemma s2AutMap_comm {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (S2 R)) (u : S2 R) :
    s2RingMap α (φ u) = s2RowLin ((φ.rowMat (s2Basis R)).map α) (s2RingMap α u) := by
  ext k
  have hu : φ u = ∑ i : Fin 4, u.toFun i • φ (s2Basis R i) := by
    conv_lhs => rw [s2_eq_sum_basis u, ← NonUnitalAlgAut.coe_toEquiv φ]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ aut_map_smul φ _ _
  rw [s2RingMap_toFun, hu, s2_toFun_sum, map_sum, s2RowLin_toFun]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [S2.smul_toFun, s2RingMap_toFun, map_mul, Matrix.map_apply,
      NonUnitalAlgAut.rowMat_apply, s2Basis_repr]

private noncomputable def s2AutMapFun {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (S2 R)) : NonUnitalAlgAut S (S2 S) :=
  s2AutOfRowMat ((φ.rowMat (s2Basis R)).map α) ((φ⁻¹.rowMat (s2Basis R)).map α)
    (by rw [← Matrix.map_mul, φ.rowMat_mul_inv (s2Basis R),
      Matrix.map_one α (map_zero α) (map_one α)])
    (by rw [← Matrix.map_mul, φ.rowMat_inv_mul (s2Basis R),
      Matrix.map_one α (map_zero α) (map_one α)])
    (fun i j ↦ by
      rw [← s2RingMap_s2Basis α i, ← s2RingMap_s2Basis α j, ← map_mul (s2RingMap α),
        ← s2AutMap_comm α φ (s2Basis R i * s2Basis R j), ← s2AutMap_comm α φ (s2Basis R i),
        ← s2AutMap_comm α φ (s2Basis R j), aut_map_mul, map_mul (s2RingMap α)])

/-- Base-change group homomorphism `NonUnitalAlgAut R (S2 R) →* NonUnitalAlgAut S (S2 S)`
induced by a ring homomorphism `α : R →+* S`. -/
noncomputable def s2AutMap {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S) :
    NonUnitalAlgAut R (S2 R) →* NonUnitalAlgAut S (S2 S) where
  toFun := s2AutMapFun α
  map_one' := by
    apply NonUnitalAlgAut.rowMat_inj (s2Basis S)
    rw [s2AutMapFun, s2AutOfRowMat_rowMat, NonUnitalAlgAut.rowMat_one, NonUnitalAlgAut.rowMat_one,
      Matrix.map_one α (map_zero α) (map_one α)]
  map_mul' φ ψ := by
    apply NonUnitalAlgAut.rowMat_inj (s2Basis S)
    rw [NonUnitalAlgAut.rowMat_mul (s2Basis S)]
    simp only [s2AutMapFun, s2AutOfRowMat_rowMat, NonUnitalAlgAut.rowMat_mul, Matrix.map_mul]

@[simp]
theorem s2AutMap_rowMat {R S : Type*} [CommRing R] [CommRing S] (α : R →+* S)
    (φ : NonUnitalAlgAut R (S2 R)) :
    (s2AutMap α φ).rowMat (s2Basis S) = (φ.rowMat (s2Basis R)).map α := by
  change (s2AutMapFun α φ).rowMat (s2Basis S) = _
  exact s2AutOfRowMat_rowMat _ _ _ _ _

open CategoryTheory in
/-- The automorphism group functor $\mathbf{Aut}(S_2) : \mathbf{Alg}_F \to \mathbf{Grp}$
sending an `F`-algebra `R` to `NonUnitalAlgAut R (S2 R)`. -/
noncomputable def autFunctorS2.{v, u} (F : Type u) [Field F] : CommAlgCat.{v} F ⥤ GrpCat.{v} where
  obj R := GrpCat.of (NonUnitalAlgAut R (S2 R))
  map {R S} α := GrpCat.ofHom (s2AutMap α.hom.toRingHom)
  map_id R := by
    apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (s2Basis R); simp
  map_comp {R S T} α β := by
    apply GrpCat.ext; intro φ; apply NonUnitalAlgAut.rowMat_inj (s2Basis T)
    simp [s2AutMap_rowMat, Matrix.map_map]

open CategoryTheory in
private lemma autFunctorS2_natural {F : Type*} [Field F] {R S : CommAlgCat F} (α : R ⟶ S)
    (eR : NonUnitalAlgAut R (S2 R) ≃* aff2Subgroup R)
    (eS : NonUnitalAlgAut S (S2 S) ≃* aff2Subgroup S)
    (hnat : ∀ (φ : NonUnitalAlgAut R (S2 R)) (i j : Fin 2),
      ((eS (s2AutMap α.hom.toRingHom φ)).1 : Matrix (Fin 2) (Fin 2) S) i j =
        α.hom (((eR φ).1 : Matrix (Fin 2) (Fin 2) R) i j)) :
    (autFunctorS2 F).map α ≫ eS.toGrpIso.hom = eR.toGrpIso.hom ≫ (aff2Functor F).map α := by
  apply GrpCat.ext
  intro (φ : NonUnitalAlgAut R (S2 R))
  apply Subtype.ext; apply Units.ext; ext i j
  exact hnat φ i j

open CategoryTheory in
/-- Theorem `\label{analuf}`: for an arbitrary field `F`, there is an isomorphism of group
functors $\mathbf{Aut}(S_2) \cong \mathbf{Aff}_2$. -/
noncomputable def autFunctorS2IsoAff2.{v, u} (F : Type u) [Field F] :
    autFunctorS2.{v, u} F ≅ aff2Functor.{v, u} F := by
  by_cases h2 : (2 : F) = 0
  · let h2T : ∀ (T : CommAlgCat.{v} F), (2 : T) = 0 := fun T ↦ by
      simpa only [map_ofNat, map_zero] using congrArg (algebraMap F T) h2
    refine NatIso.ofComponents (fun R ↦ (s2AutEquivAff2CaseB R (h2T R)).toGrpIso)
      (fun {R S} α ↦ autFunctorS2_natural α (s2AutEquivAff2CaseB R (h2T R))
        (s2AutEquivAff2CaseB S (h2T S)) fun φ i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, s2AutMap_rowMat])
  · by_cases h3 : (3 : F) = 0
    · let h3T : ∀ (T : CommAlgCat.{v} F), (3 : T) = 0 := fun T ↦ by
        simpa only [map_ofNat, map_zero] using congrArg (algebraMap F T) h3
      refine NatIso.ofComponents (fun R ↦ (s2AutEquivAff2CaseC R (h3T R)).toGrpIso)
        (fun {R S} α ↦ autFunctorS2_natural α (s2AutEquivAff2CaseC R (h3T R))
          (s2AutEquivAff2CaseC S (h3T S)) fun φ i j ↦ by
            fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, s2AutMap_rowMat])
    · let inv2 : ∀ (T : CommAlgCat.{v} F), Invertible (2 : T) := fun T ↦
        (show IsUnit (2 : T) from by
          simpa only [map_ofNat] using IsUnit.map (algebraMap F T) (IsUnit.mk0 _ h2)).invertible
      let inv3 : ∀ (T : CommAlgCat.{v} F), Invertible (3 : T) := fun T ↦
        (show IsUnit (3 : T) from by
          simpa only [map_ofNat] using IsUnit.map (algebraMap F T) (IsUnit.mk0 _ h3)).invertible
      refine NatIso.ofComponents
        (fun R ↦ let _ := inv2 R; let _ := inv3 R; (s2AutEquivAff2CaseA R).toGrpIso)
        (fun {R S} α ↦ ?_)
      let _ := inv2 R; let _ := inv3 R; let _ := inv2 S; let _ := inv3 S
      exact autFunctorS2_natural α (s2AutEquivAff2CaseA R) (s2AutEquivAff2CaseA S)
        fun φ i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [-NonUnitalAlgAut.rowMat_apply, s2AutMap_rowMat]

end GroupScheme

/-! ### 2. Dual-number Lie algebra and $\mathfrak{Der}(S_2) \cong \mathfrak{aff}_2(\mathbb{F})$ -/

section DualNumberLie

private def s2DualFst {F : Type*} [CommRing F] (x : S2 (DualNumber F)) : S2 F :=
  ⟨fun i ↦ (x.toFun i).fst⟩
private def s2DualSnd {F : Type*} [CommRing F] (x : S2 (DualNumber F)) : S2 F :=
  ⟨fun i ↦ (x.toFun i).snd⟩
private def s2DualMk {F : Type*} [CommRing F] (a b : S2 F) : S2 (DualNumber F) :=
  ⟨fun i ↦ TrivSqZeroExt.inl (a.toFun i) + TrivSqZeroExt.inr (b.toFun i)⟩
private lemma s2DualMk_toFun {F : Type*} [CommRing F] (a b : S2 F) (i : Fin 4) :
    (s2DualMk a b).toFun i = TrivSqZeroExt.inl (a.toFun i) + TrivSqZeroExt.inr (b.toFun i) := rfl
private lemma s2DualMk_eta {F : Type*} [CommRing F] (x : S2 (DualNumber F)) :
    s2DualMk (s2DualFst x) (s2DualSnd x) = x := by
  ext i <;> simp [s2DualMk_toFun, s2DualFst, s2DualSnd]
private lemma dual_fst_two {F : Type*} [CommRing F] : (2 : DualNumber F).fst = 2 := rfl
private lemma dual_snd_two {F : Type*} [CommRing F] : (2 : DualNumber F).snd = 0 := rfl
private lemma dual_fst_three {F : Type*} [CommRing F] : (3 : DualNumber F).fst = 3 := rfl
private lemma dual_snd_three {F : Type*} [CommRing F] : (3 : DualNumber F).snd = 0 := rfl
private lemma s2DualMk_mul {F : Type*} [CommRing F] (a₁ b₁ a₂ b₂ : S2 F) :
    s2DualMk a₁ b₁ * s2DualMk a₂ b₂ = s2DualMk (a₁ * a₂) (b₁ * a₂ + a₁ * b₂) := by
  apply s2_ext4 <;> ext <;>
    simp [s2DualMk_toFun, S2.mul_toFun_zero, S2.mul_toFun_one, S2.mul_toFun_two,
      S2.mul_toFun_three, dual_fst_two, dual_snd_two, dual_fst_three, dual_snd_three] <;> ring

private def dualUnit {F : Type*} [CommRing F] (a : F) : (DualNumber F)ˣ :=
  ⟨TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a, TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-a),
    by ext <;> simp, by ext <;> simp⟩
private lemma dualUnit_val {F : Type*} [CommRing F] (a : F) :
    (dualUnit a : DualNumber F) = TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a := rfl
private lemma dualUnit_inv_val {F : Type*} [CommRing F] (a : F) :
    (((dualUnit a)⁻¹ : (DualNumber F)ˣ) : DualNumber F) =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (-a) := rfl
private lemma dualEps_sq {F : Type*} [CommRing F] (b : F) :
    (TrivSqZeroExt.inr b : DualNumber F) ^ 2 = 0 := by rw [pow_two]; ext <;> simp
private lemma dualEps_cube {F : Type*} [CommRing F] (b : F) :
    (TrivSqZeroExt.inr b : DualNumber F) ^ 3 = 0 := by rw [pow_succ, dualEps_sq, zero_mul]
private lemma dual_one_add_inr_mul_inr {F : Type*} [CommRing F] (a b : F) :
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a) * (TrivSqZeroExt.inr b : DualNumber F) =
      TrivSqZeroExt.inr b := by ext <;> simp [TrivSqZeroExt.fst_mul]
private lemma dual_inr_mul_one_add_inr {F : Type*} [CommRing F] (a b : F) :
    (TrivSqZeroExt.inr b : DualNumber F) * (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a) =
      TrivSqZeroExt.inr b := by ext <;> simp [TrivSqZeroExt.fst_mul]
private lemma dual_inr_mul_inl {F : Type*} [CommRing F] (b c : F) :
    (TrivSqZeroExt.inr b : DualNumber F) * TrivSqZeroExt.inl c = TrivSqZeroExt.inr (b * c) := by
  ext <;> simp [TrivSqZeroExt.fst_mul]
private lemma dual_one_add_inr_sq {F : Type*} [CommRing F] (a : F) :
    (TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr a : DualNumber F) ^ 2 =
      TrivSqZeroExt.inl 1 + TrivSqZeroExt.inr (2 * a) := by
  rw [pow_two]; ext <;> simp [TrivSqZeroExt.fst_mul]; ring

@[instance_reducible]
private def dualInvertible2 (F : Type*) [CommRing F] [Invertible (2 : F)] :
    Invertible (2 : DualNumber F) :=
  ⟨TrivSqZeroExt.inl ⅟(2 : F),
    by ext <;> simp [TrivSqZeroExt.fst_mul, dual_fst_two, dual_snd_two],
    by ext <;> simp [TrivSqZeroExt.fst_mul, dual_fst_two, dual_snd_two]⟩

@[instance_reducible]
private def dualInvertible3 (F : Type*) [CommRing F] [Invertible (3 : F)] :
    Invertible (3 : DualNumber F) :=
  ⟨TrivSqZeroExt.inl ⅟(3 : F),
    by ext <;> simp [TrivSqZeroExt.fst_mul, dual_fst_three, dual_snd_three],
    by ext <;> simp [TrivSqZeroExt.fst_mul, dual_fst_three, dual_snd_three]⟩

/-- The `DualNumber F`-linear extension of `d : Module.End F (S2 F)` to `S2 (DualNumber F)`. -/
def dualLiftEnd (F : Type*) [CommRing F] (d : Module.End F (S2 F)) :
    Module.End (DualNumber F) (S2 (DualNumber F)) where
  toFun x := s2DualMk (d (s2DualFst x)) (d (s2DualSnd x))
  map_add' x y := by
    have hf : s2DualFst (x + y) = s2DualFst x + s2DualFst y := by ext k; rfl
    have hs : s2DualSnd (x + y) = s2DualSnd x + s2DualSnd y := by ext k; rfl
    rw [hf, hs, map_add, map_add]; ext i <;> simp [s2DualMk_toFun]
  map_smul' z x := by
    have hf : s2DualFst (z • x) = z.fst • s2DualFst x := by
      ext k; simp [s2DualFst, TrivSqZeroExt.fst_mul]
    have hs : s2DualSnd (z • x) = z.fst • s2DualSnd x + z.snd • s2DualFst x := by
      ext k; simp [s2DualSnd, s2DualFst]
    rw [hf, hs, map_smul, map_add, map_smul, map_smul]
    ext i <;> simp [s2DualMk_toFun, add_comm]

@[simp]
theorem dualLiftEnd_toFun (F : Type*) [CommRing F] (d : Module.End F (S2 F))
    (x : S2 (DualNumber F)) (i : Fin 4) :
    (dualLiftEnd F d x).toFun i =
      TrivSqZeroExt.inl ((d ⟨fun j ↦ (x.toFun j).fst⟩).toFun i) +
        TrivSqZeroExt.inr ((d ⟨fun j ↦ (x.toFun j).snd⟩).toFun i) := (rfl)

/-- The infinitesimal perturbation `1 + ε • d` on `S2 (DualNumber F)`. -/
def dualPerturbMap (F : Type*) [CommRing F] (d : Module.End F (S2 F)) :
    Module.End (DualNumber F) (S2 (DualNumber F)) :=
  LinearMap.id + (DualNumber.eps : DualNumber F) • dualLiftEnd F d

@[simp]
theorem dualPerturbMap_apply (F : Type*) [CommRing F] (d : Module.End F (S2 F))
    (x : S2 (DualNumber F)) :
    dualPerturbMap F d x = x + (DualNumber.eps : DualNumber F) • dualLiftEnd F d x := (rfl)

private lemma dualPerturbMap_s2DualMk {F : Type*} [CommRing F] (d : Module.End F (S2 F))
    (a b : S2 F) : dualPerturbMap F d (s2DualMk a b) = s2DualMk a (b + d a) := by
  have hf : s2DualFst (s2DualMk a b) = a := by ext k; simp [s2DualFst, s2DualMk_toFun]
  have hs : s2DualSnd (s2DualMk a b) = b := by ext k; simp [s2DualSnd, s2DualMk_toFun]
  ext i <;> simp [dualPerturbMap, s2DualMk_toFun, TrivSqZeroExt.fst_mul]

/-- The Lie-algebra / tangent-space predicate on `Module.End F (S2 F)`: `1 + ε • d` lies in
`NonUnitalAlgAut (DualNumber F) (S2 (DualNumber F))`. -/
def IsDualNumberAutTangent (F : Type*) [CommRing F] (d : Module.End F (S2 F)) : Prop :=
  ∃ φ : NonUnitalAlgAut (DualNumber F) (S2 (DualNumber F)),
    ∀ x : S2 (DualNumber F), φ x = dualPerturbMap F d x

private def mkPerturbAut {F : Type*} [CommRing F] (d : Module.End F (S2 F))
    (hd : ∀ x y : S2 F, d (x * y) = d x * y + x * d y) :
    NonUnitalAlgAut (DualNumber F) (S2 (DualNumber F)) :=
  ⟨{ toFun := dualPerturbMap F d, invFun := dualPerturbMap F (-d)
     left_inv := fun x ↦ by
       rw [← s2DualMk_eta x, dualPerturbMap_s2DualMk, dualPerturbMap_s2DualMk]; simp
     right_inv := fun x ↦ by
       rw [← s2DualMk_eta x, dualPerturbMap_s2DualMk, dualPerturbMap_s2DualMk]; simp
     map_add' := (dualPerturbMap F d).map_add, map_smul' := (dualPerturbMap F d).map_smul
     map_mul' := fun x y ↦ by
       rw [← s2DualMk_eta x, ← s2DualMk_eta y, s2DualMk_mul, dualPerturbMap_s2DualMk,
         dualPerturbMap_s2DualMk, dualPerturbMap_s2DualMk, s2DualMk_mul, hd]
       congr 1; simp only [mul_add, add_mul]; abel }⟩

/-- The tangent condition `1 + ε • d ∈ Aut(S2(F[ε]))` coincides with
`TauCeti.derivationLieAlgebra F (S2 F)`. -/
theorem isDualNumberAutTangent_iff_mem_derivationLieAlgebra (F : Type*) [CommRing F]
    (d : Module.End F (S2 F)) :
    IsDualNumberAutTangent F d ↔ d ∈ TauCeti.derivationLieAlgebra F (S2 F) := by
  constructor
  · rintro ⟨φ, hφ⟩; rw [TauCeti.mem_derivationLieAlgebra]; intro a b
    have hmul := aut_map_mul φ (s2DualMk a 0) (s2DualMk b 0)
    rw [hφ, hφ, hφ, s2DualMk_mul, dualPerturbMap_s2DualMk, dualPerturbMap_s2DualMk,
      dualPerturbMap_s2DualMk, s2DualMk_mul] at hmul
    ext i
    simpa [s2DualMk_toFun] using congrArg (fun w : S2 (DualNumber F) ↦ (w.toFun i).snd) hmul
  · intro hd; rw [TauCeti.mem_derivationLieAlgebra] at hd
    exact ⟨mkPerturbAut d hd, fun _ ↦ rfl⟩

/-- The dual-number automorphism `1 + ε • d` associated to
`d : TauCeti.derivationLieAlgebra F (S2 F)`. -/
def autOfDerivation {F : Type*} [CommRing F] (d : TauCeti.derivationLieAlgebra F (S2 F)) :
    NonUnitalAlgAut (DualNumber F) (S2 (DualNumber F)) :=
  mkPerturbAut d.1 (TauCeti.derivationLieAlgebra.leibniz d)

theorem autOfDerivation_rowMat {F : Type*} [CommRing F]
    (d : TauCeti.derivationLieAlgebra F (S2 F)) (i j : Fin 4) :
    (autOfDerivation d).rowMat (s2Basis (DualNumber F)) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) +
        TrivSqZeroExt.inr ((d.1 (s2Basis F i)).toFun j) := by
  have hb : s2Basis (DualNumber F) i = s2DualMk (s2Basis F i) 0 := by
    ext k <;> by_cases hik : i = k <;> simp [hik, s2DualMk_toFun]
  rw [NonUnitalAlgAut.rowMat_apply, s2Basis_repr]
  change (dualPerturbMap F d.1 (s2Basis (DualNumber F) i)).toFun j = _
  rw [hb, dualPerturbMap_s2DualMk]; by_cases hij : i = j <;> simp [hij, s2DualMk_toFun]

/-- The matrix `1 + ε • M` in `GL (Fin 2) (DualNumber F)` attached to
`M : Matrix (Fin 2) (Fin 2) F`. -/
def dualMatPerturb (F : Type*) [CommRing F] (M : Matrix (Fin 2) (Fin 2) F) :
    GL (Fin 2) (DualNumber F) :=
  ⟨Matrix.of fun i j ↦ TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (M i j),
   Matrix.of fun i j ↦ TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (-M i j),
   by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
   by ext i j <;> fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

@[simp]
theorem dualMatPerturb_apply (F : Type*) [CommRing F] (M : Matrix (Fin 2) (Fin 2) F)
    (i j : Fin 2) :
    (dualMatPerturb F M : Matrix (Fin 2) (Fin 2) (DualNumber F)) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (M i j) := (rfl)

section LieEquivSection

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The tangent space of `aff2Subgroup (DualNumber F)` is `aff2LieSubalgebra F`. -/
theorem dualMatPerturb_mem_aff2Subgroup_iff (F : Type*) [CommRing F]
    (M : Matrix (Fin 2) (Fin 2) F) :
    dualMatPerturb F M ∈ aff2Subgroup (DualNumber F) ↔ M ∈ aff2LieSubalgebra F := by
  simp only [mem_aff2Subgroup_iff, dualMatPerturb_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by simpa using congrArg TrivSqZeroExt.snd h0,
      by simpa using congrArg TrivSqZeroExt.snd h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by ext <;> simp [h0], by ext <;> simp [h1]⟩⟩

private noncomputable def s2EndRowMat {F : Type*} [CommRing F] (d : Module.End F (S2 F)) :
    Matrix (Fin 4) (Fin 4) F := Matrix.of fun i j ↦ (d (s2Basis F i)).toFun j

private lemma s2EndRowMat_inj {F : Type*} [CommRing F] :
    Function.Injective (s2EndRowMat (F := F)) := by
  intro d₁ d₂ h; ext x k
  have h1 : ∀ i : Fin 4, d₁ (s2Basis F i) = d₂ (s2Basis F i) := fun i ↦ by
    ext j; exact congrFun (congrFun h i) j
  rw [s2_eq_sum_basis x]; simp only [map_sum, map_smul, h1]

private lemma s2EndRowMat_lie {F : Type*} [CommRing F] (d₁ d₂ : Module.End F (S2 F)) :
    s2EndRowMat ⁅d₁, d₂⁆ = s2EndRowMat d₂ * s2EndRowMat d₁ - s2EndRowMat d₁ * s2EndRowMat d₂ := by
  have hmul :
      ∀ a b : Module.End F (S2 F), s2EndRowMat (a * b) = s2EndRowMat b * s2EndRowMat a := by
    intro a b; ext i k
    change (a (b (s2Basis F i))).toFun k =
      ∑ j : Fin 4, (b (s2Basis F i)).toFun j * (a (s2Basis F j)).toFun k
    conv_lhs => rw [s2_eq_sum_basis (b (s2Basis F i)), map_sum]
    simp [s2_toFun_sum]
  have hsub : ∀ a b : Module.End F (S2 F), s2EndRowMat (a - b) = s2EndRowMat a - s2EndRowMat b :=
    fun _ _ ↦ by ext i j; rfl
  change s2EndRowMat (d₁ * d₂ - d₂ * d₁) = _; rw [hsub, hmul, hmul]

private lemma s2EndRowMat_s2RowLin {F : Type*} [CommRing F] (M : Matrix (Fin 4) (Fin 4) F) :
    s2EndRowMat (s2RowLin M) = M := by ext i j; exact s2RowLin_s2Basis_toFun M i j

private def s2DerMatA (F : Type*) [CommRing F] [Invertible (2 : F)] (a b : F) :
    Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 2 then -b else 0
    else if i = 1 then if j = 0 then -(b * ⅟(2 : F)) else if j = 1 then a else 0
    else if i = 2 then if j = 2 then -a else if j = 3 then -(3 * b * ⅟(2 : F)) else 0
    else if j = 3 then -2 * a else 0

private def s2DerMatB (F : Type*) [CommRing F] (a b : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    if i = 1 then if j = 0 then b else if j = 1 then a else 0
    else if i = 2 then if j = 2 then a else if j = 3 then b else 0 else 0

private def s2DerMatC (F : Type*) [CommRing F] (a b : F) : Matrix (Fin 4) (Fin 4) F :=
  Matrix.of fun i j ↦
    if i = 0 then if j = 2 then -b else 0
    else if i = 1 then if j = 0 then b else if j = 1 then a else 0
    else if i = 2 then if j = 2 then -a else 0
    else if j = 3 then -2 * a else 0

private lemma dual_aut_unit_of_eq {F : Type*} [CommRing F]
    (d : TauCeti.derivationLieAlgebra F (S2 F)) {l : (DualNumber F)ˣ}
    (h : (autOfDerivation d).rowMat (s2Basis (DualNumber F)) 1 1 = (l : DualNumber F)) :
    l = dualUnit ((d.1 (s2Basis F 1)).toFun 1) := by
  apply Units.ext; rw [← h, autOfDerivation_rowMat]; simp [dualUnit_val]

private lemma dual_aut_inr_of_eq {F : Type*} [CommRing F]
    (d : TauCeti.derivationLieAlgebra F (S2 F)) {i j : Fin 4} (hij : i ≠ j) {m : DualNumber F}
    (h : (autOfDerivation d).rowMat (s2Basis (DualNumber F)) i j = m) :
    m = TrivSqZeroExt.inr ((d.1 (s2Basis F i)).toFun j) := by
  rw [← h, autOfDerivation_rowMat, ite_eq_right_iff.mpr fun h' ↦ absurd h' hij,
    TrivSqZeroExt.inl_zero, zero_add]

private lemma s2EndRowMat_of_dual {F : Type*} [CommRing F]
    (d : TauCeti.derivationLieAlgebra F (S2 F)) (D : Matrix (Fin 4) (Fin 4) F)
    (hmat : ∀ i j : Fin 4, (autOfDerivation d).rowMat (s2Basis (DualNumber F)) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (D i j)) :
    s2EndRowMat d.1 = D := by
  ext i j; have hs := congrArg TrivSqZeroExt.snd (hmat i j)
  rw [autOfDerivation_rowMat] at hs; simpa [s2EndRowMat] using hs

private lemma s2DerMat_mem_of_dualRowMat {F : Type*} [CommRing F] (M : Matrix (Fin 4) (Fin 4) F)
    (φ : NonUnitalAlgAut (DualNumber F) (S2 (DualNumber F)))
    (hφ : ∀ i j : Fin 4, φ.rowMat (s2Basis (DualNumber F)) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (M i j)) :
    s2RowLin M ∈ TauCeti.derivationLieAlgebra F (S2 F) := by
  rw [← isDualNumberAutTangent_iff_mem_derivationLieAlgebra]
  refine ⟨φ, fun x ↦ ?_⟩
  have hbasis : ∀ i : Fin 4, φ (s2Basis (DualNumber F) i) =
      s2DualMk (s2Basis F i) ⟨fun j ↦ M i j⟩ := fun i ↦ by
    rw [NonUnitalAlgAut.apply_basis_eq_sum_rowMat (s2Basis (DualNumber F)) φ i]
    refine S2.ext (funext fun j ↦ ?_)
    rw [s2_toFun_sum]
    simp only [S2.smul_toFun, s2Basis_toFun, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hφ]
    by_cases hij : i = j <;> simp [hij, s2DualMk_toFun]
  have hx : x = ∑ i : Fin 4, (TrivSqZeroExt.inl ((s2DualFst x).toFun i) +
        TrivSqZeroExt.inr ((s2DualSnd x).toFun i)) • s2Basis (DualNumber F) i := by
    conv_lhs => rw [← s2DualMk_eta x, s2_eq_sum_basis (s2DualMk (s2DualFst x) (s2DualSnd x))]
    rfl
  calc φ x = ∑ i : Fin 4, (TrivSqZeroExt.inl ((s2DualFst x).toFun i) +
          TrivSqZeroExt.inr ((s2DualSnd x).toFun i)) •
            s2DualMk (s2Basis F i) ⟨fun j ↦ M i j⟩ := by
        conv_lhs => rw [hx, ← NonUnitalAlgAut.coe_toEquiv φ, map_sum]
        simp_rw [map_smul, NonUnitalAlgAut.coe_toEquiv, hbasis]
    _ = s2DualMk (s2DualFst x) (s2DualSnd x + s2RowLin M (s2DualFst x)) := by
        refine S2.ext (funext fun k ↦ ?_)
        ext
        · rw [s2_toFun_sum, Fin.sum_univ_four]
          fin_cases k <;> simp [s2DualMk_toFun, s2DualFst, TrivSqZeroExt.fst_mul]
        · rw [s2_toFun_sum, Fin.sum_univ_four]
          fin_cases k <;>
            simp [s2DualMk_toFun, s2DualFst, s2DualSnd, s2RowLin_toFun, Fin.sum_univ_four] <;>
            ring
    _ = dualPerturbMap F (s2RowLin M) x := by rw [← dualPerturbMap_s2DualMk, s2DualMk_eta]

private lemma s2AutMatA_dual {F : Type*} [CommRing F] [Invertible (2 : F)] [Invertible (3 : F)]
    (a b : F) (i j : Fin 4) :
    let _ := dualInvertible2 F
    let _ := dualInvertible3 F
    s2AutMatA (DualNumber F) (dualUnit a) (TrivSqZeroExt.inr (-b)) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (s2DerMatA F a b i j) := by
  let _ := dualInvertible2 F; let _ := dualInvertible3 F
  have h3inl : (3 : DualNumber F) = TrivSqZeroExt.inl 3 := rfl
  have hinv2 : ⅟(2 : DualNumber F) = TrivSqZeroExt.inl ⅟(2 : F) := rfl
  fin_cases i <;> fin_cases j <;>
    simp only [s2AutMatA_apply, s2DerMatA, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      dualUnit_val, dualUnit_inv_val, dualEps_sq, dualEps_cube, h3inl, hinv2,
      dual_one_add_inr_mul_inr, dual_one_add_inr_sq, dual_inr_mul_inl] <;>
    (ext <;> simp [TrivSqZeroExt.fst_mul]); ring

private lemma s2AutMatB_dual {F : Type*} [CommRing F] (h2 : (2 : F) = 0) (a b : F)
    (i j : Fin 4) :
    s2AutMatB (DualNumber F) (dualUnit a) (TrivSqZeroExt.inr b) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (s2DerMatB F a b i j) := by
  have hneg : (-a : F) = a := by linear_combination -a * h2
  have h2a : (2 : F) * a = 0 := by linear_combination a * h2
  fin_cases i <;> fin_cases j <;>
    simp only [s2AutMatB_apply, s2DerMatB, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      dualUnit_val, dualUnit_inv_val, dualEps_sq, dualEps_cube, dual_one_add_inr_sq,
      hneg, h2a] <;>
    (ext <;> simp)

private lemma s2AutMatC_dual {F : Type*} [CommRing F] (a b : F) (i j : Fin 4) :
    s2AutMatC (DualNumber F) (dualUnit a) (TrivSqZeroExt.inr b) i j =
      TrivSqZeroExt.inl (if i = j then 1 else 0) + TrivSqZeroExt.inr (s2DerMatC F a b i j) := by
  fin_cases i <;> fin_cases j <;>
    simp only [s2AutMatC_apply, s2DerMatC, Matrix.of_apply, Fin.isValue, ↓reduceIte,
      dualUnit_val, dualUnit_inv_val, dualEps_sq, dualEps_cube, dual_one_add_inr_sq,
      dual_inr_mul_one_add_inr] <;>
    (ext <;> simp)

private noncomputable def mkDerivationLieEquiv {F : Type*} [CommRing F]
    (mat : F → F → Matrix (Fin 4) (Fin 4) F) (extA extB : Module.End F (S2 F) → F)
    (extA_add : ∀ d₁ d₂, extA (d₁ + d₂) = extA d₁ + extA d₂)
    (extB_add : ∀ d₁ d₂, extB (d₁ + d₂) = extB d₁ + extB d₂)
    (extA_smul : ∀ (r : F) d, extA (r • d) = r * extA d)
    (extB_smul : ∀ (r : F) d, extB (r • d) = r * extB d)
    (hD : ∀ d : TauCeti.derivationLieAlgebra F (S2 F),
      s2EndRowMat d.1 = mat (extA d.1) (extB d.1))
    (hmem : ∀ a b : F, s2RowLin (mat a b) ∈ TauCeti.derivationLieAlgebra F (S2 F))
    (hmatA : ∀ a b, mat a b 1 1 = a)
    (hmat_extA : ∀ a b, extA (s2RowLin (mat a b)) = a)
    (hmat_extB : ∀ a b, extB (s2RowLin (mat a b)) = b)
    (hlie0 : ∀ a₁ b₁ a₂ b₂, (mat a₂ b₂ * mat a₁ b₁ - mat a₁ b₁ * mat a₂ b₂) 1 1 = 0)
    (hlieB : ∀ a₁ b₁ a₂ b₂,
      extB (s2RowLin (mat a₂ b₂ * mat a₁ b₁ - mat a₁ b₁ * mat a₂ b₂)) = b₁ * a₂ - b₂ * a₁) :
    TauCeti.derivationLieAlgebra F (S2 F) ≃ₗ⁅F⁆ aff2LieSubalgebra F where
  toFun d := ⟨Matrix.of fun | 0, 1 => extB d.1 | 1, 1 => extA d.1 | _, _ => 0, rfl, rfl⟩
  invFun M := ⟨s2RowLin (mat (M.1 1 1) (M.1 0 1)), hmem (M.1 1 1) (M.1 0 1)⟩
  map_add' d₁ d₂ := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [extA_add, extB_add]
  map_smul' r d := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [extA_smul, extB_smul, smul_eq_mul]
  map_lie' {d₁ d₂} := by
    apply Subtype.ext; rw [LieSubalgebra.coe_bracket, LieSubalgebra.coe_bracket]
    have hl := s2EndRowMat_lie d₁.1 d₂.1; rw [hD d₁, hD d₂] at hl
    have hcomm : ⁅d₁.1, d₂.1⁆ =
        s2RowLin (mat (extA d₂.1) (extB d₂.1) * mat (extA d₁.1) (extB d₁.1) -
          mat (extA d₁.1) (extB d₁.1) * mat (extA d₂.1) (extB d₂.1)) :=
      s2EndRowMat_inj (by rw [hl, s2EndRowMat_s2RowLin])
    have h11 : extA ⁅d₁.1, d₂.1⁆ = 0 := by
      rw [← hmatA (extA ⁅d₁.1, d₂.1⁆) (extB ⁅d₁.1, d₂.1⁆),
        ← hD ⟨⁅d₁.1, d₂.1⁆, (TauCeti.derivationLieAlgebra F (S2 F)).lie_mem d₁.2 d₂.2⟩,
        hl, hlie0]
    have h01 : extB ⁅d₁.1, d₂.1⁆ = extB d₁.1 * extA d₂.1 - extB d₂.1 * extA d₁.1 := by
      rw [hcomm, hlieB]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Ring.lie_def, Matrix.mul_apply]
    · simp only [Matrix.of_apply]
      change extB ⁅d₁.1, d₂.1⁆ = _
      rw [h01, Ring.lie_def]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Ring.lie_def, Matrix.mul_apply]
    · simp only [Matrix.of_apply]
      change extA ⁅d₁.1, d₂.1⁆ = _
      rw [h11, Ring.lie_def]
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  left_inv d := by
    apply Subtype.ext; apply s2EndRowMat_inj; dsimp only; rw [s2EndRowMat_s2RowLin, hD d]; rfl
  right_inv M := by
    apply Subtype.ext
    have hm : (M : Matrix (Fin 2) (Fin 2) F) ∈ aff2LieSubalgebra F := SetLike.coe_mem M
    have hm00 : (M : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := hm.1
    have hm10 : (M : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := hm.2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hm00, hm10, hmat_extA, hmat_extB]

private lemma s2DerMatA_eq_of_derivation {F : Type*} [CommRing F] [Invertible (2 : F)]
    [Invertible (3 : F)] (d : TauCeti.derivationLieAlgebra F (S2 F)) :
    s2EndRowMat d.1 =
      s2DerMatA F ((d.1 (s2Basis F 1)).toFun 1) (-((d.1 (s2Basis F 0)).toFun 2)) := by
  let _ := dualInvertible2 F; let _ := dualInvertible3 F
  obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatA (autOfDerivation d); dsimp only at hmat
  have hl := dual_aut_unit_of_eq d (by
    simpa only [s2AutMatA_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      using congrFun (congrFun hmat 1) 1)
  have hm := dual_aut_inr_of_eq d (by decide : (0 : Fin 4) ≠ 2) (by
    simpa only [s2AutMatA_apply, Fin.isValue, ↓reduceIte, Fin.reduceEq]
      using congrFun (congrFun hmat 0) 2)
  have hneg : (TrivSqZeroExt.inr ((d.1 (s2Basis F 0)).toFun 2) : DualNumber F) =
      TrivSqZeroExt.inr (-(-((d.1 (s2Basis F 0)).toFun 2))) := by rw [neg_neg]
  refine s2EndRowMat_of_dual d _ fun i j ↦ ?_
  rw [hl, hm, hneg] at hmat
  exact (congrFun (congrFun hmat i) j).trans (s2AutMatA_dual _ _ i j)

private lemma s2DerMatA_mem_derivation {F : Type*} [CommRing F] [Invertible (2 : F)]
    [Invertible (3 : F)] (a b : F) :
    s2RowLin (s2DerMatA F a b) ∈ TauCeti.derivationLieAlgebra F (S2 F) := by
  let _ := dualInvertible2 F; let _ := dualInvertible3 F
  exact s2DerMat_mem_of_dualRowMat (s2DerMatA F a b)
    (s2AutA (DualNumber F) (TrivSqZeroExt.inr (-b)) (dualUnit a))
    fun i j ↦ by rw [s2AutA_rowMat]; exact s2AutMatA_dual a b i j

private lemma s2DerMatB_eq_of_derivation {F : Type*} [CommRing F] (h2 : (2 : F) = 0)
    (d : TauCeti.derivationLieAlgebra F (S2 F)) :
    s2EndRowMat d.1 =
      s2DerMatB F ((d.1 (s2Basis F 1)).toFun 1) ((d.1 (s2Basis F 1)).toFun 0) := by
  have h2D : (2 : DualNumber F) = 0 := by ext <;> simp [dual_fst_two, dual_snd_two, h2]
  obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatB h2D (autOfDerivation d)
  dsimp only at hmat
  have hl := dual_aut_unit_of_eq d (by
    simpa only [s2AutMatB_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      using congrFun (congrFun hmat 1) 1)
  have hm := dual_aut_inr_of_eq d (by decide : (1 : Fin 4) ≠ 0) (by
    simpa only [s2AutMatB_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      using congrFun (congrFun hmat 1) 0)
  refine s2EndRowMat_of_dual d _ fun i j ↦ ?_
  rw [hl, hm] at hmat
  exact (congrFun (congrFun hmat i) j).trans (s2AutMatB_dual h2 _ _ i j)

private lemma s2DerMatB_mem_derivation {F : Type*} [CommRing F] (h2 : (2 : F) = 0) (a b : F) :
    s2RowLin (s2DerMatB F a b) ∈ TauCeti.derivationLieAlgebra F (S2 F) := by
  have h2D : (2 : DualNumber F) = 0 := by ext <;> simp [dual_fst_two, dual_snd_two, h2]
  exact s2DerMat_mem_of_dualRowMat (s2DerMatB F a b)
    (s2AutB (DualNumber F) h2D (TrivSqZeroExt.inr b) (dualUnit a))
    fun i j ↦ by rw [s2AutB_rowMat]; exact s2AutMatB_dual h2 a b i j

private lemma s2DerMatC_eq_of_derivation {F : Type*} [CommRing F] (h3 : (3 : F) = 0)
    (d : TauCeti.derivationLieAlgebra F (S2 F)) :
    s2EndRowMat d.1 =
      s2DerMatC F ((d.1 (s2Basis F 1)).toFun 1) ((d.1 (s2Basis F 1)).toFun 0) := by
  have h3D : (3 : DualNumber F) = 0 := by ext <;> simp [dual_fst_three, dual_snd_three, h3]
  obtain ⟨⟨l, m⟩, hmat, _⟩ := s2Aut_rowMat_eq_s2AutMatC h3D (autOfDerivation d)
  dsimp only at hmat
  have hl := dual_aut_unit_of_eq d (by
    simpa only [s2AutMatC_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      using congrFun (congrFun hmat 1) 1)
  have hm := dual_aut_inr_of_eq d (by decide : (1 : Fin 4) ≠ 0) (by
    simpa only [s2AutMatC_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      using congrFun (congrFun hmat 1) 0)
  refine s2EndRowMat_of_dual d _ fun i j ↦ ?_
  rw [hl, hm] at hmat
  exact (congrFun (congrFun hmat i) j).trans (s2AutMatC_dual _ _ i j)

private lemma s2DerMatC_mem_derivation {F : Type*} [CommRing F] (h3 : (3 : F) = 0) (a b : F) :
    s2RowLin (s2DerMatC F a b) ∈ TauCeti.derivationLieAlgebra F (S2 F) := by
  have h3D : (3 : DualNumber F) = 0 := by ext <;> simp [dual_fst_three, dual_snd_three, h3]
  exact s2DerMat_mem_of_dualRowMat (s2DerMatC F a b)
    (s2AutC (DualNumber F) h3D (TrivSqZeroExt.inr b) (dualUnit a))
    fun i j ↦ by rw [s2AutC_rowMat]; exact s2AutMatC_dual a b i j

/-- Corollary of Theorem `\label{analuf}`: for an arbitrary field `F`,
`TauCeti.derivationLieAlgebra F (S2 F) ≃ₗ⁅F⁆ aff2LieSubalgebra F`. -/
noncomputable def derivationLieAlgebraS2EquivAff2 (F : Type*) [Field F] :
    TauCeti.derivationLieAlgebra F (S2 F) ≃ₗ⁅F⁆ aff2LieSubalgebra F := by
  by_cases h2 : (2 : F) = 0
  · exact mkDerivationLieEquiv (s2DerMatB F) (fun d ↦ (d (s2Basis F 1)).toFun 1)
      (fun d ↦ (d (s2Basis F 1)).toFun 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (s2DerMatB_eq_of_derivation h2) (s2DerMatB_mem_derivation h2)
      (fun _ _ ↦ rfl) (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatB])
      (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatB])
      (fun a₁ b₁ a₂ b₂ ↦ by simp [Matrix.mul_apply, s2DerMatB]; ring)
      (fun a₁ b₁ a₂ b₂ ↦ by rw [s2RowLin_s2Basis_toFun]; simp [Matrix.mul_apply, s2DerMatB]; ring)
  · by_cases h3 : (3 : F) = 0
    · exact mkDerivationLieEquiv (s2DerMatC F) (fun d ↦ (d (s2Basis F 1)).toFun 1)
        (fun d ↦ (d (s2Basis F 1)).toFun 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun _ _ ↦ rfl) (s2DerMatC_eq_of_derivation h3) (s2DerMatC_mem_derivation h3)
        (fun _ _ ↦ rfl) (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatC])
        (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatC])
        (fun a₁ b₁ a₂ b₂ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_four, s2DerMatC]; ring)
        (fun a₁ b₁ a₂ b₂ ↦ by
          rw [s2RowLin_s2Basis_toFun]
          simp [Matrix.mul_apply, Fin.sum_univ_four, s2DerMatC]; ring)
    · let _ : Invertible (2 : F) := invertibleOfNonzero h2
      let _ : Invertible (3 : F) := invertibleOfNonzero h3
      exact mkDerivationLieEquiv (s2DerMatA F) (fun d ↦ (d (s2Basis F 1)).toFun 1)
        (fun d ↦ -((d (s2Basis F 0)).toFun 2)) (fun _ _ ↦ rfl) (fun _ _ ↦ by simp; ring)
        (fun _ _ ↦ rfl) (fun _ _ ↦ by simp) s2DerMatA_eq_of_derivation
        s2DerMatA_mem_derivation (fun _ _ ↦ rfl)
        (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatA])
        (fun a b ↦ by rw [s2RowLin_s2Basis_toFun]; simp [s2DerMatA])
        (fun a₁ b₁ a₂ b₂ ↦ by simp [Matrix.mul_apply, Fin.sum_univ_four, s2DerMatA]; ring)
        (fun a₁ b₁ a₂ b₂ ↦ by
          rw [s2RowLin_s2Basis_toFun]
          simp [Matrix.mul_apply, Fin.sum_univ_four, s2DerMatA])

end LieEquivSection

end DualNumberLie

end Papers.arxiv_2301_00388
