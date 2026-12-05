module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktor Abramov, Olga Liivapuu, "Transposed
   Poisson superalgebra", arXiv:2311.02604 (v1), https://arxiv.org/abs/2311.02604. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_02604.Defs
public import PaperLib.Algebra.Superalgebra.SuperCDGA
public import PaperLib.Algebra.Superalgebra.Supercommutator
public import TauCeti.RepresentationTheory.SU2.LieAlgebra

import Mathlib.Algebra.MvPolynomial.Derivation

/-!
# `𝔰𝔲₂` Structure Constants, Semi-Free Superderivations, and Yang–Mills Fields

Algebraic infrastructure for the Yang–Mills BRST example in Section 4 of Viktor Abramov and
Olga Liivapuu, *Transposed Poisson superalgebra* (`arXiv:2311.02604v1`), under standard Lean
axioms: `su2Basis`/`su2StructConst` on native `𝔰𝔲₂`, the characteristic-free
`semiFreeSuperderivation` engine, `YangMillsAlgebra`, and iterated derivatives `ymIterPDeriv`.

## Source correspondence
- `main.tex` (`arXiv:2311.02604v1`, lines 244–258).

## Formalization Notes
None in these constructions.
-/

public section

namespace Papers.arxiv_2311_02604

open Superalgebra TauCeti
open scoped TensorProduct ContDiff Manifold Matrix Matrix.Norms.Operator

/-! ### 1. `𝔰𝔲₂` Basis and Structure Constants -/

section SU2Basis

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "𝔰𝔲₂" =>
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (TauCeti.GLSpecialUnitary (Fin 2) ℂ)

/-- Canonical physics basis `t_a = -1/2 • pauliLieAlgebraEquiv e_a` of `𝔰𝔲₂` satisfying
`⁅t_0, t_1⁆ = t_2` and cyclic permutations. -/
noncomputable def su2Basis : Module.Basis (Fin 3) ℝ 𝔰𝔲₂ :=
  (Pi.basisFun ℝ (Fin 3)).map
    (TauCeti.SU2.pauliLieAlgebraEquiv.trans
      (LinearEquiv.smulOfNeZero ℝ 𝔰𝔲₂ (-1 / 2 : ℝ) (by norm_num)))

theorem su2Basis_def : su2Basis = (Pi.basisFun ℝ (Fin 3)).map
    (TauCeti.SU2.pauliLieAlgebraEquiv.trans
      (LinearEquiv.smulOfNeZero ℝ 𝔰𝔲₂ (-1 / 2 : ℝ) (by norm_num))) := by rfl

/-- Action of `su2Basis` on index `a : Fin 3`. -/
@[simp, grind =]
theorem su2Basis_apply (a : Fin 3) :
    su2Basis a = (-1 / 2 : ℝ) • TauCeti.SU2.pauliLieAlgebraEquiv (Pi.single a (1 : ℝ)) := by
  rw [su2Basis_def, Module.Basis.map_apply, LinearEquiv.trans_apply, Pi.basisFun_apply]; rfl

/-- Structure constants `K^c_{ab}` of `𝔰𝔲₂` relative to `su2Basis`. -/
noncomputable def su2StructConst (c a b : Fin 3) : ℝ :=
  (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) c

theorem su2StructConst_def : su2StructConst =
    fun c a b : Fin 3 ↦ (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) c := by rfl

theorem su2StructConst_apply (c a b : Fin 3) :
    su2StructConst c a b = (Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ)) c := by rfl

/-- Lie bracket of basis elements: `⁅t_a, t_b⁆ = ∑ c, K^c_{ab} • t_c`. -/
theorem bracket_su2Basis (a b : Fin 3) :
    ⁅su2Basis a, su2Basis b⁆ = ∑ c : Fin 3, su2StructConst c a b • su2Basis c := by
  have hpi : Pi.single a (1 : ℝ) ⨯₃ Pi.single b (1 : ℝ) =
      ∑ c : Fin 3, su2StructConst c a b • Pi.single c (1 : ℝ) := by
    ext i
    simp [su2StructConst_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [su2Basis_apply, su2Basis_apply, LieModule.lie_smul, smul_lie,
    TauCeti.SU2.lie_pauliLieAlgebraEquiv, map_smul, smul_smul, smul_smul,
    show (-1 / 2 : ℝ) * (-1 / 2 : ℝ) * (-2 : ℝ) = -1 / 2 by norm_num,
    hpi, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, su2Basis_apply, smul_comm]

/-- Antisymmetry of `su2StructConst` in its lower indices. -/
theorem su2StructConst_skew (c a b : Fin 3) : su2StructConst c a b = -su2StructConst c b a := by
  rw [su2StructConst_apply, su2StructConst_apply, ← Pi.neg_apply, cross_anticomm]

@[simp, grind =] theorem su2StructConst_self (c a : Fin 3) : su2StructConst c a a = 0 := by
  simp [su2StructConst_apply, cross_self]

@[simp, grind =] theorem su2StructConst_eq_zero_left (a b : Fin 3) :
    su2StructConst a a b = 0 := by
  fin_cases a <;> fin_cases b <;> simp [su2StructConst_apply, cross_apply]

@[simp, grind =] theorem su2StructConst_eq_zero_right (a b : Fin 3) :
    su2StructConst b a b = 0 := by
  rw [su2StructConst_skew, su2StructConst_eq_zero_left, neg_zero]

/-- Jacobi identity for the `𝔰𝔲₂` structure constants. -/
theorem su2StructConst_jacobi (a b c e : Fin 3) :
    ∑ d : Fin 3,
      (su2StructConst a b d * su2StructConst d c e +
        su2StructConst a c d * su2StructConst d e b +
        su2StructConst a e d * su2StructConst d b c) = 0 := by
  have hjac := lie_jacobi (su2Basis b) (su2Basis c) (su2Basis e)
  have hterm (x y z : Fin 3) : ⁅su2Basis x, ⁅su2Basis y, su2Basis z⁆⁆ =
      ∑ k : Fin 3, (∑ d : Fin 3, su2StructConst k x d * su2StructConst d y z) • su2Basis k := by
    rw [bracket_su2Basis y z, lie_sum]
    simp only [lie_smul, bracket_su2Basis, Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp only [Finset.sum_smul, smul_smul, mul_comm (su2StructConst _ y z)]
  rw [hterm b c e, hterm c e b, hterm e b c] at hjac
  have hcoord := congrArg (fun v ↦ su2Basis.repr v a) hjac
  simp only [map_add, map_zero, map_sum, LinearEquiv.map_smul, Finsupp.add_apply,
    Finsupp.zero_apply, Finsupp.smul_apply, Finset.sum_apply', Module.Basis.repr_self,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hcoord
  rwa [← Finset.sum_add_distrib, ← Finset.sum_add_distrib] at hcoord

@[simp] theorem su2StructConst_012 : su2StructConst 2 0 1 = 1 := by
  simp [su2StructConst_apply, cross_apply]
@[simp] theorem su2StructConst_120 : su2StructConst 0 1 2 = 1 := by
  simp [su2StructConst_apply, cross_apply]
@[simp] theorem su2StructConst_201 : su2StructConst 1 2 0 = 1 := by
  simp [su2StructConst_apply, cross_apply]
@[simp] theorem su2StructConst_102 : su2StructConst 2 1 0 = -1 := by
  rw [su2StructConst_skew, su2StructConst_012]
@[simp] theorem su2StructConst_210 : su2StructConst 0 2 1 = -1 := by
  rw [su2StructConst_skew, su2StructConst_120]
@[simp] theorem su2StructConst_021 : su2StructConst 1 0 2 = -1 := by
  rw [su2StructConst_skew, su2StructConst_201]

end SU2Basis

/-! ### 2. Characteristic-Free `SemiFreeAlgebra` Superderivation Engine -/

section SemiFreeSuperderivations

private structure SemiFreeSplitExt (R B : Type*) [CommRing R] [Ring B] [Algebra R B]
    (τ : B →ₐ[R] B) where
  fst : B
  snd : B

private theorem xext {R B : Type*} [CommRing R] [Ring B] [Algebra R B] {τ : B →ₐ[R] B}
    {x y : SemiFreeSplitExt R B τ} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private instance instRingSemiFreeSplitExt {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (τ : B →ₐ[R] B) : Ring (SemiFreeSplitExt R B τ) where
  zero := ⟨0, 0⟩; one := ⟨1, 0⟩; add a b := ⟨a.fst + b.fst, a.snd + b.snd⟩
  neg a := ⟨-a.fst, -a.snd⟩; sub a b := ⟨a.fst - b.fst, a.snd - b.snd⟩
  nsmul n a := ⟨n • a.fst, n • a.snd⟩; zsmul n a := ⟨n • a.fst, n • a.snd⟩
  natCast n := ⟨n, 0⟩; intCast z := ⟨z, 0⟩
  mul a b := ⟨a.fst * b.fst, a.snd * b.fst + τ a.fst * b.snd⟩
  add_assoc _ _ _ := xext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := xext (zero_add _) (zero_add _); add_zero _ := xext (add_zero _) (add_zero _)
  nsmul_zero _ := xext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := xext (succ_nsmul a.fst n) (succ_nsmul a.snd n)
  zsmul_zero' _ := xext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := xext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := xext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := xext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := xext (add_comm _ _) (add_comm _ _); natCast_zero := xext Nat.cast_zero rfl
  sub_eq_add_neg _ _ := xext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  intCast_ofNat n := xext (Int.cast_natCast n) rfl
  natCast_succ n := xext (Nat.cast_succ n) (add_zero 0).symm
  intCast_negSucc n := xext (Int.cast_negSucc n) neg_zero.symm
  left_distrib a b c := xext (mul_add _ _ _) (by
    change a.snd * (b.fst + c.fst) + τ a.fst * (b.snd + c.snd) =
      (a.snd * b.fst + τ a.fst * b.snd) + (a.snd * c.fst + τ a.fst * c.snd)
    rw [mul_add, mul_add]; abel)
  right_distrib a b c := xext (add_mul _ _ _) (by
    change (a.snd + b.snd) * c.fst + τ (a.fst + b.fst) * c.snd =
      (a.snd * c.fst + τ a.fst * c.snd) + (b.snd * c.fst + τ b.fst * c.snd)
    rw [add_mul, map_add, add_mul]; abel)
  zero_mul a := xext (zero_mul _) (by change 0 * a.fst + τ 0 * a.snd = 0; simp)
  mul_zero a := xext (mul_zero _) (by change a.snd * 0 + τ a.fst * 0 = 0; simp)
  mul_assoc a b c := xext (mul_assoc _ _ _) (by
    change (a.snd * b.fst + τ a.fst * b.snd) * c.fst + τ (a.fst * b.fst) * c.snd =
      a.snd * (b.fst * c.fst) + τ a.fst * (b.snd * c.fst + τ b.fst * c.snd)
    rw [add_mul, map_mul, mul_add, mul_assoc, mul_assoc, mul_assoc, add_assoc])
  one_mul a := xext (one_mul _) (by change 0 * a.fst + τ 1 * a.snd = a.snd; simp)
  mul_one a := xext (mul_one _) (by change a.snd * 1 + τ a.fst * 0 = a.snd; simp)

private instance instSMulSemiFreeSplitExt {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (τ : B →ₐ[R] B) : SMul R (SemiFreeSplitExt R B τ) := ⟨fun r a ↦ ⟨r • a.fst, r • a.snd⟩⟩

private instance instAlgebraSemiFreeSplitExt {R B : Type*} [CommRing R] [Ring B] [Algebra R B]
    (τ : B →ₐ[R] B) : Algebra R (SemiFreeSplitExt R B τ) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R B r, 0⟩
      map_one' := xext (map_one _) rfl, map_zero' := xext (map_zero _) rfl
      map_mul' := fun _ _ ↦ xext (map_mul _ _ _) (by change 0 = 0 * _ + τ _ * 0; simp)
      map_add' := fun _ _ ↦ xext (map_add _ _ _) (add_zero 0).symm }
  commutes' r a := xext (Algebra.commutes r a.fst) (by
    change 0 * a.fst + τ (algebraMap R B r) * a.snd = a.snd * algebraMap R B r + τ a.fst * 0
    rw [zero_mul, zero_add, mul_zero, add_zero, τ.commutes, Algebra.commutes])
  smul_def' r a := xext (Algebra.smul_def r a.fst) (by
    change r • a.snd = 0 * a.fst + τ (algebraMap R B r) * a.snd
    rw [zero_mul, zero_add, τ.commutes, Algebra.smul_def])

private def sseFst {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (τ : B →ₐ[R] B) :
    SemiFreeSplitExt R B τ →ₐ[R] B where
  toFun := SemiFreeSplitExt.fst
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

private def sseSnd {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (τ : B →ₐ[R] B) :
    SemiFreeSplitExt R B τ →ₗ[R] B where
  toFun := SemiFreeSplitExt.snd; map_add' _ _ := rfl; map_smul' _ _ := rfl

section SemiFreeGen

variable {R ι₀ ι₁ : Type*} [CommRing R]

private noncomputable def semiFreeTwist (d : ZMod 2) :
    SemiFreeAlgebra R ι₀ ι₁ →ₐ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  AlgHom.ofLinearMap (parityTwist (semiFreeGrading R ι₀ ι₁) d)
    (parityTwist_one_elem (semiFreeGrading R ι₀ ι₁) d)
    (parityTwist_mul (semiFreeGrading R ι₀ ι₁) d)

private theorem semiFreeTwist_apply_of_mem (d : ZMod 2) {k : ZMod 2}
    {x : SemiFreeAlgebra R ι₀ ι₁} (hx : x ∈ semiFreeGrading R ι₀ ι₁ k) :
    semiFreeTwist (R := R) (ι₀ := ι₀) (ι₁ := ι₁) d x = koszulSign d k • x := by
  change parityTwist (semiFreeGrading R ι₀ ι₁) d x = koszulSign d k • x
  rw [parityTwist_apply_of_mem _ d hx, koszulSign_comm]

private noncomputable def semiFreeSplitF₀ (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁) :
    MvPolynomial ι₀ R →ₐ[R] SemiFreeSplitExt R (SemiFreeAlgebra R ι₀ ι₁) (semiFreeTwist d) :=
  let B := SemiFreeAlgebra R ι₀ ι₁
  let D₀ : Derivation R (MvPolynomial ι₀ R) B := MvPolynomial.mkDerivation R f₀
  { toFun := fun p ↦ ⟨semiFreeEvenIncl R ι₀ ι₁ p, D₀ p⟩
    map_one' := xext (map_one _) D₀.map_one_eq_zero, map_zero' := xext (map_zero _) (map_zero _)
    map_add' := fun _ _ ↦ xext (map_add _ _ _) (map_add _ _ _)
    commutes' := fun r ↦ xext (AlgHom.commutes _ r) (D₀.map_algebraMap r)
    map_mul' := fun p q ↦ xext (map_mul _ _ _) (by
      have hτp : semiFreeTwist d (semiFreeEvenIncl R ι₀ ι₁ p) = semiFreeEvenIncl R ι₀ ι₁ p := by
        rw [semiFreeTwist_apply_of_mem d (semiFreeEvenIncl_mem_zero R ι₀ ι₁ p),
          koszulSign_zero_right, one_smul]
      have hsmul (r : MvPolynomial ι₀ R) (x : B) : r • x = semiFreeEvenIncl R ι₀ ι₁ r * x := by
        rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, semiFreeEvenIncl_apply]
      have hcomm := commute_of_mem_zero (semiFreeEvenIncl_mem_zero R ι₀ ι₁ q) (D₀ p)
      change D₀ (p * q) = D₀ p * semiFreeEvenIncl R ι₀ ι₁ q +
        semiFreeTwist d (semiFreeEvenIncl R ι₀ ι₁ p) * D₀ q
      rw [D₀.leibniz p q, hτp, hsmul p, hsmul q, hcomm.eq, add_comm]) }

private theorem semiFreeSplitF₀_X (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁) (i : ι₀) :
    semiFreeSplitF₀ d f₀ (MvPolynomial.X i) = ⟨evenGen i, f₀ i⟩ :=
  xext rfl (MvPolynomial.mkDerivation_X R f₀ i)

private noncomputable def semiFreeSplitF₁ (d : ZMod 2) (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) :
    ExteriorAlgebra R (ι₁ →₀ R) →ₐ[R]
      SemiFreeSplitExt R (SemiFreeAlgebra R ι₀ ι₁) (semiFreeTwist d) :=
  let B := SemiFreeAlgebra R ι₀ ι₁
  let L₁_snd := Finsupp.lsum R (fun j ↦ LinearMap.toSpanSingleton R B (f₁ j))
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun m ↦ ⟨(1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m, L₁_snd m⟩
       map_add' := fun _ _ ↦ xext (by dsimp; rw [map_add, TensorProduct.tmul_add]; rfl)
         (map_add L₁_snd _ _)
       map_smul' := fun _ _ ↦ xext (by dsimp; rw [map_smul, TensorProduct.tmul_smul]; rfl)
         (map_smul L₁_snd _ _) }, fun m ↦ by
      let w : B := (1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m
      have hw : w ∈ semiFreeGrading R ι₀ ι₁ 1 :=
        tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m)
      have hz : L₁_snd m ∈ semiFreeGrading R ι₀ ι₁ (1 + d) :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hf₁ j)
      refine xext (by change w * w = 0; rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        ExteriorAlgebra.ι_sq_zero, TensorProduct.tmul_zero]) ?_
      change L₁_snd m * w + semiFreeTwist d w * L₁_snd m = 0
      rw [semiFreeTwist_apply_of_mem d hw, IsSuperCommutative.mul_comm_koszul hz hw,
        koszulSign_add_left, koszulSign_one_one, smul_mul_assoc]
      rcases Int.units_eq_one_or (koszulSign d 1) with h | h <;> simp [h]⟩

private noncomputable def semiFreeSplitExtHom (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁)
    (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁) (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) :
    SemiFreeAlgebra R ι₀ ι₁ →ₐ[R]
      SemiFreeSplitExt R (SemiFreeAlgebra R ι₀ ι₁) (semiFreeTwist d) :=
  Algebra.TensorProduct.lift (semiFreeSplitF₀ d f₀) (semiFreeSplitF₁ d f₁ hf₁) fun p w ↦ by
    have hgen (i : ι₀) (m : ι₁ →₀ R) : Commute (semiFreeSplitF₀ d f₀ (MvPolynomial.X i))
        (semiFreeSplitF₁ d f₁ hf₁ (ExteriorAlgebra.ι R m)) := by
      rw [semiFreeSplitF₀_X, semiFreeSplitF₁, ExteriorAlgebra.lift_ι_apply]
      let w₁ : SemiFreeAlgebra R ι₀ ι₁ := (1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m
      let z₁ := Finsupp.lsum R (fun j ↦ LinearMap.toSpanSingleton R _ (f₁ j)) m
      have hw₁ : w₁ ∈ semiFreeGrading R ι₀ ι₁ 1 :=
        tmul_mem_semiFreeGrading R ι₀ ι₁ 1 (CliffordAlgebra.ι_mem_evenOdd_one _ m)
      have hev : evenGen (R := R) (ι₁ := ι₁) i ∈ semiFreeGrading R ι₀ ι₁ 0 := evenGen_mem_zero i
      refine xext (commute_of_mem_zero hev w₁).eq ?_
      change f₀ i * w₁ + semiFreeTwist d (evenGen i) * z₁ =
        z₁ * evenGen i + semiFreeTwist d w₁ * f₀ i
      rw [semiFreeTwist_apply_of_mem d hev, koszulSign_zero_right, one_smul,
        (commute_of_mem_zero hev z₁).symm.eq, semiFreeTwist_apply_of_mem d hw₁,
        add_comm (evenGen i * z₁), IsSuperCommutative.mul_comm_koszul (hf₀ i) hw₁, smul_mul_assoc]
    have hp (i : ι₀) :
        Commute (semiFreeSplitF₀ d f₀ (MvPolynomial.X i)) (semiFreeSplitF₁ d f₁ hf₁ w) := by
      induction w using CliffordAlgebra.left_induction with
      | algebraMap _ => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
      | add _ _ hx hy => rw [map_add]; exact hx.add_right hy
      | ι_mul _ m ih => rw [map_mul]; exact (hgen i m).mul_right ih
    induction p using MvPolynomial.induction_on with
    | C _ => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
             exact Algebra.commute_algebraMap_left _ _
    | add _ _ hp₁ hp₂ => rw [map_add]; exact hp₁.add_left hp₂
    | mul_X _ i ih => rw [map_mul]; exact ih.mul_left (hp i)

/-- Characteristic-free constructor for graded `R`-linear superderivations of parity `d : ZMod 2`
on `SemiFreeAlgebra R ι₀ ι₁` with prescribed values `f₀` on `evenGen` and `f₁` on `oddGen`. -/
noncomputable def semiFreeSuperderivation (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁)
    (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁) (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) :
    SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  (sseSnd (semiFreeTwist d)).comp (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁).toLinearMap

/-- Value of `semiFreeSuperderivation` on an even generator `evenGen i`. -/
@[simp, grind =]
theorem semiFreeSuperderivation_evenGen (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁)
    (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁) (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) (i : ι₀) :
    semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ (evenGen i) = f₀ i := by
  change (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁ (evenGen i)).snd = f₀ i
  rw [evenGen_def, semiFreeSplitExtHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
    semiFreeSplitF₀_X]

/-- Value of `semiFreeSuperderivation` on an odd generator `oddGen j`. -/
@[simp, grind =]
theorem semiFreeSuperderivation_oddGen (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁)
    (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁) (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) (j : ι₁) :
    semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ (oddGen j) = f₁ j := by
  change (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁ (oddGen j)).snd = f₁ j
  rw [oddGen_def, semiFreeSplitExtHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
    semiFreeSplitF₁, ExteriorAlgebra.lift_ι_apply]
  simp

private theorem semiFreeSplitExtHom_eq (d : ZMod 2) (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁)
    (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁) (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) (x : SemiFreeAlgebra R ι₀ ι₁) :
    semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁ x = ⟨x, semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ x⟩ := by
  have hfst : (sseFst (semiFreeTwist d)).comp (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁) =
      AlgHom.id R (SemiFreeAlgebra R ι₀ ι₁) :=
    semiFree_algHom_ext
      (fun i ↦ by
        change (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁ (evenGen i)).fst = evenGen i
        rw [evenGen_def, semiFreeSplitExtHom, Algebra.TensorProduct.lift_tmul, map_one, mul_one,
          semiFreeSplitF₀_X, ← evenGen_def])
      (fun j ↦ by
        change (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁ (oddGen j)).fst = oddGen j
        rw [oddGen_def, semiFreeSplitExtHom, Algebra.TensorProduct.lift_tmul, map_one, one_mul,
          semiFreeSplitF₁, ExteriorAlgebra.lift_ι_apply]
        rfl)
  exact xext (AlgHom.congr_fun hfst x) rfl

private theorem semiFreeAlgebra_subalgebra_eq_top (S : Subalgebra R (SemiFreeAlgebra R ι₀ ι₁))
    (h0 : ∀ i : ι₀, evenGen i ∈ S) (h1 : ∀ j : ι₁, oddGen j ∈ S) : S = ⊤ := by
  have hev (p : MvPolynomial ι₀ R) : semiFreeEvenIncl R ι₀ ι₁ p ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C r => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact algebraMap_mem S r
    | add _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X _ i ih => rw [map_mul, semiFreeEvenIncl_X]; exact mul_mem ih (h0 i)
  have hm (m : ι₁ →₀ R) :
      ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m : SemiFreeAlgebra R ι₀ ι₁) ∈ S := by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => rw [map_add, TensorProduct.tmul_add]; exact add_mem h₁ h₂
    | single j r =>
      rw [show Finsupp.single j r = r • Finsupp.single j (1 : R) by simp, map_smul,
        TensorProduct.tmul_smul]; exact S.smul_mem (h1 j) r
  have hodd (w : ExteriorAlgebra R (ι₁ →₀ R)) :
      ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w : SemiFreeAlgebra R ι₀ ι₁) ∈ S := by
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul]; exact S.smul_mem S.one_mem r
    | add _ _ hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | ι_mul w' m ih =>
      rw [show (1 : MvPolynomial ι₀ R) ⊗ₜ[R] (ExteriorAlgebra.ι R m * w') =
          ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] ExteriorAlgebra.ι R m) *
            ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w') by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]]
      exact mul_mem (hm m) ih
  suffices ∀ x, x ∈ S from eq_top_iff.mpr fun x _ ↦ this x
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul p w =>
    rw [show p ⊗ₜ[R] w = semiFreeEvenIncl R ι₀ ι₁ p * ((1 : MvPolynomial ι₀ R) ⊗ₜ[R] w) by
      rw [semiFreeEvenIncl_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]]
    exact mul_mem (hev p) (hodd w)
  | add _ _ hx hy => exact add_mem hx hy

private lemma semiFreeSuperderivation_leibniz (d : ZMod 2)
    (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁) (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁)
    (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d))
    {i : ZMod 2} {a : SemiFreeAlgebra R ι₀ ι₁} (ha : a ∈ semiFreeGrading R ι₀ ι₁ i)
    (b : SemiFreeAlgebra R ι₀ ι₁) :
    semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ (a * b) =
      semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ a * b +
        koszulSign d i • (a * semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ b) := by
  have hm := congrArg SemiFreeSplitExt.snd (map_mul (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁) a b)
  rw [semiFreeSplitExtHom_eq _ _ _ _ _ (a * b), semiFreeSplitExtHom_eq _ _ _ _ _ a,
    semiFreeSplitExtHom_eq _ _ _ _ _ b] at hm
  change semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ (a * b) =
    semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ a * b +
      semiFreeTwist d a * semiFreeSuperderivation d f₀ f₁ hf₀ hf₁ b at hm
  rw [hm, semiFreeTwist_apply_of_mem d ha, smul_mul_assoc]

/-- `semiFreeSuperderivation` is a graded superderivation of parity `d : ZMod 2`. -/
theorem isSuperderivation_semiFreeSuperderivation (d : ZMod 2)
    (f₀ : ι₀ → SemiFreeAlgebra R ι₀ ι₁) (f₁ : ι₁ → SemiFreeAlgebra R ι₀ ι₁)
    (hf₀ : ∀ i, f₀ i ∈ semiFreeGrading R ι₀ ι₁ d)
    (hf₁ : ∀ j, f₁ j ∈ semiFreeGrading R ι₀ ι₁ (1 + d)) :
    IsSuperderivation (semiFreeGrading R ι₀ ι₁) d (semiFreeSuperderivation d f₀ f₁ hf₀ hf₁) := by
  let D := semiFreeSuperderivation d f₀ f₁ hf₀ hf₁
  have hleib ⦃i : ZMod 2⦄ ⦃a : SemiFreeAlgebra R ι₀ ι₁⦄
      (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) (b : SemiFreeAlgebra R ι₀ ι₁) :
      D (a * b) = D a * b + koszulSign d i • (a * D b) :=
    semiFreeSuperderivation_leibniz d f₀ f₁ hf₀ hf₁ ha b
  have halg (r : R) : D (algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r) = 0 := by
    have hr := congrArg SemiFreeSplitExt.snd
      (AlgHom.commutes (semiFreeSplitExtHom d f₀ f₁ hf₀ hf₁) r)
    rwa [semiFreeSplitExtHom_eq] at hr
  have hterm {i j : ZMod 2} {a b : SemiFreeAlgebra R ι₀ ι₁}
      (ha : a ∈ semiFreeGrading R ι₀ ι₁ i) (hb : b ∈ semiFreeGrading R ι₀ ι₁ j)
      (hda : D a ∈ semiFreeGrading R ι₀ ι₁ (i + d))
      (hdb : D b ∈ semiFreeGrading R ι₀ ι₁ (j + d)) :
      D (a * b) ∈ semiFreeGrading R ι₀ ι₁ ((i + j) + d) := by
    rw [hleib ha b]
    refine add_mem (by rw [add_right_comm]; exact SetLike.mul_mem_graded hda hb) ?_
    have h2 : a * D b ∈ semiFreeGrading R ι₀ ι₁ ((i + j) + d) := by
      rw [add_assoc]; exact SetLike.mul_mem_graded ha hdb
    rcases Int.units_eq_one_or (koszulSign d i) with h | h
    · rw [h, one_smul]; exact h2
    · rw [h, Units.neg_smul, one_smul]; exact Submodule.neg_mem _ h2
  let S : Subalgebra R (SemiFreeAlgebra R ι₀ ι₁) :=
    { carrier := { x | D (proj (semiFreeGrading R ι₀ ι₁) 0 x) ∈ semiFreeGrading R ι₀ ι₁ d ∧
        D (proj (semiFreeGrading R ι₀ ι₁) 1 x) ∈ semiFreeGrading R ι₀ ι₁ (1 + d) }
      algebraMap_mem' := fun r ↦ by
        change D (proj (semiFreeGrading R ι₀ ι₁) 0 (algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r)) ∈
            semiFreeGrading R ι₀ ι₁ d ∧
          D (proj (semiFreeGrading R ι₀ ι₁) 1 (algebraMap R (SemiFreeAlgebra R ι₀ ι₁) r)) ∈
            semiFreeGrading R ι₀ ι₁ (1 + d)
        rw [proj_of_mem_same (semiFreeGrading R ι₀ ι₁) (SetLike.algebraMap_mem_graded _ r),
          proj_of_mem_ne (semiFreeGrading R ι₀ ι₁) (SetLike.algebraMap_mem_graded _ r)
            (by decide),
          halg r, map_zero]
        exact ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun {x y} hx hy ↦ by
        dsimp at hx hy ⊢; rw [map_add, map_add, map_add, map_add]
        exact ⟨add_mem hx.1 hy.1, add_mem hx.2 hy.2⟩
      mul_mem' := fun {x y} hx hy ↦ by
        dsimp at hx hy ⊢
        let x₀ := proj (semiFreeGrading R ι₀ ι₁) 0 x
        let x₁ := proj (semiFreeGrading R ι₀ ι₁) 1 x
        let y₀ := proj (semiFreeGrading R ι₀ ι₁) 0 y
        let y₁ := proj (semiFreeGrading R ι₀ ι₁) 1 y
        have hx0 := proj_mem (semiFreeGrading R ι₀ ι₁) 0 x
        have hx1 := proj_mem (semiFreeGrading R ι₀ ι₁) 1 x
        have hy0 := proj_mem (semiFreeGrading R ι₀ ι₁) 0 y
        have hy1 := proj_mem (semiFreeGrading R ι₀ ι₁) 1 y
        have h0 : x₀ * y₀ + x₁ * y₁ ∈ semiFreeGrading R ι₀ ι₁ 0 :=
          add_mem (by simpa only [add_zero] using SetLike.mul_mem_graded hx0 hy0)
            (odd_mul_odd_mem_zero hx1 hy1)
        have h1 : x₀ * y₁ + x₁ * y₀ ∈ semiFreeGrading R ι₀ ι₁ 1 :=
          add_mem (by simpa only [zero_add] using SetLike.mul_mem_graded hx0 hy1)
            (by simpa only [add_zero] using SetLike.mul_mem_graded hx1 hy0)
        have hd : x * y = (x₀ * y₀ + x₁ * y₁) + (x₀ * y₁ + x₁ * y₀) := by
          conv_lhs =>
            rw [← proj_zero_add_proj_one (semiFreeGrading R ι₀ ι₁) x,
              ← proj_zero_add_proj_one (semiFreeGrading R ι₀ ι₁) y]
          simp only [add_mul, mul_add]; abel
        have hp0 : proj (semiFreeGrading R ι₀ ι₁) 0 (x * y) = x₀ * y₀ + x₁ * y₁ := by
          rw [hd, map_add, proj_of_mem_same (semiFreeGrading R ι₀ ι₁) h0,
            proj_of_mem_ne (semiFreeGrading R ι₀ ι₁) h1 (by decide), add_zero]
        have hp1 : proj (semiFreeGrading R ι₀ ι₁) 1 (x * y) = x₀ * y₁ + x₁ * y₀ := by
          rw [hd, map_add, proj_of_mem_ne (semiFreeGrading R ι₀ ι₁) h0 (by decide),
            proj_of_mem_same (semiFreeGrading R ι₀ ι₁) h1, zero_add]
        rw [hp0, hp1, map_add, map_add]
        have hx0d : D x₀ ∈ semiFreeGrading R ι₀ ι₁ (0 + d) := by rw [zero_add]; exact hx.1
        have hy0d : D y₀ ∈ semiFreeGrading R ι₀ ι₁ (0 + d) := by rw [zero_add]; exact hy.1
        have h00 : D (x₀ * y₀) ∈ semiFreeGrading R ι₀ ι₁ d := by
          have := hterm hx0 hy0 hx0d hy0d; rwa [zero_add, zero_add] at this
        have h11 : D (x₁ * y₁) ∈ semiFreeGrading R ι₀ ι₁ d := by
          have := hterm hx1 hy1 hx.2 hy.2
          rwa [show (1 : ZMod 2) + 1 = 0 by decide, zero_add] at this
        have h01 : D (x₀ * y₁) ∈ semiFreeGrading R ι₀ ι₁ (1 + d) := by
          have := hterm hx0 hy1 hx0d hy.2; rwa [zero_add] at this
        have h10 : D (x₁ * y₀) ∈ semiFreeGrading R ι₀ ι₁ (1 + d) := by
          have := hterm hx1 hy0 hx.2 hy0d; rwa [add_zero] at this
        exact ⟨add_mem h00 h11, add_mem h01 h10⟩ }
  have htop : S = ⊤ := semiFreeAlgebra_subalgebra_eq_top S
    (fun i ↦ by
      change D (proj (semiFreeGrading R ι₀ ι₁) 0 (evenGen i)) ∈ semiFreeGrading R ι₀ ι₁ d ∧
        D (proj (semiFreeGrading R ι₀ ι₁) 1 (evenGen i)) ∈ semiFreeGrading R ι₀ ι₁ (1 + d)
      rw [proj_of_mem_same (semiFreeGrading R ι₀ ι₁) (evenGen_mem_zero i),
        proj_of_mem_ne (semiFreeGrading R ι₀ ι₁) (evenGen_mem_zero i) (by decide), map_zero,
        semiFreeSuperderivation_evenGen]
      exact ⟨hf₀ i, zero_mem _⟩)
    (fun j ↦ by
      change D (proj (semiFreeGrading R ι₀ ι₁) 0 (oddGen j)) ∈ semiFreeGrading R ι₀ ι₁ d ∧
        D (proj (semiFreeGrading R ι₀ ι₁) 1 (oddGen j)) ∈ semiFreeGrading R ι₀ ι₁ (1 + d)
      rw [proj_of_mem_ne (semiFreeGrading R ι₀ ι₁) (oddGen_mem_one j) (by decide),
        proj_of_mem_same (semiFreeGrading R ι₀ ι₁) (oddGen_mem_one j), map_zero,
        semiFreeSuperderivation_oddGen]
      exact ⟨zero_mem _, hf₁ j⟩)
  refine isSuperderivation_iff.mpr ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun k x hx ↦ ?_,
    fun _ _ ha b ↦ hleib ha b⟩
  have hxS : x ∈ S := htop ▸ trivial
  rcases eq_zero_or_eq_one k with rfl | rfl
  · rw [zero_add, ← proj_of_mem_same (semiFreeGrading R ι₀ ι₁) hx]; exact hxS.1
  · rw [← proj_of_mem_same (semiFreeGrading R ι₀ ι₁) hx]; exact hxS.2

/-- Two parity-`d` superderivations on `SemiFreeAlgebra R ι₀ ι₁` agreeing on all generators are
equal. -/
theorem semiFreeSuperderivation_ext {d : ZMod 2}
    {D₁ D₂ : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₁ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d D₁)
    (hD₂ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d D₂)
    (h0 : ∀ i : ι₀, D₁ (evenGen i) = D₂ (evenGen i))
    (h1 : ∀ j : ι₁, D₁ (oddGen j) = D₂ (oddGen j)) : D₁ = D₂ := by
  let B := SemiFreeAlgebra R ι₀ ι₁; let ℬ := semiFreeGrading R ι₀ ι₁; let D := D₁ - D₂
  have hD : IsSuperderivation ℬ d D := hD₁.sub hD₂
  have hproj (x : B) (hx : D x = 0) (k : ZMod 2) : D (proj ℬ k x) = 0 := by
    have hsum : D (proj ℬ 0 x) + D (proj ℬ 1 x) = 0 := by
      rw [← map_add, proj_zero_add_proj_one, hx]
    have hm0 := hD.map_mem (proj_mem ℬ 0 x); have hm1 := hD.map_mem (proj_mem ℬ 1 x)
    have hne : (0 : ZMod 2) + d ≠ 1 + d := fun h ↦ absurd (add_right_cancel h) (by decide)
    rcases eq_zero_or_eq_one k with rfl | rfl
    · have h0' := congrArg (proj ℬ (0 + d)) hsum
      rwa [map_add, map_zero, proj_of_mem_same ℬ hm0, proj_of_mem_ne ℬ hm1 hne.symm,
        add_zero] at h0'
    · have h1' := congrArg (proj ℬ (1 + d)) hsum
      rwa [map_add, map_zero, proj_of_mem_ne ℬ hm0 hne, proj_of_mem_same ℬ hm1, zero_add] at h1'
  let S : Subalgebra R B :=
    { carrier := { x : B | D x = 0 }
      algebraMap_mem' := hD.map_algebraMap
      add_mem' := fun {x y} hx hy ↦ by dsimp at hx hy ⊢; rw [map_add, hx, hy, add_zero]
      mul_mem' := fun {x y} hx hy ↦ by
        dsimp at hx hy ⊢
        rw [← proj_zero_add_proj_one ℬ x, add_mul, map_add, hD.leibniz (proj_mem ℬ 0 x) y,
          hD.leibniz (proj_mem ℬ 1 x) y, hproj x hx 0, hproj x hx 1, hy]; simp }
  have htop : S = ⊤ := semiFreeAlgebra_subalgebra_eq_top S
    (fun i ↦ by change D (evenGen i) = 0; simp [D, h0 i])
    (fun j ↦ by change D (oddGen j) = 0; simp [D, h1 j])
  rw [← sub_eq_zero]
  exact LinearMap.ext fun x ↦ (htop ▸ trivial : x ∈ S)

end SemiFreeGen

/-- The square `D ∘ₗ D` of an odd (`parity 1`) superderivation is an even superderivation. -/
theorem isEvenSuperderivation_comp_self_of_odd {R A : Type*} [CommRing R] [Ring A] [Module R A]
    {𝒜 : ZMod 2 → Submodule R A} [DirectSum.Decomposition 𝒜]
    {D : A →ₗ[R] A} (hD : IsSuperderivation 𝒜 1 D) : IsEvenSuperderivation 𝒜 (D ∘ₗ D) := by
  refine isEvenSuperderivation_iff_isSuperderivation_zero.mpr <|
    isSuperderivation_iff.mpr ⟨?_, fun k a ha b ↦ ?_⟩
  · rw [show (0 : ZMod 2) = 1 + 1 by decide]; exact hD.isHomogeneous.comp hD.isHomogeneous
  · simp only [LinearMap.comp_apply, koszulSign_zero_left, one_smul]
    rw [hD.leibniz ha b, map_add, LinearMap.map_smul_of_tower, hD.leibniz (hD.map_mem ha) b,
      hD.leibniz ha (D b), smul_add, smul_smul, koszulSign_mul_self, one_smul, add_assoc]
    rcases eq_zero_or_eq_one k with rfl | rfl <;> simp [show (1 : ZMod 2) + 1 = 0 by decide]

/-- An odd superderivation on `SemiFreeAlgebra R ι₀ ι₁` whose square vanishes on generators
satisfies `D ∘ₗ D = 0`. -/
theorem semiFreeSuperderivation_odd_sq_eq_zero {R ι₀ ι₁ : Type*} [CommRing R]
    {D : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 1 D)
    (h0 : ∀ i : ι₀, D (D (evenGen i)) = 0) (h1 : ∀ j : ι₁, D (D (oddGen j)) = 0) :
    D ∘ₗ D = 0 :=
  semiFreeSuperderivation_ext (isEvenSuperderivation_iff_isSuperderivation_zero.mp
    (isEvenSuperderivation_comp_self_of_odd hD)) (isSuperderivation_zero _ 0) h0 h1

/-- Two superderivations on `SemiFreeAlgebra R ι₀ ι₁` have vanishing endomorphism supercommutator
if their supercommutator vanishes on all generators. -/
theorem semiFreeSuperderivation_supercommutator_eq_zero {R ι₀ ι₁ : Type*} [CommRing R]
    {d₁ d₂ : ZMod 2} {D₁ D₂ : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₁ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d₁ D₁)
    (hD₂ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d₂ D₂)
    (h0 : ∀ i : ι₀, supercommutator d₁ d₂ D₁ D₂ (evenGen i) = 0)
    (h1 : ∀ j : ι₁, supercommutator d₁ d₂ D₁ D₂ (oddGen j) = 0) :
    supercommutator d₁ d₂ D₁ D₂ = 0 :=
  semiFreeSuperderivation_ext (hD₁.supercommutator hD₂) (isSuperderivation_zero _ (d₁ + d₂)) h0 h1

private theorem semiFreeSuperderivation_comm_zero {R ι₀ ι₁ : Type*} [CommRing R] {d : ZMod 2}
    {D₀ D : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₀ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 0 D₀)
    (hD : IsSuperderivation (semiFreeGrading R ι₀ ι₁) d D)
    (h0 : ∀ i : ι₀, D₀ (D (evenGen i)) = D (D₀ (evenGen i)))
    (h1 : ∀ j : ι₁, D₀ (D (oddGen j)) = D (D₀ (oddGen j))) : D₀ ∘ₗ D = D ∘ₗ D₀ :=
  LinearMap.ext fun x ↦ by
    simpa [sub_eq_zero] using LinearMap.congr_fun
      (semiFreeSuperderivation_supercommutator_eq_zero hD₀ hD
        (fun i ↦ by simp [h0 i]) (fun j ↦ by simp [h1 j])) x

/-- Two even superderivations on `SemiFreeAlgebra R ι₀ ι₁` commute if they commute on
generators. -/
theorem semiFreeSuperderivation_comm_zero_zero {R ι₀ ι₁ : Type*} [CommRing R]
    {D₁ D₂ : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₁ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 0 D₁)
    (hD₂ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 0 D₂)
    (h0 : ∀ i : ι₀, D₁ (D₂ (evenGen i)) = D₂ (D₁ (evenGen i)))
    (h1 : ∀ j : ι₁, D₁ (D₂ (oddGen j)) = D₂ (D₁ (oddGen j))) : D₁ ∘ₗ D₂ = D₂ ∘ₗ D₁ :=
  semiFreeSuperderivation_comm_zero hD₁ hD₂ h0 h1

/-- An even and an odd superderivation on `SemiFreeAlgebra R ι₀ ι₁` commute if they commute on
generators. -/
theorem semiFreeSuperderivation_comm_zero_one {R ι₀ ι₁ : Type*} [CommRing R]
    {D₀ D₁ : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁}
    (hD₀ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 0 D₀)
    (hD₁ : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 1 D₁)
    (h0 : ∀ i : ι₀, D₀ (D₁ (evenGen i)) = D₁ (D₀ (evenGen i)))
    (h1 : ∀ j : ι₁, D₀ (D₁ (oddGen j)) = D₁ (D₀ (oddGen j))) : D₀ ∘ₗ D₁ = D₁ ∘ₗ D₀ :=
  semiFreeSuperderivation_comm_zero hD₀ hD₁ h0 h1

/-- Over a nontrivial commutative ring `R`, every even generator `evenGen i` is nonzero. -/
theorem evenGen_ne_zero {R ι₀ ι₁ : Type*} [CommRing R] [Nontrivial R] (i : ι₀) :
    (evenGen (R := R) (ι₁ := ι₁) i) ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero i <| by
  have h' := congrArg (semiFreeBodyProj R ι₀ ι₁) h; rwa [semiFreeBodyProj_evenGen, map_zero] at h'

private noncomputable def oddGenProjDeriv {R ι₀ ι₁ : Type*} [CommRing R] [DecidableEq ι₁]
    (j : ι₁) : SemiFreeAlgebra R ι₀ ι₁ →ₗ[R] SemiFreeAlgebra R ι₀ ι₁ :=
  semiFreeSuperderivation 1 (fun _ ↦ 0) (fun k ↦ if k = j then 1 else 0) (fun _ ↦ zero_mem _)
    fun k ↦ by
      split_ifs <;> [exact SetLike.one_mem_graded (semiFreeGrading R ι₀ ι₁); exact zero_mem _]

/-- Over a nontrivial commutative ring `R`, every odd generator `oddGen j` is nonzero. -/
theorem oddGen_ne_zero {R ι₀ ι₁ : Type*} [CommRing R] [Nontrivial R] (j : ι₁) :
    (oddGen (R := R) (ι₀ := ι₀) j) ≠ 0 := fun h ↦ by
  classical
  have h1 : oddGenProjDeriv (R := R) (ι₀ := ι₀) j (oddGen j) = 1 := by simp [oddGenProjDeriv]
  rw [h, map_zero] at h1; exact zero_ne_one h1

/-- Over a nontrivial commutative ring `R`, distinct odd generators have nonzero product. -/
theorem oddGen_mul_oddGen_ne_zero {R ι₀ ι₁ : Type*} [CommRing R] [Nontrivial R]
    {j₁ j₂ : ι₁} (hne : j₁ ≠ j₂) : (oddGen (R := R) (ι₀ := ι₀) j₁) * (oddGen j₂) ≠ 0 := fun h ↦ by
  classical
  let D := oddGenProjDeriv (R := R) (ι₀ := ι₀) j₁
  have hD : IsSuperderivation (semiFreeGrading R ι₀ ι₁) 1 D :=
    isSuperderivation_semiFreeSuperderivation 1 _ _ _ _
  have hmul : D (oddGen j₁ * oddGen j₂) = oddGen j₂ := by
    rw [hD.leibniz (oddGen_mem_one j₁) (oddGen j₂)]; simp [D, oddGenProjDeriv, hne.symm]
  rw [h, map_zero] at hmul; exact oddGen_ne_zero j₂ hmul.symm

end SemiFreeSuperderivations

/-! ### 3. Yang–Mills Field Superalgebra and Spacetime Partial Derivatives -/

section YangMillsAlgebra

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "𝔰𝔲₂" =>
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (TauCeti.GLSpecialUnitary (Fin 2) ℂ)

/-- Even jet-space generator labels for `SU(2)` Yang–Mills fields (`∂^α A^a_μ`, `∂^α b^a`). -/
inductive YMEvenGen : Type
  | gauge (a : Fin 3) (μ : Fin 4) (α : Fin 4 → ℕ)
  | aux (a : Fin 3) (α : Fin 4 → ℕ)
  deriving DecidableEq

/-- Odd jet-space generator labels (`∂^α c^a`, `∂^α \bar c^a`, constant Grassmann `ξ_idx`). -/
inductive YMOddGen (γ : Type*) : Type _
  | ghost (a : Fin 3) (α : Fin 4 → ℕ)
  | antighost (a : Fin 3) (α : Fin 4 → ℕ)
  | grassmann (idx : γ)
  deriving DecidableEq

/-- Commutative superalgebra of `SU(2)` Yang–Mills fields, their spacetime partial derivatives,
and spacetime-independent Grassmann parameters indexed by `γ`. -/
abbrev YangMillsAlgebra (γ : Type*) : Type _ := SemiFreeAlgebra ℝ YMEvenGen (YMOddGen γ)

/-- Canonical `ZMod 2`-superalgebra grading on `YangMillsAlgebra γ`. -/
noncomputable abbrev ymGrading (γ : Type*) : ZMod 2 → Submodule ℝ (YangMillsAlgebra γ) :=
  semiFreeGrading ℝ YMEvenGen (YMOddGen γ)

section YMGenerators

variable {γ : Type*}

/-- Multi-index gauge field generator `∂^α A^a_μ`. -/
noncomputable def ymGaugeDeriv (a : Fin 3) (μ : Fin 4) (α : Fin 4 → ℕ) : YangMillsAlgebra γ :=
  evenGen (.gauge a μ α)
theorem ymGaugeDeriv_def (a : Fin 3) (μ : Fin 4) (α : Fin 4 → ℕ) :
    ymGaugeDeriv (γ := γ) a μ α = evenGen (.gauge a μ α) := by rfl
theorem ymGaugeDeriv_mem_zero (a : Fin 3) (μ : Fin 4) (α : Fin 4 → ℕ) :
    ymGaugeDeriv (γ := γ) a μ α ∈ ymGrading γ 0 := evenGen_mem_zero _

/-- Basic gauge field generator `A^a_μ`. -/
noncomputable def ymGauge (a : Fin 3) (μ : Fin 4) : YangMillsAlgebra γ := ymGaugeDeriv a μ 0
theorem ymGauge_def (a : Fin 3) (μ : Fin 4) :
    ymGauge (γ := γ) a μ = ymGaugeDeriv a μ 0 := by rfl
theorem ymGauge_mem_zero (a : Fin 3) (μ : Fin 4) :
    ymGauge (γ := γ) a μ ∈ ymGrading γ 0 := evenGen_mem_zero _

/-- Multi-index auxiliary field generator `∂^α b^a`. -/
noncomputable def ymAuxDeriv (a : Fin 3) (α : Fin 4 → ℕ) : YangMillsAlgebra γ :=
  evenGen (.aux a α)
theorem ymAuxDeriv_def (a : Fin 3) (α : Fin 4 → ℕ) :
    ymAuxDeriv (γ := γ) a α = evenGen (.aux a α) := by rfl
theorem ymAuxDeriv_mem_zero (a : Fin 3) (α : Fin 4 → ℕ) :
    ymAuxDeriv (γ := γ) a α ∈ ymGrading γ 0 := evenGen_mem_zero _

/-- Basic auxiliary field generator `b^a`. -/
noncomputable def ymAux (a : Fin 3) : YangMillsAlgebra γ := ymAuxDeriv a 0
theorem ymAux_def (a : Fin 3) : ymAux (γ := γ) a = ymAuxDeriv a 0 := by rfl
theorem ymAux_mem_zero (a : Fin 3) : ymAux (γ := γ) a ∈ ymGrading γ 0 := evenGen_mem_zero _

/-- Multi-index ghost field generator `∂^α c^a`. -/
noncomputable def ymGhostDeriv (a : Fin 3) (α : Fin 4 → ℕ) : YangMillsAlgebra γ :=
  oddGen (.ghost a α)
theorem ymGhostDeriv_def (a : Fin 3) (α : Fin 4 → ℕ) :
    ymGhostDeriv (γ := γ) a α = oddGen (.ghost a α) := by rfl
theorem ymGhostDeriv_mem_one (a : Fin 3) (α : Fin 4 → ℕ) :
    ymGhostDeriv (γ := γ) a α ∈ ymGrading γ 1 := oddGen_mem_one _
@[simp, grind =] theorem ymGhostDeriv_sq (a : Fin 3) (α : Fin 4 → ℕ) :
    ymGhostDeriv (γ := γ) a α ^ 2 = 0 := oddGen_sq _

/-- Basic ghost field generator `c^a`. -/
noncomputable def ymGhost (a : Fin 3) : YangMillsAlgebra γ := ymGhostDeriv a 0
theorem ymGhost_def (a : Fin 3) : ymGhost (γ := γ) a = ymGhostDeriv a 0 := by rfl
theorem ymGhost_mem_one (a : Fin 3) : ymGhost (γ := γ) a ∈ ymGrading γ 1 := oddGen_mem_one _
@[simp, grind =] theorem ymGhost_sq (a : Fin 3) : ymGhost (γ := γ) a ^ 2 = 0 := oddGen_sq _

/-- Multi-index antighost field generator `∂^α \bar c^a`. -/
noncomputable def ymAntighostDeriv (a : Fin 3) (α : Fin 4 → ℕ) : YangMillsAlgebra γ :=
  oddGen (.antighost a α)
theorem ymAntighostDeriv_def (a : Fin 3) (α : Fin 4 → ℕ) :
    ymAntighostDeriv (γ := γ) a α = oddGen (.antighost a α) := by rfl
theorem ymAntighostDeriv_mem_one (a : Fin 3) (α : Fin 4 → ℕ) :
    ymAntighostDeriv (γ := γ) a α ∈ ymGrading γ 1 := oddGen_mem_one _
@[simp, grind =] theorem ymAntighostDeriv_sq (a : Fin 3) (α : Fin 4 → ℕ) :
    ymAntighostDeriv (γ := γ) a α ^ 2 = 0 := oddGen_sq _

/-- Basic antighost field generator `\bar c^a`. -/
noncomputable def ymAntighost (a : Fin 3) : YangMillsAlgebra γ := ymAntighostDeriv a 0
theorem ymAntighost_def (a : Fin 3) : ymAntighost (γ := γ) a = ymAntighostDeriv a 0 := by rfl
theorem ymAntighost_mem_one (a : Fin 3) :
    ymAntighost (γ := γ) a ∈ ymGrading γ 1 := oddGen_mem_one _
@[simp, grind =] theorem ymAntighost_sq (a : Fin 3) :
    ymAntighost (γ := γ) a ^ 2 = 0 := oddGen_sq _

/-- Spacetime-independent Grassmann generator `ξ_idx`. -/
noncomputable def ymGrassmann (idx : γ) : YangMillsAlgebra γ := oddGen (.grassmann idx)
theorem ymGrassmann_def (idx : γ) : ymGrassmann idx = oddGen (.grassmann idx) := by rfl
theorem ymGrassmann_mem_one (idx : γ) : ymGrassmann idx ∈ ymGrading γ 1 := oddGen_mem_one _
@[simp, grind =] theorem ymGrassmann_sq (idx : γ) : ymGrassmann idx ^ 2 = 0 := oddGen_sq _

/-- The `𝔰𝔲₂`-valued Yang–Mills gauge field `A_μ = ∑ a, t_a ⊗ A^a_μ`. -/
noncomputable def ymGaugeLie (μ : Fin 4) : 𝔰𝔲₂ ⊗[ℝ] YangMillsAlgebra γ :=
  ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymGauge (γ := γ) a μ
theorem ymGaugeLie_def (μ : Fin 4) :
    ymGaugeLie (γ := γ) μ = ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymGauge a μ := by rfl

/-- The `𝔰𝔲₂`-valued ghost field `c = ∑ a, t_a ⊗ c^a`. -/
noncomputable def ymGhostLie : 𝔰𝔲₂ ⊗[ℝ] YangMillsAlgebra γ :=
  ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymGhost (γ := γ) a
theorem ymGhostLie_def : ymGhostLie (γ := γ) = ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymGhost a := by rfl

/-- The `𝔰𝔲₂`-valued antighost field `\bar c = ∑ a, t_a ⊗ \bar c^a`. -/
noncomputable def ymAntighostLie : 𝔰𝔲₂ ⊗[ℝ] YangMillsAlgebra γ :=
  ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymAntighost (γ := γ) a
theorem ymAntighostLie_def :
    ymAntighostLie (γ := γ) = ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymAntighost a := by rfl

/-- The `𝔰𝔲₂`-valued auxiliary field `b = ∑ a, t_a ⊗ b^a`. -/
noncomputable def ymAuxLie : 𝔰𝔲₂ ⊗[ℝ] YangMillsAlgebra γ :=
  ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymAux (γ := γ) a
theorem ymAuxLie_def : ymAuxLie (γ := γ) = ∑ a : Fin 3, su2Basis a ⊗ₜ[ℝ] ymAux a := by rfl

/-- Spacetime partial derivative `∂_μ` on `YangMillsAlgebra γ`, shifting jet multi-indices by
`Pi.single μ 1` and annihilating constant Grassmann parameters. -/
noncomputable def ymPDeriv (μ : Fin 4) : YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ :=
  semiFreeSuperderivation 0
    (fun | .gauge a ν α => ymGaugeDeriv a ν (α + Pi.single μ 1)
         | .aux a α => ymAuxDeriv a (α + Pi.single μ 1))
    (fun | .ghost a α => ymGhostDeriv a (α + Pi.single μ 1)
         | .antighost a α => ymAntighostDeriv a (α + Pi.single μ 1)
         | .grassmann _ => 0)
    (fun | .gauge _ _ _ => ymGaugeDeriv_mem_zero _ _ _ | .aux _ _ => ymAuxDeriv_mem_zero _ _)
    (fun g ↦ by rw [add_zero]; cases g <;> simp [ymGhostDeriv_mem_one, ymAntighostDeriv_mem_one])

/-- `ymPDeriv μ` is an even (`parity 0`) superderivation of `YangMillsAlgebra γ`. -/
theorem isSuperderivation_ymPDeriv (μ : Fin 4) :
    IsSuperderivation (ymGrading γ) 0 (ymPDeriv (γ := γ) μ) :=
  isSuperderivation_semiFreeSuperderivation 0 _ _ _ _

/-- `ymPDeriv μ` is an `IsEvenSuperderivation` of `YangMillsAlgebra γ`. -/
theorem isEvenSuperderivation_ymPDeriv (μ : Fin 4) :
    IsEvenSuperderivation (ymGrading γ) (ymPDeriv (γ := γ) μ) :=
  isEvenSuperderivation_iff_isSuperderivation_zero.mpr (isSuperderivation_ymPDeriv μ)

@[simp, grind =]
theorem ymPDeriv_ymGaugeDeriv (μ : Fin 4) (a : Fin 3) (ν : Fin 4) (α : Fin 4 → ℕ) :
    ymPDeriv (γ := γ) μ (ymGaugeDeriv a ν α) = ymGaugeDeriv a ν (α + Pi.single μ 1) := by
  rw [ymPDeriv, ymGaugeDeriv_def, semiFreeSuperderivation_evenGen]
@[simp, grind =] theorem ymPDeriv_ymGauge (μ : Fin 4) (a : Fin 3) (ν : Fin 4) :
    ymPDeriv (γ := γ) μ (ymGauge a ν) = ymGaugeDeriv a ν (Pi.single μ 1) := by
  rw [ymGauge_def, ymPDeriv_ymGaugeDeriv, zero_add]
@[simp, grind =] theorem ymPDeriv_ymAuxDeriv (μ : Fin 4) (a : Fin 3) (α : Fin 4 → ℕ) :
    ymPDeriv (γ := γ) μ (ymAuxDeriv a α) = ymAuxDeriv a (α + Pi.single μ 1) := by
  rw [ymPDeriv, ymAuxDeriv_def, semiFreeSuperderivation_evenGen]
@[simp, grind =] theorem ymPDeriv_ymAux (μ : Fin 4) (a : Fin 3) :
    ymPDeriv (γ := γ) μ (ymAux a) = ymAuxDeriv a (Pi.single μ 1) := by
  rw [ymAux_def, ymPDeriv_ymAuxDeriv, zero_add]
@[simp, grind =] theorem ymPDeriv_ymGhostDeriv (μ : Fin 4) (a : Fin 3) (α : Fin 4 → ℕ) :
    ymPDeriv (γ := γ) μ (ymGhostDeriv a α) = ymGhostDeriv a (α + Pi.single μ 1) := by
  rw [ymPDeriv, ymGhostDeriv_def, semiFreeSuperderivation_oddGen]
@[simp, grind =] theorem ymPDeriv_ymGhost (μ : Fin 4) (a : Fin 3) :
    ymPDeriv (γ := γ) μ (ymGhost a) = ymGhostDeriv a (Pi.single μ 1) := by
  rw [ymGhost_def, ymPDeriv_ymGhostDeriv, zero_add]
@[simp, grind =] theorem ymPDeriv_ymAntighostDeriv (μ : Fin 4) (a : Fin 3) (α : Fin 4 → ℕ) :
    ymPDeriv (γ := γ) μ (ymAntighostDeriv a α) = ymAntighostDeriv a (α + Pi.single μ 1) := by
  rw [ymPDeriv, ymAntighostDeriv_def, semiFreeSuperderivation_oddGen]
@[simp, grind =] theorem ymPDeriv_ymAntighost (μ : Fin 4) (a : Fin 3) :
    ymPDeriv (γ := γ) μ (ymAntighost a) = ymAntighostDeriv a (Pi.single μ 1) := by
  rw [ymAntighost_def, ymPDeriv_ymAntighostDeriv, zero_add]
@[simp, grind =] theorem ymPDeriv_ymGrassmann (μ : Fin 4) (idx : γ) :
    ymPDeriv (γ := γ) μ (ymGrassmann idx) = 0 := by
  rw [ymPDeriv, ymGrassmann_def, semiFreeSuperderivation_oddGen]

/-- Spacetime partial derivatives commute on `YangMillsAlgebra γ`. -/
theorem ymPDeriv_comm (μ ν : Fin 4) :
    ymPDeriv (γ := γ) μ ∘ₗ ymPDeriv ν = ymPDeriv ν ∘ₗ ymPDeriv μ := by
  refine semiFreeSuperderivation_comm_zero_zero (isSuperderivation_ymPDeriv μ)
    (isSuperderivation_ymPDeriv ν) ?_ ?_
  · rintro (⟨a, ρ, α⟩ | ⟨a, α⟩) <;> [rw [← ymGaugeDeriv_def]; rw [← ymAuxDeriv_def]] <;>
      simp [add_right_comm]
  · rintro (⟨a, α⟩ | ⟨a, α⟩ | ⟨idx⟩)
    · rw [← ymGhostDeriv_def]; simp [add_right_comm]
    · rw [← ymAntighostDeriv_def]; simp [add_right_comm]
    · rw [← ymGrassmann_def]; simp

/-- Iterated spacetime partial derivative
`∂^α = ∂_0^{α 0} ∘ ∂_1^{α 1} ∘ ∂_2^{α 2} ∘ ∂_3^{α 3}`. -/
noncomputable def ymIterPDeriv (α : Fin 4 → ℕ) : YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ :=
  (ymPDeriv 0 ^ α 0) ∘ₗ (ymPDeriv 1 ^ α 1) ∘ₗ (ymPDeriv 2 ^ α 2) ∘ₗ (ymPDeriv 3 ^ α 3)

theorem ymIterPDeriv_def (α : Fin 4 → ℕ) : ymIterPDeriv (γ := γ) α =
    (ymPDeriv 0 ^ α 0) ∘ₗ (ymPDeriv 1 ^ α 1) ∘ₗ (ymPDeriv 2 ^ α 2) ∘ₗ (ymPDeriv 3 ^ α 3) := by rfl

@[simp, grind =] theorem ymIterPDeriv_zero : ymIterPDeriv (γ := γ) 0 = LinearMap.id := by
  rw [ymIterPDeriv_def]
  change (ymPDeriv 0 ^ 0) * (ymPDeriv 1 ^ 0) * (ymPDeriv 2 ^ 0) * (ymPDeriv 3 ^ 0) = 1; simp

/-- `ymIterPDeriv` commutes with every single partial derivative `ymPDeriv μ`. -/
theorem ymIterPDeriv_comm_ymPDeriv (α : Fin 4 → ℕ) (μ : Fin 4) :
    ymIterPDeriv (γ := γ) α ∘ₗ ymPDeriv μ = ymPDeriv μ ∘ₗ ymIterPDeriv α := by
  have hc (a b : Fin 4) : Commute (ymPDeriv (γ := γ) a ^ α a) (ymPDeriv b) :=
    (show Commute (ymPDeriv (γ := γ) a) (ymPDeriv b) from ymPDeriv_comm a b).pow_left _
  rw [ymIterPDeriv_def]
  exact ((((hc 0 μ).mul_left (hc 1 μ)).mul_left (hc 2 μ)).mul_left (hc 3 μ)).eq

/-- Multi-index recurrence `∂^{α + e_μ} = ∂_μ ∘ ∂^α`. -/
theorem ymIterPDeriv_add_single (μ : Fin 4) (α : Fin 4 → ℕ) :
    ymIterPDeriv (γ := γ) (α + Pi.single μ 1) = ymPDeriv μ ∘ₗ ymIterPDeriv α := by
  have hc (a b : Fin 4) : Commute (ymPDeriv (γ := γ) a ^ α a) (ymPDeriv b) :=
    (show Commute (ymPDeriv (γ := γ) a) (ymPDeriv b) from ymPDeriv_comm a b).pow_left _
  have hs {i j : Fin 4} (h : i ≠ j) : (α + (Pi.single j 1 : Fin 4 → ℕ)) i = α i := by
    rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]
  have he (j : Fin 4) : (α + (Pi.single j 1 : Fin 4 → ℕ)) j = α j + 1 := by
    rw [Pi.add_apply, Pi.single_eq_same]
  have hcm (f g : YangMillsAlgebra γ →ₗ[ℝ] YangMillsAlgebra γ) : f ∘ₗ g = f * g := rfl
  rw [ymIterPDeriv_def, ymIterPDeriv_def]; simp only [hcm]
  rcases (by omega : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3) with rfl | rfl | rfl | rfl
  · rw [he, hs (by decide), hs (by decide), hs (by decide), pow_succ']
    simp only [mul_assoc]
  · rw [he, hs (by decide), hs (by decide), hs (by decide), pow_succ']
    simp only [← mul_assoc]; rw [(hc 0 1).eq]
  · rw [he, hs (by decide), hs (by decide), hs (by decide), pow_succ']
    have h2 : ymPDeriv (γ := γ) 0 ^ α 0 * ymPDeriv 1 ^ α 1 * ymPDeriv 2 =
        ymPDeriv 2 * (ymPDeriv 0 ^ α 0 * ymPDeriv 1 ^ α 1) := ((hc 0 2).mul_left (hc 1 2)).eq
    simp only [← mul_assoc]; rw [h2]; simp only [← mul_assoc]
  · rw [he, hs (by decide), hs (by decide), hs (by decide), pow_succ']
    have h3 : ymPDeriv (γ := γ) 0 ^ α 0 * ymPDeriv 1 ^ α 1 * ymPDeriv 2 ^ α 2 * ymPDeriv 3 =
        ymPDeriv 3 * (ymPDeriv 0 ^ α 0 * ymPDeriv 1 ^ α 1 * ymPDeriv 2 ^ α 2) :=
      (((hc 0 3).mul_left (hc 1 3)).mul_left (hc 2 3)).eq
    simp only [← mul_assoc]; rw [h3]; simp only [← mul_assoc]

/-- `ymIterPDeriv α` preserves `ZMod 2`-parity in `YangMillsAlgebra γ`. -/
theorem ymIterPDeriv_mem (α : Fin 4 → ℕ) {k : ZMod 2} {x : YangMillsAlgebra γ}
    (hx : x ∈ ymGrading γ k) : ymIterPDeriv α x ∈ ymGrading γ k := by
  have hpow (μ : Fin 4) (n : ℕ) {y : YangMillsAlgebra γ} (hy : y ∈ ymGrading γ k) :
      (ymPDeriv (γ := γ) μ ^ n) y ∈ ymGrading γ k :=
    Nat.rec (by simpa using hy) (fun _ ih ↦ by
      rw [pow_succ', mul_apply_eq_comp]; exact (isEvenSuperderivation_ymPDeriv μ).map_mem ih) n
  rw [ymIterPDeriv_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact hpow 0 _ (hpow 1 _ (hpow 2 _ (hpow 3 _ hx)))

private theorem ymIterPDeriv_gen (f : (Fin 4 → ℕ) → YangMillsAlgebra γ)
    (hstep : ∀ ν β, ymPDeriv (γ := γ) ν (f β) = f (β + Pi.single ν 1)) (α : Fin 4 → ℕ) :
    ymIterPDeriv (γ := γ) α (f 0) = f α := by
  have hs (ν : Fin 4) (n : ℕ) (β : Fin 4 → ℕ) :
      (ymPDeriv (γ := γ) ν ^ n) (f β) = f (β + n • Pi.single ν 1) :=
    Nat.rec (by simp) (fun _ ih ↦ by
      rw [pow_succ', mul_apply_eq_comp, ih, hstep, succ_nsmul, add_assoc]) n
  have hα : 0 + α 3 • Pi.single 3 1 + α 2 • Pi.single 2 1 + α 1 • Pi.single 1 1 +
      α 0 • Pi.single 0 1 = α := by ext i; fin_cases i <;> simp
  rw [ymIterPDeriv_def, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    hs 3, hs 2, hs 1, hs 0, hα]

@[simp, grind =] theorem ymIterPDeriv_ymGauge (α : Fin 4 → ℕ) (a : Fin 3) (μ : Fin 4) :
    ymIterPDeriv (γ := γ) α (ymGauge a μ) = ymGaugeDeriv a μ α := by
  rw [ymGauge_def]
  exact ymIterPDeriv_gen (ymGaugeDeriv a μ) (fun _ _ ↦ ymPDeriv_ymGaugeDeriv _ _ _ _) α
@[simp, grind =] theorem ymIterPDeriv_ymAux (α : Fin 4 → ℕ) (a : Fin 3) :
    ymIterPDeriv (γ := γ) α (ymAux a) = ymAuxDeriv a α := by
  rw [ymAux_def]; exact ymIterPDeriv_gen (ymAuxDeriv a) (fun _ _ ↦ ymPDeriv_ymAuxDeriv _ _ _) α
@[simp, grind =] theorem ymIterPDeriv_ymGhost (α : Fin 4 → ℕ) (a : Fin 3) :
    ymIterPDeriv (γ := γ) α (ymGhost a) = ymGhostDeriv a α := by
  rw [ymGhost_def]
  exact ymIterPDeriv_gen (ymGhostDeriv a) (fun _ _ ↦ ymPDeriv_ymGhostDeriv _ _ _) α
@[simp, grind =] theorem ymIterPDeriv_ymAntighost (α : Fin 4 → ℕ) (a : Fin 3) :
    ymIterPDeriv (γ := γ) α (ymAntighost a) = ymAntighostDeriv a α := by
  rw [ymAntighost_def]
  exact ymIterPDeriv_gen (ymAntighostDeriv a) (fun _ _ ↦ ymPDeriv_ymAntighostDeriv _ _ _) α

/-- Any nontrivial iterated spacetime partial derivative annihilates constant Grassmann
parameters. -/
theorem ymIterPDeriv_ymGrassmann {α : Fin 4 → ℕ} (hα : α ≠ 0) (idx : γ) :
    ymIterPDeriv (γ := γ) α (ymGrassmann idx) = 0 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.mp hα
  let β : Fin 4 → ℕ := Function.update α μ (α μ - 1)
  have hαeq : α = β + Pi.single μ 1 := by
    ext ν; by_cases hν : ν = μ <;> simp [β, hν, Nat.sub_add_cancel (Nat.pos_of_ne_zero hμ)]
  rw [hαeq, ymIterPDeriv_add_single, LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← ymIterPDeriv_comm_ymPDeriv, LinearMap.comp_apply, ymPDeriv_ymGrassmann, map_zero]

end YMGenerators

end YangMillsAlgebra

end Papers.arxiv_2311_02604
