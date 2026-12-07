module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794,
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.RealExponential
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_19794.GeneralLinearAlgebra
public import Papers.arxiv_2305_19794.NonSquareGL
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases

/-!
# Homomorphisms from gl(m × n, F) and GL(m × n, ℝ) to Classical Matrix Algebras and Groups

Formalizes the final part of Section 9.4 (`\label{t9.14}`, equations `(9.130)`–`(9.160)`,
compiled `DKSTP-2.tex` lines 2697–2738) of Daizhan Cheng, *From DK-STP to Non-square General
Linear Algebras and General Linear Groups*, `arXiv:2305.19794v2`, under standard Lean axioms.

## Main declarations

* `NonSquareLieAlgebra.toSqRestrictLieHom`,
  `NonSquareLieAlgebra.toSqRestrictLieHom_surjective_of_le`,
  `NonSquareLieAlgebra.toSqRestrictLieHom_injective_of_ge`,
  `NonSquareLieAlgebra.not_surjective_toSqRestrictLieHom_of_lt`,
  `NonSquareLieAlgebra.not_injective_toSqRestrictLieHom_of_lt`,
  `NonSquareLieAlgebra.isEmpty_lieEquiv_matrix_of_ne`: Lie algebra homomorphism
  `\gl(m \times n, R) \to \gl(m, R)` (`\label{t9.14}`(i), `(9.130)`–`(9.140)`).
* `NonSquareGL.toGLHom`, `NonSquareGL.toGLPosHom`, `NonSquareGL.toGLContinuousHom`,
  `NonSquareGL.toGLHom_Exp_eq_expGL`, `NonSquareGL.range_toGLHom_eq_glPos_of_le`,
  `NonSquareGL.toGLHom_injective_of_ge`, `NonSquareGL.equivGLPos`: Lie group homomorphism
  `\mathrm{GL}(m \times n, \mathbb{R}) \to \mathrm{GL}^+(m, \mathbb{R})` inside
  `\mathrm{GL}(m, \mathbb{R})` and repaired square-case isomorphism onto
  `\mathrm{GL}^+(n, \mathbb{R})` (`\label{t9.14}`(ii)).
* `glPos_lt_top`, `reflectDiag_notMem_range_expGL`, `glPos_one_ssubset_gl_one_witness`,
  `exists_notMem_range_Exp_of_le`, `isEmpty_homeomorph_GL`, `isEmpty_mulEquiv_GL_one_one`,
  `isEmpty_diffeomorph_square_of_ne`, `gammaMatrix_two_four_row36_erratum`: erratum disproofs for
  `(9.150)`, non-isomorphism with disconnected `\mathrm{GL}(m, \mathbb{R})`, and Appendix-2(iii).
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix
open scoped ContDiff Manifold Topology

/-! ### 1. Lie algebra homomorphism to `gl(m, R)` (`t9.14`(i), `(9.130)`–`(9.140)`) -/

section LieAlgToSquare
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Theorem `\label{t9.14}`(i) (`(9.130)`–`(9.140)`): Lie algebra homomorphism
`\varphi : \gl(m \times n, R) \to \gl(m, R)`, `A \mapsto \Pi_A = A \Psi_{n\times m}`. -/
def NonSquareLieAlgebra.toSqRestrictLieHom (m n : ℕ) (R : Type*) [CommRing R] :
    NonSquareLieAlgebra m n R →ₗ⁅R⁆ Matrix (Fin m) (Fin m) R where
  toFun A := sqRestrict A.toMatrix
  map_add' _ _ := sqRestrict_add _ _
  map_smul' _ _ := sqRestrict_smul _ _
  map_lie' {A B} := by
    change sqRestrict (dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix) =
      sqRestrict A.toMatrix * sqRestrict B.toMatrix -
        sqRestrict B.toMatrix * sqRestrict A.toMatrix
    rw [sqRestrict_sub, sqRestrict_dkStp, sqRestrict_dkStp]

@[simp, grind =] theorem NonSquareLieAlgebra.toSqRestrictLieHom_apply (m n : ℕ) (R : Type*)
    [CommRing R] (A : NonSquareLieAlgebra m n R) :
    NonSquareLieAlgebra.toSqRestrictLieHom m n R A = sqRestrict A.toMatrix := by rfl

theorem NonSquareLieAlgebra.toSqRestrictLieHom_eq_equivSquareMatrix {n : ℕ} [NeZero n]
    (R : Type*) [CommRing R] :
    NonSquareLieAlgebra.toSqRestrictLieHom n n R =
      (NonSquareLieAlgebra.equivSquareMatrix (R := R) (n := n)).toLieHom := by
  ext A i j; simp

theorem NonSquareLieAlgebra.toSqRestrictLieHom_surjective_of_le {m n : ℕ} (hmn : m ≤ n)
    (F : Type*) [Field F] [CharZero F] :
    Function.Surjective (NonSquareLieAlgebra.toSqRestrictLieHom m n F) := by
  intro M
  by_cases hm0 : m = 0
  · subst hm0
    refine ⟨0, ?_⟩; ext i; exact Fin.elim0 i
  have : NeZero m := ⟨hm0⟩
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_le (F := F) hmn
  let R : Matrix (Fin m) (Fin n) F :=
    ((u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ) : Matrix (Fin m) (Fin m) F) * bridgeLeft m n F
  refine ⟨⟨M * R⟩, ?_⟩
  have hR : R * bridgeLeft n m F = 1 := by
    rw [show R = _ from rfl, Matrix.mul_assoc, ← hu, u.inv_mul]
  rw [NonSquareLieAlgebra.toSqRestrictLieHom_apply, sqRestrict_def, Matrix.mul_assoc, hR,
    Matrix.mul_one]

theorem NonSquareLieAlgebra.toSqRestrictLieHom_injective_of_ge {m n : ℕ} (hnm : n ≤ m)
    (F : Type*) [Field F] [CharZero F] :
    Function.Injective (NonSquareLieAlgebra.toSqRestrictLieHom m n F) := by
  intro A B hAB
  by_cases hn0 : n = 0
  · subst hn0
    apply NonSquareLieAlgebra.ext; ext i j; exact Fin.elim0 j
  have : NeZero n := ⟨hn0⟩
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  obtain ⟨v, hv⟩ := isUnit_bridgeLeft_mul_self_of_ge (F := F) hnm
  have hdiff : sqRestrict (A.toMatrix - B.toMatrix) = 0 := by
    rw [sqRestrict_sub, sub_eq_zero]; exact hAB
  have hmul : (A.toMatrix - B.toMatrix) * (v : Matrix (Fin n) (Fin n) F) = 0 := by
    rw [hv, ← Matrix.mul_assoc, ← sqRestrict_def, hdiff, Matrix.zero_mul]
  have hzero :=
    congrArg (· * ((v⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) : Matrix (Fin n) (Fin n) F)) hmul
  rw [Matrix.mul_assoc, v.mul_inv, Matrix.mul_one, Matrix.zero_mul, sub_eq_zero] at hzero
  exact NonSquareLieAlgebra.ext hzero

theorem NonSquareLieAlgebra.not_surjective_toSqRestrictLieHom_of_lt {m n : ℕ} (hnm : n < m)
    (F : Type*) [Field F] :
    ¬ Function.Surjective (NonSquareLieAlgebra.toSqRestrictLieHom m n F) := by
  intro hsurj
  have hle : Module.finrank F (Matrix (Fin m) (Fin m) F) ≤
      Module.finrank F (NonSquareLieAlgebra m n F) := by
    have hr := (NonSquareLieAlgebra.toSqRestrictLieHom m n F :
      NonSquareLieAlgebra m n F →ₗ[F] Matrix (Fin m) (Fin m) F).finrank_range_le
    rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hr
  rw [NonSquareLieAlgebra.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at hle
  have hlt : m * n < m * m := Nat.mul_lt_mul_of_pos_left hnm (by omega)
  omega

theorem NonSquareLieAlgebra.not_injective_toSqRestrictLieHom_of_lt {m n : ℕ} (hmn : m < n)
    (hm : 1 ≤ m) (F : Type*) [Field F] :
    ¬ Function.Injective (NonSquareLieAlgebra.toSqRestrictLieHom m n F) := by
  intro hinj
  have hle := LinearMap.finrank_le_finrank_of_injective (f :=
    (NonSquareLieAlgebra.toSqRestrictLieHom m n F :
      NonSquareLieAlgebra m n F →ₗ[F] Matrix (Fin m) (Fin m) F)) hinj
  rw [NonSquareLieAlgebra.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at hle
  have hlt : m * m < m * n := Nat.mul_lt_mul_of_pos_left hmn hm
  omega

/-- Non-isomorphism clarification for `(9.140)`: when `m ≠ n` and `1 ≤ m`, no Lie algebra
isomorphism exists between `\gl(m \times n, F)` and `\gl(m, F)` over any field `F` (`\simeq`
in `(9.140)` denotes a homomorphism, not an isomorphism). -/
theorem NonSquareLieAlgebra.isEmpty_lieEquiv_matrix_of_ne {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≠ n)
    (F : Type*) [Field F] :
    IsEmpty (NonSquareLieAlgebra m n F ≃ₗ⁅F⁆ Matrix (Fin m) (Fin m) F) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := e.toLinearEquiv.finrank_eq
  rw [NonSquareLieAlgebra.finrank_eq, Module.finrank_matrix, Fintype.card_fin,
    Module.finrank_self, mul_one] at hdim
  have heq : m * n = m * m := hdim
  exact hmn (Nat.eq_of_mul_eq_mul_left hm heq).symm

end LieAlgToSquare

/-! ### 2. Lie group homomorphism to `GL(m, ℝ)` (`t9.14`(ii), `(9.150)`–`(9.160)` + errata) -/

section LieGroupToSquare

/-- Theorem `\label{t9.14}`(ii): canonical group homomorphism
`\varphi : \mathrm{GL}(m \times n, \mathbb{R}) \to* \mathrm{GL}(m, \mathbb{R})`,
`I_{m\times n} + A \mapsto I_m + \Pi_A`. -/
noncomputable def NonSquareGL.toGLHom {m n : ℕ} :
    NonSquareGL m n →* Matrix.GeneralLinearGroup (Fin m) ℝ where
  toFun g := Matrix.GeneralLinearGroup.mkOfDetNeZero (1 + sqRestrict g.coordMatrix) g.det_pos.ne'
  map_one' := by
    ext i j
    change (1 + sqRestrict (0 : Matrix (Fin m) (Fin n) ℝ)) i j =
      (1 : Matrix (Fin m) (Fin m) ℝ) i j
    simp [sqRestrict_zero]
  map_mul' g h := by
    ext i j
    change (1 + sqRestrict (circleMul g.coordMatrix h.coordMatrix)) i j =
      ((1 + sqRestrict g.coordMatrix) * (1 + sqRestrict h.coordMatrix)) i j
    rw [one_add_sqRestrict_circleMul]

@[simp, grind =] theorem NonSquareGL.coe_toGLHom {m n : ℕ} (g : NonSquareGL m n) :
    (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ) = 1 + sqRestrict g.coordMatrix := by rfl

/-- Lift of `NonSquareGL.toGLHom` into the positive-determinant subgroup `Matrix.GLPos`. -/
noncomputable def NonSquareGL.toGLPosHom {m n : ℕ} :
    NonSquareGL m n →* Matrix.GLPos (Fin m) ℝ where
  toFun g := ⟨NonSquareGL.toGLHom g, g.det_pos⟩
  map_one' := Subtype.ext (NonSquareGL.toGLHom.map_one)
  map_mul' g h := Subtype.ext (NonSquareGL.toGLHom.map_mul g h)

private noncomputable def sqRestrictCLM (m n : ℕ) :
    (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin m → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A i j ↦ sqRestrict (Matrix.of A) i j
      map_add' := fun X Y ↦ by
        ext i j
        have h : Matrix.of (X + Y) = Matrix.of X + Matrix.of Y := rfl
        rw [Pi.add_apply, Pi.add_apply, h, sqRestrict_add, Matrix.add_apply]
      map_smul' := fun c X ↦ by
        ext i j
        have h : Matrix.of (c • X) = c • Matrix.of X := rfl
        rw [RingHom.id_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, h, sqRestrict_smul,
          Matrix.smul_apply, smul_eq_mul] }

theorem NonSquareGL.continuous_toGLHom (m n : ℕ) :
    Continuous (NonSquareGL.toGLHom (m := m) (n := n)) := by
  let L := sqRestrictCLM m n
  have hval : Continuous fun g : NonSquareGL m n ↦
      (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ) := by
    refine continuous_matrix fun i j ↦ ?_
    have hfun : (fun g : NonSquareGL m n ↦
        (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ) i j) =
        fun g : NonSquareGL m n ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j + L g.coord i j := by
      ext g
      have hmat : Matrix.of g.coord = g.coordMatrix :=
        Matrix.ext fun r c ↦ NonSquareGL.coord_apply g r c
      rw [NonSquareGL.coe_toGLHom, Matrix.add_apply]
      change _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j + sqRestrict (Matrix.of g.coord) i j
      rw [hmat]
    rw [hfun]
    have hLij : Continuous fun z : Fin m → Fin n → ℝ ↦ L z i j :=
      (continuous_apply j).comp ((continuous_apply i).comp L.continuous)
    exact continuous_const.add (hLij.comp (NonSquareGL.isOpenEmbedding_coord m n).continuous)
  have hinv : Continuous (fun g : NonSquareGL m n ↦ g⁻¹) :=
    (contMDiff_inv (I := 𝓘(ℝ, Fin m → Fin n → ℝ)) (G := NonSquareGL m n) (n := ∞)).continuous
  have hval_inv : Continuous fun g : NonSquareGL m n ↦
      (((NonSquareGL.toGLHom g)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
        Matrix (Fin m) (Fin m) ℝ) := by
    have hfun_inv : (fun g : NonSquareGL m n ↦
        (((NonSquareGL.toGLHom g)⁻¹ : Matrix.GeneralLinearGroup (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ)) =
        (fun g : NonSquareGL m n ↦
          (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ)) ∘ fun g ↦ g⁻¹ := by
      funext g
      rw [Function.comp_apply, ← map_inv]
    rw [hfun_inv]
    exact hval.comp hinv
  exact Units.continuous_iff.mpr ⟨hval, hval_inv⟩

/-- Continuous group homomorphism
`\mathrm{GL}(m \times n, \mathbb{R}) \toₜ* \mathrm{GL}(m, \mathbb{R})`. -/
noncomputable def NonSquareGL.toGLContinuousHom (m n : ℕ) :
    ContinuousMonoidHom (NonSquareGL m n) (Matrix.GeneralLinearGroup (Fin m) ℝ) where
  __ := NonSquareGL.toGLHom
  continuous_toFun := NonSquareGL.continuous_toGLHom m n

theorem NonSquareGL.contMDiff_coe_toGLHom (m n : ℕ) :
    ContMDiff 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ) ∞
      (fun g : NonSquareGL m n ↦
        fun i j ↦ (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ) i j) := by
  let L := sqRestrictCLM m n
  have hfun : (fun g : NonSquareGL m n ↦
      fun i j ↦ (NonSquareGL.toGLHom g : Matrix (Fin m) (Fin m) ℝ) i j) =
      (fun z ↦ (fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j) + L z) ∘
        NonSquareGL.coord := by
    ext g i j
    have hmat : Matrix.of g.coord = g.coordMatrix :=
      Matrix.ext fun r c ↦ NonSquareGL.coord_apply g r c
    rw [Function.comp_apply, NonSquareGL.coe_toGLHom, Matrix.add_apply, Pi.add_apply]
    change _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j + sqRestrict (Matrix.of g.coord) i j
    rw [hmat]
  rw [hfun]
  exact (contDiff_const.add L.contDiff).contMDiff.comp (NonSquareGL.contMDiff_coord m n)

/-- Matrix exponential valued in the general linear group `GL(ι, 𝕂)`. -/
noncomputable def Matrix.expGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕂 : Type*} [NormedCommRing 𝕂] [NormedAlgebra ℚ 𝕂] [CompleteSpace 𝕂]
    (A : Matrix ι ι 𝕂) : Matrix.GeneralLinearGroup ι 𝕂 :=
  { val := NormedSpace.exp A
    inv := NormedSpace.exp (-A)
    val_inv := by
      rw [← Matrix.exp_add_of_commute A (-A) (Commute.refl A).neg_right, add_neg_cancel,
        NormedSpace.exp_zero]
    inv_val := by
      rw [← Matrix.exp_add_of_commute (-A) A (Commute.refl A).neg_left, neg_add_cancel,
        NormedSpace.exp_zero] }

private theorem Matrix.coe_expGL {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕂 : Type*} [NormedCommRing 𝕂] [NormedAlgebra ℚ 𝕂] [CompleteSpace 𝕂]
    (A : Matrix ι ι 𝕂) :
    (Matrix.expGL A : Matrix ι ι 𝕂) = NormedSpace.exp A := rfl

/-- Exponential naturality (`\label{t9.14}`(ii), Hall Theorem 3.7):
`\varphi(\mathrm{Exp}(A)) = \exp(\varphi(A))`. -/
theorem NonSquareGL.toGLHom_Exp_eq_expGL {m n : ℕ} (A : NonSquareLieAlgebra m n ℝ) :
    NonSquareGL.toGLHom (NonSquareGL.Exp A.toMatrix) =
      Matrix.expGL (NonSquareLieAlgebra.toSqRestrictLieHom m n ℝ A) := by
  ext i j
  rw [NonSquareGL.coe_toGLHom, NonSquareGL.coordMatrix_Exp, one_add_sqRestrict_circleExp,
    Matrix.coe_expGL, NonSquareLieAlgebra.toSqRestrictLieHom_apply]

theorem NonSquareGL.hasDerivAt_coe_toGLHom_Exp_smul_zero {m n : ℕ}
    (A : NonSquareLieAlgebra m n ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        fun i j ↦ (NonSquareGL.toGLHom (NonSquareGL.Exp (t • A.toMatrix)) :
          Matrix (Fin m) (Fin m) ℝ) i j)
      (fun i j ↦ NonSquareLieAlgebra.toSqRestrictLieHom m n ℝ A i j) 0 := by
  let L := sqRestrictCLM m n
  have hfun : (fun t : ℝ ↦ fun i j ↦
      (NonSquareGL.toGLHom (NonSquareGL.Exp (t • A.toMatrix)) :
        Matrix (Fin m) (Fin m) ℝ) i j) =
      fun t : ℝ ↦ (fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j) +
        L (NonSquareGL.Exp (t • A.toMatrix)).coord := by
    ext t i j
    have hmat : Matrix.of (NonSquareGL.Exp (t • A.toMatrix)).coord =
        (NonSquareGL.Exp (t • A.toMatrix)).coordMatrix :=
      Matrix.ext fun r c ↦ NonSquareGL.coord_apply _ r c
    rw [NonSquareGL.coe_toGLHom, Matrix.add_apply, Pi.add_apply]
    change _ = (1 : Matrix (Fin m) (Fin m) ℝ) i j +
      sqRestrict (Matrix.of (NonSquareGL.Exp (t • A.toMatrix)).coord) i j
    rw [hmat]
  rw [hfun]
  have hd := L.hasFDerivAt.comp_hasDerivAt 0
    (NonSquareGL.hasDerivAt_coord_Exp_smul_zero A.toMatrix)
  have hd' := (hasDerivAt_const 0 (fun i j ↦ (1 : Matrix (Fin m) (Fin m) ℝ) i j)).add hd
  refine hd'.congr_deriv ?_
  have hmA : Matrix.of (fun i j ↦ A.toMatrix i j) = A.toMatrix := Matrix.ext fun _ _ ↦ rfl
  ext i j
  rw [Pi.add_apply, Pi.zero_apply, zero_add, NonSquareLieAlgebra.toSqRestrictLieHom_apply]
  change sqRestrict (Matrix.of fun i j ↦ A.toMatrix i j) i j = sqRestrict A.toMatrix i j
  rw [hmA]

theorem NonSquareGL.range_toGLHom_le_glPos (m n : ℕ) :
    (NonSquareGL.toGLHom (m := m) (n := n)).range ≤ Matrix.GLPos (Fin m) ℝ := by
  rintro _ ⟨g, rfl⟩
  exact g.det_pos

theorem NonSquareGL.range_toGLHom_eq_glPos_of_le {m n : ℕ} (hmn : m ≤ n) :
    (NonSquareGL.toGLHom (m := m) (n := n)).range = Matrix.GLPos (Fin m) ℝ := by
  apply le_antisymm (NonSquareGL.range_toGLHom_le_glPos m n)
  intro g hg
  by_cases hm0 : m = 0
  · subst hm0
    have hg1 : g = 1 := Subsingleton.elim g 1
    subst hg1
    exact ⟨1, map_one _⟩
  have : NeZero m := ⟨hm0⟩
  have hn0 : n ≠ 0 := by omega
  have : NeZero n := ⟨hn0⟩
  obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_le (F := ℝ) hmn
  let R : Matrix (Fin m) (Fin n) ℝ :=
    ((u⁻¹ : (Matrix (Fin m) (Fin m) ℝ)ˣ) : Matrix (Fin m) (Fin m) ℝ) * bridgeLeft m n ℝ
  let B : Matrix (Fin m) (Fin n) ℝ := ((g : Matrix (Fin m) (Fin m) ℝ) - 1) * R
  have h1B : 1 + sqRestrict B = g := by
    rw [sqRestrict_def, show B = ((g : Matrix (Fin m) (Fin m) ℝ) - 1) * R from rfl,
      Matrix.mul_assoc,
      show R * bridgeLeft n m ℝ = 1 from by
        rw [show R = _ from rfl, Matrix.mul_assoc, ← hu, u.inv_mul],
      Matrix.mul_one, add_sub_cancel]
  have hdet : 0 < (1 + sqRestrict B).det := by rw [h1B]; exact hg
  refine ⟨⟨B, hdet⟩, ?_⟩
  ext i j
  rw [NonSquareGL.coe_toGLHom, h1B]

theorem NonSquareGL.toGLHom_injective_of_ge {m n : ℕ} (hnm : n ≤ m) :
    Function.Injective (NonSquareGL.toGLHom (m := m) (n := n)) := by
  intro g₁ g₂ h
  by_cases hn0 : n = 0
  · subst hn0
    apply NonSquareGL.ext; ext i j; exact Fin.elim0 j
  have : NeZero n := ⟨hn0⟩
  have hm0 : m ≠ 0 := by omega
  have : NeZero m := ⟨hm0⟩
  obtain ⟨v, hv⟩ := isUnit_bridgeLeft_mul_self_of_ge (F := ℝ) hnm
  have hsq : sqRestrict g₁.coordMatrix = sqRestrict g₂.coordMatrix := by
    have hmat := congrArg (fun u : Matrix.GeneralLinearGroup (Fin m) ℝ ↦
      (u : Matrix (Fin m) (Fin m) ℝ)) h
    rw [NonSquareGL.coe_toGLHom, NonSquareGL.coe_toGLHom] at hmat
    exact add_left_cancel hmat
  have hdiff : (g₁.coordMatrix - g₂.coordMatrix) * (v : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    rw [hv, ← Matrix.mul_assoc, Matrix.sub_mul, ← sqRestrict_def, ← sqRestrict_def, hsq, sub_self,
      Matrix.zero_mul]
  have hzero := congrArg (· * ((v⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ))
    hdiff
  rw [Matrix.mul_assoc, v.mul_inv, Matrix.mul_one, Matrix.zero_mul, sub_eq_zero] at hzero
  exact NonSquareGL.ext hzero

theorem NonSquareGL.not_injective_toGLHom_of_lt {m n : ℕ} (hmn : m < n) (hm : 1 ≤ m) :
    ¬ Function.Injective (NonSquareGL.toGLHom (m := m) (n := n)) := by
  intro hinj
  have hnot : ¬ Function.Injective (NonSquareLieAlgebra.toSqRestrictLieHom m n ℝ) :=
    NonSquareLieAlgebra.not_injective_toSqRestrictLieHom_of_lt hmn hm ℝ
  apply hnot
  rw [injective_iff_map_eq_zero]
  intro A hA
  have hsq : sqRestrict A.toMatrix = 0 := hA
  have hdet : 0 < (1 + sqRestrict A.toMatrix).det := by rw [hsq, add_zero, Matrix.det_one]; norm_num
  let g : NonSquareGL m n := ⟨A.toMatrix, hdet⟩
  have hg : NonSquareGL.toGLHom g = NonSquareGL.toGLHom (1 : NonSquareGL m n) := by
    ext i j
    rw [NonSquareGL.coe_toGLHom, NonSquareGL.coe_toGLHom, NonSquareGL.coordMatrix_one,
      sqRestrict_zero]
    change (1 + sqRestrict A.toMatrix) i j = (1 + (0 : Matrix (Fin m) (Fin m) ℝ)) i j
    rw [hsq]
  have hg1 : g = 1 := hinj hg
  apply NonSquareLieAlgebra.ext
  simpa [g] using congrArg NonSquareGL.coordMatrix hg1

theorem NonSquareGL.range_toGLPosHom_lt_top_of_lt {m n : ℕ} (hnm : n < m) :
    (NonSquareGL.toGLPosHom (m := m) (n := n)).range < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let f : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := Matrix.mulVecLin (bridgeLeft n m ℝ)
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hle
    omega
  have hv_ex : ∃ v : Fin m → ℝ, v ≠ 0 ∧ f v = 0 := by
    by_contra hnone
    push Not at hnone
    apply hnotinj
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    exact hnone v hv_ne hv
  obtain ⟨v, hv_ne, hv0⟩ := hv_ex
  have hdet_pos : 0 < ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    positivity
  have hdet : ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det ≠ 0 := hdet_pos.ne'
  let M : Matrix.GLPos (Fin m) ℝ :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero
      ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) hdet, hdet_pos⟩
  have hmem : M ∈ (NonSquareGL.toGLPosHom (m := m) (n := n)).range := by rw [htop]; trivial
  obtain ⟨g, hg⟩ := hmem
  have hMv : ((M : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ v =
      (1 + sqRestrict g.coordMatrix) *ᵥ v := by
    have := congrArg (fun u : Matrix.GLPos (Fin m) ℝ ↦
      ((u : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ v) hg
    simpa [NonSquareGL.toGLPosHom] using this.symm
  have hlhs : ((M : Matrix.GeneralLinearGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) *ᵥ v =
      (2 : ℝ) • v := by
    change ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) *ᵥ v = (2 : ℝ) • v
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hrhs : (1 + sqRestrict g.coordMatrix) *ᵥ v = v := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, sqRestrict_def, ← Matrix.mulVec_mulVec]
    have hfv : bridgeLeft n m ℝ *ᵥ v = 0 := hv0
    rw [hfv, Matrix.mulVec_zero, add_zero]
  rw [hlhs, hrhs] at hMv
  apply hv_ne
  ext i
  have hi := congrFun hMv i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [Pi.zero_apply]
  linarith

/-- Square-case group isomorphism
`\mathrm{GL}(n \times n, \mathbb{R}) \simeq* \mathrm{GL}^+(n, \mathbb{R})` when `n ≠ 0`
(`\label{t9.14}`(ii) repaired for connectedness). -/
noncomputable def NonSquareGL.equivGLPos (n : ℕ) [NeZero n] :
    NonSquareGL n n ≃* Matrix.GLPos (Fin n) ℝ where
  toFun := NonSquareGL.toGLPosHom
  invFun g := ⟨((g : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) - 1, by
    rw [sqRestrict_self, add_sub_cancel]; exact g.2⟩
  left_inv g := NonSquareGL.ext <| by
    change (1 + sqRestrict g.coordMatrix) - 1 = g.coordMatrix
    rw [sqRestrict_self, add_sub_cancel_left]
  right_inv g := Subtype.ext <| Units.ext <| by
    change 1 + sqRestrict
      (((g : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) - 1) =
      ((g : Matrix.GeneralLinearGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
    rw [sqRestrict_self, add_sub_cancel]
  map_mul' := NonSquareGL.toGLPosHom.map_mul

/-- For every `1 \le m`, `\mathrm{GL}^+(m, \mathbb{R})` is a proper subgroup of
`\mathrm{GL}(m, \mathbb{R})`. -/
theorem glPos_lt_top {m : ℕ} (hm : 1 ≤ m) :
    Matrix.GLPos (Fin m) ℝ < ⊤ := by
  refine lt_top_iff_ne_top.mpr fun htop ↦ ?_
  let r : Matrix.GeneralLinearGroup (Fin m) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.reflectDiag ⟨0, hm⟩)
      (by rw [Matrix.det_reflectDiag]; norm_num)
  have hmem : r ∈ Matrix.GLPos (Fin m) ℝ := by rw [htop]; trivial
  have hdet : 0 < (r : Matrix (Fin m) (Fin m) ℝ).det := hmem
  change 0 < (Matrix.reflectDiag (⟨0, hm⟩ : Fin m)).det at hdet
  rw [Matrix.det_reflectDiag] at hdet
  norm_num at hdet

/-- Erratum disproof for `(9.150)`: for every `1 \le m`,
`\mathrm{reflectDiag} 0 \in \mathrm{GL}(m, \mathbb{R})` is outside the range of
`Matrix.expGL`, so `\mathrm{GL}(m, \mathbb{R}) \neq \exp(\gl(m, \mathbb{R}))`. -/
theorem reflectDiag_notMem_range_expGL {m : ℕ} (hm : 1 ≤ m) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.reflectDiag (⟨0, hm⟩ : Fin m))
        (by rw [Matrix.det_reflectDiag]; norm_num) ∉
      Set.range (Matrix.expGL (ι := Fin m) (𝕂 := ℝ)) := by
  rintro ⟨X, hX⟩
  have hdet := congrArg (fun g : Matrix.GeneralLinearGroup (Fin m) ℝ ↦
    (g : Matrix (Fin m) (Fin m) ℝ).det) hX
  rw [Matrix.coe_expGL] at hdet
  change (NormedSpace.exp X).det = (Matrix.reflectDiag (⟨0, hm⟩ : Fin m)).det at hdet
  rw [Matrix.det_reflectDiag] at hdet
  linarith [Matrix.det_exp_pos X]

/-- Explicit `m = 1` witness for `(9.150)`:
`\mathrm{GL}^+(1, \mathbb{R}) < \mathrm{GL}(1, \mathbb{R})` and
`!![-1 : ℝ] \in \mathrm{GL}(1, \mathbb{R}) \setminus \exp(\gl(1, \mathbb{R}))`. -/
theorem glPos_one_ssubset_gl_one_witness :
    Matrix.GLPos (Fin 1) ℝ < ⊤ ∧
      Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ)]
          (by rw [Matrix.det_fin_one]; norm_num) ∉
        Set.range (Matrix.expGL (ι := Fin 1) (𝕂 := ℝ)) := by
  refine ⟨glPos_lt_top (le_refl 1), ?_⟩
  have href : Matrix.reflectDiag (0 : Fin 1) = !![(-1 : ℝ)] := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.reflectDiag_apply]
    simp
  have h := reflectDiag_notMem_range_expGL (le_refl 1)
  simpa [href] using h

/-- Erratum disproof for `(9.150)` in non-square dimensions: whenever `2 \le m \le n`,
`\mathrm{Exp}(\gl(m \times n, \mathbb{R}))` does not equal `\mathrm{GL}(m \times n, \mathbb{R})`. -/
theorem exists_notMem_range_Exp_of_le {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) :
    ∃ g : NonSquareGL m n, g ∉ Set.range (NonSquareGL.Exp (m := m) (n := n)) := by
  let M : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.diagonal fun i : Fin m ↦ if i.1 = 0 then (-1 : ℝ) else if i.1 = 1 then (-2 : ℝ) else 1
  let i0 : Fin m := ⟨0, lt_of_lt_of_le (by norm_num) hm⟩
  let i1 : Fin m := ⟨1, lt_of_lt_of_le (by norm_num) hm⟩
  have hi0_ne_i1 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; norm_num [i0, i1] at this
  have hM_det : M.det = 2 := by
    rw [Matrix.det_diagonal]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i0) _
      (Finset.mem_erase.mpr ⟨hi0_ne_i1, Finset.mem_univ i1⟩)]
    have hrest : (∏ j ∈ (Finset.univ.erase i0).erase i1,
        if j.1 = 0 then (-1 : ℝ) else if j.1 = 1 then (-2 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj1 : j ≠ i1 := (Finset.mem_erase.mp hj).1
      have hj0 : j ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      have hj0v : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
      have hj1v : j.1 ≠ 1 := fun h ↦ hj1 (Fin.ext h)
      simp [hj0v, hj1v]
    have hi0v : i0.1 = 0 := rfl
    have hi1v : i1.1 = 1 := rfl
    rw [hrest, hi0v, hi1v]
    norm_num
  have hM_mem : Matrix.GeneralLinearGroup.mkOfDetNeZero M (by rw [hM_det]; norm_num) ∈
      Matrix.GLPos (Fin m) ℝ := by
    change 0 < M.det; rw [hM_det]; norm_num
  rw [← NonSquareGL.range_toGLHom_eq_glPos_of_le hmn] at hM_mem
  obtain ⟨g, hg⟩ := hM_mem
  refine ⟨g, ?_⟩
  rintro ⟨A, rfl⟩
  rw [NonSquareGL.toGLHom_Exp_eq_expGL (⟨A⟩ : NonSquareLieAlgebra m n ℝ)] at hg
  have hM_exp := congrArg (fun u : Matrix.GeneralLinearGroup (Fin m) ℝ ↦
    (u : Matrix (Fin m) (Fin m) ℝ)) hg
  rw [Matrix.coe_expGL] at hM_exp
  change NormedSpace.exp (sqRestrict A) = M at hM_exp
  obtain ⟨_, N, hN⟩ := (Matrix.mem_range_exp_iff_isUnit_and_exists_sq M).mp ⟨sqRestrict A, hM_exp⟩
  have hcomm : N * M = M * N := by rw [hN, ← pow_succ, ← pow_succ']
  have hrow : ∀ j : Fin m, j ≠ i0 → N i0 j = 0 := by
    intro j hj
    have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
    have h0j := congrFun (congrFun hcomm i0) j
    simp only [M, Matrix.mul_diagonal, Matrix.diagonal_mul] at h0j
    have hi0v : i0.1 = 0 := rfl
    by_cases hj1 : j.1 = 1
    · simp only [hi0v, ↓reduceIte, hj1] at h0j; norm_num at h0j; linarith
    · simp only [hi0v, ↓reduceIte, hj0, hj1] at h0j; norm_num at h0j; linarith
  have hi0_sq : (N ^ 2) i0 i0 = M i0 i0 := (congrFun (congrFun hN i0) i0).symm
  rw [pow_two, Matrix.mul_apply,
    Finset.sum_eq_single i0 (fun j _ hj ↦ by rw [hrow j hj, zero_mul]) (by simp)] at hi0_sq
  have hM00 : M i0 i0 = -1 := by simp [M, i0]
  rw [hM00] at hi0_sq
  nlinarith [sq_nonneg (N i0 i0)]

/-- Topological non-equivalence with disconnected `\mathrm{GL}(m, \mathbb{R})` for every
`1 \le m` and every `n : ℕ`. -/
theorem isEmpty_homeomorph_GL {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    IsEmpty (NonSquareGL m n ≃ₜ Matrix.GeneralLinearGroup (Fin m) ℝ) := by
  refine ⟨fun e ↦ ?_⟩
  let d : Matrix.GeneralLinearGroup (Fin m) ℝ → ℝ := fun g ↦ (g : Matrix (Fin m) (Fin m) ℝ).det
  have hd : Continuous d := by
    have hmat : Continuous fun g : Matrix.GeneralLinearGroup (Fin m) ℝ ↦
        (g : Matrix (Fin m) (Fin m) ℝ) := Units.continuous_val
    exact hmat.matrix_det
  let U : Set (Matrix.GeneralLinearGroup (Fin m) ℝ) := d ⁻¹' Set.Ioi 0
  let V : Set (Matrix.GeneralLinearGroup (Fin m) ℝ) := d ⁻¹' Set.Iio 0
  have hU : IsOpen U := isOpen_Ioi.preimage hd
  have hV : IsOpen V := isOpen_Iio.preimage hd
  have hpre : IsPreconnected (Set.univ : Set (Matrix.GeneralLinearGroup (Fin m) ℝ)) := by
    have h := isPreconnected_univ.image e e.continuous.continuousOn
    rwa [Set.image_univ, e.surjective.range_eq] at h
  have hcov : (Set.univ : Set (Matrix.GeneralLinearGroup (Fin m) ℝ)) ⊆ U ∪ V := by
    intro g _
    have hdet_ne : d g ≠ 0 := by
      have hu : IsUnit (g : Matrix (Fin m) (Fin m) ℝ) := Units.isUnit g
      rw [Matrix.isUnit_iff_isUnit_det] at hu
      exact hu.ne_zero
    exact lt_or_gt_of_ne hdet_ne |>.elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl h)
  have hneU : (Set.univ ∩ U).Nonempty := ⟨1, Set.mem_univ _, by simp [U, d]⟩
  let r : Matrix.GeneralLinearGroup (Fin m) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.reflectDiag ⟨0, hm⟩)
      (by rw [Matrix.det_reflectDiag]; norm_num)
  have hneV : (Set.univ ∩ V).Nonempty := ⟨r, Set.mem_univ _, by
    change (Matrix.reflectDiag (⟨0, hm⟩ : Fin m)).det < 0
    rw [Matrix.det_reflectDiag]
    norm_num⟩
  obtain ⟨g, _, hgU, hgV⟩ := hpre U V hU hV hcov hneU hneV
  exact lt_asymm hgU hgV

/-- In the `1 \times 1` case, `\mathrm{GL}(1 \times 1, \mathbb{R})` is not group-isomorphic to
`\mathrm{GL}(1, \mathbb{R})`, since `(-1)^2 = 1` in `\mathrm{GL}(1, \mathbb{R})` while
`\mathrm{GL}(1 \times 1, \mathbb{R}) \simeq* \mathbb{R}_{>0}` is torsion-free. -/
theorem isEmpty_mulEquiv_GL_one_one :
    IsEmpty (NonSquareGL 1 1 ≃* Matrix.GeneralLinearGroup (Fin 1) ℝ) := by
  refine ⟨fun e ↦ ?_⟩
  let r : Matrix.GeneralLinearGroup (Fin 1) ℝ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ)] (by rw [Matrix.det_fin_one]; norm_num)
  have hr_sq : r ^ 2 = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, pow_two]
    simp [r]
  have hr_ne : r ≠ 1 := by
    intro h
    have h00 := congrFun (congrFun (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 1) ℝ ↦
      (u : Matrix (Fin 1) (Fin 1) ℝ)) h) 0) 0
    norm_num [r] at h00
  let g : NonSquareGL 1 1 := e.symm r
  have hg_sq : g ^ 2 = 1 := by rw [← map_pow, hr_sq, map_one]
  have hg_ne : g ≠ 1 := fun h ↦ hr_ne <| by simpa [g] using congrArg e h
  have hto_sq : (NonSquareGL.toGLHom g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 ^ 2 = 1 := by
    have h1 := congrArg (NonSquareGL.toGLHom (m := 1) (n := 1)) hg_sq
    rw [map_pow, map_one] at h1
    have h00 := congrFun (congrFun (congrArg (fun u : Matrix.GeneralLinearGroup (Fin 1) ℝ ↦
      (u : Matrix (Fin 1) (Fin 1) ℝ)) h1) 0) 0
    simpa [pow_two, Matrix.mul_apply, Finset.univ_unique] using h00
  have hpos : 0 < (NonSquareGL.toGLHom g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
    have hdet := g.det_pos
    change 0 < (1 + sqRestrict g.coordMatrix).det at hdet
    rwa [Matrix.det_fin_one] at hdet
  have hval : (NonSquareGL.toGLHom g : Matrix (Fin 1) (Fin 1) ℝ) 0 0 = 1 := by nlinarith
  have hg1 : NonSquareGL.toGLHom g = 1 := by
    ext i j
    rw [Fin.eq_zero i, Fin.eq_zero j, hval]
    simp
  exact hg_ne (NonSquareGL.toGLHom_injective_of_ge (le_refl 1) (by simpa using hg1))

/-- Manifold non-equivalence between `\mathrm{GL}(m \times n, \mathbb{R})` and
`\mathrm{GL}(m \times m, \mathbb{R})` whenever `1 \le m` and `m ≠ n`. -/
theorem isEmpty_diffeomorph_square_of_ne {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≠ n) :
    IsEmpty (Diffeomorph 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ)
      (NonSquareGL m n) (NonSquareGL m m) ∞) := by
  refine ⟨fun e ↦ ?_⟩
  let L₁ : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin m → ℝ) :=
    mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ) e 1
  let L₂ : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) :=
    mfderiv 𝓘(ℝ, Fin m → Fin m → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) e.symm (e 1)
  have he : MDifferentiableAt 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ) e 1 :=
    (e.contMDiff.mdifferentiable (by simp) 1)
  have hs : MDifferentiableAt 𝓘(ℝ, Fin m → Fin m → ℝ) 𝓘(ℝ, Fin m → Fin n → ℝ) e.symm (e 1) :=
    (e.symm.contMDiff.mdifferentiable (by simp) (e 1))
  have hcomp1 : L₂.comp L₁ = ContinuousLinearMap.id ℝ (Fin m → Fin n → ℝ) := by
    have h1 := (hs.hasMFDerivAt.comp 1 he.hasMFDerivAt).mfderiv
    have hfun : (e.symm ∘ e : NonSquareGL m n → NonSquareGL m n) = id := funext e.left_inv
    rw [hfun, mfderiv_id] at h1
    exact h1.symm
  have hcomp2 : L₁.comp L₂ = ContinuousLinearMap.id ℝ (Fin m → Fin m → ℝ) := by
    have hL1 : ∀ (y : NonSquareGL m n), y = 1 →
        (mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ) e y :
          (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin m → ℝ)) = L₁ := by
      rintro y rfl; rfl
    have hderiv_eq : mfderiv 𝓘(ℝ, Fin m → Fin n → ℝ) 𝓘(ℝ, Fin m → Fin m → ℝ)
        e (e.symm (e 1)) = L₁ := hL1 (e.symm (e 1)) (e.left_inv 1)
    have he1 := (e.contMDiff.mdifferentiable (by simp) (e.symm (e 1))).hasMFDerivAt
    rw [hderiv_eq] at he1
    have h2 := (he1.comp (e 1) hs.hasMFDerivAt).mfderiv
    have hfun : (e ∘ e.symm : NonSquareGL m m → NonSquareGL m m) = id := funext e.right_inv
    rw [hfun, mfderiv_id] at h2
    exact h2.symm
  let linEq : (Fin m → Fin n → ℝ) ≃ₗ[ℝ] (Fin m → Fin m → ℝ) :=
    { toFun := L₁
      invFun := L₂
      left_inv := fun x ↦ by
        have hx := congrArg (fun f : (Fin m → Fin n → ℝ) →L[ℝ] (Fin m → Fin n → ℝ) ↦ f x) hcomp1
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hx
        exact hx
      right_inv := fun y ↦ by
        have hy := congrArg (fun f : (Fin m → Fin m → ℝ) →L[ℝ] (Fin m → Fin m → ℝ) ↦ f y) hcomp2
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hy
        exact hy
      map_add' := L₁.map_add
      map_smul' := L₁.map_smul }
  have hdim := linEq.finrank_eq
  simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hdim
  exact hmn (Nat.eq_of_mul_eq_mul_left hm hdim).symm

/-- Erratum witness for Appendix-2(iii) (`DKSTP-2.tex:3140`): in 0-indexed row `36` (`(4, 4)` of
`\ad_A`) of `\Gamma_{2\times 4}`, the true `(36, 0)` and `(36, 1)` entries equal `1` (whereas
line 3140 prints `0, 0`). -/
theorem gammaMatrix_two_four_row36_erratum (F : Type*) [CommRing F] :
    gammaMatrix 2 4 F 36 0 = 1 ∧ gammaMatrix 2 4 F 36 1 = 1 ∧
      gammaMatrix 2 4 F 36 6 = -1 := by
  have h36 : (finProdFinEquiv.symm (36 : Fin (8 * 8))) = (4, 4) := by decide
  have hb42 : bridgeLeft 4 2 F = !![1, 0; 1, 0; 0, 1; 0, 1] := by
    have hz : bridgeLeft 4 2 ℤ = !![1, 0; 1, 0; 0, 1; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> (rw [bridgeLeft_apply_eq_card]; decide)
    rw [← map_bridgeLeft (Int.castRingHom F), hz]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hb24 : bridgeLeft 2 4 F = !![1, 1, 0, 0; 0, 0, 1, 1] := by
    rw [← transpose_bridgeLeft, hb42]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcol : ∀ c : Fin (2 * 4),
      gammaMatrix 2 4 F 36 c =
        adMatrix ((rowStackEquiv 2 4 F).symm (Pi.single c 1)) 4 4 := by
    intro c
    rw [gammaMatrix_def, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, rowStackEquiv_apply, gammaOp_apply, h36]
  have h0 : (rowStackEquiv 2 4 F).symm (Pi.single (0 : Fin (2 * 4)) 1) =
      !![1, 0, 0, 0; 0, 0, 0, 0] := by
    ext a b; rw [rowStackEquiv_symm_apply]; fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv]
  have h1 : (rowStackEquiv 2 4 F).symm (Pi.single (1 : Fin (2 * 4)) 1) =
      !![0, 1, 0, 0; 0, 0, 0, 0] := by
    ext a b; rw [rowStackEquiv_symm_apply]; fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv]
  have h6 : (rowStackEquiv 2 4 F).symm (Pi.single (6 : Fin (2 * 4)) 1) =
      !![0, 0, 0, 0; 0, 0, 1, 0] := by
    ext a b; rw [rowStackEquiv_symm_apply]; fin_cases a <;> fin_cases b <;> simp [finProdFinEquiv]
  have h4div : (4 : Fin (4 * 2)).divNat = 2 := by decide
  have h4mod : (4 : Fin (4 * 2)).modNat = 0 := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [hcol 0, h0, adMatrix_def]
    simp [kroneckerReindex_apply, h4div, h4mod, hb42, hb24, Matrix.mul_apply]
  · rw [hcol 1, h1, adMatrix_def]
    simp [kroneckerReindex_apply, h4div, h4mod, hb42, hb24, Matrix.mul_apply]
  · rw [hcol 6, h6, adMatrix_def]
    simp [kroneckerReindex_apply, h4div, h4mod, hb42, hb24, Matrix.mul_apply]

end LieGroupToSquare

end Papers.arxiv_2305_19794
