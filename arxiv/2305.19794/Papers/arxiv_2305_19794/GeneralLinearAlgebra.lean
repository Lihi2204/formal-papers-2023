module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Papers.arxiv_2305_19794.NonSquareRingDefs
public import Papers.arxiv_2305_19794.BlockBridge
public import Papers.arxiv_2305_19794.AlgebraicLaws
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases

/-!
# STP-Based General Linear Lie Algebra, Killing Form, and Center

Formalizes Section 6, the center results of Section 7, and Appendix-2 of Daizhan Cheng,
*From DK-STP to Non-square General Linear Algebras and General Linear Groups*,
`arXiv:2305.19794v1` (`DKSTP-2.tex`, lines 1969–2348 and
3039–3173), under standard Lean axioms.

## Main declarations

* `NonSquareLieAlgebra`: the DK-STP general linear Lie algebra `\gl(m \times n, R)`, its
  dimension `m * n`, square-case isomorphism `equivSquareMatrix`, and ring bridges.
* `blockDiagSubalgebra`, `kronIdSubalgebra`, `kronIdLieHom`, `kronIdLieEquiv`,
  `kronIdSubalgebra_le_blockDiagSubalgebra`, `kronIdSubalgebraOfDvd_le_of_dvd`: block-diagonal
  `\mathcal{D}_s` and Kronecker-identity `\mathcal{I}_s` Lie subalgebras and nestedness.
* `colStackEquiv`, `adMatrix`, `colStack_ad_eq`, `killingForm_eq_trace`: column-stacking operator,
  `(nm) \times (nm)` adjoint matrix, Killing form trace formula, and `2 \times 3` verification.
* `center_eq_bot_of_ne`, `center_square_eq_span_one`, `expOneOne_nonSquare_group_witness`,
  `center_vfBracket_eq_zero`, `gammaOp`, `gammaMatrix`: rigorous proof of trivial center for
  `m \neq n`, square-case and exponential errata witnesses, vector-field center, and Appendix-2
  coefficient matrix `\Gamma_{m\times n}`.

## Source correspondence

* Section 6: `NonSquareLieAlgebra`,
  `NonSquareLieAlgebra.equivSquareMatrix`, `NonSquareLieAlgebra.finrank_eq`.
* Section 6: `lieSubalgebraOfNonUnitalSubalgebra`,
  `lieSubalgebraOfNonUnitalSubring`, `lieEquivOfRingEquiv`, `blockDiagSubalgebra`,
  `kronIdSubalgebra`, `kronIdLieEquiv`, `kronIdSubalgebra_le_blockDiagSubalgebra`,
  `kronIdSubalgebraOfDvd_le_of_dvd`.
* Section 6: `colStackEquiv`,
  `colStackEquiv_mul_left`, `colStackEquiv_mul_right`, `adMatrix`, `colStack_ad_eq`,
  `killingForm_eq_trace`, `example_5_9_killingForm`.
* Section 7 & Appendix-2 (`\label{d10.1}`, `\Gamma`):
  `center_eq_bot_of_ne`, `center_square_eq_span_one`, `one_mem_center_squareMatrix`,
  `expOneOne_nonSquare_group_witness`, `vfBracket`, `center_vfBracket_eq_zero`,
  `mem_center_iff_adMatrix_eq_zero`, `gammaOp`, `ker_gammaOp_eq_bot`, `gammaMatrix`,
  `gammaMatrix_one_two`.

## Formalization Notes

* In `DKSTP-2.tex` line 2118 (`\label{p5.8}`, eq. `(5.10)`), the
  second factor prints `(Y^T \Psi_{m\times n)}) \otimes I_n` instead of
  `(Y^T \Psi_{m\times n}) \otimes I_m`; `killingForm_eq_trace` proves the corrected `I_m` formula.
* In lines 2203, 2208, 2216, and 2229, the displayed matrix `\ad_A` has `(3, 3)`
  entry `-2` instead of `2` (while the Killing form values `35`, `5`, `-11`, `-6`, `-60`, `60`
  use the true `2`), and the second terms print `\Psi_{3\times 2}` instead of `\Psi_{2\times 3}`.
* In line 2293 (`\label{e10.2}`(i), eq. `(10.2)`), the claim `C(\gl(n, \F)) = \{0\}` fails for
  all `n \ge 1`, since scalar matrices `F \cdot I_n` lie in the center
  (`center_square_eq_span_one`, `one_mem_center_squareMatrix`, `center_squareMatrix_ne_bot`).
* In line 2345 (`\label{r10.3}`(i)), the claim that `C(\mathcal{L}) = \{0\}` is necessary for a
  Lie group to exist fails for `\gl(1 \times 1, \mathbb{R})`, where the center is
  `\top \neq \bot`, `\exp(I_1) = e \neq 1`, and `\exp` maps `\gl(1 \times 1, \mathbb{R})` onto
  the Lie group `(\mathbb{R}_{>0}, *)` inside `\mathrm{GL}(1, \mathbb{R})`
  (`expOneOne_nonSquare_group_witness`).
* In line 3140 (Appendix-2(iii), row 36 of `\Gamma_{2\times 4}`, 0-indexed), the first two
  entries print `0, 0` instead of `1, 1`.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix
open PaperLib.Matrix

/-! ### 1. Non-square general linear Lie algebra and non-unital ring bridges -/

section LieAlgebraDef

/-- The DK-STP general linear Lie algebra `\gl(m \times n, R)` on `m \times n` matrices with
bracket `[A, B]_\ttimes = A \ttimes B - B \ttimes A`. -/
@[ext] structure NonSquareLieAlgebra (m n : ℕ) (R : Type*) where
  /-- Underlying `m \times n` matrix. -/
  toMatrix : Matrix (Fin m) (Fin n) R

section Instances
variable {m n : ℕ} {R S : Type*}

instance [Zero R] : Zero (NonSquareLieAlgebra m n R) := ⟨⟨0⟩⟩
instance [Add R] : Add (NonSquareLieAlgebra m n R) := ⟨fun A B ↦ ⟨A.toMatrix + B.toMatrix⟩⟩
instance [Neg R] : Neg (NonSquareLieAlgebra m n R) := ⟨fun A ↦ ⟨-A.toMatrix⟩⟩
instance [Sub R] : Sub (NonSquareLieAlgebra m n R) := ⟨fun A B ↦ ⟨A.toMatrix - B.toMatrix⟩⟩
instance [SMul S R] : SMul S (NonSquareLieAlgebra m n R) := ⟨fun c A ↦ ⟨c • A.toMatrix⟩⟩
instance [Ring R] : Bracket (NonSquareLieAlgebra m n R) (NonSquareLieAlgebra m n R) :=
  ⟨fun A B ↦ ⟨dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix⟩⟩

@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_zero [Zero R] :
    (0 : NonSquareLieAlgebra m n R).toMatrix = 0 := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_add [Add R]
    (A B : NonSquareLieAlgebra m n R) : (A + B).toMatrix = A.toMatrix + B.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_neg [Neg R]
    (A : NonSquareLieAlgebra m n R) : (-A).toMatrix = -A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_sub [Sub R]
    (A B : NonSquareLieAlgebra m n R) : (A - B).toMatrix = A.toMatrix - B.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_smul [SMul S R] (c : S)
    (A : NonSquareLieAlgebra m n R) : (c • A).toMatrix = c • A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.toMatrix_bracket [Ring R]
    (A B : NonSquareLieAlgebra m n R) :
    (⁅A, B⁆).toMatrix = dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix := by rfl

/-- Bridge-matrix expansion of the DK-STP Lie bracket. -/
theorem NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft [CommRing R]
    (A B : NonSquareLieAlgebra m n R) :
    (⁅A, B⁆).toMatrix =
      A.toMatrix * bridgeLeft n m R * B.toMatrix -
        B.toMatrix * bridgeLeft n m R * A.toMatrix := by
  simp only [NonSquareLieAlgebra.toMatrix_bracket, dkStp_eq_mul_bridgeLeft_mul]

instance [AddCommMonoid R] : AddCommMonoid (NonSquareLieAlgebra m n R) :=
  Function.Injective.addCommMonoid NonSquareLieAlgebra.toMatrix
    (fun _ _ h ↦ NonSquareLieAlgebra.ext h) rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [AddCommGroup R] : AddCommGroup (NonSquareLieAlgebra m n R) :=
  Function.Injective.addCommGroup NonSquareLieAlgebra.toMatrix
    (fun _ _ h ↦ NonSquareLieAlgebra.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance [CommSemiring R] : Module R (NonSquareLieAlgebra m n R) :=
  Function.Injective.module R
    { toFun := NonSquareLieAlgebra.toMatrix, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ NonSquareLieAlgebra.ext h) (fun _ _ ↦ rfl)

instance [CommRing R] : LieRing (NonSquareLieAlgebra m n R) where
  add_lie _ _ _ := by ext i j; simp [dkStp_add_left, dkStp_add_right]; ring
  lie_add _ _ _ := by ext i j; simp [dkStp_add_left, dkStp_add_right]; ring
  lie_self _ := by ext i j; simp
  leibniz_lie _ _ _ := by
    apply NonSquareLieAlgebra.ext
    simp only [NonSquareLieAlgebra.toMatrix_bracket, NonSquareLieAlgebra.toMatrix_add,
      dkStp_eq_mul_bridgeLeft_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

instance (priority := 100) [CommRing R] : LieAlgebra R (NonSquareLieAlgebra m n R) where
  lie_smul t A B := NonSquareLieAlgebra.ext <| by
    simp only [NonSquareLieAlgebra.toMatrix_bracket, NonSquareLieAlgebra.toMatrix_smul,
      dkStp_smul, smul_dkStp, smul_sub]

/-- Additive equivalence `NonSquareLieAlgebra m n R ≃+ Matrix (Fin m) (Fin n) R`. -/
def NonSquareLieAlgebra.equivMatrix [AddCommGroup R] :
    NonSquareLieAlgebra m n R ≃+ Matrix (Fin m) (Fin n) R where
  toFun := NonSquareLieAlgebra.toMatrix; invFun := NonSquareLieAlgebra.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

@[simp, grind =] theorem NonSquareLieAlgebra.equivMatrix_apply [AddCommGroup R]
    (A : NonSquareLieAlgebra m n R) : A.equivMatrix = A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.equivMatrix_symm_apply [AddCommGroup R]
    (A : Matrix (Fin m) (Fin n) R) : NonSquareLieAlgebra.equivMatrix.symm A = ⟨A⟩ := by rfl

/-- Linear equivalence `NonSquareLieAlgebra m n R ≃ₗ[R] Matrix (Fin m) (Fin n) R`. -/
def NonSquareLieAlgebra.linearEquivMatrix [CommSemiring R] :
    NonSquareLieAlgebra m n R ≃ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun := NonSquareLieAlgebra.toMatrix; invFun := NonSquareLieAlgebra.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem NonSquareLieAlgebra.linearEquivMatrix_apply [CommSemiring R]
    (A : NonSquareLieAlgebra m n R) : NonSquareLieAlgebra.linearEquivMatrix A = A.toMatrix := by
  rfl
@[simp, grind =] theorem NonSquareLieAlgebra.linearEquivMatrix_symm_apply [CommSemiring R]
    (A : Matrix (Fin m) (Fin n) R) :
    (NonSquareLieAlgebra.linearEquivMatrix (m := m) (n := n) (R := R)).symm A = ⟨A⟩ := by rfl

/-- Linear equivalence `NonSquareLieAlgebra m n R ≃ₗ[R] NonSquareRing m n R`. -/
def NonSquareLieAlgebra.linearEquivNonSquareRing [CommSemiring R] :
    NonSquareLieAlgebra m n R ≃ₗ[R] NonSquareRing m n R where
  toFun A := ⟨A.toMatrix⟩; invFun A := ⟨A.toMatrix⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem NonSquareLieAlgebra.linearEquivNonSquareRing_apply [CommSemiring R]
    (A : NonSquareLieAlgebra m n R) :
    (NonSquareLieAlgebra.linearEquivNonSquareRing A).toMatrix = A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.linearEquivNonSquareRing_symm_apply
    [CommSemiring R] (A : NonSquareRing m n R) :
    ((NonSquareLieAlgebra.linearEquivNonSquareRing (m := m) (n := n) (R := R)).symm A).toMatrix =
      A.toMatrix := by rfl

instance [CommRing R] : Module.Free R (NonSquareLieAlgebra m n R) :=
  Module.Free.of_equiv (NonSquareLieAlgebra.linearEquivMatrix (m := m) (n := n) (R := R)).symm

instance [CommRing R] : Module.Finite R (NonSquareLieAlgebra m n R) :=
  Module.Finite.equiv (NonSquareLieAlgebra.linearEquivMatrix (m := m) (n := n) (R := R)).symm

/-- Dimension `Module.finrank F (NonSquareLieAlgebra m n F) = m * n` over any field `F`. -/
theorem NonSquareLieAlgebra.finrank_eq (m n : ℕ) (F : Type*) [Field F] :
    Module.finrank F (NonSquareLieAlgebra m n F) = m * n := by
  rw [(NonSquareLieAlgebra.linearEquivMatrix (m := m) (n := n) (R := F)).finrank_eq,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]

/-- Reindexing equivalence of `NonSquareLieAlgebra` along dimension equalities. -/
def NonSquareLieAlgebra.congr {R : Type*} [CommRing R] {m n m' n' : ℕ}
    (hm : m = m') (hn : n = n') :
    NonSquareLieAlgebra m n R ≃ₗ⁅R⁆ NonSquareLieAlgebra m' n' R where
  toFun A := ⟨Matrix.reindex (finCongr hm) (finCongr hn) A.toMatrix⟩
  invFun B := ⟨Matrix.reindex (finCongr hm.symm) (finCongr hn.symm) B.toMatrix⟩
  left_inv A := by subst hm hn; ext i j; simp
  right_inv B := by subst hm hn; ext i j; simp
  map_add' A B := by subst hm hn; ext i j; simp
  map_smul' c A := by subst hm hn; ext i j; simp
  map_lie' {A B} := by subst hm hn; ext i j; simp

@[simp, grind =] theorem NonSquareLieAlgebra.congr_apply {R : Type*} [CommRing R] {m n m' n' : ℕ}
    (hm : m = m') (hn : n = n') (A : NonSquareLieAlgebra m n R) :
    (NonSquareLieAlgebra.congr hm hn A).toMatrix =
      Matrix.reindex (finCongr hm) (finCongr hn) A.toMatrix := by rfl

end Instances

section SquareCase
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Square-case Lie algebra isomorphism `gl(n × n, R) ≃ₗ⁅R⁆ M_{n × n}(R)` for `n ≠ 0`. -/
def NonSquareLieAlgebra.equivSquareMatrix {R : Type*} [CommRing R] {n : ℕ} [NeZero n] :
    NonSquareLieAlgebra n n R ≃ₗ⁅R⁆ Matrix (Fin n) (Fin n) R where
  toFun := NonSquareLieAlgebra.toMatrix
  invFun := NonSquareLieAlgebra.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {A B} := by
    change dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix =
      A.toMatrix * B.toMatrix - B.toMatrix * A.toMatrix
    rw [dkStp_eq_mul, dkStp_eq_mul]

@[simp, grind =] theorem NonSquareLieAlgebra.equivSquareMatrix_apply {R : Type*} [CommRing R]
    {n : ℕ} [NeZero n] (A : NonSquareLieAlgebra n n R) :
    NonSquareLieAlgebra.equivSquareMatrix A = A.toMatrix := by rfl
@[simp, grind =] theorem NonSquareLieAlgebra.equivSquareMatrix_symm_apply {R : Type*} [CommRing R]
    {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) R) :
    (NonSquareLieAlgebra.equivSquareMatrix (R := R) (n := n)).symm A = ⟨A⟩ := by rfl

end SquareCase

section RingBridge
variable {R : Type*} [CommRing R] {m n m' n' : ℕ}

private lemma bracket_eq_nonSquareRing_sub (A B : NonSquareLieAlgebra m n R) :
    (⟨dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix⟩ : NonSquareRing m n R) =
      (⟨A.toMatrix⟩ : NonSquareRing m n R) * ⟨B.toMatrix⟩ -
        (⟨B.toMatrix⟩ : NonSquareRing m n R) * ⟨A.toMatrix⟩ := by
  ext i j; simp

/-- A `NonUnitalSubalgebra` of `NonSquareRing m n R` induces a `LieSubalgebra` of
`NonSquareLieAlgebra m n R`. -/
def lieSubalgebraOfNonUnitalSubalgebra (H : NonUnitalSubalgebra R (NonSquareRing m n R)) :
    LieSubalgebra R (NonSquareLieAlgebra m n R) where
  __ := (H.toSubmodule).comap NonSquareLieAlgebra.linearEquivNonSquareRing.toLinearMap
  lie_mem' {A B} hA hB := by
    change (⟨dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix⟩ : NonSquareRing m n R) ∈ H
    rw [bracket_eq_nonSquareRing_sub]
    exact H.sub_mem (H.mul_mem hA hB) (H.mul_mem hB hA)

@[simp, grind =] theorem mem_lieSubalgebraOfNonUnitalSubalgebra
    (H : NonUnitalSubalgebra R (NonSquareRing m n R)) (A : NonSquareLieAlgebra m n R) :
    A ∈ lieSubalgebraOfNonUnitalSubalgebra H ↔ (⟨A.toMatrix⟩ : NonSquareRing m n R) ∈ H := by
  rfl

/-- A `NonUnitalSubring` of `NonSquareRing m n R` induces a `ℤ`-Lie subalgebra (Lie subring) of
`NonSquareLieAlgebra m n R`. -/
def lieSubalgebraOfNonUnitalSubring (H : NonUnitalSubring (NonSquareRing m n R)) :
    LieSubalgebra ℤ (NonSquareLieAlgebra m n R) where
  carrier := {A | (⟨A.toMatrix⟩ : NonSquareRing m n R) ∈ H}
  zero_mem' := H.zero_mem
  add_mem' {A B} hA hB := H.add_mem hA hB
  smul_mem' (c : ℤ) {A} hA := by
    change (⟨c • A.toMatrix⟩ : NonSquareRing m n R) ∈ H
    exact H.zsmul_mem hA c
  lie_mem' {A B} hA hB := by
    change (⟨dkStp A.toMatrix B.toMatrix - dkStp B.toMatrix A.toMatrix⟩ : NonSquareRing m n R) ∈ H
    rw [bracket_eq_nonSquareRing_sub]
    exact H.sub_mem (H.mul_mem hA hB) (H.mul_mem hB hA)

@[simp, grind =] theorem mem_lieSubalgebraOfNonUnitalSubring
    (H : NonUnitalSubring (NonSquareRing m n R)) (A : NonSquareLieAlgebra m n R) :
    A ∈ lieSubalgebraOfNonUnitalSubring H ↔ (⟨A.toMatrix⟩ : NonSquareRing m n R) ∈ H := by rfl

/-- A `NonUnitalSubring` of `NonSquareRing m n R` closed under `R`-scalar multiplication gives a
`LieSubalgebra R (NonSquareLieAlgebra m n R)`. -/
def lieSubalgebraOfNonUnitalSubringSMul (H : NonUnitalSubring (NonSquareRing m n R))
    (hsmul : ∀ (c : R) (x : NonSquareRing m n R), x ∈ H → c • x ∈ H) :
    LieSubalgebra R (NonSquareLieAlgebra m n R) :=
  lieSubalgebraOfNonUnitalSubalgebra { H with smul_mem' := fun c _ hx ↦ hsmul c _ hx }

@[simp, grind =] theorem mem_lieSubalgebraOfNonUnitalSubringSMul
    (H : NonUnitalSubring (NonSquareRing m n R))
    (hsmul : ∀ (c : R) (x : NonSquareRing m n R), x ∈ H → c • x ∈ H)
    (A : NonSquareLieAlgebra m n R) :
    A ∈ lieSubalgebraOfNonUnitalSubringSMul H hsmul ↔
      (⟨A.toMatrix⟩ : NonSquareRing m n R) ∈ H := by rfl

/-- A `NonUnitalAlgHom` between `NonSquareRing`s induces a `LieHom` on `NonSquareLieAlgebra`s. -/
def lieHomOfNonUnitalAlgHom (f : NonSquareRing m n R →ₙₐ[R] NonSquareRing m' n' R) :
    NonSquareLieAlgebra m n R →ₗ⁅R⁆ NonSquareLieAlgebra m' n' R where
  toFun A := ⟨(f ⟨A.toMatrix⟩).toMatrix⟩
  map_add' A B := NonSquareLieAlgebra.ext <| by
    have h : (⟨(A + B).toMatrix⟩ : NonSquareRing m n R) = ⟨A.toMatrix⟩ + ⟨B.toMatrix⟩ := rfl
    rw [h, map_add]; rfl
  map_smul' c A := NonSquareLieAlgebra.ext <| by
    have h : (⟨(c • A).toMatrix⟩ : NonSquareRing m n R) = c • ⟨A.toMatrix⟩ :=
      NonSquareRing.ext (by simp)
    rw [h, map_smul]; rfl
  map_lie' {A B} := NonSquareLieAlgebra.ext <| by
    have h : (⟨(⁅A, B⁆).toMatrix⟩ : NonSquareRing m n R) =
        (⟨A.toMatrix⟩ : NonSquareRing m n R) * ⟨B.toMatrix⟩ -
          (⟨B.toMatrix⟩ : NonSquareRing m n R) * ⟨A.toMatrix⟩ := by
      rw [NonSquareLieAlgebra.toMatrix_bracket, bracket_eq_nonSquareRing_sub]
    rw [h, map_sub, map_mul, map_mul]; simp

@[simp, grind =] theorem lieHomOfNonUnitalAlgHom_apply
    (f : NonSquareRing m n R →ₙₐ[R] NonSquareRing m' n' R) (A : NonSquareLieAlgebra m n R) :
    (lieHomOfNonUnitalAlgHom f A).toMatrix = (f ⟨A.toMatrix⟩).toMatrix := by rfl

/-- A `NonUnitalRingHom` between `NonSquareRing`s induces a `ℤ`-Lie homomorphism. -/
def lieHomOfNonUnitalRingHom (f : NonSquareRing m n R →ₙ+* NonSquareRing m' n' R) :
    NonSquareLieAlgebra m n R →ₗ⁅ℤ⁆ NonSquareLieAlgebra m' n' R where
  toFun A := ⟨(f ⟨A.toMatrix⟩).toMatrix⟩
  map_add' A B := NonSquareLieAlgebra.ext <| by
    have h : (⟨(A + B).toMatrix⟩ : NonSquareRing m n R) = ⟨A.toMatrix⟩ + ⟨B.toMatrix⟩ := rfl
    rw [h, map_add]; rfl
  map_smul' (c : ℤ) A := NonSquareLieAlgebra.ext <| by
    have h : (⟨(c • A).toMatrix⟩ : NonSquareRing m n R) = c • ⟨A.toMatrix⟩ :=
      NonSquareRing.ext (by simp)
    rw [h, map_zsmul]; rfl
  map_lie' {A B} := NonSquareLieAlgebra.ext <| by
    have h : (⟨(⁅A, B⁆).toMatrix⟩ : NonSquareRing m n R) =
        (⟨A.toMatrix⟩ : NonSquareRing m n R) * ⟨B.toMatrix⟩ -
          (⟨B.toMatrix⟩ : NonSquareRing m n R) * ⟨A.toMatrix⟩ := by
      rw [NonSquareLieAlgebra.toMatrix_bracket, bracket_eq_nonSquareRing_sub]
    rw [h, map_sub, map_mul, map_mul]; simp

@[simp, grind =] theorem lieHomOfNonUnitalRingHom_apply
    (f : NonSquareRing m n R →ₙ+* NonSquareRing m' n' R) (A : NonSquareLieAlgebra m n R) :
    (lieHomOfNonUnitalRingHom f A).toMatrix = (f ⟨A.toMatrix⟩).toMatrix := by rfl

/-- A ring isomorphism `NonSquareRing m n R ≃+* NonSquareRing m' n' R` induces a `ℤ`-Lie algebra
isomorphism `NonSquareLieAlgebra m n R ≃ₗ⁅ℤ⁆ NonSquareLieAlgebra m' n' R`. -/
def lieEquivOfRingEquiv (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R) :
    NonSquareLieAlgebra m n R ≃ₗ⁅ℤ⁆ NonSquareLieAlgebra m' n' R where
  __ := lieHomOfNonUnitalRingHom (e : NonSquareRing m n R →ₙ+* NonSquareRing m' n' R)
  invFun B := ⟨(e.symm ⟨B.toMatrix⟩).toMatrix⟩
  left_inv A := NonSquareLieAlgebra.ext <| by
    change (e.symm (e ⟨A.toMatrix⟩)).toMatrix = A.toMatrix; rw [e.symm_apply_apply]
  right_inv B := NonSquareLieAlgebra.ext <| by
    change (e (e.symm ⟨B.toMatrix⟩)).toMatrix = B.toMatrix; rw [e.apply_symm_apply]

@[simp, grind =] theorem lieEquivOfRingEquiv_apply
    (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R) (A : NonSquareLieAlgebra m n R) :
    (lieEquivOfRingEquiv e A).toMatrix = (e ⟨A.toMatrix⟩).toMatrix := by rfl
@[simp, grind =] theorem lieEquivOfRingEquiv_symm_apply
    (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R) (B : NonSquareLieAlgebra m' n' R) :
    ((lieEquivOfRingEquiv e).symm B).toMatrix = (e.symm ⟨B.toMatrix⟩).toMatrix := by rfl

/-- An `R`-linear ring isomorphism `NonSquareRing m n R ≃+* NonSquareRing m' n' R` induces an
`R`-Lie algebra isomorphism `NonSquareLieAlgebra m n R ≃ₗ⁅R⁆ NonSquareLieAlgebra m' n' R`. -/
def lieEquivOfLinearRingEquiv (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R)
    (hsmul : ∀ (c : R) (x : NonSquareRing m n R), e (c • x) = c • e x) :
    NonSquareLieAlgebra m n R ≃ₗ⁅R⁆ NonSquareLieAlgebra m' n' R where
  __ := lieHomOfNonUnitalAlgHom
    ({ toFun := e, map_zero' := map_zero e, map_add' := map_add e,
       map_mul' := map_mul e, map_smul' := hsmul } :
      NonSquareRing m n R →ₙₐ[R] NonSquareRing m' n' R)
  invFun B := ⟨(e.symm ⟨B.toMatrix⟩).toMatrix⟩
  left_inv A := NonSquareLieAlgebra.ext <| by
    change (e.symm (e ⟨A.toMatrix⟩)).toMatrix = A.toMatrix; rw [e.symm_apply_apply]
  right_inv B := NonSquareLieAlgebra.ext <| by
    change (e (e.symm ⟨B.toMatrix⟩)).toMatrix = B.toMatrix; rw [e.apply_symm_apply]

@[simp, grind =] theorem lieEquivOfLinearRingEquiv_apply
    (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R)
    (hsmul : ∀ (c : R) (x : NonSquareRing m n R), e (c • x) = c • e x)
    (A : NonSquareLieAlgebra m n R) :
    (lieEquivOfLinearRingEquiv e hsmul A).toMatrix = (e ⟨A.toMatrix⟩).toMatrix := by rfl
@[simp, grind =] theorem lieEquivOfLinearRingEquiv_symm_apply
    (e : NonSquareRing m n R ≃+* NonSquareRing m' n' R)
    (hsmul : ∀ (c : R) (x : NonSquareRing m n R), e (c • x) = c • e x)
    (B : NonSquareLieAlgebra m' n' R) :
    ((lieEquivOfLinearRingEquiv e hsmul).symm B).toMatrix = (e.symm ⟨B.toMatrix⟩).toMatrix := by
  rfl

end RingBridge
end LieAlgebraDef

/-! ### 2. Block-diagonal and Kronecker-identity Lie subalgebras -/

section BlockAndKronSubalgebras

private lemma blockIndex_const {s d : ℕ} (u : Fin s) (i : Fin d) :
    (blockIndex (fun _ : Fin s ↦ d) u i : ℕ) = (finProdFinEquiv (u, i) : ℕ) := by
  have hcard : (Finset.univ.filter (· < u)).card = u.1 := by
    rw [show Finset.univ.filter (· < u) = Finset.Iio u by ext x; simp, Fin.card_Iio]
  simp [val_blockIndex, hcard, finProdFinEquiv]; ring

private lemma dkStp_submatrix_cast_lr {R : Type*} [Semiring R] {m m' n p q q' : ℕ}
    (hm : m' = m) (hq : q' = q)
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R) :
    dkStp (A.submatrix (Fin.cast hm) id) (B.submatrix id (Fin.cast hq)) =
      (dkStp A B).submatrix (Fin.cast hm) (Fin.cast hq) := by
  subst hm hq; rfl

private lemma matBlock_one_const {R : Type*} [Semiring R] {s d : ℕ}
    (h : ∑ _ : Fin s, d = s * d) (u k : Fin s) :
    matBlock (fun _ : Fin s ↦ d) (fun _ : Fin s ↦ d)
      ((1 : Matrix (Fin (s * d)) (Fin (s * d)) R).submatrix (Fin.cast h) (Fin.cast h)) u k =
      if u = k then 1 else 0 := by
  ext r c
  simp only [matBlock_apply, submatrix_apply, Matrix.one_apply]
  have hrow : Fin.cast h (blockIndex (fun _ : Fin s ↦ d) u r) = finProdFinEquiv (u, r) :=
    Fin.ext (blockIndex_const u r)
  have hcol : Fin.cast h (blockIndex (fun _ : Fin s ↦ d) k c) = finProdFinEquiv (k, c) :=
    Fin.ext (blockIndex_const k c)
  simp only [hrow, hcol, finProdFinEquiv.apply_eq_iff_eq]
  by_cases huk : u = k <;> simp [huk, Matrix.one_apply]

private lemma kroneckerReindex_sub_right {m₁ n₁ m₂ n₂ : ℕ} {α : Type*} [Ring α]
    (A : Matrix (Fin m₁) (Fin n₁) α) (B₁ B₂ : Matrix (Fin m₂) (Fin n₂) α) :
    kroneckerReindex A (B₁ - B₂) = kroneckerReindex A B₁ - kroneckerReindex A B₂ := by
  ext i j; simp [mul_sub]

/-- Scaling identity `\Psi_{sa \times sb} = I_s \otimes \Psi_{a \times b}`. -/
theorem bridgeLeft_mul_left (R : Type*) [CommSemiring R] (s a b : ℕ) :
    bridgeLeft (s * a) (s * b) R =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) R) (bridgeLeft a b R) := by
  have ha : ∑ _ : Fin s, a = s * a := by simp
  have hb : ∑ _ : Fin s, b = s * b := by simp
  ext i j
  obtain ⟨⟨u, i₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨v, j₁⟩, rfl⟩ := finProdFinEquiv.surjective j
  have h1 : (bridgeLeft (s * a) (s * b) R) (finProdFinEquiv (u, i₁)) (finProdFinEquiv (v, j₁)) =
      matBlock (fun _ : Fin s ↦ a) (fun _ : Fin s ↦ b)
        (dkStp ((1 : Matrix (Fin (s * a)) (Fin (s * a)) R).submatrix (Fin.cast ha) id)
          ((1 : Matrix (Fin (s * b)) (Fin (s * b)) R).submatrix id (Fin.cast hb)))
        u v i₁ j₁ := by
    rw [matBlock_apply, dkStp_submatrix_cast_lr, submatrix_apply, dkStp_def,
      ← weightedBridgeLeft_def, ← bridgeLeft_def]
    congr 2 <;> exact Fin.ext (blockIndex_const _ _).symm
  rw [h1, dkStp_matBlock, Matrix.sum_apply, kroneckerReindex_apply_finProdFinEquiv,
    Matrix.one_apply]
  have hleft : ∀ k : Fin s,
      matBlock (fun _ : Fin s ↦ a) (fun _ : Fin s ↦ a)
        (((1 : Matrix (Fin (s * a)) (Fin (s * a)) R).submatrix (Fin.cast ha) id).submatrix
          id (Fin.cast ha)) u k = if u = k then 1 else 0 :=
    fun k ↦ matBlock_one_const ha u k
  have hright : ∀ k : Fin s,
      matBlock (fun _ : Fin s ↦ b) (fun _ : Fin s ↦ b)
        (((1 : Matrix (Fin (s * b)) (Fin (s * b)) R).submatrix id (Fin.cast hb)).submatrix
          (Fin.cast hb) id) k v = if k = v then 1 else 0 :=
    fun k ↦ matBlock_one_const hb k v
  simp only [hleft, hright]
  by_cases huv : u = v
  · subst huv; simp only [↓reduceIte, one_mul]
    rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte]
      rw [dkStp_def, ← weightedBridgeLeft_def, ← bridgeLeft_def]
    · intro k _ hku
      rw [ite_eq_right_iff.mpr fun h ↦ (hku h.symm).elim, dkStp_zero_left, Matrix.zero_apply]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · simp only [huv, ↓reduceIte, zero_mul]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases huk : u = k
    · subst huk
      rw [ite_eq_right_iff.mpr fun h ↦ (huv h).elim, dkStp_zero_right, Matrix.zero_apply]
    · rw [ite_eq_right_iff.mpr fun h ↦ (huk h).elim, dkStp_zero_left, Matrix.zero_apply]

/-- Block-diagonal Lie subalgebra `\mathcal{D}_s \le \gl(sa \times sb, F)` whose off-diagonal
`a \times b` blocks vanish. -/
def blockDiagSubalgebra (F : Type*) [CommRing F] (s a b : ℕ) :
    LieSubalgebra F (NonSquareLieAlgebra (s * a) (s * b) F) where
  carrier := {A | ∀ u v : Fin s, u ≠ v → ∀ (i : Fin a) (j : Fin b),
    A.toMatrix (finProdFinEquiv (u, i)) (finProdFinEquiv (v, j)) = 0}
  zero_mem' _ _ _ _ _ := by simp
  add_mem' {A B} hA hB u v huv i j := by simp [hA u v huv i j, hB u v huv i j]
  smul_mem' c {A} hA u v huv i j := by simp [hA u v huv i j]
  lie_mem' {A B} hA hB u v huv i j := by
    have hdk : ∀ X Y : NonSquareLieAlgebra (s * a) (s * b) F,
        (∀ u v : Fin s, u ≠ v → ∀ (i : Fin a) (j : Fin b),
          X.toMatrix (finProdFinEquiv (u, i)) (finProdFinEquiv (v, j)) = 0) →
        (∀ u v : Fin s, u ≠ v → ∀ (i : Fin a) (j : Fin b),
          Y.toMatrix (finProdFinEquiv (u, i)) (finProdFinEquiv (v, j)) = 0) →
        dkStp X.toMatrix Y.toMatrix (finProdFinEquiv (u, i)) (finProdFinEquiv (v, j)) = 0 := by
      intro X Y hX hY
      rw [dkStp_eq_mul_bridgeLeft_mul, bridgeLeft_mul_left, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      obtain ⟨⟨w₁, l₁⟩, rfl⟩ := finProdFinEquiv.surjective l
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      obtain ⟨⟨w₂, k₁⟩, rfl⟩ := finProdFinEquiv.surjective k
      rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply]
      by_cases hw1 : w₁ = v
      · by_cases hw2 : w₂ = v
        · rw [hw2]; simp [hX u v huv i k₁]
        · rw [hw1]; simp [hw2]
      · simp [hY w₁ v hw1 l₁ j]
    simp only [NonSquareLieAlgebra.toMatrix_bracket, Matrix.sub_apply]
    rw [hdk A B hA hB, hdk B A hB hA, sub_zero]

@[simp, grind =] theorem mem_blockDiagSubalgebra {F : Type*} [CommRing F] {s a b : ℕ}
    (A : NonSquareLieAlgebra (s * a) (s * b) F) :
    A ∈ blockDiagSubalgebra F s a b ↔
      ∀ u v : Fin s, u ≠ v → ∀ (i : Fin a) (j : Fin b),
        A.toMatrix (finProdFinEquiv (u, i)) (finProdFinEquiv (v, j)) = 0 := by rfl

/-- The canonical Lie algebra embedding `B \mapsto I_s \otimes B` from `\gl(a \times b, F)` into
`\gl(sa \times sb, F)`. -/
def kronIdLieHom (F : Type*) [CommRing F] (s a b : ℕ) :
    NonSquareLieAlgebra a b F →ₗ⁅F⁆ NonSquareLieAlgebra (s * a) (s * b) F where
  toFun B := ⟨kroneckerReindex (1 : Matrix (Fin s) (Fin s) F) B.toMatrix⟩
  map_add' A B := NonSquareLieAlgebra.ext <| by simp [kroneckerReindex_add_right]
  map_smul' c A := NonSquareLieAlgebra.ext <| by
    change kroneckerReindex 1 (c • A.toMatrix) = c • kroneckerReindex 1 A.toMatrix
    rw [kroneckerReindex_smul]
  map_lie' {A B} := NonSquareLieAlgebra.ext <| by
    have hmul : ∀ {p q r : ℕ} (U : Matrix (Fin p) (Fin q) F) (V : Matrix (Fin q) (Fin r) F),
        kroneckerReindex (1 : Matrix (Fin s) (Fin s) F) (U * V) =
          kroneckerReindex 1 U * kroneckerReindex 1 V := fun U V ↦ by
      rw [← Matrix.mul_one (1 : Matrix (Fin s) (Fin s) F), kroneckerReindex_mul, Matrix.mul_one]
    simp only [NonSquareLieAlgebra.toMatrix_bracket, dkStp_eq_mul_bridgeLeft_mul,
      kroneckerReindex_sub_right, bridgeLeft_mul_left, hmul]

@[simp, grind =] theorem toMatrix_kronIdLieHom (F : Type*) [CommRing F] (s a b : ℕ)
    (B : NonSquareLieAlgebra a b F) :
    (kronIdLieHom F s a b B).toMatrix =
      kroneckerReindex (1 : Matrix (Fin s) (Fin s) F) B.toMatrix := by rfl

/-- Injectivity of `kronIdLieHom` when `s ≠ 0`. -/
theorem kronIdLieHom_injective (F : Type*) [CommRing F] (s a b : ℕ) [NeZero s] :
    Function.Injective (kronIdLieHom F s a b) := by
  intro A B h
  apply NonSquareLieAlgebra.ext; ext i j
  have hij := congrFun (congrFun (congrArg NonSquareLieAlgebra.toMatrix h)
    (finProdFinEquiv (0, i))) (finProdFinEquiv (0, j))
  rw [toMatrix_kronIdLieHom, toMatrix_kronIdLieHom, kroneckerReindex_apply_finProdFinEquiv,
    kroneckerReindex_apply_finProdFinEquiv] at hij
  simpa using hij

/-- Kronecker-identity Lie subalgebra `\mathcal{I}_s = I_s \otimes \gl(a \times b, F)` inside
`\gl(sa \times sb, F)`. -/
def kronIdSubalgebra (F : Type*) [CommRing F] (s a b : ℕ) :
    LieSubalgebra F (NonSquareLieAlgebra (s * a) (s * b) F) :=
  (kronIdLieHom F s a b).range

@[simp, grind =] theorem mem_kronIdSubalgebra {F : Type*} [CommRing F] {s a b : ℕ}
    (A : NonSquareLieAlgebra (s * a) (s * b) F) :
    A ∈ kronIdSubalgebra F s a b ↔
      ∃ B : Matrix (Fin a) (Fin b) F,
        A.toMatrix = kroneckerReindex (1 : Matrix (Fin s) (Fin s) F) B := by
  rw [kronIdSubalgebra, LieHom.mem_range]
  constructor
  · rintro ⟨B, rfl⟩; exact ⟨B.toMatrix, rfl⟩
  · rintro ⟨B, hB⟩; exact ⟨⟨B⟩, NonSquareLieAlgebra.ext hB.symm⟩

/-- Lie algebra isomorphism `\gl(a \times b, F) \simeqₗ⁅F⁆ \mathcal{I}_s`. -/
noncomputable def kronIdLieEquiv (F : Type*) [CommRing F] (s a b : ℕ) [NeZero s] :
    NonSquareLieAlgebra a b F ≃ₗ⁅F⁆ kronIdSubalgebra F s a b :=
  LieEquiv.ofInjective (kronIdLieHom F s a b) (kronIdLieHom_injective F s a b)

@[simp, grind =] theorem kronIdLieEquiv_apply (F : Type*) [CommRing F] (s a b : ℕ) [NeZero s]
    (B : NonSquareLieAlgebra a b F) :
    (kronIdLieEquiv F s a b B : NonSquareLieAlgebra (s * a) (s * b) F) =
      kronIdLieHom F s a b B := by rfl

/-- Inclusion `\mathcal{I}_s \le \mathcal{D}_s` (`Example e5.6`(ii)). -/
theorem kronIdSubalgebra_le_blockDiagSubalgebra (F : Type*) [CommRing F] (s a b : ℕ) :
    kronIdSubalgebra F s a b ≤ blockDiagSubalgebra F s a b := by
  intro A hA u v huv i j
  rw [mem_kronIdSubalgebra] at hA
  rcases hA with ⟨B, hB⟩
  rw [hB, kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply,
    ite_eq_right_iff.mpr fun h ↦ (huv h).elim, zero_mul]

/-- Ambient block-diagonal subalgebra `\mathcal{D}_s \le \gl(m \times n, F)` for `s \mid m`,
`s \mid n`. -/
def blockDiagSubalgebraOfDvd (F : Type*) [CommRing F] {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) : LieSubalgebra F (NonSquareLieAlgebra m n F) :=
  (blockDiagSubalgebra F s (m / s) (n / s)).map
    (NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm) (Nat.mul_div_cancel' hn)).toLieHom

/-- Ambient Kronecker-identity subalgebra `\mathcal{I}_s \le \gl(m \times n, F)` for `s \mid m`,
`s \mid n`. -/
def kronIdSubalgebraOfDvd (F : Type*) [CommRing F] {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) : LieSubalgebra F (NonSquareLieAlgebra m n F) :=
  (kronIdSubalgebra F s (m / s) (n / s)).map
    (NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm) (Nat.mul_div_cancel' hn)).toLieHom

@[simp, grind =] theorem mem_kronIdSubalgebraOfDvd {F : Type*} [CommRing F] {m n s : ℕ}
    (hm : s ∣ m) (hn : s ∣ n) (A : NonSquareLieAlgebra m n F) :
    A ∈ kronIdSubalgebraOfDvd F hm hn ↔
      ∃ B : NonSquareLieAlgebra (m / s) (n / s) F,
        NonSquareLieAlgebra.congr (Nat.mul_div_cancel' hm) (Nat.mul_div_cancel' hn)
          (kronIdLieHom F s (m / s) (n / s) B) = A := by
  rw [kronIdSubalgebraOfDvd, LieSubalgebra.mem_map]
  constructor
  · rintro ⟨X, hX, rfl⟩
    rw [mem_kronIdSubalgebra] at hX
    rcases hX with ⟨B, hB⟩
    exact ⟨⟨B⟩, congrArg _ (NonSquareLieAlgebra.ext hB.symm)⟩
  · rintro ⟨B, rfl⟩
    exact ⟨kronIdLieHom F s (m / s) (n / s) B,
      (mem_kronIdSubalgebra _).mpr ⟨B.toMatrix, rfl⟩, rfl⟩

/-- Inclusion `\mathcal{I}_s \le \mathcal{D}_s` inside `\gl(m \times n, F)`. -/
theorem kronIdSubalgebraOfDvd_le_blockDiagSubalgebraOfDvd (F : Type*) [CommRing F]
    {m n s : ℕ} (hm : s ∣ m) (hn : s ∣ n) :
    kronIdSubalgebraOfDvd F hm hn ≤ blockDiagSubalgebraOfDvd F hm hn := by
  intro A hA
  rw [kronIdSubalgebraOfDvd, LieSubalgebra.mem_map] at hA
  rcases hA with ⟨B, hB, rfl⟩
  rw [blockDiagSubalgebraOfDvd, LieSubalgebra.mem_map]
  exact ⟨B, kronIdSubalgebra_le_blockDiagSubalgebra F s (m / s) (n / s) hB, rfl⟩

/-- Nestedness `\mathcal{I}_{s_2} \le \mathcal{I}_{s_1}` whenever `s_1 \mid s_2` and
`s_2 \mid \gcd(m, n)` (`Example e5.6`(iii)). -/
theorem kronIdSubalgebraOfDvd_le_of_dvd (F : Type*) [CommRing F] {m n s₁ s₂ : ℕ}
    [NeZero s₁] (h₁₂ : s₁ ∣ s₂) (hm₂ : s₂ ∣ m) (hn₂ : s₂ ∣ n) :
    kronIdSubalgebraOfDvd F hm₂ hn₂ ≤
      kronIdSubalgebraOfDvd F (dvd_trans h₁₂ hm₂) (dvd_trans h₁₂ hn₂) := by
  rcases h₁₂ with ⟨k, rfl⟩
  have hm₁ : s₁ ∣ m := dvd_trans (dvd_mul_right s₁ k) hm₂
  have hn₁ : s₁ ∣ n := dvd_trans (dvd_mul_right s₁ k) hn₂
  have ha : k * (m / (s₁ * k)) = m / s₁ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne s₁))
    rw [← mul_assoc, Nat.mul_div_cancel' hm₂, Nat.mul_div_cancel' hm₁]
  have hb : k * (n / (s₁ * k)) = n / s₁ := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne s₁))
    rw [← mul_assoc, Nat.mul_div_cancel' hn₂, Nat.mul_div_cancel' hn₁]
  intro A hA
  rw [kronIdSubalgebraOfDvd, LieSubalgebra.mem_map] at hA
  rcases hA with ⟨B₀, hB₀, rfl⟩
  rw [mem_kronIdSubalgebra] at hB₀
  rcases hB₀ with ⟨B, hB⟩
  let C : Matrix (Fin (m / s₁)) (Fin (n / s₁)) F :=
    Matrix.reindex (finCongr ha) (finCongr hb)
      (kroneckerReindex (1 : Matrix (Fin k) (Fin k) F) B)
  rw [kronIdSubalgebraOfDvd, LieSubalgebra.mem_map]
  refine ⟨⟨kroneckerReindex (1 : Matrix (Fin s₁) (Fin s₁) F) C⟩,
    (mem_kronIdSubalgebra _).mpr ⟨C, rfl⟩, NonSquareLieAlgebra.ext ?_⟩
  simp only [LieEquiv.coe_toLieHom, NonSquareLieAlgebra.congr_apply, hB]
  ext i j
  simp only [C, Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  obtain ⟨⟨q₁, r₁⟩, hq₁⟩ := finProdFinEquiv.surjective (Fin.cast (Nat.mul_div_cancel' hm₂).symm i)
  obtain ⟨⟨q₂, r₂⟩, hq₂⟩ := finProdFinEquiv.surjective (Fin.cast (Nat.mul_div_cancel' hn₂).symm j)
  obtain ⟨⟨u₁, t₁⟩, hu₁⟩ := finProdFinEquiv.surjective q₁
  obtain ⟨⟨u₂, t₂⟩, hu₂⟩ := finProdFinEquiv.surjective q₂
  have hi₁ : Fin.cast (Nat.mul_div_cancel' hm₁).symm i =
      finProdFinEquiv (u₁, Fin.cast ha (finProdFinEquiv (t₁, r₁))) := by
    apply Fin.ext
    have hq := congrArg Fin.val hq₁
    have hu := congrArg Fin.val hu₁
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_cast] at hq hu ⊢
    rw [← hq, ← hu, ← ha]; ring
  have hj₁ : Fin.cast (Nat.mul_div_cancel' hn₁).symm j =
      finProdFinEquiv (u₂, Fin.cast hb (finProdFinEquiv (t₂, r₂))) := by
    apply Fin.ext
    have hq := congrArg Fin.val hq₂
    have hu := congrArg Fin.val hu₂
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_cast] at hq hu ⊢
    rw [← hq, ← hu, ← hb]; ring
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : Fin a), Fin.cast h.symm (Fin.cast h x) = x :=
    fun h x ↦ by subst h; rfl
  rw [← hq₁, ← hq₂, hi₁, hj₁, kroneckerReindex_apply_finProdFinEquiv,
    kroneckerReindex_apply_finProdFinEquiv]
  simp only [Matrix.submatrix_apply, finCongr_apply, hcast ha, hcast hb,
    kroneckerReindex_apply_finProdFinEquiv, ← hu₁, ← hu₂, Matrix.one_apply,
    finProdFinEquiv.apply_eq_iff_eq]
  by_cases h1 : u₁ = u₂ <;> by_cases h2 : t₁ = t₂ <;> simp [h1, h2]

/-- At `s = 1`, `kronIdSubalgebraOfDvd` equals `⊤`. -/
theorem kronIdSubalgebraOfDvd_one_eq_top (F : Type*) [CommRing F] (m n : ℕ) :
    kronIdSubalgebraOfDvd F (one_dvd m) (one_dvd n) = ⊤ := by
  rw [eq_top_iff]; intro A _
  rw [kronIdSubalgebraOfDvd, LieSubalgebra.mem_map]
  let B : Matrix (Fin (m / 1)) (Fin (n / 1)) F :=
    Matrix.reindex (finCongr (Nat.div_one m).symm) (finCongr (Nat.div_one n).symm) A.toMatrix
  refine ⟨⟨kroneckerReindex (1 : Matrix (Fin 1) (Fin 1) F) B⟩,
    (mem_kronIdSubalgebra _).mpr ⟨B, rfl⟩, NonSquareLieAlgebra.ext ?_⟩
  ext i j
  simp only [LieEquiv.coe_toLieHom, NonSquareLieAlgebra.congr_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, finCongr_symm, finCongr_apply]
  have hi : Fin.cast (Nat.mul_div_cancel' (one_dvd m)).symm i =
      finProdFinEquiv (0, Fin.cast (Nat.div_one m).symm i) := by ext; simp [finProdFinEquiv]
  have hj : Fin.cast (Nat.mul_div_cancel' (one_dvd n)).symm j =
      finProdFinEquiv (0, Fin.cast (Nat.div_one n).symm j) := by ext; simp [finProdFinEquiv]
  rw [hi, hj, kroneckerReindex_apply_finProdFinEquiv]
  simp [B]

end BlockAndKronSubalgebras

/-! ### 3. Column stacking, adjoint matrix, Killing form, and Example 5.9 -/

section KillingFormSection

/-- Column-stacking linear equivalence `V_c : Matrix (Fin m) (Fin n) F ≃ₗ[F] (Fin (n * m) → F)`,
placing column `j`, row `i` at index `finProdFinEquiv (j, i)`. -/
def colStackEquiv (m n : ℕ) (F : Type*) [CommSemiring F] :
    Matrix (Fin m) (Fin n) F ≃ₗ[F] (Fin (n * m) → F) where
  toFun Z k := Z (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (j, i))
  left_inv Z := by ext i j; simp
  right_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `colStackEquiv`. -/
theorem colStackEquiv_def (m n : ℕ) (F : Type*) [CommSemiring F] (Z : Matrix (Fin m) (Fin n) F) :
    colStackEquiv m n F Z = fun k ↦ Z (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by
  rfl

@[simp, grind =] theorem colStackEquiv_apply (m n : ℕ) (F : Type*) [CommSemiring F]
    (Z : Matrix (Fin m) (Fin n) F) (k : Fin (n * m)) :
    colStackEquiv m n F Z k = Z (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := by rfl

@[simp, grind =] theorem colStackEquiv_symm_apply (m n : ℕ) (F : Type*) [CommSemiring F]
    (v : Fin (n * m) → F) (i : Fin m) (j : Fin n) :
    (colStackEquiv m n F).symm v i j = v (finProdFinEquiv (j, i)) := by rfl

/-- Column-stacking evaluation at `(j, i)`. -/
theorem colStackEquiv_finProdFinEquiv {m n : ℕ} {F : Type*} [CommSemiring F]
    (Z : Matrix (Fin m) (Fin n) F) (j : Fin n) (i : Fin m) :
    colStackEquiv m n F Z (finProdFinEquiv (j, i)) = Z i j := by simp

/-- Left matrix multiplication under column stacking: `V_c(AZ) = (I_n \otimes A) V_c(Z)`
(`(5.11)`). -/
theorem colStackEquiv_mul_left {p m n : ℕ} {F : Type*} [CommSemiring F]
    (A : Matrix (Fin p) (Fin m) F) (Z : Matrix (Fin m) (Fin n) F) :
    colStackEquiv p n F (A * Z) =
      kroneckerReindex (1 : Matrix (Fin n) (Fin n) F) A *ᵥ colStackEquiv m n F Z := by
  ext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [colStackEquiv_finProdFinEquiv, Matrix.mul_apply, mulVec, dotProduct,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [colStackEquiv_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv,
      Matrix.one_apply_eq, one_mul]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_ne hj'.symm, zero_mul, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Right matrix multiplication under column stacking: `V_c(ZB) = (B^T \otimes I_m) V_c(Z)`
(`(5.11)`). -/
theorem colStackEquiv_mul_right {m n q : ℕ} {F : Type*} [CommSemiring F]
    (Z : Matrix (Fin m) (Fin n) F) (B : Matrix (Fin n) (Fin q) F) :
    colStackEquiv m q F (Z * B) =
      kroneckerReindex Bᵀ (1 : Matrix (Fin m) (Fin m) F) *ᵥ colStackEquiv m n F Z := by
  ext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [colStackEquiv_finProdFinEquiv, Matrix.mul_apply, mulVec, dotProduct,
    ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [colStackEquiv_finProdFinEquiv, kroneckerReindex_apply_finProdFinEquiv,
      Matrix.one_apply_eq, mul_one, Matrix.transpose_apply, mul_comm]
  · intro i' _ hi'
    rw [kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply_ne hi'.symm, mul_zero, zero_mul]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- The `(nm) \times (nm)` adjoint matrix
`\ad_X = I_n \otimes (X \Psi_{n\times m}) - (X^T \Psi_{m\times n}) \otimes I_m`. -/
def adMatrix {m n : ℕ} {F : Type*} [CommRing F] (X : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin (n * m)) (Fin (n * m)) F :=
  kroneckerReindex (1 : Matrix (Fin n) (Fin n) F) (X * bridgeLeft n m F) -
    kroneckerReindex (Xᵀ * bridgeLeft m n F) (1 : Matrix (Fin m) (Fin m) F)

/-- Definitional expansion of `adMatrix`. -/
theorem adMatrix_def {m n : ℕ} {F : Type*} [CommRing F] (X : Matrix (Fin m) (Fin n) F) :
    adMatrix X =
      kroneckerReindex (1 : Matrix (Fin n) (Fin n) F) (X * bridgeLeft n m F) -
        kroneckerReindex (Xᵀ * bridgeLeft m n F) (1 : Matrix (Fin m) (Fin m) F) := by rfl

private lemma adMatrix_apply {m n : ℕ} {F : Type*} [CommRing F]
    (X : Matrix (Fin m) (Fin n) F) (i j : Fin (n * m)) :
    adMatrix X i j =
      (if i.divNat = j.divNat then (X * bridgeLeft n m F) i.modNat j.modNat else 0) -
        (if i.modNat = j.modNat then (Xᵀ * bridgeLeft m n F) i.divNat j.divNat else 0) := by
  simp [adMatrix_def, Matrix.one_apply]

@[simp, grind =] theorem adMatrix_zero {m n : ℕ} {F : Type*} [CommRing F] :
    adMatrix (0 : Matrix (Fin m) (Fin n) F) = 0 := by simp [adMatrix_def]

@[simp, grind =] theorem adMatrix_add {m n : ℕ} {F : Type*} [CommRing F]
    (X Y : Matrix (Fin m) (Fin n) F) : adMatrix (X + Y) = adMatrix X + adMatrix Y := by
  simp only [adMatrix_def, Matrix.add_mul, Matrix.transpose_add, kroneckerReindex_add_left,
    kroneckerReindex_add_right]
  abel

@[simp, grind =] theorem adMatrix_smul {m n : ℕ} {F : Type*} [CommRing F]
    (c : F) (X : Matrix (Fin m) (Fin n) F) : adMatrix (c • X) = c • adMatrix X := by
  simp only [adMatrix_def, Matrix.smul_mul, Matrix.transpose_smul, kroneckerReindex_smul,
    smul_kroneckerReindex, smul_sub]

@[simp, grind =] theorem adMatrix_neg {m n : ℕ} {F : Type*} [CommRing F]
    (X : Matrix (Fin m) (Fin n) F) : adMatrix (-X) = -adMatrix X := by
  rw [← neg_one_smul F X, adMatrix_smul, neg_one_smul]

/-- Map compatibility for `adMatrix` under any ring homomorphism. -/
theorem map_adMatrix {m n : ℕ} {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X : Matrix (Fin m) (Fin n) R) : (adMatrix X).map f = adMatrix (X.map f) := by
  ext i j
  obtain ⟨⟨u₁, v₁⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨u₂, v₂⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [adMatrix_def, Matrix.map_apply, Matrix.sub_apply,
    kroneckerReindex_apply_finProdFinEquiv, Matrix.one_apply, map_sub, map_mul, apply_ite f,
    map_one, map_zero, Matrix.mul_apply, map_sum, Matrix.transpose_apply]
  rw [← map_bridgeLeft f n m, ← map_bridgeLeft f m n]
  simp [Matrix.map_apply]

/-- Column-stacked adjoint action: `V_c([X, Z]_\ttimes) = \ad_X V_c(Z)`. -/
theorem colStack_ad_eq {m n : ℕ} {F : Type*} [CommRing F]
    (X Z : NonSquareLieAlgebra m n F) :
    colStackEquiv m n F (⁅X, Z⁆).toMatrix =
      adMatrix X.toMatrix *ᵥ colStackEquiv m n F Z.toMatrix := by
  rw [NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft, map_sub,
    colStackEquiv_mul_left (X.toMatrix * bridgeLeft n m F) Z.toMatrix,
    Matrix.mul_assoc, colStackEquiv_mul_right Z.toMatrix (bridgeLeft n m F * X.toMatrix),
    Matrix.transpose_mul, transpose_bridgeLeft, adMatrix_def, Matrix.sub_mulVec]

/-- Killing form trace formula (`Prop p5.8`, corrected `(5.10)` with `I_m` on both factors):
`(X, Y) = \trace(\ad_X \ad_Y)`. -/
theorem killingForm_eq_trace {m n : ℕ} {F : Type*} [CommRing F]
    (X Y : NonSquareLieAlgebra m n F) :
    killingForm F (NonSquareLieAlgebra m n F) X Y =
      Matrix.trace (adMatrix X.toMatrix * adMatrix Y.toMatrix) := by
  let e : NonSquareLieAlgebra m n F ≃ₗ[F] (Fin (n * m) → F) :=
    NonSquareLieAlgebra.linearEquivMatrix.trans (colStackEquiv m n F)
  have had : ∀ U : NonSquareLieAlgebra m n F,
      e.conj (LieAlgebra.ad F (NonSquareLieAlgebra m n F) U) =
        Matrix.toLin' (adMatrix U.toMatrix) := by
    intro U
    refine LinearMap.ext fun v ↦ ?_
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LieAlgebra.ad_apply, Matrix.toLin'_apply]
    simpa [e] using colStack_ad_eq U (e.symm v)
  have hcomp : e.conj (LieAlgebra.ad F (NonSquareLieAlgebra m n F) X ∘ₗ
      LieAlgebra.ad F (NonSquareLieAlgebra m n F) Y) =
      e.conj (LieAlgebra.ad F (NonSquareLieAlgebra m n F) X) ∘ₗ
        e.conj (LieAlgebra.ad F (NonSquareLieAlgebra m n F) Y) := by
    refine LinearMap.ext fun v ↦ ?_
    simp [LinearEquiv.conj_apply]
  rw [killingForm_apply_apply, ← LinearMap.trace_conj' _ e, hcomp, had X, had Y,
    ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]

section Example59

private def exMatA : Matrix (Fin 2) (Fin 3) ℤ := !![1, 0, -1; 0, 1, 1]
private def exMatB : Matrix (Fin 2) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1]
private def exMatC : Matrix (Fin 2) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0]

/-- Example 5.9 matrix `A \in \gl(2 \times 3, F)`. -/
def exA (F : Type*) [CommRing F] : NonSquareLieAlgebra 2 3 F := ⟨exMatA.map (Int.castRingHom F)⟩
/-- Example 5.9 matrix `B \in \gl(2 \times 3, F)`. -/
def exB (F : Type*) [CommRing F] : NonSquareLieAlgebra 2 3 F := ⟨exMatB.map (Int.castRingHom F)⟩
/-- Example 5.9 matrix `C \in \gl(2 \times 3, F)`. -/
def exC (F : Type*) [CommRing F] : NonSquareLieAlgebra 2 3 F := ⟨exMatC.map (Int.castRingHom F)⟩

private lemma bridgeLeft_three_two_int : bridgeLeft 3 2 ℤ = !![2, 0; 1, 1; 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> rw [bridgeLeft_apply_eq_card] <;> decide

private lemma bridgeLeft_two_three_int : bridgeLeft 2 3 ℤ = !![2, 1, 0; 0, 1, 2] := by
  rw [← transpose_bridgeLeft, bridgeLeft_three_two_int]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit bridge matrix `\Psi_{3 \times 2}` (`Example e5.9`). -/
theorem bridgeLeft_three_two (R : Type*) [CommRing R] :
    bridgeLeft 3 2 R = !![2, 0; 1, 1; 0, 2] := by
  rw [← map_bridgeLeft (Int.castRingHom R), bridgeLeft_three_two_int]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit bridge matrix `\Psi_{2 \times 3}`. -/
theorem bridgeLeft_two_three (R : Type*) [CommRing R] :
    bridgeLeft 2 3 R = !![2, 1, 0; 0, 1, 2] := by
  rw [← map_bridgeLeft (Int.castRingHom R), bridgeLeft_two_three_int]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma adMatrix_exMatA_int : adMatrix exMatA =
    !![0, -2, -1, 0, 0, 0; 1, 1, 0, -1, 0, 0; 0, 0, 1, -2, -2, 0;
       0, 0, 1, 2, 0, -2; 2, 0, 0, 0, 0, -2; 0, 2, 0, 0, 1, 1] := by
  ext i j
  rw [adMatrix_apply, bridgeLeft_three_two_int, bridgeLeft_two_three_int]
  fin_cases i <;> fin_cases j <;> decide

private lemma adMatrix_exMatB_int : adMatrix exMatB =
    !![1, 1, 1, 0, 2, 0; -2, 2, 0, 1, 0, 2; -2, 0, 0, 1, 0, 0;
       0, -2, -2, 1, 0, 0; 0, 0, -1, 0, -1, 1; 0, 0, 0, -1, -2, 0] := by
  ext i j
  rw [adMatrix_apply, bridgeLeft_three_two_int, bridgeLeft_two_three_int]
  fin_cases i <;> fin_cases j <;> decide

private lemma adMatrix_exMatC_int : adMatrix exMatC =
    !![0, 2, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 0, 0, -1, 2, -2, 0;
       0, 0, 1, 0, 0, -2; -2, 0, -1, 0, 0, 2; 0, -2, 0, -1, 1, 1] := by
  ext i j
  rw [adMatrix_apply, bridgeLeft_three_two_int, bridgeLeft_two_three_int]
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit `6 \times 6` adjoint matrix `\ad_A` (with corrected `(3, 3)` entry `2`). -/
theorem adMatrix_exA (F : Type*) [CommRing F] :
    adMatrix (exA F).toMatrix =
      !![0, -2, -1, 0, 0, 0; 1, 1, 0, -1, 0, 0; 0, 0, 1, -2, -2, 0;
         0, 0, 1, 2, 0, -2; 2, 0, 0, 0, 0, -2; 0, 2, 0, 0, 1, 1] := by
  change adMatrix (exMatA.map (Int.castRingHom F)) = _
  rw [← map_adMatrix, adMatrix_exMatA_int]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `6 \times 6` adjoint matrix `\ad_B` (`Example e5.9`). -/
theorem adMatrix_exB (F : Type*) [CommRing F] :
    adMatrix (exB F).toMatrix =
      !![1, 1, 1, 0, 2, 0; -2, 2, 0, 1, 0, 2; -2, 0, 0, 1, 0, 0;
         0, -2, -2, 1, 0, 0; 0, 0, -1, 0, -1, 1; 0, 0, 0, -1, -2, 0] := by
  change adMatrix (exMatB.map (Int.castRingHom F)) = _
  rw [← map_adMatrix, adMatrix_exMatB_int]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit `6 \times 6` adjoint matrix `\ad_C` (`Example e5.9`). -/
theorem adMatrix_exC (F : Type*) [CommRing F] :
    adMatrix (exC F).toMatrix =
      !![0, 2, 0, 0, 0, 0; 1, 1, 0, 0, 0, 0; 0, 0, -1, 2, -2, 0;
         0, 0, 1, 0, 0, -2; -2, 0, -1, 0, 0, 2; 0, -2, 0, -1, 1, 1] := by
  change adMatrix (exMatC.map (Int.castRingHom F)) = _
  rw [← map_adMatrix, adMatrix_exMatC_int]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma killingForm_int_lift (F : Type*) [CommRing F]
    (X Y : Matrix (Fin 2) (Fin 3) ℤ) (k : ℤ)
    (hk : Matrix.trace (adMatrix X * adMatrix Y) = k) :
    killingForm F (NonSquareLieAlgebra 2 3 F)
      ⟨X.map (Int.castRingHom F)⟩ ⟨Y.map (Int.castRingHom F)⟩ = (k : F) := by
  rw [killingForm_eq_trace, ← map_adMatrix (Int.castRingHom F) X,
    ← map_adMatrix (Int.castRingHom F) Y, ← Matrix.map_mul,
    ← AddMonoidHom.map_trace (Int.castRingHom F), hk]
  simp

/-- Verification of all Killing form values and identities in `Example e5.9` (`(5.1001)`,
`(5.1101)`, `(5.12)`) over any commutative ring `F`. -/
theorem example_5_9_killingForm (F : Type*) [CommRing F] :
    killingForm F (NonSquareLieAlgebra 2 3 F) (exA F) (exB F) = 35 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) (exB F) (exA F) = 35 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) (exA F) (exC F) = 5 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) (exB F) (exC F) = -11 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) (exA F + exB F) (exC F) = -6 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) ⁅exA F, exB F⁆ (exC F) = -60 ∧
    killingForm F (NonSquareLieAlgebra 2 3 F) (exB F) ⁅exA F, exC F⁆ = 60 := by
  have hAB : Matrix.trace (adMatrix exMatA * adMatrix exMatB) = 35 := by
    rw [adMatrix_exMatA_int, adMatrix_exMatB_int]; decide
  have hBA : Matrix.trace (adMatrix exMatB * adMatrix exMatA) = 35 := by
    rw [adMatrix_exMatB_int, adMatrix_exMatA_int]; decide
  have hAC : Matrix.trace (adMatrix exMatA * adMatrix exMatC) = 5 := by
    rw [adMatrix_exMatA_int, adMatrix_exMatC_int]; decide
  have hBC : Matrix.trace (adMatrix exMatB * adMatrix exMatC) = -11 := by
    rw [adMatrix_exMatB_int, adMatrix_exMatC_int]; decide
  have hABC : Matrix.trace (adMatrix (exMatA + exMatB) * adMatrix exMatC) = -6 := by
    rw [adMatrix_add, adMatrix_exMatA_int, adMatrix_exMatB_int, adMatrix_exMatC_int]; decide
  let brAB : Matrix (Fin 2) (Fin 3) ℤ :=
    exMatA * bridgeLeft 3 2 ℤ * exMatB - exMatB * bridgeLeft 3 2 ℤ * exMatA
  let brAC : Matrix (Fin 2) (Fin 3) ℤ :=
    exMatA * bridgeLeft 3 2 ℤ * exMatC - exMatC * bridgeLeft 3 2 ℤ * exMatA
  have hbrAB : Matrix.trace (adMatrix brAB * adMatrix exMatC) = -60 := by
    have hbr : brAB = !![1, 1, -2; -1, -1, -1] := by
      dsimp [brAB]; rw [bridgeLeft_three_two_int]; ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hbr, Matrix.trace, adMatrix_exMatC_int]
    simp only [Matrix.diag_apply, Matrix.mul_apply, adMatrix_apply,
      bridgeLeft_three_two_int, bridgeLeft_two_three_int]
    decide
  have hbrAC : Matrix.trace (adMatrix exMatB * adMatrix brAC) = 60 := by
    have hbr : brAC = !![0, -4, 0; -1, 2, 1] := by
      dsimp [brAC]; rw [bridgeLeft_three_two_int]; ext i j; fin_cases i <;> fin_cases j <;> decide
    rw [hbr, Matrix.trace, adMatrix_exMatB_int]
    simp only [Matrix.diag_apply, Matrix.mul_apply, adMatrix_apply,
      bridgeLeft_three_two_int, bridgeLeft_two_three_int]
    decide
  have heq1 : (exA F + exB F) = ⟨(exMatA + exMatB).map (Int.castRingHom F)⟩ := by
    apply NonSquareLieAlgebra.ext; ext i j; simp [exA, exB]
  have heq2 : ⁅exA F, exB F⁆ = ⟨brAB.map (Int.castRingHom F)⟩ := by
    apply NonSquareLieAlgebra.ext
    rw [NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft,
      ← map_bridgeLeft (Int.castRingHom F) 3 2]
    ext i j
    simp [exA, exB, brAB, Matrix.mul_apply]
  have heq3 : ⁅exA F, exC F⁆ = ⟨brAC.map (Int.castRingHom F)⟩ := by
    apply NonSquareLieAlgebra.ext
    rw [NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft,
      ← map_bridgeLeft (Int.castRingHom F) 3 2]
    ext i j
    simp [exA, exC, brAC, Matrix.mul_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [exA, exB] using killingForm_int_lift F exMatA exMatB 35 hAB
  · simpa [exA, exB] using killingForm_int_lift F exMatB exMatA 35 hBA
  · simpa [exA, exC] using killingForm_int_lift F exMatA exMatC 5 hAC
  · simpa [exB, exC] using killingForm_int_lift F exMatB exMatC (-11) hBC
  · rw [heq1]; simpa [exC] using killingForm_int_lift F (exMatA + exMatB) exMatC (-6) hABC
  · rw [heq2]; simpa [exC] using killingForm_int_lift F brAB exMatC (-60) hbrAB
  · rw [heq3]; simpa [exB] using killingForm_int_lift F exMatB brAC 60 hbrAC

end Example59
end KillingFormSection

/-! ### 4. Center of `gl(m × n, F)`, errata witnesses, vector fields, and Appendix-2 -/

section CenterAndAppendix2

/-- Center characterization via bridge matrix commutation: `A \in Z(\gl(m \times n, F))` iff
`(A \Psi_{n\times m}) X = X (\Psi_{n\times m} A)` for all `X \in M_{m \times n}(F)`. -/
theorem mem_center_iff_commute_bridgeLeft {m n : ℕ} {F : Type*} [CommRing F]
    (A : NonSquareLieAlgebra m n F) :
    A ∈ LieAlgebra.center F (NonSquareLieAlgebra m n F) ↔
      ∀ X : Matrix (Fin m) (Fin n) F,
        A.toMatrix * bridgeLeft n m F * X = X * (bridgeLeft n m F * A.toMatrix) := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h X
    have h0 := congrArg NonSquareLieAlgebra.toMatrix (h ⟨X⟩)
    rw [NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft, NonSquareLieAlgebra.toMatrix_zero,
      sub_eq_zero, Matrix.mul_assoc] at h0
    exact h0.symm
  · intro h X
    apply NonSquareLieAlgebra.ext
    rw [NonSquareLieAlgebra.toMatrix_bracket_eq_mul_bridgeLeft, NonSquareLieAlgebra.toMatrix_zero,
      sub_eq_zero, Matrix.mul_assoc]
    exact (h X.toMatrix).symm

private lemma commute_single_eq_scalar {m n : ℕ} [NeZero m] [NeZero n] {F : Type*} [CommRing F]
    (L : Matrix (Fin m) (Fin m) F) (R : Matrix (Fin n) (Fin n) F)
    (h : ∀ X : Matrix (Fin m) (Fin n) F, L * X = X * R) :
    ∃ c : F, L = c • (1 : Matrix (Fin m) (Fin m) F) ∧
      R = c • (1 : Matrix (Fin n) (Fin n) F) := by
  have hentry : ∀ (i i' : Fin m) (j j' : Fin n),
      (if j' = j then L i' i else 0) = (if i' = i then R j j' else 0) := by
    intro i i' j j'
    have hX := congrFun (congrFun (h (Matrix.single i j 1)) i') j'
    simp only [Matrix.mul_apply, Matrix.single_apply] at hX
    rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [hk.symm])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)] at hX
    simpa [eq_comm] using hX
  refine ⟨R 0 0, ?_, ?_⟩
  · ext i' i
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hii : i' = i
    · subst hii
      have h0 := hentry i' i' 0 0
      simp only [↓reduceIte] at h0
      simp [h0]
    · have h0 := hentry i i' 0 0
      simp only [↓reduceIte, hii] at h0
      simp [hii, h0]
  · ext j j'
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hjj : j = j'
    · subst hjj
      have h3 := hentry 0 0 j j
      simp only [↓reduceIte] at h3
      have hR0 : R 0 0 = L 0 0 := (hentry 0 0 0 0).symm
      rw [hR0, ← h3]; simp
    · have h0 := hentry 0 0 j j'
      simp only [↓reduceIte, Ne.symm hjj] at h0
      simp [hjj, ← h0]

/-- Rigorous proof that `Z(\gl(m \times n, F)) = \{0\}` whenever `m \neq n`, `m, n \neq 0`, over
any characteristic-zero field `F` (`(10.7)`, `Example e10.2`(iii)). -/
theorem center_eq_bot_of_ne {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≠ n)
    (F : Type*) [Field F] [CharZero F] :
    LieAlgebra.center F (NonSquareLieAlgebra m n F) = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [LieSubmodule.mem_bot]
  have hcomm := (mem_center_iff_commute_bridgeLeft A).mp hA
  obtain ⟨c, hL, hR⟩ := commute_single_eq_scalar (A.toMatrix * bridgeLeft n m F)
    (bridgeLeft n m F * A.toMatrix) hcomm
  have htr : Matrix.trace (A.toMatrix * bridgeLeft n m F) =
      Matrix.trace (bridgeLeft n m F * A.toMatrix) := Matrix.trace_mul_comm _ _
  rw [hL, hR, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_one,
    Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at htr
  have hc : c = 0 := by
    have hsub : ((m : F) - (n : F)) * c = 0 := by
      rw [sub_mul, mul_comm (m : F) c, mul_comm (n : F) c, sub_eq_zero]
      exact htr
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))
  subst hc
  rw [zero_smul] at hL hR
  have hmat : A.toMatrix = 0 := by
    rcases le_total m n with hle | hle
    · obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_le (F := F) hle
      have hmul : (u : Matrix (Fin m) (Fin m) F) * A.toMatrix = 0 := by
        rw [hu, Matrix.mul_assoc, hR, Matrix.mul_zero]
      have hinv := congrArg (((u⁻¹ : (Matrix (Fin m) (Fin m) F)ˣ) :
          Matrix (Fin m) (Fin m) F) * ·) hmul
      rw [← Matrix.mul_assoc, u.inv_mul, Matrix.one_mul, Matrix.mul_zero] at hinv
      exact hinv
    · obtain ⟨u, hu⟩ := isUnit_bridgeLeft_mul_self_of_ge (F := F) hle
      have hmul : A.toMatrix * (u : Matrix (Fin n) (Fin n) F) = 0 := by
        rw [hu, ← Matrix.mul_assoc, hL, Matrix.zero_mul]
      have hinv := congrArg (· * ((u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ) :
          Matrix (Fin n) (Fin n) F)) hmul
      rw [Matrix.mul_assoc, u.mul_inv, Matrix.mul_one, Matrix.zero_mul] at hinv
      exact hinv
  exact NonSquareLieAlgebra.ext hmat

/-- Scalar matrices `F \cdot I_n` lie in the center of `\gl(n \times n, F)` (`n \neq 0`). -/
theorem one_mem_center_square {n : ℕ} [NeZero n] (F : Type*) [CommRing F] :
    (⟨(1 : Matrix (Fin n) (Fin n) F)⟩ : NonSquareLieAlgebra n n F) ∈
      LieAlgebra.center F (NonSquareLieAlgebra n n F) := by
  rw [mem_center_iff_commute_bridgeLeft]; intro X; simp [bridgeLeft_self]

/-- Exact characterization of the square-case center:
`Z(\gl(n \times n, F)) = F \cdot I_n` for `n \neq 0` (`Example e10.2`(i) erratum). -/
theorem center_square_eq_span_one {n : ℕ} [NeZero n] (F : Type*) [CommRing F] :
    (LieAlgebra.center F (NonSquareLieAlgebra n n F) :
        Submodule F (NonSquareLieAlgebra n n F)) =
      Submodule.span F {⟨(1 : Matrix (Fin n) (Fin n) F)⟩} := by
  apply le_antisymm
  · intro A hA
    have hcomm := (mem_center_iff_commute_bridgeLeft A).mp hA
    simp only [bridgeLeft_self, Matrix.mul_one, Matrix.one_mul] at hcomm
    obtain ⟨c, hL, _⟩ := commute_single_eq_scalar A.toMatrix A.toMatrix hcomm
    rw [Submodule.mem_span_singleton]
    exact ⟨c, NonSquareLieAlgebra.ext (by simpa using hL.symm)⟩
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact one_mem_center_square F

/-- Disproof of `(10.2)` (`Example e10.2`(i)): for `n \neq 0` and nontrivial `F`,
`Z(\gl(n \times n, F)) \neq \bot`. -/
theorem center_square_ne_bot {n : ℕ} [NeZero n] (F : Type*) [CommRing F] [Nontrivial F] :
    LieAlgebra.center F (NonSquareLieAlgebra n n F) ≠ ⊥ := by
  intro hbot
  have h1 := one_mem_center_square (n := n) F
  rw [hbot, LieSubmodule.mem_bot] at h1
  have h00 := congrFun (congrFun (congrArg NonSquareLieAlgebra.toMatrix h1) 0) 0
  simp at h00

/-- Dimension of the square-case center `Z(\gl(n \times n, F))` is `1` for `n \neq 0`. -/
theorem finrank_center_square {n : ℕ} [NeZero n] (F : Type*) [Field F] :
    Module.finrank F (LieAlgebra.center F (NonSquareLieAlgebra n n F)) = 1 := by
  have hsub : (LieAlgebra.center F (NonSquareLieAlgebra n n F) :
      Submodule F (NonSquareLieAlgebra n n F)) =
      Submodule.span F {⟨(1 : Matrix (Fin n) (Fin n) F)⟩} := center_square_eq_span_one F
  change Module.finrank F
    (LieAlgebra.center F (NonSquareLieAlgebra n n F) :
      Submodule F (NonSquareLieAlgebra n n F)) = 1
  rw [hsub]
  refine finrank_span_singleton fun h0 ↦ ?_
  have h00 := congrFun (congrFun (congrArg NonSquareLieAlgebra.toMatrix h0) 0) 0
  simp at h00

section SquareCenterMatrix
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Direct matrix-level witness for `Example e10.2`(i): `1 \in Z(\gl(n, F))`. -/
theorem one_mem_center_squareMatrix {n : ℕ} (F : Type*) [CommRing F] :
    (1 : Matrix (Fin n) (Fin n) F) ∈ LieAlgebra.center F (Matrix (Fin n) (Fin n) F) := by
  rw [LieModule.mem_maxTrivSubmodule]; intro X
  change X * (1 : Matrix (Fin n) (Fin n) F) - 1 * X = 0; simp

/-- Direct matrix-level disproof of `(10.2)`: `Z(\gl(n, F)) \neq \bot` for `n \neq 0`. -/
theorem center_squareMatrix_ne_bot {n : ℕ} [NeZero n] (F : Type*) [CommRing F] [Nontrivial F] :
    LieAlgebra.center F (Matrix (Fin n) (Fin n) F) ≠ ⊥ := by
  intro hbot
  have h1 := one_mem_center_squareMatrix (n := n) F
  rw [hbot, LieSubmodule.mem_bot] at h1
  have h00 := congrFun (congrFun h1 0) 0
  simp at h00

end SquareCenterMatrix

section Remark103Witness

/-- Center of `\gl(1 \times 1, \mathbb{R})` is the whole algebra (`\neq \bot`). -/
theorem center_one_one_eq_top : LieAlgebra.center ℝ (NonSquareLieAlgebra 1 1 ℝ) = ⊤ := by
  rw [eq_top_iff]; intro A _
  rw [mem_center_iff_commute_bridgeLeft]; intro X; ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [bridgeLeft_self, Matrix.mul_apply, mul_comm]

/-- Matrix exponential `\exp : \gl(1 \times 1, \mathbb{R}) \to \mathrm{GL}(1, \mathbb{R})`,
mapping `[[a]] \mapsto [[e^a]]`. -/
noncomputable def expOneOne (A : NonSquareLieAlgebra 1 1 ℝ) :
    Matrix.GeneralLinearGroup (Fin 1) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![Real.exp (A.toMatrix 0 0)]
    (by rw [Matrix.det_fin_one]; exact Real.exp_ne_zero _)

/-- Definitional expansion of `expOneOne`. -/
theorem expOneOne_def (A : NonSquareLieAlgebra 1 1 ℝ) :
    (expOneOne A : Matrix (Fin 1) (Fin 1) ℝ) = !![Real.exp (A.toMatrix 0 0)] := by rfl

@[simp, grind =] theorem expOneOne_apply (A : NonSquareLieAlgebra 1 1 ℝ) (i j : Fin 1) :
    (expOneOne A : Matrix (Fin 1) (Fin 1) ℝ) i j = Real.exp (A.toMatrix 0 0) := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, expOneOne_def]; rfl

@[simp, grind =] theorem expOneOne_zero : expOneOne 0 = 1 := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

theorem expOneOne_add (A B : NonSquareLieAlgebra 1 1 ℝ) :
    expOneOne (A + B) = expOneOne A * expOneOne B := by
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [Matrix.mul_apply, Real.exp_add]

theorem expOneOne_neg (A : NonSquareLieAlgebra 1 1 ℝ) :
    expOneOne (-A) = (expOneOne A)⁻¹ := by
  apply mul_eq_one_iff_eq_inv.mp
  rw [← expOneOne_add, neg_add_cancel, expOneOne_zero]

/-- Subgroup `\exp(\gl(1 \times 1, \mathbb{R})) \le \mathrm{GL}(1, \mathbb{R})`
(`\cong (\mathbb{R}_{>0}, *)`). -/
noncomputable def expOneOneSubgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℝ) where
  carrier := Set.range expOneOne
  one_mem' := ⟨0, expOneOne_zero⟩
  mul_mem' := by rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A + B, expOneOne_add A B⟩
  inv_mem' := by rintro _ ⟨A, rfl⟩; exact ⟨-A, expOneOne_neg A⟩

/-- Disproof of `Remark r10.3`(i): `\gl(1 \times 1, \mathbb{R})` has nontrivial center (`= \top`),
its central element `I_1` satisfies `\exp(I_1) \neq 1`, and `\exp(\gl(1 \times 1, \mathbb{R}))`
is a genuine subgroup of `\mathrm{GL}(1, \mathbb{R})`. -/
theorem expOneOne_nonSquare_group_witness :
    LieAlgebra.center ℝ (NonSquareLieAlgebra 1 1 ℝ) = ⊤ ∧
    LieAlgebra.center ℝ (NonSquareLieAlgebra 1 1 ℝ) ≠ ⊥ ∧
    (⟨(1 : Matrix (Fin 1) (Fin 1) ℝ)⟩ ∈ LieAlgebra.center ℝ (NonSquareLieAlgebra 1 1 ℝ) ∧
      expOneOne ⟨(1 : Matrix (Fin 1) (Fin 1) ℝ)⟩ ≠ 1) ∧
    (Set.range expOneOne = (expOneOneSubgroup : Set (Matrix.GeneralLinearGroup (Fin 1) ℝ))) := by
  refine ⟨center_one_one_eq_top, center_square_ne_bot ℝ, ⟨one_mem_center_square ℝ, ?_⟩, rfl⟩
  intro h
  have h00 := congrFun (congrFun (congrArg (fun g : Matrix.GeneralLinearGroup (Fin 1) ℝ ↦
    (g : Matrix (Fin 1) (Fin 1) ℝ)) h) 0) 0
  simp [(Real.one_lt_exp_iff.mpr zero_lt_one).ne'] at h00

end Remark103Witness

section VectorFields

/-- Coordinate Lie bracket `[f, g](x) = Dg(x) f(x) - Df(x) g(x)` on vector fields
`(Fin n → ℝ) → (Fin n → ℝ)` (`(10.3)`). -/
noncomputable def vfBracket {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  fderiv ℝ g x (f x) - fderiv ℝ f x (g x)

/-- Definitional expansion of `vfBracket`. -/
theorem vfBracket_def {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) :
    vfBracket f g = fun x ↦ fderiv ℝ g x (f x) - fderiv ℝ f x (g x) := by rfl

@[simp, grind =] theorem vfBracket_apply {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : vfBracket f g x = fderiv ℝ g x (f x) - fderiv ℝ f x (g x) := by rfl

/-- Skew-symmetry of `vfBracket`. -/
theorem vfBracket_skew {n : ℕ} (f g : (Fin n → ℝ) → (Fin n → ℝ)) :
    vfBracket f g = -vfBracket g f := by ext x i; simp

/-- Evaluation of `vfBracket` against a constant vector field `g(x) = v`. -/
theorem vfBracket_const_right {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (v x : Fin n → ℝ) :
    vfBracket f (fun _ ↦ v) x = -fderiv ℝ f x v := by simp [fderiv_const_apply]

/-- Evaluation of `vfBracket` against the identity vector field `g(x) = x`. -/
theorem vfBracket_id_right {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vfBracket f id x = f x - fderiv ℝ f x x := by
  have hid : (id : (Fin n → ℝ) → (Fin n → ℝ)) = ContinuousLinearMap.id ℝ (Fin n → ℝ) := rfl
  rw [vfBracket_apply, hid, ContinuousLinearMap.fderiv]; rfl

/-- Center of Euclidean vector fields is `{0}` (`Example e10.2`(ii), `(10.4)`): any
differentiable vector field `f` whose Lie bracket with all differentiable `g` vanishes is `0`. -/
theorem center_vfBracket_eq_zero (n : ℕ) (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Differentiable ℝ f)
    (h : ∀ g : (Fin n → ℝ) → (Fin n → ℝ), Differentiable ℝ g → ∀ x, vfBracket f g x = 0) :
    f = 0 := by
  have hfderiv_basis : ∀ x : Fin n → ℝ, ∀ i : Fin n, fderiv ℝ f x (Pi.single i 1) = 0 := by
    intro x i
    have hg := h (fun _ ↦ Pi.single i 1) (differentiable_const _) x
    rwa [vfBracket_const_right, neg_eq_zero] at hg
  have hfderiv_zero : ∀ x : Fin n → ℝ, fderiv ℝ f x = 0 := by
    intro x; ext v
    have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [map_sum, map_smul, hfderiv_basis]
  have _hconst : ∀ x y : Fin n → ℝ, f x = f y := is_const_of_fderiv_eq_zero hf hfderiv_zero
  ext x i
  have hid := h id differentiable_id x
  rw [vfBracket_id_right, hfderiv_zero x, zero_apply, sub_zero] at hid
  exact congrFun hid i

end VectorFields

section Appendix2

/-- Center membership criterion via the adjoint matrix (`(10.5)`):
`A \in Z(\gl(m \times n, F)) \iff \ad_A = 0`. -/
theorem mem_center_iff_adMatrix_eq_zero {m n : ℕ} {F : Type*} [CommRing F]
    (A : NonSquareLieAlgebra m n F) :
    A ∈ LieAlgebra.center F (NonSquareLieAlgebra m n F) ↔ adMatrix A.toMatrix = 0 := by
  rw [LieModule.mem_maxTrivSubmodule]
  constructor
  · intro h; ext i j
    have hX := h ⟨(colStackEquiv m n F).symm (Pi.single j 1)⟩
    rw [← lie_skew, neg_eq_zero] at hX
    have hXi := congrArg (fun Y : NonSquareLieAlgebra m n F ↦ colStackEquiv m n F Y.toMatrix i) hX
    rw [colStack_ad_eq, LinearEquiv.apply_symm_apply, NonSquareLieAlgebra.toMatrix_zero,
      map_zero] at hXi
    rw [mulVec, dotProduct, Finset.sum_eq_single j] at hXi
    · simpa using hXi
    · intro k _ hkj; simp [hkj]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  · intro h X
    rw [← lie_skew, neg_eq_zero]
    apply NonSquareLieAlgebra.ext
    apply (colStackEquiv m n F).injective
    rw [colStack_ad_eq, h, Matrix.zero_mulVec, NonSquareLieAlgebra.toMatrix_zero, map_zero]

/-- Linear operator `\Gamma_{m \times n} : M_{m \times n}(F) \to M_{nm \times nm}(F)` sending
`A \mapsto \ad_A`. -/
def gammaOp (m n : ℕ) (F : Type*) [CommRing F] :
    Matrix (Fin m) (Fin n) F →ₗ[F] Matrix (Fin (n * m)) (Fin (n * m)) F where
  toFun := adMatrix; map_add' := adMatrix_add; map_smul' := adMatrix_smul

/-- Definitional expansion of `gammaOp`. -/
theorem gammaOp_def (m n : ℕ) (F : Type*) [CommRing F] :
    (gammaOp m n F : Matrix (Fin m) (Fin n) F → Matrix (Fin (n * m)) (Fin (n * m)) F) =
      adMatrix := by rfl

@[simp, grind =] theorem gammaOp_apply (m n : ℕ) (F : Type*) [CommRing F]
    (A : Matrix (Fin m) (Fin n) F) : gammaOp m n F A = adMatrix A := by rfl

/-- Trivial kernel of `gammaOp` for `m \neq n`, `m, n \neq 0` over characteristic-zero fields. -/
theorem ker_gammaOp_eq_bot {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≠ n)
    (F : Type*) [Field F] [CharZero F] : LinearMap.ker (gammaOp m n F) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro A hA
  rw [LinearMap.mem_ker, gammaOp_apply, ← mem_center_iff_adMatrix_eq_zero ⟨A⟩,
    center_eq_bot_of_ne hmn F, LieSubmodule.mem_bot] at hA
  exact congrArg NonSquareLieAlgebra.toMatrix hA

/-- Row-stacking linear equivalence `V_r : Matrix (Fin m) (Fin n) F \simeqₗ[F] (Fin (m * n) → F)`,
placing entry `(i, j)` at index `finProdFinEquiv (i, j)`. -/
def rowStackEquiv (m n : ℕ) (F : Type*) [CommSemiring F] :
    Matrix (Fin m) (Fin n) F ≃ₗ[F] (Fin (m * n) → F) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  left_inv A := by ext i j; simp
  right_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `rowStackEquiv`. -/
theorem rowStackEquiv_def (m n : ℕ) (F : Type*) [CommSemiring F] (A : Matrix (Fin m) (Fin n) F) :
    rowStackEquiv m n F A =
      fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem rowStackEquiv_apply (m n : ℕ) (F : Type*) [CommSemiring F]
    (A : Matrix (Fin m) (Fin n) F) (k : Fin (m * n)) :
    rowStackEquiv m n F A k = A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl

@[simp, grind =] theorem rowStackEquiv_symm_apply (m n : ℕ) (F : Type*) [CommSemiring F]
    (v : Fin (m * n) → F) (i : Fin m) (j : Fin n) :
    (rowStackEquiv m n F).symm v i j = v (finProdFinEquiv (i, j)) := by rfl

/-- Row-stacking evaluation at `(i, j)`. -/
theorem rowStackEquiv_finProdFinEquiv {m n : ℕ} {F : Type*} [CommSemiring F]
    (A : Matrix (Fin m) (Fin n) F) (i : Fin m) (j : Fin n) :
    rowStackEquiv m n F A (finProdFinEquiv (i, j)) = A i j := by simp

/-- The `(mn)^2 \times (mn)` Appendix-2 coefficient matrix `\Gamma_{m \times n}` representing
`A \mapsto V_r(\ad_A)` in row-stacked coordinates (`(10.6)`). -/
def gammaMatrix (m n : ℕ) (F : Type*) [CommRing F] :
    Matrix (Fin ((n * m) * (n * m))) (Fin (m * n)) F :=
  LinearMap.toMatrix'
    ((rowStackEquiv (n * m) (n * m) F).toLinearMap ∘ₗ
      (gammaOp m n F ∘ₗ (rowStackEquiv m n F).symm.toLinearMap))

/-- Definitional expansion of `gammaMatrix`. -/
theorem gammaMatrix_def (m n : ℕ) (F : Type*) [CommRing F] :
    gammaMatrix m n F =
      LinearMap.toMatrix'
        ((rowStackEquiv (n * m) (n * m) F).toLinearMap ∘ₗ
          (gammaOp m n F ∘ₗ (rowStackEquiv m n F).symm.toLinearMap)) := by rfl

/-- Linear system equivalence `V_r(\ad_A) = \Gamma_{m \times n} V_r(A)` (`(10.6)`). -/
theorem gammaMatrix_mulVec_rowStack {m n : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin m) (Fin n) F) :
    gammaMatrix m n F *ᵥ rowStackEquiv m n F A =
      rowStackEquiv (n * m) (n * m) F (adMatrix A) := by
  rw [gammaMatrix_def, LinearMap.toMatrix'_mulVec]; simp

/-- Center membership via `\Gamma_{m \times n} V_r(A) = 0` (`(10.6)`). -/
theorem mem_center_iff_gammaMatrix_mulVec_eq_zero {m n : ℕ} {F : Type*} [CommRing F]
    (A : NonSquareLieAlgebra m n F) :
    A ∈ LieAlgebra.center F (NonSquareLieAlgebra m n F) ↔
      gammaMatrix m n F *ᵥ rowStackEquiv m n F A.toMatrix = 0 := by
  rw [mem_center_iff_adMatrix_eq_zero, gammaMatrix_mulVec_rowStack,
    (rowStackEquiv (n * m) (n * m) F).map_eq_zero_iff]

/-- Zero kernel of `\Gamma_{m \times n}` when `m \neq n`, `m, n \neq 0` in characteristic zero. -/
theorem gammaMatrix_mulVec_eq_zero {m n : ℕ} [NeZero m] [NeZero n] (hmn : m ≠ n)
    (F : Type*) [Field F] [CharZero F] {v : Fin (m * n) → F}
    (hv : gammaMatrix m n F *ᵥ v = 0) : v = 0 := by
  let A : Matrix (Fin m) (Fin n) F := (rowStackEquiv m n F).symm v
  have hv' : gammaMatrix m n F *ᵥ rowStackEquiv m n F A = 0 := by simpa [A] using hv
  rw [gammaMatrix_mulVec_rowStack, (rowStackEquiv (n * m) (n * m) F).map_eq_zero_iff] at hv'
  have hker : A ∈ LinearMap.ker (gammaOp m n F) := hv'
  rw [ker_gammaOp_eq_bot hmn F, Submodule.mem_bot] at hker
  have h0 : rowStackEquiv m n F A = 0 := by rw [hker, map_zero]
  simpa [A] using h0

/-- Verification of the exact `4 \times 2` matrix `\Gamma_{1 \times 2}` from Appendix-2(i). -/
theorem gammaMatrix_one_two (F : Type*) [CommRing F] :
    gammaMatrix 1 2 F = !![0, 1; -1, 0; 0, -1; 1, 0] := by
  have hb21 : bridgeLeft 2 1 ℤ = !![1; 1] := by
    ext i j; fin_cases i <;> (fin_cases j; rw [bridgeLeft_apply_eq_card]; decide)
  have hb12 : bridgeLeft 1 2 ℤ = !![1, 1] := by
    rw [← transpose_bridgeLeft, hb21]; ext i j; fin_cases i; fin_cases j <;> simp
  have hb21F : bridgeLeft 2 1 F = !![1; 1] := by
    rw [← map_bridgeLeft (Int.castRingHom F), hb21]; ext i j; fin_cases i <;> (fin_cases j; simp)
  have hb12F : bridgeLeft 1 2 F = !![1, 1] := by
    rw [← map_bridgeLeft (Int.castRingHom F), hb12]; ext i j; fin_cases i; fin_cases j <;> simp
  have h0 : (rowStackEquiv 1 2 F).symm (Pi.single 0 1) = !![1, 0] := by
    ext a b; rw [rowStackEquiv_symm_apply]
    fin_cases a; fin_cases b <;> simp [finProdFinEquiv]
  have h1 : (rowStackEquiv 1 2 F).symm (Pi.single 1 1) = !![0, 1] := by
    ext a b; rw [rowStackEquiv_symm_apply]
    fin_cases a; fin_cases b <;> simp [finProdFinEquiv]
  ext i j
  rw [gammaMatrix_def, LinearMap.toMatrix'_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, rowStackEquiv_apply, gammaOp_apply]
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [h0, adMatrix_apply, hb21F, hb12F]
    fin_cases i <;>
      simp [Matrix.mul_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]
  · rw [h1, adMatrix_apply, hb21F, hb12F]
    fin_cases i <;>
      simp [Matrix.mul_apply, finProdFinEquiv, Fin.divNat, Fin.modNat]

end Appendix2

end CenterAndAppendix2

end Papers.arxiv_2305_19794
