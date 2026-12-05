module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shadi Shaqaqha and Nadeen Kdaisat, "Extraction Algorithm of Hom-Lie Algebras Based on Solvable
and Nilpotent Groups", arXiv:2303.14826 (arXiv:2303.14826v2),
https://arxiv.org/abs/2303.14826. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.HomLie.Basic
public import PaperLib.Algebra.HomLie.Subalgebra
public import PaperLib.Algebra.HomLie.Quotient
public import PaperLib.Algebra.HomLie.Solvable
public import PaperLib.Algebra.HomLie.Nilpotent
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Preliminaries on Hom-Lie Algebras (Section 2)

Formalization of Section 2 of *Extraction Algorithm of Hom-Lie Algebras Based on Solvable and
Nilpotent Groups* (`arXiv:2303.14826v2`) by Shadi Shaqaqha and Nadeen Kdaisat.

## Main declarations

- `Papers.arxiv_2303_14826.lieAlgebraHomLie`, `Papers.arxiv_2303_14826.lieAlgebraHomLie_twist`,
  `Papers.arxiv_2303_14826.zeroTwistHomLie`,
  `Papers.arxiv_2303_14826.zeroTwistHomLie_isMultiplicative`,
  `Papers.arxiv_2303_14826.abelianHomLie`, `Papers.arxiv_2303_14826.abelianHomLie_isAbelian`,
  `Papers.arxiv_2303_14826.finDirectSumHomLie`: canonical constructions over a field `F`.
- `Papers.arxiv_2303_14826.complexTwoHomLie`: multiplicative Hom-Lie algebra structure on
  `ℂ × ℂ`.
- `Papers.arxiv_2303_14826.matrixTwoSubmodule`, `Papers.arxiv_2303_14826.matrixTwoHomLie`:
  multiplicative 2-dimensional Hom-Lie algebra of traceless 2×2 complex matrices.
- `Papers.arxiv_2303_14826.polyHomLie`, `Papers.arxiv_2303_14826.polyHomLie_jacobi_witness`,
  `Papers.arxiv_2303_14826.polyHomLie_not_lie`: multiplicative Hom-Lie algebra on `ℝ[X]` and its
  non-Lie Jacobi witness `96 • X ^ 3 ≠ 0`.
- `Papers.arxiv_2303_14826.idealBracketProperties`: bracket of two Hom-Lie ideals.
- `Papers.arxiv_2303_14826.nonSurjIdealCounterexBracket`,
  `Papers.arxiv_2303_14826.nonSurjIdealCounterexBracket_skew`,
  `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie`,
  `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie_not_surjective_twist`,
  `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie_basis_brackets`,
  `Papers.arxiv_2303_14826.nonSurjIdealH`,
  `Papers.arxiv_2303_14826.nonSurjIdealH_toSubmodule`,
  `Papers.arxiv_2303_14826.nonSurjIdealK`,
  `Papers.arxiv_2303_14826.nonSurjIdealK_toSubmodule`,
  `Papers.arxiv_2303_14826.nonSurjIdeal_bracket_eq`,
  `Papers.arxiv_2303_14826.nonSurjIdeal_bracket_not_ideal`: 4-dimensional zero-twist
  counterexample over a field `F` showing `[H, K]` need not be an ideal when `twist` is not
  surjective.

## Source correspondence

- `main.tex` (Section 2, `arXiv:2303.14826v2`):
  - Definition `\label{Hom}` — `HomLieAlgebra`, `HomLieAlgebra.IsMultiplicative`
  - Example `\label{ex.lie}` — `Papers.arxiv_2303_14826.lieAlgebraHomLie`,
    `Papers.arxiv_2303_14826.lieAlgebraHomLie_twist`
  - Examples (zero twist, abelian, direct sum) — `Papers.arxiv_2303_14826.zeroTwistHomLie`,
    `Papers.arxiv_2303_14826.zeroTwistHomLie_isMultiplicative`,
    `Papers.arxiv_2303_14826.abelianHomLie`, `Papers.arxiv_2303_14826.abelianHomLie_isAbelian`,
    `Papers.arxiv_2303_14826.finDirectSumHomLie`
  - Example `\label{complex}` — `Papers.arxiv_2303_14826.complexTwoHomLie`
  - Example `\label{matrix}` — `Papers.arxiv_2303_14826.matrixTwoHomLie`
  - Example `\label{poly}` — `Papers.arxiv_2303_14826.polyHomLie`,
    `Papers.arxiv_2303_14826.polyHomLie_jacobi_witness`,
    `Papers.arxiv_2303_14826.polyHomLie_not_lie`
  - Quotient Example & Example `\label{natural}` — `Papers.arxiv_2303_14826.quotientHomLie`,
    `Papers.arxiv_2303_14826.quotientNaturalMap`
  - Theorem `\label{bracket}` — `Papers.arxiv_2303_14826.idealBracketProperties`
  - Unlabelled Example (`main.tex` lines 216–220) —
    `Papers.arxiv_2303_14826.nonSurjIdealCounterexBracket`,
    `Papers.arxiv_2303_14826.nonSurjIdealCounterexBracket_skew`,
    `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie`,
    `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie_not_surjective_twist`,
    `Papers.arxiv_2303_14826.nonSurjIdealCounterexHomLie_basis_brackets`,
    `Papers.arxiv_2303_14826.nonSurjIdealH`,
    `Papers.arxiv_2303_14826.nonSurjIdealH_toSubmodule`,
    `Papers.arxiv_2303_14826.nonSurjIdealK`,
    `Papers.arxiv_2303_14826.nonSurjIdealK_toSubmodule`,
    `Papers.arxiv_2303_14826.nonSurjIdeal_bracket_eq`,
    `Papers.arxiv_2303_14826.nonSurjIdeal_bracket_not_ideal`

## Formalization notes

None for Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2303_14826

open PaperLib

section CanonicalExamples

variable (F : Type*) [Field F]

/-- Every Lie `F`-algebra is a multiplicative Hom-Lie algebra with twisting map `id`. -/
def lieAlgebraHomLie (L : Type*) [LieRing L] [LieAlgebra F L] : HomLieAlgebra F L :=
  HomLieAlgebra.ofLieAlgebra F L

/-- The twisting map of `lieAlgebraHomLie F L` is the identity `LinearMap.id`. -/
theorem lieAlgebraHomLie_twist (L : Type*) [LieRing L] [LieAlgebra F L] :
    (lieAlgebraHomLie F L).twist = LinearMap.id := rfl

/-- Every vector space over `F` with a skew-symmetric bilinear map and zero twist is a
multiplicative Hom-Lie algebra. -/
def zeroTwistHomLie (L : Type*) [AddCommGroup L] [Module F L] (b : L →ₗ[F] L →ₗ[F] L)
    (hb : ∀ x y : L, b x y = -b y x) : HomLieAlgebra F L :=
  HomLieAlgebra.ofZeroTwist F L b hb

/-- `zeroTwistHomLie F L b hb` is a multiplicative Hom-Lie algebra. -/
theorem zeroTwistHomLie_isMultiplicative (L : Type*) [AddCommGroup L] [Module F L]
    (b : L →ₗ[F] L →ₗ[F] L) (hb : ∀ x y : L, b x y = -b y x) :
    (zeroTwistHomLie F L b hb).IsMultiplicative :=
  HomLieAlgebra.instIsMultiplicativeOfZeroTwist b hb

/-- Every vector space over `F` with zero bracket and an arbitrary linear operator is an abelian
(hence multiplicative) Hom-Lie algebra. -/
def abelianHomLie (L : Type*) [AddCommGroup L] [Module F L] (α : L →ₗ[F] L) :
    HomLieAlgebra F L :=
  HomLieAlgebra.abelian F L α

/-- `abelianHomLie F L α` is an abelian Hom-Lie algebra. -/
theorem abelianHomLie_isAbelian (L : Type*) [AddCommGroup L] [Module F L] (α : L →ₗ[F] L) :
    (abelianHomLie F L α).IsAbelian :=
  HomLieAlgebra.instIsAbelianAbelian α

/-- Direct sum of `n` Hom-Lie algebras `(L_i, [·, ·]_i, α_i)` over `F`. -/
def finDirectSumHomLie {n : ℕ} {L : Fin n → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module F (L i)] (H : ∀ i, HomLieAlgebra F (L i)) : HomLieAlgebra F (∀ i, L i) :=
  HomLieAlgebra.pi H

/-- Evaluation of the bracket on `finDirectSumHomLie`. -/
@[simp, grind =]
theorem finDirectSumHomLie_bracket {n : ℕ} {L : Fin n → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module F (L i)] (H : ∀ i, HomLieAlgebra F (L i)) (x y : ∀ i, L i) (i : Fin n) :
    (finDirectSumHomLie F H).bracket x y i = (H i).bracket (x i) (y i) := rfl

/-- Evaluation of the twisting map on `finDirectSumHomLie`. -/
@[simp, grind =]
theorem finDirectSumHomLie_twist {n : ℕ} {L : Fin n → Type*} [∀ i, AddCommGroup (L i)]
    [∀ i, Module F (L i)] (H : ∀ i, HomLieAlgebra F (L i)) (x : ∀ i, L i) (i : Fin n) :
    (finDirectSumHomLie F H).twist x i = (H i).twist (x i) := rfl

end CanonicalExamples

section ComplexTwo

/-- The Hom-Lie algebra `(ℂ², [·, ·]_*, α_*)` where `α_*(x, y) = (-y, -x)` and
`[(x₁, x₂), (y₁, y₂)]_* = (i(x₁ y₂ - x₂ y₁), i(x₁ y₂ - x₂ y₁))`. -/
def complexTwoHomLie : HomLieAlgebra ℂ (ℂ × ℂ) where
  twist :=
    { toFun := fun p ↦ (-p.2, -p.1)
      map_add' := fun _ _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ by ext <;> simp }
  bracket :=
    { toFun := fun x ↦
        { toFun := fun y ↦
            (Complex.I * (x.1 * y.2 - x.2 * y.1), Complex.I * (x.1 * y.2 - x.2 * y.1))
          map_add' := fun _ _ ↦ by ext <;> simp <;> ring
          map_smul' := fun _ _ ↦ by ext <;> simp <;> ring }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp <;> ring }
  bracket_skew' _ _ := by ext <;> dsimp <;> ring
  hom_jacobi' _ _ _ := by ext <;> simp <;> ring

/-- Evaluation of `complexTwoHomLie.twist`. -/
@[simp, grind =]
theorem complexTwoHomLie_twist (x : ℂ × ℂ) :
    complexTwoHomLie.twist x = (-x.2, -x.1) := rfl

/-- Evaluation of `complexTwoHomLie.bracket`. -/
@[simp, grind =]
theorem complexTwoHomLie_bracket (x y : ℂ × ℂ) :
    complexTwoHomLie.bracket x y =
      (Complex.I * (x.1 * y.2 - x.2 * y.1), Complex.I * (x.1 * y.2 - x.2 * y.1)) := rfl

/-- `complexTwoHomLie` is multiplicative. -/
instance instIsMultiplicativeComplexTwoHomLie : complexTwoHomLie.IsMultiplicative where
  map_bracket' _ _ := by ext <;> simp <;> ring

end ComplexTwo

section MatrixTwo

open scoped Matrix

/-- Parametrization map `(x, y) ↦ [[i(x+y)/2, x], [y, -i(x+y)/2]]` in `M₂(ℂ)`. -/
noncomputable def matrixTwoParam : (ℂ × ℂ) →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun p := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Complex.I * (p.1 + p.2) / 2
    | 0, 1 => p.1
    | 1, 0 => p.2
    | 1, 1 => -Complex.I * (p.1 + p.2) / 2
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  map_smul' r p := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The 2-dimensional complex subspace
`{ [[i(x+y)/2, x], [y, -i(x+y)/2]] | x, y ∈ ℂ } ⊆ M₂(ℂ)`. -/
noncomputable def matrixTwoSubmodule : Submodule ℂ (Matrix (Fin 2) (Fin 2) ℂ) :=
  LinearMap.range matrixTwoParam

/-- Membership characterization for `matrixTwoSubmodule`. -/
theorem mem_matrixTwoSubmodule_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    A ∈ matrixTwoSubmodule ↔ ∃ x y : ℂ, A = matrixTwoParam (x, y) := by
  simp [matrixTwoSubmodule, LinearMap.mem_range, Prod.exists, eq_comm]

/-- Evaluation of `matrixTwoParam (x, y)` entries. -/
@[simp]
theorem matrixTwoParam_apply (p : ℂ × ℂ) :
    matrixTwoParam p 0 0 = Complex.I * (p.1 + p.2) / 2 ∧
      matrixTwoParam p 0 1 = p.1 ∧
      matrixTwoParam p 1 0 = p.2 ∧
      matrixTwoParam p 1 1 = -Complex.I * (p.1 + p.2) / 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- `matrixTwoParam` is injective. -/
theorem matrixTwoParam_injective : Function.Injective matrixTwoParam := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h01 := congrFun (congrFun h 0) 1
  have h10 := congrFun (congrFun h 1) 0
  exact Prod.ext h01 h10

/-- Negated transpose formula for `matrixTwoParam`. -/
theorem neg_transpose_matrixTwoParam (p : ℂ × ℂ) :
    -(matrixTwoParam p)ᵀ = matrixTwoParam (-p.2, -p.1) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTwoParam] <;> ring

/-- Transpose-commutator formula for `matrixTwoParam`. -/
theorem transpose_bracket_matrixTwoParam (p q : ℂ × ℂ) :
    (matrixTwoParam p)ᵀ * (matrixTwoParam q)ᵀ - (matrixTwoParam q)ᵀ * (matrixTwoParam p)ᵀ =
      matrixTwoParam (Complex.I * (p.1 * q.2 - p.2 * q.1),
        Complex.I * (p.1 * q.2 - p.2 * q.1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply,
      matrixTwoParam, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  · ring_nf; simp [Complex.I_sq]
  · ring
  · ring
  · ring_nf; simp [Complex.I_sq]; ring

/-- The multiplicative Hom-Lie algebra on `matrixTwoSubmodule` with `α(A) = -Aᵀ` and
`[A, B] = Aᵀ Bᵀ - Bᵀ Aᵀ`. -/
noncomputable def matrixTwoHomLie : HomLieAlgebra ℂ ↥matrixTwoSubmodule where
  twist :=
    { toFun := fun A ↦
        ⟨-A.1ᵀ, by
          obtain ⟨x, y, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
          rw [hx, neg_transpose_matrixTwoParam]
          exact mem_matrixTwoSubmodule_iff.mpr ⟨-y, -x, rfl⟩⟩
      map_add' := fun A B ↦ Subtype.ext (by simp [Matrix.transpose_add]; abel)
      map_smul' := fun r A ↦ Subtype.ext (by simp [Matrix.transpose_smul]) }
  bracket :=
    { toFun := fun A ↦
        { toFun := fun B ↦
            ⟨A.1ᵀ * B.1ᵀ - B.1ᵀ * A.1ᵀ, by
              obtain ⟨x₁, y₁, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
              obtain ⟨x₂, y₂, hy⟩ := mem_matrixTwoSubmodule_iff.mp B.2
              rw [hx, hy, transpose_bracket_matrixTwoParam]
              exact mem_matrixTwoSubmodule_iff.mpr
                ⟨Complex.I * (x₁ * y₂ - y₁ * x₂), Complex.I * (x₁ * y₂ - y₁ * x₂), rfl⟩⟩
          map_add' := fun B₁ B₂ ↦ Subtype.ext (by
            simp only [Submodule.coe_add, Matrix.transpose_add, mul_add, add_mul]
            abel)
          map_smul' := fun r B ↦ Subtype.ext (by
            simp only [SetLike.val_smul, Matrix.transpose_smul, Algebra.mul_smul_comm,
              Algebra.smul_mul_assoc, smul_sub, RingHom.id_apply]) }
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun B ↦ Subtype.ext (by
        change (↑(A₁ + A₂))ᵀ * B.1ᵀ - B.1ᵀ * (↑(A₁ + A₂))ᵀ =
          (A₁.1ᵀ * B.1ᵀ - B.1ᵀ * A₁.1ᵀ) + (A₂.1ᵀ * B.1ᵀ - B.1ᵀ * A₂.1ᵀ)
        simp only [Submodule.coe_add, Matrix.transpose_add, add_mul, mul_add]
        abel)
      map_smul' := fun r A ↦ LinearMap.ext fun B ↦ Subtype.ext (by
        change (↑(r • A))ᵀ * B.1ᵀ - B.1ᵀ * (↑(r • A))ᵀ =
          r • (A.1ᵀ * B.1ᵀ - B.1ᵀ * A.1ᵀ)
        simp only [SetLike.val_smul, Matrix.transpose_smul, Algebra.smul_mul_assoc,
          Algebra.mul_smul_comm, smul_sub]) }
  bracket_skew' A B := Subtype.ext (by simp [neg_sub])
  hom_jacobi' A B C := by
    obtain ⟨x₁, y₁, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
    obtain ⟨x₂, y₂, hy⟩ := mem_matrixTwoSubmodule_iff.mp B.2
    obtain ⟨x₃, y₃, hz⟩ := mem_matrixTwoSubmodule_iff.mp C.2
    apply Subtype.ext
    change (-A.1ᵀ)ᵀ * (B.1ᵀ * C.1ᵀ - C.1ᵀ * B.1ᵀ)ᵀ -
        (B.1ᵀ * C.1ᵀ - C.1ᵀ * B.1ᵀ)ᵀ * (-A.1ᵀ)ᵀ +
      ((-B.1ᵀ)ᵀ * (C.1ᵀ * A.1ᵀ - A.1ᵀ * C.1ᵀ)ᵀ -
        (C.1ᵀ * A.1ᵀ - A.1ᵀ * C.1ᵀ)ᵀ * (-B.1ᵀ)ᵀ) +
      ((-C.1ᵀ)ᵀ * (A.1ᵀ * B.1ᵀ - B.1ᵀ * A.1ᵀ)ᵀ -
        (A.1ᵀ * B.1ᵀ - B.1ᵀ * A.1ᵀ)ᵀ * (-C.1ᵀ)ᵀ) = 0
    rw [hx, hy, hz, neg_transpose_matrixTwoParam, neg_transpose_matrixTwoParam,
      neg_transpose_matrixTwoParam, transpose_bracket_matrixTwoParam,
      transpose_bracket_matrixTwoParam, transpose_bracket_matrixTwoParam,
      transpose_bracket_matrixTwoParam, transpose_bracket_matrixTwoParam,
      transpose_bracket_matrixTwoParam]
    rw [← map_add, ← map_add]
    convert map_zero matrixTwoParam
    ext <;> simp <;> ring

/-- Coercion of `matrixTwoHomLie.twist`. -/
@[simp]
theorem matrixTwoHomLie_twist (A : ↥matrixTwoSubmodule) :
    (matrixTwoHomLie.twist A : Matrix (Fin 2) (Fin 2) ℂ) = -A.1ᵀ := rfl

/-- Coercion of `matrixTwoHomLie.bracket`. -/
@[simp]
theorem matrixTwoHomLie_bracket (A B : ↥matrixTwoSubmodule) :
    (matrixTwoHomLie.bracket A B : Matrix (Fin 2) (Fin 2) ℂ) = A.1ᵀ * B.1ᵀ - B.1ᵀ * A.1ᵀ := rfl

/-- Multiplicativity of `matrixTwoHomLie`. -/
theorem matrixTwoHomLie_map_bracket (A B : ↥matrixTwoSubmodule) :
    matrixTwoHomLie.twist (matrixTwoHomLie.bracket A B) =
      matrixTwoHomLie.bracket (matrixTwoHomLie.twist A) (matrixTwoHomLie.twist B) := by
  obtain ⟨x₁, y₁, hx⟩ := mem_matrixTwoSubmodule_iff.mp A.2
  obtain ⟨x₂, y₂, hy⟩ := mem_matrixTwoSubmodule_iff.mp B.2
  apply Subtype.ext
  rw [matrixTwoHomLie_twist, matrixTwoHomLie_bracket, matrixTwoHomLie_bracket,
    matrixTwoHomLie_twist, matrixTwoHomLie_twist, hx, hy, neg_transpose_matrixTwoParam,
    neg_transpose_matrixTwoParam, transpose_bracket_matrixTwoParam,
    transpose_bracket_matrixTwoParam, neg_transpose_matrixTwoParam]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixTwoParam] <;> ring

/-- `matrixTwoHomLie` is multiplicative. -/
instance instIsMultiplicativeMatrixTwoHomLie : matrixTwoHomLie.IsMultiplicative where
  map_bracket' := matrixTwoHomLie_map_bracket

end MatrixTwo

section PolynomialExample

open Polynomial

/-- Unnormalized Wronskian-type bracket `p'' q' - q'' p'` on `ℝ[X]`. -/
noncomputable def polyBracketAux (p q : ℝ[X]) : ℝ[X] :=
  derivative (derivative p) * derivative q - derivative (derivative q) * derivative p

/-- Constant term evaluation of `polyBracketAux`. -/
theorem polyBracketAux_eval_zero (p q : ℝ[X]) :
    (polyBracketAux p q).eval 0 =
      (derivative (derivative p)).eval 0 * (derivative q).eval 0 -
        (derivative (derivative q)).eval 0 * (derivative p).eval 0 := by
  simp [polyBracketAux]

/-- The multiplicative Hom-Lie algebra on `ℝ[X]` with twisting map `p(x) ↦ p(0)` and bracket
`[p, q] = p'' q' - q'' p' - (p''(0) q'(0) - q''(0) p'(0))`. -/
noncomputable def polyHomLie : HomLieAlgebra ℝ ℝ[X] where
  twist :=
    { toFun := fun p ↦ C (p.eval 0)
      map_add' := fun p q ↦ by simp
      map_smul' := fun r p ↦ by simp [smul_eq_C_mul] }
  bracket :=
    { toFun := fun p ↦
        { toFun := fun q ↦ polyBracketAux p q - C ((polyBracketAux p q).eval 0)
          map_add' := fun q₁ q₂ ↦ by simp [polyBracketAux]; ring
          map_smul' := fun r q ↦ by simp [polyBracketAux, smul_eq_C_mul]; ring }
      map_add' := fun p₁ p₂ ↦ LinearMap.ext fun q ↦ by simp [polyBracketAux]; ring
      map_smul' := fun r p ↦ LinearMap.ext fun q ↦ by
        simp [polyBracketAux, smul_eq_C_mul]; ring }
  bracket_skew' p q := by
    change polyBracketAux p q - C ((polyBracketAux p q).eval 0) =
      -(polyBracketAux q p - C ((polyBracketAux q p).eval 0))
    have hskew : polyBracketAux p q = -polyBracketAux q p := by
      simp [polyBracketAux]
    rw [hskew, eval_neg, map_neg]
    ring
  hom_jacobi' p q h := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    simp [polyBracketAux]

/-- Evaluation of `polyHomLie.twist`. -/
@[simp, grind =]
theorem polyHomLie_twist (p : ℝ[X]) : polyHomLie.twist p = C (p.eval 0) := rfl

/-- Evaluation of `polyHomLie.bracket`. -/
theorem polyHomLie_bracket (p q : ℝ[X]) :
    polyHomLie.bracket p q =
      derivative (derivative p) * derivative q - derivative (derivative q) * derivative p -
        C ((derivative (derivative p)).eval 0 * (derivative q).eval 0 -
          (derivative (derivative q)).eval 0 * (derivative p).eval 0) := by
  change polyBracketAux p q - C ((polyBracketAux p q).eval 0) = _
  rw [polyBracketAux_eval_zero, polyBracketAux]

/-- `polyHomLie` is multiplicative. -/
instance instIsMultiplicativePolyHomLie : polyHomLie.IsMultiplicative where
  map_bracket' p q := by
    have hleft : polyHomLie.twist (polyHomLie.bracket p q) = 0 := by
      change C ((polyBracketAux p q - C ((polyBracketAux p q).eval 0)).eval 0) = 0
      simp
    have hright : polyHomLie.bracket (polyHomLie.twist p) (polyHomLie.twist q) = 0 := by
      simp [polyHomLie_bracket]
    rw [hleft, hright]

/-- Exact computation `[X^3, [X^4, X^2]] + [X^2, [X^3, X^4]] + [X^4, [X^2, X^3]] = 96 • X^3`
in `polyHomLie`. -/
theorem polyHomLie_jacobi_witness :
    polyHomLie.bracket (X ^ 3) (polyHomLie.bracket (X ^ 4) (X ^ 2)) +
      polyHomLie.bracket (X ^ 2) (polyHomLie.bracket (X ^ 3) (X ^ 4)) +
      polyHomLie.bracket (X ^ 4) (polyHomLie.bracket (X ^ 2) (X ^ 3)) =
      (96 : ℝ) • X ^ 3 := by
  have h1 : polyHomLie.bracket (X ^ 3) (X ^ 4) = (-12 : ℝ) • X ^ 4 := by
    simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
  have h2 : polyHomLie.bracket (X ^ 4) (X ^ 2) = (16 : ℝ) • X ^ 3 := by
    simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
  have h3 : polyHomLie.bracket (X ^ 2) (X ^ 3) = (-6 : ℝ) • X ^ 2 := by
    simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
  rw [h2, h1, h3]
  simp only [map_smul]
  have ha : polyHomLie.bracket (X ^ 2) (X ^ 4) = (-16 : ℝ) • X ^ 3 := by
    simp [polyHomLie_bracket, smul_eq_C_mul, map_ofNat]; ring
  have hb : polyHomLie.bracket (X ^ 3) (X ^ 3) = 0 := by
    simp [polyHomLie_bracket]
  have hc : polyHomLie.bracket (X ^ 4) (X ^ 2) = (16 : ℝ) • X ^ 3 := h2
  rw [hb, ha, hc, smul_zero, zero_add, smul_smul, smul_smul, ← add_smul]
  norm_num

/-- `polyHomLie` does not satisfy the ordinary Lie Jacobi identity, witnessed by
`[X^3, [X^4, X^2]] + [X^2, [X^3, X^4]] + [X^4, [X^2, X^3]] ≠ 0`. -/
theorem polyHomLie_not_lie :
    polyHomLie.bracket (X ^ 3) (polyHomLie.bracket (X ^ 4) (X ^ 2)) +
      polyHomLie.bracket (X ^ 2) (polyHomLie.bracket (X ^ 3) (X ^ 4)) +
      polyHomLie.bracket (X ^ 4) (polyHomLie.bracket (X ^ 2) (X ^ 3)) ≠ 0 := by
  rw [polyHomLie_jacobi_witness]
  intro h
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff 3) h
  norm_num at hcoeff

end PolynomialExample

section QuotientAndIdeals

variable {F : Type*} [Field F] {L : Type*} [AddCommGroup L] [Module F L]

/-- Quotient Hom-Lie algebra `L ⧸ I` for a Hom-Lie ideal `I`. -/
def quotientHomLie (H : HomLieAlgebra F L) (I : HomLieIdeal H) :
    HomLieAlgebra F (L ⧸ I.toSubmodule) :=
  HomLieIdeal.Quotient.homLieAlgebra I

/-- Natural quotient Hom-Lie morphism `L → L ⧸ I`. -/
def quotientNaturalMap (H : HomLieAlgebra F L) (I : HomLieIdeal H) :
    HomLieHom H (quotientHomLie H I) :=
  I.mkQ

/-- Bracket of two Hom-Lie ideals `H_i, K_i` of a multiplicative Hom-Lie algebra `H`:
`[H_i, K_i]` is a Hom-Lie subalgebra of `H`, an ideal of both `H_i` and `K_i`, and an ideal of
`H` whenever `H.twist` is surjective. -/
theorem idealBracketProperties (H : HomLieAlgebra F L) [H.IsMultiplicative]
    (I J : HomLieIdeal H) :
    (∃ S : HomLieSubalgebra H,
        S.toSubmodule = HomLieAlgebra.bracketSubmodule H I.toSubmodule J.toSubmodule) ∧
      (∃ L_ideal : HomLieIdeal I.toHomLieAlgebra,
        (L_ideal.toSubmodule.map I.toSubmodule.subtype) =
          HomLieAlgebra.bracketSubmodule H I.toSubmodule J.toSubmodule) ∧
      (∃ R_ideal : HomLieIdeal J.toHomLieAlgebra,
        (R_ideal.toSubmodule.map J.toSubmodule.subtype) =
          HomLieAlgebra.bracketSubmodule H I.toSubmodule J.toSubmodule) ∧
      (Function.Surjective H.twist →
        ∃ A_ideal : HomLieIdeal H,
          A_ideal.toSubmodule =
            HomLieAlgebra.bracketSubmodule H I.toSubmodule J.toSubmodule) := by
  refine ⟨⟨HomLieAlgebra.bracketSubalgebra H I J, rfl⟩,
    ⟨HomLieAlgebra.bracketIdealLeft H I J, ?_⟩,
    ⟨HomLieAlgebra.bracketIdealRight H I J, ?_⟩,
    fun hsurj ↦ ⟨HomLieAlgebra.bracketIdeal H hsurj I J, rfl⟩⟩
  · ext x
    simp only [Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx,
      fun hx ↦ ⟨(HomLieAlgebra.bracketSubmodule_ideal_le_inf H I J hx).1, hx⟩⟩
  · ext x
    simp only [Submodule.mem_map, Submodule.coe_subtype, Subtype.exists, exists_and_right,
      exists_eq_right]
    exact ⟨fun ⟨_, hx⟩ ↦ hx,
      fun hx ↦ ⟨(HomLieAlgebra.bracketSubmodule_ideal_le_inf H I J hx).2, hx⟩⟩

end QuotientAndIdeals

section NonSurjectiveIdealCounterexample

variable (F : Type*) [Field F]

/-- Skew-symmetric bilinear bracket on `Fin 4 → F` from the Section 2 non-surjective twist
counterexample (`main.tex` lines 216–220). -/
def nonSurjIdealCounterexBracket : (Fin 4 → F) →ₗ[F] (Fin 4 → F) →ₗ[F] (Fin 4 → F) where
  toFun x :=
    { toFun := fun y i ↦ match i with
        | 0 => (x 0 * y 1 - x 1 * y 0) + (x 0 * y 2 - x 2 * y 0) + (x 1 * y 2 - x 2 * y 1) +
            (x 1 * y 3 - x 3 * y 1) + (x 2 * y 3 - x 3 * y 2)
        | 1 => x 0 * y 3 - x 3 * y 0
        | 2 => 0
        | 3 => 0
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r y ↦ by ext i; fin_cases i <;> simp <;> ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp <;> ring

/-- Skew-symmetry of `nonSurjIdealCounterexBracket F`, valid in every characteristic. -/
theorem nonSurjIdealCounterexBracket_skew (x y : Fin 4 → F) :
    nonSurjIdealCounterexBracket F x y = -nonSurjIdealCounterexBracket F y x := by
  ext i
  fin_cases i <;> simp [nonSurjIdealCounterexBracket] <;> ring

/-- The 4-dimensional zero-twist multiplicative Hom-Lie algebra `(F^4, [·, ·], 0)` from the
Section 2 Example (`main.tex` lines 216–220). -/
def nonSurjIdealCounterexHomLie : HomLieAlgebra F (Fin 4 → F) :=
  HomLieAlgebra.ofZeroTwist F (Fin 4 → F) (nonSurjIdealCounterexBracket F)
    (nonSurjIdealCounterexBracket_skew F)

/-- `nonSurjIdealCounterexHomLie F` is multiplicative. -/
instance instIsMultiplicativeNonSurjIdealCounterex :
    (nonSurjIdealCounterexHomLie F).IsMultiplicative :=
  HomLieAlgebra.instIsMultiplicativeOfZeroTwist _ _

/-- The twisting map of `nonSurjIdealCounterexHomLie F` is zero, hence not surjective. -/
theorem nonSurjIdealCounterexHomLie_not_surjective_twist :
    ¬ Function.Surjective (nonSurjIdealCounterexHomLie F).twist := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (Pi.single 0 (1 : F))
  have hzero : (nonSurjIdealCounterexHomLie F).twist x = 0 := by
    simp [nonSurjIdealCounterexHomLie]
  rw [hzero] at hx
  have h0 := congrFun hx 0
  simp at h0

/-- Explicit bracket values of `nonSurjIdealCounterexHomLie F` on the standard basis
`e k := Pi.single k (1 : F)`. -/
theorem nonSurjIdealCounterexHomLie_basis_brackets :
    let e : Fin 4 → (Fin 4 → F) := fun k ↦ Pi.single k (1 : F)
    (nonSurjIdealCounterexHomLie F).bracket (e 0) (e 1) = e 0 ∧
      (nonSurjIdealCounterexHomLie F).bracket (e 0) (e 2) = e 0 ∧
      (nonSurjIdealCounterexHomLie F).bracket (e 1) (e 2) = e 0 ∧
      (nonSurjIdealCounterexHomLie F).bracket (e 1) (e 3) = e 0 ∧
      (nonSurjIdealCounterexHomLie F).bracket (e 2) (e 3) = e 0 ∧
      (nonSurjIdealCounterexHomLie F).bracket (e 0) (e 3) = e 1 ∧
      ∀ i : Fin 4, (nonSurjIdealCounterexHomLie F).bracket (e i) (e i) = 0 := by
  intro e
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · ext i; fin_cases i <;>
      simp [e, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket]
  · intro i
    ext j
    fin_cases j <;>
      simp [nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket] <;> ring

/-- The Hom-Lie ideal `H = {x : Fin 4 → F | x 3 = 0}` of `nonSurjIdealCounterexHomLie F`. -/
def nonSurjIdealH : HomLieIdeal (nonSurjIdealCounterexHomLie F) where
  carrier := {x : Fin 4 → F | x 3 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    have ha' : a 3 = 0 := ha
    have hb' : b 3 = 0 := hb
    change (a + b) 3 = 0
    simp [ha', hb']
  smul_mem' r {a} ha := by
    have ha' : a 3 = 0 := ha
    change (r • a) 3 = 0
    simp [ha']
  twist_mem' _ := rfl
  bracket_mem_left' _ := rfl

/-- `nonSurjIdealH F` coincides as a submodule with `Span{e_0, e_1, e_2}`. -/
theorem nonSurjIdealH_toSubmodule :
    (nonSurjIdealH F).toSubmodule =
      Submodule.span F ({Pi.single 0 (1 : F), Pi.single 1 1, Pi.single 2 1} : Set (Fin 4 → F)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx3 : x 3 = 0 := hx
    have hdecomp : x = x 0 • Pi.single 0 (1 : F) + x 1 • Pi.single 1 (1 : F) +
        x 2 • Pi.single 2 (1 : F) := by
      ext i
      fin_cases i <;> simp [hx3]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl | rfl) <;> (change _ = (0 : F); simp)

/-- The Hom-Lie ideal `K = {x : Fin 4 → F | x 2 = 0 ∧ x 3 = 0}` of
`nonSurjIdealCounterexHomLie F`. -/
def nonSurjIdealK : HomLieIdeal (nonSurjIdealCounterexHomLie F) where
  carrier := {x : Fin 4 → F | x 2 = 0 ∧ x 3 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {a b} ha hb := by
    have ha' : a 2 = 0 ∧ a 3 = 0 := ha
    have hb' : b 2 = 0 ∧ b 3 = 0 := hb
    change (a + b) 2 = 0 ∧ (a + b) 3 = 0
    simp [ha'.1, ha'.2, hb'.1, hb'.2]
  smul_mem' r {a} ha := by
    have ha' : a 2 = 0 ∧ a 3 = 0 := ha
    change (r • a) 2 = 0 ∧ (r • a) 3 = 0
    simp [ha'.1, ha'.2]
  twist_mem' _ := ⟨rfl, rfl⟩
  bracket_mem_left' _ := ⟨rfl, rfl⟩

/-- `nonSurjIdealK F` coincides as a submodule with `Span{e_0, e_1}`. -/
theorem nonSurjIdealK_toSubmodule :
    (nonSurjIdealK F).toSubmodule =
      Submodule.span F ({Pi.single 0 (1 : F), Pi.single 1 1} : Set (Fin 4 → F)) := by
  refine le_antisymm ?_ ?_
  · intro x hx
    have hx2 : x 2 = 0 := hx.1
    have hx3 : x 3 = 0 := hx.2
    have hdecomp : x = x 0 • Pi.single 0 (1 : F) + x 1 • Pi.single 1 (1 : F) := by
      ext i
      fin_cases i <;> simp [hx2, hx3]
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · rw [Submodule.span_le]
    rintro x (rfl | rfl) <;> (change _ = (0 : F) ∧ _ = (0 : F); simp)

/-- `[H, K] = Span{e_0}` in `nonSurjIdealCounterexHomLie F`. -/
theorem nonSurjIdeal_bracket_eq :
    HomLieAlgebra.bracketSubmodule (nonSurjIdealCounterexHomLie F)
        (nonSurjIdealH F).toSubmodule (nonSurjIdealK F).toSubmodule =
      Submodule.span F ({Pi.single 0 (1 : F)} : Set (Fin 4 → F)) := by
  refine le_antisymm ?_ ?_
  · rw [HomLieAlgebra.bracketSubmodule_le_iff]
    intro u hu v hv
    have hu3 : u 3 = 0 := hu
    have hv2 : v 2 = 0 := hv.1
    have hv3 : v 3 = 0 := hv.2
    set w := (nonSurjIdealCounterexHomLie F).bracket u v
    have hw : w = w 0 • Pi.single 0 (1 : F) := by
      ext i
      fin_cases i <;>
        simp [w, nonSurjIdealCounterexHomLie, nonSurjIdealCounterexBracket, hu3, hv2, hv3]
    rw [hw]
    exact Submodule.smul_mem _ (w 0) (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe]
    have he0 : Pi.single 0 (1 : F) ∈ (nonSurjIdealH F).toSubmodule := by
      change (Pi.single 0 (1 : F) : Fin 4 → F) 3 = 0
      simp
    have he1 : Pi.single 1 (1 : F) ∈ (nonSurjIdealK F).toSubmodule := by
      change (Pi.single 1 (1 : F) : Fin 4 → F) 2 = 0 ∧ (Pi.single 1 (1 : F) : Fin 4 → F) 3 = 0
      simp
    have hbr : (nonSurjIdealCounterexHomLie F).bracket (Pi.single 0 (1 : F))
        (Pi.single 1 (1 : F)) = Pi.single 0 (1 : F) :=
      (nonSurjIdealCounterexHomLie_basis_brackets F).1
    rw [← hbr]
    exact HomLieAlgebra.bracket_mem_bracketSubmodule (nonSurjIdealCounterexHomLie F) he0 he1

/-- `[H, K]` is not a Hom-Lie ideal of `nonSurjIdealCounterexHomLie F`, witnessed by
`[e_0, e_3] = e_1 ∉ Span{e_0}`. -/
theorem nonSurjIdeal_bracket_not_ideal :
    ¬ ∃ I : HomLieIdeal (nonSurjIdealCounterexHomLie F),
      I.toSubmodule =
        HomLieAlgebra.bracketSubmodule (nonSurjIdealCounterexHomLie F)
          (nonSurjIdealH F).toSubmodule (nonSurjIdealK F).toSubmodule := by
  rintro ⟨I, hI⟩
  let e : Fin 4 → (Fin 4 → F) := fun k ↦ Pi.single k (1 : F)
  have he0_mem : e 0 ∈ I := by
    rw [← HomLieIdeal.mem_toSubmodule, hI, nonSurjIdeal_bracket_eq]
    exact Submodule.subset_span (Set.mem_singleton (e 0))
  have hbr_mem : (nonSurjIdealCounterexHomLie F).bracket (e 0) (e 3) ∈ I :=
    I.bracket_mem_left he0_mem
  have he1_not_mem : e 1 ∉ Submodule.span F ({e 0} : Set (Fin 4 → F)) := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have h1 := congrFun hc 1
    simp [e] at h1
  have hbr_eq : (nonSurjIdealCounterexHomLie F).bracket (e 0) (e 3) = e 1 :=
    (nonSurjIdealCounterexHomLie_basis_brackets F).2.2.2.2.2.1
  rw [hbr_eq, ← HomLieIdeal.mem_toSubmodule, hI, nonSurjIdeal_bracket_eq] at hbr_mem
  exact he1_not_mem hbr_mem

end NonSurjectiveIdealCounterexample

end Papers.arxiv_2303_14826
