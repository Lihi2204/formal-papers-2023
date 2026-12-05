module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Asrorov, U. Bekbaev, I. Rakhimov, "A
   Complete classification of two-dimensional endo-commutative algebras over an arbitrary
   field", arXiv:2304.00491, https://arxiv.org/abs/2304.00491v3. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2304_00491.GeneralClassificationChar0
public import Papers.arxiv_2304_00491.GeneralClassificationChar2
public import Papers.arxiv_2304_00491.GeneralClassificationChar3

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Classification of Two-Dimensional Endo-Commutative Algebras (Section 3)

Formalizes Sections 2.1–2.2 (`Eq. (2.1)` / `\label{Product}`, Lemma 1 / `\label{ECA}` /
`Eq. (2.2)`, and system `(2.6)` / `\label{GE}`) and Section 3 of Asrorov–Bekbaev–Rakhimov
(`arXiv:2304.00491v3`) under standard Lean axioms:
- **Definition 1** (`NonAssocRing.IsEndoCommutative`), Eq. `(2.1)` (`coordVec_mul`), **Lemma 1**
  (`\label{ECA}`, Eq. `(2.2)`, `isEndoCommutative_iff_msc_kronecker`), **Eq. `(2.3)`**
  (`\label{C}`, `isCurled_iff_msc_kronecker`, characterizing curled algebras in MSC coordinates),
  and the eight-equation polynomial system `(2.6)` (`\label{GE}`,
  `NonAssocRing.StructConst2Alg.isEndoCommutative_iff_poly`) characterizing endo-commutativity of
  two-dimensional coordinate algebras.
- **Theorem 4** (`\label{char0Endo}`, `classification_endoCommutative_char_ne_two_three`):
  complete classification of non-trivial two-dimensional endo-commutative algebras over any field
  `F` with `(2 : F) ≠ 0` and `(3 : F) ≠ 0` (`EndoCatalogChar0`), matching the $11$ families of
  `arXiv:2304.00491v3` via the computable embedding `EndoCatalogChar0.toCatalogChar0`.
- **Theorem 5** (`classification_endoCommutative_char_eq_two`): complete classification over any
  field `F` with `(2 : F) = 0` (`EndoCatalogChar2`).
- **Corollary 1** (`\label{cor}`, `classification_endoCommutative_zmod2`): exact enumeration of
  the $20$ isomorphism classes of non-trivial two-dimensional endo-commutative algebras over
  $\mathbb{F} = \mathbb{Z}_2$ (`EndoCatalogZMod2`).
- **Theorem 6** (`classification_endoCommutative_char_eq_three`): complete classification over any
  field `F` with `(3 : F) = 0` (`EndoCatalogChar3`).

## Formalization notes

Two minor omissions in the printed lists of Theorems 4 and 5 (`arXiv:2304.00491v3`) are documented
and repaired:
1. In Theorem 4 (`\label{char0Endo}`, $\mathrm{Char}(\mathbb{F}) \neq 2, 3$, `main.tex:508–518,
   530–534`), bullets 2, 3, and 6 list $A_3(1/2, \alpha_4, 1/2)$, $A_3(1/2, \alpha_4, -1/2)$, and
   $A_7(1/2, \alpha_4)$ ($\alpha_4 \neq 0$) without printing the $\alpha_4$-scaling equivalences
   $A_3(1/2, \alpha_4, \pm 1/2) \simeq A_3(1/2, a^2\alpha_4, \pm 1/2)$ and
   $A_7(1/2, \alpha_4) \simeq A_7(1/2, a^2\alpha_4)$ ($a \neq 0$) inherited from Theorem 1.
   `theorem4_alpha4_scaling_equiv` proves these equivalences explicitly, and `EquivEndoChar0` /
   `classification_endoCommutative_char_ne_two_three` account for them in quotient uniqueness.
2. In Theorem 5 ($\mathrm{Char}(\mathbb{F}) = 2$), solving system `(2.6)` on
   $A_{4,2}(\alpha_1, \beta_1, \beta_2)$ gives $\beta_2 = 0$ and $\alpha_1^2 + \alpha_1 = 0$, i.e.,
   $\alpha_1 \in \{0, 1\}$. `EndoCatalogChar2.a4Zero` includes `α₁ = 0 ∨ α₁ = 1` (automatic over
   $\mathbb{Z}_2$), and `counterexample_theorem5_a4Zero` proves that `matA4_2 α₁ β₁ 0` fails to
   be endo-commutative whenever $\alpha_1 \notin \{0, 1\}$.
-/

public section

namespace Papers.arxiv_2304_00491

open NonAssocRing

section LocalAPI

private theorem matA9_def (F : Type*) [Field F] :
    matA9 F = ⟨(3 : F)⁻¹, 0, 0, 0, 1, 2 * (3 : F)⁻¹, -(3 : F)⁻¹, 0⟩ := rfl
private theorem matA13_def (F : Type*) [Field F] :
    matA13 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := rfl
private theorem matA12_2_def (F : Type*) [Field F] :
    matA12_2 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := rfl
private theorem matA12_3_def (F : Type*) [Field F] :
    matA12_3 F = ⟨1, 0, 0, 0, 1, -1, -1, 0⟩ := rfl
private theorem matA13_3_def (F : Type*) [Field F] :
    matA13_3 F = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩ := rfl

variable {F : Type*} [Field F]

private theorem matA1_def (α₁ α₂ α₄ β₁ : F) :
    matA1 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, 1 + α₂, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl
private theorem matA2_def (α₁ α₄ β₂ : F) :
    matA2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA3_def (α₁ α₄ β₂ : F) :
    matA3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA4_def (β₁ β₂ : F) : matA4 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl
private theorem matA5_def (α₁ : F) : matA5 α₁ = ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩ := rfl
private theorem matA6_def (α₁ α₄ : F) : matA6 α₁ α₄ = ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA7_def (α₁ α₄ : F) : matA7 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA8_def (β₁ : F) : matA8 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl
private theorem matA10_def (β₁ : F) : matA10 β₁ = ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩ := rfl
private theorem matA11_def (β₁ : F) : matA11 β₁ = ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ := rfl
private theorem matA12_def (β₁ : F) : matA12 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl

private theorem cat0_mat_a1 (α₁ α₂ α₄ β₁ : F) :
    (CatalogChar0.a1 α₁ α₂ α₄ β₁).matrix = matA1 α₁ α₂ α₄ β₁ := rfl
private theorem cat0_mat_a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0) :
    (CatalogChar0.a2 α₁ α₄ β₂ h).matrix = matA2 α₁ α₄ β₂ := rfl
private theorem cat0_mat_a3 (α₁ α₄ β₂ : F) :
    (CatalogChar0.a3 α₁ α₄ β₂).matrix = matA3 α₁ α₄ β₂ := rfl
private theorem cat0_mat_a4 (β₁ β₂ : F) :
    (CatalogChar0.a4 β₁ β₂).matrix = matA4 β₁ β₂ := rfl
private theorem cat0_mat_a6 (α₁ α₄ : F) (h : α₄ ≠ 0) :
    (CatalogChar0.a6 α₁ α₄ h).matrix = matA6 α₁ α₄ := rfl
private theorem cat0_mat_a7 (α₁ α₄ : F) :
    (CatalogChar0.a7 α₁ α₄).matrix = matA7 α₁ α₄ := rfl
private theorem cat0_mat_a8 (β₁ : F) :
    (CatalogChar0.a8 β₁).matrix = matA8 β₁ := rfl

private theorem matA1_2_def (α₁ α₂ α₄ β₁ : F) :
    matA1_2 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, 1 + α₂, α₄, β₁, α₁, 1 + α₁, α₂⟩ := rfl
private theorem matA2_2_def (α₁ α₄ β₂ : F) :
    matA2_2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 1, β₂, 1 + α₁, 0⟩ := rfl
private theorem matA3_2_def (α₁ α₄ β₂ : F) :
    matA3_2 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 + α₁, 0⟩ := rfl
private theorem matA4_2_def (α₁ β₁ β₂ : F) :
    matA4_2 α₁ β₁ β₂ = ⟨α₁, 1, 1, 0, β₁, β₂, 1 + α₁, 1⟩ := rfl
private theorem matA5_2_def (α₁ α₄ : F) :
    matA5_2 α₁ α₄ = ⟨α₁, 0, 0, α₄, 1, 1 + α₁, α₁, 0⟩ := rfl
private theorem matA6_2_def (α₁ α₄ : F) :
    matA6_2 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 + α₁, α₁, 0⟩ := rfl
private theorem matA7_2_def (α₁ β₁ : F) :
    matA7_2 α₁ β₁ = ⟨α₁, 1, 1, 0, β₁, 1 + α₁, α₁, 1⟩ := rfl
private theorem matA8_2_def (β₁ : F) : matA8_2 β₁ = ⟨0, 1, 1, 1, β₁, 0, 0, 1⟩ := rfl
private theorem matA9_2_def (β₁ : F) : matA9_2 β₁ = ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ := rfl
private theorem matA10_2_def (β₁ : F) : matA10_2 β₁ = ⟨1, 1, 1, 0, β₁, 1, 1, 1⟩ := rfl
private theorem matA11_2_def (β₁ : F) : matA11_2 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, 1⟩ := rfl

private theorem cat2_mat_a1 (α₁ α₂ α₄ β₁ : F) :
    (CatalogChar2.a1 α₁ α₂ α₄ β₁).matrix = matA1_2 α₁ α₂ α₄ β₁ := rfl
private theorem cat2_mat_a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0) :
    (CatalogChar2.a2 α₁ α₄ β₂ h).matrix = matA2_2 α₁ α₄ β₂ := rfl
private theorem cat2_mat_a3 (α₁ α₄ β₂ : F) :
    (CatalogChar2.a3 α₁ α₄ β₂).matrix = matA3_2 α₁ α₄ β₂ := rfl
private theorem cat2_mat_a4 (α₁ β₁ β₂ : F) :
    (CatalogChar2.a4 α₁ β₁ β₂).matrix = matA4_2 α₁ β₁ β₂ := rfl
private theorem cat2_mat_a5 (α₁ α₄ : F) (h : α₄ ≠ 0) :
    (CatalogChar2.a5 α₁ α₄ h).matrix = matA5_2 α₁ α₄ := rfl
private theorem cat2_mat_a6 (α₁ α₄ : F) :
    (CatalogChar2.a6 α₁ α₄).matrix = matA6_2 α₁ α₄ := rfl
private theorem cat2_mat_a7 (α₁ β₁ : F) :
    (CatalogChar2.a7 α₁ β₁).matrix = matA7_2 α₁ β₁ := rfl

private theorem matA1_3_def (α₁ α₂ α₄ β₁ : F) :
    matA1_3 α₁ α₂ α₄ β₁ = ⟨α₁, α₂, α₂ + 1, α₄, β₁, -α₁, 1 - α₁, -α₂⟩ := rfl
private theorem matA2_3_def (α₁ α₄ β₂ : F) :
    matA2_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 1, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA3_3_def (α₁ α₄ β₂ : F) :
    matA3_3 α₁ α₄ β₂ = ⟨α₁, 0, 0, α₄, 0, β₂, 1 - α₁, 0⟩ := rfl
private theorem matA4_3_def (β₁ β₂ : F) : matA4_3 β₁ β₂ = ⟨0, 1, 1, 0, β₁, β₂, 1, -1⟩ := rfl
private theorem matA5_3_def (α₁ : F) :
    matA5_3 α₁ = ⟨α₁, 0, 0, 0, 1, 2 * α₁ - 1, 1 - α₁, 0⟩ := rfl
private theorem matA6_3_def (α₁ α₄ : F) :
    matA6_3 α₁ α₄ = ⟨α₁, 0, 0, α₄, 1, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA7_3_def (α₁ α₄ : F) :
    matA7_3 α₁ α₄ = ⟨α₁, 0, 0, α₄, 0, 1 - α₁, -α₁, 0⟩ := rfl
private theorem matA8_3_def (β₁ : F) : matA8_3 β₁ = ⟨0, 1, 1, 0, β₁, 1, 0, -1⟩ := rfl
private theorem matA9_3_def (β₁ : F) : matA9_3 β₁ = ⟨0, 1, 1, 1, β₁, 0, 0, -1⟩ := rfl
private theorem matA10_3_def (β₁ : F) : matA10_3 β₁ = ⟨0, 0, 0, 1, β₁, 0, 0, 0⟩ := rfl
private theorem matA11_3_def (β₁ : F) : matA11_3 β₁ = ⟨0, 1, 1, 0, β₁, 0, 0, -1⟩ := rfl

private theorem cat3_mat_a1 (α₁ α₂ α₄ β₁ : F) :
    (CatalogChar3.a1 α₁ α₂ α₄ β₁).matrix = matA1_3 α₁ α₂ α₄ β₁ := rfl
private theorem cat3_mat_a2 (α₁ α₄ β₂ : F) (h : α₄ ≠ 0) :
    (CatalogChar3.a2 α₁ α₄ β₂ h).matrix = matA2_3 α₁ α₄ β₂ := rfl
private theorem cat3_mat_a3 (α₁ α₄ β₂ : F) :
    (CatalogChar3.a3 α₁ α₄ β₂).matrix = matA3_3 α₁ α₄ β₂ := rfl
private theorem cat3_mat_a4 (β₁ β₂ : F) :
    (CatalogChar3.a4 β₁ β₂).matrix = matA4_3 β₁ β₂ := rfl
private theorem cat3_mat_a6 (α₁ α₄ : F) (h : α₄ ≠ 0) :
    (CatalogChar3.a6 α₁ α₄ h).matrix = matA6_3 α₁ α₄ := rfl
private theorem cat3_mat_a7 (α₁ α₄ : F) :
    (CatalogChar3.a7 α₁ α₄).matrix = matA7_3 α₁ α₄ := rfl
private theorem cat3_mat_a8 (β₁ : F) :
    (CatalogChar3.a8 β₁).matrix = matA8_3 β₁ := rfl

private theorem isEndoCommutative_iff_of_equiv {A B : Type*}
    [NonUnitalNonAssocSemiring A] [Module F A] [NonUnitalNonAssocSemiring B] [Module F B]
    (e : NonUnitalAlgEquiv F A B) :
    IsEndoCommutative A ↔ IsEndoCommutative B :=
  isEndoCommutative_iff_of_mulEquiv e.toMulEquiv

private theorem iso_trans {A B C : Type*}
    [NonUnitalNonAssocSemiring A] [Module F A] [NonUnitalNonAssocSemiring B] [Module F B]
    [NonUnitalNonAssocSemiring C] [Module F C]
    (h1 : Nonempty (NonUnitalAlgEquiv F A B))
    (h2 : Nonempty (NonUnitalAlgEquiv F B C)) :
    Nonempty (NonUnitalAlgEquiv F A C) :=
  let ⟨e1⟩ := h1
  let ⟨e2⟩ := h2
  ⟨e1.trans e2⟩

private theorem endo_quot_iff_of_classification
    {Cat : Type*} (mat : Cat → StructConst2 F) (Rel : Cat → Cat → Prop)
    (hiso : ∀ {e₁ e₂ : Cat}, Rel e₁ e₂ →
      Nonempty (NonUnitalAlgEquiv F (StructConst2Alg (mat e₁)) (StructConst2Alg (mat e₂))))
    {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
    (hclass : (IsEndoCommutative A ↔
        ∃ e : Cat, Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (mat e)))) ∧
      (∀ e₁ e₂ : Cat,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (mat e₁))) →
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (mat e₂))) → Rel e₁ e₂)) :
    IsEndoCommutative A ↔
      ∃! cl : Quot Rel,
        Quot.liftOn cl
          (fun e ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg (mat e))))
          (fun _ _ h ↦ propext
            ⟨fun ⟨e1⟩ ↦ let ⟨e2⟩ := hiso h; ⟨e1.trans e2⟩,
             fun ⟨e1⟩ ↦ let ⟨e2⟩ := hiso h; ⟨e1.trans e2.symm⟩⟩) := by
  constructor
  · intro hendo
    obtain ⟨e, he⟩ := hclass.1.mp hendo
    refine ⟨Quot.mk _ e, he, ?_⟩
    intro cl hcl
    induction cl using Quot.ind with
    | _ e' => exact Quot.sound (hclass.2 e' e hcl he)
  · rintro ⟨cl, hcl, _⟩
    induction cl using Quot.ind with
    | _ e => exact hclass.1.mpr ⟨e, hcl⟩

end LocalAPI

section MSCKronecker

/-! ### 0. Matrix of structure constants (`Eq. (2.1)`) and Lemma 1 -/

open scoped Kronecker

/-- Matrix of structure constants (MSC) of an algebra `A` over `F` with respect to a basis
`b : Module.Basis ι F A`. Entry `(k, (i, j))` equals the `k`-th coordinate $a_{ij}^k$ of
$b_i \cdot b_j$ in the basis `b`. -/
@[expose] noncomputable def msc {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (b : Module.Basis ι F A) : Matrix ι (ι × ι) F :=
  Matrix.of fun k p ↦ b.repr (b p.1 * b p.2) k

@[simp]
theorem msc_apply {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (b : Module.Basis ι F A) (k : ι) (p : ι × ι) :
    msc b k p = b.repr (b p.1 * b p.2) k :=
  rfl

/-- Column coordinate vector $x \in F^{\iota \times 1}$ of an element `a : A` with respect to
the basis `b : Module.Basis ι F A`. -/
@[expose] noncomputable def coordVec {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] (b : Module.Basis ι F A) (a : A) : Matrix ι Unit F :=
  Matrix.of fun i _ ↦ b.repr a i

@[simp]
theorem coordVec_apply {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A] [Module F A]
    (b : Module.Basis ι F A) (a : A) (i : ι) (u : Unit) :
    coordVec b a i u = b.repr a i :=
  rfl

private theorem coordVec_injective {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] (b : Module.Basis ι F A) : Function.Injective (coordVec b) := by
  intro a₁ a₂ h
  refine b.ext_elem_iff.mpr fun i ↦ ?_
  have hi := congrFun (congrFun h i) ()
  simpa [coordVec_apply] using hi

private theorem coordVec_surjective {ι F A : Type*} [Finite ι] [Field F]
    [NonUnitalNonAssocRing A] [Module F A] (b : Module.Basis ι F A) :
    Function.Surjective (coordVec b) := by
  intro x
  refine ⟨b.equivFun.symm (fun i ↦ x i ()), ?_⟩
  ext i ⟨⟩
  rw [coordVec_apply, ← Module.Basis.equivFun_apply]
  exact congrFun (b.equivFun.apply_symm_apply (fun i ↦ x i ())) i

/-- Equation `(2.1)`: with respect to basis `b`, the coordinate vector of a
product `a * c` equals `msc b * (coordVec b a ⊗ₖ coordVec b c)` (identifying `Unit × Unit` with
`Unit`). -/
theorem coordVec_mul {ι F A : Type*} [Fintype ι] [Field F] [NonUnitalNonAssocRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) (a c : A) :
    coordVec b (a * c) =
      (msc b * (coordVec b a ⊗ₖ coordVec b c)).submatrix id (fun _ ↦ ((), ())) := by
  ext k _
  simp only [coordVec_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
    msc_apply, Matrix.kronecker_apply, Fintype.sum_prod_type]
  have ha : a = ∑ i, b.repr a i • b i := (b.sum_repr a).symm
  have hc : c = ∑ j, b.repr c j • b j := (b.sum_repr c).symm
  have hac : a * c = ∑ i, ∑ j, (b.repr a i * b.repr c j) • (b i * b j) := by
    conv_lhs => rw [ha, hc]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]
  change b.coord k (a * c) = _
  rw [hac, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  change (b.repr a i * b.repr c j) * b.repr (b i * b j) k = _
  ring

private theorem kronecker_submatrix_cols {l m n l' m' n' α : Type*} [Mul α]
    (M₁ : Matrix l m α) (M₂ : Matrix l' m' α) (f : n → m) (g : n' → m') :
    M₁.submatrix id f ⊗ₖ M₂.submatrix id g = (M₁ ⊗ₖ M₂).submatrix id (Prod.map f g) := by
  ext ⟨_, _⟩ ⟨_, _⟩
  rfl

private theorem mul_submatrix_cols {l m n n' α : Type*} [Fintype m] [Mul α] [AddCommMonoid α]
    (M : Matrix l m α) (N : Matrix m n' α) (f : n → n') :
    M * N.submatrix id f = (M * N).submatrix id f := by
  ext i j
  simp [Matrix.mul_apply]

private theorem coordVec_mul_coordVec_mul {ι F A : Type*} [Fintype ι] [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) (a₁ a₂ c₁ c₂ : A) :
    coordVec b ((a₁ * a₂) * (c₁ * c₂)) =
      (msc b * (msc b ⊗ₖ msc b) *
        ((coordVec b a₁ ⊗ₖ coordVec b a₂) ⊗ₖ
          (coordVec b c₁ ⊗ₖ coordVec b c₂))).submatrix
        id (fun _ ↦ (((), ()), ((), ()))) := by
  rw [coordVec_mul b (a₁ * a₂) (c₁ * c₂), coordVec_mul b a₁ a₂, coordVec_mul b c₁ c₂]
  rw [kronecker_submatrix_cols, mul_submatrix_cols, Matrix.submatrix_submatrix]
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc]
  rfl

/-- **Lemma 1** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`, Eq. `(2.2)`):
an algebra `A` over `F` with basis `b : Module.Basis ι F A` and matrix of structure constants
`msc b` is endo-commutative if and only if
`msc b * (msc b ⊗ₖ msc b) * ((x ⊗ₖ x) ⊗ₖ (y ⊗ₖ y) - (x ⊗ₖ y) ⊗ₖ (x ⊗ₖ y)) = 0` for all
coordinate vectors `x, y : Matrix ι Unit F`. -/
theorem isEndoCommutative_iff_msc_kronecker {ι F A : Type*} [Fintype ι] [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) :
    IsEndoCommutative A ↔
      ∀ x y : Matrix ι Unit F,
        msc b * (msc b ⊗ₖ msc b) *
          ((x ⊗ₖ x) ⊗ₖ (y ⊗ₖ y) - (x ⊗ₖ y) ⊗ₖ (x ⊗ₖ y)) = 0 := by
  rw [isEndoCommutative_iff]
  have hsub_zero : ∀ M : Matrix ι ((Unit × Unit) × (Unit × Unit)) F,
      M.submatrix id (fun _ : Unit ↦ (((), ()), ((), ()))) = 0 ↔ M = 0 := by
    intro M
    constructor
    · intro h
      ext k ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟨⟩, ⟨⟩⟩⟩
      exact congrFun (congrFun h k) ()
    · intro h
      simp [h]
  have hpt : ∀ a c : A,
      (a * a) * (c * c) = (a * c) * (a * c) ↔
        msc b * (msc b ⊗ₖ msc b) *
          ((coordVec b a ⊗ₖ coordVec b a) ⊗ₖ (coordVec b c ⊗ₖ coordVec b c) -
            (coordVec b a ⊗ₖ coordVec b c) ⊗ₖ (coordVec b a ⊗ₖ coordVec b c)) = 0 := by
    intro a c
    rw [← (coordVec_injective b).eq_iff,
      coordVec_mul_coordVec_mul b a a c c, coordVec_mul_coordVec_mul b a c a c]
    rw [← sub_eq_zero]
    change ((msc b * (msc b ⊗ₖ msc b) *
        ((coordVec b a ⊗ₖ coordVec b a) ⊗ₖ (coordVec b c ⊗ₖ coordVec b c)) -
        msc b * (msc b ⊗ₖ msc b) *
        ((coordVec b a ⊗ₖ coordVec b c) ⊗ₖ (coordVec b a ⊗ₖ coordVec b c))).submatrix
      id (fun _ ↦ (((), ()), ((), ())))) = 0 ↔ _
    rw [← Matrix.mul_sub, hsub_zero]
  constructor
  · intro h x y
    obtain ⟨a, rfl⟩ := coordVec_surjective b x
    obtain ⟨c, rfl⟩ := coordVec_surjective b y
    exact (hpt a c).mp (h a c)
  · intro h a c
    exact (hpt a c).mpr (h (coordVec b a) (coordVec b c))

private theorem coordVec_smul {ι F A : Type*} [Field F] [NonUnitalNonAssocRing A]
    [Module F A] (b : Module.Basis ι F A) (r : F) (a : A) :
    coordVec b (r • a) = r • coordVec b a := by
  ext i _
  simp

/-- Equation `(2.3)`: an algebra `A` over `F` with basis `b : Module.Basis ι F A`
and matrix of structure constants `msc b` is curled if and only if for every coordinate vector
`x : Matrix ι Unit F`, there exists `r : F` such that
`(msc b * (x ⊗ₖ x)).submatrix id (fun _ ↦ ((), ())) - r • x = 0`. -/
theorem isCurled_iff_msc_kronecker {ι F A : Type*} [Fintype ι] [Field F]
    [NonUnitalNonAssocRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (b : Module.Basis ι F A) :
    IsCurled F A ↔
      ∀ x : Matrix ι Unit F, ∃ r : F,
        (msc b * (x ⊗ₖ x)).submatrix id (fun _ ↦ ((), ())) - r • x = 0 := by
  rw [isCurled_iff]
  have hpt : ∀ a : A, (∃ r : F, a * a = r • a) ↔
      ∃ r : F,
        (msc b * (coordVec b a ⊗ₖ coordVec b a)).submatrix id (fun _ ↦ ((), ())) -
          r • coordVec b a = 0 := by
    intro a
    refine exists_congr fun r ↦ ?_
    rw [← (coordVec_injective b).eq_iff, coordVec_mul b a a, coordVec_smul, sub_eq_zero]
  constructor
  · intro h x
    obtain ⟨a, rfl⟩ := coordVec_surjective b x
    exact (hpt a).mp (h a)
  · intro h a
    exact (hpt a).mpr (h (coordVec b a))

/-- Canonical basis $\{e_1, e_2\} = \{\langle 1, 0 \rangle, \langle 0, 1 \rangle\}$ of
`StructConst2Alg M` indexed by `Fin 2`. -/
@[expose] noncomputable def structConst2Alg_basis {F : Type*} [Field F] (M : StructConst2 F) :
    Module.Basis (Fin 2) F (StructConst2Alg M) :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ ![x.fst, x.snd]
      invFun := fun v ↦ ⟨v 0, v 1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }

@[simp]
theorem structConst2Alg_basis_zero {F : Type*} [Field F] (M : StructConst2 F) :
    structConst2Alg_basis M 0 = ⟨1, 0⟩ := by
  apply (structConst2Alg_basis M).equivFun.injective
  ext i
  fin_cases i <;> simp [structConst2Alg_basis] <;> rfl

@[simp]
theorem structConst2Alg_basis_one {F : Type*} [Field F] (M : StructConst2 F) :
    structConst2Alg_basis M 1 = ⟨0, 1⟩ := by
  apply (structConst2Alg_basis M).equivFun.injective
  ext i
  fin_cases i <;> simp [structConst2Alg_basis] <;> rfl

@[simp]
theorem structConst2Alg_basis_repr_zero {F : Type*} [Field F] (M : StructConst2 F)
    (x : StructConst2Alg M) :
    (structConst2Alg_basis M).repr x 0 = x.fst :=
  rfl

@[simp]
theorem structConst2Alg_basis_repr_one {F : Type*} [Field F] (M : StructConst2 F)
    (x : StructConst2Alg M) :
    (structConst2Alg_basis M).repr x 1 = x.snd :=
  rfl

/-- The matrix of structure constants of `StructConst2Alg M` on `structConst2Alg_basis M`
recovers the eight entries `M.a₁ .. M.b₄` of `M : StructConst2 F`. -/
theorem msc_structConst2Alg {F : Type*} [Field F] (M : StructConst2 F) :
    msc (structConst2Alg_basis M) 0 (0, 0) = M.a₁ ∧
    msc (structConst2Alg_basis M) 0 (0, 1) = M.a₂ ∧
    msc (structConst2Alg_basis M) 0 (1, 0) = M.a₃ ∧
    msc (structConst2Alg_basis M) 0 (1, 1) = M.a₄ ∧
    msc (structConst2Alg_basis M) 1 (0, 0) = M.b₁ ∧
    msc (structConst2Alg_basis M) 1 (0, 1) = M.b₂ ∧
    msc (structConst2Alg_basis M) 1 (1, 0) = M.b₃ ∧
    msc (structConst2Alg_basis M) 1 (1, 1) = M.b₄ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp

end MSCKronecker

section EndoCharNeTwoThree

/-! ### 1. Theorem 4 ($\mathrm{Char}(\mathbb{F}) \neq 2, 3$) -/

/-- Canonical catalog of two-dimensional endo-commutative algebras over a field `K` with
$\mathrm{Char}(K) \neq 2, 3$ (Theorem 4). -/
inductive EndoCatalogChar0 (K : Type*) [Field K] where
  | a3Zero (α₁ β₂ : K)
  | a3Half (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a3NegHalf (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a5 (α₁ : K)
  | a7Zero (α₁ : K)
  | a7Half (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a9
  | a10 (β₁ : K) (hβ₁ : NoRootA10 β₁)
  | a11 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA11 β₁)
  | a12 (β₁ : K)
  | a13

section Char0Defs

variable {F : Type*} [Field F]

/-- Structure constant matrix associated to a catalog entry in Theorem 4. -/
@[expose] def EndoCatalogChar0.matrix : EndoCatalogChar0 F → StructConst2 F
  | .a3Zero α₁ β₂ => matA3 α₁ 0 β₂
  | .a3Half α₄ _ => matA3 (2 : F)⁻¹ α₄ (2 : F)⁻¹
  | .a3NegHalf α₄ _ => matA3 (2 : F)⁻¹ α₄ (-(2 : F)⁻¹)
  | .a5 α₁ => matA5 α₁
  | .a7Zero α₁ => matA7 α₁ 0
  | .a7Half α₄ _ => matA7 (2 : F)⁻¹ α₄
  | .a9 => matA9 F
  | .a10 β₁ _ => matA10 β₁
  | .a11 β₁ _ _ => matA11 β₁
  | .a12 β₁ => matA12 β₁
  | .a13 => matA13 F

/-- Direct computable embedding of `EndoCatalogChar0 F` into the general catalog
`CatalogChar0 F` of Theorem 1. -/
@[expose] def EndoCatalogChar0.toCatalogChar0 : EndoCatalogChar0 F → CatalogChar0 F
  | .a3Zero α₁ β₂ => .a3 α₁ 0 β₂
  | .a3Half α₄ _ => .a3 (2 : F)⁻¹ α₄ (2 : F)⁻¹
  | .a3NegHalf α₄ _ => .a3 (2 : F)⁻¹ α₄ (-(2 : F)⁻¹)
  | .a5 α₁ => .a5 α₁
  | .a7Zero α₁ => .a7 α₁ 0
  | .a7Half α₄ _ => .a7 (2 : F)⁻¹ α₄
  | .a9 => .a9
  | .a10 β₁ hβ₁ => .a10 β₁ hβ₁
  | .a11 β₁ hβ₁0 hβ₁ => .a11 β₁ hβ₁0 hβ₁
  | .a12 β₁ => .a12 β₁
  | .a13 => .a13

/-- `EndoCatalogChar0.toCatalogChar0` preserves structure constant matrices definitionally. -/
theorem endoCatalogChar0_toCatalogChar0_matrix (e : EndoCatalogChar0 F) :
    e.toCatalogChar0.matrix = e.matrix := by
  cases e <;> rfl

/-- Parameter equivalence relation on `EndoCatalogChar0 F` induced via `CatalogChar0 F`. -/
@[expose] def EquivEndoChar0 (e₁ e₂ : EndoCatalogChar0 F) : Prop :=
  EquivChar0 e₁.toCatalogChar0 e₂.toCatalogChar0

/-- Parameter-equivalent entries in `EndoCatalogChar0 F` define isomorphic algebras. -/
theorem EquivEndoChar0.nonempty_iso {e₁ e₂ : EndoCatalogChar0 F} (h : EquivEndoChar0 e₁ e₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg e₁.matrix) (StructConst2Alg e₂.matrix)) := by
  rw [← endoCatalogChar0_toCatalogChar0_matrix e₁, ← endoCatalogChar0_toCatalogChar0_matrix e₂]
  exact EquivChar0.nonempty_iso h

/-- Every algebra in `EndoCatalogChar0 F` is endo-commutative when `(2 : F) ≠ 0`. -/
theorem EndoCatalogChar0.isEndoCommutative (h2 : (2 : F) ≠ 0) (e : EndoCatalogChar0 F) :
    IsEndoCommutative (StructConst2Alg e.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases e <;>
    dsimp only [EndoCatalogChar0.matrix] <;>
    simp only [matA3_def, matA5_def, matA7_def,
      matA9_def, matA10_def, matA11_def, matA12_def, matA13_def] <;>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · field_simp [h2]
      ring

/-- Every algebra in `EndoCatalogChar0 F` has non-zero multiplication. -/
theorem EndoCatalogChar0.nontrivialMul (e : EndoCatalogChar0 F) :
    ∃ x y : StructConst2Alg e.matrix, x * y ≠ 0 := by
  rw [← endoCatalogChar0_toCatalogChar0_matrix e]
  exact e.toCatalogChar0.nontrivialMul

private theorem isEndoCommutative_catalogChar0_iff
    (h2 : (2 : F) ≠ 0) (c : CatalogChar0 F) :
    IsEndoCommutative (StructConst2Alg c.matrix) ↔
      ∃ e : EndoCatalogChar0 F, EquivChar0 c e.toCatalogChar0 := by
  classical
  constructor
  · intro hendo
    rw [StructConst2Alg.isEndoCommutative_iff_poly] at hendo
    rcases hendo with ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    cases c with
    | a1 α₁ α₂ α₄ β₁ =>
      rw [cat0_mat_a1, matA1_def] at e2 e3 e4 e5 e8
      have ha4 : α₄ = 0 := by linear_combination e3
      have hb1 : β₁ = 0 := by linear_combination e5
      subst ha4; subst hb1
      have ha12 : α₁ * α₂ = 0 := by linear_combination e2
      have ha2 : 3 * α₂ + 2 * α₂ ^ 2 + 1 = 0 := by linear_combination -e4
      have ha1 : 3 * α₁ - 2 * α₁ ^ 2 - 1 = 0 := by linear_combination e8
      rcases mul_eq_zero.mp ha12 with rfl | rfl
      · exact False.elim (one_ne_zero (by linear_combination -ha1 : (1 : F) = 0))
      · exact False.elim (one_ne_zero (by linear_combination ha2 : (1 : F) = 0))
    | a2 α₁ α₄ β₂ hα₄ =>
      rw [cat0_mat_a2, matA2_def] at e6
      exact False.elim (hα₄ (by linear_combination e6))
    | a3 α₁ α₄ β₂ =>
      rw [cat0_mat_a3, matA3_def] at e2 e4
      by_cases hα₄ : α₄ = 0
      · subst hα₄
        refine ⟨.a3Zero α₁ β₂, ?_⟩
        exact ⟨rfl, rfl, 1, one_ne_zero, by ring⟩
      · have ha1 : α₁ = (2 : F)⁻¹ := by
          have h0 : α₄ * (2 * α₁ - 1) = 0 := by linear_combination e4
          have h2a : 2 * α₁ - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hα₄
          apply mul_left_cancel₀ h2
          rw [mul_inv_cancel₀ h2]
          linear_combination h2a
        have hb2sq : (β₂ - (2 : F)⁻¹) * (β₂ + (2 : F)⁻¹) = 0 := by
          have h0 : α₄ * (α₁ ^ 2 - β₂ ^ 2) = 0 := by linear_combination e2
          have h1 : α₁ ^ 2 - β₂ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hα₄
          rw [ha1] at h1
          linear_combination -h1
        rcases mul_eq_zero.mp hb2sq with hb | hb
        · have hb2 : β₂ = (2 : F)⁻¹ := sub_eq_zero.mp hb
          subst ha1; subst hb2
          refine ⟨.a3Half α₄ hα₄, ?_⟩
          exact ⟨rfl, rfl, 1, one_ne_zero, by ring⟩
        · have hb2 : β₂ = -(2 : F)⁻¹ := eq_neg_of_add_eq_zero_left hb
          subst ha1; subst hb2
          refine ⟨.a3NegHalf α₄ hα₄, ?_⟩
          exact ⟨rfl, rfl, 1, one_ne_zero, by ring⟩
    | a4 β₁ β₂ =>
      rw [cat0_mat_a4, matA4_def] at e4
      exact False.elim (h2 (by linear_combination -e4))
    | a5 α₁ =>
      exact ⟨.a5 α₁, rfl⟩
    | a6 α₁ α₄ hα₄ =>
      rw [cat0_mat_a6, matA6_def] at e8
      exact False.elim (hα₄ (by linear_combination e8))
    | a7 α₁ α₄ =>
      rw [cat0_mat_a7, matA7_def] at e2
      by_cases hα₄ : α₄ = 0
      · subst hα₄
        refine ⟨.a7Zero α₁, ?_⟩
        exact ⟨rfl, 1, one_ne_zero, by ring⟩
      · have ha1 : α₁ = (2 : F)⁻¹ := by
          have h0 : α₄ * (2 * α₁ - 1) = 0 := by linear_combination e2
          have h2a : 2 * α₁ - 1 = 0 := (mul_eq_zero.mp h0).resolve_left hα₄
          apply mul_left_cancel₀ h2
          rw [mul_inv_cancel₀ h2]
          linear_combination h2a
        subst ha1
        refine ⟨.a7Half α₄ hα₄, ?_⟩
        exact ⟨rfl, 1, one_ne_zero, by ring⟩
    | a8 β₁ =>
      rw [cat0_mat_a8, matA8_def] at e2
      exact False.elim (h2 (by linear_combination -e2))
    | a9 =>
      exact ⟨.a9, trivial⟩
    | a10 β₁ hβ₁ =>
      exact ⟨.a10 β₁ hβ₁, Or.inl rfl⟩
    | a11 β₁ hβ₁0 hβ₁ =>
      exact ⟨.a11 β₁ hβ₁0 hβ₁, ⟨1, one_ne_zero, Or.inl (by ring)⟩⟩
    | a12 β₁ =>
      exact ⟨.a12 β₁, ⟨1, one_ne_zero, by ring⟩⟩
    | a13 =>
      exact ⟨.a13, trivial⟩
  · rintro ⟨e, he⟩
    have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c.matrix)
        (StructConst2Alg e.matrix)) := by
      rw [← endoCatalogChar0_toCatalogChar0_matrix e]
      exact EquivChar0.nonempty_iso he
    rcases hiso with ⟨φ⟩
    exact (isEndoCommutative_iff_of_equiv φ).mpr (e.isEndoCommutative h2)

end Char0Defs

/-- **Theorem 4** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`):
complete classification of non-trivial two-dimensional endo-commutative algebras over any field `F`
with $\mathrm{Char}(\mathbb{F}) \neq 2, 3$. -/
theorem classification_endoCommutative_char_ne_two_three {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsEndoCommutative A ↔
      ∃ e : EndoCatalogChar0 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix))) ∧
    (∀ e₁ e₂ : EndoCatalogChar0 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₂.matrix)) →
      EquivEndoChar0 e₁ e₂) := by
  have hclass := classification_char_ne_two_three h2 h3 A hdim hnontriv
  constructor
  · constructor
    · intro hendo
      obtain ⟨c, ⟨φ⟩⟩ := hclass.1
      have hc : IsEndoCommutative (StructConst2Alg c.matrix) :=
        (isEndoCommutative_iff_of_equiv φ).mp hendo
      obtain ⟨e, he⟩ := (isEndoCommutative_catalogChar0_iff h2 c).mp hc
      have heiso : Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)) := by
        rw [← endoCatalogChar0_toCatalogChar0_matrix e]
        exact iso_trans ⟨φ⟩ (EquivChar0.nonempty_iso he)
      exact ⟨e, heiso⟩
    · rintro ⟨e, ⟨φ⟩⟩
      exact (isEndoCommutative_iff_of_equiv φ).mpr (e.isEndoCommutative h2)
  · intro e₁ e₂ he₁ he₂
    rw [← endoCatalogChar0_toCatalogChar0_matrix e₁] at he₁
    rw [← endoCatalogChar0_toCatalogChar0_matrix e₂] at he₂
    exact hclass.2 e₁.toCatalogChar0 e₂.toCatalogChar0 he₁ he₂

/-- Quotient-class uniqueness formulation of Theorem 4: a non-trivial
two-dimensional algebra `A` over a field `F` with $\mathrm{Char}(\mathbb{F}) \neq 2, 3$ is
endo-commutative if and only if it determines a unique isomorphism class in
`Quot (@EquivEndoChar0 F _)`. -/
theorem classification_endoCommutative_char_ne_two_three_quot {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    IsEndoCommutative A ↔
      ∃! cl : Quot (@EquivEndoChar0 F _),
        Quot.liftOn cl
          (fun e ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)))
          (fun _ _ h ↦ propext
            ⟨fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar0.nonempty_iso h; ⟨e1.trans e2⟩,
             fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar0.nonempty_iso h; ⟨e1.trans e2.symm⟩⟩) :=
  endo_quot_iff_of_classification EndoCatalogChar0.matrix EquivEndoChar0
    EquivEndoChar0.nonempty_iso
    (classification_endoCommutative_char_ne_two_three h2 h3 A hdim hnontriv)

/-- Scaling equivalences in Theorem 4 (`\label{char0Endo}`, bullets 2, 3, and 6,
`main.tex:508–518, 530–534`) inherited from Theorem 1 (`iso_matA3_sq`, `iso_matA7_sq`):
for every `a ≠ 0`, $A_3(1/2, \alpha_4, \pm 1/2) \simeq A_3(1/2, a^2 \alpha_4, \pm 1/2)$ and
$A_7(1/2, \alpha_4) \simeq A_7(1/2, a^2 \alpha_4)$. -/
theorem theorem4_alpha4_scaling_equiv {F : Type*} [Field F] (α₄ a : F) (ha : a ≠ 0) :
    Nonempty (NonUnitalAlgEquiv F
      (StructConst2Alg (matA3 (2 : F)⁻¹ α₄ (2 : F)⁻¹))
      (StructConst2Alg (matA3 (2 : F)⁻¹ (a ^ 2 * α₄) (2 : F)⁻¹))) ∧
    Nonempty (NonUnitalAlgEquiv F
      (StructConst2Alg (matA3 (2 : F)⁻¹ α₄ (-(2 : F)⁻¹)))
      (StructConst2Alg (matA3 (2 : F)⁻¹ (a ^ 2 * α₄) (-(2 : F)⁻¹)))) ∧
    Nonempty (NonUnitalAlgEquiv F
      (StructConst2Alg (matA7 (2 : F)⁻¹ α₄))
      (StructConst2Alg (matA7 (2 : F)⁻¹ (a ^ 2 * α₄)))) :=
  ⟨iso_matA3_sq (2 : F)⁻¹ α₄ (2 : F)⁻¹ a ha,
   iso_matA3_sq (2 : F)⁻¹ α₄ (-(2 : F)⁻¹) a ha,
   iso_matA7_sq (2 : F)⁻¹ α₄ a ha⟩

end EndoCharNeTwoThree

section EndoCharTwo

/-! ### 2. Theorem 5 ($\mathrm{Char}(\mathbb{F}) = 2$) and Corollary 1
($\mathbb{F} = \mathbb{Z}_2$) -/

/-- Canonical catalog of two-dimensional endo-commutative algebras over a field `K` with
$\mathrm{Char}(K) = 2$ (Theorem 5, with the sharp condition $\alpha_1 \in \{0, 1\}$ on
`a4Zero`). -/
inductive EndoCatalogChar2 (K : Type*) [Field K] where
  | a2Zero (α₁ : K)
  | a3Zero (α₁ β₂ : K)
  | a4Zero (α₁ β₁ : K) (hα₁ : α₁ = 0 ∨ α₁ = 1)
  | a5OneZero
  | a6Zero (α₁ : K)
  | a7Zero (β₁ : K)
  | a8 (β₁ : K) (hβ₁ : NoRootA8_2 β₁)
  | a9 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA9_2 β₁)
  | a10 (β₁ : K)
  | a11 (β₁ : K)
  | a12

section Char2Defs

variable {F : Type*} [Field F]

/-- Structure constant matrix associated to a catalog entry in Theorem 5. -/
@[expose] def EndoCatalogChar2.matrix : EndoCatalogChar2 F → StructConst2 F
  | .a2Zero α₁ => matA2_2 α₁ 0 1
  | .a3Zero α₁ β₂ => matA3_2 α₁ 0 β₂
  | .a4Zero α₁ β₁ _ => matA4_2 α₁ β₁ 0
  | .a5OneZero => matA5_2 1 0
  | .a6Zero α₁ => matA6_2 α₁ 0
  | .a7Zero β₁ => matA7_2 0 β₁
  | .a8 β₁ _ => matA8_2 β₁
  | .a9 β₁ _ _ => matA9_2 β₁
  | .a10 β₁ => matA10_2 β₁
  | .a11 β₁ => matA11_2 β₁
  | .a12 => matA12_2 F

/-- Direct embedding of `EndoCatalogChar2 F` into `CatalogChar2 F` preserving `.matrix`
definitionally. -/
@[expose] def EndoCatalogChar2.toCatalogChar2 : EndoCatalogChar2 F → CatalogChar2 F
  | .a2Zero α₁ => .a2Zero α₁
  | .a3Zero α₁ β₂ => .a3 α₁ 0 β₂
  | .a4Zero α₁ β₁ _ => .a4 α₁ β₁ 0
  | .a5OneZero => .a5OneZero
  | .a6Zero α₁ => .a6 α₁ 0
  | .a7Zero β₁ => .a7 0 β₁
  | .a8 β₁ hβ₁ => .a8 β₁ hβ₁
  | .a9 β₁ hβ₁0 hβ₁ => .a9 β₁ hβ₁0 hβ₁
  | .a10 β₁ => .a10 β₁
  | .a11 β₁ => .a11 β₁
  | .a12 => .a12

private theorem endoCatalogChar2_toCatalogChar2_matrix (e : EndoCatalogChar2 F) :
    e.toCatalogChar2.matrix = e.matrix := by
  cases e <;> rfl

/-- Parameter equivalence relation on `EndoCatalogChar2 F`. -/
@[expose] def EquivEndoChar2 (e₁ e₂ : EndoCatalogChar2 F) : Prop :=
  EquivChar2 e₁.toCatalogChar2 e₂.toCatalogChar2

/-- Parameter-equivalent entries in `EndoCatalogChar2 F` define isomorphic algebras. -/
theorem EquivEndoChar2.nonempty_iso (h2 : (2 : F) = 0) {e₁ e₂ : EndoCatalogChar2 F}
    (h : EquivEndoChar2 e₁ e₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg e₁.matrix) (StructConst2Alg e₂.matrix)) := by
  rw [← endoCatalogChar2_toCatalogChar2_matrix e₁, ← endoCatalogChar2_toCatalogChar2_matrix e₂]
  exact EquivChar2.nonempty_iso h2 h

private theorem isEndoCommutative_endoCatalogChar2 (h2 : (2 : F) = 0) (e : EndoCatalogChar2 F) :
    IsEndoCommutative (StructConst2Alg e.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases e with
  | a4Zero α₁ β₁ hα₁ =>
    dsimp only [EndoCatalogChar2.matrix]
    rw [matA4_2_def]
    rcases hα₁ with rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals ring_nf
      all_goals
        first
        | linear_combination h2
        | linear_combination -h2
        | linear_combination β₁ * h2
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals ring_nf
      all_goals
        first
        | linear_combination h2
        | linear_combination -h2
        | linear_combination -2 * h2
        | linear_combination -3 * h2
        | linear_combination 2 * β₁ * h2
  | a2Zero _ | a3Zero _ _ | a5OneZero | a6Zero _ | a7Zero β₁
  | a8 β₁ _ | a9 β₁ _ _ | a10 β₁ | a11 β₁ | a12 =>
    dsimp only [EndoCatalogChar2.matrix]
    simp only [matA2_2_def, matA3_2_def, matA5_2_def, matA6_2_def,
      matA7_2_def, matA8_2_def, matA9_2_def, matA10_2_def, matA11_2_def, matA12_2_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals
      first
      | linear_combination h2
      | linear_combination -h2
      | linear_combination β₁ * h2
      | linear_combination -β₁ * h2

private theorem isEndoCommutative_catalogChar2_iff (h2 : (2 : F) = 0) (c : CatalogChar2 F) :
    IsEndoCommutative (StructConst2Alg c.matrix) ↔
      ∃ e : EndoCatalogChar2 F, EquivChar2 c e.toCatalogChar2 := by
  constructor
  · intro hendo
    rw [StructConst2Alg.isEndoCommutative_iff_poly] at hendo
    rcases hendo with ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    cases c with
    | a1 α₁ α₂ α₄ β₁ =>
      rw [cat2_mat_a1, matA1_2_def] at e2 e3 e4 e5 e8
      have ha4 : α₄ = 0 := by
        linear_combination e3 + (-α₄ * α₂ - α₄ * α₁) * h2
      have hb1 : β₁ = 0 := by
        linear_combination e5 - (β₁ * α₁ + β₁ * α₂) * h2
      subst ha4; subst hb1
      have ha12 : α₁ * α₂ = 0 := by
        linear_combination -e2 - α₁ * α₂ ^ 2 * h2
      have ha2 : α₂ + 1 = 0 := by
        linear_combination -e4 + (-α₂ - α₂ ^ 2 - 2 * α₂ * α₁ - α₂ ^ 2 * α₁ - α₁) * h2
      have hα₂ : α₂ = -1 := eq_neg_of_add_eq_zero_left ha2
      have hα₁ : α₁ = 0 := by linear_combination -ha12 + α₁ * hα₂
      subst hα₁; subst hα₂
      exact False.elim (one_ne_zero (by linear_combination -e8 + h2 : (1 : F) = 0))
    | a2 α₁ α₄ β₂ hα₄ =>
      rw [cat2_mat_a2, matA2_2_def] at e6
      exact False.elim (hα₄ (by linear_combination e6 - α₁ * α₄ * h2))
    | a2Zero α₁ =>
      exact ⟨.a2Zero α₁, rfl⟩
    | a3 α₁ α₄ β₂ =>
      rw [cat2_mat_a3, matA3_2_def] at e4
      have ha4 : α₄ = 0 := by
        linear_combination -e4 - α₁ * α₄ * h2
      subst ha4
      exact ⟨.a3Zero α₁ β₂, ⟨rfl, rfl, 1, one_ne_zero, by ring⟩⟩
    | a4 α₁ β₁ β₂ =>
      rw [cat2_mat_a4, matA4_2_def] at e1 e6
      have hb2 : β₂ = 0 := by
        linear_combination e6 + (β₂ ^ 2 + β₂) * h2
      subst hb2
      have hα₁ : α₁ * (α₁ - 1) = 0 := by
        linear_combination e1 - α₁ * h2
      have hα₁' : α₁ = 0 ∨ α₁ = 1 := by
        rcases mul_eq_zero.mp hα₁ with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      exact ⟨.a4Zero α₁ β₁ hα₁', ⟨rfl, rfl, 0, by ring⟩⟩
    | a5 α₁ α₄ hα₄ =>
      rw [cat2_mat_a5, matA5_2_def] at e8
      exact False.elim (hα₄ (by linear_combination e8 - α₁ * α₄ * h2))
    | a5OneZero =>
      exact ⟨.a5OneZero, trivial⟩
    | a6 α₁ α₄ =>
      rw [cat2_mat_a6, matA6_2_def] at e2
      have ha4 : α₄ = 0 := by
        linear_combination -e2 - α₁ * α₄ * h2
      subst ha4
      exact ⟨.a6Zero α₁, ⟨rfl, 1, one_ne_zero, by ring⟩⟩
    | a7 α₁ β₁ =>
      rw [cat2_mat_a7, matA7_2_def] at e1
      have ha1 : α₁ = 0 := by
        linear_combination -e1
      subst ha1
      exact ⟨.a7Zero β₁, ⟨rfl, 0, by ring⟩⟩
    | a8 β₁ hβ₁ =>
      exact ⟨.a8 β₁ hβ₁, Or.inl rfl⟩
    | a9 β₁ hβ₁0 hβ₁ =>
      exact ⟨.a9 β₁ hβ₁0 hβ₁, ⟨1, one_ne_zero, Or.inl (by ring)⟩⟩
    | a10 β₁ =>
      exact ⟨.a10 β₁, ⟨0, by ring⟩⟩
    | a11 β₁ =>
      exact ⟨.a11 β₁, ⟨0, 1, one_ne_zero, by ring⟩⟩
    | a12 =>
      exact ⟨.a12, trivial⟩
  · rintro ⟨e, he⟩
    have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c.matrix)
        (StructConst2Alg e.matrix)) := by
      rw [← endoCatalogChar2_toCatalogChar2_matrix e]
      exact EquivChar2.nonempty_iso h2 he
    rcases hiso with ⟨φ⟩
    exact (isEndoCommutative_iff_of_equiv φ).mpr (isEndoCommutative_endoCatalogChar2 h2 e)

end Char2Defs

/-- **Theorem 5** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`): complete classification of
non-trivial two-dimensional endo-commutative algebras over any field `F` with
$\mathrm{Char}(\mathbb{F}) = 2$. -/
theorem classification_endoCommutative_char_eq_two {F : Type*} [Field F]
    (h2 : (2 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsEndoCommutative A ↔
      ∃ e : EndoCatalogChar2 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix))) ∧
    (∀ e₁ e₂ : EndoCatalogChar2 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₂.matrix)) →
      EquivEndoChar2 e₁ e₂) := by
  have hclass := classification_char_eq_two h2 A hdim hnontriv
  constructor
  · constructor
    · intro hendo
      obtain ⟨c, ⟨φ⟩⟩ := hclass.1
      have hc : IsEndoCommutative (StructConst2Alg c.matrix) :=
        (isEndoCommutative_iff_of_equiv φ).mp hendo
      obtain ⟨e, he⟩ := (isEndoCommutative_catalogChar2_iff h2 c).mp hc
      have heiso : Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)) := by
        rw [← endoCatalogChar2_toCatalogChar2_matrix e]
        exact iso_trans ⟨φ⟩ (EquivChar2.nonempty_iso h2 he)
      exact ⟨e, heiso⟩
    · rintro ⟨e, ⟨φ⟩⟩
      exact (isEndoCommutative_iff_of_equiv φ).mpr (isEndoCommutative_endoCatalogChar2 h2 e)
  · intro e₁ e₂ he₁ he₂
    rw [← endoCatalogChar2_toCatalogChar2_matrix e₁] at he₁
    rw [← endoCatalogChar2_toCatalogChar2_matrix e₂] at he₂
    exact hclass.2 e₁.toCatalogChar2 e₂.toCatalogChar2 he₁ he₂

/-- Quotient-class uniqueness formulation of Theorem 5: a non-trivial two-dimensional algebra `A`
over a field `F` with $\mathrm{Char}(\mathbb{F}) = 2$ is endo-commutative if and only if it
determines a unique isomorphism class in `Quot (@EquivEndoChar2 F _)`. -/
theorem classification_endoCommutative_char_eq_two_quot {F : Type*} [Field F]
    (h2 : (2 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    IsEndoCommutative A ↔
      ∃! cl : Quot (@EquivEndoChar2 F _),
        Quot.liftOn cl
          (fun e ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)))
          (fun _ _ h ↦ propext
            ⟨fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar2.nonempty_iso h2 h; ⟨e1.trans e2⟩,
             fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar2.nonempty_iso h2 h; ⟨e1.trans e2.symm⟩⟩) :=
  endo_quot_iff_of_classification EndoCatalogChar2.matrix EquivEndoChar2
    (EquivEndoChar2.nonempty_iso h2)
    (classification_endoCommutative_char_eq_two h2 A hdim hnontriv)

/-- Counterexample showing why $\alpha_1 \in \{0, 1\}$ is required on `EndoCatalogChar2.a4Zero`
in Theorem 5: over any field `F` of characteristic $2$, $A_{4,2}(\alpha_1, \beta_1, 0)$ is not
endo-commutative whenever $\alpha_1 \neq 0$ and $\alpha_1 \neq 1$. -/
theorem counterexample_theorem5_a4Zero {F : Type*} [Field F] (h2 : (2 : F) = 0)
    {α₁ : F} (hα₁0 : α₁ ≠ 0) (hα₁1 : α₁ ≠ 1) (β₁ : F) :
    ¬ IsEndoCommutative (StructConst2Alg (matA4_2 α₁ β₁ 0)) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  rintro ⟨e1, -⟩
  rw [matA4_2_def] at e1
  have hprod : α₁ * (α₁ - 1) = 0 := by
    linear_combination -e1 + α₁ ^ 2 * h2
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact hα₁0 h0
  · exact hα₁1 (sub_eq_zero.mp h1)

/-! ### 3. Corollary 1 ($\mathbb{F} = \mathbb{Z}_2$, 20 isomorphism classes) -/

/-- Exact list of the $20$ isomorphism classes of non-trivial two-dimensional endo-commutative
algebras over $\mathbb{F} = \mathbb{Z}_2$ in Corollary 1. -/
inductive EndoCatalogZMod2 where
  | a2_001
  | a2_101
  | a3_000
  | a3_001
  | a3_100
  | a3_101
  | a4_000
  | a4_010
  | a4_100
  | a4_110
  | a5_10
  | a6_00
  | a6_10
  | a7_00
  | a7_01
  | a8_1
  | a10_0
  | a10_1
  | a11_0
  | a12
  deriving DecidableEq

/-- Structure constant matrix over `ZMod 2` for each of the $20$ algebras in Corollary 1. -/
@[expose] def EndoCatalogZMod2.matrix : EndoCatalogZMod2 → StructConst2 (ZMod 2)
  | .a2_001 => matA2_2 0 0 1
  | .a2_101 => matA2_2 1 0 1
  | .a3_000 => matA3_2 0 0 0
  | .a3_001 => matA3_2 0 0 1
  | .a3_100 => matA3_2 1 0 0
  | .a3_101 => matA3_2 1 0 1
  | .a4_000 => matA4_2 0 0 0
  | .a4_010 => matA4_2 0 1 0
  | .a4_100 => matA4_2 1 0 0
  | .a4_110 => matA4_2 1 1 0
  | .a5_10 => matA5_2 1 0
  | .a6_00 => matA6_2 0 0
  | .a6_10 => matA6_2 1 0
  | .a7_00 => matA7_2 0 0
  | .a7_01 => matA7_2 0 1
  | .a8_1 => matA8_2 1
  | .a10_0 => matA10_2 0
  | .a10_1 => matA10_2 1
  | .a11_0 => matA11_2 0
  | .a12 => matA12_2 (ZMod 2)

/-- Injection from `EndoCatalogZMod2` into `EndoCatalogChar2 (ZMod 2)` preserving `.matrix`
definitionally. -/
@[expose] def EndoCatalogZMod2.toEndoCatalogChar2 : EndoCatalogZMod2 → EndoCatalogChar2 (ZMod 2)
  | .a2_001 => .a2Zero 0
  | .a2_101 => .a2Zero 1
  | .a3_000 => .a3Zero 0 0
  | .a3_001 => .a3Zero 0 1
  | .a3_100 => .a3Zero 1 0
  | .a3_101 => .a3Zero 1 1
  | .a4_000 => .a4Zero 0 0 (Or.inl rfl)
  | .a4_010 => .a4Zero 0 1 (Or.inl rfl)
  | .a4_100 => .a4Zero 1 0 (Or.inr rfl)
  | .a4_110 => .a4Zero 1 1 (Or.inr rfl)
  | .a5_10 => .a5OneZero
  | .a6_00 => .a6Zero 0
  | .a6_10 => .a6Zero 1
  | .a7_00 => .a7Zero 0
  | .a7_01 => .a7Zero 1
  | .a8_1 => .a8 1 (fun t ↦ by fin_cases t <;> decide)
  | .a10_0 => .a10 0
  | .a10_1 => .a10 1
  | .a11_0 => .a11 0
  | .a12 => .a12

private theorem endoCatalogZMod2_matrix_eq (z : EndoCatalogZMod2) :
    z.toEndoCatalogChar2.matrix = z.matrix := by
  cases z <;> rfl

private theorem exists_zmod2_of_endoCatalogChar2 (e : EndoCatalogChar2 (ZMod 2)) :
    ∃ z : EndoCatalogZMod2,
      Nonempty (NonUnitalAlgEquiv (ZMod 2)
        (StructConst2Alg e.matrix) (StructConst2Alg z.matrix)) := by
  cases e with
  | a2Zero α₁ =>
    fin_cases α₁
    · exact ⟨.a2_001, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a2_101, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a3Zero α₁ β₂ =>
    fin_cases α₁ <;> fin_cases β₂
    · exact ⟨.a3_000, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a3_001, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a3_100, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a3_101, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a4Zero α₁ β₁ _ =>
    fin_cases α₁ <;> fin_cases β₁
    · exact ⟨.a4_000, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a4_010, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a4_100, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a4_110, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a5OneZero => exact ⟨.a5_10, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a6Zero α₁ =>
    fin_cases α₁
    · exact ⟨.a6_00, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a6_10, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a7Zero β₁ =>
    fin_cases β₁
    · exact ⟨.a7_00, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a7_01, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a8 β₁ hβ₁ =>
    fin_cases β₁
    · exact False.elim (hβ₁ 1 (by decide))
    · exact ⟨.a8_1, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a9 β₁ _ hβ₁ =>
    fin_cases β₁
    · exact False.elim (hβ₁ 0 (by decide))
    · exact False.elim (hβ₁ 1 (by decide))
  | a10 β₁ =>
    fin_cases β₁
    · exact ⟨.a10_0, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · exact ⟨.a10_1, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
  | a11 β₁ =>
    fin_cases β₁
    · exact ⟨.a11_0, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩
    · refine ⟨.a11_0, ?_⟩
      rw [← endoCatalogZMod2_matrix_eq .a11_0]
      exact EquivEndoChar2.nonempty_iso rfl ⟨1, 1, one_ne_zero, by decide⟩
  | a12 => exact ⟨.a12, ⟨NonUnitalAlgEquiv.refl (ZMod 2) _⟩⟩

private theorem eq_of_equivEndoChar2_zmod2 {z₁ z₂ : EndoCatalogZMod2}
    (h : EquivEndoChar2 z₁.toEndoCatalogChar2 z₂.toEndoCatalogChar2) :
    z₁ = z₂ := by
  cases z₁ <;> cases z₂
  all_goals
    first
    | rfl
    | exact False.elim h
    | (rcases h with ⟨a, ha⟩; revert a ha; decide)
    | cases h

/-- **Corollary 1** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`): every
non-trivial two-dimensional endo-commutative algebra over $\mathbb{F} = \mathbb{Z}_2$ is
isomorphic to a unique algebra among the $20$ representatives of `EndoCatalogZMod2`. -/
theorem classification_endoCommutative_zmod2
    (A : Type*) [NonUnitalNonAssocRing A] [Module (ZMod 2) A]
    [IsScalarTower (ZMod 2) A A] [SMulCommClass (ZMod 2) A A] [FiniteDimensional (ZMod 2) A]
    (hdim : Module.finrank (ZMod 2) A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    IsEndoCommutative A ↔
      ∃! e : EndoCatalogZMod2,
        Nonempty (NonUnitalAlgEquiv (ZMod 2) A (StructConst2Alg e.matrix)) := by
  have hclass := classification_endoCommutative_char_eq_two (rfl : (2 : ZMod 2) = 0) A hdim hnontriv
  constructor
  · intro hendo
    obtain ⟨e, he⟩ := hclass.1.mp hendo
    obtain ⟨z, hz⟩ := exists_zmod2_of_endoCatalogChar2 e
    refine ⟨z, iso_trans he hz, ?_⟩
    intro z' hz'
    rw [← endoCatalogZMod2_matrix_eq z'] at hz'
    rw [← endoCatalogZMod2_matrix_eq z] at hz
    exact eq_of_equivEndoChar2_zmod2
      (hclass.2 z'.toEndoCatalogChar2 z.toEndoCatalogChar2 hz' (iso_trans he hz))
  · rintro ⟨z, hz, _⟩
    rw [← endoCatalogZMod2_matrix_eq z] at hz
    exact hclass.1.mpr ⟨z.toEndoCatalogChar2, hz⟩

end EndoCharTwo

section EndoCharThree

/-! ### 4. Theorem 6 ($\mathrm{Char}(\mathbb{F}) = 3$) -/

/-- Canonical catalog of two-dimensional endo-commutative algebras over a field `K` with
$\mathrm{Char}(K) = 3$ (Theorem 6). -/
inductive EndoCatalogChar3 (K : Type*) [Field K] where
  | a3Zero (α₁ β₂ : K)
  | a3TwoOne (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a3TwoTwo (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a5 (α₁ : K)
  | a7Zero (α₁ : K)
  | a7Two (α₄ : K) (hα₄ : α₄ ≠ 0)
  | a9 (β₁ : K) (hβ₁ : NoRootA9_3 β₁)
  | a10 (β₁ : K) (hβ₁0 : β₁ ≠ 0) (hβ₁ : NoRootA10_3 β₁)
  | a11 (β₁ : K)
  | a12
  | a13

section Char3Defs

variable {F : Type*} [Field F]

/-- Structure constant matrix associated to a catalog entry in Theorem 6. -/
@[expose] def EndoCatalogChar3.matrix : EndoCatalogChar3 F → StructConst2 F
  | .a3Zero α₁ β₂ => matA3_3 α₁ 0 β₂
  | .a3TwoOne α₄ _ => matA3_3 2 α₄ 1
  | .a3TwoTwo α₄ _ => matA3_3 2 α₄ 2
  | .a5 α₁ => matA5_3 α₁
  | .a7Zero α₁ => matA7_3 α₁ 0
  | .a7Two α₄ _ => matA7_3 2 α₄
  | .a9 β₁ _ => matA9_3 β₁
  | .a10 β₁ _ _ => matA10_3 β₁
  | .a11 β₁ => matA11_3 β₁
  | .a12 => matA12_3 F
  | .a13 => matA13_3 F

/-- Direct embedding of `EndoCatalogChar3 F` into `CatalogChar3 F` preserving `.matrix`
definitionally. -/
@[expose] def EndoCatalogChar3.toCatalogChar3 : EndoCatalogChar3 F → CatalogChar3 F
  | .a3Zero α₁ β₂ => .a3 α₁ 0 β₂
  | .a3TwoOne α₄ _ => .a3 2 α₄ 1
  | .a3TwoTwo α₄ _ => .a3 2 α₄ 2
  | .a5 α₁ => .a5 α₁
  | .a7Zero α₁ => .a7 α₁ 0
  | .a7Two α₄ _ => .a7 2 α₄
  | .a9 β₁ hβ₁ => .a9 β₁ hβ₁
  | .a10 β₁ hβ₁0 hβ₁ => .a10 β₁ hβ₁0 hβ₁
  | .a11 β₁ => .a11 β₁
  | .a12 => .a12
  | .a13 => .a13

private theorem endoCatalogChar3_toCatalogChar3_matrix (e : EndoCatalogChar3 F) :
    e.toCatalogChar3.matrix = e.matrix := by
  cases e <;> rfl

/-- Parameter equivalence relation on `EndoCatalogChar3 F`. -/
@[expose] def EquivEndoChar3 (e₁ e₂ : EndoCatalogChar3 F) : Prop :=
  EquivChar3 e₁.toCatalogChar3 e₂.toCatalogChar3

/-- Parameter-equivalent entries in `EndoCatalogChar3 F` define isomorphic algebras. -/
theorem EquivEndoChar3.nonempty_iso (h3 : (3 : F) = 0) {e₁ e₂ : EndoCatalogChar3 F}
    (h : EquivEndoChar3 e₁ e₂) :
    Nonempty (NonUnitalAlgEquiv F (StructConst2Alg e₁.matrix) (StructConst2Alg e₂.matrix)) := by
  rw [← endoCatalogChar3_toCatalogChar3_matrix e₁, ← endoCatalogChar3_toCatalogChar3_matrix e₂]
  exact EquivChar3.nonempty_iso h3 h

private theorem isEndoCommutative_endoCatalogChar3 (h3 : (3 : F) = 0) (e : EndoCatalogChar3 F) :
    IsEndoCommutative (StructConst2Alg e.matrix) := by
  rw [StructConst2Alg.isEndoCommutative_iff_poly]
  cases e with
  | a3TwoOne α₄ _ | a3TwoTwo α₄ _ | a7Two α₄ _ =>
    dsimp only [EndoCatalogChar3.matrix]
    simp only [matA3_3_def, matA7_3_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals
      first
      | linear_combination α₄ * h3
      | linear_combination -α₄ * h3
  | a3Zero _ _ | a5 _ | a7Zero _ | a9 _ _ | a10 _ _ _ | a11 _ | a12 | a13 =>
    dsimp only [EndoCatalogChar3.matrix]
    simp only [matA3_3_def, matA5_3_def, matA7_3_def,
      matA9_3_def, matA10_3_def, matA11_3_def, matA12_3_def, matA13_3_def]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

private theorem two_ne_zero_of_three_eq_zero (h3 : (3 : F) = 0) : (2 : F) ≠ 0 := by
  intro h2
  exact one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)

private theorem isEndoCommutative_catalogChar3_iff (h3 : (3 : F) = 0) (c : CatalogChar3 F) :
    IsEndoCommutative (StructConst2Alg c.matrix) ↔
      ∃ e : EndoCatalogChar3 F, EquivChar3 c e.toCatalogChar3 := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_three_eq_zero h3
  constructor
  · intro hendo
    rw [StructConst2Alg.isEndoCommutative_iff_poly] at hendo
    rcases hendo with ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
    cases c with
    | a1 α₁ α₂ α₄ β₁ =>
      rw [cat3_mat_a1, matA1_3_def] at e1 e2 e3 e4 e5 e8
      have ha4 : α₄ = 0 := by linear_combination e3
      have hb1 : β₁ = 0 := by linear_combination e5
      subst ha4; subst hb1
      have ha12 : α₁ * α₂ = 0 := by linear_combination e2
      have ha1sq : α₁ ^ 2 - 1 = 0 := by linear_combination e8 + (α₁ ^ 2 - α₁) * h3
      have hα₁ : α₁ ≠ 0 := fun h ↦ one_ne_zero (by linear_combination -ha1sq + α₁ * h : (1 : F) = 0)
      have hα₂ : α₂ = 0 := (mul_eq_zero.mp ha12).resolve_left hα₁
      subst hα₂
      exact False.elim (h2 (by linear_combination e1 - 2 * ha1sq : (2 : F) = 0))
    | a2 α₁ α₄ β₂ hα₄ =>
      rw [cat3_mat_a2, matA2_3_def] at e6
      exact False.elim (hα₄ (by linear_combination e6))
    | a3 α₁ α₄ β₂ =>
      rw [cat3_mat_a3, matA3_3_def] at e2 e4
      by_cases hα₄ : α₄ = 0
      · subst hα₄
        exact ⟨.a3Zero α₁ β₂, ⟨rfl, rfl, 1, one_ne_zero, by ring⟩⟩
      · have ha1 : α₁ = 2 := by
          have h0 : α₄ * (α₁ - 2) = 0 := by
            linear_combination -e4 + (α₄ * α₁ - α₄) * h3
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα₄)
        have hb2sq : (β₂ - 1) * (β₂ - 2) = 0 := by
          have h0 : α₄ * (α₁ ^ 2 - β₂ ^ 2) = 0 := by linear_combination e2
          have h1 : α₁ ^ 2 - β₂ ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hα₄
          rw [ha1] at h1
          linear_combination -h1 + (2 - β₂) * h3
        rcases mul_eq_zero.mp hb2sq with hb | hb
        · have hb2 : β₂ = 1 := sub_eq_zero.mp hb
          subst ha1; subst hb2
          exact ⟨.a3TwoOne α₄ hα₄, ⟨rfl, rfl, 1, one_ne_zero, by ring⟩⟩
        · have hb2 : β₂ = 2 := sub_eq_zero.mp hb
          subst ha1; subst hb2
          exact ⟨.a3TwoTwo α₄ hα₄, ⟨rfl, rfl, 1, one_ne_zero, by ring⟩⟩
    | a4 β₁ β₂ =>
      rw [cat3_mat_a4, matA4_3_def] at e4
      exact False.elim (h2 (by linear_combination -e4))
    | a5 α₁ =>
      exact ⟨.a5 α₁, rfl⟩
    | a6 α₁ α₄ hα₄ =>
      rw [cat3_mat_a6, matA6_3_def] at e8
      exact False.elim (hα₄ (by linear_combination e8))
    | a7 α₁ α₄ =>
      rw [cat3_mat_a7, matA7_3_def] at e2
      by_cases hα₄ : α₄ = 0
      · subst hα₄
        exact ⟨.a7Zero α₁, ⟨rfl, 1, one_ne_zero, by ring⟩⟩
      · have ha1 : α₁ = 2 := by
          have h0 : α₄ * (α₁ - 2) = 0 := by
            linear_combination -e2 + (α₄ * α₁ - α₄) * h3
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hα₄)
        subst ha1
        exact ⟨.a7Two α₄ hα₄, ⟨rfl, 1, one_ne_zero, by ring⟩⟩
    | a8 β₁ =>
      rw [cat3_mat_a8, matA8_3_def] at e2
      exact False.elim (h2 (by linear_combination -e2))
    | a9 β₁ hβ₁ =>
      exact ⟨.a9 β₁ hβ₁, Or.inl rfl⟩
    | a10 β₁ hβ₁0 hβ₁ =>
      exact ⟨.a10 β₁ hβ₁0 hβ₁, ⟨1, one_ne_zero, Or.inl (by ring)⟩⟩
    | a11 β₁ =>
      exact ⟨.a11 β₁, ⟨1, one_ne_zero, by ring⟩⟩
    | a12 =>
      exact ⟨.a12, trivial⟩
    | a13 =>
      exact ⟨.a13, trivial⟩
  · rintro ⟨e, he⟩
    have hiso : Nonempty (NonUnitalAlgEquiv F (StructConst2Alg c.matrix)
        (StructConst2Alg e.matrix)) := by
      rw [← endoCatalogChar3_toCatalogChar3_matrix e]
      exact EquivChar3.nonempty_iso h3 he
    rcases hiso with ⟨φ⟩
    exact (isEndoCommutative_iff_of_equiv φ).mpr (isEndoCommutative_endoCatalogChar3 h3 e)

end Char3Defs

/-- **Theorem 6** of Asrorov–Bekbaev–Rakhimov (`arXiv:2304.00491v3`): complete classification of
non-trivial two-dimensional endo-commutative algebras over any field `F` with
$\mathrm{Char}(\mathbb{F}) = 3$. -/
theorem classification_endoCommutative_char_eq_three {F : Type*} [Field F]
    (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    (IsEndoCommutative A ↔
      ∃ e : EndoCatalogChar3 F,
        Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix))) ∧
    (∀ e₁ e₂ : EndoCatalogChar3 F,
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₁.matrix)) →
      Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e₂.matrix)) →
      EquivEndoChar3 e₁ e₂) := by
  have hclass := classification_char_eq_three h3 A hdim hnontriv
  constructor
  · constructor
    · intro hendo
      obtain ⟨c, ⟨φ⟩⟩ := hclass.1
      have hc : IsEndoCommutative (StructConst2Alg c.matrix) :=
        (isEndoCommutative_iff_of_equiv φ).mp hendo
      obtain ⟨e, he⟩ := (isEndoCommutative_catalogChar3_iff h3 c).mp hc
      have heiso : Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)) := by
        rw [← endoCatalogChar3_toCatalogChar3_matrix e]
        exact iso_trans ⟨φ⟩ (EquivChar3.nonempty_iso h3 he)
      exact ⟨e, heiso⟩
    · rintro ⟨e, ⟨φ⟩⟩
      exact (isEndoCommutative_iff_of_equiv φ).mpr (isEndoCommutative_endoCatalogChar3 h3 e)
  · intro e₁ e₂ he₁ he₂
    rw [← endoCatalogChar3_toCatalogChar3_matrix e₁] at he₁
    rw [← endoCatalogChar3_toCatalogChar3_matrix e₂] at he₂
    exact hclass.2 e₁.toCatalogChar3 e₂.toCatalogChar3 he₁ he₂

/-- Quotient-class uniqueness formulation of Theorem 6: a non-trivial two-dimensional algebra `A`
over a field `F` with $\mathrm{Char}(\mathbb{F}) = 3$ is endo-commutative if and only if it
determines a unique isomorphism class in `Quot (@EquivEndoChar3 F _)`. -/
theorem classification_endoCommutative_char_eq_three_quot {F : Type*} [Field F]
    (h3 : (3 : F) = 0)
    (A : Type*) [NonUnitalNonAssocRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] [FiniteDimensional F A]
    (hdim : Module.finrank F A = 2)
    (hnontriv : ∃ x y : A, x * y ≠ 0) :
    IsEndoCommutative A ↔
      ∃! cl : Quot (@EquivEndoChar3 F _),
        Quot.liftOn cl
          (fun e ↦ Nonempty (NonUnitalAlgEquiv F A (StructConst2Alg e.matrix)))
          (fun _ _ h ↦ propext
            ⟨fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar3.nonempty_iso h3 h; ⟨e1.trans e2⟩,
             fun ⟨e1⟩ ↦ let ⟨e2⟩ := EquivEndoChar3.nonempty_iso h3 h; ⟨e1.trans e2.symm⟩⟩) :=
  endo_quot_iff_of_classification EndoCatalogChar3.matrix EquivEndoChar3
    (EquivEndoChar3.nonempty_iso h3)
    (classification_endoCommutative_char_eq_three h3 A hdim hnontriv)

end EndoCharThree

end Papers.arxiv_2304_00491
