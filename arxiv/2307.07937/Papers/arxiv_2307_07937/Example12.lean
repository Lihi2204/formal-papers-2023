module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Yuri Nikolayevsky, Joseph A.
   Wolf, Shaoxiang Zhang, "Pseudo-Riemannian geodesic orbit nilmanifolds of signature
   $\boldsymbol{(n-2,2)}$", arXiv:2307.07937, https://arxiv.org/abs/2307.07937. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07937.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twelve-Dimensional $4$-Step Nilpotent Geodesic Orbit Example and Non-Vacuity Witnesses

This module constructs the $12$-dimensional nilpotent metric Lie algebra of Subsection 2.3, showing
that the $2$-step nilpotency conclusion for geodesic orbit nilmanifolds with nondegenerate derived
algebra already fails when the derived algebra is Lorentz of signature $(3, 1)$ and the ambient
signature is $(8, 4)$. It also constructs explicit non-abelian trans-Lorentz geodesic orbit
nilpotent Lie algebras witnessing joint satisfiability of the hypotheses of Theorems 1 and 2
(nondegenerate and degenerate derived algebra, respectively). All proofs use only standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2307_07937.Example12`, `Papers.arxiv_2307_07937.example12Form`: the
  $12$-dimensional $4$-step nilpotent metric Lie algebra of signature $(8, 4)$.
* `Papers.arxiv_2307_07937.example12Deriv`: the skew-symmetric derivation satisfying the
  geodesic orbit equation on `Example12`.
* `Papers.arxiv_2307_07937.example12_isGeodesicOrbit`,
  `Papers.arxiv_2307_07937.example12_nilpotencyLength`,
  `Papers.arxiv_2307_07937.example12_derived_isLorentzMetric`,
  `Papers.arxiv_2307_07937.example12Form_sigPos`,
  `Papers.arxiv_2307_07937.example12Form_sigNeg`: verified structural and metric properties of
  `Example12`.
* `Papers.arxiv_2307_07937.NondegWitness`, `Papers.arxiv_2307_07937.nondegWitnessForm`:
  $5$-dimensional non-abelian trans-Lorentz geodesic orbit nilpotent Lie algebra with nondegenerate
  derived algebra.
* `Papers.arxiv_2307_07937.DegWitness`, `Papers.arxiv_2307_07937.degWitnessForm`:
  $4$-dimensional non-abelian trans-Lorentz geodesic orbit nilpotent Lie algebra with degenerate
  derived algebra.

## Source correspondence

In `main.tex` (`arXiv:2307.07937`):
* Subsection 2.3 (`ss:ex`): `Example12`, `example12Form`, `example12Deriv`,
  `finrank_example12`, `finrank_example12_derived`, `finrank_example12_ortho`,
  `example12_derived_isLorentzMetric`, `example12_ortho_sigPos`, `example12_ortho_sigNeg`,
  `example12Form_sigPos`, `example12Form_sigNeg`, `example12_derived_isLieAbelian`,
  `example12_nilpotencyLength`, `example12_isGeodesicOrbit`.
* Joint satisfiability of Theorem 1 (`th:nondeg`) and Theorem 2 (`th:deg`):
  `NondegWitness`, `DegWitness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_07937

open LinearMap (BilinForm)

/-! ### Shared signature helper -/

private theorem sigPos_sigNeg_of_ortho_witnesses {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {B : BilinForm ℝ V} (hSymm : B.IsSymm) (hnd : B.Nondegenerate)
    {p q : ℕ} (hpq : p + q = Module.finrank ℝ V)
    (u : Fin p → V) (huO : B.iIsOrtho u) (huP : ∀ i, 0 < B (u i) (u i))
    (v : Fin q → V) (hvO : B.iIsOrtho v) (hvN : ∀ j, B (v j) (v j) < 0) :
    sigPos B.toQuadraticMap = p ∧ sigNeg B.toQuadraticMap = q := by
  have hp : p ≤ sigPos B.toQuadraticMap := by
    simpa using B.card_le_sigPos_toQuadraticMap_of_iIsOrtho huO huP
  have hq : q ≤ sigNeg B.toQuadraticMap := by
    simpa using B.card_le_sigNeg_toQuadraticMap_of_iIsOrtho hvO hvN
  have htot : sigPos B.toQuadraticMap + sigNeg B.toQuadraticMap = Module.finrank ℝ V := by
    apply QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    refine QuadraticMap.nondegenerate_polar_iff.mp ⟨fun x hx ↦ hnd.1 x fun y ↦ ?_,
      fun y hy ↦ hnd.2 y fun x ↦ ?_⟩
    · have h0 := hx y
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
        hSymm.eq y x] at h0
      linarith
    · have h0 := hy x
      rw [QuadraticMap.polarBilin_apply_apply, LinearMap.BilinMap.polar_toQuadraticMap,
        hSymm.eq y x] at h0
      linarith
  omega

/-! ### Twelve-dimensional $4$-step nilpotent geodesic orbit Lie algebra -/

/-- Underlying vector space of the $12$-dimensional nilpotent metric Lie algebra
$\mathfrak{n} = \mathfrak{v} \oplus \mathfrak{n}'$, with coordinates $(x_1,\dots,x_4)$ in the
basis $\{e_1,\dots,e_4\}$ of $\mathfrak{n}'$ and $(y_1,\dots,y_8)$ in the basis
$\{f_1,\dots,f_8\}$ of $\mathfrak{v}$. -/
@[ext]
structure Example12 where
  /-- Coordinate along $e_1 \in \mathfrak{n}'$. -/
  x₁ : ℝ
  /-- Coordinate along $e_2 \in \mathfrak{n}'$. -/
  x₂ : ℝ
  /-- Coordinate along $e_3 \in \mathfrak{n}'$. -/
  x₃ : ℝ
  /-- Coordinate along $e_4 \in \mathfrak{n}'$. -/
  x₄ : ℝ
  /-- Coordinate along $f_1 \in \mathfrak{v}$. -/
  y₁ : ℝ
  /-- Coordinate along $f_2 \in \mathfrak{v}$. -/
  y₂ : ℝ
  /-- Coordinate along $f_3 \in \mathfrak{v}$. -/
  y₃ : ℝ
  /-- Coordinate along $f_4 \in \mathfrak{v}$. -/
  y₄ : ℝ
  /-- Coordinate along $f_5 \in \mathfrak{v}$. -/
  y₅ : ℝ
  /-- Coordinate along $f_6 \in \mathfrak{v}$. -/
  y₆ : ℝ
  /-- Coordinate along $f_7 \in \mathfrak{v}$. -/
  y₇ : ℝ
  /-- Coordinate along $f_8 \in \mathfrak{v}$. -/
  y₈ : ℝ

namespace Example12

instance instZero : Zero Example12 :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

instance instAdd : Add Example12 :=
  ⟨fun a b ↦
    ⟨a.x₁ + b.x₁, a.x₂ + b.x₂, a.x₃ + b.x₃, a.x₄ + b.x₄,
     a.y₁ + b.y₁, a.y₂ + b.y₂, a.y₃ + b.y₃, a.y₄ + b.y₄,
     a.y₅ + b.y₅, a.y₆ + b.y₆, a.y₇ + b.y₇, a.y₈ + b.y₈⟩⟩

instance instNeg : Neg Example12 :=
  ⟨fun a ↦
    ⟨-a.x₁, -a.x₂, -a.x₃, -a.x₄, -a.y₁, -a.y₂, -a.y₃, -a.y₄, -a.y₅, -a.y₆, -a.y₇, -a.y₈⟩⟩

instance instSub : Sub Example12 :=
  ⟨fun a b ↦ a + -b⟩

instance instSMul : SMul ℝ Example12 :=
  ⟨fun r a ↦
    ⟨r * a.x₁, r * a.x₂, r * a.x₃, r * a.x₄,
     r * a.y₁, r * a.y₂, r * a.y₃, r * a.y₄,
     r * a.y₅, r * a.y₆, r * a.y₇, r * a.y₈⟩⟩

instance instBracket : Bracket Example12 Example12 :=
  ⟨fun a b ↦
    ⟨a.y₁ * b.y₂ - a.y₂ * b.y₁,
     (a.y₁ * b.x₁ - a.x₁ * b.y₁) + (a.y₁ * b.y₆ - a.y₆ * b.y₁),
     (a.y₂ * b.x₁ - a.x₁ * b.y₂) + (a.y₂ * b.y₆ - a.y₆ * b.y₂),
     -(a.y₁ * b.x₂ - a.x₂ * b.y₁) - (a.y₂ * b.x₃ - a.x₃ * b.y₂) +
       (a.y₁ * b.y₄ - a.y₄ * b.y₁) + (a.y₂ * b.y₅ - a.y₅ * b.y₂),
     0, 0, 0, 0, 0, 0, 0, 0⟩⟩

@[simp] private lemma zero_x₁ : (0 : Example12).x₁ = 0 := rfl
@[simp] private lemma zero_x₂ : (0 : Example12).x₂ = 0 := rfl
@[simp] private lemma zero_x₃ : (0 : Example12).x₃ = 0 := rfl
@[simp] private lemma zero_x₄ : (0 : Example12).x₄ = 0 := rfl
@[simp] private lemma zero_y₁ : (0 : Example12).y₁ = 0 := rfl
@[simp] private lemma zero_y₂ : (0 : Example12).y₂ = 0 := rfl
@[simp] private lemma zero_y₃ : (0 : Example12).y₃ = 0 := rfl
@[simp] private lemma zero_y₄ : (0 : Example12).y₄ = 0 := rfl
@[simp] private lemma zero_y₅ : (0 : Example12).y₅ = 0 := rfl
@[simp] private lemma zero_y₆ : (0 : Example12).y₆ = 0 := rfl
@[simp] private lemma zero_y₇ : (0 : Example12).y₇ = 0 := rfl
@[simp] private lemma zero_y₈ : (0 : Example12).y₈ = 0 := rfl

@[simp] private lemma add_x₁ (a b : Example12) : (a + b).x₁ = a.x₁ + b.x₁ := rfl
@[simp] private lemma add_x₂ (a b : Example12) : (a + b).x₂ = a.x₂ + b.x₂ := rfl
@[simp] private lemma add_x₃ (a b : Example12) : (a + b).x₃ = a.x₃ + b.x₃ := rfl
@[simp] private lemma add_x₄ (a b : Example12) : (a + b).x₄ = a.x₄ + b.x₄ := rfl
@[simp] private lemma add_y₁ (a b : Example12) : (a + b).y₁ = a.y₁ + b.y₁ := rfl
@[simp] private lemma add_y₂ (a b : Example12) : (a + b).y₂ = a.y₂ + b.y₂ := rfl
@[simp] private lemma add_y₃ (a b : Example12) : (a + b).y₃ = a.y₃ + b.y₃ := rfl
@[simp] private lemma add_y₄ (a b : Example12) : (a + b).y₄ = a.y₄ + b.y₄ := rfl
@[simp] private lemma add_y₅ (a b : Example12) : (a + b).y₅ = a.y₅ + b.y₅ := rfl
@[simp] private lemma add_y₆ (a b : Example12) : (a + b).y₆ = a.y₆ + b.y₆ := rfl
@[simp] private lemma add_y₇ (a b : Example12) : (a + b).y₇ = a.y₇ + b.y₇ := rfl
@[simp] private lemma add_y₈ (a b : Example12) : (a + b).y₈ = a.y₈ + b.y₈ := rfl

@[simp] private lemma neg_x₁ (a : Example12) : (-a).x₁ = -a.x₁ := rfl
@[simp] private lemma neg_x₂ (a : Example12) : (-a).x₂ = -a.x₂ := rfl
@[simp] private lemma neg_x₃ (a : Example12) : (-a).x₃ = -a.x₃ := rfl
@[simp] private lemma neg_x₄ (a : Example12) : (-a).x₄ = -a.x₄ := rfl
@[simp] private lemma neg_y₁ (a : Example12) : (-a).y₁ = -a.y₁ := rfl
@[simp] private lemma neg_y₂ (a : Example12) : (-a).y₂ = -a.y₂ := rfl
@[simp] private lemma neg_y₃ (a : Example12) : (-a).y₃ = -a.y₃ := rfl
@[simp] private lemma neg_y₄ (a : Example12) : (-a).y₄ = -a.y₄ := rfl
@[simp] private lemma neg_y₅ (a : Example12) : (-a).y₅ = -a.y₅ := rfl
@[simp] private lemma neg_y₆ (a : Example12) : (-a).y₆ = -a.y₆ := rfl
@[simp] private lemma neg_y₇ (a : Example12) : (-a).y₇ = -a.y₇ := rfl
@[simp] private lemma neg_y₈ (a : Example12) : (-a).y₈ = -a.y₈ := rfl

@[simp] private lemma sub_x₁ (a b : Example12) : (a - b).x₁ = a.x₁ - b.x₁ :=
  sub_eq_add_neg a.x₁ b.x₁
@[simp] private lemma sub_x₂ (a b : Example12) : (a - b).x₂ = a.x₂ - b.x₂ :=
  sub_eq_add_neg a.x₂ b.x₂
@[simp] private lemma sub_x₃ (a b : Example12) : (a - b).x₃ = a.x₃ - b.x₃ :=
  sub_eq_add_neg a.x₃ b.x₃
@[simp] private lemma sub_x₄ (a b : Example12) : (a - b).x₄ = a.x₄ - b.x₄ :=
  sub_eq_add_neg a.x₄ b.x₄
@[simp] private lemma sub_y₁ (a b : Example12) : (a - b).y₁ = a.y₁ - b.y₁ :=
  sub_eq_add_neg a.y₁ b.y₁
@[simp] private lemma sub_y₂ (a b : Example12) : (a - b).y₂ = a.y₂ - b.y₂ :=
  sub_eq_add_neg a.y₂ b.y₂
@[simp] private lemma sub_y₃ (a b : Example12) : (a - b).y₃ = a.y₃ - b.y₃ :=
  sub_eq_add_neg a.y₃ b.y₃
@[simp] private lemma sub_y₄ (a b : Example12) : (a - b).y₄ = a.y₄ - b.y₄ :=
  sub_eq_add_neg a.y₄ b.y₄
@[simp] private lemma sub_y₅ (a b : Example12) : (a - b).y₅ = a.y₅ - b.y₅ :=
  sub_eq_add_neg a.y₅ b.y₅
@[simp] private lemma sub_y₆ (a b : Example12) : (a - b).y₆ = a.y₆ - b.y₆ :=
  sub_eq_add_neg a.y₆ b.y₆
@[simp] private lemma sub_y₇ (a b : Example12) : (a - b).y₇ = a.y₇ - b.y₇ :=
  sub_eq_add_neg a.y₇ b.y₇
@[simp] private lemma sub_y₈ (a b : Example12) : (a - b).y₈ = a.y₈ - b.y₈ :=
  sub_eq_add_neg a.y₈ b.y₈

@[simp] private lemma smul_x₁ (r : ℝ) (a : Example12) : (r • a).x₁ = r * a.x₁ := rfl
@[simp] private lemma smul_x₂ (r : ℝ) (a : Example12) : (r • a).x₂ = r * a.x₂ := rfl
@[simp] private lemma smul_x₃ (r : ℝ) (a : Example12) : (r • a).x₃ = r * a.x₃ := rfl
@[simp] private lemma smul_x₄ (r : ℝ) (a : Example12) : (r • a).x₄ = r * a.x₄ := rfl
@[simp] private lemma smul_y₁ (r : ℝ) (a : Example12) : (r • a).y₁ = r * a.y₁ := rfl
@[simp] private lemma smul_y₂ (r : ℝ) (a : Example12) : (r • a).y₂ = r * a.y₂ := rfl
@[simp] private lemma smul_y₃ (r : ℝ) (a : Example12) : (r • a).y₃ = r * a.y₃ := rfl
@[simp] private lemma smul_y₄ (r : ℝ) (a : Example12) : (r • a).y₄ = r * a.y₄ := rfl
@[simp] private lemma smul_y₅ (r : ℝ) (a : Example12) : (r • a).y₅ = r * a.y₅ := rfl
@[simp] private lemma smul_y₆ (r : ℝ) (a : Example12) : (r • a).y₆ = r * a.y₆ := rfl
@[simp] private lemma smul_y₇ (r : ℝ) (a : Example12) : (r • a).y₇ = r * a.y₇ := rfl
@[simp] private lemma smul_y₈ (r : ℝ) (a : Example12) : (r • a).y₈ = r * a.y₈ := rfl

@[simp] private lemma bracket_x₁ (a b : Example12) :
    ⁅a, b⁆.x₁ = a.y₁ * b.y₂ - a.y₂ * b.y₁ := rfl
@[simp] private lemma bracket_x₂ (a b : Example12) :
    ⁅a, b⁆.x₂ = (a.y₁ * b.x₁ - a.x₁ * b.y₁) + (a.y₁ * b.y₆ - a.y₆ * b.y₁) := rfl
@[simp] private lemma bracket_x₃ (a b : Example12) :
    ⁅a, b⁆.x₃ = (a.y₂ * b.x₁ - a.x₁ * b.y₂) + (a.y₂ * b.y₆ - a.y₆ * b.y₂) := rfl
@[simp] private lemma bracket_x₄ (a b : Example12) :
    ⁅a, b⁆.x₄ = -(a.y₁ * b.x₂ - a.x₂ * b.y₁) - (a.y₂ * b.x₃ - a.x₃ * b.y₂) +
      (a.y₁ * b.y₄ - a.y₄ * b.y₁) + (a.y₂ * b.y₅ - a.y₅ * b.y₂) := rfl
@[simp] private lemma bracket_y₁ (a b : Example12) : ⁅a, b⁆.y₁ = 0 := rfl
@[simp] private lemma bracket_y₂ (a b : Example12) : ⁅a, b⁆.y₂ = 0 := rfl
@[simp] private lemma bracket_y₃ (a b : Example12) : ⁅a, b⁆.y₃ = 0 := rfl
@[simp] private lemma bracket_y₄ (a b : Example12) : ⁅a, b⁆.y₄ = 0 := rfl
@[simp] private lemma bracket_y₅ (a b : Example12) : ⁅a, b⁆.y₅ = 0 := rfl
@[simp] private lemma bracket_y₆ (a b : Example12) : ⁅a, b⁆.y₆ = 0 := rfl
@[simp] private lemma bracket_y₇ (a b : Example12) : ⁅a, b⁆.y₇ = 0 := rfl
@[simp] private lemma bracket_y₈ (a b : Example12) : ⁅a, b⁆.y₈ = 0 := rfl

instance instAddCommGroup : AddCommGroup Example12 where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ Example12 where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp <;> ring
  add_smul r s a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

instance instLieRing : LieRing Example12 where
  add_lie a b c := by ext <;> simp <;> ring
  lie_add a b c := by ext <;> simp <;> ring
  lie_self a := by ext <;> simp <;> ring
  leibniz_lie a b c := by ext <;> simp <;> ring
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp

instance instLieAlgebra : LieAlgebra ℝ Example12 where
  lie_smul r a b := by ext <;> simp <;> ring

end Example12

/-- Linear isomorphism identifying `Example12` with `Fin 12 → ℝ`. -/
def example12Equiv : Example12 ≃ₗ[ℝ] (Fin 12 → ℝ) where
  toFun a := ![a.x₁, a.x₂, a.x₃, a.x₄, a.y₁, a.y₂, a.y₃, a.y₄, a.y₅, a.y₆, a.y₇, a.y₈]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7, v 8, v 9, v 10, v 11⟩
  left_inv a := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

instance instFiniteDimensionalExample12 : FiniteDimensional ℝ Example12 :=
  example12Equiv.symm.finiteDimensional

/-- Dimension $\dim \mathfrak{n} = 12$ of `Example12`. -/
theorem finrank_example12 : Module.finrank ℝ Example12 = 12 := by
  rw [example12Equiv.finrank_eq, Module.finrank_fin_fun]

/-- Indefinite symmetric bilinear form on `Example12` of signature $(8, 4)$. -/
def example12Form : BilinForm ℝ Example12 :=
  LinearMap.mk₂ ℝ
    (fun a b ↦
      a.x₁ * b.x₄ + a.x₄ * b.x₁ + a.x₂ * b.x₂ + a.x₃ * b.x₃ +
      a.y₁ * b.y₇ + a.y₇ * b.y₁ + a.y₂ * b.y₈ + a.y₈ * b.y₂ +
      a.y₃ * b.y₆ + a.y₆ * b.y₃ + a.y₄ * b.y₄ + a.y₅ * b.y₅)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)

@[simp]
theorem example12Form_apply (a b : Example12) :
    example12Form a b =
      a.x₁ * b.x₄ + a.x₄ * b.x₁ + a.x₂ * b.x₂ + a.x₃ * b.x₃ +
      a.y₁ * b.y₇ + a.y₇ * b.y₁ + a.y₂ * b.y₈ + a.y₈ * b.y₂ +
      a.y₃ * b.y₆ + a.y₆ * b.y₃ + a.y₄ * b.y₄ + a.y₅ * b.y₅ := by
  rfl

/-- Symmetry of `example12Form`. -/
theorem example12Form_isSymm : example12Form.IsSymm :=
  ⟨fun a b ↦ by simp [example12Form_apply]; ring⟩

/-- Nondegeneracy of `example12Form`. -/
theorem example12Form_nondegenerate : example12Form.Nondegenerate := by
  have hL : ∀ a : Example12, (∀ b : Example12, example12Form a b = 0) → a = 0 := by
    intro a ha
    have hx₁ := ha ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have hx₂ := ha ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have hx₃ := ha ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have hx₄ := ha ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    have hy₁ := ha ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩
    have hy₂ := ha ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩
    have hy₃ := ha ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩
    have hy₄ := ha ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩
    have hy₅ := ha ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩
    have hy₆ := ha ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
    have hy₇ := ha ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
    have hy₈ := ha ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
    simp only [example12Form_apply] at hx₁ hx₂ hx₃ hx₄ hy₁ hy₂ hy₃ hy₄ hy₅ hy₆ hy₇ hy₈
    ext <;> simp <;> linarith
  exact ⟨hL, fun b hb ↦ hL b fun a ↦ by rw [example12Form_isSymm.eq]; exact hb a⟩

/-- Characterisation of the derived algebra $\mathfrak{n}'$ of `Example12` as the subspace where
$y_1 = \dots = y_8 = 0$. -/
theorem mem_example12_derived_iff (a : Example12) :
    a ∈ (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12) ↔
      a.y₁ = 0 ∧ a.y₂ = 0 ∧ a.y₃ = 0 ∧ a.y₄ = 0 ∧
      a.y₅ = 0 ∧ a.y₆ = 0 ∧ a.y₇ = 0 ∧ a.y₈ = 0 := by
  rw [LieAlgebra.coe_derivedSeries_one_eq]
  constructor
  · intro ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, v, rfl⟩
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · intro u v _ _ hu hv
      rcases hu with ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩
      rcases hv with ⟨v1, v2, v3, v4, v5, v6, v7, v8⟩
      exact ⟨by simp [u1, v1], by simp [u2, v2], by simp [u3, v3], by simp [u4, v4],
             by simp [u5, v5], by simp [u6, v6], by simp [u7, v7], by simp [u8, v8]⟩
    · intro r u _ hu
      rcases hu with ⟨u1, u2, u3, u4, u5, u6, u7, u8⟩
      exact ⟨by simp [u1], by simp [u2], by simp [u3], by simp [u4],
             by simp [u5], by simp [u6], by simp [u7], by simp [u8]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have he₁ : (⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) ∈
        Submodule.span ℝ {z : Example12 | ∃ u v : Example12, ⁅u, v⁆ = z} :=
      Submodule.subset_span ⟨⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
        ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩, by ext <;> simp⟩
    have he₂ : (⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) ∈
        Submodule.span ℝ {z : Example12 | ∃ u v : Example12, ⁅u, v⁆ = z} :=
      Submodule.subset_span ⟨⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
        ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by ext <;> simp⟩
    have he₃ : (⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) ∈
        Submodule.span ℝ {z : Example12 | ∃ u v : Example12, ⁅u, v⁆ = z} :=
      Submodule.subset_span ⟨⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
        ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩, by ext <;> simp⟩
    have he₄ : (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) ∈
        Submodule.span ℝ {z : Example12 | ∃ u v : Example12, ⁅u, v⁆ = z} :=
      Submodule.subset_span ⟨⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
        ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩, by ext <;> simp⟩
    have haEq : a =
        a.x₁ • (⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) +
        a.x₂ • (⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) +
        a.x₃ • (⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) +
        a.x₄ • (⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Example12) := by
      ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]
    rw [haEq]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ he₁) (Submodule.smul_mem _ _ he₂))
      (Submodule.smul_mem _ _ he₃)) (Submodule.smul_mem _ _ he₄)

/-- Characterisation of the orthogonal complement $\mathfrak{v} = (\mathfrak{n}')^\perp$ of
`Example12` as the subspace where $x_1 = x_2 = x_3 = x_4 = 0$. -/
theorem mem_example12_ortho_iff (a : Example12) :
    a ∈ example12Form.orthogonal (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12) ↔
      a.x₁ = 0 ∧ a.x₂ = 0 ∧ a.x₃ = 0 ∧ a.x₄ = 0 := by
  rw [example12Form.mem_orthogonal_iff]
  constructor
  · intro ha
    have h1 := ha ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ((mem_example12_derived_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h2 := ha ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ((mem_example12_derived_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h3 := ha ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ((mem_example12_derived_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    have h4 := ha ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ((mem_example12_derived_iff _).mpr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    simp only [example12Form_apply] at h1 h2 h3 h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩ b hb
    rcases (mem_example12_derived_iff b).mp hb with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
    simp [example12Form_apply, h1, h2, h3, h4, b1, b2, b3, b4, b5, b6, b7, b8]

/-- Dimension $\dim \mathfrak{n}' = 4$ of the derived algebra of `Example12`. -/
theorem finrank_example12_derived :
    Module.finrank ℝ (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12) = 4 := by
  let e : (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun a ↦ ![a.1.x₁, a.1.x₂, a.1.x₃, a.1.x₄]
      invFun := fun v ↦ ⟨⟨v 0, v 1, v 2, v 3, 0, 0, 0, 0, 0, 0, 0, 0⟩,
        (mem_example12_derived_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases (mem_example12_derived_iff a).mp ha with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
        apply Subtype.ext; ext <;> simp [h1, h2, h3, h4, h5, h6, h7, h8]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Dimension $\dim \mathfrak{v} = 8$ of the orthogonal complement of $\mathfrak{n}'$ in
`Example12`. -/
theorem finrank_example12_ortho :
    Module.finrank ℝ
      (example12Form.orthogonal (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)) =
      8 := by
  let V := example12Form.orthogonal
    (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)
  let e : V ≃ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun a ↦
        ![a.1.y₁, a.1.y₂, a.1.y₃, a.1.y₄, a.1.y₅, a.1.y₆, a.1.y₇, a.1.y₈]
      invFun := fun v ↦ ⟨⟨0, 0, 0, 0, v 0, v 1, v 2, v 3, v 4, v 5, v 6, v 7⟩,
        (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases (mem_example12_ortho_iff a).mp ha with ⟨h1, h2, h3, h4⟩
        apply Subtype.ext; ext <;> simp [h1, h2, h3, h4]
      right_inv := fun v ↦ by ext i; fin_cases i <;> rfl
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> rfl }
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- The restriction of `example12Form` to $\mathfrak{n}'$ is nondegenerate. -/
theorem example12_derived_nondegenerate :
    (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)).Nondegenerate := by
  have hL :
      ∀ a : (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12),
        (∀ b : (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12),
          example12Form a.1 b.1 = 0) → a = 0 := by
    intro ⟨a, ha⟩ h
    rcases (mem_example12_derived_iff a).mp ha with ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩
    have hx₁ := h ⟨⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_derived_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hx₂ := h ⟨⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_derived_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hx₃ := h ⟨⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_derived_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    have hx₄ := h ⟨⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_derived_iff _).mpr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    simp only [example12Form_apply] at hx₁ hx₂ hx₃ hx₄
    apply Subtype.ext; ext <;> simp <;> linarith
  exact ⟨hL, fun b hb ↦ hL b fun a ↦ by rw [example12Form_isSymm.eq]; exact hb a⟩

/-- The restriction of `example12Form` to $\mathfrak{v} = (\mathfrak{n}')^\perp$ is
nondegenerate. -/
theorem example12_ortho_nondegenerate :
    (example12Form.restrict
      (example12Form.orthogonal
        (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12))).Nondegenerate := by
  have hL :
      ∀ a : example12Form.orthogonal
          (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12),
        (∀ b : example12Form.orthogonal
            (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12),
          example12Form a.1 b.1 = 0) → a = 0 := by
    intro ⟨a, ha⟩ h
    rcases (mem_example12_ortho_iff a).mp ha with ⟨x1, x2, x3, x4⟩
    have hy₁ := h ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₂ := h ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₃ := h ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₄ := h ⟨⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₅ := h ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₆ := h ⟨⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₇ := h ⟨⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    have hy₈ := h ⟨⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩,
      (mem_example12_ortho_iff _).mpr ⟨rfl, rfl, rfl, rfl⟩⟩
    simp only [example12Form_apply] at hy₁ hy₂ hy₃ hy₄ hy₅ hy₆ hy₇ hy₈
    apply Subtype.ext; ext <;> simp <;> linarith
  exact ⟨hL, fun b hb ↦ hL b fun a ↦ by rw [example12Form_isSymm.eq]; exact hb a⟩

private theorem example12_derived_sig :
    sigPos (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)).toQuadraticMap = 3 ∧
    sigNeg (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)).toQuadraticMap = 1 := by
  let W := (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)
  let mkW (a : Example12) (h : a.y₁ = 0 ∧ a.y₂ = 0 ∧ a.y₃ = 0 ∧ a.y₄ = 0 ∧
      a.y₅ = 0 ∧ a.y₆ = 0 ∧ a.y₇ = 0 ∧ a.y₈ = 0) : W :=
    ⟨a, (mem_example12_derived_iff a).mpr h⟩
  let u : Fin 3 → W :=
    ![mkW ⟨1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      mkW ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      mkW ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  let v : Fin 1 → W :=
    ![mkW ⟨1, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩]
  refine sigPos_sigNeg_of_ortho_witnesses (example12Form_isSymm.restrict W)
    example12_derived_nondegenerate (by rw [finrank_example12_derived]) u ?_ ?_ v ?_ ?_
  · intro i j hij
    change example12Form (u i).1 (u j).1 = 0
    fin_cases i <;> fin_cases j <;> simp_all [u, mkW, example12Form_apply]
  · intro i
    change 0 < example12Form (u i).1 (u i).1
    fin_cases i <;> simp [u, mkW, example12Form_apply]
  · intro i j hij
    fin_cases i; fin_cases j; exact absurd rfl hij
  · intro j
    change example12Form (v j).1 (v j).1 < 0
    fin_cases j
    norm_num [v, mkW, example12Form_apply]

/-- The positive index of inertia of $\mathfrak{n}'$ in `Example12` is $3$. -/
theorem example12_derived_sigPos :
    sigPos (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)).toQuadraticMap = 3 :=
  example12_derived_sig.1

/-- The negative index of inertia of $\mathfrak{n}'$ in `Example12` is $1$. -/
theorem example12_derived_sigNeg :
    sigNeg (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)).toQuadraticMap = 1 :=
  example12_derived_sig.2

/-- The derived algebra $\mathfrak{n}'$ of `Example12` is Lorentz (signature $(3, 1)$). -/
theorem example12_derived_isLorentzMetric :
    IsLorentzMetric (example12Form.restrict
      (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)) :=
  isLorentzMetric_iff.mpr
    ⟨example12Form_isSymm.restrict _, example12_derived_nondegenerate, example12_derived_sigNeg⟩

private theorem example12_ortho_sig :
    sigPos (example12Form.restrict
      (example12Form.orthogonal
        (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12))).toQuadraticMap = 5 ∧
    sigNeg (example12Form.restrict
      (example12Form.orthogonal
        (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12))).toQuadraticMap = 3 := by
  let V := example12Form.orthogonal
    (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12)
  let mkV (a : Example12) (h : a.x₁ = 0 ∧ a.x₂ = 0 ∧ a.x₃ = 0 ∧ a.x₄ = 0) : V :=
    ⟨a, (mem_example12_ortho_iff a).mpr h⟩
  let u : Fin 5 → V :=
    ![mkV ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩]
  let v : Fin 3 → V :=
    ![mkV ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1⟩ ⟨rfl, rfl, rfl, rfl⟩,
      mkV ⟨0, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0⟩ ⟨rfl, rfl, rfl, rfl⟩]
  refine sigPos_sigNeg_of_ortho_witnesses (example12Form_isSymm.restrict V)
    example12_ortho_nondegenerate (by rw [finrank_example12_ortho]) u ?_ ?_ v ?_ ?_
  · intro i j hij
    change example12Form (u i).1 (u j).1 = 0
    fin_cases i <;> fin_cases j <;> simp_all [u, mkV, example12Form_apply]
  · intro i
    change 0 < example12Form (u i).1 (u i).1
    fin_cases i <;> norm_num [u, mkV, example12Form_apply]
  · intro i j hij
    change example12Form (v i).1 (v j).1 = 0
    fin_cases i <;> fin_cases j <;> simp_all [v, mkV, example12Form_apply]
  · intro j
    change example12Form (v j).1 (v j).1 < 0
    fin_cases j <;> norm_num [v, mkV, example12Form_apply]

/-- The orthogonal complement $\mathfrak{v}$ in `Example12` has positive index $5$. -/
theorem example12_ortho_sigPos :
    sigPos (example12Form.restrict
      (example12Form.orthogonal
        (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12))).toQuadraticMap = 5 :=
  example12_ortho_sig.1

/-- The orthogonal complement $\mathfrak{v}$ in `Example12` has negative index $3$. -/
theorem example12_ortho_sigNeg :
    sigNeg (example12Form.restrict
      (example12Form.orthogonal
        (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12))).toQuadraticMap = 3 :=
  example12_ortho_sig.2

/-- The metric `example12Form` has positive index $8$. -/
theorem example12Form_sigPos : sigPos example12Form.toQuadraticMap = 8 := by
  have h := sigPos_add_sigPos_orthogonal example12Form_isSymm example12_derived_nondegenerate
  rw [example12_derived_sigPos, example12_ortho_sigPos] at h
  exact h.symm

/-- The metric `example12Form` has negative index $4$. -/
theorem example12Form_sigNeg : sigNeg example12Form.toQuadraticMap = 4 := by
  have h := sigNeg_add_sigNeg_orthogonal example12Form_isSymm example12_derived_nondegenerate
  rw [example12_derived_sigNeg, example12_ortho_sigNeg] at h
  exact h.symm

/-- The derived algebra $\mathfrak{n}'$ of `Example12` is abelian. -/
theorem example12_derived_isLieAbelian :
    IsLieAbelian (LieAlgebra.derivedSeries ℝ Example12 1) := by
  constructor
  intro ⟨a, ha⟩ ⟨b, hb⟩
  rcases (mem_example12_derived_iff a).mp ha with ⟨a1, a2, _, a4, a5, a6, _, _⟩
  rcases (mem_example12_derived_iff b).mp hb with ⟨b1, b2, _, b4, b5, b6, _, _⟩
  apply Subtype.ext
  ext <;> simp [a1, a2, a4, a5, a6, b1, b2, b4, b5, b6]

private theorem example12_lcs_two_le (a : Example12)
    (ha : a ∈ LieModule.lowerCentralSeries ℝ Example12 Example12 2) :
    a.x₁ = 0 ∧ a.y₁ = 0 ∧ a.y₂ = 0 ∧ a.y₃ = 0 ∧ a.y₄ = 0 ∧
      a.y₅ = 0 ∧ a.y₆ = 0 ∧ a.y₇ = 0 ∧ a.y₈ = 0 := by
  have hle : LieModule.lowerCentralSeries ℝ Example12 Example12 2 ≤
      ({ toSubmodule := {
          carrier := {x : Example12 | x.x₁ = 0 ∧ x.y₁ = 0 ∧ x.y₂ = 0 ∧ x.y₃ = 0 ∧ x.y₄ = 0 ∧
            x.y₅ = 0 ∧ x.y₆ = 0 ∧ x.y₇ = 0 ∧ x.y₈ = 0}
          add_mem' := fun hu hv ↦ by
            rcases hu with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8⟩
            rcases hv with ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩
            exact ⟨by simp [u0, v0], by simp [u1, v1], by simp [u2, v2], by simp [u3, v3],
              by simp [u4, v4], by simp [u5, v5], by simp [u6, v6], by simp [u7, v7],
              by simp [u8, v8]⟩
          zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          smul_mem' := fun r u hu ↦ by
            rcases hu with ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8⟩
            exact ⟨by simp [u0], by simp [u1], by simp [u2], by simp [u3], by simp [u4],
              by simp [u5], by simp [u6], by simp [u7], by simp [u8]⟩ }
         lie_mem := fun {x y} hy ↦ by
           rcases hy with ⟨_, y1, y2, _, _, _, _, _, _⟩
           exact ⟨by simp [y1, y2], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ } :
        LieSubmodule ℝ Example12 Example12) := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    have hy' : y ∈ (LieAlgebra.derivedSeries ℝ Example12 1 : Submodule ℝ Example12) := by
      simpa [LieAlgebra.derivedSeries_def, LieModule.lowerCentralSeries_succ,
        LieModule.lowerCentralSeries_zero] using hy
    rcases (mem_example12_derived_iff y).mp hy' with ⟨y1, y2, _, _, _, _, _, _⟩
    exact ⟨by simp [y1, y2], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hle ha

private theorem example12_lcs_three_le (a : Example12)
    (ha : a ∈ LieModule.lowerCentralSeries ℝ Example12 Example12 3) :
    a.x₁ = 0 ∧ a.x₂ = 0 ∧ a.x₃ = 0 ∧ a.y₁ = 0 ∧ a.y₂ = 0 ∧ a.y₃ = 0 ∧ a.y₄ = 0 ∧
      a.y₅ = 0 ∧ a.y₆ = 0 ∧ a.y₇ = 0 ∧ a.y₈ = 0 := by
  have hle : LieModule.lowerCentralSeries ℝ Example12 Example12 3 ≤
      ({ toSubmodule := {
          carrier := {x : Example12 | x.x₁ = 0 ∧ x.x₂ = 0 ∧ x.x₃ = 0 ∧ x.y₁ = 0 ∧ x.y₂ = 0 ∧
            x.y₃ = 0 ∧ x.y₄ = 0 ∧ x.y₅ = 0 ∧ x.y₆ = 0 ∧ x.y₇ = 0 ∧ x.y₈ = 0}
          add_mem' := fun hu hv ↦ by
            rcases hu with ⟨ua, ub, uc, u1, u2, u3, u4, u5, u6, u7, u8⟩
            rcases hv with ⟨va, vb, vc, v1, v2, v3, v4, v5, v6, v7, v8⟩
            exact ⟨by simp [ua, va], by simp [ub, vb], by simp [uc, vc], by simp [u1, v1],
              by simp [u2, v2], by simp [u3, v3], by simp [u4, v4], by simp [u5, v5],
              by simp [u6, v6], by simp [u7, v7], by simp [u8, v8]⟩
          zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          smul_mem' := fun r u hu ↦ by
            rcases hu with ⟨ua, ub, uc, u1, u2, u3, u4, u5, u6, u7, u8⟩
            exact ⟨by simp [ua], by simp [ub], by simp [uc], by simp [u1], by simp [u2],
              by simp [u3], by simp [u4], by simp [u5], by simp [u6], by simp [u7], by simp [u8]⟩ }
         lie_mem := fun {x y} hy ↦ by
           rcases hy with ⟨yx1, _, _, y1, y2, _, _, _, y6, _, _⟩
           exact ⟨by simp [y1, y2], by simp [yx1, y1, y6], by simp [yx1, y2, y6],
             rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ } :
        LieSubmodule ℝ Example12 Example12) := by
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
    intro x _ y hy
    rcases example12_lcs_two_le y hy with ⟨yx1, y1, y2, _, _, _, y6, _, _⟩
    exact ⟨by simp [y1, y2], by simp [yx1, y1, y6], by simp [yx1, y2, y6],
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hle ha

/-- The fourth term of the lower central series of `Example12` vanishes. -/
theorem example12_lowerCentralSeries_four :
    LieModule.lowerCentralSeries ℝ Example12 Example12 4 = ⊥ := by
  rw [eq_bot_iff, LieModule.lowerCentralSeries_succ, LieSubmodule.lie_le_iff]
  intro x _ y hy
  rcases example12_lcs_three_le y hy with ⟨yx1, yx2, yx3, y1, y2, _, y4, y5, y6, _, _⟩
  change ⁅x, y⁆ ∈ (⊥ : LieSubmodule ℝ Example12 Example12)
  rw [LieSubmodule.mem_bot]
  ext <;> simp [yx1, yx2, yx3, y1, y2, y4, y5, y6]

/-- The third term of the lower central series of `Example12` is nonzero. -/
theorem example12_lowerCentralSeries_three_ne_bot :
    LieModule.lowerCentralSeries ℝ Example12 Example12 3 ≠ ⊥ := by
  let f₁ : Example12 := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
  let f₂ : Example12 := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
  have hmem : ⁅f₁, ⁅f₁, ⁅f₁, f₂⁆⁆⁆ ∈ LieModule.lowerCentralSeries ℝ Example12 Example12 3 := by
    rw [LieModule.lowerCentralSeries_succ]
    refine LieSubmodule.lie_mem_lie trivial ?_
    rw [LieModule.lowerCentralSeries_succ]
    refine LieSubmodule.lie_mem_lie trivial ?_
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie trivial trivial
  intro hbot
  rw [hbot, LieSubmodule.mem_bot] at hmem
  have hx4 : (⁅f₁, ⁅f₁, ⁅f₁, f₂⁆⁆⁆ : Example12).x₄ = (0 : Example12).x₄ :=
    congrArg Example12.x₄ hmem
  norm_num [f₁, f₂] at hx4

instance instIsNilpotentExample12 : LieRing.IsNilpotent Example12 :=
  (LieModule.isNilpotent_iff ℝ Example12 Example12).mpr ⟨4, example12_lowerCentralSeries_four⟩

/-- `Example12` is $4$-step nilpotent. -/
theorem example12_nilpotencyLength : LieModule.nilpotencyLength Example12 Example12 = 4 :=
  (LieModule.nilpotencyLength_eq_succ_iff ℝ Example12 Example12 3).mpr
    ⟨example12_lowerCentralSeries_four, example12_lowerCentralSeries_three_ne_bot⟩

/-- For each $T \in \mathfrak{n}$, the explicit skew-symmetric derivation $\mathcal{A}(T)$ on
`Example12` solving the geodesic orbit equation. -/
def example12Deriv (T : Example12) : LieDerivation ℝ Example12 Example12 where
  toFun a :=
    ⟨0,
     -T.y₁ * a.x₁,
     -T.y₂ * a.x₁,
     T.y₁ * a.x₂ + T.y₂ * a.x₃,
     0,
     0,
     (T.x₂ + T.y₄) * a.y₁ + (T.x₃ + T.y₅) * a.y₂ - T.y₁ * a.y₄ - T.y₂ * a.y₅,
     (T.x₁ - T.y₆) * a.y₁ + T.y₁ * a.y₆,
     (T.x₁ - T.y₆) * a.y₂ + T.y₂ * a.y₆,
     T.y₂ * a.y₁ - T.y₁ * a.y₂,
     (T.y₃ - T.x₄) * a.y₂ - T.y₂ * a.y₃ + (T.y₆ - T.x₁) * a.y₄ + (-T.x₂ - T.y₄) * a.y₆,
     (T.x₄ - T.y₃) * a.y₁ + T.y₁ * a.y₃ + (T.y₆ - T.x₁) * a.y₅ + (-T.x₃ - T.y₅) * a.y₆⟩
  map_add' a b := by ext <;> simp <;> ring
  map_smul' r a := by ext <;> simp <;> ring
  leibniz' a b := by ext <;> simp <;> ring

@[simp]
theorem example12Deriv_apply (T a : Example12) :
    example12Deriv T a =
      ⟨0,
       -T.y₁ * a.x₁,
       -T.y₂ * a.x₁,
       T.y₁ * a.x₂ + T.y₂ * a.x₃,
       0,
       0,
       (T.x₂ + T.y₄) * a.y₁ + (T.x₃ + T.y₅) * a.y₂ - T.y₁ * a.y₄ - T.y₂ * a.y₅,
       (T.x₁ - T.y₆) * a.y₁ + T.y₁ * a.y₆,
       (T.x₁ - T.y₆) * a.y₂ + T.y₂ * a.y₆,
       T.y₂ * a.y₁ - T.y₁ * a.y₂,
       (T.y₃ - T.x₄) * a.y₂ - T.y₂ * a.y₃ + (T.y₆ - T.x₁) * a.y₄ + (-T.x₂ - T.y₄) * a.y₆,
       (T.x₄ - T.y₃) * a.y₁ + T.y₁ * a.y₃ + (T.y₆ - T.x₁) * a.y₅ + (-T.x₃ - T.y₅) * a.y₆⟩ := by
  rfl

/-- Each `example12Deriv T` is skew-symmetric with respect to `example12Form`. -/
theorem example12Deriv_mem_bilinSkew (T : Example12) :
    example12Deriv T ∈ LieDerivation.bilinSkewSubalgebra example12Form := by
  rw [LieDerivation.mem_bilinSkewSubalgebra, LieDerivation.isBilinSkew_iff]
  intro a b
  simp only [example12Form_apply, example12Deriv_apply]
  ring

/-- `example12Deriv T` satisfies the geodesic orbit equation $\langle [T, T'] + \mathcal{A}(T)(T'),
T \rangle = 0$ for all $T, T' \in \mathfrak{n}$. -/
theorem example12Deriv_go (T T' : Example12) :
    example12Form (⁅T, T'⁆ + example12Deriv T T') T = 0 := by
  simp only [example12Form_apply, example12Deriv_apply]
  simp
  ring

/-- `(Example12, example12Form)` is geodesic orbit with respect to the full algebra of
skew-symmetric derivations. -/
theorem example12_isGeodesicOrbit :
    IsGeodesicOrbit example12Form (LieDerivation.bilinSkewSubalgebra example12Form) := by
  rw [isGeodesicOrbit_iff]
  intro T
  refine ⟨example12Deriv T, example12Deriv_mem_bilinSkew T, 0, fun T' ↦ ?_⟩
  rw [zero_mul]
  exact example12Deriv_go T T'

/-! ### Non-vacuity witness for Theorem 1 (nondegenerate derived algebra) -/

/-- Five-dimensional Heisenberg-type nilpotent Lie algebra $\mathfrak{h}_3 \oplus \mathbb{R}^2$
witnessing joint satisfiability of the nondegenerate-derived-algebra trans-Lorentz geodesic orbit
hypotheses. -/
@[ext]
structure NondegWitness where
  /-- First Heisenberg generator coordinate. -/
  x : ℝ
  /-- Second Heisenberg generator coordinate. -/
  y : ℝ
  /-- Central derived-algebra coordinate. -/
  z : ℝ
  /-- First abelian summand coordinate (timelike). -/
  w₁ : ℝ
  /-- Second abelian summand coordinate (spacelike). -/
  w₂ : ℝ

namespace NondegWitness

instance instZero : Zero NondegWitness :=
  ⟨⟨0, 0, 0, 0, 0⟩⟩

instance instAdd : Add NondegWitness :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y, a.z + b.z, a.w₁ + b.w₁, a.w₂ + b.w₂⟩⟩

instance instNeg : Neg NondegWitness :=
  ⟨fun a ↦ ⟨-a.x, -a.y, -a.z, -a.w₁, -a.w₂⟩⟩

instance instSub : Sub NondegWitness :=
  ⟨fun a b ↦ a + -b⟩

instance instSMul : SMul ℝ NondegWitness :=
  ⟨fun r a ↦ ⟨r * a.x, r * a.y, r * a.z, r * a.w₁, r * a.w₂⟩⟩

instance instBracket : Bracket NondegWitness NondegWitness :=
  ⟨fun a b ↦ ⟨0, 0, a.x * b.y - a.y * b.x, 0, 0⟩⟩

@[simp] private lemma zero_x : (0 : NondegWitness).x = 0 := rfl
@[simp] private lemma zero_y : (0 : NondegWitness).y = 0 := rfl
@[simp] private lemma zero_z : (0 : NondegWitness).z = 0 := rfl
@[simp] private lemma zero_w₁ : (0 : NondegWitness).w₁ = 0 := rfl
@[simp] private lemma zero_w₂ : (0 : NondegWitness).w₂ = 0 := rfl

@[simp] private lemma add_x (a b : NondegWitness) : (a + b).x = a.x + b.x := rfl
@[simp] private lemma add_y (a b : NondegWitness) : (a + b).y = a.y + b.y := rfl
@[simp] private lemma add_z (a b : NondegWitness) : (a + b).z = a.z + b.z := rfl
@[simp] private lemma add_w₁ (a b : NondegWitness) : (a + b).w₁ = a.w₁ + b.w₁ := rfl
@[simp] private lemma add_w₂ (a b : NondegWitness) : (a + b).w₂ = a.w₂ + b.w₂ := rfl

@[simp] private lemma neg_x (a : NondegWitness) : (-a).x = -a.x := rfl
@[simp] private lemma neg_y (a : NondegWitness) : (-a).y = -a.y := rfl
@[simp] private lemma neg_z (a : NondegWitness) : (-a).z = -a.z := rfl
@[simp] private lemma neg_w₁ (a : NondegWitness) : (-a).w₁ = -a.w₁ := rfl
@[simp] private lemma neg_w₂ (a : NondegWitness) : (-a).w₂ = -a.w₂ := rfl

@[simp] private lemma sub_x (a b : NondegWitness) : (a - b).x = a.x - b.x :=
  sub_eq_add_neg a.x b.x
@[simp] private lemma sub_y (a b : NondegWitness) : (a - b).y = a.y - b.y :=
  sub_eq_add_neg a.y b.y
@[simp] private lemma sub_z (a b : NondegWitness) : (a - b).z = a.z - b.z :=
  sub_eq_add_neg a.z b.z
@[simp] private lemma sub_w₁ (a b : NondegWitness) : (a - b).w₁ = a.w₁ - b.w₁ :=
  sub_eq_add_neg a.w₁ b.w₁
@[simp] private lemma sub_w₂ (a b : NondegWitness) : (a - b).w₂ = a.w₂ - b.w₂ :=
  sub_eq_add_neg a.w₂ b.w₂

@[simp] private lemma smul_x (r : ℝ) (a : NondegWitness) : (r • a).x = r * a.x := rfl
@[simp] private lemma smul_y (r : ℝ) (a : NondegWitness) : (r • a).y = r * a.y := rfl
@[simp] private lemma smul_z (r : ℝ) (a : NondegWitness) : (r • a).z = r * a.z := rfl
@[simp] private lemma smul_w₁ (r : ℝ) (a : NondegWitness) : (r • a).w₁ = r * a.w₁ := rfl
@[simp] private lemma smul_w₂ (r : ℝ) (a : NondegWitness) : (r • a).w₂ = r * a.w₂ := rfl

@[simp] private lemma bracket_x (a b : NondegWitness) : ⁅a, b⁆.x = 0 := rfl
@[simp] private lemma bracket_y (a b : NondegWitness) : ⁅a, b⁆.y = 0 := rfl
@[simp] private lemma bracket_z (a b : NondegWitness) :
    ⁅a, b⁆.z = a.x * b.y - a.y * b.x := rfl
@[simp] private lemma bracket_w₁ (a b : NondegWitness) : ⁅a, b⁆.w₁ = 0 := rfl
@[simp] private lemma bracket_w₂ (a b : NondegWitness) : ⁅a, b⁆.w₂ = 0 := rfl

instance instAddCommGroup : AddCommGroup NondegWitness where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ NondegWitness where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp <;> ring
  add_smul r s a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

instance instLieRing : LieRing NondegWitness where
  add_lie a b c := by ext <;> simp; ring
  lie_add a b c := by ext <;> simp; ring
  lie_self a := by ext <;> simp; ring
  leibniz_lie a b c := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp

instance instLieAlgebra : LieAlgebra ℝ NondegWitness where
  lie_smul r a b := by ext <;> simp; ring

end NondegWitness

/-- Linear isomorphism identifying `NondegWitness` with `Fin 5 → ℝ`. -/
def nondegWitnessEquiv : NondegWitness ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun a := ![a.x, a.y, a.z, a.w₁, a.w₂]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4⟩
  left_inv a := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

instance instFiniteDimensionalNondegWitness : FiniteDimensional ℝ NondegWitness :=
  nondegWitnessEquiv.symm.finiteDimensional

/-- Trans-Lorentz metric of signature $(3, 2)$ on `NondegWitness`. -/
def nondegWitnessForm : BilinForm ℝ NondegWitness :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ a.x * b.x + a.y * b.y - a.z * b.z - a.w₁ * b.w₁ + a.w₂ * b.w₂)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)

@[simp]
theorem nondegWitnessForm_apply (a b : NondegWitness) :
    nondegWitnessForm a b = a.x * b.x + a.y * b.y - a.z * b.z - a.w₁ * b.w₁ + a.w₂ * b.w₂ := by
  rfl

/-- `nondegWitnessForm` is a trans-Lorentz metric of signature $(3, 2)$. -/
theorem nondegWitnessForm_isTransLorentzMetric : IsTransLorentzMetric nondegWitnessForm := by
  have hSymm : nondegWitnessForm.IsSymm :=
    ⟨fun a b ↦ by simp [nondegWitnessForm_apply]; ring⟩
  have hL : ∀ a : NondegWitness, (∀ b : NondegWitness, nondegWitnessForm a b = 0) → a = 0 := by
    intro a ha
    have h1 := ha ⟨1, 0, 0, 0, 0⟩
    have h2 := ha ⟨0, 1, 0, 0, 0⟩
    have h3 := ha ⟨0, 0, 1, 0, 0⟩
    have h4 := ha ⟨0, 0, 0, 1, 0⟩
    have h5 := ha ⟨0, 0, 0, 0, 1⟩
    simp only [nondegWitnessForm_apply] at h1 h2 h3 h4 h5
    ext <;> simp <;> linarith
  have hnd : nondegWitnessForm.Nondegenerate :=
    ⟨hL, fun b hb ↦ hL b fun a ↦ by rw [hSymm.eq]; exact hb a⟩
  let u : Fin 3 → NondegWitness := ![⟨1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 0, 0, 1⟩]
  let v : Fin 2 → NondegWitness := ![⟨0, 0, 1, 0, 0⟩, ⟨0, 0, 0, 1, 0⟩]
  have hsig := sigPos_sigNeg_of_ortho_witnesses hSymm hnd
    (by rw [nondegWitnessEquiv.finrank_eq, Module.finrank_fin_fun]) u
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, u, nondegWitnessForm_apply])
    (fun i ↦ by fin_cases i <;> norm_num [u, nondegWitnessForm_apply]) v
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, v, nondegWitnessForm_apply])
    (fun j ↦ by fin_cases j <;> norm_num [v, nondegWitnessForm_apply])
  exact isTransLorentzMetric_iff.mpr ⟨hSymm, hnd, hsig.2⟩

/-- `NondegWitness` is non-abelian. -/
theorem nondegWitness_not_isLieAbelian : ¬ IsLieAbelian NondegWitness := by
  intro hab
  have h0 : (⁅(⟨1, 0, 0, 0, 0⟩ : NondegWitness), ⟨0, 1, 0, 0, 0⟩⁆ : NondegWitness) = 0 :=
    hab.trivial _ _
  have hz := congrArg NondegWitness.z h0
  norm_num at hz

/-- `NondegWitness` is $2$-step nilpotent. -/
instance instIsNilpotentNondegWitness : LieRing.IsNilpotent NondegWitness :=
  (LieModule.isNilpotent_iff ℝ NondegWitness NondegWitness).mpr
    ⟨2, lowerCentralSeries_two_eq_bot_iff.mpr fun a b c ↦ by
      ext <;> simp⟩

/-- The derived algebra of `NondegWitness` is nondegenerate under `nondegWitnessForm`. -/
theorem nondegWitness_derived_nondegenerate :
    (nondegWitnessForm.restrict
      (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness)).Nondegenerate := by
  have hmem : ∀ a : NondegWitness,
      a ∈ (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness) →
        a.x = 0 ∧ a.y = 0 ∧ a.w₁ = 0 ∧ a.w₂ = 0 := by
    intro a ha
    rw [LieAlgebra.coe_derivedSeries_one_eq] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, v, rfl⟩; exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · intro u v _ _ ⟨u1, u2, u3, u4⟩ ⟨v1, v2, v3, v4⟩
      exact ⟨by simp [u1, v1], by simp [u2, v2], by simp [u3, v3], by simp [u4, v4]⟩
    · intro r u _ ⟨u1, u2, u3, u4⟩
      exact ⟨by simp [u1], by simp [u2], by simp [u3], by simp [u4]⟩
  have hzmem : (⟨0, 0, 1, 0, 0⟩ : NondegWitness) ∈
      (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness) := by
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨⟨1, 0, 0, 0, 0⟩, ⟨0, 1, 0, 0, 0⟩, by
      ext <;> simp⟩
  have hL :
      ∀ a : (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness),
        (∀ b : (LieAlgebra.derivedSeries ℝ NondegWitness 1 : Submodule ℝ NondegWitness),
          nondegWitnessForm a.1 b.1 = 0) → a = 0 := by
    intro ⟨a, ha⟩ h
    rcases hmem a ha with ⟨hx, hy, hw₁, hw₂⟩
    have hz := h ⟨⟨0, 0, 1, 0, 0⟩, hzmem⟩
    simp only [nondegWitnessForm_apply] at hz
    apply Subtype.ext; ext <;> simp <;> linarith
  exact ⟨hL, fun b hb ↦ hL b fun a ↦ by
    rw [(isTransLorentzMetric_iff.mp nondegWitnessForm_isTransLorentzMetric).1.eq]
    exact hb a⟩

/-- `(NondegWitness, nondegWitnessForm)` is geodesic orbit. -/
theorem nondegWitness_isGeodesicOrbit :
    IsGeodesicOrbit nondegWitnessForm (LieDerivation.bilinSkewSubalgebra nondegWitnessForm) := by
  rw [isGeodesicOrbit_iff]
  intro T
  let A : LieDerivation ℝ NondegWitness NondegWitness :=
    { toFun := fun a ↦ ⟨T.z * a.y, -T.z * a.x, 0, 0, 0⟩
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun r a ↦ by ext <;> simp <;> ring
      leibniz' := fun a b ↦ by ext <;> simp; ring }
  refine ⟨A, ?_, 0, fun T' ↦ ?_⟩
  · rw [LieDerivation.mem_bilinSkewSubalgebra, LieDerivation.isBilinSkew_iff]
    intro a b
    change nondegWitnessForm (A a) b + nondegWitnessForm a (A b) = 0
    simp only [nondegWitnessForm_apply]
    dsimp [A]
    ring
  · rw [zero_mul]
    simp only [nondegWitnessForm_apply]
    dsimp [A]
    simp
    ring

/-! ### Non-vacuity witness for Theorem 2 (degenerate derived algebra) -/

/-- Four-dimensional nilpotent Lie algebra $\mathfrak{h}_3 \oplus \mathbb{R}$ with null centre
witnessing joint satisfiability of the degenerate-derived-algebra trans-Lorentz geodesic orbit
hypotheses. -/
@[ext]
structure DegWitness where
  /-- First Heisenberg generator coordinate (spacelike). -/
  x : ℝ
  /-- Second Heisenberg generator coordinate (timelike). -/
  y : ℝ
  /-- Null central derived-algebra coordinate. -/
  z : ℝ
  /-- Null hyperbolic-partner coordinate paired with `z`. -/
  w : ℝ

namespace DegWitness

instance instZero : Zero DegWitness :=
  ⟨⟨0, 0, 0, 0⟩⟩

instance instAdd : Add DegWitness :=
  ⟨fun a b ↦ ⟨a.x + b.x, a.y + b.y, a.z + b.z, a.w + b.w⟩⟩

instance instNeg : Neg DegWitness :=
  ⟨fun a ↦ ⟨-a.x, -a.y, -a.z, -a.w⟩⟩

instance instSub : Sub DegWitness :=
  ⟨fun a b ↦ a + -b⟩

instance instSMul : SMul ℝ DegWitness :=
  ⟨fun r a ↦ ⟨r * a.x, r * a.y, r * a.z, r * a.w⟩⟩

instance instBracket : Bracket DegWitness DegWitness :=
  ⟨fun a b ↦ ⟨0, 0, a.x * b.y - a.y * b.x, 0⟩⟩

@[simp] private lemma zero_x : (0 : DegWitness).x = 0 := rfl
@[simp] private lemma zero_y : (0 : DegWitness).y = 0 := rfl
@[simp] private lemma zero_z : (0 : DegWitness).z = 0 := rfl
@[simp] private lemma zero_w : (0 : DegWitness).w = 0 := rfl

@[simp] private lemma add_x (a b : DegWitness) : (a + b).x = a.x + b.x := rfl
@[simp] private lemma add_y (a b : DegWitness) : (a + b).y = a.y + b.y := rfl
@[simp] private lemma add_z (a b : DegWitness) : (a + b).z = a.z + b.z := rfl
@[simp] private lemma add_w (a b : DegWitness) : (a + b).w = a.w + b.w := rfl

@[simp] private lemma neg_x (a : DegWitness) : (-a).x = -a.x := rfl
@[simp] private lemma neg_y (a : DegWitness) : (-a).y = -a.y := rfl
@[simp] private lemma neg_z (a : DegWitness) : (-a).z = -a.z := rfl
@[simp] private lemma neg_w (a : DegWitness) : (-a).w = -a.w := rfl

@[simp] private lemma sub_x (a b : DegWitness) : (a - b).x = a.x - b.x :=
  sub_eq_add_neg a.x b.x
@[simp] private lemma sub_y (a b : DegWitness) : (a - b).y = a.y - b.y :=
  sub_eq_add_neg a.y b.y
@[simp] private lemma sub_z (a b : DegWitness) : (a - b).z = a.z - b.z :=
  sub_eq_add_neg a.z b.z
@[simp] private lemma sub_w (a b : DegWitness) : (a - b).w = a.w - b.w :=
  sub_eq_add_neg a.w b.w

@[simp] private lemma smul_x (r : ℝ) (a : DegWitness) : (r • a).x = r * a.x := rfl
@[simp] private lemma smul_y (r : ℝ) (a : DegWitness) : (r • a).y = r * a.y := rfl
@[simp] private lemma smul_z (r : ℝ) (a : DegWitness) : (r • a).z = r * a.z := rfl
@[simp] private lemma smul_w (r : ℝ) (a : DegWitness) : (r • a).w = r * a.w := rfl

@[simp] private lemma bracket_x (a b : DegWitness) : ⁅a, b⁆.x = 0 := rfl
@[simp] private lemma bracket_y (a b : DegWitness) : ⁅a, b⁆.y = 0 := rfl
@[simp] private lemma bracket_z (a b : DegWitness) :
    ⁅a, b⁆.z = a.x * b.y - a.y * b.x := rfl
@[simp] private lemma bracket_w (a b : DegWitness) : ⁅a, b⁆.w = 0 := rfl

instance instAddCommGroup : AddCommGroup DegWitness where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule : Module ℝ DegWitness where
  one_smul a := by ext <;> simp
  mul_smul r s a := by ext <;> simp <;> ring
  smul_zero r := by ext <;> simp
  smul_add r a b := by ext <;> simp <;> ring
  add_smul r s a := by ext <;> simp <;> ring
  zero_smul a := by ext <;> simp

instance instLieRing : LieRing DegWitness where
  add_lie a b c := by ext <;> simp; ring
  lie_add a b c := by ext <;> simp; ring
  lie_self a := by ext <;> simp; ring
  leibniz_lie a b c := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp

instance instLieAlgebra : LieAlgebra ℝ DegWitness where
  lie_smul r a b := by ext <;> simp; ring

end DegWitness

/-- Linear isomorphism identifying `DegWitness` with `Fin 4 → ℝ`. -/
def degWitnessEquiv : DegWitness ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun a := ![a.x, a.y, a.z, a.w]
  invFun v := ⟨v 0, v 1, v 2, v 3⟩
  left_inv a := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' a b := by ext i; fin_cases i <;> simp
  map_smul' r a := by ext i; fin_cases i <;> simp

instance instFiniteDimensionalDegWitness : FiniteDimensional ℝ DegWitness :=
  degWitnessEquiv.symm.finiteDimensional

/-- Trans-Lorentz metric of signature $(2, 2)$ on `DegWitness`. -/
def degWitnessForm : BilinForm ℝ DegWitness :=
  LinearMap.mk₂ ℝ
    (fun a b ↦ a.x * b.x - a.y * b.y + a.z * b.w + a.w * b.z)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)
    (fun a b c ↦ by simp; ring)
    (fun r a b ↦ by simp; ring)

@[simp]
theorem degWitnessForm_apply (a b : DegWitness) :
    degWitnessForm a b = a.x * b.x - a.y * b.y + a.z * b.w + a.w * b.z := by
  rfl

/-- `degWitnessForm` is a trans-Lorentz metric of signature $(2, 2)$. -/
theorem degWitnessForm_isTransLorentzMetric : IsTransLorentzMetric degWitnessForm := by
  have hSymm : degWitnessForm.IsSymm :=
    ⟨fun a b ↦ by simp [degWitnessForm_apply]; ring⟩
  have hL : ∀ a : DegWitness, (∀ b : DegWitness, degWitnessForm a b = 0) → a = 0 := by
    intro a ha
    have h1 := ha ⟨1, 0, 0, 0⟩
    have h2 := ha ⟨0, 1, 0, 0⟩
    have h3 := ha ⟨0, 0, 0, 1⟩
    have h4 := ha ⟨0, 0, 1, 0⟩
    simp only [degWitnessForm_apply] at h1 h2 h3 h4
    ext <;> simp <;> linarith
  have hnd : degWitnessForm.Nondegenerate :=
    ⟨hL, fun b hb ↦ hL b fun a ↦ by rw [hSymm.eq]; exact hb a⟩
  let u : Fin 2 → DegWitness := ![⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 1⟩]
  let v : Fin 2 → DegWitness := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, -1⟩]
  have hsig := sigPos_sigNeg_of_ortho_witnesses hSymm hnd
    (by rw [degWitnessEquiv.finrank_eq, Module.finrank_fin_fun]) u
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, u, degWitnessForm_apply])
    (fun i ↦ by fin_cases i <;> norm_num [u, degWitnessForm_apply]) v
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [Function.onFun, v, degWitnessForm_apply])
    (fun j ↦ by fin_cases j <;> norm_num [v, degWitnessForm_apply])
  exact isTransLorentzMetric_iff.mpr ⟨hSymm, hnd, hsig.2⟩

/-- `DegWitness` is non-abelian. -/
theorem degWitness_not_isLieAbelian : ¬ IsLieAbelian DegWitness := by
  intro hab
  have h0 : (⁅(⟨1, 0, 0, 0⟩ : DegWitness), ⟨0, 1, 0, 0⟩⁆ : DegWitness) = 0 :=
    hab.trivial _ _
  have hz := congrArg DegWitness.z h0
  norm_num at hz

/-- `DegWitness` is $2$-step nilpotent. -/
instance instIsNilpotentDegWitness : LieRing.IsNilpotent DegWitness :=
  (LieModule.isNilpotent_iff ℝ DegWitness DegWitness).mpr
    ⟨2, lowerCentralSeries_two_eq_bot_iff.mpr fun a b c ↦ by
      ext <;> simp⟩

/-- The derived algebra of `DegWitness` is degenerate (totally null) under `degWitnessForm`. -/
theorem degWitness_derived_degenerate :
    ¬ (degWitnessForm.restrict
      (LieAlgebra.derivedSeries ℝ DegWitness 1 : Submodule ℝ DegWitness)).Nondegenerate := by
  have hmem : ∀ a : DegWitness,
      a ∈ (LieAlgebra.derivedSeries ℝ DegWitness 1 : Submodule ℝ DegWitness) →
        a.x = 0 ∧ a.y = 0 ∧ a.w = 0 := by
    intro a ha
    rw [LieAlgebra.coe_derivedSeries_one_eq] at ha
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨u, v, rfl⟩; exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
    · intro u v _ _ ⟨u1, u2, u3⟩ ⟨v1, v2, v3⟩
      exact ⟨by simp [u1, v1], by simp [u2, v2], by simp [u3, v3]⟩
    · intro r u _ ⟨u1, u2, u3⟩
      exact ⟨by simp [u1], by simp [u2], by simp [u3]⟩
  have hzmem : (⟨0, 0, 1, 0⟩ : DegWitness) ∈
      (LieAlgebra.derivedSeries ℝ DegWitness 1 : Submodule ℝ DegWitness) := by
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, by
      ext <;> simp⟩
  intro hnd
  have hz0 : (⟨⟨0, 0, 1, 0⟩, hzmem⟩ :
      (LieAlgebra.derivedSeries ℝ DegWitness 1 : Submodule ℝ DegWitness)) = 0 := by
    refine hnd.1 _ fun ⟨b, hb⟩ ↦ ?_
    rcases hmem b hb with ⟨bx, by_, bw⟩
    change degWitnessForm ⟨0, 0, 1, 0⟩ b = 0
    simp [degWitnessForm_apply, bw]
  have h10 : (1 : ℝ) = 0 := congrArg (fun u ↦ u.1.z) hz0
  norm_num at h10

/-- `(DegWitness, degWitnessForm)` is geodesic orbit. -/
theorem degWitness_isGeodesicOrbit :
    IsGeodesicOrbit degWitnessForm (LieDerivation.bilinSkewSubalgebra degWitnessForm) := by
  rw [isGeodesicOrbit_iff]
  intro T
  let A : LieDerivation ℝ DegWitness DegWitness :=
    { toFun := fun a ↦ ⟨-T.w * a.y, -T.w * a.x, 0, 0⟩
      map_add' := fun a b ↦ by ext <;> simp <;> ring
      map_smul' := fun r a ↦ by ext <;> simp <;> ring
      leibniz' := fun a b ↦ by ext <;> simp; ring }
  refine ⟨A, ?_, 0, fun T' ↦ ?_⟩
  · rw [LieDerivation.mem_bilinSkewSubalgebra, LieDerivation.isBilinSkew_iff]
    intro a b
    change degWitnessForm (A a) b + degWitnessForm a (A b) = 0
    simp only [degWitnessForm_apply]
    dsimp [A]
    ring
  · rw [zero_mul]
    simp only [degWitnessForm_apply]
    dsimp [A]
    simp
    ring

end Papers.arxiv_2307_07937
