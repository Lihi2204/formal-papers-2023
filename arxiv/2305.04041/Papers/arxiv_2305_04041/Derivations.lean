module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Zahari, "Classification,
   $\alpha^k$-Derivations and Centroids of $4$-dimensional Complex Hom-associative Dialgebras",
   arXiv:2305.04041, https://arxiv.org/abs/2305.04041. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Dialgebra.HomDialgebra
public import PaperLib.Algebra.Dialgebra.Derivations
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Derivations of Complex Hom-Associative Dialgebras (`arXiv:2305.04041v1`, Section 4)

Formalizes Section 4 (`\section{Derivations of Complex Hom-associative dialgebras}`, lines
1523–2206) of `main.tex` by Ahmed Zahari under standard Lean axioms
only: $\alpha^k$-derivations, graded commutator closure, sound inner twisted-adjoint
$\alpha^{k+1}$-derivations together with refutations of the paper's one-sided inner-derivation
formulas, Hom-associative triple systems and triple derivations (with the true characteristic-zero
polarization characterization), refutations of Propositions 4.6 and 4.7, exact
matrix equations for $\alpha$-derivations, standing-hypothesis non-vacuity witnesses in dimensions
2, 3, and 4, and refutations of Theorem 4.9, Theorem 4.10, and Corollary 4.12.

Theorem 4.11 (`\label{dthieo3}`, the 4-dimensional derivations table) depends strictly on the
refuted 4-dimensional classification and is therefore omitted (documented in
`Papers/arxiv_2305_04041/README.md`).

## Main declarations

- **Concrete witnesses & standing-hypothesis non-vacuity**: `complexScalarHomDialgebra`,
  `truncPoly3HomDialgebra`, `truncPoly3Grading`, `singleSquareHomDialgebra`,
  `singleSquareDerivationEquiv`, `finrank_derivationSubmodule_one_singleSquare`,
  `zeroIdHomDialgebra`, `coordProdHomDialgebra`, `exists_nontrivial_homDialgebra_dim_two`,
  `exists_nontrivial_homDialgebra_dim_three`, `exists_nontrivial_homDialgebra_dim_four`.
- **$\alpha^k$-derivations, commutators, and inner derivations**:
  `commutator_isAlphaPowDerivation`, `twistedAdjoint_isAlphaPowDerivation`, `claimedLeftInner`,
  `claimedRightInner`, `refute_leftInner_isAlphaPowDerivation`,
  `refute_rightInner_isAlphaPowDerivation`.
- **Triple systems, triple derivations, and refutations of Propositions 4.6–4.7**:
  `leftTripleMul_isHomAssocTripleSystem`, `rightTripleMul_isHomAssocTripleSystem`,
  `isAssocTripleDerivation_of_isAlphaPowDerivation`,
  `isJordanTripleDerivation_of_isAssocTripleDerivation`,
  `isAssocTripleDerivation_iff_jordan_and_symm`,
  `isGenAssocTripleDerivation_iff_genJordan_and_symm`, `prop46Map`, `refute_prop46_pro1`,
  `prop47Term`, `refute_prop47_genTripleDerivation`.
- **Matrix equations and refutations of Theorems 4.9–4.10 and Corollary 4.12**:
  `deriv_one_iff_matrix_eqs`, `refute_thm49_2d_derivation_dim`,
  `refute_thm410_dthieo2_3d_derivation_dim`, `refute_cor412_dim_bounds`.

## Source correspondence

- `main.tex` (Section 4, lines 1523–2206):
  - Definition 4.1 (`\label{df6}`, lines 1530–1543):
    `HomDialgebra.IsAlphaPowDerivation`, `HomDialgebra.derivationSubmodule`.
  - Inner $\alpha^{k+1}$-derivation claim (lines 1545–1566):
    `twistedAdjoint_isAlphaPowDerivation` (sound repair), `claimedLeftInner`,
    `claimedRightInner`, `refute_leftInner_isAlphaPowDerivation`,
    `refute_rightInner_isAlphaPowDerivation`.
  - Proposition 4.2 (lines 1569–1598): `commutator_isAlphaPowDerivation`.
  - Definitions 4.3–4.5 (lines 1600–1645): `leftTripleMul_isHomAssocTripleSystem`,
    `rightTripleMul_isHomAssocTripleSystem`, `isAssocTripleDerivation_of_isAlphaPowDerivation`,
    `isJordanTripleDerivation_of_isAssocTripleDerivation`,
    `isAssocTripleDerivation_iff_jordan_and_symm`,
    `isGenAssocTripleDerivation_iff_genJordan_and_symm`.
  - Proposition 4.6 (`\label{pro1}`, lines 1647–1668): `prop46Map`, `refute_prop46_pro1`.
  - Proposition 4.7 (lines 1670–1679): `prop47Term`, `refute_prop47_genTripleDerivation`.
  - Definition 4.8 (`\label{dia2}`, lines 1708–1717) & matrix equations (`\label{deq1}`–
    `\label{deq3}`, lines 1728–1730): `deriv_one_iff_matrix_eqs`.
  - Theorem 4.9 (lines 1734–1777): `refute_thm49_2d_derivation_dim`.
  - Theorem 4.10 (`\label{dthieo2}`, lines 1784–1925): `refute_thm410_dthieo2_3d_derivation_dim`.
  - Theorem 4.11 (`\label{dthieo3}`, lines 1926–2198): omitted (depends strictly on refuted
    4-dimensional classification `\label{td3}`).
  - Corollary 4.12 (lines 2200–2206): `refute_cor412_dim_bounds`.
-/

public section

namespace Papers.arxiv_2305_04041

/-! ### 1. Concrete complex Hom-associative dialgebras and non-vacuity witnesses -/

section ConcreteWitnesses

/-- The standard one-dimensional complex associative algebra $\mathbb{C}$ viewed as a
multiplicative Hom-associative dialgebra with $\dashv = \vdash = (\cdot)$ and
$\alpha = \mathrm{id}$. -/
def complexScalarHomDialgebra : HomDialgebra ℂ ℂ where
  leftMul := LinearMap.mul ℂ ℂ
  rightMul := LinearMap.mul ℂ ℂ
  homMap := LinearMap.id
  left_left_homAssoc' x y z := by simp [mul_assoc]
  left_right_homAssoc' x y z := by simp [mul_assoc]
  right_left_homAssoc' x y z := by simp [mul_assoc]
  left_right_right_homAssoc' x y z := by simp [mul_assoc]
  right_right_homAssoc' x y z := by simp [mul_assoc]

@[simp, grind =] theorem complexScalarHomDialgebra_leftMul_apply (x y : ℂ) :
    complexScalarHomDialgebra.leftMul x y = x * y := by rfl

@[simp, grind =] theorem complexScalarHomDialgebra_rightMul_apply (x y : ℂ) :
    complexScalarHomDialgebra.rightMul x y = x * y := by rfl

@[simp, grind =] theorem complexScalarHomDialgebra_homMap :
    complexScalarHomDialgebra.homMap = LinearMap.id := by rfl

/-- `complexScalarHomDialgebra` is multiplicative. -/
theorem isMultiplicative_complexScalarHomDialgebra :
    complexScalarHomDialgebra.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `complexScalarHomDialgebra` has nonzero left product. -/
theorem complexScalarHomDialgebra_leftMul_ne_zero :
    complexScalarHomDialgebra.leftMul ≠ 0 := by
  intro h
  have h1 : complexScalarHomDialgebra.leftMul 1 1 = 0 := by rw [h]; rfl
  simp at h1

/-- `complexScalarHomDialgebra` has nonzero right product. -/
theorem complexScalarHomDialgebra_rightMul_ne_zero :
    complexScalarHomDialgebra.rightMul ≠ 0 := by
  intro h
  have h1 : complexScalarHomDialgebra.rightMul 1 1 = 0 := by rw [h]; rfl
  simp at h1

/-- The bilinear multiplication on $\mathbb{C}^3 \cong t\mathbb{C}[t]/(t^4)$ given by
$e_0 \cdot e_0 = e_1$ and $e_0 \cdot e_1 = e_1 \cdot e_0 = e_2$, with all other basis products
zero. -/
def truncPoly3Mul : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y i ↦ match i with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => x 0 * y 0
      | ⟨2, _⟩ => x 0 * y 1 + x 1 * y 0)
    (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
    (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)

theorem truncPoly3Mul_def :
    truncPoly3Mul = LinearMap.mk₂ ℂ
      (fun x y i ↦ match i with
        | ⟨0, _⟩ => 0
        | ⟨1, _⟩ => x 0 * y 0
        | ⟨2, _⟩ => x 0 * y 1 + x 1 * y 0)
      (fun x₁ x₂ y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun x y₁ y₂ ↦ by ext i; fin_cases i <;> simp <;> ring)
      (fun c x y ↦ by ext i; fin_cases i <;> simp <;> ring) := by rfl

@[simp, grind =] theorem truncPoly3Mul_apply_zero (x y : Fin 3 → ℂ) :
    truncPoly3Mul x y 0 = 0 := by rfl

@[simp, grind =] theorem truncPoly3Mul_apply_one (x y : Fin 3 → ℂ) :
    truncPoly3Mul x y 1 = x 0 * y 0 := by rfl

@[simp, grind =] theorem truncPoly3Mul_apply_two (x y : Fin 3 → ℂ) :
    truncPoly3Mul x y 2 = x 0 * y 1 + x 1 * y 0 := by rfl

private lemma truncPoly3Mul_assoc (x y z : Fin 3 → ℂ) :
    truncPoly3Mul (truncPoly3Mul x y) z = truncPoly3Mul x (truncPoly3Mul y z) := by
  ext i
  fin_cases i
  · rfl
  · simp [truncPoly3Mul_apply_one, truncPoly3Mul_apply_zero]
  · simp [truncPoly3Mul_apply_two, truncPoly3Mul_apply_one, truncPoly3Mul_apply_zero, mul_assoc]

/-- The 3-dimensional complex truncated-polynomial algebra $t\mathbb{C}[t]/(t^4)$ viewed as a
multiplicative Hom-associative dialgebra with $\dashv = \vdash$ and $\alpha = \mathrm{id}$. -/
def truncPoly3HomDialgebra : HomDialgebra ℂ (Fin 3 → ℂ) where
  leftMul := truncPoly3Mul
  rightMul := truncPoly3Mul
  homMap := LinearMap.id
  left_left_homAssoc' x y z := truncPoly3Mul_assoc x y z
  left_right_homAssoc' x y z := truncPoly3Mul_assoc x y z
  right_left_homAssoc' x y z := truncPoly3Mul_assoc x y z
  left_right_right_homAssoc' x y z := truncPoly3Mul_assoc x y z
  right_right_homAssoc' x y z := truncPoly3Mul_assoc x y z

@[simp, grind =] theorem truncPoly3HomDialgebra_leftMul :
    truncPoly3HomDialgebra.leftMul = truncPoly3Mul := by rfl

@[simp, grind =] theorem truncPoly3HomDialgebra_rightMul :
    truncPoly3HomDialgebra.rightMul = truncPoly3Mul := by rfl

@[simp, grind =] theorem truncPoly3HomDialgebra_homMap :
    truncPoly3HomDialgebra.homMap = LinearMap.id := by rfl

/-- `truncPoly3HomDialgebra` is multiplicative. -/
theorem isMultiplicative_truncPoly3HomDialgebra :
    truncPoly3HomDialgebra.IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `truncPoly3HomDialgebra` has nonzero left product. -/
theorem truncPoly3HomDialgebra_leftMul_ne_zero :
    truncPoly3HomDialgebra.leftMul ≠ 0 := by
  intro h
  have h1 : truncPoly3HomDialgebra.leftMul (Pi.single 0 1) (Pi.single 0 1) 1 = 0 := by
    rw [h]; rfl
  simp at h1

/-- `truncPoly3HomDialgebra` has nonzero right product. -/
theorem truncPoly3HomDialgebra_rightMul_ne_zero :
    truncPoly3HomDialgebra.rightMul ≠ 0 := by
  intro h
  have h1 : truncPoly3HomDialgebra.rightMul (Pi.single 0 1) (Pi.single 0 1) 1 = 0 := by
    rw [h]; rfl
  simp at h1

/-- The degree-grading endomorphism $D(x_0, x_1, x_2) = (x_0, 2 x_1, 3 x_2)$ on
$t\mathbb{C}[t]/(t^4)$. -/
def truncPoly3Grading : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) where
  toFun x i := match i with
    | ⟨0, _⟩ => x 0
    | ⟨1, _⟩ => 2 * x 1
    | ⟨2, _⟩ => 3 * x 2
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

@[simp, grind =] theorem truncPoly3Grading_apply_zero (x : Fin 3 → ℂ) :
    truncPoly3Grading x 0 = x 0 := by rfl

@[simp, grind =] theorem truncPoly3Grading_apply_one (x : Fin 3 → ℂ) :
    truncPoly3Grading x 1 = 2 * x 1 := by rfl

@[simp, grind =] theorem truncPoly3Grading_apply_two (x : Fin 3 → ℂ) :
    truncPoly3Grading x 2 = 3 * x 2 := by rfl

/-- The grading map `truncPoly3Grading` is an $\alpha^k$-derivation of `truncPoly3HomDialgebra`
for every $k \in \mathbb{N}$. -/
theorem truncPoly3Grading_isAlphaPowDerivation (k : ℕ) :
    truncPoly3HomDialgebra.IsAlphaPowDerivation k truncPoly3Grading := by
  rw [HomDialgebra.isAlphaPowDerivation_iff]
  have hmul : ∀ x y : Fin 3 → ℂ, truncPoly3Grading (truncPoly3Mul x y) =
      truncPoly3Mul (truncPoly3Grading x) y + truncPoly3Mul x (truncPoly3Grading y) := by
    intro x y
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring
  refine ⟨by ext x i; simp, ?_, ?_⟩
  · intro x y; simpa using hmul x y
  · intro x y; simpa using hmul x y

/-- The grading derivation `truncPoly3Grading` is nonzero. -/
theorem truncPoly3Grading_ne_zero : truncPoly3Grading ≠ 0 := by
  intro h
  have h1 : truncPoly3Grading (Pi.single 0 1) 0 = 0 := by rw [h]; rfl
  simp at h1

/-- The single-square bilinear multiplication on $\mathbb{C}^{n+2}$ sending
$(x, y) \mapsto (x_0 y_0) e_1$, i.e. $e_0 \cdot e_0 = e_1$ with all other basis products zero. -/
def singleSquareMul (n : ℕ) :
    (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ) :=
  LinearMap.mk₂ ℂ
    (fun x y ↦ Pi.single (1 : Fin (n + 2)) (x 0 * y 0))
    (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
    (fun c x y ↦ by ext i; by_cases hi : i = 1 <;> simp [hi, mul_assoc])
    (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
    (fun c x y ↦ by ext i; by_cases hi : i = 1 <;> simp [hi, mul_left_comm])

theorem singleSquareMul_def (n : ℕ) :
    singleSquareMul n = LinearMap.mk₂ ℂ
      (fun x y ↦ Pi.single (1 : Fin (n + 2)) (x 0 * y 0))
      (fun x₁ x₂ y ↦ by simp [add_mul, Pi.single_add])
      (fun c x y ↦ by ext i; by_cases hi : i = 1 <;> simp [hi, mul_assoc])
      (fun x y₁ y₂ ↦ by simp [mul_add, Pi.single_add])
      (fun c x y ↦ by ext i; by_cases hi : i = 1 <;> simp [hi, mul_left_comm]) := by rfl

@[simp, grind =] theorem singleSquareMul_apply (n : ℕ) (x y : Fin (n + 2) → ℂ) :
    singleSquareMul n x y = Pi.single (1 : Fin (n + 2)) (x 0 * y 0) := by rfl

private lemma singleSquareMul_assoc (n : ℕ) (x y z : Fin (n + 2) → ℂ) :
    singleSquareMul n (singleSquareMul n x y) z =
      singleSquareMul n x (singleSquareMul n y z) := by
  simp [singleSquareMul_apply]

/-- The $(n + 2)$-dimensional multiplicative complex Hom-associative dialgebra with
$e_0 \dashv e_0 = e_0 \vdash e_0 = e_1$, all other basis products zero, and
$\alpha = \mathrm{id}$. -/
def singleSquareHomDialgebra (n : ℕ) : HomDialgebra ℂ (Fin (n + 2) → ℂ) where
  leftMul := singleSquareMul n
  rightMul := singleSquareMul n
  homMap := LinearMap.id
  left_left_homAssoc' x y z := singleSquareMul_assoc n x y z
  left_right_homAssoc' x y z := singleSquareMul_assoc n x y z
  right_left_homAssoc' x y z := singleSquareMul_assoc n x y z
  left_right_right_homAssoc' x y z := singleSquareMul_assoc n x y z
  right_right_homAssoc' x y z := singleSquareMul_assoc n x y z

@[simp, grind =] theorem singleSquareHomDialgebra_leftMul (n : ℕ) :
    (singleSquareHomDialgebra n).leftMul = singleSquareMul n := by rfl

@[simp, grind =] theorem singleSquareHomDialgebra_rightMul (n : ℕ) :
    (singleSquareHomDialgebra n).rightMul = singleSquareMul n := by rfl

@[simp, grind =] theorem singleSquareHomDialgebra_homMap (n : ℕ) :
    (singleSquareHomDialgebra n).homMap = LinearMap.id := by rfl

/-- `singleSquareHomDialgebra n` is multiplicative for every $n \in \mathbb{N}$. -/
theorem isMultiplicative_singleSquareHomDialgebra (n : ℕ) :
    (singleSquareHomDialgebra n).IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `singleSquareHomDialgebra n` has nonzero left product for every $n \in \mathbb{N}$. -/
theorem singleSquareHomDialgebra_leftMul_ne_zero (n : ℕ) :
    (singleSquareHomDialgebra n).leftMul ≠ 0 := by
  intro h
  have h1 : (singleSquareHomDialgebra n).leftMul (Pi.single 0 1) (Pi.single 0 1) 1 = 0 := by
    rw [h]; rfl
  simp at h1

/-- `singleSquareHomDialgebra n` has nonzero right product for every $n \in \mathbb{N}$. -/
theorem singleSquareHomDialgebra_rightMul_ne_zero (n : ℕ) :
    (singleSquareHomDialgebra n).rightMul ≠ 0 := by
  intro h
  have h1 : (singleSquareHomDialgebra n).rightMul (Pi.single 0 1) (Pi.single 0 1) 1 = 0 := by
    rw [h]; rfl
  simp at h1

private def singleSquareDerivFromParam (n : ℕ)
    (p : ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ)) :
    (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ) where
  toFun x i :=
    Fin.cases (p.1 * x 0)
      (fun i' ↦ (if i' = 0 then 2 * p.1 * x 1 else 0) +
        ∑ j : Fin (n + 1), p.2 i' j * x ((1 : Fin (n + 2)).succAbove j)) i
  map_add' x y := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mul_add]
    · intro i'
      simp only [Fin.cases_succ, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      split_ifs <;> ring
  map_smul' c x := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [mul_left_comm]
    · intro i'
      simp only [Fin.cases_succ, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have hsum : ∑ j : Fin (n + 1), p.2 i' j * (c * x ((1 : Fin (n + 2)).succAbove j)) =
          c * ∑ j : Fin (n + 1), p.2 i' j * x ((1 : Fin (n + 2)).succAbove j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      split_ifs <;> ring

private lemma singleSquareDerivFromParam_isDeriv (n : ℕ)
    (p : ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ)) :
    (singleSquareHomDialgebra n).IsAlphaPowDerivation 1 (singleSquareDerivFromParam n p) := by
  rw [HomDialgebra.isAlphaPowDerivation_one_iff]
  have hmul : ∀ x y : Fin (n + 2) → ℂ,
      singleSquareDerivFromParam n p (singleSquareMul n x y) =
        singleSquareMul n (singleSquareDerivFromParam n p x) y +
          singleSquareMul n x (singleSquareDerivFromParam n p y) := by
    intro x y
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [singleSquareDerivFromParam, singleSquareMul_apply]
    · intro i'
      have hsucc : i'.succ = (1 : Fin (n + 2)) ↔ i' = 0 := by
        constructor
        · intro h
          ext
          have hv := congrArg Fin.val h
          simp at hv
          omega
        · intro h; subst h; rfl
      have hzero : ∀ j : Fin (n + 1),
          (Pi.single (1 : Fin (n + 2)) (x 0 * y 0) : Fin (n + 2) → ℂ)
            ((1 : Fin (n + 2)).succAbove j) = 0 :=
        fun j ↦ Pi.single_eq_of_ne (Fin.succAbove_ne (1 : Fin (n + 2)) j) _
      simp only [singleSquareDerivFromParam, singleSquareMul_apply, LinearMap.coe_mk,
        AddHom.coe_mk, Fin.cases_succ, Pi.single_eq_same, hzero, mul_zero, Finset.sum_const_zero,
        add_zero, Pi.add_apply, Fin.cases_zero]
      by_cases hi : i' = 0
      · subst hi
        have hs1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := hsucc.mpr rfl
        rw [hs1]
        simp only [↓reduceIte, Pi.single_eq_same]
        ring
      · have hsne : i'.succ ≠ (1 : Fin (n + 2)) := fun h ↦ hi (hsucc.mp h)
        simp [hi, Pi.single_eq_of_ne hsne]
  refine ⟨by ext x i; simp, hmul, hmul⟩

private lemma singleSquare_deriv_col_zero {n : ℕ}
    {D : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ)}
    (hD : (singleSquareHomDialgebra n).IsAlphaPowDerivation 1 D) {r : Fin (n + 2)}
    (hr : r ≠ 0) : D (Pi.single r 1) 0 = 0 := by
  have hm := congrFun (hD.map_leftMul (Pi.single 0 1) (Pi.single r 1)) 1
  simp only [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap, pow_one,
    LinearMap.id_apply, singleSquareMul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hr.symm,
    mul_zero, Pi.single_zero, map_zero, Pi.zero_apply, Pi.add_apply, one_mul, zero_add] at hm
  exact hm.symm

private lemma singleSquare_deriv_e1 {n : ℕ}
    {D : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ)}
    (hD : (singleSquareHomDialgebra n).IsAlphaPowDerivation 1 D) :
    D (Pi.single (1 : Fin (n + 2)) 1) =
      Pi.single (1 : Fin (n + 2)) (2 * D (Pi.single 0 1) 0) := by
  have hm := hD.map_leftMul (Pi.single 0 1) (Pi.single 0 1)
  simp only [singleSquareHomDialgebra_leftMul, singleSquareHomDialgebra_homMap, pow_one,
    LinearMap.id_apply, singleSquareMul_apply, Pi.single_eq_same, mul_one, one_mul] at hm
  rw [hm, ← Pi.single_add, two_mul]

/-- Explicit $\mathbb{C}$-linear isomorphism identifying the $\alpha$-derivation space
$\mathrm{Der}_\alpha(\text{singleSquareHomDialgebra } n)$ with
$\mathbb{C} \times \mathbb{C}^{(n+1) \times (n+1)}$. -/
def singleSquareDerivationEquiv (n : ℕ) :
    (singleSquareHomDialgebra n).derivationSubmodule 1 ≃ₗ[ℂ]
      ℂ × (Fin (n + 1) → Fin (n + 1) → ℂ) where
  toFun D :=
    (D.1 (Pi.single 0 1) 0,
      fun i j ↦ D.1 (Pi.single ((1 : Fin (n + 2)).succAbove j) 1) i.succ)
  map_add' D₁ D₂ := by ext <;> simp
  map_smul' c D := by ext <;> simp
  invFun p := ⟨singleSquareDerivFromParam n p, singleSquareDerivFromParam_isDeriv n p⟩
  left_inv D := by
    ext r i
    simp only [LinearMap.comp_apply, LinearMap.single_apply]
    refine Fin.cases ?_ ?_ i
    · simp only [singleSquareDerivFromParam, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_zero]
      by_cases hr : r = 0
      · subst hr; simp
      · simp [Pi.single_eq_of_ne (Ne.symm hr), singleSquare_deriv_col_zero D.2 hr]
    · intro i'
      simp only [singleSquareDerivFromParam, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ]
      refine Fin.succAboveCases (1 : Fin (n + 2)) ?_ ?_ r
      · have hzero : ∀ j : Fin (n + 1),
            (Pi.single (1 : Fin (n + 2)) (1 : ℂ) : Fin (n + 2) → ℂ)
              ((1 : Fin (n + 2)).succAbove j) = 0 :=
          fun j ↦ Pi.single_eq_of_ne (Fin.succAbove_ne (1 : Fin (n + 2)) j) _
        simp only [Pi.single_eq_same, mul_one, hzero, mul_zero, Finset.sum_const_zero, add_zero]
        rw [singleSquare_deriv_e1 D.2]
        by_cases hi : i' = 0
        · subst hi
          have hs1 : (0 : Fin (n + 1)).succ = (1 : Fin (n + 2)) := by
            ext; simp
          rw [hs1]
          simp
        · have hsne : i'.succ ≠ (1 : Fin (n + 2)) := by
            intro h
            apply hi
            ext
            have hv := congrArg Fin.val h
            simp at hv
            omega
          simp [hi, Pi.single_eq_of_ne hsne]
      · intro j
        have hsum : ∑ k : Fin (n + 1),
            D.1 (Pi.single ((1 : Fin (n + 2)).succAbove k) 1) i'.succ *
              (Pi.single ((1 : Fin (n + 2)).succAbove j) (1 : ℂ) : Fin (n + 2) → ℂ)
                ((1 : Fin (n + 2)).succAbove k) =
            D.1 (Pi.single ((1 : Fin (n + 2)).succAbove j) 1) i'.succ := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj
            have hne : (1 : Fin (n + 2)).succAbove k ≠ (1 : Fin (n + 2)).succAbove j :=
              fun h ↦ hkj (Fin.succAbove_right_injective h)
            simp [Pi.single_eq_of_ne hne]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        simp [hsum]
  right_inv p := by
    ext
    · simp [singleSquareDerivFromParam]
    · rename_i i j
      have hsum : ∑ k : Fin (n + 1),
          p.2 i k * (Pi.single ((1 : Fin (n + 2)).succAbove j) (1 : ℂ) : Fin (n + 2) → ℂ)
            ((1 : Fin (n + 2)).succAbove k) = p.2 i j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          have hne : (1 : Fin (n + 2)).succAbove k ≠ (1 : Fin (n + 2)).succAbove j :=
            fun h ↦ hkj (Fin.succAbove_right_injective h)
          simp [Pi.single_eq_of_ne hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      simp [singleSquareDerivFromParam, hsum]

/-- The $\alpha$-derivation space of `singleSquareHomDialgebra n` has complex dimension
$1 + (n + 1)^2$. -/
theorem finrank_derivationSubmodule_one_singleSquare (n : ℕ) :
    Module.finrank ℂ ((singleSquareHomDialgebra n).derivationSubmodule 1) =
      1 + (n + 1) * (n + 1) := by
  rw [(singleSquareDerivationEquiv n).finrank_eq, Module.finrank_prod, Module.finrank_self,
    Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [smul_eq_mul]

/-- `singleSquareHomDialgebra n` admits a nonzero $\alpha$-derivation for every
$n \in \mathbb{N}$. -/
theorem singleSquare_exists_nonzero_derivation (n : ℕ) :
    ∃ D : (Fin (n + 2) → ℂ) →ₗ[ℂ] (Fin (n + 2) → ℂ),
      (singleSquareHomDialgebra n).IsAlphaPowDerivation 1 D ∧ D ≠ 0 := by
  refine ⟨((singleSquareDerivationEquiv n).symm (1, 0)).1,
    ((singleSquareDerivationEquiv n).symm (1, 0)).2, ?_⟩
  intro h
  have h0 : ((singleSquareDerivationEquiv n).symm (1, 0)).1 (Pi.single 0 1) 0 = 0 := by
    rw [h]; rfl
  simp [singleSquareDerivationEquiv, singleSquareDerivFromParam] at h0

/-- The $n$-dimensional zero-product complex Hom-associative dialgebra with $\dashv = \vdash = 0$
and invertible twisting map $\alpha = \mathrm{id}$. -/
def zeroIdHomDialgebra (n : ℕ) : HomDialgebra ℂ (Fin n → ℂ) :=
  (Dialgebra.zero : Dialgebra ℂ (Fin n → ℂ)).toHomDialgebra

theorem zeroIdHomDialgebra_def (n : ℕ) :
    zeroIdHomDialgebra n = (Dialgebra.zero : Dialgebra ℂ (Fin n → ℂ)).toHomDialgebra := by rfl

@[simp, grind =] theorem zeroIdHomDialgebra_leftMul (n : ℕ) :
    (zeroIdHomDialgebra n).leftMul = 0 := by rfl

@[simp, grind =] theorem zeroIdHomDialgebra_rightMul (n : ℕ) :
    (zeroIdHomDialgebra n).rightMul = 0 := by rfl

@[simp, grind =] theorem zeroIdHomDialgebra_homMap (n : ℕ) :
    (zeroIdHomDialgebra n).homMap = LinearMap.id := by rfl

/-- `zeroIdHomDialgebra n` is multiplicative for every $n \in \mathbb{N}$. -/
theorem isMultiplicative_zeroIdHomDialgebra (n : ℕ) :
    (zeroIdHomDialgebra n).IsMultiplicative :=
  Dialgebra.isMultiplicative_toHomDialgebra (Dialgebra.zero : Dialgebra ℂ (Fin n → ℂ))

/-- Every linear endomorphism of $\mathbb{C}^n$ is an $\alpha^k$-derivation of
`zeroIdHomDialgebra n`, so its derivation space has complex dimension $n^2$. -/
theorem finrank_derivationSubmodule_zeroId (n k : ℕ) :
    Module.finrank ℂ ((zeroIdHomDialgebra n).derivationSubmodule k) = n * n := by
  have htop : (zeroIdHomDialgebra n).derivationSubmodule k = ⊤ := by
    rw [eq_top_iff]
    intro D _
    rw [HomDialgebra.mem_derivationSubmodule_iff, HomDialgebra.isAlphaPowDerivation_iff]
    exact ⟨by ext x; simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  rw [htop, finrank_top, Module.finrank_linearMap, Module.finrank_fin_fun]

/-- Coordinatewise multiplication on $\mathbb{C}^n$ as a bilinear map. -/
def coordProdMul (n : ℕ) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y i ↦ x i * y i)
    (fun _ _ _ ↦ by ext i; simp [add_mul])
    (fun _ _ _ ↦ by ext i; simp [mul_assoc])
    (fun _ _ _ ↦ by ext i; simp [mul_add])
    (fun _ _ _ ↦ by ext i; simp [mul_left_comm])

theorem coordProdMul_def (n : ℕ) :
    coordProdMul n = LinearMap.mk₂ ℂ (fun x y i ↦ x i * y i)
      (fun _ _ _ ↦ by ext i; simp [add_mul])
      (fun _ _ _ ↦ by ext i; simp [mul_assoc])
      (fun _ _ _ ↦ by ext i; simp [mul_add])
      (fun _ _ _ ↦ by ext i; simp [mul_left_comm]) := by rfl

@[simp, grind =] theorem coordProdMul_apply (n : ℕ) (x y : Fin n → ℂ) (i : Fin n) :
    coordProdMul n x y i = x i * y i := by rfl

/-- The $n$-dimensional semisimple commutative complex algebra $\mathbb{C}^n$ viewed as a
multiplicative Hom-associative dialgebra with $\dashv = \vdash$ coordinatewise and
$\alpha = \mathrm{id}$. -/
def coordProdHomDialgebra (n : ℕ) : HomDialgebra ℂ (Fin n → ℂ) where
  leftMul := coordProdMul n
  rightMul := coordProdMul n
  homMap := LinearMap.id
  left_left_homAssoc' x y z := by ext i; simp [mul_assoc]
  left_right_homAssoc' x y z := by ext i; simp [mul_assoc]
  right_left_homAssoc' x y z := by ext i; simp [mul_assoc]
  left_right_right_homAssoc' x y z := by ext i; simp [mul_assoc]
  right_right_homAssoc' x y z := by ext i; simp [mul_assoc]

@[simp, grind =] theorem coordProdHomDialgebra_leftMul (n : ℕ) :
    (coordProdHomDialgebra n).leftMul = coordProdMul n := by rfl

@[simp, grind =] theorem coordProdHomDialgebra_rightMul (n : ℕ) :
    (coordProdHomDialgebra n).rightMul = coordProdMul n := by rfl

@[simp, grind =] theorem coordProdHomDialgebra_homMap (n : ℕ) :
    (coordProdHomDialgebra n).homMap = LinearMap.id := by rfl

/-- `coordProdHomDialgebra n` is multiplicative for every $n \in \mathbb{N}$. -/
theorem isMultiplicative_coordProdHomDialgebra (n : ℕ) :
    (coordProdHomDialgebra n).IsMultiplicative := by
  rw [HomDialgebra.isMultiplicative_iff]
  exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `coordProdHomDialgebra (n + 1)` has nonzero left product. -/
theorem coordProdHomDialgebra_leftMul_ne_zero (n : ℕ) :
    (coordProdHomDialgebra (n + 1)).leftMul ≠ 0 := by
  intro h
  have h1 : (coordProdHomDialgebra (n + 1)).leftMul (Pi.single 0 1) (Pi.single 0 1) 0 = 0 := by
    rw [h]; rfl
  simp at h1

/-- `coordProdHomDialgebra (n + 1)` has nonzero right product. -/
theorem coordProdHomDialgebra_rightMul_ne_zero (n : ℕ) :
    (coordProdHomDialgebra (n + 1)).rightMul ≠ 0 := by
  intro h
  have h1 : (coordProdHomDialgebra (n + 1)).rightMul (Pi.single 0 1) (Pi.single 0 1) 0 = 0 := by
    rw [h]; rfl
  simp at h1

/-- Every $\alpha^k$-derivation of the coordinatewise dialgebra $\mathbb{C}^n$ vanishes
identically. -/
theorem derivationSubmodule_coordProd_eq_bot (n k : ℕ) :
    (coordProdHomDialgebra n).derivationSubmodule k = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Submodule.mem_bot]
  rw [HomDialgebra.mem_derivationSubmodule_iff] at hD
  have hsingle : ∀ i : Fin n, D (Pi.single i 1) = 0 := by
    intro i
    have hidem : coordProdMul n (Pi.single i 1) (Pi.single i 1) = Pi.single i 1 := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [Pi.single_eq_of_ne hji]
    have hmul := hD.map_leftMul (Pi.single i 1) (Pi.single i 1)
    simp only [coordProdHomDialgebra_leftMul, coordProdHomDialgebra_homMap, Module.End.id_pow,
      LinearMap.id_apply, hidem] at hmul
    ext j
    have hj := congrFun hmul j
    simp only [Pi.add_apply, coordProdMul_apply, Pi.zero_apply] at hj ⊢
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, mul_one, one_mul] at hj
      have h0 : D (Pi.single j 1) j = 0 := by
        have hsub : D (Pi.single j 1) j - D (Pi.single j 1) j =
            D (Pi.single j 1) j + D (Pi.single j 1) j - D (Pi.single j 1) j :=
          congrArg (fun z ↦ z - D (Pi.single j 1) j) hj
        simpa using hsub.symm
      exact h0
    · simp only [Pi.single_eq_of_ne hji, mul_zero, zero_mul, add_zero] at hj
      exact hj
  ext i j
  simp [hsingle]

/-- The $\alpha^k$-derivation space of `coordProdHomDialgebra n` has complex dimension $0$ for
every $n, k \in \mathbb{N}$. -/
theorem finrank_derivationSubmodule_coordProd (n k : ℕ) :
    Module.finrank ℂ ((coordProdHomDialgebra n).derivationSubmodule k) = 0 := by
  rw [derivationSubmodule_coordProd_eq_bot, finrank_bot]

/-- Standing-hypothesis non-vacuity in dimension 2: there exists a 2-dimensional multiplicative
complex Hom-associative dialgebra with nonzero products and a nonzero $\alpha$-derivation. -/
theorem exists_nontrivial_homDialgebra_dim_two :
    ∃ (H : HomDialgebra ℂ (Fin 2 → ℂ)) (D : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)),
      Module.finrank ℂ (Fin 2 → ℂ) = 2 ∧ H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧
        H.IsAlphaPowDerivation 1 D ∧ D ≠ 0 := by
  rcases singleSquare_exists_nonzero_derivation 0 with ⟨D, hD, hDne⟩
  exact ⟨singleSquareHomDialgebra 0, D, Module.finrank_fin_fun ℂ,
    isMultiplicative_singleSquareHomDialgebra 0, singleSquareHomDialgebra_leftMul_ne_zero 0,
    singleSquareHomDialgebra_rightMul_ne_zero 0, hD, hDne⟩

/-- Standing-hypothesis non-vacuity in dimension 3: there exists a 3-dimensional multiplicative
complex Hom-associative dialgebra with nonzero products and a nonzero $\alpha$-derivation. -/
theorem exists_nontrivial_homDialgebra_dim_three :
    ∃ (H : HomDialgebra ℂ (Fin 3 → ℂ)) (D : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)),
      Module.finrank ℂ (Fin 3 → ℂ) = 3 ∧ H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧
        H.IsAlphaPowDerivation 1 D ∧ D ≠ 0 :=
  ⟨truncPoly3HomDialgebra, truncPoly3Grading, Module.finrank_fin_fun ℂ,
    isMultiplicative_truncPoly3HomDialgebra, truncPoly3HomDialgebra_leftMul_ne_zero,
    truncPoly3HomDialgebra_rightMul_ne_zero, truncPoly3Grading_isAlphaPowDerivation 1,
    truncPoly3Grading_ne_zero⟩

/-- Standing-hypothesis non-vacuity in dimension 4: there exists a 4-dimensional multiplicative
complex Hom-associative dialgebra with nonzero products and a nonzero $\alpha$-derivation. -/
theorem exists_nontrivial_homDialgebra_dim_four :
    ∃ (H : HomDialgebra ℂ (Fin 4 → ℂ)) (D : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)),
      Module.finrank ℂ (Fin 4 → ℂ) = 4 ∧ H.IsMultiplicative ∧ H.leftMul ≠ 0 ∧ H.rightMul ≠ 0 ∧
        H.IsAlphaPowDerivation 1 D ∧ D ≠ 0 := by
  rcases singleSquare_exists_nonzero_derivation 2 with ⟨D, hD, hDne⟩
  exact ⟨singleSquareHomDialgebra 2, D, Module.finrank_fin_fun ℂ,
    isMultiplicative_singleSquareHomDialgebra 2, singleSquareHomDialgebra_leftMul_ne_zero 2,
    singleSquareHomDialgebra_rightMul_ne_zero 2, hD, hDne⟩

end ConcreteWitnesses

/-! ### 2. $\alpha^k$-derivations, graded commutators, and inner $\alpha^{k+1}$-derivations

Covers Definition 4.1 (`\label{df6}`, lines 1530–1543), the inner $\alpha^{k+1}$-derivation claim
(lines 1545–1566), and Proposition 4.2 (lines 1569–1598). -/

section AlphaPowDerivationsAndInner

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- Graded commutator closure for $\alpha^k$-derivations of a complex Hom-associative dialgebra:
if $D \in \mathrm{Der}_{\alpha^k}(H)$ and $D' \in \mathrm{Der}_{\alpha^s}(H)$, then
$[D, D'] = D \circ D' - D' \circ D \in \mathrm{Der}_{\alpha^{k+s}}(H)$. -/
theorem commutator_isAlphaPowDerivation {H : HomDialgebra ℂ A} {k s : ℕ} {D D' : A →ₗ[ℂ] A}
    (hD : H.IsAlphaPowDerivation k D) (hD' : H.IsAlphaPowDerivation s D') :
    H.IsAlphaPowDerivation (k + s) (D.comp D' - D'.comp D) :=
  hD.commutator hD'

/-- Sound twisted-adjoint inner derivation theorem: in a multiplicative complex Hom-associative
dialgebra $H$, for every $f \in A$ with $\alpha(f) = f$ and every $k \in \mathbb{N}$, the
$k$-twisted adjoint map $g \mapsto \alpha^k(g) \dashv f - f \vdash \alpha^k(g)$ is an
$\alpha^{k+1}$-derivation of $H$. -/
theorem twistedAdjoint_isAlphaPowDerivation {H : HomDialgebra ℂ A} (hH : H.IsMultiplicative)
    (k : ℕ) {f : A} (hf : H.homMap f = f) :
    H.IsAlphaPowDerivation (k + 1) (H.twistedAdjoint k f) :=
  hH.isAlphaPowDerivation_twistedAdjoint k hf

/-- The one-sided left inner map $g \mapsto \alpha^k(g) \dashv f$ on a complex Hom-associative
dialgebra $H$. -/
def claimedLeftInner (H : HomDialgebra ℂ A) (k : ℕ) (f : A) : A →ₗ[ℂ] A :=
  H.leftMul.flip f ∘ₗ (H.homMap ^ k)

theorem claimedLeftInner_def (H : HomDialgebra ℂ A) (k : ℕ) (f : A) :
    claimedLeftInner H k f = H.leftMul.flip f ∘ₗ (H.homMap ^ k) := by rfl

@[simp, grind =] theorem claimedLeftInner_apply (H : HomDialgebra ℂ A) (k : ℕ) (f g : A) :
    claimedLeftInner H k f g = H.leftMul ((H.homMap ^ k) g) f := by rfl

/-- The one-sided right inner map $g \mapsto \alpha^k(g) \vdash f$ on a complex Hom-associative
dialgebra $H$. -/
def claimedRightInner (H : HomDialgebra ℂ A) (k : ℕ) (f : A) : A →ₗ[ℂ] A :=
  H.rightMul.flip f ∘ₗ (H.homMap ^ k)

theorem claimedRightInner_def (H : HomDialgebra ℂ A) (k : ℕ) (f : A) :
    claimedRightInner H k f = H.rightMul.flip f ∘ₗ (H.homMap ^ k) := by rfl

@[simp, grind =] theorem claimedRightInner_apply (H : HomDialgebra ℂ A) (k : ℕ) (f g : A) :
    claimedRightInner H k f g = H.rightMul ((H.homMap ^ k) g) f := by rfl

/-- Concrete witness refuting the one-sided left inner map: on $\mathbb{C}$ with standard
multiplication and $\alpha = \mathrm{id}$, the map $g \mapsto \alpha^k(g) \dashv 1 = g$ is not an
$\alpha^{k+1}$-derivation for any $k \in \mathbb{N}$. -/
theorem not_isAlphaPowDerivation_claimedLeftInner_scalar (k : ℕ) :
    ¬ complexScalarHomDialgebra.IsAlphaPowDerivation (k + 1)
        (claimedLeftInner complexScalarHomDialgebra k (1 : ℂ)) := by
  intro h
  have h1 := h.map_leftMul (1 : ℂ) (1 : ℂ)
  simp only [claimedLeftInner_apply, complexScalarHomDialgebra_leftMul_apply,
    complexScalarHomDialgebra_homMap, Module.End.id_pow, LinearMap.id_apply, mul_one] at h1
  norm_num at h1

/-- Concrete witness refuting the one-sided right inner map: on $\mathbb{C}$ with standard
multiplication and $\alpha = \mathrm{id}$, the map $g \mapsto \alpha^k(g) \vdash 1 = g$ is not an
$\alpha^{k+1}$-derivation for any $k \in \mathbb{N}$. -/
theorem not_isAlphaPowDerivation_claimedRightInner_scalar (k : ℕ) :
    ¬ complexScalarHomDialgebra.IsAlphaPowDerivation (k + 1)
        (claimedRightInner complexScalarHomDialgebra k (1 : ℂ)) := by
  intro h
  have h1 := h.map_rightMul (1 : ℂ) (1 : ℂ)
  simp only [claimedRightInner_apply, complexScalarHomDialgebra_rightMul_apply,
    complexScalarHomDialgebra_homMap, Module.End.id_pow, LinearMap.id_apply, mul_one] at h1
  norm_num at h1

/-- Refutation of the universal left-inner $\alpha^{k+1}$-derivation claim under all standing
hypotheses (multiplicativity, nonzero products, and $\alpha(f) = f$). -/
theorem refute_leftInner_isAlphaPowDerivation (k : ℕ) :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (f : B), H.homMap f = f →
          H.IsAlphaPowDerivation (k + 1) (claimedLeftInner H k f)) := by
  intro h
  exact not_isAlphaPowDerivation_claimedLeftInner_scalar k
    (h ℂ complexScalarHomDialgebra isMultiplicative_complexScalarHomDialgebra
      complexScalarHomDialgebra_leftMul_ne_zero complexScalarHomDialgebra_rightMul_ne_zero
      (1 : ℂ) rfl)

/-- Refutation of the universal right-inner $\alpha^{k+1}$-derivation claim under all standing
hypotheses (multiplicativity, nonzero products, and $\alpha(f) = f$). -/
theorem refute_rightInner_isAlphaPowDerivation (k : ℕ) :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (f : B), H.homMap f = f →
          H.IsAlphaPowDerivation (k + 1) (claimedRightInner H k f)) := by
  intro h
  exact not_isAlphaPowDerivation_claimedRightInner_scalar k
    (h ℂ complexScalarHomDialgebra isMultiplicative_complexScalarHomDialgebra
      complexScalarHomDialgebra_leftMul_ne_zero complexScalarHomDialgebra_rightMul_ne_zero
      (1 : ℂ) rfl)

end AlphaPowDerivationsAndInner

/-! ### 3. Hom-associative triple systems, triple derivations, and refutations (Props. 4.6–4.7)

Covers Definitions 4.3–4.5 (lines 1600–1645), Proposition 4.6 (`\label{pro1}`, lines 1647–1668),
and Proposition 4.7 (lines 1670–1679). -/

section TripleSystemsAndTripleDerivations

variable {A : Type*} [AddCommGroup A] [Module ℂ A]

/-- The left triple product $(x, y, z) \mapsto (x \dashv y) \dashv \alpha(z)$ of a multiplicative
complex Hom-associative dialgebra forms a Hom-associative triple system with twisting map
$\alpha^2$. -/
theorem leftTripleMul_isHomAssocTripleSystem {H : HomDialgebra ℂ A} (hH : H.IsMultiplicative) :
    IsHomAssocTripleSystem H.leftTripleMul (H.homMap ^ 2) :=
  hH.isHomAssocTripleSystem_leftTripleMul

/-- The right triple product $(x, y, z) \mapsto (x \vdash y) \vdash \alpha(z)$ of a multiplicative
complex Hom-associative dialgebra forms a Hom-associative triple system with twisting map
$\alpha^2$. -/
theorem rightTripleMul_isHomAssocTripleSystem {H : HomDialgebra ℂ A} (hH : H.IsMultiplicative) :
    IsHomAssocTripleSystem H.rightTripleMul (H.homMap ^ 2) :=
  hH.isHomAssocTripleSystem_rightTripleMul

/-- Every $\alpha^k$-derivation of a multiplicative complex Hom-associative dialgebra is an
associative triple $\alpha^k$-derivation. -/
theorem isAssocTripleDerivation_of_isAlphaPowDerivation {H : HomDialgebra ℂ A}
    (hH : H.IsMultiplicative) {k : ℕ} {D : A →ₗ[ℂ] A} (hD : H.IsAlphaPowDerivation k D) :
    H.IsAssocTripleDerivation k D :=
  hH.isAssocTripleDerivation_of_isAlphaPowDerivation hD

/-- Every associative triple $\alpha^k$-derivation of a complex Hom-associative dialgebra is a
Jordan triple $\alpha^k$-derivation. -/
theorem isJordanTripleDerivation_of_isAssocTripleDerivation {H : HomDialgebra ℂ A} {k : ℕ}
    {D : A →ₗ[ℂ] A} (hD : H.IsAssocTripleDerivation k D) :
    H.IsJordanTripleDerivation k D :=
  hD.isJordanTripleDerivation

/-- Polarization characterization over $\mathbb{C}$: an endomorphism $D$ of a complex
Hom-associative dialgebra $H$ is an associative triple $\alpha^k$-derivation if and only if $D$ is
a Jordan triple $\alpha^k$-derivation whose left and right triple defects are symmetric in the
outer arguments $(x, z)$. -/
theorem isAssocTripleDerivation_iff_jordan_and_symm (H : HomDialgebra ℂ A) (k : ℕ)
    (D : A →ₗ[ℂ] A) :
    H.IsAssocTripleDerivation k D ↔ H.IsJordanTripleDerivation k D ∧
      (∀ x y z : A, H.leftTripleDefect k D x y z = H.leftTripleDefect k D z y x) ∧
      ∀ x y z : A, H.rightTripleDefect k D x y z = H.rightTripleDefect k D z y x :=
  H.isAssocTripleDerivation_iff_isJordanTripleDerivation_and_symm
    (isUnit_iff_ne_zero.mpr two_ne_zero) k D

/-- Polarization characterization over $\mathbb{C}$ for generalized triple derivations:
$(D, \delta)$ is a generalized associative triple $\alpha^k$-derivation of $H$ if and only if
$(D, \delta)$ is a generalized Jordan triple $\alpha^k$-derivation and the outer triple defects of
both $\delta$ and $(D, \delta)$ are symmetric in $(x, z)$. -/
theorem isGenAssocTripleDerivation_iff_genJordan_and_symm (H : HomDialgebra ℂ A) (k : ℕ)
    (D δ : A →ₗ[ℂ] A) :
    H.IsGenAssocTripleDerivation k D δ ↔ H.IsGenJordanTripleDerivation k D δ ∧
      (∀ x y z : A, H.leftTripleDefect k δ x y z = H.leftTripleDefect k δ z y x) ∧
      (∀ x y z : A, H.rightTripleDefect k δ x y z = H.rightTripleDefect k δ z y x) ∧
      (∀ x y z : A, H.genLeftTripleDefect k D δ x y z = H.genLeftTripleDefect k D δ z y x) ∧
      ∀ x y z : A, H.genRightTripleDefect k D δ x y z = H.genRightTripleDefect k D δ z y x :=
  H.isGenAssocTripleDerivation_iff_isGenJordanTripleDerivation_and_symm
    (isUnit_iff_ne_zero.mpr two_ne_zero) k D δ

/-- The trilinear map $A(x, y, z) = (\alpha \circ D)((x \dashv y) \dashv z)$ appearing in the
cyclic-sum characterization claimed for associative triple derivations. -/
def prop46Map (H : HomDialgebra ℂ A) (D : A →ₗ[ℂ] A) (x y z : A) : A :=
  H.homMap (D (H.leftMul (H.leftMul x y) z))

theorem prop46Map_def (H : HomDialgebra ℂ A) (D : A →ₗ[ℂ] A) (x y z : A) :
    prop46Map H D x y z = H.homMap (D (H.leftMul (H.leftMul x y) z)) := by rfl

@[simp, grind =] theorem prop46Map_apply (H : HomDialgebra ℂ A) (D : A →ₗ[ℂ] A) (x y z : A) :
    prop46Map H D x y z = H.homMap (D (H.leftMul (H.leftMul x y) z)) := by rfl

/-- On $t\mathbb{C}[t]/(t^4)$ with grading derivation $D$, the cyclic sum
$A(e_0, e_0, e_0) + A(e_0, e_0, e_0) + A(e_0, e_0, e_0)$ has third coordinate $9 \ne 0$. -/
theorem prop46Map_truncPoly3Grading_cyclic_ne_zero :
    let e0 : Fin 3 → ℂ := Pi.single 0 1
    prop46Map truncPoly3HomDialgebra truncPoly3Grading e0 e0 e0 +
      prop46Map truncPoly3HomDialgebra truncPoly3Grading e0 e0 e0 +
      prop46Map truncPoly3HomDialgebra truncPoly3Grading e0 e0 e0 ≠ 0 := by
  intro e0 h
  have h2 := congrFun h 2
  simp [e0, prop46Map_apply] at h2
  norm_num at h2

/-- Refutation of the cyclic-sum characterization of associative triple derivations under all
standing hypotheses (multiplicativity and nonzero products), valid for every
$k \in \mathbb{N}$. -/
theorem refute_prop46_pro1 (k : ℕ) :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (D : B →ₗ[ℂ] B),
          H.IsAssocTripleDerivation k D ↔
            H.IsJordanTripleDerivation k D ∧
              ∀ x y z : B, prop46Map H D x y z + prop46Map H D y z x +
                prop46Map H D z x y = 0) := by
  intro h
  have hiff := h (Fin 3 → ℂ) truncPoly3HomDialgebra isMultiplicative_truncPoly3HomDialgebra
    truncPoly3HomDialgebra_leftMul_ne_zero truncPoly3HomDialgebra_rightMul_ne_zero
    truncPoly3Grading
  have hassoc : truncPoly3HomDialgebra.IsAssocTripleDerivation k truncPoly3Grading :=
    isAssocTripleDerivation_of_isAlphaPowDerivation isMultiplicative_truncPoly3HomDialgebra
      (truncPoly3Grading_isAlphaPowDerivation k)
  have hcyc := (hiff.mp hassoc).2 (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)
  exact prop46Map_truncPoly3Grading_cyclic_ne_zero hcyc

/-- The trilinear term $(\alpha^k(x) \dashv \alpha^k(y)) \dashv (D - \delta)(z)$ appearing in the
cyclic-sum condition claimed for generalized associative triple derivations. -/
def prop47Term (H : HomDialgebra ℂ A) (k : ℕ) (D δ : A →ₗ[ℂ] A) (x y z : A) : A :=
  H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) ((D - δ) z)

theorem prop47Term_def (H : HomDialgebra ℂ A) (k : ℕ) (D δ : A →ₗ[ℂ] A) (x y z : A) :
    prop47Term H k D δ x y z =
      H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) ((D - δ) z) := by rfl

@[simp, grind =] theorem prop47Term_apply (H : HomDialgebra ℂ A) (k : ℕ) (D δ : A →ₗ[ℂ] A)
    (x y z : A) :
    prop47Term H k D δ x y z =
      H.leftMul (H.leftMul ((H.homMap ^ k) x) ((H.homMap ^ k) y)) ((D - δ) z) := by rfl

/-- On $t\mathbb{C}[t]/(t^4)$ with $\alpha = \mathrm{id}$, the identity map is a generalized
associative triple $\alpha^k$-derivation with respect to $\delta = 0$ for every
$k \in \mathbb{N}$. -/
theorem truncPoly3_id_isGenAssocTripleDerivation_zero (k : ℕ) :
    truncPoly3HomDialgebra.IsGenAssocTripleDerivation k LinearMap.id 0 := by
  rw [HomDialgebra.isGenAssocTripleDerivation_iff]
  refine ⟨rfl, truncPoly3HomDialgebra.isAssocTripleDerivation_zero k, ?_, ?_⟩
  · intro x y z; simp
  · intro x y z; simp

/-- On $t\mathbb{C}[t]/(t^4)$ with $D = \mathrm{id}$ and $\delta = 0$, the cyclic sum of
`prop47Term` at $(e_0, e_0, e_0)$ has third coordinate $3 \ne 0$ for every $k \in \mathbb{N}$. -/
theorem prop47Term_truncPoly3_cyclic_ne_zero (k : ℕ) :
    let e0 : Fin 3 → ℂ := Pi.single 0 1
    prop47Term truncPoly3HomDialgebra k LinearMap.id 0 e0 e0 e0 +
      prop47Term truncPoly3HomDialgebra k LinearMap.id 0 e0 e0 e0 +
      prop47Term truncPoly3HomDialgebra k LinearMap.id 0 e0 e0 e0 ≠ 0 := by
  intro e0 h
  have h2 := congrFun h 2
  simp [e0, prop47Term_apply] at h2
  norm_num at h2

/-- Refutation of the cyclic-sum characterization of generalized associative triple derivations
under all standing hypotheses (multiplicativity and nonzero products), valid for every
$k \in \mathbb{N}$. -/
theorem refute_prop47_genTripleDerivation (k : ℕ) :
    ¬ (∀ (B : Type) [AddCommGroup B] [Module ℂ B] (H : HomDialgebra ℂ B),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        ∀ (D δ : B →ₗ[ℂ] B),
          H.IsGenAssocTripleDerivation k D δ ↔
            H.IsGenJordanTripleDerivation k D δ ∧
              ∀ x y z : B, prop47Term H k D δ x y z + prop47Term H k D δ y z x +
                prop47Term H k D δ z x y = 0) := by
  intro h
  have hiff := h (Fin 3 → ℂ) truncPoly3HomDialgebra isMultiplicative_truncPoly3HomDialgebra
    truncPoly3HomDialgebra_leftMul_ne_zero truncPoly3HomDialgebra_rightMul_ne_zero
    LinearMap.id 0
  have hcyc := (hiff.mp (truncPoly3_id_isGenAssocTripleDerivation_zero k)).2
    (Pi.single 0 1) (Pi.single 0 1) (Pi.single 0 1)
  exact prop47Term_truncPoly3_cyclic_ne_zero k hcyc

end TripleSystemsAndTripleDerivations

/-! ### 4. Matrix equations and dimension refutations (Thms. 4.9–4.10, Cor. 4.12)

Covers Definition 4.8 (`\label{dia2}`, lines 1708–1717), matrix equations (`\label{deq1}`–
`\label{deq3}`, lines 1728–1730), Theorem 4.9 (lines 1734–1777), Theorem 4.10 (`\label{dthieo2}`,
lines 1784–1925), and Corollary 4.12 (lines 2200–2206). -/

section MatrixEquationsAndDimensionRefutations

private lemma basis_comm_iff_matrix {A : Type*} [AddCommGroup A] [Module ℂ A] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ A) (D α : A →ₗ[ℂ] A) :
    D.comp α = α.comp D ↔
      ∀ q k : Fin n,
        ∑ p : Fin n, LinearMap.toMatrix b b D p k * LinearMap.toMatrix b b α q p =
          ∑ p : Fin n, LinearMap.toMatrix b b α p k * LinearMap.toMatrix b b D q p := by
  constructor
  · intro h q k
    have hmat : LinearMap.toMatrix b b (α.comp D) = LinearMap.toMatrix b b (D.comp α) := by
      rw [h]
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b] at hmat
    have hqk := congrFun (congrFun hmat q) k
    simp only [Matrix.mul_apply] at hqk
    simpa [mul_comm] using hqk
  · intro h
    apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_comp b b b]
    ext q k
    simp only [Matrix.mul_apply]
    simpa [mul_comm] using (h q k).symm

private lemma basis_leibniz_iff_matrix {A : Type*} [AddCommGroup A] [Module ℂ A] {n : ℕ}
    (b : Module.Basis (Fin n) ℂ A) (μ : A →ₗ[ℂ] A →ₗ[ℂ] A) (D α : A →ₗ[ℂ] A) :
    (∀ x y : A, D (μ x y) = μ (D x) (α y) + μ (α x) (D y)) ↔
      ∀ i j q : Fin n,
        ∑ p : Fin n, b.repr (μ (b i) (b j)) p * LinearMap.toMatrix b b D q p =
          (∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b D k i * LinearMap.toMatrix b b α p j *
              b.repr (μ (b k) (b p)) q) +
          ∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b α k i * LinearMap.toMatrix b b D p j *
              b.repr (μ (b k) (b p)) q := by
  have hlhs : ∀ i j q : Fin n, b.repr (D (μ (b i) (b j))) q =
      ∑ p : Fin n, b.repr (μ (b i) (b j)) p * LinearMap.toMatrix b b D q p := by
    intro i j q
    rw [← b.coord_apply q]
    conv_lhs => rw [← b.sum_repr (μ (b i) (b j))]
    simp only [map_sum, map_smul, smul_eq_mul]
    simp only [b.coord_apply, LinearMap.toMatrix_apply]
  have hterm : ∀ (S T : A →ₗ[ℂ] A) (i j q : Fin n),
      b.repr (μ (S (b i)) (T (b j))) q =
        ∑ k : Fin n, ∑ p : Fin n,
          LinearMap.toMatrix b b S k i * LinearMap.toMatrix b b T p j *
            b.repr (μ (b k) (b p)) q := by
    intro S T i j q
    rw [← b.coord_apply q]
    conv_lhs => rw [← b.sum_repr (S (b i)), ← b.sum_repr (T (b j))]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    simp only [b.coord_apply, LinearMap.toMatrix_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  constructor
  · intro h i j q
    have hq := congrArg (fun v ↦ b.repr v q) (h (b i) (b j))
    rw [map_add, Finsupp.add_apply, hlhs, hterm D α, hterm α D] at hq
    exact hq
  · intro h x y
    rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add]
    congr 1
    apply b.repr.injective
    ext q
    rw [map_add, Finsupp.add_apply, hlhs, hterm D α, hterm α D]
    exact h i j q

/-- Coordinate matrix characterization of $\alpha$-derivations ($k = 1$) of an $n$-dimensional
complex Hom-associative dialgebra with respect to a basis `b : Module.Basis (Fin n) ℂ A`. -/
theorem deriv_one_iff_matrix_eqs {A : Type*} [AddCommGroup A] [Module ℂ A]
    (H : HomDialgebra ℂ A) {n : ℕ} (b : Module.Basis (Fin n) ℂ A) (D : A →ₗ[ℂ] A) :
    H.IsAlphaPowDerivation 1 D ↔
      (∀ q k : Fin n,
        ∑ p : Fin n, LinearMap.toMatrix b b D p k * LinearMap.toMatrix b b H.homMap q p =
          ∑ p : Fin n, LinearMap.toMatrix b b H.homMap p k * LinearMap.toMatrix b b D q p) ∧
      (∀ i j q : Fin n,
        ∑ p : Fin n, b.repr (H.leftMul (b i) (b j)) p * LinearMap.toMatrix b b D q p =
          (∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b D k i * LinearMap.toMatrix b b H.homMap p j *
              b.repr (H.leftMul (b k) (b p)) q) +
          ∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b H.homMap k i * LinearMap.toMatrix b b D p j *
              b.repr (H.leftMul (b k) (b p)) q) ∧
      (∀ i j q : Fin n,
        ∑ p : Fin n, b.repr (H.rightMul (b i) (b j)) p * LinearMap.toMatrix b b D q p =
          (∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b D k i * LinearMap.toMatrix b b H.homMap p j *
              b.repr (H.rightMul (b k) (b p)) q) +
          ∑ k : Fin n, ∑ p : Fin n,
            LinearMap.toMatrix b b H.homMap k i * LinearMap.toMatrix b b D p j *
              b.repr (H.rightMul (b k) (b p)) q) := by
  rw [HomDialgebra.isAlphaPowDerivation_one_iff, basis_comm_iff_matrix b D H.homMap,
    basis_leibniz_iff_matrix b H.leftMul D H.homMap,
    basis_leibniz_iff_matrix b H.rightMul D H.homMap]

/-- Refutation of the 2-dimensional $\alpha$-derivation dimension claim: there exists a
nontrivial 2-dimensional multiplicative complex Hom-associative dialgebra whose
$\alpha$-derivation space has dimension $2 \ne 1$. -/
theorem refute_thm49_2d_derivation_dim :
    ¬ (∀ (H : HomDialgebra ℂ (Fin 2 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.derivationSubmodule 1) = 1) := by
  intro h
  have h1 := h (singleSquareHomDialgebra 0) (isMultiplicative_singleSquareHomDialgebra 0)
    (singleSquareHomDialgebra_leftMul_ne_zero 0) (singleSquareHomDialgebra_rightMul_ne_zero 0)
  rw [finrank_derivationSubmodule_one_singleSquare 0] at h1
  norm_num at h1

/-- Refutation of the 3-dimensional $\alpha$-derivation dimension bound: there exists a
nontrivial 3-dimensional multiplicative complex Hom-associative dialgebra whose
$\alpha$-derivation space has dimension $5 > 4$. -/
theorem refute_thm410_dthieo2_3d_derivation_dim :
    ¬ (∀ (H : HomDialgebra ℂ (Fin 3 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.derivationSubmodule 1) ≤ 4) := by
  intro h
  have h1 := h (singleSquareHomDialgebra 1) (isMultiplicative_singleSquareHomDialgebra 1)
    (singleSquareHomDialgebra_leftMul_ne_zero 1) (singleSquareHomDialgebra_rightMul_ne_zero 1)
  rw [finrank_derivationSubmodule_one_singleSquare 1] at h1
  norm_num at h1

/-- Refutation of all three claimed derivation-dimension ranges in dimensions 2, 3, and 4:
in dimension 2 the zero-product dialgebra with $\alpha = \mathrm{id}$ attains dimension $4 > 2$;
in dimension 3 the nontrivial dialgebra `singleSquareHomDialgebra 1` attains dimension $5 > 3$;
and in dimension 4 the nontrivial dialgebras `coordProdHomDialgebra 4` and
`singleSquareHomDialgebra 2` violate the lower bound $1$ (attaining $0$) and upper bound $4$
(attaining $10$), respectively. -/
theorem refute_cor412_dim_bounds :
    (¬ ∀ (H : HomDialgebra ℂ (Fin 2 → ℂ)), H.IsMultiplicative →
        Module.finrank ℂ (H.derivationSubmodule 1) ≤ 2) ∧
    (¬ ∀ (H : HomDialgebra ℂ (Fin 3 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.derivationSubmodule 1) ≤ 3) ∧
    (¬ ∀ (H : HomDialgebra ℂ (Fin 4 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        1 ≤ Module.finrank ℂ (H.derivationSubmodule 1)) ∧
    (¬ ∀ (H : HomDialgebra ℂ (Fin 4 → ℂ)),
        H.IsMultiplicative → H.leftMul ≠ 0 → H.rightMul ≠ 0 →
        Module.finrank ℂ (H.derivationSubmodule 1) ≤ 4) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have h1 := h (zeroIdHomDialgebra 2) (isMultiplicative_zeroIdHomDialgebra 2)
    rw [finrank_derivationSubmodule_zeroId 2 1] at h1
    norm_num at h1
  · intro h
    have h1 := h (singleSquareHomDialgebra 1) (isMultiplicative_singleSquareHomDialgebra 1)
      (singleSquareHomDialgebra_leftMul_ne_zero 1) (singleSquareHomDialgebra_rightMul_ne_zero 1)
    rw [finrank_derivationSubmodule_one_singleSquare 1] at h1
    norm_num at h1
  · intro h
    have h1 := h (coordProdHomDialgebra 4) (isMultiplicative_coordProdHomDialgebra 4)
      (coordProdHomDialgebra_leftMul_ne_zero 3) (coordProdHomDialgebra_rightMul_ne_zero 3)
    rw [finrank_derivationSubmodule_coordProd 4 1] at h1
    norm_num at h1
  · intro h
    have h1 := h (singleSquareHomDialgebra 2) (isMultiplicative_singleSquareHomDialgebra 2)
      (singleSquareHomDialgebra_leftMul_ne_zero 2) (singleSquareHomDialgebra_rightMul_ne_zero 2)
    rw [finrank_derivationSubmodule_one_singleSquare 2] at h1
    norm_num at h1

end MatrixEquationsAndDimensionRefutations

end Papers.arxiv_2305_04041
