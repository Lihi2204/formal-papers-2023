module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasser Heydari, Kazuo Muroi, "Systems of
   Equations in Elamite Mathematics", arXiv:2310.06994 (v1), https://arxiv.org/abs/2310.06994.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Definitions for Systems of Equations in Elamite Mathematics

Core definitions and system predicates formalizing the mathematical systems of equations studied
in Nasser Heydari and Kazuo Muroi, *Systems of Equations in Elamite Mathematics*
(`arXiv:2310.06994v1`).

## Main declarations

- `sexagesimalNat`, `sexagesimalFrac`: Base-60 positional evaluation for integer and fractional
  Babylonian/Elamite sexagesimal numerals.
- `SystemSolutionSet`, `polyZeroSet`, `conchoidDeSluzePoly`, `TranscendentalExamplePred`:
  General simultaneous systems, polynomial zero sets, and the Conchoid of de Sluze (`§2`–`§3`).
- `LinearSystemSet`, `LinearPlanePred`, `LinearThreeVarPred`, `LinearReducedPred`,
  `ThreeVarElimPred`, `SymmetricChangePred`, `SymmetricReducedPred`: Linear and polynomial
  systems from `§4`.
- `Smt8FirstPred`, `Smt8FirstAuxPred`, `Smt8SecondPred`, `Smt11FirstPred`, `Smt11SecondPred`,
  `Smt17Pred`, `Smt19Pred`: Simultaneous equation systems from the Susa Mathematical Texts
  SMT No. 8, No. 11, No. 17, and No. 19 (`§5`).

## Source correspondence

- `SystemsofEquations.tex:218-235`: `SystemSolutionSet`,
  `TranscendentalExamplePred`.
- `SystemsofEquations.tex:243-256`: `polyZeroSet`, `conchoidDeSluzePoly`.
- `SystemsofEquations.tex:267-368`: `LinearSystemSet`,
  `LinearPlanePred`, `LinearThreeVarPred`, `LinearReducedPred`, `ThreeVarElimPred`,
  `SymmetricChangePred`, `SymmetricReducedPred`.
- `SystemsofEquations.tex:421-1194` (`\label{equ-8-a}` through `\label{equ-SMT19-l}`):
  `Smt8FirstPred`, `Smt8FirstAuxPred`, `Smt8SecondPred`, `Smt11FirstPred`, `Smt11SecondPred`,
  `Smt17Pred`, `Smt19Pred`.
-/

public section

namespace Papers.arxiv_2310_06994

/-- Base-60 positional evaluation of a list of sexagesimal digits (most significant first). -/
def sexagesimalNat (digits : List ℕ) : ℕ :=
  digits.foldl (fun acc d ↦ acc * 60 + d) 0

private lemma foldl_base60_eq (init : ℕ) (digits : List ℕ) :
    digits.foldl (fun acc d ↦ acc * 60 + d) init =
      init * 60 ^ digits.length + sexagesimalNat digits := by
  induction digits generalizing init with
  | nil => simp [sexagesimalNat]
  | cons d ds ih =>
    simp only [sexagesimalNat, List.foldl_cons, List.length_cons] at ih ⊢
    rw [ih (init * 60 + d), ih (0 * 60 + d)]
    ring

@[simp]
theorem sexagesimalNat_nil : sexagesimalNat [] = 0 := by
  simp [sexagesimalNat]

@[simp]
theorem sexagesimalNat_cons (d : ℕ) (ds : List ℕ) :
    sexagesimalNat (d :: ds) = d * 60 ^ ds.length + sexagesimalNat ds := by
  simp only [sexagesimalNat, List.foldl_cons]
  rw [foldl_base60_eq]
  simp [sexagesimalNat]

/-- Rational value of a sexagesimal number `intDigits ; fracDigits` in base 60. -/
def sexagesimalFrac (intDigits fracDigits : List ℕ) : ℚ :=
  (sexagesimalNat intDigits : ℚ) +
    (sexagesimalNat fracDigits : ℚ) / (60 : ℚ) ^ fracDigits.length

@[simp]
theorem sexagesimalFrac_apply (intDigits fracDigits : List ℕ) :
    sexagesimalFrac intDigits fracDigits =
      (sexagesimalNat intDigits : ℚ) +
        (sexagesimalNat fracDigits : ℚ) / (60 : ℚ) ^ fracDigits.length := by
  rw [sexagesimalFrac]

/-- Solution set of a system of `m` simultaneous real equations in `n` unknowns. -/
def SystemSolutionSet {m n : ℕ} (F : Fin m → (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x | ∀ i, F i x = 0}

@[simp]
theorem mem_systemSolutionSet_iff {m n : ℕ} (F : Fin m → (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    x ∈ SystemSolutionSet F ↔ ∀ i, F i x = 0 := by
  rw [SystemSolutionSet]; rfl

/-- Real zero set `Z_p ⊆ ℝ^n` of a multivariate polynomial `p`. -/
def polyZeroSet {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {z | MvPolynomial.eval z p = 0}

@[simp]
theorem mem_polyZeroSet_iff {n : ℕ} (p : MvPolynomial (Fin n) ℝ) (z : Fin n → ℝ) :
    z ∈ polyZeroSet p ↔ MvPolynomial.eval z p = 0 := by
  rw [polyZeroSet]; rfl

/-- The cubic polynomial `p(x, y) = (x - 1)(x^2 + y^2) + 4x^2` defining the Conchoid of de Sluze. -/
noncomputable def conchoidDeSluzePoly : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0 - 1) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) +
    4 * MvPolynomial.X 0 ^ 2

@[simp]
theorem eval_conchoidDeSluzePoly (z : Fin 2 → ℝ) :
    MvPolynomial.eval z conchoidDeSluzePoly =
      (z 0 - 1) * (z 0 ^ 2 + z 1 ^ 2) + 4 * z 0 ^ 2 := by
  simp [conchoidDeSluzePoly]

/-- Illustrative non-polynomial system of three equations in three real unknowns (`eq-ab`). -/
def TranscendentalExamplePred (x y z : ℝ) : Prop :=
  x ^ 2 - y * x ^ 3 * z - Real.sin (x * z) = 0 ∧
    Real.log (x ^ 3 - y) + Real.sqrt (z + 4) = 0 ∧
    x * y * z - z ^ 4 + y ^ 3 - 5 = 0

@[simp]
theorem transcendentalExamplePred_iff (x y z : ℝ) :
    TranscendentalExamplePred x y z ↔
      x ^ 2 - y * x ^ 3 * z - Real.sin (x * z) = 0 ∧
        Real.log (x ^ 3 - y) + Real.sqrt (z + 4) = 0 ∧
        x * y * z - z ^ 4 + y ^ 3 - 5 = 0 := by
  rw [TranscendentalExamplePred]

/-- Solution set of a system of `m` linear equations in `n` unknowns with coefficient matrix `A`
and right-hand side `b`. -/
def LinearSystemSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (Fin n → ℝ) :=
  {x | ∀ i, ∑ j, A i j * x j = b i}

@[simp]
theorem mem_linearSystemSet_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x : Fin n → ℝ) :
    x ∈ LinearSystemSet A b ↔ ∀ i, ∑ j, A i j * x j = b i := by
  rw [LinearSystemSet]; rfl

/-- Two-plane linear system `x + y - z = 1`, `x - y + z = 1` (`eq-ba`, `Figure2`). -/
def LinearPlanePred (x y z : ℝ) : Prop :=
  x + y - z = 1 ∧ x - y + z = 1

@[simp]
theorem linearPlanePred_iff (x y z : ℝ) :
    LinearPlanePred x y z ↔ x + y - z = 1 ∧ x - y + z = 1 := by
  rw [LinearPlanePred]

/-- Three-variable linear system `2x - y + 3z = 2`, `x + y + 2z = 1`, `-x + 2y + z = 0` (`eq-b`). -/
def LinearThreeVarPred (x y z : ℝ) : Prop :=
  2 * x - y + 3 * z = 2 ∧ x + y + 2 * z = 1 ∧ -x + 2 * y + z = 0

@[simp]
theorem linearThreeVarPred_iff (x y z : ℝ) :
    LinearThreeVarPred x y z ↔
      2 * x - y + 3 * z = 2 ∧ x + y + 2 * z = 1 ∧ -x + 2 * y + z = 0 := by
  rw [LinearThreeVarPred]

/-- Upper-triangular reduced linear system `x + y + 4z = 2`, `y + z = 1/3`, `z = 1/2` (`eq-c`). -/
def LinearReducedPred (x y z : ℝ) : Prop :=
  x + y + 4 * z = 2 ∧ y + z = 1 / 3 ∧ z = 1 / 2

@[simp]
theorem linearReducedPred_iff (x y z : ℝ) :
    LinearReducedPred x y z ↔ x + y + 4 * z = 2 ∧ y + z = 1 / 3 ∧ z = 1 / 2 := by
  rw [LinearReducedPred]

/-- Three-variable nonlinear system solved by variable elimination (`eq-d`). -/
def ThreeVarElimPred (x y z : ℝ) : Prop :=
  z + x * y + z ^ 2 = 3 ∧ y ^ 2 - x * z + z ^ 2 = 1 ∧ x * y + z = 2

@[simp]
theorem threeVarElimPred_iff (x y z : ℝ) :
    ThreeVarElimPred x y z ↔
      z + x * y + z ^ 2 = 3 ∧ y ^ 2 - x * z + z ^ 2 = 1 ∧ x * y + z = 2 := by
  rw [ThreeVarElimPred]

/-- Symmetric two-variable polynomial system `x^2 - xy + y^2 = 4`, `x^2 y + x y^2 = 16` (`eq-e`). -/
def SymmetricChangePred (x y : ℝ) : Prop :=
  x ^ 2 - x * y + y ^ 2 = 4 ∧ x ^ 2 * y + x * y ^ 2 = 16

@[simp]
theorem symmetricChangePred_iff (x y : ℝ) :
    SymmetricChangePred x y ↔ x ^ 2 - x * y + y ^ 2 = 4 ∧ x ^ 2 * y + x * y ^ 2 = 16 := by
  rw [SymmetricChangePred]

/-- Transformed system `u^2 - 3v = 4`, `uv = 16` in `u = x + y` and `v = xy`. -/
def SymmetricReducedPred (u v : ℝ) : Prop :=
  u ^ 2 - 3 * v = 4 ∧ u * v = 16

@[simp]
theorem symmetricReducedPred_iff (u v : ℝ) :
    SymmetricReducedPred u v ↔ u ^ 2 - 3 * v = 4 ∧ u * v = 16 := by
  rw [SymmetricReducedPred]

/-- SMT No. 8, First Problem: `xy = 10,0` (`600`) and `y + (3/4)y = x + 5` (`equ-8-a`). -/
def Smt8FirstPred (x y : ℝ) : Prop :=
  x * y = 600 ∧ y + (3 / 4 : ℝ) * y = x + 5

@[simp]
theorem smt8FirstPred_iff (x y : ℝ) :
    Smt8FirstPred x y ↔ x * y = 600 ∧ y + (3 / 4 : ℝ) * y = x + 5 := by
  rw [Smt8FirstPred]

/-- Auxiliary system in SMT No. 8, First Problem under `y = 4z`: `4xz = 600` and `7z = x + 5`
(`equ-8-b`). -/
def Smt8FirstAuxPred (x z : ℝ) : Prop :=
  4 * x * z = 600 ∧ 7 * z = x + 5

@[simp]
theorem smt8FirstAuxPred_iff (x z : ℝ) :
    Smt8FirstAuxPred x z ↔ 4 * x * z = 600 ∧ 7 * z = x + 5 := by
  rw [Smt8FirstAuxPred]

/-- SMT No. 8, Second Problem: `xy = 10,0` (`600`) and `y + (1/4)y + 5 = x` (`equ-8-d`). -/
def Smt8SecondPred (x y : ℝ) : Prop :=
  x * y = 600 ∧ y + (1 / 4 : ℝ) * y + 5 = x

@[simp]
theorem smt8SecondPred_iff (x y : ℝ) :
    Smt8SecondPred x y ↔ x * y = 600 ∧ y + (1 / 4 : ℝ) * y + 5 = x := by
  rw [Smt8SecondPred]

/-- SMT No. 11, First Problem: `x(x + y) - 2,0 = x^2` (`120`, `equ-SMT11-a`). -/
def Smt11FirstPred (x y : ℝ) : Prop :=
  x * (x + y) - 120 = x ^ 2

@[simp]
theorem smt11FirstPred_iff (x y : ℝ) :
    Smt11FirstPred x y ↔ x * (x + y) - 120 = x ^ 2 := by
  rw [Smt11FirstPred]

/-- SMT No. 11, Second Problem: `(0;20)xy + x + (0;30)y = 0;46,40` (`7/9`) and
`(0;20)x + y = 0;35` (`7/12`, `equ-SMT11-b`). -/
def Smt11SecondPred (x y : ℝ) : Prop :=
  (1 / 3 : ℝ) * (x * y) + x + (1 / 2 : ℝ) * y = 7 / 9 ∧ (1 / 3 : ℝ) * x + y = 7 / 12

@[simp]
theorem smt11SecondPred_iff (x y : ℝ) :
    Smt11SecondPred x y ↔
      (1 / 3 : ℝ) * (x * y) + x + (1 / 2 : ℝ) * y = 7 / 9 ∧ (1 / 3 : ℝ) * x + y = 7 / 12 := by
  rw [Smt11SecondPred]

/-- SMT No. 17: `xy + (x - y)^2 = 0;20` (`1/3`) and `(1/4)x + (1/4)y = 0;15` (`1/4`,
`equ-SMT17-a`). -/
def Smt17Pred (x y : ℝ) : Prop :=
  x * y + (x - y) ^ 2 = 1 / 3 ∧ (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * y = 1 / 4

@[simp]
theorem smt17Pred_iff (x y : ℝ) :
    Smt17Pred x y ↔
      x * y + (x - y) ^ 2 = 1 / 3 ∧ (1 / 4 : ℝ) * x + (1 / 4 : ℝ) * y = 1 / 4 := by
  rw [Smt17Pred]

/-- SMT No. 19 (Reverse): `xy = 20,0` (`1200`) and
`x^3 * sqrt(x^2 + y^2) = 14,48,53,20` (`3200000`, `equ-SMT19-d`). -/
def Smt19Pred (x y : ℝ) : Prop :=
  x * y = 1200 ∧ x ^ 3 * Real.sqrt (x ^ 2 + y ^ 2) = 3200000

@[simp]
theorem smt19Pred_iff (x y : ℝ) :
    Smt19Pred x y ↔
      x * y = 1200 ∧ x ^ 3 * Real.sqrt (x ^ 2 + y ^ 2) = 3200000 := by
  rw [Smt19Pred]

end Papers.arxiv_2310_06994
