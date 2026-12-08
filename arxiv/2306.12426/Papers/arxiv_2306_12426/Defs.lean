module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zelent, "On Traczyk's BCK-sequences",
   arXiv:2306.12426, https://arxiv.org/abs/2306.12426, DOI:
   https://doi.org/10.2478/aupcsm-2022-0004. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12426.Prerequisites.Logic.QuantumAlgebra.SubtractiveBCKSequences

/-!
# Core Definitions and Carrier Constructions for `arXiv:2306.12426`

Carriers, multiplication operations, and predicates for Denis Zelent,
*On Traczyk's BCK-sequences* (`arXiv:2306.12426`): `Table1Carrier`, `Table2Carrier`,
`HasAtMostOneIncompPair`, `linearMulNat`, `LinearBCK`, `literalExtMul`, `extMulNat`, and `ExtBCK`.
-/

public section

namespace Papers.arxiv_2306_12426

open SubtractiveBCKAlgebra

/-! ### Tables 1 and 2: Six-Element Counterexample Algebras -/

/-- First explicit $6 \times 6$ multiplication operation on `Fin 6` (Table 1 of `main.tex`). -/
@[expose]
def table1Mul (x y : Fin 6) : Fin 6 :=
  match x.1, y.1 with
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ => 0
  | 2, 0 => 2
  | 2, 1 => 1
  | 2, _ => 0
  | 3, 0 => 3
  | 3, 1 => 1
  | 3, 2 => 1
  | 3, _ => 0
  | 4, 0 => 4
  | 4, 1 => 2
  | 4, 2 => 1
  | 4, 3 => 1
  | 4, 4 => 0
  | 4, _ => 1
  | 5, 0 => 5
  | 5, 1 => 3
  | 5, 2 => 2
  | 5, 3 => 1
  | 5, 4 => 1
  | 5, _ => 0
  | _, _ => 0

/-- Second explicit $6 \times 6$ multiplication operation on `Fin 6` (Table 2 of `main.tex`). -/
@[expose]
def table2Mul (x y : Fin 6) : Fin 6 :=
  match x.1, y.1 with
  | 0, _ => 0
  | 1, 0 => 1
  | 1, _ => 0
  | 2, 0 => 2
  | 2, 1 => 2
  | 2, _ => 0
  | 3, 0 => 3
  | 3, 1 => 2
  | 3, 2 => 1
  | 3, 3 => 0
  | 3, 4 => 1
  | 3, _ => 1
  | 4, 0 => 4
  | 4, 1 => 4
  | 4, 2 => 4
  | 4, 3 => 4
  | 4, _ => 0
  | 5, 0 => 5
  | 5, 1 => 4
  | 5, 2 => 4
  | 5, 3 => 4
  | 5, 4 => 1
  | 5, _ => 0
  | _, _ => 0

/-- Carrier of the first $6$-element subtractive BCK-algebra (Table 1). -/
@[ext] structure Table1Carrier where
  /-- Underlying index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

/-- Carrier of the second $6$-element subtractive BCK-algebra (Table 2). -/
@[ext] structure Table2Carrier where
  /-- Underlying index in `Fin 6`. -/
  val : Fin 6
  deriving DecidableEq

namespace Table1Carrier

/-- Equivalence between `Table1Carrier` and `Fin 6`. -/
@[expose]
def equivFin : Table1Carrier ≃ Fin 6 where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype Table1Carrier := Fintype.ofEquiv (Fin 6) equivFin.symm

@[simp] theorem card : Fintype.card Table1Carrier = 6 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

instance instZero : Zero Table1Carrier := ⟨⟨0⟩⟩

instance instLE : LE Table1Carrier := ⟨fun x y ↦ table1Mul x.val y.val = 0⟩

/-- `SubtractiveBCKAlgebra` instance on `Table1Carrier` induced by `table1Mul`. -/
instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra Table1Carrier :=
  ofImaiIseki (fun x y ↦ ⟨table1Mul x.val y.val⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ _ ↦ ⟨fun h ↦ Table1Carrier.ext h, fun h ↦ congrArg val h⟩)

@[simp, grind =] theorem zero_val : (0 : Table1Carrier).val = 0 := rfl

@[simp, grind =] theorem bckSub_val (x y : Table1Carrier) :
    (bckSub x y).val = table1Mul x.val y.val := rfl

@[simp] theorem le_iff (x y : Table1Carrier) : x ≤ y ↔ table1Mul x.val y.val = 0 := Iff.rfl

end Table1Carrier

namespace Table2Carrier

/-- Equivalence between `Table2Carrier` and `Fin 6`. -/
@[expose]
def equivFin : Table2Carrier ≃ Fin 6 where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype : Fintype Table2Carrier := Fintype.ofEquiv (Fin 6) equivFin.symm

@[simp] theorem card : Fintype.card Table2Carrier = 6 := by
  rw [Fintype.card_congr equivFin, Fintype.card_fin]

instance instZero : Zero Table2Carrier := ⟨⟨0⟩⟩

instance instLE : LE Table2Carrier := ⟨fun x y ↦ table2Mul x.val y.val = 0⟩

/-- `SubtractiveBCKAlgebra` instance on `Table2Carrier` induced by `table2Mul`. -/
instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra Table2Carrier :=
  ofImaiIseki (fun x y ↦ ⟨table2Mul x.val y.val⟩)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun _ _ ↦ ⟨fun h ↦ Table2Carrier.ext h, fun h ↦ congrArg val h⟩)

@[simp, grind =] theorem zero_val : (0 : Table2Carrier).val = 0 := rfl

@[simp, grind =] theorem bckSub_val (x y : Table2Carrier) :
    (bckSub x y).val = table2Mul x.val y.val := rfl

@[simp] theorem le_iff (x y : Table2Carrier) : x ≤ y ↔ table2Mul x.val y.val = 0 := Iff.rfl

end Table2Carrier

/-- Order-theoretic isomorphism invariant: a subtractive BCK-algebra has at most one unordered pair
of incomparable elements under its induced order `≤`. -/
@[expose]
def HasAtMostOneIncompPair (X : Type*) [SubtractiveBCKAlgebra X] : Prop :=
  ∀ a b c d : X,
    (¬ (a ≤ b) ∧ ¬ (b ≤ a)) →
    (¬ (c ≤ d) ∧ ¬ (d ≤ c)) →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem hasAtMostOneIncompPair_def (X : Type*) [SubtractiveBCKAlgebra X] :
    HasAtMostOneIncompPair X ↔
      ∀ a b c d : X,
        (¬ (a ≤ b) ∧ ¬ (b ≤ a)) →
        (¬ (c ≤ d) ∧ ¬ (d ≤ c)) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := Iff.rfl

/-! ### Lemma 1 and Lemma 2 Carriers ($X_n$ and $X'_n$) -/

/-- Piecewise binary operation on $\mathbb{N}$ for Lemma 1. -/
@[expose]
def linearMulNat (x y : ℕ) : ℕ :=
  if x ≤ y then 0
  else if y = 0 then x
  else if x = y + 1 then 1
  else x - y - 1

theorem linearMulNat_def (x y : ℕ) :
    linearMulNat x y =
      if x ≤ y then 0 else if y = 0 then x else if x = y + 1 then 1 else x - y - 1 := rfl

/-- Carrier of the linearly ordered BCK-algebra $X_n = \{0, 1, \dots, n - 1\}$ (Lemma 1). -/
@[ext] structure LinearBCK (n : ℕ) where
  /-- Underlying element of `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- Literal piecewise operation on $\{0, \dots, n\}$ printed in Lemma 2 (`\label{BCK-Vn}`,
`main.tex:268`), where $n \cdot y = n - y - 1$ is applied for all $1 \le y < n$. -/
@[expose]
def literalExtMul (n x y : ℕ) : ℕ :=
  if x < n ∧ y < n then linearMulNat x y
  else if x = n ∧ y = 0 then n
  else if x = n ∧ 0 < y ∧ y < n then n - y - 1
  else if y = n ∧ x ≠ n - 1 then 0
  else if x = n - 1 ∧ y = n then 1
  else 0

theorem literalExtMul_def (n x y : ℕ) :
    literalExtMul n x y =
      if x < n ∧ y < n then linearMulNat x y
      else if x = n ∧ y = 0 then n
      else if x = n ∧ 0 < y ∧ y < n then n - y - 1
      else if y = n ∧ x ≠ n - 1 then 0
      else if x = n - 1 ∧ y = n then 1
      else 0 := rfl

/-- Repaired binary operation on $\{0, 1, \dots, n\}$ extending `linearMulNat` by setting
$n \cdot (n - 1) = 1$ (matching Tables 3–4 and the Hasse diagram of Lemma 2). -/
@[expose]
def extMulNat (n x y : ℕ) : ℕ :=
  if x < n ∧ y < n then linearMulNat x y
  else if x = n ∧ y = 0 then n
  else if x = n ∧ y = n - 1 then 1
  else if x = n ∧ 0 < y ∧ y < n - 1 then n - y - 1
  else if y = n ∧ x = n - 1 then 1
  else 0

theorem extMulNat_def (n x y : ℕ) :
    extMulNat n x y =
      if x < n ∧ y < n then linearMulNat x y
      else if x = n ∧ y = 0 then n
      else if x = n ∧ y = n - 1 then 1
      else if x = n ∧ 0 < y ∧ y < n - 1 then n - y - 1
      else if y = n ∧ x = n - 1 then 1
      else 0 := rfl

/-- Carrier of the $(n + 1)$-element BCK-algebra extension $X'_n = \{0, 1, \dots, n\}$ equipped
with `extMulNat` (repaired Lemma 2). -/
@[ext] structure ExtBCK (n : ℕ) where
  /-- Underlying element of `Fin (n + 1)`. -/
  val : Fin (n + 1)
  deriving DecidableEq

end Papers.arxiv_2306_12426
