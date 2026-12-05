module

public import PaperLib.Logic.Intuitionistic.Modal.Basic
public import Papers.arxiv_2306_15202.GridOrder

import Mathlib.Tactic.Ring

/-!
# Formula Hierarchy, Binary Length Bounds, and Single-Variable Reduction Map

Formalization of the one-variable positive formula hierarchy $G_1, G_2, G_3$ and
$A_i^k, B_i^k$, the base symbol length $l_0$, the recursive length bound
$|A_i^k|, |B_i^k| < l_0 \cdot 5^k$, the level selector $k_\varphi$, the variable-rank encoding
and substitution $\varphi^\ast$, and the quadratic symbol-length bound for $\varphi^\ast$ from
Mikhail Rybakov and Dmitry Shkatov, *On algorithmic expressivity of finite-variable fragments of
intuitionistic modal logics* (`main.tex`, lines 292–721,
`arXiv:2306.15202v1`, CC0 1.0).

## Main declarations

- **Base one-variable formulas (`g1`–`g3`, levels `0` and `1`)**:
  - `g1`, `g2`, `g3`, `a0One`, `a0Two`, `b0One`, `b0Two`,
    `a1One`, `a1Two`, `a1Three`, `b1One`, `b1Two`, `b1Three`.
- **Recursive formula hierarchy (`levelFormulaPair`, `formulaA`, `formulaB`)**:
  - `levelFormulaPair`, `formulaA`, `formulaB`, `formulaA_add_two`, `formulaB_add_two`,
    `formulaA_gridEncode`, `formulaB_gridEncode`,
    `isPositive_formulaA`, `isPositive_formulaB`, `vars_formulaA_subset`, `vars_formulaB_subset`.
- **Base length `l0`, threshold `k0`, and level length bound (`lem:inequ-1`)**:
  - `l0`, `l0_eq`, `l0_pos`, `k0`, `k0_eq`, `formulaA_symbolLength_lt`, `formulaB_symbolLength_lt`.
- **Level selection, variable ranking, and single-variable translation (`starFormula`)**:
  - `minLevel`, `minLevel_spec`, `minLevel_least`, `targetLevel`,
    `varRank`, `varRank_pos`, `varRank_le_symbolLength`, `varRank_lt_levelCount_targetLevel`,
    `varRank_injOn`, `starSubst`, `starFormula`, `isPositive_starFormula`,
    `vars_starFormula_subset`, `symbolLength_starFormula_lt_of_le`, `symbolLength_starFormula_lt`.

## Source correspondence

Corresponds to `main.tex` (lines 292–721):
- Base formulas $G_1, G_2, G_3$, $A_1^0, A_2^0, B_1^0, B_2^0$, and
  $A_1^1, A_2^1, A_3^1, B_1^1, B_2^1, B_3^1$ (`lines 292–318`): `g1`–`b1Three`.
- Recursive formulas $A_{g(i,j)}^{k+1}$ and $B_{g(i,j)}^{k+1}$ (`lines 636–650`):
  `levelFormulaPair`, `formulaA`, `formulaB`, `formulaA_gridEncode`, `formulaB_gridEncode`.
- Base length $l_0$ (`lines 652–657`): `l0`, `l0_eq`, `l0_pos`, `k0`.
- Minimal level $k_\varphi$, variable indexing, and translation $\varphi^\ast$ (`lines 665–680`):
  `minLevel`, `targetLevel`, `varRank`, `starSubst`, `starFormula`,
  `varRank_lt_levelCount_targetLevel`, `isPositive_starFormula`, `vars_starFormula_subset`.
- Exponential level length bound (`\label{lem:inequ-1}`, `lines 687–695`):
  `formulaA_symbolLength_lt`, `formulaB_symbolLength_lt`.
- Quadratic symbol-length bound (`\label{lem:main-lemma-2}`, `lines 698–721`):
  `symbolLength_starFormula_lt_of_le`, `symbolLength_starFormula_lt`.

## Formalization Notes

- In the proof of `\label{lem:main-lemma-2}` (`main.tex`,
  lines 706–711), the intermediate inequalities $l_0 \cdot 5^{k_\varphi - 1} \leqslant |\varphi|$
  and $l_0 \cdot 5^{k_\varphi + k_0} \leqslant 5^{k_0 + 1}|\varphi|$ implicitly assume
  $k_\varphi \geqslant 1$. When $|\varphi| < l_0$, one has $k_\varphi = 0$, and whenever
  $5|\varphi| < l_0$ (for example $\varphi = p_0$, where $|\varphi| = 2$ and $l_0 = 122$),
  $l_0 \cdot 5^{k_0} > 5^{k_0 + 1}|\varphi|$. Under the hypothesis $l_0 \leqslant |\varphi|$,
  `symbolLength_starFormula_lt_of_le` proves the exact bound
  $|\varphi^\ast| < 2 \cdot 5^{k_0 + 1}|\varphi|^2$; unconditionally for every $\varphi$,
  `symbolLength_starFormula_lt` establishes $|\varphi^\ast| < 2 l_0 \cdot 5^{k_0 + 1}|\varphi|^2$,
  which likewise witnesses polynomial-size growth.
-/

@[expose] public section

namespace Papers.arxiv_2306_15202

open PaperLib.IntuitionisticModal

/-! ### Base formulas $G_1, G_2, G_3$ and levels $0$ and $1$ -/

/-- Base formula $G_1 = \Diamond p_0$. -/
def g1 : IntModalFormula ℕ := IntModalFormula.dia (.var 0)

/-- Base formula $G_2 = \Diamond p_0 \to p_0$. -/
def g2 : IntModalFormula ℕ := (IntModalFormula.dia (.var 0)).imp (.var 0)

/-- Base formula $G_3 = p_0 \to \Box p_0$. -/
def g3 : IntModalFormula ℕ := (IntModalFormula.var 0).imp (.box (.var 0))

/-- Level-$0$ formula $A_1^0 = G_2 \to G_1 \vee G_3$. -/
def a0One : IntModalFormula ℕ := g2.imp (g1.or g3)

/-- Level-$0$ formula $A_2^0 = G_3 \to G_1 \vee G_2$. -/
def a0Two : IntModalFormula ℕ := g3.imp (g1.or g2)

/-- Level-$0$ formula $B_1^0 = G_1 \to G_2 \vee G_3$. -/
def b0One : IntModalFormula ℕ := g1.imp (g2.or g3)

/-- Level-$0$ formula
$B_2^0 = ((A_1^0 \wedge A_2^0) \wedge B_1^0) \to ((G_1 \vee G_2) \vee G_3)$. -/
def b0Two : IntModalFormula ℕ := ((a0One.and a0Two).and b0One).imp ((g1.or g2).or g3)

/-- Level-$1$ formula $A_1^1 = (A_1^0 \wedge A_2^0) \to (B_1^0 \vee B_2^0)$. -/
def a1One : IntModalFormula ℕ := (a0One.and a0Two).imp (b0One.or b0Two)

/-- Level-$1$ formula $A_2^1 = (A_1^0 \wedge B_1^0) \to (A_2^0 \vee B_2^0)$. -/
def a1Two : IntModalFormula ℕ := (a0One.and b0One).imp (a0Two.or b0Two)

/-- Level-$1$ formula $A_3^1 = (A_1^0 \wedge B_2^0) \to (A_2^0 \vee B_1^0)$. -/
def a1Three : IntModalFormula ℕ := (a0One.and b0Two).imp (a0Two.or b0One)

/-- Level-$1$ formula $B_1^1 = (A_2^0 \wedge B_1^0) \to (A_1^0 \vee B_2^0)$. -/
def b1One : IntModalFormula ℕ := (a0Two.and b0One).imp (a0One.or b0Two)

/-- Level-$1$ formula $B_2^1 = (A_2^0 \wedge B_2^0) \to (A_1^0 \vee B_1^0)$. -/
def b1Two : IntModalFormula ℕ := (a0Two.and b0Two).imp (a0One.or b0One)

/-- Level-$1$ formula $B_3^1 = (B_1^0 \wedge B_2^0) \to (A_1^0 \vee A_2^0)$. -/
def b1Three : IntModalFormula ℕ := (b0One.and b0Two).imp (a0One.or a0Two)

/-- Definitional unfolding lemma for `g1`. -/
theorem g1_def : g1 = IntModalFormula.dia (.var 0) := rfl

/-- Definitional unfolding lemma for `g2`. -/
theorem g2_def : g2 = (IntModalFormula.dia (.var 0)).imp (.var 0) := rfl

/-- Definitional unfolding lemma for `g3`. -/
theorem g3_def : g3 = (IntModalFormula.var 0).imp (.box (.var 0)) := rfl

/-- Definitional unfolding lemma for `a0One`. -/
theorem a0One_def : a0One = g2.imp (g1.or g3) := rfl

/-- Definitional unfolding lemma for `a0Two`. -/
theorem a0Two_def : a0Two = g3.imp (g1.or g2) := rfl

/-- Definitional unfolding lemma for `b0One`. -/
theorem b0One_def : b0One = g1.imp (g2.or g3) := rfl

/-- Definitional unfolding lemma for `b0Two`. -/
theorem b0Two_def : b0Two = ((a0One.and a0Two).and b0One).imp ((g1.or g2).or g3) := rfl

/-- Definitional unfolding lemma for `a1One`. -/
theorem a1One_def : a1One = (a0One.and a0Two).imp (b0One.or b0Two) := rfl

/-- Definitional unfolding lemma for `a1Two`. -/
theorem a1Two_def : a1Two = (a0One.and b0One).imp (a0Two.or b0Two) := rfl

/-- Definitional unfolding lemma for `a1Three`. -/
theorem a1Three_def : a1Three = (a0One.and b0Two).imp (a0Two.or b0One) := rfl

/-- Definitional unfolding lemma for `b1One`. -/
theorem b1One_def : b1One = (a0Two.and b0One).imp (a0One.or b0Two) := rfl

/-- Definitional unfolding lemma for `b1Two`. -/
theorem b1Two_def : b1Two = (a0Two.and b0Two).imp (a0One.or b0One) := rfl

/-- Definitional unfolding lemma for `b1Three`. -/
theorem b1Three_def : b1Three = (b0One.and b0Two).imp (a0One.or a0Two) := rfl

private theorem base_pos_vars :
    (g1.IsPositive ∧ g1.vars ⊆ {0}) ∧
    (g2.IsPositive ∧ g2.vars ⊆ {0}) ∧
    (g3.IsPositive ∧ g3.vars ⊆ {0}) ∧
    (a0One.IsPositive ∧ a0One.vars ⊆ {0}) ∧
    (a0Two.IsPositive ∧ a0Two.vars ⊆ {0}) ∧
    (b0One.IsPositive ∧ b0One.vars ⊆ {0}) ∧
    (b0Two.IsPositive ∧ b0Two.vars ⊆ {0}) ∧
    (a1One.IsPositive ∧ a1One.vars ⊆ {0}) ∧
    (a1Two.IsPositive ∧ a1Two.vars ⊆ {0}) ∧
    (a1Three.IsPositive ∧ a1Three.vars ⊆ {0}) ∧
    (b1One.IsPositive ∧ b1One.vars ⊆ {0}) ∧
    (b1Two.IsPositive ∧ b1Two.vars ⊆ {0}) ∧
    (b1Three.IsPositive ∧ b1Three.vars ⊆ {0}) := by
  simp [g1, g2, g3, a0One, a0Two, b0One, b0Two, a1One, a1Two, a1Three, b1One, b1Two, b1Three]

/-- Positivity of `g1`. -/
theorem isPositive_g1 : g1.IsPositive := base_pos_vars.1.1

/-- Positivity of `g2`. -/
theorem isPositive_g2 : g2.IsPositive := base_pos_vars.2.1.1

/-- Positivity of `g3`. -/
theorem isPositive_g3 : g3.IsPositive := base_pos_vars.2.2.1.1

/-- Positivity of `a0One`. -/
theorem isPositive_a0One : a0One.IsPositive := base_pos_vars.2.2.2.1.1

/-- Positivity of `a0Two`. -/
theorem isPositive_a0Two : a0Two.IsPositive := base_pos_vars.2.2.2.2.1.1

/-- Positivity of `b0One`. -/
theorem isPositive_b0One : b0One.IsPositive := base_pos_vars.2.2.2.2.2.1.1

/-- Positivity of `b0Two`. -/
theorem isPositive_b0Two : b0Two.IsPositive := base_pos_vars.2.2.2.2.2.2.1.1

/-- Positivity of `a1One`. -/
theorem isPositive_a1One : a1One.IsPositive := base_pos_vars.2.2.2.2.2.2.2.1.1

/-- Positivity of `a1Two`. -/
theorem isPositive_a1Two : a1Two.IsPositive := base_pos_vars.2.2.2.2.2.2.2.2.1.1

/-- Positivity of `a1Three`. -/
theorem isPositive_a1Three : a1Three.IsPositive := base_pos_vars.2.2.2.2.2.2.2.2.2.1.1

/-- Positivity of `b1One`. -/
theorem isPositive_b1One : b1One.IsPositive := base_pos_vars.2.2.2.2.2.2.2.2.2.2.1.1

/-- Positivity of `b1Two`. -/
theorem isPositive_b1Two : b1Two.IsPositive := base_pos_vars.2.2.2.2.2.2.2.2.2.2.2.1.1

/-- Positivity of `b1Three`. -/
theorem isPositive_b1Three : b1Three.IsPositive := base_pos_vars.2.2.2.2.2.2.2.2.2.2.2.2.1

private theorem symbolLength_var_zero : (IntModalFormula.var 0).symbolLength = 2 :=
  rfl

/-- Binary symbol length of `g1`. -/
theorem symbolLength_g1 : g1.symbolLength = 3 := by
  rw [g1_def, IntModalFormula.symbolLength_dia, symbolLength_var_zero]

/-- Binary symbol length of `g2`. -/
theorem symbolLength_g2 : g2.symbolLength = 6 := by
  rw [g2_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_dia,
    symbolLength_var_zero]

/-- Binary symbol length of `g3`. -/
theorem symbolLength_g3 : g3.symbolLength = 6 := by
  rw [g3_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_box,
    symbolLength_var_zero]

/-- Binary symbol length of `a0One`. -/
theorem symbolLength_a0One : a0One.symbolLength = 17 := by
  rw [a0One_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_or,
    symbolLength_g2, symbolLength_g1, symbolLength_g3]

/-- Binary symbol length of `a0Two`. -/
theorem symbolLength_a0Two : a0Two.symbolLength = 17 := by
  rw [a0Two_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_or,
    symbolLength_g3, symbolLength_g1, symbolLength_g2]

/-- Binary symbol length of `b0One`. -/
theorem symbolLength_b0One : b0One.symbolLength = 17 := by
  rw [b0One_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_or,
    symbolLength_g1, symbolLength_g2, symbolLength_g3]

/-- Binary symbol length of `b0Two`. -/
theorem symbolLength_b0Two : b0Two.symbolLength = 71 := by
  rw [b0Two_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_and, IntModalFormula.symbolLength_or,
    IntModalFormula.symbolLength_or, symbolLength_a0One, symbolLength_a0Two, symbolLength_b0One,
    symbolLength_g1, symbolLength_g2, symbolLength_g3]

/-- Binary symbol length of `a1One`. -/
theorem symbolLength_a1One : a1One.symbolLength = 125 := by
  rw [a1One_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_a0One, symbolLength_a0Two, symbolLength_b0One,
    symbolLength_b0Two]

/-- Binary symbol length of `a1Two`. -/
theorem symbolLength_a1Two : a1Two.symbolLength = 125 := by
  rw [a1Two_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_a0One, symbolLength_b0One, symbolLength_a0Two,
    symbolLength_b0Two]

/-- Binary symbol length of `a1Three`. -/
theorem symbolLength_a1Three : a1Three.symbolLength = 125 := by
  rw [a1Three_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_a0One, symbolLength_b0Two, symbolLength_a0Two,
    symbolLength_b0One]

/-- Binary symbol length of `b1One`. -/
theorem symbolLength_b1One : b1One.symbolLength = 125 := by
  rw [b1One_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_a0Two, symbolLength_b0One, symbolLength_a0One,
    symbolLength_b0Two]

/-- Binary symbol length of `b1Two`. -/
theorem symbolLength_b1Two : b1Two.symbolLength = 125 := by
  rw [b1Two_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_a0Two, symbolLength_b0Two, symbolLength_a0One,
    symbolLength_b0One]

/-- Binary symbol length of `b1Three`. -/
theorem symbolLength_b1Three : b1Three.symbolLength = 125 := by
  rw [b1Three_def, IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_and,
    IntModalFormula.symbolLength_or, symbolLength_b0One, symbolLength_b0Two, symbolLength_a0One,
    symbolLength_a0Two]

/-! ### Recursive formula hierarchy $A_i^k$ and $B_i^k$ -/

/-- Recursive pair `(A_r^k, B_r^k)` of level-`k`, index-`r` hierarchy formulas over single
propositional variable `0 : ℕ`. Out-of-range indices at levels `0` and `1` default to
`(a0One, b0One)` and `(a1One, b1One)`. -/
def levelFormulaPair : ℕ → ℕ → IntModalFormula ℕ × IntModalFormula ℕ
  | 0, 1 => (a0One, b0One)
  | 0, 2 => (a0Two, b0Two)
  | 0, _ => (a0One, b0One)
  | 1, 1 => (a1One, b1One)
  | 1, 2 => (a1Two, b1Two)
  | 1, 3 => (a1Three, b1Three)
  | 1, _ => (a1One, b1One)
  | k + 2, r =>
    let p := gridDecode r
    let pA1 := (levelFormulaPair (k + 1) 1).1
    let pB1 := (levelFormulaPair (k + 1) 1).2
    let pAi := (levelFormulaPair (k + 1) p.1).1
    let pBj := (levelFormulaPair (k + 1) p.2).2
    (pA1.imp (pB1.or (pAi.or pBj)), pB1.imp (pA1.or (pAi.or pBj)))

/-- Definitional unfolding lemma for `levelFormulaPair`. -/
theorem levelFormulaPair_def (k i : ℕ) :
    levelFormulaPair k i =
      match k with
      | 0 =>
        if i = 1 then (a0One, b0One)
        else if i = 2 then (a0Two, b0Two)
        else (a0One, b0One)
      | 1 =>
        if i = 1 then (a1One, b1One)
        else if i = 2 then (a1Two, b1Two)
        else if i = 3 then (a1Three, b1Three)
        else (a1One, b1One)
      | k' + 2 =>
        let p := gridDecode i
        let pA1 := (levelFormulaPair (k' + 1) 1).1
        let pB1 := (levelFormulaPair (k' + 1) 1).2
        let pAi := (levelFormulaPair (k' + 1) p.1).1
        let pBj := (levelFormulaPair (k' + 1) p.2).2
        (pA1.imp (pB1.or (pAi.or pBj)), pB1.imp (pA1.or (pAi.or pBj))) := by
  cases k with
  | zero => rcases i with _ | _ | _ | _ <;> rfl
  | succ k' =>
    cases k' with
    | zero => rcases i with _ | _ | _ | _ | _ <;> rfl
    | succ k'' => rfl

@[simp, grind =]
theorem levelFormulaPair_zero_one : levelFormulaPair 0 1 = (a0One, b0One) := rfl

@[simp, grind =]
theorem levelFormulaPair_zero_two : levelFormulaPair 0 2 = (a0Two, b0Two) := rfl

@[simp, grind =]
theorem levelFormulaPair_one_one : levelFormulaPair 1 1 = (a1One, b1One) := rfl

@[simp, grind =]
theorem levelFormulaPair_one_two : levelFormulaPair 1 2 = (a1Two, b1Two) := rfl

@[simp, grind =]
theorem levelFormulaPair_one_three : levelFormulaPair 1 3 = (a1Three, b1Three) := rfl

/-- Formula $A_i^k$ at level `k` and index `i`. -/
def formulaA (k i : ℕ) : IntModalFormula ℕ :=
  (levelFormulaPair k i).1

/-- Formula $B_i^k$ at level `k` and index `i`. -/
def formulaB (k i : ℕ) : IntModalFormula ℕ :=
  (levelFormulaPair k i).2

/-- Definitional unfolding lemma for `formulaA`. -/
theorem formulaA_def (k i : ℕ) : formulaA k i = (levelFormulaPair k i).1 := rfl

/-- Definitional unfolding lemma for `formulaB`. -/
theorem formulaB_def (k i : ℕ) : formulaB k i = (levelFormulaPair k i).2 := rfl

/-- Recursive step for `levelFormulaPair` at level `k + 2`. -/
theorem levelFormulaPair_add_two (k r : ℕ) :
    levelFormulaPair (k + 2) r =
      ((formulaA (k + 1) 1).imp
          ((formulaB (k + 1) 1).or
            ((formulaA (k + 1) (gridDecode r).1).or (formulaB (k + 1) (gridDecode r).2))),
        (formulaB (k + 1) 1).imp
          ((formulaA (k + 1) 1).or
            ((formulaA (k + 1) (gridDecode r).1).or (formulaB (k + 1) (gridDecode r).2)))) :=
  rfl

@[simp, grind =]
theorem formulaA_zero_one : formulaA 0 1 = a0One := rfl

@[simp, grind =]
theorem formulaA_zero_two : formulaA 0 2 = a0Two := rfl

@[simp, grind =]
theorem formulaB_zero_one : formulaB 0 1 = b0One := rfl

@[simp, grind =]
theorem formulaB_zero_two : formulaB 0 2 = b0Two := rfl

@[simp, grind =]
theorem formulaA_one_one : formulaA 1 1 = a1One := rfl

@[simp, grind =]
theorem formulaA_one_two : formulaA 1 2 = a1Two := rfl

@[simp, grind =]
theorem formulaA_one_three : formulaA 1 3 = a1Three := rfl

@[simp, grind =]
theorem formulaB_one_one : formulaB 1 1 = b1One := rfl

@[simp, grind =]
theorem formulaB_one_two : formulaB 1 2 = b1Two := rfl

@[simp, grind =]
theorem formulaB_one_three : formulaB 1 3 = b1Three := rfl

/-- Recursive step for `formulaA` at level `k + 2`. -/
theorem formulaA_add_two (k r : ℕ) :
    formulaA (k + 2) r =
      (formulaA (k + 1) 1).imp
        ((formulaB (k + 1) 1).or
          ((formulaA (k + 1) (gridDecode r).1).or (formulaB (k + 1) (gridDecode r).2))) :=
  rfl

/-- Recursive step for `formulaB` at level `k + 2`. -/
theorem formulaB_add_two (k r : ℕ) :
    formulaB (k + 2) r =
      (formulaB (k + 1) 1).imp
        ((formulaA (k + 1) 1).or
          ((formulaA (k + 1) (gridDecode r).1).or (formulaB (k + 1) (gridDecode r).2))) :=
  rfl

/-- Explicit expansion of $A_{g(i,j)}^{k+1}$ for $k \ge 1$ and $i, j \ge 2$. -/
theorem formulaA_gridEncode {k i j : ℕ} (hk : 1 ≤ k) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    formulaA (k + 1) (gridEncode i j) =
      (formulaA k 1).imp ((formulaB k 1).or ((formulaA k i).or (formulaB k j))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [formulaA_add_two, gridDecode_gridEncode hi hj]

/-- Explicit expansion of $B_{g(i,j)}^{k+1}$ for $k \ge 1$ and $i, j \ge 2$. -/
theorem formulaB_gridEncode {k i j : ℕ} (hk : 1 ≤ k) (hi : 2 ≤ i) (hj : 2 ≤ j) :
    formulaB (k + 1) (gridEncode i j) =
      (formulaB k 1).imp ((formulaA k 1).or ((formulaA k i).or (formulaB k j))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [formulaB_add_two, gridDecode_gridEncode hi hj]

private theorem levelFormulaPair_pos_vars :
    ∀ k i : ℕ,
      ((levelFormulaPair k i).1.IsPositive ∧ (levelFormulaPair k i).1.vars ⊆ {0}) ∧
        ((levelFormulaPair k i).2.IsPositive ∧ (levelFormulaPair k i).2.vars ⊆ {0})
  | 0, 1 => ⟨base_pos_vars.2.2.2.1, base_pos_vars.2.2.2.2.2.1⟩
  | 0, 2 => ⟨base_pos_vars.2.2.2.2.1, base_pos_vars.2.2.2.2.2.2.1⟩
  | 0, 0 | 0, _ + 3 => ⟨base_pos_vars.2.2.2.1, base_pos_vars.2.2.2.2.2.1⟩
  | 1, 1 => ⟨base_pos_vars.2.2.2.2.2.2.2.1, base_pos_vars.2.2.2.2.2.2.2.2.2.2.1⟩
  | 1, 2 => ⟨base_pos_vars.2.2.2.2.2.2.2.2.1, base_pos_vars.2.2.2.2.2.2.2.2.2.2.2.1⟩
  | 1, 3 => ⟨base_pos_vars.2.2.2.2.2.2.2.2.2.1, base_pos_vars.2.2.2.2.2.2.2.2.2.2.2.2⟩
  | 1, 0 | 1, _ + 4 => ⟨base_pos_vars.2.2.2.2.2.2.2.1, base_pos_vars.2.2.2.2.2.2.2.2.2.2.1⟩
  | k + 2, r => by
    have h1 := levelFormulaPair_pos_vars (k + 1) 1
    have hAi := levelFormulaPair_pos_vars (k + 1) (gridDecode r).1
    have hBj := levelFormulaPair_pos_vars (k + 1) (gridDecode r).2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [levelFormulaPair, IntModalFormula.isPositive_imp, IntModalFormula.isPositive_or]
      exact ⟨h1.1.1, h1.2.1, hAi.1.1, hBj.2.1⟩
    · simp only [levelFormulaPair, IntModalFormula.vars_imp, IntModalFormula.vars_or]
      exact Finset.union_subset h1.1.2
        (Finset.union_subset h1.2.2 (Finset.union_subset hAi.1.2 hBj.2.2))
    · simp only [levelFormulaPair, IntModalFormula.isPositive_imp, IntModalFormula.isPositive_or]
      exact ⟨h1.2.1, h1.1.1, hAi.1.1, hBj.2.1⟩
    · simp only [levelFormulaPair, IntModalFormula.vars_imp, IntModalFormula.vars_or]
      exact Finset.union_subset h1.2.2
        (Finset.union_subset h1.1.2 (Finset.union_subset hAi.1.2 hBj.2.2))

/-- Every hierarchy formula `formulaA k i` is positive. -/
theorem isPositive_formulaA (k i : ℕ) : (formulaA k i).IsPositive :=
  (levelFormulaPair_pos_vars k i).1.1

/-- Every hierarchy formula `formulaB k i` is positive. -/
theorem isPositive_formulaB (k i : ℕ) : (formulaB k i).IsPositive :=
  (levelFormulaPair_pos_vars k i).2.1

/-- Every hierarchy formula `formulaA k i` uses at most the propositional variable `0`. -/
theorem vars_formulaA_subset (k i : ℕ) : (formulaA k i).vars ⊆ {0} :=
  (levelFormulaPair_pos_vars k i).1.2

/-- Every hierarchy formula `formulaB k i` uses at most the propositional variable `0`. -/
theorem vars_formulaB_subset (k i : ℕ) : (formulaB k i).vars ⊆ {0} :=
  (levelFormulaPair_pos_vars k i).2.2

/-- Every hierarchy formula `formulaA k i` has `varSet ⊆ {0}`. -/
theorem varSet_formulaA_subset (k i : ℕ) : (formulaA k i).varSet ⊆ {0} := by
  rw [← IntModalFormula.coe_vars]
  simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr (vars_formulaA_subset k i)

/-- Every hierarchy formula `formulaB k i` has `varSet ⊆ {0}`. -/
theorem varSet_formulaB_subset (k i : ℕ) : (formulaB k i).varSet ⊆ {0} := by
  rw [← IntModalFormula.coe_vars]
  simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr (vars_formulaB_subset k i)

/-! ### Base length $l_0$, threshold $k_0$, and level length bound -/

/-- Sum of binary symbol lengths of the level-$0$ formulas:
`l0 = |A_1^0| + |B_1^0| + |A_2^0| + |B_2^0|`. -/
def l0 : ℕ :=
  a0One.symbolLength + b0One.symbolLength + a0Two.symbolLength + b0Two.symbolLength

/-- Definitional unfolding lemma for `l0`. -/
theorem l0_def :
    l0 = a0One.symbolLength + b0One.symbolLength + a0Two.symbolLength + b0Two.symbolLength :=
  rfl

/-- Concrete evaluation `l0 = 122`. -/
theorem l0_eq : l0 = 122 := by
  rw [l0_def, symbolLength_a0One, symbolLength_b0One, symbolLength_a0Two, symbolLength_b0Two]

/-- Strict positivity of `l0`. -/
theorem l0_pos : 0 < l0 := by
  rw [l0_eq]
  decide

/-- Explicit threshold level $k_0 = \mathrm{thresholdLevel}(l_0)$ such that
$n_k > l_0 \cdot 5^k$ for all $k \ge k_0$. -/
def k0 : ℕ := thresholdLevel l0

/-- Definitional unfolding lemma for `k0`. -/
theorem k0_def : k0 = thresholdLevel l0 := rfl

/-- Concrete evaluation `k0 = 8`. -/
theorem k0_eq : k0 = 8 := by
  rw [k0_def, thresholdLevel_def, l0_eq]
  rw [Nat.log_eq_of_pow_le_of_lt_pow (by decide : 5 ^ 2 ≤ 122) (by decide : 122 < 5 ^ (2 + 1))]

/-- Exponential domination from `k0`: `l0 * 5 ^ k < levelCount k` for every `k ≥ k0`. -/
theorem l0_mul_five_pow_lt_levelCount {k : ℕ} (hk : k0 ≤ k) :
    l0 * 5 ^ k < levelCount k :=
  thresholdLevel_spec l0 k hk

private theorem levelFormulaPair_symbolLength_lt :
    ∀ (k i : ℕ), 1 ≤ i → i ≤ levelCount k →
      (levelFormulaPair k i).1.symbolLength < l0 * 5 ^ k ∧
        (levelFormulaPair k i).2.symbolLength < l0 * 5 ^ k
  | 0, i, hi, hle => by
    have h0 : levelCount 0 = 2 := levelCount_zero
    have hcases : i = 1 ∨ i = 2 := by omega
    rcases hcases with rfl | rfl
    · simp only [levelFormulaPair, symbolLength_a0One, symbolLength_b0One, l0_eq]
      decide
    · simp only [levelFormulaPair, symbolLength_a0Two, symbolLength_b0Two, l0_eq]
      decide
  | 1, i, hi, hle => by
    have h1 : levelCount 1 = 3 := levelCount_one
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · simp only [levelFormulaPair, symbolLength_a1One, symbolLength_b1One, l0_eq]
      decide
    · simp only [levelFormulaPair, symbolLength_a1Two, symbolLength_b1Two, l0_eq]
      decide
    · simp only [levelFormulaPair, symbolLength_a1Three, symbolLength_b1Three, l0_eq]
      decide
  | k + 2, i, hi, hle => by
    have hcnt : levelCount (k + 2) = (levelCount (k + 1) - 1) ^ 2 := levelCount_add_two k
    have h2 : 2 ≤ levelCount (k + 1) := two_le_levelCount (k + 1)
    have hdec_lo := gridDecode_bounds hi
    have hdec_hi := gridDecode_le_of_le_sq hi h2 (hcnt ▸ hle)
    have ih1 := levelFormulaPair_symbolLength_lt (k + 1) 1 le_rfl (by omega)
    have ihi := levelFormulaPair_symbolLength_lt (k + 1) (gridDecode i).1
      (by omega) hdec_hi.1
    have ihj := levelFormulaPair_symbolLength_lt (k + 1) (gridDecode i).2
      (by omega) hdec_hi.2
    have hM : 1 ≤ l0 * 5 ^ (k + 1) := Nat.mul_pos l0_pos (Nat.pow_pos (by decide))
    have hpow : l0 * 5 ^ (k + 2) = 5 * (l0 * 5 ^ (k + 1)) := by
      rw [pow_succ']
      ring
    have hlen1 :
        (levelFormulaPair (k + 2) i).1.symbolLength =
          (levelFormulaPair (k + 1) 1).1.symbolLength +
            (levelFormulaPair (k + 1) 1).2.symbolLength +
            (levelFormulaPair (k + 1) (gridDecode i).1).1.symbolLength +
            (levelFormulaPair (k + 1) (gridDecode i).2).2.symbolLength + 3 := by
      dsimp only [levelFormulaPair]
      simp only [IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_or]
      omega
    have hlen2 :
        (levelFormulaPair (k + 2) i).2.symbolLength =
          (levelFormulaPair (k + 1) 1).2.symbolLength +
            (levelFormulaPair (k + 1) 1).1.symbolLength +
            (levelFormulaPair (k + 1) (gridDecode i).1).1.symbolLength +
            (levelFormulaPair (k + 1) (gridDecode i).2).2.symbolLength + 3 := by
      dsimp only [levelFormulaPair]
      simp only [IntModalFormula.symbolLength_imp, IntModalFormula.symbolLength_or]
      omega
    have ha1 := ih1.1
    have hb1 := ih1.2
    have hai := ihi.1
    have hbj := ihj.2
    rw [hpow]
    exact ⟨by omega, by omega⟩

/-- Symbol-length bound for `formulaA k i`: for `1 ≤ i ≤ levelCount k`,
`(formulaA k i).symbolLength < l0 * 5 ^ k`. -/
theorem formulaA_symbolLength_lt {k i : ℕ} (hi : 1 ≤ i) (hle : i ≤ levelCount k) :
    (formulaA k i).symbolLength < l0 * 5 ^ k :=
  (levelFormulaPair_symbolLength_lt k i hi hle).1

/-- Symbol-length bound for `formulaB k i`: for `1 ≤ i ≤ levelCount k`,
`(formulaB k i).symbolLength < l0 * 5 ^ k`. -/
theorem formulaB_symbolLength_lt {k i : ℕ} (hi : 1 ≤ i) (hle : i ≤ levelCount k) :
    (formulaB k i).symbolLength < l0 * 5 ^ k :=
  (levelFormulaPair_symbolLength_lt k i hi hle).2

/-! ### Level selection $k_\varphi$, variable ranking, and translation $\varphi^\ast$ -/

/-- Least natural number `k` such that `n < l0 * 5 ^ k` (computable via bounded search over
`List.range (n + 1)`). -/
def minLevel (n : ℕ) : ℕ :=
  ((List.range (n + 1)).find? (fun k ↦ decide (n < l0 * 5 ^ k))).getD n

/-- Definitional unfolding lemma for `minLevel`. -/
theorem minLevel_def (n : ℕ) :
    minLevel n = ((List.range (n + 1)).find? (fun k ↦ decide (n < l0 * 5 ^ k))).getD n :=
  rfl

private theorem find?_range_spec {p : ℕ → Bool} {N m : ℕ}
    (h : (List.range N).find? p = some m) :
    m < N ∧ p m = true ∧ ∀ j < m, p j = false := by
  induction N generalizing m with
  | zero => simp at h
  | succ N ih =>
    rw [List.range_succ, List.find?_append] at h
    cases hprev : (List.range N).find? p with
    | some k =>
      rw [hprev] at h
      simp only [Option.some_or, Option.some.injEq] at h
      subst h
      obtain ⟨hkN, hpk, hmin⟩ := ih hprev
      exact ⟨Nat.lt_succ_of_lt hkN, hpk, hmin⟩
    | none =>
      rw [hprev] at h
      simp only [Option.none_or] at h
      have hnone : ∀ j ∈ List.range N, p j = false := by
        intro j hj
        by_contra htrue
        have hp : p j = true := Bool.eq_true_of_not_eq_false htrue
        have hmem := (List.find?_eq_none.mp hprev) j hj
        exact hmem hp
      cases hpN : p N with
      | false =>
        rw [List.find?_cons, hpN] at h
        cases h
      | true =>
        rw [List.find?_cons, hpN] at h
        simp only [Option.some.injEq] at h
        subst h
        refine ⟨Nat.lt_succ_self N, hpN, fun j hj ↦ hnone j (List.mem_range.mpr hj)⟩

private theorem lt_l0_mul_five_pow_self (n : ℕ) : n < l0 * 5 ^ n := by
  have hpow : n < 5 ^ n := Nat.lt_pow_self (by decide : 1 < 5)
  have hmul : 5 ^ n ≤ l0 * 5 ^ n := Nat.le_mul_of_pos_left (5 ^ n) l0_pos
  exact lt_of_lt_of_le hpow hmul

private theorem minLevel_aux (n : ℕ) :
    minLevel n ≤ n ∧ n < l0 * 5 ^ minLevel n ∧ ∀ j < minLevel n, l0 * 5 ^ j ≤ n := by
  let p : ℕ → Bool := fun k ↦ decide (n < l0 * 5 ^ k)
  cases hfind : (List.range (n + 1)).find? p with
  | none =>
    have hmem : n ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_self n)
    have hfalse := List.find?_eq_none.mp hfind n hmem
    have hnot : ¬ n < l0 * 5 ^ n := fun hlt ↦ hfalse (decide_eq_true hlt)
    exact absurd (lt_l0_mul_five_pow_self n) hnot
  | some m =>
    have hmin : minLevel n = m := by
      rw [minLevel_def]
      change (((List.range (n + 1)).find? p).getD n) = m
      rw [hfind]
      rfl
    obtain ⟨hm_lt, hpm, hleast⟩ := find?_range_spec hfind
    rw [hmin]
    refine ⟨Nat.lt_succ_iff.mp hm_lt, of_decide_eq_true hpm, fun j hj ↦ ?_⟩
    have hj_false := hleast j hj
    exact Nat.le_of_not_lt (of_decide_eq_false hj_false)

/-- Upper bound `minLevel n ≤ n`. -/
theorem minLevel_le (n : ℕ) : minLevel n ≤ n :=
  (minLevel_aux n).1

/-- Defining strict inequality `n < l0 * 5 ^ (minLevel n)`. -/
theorem minLevel_spec (n : ℕ) : n < l0 * 5 ^ minLevel n :=
  (minLevel_aux n).2.1

/-- Minimality of `minLevel n`: every `j < minLevel n` satisfies `l0 * 5 ^ j ≤ n`. -/
theorem minLevel_least (n : ℕ) : ∀ j < minLevel n, l0 * 5 ^ j ≤ n :=
  (minLevel_aux n).2.2

/-- Characterization of `minLevel n`: `minLevel n = k` iff `k` is the least natural number
satisfying `n < l0 * 5 ^ k`. -/
theorem minLevel_eq_iff {n k : ℕ} :
    minLevel n = k ↔ n < l0 * 5 ^ k ∧ ∀ j < k, l0 * 5 ^ j ≤ n := by
  constructor
  · rintro rfl
    exact ⟨minLevel_spec n, minLevel_least n⟩
  · rintro ⟨hk, hleast⟩
    rcases lt_trichotomy (minLevel n) k with hlt | heq | hgt
    · exact absurd (minLevel_spec n) (Nat.not_lt.mpr (hleast (minLevel n) hlt))
    · exact heq
    · exact absurd hk (Nat.not_lt.mpr (minLevel_least n k hgt))

/-- When `n < l0`, `minLevel n = 0`. -/
theorem minLevel_eq_zero_of_lt {n : ℕ} (hn : n < l0) : minLevel n = 0 := by
  by_contra hne
  have hpos : 0 < minLevel n := Nat.pos_of_ne_zero hne
  have hle := minLevel_least n 0 hpos
  simp only [pow_zero, mul_one] at hle
  omega

/-- When `l0 ≤ n`, `1 ≤ minLevel n`. -/
theorem one_le_minLevel_of_le {n : ℕ} (hn : l0 ≤ n) : 1 ≤ minLevel n := by
  by_contra hlt
  have hzero : minLevel n = 0 := by omega
  have hspec := minLevel_spec n
  rw [hzero, pow_zero, mul_one] at hspec
  omega

/-- Target hierarchy level `k_φ + k_0` for a formula `φ : IntModalFormula ℕ`. -/
def targetLevel (φ : IntModalFormula ℕ) : ℕ :=
  minLevel φ.symbolLength + k0

/-- Definitional unfolding lemma for `targetLevel`. -/
theorem targetLevel_def (φ : IntModalFormula ℕ) :
    targetLevel φ = minLevel φ.symbolLength + k0 :=
  rfl

/-- Lower bound `k0 ≤ targetLevel φ`. -/
theorem k0_le_targetLevel (φ : IntModalFormula ℕ) : k0 ≤ targetLevel φ :=
  Nat.le_add_left k0 (minLevel φ.symbolLength)

/-- `1`-based rank of propositional variable `p` in `φ.varList.dedup`. -/
def varRank (φ : IntModalFormula ℕ) (p : ℕ) : ℕ :=
  φ.varList.dedup.idxOf p + 1

/-- Definitional unfolding lemma for `varRank`. -/
theorem varRank_def (φ : IntModalFormula ℕ) (p : ℕ) :
    varRank φ p = φ.varList.dedup.idxOf p + 1 :=
  rfl

/-- Every `varRank φ p` is strictly positive (`0 < varRank φ p`). -/
theorem varRank_pos (φ : IntModalFormula ℕ) (p : ℕ) : 0 < varRank φ p :=
  Nat.succ_pos _

/-- Every `varRank φ p` is at least `1`. -/
theorem one_le_varRank (φ : IntModalFormula ℕ) (p : ℕ) : 1 ≤ varRank φ p :=
  Nat.succ_le_succ (Nat.zero_le _)

private theorem varList_length_le_astSize :
    ∀ φ : IntModalFormula ℕ, φ.varList.length ≤ φ.astSize
  | .var _ => by simp
  | .bot => by simp
  | .and a b => by
    have iha := varList_length_le_astSize a
    have ihb := varList_length_le_astSize b
    simp only [IntModalFormula.varList_and, List.length_append, IntModalFormula.astSize_and]
    omega
  | .or a b => by
    have iha := varList_length_le_astSize a
    have ihb := varList_length_le_astSize b
    simp only [IntModalFormula.varList_or, List.length_append, IntModalFormula.astSize_or]
    omega
  | .imp a b => by
    have iha := varList_length_le_astSize a
    have ihb := varList_length_le_astSize b
    simp only [IntModalFormula.varList_imp, List.length_append, IntModalFormula.astSize_imp]
    omega
  | .dia a => by
    have iha := varList_length_le_astSize a
    simp only [IntModalFormula.varList_dia, IntModalFormula.astSize_dia]
    omega
  | .box a => by
    have iha := varList_length_le_astSize a
    simp only [IntModalFormula.varList_box, IntModalFormula.astSize_box]
    omega

/-- For any variable `p ∈ φ.varSet`, `varRank φ p ≤ φ.symbolLength`. -/
theorem varRank_le_symbolLength {φ : IntModalFormula ℕ} {p : ℕ} (hp : p ∈ φ.varSet) :
    varRank φ p ≤ φ.symbolLength := by
  have hmem : p ∈ φ.varList.dedup :=
    List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hp)
  have hidx : φ.varList.dedup.idxOf p < φ.varList.dedup.length :=
    List.idxOf_lt_length_of_mem hmem
  have hdedup : φ.varList.dedup.length ≤ φ.varList.length :=
    (List.dedup_sublist φ.varList).length_le
  have hast : φ.varList.length ≤ φ.astSize := varList_length_le_astSize φ
  have hsym : φ.astSize ≤ φ.symbolLength := φ.astSize_le_symbolLength
  rw [varRank_def]
  omega

/-- For every `p ∈ φ.varSet`, `varRank φ p < levelCount (targetLevel φ)`. -/
theorem varRank_lt_levelCount_targetLevel {φ : IntModalFormula ℕ} {p : ℕ}
    (hp : p ∈ φ.varSet) : varRank φ p < levelCount (targetLevel φ) := by
  have h1 : varRank φ p ≤ φ.symbolLength := varRank_le_symbolLength hp
  have h2 : φ.symbolLength < l0 * 5 ^ minLevel φ.symbolLength := minLevel_spec φ.symbolLength
  have h3 : l0 * 5 ^ minLevel φ.symbolLength ≤ l0 * 5 ^ targetLevel φ :=
    Nat.mul_le_mul_left l0
      (Nat.pow_le_pow_right (by decide : 1 ≤ 5) (Nat.le_add_right _ _))
  have h4 : l0 * 5 ^ targetLevel φ < levelCount (targetLevel φ) :=
    l0_mul_five_pow_lt_levelCount (k0_le_targetLevel φ)
  exact lt_trans (lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)) h4

/-- Non-strict level bound: for every `p ∈ φ.varSet`,
`varRank φ p ≤ levelCount (targetLevel φ)`. -/
theorem varRank_le_levelCount_targetLevel {φ : IntModalFormula ℕ} {p : ℕ}
    (hp : p ∈ φ.varSet) : varRank φ p ≤ levelCount (targetLevel φ) :=
  Nat.le_of_lt (varRank_lt_levelCount_targetLevel hp)

/-- Variable ranking `varRank φ` is injective on `φ.varSet`. -/
theorem varRank_injOn (φ : IntModalFormula ℕ) : Set.InjOn (varRank φ) φ.varSet := by
  intro p hp q hq heq
  have hp_mem : p ∈ φ.varList.dedup :=
    List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hp)
  have hq_mem : q ∈ φ.varList.dedup :=
    List.mem_dedup.mpr (IntModalFormula.mem_varList_iff.mpr hq)
  have hidx : φ.varList.dedup.idxOf p = φ.varList.dedup.idxOf q := by
    simpa [varRank_def] using heq
  have hgetp :
      φ.varList.dedup[φ.varList.dedup.idxOf p]'(List.idxOf_lt_length_of_mem hp_mem) = p :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hp_mem)
  have hgetq :
      φ.varList.dedup[φ.varList.dedup.idxOf q]'(List.idxOf_lt_length_of_mem hq_mem) = q :=
    List.getElem_idxOf (List.idxOf_lt_length_of_mem hq_mem)
  calc
    p = φ.varList.dedup[φ.varList.dedup.idxOf p]'(List.idxOf_lt_length_of_mem hp_mem) :=
        hgetp.symm
    _ = φ.varList.dedup[φ.varList.dedup.idxOf q]'(List.idxOf_lt_length_of_mem hq_mem) := by
        simp only [hidx]
    _ = q := hgetq

/-- Replacement formula `A_r^{k_φ + k_0} ∨ B_r^{k_φ + k_0}` substituted for variable `p`
(with `r = varRank φ p`). -/
def starSubst (φ : IntModalFormula ℕ) (p : ℕ) : IntModalFormula ℕ :=
  (formulaA (targetLevel φ) (varRank φ p)).or (formulaB (targetLevel φ) (varRank φ p))

/-- Definitional unfolding lemma for `starSubst`. -/
theorem starSubst_def (φ : IntModalFormula ℕ) (p : ℕ) :
    starSubst φ p =
      (formulaA (targetLevel φ) (varRank φ p)).or (formulaB (targetLevel φ) (varRank φ p)) :=
  rfl

/-- Every replacement formula `starSubst φ p` is positive. -/
theorem isPositive_starSubst (φ : IntModalFormula ℕ) (p : ℕ) : (starSubst φ p).IsPositive := by
  rw [starSubst_def, IntModalFormula.isPositive_or]
  exact ⟨isPositive_formulaA _ _, isPositive_formulaB _ _⟩

/-- Every replacement formula `starSubst φ p` uses at most the propositional variable `0`. -/
theorem vars_starSubst_subset (φ : IntModalFormula ℕ) (p : ℕ) : (starSubst φ p).vars ⊆ {0} := by
  rw [starSubst_def, IntModalFormula.vars_or]
  exact Finset.union_subset (vars_formulaA_subset _ _) (vars_formulaB_subset _ _)

/-- Single-variable positive translation `φ* := φ.bind (starSubst φ)`. -/
def starFormula (φ : IntModalFormula ℕ) : IntModalFormula ℕ :=
  φ.bind (starSubst φ)

/-- Definitional unfolding lemma for `starFormula`. -/
theorem starFormula_def (φ : IntModalFormula ℕ) : starFormula φ = φ.bind (starSubst φ) := rfl

@[simp, grind =]
theorem starFormula_bot : starFormula .bot = .bot := rfl

/-- The translated formula `starFormula φ` is positive whenever `φ` is positive. -/
theorem isPositive_starFormula {φ : IntModalFormula ℕ} (hφ : φ.IsPositive) :
    (starFormula φ).IsPositive := by
  rw [starFormula_def]
  exact hφ.bind fun p _ ↦ isPositive_starSubst φ p

/-- Every variable occurring in `starFormula φ` is `0`. -/
theorem vars_starFormula_subset (φ : IntModalFormula ℕ) : (starFormula φ).vars ⊆ {0} := by
  rw [starFormula_def, IntModalFormula.vars_bind]
  exact Finset.biUnion_subset.mpr fun p _ ↦ vars_starSubst_subset φ p

/-- The variable set of `starFormula φ` is contained in `{0}`. -/
theorem varSet_starFormula_subset (φ : IntModalFormula ℕ) : (starFormula φ).varSet ⊆ {0} := by
  rw [← IntModalFormula.coe_vars]
  simpa only [Finset.coe_singleton] using Finset.coe_subset.mpr (vars_starFormula_subset φ)

private theorem symbolLength_starSubst_lt {φ : IntModalFormula ℕ} {p : ℕ} (hp : p ∈ φ.varSet) :
    (starSubst φ p).symbolLength < 2 * (l0 * 5 ^ targetLevel φ) := by
  have hi : 1 ≤ varRank φ p := one_le_varRank φ p
  have hle : varRank φ p ≤ levelCount (targetLevel φ) := varRank_le_levelCount_targetLevel hp
  have hA := formulaA_symbolLength_lt hi hle
  have hB := formulaB_symbolLength_lt hi hle
  rw [starSubst_def, IntModalFormula.symbolLength_or]
  omega

private theorem symbolLength_starFormula_lt_of_subst_lt {φ : IntModalFormula ℕ} {M : ℕ}
    (hM : 2 ≤ M) (hsubst : ∀ p ∈ φ.varSet, (starSubst φ p).symbolLength < M) :
    (starFormula φ).symbolLength < M * φ.symbolLength := by
  have hB : 1 ≤ M - 1 := by omega
  have hle : ∀ p ∈ φ.varSet, (starSubst φ p).symbolLength ≤ M - 1 :=
    fun p hp ↦ Nat.le_pred_of_lt (hsubst p hp)
  have hbind := IntModalFormula.symbolLength_bind_le hB hle
  rw [← starFormula_def] at hbind
  have hpos : 0 < φ.symbolLength := φ.symbolLength_pos
  have hlt : φ.symbolLength * (M - 1) < φ.symbolLength * M :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [Nat.mul_comm φ.symbolLength M] at hlt
  exact lt_of_le_of_lt hbind hlt

/-- Quadratic symbol-length bound under `l0 ≤ φ.symbolLength`:
`(starFormula φ).symbolLength < 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2`. -/
theorem symbolLength_starFormula_lt_of_le {φ : IntModalFormula ℕ}
    (hl₀ : l0 ≤ φ.symbolLength) :
    (starFormula φ).symbolLength < 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := by
  have hkmin : 1 ≤ minLevel φ.symbolLength := one_le_minLevel_of_le hl₀
  have hleast : l0 * 5 ^ (minLevel φ.symbolLength - 1) ≤ φ.symbolLength :=
    minLevel_least φ.symbolLength (minLevel φ.symbolLength - 1) (by omega)
  have hexp : targetLevel φ = (minLevel φ.symbolLength - 1) + (k0 + 1) := by
    rw [targetLevel_def]
    omega
  have hpow_le : l0 * 5 ^ targetLevel φ ≤ 5 ^ (k0 + 1) * φ.symbolLength := by
    rw [hexp, pow_add]
    calc
      l0 * (5 ^ (minLevel φ.symbolLength - 1) * 5 ^ (k0 + 1))
        = (l0 * 5 ^ (minLevel φ.symbolLength - 1)) * 5 ^ (k0 + 1) := by ring
      _ ≤ φ.symbolLength * 5 ^ (k0 + 1) := Nat.mul_le_mul_right _ hleast
      _ = 5 ^ (k0 + 1) * φ.symbolLength := Nat.mul_comm _ _
  have hpow2 : 2 * (l0 * 5 ^ targetLevel φ) ≤ 2 * 5 ^ (k0 + 1) * φ.symbolLength := by
    calc
      2 * (l0 * 5 ^ targetLevel φ)
        ≤ 2 * (5 ^ (k0 + 1) * φ.symbolLength) := Nat.mul_le_mul_left 2 hpow_le
      _ = 2 * 5 ^ (k0 + 1) * φ.symbolLength := by ring
  have hsubst : ∀ p ∈ φ.varSet, (starSubst φ p).symbolLength < 2 * 5 ^ (k0 + 1) * φ.symbolLength :=
    fun p hp ↦ lt_of_lt_of_le (symbolLength_starSubst_lt hp) hpow2
  have hpow1 : 1 ≤ 5 ^ (k0 + 1) := Nat.one_le_pow _ 5 (by decide)
  have hlen1 : 1 ≤ φ.symbolLength := φ.symbolLength_pos
  have hprod : 1 ≤ 5 ^ (k0 + 1) * φ.symbolLength := Nat.mul_pos hpow1 hlen1
  have hM : 2 ≤ 2 * 5 ^ (k0 + 1) * φ.symbolLength := by
    calc
      2 = 2 * 1 := rfl
      _ ≤ 2 * (5 ^ (k0 + 1) * φ.symbolLength) := Nat.mul_le_mul_left 2 hprod
      _ = 2 * 5 ^ (k0 + 1) * φ.symbolLength := by ring
  have hlt := symbolLength_starFormula_lt_of_subst_lt hM hsubst
  calc
    (starFormula φ).symbolLength
      < 2 * 5 ^ (k0 + 1) * φ.symbolLength * φ.symbolLength := hlt
    _ = 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := by ring

/-- Unconditional quadratic symbol-length bound for all `φ : IntModalFormula ℕ`:
`(starFormula φ).symbolLength < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2`. -/
theorem symbolLength_starFormula_lt (φ : IntModalFormula ℕ) :
    (starFormula φ).symbolLength < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := by
  rcases le_or_gt l0 φ.symbolLength with hge | hlt
  · calc
      (starFormula φ).symbolLength
        < 2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := symbolLength_starFormula_lt_of_le hge
      _ = 1 * (2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2) := (Nat.one_mul _).symm
      _ ≤ l0 * (2 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2) := Nat.mul_le_mul_right _ l0_pos
      _ = 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := by ring
  · have hzero : minLevel φ.symbolLength = 0 := minLevel_eq_zero_of_lt hlt
    have htgt : targetLevel φ = k0 := by rw [targetLevel_def, hzero, zero_add]
    have hpow : 5 ^ k0 ≤ 5 ^ (k0 + 1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ 5) (Nat.le_succ k0)
    have hlen : 1 ≤ φ.symbolLength := φ.symbolLength_pos
    have hl0_pow : l0 * 5 ^ targetLevel φ ≤ l0 * 5 ^ (k0 + 1) * φ.symbolLength := by
      rw [htgt]
      calc
        l0 * 5 ^ k0 ≤ l0 * 5 ^ (k0 + 1) := Nat.mul_le_mul_left l0 hpow
        _ ≤ (l0 * 5 ^ (k0 + 1)) * φ.symbolLength := Nat.le_mul_of_pos_right _ hlen
    have hpow2 :
        2 * (l0 * 5 ^ targetLevel φ) ≤ 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength := by
      calc
        2 * (l0 * 5 ^ targetLevel φ)
          ≤ 2 * (l0 * 5 ^ (k0 + 1) * φ.symbolLength) := Nat.mul_le_mul_left 2 hl0_pow
        _ = 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength := by ring
    have hsubst :
        ∀ p ∈ φ.varSet, (starSubst φ p).symbolLength < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength :=
      fun p hp ↦ lt_of_lt_of_le (symbolLength_starSubst_lt hp) hpow2
    have h12 : 1 ≤ l0 * 5 ^ (k0 + 1) := Nat.mul_pos l0_pos (Nat.one_le_pow _ 5 (by decide))
    have h123 : 1 ≤ l0 * 5 ^ (k0 + 1) * φ.symbolLength := Nat.mul_pos h12 hlen
    have hM : 2 ≤ 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength := by
      calc
        2 = 2 * 1 := rfl
        _ ≤ 2 * (l0 * 5 ^ (k0 + 1) * φ.symbolLength) := Nat.mul_le_mul_left 2 h123
        _ = 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength := by ring
    have hlt_mul := symbolLength_starFormula_lt_of_subst_lt hM hsubst
    calc
      (starFormula φ).symbolLength
        < 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength * φ.symbolLength := hlt_mul
      _ = 2 * l0 * 5 ^ (k0 + 1) * φ.symbolLength ^ 2 := by ring

end Papers.arxiv_2306_15202
