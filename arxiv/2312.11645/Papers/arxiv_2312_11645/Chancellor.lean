module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Münch, Fritz Schinkel, Sebastian
   Zielinski, Stefan Walter, "Transformation-Dependent Performance-Enhancement of Digital
   Annealer for 3-SAT", arXiv:2312.11645, https://arxiv.org/abs/2312.11645. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_11645.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chancellor 3-SAT to QUBO Transformation and Ground-State Degeneracy

This module formalizes Section 2.2 ("Chancellor Transformation", Eqs. (3)–(6), lines 106–160)
and the exact ground-state degeneracy dichotomy between `ChancellorJ1` (`J = 1`) and
`ChancellorJ5` (`J = 5`, or any `J > 1`) discussed in Section 4.1 of `arXiv:2312.11645`.

## Main definitions

* `Papers.arxiv_2312_11645.chanCubicClause`: cubic Ising clause Hamiltonian
  `(1/8) Ĩ_clause(c, s)` from Eq. (4) (`eqn:chan1`).
* `Papers.arxiv_2312_11645.chanCubicReduction`: modified quadratic parity-check gadget
  `I_cubic(s, s_a)` from Eq. (5) (`eqn:chan2`).
* `Papers.arxiv_2312_11645.chanClauseIsing`: reduced quadratic Ising clause Hamiltonian
  `I_clause(s, s_a)` from Eq. (6) (`eqn:chan3`).
* `Papers.arxiv_2312_11645.chanClauseQubo`, `Papers.arxiv_2312_11645.chanFormulaQubo`,
  `Papers.arxiv_2312_11645.chancellorJ1Qubo`, `Papers.arxiv_2312_11645.chancellorJ5Qubo`:
  binary QUBO encodings of single clauses and full 3-SAT formulas.

## Main results

* `Papers.arxiv_2312_11645.chanCubicClause_eq_neg_eval`: exact evaluation of Eq. (4).
* `Papers.arxiv_2312_11645.chanCubicReduction_min_eq`: parity-check theorem for Eq. (5)
  (`E_min = -3J - 1 < 0` for odd `+1`-count and `E_min + 2` for even `+1`-count).
* `Papers.arxiv_2312_11645.chanClauseIsing_min_sat`,
  `Papers.arxiv_2312_11645.chanClauseIsing_min_unsat`: Eq. (6) attains minimal energy
  `-7 + E_min = -3J - 8` on all 7 satisfying assignments and `E_min + 1 = -3J` on the unique
  unsatisfying assignment.
* `Papers.arxiv_2312_11645.chanFormulaQubo_lower_bound`,
  `Papers.arxiv_2312_11645.chanFormulaQubo_satisfiable_iff`,
  `Papers.arxiv_2312_11645.chanFormulaQubo_groundState_satisfies`: full formula reduction
  correctness for every `J ≥ 1`.
* `Papers.arxiv_2312_11645.chanFormula_groundState_card_of_gt_one`,
  `Papers.arxiv_2312_11645.chancellorJ1_strictly_more_groundStates_than_J5`: exact ground-state
  degeneracy dichotomy between `J > 1` (unique ancilla per clause, degeneracy equals the exact
  3-SAT model count) and `J = 1` (extra ancilla degeneracies when `s₁ + s₂ + s₃ = c₁ c₂ c₃`).
-/

public section

namespace Papers.arxiv_2312_11645

open Cslib.Logic.PL

/-! ### Cubic Clause Representation (Eqs. (3)–(4)) -/

/-- The sign `cᵢ * sᵢ` of a literal `(v, b)` under spin assignment `s = spinVal (σ v)` equals
`spinVal (Literal.eval σ (v, b))`. -/
theorem spinVal_mul_spinVal_eq_eval {n : ℕ} (l : Literal (Fin n)) (σ : Fin n → Bool) :
    spinVal l.2 * spinVal (σ l.1) = spinVal (Literal.eval σ l) := by
  rcases l with ⟨v, b⟩
  cases b <;> cases h : σ v <;> simp [h]

/-- Cubic Ising representation `(1/8) Ĩ_clause(c, s)` of a 3-SAT clause from Eq. (4)
(`eqn:chan1`, `main.tex:124–127`). -/
noncomputable def chanCubicClause (c₁ c₂ c₃ s₁ s₂ s₃ : ℝ) : ℝ :=
  -(7 / 8 : ℝ) - (1 / 8 : ℝ) * (c₁ * s₁ + c₂ * s₂ + c₃ * s₃) +
    (1 / 8 : ℝ) * (c₁ * c₂ * s₁ * s₂ + c₁ * c₃ * s₁ * s₃ + c₂ * c₃ * s₂ * s₃) -
    (1 / 8 : ℝ) * c₁ * c₂ * c₃ * s₁ * s₂ * s₃

/-- Algebraic factorization of `chanCubicClause` in terms of `tᵢ = cᵢ sᵢ`. -/
theorem chanCubicClause_eq_factor (c₁ c₂ c₃ s₁ s₂ s₃ : ℝ) :
    chanCubicClause c₁ c₂ c₃ s₁ s₂ s₃ =
      (1 / 8 : ℝ) * ((1 - c₁ * s₁) * (1 - c₂ * s₂) * (1 - c₃ * s₃)) - 1 := by
  unfold chanCubicClause
  ring

/-- Eq. (4) equals `-1` on every satisfying assignment of `cl` and `0` on the unique
non-satisfying assignment (`main.tex:110, 124–130`). -/
theorem chanCubicClause_eq_neg_eval {n : ℕ} (cl : ThreeClause n) (σ : Fin n → Bool) :
    chanCubicClause (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
        (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) =
      -bitVal (cl.toClause.eval σ) := by
  rw [chanCubicClause_eq_factor, spinVal_mul_spinVal_eq_eval, spinVal_mul_spinVal_eq_eval,
    spinVal_mul_spinVal_eq_eval, ThreeClause.eval_toClause]
  cases Literal.eval σ cl.l₁ <;> cases Literal.eval σ cl.l₂ <;> cases Literal.eval σ cl.l₃ <;>
    norm_num

/-! ### Modified Quadratic Parity-Check Replacement (Eq. (5)) -/

/-- Modified quadratic replacement `I_cubic(s, s_a)` for `-c₁ c₂ c₃ s₁ s₂ s₃` from Eq. (5)
(`eqn:chan2`, `main.tex:134–138`). -/
def chanCubicReduction (J c₁ c₂ c₃ s₁ s₂ s₃ sₐ : ℝ) : ℝ :=
  J * (s₂ * s₁ + s₃ * s₁ + s₃ * s₂) -
    c₁ * c₂ * c₃ * (s₁ + s₂ + s₃) +
    2 * J * (s₁ + s₂ + s₃) * sₐ -
    2 * c₁ * c₂ * c₃ * sₐ

/-- The minimal energy `E_min(J) = -3J - 1` of the parity-check gadget `I_cubic`
(`main.tex:142`). -/
def chanEmin (J : ℝ) : ℝ := -3 * J - 1

/-- For `J ≥ 1`, `E_min(J) < 0` (`main.tex:142`). -/
theorem chanEmin_neg {J : ℝ} (hJ : 1 ≤ J) : chanEmin J < 0 := by
  unfold chanEmin
  linarith

/-- Count of `+1` entries (i.e., satisfied literals) among the three literal spins. -/
def clauseTrueSpinCount (b₁ b₂ b₃ : Bool) : ℕ :=
  b₁.toNat + b₂.toNat + b₃.toNat

private theorem spinVal_mul_three (b₁ b₂ b₃ : Bool) :
    spinVal b₁ * spinVal b₂ * spinVal b₃ = spinVal (b₁ == (b₂ == b₃)) := by
  cases b₁ <;> cases b₂ <;> cases b₃ <;> norm_num

private theorem clauseTrueSpinCount_mod_two_iff (c₁ c₂ c₃ s₁ s₂ s₃ : Bool) :
    clauseTrueSpinCount (s₁ == c₁) (s₂ == c₂) (s₃ == c₃) % 2 = 1 ↔
      (s₁ == (s₂ == s₃)) = (c₁ == (c₂ == c₃)) := by
  revert c₁ c₂ c₃ s₁ s₂ s₃
  decide

private theorem chanCubicReduction_min_aux {J : ℝ} (hJ : 1 ≤ J) (p s₁ s₂ s₃ : Bool) :
    min (J * (spinVal s₂ * spinVal s₁ + spinVal s₃ * spinVal s₁ + spinVal s₃ * spinVal s₂) -
          spinVal p * (spinVal s₁ + spinVal s₂ + spinVal s₃) +
          2 * J * (spinVal s₁ + spinVal s₂ + spinVal s₃) * (-1) - 2 * spinVal p * (-1))
        (J * (spinVal s₂ * spinVal s₁ + spinVal s₃ * spinVal s₁ + spinVal s₃ * spinVal s₂) -
          spinVal p * (spinVal s₁ + spinVal s₂ + spinVal s₃) +
          2 * J * (spinVal s₁ + spinVal s₂ + spinVal s₃) * 1 - 2 * spinVal p * 1) =
      if (s₁ == (s₂ == s₃)) = p then chanEmin J else chanEmin J + 2 := by
  cases p <;> cases s₁ <;> cases s₂ <;> cases s₃ <;>
    dsimp only [chanEmin] <;>
    simp only [spinVal_false, spinVal_true] <;>
    (first
      | (rw [min_eq_left (by linarith)]; simp only [beq_self_eq_true, ↓reduceIte]; linarith)
      | (rw [min_eq_right (by linarith)]; simp only [beq_self_eq_true, ↓reduceIte]; linarith)
      | (rw [min_eq_left (by linarith)]; norm_num; linarith)
      | (rw [min_eq_right (by linarith)]; norm_num; linarith))

/-- **Parity-Check Theorem (Eq. (5), `main.tex:141–144`)**: For `J ≥ 1`, minimizing
`I_cubic(s₁, s₂, s₃, s_a)` over `s_a ∈ {-1, 1}` yields `E_min(J) = -3J - 1` when the number of
`+1` entries in `{c₁ s₁, c₂ s₂, c₃ s₃}` is odd (`1` or `3`), and `E_min(J) + 2 = -3J + 1` when
that number is even (`0` or `2`). -/
theorem chanCubicReduction_min_eq {J : ℝ} (hJ : 1 ≤ J) (c₁ c₂ c₃ s₁ s₂ s₃ : Bool) :
    min (chanCubicReduction J (spinVal c₁) (spinVal c₂) (spinVal c₃)
            (spinVal s₁) (spinVal s₂) (spinVal s₃) (-1))
        (chanCubicReduction J (spinVal c₁) (spinVal c₂) (spinVal c₃)
            (spinVal s₁) (spinVal s₂) (spinVal s₃) 1) =
      if clauseTrueSpinCount (s₁ == c₁) (s₂ == c₂) (s₃ == c₃) % 2 = 1 then
        chanEmin J
      else
        chanEmin J + 2 := by
  have hmul : spinVal c₁ * spinVal c₂ * spinVal c₃ = spinVal (c₁ == (c₂ == c₃)) :=
    spinVal_mul_three c₁ c₂ c₃
  have hiff := clauseTrueSpinCount_mod_two_iff c₁ c₂ c₃ s₁ s₂ s₃
  unfold chanCubicReduction
  simp only [mul_assoc]
  have h1 : spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (spinVal s₁ + spinVal s₂ + spinVal s₃))) =
      spinVal (c₁ == (c₂ == c₃)) * (spinVal s₁ + spinVal s₂ + spinVal s₃) := by
    rw [← hmul]; ring
  have h2 : spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (-1 : ℝ))) =
      spinVal (c₁ == (c₂ == c₃)) * (-1) := by
    rw [← hmul]; ring
  have h3 : spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (1 : ℝ))) =
      spinVal (c₁ == (c₂ == c₃)) * 1 := by
    rw [← hmul]; ring
  have haux := chanCubicReduction_min_aux hJ (c₁ == (c₂ == c₃)) s₁ s₂ s₃
  have hlhs :
      min (J * (spinVal s₂ * spinVal s₁ + spinVal s₃ * spinVal s₁ + spinVal s₃ * spinVal s₂) -
            spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (spinVal s₁ + spinVal s₂ + spinVal s₃))) +
            2 * (J * ((spinVal s₁ + spinVal s₂ + spinVal s₃) * (-1))) -
            2 * (spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (-1)))))
          (J * (spinVal s₂ * spinVal s₁ + spinVal s₃ * spinVal s₁ + spinVal s₃ * spinVal s₂) -
            spinVal c₁ * (spinVal c₂ * (spinVal c₃ * (spinVal s₁ + spinVal s₂ + spinVal s₃))) +
            2 * (J * ((spinVal s₁ + spinVal s₂ + spinVal s₃) * 1)) -
            2 * (spinVal c₁ * (spinVal c₂ * (spinVal c₃ * 1)))) =
        if (s₁ == (s₂ == s₃)) = (c₁ == (c₂ == c₃)) then chanEmin J else chanEmin J + 2 := by
    rw [← haux]
    congr 1 <;> rw [← hmul] <;> ring
  rw [hlhs, if_congr hiff.symm rfl rfl]

/-! ### Reduced Quadratic Clause Hamiltonian (Eq. (6)) -/

/-- Reduced quadratic Ising clause Hamiltonian `I_clause(s, s_a)` from Eq. (6)
(`eqn:chan3`, `main.tex:149–153`). -/
def chanClauseIsing (J c₁ c₂ c₃ s₁ s₂ s₃ sₐ : ℝ) : ℝ :=
  -7 - (c₁ * s₁ + c₂ * s₂ + c₃ * s₃) +
    (c₁ * c₂ * s₁ * s₂ + c₁ * c₃ * s₁ * s₃ + c₂ * c₃ * s₂ * s₃) +
    chanCubicReduction J c₁ c₂ c₃ s₁ s₂ s₃ sₐ

private theorem spinVal_mul_eq_beq (c s : Bool) : spinVal c * spinVal s = spinVal (s == c) := by
  cases c <;> cases s <;> norm_num

/-- Exact minimum over `s_a ∈ {-1, 1}` of `I_clause` for any literal polarities and spins. -/
theorem chanClauseIsing_min_eq {J : ℝ} (hJ : 1 ≤ J) (c₁ c₂ c₃ s₁ s₂ s₃ : Bool) :
    min (chanClauseIsing J (spinVal c₁) (spinVal c₂) (spinVal c₃)
            (spinVal s₁) (spinVal s₂) (spinVal s₃) (-1))
        (chanClauseIsing J (spinVal c₁) (spinVal c₂) (spinVal c₃)
            (spinVal s₁) (spinVal s₂) (spinVal s₃) 1) =
      if (s₁ == c₁) || (s₂ == c₂) || (s₃ == c₃) then
        -7 + chanEmin J
      else
        chanEmin J + 1 := by
  have hadd : ∀ a b c : ℝ, min (a + b) (a + c) = a + min b c := fun a b c ↦ (add_min a b c).symm
  simp only [chanClauseIsing, hadd, chanCubicReduction_min_eq hJ]
  have ht₁ : spinVal c₁ * spinVal s₁ = spinVal (s₁ == c₁) := spinVal_mul_eq_beq c₁ s₁
  have ht₂ : spinVal c₂ * spinVal s₂ = spinVal (s₂ == c₂) := spinVal_mul_eq_beq c₂ s₂
  have ht₃ : spinVal c₃ * spinVal s₃ = spinVal (s₃ == c₃) := spinVal_mul_eq_beq c₃ s₃
  have hpair :
      spinVal c₁ * spinVal c₂ * spinVal s₁ * spinVal s₂ +
        spinVal c₁ * spinVal c₃ * spinVal s₁ * spinVal s₃ +
        spinVal c₂ * spinVal c₃ * spinVal s₂ * spinVal s₃ =
      spinVal (s₁ == c₁) * spinVal (s₂ == c₂) +
        spinVal (s₁ == c₁) * spinVal (s₃ == c₃) +
        spinVal (s₂ == c₂) * spinVal (s₃ == c₃) := by
    rw [← ht₁, ← ht₂, ← ht₃]; ring
  rw [hpair, ht₁, ht₂, ht₃]
  generalize (s₁ == c₁) = t₁, (s₂ == c₂) = t₂, (s₃ == c₃) = t₃
  cases t₁ <;> cases t₂ <;> cases t₃ <;>
    simp only [clauseTrueSpinCount, spinVal_false, spinVal_true, Bool.toNat_true,
      Bool.toNat_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte] <;>
    norm_num <;> linarith

/-- **Clause Satisfaction Energy (Eq. (6), `main.tex:145–146`)**: On any satisfying assignment of
a 3-SAT clause `cl`, minimizing `I_clause` over `s_a ∈ {-1, 1}` gives `-7 + E_min(J) = -3J - 8`. -/
theorem chanClauseIsing_min_sat {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (cl : ThreeClause n)
    (σ : Fin n → Bool) (hsat : cl.toClause.eval σ = true) :
    min (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
            (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (-1))
        (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
            (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) 1) =
      -7 + chanEmin J := by
  rw [chanClauseIsing_min_eq hJ]
  rw [ThreeClause.eval_toClause] at hsat
  simp only [Literal.eval] at hsat
  simp [hsat]

/-- **Clause Violation Energy (Eq. (6), `main.tex:145–146`)**: On the unique non-satisfying
assignment of a 3-SAT clause `cl`, minimizing `I_clause` over `s_a ∈ {-1, 1}` gives
`E_min(J) + 1 = -3J`, strictly higher by `8`. -/
theorem chanClauseIsing_min_unsat {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (cl : ThreeClause n)
    (σ : Fin n → Bool) (hunsat : cl.toClause.eval σ = false) :
    min (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
            (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (-1))
        (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
            (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) 1) =
      chanEmin J + 1 := by
  rw [chanClauseIsing_min_eq hJ]
  rw [ThreeClause.eval_toClause] at hunsat
  simp only [Literal.eval] at hunsat
  simp [hunsat]

/-- Pointwise lower bound for `I_clause` over any ancilla bit `a : Bool`. -/
theorem chanClauseIsing_ge {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (cl : ThreeClause n)
    (σ : Fin n → Bool) (a : Bool) :
    (-3 * J - 8) + (if cl.toClause.eval σ then 0 else 8) ≤
      chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
        (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (spinVal a) := by
  have hmin :
      min (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
              (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (-1))
          (chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
              (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) 1) ≤
        chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
          (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (spinVal a) := by
    cases a
    · rw [spinVal_false]
      exact min_le_left _ _
    · rw [spinVal_true]
      exact min_le_right _ _
  cases h : cl.toClause.eval σ
  · rw [chanClauseIsing_min_unsat hJ cl σ h] at hmin
    simp only [Bool.false_eq_true, ↓reduceIte, chanEmin] at hmin ⊢
    linarith
  · rw [chanClauseIsing_min_sat hJ cl σ h] at hmin
    simp only [↓reduceIte, add_zero, chanEmin] at hmin ⊢
    linarith

/-- Existence of an optimal ancilla bit `a : Bool` achieving the exact clause minimum. -/
theorem exists_ancilla_chanClauseIsing_eq {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (cl : ThreeClause n)
    (σ : Fin n → Bool) :
    ∃ a : Bool,
      chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
        (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (spinVal a) =
        (-3 * J - 8) + (if cl.toClause.eval σ then 0 else 8) := by
  set E₀ := chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
    (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (-1)
  set E₁ := chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
    (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) 1
  have hval : min E₀ E₁ = (-3 * J - 8) + (if cl.toClause.eval σ then 0 else 8) := by
    cases h : cl.toClause.eval σ
    · rw [chanClauseIsing_min_unsat hJ cl σ h]
      simp only [Bool.false_eq_true, ↓reduceIte, chanEmin]
      ring
    · rw [chanClauseIsing_min_sat hJ cl σ h]
      simp only [↓reduceIte, add_zero, chanEmin]
      ring
  rcases le_total E₀ E₁ with hle | hle
  · refine ⟨false, ?_⟩
    rw [spinVal_false]
    change E₀ = _
    rw [← min_eq_left hle, hval]
  · refine ⟨true, ?_⟩
    rw [spinVal_true]
    change E₁ = _
    rw [← min_eq_right hle, hval]

/-! ### Exact `4 × 4` QUBO Matrix and Formula Superposition (`main.tex:155–159`) -/

/-- Local Ising fields of `I_clause` (Eq. (6)) on `Fin 4` (variables `0, 1, 2` and ancilla `3`). -/
def chanClauseField (b₁ b₂ b₃ : Bool) : Fin 4 → ℝ :=
  ![-spinVal b₁ - spinVal b₁ * spinVal b₂ * spinVal b₃,
    -spinVal b₂ - spinVal b₁ * spinVal b₂ * spinVal b₃,
    -spinVal b₃ - spinVal b₁ * spinVal b₂ * spinVal b₃,
    -2 * spinVal b₁ * spinVal b₂ * spinVal b₃]

/-- Upper-triangular Ising couplings of `I_clause` (Eq. (6)) on `Fin 4`. -/
def chanClauseCoupling (J : ℝ) (b₁ b₂ b₃ : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 1 then spinVal b₁ * spinVal b₂ + J
    else if i = 0 ∧ j = 2 then spinVal b₁ * spinVal b₃ + J
    else if i = 1 ∧ j = 2 then spinVal b₂ * spinVal b₃ + J
    else if i = 0 ∧ j = 3 then 2 * J
    else if i = 1 ∧ j = 3 then 2 * J
    else if i = 2 ∧ j = 3 then 2 * J
    else 0

/-- `I_clause` (Eq. (6)) equals `isingEnergy (chanClauseField ...) (chanClauseCoupling ...) - 7`. -/
theorem chanClauseIsing_eq_isingEnergy (J : ℝ) (b₁ b₂ b₃ : Bool) (x : Fin 4 → Bool) :
    chanClauseIsing J (spinVal b₁) (spinVal b₂) (spinVal b₃)
        (spinVal (x 0)) (spinVal (x 1)) (spinVal (x 2)) (spinVal (x 3)) =
      isingEnergy (chanClauseField b₁ b₂ b₃) (chanClauseCoupling J b₁ b₂ b₃) x - 7 := by
  rw [isingEnergy_fin4]
  simp only [chanClauseField, chanClauseCoupling, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, chanClauseIsing, chanCubicReduction,
    Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte]
  ring

/-- Upper-triangular `4 × 4` binary QUBO matrix for a single Chancellor clause (`main.tex:155`). -/
def chanClauseQubo (J : ℝ) (b₁ b₂ b₃ : Bool) : Matrix (Fin 4) (Fin 4) ℝ :=
  isingToQuboMatrix (chanClauseField b₁ b₂ b₃) (chanClauseCoupling J b₁ b₂ b₃)

/-- Constant offset between `chanClauseIsing` and `quboEnergy (chanClauseQubo ...)`. -/
def chanClauseOffset (J : ℝ) (b₁ b₂ b₃ : Bool) : ℝ :=
  isingToQuboOffset (chanClauseField b₁ b₂ b₃) (chanClauseCoupling J b₁ b₂ b₃) - 7

/-- `chanClauseQubo` is upper triangular. -/
theorem isUpperTriangular_chanClauseQubo (J : ℝ) (b₁ b₂ b₃ : Bool) :
    IsUpperTriangular (chanClauseQubo J b₁ b₂ b₃) :=
  isUpperTriangular_isingToQuboMatrix _ _

/-- Exact agreement between Chancellor's Ising clause energy and its `4 × 4` binary QUBO
(`main.tex:155`). -/
theorem chanClauseIsing_eq_quboEnergy_add_offset (J : ℝ) (b₁ b₂ b₃ : Bool) (x : Fin 4 → Bool) :
    chanClauseIsing J (spinVal b₁) (spinVal b₂) (spinVal b₃)
        (spinVal (x 0)) (spinVal (x 1)) (spinVal (x 2)) (spinVal (x 3)) =
      quboEnergy (chanClauseQubo J b₁ b₂ b₃) x + chanClauseOffset J b₁ b₂ b₃ := by
  rw [chanClauseIsing_eq_isingEnergy, isingEnergy_eq_quboEnergy_add_offset, chanClauseQubo,
    chanClauseOffset]
  ring

/-- Index map placing clause `k`'s three variables into `0..n-1` and its dedicated ancilla
variable at `n + k` (`main.tex:156`). -/
def chanClauseIdx {n : ℕ} (φ : ThreeFormula n) (k : Fin φ.length) :
    Fin 4 → Fin (n + φ.length) :=
  ![Fin.castAdd φ.length (φ[k]).l₁.1,
    Fin.castAdd φ.length (φ[k]).l₂.1,
    Fin.castAdd φ.length (φ[k]).l₃.1,
    Fin.natAdd n k]

/-- Full `(n + m) × (n + m)` upper-triangular Chancellor QUBO matrix for a 3-SAT formula `φ`
with free parameter `J` (`main.tex:156–157`). -/
def chanFormulaQubo {n : ℕ} (J : ℝ) (φ : ThreeFormula n) :
    Matrix (Fin (n + φ.length)) (Fin (n + φ.length)) ℝ :=
  ∑ k : Fin φ.length,
    embedUpperTriangular (chanClauseIdx φ k)
      (chanClauseQubo J (φ[k]).l₁.2 (φ[k]).l₂.2 (φ[k]).l₃.2)

/-- Constant offset summing `chanClauseOffset` across all clauses of `φ`. -/
def chanFormulaOffset {n : ℕ} (J : ℝ) (φ : ThreeFormula n) : ℝ :=
  ∑ k : Fin φ.length, chanClauseOffset J (φ[k]).l₁.2 (φ[k]).l₂.2 (φ[k]).l₃.2

/-- The `ChancellorJ1` transformation (`J = 1`, `main.tex:159`). -/
def chancellorJ1Qubo {n : ℕ} (φ : ThreeFormula n) :
    Matrix (Fin (n + φ.length)) (Fin (n + φ.length)) ℝ :=
  chanFormulaQubo 1 φ

/-- The `ChancellorJ5` transformation (`J = 5`, `main.tex:159`). -/
def chancellorJ5Qubo {n : ℕ} (φ : ThreeFormula n) :
    Matrix (Fin (n + φ.length)) (Fin (n + φ.length)) ℝ :=
  chanFormulaQubo 5 φ

/-- `chanFormulaQubo J φ` is upper triangular. -/
theorem isUpperTriangular_chanFormulaQubo {n : ℕ} (J : ℝ) (φ : ThreeFormula n) :
    IsUpperTriangular (chanFormulaQubo J φ) :=
  isUpperTriangular_finset_sum _ _ fun _ _ ↦ isUpperTriangular_embedUpperTriangular _ _

/-- The formula QUBO energy plus its constant offset equals the sum of the clause Ising energies. -/
theorem quboEnergy_chanFormulaQubo_add_offset {n : ℕ} (J : ℝ) (φ : ThreeFormula n)
    (z : Fin (n + φ.length) → Bool) :
    quboEnergy (chanFormulaQubo J φ) z + chanFormulaOffset J φ =
      ∑ k : Fin φ.length,
        chanClauseIsing J (spinVal (φ[k]).l₁.2) (spinVal (φ[k]).l₂.2) (spinVal (φ[k]).l₃.2)
          (spinVal (restrictVar z (φ[k]).l₁.1))
          (spinVal (restrictVar z (φ[k]).l₂.1))
          (spinVal (restrictVar z (φ[k]).l₃.1))
          (spinVal (restrictAux z k)) := by
  rw [chanFormulaQubo, chanFormulaOffset, quboEnergy_finset_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [quboEnergy_embedUpperTriangular, ← chanClauseIsing_eq_quboEnergy_add_offset]
  simp only [Function.comp_apply, chanClauseIdx, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, restrictVar_apply, restrictAux_apply]

private theorem sum_fin_clause_unsat {n : ℕ} (φ : ThreeFormula n) (σ : Fin n → Bool) :
    (∑ k : Fin φ.length, if (φ[k]).toClause.eval σ then (0 : ℝ) else 8) =
      8 * (φ.toCNF.countUnsat σ : ℝ) := by
  rw [ThreeFormula.countUnsat_toCNF_eq_fin_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs <;> ring

/-- **Chancellor Formula Lower Bound (`main.tex:155–157`)**: For `J ≥ 1` and any binary
configuration `z : Fin (n + m) → Bool`, the Chancellor QUBO energy plus constant offset is at
least `m * (-3J - 8) + 8 * countUnsat(φ, restrictVar z)`. -/
theorem chanFormulaQubo_lower_bound {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (φ : ThreeFormula n)
    (z : Fin (n + φ.length) → Bool) :
    (φ.length : ℝ) * (-3 * J - 8) + 8 * (φ.toCNF.countUnsat (restrictVar z) : ℝ) ≤
      quboEnergy (chanFormulaQubo J φ) z + chanFormulaOffset J φ := by
  rw [quboEnergy_chanFormulaQubo_add_offset, ← sum_fin_clause_unsat]
  have hconst : (φ.length : ℝ) * (-3 * J - 8) = ∑ _k : Fin φ.length, (-3 * J - 8) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ chanClauseIsing_ge hJ φ[k] (restrictVar z) (restrictAux z k)

/-- **Exact Minimum Achievability**: For `J ≥ 1` and any variable assignment `σ : Fin n → Bool`,
there exists an ancilla assignment `a : Fin m → Bool` achieving the exact lower bound
`m * (-3J - 8) + 8 * countUnsat(φ, σ)`. -/
theorem exists_ancilla_chanFormulaQubo_eq {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (φ : ThreeFormula n)
    (σ : Fin n → Bool) :
    ∃ a : Fin φ.length → Bool,
      quboEnergy (chanFormulaQubo J φ) (combineVar σ a) + chanFormulaOffset J φ =
        (φ.length : ℝ) * (-3 * J - 8) + 8 * (φ.toCNF.countUnsat σ : ℝ) := by
  have hex : ∀ k : Fin φ.length, ∃ b : Bool,
      chanClauseIsing J (spinVal (φ[k]).l₁.2) (spinVal (φ[k]).l₂.2) (spinVal (φ[k]).l₃.2)
        (spinVal (σ (φ[k]).l₁.1)) (spinVal (σ (φ[k]).l₂.1)) (spinVal (σ (φ[k]).l₃.1))
        (spinVal b) =
        (-3 * J - 8) + (if (φ[k]).toClause.eval σ then 0 else 8) :=
    fun k ↦ exists_ancilla_chanClauseIsing_eq hJ φ[k] σ
  choose a ha using hex
  refine ⟨a, ?_⟩
  rw [quboEnergy_chanFormulaQubo_add_offset, restrictVar_combineVar, restrictAux_combineVar,
    ← sum_fin_clause_unsat]
  have hconst : (φ.length : ℝ) * (-3 * J - 8) = ∑ _k : Fin φ.length, (-3 * J - 8) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ ha k

/-- **Chancellor 3-SAT Reduction Correctness (`main.tex:155–157`)**: For `J ≥ 1`, a 3-SAT
formula `φ` is satisfiable iff the Chancellor QUBO reaches energy
`m * (-3J - 8) - chanFormulaOffset J φ`. -/
theorem chanFormulaQubo_satisfiable_iff {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (φ : ThreeFormula n) :
    φ.toCNF.Satisfiable ↔
      ∃ z : Fin (n + φ.length) → Bool,
        quboEnergy (chanFormulaQubo J φ) z + chanFormulaOffset J φ =
          (φ.length : ℝ) * (-3 * J - 8) := by
  constructor
  · rintro ⟨σ, hσ⟩
    obtain ⟨a, ha⟩ := exists_ancilla_chanFormulaQubo_eq hJ φ σ
    refine ⟨combineVar σ a, ?_⟩
    have h0 : φ.toCNF.countUnsat σ = 0 := CNF.countUnsat_eq_zero_iff.mpr hσ
    simp [ha, h0]
  · rintro ⟨z, hz⟩
    have hlb := chanFormulaQubo_lower_bound hJ φ z
    rw [hz] at hlb
    have hzero : φ.toCNF.countUnsat (restrictVar z) = 0 := by
      have hcast : (φ.toCNF.countUnsat (restrictVar z) : ℝ) ≤ 0 := by linarith
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast hcast)
    exact ⟨restrictVar z, CNF.countUnsat_eq_zero_iff.mp hzero⟩

/-- Every QUBO ground state of `chanFormulaQubo J φ` restricts to a satisfying assignment of `φ`
whenever `φ` is satisfiable (`main.tex:156–157`). -/
theorem chanFormulaQubo_groundState_satisfies {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (φ : ThreeFormula n)
    (hsat : φ.toCNF.Satisfiable) {z : Fin (n + φ.length) → Bool}
    (hgs : IsQuboGroundState (chanFormulaQubo J φ) z) :
    φ.toCNF.eval (restrictVar z) = true := by
  obtain ⟨z₀, hz₀⟩ := (chanFormulaQubo_satisfiable_iff hJ φ).mp hsat
  have hle : quboEnergy (chanFormulaQubo J φ) z ≤ quboEnergy (chanFormulaQubo J φ) z₀ :=
    isQuboGroundState_iff.mp hgs z₀
  have hlb := chanFormulaQubo_lower_bound hJ φ z
  have hzero : φ.toCNF.countUnsat (restrictVar z) = 0 := by
    have hcast : (φ.toCNF.countUnsat (restrictVar z) : ℝ) ≤ 0 := by linarith
    exact Nat.eq_zero_of_le_zero (by exact_mod_cast hcast)
  exact CNF.countUnsat_eq_zero_iff.mp hzero

/-- Characterization of ground states of `chanFormulaQubo J φ` when `φ` is satisfiable. -/
theorem isQuboGroundState_chanFormulaQubo_iff {n : ℕ} {J : ℝ} (hJ : 1 ≤ J) (φ : ThreeFormula n)
    (hsat : φ.toCNF.Satisfiable) (z : Fin (n + φ.length) → Bool) :
    IsQuboGroundState (chanFormulaQubo J φ) z ↔
      quboEnergy (chanFormulaQubo J φ) z + chanFormulaOffset J φ =
        (φ.length : ℝ) * (-3 * J - 8) := by
  obtain ⟨z₀, hz₀⟩ := (chanFormulaQubo_satisfiable_iff hJ φ).mp hsat
  constructor
  · intro hgs
    have hle := isQuboGroundState_iff.mp hgs z₀
    have hlb := chanFormulaQubo_lower_bound hJ φ z
    have hnn : (0 : ℝ) ≤ (φ.toCNF.countUnsat (restrictVar z) : ℝ) := Nat.cast_nonneg _
    linarith
  · intro hz
    rw [isQuboGroundState_iff]
    intro y
    have hlb := chanFormulaQubo_lower_bound hJ φ y
    have hnn : (0 : ℝ) ≤ (φ.toCNF.countUnsat (restrictVar y) : ℝ) := Nat.cast_nonneg _
    linarith

/-! ### Ground-State Degeneracy Dichotomy: `J > 1` (`ChancellorJ5`) vs `J = 1` (`ChancellorJ1`) -/

/-- For `J > 1`, the ancilla coefficient `2J(s₁ + s₂ + s₃) - 2 c₁ c₂ c₃` in `I_cubic` is
always nonzero, so the two ancilla choices `false` and `true` yield strictly different energies. -/
theorem chanClauseIsing_ancilla_ne_of_gt_one {J : ℝ} (hJ : 1 < J) (c₁ c₂ c₃ s₁ s₂ s₃ : Bool) :
    chanClauseIsing J (spinVal c₁) (spinVal c₂) (spinVal c₃)
        (spinVal s₁) (spinVal s₂) (spinVal s₃) (-1) ≠
      chanClauseIsing J (spinVal c₁) (spinVal c₂) (spinVal c₃)
        (spinVal s₁) (spinVal s₂) (spinVal s₃) 1 := by
  intro h
  have hdiff :
      4 * J * (spinVal s₁ + spinVal s₂ + spinVal s₃) =
        4 * (spinVal c₁ * spinVal c₂ * spinVal c₃) := by
    unfold chanClauseIsing chanCubicReduction at h
    linarith
  rw [spinVal_mul_three] at hdiff
  generalize (c₁ == (c₂ == c₃)) = p at hdiff
  cases p <;> cases s₁ <;> cases s₂ <;> cases s₃ <;>
    simp only [spinVal_false, spinVal_true] at hdiff <;> linarith

/-- **Unique Optimal Ancilla for `J > 1`**: Whenever `J > 1`, each clause has a unique minimizing
ancilla bit for any assignment `σ`. -/
theorem chanClauseIsing_unique_min_ancilla_of_gt_one {n : ℕ} {J : ℝ} (hJ : 1 < J)
    (cl : ThreeClause n) (σ : Fin n → Bool) {a₁ a₂ : Bool}
    (h₁ : chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
        (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (spinVal a₁) =
        -3 * J - 8)
    (h₂ : chanClauseIsing J (spinVal cl.l₁.2) (spinVal cl.l₂.2) (spinVal cl.l₃.2)
        (spinVal (σ cl.l₁.1)) (spinVal (σ cl.l₂.1)) (spinVal (σ cl.l₃.1)) (spinVal a₂) =
        -3 * J - 8) :
    a₁ = a₂ := by
  have hne := chanClauseIsing_ancilla_ne_of_gt_one hJ cl.l₁.2 cl.l₂.2 cl.l₃.2
    (σ cl.l₁.1) (σ cl.l₂.1) (σ cl.l₃.1)
  cases a₁ <;> cases a₂
  · rfl
  · exact absurd (by simpa using h₁.trans h₂.symm) hne
  · exact absurd (by simpa using h₂.trans h₁.symm) hne
  · rfl

/-- **Ground-State Bijection for `J > 1` (Section 4.1)**: For any `J > 1` (in particular
`ChancellorJ5`, `J = 5`) and any satisfiable 3-SAT formula `φ`, restriction to the original `n`
variables is a bijection from QUBO ground states of `chanFormulaQubo J φ` to satisfying
assignments of `φ`. -/
theorem chanFormula_groundState_bijective_of_gt_one {n : ℕ} {J : ℝ} (hJ : 1 < J)
    (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable) :
    Function.Bijective
      (fun z : {z : Fin (n + φ.length) → Bool // IsQuboGroundState (chanFormulaQubo J φ) z} ↦
        (⟨restrictVar z.1,
          chanFormulaQubo_groundState_satisfies hJ.le φ hsat z.2⟩ :
          {σ : Fin n → Bool // φ.toCNF.eval σ = true})) := by
  have hclause_eq : ∀ z : Fin (n + φ.length) → Bool,
      IsQuboGroundState (chanFormulaQubo J φ) z →
      ∀ k : Fin φ.length,
        chanClauseIsing J (spinVal (φ[k]).l₁.2) (spinVal (φ[k]).l₂.2) (spinVal (φ[k]).l₃.2)
          (spinVal (restrictVar z (φ[k]).l₁.1))
          (spinVal (restrictVar z (φ[k]).l₂.1))
          (spinVal (restrictVar z (φ[k]).l₃.1))
          (spinVal (restrictAux z k)) = -3 * J - 8 := by
    intro z hgs k
    have hsat_z := chanFormulaQubo_groundState_satisfies hJ.le φ hsat hgs
    have htot := (isQuboGroundState_chanFormulaQubo_iff hJ.le φ hsat z).mp hgs
    rw [quboEnergy_chanFormulaQubo_add_offset] at htot
    have hge : ∀ j : Fin φ.length,
        -3 * J - 8 ≤
          chanClauseIsing J (spinVal (φ[j]).l₁.2) (spinVal (φ[j]).l₂.2) (spinVal (φ[j]).l₃.2)
            (spinVal (restrictVar z (φ[j]).l₁.1))
            (spinVal (restrictVar z (φ[j]).l₂.1))
            (spinVal (restrictVar z (φ[j]).l₃.1))
            (spinVal (restrictAux z j)) := by
      intro j
      have hj := chanClauseIsing_ge hJ.le φ[j] (restrictVar z) (restrictAux z j)
      have hjeval : (φ[j]).toClause.eval (restrictVar z) = true :=
        (ThreeFormula.eval_toCNF_eq_true_iff φ (restrictVar z)).mp hsat_z φ[j]
          (List.getElem_mem j.isLt)
      simp only [hjeval, ↓reduceIte, add_zero] at hj
      exact hj
    by_contra hne
    have hlt : -3 * J - 8 <
        chanClauseIsing J (spinVal (φ[k]).l₁.2) (spinVal (φ[k]).l₂.2) (spinVal (φ[k]).l₃.2)
          (spinVal (restrictVar z (φ[k]).l₁.1))
          (spinVal (restrictVar z (φ[k]).l₂.1))
          (spinVal (restrictVar z (φ[k]).l₃.1))
          (spinVal (restrictAux z k)) :=
      lt_of_le_of_ne (hge k) (Ne.symm hne)
    have hsum_lt :
        (∑ _j : Fin φ.length, (-3 * J - 8)) <
          ∑ j : Fin φ.length,
            chanClauseIsing J (spinVal (φ[j]).l₁.2) (spinVal (φ[j]).l₂.2) (spinVal (φ[j]).l₃.2)
              (spinVal (restrictVar z (φ[j]).l₁.1))
              (spinVal (restrictVar z (φ[j]).l₂.1))
              (spinVal (restrictVar z (φ[j]).l₃.1))
              (spinVal (restrictAux z j)) :=
      Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨k, Finset.mem_univ k, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
    linarith
  constructor
  · intro ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ hsub
    have hvar : restrictVar z₁ = restrictVar z₂ := congrArg Subtype.val hsub
    have haux : restrictAux z₁ = restrictAux z₂ := by
      funext k
      have hk₁ := hclause_eq z₁ hz₁ k
      have hk₂ := hclause_eq z₂ hz₂ k
      rw [← hvar] at hk₂
      exact chanClauseIsing_unique_min_ancilla_of_gt_one hJ φ[k] (restrictVar z₁) hk₁ hk₂
    refine Subtype.ext ?_
    change z₁ = z₂
    rw [← combineVar_restrictVar_restrictAux z₁, ← combineVar_restrictVar_restrictAux z₂,
      hvar, haux]
  · intro ⟨σ, hσ⟩
    obtain ⟨a, ha⟩ := exists_ancilla_chanFormulaQubo_eq hJ.le φ σ
    have h0 : φ.toCNF.countUnsat σ = 0 := CNF.countUnsat_eq_zero_iff.mpr hσ
    have hgs : IsQuboGroundState (chanFormulaQubo J φ) (combineVar σ a) :=
      (isQuboGroundState_chanFormulaQubo_iff hJ.le φ hsat (combineVar σ a)).mpr
        (by simp [ha, h0])
    refine ⟨⟨combineVar σ a, hgs⟩, ?_⟩
    apply Subtype.ext
    simp

/-- **Exact Ground-State Degeneracy for `J > 1` (Section 4.1)**: For `J > 1` and any satisfiable
3-SAT formula `φ`, the ground-state degeneracy of `chanFormulaQubo J φ` equals the exact number
of satisfying assignments of `φ`. -/
theorem chanFormula_groundState_card_of_gt_one {n : ℕ} {J : ℝ} (hJ : 1 < J)
    (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable) :
    Nat.card {z : Fin (n + φ.length) → Bool // IsQuboGroundState (chanFormulaQubo J φ) z} =
      Nat.card {σ : Fin n → Bool // φ.toCNF.eval σ = true} :=
  Nat.card_congr (Equiv.ofBijective _ (chanFormula_groundState_bijective_of_gt_one hJ φ hsat))

/-- Specialization to `ChancellorJ5` (`J = 5`, `main.tex:159`): its ground-state degeneracy
equals the exact number of satisfying 3-SAT assignments. -/
theorem chancellorJ5_groundState_card {n : ℕ} (φ : ThreeFormula n) (hsat : φ.toCNF.Satisfiable) :
    Nat.card {z : Fin (n + φ.length) → Bool // IsQuboGroundState (chancellorJ5Qubo φ) z} =
      Nat.card {σ : Fin n → Bool // φ.toCNF.eval σ = true} :=
  chanFormula_groundState_card_of_gt_one (by norm_num : (1 : ℝ) < 5) φ hsat

/-- **Ancilla Degeneracy of `ChancellorJ1` (`J = 1`)**: At `J = 1`, whenever
`s₁ + s₂ + s₃ = c₁ c₂ c₃`, the ancilla coefficient vanishes and BOTH `s_a = -1` and `s_a = 1`
achieve the exact same clause energy. -/
theorem chanClauseIsing_J1_both_ancillas_eq {c₁ c₂ c₃ s₁ s₂ s₃ : Bool}
    (hbal : spinVal s₁ + spinVal s₂ + spinVal s₃ = spinVal c₁ * spinVal c₂ * spinVal c₃) :
    chanClauseIsing 1 (spinVal c₁) (spinVal c₂) (spinVal c₃)
        (spinVal s₁) (spinVal s₂) (spinVal s₃) (-1) =
      chanClauseIsing 1 (spinVal c₁) (spinVal c₂) (spinVal c₃)
        (spinVal s₁) (spinVal s₂) (spinVal s₃) 1 := by
  unfold chanClauseIsing chanCubicReduction
  linarith

/-- Concrete non-degenerate comparison on a single positive 3-SAT clause `(x₀ ∨ x₁ ∨ x₂)`:
`ChancellorJ5` has ground-state degeneracy `7`, while `ChancellorJ1` has strictly larger
ground-state degeneracy (`≥ 8`, in fact `10`, since `(1, 1, 0)`, `(1, 0, 1)`, and `(0, 1, 1)`
each admit both ancilla values `0` and `1`). -/
theorem chancellorJ1_strictly_more_groundStates_than_J5 :
    let φ : ThreeFormula 3 := [⟨(0, true), (1, true), (2, true)⟩]
    Nat.card {z : Fin (3 + φ.length) → Bool // IsQuboGroundState (chancellorJ5Qubo φ) z} <
      Nat.card {z : Fin (3 + φ.length) → Bool // IsQuboGroundState (chancellorJ1Qubo φ) z} := by
  intro φ
  have hsat : φ.toCNF.Satisfiable := ⟨fun _ ↦ true, by
    rw [ThreeFormula.eval_toCNF_eq_true_iff]
    intro cl hcl
    simp only [φ, List.mem_singleton] at hcl
    subst hcl
    simp [ThreeClause.eval_toClause]⟩
  rw [chancellorJ5_groundState_card φ hsat]
  -- Define a concrete injective embedding from satisfying assignments into J1 ground states
  have hmin1 : ∀ σ : Fin 3 → Bool, φ.toCNF.eval σ = true →
      ∃ a : Bool, IsQuboGroundState (chancellorJ1Qubo φ) (combineVar σ (fun _ ↦ a)) := by
    intro σ hσ
    obtain ⟨a, ha⟩ := exists_ancilla_chanFormulaQubo_eq (le_refl (1 : ℝ)) φ σ
    have h0 : φ.toCNF.countUnsat σ = 0 := CNF.countUnsat_eq_zero_iff.mpr hσ
    refine ⟨a ⟨0, by simp [φ]⟩, ?_⟩
    have hfun : (fun _ : Fin φ.length ↦ a ⟨0, by simp [φ]⟩) = a := by
      funext k
      have hk : k = ⟨0, by simp [φ]⟩ := by
        apply Fin.ext
        have hlt : k.val < 1 := k.isLt
        dsimp only
        omega
      rw [hk]
    rw [hfun]
    exact (isQuboGroundState_chanFormulaQubo_iff (le_refl (1 : ℝ)) φ hsat _).mpr
      (by simp [ha, h0])
  -- On σ₀ = (true, true, false), BOTH ancilla values false and true are J1 ground states
  let σ₀ : Fin 3 → Bool := ![true, true, false]
  have hJ1_both : ∀ b : Bool,
      IsQuboGroundState (chancellorJ1Qubo φ) (combineVar σ₀ (fun _ ↦ b)) := by
    intro b
    rw [chancellorJ1Qubo, isQuboGroundState_chanFormulaQubo_iff (le_refl (1 : ℝ)) φ hsat,
      quboEnergy_chanFormulaQubo_add_offset, restrictVar_combineVar, restrictAux_combineVar]
    have hval :
        chanClauseIsing 1 (spinVal true) (spinVal true) (spinVal true)
          (spinVal (σ₀ 0)) (spinVal (σ₀ 1)) (spinVal (σ₀ 2)) (spinVal b) = -11 := by
      cases b <;> simp [σ₀, chanClauseIsing, chanCubicReduction] <;> norm_num
    rw [Finset.sum_eq_single (⟨0, by simp [φ]⟩ : Fin φ.length)]
    · simp only [φ, List.length_singleton, Nat.cast_one, Fin.getElem_fin,
        List.getElem_cons_zero]
      rw [hval]
      norm_num
    · intro k _ hk
      exfalso
      apply hk
      apply Fin.ext
      have hlt : k.val < 1 := k.isLt
      dsimp only
      omega
    · intro h0
      exact absurd (Finset.mem_univ _) h0
  classical
  -- Map each satisfying σ to a ground state (choosing `false` on σ₀), leaving `combineVar σ₀ true`
  -- outside the image.
  let f : {σ : Fin 3 → Bool // φ.toCNF.eval σ = true} →
      {z : Fin (3 + φ.length) → Bool // IsQuboGroundState (chancellorJ1Qubo φ) z} :=
    fun s ↦
      if h : s.1 = σ₀ then
        ⟨combineVar σ₀ (fun _ ↦ false), hJ1_both false⟩
      else
        ⟨combineVar s.1 (fun _ ↦ (hmin1 s.1 s.2).choose), (hmin1 s.1 s.2).choose_spec⟩
  have hf_inj : Function.Injective f := by
    intro s₁ s₂ hEq
    have hvar : restrictVar (f s₁).1 = restrictVar (f s₂).1 :=
      congrArg (fun x ↦ restrictVar x.1) hEq
    have h1 : restrictVar (f s₁).1 = s₁.1 := by
      dsimp only [f]
      split_ifs with h
      · simp [h]
      · simp
    have h2 : restrictVar (f s₂).1 = s₂.1 := by
      dsimp only [f]
      split_ifs with h
      · simp [h]
      · simp
    exact Subtype.ext (h1.symm.trans (hvar.trans h2))
  let extra : {z : Fin (3 + φ.length) → Bool // IsQuboGroundState (chancellorJ1Qubo φ) z} :=
    ⟨combineVar σ₀ (fun _ ↦ true), hJ1_both true⟩
  have hextra : extra ∉ Set.range f := by
    rintro ⟨s, hs⟩
    have hvar : restrictVar (f s).1 = σ₀ := by
      have := congrArg (fun x ↦ restrictVar x.1) hs
      simpa [extra] using this
    have hs_eq : s.1 = σ₀ := by
      dsimp only [f] at hvar
      split_ifs at hvar with h
      · exact h
      · simpa using hvar
    have haux := congrArg (fun x ↦ restrictAux x.1 ⟨0, by simp [φ]⟩) hs
    simp [f, hs_eq, extra] at haux
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card {σ : Fin 3 → Bool // φ.toCNF.eval σ = true} ≤
      (Finset.univ.erase extra).card := by
    have hmap : ∀ s, f s ∈ Finset.univ.erase extra := by
      intro s
      rw [Finset.mem_erase]
      refine ⟨fun h ↦ hextra ⟨s, h⟩, Finset.mem_univ _⟩
    calc
      Fintype.card {σ : Fin 3 → Bool // φ.toCNF.eval σ = true}
          = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (Finset.univ.erase extra).card := Finset.card_le_card fun y hy ↦ by
            obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hy
            exact hmap s
  have hlt : (Finset.univ.erase extra).card <
      Fintype.card {z : Fin (3 + φ.length) → Bool // IsQuboGroundState (chancellorJ1Qubo φ) z} := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ extra), Finset.card_univ]
    exact Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨extra⟩) Nat.zero_lt_one
  exact lt_of_le_of_lt hle hlt

/-- Joint non-vacuity witness for `ChancellorJ1` and `ChancellorJ5` on the paper's 5-variable,
4-clause example formula `Φ₀` (Eq. (1)). -/
theorem chancellor_examplePhi0_nonvacuity :
    (∃ z : Fin (5 + examplePhi0.length) → Bool,
        IsQuboGroundState (chancellorJ1Qubo examplePhi0) z ∧
        examplePhi0.toCNF.eval (restrictVar z) = true) ∧
      (∃ z : Fin (5 + examplePhi0.length) → Bool,
        IsQuboGroundState (chancellorJ5Qubo examplePhi0) z ∧
        examplePhi0.toCNF.eval (restrictVar z) = true) := by
  constructor
  · obtain ⟨z, hz⟩ :=
      (chanFormulaQubo_satisfiable_iff (le_refl (1 : ℝ)) examplePhi0).mp examplePhi0_satisfiable
    have hgs := (isQuboGroundState_chanFormulaQubo_iff (le_refl (1 : ℝ)) examplePhi0
      examplePhi0_satisfiable z).mpr hz
    exact ⟨z, hgs, chanFormulaQubo_groundState_satisfies (le_refl (1 : ℝ)) examplePhi0
      examplePhi0_satisfiable hgs⟩
  · obtain ⟨z, hz⟩ :=
      (chanFormulaQubo_satisfiable_iff (by norm_num : (1 : ℝ) ≤ 5) examplePhi0).mp
        examplePhi0_satisfiable
    have hgs := (isQuboGroundState_chanFormulaQubo_iff (by norm_num : (1 : ℝ) ≤ 5) examplePhi0
      examplePhi0_satisfiable z).mpr hz
    exact ⟨z, hgs, chanFormulaQubo_groundState_satisfies (by norm_num : (1 : ℝ) ≤ 5) examplePhi0
      examplePhi0_satisfiable hgs⟩

end Papers.arxiv_2312_11645
