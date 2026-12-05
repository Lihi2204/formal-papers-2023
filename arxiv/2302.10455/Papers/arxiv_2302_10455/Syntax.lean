module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Danvy, "A Deforestation of Reducts:
   Refocusing", arXiv:2302.10455, https://arxiv.org/abs/2302.10455. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-!
# Syntax and Direct-Style Structural Operational Semantics

This module formalizes Sections 1 and 2 of Olivier Danvy,
*"A Deforestation of Reducts: Refocusing"* (`arXiv:2302.10455`,
`main.tex`, `sec:background-and-introduction` and
`sec:SOS-in-direct-style`).

## Main definitions

* `Papers.arxiv_2302_10455.Operator`: binary arithmetic operators (`add`, `sub`).
* `Papers.arxiv_2302_10455.Term`: arithmetic expressions over natural numbers.
* `Papers.arxiv_2302_10455.Value`: evaluated natural-number values, with embedding
  `termOfValue`.
* `Papers.arxiv_2302_10455.PotentialRedex`, `ContractumOrError`, `contract`:
  potential redexes and contraction with numerical-underflow errors.
* `Papers.arxiv_2302_10455.Result`, `ValueOrTermOrStuck`: evaluation and one-step
  reduction outcomes.
* `Papers.arxiv_2302_10455.reduceD`, `reduceDAlt`: direct-style leftmost-innermost
  one-step reduction and its §2 variation.
* `Papers.arxiv_2302_10455.normalizeD`: fuel-indexed direct-style normalization.

## Main results

* `Papers.arxiv_2302_10455.reduceD_eq_reduceDAlt`: equivalence of `reduceD` and `reduceDAlt`.
* `Papers.arxiv_2302_10455.numOperators_reduceD_term`: each reduction step removes one operator.
* `Papers.arxiv_2302_10455.normalizeD_terminates`: `normalizeD` terminates whenever the fuel
  exceeds the number of operators in the input term.
-/

public section

namespace Papers.arxiv_2302_10455

/-- Binary arithmetic operators (`OPERATOR`, `main.tex:168`): addition and subtraction. -/
inductive Operator : Type
  /-- Addition operator. -/
  | add : Operator
  /-- Subtraction operator. -/
  | sub : Operator
  deriving DecidableEq, Repr

/-- Arithmetic expressions over natural numbers (`TERM`, `main.tex:170`). -/
inductive Term : Type
  /-- Natural-number literal. -/
  | lit : Nat → Term
  /-- Binary operation applied to left and right subterms. -/
  | opr : Term → Operator → Term → Term
  deriving DecidableEq, Repr

/-- Evaluated values of arithmetic expressions (`VALUE`, `main.tex:172`). -/
inductive Value : Type
  /-- Natural-number value. -/
  | val : Nat → Value
  deriving DecidableEq, Repr

/-- A potential redex: an operator applied to two values (`POTENTIAL_REDEX`, `main.tex:178`). -/
inductive PotentialRedex : Type
  /-- Binary operation on two values. -/
  | opr : Value → Operator → Value → PotentialRedex
  deriving DecidableEq, Repr

/-- Outcome of attempting to contract a potential redex (`CONTRACTUM_OR_ERROR`, `main.tex:184`). -/
inductive ContractumOrError : Type
  /-- Contraction succeeded and produced a contractum term. -/
  | contractum : Term → ContractumOrError
  /-- Contraction failed with an error message (numerical underflow). -/
  | error : String → ContractumOrError
  deriving DecidableEq, Repr

/-- Result of iterating reduction to completion (`RESULT`, `main.tex:203`). -/
inductive Result : Type
  /-- Evaluation terminated in a value. -/
  | value : Value → Result
  /-- Evaluation became stuck with an error message. -/
  | error : String → Result
  deriving DecidableEq, Repr

/-- Outcome of one-step reduction (`VALUE_OR_TERM_OR_STUCK`, `main.tex:718`). -/
inductive ValueOrTermOrStuck : Type
  /-- The term is already a value (no potential redex). -/
  | value : Value → ValueOrTermOrStuck
  /-- The term reduced in one step to a next term. -/
  | term : Term → ValueOrTermOrStuck
  /-- The term is stuck at an uncontractible potential redex. -/
  | stuck : String → ValueOrTermOrStuck
  deriving DecidableEq, Repr

/-- Embed a value as a literal term (`TERM_OF_VALUE`, `main.tex:799`). -/
def termOfValue : Value → Term
  | .val n => .lit n

/-- Embed a potential redex as a term (`TERM_OF_POTENTIAL_REDEX`, `main.tex:1132`). -/
def termOfPotentialRedex : PotentialRedex → Term
  | .opr v₁ op v₂ => .opr (termOfValue v₁) op (termOfValue v₂)

private def decimalDigit (d : Nat) : Char :=
  match d with
  | 0 => '0'
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'
  | 4 => '4'
  | 5 => '5'
  | 6 => '6'
  | 7 => '7'
  | 8 => '8'
  | _ => '9'

private def natToDecimalChars (n : Nat) : List Char :=
  if n < 10 then
    [decimalDigit n]
  else
    natToDecimalChars (n / 10) ++ [decimalDigit (n % 10)]
termination_by n

/-- Format the numerical underflow error message for a subtraction deficit `k`
(`main.tex:230`). -/
def underflowMessage (k : Nat) : String :=
  "numerical underflow: -" ++ String.ofList (natToDecimalChars k)

/-- Concrete formatting check for deficit `9` (`main.tex:230`). -/
theorem underflowMessage_nine : underflowMessage 9 = "numerical underflow: -9" := by
  rw [underflowMessage, natToDecimalChars]
  have hlt : (9 : Nat) < 10 := by omega
  simp only [hlt, ↓reduceIte, decimalDigit]
  decide

/-- Contract a potential redex (`CONTRACT`, `main.tex:196`).
Subtraction of a larger subtrahend from a smaller minuend fails with a numerical underflow
error message matching Section 1.2 (`main.tex:230`). -/
def contract : PotentialRedex → ContractumOrError
  | .opr (.val n₁) .add (.val n₂) => .contractum (.lit (n₁ + n₂))
  | .opr (.val n₁) .sub (.val n₂) =>
    if n₁ < n₂ then
      .error (underflowMessage (n₂ - n₁))
    else
      .contractum (.lit (n₁ - n₂))

/-- Number of binary operator occurrences in a term (`main.tex:818-824`). -/
def numOperators : Term → Nat
  | .lit _ => 0
  | .opr t₁ _ t₂ => 1 + numOperators t₁ + numOperators t₂

/-- Direct-style leftmost-innermost one-step reduction (`REDUCE_D`, `main.tex:801`). -/
def reduceD : Term → ValueOrTermOrStuck
  | .lit n => .value (.val n)
  | .opr t₁ op t₂ =>
    match reduceD t₁ with
    | .stuck s => .stuck s
    | .term t₁' => .term (.opr t₁' op t₂)
    | .value v₁ =>
      match reduceD t₂ with
      | .stuck s => .stuck s
      | .term t₂' => .term (.opr (termOfValue v₁) op t₂')
      | .value v₂ =>
        match contract (.opr v₁ op v₂) with
        | .contractum t' => .term t'
        | .error s => .stuck s

/-- Variation of `reduceD` returning `Opr t₁ op t₂'` instead of `Opr (termOfValue v₁) op t₂'`
(`main.tex:804-807`). -/
def reduceDAlt : Term → ValueOrTermOrStuck
  | .lit n => .value (.val n)
  | .opr t₁ op t₂ =>
    match reduceDAlt t₁ with
    | .stuck s => .stuck s
    | .term t₁' => .term (.opr t₁' op t₂)
    | .value v₁ =>
      match reduceDAlt t₂ with
      | .stuck s => .stuck s
      | .term t₂' => .term (.opr t₁ op t₂')
      | .value v₂ =>
        match contract (.opr v₁ op v₂) with
        | .contractum t' => .term t'
        | .error s => .stuck s

/-- Fuel-indexed direct-style normalization (`NORMALIZE_D`, `main.tex:815`). -/
def normalizeD : Nat → Term → Option Result
  | 0, _ => none
  | fuel + 1, t =>
    match reduceD t with
    | .value v => some (.value v)
    | .term t' => normalizeD fuel t'
    | .stuck s => some (.error s)

@[simp]
theorem termOfValue_val (n : Nat) : termOfValue (.val n) = .lit n := by rfl

@[simp]
theorem termOfPotentialRedex_opr (v₁ : Value) (op : Operator) (v₂ : Value) :
    termOfPotentialRedex (.opr v₁ op v₂) = .opr (termOfValue v₁) op (termOfValue v₂) := by rfl

@[simp]
theorem contract_add (n₁ n₂ : Nat) :
    contract (.opr (.val n₁) .add (.val n₂)) = .contractum (.lit (n₁ + n₂)) := by rfl

/-- Subtracting a larger natural number from a smaller one produces an underflow error. -/
theorem contract_sub_of_lt {n₁ n₂ : Nat} (h : n₁ < n₂) :
    contract (.opr (.val n₁) .sub (.val n₂)) = .error (underflowMessage (n₂ - n₁)) := by
  simp [contract, h]

/-- Subtracting a natural number no larger than the minuend produces a literal contractum. -/
theorem contract_sub_of_le {n₁ n₂ : Nat} (h : n₂ ≤ n₁) :
    contract (.opr (.val n₁) .sub (.val n₂)) = .contractum (.lit (n₁ - n₂)) := by
  have hlt : ¬ n₁ < n₂ := Nat.not_lt.mpr h
  simp [contract, hlt]

@[simp]
theorem numOperators_lit (n : Nat) : numOperators (.lit n) = 0 := by rfl

@[simp]
theorem numOperators_opr (t₁ : Term) (op : Operator) (t₂ : Term) :
    numOperators (.opr t₁ op t₂) = 1 + numOperators t₁ + numOperators t₂ := by rfl

@[simp]
theorem numOperators_termOfValue (v : Value) : numOperators (termOfValue v) = 0 := by
  cases v
  rfl

/-- Every contractum produced by `contract` is a literal, so it contains zero operators. -/
theorem numOperators_eq_zero_of_contract_eq_contractum {pr : PotentialRedex} {c : Term}
    (h : contract pr = .contractum c) : numOperators c = 0 := by
  cases pr with
  | opr v₁ op v₂ =>
    cases v₁ with
    | val n₁ =>
      cases v₂ with
      | val n₂ =>
        cases op with
        | add =>
          cases h
          rfl
        | sub =>
          by_cases hlt : n₁ < n₂
          · rw [contract_sub_of_lt hlt] at h
            cases h
          · rw [contract_sub_of_le (Nat.le_of_not_lt hlt)] at h
            cases h
            rfl

@[simp]
theorem reduceD_lit (n : Nat) : reduceD (.lit n) = .value (.val n) := by rfl

@[simp]
theorem reduceD_termOfValue (v : Value) : reduceD (termOfValue v) = .value v := by
  cases v
  rfl

/-- Unfolding equation for `reduceD` on an operation term. -/
theorem reduceD_opr (t₁ : Term) (op : Operator) (t₂ : Term) :
    reduceD (.opr t₁ op t₂) =
      match reduceD t₁ with
      | .stuck s => .stuck s
      | .term t₁' => .term (.opr t₁' op t₂)
      | .value v₁ =>
        match reduceD t₂ with
        | .stuck s => .stuck s
        | .term t₂' => .term (.opr (termOfValue v₁) op t₂')
        | .value v₂ =>
          match contract (.opr v₁ op v₂) with
          | .contractum t' => .term t'
          | .error s => .stuck s := by rfl

/-- If `reduceD t` yields a value `v`, then `t` is the literal term `termOfValue v`. -/
theorem eq_termOfValue_of_reduceD_eq_value {t : Term} {v : Value}
    (h : reduceD t = .value v) : t = termOfValue v := by
  cases t with
  | lit n =>
    simp only [reduceD_lit, ValueOrTermOrStuck.value.injEq] at h
    rw [← h]
    rfl
  | opr t₁ op t₂ =>
    rw [reduceD_opr] at h
    cases h₁ : reduceD t₁ with
    | stuck s => simp only [h₁] at h; cases h
    | term t₁' => simp only [h₁] at h; cases h
    | value v₁ =>
      simp only [h₁] at h
      cases h₂ : reduceD t₂ with
      | stuck s => simp only [h₂] at h; cases h
      | term t₂' => simp only [h₂] at h; cases h
      | value v₂ =>
        simp only [h₂] at h
        cases hc : contract (.opr v₁ op v₂) with
        | contractum t' => simp only [hc] at h; cases h
        | error s => simp only [hc] at h; cases h

/-- Equivalence between `reduceD` and its §2 variation `reduceDAlt` (`main.tex:804-807`). -/
theorem reduceD_eq_reduceDAlt (t : Term) : reduceD t = reduceDAlt t := by
  induction t with
  | lit n => rfl
  | opr t₁ op t₂ ih₁ ih₂ =>
    simp only [reduceD, reduceDAlt, ← ih₁, ← ih₂]
    cases h₁ : reduceD t₁ with
    | stuck s => rfl
    | term t₁' => rfl
    | value v₁ =>
      have ht₁ : t₁ = termOfValue v₁ := eq_termOfValue_of_reduceD_eq_value h₁
      cases reduceD t₂ with
      | stuck s => rfl
      | term t₂' => rw [ht₁]
      | value v₂ => rfl

/-- Each direct-style reduction step eliminates strictly one operator (`main.tex:818-819`). -/
theorem numOperators_reduceD_term {t t' : Term} (h : reduceD t = .term t') :
    numOperators t = numOperators t' + 1 := by
  induction t generalizing t' with
  | lit n =>
    simp only [reduceD_lit] at h
    cases h
  | opr t₁ op t₂ ih₁ ih₂ =>
    rw [reduceD_opr] at h
    cases h₁ : reduceD t₁ with
    | stuck s => simp only [h₁] at h; cases h
    | term t₁' =>
      simp only [h₁] at h
      cases h
      have hstep := ih₁ h₁
      simp only [numOperators_opr]
      omega
    | value v₁ =>
      simp only [h₁] at h
      have ht₁ : t₁ = termOfValue v₁ := eq_termOfValue_of_reduceD_eq_value h₁
      cases h₂ : reduceD t₂ with
      | stuck s => simp only [h₂] at h; cases h
      | term t₂' =>
        simp only [h₂] at h
        cases h
        have hstep := ih₂ h₂
        simp only [numOperators_opr, ht₁, numOperators_termOfValue]
        omega
      | value v₂ =>
        simp only [h₂] at h
        have ht₂ : t₂ = termOfValue v₂ := eq_termOfValue_of_reduceD_eq_value h₂
        cases hc : contract (.opr v₁ op v₂) with
        | error s => simp only [hc] at h; cases h
        | contractum c =>
          simp only [hc] at h
          cases h
          have hc0 := numOperators_eq_zero_of_contract_eq_contractum hc
          simp only [numOperators_opr, ht₁, ht₂, numOperators_termOfValue, hc0]

@[simp]
theorem normalizeD_zero (t : Term) : normalizeD 0 t = none := by rfl

/-- Unfolding equation for `normalizeD` with positive fuel. -/
theorem normalizeD_succ (fuel : Nat) (t : Term) :
    normalizeD (fuel + 1) t =
      match reduceD t with
      | .value v => some (.value v)
      | .term t' => normalizeD fuel t'
      | .stuck s => some (.error s) := by rfl

/-- Direct-style normalization terminates whenever the fuel is strictly larger than the
number of operators in `t` (`NORMALIZE_D_TERMINATES`, `main.tex:824`). -/
theorem normalizeD_terminates (t : Term) (fuel : Nat) (hfuel : numOperators t < fuel) :
    ∃ r : Result, normalizeD fuel t = some r := by
  induction fuel generalizing t with
  | zero => omega
  | succ fuel ih =>
    rw [normalizeD_succ]
    cases hr : reduceD t with
    | value v => exact ⟨.value v, rfl⟩
    | stuck s => exact ⟨.error s, rfl⟩
    | term t' =>
      have hdrop := numOperators_reduceD_term hr
      exact ih t' (by omega)

/-- Once `normalizeD` produces a result, increasing the fuel preserves that exact result. -/
theorem normalizeD_mono {fuel fuel' : Nat} {t : Term} {r : Result}
    (h : normalizeD fuel t = some r) (hle : fuel ≤ fuel') :
    normalizeD fuel' t = some r := by
  induction fuel generalizing fuel' t with
  | zero =>
    simp only [normalizeD_zero] at h
    cases h
  | succ fuel ih =>
    cases fuel' with
    | zero => omega
    | succ fuel' =>
      rw [normalizeD_succ] at h ⊢
      cases hr : reduceD t with
      | value v =>
        rw [hr] at h
        exact h
      | stuck s =>
        rw [hr] at h
        exact h
      | term t' =>
        rw [hr] at h
        exact ih h (Nat.le_of_succ_le_succ hle)

/-- Any two fuel budgets strictly larger than `numOperators t` yield the same normalization
result. -/
theorem normalizeD_eq_of_gt {t : Term} {fuel₁ fuel₂ : Nat}
    (h₁ : numOperators t < fuel₁) (h₂ : numOperators t < fuel₂) :
    normalizeD fuel₁ t = normalizeD fuel₂ t := by
  rcases normalizeD_terminates t (numOperators t + 1) (Nat.lt_succ_self _) with ⟨r, hr⟩
  rw [normalizeD_mono hr h₁, normalizeD_mono hr h₂]

end Papers.arxiv_2302_10455
