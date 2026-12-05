module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Heisinger, Irfansha Shaik,
   Martina Seidl, Jaco van de Pol, "Search-Space Pruning with Int-Splits for Faster QBF
   Solving", arXiv:2304.08308, https://arxiv.org/abs/2304.08308. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.CNF.Restrict
public import CslibFrontier.Logics.Propositional.QBF
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for QBFs with Int-Splits (`arXiv:2304.08308`)

This module formalizes the foundational syntax and semantics of quantified Boolean formulas (QBFs)
in prenex conjunctive normal form (PCNF) extended with integer-split annotations (*int-splits*),
following Sections 2–4 of Heisinger, Shaik, Seidl, and van de Pol, *"Search-Space Pruning with
Int-Splits for Faster QBF Solving"* (`arXiv:2304.08308`).

All propositional and bit-vector carriers reuse `Cslib.Logic.PL` (`CNF`, `Clause`, `Literal`,
`CNF.restrict`, `CNF.restrictList`, `QBF`) and `Cslib.BitString` (`BitString`, `binaryValue`)
from `CslibFrontier`.

## Main definitions

* `Papers.arxiv_2304_08308.Quantifier`: Boolean quantifiers `∀` and `∃` (`main.tex:210`).
* `Papers.arxiv_2304_08308.PCNF`: Prenex CNF QBFs and their `{0, 1}` semantics `PCNF.eval`
  (`main.tex:208-245`).
* `Papers.arxiv_2304_08308.IntSplitConstraint`: Domain constraints `< v`, `> v` (`v ∈ ℕ+`),
  `= V`, and `⊤` (`main.tex:286-290`).
* `Papers.arxiv_2304_08308.AnnotatedQuantifier`: Annotated quantifier `Q(x⃗)_c` with accounted
  and unaccounted bit-vector expansions (`main.tex:281-305`, `362-380`).
* `Papers.arxiv_2304_08308.IntSplitQBF`: Syntax (`main.tex:281-292`), well-formedness,
  `{0, 1}`-valued semantics `IntSplitQBF.eval` (`main.tex:306-334`), and `CorrectIntSplits`
  (Assumption 1, `main.tex:343-350`).
* `Papers.arxiv_2304_08308.IntSplitQBF.IsAccountedExpansion` and
  `Papers.arxiv_2304_08308.IntSplitQBF.IsUnaccountedExpansion`: Accounted and unaccounted
  expansions (Definition, `main.tex:362-370`).
* `Papers.arxiv_2304_08308.AnnotatedQuantifier.efficiency`: Int-split efficiency `η = u / s`
  (Definition `def:int-split-efficiency`, `main.tex:562-569`).
-/

public section

namespace Papers.arxiv_2304_08308

open Cslib
open Cslib.Logic.PL
open Cslib.BitString

/-! ### Section 2: Quantifiers and PCNF QBFs (`main.tex:205-252`) -/

/-- A Boolean quantifier, either universal (`∀`) or existential (`∃`) (`main.tex:210`). -/
inductive Quantifier where
  /-- Universal quantifier `∀`. -/
  | all
  /-- Existential quantifier `∃`. -/
  | ex
  deriving DecidableEq, Repr

/-- A quantified Boolean formula in prenex conjunctive normal form (PCNF) `Q₁x₁ … Qₙxₙ. φ`
over variables of type `V` (`main.tex:208-220`). -/
@[ext]
structure PCNF (V : Type*) where
  /-- Quantifier prefix `Q₁x₁ … Qₙxₙ`, outermost quantifier first. -/
  qprefix : List (Quantifier × V)
  /-- Propositional matrix `φ` in CNF (`Cslib.Logic.PL.CNF`). -/
  matrix : CNF V

namespace PCNF

variable {V : Type*}

/-- Embed a PCNF prefix and CNF matrix into `Cslib.Logic.PL.QBF`. -/
def toQBFPrefix : List (Quantifier × V) → QBF V → QBF V
  | [], ψ => ψ
  | (.all, x) :: rest, ψ => QBF.all x (toQBFPrefix rest ψ)
  | (.ex, x) :: rest, ψ => QBF.ex x (toQBFPrefix rest ψ)

/-- Embed a PCNF QBF into `Cslib.Logic.PL.QBF`. -/
def toQBF (Φ : PCNF V) : QBF V :=
  toQBFPrefix Φ.qprefix (QBF.ofCNF Φ.matrix)

@[simp]
theorem toQBFPrefix_nil (ψ : QBF V) : toQBFPrefix [] ψ = ψ := by
  rw [toQBFPrefix]

@[simp]
theorem toQBFPrefix_cons_all (x : V) (rest : List (Quantifier × V)) (ψ : QBF V) :
    toQBFPrefix ((.all, x) :: rest) ψ = QBF.all x (toQBFPrefix rest ψ) := by
  rw [toQBFPrefix]

@[simp]
theorem toQBFPrefix_cons_ex (x : V) (rest : List (Quantifier × V)) (ψ : QBF V) :
    toQBFPrefix ((.ex, x) :: rest) ψ = QBF.ex x (toQBFPrefix rest ψ) := by
  rw [toQBFPrefix]

/-- Unfolding `PCNF.toQBF` on a structured formula. -/
theorem toQBF_mk (qs : List (Quantifier × V)) (φ : CNF V) :
    (PCNF.mk qs φ).toQBF = toQBFPrefix qs (QBF.ofCNF φ) := by
  rw [toQBF]

/-- Variables bound by the PCNF prefix. -/
def boundVars (Φ : PCNF V) : List V :=
  Φ.qprefix.map Prod.snd

/-- `boundVars` extracts the variable list of the prefix. -/
theorem boundVars_eq (Φ : PCNF V) : Φ.boundVars = Φ.qprefix.map Prod.snd := by
  rw [boundVars]

/-- A PCNF formula is closed if every variable occurring in its matrix is quantified in the prefix
(`main.tex:243-244`). -/
def Closed (Φ : PCNF V) : Prop :=
  ∀ v ∈ Φ.matrix.vars, v ∈ Φ.boundVars

/-- Characterization of `PCNF.Closed`. -/
theorem closed_iff (Φ : PCNF V) : Φ.Closed ↔ ∀ v ∈ Φ.matrix.vars, v ∈ Φ.boundVars :=
  Iff.rfl

/-- Standard `{0, 1}`-valued QBF interpretation `ν` defined by recursive variable substitution
and simplification (`main.tex:232-242`). -/
def evalPrefix [DecidableEq V] : List (Quantifier × V) → CNF V → ℕ
  | [], φ => if φ.eval (fun _ ↦ false) then 1 else 0
  | (.all, x) :: rest, φ =>
      evalPrefix rest (φ.restrict x false) * evalPrefix rest (φ.restrict x true)
  | (.ex, x) :: rest, φ =>
      if 1 ≤ evalPrefix rest (φ.restrict x false) + evalPrefix rest (φ.restrict x true)
      then 1 else 0

/-- Standard `{0, 1}`-valued interpretation `ν(Φ)` of a PCNF formula (`main.tex:232-242`). -/
def eval [DecidableEq V] (Φ : PCNF V) : ℕ :=
  evalPrefix Φ.qprefix Φ.matrix

@[simp]
theorem evalPrefix_nil [DecidableEq V] (φ : CNF V) :
    evalPrefix [] φ = if φ.eval (fun _ ↦ false) then 1 else 0 := by
  rw [evalPrefix]

@[simp]
theorem evalPrefix_cons_all [DecidableEq V] (x : V) (rest : List (Quantifier × V)) (φ : CNF V) :
    evalPrefix ((.all, x) :: rest) φ =
      evalPrefix rest (φ.restrict x false) * evalPrefix rest (φ.restrict x true) := by
  rw [evalPrefix]

@[simp]
theorem evalPrefix_cons_ex [DecidableEq V] (x : V) (rest : List (Quantifier × V)) (φ : CNF V) :
    evalPrefix ((.ex, x) :: rest) φ =
      if 1 ≤ evalPrefix rest (φ.restrict x false) + evalPrefix rest (φ.restrict x true)
      then 1 else 0 := by
  rw [evalPrefix]

/-- `PCNF.eval` evaluates the prefix over the matrix. -/
theorem eval_eq_evalPrefix [DecidableEq V] (Φ : PCNF V) :
    Φ.eval = evalPrefix Φ.qprefix Φ.matrix := by
  rw [eval]

/-- `evalPrefix` always returns a truth value in `{0, 1}`. -/
theorem evalPrefix_eq_zero_or_one [DecidableEq V] (qs : List (Quantifier × V)) (φ : CNF V) :
    evalPrefix qs φ = 0 ∨ evalPrefix qs φ = 1 := by
  induction qs generalizing φ with
  | nil =>
      simp only [evalPrefix_nil]
      split_ifs <;> simp
  | cons hd rest ih =>
      rcases hd with ⟨q, x⟩
      cases q with
      | all =>
          simp only [evalPrefix_cons_all]
          rcases ih (φ.restrict x false) with h0 | h0 <;>
            rcases ih (φ.restrict x true) with h1 | h1 <;>
            simp [h0, h1]
      | ex =>
          simp only [evalPrefix_cons_ex]
          split_ifs <;> simp

/-- `evalPrefix` is at most `1`. -/
theorem evalPrefix_le_one [DecidableEq V] (qs : List (Quantifier × V)) (φ : CNF V) :
    evalPrefix qs φ ≤ 1 := by
  rcases evalPrefix_eq_zero_or_one qs φ with h | h <;> omega

end PCNF

/-! ### Section 3: Syntax and Semantics of QBFs with Int-Splits (`main.tex:253-380`) -/

/-- Domain constraints `c ∈ {< v, > v, = V, ⊤}` for annotated quantifiers (`main.tex:286-290`).
Here `v : ℕ+` is a positive natural number and `V` is a finite set of bit-vectors. -/
inductive IntSplitConstraint where
  /-- Strict upper bound `< v` on the integer value `⟨t⟩` (`v ∈ ℕ+`). -/
  | lt (v : ℕ+)
  /-- Strict lower bound `> v` on the integer value `⟨t⟩` (`v ∈ ℕ+`). -/
  | gt (v : ℕ+)
  /-- Explicit finite set `= V` of permitted bit-vectors. -/
  | eqSet (S : Finset (List Bool))
  /-- Unrestricted domain `⊤`. -/
  | top
  deriving DecidableEq

namespace IntSplitConstraint

/-- Boolean satisfaction of a constraint `c` by a bit-vector `bs` (most significant bit first,
using `Cslib.BitString.binaryValue` for `⟨bs⟩`, `main.tex:274-276, 311-333`). -/
def sat : IntSplitConstraint → List Bool → Bool
  | .lt v, bs => decide (binaryValue bs < (v : ℕ))
  | .gt v, bs => decide ((v : ℕ) < binaryValue bs)
  | .eqSet S, bs => decide (bs ∈ S)
  | .top, _ => true

@[simp]
theorem sat_lt (v : ℕ+) (bs : List Bool) :
    (IntSplitConstraint.lt v).sat bs = decide (binaryValue bs < (v : ℕ)) := by
  rw [sat]

@[simp]
theorem sat_gt (v : ℕ+) (bs : List Bool) :
    (IntSplitConstraint.gt v).sat bs = decide ((v : ℕ) < binaryValue bs) := by
  rw [sat]

@[simp]
theorem sat_eqSet (S : Finset (List Bool)) (bs : List Bool) :
    (IntSplitConstraint.eqSet S).sat bs = decide (bs ∈ S) := by
  rw [sat]

@[simp]
theorem sat_top (bs : List Bool) : IntSplitConstraint.top.sat bs = true := by
  rw [sat]

end IntSplitConstraint

/-- An annotated quantifier `Q(x⃗)_c` grouping a bit-vector variable `x⃗ = (x₁, …, xₙ)` under
quantifier `Q ∈ {∀, ∃}` and domain constraint `c` (`main.tex:281-305`). -/
@[ext]
structure AnnotatedQuantifier (V : Type*) where
  /-- Quantifier kind (`∀` or `∃`). -/
  quant : Quantifier
  /-- Ordered bit-vector variable `x⃗ = (x₁, …, xₙ)`, MSB first. -/
  vars : List V
  /-- Domain constraint `c`. -/
  constraint : IntSplitConstraint

namespace AnnotatedQuantifier

variable {V : Type*}

/-- The bit-width `|x⃗|` of an annotated quantifier (`main.tex:264`). -/
def width (q : AnnotatedQuantifier V) : ℕ := q.vars.length

/-- `width` equals `vars.length`. -/
@[simp]
theorem width_eq (q : AnnotatedQuantifier V) : q.width = q.vars.length := by
  rw [width]

/-- Replace the constraint of an annotated quantifier by `⊤` (`main.tex:345-347`). -/
def stripConstraint (q : AnnotatedQuantifier V) : AnnotatedQuantifier V :=
  { q with constraint := .top }

/-- Stripping a constraint preserves the bit-vector width. -/
theorem width_stripConstraint (q : AnnotatedQuantifier V) :
    q.stripConstraint.width = q.width := by
  simp [stripConstraint]

@[simp]
theorem vars_stripConstraint (q : AnnotatedQuantifier V) :
    q.stripConstraint.vars = q.vars := by
  rw [stripConstraint]

@[simp]
theorem quant_stripConstraint (q : AnnotatedQuantifier V) :
    q.stripConstraint.quant = q.quant := by
  rw [stripConstraint]

@[simp]
theorem constraint_stripConstraint (q : AnnotatedQuantifier V) :
    q.stripConstraint.constraint = .top := by
  rw [stripConstraint]

@[simp]
theorem stripConstraint_mk (Q : Quantifier) (xs : List V) (c : IntSplitConstraint) :
    (AnnotatedQuantifier.mk Q xs c).stripConstraint = ⟨Q, xs, .top⟩ := by
  rw [stripConstraint]

@[simp]
theorem stripConstraint_stripConstraint (q : AnnotatedQuantifier V) :
    q.stripConstraint.stripConstraint = q.stripConstraint := by
  ext <;> simp

/-- Stripping an already-unrestricted quantifier leaves it unchanged. -/
theorem stripConstraint_top (Q : Quantifier) (xs : List V) :
    (AnnotatedQuantifier.mk Q xs .top).stripConstraint = ⟨Q, xs, .top⟩ := by
  rw [stripConstraint]

/-- The finite set of accounted bit-vector assignments in `S(x⃗) = BitString |x⃗|` satisfying
the constraint `c` (`main.tex:272-274, 311-333, 362-370`). -/
def accountedBitVectors (q : AnnotatedQuantifier V) : Finset (BitString q.vars.length) :=
  Finset.univ.filter (fun b ↦ q.constraint.sat (List.ofFn b) = true)

/-- The finite set of unaccounted bit-vector assignments in `S(x⃗) = BitString |x⃗|` violating
the constraint `c` (`main.tex:368-370`). -/
def unaccountedBitVectors (q : AnnotatedQuantifier V) : Finset (BitString q.vars.length) :=
  Finset.univ.filter (fun b ↦ q.constraint.sat (List.ofFn b) = false)

/-- Membership characterization for `accountedBitVectors`. -/
theorem mem_accountedBitVectors (q : AnnotatedQuantifier V) (b : BitString q.vars.length) :
    b ∈ q.accountedBitVectors ↔ q.constraint.sat (List.ofFn b) = true := by
  simp [accountedBitVectors]

/-- Membership characterization for `unaccountedBitVectors`. -/
theorem mem_unaccountedBitVectors (q : AnnotatedQuantifier V) (b : BitString q.vars.length) :
    b ∈ q.unaccountedBitVectors ↔ q.constraint.sat (List.ofFn b) = false := by
  simp [unaccountedBitVectors]

/-- Number `s` of accounted expansions (AEs) for an annotated quantifier (`main.tex:372-380,
527-528`). -/
def aeCount (q : AnnotatedQuantifier V) : ℕ :=
  q.accountedBitVectors.card

/-- Number `u` of unaccounted expansions (UEs) for an annotated quantifier (`main.tex:372-380,
528-529`). -/
def ueCount (q : AnnotatedQuantifier V) : ℕ :=
  q.unaccountedBitVectors.card

/-- `aeCount` equals the cardinality of `accountedBitVectors`. -/
theorem aeCount_eq_card (q : AnnotatedQuantifier V) :
    q.aeCount = q.accountedBitVectors.card := by
  rw [aeCount]

/-- `ueCount` equals the cardinality of `unaccountedBitVectors`. -/
theorem ueCount_eq_card (q : AnnotatedQuantifier V) :
    q.ueCount = q.unaccountedBitVectors.card := by
  rw [ueCount]

/-- Every bit-vector assignment to `x⃗` is either accounted or unaccounted, so
`s + u = 2 ^ |x⃗|` (`main.tex:528-529`). -/
theorem aeCount_add_ueCount (q : AnnotatedQuantifier V) :
    q.aeCount + q.ueCount = 2 ^ q.vars.length := by
  have hdisj : Disjoint q.accountedBitVectors q.unaccountedBitVectors := by
    rw [Finset.disjoint_left]
    intro b hb₁ hb₂
    rw [mem_accountedBitVectors] at hb₁
    rw [mem_unaccountedBitVectors] at hb₂
    simp [hb₁] at hb₂
  have hunion : q.accountedBitVectors ∪ q.unaccountedBitVectors = Finset.univ := by
    ext b
    simp only [Finset.mem_union, mem_accountedBitVectors, mem_unaccountedBitVectors,
      Finset.mem_univ, iff_true]
    cases q.constraint.sat (List.ofFn b) <;> simp
  rw [aeCount, ueCount, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ,
    Cslib.BitString.card]

/-- `u = 2 ^ |x⃗| - s` (`main.tex:528-529`). -/
theorem ueCount_eq_sub (q : AnnotatedQuantifier V) :
    q.ueCount = 2 ^ q.vars.length - q.aeCount := by
  have h := q.aeCount_add_ueCount
  omega

/-- `s ≤ 2 ^ |x⃗|`. -/
theorem aeCount_le_two_pow (q : AnnotatedQuantifier V) :
    q.aeCount ≤ 2 ^ q.vars.length := by
  have h := q.aeCount_add_ueCount
  omega

/-- `u ≤ 2 ^ |x⃗|`. -/
theorem ueCount_le_two_pow (q : AnnotatedQuantifier V) :
    q.ueCount ≤ 2 ^ q.vars.length := by
  have h := q.aeCount_add_ueCount
  omega

/-- An unrestricted annotated quantifier `Q(z⃗)_⊤` has all `2 ^ |z⃗|` bit-vectors accounted
(`main.tex:374-377`). -/
@[simp]
theorem accountedBitVectors_top (Q : Quantifier) (xs : List V) :
    (AnnotatedQuantifier.mk Q xs .top).accountedBitVectors = Finset.univ := by
  ext b
  simp [accountedBitVectors]

/-- An unrestricted annotated quantifier `Q(z⃗)_⊤` has `s = 2 ^ |z⃗|` accounted expansions
(`main.tex:374-377`). -/
@[simp]
theorem aeCount_top (Q : Quantifier) (xs : List V) :
    (AnnotatedQuantifier.mk Q xs .top).aeCount = 2 ^ xs.length := by
  rw [aeCount, accountedBitVectors_top, Finset.card_univ, Cslib.BitString.card]

/-- An unrestricted annotated quantifier `Q(z⃗)_⊤` has `u = 0` unaccounted expansions
(`main.tex:374-377`). -/
@[simp]
theorem ueCount_top (Q : Quantifier) (xs : List V) :
    (AnnotatedQuantifier.mk Q xs .top).ueCount = 0 := by
  rw [ueCount_eq_sub, aeCount_top, Nat.sub_self]

/-- Int-split efficiency `η = u / s` of an annotated quantifier (Definition
`def:int-split-efficiency`, `main.tex:562-569`). Guarded by `0 < q.aeCount` (the standing
assumption `s > 0`, `main.tex:377-380, 571-572`) in downstream theorems. -/
def efficiency (q : AnnotatedQuantifier V) : ℚ :=
  (q.ueCount : ℚ) / (q.aeCount : ℚ)

/-- Formula `η = u / s` for `efficiency`. -/
theorem efficiency_eq_div (q : AnnotatedQuantifier V) :
    q.efficiency = (q.ueCount : ℚ) / (q.aeCount : ℚ) := by
  rw [efficiency]

/-- Int-split efficiency is always nonnegative. -/
theorem efficiency_nonneg (q : AnnotatedQuantifier V) : 0 ≤ q.efficiency := by
  rw [efficiency]
  positivity

/-- An unrestricted annotated quantifier `Q(y⃗)_⊤` has efficiency `η = 0` (`main.tex:574`). -/
@[simp]
theorem efficiency_top (Q : Quantifier) (xs : List V) :
    (AnnotatedQuantifier.mk Q xs .top).efficiency = 0 := by
  simp [efficiency]

/-- Expressing `η = 2 ^ |x⃗| / s - 1` whenever `s > 0`. -/
theorem efficiency_eq_two_pow_div_sub_one (q : AnnotatedQuantifier V) (hs : 0 < q.aeCount) :
    q.efficiency = (2 ^ q.vars.length : ℚ) / (q.aeCount : ℚ) - 1 := by
  have hsum : (q.aeCount : ℚ) + (q.ueCount : ℚ) = (2 ^ q.vars.length : ℚ) := by
    exact_mod_cast q.aeCount_add_ueCount
  have hs0 : (q.aeCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  rw [efficiency]
  field_simp [hs0]
  linarith

/-- For `s > 0`, `η = 0` if and only if there are no unaccounted expansions (`u = 0`). -/
theorem efficiency_eq_zero_iff (q : AnnotatedQuantifier V) (hs : 0 < q.aeCount) :
    q.efficiency = 0 ↔ q.ueCount = 0 := by
  have hs0 : (q.aeCount : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs)
  rw [efficiency, div_eq_zero_iff]
  simp [hs0]

end AnnotatedQuantifier

/-- A quantified Boolean formula with int-splits `Q₁(x⃗₁)_{c₁} … Qₙ(x⃗ₙ)_{cₙ}. φ`
(Definition "Syntax of QBFs with Int-Splits", `main.tex:281-292`). -/
@[ext]
structure IntSplitQBF (V : Type*) where
  /-- Prefix of annotated quantifiers `Q₁(x⃗₁)_{c₁} … Qₙ(x⃗ₙ)_{cₙ}`. -/
  qprefix : List (AnnotatedQuantifier V)
  /-- Propositional matrix `φ` in CNF over the variables of the prefix. -/
  matrix : CNF V

namespace IntSplitQBF

variable {V : Type*}

/-- All Boolean variables occurring across the annotated quantifier prefix, in prefix order. -/
def boundVars (Φ : IntSplitQBF V) : List V :=
  Φ.qprefix.flatMap AnnotatedQuantifier.vars

/-- `boundVars` flattens the variable lists of the prefix. -/
theorem boundVars_eq (Φ : IntSplitQBF V) :
    Φ.boundVars = Φ.qprefix.flatMap AnnotatedQuantifier.vars := by
  rw [boundVars]

/-- Syntax well-formedness of a QBF with int-splits (`main.tex:281-292`):
(1) every bit-vector variable has size `≥ 1`,
(2) all Boolean variables across all bit-vector variables are pairwise distinct (no variable
occurs twice within a bit-vector or in two different bit-vectors), and
(3) every variable in the CNF matrix `φ` is bound by the prefix (closed formula). -/
def WellFormed (Φ : IntSplitQBF V) : Prop :=
  (∀ q ∈ Φ.qprefix, 1 ≤ q.vars.length) ∧
  Φ.boundVars.Nodup ∧
  (∀ v ∈ Φ.matrix.vars, v ∈ Φ.boundVars)

/-- Characterization of `IntSplitQBF.WellFormed`. -/
theorem wellFormed_iff (Φ : IntSplitQBF V) :
    Φ.WellFormed ↔
      (∀ q ∈ Φ.qprefix, 1 ≤ q.vars.length) ∧
      Φ.boundVars.Nodup ∧
      (∀ v ∈ Φ.matrix.vars, v ∈ Φ.boundVars) :=
  Iff.rfl

/-- Standing assumption that every annotated quantifier in the prefix has at least one accounted
expansion (`s > 0`, `main.tex:377-380, 571-572`). -/
def NonemptyAccounted (Φ : IntSplitQBF V) : Prop :=
  ∀ q ∈ Φ.qprefix, 0 < q.aeCount

/-- Characterization of `IntSplitQBF.NonemptyAccounted`. -/
theorem nonemptyAccounted_iff (Φ : IntSplitQBF V) :
    Φ.NonemptyAccounted ↔ ∀ q ∈ Φ.qprefix, 0 < q.aeCount :=
  Iff.rfl

/-- Replace all int-split constraints in `Φ` by `⊤` (`main.tex:345-347`). -/
def stripConstraints (Φ : IntSplitQBF V) : IntSplitQBF V :=
  ⟨Φ.qprefix.map AnnotatedQuantifier.stripConstraint, Φ.matrix⟩

@[simp]
theorem qprefix_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.qprefix = Φ.qprefix.map AnnotatedQuantifier.stripConstraint := by
  rw [stripConstraints]

@[simp]
theorem matrix_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.matrix = Φ.matrix := by
  rw [stripConstraints]

@[simp]
theorem boundVars_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.boundVars = Φ.boundVars := by
  simp [stripConstraints, boundVars, List.flatMap_map]

/-- Stripping all int-split constraints preserves syntactic well-formedness. -/
theorem wellFormed_stripConstraints {Φ : IntSplitQBF V} (h : Φ.WellFormed) :
    Φ.stripConstraints.WellFormed := by
  rcases h with ⟨hpos, hnd, hclosed⟩
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    simp only [qprefix_stripConstraints, List.mem_map] at hq
    rcases hq with ⟨q', hq', rfl⟩
    exact hpos q' hq'
  · simpa [boundVars_stripConstraints] using hnd
  · intro v hv
    rw [boundVars_stripConstraints]
    exact hclosed v hv

/-- Stripping all int-split constraints always produces nonempty accounted domains
(`2 ^ |x⃗| > 0`). -/
theorem nonemptyAccounted_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.NonemptyAccounted := by
  intro q hq
  simp only [qprefix_stripConstraints, List.mem_map] at hq
  rcases hq with ⟨q', _, rfl⟩
  rw [AnnotatedQuantifier.stripConstraint]
  rw [AnnotatedQuantifier.aeCount_top]
  exact Nat.two_pow_pos _

/-- Embed an annotated prefix and CNF matrix into `Cslib.Logic.PL.QBF` by forgetting constraints. -/
def toQBFPrefix : List (AnnotatedQuantifier V) → QBF V → QBF V
  | [], ψ => ψ
  | q :: rest, ψ =>
      match q.quant with
      | .all => QBF.alls q.vars (toQBFPrefix rest ψ)
      | .ex => QBF.exs q.vars (toQBFPrefix rest ψ)

/-- Underlying unconstrained `Cslib.Logic.PL.QBF` formula of `Φ`. -/
def toQBF (Φ : IntSplitQBF V) : QBF V :=
  toQBFPrefix Φ.qprefix (QBF.ofCNF Φ.matrix)

@[simp]
theorem toQBFPrefix_nil (ψ : QBF V) : toQBFPrefix [] ψ = ψ := by
  rw [toQBFPrefix]

@[simp]
theorem toQBFPrefix_cons_all (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (ψ : QBF V) :
    toQBFPrefix (⟨.all, xs, c⟩ :: rest) ψ = QBF.alls xs (toQBFPrefix rest ψ) := by
  rw [toQBFPrefix]

@[simp]
theorem toQBFPrefix_cons_ex (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (ψ : QBF V) :
    toQBFPrefix (⟨.ex, xs, c⟩ :: rest) ψ = QBF.exs xs (toQBFPrefix rest ψ) := by
  rw [toQBFPrefix]

/-- `toQBF` wraps `QBF.ofCNF Φ.matrix` in `toQBFPrefix Φ.qprefix`. -/
theorem toQBF_eq (Φ : IntSplitQBF V) :
    Φ.toQBF = toQBFPrefix Φ.qprefix (QBF.ofCNF Φ.matrix) := by
  rw [toQBF]

@[simp]
theorem toQBF_stripConstraints (Φ : IntSplitQBF V) :
    Φ.stripConstraints.toQBF = Φ.toQBF := by
  simp only [toQBF, stripConstraints]
  induction Φ.qprefix with
  | nil => rfl
  | cons q rest ih =>
      rcases q with ⟨quant, xs, c⟩
      cases quant <;> simp [AnnotatedQuantifier.stripConstraint, ih]

/-- Embed a standard PCNF QBF into `IntSplitQBF` via size-1 unrestricted bit-vector variables
(`main.tex:295-298`). -/
def ofPCNF (Φ : PCNF V) : IntSplitQBF V :=
  ⟨Φ.qprefix.map (fun p ↦ ⟨p.1, [p.2], .top⟩), Φ.matrix⟩

@[simp]
theorem qprefix_ofPCNF (Φ : PCNF V) :
    (ofPCNF Φ).qprefix = Φ.qprefix.map (fun p ↦ ⟨p.1, [p.2], .top⟩) := by
  rw [ofPCNF]

@[simp]
theorem matrix_ofPCNF (Φ : PCNF V) : (ofPCNF Φ).matrix = Φ.matrix := by
  rw [ofPCNF]

/-- Recursive `{0, 1}`-valued semantics `ν` of QBFs with int-splits, using finite sums for `∃`
and finite products for `∀` over the accounted bit-vector assignments (Definition "Semantics of
QBFs with Int-Splits", `main.tex:306-334`). -/
def evalPrefix [DecidableEq V] : List (AnnotatedQuantifier V) → CNF V → ℕ
  | [], φ => if φ.eval (fun _ ↦ false) then 1 else 0
  | q :: rest, φ =>
      match q.quant with
      | .ex =>
          if 1 ≤ ∑ b ∈ q.accountedBitVectors,
              evalPrefix rest (φ.restrictList (q.vars.zip (List.ofFn b)))
          then 1 else 0
      | .all =>
          ∏ b ∈ q.accountedBitVectors,
            evalPrefix rest (φ.restrictList (q.vars.zip (List.ofFn b)))

/-- The `{0, 1}`-valued semantics `ν(Φ)` of a QBF with int-splits (`main.tex:306-334`). -/
def eval [DecidableEq V] (Φ : IntSplitQBF V) : ℕ :=
  evalPrefix Φ.qprefix Φ.matrix

@[simp]
theorem evalPrefix_nil [DecidableEq V] (φ : CNF V) :
    evalPrefix [] φ = if φ.eval (fun _ ↦ false) then 1 else 0 := by
  rw [evalPrefix]

@[simp]
theorem evalPrefix_cons_ex [DecidableEq V] (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.ex, xs, c⟩ :: rest) φ =
      if 1 ≤ ∑ b ∈ (AnnotatedQuantifier.mk .ex xs c).accountedBitVectors,
          evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b)))
      then 1 else 0 := by
  rw [evalPrefix]

@[simp]
theorem evalPrefix_cons_all [DecidableEq V] (xs : List V) (c : IntSplitConstraint)
    (rest : List (AnnotatedQuantifier V)) (φ : CNF V) :
    evalPrefix (⟨.all, xs, c⟩ :: rest) φ =
      ∏ b ∈ (AnnotatedQuantifier.mk .all xs c).accountedBitVectors,
        evalPrefix rest (φ.restrictList (xs.zip (List.ofFn b))) := by
  rw [evalPrefix]

/-- `IntSplitQBF.eval` evaluates the annotated prefix on the CNF matrix. -/
theorem eval_eq_evalPrefix [DecidableEq V] (Φ : IntSplitQBF V) :
    Φ.eval = evalPrefix Φ.qprefix Φ.matrix := by
  rw [eval]

/-- Assumption 1 (Correctness of Int-Splits, `main.tex:343-350`): the int-splits in `Φ` are
*correct* iff `ν(Φ) = ν(Φ')`, where `Φ'` replaces every constraint in `Φ` with `⊤`. -/
def CorrectIntSplits [DecidableEq V] (Φ : IntSplitQBF V) : Prop :=
  Φ.eval = Φ.stripConstraints.eval

/-- Characterization of `CorrectIntSplits`. -/
theorem correctIntSplits_iff [DecidableEq V] (Φ : IntSplitQBF V) :
    Φ.CorrectIntSplits ↔ Φ.eval = Φ.stripConstraints.eval :=
  Iff.rfl

/-- The Boolean variables occurring in `x⃗_j` for all `j ≤ i` (`main.tex:364-365`). -/
def prefixVarsUpTo (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length) : List V :=
  (Φ.qprefix.take (i.val + 1)).flatMap AnnotatedQuantifier.vars

/-- Every variable in `x⃗_i` belongs to `prefixVarsUpTo Φ i`. -/
theorem mem_prefixVarsUpTo_of_mem_vars (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length)
    {v : V} (hv : v ∈ (Φ.qprefix[i]).vars) : v ∈ Φ.prefixVarsUpTo i := by
  rw [prefixVarsUpTo, List.mem_flatMap]
  refine ⟨Φ.qprefix[i], ?_, hv⟩
  rw [List.mem_iff_getElem]
  refine ⟨i.val, by simp, ?_⟩
  simp

/-- Accounted expansion (AE) for annotated quantifier `Q_i(x⃗_i)_{c_i}` on an assignment
`σ : X → Bool` where `X = prefixVarsUpTo Φ i` (Definition, `main.tex:362-370`). -/
def IsAccountedExpansion (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length)
    (σ : {v : V // v ∈ Φ.prefixVarsUpTo i} → Bool) : Prop :=
  (Φ.qprefix[i]).constraint.sat
    ((Φ.qprefix[i]).vars.attach.map (fun x ↦
      σ ⟨x.1, Φ.mem_prefixVarsUpTo_of_mem_vars i x.2⟩)) = true

/-- Unaccounted expansion (UE) for annotated quantifier `Q_i(x⃗_i)_{c_i}` (Definition,
`main.tex:368-370`). -/
def IsUnaccountedExpansion (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length)
    (σ : {v : V // v ∈ Φ.prefixVarsUpTo i} → Bool) : Prop :=
  ¬ Φ.IsAccountedExpansion i σ

/-- Characterization of `IsAccountedExpansion`. -/
theorem isAccountedExpansion_iff (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length)
    (σ : {v : V // v ∈ Φ.prefixVarsUpTo i} → Bool) :
    Φ.IsAccountedExpansion i σ ↔
      (Φ.qprefix[i]).constraint.sat
        ((Φ.qprefix[i]).vars.attach.map (fun x ↦
          σ ⟨x.1, Φ.mem_prefixVarsUpTo_of_mem_vars i x.2⟩)) = true :=
  Iff.rfl

/-- An assignment `σ` on `X` is an unaccounted expansion iff `c_i(σ(x⃗_i)) = false`. -/
theorem isUnaccountedExpansion_iff (Φ : IntSplitQBF V) (i : Fin Φ.qprefix.length)
    (σ : {v : V // v ∈ Φ.prefixVarsUpTo i} → Bool) :
    Φ.IsUnaccountedExpansion i σ ↔
      (Φ.qprefix[i]).constraint.sat
        ((Φ.qprefix[i]).vars.attach.map (fun x ↦
          σ ⟨x.1, Φ.mem_prefixVarsUpTo_of_mem_vars i x.2⟩)) = false := by
  simp [IsUnaccountedExpansion, IsAccountedExpansion]

end IntSplitQBF

end Papers.arxiv_2304_08308
