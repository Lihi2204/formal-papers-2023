module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Moses Ganardi, Anthony
   W. Lin, Georg Zetzsche, "Ramsey Quantifiers in Linear Arithmetics", arXiv:2311.04031,
   https://arxiv.org/abs/2311.04031. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04031.DefsBase
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Bitwise

/-!
# Linear Arithmetic Formulas, LIRA Terms, and Decomposition Carriers (`arXiv:2311.04031`)

This module defines linear expressions, atoms, first-order formulas, vector-extension helpers,
existential and Ramsey-quantifier inputs over LIA/LRA/LIRA, and separated LIRA decompositions,
building on `Papers.arxiv_2311_04031.DefsBase`.

## Main definitions

* `LinExpr`, `LinAtom`, `LIAModAtom`: sparse linear expressions with binary integer coefficients,
  order/equality atoms of LIA/LRA, and modulo-constraint atoms `≡_e` (`e > 0`).
* `FOFormula`: full first-order formulas over an atom type (for Presburger and LRA QE).
* `ExLinFormula`, `RamseyLinInput`: existential LIA/LRA formulas and Ramsey-quantifier inputs.
* `LIRATerm`, `LIRAAtom`, `ExLIRAFormula`, `RamseyLIRAInput`: terms and two-sorted existential
  formulas over `⟨ℝ; ⌊·⌋, +, <, 0, 1⟩` and `⟨ℚ; ⌊·⌋, +, <, 0, 1⟩`.
* `DecompAtom`, `ExDecompFormula`: separated Boolean combinations of LIA and LRA atoms.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Linear Expressions and Atoms for LIA and LRA -/

/-- A sparse linear expression `const + ∑ (c, v) ∈ terms, c * x_v` with integer coefficients. -/
@[ext]
structure LinExpr where
  /-- Constant term. -/
  const : ℤ
  /-- List of `(coefficient, variable index)` pairs. -/
  terms : List (ℤ × ℕ)
  deriving DecidableEq, Repr

namespace LinExpr

/-- Evaluation of a `LinExpr` over any ring `R`. -/
@[expose] def eval {R : Type*} [Ring R] (val : ℕ → R) (e : LinExpr) : R :=
  (e.const : R) + (e.terms.map fun p => (p.1 : R) * val p.2).sum

/-- Zero linear expression. -/
@[expose, simps] def zero : LinExpr := ⟨0, []⟩

/-- Constant linear expression. -/
@[expose, simps] def ofConst (c : ℤ) : LinExpr := ⟨c, []⟩

/-- Single variable `x_v`. -/
@[expose, simps] def var (v : ℕ) : LinExpr := ⟨0, [(1, v)]⟩

/-- Single scaled variable `c * x_v`. -/
@[expose, simps] def single (c : ℤ) (v : ℕ) : LinExpr := ⟨0, [(c, v)]⟩

/-- Negation `-e`. -/
@[expose, simps] def neg (e : LinExpr) : LinExpr :=
  ⟨-e.const, e.terms.map fun p => (-p.1, p.2)⟩

/-- Addition `e₁ + e₂`. -/
@[expose, simps] def add (e₁ e₂ : LinExpr) : LinExpr :=
  ⟨e₁.const + e₂.const, e₁.terms ++ e₂.terms⟩

/-- Subtraction `e₁ - e₂`. -/
@[expose, simps!] def sub (e₁ e₂ : LinExpr) : LinExpr :=
  e₁.add e₂.neg

/-- Scalar multiplication `c * e`. -/
@[expose, simps] def smul (c : ℤ) (e : LinExpr) : LinExpr :=
  ⟨c * e.const, e.terms.map fun p => (c * p.1, p.2)⟩

/-- Variable renaming in a linear expression. -/
@[expose, simps] def rename (f : ℕ → ℕ) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.map fun p => (p.1, f p.2)⟩

/-- Size of a `LinExpr` (binary length of constants/coefficients, length 1 per variable). -/
@[expose] def size (e : LinExpr) : ℕ :=
  (e.const.natAbs.size + 1) + (e.terms.map fun p => p.1.natAbs.size + 2).sum

@[simp]
theorem eval_zero {R : Type*} [Ring R] (val : ℕ → R) : zero.eval val = 0 := by
  simp [zero, eval]

@[simp]
theorem eval_ofConst {R : Type*} [Ring R] (val : ℕ → R) (c : ℤ) :
    (ofConst c).eval val = (c : R) := by
  simp [ofConst, eval]

@[simp]
theorem eval_var {R : Type*} [Ring R] (val : ℕ → R) (v : ℕ) : (var v).eval val = val v := by
  simp [var, eval]

@[simp]
theorem eval_single {R : Type*} [Ring R] (val : ℕ → R) (c : ℤ) (v : ℕ) :
    (single c v).eval val = (c : R) * val v := by
  simp [single, eval]

@[simp]
theorem eval_neg {R : Type*} [Ring R] (val : ℕ → R) (e : LinExpr) :
    e.neg.eval val = -e.eval val := by
  simp only [neg, eval, Int.cast_neg, List.map_map]
  have hsum : (e.terms.map ((fun p : ℤ × ℕ => (p.1 : R) * val p.2) ∘
      fun p : ℤ × ℕ => (-p.1, p.2))).sum =
      -(e.terms.map fun p : ℤ × ℕ => (p.1 : R) * val p.2).sum := by
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, Function.comp_apply, Int.cast_neg, neg_mul, List.sum_cons, ih]
      abel
  rw [hsum]
  abel

@[simp]
theorem eval_add {R : Type*} [Ring R] (val : ℕ → R) (e₁ e₂ : LinExpr) :
    (e₁.add e₂).eval val = e₁.eval val + e₂.eval val := by
  simp only [add, eval, Int.cast_add, List.map_append, List.sum_append]
  abel

@[simp]
theorem eval_sub {R : Type*} [Ring R] (val : ℕ → R) (e₁ e₂ : LinExpr) :
    (e₁.sub e₂).eval val = e₁.eval val - e₂.eval val := by
  simp [sub, sub_eq_add_neg]

@[simp]
theorem eval_smul {R : Type*} [Ring R] (val : ℕ → R) (c : ℤ) (e : LinExpr) :
    (e.smul c).eval val = (c : R) * e.eval val := by
  simp only [smul, eval, Int.cast_mul, List.map_map]
  have hsum : (e.terms.map ((fun p : ℤ × ℕ => (p.1 : R) * val p.2) ∘
      fun p : ℤ × ℕ => (c * p.1, p.2))).sum =
      (c : R) * (e.terms.map fun p : ℤ × ℕ => (p.1 : R) * val p.2).sum := by
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      simp only [List.map_cons, Function.comp_apply, Int.cast_mul, List.sum_cons, ih, mul_add,
        mul_assoc]
  rw [hsum, mul_add]

@[simp]
theorem eval_rename {R : Type*} [Ring R] (f : ℕ → ℕ) (val : ℕ → R) (e : LinExpr) :
    (e.rename f).eval val = e.eval (val ∘ f) := by
  simp [rename, eval, List.map_map, Function.comp_def]

/-- Total coefficient of variable `v` in `e`. -/
@[expose] def coeff (e : LinExpr) (v : ℕ) : ℤ :=
  ((e.terms.filter (fun p => p.2 == v)).map Prod.fst).sum

/-- Filtering terms of `e` preserves additive decomposition. -/
theorem eval_eq_const_add_filter {R : Type*} [Ring R] (val : ℕ → R)
    (e : LinExpr) (p : ℤ × ℕ → Bool) :
    e.eval val = (e.const : R) +
      ((e.terms.filter p).map fun q => (q.1 : R) * val q.2).sum +
      ((e.terms.filter (fun q => !p q)).map fun q => (q.1 : R) * val q.2).sum := by
  simp only [eval]
  have hsplit : ∀ l : List (ℤ × ℕ),
      (l.map fun q => (q.1 : R) * val q.2).sum =
      ((l.filter p).map fun q => (q.1 : R) * val q.2).sum +
      ((l.filter (fun q => !p q)).map fun q => (q.1 : R) * val q.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q rest ih =>
      by_cases hp : p q = true
      · simp only [List.filter_cons, hp, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          List.map_cons, List.sum_cons, ih]
        abel
      · have hpf : p q = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          List.map_cons, List.sum_cons, ih]
        abel
  rw [hsplit e.terms, add_assoc]

/-- Evaluating a `LinExpr` equals evaluating its grouped coefficients over any finite range
containing all occurring variable indices. -/
theorem eval_eq_const_add_sum_fin {R : Type*} [Ring R] {n : ℕ} (val : ℕ → R) (e : LinExpr)
    (hbound : ∀ p ∈ e.terms, p.2 < n) :
    e.eval val = (e.const : R) + ∑ i : Fin n, (e.coeff i.val : R) * val i.val := by
  rcases e with ⟨c, terms⟩
  simp only [eval, coeff] at hbound ⊢
  congr 1
  induction terms with
  | nil => simp
  | cons p rest ih =>
    have hp : p.2 < n := hbound p (by simp)
    have hrest : ∀ q ∈ rest, q.2 < n := fun q hq => hbound q (by simp [hq])
    simp only [List.map_cons, List.sum_cons, ih hrest]
    have hfilt : ∀ i : Fin n,
        (((p :: rest).filter (fun q => q.2 == i.val)).map Prod.fst).sum =
        (if p.2 = i.val then p.1 else 0) +
        ((rest.filter (fun q => q.2 == i.val)).map Prod.fst).sum := by
      intro i
      by_cases hpi : p.2 = i.val
      · simp [hpi]
      · simp [hpi]
    simp_rw [hfilt]
    push_cast
    simp_rw [add_mul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨p.2, hp⟩]
    · simp
    · intro b _ hb
      have hne : p.2 ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- `LinExpr.eval` commutes with any ring homomorphism. -/
theorem map_eval {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (val : ℕ → R) (e : LinExpr) :
    f (e.eval val) = e.eval (f ∘ val) := by
  simp only [eval, map_add, map_intCast]
  congr 1
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    simp [List.map_cons, List.sum_cons, map_add, map_mul, map_intCast, ih]

/-- Every `LinExpr` has size at least `1`. -/
theorem one_le_size (e : LinExpr) : 1 ≤ e.size := by
  simp only [size]; omega

/-- Negation preserves size. -/
@[simp]
theorem size_neg (e : LinExpr) : e.neg.size = e.size := by
  simp [neg, size, List.map_map, Function.comp_def]

/-- Renaming preserves size. -/
@[simp]
theorem size_rename (f : ℕ → ℕ) (e : LinExpr) : (e.rename f).size = e.size := by
  simp [rename, size, List.map_map, Function.comp_def]

/-- Explicit formula for `LinExpr.eval`. -/
theorem eval_eq_const_add_sum {R : Type*} [Ring R] (val : ℕ → R) (e : LinExpr) :
    e.eval val = (e.const : R) + (e.terms.map fun p => (p.1 : R) * val p.2).sum := rfl

@[simp]
theorem eval_mk {R : Type*} [Ring R] (val : ℕ → R) (c : ℤ) (ts : List (ℤ × ℕ)) :
    (LinExpr.mk c ts).eval val = (c : R) + (ts.map fun p => (p.1 : R) * val p.2).sum := rfl

/-- Explicit formula for `LinExpr.size`. -/
theorem size_eq_const_add_sum (e : LinExpr) :
    e.size = (e.const.natAbs.size + 1) + (e.terms.map fun p => p.1.natAbs.size + 2).sum := rfl

@[simp]
theorem size_mk (c : ℤ) (ts : List (ℤ × ℕ)) :
    (LinExpr.mk c ts).size = (c.natAbs.size + 1) + (ts.map fun p => p.1.natAbs.size + 2).sum := rfl

@[simp] theorem size_zero : zero.size = 1 := by decide
@[simp] theorem size_ofConst (c : ℤ) : (ofConst c).size = c.natAbs.size + 1 := by
  simp [ofConst, size]
@[simp] theorem size_var (v : ℕ) : (var v).size = 4 := by
  have h0 : Nat.size 0 = 0 := by decide
  have h1 : Nat.size 1 = 1 := by decide
  simp [var, size, h0, h1]
@[simp] theorem size_single (c : ℤ) (v : ℕ) : (single c v).size = c.natAbs.size + 3 := by
  have h0 : Nat.size 0 = 0 := by decide
  simp [single, size, h0]; omega

/-- Explicit formula for `LinExpr.coeff`. -/
theorem coeff_eq_sum_filter (e : LinExpr) (v : ℕ) :
    e.coeff v = ((e.terms.filter (fun p => p.2 == v)).map Prod.fst).sum := rfl

@[simp] theorem coeff_mk (c : ℤ) (ts : List (ℤ × ℕ)) (v : ℕ) :
    (LinExpr.mk c ts).coeff v = ((ts.filter (fun p => p.2 == v)).map Prod.fst).sum := rfl
@[simp] theorem coeff_zero (v : ℕ) : zero.coeff v = 0 := rfl
@[simp] theorem coeff_ofConst (c : ℤ) (v : ℕ) : (ofConst c).coeff v = 0 := rfl
@[simp] theorem coeff_var (u v : ℕ) : (var u).coeff v = if u = v then 1 else 0 := by
  by_cases h : u = v <;> simp [var, coeff, h]
@[simp] theorem coeff_single (c : ℤ) (u v : ℕ) :
    (single c u).coeff v = if u = v then c else 0 := by
  by_cases h : u = v <;> simp [single, coeff, h]
@[simp] theorem coeff_add (e₁ e₂ : LinExpr) (v : ℕ) :
    (e₁.add e₂).coeff v = e₁.coeff v + e₂.coeff v := by
  simp [add, coeff, List.filter_append, List.map_append, List.sum_append]
@[simp] theorem coeff_neg (e : LinExpr) (v : ℕ) : e.neg.coeff v = -e.coeff v := by
  simp only [neg, coeff]
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    by_cases h : p.2 = v <;> simp [h, ih]; abel
@[simp] theorem coeff_sub (e₁ e₂ : LinExpr) (v : ℕ) :
    (e₁.sub e₂).coeff v = e₁.coeff v - e₂.coeff v := by
  simp [sub, sub_eq_add_neg]
@[simp] theorem coeff_smul (c : ℤ) (e : LinExpr) (v : ℕ) :
    (e.smul c).coeff v = c * e.coeff v := by
  simp only [smul, coeff]
  induction e.terms with
  | nil => simp
  | cons p rest ih =>
    by_cases h : p.2 = v <;> simp [h, ih, mul_add]

end LinExpr

/-- Atomic formulas of LIA `⟨ℤ; +, <, 1, 0⟩` and LRA `⟨ℝ; +, <, 1, 0⟩` (and `⟨ℚ; +, <, 1, 0⟩`). -/
inductive LinAtom where
  /-- Strict inequality `e < 0`. -/
  | lt (e : LinExpr)
  /-- Equality `e = 0`. -/
  | eq (e : LinExpr)
  deriving DecidableEq, Repr

namespace LinAtom

/-- Semantics of a `LinAtom` over any ordered ring `R`. -/
@[expose] def eval {R : Type*} [Ring R] [LT R] (val : ℕ → R) : LinAtom → Prop
  | .lt e => e.eval val < 0
  | .eq e => e.eval val = 0

/-- Size of a `LinAtom`. -/
@[expose] def size : LinAtom → ℕ
  | .lt e => e.size + 1
  | .eq e => e.size + 1

/-- Renaming variables in a `LinAtom`. -/
@[expose] def rename (f : ℕ → ℕ) : LinAtom → LinAtom
  | .lt e => .lt (e.rename f)
  | .eq e => .eq (e.rename f)

/-- Strict inequality `e₁ < e₂`. -/
@[expose] def mkLt (e₁ e₂ : LinExpr) : LinAtom := .lt (e₁.sub e₂)

/-- Non-strict inequality `e₁ ≤ e₂` encoded as `¬(e₂ < e₁)`. -/
@[expose] def mkLe (e₁ e₂ : LinExpr) : BoolFormula LinAtom := .not (.atom (.lt (e₂.sub e₁)))

/-- Equality `e₁ = e₂`. -/
@[expose] def mkEq (e₁ e₂ : LinExpr) : LinAtom := .eq (e₁.sub e₂)

@[simp]
theorem eval_rename {R : Type*} [Ring R] [LT R] (f : ℕ → ℕ) (val : ℕ → R) (a : LinAtom) :
    (a.rename f).eval val ↔ a.eval (val ∘ f) := by
  cases a <;> simp [rename, eval]

@[simp]
theorem size_rename (f : ℕ → ℕ) (a : LinAtom) : (a.rename f).size = a.size := by
  cases a <;> simp [rename, size]

@[simp] theorem eval_lt {R : Type*} [Ring R] [LT R] (val : ℕ → R) (e : LinExpr) :
    (lt e).eval val ↔ e.eval val < 0 := Iff.rfl
@[simp] theorem eval_eq {R : Type*} [Ring R] [LT R] (val : ℕ → R) (e : LinExpr) :
    (eq e).eval val ↔ e.eval val = 0 := Iff.rfl
@[simp] theorem size_lt (e : LinExpr) : (lt e).size = e.size + 1 := rfl
@[simp] theorem size_eq (e : LinExpr) : (eq e).size = e.size + 1 := rfl
@[simp] theorem rename_lt (f : ℕ → ℕ) (e : LinExpr) : (lt e).rename f = lt (e.rename f) := rfl
@[simp] theorem rename_eq (f : ℕ → ℕ) (e : LinExpr) : (eq e).rename f = eq (e.rename f) := rfl

@[simp] theorem eval_mkLt {R : Type*} [Ring R] [LT R] (val : ℕ → R) (e₁ e₂ : LinExpr) :
    (mkLt e₁ e₂).eval val ↔ e₁.eval val - e₂.eval val < 0 := by simp [mkLt, eval]
@[simp] theorem eval_mkEq {R : Type*} [Ring R] [LT R] (val : ℕ → R) (e₁ e₂ : LinExpr) :
    (mkEq e₁ e₂).eval val ↔ e₁.eval val - e₂.eval val = 0 := by simp [mkEq, eval]
@[simp] theorem eval_mkLe {R : Type*} [Ring R] [LT R] (val : ℕ → R) (e₁ e₂ : LinExpr) :
    (mkLe e₁ e₂).eval (LinAtom.eval val) ↔ ¬(e₂.eval val - e₁.eval val < 0) := by
  simp [mkLe, eval]
@[simp] theorem size_mkLt (e₁ e₂ : LinExpr) : (mkLt e₁ e₂).size = (e₁.sub e₂).size + 1 := rfl
@[simp] theorem size_mkEq (e₁ e₂ : LinExpr) : (mkEq e₁ e₂).size = (e₁.sub e₂).size + 1 := rfl
@[simp] theorem size_mkLe (e₁ e₂ : LinExpr) :
    (mkLe e₁ e₂).size LinAtom.size = (e₂.sub e₁).size + 3 := rfl
@[simp] theorem atoms_mkLe (e₁ e₂ : LinExpr) : (mkLe e₁ e₂).atoms = [lt (e₂.sub e₁)] := rfl

/-- Structural equation for `mkLt`. -/
theorem mkLt_eq_lt (e₁ e₂ : LinExpr) : mkLt e₁ e₂ = lt (e₁.sub e₂) := rfl
/-- Structural equation for `mkEq`. -/
theorem mkEq_eq_eq (e₁ e₂ : LinExpr) : mkEq e₁ e₂ = eq (e₁.sub e₂) := rfl
/-- Structural equation for `mkLe`. -/
theorem mkLe_eq_not_lt (e₁ e₂ : LinExpr) : mkLe e₁ e₂ = .not (.atom (.lt (e₂.sub e₁))) := rfl

end LinAtom

/-- Atomic formulas of Presburger arithmetic enriched with modulo constraints
`⟨ℤ; +, <, 0, 1, (≡_e)_{e > 0}⟩`. The modulus `e = modulusPred + 1` is always positive. -/
inductive LIAModAtom where
  /-- Strict inequality `e < 0`. -/
  | lt (e : LinExpr)
  /-- Equality `e = 0`. -/
  | eq (e : LinExpr)
  /-- Divisibility constraint `(modulusPred + 1) ∣ e`. -/
  | dvd (modulusPred : ℕ) (e : LinExpr)
  deriving DecidableEq, Repr

namespace LIAModAtom

/-- Semantics of a `LIAModAtom` over `ℤ`. -/
@[expose] def eval (val : ℕ → ℤ) : LIAModAtom → Prop
  | .lt e => e.eval val < 0
  | .eq e => e.eval val = 0
  | .dvd m e => ((m + 1 : ℕ) : ℤ) ∣ e.eval val

/-- Embedding a `LinAtom` into `LIAModAtom`. -/
@[expose] def ofLinAtom : LinAtom → LIAModAtom
  | .lt e => .lt e
  | .eq e => .eq e

@[simp]
theorem eval_ofLinAtom (val : ℕ → ℤ) (a : LinAtom) :
    (ofLinAtom a).eval val ↔ a.eval val := by
  cases a <;> rfl

/-- Variable renaming in a `LIAModAtom`. -/
@[expose] def rename (f : ℕ → ℕ) : LIAModAtom → LIAModAtom
  | .lt e => .lt (e.rename f)
  | .eq e => .eq (e.rename f)
  | .dvd m e => .dvd m (e.rename f)

@[simp]
theorem eval_rename (f : ℕ → ℕ) (val : ℕ → ℤ) (a : LIAModAtom) :
    (a.rename f).eval val ↔ a.eval (val ∘ f) := by
  cases a <;> simp [rename, eval]

@[simp] theorem eval_lt (val : ℕ → ℤ) (e : LinExpr) : (lt e).eval val ↔ e.eval val < 0 := Iff.rfl
@[simp] theorem eval_eq (val : ℕ → ℤ) (e : LinExpr) : (eq e).eval val ↔ e.eval val = 0 := Iff.rfl
@[simp] theorem eval_dvd (val : ℕ → ℤ) (m : ℕ) (e : LinExpr) :
    (dvd m e).eval val ↔ ((m + 1 : ℕ) : ℤ) ∣ e.eval val := Iff.rfl
@[simp] theorem ofLinAtom_lt (e : LinExpr) : ofLinAtom (.lt e) = lt e := rfl
@[simp] theorem ofLinAtom_eq (e : LinExpr) : ofLinAtom (.eq e) = eq e := rfl

end LIAModAtom

/-! ### Full First-Order Formulas (for Quantifier Elimination) -/

/-- First-order formulas over an atom type `α` with variable indices in `ℕ`. -/
inductive FOFormula (α : Type) where
  /-- A quantifier-free Boolean combination of atoms. -/
  | qf (φ : BoolFormula α)
  /-- Negation `¬φ`. -/
  | not (φ : FOFormula α)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOFormula α)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOFormula α)
  /-- Existential quantification `∃ x_v, φ`. -/
  | ex (v : ℕ) (φ : FOFormula α)
  /-- Universal quantification `∀ x_v, φ`. -/
  | all (v : ℕ) (φ : FOFormula α)
  deriving DecidableEq, Repr

namespace FOFormula

/-- Semantics of a first-order formula over a domain `D` given an atom evaluator `evalAtom`. -/
@[expose] def eval {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop) :
    (ℕ → D) → FOFormula α → Prop
  | val, .qf φ => φ.eval (evalAtom val)
  | val, .not φ => ¬ eval evalAtom val φ
  | val, .and φ ψ => eval evalAtom val φ ∧ eval evalAtom val ψ
  | val, .or φ ψ => eval evalAtom val φ ∨ eval evalAtom val ψ
  | val, .ex v φ => ∃ d : D, eval evalAtom (Function.update val v d) φ
  | val, .all v φ => ∀ d : D, eval evalAtom (Function.update val v d) φ

@[simp] theorem eval_qf {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (φ : BoolFormula α) :
    eval evalAtom val (.qf φ) ↔ φ.eval (evalAtom val) := Iff.rfl
@[simp] theorem eval_not {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (φ : FOFormula α) :
    eval evalAtom val (.not φ) ↔ ¬eval evalAtom val φ := Iff.rfl
@[simp] theorem eval_and {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (φ ψ : FOFormula α) :
    eval evalAtom val (.and φ ψ) ↔ eval evalAtom val φ ∧ eval evalAtom val ψ := Iff.rfl
@[simp] theorem eval_or {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (φ ψ : FOFormula α) :
    eval evalAtom val (.or φ ψ) ↔ eval evalAtom val φ ∨ eval evalAtom val ψ := Iff.rfl
@[simp] theorem eval_ex {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (v : ℕ) (φ : FOFormula α) :
    eval evalAtom val (.ex v φ) ↔ ∃ d : D, eval evalAtom (Function.update val v d) φ := Iff.rfl
@[simp] theorem eval_all {α : Type} {D : Type*} (evalAtom : (ℕ → D) → α → Prop)
    (val : ℕ → D) (v : ℕ) (φ : FOFormula α) :
    eval evalAtom val (.all v φ) ↔ ∀ d : D, eval evalAtom (Function.update val v d) φ := Iff.rfl

end FOFormula

/-! ### Vector Extension Helpers -/

/-- Extend a finite tuple `v : Fin n → R` to `ℕ → R` by zero outside `0 .. n - 1`. -/
@[expose] def extendFin {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) : ℕ → R :=
  fun i => if h : i < n then v ⟨i, h⟩ else 0

/-- Concatenate two finite tuples `z : Fin m → R` and `w : Fin n → R` into `ℕ → R`. -/
@[expose] def extend2 {R : Type*} [Zero R] {m n : ℕ} (z : Fin m → R) (w : Fin n → R) : ℕ → R :=
  fun i =>
    if h₁ : i < m then z ⟨i, h₁⟩
    else if h₂ : i - m < n then w ⟨i - m, h₂⟩
    else 0

/-- Concatenate four finite tuples `x, y, z, w` into `ℕ → R`. -/
@[expose] def extend4 {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) : ℕ → R :=
  fun i =>
    if h₁ : i < d then x ⟨i, h₁⟩
    else if h₂ : i - d < d then y ⟨i - d, h₂⟩
    else if h₃ : i - 2 * d < m then z ⟨i - 2 * d, h₃⟩
    else if h₄ : i - (2 * d + m) < n then w ⟨i - (2 * d + m), h₄⟩
    else 0

@[simp]
theorem extendFin_of_lt {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) {i : ℕ} (h : i < n) :
    extendFin v i = v ⟨i, h⟩ := by
  simp [extendFin, h]

@[simp]
theorem extendFin_of_ge {R : Type*} [Zero R] {n : ℕ} (v : Fin n → R) {i : ℕ} (h : n ≤ i) :
    extendFin v i = 0 := by
  simp [extendFin, not_lt.mpr h]

@[simp]
theorem extend2_left {R : Type*} [Zero R] {m n : ℕ} (z : Fin m → R) (w : Fin n → R)
    {i : ℕ} (h : i < m) : extend2 z w i = z ⟨i, h⟩ := by
  simp [extend2, h]

@[simp]
theorem extend2_right {R : Type*} [Zero R] {m n : ℕ} (z : Fin m → R) (w : Fin n → R)
    {j : ℕ} (h : j < n) : extend2 z w (m + j) = w ⟨j, h⟩ := by
  have h1 : ¬ m + j < m := by omega
  simp [extend2, h1, h]

@[simp]
theorem extend2_ge {R : Type*} [Zero R] {m n : ℕ} (z : Fin m → R) (w : Fin n → R)
    {i : ℕ} (h : m + n ≤ i) : extend2 z w i = 0 := by
  have h1 : ¬ i < m := by omega
  have h2 : ¬ i - m < n := by omega
  simp [extend2, h1, h2]

@[simp]
theorem extend4_x {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h : i < d) :
    extend4 x y z w i = x ⟨i, h⟩ := by
  simp [extend4, h]

@[simp]
theorem extend4_y {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h : i < d) :
    extend4 x y z w (d + i) = y ⟨i, h⟩ := by
  have h1 : ¬ d + i < d := by omega
  simp [extend4, h1, h]

@[simp]
theorem extend4_z {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h : i < m) :
    extend4 x y z w (2 * d + i) = z ⟨i, h⟩ := by
  have h1 : ¬ 2 * d + i < d := by omega
  have h2 : ¬ (2 * d + i) - d < d := by omega
  simp [extend4, h1, h2, h]

@[simp]
theorem extend4_w {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h : i < n) :
    extend4 x y z w (2 * d + m + i) = w ⟨i, h⟩ := by
  have h1 : ¬ 2 * d + m + i < d := by omega
  have h2 : ¬ (2 * d + m + i) - d < d := by omega
  have h3 : ¬ (2 * d + m + i) - 2 * d < m := by omega
  simp [extend4, h1, h2, h3, h]

@[simp]
theorem extend4_ge {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h : 2 * d + m + n ≤ i) :
    extend4 x y z w i = 0 := by
  have h1 : ¬ i < d := by omega
  have h2 : ¬ i - d < d := by omega
  have h3 : ¬ i - 2 * d < m := by omega
  have h4 : ¬ i - (2 * d + m) < n := by omega
  simp [extend4, h1, h2, h3, h4]

/-- Direct-index right projection of `extend2`. -/
theorem extend2_of_right {R : Type*} [Zero R] {m n : ℕ} (z : Fin m → R) (w : Fin n → R)
    {i : ℕ} (h1 : m ≤ i) (h2 : i - m < n) : extend2 z w i = w ⟨i - m, h2⟩ := by
  have h1' : ¬ i < m := by omega
  simp [extend2, h1', h2]

/-- Direct-index `y`-block projection of `extend4`. -/
theorem extend4_of_y {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R) {i : ℕ} (h1 : d ≤ i) (h2 : i - d < d) :
    extend4 x y z w i = y ⟨i - d, h2⟩ := by
  have h1' : ¬ i < d := by omega
  simp [extend4, h1', h2]

/-- Direct-index `z`-block projection of `extend4`. -/
theorem extend4_of_z {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R)
    {i : ℕ} (h1 : 2 * d ≤ i) (h2 : i - 2 * d < m) :
    extend4 x y z w i = z ⟨i - 2 * d, h2⟩ := by
  have ha : ¬ i < d := by omega
  have hb : ¬ i - d < d := by omega
  simp [extend4, ha, hb, h2]

/-- Direct-index `w`-block projection of `extend4`. -/
theorem extend4_of_w {R : Type*} [Zero R] {d m n : ℕ}
    (x y : Fin d → R) (z : Fin m → R) (w : Fin n → R)
    {i : ℕ} (h1 : 2 * d + m ≤ i) (h2 : i - (2 * d + m) < n) :
    extend4 x y z w i = w ⟨i - (2 * d + m), h2⟩ := by
  have ha : ¬ i < d := by omega
  have hb : ¬ i - d < d := by omega
  have hc : ¬ i - 2 * d < m := by omega
  simp [extend4, ha, hb, hc, h2]

/-! ### Existential and Ramsey Formulas for LIA and LRA -/

/-- An existential formula `∃ w_0 ... w_{numBound-1} : body(z, w)` in LIA or LRA. -/
@[ext]
structure ExLinFormula where
  /-- Number of free variables `z_0, ..., z_{numFree - 1}`. -/
  numFree : ℕ
  /-- Number of existentially quantified variables `w_0, ..., w_{numBound - 1}`. -/
  numBound : ℕ
  /-- Quantifier-free body over variables `0 .. numFree + numBound - 1`. -/
  body : BoolFormula LinAtom
  deriving DecidableEq, Repr

namespace ExLinFormula

/-- Satisfaction of an existential LIA/LRA formula at a valuation `z` of its free variables. -/
@[expose] def Sat (R : Type*) [Ring R] [LT R] (φ : ExLinFormula)
    (z : Fin φ.numFree → R) : Prop :=
  ∃ w : Fin φ.numBound → R, φ.body.eval (LinAtom.eval (extend2 z w))

/-- Existential satisfiability (existence of an assignment to both free and bound variables). -/
@[expose] def IsSat (R : Type*) [Ring R] [LT R] (φ : ExLinFormula) : Prop :=
  ∃ z : Fin φ.numFree → R, φ.Sat R z

/-- Size of an existential linear formula. -/
@[expose] def size (φ : ExLinFormula) : ℕ :=
  φ.numFree + φ.numBound + φ.body.size LinAtom.size

/-- Characterization of `ExLinFormula.Sat`. -/
theorem sat_iff (R : Type*) [Ring R] [LT R] (φ : ExLinFormula) (z : Fin φ.numFree → R) :
    φ.Sat R z ↔ ∃ w : Fin φ.numBound → R, φ.body.eval (LinAtom.eval (extend2 z w)) := Iff.rfl

/-- Explicit size formula for `ExLinFormula`. -/
theorem size_eq (φ : ExLinFormula) :
    φ.size = φ.numFree + φ.numBound + φ.body.size LinAtom.size := rfl

@[simp] theorem size_mk (nf nb : ℕ) (b : BoolFormula LinAtom) :
    (ExLinFormula.mk nf nb b).size = nf + nb + b.size LinAtom.size := rfl

end ExLinFormula

/-- Input to Ramsey quantifier elimination over LIA/LRA:
`∃^ram x, y : ∃ w : body(x, y, z, w)` where `x, y` have dimension `dim`, `z` has dimension
`numFree`, and `w` has dimension `numBound`. -/
@[ext]
structure RamseyLinInput where
  /-- Common dimension of the Ramsey-quantified tuples `x` and `y`. -/
  dim : ℕ
  /-- Number of free parameter variables `z`. -/
  numFree : ℕ
  /-- Number of inner existentially quantified variables `w`. -/
  numBound : ℕ
  /-- Quantifier-free body over `(x, y, z, w)`. -/
  body : BoolFormula LinAtom
  deriving DecidableEq, Repr

namespace RamseyLinInput

/-- Semantics of `∃^ram x, y : ∃ w : body(x, y, z, w)` over a ring `R`. -/
@[expose] def Holds (R : Type*) [Ring R] [LT R] (inp : RamseyLinInput)
    (z : Fin inp.numFree → R) : Prop :=
  HasInfiniteClique fun x y : Fin inp.dim → R =>
    ∃ w : Fin inp.numBound → R, inp.body.eval (LinAtom.eval (extend4 x y z w))

/-- Size of a `RamseyLinInput`. -/
@[expose] def size (inp : RamseyLinInput) : ℕ :=
  inp.dim + inp.numFree + inp.numBound + inp.body.size LinAtom.size

/-- Characterization of `RamseyLinInput.Holds`. -/
theorem holds_iff (R : Type*) [Ring R] [LT R] (inp : RamseyLinInput) (z : Fin inp.numFree → R) :
    inp.Holds R z ↔
      HasInfiniteClique fun x y : Fin inp.dim → R =>
        ∃ w : Fin inp.numBound → R, inp.body.eval (LinAtom.eval (extend4 x y z w)) := Iff.rfl

/-- Explicit size formula for `RamseyLinInput`. -/
theorem size_eq (inp : RamseyLinInput) :
    inp.size = inp.dim + inp.numFree + inp.numBound + inp.body.size LinAtom.size := rfl

@[simp] theorem size_mk (d nf nb : ℕ) (b : BoolFormula LinAtom) :
    (RamseyLinInput.mk d nf nb b).size = d + nf + nb + b.size LinAtom.size := rfl

end RamseyLinInput

/-! ### LIRA Terms, Atoms, Two-Sorted Formulas, and Decompositions -/

/-- Terms in Linear Integer Real Arithmetic `⟨ℝ; ⌊·⌋, +, <, 0, 1⟩` (and `⟨ℚ; ⌊·⌋, +, <, 0, 1⟩`). -/
inductive LIRATerm where
  /-- Binary-encoded integer constant. -/
  | const (c : ℤ)
  /-- Variable `x_v`. -/
  | var (v : ℕ)
  /-- Addition `t₁ + t₂`. -/
  | add (t₁ t₂ : LIRATerm)
  /-- Negation `-t`. -/
  | neg (t : LIRATerm)
  /-- Floor `⌊t⌋`. -/
  | floor (t : LIRATerm)
  deriving DecidableEq, Repr

namespace LIRATerm

/-- Evaluation of a `LIRATerm` over any `FloorRing` (in particular `ℝ` and `ℚ`). -/
@[expose] def eval {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) : LIRATerm → R
  | .const c => (c : R)
  | .var v => val v
  | .add t₁ t₂ => t₁.eval val + t₂.eval val
  | .neg t => -t.eval val
  | .floor t => (⌊t.eval val⌋ : R)

/-- Size of a `LIRATerm`. -/
@[expose] def size : LIRATerm → ℕ
  | .const c => c.natAbs.size + 1
  | .var _ => 1
  | .add t₁ t₂ => t₁.size + t₂.size + 1
  | .neg t => t.size + 1
  | .floor t => t.size + 1

/-- Variable renaming in a `LIRATerm`. -/
@[expose] def rename (f : ℕ → ℕ) : LIRATerm → LIRATerm
  | .const c => .const c
  | .var v => .var (f v)
  | .add t₁ t₂ => .add (t₁.rename f) (t₂.rename f)
  | .neg t => .neg (t.rename f)
  | .floor t => .floor (t.rename f)

@[simp]
theorem eval_rename {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (f : ℕ → ℕ) (val : ℕ → R) (t : LIRATerm) :
    (t.rename f).eval val = t.eval (val ∘ f) := by
  induction t with
  | const _ => rfl
  | var _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [rename, eval, ih₁, ih₂]
  | neg t ih => simp [rename, eval, ih]
  | floor t ih => simp [rename, eval, ih]

/-- Casting from `ℚ` to `ℝ` preserves `LIRATerm.eval`. -/
theorem eval_ratCast (val : ℕ → ℚ) (t : LIRATerm) :
    t.eval (fun i => (val i : ℝ)) = ((t.eval val : ℚ) : ℝ) := by
  induction t with
  | const c => simp [eval]
  | var v => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [eval, ih₁, ih₂]
  | neg t ih => simp [eval, ih]
  | floor t ih =>
    simp only [eval, ih]
    have hfl : ⌊((t.eval val : ℚ) : ℝ)⌋ = ⌊t.eval val⌋ := by
      rw [Int.floor_eq_iff]
      have hq := Int.floor_eq_iff.mp (rfl : ⌊t.eval val⌋ = ⌊t.eval val⌋)
      constructor
      · exact_mod_cast hq.1
      · exact_mod_cast hq.2
    rw [hfl, Rat.cast_intCast]

/-- Natural-number scalar multiplication of a `LIRATerm` using binary doubling (linear size). -/
def smulNatAux : ℕ → LIRATerm → LIRATerm
  | 0, _ => .const 0
  | n + 1, t =>
    if (n + 1) % 2 = 0 then
      let half := smulNatAux ((n + 1) / 2) t
      .add half half
    else
      .add t (smulNatAux n t)
termination_by n => n

/-- Integer scalar multiplication of a `LIRATerm` in linear size. -/
def smulInt (c : ℤ) (t : LIRATerm) : LIRATerm :=
  if c < 0 then .neg (smulNatAux c.natAbs t) else smulNatAux c.natAbs t

@[simp] theorem eval_const {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (c : ℤ) : (const c).eval val = (c : R) := rfl
@[simp] theorem eval_var {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (v : ℕ) : (var v).eval val = val v := rfl
@[simp] theorem eval_add {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (t₁ t₂ : LIRATerm) : (add t₁ t₂).eval val = t₁.eval val + t₂.eval val := rfl
@[simp] theorem eval_neg {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (t : LIRATerm) : (neg t).eval val = -t.eval val := rfl
@[simp] theorem eval_floor {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (t : LIRATerm) : (floor t).eval val = (⌊t.eval val⌋ : R) := rfl

@[simp] theorem size_const (c : ℤ) : (const c).size = c.natAbs.size + 1 := rfl
@[simp] theorem size_var (v : ℕ) : (var v).size = 1 := rfl
@[simp] theorem size_add (t₁ t₂ : LIRATerm) : (add t₁ t₂).size = t₁.size + t₂.size + 1 := rfl
@[simp] theorem size_neg (t : LIRATerm) : (neg t).size = t.size + 1 := rfl
@[simp] theorem size_floor (t : LIRATerm) : (floor t).size = t.size + 1 := rfl

@[simp] theorem rename_const (f : ℕ → ℕ) (c : ℤ) : (const c).rename f = const c := rfl
@[simp] theorem rename_var (f : ℕ → ℕ) (v : ℕ) : (var v).rename f = var (f v) := rfl
@[simp] theorem rename_add (f : ℕ → ℕ) (t₁ t₂ : LIRATerm) :
    (add t₁ t₂).rename f = add (t₁.rename f) (t₂.rename f) := rfl
@[simp] theorem rename_neg (f : ℕ → ℕ) (t : LIRATerm) : (neg t).rename f = neg (t.rename f) := rfl
@[simp] theorem rename_floor (f : ℕ → ℕ) (t : LIRATerm) :
    (floor t).rename f = floor (t.rename f) := rfl

end LIRATerm

/-- Atomic formulas of LIRA. -/
inductive LIRAAtom where
  /-- Strict inequality `t₁ < t₂`. -/
  | lt (t₁ t₂ : LIRATerm)
  /-- Equality `t₁ = t₂`. -/
  | eq (t₁ t₂ : LIRATerm)
  deriving DecidableEq, Repr

namespace LIRAAtom

/-- Semantics of a `LIRAAtom` over `ℝ` or `ℚ`. -/
@[expose] def eval {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) : LIRAAtom → Prop
  | .lt t₁ t₂ => t₁.eval val < t₂.eval val
  | .eq t₁ t₂ => t₁.eval val = t₂.eval val

/-- Size of a `LIRAAtom`. -/
@[expose] def size : LIRAAtom → ℕ
  | .lt t₁ t₂ => t₁.size + t₂.size + 1
  | .eq t₁ t₂ => t₁.size + t₂.size + 1

/-- Variable renaming in a `LIRAAtom`. -/
@[expose] def rename (f : ℕ → ℕ) : LIRAAtom → LIRAAtom
  | .lt t₁ t₂ => .lt (t₁.rename f) (t₂.rename f)
  | .eq t₁ t₂ => .eq (t₁.rename f) (t₂.rename f)

@[simp]
theorem eval_rename {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (f : ℕ → ℕ) (val : ℕ → R) (a : LIRAAtom) :
    (a.rename f).eval val ↔ a.eval (val ∘ f) := by
  cases a <;> simp [rename, eval]

/-- Casting from `ℚ` to `ℝ` preserves `LIRAAtom.eval`. -/
theorem eval_ratCast (val : ℕ → ℚ) (a : LIRAAtom) :
    a.eval (fun i => (val i : ℝ)) ↔ a.eval val := by
  cases a with
  | lt t₁ t₂ => simp [eval, LIRATerm.eval_ratCast]
  | eq t₁ t₂ => simp [eval, LIRATerm.eval_ratCast]

@[simp] theorem eval_lt {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (t₁ t₂ : LIRATerm) : (lt t₁ t₂).eval val ↔ t₁.eval val < t₂.eval val := Iff.rfl
@[simp] theorem eval_eq {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (val : ℕ → R) (t₁ t₂ : LIRATerm) : (eq t₁ t₂).eval val ↔ t₁.eval val = t₂.eval val := Iff.rfl
@[simp] theorem size_lt (t₁ t₂ : LIRATerm) : (lt t₁ t₂).size = t₁.size + t₂.size + 1 := rfl
@[simp] theorem size_eq (t₁ t₂ : LIRATerm) : (eq t₁ t₂).size = t₁.size + t₂.size + 1 := rfl
@[simp] theorem rename_lt (f : ℕ → ℕ) (t₁ t₂ : LIRATerm) :
    (lt t₁ t₂).rename f = lt (t₁.rename f) (t₂.rename f) := rfl
@[simp] theorem rename_eq (f : ℕ → ℕ) (t₁ t₂ : LIRATerm) :
    (eq t₁ t₂).rename f = eq (t₁.rename f) (t₂.rename f) := rfl

end LIRAAtom

/-- Predicate asserting that a tuple `v : Fin sorts.length → R` respects a variable-sort mask
(`true` = integer variable, `false` = real variable). -/
@[expose] def RespectsSorts {R : Type*} [Ring R] [LinearOrder R] [FloorRing R]
    (sorts : List Bool) (v : Fin sorts.length → R) : Prop :=
  ∀ i : Fin sorts.length, sorts[i.val] = true → (⌊v i⌋ : R) = v i

/-- Two-sorted existential LIRA formula `∃ w : body(z, w)`. -/
@[ext]
structure ExLIRAFormula where
  /-- Sort mask for free variables (`true` = integer, `false` = real). -/
  freeSorts : List Bool
  /-- Sort mask for existentially quantified variables (`true` = integer, `false` = real). -/
  boundSorts : List Bool
  /-- Quantifier-free body over variables `0 .. freeSorts.length + boundSorts.length - 1`. -/
  body : BoolFormula LIRAAtom
  deriving DecidableEq, Repr

namespace ExLIRAFormula

/-- Satisfaction of an existential LIRA formula at a valuation `z` of its free variables. -/
@[expose] def Sat (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (φ : ExLIRAFormula) (z : Fin φ.freeSorts.length → R) : Prop :=
  RespectsSorts φ.freeSorts z ∧
    ∃ w : Fin φ.boundSorts.length → R,
      RespectsSorts φ.boundSorts w ∧
      φ.body.eval (LIRAAtom.eval (extend2 z w))

/-- Satisfiability of an existential LIRA formula. -/
@[expose] def IsSat (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (φ : ExLIRAFormula) : Prop :=
  ∃ z : Fin φ.freeSorts.length → R, φ.Sat R z

/-- Size of an existential LIRA formula. -/
@[expose] def size (φ : ExLIRAFormula) : ℕ :=
  φ.freeSorts.length + φ.boundSorts.length + φ.body.size LIRAAtom.size

/-- Characterization of `ExLIRAFormula.Sat`. -/
theorem sat_iff (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (φ : ExLIRAFormula) (z : Fin φ.freeSorts.length → R) :
    φ.Sat R z ↔
      RespectsSorts φ.freeSorts z ∧
        ∃ w : Fin φ.boundSorts.length → R,
          RespectsSorts φ.boundSorts w ∧
          φ.body.eval (LIRAAtom.eval (extend2 z w)) := Iff.rfl

/-- Explicit size formula for `ExLIRAFormula`. -/
theorem size_eq (φ : ExLIRAFormula) :
    φ.size = φ.freeSorts.length + φ.boundSorts.length + φ.body.size LIRAAtom.size := rfl

@[simp] theorem size_mk (fs bs : List Bool) (b : BoolFormula LIRAAtom) :
    (ExLIRAFormula.mk fs bs b).size = fs.length + bs.length + b.size LIRAAtom.size := rfl

end ExLIRAFormula

/-- Input to Ramsey quantifier elimination in LIRA:
`∃^ram x, y : ∃ w : body(x, y, z, w)` where `x` and `y` share the same variable type `dimSorts`. -/
@[ext]
structure RamseyLIRAInput where
  /-- Common sort mask for `x` and `y` (`true` = integer, `false` = real). -/
  dimSorts : List Bool
  /-- Sort mask for free parameter variables `z`. -/
  freeSorts : List Bool
  /-- Sort mask for inner existential variables `w`. -/
  boundSorts : List Bool
  /-- Quantifier-free body over `(x, y, z, w)`. -/
  body : BoolFormula LIRAAtom
  deriving DecidableEq, Repr

namespace RamseyLIRAInput

/-- Semantics of `∃^ram x, y : ∃ w : body(x, y, z, w)` over `ℝ` or `ℚ`. -/
@[expose] def Holds (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → R) : Prop :=
  RespectsSorts inp.freeSorts z ∧
    HasInfiniteClique fun x y : {v : Fin inp.dimSorts.length → R // RespectsSorts inp.dimSorts v} =>
      ∃ w : Fin inp.boundSorts.length → R,
        RespectsSorts inp.boundSorts w ∧
        inp.body.eval (LIRAAtom.eval (extend4 x.1 y.1 z w))

/-- Size of a `RamseyLIRAInput`. -/
@[expose] def size (inp : RamseyLIRAInput) : ℕ :=
  inp.dimSorts.length + inp.freeSorts.length + inp.boundSorts.length +
    inp.body.size LIRAAtom.size

/-- Characterization of `RamseyLIRAInput.Holds`. -/
theorem holds_iff (R : Type*) [Ring R] [LinearOrder R] [FloorRing R]
    (inp : RamseyLIRAInput) (z : Fin inp.freeSorts.length → R) :
    inp.Holds R z ↔
      RespectsSorts inp.freeSorts z ∧
        HasInfiniteClique
          fun x y : {v : Fin inp.dimSorts.length → R // RespectsSorts inp.dimSorts v} =>
            ∃ w : Fin inp.boundSorts.length → R,
              RespectsSorts inp.boundSorts w ∧
              inp.body.eval (LIRAAtom.eval (extend4 x.1 y.1 z w)) := Iff.rfl

/-- Explicit size formula for `RamseyLIRAInput`. -/
theorem size_eq (inp : RamseyLIRAInput) :
    inp.size = inp.dimSorts.length + inp.freeSorts.length + inp.boundSorts.length +
      inp.body.size LIRAAtom.size := rfl

@[simp] theorem size_mk (ds fs bs : List Bool) (b : BoolFormula LIRAAtom) :
    (RamseyLIRAInput.mk ds fs bs b).size =
      ds.length + fs.length + bs.length + b.size LIRAAtom.size := rfl

end RamseyLIRAInput

/-- An atomic formula in a separated LIRA decomposition: either a pure Presburger atom on integer
variables or a pure LRA atom on real variables. -/
inductive DecompAtom where
  /-- Pure Presburger atom on integer variables. -/
  | lia (a : LinAtom)
  /-- Pure LRA atom on real variables. -/
  | lra (a : LinAtom)
  deriving DecidableEq, Repr

namespace DecompAtom

/-- Semantics of a `DecompAtom` given separate integer and real valuations. -/
@[expose] def eval {R : Type*} [Ring R] [LT R]
    (valInt : ℕ → ℤ) (valReal : ℕ → R) : DecompAtom → Prop
  | .lia a => a.eval valInt
  | .lra a => a.eval valReal

/-- Size of a `DecompAtom`. -/
@[expose] def size : DecompAtom → ℕ
  | .lia a => a.size + 1
  | .lra a => a.size + 1

@[simp] theorem eval_lia {R : Type*} [Ring R] [LT R]
    (valInt : ℕ → ℤ) (valReal : ℕ → R) (a : LinAtom) :
    (lia a).eval valInt valReal ↔ a.eval valInt := Iff.rfl
@[simp] theorem eval_lra {R : Type*} [Ring R] [LT R]
    (valInt : ℕ → ℤ) (valReal : ℕ → R) (a : LinAtom) :
    (lra a).eval valInt valReal ↔ a.eval valReal := Iff.rfl
@[simp] theorem size_lia (a : LinAtom) : (lia a).size = a.size + 1 := rfl
@[simp] theorem size_lra (a : LinAtom) : (lra a).size = a.size + 1 := rfl

end DecompAtom

/-- An existentially quantified Boolean combination of pure Presburger and pure LRA formulas
(`main.tex:770`). -/
@[ext]
structure ExDecompFormula where
  /-- Number of separated free variables `(z_i^int, z_i^real)` for `i < numFree`. -/
  numFree : ℕ
  /-- Number of existentially quantified integer variables. -/
  numBoundInt : ℕ
  /-- Number of existentially quantified real variables. -/
  numBoundReal : ℕ
  /-- Quantifier-free Boolean combination of pure LIA and pure LRA atoms. -/
  body : BoolFormula DecompAtom
  deriving DecidableEq, Repr

namespace ExDecompFormula

/-- Satisfaction of an `ExDecompFormula` at separated free valuations `(zInt, zReal)`. -/
@[expose] def Sat (R : Type*) [Ring R] [LT R] (φ : ExDecompFormula)
    (zInt : Fin φ.numFree → ℤ) (zReal : Fin φ.numFree → R) : Prop :=
  ∃ (wInt : Fin φ.numBoundInt → ℤ) (wReal : Fin φ.numBoundReal → R),
    φ.body.eval (DecompAtom.eval (extend2 zInt wInt) (extend2 zReal wReal))

/-- Satisfiability of an `ExDecompFormula`. -/
@[expose] def IsSat (R : Type*) [Ring R] [LT R] (φ : ExDecompFormula) : Prop :=
  ∃ (zInt : Fin φ.numFree → ℤ) (zReal : Fin φ.numFree → R), φ.Sat R zInt zReal

/-- Size of an `ExDecompFormula`. -/
@[expose] def size (φ : ExDecompFormula) : ℕ :=
  φ.numFree + φ.numBoundInt + φ.numBoundReal + φ.body.size DecompAtom.size

/-- Characterization of `ExDecompFormula.Sat`. -/
theorem sat_iff (R : Type*) [Ring R] [LT R] (φ : ExDecompFormula)
    (zInt : Fin φ.numFree → ℤ) (zReal : Fin φ.numFree → R) :
    φ.Sat R zInt zReal ↔
      ∃ (wInt : Fin φ.numBoundInt → ℤ) (wReal : Fin φ.numBoundReal → R),
        φ.body.eval (DecompAtom.eval (extend2 zInt wInt) (extend2 zReal wReal)) := Iff.rfl

/-- Explicit size formula for `ExDecompFormula`. -/
theorem size_eq (φ : ExDecompFormula) :
    φ.size = φ.numFree + φ.numBoundInt + φ.numBoundReal + φ.body.size DecompAtom.size := rfl

@[simp] theorem size_mk (nf nbi nbr : ℕ) (b : BoolFormula DecompAtom) :
    (ExDecompFormula.mk nf nbi nbr b).size = nf + nbi + nbr + b.size DecompAtom.size := rfl

end ExDecompFormula

end Papers.arxiv_2311_04031
