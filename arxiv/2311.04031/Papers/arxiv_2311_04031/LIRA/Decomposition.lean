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

public import Papers.arxiv_2311_04031.Defs
import Mathlib.Tactic.Linarith

/-!
# Separation and Decomposition of Existential LIRA Formulas

This module formalizes the construction, semantic equivalence, and linear size bound of
**Lemma `lem:decomposition`** (`main.tex:771-800`): every existential LIRA formula `φ` over `ℝ`
(or `ℚ`) admits an equivalent linear-sized separated decomposition
`decomposeLIRA φ : ExDecompFormula` — an existentially quantified Boolean combination of pure
Presburger (LIA) and pure LRA atoms. Its polynomial-time computability is proved in
`LIRA.DecompositionPolyTime`.

## Main definitions

* `Papers.arxiv_2311_04031.decomposeLIRA`: linear-sized decomposition of an existential LIRA
  formula into an `ExDecompFormula`.

## Main results

* `Papers.arxiv_2311_04031.decomposeLIRA_spec`: exact separation equivalence over any
  strictly ordered `FloorRing` (covering both `ℝ` and `ℚ`).
* `Papers.arxiv_2311_04031.decomposeLIRA_sat_of_val`: evaluation equivalence at `(⌊z⌋, z - ⌊z⌋)`.
* `Papers.arxiv_2311_04031.decomposeLIRA_isSat_iff`: equisatisfiability over `ℝ` and `ℚ`.
* `Papers.arxiv_2311_04031.size_decomposeLIRA_le`: linear size bound.
-/

public section

namespace Papers.arxiv_2311_04031

/-! ### Variable-Index Bounds on Separated Formulas -/

/-- All variable indices appearing in `e` are strictly less than `n`. -/
def LinExpr.VarsBelow (n : ℕ) (e : LinExpr) : Prop :=
  ∀ p ∈ e.terms, p.2 < n

/-- All variable indices appearing in `a` are strictly less than `n`. -/
def LinAtom.VarsBelow (n : ℕ) : LinAtom → Prop
  | .lt e => e.VarsBelow n
  | .eq e => e.VarsBelow n

/-- All variable indices appearing in `a` are strictly less than `n`. -/
def DecompAtom.VarsBelow (n : ℕ) : DecompAtom → Prop
  | .lia a => a.VarsBelow n
  | .lra a => a.VarsBelow n

/-- All variable indices appearing in atoms of `φ` are strictly less than `n`. -/
def BoolFormula.DecompVarsBelow (n : ℕ) (φ : BoolFormula DecompAtom) : Prop :=
  ∀ a ∈ φ.atoms, a.VarsBelow n

theorem LinExpr.VarsBelow.mono {m n : ℕ} (hmn : m ≤ n) {e : LinExpr} (h : e.VarsBelow m) :
    e.VarsBelow n :=
  fun p hp => Nat.lt_of_lt_of_le (h p hp) hmn

theorem DecompAtom.VarsBelow.mono {m n : ℕ} (hmn : m ≤ n) {a : DecompAtom} (h : a.VarsBelow m) :
    a.VarsBelow n := by
  cases a with
  | lia a =>
    cases a with
    | lt e => exact LinExpr.VarsBelow.mono hmn h
    | eq e => exact LinExpr.VarsBelow.mono hmn h
  | lra a =>
    cases a with
    | lt e => exact LinExpr.VarsBelow.mono hmn h
    | eq e => exact LinExpr.VarsBelow.mono hmn h

theorem BoolFormula.DecompVarsBelow.mono {m n : ℕ} (hmn : m ≤ n) {φ : BoolFormula DecompAtom}
    (h : φ.DecompVarsBelow m) : φ.DecompVarsBelow n :=
  fun a ha => (h a ha).mono hmn

theorem LinExpr.eval_congr_below {R : Type*} [Ring R] {n : ℕ} {e : LinExpr}
    (h : e.VarsBelow n) {v₁ v₂ : ℕ → R} (heq : ∀ i < n, v₁ i = v₂ i) :
    e.eval v₁ = e.eval v₂ := by
  simp only [LinExpr.eval_eq_const_add_sum]
  congr 1
  have hmap : ∀ l : List (ℤ × ℕ), (∀ p ∈ l, p.2 < n) →
      (l.map fun p => (p.1 : R) * v₁ p.2) = (l.map fun p => (p.1 : R) * v₂ p.2) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p rest ih =>
      simp only [List.map_cons, heq p.2 (hl p (by simp)),
        ih fun q hq => hl q (by simp [hq])]
  rw [hmap e.terms h]

theorem DecompAtom.eval_congr_below {R : Type*} [Ring R] [LT R] {n : ℕ} {a : DecompAtom}
    (h : a.VarsBelow n) {vI₁ vI₂ : ℕ → ℤ} {vR₁ vR₂ : ℕ → R}
    (heqI : ∀ i < n, vI₁ i = vI₂ i) (heqR : ∀ i < n, vR₁ i = vR₂ i) :
    a.eval vI₁ vR₁ ↔ a.eval vI₂ vR₂ := by
  cases a with
  | lia a =>
    cases a with
    | lt e => simp only [DecompAtom.eval_lia, LinAtom.eval_lt,
      LinExpr.eval_congr_below h heqI]
    | eq e => simp only [DecompAtom.eval_lia, LinAtom.eval_eq,
      LinExpr.eval_congr_below h heqI]
  | lra a =>
    cases a with
    | lt e => simp only [DecompAtom.eval_lra, LinAtom.eval_lt,
      LinExpr.eval_congr_below h heqR]
    | eq e => simp only [DecompAtom.eval_lra, LinAtom.eval_eq,
      LinExpr.eval_congr_below h heqR]

theorem BoolFormula.eval_decomp_congr_below {R : Type*} [Ring R] [LT R] {n : ℕ}
    {φ : BoolFormula DecompAtom} (h : φ.DecompVarsBelow n)
    {vI₁ vI₂ : ℕ → ℤ} {vR₁ vR₂ : ℕ → R}
    (heqI : ∀ i < n, vI₁ i = vI₂ i) (heqR : ∀ i < n, vR₁ i = vR₂ i) :
    φ.eval (DecompAtom.eval vI₁ vR₁) ↔ φ.eval (DecompAtom.eval vI₂ vR₂) :=
  BoolFormula.eval_congr_atoms fun a ha => DecompAtom.eval_congr_below (h a ha) heqI heqR

/-! ### Uniqueness of Integer and Fractional Parts -/

private theorem int_add_frac_unique {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] {i₁ i₂ : ℤ} {r₁ r₂ : R}
    (h₁ : 0 ≤ r₁ ∧ r₁ < 1) (h₂ : 0 ≤ r₂ ∧ r₂ < 1)
    (heq : (i₁ : R) + r₁ = (i₂ : R) + r₂) : i₁ = i₂ ∧ r₁ = r₂ := by
  have hf1 : ⌊(i₁ : R) + r₁⌋ = i₁ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h₁, add_zero]
  have hf2 : ⌊(i₂ : R) + r₂⌋ = i₂ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h₂, add_zero]
  have hi : i₁ = i₂ := by rw [← hf1, heq, hf2]
  subst hi
  exact ⟨rfl, by linarith⟩

/-! ### Separated Primitive Gadget Formulas -/

/-- `0 ≤ x_v^real ∧ x_v^real < 1`. -/
@[expose] def fracBoundFormula (v : ℕ) : BoolFormula DecompAtom :=
  .and (.not (.atom (.lra (.lt (.var v))))) (.atom (.lra (.lt ⟨-1, [(1, v)]⟩)))

/-- Sort constraint for variable `v`: `x_v^real = 0` for integer variables, `0 ≤ x_v^real < 1`
for real variables. -/
@[expose] def sortConstrFormula (isInt : Bool) (v : ℕ) : BoolFormula DecompAtom :=
  if isInt then .atom (.lra (.eq (.var v))) else fracBoundFormula v

/-- Separated constraint asserting `x_v = c` (`x_v^int = c ∧ x_v^real = 0`). -/
@[expose] def varConstFormula (v : ℕ) (c : ℤ) : BoolFormula DecompAtom :=
  .and (.atom (.lia (.eq ⟨-c, [(1, v)]⟩))) (.atom (.lra (.eq (.var v))))

/-- Separated constraint asserting `x_u = x_{u₁} + x_{u₂}` (`main.tex:784-788`). -/
@[expose] def varAddFormula (u₁ u₂ u : ℕ) : BoolFormula DecompAtom :=
  let carryLt : BoolFormula DecompAtom := .atom (.lra (.lt ⟨-1, [(1, u₁), (1, u₂)]⟩))
  let eqInt0 : BoolFormula DecompAtom := .atom (.lia (.eq ⟨0, [(1, u₁), (1, u₂), (-1, u)]⟩))
  let eqReal0 : BoolFormula DecompAtom := .atom (.lra (.eq ⟨0, [(1, u₁), (1, u₂), (-1, u)]⟩))
  let eqInt1 : BoolFormula DecompAtom := .atom (.lia (.eq ⟨1, [(1, u₁), (1, u₂), (-1, u)]⟩))
  let eqReal1 : BoolFormula DecompAtom := .atom (.lra (.eq ⟨-1, [(1, u₁), (1, u₂), (-1, u)]⟩))
  .and (fracBoundFormula u)
    (.and (carryLt.imp (.and eqInt0 eqReal0))
      ((BoolFormula.not carryLt).imp (.and eqInt1 eqReal1)))

/-- Separated constraint asserting `x_u = -x_{u₁}`. -/
@[expose] def varNegFormula (u₁ u : ℕ) : BoolFormula DecompAtom :=
  let rZero : BoolFormula DecompAtom := .atom (.lra (.eq (.var u₁)))
  let eqInt0 : BoolFormula DecompAtom := .atom (.lia (.eq ⟨0, [(1, u₁), (1, u)]⟩))
  let eqReal0 : BoolFormula DecompAtom := .atom (.lra (.eq (.var u)))
  let eqInt1 : BoolFormula DecompAtom := .atom (.lia (.eq ⟨1, [(1, u₁), (1, u)]⟩))
  let eqReal1 : BoolFormula DecompAtom := .atom (.lra (.eq ⟨-1, [(1, u₁), (1, u)]⟩))
  .and (fracBoundFormula u)
    (.and (rZero.imp (.and eqInt0 eqReal0))
      ((BoolFormula.not rZero).imp (.and eqInt1 eqReal1)))

/-- Separated constraint asserting `x_u = ⌊x_{u₁}⌋` (`main.tex:790`). -/
@[expose] def varFloorFormula (u₁ u : ℕ) : BoolFormula DecompAtom :=
  .and (.atom (.lia (.eq ⟨0, [(1, u₁), (-1, u)]⟩))) (.atom (.lra (.eq (.var u))))

/-- Separated comparison `x_{u₁} < x_{u₂}`:
`u₁^int < u₂^int ∨ (u₁^int = u₂^int ∧ u₁^real < u₂^real)`. -/
@[expose] def ltDecompFormula (u₁ u₂ : ℕ) : BoolFormula DecompAtom :=
  .or (.atom (.lia (.lt ⟨0, [(1, u₁), (-1, u₂)]⟩)))
    (.and (.atom (.lia (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩)))
      (.atom (.lra (.lt ⟨0, [(1, u₁), (-1, u₂)]⟩))))

/-- Separated equality `x_{u₁} = x_{u₂}`: `u₁^int = u₂^int ∧ u₁^real = u₂^real`. -/
@[expose] def eqDecompFormula (u₁ u₂ : ℕ) : BoolFormula DecompAtom :=
  .and (.atom (.lia (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩)))
    (.atom (.lra (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩)))

private theorem eval_fracBoundFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (valI : ℕ → ℤ) (valR : ℕ → R) (v : ℕ) :
    (fracBoundFormula v).eval (DecompAtom.eval valI valR) ↔ 0 ≤ valR v ∧ valR v < 1 := by
  simp only [fracBoundFormula, BoolFormula.eval_atom,     BoolFormula.eval_not,
    BoolFormula.eval_and,       DecompAtom.eval_lra, LinAtom.eval_lt, LinExpr.var_const,
      LinExpr.var_terms,
    LinExpr.eval_eq_const_add_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, zero_add, add_zero, not_lt]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

private theorem eval_sortConstrFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (valI : ℕ → ℤ) (valR : ℕ → R) (isInt : Bool) (v : ℕ) :
    (sortConstrFormula isInt v).eval (DecompAtom.eval valI valR) ↔
      (0 ≤ valR v ∧ valR v < 1) ∧ (isInt = true → valR v = 0) := by
  cases isInt
  · simp [sortConstrFormula, eval_fracBoundFormula]
  · simp only [sortConstrFormula, ↓reduceIte, BoolFormula.eval_atom,       DecompAtom.eval_lra,
    LinAtom.eval_eq,
      LinExpr.eval_var, true_implies]
    exact ⟨fun h => ⟨⟨by linarith, by linarith [zero_lt_one (α := R)]⟩, h⟩, fun h => h.2⟩

private theorem eval_varConstFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (valI : ℕ → ℤ) (valR : ℕ → R) (v : ℕ) (c : ℤ) :
    (varConstFormula v c).eval (DecompAtom.eval valI valR) ↔
      (0 ≤ valR v ∧ valR v < 1) ∧ (valI v : R) + valR v = (c : R) ∧ valR v = 0 := by
  simp only [varConstFormula, BoolFormula.eval_atom,     BoolFormula.eval_and, DecompAtom.eval_lia,
      DecompAtom.eval_lra, LinAtom.eval_eq, LinExpr.var_const, LinExpr.var_terms,
    LinExpr.eval_eq_const_add_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_id,
    Int.cast_zero, Int.cast_one, one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨h1, h2⟩
    have hi : valI v = c := by omega
    refine ⟨⟨by linarith, by linarith [zero_lt_one (α := R)]⟩, ?_, h2⟩
    rw [hi, h2, add_zero]
  · rintro ⟨_, heq, hr⟩
    rw [hr, add_zero] at heq
    have hi : valI v = c := Int.cast_injective heq
    exact ⟨by omega, hr⟩

private theorem eval_varAddFormula {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (valI : ℕ → ℤ) (valR : ℕ → R) {u₁ u₂ u : ℕ}
    (h₁ : 0 ≤ valR u₁ ∧ valR u₁ < 1) (h₂ : 0 ≤ valR u₂ ∧ valR u₂ < 1) :
    (varAddFormula u₁ u₂ u).eval (DecompAtom.eval valI valR) ↔
      (0 ≤ valR u ∧ valR u < 1) ∧
      (valI u : R) + valR u = ((valI u₁ : R) + valR u₁) + ((valI u₂ : R) + valR u₂) := by
  simp only [varAddFormula, BoolFormula.eval_atom,     BoolFormula.eval_not, BoolFormula.eval_and,
    BoolFormula.eval_imp,
      eval_fracBoundFormula,
    DecompAtom.eval_lia, DecompAtom.eval_lra, LinAtom.eval_lt, LinAtom.eval_eq,
      LinExpr.eval_eq_const_add_sum, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.cast_id, Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, neg_one_mul,
    zero_add, add_zero, not_lt]
  constructor
  · rintro ⟨hu, hlt, hge⟩
    refine ⟨hu, ?_⟩
    by_cases hc : valR u₁ + valR u₂ < 1
    · obtain ⟨hi, hr⟩ := hlt (by linarith)
      have hi' : valI u = valI u₁ + valI u₂ := by omega
      rw [hi', Int.cast_add]; linarith
    · obtain ⟨hi, hr⟩ := hge (by linarith)
      have hi' : valI u = valI u₁ + valI u₂ + 1 := by omega
      rw [hi', Int.cast_add, Int.cast_add, Int.cast_one]; linarith
  · rintro ⟨hu, heq⟩
    refine ⟨hu, fun hc => ?_, fun hc => ?_⟩
    · have hsumR : 0 ≤ valR u₁ + valR u₂ ∧ valR u₁ + valR u₂ < 1 := ⟨by linarith, by linarith⟩
      have heq' : (valI u : R) + valR u = ((valI u₁ + valI u₂ : ℤ) : R) + (valR u₁ + valR u₂) := by
        rw [Int.cast_add]; linarith
      obtain ⟨hi, hr⟩ := int_add_frac_unique hu hsumR heq'
      exact ⟨by omega, by linarith⟩
    · have hsumR : 0 ≤ valR u₁ + valR u₂ - 1 ∧ valR u₁ + valR u₂ - 1 < 1 :=
        ⟨by linarith, by linarith⟩
      have heq' : (valI u : R) + valR u =
          ((valI u₁ + valI u₂ + 1 : ℤ) : R) + (valR u₁ + valR u₂ - 1) := by
        rw [Int.cast_add, Int.cast_add, Int.cast_one]; linarith
      obtain ⟨hi, hr⟩ := int_add_frac_unique hu hsumR heq'
      exact ⟨by omega, by linarith⟩

private theorem eval_varNegFormula {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (valI : ℕ → ℤ) (valR : ℕ → R) {u₁ u : ℕ}
    (h₁ : 0 ≤ valR u₁ ∧ valR u₁ < 1) :
    (varNegFormula u₁ u).eval (DecompAtom.eval valI valR) ↔
      (0 ≤ valR u ∧ valR u < 1) ∧
      (valI u : R) + valR u = -((valI u₁ : R) + valR u₁) := by
  simp only [varNegFormula, BoolFormula.eval_atom,     BoolFormula.eval_not, BoolFormula.eval_and,
    BoolFormula.eval_imp,
      eval_fracBoundFormula,
    DecompAtom.eval_lia, DecompAtom.eval_lra, LinAtom.eval_eq, LinExpr.var_const,
      LinExpr.var_terms, LinExpr.eval_eq_const_add_sum, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Int.cast_id, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨hu, hz, hnz⟩
    refine ⟨hu, ?_⟩
    by_cases hr : valR u₁ = 0
    · obtain ⟨hi, hru⟩ := hz hr
      have hi' : valI u = -valI u₁ := by omega
      rw [hi', Int.cast_neg, hru, hr]; ring
    · obtain ⟨hi, hru⟩ := hnz hr
      have hi' : valI u = -valI u₁ - 1 := by omega
      rw [hi', Int.cast_sub, Int.cast_neg, Int.cast_one]; linarith
  · rintro ⟨hu, heq⟩
    refine ⟨hu, fun hr => ?_, fun hr => ?_⟩
    · have heq' : (valI u : R) + valR u = ((-valI u₁ : ℤ) : R) + 0 := by
        rw [hr, add_zero] at heq; rw [Int.cast_neg, add_zero]; exact heq
      obtain ⟨hi, hru⟩ := int_add_frac_unique hu
        ⟨le_refl 0, zero_lt_one⟩ heq'
      exact ⟨by omega, hru⟩
    · have hpos : 0 < valR u₁ := lt_of_le_of_ne h₁.1 (Ne.symm hr)
      have hsub : 0 ≤ 1 - valR u₁ ∧ 1 - valR u₁ < 1 := ⟨by linarith, by linarith⟩
      have heq' : (valI u : R) + valR u = ((-valI u₁ - 1 : ℤ) : R) + (1 - valR u₁) := by
        rw [Int.cast_sub, Int.cast_neg, Int.cast_one]; linarith
      obtain ⟨hi, hru⟩ := int_add_frac_unique hu hsub heq'
      exact ⟨by omega, by linarith⟩

private theorem eval_varFloorFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (valI : ℕ → ℤ) (valR : ℕ → R) {u₁ u : ℕ}
    (h₁ : 0 ≤ valR u₁ ∧ valR u₁ < 1) :
    (varFloorFormula u₁ u).eval (DecompAtom.eval valI valR) ↔
      (0 ≤ valR u ∧ valR u < 1) ∧
      (valI u : R) + valR u = (⌊(valI u₁ : R) + valR u₁⌋ : R) := by
  have hfl : ⌊(valI u₁ : R) + valR u₁⌋ = valI u₁ := by
    rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr h₁, add_zero]
  rw [hfl]
  simp only [varFloorFormula, BoolFormula.eval_atom,     BoolFormula.eval_and, DecompAtom.eval_lia,
      DecompAtom.eval_lra, LinAtom.eval_eq, LinExpr.var_const, LinExpr.var_terms,
    LinExpr.eval_eq_const_add_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.cast_id,
    Int.cast_zero, Int.cast_one, one_mul, neg_one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨hi, hr⟩
    have hi' : valI u = valI u₁ := by omega
    exact ⟨⟨by linarith, by linarith [zero_lt_one (α := R)]⟩, by rw [hi', hr, add_zero]⟩
  · rintro ⟨hu, heq⟩
    have heq' : (valI u : R) + valR u = (valI u₁ : R) + 0 := by linarith
    obtain ⟨hi, hr⟩ := int_add_frac_unique hu ⟨le_refl 0, zero_lt_one⟩ heq'
    exact ⟨by omega, hr⟩

private theorem eval_ltDecompFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] (valI : ℕ → ℤ) (valR : ℕ → R) {u₁ u₂ : ℕ}
    (h₁ : 0 ≤ valR u₁ ∧ valR u₁ < 1) (h₂ : 0 ≤ valR u₂ ∧ valR u₂ < 1) :
    (ltDecompFormula u₁ u₂).eval (DecompAtom.eval valI valR) ↔
      (valI u₁ : R) + valR u₁ < (valI u₂ : R) + valR u₂ := by
  simp only [ltDecompFormula, BoolFormula.eval_atom,     BoolFormula.eval_and, BoolFormula.eval_or,
    DecompAtom.eval_lia,
      DecompAtom.eval_lra, LinAtom.eval_lt, LinAtom.eval_eq, LinExpr.eval_eq_const_add_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_id, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, neg_one_mul, zero_add, add_zero]
  constructor
  · rintro (hlt | ⟨heq, hr⟩)
    · have hi : valI u₁ + 1 ≤ valI u₂ := by omega
      have hiR : (valI u₁ : R) + 1 ≤ (valI u₂ : R) := by exact_mod_cast hi
      linarith
    · have hi : valI u₁ = valI u₂ := by omega
      rw [hi]; linarith
  · intro hlt
    rcases lt_trichotomy (valI u₁) (valI u₂) with hltI | heqI | hgtI
    · left; omega
    · right; exact ⟨by omega, by rw [heqI] at hlt; linarith⟩
    · exfalso
      have hi : valI u₂ + 1 ≤ valI u₁ := by omega
      have hiR : (valI u₂ : R) + 1 ≤ (valI u₁ : R) := by exact_mod_cast hi
      linarith

private theorem eval_eqDecompFormula {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] (valI : ℕ → ℤ) (valR : ℕ → R) {u₁ u₂ : ℕ}
    (h₁ : 0 ≤ valR u₁ ∧ valR u₁ < 1) (h₂ : 0 ≤ valR u₂ ∧ valR u₂ < 1) :
    (eqDecompFormula u₁ u₂).eval (DecompAtom.eval valI valR) ↔
      (valI u₁ : R) + valR u₁ = (valI u₂ : R) + valR u₂ := by
  simp only [eqDecompFormula, BoolFormula.eval_atom,     BoolFormula.eval_and, DecompAtom.eval_lia,
      DecompAtom.eval_lra, LinAtom.eval_eq, LinExpr.eval_eq_const_add_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_id, Int.cast_neg,
    Int.cast_one, Int.cast_zero, one_mul, neg_one_mul, zero_add, add_zero]
  constructor
  · rintro ⟨hi, hr⟩
    have hi' : valI u₁ = valI u₂ := by omega
    rw [hi']; linarith
  · intro heq
    obtain ⟨hi, hr⟩ := int_add_frac_unique h₁ h₂ heq
    exact ⟨by omega, by linarith⟩

/-! ### Term and Formula Flattening -/

/-- Structural flattening of a `LIRATerm` into `(rootVar, nextVar', constrs)`.
Processes the right child of `.add` before the left child so the recursion matches a left fold over
`t.tokens.reverse`. -/
@[expose] def flattenTermAux (numOrig nextVar : ℕ) :
    LIRATerm → ℕ × ℕ × List (BoolFormula DecompAtom)
  | .const c => (nextVar, nextVar + 1, [varConstFormula nextVar c])
  | .var k =>
    if k < numOrig then (k, nextVar, [])
    else (nextVar, nextVar + 1, [varConstFormula nextVar 0])
  | .add t₁ t₂ =>
    let (u₂, nv₂, cs₂) := flattenTermAux numOrig nextVar t₂
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig nv₂ t₁
    (nv₁, nv₁ + 1, varAddFormula u₁ u₂ nv₁ :: (cs₁ ++ cs₂))
  | .neg t =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig nextVar t
    (nv₁, nv₁ + 1, varNegFormula u₁ nv₁ :: cs₁)
  | .floor t =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig nextVar t
    (nv₁, nv₁ + 1, varFloorFormula u₁ nv₁ :: cs₁)

@[simp] theorem flattenTermAux_const (numOrig nextVar : ℕ) (c : ℤ) :
    flattenTermAux numOrig nextVar (.const c) =
      (nextVar, nextVar + 1, [varConstFormula nextVar c]) := rfl
@[simp] theorem flattenTermAux_var (numOrig nextVar k : ℕ) :
    flattenTermAux numOrig nextVar (.var k) =
      if k < numOrig then (k, nextVar, [])
      else (nextVar, nextVar + 1, [varConstFormula nextVar 0]) := rfl
@[simp] theorem flattenTermAux_add (numOrig nextVar : ℕ) (t₁ t₂ : LIRATerm) :
    flattenTermAux numOrig nextVar (.add t₁ t₂) =
      let r₂ := flattenTermAux numOrig nextVar t₂
      let r₁ := flattenTermAux numOrig r₂.2.1 t₁
      (r₁.2.1, r₁.2.1 + 1, varAddFormula r₁.1 r₂.1 r₁.2.1 :: (r₁.2.2 ++ r₂.2.2)) := rfl
@[simp] theorem flattenTermAux_neg (numOrig nextVar : ℕ) (t : LIRATerm) :
    flattenTermAux numOrig nextVar (.neg t) =
      let r := flattenTermAux numOrig nextVar t
      (r.2.1, r.2.1 + 1, varNegFormula r.1 r.2.1 :: r.2.2) := rfl
@[simp] theorem flattenTermAux_floor (numOrig nextVar : ℕ) (t : LIRATerm) :
    flattenTermAux numOrig nextVar (.floor t) =
      let r := flattenTermAux numOrig nextVar t
      (r.2.1, r.2.1 + 1, varFloorFormula r.1 r.2.1 :: r.2.2) := rfl

/-- Structural decomposition of a `BoolFormula LIRAAtom` into `(nextVar', constrs, outFormula)`. -/
@[expose] def decompBodyAux (numOrig nextVar : ℕ) :
    BoolFormula LIRAAtom → ℕ × List (BoolFormula DecompAtom) × BoolFormula DecompAtom
  | .atom (.lt t₁ t₂) =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig nextVar t₁
    let (u₂, nv₂, cs₂) := flattenTermAux numOrig nv₁ t₂
    (nv₂, cs₂ ++ cs₁, ltDecompFormula u₁ u₂)
  | .atom (.eq t₁ t₂) =>
    let (u₁, nv₁, cs₁) := flattenTermAux numOrig nextVar t₁
    let (u₂, nv₂, cs₂) := flattenTermAux numOrig nv₁ t₂
    (nv₂, cs₂ ++ cs₁, eqDecompFormula u₁ u₂)
  | .tt => (nextVar, [], .tt)
  | .ff => (nextVar, [], .ff)
  | .not φ =>
    let (nv, cs, ψ) := decompBodyAux numOrig nextVar φ
    (nv, cs, .not ψ)
  | .and φ₁ φ₂ =>
    let (nv₁, cs₁, ψ₁) := decompBodyAux numOrig nextVar φ₁
    let (nv₂, cs₂, ψ₂) := decompBodyAux numOrig nv₁ φ₂
    (nv₂, cs₂ ++ cs₁, .and ψ₁ ψ₂)
  | .or φ₁ φ₂ =>
    let (nv₁, cs₁, ψ₁) := decompBodyAux numOrig nextVar φ₁
    let (nv₂, cs₂, ψ₂) := decompBodyAux numOrig nv₁ φ₂
    (nv₂, cs₂ ++ cs₁, .or ψ₁ ψ₂)

@[simp] theorem decompBodyAux_atom_lt (numOrig nextVar : ℕ) (t₁ t₂ : LIRATerm) :
    decompBodyAux numOrig nextVar (.atom (.lt t₁ t₂)) =
      let r₁ := flattenTermAux numOrig nextVar t₁
      let r₂ := flattenTermAux numOrig r₁.2.1 t₂
      (r₂.2.1, r₂.2.2 ++ r₁.2.2, ltDecompFormula r₁.1 r₂.1) := rfl
@[simp] theorem decompBodyAux_atom_eq (numOrig nextVar : ℕ) (t₁ t₂ : LIRATerm) :
    decompBodyAux numOrig nextVar (.atom (.eq t₁ t₂)) =
      let r₁ := flattenTermAux numOrig nextVar t₁
      let r₂ := flattenTermAux numOrig r₁.2.1 t₂
      (r₂.2.1, r₂.2.2 ++ r₁.2.2, eqDecompFormula r₁.1 r₂.1) := rfl
@[simp] theorem decompBodyAux_tt (numOrig nextVar : ℕ) :
    decompBodyAux numOrig nextVar .tt = (nextVar, [], .tt) := rfl
@[simp] theorem decompBodyAux_ff (numOrig nextVar : ℕ) :
    decompBodyAux numOrig nextVar .ff = (nextVar, [], .ff) := rfl
@[simp] theorem decompBodyAux_not (numOrig nextVar : ℕ) (φ : BoolFormula LIRAAtom) :
    decompBodyAux numOrig nextVar (.not φ) =
      let r := decompBodyAux numOrig nextVar φ
      (r.1, r.2.1, .not r.2.2) := rfl
@[simp] theorem decompBodyAux_and (numOrig nextVar : ℕ) (φ₁ φ₂ : BoolFormula LIRAAtom) :
    decompBodyAux numOrig nextVar (.and φ₁ φ₂) =
      let r₁ := decompBodyAux numOrig nextVar φ₁
      let r₂ := decompBodyAux numOrig r₁.1 φ₂
      (r₂.1, r₂.2.1 ++ r₁.2.1, .and r₁.2.2 r₂.2.2) := rfl
@[simp] theorem decompBodyAux_or (numOrig nextVar : ℕ) (φ₁ φ₂ : BoolFormula LIRAAtom) :
    decompBodyAux numOrig nextVar (.or φ₁ φ₂) =
      let r₁ := decompBodyAux numOrig nextVar φ₁
      let r₂ := decompBodyAux numOrig r₁.1 φ₂
      (r₂.1, r₂.2.1 ++ r₁.2.1, .or r₁.2.2 r₂.2.2) := rfl

/-- Linear-sized, polynomial-time decomposition of an existential LIRA formula into a separated
existential Boolean combination of pure Presburger and pure LRA formulas
(**Lemma `lem:decomposition`**, `main.tex:771-800`). -/
@[expose, simps] def decomposeLIRA (φ : ExLIRAFormula) : ExDecompFormula :=
  let m := φ.freeSorts.length
  let numOrig := m + φ.boundSorts.length
  let (finalNV, constrs, outFormula) := decompBodyAux numOrig numOrig φ.body
  let sortConstrs := (φ.freeSorts ++ φ.boundSorts).zipIdx.map fun p => sortConstrFormula p.1 p.2
  { numFree := m
    numBoundInt := finalNV - m
    numBoundReal := finalNV - m
    body := .and outFormula (.and (BoolFormula.conjList sortConstrs)
      (BoolFormula.conjList constrs)) }

/-- Atoms of `fracBoundFormula v`. -/
theorem atoms_fracBoundFormula (v : ℕ) :
    (fracBoundFormula v).atoms = [.lra (.lt (.var v)), .lra (.lt ⟨-1, [(1, v)]⟩)] := rfl

/-- Atoms of `sortConstrFormula isInt v`. -/
theorem atoms_sortConstrFormula (isInt : Bool) (v : ℕ) :
    (sortConstrFormula isInt v).atoms =
      if isInt then [.lra (.eq (.var v))] else (fracBoundFormula v).atoms := by
  cases isInt <;> rfl
/-- Atoms of `varConstFormula v c`. -/
theorem atoms_varConstFormula (v : ℕ) (c : ℤ) :
    (varConstFormula v c).atoms = [.lia (.eq ⟨-c, [(1, v)]⟩), .lra (.eq (.var v))] := rfl
/-- Atoms of `varAddFormula u₁ u₂ u`. -/
theorem atoms_varAddFormula (u₁ u₂ u : ℕ) :
    (varAddFormula u₁ u₂ u).atoms =
      (fracBoundFormula u).atoms ++
        [.lra (.lt ⟨-1, [(1, u₁), (1, u₂)]⟩),
         .lia (.eq ⟨0, [(1, u₁), (1, u₂), (-1, u)]⟩),
         .lra (.eq ⟨0, [(1, u₁), (1, u₂), (-1, u)]⟩),
         .lra (.lt ⟨-1, [(1, u₁), (1, u₂)]⟩),
         .lia (.eq ⟨1, [(1, u₁), (1, u₂), (-1, u)]⟩),
         .lra (.eq ⟨-1, [(1, u₁), (1, u₂), (-1, u)]⟩)] := rfl

/-- Atoms of `varNegFormula u₁ u`. -/
theorem atoms_varNegFormula (u₁ u : ℕ) :
    (varNegFormula u₁ u).atoms =
      (fracBoundFormula u).atoms ++
        [.lra (.eq (.var u₁)),
         .lia (.eq ⟨0, [(1, u₁), (1, u)]⟩),
         .lra (.eq (.var u)),
         .lra (.eq (.var u₁)),
         .lia (.eq ⟨1, [(1, u₁), (1, u)]⟩),
         .lra (.eq ⟨-1, [(1, u₁), (1, u)]⟩)] := rfl

/-- Atoms of `varFloorFormula u₁ u`. -/
theorem atoms_varFloorFormula (u₁ u : ℕ) :
    (varFloorFormula u₁ u).atoms =
      [.lia (.eq ⟨0, [(1, u₁), (-1, u)]⟩), .lra (.eq (.var u))] := rfl

/-- Atoms of `ltDecompFormula u₁ u₂`. -/
theorem atoms_ltDecompFormula (u₁ u₂ : ℕ) :
    (ltDecompFormula u₁ u₂).atoms =
      [.lia (.lt ⟨0, [(1, u₁), (-1, u₂)]⟩),
       .lia (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩),
       .lra (.lt ⟨0, [(1, u₁), (-1, u₂)]⟩)] := rfl

/-- Atoms of `eqDecompFormula u₁ u₂`. -/
theorem atoms_eqDecompFormula (u₁ u₂ : ℕ) :
    (eqDecompFormula u₁ u₂).atoms =
      [.lia (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩),
       .lra (.eq ⟨0, [(1, u₁), (-1, u₂)]⟩)] := rfl
/-! ### Variable Bounds and Semantic Correctness -/

private theorem varsBelow_fracBound {n v : ℕ} (hv : v < n) :
    (fracBoundFormula v).DecompVarsBelow n := by
  intro a ha
  simp only [fracBoundFormula, BoolFormula.atoms_atom,     BoolFormula.atoms_not,
    BoolFormula.atoms_and,       List.mem_append, List.mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    · intro p hp; simp only [LinExpr.var_terms,
      List.mem_singleton] at hp; subst hp; exact hv
private theorem varsBelow_varConst {n v : ℕ} (c : ℤ) (hv : v < n) :
    (varConstFormula v c).DecompVarsBelow n := by
  intro a ha
  simp only [varConstFormula, BoolFormula.atoms_atom,     BoolFormula.atoms_and,
    List.mem_append, List.mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    · intro p hp; simp only [LinExpr.var_terms,
      List.mem_singleton] at hp; subst hp; exact hv
private theorem varsBelow_varAdd {n u₁ u₂ u : ℕ} (h₁ : u₁ < n) (h₂ : u₂ < n) (hu : u < n) :
    (varAddFormula u₁ u₂ u).DecompVarsBelow n := by
  intro a ha
  simp only [varAddFormula, fracBoundFormula, BoolFormula.imp_eq_or_not, BoolFormula.atoms_atom,
    BoolFormula.atoms_not, BoolFormula.atoms_and,
      BoolFormula.atoms_or, List.mem_append,
    List.mem_singleton] at ha
  rcases ha with (rfl | rfl) | ((rfl | (rfl | rfl)) | (rfl | (rfl | rfl))) <;>
    · intro p hp; simp only [LinExpr.var_terms, List.mem_cons, List.not_mem_nil,
      or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption

private theorem varsBelow_varNeg {n u₁ u : ℕ} (h₁ : u₁ < n) (hu : u < n) :
    (varNegFormula u₁ u).DecompVarsBelow n := by
  intro a ha
  simp only [varNegFormula, fracBoundFormula, BoolFormula.imp_eq_or_not, BoolFormula.atoms_atom,
    BoolFormula.atoms_not, BoolFormula.atoms_and,
      BoolFormula.atoms_or, List.mem_append,
    List.mem_singleton] at ha
  rcases ha with (rfl | rfl) | ((rfl | (rfl | rfl)) | (rfl | (rfl | rfl))) <;>
    · intro p hp; simp only [LinExpr.var_terms, List.mem_cons, List.not_mem_nil,
      or_false] at hp
      rcases hp with rfl | rfl <;> assumption

private theorem varsBelow_varFloor {n u₁ u : ℕ} (h₁ : u₁ < n) (hu : u < n) :
    (varFloorFormula u₁ u).DecompVarsBelow n := by
  intro a ha
  simp only [varFloorFormula, BoolFormula.atoms_atom,     BoolFormula.atoms_and,
    List.mem_append, List.mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    · intro p hp; simp only [LinExpr.var_terms, List.mem_cons, List.not_mem_nil,
      or_false] at hp
      rcases hp with rfl | rfl <;> assumption

private theorem varsBelow_ltDecomp {n u₁ u₂ : ℕ} (h₁ : u₁ < n) (h₂ : u₂ < n) :
    (ltDecompFormula u₁ u₂).DecompVarsBelow n := by
  intro a ha
  simp only [ltDecompFormula, BoolFormula.atoms_atom,     BoolFormula.atoms_and,
    BoolFormula.atoms_or,       List.mem_append, List.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;>
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

private theorem varsBelow_eqDecomp {n u₁ u₂ : ℕ} (h₁ : u₁ < n) (h₂ : u₂ < n) :
    (eqDecompFormula u₁ u₂).DecompVarsBelow n := by
  intro a ha
  simp only [eqDecompFormula, BoolFormula.atoms_atom,     BoolFormula.atoms_and,
    List.mem_append, List.mem_singleton] at ha
  rcases ha with rfl | rfl <;>
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> assumption

private theorem flattenTermAux_bounds {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar)
    (t : LIRATerm) :
    let (u, nv, cs) := flattenTermAux numOrig nextVar t
    nextVar ≤ nv ∧ u < nv ∧ ∀ c ∈ cs, c.DecompVarsBelow nv := by
  induction t generalizing nextVar with
  | const c =>
    refine ⟨by omega, by omega, fun ψ hψ => ?_⟩
    simp only [List.mem_singleton] at hψ
    subst hψ
    exact varsBelow_varConst c (by omega)
  | var k =>
    dsimp only [flattenTermAux]
    split_ifs with hk
    · exact ⟨le_refl _, by omega, fun _ h => by simp at h⟩
    · refine ⟨by omega, by omega, fun ψ hψ => ?_⟩
      simp only [List.mem_singleton] at hψ
      subst hψ
      exact varsBelow_varConst 0 (by omega)
  | add t₁ t₂ ih₁ ih₂ =>
    dsimp only [flattenTermAux]
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ hle
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ (le_trans hle h2a)
    refine ⟨by omega, by omega, fun ψ hψ => ?_⟩
    simp only [List.mem_cons, List.mem_append] at hψ
    rcases hψ with rfl | h1 | h2
    · exact varsBelow_varAdd (by omega) (by omega) (by omega)
    · exact (h1c ψ h1).mono (by omega)
    · exact (h2c ψ h2).mono (by omega)
  | neg t ih =>
    dsimp only [flattenTermAux]
    obtain ⟨h1a, h1b, h1c⟩ := ih hle
    refine ⟨by omega, by omega, fun ψ hψ => ?_⟩
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | h1
    · exact varsBelow_varNeg (by omega) (by omega)
    · exact (h1c ψ h1).mono (by omega)
  | floor t ih =>
    dsimp only [flattenTermAux]
    obtain ⟨h1a, h1b, h1c⟩ := ih hle
    refine ⟨by omega, by omega, fun ψ hψ => ?_⟩
    simp only [List.mem_cons] at hψ
    rcases hψ with rfl | h1
    · exact varsBelow_varFloor (by omega) (by omega)
    · exact (h1c ψ h1).mono (by omega)

private theorem decompBodyAux_bounds {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar)
    (φ : BoolFormula LIRAAtom) :
    let (nv, cs, ψ) := decompBodyAux numOrig nextVar φ
    nextVar ≤ nv ∧ ψ.DecompVarsBelow nv ∧ ∀ c ∈ cs, c.DecompVarsBelow nv := by
  induction φ generalizing nextVar with
  | atom a =>
    cases a with
    | lt t₁ t₂ =>
      dsimp only [decompBodyAux]
      obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨h2a, h2b, h2c⟩ := flattenTermAux_bounds (le_trans hle h1a) t₂
      refine ⟨by omega, varsBelow_ltDecomp (by omega) h2b, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h2 | h1
      · exact h2c c h2
      · exact (h1c c h1).mono h2a
    | eq t₁ t₂ =>
      dsimp only [decompBodyAux]
      obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨h2a, h2b, h2c⟩ := flattenTermAux_bounds (le_trans hle h1a) t₂
      refine ⟨by omega, varsBelow_eqDecomp (by omega) h2b, fun c hc => ?_⟩
      rcases List.mem_append.mp hc with h2 | h1
      · exact h2c c h2
      · exact (h1c c h1).mono h2a
  | tt => exact ⟨le_refl _, fun _ h => by simp  at h, fun _ h => by simp at h⟩
  | ff => exact ⟨le_refl _, fun _ h => by simp  at h, fun _ h => by simp at h⟩
  | not φ ih => exact ih hle
  | and φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux]
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ hle
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ (le_trans hle h1a)
    refine ⟨by omega, ?_, fun c hc => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact (h1b a h1).mono h2a
      · exact h2b a h2
    · rcases List.mem_append.mp hc with h2 | h1
      · exact h2c c h2
      · exact (h1c c h1).mono h2a
  | or φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux]
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ hle
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ (le_trans hle h1a)
    refine ⟨by omega, ?_, fun c hc => ?_⟩
    · intro a ha
      rcases List.mem_append.mp ha with h1 | h2
      · exact (h1b a h1).mono h2a
      · exact h2b a h2
    · rcases List.mem_append.mp hc with h2 | h1
      · exact h2c c h2
      · exact (h1c c h1).mono h2a

private theorem flattenTermAux_sound {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar)
    (t : LIRATerm)
    {val : ℕ → R} {valI : ℕ → ℤ} {valR : ℕ → R}
    (horig : ∀ i < numOrig, (0 ≤ valR i ∧ valR i < 1) ∧ (valI i : R) + valR i = val i)
    (hzero : ∀ i, numOrig ≤ i → val i = 0)
    (hcs : ∀ c ∈ (flattenTermAux numOrig nextVar t).2.2, c.eval (DecompAtom.eval valI valR)) :
    let u := (flattenTermAux numOrig nextVar t).1
    (0 ≤ valR u ∧ valR u < 1) ∧ (valI u : R) + valR u = t.eval val := by
  induction t generalizing nextVar with
  | const c =>
    have h0 := hcs (varConstFormula nextVar c) (by simp [flattenTermAux])
    obtain ⟨hfr, heq, _⟩ := (eval_varConstFormula valI valR nextVar c).mp h0
    exact ⟨hfr, heq⟩
  | var k =>
    dsimp only [flattenTermAux] at hcs ⊢
    split_ifs at hcs ⊢ with hk
    · exact horig k hk
    · have h0 := hcs (varConstFormula nextVar 0) (by simp)
      obtain ⟨hfr, heq, _⟩ := (eval_varConstFormula valI valR nextVar 0).mp h0
      simp only [LIRATerm.eval_var,         hzero k (by omega)]
      exact ⟨hfr, by simpa using heq⟩
  | add t₁ t₂ ih₁ ih₂ =>
    dsimp only [flattenTermAux] at hcs ⊢
    obtain ⟨h2a, _, _⟩ := flattenTermAux_bounds hle t₂
    have htop := hcs _ List.mem_cons_self
    have hcs1 : ∀ c ∈ (flattenTermAux numOrig (flattenTermAux numOrig nextVar t₂).2.1 t₁).2.2,
        c.eval (DecompAtom.eval valI valR) := fun c hc => hcs c (by simp [hc])
    have hcs2 : ∀ c ∈ (flattenTermAux numOrig nextVar t₂).2.2,
        c.eval (DecompAtom.eval valI valR) := fun c hc => hcs c (by simp [hc])
    obtain ⟨hf2, he2⟩ := ih₂ hle hcs2
    obtain ⟨hf1, he1⟩ := ih₁ (le_trans hle h2a) hcs1
    obtain ⟨hfu, heu⟩ := (eval_varAddFormula valI valR hf1 hf2).mp htop
    exact ⟨hfu, by simp only [LIRATerm.eval_add,
      heu, he1, he2]⟩
  | neg t ih =>
    dsimp only [flattenTermAux] at hcs ⊢
    have htop := hcs _ List.mem_cons_self
    have hcs1 : ∀ c ∈ (flattenTermAux numOrig nextVar t).2.2,
        c.eval (DecompAtom.eval valI valR) := fun c hc => hcs c (by simp [hc])
    obtain ⟨hf1, he1⟩ := ih hle hcs1
    obtain ⟨hfu, heu⟩ := (eval_varNegFormula valI valR hf1).mp htop
    exact ⟨hfu, by simp only [      LIRATerm.eval_neg, heu, he1]⟩
  | floor t ih =>
    dsimp only [flattenTermAux] at hcs ⊢
    have htop := hcs _ List.mem_cons_self
    have hcs1 : ∀ c ∈ (flattenTermAux numOrig nextVar t).2.2,
        c.eval (DecompAtom.eval valI valR) := fun c hc => hcs c (by simp [hc])
    obtain ⟨hf1, he1⟩ := ih hle hcs1
    obtain ⟨hfu, heu⟩ := (eval_varFloorFormula valI valR hf1).mp htop
    exact ⟨hfu, by simp only [      LIRATerm.eval_floor, heu, he1]⟩

private theorem decompBodyAux_sound {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar) (φ : BoolFormula LIRAAtom)
    {val : ℕ → R} {valI : ℕ → ℤ} {valR : ℕ → R}
    (horig : ∀ i < numOrig, (0 ≤ valR i ∧ valR i < 1) ∧ (valI i : R) + valR i = val i)
    (hzero : ∀ i, numOrig ≤ i → val i = 0)
    (hcs : ∀ c ∈ (decompBodyAux numOrig nextVar φ).2.1, c.eval (DecompAtom.eval valI valR)) :
    (decompBodyAux numOrig nextVar φ).2.2.eval (DecompAtom.eval valI valR) ↔
      φ.eval (LIRAAtom.eval val) := by
  induction φ generalizing nextVar with
  | atom a =>
    cases a with
    | lt t₁ t₂ =>
      dsimp only [decompBodyAux] at hcs ⊢
      obtain ⟨h1a, _, _⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨hf1, he1⟩ := flattenTermAux_sound hle t₁ horig hzero
        (fun c hc => hcs c (by simp [hc]))
      obtain ⟨hf2, he2⟩ := flattenTermAux_sound (le_trans hle h1a) t₂ horig hzero
        (fun c hc => hcs c (by simp [hc]))
      rw [eval_ltDecompFormula valI valR hf1 hf2, he1, he2]; rfl
    | eq t₁ t₂ =>
      dsimp only [decompBodyAux] at hcs ⊢
      obtain ⟨h1a, _, _⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨hf1, he1⟩ := flattenTermAux_sound hle t₁ horig hzero
        (fun c hc => hcs c (by simp [hc]))
      obtain ⟨hf2, he2⟩ := flattenTermAux_sound (le_trans hle h1a) t₂ horig hzero
        (fun c hc => hcs c (by simp [hc]))
      rw [eval_eqDecompFormula valI valR hf1 hf2, he1, he2]; rfl
  | tt => rfl
  | ff => rfl
  | not φ ih => exact not_congr (ih hle hcs)
  | and φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux] at hcs ⊢
    obtain ⟨h1a, _, _⟩ := decompBodyAux_bounds hle φ₁
    exact and_congr
      (ih₁ hle fun c hc => hcs c (by simp [hc]))
      (ih₂ (le_trans hle h1a) fun c hc => hcs c (by simp [hc]))
  | or φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux] at hcs ⊢
    obtain ⟨h1a, _, _⟩ := decompBodyAux_bounds hle φ₁
    exact or_congr
      (ih₁ hle fun c hc => hcs c (by simp [hc]))
      (ih₂ (le_trans hle h1a) fun c hc => hcs c (by simp [hc]))

private theorem flattenTermAux_complete {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar)
    (t : LIRATerm) {val : ℕ → R} (hzero : ∀ i, numOrig ≤ i → val i = 0)
    (valI : ℕ → ℤ) (valR : ℕ → R)
    (horig : ∀ i < numOrig, (0 ≤ valR i ∧ valR i < 1) ∧ (valI i : R) + valR i = val i) :
    ∃ valI' valR',
      (∀ i < nextVar, valI' i = valI i ∧ valR' i = valR i) ∧
      (∀ c ∈ (flattenTermAux numOrig nextVar t).2.2, c.eval (DecompAtom.eval valI' valR')) ∧
      (0 ≤ valR' (flattenTermAux numOrig nextVar t).1 ∧
        valR' (flattenTermAux numOrig nextVar t).1 < 1) ∧
      (valI' (flattenTermAux numOrig nextVar t).1 : R) +
        valR' (flattenTermAux numOrig nextVar t).1 = t.eval val := by
  induction t generalizing nextVar valI valR with
  | const c =>
    refine ⟨Function.update valI nextVar c, Function.update valR nextVar 0, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
    · intro ψ hψ
      simp only [flattenTermAux, List.mem_singleton] at hψ
      subst hψ
      rw [eval_varConstFormula]
      simp [zero_lt_one]
    · simp [flattenTermAux, zero_lt_one]
    · simp [flattenTermAux]
  | var k =>
    dsimp only [flattenTermAux]
    split_ifs with hk
    · exact ⟨valI, valR, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp at h,
        (horig k hk).1, (horig k hk).2⟩
    · refine ⟨Function.update valI nextVar 0, Function.update valR nextVar 0, ?_, ?_, ?_, ?_⟩
      · intro i hi
        exact ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
      · intro ψ hψ
        simp only [List.mem_singleton] at hψ
        subst hψ
        rw [eval_varConstFormula]
        simp [zero_lt_one]
      · simp [zero_lt_one]
      · simp [hzero k (by omega)]
  | add t₁ t₂ ih₁ ih₂ =>
    dsimp only [flattenTermAux]
    obtain ⟨h2a, h2b, h2c⟩ := flattenTermAux_bounds hle t₂
    obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_bounds (le_trans hle h2a) t₁
    set u₂ := (flattenTermAux numOrig nextVar t₂).1
    set nv₂ := (flattenTermAux numOrig nextVar t₂).2.1
    set u₁ := (flattenTermAux numOrig nv₂ t₁).1
    set nv₁ := (flattenTermAux numOrig nv₂ t₁).2.1
    obtain ⟨vI₂, vR₂, hag₂, hcs₂, hf₂, he₂⟩ := ih₂ hle valI valR horig
    have horig₂ : ∀ i < numOrig, (0 ≤ vR₂ i ∧ vR₂ i < 1) ∧ (vI₂ i : R) + vR₂ i = val i := by
      intro i hi
      obtain ⟨hI, hR⟩ := hag₂ i (Nat.lt_of_lt_of_le hi hle)
      rw [hI, hR]; exact horig i hi
    obtain ⟨vI₁, vR₁, hag₁, hcs₁, hf₁, he₁⟩ := ih₁ (le_trans hle h2a) vI₂ vR₂ horig₂
    let s : R := t₁.eval val + t₂.eval val
    let vI' := Function.update vI₁ nv₁ ⌊s⌋
    let vR' := Function.update vR₁ nv₁ (s - (⌊s⌋ : R))
    have hfrS : 0 ≤ s - (⌊s⌋ : R) ∧ s - (⌊s⌋ : R) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le s), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)⟩
    have hag_nv₁ : ∀ i < nv₁, vI' i = vI₁ i ∧ vR' i = vR₁ i := fun i hi =>
      ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
    refine ⟨vI', vR', ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hag_nv₁ i (by omega)
      have h2 := hag₁ i (by omega)
      have h3 := hag₂ i hi
      exact ⟨h1.1.trans (h2.1.trans h3.1), h1.2.trans (h2.2.trans h3.2)⟩
    · intro ψ hψ
      simp only [List.mem_cons, List.mem_append] at hψ
      rcases hψ with rfl | h1 | h2
      · have hu₁' := hag_nv₁ u₁ h1b
        have hu₂' := hag_nv₁ u₂ (by omega)
        have hu₂'' := hag₁ u₂ h2b
        rw [eval_varAddFormula]
        · refine ⟨by simp only [vR', Function.update_self]; exact hfrS, ?_⟩
          change (vI₁ u₁ : R) + vR₁ u₁ = t₁.eval val at he₁
          change (vI₂ u₂ : R) + vR₂ u₂ = t₂.eval val at he₂
          simp only [vI', vR', Function.update_self, hu₁'.1, hu₁'.2, hu₂'.1, hu₂'.2,
            hu₂''.1, hu₂''.2, he₁, he₂, s]
          ring
        · rw [hu₁'.2]; exact hf₁
        · rw [hu₂'.2, hu₂''.2]; exact hf₂
      · exact (BoolFormula.eval_decomp_congr_below (h1c ψ h1)
          (fun i hi => (hag_nv₁ i hi).1) (fun i hi => (hag_nv₁ i hi).2)).mpr (hcs₁ ψ h1)
      · exact (BoolFormula.eval_decomp_congr_below (h2c ψ h2)
          (fun i hi => (hag_nv₁ i (by omega)).1.trans (hag₁ i hi).1)
          (fun i hi => (hag_nv₁ i (by omega)).2.trans (hag₁ i hi).2)).mpr (hcs₂ ψ h2)
    · simp only [vR', Function.update_self]; exact hfrS
    · simp [vI', vR', s]
  | neg t ih =>
    dsimp only [flattenTermAux]
    obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_bounds hle t
    set u₁ := (flattenTermAux numOrig nextVar t).1
    set nv₁ := (flattenTermAux numOrig nextVar t).2.1
    obtain ⟨vI₁, vR₁, hag₁, hcs₁, hf₁, he₁⟩ := ih hle valI valR horig
    let s : R := -t.eval val
    let vI' := Function.update vI₁ nv₁ ⌊s⌋
    let vR' := Function.update vR₁ nv₁ (s - (⌊s⌋ : R))
    have hfrS : 0 ≤ s - (⌊s⌋ : R) ∧ s - (⌊s⌋ : R) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le s), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one s)⟩
    have hag_nv₁ : ∀ i < nv₁, vI' i = vI₁ i ∧ vR' i = vR₁ i := fun i hi =>
      ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
    refine ⟨vI', vR', ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hag_nv₁ i (by omega)
      have h2 := hag₁ i hi
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · intro ψ hψ
      simp only [List.mem_cons] at hψ
      rcases hψ with rfl | h1
      · have hu₁' := hag_nv₁ u₁ h1b
        rw [eval_varNegFormula]
        · refine ⟨by simp only [vR', Function.update_self]; exact hfrS, ?_⟩
          change (vI₁ u₁ : R) + vR₁ u₁ = t.eval val at he₁
          simp only [vI', vR', Function.update_self, hu₁'.1, hu₁'.2, he₁, s]
          ring
        · rw [hu₁'.2]; exact hf₁
      · exact (BoolFormula.eval_decomp_congr_below (h1c ψ h1)
          (fun i hi => (hag_nv₁ i hi).1) (fun i hi => (hag_nv₁ i hi).2)).mpr (hcs₁ ψ h1)
    · simp only [vR', Function.update_self]; exact hfrS
    · simp [vI', vR', s]
  | floor t ih =>
    dsimp only [flattenTermAux]
    obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_bounds hle t
    set u₁ := (flattenTermAux numOrig nextVar t).1
    set nv₁ := (flattenTermAux numOrig nextVar t).2.1
    obtain ⟨vI₁, vR₁, hag₁, hcs₁, hf₁, he₁⟩ := ih hle valI valR horig
    let vI' := Function.update vI₁ nv₁ ⌊t.eval val⌋
    let vR' := Function.update vR₁ nv₁ 0
    have hag_nv₁ : ∀ i < nv₁, vI' i = vI₁ i ∧ vR' i = vR₁ i := fun i hi =>
      ⟨Function.update_of_ne (by omega) _ _, Function.update_of_ne (by omega) _ _⟩
    refine ⟨vI', vR', ?_, ?_, ?_, ?_⟩
    · intro i hi
      have h1 := hag_nv₁ i (by omega)
      have h2 := hag₁ i hi
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · intro ψ hψ
      simp only [List.mem_cons] at hψ
      rcases hψ with rfl | h1
      · have hu₁' := hag_nv₁ u₁ h1b
        rw [eval_varFloorFormula]
        · refine ⟨by simp [vR', zero_lt_one], ?_⟩
          change (vI₁ u₁ : R) + vR₁ u₁ = t.eval val at he₁
          simp only [vI', vR', Function.update_self, hu₁'.1, hu₁'.2, he₁, add_zero]
        · rw [hu₁'.2]; exact hf₁
      · exact (BoolFormula.eval_decomp_congr_below (h1c ψ h1)
          (fun i hi => (hag_nv₁ i hi).1) (fun i hi => (hag_nv₁ i hi).2)).mpr (hcs₁ ψ h1)
    · simp [vR', zero_lt_one]
    · simp [vI', vR']

private theorem decompBodyAux_complete {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [FloorRing R] {numOrig nextVar : ℕ} (hle : numOrig ≤ nextVar)
    (φ : BoolFormula LIRAAtom) {val : ℕ → R} (hzero : ∀ i, numOrig ≤ i → val i = 0)
    (valI : ℕ → ℤ) (valR : ℕ → R)
    (horig : ∀ i < numOrig, (0 ≤ valR i ∧ valR i < 1) ∧ (valI i : R) + valR i = val i) :
    ∃ valI' valR',
      (∀ i < nextVar, valI' i = valI i ∧ valR' i = valR i) ∧
      (∀ c ∈ (decompBodyAux numOrig nextVar φ).2.1, c.eval (DecompAtom.eval valI' valR')) := by
  induction φ generalizing nextVar valI valR with
  | atom a =>
    cases a with
    | lt t₁ t₂ =>
      dsimp only [decompBodyAux]
      obtain ⟨h1a, _, h1c⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨vI₁, vR₁, hag₁, hcs₁, _, _⟩ := flattenTermAux_complete hle t₁ hzero valI valR horig
      have horig₁ : ∀ i < numOrig, (0 ≤ vR₁ i ∧ vR₁ i < 1) ∧ (vI₁ i : R) + vR₁ i = val i := by
        intro i hi
        obtain ⟨hI, hR⟩ := hag₁ i (Nat.lt_of_lt_of_le hi hle)
        rw [hI, hR]; exact horig i hi
      obtain ⟨vI₂, vR₂, hag₂, hcs₂, _, _⟩ :=
        flattenTermAux_complete (le_trans hle h1a) t₂ hzero vI₁ vR₁ horig₁
      refine ⟨vI₂, vR₂, fun i hi => ?_, fun c hc => ?_⟩
      · have h2 := hag₂ i (Nat.lt_of_lt_of_le hi h1a)
        have h1 := hag₁ i hi
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · rcases List.mem_append.mp hc with h2 | h1
        · exact hcs₂ c h2
        · exact (BoolFormula.eval_decomp_congr_below (h1c c h1)
            (fun i hi => (hag₂ i hi).1) (fun i hi => (hag₂ i hi).2)).mpr (hcs₁ c h1)
    | eq t₁ t₂ =>
      dsimp only [decompBodyAux]
      obtain ⟨h1a, _, h1c⟩ := flattenTermAux_bounds hle t₁
      obtain ⟨vI₁, vR₁, hag₁, hcs₁, _, _⟩ := flattenTermAux_complete hle t₁ hzero valI valR horig
      have horig₁ : ∀ i < numOrig, (0 ≤ vR₁ i ∧ vR₁ i < 1) ∧ (vI₁ i : R) + vR₁ i = val i := by
        intro i hi
        obtain ⟨hI, hR⟩ := hag₁ i (Nat.lt_of_lt_of_le hi hle)
        rw [hI, hR]; exact horig i hi
      obtain ⟨vI₂, vR₂, hag₂, hcs₂, _, _⟩ :=
        flattenTermAux_complete (le_trans hle h1a) t₂ hzero vI₁ vR₁ horig₁
      refine ⟨vI₂, vR₂, fun i hi => ?_, fun c hc => ?_⟩
      · have h2 := hag₂ i (Nat.lt_of_lt_of_le hi h1a)
        have h1 := hag₁ i hi
        exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
      · rcases List.mem_append.mp hc with h2 | h1
        · exact hcs₂ c h2
        · exact (BoolFormula.eval_decomp_congr_below (h1c c h1)
            (fun i hi => (hag₂ i hi).1) (fun i hi => (hag₂ i hi).2)).mpr (hcs₁ c h1)
  | tt => exact ⟨valI, valR, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp [decompBodyAux] at h⟩
  | ff => exact ⟨valI, valR, fun _ _ => ⟨rfl, rfl⟩, fun _ h => by simp [decompBodyAux] at h⟩
  | not φ ih => exact ih hle valI valR horig
  | and φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux]
    obtain ⟨h1a, _, h1c⟩ := decompBodyAux_bounds hle φ₁
    obtain ⟨vI₁, vR₁, hag₁, hcs₁⟩ := ih₁ hle valI valR horig
    have horig₁ : ∀ i < numOrig, (0 ≤ vR₁ i ∧ vR₁ i < 1) ∧ (vI₁ i : R) + vR₁ i = val i := by
      intro i hi
      obtain ⟨hI, hR⟩ := hag₁ i (Nat.lt_of_lt_of_le hi hle)
      rw [hI, hR]; exact horig i hi
    obtain ⟨vI₂, vR₂, hag₂, hcs₂⟩ := ih₂ (le_trans hle h1a) vI₁ vR₁ horig₁
    refine ⟨vI₂, vR₂, fun i hi => ?_, fun c hc => ?_⟩
    · have h2 := hag₂ i (Nat.lt_of_lt_of_le hi h1a)
      have h1 := hag₁ i hi
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · rcases List.mem_append.mp hc with h2 | h1
      · exact hcs₂ c h2
      · exact (BoolFormula.eval_decomp_congr_below (h1c c h1)
          (fun i hi => (hag₂ i hi).1) (fun i hi => (hag₂ i hi).2)).mpr (hcs₁ c h1)
  | or φ₁ φ₂ ih₁ ih₂ =>
    dsimp only [decompBodyAux]
    obtain ⟨h1a, _, h1c⟩ := decompBodyAux_bounds hle φ₁
    obtain ⟨vI₁, vR₁, hag₁, hcs₁⟩ := ih₁ hle valI valR horig
    have horig₁ : ∀ i < numOrig, (0 ≤ vR₁ i ∧ vR₁ i < 1) ∧ (vI₁ i : R) + vR₁ i = val i := by
      intro i hi
      obtain ⟨hI, hR⟩ := hag₁ i (Nat.lt_of_lt_of_le hi hle)
      rw [hI, hR]; exact horig i hi
    obtain ⟨vI₂, vR₂, hag₂, hcs₂⟩ := ih₂ (le_trans hle h1a) vI₁ vR₁ horig₁
    refine ⟨vI₂, vR₂, fun i hi => ?_, fun c hc => ?_⟩
    · have h2 := hag₂ i (Nat.lt_of_lt_of_le hi h1a)
      have h1 := hag₁ i hi
      exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
    · rcases List.mem_append.mp hc with h2 | h1
      · exact hcs₂ c h2
      · exact (BoolFormula.eval_decomp_congr_below (h1c c h1)
          (fun i hi => (hag₂ i hi).1) (fun i hi => (hag₂ i hi).2)).mpr (hcs₁ c h1)

/-- **Lemma `lem:decomposition` (Semantic Equivalence, `main.tex:771-800`)**:
`decomposeLIRA φ` is equivalent to the separation of `φ` over any strictly ordered `FloorRing`
(in particular both `ℝ` and `ℚ`). -/
theorem decomposeLIRA_spec {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (φ : ExLIRAFormula) (zInt : Fin φ.freeSorts.length → ℤ)
    (zReal : Fin φ.freeSorts.length → R) :
    (decomposeLIRA φ).Sat R zInt zReal ↔
      (∀ i : Fin φ.freeSorts.length, 0 ≤ zReal i ∧ zReal i < 1) ∧
      φ.Sat R (fun i => (zInt i : R) + zReal i) := by
  let m := φ.freeSorts.length
  let n := φ.boundSorts.length
  let numOrig := m + n
  obtain ⟨hnv_ge, hψ_below, hcs_below⟩ := decompBodyAux_bounds (le_refl numOrig) φ.body
  set finalNV := (decompBodyAux numOrig numOrig φ.body).1
  set constrs := (decompBodyAux numOrig numOrig φ.body).2.1
  set outFormula := (decompBodyAux numOrig numOrig φ.body).2.2
  have hmem_sort : ∀ (sorts : List Bool) (k : ℕ) (hk : k < sorts.length),
      (sorts[k], k) ∈ sorts.zipIdx := by
    intro sorts k hk
    rw [List.mem_iff_getElem]
    exact ⟨k, by simp [hk], by simp⟩
  constructor
  · rintro ⟨wInt, wReal, hbody⟩
    simp only [decomposeLIRA,       BoolFormula.eval_and, BoolFormula.eval_conjList,
        List.mem_map] at hbody
    obtain ⟨hout, hsort, hcs⟩ := hbody
    have hsort_all : ∀ k (hk : k < numOrig),
        (0 ≤ extend2 zReal wReal k ∧ extend2 zReal wReal k < 1) ∧
        ((φ.freeSorts ++ φ.boundSorts)[k]'(by rw [List.length_append]; exact hk) = true →
          extend2 zReal wReal k = 0) := by
      intro k hk
      have hk' : k < (φ.freeSorts ++ φ.boundSorts).length := by rw [List.length_append]; exact hk
      have hmem := hmem_sort (φ.freeSorts ++ φ.boundSorts) k hk'
      have hsc := hsort _ ⟨(_, k), hmem, rfl⟩
      exact (eval_sortConstrFormula _ _ _ k).mp hsc
    have hzFr : ∀ i : Fin m, 0 ≤ zReal i ∧ zReal i < 1 := fun i => by
      have h := (hsort_all i.val (by omega)).1
      simpa [extend2_left _ _ i.isLt] using h
    have hzSorts : RespectsSorts φ.freeSorts (fun i => (zInt i : R) + zReal i) := by
      intro i hi
      have h := (hsort_all i.val (by omega)).2
      have hget : (φ.freeSorts ++ φ.boundSorts)[i.val]'(by rw [List.length_append]; omega) =
          φ.freeSorts[i.val] := List.getElem_append_left i.isLt
      rw [hget] at h
      have hr0 : zReal i = 0 := by simpa [extend2_left _ _ i.isLt] using h hi
      simp [hr0]
    have hnbI : (decomposeLIRA φ).numBoundInt = finalNV - m := rfl
    have hnbR : (decomposeLIRA φ).numBoundReal = finalNV - m := rfl
    let w : Fin n → R := fun j =>
      (wInt ⟨j.val, by omega⟩ : R) + wReal ⟨j.val, by omega⟩
    have hwSorts : RespectsSorts φ.boundSorts w := by
      intro j hj
      have h := (hsort_all (m + j.val) (by omega)).2
      have hget : (φ.freeSorts ++ φ.boundSorts)[m + j.val]'(by rw [List.length_append]; omega) =
          φ.boundSorts[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [m]
      rw [hget] at h
      have hjR : j.val < (decomposeLIRA φ).numBoundReal := by omega
      have hR := h hj
      rw [extend2_right zReal wReal hjR] at hR
      simp [w, hR]
    refine ⟨hzFr, hzSorts, w, hwSorts, ?_⟩
    have horig : ∀ i < numOrig,
        (0 ≤ extend2 zReal wReal i ∧ extend2 zReal wReal i < 1) ∧
        ((extend2 zInt wInt i : ℤ) : R) + extend2 zReal wReal i =
          extend2 (fun i => (zInt i : R) + zReal i) w i := by
      intro i hi
      refine ⟨(hsort_all i hi).1, ?_⟩
      by_cases him : i < m
      · simp [extend2_left zInt wInt him, extend2_left zReal wReal him,
          extend2_left (fun i => (zInt i : R) + zReal i) w him]
      · have hj : i - m < n := by omega
        have hjI : i - m < (decomposeLIRA φ).numBoundInt := by omega
        have hjR : i - m < (decomposeLIRA φ).numBoundReal := by omega
        have hiEq : m + (i - m) = i := by omega
        have hI : extend2 zInt wInt i = wInt ⟨i - m, hjI⟩ := by
          conv_lhs => rw [← hiEq]
          exact extend2_right zInt wInt hjI
        have hR : extend2 zReal wReal i = wReal ⟨i - m, hjR⟩ := by
          conv_lhs => rw [← hiEq]
          exact extend2_right zReal wReal hjR
        have hW : extend2 (fun i => (zInt i : R) + zReal i) w i = w ⟨i - m, hj⟩ := by
          conv_lhs => rw [← hiEq]
          exact extend2_right (fun i => (zInt i : R) + zReal i) w hj
        rw [hI, hR, hW]
    have hzero : ∀ i, numOrig ≤ i → extend2 (fun i => (zInt i : R) + zReal i) w i = 0 :=
      fun i hi => extend2_ge _ _ hi
    exact (decompBodyAux_sound (le_refl numOrig) φ.body horig hzero hcs).mp hout
  · rintro ⟨hzFr, hzSorts, w, hwSorts, hbody⟩
    let val : ℕ → R := extend2 (fun i => (zInt i : R) + zReal i) w
    let baseI : ℕ → ℤ := fun i =>
      if h : i < m then zInt ⟨i, h⟩
      else if h' : i - m < n then ⌊w ⟨i - m, h'⟩⌋
      else 0
    let baseR : ℕ → R := fun i =>
      if h : i < m then zReal ⟨i, h⟩
      else if h' : i - m < n then w ⟨i - m, h'⟩ - (⌊w ⟨i - m, h'⟩⌋ : R)
      else 0
    have horig : ∀ i < numOrig, (0 ≤ baseR i ∧ baseR i < 1) ∧ (baseI i : R) + baseR i = val i := by
      intro i hi
      by_cases him : i < m
      · simp only [baseI, baseR, val, him, ↓reduceDIte, extend2_left _ _ him]
        exact ⟨hzFr ⟨i, him⟩, trivial⟩
      · have hj : i - m < n := by omega
        have hiEq : m + (i - m) = i := by omega
        have hfr : 0 ≤ w ⟨i - m, hj⟩ - (⌊w ⟨i - m, hj⟩⌋ : R) ∧
            w ⟨i - m, hj⟩ - (⌊w ⟨i - m, hj⟩⌋ : R) < 1 :=
          ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
        have hval : val i = w ⟨i - m, hj⟩ := by
          dsimp only [val]
          conv_lhs => rw [← hiEq]
          exact extend2_right _ _ hj
        simp only [baseI, baseR, him, ↓reduceDIte, hj, hval]
        exact ⟨hfr, by ring⟩
    have hzero : ∀ i, numOrig ≤ i → val i = 0 := fun i hi => extend2_ge _ _ hi
    obtain ⟨vI', vR', hag, hcs⟩ :=
      decompBodyAux_complete (le_refl numOrig) φ.body hzero baseI baseR horig
    let wInt : Fin (finalNV - m) → ℤ := fun j => vI' (m + j.val)
    let wReal : Fin (finalNV - m) → R := fun j => vR' (m + j.val)
    have heqI : ∀ i < finalNV, extend2 zInt wInt i = vI' i := by
      intro i hi
      by_cases him : i < m
      · rw [extend2_left _ _ him, (hag i (by omega)).1]
        simp [baseI, him]
      · have hj : i - m < finalNV - m := by omega
        have hiEq : m + (i - m) = i := by omega
        rw [← hiEq, extend2_right _ _ hj]
    have heqR : ∀ i < finalNV, extend2 zReal wReal i = vR' i := by
      intro i hi
      by_cases him : i < m
      · rw [extend2_left _ _ him, (hag i (by omega)).2]
        simp [baseR, him]
      · have hj : i - m < finalNV - m := by omega
        have hiEq : m + (i - m) = i := by omega
        rw [← hiEq, extend2_right _ _ hj]
    have horig' : ∀ i < numOrig, (0 ≤ vR' i ∧ vR' i < 1) ∧ (vI' i : R) + vR' i = val i := by
      intro i hi
      rw [(hag i hi).1, (hag i hi).2]
      exact horig i hi
    have hout : outFormula.eval (DecompAtom.eval vI' vR') :=
      (decompBodyAux_sound (le_refl numOrig) φ.body horig' hzero hcs).mpr hbody
    refine ⟨wInt, wReal, ?_⟩
    simp only [decomposeLIRA,       BoolFormula.eval_and, BoolFormula.eval_conjList,
        List.mem_map]
    refine ⟨?_, ?_, ?_⟩
    · exact (BoolFormula.eval_decomp_congr_below hψ_below heqI heqR).mpr hout
    · rintro _ ⟨⟨isInt, k⟩, hkmem, rfl⟩
      rw [List.mem_iff_getElem] at hkmem
      obtain ⟨idx, hidx, hpair⟩ := hkmem
      simp only [List.length_zipIdx, List.length_append] at hidx
      simp only [List.getElem_zipIdx, zero_add, Prod.mk.injEq] at hpair
      obtain ⟨hisInt, hkEq⟩ := hpair
      subst hkEq
      rw [eval_sortConstrFormula]
      have hidxlt : idx < numOrig := by simpa [numOrig, m, n] using hidx
      have hidx_len : idx < (φ.freeSorts ++ φ.boundSorts).length := by
        rw [List.length_append]; exact hidx
      have hrEq : extend2 zReal wReal idx = baseR idx :=
        (heqR idx (by omega)).trans (hag idx hidxlt).2
      rw [hrEq]
      refine ⟨(horig idx hidxlt).1, fun ht => ?_⟩
      change isInt = true at ht
      by_cases him : idx < m
      · have hget : (φ.freeSorts ++ φ.boundSorts)[idx]'hidx_len = φ.freeSorts[idx] :=
          List.getElem_append_left him
        have hs : φ.freeSorts[idx] = true := by rw [← hget, hisInt, ht]
        have hfl := hzSorts ⟨idx, him⟩ hs
        have hfl' : ⌊(zInt ⟨idx, him⟩ : R) + zReal ⟨idx, him⟩⌋ = zInt ⟨idx, him⟩ := by
          rw [Int.floor_intCast_add, Int.floor_eq_zero_iff.mpr (hzFr ⟨idx, him⟩), add_zero]
        rw [hfl'] at hfl
        simp only [baseR, him, ↓reduceDIte]
        linarith
      · have hj : idx - m < n := by omega
        have hget : (φ.freeSorts ++ φ.boundSorts)[idx]'hidx_len = φ.boundSorts[idx - m] := by
          rw [List.getElem_append_right (by omega)]
        have hs : φ.boundSorts[idx - m] = true := by rw [← hget, hisInt, ht]
        have hfl := hwSorts ⟨idx - m, hj⟩ hs
        simp only [baseR, him, ↓reduceDIte, hj]
        linarith
    · intro c hc
      exact (BoolFormula.eval_decomp_congr_below (hcs_below c hc) heqI heqR).mpr (hcs c hc)

/-- Satisfaction of `φ` at `z` equals satisfaction of `decomposeLIRA φ` at `(⌊z⌋, z - ⌊z⌋)`. -/
theorem decomposeLIRA_sat_of_val {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (φ : ExLIRAFormula) (z : Fin φ.freeSorts.length → R) :
    φ.Sat R z ↔
      (decomposeLIRA φ).Sat R (fun i => ⌊z i⌋) (fun i => z i - (⌊z i⌋ : R)) := by
  have hspec := decomposeLIRA_spec φ (fun i => ⌊z i⌋) (fun i => z i - (⌊z i⌋ : R))
  have hfr : ∀ i : Fin φ.freeSorts.length,
      0 ≤ z i - (⌊z i⌋ : R) ∧ z i - (⌊z i⌋ : R) < 1 := fun i =>
    ⟨sub_nonneg.mpr (Int.floor_le _), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  have hfun : (fun i => (⌊z i⌋ : R) + (z i - (⌊z i⌋ : R))) = z := by
    funext i; ring
  rw [hfun] at hspec
  exact ⟨fun h => hspec.mpr ⟨hfr, h⟩, fun h => (hspec.mp h).2⟩

/-- Equisatisfiability of `decomposeLIRA φ` and `φ` over `ℝ`, `ℚ`, or any strictly ordered
`FloorRing`. -/
theorem decomposeLIRA_isSat_iff {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [FloorRing R] (φ : ExLIRAFormula) :
    (decomposeLIRA φ).IsSat R ↔ φ.IsSat R := by
  constructor
  · rintro ⟨zI, zR, h⟩
    exact ⟨_, ((decomposeLIRA_spec φ zI zR).mp h).2⟩
  · rintro ⟨z, hz⟩
    exact ⟨fun i => ⌊z i⌋, fun i => z i - (⌊z i⌋ : R), (decomposeLIRA_sat_of_val φ z).mp hz⟩

/-! ### Linear Size Bound (`main.tex:772`) -/

private theorem size_conjList_le {α : Type} (sz : α → ℕ) (l : List (BoolFormula α)) :
    (BoolFormula.conjList l).size sz ≤ (l.map (BoolFormula.size sz)).sum + l.length + 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases rest with
    | nil => simp ; omega
    | cons b rest' =>
      simp only [        BoolFormula.conjList_cons_cons,           BoolFormula.size_and,
        List.map_cons, List.sum_cons,
        List.length_cons] at ih ⊢
      omega

private theorem size_varConstFormula_le (v : ℕ) (c : ℤ) :
    (varConstFormula v c).size DecompAtom.size ≤ c.natAbs.size + 15 := by
  simp only [varConstFormula, BoolFormula.size_atom,     BoolFormula.size_and,
    DecompAtom.size_lia, DecompAtom.size_lra, LinAtom.size_eq,
        LinExpr.size_eq_const_add_sum,
    LinExpr.var_const, LinExpr.var_terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.natAbs_neg]
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  rw [h0, h1]
  omega

private theorem size_varAddFormula_le (u₁ u₂ u : ℕ) :
    (varAddFormula u₁ u₂ u).size DecompAtom.size ≤ 150 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  simp only [varAddFormula, fracBoundFormula, BoolFormula.imp_eq_or_not, BoolFormula.size_atom,
    BoolFormula.size_not, BoolFormula.size_and,
      BoolFormula.size_or, DecompAtom.size_lia, DecompAtom.size_lra,
    LinAtom.size_lt, LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.var_const,
      LinExpr.var_terms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, h0, h1, hm1]
  omega

private theorem size_varNegFormula_le (u₁ u : ℕ) :
    (varNegFormula u₁ u).size DecompAtom.size ≤ 120 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  simp only [varNegFormula, fracBoundFormula, BoolFormula.imp_eq_or_not, BoolFormula.size_atom,
    BoolFormula.size_not, BoolFormula.size_and,
      BoolFormula.size_or, DecompAtom.size_lia, DecompAtom.size_lra,
    LinAtom.size_lt, LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.var_const,
      LinExpr.var_terms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, h0, h1, hm1]
  omega

private theorem size_varFloorFormula_le (u₁ u : ℕ) :
    (varFloorFormula u₁ u).size DecompAtom.size ≤ 20 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  simp only [varFloorFormula, BoolFormula.size_atom,     BoolFormula.size_and,
    DecompAtom.size_lia, DecompAtom.size_lra, LinAtom.size_eq,
        LinExpr.size_eq_const_add_sum,
    LinExpr.var_const, LinExpr.var_terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h0, h1, hm1]
  omega

private theorem size_ltDecompFormula_le (u₁ u₂ : ℕ) :
    (ltDecompFormula u₁ u₂).size DecompAtom.size ≤ 40 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  simp only [ltDecompFormula, BoolFormula.size_atom,     BoolFormula.size_and, BoolFormula.size_or,
    DecompAtom.size_lia, DecompAtom.size_lra, LinAtom.size_lt, LinAtom.size_eq,
        LinExpr.size_eq_const_add_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, hm1]
  omega

private theorem size_eqDecompFormula_le (u₁ u₂ : ℕ) :
    (eqDecompFormula u₁ u₂).size DecompAtom.size ≤ 30 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  simp only [eqDecompFormula, BoolFormula.size_atom,     BoolFormula.size_and,
    DecompAtom.size_lia, DecompAtom.size_lra, LinAtom.size_eq,
        LinExpr.size_eq_const_add_sum,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h0, h1, hm1]
  omega

private theorem size_sortConstrFormula_le (isInt : Bool) (v : ℕ) :
    (sortConstrFormula isInt v).size DecompAtom.size ≤ 20 := by
  have h0 : (0 : ℤ).natAbs.size = 0 := by decide
  have h1 : (1 : ℤ).natAbs.size = 1 := by decide
  have hm1 : (-1 : ℤ).natAbs.size = 1 := by decide
  cases isInt <;>
    (simp only [sortConstrFormula, fracBoundFormula, BoolFormula.size_atom,
      BoolFormula.size_not, BoolFormula.size_and,         DecompAtom.size_lra,
      LinAtom.size_lt, LinAtom.size_eq, LinExpr.size_eq_const_add_sum, LinExpr.var_const,
        LinExpr.var_terms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, h0, h1, hm1, ↓reduceIte, Bool.false_eq_true]; omega)

private theorem flattenTermAux_size_le (numOrig nextVar : ℕ) (t : LIRATerm) :
    (flattenTermAux numOrig nextVar t).2.1 ≤ nextVar + t.size ∧
    (flattenTermAux numOrig nextVar t).2.2.length ≤ t.size ∧
    ((flattenTermAux numOrig nextVar t).2.2.map (BoolFormula.size DecompAtom.size)).sum ≤
      150 * t.size := by
  induction t generalizing nextVar with
  | const c =>
    have h := size_varConstFormula_le nextVar c
    simp only [flattenTermAux, LIRATerm.size_const,       List.length_singleton, List.map_singleton,
      List.sum_singleton]
    omega
  | var k =>
    dsimp only [flattenTermAux, LIRATerm.size_const, LIRATerm.size_var, LIRATerm.size_add,
      LIRATerm.size_neg, LIRATerm.size_floor]
    split_ifs
    · simp
    · have h := size_varConstFormula_le nextVar 0
      have h0 : (0 : ℤ).natAbs.size = 0 := by decide
      simp only [List.length_singleton, List.map_singleton, List.sum_singleton, h0] at h ⊢
      omega
  | add t₁ t₂ ih₁ ih₂ =>
    simp only [flattenTermAux, LIRATerm.size_add
      ]
    rcases h2 : flattenTermAux numOrig nextVar t₂ with ⟨u₂, nv₂, cs₂⟩
    rcases h1 : flattenTermAux numOrig nv₂ t₁ with ⟨u₁, nv₁, cs₁⟩
    obtain ⟨h2a, h2b, h2c⟩ := ih₂ nextVar
    obtain ⟨h1a, h1b, h1c⟩ := ih₁ nv₂
    rw [h2] at h2a h2b h2c
    rw [h1] at h1a h1b h1c
    have hadd := size_varAddFormula_le u₁ u₂ nv₁
    simp only [List.length_cons, List.length_append, List.map_cons, List.map_append,
      List.sum_cons, List.sum_append] at h1a h1b h1c h2a h2b h2c ⊢
    omega
  | neg t ih =>
    simp only [flattenTermAux,       LIRATerm.size_neg]
    rcases h1 : flattenTermAux numOrig nextVar t with ⟨u₁, nv₁, cs₁⟩
    obtain ⟨h1a, h1b, h1c⟩ := ih nextVar
    rw [h1] at h1a h1b h1c
    have hneg := size_varNegFormula_le u₁ nv₁
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h1a h1b h1c ⊢
    omega
  | floor t ih =>
    simp only [flattenTermAux,       LIRATerm.size_floor]
    rcases h1 : flattenTermAux numOrig nextVar t with ⟨u₁, nv₁, cs₁⟩
    obtain ⟨h1a, h1b, h1c⟩ := ih nextVar
    rw [h1] at h1a h1b h1c
    have hfl := size_varFloorFormula_le u₁ nv₁
    simp only [List.length_cons, List.map_cons, List.sum_cons] at h1a h1b h1c ⊢
    omega

private theorem decompBodyAux_size_le (numOrig nextVar : ℕ) (φ : BoolFormula LIRAAtom) :
    (decompBodyAux numOrig nextVar φ).1 ≤ nextVar + φ.size LIRAAtom.size ∧
    (decompBodyAux numOrig nextVar φ).2.1.length ≤ φ.size LIRAAtom.size ∧
    ((decompBodyAux numOrig nextVar φ).2.1.map (BoolFormula.size DecompAtom.size)).sum ≤
      150 * φ.size LIRAAtom.size ∧
    (decompBodyAux numOrig nextVar φ).2.2.size DecompAtom.size ≤ 40 * φ.size LIRAAtom.size := by
  induction φ generalizing nextVar with
  | atom a =>
    cases a with
    | lt t₁ t₂ =>
      simp only [decompBodyAux, BoolFormula.size_atom,           LIRAAtom.size_lt]
      rcases h1 : flattenTermAux numOrig nextVar t₁ with ⟨u₁, nv₁, cs₁⟩
      rcases h2 : flattenTermAux numOrig nv₁ t₂ with ⟨u₂, nv₂, cs₂⟩
      obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_size_le numOrig nextVar t₁
      obtain ⟨h2a, h2b, h2c⟩ := flattenTermAux_size_le numOrig nv₁ t₂
      rw [h1] at h1a h1b h1c
      rw [h2] at h2a h2b h2c
      have hlt := size_ltDecompFormula_le u₁ u₂
      simp only [List.length_append, List.map_append, List.sum_append] at h1a h1b h1c h2a h2b h2c ⊢
      omega
    | eq t₁ t₂ =>
      simp only [decompBodyAux, BoolFormula.size_atom,           LIRAAtom.size_eq]
      rcases h1 : flattenTermAux numOrig nextVar t₁ with ⟨u₁, nv₁, cs₁⟩
      rcases h2 : flattenTermAux numOrig nv₁ t₂ with ⟨u₂, nv₂, cs₂⟩
      obtain ⟨h1a, h1b, h1c⟩ := flattenTermAux_size_le numOrig nextVar t₁
      obtain ⟨h2a, h2b, h2c⟩ := flattenTermAux_size_le numOrig nv₁ t₂
      rw [h1] at h1a h1b h1c
      rw [h2] at h2a h2b h2c
      have heq := size_eqDecompFormula_le u₁ u₂
      simp only [List.length_append, List.map_append, List.sum_append] at h1a h1b h1c h2a h2b h2c ⊢
      omega
  | tt => simp [decompBodyAux]
  | ff => simp [decompBodyAux]
  | not φ ih =>
    simp only [decompBodyAux,       BoolFormula.size_not]
    rcases h1 : decompBodyAux numOrig nextVar φ with ⟨nv, cs, ψ⟩
    obtain ⟨h1a, h1b, h1c, h1d⟩ := ih nextVar
    rw [h1] at h1a h1b h1c h1d
    dsimp only at h1a h1b h1c h1d ⊢
    omega
  | and φ₁ φ₂ ih₁ ih₂ =>
    simp only [decompBodyAux,       BoolFormula.size_and]
    rcases h1 : decompBodyAux numOrig nextVar φ₁ with ⟨nv₁, cs₁, ψ₁⟩
    rcases h2 : decompBodyAux numOrig nv₁ φ₂ with ⟨nv₂, cs₂, ψ₂⟩
    obtain ⟨h1a, h1b, h1c, h1d⟩ := ih₁ nextVar
    obtain ⟨h2a, h2b, h2c, h2d⟩ := ih₂ nv₁
    rw [h1] at h1a h1b h1c h1d
    rw [h2] at h2a h2b h2c h2d
    simp only [List.length_append, List.map_append, List.sum_append]
      at h1a h1b h1c h1d h2a h2b h2c h2d ⊢
    omega
  | or φ₁ φ₂ ih₁ ih₂ =>
    simp only [decompBodyAux,       BoolFormula.size_or]
    rcases h1 : decompBodyAux numOrig nextVar φ₁ with ⟨nv₁, cs₁, ψ₁⟩
    rcases h2 : decompBodyAux numOrig nv₁ φ₂ with ⟨nv₂, cs₂, ψ₂⟩
    obtain ⟨h1a, h1b, h1c, h1d⟩ := ih₁ nextVar
    obtain ⟨h2a, h2b, h2c, h2d⟩ := ih₂ nv₁
    rw [h1] at h1a h1b h1c h1d
    rw [h2] at h2a h2b h2c h2d
    simp only [List.length_append, List.map_append, List.sum_append]
      at h1a h1b h1c h1d h2a h2b h2c h2d ⊢
    omega

/-- **Lemma `lem:decomposition` (Linear Size Bound, `main.tex:772`)**:
`(decomposeLIRA φ).size` is linear in `φ.size`. -/
theorem size_decomposeLIRA_le (φ : ExLIRAFormula) :
    (decomposeLIRA φ).size ≤ 200 * φ.size + 10 := by
  let m := φ.freeSorts.length
  let n := φ.boundSorts.length
  let numOrig := m + n
  have hdec := decompBodyAux_size_le numOrig numOrig φ.body
  rcases h : decompBodyAux numOrig numOrig φ.body with ⟨nv, cs, ψ⟩
  rw [h] at hdec
  obtain ⟨hnv, hclen, hcsum, hψ⟩ := hdec
  have hsort_sum : (((φ.freeSorts ++ φ.boundSorts).zipIdx.map fun p =>
      sortConstrFormula p.1 p.2).map (BoolFormula.size DecompAtom.size)).sum ≤
      20 * (m + n) := by
    have hle : ∀ l : List (Bool × ℕ),
        (l.map fun p => (sortConstrFormula p.1 p.2).size DecompAtom.size).sum ≤
          20 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons p rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have := size_sortConstrFormula_le p.1 p.2
        omega
    rw [List.map_map]
    exact (hle _).trans (by simp [m, n])
  have hsc := size_conjList_le DecompAtom.size
    ((φ.freeSorts ++ φ.boundSorts).zipIdx.map fun p => sortConstrFormula p.1 p.2)
  have hcc := size_conjList_le DecompAtom.size cs
  simp only [List.length_map, List.length_zipIdx, List.length_append] at hsc
  simp only [decomposeLIRA, ExDecompFormula.size_eq, ExLIRAFormula.size_eq,     BoolFormula.size_and
      ]
  dsimp only [numOrig, m, n] at h hnv hclen hcsum hψ hsort_sum hsc hcc ⊢
  rw [h]
  dsimp only
  omega

end Papers.arxiv_2311_04031
