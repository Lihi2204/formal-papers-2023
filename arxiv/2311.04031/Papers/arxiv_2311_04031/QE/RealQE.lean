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
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantifier Elimination for Linear Real Arithmetic (`prop:qe-reals`)

This module proves quantifier elimination for first-order Linear Real Arithmetic over
`⟨ℝ; +, <, 1, 0⟩` (`main.tex:746-748`, Proposition `prop:qe-reals`) via Fourier–Motzkin
elimination with integer-cleared coefficients. Because the elimination works uniformly over every
linearly ordered field of characteristic zero, the same quantifier-free equivalent holds over
`⟨ℚ; +, <, 1, 0⟩`, yielding elementary equivalence of `⟨ℝ; +, <, 1, 0⟩` and `⟨ℚ; +, <, 1, 0⟩`
(used in Theorem `thm:rational-main`, `main.tex:1693-1739`).

## Main results

* `qe_linearOrderedField`: uniform Fourier–Motzkin quantifier elimination for `FOFormula LinAtom`
  over any linearly ordered field `K`.
* `qe_reals`: Proposition `prop:qe-reals` (`main.tex:746-748`) for `⟨ℝ; +, <, 1, 0⟩`.
* `qe_rationals`: quantifier elimination for `⟨ℚ; +, <, 1, 0⟩`.
* `elementary_equiv_real_rat`: elementary equivalence of `⟨ℝ; +, <, 1, 0⟩` and `⟨ℚ; +, <, 1, 0⟩`.
-/

public section

namespace Papers.arxiv_2311_04031

namespace RealQE

/-- Remove all occurrences of variable `v` from `e : LinExpr`. -/
@[expose, simps] def removeVar (v : ℕ) (e : LinExpr) : LinExpr :=
  ⟨e.const, e.terms.filter fun p => p.2 != v⟩

/-- Decomposition `e.eval val = (e.coeff v : R) * val v + (removeVar v e).eval val`. -/
theorem eval_eq_coeff_mul_add_removeVar {R : Type*} [Ring R] (val : ℕ → R) (v : ℕ) (e : LinExpr) :
    e.eval val = (e.coeff v : R) * val v + (removeVar v e).eval val := by
  have hsplit := LinExpr.eval_eq_const_add_filter val e (fun p => p.2 == v)
  have h1 : ((e.terms.filter fun p => p.2 == v).map fun q => (q.1 : R) * val q.2).sum =
      (e.coeff v : R) * val v := by
    simp only [LinExpr.coeff_eq_sum_filter]
    induction e.terms with
    | nil => simp
    | cons p rest ih =>
      by_cases hp : (p.2 == v) = true
      · have hpv : p.2 = v := beq_iff_eq.mp hp
        simp only [List.filter_cons, hp, ↓reduceIte]
        simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, ih, hpv]
      · have hpf : (p.2 == v) = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hpf, Bool.false_eq_true, ↓reduceIte, ih]
  have h2 : (removeVar v e).eval val = (e.const : R) +
      ((e.terms.filter fun q => !(q.2 == v)).map fun q => (q.1 : R) * val q.2).sum := by
    simp [removeVar, LinExpr.eval_eq_const_add_sum, bne]
  rw [hsplit, h1, h2]
  abel

/-- `removeVar v e` does not depend on `val v`. -/
theorem eval_removeVar_update {R : Type*} [Ring R] (val : ℕ → R) (v : ℕ) (x : R) (e : LinExpr) :
    (removeVar v e).eval (Function.update val v x) = (removeVar v e).eval val := by
  simp only [removeVar, LinExpr.eval_eq_const_add_sum]
  congr 1
  congr 1
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_filter, bne_iff_ne, ne_eq] at hp
  rw [Function.update_of_ne hp.2]

/-- Convert a Boolean formula over `LinAtom` to a DNF list of clauses (lists of positive
`LinAtom`s), using `¬(e < 0) ↔ (-e < 0 ∨ e = 0)` and `¬(e = 0) ↔ (e < 0 ∨ -e < 0)`. -/
def toDNF : Bool → BoolFormula LinAtom → List (List LinAtom)
  | true, .atom a => [[a]]
  | false, .atom (.lt e) => [[.lt e.neg], [.eq e]]
  | false, .atom (.eq e) => [[.lt e], [.lt e.neg]]
  | true, .tt => [[]]
  | false, .tt => []
  | true, .ff => []
  | false, .ff => [[]]
  | pol, .not φ => toDNF (!pol) φ
  | true, .and φ ψ =>
    (toDNF true φ).flatMap fun c₁ => (toDNF true ψ).map fun c₂ => c₁ ++ c₂
  | false, .and φ ψ => toDNF false φ ++ toDNF false ψ
  | true, .or φ ψ => toDNF true φ ++ toDNF true ψ
  | false, .or φ ψ =>
    (toDNF false φ).flatMap fun c₁ => (toDNF false ψ).map fun c₂ => c₁ ++ c₂

/-- Semantics of `toDNF` over any linearly ordered field `K`. -/
theorem eval_toDNF {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (pol : Bool) (φ : BoolFormula LinAtom) :
    (∃ c ∈ toDNF pol φ, ∀ a ∈ c, a.eval val) ↔
      if pol then φ.eval (LinAtom.eval val) else ¬ φ.eval (LinAtom.eval val) := by
  induction φ generalizing pol with
  | atom a =>
    cases pol
    · cases a with
      | lt e =>
        simp only [toDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, forall_eq, LinAtom.eval_lt, LinAtom.eval_eq, LinExpr.eval_neg,
          Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,             ]
        constructor
        · rintro (h | h) <;> linarith
        · intro h
          rcases lt_or_eq_of_le (not_lt.mp h) with hgt | heq
          · exact Or.inl (by linarith)
          · exact Or.inr heq.symm
      | eq e =>
        simp only [toDNF, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
          exists_eq_left, forall_eq, LinAtom.eval_lt, LinAtom.eval_eq, LinExpr.eval_neg,
          Bool.false_eq_true, ↓reduceIte, BoolFormula.eval_atom,             ]
        constructor
        · rintro (h | h) <;> linarith
        · intro h
          rcases lt_or_gt_of_ne h with hlt | hgt
          · exact Or.inl hlt
          · exact Or.inr (by linarith)
    · simp [toDNF]
  | tt => cases pol <;> simp [toDNF]
  | ff => cases pol <;> simp [toDNF]
  | not φ ih =>
    cases pol <;> simp [toDNF, ih]
  | and φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toDNF, List.mem_append, Bool.false_eq_true, ↓reduceIte,       BoolFormula.eval_and
        ]
      constructor
      · rintro ⟨c, hc | hc, hsat⟩
        · have h1 := (ih₁ false).mp ⟨c, hc, hsat⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          exact fun h => h1 h.1
        · have h2 := (ih₂ false).mp ⟨c, hc, hsat⟩
          simp only [Bool.false_eq_true, ↓reduceIte] at h2
          exact fun h => h2 h.2
      · intro h
        by_cases hφ : φ.eval (LinAtom.eval val)
        · have hψ : ¬ ψ.eval (LinAtom.eval val) := fun h2 => h ⟨hφ, h2⟩
          obtain ⟨c, hc, hsat⟩ := (ih₂ false).mpr (by simpa using hψ)
          exact ⟨c, Or.inr hc, hsat⟩
        · obtain ⟨c, hc, hsat⟩ := (ih₁ false).mpr (by simpa using hφ)
          exact ⟨c, Or.inl hc, hsat⟩
    · simp only [toDNF, List.mem_flatMap, List.mem_map, ↓reduceIte,       BoolFormula.eval_and
        ]
      constructor
      · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hsat⟩
        exact ⟨(ih₁ true).mp ⟨c₁, hc₁, fun a ha => hsat a (List.mem_append_left _ ha)⟩,
               (ih₂ true).mp ⟨c₂, hc₂, fun a ha => hsat a (List.mem_append_right _ ha)⟩⟩
      · rintro ⟨h₁, h₂⟩
        obtain ⟨c₁, hc₁, hs₁⟩ := (ih₁ true).mpr h₁
        obtain ⟨c₂, hc₂, hs₂⟩ := (ih₂ true).mpr h₂
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha₁ | ha₂
        · exact hs₁ a ha₁
        · exact hs₂ a ha₂
  | or φ ψ ih₁ ih₂ =>
    cases pol
    · simp only [toDNF, List.mem_flatMap, List.mem_map, Bool.false_eq_true, ↓reduceIte,
          BoolFormula.eval_or]
      constructor
      · rintro ⟨_, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, hsat⟩
        have h1 := (ih₁ false).mp ⟨c₁, hc₁, fun a ha => hsat a (List.mem_append_left _ ha)⟩
        have h2 := (ih₂ false).mp ⟨c₂, hc₂, fun a ha => hsat a (List.mem_append_right _ ha)⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
        rintro (h | h)
        · exact h1 h
        · exact h2 h
      · intro h
        have h1 : ¬ φ.eval (LinAtom.eval val) := fun hφ => h (Or.inl hφ)
        have h2 : ¬ ψ.eval (LinAtom.eval val) := fun hψ => h (Or.inr hψ)
        obtain ⟨c₁, hc₁, hs₁⟩ := (ih₁ false).mpr (by simpa using h1)
        obtain ⟨c₂, hc₂, hs₂⟩ := (ih₂ false).mpr (by simpa using h2)
        refine ⟨c₁ ++ c₂, ⟨c₁, hc₁, c₂, hc₂, rfl⟩, fun a ha => ?_⟩
        rcases List.mem_append.mp ha with ha₁ | ha₂
        · exact hs₁ a ha₁
        · exact hs₂ a ha₂
    · simp only [toDNF, List.mem_append, ↓reduceIte,       BoolFormula.eval_or]
      constructor
      · rintro ⟨c, hc | hc, hsat⟩
        · exact Or.inl ((ih₁ true).mp ⟨c, hc, hsat⟩)
        · exact Or.inr ((ih₂ true).mp ⟨c, hc, hsat⟩)
      · rintro (h₁ | h₂)
        · obtain ⟨c, hc, hs⟩ := (ih₁ true).mpr h₁
          exact ⟨c, Or.inl hc, hs⟩
        · obtain ⟨c, hc, hs⟩ := (ih₂ true).mpr h₂
          exact ⟨c, Or.inr hc, hs⟩

/-- Substitute `c₀ * x_v = -r₀` (with `c₀ > 0`) into a `LinAtom`, multiplying by `c₀`. -/
def substAtom (v : ℕ) (c₀ : ℤ) (r₀ : LinExpr) : LinAtom → LinAtom
  | .lt e => .lt ((r₀.neg.smul (e.coeff v)).add ((removeVar v e).smul c₀))
  | .eq e => .eq ((r₀.neg.smul (e.coeff v)).add ((removeVar v e).smul c₀))

/-- Find the first equality constraint in a clause with nonzero coefficient on `v`, normalized to
positive coefficient `c₀ > 0`. -/
def findEq (v : ℕ) : List LinAtom → Option (ℤ × LinExpr)
  | [] => none
  | .eq e :: rest =>
    let c := e.coeff v
    if c > 0 then some (c, removeVar v e)
    else if c < 0 then some (-c, (removeVar v e).neg)
    else findEq v rest
  | .lt _ :: rest => findEq v rest

/-- Extract upper bounds `(c, u)` representing `c * x_v < u` (`c > 0`), lower bounds `(b, l)`
representing `l < b * x_v` (`b > 0`), and `v`-free atoms from a clause without `v`-equalities. -/
def splitBounds (v : ℕ) :
    List LinAtom → List (ℤ × LinExpr) × List (ℤ × LinExpr) × List LinAtom
  | [] => ([], [], [])
  | a :: rest =>
    let (up, lo, fr) := splitBounds v rest
    match a with
    | .eq e => (up, lo, .eq (removeVar v e) :: fr)
    | .lt e =>
      let c := e.coeff v
      let r := removeVar v e
      if c > 0 then ((c, r.neg) :: up, lo, fr)
      else if c < 0 then (up, (-c, r) :: lo, fr)
      else (up, lo, .lt r :: fr)

/-- Eliminate a single existentially quantified variable `v` from a conjunctive clause of
`LinAtom`s via equality substitution or Fourier–Motzkin pairing. -/
def elimClause (v : ℕ) (C : List LinAtom) : List LinAtom :=
  match findEq v C with
  | some (c₀, r₀) => C.map (substAtom v c₀ r₀)
  | none =>
    let (up, lo, fr) := splitBounds v C
    fr ++ up.flatMap fun p => lo.map fun q =>
      .lt ((q.2.smul p.1).sub (p.2.smul q.1))

private theorem findEq_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (v : ℕ) (C : List LinAtom) (c₀ : ℤ) (r₀ : LinExpr)
    (h : findEq v C = some (c₀, r₀)) :
    0 < c₀ ∧ (∀ x : K, (∀ a ∈ C, a.eval (Function.update val v x)) →
      (c₀ : K) * x + r₀.eval val = 0) := by
  induction C with
  | nil => simp [findEq] at h
  | cons a rest ih =>
    cases a with
    | lt _ =>
      obtain ⟨hc, hrest⟩ := ih h
      exact ⟨hc, fun x hx => hrest x fun b hb => hx b (List.mem_cons_of_mem _ hb)⟩
    | eq e =>
      simp only [findEq] at h
      split_ifs at h with hpos hneg
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨hpos, fun x hx => ?_⟩
        have he := hx (.eq e) (List.mem_cons_self ..)
        simp only [LinAtom.eval_eq] at he
        rw [eval_eq_coeff_mul_add_removeVar _ v e, Function.update_self,
          eval_removeVar_update] at he
        exact he
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨by omega, fun x hx => ?_⟩
        have he := hx (.eq e) (List.mem_cons_self ..)
        simp only [LinAtom.eval_eq] at he
        rw [eval_eq_coeff_mul_add_removeVar _ v e, Function.update_self,
          eval_removeVar_update] at he
        simp only [Int.cast_neg, LinExpr.eval_neg]
        linarith
      · obtain ⟨hc, hrest⟩ := ih h
        exact ⟨hc, fun x hx => hrest x fun b hb => hx b (List.mem_cons_of_mem _ hb)⟩

private theorem findEq_none_eq_coeff_zero (v : ℕ) (C : List LinAtom)
    (h : findEq v C = none) : ∀ e, LinAtom.eq e ∈ C → e.coeff v = 0 := by
  induction C with
  | nil => intro _ hmem; simp at hmem
  | cons a rest ih =>
    cases a with
    | lt _ =>
      intro e hmem
      simp only [List.mem_cons, reduceCtorEq, false_or] at hmem
      exact ih h e hmem
    | eq e₀ =>
      simp only [findEq] at h
      split_ifs at h with hpos hneg
      intro e hmem
      rcases List.mem_cons.mp hmem with heq | hmem'
      · injection heq with heq'
        subst heq'
        omega
      · exact ih h e hmem'

private theorem substAtom_eval_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (v : ℕ) {c₀ : ℤ} (hc₀ : 0 < c₀) (r₀ : LinExpr) (a : LinAtom) :
    (substAtom v c₀ r₀ a).eval val ↔
      a.eval (Function.update val v (-(r₀.eval val) / (c₀ : K))) := by
  have hc₀K : (0 : K) < (c₀ : K) := Int.cast_pos.mpr hc₀
  have hc₀ne : (c₀ : K) ≠ 0 := hc₀K.ne'
  cases a with
  | lt e =>
    simp only [substAtom, LinAtom.eval_lt, LinExpr.eval_add, LinExpr.eval_smul,
      LinExpr.eval_neg]
    rw [eval_eq_coeff_mul_add_removeVar _ v e, Function.update_self, eval_removeVar_update]
    have hmul : (e.coeff v : K) * -(r₀.eval val) + (c₀ : K) * (removeVar v e).eval val =
        (c₀ : K) * ((e.coeff v : K) * (-(r₀.eval val) / (c₀ : K)) + (removeVar v e).eval val) := by
      field_simp [hc₀ne]
    rw [hmul, mul_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact h
      · linarith
    · intro h
      exact Or.inl ⟨hc₀K, h⟩
  | eq e =>
    simp only [substAtom, LinAtom.eval_eq, LinExpr.eval_add, LinExpr.eval_smul,
      LinExpr.eval_neg]
    rw [eval_eq_coeff_mul_add_removeVar _ v e, Function.update_self, eval_removeVar_update]
    have hmul : (e.coeff v : K) * -(r₀.eval val) + (c₀ : K) * (removeVar v e).eval val =
        (c₀ : K) * ((e.coeff v : K) * (-(r₀.eval val) / (c₀ : K)) + (removeVar v e).eval val) := by
      field_simp [hc₀ne]
    rw [hmul, mul_eq_zero]
    simp [hc₀ne]

private theorem splitBounds_pos (v : ℕ) (C : List LinAtom) :
    (∀ p ∈ (splitBounds v C).1, 0 < p.1) ∧
    (∀ q ∈ (splitBounds v C).2.1, 0 < q.1) := by
  induction C with
  | nil => simp [splitBounds]
  | cons a rest ih =>
    cases a with
    | eq e => simpa [splitBounds] using ih
    | lt e =>
      simp only [splitBounds]
      split_ifs with hpos hneg
      · exact ⟨fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hpos
          · exact ih.1 p hp', ih.2⟩
      · exact ⟨ih.1, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hq'
          · omega
          · exact ih.2 q hq'⟩
      · exact ih

private theorem splitBounds_eval_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (v : ℕ) (C : List LinAtom) (hnoEq : ∀ e, LinAtom.eq e ∈ C → e.coeff v = 0)
    (x : K) :
    (∀ a ∈ C, a.eval (Function.update val v x)) ↔
      (∀ a ∈ (splitBounds v C).2.2, a.eval val) ∧
      (∀ p ∈ (splitBounds v C).1, (p.1 : K) * x < p.2.eval val) ∧
      (∀ q ∈ (splitBounds v C).2.1, q.2.eval val < (q.1 : K) * x) := by
  induction C with
  | nil => simp [splitBounds]
  | cons a rest ih =>
    have hrest := ih fun e he => hnoEq e (List.mem_cons_of_mem _ he)
    cases a with
    | eq e =>
      have hce : e.coeff v = 0 := hnoEq e (List.mem_cons_self ..)
      simp only [List.mem_cons, forall_eq_or_imp, splitBounds]
      rw [hrest]
      have ha : (LinAtom.eq e).eval (Function.update val v x) ↔
          (LinAtom.eq (removeVar v e)).eval val := by
        simp only [LinAtom.eval_eq]
        rw [eval_eq_coeff_mul_add_removeVar _ v e, hce, Int.cast_zero, zero_mul, zero_add,
          eval_removeVar_update]
      rw [ha]
      tauto
    | lt e =>
      simp only [List.mem_cons, forall_eq_or_imp, splitBounds]
      rw [hrest]
      have heval : (LinAtom.lt e).eval (Function.update val v x) ↔
          (e.coeff v : K) * x + (removeVar v e).eval val < 0 := by
        simp only [LinAtom.eval_lt]
        rw [eval_eq_coeff_mul_add_removeVar _ v e, Function.update_self, eval_removeVar_update]
      split_ifs with hpos hneg
      · simp only [List.mem_cons, forall_eq_or_imp, heval, LinExpr.eval_neg]
        constructor
        · rintro ⟨h1, hfr, hup, hlo⟩
          exact ⟨hfr, ⟨by linarith, hup⟩, hlo⟩
        · rintro ⟨hfr, ⟨h1, hup⟩, hlo⟩
          exact ⟨by linarith, hfr, hup, hlo⟩
      · simp only [List.mem_cons, forall_eq_or_imp, heval, Int.cast_neg]
        constructor
        · rintro ⟨h1, hfr, hup, hlo⟩
          exact ⟨hfr, hup, ⟨by linarith, hlo⟩⟩
        · rintro ⟨hfr, hup, ⟨h1, hlo⟩⟩
          exact ⟨by linarith, hfr, hup, hlo⟩
      · have hzero : e.coeff v = 0 := by omega
        rw [hzero, Int.cast_zero, zero_mul, zero_add] at heval
        rw [heval]
        simp only [List.mem_cons, forall_eq_or_imp, LinAtom.eval_lt]
        tauto

private theorem exists_between_lists {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (U L : List K) (h : ∀ l ∈ L, ∀ u ∈ U, l < u) :
    ∃ x : K, (∀ u ∈ U, x < u) ∧ (∀ l ∈ L, l < x) := by
  by_cases hU : U = []
  · subst hU
    by_cases hL : L = []
    · subst hL; exact ⟨0, by simp, by simp⟩
    · refine ⟨L.foldl max (L.head hL) + 1, by simp, fun l hl => ?_⟩
      have hle : ∀ (init : K) (xs : List K), (∀ y ∈ xs, y ≤ xs.foldl max init) ∧
          init ≤ xs.foldl max init := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
          obtain ⟨h1, h2⟩ := ihy (max init y)
          exact ⟨⟨(le_max_right init y).trans h2, h1⟩, (le_max_left init y).trans h2⟩
      have := (hle (L.head hL) L).1 l hl
      linarith
  · by_cases hL : L = []
    · subst hL
      refine ⟨U.foldl min (U.head hU) - 1, fun u hu => ?_, by simp⟩
      have hge : ∀ (init : K) (xs : List K), (∀ y ∈ xs, xs.foldl min init ≤ y) ∧
          xs.foldl min init ≤ init := by
        intro init xs
        induction xs generalizing init with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
          obtain ⟨h1, h2⟩ := ihy (min init y)
          exact ⟨⟨h2.trans (min_le_right init y), h1⟩, h2.trans (min_le_left init y)⟩
      have := (hge (U.head hU) U).1 u hu
      linarith
    · have hmax : ∃ l₀ ∈ L, ∀ l ∈ L, l ≤ l₀ := by
        clear h hU
        induction L with
        | nil => exact absurd rfl hL
        | cons a rest ih =>
          cases rest with
          | nil => exact ⟨a, by simp, by simp⟩
          | cons b rest' =>
            obtain ⟨m, hm, hle⟩ := ih (by simp)
            by_cases ham : a ≤ m
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun l hl => by
                rcases List.mem_cons.mp hl with rfl | hl'
                · exact ham
                · exact hle l hl'⟩
            · exact ⟨a, List.mem_cons_self .., fun l hl => by
                rcases List.mem_cons.mp hl with rfl | hl'
                · exact le_rfl
                · exact (hle l hl').trans (le_of_not_ge ham)⟩
      have hmin : ∃ u₀ ∈ U, ∀ u ∈ U, u₀ ≤ u := by
        clear h hL hmax
        induction U with
        | nil => exact absurd rfl hU
        | cons a rest ih =>
          cases rest with
          | nil => exact ⟨a, by simp, by simp⟩
          | cons b rest' =>
            obtain ⟨m, hm, hle⟩ := ih (by simp)
            by_cases ham : a ≤ m
            · exact ⟨a, List.mem_cons_self .., fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact le_rfl
                · exact ham.trans (hle u hu')⟩
            · exact ⟨m, List.mem_cons_of_mem _ hm, fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact le_of_not_ge ham
                · exact hle u hu'⟩
      obtain ⟨l₀, hl₀, hlmax⟩ := hmax
      obtain ⟨u₀, hu₀, humin⟩ := hmin
      have hlt : l₀ < u₀ := h l₀ hl₀ u₀ hu₀
      refine ⟨(l₀ + u₀) / 2, fun u hu => ?_, fun l hl => ?_⟩
      · have := humin u hu; linarith
      · have := hlmax l hl; linarith

/-- Correctness of `elimClause` over any linearly ordered field `K`. -/
theorem eval_elimClause_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (v : ℕ) (C : List LinAtom) :
    (∀ a ∈ elimClause v C, a.eval val) ↔
      ∃ x : K, ∀ a ∈ C, a.eval (Function.update val v x) := by
  unfold elimClause
  cases hfe : findEq v C with
  | some p =>
    rcases p with ⟨c₀, r₀⟩
    obtain ⟨hc₀, hreq⟩ := findEq_spec val v C c₀ r₀ hfe
    have hc₀K : (0 : K) < (c₀ : K) := Int.cast_pos.mpr hc₀
    have hc₀ne : (c₀ : K) ≠ 0 := hc₀K.ne'
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · intro h
      refine ⟨-(r₀.eval val) / (c₀ : K), fun a ha => ?_⟩
      exact (substAtom_eval_iff val v hc₀ r₀ a).mp (h a ha)
    · rintro ⟨x, hx⟩ a ha
      have heq0 := hreq x hx
      have hxeq : x = -(r₀.eval val) / (c₀ : K) := by
        apply eq_div_of_mul_eq hc₀ne
        linarith
      rw [hxeq] at hx
      exact (substAtom_eval_iff val v hc₀ r₀ a).mpr (hx a ha)
  | none =>
    have hnoEq := findEq_none_eq_coeff_zero v C hfe
    have hpos := splitBounds_pos v C
    simp only [List.mem_append, List.mem_flatMap, List.mem_map]
    constructor
    · intro h
      have hfr : ∀ a ∈ (splitBounds v C).2.2, a.eval val :=
        fun a ha => h a (Or.inl ha)
      have hpair : ∀ l ∈ (splitBounds v C).2.1.map (fun q => q.2.eval val / (q.1 : K)),
          ∀ u ∈ (splitBounds v C).1.map (fun p => p.2.eval val / (p.1 : K)), l < u := by
        intro l hl u hu
        rw [List.mem_map] at hl hu
        obtain ⟨q, hq, rfl⟩ := hl
        obtain ⟨p, hp, rfl⟩ := hu
        have hp_pos : (0 : K) < (p.1 : K) := Int.cast_pos.mpr (hpos.1 p hp)
        have hq_pos : (0 : K) < (q.1 : K) := Int.cast_pos.mpr (hpos.2 q hq)
        have hat := h (.lt ((q.2.smul p.1).sub (p.2.smul q.1)))
          (Or.inr ⟨p, hp, q, hq, rfl⟩)
        simp only [LinAtom.eval_lt, LinExpr.eval_sub, LinExpr.eval_smul] at hat
        rw [div_lt_div_iff₀ hq_pos hp_pos]
        linarith
      obtain ⟨x, hup, hlo⟩ := exists_between_lists _ _ hpair
      refine ⟨x, (splitBounds_eval_iff val v C hnoEq x).mpr ⟨hfr, ?_, ?_⟩⟩
      · intro p hp
        have hp_pos : (0 : K) < (p.1 : K) := Int.cast_pos.mpr (hpos.1 p hp)
        have hx := hup (p.2.eval val / (p.1 : K)) (List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [lt_div_iff₀ hp_pos] at hx
        linarith
      · intro q hq
        have hq_pos : (0 : K) < (q.1 : K) := Int.cast_pos.mpr (hpos.2 q hq)
        have hx := hlo (q.2.eval val / (q.1 : K)) (List.mem_map.mpr ⟨q, hq, rfl⟩)
        rw [div_lt_iff₀ hq_pos] at hx
        linarith
    · rintro ⟨x, hx⟩ a ha
      obtain ⟨hfr, hup, hlo⟩ := (splitBounds_eval_iff val v C hnoEq x).mp hx
      rcases ha with ha | ⟨p, hp, q, hq, rfl⟩
      · exact hfr a ha
      · have hp_pos : (0 : K) < (p.1 : K) := Int.cast_pos.mpr (hpos.1 p hp)
        have hq_pos : (0 : K) < (q.1 : K) := Int.cast_pos.mpr (hpos.2 q hq)
        have h1 := hup p hp
        have h2 := hlo q hq
        simp only [LinAtom.eval_lt, LinExpr.eval_sub, LinExpr.eval_smul]
        have h1' : (q.1 : K) * ((p.1 : K) * x) < (q.1 : K) * p.2.eval val :=
          mul_lt_mul_of_pos_left h1 hq_pos
        have h2' : (p.1 : K) * q.2.eval val < (p.1 : K) * ((q.1 : K) * x) :=
          mul_lt_mul_of_pos_left h2 hp_pos
        linarith

/-- Eliminate one existential quantifier `∃ x_v` from a quantifier-free `BoolFormula LinAtom`. -/
def elimExistsQF (v : ℕ) (φ : BoolFormula LinAtom) : BoolFormula LinAtom :=
  BoolFormula.disjList ((toDNF true φ).map fun C =>
    BoolFormula.conjList ((elimClause v C).map BoolFormula.atom))

/-- Correctness of `elimExistsQF` over any linearly ordered field `K`. -/
theorem eval_elimExistsQF_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (v : ℕ) (φ : BoolFormula LinAtom) :
    (elimExistsQF v φ).eval (LinAtom.eval val) ↔
      ∃ x : K, φ.eval (LinAtom.eval (Function.update val v x)) := by
  simp only [elimExistsQF, BoolFormula.eval_disjList, List.mem_map]
  constructor
  · rintro ⟨_, ⟨C, hC, rfl⟩, hsat⟩
    rw [BoolFormula.eval_conjList] at hsat
    have hC' : ∀ a ∈ elimClause v C, a.eval val := fun a ha =>
      hsat (.atom a) (List.mem_map.mpr ⟨a, ha, rfl⟩)
    obtain ⟨x, hx⟩ := (eval_elimClause_iff val v C).mp hC'
    exact ⟨x, (eval_toDNF (Function.update val v x) true φ).mp ⟨C, hC, hx⟩⟩
  · rintro ⟨x, hx⟩
    obtain ⟨C, hC, hsat⟩ := (eval_toDNF (Function.update val v x) true φ).mpr hx
    have hC' := (eval_elimClause_iff val v C).mpr ⟨x, hsat⟩
    refine ⟨_, ⟨C, hC, rfl⟩, ?_⟩
    rw [BoolFormula.eval_conjList]
    intro ψ hψ
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hψ
    exact hC' a ha

/-- Full quantifier elimination for `FOFormula LinAtom`. -/
def elimQuantifiers : FOFormula LinAtom → BoolFormula LinAtom
  | .qf φ => φ
  | .not φ => .not (elimQuantifiers φ)
  | .and φ ψ => .and (elimQuantifiers φ) (elimQuantifiers ψ)
  | .or φ ψ => .or (elimQuantifiers φ) (elimQuantifiers ψ)
  | .ex v φ => elimExistsQF v (elimQuantifiers φ)
  | .all v φ => .not (elimExistsQF v (.not (elimQuantifiers φ)))

/-- Uniform Fourier–Motzkin quantifier elimination for `FOFormula LinAtom` over any linearly
ordered field `K`. -/
theorem eval_elimQuantifiers_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (val : ℕ → K) (φ : FOFormula LinAtom) :
    (elimQuantifiers φ).eval (LinAtom.eval val) ↔ φ.eval LinAtom.eval val := by
  induction φ generalizing val with
  | qf _ => rfl
  | not φ ih => simp [elimQuantifiers, ih]
  | and φ ψ ih₁ ih₂ => simp [elimQuantifiers, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [elimQuantifiers, ih₁, ih₂]
  | ex v φ ih =>
    simp only [elimQuantifiers,       FOFormula.eval_ex, eval_elimExistsQF_iff, ih]
  | all v φ ih =>
    simp only [elimQuantifiers,       BoolFormula.eval_not,           FOFormula.eval_all,
      eval_elimExistsQF_iff, ih,
      not_exists, not_not]

end RealQE

/-- **Proposition `prop:qe-reals`** (`main.tex:746-748`): Linear Real Arithmetic over
`⟨ℝ; +, <, 1, 0⟩` admits quantifier elimination. -/
theorem qe_reals (φ : FOFormula LinAtom) :
    ∃ ψ : BoolFormula LinAtom, ∀ val : ℕ → ℝ,
      ψ.eval (LinAtom.eval val) ↔ φ.eval LinAtom.eval val :=
  ⟨RealQE.elimQuantifiers φ, fun val => RealQE.eval_elimQuantifiers_iff val φ⟩

/-- Quantifier elimination for `⟨ℚ; +, <, 1, 0⟩`. -/
theorem qe_rationals (φ : FOFormula LinAtom) :
    ∃ ψ : BoolFormula LinAtom, ∀ val : ℕ → ℚ,
      ψ.eval (LinAtom.eval val) ↔ φ.eval LinAtom.eval val :=
  ⟨RealQE.elimQuantifiers φ, fun val => RealQE.eval_elimQuantifiers_iff val φ⟩

/-- Elementary equivalence of `⟨ℝ; +, <, 1, 0⟩` and `⟨ℚ; +, <, 1, 0⟩` (`main.tex:1714-1716`). -/
theorem elementary_equiv_real_rat (φ : FOFormula LinAtom) (val : ℕ → ℚ) :
    φ.eval LinAtom.eval (fun i => (val i : ℝ)) ↔ φ.eval LinAtom.eval val := by
  rw [← RealQE.eval_elimQuantifiers_iff (fun i => (val i : ℝ)) φ,
      ← RealQE.eval_elimQuantifiers_iff val φ]
  have hqf : ∀ ψ : BoolFormula LinAtom,
      ψ.eval (LinAtom.eval (fun i => (val i : ℝ))) ↔ ψ.eval (LinAtom.eval val) := by
    intro ψ
    induction ψ with
    | atom a =>
      cases a with
      | lt e =>
        have hmap := LinExpr.map_eval (Rat.castHom ℝ) val e
        simp only [Rat.coe_castHom, Function.comp_def] at hmap
        simp only [BoolFormula.eval_atom,           LinAtom.eval_lt,
            ← hmap]
        exact_mod_cast Iff.rfl
      | eq e =>
        have hmap := LinExpr.map_eval (Rat.castHom ℝ) val e
        simp only [Rat.coe_castHom, Function.comp_def] at hmap
        simp only [BoolFormula.eval_atom,             LinAtom.eval_eq, ← hmap]
        exact_mod_cast Iff.rfl
    | tt => rfl
    | ff => rfl
    | not ψ ih => exact not_congr ih
    | and ψ₁ ψ₂ ih₁ ih₂ => exact and_congr ih₁ ih₂
    | or ψ₁ ψ₂ ih₁ ih₂ => exact or_congr ih₁ ih₂
  exact hqf (RealQE.elimQuantifiers φ)

end Papers.arxiv_2311_04031
