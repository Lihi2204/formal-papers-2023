module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Fang Chen, David Chocholatý, Vojtěch
   Havlena, Lukáš Holík, Ondřej Lengál, Juraj Síč, "Z3-Noodler: An Automata-based String Solver
   (Technical Report)", arXiv:2310.08327, https://arxiv.org/abs/2310.08327. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08327.Stabilization

import Mathlib.Order.Prod.Lex.Basic

/-!
# Quadratic Equations, Nielsen Transformation, and Flat Counter Systems

Formalizes the Nielsen transformation for quadratic word equations and the flat counter-automaton
length-formula extraction from Section 3 (`main.tex:828-841`) and Appendix B
(`\label{sec:nielsen-example}`, `main.tex:1348-1424`, Figure 2) of `arXiv:2310.08327`.

## Main definitions

* `Papers.arxiv_2310_08327.IsQuadraticEq`, `IsQuadraticSystem`: quadratic word equations and
  systems in which every variable occurs at most twice (`main.tex:828-829`).
* `Papers.arxiv_2310_08327.NielsenSubst`, `NielsenStep`, `NielsenPath`: Nielsen graph
  rewriting rules (prefix trimming, `x ↪ ε`, `x ↪ a · x`, `x ↪ y · x`) and multi-step paths.
* `Papers.arxiv_2310_08327.CounterOp`, `CounterAutomaton`, `CounterAutomaton.IsFlat`:
  counter automata and the flatness property permitting only self-loop cycles (`main.tex:838-839`).
* `Papers.arxiv_2310_08327.nielsenCounterAutomaton`: counter automaton obtained by reversing
  the Nielsen graph (`main.tex:835-836`).
* `Papers.arxiv_2310_08327.appendixBEq`, `fig2CounterAutomaton`, `appendixBLengthFormula`:
  the concrete Appendix B example `xy = ax` and Figure 2 counter system (`main.tex:1348-1424`).

## Main results

* `nielsenPath_sound`, `nielsenPath_complete`, `nielsenPath_satisfiable_iff`: soundness and
  completeness of Nielsen-graph reachability of `ε = ε` for arbitrary word equations.
* `nielsenStep_preserves_quadratic`, `nielsenPath_preserves_quadratic`: Nielsen steps preserve
  the quadratic property.
* `nielsenCounterAutomaton_acceptedLengths_eq`: exact correspondence between accepted length
  valuations of `nielsenCounterAutomaton eq` and length vectors of solutions of `eq`.
* `fig2CounterAutomaton_isFlat`, `appendixBLengthFormula_iff`, `appendixBEq_solutions_iff`,
  `appendixB_lengths_characterization`: complete verification of Appendix B (`xy = ax`,
  Figure 2a–2b, and equivalence of `φ(x, y)` to `y = 1 ∧ x ≥ 0`).
-/

public section

namespace Papers.arxiv_2310_08327

universe u v

/-! ### Quadratic word equations (`main.tex:828-829`) -/

section Quadratic

variable {α : Type u} {X : Type v}

/-- Number of occurrences of variable `x` in a word term `t`. -/
def varOccTerm [DecidableEq X] (x : X) (t : WordTerm α X) : ℕ :=
  match t with
  | [] => 0
  | .inl y :: rest => (if y = x then 1 else 0) + varOccTerm x rest
  | .inr _ :: rest => varOccTerm x rest

/-- Number of occurrences of variable `x` across both sides of a word equation `eq`. -/
def varOccEq [DecidableEq X] (x : X) (eq : WordEq α X) : ℕ :=
  varOccTerm x eq.1 + varOccTerm x eq.2

/-- Number of occurrences of variable `x` across a system `E` of word equations. -/
def varOccSystem [DecidableEq X] (x : X) (E : WordEqSystem α X) : ℕ :=
  (E.map (varOccEq x)).sum

/-- A word equation is quadratic if every variable occurs at most twice (`main.tex:828-829`). -/
def IsQuadraticEq [DecidableEq X] (eq : WordEq α X) : Prop :=
  ∀ x : X, varOccEq x eq ≤ 2

/-- A system of word equations is quadratic if every variable occurs at most twice across the
entire system (`main.tex:828-829`). -/
def IsQuadraticSystem [DecidableEq X] (E : WordEqSystem α X) : Prop :=
  ∀ x : X, varOccSystem x E ≤ 2

@[simp]
theorem varOccTerm_nil [DecidableEq X] (x : X) :
    varOccTerm (α := α) x [] = 0 := by rfl

@[simp]
theorem varOccTerm_cons_var [DecidableEq X] (x y : X) (t : WordTerm α X) :
    varOccTerm x (.inl y :: t) = (if y = x then 1 else 0) + varOccTerm x t := by rfl

@[simp]
theorem varOccTerm_cons_char [DecidableEq X] (x : X) (a : α) (t : WordTerm α X) :
    varOccTerm x (.inr a :: t) = varOccTerm x t := by rfl

/-- Variable occurrence counts add over term concatenation. -/
@[simp]
theorem varOccTerm_append [DecidableEq X] (x : X) (t₁ t₂ : WordTerm α X) :
    varOccTerm x (t₁ ++ t₂) = varOccTerm x t₁ + varOccTerm x t₂ := by
  induction t₁ with
  | nil => simp
  | cons s t₁ ih =>
    cases s with
    | inl y => simp [ih, Nat.add_assoc]
    | inr a => simp [ih]

/-- Characterization of `IsQuadraticEq`. -/
theorem isQuadraticEq_iff [DecidableEq X] (eq : WordEq α X) :
    IsQuadraticEq eq ↔ ∀ x : X, varOccEq x eq ≤ 2 := by rfl

/-- Characterization of `IsQuadraticSystem`. -/
theorem isQuadraticSystem_iff [DecidableEq X] (E : WordEqSystem α X) :
    IsQuadraticSystem E ↔ ∀ x : X, varOccSystem x E ≤ 2 := by rfl

/-- A singleton system `[eq]` is quadratic iff `eq` is quadratic. -/
theorem isQuadraticSystem_singleton_iff [DecidableEq X] (eq : WordEq α X) :
    IsQuadraticSystem [eq] ↔ IsQuadraticEq eq := by
  simp only [isQuadraticSystem_iff, isQuadraticEq_iff, varOccSystem, List.map_singleton,
    List.sum_singleton]

end Quadratic

/-! ### Nielsen substitutions and Nielsen graph transitions (`main.tex:830-834, 1417-1419`) -/

/-- Elementary substitution labels on edges of a Nielsen graph (`main.tex:1369-1372, 1418-1419`). -/
inductive NielsenSubst (α : Type u) (X : Type v) : Type (max u v) where
  /-- Identity substitution (common prefix trimming). -/
  | id : NielsenSubst α X
  /-- Variable elimination `x ↪ ε`. -/
  | elim (x : X) : NielsenSubst α X
  /-- Constant shift `x ↪ a · x`. -/
  | constShift (x : X) (a : α) : NielsenSubst α X
  /-- Variable shift `x ↪ y · x`. -/
  | varShift (x y : X) : NielsenSubst α X
  deriving DecidableEq

section NielsenGraph

variable {α : Type u} {X : Type v}

/-- Syntactic action of a Nielsen substitution on a `WordTerm`. -/
def applySubstTerm [DecidableEq X] (σ : NielsenSubst α X) : WordTerm α X → WordTerm α X
  | [] => []
  | .inl z :: rest =>
    match σ with
    | .id => .inl z :: applySubstTerm σ rest
    | .elim x => if z = x then applySubstTerm σ rest else .inl z :: applySubstTerm σ rest
    | .constShift x a =>
      if z = x then .inr a :: .inl x :: applySubstTerm σ rest
      else .inl z :: applySubstTerm σ rest
    | .varShift x y =>
      if z = x then .inl y :: .inl x :: applySubstTerm σ rest
      else .inl z :: applySubstTerm σ rest
  | .inr b :: rest => .inr b :: applySubstTerm σ rest

/-- Backward action of a Nielsen substitution on a string valuation `ν : X → List α`,
reconstructing a solution of the source equation from a solution of the target equation. -/
def composeSubstVal [DecidableEq X] (σ : NielsenSubst α X) (ν : X → List α) : X → List α :=
  match σ with
  | .id => ν
  | .elim x => Function.update ν x []
  | .constShift x a => Function.update ν x (a :: ν x)
  | .varShift x y => Function.update ν x (ν y ++ ν x)

/-- Backward action of a sequence of Nielsen substitutions along a path. -/
def composeSubstList [DecidableEq X] : List (NielsenSubst α X) → (X → List α) → (X → List α)
  | [], ν => ν
  | σ :: σs, ν => composeSubstVal σ (composeSubstList σs ν)

@[simp]
theorem applySubstTerm_nil [DecidableEq X] (σ : NielsenSubst α X) :
    applySubstTerm σ [] = [] := by rfl

@[simp]
theorem applySubstTerm_id [DecidableEq X] (t : WordTerm α X) :
    applySubstTerm (.id : NielsenSubst α X) t = t := by
  induction t with
  | nil => rfl
  | cons s t ih =>
    cases s with
    | inl z => simp [applySubstTerm, ih]
    | inr b => simp [applySubstTerm, ih]

@[simp]
theorem composeSubstVal_id [DecidableEq X] (ν : X → List α) :
    composeSubstVal (.id : NielsenSubst α X) ν = ν := by rfl

@[simp]
theorem composeSubstList_nil [DecidableEq X] (ν : X → List α) :
    composeSubstList ([] : List (NielsenSubst α X)) ν = ν := by rfl

@[simp]
theorem composeSubstList_cons [DecidableEq X] (σ : NielsenSubst α X)
    (σs : List (NielsenSubst α X)) (ν : X → List α) :
    composeSubstList (σ :: σs) ν = composeSubstVal σ (composeSubstList σs ν) := by rfl

/-- Evaluating a substituted term under `ν` equals evaluating the original term under
`composeSubstVal σ ν`. -/
theorem evalWordTerm_applySubstTerm [DecidableEq X] (σ : NielsenSubst α X)
    (ν : X → List α) (t : WordTerm α X) :
    evalWordTerm ν (applySubstTerm σ t) = evalWordTerm (composeSubstVal σ ν) t := by
  induction t with
  | nil => simp only [applySubstTerm_nil, evalWordTerm_nil]
  | cons s t ih =>
    cases s with
    | inr b =>
      simp only [applySubstTerm, evalWordTerm_cons_char, ih]
    | inl z =>
      cases σ with
      | id =>
        simp only [applySubstTerm, composeSubstVal_id, evalWordTerm_cons_var, ih]
      | elim x =>
        simp only [applySubstTerm]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, ih, evalWordTerm_cons_var]
          change evalWordTerm (composeSubstVal (.elim z) ν) t =
            Function.update ν z [] z ++ evalWordTerm (composeSubstVal (.elim z) ν) t
          simp
        · simp only [hzx, ↓reduceIte, evalWordTerm_cons_var, ih]
          change ν z ++ evalWordTerm (composeSubstVal (.elim x) ν) t =
            Function.update ν x [] z ++ evalWordTerm (composeSubstVal (.elim x) ν) t
          simp [hzx]
      | constShift x a =>
        simp only [applySubstTerm]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, evalWordTerm_cons_char, evalWordTerm_cons_var, ih]
          change a :: (ν z ++ evalWordTerm (composeSubstVal (.constShift z a) ν) t) =
            Function.update ν z (a :: ν z) z ++
              evalWordTerm (composeSubstVal (.constShift z a) ν) t
          simp
        · simp only [hzx, ↓reduceIte, evalWordTerm_cons_var, ih]
          change ν z ++ evalWordTerm (composeSubstVal (.constShift x a) ν) t =
            Function.update ν x (a :: ν x) z ++
              evalWordTerm (composeSubstVal (.constShift x a) ν) t
          simp [hzx]
      | varShift x y =>
        simp only [applySubstTerm]
        by_cases hzx : z = x
        · subst hzx
          simp only [↓reduceIte, evalWordTerm_cons_var, ih]
          change ν y ++ (ν z ++ evalWordTerm (composeSubstVal (.varShift z y) ν) t) =
            Function.update ν z (ν y ++ ν z) z ++
              evalWordTerm (composeSubstVal (.varShift z y) ν) t
          simp [List.append_assoc]
        · simp only [hzx, ↓reduceIte, evalWordTerm_cons_var, ih]
          change ν z ++ evalWordTerm (composeSubstVal (.varShift x y) ν) t =
            Function.update ν x (ν y ++ ν x) z ++
              evalWordTerm (composeSubstVal (.varShift x y) ν) t
          simp [hzx]

/-- Single-step Nielsen graph transition `eq₁ —[σ]→ eq₂` combining substitution with immediate
common-prefix trimming (`main.tex:830-834, 1417-1419`, Figure 2a). -/
inductive NielsenStep [DecidableEq X] :
    WordEq α X → NielsenSubst α X → WordEq α X → Prop where
  /-- Trim identical leading symbol `s` from both sides. -/
  | trimSym (s : WordSym α X) (u v : WordTerm α X) :
      NielsenStep (s :: u, s :: v) .id (u, v)
  /-- Substitute `x ↪ ε` when `x` leads the left-hand side. -/
  | elimLeft (x : X) (u v : WordTerm α X) :
      NielsenStep (.inl x :: u, v) (.elim x)
        (applySubstTerm (.elim x) u, applySubstTerm (.elim x) v)
  /-- Substitute `x ↪ ε` when `x` leads the right-hand side. -/
  | elimRight (x : X) (u v : WordTerm α X) :
      NielsenStep (u, .inl x :: v) (.elim x)
        (applySubstTerm (.elim x) u, applySubstTerm (.elim x) v)
  /-- Substitute `x ↪ a · x` and trim leading `a` when `x` leads the left and `a` the right. -/
  | constLeft (x : X) (a : α) (u v : WordTerm α X) :
      NielsenStep (.inl x :: u, .inr a :: v) (.constShift x a)
        (.inl x :: applySubstTerm (.constShift x a) u, applySubstTerm (.constShift x a) v)
  /-- Substitute `x ↪ a · x` and trim leading `a` when `a` leads the left and `x` the right. -/
  | constRight (x : X) (a : α) (u v : WordTerm α X) :
      NielsenStep (.inr a :: u, .inl x :: v) (.constShift x a)
        (applySubstTerm (.constShift x a) u, .inl x :: applySubstTerm (.constShift x a) v)
  /-- Substitute `x ↪ y · x` and trim leading `y` for distinct leading variables `x ≠ y`. -/
  | varLeft (x y : X) (hxy : x ≠ y) (u v : WordTerm α X) :
      NielsenStep (.inl x :: u, .inl y :: v) (.varShift x y)
        (.inl x :: applySubstTerm (.varShift x y) u, applySubstTerm (.varShift x y) v)
  /-- Substitute `y ↪ x · y` and trim leading `x` for distinct leading variables `x ≠ y`. -/
  | varRight (x y : X) (hxy : x ≠ y) (u v : WordTerm α X) :
      NielsenStep (.inl x :: u, .inl y :: v) (.varShift y x)
        (applySubstTerm (.varShift y x) u, .inl y :: applySubstTerm (.varShift y x) v)

/-- Multi-step path in the Nielsen graph recording the sequence of edge substitutions. -/
inductive NielsenPath [DecidableEq X] :
    WordEq α X → List (NielsenSubst α X) → WordEq α X → Prop where
  /-- Empty path staying at `eq`. -/
  | nil (eq : WordEq α X) : NielsenPath eq [] eq
  /-- Prepend a single Nielsen step to a path. -/
  | cons {eq₁ eq₂ eq₃ : WordEq α X} {σ : NielsenSubst α X} {σs : List (NielsenSubst α X)} :
      NielsenStep eq₁ σ eq₂ → NielsenPath eq₂ σs eq₃ → NielsenPath eq₁ (σ :: σs) eq₃

/-- Soundness of a single Nielsen step: any solution `ν` of `eq₂` lifts to a solution
`composeSubstVal σ ν` of `eq₁`. -/
theorem nielsenStep_sound [DecidableEq X] {eq₁ eq₂ : WordEq α X} {σ : NielsenSubst α X}
    (hstep : NielsenStep eq₁ σ eq₂) {ν : X → List α} (hν : eq₂.Satisfies ν) :
    eq₁.Satisfies (composeSubstVal σ ν) := by
  rw [WordEq.satisfies_iff] at hν ⊢
  cases hstep with
  | trimSym s u v =>
    cases s with
    | inl x => simp [hν]
    | inr a => simp [hν]
  | elimLeft x u v =>
    simp only [evalWordTerm_cons_var]
    rw [← evalWordTerm_applySubstTerm (.elim x) ν u,
      ← evalWordTerm_applySubstTerm (.elim x) ν v]
    change Function.update ν x [] x ++ _ = _
    simpa using hν
  | elimRight x u v =>
    simp only [evalWordTerm_cons_var]
    rw [← evalWordTerm_applySubstTerm (.elim x) ν u,
      ← evalWordTerm_applySubstTerm (.elim x) ν v]
    change _ = Function.update ν x [] x ++ _
    simpa using hν
  | constLeft x a u v =>
    simp only [evalWordTerm_cons_var, evalWordTerm_cons_char] at hν ⊢
    rw [← evalWordTerm_applySubstTerm (.constShift x a) ν u,
      ← evalWordTerm_applySubstTerm (.constShift x a) ν v]
    change Function.update ν x (a :: ν x) x ++ _ = a :: _
    simpa only [Function.update_self, List.cons_append] using congrArg (List.cons a) hν
  | constRight x a u v =>
    simp only [evalWordTerm_cons_var, evalWordTerm_cons_char] at hν ⊢
    rw [← evalWordTerm_applySubstTerm (.constShift x a) ν u,
      ← evalWordTerm_applySubstTerm (.constShift x a) ν v]
    change a :: _ = Function.update ν x (a :: ν x) x ++ _
    simpa only [Function.update_self, List.cons_append] using congrArg (List.cons a) hν
  | varLeft x y hxy u v =>
    simp only [evalWordTerm_cons_var] at hν ⊢
    rw [← evalWordTerm_applySubstTerm (.varShift x y) ν u,
      ← evalWordTerm_applySubstTerm (.varShift x y) ν v]
    change Function.update ν x (ν y ++ ν x) x ++ _ =
      Function.update ν x (ν y ++ ν x) y ++ _
    simpa only [Function.update_self, Function.update_of_ne hxy.symm, List.append_assoc] using
      congrArg (ν y ++ ·) hν
  | varRight x y hxy u v =>
    simp only [evalWordTerm_cons_var] at hν ⊢
    rw [← evalWordTerm_applySubstTerm (.varShift y x) ν u,
      ← evalWordTerm_applySubstTerm (.varShift y x) ν v]
    change Function.update ν y (ν x ++ ν y) x ++ _ =
      Function.update ν y (ν x ++ ν y) y ++ _
    simpa only [Function.update_self, Function.update_of_ne hxy, List.append_assoc] using
      congrArg (ν x ++ ·) hν

/-- Soundness of a Nielsen path: any solution `ν` of `eq₂` lifts to a solution
`composeSubstList σs ν` of `eq₁`. -/
theorem nielsenPath_sound [DecidableEq X] {eq₁ eq₂ : WordEq α X} {σs : List (NielsenSubst α X)}
    (hpath : NielsenPath eq₁ σs eq₂) {ν : X → List α} (hν : eq₂.Satisfies ν) :
    eq₁.Satisfies (composeSubstList σs ν) := by
  induction hpath with
  | nil => exact hν
  | cons hstep _ ih => exact nielsenStep_sound hstep (ih hν)

private theorem length_applySubstTerm_elim_le [DecidableEq X] (x : X) (t : WordTerm α X) :
    (applySubstTerm (.elim x) t).length ≤ t.length := by
  induction t with
  | nil => exact Nat.le_refl 0
  | cons s t ih =>
    cases s with
    | inr b =>
      simp only [applySubstTerm, List.length_cons]
      omega
    | inl z =>
      simp only [applySubstTerm, List.length_cons]
      by_cases hzx : z = x <;> simp [hzx] <;> omega

private theorem list_append_prefix_or_prefix {w₁ r₁ w₂ r₂ : List α}
    (h : w₁ ++ r₁ = w₂ ++ r₂) :
    (∃ d : List α, w₁ = w₂ ++ d) ∨ (∃ d : List α, w₂ = w₁ ++ d) := by
  by_cases hlen : w₁.length ≤ w₂.length
  · right
    refine ⟨w₂.drop w₁.length, ?_⟩
    have htake : (w₁ ++ r₁).take w₁.length = (w₂ ++ r₂).take w₁.length := congrArg _ h
    rw [List.take_left, List.take_append_of_le_length hlen] at htake
    calc w₂ = w₂.take w₁.length ++ w₂.drop w₁.length := (List.take_append_drop _ _).symm
      _ = w₁ ++ w₂.drop w₁.length := by rw [← htake]
  · left
    have hlen' : w₂.length ≤ w₁.length := Nat.le_of_not_ge hlen
    refine ⟨w₁.drop w₂.length, ?_⟩
    have htake : (w₁ ++ r₁).take w₂.length = (w₂ ++ r₂).take w₂.length := congrArg _ h
    rw [List.take_append_of_le_length hlen', List.take_left] at htake
    calc w₁ = w₁.take w₂.length ++ w₁.drop w₂.length := (List.take_append_drop _ _).symm
      _ = w₂ ++ w₁.drop w₂.length := by rw [htake]

private theorem nielsenPath_complete_aux [DecidableEq X] :
    ∀ (p : ℕ × ℕ) (eq : WordEq α X) (ν : X → List α),
      p = ((evalWordTerm ν eq.1).length, eq.1.length + eq.2.length) →
      eq.Satisfies ν →
      ∃ σs ν₀, NielsenPath eq σs ([], []) ∧ composeSubstList σs ν₀ = ν := by
  intro p
  induction p using
    WellFounded.induction (WellFounded.prod_lex Nat.lt_wfRel.wf Nat.lt_wfRel.wf) with
  | h p ih =>
    intro eq ν hp hsat
    rw [WordEq.satisfies_iff] at hsat
    rcases eq with ⟨u, v⟩
    cases u with
    | nil =>
      cases v with
      | nil =>
        exact ⟨[], ν, NielsenPath.nil ([], []), rfl⟩
      | cons s₂ v' =>
        cases s₂ with
        | inr b =>
          simp only [evalWordTerm_nil, evalWordTerm_cons_char, reduceCtorEq] at hsat
        | inl y =>
          simp only [evalWordTerm_nil, evalWordTerm_cons_var, List.nil_eq,
            List.append_eq_nil_iff] at hsat
          have hy : ν y = [] := hsat.1
          have hupd : composeSubstVal (.elim y) ν = ν := by
            funext z
            by_cases hzy : z = y
            · subst hzy; simp [composeSubstVal, hy]
            · simp [composeSubstVal, hzy]
          let eq' : WordEq α X :=
            (applySubstTerm (.elim y) [], applySubstTerm (.elim y) v')
          have hstep : NielsenStep ([], .inl y :: v') (.elim y) eq' :=
            NielsenStep.elimRight y [] v'
          have hsat' : eq'.Satisfies ν := by
            rw [WordEq.satisfies_iff]
            simp only [eq', applySubstTerm_nil, evalWordTerm_applySubstTerm, hupd,
              evalWordTerm_nil]
            exact hsat.2.symm
          have hmeas : Prod.Lex (· < ·) (· < ·)
              ((evalWordTerm ν eq'.1).length, eq'.1.length + eq'.2.length) p := by
            rw [hp]
            apply Prod.Lex.right
            simp only [eq', applySubstTerm_nil, List.length_nil, List.length_cons, zero_add]
            have := length_applySubstTerm_elim_le y v'
            omega
          obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν rfl hsat'
          refine ⟨.elim y :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
          rw [composeSubstList_cons, hcomp', hupd]
    | cons s₁ u' =>
      cases v with
      | nil =>
        cases s₁ with
        | inr a =>
          simp only [evalWordTerm_cons_char, evalWordTerm_nil, reduceCtorEq] at hsat
        | inl x =>
          simp only [evalWordTerm_cons_var, evalWordTerm_nil, List.append_eq_nil_iff] at hsat
          have hx : ν x = [] := hsat.1
          have hupd : composeSubstVal (.elim x) ν = ν := by
            funext z
            by_cases hzx : z = x
            · subst hzx; simp [composeSubstVal, hx]
            · simp [composeSubstVal, hzx]
          let eq' : WordEq α X :=
            (applySubstTerm (.elim x) u', applySubstTerm (.elim x) [])
          have hstep : NielsenStep (.inl x :: u', []) (.elim x) eq' :=
            NielsenStep.elimLeft x u' []
          have hsat' : eq'.Satisfies ν := by
            rw [WordEq.satisfies_iff]
            simp only [eq', applySubstTerm_nil, evalWordTerm_applySubstTerm, hupd,
              evalWordTerm_nil]
            exact hsat.2
          have hmeas : Prod.Lex (· < ·) (· < ·)
              ((evalWordTerm ν eq'.1).length, eq'.1.length + eq'.2.length) p := by
            rw [hp]
            have hlen_eq : (evalWordTerm ν eq'.1).length =
                (evalWordTerm ν (.inl x :: u')).length := by
              simp only [eq', evalWordTerm_applySubstTerm, hupd, evalWordTerm_cons_var, hx,
                List.nil_append]
            rw [hlen_eq]
            apply Prod.Lex.right
            simp only [eq', applySubstTerm_nil, List.length_nil, List.length_cons, add_zero]
            have := length_applySubstTerm_elim_le x u'
            omega
          obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν rfl hsat'
          refine ⟨.elim x :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
          rw [composeSubstList_cons, hcomp', hupd]
      | cons s₂ v' =>
        cases s₁ with
        | inr a =>
          cases s₂ with
          | inr b =>
            simp only [evalWordTerm_cons_char, List.cons.injEq] at hsat
            rcases hsat with ⟨rfl, htail⟩
            have hstep : NielsenStep (.inr a :: u', .inr a :: v') .id (u', v') :=
              NielsenStep.trimSym (.inr a) u' v'
            have hmeas : Prod.Lex (· < ·) (· < ·)
                ((evalWordTerm ν u').length, u'.length + v'.length) p := by
              rw [hp]
              apply Prod.Lex.left
              simp only [evalWordTerm_cons_char, List.length_cons]
              omega
            obtain ⟨σs, ν₀, hpath', hcomp'⟩ :=
              ih _ hmeas (u', v') ν rfl ((WordEq.satisfies_iff (u', v') ν).mpr htail)
            exact ⟨.id :: σs, ν₀, NielsenPath.cons hstep hpath', by simpa using hcomp'⟩
          | inl y =>
            cases hy : ν y with
            | nil =>
              have hupd : composeSubstVal (.elim y) ν = ν := by
                funext z
                by_cases hzy : z = y
                · subst hzy; simp [composeSubstVal, hy]
                · simp [composeSubstVal, hzy]
              let eq' : WordEq α X :=
                (applySubstTerm (.elim y) (.inr a :: u'), applySubstTerm (.elim y) v')
              have hstep : NielsenStep (.inr a :: u', .inl y :: v') (.elim y) eq' :=
                NielsenStep.elimRight y (.inr a :: u') v'
              have hsat' : eq'.Satisfies ν := by
                rw [WordEq.satisfies_iff]
                simp only [eq', evalWordTerm_applySubstTerm, hupd]
                simpa [evalWordTerm_cons_var, hy] using hsat
              have hmeas : Prod.Lex (· < ·) (· < ·)
                  ((evalWordTerm ν eq'.1).length, eq'.1.length + eq'.2.length) p := by
                rw [hp]
                have hlen_eq : (evalWordTerm ν eq'.1).length =
                    (evalWordTerm ν (.inr a :: u')).length := by
                  simp only [eq', evalWordTerm_applySubstTerm, hupd]
                rw [hlen_eq]
                apply Prod.Lex.right
                simp only [eq', List.length_cons]
                have h1 := length_applySubstTerm_elim_le y (.inr a :: u')
                have h2 := length_applySubstTerm_elim_le y v'
                simp only [List.length_cons] at h1
                omega
              obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν rfl hsat'
              refine ⟨.elim y :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
              rw [composeSubstList_cons, hcomp', hupd]
            | cons b w =>
              simp only [evalWordTerm_cons_char, evalWordTerm_cons_var, hy, List.cons_append,
                List.cons.injEq] at hsat
              rcases hsat with ⟨rfl, htail⟩
              let ν' : X → List α := Function.update ν y w
              have hupd : composeSubstVal (.constShift y a) ν' = ν := by
                funext z
                by_cases hzy : z = y
                · subst hzy; simp [composeSubstVal, ν', hy]
                · simp [composeSubstVal, ν', hzy]
              let eq' : WordEq α X :=
                (applySubstTerm (.constShift y a) u',
                  .inl y :: applySubstTerm (.constShift y a) v')
              have hstep : NielsenStep (.inr a :: u', .inl y :: v') (.constShift y a) eq' :=
                NielsenStep.constRight y a u' v'
              have hsat' : eq'.Satisfies ν' := by
                rw [WordEq.satisfies_iff]
                simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd, ν',
                  Function.update_self]
                exact htail
              have hmeas : Prod.Lex (· < ·) (· < ·)
                  ((evalWordTerm ν' eq'.1).length, eq'.1.length + eq'.2.length) p := by
                rw [hp]
                apply Prod.Lex.left
                simp only [eq', evalWordTerm_applySubstTerm, hupd, evalWordTerm_cons_char,
                  List.length_cons]
                omega
              obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν' rfl hsat'
              refine ⟨.constShift y a :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
              rw [composeSubstList_cons, hcomp', hupd]
        | inl x =>
          cases hx : ν x with
          | nil =>
            have hupd : composeSubstVal (.elim x) ν = ν := by
              funext z
              by_cases hzx : z = x
              · subst hzx; simp [composeSubstVal, hx]
              · simp [composeSubstVal, hzx]
            let eq' : WordEq α X :=
              (applySubstTerm (.elim x) u', applySubstTerm (.elim x) (s₂ :: v'))
            have hstep : NielsenStep (.inl x :: u', s₂ :: v') (.elim x) eq' :=
              NielsenStep.elimLeft x u' (s₂ :: v')
            have hsat' : eq'.Satisfies ν := by
              rw [WordEq.satisfies_iff]
              simp only [eq', evalWordTerm_applySubstTerm, hupd]
              simpa [evalWordTerm_cons_var, hx] using hsat
            have hmeas : Prod.Lex (· < ·) (· < ·)
                ((evalWordTerm ν eq'.1).length, eq'.1.length + eq'.2.length) p := by
              rw [hp]
              have hlen_eq : (evalWordTerm ν eq'.1).length =
                  (evalWordTerm ν (.inl x :: u')).length := by
                simp only [eq', evalWordTerm_applySubstTerm, hupd, evalWordTerm_cons_var, hx,
                  List.nil_append]
              rw [hlen_eq]
              apply Prod.Lex.right
              simp only [eq', List.length_cons]
              have h1 := length_applySubstTerm_elim_le x u'
              have h2 := length_applySubstTerm_elim_le x (s₂ :: v')
              simp only [List.length_cons] at h2
              omega
            obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν rfl hsat'
            refine ⟨.elim x :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
            rw [composeSubstList_cons, hcomp', hupd]
          | cons c w =>
            cases s₂ with
            | inr a =>
              simp only [evalWordTerm_cons_var, evalWordTerm_cons_char, hx, List.cons_append,
                List.cons.injEq] at hsat
              rcases hsat with ⟨rfl, htail⟩
              let ν' : X → List α := Function.update ν x w
              have hupd : composeSubstVal (.constShift x c) ν' = ν := by
                funext z
                by_cases hzx : z = x
                · subst hzx; simp [composeSubstVal, ν', hx]
                · simp [composeSubstVal, ν', hzx]
              let eq' : WordEq α X :=
                (.inl x :: applySubstTerm (.constShift x c) u',
                  applySubstTerm (.constShift x c) v')
              have hstep : NielsenStep (.inl x :: u', .inr c :: v') (.constShift x c) eq' :=
                NielsenStep.constLeft x c u' v'
              have hsat' : eq'.Satisfies ν' := by
                rw [WordEq.satisfies_iff]
                simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd, ν',
                  Function.update_self]
                exact htail
              have hmeas : Prod.Lex (· < ·) (· < ·)
                  ((evalWordTerm ν' eq'.1).length, eq'.1.length + eq'.2.length) p := by
                rw [hp]
                apply Prod.Lex.left
                simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd, ν',
                  Function.update_self, hx, List.cons_append, List.length_cons,
                  List.length_append]
                omega
              obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν' rfl hsat'
              refine ⟨.constShift x c :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
              rw [composeSubstList_cons, hcomp', hupd]
            | inl y =>
              by_cases hxy : x = y
              · subst hxy
                simp only [evalWordTerm_cons_var, List.append_cancel_left_eq] at hsat
                have hstep : NielsenStep (.inl x :: u', .inl x :: v') .id (u', v') :=
                  NielsenStep.trimSym (.inl x) u' v'
                have hmeas : Prod.Lex (· < ·) (· < ·)
                    ((evalWordTerm ν u').length, u'.length + v'.length) p := by
                  rw [hp]
                  apply Prod.Lex.left
                  simp only [evalWordTerm_cons_var, hx, List.cons_append, List.length_cons,
                    List.length_append]
                  omega
                obtain ⟨σs, ν₀, hpath', hcomp'⟩ :=
                  ih _ hmeas (u', v') ν rfl ((WordEq.satisfies_iff (u', v') ν).mpr hsat)
                exact ⟨.id :: σs, ν₀, NielsenPath.cons hstep hpath', by simpa using hcomp'⟩
              · cases hy : ν y with
                | nil =>
                  have hupd : composeSubstVal (.elim y) ν = ν := by
                    funext z
                    by_cases hzy : z = y
                    · subst hzy; simp [composeSubstVal, hy]
                    · simp [composeSubstVal, hzy]
                  let eq' : WordEq α X :=
                    (applySubstTerm (.elim y) (.inl x :: u'), applySubstTerm (.elim y) v')
                  have hstep : NielsenStep (.inl x :: u', .inl y :: v') (.elim y) eq' :=
                    NielsenStep.elimRight y (.inl x :: u') v'
                  have hsat' : eq'.Satisfies ν := by
                    rw [WordEq.satisfies_iff]
                    simp only [eq', evalWordTerm_applySubstTerm, hupd]
                    simpa [evalWordTerm_cons_var, hy] using hsat
                  have hmeas : Prod.Lex (· < ·) (· < ·)
                      ((evalWordTerm ν eq'.1).length, eq'.1.length + eq'.2.length) p := by
                    rw [hp]
                    have hlen_eq : (evalWordTerm ν eq'.1).length =
                        (evalWordTerm ν (.inl x :: u')).length := by
                      simp only [eq', evalWordTerm_applySubstTerm, hupd]
                    rw [hlen_eq]
                    apply Prod.Lex.right
                    simp only [eq', List.length_cons]
                    have h1 := length_applySubstTerm_elim_le y (.inl x :: u')
                    have h2 := length_applySubstTerm_elim_le y v'
                    simp only [List.length_cons] at h1
                    omega
                  obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν rfl hsat'
                  refine ⟨.elim y :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
                  rw [composeSubstList_cons, hcomp', hupd]
                | cons d wy =>
                  simp only [evalWordTerm_cons_var] at hsat
                  rcases list_append_prefix_or_prefix hsat with ⟨rem, hrem⟩ | ⟨rem, hrem⟩
                  · let ν' : X → List α := Function.update ν x rem
                    have hupd : composeSubstVal (.varShift x y) ν' = ν := by
                      funext z
                      by_cases hzx : z = x
                      · subst hzx
                        simp [composeSubstVal, ν', Function.update_of_ne (Ne.symm hxy), hrem]
                      · simp [composeSubstVal, ν', hzx]
                    let eq' : WordEq α X :=
                      (.inl x :: applySubstTerm (.varShift x y) u',
                        applySubstTerm (.varShift x y) v')
                    have hstep : NielsenStep (.inl x :: u', .inl y :: v') (.varShift x y) eq' :=
                      NielsenStep.varLeft x y hxy u' v'
                    have hsat' : eq'.Satisfies ν' := by
                      rw [WordEq.satisfies_iff]
                      simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd,
                        ν', Function.update_self]
                      rw [hrem, List.append_assoc] at hsat
                      exact List.append_cancel_left hsat
                    have hmeas : Prod.Lex (· < ·) (· < ·)
                        ((evalWordTerm ν' eq'.1).length, eq'.1.length + eq'.2.length) p := by
                      rw [hp]
                      apply Prod.Lex.left
                      simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd,
                        ν', Function.update_self, hrem, hy, List.cons_append, List.length_cons,
                        List.length_append]
                      omega
                    obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν' rfl hsat'
                    refine ⟨.varShift x y :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
                    rw [composeSubstList_cons, hcomp', hupd]
                  · let ν' : X → List α := Function.update ν y rem
                    have hupd : composeSubstVal (.varShift y x) ν' = ν := by
                      funext z
                      by_cases hzy : z = y
                      · subst hzy
                        simp [composeSubstVal, ν', Function.update_of_ne hxy, hrem]
                      · simp [composeSubstVal, ν', hzy]
                    let eq' : WordEq α X :=
                      (applySubstTerm (.varShift y x) u',
                        .inl y :: applySubstTerm (.varShift y x) v')
                    have hstep : NielsenStep (.inl x :: u', .inl y :: v') (.varShift y x) eq' :=
                      NielsenStep.varRight x y hxy u' v'
                    have hsat' : eq'.Satisfies ν' := by
                      rw [WordEq.satisfies_iff]
                      simp only [eq', evalWordTerm_cons_var, evalWordTerm_applySubstTerm, hupd,
                        ν', Function.update_self]
                      rw [hrem, List.append_assoc] at hsat
                      exact List.append_cancel_left hsat
                    have hmeas : Prod.Lex (· < ·) (· < ·)
                        ((evalWordTerm ν' eq'.1).length, eq'.1.length + eq'.2.length) p := by
                      rw [hp]
                      apply Prod.Lex.left
                      simp only [eq', evalWordTerm_applySubstTerm, hupd, evalWordTerm_cons_var,
                        hx, List.cons_append, List.length_cons, List.length_append]
                      omega
                    obtain ⟨σs, ν₀, hpath', hcomp'⟩ := ih _ hmeas eq' ν' rfl hsat'
                    refine ⟨.varShift y x :: σs, ν₀, NielsenPath.cons hstep hpath', ?_⟩
                    rw [composeSubstList_cons, hcomp', hupd]

/-- Completeness of the Nielsen graph (`main.tex:830-834`): every solution `ν` of a word equation
`eq` is realized by a finite Nielsen path from `eq` to `([], [])`. -/
theorem nielsenPath_complete [DecidableEq X] {eq : WordEq α X} {ν : X → List α}
    (hsat : eq.Satisfies ν) :
    ∃ σs ν₀, NielsenPath eq σs ([], []) ∧ composeSubstList σs ν₀ = ν :=
  nielsenPath_complete_aux _ eq ν rfl hsat

/-- Soundness and completeness of Nielsen-graph reachability (`main.tex:830-834`): a word equation
is satisfiable iff the empty equation `([], [])` is reachable in the Nielsen graph. -/
theorem nielsenPath_satisfiable_iff [DecidableEq X] (eq : WordEq α X) :
    eq.Satisfiable ↔ ∃ σs : List (NielsenSubst α X), NielsenPath eq σs ([], []) := by
  rw [WordEq.satisfiable_iff]
  constructor
  · rintro ⟨ν, hsat⟩
    obtain ⟨σs, _, hpath, _⟩ := nielsenPath_complete hsat
    exact ⟨σs, hpath⟩
  · rintro ⟨σs, hpath⟩
    exact ⟨composeSubstList σs (fun _ ↦ []),
      nielsenPath_sound hpath ((WordEq.satisfies_iff ([], []) _).mpr rfl)⟩

/-! ### Preservation of the quadratic property under Nielsen steps -/

private theorem varOccTerm_applySubstTerm_elim [DecidableEq X] (z x : X) (t : WordTerm α X) :
    varOccTerm z (applySubstTerm (.elim x) t) = if z = x then 0 else varOccTerm z t := by
  induction t with
  | nil => simp
  | cons s t ih =>
    cases s with
    | inr b => simp [applySubstTerm, ih]
    | inl w =>
      simp only [applySubstTerm, varOccTerm_cons_var]
      by_cases hwx : w = x
      · subst hwx
        by_cases hzw : z = w
        · subst hzw; simp [ih]
        · simp [hzw, Ne.symm hzw, ih]
      · simp only [hwx, ↓reduceIte, varOccTerm_cons_var, ih]
        by_cases hzx : z = x
        · subst hzx
          simp [hwx]
        · simp [hzx]

private theorem varOccTerm_applySubstTerm_constShift [DecidableEq X]
    (z x : X) (a : α) (t : WordTerm α X) :
    varOccTerm z (applySubstTerm (.constShift x a) t) = varOccTerm z t := by
  induction t with
  | nil => simp
  | cons s t ih =>
    cases s with
    | inr b => simp [applySubstTerm, ih]
    | inl w =>
      simp only [applySubstTerm, varOccTerm_cons_var]
      by_cases hwx : w = x
      · subst hwx; simp [ih]
      · simp [hwx, ih]

private theorem varOccTerm_applySubstTerm_varShift [DecidableEq X]
    (z x y : X) (hxy : x ≠ y) (t : WordTerm α X) :
    varOccTerm z (applySubstTerm (.varShift x y) t) =
      if z = y then varOccTerm y t + varOccTerm x t else varOccTerm z t := by
  induction t with
  | nil => simp
  | cons s t ih =>
    cases s with
    | inr b => simp [applySubstTerm, ih]
    | inl w =>
      simp only [applySubstTerm, varOccTerm_cons_var]
      by_cases hwx : w = x
      · subst hwx
        simp only [↓reduceIte, varOccTerm_cons_var, ih]
        by_cases hzy : z = y
        · subst hzy
          simp [hxy]
          omega
        · simp [hzy, Ne.symm hzy]
      · simp only [hwx, ↓reduceIte, varOccTerm_cons_var, ih]
        by_cases hzy : z = y
        · subst hzy
          by_cases hwz : w = z <;> simp [hwz]
          omega
        · simp [hzy]

/-- Every Nielsen transformation step preserves the quadratic property (`main.tex:828-834`). -/
theorem nielsenStep_preserves_quadratic [DecidableEq X] {eq₁ eq₂ : WordEq α X}
    {σ : NielsenSubst α X} (hstep : NielsenStep eq₁ σ eq₂) (hq : IsQuadraticEq eq₁) :
    IsQuadraticEq eq₂ := by
  rw [isQuadraticEq_iff] at hq ⊢
  intro z
  have hqz := hq z
  cases hstep with
  | trimSym s u v =>
    cases s with
    | inr a => simpa [varOccEq] using hqz
    | inl x =>
      simp only [varOccEq, varOccTerm_cons_var] at hqz ⊢
      omega
  | elimLeft x u v =>
    simp only [varOccEq, varOccTerm_applySubstTerm_elim] at hqz ⊢
    simp only [varOccTerm_cons_var] at hqz
    split_ifs <;> omega
  | elimRight x u v =>
    simp only [varOccEq, varOccTerm_applySubstTerm_elim] at hqz ⊢
    simp only [varOccTerm_cons_var] at hqz
    split_ifs <;> omega
  | constLeft x a u v =>
    simp only [varOccEq, varOccTerm_cons_var, varOccTerm_cons_char,
      varOccTerm_applySubstTerm_constShift] at hqz ⊢
    exact hqz
  | constRight x a u v =>
    simp only [varOccEq, varOccTerm_cons_var, varOccTerm_cons_char,
      varOccTerm_applySubstTerm_constShift] at hqz ⊢
    exact hqz
  | varLeft x y hxy u v =>
    simp only [varOccEq, varOccTerm_cons_var, varOccTerm_applySubstTerm_varShift _ _ _ hxy]
    by_cases hzy : z = y
    · subst hzy
      have hqx := hq x
      simp only [varOccEq, varOccTerm_cons_var, ↓reduceIte, hxy, Ne.symm hxy] at hqx hqz
      simp only [hxy, ↓reduceIte]
      omega
    · simp only [hzy, ↓reduceIte]
      simp only [varOccEq, varOccTerm_cons_var] at hqz
      omega
  | varRight x y hxy u v =>
    simp only [varOccEq, varOccTerm_cons_var,
      varOccTerm_applySubstTerm_varShift _ _ _ hxy.symm]
    by_cases hzx : z = x
    · subst hzx
      have hqy := hq y
      simp only [varOccEq, varOccTerm_cons_var, ↓reduceIte, hxy, Ne.symm hxy] at hqy hqz
      simp only [Ne.symm hxy, ↓reduceIte]
      omega
    · simp only [hzx, ↓reduceIte]
      simp only [varOccEq, varOccTerm_cons_var] at hqz
      omega

/-- Every multi-step Nielsen path preserves the quadratic property. -/
theorem nielsenPath_preserves_quadratic [DecidableEq X] {eq₁ eq₂ : WordEq α X}
    {σs : List (NielsenSubst α X)} (hpath : NielsenPath eq₁ σs eq₂) (hq : IsQuadraticEq eq₁) :
    IsQuadraticEq eq₂ := by
  induction hpath with
  | nil => exact hq
  | cons hstep _ ih => exact ih (nielsenStep_preserves_quadratic hstep hq)

end NielsenGraph

/-! ### Counter automata, flatness, and the Nielsen counter system (`main.tex:835-841`) -/

/-- Counter operations generated by Nielsen graph transitions (`main.tex:835-840`, Figure 2b). -/
inductive CounterOp (X : Type v) : Type v where
  /-- Leave all counters unchanged. -/
  | noop : CounterOp X
  /-- Reset counter `x` to `0` (`x := 0`). -/
  | setZero (x : X) : CounterOp X
  /-- Increment counter `x` by constant `c` (`x := x + c`). -/
  | addConst (x : X) (c : ℕ) : CounterOp X
  /-- Add counter `y` into counter `x` (`x := x + y`). -/
  | addVar (x y : X) : CounterOp X
  deriving DecidableEq

/-- Execute a `CounterOp` on a counter valuation `c : X → ℕ`. -/
def applyCounterOp {X : Type v} [DecidableEq X] (op : CounterOp X) (c : X → ℕ) : X → ℕ :=
  match op with
  | .noop => c
  | .setZero x => Function.update c x 0
  | .addConst x k => Function.update c x (c x + k)
  | .addVar x y => Function.update c x (c y + c x)

/-- A counter automaton over state type `Q` and counter variable set `X`, extending `Cslib.LTS`
over counter operations (`main.tex:835-841`). -/
@[ext]
structure CounterAutomaton (Q : Type u) (X : Type v) extends Cslib.LTS Q (CounterOp X) where
  /-- Initial states. -/
  init : Set Q
  /-- Accepting states. -/
  accept : Set Q

namespace CounterAutomaton

variable {Q : Type u} {X : Type v}

/-- Multi-step counter-updating reachability in a `CounterAutomaton`. -/
inductive Reach [DecidableEq X] (A : CounterAutomaton Q X) :
    Q → (X → ℕ) → Q → (X → ℕ) → Prop where
  /-- Zero-step run staying at `(q, c)`. -/
  | refl (q : Q) (c : X → ℕ) : A.Reach q c q c
  /-- Extend a run by one transition `q₂ —[op]→ q₃`. -/
  | step {q₁ q₂ q₃ : Q} {c₁ c₂ : X → ℕ} {op : CounterOp X} :
      A.Reach q₁ c₁ q₂ c₂ → A.Tr q₂ op q₃ → A.Reach q₁ c₁ q₃ (applyCounterOp op c₂)

/-- Non-empty state reachability `q₁ —+→ q₂` in the underlying control graph of `A`. -/
inductive StateReach (A : CounterAutomaton Q X) : Q → Q → Prop where
  /-- Single transition. -/
  | single {q₁ q₂ : Q} {op : CounterOp X} : A.Tr q₁ op q₂ → A.StateReach q₁ q₂
  /-- Transitive composition. -/
  | trans {q₁ q₂ q₃ : Q} : A.StateReach q₁ q₂ → A.StateReach q₂ q₃ → A.StateReach q₁ q₃

/-- A counter automaton is flat iff it only allows cycles that are self-loops (`main.tex:838-839`),
equivalently no two distinct states are mutually reachable. -/
def IsFlat (A : CounterAutomaton Q X) : Prop :=
  ∀ ⦃q₁ q₂ : Q⦄, A.StateReach q₁ q₂ → A.StateReach q₂ q₁ → q₁ = q₂

/-- Characterization of `CounterAutomaton.IsFlat`. -/
theorem isFlat_iff (A : CounterAutomaton Q X) :
    A.IsFlat ↔ ∀ ⦃q₁ q₂ : Q⦄, A.StateReach q₁ q₂ → A.StateReach q₂ q₁ → q₁ = q₂ := by rfl

/-- Set of counter valuations accepted by `A` starting from some initial state and arbitrary
initial counter valuation. -/
def acceptedLengths [DecidableEq X] (A : CounterAutomaton Q X) : Set (X → ℕ) :=
  { c | ∃ q₀ ∈ A.init, ∃ c₀ : X → ℕ, ∃ qf ∈ A.accept, A.Reach q₀ c₀ qf c }

/-- Characterization of membership in `CounterAutomaton.acceptedLengths`. -/
theorem mem_acceptedLengths_iff [DecidableEq X] (A : CounterAutomaton Q X) (c : X → ℕ) :
    c ∈ A.acceptedLengths ↔
      ∃ q₀ ∈ A.init, ∃ c₀ : X → ℕ, ∃ qf ∈ A.accept, A.Reach q₀ c₀ qf c := by rfl

end CounterAutomaton

/-- Counter operation corresponding to a Nielsen substitution (`main.tex:835-836, 1399-1402`). -/
def nielsenCounterOp {α : Type u} {X : Type v} : NielsenSubst α X → CounterOp X
  | .id => .noop
  | .elim x => .setZero x
  | .constShift x _ => .addConst x 1
  | .varShift x y => .addVar x y

/-- Applying `nielsenCounterOp σ` to the length vector of `ν` yields the length vector of
`composeSubstVal σ ν`. -/
theorem applyCounterOp_nielsenCounterOp {α : Type u} {X : Type v} [DecidableEq X]
    (σ : NielsenSubst α X) (ν : X → List α) :
    applyCounterOp (nielsenCounterOp σ) (fun z ↦ (ν z).length) =
      fun z ↦ (composeSubstVal σ ν z).length := by
  funext z
  cases σ with
  | id => rfl
  | elim x =>
    by_cases hzx : z = x
    · subst hzx; simp [nielsenCounterOp, applyCounterOp, composeSubstVal]
    · simp [nielsenCounterOp, applyCounterOp, composeSubstVal, hzx]
  | constShift x a =>
    by_cases hzx : z = x
    · subst hzx; simp [nielsenCounterOp, applyCounterOp, composeSubstVal]
    · simp [nielsenCounterOp, applyCounterOp, composeSubstVal, hzx]
  | varShift x y =>
    by_cases hzx : z = x
    · subst hzx; simp [nielsenCounterOp, applyCounterOp, composeSubstVal, List.length_append]
    · simp [nielsenCounterOp, applyCounterOp, composeSubstVal, hzx]

/-- Counter automaton corresponding to the reversed Nielsen graph of a word equation `eq`
(`main.tex:835-836`, Figure 2b). -/
def nielsenCounterAutomaton {α : Type u} {X : Type v} [DecidableEq X] (eq : WordEq α X) :
    CounterAutomaton (WordEq α X) X where
  init := {([], [])}
  accept := {eq}
  Tr eq₂ op eq₁ := ∃ σ : NielsenSubst α X, NielsenStep eq₁ σ eq₂ ∧ op = nielsenCounterOp σ

private theorem nielsenCounter_reach_of_path {α : Type u} {X : Type v} [DecidableEq X]
    {eq₀ eq₁ eq₂ : WordEq α X} {σs : List (NielsenSubst α X)}
    (hpath : NielsenPath eq₁ σs eq₂) (ν : X → List α) :
    (nielsenCounterAutomaton eq₀).Reach eq₂ (fun z ↦ (ν z).length)
      eq₁ (fun z ↦ (composeSubstList σs ν z).length) := by
  induction hpath with
  | nil => exact CounterAutomaton.Reach.refl _ _
  | cons hstep _ ih =>
    rw [composeSubstList_cons, ← applyCounterOp_nielsenCounterOp]
    exact CounterAutomaton.Reach.step ih ⟨_, hstep, rfl⟩

private theorem nielsenPath_of_counter_reach {α : Type u} {X : Type v} [DecidableEq X]
    {eq₀ eq₁ eq₂ : WordEq α X} {c₁ c₂ : X → ℕ}
    (hreach : (nielsenCounterAutomaton eq₀).Reach eq₂ c₂ eq₁ c₁) :
    ∀ ν₂ : X → List α, (∀ z, (ν₂ z).length = c₂ z) →
      ∃ σs : List (NielsenSubst α X),
        NielsenPath eq₁ σs eq₂ ∧ ∀ z, (composeSubstList σs ν₂ z).length = c₁ z := by
  induction hreach with
  | refl =>
    intro ν₂ hlen
    exact ⟨[], NielsenPath.nil _, hlen⟩
  | step _ hstep ih =>
    intro ν₂ hlen
    obtain ⟨σs, hpath, hlen'⟩ := ih ν₂ hlen
    rcases hstep with ⟨σ, hNstep, rfl⟩
    refine ⟨σ :: σs, NielsenPath.cons hNstep hpath, ?_⟩
    have hfun : (fun z ↦ (composeSubstList σs ν₂ z).length) = _ := funext hlen'
    intro z
    rw [composeSubstList_cons]
    have := congrFun (applyCounterOp_nielsenCounterOp σ (composeSubstList σs ν₂)) z
    rw [← this, hfun]

/-- Soundness and completeness of the Nielsen counter automaton (`main.tex:835-841`): over any
nonempty alphabet `α`, the counter valuations accepted by `nielsenCounterAutomaton eq` are
precisely the length vectors of all solutions of `eq`. -/
theorem nielsenCounterAutomaton_acceptedLengths_eq {α : Type u} {X : Type v}
    [DecidableEq X] [Nonempty α] (eq : WordEq α X) :
    (nielsenCounterAutomaton eq).acceptedLengths =
      { c : X → ℕ | ∃ ν : X → List α, eq.Satisfies ν ∧ ∀ x : X, (ν x).length = c x } := by
  ext c
  rw [CounterAutomaton.mem_acceptedLengths_iff]
  constructor
  · rintro ⟨q₀, hq₀, c₀, qf, hqf, hreach⟩
    change q₀ = ([], []) at hq₀
    change qf = eq at hqf
    subst hq₀ hqf
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let ν₀ : X → List α := fun z ↦ List.replicate (c₀ z) a₀
    have hν₀len : ∀ z, (ν₀ z).length = c₀ z := fun z ↦ List.length_replicate
    obtain ⟨σs, hpath, hclen⟩ := nielsenPath_of_counter_reach hreach ν₀ hν₀len
    exact ⟨composeSubstList σs ν₀,
      nielsenPath_sound hpath ((WordEq.satisfies_iff ([], []) _).mpr rfl), hclen⟩
  · rintro ⟨ν, hsat, hlen⟩
    obtain ⟨σs, ν₀, hpath, hcomp⟩ := nielsenPath_complete hsat
    refine ⟨([], []), rfl, fun z ↦ (ν₀ z).length, eq, rfl, ?_⟩
    have hreach := nielsenCounter_reach_of_path (eq₀ := eq) hpath ν₀
    have hce : (fun z ↦ (composeSubstList σs ν₀ z).length) = c := by
      funext z
      rw [hcomp, hlen z]
    rwa [hce] at hreach

/-! ### Appendix B worked example: `xy = ax` and Figure 2 (`main.tex:1348-1424`) -/

/-- The two string variables `x` and `y` in the Appendix B quadratic equation `xy = ax`. -/
inductive XYVar : Type where
  /-- String variable `x`. -/
  | x : XYVar
  /-- String variable `y`. -/
  | y : XYVar
  deriving DecidableEq

/-- The Appendix B quadratic word equation `xy = ax` (`main.tex:1364, 1417`). -/
def appendixBEq {α : Type u} (a : α) : WordEq α XYVar :=
  ([.inl .x, .inl .y], [.inr a, .inl .x])

/-- `xy = ax` is a quadratic word equation (`main.tex:1417`). -/
theorem appendixBEq_isQuadratic {α : Type u} (a : α) :
    IsQuadraticEq (appendixBEq a) := by
  rw [isQuadraticEq_iff]
  intro v
  cases v <;> simp [varOccEq, appendixBEq]

/-- The singleton system `[xy = ax]` is a quadratic word equation system. -/
theorem appendixBEq_system_isQuadratic {α : Type u} (a : α) :
    IsQuadraticSystem [appendixBEq a] :=
  (isQuadraticSystem_singleton_iff (appendixBEq a)).mpr (appendixBEq_isQuadratic a)

/-- Exact solution set of `xy = ax`: `x = a^k` for some `k : ℕ` and `y = [a]`. -/
theorem appendixBEq_solutions_iff {α : Type u} (a : α) (ν : XYVar → List α) :
    (appendixBEq a).Satisfies ν ↔
      (∃ k : ℕ, ν .x = List.replicate k a) ∧ ν .y = [a] := by
  rw [WordEq.satisfies_iff]
  simp only [appendixBEq, evalWordTerm_cons_var, evalWordTerm_cons_char, evalWordTerm_nil,
    List.append_nil]
  constructor
  · intro h
    suffices ∀ (xs : List α), xs ++ ν .y = a :: xs →
        (∃ k : ℕ, xs = List.replicate k a) ∧ ν .y = [a] from this (ν .x) h
    intro xs
    induction xs with
    | nil =>
      intro h0
      exact ⟨⟨0, rfl⟩, h0⟩
    | cons b xs ih =>
      intro h1
      simp only [List.cons_append, List.cons.injEq] at h1
      rcases h1 with ⟨rfl, htail⟩
      rcases ih htail with ⟨⟨k, rfl⟩, hy⟩
      exact ⟨⟨k + 1, rfl⟩, hy⟩
  · rintro ⟨⟨k, hx⟩, hy⟩
    rw [hx, hy]
    clear hx hy
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and]
      exact ih

/-- Concrete Figure 2a Nielsen path for `xy = ax` traversing the self-loop `x ↪ ax` `k` times
followed by `x ↪ ε`, `y ↪ ay`, `y ↪ ε` (`main.tex:1364-1372`). -/
theorem appendixBNielsenPath_exists {α : Type u} (a : α) (k : ℕ) :
    ∃ σs : List (NielsenSubst α XYVar),
      NielsenPath (appendixBEq a) σs ([], []) ∧
        composeSubstList σs (fun _ ↦ []) .x = List.replicate k a ∧
        composeSubstList σs (fun _ ↦ []) .y = [a] := by
  induction k with
  | zero =>
    have h1 : NielsenStep (appendixBEq a) (.elim .x) ([.inl .y], [.inr a]) :=
      NielsenStep.elimLeft XYVar.x [.inl XYVar.y] [.inr a, .inl XYVar.x]
    have h2 : NielsenStep ([.inl XYVar.y], [.inr a]) (.constShift .y a) ([.inl XYVar.y], []) :=
      NielsenStep.constLeft XYVar.y a [] []
    have h3 : NielsenStep (α := α) ([.inl XYVar.y], []) (.elim .y) ([], []) :=
      NielsenStep.elimLeft (α := α) XYVar.y [] []
    refine ⟨[.elim .x, .constShift .y a, .elim .y],
      NielsenPath.cons h1 (NielsenPath.cons h2 (NielsenPath.cons h3 (NielsenPath.nil ([], [])))),
      ?_, ?_⟩
    · rfl
    · rfl
  | succ k ih =>
    rcases ih with ⟨σs, hpath, hx, hy⟩
    have hloop : NielsenStep (appendixBEq a) (.constShift .x a) (appendixBEq a) :=
      NielsenStep.constLeft XYVar.x a [.inl XYVar.y] [.inl XYVar.x]
    refine ⟨.constShift .x a :: σs, NielsenPath.cons hloop hpath, ?_, ?_⟩
    · simp only [composeSubstList_cons, composeSubstVal, Function.update_self, hx,
        List.replicate_succ]
    · simp only [composeSubstList_cons, composeSubstVal,
        Function.update_of_ne (show XYVar.y ≠ XYVar.x by decide), hy]

/-- Concrete 4-state counter system from Figure 2b (`main.tex:1393-1402`):
state `0` is `s5` (initial), `1` is `s4`, `2` is `s2`, and `3` is `s0` (accepting), with edges
`0 —[y := 0]→ 1 —[y := y + 1]→ 2 —[x := 0]→ 3` and self-loop `3 —[x := x + 1]→ 3`. -/
def fig2CounterAutomaton : CounterAutomaton (Fin 4) XYVar where
  init := {0}
  accept := {3}
  Tr q₁ op q₂ :=
    (q₁ = 0 ∧ op = .setZero .y ∧ q₂ = 1) ∨
    (q₁ = 1 ∧ op = .addConst .y 1 ∧ q₂ = 2) ∨
    (q₁ = 2 ∧ op = .setZero .x ∧ q₂ = 3) ∨
    (q₁ = 3 ∧ op = .addConst .x 1 ∧ q₂ = 3)

private theorem fig2_stateReach_le {q₁ q₂ : Fin 4}
    (h : fig2CounterAutomaton.StateReach q₁ q₂) : q₁.val ≤ q₂.val := by
  induction h with
  | single hstep =>
    rcases hstep with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ <;> omega
  | trans _ _ ih₁ ih₂ => omega

/-- The Figure 2b counter system is flat (`main.tex:1421`). -/
theorem fig2CounterAutomaton_isFlat : fig2CounterAutomaton.IsFlat := by
  rw [CounterAutomaton.isFlat_iff]
  intro q₁ q₂ h₁₂ h₂₁
  exact Fin.ext (le_antisymm (fig2_stateReach_le h₁₂) (fig2_stateReach_le h₂₁))

/-- Verbatim Presburger length formula `φ(x, y)` from Appendix B (`main.tex:1422`). -/
def appendixBLengthFormula (x y : ℤ) : Prop :=
  ∃ y₀ y₁ x₀ x₁ : ℤ,
    y₀ = 0 ∧ y₁ = y₀ + 1 ∧ x₀ = 0 ∧
      (∃ k : ℤ, k ≥ 0 ∧ x₁ = x₀ + k) ∧ x₁ = x ∧ y₁ = y

/-- Equivalence stated in Appendix B (`main.tex:1422-1423`):
`φ(x, y)` is equivalent to `y = 1 ∧ x ≥ 0`. -/
theorem appendixBLengthFormula_iff (x y : ℤ) :
    appendixBLengthFormula x y ↔ y = 1 ∧ x ≥ 0 := by
  constructor
  · rintro ⟨y₀, y₁, x₀, x₁, rfl, rfl, rfl, ⟨k, hk, rfl⟩, rfl, rfl⟩
    omega
  · rintro ⟨rfl, hx⟩
    exact ⟨0, 1, 0, x, rfl, by omega, rfl, ⟨x, hx, by omega⟩, rfl, rfl⟩

private theorem fig2_reach_characterization {q : Fin 4} {c₀ c : XYVar → ℕ}
    (h : fig2CounterAutomaton.Reach 0 c₀ q c) :
    (q = 0 ∧ c = c₀) ∨
    (q = 1 ∧ c .y = 0) ∨
    (q = 2 ∧ c .y = 1) ∨
    (q = 3 ∧ c .y = 1) := by
  induction h with
  | refl => exact Or.inl ⟨rfl, rfl⟩
  | step _ hstep ih =>
    rcases hstep with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, by simp [applyCounterOp]⟩
    · rcases ih with ⟨h0, _⟩ | ⟨_, hy⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
      · exact absurd h0 (by decide)
      · right; right; left; exact ⟨rfl, by simp [applyCounterOp, hy]⟩
      · exact absurd h2 (by decide)
      · exact absurd h3 (by decide)
    · rcases ih with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, hy⟩ | ⟨h3, _⟩
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
      · right; right; right
        exact ⟨rfl, by simp [applyCounterOp, hy]⟩
      · exact absurd h3 (by decide)
    · rcases ih with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hy⟩
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · right; right; right
        exact ⟨rfl, by simp [applyCounterOp, hy]⟩

private theorem fig2_reach_s0_of_nat (c₀ : XYVar → ℕ) (k : ℕ) :
    fig2CounterAutomaton.Reach 0 c₀ 3 (fun v ↦ match v with | .x => k | .y => 1) := by
  induction k with
  | zero =>
    have r1 : fig2CounterAutomaton.Reach 0 c₀ 1 (applyCounterOp (.setZero .y) c₀) :=
      CounterAutomaton.Reach.step (CounterAutomaton.Reach.refl 0 c₀) (Or.inl ⟨rfl, rfl, rfl⟩)
    have r2 : fig2CounterAutomaton.Reach 0 c₀ 2
        (applyCounterOp (.addConst .y 1) (applyCounterOp (.setZero .y) c₀)) :=
      CounterAutomaton.Reach.step r1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    have r3 := CounterAutomaton.Reach.step r2 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    have heq :
        applyCounterOp (.setZero .x)
          (applyCounterOp (.addConst .y 1) (applyCounterOp (.setZero .y) c₀)) =
        (fun v ↦ match v with | XYVar.x => 0 | XYVar.y => 1) := by
      funext v
      cases v <;> simp [applyCounterOp]
    rwa [heq] at r3
  | succ k ih =>
    have rstep := CounterAutomaton.Reach.step ih (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    have heq :
        applyCounterOp (.addConst .x 1) (fun v ↦ match v with | XYVar.x => k | XYVar.y => 1) =
        (fun v ↦ match v with | XYVar.x => k + 1 | XYVar.y => 1) := by
      funext v
      cases v <;> simp [applyCounterOp]
    rwa [heq] at rstep

/-- Complete verification of Appendix B (`main.tex:1348-1424`): for any alphabet symbol `a : α`,
a length valuation `c : XYVar → ℕ` is accepted by the Figure 2b counter system iff it satisfies
the Appendix B length formula `φ(c x, c y)` iff it is the length vector of a solution of
`xy = ax`. -/
theorem appendixB_lengths_characterization {α : Type u} (a : α) (c : XYVar → ℕ) :
    (c ∈ fig2CounterAutomaton.acceptedLengths ↔
        appendixBLengthFormula (c .x) (c .y)) ∧
      (c ∈ fig2CounterAutomaton.acceptedLengths ↔
        ∃ ν : XYVar → List α, (appendixBEq a).Satisfies ν ∧ ∀ v : XYVar, (ν v).length = c v) := by
  have hfig2 : c ∈ fig2CounterAutomaton.acceptedLengths ↔ c .y = 1 := by
    rw [CounterAutomaton.mem_acceptedLengths_iff]
    constructor
    · rintro ⟨q₀, hq₀, c₀, qf, hqf, hreach⟩
      change q₀ = 0 at hq₀
      change qf = 3 at hqf
      subst hq₀ hqf
      rcases fig2_reach_characterization hreach with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, hy⟩
      · exact absurd h0 (by decide)
      · exact absurd h1 (by decide)
      · exact absurd h2 (by decide)
      · exact hy
    · intro hy
      refine ⟨0, rfl, fun _ ↦ 0, 3, rfl, ?_⟩
      have heq : (fun v ↦ match v with | XYVar.x => c .x | XYVar.y => 1) = c := by
        funext v
        cases v
        · rfl
        · exact hy.symm
      rw [← heq]
      exact fig2_reach_s0_of_nat (fun _ ↦ 0) (c .x)
  constructor
  · rw [hfig2, appendixBLengthFormula_iff]
    omega
  · rw [hfig2]
    constructor
    · intro hy
      refine ⟨fun v ↦ match v with | .x => List.replicate (c .x) a | .y => [a], ?_, ?_⟩
      · rw [appendixBEq_solutions_iff]
        exact ⟨⟨c .x, rfl⟩, rfl⟩
      · intro v
        cases v
        · simp
        · simp [hy]
    · rintro ⟨ν, hsat, hlen⟩
      rw [appendixBEq_solutions_iff] at hsat
      rw [← hlen .y, hsat.2]
      rfl

end Papers.arxiv_2310_08327
