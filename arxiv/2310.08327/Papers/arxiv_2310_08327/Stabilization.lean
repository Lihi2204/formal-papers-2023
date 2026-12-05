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

public import Cslib.Computability.Automata.Acceptors.Acceptor
public import Cslib.Computability.Automata.NA.Basic
public import Cslib.Computability.Languages.RegularLanguage
public import Cslib.Foundations.Semantics.LTS.Simulation
public import Mathlib.Computability.Language
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Word Equations, Stabilization Condition, and Simulation-Based NFA Reduction

Formalizes the automata-based word-equation framework of Section 3 (`main.tex:781-825`) from
`arXiv:2310.08327`:

## Main definitions

* `Papers.arxiv_2310_08327.WordSym`, `WordTerm`, `WordEq`, `WordEqSystem`: word equations over
  an alphabet `α` and string variable set `X`.
* `Papers.arxiv_2310_08327.AutomataAssignment`: finite-state `Cslib` NFA assignment mapping
  each string variable to a regular language (`main.tex:792-794`).
* `Papers.arxiv_2310_08327.evalTermLang`, `IsStable`: concatenated term languages and the
  stabilization condition (`main.tex:795-797`).
* `Papers.arxiv_2310_08327.RefinesSoundly`: sound NFA refinement relation across iterations.
* `Papers.arxiv_2310_08327.IsAcceptingSimulation`, `quotientNFA`: forward accepting
  simulation on `Cslib` NFAs and simulation-quotient reduction (`main.tex:817-819`).

## Main results

* `evalTermLang_isRegular`, `evalTermLang_nfa_exists`: every word term under an NFA assignment
  denotes a regular language accepted by a finite-state `Cslib` NFA.
* `refinesSoundly_preserves_solutions`, `refinesSoundly_trans`, `unsat_of_empty_refinement`:
  soundness of iterative NFA refinement and emptiness-based unsatisfiability detection.
* `solution_length_satisfies_constraints`, `stable_eq_lengthImage_eq`: soundness of length
  abstraction extracted at stability (`main.tex:798`).
* `quotientNFA_language_eq`, `quotientNFA_card_le`: simulation-equivalence quotienting of an
  NFA preserves the accepted language without increasing the number of states (`main.tex:817-819`).
-/

public section

namespace Papers.arxiv_2310_08327

open Cslib.Automata Cslib.Automata.Acceptor Cslib.LTS
open scoped Computability Language

universe u v

/-! ### Word equations and word valuations -/

/-- A symbol occurring in a word equation: either a string variable `Sum.inl x` or an alphabet
character `Sum.inr a`. -/
abbrev WordSym (α : Type u) (X : Type v) : Type (max u v) := X ⊕ α

/-- A concatenation term in a word equation, represented as a list of variables and characters. -/
abbrev WordTerm (α : Type u) (X : Type v) : Type (max u v) := List (WordSym α X)

/-- A word equation `lhs = rhs` between two concatenation terms. -/
abbrev WordEq (α : Type u) (X : Type v) : Type (max u v) := WordTerm α X × WordTerm α X

/-- A finite system (conjunction) of word equations. -/
abbrev WordEqSystem (α : Type u) (X : Type v) : Type (max u v) := List (WordEq α X)

section WordEquations

variable {α : Type u} {X : Type v}

/-- Evaluate a `WordTerm` under a string variable assignment `ν : X → List α`. -/
def evalWordTerm (ν : X → List α) : WordTerm α X → List α
  | [] => []
  | .inl x :: t => ν x ++ evalWordTerm ν t
  | .inr a :: t => a :: evalWordTerm ν t

/-- Total length of a `WordTerm` given lengths `len : X → ℕ` of all string variables. -/
def wordTermLength (len : X → ℕ) : WordTerm α X → ℕ
  | [] => 0
  | .inl x :: t => len x + wordTermLength len t
  | .inr _ :: t => 1 + wordTermLength len t

@[simp]
theorem evalWordTerm_nil (ν : X → List α) : evalWordTerm ν [] = [] := by rfl

@[simp]
theorem evalWordTerm_cons_var (ν : X → List α) (x : X) (t : WordTerm α X) :
    evalWordTerm ν (.inl x :: t) = ν x ++ evalWordTerm ν t := by rfl

@[simp]
theorem evalWordTerm_cons_char (ν : X → List α) (a : α) (t : WordTerm α X) :
    evalWordTerm ν (.inr a :: t) = a :: evalWordTerm ν t := by rfl

/-- Evaluation of word terms distributes over concatenation. -/
@[simp]
theorem evalWordTerm_append (ν : X → List α) (t₁ t₂ : WordTerm α X) :
    evalWordTerm ν (t₁ ++ t₂) = evalWordTerm ν t₁ ++ evalWordTerm ν t₂ := by
  induction t₁ with
  | nil => simp
  | cons s t₁ ih =>
    cases s with
    | inl x => simp [ih, List.append_assoc]
    | inr a => simp [ih]

@[simp]
theorem wordTermLength_nil (len : X → ℕ) : wordTermLength (α := α) len [] = 0 := by rfl

@[simp]
theorem wordTermLength_cons_var (len : X → ℕ) (x : X) (t : WordTerm α X) :
    wordTermLength len (.inl x :: t) = len x + wordTermLength len t := by rfl

@[simp]
theorem wordTermLength_cons_char (len : X → ℕ) (a : α) (t : WordTerm α X) :
    wordTermLength len (.inr a :: t) = 1 + wordTermLength len t := by rfl

/-- Term length distributes over concatenation. -/
@[simp]
theorem wordTermLength_append (len : X → ℕ) (t₁ t₂ : WordTerm α X) :
    wordTermLength len (t₁ ++ t₂) = wordTermLength len t₁ + wordTermLength len t₂ := by
  induction t₁ with
  | nil => simp
  | cons s t₁ ih =>
    cases s with
    | inl x => simp [ih, Nat.add_assoc]
    | inr a => simp [ih, Nat.add_assoc]

/-- The length of an evaluated word term equals `wordTermLength` applied to the variable lengths. -/
theorem evalWordTerm_length (ν : X → List α) (t : WordTerm α X) :
    (evalWordTerm ν t).length = wordTermLength (fun x ↦ (ν x).length) t := by
  induction t with
  | nil => simp
  | cons s t ih =>
    cases s with
    | inl x => simp [List.length_append, ih]
    | inr a => simp [ih, Nat.add_comm]

/-- A valuation `ν` satisfies a word equation `eq` when both sides evaluate to the same word. -/
def WordEq.Satisfies (eq : WordEq α X) (ν : X → List α) : Prop :=
  evalWordTerm ν eq.1 = evalWordTerm ν eq.2

/-- Characterization of `WordEq.Satisfies`. -/
theorem WordEq.satisfies_iff (eq : WordEq α X) (ν : X → List α) :
    eq.Satisfies ν ↔ evalWordTerm ν eq.1 = evalWordTerm ν eq.2 := by rfl

/-- A valuation `ν` satisfies a system `E` of word equations when it satisfies every equation
in `E`. -/
def WordEqSystem.Satisfies (E : WordEqSystem α X) (ν : X → List α) : Prop :=
  ∀ eq ∈ E, eq.Satisfies ν

/-- Characterization of `WordEqSystem.Satisfies`. -/
theorem WordEqSystem.satisfies_iff (E : WordEqSystem α X) (ν : X → List α) :
    E.Satisfies ν ↔ ∀ eq ∈ E, eq.Satisfies ν := by rfl

/-- Satisfiability of a single word equation. -/
def WordEq.Satisfiable (eq : WordEq α X) : Prop :=
  ∃ ν : X → List α, eq.Satisfies ν

/-- Characterization of `WordEq.Satisfiable`. -/
theorem WordEq.satisfiable_iff (eq : WordEq α X) :
    eq.Satisfiable ↔ ∃ ν : X → List α, eq.Satisfies ν := by rfl

end WordEquations

/-! ### Finite-state NFA assignments and the stabilization condition (`main.tex:792-798`) -/

/-- A finite-state `Cslib` NFA assignment mapping each string variable `x : X` to an NFA
representing its current regular constraint (`main.tex:792-794`). -/
@[ext]
structure AutomataAssignment (α : Type) (X : Type v) (Q : X → Type) where
  /-- The NFA associated with each string variable `x`. -/
  nfa : ∀ x : X, NA.FinAcc (Q x) α
  /-- Finiteness of each variable's NFA state space. -/
  finiteState : ∀ x : X, Finite (Q x)

namespace AutomataAssignment

variable {α : Type} {X : Type v} {Q : X → Type}

/-- The regular language assigned to variable `x` by `Aut`. -/
def lang (Aut : AutomataAssignment α X Q) (x : X) : Language α :=
  language (Aut.nfa x)

/-- Equality between `Aut.lang x` and the accepted language of `Aut.nfa x`. -/
theorem lang_eq_language (Aut : AutomataAssignment α X Q) (x : X) :
    Aut.lang x = language (Aut.nfa x) := by rfl

/-- Every variable language in an `AutomataAssignment` is regular. -/
theorem lang_isRegular (Aut : AutomataAssignment α X Q) (x : X) :
    (Aut.lang x).IsRegular :=
  Cslib.Language.IsRegular.iff_nfa.mpr ⟨Q x, Aut.finiteState x, Aut.nfa x, rfl⟩

/-- A string valuation `ν` satisfies an NFA assignment `Aut` when `ν x ∈ L(Aut(x))` for every
variable `x`. -/
def Satisfies (Aut : AutomataAssignment α X Q) (ν : X → List α) : Prop :=
  ∀ x : X, ν x ∈ Aut.lang x

/-- Characterization of `AutomataAssignment.Satisfies`. -/
theorem satisfies_iff (Aut : AutomataAssignment α X Q) (ν : X → List α) :
    Aut.Satisfies ν ↔ ∀ x : X, ν x ∈ Aut.lang x := by rfl

end AutomataAssignment

section Stabilization

variable {α : Type} {X : Type v} {Q Q' Q'' : X → Type}

/-- Language of a concatenation term `t` obtained by concatenating the NFA languages of its
variables and singleton languages of its string literals (`main.tex:795-797`). -/
def evalTermLang (Aut : AutomataAssignment α X Q) : WordTerm α X → Language α
  | [] => 1
  | .inl x :: t => Aut.lang x * evalTermLang Aut t
  | .inr a :: t => {[a]} * evalTermLang Aut t

@[simp]
theorem evalTermLang_nil (Aut : AutomataAssignment α X Q) :
    evalTermLang Aut [] = 1 := by rfl

@[simp]
theorem evalTermLang_cons_var (Aut : AutomataAssignment α X Q) (x : X) (t : WordTerm α X) :
    evalTermLang Aut (.inl x :: t) = Aut.lang x * evalTermLang Aut t := by rfl

@[simp]
theorem evalTermLang_cons_char (Aut : AutomataAssignment α X Q) (a : α) (t : WordTerm α X) :
    evalTermLang Aut (.inr a :: t) = {[a]} * evalTermLang Aut t := by rfl

/-- Term language evaluation preserves concatenation. -/
@[simp]
theorem evalTermLang_append (Aut : AutomataAssignment α X Q) (t₁ t₂ : WordTerm α X) :
    evalTermLang Aut (t₁ ++ t₂) = evalTermLang Aut t₁ * evalTermLang Aut t₂ := by
  induction t₁ with
  | nil => simp
  | cons s t₁ ih =>
    cases s with
    | inl x => simp [ih, mul_assoc]
    | inr a => simp [ih, mul_assoc]

/-- The concatenated language of every word term under an `AutomataAssignment` is regular. -/
theorem evalTermLang_isRegular (Aut : AutomataAssignment α X Q) (t : WordTerm α X) :
    (evalTermLang Aut t).IsRegular := by
  induction t with
  | nil => exact Cslib.Language.IsRegular.one
  | cons s t ih =>
    cases s with
    | inl x => exact Cslib.Language.IsRegular.mul (Aut.lang_isRegular x) ih
    | inr a => exact Cslib.Language.IsRegular.mul (Cslib.Language.IsRegular.char a) ih

/-- Every word term's concatenated language under `Aut` is accepted by some finite-state `Cslib`
NFA (`main.tex:796-797`). -/
theorem evalTermLang_nfa_exists (Aut : AutomataAssignment α X Q) (t : WordTerm α X) :
    ∃ (State : Type) (_ : Finite State) (na : NA.FinAcc State α),
      language na = evalTermLang Aut t :=
  Cslib.Language.IsRegular.iff_nfa.mp (evalTermLang_isRegular Aut t)

/-- Any valuation `ν` satisfying `Aut` evaluates every word term `t` inside `evalTermLang Aut t`. -/
theorem evalWordTerm_mem_evalTermLang {Aut : AutomataAssignment α X Q} {ν : X → List α}
    (hν : Aut.Satisfies ν) (t : WordTerm α X) :
    evalWordTerm ν t ∈ evalTermLang Aut t := by
  rw [AutomataAssignment.satisfies_iff] at hν
  induction t with
  | nil =>
    simp only [evalWordTerm_nil, evalTermLang_nil]
    rfl
  | cons s t ih =>
    cases s with
    | inl x =>
      exact ⟨ν x, hν x, evalWordTerm ν t, ih, rfl⟩
    | inr a =>
      exact ⟨[a], rfl, evalWordTerm ν t, ih, rfl⟩

/-- The stability condition (`main.tex:795-797`): for every word equation in `E`, the language of
the left-hand side equals the language of the right-hand side. -/
def IsStable (E : WordEqSystem α X) (Aut : AutomataAssignment α X Q) : Prop :=
  ∀ eq ∈ E, evalTermLang Aut eq.1 = evalTermLang Aut eq.2

/-- Characterization of `IsStable`. -/
theorem isStable_iff (E : WordEqSystem α X) (Aut : AutomataAssignment α X Q) :
    IsStable E Aut ↔ ∀ eq ∈ E, evalTermLang Aut eq.1 = evalTermLang Aut eq.2 := by rfl

/-- Sound refinement (`Aut'` refines `Aut` with respect to `E`): each variable's language shrinks
without losing any solution of `(E, Aut)` (`main.tex:793-794`). -/
def RefinesSoundly (E : WordEqSystem α X)
    (Aut' : AutomataAssignment α X Q') (Aut : AutomataAssignment α X Q) : Prop :=
  (∀ x : X, Aut'.lang x ≤ Aut.lang x) ∧
    ∀ ν : X → List α, E.Satisfies ν → Aut.Satisfies ν → Aut'.Satisfies ν

/-- Characterization of `RefinesSoundly`. -/
theorem refinesSoundly_iff (E : WordEqSystem α X)
    (Aut' : AutomataAssignment α X Q') (Aut : AutomataAssignment α X Q) :
    RefinesSoundly E Aut' Aut ↔
      (∀ x : X, Aut'.lang x ≤ Aut.lang x) ∧
        ∀ ν : X → List α, E.Satisfies ν → Aut.Satisfies ν → Aut'.Satisfies ν := by rfl

/-- Sound NFA refinement preserves the exact set of solutions of `(E, Aut)`. -/
theorem refinesSoundly_preserves_solutions {E : WordEqSystem α X}
    {Aut' : AutomataAssignment α X Q'} {Aut : AutomataAssignment α X Q}
    (href : RefinesSoundly E Aut' Aut) (ν : X → List α) :
    (E.Satisfies ν ∧ Aut'.Satisfies ν) ↔ (E.Satisfies ν ∧ Aut.Satisfies ν) := by
  rw [refinesSoundly_iff] at href
  constructor
  · rintro ⟨hE, hAut'⟩
    refine ⟨hE, ?_⟩
    rw [AutomataAssignment.satisfies_iff] at hAut' ⊢
    intro x
    exact href.1 x (hAut' x)
  · rintro ⟨hE, hAut⟩
    exact ⟨hE, href.2 ν hE hAut⟩

/-- Sound refinement is transitive across multi-step stabilization iterations. -/
theorem refinesSoundly_trans {E : WordEqSystem α X}
    {Aut₂ : AutomataAssignment α X Q''}
    {Aut₁ : AutomataAssignment α X Q'}
    {Aut₀ : AutomataAssignment α X Q}
    (h₂₁ : RefinesSoundly E Aut₂ Aut₁) (h₁₀ : RefinesSoundly E Aut₁ Aut₀) :
    RefinesSoundly E Aut₂ Aut₀ := by
  rw [refinesSoundly_iff] at h₂₁ h₁₀ ⊢
  refine ⟨fun x ↦ le_trans (h₂₁.1 x) (h₁₀.1 x), ?_⟩
  intro ν hE hAut₀
  exact h₂₁.2 ν hE (h₁₀.2 ν hE hAut₀)

/-- If a sound refinement makes some variable's NFA language empty, the original system `(E, Aut)`
is unsatisfiable. -/
theorem unsat_of_empty_refinement {E : WordEqSystem α X}
    {Aut' : AutomataAssignment α X Q'} {Aut : AutomataAssignment α X Q}
    (href : RefinesSoundly E Aut' Aut) {x : X} (hempty : Aut'.lang x = 0) :
    ¬∃ ν : X → List α, E.Satisfies ν ∧ Aut.Satisfies ν := by
  rintro ⟨ν, hE, hAut⟩
  have hAut' : Aut'.Satisfies ν := ((refinesSoundly_preserves_solutions href ν).mpr ⟨hE, hAut⟩).2
  rw [AutomataAssignment.satisfies_iff] at hAut'
  have hx := hAut' x
  rw [hempty] at hx
  exact Set.notMem_empty _ hx

/-- Length image `{ w.length | w ∈ L }` of a language `L` (`main.tex:798`). -/
def lengthImage (L : Language α) : Set ℕ :=
  List.length '' (L : Set (List α))

/-- Soundness of length constraint extraction (`main.tex:798`): every solution `ν` of `(E, Aut)`
has variable lengths in the NFA length images and satisfies the corresponding length equations. -/
theorem solution_length_satisfies_constraints {E : WordEqSystem α X}
    {Aut : AutomataAssignment α X Q} {ν : X → List α}
    (hE : E.Satisfies ν) (hAut : Aut.Satisfies ν) :
    (∀ x : X, (ν x).length ∈ lengthImage (Aut.lang x)) ∧
      ∀ eq ∈ E,
        wordTermLength (fun x ↦ (ν x).length) eq.1 =
          wordTermLength (fun x ↦ (ν x).length) eq.2 := by
  rw [AutomataAssignment.satisfies_iff] at hAut
  rw [WordEqSystem.satisfies_iff] at hE
  refine ⟨fun x ↦ ⟨ν x, hAut x, rfl⟩, ?_⟩
  intro eq heq
  have hsat := hE eq heq
  rw [WordEq.satisfies_iff] at hsat
  rw [← evalWordTerm_length ν eq.1, ← evalWordTerm_length ν eq.2, hsat]

/-- Under stability, the left- and right-hand sides of every equation have identical length
images (`main.tex:795-798`). -/
theorem stable_eq_lengthImage_eq {E : WordEqSystem α X}
    {Aut : AutomataAssignment α X Q} (hstab : IsStable E Aut)
    {eq : WordEq α X} (heq : eq ∈ E) :
    lengthImage (evalTermLang Aut eq.1) = lengthImage (evalTermLang Aut eq.2) := by
  rw [isStable_iff] at hstab
  rw [hstab eq heq]

end Stabilization

/-! ### Simulation-based NFA reduction (`main.tex:817-819`) -/

section SimulationReduction

variable {Q α : Type*}

/-- An accepting forward simulation on a `Cslib` NFA `M`: a `Cslib.LTS.IsSimulation` on `M.toLTS`
that additionally preserves accepting states (`main.tex:817-819`). -/
def IsAcceptingSimulation (M : NA.FinAcc Q α) (R : Q → Q → Prop) : Prop :=
  IsSimulation M.toLTS M.toLTS R ∧ ∀ ⦃q₁ q₂ : Q⦄, R q₁ q₂ → q₁ ∈ M.accept → q₂ ∈ M.accept

/-- Characterization of `IsAcceptingSimulation`. -/
theorem isAcceptingSimulation_iff (M : NA.FinAcc Q α) (R : Q → Q → Prop) :
    IsAcceptingSimulation M R ↔
      IsSimulation M.toLTS M.toLTS R ∧
        ∀ ⦃q₁ q₂ : Q⦄, R q₁ q₂ → q₁ ∈ M.accept → q₂ ∈ M.accept := by rfl

/-- Quotient NFA `M / s` obtained by collapsing `s`-equivalent states into a single state
(`main.tex:817-819`). -/
def quotientNFA (M : NA.FinAcc Q α) (s : Setoid Q) : NA.FinAcc (Quotient s) α where
  Tr c₁ a c₂ := ∃ q₁ q₂ : Q, Quotient.mk s q₁ = c₁ ∧ Quotient.mk s q₂ = c₂ ∧ M.Tr q₁ a q₂
  start := { c | ∃ q ∈ M.start, Quotient.mk s q = c }
  accept := { c | ∃ q ∈ M.accept, Quotient.mk s q = c }

private theorem mtr_quotient_of_mtr (M : NA.FinAcc Q α) (s : Setoid Q) :
    ∀ {w : List α} {q₁ q₂ : Q},
      M.MTr q₁ w q₂ → (quotientNFA M s).MTr (Quotient.mk s q₁) w (Quotient.mk s q₂)
  | [], _, _, h => by
    obtain rfl := h.nil_eq
    exact MTr.refl
  | a :: w, q₁, q₂, h => by
    cases h with
    | stepL htr hrest =>
      exact MTr.stepL ⟨q₁, _, rfl, rfl, htr⟩ (mtr_quotient_of_mtr M s hrest)

private theorem mtr_lift_of_acceptingSimulation {M : NA.FinAcc Q α} {s : Setoid Q}
    (hsim : IsAcceptingSimulation M s.r) :
    ∀ {w : List α} {c₁ c₂ : Quotient s},
      (quotientNFA M s).MTr c₁ w c₂ →
      ∀ q₁ : Q, Quotient.mk s q₁ = c₁ →
      ∃ q₂ : Q, Quotient.mk s q₂ = c₂ ∧ M.MTr q₁ w q₂
  | [], c₁, c₂, h, q₁, hq₁ => by
    obtain rfl := h.nil_eq
    exact ⟨q₁, hq₁, MTr.refl⟩
  | a :: w, c₁, c₂, h, q₁, hq₁ => by
    cases h with
    | stepL htr hrest =>
      rcases htr with ⟨p₁, p_mid, hp₁, hp_mid, hMtr⟩
      have hrel : s.r p₁ q₁ := Quotient.exact (hp₁.trans hq₁.symm)
      rw [isAcceptingSimulation_iff] at hsim
      obtain ⟨q_mid, hMtr', hrel_mid⟩ := hsim.1 hrel a p_mid hMtr
      have hq_mid : Quotient.mk s q_mid = _ := (Quotient.sound (s.symm hrel_mid)).trans hp_mid
      obtain ⟨q₂, hq₂, hrest'⟩ := mtr_lift_of_acceptingSimulation hsim hrest q_mid hq_mid
      exact ⟨q₂, hq₂, MTr.stepL hMtr' hrest'⟩

/-- Soundness of simulation-based NFA reduction (`main.tex:817-819`): quotienting an NFA by an
equivalence relation that is an accepting forward simulation preserves the accepted language
exactly. -/
theorem quotientNFA_language_eq {M : NA.FinAcc Q α} {s : Setoid Q}
    (hsim : IsAcceptingSimulation M s.r) :
    language (quotientNFA M s) = language M := by
  ext w
  constructor
  · rintro ⟨c₁, ⟨q₁, hq₁_start, rfl⟩, c₂, ⟨p₂, hp₂_acc, rfl⟩, hmtr⟩
    obtain ⟨q₂, hq₂_eq, hMmtr⟩ := mtr_lift_of_acceptingSimulation hsim hmtr q₁ rfl
    have hrel : s.r p₂ q₂ := Quotient.exact hq₂_eq.symm
    rw [isAcceptingSimulation_iff] at hsim
    exact ⟨q₁, hq₁_start, q₂, hsim.2 hrel hp₂_acc, hMmtr⟩
  · rintro ⟨q₁, hq₁_start, q₂, hq₂_acc, hMmtr⟩
    exact ⟨Quotient.mk s q₁, ⟨q₁, hq₁_start, rfl⟩,
      Quotient.mk s q₂, ⟨q₂, hq₂_acc, rfl⟩,
      mtr_quotient_of_mtr M s hMmtr⟩

/-- Quotienting a finite-state NFA never increases the number of states (`main.tex:817-819`). -/
theorem quotientNFA_card_le [Finite Q] (s : Setoid Q) :
    Nat.card (Quotient s) ≤ Nat.card Q :=
  Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective

end SimulationReduction

end Papers.arxiv_2310_08327
