module

public import Papers.arxiv_2310_05777.LogicalProperties

/-!
# Countermodels, Invalidities, and Moore Sentences for $\mathbf{LUT}$

This module formalizes the explicit countermodels, invalidity theorems, and Moore-sentence
self-refutation results of Section 3 of Jie Fan, *Unknown Truths
and Unknowable Truths* (`arXiv:2310.05777v1`), together with the Proposition 10 atomic-variable
counterexample and repaired satisfiable Moore-sentence statements:

- Failure of negative introspection (Proposition 9):
  $\nvDash \neg U_i \varphi \to U_i \neg U_i \varphi$ and
  $\nvDash \neg \bullet_i \varphi \to \bullet_i \neg \bullet_i \varphi$ (using the 1-state
  reflexive model `unitModel`).
- Self-refutation of Moore sentences (Proposition 10 and atomic-variable analysis):
  - For unknown truths: $\vDash [\bullet_i p]\neg \bullet_i p$ and
    $\nvDash [\bullet_i p]\bullet_i p$.
  - For atomic unknowable truths: $\vDash \neg U_i p$, $\vDash [U_i p]\neg U_i p$, and the
    vacuous validity $\vDash [U_i p]U_i p$ refuting the second clause $\nvDash [U_i p]U_i p$
    when $p \in \mathbf{P}$ is atomic.
  - Repaired satisfiable unknowable-truth Moore sentence:
    $\vDash [U_i \bullet_i p]\neg U_i \bullet_i p$ and
    $\nvDash [U_i \bullet_i p]U_i \bullet_i p$.
- Failure of conjunction splitting for $U_i$ (Proposition 11):
  $\nvDash U_i(\varphi \land \psi) \to (U_i \varphi \lor U_i \psi)$ via the 3-state countermodel
  `threeStateModel` with $\varphi = \neg \textit{K}_i p$ and $\psi = \neg \textit{K}_i q$.
- Non-converse interactions via the 2-state countermodel `twoStateModel` (Propositions 12 & 14,
  and non-vacuity of unknowable truths for Proposition 16):
  $\nvDash \bullet_i \varphi \to U_i \varphi$, $\nvDash U_i \bullet_i \varphi \to U_i \varphi$,
  and $\exists \varphi, \nvDash \neg U_i \varphi$.
- Nontrivial intended-domain frame-property witnesses for Remark 8 (`twoStateModel` is reflexive,
  transitive, and Euclidean; `threeStateModel` is reflexive and transitive but not Euclidean).

## Main declarations

- `Papers.arxiv_2310_05777.Formula.unitModel`,
  `Papers.arxiv_2310_05777.Formula.not_valid_neg_unknowable_top_imp`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_neg_unknowable_imp`,
  `Papers.arxiv_2310_05777.Formula.not_valid_neg_unknown_top_imp`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_neg_unknown_imp`: failure of negative
  introspection.
- `Papers.arxiv_2310_05777.Formula.valid_neg_unknowable_var`,
  `Papers.arxiv_2310_05777.Formula.valid_announce_unknowable_var_neg`,
  `Papers.arxiv_2310_05777.Formula.valid_announce_unknowable_var_self`,
  `Papers.arxiv_2310_05777.Formula.valid_announce_unknown_var_neg`,
  `Papers.arxiv_2310_05777.Formula.not_valid_announce_unknown_var_self`,
  `Papers.arxiv_2310_05777.Formula.valid_announce_unknowable_unknown_var_neg`,
  `Papers.arxiv_2310_05777.Formula.not_valid_announce_unknowable_unknown_var_self`: Moore
  sentence self-refutation, atomic-variable refutation, and repaired statements.
- `Papers.arxiv_2310_05777.Formula.ThreeState`,
  `Papers.arxiv_2310_05777.Formula.threeStateModel`,
  `Papers.arxiv_2310_05777.Formula.not_valid_unknowable_and_imp_or`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_unknowable_and_imp_or`: 3-state
  countermodel refuting conjunction splitting for $U_i$.
- `Papers.arxiv_2310_05777.Formula.twoStateModel`,
  `Papers.arxiv_2310_05777.Formula.not_valid_unknown_var_imp_unknowable_var`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_unknown_imp_unknowable`,
  `Papers.arxiv_2310_05777.Formula.not_valid_unknowable_unknown_var_imp_unknowable_var`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_unknowable_unknown_imp_unknowable`,
  `Papers.arxiv_2310_05777.Formula.exists_not_valid_neg_unknowable`: 2-state countermodel and
  non-converse interaction results.

## Source correspondence

- `Unknown_Truths_and_Unknowable_Truths.tex`
  (Section 3, *Logical properties*, lines 269–534):
  - Table of Similarities invalidities & Moore-sentence row (lines 292, 296).
  - Proposition 9 (lines 406–412), Proposition 10 (lines 421–428), Proposition 11 (lines 431–451).
  - Proposition 12 second part (lines 456–471), Proposition 14 (lines 492–494), and
    Proposition 16 witness (lines 522–524).

## Formalization Notes

- In Proposition 10 (lines 421–424 of `arXiv:2310.05777v1`), the first clause
  $\vDash [U_i p]\neg U_i p$ holds for every atomic variable $p \in \mathbf{P}$, whereas the
  deduced second clause $\nvDash [U_i p]U_i p$ fails for atomic $p \in \mathbf{P}$ because $U_i p$
  is unsatisfiable ($\vDash \neg U_i p$, `Formula.valid_neg_unknowable_var`), making $[U_i p]U_i p$
  vacuously valid ($\vDash [U_i p]U_i p$, `Formula.valid_announce_unknowable_var_self`). Both
  clauses hold as intended for the satisfiable Moore sentences $\bullet_i p$ and $U_i \bullet_i p$.
  See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_05777

universe u v w

namespace Formula

variable {S : Type w} {P : Type u} {I : Type v}

/-! ### Failure of Negative Introspection (1-State Model) -/

/-- Single-state reflexive model on `ULift.{max u v} Unit`. -/
@[nolint defsWithUnderscore]
def unitModel (P : Type u) (I : Type v) : Model (ULift.{max u v} Unit) P I where
  states := Set.univ
  rel _ := Set.univ
  val _ := Set.univ

/-- `unitModel` is reflexive. -/
theorem isReflexive_unitModel : (unitModel P I).IsReflexive :=
  fun _ _ _ ↦ trivial

/-- Failure of negative introspection for unknowable truths at $\top$:
$\nvDash \neg U_i \top \to U_i \neg U_i \top$. -/
theorem not_valid_neg_unknowable_top_imp [Inhabited P] (i : I) :
    ¬ ((((top : Formula P I).unknowable i).neg).imp
        ((((top : Formula P I).unknowable i).neg).unknowable i)).Valid := by
  intro hval
  have hnegU : (((top : Formula P I).unknowable i).neg).Valid :=
    (valid_top (P := P) (I := I)).neg_unknowable i
  have hnegUnegU : (((((top : Formula P I).unknowable i).neg).unknowable i).neg).Valid :=
    hnegU.neg_unknowable i
  let M := unitModel P I
  let s : ULift.{max u v} Unit := ULift.up ()
  have hs : s ∈ M.states := trivial
  have h₁ : M.Satisfies s (((top : Formula P I).unknowable i).neg) :=
    hnegU.satisfies M isReflexive_unitModel hs
  have h₂ : M.Satisfies s ((((top : Formula P I).unknowable i).neg).unknowable i) :=
    hval.imp_satisfies M isReflexive_unitModel hs h₁
  exact (Model.satisfies_neg.mp (hnegUnegU.satisfies M isReflexive_unitModel hs)) h₂

/-- Not all non-unknowable-truths are themselves unknowable truths:
$\exists \varphi, \nvDash \neg U_i \varphi \to U_i \neg U_i \varphi$. -/
theorem exists_not_valid_neg_unknowable_imp [Inhabited P] (i : I) :
    ∃ φ : Formula P I, ¬ (((φ.unknowable i).neg).imp (((φ.unknowable i).neg).unknowable i)).Valid :=
  ⟨top, not_valid_neg_unknowable_top_imp i⟩

/-- Failure of negative introspection for unknown truths at $\top$:
$\nvDash \neg \bullet_i \top \to \bullet_i \neg \bullet_i \top$. -/
theorem not_valid_neg_unknown_top_imp [Inhabited P] (i : I) :
    ¬ ((((top : Formula P I).unknown i).neg).imp
        ((((top : Formula P I).unknown i).neg).unknown i)).Valid := by
  intro hval
  have hnegB : (((top : Formula P I).unknown i).neg).Valid :=
    (valid_top (P := P) (I := I)).neg_unknown i
  have hnegBnegB : (((((top : Formula P I).unknown i).neg).unknown i).neg).Valid :=
    hnegB.neg_unknown i
  let M := unitModel P I
  let s : ULift.{max u v} Unit := ULift.up ()
  have hs : s ∈ M.states := trivial
  have h₁ : M.Satisfies s (((top : Formula P I).unknown i).neg) :=
    hnegB.satisfies M isReflexive_unitModel hs
  have h₂ : M.Satisfies s ((((top : Formula P I).unknown i).neg).unknown i) :=
    hval.imp_satisfies M isReflexive_unitModel hs h₁
  exact (Model.satisfies_neg.mp (hnegBnegB.satisfies M isReflexive_unitModel hs)) h₂

/-- Not all non-unknown-truths are themselves unknown truths:
$\exists \varphi, \nvDash \neg \bullet_i \varphi \to \bullet_i \neg \bullet_i \varphi$. -/
theorem exists_not_valid_neg_unknown_imp [Inhabited P] (i : I) :
    ∃ φ : Formula P I, ¬ (((φ.unknown i).neg).imp (((φ.unknown i).neg).unknown i)).Valid :=
  ⟨top, not_valid_neg_unknown_top_imp i⟩

/-! ### Atomic Knowability and Moore Sentences -/

/-- After announcing an atomic variable $p$, every agent knows $p$ in the restricted model
($\mathcal{M}|_p, s \vDash \textit{K}_i p$). -/
theorem satisfies_restrict_var_know (M : Model S P I) (s : S) (i : I) (p : P) :
    (M.restrict (.var p)).Satisfies s (.know i (.var p)) := by
  rw [Model.satisfies_know]
  intro t ht _
  exact ht.2

/-- Every atomic propositional variable $p \in \mathbf{P}$ is knowable (by announcing
$p \in \mathbf{EL}$), so $U_i p$ is never satisfied at any state of any model
($\mathcal{M}, s \nvDash U_i p$). -/
theorem not_satisfies_unknowable_var (M : Model S P I) (s : S) (i : I) (p : P) :
    ¬ M.Satisfies s ((var p).unknowable i) := by
  intro hU
  rcases Model.satisfies_unknowable.mp hU with ⟨hp, hall⟩
  have hp_ann := hall (.var p) (isEL_var p)
  rw [Model.satisfies_announce, Model.satisfies_neg] at hp_ann
  exact hp_ann hp (satisfies_restrict_var_know M s i p)

/-- For every atomic propositional variable $p \in \mathbf{P}$, $\vDash \neg U_i p$. -/
theorem valid_neg_unknowable_var (i : I) (p : P) :
    (((var p : Formula P I).unknowable i).neg).Valid := by
  rw [valid_neg_iff]
  intro S M _ s _
  exact not_satisfies_unknowable_var M s i p

/-- Self-refutation of the atomic unknowable-truth sentence:
$\vDash [U_i p]\neg U_i p$. -/
theorem valid_announce_unknowable_var_neg (i : I) (p : P) :
    (announce ((var p : Formula P I).unknowable i)
      (((var p : Formula P I).unknowable i).neg)).Valid := by
  rw [valid_iff_forall_models]
  intro S M _ s _
  rw [Model.satisfies_announce, Model.satisfies_neg]
  intro _
  exact not_satisfies_unknowable_var (M.restrict ((var p).unknowable i)) s i p

/-- Counterexample showing that for any atomic propositional variable $p \in \mathbf{P}$, because
$U_i p$ is unsatisfiable (`not_satisfies_unknowable_var`), the announcement formula $[U_i p]U_i p$
is vacuously valid ($\vDash [U_i p]U_i p$). -/
theorem valid_announce_unknowable_var_self (i : I) (p : P) :
    (announce ((var p : Formula P I).unknowable i)
      ((var p : Formula P I).unknowable i)).Valid := by
  rw [valid_iff_forall_models]
  intro S M _ s _
  rw [Model.satisfies_announce]
  intro hU
  exact False.elim (not_satisfies_unknowable_var M s i p hU)

/-- Self-refutation of the epistemic Moore sentence $\bullet_i p$:
$\vDash [\bullet_i p]\neg \bullet_i p$. -/
theorem valid_announce_unknown_var_neg (i : I) (p : P) :
    (announce ((var p : Formula P I).unknown i)
      (((var p : Formula P I).unknown i).neg)).Valid := by
  rw [valid_iff_forall_models]
  intro S M _ s _
  rw [Model.satisfies_announce, Model.satisfies_neg]
  intro _ hunk
  rcases Model.satisfies_unknown.mp hunk with ⟨_, t, ht, _, hnotp⟩
  exact hnotp (Model.satisfies_unknown.mp ht.2).1

/-- General self-refutation criterion: for any formula $\psi$ satisfying $\vDash [\psi]\neg \psi$,
we have $\nvDash [\psi]\psi$ if and only if $\psi$ is satisfiable. -/
theorem not_valid_announce_self_iff_satisfiable {ψ : Formula P I}
    (hneg : (announce ψ ψ.neg).Valid) :
    ¬ (announce ψ ψ).Valid ↔ ψ.Satisfiable := by
  rw [not_valid_iff_satisfiable_neg, satisfiable_iff, satisfiable_iff]
  constructor
  · rintro ⟨S, M, hM, s, hs, hnot⟩
    rw [Model.satisfies_neg, Model.satisfies_announce] at hnot
    push Not at hnot
    exact ⟨S, M, hM, s, hs, hnot.1⟩
  · rintro ⟨S, M, hM, s, hs, hψ⟩
    refine ⟨S, M, hM, s, hs, ?_⟩
    rw [Model.satisfies_neg, Model.satisfies_announce]
    push Not
    exact ⟨hψ, Model.satisfies_announce.mp (hneg.satisfies M hM hs) hψ⟩

/-! ### Three-State Countermodel for Conjunction Splitting of $U_i$ -/

/-- The three states $t, s, u$ of the countermodel refuting conjunction splitting for $U_i$. -/
inductive ThreeState : Type
  /-- Left endpoint $t$ satisfying $p, \neg q$ with only a self-loop. -/
  | t : ThreeState
  /-- Center state $s$ satisfying $p, q$ and accessing $t, s, u$. -/
  | s : ThreeState
  /-- Right endpoint $u$ satisfying $\neg p, q$ with only a self-loop. -/
  | u : ThreeState
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqThreeState

/-- Accessibility relation of the 3-state countermodel lifted to `ULift.{w} ThreeState`. -/
@[nolint defsWithUnderscore]
def threeStateRel : SetRel (ULift.{w} ThreeState) (ULift.{w} ThreeState) :=
  {pair | match pair.1.down, pair.2.down with
    | .t, .t => True
    | .s, _ => True
    | .u, .u => True
    | _, _ => False}

/-- The 3-state countermodel $\mathcal{M}$ for two propositional variables $p, q \in \mathbf{P}$. -/
@[expose, nolint defsWithUnderscore]
def threeStateModel (I : Type v) (p q : P) :
    Model (ULift.{max u v} ThreeState) P I where
  states := Set.univ
  rel _ := threeStateRel.{max u v}
  val r := {w | (r = p ∧ (w.down = .t ∨ w.down = .s)) ∨ (r = q ∧ (w.down = .s ∨ w.down = .u))}

@[simp] theorem threeStateModel_states (p q : P) :
    (threeStateModel I p q).states = Set.univ := rfl

@[simp] theorem threeStateModel_rel (p q : P) (i : I) :
    (threeStateModel I p q).rel i = threeStateRel.{max u v} := rfl

/-- The 3-state countermodel `threeStateModel` is reflexive. -/
theorem isReflexive_threeStateModel (p q : P) : (threeStateModel I p q).IsReflexive := by
  intro _ w _
  rcases w with ⟨_ | _ | _⟩ <;> trivial

/-- The 3-state countermodel `threeStateModel` is transitive. -/
theorem isTransitive_threeStateModel (p q : P) : (threeStateModel I p q).IsTransitive := by
  intro _ w₁ _ w₂ _ w₃ _ h₁₂ h₂₃
  rcases w₁ with ⟨_ | _ | _⟩ <;> rcases w₂ with ⟨_ | _ | _⟩ <;> rcases w₃ with ⟨_ | _ | _⟩ <;>
    trivial

/-- When `I` is nonempty, `threeStateModel` is not Euclidean (witnessing that reflexivity and
transitivity do not entail Euclidicity). -/
theorem not_isEuclidean_threeStateModel [Nonempty I] (p q : P) :
    ¬ (threeStateModel I p q).IsEuclidean := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro hEucl
  exact hEucl i (ULift.up .s) trivial (ULift.up .t) trivial (ULift.up .u) trivial trivial trivial

private lemma threeStateModel_satisfies_var_p (I : Type v) {p q : P} (hpq : p ≠ q)
    (w : ULift.{max u v} ThreeState) :
    (threeStateModel I p q).Satisfies w (.var p) ↔ (w.down = .t ∨ w.down = .s) := by
  simp only [Model.satisfies_var, threeStateModel, Set.mem_ofPred_eq, true_and, hpq, false_and,
    or_false]

private lemma threeStateModel_satisfies_var_q (I : Type v) {p q : P} (hpq : p ≠ q)
    (w : ULift.{max u v} ThreeState) :
    (threeStateModel I p q).Satisfies w (.var q) ↔ (w.down = .s ∨ w.down = .u) := by
  simp only [Model.satisfies_var, threeStateModel, Set.mem_ofPred_eq, hpq.symm, false_and,
    true_and, false_or]

private lemma threeStateModel_restrict_t_know_p {p q : P} (hpq : p ≠ q) (i : I)
    (U : Set (ULift.{max u v} ThreeState)) :
    ((threeStateModel I p q).restrictStates U).Satisfies (ULift.up .t) (.know i (.var p)) := by
  rw [Model.satisfies_know]
  rintro ⟨w⟩ _ hrel
  cases w with
  | t =>
    change ((threeStateModel I p q).Satisfies (ULift.up .t) (.var p))
    rw [threeStateModel_satisfies_var_p I hpq]
    exact Or.inl rfl
  | s => exact False.elim hrel
  | u => exact False.elim hrel

private lemma threeStateModel_restrict_u_know_q {p q : P} (hpq : p ≠ q) (i : I)
    (U : Set (ULift.{max u v} ThreeState)) :
    ((threeStateModel I p q).restrictStates U).Satisfies (ULift.up .u) (.know i (.var q)) := by
  rw [Model.satisfies_know]
  rintro ⟨w⟩ _ hrel
  cases w with
  | t => exact False.elim hrel
  | s => exact False.elim hrel
  | u =>
    change ((threeStateModel I p q).Satisfies (ULift.up .u) (.var q))
    rw [threeStateModel_satisfies_var_q I hpq]
    exact Or.inr rfl

/-- In `threeStateModel`, at state $s$,
$\mathcal{M}, s \vDash U_i(\neg \textit{K}_i p \land \neg \textit{K}_i q)$. -/
theorem threeStateModel_satisfies_unknowable_and {p q : P} (hpq : p ≠ q) (i : I) :
    (threeStateModel I p q).Satisfies (ULift.up .s)
      ((((know i (var p)).neg).and ((know i (var q)).neg)).unknowable i) := by
  rw [Model.satisfies_unknowable]
  refine ⟨?_, fun ψ _ ↦ ?_⟩
  · rw [Model.satisfies_and, Model.satisfies_neg, Model.satisfies_neg,
      Model.satisfies_know, Model.satisfies_know]
    push Not
    refine ⟨⟨ULift.up .u, trivial, trivial, ?_⟩, ⟨ULift.up .t, trivial, trivial, ?_⟩⟩
    · rw [threeStateModel_satisfies_var_p I hpq]; rintro (h | h) <;> cases h
    · rw [threeStateModel_satisfies_var_q I hpq]; rintro (h | h) <;> cases h
  · rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know]
    intro hsψ hK
    by_cases ht : (ULift.up ThreeState.t) ∈ ((threeStateModel I p q).restrict ψ).states
    · have ht_and := hK (ULift.up .t) ht trivial
      have ht_notKp := (Model.satisfies_and.mp ht_and).1
      exact (Model.satisfies_neg.mp ht_notKp) (threeStateModel_restrict_t_know_p hpq i _)
    · by_cases hu : (ULift.up ThreeState.u) ∈ ((threeStateModel I p q).restrict ψ).states
      · have hu_and := hK (ULift.up .u) hu trivial
        have hu_notKq := (Model.satisfies_and.mp hu_and).2
        exact (Model.satisfies_neg.mp hu_notKq) (threeStateModel_restrict_u_know_q hpq i _)
      · have hs_mem : (ULift.up ThreeState.s) ∈ ((threeStateModel I p q).restrict ψ).states :=
          ⟨trivial, hsψ⟩
        have hs_and := hK (ULift.up .s) hs_mem trivial
        have hs_notKp := (Model.satisfies_and.mp hs_and).1
        apply Model.satisfies_neg.mp hs_notKp
        rw [Model.satisfies_know]
        rintro ⟨w⟩ hw _
        cases w with
        | t => exact False.elim (ht hw)
        | u => exact False.elim (hu hw)
        | s =>
          change (threeStateModel I p q).Satisfies (ULift.up .s) (.var p)
          rw [threeStateModel_satisfies_var_p I hpq]
          exact Or.inr rfl

/-- In `threeStateModel`, at state $s$, $\mathcal{M}, s \nvDash U_i \neg \textit{K}_i p$
(witnessed by announcing $q \in \mathbf{EL}$). -/
theorem threeStateModel_not_satisfies_unknowable_left {p q : P} (hpq : p ≠ q) (i : I) :
    ¬ (threeStateModel I p q).Satisfies (ULift.up .s) (((know i (var p)).neg).unknowable i) := by
  intro hU
  have hq_ann := (Model.satisfies_unknowable.mp hU).2 (.var q) (isEL_var q)
  rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know] at hq_ann
  have hsq : (threeStateModel I p q).Satisfies (ULift.up .s) (.var q) :=
    (threeStateModel_satisfies_var_q I hpq (ULift.up .s)).mpr (Or.inl rfl)
  apply hq_ann hsq
  rintro ⟨w⟩ hw _
  rw [Model.satisfies_neg, Model.satisfies_know]
  push Not
  have hu_mem : (ULift.up ThreeState.u) ∈ ((threeStateModel I p q).restrict (.var q)).states :=
    ⟨trivial, (threeStateModel_satisfies_var_q I hpq (ULift.up .u)).mpr (Or.inr rfl)⟩
  have hwu : (ULift.up w, ULift.up ThreeState.u) ∈
      ((threeStateModel I p q).restrict (.var q)).rel i := by
    cases w with
    | t =>
      have htw := (threeStateModel_satisfies_var_q I hpq (ULift.up .t)).mp hw.2
      rcases htw with h | h <;> cases h
    | s => trivial
    | u => trivial
  refine ⟨ULift.up .u, hu_mem, hwu, ?_⟩
  change ¬ (threeStateModel I p q).Satisfies (ULift.up .u) (.var p)
  rw [threeStateModel_satisfies_var_p I hpq]
  rintro (h | h) <;> cases h

/-- In `threeStateModel`, at state $s$, $\mathcal{M}, s \nvDash U_i \neg \textit{K}_i q$
(witnessed by announcing $p \in \mathbf{EL}$). -/
theorem threeStateModel_not_satisfies_unknowable_right {p q : P} (hpq : p ≠ q) (i : I) :
    ¬ (threeStateModel I p q).Satisfies (ULift.up .s) (((know i (var q)).neg).unknowable i) := by
  intro hU
  have hp_ann := (Model.satisfies_unknowable.mp hU).2 (.var p) (isEL_var p)
  rw [Model.satisfies_announce, Model.satisfies_neg, Model.satisfies_know] at hp_ann
  have hsp : (threeStateModel I p q).Satisfies (ULift.up .s) (.var p) :=
    (threeStateModel_satisfies_var_p I hpq (ULift.up .s)).mpr (Or.inr rfl)
  apply hp_ann hsp
  rintro ⟨w⟩ hw _
  rw [Model.satisfies_neg, Model.satisfies_know]
  push Not
  have ht_mem : (ULift.up ThreeState.t) ∈ ((threeStateModel I p q).restrict (.var p)).states :=
    ⟨trivial, (threeStateModel_satisfies_var_p I hpq (ULift.up .t)).mpr (Or.inl rfl)⟩
  have hwt : (ULift.up w, ULift.up ThreeState.t) ∈
      ((threeStateModel I p q).restrict (.var p)).rel i := by
    cases w with
    | t => trivial
    | s => trivial
    | u =>
      have huw := (threeStateModel_satisfies_var_p I hpq (ULift.up .u)).mp hw.2
      rcases huw with h | h <;> cases h
  refine ⟨ULift.up .t, ht_mem, hwt, ?_⟩
  change ¬ (threeStateModel I p q).Satisfies (ULift.up .t) (.var q)
  rw [threeStateModel_satisfies_var_q I hpq]
  rintro (h | h) <;> cases h

/-- For any two distinct propositional variables $p \ne q \in \mathbf{P}$, taking
$\varphi = \neg \textit{K}_i p$ and $\psi = \neg \textit{K}_i q$ yields
$\nvDash U_i(\varphi \land \psi) \to (U_i \varphi \lor U_i \psi)$. -/
theorem not_valid_unknowable_and_imp_or {p q : P} (hpq : p ≠ q) (i : I) :
    ¬ (((((know i (var p)).neg).and ((know i (var q)).neg)).unknowable i).imp
        ((((know i (var p)).neg).unknowable i).or
          (((know i (var q)).neg).unknowable i))).Valid := by
  intro hval
  have hs : (ULift.up ThreeState.s) ∈ (threeStateModel I p q).states := trivial
  have h := hval.imp_satisfies (threeStateModel I p q) (isReflexive_threeStateModel p q) hs
    (threeStateModel_satisfies_unknowable_and hpq i)
  rcases Model.satisfies_or.mp h with h₁ | h₂
  · exact threeStateModel_not_satisfies_unknowable_left hpq i h₁
  · exact threeStateModel_not_satisfies_unknowable_right hpq i h₂

/-- Existential refutation of conjunction splitting for $U_i$ over any nontrivial variable type
`P`: there exist $\varphi, \psi \in \mathbf{LUT}$ such that
$\nvDash U_i(\varphi \land \psi) \to (U_i \varphi \lor U_i \psi)$. -/
theorem exists_not_valid_unknowable_and_imp_or [Nontrivial P] (i : I) :
    ∃ φ ψ : Formula P I,
      ¬ (((φ.and ψ).unknowable i).imp ((φ.unknowable i).or (ψ.unknowable i))).Valid := by
  obtain ⟨p, q, hpq⟩ := exists_pair_ne P
  exact ⟨(know i (var p)).neg, (know i (var q)).neg, not_valid_unknowable_and_imp_or hpq i⟩

/-! ### Two-State Countermodel, Non-Converse Interactions, and Repaired Moore Sentence -/

/-- The two-state reflexive countermodel $\mathcal{M}$ lifted to `ULift.{max u v} Bool`, where
$s = \mathrm{true}$ satisfies $p$ and accesses $t = \mathrm{false}$ satisfying $\neg p$. -/
@[nolint defsWithUnderscore]
def twoStateModel (I : Type v) (p : P) : Model (ULift.{max u v} Bool) P I where
  states := Set.univ
  rel _ := Set.univ
  val q := {w | q = p ∧ w.down = true}

/-- `twoStateModel` is reflexive. -/
theorem isReflexive_twoStateModel (p : P) : (twoStateModel I p).IsReflexive :=
  fun _ _ _ ↦ trivial

/-- `twoStateModel` is transitive (nontrivial 2-state witness for transitive frame laws). -/
theorem isTransitive_twoStateModel (p : P) : (twoStateModel I p).IsTransitive :=
  fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- `twoStateModel` is Euclidean (nontrivial 2-state witness for Euclidean frame laws). -/
theorem isEuclidean_twoStateModel (p : P) : (twoStateModel I p).IsEuclidean :=
  fun _ _ _ _ _ _ _ _ _ ↦ trivial

/-- In `twoStateModel I p`, state $s = \mathrm{true}$ satisfies $\bullet_i p$. -/
theorem twoStateModel_satisfies_unknown_var (i : I) (p : P) :
    (twoStateModel I p).Satisfies (ULift.up true) ((var p).unknown i) := by
  rw [Model.satisfies_unknown]
  refine ⟨⟨rfl, rfl⟩, ULift.up false, trivial, trivial, ?_⟩
  rw [Model.satisfies_var]
  rintro ⟨_, h⟩
  cases h

/-- The unknown-truth formula $\bullet_i p$ is satisfiable. -/
theorem satisfiable_unknown_var (i : I) (p : P) :
    ((var p : Formula P I).unknown i).Satisfiable :=
  ⟨ULift.{max u v} Bool, twoStateModel I p, isReflexive_twoStateModel p,
    ULift.up true, trivial, twoStateModel_satisfies_unknown_var i p⟩

/-- Unsuccessfulness of the epistemic Moore sentence $\bullet_i p$:
$\nvDash [\bullet_i p]\bullet_i p$. -/
theorem not_valid_announce_unknown_var_self (i : I) (p : P) :
    ¬ (announce ((var p : Formula P I).unknown i) ((var p : Formula P I).unknown i)).Valid :=
  (not_valid_announce_self_iff_satisfiable (valid_announce_unknown_var_neg i p)).mpr
    (satisfiable_unknown_var i p)

/-- Not every unknown truth is an unknowable truth: $\nvDash \bullet_i p \to U_i p$. -/
theorem not_valid_unknown_var_imp_unknowable_var (i : I) (p : P) :
    ¬ (((var p : Formula P I).unknown i).imp ((var p : Formula P I).unknowable i)).Valid := by
  intro hval
  have hs : (ULift.up true) ∈ (twoStateModel I p).states := trivial
  have hU := hval.imp_satisfies (twoStateModel I p) (isReflexive_twoStateModel p) hs
    (twoStateModel_satisfies_unknown_var i p)
  exact not_satisfies_unknowable_var (twoStateModel I p) (ULift.up true) i p hU

/-- Existential form of the separation between unknown truths and unknowable truths:
$\exists \varphi, \nvDash \bullet_i \varphi \to U_i \varphi$. -/
theorem exists_not_valid_unknown_imp_unknowable [Nonempty P] (i : I) :
    ∃ φ : Formula P I, ¬ ((φ.unknown i).imp (φ.unknowable i)).Valid := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨var p, not_valid_unknown_var_imp_unknowable_var i p⟩

/-- In `twoStateModel I p`, state $s = \mathrm{true}$ satisfies $U_i \bullet_i p$. -/
theorem twoStateModel_satisfies_unknowable_unknown_var (i : I) (p : P) :
    (twoStateModel I p).Satisfies (ULift.up true) (((var p).unknown i).unknowable i) :=
  (valid_unknown_imp_unknowable_unknown i (var p)).imp_satisfies
    (twoStateModel I p) (isReflexive_twoStateModel p) (s := ULift.up true) trivial
    (twoStateModel_satisfies_unknown_var i p)

/-- The unknowable-truth formula $U_i \bullet_i p$ is satisfiable. -/
theorem satisfiable_unknowable_unknown_var (i : I) (p : P) :
    (((var p : Formula P I).unknown i).unknowable i).Satisfiable :=
  ⟨ULift.{max u v} Bool, twoStateModel I p, isReflexive_twoStateModel p,
    ULift.up true, trivial, twoStateModel_satisfies_unknowable_unknown_var i p⟩

/-- Self-refutation of the satisfiable unknowable-truth Moore sentence $U_i \bullet_i p$:
$\vDash [U_i \bullet_i p]\neg U_i \bullet_i p$. -/
theorem valid_announce_unknowable_unknown_var_neg (i : I) (p : P) :
    (announce (((var p : Formula P I).unknown i).unknowable i)
      ((((var p : Formula P I).unknown i).unknowable i).neg)).Valid := by
  rw [valid_iff_forall_models]
  intro S M _ s _
  rw [Model.satisfies_announce, Model.satisfies_neg]
  intro _ hU_restr
  have hunk_restr :
      (M.restrict (((var p).unknown i).unknowable i)).Satisfies s ((var p).unknown i) :=
    (Model.satisfies_unknowable.mp hU_restr).1
  rcases Model.satisfies_unknown.mp hunk_restr with ⟨_, t, ht, _, hnotp⟩
  have ht_unk : M.Satisfies t ((var p).unknown i) :=
    (Model.satisfies_unknowable.mp ht.2).1
  exact hnotp (Model.satisfies_unknown.mp ht_unk).1

/-- Unsuccessfulness of the satisfiable unknowable-truth Moore sentence $U_i \bullet_i p$:
$\nvDash [U_i \bullet_i p]U_i \bullet_i p$. -/
theorem not_valid_announce_unknowable_unknown_var_self (i : I) (p : P) :
    ¬ (announce (((var p : Formula P I).unknown i).unknowable i)
        (((var p : Formula P I).unknown i).unknowable i)).Valid :=
  (not_valid_announce_self_iff_satisfiable
    (valid_announce_unknowable_unknown_var_neg i p)).mpr
    (satisfiable_unknowable_unknown_var i p)

/-- Failure of the converse implication $U_i \bullet_i \varphi \to U_i \varphi$ at $\varphi = p$:
$\nvDash U_i \bullet_i p \to U_i p$. -/
theorem not_valid_unknowable_unknown_var_imp_unknowable_var (i : I) (p : P) :
    ¬ ((((var p : Formula P I).unknown i).unknowable i).imp
        ((var p : Formula P I).unknowable i)).Valid := by
  intro hval
  have hs : (ULift.up true) ∈ (twoStateModel I p).states := trivial
  have hU := hval.imp_satisfies (twoStateModel I p) (isReflexive_twoStateModel p) hs
    (twoStateModel_satisfies_unknowable_unknown_var i p)
  exact not_satisfies_unknowable_var (twoStateModel I p) (ULift.up true) i p hU

/-- Existential failure of $U_i \bullet_i \varphi \to U_i \varphi$:
$\exists \varphi, \nvDash U_i \bullet_i \varphi \to U_i \varphi$. -/
theorem exists_not_valid_unknowable_unknown_imp_unknowable [Nonempty P] (i : I) :
    ∃ φ : Formula P I, ¬ (((φ.unknown i).unknowable i).imp (φ.unknowable i)).Valid := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact ⟨var p, not_valid_unknowable_unknown_var_imp_unknowable_var i p⟩

/-- Existence of unknowable truths: when `P` is nonempty, there exists a formula
$\varphi \in \mathbf{LUT}$ such that $\nvDash \neg U_i \varphi$. -/
theorem exists_not_valid_neg_unknowable [Nonempty P] (i : I) :
    ∃ φ : Formula P I, ¬ ((φ.unknowable i).neg).Valid := by
  obtain ⟨p⟩ := ‹Nonempty P›
  refine ⟨(var p).unknown i, ?_⟩
  rw [not_valid_neg_iff_satisfiable]
  exact satisfiable_unknowable_unknown_var i p

end Formula

end Papers.arxiv_2310_05777
