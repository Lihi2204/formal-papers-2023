module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin E. Bidlingmaier, "An Evaluation
   Algorithm for Datalog with Equality", arXiv:2302.05792, https://arxiv.org/abs/2302.05792.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2302_05792.PHL

/-!
# Recursive Flattening of Partial Horn Logic to RHL

Formalizes the flattening translation from Section 1 of Martin E. Bidlingmaier, *An Evaluation
Algorithm for Datalog with Equality* (`arXiv:2302.05792`, `main.tex:152-164`): recursive
flattening of composite PHL terms, atoms, formulas, sequents, and theories to RHL, exact
semantic equivalence of flattening, and the theorem that every epic PHL theory flattens to a
strong RHL theory.

## Main definitions

* `Papers.arxiv_2302_05792.FlatState`, `flattenTerm`, `flattenAtom`, `flattenFormula`:
  recursive flattening of composite PHL terms and formulas.
* `Papers.arxiv_2302_05792.flattenPHLSequent`, `flattenPHLTheory`: flattening of PHL sequents
  and theories to RHL (`main.tex:152-156`).

## Main results

* `phlStructure_satisfies_sequent_iff_flattened`, `phlStructure_satisfies_iff_flattened`: a
  partial structure satisfies a PHL theory if and only if its relational graph encoding satisfies
  the flattened RHL theory (`main.tex:152-156`).
* `flattenPHLTheory_isStrong_of_epic`: the lowered RHL theory of any epic PHL theory is strong
  (`main.tex:158-160`).
-/

public section

namespace Papers.arxiv_2302_05792

universe u v w

/-! ### Recursive Flattening of PHL Terms and Formulas to RHL (`main.tex:152-160`) -/

/-- State accumulated while flattening composite PHL terms over a base variable context `α`:
fresh variables are prepended to `freshTerms`, so lifting existing indices is simply `Fin.succ`
with definitional sort preservation. -/
structure FlatState (sig : PHLSignature.{u, v}) {α : Type*} (baseSort : α → sig.Sorts) where
  /-- List of composite PHL subterms assigned fresh variables. -/
  freshTerms : List (Σ s : sig.Sorts, PHLTerm sig baseSort s)
  /-- Flattened RHL atoms over `α ⊕ Fin freshTerms.length`. -/
  atoms : List (RHLAtom sig.toRHLSignature
    (Sum.elim baseSort (fun j : Fin freshTerms.length ↦ freshTerms[j].1)))

namespace FlatState

/-- Empty flattening state with no fresh variables and no atoms. -/
abbrev empty {sig : PHLSignature.{u, v}} {α : Type*} (baseSort : α → sig.Sorts) :
    FlatState sig baseSort where
  freshTerms := []
  atoms := []

/-- Sort of an extended variable in a flattening state. -/
abbrev extSort {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) : α ⊕ Fin st.freshTerms.length → sig.Sorts :=
  Sum.elim baseSort (fun j : Fin st.freshTerms.length ↦ st.freshTerms[j].1)

/-- Prepend a single fresh composite subterm to a flattening state, shifting existing fresh
variable indices by `Fin.succ`. -/
abbrev consTerm {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) (newTerm : Σ s : sig.Sorts, PHLTerm sig baseSort s) :
    FlatState sig baseSort where
  freshTerms := newTerm :: st.freshTerms
  atoms := st.atoms.map (RHLAtom.mapVars (Sum.map id Fin.succ) (fun x ↦ by cases x <;> rfl))

/-- Add a single RHL atom to a flattening state. -/
abbrev addAtom {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort)
    (a : RHLAtom sig.toRHLSignature st.extSort) : FlatState sig baseSort where
  freshTerms := st.freshTerms
  atoms := a :: st.atoms

end FlatState

/-- Result of flattening a PHL term `t : PHLTerm sig baseSort s`: carries the updated state,
a term-preserving embedding of previous fresh indices, and the variable representing `t`. -/
structure FlatTermResult (sig : PHLSignature.{u, v}) {α : Type*} (baseSort : α → sig.Sorts)
    (st : FlatState sig baseSort) (s : sig.Sorts) where
  /-- Resulting flattening state. -/
  state : FlatState sig baseSort
  /-- Embedding of previous fresh-variable indices into `state`. -/
  embed : Fin st.freshTerms.length → Fin state.freshTerms.length
  /-- Every previously allocated fresh variable keeps its exact subterm. -/
  hembed : ∀ j, state.freshTerms[embed j] = st.freshTerms[j]
  /-- Variable representing the flattened term. -/
  var : α ⊕ Fin state.freshTerms.length
  /-- Sort agreement of `var` with `s`. -/
  hsort : state.extSort var = s

/-- Result of sequentially flattening `k` argument terms of sorts `dom[0], ..., dom[k-1]`. -/
structure FlatArgsResult (sig : PHLSignature.{u, v}) {α : Type*} (baseSort : α → sig.Sorts)
    (st : FlatState sig baseSort) (dom : List sig.Sorts) (k : ℕ) (hk : k ≤ dom.length) where
  /-- Resulting flattening state. -/
  state : FlatState sig baseSort
  /-- Embedding of previous fresh-variable indices into `state`. -/
  embed : Fin st.freshTerms.length → Fin state.freshTerms.length
  /-- Every previously allocated fresh variable keeps its exact subterm. -/
  hembed : ∀ j, state.freshTerms[embed j] = st.freshTerms[j]
  /-- Variables representing the `k` flattened arguments. -/
  vars : Fin k → α ⊕ Fin state.freshTerms.length
  /-- Sort agreement of each argument variable with `dom`. -/
  hvars : ∀ i : Fin k, state.extSort (vars i) = dom[i.1]'(by omega)

/-- Sequentially flatten `k` argument terms using a step function `step`. -/
def flattenFinArgs {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) (dom : List sig.Sorts)
    (step : ∀ (i : Fin dom.length) (cur : FlatState sig baseSort),
      FlatTermResult sig baseSort cur dom[i]) :
    (k : ℕ) → (hk : k ≤ dom.length) → FlatArgsResult sig baseSort st dom k hk
  | 0, _ =>
      { state := st
        embed := id
        hembed := fun _ ↦ rfl
        vars := Fin.elim0
        hvars := fun i ↦ Fin.elim0 i }
  | k + 1, hk =>
      let r₁ := flattenFinArgs st dom step k (by omega)
      let r₂ := step ⟨k, hk⟩ r₁.state
      { state := r₂.state
        embed := fun j ↦ r₂.embed (r₁.embed j)
        hembed := fun j ↦ (r₂.hembed (r₁.embed j)).trans (r₁.hembed j)
        vars := fun i ↦
          if hi : i.1 < k then
            Sum.map id r₂.embed (r₁.vars ⟨i.1, hi⟩)
          else
            r₂.var
        hvars := fun i ↦ by
          by_cases hi : i.1 < k
          · simp only [hi, ↓reduceDIte]
            have hsort : r₂.state.extSort (Sum.map id r₂.embed (r₁.vars ⟨i.1, hi⟩)) =
                r₁.state.extSort (r₁.vars ⟨i.1, hi⟩) := by
              cases r₁.vars ⟨i.1, hi⟩ with
              | inl _ => rfl
              | inr j => exact congrArg Sigma.fst (r₂.hembed j)
            exact hsort.trans (r₁.hvars ⟨i.1, hi⟩)
          · simp only [hi, ↓reduceDIte, r₂.hsort]
            have hik : k = i.1 := Nat.le_antisymm (Nat.not_lt.mp hi) (Nat.lt_succ_iff.mp i.2)
            simp only [Fin.getElem_fin, hik] }

/-- Recursively flatten a composite PHL term into fresh variables and graph relation atoms
(`main.tex:152-156`). -/
def flattenTerm {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) :
    {s : sig.Sorts} → PHLTerm sig baseSort s → FlatTermResult sig baseSort st s
  | _, .var v =>
      { state := st
        embed := id
        hembed := fun _ ↦ rfl
        var := .inl v
        hsort := rfl }
  | _, .app f args =>
      let rArgs := flattenFinArgs st (sig.funcDom f)
        (fun i cur ↦ flattenTerm cur (args i)) (sig.funcDom f).length (Nat.le_refl _)
      let st₁ := rArgs.state.consTerm ⟨sig.funcCod f, .app f args⟩
      let graphAtom : RHLAtom sig.toRHLSignature st₁.extSort :=
        .rel (.inr f)
          (fun i ↦
            if h : i.1 < (sig.funcDom f).length then
              Sum.map id Fin.succ (rArgs.vars ⟨i.1, h⟩)
            else .inr 0)
          (fun i ↦ by
            by_cases h : i.1 < (sig.funcDom f).length
            · simp only [h, ↓reduceDIte]
              have hsort : st₁.extSort (Sum.map id Fin.succ (rArgs.vars ⟨i.1, h⟩)) =
                  rArgs.state.extSort (rArgs.vars ⟨i.1, h⟩) := by
                cases rArgs.vars ⟨i.1, h⟩ <;> rfl
              exact hsort.trans ((rArgs.hvars ⟨i.1, h⟩).trans (funcArity_getElem_left sig f h).symm)
            · have hi : i.1 = (sig.funcDom f).length := by
                have hlt := i.2
                simp only [List.length_append, List.length_singleton] at hlt
                omega
              simp only [h, ↓reduceDIte]
              exact (funcArity_getElem_last sig f hi).symm)
      { state := st₁.addAtom graphAtom
        embed := fun j ↦ Fin.succ (rArgs.embed j)
        hembed := fun j ↦ rArgs.hembed j
        var := .inr 0
        hsort := rfl }

/-- Flatten a single PHL atom into a `FlatState`. -/
def flattenAtom {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) : PHLAtom sig baseSort → FlatState sig baseSort
  | .defined _ t => (flattenTerm st t).state
  | .eq _ t₁ t₂ =>
      let r₁ := flattenTerm st t₁
      let r₂ := flattenTerm r₁.state t₂
      let v₁ := Sum.map id r₂.embed r₁.var
      have hv₁ : r₂.state.extSort v₁ = r₂.state.extSort r₂.var := by
        have h1 : r₂.state.extSort v₁ = r₁.state.extSort r₁.var := by
          dsimp only [v₁]
          cases r₁.var with
          | inl _ => rfl
          | inr j => exact congrArg Sigma.fst (r₂.hembed j)
        exact h1.trans (r₁.hsort.trans r₂.hsort.symm)
      r₂.state.addAtom (.eq v₁ r₂.var hv₁)
  | .pred p args =>
      let rArgs := flattenFinArgs st (sig.predArity p)
        (fun i cur ↦ flattenTerm cur (args i)) (sig.predArity p).length (Nat.le_refl _)
      rArgs.state.addAtom (.rel (.inl p) rArgs.vars rArgs.hvars)

/-- Flatten a list of PHL atoms into a `FlatState`. -/
def flattenFormula {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (φ : List (PHLAtom sig baseSort)) : FlatState sig baseSort :=
  φ.foldl flattenAtom (FlatState.empty baseSort)

/-- Helper combining a base assignment and a fresh-term assignment over `ts`. -/
private abbrev assignExt {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (baseSort v))
    {ts : List (Σ s : sig.Sorts, PHLTerm sig baseSort s)}
    (τ : ∀ j : Fin ts.length, P.carrier ts[j].1) :
    ∀ x : α ⊕ Fin ts.length, P.carrier (Sum.elim baseSort (fun j : Fin ts.length ↦ ts[j].1) x)
  | .inl v => ρ v
  | .inr j => τ j

/-- Semantic invariant of a flattening state relative to a list of PHL atoms `φ`. -/
private def FlatStateValid {sig : PHLSignature.{u, v}} {α : Type*} {baseSort : α → sig.Sorts}
    (st : FlatState sig baseSort) (φ : List (PHLAtom sig baseSort)) : Prop :=
  ∀ (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (baseSort v))
    (τ : ∀ j : Fin st.freshTerms.length, P.carrier st.freshTerms[j].1),
    SatisfiesFormula P.toRHLStructure (assignExt P ρ τ) st.atoms ↔
      (∀ j : Fin st.freshTerms.length, PHLTerm.eval P ρ st.freshTerms[j].2 = some (τ j)) ∧
        SatisfiesPHLFormula P ρ φ

private theorem eval_transport_sigma {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (baseSort v)) {a b : Σ s : sig.Sorts, PHLTerm sig baseSort s}
    (hab : a = b) (x : P.carrier a.1) (hx : PHLTerm.eval P ρ a.2 = some x) :
    PHLTerm.eval P ρ b.2 = some (castVal (congrArg Sigma.fst hab) x) := by
  subst hab
  exact hx

private theorem flattenFinArgs_valid {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (φ : List (PHLAtom sig baseSort))
    (st : FlatState sig baseSort) (dom : List sig.Sorts)
    (args : ∀ i : Fin dom.length, PHLTerm sig baseSort dom[i])
    (step : ∀ (i : Fin dom.length) (cur : FlatState sig baseSort),
      FlatTermResult sig baseSort cur dom[i])
    (hstep : ∀ (i : Fin dom.length) (cur : FlatState sig baseSort),
      FlatStateValid.{u, v, w} cur φ →
      FlatStateValid.{u, v, w} (step i cur).state φ ∧
      ∀ (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (baseSort v))
        (τ : ∀ j : Fin (step i cur).state.freshTerms.length,
          P.carrier (step i cur).state.freshTerms[j].1),
        (∀ j : Fin (step i cur).state.freshTerms.length,
          PHLTerm.eval P ρ (step i cur).state.freshTerms[j].2 = some (τ j)) →
        PHLTerm.eval P ρ (args i) =
          some (castVal (step i cur).hsort (assignExt P ρ τ (step i cur).var)))
    (hst : FlatStateValid.{u, v, w} st φ) (k : ℕ) (hk : k ≤ dom.length) :
    let r := flattenFinArgs st dom step k hk
    FlatStateValid.{u, v, w} r.state φ ∧
    ∀ (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (baseSort v))
      (τ : ∀ j : Fin r.state.freshTerms.length, P.carrier r.state.freshTerms[j].1),
      (∀ j : Fin r.state.freshTerms.length,
        PHLTerm.eval P ρ r.state.freshTerms[j].2 = some (τ j)) →
      ∀ i : Fin k, PHLTerm.eval P ρ (args ⟨i.1, by omega⟩) =
        some (castVal (r.hvars i) (assignExt P ρ τ (r.vars i))) := by
  induction k with
  | zero =>
    exact ⟨hst, fun _ _ _ _ i ↦ Fin.elim0 i⟩
  | succ k ih =>
    dsimp only [flattenFinArgs]
    obtain ⟨hst₁, hargs₁⟩ := ih (by omega)
    let r₁ := flattenFinArgs st dom step k (by omega)
    obtain ⟨hst₂, harg₂⟩ := hstep ⟨k, hk⟩ r₁.state hst₁
    let r₂ := step ⟨k, hk⟩ r₁.state
    refine ⟨hst₂, fun P ρ τ hτ i ↦ ?_⟩
    by_cases hi : i.1 < k
    · let τ₁ : ∀ j : Fin r₁.state.freshTerms.length, P.carrier r₁.state.freshTerms[j].1 :=
        fun j ↦ castVal (congrArg Sigma.fst (r₂.hembed j)) (τ (r₂.embed j))
      have hτ₁ : ∀ j : Fin r₁.state.freshTerms.length,
          PHLTerm.eval P ρ r₁.state.freshTerms[j].2 = some (τ₁ j) := fun j ↦
        eval_transport_sigma P ρ (r₂.hembed j) (τ (r₂.embed j)) (hτ (r₂.embed j))
      rw [hargs₁ P ρ τ₁ hτ₁ ⟨i.1, hi⟩]
      congr 1
      have hvar_eq : ∀ (x : α ⊕ Fin r₂.state.freshTerms.length)
          (hx : x = Sum.map id r₂.embed (r₁.vars ⟨i.1, hi⟩))
          (hp : r₂.state.extSort x = dom[i.1]'(by omega)),
          castVal (r₁.hvars ⟨i.1, hi⟩) (assignExt P ρ τ₁ (r₁.vars ⟨i.1, hi⟩)) =
            castVal hp (assignExt P ρ τ x) := by
        rintro _ rfl hp
        have hsum : ∀ (y : α ⊕ Fin r₁.state.freshTerms.length)
            (h1 : r₁.state.extSort y = dom[i.1]'(by omega))
            (h2 : r₂.state.extSort (Sum.map id r₂.embed y) = dom[i.1]'(by omega)),
            castVal h1 (assignExt P ρ τ₁ y) =
              castVal h2 (assignExt P ρ τ (Sum.map id r₂.embed y)) := by
          rintro (v | j) h1 h2
          · rfl
          · dsimp only [Sum.map_inr, assignExt, τ₁, FlatState.extSort, Sum.elim_inr] at h1 h2 ⊢
            rw [castVal_trans (carrier := P.carrier)]
        exact hsum _ _ hp
      exact hvar_eq _ (by dsimp only [r₁, r₂]; simp only [hi, ↓reduceDIte]) _
    · have hik : i.1 = k := by omega
      have hr := harg₂ P ρ τ hτ
      have hgen : ∀ (j : ℕ) (hjlt : j < k + 1) (hj : j = k)
          (x : α ⊕ Fin r₂.state.freshTerms.length) (hx : x = r₂.var)
          (hp : r₂.state.extSort x = dom[j]'(by omega)),
          PHLTerm.eval P ρ (args ⟨j, by omega⟩) =
            some (castVal hp (assignExt P ρ τ x)) := by
        rintro _ _ rfl _ rfl _; exact hr
      exact hgen i.1 i.2 hik _ (by dsimp only [r₁, r₂]; simp only [hi, ↓reduceDIte]) _

private theorem flattenTerm_valid {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (φ : List (PHLAtom sig baseSort))
    {s : sig.Sorts} (t : PHLTerm sig baseSort s) :
    ∀ (st : FlatState sig baseSort), FlatStateValid.{u, v, w} st φ →
      let r := flattenTerm st t
      FlatStateValid.{u, v, w} r.state φ ∧
      ∀ (P : PHLStructure.{u, v, w} sig) (ρ : ∀ v : α, P.carrier (baseSort v))
        (τ : ∀ j : Fin r.state.freshTerms.length, P.carrier r.state.freshTerms[j].1),
        (∀ j : Fin r.state.freshTerms.length,
          PHLTerm.eval P ρ r.state.freshTerms[j].2 = some (τ j)) →
        PHLTerm.eval P ρ t =
          some (castVal r.hsort (assignExt P ρ τ r.var)) := by
  induction t with
  | var _ =>
    intro st hst
    dsimp only [flattenTerm]
    exact ⟨hst, fun P ρ _ _ ↦ PHLTerm.eval_var P ρ _⟩
  | app f args ih =>
    intro st hst
    obtain ⟨hstArgs, hargsEval⟩ :=
      flattenFinArgs_valid.{u, v, w} φ st (sig.funcDom f) args
        (fun i cur ↦ flattenTerm cur (args i)) (fun i cur hcur ↦ ih i cur hcur) hst
        (sig.funcDom f).length (Nat.le_refl _)
    let rArgs := flattenFinArgs st (sig.funcDom f)
      (fun i cur ↦ flattenTerm cur (args i)) (sig.funcDom f).length (Nat.le_refl _)
    dsimp only [FlatStateValid, flattenTerm, FlatState.addAtom, FlatState.consTerm]
    refine ⟨?_, fun P ρ τ hτ ↦ hτ 0⟩
    intro P ρ τ
    let τPrev : ∀ j : Fin rArgs.state.freshTerms.length, P.carrier rArgs.state.freshTerms[j].1 :=
      fun j ↦ τ j.succ
    have hLift : SatisfiesFormula P.toRHLStructure (assignExt P ρ τ)
        (rArgs.state.atoms.map (RHLAtom.mapVars (Sum.map id Fin.succ)
          (fun x ↦ by cases x <;> rfl))) ↔
        SatisfiesFormula P.toRHLStructure (assignExt P ρ τPrev) rArgs.state.atoms := by
      simp only [satisfiesFormula_iff, List.mem_map, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      constructor <;> intro h a ha
      · have ha' := h a ha; rw [satisfiesAtom_mapVars] at ha'
        convert ha' using 1; funext x; cases x <;> rfl
      · rw [satisfiesAtom_mapVars]
        convert h a ha using 1; funext x; cases x <;> rfl
    have hSplit : (∀ j : Fin (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms).length,
          PHLTerm.eval P ρ (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms)[j].2 =
            some (τ j)) ↔
        (∀ j : Fin rArgs.state.freshTerms.length,
          PHLTerm.eval P ρ rArgs.state.freshTerms[j].2 = some (τPrev j)) ∧
        PHLTerm.eval P ρ (.app f args) = some (τ 0) := by
      constructor
      · intro h; exact ⟨fun j ↦ h j.succ, h 0⟩
      · rintro ⟨hprev, h0⟩ j; exact Fin.cases h0 hprev j
    rw [satisfiesFormula_cons, hLift, hstArgs P ρ τPrev, hSplit]
    have hAtom : ∀ (hargs_pf : _)
        (hprev : ∀ j : Fin rArgs.state.freshTerms.length,
          PHLTerm.eval P ρ rArgs.state.freshTerms[j].2 = some (τPrev j)),
        (SatisfiesAtom P.toRHLStructure (assignExt P ρ τ)
          (.rel (.inr f) (fun i ↦
            if h : i.1 < (sig.funcDom f).length then
              Sum.map id Fin.succ (rArgs.vars ⟨i.1, h⟩)
            else .inr 0) hargs_pf) ↔
          PHLTerm.eval P ρ (.app f args) = some (τ 0)) := by
      intro hargs_pf hprev
      let y0 : P.carrier (sig.funcCod f) := τ 0
      change SatisfiesAtom P.toRHLStructure (assignExt P ρ τ) _ ↔
        PHLTerm.eval P ρ (.app f args) = some y0
      rw [PHLTerm.eval_app_eq_some_iff, satisfiesAtom_rel]
      let argVals : ∀ i : Fin (sig.funcDom f).length, P.carrier ((sig.funcDom f)[i]) :=
        fun i ↦ castVal (rArgs.hvars i) (assignExt P ρ τPrev (rArgs.vars i))
      have hvals := hargsEval P ρ τPrev hprev
      have hct : ∀ {s₁ s₂ s₃ : sig.Sorts} (h1 : s₁ = s₂) (h2 : s₂ = s₃) (h3 : s₁ = s₃)
          (x : P.carrier s₁), castVal h2 (castVal h1 x) = castVal h3 x := by
        rintro _ _ _ rfl rfl _ _; rfl
      have hEqArgs : (fun i : Fin (sig.funcDom f).length ↦
          castVal (funcArity_getElem_left sig f i.2)
            (castSort (M := P.toRHLStructure) (hargs_pf ⟨i.1, by simp; omega⟩)
              (assignExt P ρ τ (if h : i.1 < (sig.funcDom f).length then
                  Sum.map id Fin.succ (rArgs.vars ⟨i.1, h⟩)
                else .inr 0)))) = argVals := by
        funext i
        have h_arg : ∀ (y : α ⊕ Fin rArgs.state.freshTerms.length)
            (hy : rArgs.state.extSort y = (sig.funcDom f)[i])
            (x : α ⊕ Fin (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms).length)
            (hx : x = Sum.map id Fin.succ y)
            (hp : Sum.elim baseSort
              (fun j ↦ (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms)[j].1) x =
              (sig.funcDom f ++ [sig.funcCod f])[i.1]'(by simp; omega)),
            castVal (funcArity_getElem_left sig f i.2)
              (castSort (M := P.toRHLStructure) hp (assignExt P ρ τ x)) =
              castVal hy (assignExt P ρ τPrev y) := by
          rintro (v | j) hy _ rfl hp
          · exact hct hp _ hy (ρ v)
          · exact hct hp _ hy (τ j.succ)
        exact h_arg (rArgs.vars i) (rArgs.hvars i) _ (by simp [i.2]) _
      have hEqOut : castVal (funcArity_getElem_last sig f rfl)
          (castSort (M := P.toRHLStructure) (hargs_pf ⟨(sig.funcDom f).length, by simp⟩)
            (assignExt P ρ τ (if h : (sig.funcDom f).length < (sig.funcDom f).length then
                Sum.map id Fin.succ (rArgs.vars ⟨(sig.funcDom f).length, h⟩)
              else .inr 0))) = y0 := by
        have h_out : ∀
            (x : α ⊕ Fin (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms).length)
            (hx : x = .inr 0)
            (hp : Sum.elim baseSort
              (fun j ↦ (⟨sig.funcCod f, .app f args⟩ :: rArgs.state.freshTerms)[j].1) x =
              (sig.funcDom f ++ [sig.funcCod f])[(sig.funcDom f).length]'(by simp)),
            castVal (funcArity_getElem_last sig f rfl)
              (castSort (M := P.toRHLStructure) hp (assignExt P ρ τ x)) = y0 := by
          rintro _ rfl hp
          exact hct hp _ rfl y0
        exact h_out _ (by simp) _
      rw [PHLStructure.toRHLStructure_interp_inr, hEqArgs, hEqOut]
      constructor
      · intro hfy; exact ⟨argVals, hvals, hfy⟩
      · rintro ⟨vals', hvals', hfy⟩
        have heq : vals' = argVals := funext fun i ↦
          Option.some.inj ((hvals' i).symm.trans (hvals i))
        rwa [← heq]
    constructor
    · rintro ⟨hat, hprev, hφ⟩; exact ⟨⟨hprev, (hAtom _ hprev).mp hat⟩, hφ⟩
    · rintro ⟨⟨hprev, hlast⟩, hφ⟩; exact ⟨(hAtom _ hprev).mpr hlast, hprev, hφ⟩

private theorem flattenAtom_valid {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (φ : List (PHLAtom sig baseSort))
    (st : FlatState sig baseSort) (hst : FlatStateValid.{u, v, w} st φ)
    (a : PHLAtom sig baseSort) :
    FlatStateValid.{u, v, w} (flattenAtom st a) (a :: φ) := by
  cases a with
  | defined _ t =>
    obtain ⟨hst', ht⟩ := flattenTerm_valid.{u, v, w} φ t st hst
    dsimp only [FlatStateValid, flattenAtom]
    intro P ρ τ
    rw [hst' P ρ τ]
    constructor
    · rintro ⟨hfresh, hφ⟩
      refine ⟨hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact (satisfiesPHLAtom_defined_iff _ _ _ _).mpr ⟨_, ht P ρ τ hfresh⟩
      · exact (satisfiesPHLFormula_iff _ _ _).mp hφ b hb
    · rintro ⟨hfresh, hφ⟩
      exact ⟨hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦
        (satisfiesPHLFormula_iff _ _ _).mp hφ b (List.mem_cons_of_mem _ hb)⟩
  | eq s t₁ t₂ =>
    obtain ⟨hst₁, ht₁⟩ := flattenTerm_valid.{u, v, w} φ t₁ st hst
    let r₁ := flattenTerm st t₁
    obtain ⟨hst₂, ht₂⟩ := flattenTerm_valid.{u, v, w} φ t₂ r₁.state hst₁
    let r₂ := flattenTerm r₁.state t₂
    dsimp only [FlatStateValid, flattenAtom, FlatState.addAtom]
    intro P ρ τ
    rw [satisfiesFormula_cons, hst₂ P ρ τ]
    have ht₁' : (∀ j : Fin r₂.state.freshTerms.length,
          PHLTerm.eval P ρ r₂.state.freshTerms[j].2 = some (τ j)) →
        PHLTerm.eval P ρ t₁ =
          some (castVal (by
            have h1 : r₂.state.extSort (Sum.map id r₂.embed r₁.var) = r₁.state.extSort r₁.var := by
              cases r₁.var with
              | inl _ => rfl
              | inr j => exact congrArg Sigma.fst (r₂.hembed j)
            exact h1.trans r₁.hsort)
            (assignExt P ρ τ (Sum.map id r₂.embed r₁.var))) := by
      intro hfresh
      let τ₁ : ∀ j : Fin r₁.state.freshTerms.length, P.carrier r₁.state.freshTerms[j].1 :=
        fun j ↦ castVal (congrArg Sigma.fst (r₂.hembed j)) (τ (r₂.embed j))
      have hτ₁ : ∀ j : Fin r₁.state.freshTerms.length,
          PHLTerm.eval P ρ r₁.state.freshTerms[j].2 = some (τ₁ j) := fun j ↦
        eval_transport_sigma P ρ (r₂.hembed j) (τ (r₂.embed j)) (hfresh (r₂.embed j))
      rw [ht₁ P ρ τ₁ hτ₁]
      congr 1
      have hsum : ∀ (y : α ⊕ Fin r₁.state.freshTerms.length)
          (h1 : r₁.state.extSort y = s) (h2 : r₂.state.extSort (Sum.map id r₂.embed y) = s),
          castVal h1 (assignExt P ρ τ₁ y) =
            castVal h2 (assignExt P ρ τ (Sum.map id r₂.embed y)) := by
        rintro (v | j) h1 h2
        · rfl
        · dsimp only [Sum.map_inr, assignExt, τ₁, FlatState.extSort, Sum.elim_inr] at h1 h2 ⊢
          rw [castVal_trans (carrier := P.carrier)]
      exact hsum r₁.var r₁.hsort _
    constructor
    · rintro ⟨heq, hfresh, hφ⟩
      refine ⟨hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · refine (satisfiesPHLAtom_eq_iff _ _ _ _ _).mpr
          ⟨castVal r₂.hsort (assignExt P ρ τ r₂.var), ?_, ht₂ P ρ τ hfresh⟩
        rw [ht₁' hfresh]; congr 1
        rw [satisfiesAtom_eq] at heq
        change castVal _ (assignExt P ρ τ (Sum.map id r₂.embed r₁.var)) =
          assignExt P ρ τ r₂.var at heq
        have hc := congrArg (castVal (carrier := P.carrier) r₂.hsort) heq
        rw [castVal_trans (carrier := P.carrier)] at hc
        exact hc
      · exact (satisfiesPHLFormula_iff _ _ _).mp hφ b hb
    · rintro ⟨hfresh, hφ⟩
      obtain ⟨val, hv₁, hv₂⟩ := (satisfiesPHLAtom_eq_iff _ _ _ _ _).mp
        ((satisfiesPHLFormula_iff _ _ _).mp hφ _ List.mem_cons_self)
      have h1 := Option.some.inj ((ht₁' hfresh).symm.trans hv₁)
      have h2 := Option.some.inj ((ht₂ P ρ τ hfresh).symm.trans hv₂)
      refine ⟨?_, hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦
        (satisfiesPHLFormula_iff _ _ _).mp hφ b (List.mem_cons_of_mem _ hb)⟩
      rw [satisfiesAtom_eq]
      have hc := congrArg (castVal (carrier := P.carrier) r₂.hsort.symm) (h1.trans h2.symm)
      rw [castVal_trans (carrier := P.carrier), castVal_trans (carrier := P.carrier)] at hc
      exact hc
  | pred p args =>
    obtain ⟨hstArgs, hargsEval⟩ :=
      flattenFinArgs_valid.{u, v, w} φ st (sig.predArity p) args
        (fun i cur ↦ flattenTerm cur (args i))
        (fun i cur hcur ↦ flattenTerm_valid.{u, v, w} φ (args i) cur hcur) hst
        (sig.predArity p).length (Nat.le_refl _)
    dsimp only [FlatStateValid, flattenAtom, FlatState.addAtom]
    intro P ρ τ
    rw [satisfiesFormula_cons, hstArgs P ρ τ]
    constructor
    · rintro ⟨hp, hfresh, hφ⟩
      refine ⟨hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦ ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · rw [satisfiesAtom_rel] at hp
        exact (satisfiesPHLAtom_pred_iff _ _ _ _).mpr ⟨_, hargsEval P ρ τ hfresh, hp⟩
      · exact (satisfiesPHLFormula_iff _ _ _).mp hφ b hb
    · rintro ⟨hfresh, hφ⟩
      obtain ⟨vals, hvals, hp⟩ := (satisfiesPHLAtom_pred_iff _ _ _ _).mp
        ((satisfiesPHLFormula_iff _ _ _).mp hφ _ List.mem_cons_self)
      let rArgs := flattenFinArgs st (sig.predArity p)
        (fun i cur ↦ flattenTerm cur (args i)) (sig.predArity p).length (Nat.le_refl _)
      have heq : vals = (fun i ↦ castVal (rArgs.hvars i) (assignExt P ρ τ (rArgs.vars i))) := by
        funext i; exact Option.some.inj ((hvals i).symm.trans (hargsEval P ρ τ hfresh i))
      rw [heq] at hp
      refine ⟨?_, hfresh, (satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦
        (satisfiesPHLFormula_iff _ _ _).mp hφ b (List.mem_cons_of_mem _ hb)⟩
      rw [satisfiesAtom_rel]; exact hp

private theorem flattenFormula_valid {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (φ : List (PHLAtom sig baseSort)) :
    FlatStateValid.{u, v, w} (flattenFormula φ) φ := by
  have hfold : ∀ (ψ acc : List (PHLAtom sig baseSort)) (st : FlatState sig baseSort),
      FlatStateValid.{u, v, w} st acc →
      FlatStateValid.{u, v, w} (ψ.foldl flattenAtom st) (ψ ++ acc) := by
    intro ψ
    induction ψ with
    | nil => intro acc st hst; exact hst
    | cons a ψ ih =>
      intro acc st hst
      have h1 := flattenAtom_valid.{u, v, w} acc st hst a
      have h2 := ih (a :: acc) (flattenAtom st a) h1
      change FlatStateValid.{u, v, w} (ψ.foldl flattenAtom (flattenAtom st a)) (a :: ψ ++ acc)
      intro P ρ τ
      rw [h2 P ρ τ]
      refine and_congr_right fun _ ↦ ?_
      simp only [satisfiesPHLFormula_iff]
      constructor <;> intro h b hb
      · rcases List.mem_append.mp hb with hb | hb
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact h b (List.mem_append.mpr (.inr List.mem_cons_self))
          · exact h b (List.mem_append.mpr (.inl hb))
        · exact h b (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hb)))
      · rcases List.mem_append.mp hb with hb | hb
        · exact h b (List.mem_append.mpr (.inl (List.mem_cons_of_mem _ hb)))
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact h b (List.mem_append.mpr (.inl List.mem_cons_self))
          · exact h b (List.mem_append.mpr (.inr hb))
  have hempty : FlatStateValid.{u, v, w} (FlatState.empty baseSort) [] := by
    intro P ρ τ
    constructor
    · intro _
      exact ⟨fun j ↦ Fin.elim0 j,
        (satisfiesPHLFormula_iff _ _ _).mpr fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    · intro _; exact satisfiesFormula_nil _ _
  have hres := hfold φ [] (FlatState.empty baseSort) hempty
  simpa [flattenFormula] using hres

private theorem flattenFinArgs_defined {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (baseSort v)) (st : FlatState sig baseSort) (dom : List sig.Sorts)
    (step : ∀ (i : Fin dom.length) (cur : FlatState sig baseSort),
      FlatTermResult sig baseSort cur dom[i])
    (hstep : ∀ (i : Fin dom.length) (cur : FlatState sig baseSort),
      (∀ j : Fin cur.freshTerms.length, (PHLTerm.eval P ρ cur.freshTerms[j].2).isSome) →
      ∀ j : Fin (step i cur).state.freshTerms.length,
        (PHLTerm.eval P ρ (step i cur).state.freshTerms[j].2).isSome)
    (hst : ∀ j : Fin st.freshTerms.length, (PHLTerm.eval P ρ st.freshTerms[j].2).isSome)
    (k : ℕ) (hk : k ≤ dom.length) :
    ∀ j : Fin (flattenFinArgs st dom step k hk).state.freshTerms.length,
      (PHLTerm.eval P ρ (flattenFinArgs st dom step k hk).state.freshTerms[j].2).isSome := by
  induction k with
  | zero => exact hst
  | succ k ih => exact hstep ⟨k, hk⟩ _ (ih (by omega))

private theorem flattenTerm_defined_of_eval {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (baseSort v)) {s : sig.Sorts} (t : PHLTerm sig baseSort s) :
    ∀ (st : FlatState sig baseSort),
      (∀ j : Fin st.freshTerms.length, (PHLTerm.eval P ρ st.freshTerms[j].2).isSome) →
      (PHLTerm.eval P ρ t).isSome →
      ∀ j : Fin (flattenTerm st t).state.freshTerms.length,
        (PHLTerm.eval P ρ (flattenTerm st t).state.freshTerms[j].2).isSome := by
  induction t with
  | var _ =>
    intro st hst _
    dsimp only [flattenTerm]
    exact hst
  | app f args ih =>
    intro st hst ht
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨vals, hvals, _⟩ := (PHLTerm.eval_app_eq_some_iff P ρ f args y).mp hy
    have hprev := flattenFinArgs_defined P ρ st (sig.funcDom f)
      (fun i cur ↦ flattenTerm cur (args i))
      (fun i cur hcur ↦ ih i cur hcur (by simp [hvals i])) hst
      (sig.funcDom f).length (Nat.le_refl _)
    dsimp only [flattenTerm]
    intro j
    exact Fin.cases (by change (PHLTerm.eval P ρ (.app f args)).isSome = true; simp [hy]) hprev j

private theorem flattenFormula_defined_of_satisfies {sig : PHLSignature.{u, v}} {α : Type*}
    {baseSort : α → sig.Sorts} (P : PHLStructure.{u, v, w} sig)
    (ρ : ∀ v : α, P.carrier (baseSort v)) (φ : List (PHLAtom sig baseSort))
    (hφ : SatisfiesPHLFormula P ρ φ) :
    ∀ j : Fin (flattenFormula φ).freshTerms.length,
      (PHLTerm.eval P ρ (flattenFormula φ).freshTerms[j].2).isSome := by
  have hatom : ∀ (st : FlatState sig baseSort) (a : PHLAtom sig baseSort),
      (∀ j : Fin st.freshTerms.length, (PHLTerm.eval P ρ st.freshTerms[j].2).isSome) →
      SatisfiesPHLAtom P ρ a →
      ∀ j : Fin (flattenAtom st a).freshTerms.length,
        (PHLTerm.eval P ρ (flattenAtom st a).freshTerms[j].2).isSome := by
    intro st a hst ha
    cases a with
    | defined _ t =>
      obtain ⟨val, hval⟩ := (satisfiesPHLAtom_defined_iff _ _ _ _).mp ha
      exact flattenTerm_defined_of_eval P ρ t st hst (by simp [hval])
    | eq _ t₁ t₂ =>
      obtain ⟨val, hv₁, hv₂⟩ := (satisfiesPHLAtom_eq_iff _ _ _ _ _).mp ha
      have h1 := flattenTerm_defined_of_eval P ρ t₁ st hst (by simp [hv₁])
      exact flattenTerm_defined_of_eval P ρ t₂ (flattenTerm st t₁).state h1 (by simp [hv₂])
    | pred p args =>
      obtain ⟨vals, hvals, _⟩ := (satisfiesPHLAtom_pred_iff _ _ _ _).mp ha
      exact flattenFinArgs_defined P ρ st (sig.predArity p)
        (fun i cur ↦ flattenTerm cur (args i))
        (fun i cur hcur ↦ flattenTerm_defined_of_eval P ρ (args i) cur hcur (by simp [hvals i]))
        hst (sig.predArity p).length (Nat.le_refl _)
  have hfold : ∀ (ψ : List (PHLAtom sig baseSort)) (st : FlatState sig baseSort),
      (∀ j : Fin st.freshTerms.length, (PHLTerm.eval P ρ st.freshTerms[j].2).isSome) →
      SatisfiesPHLFormula P ρ ψ →
      ∀ j : Fin (ψ.foldl flattenAtom st).freshTerms.length,
        (PHLTerm.eval P ρ (ψ.foldl flattenAtom st).freshTerms[j].2).isSome := by
    intro ψ
    induction ψ with
    | nil => intro st hst _; exact hst
    | cons a ψ ih =>
      intro st hst hψ
      exact ih (flattenAtom st a)
        (hatom st a hst ((satisfiesPHLFormula_iff _ _ _).mp hψ a List.mem_cons_self))
        ((satisfiesPHLFormula_iff _ _ _).mpr fun b hb ↦
          (satisfiesPHLFormula_iff _ _ _).mp hψ b (List.mem_cons_of_mem _ hb))
  exact hfold φ (FlatState.empty baseSort) (fun j ↦ Fin.elim0 j) hφ

/-- Flatten a PHL sequent into an RHL sequent over `sig.toRHLSignature` (`main.tex:152-156`). -/
@[expose]
def flattenPHLSequent {sig : PHLSignature.{u, v}} (seq : PHLSequent sig) :
    RHLSequent sig.toRHLSignature :=
  let stPrem := flattenFormula seq.premise
  let stConc := flattenFormula seq.conclusion
  let premSort' : Fin (seq.nPrem + stPrem.freshTerms.length) → sig.Sorts := fun i ↦
    Sum.elim seq.premSort (fun j : Fin stPrem.freshTerms.length ↦ stPrem.freshTerms[j].1)
      (finSumFinEquiv.symm i)
  let extSort' : Fin (seq.nExt + stConc.freshTerms.length) → sig.Sorts := fun i ↦
    Sum.elim seq.extSort (fun j : Fin stConc.freshTerms.length ↦ stConc.freshTerms[j].1)
      (finSumFinEquiv.symm i)
  let mapPrem : Fin seq.nPrem ⊕ Fin stPrem.freshTerms.length →
      Fin (seq.nPrem + stPrem.freshTerms.length) :=
    finSumFinEquiv
  let mapConc : (Fin seq.nPrem ⊕ Fin seq.nExt) ⊕ Fin stConc.freshTerms.length →
      Fin (seq.nPrem + stPrem.freshTerms.length) ⊕ Fin (seq.nExt + stConc.freshTerms.length)
    | .inl (.inl v) => .inl (finSumFinEquiv (.inl v))
    | .inl (.inr w) => .inr (finSumFinEquiv (.inl w))
    | .inr j => .inr (finSumFinEquiv (.inr j))
  { nPrem := seq.nPrem + stPrem.freshTerms.length
    nExt := seq.nExt + stConc.freshTerms.length
    premSort := premSort'
    extSort := extSort'
    premise := stPrem.atoms.map (RHLAtom.mapVars mapPrem (fun x ↦ by
      simp only [premSort', mapPrem, Equiv.symm_apply_apply]))
    conclusion := stConc.atoms.map (RHLAtom.mapVars mapConc (fun x ↦ by
      rcases x with (v | w) | j <;> simp [mapConc, premSort', extSort'])) }

/-- Flatten a PHL theory together with the functionality axioms for all listed function symbols
into an RHL theory (`main.tex:144-160`). -/
@[expose]
def flattenPHLTheory {sig : PHLSignature.{u, v}} (funcs : List sig.Funcs)
    (T : List (PHLSequent sig)) : List (RHLSequent sig.toRHLSignature) :=
  funcs.map (functionalitySequent sig) ++ T.map flattenPHLSequent

private abbrev combineSumAssign {S : Type u} {carrier : S → Type w} {m n : ℕ}
    {s₁ : Fin m → S} {s₂ : Fin n → S}
    (f : ∀ i : Fin m, carrier (s₁ i)) (g : ∀ j : Fin n, carrier (s₂ j)) :
    ∀ x : Fin m ⊕ Fin n, carrier (Sum.elim s₁ s₂ x)
  | .inl v => f v
  | .inr j => g j

private abbrev combineFinSumAssign {S : Type u} {carrier : S → Type w} {m n : ℕ}
    {s₁ : Fin m → S} {s₂ : Fin n → S}
    (f : ∀ i : Fin m, carrier (s₁ i)) (g : ∀ j : Fin n, carrier (s₂ j)) :
    ∀ i : Fin (m + n), carrier (Sum.elim s₁ s₂ (finSumFinEquiv.symm i)) :=
  fun i ↦ combineSumAssign f g (finSumFinEquiv.symm i)

private theorem combineFinSumAssign_inl {S : Type u} {carrier : S → Type w} {m n : ℕ}
    {s₁ : Fin m → S} {s₂ : Fin n → S}
    (f : ∀ i : Fin m, carrier (s₁ i)) (g : ∀ j : Fin n, carrier (s₂ j)) (v : Fin m)
    (h : Sum.elim s₁ s₂ (finSumFinEquiv.symm (finSumFinEquiv (.inl v))) = s₁ v) :
    castVal h (combineFinSumAssign f g (finSumFinEquiv (.inl v))) = f v := by
  have hx : ∀ (x : Fin m ⊕ Fin n) (hx : x = .inl v) (hp : Sum.elim s₁ s₂ x = s₁ v),
      castVal hp (combineSumAssign f g x) = f v := by rintro _ rfl _; rfl
  exact hx _ (Equiv.symm_apply_apply finSumFinEquiv (.inl v)) h

private theorem combineFinSumAssign_inr {S : Type u} {carrier : S → Type w} {m n : ℕ}
    {s₁ : Fin m → S} {s₂ : Fin n → S}
    (f : ∀ i : Fin m, carrier (s₁ i)) (g : ∀ j : Fin n, carrier (s₂ j)) (j : Fin n)
    (h : Sum.elim s₁ s₂ (finSumFinEquiv.symm (finSumFinEquiv (.inr j))) = s₂ j) :
    castVal h (combineFinSumAssign f g (finSumFinEquiv (.inr j))) = g j := by
  have hx : ∀ (x : Fin m ⊕ Fin n) (hx : x = .inr j) (hp : Sum.elim s₁ s₂ x = s₂ j),
      castVal hp (combineSumAssign f g x) = g j := by rintro _ rfl _; rfl
  exact hx _ (Equiv.symm_apply_apply finSumFinEquiv (.inr j)) h

/-- Exact semantic equivalence of PHL flattening on a single sequent: a partial structure `P`
satisfies `seq` if and only if its relational graph encoding satisfies `flattenPHLSequent seq`
(`main.tex:152-156`). -/
theorem phlStructure_satisfies_sequent_iff_flattened {sig : PHLSignature.{u, v}}
    (P : PHLStructure.{u, v, w} sig) (seq : PHLSequent sig) :
    SatisfiesPHLSequent P seq ↔ SatisfiesSequent P.toRHLStructure (flattenPHLSequent seq) := by
  rw [satisfiesPHLSequent_iff, satisfiesSequent_iff]
  dsimp only [flattenPHLSequent]
  have hPremVal := flattenFormula_valid.{u, v, w} seq.premise P
  have hConcVal := flattenFormula_valid.{u, v, w} seq.conclusion P
  constructor
  · intro h ρ' hρ'
    let ρ : ∀ v : Fin seq.nPrem, P.carrier (seq.premSort v) := fun v ↦
      castVal (by simp) (ρ' (finSumFinEquiv (.inl v)))
    let τP : ∀ j : Fin (flattenFormula seq.premise).freshTerms.length,
        P.carrier (flattenFormula seq.premise).freshTerms[j].1 := fun j ↦
      castVal (by simp) (ρ' (finSumFinEquiv (.inr j)))
    have hstP : SatisfiesFormula P.toRHLStructure (assignExt P ρ τP)
        (flattenFormula seq.premise).atoms := by
      rw [satisfiesFormula_iff]; intro a ha
      have hm := (satisfiesFormula_iff _ _ _).mp hρ' _ (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [satisfiesAtom_mapVars] at hm; convert hm using 1; funext x; cases x <;> rfl
    have hpremPHL : SatisfiesPHLFormula P ρ seq.premise := ((hPremVal ρ τP).mp hstP).2
    obtain ⟨τ, hτ⟩ := h ρ hpremPHL
    have hdef := flattenFormula_defined_of_satisfies P (combinePHLAssign ρ τ) seq.conclusion hτ
    let τC : ∀ j : Fin (flattenFormula seq.conclusion).freshTerms.length,
        P.carrier (flattenFormula seq.conclusion).freshTerms[j].1 := fun j ↦
      (PHLTerm.eval P (combinePHLAssign ρ τ)
        (flattenFormula seq.conclusion).freshTerms[j].2).get (hdef j)
    have hstC : SatisfiesFormula P.toRHLStructure
        (assignExt P (combinePHLAssign ρ τ) τC) (flattenFormula seq.conclusion).atoms :=
      (hConcVal (combinePHLAssign ρ τ) τC).mpr ⟨fun j ↦ (Option.some_get (hdef j)).symm, hτ⟩
    refine ⟨combineFinSumAssign τ τC, (satisfiesFormula_iff _ _ _).mpr fun a ha ↦ ?_⟩
    rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
    rw [satisfiesAtom_mapVars]
    convert (satisfiesFormula_iff _ _ _).mp hstC b hb using 1
    funext x; rcases x with (v | w) | j
    · rfl
    · exact combineFinSumAssign_inl τ τC w _
    · exact combineFinSumAssign_inr τ τC j _
  · intro h ρ hρ
    have hdef := flattenFormula_defined_of_satisfies P ρ seq.premise hρ
    let τP : ∀ j : Fin (flattenFormula seq.premise).freshTerms.length,
        P.carrier (flattenFormula seq.premise).freshTerms[j].1 := fun j ↦
      (PHLTerm.eval P ρ (flattenFormula seq.premise).freshTerms[j].2).get (hdef j)
    have hstP : SatisfiesFormula P.toRHLStructure (assignExt P ρ τP)
        (flattenFormula seq.premise).atoms :=
      (hPremVal ρ τP).mpr ⟨fun j ↦ (Option.some_get (hdef j)).symm, hρ⟩
    have hρ' : SatisfiesFormula P.toRHLStructure (combineFinSumAssign ρ τP)
        ((flattenFormula seq.premise).atoms.map
          (RHLAtom.mapVars finSumFinEquiv (fun x ↦ by simp))) := by
      rw [satisfiesFormula_iff]; intro a ha
      rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rw [satisfiesAtom_mapVars]
      convert (satisfiesFormula_iff _ _ _).mp hstP b hb using 1
      funext x; cases x with
      | inl v => exact combineFinSumAssign_inl ρ τP v _
      | inr j => exact combineFinSumAssign_inr ρ τP j _
    obtain ⟨τ', hτ'⟩ := h (combineFinSumAssign ρ τP) hρ'
    let τ : ∀ w : Fin seq.nExt, P.carrier (seq.extSort w) := fun w ↦
      castVal (by simp) (τ' (finSumFinEquiv (.inl w)))
    let τC : ∀ j : Fin (flattenFormula seq.conclusion).freshTerms.length,
        P.carrier (flattenFormula seq.conclusion).freshTerms[j].1 := fun j ↦
      castVal (by simp) (τ' (finSumFinEquiv (.inr j)))
    have hstC : SatisfiesFormula P.toRHLStructure
        (assignExt P (combinePHLAssign ρ τ) τC) (flattenFormula seq.conclusion).atoms := by
      rw [satisfiesFormula_iff]; intro b hb
      have hm := (satisfiesFormula_iff _ _ _).mp hτ' _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
      rw [satisfiesAtom_mapVars] at hm; convert hm using 1
      funext x; rcases x with (v | w) | j
      · exact (combineFinSumAssign_inl ρ τP v _).symm
      · rfl
      · rfl
    exact ⟨τ, ((hConcVal (combinePHLAssign ρ τ) τC).mp hstC).2⟩

/-- Exact semantic equivalence of PHL theory flattening (`main.tex:152-156`). -/
theorem phlStructure_satisfies_iff_flattened {sig : PHLSignature.{u, v}}
    (P : PHLStructure.{u, v, w} sig) (funcs : List sig.Funcs) (T : List (PHLSequent sig)) :
    SatisfiesPHLTheory P T ↔
      SatisfiesTheory P.toRHLStructure (flattenPHLTheory funcs T) := by
  rw [satisfiesPHLTheory_iff, satisfiesTheory_iff]
  constructor
  · intro h seq hseq
    simp only [flattenPHLTheory, List.mem_append, List.mem_map] at hseq
    rcases hseq with ⟨f, _, rfl⟩ | ⟨pseq, hpseq, rfl⟩
    · exact P.toRHLStructure_satisfies_functionality f
    · exact (phlStructure_satisfies_sequent_iff_flattened P pseq).mp (h pseq hpseq)
  · intro h pseq hpseq
    have hmem : flattenPHLSequent pseq ∈ flattenPHLTheory funcs T :=
      List.mem_append.mpr (.inr (List.mem_map.mpr ⟨pseq, hpseq, rfl⟩))
    exact (phlStructure_satisfies_sequent_iff_flattened P pseq).mpr (h _ hmem)

private theorem unique_ext_of_eq {sig : RHLSignature.{u, v}}
    {M₁ M₂ : RHLStructure.{u, v, w} sig} (h : M₁ = M₂) (seq : RHLSequent sig) :
    (∀ (ρ : ∀ v : Fin seq.nPrem, M₁.carrier (seq.premSort v))
      (τ₁ τ₂ : ∀ x : Fin seq.nExt, M₁.carrier (seq.extSort x)),
      SatisfiesFormula M₁ (combineAssign ρ τ₁) seq.conclusion →
      SatisfiesFormula M₁ (combineAssign ρ τ₂) seq.conclusion → τ₁ = τ₂) →
    (∀ (ρ : ∀ v : Fin seq.nPrem, M₂.carrier (seq.premSort v))
      (τ₁ τ₂ : ∀ x : Fin seq.nExt, M₂.carrier (seq.extSort x)),
      SatisfiesFormula M₂ (combineAssign ρ τ₁) seq.conclusion →
      SatisfiesFormula M₂ (combineAssign ρ τ₂) seq.conclusion → τ₁ = τ₂) := by
  subst h
  exact id

/-- Lowering an epic PHL theory to RHL always yields a *strong* RHL theory (`main.tex:158-160`). -/
theorem flattenPHLTheory_isStrong_of_epic {sig : PHLSignature.{u, v}}
    (funcs : List sig.Funcs) (hfuncs : ∀ f, f ∈ funcs)
    (T : List (PHLSequent sig)) (hepic : ∀ seq ∈ T, seq.IsEpic) :
    IsStrongTheory.{u, v, w} (flattenPHLTheory funcs T) := by
  rw [isStrongTheory_iff]
  intro M hM seq hseq ρ _ τ₁ τ₂ hτ₁ hτ₂
  simp only [flattenPHLTheory, List.mem_append, List.mem_map] at hseq
  rcases hseq with ⟨f, _, rfl⟩ | ⟨pseq, hpseq, rfl⟩
  · funext x; exact Fin.elim0 x
  · have hfunc : ∀ f : sig.Funcs, SatisfiesSequent M (functionalitySequent sig f) := fun f ↦
      (satisfiesTheory_iff _ _).mp hM _
        (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨f, hfuncs f, rfl⟩)))
    let P := PHLStructure.ofFunctionalRHL M
    have hPM : P.toRHLStructure = M := toRHLStructure_ofFunctionalRHL M hfunc
    have hzero : pseq.nExt = 0 := (PHLSequent.isEpic_iff pseq).mp (hepic pseq hpseq)
    refine unique_ext_of_eq hPM (flattenPHLSequent pseq) ?_ ρ τ₁ τ₂ hτ₁ hτ₂
    intro ρ' τ₁' τ₂' h1' h2'
    dsimp only [flattenPHLSequent] at ρ' τ₁' τ₂' h1' h2' ⊢
    let ρ₀ : ∀ v : Fin pseq.nPrem, P.carrier (pseq.premSort v) := fun v ↦
      castVal (by simp) (ρ' (finSumFinEquiv (.inl v)))
    let τEmpty : ∀ x : Fin pseq.nExt, P.carrier (pseq.extSort x) := fun x ↦
      Fin.elim0 (hzero ▸ x)
    have hEval : ∀ (τ' : ∀ i : Fin (flattenPHLSequent pseq).nExt,
          P.carrier ((flattenPHLSequent pseq).extSort i)),
        SatisfiesFormula P.toRHLStructure (combineAssign ρ' τ')
          (flattenPHLSequent pseq).conclusion →
        ∀ j : Fin (flattenFormula pseq.conclusion).freshTerms.length,
          PHLTerm.eval P (combinePHLAssign ρ₀ τEmpty)
            (flattenFormula pseq.conclusion).freshTerms[j].2 =
            some (castVal (by simp [flattenPHLSequent]) (τ' (finSumFinEquiv (.inr j)))) := by
      intro τ' hτ'
      dsimp only [flattenPHLSequent] at τ' hτ' ⊢
      let τC : ∀ j : Fin (flattenFormula pseq.conclusion).freshTerms.length,
          P.carrier (flattenFormula pseq.conclusion).freshTerms[j].1 := fun j ↦
        castVal (by simp) (τ' (finSumFinEquiv (.inr j)))
      have hstC : SatisfiesFormula P.toRHLStructure
          (assignExt P (combinePHLAssign ρ₀ τEmpty) τC)
          (flattenFormula pseq.conclusion).atoms := by
        rw [satisfiesFormula_iff]; intro b hb
        have hm := (satisfiesFormula_iff _ _ _).mp hτ' _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
        rw [satisfiesAtom_mapVars] at hm; convert hm using 1
        funext x; rcases x with (v | x') | j
        · rfl
        · exact Fin.elim0 (hzero ▸ x')
        · rfl
      exact ((flattenFormula_valid.{u, v, w} pseq.conclusion P
        (combinePHLAssign ρ₀ τEmpty) τC).mp hstC).1
    have hE1 := hEval τ₁' h1'
    have hE2 := hEval τ₂' h2'
    funext i
    have hgen : ∀ (x : Fin pseq.nExt ⊕ Fin (flattenFormula pseq.conclusion).freshTerms.length)
        (hx : finSumFinEquiv x = i), τ₁' i = τ₂' i := by
      rintro (x | j) rfl
      · exact Fin.elim0 (hzero ▸ x)
      · have hval := Option.some.inj ((hE1 j).symm.trans (hE2 j))
        have hinj : ∀ {s₁ s₂ : sig.Sorts} (h : s₁ = s₂) {x y : P.carrier s₁},
            castVal h x = castVal h y → x = y := by
          rintro _ _ rfl _ _ h; exact h
        exact hinj _ hval
    exact hgen (finSumFinEquiv.symm i) (Equiv.apply_symm_apply _ i)

end Papers.arxiv_2302_05792
