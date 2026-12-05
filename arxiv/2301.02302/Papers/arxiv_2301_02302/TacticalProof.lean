module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander V. Gheorghiu, David J. Pym,
   "Proof-theoretic Semantics and Tactical Proof", arXiv:2301.02302,
   https://arxiv.org/abs/2301.02302. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PFun
public import Papers.arxiv_2301_02302.SequentCalculus
public import Papers.arxiv_2301_02302.IPLSequent
import Mathlib.Data.List.Forall2

/-!
# The Theory of Tactical Proof

Formalization of Section 4 (`sec:tactics`, `main.tex:528-650`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`), following Milner's theory of tactics and tacticals.

## Main definitions

- `ReductionOp`, `Procedure`, `Achievement`, `Tactic`: core entities of Milner's tactical proof
  framework using Mathlib's `PFun` (`main.tex:540-571`).
- `IsWeaklyValidTactic`, `IsValidTactic`: conditional and Milner-strong tactic validity
  (`def:validtactic`, `main.tex:574-576`).
- `Tactical`, `IsValidTactical`, `TacticalSystem`: valid tacticals and tactical systems
  (`main.tex:583-591`).
- `Procedure.toRule`, `TacticalSystem.procedureRules`, `IsSynthesizer`: synthesizers relating a
  tactical system to a sequent calculus (`def:synthesizer`, `main.tex:643-645`).
- `idTactic`, `thenAllTactical`, `thenListTactical`: canonical valid tacticals.
- `iplAchievement`, `iplTacticAndI`, `iplTacticImpI`: concrete IPL tactics from Sections 4.1–4.2
  (`main.tex:595-630`).

## Main results

- `IsValidTactic.toWeak`: strong tactic validity implies weak tactic validity.
- `idTactic_valid`, `thenAllTactical_valid`, `thenListTactical_valid`: universal validity of the
  identity tactic and sequential composition tacticals for any achievement relation.
- `iplTacticAndI_valid`, `iplTacticImpI_valid`, `iplTacticAndImp_valid`: validity and composite
  action of the IPL tactics `τ_∧`, `τ_→`, and `τ_∧ ; τ_→` (`main.tex:616-628`).
-/

public section

namespace Papers.arxiv_2301_02302

universe u v

/-- A reduction operator is a partial function from goals to lists of subgoals (`main.tex:544`). -/
public abbrev ReductionOp (Goal : Type u) := Goal →. List Goal

/-- A procedure is a partial function from lists of events to events (`main.tex:550`). -/
public abbrev Procedure (Event : Type u) := List Event →. Event

/-- An achievement relation `α e g` asserts that event `e` achieves goal `g` (`e ∝ g`,
`main.tex:540, 575`). -/
public abbrev Achievement (Event : Type u) (Goal : Type v) := Event → Goal → Prop

/-- A tactic is a partial function mapping a goal to a pair consisting of a list of subgoals and a
justifying procedure (`main.tex:569`). -/
public abbrev Tactic (Goal : Type u) (Event : Type v) :=
  Goal →. List Goal × Procedure Event

/-- Weak (conditional-on-definedness) tactic validity: whenever `τ : g ↦ ⟨gs, π⟩`, events `es`
pointwise achieve `gs`, and `e ∈ π es`, the resulting event `e` achieves `g`
(`def:validtactic`, `main.tex:574-576`). -/
public def IsWeaklyValidTactic {Goal : Type u} {Event : Type v}
    (α : Achievement Event Goal) (τ : Tactic Goal Event) : Prop :=
  ∀ g gs π, (gs, π) ∈ τ g → ∀ es e, List.Forall₂ α es gs → e ∈ π es → α e g

/-- Characterization of `IsWeaklyValidTactic`. -/
public theorem isWeaklyValidTactic_iff {Goal : Type u} {Event : Type v}
    {α : Achievement Event Goal} {τ : Tactic Goal Event} :
    IsWeaklyValidTactic α τ ↔
      ∀ g gs π, (gs, π) ∈ τ g → ∀ es e, List.Forall₂ α es gs → e ∈ π es → α e g := Iff.rfl

/-- Milner's strong tactic validity (`def:validtactic`, `main.tex:548, 574-576`): whenever
`τ : g ↦ ⟨gs, π⟩` and events `es` pointwise achieve `gs`, the procedure `π` is defined on `es`
and yields an event achieving `g`. -/
public def IsValidTactic {Goal : Type u} {Event : Type v}
    (α : Achievement Event Goal) (τ : Tactic Goal Event) : Prop :=
  ∀ g gs π, (gs, π) ∈ τ g → ∀ es, List.Forall₂ α es gs → ∃ e, e ∈ π es ∧ α e g

/-- Characterization of `IsValidTactic`. -/
public theorem isValidTactic_iff {Goal : Type u} {Event : Type v}
    {α : Achievement Event Goal} {τ : Tactic Goal Event} :
    IsValidTactic α τ ↔
      ∀ g gs π, (gs, π) ∈ τ g → ∀ es, List.Forall₂ α es gs → ∃ e, e ∈ π es ∧ α e g := Iff.rfl

/-- Strong tactic validity implies weak tactic validity. -/
public theorem IsValidTactic.toWeak {Goal : Type u} {Event : Type v}
    {α : Achievement Event Goal} {τ : Tactic Goal Event}
    (h : IsValidTactic α τ) : IsWeaklyValidTactic α τ := by
  intro g gs π hτ es e hes he
  rcases h g gs π hτ es hes with ⟨e', he', hα⟩
  have hEq : e = e' := Part.mem_unique he he'
  exact hEq ▸ hα

/-- An `n`-ary tactical combines `n` tactics into a tactic (`main.tex:580-585`). -/
public abbrev Tactical (Goal : Type u) (Event : Type v) (n : ℕ) :=
  (Fin n → Tactic Goal Event) → Tactic Goal Event

/-- A tactical is `α`-valid iff it preserves `α`-validity of tactics (`main.tex:583-585`). -/
public def IsValidTactical {Goal : Type u} {Event : Type v} {n : ℕ}
    (α : Achievement Event Goal) (c : Tactical Goal Event n) : Prop :=
  ∀ τs : Fin n → Tactic Goal Event, (∀ i, IsValidTactic α (τs i)) → IsValidTactic α (c τs)

/-- Characterization of `IsValidTactical`. -/
public theorem isValidTactical_iff {Goal : Type u} {Event : Type v} {n : ℕ}
    {α : Achievement Event Goal} {c : Tactical Goal Event n} :
    IsValidTactical α c ↔
      ∀ τs : Fin n → Tactic Goal Event,
        (∀ i, IsValidTactic α (τs i)) → IsValidTactic α (c τs) := Iff.rfl

/-- A tactical system is a collection of tactics and tacticals that are valid relative to an
achievement relation (`main.tex:589-591`). -/
@[ext]
public structure TacticalSystem (Goal : Type u) (Event : Type v) where
  /-- The underlying achievement relation `∝`. -/
  achievement : Achievement Event Goal
  /-- The collection of tactics in the system. -/
  tactics : Set (Tactic Goal Event)
  /-- The collection of tacticals (of arbitrary finite arity) in the system. -/
  tacticals : Set (Σ n : ℕ, Tactical Goal Event n)
  /-- Every tactic in the system is valid relative to `achievement`. -/
  tactics_valid : ∀ τ ∈ tactics, IsValidTactic achievement τ
  /-- Every tactical in the system preserves validity relative to `achievement`. -/
  tacticals_valid : ∀ c ∈ tacticals, IsValidTactical achievement c.2

/-- The inference rule induced by a procedure `π : List S →. S`, relating `ps` to `s` iff
`s ∈ π ps`. -/
public def Procedure.toRule {S : Type u} (π : Procedure S) : Rule S :=
  fun ps s ↦ s ∈ π ps

/-- Characterization of `Procedure.toRule`. -/
public theorem procedure_toRule_iff {S : Type u} {π : Procedure S} {ps : List S} {s : S} :
    π.toRule ps s ↔ s ∈ π ps := Iff.rfl

/-- The set of rules induced by all procedures produced by tactics of `T`. -/
public def TacticalSystem.procedureRules {Goal : Type u} {S : Type v}
    (T : TacticalSystem Goal S) : Set (Rule S) :=
  { r | ∃ τ ∈ T.tactics, ∃ g gs π, (gs, π) ∈ τ g ∧ r = π.toRule }

/-- Characterization of membership in `T.procedureRules`. -/
public theorem mem_procedureRules_iff {Goal : Type u} {S : Type v}
    {T : TacticalSystem Goal S} {r : Rule S} :
    r ∈ T.procedureRules ↔
      ∃ τ ∈ T.tactics, ∃ g gs π, (gs, π) ∈ τ g ∧ r = π.toRule := Iff.rfl

/-- An achievement relation of `T` (whose events are `L`-sequents) is an `L`-synthesizer for `T`
iff the procedures of `T` are the rules of `L` (`def:synthesizer`, `main.tex:643-645`). -/
public def IsSynthesizer {Goal : Type u} {S : Type v}
    (L : Calculus S) (T : TacticalSystem Goal S) : Prop :=
  T.procedureRules = L.rules

/-- Characterization of `IsSynthesizer`. -/
public theorem isSynthesizer_iff {Goal : Type u} {S : Type v}
    {L : Calculus S} {T : TacticalSystem Goal S} :
    IsSynthesizer L T ↔ T.procedureRules = L.rules := Iff.rfl

/-! ### Canonical Valid Tactics and Tacticals -/

/-- The identity procedure mapping a singleton event list `[e]` to `e`. -/
public def idProcedure {Event : Type v} : Procedure Event :=
  fun es ↦ match es with
    | [e] => Part.some e
    | _ => Part.none

/-- The identity tactic leaving a goal unchanged with the identity procedure. -/
public def idTactic {Goal : Type u} {Event : Type v} : Tactic Goal Event :=
  fun g ↦ Part.some ([g], idProcedure)

/-- The identity tactic is valid for every achievement relation. -/
public theorem idTactic_valid {Goal : Type u} {Event : Type v}
    (α : Achievement Event Goal) : IsValidTactic α (idTactic (Goal := Goal) (Event := Event)) := by
  intro g gs π hτ es hes
  simp only [idTactic, Part.mem_some_iff, Prod.mk.injEq] at hτ
  rcases hτ with ⟨rfl, rfl⟩
  cases hes with
  | cons he hnil =>
    cases hnil
    exact ⟨_, by simp [idProcedure], he⟩

/-- Split a list of events according to a list of subgoal-list lengths and apply the corresponding
procedures sequentially. -/
private def applyProcList {Event : Type v} :
    List (ℕ × Procedure Event) → List Event → Part (List Event)
  | [], [] => Part.some []
  | [], _ :: _ => Part.none
  | (k, π) :: rest, es =>
    if k ≤ es.length then
      (π (es.take k)).bind fun e ↦
        (applyProcList rest (es.drop k)).map fun es' ↦ e :: es'
    else
      Part.none

/-- Sequential list application of a list of tactics `τs` to a matching list of goals `gs`. -/
private def applyTacticList {Goal : Type u} {Event : Type v} :
    List (Tactic Goal Event) → List Goal →
      Part (List Goal × List (ℕ × Procedure Event))
  | [], [] => Part.some ([], [])
  | τ :: τs, g :: gs =>
    (τ g).bind fun ⟨sub, π⟩ ↦
      (applyTacticList τs gs).map fun ⟨subRest, procs⟩ ↦
        (sub ++ subRest, (sub.length, π) :: procs)
  | _, _ => Part.none

/-- Lemma connecting `applyProcList` with `List.Forall₂` achievement. -/
private theorem applyProcList_valid {Goal : Type u} {Event : Type v}
    {α : Achievement Event Goal} :
    ∀ {τs : List (Tactic Goal Event)} {gs : List Goal}
      {subs : List Goal} {procs : List (ℕ × Procedure Event)},
      (∀ τ ∈ τs, IsValidTactic α τ) →
      (subs, procs) ∈ applyTacticList τs gs →
      ∀ es, List.Forall₂ α es subs →
        ∃ es', es' ∈ applyProcList procs es ∧ List.Forall₂ α es' gs := by
  intro τs
  induction τs with
  | nil =>
    intro gs subs procs _ happ es hes
    cases gs with
    | nil =>
      simp only [applyTacticList, Part.mem_some_iff, Prod.mk.injEq] at happ
      rcases happ with ⟨rfl, rfl⟩
      cases hes
      exact ⟨[], by simp [applyProcList], .nil⟩
    | cons _ _ =>
      simp [applyTacticList] at happ
  | cons τ τs ih =>
    intro gs subs procs hval happ es hes
    cases gs with
    | nil => simp [applyTacticList] at happ
    | cons g gs =>
      simp only [applyTacticList, Part.mem_bind_iff, Part.mem_map_iff, Prod.exists] at happ
      rcases happ with ⟨sub, π, hτg, subRest, procsRest, hrest, hEq⟩
      rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have hlen : sub.length ≤ es.length := by
        have hEqLen := hes.length_eq
        simp only [List.length_append] at hEqLen
        omega
      have htake : List.Forall₂ α (es.take sub.length) sub := by
        rw [List.forall₂_iff_get] at hes ⊢
        refine ⟨by simp [hlen], fun i hi₁ hi₂ ↦ ?_⟩
        have hi : i < es.length := by omega
        have hi' : i < (sub ++ subRest).length := by simp; omega
        simpa [List.getElem_take, List.getElem_append_left hi₂] using hes.2 i hi hi'
      have hdrop : List.Forall₂ α (es.drop sub.length) subRest := by
        rw [List.forall₂_iff_get] at hes ⊢
        have hEqLen := hes.1
        simp only [List.length_append] at hEqLen
        refine ⟨by simp; omega, fun i hi₁ hi₂ ↦ ?_⟩
        have h1 : sub.length + i < es.length := by simp at hi₁; omega
        have h2 : sub.length + i < (sub ++ subRest).length := by simp; omega
        have hget := hes.2 (sub.length + i) h1 h2
        simpa [List.getElem_drop, List.getElem_append_right (Nat.le_add_right sub.length i)]
          using hget
      rcases hval τ (List.mem_cons_self ..) g sub π hτg (es.take sub.length) htake with
        ⟨e, he, hαe⟩
      rcases ih (fun τ' hτ' ↦ hval τ' (List.mem_cons_of_mem _ hτ')) hrest
          (es.drop sub.length) hdrop with
        ⟨es', hes', hαes'⟩
      refine ⟨e :: es', ?_, .cons hαe hαes'⟩
      simp only [applyProcList, hlen, ↓reduceIte, Part.mem_bind_iff, Part.mem_map_iff]
      exact ⟨e, he, es', hes', rfl⟩

/-- Binary sequential composition tactical (`THENL` generalized to per-subgoal tactics, matching
`τ_∧ ; τ_→` in `main.tex:624-628`): applies `τ₀` to a goal, then applies a list of tactics
pointwise to the resulting subgoals. -/
public def thenListTactical {Goal : Type u} {Event : Type v} (k : ℕ) :
    Tactical Goal Event (k + 1) :=
  fun τs g ↦
    (τs 0 g).bind fun ⟨gs, π₀⟩ ↦
      (applyTacticList (List.ofFn (fun i : Fin k ↦ τs i.succ)) gs).map fun ⟨subs, procs⟩ ↦
        (subs, fun es ↦ (applyProcList procs es).bind π₀)

/-- `thenListTactical` is a valid tactical for every achievement relation. -/
public theorem thenListTactical_valid {Goal : Type u} {Event : Type v} (k : ℕ)
    (α : Achievement Event Goal) : IsValidTactical α (thenListTactical (Goal := Goal)
      (Event := Event) k) := by
  intro τs hval g subs π hcomp es hes
  simp only [thenListTactical, Part.mem_bind_iff, Part.mem_map_iff, Prod.exists] at hcomp
  rcases hcomp with ⟨gs, π₀, hτ₀, subs', procs, happ, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  have hlistVal : ∀ τ ∈ List.ofFn (fun i : Fin k ↦ τs i.succ), IsValidTactic α τ := by
    intro τ hτ
    rcases List.mem_ofFn.mp hτ with ⟨i, rfl⟩
    exact hval i.succ
  rcases applyProcList_valid hlistVal happ es hes with ⟨es', hes', hαes'⟩
  rcases hval 0 g gs π₀ hτ₀ es' hαes' with ⟨e, he, hαe⟩
  exact ⟨e, Part.mem_bind_iff.mpr ⟨es', hes', he⟩, hαe⟩

/-- Standard binary sequential composition tactical (`THEN`, applying `τ₂` to every subgoal produced
by `τ₁`). -/
public def thenAllTactical {Goal : Type u} {Event : Type v} : Tactical Goal Event 2 :=
  fun τs g ↦
    (τs 0 g).bind fun ⟨gs, π₀⟩ ↦
      (applyTacticList (List.replicate gs.length (τs 1)) gs).map fun ⟨subs, procs⟩ ↦
        (subs, fun es ↦ (applyProcList procs es).bind π₀)

/-- `thenAllTactical` is a valid tactical for every achievement relation. -/
public theorem thenAllTactical_valid {Goal : Type u} {Event : Type v}
    (α : Achievement Event Goal) :
    IsValidTactical α (thenAllTactical (Goal := Goal) (Event := Event)) := by
  intro τs hval g subs π hcomp es hes
  simp only [thenAllTactical, Part.mem_bind_iff, Part.mem_map_iff, Prod.exists] at hcomp
  rcases hcomp with ⟨gs, π₀, hτ₀, subs', procs, happ, hEq⟩
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  have hlistVal : ∀ τ ∈ List.replicate gs.length (τs 1), IsValidTactic α τ := by
    intro τ hτ
    rw [List.mem_replicate] at hτ
    exact hτ.2 ▸ hval 1
  rcases applyProcList_valid hlistVal happ es hes with ⟨es', hes', hαes'⟩
  rcases hval 0 g gs π₀ hτ₀ es' hαes' with ⟨e, he, hαe⟩
  exact ⟨e, Part.mem_bind_iff.mpr ⟨es', hes', he⟩, hαe⟩

/-! ### Section 4.1–4.2 Concrete IPL Tactical Proof Examples (`main.tex:595-630`) -/

/-- The IPL achievement relation from Section 4.1 (`main.tex:601`):
`(Δ ▷ ψ) ∝ (Γ ▷ φ)` iff `φ = ψ`, every element of `Δ` lies in `Γ`, and `Δ ⊢ ψ` in `LJ`. -/
public def iplAchievement (Atom : Type u) :
    Achievement (IPLListSequent Atom) (IPLListSequent Atom) :=
  fun e g ↦ g.2 = e.2 ∧ (∀ x ∈ e.1, x ∈ g.1) ∧ LJProof e.1 (some e.2)

/-- Characterization of `iplAchievement`. -/
public theorem iplAchievement_iff {Atom : Type u} {Δ Γ : List (IPLFormula Atom)}
    {ψ φ : IPLFormula Atom} :
    iplAchievement Atom (Δ, ψ) (Γ, φ) ↔
      φ = ψ ∧ (∀ x ∈ Δ, x ∈ Γ) ∧ LJProof Δ (some ψ) := Iff.rfl

/-- Procedure justifying the conjunction tactic `τ_∧` (`main.tex:607, 618`). -/
public def iplProcAndI (Atom : Type u) : Procedure (IPLListSequent Atom) :=
  fun es ↦ match es with
    | [(Δ₁, φ), (Δ₂, ψ)] => Part.some (Δ₁ ++ Δ₂, .and φ ψ)
    | _ => Part.none

/-- Characterization of `iplProcAndI`. -/
public theorem mem_iplProcAndI_iff {Atom : Type u}
    {ps : List (IPLListSequent Atom)} {s : IPLListSequent Atom} :
    s ∈ iplProcAndI Atom ps ↔
      ∃ Δ₁ Δ₂ φ ψ, ps = [(Δ₁, φ), (Δ₂, ψ)] ∧ s = (Δ₁ ++ Δ₂, .and φ ψ) := by
  cases ps with
  | nil => simp [iplProcAndI]
  | cons p₁ rest =>
    cases rest with
    | nil => simp [iplProcAndI]
    | cons p₂ tail =>
      cases tail with
      | nil =>
        rcases p₁ with ⟨Δ₁, φ⟩
        rcases p₂ with ⟨Δ₂, ψ⟩
        simp [iplProcAndI]
      | cons _ _ => simp [iplProcAndI]

/-- The conjunction tactic `τ_∧` for IPL (`main.tex:607, 618`). -/
public def iplTacticAndI (Atom : Type u) :
    Tactic (IPLListSequent Atom) (IPLListSequent Atom) :=
  fun g ↦ match g with
    | (Γ, .and φ ψ) => Part.some ([(Γ, φ), (Γ, ψ)], iplProcAndI Atom)
    | _ => Part.none

/-- Action of `iplTacticAndI` on a conjunction goal. -/
public theorem mem_iplTacticAndI_and {Atom : Type u}
    (Γ : List (IPLFormula Atom)) (φ ψ : IPLFormula Atom) :
    ([(Γ, φ), (Γ, ψ)], iplProcAndI Atom) ∈ iplTacticAndI Atom (Γ, .and φ ψ) := by
  simp [iplTacticAndI]

/-- `τ_∧` is valid with respect to `iplAchievement` (`main.tex:605-608`). -/
public theorem iplTacticAndI_valid {Atom : Type u} :
    IsValidTactic (iplAchievement Atom) (iplTacticAndI Atom) := by
  intro g gs π hτ es hes
  rcases g with ⟨Γ, χ⟩
  cases χ with
  | atom _ | falsum | or _ _ | imp _ _ =>
    simp [iplTacticAndI] at hτ
  | and φ ψ =>
    simp only [iplTacticAndI, Part.mem_some_iff, Prod.mk.injEq] at hτ
    rcases hτ with ⟨rfl, rfl⟩
    cases hes with
    | @cons e₁ _ _ _ h₁ htail =>
      cases htail with
      | @cons e₂ _ _ _ h₂ hnil =>
        cases hnil
        rcases e₁ with ⟨Δ₁, φ'⟩
        rcases e₂ with ⟨Δ₂, ψ'⟩
        rcases h₁ with ⟨rfl, hsub₁, hprf₁⟩
        rcases h₂ with ⟨rfl, hsub₂, hprf₂⟩
        refine ⟨(Δ₁ ++ Δ₂, .and φ ψ), by simp [iplProcAndI], rfl, ?_, ?_⟩
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hsub₁ x h
          · exact hsub₂ x h
        · exact .andR
            (ljProof_weaken_subset (fun x hx ↦ List.mem_append_left _ hx) hprf₁)
            (ljProof_weaken_subset (fun x hx ↦ List.mem_append_right _ hx) hprf₂)

/-- Procedure justifying the implication tactic `τ_→` for antecedent formula `φ`
(`main.tex:622`). -/
public def iplProcImpI {Atom : Type u} [DecidableEq Atom] (φ : IPLFormula Atom) :
    Procedure (IPLListSequent Atom) :=
  fun es ↦ match es with
    | [(Δ, ψ)] => Part.some (Δ.filter (· != φ), .imp φ ψ)
    | _ => Part.none

/-- The implication tactic `τ_→` for IPL (`main.tex:622`). -/
public def iplTacticImpI (Atom : Type u) [DecidableEq Atom] :
    Tactic (IPLListSequent Atom) (IPLListSequent Atom) :=
  fun g ↦ match g with
    | (Γ, .imp φ ψ) => Part.some ([(φ :: Γ, ψ)], iplProcImpI φ)
    | _ => Part.none

/-- `τ_→` is valid with respect to `iplAchievement` (`main.tex:622`). -/
public theorem iplTacticImpI_valid {Atom : Type u} [DecidableEq Atom] :
    IsValidTactic (iplAchievement Atom) (iplTacticImpI Atom) := by
  intro g gs π hτ es hes
  rcases g with ⟨Γ, χ⟩
  cases χ with
  | atom _ | falsum | and _ _ | or _ _ =>
    simp [iplTacticImpI] at hτ
  | imp φ ψ =>
    simp only [iplTacticImpI, Part.mem_some_iff, Prod.mk.injEq] at hτ
    rcases hτ with ⟨rfl, rfl⟩
    cases hes with
    | @cons e₁ _ _ _ h₁ hnil =>
      cases hnil
      rcases e₁ with ⟨Δ, ψ'⟩
      rcases h₁ with ⟨rfl, hsub, hprf⟩
      refine ⟨(Δ.filter (· != φ), .imp φ ψ), by simp [iplProcImpI], rfl, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_filter, bne_iff_ne, ne_eq] at hx
        rcases List.mem_cons.mp (hsub x hx.1) with rfl | hxΓ
        · exact absurd rfl hx.2
        · exact hxΓ
      · refine .impR (ljProof_weaken_subset ?_ hprf)
        intro x hx
        by_cases hEq : x = φ
        · subst hEq
          exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (by simp [hx, hEq])

/-- The composite IPL tactic `τ_∧ ; τ_→` from Section 4.2 (`main.tex:626`), applying `τ_∧` and
then applying `id` to the first subgoal and `τ_→` to the second subgoal. -/
public def iplTacticAndImp (Atom : Type u) [DecidableEq Atom] :
    Tactic (IPLListSequent Atom) (IPLListSequent Atom) :=
  thenListTactical 2 fun i ↦ match i with
    | ⟨0, _⟩ => iplTacticAndI Atom
    | ⟨1, _⟩ => idTactic
    | ⟨2, _⟩ => iplTacticImpI Atom

/-- `τ_∧ ; τ_→` is valid with respect to `iplAchievement` (`main.tex:624-628`). -/
public theorem iplTacticAndImp_valid {Atom : Type u} [DecidableEq Atom] :
    IsValidTactic (iplAchievement Atom) (iplTacticAndImp Atom) := by
  apply thenListTactical_valid 2 (iplAchievement Atom)
  intro ⟨i, hi⟩
  match i with
  | 0 => exact iplTacticAndI_valid
  | 1 => exact idTactic_valid (iplAchievement Atom)
  | 2 => exact iplTacticImpI_valid
  | _ + 3 => omega

/-- `τ_∧ ; τ_→` maps `Γ ▷ χ ∧ (φ → ψ)` to the subgoal list `[Γ ▷ χ, (φ :: Γ) ▷ ψ]`
(`main.tex:626`). -/
public theorem iplTacticAndImp_subgoals {Atom : Type u} [DecidableEq Atom]
    (Γ : List (IPLFormula Atom)) (χ φ ψ : IPLFormula Atom) :
    ∃ π, ([(Γ, χ), (φ :: Γ, ψ)], π) ∈ iplTacticAndImp Atom (Γ, .and χ (.imp φ ψ)) := by
  refine ⟨fun es ↦ (applyProcList [(1, idProcedure), (1, iplProcImpI φ)] es).bind
    (iplProcAndI Atom), ?_⟩
  simp [iplTacticAndImp, thenListTactical, iplTacticAndI, idTactic, iplTacticImpI,
    applyTacticList, List.ofFn_succ]

end Papers.arxiv_2301_02302
