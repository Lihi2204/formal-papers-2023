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

public import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic

/-!
# Sequent Calculi and Consequence Relations

Formalization of Section 2 (`sec:logic`, `main.tex:179-255`) of
Alexander V. Gheorghiu and David J. Pym, *"Proof-theoretic Semantics and Tactical Proof"*
(`arXiv:2301.02302`).

## Main definitions

- `Consequence`: a consequence relation as a predicate on a type of sequents (`def:consequence`).
- `Rule`, `IsAxiomRule`: an inference rule relating a list of premises to a conclusion, and
  zero-premise axiom-rules (`def:rule`).
- `Calculus`: a set of rules containing at least one axiom-rule (`def:calculus`).
- `SequentTree`, `IsProof`, `Provable`: rooted proof trees and provability in a calculus
  (`def:proof`, `def:provability`).
- `IsSound`, `IsComplete`, `Characterizes`: soundness and completeness of a calculus with respect
  to a consequence relation (`def:snc`).
- `IsAdmissibleIn`, `IsAdmissibleFor`: admissibility of a rule in a calculus and for a
  consequence relation (`main.tex:254`).

## Main results

- `isSound_of_rules_admissible`: if every rule of a calculus `L` is admissible for a consequence
  relation `C`, then `L` is sound for `C`.
- `isAdmissibleFor_of_isSound_isComplete`: if `L` characterizes `C` (sound and complete), then
  every rule of `L` is admissible for `C`.
- `isAdmissibleIn_iff_isAdmissibleFor_provable`: admissibility in `L` coincides with preservation
  of `L`-provability.
- `sound_not_implies_rules_admissible`: counterexample showing that soundness of `L` for `C` alone
  does not imply admissibility of all rules of `L` for `C` (`main.tex:254`).
-/

public section

namespace Papers.arxiv_2301_02302

universe u

/-- A consequence relation is a predicate on a type of sequents (`def:consequence`). -/
public abbrev Consequence (Sequent : Type u) := Sequent → Prop

/-- An inference rule relates a list of premise sequents to a conclusion sequent (`def:rule`). -/
public abbrev Rule (Sequent : Type u) := List Sequent → Sequent → Prop

/-- A rule is an axiom-rule when it has no premises, i.e. holds only on the empty list of premises
(`def:rule`, `main.tex:222`). -/
public def IsAxiomRule {Sequent : Type u} (r : Rule Sequent) : Prop :=
  ∀ ps s, r ps s → ps = []

/-- Characterization of `IsAxiomRule`. -/
public theorem isAxiomRule_iff {Sequent : Type u} {r : Rule Sequent} :
    IsAxiomRule r ↔ ∀ ps s, r ps s → ps = [] := Iff.rfl

/-- A sequent calculus is a set of rules containing at least one axiom-rule (`def:calculus`). -/
@[ext]
public structure Calculus (Sequent : Type u) where
  /-- The rules belonging to the calculus. -/
  rules : Set (Rule Sequent)
  /-- Witness that the calculus contains at least one axiom-rule. -/
  hasAxiom : ∃ r ∈ rules, IsAxiomRule r

/-- A rooted tree of sequents (`def:proof`, `main.tex:231`). -/
public inductive SequentTree (Sequent : Type u) : Type u
  /-- A node labeled by conclusion `root` with immediate sub-trees `children`. -/
  | node (root : Sequent) (children : List (SequentTree Sequent))

/-- The root (conclusion) sequent of a sequent tree. -/
@[expose] public def SequentTree.root {Sequent : Type u} : SequentTree Sequent → Sequent
  | .node s _ => s

/-- The immediate sub-trees of a sequent tree. -/
@[expose] public def SequentTree.children {Sequent : Type u} :
    SequentTree Sequent → List (SequentTree Sequent)
  | .node _ ts => ts

/-- Inductive predicate characterizing `L`-proofs as rooted trees of sequents constructed from
zero-premise axiom-rules (base case) and rules of `L` (induction step) (`def:proof`). -/
public inductive IsProof {Sequent : Type u} (L : Calculus Sequent) : SequentTree Sequent → Prop
  /-- Base case: a single-node tree concluded by an axiom-rule of `L`. -/
  | base {r : Rule Sequent} {s : Sequent}
      (hr : r ∈ L.rules) (hax : IsAxiomRule r) (h : r [] s) :
      IsProof L (.node s [])
  /-- Induction step: applying a rule of `L` to the roots of immediate sub-proofs. -/
  | step {r : Rule Sequent} {s : Sequent} {ts : List (SequentTree Sequent)}
      (hr : r ∈ L.rules) (hsub : ∀ t ∈ ts, IsProof L t)
      (h : r (ts.map SequentTree.root) s) :
      IsProof L (.node s ts)

/-- A sequent is `L`-provable iff there exists an `L`-proof concluding it (`def:provability`). -/
public def Provable {Sequent : Type u} (L : Calculus Sequent) : Consequence Sequent :=
  fun s ↦ ∃ t : SequentTree Sequent, IsProof L t ∧ t.root = s

/-- Characterization of `Provable`. -/
public theorem provable_iff {Sequent : Type u} {L : Calculus Sequent} {s : Sequent} :
    Provable L s ↔ ∃ t : SequentTree Sequent, IsProof L t ∧ t.root = s := Iff.rfl

/-- A calculus `L` is sound for a consequence relation `C` iff every `L`-provable sequent satisfies
`C` (`def:snc`). -/
public def IsSound {Sequent : Type u} (L : Calculus Sequent) (C : Consequence Sequent) : Prop :=
  ∀ s, Provable L s → C s

/-- Characterization of `IsSound`. -/
public theorem isSound_iff {Sequent : Type u} {L : Calculus Sequent} {C : Consequence Sequent} :
    IsSound L C ↔ ∀ s, Provable L s → C s := Iff.rfl

/-- A calculus `L` is complete for a consequence relation `C` iff every sequent satisfying `C` is
`L`-provable (`def:snc`). -/
public def IsComplete {Sequent : Type u} (L : Calculus Sequent) (C : Consequence Sequent) : Prop :=
  ∀ s, C s → Provable L s

/-- Characterization of `IsComplete`. -/
public theorem isComplete_iff {Sequent : Type u} {L : Calculus Sequent} {C : Consequence Sequent} :
    IsComplete L C ↔ ∀ s, C s → Provable L s := Iff.rfl

/-- A calculus `L` characterizes a consequence relation `C` iff it is both sound and complete for
`C` (`main.tex:244`). -/
public def Characterizes {Sequent : Type u} (L : Calculus Sequent)
    (C : Consequence Sequent) : Prop :=
  IsSound L C ∧ IsComplete L C

/-- Characterization of `Characterizes`. -/
public theorem characterizes_iff {Sequent : Type u} {L : Calculus Sequent}
    {C : Consequence Sequent} :
    Characterizes L C ↔ IsSound L C ∧ IsComplete L C := Iff.rfl

/-- Extending a calculus `L` with an additional rule `r`. -/
public def Calculus.insertRule {Sequent : Type u} (L : Calculus Sequent)
    (r : Rule Sequent) : Calculus Sequent where
  rules := insert r L.rules
  hasAxiom :=
    let ⟨a, ha, hax⟩ := L.hasAxiom
    ⟨a, Or.inr ha, hax⟩

/-- The rules of `L.insertRule r` are `insert r L.rules`. -/
@[simp]
public theorem Calculus.rules_insertRule {Sequent : Type u} (L : Calculus Sequent)
    (r : Rule Sequent) : (L.insertRule r).rules = insert r L.rules := by rfl

/-- A rule `r` is admissible in a calculus `L` iff `L ∪ {r}` is sound with respect to
`L`-provability (`main.tex:254`). -/
public def IsAdmissibleIn {Sequent : Type u} (r : Rule Sequent) (L : Calculus Sequent) : Prop :=
  IsSound (L.insertRule r) (Provable L)

/-- Characterization of `IsAdmissibleIn`. -/
public theorem isAdmissibleIn_iff {Sequent : Type u} {r : Rule Sequent} {L : Calculus Sequent} :
    IsAdmissibleIn r L ↔ IsSound (L.insertRule r) (Provable L) := Iff.rfl

/-- A rule `r` is admissible for a consequence relation `C` iff it preserves `C` from premises to
conclusion (`main.tex:254`). -/
public def IsAdmissibleFor {Sequent : Type u} (r : Rule Sequent)
    (C : Consequence Sequent) : Prop :=
  ∀ ps s, r ps s → (∀ p ∈ ps, C p) → C s

/-- Characterization of `IsAdmissibleFor`. -/
public theorem isAdmissibleFor_iff {Sequent : Type u} {r : Rule Sequent}
    {C : Consequence Sequent} :
    IsAdmissibleFor r C ↔ ∀ ps s, r ps s → (∀ p ∈ ps, C p) → C s := Iff.rfl

/-- Every `L`-proof is preserved under adding a rule to `L`. -/
public theorem isProof_insertRule {Sequent : Type u} {L : Calculus Sequent} {r : Rule Sequent}
    {t : SequentTree Sequent} (ht : IsProof L t) : IsProof (L.insertRule r) t := by
  induction ht with
  | base hr hax h => exact .base (Or.inr hr) hax h
  | step hr _ h ih => exact .step (Or.inr hr) ih h

/-- Every `L`-provable sequent remains provable in `L ∪ {r}`. -/
public theorem provable_insertRule {Sequent : Type u} {L : Calculus Sequent} {r : Rule Sequent}
    {s : Sequent} (hs : Provable L s) : Provable (L.insertRule r) s :=
  let ⟨t, ht, hroot⟩ := hs
  ⟨t, isProof_insertRule ht, hroot⟩

/-- If `r ∈ L.rules`, then `r` preserves `Provable L`. -/
public theorem provable_of_rule {Sequent : Type u} {L : Calculus Sequent} {r : Rule Sequent}
    (hr : r ∈ L.rules) {ps : List Sequent} {s : Sequent}
    (hstep : r ps s) (hprems : ∀ p ∈ ps, Provable L p) : Provable L s := by
  have hbuild : ∀ l : List Sequent, (∀ p ∈ l, Provable L p) →
      ∃ ts : List (SequentTree Sequent),
        (∀ t ∈ ts, IsProof L t) ∧ ts.map SequentTree.root = l := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨[], by simp, rfl⟩
    | cons a as ih =>
      intro hl
      rcases hl a (by simp) with ⟨t, ht, hrt⟩
      rcases ih (fun p hp ↦ hl p (by simp [hp])) with ⟨ts, hts, hrts⟩
      refine ⟨t :: ts, ?_, ?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact ht
        · exact hts u hu'
      · simp [hrt, hrts]
  rcases hbuild ps hprems with ⟨ts, hts, hmap⟩
  refine ⟨.node s ts, .step hr hts ?_, rfl⟩
  rw [hmap]
  exact hstep

/-- If every rule in `L` is admissible for `C`, then `L` is sound for `C`. -/
public theorem isSound_of_rules_admissible {Sequent : Type u} {L : Calculus Sequent}
    {C : Consequence Sequent} (hadm : ∀ r ∈ L.rules, IsAdmissibleFor r C) :
    IsSound L C := by
  intro s ⟨t, ht, hroot⟩
  subst hroot
  induction ht with
  | base hr _ h =>
    exact hadm _ hr [] _ h (by simp)
  | step hr _ h ih =>
    apply hadm _ hr _ _ h
    intro p hp
    rcases List.mem_map.mp hp with ⟨u, hu, rfl⟩
    exact ih u hu

/-- If a calculus `L` is both sound and complete for `C`, then every rule of `L` is admissible for
`C` (sharp repair of the observation at `main.tex:254`). -/
public theorem isAdmissibleFor_of_isSound_isComplete {Sequent : Type u} {L : Calculus Sequent}
    {C : Consequence Sequent} (hsound : IsSound L C) (hcomp : IsComplete L C)
    {r : Rule Sequent} (hr : r ∈ L.rules) : IsAdmissibleFor r C := by
  intro ps s hstep hprems
  exact hsound s (provable_of_rule hr hstep (fun p hp ↦ hcomp p (hprems p hp)))

/-- Every rule of `L` is admissible for `L`-provability itself. -/
public theorem isAdmissibleFor_provable_of_mem {Sequent : Type u} {L : Calculus Sequent}
    {r : Rule Sequent} (hr : r ∈ L.rules) : IsAdmissibleFor r (Provable L) :=
  fun _ _ hstep hprems ↦ provable_of_rule hr hstep hprems

/-- A rule `r` is admissible in `L` iff `r` is admissible for `Provable L` (`main.tex:254`). -/
public theorem isAdmissibleIn_iff_isAdmissibleFor_provable {Sequent : Type u}
    {r : Rule Sequent} {L : Calculus Sequent} :
    IsAdmissibleIn r L ↔ IsAdmissibleFor r (Provable L) := by
  constructor
  · intro hadm ps s hstep hprems
    apply hadm s
    exact provable_of_rule (L := L.insertRule r) (Or.inl rfl) hstep
      (fun p hp ↦ provable_insertRule (hprems p hp))
  · intro hadm
    apply isSound_of_rules_admissible
    intro r' hr'
    rcases hr' with rfl | hr'
    · exact hadm
    · exact isAdmissibleFor_provable_of_mem hr'

/-- Counterexample to the inline observation at `main.tex:254` ("if `L` is sound for `⊢`, then it
is necessarily the case that all the rules in `L` are admissible for `⊢`"): on a three-element
sequent type `Fin 3`, there exist a consequence relation `C` and a calculus `L` that is sound for
`C` (and non-trivially proves at least one sequent) while containing a rule that is not admissible
for `C`. -/
public theorem sound_not_implies_rules_admissible :
    ∃ (C : Consequence (Fin 3)) (L : Calculus (Fin 3)),
      IsSound L C ∧ Provable L 2 ∧ ¬ C 1 ∧ ∃ r ∈ L.rules, ¬ IsAdmissibleFor r C := by
  let C : Consequence (Fin 3) := fun s ↦ s = 0 ∨ s = 2
  let axRule : Rule (Fin 3) := fun ps s ↦ ps = [] ∧ s = 2
  let badRule : Rule (Fin 3) := fun ps s ↦ ps = [0] ∧ s = 1
  let L : Calculus (Fin 3) := {
    rules := {axRule, badRule}
    hasAxiom := ⟨axRule, Or.inl rfl, fun _ _ h ↦ h.1⟩
  }
  have hprov_eq : ∀ t : SequentTree (Fin 3), IsProof L t → t.root = 2 := by
    intro t ht
    induction ht with
    | base hr _ h =>
      rcases hr with rfl | rfl
      · exact h.2
      · cases h.1
    | @step _ _ ts hr _ h ih =>
      rcases hr with rfl | rfl
      · exact h.2
      · rcases h with ⟨hmap, _⟩
        cases ts with
        | nil => simp at hmap
        | cons u us =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hu : u.root = 2 := ih u (by simp)
          rw [hmap.1] at hu
          exact absurd hu (by decide)
  refine ⟨C, L, ?_, ?_, ?_, badRule, Or.inr rfl, ?_⟩
  · intro s ⟨t, ht, hroot⟩
    rw [← hroot, hprov_eq t ht]
    exact Or.inr rfl
  · exact ⟨.node 2 [], .base (Or.inl rfl) (fun _ _ h ↦ h.1) ⟨rfl, rfl⟩, rfl⟩
  · decide
  · intro hadm
    have h1 : C 1 := hadm [0] 1 ⟨rfl, rfl⟩
      (by intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact Or.inl rfl)
    exact (by decide : ¬ C 1) h1

end Papers.arxiv_2301_02302
