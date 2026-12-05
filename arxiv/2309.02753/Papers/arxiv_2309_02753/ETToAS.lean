module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Zsolt Fazekas, Shinnosuke Seki,
   "Freezing 1-Tag Systems with States", arXiv:2309.02753, https://arxiv.org/abs/2309.02753,
   DOI: https://doi.org/10.4204/EPTCS.386.8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02753.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WithBot

/-!
# AS-Mode Simulation of ET-Mode Fr1TASS (Lemma 3)

This module formalizes Lemma 3 (AS simulates ET, `main.tex:128-133`) of Fazekas and Seki
(`arXiv:2309.02753`), together with a compiling counterexample showing why the state set must
be expanded beyond `(Q_1, q_1, F_1)` as written in `main.tex:129`.

## Main definitions

* `Fr1TASS.MarkedBlank`: Marked and unmarked copies of `Γ ∪ {⊥}` for tracking the start cell.
* `Fr1TASS.ETToASState`: Expanded state space tracking whether any non-blank symbol was read
  during the current sweep.
* `Fr1TASS.etToAS`: AS-mode Fr1TASS simulating any ET-mode Fr1TASS `A`.

## Main results

* `Fr1TASS.lemma_as_simulates_et_same_states_counterexample`: Counterexample showing `(Q_1, q_1,
  F_1)` cannot in general be preserved verbatim.
* `Fr1TASS.etToAS_langAS`, `Fr1TASS.lemma_as_simulates_et`: Exact simulation `L(B)_{AS} =
  L(A)_{ET}`.
* `Fr1TASS.isFr1TASSLang_of_isFr1TASSETLang`: Every ET-mode Fr1TASS language is an AS-mode
  Fr1TASS language.

## References

* S. Z. Fazekas, S. Seki, *Freezing 1-Tag Systems with States*, AFL 2023 / EPTCS 386 (2023),
  arXiv:2309.02753, DOI:10.4204/EPTCS.386.8.
-/

public section

namespace Papers.arxiv_2309_02753

namespace Fr1TASS

variable {α Γ Q : Type*}

/-- Counterexample to reusing `(Q_1, q_1, F_1)` verbatim in Lemma 3 (`main.tex:129`): an ET-mode
machine with `F_1 = ∅` can accept `⊤` (`Set.univ`), whereas any AS-mode machine with `F_1 = ∅`
rejects every non-empty word. -/
theorem lemma_as_simulates_et_same_states_counterexample :
    ∃ (A : Fr1TASS Unit Unit Unit),
      A.langET = ⊤ ∧
        ∀ (Γ₂ : Type) (B : Fr1TASS Unit Γ₂ Unit), B.accept = A.accept → B.langAS ≠ A.langET := by
  let A : Fr1TASS Unit Unit Unit :=
    { ord := inferInstance
      embed := Function.Embedding.refl Unit
      start := ()
      accept := ∅
      delta := fun _ _ => some ((), none)
      freezing := fun _ _ _ _ h => by simp at h
      acceptEmpty := false }
  refine ⟨A, ?_, ?_⟩
  · refine Language.ext fun w => iff_of_true ?_ trivial
    rw [mem_langET, acceptsET_iff]
    refine ⟨(), ?_⟩
    induction w with
    | nil => exact .refl
    | cons _ rest ih =>
      have hstep : A.Step (A.initial (() :: rest)) (A.initial rest) :=
        step_of_erase (q' := ()) rfl
      exact Relation.ReflTransGen.head hstep ih
  · intro Γ₂ B hacc hEq
    have hmem : ([()] : List Unit) ∈ B.langAS := by
      rw [hEq, mem_langET, acceptsET_iff]
      exact ⟨(), Relation.ReflTransGen.single (step_of_erase (q' := ()) rfl)⟩
    rw [mem_langAS, acceptsAS_iff] at hmem
    rcases hmem with ⟨hnil, _⟩ | ⟨qf, hqf, _, _⟩
    · simp at hnil
    · rw [hacc] at hqf
      exact hqf

/-- Tape alphabet for the AS-mode simulation of an ET-mode machine: unmarked and marked copies
of `Γ ∪ {⊥}`, ordered `markedBlank < marked a < unmarkedBlank < unmarked a` (`main.tex:132`). -/
inductive MarkedBlank (Γ : Type*) where
  | markedBlank
  | marked (a : Γ)
  | unmarkedBlank
  | unmarked (a : Γ)
  deriving DecidableEq

/-- Control states for the AS-mode simulation of an ET-mode machine (`main.tex:132`): an initial
state marking the first cell, two copies `(q, sawNonBlank)` of `Q`, and a fresh accepting state. -/
inductive ETToASState (Q : Type*) where
  | init
  | run (q : Q) (sawNonBlank : Bool)
  | acc
  deriving DecidableEq

private def markedBlankEquiv (Γ : Type*) : MarkedBlank Γ ≃ (Unit ⊕ Γ) ⊕ (Unit ⊕ Γ) where
  toFun
    | .markedBlank => Sum.inl (Sum.inl ())
    | .marked a => Sum.inl (Sum.inr a)
    | .unmarkedBlank => Sum.inr (Sum.inl ())
    | .unmarked a => Sum.inr (Sum.inr a)
  invFun
    | Sum.inl (Sum.inl ()) => .markedBlank
    | Sum.inl (Sum.inr a) => .marked a
    | Sum.inr (Sum.inl ()) => .unmarkedBlank
    | Sum.inr (Sum.inr a) => .unmarked a
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (⟨⟩ | a) | (⟨⟩ | a) <;> rfl

private def etToASStateEquiv (Q : Type*) : ETToASState Q ≃ Option (Option (Q × Bool)) where
  toFun
    | .init => none
    | .acc => some none
    | .run q b => some (some (q, b))
  invFun
    | none => .init
    | some none => .acc
    | some (some (q, b)) => .run q b
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | ⟨q, b⟩ <;> rfl

instance [Finite Γ] : Finite (MarkedBlank Γ) :=
  Finite.of_equiv _ (markedBlankEquiv Γ).symm

instance [Finite Q] : Finite (ETToASState Q) :=
  Finite.of_equiv _ (etToASStateEquiv Q).symm

private def mbToLex : MarkedBlank Γ → Bool ×ₗ WithBot Γ
  | .markedBlank => toLex (false, ⊥)
  | .marked a => toLex (false, (a : WithBot Γ))
  | .unmarkedBlank => toLex (true, ⊥)
  | .unmarked a => toLex (true, (a : WithBot Γ))

private theorem mbToLex_injective : Function.Injective (mbToLex (Γ := Γ)) := by
  intro x y h
  cases x <;> cases y <;> simp [mbToLex] at h <;> simp [h]

/-- Linear order on `MarkedBlank Γ`: `markedBlank < marked a < unmarkedBlank < unmarked a`,
respecting `ord` inside both `marked` and `unmarked`. -/
@[instance_reducible]
private def markedBlankLinearOrder (ord : LinearOrder Γ) : LinearOrder (MarkedBlank Γ) :=
  let : LinearOrder Γ := ord
  LinearOrder.lift' mbToLex mbToLex_injective

private theorem mb_le_iff (ord : LinearOrder Γ) (x y : MarkedBlank Γ) :
    (markedBlankLinearOrder ord).le x y ↔
      let : LinearOrder Γ := ord
      mbToLex x ≤ mbToLex y :=
  Iff.rfl

/-- AS-mode Fr1TASS simulating an ET-mode Fr1TASS `A` (`main.tex:132`). -/
def etToAS (A : Fr1TASS α Γ Q) : Fr1TASS α (MarkedBlank Γ) (ETToASState Q) where
  ord := markedBlankLinearOrder A.ord
  embed := A.embed.trans ⟨MarkedBlank.unmarked, fun _ _ h => MarkedBlank.unmarked.inj h⟩
  start := .init
  accept := {.acc}
  delta s x :=
    match s, x with
    | .init, .unmarked a =>
      match A.delta A.start a with
      | none => none
      | some (q', none) => some (.run q' false, some .markedBlank)
      | some (q', some b) => some (.run q' false, some (.marked b))
    | .run q _, .unmarked a =>
      match A.delta q a with
      | none => none
      | some (q', none) => some (.run q' true, some .unmarkedBlank)
      | some (q', some b) => some (.run q' true, some (.unmarked b))
    | .run q saw, .unmarkedBlank => some (.run q saw, some .unmarkedBlank)
    | .run q _, .marked a =>
      match A.delta q a with
      | none => none
      | some (q', none) => some (.run q' false, some .markedBlank)
      | some (q', some b) => some (.run q' false, some (.marked b))
    | .run _ false, .markedBlank => some (.acc, some .markedBlank)
    | .run q true, .markedBlank => some (.run q false, some .markedBlank)
    | _, _ => none
  freezing := by
    let : LinearOrder Γ := A.ord
    intro s x s' y h
    rw [mb_le_iff]
    cases s with
    | init =>
      cases x with
      | unmarked a =>
        cases hd : A.delta A.start a with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨q', ob⟩
          cases ob with
          | none =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inl Bool.false_lt_true)
          | some b =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inl Bool.false_lt_true)
      | _ => simp at h
    | acc => simp at h
    | run q saw =>
      cases x with
      | unmarked a =>
        cases hd : A.delta q a with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨q', ob⟩
          cases ob with
          | none =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, bot_le⟩)
          | some b =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr
              (Or.inr ⟨rfl, WithBot.coe_le_coe.mpr (A.freezing q a q' b hd)⟩)
      | unmarkedBlank =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        exact le_rfl
      | marked a =>
        cases hd : A.delta q a with
        | none => simp [hd] at h
        | some p =>
          rcases p with ⟨q', ob⟩
          cases ob with
          | none =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr (Or.inr ⟨rfl, bot_le⟩)
          | some b =>
            simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨_, rfl⟩
            exact Prod.Lex.toLex_le_toLex.mpr
              (Or.inr ⟨rfl, WithBot.coe_le_coe.mpr (A.freezing q a q' b hd)⟩)
      | markedBlank =>
        cases saw <;>
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          exact le_rfl
  acceptEmpty := true

private def mbIsMarked : MarkedBlank Γ → Bool
  | .markedBlank | .marked _ => true
  | .unmarkedBlank | .unmarked _ => false

private def mbIsNonBlank : MarkedBlank Γ → Bool
  | .marked _ | .unmarked _ => true
  | .markedBlank | .unmarkedBlank => false

private def mbToOrig (u : List (MarkedBlank Γ)) : List Γ :=
  u.filterMap fun
    | .marked a | .unmarked a => some a
    | .markedBlank | .unmarkedBlank => none

private theorem mbToOrig_append (u v : List (MarkedBlank Γ)) :
    mbToOrig (u ++ v) = mbToOrig u ++ mbToOrig v := by
  simp [mbToOrig, List.filterMap_append]

private theorem mbToOrig_map_unmarked (u : List Γ) :
    mbToOrig (u.map MarkedBlank.unmarked) = u := by
  induction u with
  | nil => rfl
  | cons a rest _ => simp [mbToOrig]

/-- Structural invariant for `etToAS` configurations in state `.run q saw`:
exactly one marked cell appears on the tape, and if `saw = false`, every cell behind the marked
cell (already passed in the current sweep since leaving the marked cell) is blank. -/
private def ETToASInv (u : List (MarkedBlank Γ)) (saw : Bool) : Prop :=
  ∃ pre m suf,
    u = pre ++ m :: suf ∧
    (∀ x ∈ pre, mbIsMarked x = false) ∧
    mbIsMarked m = true ∧
    (∀ x ∈ suf, mbIsMarked x = false) ∧
    (saw = false → ∀ x ∈ suf, mbIsNonBlank x = false)

private theorem etToASInv_not_marked_head {u : List (MarkedBlank Γ)} {x : MarkedBlank Γ}
    {saw : Bool} (hinv : ETToASInv (x :: u) saw) (hxm : mbIsMarked x = true) :
    (∀ y ∈ u, mbIsMarked y = false) ∧ (saw = false → ∀ y ∈ u, mbIsNonBlank y = false) := by
  rcases hinv with ⟨pre, m, suf, heq, hpre, hm, hsuf, hsaw⟩
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hsuf, hsaw⟩
  | cons p ps =>
    simp only [List.cons_append, List.cons.injEq] at heq
    rcases heq with ⟨rfl, _⟩
    have hfalse := hpre x (List.mem_cons_self ..)
    simp [hfalse] at hxm

private theorem etToAS_sound_aux {A : Fr1TASS α Γ Q} {w : List α} {n : ℕ}
    {c : Config (ETToASState Q) (MarkedBlank Γ)}
    (hrun : A.etToAS.run n (A.etToAS.initial w) = some c) :
    (n = 0 ∧ c = A.etToAS.initial w) ∨
    (∃ q saw, c.state = .run q saw ∧ ETToASInv c.tape saw ∧
      A.Steps (A.initial w) ⟨q, mbToOrig c.tape⟩) ∨
    (c.state = .acc ∧ A.AcceptsET w) := by
  induction n generalizing c with
  | zero =>
    simp only [run_zero, Option.some.injEq] at hrun
    exact Or.inl ⟨rfl, hrun.symm⟩
  | succ n ih =>
    rw [run_succ'] at hrun
    cases hr : A.etToAS.run n (A.etToAS.initial w) with
    | none => simp [hr] at hrun
    | some c₀ =>
      simp only [hr, Option.bind_some] at hrun
      rcases ih hr with ⟨rfl, rfl⟩ | ⟨q, saw, hst, hinv, hsteps⟩ | ⟨hacc, _⟩
      · cases w with
        | nil => simp [initial_eq, step?_nil] at hrun
        | cons a₀ rest =>
          have hinit_eq : A.etToAS.initial (a₀ :: rest) =
              ⟨.init, MarkedBlank.unmarked (A.embed a₀) ::
                (rest.map A.embed).map MarkedBlank.unmarked⟩ := by
            simp only [initial_eq, etToAS, List.map_cons, List.map_map]
            rfl
          rw [hinit_eq] at hrun
          simp only [step?_cons, etToAS] at hrun
          cases hda : A.delta A.start (A.embed a₀) with
          | none => simp [hda] at hrun
          | some p =>
            rcases p with ⟨q', ob⟩
            cases ob with
            | none =>
              simp only [hda, Option.some.injEq] at hrun
              subst hrun
              right; left
              refine ⟨q', false, rfl, ?_, ?_⟩
              · refine ⟨(rest.map A.embed).map MarkedBlank.unmarked, .markedBlank, [],
                  rfl, ?_, rfl, by simp, by simp⟩
                intro x hx
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                rfl
              · have horig : mbToOrig ((rest.map A.embed).map MarkedBlank.unmarked ++
                    [.markedBlank]) = rest.map A.embed := by
                  rw [mbToOrig_append, mbToOrig_map_unmarked]
                  simp [mbToOrig]
                rw [horig]
                exact Relation.ReflTransGen.single (step_of_erase hda)
            | some b =>
              simp only [hda, Option.some.injEq] at hrun
              subst hrun
              right; left
              refine ⟨q', false, rfl, ?_, ?_⟩
              · refine ⟨(rest.map A.embed).map MarkedBlank.unmarked, .marked b, [],
                  rfl, ?_, rfl, by simp, by simp⟩
                intro x hx
                rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
                rfl
              · have horig : mbToOrig ((rest.map A.embed).map MarkedBlank.unmarked ++
                    [.marked b]) = rest.map A.embed ++ [b] := by
                  rw [mbToOrig_append, mbToOrig_map_unmarked]
                  simp [mbToOrig]
                rw [horig]
                exact Relation.ReflTransGen.single (step_of_write hda)
      · rcases c₀ with ⟨s₀, tape₀⟩
        dsimp only at hst hinv hsteps
        subst hst
        cases tape₀ with
        | nil => simp [step?_nil] at hrun
        | cons x tail =>
          cases x with
          | unmarked a =>
            simp only [step?_cons, etToAS] at hrun
            cases hda : A.delta q a with
            | none => simp [hda] at hrun
            | some p =>
              rcases p with ⟨q', ob⟩
              rcases hinv with ⟨pre, m, suf, heq, hpre, hm, hsuf, _⟩
              cases pre with
              | nil =>
                simp only [List.nil_append, List.cons.injEq] at heq
                rcases heq with ⟨rfl, _⟩
                simp [mbIsMarked] at hm
              | cons p₀ ps =>
                simp only [List.cons_append, List.cons.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                cases ob with
                | none =>
                  simp only [hda, Option.some.injEq] at hrun
                  subst hrun
                  right; left
                  refine ⟨q', true, rfl, ?_, ?_⟩
                  · refine ⟨ps, m, suf ++ [.unmarkedBlank], by simp [List.append_assoc],
                      fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, by simp⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hy | hy
                    · exact hsuf y hy
                    · simp only [List.mem_singleton] at hy; subst hy; rfl
                  · have horig : mbToOrig ((ps ++ m :: suf) ++ [.unmarkedBlank]) =
                        mbToOrig (ps ++ m :: suf) := by
                      rw [mbToOrig_append]; simp [mbToOrig]
                    rw [horig]
                    exact hsteps.tail (step_of_erase hda)
                | some b =>
                  simp only [hda, Option.some.injEq] at hrun
                  subst hrun
                  right; left
                  refine ⟨q', true, rfl, ?_, ?_⟩
                  · refine ⟨ps, m, suf ++ [.unmarked b], by simp [List.append_assoc],
                      fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, by simp⟩
                    intro y hy
                    rcases List.mem_append.mp hy with hy | hy
                    · exact hsuf y hy
                    · simp only [List.mem_singleton] at hy; subst hy; rfl
                  · have horig : mbToOrig ((ps ++ m :: suf) ++ [.unmarked b]) =
                        mbToOrig (ps ++ m :: suf) ++ [b] := by
                      rw [mbToOrig_append]; simp [mbToOrig]
                    rw [horig]
                    exact hsteps.tail (step_of_write hda)
          | unmarkedBlank =>
            simp only [step?_cons, etToAS, Option.some.injEq] at hrun
            subst hrun
            rcases hinv with ⟨pre, m, suf, heq, hpre, hm, hsuf, hsaw⟩
            cases pre with
            | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, _⟩
              simp [mbIsMarked] at hm
            | cons p₀ ps =>
              simp only [List.cons_append, List.cons.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              right; left
              refine ⟨q, saw, rfl, ?_, ?_⟩
              · refine ⟨ps, m, suf ++ [.unmarkedBlank], by simp [List.append_assoc],
                  fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, ?_⟩
                · intro y hy
                  rcases List.mem_append.mp hy with hy | hy
                  · exact hsuf y hy
                  · simp only [List.mem_singleton] at hy; subst hy; rfl
                · intro hsf y hy
                  rcases List.mem_append.mp hy with hy | hy
                  · exact hsaw hsf y hy
                  · simp only [List.mem_singleton] at hy; subst hy; rfl
              · have horig : mbToOrig ((ps ++ m :: suf) ++ [.unmarkedBlank]) =
                    mbToOrig (.unmarkedBlank :: (ps ++ m :: suf)) := by
                  rw [mbToOrig_append]; simp [mbToOrig]
                rw [horig]
                exact hsteps
          | marked a =>
            have ⟨htail_unm, _⟩ := etToASInv_not_marked_head hinv rfl
            simp only [step?_cons, etToAS] at hrun
            cases hda : A.delta q a with
            | none => simp [hda] at hrun
            | some p =>
              rcases p with ⟨q', ob⟩
              cases ob with
              | none =>
                simp only [hda, Option.some.injEq] at hrun
                subst hrun
                right; left
                refine ⟨q', false, rfl,
                  ⟨tail, .markedBlank, [], rfl, htail_unm, rfl, by simp, by simp⟩, ?_⟩
                have horig : mbToOrig (tail ++ [.markedBlank]) = mbToOrig tail := by
                  rw [mbToOrig_append]; simp [mbToOrig]
                rw [horig]
                exact hsteps.tail (step_of_erase hda)
              | some b =>
                simp only [hda, Option.some.injEq] at hrun
                subst hrun
                right; left
                refine ⟨q', false, rfl,
                  ⟨tail, .marked b, [], rfl, htail_unm, rfl, by simp, by simp⟩, ?_⟩
                have horig : mbToOrig (tail ++ [.marked b]) = mbToOrig tail ++ [b] := by
                  rw [mbToOrig_append]; simp [mbToOrig]
                rw [horig]
                exact hsteps.tail (step_of_write hda)
          | markedBlank =>
            have ⟨htail_unm, htail_blank⟩ := etToASInv_not_marked_head hinv rfl
            cases saw with
            | false =>
              simp only [step?_cons, etToAS, Option.some.injEq] at hrun
              subst hrun
              right; right
              refine ⟨rfl, ?_⟩
              rw [acceptsET_iff]
              refine ⟨q, ?_⟩
              have horig : mbToOrig (.markedBlank :: tail) = [] := by
                change mbToOrig tail = []
                rw [mbToOrig, List.filterMap_eq_nil_iff]
                intro y hy
                have hnb := htail_blank rfl y hy
                cases y with
                | marked _ => simp [mbIsNonBlank] at hnb
                | unmarked _ => simp [mbIsNonBlank] at hnb
                | markedBlank => rfl
                | unmarkedBlank => rfl
              rw [horig] at hsteps
              exact hsteps
            | true =>
              simp only [step?_cons, etToAS, Option.some.injEq] at hrun
              subst hrun
              right; left
              refine ⟨q, false, rfl,
                ⟨tail, .markedBlank, [], rfl, htail_unm, rfl, by simp, by simp⟩, ?_⟩
              have horig : mbToOrig (tail ++ [.markedBlank]) =
                  mbToOrig (.markedBlank :: tail) := by
                rw [mbToOrig_append]; simp [mbToOrig]
              rw [horig]
              exact hsteps
      · rcases c₀ with ⟨s₀, tape₀⟩
        dsimp only at hacc
        subst hacc
        cases tape₀ <;> simp [step?_nil, step?_cons, etToAS] at hrun

private theorem etToAS_skip_unmarkedBlanks (A : Fr1TASS α Γ Q) (q : Q) (saw : Bool)
    (k : ℕ) (tail : List (MarkedBlank Γ)) :
    A.etToAS.Steps ⟨.run q saw, List.replicate k .unmarkedBlank ++ tail⟩
      ⟨.run q saw, tail ++ List.replicate k .unmarkedBlank⟩ := by
  induction k generalizing tail with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ k ih =>
    have hstep : A.etToAS.Step
        ⟨.run q saw, .unmarkedBlank :: (List.replicate k .unmarkedBlank ++ tail)⟩
        ⟨.run q saw, (List.replicate k .unmarkedBlank ++ tail) ++ [.unmarkedBlank]⟩ :=
      step_of_write (q' := ETToASState.run q saw) (b := MarkedBlank.unmarkedBlank) rfl
    have h1 : A.etToAS.Step
        ⟨.run q saw, List.replicate (k + 1) .unmarkedBlank ++ tail⟩
        ⟨.run q saw, List.replicate k .unmarkedBlank ++ (tail ++ [.unmarkedBlank])⟩ := by
      simpa [List.replicate_succ, List.append_assoc] using hstep
    have h2 := ih (tail ++ [.unmarkedBlank])
    have h3 : (tail ++ [.unmarkedBlank]) ++ List.replicate k .unmarkedBlank =
        tail ++ List.replicate (k + 1) .unmarkedBlank := by
      simp [List.replicate_succ, List.append_assoc]
    exact Relation.ReflTransGen.head h1 (h3 ▸ h2)

private theorem replicate_unmarkedBlank_of_all_unmarked_blank {l : List (MarkedBlank Γ)}
    (hm : ∀ x ∈ l, mbIsMarked x = false) (hnb : ∀ x ∈ l, mbIsNonBlank x = false) :
    l = List.replicate l.length .unmarkedBlank := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = .unmarkedBlank := by
      have h1 := hm x (List.mem_cons_self ..)
      have h2 := hnb x (List.mem_cons_self ..)
      cases x <;> simp [mbIsMarked, mbIsNonBlank] at h1 h2 ⊢
    subst hx
    simp only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
    exact ih (fun y hy => hm y (List.mem_cons_of_mem _ hy))
      (fun y hy => hnb y (List.mem_cons_of_mem _ hy))

private theorem etToAS_complete_from_empty {A : Fr1TASS α Γ Q} {q : Q} {saw : Bool}
    {u : List (MarkedBlank Γ)} (hinv : ETToASInv u saw) (hempty : mbToOrig u = []) :
    ∃ v, A.etToAS.Steps ⟨.run q saw, u⟩ ⟨.acc, v⟩ := by
  have hall_nb : ∀ x ∈ u, mbIsNonBlank x = false := by
    intro x hx
    rw [mbToOrig, List.filterMap_eq_nil_iff] at hempty
    have h := hempty x hx
    cases x <;> simp [mbIsNonBlank] at h ⊢
  rcases hinv with ⟨pre, m, suf, rfl, hpre, hm, hsuf, _⟩
  have hm_eq : m = .markedBlank := by
    have h1 := hall_nb m (by simp)
    cases m <;> simp [mbIsMarked, mbIsNonBlank] at hm h1 ⊢
  subst hm_eq
  have hpre_rep : pre = List.replicate pre.length .unmarkedBlank :=
    replicate_unmarkedBlank_of_all_unmarked_blank hpre (fun y hy => hall_nb y (by simp [hy]))
  have hsuf_rep : suf = List.replicate suf.length .unmarkedBlank :=
    replicate_unmarkedBlank_of_all_unmarked_blank hsuf (fun y hy => hall_nb y (by simp [hy]))
  have h1 : A.etToAS.Steps ⟨.run q saw, pre ++ .markedBlank :: suf⟩
      ⟨.run q saw, .markedBlank :: (suf ++ pre)⟩ := by
    rw [hpre_rep]
    simpa [List.cons_append] using
      etToAS_skip_unmarkedBlanks A q saw pre.length (.markedBlank :: suf)
  cases saw with
  | false =>
    have h2 : A.etToAS.Step ⟨.run q false, .markedBlank :: (suf ++ pre)⟩
        ⟨.acc, (suf ++ pre) ++ [.markedBlank]⟩ :=
      step_of_write (q' := ETToASState.acc) (b := MarkedBlank.markedBlank) rfl
    exact ⟨(suf ++ pre) ++ [.markedBlank], h1.tail h2⟩
  | true =>
    have h2 : A.etToAS.Step ⟨.run q true, .markedBlank :: (suf ++ pre)⟩
        ⟨.run q false, (suf ++ pre) ++ [.markedBlank]⟩ :=
      step_of_write (q' := ETToASState.run q false) (b := MarkedBlank.markedBlank) rfl
    have hsp : suf ++ pre = List.replicate (suf.length + pre.length) .unmarkedBlank := by
      rw [List.replicate_add, ← hsuf_rep, ← hpre_rep]
    have h3 : A.etToAS.Steps ⟨.run q false, (suf ++ pre) ++ [.markedBlank]⟩
        ⟨.run q false, .markedBlank :: (suf ++ pre)⟩ := by
      rw [hsp]
      simpa using
        etToAS_skip_unmarkedBlanks A q false (suf.length + pre.length) [.markedBlank]
    have h4 : A.etToAS.Step ⟨.run q false, .markedBlank :: (suf ++ pre)⟩
        ⟨.acc, (suf ++ pre) ++ [.markedBlank]⟩ :=
      step_of_write (q' := ETToASState.acc) (b := MarkedBlank.markedBlank) rfl
    exact ⟨(suf ++ pre) ++ [.markedBlank], ((h1.tail h2).trans h3).tail h4⟩

private theorem split_first_nonBlank {u : List (MarkedBlank Γ)} {a : Γ} {rest : List Γ}
    (h : mbToOrig u = a :: rest) :
    ∃ (blanks : List (MarkedBlank Γ)) (x : MarkedBlank Γ) (tail : List (MarkedBlank Γ)),
      u = blanks ++ x :: tail ∧
      (∀ y ∈ blanks, mbIsNonBlank y = false) ∧
      (x = .marked a ∨ x = .unmarked a) ∧
      mbToOrig tail = rest := by
  induction u with
  | nil => simp [mbToOrig] at h
  | cons y ys ih =>
    cases y with
    | marked b =>
      have h' : b :: mbToOrig ys = a :: rest := h
      rcases List.cons.inj h' with ⟨rfl, rfl⟩
      exact ⟨[], .marked b, ys, rfl, by simp, Or.inl rfl, rfl⟩
    | unmarked b =>
      have h' : b :: mbToOrig ys = a :: rest := h
      rcases List.cons.inj h' with ⟨rfl, rfl⟩
      exact ⟨[], .unmarked b, ys, rfl, by simp, Or.inr rfl, rfl⟩
    | markedBlank =>
      have h' : mbToOrig ys = a :: rest := h
      obtain ⟨blanks, x, tail, rfl, hbl, hx, htail⟩ := ih h'
      refine ⟨.markedBlank :: blanks, x, tail, rfl, ?_, hx, htail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact hbl z hz
    | unmarkedBlank =>
      have h' : mbToOrig ys = a :: rest := h
      obtain ⟨blanks, x, tail, rfl, hbl, hx, htail⟩ := ih h'
      refine ⟨.unmarkedBlank :: blanks, x, tail, rfl, ?_, hx, htail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · rfl
      · exact hbl z hz

private theorem etToAS_skip_blanks {A : Fr1TASS α Γ Q} {q : Q} {saw : Bool}
    {blanks tail : List (MarkedBlank Γ)} {x : MarkedBlank Γ}
    (hinv : ETToASInv (blanks ++ x :: tail) saw)
    (hbl : ∀ y ∈ blanks, mbIsNonBlank y = false)
    (hx : mbIsNonBlank x = true) :
    ∃ saw', A.etToAS.Steps ⟨.run q saw, blanks ++ x :: tail⟩
        ⟨.run q saw', x :: (tail ++ blanks)⟩ ∧
      ETToASInv (x :: (tail ++ blanks)) saw' := by
  induction blanks generalizing saw tail with
  | nil => exact ⟨saw, by simpa using Relation.ReflTransGen.refl, by simpa using hinv⟩
  | cons b bs ih =>
    have hb_nb : mbIsNonBlank b = false := hbl b (List.mem_cons_self ..)
    have hbs_nb : ∀ y ∈ bs, mbIsNonBlank y = false :=
      fun y hy => hbl y (List.mem_cons_of_mem _ hy)
    cases b with
    | marked _ => simp [mbIsNonBlank] at hb_nb
    | unmarked _ => simp [mbIsNonBlank] at hb_nb
    | unmarkedBlank =>
      have hstep : A.etToAS.Step ⟨.run q saw, .unmarkedBlank :: (bs ++ x :: tail)⟩
          ⟨.run q saw, bs ++ x :: (tail ++ [.unmarkedBlank])⟩ := by
        simpa [List.append_assoc] using
          (step_of_write (M := A.etToAS) (q := .run q saw) (q' := .run q saw)
            (a := .unmarkedBlank) (b := .unmarkedBlank) (rest := bs ++ x :: tail) rfl)
      have hinv' : ETToASInv (bs ++ x :: (tail ++ [.unmarkedBlank])) saw := by
        rcases hinv with ⟨pre, m, suf, heq, hpre, hm, hsuf, hsaw⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          simp [mbIsMarked] at hm
        | cons p₀ ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, heq'⟩
          refine ⟨ps, m, suf ++ [.unmarkedBlank], ?_,
            fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, ?_⟩
          · have := congrArg (· ++ [.unmarkedBlank]) heq'
            simpa [List.append_assoc] using this
          · intro y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hsuf y hy
            · simp only [List.mem_singleton] at hy; subst hy; rfl
          · intro hsf y hy
            rcases List.mem_append.mp hy with hy | hy
            · exact hsaw hsf y hy
            · simp only [List.mem_singleton] at hy; subst hy; rfl
      obtain ⟨saw', hsteps', hinv''⟩ := ih hinv' hbs_nb
      refine ⟨saw', Relation.ReflTransGen.head hstep ?_, ?_⟩
      · simpa [List.append_assoc] using hsteps'
      · simpa [List.append_assoc] using hinv''
    | markedBlank =>
      have ⟨hrest_unm, hrest_nb⟩ := etToASInv_not_marked_head hinv rfl
      cases saw with
      | false =>
        have hbad := hrest_nb rfl x (by simp)
        simp [hx] at hbad
      | true =>
        have hstep : A.etToAS.Step ⟨.run q true, .markedBlank :: (bs ++ x :: tail)⟩
            ⟨.run q false, bs ++ x :: (tail ++ [.markedBlank])⟩ := by
          simpa [List.append_assoc] using
            (step_of_write (M := A.etToAS) (q := .run q true) (q' := .run q false)
              (a := .markedBlank) (b := .markedBlank) (rest := bs ++ x :: tail) rfl)
        have hinv' : ETToASInv (bs ++ x :: (tail ++ [.markedBlank])) false := by
          refine ⟨bs ++ x :: tail, .markedBlank, [], by simp [List.append_assoc],
            hrest_unm, rfl, by simp, by simp⟩
        obtain ⟨saw', hsteps', hinv''⟩ := ih hinv' hbs_nb
        refine ⟨saw', Relation.ReflTransGen.head hstep ?_, ?_⟩
        · simpa [List.append_assoc] using hsteps'
        · simpa [List.append_assoc] using hinv''

private theorem etToAS_sim_step {A : Fr1TASS α Γ Q} {q q' : Q} {saw : Bool}
    {u : List (MarkedBlank Γ)} {v' : List Γ}
    (hinv : ETToASInv u saw) (hstep : A.Step ⟨q, mbToOrig u⟩ ⟨q', v'⟩) :
    ∃ saw' u', A.etToAS.Steps ⟨.run q saw, u⟩ ⟨.run q' saw', u'⟩ ∧
      ETToASInv u' saw' ∧ mbToOrig u' = v' := by
  cases hs : mbToOrig u with
  | nil =>
    rw [hs] at hstep
    exact absurd hstep (not_step_nil _ _ _)
  | cons a rest =>
    rw [hs] at hstep
    obtain ⟨blanks, x, tail, rfl, hbl, hx_eq, htail_orig⟩ := split_first_nonBlank hs
    have hx_nb : mbIsNonBlank x = true := by rcases hx_eq with rfl | rfl <;> rfl
    obtain ⟨saw₁, hskip, hinv₁⟩ := etToAS_skip_blanks hinv hbl hx_nb
    have hbl_orig : mbToOrig blanks = [] := by
      rw [mbToOrig, List.filterMap_eq_nil_iff]
      intro y hy
      have h := hbl y hy
      cases y with
      | marked _ => simp [mbIsNonBlank] at h
      | unmarked _ => simp [mbIsNonBlank] at h
      | markedBlank => rfl
      | unmarkedBlank => rfl
    have htb_orig : mbToOrig (tail ++ blanks) = rest := by
      rw [mbToOrig_append, htail_orig, hbl_orig, List.append_nil]
    simp only [step_iff, step?_cons] at hstep
    cases hda : A.delta q a with
    | none => simp [hda] at hstep
    | some p =>
      rcases p with ⟨q₁, ob⟩
      rcases hx_eq with rfl | rfl
      · have ⟨htb_unm, _⟩ := etToASInv_not_marked_head hinv₁ rfl
        cases ob with
        | none =>
          simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have h1 : A.etToAS.Step ⟨.run q saw₁, .marked a :: (tail ++ blanks)⟩
              ⟨.run q₁ false, (tail ++ blanks) ++ [.markedBlank]⟩ :=
            step_of_write (by simp [etToAS, hda])
          refine ⟨false, (tail ++ blanks) ++ [.markedBlank], hskip.tail h1,
            ⟨tail ++ blanks, .markedBlank, [], rfl, htb_unm, rfl, by simp, by simp⟩, ?_⟩
          rw [mbToOrig_append, htb_orig]; simp [mbToOrig]
        | some b =>
          simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          have h1 : A.etToAS.Step ⟨.run q saw₁, .marked a :: (tail ++ blanks)⟩
              ⟨.run q₁ false, (tail ++ blanks) ++ [.marked b]⟩ :=
            step_of_write (by simp [etToAS, hda])
          refine ⟨false, (tail ++ blanks) ++ [.marked b], hskip.tail h1,
            ⟨tail ++ blanks, .marked b, [], rfl, htb_unm, rfl, by simp, by simp⟩, ?_⟩
          rw [mbToOrig_append, htb_orig]; simp [mbToOrig]
      · rcases hinv₁ with ⟨pre, m, suf, heq, hpre, hm, hsuf, _⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, _⟩
          simp [mbIsMarked] at hm
        | cons p₀ ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          rcases heq with ⟨rfl, heq_tb⟩
          cases ob with
          | none =>
            simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have h1 : A.etToAS.Step ⟨.run q saw₁, .unmarked a :: (tail ++ blanks)⟩
                ⟨.run q₁ true, (tail ++ blanks) ++ [.unmarkedBlank]⟩ :=
              step_of_write (by simp [etToAS, hda])
            refine ⟨true, (tail ++ blanks) ++ [.unmarkedBlank], hskip.tail h1, ?_, ?_⟩
            · refine ⟨ps, m, suf ++ [.unmarkedBlank], ?_,
                fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, by simp⟩
              · rw [heq_tb, List.append_assoc, List.cons_append]
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hsuf y hy
                · simp only [List.mem_singleton] at hy; subst hy; rfl
            · rw [mbToOrig_append, htb_orig]; simp [mbToOrig]
          | some b =>
            simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            have h1 : A.etToAS.Step ⟨.run q saw₁, .unmarked a :: (tail ++ blanks)⟩
                ⟨.run q₁ true, (tail ++ blanks) ++ [.unmarked b]⟩ :=
              step_of_write (by simp [etToAS, hda])
            refine ⟨true, (tail ++ blanks) ++ [.unmarked b], hskip.tail h1, ?_, ?_⟩
            · refine ⟨ps, m, suf ++ [.unmarked b], ?_,
                fun y hy => hpre y (List.mem_cons_of_mem _ hy), hm, ?_, by simp⟩
              · rw [heq_tb, List.append_assoc, List.cons_append]
              · intro y hy
                rcases List.mem_append.mp hy with hy | hy
                · exact hsuf y hy
                · simp only [List.mem_singleton] at hy; subst hy; rfl
            · rw [mbToOrig_append, htb_orig]; simp [mbToOrig]

private theorem etToAS_complete_aux {A : Fr1TASS α Γ Q} {q qf : Q} {saw : Bool}
    {u : List (MarkedBlank Γ)} (hinv : ETToASInv u saw)
    (hsteps : A.Steps ⟨q, mbToOrig u⟩ ⟨qf, []⟩) :
    ∃ v, A.etToAS.Steps ⟨.run q saw, u⟩ ⟨.acc, v⟩ := by
  generalize hc : (⟨q, mbToOrig u⟩ : Config Q Γ) = c at hsteps
  induction hsteps using Relation.ReflTransGen.head_induction_on generalizing q saw u with
  | refl =>
    rcases Config.mk.inj hc with ⟨rfl, hnil⟩
    exact etToAS_complete_from_empty hinv hnil
  | @head c₁ c₂ hstep _ ih =>
    rcases c₂ with ⟨qb, vb⟩
    subst hc
    obtain ⟨saw', u', hsteps', hinv', horig'⟩ := etToAS_sim_step hinv hstep
    obtain ⟨v, hv⟩ := ih hinv' (by rw [horig'])
    exact ⟨v, hsteps'.trans hv⟩

theorem etToAS_langAS (A : Fr1TASS α Γ Q) : A.etToAS.langAS = A.langET := by
  refine Language.ext fun w => ?_
  simp only [mem_langAS, mem_langET, acceptsAS_iff, acceptsET_iff]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨qf, hqf, v, hsteps⟩)
    · exact ⟨A.start, .refl⟩
    · obtain ⟨n, hrun⟩ := exists_run_of_steps hsteps
      have hqf_eq : qf = .acc := Set.mem_singleton_iff.mp hqf
      rcases etToAS_sound_aux hrun with ⟨rfl, hEq⟩ | ⟨q, saw, hst, _, _⟩ | ⟨_, hacc⟩
      · have hne : qf = .init := by
          have := congrArg Config.state hEq
          simpa [initial_eq, etToAS] using this
        rw [hqf_eq] at hne
        exact nomatch hne
      · dsimp only at hst
        rw [hqf_eq] at hst
        exact nomatch hst
      · exact acceptsET_iff.mp hacc
  · intro hET
    cases w with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons a₀ rest =>
      obtain ⟨qf, hsteps⟩ := hET
      rcases Relation.ReflTransGen.cases_head hsteps with heq | ⟨c₁, hstep, hrest⟩
      · simp [initial_eq] at heq
      · rcases c₁ with ⟨q₁, v₁⟩
        simp only [step_iff, initial_eq, List.map_cons, step?_cons] at hstep
        cases hda : A.delta A.start (A.embed a₀) with
        | none => simp [hda] at hstep
        | some p =>
          rcases p with ⟨q', ob⟩
          cases ob with
          | none =>
            simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            let u₁ : List (MarkedBlank Γ) :=
              (rest.map A.embed).map MarkedBlank.unmarked ++ [.markedBlank]
            have hinit_eq : A.etToAS.initial (a₀ :: rest) =
                ⟨.init, MarkedBlank.unmarked (A.embed a₀) ::
                  (rest.map A.embed).map MarkedBlank.unmarked⟩ := by
              simp only [initial_eq, etToAS, List.map_cons, List.map_map]
              rfl
            have hstep1 : A.etToAS.Step (A.etToAS.initial (a₀ :: rest)) ⟨.run q' false, u₁⟩ := by
              rw [hinit_eq]
              exact step_of_write (by simp [etToAS, hda])
            have hinv₁ : ETToASInv u₁ false :=
              ⟨(rest.map A.embed).map MarkedBlank.unmarked, .markedBlank, [], rfl,
                fun y hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl,
                rfl, by simp, by simp⟩
            have horig₁ : mbToOrig u₁ = rest.map A.embed := by
              simp only [u₁, mbToOrig_append, mbToOrig_map_unmarked]
              simp [mbToOrig]
            rw [← horig₁] at hrest
            obtain ⟨v, hv⟩ := etToAS_complete_aux hinv₁ hrest
            exact Or.inr ⟨.acc, Set.mem_singleton _, v, Relation.ReflTransGen.head hstep1 hv⟩
          | some b =>
            simp only [hda, Option.some.injEq, Config.mk.injEq] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            let u₁ : List (MarkedBlank Γ) :=
              (rest.map A.embed).map MarkedBlank.unmarked ++ [.marked b]
            have hinit_eq : A.etToAS.initial (a₀ :: rest) =
                ⟨.init, MarkedBlank.unmarked (A.embed a₀) ::
                  (rest.map A.embed).map MarkedBlank.unmarked⟩ := by
              simp only [initial_eq, etToAS, List.map_cons, List.map_map]
              rfl
            have hstep1 : A.etToAS.Step (A.etToAS.initial (a₀ :: rest)) ⟨.run q' false, u₁⟩ := by
              rw [hinit_eq]
              exact step_of_write (by simp [etToAS, hda])
            have hinv₁ : ETToASInv u₁ false :=
              ⟨(rest.map A.embed).map MarkedBlank.unmarked, .marked b, [], rfl,
                fun y hy => by rcases List.mem_map.mp hy with ⟨_, _, rfl⟩; rfl,
                rfl, by simp, by simp⟩
            have horig₁ : mbToOrig u₁ = rest.map A.embed ++ [b] := by
              simp only [u₁, mbToOrig_append, mbToOrig_map_unmarked]
              simp [mbToOrig]
            rw [← horig₁] at hrest
            obtain ⟨v, hv⟩ := etToAS_complete_aux hinv₁ hrest
            exact Or.inr ⟨.acc, Set.mem_singleton _, v, Relation.ReflTransGen.head hstep1 hv⟩

/-- **Lemma 3 (AS simulates ET, `main.tex:128-133`, repaired state set)**: For every finite
ET-mode Fr1TASS `A`, there exists a finite AS-mode Fr1TASS `B` accepting the exact same language
`L(B)_{AS} = L(A)_{ET}`. -/
theorem lemma_as_simulates_et.{u, v, w} {α : Type u} {Γ₁ : Type v} {Q₁ : Type w}
    [Finite Γ₁] [Finite Q₁] (A : Fr1TASS α Γ₁ Q₁) :
    ∃ (Γ₂ : Type v) (Q₂ : Type w) (_ : Finite Γ₂) (_ : Finite Q₂) (B : Fr1TASS α Γ₂ Q₂),
      B.langAS = A.langET :=
  ⟨MarkedBlank Γ₁, ETToASState Q₁, inferInstance, inferInstance, A.etToAS, A.etToAS_langAS⟩

/-- Every ET-mode Fr1TASS language is an AS-mode Fr1TASS language. -/
theorem isFr1TASSLang_of_isFr1TASSETLang.{u} {α : Type u} {L : Language α}
    (h : IsFr1TASSETLang L) : IsFr1TASSLang L := by
  rw [isFr1TASSETLang_iff] at h
  rw [isFr1TASSLang_iff]
  obtain ⟨Γ, Q, _, _, A, rfl⟩ := h
  exact ⟨MarkedBlank Γ, ETToASState Q, inferInstance, inferInstance, A.etToAS, A.etToAS_langAS⟩

end Fr1TASS

end Papers.arxiv_2309_02753
