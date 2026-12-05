module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomáš Kožár, Zbyněk Křivka, Alexander
   Meduna, "Final Sentential Forms", arXiv:2309.08719, https://arxiv.org/abs/2309.08719, DOI:
   https://doi.org/10.4204/EPTCS.388.6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08719.PalindromeSimulation

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card

/-!
# Binary Even-Palindrome Simulation and Source Construction Notes

This module proves the purely binary even-palindrome simulation (`main.tex:486-492`): for every
left-extended queue grammar $Q$, there exists a propagating CFG $G$ and an embedding
$\iota : \{0, 1\} \hookrightarrow V_G$ such that $L(Q) = L(G, \{ww^R \mid w \in \{0, 1\}^*\})$.

It also formalizes the two compiling counterexamples documented in `README.md`
(`## Formalization Notes`):

* `literal_lemma3_construction_counterexample`: the literal rules (1)–(5) of `main.tex:353-370`
  fail Claim 3 (`L(G, {w#w^R}) = L(Q)`) on a 2-rule Lemma-2 grammar with $L(Q) = \emptyset$, for
  every choice of binary encoding $\iota$.
* `literal_claim2_counterexample`: a 1-rule Lemma-2 grammar accepts in a single step, showing
  that Claim 2's $k \ge 1$ bound (`main.tex:445`) requires the repaired Phase-1/Phase-2 separation
  or $k \ge 0$.

## Main definitions

* `Papers.arxiv_2309_08719.SimNTEven`, `cfgOfStrongQueueEven`: propagating CFG simulating a
  `StrongQueueGrammar` under $\{ww^R \mid w \in \{0, 1\}^*\}$.
* `Papers.arxiv_2309_08719.literalLemma3CounterexampleQueue`,
  `Papers.arxiv_2309_08719.literalLemma3CFG`: the concrete Lemma-2 grammar and its literal
  `main.tex:353-370` CFG.

## Main results

* `Papers.arxiv_2309_08719.lemma3_evenPalindrome_eq_finalized`: propagating CFG simulation
  for $\{ww^R \mid w \in \{0, 1\}^*\}$.
* `Papers.arxiv_2309_08719.literal_lemma3_construction_counterexample`: disproof of equality
  for the literal construction in `main.tex:353-370`.
* `Papers.arxiv_2309_08719.literal_claim2_counterexample`: 1-step Lemma-2 witness for
  `main.tex:445`.
-/

public section

namespace Papers.arxiv_2309_08719

open Language

/-! ### Purely binary even-palindrome simulation (`main.tex:486-492`) -/

/-- Nonterminal alphabet of the simulating CFG for $\{ww^R \mid w \in \{0, 1\}^*\}$. -/
inductive SimNTEven (U1 U2 : Type*) : Type _
  /-- Start nonterminal $S$. -/
  | start
  /-- Phase-1 nonterminal $\langle q, 1 \rangle$ for $q \in U_1$. -/
  | p1 (q : U1)
  /-- Phase-2 nonterminal $\langle q, 2 \rangle$ for $q \in U_2$. -/
  | p2 (q : U2)
  /-- Final-alphabet binary nonterminal in $W = \{0, 1\}$. -/
  | wBit (b : Bool)
deriving DecidableEq

/-- Embedding of `Bool` ($W = \{0, 1\}$) into `Symbol T (SimNTEven SQ.U1 SQ.U2)`. -/
def simWEmbedEven {T : Type*} (SQ : StrongQueueGrammar T) :
    Bool ↪ Symbol T (SimNTEven SQ.U1 SQ.U2) where
  toFun b := .nonterminal (.wBit b)
  inj' a b h := by cases h; rfl

/-- Rule set of the propagating CFG simulating `SQ` under $\{ww^R \mid w \in \{0, 1\}^*\}$,
using `[true, true]` in place of `#`. -/
noncomputable def cfgOfStrongQueueEvenRules {T : Type*} (SQ : StrongQueueGrammar T) :
    Finset (ContextFreeRule T (SimNTEven SQ.U1 SQ.U2)) := by
  classical
  let A := activeSQNT SQ
  let e : ↥A ≃ Fin A.card := A.equivFin
  let idxOf : ∀ a : SQ.NT, a ∈ A → Fin A.card := fun a ha => e ⟨a, ha⟩
  let encSym : ∀ a : SQ.NT, a ∈ A → List (Symbol T (SimNTEven SQ.U1 SQ.U2)) := fun a ha =>
    (encCodeword A.card (idxOf a ha)).map fun b => .nonterminal (.wBit b)
  let encList : ∀ xs : List SQ.NT, (∀ a ∈ xs, a ∈ A) → List (Symbol T (SimNTEven SQ.U1 SQ.U2)) :=
    fun xs hxs => (xs.pmap (fun a ha => encSym a ha) hxs).flatten
  let nextNT : SQ.U1 ⊕ SQ.U2 → SimNTEven SQ.U1 SQ.U2
    | .inl q => .p1 q
    | .inr q => .p2 q
  let startRules : Finset (ContextFreeRule T (SimNTEven SQ.U1 SQ.U2)) :=
    (SQ.phase1Rules.filter fun r =>
      r.popNT = SQ.initSym ∧ r.fromState = SQ.initState).attach.image
      fun ⟨r, hr⟩ =>
        have hr1 : r ∈ SQ.phase1Rules := (Finset.mem_filter.mp hr).1
        let u := encList r.pushNTs (fun _ ha => mem_activeSQNT_of_p1_push SQ hr1 ha)
        ⟨.start, u ++ [.nonterminal (nextNT r.toState)]⟩
  let p1Rules : Finset (ContextFreeRule T (SimNTEven SQ.U1 SQ.U2)) :=
    SQ.phase1Rules.attach.image fun ⟨r, hr⟩ =>
      let u := encList r.pushNTs (fun _ ha => mem_activeSQNT_of_p1_push SQ hr ha)
      let v := (encSym r.popNT (mem_activeSQNT_of_p1_pop SQ hr)).reverse
      ⟨.p1 r.fromState, u ++ [.nonterminal (nextNT r.toState)] ++ v⟩
  let p2Rules : Finset (ContextFreeRule T (SimNTEven SQ.U1 SQ.U2)) :=
    SQ.phase2Rules.attach.image fun ⟨r, hr⟩ =>
      let v := (encSym r.popNT (mem_activeSQNT_of_p2_pop SQ hr)).reverse
      match r.toState with
      | some q' => ⟨.p2 r.fromState, r.pushTerm.map .terminal ++ [.nonterminal (.p2 q')] ++ v⟩
      | none =>
        ⟨.p2 r.fromState,
          r.pushTerm.map .terminal ++ [.nonterminal (.wBit true), .nonterminal (.wBit true)] ++ v⟩
  exact startRules ∪ (p1Rules ∪ p2Rules)

/-- Propagating CFG simulating `SQ` under $\{ww^R \mid w \in \{0, 1\}^*\}$. -/
noncomputable abbrev cfgOfStrongQueueEven {T : Type*} (SQ : StrongQueueGrammar T) :
    ContextFreeGrammar T :=
  { NT := SimNTEven SQ.U1 SQ.U2
    initial := .start
    rules := cfgOfStrongQueueEvenRules SQ }

/-- `cfgOfStrongQueueEven SQ` is propagating. -/
theorem isPropagating_cfgOfStrongQueueEven {T : Type*} (SQ : StrongQueueGrammar T) :
    IsPropagating (cfgOfStrongQueueEven SQ) := by
  classical
  rw [isPropagating_iff]
  intro r hr
  dsimp only [cfgOfStrongQueueEven, cfgOfStrongQueueEvenRules] at hr
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hr
  rcases hr with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r₂, _, hEq⟩
  · simp
  · simp
  · cases hto : r₂.toState with
    | none => simp only [hto] at hEq; subst hEq; simp
    | some q' => simp only [hto] at hEq; subst hEq; simp

private def mapSimNT {U1 U2 : Type*} : SimNT U1 U2 → SimNTEven U1 U2
  | .start => .start
  | .p1 q => .p1 q
  | .p2 q => .p2 q
  | .wSym .zero => .wBit false
  | .wSym .one => .wBit true
  | .wSym .hash => .wBit true

private def mapSimSym {T U1 U2 : Type*} :
    Symbol T (SimNT U1 U2) → List (Symbol T (SimNTEven U1 U2))
  | .terminal t => [.terminal t]
  | .nonterminal .start => [.nonterminal .start]
  | .nonterminal (.p1 q) => [.nonterminal (.p1 q)]
  | .nonterminal (.p2 q) => [.nonterminal (.p2 q)]
  | .nonterminal (.wSym .zero) => [.nonterminal (.wBit false)]
  | .nonterminal (.wSym .one) => [.nonterminal (.wBit true)]
  | .nonterminal (.wSym .hash) => [.nonterminal (.wBit true), .nonterminal (.wBit true)]

private def mapSimWord {T U1 U2 : Type*} (w : List (Symbol T (SimNT U1 U2))) :
    List (Symbol T (SimNTEven U1 U2)) :=
  (w.map mapSimSym).flatten

private theorem mapSimWord_append {T U1 U2 : Type*} (u v : List (Symbol T (SimNT U1 U2))) :
    mapSimWord (u ++ v) = mapSimWord u ++ mapSimWord v := by
  simp [mapSimWord, List.map_append]

private theorem mapSimWord_encBool {T U1 U2 : Type*} (bs : List Bool) :
    mapSimWord (bs.map fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := U1) (U2 := U2)
      (Ternary.ofBool b))) =
      bs.map fun b => Symbol.nonterminal (T := T) (.wBit b) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · simp only [List.map_cons, Ternary.ofBool_false, mapSimWord, mapSimSym, List.flatten_cons,
        List.singleton_append]
      exact congrArg (.nonterminal (.wBit false) :: ·) ih
    · simp only [List.map_cons, Ternary.ofBool_true, mapSimWord, mapSimSym, List.flatten_cons,
        List.singleton_append]
      exact congrArg (.nonterminal (.wBit true) :: ·) ih

private theorem mapSimWord_term {T U1 U2 : Type*} (ts : List T) :
    mapSimWord (ts.map (Symbol.terminal (N := SimNT U1 U2))) =
      ts.map (Symbol.terminal (N := SimNTEven U1 U2)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, mapSimWord, mapSimSym, List.flatten_cons, List.singleton_append]
    exact congrArg (.terminal t :: ·) ih

private theorem weakIdT_mapSimWord {T U1 U2 : Type*} (y : List (Symbol T (SimNT U1 U2))) :
    weakIdT (mapSimWord y) = weakIdT y := by
  induction y with
  | nil => simp [mapSimWord]
  | cons s y ih =>
    cases s with
    | terminal t =>
      simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.singleton_append,
        weakIdT_cons_terminal]
      exact congrArg (t :: ·) ih
    | nonterminal X =>
      cases X with
      | start | p1 _ | p2 _ =>
        simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.singleton_append,
          weakIdT_cons_nonterminal]
        exact ih
      | wSym t =>
        cases t <;>
          simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
            List.nil_append, weakIdT_cons_nonterminal] <;>
          exact ih

private theorem mapSimRule_eq {T : Type*} (SQ : StrongQueueGrammar T) :
    ∀ r : ContextFreeRule T (SimNTEven SQ.U1 SQ.U2),
      r ∈ (cfgOfStrongQueueEven SQ).rules ↔
        ∃ r₀ ∈ (cfgOfStrongQueue SQ).rules,
          r.input = mapSimNT r₀.input ∧ r.output = mapSimWord r₀.output := by
  classical
  intro r
  have henc_map : ∀ (bs : List Bool),
      mapSimWord (bs.map fun b =>
          Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
            (Ternary.ofBool b))) =
        bs.map (fun b => Symbol.nonterminal (T := T)
          (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) b)) := mapSimWord_encBool
  have henc_rev : ∀ (bs : List Bool),
      mapSimWord ((bs.map fun b =>
          Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
            (Ternary.ofBool b))).reverse) =
        (bs.map (fun b => Symbol.nonterminal (T := T)
          (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) b))).reverse := by
    intro bs
    rw [← List.map_reverse, henc_map, List.map_reverse]
  have henc_list : ∀ (xs : List SQ.NT) (hxs : ∀ a ∈ xs, a ∈ activeSQNT SQ),
      mapSimWord ((xs.pmap (fun a ha =>
          (encCodeword (activeSQNT SQ).card ((activeSQNT SQ).equivFin ⟨a, ha⟩)).map
            fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
              (Ternary.ofBool b))) hxs).flatten) =
        (xs.pmap (fun a ha =>
          (encCodeword (activeSQNT SQ).card ((activeSQNT SQ).equivFin ⟨a, ha⟩)).map
            fun b => Symbol.nonterminal (T := T)
              (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) b)) hxs).flatten := by
    intro xs hxs
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.pmap, List.flatten_cons, mapSimWord_append, henc_map]
      congr 1
      exact ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb))
  constructor
  · intro hr
    dsimp only [cfgOfStrongQueueEven, cfgOfStrongQueueEvenRules] at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, Finset.mem_filter,
      true_and, Subtype.exists] at hr
    rcases hr with ⟨r₁, ⟨hr₁, hpop₁, hfrom₁⟩, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, hEq⟩
    · refine ⟨⟨.start, _⟩, (mem_cfgOfStrongQueue_rules_iff SQ _).mpr
        (Or.inl ⟨r₁, hr₁, hpop₁, hfrom₁, rfl⟩), rfl, ?_⟩
      rw [mapSimWord_append, henc_list]
      cases r₁.toState <;> simp [mapSimWord, mapSimSym]
    · refine ⟨⟨.p1 r₁.fromState, _⟩, (mem_cfgOfStrongQueue_rules_iff SQ _).mpr
        (Or.inr (Or.inl ⟨r₁, hr₁, rfl⟩)), rfl, ?_⟩
      rw [mapSimWord_append, mapSimWord_append, henc_list, henc_rev]
      cases r₁.toState <;> simp [mapSimWord, mapSimSym]
    · refine ⟨_, (mem_cfgOfStrongQueue_rules_iff SQ _).mpr (Or.inr (Or.inr ⟨r₂, hr₂, rfl⟩)),
        ?_, ?_⟩
      · cases hto : r₂.toState with
        | none => simp only [hto] at hEq ⊢; subst hEq; rfl
        | some q' => simp only [hto] at hEq ⊢; subst hEq; rfl
      · cases hto : r₂.toState with
        | none =>
          simp only [hto] at hEq ⊢; subst hEq
          rw [mapSimWord_append, mapSimWord_append, mapSimWord_term, henc_rev]
          simp [mapSimWord, mapSimSym]
        | some q' =>
          simp only [hto] at hEq ⊢; subst hEq
          rw [mapSimWord_append, mapSimWord_append, mapSimWord_term, henc_rev]
          simp [mapSimWord, mapSimSym]
  · rintro ⟨r₀, hr₀, hin, hout⟩
    dsimp only [cfgOfStrongQueueEven, cfgOfStrongQueueEvenRules]
    rcases (mem_cfgOfStrongQueue_rules_iff SQ r₀).mp hr₀ with
      ⟨r₁, hr₁, hpop₁, hfrom₁, rfl⟩ | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · refine Finset.mem_union_left _ ?_
      simp only [Finset.mem_image, Finset.mem_attach, Finset.mem_filter, true_and, Subtype.exists]
      refine ⟨r₁, ⟨hr₁, hpop₁, hfrom₁⟩, ?_⟩
      cases r
      simp only [ContextFreeRule.mk.injEq] at hin hout ⊢
      refine ⟨hin.symm, ?_⟩
      rw [hout, mapSimWord_append, henc_list]
      cases r₁.toState <;> simp [mapSimWord, mapSimSym]
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨r₁, hr₁, ?_⟩
      cases r
      simp only [ContextFreeRule.mk.injEq] at hin hout ⊢
      refine ⟨hin.symm, ?_⟩
      rw [hout, mapSimWord_append, mapSimWord_append, henc_list, henc_rev]
      cases r₁.toState <;> simp [mapSimWord, mapSimSym]
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
      simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨r₂, hr₂, ?_⟩
      cases hto : r₂.toState with
      | none =>
        simp only [hto] at hin hout ⊢
        cases r
        simp only [ContextFreeRule.mk.injEq] at hin hout ⊢
        refine ⟨hin.symm, ?_⟩
        rw [hout, mapSimWord_append, mapSimWord_append, mapSimWord_term, henc_rev]
        simp [mapSimWord, mapSimSym]
      | some q' =>
        simp only [hto] at hin hout ⊢
        cases r
        simp only [ContextFreeRule.mk.injEq] at hin hout ⊢
        refine ⟨hin.symm, ?_⟩
        rw [hout, mapSimWord_append, mapSimWord_append, mapSimWord_term, henc_rev]
        simp [mapSimWord, mapSimSym]

/-- Propagating CFG simulation for $\{ww^R \mid w \in \{0, 1\}^*\}$ (`main.tex:487-492`):
for every left-extended queue grammar $Q$, there exists a propagating CFG $G$ and an embedding
$\iota : \{0, 1\} \hookrightarrow V_G$ such that $L(Q) = L(G, \{ww^R \mid w \in \{0, 1\}^*\})$. -/
theorem lemma3_evenPalindrome_eq_finalized {T : Type*}
    (Q : LeftExtendedQueueGrammar T) :
    ∃ (g : ContextFreeGrammar T) (ι : Bool ↪ Symbol T g.NT),
      IsPropagating g ∧
      Q.language = finalizedLanguage g (Set.range ι)
        (Language.map (Equiv.ofInjective ι ι.injective) evenPalindromeLang) := by
  classical
  let SQ := toStrongQueueGrammar Q
  refine ⟨cfgOfStrongQueueEven SQ, simWEmbedEven SQ, isPropagating_cfgOfStrongQueueEven SQ, ?_⟩
  rw [← language_toStrongQueueGrammar Q]
  let W : Set (Symbol T (SimNT SQ.U1 SQ.U2)) := Set.range (simWEmbed SQ)
  let WE : Set (Symbol T (SimNTEven SQ.U1 SQ.U2)) := Set.range (simWEmbedEven SQ)
  let eqW := Equiv.ofInjective (simWEmbedEven SQ) (simWEmbedEven SQ).injective
  have hnotW_rule : ∀ r₀ ∈ (cfgOfStrongQueue SQ).rules, ∀ t : Ternary, r₀.input ≠ .wSym t := by
    intro r₀ hr₀ t
    rcases (mem_cfgOfStrongQueue_rules_iff SQ r₀).mp hr₀ with
      ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨r₂, _, rfl⟩
    · simp
    · simp
    · cases r₂.toState <;> simp
  have hmap_prod : ∀ u v : List (Symbol T (SimNT SQ.U1 SQ.U2)),
      (cfgOfStrongQueue SQ).Produces u v →
      (cfgOfStrongQueueEven SQ).Produces (mapSimWord u) (mapSimWord v) := by
    intro u v ⟨r₀, hr₀, hrw⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    have hin : mapSimWord [Symbol.nonterminal (T := T) r₀.input] =
        [Symbol.nonterminal (T := T) (mapSimNT r₀.input)] := by
      cases h : r₀.input with
      | start | p1 _ | p2 _ => rfl
      | wSym t => exact absurd h (hnotW_rule r₀ hr₀ t)
    let rE : ContextFreeRule T (SimNTEven SQ.U1 SQ.U2) :=
      ⟨mapSimNT r₀.input, mapSimWord r₀.output⟩
    have hrE : rE ∈ (cfgOfStrongQueueEven SQ).rules :=
      (mapSimRule_eq SQ rE).mpr ⟨r₀, hr₀, rfl, rfl⟩
    refine ⟨rE, hrE, ?_⟩
    rw [mapSimWord_append, mapSimWord_append, mapSimWord_append, mapSimWord_append, hin]
    exact ContextFreeRule.rewrites_of_exists_parts rE (mapSimWord p) (mapSimWord q)
  have hmap_der : ∀ u v : List (Symbol T (SimNT SQ.U1 SQ.U2)),
      (cfgOfStrongQueue SQ).Derives u v →
      (cfgOfStrongQueueEven SQ).Derives (mapSimWord u) (mapSimWord v) := by
    intro u v hd
    induction hd with
    | refl => exact .refl _
    | tail _ hp ih => exact ih.trans_produces (hmap_prod _ _ hp)
  have hlift_prod : ∀ (u : List (Symbol T (SimNT SQ.U1 SQ.U2)))
      (vE : List (Symbol T (SimNTEven SQ.U1 SQ.U2))),
      (cfgOfStrongQueueEven SQ).Produces (mapSimWord u) vE →
      ∃ v : List (Symbol T (SimNT SQ.U1 SQ.U2)),
        (cfgOfStrongQueue SQ).Produces u v ∧ vE = mapSimWord v := by
    intro u vE ⟨rE, hrE, hrw⟩
    obtain ⟨r₀, hr₀, hin, hout⟩ := (mapSimRule_eq SQ rE).mp hrE
    have hinput_notBit : ∀ b : Bool, rE.input ≠ .wBit b := by
      intro b; rw [hin]
      cases h : r₀.input with
      | start | p1 _ | p2 _ => simp [mapSimNT]
      | wSym t => exact absurd h (hnotW_rule r₀ hr₀ t)
    obtain ⟨pE, qE, hpq, rfl⟩ := hrw.exists_parts
    have hsplit : ∀ (u : List (Symbol T (SimNT SQ.U1 SQ.U2)))
        (pE qE : List (Symbol T (SimNTEven SQ.U1 SQ.U2))),
        mapSimWord u = pE ++ [.nonterminal rE.input] ++ qE →
        ∃ p q : List (Symbol T (SimNT SQ.U1 SQ.U2)),
          u = p ++ [.nonterminal r₀.input] ++ q ∧
          pE = mapSimWord p ∧ qE = mapSimWord q := by
      intro u
      induction u with
      | nil =>
        intro pE qE h
        have := congrArg List.length h
        simp [mapSimWord] at this
      | cons s u ih =>
        intro pE qE h
        cases s with
        | terminal t =>
          cases pE with
          | nil => simp [mapSimWord, mapSimSym] at h
          | cons s' pE' =>
            simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
              List.nil_append, List.cons.injEq] at h
            obtain ⟨rfl, htail⟩ := h
            obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE' qE htail
            exact ⟨.terminal t :: p, q, rfl, rfl, rfl⟩
        | nonterminal X =>
          cases X with
          | wSym t =>
            cases t with
            | zero | one =>
              cases pE with
              | nil =>
                simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.nil_append,
                  List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq] at h
                exact absurd h.1.symm (hinput_notBit _)
              | cons s' pE' =>
                simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons,
                  List.cons_append, List.nil_append, List.cons.injEq] at h
                obtain ⟨rfl, htail⟩ := h
                obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE' qE htail
                exact ⟨.nonterminal (.wSym _) :: p, q, rfl, rfl, rfl⟩
            | hash =>
              cases pE with
              | nil =>
                simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.nil_append,
                  List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq] at h
                exact absurd h.1.symm (hinput_notBit true)
              | cons s₁ pE₁ =>
                cases pE₁ with
                | nil =>
                  simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons,
                    List.cons_append, List.nil_append, List.cons.injEq,
                    Symbol.nonterminal.injEq] at h
                  exact absurd h.2.1.symm (hinput_notBit true)
                | cons s₂ pE₂ =>
                  simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons,
                    List.cons_append, List.nil_append, List.cons.injEq] at h
                  obtain ⟨rfl, rfl, htail⟩ := h
                  obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE₂ qE htail
                  exact ⟨.nonterminal (.wSym .hash) :: p, q, rfl, rfl, rfl⟩
          | start =>
            cases pE with
            | nil =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.nil_append,
                List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq] at h
              obtain ⟨hX, hq⟩ := h
              have hX_eq : r₀.input = .start := by
                rw [hin] at hX
                cases hr : r₀.input with
                | start => rfl
                | p1 _ | p2 _ => rw [hr] at hX; simp [mapSimNT] at hX
                | wSym t => exact absurd hr (hnotW_rule r₀ hr₀ t)
              exact ⟨[], u, by simp [hX_eq], rfl, hq.symm⟩
            | cons s' pE' =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
                List.nil_append, List.cons.injEq] at h
              obtain ⟨rfl, htail⟩ := h
              obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE' qE htail
              exact ⟨.nonterminal .start :: p, q, rfl, rfl, rfl⟩
          | p1 qx =>
            cases pE with
            | nil =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.nil_append,
                List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq] at h
              obtain ⟨hX, hq⟩ := h
              have hX_eq : r₀.input = .p1 qx := by
                rw [hin] at hX
                cases hr : r₀.input with
                | p1 _ =>
                  rw [hr] at hX; simp only [mapSimNT, SimNTEven.p1.injEq] at hX; subst hX; rfl
                | start | p2 _ => rw [hr] at hX; simp [mapSimNT] at hX
                | wSym t => exact absurd hr (hnotW_rule r₀ hr₀ t)
              exact ⟨[], u, by simp [hX_eq], rfl, hq.symm⟩
            | cons s' pE' =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
                List.nil_append, List.cons.injEq] at h
              obtain ⟨rfl, htail⟩ := h
              obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE' qE htail
              exact ⟨.nonterminal (.p1 qx) :: p, q, rfl, rfl, rfl⟩
          | p2 qx =>
            cases pE with
            | nil =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.nil_append,
                List.cons_append, List.cons.injEq, Symbol.nonterminal.injEq] at h
              obtain ⟨hX, hq⟩ := h
              have hX_eq : r₀.input = .p2 qx := by
                rw [hin] at hX
                cases hr : r₀.input with
                | p2 _ =>
                  rw [hr] at hX; simp only [mapSimNT, SimNTEven.p2.injEq] at hX; subst hX; rfl
                | start | p1 _ => rw [hr] at hX; simp [mapSimNT] at hX
                | wSym t => exact absurd hr (hnotW_rule r₀ hr₀ t)
              exact ⟨[], u, by simp [hX_eq], rfl, hq.symm⟩
            | cons s' pE' =>
              simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
                List.nil_append, List.cons.injEq] at h
              obtain ⟨rfl, htail⟩ := h
              obtain ⟨p, q, rfl, rfl, rfl⟩ := ih pE' qE htail
              exact ⟨.nonterminal (.p2 qx) :: p, q, rfl, rfl, rfl⟩
    obtain ⟨p, q, rfl, rfl, rfl⟩ := hsplit u pE qE hpq
    refine ⟨p ++ r₀.output ++ q, ⟨r₀, hr₀, ContextFreeRule.rewrites_of_exists_parts r₀ p q⟩, ?_⟩
    rw [mapSimWord_append, mapSimWord_append, hout]
  have hlift_der : ∀ yE : List (Symbol T (SimNTEven SQ.U1 SQ.U2)),
      (cfgOfStrongQueueEven SQ).Generates yE →
      ∃ y : List (Symbol T (SimNT SQ.U1 SQ.U2)),
        (cfgOfStrongQueue SQ).Generates y ∧ yE = mapSimWord y := by
    intro yE hgen
    induction hgen with
    | refl => exact ⟨[.nonterminal .start], .refl _, rfl⟩
    | tail _ hprod ih =>
      obtain ⟨y, hgy, rfl⟩ := ih
      obtain ⟨y', hpy, rfl⟩ := hlift_prod y _ hprod
      exact ⟨y', hgy.trans_produces hpy, rfl⟩
  have hnw_iff : ∀ y : List (Symbol T (SimNT SQ.U1 SQ.U2)),
      weakIdNonW WE (mapSimWord y) = [] ↔ weakIdNonW W y = [] := by
    intro y
    induction y with
    | nil => simp [mapSimWord]
    | cons s y ih =>
      cases s with
      | terminal t =>
        simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.singleton_append,
          weakIdNonW_cons_terminal]
        exact ih
      | nonterminal X =>
        cases X with
        | wSym t =>
          have hmemW : Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2) t) ∈ W :=
            ⟨t, simWEmbed_apply SQ t⟩
          cases t with
          | zero =>
            have hmemE : Symbol.nonterminal (T := T)
                (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) false) ∈ WE := ⟨false, rfl⟩
            simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons,
              List.singleton_append, weakIdNonW_cons_nonterminal_of_mem hmemE,
              weakIdNonW_cons_nonterminal_of_mem hmemW]
            exact ih
          | one =>
            have hmemE : Symbol.nonterminal (T := T)
                (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) true) ∈ WE := ⟨true, rfl⟩
            simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons,
              List.singleton_append, weakIdNonW_cons_nonterminal_of_mem hmemE,
              weakIdNonW_cons_nonterminal_of_mem hmemW]
            exact ih
          | hash =>
            have hmemE : Symbol.nonterminal (T := T)
                (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) true) ∈ WE := ⟨true, rfl⟩
            simp only [mapSimWord, List.map_cons, mapSimSym, List.flatten_cons, List.cons_append,
              List.nil_append, weakIdNonW_cons_nonterminal_of_mem hmemE,
              weakIdNonW_cons_nonterminal_of_mem hmemW]
            exact ih
        | start =>
          have hnmW : Symbol.nonterminal (T := T) (SimNT.start (U1 := SQ.U1) (U2 := SQ.U2)) ∉ W :=
            by rintro ⟨t, ht⟩; rw [simWEmbed_apply] at ht; cases ht
          have hnmE : Symbol.nonterminal (T := T)
              (SimNTEven.start (U1 := SQ.U1) (U2 := SQ.U2)) ∉ WE := by rintro ⟨b, hb⟩; cases hb
          simp [mapSimWord, mapSimSym, weakIdNonW_cons_nonterminal_of_notMem hnmE,
            weakIdNonW_cons_nonterminal_of_notMem hnmW]
        | p1 q =>
          have hnmW : Symbol.nonterminal (T := T) (SimNT.p1 (U2 := SQ.U2) q) ∉ W := by
            rintro ⟨t, ht⟩; rw [simWEmbed_apply] at ht; cases ht
          have hnmE : Symbol.nonterminal (T := T) (SimNTEven.p1 (U2 := SQ.U2) q) ∉ WE := by
            rintro ⟨b, hb⟩; cases hb
          simp [mapSimWord, mapSimSym, weakIdNonW_cons_nonterminal_of_notMem hnmE,
            weakIdNonW_cons_nonterminal_of_notMem hnmW]
        | p2 q =>
          have hnmW : Symbol.nonterminal (T := T) (SimNT.p2 (U1 := SQ.U1) q) ∉ W := by
            rintro ⟨t, ht⟩; rw [simWEmbed_apply] at ht; cases ht
          have hnmE : Symbol.nonterminal (T := T) (SimNTEven.p2 (U1 := SQ.U1) q) ∉ WE := by
            rintro ⟨b, hb⟩; cases hb
          simp [mapSimWord, mapSimSym, weakIdNonW_cons_nonterminal_of_notMem hnmE,
            weakIdNonW_cons_nonterminal_of_notMem hnmW]
  have hweakId_bit : ∀ bs : List Bool,
      weakId WE (bs.map fun b => Symbol.nonterminal (T := T) (SimNTEven.wBit b)) = bs.map eqW := by
    intro bs
    induction bs with
    | nil => simp
    | cons b bs ih =>
      have hb : Symbol.nonterminal (T := T) (SimNTEven.wBit (U1 := SQ.U1) (U2 := SQ.U2) b) ∈ WE :=
        ⟨b, rfl⟩
      simp only [List.map_cons, weakId_cons_of_mem hb, ih]
      rfl
  have hweakId_term : ∀ ts : List T,
      weakId WE (ts.map (Symbol.terminal (N := SimNTEven SQ.U1 SQ.U2))) = [] := by
    intro ts
    rw [weakId_eq_nil_iff]
    intro s hs ⟨b, hb⟩
    rcases List.mem_map.mp hs with ⟨a, _, rfl⟩
    cases hb
  have hmem_even : ∀ bs : List Bool,
      bs.map eqW ∈ Language.map eqW evenPalindromeLang ↔ bs ∈ evenPalindromeLang := by
    intro bs
    simp only [Language.map]
    constructor
    · rintro ⟨cs, hcs, heq⟩
      have hbc : cs = bs := List.map_injective_iff.mpr eqW.injective heq
      exact hbc ▸ hcs
    · intro hb; exact ⟨bs, hb, rfl⟩
  have hW_form : ∀ (u v : List Bool) (ts : List T),
      weakId WE (mapSimWord
        (u.map (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))) ++
        ts.map Symbol.terminal ++
        [Symbol.nonterminal (SimNT.wSym Ternary.hash)] ++
        (v.map (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b)))).reverse)) =
      (u ++ [true, true] ++ v.reverse).map eqW := by
    intro u v ts
    rw [mapSimWord_append, mapSimWord_append, mapSimWord_append, mapSimWord_encBool,
      mapSimWord_term, ← List.map_reverse, mapSimWord_encBool]
    have hhash : mapSimWord
        ([Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2) Ternary.hash)]) =
        ([true, true] : List Bool).map
          (fun b => Symbol.nonterminal (T := T) (SimNTEven.wBit b)) := rfl
    rw [hhash, weakId_append, weakId_append, weakId_append, hweakId_bit, hweakId_term, hweakId_bit,
      hweakId_bit, List.append_nil, List.map_append, List.map_append]
  have hnt_t : ∀ (bs : List Bool),
      weakIdT (bs.map fun b =>
        Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
          (Ternary.ofBool b))) = [] := by
    intro bs
    induction bs with
    | nil => simp
    | cons _ _ ih => simp [ih]
  ext h
  rw [SQ.claim2_queue_derivation_form, mem_finalizedLanguage_iff]
  constructor
  · rintro ⟨run⟩
    have hpush : ∀ a ∈ ((run.firstRule :: run.restPhase1).map Phase1Rule.pushNTs).flatten,
        a ∈ activeSQNT SQ := by
      intro a ha
      rw [List.mem_flatten] at ha
      rcases ha with ⟨zs, hzs, ha⟩
      rcases List.mem_map.mp hzs with ⟨r, hr, rfl⟩
      have hr1 : r ∈ SQ.phase1Rules := by
        have haux : ∀ (rs : List (Phase1Rule SQ.NT SQ.U1 SQ.U2)) (q₀ : SQ.U1),
            SQ.Phase1Chain rs q₀ run.midState → ∀ r ∈ rs, r ∈ SQ.phase1Rules := by
          intro rs
          induction rs with
          | nil => intro _ hc; simp at hc
          | cons r₁ rs' ih =>
            cases rs' with
            | nil =>
              intro q₀ hc x hx
              rcases (SQ.phase1Chain_singleton _ _ _).mp hc with ⟨hr₁, _, _⟩
              simp only [List.mem_singleton] at hx
              exact hx ▸ hr₁
            | cons r₂ rs'' =>
              intro q₀ hc x hx
              rcases (SQ.phase1Chain_cons_cons _ _ _ _ _).mp hc with ⟨hr₁, _, q₁, _, hc'⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hr₁
              · exact ih q₁ hc' x hx'
        exact haux _ SQ.initState run.phase1_chain r hr
      exact mem_activeSQNT_of_p1_push SQ hr1 ha
    have hpop : ∀ a ∈ run.restPhase1.map Phase1Rule.popNT ++ run.phase2.map Phase2Rule.popNT,
        a ∈ activeSQNT SQ := by
      rw [← run.queue_eq]; exact hpush
    let uF := (((run.firstRule :: run.restPhase1).map Phase1Rule.pushNTs).flatten).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpush
    let vF := (run.restPhase1.map Phase1Rule.popNT ++ run.phase2.map Phase2Rule.popNT).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpop
    let y : List (Symbol T (SimNT SQ.U1 SQ.U2)) :=
      (encWord (activeSQNT SQ).card uF).map
          (fun b => .nonterminal (.wSym (Ternary.ofBool b))) ++
        (run.phase2.map Phase2Rule.pushTerm).flatten.map Symbol.terminal ++
        [.nonterminal (.wSym .hash)] ++
        ((encWord (activeSQNT SQ).card vF).map
          (fun b => .nonterminal (.wSym (Ternary.ofBool b)))).reverse
    obtain ⟨hgen, hnw⟩ := (claim1_derivation_form SQ y).mpr
      ⟨run.firstRule, run.restPhase1, run.phase2, run.midState, hpush, hpop,
        run.first_pop, run.phase1_chain, run.phase2_chain, rfl⟩
    refine ⟨mapSimWord y, hmap_der [.nonterminal .start] y hgen, ?_, (hnw_iff y).mpr hnw, ?_⟩
    · rw [hW_form, hmem_even, encWord_evenPalindrome_iff]
      dsimp only [uF, vF]
      congr 1
      exact run.queue_eq
    · rw [weakIdT_mapSimWord]
      simp only [y, weakIdT_append, hnt_t, weakIdT_map_terminal, weakIdT_cons_nonterminal,
        weakIdT_nil, List.nil_append, List.append_nil, ← List.map_reverse, run.output_eq]
  · rintro ⟨yE, hgenE, hmemF, hnwE, rfl⟩
    obtain ⟨y, hgen, rfl⟩ := hlift_der yE hgenE
    have hnw : weakIdNonW W y = [] := (hnw_iff y).mp hnwE
    obtain ⟨r₀, rs₁, rs₂, qMid, hpush, hpop, hpop₀, hc₁, hc₂, rfl⟩ :=
      (claim1_derivation_form SQ y).mp ⟨hgen, hnw⟩
    let uF := (((r₀ :: rs₁).map Phase1Rule.pushNTs).flatten).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpush
    let vF := (rs₁.map Phase1Rule.popNT ++ rs₂.map Phase2Rule.popNT).pmap
      (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hpop
    rw [hW_form, hmem_even, encWord_evenPalindrome_iff] at hmemF
    have hq_eq : ((r₀ :: rs₁).map Phase1Rule.pushNTs).flatten =
        rs₁.map Phase1Rule.popNT ++ rs₂.map Phase2Rule.popNT := by
      have hmap := congrArg (List.map fun k => ((activeSQNT SQ).equivFin.symm k).1) hmemF
      have hpmap : ∀ (xs : List SQ.NT) (hxs : ∀ a ∈ xs, a ∈ activeSQNT SQ),
          (xs.pmap (fun a ha => (activeSQNT SQ).equivFin ⟨a, ha⟩) hxs).map
            (fun k => ((activeSQNT SQ).equivFin.symm k).1) = xs := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons a xs ih =>
          simp only [List.pmap, List.map_cons, Equiv.symm_apply_apply]
          exact congrArg (a :: ·) (ih (fun b hb => hxs b (List.mem_cons_of_mem _ hb)))
      rw [hpmap, hpmap] at hmap
      exact hmap
    have hT : weakIdT (mapSimWord
        ((encWord (activeSQNT SQ).card uF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
              (Ternary.ofBool b))) ++
          (rs₂.map Phase2Rule.pushTerm).flatten.map Symbol.terminal ++
          [Symbol.nonterminal (SimNT.wSym Ternary.hash)] ++
          ((encWord (activeSQNT SQ).card vF).map
            (fun b => Symbol.nonterminal (T := T) (SimNT.wSym (U1 := SQ.U1) (U2 := SQ.U2)
              (Ternary.ofBool b)))).reverse)) =
        (rs₂.map Phase2Rule.pushTerm).flatten := by
      rw [weakIdT_mapSimWord]
      simp only [weakIdT_append, hnt_t, weakIdT_map_terminal, weakIdT_cons_nonterminal,
        weakIdT_nil, List.nil_append, List.append_nil, ← List.map_reverse]
    rw [hT]
    exact ⟨{
      firstRule := r₀
      restPhase1 := rs₁
      phase2 := rs₂
      midState := qMid
      first_pop := hpop₀
      phase1_chain := hc₁
      phase2_chain := hc₂
      queue_eq := hq_eq
      output_eq := rfl }⟩

/-! ### Counterexamples for `## Formalization Notes` (`main.tex:353-370`, `main.tex:445`) -/

/-- A 2-rule Lemma-2 left-extended queue grammar over `Unit` with empty language:
rule $r_0 = (a_0, q_0, [a_1], q_1)$ pushes $a_1$, while rule $r_1 = (a_2, q_1, [()], q_2)$
expects $a_2 \neq a_1$. -/
abbrev literalLemma3CounterexampleQueue : LeftExtendedQueueGrammar Unit where
  NT := Fin 3
  State := Fin 3
  initSym := 0
  initState := 0
  finalStates := {2}
  initState_notMem := by simp
  rules :=
    { ⟨.nonterminal 0, 0, [.nonterminal 1], 1⟩,
      ⟨.nonterminal 2, 1, [.terminal ()], 2⟩ }
  rules_from_notMem := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp

/-- `literalLemma3CounterexampleQueue` satisfies the Lemma 2 normal form (`main.tex:332`). -/
theorem isLemma2NormalForm_literalLemma3CounterexampleQueue :
    literalLemma3CounterexampleQueue.IsLemma2NormalForm := by
  rw [LeftExtendedQueueGrammar.isLemma2NormalForm_iff]
  intro r hr
  change r ∈ ({⟨.nonterminal 0, 0, [.nonterminal 1], 1⟩,
    ⟨.nonterminal 2, 1, [.terminal ()], 2⟩} : Finset _) at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl
  · refine ⟨⟨0, rfl⟩, ?_, Or.inl ⟨[1], rfl⟩⟩
    change (0 : Fin 3) ∉ ({2} : Set (Fin 3))
    simp
  · refine ⟨⟨2, rfl⟩, ?_, Or.inr ⟨[()], rfl⟩⟩
    change (1 : Fin 3) ∉ ({2} : Set (Fin 3))
    simp

/-- `literalLemma3CounterexampleQueue` generates the empty language. -/
theorem language_literalLemma3CounterexampleQueue :
    literalLemma3CounterexampleQueue.language = 0 := by
  ext w
  constructor
  · intro hmem
    rw [LeftExtendedQueueGrammar.mem_language_iff] at hmem
    rcases hmem with ⟨hist, q, hq, hder⟩
    rcases Relation.ReflTransGen.cases_head hder with heq | ⟨c₁, hstep₁, hrest₁⟩
    · have hq0 : q = 0 := by
        have hs := congrArg LeftExtendedQueueCfg.state heq.symm
        simpa [LeftExtendedQueueGrammar.initCfg_state] using hs
      subst hq0
      change (0 : Fin 3) ∈ ({2} : Set (Fin 3)) at hq
      simp at hq
    · rcases LeftExtendedQueueGrammar.step_iff.mp hstep₁ with
        ⟨r₁, hr₁, rest₁, hq_eq₁, hst₁, hc₁⟩
      rw [LeftExtendedQueueGrammar.initCfg_queue] at hq_eq₁
      rw [LeftExtendedQueueGrammar.initCfg_state] at hst₁
      change r₁ ∈ ({⟨.nonterminal 0, 0, [.nonterminal 1], 1⟩,
        ⟨.nonterminal 2, 1, [.terminal ()], 2⟩} : Finset _) at hr₁
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr₁
      rcases hr₁ with rfl | rfl
      · change ([Symbol.nonterminal (0 : Fin 3)] : List _) = .nonterminal 0 :: rest₁ at hq_eq₁
        have hrest_nil : rest₁ = [] := (List.cons.inj hq_eq₁).2.symm
        subst hrest_nil hc₁
        rcases Relation.ReflTransGen.cases_head hrest₁ with heq₂ | ⟨c₂, hstep₂, _⟩
        · have hq1 : q = 1 := congrArg LeftExtendedQueueCfg.state heq₂.symm
          subst hq1
          change (1 : Fin 3) ∈ ({2} : Set (Fin 3)) at hq
          simp at hq
        · rcases LeftExtendedQueueGrammar.step_iff.mp hstep₂ with
            ⟨r₂, hr₂, rest₂, hq_eq₂, hst₂, _⟩
          change r₂ ∈ ({⟨.nonterminal 0, 0, [.nonterminal 1], 1⟩,
            ⟨.nonterminal 2, 1, [.terminal ()], 2⟩} : Finset _) at hr₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr₂
          rcases hr₂ with rfl | rfl
          · simp at hst₂
          · simp at hq_eq₂
      · simp at hst₁
  · intro h
    cases h

/-- Literal CFG rules (1)–(5) of `main.tex:353-370` specialized to
`literalLemma3CounterexampleQueue` and an arbitrary binary code $\iota : V \times U \to \{0, 1\}^*$:
Rule (1) for $(a_0, q_0, [a_1], q_1)$ adds $S \to u \langle q_1, 1 \rangle v$ for
$u \in \nu(a_1)$ and $v \in \mu(q_1)$; Rule (3) adds $\langle q_1, 1 \rangle \to
\langle q_1, 2 \rangle$; Rule (5) for $(a_2, q_1, [()], q_2)$ adds
$\langle q_1, 2 \rangle \to ()\#$. -/
abbrev literalLemma3CFG (ι : Fin 3 → Fin 3 → List Bool) : ContextFreeGrammar Unit where
  NT := SimNT (Fin 3) (Fin 3)
  initial := .start
  rules :=
    let u := (ι 1 1).map fun b => Symbol.nonterminal (T := Unit) (SimNT.wSym (Ternary.ofBool b))
    { ⟨.start, u ++ [.nonterminal (.p1 1)] ++ u.reverse⟩,
      ⟨.p1 1, [.nonterminal (.p2 1)]⟩,
      ⟨.p2 1, [.terminal (), .nonterminal (.wSym .hash)]⟩ }

/-- Counterexample to Claim 3 for the literal construction in `main.tex:353-370`:
for every binary encoding $\iota : V \times U \to \{0, 1\}^*$, the literal CFG constructed from
`literalLemma3CounterexampleQueue` accepts `[()]` under $\{w\#w^R \mid w \in \{0, 1\}^*\}$,
whereas `literalLemma3CounterexampleQueue.language = 0`. -/
theorem literal_lemma3_construction_counterexample (ι : Fin 3 → Fin 3 → List Bool) :
    let emb : Ternary ↪ Symbol Unit (literalLemma3CFG ι).NT :=
      ⟨fun t => .nonterminal (.wSym t), fun _ _ h => by cases h; rfl⟩
    literalLemma3CounterexampleQueue.IsLemma2NormalForm ∧
    literalLemma3CounterexampleQueue.language = 0 ∧
    [()] ∈ finalizedLanguage (literalLemma3CFG ι) (Set.range emb)
      (Language.map (Equiv.ofInjective emb emb.injective) centerPalindromeLang) ∧
    finalizedLanguage (literalLemma3CFG ι) (Set.range emb)
      (Language.map (Equiv.ofInjective emb emb.injective) centerPalindromeLang) ≠
      literalLemma3CounterexampleQueue.language := by
  classical
  intro emb
  let W : Set (Symbol Unit (literalLemma3CFG ι).NT) := Set.range emb
  let eqW := Equiv.ofInjective emb emb.injective
  let u : List (Symbol Unit (SimNT (Fin 3) (Fin 3))) :=
    (ι 1 1).map fun b => .nonterminal (.wSym (Ternary.ofBool b))
  have hmem : [()] ∈ finalizedLanguage (literalLemma3CFG ι) W
      (Language.map eqW centerPalindromeLang) := by
    rw [mem_finalizedLanguage_iff]
    refine ⟨u ++ [.terminal (), .nonterminal (.wSym .hash)] ++ u.reverse, ?_, ?_, ?_, ?_⟩
    · have h1 : (literalLemma3CFG ι).Produces [.nonterminal .start]
          (u ++ [.nonterminal (.p1 1)] ++ u.reverse) := by
        refine ⟨⟨.start, u ++ [.nonterminal (.p1 1)] ++ u.reverse⟩,
          Finset.mem_insert_self _ _, ContextFreeRule.Rewrites.input_output⟩
      have h2 : (literalLemma3CFG ι).Produces
          (u ++ [.nonterminal (.p1 1)] ++ u.reverse)
          (u ++ [.nonterminal (.p2 1)] ++ u.reverse) := by
        refine ⟨⟨.p1 1, [.nonterminal (.p2 1)]⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
          ContextFreeRule.rewrites_of_exists_parts _ u u.reverse⟩
      have h3 : (literalLemma3CFG ι).Produces
          (u ++ [.nonterminal (.p2 1)] ++ u.reverse)
          (u ++ [.terminal (), .nonterminal (.wSym .hash)] ++ u.reverse) := by
        refine ⟨⟨.p2 1, [.terminal (), .nonterminal (.wSym .hash)]⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
          ContextFreeRule.rewrites_of_exists_parts _ u u.reverse⟩
      exact h1.trans_derives (h2.trans_derives h3.single)
    · have hweak_u : ∀ bs : List Bool,
          weakId W (bs.map fun b =>
            Symbol.nonterminal (T := Unit) (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3)
              (Ternary.ofBool b))) = (bs.map Ternary.ofBool).map eqW := by
        intro bs
        induction bs with
        | nil => simp
        | cons b bs ih =>
          have hb : Symbol.nonterminal (T := Unit)
              (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3) (Ternary.ofBool b)) ∈ W :=
            ⟨Ternary.ofBool b, rfl⟩
          simp only [List.map_cons, weakId_cons_of_mem hb, ih]
          rfl
      have hterm : Symbol.terminal (N := SimNT (Fin 3) (Fin 3)) () ∉ W := by
        rintro ⟨t, ht⟩; cases ht
      have hhash : Symbol.nonterminal (T := Unit)
          (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3) Ternary.hash) ∈ W := ⟨.hash, rfl⟩
      have hW : weakId W (u ++ [.terminal (), .nonterminal (.wSym .hash)] ++ u.reverse) =
          ((ι 1 1).map Ternary.ofBool ++ [Ternary.hash] ++
            ((ι 1 1).map Ternary.ofBool).reverse).map eqW := by
        simp only [u, weakId_append, hweak_u, weakId_cons_of_notMem hterm,
          weakId_cons_of_mem hhash, weakId_nil, ← List.map_reverse, List.map_append]
        rfl
      rw [hW]
      exact ⟨(ι 1 1).map Ternary.ofBool ++ [Ternary.hash] ++
          ((ι 1 1).map Ternary.ofBool).reverse,
        mem_centerPalindromeLang_iff.mpr ⟨ι 1 1, rfl⟩, rfl⟩
    · have hnw_u : ∀ bs : List Bool,
          weakIdNonW W (bs.map fun b =>
            Symbol.nonterminal (T := Unit) (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3)
              (Ternary.ofBool b))) = [] := by
        intro bs
        rw [weakIdNonW_eq_nil_iff]
        intro X hX
        rcases List.mem_map.mp hX with ⟨b, _, hb⟩
        exact ⟨Ternary.ofBool b, hb⟩
      have hhash : Symbol.nonterminal (T := Unit)
          (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3) Ternary.hash) ∈ W := ⟨.hash, rfl⟩
      simp only [u, weakIdNonW_append, hnw_u, weakIdNonW_cons_terminal,
        weakIdNonW_cons_nonterminal_of_mem hhash, weakIdNonW_nil, ← List.map_reverse,
        List.append_nil]
    · have ht_u : ∀ bs : List Bool,
          weakIdT (bs.map fun b =>
            Symbol.nonterminal (T := Unit) (SimNT.wSym (U1 := Fin 3) (U2 := Fin 3)
              (Ternary.ofBool b))) = [] := by
        intro bs
        induction bs with
        | nil => simp
        | cons _ _ ih => simp [ih]
      simp only [u, weakIdT_append, ht_u, weakIdT_cons_terminal, weakIdT_cons_nonterminal,
        weakIdT_nil, ← List.map_reverse, List.nil_append, List.append_nil]
  refine ⟨isLemma2NormalForm_literalLemma3CounterexampleQueue,
    language_literalLemma3CounterexampleQueue, hmem, ?_⟩
  intro heq
  rw [heq, language_literalLemma3CounterexampleQueue] at hmem
  exact hmem

/-- A 1-rule Lemma-2 left-extended queue grammar accepting `[()]` in a single step:
witnessing that Claim 2's $k \ge 1$ condition (`main.tex:445`) fails for 1-step derivations
under Lemma 2 alone. -/
abbrev literalClaim2CounterexampleQueue : LeftExtendedQueueGrammar Unit where
  NT := Unit
  State := Bool
  initSym := ()
  initState := false
  finalStates := {true}
  initState_notMem := by simp
  rules := { ⟨.nonterminal (), false, [.terminal ()], true⟩ }
  rules_from_notMem := by
    intro r hr
    simp only [Finset.mem_singleton] at hr
    subst hr
    simp

/-- Counterexample to the literal $k \ge 1$ bound in Claim 2 (`main.tex:445`):
`literalClaim2CounterexampleQueue` satisfies Lemma 2 and accepts `[()]`, yet every step from
`initCfg` lands immediately in a final state (so no derivation has $k \ge 1$ intermediate
non-final states $q_1 \in U \setminus D$). -/
theorem literal_claim2_counterexample :
    literalClaim2CounterexampleQueue.IsLemma2NormalForm ∧
    [()] ∈ literalClaim2CounterexampleQueue.language ∧
    ∀ c₁, literalClaim2CounterexampleQueue.Step literalClaim2CounterexampleQueue.initCfg c₁ →
      c₁.state ∈ literalClaim2CounterexampleQueue.finalStates := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LeftExtendedQueueGrammar.isLemma2NormalForm_iff]
    intro r hr
    change r ∈ ({⟨.nonterminal (), false, [.terminal ()], true⟩} : Finset _) at hr
    simp only [Finset.mem_singleton] at hr
    subst hr
    exact ⟨⟨(), rfl⟩, by change false ∉ ({true} : Set Bool); simp, Or.inr ⟨[()], rfl⟩⟩
  · rw [LeftExtendedQueueGrammar.mem_language_iff]
    refine ⟨[.nonterminal ()], true, by change true ∈ ({true} : Set Bool); simp, ?_⟩
    refine Relation.ReflTransGen.single ?_
    rw [LeftExtendedQueueGrammar.step_iff]
    exact ⟨⟨.nonterminal (), false, [.terminal ()], true⟩, Finset.mem_singleton_self _,
      [], LeftExtendedQueueGrammar.initCfg_queue _, LeftExtendedQueueGrammar.initCfg_state _,
      by simp [LeftExtendedQueueGrammar.initCfg_history]⟩
  · intro c₁ hstep
    rcases LeftExtendedQueueGrammar.step_iff.mp hstep with ⟨r, hr, _, _, _, hc₁⟩
    change r ∈ ({⟨.nonterminal (), false, [.terminal ()], true⟩} : Finset _) at hr
    simp only [Finset.mem_singleton] at hr
    subst hr hc₁
    change true ∈ ({true} : Set Bool)
    simp

end Papers.arxiv_2309_08719
