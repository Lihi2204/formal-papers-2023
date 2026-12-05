module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Mitrana, Mihaela Păun, "On the
   Degree of Extension of Some Models Defining Non-Regular Languages", arXiv:2309.02749,
   https://arxiv.org/abs/2309.02749, DOI: https://doi.org/10.4204/EPTCS.386.3. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02749.CFGRecognitionTM
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Complexity.Classes.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Combinators.Transducer
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.StreamFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.NormalForm
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.Tidy.Basic
import Cslib.Computability.Machines.Turing.MultiTape.Combinators.AlmostConstant
import Mathlib.Computability.DFA
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part 8c): Recognition Time for Quasi-CNF Grammars (`main.tex:310-312`)

Formalization of the Theorem at `main.tex:310-312` of Victor Mitrana and
Mihaela Păun, *"On the Degree of Extension of Some Models Defining Non-Regular Languages"*
(`arXiv:2309.02749`):

> Let $G$ be a context-free grammar in quasi Chomsky normal form generating a non-regular language
> such that $dnreg_G(n) \le f(n)$. Then $L(G)$ is recognizable in $\mathcal{O}(n \cdot p^{f(n)})$
> time, where $p$ is the number of nonterminals of $G$.

## Main definitions

* `Papers.arxiv_2309_02749.encFixedWord`: fixed-width binary word encoding for any finite
  terminal alphabet `T`, with `|(encFixedWord T) w| = fixedWordWidth T * w.length`.
* `Papers.arxiv_2309_02749.fixedBitsReader`: finite-state `InputReader` reading one fixed-width
  token in exact linear time.

## Main results

* `two_le_card_nt_of_qcnf_not_regular`: any QCNF grammar generating a non-regular language has at
  least `2` nonterminals (`2 ≤ Fintype.card G.NT`).
* `qcnf_recognition_with_bound`: two-input multi-tape TM recognition taking `(k, w)` with zero
  computability assumption on `f`, running in `O((|w| + 1) * p ^ k)` time and `O(|w| + p ^ k)`
  space.
* `qcnf_mem_dtime_of_computable_bound`: genuine `Cslib.Complexity.DTIME` recognition in
  `O(n * p ^ f n)` time whenever `f n` is computable from `n` in `O(n * p ^ f n)` time and space.
* `qcnf_mem_dtime_of_timeConstructible`: corollary for any `Cslib.Complexity.TimeConstructible f`.
* `qcnf_mem_dtime_bool`: `G.language ∈ Cslib.Complexity.DTIME encBits (fun n ↦ n * p ^ f n)` over
  the binary alphabet `T = Bool`.
* `qcnf_mem_dtime_log`: unconditional quadratic-time corollary (,
  `main.tex:308`): when `dnregGrammar G n ≤ Nat.log p n`, `G.language` belongs to `DTIME` with
  time `O(n ^ 2)` and no external constructibility hypothesis.
-/

public section

namespace Papers.arxiv_2309_02749

open Turing Turing.MultiTapeTM

/-! ### Section 1: Non-regular QCNF grammars have at least two nonterminals -/

section CardNT

private lemma one_nt_qcnf_derives_inv {T : Type*} (G : ContextFreeGrammar T)
    (hQ : IsQuasiChomskyNormalForm G) [Subsingleton G.NT] :
    let S := G.initial
    let P_bin : Prop := ⟨S, [.nonterminal S, .nonterminal S]⟩ ∈ G.rules
    let P_term (a : T) : Prop := ⟨S, [.terminal a]⟩ ∈ G.rules
    let P_rlin (a : T) : Prop := ⟨S, [.terminal a, .nonterminal S]⟩ ∈ G.rules
    ∀ σ : List (Symbol T G.NT), G.Derives [.nonterminal S] σ →
      (∀ a : T, Symbol.terminal a ∈ σ → P_rlin a ∨ P_term a) ∧
      (¬ P_bin →
        ∀ i (hi : i + 1 < σ.length), ∃ a, σ[i] = Symbol.terminal a ∧ P_rlin a) ∧
      (∃ hne : σ ≠ [], ∀ a, σ.getLast hne = Symbol.terminal a → P_term a) := by
  intro S P_bin P_term P_rlin σ hder
  induction hder with
  | refl =>
    exact ⟨by simp, fun _ i hi ↦ by simp at hi, ⟨by simp, fun a ha ↦ by simp at ha⟩⟩
  | @tail u v _ hprod ih =>
    rcases ih with ⟨h1, h2, hne_u, hlast_u⟩
    rcases hprod with ⟨r, hr, hrew⟩
    obtain ⟨p, q, rfl, rfl⟩ := ContextFreeRule.rewrites_iff.mp hrew
    cases r with
    | mk lhs rhs =>
      have hA : lhs = S := Subsingleton.elim _ _
      subst hA
      have hshape := hQ ⟨S, rhs⟩ hr
      dsimp only at hshape h1 h2 hne_u hlast_u ⊢
      have h1' : ∀ a : T, Symbol.terminal a ∈ p ++ rhs ++ q → P_rlin a ∨ P_term a := by
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (hp | ho) | hq
        · exact h1 a (by simp [hp])
        · rcases hshape with ⟨b, ho'⟩ | ⟨b, C, ho'⟩ | ⟨B, C, ho'⟩
          · rw [ho'] at hr ho
            simp only [List.mem_singleton, Symbol.terminal.injEq] at ho
            subst ho; exact Or.inr (by simpa [P_term] using hr)
          · have hC : C = S := Subsingleton.elim _ _
            subst hC; rw [ho'] at hr ho
            simp only [List.mem_cons, List.not_mem_nil, or_false, Symbol.terminal.injEq,
              reduceCtorEq] at ho
            subst ho; exact Or.inl (by simpa [P_rlin] using hr)
          · rw [ho'] at ho; simp at ho
        · exact h1 a (by simp [hq])
      have h2' : ¬ P_bin →
          ∀ i (hi : i + 1 < (p ++ rhs ++ q).length),
            ∃ a, (p ++ rhs ++ q)[i] = Symbol.terminal a ∧ P_rlin a := by
        intro hnb
        have h2i := h2 hnb
        have hqnil : q = [] := by
          cases hq : q with
          | nil => rfl
          | cons x xs =>
            rcases h2i p.length (by simp [hq]) with ⟨a, ha, _⟩
            simp [hq] at ha
        subst hqnil
        have hp_rlin : ∀ i (hi : i < p.length), ∃ a, p[i] = Symbol.terminal a ∧ P_rlin a := by
          intro i hi
          have hlt : i + 1 < (p ++ [Symbol.nonterminal S] ++ []).length := by simp; omega
          simpa [List.getElem_append_left hi] using h2i i hlt
        simp only [List.append_nil]
        rcases hshape with ⟨b, ho'⟩ | ⟨b, C, ho'⟩ | ⟨B, C, ho'⟩
        · subst ho'
          intro i hi
          have hip : i < p.length := by simp at hi; omega
          rw [List.getElem_append_left hip]; exact hp_rlin i hip
        · have hC : C = S := Subsingleton.elim _ _
          subst hC; subst ho'
          have hrb : P_rlin b := by simpa [P_rlin] using hr
          intro i hi
          by_cases hip : i < p.length
          · rw [List.getElem_append_left hip]; exact hp_rlin i hip
          · have hieq : i = p.length := by simp at hi; omega
            subst hieq
            exact ⟨b, by simp, hrb⟩
        · have hB : B = S := Subsingleton.elim _ _
          have hC : C = S := Subsingleton.elim _ _
          subst hB; subst hC
          exact absurd (by simpa [P_bin, ho'] using hr) hnb
      have ho_ne : rhs ≠ [] := by
        rcases hshape with ⟨_, ho'⟩ | ⟨_, _, ho'⟩ | ⟨_, _, ho'⟩ <;> simp [ho']
      have hne_v : p ++ rhs ++ q ≠ [] := by intro hv; simp [ho_ne] at hv
      have h3' : ∀ a, (p ++ rhs ++ q).getLast hne_v = Symbol.terminal a → P_term a := by
        intro a ha
        cases hq : q with
        | cons x xs =>
          subst hq
          rw [List.getLast_append_of_ne_nil _ (by simp)] at ha
          have hu_last : (p ++ [Symbol.nonterminal S] ++ x :: xs).getLast hne_u =
              Symbol.terminal a := by
            rw [List.getLast_append_of_ne_nil _ (by simp)]; exact ha
          exact hlast_u a hu_last
        | nil =>
          subst hq
          simp only [List.append_nil] at ha
          rw [List.getLast_append_of_ne_nil _ ho_ne] at ha
          rcases hshape with ⟨b, ho'⟩ | ⟨b, C, ho'⟩ | ⟨B, C, ho'⟩
          · simp only [ho', List.getLast_singleton, Symbol.terminal.injEq] at ha
            subst ha; simpa [P_term, ho'] using hr
          · simp [ho'] at ha
          · simp [ho'] at ha
      exact ⟨h1', h2', hne_v, h3'⟩

private lemma one_nt_qcnf_derives_of_rlin {T : Type*} (G : ContextFreeGrammar T)
    (w : List T) (hw : ∀ a ∈ w, ⟨G.initial, [.terminal a, .nonterminal G.initial]⟩ ∈ G.rules) :
    G.Derives [.nonterminal G.initial] (w.map .terminal ++ [.nonterminal G.initial]) := by
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | cons a w ih =>
    have h1 : G.Produces [.nonterminal G.initial] [.terminal a, .nonterminal G.initial] :=
      ⟨⟨G.initial, [.terminal a, .nonterminal G.initial]⟩, hw a List.mem_cons_self, by
        simpa using (ContextFreeRule.Rewrites.input_output
          (r := ⟨G.initial, [.terminal a, .nonterminal G.initial]⟩))⟩
    have h2 : G.Derives [.terminal a, .nonterminal G.initial]
        ([.terminal a] ++ (w.map .terminal ++ [.nonterminal G.initial])) :=
      ContextFreeGrammar.Derives.append_left (ih fun b hb ↦ hw b (List.mem_cons_of_mem a hb))
        [.terminal a]
    simpa [List.cons_append] using Relation.ReflTransGen.head h1 h2

private lemma one_nt_qcnf_derives_bin {T : Type*} (G : ContextFreeGrammar T)
    (hbin : ⟨G.initial, [.nonterminal G.initial, .nonterminal G.initial]⟩ ∈ G.rules)
    (w : List T) (hne : w ≠ [])
    (hall : ∀ a ∈ w,
      ⟨G.initial, [.terminal a, .nonterminal G.initial]⟩ ∈ G.rules ∨
      ⟨G.initial, [.terminal a]⟩ ∈ G.rules)
    (hlast : ⟨G.initial, [.terminal (w.getLast hne)]⟩ ∈ G.rules) :
    w ∈ G.language := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih =>
    cases w with
    | nil =>
      simp only [List.getLast_singleton] at hlast
      exact Relation.ReflTransGen.single ⟨⟨G.initial, [.terminal a]⟩, hlast, by
        simpa using (ContextFreeRule.Rewrites.input_output (r := ⟨G.initial, [.terminal a]⟩))⟩
    | cons b bs =>
      have hw_ne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hw_mem : (b :: bs) ∈ G.language :=
        ih hw_ne (fun c hc ↦ hall c (List.mem_cons_of_mem a hc)) (by simpa using hlast)
      rcases hall a List.mem_cons_self with hrlin | hterm
      · have h1 : G.Produces [.nonterminal G.initial] [.terminal a, .nonterminal G.initial] :=
          ⟨⟨G.initial, [.terminal a, .nonterminal G.initial]⟩, hrlin, by
            simpa using (ContextFreeRule.Rewrites.input_output
              (r := ⟨G.initial, [.terminal a, .nonterminal G.initial]⟩))⟩
        have h2 : G.Derives [.terminal a, .nonterminal G.initial]
            ([.terminal a] ++ (b :: bs).map .terminal) :=
          ContextFreeGrammar.Derives.append_left hw_mem [.terminal a]
        exact Relation.ReflTransGen.head h1 (by simpa using h2)
      · have h1 : G.Produces [.nonterminal G.initial]
            [.nonterminal G.initial, .nonterminal G.initial] :=
          ⟨⟨G.initial, [.nonterminal G.initial, .nonterminal G.initial]⟩, hbin, by
            simpa using (ContextFreeRule.Rewrites.input_output
              (r := ⟨G.initial, [.nonterminal G.initial, .nonterminal G.initial]⟩))⟩
        have h2 : G.Derives [.nonterminal G.initial, .nonterminal G.initial]
            ([.terminal a] ++ [.nonterminal G.initial]) :=
          ContextFreeGrammar.Derives.append_right
            (Relation.ReflTransGen.single ⟨⟨G.initial, [.terminal a]⟩, hterm, by
              simpa using (ContextFreeRule.Rewrites.input_output
                (r := ⟨G.initial, [.terminal a]⟩))⟩)
            [.nonterminal G.initial]
        have h3 : G.Derives ([.terminal a] ++ [.nonterminal G.initial])
            ([.terminal a] ++ (b :: bs).map .terminal) :=
          ContextFreeGrammar.Derives.append_left hw_mem [.terminal a]
        exact Relation.ReflTransGen.head h1 (h2.trans (by simpa using h3))

private lemma one_nt_qcnf_isRegular {T : Type*} (G : ContextFreeGrammar T)
    (hQ : IsQuasiChomskyNormalForm G) [Subsingleton G.NT] : G.language.IsRegular := by
  classical
  let S := G.initial
  let P_bin : Prop := ⟨S, [.nonterminal S, .nonterminal S]⟩ ∈ G.rules
  let P_term (a : T) : Prop := ⟨S, [.terminal a]⟩ ∈ G.rules
  let P_rlin (a : T) : Prop := ⟨S, [.terminal a, .nonterminal S]⟩ ∈ G.rules
  by_cases hbin : P_bin
  · let M : DFA T (Fin 3) :=
      { step := fun q a ↦
          if q = 2 then 2
          else if P_term a then 1
          else if P_rlin a then 0
          else 2
        start := 0
        accept := {1} }
    refine ⟨Fin 3, inferInstance, M, ?_⟩
    have heval : ∀ (u : List T) (q : Fin 3), q ≠ 2 →
        (M.evalFrom q u = 1 ↔
          (u = [] ∧ q = 1) ∨
          ((∀ a ∈ u, P_rlin a ∨ P_term a) ∧ ∃ hu : u ≠ [], P_term (u.getLast hu))) := by
      intro u
      induction u with
      | nil => intro q _; simp [M]
      | cons a u ih =>
        intro q hq2
        rw [DFA.evalFrom_cons]
        have hdead : ∀ v : List T, M.evalFrom 2 v = 2 := by
          intro v; induction v with
          | nil => rfl
          | cons x xs ihv => rw [DFA.evalFrom_cons]; exact ihv
        by_cases ht : P_term a
        · have hs : M.step q a = 1 := by simp [M, hq2, ht]
          rw [hs, ih 1 (by decide)]
          cases u with
          | nil => simp [ht]
          | cons b bs =>
            simp only [false_and, false_or, List.forall_mem_cons,
              List.getLast_cons (List.cons_ne_nil b bs), ne_eq, List.cons_ne_nil,
              not_false_eq_true, exists_true_left, ht, or_true, true_and]
        · by_cases hr : P_rlin a
          · have hs : M.step q a = 0 := by simp [M, hq2, ht, hr]
            rw [hs, ih 0 (by decide)]
            cases u with
            | nil => simp [ht]
            | cons b bs =>
              simp only [false_and, false_or, List.forall_mem_cons,
                List.getLast_cons (List.cons_ne_nil b bs), ne_eq, List.cons_ne_nil,
                not_false_eq_true, exists_true_left, hr, true_or, true_and]
          · have hs : M.step q a = 2 := by simp [M, hq2, ht, hr]
            rw [hs, hdead]
            simp only [show (2 : Fin 3) ≠ 1 by decide, false_iff, not_or, not_and]
            exact ⟨fun h _ ↦ List.cons_ne_nil _ _ h, fun hall _ ↦
              (hall a List.mem_cons_self).elim hr ht⟩
    ext w
    change M.evalFrom 0 w = 1 ↔ w ∈ G.language
    rw [heval w 0 (by decide)]
    simp only [show (0 : Fin 3) ≠ 1 by decide, and_false, false_or]
    constructor
    · rintro ⟨hall, hwne, hlast⟩
      exact one_nt_qcnf_derives_bin G hbin w hwne hall hlast
    · intro hw
      have hinv := one_nt_qcnf_derives_inv G hQ (w.map .terminal) hw
      have hall : ∀ a ∈ w, P_rlin a ∨ P_term a := fun a ha ↦
        hinv.1 a (List.mem_map.mpr ⟨a, ha, rfl⟩)
      rcases hinv.2.2 with ⟨hne_map, hlast_map⟩
      have hwne : w ≠ [] := fun h0 ↦ hne_map (by simp [h0])
      refine ⟨hall, hwne, hlast_map (w.getLast hwne) ?_⟩
      rw [List.getLast_map]
  · let M : DFA T (Fin 4) :=
      { step := fun q a ↦
          if q = 0 ∨ q = 1 then
            if P_rlin a ∧ P_term a then 1
            else if P_rlin a then 0
            else if P_term a then 2
            else 3
          else 3
        start := 0
        accept := {1, 2} }
    refine ⟨Fin 4, inferInstance, M, ?_⟩
    have hdead : ∀ (q : Fin 4) (v : List T), q ≠ 0 → q ≠ 1 → v ≠ [] → M.evalFrom q v = 3 := by
      intro q v hq0 hq1 hv
      cases v with
      | nil => exact absurd rfl hv
      | cons x xs =>
        rw [DFA.evalFrom_cons]
        have hs : M.step q x = 3 := by simp [M, hq0, hq1]
        rw [hs]
        clear hq0 hq1 hv hs q x
        induction xs with
        | nil => rfl
        | cons y ys ihy =>
          rw [DFA.evalFrom_cons]
          have : M.step 3 y = 3 := by simp [M]
          rw [this, ihy]
    have heval : ∀ (u : List T) (q : Fin 4), q = 0 ∨ q = 1 →
        (M.evalFrom q u ∈ ({1, 2} : Set (Fin 4)) ↔
          (u = [] ∧ q = 1) ∨
          ((∀ i (hi : i + 1 < u.length), P_rlin u[i]) ∧
            ∃ hu : u ≠ [], P_term (u.getLast hu))) := by
      intro u
      induction u with
      | nil =>
        intro q hq
        rcases hq with rfl | rfl <;> simp [M]
      | cons a u ih =>
        intro q hq
        rw [DFA.evalFrom_cons]
        by_cases hrt : P_rlin a ∧ P_term a
        · have hs : M.step q a = 1 := by simp [M, hq, hrt]
          rw [hs, ih 1 (Or.inr rfl)]
          cases u with
          | nil => simp [hrt.2]
          | cons b bs =>
            simp only [false_and, false_or, List.getLast_cons (List.cons_ne_nil b bs), ne_eq,
              List.cons_ne_nil, not_false_eq_true, exists_true_left]
            constructor
            · rintro ⟨h1, hlast⟩
              refine ⟨fun i hi ↦ ?_, hlast⟩
              cases i with
              | zero => exact hrt.1
              | succ i => exact h1 i (by simp only [List.length_cons] at hi ⊢; omega)
            · rintro ⟨h1, hlast⟩
              exact ⟨fun i hi ↦ h1 (i + 1) (by simp only [List.length_cons] at hi ⊢; omega), hlast⟩
        · by_cases hr : P_rlin a
          · have hnt : ¬ P_term a := fun ht ↦ hrt ⟨hr, ht⟩
            have hs : M.step q a = 0 := by simp [M, hq, hr, hnt]
            rw [hs, ih 0 (Or.inl rfl)]
            cases u with
            | nil => simp [hnt]
            | cons b bs =>
              simp only [false_and, false_or, List.getLast_cons (List.cons_ne_nil b bs), ne_eq,
                List.cons_ne_nil, not_false_eq_true, exists_true_left]
              constructor
              · rintro ⟨h1, hlast⟩
                refine ⟨fun i hi ↦ ?_, hlast⟩
                cases i with
                | zero => exact hr
                | succ i => exact h1 i (by simp only [List.length_cons] at hi ⊢; omega)
              · rintro ⟨h1, hlast⟩
                exact ⟨fun i hi ↦ h1 (i + 1) (by simp only [List.length_cons] at hi ⊢; omega),
                  hlast⟩
          · by_cases ht : P_term a
            · have hs : M.step q a = 2 := by simp [M, hq, hr, ht]
              rw [hs]
              cases u with
              | nil => simp [ht]
              | cons b bs =>
                rw [hdead 2 (b :: bs) (by decide) (by decide) (List.cons_ne_nil _ _)]
                simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                  show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, or_self,
                  false_iff, not_or, not_and]
                exact ⟨fun h _ ↦ List.cons_ne_nil _ _ h, fun h1 _ ↦ hr (h1 0 (by simp))⟩
            · have hs : M.step q a = 3 := by simp [M, hq, hr, ht]
              rw [hs]
              have h3 : M.evalFrom 3 u = 3 := by
                cases u with
                | nil => rfl
                | cons b bs =>
                  exact hdead 3 (b :: bs) (by decide) (by decide) (List.cons_ne_nil _ _)
              rw [h3]
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff,
                show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, or_self,
                false_iff, not_or, not_and]
              refine ⟨fun h _ ↦ List.cons_ne_nil _ _ h, fun h1 h2 ↦ ?_⟩
              cases u with
              | nil => rcases h2 with ⟨_, ht'⟩; exact ht ht'
              | cons b bs => exact hr (h1 0 (by simp))
    ext w
    change M.evalFrom 0 w ∈ ({1, 2} : Set (Fin 4)) ↔ w ∈ G.language
    rw [heval w 0 (Or.inl rfl)]
    simp only [show (0 : Fin 4) ≠ 1 by decide, and_false, false_or]
    constructor
    · rintro ⟨h1, hwne, hlast⟩
      cases w using List.reverseRecOn with
      | nil => exact absurd rfl hwne
      | append_singleton u a =>
        have hu : ∀ b ∈ u, P_rlin b := by
          intro b hb
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
          have hlt : i + 1 < (u ++ [a]).length := by simp; omega
          simpa [List.getElem_append_left hi] using h1 i hlt
        have hta : P_term a := by simpa using hlast
        have hder1 := one_nt_qcnf_derives_of_rlin G u hu
        have hstep : G.Derives [.nonterminal S] [.terminal a] :=
          Relation.ReflTransGen.single ⟨⟨S, [.terminal a]⟩, hta, by
            simpa using (ContextFreeRule.Rewrites.input_output (r := ⟨S, [.terminal a]⟩))⟩
        simpa [List.map_append] using
          hder1.trans (ContextFreeGrammar.Derives.append_left hstep (u.map .terminal))
    · intro hw
      have hinv := one_nt_qcnf_derives_inv G hQ (w.map .terminal) hw
      have h2i := hinv.2.1 hbin
      rcases hinv.2.2 with ⟨hne_map, hlast_map⟩
      have hwne : w ≠ [] := fun h0 ↦ hne_map (by simp [h0])
      refine ⟨fun i hi ↦ ?_, hwne, hlast_map (w.getLast hwne) (by rw [List.getLast_map])⟩
      rcases h2i i (by simpa using hi) with ⟨a, ha, hra⟩
      simp only [List.getElem_map, Symbol.terminal.injEq] at ha
      rwa [ha]

/-- Any context-free grammar in quasi Chomsky normal form generating a non-regular language has at
least two nonterminals. -/
theorem two_le_card_nt_of_qcnf_not_regular {T : Type*} (G : ContextFreeGrammar T)
    [Fintype G.NT] (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular) :
    2 ≤ Fintype.card G.NT := by
  by_contra hlt
  have hle : Fintype.card G.NT ≤ 1 := by omega
  have : Subsingleton G.NT := Fintype.card_le_one_iff_subsingleton.mp hle
  exact hNR (one_nt_qcnf_isRegular G hQ)

end CardNT

/-! ### Section 2: Fixed-width word encoding and `fixedBitsReader` -/

section FixedWordEncoding

/-- Fixed-width binary encoding of words over a finite terminal alphabet `T`, mapping each symbol
`a : T` to its `fixedWordWidth T`-bit codeword `fixedWordTok T a`. -/
@[expose] noncomputable def encFixedWord (T : Type) [Fintype T] : List T ↪ List Bool where
  toFun w := w.flatMap (fixedWordTok T)
  inj' := by
    intro w₁ w₂ heq
    induction w₁ generalizing w₂ with
    | nil =>
      cases w₂ with
      | nil => rfl
      | cons b u =>
        have hpos := fixedWordWidth_pos T
        have hlen := congrArg List.length heq
        simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
          length_fixedWordTok] at hlen
        omega
    | cons a v ih =>
      cases w₂ with
      | nil =>
        have hpos := fixedWordWidth_pos T
        have hlen := congrArg List.length heq
        simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append,
          length_fixedWordTok] at hlen
        omega
      | cons b u =>
        simp only [List.flatMap_cons] at heq
        have hlen_eq : (fixedWordTok T a).length = (fixedWordTok T b).length := by
          simp [length_fixedWordTok]
        have htok : fixedWordTok T a = fixedWordTok T b := List.append_inj_left heq hlen_eq
        have hrest : v.flatMap (fixedWordTok T) = u.flatMap (fixedWordTok T) :=
          List.append_inj_right heq hlen_eq
        rw [(fixedWordTok T).injective htok, ih hrest]

/-- Unfolding lemma for `encFixedWord`. -/
theorem encFixedWord_apply {T : Type} [Fintype T] (w : List T) :
    encFixedWord T w = w.flatMap (fixedWordTok T) := rfl

/-- The encoded bit-length of `w : List T` under `encFixedWord T` is
`fixedWordWidth T * w.length`. -/
@[simp]
theorem length_encFixedWord {T : Type} [Fintype T] (w : List T) :
    (encFixedWord T w).length = fixedWordWidth T * w.length := by
  induction w with
  | nil => simp [encFixedWord_apply]
  | cons a w ih =>
    simp only [encFixedWord_apply, List.flatMap_cons, List.length_append, length_fixedWordTok,
      List.length_cons] at ih ⊢
    rw [ih]; ring

/-- Finite-state `InputReader` that reads exactly `b` bits (with `0 < b`) and emits them verbatim.
-/
def fixedBitsReader (b : ℕ) (hb : 0 < b) : InputReader Bool (Fin b) where
  q₀ := ⟨0, hb⟩
  step i bit :=
    if h : i.val + 1 < b then (some ⟨i.val + 1, h⟩, some bit) else (none, some bit)

private lemma read_fixedBitsReader_aux (b : ℕ) (hb : 0 < b) (u rest : List Bool) :
    ∀ (k : ℕ) (hk : k < b), k + u.length = b →
      (fixedBitsReader b hb).read ⟨k, hk⟩ (u ++ rest) = (u, u.length) := by
  induction u with
  | nil => intro k hk hsum; simp at hsum; omega
  | cons bit u ih =>
    intro k hk hsum
    simp only [List.cons_append, List.length_cons] at hsum ⊢
    by_cases hlt : k + 1 < b
    · have hstep : (fixedBitsReader b hb).step ⟨k, hk⟩ bit =
          (some ⟨k + 1, hlt⟩, some bit) := by
        simp [fixedBitsReader, hlt]
      rw [InputReader.read, hstep]
      dsimp only
      rw [ih (k + 1) hlt (by omega)]
      simp [Option.toList]
    · have hu0 : u = [] := by
        cases u with
        | nil => rfl
        | cons _ _ => simp at hsum; omega
      subst hu0
      have hstep : (fixedBitsReader b hb).step ⟨k, hk⟩ bit = (none, some bit) := by
        simp [fixedBitsReader, hlt]
      rw [InputReader.read, hstep]
      simp [Option.toList]

/-- Reading a `b`-bit token followed by `rest` with `fixedBitsReader b hb` returns the token and
advances the cursor by `b`. -/
theorem read_fixedBitsReader (b : ℕ) (hb : 0 < b) (tok rest : List Bool)
    (htok : tok.length = b) :
    (fixedBitsReader b hb).read (fixedBitsReader b hb).q₀ (tok ++ rest) = (tok, b) := by
  simpa [fixedBitsReader, htok] using
    read_fixedBitsReader_aux b hb tok rest 0 hb (by omega)

end FixedWordEncoding

/-! ### Section 3: Streaming QCNF recognition via `streamFold` and `streamFold_pair_sum` -/

section StreamingRecognition

private lemma streamState_eq_foldl {α σ : Type*} (s₀ : σ) (next : σ × α → σ)
    (l : List α) (j : ℕ) (hj : j ≤ l.length) :
    streamState s₀ next l j = (l.take j).foldl (fun s a ↦ next (s, a)) s₀ := by
  induction j with
  | zero => simp [streamState]
  | succ j ih =>
    rw [streamState_succ _ _ _ (by omega), ih (by omega),
      List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
      List.foldl_nil]

private lemma streamEmit_nil_eq_nil {α σ : Type*} (next : σ × α → σ)
    (s₀ : σ) (l : List α) :
    streamEmit next (fun _ ↦ ([] : List Bool)) s₀ l = [] := by
  induction l generalizing s₀ with
  | nil => rfl
  | cons a l ih => simp [streamEmit, ih]

/-- Streaming multi-tape TM complexity of `acceptsLevels G eNT hp (bound w) w` given a
`ComputableInO` certificate for computing `bound w` from `encFixedWord T w`. -/
theorem acceptsLevels_stream_computableInO {T : Type} [Fintype T] [DecidableEq T]
    (G : ContextFreeGrammar T) {p : ℕ} (eNT : G.NT ≃ Fin p) [DecidableEq G.NT] (hp : 2 ≤ p)
    {bound : List T → ℕ} {Tb Sb : List T → ℕ}
    (hbound : ComputableInO bound (encFixedWord T) encNat Tb Sb) :
    ComputableInO (fun w : List T ↦ acceptsLevels G eNT hp (bound w) w)
      (encFixedWord T) encBool
      (fun w ↦ Tb w + (w.length + 1) * p ^ bound w)
      (fun w ↦ Sb w + p ^ bound w) := by
  let b := fixedWordWidth T
  have hb : 0 < b := fixedWordWidth_pos T
  let init : List T → LevelTable p := fun w ↦ initLevels G eNT hp (bound w)
  let next : LevelTable p × T → LevelTable p := fun q ↦ stepLevels G eNT hp q.1 q.2
  have hinitO : ComputableInO init (encFixedWord T) (encLevelTable p)
      (fun w ↦ Tb w + p ^ bound w) (fun w ↦ Sb w + p ^ bound w) :=
    (initLevels_computableInO G eNT hp).comp hbound
  have hstepO := stepLevels_computableInO G eNT hp
  have hfinO := acceptsLevelTable_computableInO (p := p)
  obtain ⟨cI, hI, -⟩ := Internal.NormalForm.inO hinitO
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO hstepO
  obtain ⟨cF, hF, -⟩ := Internal.NormalForm.inO hfinO
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair (encLevelTable p) (fixedWordTok T)) (encOut := encBits) ([] : List Bool)
  have hst_len : ∀ (w : List T) (j : ℕ), j ≤ w.length →
      (encLevelTable p (streamState (init w) next w j)).length ≤ (4 * p + 4) * p ^ bound w := by
    intro w j hj
    rw [streamState_eq_foldl _ _ _ _ hj]
    refine length_encLevelTable_le hp ?_
    exact length_foldl_stepLevels G eNT hp (bound w) (w.take j)
  let L (w : List T) : ℕ := (4 * p + 4) * p ^ bound w + b
  let tMax (w : List T) : ℕ := cN * (L w + 1) + (2 * cE + 2)
  let sMax (w : List T) : ℕ := cN * (L w + 1)
  obtain ⟨K, hK⟩ := ComputableTidilyInTimeAndSpace.streamFold
    (g := fun w : List T ↦ acceptsLevels G eNT hp (bound w) w)
    (encIn := encFixedWord T) (encOut := encBool)
    (encS := encLevelTable p) (encA := fixedWordTok T) (encE := encBits) (encF := encBool)
    (fixedBitsReader b hb) (fixedWordTok T) (fun a ↦ fixedWordTok_ne_nil T a)
    (fun a rest ↦ by
      simpa [length_fixedWordTok, b] using
        read_fixedBitsReader b hb (fixedWordTok T a) rest (length_fixedWordTok T a))
    id (fun _ ↦ rfl)
    (init := init) (next := next) (emit := fun _ ↦ ([] : List Bool))
    (finish := acceptsLevelTable)
    hI hN hE.computableTidilyInTimeAndSpace hF
    (fun w ↦ by
      simp only [encBits_apply, id_eq, streamEmit_nil_eq_nil, List.nil_append]
      rw [streamState_eq_foldl _ _ _ _ le_rfl, List.take_length]
      rfl)
    (tMax := tMax) (sMax := sMax) (lMax := L)
    (fun w j hj ↦ by
      simp only [id_eq] at hj ⊢
      have hs := hst_len w j hj.le
      have hmul : cN * ((encLevelTable p (streamState (init w) next w j)).length + 1) ≤
          cN * (L w + 1) := Nat.mul_le_mul_left cN (by dsimp only [L]; omega)
      dsimp only [tMax]; omega)
    (fun w j hj ↦ by
      simp only [id_eq] at hj ⊢
      have hs := hst_len w j hj.le
      have hmul : cN * ((encLevelTable p (streamState (init w) next w j)).length + 1) ≤
          cN * (L w + 1) := Nat.mul_le_mul_left cN (by dsimp only [L]; omega)
      dsimp only [sMax]; omega)
    (fun w j hj ↦ by
      simp only [id_eq] at hj ⊢
      exact (hst_len w j hj).trans (by dsimp only [L]; omega))
    (fun w j _ ↦ by simp only [id_eq, length_fixedWordTok, L, b]; omega)
  let A : ℕ := 4 * p + 4 + b + 4
  let M : ℕ := cI + (cF + cN + 2 * cE + b + 8) * A + 1
  let C : ℕ := K * M + 1
  refine ComputableInO.of_bounds
    (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hK) C
    (fun w ↦ ?_) (fun w ↦ ?_) (fun w ↦ ?_)
  · simp only [id_eq]
    set P := p ^ bound w
    set W := (w.length + 1) * P
    have hp_pos : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hP_le_W : P ≤ W := by
      simpa only [W] using Nat.le_mul_of_pos_left P (Nat.succ_pos w.length)
    have hwP_le_W : w.length * P ≤ W := Nat.mul_le_mul_right P (Nat.le_succ w.length)
    have hL_le : L w + 1 ≤ A * P := by
      have h1 : (4 * p + 4) * P + b + 1 ≤ (4 * p + 4) * P + (b + 4) * P := by nlinarith
      have h2 : A * P = (4 * p + 4) * P + (b + 4) * P := by dsimp only [A]; ring
      change (4 * p + 4) * P + b + 1 ≤ A * P
      omega
    have hfin_le : (encLevelTable p (streamState (init w) next w w.length)).length + 1 ≤ A * P := by
      have hs : (encLevelTable p (streamState (init w) next w w.length)).length ≤ (4 * p + 4) * P :=
        hst_len w w.length le_rfl
      have h1 : (4 * p + 4) * P + 1 ≤ (4 * p + 4) * P + (b + 4) * P := by nlinarith
      have h2 : A * P = (4 * p + 4) * P + (b + 4) * P := by dsimp only [A]; ring
      omega
    have hF_le : cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1) ≤
        (cF * A) * W := by
      calc cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1)
          ≤ cF * (A * P) := Nat.mul_le_mul_left cF hfin_le
        _ = (cF * A) * P := by ring
        _ ≤ (cF * A) * W := Nat.mul_le_mul_left _ hP_le_W
    have hI_le : cI * (Tb w + P + 1) ≤ cI * (Tb w + W + 1) :=
      Nat.mul_le_mul_left cI (by omega)
    have hN_le : cN * (L w + 1) ≤ (cN * A) * P := by
      calc cN * (L w + 1) ≤ cN * (A * P) := Nat.mul_le_mul_left cN hL_le
        _ = (cN * A) * P := by ring
    have hstep_le : tMax w + L w + 1 ≤ ((cN + 2 * cE + 3) * A) * P := by
      have h2E : 2 * cE + 2 ≤ (2 * cE + 2) * (A * P) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by dsimp only [A]; omega) hp_pos)
      have hsum : (cN * A) * P + (2 * cE + 2) * (A * P) + A * P =
          ((cN + 2 * cE + 3) * A) * P := by ring
      dsimp only [tMax]; omega
    have hloop_le : w.length * (tMax w + L w + 1) ≤ ((cN + 2 * cE + 3) * A) * W := by
      calc w.length * (tMax w + L w + 1)
          ≤ w.length * (((cN + 2 * cE + 3) * A) * P) := Nat.mul_le_mul_left _ hstep_le
        _ = ((cN + 2 * cE + 3) * A) * (w.length * P) := by ring
        _ ≤ ((cN + 2 * cE + 3) * A) * W := Nat.mul_le_mul_left _ hwP_le_W
    have henc_le : (encFixedWord T w).length ≤ (b * A) * W := by
      rw [length_encFixedWord]
      have h1 : b * w.length ≤ b * (w.length * P) :=
        Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ hp_pos)
      have h2 : b * (w.length * P) ≤ (b * A) * W := by
        calc b * (w.length * P) ≤ b * W := Nat.mul_le_mul_left b hwP_le_W
          _ ≤ (b * A) * W :=
            Nat.mul_le_mul_right W (Nat.le_mul_of_pos_right b (by dsimp only [A]; omega))
      exact h1.trans h2
    have hL_W : L w + 1 ≤ A * W := hL_le.trans (Nat.mul_le_mul_left A hP_le_W)
    have hsum_W :
        (cF * A) * W + (b * A) * W + ((cN + 2 * cE + 3) * A) * W + A * W ≤
        ((cF + cN + 2 * cE + b + 8) * A) * (Tb w + W + 1) := by
      have heq : (cF * A) * W + (b * A) * W + ((cN + 2 * cE + 3) * A) * W + A * W =
          ((cF + cN + 2 * cE + b + 4) * A) * W := by ring
      rw [heq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right A (by omega)) (by omega)
    have hinner :
        cI * (Tb w + P + 1) +
          cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1) +
          (encFixedWord T w).length + w.length * (tMax w + L w + 1) + L w + 1 ≤
        M * (Tb w + W + 1) := by
      have hM : cI * (Tb w + W + 1) + ((cF + cN + 2 * cE + b + 8) * A) * (Tb w + W + 1) ≤
          M * (Tb w + W + 1) := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      omega
    exact (Nat.mul_le_mul_left K hinner).trans (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
  · simp only [id_eq]
    set P := p ^ bound w
    have hp_pos : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hL_le : L w + 1 ≤ A * P := by
      have h1 : (4 * p + 4) * P + b + 1 ≤ (4 * p + 4) * P + (b + 4) * P := by nlinarith
      have h2 : A * P = (4 * p + 4) * P + (b + 4) * P := by dsimp only [A]; ring
      change (4 * p + 4) * P + b + 1 ≤ A * P
      omega
    have hfin_le : (encLevelTable p (streamState (init w) next w w.length)).length + 1 ≤ A * P := by
      have hs : (encLevelTable p (streamState (init w) next w w.length)).length ≤ (4 * p + 4) * P :=
        hst_len w w.length le_rfl
      have h1 : (4 * p + 4) * P + 1 ≤ (4 * p + 4) * P + (b + 4) * P := by nlinarith
      have h2 : A * P = (4 * p + 4) * P + (b + 4) * P := by dsimp only [A]; ring
      omega
    have hF_le : cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1) ≤
        (cF * A) * P := by
      calc cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1)
          ≤ cF * (A * P) := Nat.mul_le_mul_left cF hfin_le
        _ = (cF * A) * P := by ring
    have hN_le : sMax w ≤ (cN * A) * P := by
      dsimp only [sMax]
      calc cN * (L w + 1) ≤ cN * (A * P) := Nat.mul_le_mul_left cN hL_le
        _ = (cN * A) * P := by ring
    have hsum_P : (cF * A) * P + (cN * A) * P + A * P ≤
        ((cF + cN + 2 * cE + b + 8) * A) * (Sb w + P + 1) := by
      have heq : (cF * A) * P + (cN * A) * P + A * P = ((cF + cN + 1) * A) * P := by ring
      rw [heq]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right A (by omega)) (by omega)
    have hinner :
        cI * (Sb w + P + 1) +
          cF * ((encLevelTable p (streamState (init w) next w w.length)).length + 1) +
          sMax w + L w + 1 ≤
        M * (Sb w + P + 1) := by
      have hM : cI * (Sb w + P + 1) + ((cF + cN + 2 * cE + b + 8) * A) * (Sb w + P + 1) ≤
          M * (Sb w + P + 1) := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      omega
    exact (Nat.mul_le_mul_left K hinner).trans (by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
  · simp only [encBool_apply, List.length_singleton]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [C]; omega) (by omega))

/-- Streaming complexity of the two-input evaluator `(k, w) ↦ acceptsLevels G eNT hp k w` taking
the height bound `k` in binary (`encNat`) and the word `w` in fixed-width binary
(`encFixedWord T`). -/
theorem acceptsLevels_pair_computableInO {T : Type} [Fintype T] [DecidableEq T]
    (G : ContextFreeGrammar T) {p : ℕ} (eNT : G.NT ≃ Fin p) [DecidableEq G.NT] (hp : 2 ≤ p) :
    ComputableInO (fun q : ℕ × List T ↦ acceptsLevels G eNT hp q.1 q.2)
      (encPair encNat (encFixedWord T)) encBool
      (fun q ↦ (q.2.length + 1) * p ^ q.1)
      (fun q ↦ q.2.length + p ^ q.1) := by
  let b := fixedWordWidth T
  have hb : 0 < b := fixedWordWidth_pos T
  let next : LevelTable p × T → LevelTable p := fun q ↦ stepLevels G eNT hp q.1 q.2
  have hstepO := stepLevels_computableInO G eNT hp
  have hfinO := acceptsLevelTable_computableInO (p := p)
  obtain ⟨cN, hN, -⟩ := Internal.NormalForm.inO hstepO
  obtain ⟨cF, hF, -⟩ := Internal.NormalForm.inO hfinO
  obtain ⟨cE, hE⟩ := computableInTimeAndSpace_of_const
    (encIn := encPair (encLevelTable p) (fixedWordTok T)) (encOut := encBits) ([] : List Bool)
  have hst_len_eq : ∀ (S : LevelTable p) (w : List T) (j : ℕ), j ≤ w.length →
      (encLevelTable p (streamState S next w j)).length = (encLevelTable p S).length := by
    intro S w j hj
    have hfold_len : ∀ (u : List T) (T₀ : LevelTable p),
        (u.foldl (stepLevels G eNT hp) T₀).val.length = T₀.val.length := by
      intro u
      induction u with
      | nil => intro _; rfl
      | cons a u ih => intro T₀; simp [ih, length_stepLevels]
    rw [streamState_eq_foldl _ _ _ _ hj]
    change (encLevelTable p ((w.take j).foldl (stepLevels G eNT hp) S)).length =
      (encLevelTable p S).length
    simp only [encLevelTable_apply, length_encList_bits, hfold_len]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < S.val.length := Finset.mem_range.mp hi
    have hi'' : i < ((w.take j).foldl (stepLevels G eNT hp) S).val.length := by
      rw [hfold_len]; exact hi'
    rw [List.getElem?_eq_getElem hi'', List.getElem?_eq_getElem hi', Option.getD_some,
      Option.getD_some, ((w.take j).foldl (stepLevels G eNT hp) S).property.2 i hi'',
      S.property.2 i hi']
  let L (q : LevelTable p × List T) : ℕ := (encLevelTable p q.1).length + b
  let rc (q : LevelTable p × List T) (_ : ℕ) : ℕ :=
    (cN + 2 * cE + 10) * (L q + 1)
  obtain ⟨K, hK⟩ := ComputableTidilyInTimeAndSpace.streamFold_pair_sum
    (g := fun q : LevelTable p × List T ↦
      acceptsLevelTable (q.2.foldl (stepLevels G eNT hp) q.1))
    (encIn := encPair (encLevelTable p) (encFixedWord T)) (encOut := encBool)
    (encS := encLevelTable p) (encA := fixedWordTok T) (encE := encBits) (encF := encBool)
    (fixedBitsReader b hb) (fixedWordTok T) (fun a ↦ fixedWordTok_ne_nil T a)
    (fun a rest ↦ by
      simpa [length_fixedWordTok, b] using
        read_fixedBitsReader b hb (fixedWordTok T a) rest (length_fixedWordTok T a))
    Prod.fst Prod.snd (fun _ ↦ rfl)
    (next := next) (emit := fun _ ↦ ([] : List Bool)) (finish := acceptsLevelTable)
    hN hE.computableTidilyInTimeAndSpace hF
    (fun q ↦ by
      simp only [encBits_apply, streamEmit_nil_eq_nil, List.nil_append]
      rw [streamState_eq_foldl _ _ _ _ le_rfl, List.take_length])
    (roundCost := rc) (sMax := fun q ↦ cN * (L q + 1)) (lMax := L)
    (fun q j hj ↦ by
      have h0 := hst_len_eq q.1 q.2 j hj.le
      have h1 := hst_len_eq q.1 q.2 (j + 1) hj
      have hmul : cN * ((encLevelTable p q.1).length + 1) ≤ cN * (L q + 1) :=
        Nat.mul_le_mul_left cN (by dsimp only [L]; omega)
      simp only [h0, h1, length_fixedWordTok, rc, L, b] at hmul ⊢
      nlinarith)
    (fun q j hj ↦ by
      have h0 := hst_len_eq q.1 q.2 j hj.le
      rw [h0]
      have hmul : cN * ((encLevelTable p q.1).length + 1) ≤ cN * (L q + 1) :=
        Nat.mul_le_mul_left cN (by dsimp only [L]; omega)
      omega)
    (fun q j hj ↦ by rw [hst_len_eq q.1 q.2 j hj]; dsimp only [L]; omega)
    (fun q j _ ↦ by simp only [length_fixedWordTok, L, b]; omega)
  have hevalO : ComputableInO
      (fun q : LevelTable p × List T ↦ acceptsLevelTable (q.2.foldl (stepLevels G eNT hp) q.1))
      (encPair (encLevelTable p) (encFixedWord T)) encBool
      (fun q ↦ (q.2.length + 1) * ((encLevelTable p q.1).length + 1))
      (fun q ↦ (encLevelTable p q.1).length + 1) := by
    let M := (cF + cN + 2 * cE + 15) * (b + 2) + 1
    let C := K * M + 1
    refine ComputableInO.of_bounds
      (ComputableTidilyInTimeAndSpace.computableInTimeAndSpace hK) C
      (fun q ↦ ?_) (fun q ↦ ?_) (fun q ↦ ?_)
    · rw [hst_len_eq q.1 q.2 q.2.length le_rfl, Finset.sum_const, Finset.card_range, smul_eq_mul]
      have hpair_len : (encPair (encLevelTable p) (encFixedWord T) q).length =
          2 * (encLevelTable p q.1).length + 1 + b * q.2.length := by
        simp only [length_encPair, length_encFixedWord, b]
      rw [hpair_len]
      have hL : L q + 1 ≤ (b + 2) * ((encLevelTable p q.1).length + 1) := by
        dsimp only [L]; nlinarith
      have hrc : rc q 0 ≤ (cN + 2 * cE + 10) * (b + 2) * ((encLevelTable p q.1).length + 1) := by
        dsimp only [rc]
        calc (cN + 2 * cE + 10) * (L q + 1)
            ≤ (cN + 2 * cE + 10) * ((b + 2) * ((encLevelTable p q.1).length + 1)) :=
              Nat.mul_le_mul_left _ hL
          _ = (cN + 2 * cE + 10) * (b + 2) * ((encLevelTable p q.1).length + 1) := by ring
      have hinner :
          cF * ((encLevelTable p q.1).length + 1) +
            (2 * (encLevelTable p q.1).length + 1 + b * q.2.length) +
            q.2.length * rc q 0 + L q + 1 ≤
          M * ((q.2.length + 1) * ((encLevelTable p q.1).length + 1) + 1) := by
        have h1 : q.2.length * rc q 0 ≤
            (cN + 2 * cE + 10) * (b + 2) *
              (q.2.length * ((encLevelTable p q.1).length + 1)) := by
          calc q.2.length * rc q 0
              ≤ q.2.length *
                  ((cN + 2 * cE + 10) * (b + 2) * ((encLevelTable p q.1).length + 1)) :=
                Nat.mul_le_mul_left _ hrc
            _ = (cN + 2 * cE + 10) * (b + 2) *
                  (q.2.length * ((encLevelTable p q.1).length + 1)) := by ring
        have h2 : b * q.2.length ≤ b * (q.2.length * ((encLevelTable p q.1).length + 1)) :=
          Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ (by omega))
        have h3 : (encLevelTable p q.1).length + 1 ≤
            (q.2.length + 1) * ((encLevelTable p q.1).length + 1) := by nlinarith
        have h4 : q.2.length * ((encLevelTable p q.1).length + 1) ≤
            (q.2.length + 1) * ((encLevelTable p q.1).length + 1) := by nlinarith
        have hF : cF * ((encLevelTable p q.1).length + 1) ≤
            cF * ((q.2.length + 1) * ((encLevelTable p q.1).length + 1)) :=
          Nat.mul_le_mul_left cF h3
        have hcoef : cF + (cN + 2 * cE + 10) * (b + 2) + b + (b + 2) + 3 ≤ M := by
          dsimp only [M]; nlinarith
        have hcomb :
            cF * ((encLevelTable p q.1).length + 1) +
              (2 * (encLevelTable p q.1).length + 1 + b * q.2.length) +
              q.2.length * rc q 0 + L q + 1 ≤
            (cF + (cN + 2 * cE + 10) * (b + 2) + b + (b + 2) + 3) *
              ((q.2.length + 1) * ((encLevelTable p q.1).length + 1)) := by
          have ha : (cN + 2 * cE + 10) * (b + 2) *
              (q.2.length * ((encLevelTable p q.1).length + 1)) ≤
              (cN + 2 * cE + 10) * (b + 2) *
                ((q.2.length + 1) * ((encLevelTable p q.1).length + 1)) :=
            Nat.mul_le_mul_left _ h4
          have hb' : b * (q.2.length * ((encLevelTable p q.1).length + 1)) ≤
              b * ((q.2.length + 1) * ((encLevelTable p q.1).length + 1)) :=
            Nat.mul_le_mul_left b h4
          have hc : (b + 2) * ((encLevelTable p q.1).length + 1) ≤
              (b + 2) * ((q.2.length + 1) * ((encLevelTable p q.1).length + 1)) :=
            Nat.mul_le_mul_left _ h3
          nlinarith
        exact hcomb.trans ((Nat.mul_le_mul_right _ hcoef).trans (Nat.mul_le_mul_left M (by omega)))
      exact (Nat.mul_le_mul_left K hinner).trans (by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
    · rw [hst_len_eq q.1 q.2 q.2.length le_rfl]
      have hL : L q + 1 ≤ (b + 2) * ((encLevelTable p q.1).length + 1) := by
        dsimp only [L]; nlinarith
      have hN' : cN * (L q + 1) ≤ cN * ((b + 2) * ((encLevelTable p q.1).length + 1)) :=
        Nat.mul_le_mul_left cN hL
      have hinner :
          cF * ((encLevelTable p q.1).length + 1) + cN * (L q + 1) + L q + 1 ≤
          M * ((encLevelTable p q.1).length + 1 + 1) := by
        have hcoef : cF + cN * (b + 2) + (b + 2) ≤ M := by dsimp only [M]; nlinarith
        have h1 : cF * ((encLevelTable p q.1).length + 1) +
            cN * ((b + 2) * ((encLevelTable p q.1).length + 1)) +
            (b + 2) * ((encLevelTable p q.1).length + 1) =
            (cF + cN * (b + 2) + (b + 2)) * ((encLevelTable p q.1).length + 1) := by ring
        have h2 : (cF + cN * (b + 2) + (b + 2)) * ((encLevelTable p q.1).length + 1) ≤
            M * ((encLevelTable p q.1).length + 1 + 1) :=
          Nat.mul_le_mul hcoef (Nat.le_succ _)
        omega
      exact (Nat.mul_le_mul_left K hinner).trans (by
        rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by dsimp only [C]; omega))
    · simp only [encBool_apply, List.length_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by dsimp only [C]; omega) (by omega))
  have hprep : ComputableInO (fun q : ℕ × List T ↦ (initLevels G eNT hp q.1, q.2))
      (encPair encNat (encFixedWord T)) (encPair (encLevelTable p) (encFixedWord T))
      (fun q ↦ q.2.length + p ^ q.1) (fun q ↦ q.2.length + p ^ q.1) := by
    have h1 := (initLevels_computableInO G eNT hp).comp
      (ComputableInDegree.fst encNat (encFixedWord T)).inO_one
    have h2 := (ComputableInDegree.snd encNat (encFixedWord T)).inO_one
    refine (h1.prod h2).mono (2 * b + 6) (fun q ↦ ?_) (fun q ↦ ?_)
    all_goals
      have hlen_nat : (encNat q.1).length ≤ p ^ q.1 :=
        (length_encNat_le_self q.1).trans
          (Nat.le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp q.1)))
      simp only [length_encPair, length_encFixedWord, b]
      nlinarith
  have hcomp := hevalO.comp hprep
  refine hcomp.mono (4 * p + 6) (fun q ↦ ?_) (fun q ↦ ?_)
  · have hlen := length_encLevelTable_le hp (S := initLevels G eNT hp q.1) (k := q.1)
      (length_initLevels G eNT hp q.1)
    have hp_pos : 1 ≤ p ^ q.1 := Nat.one_le_pow _ _ (by omega)
    have h1 : (q.2.length + 1) * ((encLevelTable p (initLevels G eNT hp q.1)).length + 1) ≤
        (4 * p + 5) * ((q.2.length + 1) * p ^ q.1) := by
      calc (q.2.length + 1) * ((encLevelTable p (initLevels G eNT hp q.1)).length + 1)
          ≤ (q.2.length + 1) * ((4 * p + 5) * p ^ q.1) :=
            Nat.mul_le_mul_left _ (by nlinarith)
        _ = (4 * p + 5) * ((q.2.length + 1) * p ^ q.1) := by ring
    have h2 : q.2.length + p ^ q.1 ≤ (q.2.length + 1) * p ^ q.1 := by nlinarith
    nlinarith
  · have hlen := length_encLevelTable_le hp (S := initLevels G eNT hp q.1) (k := q.1)
      (length_initLevels G eNT hp q.1)
    have hp_pos : 1 ≤ p ^ q.1 := Nat.one_le_pow _ _ (by omega)
    nlinarith

/-- **Theorem (`main.tex:310-312`, two-input uniform form, no constructibility assumption on `f`)**:
Let `G` be a context-free grammar in quasi Chomsky normal form generating a non-regular language
with `dnregGrammar G n ≤ f n` for all `n`. Then there is a multi-tape Turing machine deciding
`w ∈ G.language` given the pair `(f w.length, w)` in time `O((w.length + 1) * p ^ (f w.length))`
and space `O(w.length + p ^ (f w.length))`, where `p = Fintype.card G.NT`. -/
theorem qcnf_recognition_with_bound {T : Type} [Fintype T]
    (G : ContextFreeGrammar T) [Fintype G.NT]
    (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular)
    (f : ℕ → ℕ) (hbound : ∀ n, dnregGrammar G n ≤ f n) :
    ∃ dec : ℕ × List T → Bool,
      (∀ w : List T, w ∈ G.language ↔ dec (f w.length, w) = true) ∧
      ComputableInO dec (encPair encNat (encFixedWord T)) encBool
        (fun q ↦ (q.2.length + 1) * Fintype.card G.NT ^ q.1)
        (fun q ↦ q.2.length + Fintype.card G.NT ^ q.1) := by
  classical
  have hp : 2 ≤ Fintype.card G.NT := two_le_card_nt_of_qcnf_not_regular G hQ hNR
  let eNT : G.NT ≃ Fin (Fintype.card G.NT) := Fintype.equivFin G.NT
  refine ⟨fun q ↦ acceptsLevels G eNT hp q.1 q.2, fun w ↦ ?_,
    acceptsLevels_pair_computableInO G eNT hp⟩
  rw [acceptsLevels_eq_true_iff G eNT hp (f w.length) w]
  exact mem_language_iff_nil_mem_qcnfRun hQ (hbound w.length)

end StreamingRecognition

/-! ### Section 4: `Cslib.Complexity.DTIME` theorems and the `O(n²)` logarithmic corollary -/

section DTIMETheorems

private def stripBlockT (b : ℕ) (hb : 0 < b) : Transducer Bool (Fin b) where
  q₀ := ⟨0, hb⟩
  step i _ :=
    if h : i.val + 1 < b then (⟨i.val + 1, h⟩, []) else (⟨0, hb⟩, [true])
  final _ := []
  length_step_le i _ := by split_ifs <;> simp
  length_final_le _ := Nat.zero_le _

private lemma run_stripBlockT_chunk (b : ℕ) (hb : 0 < b) (u rest : List Bool) :
    ∀ (k : ℕ) (hk : k < b), k + u.length = b →
      (stripBlockT b hb).run ⟨k, hk⟩ (u ++ rest) =
        true :: (stripBlockT b hb).run ⟨0, hb⟩ rest := by
  induction u with
  | nil => intro k hk hsum; simp at hsum; omega
  | cons x u ih =>
    intro k hk hsum
    simp only [List.cons_append, List.length_cons] at hsum ⊢
    rw [Transducer.run_cons]
    by_cases hlt : k + 1 < b
    · have hstep : (stripBlockT b hb).step ⟨k, hk⟩ x = (⟨k + 1, hlt⟩, []) := by
        simp [stripBlockT, hlt]
      rw [hstep, List.nil_append, ih (k + 1) hlt (by omega)]
    · have hu0 : u = [] := by
        cases u with
        | nil => rfl
        | cons _ _ => simp at hsum; omega
      subst hu0
      have hstep : (stripBlockT b hb).step ⟨k, hk⟩ x = (⟨0, hb⟩, [true]) := by
        simp [stripBlockT, hlt]
      rw [hstep, List.nil_append, List.singleton_append]

private lemma run_stripBlockT_encFixedWord (T : Type) [Fintype T] (w : List T) :
    (stripBlockT (fixedWordWidth T) (fixedWordWidth_pos T)).run ⟨0, fixedWordWidth_pos T⟩
      (encFixedWord T w) = List.replicate w.length true := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [encFixedWord_apply, List.flatMap_cons, List.length_cons, List.replicate_succ]
    rw [run_stripBlockT_chunk (fixedWordWidth T) (fixedWordWidth_pos T)
      (fixedWordTok T a) (w.flatMap (fixedWordTok T)) 0 (fixedWordWidth_pos T)
      (by simp [length_fixedWordTok]), ← encFixedWord_apply, ih]

private theorem wordToLenBits_computableInDegree (T : Type) [Fintype T] :
    ComputableInDegree (fun w : List T ↦ List.replicate w.length true)
      (encFixedWord T) encBits 1 1 :=
  ComputableInDegree.of_transducer (stripBlockT (fixedWordWidth T) (fixedWordWidth_pos T))
    fun w ↦ (run_stripBlockT_encFixedWord T w).symm

/-- **Theorem (`main.tex:310-312`, , general `Cslib.Complexity.DTIME` form)**:
Let `G` be a context-free grammar in quasi Chomsky normal form generating a non-regular language
with `dnregGrammar G n ≤ f n`, where `f n` is computable from an `n`-bit word within time and
space `O(n * p ^ f n)` (`p = Fintype.card G.NT`). Then `G.language` belongs to
`Cslib.Complexity.DTIME (encFixedWord T) (fun m ↦ (m / b) * p ^ f (m / b))`, where
`b = fixedWordWidth T` is the constant bit-width per input symbol. -/
theorem qcnf_mem_dtime_of_computable_bound {T : Type} [Fintype T]
    (G : ContextFreeGrammar T) [Fintype G.NT]
    (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular)
    (f : ℕ → ℕ) (hbound : ∀ n, dnregGrammar G n ≤ f n)
    (hf : ComputableInO (fun x : List Bool ↦ f x.length) encBits encNat
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length)
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length)) :
    G.language ∈ Cslib.Complexity.DTIME (encFixedWord T)
      (fun m ↦ (m / fixedWordWidth T) * Fintype.card G.NT ^ f (m / fixedWordWidth T)) := by
  classical
  have hp : 2 ≤ Fintype.card G.NT := two_le_card_nt_of_qcnf_not_regular G hQ hNR
  let p := Fintype.card G.NT
  let eNT : G.NT ≃ Fin p := Fintype.equivFin G.NT
  let b := fixedWordWidth T
  have hb : 0 < b := fixedWordWidth_pos T
  have hcomp_f : ComputableInO (fun w : List T ↦ f w.length) (encFixedWord T) encNat
      (fun w ↦ b * w.length + w.length * p ^ f w.length)
      (fun w ↦ b * w.length + w.length * p ^ f w.length) := by
    have h0 := hf.comp (wordToLenBits_computableInDegree T).inO_one
    exact (h0.of_enc_eq fun w ↦ by simp).mono 1
      (fun w ↦ by simp only [length_encFixedWord, List.length_replicate, b, p]; omega)
      (fun w ↦ by simp only [length_encFixedWord, List.length_replicate, b, p]; omega)
  have hstream := acceptsLevels_stream_computableInO G eNT hp hcomp_f
  let t (m : ℕ) : ℕ := (m / b) * p ^ f (m / b)
  let C : ℕ := b + 3 + p ^ f 0
  have hset : G.language = {w : List T | acceptsLevels G eNT hp (f w.length) w = true} := by
    ext w
    change w ∈ G.language ↔ acceptsLevels G eNT hp (f w.length) w = true
    rw [acceptsLevels_eq_true_iff G eNT hp (f w.length) w]
    exact mem_language_iff_nil_mem_qcnfRun hQ (hbound w.length)
  rw [hset]
  refine Cslib.Complexity.DTIME_mono_of_le_mul_add (C := C) (fun _ ↦ le_rfl)
    (Cslib.Complexity.setOf_mem_DTIME_of_computableInO hstream
      (t := fun m ↦ C * t m + C) fun w ↦ ?_)
  have hdiv : (encFixedWord T w).length / b = w.length := by
    rw [length_encFixedWord]
    exact Nat.mul_div_right w.length hb
  simp only [t, hdiv]
  rcases Nat.eq_zero_or_pos w.length with h0 | hpos
  · rw [h0]; simp only [mul_zero, zero_add, one_mul, C]; omega
  · have hp_pos : 1 ≤ p ^ f w.length := Nat.one_le_pow _ _ (by omega)
    have hb_le : b * w.length ≤ b * (w.length * p ^ f w.length) :=
      Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right _ hp_pos)
    have hsucc : (w.length + 1) * p ^ f w.length ≤ 2 * (w.length * p ^ f w.length) := by nlinarith
    have hC_ge : (b + 3) * (w.length * p ^ f w.length) ≤ C * (w.length * p ^ f w.length) :=
      Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
    have hdist : (b + 3) * (w.length * p ^ f w.length) =
        b * (w.length * p ^ f w.length) + w.length * p ^ f w.length +
          2 * (w.length * p ^ f w.length) := by ring
    omega

/-- **Theorem (`main.tex:310-312`, , time-constructible corollary)**:
If `G` is a QCNF grammar generating a non-regular language with `dnregGrammar G n ≤ f n` for a
`Cslib.Complexity.TimeConstructible` function `f`, then `G.language` belongs to
`Cslib.Complexity.DTIME (encFixedWord T) (fun m ↦ (m / b) * p ^ f (m / b))`. -/
theorem qcnf_mem_dtime_of_timeConstructible {T : Type} [Fintype T]
    (G : ContextFreeGrammar T) [Fintype G.NT]
    (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular)
    (f : ℕ → ℕ) (hbound : ∀ n, dnregGrammar G n ≤ f n)
    (hf : Cslib.Complexity.TimeConstructible f) :
    G.language ∈ Cslib.Complexity.DTIME (encFixedWord T)
      (fun m ↦ (m / fixedWordWidth T) * Fintype.card G.NT ^ f (m / fixedWordWidth T)) := by
  have hp : 2 ≤ Fintype.card G.NT := two_le_card_nt_of_qcnf_not_regular G hQ hNR
  have hcomp : ComputableInO (fun x : List Bool ↦ f x.length) encBits encNat
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length)
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length) := by
    refine hf.computableInO.mono (f 0 + 1) (fun x ↦ ?_) (fun x ↦ ?_)
    all_goals
      rcases Nat.eq_zero_or_pos x.length with h0 | hpos
      · rw [h0]; simp
      · have hlt : f x.length ≤ Fintype.card G.NT ^ f x.length :=
          Nat.le_of_lt ((Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hp _))
        have hmul : Fintype.card G.NT ^ f x.length ≤ x.length * Fintype.card G.NT ^ f x.length :=
          Nat.le_mul_of_pos_left _ hpos
        nlinarith
  exact qcnf_mem_dtime_of_computable_bound G hQ hNR f hbound hcomp

/-- Over the binary alphabet `T = Bool`, `G.language` belongs directly to
`Cslib.Complexity.DTIME encBits (fun n ↦ n * p ^ f n)`. -/
theorem qcnf_mem_dtime_bool (G : ContextFreeGrammar Bool) [Fintype G.NT]
    (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular)
    (f : ℕ → ℕ) (hbound : ∀ n, dnregGrammar G n ≤ f n)
    (hf : ComputableInO (fun x : List Bool ↦ f x.length) encBits encNat
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length)
      (fun x ↦ x.length * Fintype.card G.NT ^ f x.length)) :
    G.language ∈ Cslib.Complexity.DTIME encBits
      (fun n ↦ n * Fintype.card G.NT ^ f n) := by
  have hfw := qcnf_mem_dtime_of_computable_bound G hQ hNR f hbound hf
  let b := fixedWordWidth Bool
  have hb : 0 < b := fixedWordWidth_pos Bool
  let tokFn : (Fin 1 → Bool) → (Fin b → Bool) := fun v j ↦
    (fixedWordTok Bool (v 0))[j.val]'(by rw [length_fixedWordTok]; exact j.isLt)
  have hbm_eq : ∀ w : List Bool, blockMap 1 b tokFn w = encFixedWord Bool w := by
    intro w
    induction w with
    | nil =>
      exact List.eq_nil_of_length_eq_zero (by rw [length_blockMap (by omega)]; simp)
    | cons a w ih =>
      have htake : ([a] : List Bool).length = 1 := rfl
      have h1 := blockMap_append_eq (m := 1) (n := b) (by omega) tokFn [a] w htake
      simp only [List.singleton_append] at h1
      rw [h1, ih]
      simp only [encFixedWord_apply, List.flatMap_cons]
      congr 1
      apply List.ext_getElem
      · simp [length_fixedWordTok, b]
      · intro i hi₁ hi₂
        simp [tokFn]
  have hid : ComputableInO (id : List Bool → List Bool) encBits (encFixedWord Bool)
      (fun w ↦ w.length) (fun w ↦ w.length) := by
    have hdeg := (blockMap_computableInDegree 1 b (by omega) tokFn).of_enc_eq
      (g := (id : List Bool → List Bool)) (encOut := encFixedWord Bool)
      fun w ↦ (hbm_eq w).symm
    exact hdeg.inO_one
  have hp : 2 ≤ Fintype.card G.NT := two_le_card_nt_of_qcnf_not_regular G hQ hNR
  exact Cslib.Complexity.preimage_mem_DTIME
    (t := fun n ↦ n * Fintype.card G.NT ^ f n) (C := 2) hfw hid fun w ↦ by
      simp only [length_encFixedWord, encBits_apply]
      have hdiv : fixedWordWidth Bool * w.length / fixedWordWidth Bool = w.length :=
        Nat.mul_div_right w.length hb
      rw [hdiv]
      have hp_pos : 1 ≤ Fintype.card G.NT ^ f w.length := Nat.one_le_pow _ _ (by omega)
      have : w.length ≤ w.length * Fintype.card G.NT ^ f w.length :=
        Nat.le_mul_of_pos_right _ hp_pos
      omega

private theorem binary_log_const_polyTime (p : ℕ) (hp : 2 ≤ p) :
    ComputableInPolyTime (Nat.log p) encNat encNat := by
  let step (n : ℕ) (st : ℕ × ℕ) : ℕ × ℕ :=
    if st.1 * p ≤ n then (st.1 * p, st.2 + 1) else st
  have hstep : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ step q.1 q.2)
      (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) := by
    have hn : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.1)
        (encPair encNat (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.fst encNat (encPair encNat encNat)
    have hst : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2)
        (encPair encNat (encPair encNat encNat)) (encPair encNat encNat) :=
      ComputableInPolyTime.snd encNat (encPair encNat encNat)
    have hacc : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1)
        (encPair encNat (encPair encNat encNat)) encNat := hst.fst'
    have hk : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2)
        (encPair encNat (encPair encNat encNat)) encNat := hst.snd'
    have hmul : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.1 * p)
        (encPair encNat (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.binary_mul.comp (hacc.prod (ComputableInPolyTime.const p))
    have hinc : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ q.2.2 + 1)
        (encPair encNat (encPair encNat encNat)) encNat :=
      ComputableInPolyTime.binary_add' hk (ComputableInPolyTime.const 1)
    have hcond : ComputableInPolyTime (fun q : ℕ × (ℕ × ℕ) ↦ decide (q.2.1 * p ≤ q.1))
        (encPair encNat (encPair encNat encNat)) encBool :=
      ComputableInPolyTime.binary_le' hmul hn
    exact ComputableInPolyTime.ite_decide hcond (hmul.prod hinc) hst
  obtain ⟨heff, hspec⟩ := ComputableInPolyTime.iterateWith_spec
    (par := fun n : ℕ ↦ n) (count := Nat.size) (init := fun _ ↦ (1, 0)) (step := step)
    (encIn := encNat) (encPar := encNat) (encState := encPair encNat encNat)
    ComputableInPolyTime.id' ComputableInPolyTime.binary_size (ComputableInPolyTime.const (1, 0))
    hstep
    (fun n i st ↦ st.1 = p ^ st.2 ∧ st.2 ≤ i ∧ (n < st.1 * p ∨ st.2 = i) ∧ (n = 0 ∨ st.1 ≤ n))
    (fun n ↦ ⟨by simp, le_rfl, Or.inr rfl, by omega⟩)
    (fun n i st _ h ↦ by
      rcases h with ⟨hacc, hki, hstop, hle⟩
      dsimp only [step]
      split_ifs with hcond
      · have hkeq : st.2 = i := hstop.resolve_left (by omega)
        exact ⟨by rw [hacc, pow_succ], by omega, Or.inr (by omega), Or.inr hcond⟩
      · exact ⟨hacc, by omega, Or.inl (by omega), hle⟩)
    (size := fun n ↦ 3 * (encNat n).length + 4)
    (by
      refine PolyBounded.of_forall_le 4 1 fun n ↦ ?_
      simp only [pow_one]; omega)
    (fun n i st hi h ↦ by
      rcases h with ⟨hacc, hki, _, hle⟩
      have hsize_eq : (encNat n).length = n.size := length_encNat_eq_size n
      have hst1_len : (encNat st.1).length ≤ (encNat n).length + 1 := by
        rw [length_encNat_eq_size, hsize_eq]
        rcases hle with rfl | hle
        · have hi0 : i = 0 := by simpa only [Nat.size_zero, Nat.le_zero] using hi
          have hk0 : st.2 = 0 := by omega
          have hst1 : st.1 = 1 := by rw [hacc, hk0, pow_zero]
          have : st.1.size ≤ 1 := Nat.size_le.mpr (by omega)
          omega
        · exact (Nat.size_le_size hle).trans (Nat.le_succ _)
      have hst2_len : (encNat st.2).length ≤ (encNat n).length + 1 := by
        have hst2_le : st.2 ≤ n.size := hki.trans hi
        have := length_encNat_le_self st.2
        omega
      simp only [length_encPair]
      omega)
  have hres : ∀ n, ((step n)^[n.size] (1, 0)).2 = Nat.log p n := by
    intro n
    rcases hspec n with ⟨hacc, hki, hstop, hle⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.size_zero, Nat.le_zero] at hki
      rw [Nat.size_zero, hki, Nat.log_zero_right]
    · have hle' : p ^ ((step n)^[n.size] (1, 0)).2 ≤ n := by
        rw [← hacc]; exact hle.resolve_left (by omega)
      have hlt' : n < p ^ (((step n)^[n.size] (1, 0)).2 + 1) := by
        rcases hstop with hlt | heq
        · rwa [hacc, ← pow_succ] at hlt
        · exfalso
          have h1 : n < 2 ^ n.size := Nat.lt_size_self n
          have h2 : 2 ^ n.size ≤ p ^ n.size := Nat.pow_le_pow_left hp n.size
          rw [heq] at hle'
          omega
      exact (Nat.log_eq_of_pow_le_of_lt_pow hle' hlt').symm
  simpa only [Function.comp_def, hres] using heff.snd'

private theorem binary_log_const_computableInO (p : ℕ) (hp : 2 ≤ p) :
    ComputableInO (fun x : List Bool ↦ Nat.log p x.length) encBits encNat
      (fun x ↦ x.length) (fun x ↦ x.length) := by
  obtain ⟨T, S, hT, hS, hO⟩ := (binary_log_const_polyTime p hp).exists_computableInO
  obtain ⟨cT, dT, hcT⟩ := hT.exists_le
  obtain ⟨cS, dS, hcS⟩ := hS.exists_le
  obtain ⟨CT, hCT⟩ := exists_pow_length_encNat_le dT
  obtain ⟨CS, hCS⟩ := exists_pow_length_encNat_le dS
  have hlogO : ComputableInO (Nat.log p) encNat encNat id id := by
    refine hO.mono (cT * CT + cS * CS + 1) (fun n ↦ ?_) (fun n ↦ ?_)
    · calc T n ≤ cT * ((encNat n).length + 1) ^ dT := hcT n
        _ ≤ cT * (CT * (n + 1)) := Nat.mul_le_mul_left cT (hCT n)
        _ = cT * CT * (n + 1) := by ring
        _ ≤ (cT * CT + cS * CS + 1) * (id n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
    · calc S n ≤ cS * ((encNat n).length + 1) ^ dS := hcS n
        _ ≤ cS * (CS * (n + 1)) := Nat.mul_le_mul_left cS (hCS n)
        _ = cS * CS * (n + 1) := by ring
        _ ≤ (cT * CT + cS * CS + 1) * (id n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  exact (hlogO.comp ComputableInO.lengthNat).mono 2
    (fun x ↦ by dsimp only [id_eq]; omega)
    (fun x ↦ by dsimp only [id_eq]; omega)

/-- **Logarithmic-degree quadratic-time corollary (`main.tex:307-312`, )**:
If `G` is a context-free grammar in quasi Chomsky normal form generating a non-regular language
with `dnregGrammar G n ≤ Nat.log p n` (`p = Fintype.card G.NT`), then `G.language` is recognizable
in quadratic time `Cslib.Complexity.DTIME (encFixedWord T) (fun m ↦ (m / fixedWordWidth T) ^ 2)`
with no external constructibility assumption. -/
theorem qcnf_mem_dtime_log {T : Type} [Fintype T]
    (G : ContextFreeGrammar T) [Fintype G.NT]
    (hQ : IsQuasiChomskyNormalForm G) (hNR : ¬ G.language.IsRegular)
    (hbound : ∀ n, dnregGrammar G n ≤ Nat.log (Fintype.card G.NT) n) :
    G.language ∈ Cslib.Complexity.DTIME (encFixedWord T)
      (fun m ↦ (m / fixedWordWidth T) ^ 2) := by
  have hp : 2 ≤ Fintype.card G.NT := two_le_card_nt_of_qcnf_not_regular G hQ hNR
  have hf : ComputableInO (fun x : List Bool ↦ Nat.log (Fintype.card G.NT) x.length)
      encBits encNat
      (fun x ↦ x.length * Fintype.card G.NT ^ Nat.log (Fintype.card G.NT) x.length)
      (fun x ↦ x.length * Fintype.card G.NT ^ Nat.log (Fintype.card G.NT) x.length) := by
    refine (binary_log_const_computableInO (Fintype.card G.NT) hp).mono 1 (fun x ↦ ?_) (fun x ↦ ?_)
    all_goals
      have hp_pos : 1 ≤ Fintype.card G.NT ^ Nat.log (Fintype.card G.NT) x.length :=
        Nat.one_le_pow _ _ (by omega)
      have : x.length ≤ x.length * Fintype.card G.NT ^ Nat.log (Fintype.card G.NT) x.length :=
        Nat.le_mul_of_pos_right _ hp_pos
      omega
  have hdtime := qcnf_mem_dtime_of_computable_bound G hQ hNR (Nat.log (Fintype.card G.NT))
    hbound hf
  refine Cslib.Complexity.DTIME_mono (fun m ↦ ?_) hdtime
  set n := m / fixedWordWidth T
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · simp [h0]
  · have hpow : Fintype.card G.NT ^ Nat.log (Fintype.card G.NT) n ≤ n :=
      Nat.pow_log_le_self (Fintype.card G.NT) (by omega)
    rw [sq]
    exact Nat.mul_le_mul_left n hpow

end DTIMETheorems

end Papers.arxiv_2309_02749
