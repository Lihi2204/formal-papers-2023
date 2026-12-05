module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedek Nagy, "State-deterministic Finite
   Automata with Translucent Letters and Finite Automata with Nondeterministically Translucent
   Letters", arXiv:2309.02759, https://arxiv.org/abs/2309.02759, DOI:
   https://doi.org/10.4204/EPTCS.386.14. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Computability.ContextFreeGrammar
public import Mathlib.Computability.DFA
import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.OfFn

/-!
# Context-Free Grammar Closure and Pumping Lemma

This module provides two standard context-free language tools over Mathlib's `ContextFreeGrammar`
and `DFA` needed for Example 3 (`main.tex:289-303`), Proposition 3 (`main.tex:333-336`), and
Theorem 1 (`main.tex:517-520`) of `arXiv:2309.02759`:

## Main results

* `Papers.arxiv_2309_02759.isContextFree_inf_regular`: the intersection of a context-free
  language and a regular language is context-free (Bar-Hillel triple-grammar construction).
* `Papers.arxiv_2309_02759.cfg_pumping_lemma`: the pumping lemma for context-free languages,
  proved directly via minimal-size derivation trees without requiring Chomsky normal form.
-/

public section

namespace Papers.arxiv_2309_02759

/-! ### Bar-Hillel triple construction: `CFL ∩ REG ⊆ CFL` -/

section TripleGrammar

variable {α : Type*} {σ : Type}

/-- Nonterminal type for the Bar-Hillel triple grammar of `g` intersected with `M`. -/
private abbrev TripleNT (g : ContextFreeGrammar α) (σ : Type) : Type :=
  Option (σ × g.NT × σ)

/-- Erase DFA state annotations from a sentential form of the triple grammar. -/
private def eraseTripleSym {g : ContextFreeGrammar α} :
    Symbol α (TripleNT g σ) → Symbol α g.NT
  | .terminal a => .terminal a
  | .nonterminal (some (_, A, _)) => .nonterminal A
  | .nonterminal none => .nonterminal g.initial

/-- Erase DFA state annotations from a list of triple-grammar symbols. -/
private def eraseTriple {g : ContextFreeGrammar α} :
    List (Symbol α (TripleNT g σ)) → List (Symbol α g.NT) :=
  List.map eraseTripleSym

/-- Consistency predicate on a state assignment `f` along the right-hand side of a CFG rule `r`. -/
private def ruleStatesOk {g : ContextFreeGrammar α} (M : DFA α σ)
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ) : Prop :=
  ∀ i : Fin r.output.length,
    match r.output[i] with
    | .terminal a => M.step (f i.castSucc) a = f i.succ
    | .nonterminal _ => True

private def instDecidableRuleStatesOk [DecidableEq σ] {g : ContextFreeGrammar α} (M : DFA α σ)
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ) :
    Decidable (ruleStatesOk M r f) :=
  @Fintype.decidableForallFintype _ _ (fun i ↦
    match h : r.output[i] with
    | .terminal a => inferInstanceAs (Decidable (M.step (f i.castSucc) a = f i.succ))
    | .nonterminal _ => isTrue trivial) _

/-- The lifted right-hand side corresponding to rule `r` and state assignment `f`. -/
private def liftedOutput {g : ContextFreeGrammar α}
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ) :
    List (Symbol α (TripleNT g σ)) :=
  List.ofFn fun i : Fin r.output.length ↦
    match r.output[i] with
    | .terminal a => .terminal a
    | .nonterminal B => .nonterminal (some (f i.castSucc, B, f i.succ))

/-- The lifted rule for `(r, f)`. -/
private def liftedRule {g : ContextFreeGrammar α}
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ) :
    ContextFreeRule α (TripleNT g σ) :=
  ⟨some (f 0, r.input, f (Fin.last r.output.length)), liftedOutput r f⟩

/-- The Bar-Hillel triple grammar recognizing `g.language ⊓ M.accepts`. -/
private abbrev tripleGrammar [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (g : ContextFreeGrammar α) [DecidableEq g.NT]
    (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    ContextFreeGrammar α where
  NT := TripleNT g σ
  initial := none
  rules :=
    (Finset.univ.filter (fun q : σ ↦ q ∈ M.accept)).image
      (fun q ↦ ContextFreeRule.mk none [.nonterminal (some (M.start, g.initial, q))]) ∪
    g.rules.biUnion fun r ↦
      (@Finset.filter _ (fun f ↦ ruleStatesOk M r f) (instDecidableRuleStatesOk M r)
        Finset.univ).image (liftedRule r)

private lemma mem_tripleGrammar_rules [Fintype σ] [DecidableEq σ] [DecidableEq α]
    {g : ContextFreeGrammar α} [DecidableEq g.NT] {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    {r' : ContextFreeRule α (TripleNT g σ)} :
    r' ∈ (tripleGrammar g M).rules ↔
      (∃ q ∈ M.accept,
        r' = ⟨none, [.nonterminal (some (M.start, g.initial, q))]⟩) ∨
      (∃ r ∈ g.rules, ∃ f : Fin (r.output.length + 1) → σ,
        ruleStatesOk M r f ∧ r' = liftedRule r f) := by
  simp only [tripleGrammar, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Finset.mem_biUnion]
  constructor
  · rintro (⟨q, hq, rfl⟩ | ⟨r, hr, f, hok, rfl⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨r, hr, f, hok, rfl⟩
  · rintro (⟨q, hq, rfl⟩ | ⟨r, hr, f, hok, rfl⟩)
    · exact Or.inl ⟨q, hq, rfl⟩
    · exact Or.inr ⟨r, hr, f, hok, rfl⟩

/-- A valid DFA state-transition chain along a sentential form with no `none` nonterminals. -/
private inductive TripleChain {g : ContextFreeGrammar α} (M : DFA α σ) :
    σ → σ → List (Symbol α (TripleNT g σ)) → Prop
  | nil (p : σ) : TripleChain M p p []
  | term {p q : σ} (a : α) {u : List (Symbol α (TripleNT g σ))} :
      TripleChain M (M.step p a) q u → TripleChain M p q (.terminal a :: u)
  | nt {p r q : σ} (A : g.NT) {u : List (Symbol α (TripleNT g σ))} :
      TripleChain M r q u → TripleChain M p q (.nonterminal (some (p, A, r)) :: u)

private lemma tripleChain_append {g : ContextFreeGrammar α} {M : DFA α σ}
    {p r q : σ} {u v : List (Symbol α (TripleNT g σ))}
    (hu : TripleChain M p r u) (hv : TripleChain M r q v) :
    TripleChain M p q (u ++ v) := by
  induction hu with
  | nil _ => exact hv
  | term a _ ih => exact .term a (ih hv)
  | nt A _ ih => exact .nt A (ih hv)

private lemma tripleChain_append_split {g : ContextFreeGrammar α} {M : DFA α σ}
    {p q : σ} {u v : List (Symbol α (TripleNT g σ))}
    (h : TripleChain M p q (u ++ v)) :
    ∃ r, TripleChain M p r u ∧ TripleChain M r q v := by
  induction u generalizing p with
  | nil => exact ⟨p, .nil p, h⟩
  | cons s u ih =>
    cases h with
    | term a hrest =>
      obtain ⟨r, hu, hv⟩ := ih hrest
      exact ⟨r, .term a hu, hv⟩
    | nt A hrest =>
      obtain ⟨r, hu, hv⟩ := ih hrest
      exact ⟨r, .nt A hu, hv⟩

private lemma tripleChain_map_terminal_iff (g : ContextFreeGrammar α) {M : DFA α σ}
    {p q : σ} {w : List α} :
    TripleChain (g := g) M p q (w.map Symbol.terminal) ↔ M.evalFrom p w = q := by
  induction w generalizing p with
  | nil =>
    constructor
    · intro h
      cases h
      rfl
    · rintro rfl
      exact .nil p
  | cons a w ih =>
    constructor
    · intro h
      cases h with
      | term _ hrest =>
        rw [DFA.evalFrom_cons]
        exact ih.mp hrest
    · intro h
      rw [DFA.evalFrom_cons] at h
      exact .term a (ih.mpr h)

private lemma tripleChain_not_none {g : ContextFreeGrammar α} {M : DFA α σ}
    {p q : σ} {u : List (Symbol α (TripleNT g σ))} (h : TripleChain M p q u) :
    Symbol.nonterminal none ∉ u := by
  induction h with
  | nil _ => simp
  | term _ _ ih => simp [ih]
  | nt _ _ ih => simp [ih]

private lemma eraseTriple_liftedOutput {g : ContextFreeGrammar α}
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ) :
    eraseTriple (liftedOutput r f) = r.output := by
  refine List.ext_getElem ?_ ?_
  · simp [eraseTriple, liftedOutput]
  · intro i hi₁ hi₂
    simp only [eraseTriple, liftedOutput, List.getElem_map, List.getElem_ofFn]
    cases r.output[i] <;> rfl

private lemma tripleChain_liftedOutput {g : ContextFreeGrammar α} {M : DFA α σ}
    (r : ContextFreeRule α g.NT) (f : Fin (r.output.length + 1) → σ)
    (hok : ruleStatesOk M r f) :
    TripleChain M (f 0) (f (Fin.last r.output.length)) (liftedOutput r f) := by
  have haux : ∀ (k : ℕ) (hk : k ≤ r.output.length),
      TripleChain M (f ⟨k, Nat.lt_succ_of_le hk⟩) (f (Fin.last r.output.length))
        ((liftedOutput r f).drop k) := by
    intro k hk
    induction hdiff : r.output.length - k generalizing k with
    | zero =>
      have hk_eq : k = r.output.length := by omega
      subst hk_eq
      rw [List.drop_of_length_le (by simp [liftedOutput])]
      exact .nil _
    | succ d ih =>
      have hlt : k < r.output.length := by omega
      have hlen : k < (liftedOutput r f).length := by simpa [liftedOutput] using hlt
      rw [List.drop_eq_getElem_cons hlen]
      have hnext := ih (k + 1) (by omega) (by omega)
      have hget : (liftedOutput r f)[k] =
          match r.output[k] with
          | .terminal a => .terminal a
          | .nonterminal B =>
              .nonterminal (some (f ⟨k, by omega⟩, B, f ⟨k + 1, by omega⟩)) := by
        simp [liftedOutput]
      rw [hget]
      have hok_k := hok ⟨k, hlt⟩
      simp only [Fin.getElem_fin] at hok_k
      cases hsym : r.output[k] with
      | terminal a =>
        rw [hsym] at hok_k
        have hstep : M.step (f ⟨k, Nat.lt_succ_of_le hk⟩) a = f ⟨k + 1, by omega⟩ := hok_k
        exact .term a (hstep.symm ▸ hnext)
      | nonterminal B =>
        exact .nt B hnext
  simpa using haux 0 (Nat.zero_le _)

private lemma exists_state_fn_of_tripleChain {g : ContextFreeGrammar α} {M : DFA α σ}
    {p q : σ} {l : List (Symbol α g.NT)} {u : List (Symbol α (TripleNT g σ))}
    (hchain : TripleChain M p q u) (herase : eraseTriple u = l) :
    ∃ f : Fin (l.length + 1) → σ,
      f 0 = p ∧ f (Fin.last l.length) = q ∧
      (∀ i : Fin l.length, match l[i] with
        | .terminal a => M.step (f i.castSucc) a = f i.succ
        | .nonterminal _ => True) ∧
      u = List.ofFn (fun i : Fin l.length ↦
        match l[i] with
        | .terminal a => .terminal a
        | .nonterminal B => .nonterminal (some (f i.castSucc, B, f i.succ))) := by
  induction hchain generalizing l with
  | nil p =>
    subst herase
    refine ⟨fun _ ↦ p, rfl, rfl, fun i ↦ Fin.elim0 i, rfl⟩
  | @term p q a u hrest ih =>
    subst herase
    obtain ⟨f', hf0, hflast, hok, hu⟩ := ih rfl
    let f : Fin ((eraseTriple u).length + 1 + 1) → σ := Fin.cons p f'
    refine ⟨f, rfl, ?_, ?_, ?_⟩
    · change f (Fin.last ((eraseTriple u).length + 1)) = q
      rw [← Fin.succ_last]
      simpa [f] using hflast
    · intro i
      refine Fin.cases ?_ ?_ i
      · change M.step (f 0) a = f 1
        simpa [f] using hf0.symm
      · intro j
        have h := hok j
        have hf1 : f j.succ.castSucc = f' j.castSucc := by
          rw [Fin.castSucc_succ]; exact Fin.cons_succ _ _ _
        have hf2 : f j.succ.succ = f' j.succ := Fin.cons_succ _ _ _
        change match (Symbol.terminal a :: eraseTriple u)[j.succ] with
          | .terminal b => M.step (f j.succ.castSucc) b = f j.succ.succ
          | .nonterminal _ => True
        have hget : (Symbol.terminal a :: eraseTriple u)[j.succ] = (eraseTriple u)[j] := rfl
        rw [hget, hf1, hf2]
        exact h
    · change Symbol.terminal a :: u =
        List.ofFn (fun i : Fin ((eraseTriple u).length + 1) ↦
          match (Symbol.terminal a :: eraseTriple u)[i] with
          | .terminal b => .terminal b
          | .nonterminal B => .nonterminal (some (f i.castSucc, B, f i.succ)))
      rw [List.ofFn_succ]
      refine congrArg (List.cons (Symbol.terminal a))
        (hu.trans (congrArg List.ofFn (funext fun j ↦ ?_)))
      have hf1 : f j.succ.castSucc = f' j.castSucc := by
        rw [Fin.castSucc_succ]; exact Fin.cons_succ _ _ _
      have hf2 : f j.succ.succ = f' j.succ := Fin.cons_succ _ _ _
      have hget : (Symbol.terminal a :: eraseTriple u)[j.succ] = (eraseTriple u)[j] := rfl
      rw [hget, hf1, hf2]
  | @nt p r q A u hrest ih =>
    subst herase
    obtain ⟨f', hf0, hflast, hok, hu⟩ := ih rfl
    let f : Fin ((eraseTriple u).length + 1 + 1) → σ := Fin.cons p f'
    refine ⟨f, rfl, ?_, ?_, ?_⟩
    · change f (Fin.last ((eraseTriple u).length + 1)) = q
      rw [← Fin.succ_last]
      simpa [f] using hflast
    · intro i
      refine Fin.cases ?_ ?_ i
      · trivial
      · intro j
        have h := hok j
        have hf1 : f j.succ.castSucc = f' j.castSucc := by
          rw [Fin.castSucc_succ]; exact Fin.cons_succ _ _ _
        have hf2 : f j.succ.succ = f' j.succ := Fin.cons_succ _ _ _
        change match (Symbol.nonterminal A :: eraseTriple u)[j.succ] with
          | .terminal b => M.step (f j.succ.castSucc) b = f j.succ.succ
          | .nonterminal _ => True
        have hget : (Symbol.nonterminal A :: eraseTriple u)[j.succ] = (eraseTriple u)[j] := rfl
        rw [hget, hf1, hf2]
        exact h
    · change Symbol.nonterminal (some (p, A, r)) :: u =
        List.ofFn (fun i : Fin ((eraseTriple u).length + 1) ↦
          match (Symbol.nonterminal A :: eraseTriple u)[i] with
          | .terminal b => .terminal b
          | .nonterminal B => .nonterminal (some (f i.castSucc, B, f i.succ)))
      rw [List.ofFn_succ]
      refine congrArg₂ List.cons (by simp [f, hf0])
        (hu.trans (congrArg List.ofFn (funext fun j ↦ ?_)))
      have hf1 : f j.succ.castSucc = f' j.castSucc := by
        rw [Fin.castSucc_succ]; exact Fin.cons_succ _ _ _
      have hf2 : f j.succ.succ = f' j.succ := Fin.cons_succ _ _ _
      have hget : (Symbol.nonterminal A :: eraseTriple u)[j.succ] = (eraseTriple u)[j] := rfl
      rw [hget, hf1, hf2]

private lemma tripleGrammar_produces_sound [Fintype σ] [DecidableEq σ] [DecidableEq α]
    {g : ContextFreeGrammar α} [DecidableEq g.NT] {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    {p q : σ} {u v : List (Symbol α (TripleNT g σ))}
    (hchain : TripleChain M p q u) (hprod : (tripleGrammar g M).Produces u v) :
    TripleChain M p q v ∧ g.Produces (eraseTriple u) (eraseTriple v) := by
  rcases hprod with ⟨r', hr', hrw⟩
  obtain ⟨pre, post, hu, hv⟩ := hrw.exists_parts
  subst hu hv
  obtain ⟨s₂, hpre_mid, hpost⟩ := tripleChain_append_split hchain
  obtain ⟨s₁, hpre, hmid⟩ := tripleChain_append_split hpre_mid
  rcases mem_tripleGrammar_rules.mp hr' with ⟨qf, -, rfl⟩ | ⟨r, hr, f, hok, rfl⟩
  · exfalso
    exact tripleChain_not_none hmid List.mem_cons_self
  · cases hmid with
    | nt A hnil =>
      cases hnil
      have hout : TripleChain M (f 0) (f (Fin.last r.output.length)) (liftedOutput r f) :=
        tripleChain_liftedOutput r f hok
      refine ⟨tripleChain_append (tripleChain_append hpre hout) hpost, ?_⟩
      refine ⟨r, hr, ?_⟩
      have h1 : eraseTriple (pre ++ [.nonterminal (liftedRule r f).input] ++ post) =
          eraseTriple pre ++ [.nonterminal r.input] ++ eraseTriple post := by
        simp [eraseTriple, eraseTripleSym, liftedRule]
      have h2 : eraseTriple (pre ++ (liftedRule r f).output ++ post) =
          eraseTriple pre ++ r.output ++ eraseTriple post := by
        have hlo : eraseTriple (liftedOutput r f) = r.output := eraseTriple_liftedOutput r f
        change List.map eraseTripleSym (pre ++ liftedOutput r f ++ post) = _
        rw [List.map_append, List.map_append]
        exact congrArg (fun x ↦ eraseTriple pre ++ x ++ eraseTriple post) hlo
      rw [h1, h2]
      exact ContextFreeRule.rewrites_of_exists_parts r (eraseTriple pre) (eraseTriple post)

private lemma tripleGrammar_derives_sound [Fintype σ] [DecidableEq σ] [DecidableEq α]
    {g : ContextFreeGrammar α} [DecidableEq g.NT] {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    {p q : σ} {u v : List (Symbol α (TripleNT g σ))}
    (hchain : TripleChain M p q u) (hder : (tripleGrammar g M).Derives u v) :
    TripleChain M p q v ∧ g.Derives (eraseTriple u) (eraseTriple v) := by
  induction hder with
  | refl => exact ⟨hchain, .refl _⟩
  | tail _ hprod ih =>
    obtain ⟨hcv, hdv⟩ := tripleGrammar_produces_sound ih.1 hprod
    exact ⟨hcv, ih.2.trans_produces hdv⟩

private lemma tripleGrammar_derives_complete [Fintype σ] [DecidableEq σ] [DecidableEq α]
    {g : ContextFreeGrammar α} [DecidableEq g.NT] {M : DFA α σ} [DecidablePred (· ∈ M.accept)]
    {u : List (Symbol α g.NT)} {w : List α} (hder : g.Derives u (w.map Symbol.terminal))
    (p : σ) :
    ∃ u' : List (Symbol α (TripleNT g σ)),
      TripleChain M p (M.evalFrom p w) u' ∧
      eraseTriple u' = u ∧
      (tripleGrammar g M).Derives u' (w.map Symbol.terminal) := by
  induction hder using Relation.ReflTransGen.head_induction_on with
  | refl =>
    refine ⟨w.map Symbol.terminal, (tripleChain_map_terminal_iff g).mpr rfl, ?_, .refl _⟩
    simp [eraseTriple, eraseTripleSym]
  | @head u v hprod _ ih =>
    obtain ⟨v', hv'chain, hv'erase, hv'der⟩ := ih
    rcases hprod with ⟨r, hr, hrw⟩
    obtain ⟨pre, post, rfl, hv⟩ := hrw.exists_parts
    let v₁' := v'.take pre.length
    let v_mid' := (v'.drop pre.length).take r.output.length
    let v₂' := v'.drop (pre.length + r.output.length)
    have hv'split : v' = v₁' ++ v_mid' ++ v₂' := by
      simp only [v₁', v_mid', v₂', List.append_assoc]
      rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
    have herase_take : ∀ (n : ℕ) (xs : List (Symbol α (TripleNT g σ))),
        eraseTriple (xs.take n) = (eraseTriple xs).take n := fun n xs ↦ by
      simp [eraseTriple, List.map_take]
    have herase_drop : ∀ (n : ℕ) (xs : List (Symbol α (TripleNT g σ))),
        eraseTriple (xs.drop n) = (eraseTriple xs).drop n := fun n xs ↦ by
      simp [eraseTriple, List.map_drop]
    have he₁ : eraseTriple v₁' = pre := by
      rw [herase_take, hv'erase, hv, List.append_assoc, List.take_left]
    have he_mid : eraseTriple v_mid' = r.output := by
      rw [herase_take, herase_drop, hv'erase, hv, List.append_assoc, List.drop_left,
        List.take_left]
    have he₂ : eraseTriple v₂' = post := by
      rw [herase_drop, hv'erase, hv, ← List.drop_drop, List.append_assoc, List.drop_left,
        List.drop_left]
    rw [hv'split] at hv'chain
    obtain ⟨s₂, hc12, hc₂⟩ := tripleChain_append_split hv'chain
    obtain ⟨s₁, hc₁, hc_mid⟩ := tripleChain_append_split hc12
    obtain ⟨f, hf0, hflast, hok, hvmid_eq⟩ := exists_state_fn_of_tripleChain hc_mid he_mid
    let u' := v₁' ++ [.nonterminal (some (s₁, r.input, s₂))] ++ v₂'
    have hu'chain : TripleChain M p (M.evalFrom p w) u' :=
      tripleChain_append (tripleChain_append hc₁ (.nt r.input (.nil s₂))) hc₂
    have hu'erase : eraseTriple u' = pre ++ [.nonterminal r.input] ++ post := by
      have h1 : eraseTriple (v₁' ++ [.nonterminal (some (s₁, r.input, s₂))] ++ v₂') =
          eraseTriple v₁' ++ [.nonterminal r.input] ++ eraseTriple v₂' := by
        simp [eraseTriple, eraseTripleSym]
      rw [h1, he₁, he₂]
    have hprod' : (tripleGrammar g M).Produces u' v' := by
      refine ⟨liftedRule r f, mem_tripleGrammar_rules.mpr (Or.inr ⟨r, hr, f, hok, rfl⟩), ?_⟩
      have hrw' : (liftedRule r f).Rewrites
          (v₁' ++ [.nonterminal (liftedRule r f).input] ++ v₂')
          (v₁' ++ (liftedRule r f).output ++ v₂') :=
        ContextFreeRule.rewrites_of_exists_parts (liftedRule r f) v₁' v₂'
      have hinput : (liftedRule r f).input = some (s₁, r.input, s₂) := by
        simp [liftedRule, hf0, hflast]
      have houtput : (liftedRule r f).output = v_mid' := hvmid_eq.symm
      rw [hinput, houtput, ← hv'split] at hrw'
      exact hrw'
    exact ⟨u', hu'chain, hu'erase, hprod'.trans_derives hv'der⟩

private lemma tripleGrammar_language [Fintype σ] [DecidableEq σ] [DecidableEq α]
    (g : ContextFreeGrammar α) [DecidableEq g.NT] (M : DFA α σ) [DecidablePred (· ∈ M.accept)] :
    (tripleGrammar g M).language = g.language ⊓ M.accepts := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff, Language.mem_inf, ContextFreeGrammar.mem_language_iff,
    DFA.mem_accepts, DFA.eval]
  constructor
  · intro hder
    rcases (ContextFreeGrammar.derives_nonterminal_iff).mp hder with hnil | ⟨r', hr', hinit, hrest⟩
    · obtain ⟨a, -, ha⟩ := List.map_eq_singleton_iff.mp hnil
      cases ha
    · rcases mem_tripleGrammar_rules.mp hr' with ⟨q, hq, rfl⟩ | ⟨r, -, f, -, rfl⟩
      · have hchain : TripleChain M M.start q [.nonterminal (some (M.start, g.initial, q))] :=
          .nt g.initial (.nil q)
        obtain ⟨hfinal, hgder⟩ := tripleGrammar_derives_sound hchain hrest
        have heval : M.evalFrom M.start w = q := (tripleChain_map_terminal_iff g).mp hfinal
        have hg : g.Derives [.nonterminal g.initial] (w.map Symbol.terminal) := by
          have herase_w : eraseTriple (w.map (Symbol.terminal : α → Symbol α (TripleNT g σ))) =
              w.map Symbol.terminal := by
            simp [eraseTriple, eraseTripleSym]
          have herase_init :
              eraseTriple [.nonterminal (some (M.start, g.initial, q))] =
                [.nonterminal g.initial] := rfl
          rwa [herase_init, herase_w] at hgder
        exact ⟨hg, heval.symm ▸ hq⟩
      · simp [liftedRule, tripleGrammar] at hinit
  · rintro ⟨hg, hm⟩
    obtain ⟨u', hchain, herase, hder⟩ := tripleGrammar_derives_complete (M := M) hg M.start
    have hlen : u'.length = 1 := by
      have := congrArg List.length herase
      simpa [eraseTriple] using this
    rcases List.length_eq_one_iff.mp hlen with ⟨sym, rfl⟩
    generalize hsym_eq : [sym] = us at hchain
    generalize hq_eq : M.evalFrom M.start w = qf at hchain hm
    cases hchain with
    | nil _ => cases hsym_eq
    | term _ _ =>
      cases hsym_eq
      simp [eraseTriple, eraseTripleSym] at herase
    | @nt _ r' _ A _ hnil =>
      cases hsym_eq
      cases hnil
      simp only [eraseTriple, List.map_singleton, List.cons.injEq, and_true, eraseTripleSym,
        Symbol.nonterminal.injEq] at herase
      subst herase
      have hstart : (tripleGrammar g M).Produces [.nonterminal none]
          [.nonterminal (some (M.start, g.initial, qf))] := by
        refine ⟨⟨none, [.nonterminal (some (M.start, g.initial, qf))]⟩,
          mem_tripleGrammar_rules.mpr (Or.inl ⟨qf, hm, rfl⟩),
          ContextFreeRule.Rewrites.input_output⟩
      exact hstart.trans_derives hder

/-- The intersection of a context-free language and a regular language is context-free
(Bar-Hillel triple-grammar construction). -/
theorem isContextFree_inf_regular {L R : Language α}
    (hL : L.IsContextFree) (hR : R.IsRegular) : (L ⊓ R).IsContextFree := by
  classical
  rcases hL with ⟨g, rfl⟩
  rcases hR with ⟨σ, hσ, M, rfl⟩
  exact ⟨tripleGrammar g M, tripleGrammar_language g M⟩

end TripleGrammar

/-! ### Bar-Hillel Pumping Lemma for Context-Free Languages -/

section PumpingLemma

variable {α : Type*}

mutual
  /-- A concrete derivation tree for a `ContextFreeGrammar`. -/
  private inductive DerivTree (g : ContextFreeGrammar α) : Symbol α g.NT → Type _
    | term (a : α) : DerivTree g (.terminal a)
    | node (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
        (cs : DerivForest g r.output) : DerivTree g (.nonterminal r.input)

  /-- A forest of derivation trees matching a list of grammar symbols. -/
  private inductive DerivForest (g : ContextFreeGrammar α) : List (Symbol α g.NT) → Type _
    | nil : DerivForest g []
    | cons {s : Symbol α g.NT} {ss : List (Symbol α g.NT)} :
        DerivTree g s → DerivForest g ss → DerivForest g (s :: ss)
end

mutual
  private def DerivTree.yield {g : ContextFreeGrammar α} :
      ∀ {s}, DerivTree g s → List α
    | _, .term a => [a]
    | _, .node _ _ cs => cs.yield

  private def DerivForest.yield {g : ContextFreeGrammar α} :
      ∀ {ss}, DerivForest g ss → List α
    | _, .nil => []
    | _, .cons t fs => t.yield ++ fs.yield
end

mutual
  private def DerivTree.size {g : ContextFreeGrammar α} :
      ∀ {s}, DerivTree g s → ℕ
    | _, .term _ => 1
    | _, .node _ _ cs => 1 + cs.size

  private def DerivForest.size {g : ContextFreeGrammar α} :
      ∀ {ss}, DerivForest g ss → ℕ
    | _, .nil => 0
    | _, .cons t fs => t.size + fs.size
end

mutual
  private def DerivTree.height {g : ContextFreeGrammar α} :
      ∀ {s}, DerivTree g s → ℕ
    | _, .term _ => 0
    | _, .node _ _ cs => 1 + cs.height

  private def DerivForest.height {g : ContextFreeGrammar α} :
      ∀ {ss}, DerivForest g ss → ℕ
    | _, .nil => 0
    | _, .cons t fs => max t.height fs.height
end

private def DerivForest.append {g : ContextFreeGrammar α} {u v : List (Symbol α g.NT)} :
    DerivForest g u → DerivForest g v → DerivForest g (u ++ v)
  | .nil, fv => fv
  | .cons t fu, fv => .cons t (fu.append fv)

private lemma DerivForest.yield_append {g : ContextFreeGrammar α} :
    ∀ {u v : List (Symbol α g.NT)} (fu : DerivForest g u) (fv : DerivForest g v),
      (fu.append fv).yield = fu.yield ++ fv.yield
  | [], _, .nil, _ => rfl
  | _ :: _, _, .cons t fu, fv => by
    simp only [DerivForest.append, DerivForest.yield, DerivForest.yield_append fu fv,
      List.append_assoc]

private lemma DerivForest.size_append {g : ContextFreeGrammar α} :
    ∀ {u v : List (Symbol α g.NT)} (fu : DerivForest g u) (fv : DerivForest g v),
      (fu.append fv).size = fu.size + fv.size
  | [], _, .nil, _ => by simp [DerivForest.append, DerivForest.size]
  | _ :: _, _, .cons t fu, fv => by
    simp only [DerivForest.append, DerivForest.size, DerivForest.size_append fu fv, Nat.add_assoc]

private lemma DerivForest.split_append {g : ContextFreeGrammar α} {u v : List (Symbol α g.NT)}
    (f : DerivForest g (u ++ v)) :
    ∃ (fu : DerivForest g u) (fv : DerivForest g v), f.yield = fu.yield ++ fv.yield := by
  induction u with
  | nil => exact ⟨.nil, f, rfl⟩
  | cons s u ih =>
    cases f with
    | cons t frest =>
      obtain ⟨fu, fv, hy⟩ := ih frest
      exact ⟨.cons t fu, fv, by simp [DerivForest.yield, hy, List.append_assoc]⟩

private lemma exists_derivForest_of_derives {g : ContextFreeGrammar α}
    {u : List (Symbol α g.NT)} {w : List α} (h : g.Derives u (w.map Symbol.terminal)) :
    ∃ f : DerivForest g u, f.yield = w := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have haux : ∀ l : List α, ∃ f : DerivForest g (l.map Symbol.terminal), f.yield = l := by
      intro l
      induction l with
      | nil => exact ⟨.nil, rfl⟩
      | cons a l ih =>
        obtain ⟨f, hf⟩ := ih
        exact ⟨.cons (.term a) f, by simp [DerivForest.yield, DerivTree.yield, hf]⟩
    exact haux w
  | @head u v hprod _ ih =>
    obtain ⟨fv, hfv⟩ := ih
    rcases hprod with ⟨r, hr, hrw⟩
    obtain ⟨p, q, rfl, rfl⟩ := hrw.exists_parts
    obtain ⟨fp, frest, hy₁⟩ := DerivForest.split_append (u := p) (v := r.output ++ q)
      (List.append_assoc p r.output q ▸ fv)
    obtain ⟨fr, fq, hy₂⟩ := DerivForest.split_append frest
    refine ⟨(fp.append (.cons (.node r hr fr) .nil)).append fq, ?_⟩
    have hy : ((fp.append (.cons (.node r hr fr) .nil)).append fq).yield =
        fp.yield ++ fr.yield ++ fq.yield := by
      simp [DerivForest.yield_append, DerivForest.yield, DerivTree.yield]
    rw [hy, ← hfv]
    have hfv_eq : fv.yield = fp.yield ++ (fr.yield ++ fq.yield) := by
      have hcast : ∀ {l₁ l₂ : List (Symbol α g.NT)} (heq : l₁ = l₂) (f : DerivForest g l₁),
          (heq ▸ f).yield = f.yield := by
        rintro l₁ _ rfl f
        rfl
      have h1 : (List.append_assoc p r.output q ▸ fv).yield = fv.yield :=
        hcast (List.append_assoc p r.output q) fv
      rw [← h1, hy₁, hy₂]
    rw [hfv_eq, List.append_assoc]

private lemma exists_derivTree_of_derives {g : ContextFreeGrammar α} {A : g.NT} {w : List α}
    (h : g.Derives [.nonterminal A] (w.map Symbol.terminal)) :
    ∃ t : DerivTree g (.nonterminal A), t.yield = w := by
  obtain ⟨f, hf⟩ := exists_derivForest_of_derives h
  cases f with
  | cons t fnil =>
    cases fnil
    exact ⟨t, by simpa [DerivForest.yield] using hf⟩

mutual
  private lemma derives_of_derivTree {g : ContextFreeGrammar α} :
      ∀ {s : Symbol α g.NT} (t : DerivTree g s), g.Derives [s] (t.yield.map Symbol.terminal)
    | _, .term a => .refl _
    | _, .node r hr cs =>
      have hstep : g.Produces [.nonterminal r.input] r.output :=
        ⟨r, hr, ContextFreeRule.Rewrites.input_output⟩
      hstep.trans_derives (derives_of_derivForest cs)

  private lemma derives_of_derivForest {g : ContextFreeGrammar α} :
      ∀ {ss : List (Symbol α g.NT)} (f : DerivForest g ss),
        g.Derives ss (f.yield.map Symbol.terminal)
    | _, .nil => .refl _
    | _, .cons t fs => by
      have h1 := ContextFreeGrammar.Derives.append (derives_of_derivTree t)
        (derives_of_derivForest fs)
      simpa [DerivForest.yield, List.map_append] using h1
end

mutual
  private lemma yield_length_le_pow_height_tree {g : ContextFreeGrammar α} {B : ℕ}
      (hB : 2 ≤ B) (hrule : ∀ r ∈ g.rules, r.output.length ≤ B) :
      ∀ {s : Symbol α g.NT} (t : DerivTree g s), t.yield.length ≤ B ^ t.height
    | _, .term _ => by simp [DerivTree.yield, DerivTree.height]
    | _, .node r hr cs => by
      have hlen := hrule r hr
      have ih := yield_length_le_pow_height_forest hB hrule cs
      calc cs.yield.length
          ≤ r.output.length * B ^ cs.height := ih
        _ ≤ B * B ^ cs.height := Nat.mul_le_mul_right _ hlen
        _ = B ^ (1 + cs.height) := by rw [Nat.pow_add, Nat.pow_one, Nat.mul_comm]

  private lemma yield_length_le_pow_height_forest {g : ContextFreeGrammar α} {B : ℕ}
      (hB : 2 ≤ B) (hrule : ∀ r ∈ g.rules, r.output.length ≤ B) :
      ∀ {ss : List (Symbol α g.NT)} (f : DerivForest g ss),
        f.yield.length ≤ ss.length * B ^ f.height
    | _, .nil => by simp [DerivForest.yield]
    | _, .cons t fs => by
      have iht := yield_length_le_pow_height_tree hB hrule t
      have ihfs := yield_length_le_pow_height_forest hB hrule fs
      have ht : t.yield.length ≤ B ^ max t.height fs.height :=
        iht.trans (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      have hfs : fs.yield.length ≤ _ * B ^ max t.height fs.height :=
        ihfs.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
      simp only [DerivForest.yield, List.length_append, List.length_cons, DerivForest.height]
      calc t.yield.length + fs.yield.length
          ≤ B ^ max t.height fs.height + _ * B ^ max t.height fs.height := Nat.add_le_add ht hfs
        _ = (_ + 1) * B ^ max t.height fs.height := by rw [Nat.succ_mul, Nat.add_comm]
end

/-- A derivation-tree context with root `s₁` and one hole of symbol `s₂`. -/
private inductive TreeContext (g : ContextFreeGrammar α) :
    Symbol α g.NT → Symbol α g.NT → Type _
  | hole (s : Symbol α g.NT) : TreeContext g s s
  | step (r : ContextFreeRule α g.NT) (hr : r ∈ g.rules)
      {ls rs : List (Symbol α g.NT)} {mid s₂ : Symbol α g.NT}
      (heq : r.output = ls ++ mid :: rs)
      (fl : DerivForest g ls) (c : TreeContext g mid s₂) (fr : DerivForest g rs) :
      TreeContext g (.nonterminal r.input) s₂

private def TreeContext.plug {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT} :
    TreeContext g s₁ s₂ → DerivTree g s₂ → DerivTree g s₁
  | .hole _, t => t
  | .step r hr heq fl c fr, t =>
    .node r hr (heq ▸ fl.append (.cons (c.plug t) fr))

private def TreeContext.leftYield {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT} :
    TreeContext g s₁ s₂ → List α
  | .hole _ => []
  | .step _ _ _ fl c _ => fl.yield ++ c.leftYield

private def TreeContext.rightYield {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT} :
    TreeContext g s₁ s₂ → List α
  | .hole _ => []
  | .step _ _ _ _ c fr => c.rightYield ++ fr.yield

private def TreeContext.ctxSize {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT} :
    TreeContext g s₁ s₂ → ℕ
  | .hole _ => 0
  | .step _ _ _ fl c fr => 1 + fl.size + c.ctxSize + fr.size

private lemma TreeContext.yield_plug {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (C : TreeContext g s₁ s₂) (t : DerivTree g s₂) :
    (C.plug t).yield = C.leftYield ++ t.yield ++ C.rightYield := by
  induction C with
  | hole _ => simp [TreeContext.plug, TreeContext.leftYield, TreeContext.rightYield]
  | step r hr heq fl c fr ih =>
    have hcast : ∀ {u v : List (Symbol α g.NT)} (h : u = v) (f : DerivForest g v),
        (h ▸ f).yield = f.yield := by
      rintro u _ rfl f
      rfl
    simp only [TreeContext.plug, DerivTree.yield, hcast heq, DerivForest.yield_append,
      DerivForest.yield, TreeContext.leftYield, TreeContext.rightYield, ih, List.append_assoc]

private lemma TreeContext.size_plug {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (C : TreeContext g s₁ s₂) (t : DerivTree g s₂) :
    (C.plug t).size = C.ctxSize + t.size := by
  induction C with
  | hole _ => simp [TreeContext.plug, TreeContext.ctxSize]
  | step r hr heq fl c fr ih =>
    have hcast : ∀ {u v : List (Symbol α g.NT)} (h : u = v) (f : DerivForest g v),
        (h ▸ f).size = f.size := by
      rintro u _ rfl f
      rfl
    simp only [TreeContext.plug, DerivTree.size, hcast heq, DerivForest.size_append,
      DerivForest.size, TreeContext.ctxSize, ih]
    omega

private def TreeContext.comp {g : ContextFreeGrammar α} {s₁ s₂ s₃ : Symbol α g.NT} :
    TreeContext g s₁ s₂ → TreeContext g s₂ s₃ → TreeContext g s₁ s₃
  | .hole _, C₂ => C₂
  | .step r hr heq fl c fr, C₂ => .step r hr heq fl (c.comp C₂) fr

private lemma TreeContext.plug_comp {g : ContextFreeGrammar α} {s₁ s₂ s₃ : Symbol α g.NT}
    (C₁ : TreeContext g s₁ s₂) (C₂ : TreeContext g s₂ s₃) (t : DerivTree g s₃) :
    (C₁.comp C₂).plug t = C₁.plug (C₂.plug t) := by
  induction C₁ with
  | hole _ => rfl
  | step r hr heq fl c fr ih => simp [TreeContext.comp, TreeContext.plug, ih]

private lemma TreeContext.ctxSize_comp {g : ContextFreeGrammar α} {s₁ s₂ s₃ : Symbol α g.NT}
    (C₁ : TreeContext g s₁ s₂) (C₂ : TreeContext g s₂ s₃) :
    (C₁.comp C₂).ctxSize = C₁.ctxSize + C₂.ctxSize := by
  induction C₁ with
  | hole _ => simp [TreeContext.comp, TreeContext.ctxSize]
  | step r hr heq fl c fr ih =>
    simp only [TreeContext.comp, TreeContext.ctxSize, ih]
    omega

private def TreeContext.iterate {g : ContextFreeGrammar α} {s : Symbol α g.NT}
    (C : TreeContext g s s) : ℕ → TreeContext g s s
  | 0 => .hole s
  | k + 1 => C.comp (C.iterate k)

private lemma TreeContext.yield_plug_iterate {g : ContextFreeGrammar α} {s : Symbol α g.NT}
    (C : TreeContext g s s) (t : DerivTree g s) (k : ℕ) :
    ((C.iterate k).plug t).yield =
      (List.replicate k C.leftYield).flatten ++ t.yield ++
        (List.replicate k C.rightYield).flatten := by
  induction k with
  | zero => simp [TreeContext.iterate, TreeContext.plug]
  | succ k ih =>
    simp only [TreeContext.iterate, TreeContext.plug_comp, TreeContext.yield_plug, ih,
      List.replicate_succ, List.flatten_cons, List.append_assoc]
    have hflat : ∀ (n : ℕ) (xs : List α),
        (List.replicate n xs).flatten ++ xs = xs ++ (List.replicate n xs).flatten := by
      intro n xs
      induction n with
      | zero => simp
      | succ n ihn => simp [List.replicate_succ, List.flatten_cons, List.append_assoc, ihn]
    rw [hflat k C.rightYield]

private lemma forest_exists_max_child {g : ContextFreeGrammar α} :
    ∀ {ss : List (Symbol α g.NT)} (f : DerivForest g ss), 1 ≤ f.height →
      ∃ (ls rs : List (Symbol α g.NT)) (mid : Symbol α g.NT) (heq : ss = ls ++ mid :: rs)
        (fl : DerivForest g ls) (t : DerivTree g mid) (fr : DerivForest g rs),
        t.height = f.height ∧ f = (heq ▸ fl.append (.cons t fr))
  | _, .nil, hpos => by simp [DerivForest.height] at hpos
  | _, .cons (s := s) (ss := ss) t fs, hpos => by
    simp only [DerivForest.height] at hpos ⊢
    by_cases hle : fs.height ≤ t.height
    · refine ⟨[], ss, s, rfl, .nil, t, fs, ?_, rfl⟩
      exact (max_eq_left hle).symm
    · have hlt : t.height < fs.height := Nat.lt_of_not_ge hle
      obtain ⟨ls, rs, mid, heq, fl, t', fr, hht, hfeq⟩ := forest_exists_max_child fs (by omega)
      refine ⟨s :: ls, rs, mid, by simp [heq], .cons t fl, t', fr, ?_, ?_⟩
      · rw [max_eq_right (Nat.le_of_lt hlt)]
        exact hht
      · cases heq
        cases hfeq
        rfl

private lemma exists_steep_step {g : ContextFreeGrammar α} {A : g.NT}
    (t : DerivTree g (.nonterminal A)) (h2 : 2 ≤ t.height) :
    ∃ (B : g.NT) (C : TreeContext g (.nonterminal A) (.nonterminal B))
      (t' : DerivTree g (.nonterminal B)),
      0 < C.ctxSize ∧ C.plug t' = t ∧ t'.height + 1 = t.height := by
  cases t with
  | node r hr cs =>
    simp only [DerivTree.height] at h2 ⊢
    obtain ⟨ls, rs, mid, heq, fl, child, fr, hch, hcseq⟩ := forest_exists_max_child cs (by omega)
    cases mid with
    | terminal a =>
      cases child
      simp [DerivTree.height] at hch
      omega
    | nonterminal B =>
      refine ⟨B, .step r hr heq fl (.hole (.nonterminal B)) fr, child, ?_, ?_, ?_⟩
      · simp [TreeContext.ctxSize]
      · simp only [TreeContext.plug]
        congr 1
        exact hcseq.symm
      · omega

private lemma exists_descend {g : ContextFreeGrammar α} {A : g.NT}
    (t : DerivTree g (.nonterminal A)) (k : ℕ) (hk : k + 1 ≤ t.height) :
    ∃ (B : g.NT) (C : TreeContext g (.nonterminal A) (.nonterminal B))
      (t' : DerivTree g (.nonterminal B)),
      C.plug t' = t ∧ t'.height + k = t.height := by
  induction k generalizing A with
  | zero => exact ⟨A, .hole _, t, rfl, by omega⟩
  | succ k ih =>
    obtain ⟨B, C₁, t₁, -, hplug₁, hh₁⟩ := exists_steep_step t (by omega)
    obtain ⟨D, C₂, t₂, hplug₂, hh₂⟩ := ih t₁ (by omega)
    refine ⟨D, C₁.comp C₂, t₂, ?_, by omega⟩
    rw [TreeContext.plug_comp, hplug₂, hplug₁]

/-- A chain of `k` strictly nontrivial nonterminal-to-nonterminal contexts along a path in a
derivation tree. -/
private inductive SteepChain (g : ContextFreeGrammar α) : g.NT → g.NT → ℕ → Type _
  | zero (A : g.NT) : SteepChain g A A 0
  | cons {A B D : g.NT} {k : ℕ}
      (C : TreeContext g (.nonterminal A) (.nonterminal B))
      (hpos : 0 < C.ctxSize)
      (rest : SteepChain g B D k) : SteepChain g A D (k + 1)

private def SteepChain.toContext {g : ContextFreeGrammar α} {A D : g.NT} {k : ℕ} :
    SteepChain g A D k → TreeContext g (.nonterminal A) (.nonterminal D)
  | .zero _ => .hole _
  | .cons C _ rest => C.comp rest.toContext

private def SteepChain.nodeAt {g : ContextFreeGrammar α} {A D : g.NT} :
    ∀ {k : ℕ}, SteepChain g A D k → ℕ → g.NT
  | 0, .zero A, _ => A
  | _ + 1, .cons (A := A) _ _ _, 0 => A
  | _ + 1, .cons _ _ rest, m + 1 => rest.nodeAt m

private lemma SteepChain.nodeAt_mem {g : ContextFreeGrammar α} [DecidableEq g.NT] {A D : g.NT} :
    ∀ {k : ℕ} (ch : SteepChain g A D k) (_ : DerivTree g (.nonterminal D)) (m : ℕ),
      m ≤ k → ch.nodeAt m ∈ g.rules.image ContextFreeRule.input
  | 0, .zero _, tD, _, _ => by
    cases tD with
    | node r hr _ => exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  | _ + 1, .cons C hpos _, _, 0, _ => by
    cases C with
    | hole _ => simp [TreeContext.ctxSize] at hpos
    | step r hr _ _ _ _ => exact Finset.mem_image.mpr ⟨r, hr, rfl⟩
  | _ + 1, .cons _ _ rest, tD, m + 1, hm =>
    rest.nodeAt_mem tD m (by omega)

private lemma SteepChain.split_at {g : ContextFreeGrammar α} :
    ∀ {k : ℕ} {A D : g.NT} (ch : SteepChain g A D k) (i : ℕ) (_ : i ≤ k),
      ∃ (d : ℕ) (C₁ : TreeContext g (.nonterminal A) (.nonterminal (ch.nodeAt i)))
        (sub : SteepChain g (ch.nodeAt i) D d),
        d = k - i ∧
        (∀ t : DerivTree g (.nonterminal D), C₁.plug (sub.toContext.plug t) = ch.toContext.plug t) ∧
        (∀ j : ℕ, sub.nodeAt j = ch.nodeAt (i + j))
  | 0, A, _, .zero _, 0, _ =>
    ⟨0, .hole _, .zero A, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
  | k + 1, A, D, .cons C hpos rest, 0, _ =>
    ⟨k + 1, .hole _, .cons C hpos rest, rfl, fun _ ↦ rfl, fun j ↦ by
      simp only [Nat.zero_add]; rfl⟩
  | k + 1, A, D, .cons C hpos rest, i + 1, hi => by
    obtain ⟨d, C₁', sub, hd, hplug, hnode⟩ := rest.split_at i (by omega)
    refine ⟨d, C.comp C₁', sub, by omega, fun t ↦ ?_, fun j ↦ ?_⟩
    · change (C.comp C₁').plug (sub.toContext.plug t) = (C.comp rest.toContext).plug t
      rw [TreeContext.plug_comp, TreeContext.plug_comp, hplug t]
    · rw [Nat.succ_add]
      exact hnode j

private lemma SteepChain.split_prefix {g : ContextFreeGrammar α} :
    ∀ {k : ℕ} {A D : g.NT} (ch : SteepChain g A D k) (d : ℕ) (_ : d ≤ k),
      ∃ (C₂ : TreeContext g (.nonterminal A) (.nonterminal (ch.nodeAt d)))
        (C₃ : TreeContext g (.nonterminal (ch.nodeAt d)) (.nonterminal D)),
        (0 < d → 0 < C₂.ctxSize) ∧
        ∀ t : DerivTree g (.nonterminal D), C₂.plug (C₃.plug t) = ch.toContext.plug t
  | 0, A, _, .zero _, 0, _ =>
    ⟨.hole _, .hole _, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
  | k + 1, A, D, .cons C hpos rest, 0, _ =>
    ⟨.hole _, (SteepChain.cons C hpos rest).toContext, fun h ↦ absurd h (by omega), fun _ ↦ rfl⟩
  | k + 1, A, D, .cons C hpos rest, d + 1, hd => by
    obtain ⟨C₂', C₃, -, hplug⟩ := rest.split_prefix d (by omega)
    refine ⟨C.comp C₂', C₃, fun _ ↦ ?_, fun t ↦ ?_⟩
    · have hsz := TreeContext.ctxSize_comp C C₂'
      change 0 < (C.comp C₂').ctxSize
      omega
    · change (C.comp C₂').plug (C₃.plug t) = (C.comp rest.toContext).plug t
      rw [TreeContext.plug_comp, TreeContext.plug_comp, hplug t]

private lemma exists_steepChain {g : ContextFreeGrammar α} {A : g.NT}
    (t : DerivTree g (.nonterminal A)) (k : ℕ) (hk : k + 1 ≤ t.height) :
    ∃ (D : g.NT) (ch : SteepChain g A D k) (tD : DerivTree g (.nonterminal D)),
      ch.toContext.plug tD = t := by
  induction k generalizing A with
  | zero => exact ⟨A, .zero A, t, rfl⟩
  | succ k ih =>
    obtain ⟨B, C₁, t₁, hpos₁, hplug₁, hh₁⟩ := exists_steep_step t (by omega)
    obtain ⟨D, ch', tD, hplug'⟩ := ih t₁ (by omega)
    refine ⟨D, .cons C₁ hpos₁ ch', tD, ?_⟩
    simp only [SteepChain.toContext, TreeContext.plug_comp, hplug', hplug₁]

private lemma DerivForest.height_le_append_right {g : ContextFreeGrammar α} :
    ∀ {u v : List (Symbol α g.NT)} (fu : DerivForest g u) (fv : DerivForest g v),
      fv.height ≤ (fu.append fv).height
  | [], _, .nil, _ => le_refl _
  | _ :: _, _, .cons _ fu', fv =>
    (DerivForest.height_le_append_right fu' fv).trans (le_max_right _ _)

private lemma DerivTree.height_le_of_plug {g : ContextFreeGrammar α} {s₁ s₂ : Symbol α g.NT}
    (C : TreeContext g s₁ s₂) (t : DerivTree g s₂) : t.height ≤ (C.plug t).height := by
  induction C with
  | hole _ => exact le_refl _
  | step r hr heq fl c fr ih =>
    have hcast : ∀ {u v : List (Symbol α g.NT)} (h : u = v) (f : DerivForest g v),
        (h ▸ f).height = f.height := by
      rintro u _ rfl f
      rfl
    simp only [TreeContext.plug, DerivTree.height, hcast heq]
    have h0 : t.height ≤ (c.plug t).height := ih t
    have h1 : (c.plug t).height ≤ (DerivForest.cons (c.plug t) fr).height := le_max_left _ _
    have h2 : (DerivForest.cons (c.plug t) fr).height ≤
        (fl.append (DerivForest.cons (c.plug t) fr)).height :=
      DerivForest.height_le_append_right fl _
    omega

/-- The Bar-Hillel pumping lemma for context-free languages: for every context-free language `L`,
there exists a pumping length `p ≥ 1` such that every word `w ∈ L` of length at least `p` splits
as `w = u ++ v ++ x ++ y ++ z` with `v ++ y ≠ []`, `(v ++ x ++ y).length ≤ p`, and
`u ++ v^k ++ x ++ y^k ++ z ∈ L` for all `k : ℕ`. -/
theorem cfg_pumping_lemma {L : Language α} (hL : L.IsContextFree) :
    ∃ p : ℕ, 1 ≤ p ∧ ∀ w ∈ L, p ≤ w.length →
      ∃ u v x y z : List α,
        w = u ++ v ++ x ++ y ++ z ∧
        v ++ y ≠ [] ∧
        (v ++ x ++ y).length ≤ p ∧
        ∀ k : ℕ,
          u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z ∈ L := by
  classical
  rcases hL with ⟨g, rfl⟩
  let N := (g.rules.image ContextFreeRule.input).card
  let B := max 2 (g.rules.sup (fun r ↦ r.output.length))
  have hB2 : 2 ≤ B := le_max_left _ _
  have hruleB : ∀ r ∈ g.rules, r.output.length ≤ B := fun r hr ↦
    (Finset.le_sup (f := fun r : ContextFreeRule α g.NT ↦ r.output.length) hr).trans
      (le_max_right _ _)
  let p := B ^ (N + 1)
  have hp1 : 1 ≤ p := Nat.one_le_pow _ _ (by omega)
  refine ⟨p, hp1, fun w hw hlen ↦ ?_⟩
  have hder : g.Derives [.nonterminal g.initial] (w.map Symbol.terminal) :=
    (ContextFreeGrammar.mem_language_iff g w).mp hw
  have hex : ∃ n : ℕ, ∃ t : DerivTree g (.nonterminal g.initial), t.yield = w ∧ t.size = n := by
    obtain ⟨t, ht⟩ := exists_derivTree_of_derives hder
    exact ⟨t.size, t, ht, rfl⟩
  obtain ⟨t, htyield, htsize⟩ := Nat.find_spec hex
  have hmin : ∀ t' : DerivTree g (.nonterminal g.initial), t'.yield = w → t.size ≤ t'.size := by
    intro t' ht'
    rw [htsize]
    exact Nat.find_min' hex ⟨t', ht', rfl⟩
  have hht_ge : N + 1 ≤ t.height := by
    by_contra hlt
    have hle : t.height ≤ N := by omega
    have hyb : t.yield.length ≤ B ^ t.height := yield_length_le_pow_height_tree hB2 hruleB t
    have hpow : B ^ t.height < B ^ (N + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_of_le hle)
    rw [htyield] at hyb
    omega
  obtain ⟨B₀, Ctop, tsub, htop_plug, hsub_h⟩ :=
    exists_descend t (t.height - (N + 1)) (by omega)
  have hsub_ht : tsub.height = N + 1 := by omega
  obtain ⟨D, ch, tD, hch_plug⟩ := exists_steepChain tsub N (by omega)
  let S := g.rules.image ContextFreeRule.input
  let gFun : Fin (N + 1) → S := fun i ↦ ⟨ch.nodeAt i.val, ch.nodeAt_mem tD i.val (by omega)⟩
  have hcard : Fintype.card S < Fintype.card (Fin (N + 1)) := by
    simp [S, N]
  obtain ⟨i, j, hij_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt gFun hcard
  have hAeq : ch.nodeAt i.val = ch.nodeAt j.val := congrArg Subtype.val hfeq
  wlog hij : i < j generalizing i j
  · exact this j i hij_ne.symm hfeq.symm hAeq.symm
      (lt_of_le_of_ne (le_of_not_gt hij) hij_ne.symm)
  obtain ⟨d, Cmid_top, sub, hd_eq, hsplit_plug, hsplit_node⟩ := ch.split_at i.val (by omega)
  obtain ⟨C₂', C₃', hC₂'_pos, hsub_plug⟩ := sub.split_prefix (j.val - i.val) (by omega)
  have hnode_eq : sub.nodeAt (j.val - i.val) = ch.nodeAt i.val := by
    rw [hsplit_node]
    have hidx : i.val + (j.val - i.val) = j.val := by omega
    rw [hidx, hAeq]
  have haux : ∀ (A' : g.NT) (hA' : A' = ch.nodeAt i.val)
      (C₂ : TreeContext g (.nonterminal (ch.nodeAt i.val)) (.nonterminal A'))
      (C₃ : TreeContext g (.nonterminal A') (.nonterminal D)),
      0 < C₂.ctxSize →
      C₂.plug (C₃.plug tD) = sub.toContext.plug tD →
      ∃ u v x y z : List α,
        w = u ++ v ++ x ++ y ++ z ∧
        v ++ y ≠ [] ∧
        (v ++ x ++ y).length ≤ p ∧
        ∀ k : ℕ, u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z ∈
          g.language := by
    rintro _ rfl C₂ C₃ hC₂_pos hC₂_plug
    let C₁ := Ctop.comp Cmid_top
    let t₀ := C₃.plug tD
    have hC₁_plug : C₁.plug (C₂.plug t₀) = t := by
      simp only [C₁, t₀, TreeContext.plug_comp, hC₂_plug, hsplit_plug tD, hch_plug, htop_plug]
    let u := C₁.leftYield
    let v := C₂.leftYield
    let x := t₀.yield
    let y := C₂.rightYield
    let z := C₁.rightYield
    refine ⟨u, v, x, y, z, ?_, ?_, ?_, ?_⟩
    · have := congrArg DerivTree.yield hC₁_plug
      rw [htyield, TreeContext.yield_plug, TreeContext.yield_plug] at this
      simpa [u, v, x, y, z, List.append_assoc] using this.symm
    · intro hvy
      have hv_nil : v = [] := (List.append_eq_nil_iff.mp hvy).1
      have hy_nil : y = [] := (List.append_eq_nil_iff.mp hvy).2
      let t_small := C₁.plug t₀
      have hy_small : t_small.yield = w := by
        have hy_big := congrArg DerivTree.yield hC₁_plug
        rw [htyield, TreeContext.yield_plug, TreeContext.yield_plug] at hy_big
        rw [TreeContext.yield_plug]
        simpa [u, v, x, y, z, hv_nil, hy_nil] using hy_big
      have hsize_lt : t_small.size < t.size := by
        have hs_big := congrArg DerivTree.size hC₁_plug
        rw [TreeContext.size_plug, TreeContext.size_plug] at hs_big
        rw [TreeContext.size_plug]
        omega
      exact absurd (hmin t_small hy_small) (Nat.not_le_of_lt hsize_lt)
    · have hvyx : v ++ x ++ y = (C₂.plug t₀).yield := (TreeContext.yield_plug C₂ t₀).symm
      rw [hvyx]
      have hhi : (C₂.plug t₀).height ≤ N + 1 := by
        have h1 : (C₂.plug t₀).height ≤ (Cmid_top.plug (C₂.plug t₀)).height :=
          DerivTree.height_le_of_plug Cmid_top (C₂.plug t₀)
        have h2 : Cmid_top.plug (C₂.plug t₀) = tsub := by
          simp only [t₀, hC₂_plug, hsplit_plug tD, hch_plug]
        rw [h2, hsub_ht] at h1
        exact h1
      exact (yield_length_le_pow_height_tree hB2 hruleB (C₂.plug t₀)).trans
        (Nat.pow_le_pow_right (by omega) hhi)
    · intro k
      let tk := C₁.plug ((C₂.iterate k).plug t₀)
      have htk_yield : tk.yield =
          u ++ (List.replicate k v).flatten ++ x ++ (List.replicate k y).flatten ++ z := by
        change (C₁.plug ((C₂.iterate k).plug t₀)).yield = _
        rw [TreeContext.yield_plug, TreeContext.yield_plug_iterate]
        simp [u, v, x, y, z, List.append_assoc]
      rw [ContextFreeGrammar.mem_language_iff, ← htk_yield]
      exact derives_of_derivTree tk
  exact haux _ hnode_eq C₂' C₃' (hC₂'_pos (by omega)) (hsub_plug tD)

end PumpingLemma

end Papers.arxiv_2309_02759
