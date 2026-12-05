module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Papers.arxiv_2301_03708.SquarefreeCompiler
public import Papers.arxiv_2301_03708.DiophantinePCP

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith

/-!
# Operational State Complexity of `(∩, ♯)`-Compositions and Theorem 4

This module formalizes Section 4 of Salomaa–Salomaa–Smith (`arXiv:2301.03708`):
1. `capSharpComp_preciseWorstCaseStateComplexity`: proves that for every `(∩, ♯)`-composition `C`,
   `capSharpMaxSC C x = 1 + ∑_{j} ∏_{k ∈ β_j} x_k` is the precise worst-case deterministic state
   complexity of `C.eval` (upper bound by product-chain DFA; lower bound by modulo-counter
   languages and Myhill–Nerode pairwise distinguishability).
2. `isStateComplexityUpperBound_capSharpComp_iff`: characterizes when an arbitrary function `g` is
   a state complexity upper bound of `C.eval` in terms of pointwise domination on `ℕ_+^m`.
3. **Theorem 4 (`salomaa_undecidable_state_complexity_upper_bound`)**: proves that there exists an
   effectively constructible (`Primrec`) sequence `C_i` of `(∩, ♯)`-compositions such that, given
   `i ∈ ℕ` and a positive-integer-coefficient polynomial `P` over the same number of variables as
   `C_i`, it is undecidable whether `P` is a state complexity upper bound for `C_i`.
4. `salomaa_undecidable_state_complexity_upper_bound_nonvacuous`: unconditional non-vacuity
   witness exhibiting both positive and negative matched `(i, P)` instances for the sequence.
-/

public section

namespace Papers.arxiv_2301_03708

/-! ## 1. Marked Concatenation Splitting Lemmas -/

section MarkedConcatLemmas

/-- Split a word over `Option α` at the first occurrence of the marker `none`. -/
private def splitFirstNone {α : Type} : List (Option α) → List α × Option (List (Option α))
  | [] => ([], none)
  | none :: rest => ([], some rest)
  | some a :: rest =>
      let r := splitFirstNone rest
      (a :: r.1, r.2)

private theorem splitFirstNone_eq_none {α : Type} {w : List (Option α)} {u : List α}
    (h : splitFirstNone w = (u, none)) : w = u.map some := by
  induction w generalizing u with
  | nil =>
    simp only [splitFirstNone, Prod.mk.injEq, and_true] at h
    rw [← h]; rfl
  | cons c rest ih =>
    cases c with
    | none => simp [splitFirstNone] at h
    | some a =>
      simp only [splitFirstNone, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      exact congrArg (some a :: ·) (ih (Prod.ext rfl h2))

private theorem splitFirstNone_eq_some {α : Type} {w rest : List (Option α)} {u : List α}
    (h : splitFirstNone w = (u, some rest)) : w = u.map some ++ [none] ++ rest := by
  induction w generalizing u rest with
  | nil => simp [splitFirstNone] at h
  | cons c w' ih =>
    cases c with
    | none =>
      simp only [splitFirstNone, Prod.mk.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    | some a =>
      simp only [splitFirstNone, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h2⟩
      rw [List.map_cons, List.cons_append, List.cons_append]
      exact congrArg (some a :: ·) (ih (Prod.ext rfl h2))

private theorem map_some_ne_append_none {α : Type} (u v : List α) (r : List (Option α)) :
    u.map some ≠ v.map some ++ [none] ++ r := by
  intro h
  have hmem : (none : Option α) ∈ v.map some ++ [none] ++ r := by simp
  rw [← h] at hmem
  simp at hmem

private theorem map_some_append_none_inj {α : Type} {u₁ u₂ : List α} {r₁ r₂ : List (Option α)}
    (h : u₁.map some ++ [none] ++ r₁ = u₂.map some ++ [none] ++ r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  induction u₁ generalizing u₂ with
  | nil =>
    cases u₂ with
    | nil => simpa using h
    | cons a u₂ => simp at h
  | cons a u₁ ih =>
    cases u₂ with
    | nil => simp at h
    | cons b u₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at h
      rcases h with ⟨rfl, hrest⟩
      obtain ⟨hu, hr⟩ := ih hrest
      exact ⟨congrArg (a :: ·) hu, hr⟩

/-- Join a list of base words with `none` markers: `u₀.map some ++ [none] ++ u₁.map some ++ ⋯`. -/
private def joinMarked {α : Type} : List (List α) → List (Option α)
  | [] => []
  | [u] => u.map some
  | u :: v :: vs => u.map some ++ [none] ++ joinMarked (v :: vs)

private theorem countNone_map_some {α : Type} (u : List α) :
    (u.map some).countP Option.isNone = 0 := by
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem countNone_replicate_none {α : Type} (k : ℕ) :
    (List.replicate k (none : Option α)).countP Option.isNone = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem countNone_joinMarked {α : Type} :
    ∀ {us : List (List α)}, us ≠ [] →
      (joinMarked us).countP Option.isNone = us.length - 1
  | [], h => absurd rfl h
  | [u], _ => by simp [joinMarked]
  | u :: v :: vs, _ => by
    simp only [joinMarked, List.countP_append, countNone_map_some, List.countP_cons,
      List.countP_nil, Option.isNone_none, ↓reduceIte, zero_add, List.length_cons]
    have ih := countNone_joinMarked (us := v :: vs) (by simp)
    simp only [List.length_cons] at ih
    omega

private theorem mem_markedConcat_iff_joinMarked {α : Type} :
    ∀ {Ls : List (Language α)}, Ls ≠ [] → ∀ {w : List (Option α)},
      w ∈ markedConcat Ls ↔
        ∃ (us : List (List α)) (hlen : us.length = Ls.length),
          (∀ (j : ℕ) (hj : j < Ls.length), us[j]'(hlen ▸ hj) ∈ Ls[j]) ∧
          w = joinMarked us
  | [], h, _ => absurd rfl h
  | [L], _, w => by
    simp only [markedConcat_singleton, mem_liftLanguage_iff, List.length_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨[u], rfl, fun j hj => ?_, rfl⟩
      have : j = 0 := by omega
      subst this; exact hu
    · rintro ⟨us, hlen, hmem, rfl⟩
      cases us with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => exact ⟨u, hmem 0 (by omega), rfl⟩
        | cons _ _ => simp at hlen
  | L₁ :: L₂ :: Ls, _, w => by
    rw [markedConcat_cons_cons]
    have ih := fun {w' : List (Option α)} =>
      mem_markedConcat_iff_joinMarked (Ls := L₂ :: Ls) (by simp) (w := w')
    constructor
    · intro hw
      rw [Language.mem_mul] at hw
      obtain ⟨w1, hw1, w2, hw2, rfl⟩ := hw
      rw [Language.mem_mul] at hw1
      obtain ⟨u_opt, hu_opt, m_opt, hm_opt, rfl⟩ := hw1
      rw [mem_liftLanguage_iff] at hu_opt
      obtain ⟨u, hu, rfl⟩ := hu_opt
      have hm_eq : m_opt = [none] := by simpa using hm_opt
      subst hm_eq
      obtain ⟨us, hus_len, hus_mem, rfl⟩ := ih.mp hw2
      cases us with
      | nil => simp at hus_len
      | cons v vs =>
        refine ⟨u :: v :: vs, by simp [hus_len], fun j hj => ?_, by simp [joinMarked]⟩
        cases j with
        | zero => exact hu
        | succ j' => exact hus_mem j' (by simpa using hj)
    · rintro ⟨us, hlen, hmem, rfl⟩
      cases us with
      | nil => simp at hlen
      | cons u rest =>
        cases rest with
        | nil => simp at hlen
        | cons v vs =>
          simp only [joinMarked]
          rw [Language.mem_mul]
          refine ⟨u.map some ++ [none], ?_, joinMarked (v :: vs), ?_, rfl⟩
          · rw [Language.mem_mul]
            exact ⟨u.map some, mem_liftLanguage_iff.mpr ⟨u, hmem 0 (by simp), rfl⟩,
              [none], by simp, rfl⟩
          · exact ih.mpr ⟨v :: vs, by simpa using hlen,
              fun j hj => hmem (j + 1) (by simpa using hj), rfl⟩

private theorem countNone_of_mem_markedConcat {α : Type} {Ls : List (Language α)}
    (hLs : Ls ≠ []) {w : List (Option α)} (hw : w ∈ markedConcat Ls) :
    w.countP Option.isNone = Ls.length - 1 := by
  obtain ⟨us, hlen, _, rfl⟩ := (mem_markedConcat_iff_joinMarked hLs).mp hw
  have hus : us ≠ [] := fun h => by
    rw [h] at hlen; exact hLs (List.eq_nil_of_length_eq_zero hlen.symm)
  rw [countNone_joinMarked hus, hlen]

private theorem mem_markedConcat_cons_cons_iff {α : Type} {L₁ L₂ : Language α}
    {Ls : List (Language α)} {u : List α} {rest : List (Option α)} :
    u.map some ++ [none] ++ rest ∈ markedConcat (L₁ :: L₂ :: Ls) ↔
      u ∈ L₁ ∧ rest ∈ markedConcat (L₂ :: Ls) := by
  rw [markedConcat_cons_cons]
  constructor
  · intro hw
    rw [Language.mem_mul] at hw
    obtain ⟨w1, hw1, w2, hw2, heq⟩ := hw
    rw [Language.mem_mul] at hw1
    obtain ⟨u_opt, hu_opt, m_opt, hm_opt, rfl⟩ := hw1
    rw [mem_liftLanguage_iff] at hu_opt
    obtain ⟨u', hu', rfl⟩ := hu_opt
    have hm_eq : m_opt = [none] := by simpa using hm_opt
    subst hm_eq
    obtain ⟨rfl, rfl⟩ := map_some_append_none_inj heq
    exact ⟨hu', hw2⟩
  · rintro ⟨hu, hrest⟩
    rw [Language.mem_mul]
    refine ⟨u.map some ++ [none], ?_, rest, hrest, rfl⟩
    rw [Language.mem_mul]
    exact ⟨u.map some, mem_liftLanguage_iff.mpr ⟨u, hu, rfl⟩, [none], by simp, rfl⟩

private theorem not_mem_markedConcat_cons_cons_map_some {α : Type} {L₁ L₂ : Language α}
    {Ls : List (Language α)} (u : List α) :
    u.map some ∉ markedConcat (L₁ :: L₂ :: Ls) := by
  intro hw
  have hc := countNone_of_mem_markedConcat (by simp) hw
  rw [countNone_map_some] at hc
  simp at hc

end MarkedConcatLemmas

/-! ## 2. Upper Bound: Exact Product-Chain DFA for `CapSharpComp` -/

section UpperBoundDFA

/-- State space of factor `j` in the product-chain DFA for `C`. -/
private abbrev FactorState (C : CapSharpComp) (Q : Fin C.numVars → Type)
    (j : Fin C.terms.length) : Type :=
  ∀ p : Fin (C.terms[j.1]'j.2).length,
    Q ⟨(C.terms[j.1]'j.2)[p.1]'p.2,
      C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩

/-- Full state space `Option (Σ j, FactorState C Q j)` of cardinality `capSharpMaxSC C (|Q|)`. -/
private abbrev CapSharpState (C : CapSharpComp) (Q : Fin C.numVars → Type) : Type :=
  Option (Σ j : Fin C.terms.length, FactorState C Q j)

private theorem card_capSharpState (C : CapSharpComp) (Q : Fin C.numVars → Type)
    [∀ i, Fintype (Q i)] :
    Fintype.card (CapSharpState C Q) = capSharpMaxSC C (fun i => Fintype.card (Q i)) := by
  rw [capSharpMaxSC_eq, Fintype.card_option, Fintype.card_sigma, add_comm]
  congr 1
  have hprod : ∀ (t : List ℕ) (ht : ∀ k ∈ t, k < C.numVars),
      (∏ p : Fin t.length,
        Fintype.card (Q ⟨t[p.1]'p.2, ht _ (List.getElem_mem p.2)⟩)) =
      (t.map fun k => if hk : k < C.numVars then Fintype.card (Q ⟨k, hk⟩) else 1).prod := by
    intro t
    induction t with
    | nil => intro _; simp
    | cons k t ih =>
      intro ht
      have hk : k < C.numVars := ht k (by simp)
      simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
        List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.prod_cons, hk,
        ↓reduceDIte]
      congr 1
      exact ih (fun a ha => ht a (List.mem_cons_of_mem _ ha))
  have hsum : ∀ (l : List (List ℕ)) (hl : ∀ t ∈ l, ∀ k ∈ t, k < C.numVars),
      (∑ j : Fin l.length,
        ∏ p : Fin (l[j.1]'j.2).length,
          Fintype.card (Q ⟨(l[j.1]'j.2)[p.1]'p.2,
            hl _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩)) =
      (l.map fun t => (t.map fun k => if hk : k < C.numVars then
        Fintype.card (Q ⟨k, hk⟩) else 1).prod).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons t l ih =>
      intro hl
      simp only [List.map_cons, List.sum_cons, List.length_cons, Fin.sum_univ_succ]
      congr 1
      · exact hprod t (hl t (by simp))
      · exact ih (fun a ha => hl a (List.mem_cons_of_mem _ ha))
  calc ∑ j : Fin C.terms.length, Fintype.card (FactorState C Q j)
      = ∑ j : Fin C.terms.length, ∏ p : Fin (C.terms[j.1]'j.2).length,
          Fintype.card (Q ⟨(C.terms[j.1]'j.2)[p.1]'p.2,
            C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩) :=
        Finset.sum_congr rfl fun j _ => Fintype.card_pi
    _ = _ := hsum C.terms C.terms_lt

/-- Product-chain DFA recognizing `C.eval (fun i => (M i).accepts)`. -/
private noncomputable def capSharpDFA {α : Type} (C : CapSharpComp) (Q : Fin C.numVars → Type)
    (M : ∀ i : Fin C.numVars, DFA α (Q i)) : DFA (Option α) (CapSharpState C Q) := by
  classical
  exact
    { start := some ⟨⟨0, by have := C.two_le_terms; omega⟩, fun p => (M _).start⟩
      step := fun s c =>
        match s, c with
        | none, _ => none
        | some ⟨j, q⟩, some a => some ⟨j, fun p => (M _).step (q p) a⟩
        | some ⟨j, q⟩, none =>
            if h : (∀ p, q p ∈ (M _).accept) ∧ j.1 + 1 < C.terms.length then
              some ⟨⟨j.1 + 1, h.2⟩, fun p => (M _).start⟩
            else none
      accept := { s | ∃ (q : FactorState C Q ⟨C.terms.length - 1,
            by have := C.two_le_terms; omega⟩),
          s = some ⟨⟨C.terms.length - 1, by have := C.two_le_terms; omega⟩, q⟩ ∧
          ∀ p, q p ∈ (M _).accept } }

private theorem capSharpDFA_evalFrom_none {α : Type} (C : CapSharpComp) (Q : Fin C.numVars → Type)
    (M : ∀ i : Fin C.numVars, DFA α (Q i)) (w : List (Option α)) :
    (capSharpDFA C Q M).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons c w ih => simpa [DFA.evalFrom, capSharpDFA] using ih

private theorem capSharpDFA_evalFrom_map_some {α : Type} (C : CapSharpComp)
    (Q : Fin C.numVars → Type) (M : ∀ i : Fin C.numVars, DFA α (Q i))
    (j : Fin C.terms.length) (q : FactorState C Q j) (u : List α) :
    (capSharpDFA C Q M).evalFrom (some ⟨j, q⟩) (u.map some) =
      some ⟨j, fun p => (M _).evalFrom (q p) u⟩ := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons, DFA.evalFrom_cons]
    change (capSharpDFA C Q M).evalFrom (some ⟨j, fun p => (M _).step (q p) a⟩) (u.map some) = _
    rw [ih]

private theorem capSharpDFA_accepts {α : Type} (C : CapSharpComp) (Q : Fin C.numVars → Type)
    (M : ∀ i : Fin C.numVars, DFA α (Q i)) :
    (capSharpDFA C Q M).accepts = C.eval (fun i => (M i).accepts) := by
  let L : Fin C.numVars → Language α := fun i => (M i).accepts
  have hmem_inter : ∀ (j : Fin C.terms.length) (u : List α),
      (∀ p : Fin (C.terms[j.1]'j.2).length,
        (M ⟨(C.terms[j.1]'j.2)[p.1]'p.2,
          C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩).eval u ∈
          (M _).accept) ↔
      u ∈ evalInterTerm L (C.terms[j.1]'j.2) := by
    intro j u
    rw [mem_evalInterTerm_iff]
    constructor
    · intro h k hk hk_lt
      obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hk
      exact h ⟨p, hp⟩
    · intro h p
      exact h _ (List.getElem_mem p.2) _
  have hind : ∀ (d : ℕ) (j : Fin C.terms.length), j.1 + d + 1 = C.terms.length →
      ∀ w : List (Option α),
        (capSharpDFA C Q M).evalFrom (some ⟨j, fun p => (M _).start⟩) w ∈
            (capSharpDFA C Q M).accept ↔
          w ∈ markedConcat ((C.terms.drop j.1).map (evalInterTerm L)) := by
    intro d
    induction d with
    | zero =>
      intro j hj w
      have hdrop : C.terms.drop j.1 = [C.terms[j.1]'j.2] := by
        rw [List.drop_eq_getElem_cons j.2]
        have hnil : C.terms.drop (j.1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hnil]
      rw [hdrop, List.map_singleton, markedConcat_singleton, mem_liftLanguage_iff]
      rcases hsp : splitFirstNone w with ⟨u, _ | rest⟩
      · obtain rfl := splitFirstNone_eq_none hsp
        rw [capSharpDFA_evalFrom_map_some]
        have hj_last : j = ⟨C.terms.length - 1,
            Nat.sub_lt (lt_of_lt_of_le (by norm_num) C.two_le_terms) Nat.zero_lt_one⟩ :=
          Fin.ext (by dsimp only; omega)
        clear hdrop hj hsp
        subst hj_last
        constructor
        · rintro ⟨q', hq', hacc⟩
          simp only [Option.some.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at hq'
          subst hq'
          exact ⟨u, (hmem_inter _ u).mp hacc, rfl⟩
        · rintro ⟨u', hu', hmap⟩
          have hu_eq : u = u' := List.map_injective_iff.mpr (Option.some_injective _) hmap
          subst hu_eq
          exact ⟨fun p => (M _).eval u, rfl, (hmem_inter _ u).mpr hu'⟩
      · obtain rfl := splitFirstNone_eq_some hsp
        rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, capSharpDFA_evalFrom_map_some]
        have hstep_none :
            (capSharpDFA C Q M).evalFrom
              (some ⟨j, fun p => (M _).evalFrom (M _).start u⟩) [none] = none := by
          simp only [DFA.evalFrom_singleton, capSharpDFA]
          have hnot : ¬ j.1 + 1 < C.terms.length := by omega
          simp [hnot]
        rw [hstep_none, capSharpDFA_evalFrom_none]
        constructor
        · rintro ⟨_, h, _⟩; simp at h
        · rintro ⟨u', _, heq⟩; exact absurd heq.symm (map_some_ne_append_none u' u rest)
    | succ d ih =>
      intro j hj w
      have hj1 : j.1 + 1 < C.terms.length := by omega
      have hdrop : C.terms.drop j.1 =
          C.terms[j.1]'j.2 :: C.terms[j.1 + 1]'hj1 :: C.terms.drop (j.1 + 2) := by
        rw [List.drop_eq_getElem_cons j.2, List.drop_eq_getElem_cons hj1]
      have hdrop1 : C.terms.drop (j.1 + 1) = C.terms[j.1 + 1]'hj1 :: C.terms.drop (j.1 + 2) :=
        List.drop_eq_getElem_cons hj1
      rw [hdrop, List.map_cons, List.map_cons]
      rcases hsp : splitFirstNone w with ⟨u, _ | rest⟩
      · obtain rfl := splitFirstNone_eq_none hsp
        rw [capSharpDFA_evalFrom_map_some]
        constructor
        · rintro ⟨q', hq', _⟩
          have hjeq : j.1 = C.terms.length - 1 := by
            have := congrArg (Option.map Sigma.fst) hq'
            simp only [Option.map_some, Option.some.injEq] at this
            exact congrArg Fin.val this
          omega
        · intro hmem; exact absurd hmem (not_mem_markedConcat_cons_cons_map_some u)
      · obtain rfl := splitFirstNone_eq_some hsp
        rw [mem_markedConcat_cons_cons_iff, ← List.map_cons, ← hdrop1]
        rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, capSharpDFA_evalFrom_map_some]
        by_cases hu : u ∈ evalInterTerm L (C.terms[j.1]'j.2)
        · have hacc_u : ∀ p : Fin (C.terms[j.1]'j.2).length,
              (M _).evalFrom (M _).start u ∈ (M _).accept := (hmem_inter j u).mpr hu
          have hstep_none :
              (capSharpDFA C Q M).evalFrom
                (some ⟨j, fun p => (M _).evalFrom (M _).start u⟩) [none] =
                some ⟨⟨j.1 + 1, hj1⟩, fun p => (M _).start⟩ := by
            simp [capSharpDFA, hacc_u, hj1]
          rw [hstep_none, ih ⟨j.1 + 1, hj1⟩ (by dsimp only; omega) rest]
          simp [hu]
        · have hnot_acc : ¬ ∀ p : Fin (C.terms[j.1]'j.2).length,
              (M _).evalFrom (M _).start u ∈ (M _).accept := fun h => hu ((hmem_inter j u).mp h)
          have hstep_none :
              (capSharpDFA C Q M).evalFrom
                (some ⟨j, fun p => (M _).evalFrom (M _).start u⟩) [none] = none := by
            simp [capSharpDFA, hnot_acc]
          rw [hstep_none, capSharpDFA_evalFrom_none]
          simp only [hu, false_and, iff_false]
          rintro ⟨_, h, _⟩; simp at h
  ext w
  rw [CapSharpComp.eval_eq]
  have h0 := hind (C.terms.length - 1) ⟨0, by have := C.two_le_terms; omega⟩
    (by have := C.two_le_terms; dsimp only; omega) w
  simpa [DFA.mem_accepts, DFA.eval, capSharpDFA] using h0

theorem capSharpComp_isStateComplexityUpperBound (C : CapSharpComp) :
    IsStateComplexityUpperBound C.eval (capSharpMaxSC C) := by
  rw [isStateComplexityUpperBound_iff]
  intro α L hreg
  choose Q instQ M hM_acc hM_card using fun i => exists_dfa_of_isRegular (hreg i)
  refine ⟨CapSharpState C Q, inferInstance, capSharpDFA C Q M, ?_, ?_⟩
  · rw [capSharpDFA_accepts]
    have hL : (fun i => (M i).accepts) = L := funext hM_acc
    rw [hL]
  · rw [card_capSharpState]
    have hc : (fun i => Fintype.card (Q i)) = (fun i => stateComplexity (L i)) := funext hM_card
    rw [hc]

end UpperBoundDFA

/-! ## 3. Lower Bound: Modulo-Counter Witness Languages -/

section LowerBoundCounter

/-- Modulo-`n` counter language for letter `k : Fin m`. -/
private def modLang {m : ℕ} (k : Fin m) (n : ℕ) : Language (Fin m) :=
  {w | w.count k % n = 0}

private def modDFA {m : ℕ} (k : Fin m) {n : ℕ} (hn : 1 ≤ n) : DFA (Fin m) (Fin n) where
  start := ⟨0, by omega⟩
  step q a := if a = k then ⟨(q.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ else q
  accept := {⟨0, by omega⟩}

private theorem modDFA_evalFrom {m : ℕ} (k : Fin m) {n : ℕ} (hn : 1 ≤ n)
    (q : Fin n) (w : List (Fin m)) :
    ((modDFA k hn).evalFrom q w).1 = (q.1 + w.count k) % n := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom, Nat.mod_eq_of_lt q.2]
  | cons a w ih =>
    simp only [DFA.evalFrom_cons, ih, List.count_cons, beq_iff_eq]
    by_cases ha : a = k
    · subst ha
      simp only [modDFA, ↓reduceIte, Nat.mod_add_mod]
      congr 1; omega
    · simp [modDFA, ha]

private theorem modDFA_accepts {m : ℕ} (k : Fin m) {n : ℕ} (hn : 1 ≤ n) :
    (modDFA k hn).accepts = modLang k n := by
  ext w
  rw [DFA.mem_accepts, DFA.eval]
  change (modDFA k hn).evalFrom (modDFA k hn).start w = ⟨0, by omega⟩ ↔ w.count k % n = 0
  rw [Fin.ext_iff, modDFA_evalFrom]
  simp [modDFA]

private theorem modLang_isRegular_and_sc {m : ℕ} (k : Fin m) {n : ℕ} (hn : 1 ≤ n) :
    (modLang k n).IsRegular ∧ stateComplexity (modLang k n) = n := by
  have hreg : (modLang k n).IsRegular := by
    rw [← modDFA_accepts k hn]
    exact ⟨Fin n, inferInstance, modDFA k hn, rfl⟩
  have hle : stateComplexity (modLang k n) ≤ n := by
    simpa [Fintype.card_fin] using stateComplexity_le_of_dfa (modDFA_accepts k hn)
  let f : Fin n → List (Fin m) := fun r => List.replicate r.1 k
  have hdist : ∀ r₁ r₂ : Fin n, r₁ ≠ r₂ →
      ∃ z : List (Fin m), ¬ (f r₁ ++ z ∈ modLang k n ↔ f r₂ ++ z ∈ modLang k n) := by
    intro r₁ r₂ hne
    refine ⟨List.replicate (n - r₁.1) k, ?_⟩
    change ¬ ((List.replicate r₁.1 k ++ List.replicate (n - r₁.1) k).count k % n = 0 ↔
      (List.replicate r₂.1 k ++ List.replicate (n - r₁.1) k).count k % n = 0)
    simp only [List.count_append, List.count_replicate_self]
    have h1 : (r₁.1 + (n - r₁.1)) % n = 0 := by
      rw [Nat.add_sub_of_le (le_of_lt r₁.2), Nat.mod_self]
    have h2 : (r₂.1 + (n - r₁.1)) % n ≠ 0 := by
      intro h0
      have hne_val : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne_val with hlt | hgt
      · have hsub : r₂.1 + (n - r₁.1) = n + (r₂.1 - r₁.1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h0
        omega
      · have hlt2 : r₂.1 + (n - r₁.1) < n := by omega
        rw [Nat.mod_eq_of_lt hlt2] at h0
        omega
    intro hiff
    exact h2 (hiff.mp h1)
  have hf_inj : Function.Injective f := fun r₁ r₂ heq => by
    by_contra hne
    obtain ⟨z, hz⟩ := hdist r₁ r₂ hne
    rw [heq] at hz
    exact hz Iff.rfl
  have hpair : (Set.range f).Pairwise fun x y =>
      ∃ z, ¬ (x ++ z ∈ modLang k n ↔ y ++ z ∈ modLang k n) := by
    rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩ hne
    exact hdist r₁ r₂ fun h => hne (congrArg f h)
  have hge := stateComplexity_ge_of_pairwise_distinguishable hreg hpair
  rw [Nat.card_range_of_injective hf_inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hge
  exact ⟨hreg, le_antisymm hle hge⟩

/-- Exact worst-case state complexity theorem for every `(∩, ♯)`-composition `C`:
`capSharpMaxSC C x = 1 + ∑_j ∏_{k ∈ β_j} x_k` is both an upper bound and attained for every
tuple of positive integers `n : Fin C.numVars → ℕ`. -/
theorem capSharpComp_preciseWorstCaseStateComplexity (C : CapSharpComp) :
    IsPreciseWorstCaseStateComplexity C.eval (capSharpMaxSC C) := by
  rw [isPreciseWorstCaseStateComplexity_iff]
  refine ⟨capSharpComp_isStateComplexityUpperBound C, fun n hn => ?_⟩
  let L : Fin C.numVars → Language (Fin C.numVars) := fun k => modLang k (n k)
  have hL_props : ∀ i, (L i).IsRegular ∧ stateComplexity (L i) = n i := fun i =>
    modLang_isRegular_and_sc i (hn i)
  refine ⟨Fin C.numVars, L, hL_props, ?_⟩
  have hup := (isStateComplexityUpperBound_iff.mp (capSharpComp_isStateComplexityUpperBound C))
    (Fin C.numVars) L (fun i => (hL_props i).1)
  obtain ⟨Q_up, _, M_up, hM_up_acc, hM_up_card⟩ := hup
  have hCL_reg : (C.eval L).IsRegular := ⟨Q_up, inferInstance, M_up, hM_up_acc⟩
  have hle : stateComplexity (C.eval L) ≤ capSharpMaxSC C n := by
    have h1 := stateComplexity_le_of_dfa hM_up_acc
    have hsc : (fun i => stateComplexity (L i)) = n := funext fun i => (hL_props i).2
    rw [hsc] at hM_up_card
    exact h1.trans hM_up_card
  -- Construct `capSharpMaxSC C n` pairwise Nerode-distinguishable words indexed by
  -- `Idx := CapSharpState C (fun i => Fin (n i))`.
  let Idx := CapSharpState C (fun i => Fin (n i))
  let blockBase (j : Fin C.terms.length) (r : FactorState C (fun i => Fin (n i)) j) :
      List (Fin C.numVars) :=
    (List.finRange (C.terms[j.1]'j.2).length).flatMap fun p =>
      List.replicate (r p).1
        ⟨(C.terms[j.1]'j.2)[p.1]'p.2,
          C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩
  let compBase (j : Fin C.terms.length) (r : FactorState C (fun i => Fin (n i)) j) :
      List (Fin C.numVars) :=
    (List.finRange (C.terms[j.1]'j.2).length).flatMap fun p =>
      let k : Fin C.numVars := ⟨(C.terms[j.1]'j.2)[p.1]'p.2,
        C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩
      List.replicate (n k - (r p).1) k
  have hcount_flat : ∀ (j : Fin C.terms.length) (g : Fin (C.terms[j.1]'j.2).length → ℕ)
      (p₀ : Fin (C.terms[j.1]'j.2).length),
      ((List.finRange (C.terms[j.1]'j.2).length).flatMap fun p =>
        List.replicate (g p)
          (⟨(C.terms[j.1]'j.2)[p.1]'p.2,
            C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩ : Fin C.numVars)).count
        ⟨(C.terms[j.1]'j.2)[p₀.1]'p₀.2,
          C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p₀.2)⟩ = g p₀ := by
    intro j g p₀
    have hnd : (C.terms[j.1]'j.2).Nodup := C.terms_nodup _ (List.getElem_mem j.2)
    let k₀ : Fin C.numVars := ⟨(C.terms[j.1]'j.2)[p₀.1]'p₀.2,
      C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p₀.2)⟩
    have hsum : ∀ (l : List (Fin (C.terms[j.1]'j.2).length)),
        (l.flatMap fun p =>
          List.replicate (g p)
            (⟨(C.terms[j.1]'j.2)[p.1]'p.2,
              C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩ : Fin C.numVars)).count
          k₀ =
        (l.map fun p => if p = p₀ then g p else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p l ih =>
        simp only [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
        congr 1
        by_cases hp : p = p₀
        · subst hp; simp [k₀]
        · have hne : (⟨(C.terms[j.1]'j.2)[p.1]'p.2,
              C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem p.2)⟩ : Fin C.numVars) ≠
              k₀ := by
            intro heq
            have hval : (C.terms[j.1]'j.2)[p.1]'p.2 = (C.terms[j.1]'j.2)[p₀.1]'p₀.2 :=
              congrArg Fin.val heq
            exact hp ((List.nodup_iff_injective_getElem.mp hnd) hval)
          simp [hp, List.count_replicate, hne]
    rw [hsum]
    have hfin : ((List.finRange (C.terms[j.1]'j.2).length).map
        fun p => if p = p₀ then g p else 0).sum =
        ∑ p : Fin (C.terms[j.1]'j.2).length, if p = p₀ then g p else 0 :=
      (Fin.sum_univ_def _).symm
    rw [hfin, Finset.sum_ite_eq' Finset.univ p₀]
    simp
  -- Helper: join `j` empty words, one block `u`, and `C.terms.length - 1 - j` empty words.
  have hword_join : ∀ (j : Fin C.terms.length) (u : List (Fin C.numVars)),
      List.replicate j.1 (none : Option (Fin C.numVars)) ++ u.map some ++
        List.replicate (C.terms.length - 1 - j.1) none =
      joinMarked
        (List.replicate j.1 [] ++ [u] ++ List.replicate (C.terms.length - 1 - j.1) []) := by
    have hpre : ∀ (a : ℕ) (rest : List (List (Fin C.numVars))), rest ≠ [] →
        joinMarked (List.replicate a [] ++ rest) = List.replicate a none ++ joinMarked rest := by
      intro a
      induction a with
      | zero => intro rest _; simp
      | succ a ih =>
        intro rest hrest
        rw [List.replicate_succ, List.cons_append]
        have hne : List.replicate a [] ++ rest ≠ [] := by
          cases a with
          | zero => simpa using hrest
          | succ a' => simp
        obtain ⟨v, vs, hcons⟩ := List.exists_cons_of_ne_nil hne
        rw [hcons, joinMarked, List.map_nil, List.nil_append, ← hcons, ih rest hrest]
        simp [List.replicate_succ]
    have hsuf : ∀ (u : List (Fin C.numVars)) (b : ℕ),
        joinMarked (u :: List.replicate b []) = u.map some ++ List.replicate b none := by
      intro u b
      induction b generalizing u with
      | zero => simp [joinMarked]
      | succ b ih =>
        rw [List.replicate_succ, joinMarked, ih [], List.map_nil, List.nil_append,
          List.replicate_succ]
        simp
    intro j u
    symm
    rw [List.append_assoc, hpre j.1 ([u] ++ List.replicate (C.terms.length - 1 - j.1) []) (by simp),
      List.singleton_append, hsuf u (C.terms.length - 1 - j.1), ← List.append_assoc]
  -- Membership criterion for the single-nonempty-block word
  -- `rep j none ++ u.map some ++ rep (r-1-j) none`.
  have hmem_single : ∀ (j : Fin C.terms.length) (u : List (Fin C.numVars)),
      (List.replicate j.1 (none : Option (Fin C.numVars)) ++ u.map some ++
        List.replicate (C.terms.length - 1 - j.1) none ∈ C.eval L) ↔
      u ∈ evalInterTerm L (C.terms[j.1]'j.2) := by
    intro j u
    have hterms_ne : C.terms.map (evalInterTerm L) ≠ [] := by
      intro h
      have hlen : (C.terms.map (evalInterTerm L)).length = 0 := by rw [h]; rfl
      rw [List.length_map] at hlen
      have := C.two_le_terms; omega
    rw [CapSharpComp.eval_eq, mem_markedConcat_iff_joinMarked hterms_ne]
    rw [hword_join j u]
    let us₀ := List.replicate j.1 [] ++ [u] ++ List.replicate (C.terms.length - 1 - j.1) []
    have hus₀_len : us₀.length = C.terms.length := by simp [us₀]; omega
    have hus₀_ne : us₀ ≠ [] := by
      intro h
      have h0 : us₀.length = 0 := by rw [h]; rfl
      have := C.two_le_terms; omega
    have hjoin_inj : ∀ {us₁ us₂ : List (List (Fin C.numVars))}, us₁ ≠ [] → us₂ ≠ [] →
        joinMarked us₁ = joinMarked us₂ → us₁ = us₂ := by
      intro us₁
      induction us₁ with
      | nil => intro _ h; exact absurd rfl h
      | cons a l₁ ih =>
        intro us₂ _ h2 heq
        cases l₁ with
        | nil =>
          cases us₂ with
          | nil => exact absurd rfl h2
          | cons b l₂ =>
            cases l₂ with
            | nil =>
              simp only [joinMarked] at heq
              exact congrArg (fun x => [x])
                (List.map_injective_iff.mpr (Option.some_injective _) heq)
            | cons c l₂' =>
              exact absurd heq (map_some_ne_append_none a b _)
        | cons a' l₁' =>
          cases us₂ with
          | nil => exact absurd rfl h2
          | cons b l₂ =>
            cases l₂ with
            | nil => exact absurd heq.symm (map_some_ne_append_none b a _)
            | cons b' l₂' =>
              simp only [joinMarked] at heq
              obtain ⟨rfl, hrest⟩ := map_some_append_none_inj heq
              exact congrArg (a :: ·) (ih (by simp) (by simp) hrest)
    constructor
    · rintro ⟨us, hlen, hmem, heq⟩
      have hus_ne : us ≠ [] := by
        intro h
        have h0 : us.length = 0 := by rw [h]; rfl
        rw [List.length_map] at hlen
        have := C.two_le_terms; omega
      have hus_eq : us = us₀ := hjoin_inj hus_ne hus₀_ne heq.symm
      have hj_mem := hmem j.1 (by simp [j.2])
      simp only [List.getElem_map] at hj_mem
      have hget : us[j.1]'(by simp at hlen; omega) = u := by
        subst hus_eq
        simp [us₀, List.getElem_append_right]
      rwa [hget] at hj_mem
    · intro hu
      refine ⟨us₀, by simp [hus₀_len], fun i hi => ?_, rfl⟩
      simp only [List.getElem_map]
      by_cases hij : i = j.1
      · have hget : us₀[i]'(by simp at hi; omega) = u := by
          subst hij
          simp [us₀, List.getElem_append_right]
        rw [hget]
        subst hij
        exact hu
      · have hnil : us₀[i]'(by simp at hi; omega) = [] := by
          by_cases hlt : i < j.1
          · rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by simp; omega)]
            simp
          · have hgt : j.1 < i := by omega
            rw [List.getElem_append_right (by simp; omega)]
            simp
        rw [hnil, mem_evalInterTerm_iff]
        intro k _ hk
        change [].count (⟨k, hk⟩ : Fin C.numVars) % n ⟨k, hk⟩ = 0
        simp
  -- Define the distinguishing word map `W : Idx → List (Option (Fin C.numVars))`.
  let W : Idx → List (Option (Fin C.numVars))
    | none => List.replicate C.terms.length none
    | some ⟨j, r⟩ => List.replicate j.1 none ++ (blockBase j r).map some
  -- Define the completing suffix for `some ⟨j, r⟩`.
  let suff (j : Fin C.terms.length) (r : FactorState C (fun i => Fin (n i)) j) :
      List (Option (Fin C.numVars)) :=
    (compBase j r).map some ++ List.replicate (C.terms.length - 1 - j.1) none
  have hW_accept : ∀ (j : Fin C.terms.length) (r : FactorState C (fun i => Fin (n i)) j),
      W (some ⟨j, r⟩) ++ suff j r ∈ C.eval L := by
    intro j r
    have hcat : W (some ⟨j, r⟩) ++ suff j r =
        List.replicate j.1 none ++ (blockBase j r ++ compBase j r).map some ++
          List.replicate (C.terms.length - 1 - j.1) none := by
      simp [W, suff, List.map_append, List.append_assoc]
    rw [hcat, hmem_single j, mem_evalInterTerm_iff]
    intro k hk hk_lt
    obtain ⟨p, hp, rfl⟩ := List.mem_iff_getElem.mp hk
    change (blockBase j r ++ compBase j r).count _ % n _ = 0
    rw [List.count_append]
    have h1 := hcount_flat j (fun q => (r q).1) ⟨p, hp⟩
    have h2 := hcount_flat j (fun q => n ⟨(C.terms[j.1]'j.2)[q.1]'q.2,
      C.terms_lt _ (List.getElem_mem j.2) _ (List.getElem_mem q.2)⟩ - (r q).1) ⟨p, hp⟩
    dsimp only [blockBase, compBase]
    rw [h1, h2, Nat.add_sub_of_le (le_of_lt (r ⟨p, hp⟩).2), Nat.mod_self]
  have hdist : ∀ s₁ s₂ : Idx, s₁ ≠ s₂ →
      ∃ z : List (Option (Fin C.numVars)), ¬ (W s₁ ++ z ∈ C.eval L ↔ W s₂ ++ z ∈ C.eval L) := by
    have hterms_ne : C.terms.map (evalInterTerm L) ≠ [] := by
      intro h
      have hlen : (C.terms.map (evalInterTerm L)).length = 0 := by rw [h]; rfl
      rw [List.length_map] at hlen
      have := C.two_le_terms; omega
    have hnone_not : ∀ z, W none ++ z ∉ C.eval L := fun z hz => by
      have hc := countNone_of_mem_markedConcat hterms_ne (by rwa [CapSharpComp.eval_eq] at hz)
      simp only [W, List.countP_append, countNone_replicate_none, List.length_map] at hc
      have := C.two_le_terms; omega
    rintro (_ | ⟨j₁, r₁⟩) (_ | ⟨j₂, r₂⟩) hne
    · exact absurd rfl hne
    · exact ⟨suff j₂ r₂, fun h => hnone_not (suff j₂ r₂) (h.mpr (hW_accept j₂ r₂))⟩
    · exact ⟨suff j₁ r₁, fun h => hnone_not (suff j₁ r₁) (h.mp (hW_accept j₁ r₁))⟩
    · by_cases hj : j₁ = j₂
      · subst hj
        have hr_ne : r₁ ≠ r₂ := fun h => hne (by subst h; rfl)
        obtain ⟨p, hp_ne⟩ := Function.ne_iff.mp hr_ne
        refine ⟨suff j₁ r₁, fun hiff => ?_⟩
        have hmem2 : W (some ⟨j₁, r₂⟩) ++ suff j₁ r₁ ∈ C.eval L :=
          hiff.mp (hW_accept j₁ r₁)
        have hcat2 : W (some ⟨j₁, r₂⟩) ++ suff j₁ r₁ =
            List.replicate j₁.1 none ++ (blockBase j₁ r₂ ++ compBase j₁ r₁).map some ++
              List.replicate (C.terms.length - 1 - j₁.1) none := by
          simp [W, suff, List.map_append, List.append_assoc]
        rw [hcat2, hmem_single j₁, mem_evalInterTerm_iff] at hmem2
        let k : Fin C.numVars := ⟨(C.terms[j₁.1]'j₁.2)[p.1]'p.2,
          C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem p.2)⟩
        have hmod : (blockBase j₁ r₂ ++ compBase j₁ r₁).count k % n k = 0 :=
          hmem2 k.1 (List.getElem_mem p.2) k.2
        rw [List.count_append] at hmod
        have h1 := hcount_flat j₁ (fun q => (r₂ q).1) p
        have h2 := hcount_flat j₁ (fun q => n ⟨(C.terms[j₁.1]'j₁.2)[q.1]'q.2,
          C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem q.2)⟩ - (r₁ q).1) p
        dsimp only [blockBase, compBase] at hmod
        rw [h1, h2] at hmod
        dsimp only [k] at hmod ⊢
        have hval_ne : (r₁ p).1 ≠ (r₂ p).1 := fun h => hp_ne (Fin.ext h)
        rcases lt_or_gt_of_ne hval_ne with hlt | hgt
        · have hsub : (r₂ p).1 + (n ⟨(C.terms[j₁.1]'j₁.2)[p.1]'p.2,
              C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem p.2)⟩ - (r₁ p).1) =
              n ⟨(C.terms[j₁.1]'j₁.2)[p.1]'p.2,
                C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem p.2)⟩ +
              ((r₂ p).1 - (r₁ p).1) := by
            have := (r₁ p).2; omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by have := (r₂ p).2; omega)] at hmod
          omega
        · have hlt2 : (r₂ p).1 + (n ⟨(C.terms[j₁.1]'j₁.2)[p.1]'p.2,
              C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem p.2)⟩ - (r₁ p).1) <
              n ⟨(C.terms[j₁.1]'j₁.2)[p.1]'p.2,
                C.terms_lt _ (List.getElem_mem j₁.2) _ (List.getElem_mem p.2)⟩ := by
            have := (r₁ p).2; omega
          rw [Nat.mod_eq_of_lt hlt2] at hmod
          omega
      · refine ⟨suff j₁ r₁, fun hiff => ?_⟩
        have hmem2 : W (some ⟨j₂, r₂⟩) ++ suff j₁ r₁ ∈ C.eval L :=
          hiff.mp (hW_accept j₁ r₁)
        have hc := countNone_of_mem_markedConcat hterms_ne (by rwa [CapSharpComp.eval_eq] at hmem2)
        simp only [W, suff, List.countP_append, countNone_replicate_none, countNone_map_some,
          List.length_map] at hc
        have hval_ne : j₁.1 ≠ j₂.1 := fun h => hj (Fin.ext h)
        have := j₁.2; have := j₂.2; omega
  have hW_inj : Function.Injective W := fun s₁ s₂ heq => by
    by_contra hne
    obtain ⟨z, hz⟩ := hdist s₁ s₂ hne
    rw [heq] at hz
    exact hz Iff.rfl
  have hpair : (Set.range W).Pairwise fun x y =>
      ∃ z, ¬ (x ++ z ∈ C.eval L ↔ y ++ z ∈ C.eval L) := by
    rintro _ ⟨s₁, rfl⟩ _ ⟨s₂, rfl⟩ hne
    exact hdist s₁ s₂ fun h => hne (congrArg W h)
  have hge := stateComplexity_ge_of_pairwise_distinguishable hCL_reg hpair
  rw [Nat.card_range_of_injective hW_inj, Nat.card_eq_fintype_card] at hge
  have hcard_idx : Fintype.card Idx = capSharpMaxSC C n := by
    have h2 := card_capSharpState C (fun i => Fin (n i))
    have hfin : (fun i => Fintype.card (Fin (n i))) = n := funext fun i => Fintype.card_fin (n i)
    rw [hfin] at h2
    convert h2
  rw [hcard_idx] at hge
  exact le_antisymm hle hge

/-- Pointwise characterization of state complexity upper bounds for a `(∩, ♯)`-composition `C`:
`g` is a state complexity upper bound of `C.eval` iff `capSharpMaxSC C n ≤ g n` for all
positive-integer tuples `n`. -/
theorem isStateComplexityUpperBound_capSharpComp_iff (C : CapSharpComp)
    (g : (Fin C.numVars → ℕ) → ℕ) :
    IsStateComplexityUpperBound C.eval g ↔
      ∀ n : Fin C.numVars → ℕ, (∀ i, 1 ≤ n i) → capSharpMaxSC C n ≤ g n := by
  obtain ⟨hup, hsharp⟩ :=
    isPreciseWorstCaseStateComplexity_iff.mp (capSharpComp_preciseWorstCaseStateComplexity C)
  rw [isStateComplexityUpperBound_iff] at hup ⊢
  constructor
  · intro hg n hn
    obtain ⟨α, L, hL, hsc⟩ := hsharp n hn
    obtain ⟨Q, _, M, hM_acc, hM_card⟩ := hg α L (fun i => (hL i).1)
    have h1 := stateComplexity_le_of_dfa hM_acc
    have hsc_eq : (fun i => stateComplexity (L i)) = n := funext fun i => (hL i).2
    rw [hsc] at h1
    rw [hsc_eq] at hM_card
    exact h1.trans hM_card
  · intro hdom α L hreg
    obtain ⟨Q, _, M, hM_acc, hM_card⟩ := hup α L hreg
    refine ⟨Q, inferInstance, M, hM_acc, hM_card.trans (hdom _ fun i => ?_)⟩
    exact stateComplexity_pos (hreg i)

end LowerBoundCounter

/-! ## 4. Theorem 4: Undecidability of State Complexity Upper Bounds -/

section Theorem4

/-- Input structure for Theorem 4: pairs `(index, poly)` where `poly` is a
positive-integer-coefficient polynomial over the same number of variables as `C index`. -/
@[ext]
structure MatchedPolyInput (C : ℕ → CapSharpComp) : Type where
  /-- Index `i` selecting the `(∩, ♯)`-composition `C i`. -/
  index : ℕ
  /-- Positive-integer-coefficient polynomial `P` being tested as an upper bound. -/
  poly : PosIntPoly
  /-- Variable-count compatibility `P.numVars = (C i).numVars`. -/
  numVars_eq : poly.numVars = (C index).numVars

private def matchedPolyInputEquiv (C : ℕ → CapSharpComp) :
    MatchedPolyInput C ≃ {q : ℕ × PosIntPoly // q.2.numVars = (C q.1).numVars} where
  toFun p := ⟨(p.index, p.poly), p.numVars_eq⟩
  invFun q := ⟨q.1.1, q.1.2, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Primcodable` instance on `MatchedPolyInput C` whenever `C` is primitive recursive. -/
@[instance_reducible]
def primcodableMatchedPolyInput {C : ℕ → CapSharpComp} (hC : Primrec C) :
    Primcodable (MatchedPolyInput C) :=
  let _ : Primcodable {q : ℕ × PosIntPoly // q.2.numVars = (C q.1).numVars} :=
    Primcodable.subtype
      (Primrec.eq.comp (primrec_posIntPoly_numVars.comp Primrec.snd)
        (primrec_capSharpComp_numVars.comp (hC.comp Primrec.fst)))
  Primcodable.ofEquiv _ (matchedPolyInputEquiv C)

private theorem primrec_matchedPolyInput_mk {C : ℕ → CapSharpComp} (hC : Primrec C)
    {α : Type} [Primcodable α] {f : α → MatchedPolyInput C}
    (hf : Primrec fun a => ((f a).index, (f a).poly)) :
    @Primrec α (MatchedPolyInput C) _ (primcodableMatchedPolyInput hC) f := by
  let _ : Primcodable {q : ℕ × PosIntPoly // q.2.numVars = (C q.1).numVars} :=
    Primcodable.subtype
      (Primrec.eq.comp (primrec_posIntPoly_numVars.comp Primrec.snd)
        (primrec_capSharpComp_numVars.comp (hC.comp Primrec.fst)))
  let _ := primcodableMatchedPolyInput hC
  have hsub : Primrec fun a => matchedPolyInputEquiv C (f a) := Primrec.subtype_mk hf
  exact (Primrec.of_equiv_symm (e := matchedPolyInputEquiv C)).comp hsub

/-- Primitive recursive decoding `ℕ → Nat.Partrec.Code` with left inverse `Encodable.encode`. -/
private def decodeCode (i : ℕ) : Nat.Partrec.Code :=
  (Encodable.decode (α := Nat.Partrec.Code) i).getD Nat.Partrec.Code.zero

private theorem primrec_decodeCode : Primrec decodeCode :=
  (Primrec.option_casesOn (Primrec.decode (α := Nat.Partrec.Code))
    (Primrec.const Nat.Partrec.Code.zero) Primrec₂.right).of_eq fun i => by
    dsimp only [decodeCode]
    cases Encodable.decode (α := Nat.Partrec.Code) i <;> rfl

/-- The effectively constructible sequence `C_i` of `(∩, ♯)`-compositions witnessing Theorem 4. -/
noncomputable def salomaaSeq (i : ℕ) : CapSharpComp :=
  codeToCapSharp (decodeCode i)

theorem primrec_salomaaSeq : Primrec salomaaSeq :=
  primrec_codeToCapSharp.comp primrec_decodeCode

/-- **Theorem 4 (Salomaa, Salomaa, Yu 2013; `arXiv:2301.03708`, Theorem 4)**:
There exists an effectively constructible (`Primrec`) sequence `C_i` of `(∩, ♯)`-compositions
such that, given `i ∈ ℕ` and a polynomial `P` with positive integer coefficients over the same
number of variables as `C_i`, it is undecidable whether `P` is a state complexity upper bound for
`C_i` (in the sense of Definition 1, `IsStateComplexityUpperBound`). -/
theorem salomaa_undecidable_state_complexity_upper_bound :
    ∃ (C : ℕ → CapSharpComp) (hC : Primrec C),
      ¬ @ComputablePred (MatchedPolyInput C) (primcodableMatchedPolyInput hC)
          fun p : MatchedPolyInput C =>
            IsStateComplexityUpperBound (C p.index).eval (p.poly.evalCast p.numVars_eq) := by
  refine ⟨salomaaSeq, primrec_salomaaSeq, ?_⟩
  let _ : Primcodable (MatchedPolyInput salomaaSeq) :=
    primcodableMatchedPolyInput primrec_salomaaSeq
  intro hcomp
  let f : Nat.Partrec.Code → MatchedPolyInput salomaaSeq := fun c =>
    ⟨Encodable.encode c, codeToPosIntPoly c, by
      simp [salomaaSeq, decodeCode, codeToPosIntPoly_numVars]⟩
  have hf_prim : Primrec f :=
    primrec_matchedPolyInput_mk primrec_salomaaSeq
      (Primrec.pair Primrec.encode primrec_codeToPosIntPoly)
  have hcomp_not_dom : ComputablePred fun c : Nat.Partrec.Code => ¬ (c.eval 0).Dom := by
    obtain ⟨dec, hdec_comp, hdec_eq⟩ := ComputablePred.computable_iff.mp hcomp
    have hcomp_f : ComputablePred fun c : Nat.Partrec.Code =>
        IsStateComplexityUpperBound (salomaaSeq (f c).index).eval
          ((f c).poly.evalCast (f c).numVars_eq) :=
      ComputablePred.computable_iff.mpr ⟨dec ∘ f, hdec_comp.comp hf_prim.to_comp,
        funext fun c => congrFun hdec_eq (f c)⟩
    refine hcomp_f.of_eq fun c => ?_
    change IsStateComplexityUpperBound (salomaaSeq (Encodable.encode c)).eval
      ((codeToPosIntPoly c).evalCast _) ↔ ¬ (c.eval 0).Dom
    have hdec : decodeCode (Encodable.encode c) = c := by simp [decodeCode]
    have hC_eq : salomaaSeq (Encodable.encode c) = codeToCapSharp c := by
      simp [salomaaSeq, hdec]
    rw [isStateComplexityUpperBound_capSharpComp_iff]
    have hcast : ∀ {C₁ C₂ : CapSharpComp} (_ : C₁ = C₂) {P : PosIntPoly}
        (h₁ : P.numVars = C₁.numVars) (h₂ : P.numVars = C₂.numVars),
        (∀ x : Fin C₁.numVars → ℕ, (∀ i, 1 ≤ x i) → capSharpMaxSC C₁ x ≤ P.evalCast h₁ x) ↔
        (∀ x : Fin C₂.numVars → ℕ, (∀ i, 1 ≤ x i) → capSharpMaxSC C₂ x ≤ P.evalCast h₂ x) := by
      rintro C₁ _ rfl P h₁ h₂; rfl
    exact (hcast hC_eq _ (codeToPosIntPoly_numVars c)).trans (codeToCapSharp_le_iff_not_dom c)
  have hcomp_dom : ComputablePred fun c : Nat.Partrec.Code => (c.eval 0).Dom :=
    hcomp_not_dom.not.of_eq fun c => not_not
  exact ComputablePred.halting_problem 0 hcomp_dom

/-- Joint non-vacuity witness for Theorem 4: the effectively constructible sequence `salomaaSeq`
admits both a valid positive-integer upper-bound polynomial and a positive-integer polynomial that
fails to be an upper bound. -/
theorem salomaa_undecidable_state_complexity_upper_bound_nonvacuous :
    (∃ p : MatchedPolyInput salomaaSeq,
      IsStateComplexityUpperBound (salomaaSeq p.index).eval (p.poly.evalCast p.numVars_eq)) ∧
    (∃ p : MatchedPolyInput salomaaSeq,
      ¬ IsStateComplexityUpperBound (salomaaSeq p.index).eval (p.poly.evalCast p.numVars_eq)) := by
  set C0 := salomaaSeq 0
  let M := C0.numVars
  -- Positive witness: polynomial literally equal to `1 + ∑_{t ∈ C0.terms} ∏_{k ∈ t} x_k`.
  let termMono (t : List ℕ) : ℕ × List ℕ :=
    (1, (List.range M).map fun i => if i ∈ t then 1 else 0)
  let P_yes : PosIntPoly :=
    { numVars := M
      monomials := (1, List.replicate M 0) :: C0.terms.map termMono
      monomials_nonempty := by simp
      coeff_pos := fun m hm => by
        simp only [List.mem_cons, List.mem_map] at hm
        rcases hm with rfl | ⟨_, _, rfl⟩ <;> exact le_rfl
      exps_len := fun m hm => by
        simp only [List.mem_cons, List.mem_map] at hm
        rcases hm with rfl | ⟨_, _, rfl⟩
        · exact List.length_replicate
        · simp [termMono] }
  have hP_yes_eq : ∀ x : Fin M → ℕ, P_yes.evalCast rfl x = capSharpMaxSC C0 x := by
    intro x
    rw [PosIntPoly.evalCast_eq, PosIntPoly.eval_eq, capSharpMaxSC_eq]
    simp only [P_yes, List.map_cons, List.sum_cons, List.map_map]
    congr 1
    · rw [evalMonomial_eq]
      simp [List.getD_eq_getElem?_getD]
    · congr 1
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply, evalMonomial_eq, termMono, one_mul]
      have hnd : t.Nodup := C0.terms_nodup t ht
      have hlt : ∀ k ∈ t, k < M := C0.terms_lt t ht
      have hget : ∀ i : Fin M,
          ((List.range M).map fun j => if j ∈ t then 1 else 0).getD i.1 0 =
          if i.1 ∈ t then 1 else 0 := fun i => by
        simp [List.getD_eq_getElem?_getD, i.2]
      simp_rw [hget]
      have hprod_fin : ∏ i : Fin M, x i ^ (if i.1 ∈ t then 1 else 0) =
          ∏ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.1 ∈ t), x i := by
        rw [Finset.prod_filter]
        refine Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      rw [hprod_fin]
      have hlist_prod : ∀ (l : List ℕ), l.Nodup → (∀ k ∈ l, k < M) →
          (l.map fun k => if hk : k < M then x ⟨k, hk⟩ else 1).prod =
          ∏ i ∈ (Finset.univ : Finset (Fin M)).filter (fun i => i.1 ∈ l), x i := by
        intro l
        induction l with
        | nil => intro _ _; simp
        | cons k l ih =>
          intro hnd_l hlt_l
          rw [List.nodup_cons] at hnd_l
          have hkM : k < M := hlt_l k (by simp)
          simp only [List.map_cons, List.prod_cons, hkM, ↓reduceDIte]
          rw [ih hnd_l.2 (fun a ha => hlt_l a (List.mem_cons_of_mem _ ha))]
          have hfilt : (Finset.univ : Finset (Fin M)).filter (fun i => i.1 ∈ k :: l) =
              insert ⟨k, hkM⟩ ((Finset.univ : Finset (Fin M)).filter (fun i => i.1 ∈ l)) := by
            ext i; simp [Fin.ext_iff]
          have hnotmem : (⟨k, hkM⟩ : Fin M) ∉
              (Finset.univ : Finset (Fin M)).filter (fun i => i.1 ∈ l) := by
            simp [hnd_l.1]
          rw [hfilt, Finset.prod_insert hnotmem]
      exact (hlist_prod t hnd hlt).symm
  -- Negative witness: constant polynomial `1`, strictly smaller than
  -- `capSharpMaxSC C0 (fun _ => 1) ≥ 3`.
  let P_no : PosIntPoly :=
    { numVars := M
      monomials := [(1, List.replicate M 0)]
      monomials_nonempty := by simp
      coeff_pos := fun m hm => by simp only [List.mem_singleton] at hm; subst hm; exact le_rfl
      exps_len := fun m hm => by
        simp only [List.mem_singleton] at hm; subst hm; exact List.length_replicate }
  constructor
  · refine ⟨⟨0, P_yes, rfl⟩, ?_⟩
    rw [isStateComplexityUpperBound_capSharpComp_iff]
    intro n _
    rw [hP_yes_eq n]
  · refine ⟨⟨0, P_no, rfl⟩, ?_⟩
    rw [isStateComplexityUpperBound_capSharpComp_iff]
    intro hdom
    have h1 := hdom (fun _ => 1) (fun _ => le_rfl)
    have hPno : P_no.evalCast rfl (fun _ => 1) = 1 := by
      rw [PosIntPoly.evalCast_eq, PosIntPoly.eval_eq]
      simp [P_no, evalMonomial_eq, List.getD_eq_getElem?_getD]
    have hcap : capSharpMaxSC C0 (fun _ => 1) = 1 + C0.terms.length := by
      rw [capSharpMaxSC_eq]
      have hones : C0.terms.map (fun t =>
          (t.map fun k => if hk : k < C0.numVars then (1 : ℕ) else 1).prod) =
          List.replicate C0.terms.length 1 := by
        apply List.ext_getElem (by simp)
        intro i hi _
        simp only [List.getElem_map, List.getElem_replicate]
        have hall : ∀ (l : List ℕ),
            (l.map fun k => if _ : k < C0.numVars then (1 : ℕ) else 1).prod = 1 := by
          intro l; induction l with
          | nil => rfl
          | cons _ _ _ => simp
        exact hall _
      rw [hones, List.sum_replicate, smul_eq_mul, mul_one]
    have h2 := C0.two_le_terms
    dsimp only at h1
    rw [hPno, hcap] at h1
    omega

end Theorem4

end Papers.arxiv_2301_03708
