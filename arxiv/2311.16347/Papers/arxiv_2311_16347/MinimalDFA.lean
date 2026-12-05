module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadJavad Vaez, Marjan Kaedi, Mahdi
   Kalbasi, "Random generation of group elements using combinatorial group theory and automata
   theory, along with a hardware example", arXiv:2311.16347 (v1),
   https://arxiv.org/abs/2311.16347v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.MyhillNerode
public import PaperLib.Computability.Automata.Probabilistic
public import Mathlib.Computability.EpsilonNFA
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2311_16347.WordGroup

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Minimal DFA of the Symmetric Group and Myhill–Nerode Minimality

This module formalizes the minimal deterministic finite automaton construction for the symmetric
group `S_n` over all transpositions, its inductive equivalence with the auxiliary `ε`-NFA, the
bijection between accepted words and permutations in `Equiv.Perm (Fin n)`, and Myhill–Nerode
state-count minimality under standard Lean axioms:

1. **Standard minimal DFA `symmMinimalDFA`**: states `Fin (n + 1)` (0-indexed `{q_0, ..., q_n}`
   with start state `0`, accepting states `{q | q.val < n}`, absorbing trap state `Fin.last n`,
   and transitions moving `q` on `e = (j, k)` with `j < k` to `max j k = k` when `q < k` and to
   `Fin.last n` when `k ≤ q`), state/accepting cardinalities, edge multiplicities between states,
   and pairwise/chain characterization of `symmCanonicalLanguage n`.
2. **Inductive `ε`-NFA and bijection `L_n ↔ S_n`**: lifting transpositions and permutations from
   `Fin n` to `Fin (n + 1)`, equivalence of `symmCanonicalLanguage (n + 1)` with the `ε`-NFA
   adding hub state `q'` and final state `q_{n+1}`, disjointness and cardinality of the right
   coset partition `S_n ⊔ ⨆ i, S_n · (i, n)`, existence and uniqueness of canonical words for
   every permutation in `Equiv.Perm (Fin n)` (`1 ≤ n`), and cardinality `n!`.
3. **Reachability, distinguishability, and Myhill–Nerode minimality**: reachability of all `n + 1`
   states for `2 ≤ n`, pairwise state distinguishability by empty and single-transposition words,
   isomorphism via `DFA.reindex` with the canonical Nerode quotient automaton, state-count bound
   `n + 1 ≤ Fintype.card Q` for every recognizing finite `DFA`, and explicit `S_2` and `S_3`
   word enumerations.

## Main declarations

* `Papers.arxiv_2311_16347.symmMinimalDFA`, `Papers.arxiv_2311_16347.symmCanonicalLanguage`:
  the minimal `DFA` for `S_n` over `TranspIndex n` and its accepted language `L_n`.
* `Papers.arxiv_2311_16347.mem_symmCanonicalLanguage_iff`,
  `Papers.arxiv_2311_16347.mem_symmCanonicalLanguage_iff_isChain`: characterization of `L_n`
  (`1 ≤ n`) as words with strictly increasing second transposition coordinates.
* `Papers.arxiv_2311_16347.symmInductiveεNFA`, `Papers.arxiv_2311_16347.symmInductiveεNFA_def`,
  `Papers.arxiv_2311_16347.symmInductiveεNFA_accepts_eq`: the inductive `ε`-NFA with hub state
  and its language equivalence with `symmCanonicalLanguage (n + 1)`.
* `Papers.arxiv_2311_16347.exists_mem_symmCanonicalLanguage_wordEval_eq`,
  `Papers.arxiv_2311_16347.wordEval_posWord_injOn_symmCanonicalLanguage`,
  `Papers.arxiv_2311_16347.symmCanonicalWordEquivPerm`,
  `Papers.arxiv_2311_16347.card_symmCanonicalWord`: existence, uniqueness, and bijection
  between `symmCanonicalLanguage n` and `Equiv.Perm (Fin n)` of cardinality `n!`.
* `Papers.arxiv_2311_16347.symmMinimalDFA_isReachable`,
  `Papers.arxiv_2311_16347.symmMinimalDFA_distinguishable`,
  `Papers.arxiv_2311_16347.reindex_symmMinimalDFANerodeEquiv`,
  `Papers.arxiv_2311_16347.card_nerodeQuotient_symmCanonicalLanguage`,
  `Papers.arxiv_2311_16347.symmMinimalDFA_minimal_card`: reachability, pairwise
  distinguishability, Nerode quotient isomorphism, and Myhill–Nerode state-count minimality.
* `Papers.arxiv_2311_16347.mem_symmCanonicalLanguage_two_iff`,
  `Papers.arxiv_2311_16347.mem_symmCanonicalLanguage_three_iff`: concrete `S_2` and `S_3`
  automata and canonical word lists.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 3.1, Theorem `minimal_DFA` statement (`lines 711-730`): `max_transpIndex_eq_snd`,
    `max_transpIndex_val_eq_snd`, `symmMinimalDFA`, `symmMinimalDFA_def`,
    `symmMinimalDFA_step_eq_max`, `symmMinimalDFA_state_card`, `symmMinimalDFA_accept_card`,
    `symmMinimalDFA_step_last`, `symmMinimalDFA_transition_card_of_lt`,
    `symmMinimalDFA_transition_card_of_le`, `symmCanonicalLanguage`, `symmCanonicalLanguage_def`,
    `mem_symmCanonicalLanguage_iff`, `mem_symmCanonicalLanguage_iff_isChain`.
  - Figures 3 and 4 (`lines 739-763`): `symmMinimalDFA_three_steps`, `s3CanonicalWords`,
    `mem_symmCanonicalLanguage_three_iff`, `s3CanonicalWords_nodup`, `s2CanonicalWords`,
    `mem_symmCanonicalLanguage_two_iff`, `s2CanonicalWords_nodup`.
  - Proof of Theorem `minimal_DFA`, Parts 1 & 2 and Figure 5 (`lines 765-790`):
    `liftTranspIndex`, `liftTranspIndex_def`, `lastTranspIndex`, `lastTranspIndex_def`,
    `symmInductiveεNFA`, `symmInductiveεNFA_def`, `symmInductiveεNFA_accepts_eq`,
    `mem_symmCanonicalLanguage_succ_iff`, `liftPermHom`, `liftPermHom_def`, `symmSubgroupSet`,
    `symmSubgroupSet_def`, `symmRightCoset`, `symmRightCoset_def`,
    `disjoint_symmSubgroupSet_symmRightCoset`, `pairwise_disjoint_symmRightCoset`,
    `symmSubgroupEquivRightCoset`, `exists_mem_symmCanonicalLanguage_wordEval_eq`,
    `wordEval_posWord_injOn_symmCanonicalLanguage`, `symmCanonicalWordEquivPerm`,
    `card_symmCanonicalWord`.
  - Proof of Theorem `minimal_DFA`, Part 3 (`lines 792-797`): `symmMinimalDFA_reachingWord`,
    `symmMinimalDFA_isReachable`, `symmMinimalDFA_sep_final_last`,
    `symmMinimalDFA_sep_accepting_lt`, `symmMinimalDFA_distinguishable`,
    `reindex_symmMinimalDFANerodeEquiv`, `card_nerodeQuotient_symmCanonicalLanguage`,
    `symmMinimalDFA_minimal_card`.

## Formalization Notes

None; the paper uses 1-indexed states `{q_1, ..., q_{n+1}}` and `{1, ..., n}` with implicit
nonemptiness (`1 ≤ n`, and Footnote 2 notes `n > 1` so the transposition alphabet is nonempty),
which translate to `0`-indexed `Fin (n + 1)` and `Fin n` with `1 ≤ n` for `L_n ≃ S_n` and `2 ≤ n`
for reachability of all `n + 1` states (including the trap state).
-/

public section

namespace Papers.arxiv_2311_16347

private lemma fin_eq_last_of_not_lt {n : ℕ} {q : Fin (n + 1)} (hq : ¬ q.val < n) :
    q = Fin.last n :=
  Fin.ext (by have := q.isLt; simp only [Fin.val_last]; omega)

section MinimalDFADefinition

/-- For any transposition index `e = (j, k)` with `j < k`, `max j k` equals `k`. -/
theorem max_transpIndex_eq_snd {n : ℕ} (e : TranspIndex n) : max e.1.1 e.1.2 = e.1.2 :=
  max_eq_right (le_of_lt e.2)

/-- Natural-number coordinate version of `max_transpIndex_eq_snd`: `max j k = k`. -/
theorem max_transpIndex_val_eq_snd {n : ℕ} (e : TranspIndex n) :
    max e.1.1.val e.1.2.val = e.1.2.val :=
  max_eq_right (Nat.le_of_lt e.2)

/-- The standard minimal deterministic finite automaton for `S_n` over `TranspIndex n`, with
state space `Fin (n + 1)` (`0` initial, `{q | q.val < n}` accepting, `Fin.last n` trap state). -/
def symmMinimalDFA (n : ℕ) : DFA (TranspIndex n) (Fin (n + 1)) where
  step q e :=
    if q.val < e.1.2.val then ⟨e.1.2.val, Nat.lt_succ_of_lt e.1.2.isLt⟩ else Fin.last n
  start := 0
  accept := {q : Fin (n + 1) | q.val < n}

/-- Definitional unfolding of `symmMinimalDFA`. -/
theorem symmMinimalDFA_def (n : ℕ) :
    symmMinimalDFA n =
      { step := fun q e ↦
          if q.val < e.1.2.val then ⟨e.1.2.val, Nat.lt_succ_of_lt e.1.2.isLt⟩ else Fin.last n
        start := 0
        accept := {q : Fin (n + 1) | q.val < n} } := by rfl

/-- The initial state of `symmMinimalDFA n` is `0`. -/
@[simp, grind =]
theorem symmMinimalDFA_start (n : ℕ) : (symmMinimalDFA n).start = 0 := by rfl

/-- Accepting set of `symmMinimalDFA n`. -/
theorem symmMinimalDFA_accept (n : ℕ) :
    (symmMinimalDFA n).accept = {q : Fin (n + 1) | q.val < n} := by rfl

/-- A state `q : Fin (n + 1)` is accepting in `symmMinimalDFA n` iff `q.val < n`. -/
@[simp, grind =]
theorem mem_symmMinimalDFA_accept_iff {n : ℕ} {q : Fin (n + 1)} :
    q ∈ (symmMinimalDFA n).accept ↔ q.val < n := by rfl

/-- A state `q : Fin (n + 1)` is accepting in `symmMinimalDFA n` iff `q ≠ Fin.last n`. -/
theorem mem_symmMinimalDFA_accept_iff_ne_last {n : ℕ} {q : Fin (n + 1)} :
    q ∈ (symmMinimalDFA n).accept ↔ q ≠ Fin.last n := by
  rw [mem_symmMinimalDFA_accept_iff, ne_eq, Fin.ext_iff, Fin.val_last]; have := q.isLt; omega

/-- Decidable membership in `(symmMinimalDFA n).accept`. -/
instance instDecidablePredMemSymmMinimalDFAAccept (n : ℕ) :
    DecidablePred (· ∈ (symmMinimalDFA n).accept) := fun q ↦
  decidable_of_iff (q.val < n) mem_symmMinimalDFA_accept_iff.symm

/-- Transition formula of `symmMinimalDFA n` in terms of `Fin.castSucc` and `Fin.last n`. -/
theorem symmMinimalDFA_step (n : ℕ) (q : Fin (n + 1)) (e : TranspIndex n) :
    (symmMinimalDFA n).step q e =
      if q.val < e.1.2.val then e.1.2.castSucc else Fin.last n := by rfl

/-- Transition formula of `symmMinimalDFA n` written with `max e.1.1 e.1.2`. -/
theorem symmMinimalDFA_step_eq_max (n : ℕ) (q : Fin (n + 1)) (e : TranspIndex n) :
    (symmMinimalDFA n).step q e =
      if q.val < e.1.2.val then (max e.1.1 e.1.2).castSucc else Fin.last n := by
  rw [max_transpIndex_eq_snd, symmMinimalDFA_step]

/-- When `q.val < e.1.2.val`, `symmMinimalDFA n` transitions from `q` on `e` to `e.1.2.castSucc`. -/
@[simp]
theorem symmMinimalDFA_step_of_lt {n : ℕ} {q : Fin (n + 1)} {e : TranspIndex n}
    (h : q.val < e.1.2.val) : (symmMinimalDFA n).step q e = e.1.2.castSucc := by
  rw [symmMinimalDFA_step, ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]

/-- When `e.1.2.val ≤ q.val`, `symmMinimalDFA n` transitions from `q` on `e` to `Fin.last n`. -/
@[simp]
theorem symmMinimalDFA_step_of_le {n : ℕ} {q : Fin (n + 1)} {e : TranspIndex n}
    (h : e.1.2.val ≤ q.val) : (symmMinimalDFA n).step q e = Fin.last n := by
  rw [symmMinimalDFA_step, ite_eq_right_iff.mpr (fun h' ↦ absurd h' (not_lt.mpr h))]

/-- The trap state `Fin.last n` is absorbing under every symbol `e : TranspIndex n`. -/
@[grind =]
theorem symmMinimalDFA_step_last (n : ℕ) (e : TranspIndex n) :
    (symmMinimalDFA n).step (Fin.last n) e = Fin.last n :=
  symmMinimalDFA_step_of_le (Nat.le_of_lt e.1.2.isLt)

/-- Evaluating any word from the trap state `Fin.last n` stays in `Fin.last n`. -/
@[simp, grind =]
theorem symmMinimalDFA_evalFrom_last (n : ℕ) (w : List (TranspIndex n)) :
    (symmMinimalDFA n).evalFrom (Fin.last n) w = Fin.last n := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- No word is accepted by `symmMinimalDFA n` starting from the trap state `Fin.last n`. -/
@[simp, grind =]
theorem symmMinimalDFA_acceptsFrom_last (n : ℕ) :
    (symmMinimalDFA n).acceptsFrom (Fin.last n) = 0 := by ext w; simp [DFA.mem_acceptsFrom]

/-- `symmMinimalDFA n` has `n + 1` states. -/
theorem symmMinimalDFA_state_card (n : ℕ) : Fintype.card (Fin (n + 1)) = n + 1 :=
  Fintype.card_fin (n + 1)

/-- `symmMinimalDFA n` has `n` accepting states (all states except `Fin.last n`). -/
theorem symmMinimalDFA_accept_card (n : ℕ) :
    (Finset.univ.filter (fun q : Fin (n + 1) ↦ q ∈ (symmMinimalDFA n).accept)).card = n := by
  have hmap : Finset.univ.filter (fun q : Fin (n + 1) ↦ q ∈ (symmMinimalDFA n).accept) =
      Finset.univ.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_symmMinimalDFA_accept_iff,
      Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hq ↦ ⟨⟨q.val, hq⟩, rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hmap, Finset.card_map, Finset.card_fin]

/-- For accepting states `i, j : Fin n` with `i < j`, `symmMinimalDFA n` steps from `i.castSucc`
to `j.castSucc` on `e` iff `e.1.2 = j`. -/
theorem symmMinimalDFA_step_castSucc_eq_castSucc_iff {n : ℕ} {i j : Fin n} (hij : i < j)
    (e : TranspIndex n) : (symmMinimalDFA n).step i.castSucc e = j.castSucc ↔ e.1.2 = j := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases hlt : i.val < e.1.2.val
    · rw [symmMinimalDFA_step_of_lt hlt] at h; exact Fin.castSucc_injective n h
    · rw [symmMinimalDFA_step_of_le (not_lt.mp hlt)] at h
      exact absurd (congrArg Fin.val h) (ne_of_gt j.isLt)
  · rintro rfl; exact symmMinimalDFA_step_of_lt hij

/-- For `i, j : Fin n` with `i < j`, there are `j.val` transitions from `i.castSucc` to
`j.castSucc` in `symmMinimalDFA n` (corresponding to `(x, j)` with `0 ≤ x < j`). -/
theorem symmMinimalDFA_transition_card_of_lt {n : ℕ} {i j : Fin n} (hij : i < j) :
    (Finset.univ.filter
      (fun e : TranspIndex n ↦ (symmMinimalDFA n).step i.castSucc e = j.castSucc)).card =
      j.val := by
  let emb : Fin j.val ↪ TranspIndex n :=
    ⟨fun x ↦ ⟨(⟨x.val, lt_trans x.isLt j.isLt⟩, j), x.isLt⟩,
      fun _ _ h ↦ Fin.ext (congrArg (fun e : TranspIndex n ↦ e.1.1.val) h)⟩
  have hfilter : Finset.univ.filter
      (fun e : TranspIndex n ↦ (symmMinimalDFA n).step i.castSucc e = j.castSucc) =
      Finset.univ.map emb := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      symmMinimalDFA_step_castSucc_eq_castSucc_iff hij, Finset.mem_map]
    exact ⟨fun he ↦ ⟨⟨e.1.1.val, he ▸ e.2⟩, Subtype.ext (Prod.ext rfl he.symm)⟩,
      fun ⟨_, hx⟩ ↦ hx ▸ rfl⟩
  rw [hfilter, Finset.card_map, Finset.card_fin]

/-- For `i, j : Fin n` with `j ≤ i`, no transition goes from `i.castSucc` to `j.castSucc`. -/
theorem symmMinimalDFA_transition_filter_eq_empty_of_le {n : ℕ} {i j : Fin n} (hji : j ≤ i) :
    Finset.univ.filter
      (fun e : TranspIndex n ↦ (symmMinimalDFA n).step i.castSucc e = j.castSucc) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro e _ hstep
  by_cases hlt : i.val < e.1.2.val
  · rw [symmMinimalDFA_step_of_lt hlt] at hstep
    exact absurd (Fin.castSucc_injective n hstep ▸ hlt) (not_lt.mpr hji)
  · rw [symmMinimalDFA_step_of_le (not_lt.mp hlt)] at hstep
    exact absurd (congrArg Fin.val hstep) (ne_of_gt j.isLt)

/-- For `i, j : Fin n` with `j ≤ i`, the transition multiplicity from `i.castSucc` to `j.castSucc`
in `symmMinimalDFA n` is `0`. -/
theorem symmMinimalDFA_transition_card_of_le {n : ℕ} {i j : Fin n} (hji : j ≤ i) :
    (Finset.univ.filter
      (fun e : TranspIndex n ↦ (symmMinimalDFA n).step i.castSucc e = j.castSucc)).card = 0 := by
  rw [symmMinimalDFA_transition_filter_eq_empty_of_le hji, Finset.card_empty]

/-- The canonical transposition language `L_n` accepted by `symmMinimalDFA n`. -/
def symmCanonicalLanguage (n : ℕ) : Language (TranspIndex n) := (symmMinimalDFA n).accepts

/-- Definitional unfolding of `symmCanonicalLanguage`. -/
theorem symmCanonicalLanguage_def (n : ℕ) :
    symmCanonicalLanguage n = (symmMinimalDFA n).accepts := by rfl

/-- At `n = 0`, `symmCanonicalLanguage 0` is empty because `0 = Fin.last 0` is the trap state. -/
@[simp, grind =]
theorem symmCanonicalLanguage_zero : symmCanonicalLanguage 0 = 0 := by
  ext w; simp [symmCanonicalLanguage, DFA.mem_accepts]

/-- Characterization of words accepted by `symmMinimalDFA n` starting from `i.castSucc`. -/
theorem mem_symmMinimalDFA_acceptsFrom_castSucc_iff {n : ℕ} (i : Fin n)
    {w : List (TranspIndex n)} :
    w ∈ (symmMinimalDFA n).acceptsFrom i.castSucc ↔
      (∀ e ∈ w, i < e.1.2) ∧ w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) := by
  induction w generalizing i with
  | nil => simp [DFA.mem_acceptsFrom]
  | cons e w ih =>
    simp only [DFA.mem_acceptsFrom, DFA.evalFrom_cons, List.mem_cons, forall_eq_or_imp,
      List.pairwise_cons]
    by_cases hlt : i < e.1.2
    · have hlt_val : (i.castSucc).val < e.1.2.val := hlt
      rw [symmMinimalDFA_step_of_lt hlt_val, ← DFA.mem_acceptsFrom, ih e.1.2]
      exact ⟨fun ⟨hg, hp⟩ ↦ ⟨⟨hlt, fun e' he' ↦ lt_trans hlt (hg e' he')⟩, hg, hp⟩,
        fun ⟨_, hg, hp⟩ ↦ ⟨hg, hp⟩⟩
    · rw [symmMinimalDFA_step_of_le (not_lt.mp hlt), symmMinimalDFA_evalFrom_last]; simp [hlt]

/-- Unconditional characterization of `symmCanonicalLanguage n` for all `n : ℕ`. -/
theorem mem_symmCanonicalLanguage_iff_of_any {n : ℕ} {w : List (TranspIndex n)} :
    w ∈ symmCanonicalLanguage n ↔ 1 ≤ n ∧ w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) := by
  cases n with
  | zero => simp [symmCanonicalLanguage_zero]
  | succ m =>
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    rw [symmCanonicalLanguage_def, DFA.accepts, symmMinimalDFA_start, h0,
      mem_symmMinimalDFA_acceptsFrom_castSucc_iff]
    exact ⟨fun ⟨_, hp⟩ ↦ ⟨by omega, hp⟩, fun ⟨_, hp⟩ ↦ ⟨fun e _ ↦ Nat.zero_lt_of_lt e.2, hp⟩⟩

/-- For `1 ≤ n`, a word `w` belongs to `symmCanonicalLanguage n` iff its second transposition
coordinates are pairwise strictly increasing (`j_1 < j_2 < ... < j_t`). -/
theorem mem_symmCanonicalLanguage_iff {n : ℕ} (hn : 1 ≤ n) {w : List (TranspIndex n)} :
    w ∈ symmCanonicalLanguage n ↔ w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) :=
  mem_symmCanonicalLanguage_iff_of_any.trans (and_iff_right hn)

/-- Adjacency-chain characterization of `symmCanonicalLanguage n` (`1 ≤ n`) via `List.IsChain`. -/
theorem mem_symmCanonicalLanguage_iff_isChain {n : ℕ} (hn : 1 ≤ n) {w : List (TranspIndex n)} :
    w ∈ symmCanonicalLanguage n ↔ List.IsChain (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) w := by
  rw [mem_symmCanonicalLanguage_iff hn]
  induction w with
  | nil => simp
  | cons a w ih =>
    cases w with
    | nil => simp
    | cons b w' =>
      simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp, List.isChain_cons_cons, ← ih]
      exact ⟨fun ⟨⟨hab, _⟩, hp⟩ ↦ ⟨hab, hp⟩,
        fun ⟨hab, hp⟩ ↦ ⟨⟨hab, fun c hc ↦ lt_trans hab (hp.1 c hc)⟩, hp⟩⟩

/-- Every word in `symmCanonicalLanguage n` has length at most `n - 1`. -/
theorem length_le_of_mem_symmCanonicalLanguage {n : ℕ} {w : List (TranspIndex n)}
    (hw : w ∈ symmCanonicalLanguage n) : w.length ≤ n - 1 := by
  obtain ⟨_, hpair⟩ := mem_symmCanonicalLanguage_iff_of_any.mp hw
  have hnodup : (w.map fun e : TranspIndex n ↦ e.1.2.val).Nodup :=
    (List.Pairwise.map (fun e : TranspIndex n ↦ e.1.2.val) (fun _ _ h ↦ h) hpair).imp ne_of_lt
  have hsub : (w.map fun e : TranspIndex n ↦ e.1.2.val).toFinset ⊆ Finset.Ico 1 n := fun k hk ↦ by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hk)
    exact Finset.mem_Ico.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) e.2, e.1.2.isLt⟩
  have hcard := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnodup, List.length_map, Nat.card_Ico] at hcard

/-- Evaluating `u ++ [e] ∈ symmCanonicalLanguage n` lands at `e.1.2.castSucc`. -/
theorem symmMinimalDFA_eval_append_singleton_of_mem {n : ℕ} {u : List (TranspIndex n)}
    {e : TranspIndex n} (hmem : u ++ [e] ∈ symmCanonicalLanguage n) :
    (symmMinimalDFA n).eval (u ++ [e]) = e.1.2.castSucc := by
  obtain ⟨hn, hpair⟩ := mem_symmCanonicalLanguage_iff_of_any.mp hmem
  induction u using List.reverseRecOn generalizing e with
  | nil =>
    simp only [List.nil_append, DFA.eval_singleton, symmMinimalDFA_start]
    exact symmMinimalDFA_step_of_lt (Nat.zero_lt_of_lt e.2)
  | append_singleton u₀ e₀ ih =>
    obtain ⟨hp_u, _, hlt⟩ := List.pairwise_append.mp hpair
    rw [DFA.eval_append_singleton, ih ((mem_symmCanonicalLanguage_iff hn).mpr hp_u) hp_u,
      symmMinimalDFA_step_of_lt (hlt e₀ (by simp) e (List.mem_singleton_self e))]

end MinimalDFADefinition

section InductiveNFAAndBijection

/-- Embed a transposition index on `Fin n` into `TranspIndex (n + 1)` via `Fin.castSucc`. -/
def liftTranspIndex {n : ℕ} (e : TranspIndex n) : TranspIndex (n + 1) :=
  ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩

/-- Definitional unfolding of `liftTranspIndex`. -/
theorem liftTranspIndex_def {n : ℕ} (e : TranspIndex n) :
    liftTranspIndex e =
      ⟨(e.1.1.castSucc, e.1.2.castSucc), Fin.castSucc_lt_castSucc_iff.mpr e.2⟩ := by rfl

@[simp, grind =]
theorem liftTranspIndex_fst {n : ℕ} (e : TranspIndex n) :
    (liftTranspIndex e).1.1 = e.1.1.castSucc := by rfl

@[simp, grind =]
theorem liftTranspIndex_snd {n : ℕ} (e : TranspIndex n) :
    (liftTranspIndex e).1.2 = e.1.2.castSucc := by rfl

/-- `liftTranspIndex` is injective. -/
theorem liftTranspIndex_injective {n : ℕ} : Function.Injective (liftTranspIndex (n := n)) :=
  fun _ _ h ↦ Subtype.ext (Prod.ext
    (Fin.castSucc_injective n (congrArg (fun x : TranspIndex (n + 1) ↦ x.1.1) h))
    (Fin.castSucc_injective n (congrArg (fun x : TranspIndex (n + 1) ↦ x.1.2) h)))

/-- The transposition `(i.castSucc, Fin.last n)` in `TranspIndex (n + 1)`. -/
def lastTranspIndex {n : ℕ} (i : Fin n) : TranspIndex (n + 1) :=
  ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩

/-- Definitional unfolding of `lastTranspIndex`. -/
theorem lastTranspIndex_def {n : ℕ} (i : Fin n) :
    lastTranspIndex i = ⟨(i.castSucc, Fin.last n), Fin.castSucc_lt_last i⟩ := by rfl

@[simp, grind =]
theorem lastTranspIndex_fst {n : ℕ} (i : Fin n) : (lastTranspIndex i).1.1 = i.castSucc := by rfl

@[simp, grind =]
theorem lastTranspIndex_snd {n : ℕ} (i : Fin n) : (lastTranspIndex i).1.2 = Fin.last n := by rfl

/-- `lastTranspIndex` is injective. -/
theorem lastTranspIndex_injective {n : ℕ} : Function.Injective (lastTranspIndex (n := n)) :=
  fun _ _ h ↦ Fin.castSucc_injective n (congrArg (fun x : TranspIndex (n + 1) ↦ x.1.1) h)

/-- Dichotomy of `TranspIndex (n + 1)`: lifted from `TranspIndex n` or `lastTranspIndex i`. -/
theorem transpIndex_succ_eq_lift_or_last {n : ℕ} (e : TranspIndex (n + 1)) :
    (∃ e₀ : TranspIndex n, e = liftTranspIndex e₀) ∨ ∃ i : Fin n, e = lastTranspIndex i := by
  by_cases hlt : e.1.2.val < n
  · exact Or.inl ⟨⟨(⟨e.1.1.val, lt_trans e.2 hlt⟩, ⟨e.1.2.val, hlt⟩), e.2⟩,
      Subtype.ext (Prod.ext rfl rfl)⟩
  · have hlast : e.1.2 = Fin.last n := fin_eq_last_of_not_lt hlt
    have hi : e.1.1 < Fin.last n := hlast ▸ e.2
    exact Or.inr ⟨⟨e.1.1.val, hi⟩, Subtype.ext (Prod.ext rfl hlast)⟩

/-- Lifting a word `u` via `liftTranspIndex` preserves membership in `symmCanonicalLanguage`. -/
@[simp]
theorem map_liftTranspIndex_mem_symmCanonicalLanguage_iff {n : ℕ} (hn : 1 ≤ n)
    {u : List (TranspIndex n)} :
    u.map liftTranspIndex ∈ symmCanonicalLanguage (n + 1) ↔ u ∈ symmCanonicalLanguage n := by
  rw [mem_symmCanonicalLanguage_iff (by omega), mem_symmCanonicalLanguage_iff hn,
    List.pairwise_map]; rfl

/-- Appending `lastTranspIndex i` to `u.map liftTranspIndex` belongs to
`symmCanonicalLanguage (n + 1)` iff `u ∈ symmCanonicalLanguage n` (`1 ≤ n`). -/
@[simp]
theorem map_liftTranspIndex_append_last_mem_iff {n : ℕ} (hn : 1 ≤ n)
    {u : List (TranspIndex n)} (i : Fin n) :
    u.map liftTranspIndex ++ [lastTranspIndex i] ∈ symmCanonicalLanguage (n + 1) ↔
      u ∈ symmCanonicalLanguage n := by
  rw [mem_symmCanonicalLanguage_iff (by omega), List.pairwise_append,
    mem_symmCanonicalLanguage_iff hn, List.pairwise_map]
  simp only [List.pairwise_singleton, List.mem_map, List.mem_singleton, forall_eq,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, liftTranspIndex_snd,
    lastTranspIndex_snd, Fin.castSucc_lt_last, implies_true, and_true]; rfl

private lemma exists_eq_map_liftTranspIndex_of_forall_lt {n : ℕ}
    {w : List (TranspIndex (n + 1))} (hw : ∀ e ∈ w, e.1.2.val < n) :
    ∃ u : List (TranspIndex n), w = u.map liftTranspIndex := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons e w ih =>
    have he : e.1.2.val < n := hw e List.mem_cons_self
    obtain ⟨u, rfl⟩ := ih (fun x hx ↦ hw x (List.mem_cons_of_mem e hx))
    exact ⟨⟨(⟨e.1.1.val, lt_trans e.2 he⟩, ⟨e.1.2.val, he⟩), e.2⟩ :: u,
      congrArg (· :: u.map liftTranspIndex) (Subtype.ext (Prod.ext rfl rfl))⟩

/-- Inductive decomposition of `symmCanonicalLanguage (n + 1)` (`1 ≤ n`). -/
theorem mem_symmCanonicalLanguage_succ_iff {n : ℕ} (hn : 1 ≤ n)
    {w : List (TranspIndex (n + 1))} :
    w ∈ symmCanonicalLanguage (n + 1) ↔
      (∃ u ∈ symmCanonicalLanguage n, w = u.map liftTranspIndex) ∨
        ∃ (i : Fin n) (u : List (TranspIndex n)),
          u ∈ symmCanonicalLanguage n ∧ w = u.map liftTranspIndex ++ [lastTranspIndex i] := by
  refine ⟨fun hw ↦ ?_, ?_⟩
  · rcases w.eq_nil_or_concat with rfl | ⟨w₀, e, rfl⟩
    · exact Or.inl ⟨[], (mem_symmCanonicalLanguage_iff hn).mpr .nil, rfl⟩
    · rw [List.concat_eq_append] at hw ⊢
      obtain ⟨hp₀, _, hlt⟩ :=
        List.pairwise_append.mp ((mem_symmCanonicalLanguage_iff (by omega)).mp hw)
      have hw₀_lt : ∀ x ∈ w₀, x.1.2.val < n := fun x hx ↦ by
        have := hlt x hx e (List.mem_singleton_self e); have := e.1.2.isLt; omega
      obtain ⟨u, rfl⟩ := exists_eq_map_liftTranspIndex_of_forall_lt hw₀_lt
      have hu : u ∈ symmCanonicalLanguage n := by
        rwa [← map_liftTranspIndex_mem_symmCanonicalLanguage_iff hn,
          mem_symmCanonicalLanguage_iff (by omega)]
      rcases transpIndex_succ_eq_lift_or_last e with ⟨e₀, rfl⟩ | ⟨i, rfl⟩
      · refine Or.inl ⟨u ++ [e₀], ?_, by simp⟩
        rwa [← map_liftTranspIndex_mem_symmCanonicalLanguage_iff hn, List.map_append,
          List.map_singleton]
      · exact Or.inr ⟨i, u, hu, rfl⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩)
    · exact (map_liftTranspIndex_mem_symmCanonicalLanguage_iff hn).mpr hu
    · exact (map_liftTranspIndex_append_last_mem_iff hn i).mpr hu

/-- The inductive `ε`-NFA on state space `Option (Fin (n + 1))` with `ε`-hub state `none` and new
accepting state `some (Fin.last n)` reached from `none` via `lastTranspIndex i`. -/
def symmInductiveεNFA (n : ℕ) : εNFA (TranspIndex (n + 1)) (Option (Fin (n + 1))) where
  step s a :=
    match s, a with
    | some q, none => if q.val < n then {none} else ∅
    | none, none => ∅
    | some q, some e =>
        if q.val < e.1.2.val ∧ e.1.2.val < n then {some ⟨e.1.2.val, e.1.2.isLt⟩} else ∅
    | none, some e => if e.1.2 = Fin.last n then {some (Fin.last n)} else ∅
  start := {some 0}
  accept := Set.range some

/-- Definitional unfolding of `symmInductiveεNFA`. -/
theorem symmInductiveεNFA_def (n : ℕ) :
    symmInductiveεNFA n =
      { step := fun s a ↦
          match s, a with
          | some q, none => if q.val < n then {none} else ∅
          | none, none => ∅
          | some q, some e =>
              if q.val < e.1.2.val ∧ e.1.2.val < n then {some ⟨e.1.2.val, e.1.2.isLt⟩} else ∅
          | none, some e => if e.1.2 = Fin.last n then {some (Fin.last n)} else ∅
        start := {some 0}
        accept := Set.range some } := by rfl

private lemma symmInductiveεNFA_εClosure_some_castSucc {n : ℕ} (i : Fin n) :
    (symmInductiveεNFA n).εClosure {some i.castSucc} = {some i.castSucc, none} := by
  apply Set.Subset.antisymm
  · refine (symmInductiveεNFA n).εClosure_min (fun _ hx ↦ Or.inl hx) fun x hx y hy ↦ ?_
    rcases hx with rfl | rfl
    · simp only [symmInductiveεNFA, Fin.val_castSucc, i.isLt, ↓reduceIte,
        Set.mem_singleton_iff] at hy
      exact Or.inr hy
    · simp [symmInductiveεNFA] at hy
  · rintro x (rfl | rfl)
    · exact (symmInductiveεNFA n).subset_εClosure _ (Set.mem_singleton _)
    · exact (symmInductiveεNFA n).mem_εClosure_of_mem_step (by simp [symmInductiveεNFA, i.isLt])
        ((symmInductiveεNFA n).subset_εClosure _ (Set.mem_singleton (some i.castSucc)))

private lemma symmInductiveεNFA_εClosure_some_last (n : ℕ) :
    (symmInductiveεNFA n).εClosure {some (Fin.last n)} = {some (Fin.last n)} := by
  refine Set.Subset.antisymm ((symmInductiveεNFA n).εClosure_min Set.Subset.rfl ?_)
    ((symmInductiveεNFA n).subset_εClosure _)
  rintro _ rfl _ hy; simp [symmInductiveεNFA] at hy

private lemma symmInductiveεNFA_eval_map_lift {n : ℕ} (hn : 1 ≤ n) {u : List (TranspIndex n)}
    (hu : u ∈ symmCanonicalLanguage n) :
    (symmInductiveεNFA n).eval (u.map liftTranspIndex) =
      {some ((symmMinimalDFA n).eval u), none} := by
  induction u using List.reverseRecOn with
  | nil =>
    have h0 : (0 : Fin (n + 1)) = (⟨0, hn⟩ : Fin n).castSucc := rfl
    simp only [List.map_nil, εNFA.eval_nil, symmInductiveεNFA, DFA.eval_nil, symmMinimalDFA_start]
    rw [h0]
    exact symmInductiveεNFA_εClosure_some_castSucc ⟨0, hn⟩
  | append_singleton u₀ e₀ ih =>
    obtain ⟨hp₀, _, hlt⟩ := List.pairwise_append.mp ((mem_symmCanonicalLanguage_iff hn).mp hu)
    have hu₀ : u₀ ∈ symmCanonicalLanguage n := (mem_symmCanonicalLanguage_iff hn).mpr hp₀
    have heval_lt : ((symmMinimalDFA n).eval u₀).val < e₀.1.2.val := by
      rcases u₀.eq_nil_or_concat with rfl | ⟨u₁, e₁, rfl⟩
      · exact Nat.zero_lt_of_lt e₀.2
      · rw [List.concat_eq_append] at hu₀ hlt ⊢
        rw [symmMinimalDFA_eval_append_singleton_of_mem hu₀]
        exact hlt e₁ (by simp) e₀ (List.mem_singleton_self e₀)
    have hstep1 : (symmInductiveεNFA n).step (some ((symmMinimalDFA n).eval u₀))
        (some (liftTranspIndex e₀)) = {some e₀.1.2.castSucc} := by
      simp only [symmInductiveεNFA, liftTranspIndex_snd, Fin.val_castSucc]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨heval_lt, e₀.1.2.isLt⟩ h)]; rfl
    have hstep2 : (symmInductiveεNFA n).step none (some (liftTranspIndex e₀)) = ∅ := by
      simp [symmInductiveεNFA, Fin.castSucc_ne_last]
    rw [List.map_append, List.map_singleton, εNFA.eval_append_singleton, ih hu₀,
      DFA.eval_append_singleton, symmMinimalDFA_step_of_lt heval_lt]
    ext s
    simp only [εNFA.mem_stepSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hs ↦ ⟨some ((symmMinimalDFA n).eval u₀), Or.inl rfl, ?_⟩⟩
    · rintro ⟨t, rfl | rfl, hs⟩
      · rwa [hstep1, symmInductiveεNFA_εClosure_some_castSucc] at hs
      · rw [hstep2, εNFA.εClosure_empty] at hs; exact False.elim hs
    · rwa [hstep1, symmInductiveεNFA_εClosure_some_castSucc]

private lemma symmInductiveεNFA_eval_append_last {n : ℕ} (hn : 1 ≤ n) {u : List (TranspIndex n)}
    (hu : u ∈ symmCanonicalLanguage n) (i : Fin n) :
    (symmInductiveεNFA n).eval (u.map liftTranspIndex ++ [lastTranspIndex i]) =
      {some (Fin.last n)} := by
  rw [εNFA.eval_append_singleton, symmInductiveεNFA_eval_map_lift hn hu]
  have hs1 : (symmInductiveεNFA n).step (some ((symmMinimalDFA n).eval u))
      (some (lastTranspIndex i)) = ∅ := by simp [symmInductiveεNFA]
  have hs2 : (symmInductiveεNFA n).step none (some (lastTranspIndex i)) =
      {some (Fin.last n)} := by simp [symmInductiveεNFA]
  ext x
  simp only [εNFA.mem_stepSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, fun hx ↦ ⟨none, Or.inr rfl, ?_⟩⟩
  · rintro ⟨r, rfl | rfl, hx⟩
    · rw [hs1, εNFA.εClosure_empty] at hx; exact False.elim hx
    · rwa [hs2, symmInductiveεNFA_εClosure_some_last] at hx
  · rw [hs2, symmInductiveεNFA_εClosure_some_last]; exact hx

private lemma symmInductiveεNFA_eval_subset {n : ℕ} (hn : 1 ≤ n) :
    ∀ w : List (TranspIndex (n + 1)),
      ((symmInductiveεNFA n).eval w).Nonempty → w ∈ symmCanonicalLanguage (n + 1) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact fun _ ↦ (mem_symmCanonicalLanguage_iff (by omega)).mpr .nil
  | append_singleton w₀ e ih =>
    rw [εNFA.eval_append_singleton]
    rintro ⟨s, hs⟩
    obtain ⟨t, ht_eval, hs_step⟩ := εNFA.mem_stepSet_iff.mp hs
    rcases (mem_symmCanonicalLanguage_succ_iff hn).mp (ih ⟨t, ht_eval⟩) with
      ⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩
    · rw [symmInductiveεNFA_eval_map_lift hn hu] at ht_eval
      rcases ht_eval with rfl | rfl
      · by_cases hcond : ((symmMinimalDFA n).eval u).val < e.1.2.val ∧ e.1.2.val < n
        · let e₀ : TranspIndex n :=
            ⟨(⟨e.1.1.val, lt_trans e.2 hcond.2⟩, ⟨e.1.2.val, hcond.2⟩), e.2⟩
          have he : e = liftTranspIndex e₀ := Subtype.ext (Prod.ext rfl rfl)
          rw [he, ← List.map_singleton, ← List.map_append,
            map_liftTranspIndex_mem_symmCanonicalLanguage_iff hn, symmCanonicalLanguage_def,
            DFA.mem_accepts, DFA.eval_append_singleton, symmMinimalDFA_step_of_lt hcond.1]
          exact e₀.1.2.isLt
        · have hstep : (symmInductiveεNFA n).step (some ((symmMinimalDFA n).eval u)) (some e) =
              ∅ := ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)
          rw [hstep, εNFA.εClosure_empty] at hs_step; exact False.elim hs_step
      · by_cases hlast : e.1.2 = Fin.last n
        · have hi : e.1.1 < Fin.last n := hlast ▸ e.2
          have he : e = lastTranspIndex ⟨e.1.1.val, hi⟩ := Subtype.ext (Prod.ext rfl hlast)
          rw [he]; exact (map_liftTranspIndex_append_last_mem_iff hn _).mpr hu
        · have hstep : (symmInductiveεNFA n).step none (some e) = ∅ :=
            ite_eq_right_iff.mpr (fun h ↦ absurd h hlast)
          rw [hstep, εNFA.εClosure_empty] at hs_step; exact False.elim hs_step
    · rw [symmInductiveεNFA_eval_append_last hn hu i, Set.mem_singleton_iff] at ht_eval
      subst ht_eval
      have hstep : (symmInductiveεNFA n).step (some (Fin.last n)) (some e) = ∅ := by
        have := e.1.2.isLt
        exact ite_eq_right_iff.mpr (fun ⟨_, h2⟩ ↦ by simp only [Fin.val_last] at *; omega)
      rw [hstep, εNFA.εClosure_empty] at hs_step; exact False.elim hs_step

/-- For `1 ≤ n`, `symmInductiveεNFA n` accepts `symmCanonicalLanguage (n + 1)`. -/
theorem symmInductiveεNFA_accepts_eq {n : ℕ} (hn : 1 ≤ n) :
    (symmInductiveεNFA n).accepts = symmCanonicalLanguage (n + 1) := by
  ext w; constructor
  · intro hw
    obtain ⟨s₁, s₂, x', hs₁, _, hred, hpath⟩ :=
      (symmInductiveεNFA n).mem_accepts_iff_exists_path.mp hw
    exact symmInductiveεNFA_eval_subset hn w ⟨s₂,
      (symmInductiveεNFA n).mem_evalFrom_iff_exists.mpr
        ⟨s₁, hs₁, (symmInductiveεNFA n).mem_evalFrom_iff_exists_path.mpr ⟨x', hred, hpath⟩⟩⟩
  · intro hw
    have hmem : ∀ q : Fin (n + 1), some q ∈ (symmInductiveεNFA n).eval w →
        w ∈ (symmInductiveεNFA n).accepts := fun q hs ↦ by
      obtain ⟨s₁, hs₁, hs_from⟩ := (symmInductiveεNFA n).mem_evalFrom_iff_exists.mp hs
      obtain ⟨x', hred, hpath⟩ :=
        (symmInductiveεNFA n).mem_evalFrom_iff_exists_path.mp hs_from
      exact (symmInductiveεNFA n).mem_accepts_iff_exists_path.mpr
        ⟨s₁, some q, x', hs₁, ⟨q, rfl⟩, hred, hpath⟩
    rcases (mem_symmCanonicalLanguage_succ_iff hn).mp hw with
      ⟨u, hu, rfl⟩ | ⟨i, u, hu, rfl⟩
    · refine hmem ((symmMinimalDFA n).eval u) ?_
      rw [symmInductiveεNFA_eval_map_lift hn hu]; exact Or.inl rfl
    · refine hmem (Fin.last n) ?_
      rw [symmInductiveεNFA_eval_append_last hn hu i]; rfl

/-- Canonical monomorphism `Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1))` fixing `Fin.last n`. -/
def liftPermHom (n : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n + 1)) where
  toFun σ := finSuccEquivLast.symm.permCongr (Equiv.optionCongr σ)
  map_one' := by ext x; simp
  map_mul' σ₁ σ₂ := by
    ext x
    rcases Fin.lastCases (motive := fun x ↦ x = Fin.last n ∨ ∃ i : Fin n, x = i.castSucc)
      (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x with rfl | ⟨i, rfl⟩ <;> simp

/-- Definitional unfolding of `liftPermHom`. -/
theorem liftPermHom_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    liftPermHom n σ = finSuccEquivLast.symm.permCongr (Equiv.optionCongr σ) := by rfl

@[simp, grind =]
theorem liftPermHom_apply_castSucc {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermHom n σ i.castSucc = (σ i).castSucc := by simp [liftPermHom]

@[simp, grind =]
theorem liftPermHom_apply_last {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    liftPermHom n σ (Fin.last n) = Fin.last n := by simp [liftPermHom]

/-- `liftPermHom n` is injective. -/
theorem liftPermHom_injective (n : ℕ) : Function.Injective (liftPermHom n) := fun _ _ h ↦ by
  ext i
  have hi := Equiv.congr_fun h i.castSucc
  simp only [liftPermHom_apply_castSucc] at hi
  exact congrArg Fin.val (Fin.castSucc_injective n hi)

private lemma val_apply_castSucc_lt_of_apply_last {n : ℕ} {g : Equiv.Perm (Fin (n + 1))}
    (hg : g (Fin.last n) = Fin.last n) (i : Fin n) : (g i.castSucc).val < n :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (g i.castSucc).isLt) fun h ↦
    Fin.castSucc_ne_last i (g.injective ((Fin.ext (h.trans (Fin.val_last n).symm)).trans hg.symm))

/-- Every `π : Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` lies in `Set.range (liftPermHom n)`. -/
theorem exists_liftPermHom_eq_of_apply_last {n : ℕ} {π : Equiv.Perm (Fin (n + 1))}
    (hlast : π (Fin.last n) = Fin.last n) : ∃ σ : Equiv.Perm (Fin n), liftPermHom n σ = π := by
  have hlast_inv : π.symm (Fin.last n) = Fin.last n := π.symm_apply_eq.mpr hlast.symm
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ ⟨(π i.castSucc).val, val_apply_castSucc_lt_of_apply_last hlast i⟩
      invFun := fun i ↦ ⟨(π.symm i.castSucc).val, val_apply_castSucc_lt_of_apply_last hlast_inv i⟩
      left_inv := fun i ↦ Fin.ext (by
        have hc : (⟨(π i.castSucc).val, val_apply_castSucc_lt_of_apply_last hlast i⟩ :
            Fin n).castSucc = π i.castSucc := Fin.ext rfl
        simp [hc])
      right_inv := fun i ↦ Fin.ext (by
        have hc : (⟨(π.symm i.castSucc).val,
            val_apply_castSucc_lt_of_apply_last hlast_inv i⟩ : Fin n).castSucc =
            π.symm i.castSucc := Fin.ext rfl
        simp [hc]) }
  refine ⟨σ, ?_⟩
  ext x
  rcases Fin.lastCases (motive := fun x ↦ x = Fin.last n ∨ ∃ i : Fin n, x = i.castSucc)
    (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) x with rfl | ⟨i, rfl⟩
  · simp [hlast]
  · simp [σ]

/-- `liftPermHom n` maps `Equiv.swap i j` to `Equiv.swap i.castSucc j.castSucc`. -/
@[simp, grind =]
theorem liftPermHom_swap {n : ℕ} (i j : Fin n) :
    liftPermHom n (Equiv.swap i j) = Equiv.swap i.castSucc j.castSucc := by
  ext x
  rcases Fin.lastCases (motive := fun x ↦ x = Fin.last n ∨ ∃ k : Fin n, x = k.castSucc)
    (Or.inl rfl) (fun k ↦ Or.inr ⟨k, rfl⟩) x with rfl | ⟨k, rfl⟩
  · simp [Equiv.swap_apply_of_ne_of_ne (Fin.castSucc_ne_last i).symm (Fin.castSucc_ne_last j).symm]
  · simp only [liftPermHom_apply_castSucc]
    by_cases hk1 : k = i
    · subst hk1; simp
    · by_cases hk2 : k = j
      · subst hk2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hk1 hk2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hk1 (Fin.castSucc_injective n h)) (fun h ↦ hk2 (Fin.castSucc_injective n h))]

/-- `liftPermHom n` intertwines `transpToPerm` with `liftTranspIndex`. -/
theorem liftPermHom_transpToPerm {n : ℕ} (e : TranspIndex n) :
    liftPermHom n (transpToPerm e) = transpToPerm (liftTranspIndex e) := by
  simp

/-- Evaluating `posWord (u.map liftTranspIndex)` applies `liftPermHom n` to `wordEval` on `u`. -/
theorem wordEval_posWord_map_liftTranspIndex {n : ℕ} (u : List (TranspIndex n)) :
    wordEval transpToPerm (posWord (u.map liftTranspIndex)) =
      liftPermHom n (wordEval transpToPerm (posWord u)) := by
  rw [wordEval_posWord, wordEval_posWord, List.map_map]
  have hcomp : transpToPerm ∘ liftTranspIndex (n := n) = liftPermHom n ∘ transpToPerm :=
    funext fun e ↦ (liftPermHom_transpToPerm e).symm
  rw [hcomp, ← List.map_map, map_list_prod]

/-- The embedded subgroup `S_n ⊆ S_{n+1}` fixing `Fin.last n`. -/
def symmSubgroupSet (n : ℕ) : Set (Equiv.Perm (Fin (n + 1))) := Set.range (liftPermHom n)

/-- Definitional unfolding of `symmSubgroupSet`. -/
theorem symmSubgroupSet_def (n : ℕ) : symmSubgroupSet n = Set.range (liftPermHom n) := by rfl

/-- The right coset `S_n · (i.castSucc, Fin.last n)` inside `Equiv.Perm (Fin (n + 1))`. -/
def symmRightCoset (n : ℕ) (i : Fin n) : Set (Equiv.Perm (Fin (n + 1))) :=
  (· * transpToPerm (lastTranspIndex i)) '' symmSubgroupSet n

/-- Definitional unfolding of `symmRightCoset`. -/
theorem symmRightCoset_def (n : ℕ) (i : Fin n) :
    symmRightCoset n i = (· * transpToPerm (lastTranspIndex i)) '' symmSubgroupSet n := by rfl

/-- No lifted permutation `liftPermHom n σ₁` equals `liftPermHom n σ₂ * swap(i, last)`. -/
theorem liftPermHom_ne_mul_lastTranspIndex {n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPermHom n σ₁ ≠ liftPermHom n σ₂ * transpToPerm (lastTranspIndex i) := fun h ↦ by
  have hinv : liftPermHom n (σ₂⁻¹ * σ₁) = transpToPerm (lastTranspIndex i) := by
    rw [map_mul, map_inv, h, inv_mul_cancel_left]
  have hlast := Equiv.congr_fun hinv (Fin.last n)
  simp only [liftPermHom_apply_last, transpToPerm_apply, lastTranspIndex_fst,
    lastTranspIndex_snd, Equiv.swap_apply_right] at hlast
  exact Fin.castSucc_ne_last i hlast.symm

/-- Equality `liftPermHom n σ₁ * swap(i, last) = liftPermHom n σ₂ * swap(j, last)` holds iff
`i = j` and `σ₁ = σ₂`. -/
theorem liftPermHom_mul_lastTranspIndex_eq_iff {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)}
    {i j : Fin n} :
    liftPermHom n σ₁ * transpToPerm (lastTranspIndex i) =
      liftPermHom n σ₂ * transpToPerm (lastTranspIndex j) ↔ i = j ∧ σ₁ = σ₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hσ⟩ ↦ hi ▸ hσ ▸ rfl⟩
  have hij : i = j := by
    by_contra hne
    have hprod : liftPermHom n (σ₂⁻¹ * σ₁) =
        transpToPerm (lastTranspIndex j) * (transpToPerm (lastTranspIndex i))⁻¹ := by
      calc liftPermHom n (σ₂⁻¹ * σ₁)
          = (liftPermHom n σ₂)⁻¹ * (liftPermHom n σ₁ * transpToPerm (lastTranspIndex i)) *
              (transpToPerm (lastTranspIndex i))⁻¹ := by simp [map_mul, map_inv, mul_assoc]
        _ = (liftPermHom n σ₂)⁻¹ * (liftPermHom n σ₂ * transpToPerm (lastTranspIndex j)) *
              (transpToPerm (lastTranspIndex i))⁻¹ := by rw [h]
        _ = transpToPerm (lastTranspIndex j) * (transpToPerm (lastTranspIndex i))⁻¹ := by simp
    have hlast := Equiv.congr_fun hprod (Fin.last n)
    simp only [liftPermHom_apply_last, transpToPerm_apply, lastTranspIndex_fst,
      lastTranspIndex_snd, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at hlast
    rw [Equiv.swap_apply_of_ne_of_ne (fun hc ↦ hne (Fin.castSucc_injective n hc))
      (Fin.castSucc_ne_last i)] at hlast
    exact Fin.castSucc_ne_last i hlast.symm
  subst hij
  exact ⟨rfl, liftPermHom_injective n (mul_right_cancel h)⟩

/-- `symmSubgroupSet n` is disjoint from every right coset `symmRightCoset n i`. -/
theorem disjoint_symmSubgroupSet_symmRightCoset (n : ℕ) (i : Fin n) :
    Disjoint (symmSubgroupSet n) (symmRightCoset n i) := by
  rw [Set.disjoint_left]
  rintro _ ⟨σ₁, rfl⟩ ⟨_, ⟨σ₂, rfl⟩, h⟩
  exact liftPermHom_ne_mul_lastTranspIndex σ₁ σ₂ i h.symm

/-- Distinct right cosets `symmRightCoset n i` and `symmRightCoset n j` (`i ≠ j`) are disjoint. -/
theorem pairwise_disjoint_symmRightCoset (n : ℕ) :
    Pairwise (fun i j : Fin n ↦ Disjoint (symmRightCoset n i) (symmRightCoset n j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨_, ⟨σ₁, rfl⟩, rfl⟩ ⟨_, ⟨σ₂, rfl⟩, h⟩
  exact hij (liftPermHom_mul_lastTranspIndex_eq_iff.mp h.symm).1

/-- Right multiplication by `(i.castSucc, Fin.last n)` is a bijection `S_n ≃ S_n · (i, n)`. -/
def symmSubgroupEquivRightCoset (n : ℕ) (i : Fin n) :
    symmSubgroupSet n ≃ symmRightCoset n i where
  toFun x := ⟨x.1 * transpToPerm (lastTranspIndex i), ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.1 * (transpToPerm (lastTranspIndex i))⁻¹, by
    obtain ⟨_, ⟨σ, rfl⟩, hay⟩ := y.2; exact ⟨σ, by simp [← hay]⟩⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- Decomposition of `Equiv.Perm (Fin (n + 1))` into `symmSubgroupSet n` and the `n` right cosets
`symmRightCoset n i`. -/
theorem symmSubgroupSet_union_iUnion_symmRightCoset (n : ℕ) :
    symmSubgroupSet n ∪ ⋃ i : Fin n, symmRightCoset n i = Set.univ := by
  ext π
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
  rcases Fin.lastCases (motive := fun y ↦ y = Fin.last n ∨ ∃ i : Fin n, y = i.castSucc)
    (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) (π⁻¹ (Fin.last n)) with hfix | ⟨i, hi⟩
  · exact Or.inl (exists_liftPermHom_eq_of_apply_last (by simpa using (congrArg π hfix).symm))
  · have hπi : π i.castSucc = Fin.last n := by simpa using (congrArg π hi).symm
    let π' := π * transpToPerm (lastTranspIndex i)
    obtain ⟨σ, hσ⟩ := exists_liftPermHom_eq_of_apply_last (π := π')
      (by simp [π', transpToPerm_apply, lastTranspIndex, hπi])
    refine Or.inr ⟨i, liftPermHom n σ, ⟨σ, rfl⟩, ?_⟩
    rw [hσ]; simp [π', transpToPerm_apply, mul_assoc]

/-- Every permutation `σ : Equiv.Perm (Fin n)` (`1 ≤ n`) is represented by an accepted word in
`symmCanonicalLanguage n`. -/
theorem exists_mem_symmCanonicalLanguage_wordEval_eq {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ∃ w ∈ symmCanonicalLanguage n, wordEval transpToPerm (posWord w) = σ := by
  induction n with
  | zero => omega
  | succ m ihm =>
    cases m with
    | zero =>
      refine ⟨[], (mem_symmCanonicalLanguage_iff (by omega)).mpr .nil, ?_⟩
      ext x
      have hx : x = 0 := Fin.ext (by omega)
      subst hx
      have hσ0 : σ 0 = 0 := Fin.ext (by omega)
      simp [hσ0]
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      have hmem : σ ∈ symmSubgroupSet (k + 1) ∪ ⋃ i : Fin (k + 1), symmRightCoset (k + 1) i := by
        rw [symmSubgroupSet_union_iUnion_symmRightCoset]; trivial
      rcases hmem with ⟨σ₀, rfl⟩ | hcoset
      · obtain ⟨u, hu, rfl⟩ := ihm hk σ₀
        exact ⟨u.map liftTranspIndex,
          (map_liftTranspIndex_mem_symmCanonicalLanguage_iff hk).mpr hu,
          wordEval_posWord_map_liftTranspIndex u⟩
      · obtain ⟨i, _, ⟨σ₀, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hcoset
        obtain ⟨u, hu, rfl⟩ := ihm hk σ₀
        refine ⟨u.map liftTranspIndex ++ [lastTranspIndex i],
          (map_liftTranspIndex_append_last_mem_iff hk i).mpr hu, ?_⟩
        rw [posWord_append, wordEval_append, wordEval_posWord_map_liftTranspIndex]; simp

/-- No two distinct words in `symmCanonicalLanguage n` evaluate to the same permutation in
`Equiv.Perm (Fin n)`. -/
theorem wordEval_posWord_injOn_symmCanonicalLanguage (n : ℕ) :
    Set.InjOn (fun w ↦ wordEval transpToPerm (posWord w)) (symmCanonicalLanguage n) := by
  induction n with
  | zero => rw [symmCanonicalLanguage_zero]; exact Set.injOn_empty _
  | succ m ihm =>
    cases m with
    | zero =>
      intro w₁ _ w₂ _ _
      have : IsEmpty (TranspIndex 1) := ⟨fun e ↦ by have := e.1.2.isLt; have := e.2; omega⟩
      cases w₁ with
      | nil => cases w₂ with | nil => rfl | cons e _ => exact isEmptyElim e
      | cons e _ => exact isEmptyElim e
    | succ k =>
      have hk : 1 ≤ k + 1 := by omega
      intro w₁ hw₁ w₂ hw₂ heval
      dsimp only at heval
      rcases (mem_symmCanonicalLanguage_succ_iff hk).mp hw₁ with
        ⟨u₁, hu₁, rfl⟩ | ⟨i₁, u₁, hu₁, rfl⟩ <;>
      rcases (mem_symmCanonicalLanguage_succ_iff hk).mp hw₂ with
        ⟨u₂, hu₂, rfl⟩ | ⟨i₂, u₂, hu₂, rfl⟩
      · rw [wordEval_posWord_map_liftTranspIndex, wordEval_posWord_map_liftTranspIndex] at heval
        rw [ihm hu₁ hu₂ (liftPermHom_injective (k + 1) heval)]
      · rw [wordEval_posWord_map_liftTranspIndex, posWord_append, wordEval_append,
          wordEval_posWord_map_liftTranspIndex, posWord_cons, posWord_nil,
          wordEval_singleton_true] at heval
        exact False.elim (liftPermHom_ne_mul_lastTranspIndex _ _ i₂ heval)
      · rw [posWord_append, wordEval_append, wordEval_posWord_map_liftTranspIndex,
          wordEval_posWord_map_liftTranspIndex, posWord_cons, posWord_nil,
          wordEval_singleton_true] at heval
        exact False.elim (liftPermHom_ne_mul_lastTranspIndex _ _ i₁ heval.symm)
      · simp only [posWord_append, wordEval_append, wordEval_posWord_map_liftTranspIndex,
          posWord_cons, posWord_nil, wordEval_singleton_true] at heval
        obtain ⟨rfl, hσ_eq⟩ := liftPermHom_mul_lastTranspIndex_eq_iff.mp heval
        rw [ihm hu₁ hu₂ hσ_eq]

/-- For `1 ≤ n`, group evaluation gives a bijection between accepted canonical words in
`symmCanonicalLanguage n` and permutations in `Equiv.Perm (Fin n)`. -/
noncomputable def symmCanonicalWordEquivPerm {n : ℕ} (hn : 1 ≤ n) :
    {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n} ≃ Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun w ↦ wordEval transpToPerm (posWord w.1))
    ⟨fun w₁ w₂ h ↦ Subtype.ext (wordEval_posWord_injOn_symmCanonicalLanguage n w₁.2 w₂.2 h),
     fun σ ↦ let ⟨w, hw, hσ⟩ := exists_mem_symmCanonicalLanguage_wordEval_eq hn σ; ⟨⟨w, hw⟩, hσ⟩⟩

@[simp, grind =]
theorem symmCanonicalWordEquivPerm_apply {n : ℕ} (hn : 1 ≤ n)
    (w : {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}) :
    symmCanonicalWordEquivPerm hn w = wordEval transpToPerm (posWord w.1) := by rfl

/-- `Fintype` instance on `{w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}`. -/
noncomputable instance instFintypeSymmCanonicalWord (n : ℕ) :
    Fintype {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n} :=
  match n with
  | 0 => ⟨∅, fun ⟨_, hw⟩ ↦ by simp [symmCanonicalLanguage_zero] at hw⟩
  | m + 1 => Fintype.ofEquiv (Equiv.Perm (Fin (m + 1)))
      (symmCanonicalWordEquivPerm (Nat.succ_le_succ (Nat.zero_le m))).symm

/-- For `1 ≤ n`, `symmCanonicalLanguage n` contains `n!` accepted words. -/
theorem card_symmCanonicalWord {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n} = n.factorial := by
  rw [Fintype.card_congr (symmCanonicalWordEquivPerm hn), Fintype.card_perm, Fintype.card_fin]

/-- For every `n : ℕ`, `symmCanonicalLanguage n` is a finite set of words. -/
theorem finite_symmCanonicalLanguage (n : ℕ) :
    (symmCanonicalLanguage n : Set (List (TranspIndex n))).Finite :=
  Finite.of_fintype {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}

end InductiveNFAAndBijection

section DFAMinimalityAndExamples

/-- Explicit canonical reaching word in `symmMinimalDFA n` (`2 ≤ n`) for every `q : Fin (n + 1)`:
`[]` for `0`, `[(0, q)]` for `0 < q < n`, and `[(0, 1), (0, 1)]` for `Fin.last n`. -/
def symmMinimalDFA_reachingWord {n : ℕ} (hn : 2 ≤ n) (q : Fin (n + 1)) :
    List (TranspIndex n) :=
  if h0 : q.val = 0 then []
  else if hlt : q.val < n then [⟨(⟨0, by omega⟩, ⟨q.val, hlt⟩), Nat.pos_of_ne_zero h0⟩]
  else
    let e01 : TranspIndex n := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    [e01, e01]

/-- Evaluating `symmMinimalDFA_reachingWord hn q` in `symmMinimalDFA n` reaches `q`. -/
@[simp, grind =]
theorem symmMinimalDFA_eval_reachingWord {n : ℕ} (hn : 2 ≤ n) (q : Fin (n + 1)) :
    (symmMinimalDFA n).eval (symmMinimalDFA_reachingWord hn q) = q := by
  unfold symmMinimalDFA_reachingWord
  split_ifs with h0 hlt
  · exact Fin.ext (by simpa using h0.symm)
  · simp only [DFA.eval_singleton, symmMinimalDFA_start]
    rw [symmMinimalDFA_step_of_lt (show (0 : Fin (n + 1)).val < q.val by
      simp [Nat.pos_of_ne_zero h0])]
    exact Fin.ext rfl
  · simp only [DFA.eval, DFA.evalFrom_cons, DFA.evalFrom_nil, symmMinimalDFA_start]
    have hstep1 : (symmMinimalDFA n).step 0 ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩ =
        ⟨1, by omega⟩ := symmMinimalDFA_step_of_lt (by simp)
    rw [hstep1, symmMinimalDFA_step_of_le (by simp)]
    exact (fin_eq_last_of_not_lt hlt).symm

/-- For `2 ≤ n`, every state `q : Fin (n + 1)` of `symmMinimalDFA n` is reachable from `0`. -/
theorem symmMinimalDFA_isReachable {n : ℕ} (hn : 2 ≤ n) (q : Fin (n + 1)) :
    (symmMinimalDFA n).IsReachable q :=
  ((symmMinimalDFA n).isReachable_iff q).mpr
    ⟨symmMinimalDFA_reachingWord hn q, symmMinimalDFA_eval_reachingWord hn q⟩

/-- For `1 ≤ n`, `q` is useful (`DFA.IsUseful`) in `symmMinimalDFA n` iff `q.val < n`. -/
theorem symmMinimalDFA_isUseful_iff {n : ℕ} (hn : 1 ≤ n) (q : Fin (n + 1)) :
    (symmMinimalDFA n).IsUseful q ↔ q.val < n := by
  rw [DFA.isUseful_iff, DFA.canAccept_iff]
  refine ⟨fun ⟨_, v, hv⟩ ↦ ?_, fun hlt ↦ ⟨?_, [], by simpa using hlt⟩⟩
  · by_contra hge
    rw [fin_eq_last_of_not_lt hge, symmMinimalDFA_evalFrom_last, mem_symmMinimalDFA_accept_iff,
      Fin.val_last] at hv
    exact lt_irrefl n hv
  · by_cases h0 : q.val = 0
    · have hq0 : q = 0 := Fin.ext h0
      exact hq0 ▸ (symmMinimalDFA n).isReachable_start
    · exact symmMinimalDFA_isReachable (by omega) q

/-- The empty word separates every accepting state `q` (`q.val < n`) from `Fin.last n`. -/
theorem symmMinimalDFA_sep_final_last {n : ℕ} {q : Fin (n + 1)} (hq : q.val < n) :
    [] ∈ (symmMinimalDFA n).acceptsFrom q ∧
      [] ∉ (symmMinimalDFA n).acceptsFrom (Fin.last n) := by simp [DFA.mem_acceptsFrom, hq]

/-- For accepting states `q₁, q₂ : Fin (n + 1)` with `q₁.val < q₂.val < n`, the single-symbol
word `[(0, q₁.val + 1)]` is accepted from `q₁` and rejected from `q₂`. -/
theorem symmMinimalDFA_sep_accepting_lt {n : ℕ} {q₁ q₂ : Fin (n + 1)}
    (h₁₂ : q₁.val < q₂.val) (h₂ : q₂.val < n) :
    let e : TranspIndex n := ⟨(⟨0, by omega⟩, ⟨q₁.val + 1, by omega⟩), by simp⟩
    [e] ∈ (symmMinimalDFA n).acceptsFrom q₁ ∧
      [e] ∉ (symmMinimalDFA n).acceptsFrom q₂ := by
  intro e
  simp only [DFA.mem_acceptsFrom, DFA.evalFrom_singleton, mem_symmMinimalDFA_accept_iff]
  rw [symmMinimalDFA_step_of_lt (show q₁.val < q₁.val + 1 by omega),
    symmMinimalDFA_step_of_le (show q₁.val + 1 ≤ q₂.val by omega)]
  simp

/-- Pairwise distinguishability of states in `symmMinimalDFA n`: for any `q₁ ≠ q₂`, there exists a
word accepted from one state and rejected from the other. -/
theorem symmMinimalDFA_distinguishable {n : ℕ} {q₁ q₂ : Fin (n + 1)} (hne : q₁ ≠ q₂) :
    ∃ w : List (TranspIndex n),
      ¬ (w ∈ (symmMinimalDFA n).acceptsFrom q₁ ↔ w ∈ (symmMinimalDFA n).acceptsFrom q₂) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · by_cases h₂ : q₂.val < n
    · obtain ⟨h1, h2⟩ := symmMinimalDFA_sep_accepting_lt hlt h₂
      exact ⟨_, fun hiff ↦ h2 (hiff.mp h1)⟩
    · obtain ⟨h1, h2⟩ := symmMinimalDFA_sep_final_last (n := n) (q := q₁)
        (by have := q₂.isLt; omega)
      exact fin_eq_last_of_not_lt h₂ ▸ ⟨[], fun hiff ↦ h2 (hiff.mp h1)⟩
  · by_cases h₁ : q₁.val < n
    · obtain ⟨h2, h1⟩ := symmMinimalDFA_sep_accepting_lt hgt h₁
      exact ⟨_, fun hiff ↦ h1 (hiff.mpr h2)⟩
    · obtain ⟨h2, h1⟩ := symmMinimalDFA_sep_final_last (n := n) (q := q₂)
        (by have := q₁.isLt; omega)
      exact fin_eq_last_of_not_lt h₁ ▸ ⟨[], fun hiff ↦ h1 (hiff.mpr h2)⟩

/-- `(symmMinimalDFA n).acceptsFrom` is injective on `Fin (n + 1)`. -/
theorem symmMinimalDFA_acceptsFrom_injective (n : ℕ) :
    Function.Injective (symmMinimalDFA n).acceptsFrom := fun _ _ h ↦ by
  by_contra hne
  obtain ⟨w, hw⟩ := symmMinimalDFA_distinguishable hne
  exact hw (by rw [h])

/-- Canonical `Fintype` instance on `(symmCanonicalLanguage n).NerodeQuotient`. -/
noncomputable instance instFintypeSymmCanonicalNerodeQuotient (n : ℕ) :
    Fintype (symmCanonicalLanguage n).NerodeQuotient :=
  Language.fintypeNerodeQuotientOfAcceptsEq (symmCanonicalLanguage_def n).symm

/-- For `2 ≤ n`, `Fin (n + 1)` is in canonical bijection with
`(symmCanonicalLanguage n).NerodeQuotient`. -/
noncomputable def symmMinimalDFANerodeEquiv {n : ℕ} (hn : 2 ≤ n) :
    Fin (n + 1) ≃ (symmCanonicalLanguage n).NerodeQuotient :=
  Equiv.ofBijective
    (fun q ↦ (symmCanonicalLanguage n).nerodeQuotientMk (symmMinimalDFA_reachingWord hn q))
    ⟨fun q₁ q₂ h ↦ by
      rw [Language.nerodeQuotientMk_eq_iff, Language.nerodeCongruence_iff,
        symmCanonicalLanguage_def, Language.leftQuotient_accepts_apply,
        Language.leftQuotient_accepts_apply, symmMinimalDFA_eval_reachingWord,
        symmMinimalDFA_eval_reachingWord] at h
      exact symmMinimalDFA_acceptsFrom_injective n h,
     fun c ↦ by
      obtain ⟨u, rfl⟩ := (symmCanonicalLanguage n).nerodeQuotientMk_surjective c
      exact ⟨(symmMinimalDFA n).eval u, (Language.nerodeQuotientMk_eq_iff _).mpr
        (Language.nerodeCongruence_of_eval_eq (symmCanonicalLanguage_def n).symm
          (symmMinimalDFA_eval_reachingWord hn ((symmMinimalDFA n).eval u)))⟩⟩

@[simp, grind =]
theorem symmMinimalDFANerodeEquiv_apply {n : ℕ} (hn : 2 ≤ n) (q : Fin (n + 1)) :
    symmMinimalDFANerodeEquiv hn q =
      (symmCanonicalLanguage n).nerodeQuotientMk (symmMinimalDFA_reachingWord hn q) := by rfl

/-- Reindexing `symmMinimalDFA n` (`2 ≤ n`) along `symmMinimalDFANerodeEquiv hn` yields
`(symmCanonicalLanguage n).nerodeDFA` (uniqueness of the minimal DFA up to state isomorphism). -/
theorem reindex_symmMinimalDFANerodeEquiv {n : ℕ} (hn : 2 ≤ n) :
    (symmMinimalDFA n).reindex (symmMinimalDFANerodeEquiv hn) =
      (symmCanonicalLanguage n).nerodeDFA := by
  refine DFA.ext ?_ ?_ ?_
  · funext c e
    obtain ⟨q, rfl⟩ := (symmMinimalDFANerodeEquiv hn).surjective c
    change symmMinimalDFANerodeEquiv hn
        ((symmMinimalDFA n).step ((symmMinimalDFANerodeEquiv hn).symm
          (symmMinimalDFANerodeEquiv hn q)) e) =
      (symmCanonicalLanguage n).nerodeDFA.step
        ((symmCanonicalLanguage n).nerodeQuotientMk (symmMinimalDFA_reachingWord hn q)) e
    rw [Equiv.symm_apply_apply, symmMinimalDFANerodeEquiv_apply, Language.nerodeDFA_step,
      Language.nerodeQuotientMk_eq_iff]
    refine Language.nerodeCongruence_of_eval_eq (symmCanonicalLanguage_def n).symm ?_
    rw [symmMinimalDFA_eval_reachingWord, DFA.eval_append_singleton,
      symmMinimalDFA_eval_reachingWord]
  · change symmMinimalDFANerodeEquiv hn 0 = (symmCanonicalLanguage n).nerodeQuotientMk []
    have h0 : symmMinimalDFA_reachingWord hn 0 = [] := by simp [symmMinimalDFA_reachingWord]
    rw [symmMinimalDFANerodeEquiv_apply, h0]
  · ext c
    obtain ⟨q, rfl⟩ := (symmMinimalDFANerodeEquiv hn).surjective c
    change (symmMinimalDFANerodeEquiv hn).symm (symmMinimalDFANerodeEquiv hn q) ∈
        (symmMinimalDFA n).accept ↔
      (symmCanonicalLanguage n).nerodeQuotientMk (symmMinimalDFA_reachingWord hn q) ∈
        (symmCanonicalLanguage n).nerodeDFA.accept
    rw [Equiv.symm_apply_apply, Language.nerodeQuotientMk_mem_accept_nerodeDFA,
      symmCanonicalLanguage_def, DFA.mem_accepts, symmMinimalDFA_eval_reachingWord]

/-- For `2 ≤ n`, `(symmCanonicalLanguage n).NerodeQuotient` has cardinality `n + 1`. -/
theorem card_nerodeQuotient_symmCanonicalLanguage {n : ℕ} (hn : 2 ≤ n) :
    Fintype.card (symmCanonicalLanguage n).NerodeQuotient = n + 1 := by
  rw [← Fintype.card_congr (symmMinimalDFANerodeEquiv hn), Fintype.card_fin]

/-- Myhill–Nerode state-count minimality: for `2 ≤ n`, every finite `DFA` recognizing
`symmCanonicalLanguage n` has at least `n + 1` states. -/
theorem symmMinimalDFA_minimal_card {n : ℕ} (hn : 2 ≤ n) {Q : Type*} [Fintype Q]
    (M : DFA (TranspIndex n) Q) (hM : M.accepts = symmCanonicalLanguage n) :
    n + 1 ≤ Fintype.card Q := by
  rw [← card_nerodeQuotient_symmCanonicalLanguage hn]
  exact Language.card_nerodeQuotient_le_of_accepts_eq hM

/-- The unique transposition `(0, 1)` in `TranspIndex 2`. -/
def s2Transp01 : TranspIndex 2 := ⟨(0, 1), by decide⟩

/-- The two accepted words `[]` and `[(0, 1)]` of `symmCanonicalLanguage 2`. -/
def s2CanonicalWords : List (List (TranspIndex 2)) := [[], [s2Transp01]]

private lemma transpIndex_two_eq (e : TranspIndex 2) : e = s2Transp01 := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  have := i.isLt; have := j.isLt; have : i.val < j.val := hij
  have hi : i.val = 0 := by omega
  have hj : j.val = 1 := by omega
  exact Subtype.ext (Prod.ext (Fin.ext hi) (Fin.ext hj))

/-- Exact enumeration of `symmCanonicalLanguage 2`: `L_2 = {[], [(0, 1)]}`. -/
theorem mem_symmCanonicalLanguage_two_iff (w : List (TranspIndex 2)) :
    w ∈ symmCanonicalLanguage 2 ↔ w ∈ s2CanonicalWords := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hlen := length_le_of_mem_symmCanonicalLanguage hw
    cases w with
    | nil => simp [s2CanonicalWords]
    | cons e₁ w' =>
      cases w' with
      | nil => rw [transpIndex_two_eq e₁]; simp [s2CanonicalWords]
      | cons _ _ => simp at hlen
  · simp only [s2CanonicalWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [mem_symmCanonicalLanguage_iff (by decide : 1 ≤ 2)]

/-- `s2CanonicalWords` has length `2` and evaluates to `2` distinct permutations in `S_2`. -/
theorem s2CanonicalWords_nodup :
    s2CanonicalWords.length = 2 ∧
      (s2CanonicalWords.map fun w ↦ wordEval transpToPerm (posWord w)).Nodup := by
  simp only [s2CanonicalWords, s2Transp01, List.length_cons, List.length_nil, List.map_cons,
    List.map_nil, wordEval_posWord, transpToPerm_apply, List.prod_nil, List.prod_cons, mul_one]
  decide

/-- Transposition `a = (0, 1)` in `TranspIndex 3` (`(1, 2)` in 1-indexed notation). -/
def s3Transp01 : TranspIndex 3 := ⟨(0, 1), by decide⟩

/-- Transposition `b = (0, 2)` in `TranspIndex 3` (`(1, 3)` in 1-indexed notation). -/
def s3Transp02 : TranspIndex 3 := ⟨(0, 2), by decide⟩

/-- Transposition `c = (1, 2)` in `TranspIndex 3` (`(2, 3)` in 1-indexed notation). -/
def s3Transp12 : TranspIndex 3 := ⟨(1, 2), by decide⟩

/-- Explicit non-trap transitions of `symmMinimalDFA 3`: `δ(q_0, a) = q_1`,
`δ(q_0, b) = δ(q_0, c) = q_2`, and `δ(q_1, b) = δ(q_1, c) = q_2`. -/
theorem symmMinimalDFA_three_steps :
    (symmMinimalDFA 3).step 0 s3Transp01 = 1 ∧
      (symmMinimalDFA 3).step 0 s3Transp02 = 2 ∧
      (symmMinimalDFA 3).step 0 s3Transp12 = 2 ∧
      (symmMinimalDFA 3).step 1 s3Transp02 = 2 ∧
      (symmMinimalDFA 3).step 1 s3Transp12 = 2 := by decide

/-- The six accepted canonical words `{[], [a], [b], [c], [a, b], [a, c]}` of
`symmCanonicalLanguage 3`. -/
def s3CanonicalWords : List (List (TranspIndex 3)) :=
  [[], [s3Transp01], [s3Transp02], [s3Transp12],
   [s3Transp01, s3Transp02], [s3Transp01, s3Transp12]]

private lemma transpIndex_three_cases (e : TranspIndex 3) :
    e = s3Transp01 ∨ e = s3Transp02 ∨ e = s3Transp12 := by
  rcases e with ⟨⟨i, j⟩, hij⟩
  have := i.isLt; have := j.isLt; have : i.val < j.val := hij
  have hcases : (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2)))
  · exact Or.inr (Or.inl (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))))
  · exact Or.inr (Or.inr (Subtype.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))))

/-- Exact enumeration of `symmCanonicalLanguage 3`: `L_3 = {[], [a], [b], [c], [a, b], [a, c]}`. -/
theorem mem_symmCanonicalLanguage_three_iff (w : List (TranspIndex 3)) :
    w ∈ symmCanonicalLanguage 3 ↔ w ∈ s3CanonicalWords := by
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
  · have hlen := length_le_of_mem_symmCanonicalLanguage hw
    have hpair := (mem_symmCanonicalLanguage_iff (by decide : 1 ≤ 3)).mp hw
    cases w with
    | nil => simp [s3CanonicalWords]
    | cons e₁ w' =>
      cases w' with
      | nil => rcases transpIndex_three_cases e₁ with rfl | rfl | rfl <;> simp [s3CanonicalWords]
      | cons e₂ w'' =>
        cases w'' with
        | nil =>
          have hlt : e₁.1.2 < e₂.1.2 :=
            (List.pairwise_cons.mp hpair).1 e₂ (List.mem_singleton_self e₂)
          rcases transpIndex_three_cases e₁ with rfl | rfl | rfl <;>
          rcases transpIndex_three_cases e₂ with rfl | rfl | rfl <;>
          first | exact absurd hlt (by decide) | simp [s3CanonicalWords]
        | cons _ _ => simp at hlen
  · simp only [s3CanonicalWords, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [mem_symmCanonicalLanguage_iff (by decide : 1 ≤ 3), s3Transp01, s3Transp02, s3Transp12]

/-- `s3CanonicalWords` has length `6` and evaluates to `6` distinct permutations in `S_3`. -/
theorem s3CanonicalWords_nodup :
    s3CanonicalWords.length = 6 ∧
      (s3CanonicalWords.map fun w ↦ wordEval transpToPerm (posWord w)).Nodup := by
  simp only [s3CanonicalWords, s3Transp01, s3Transp02, s3Transp12, List.length_cons,
    List.length_nil, List.map_cons, List.map_nil, wordEval_posWord, transpToPerm_apply,
    List.prod_nil, List.prod_cons, mul_one]
  decide

end DFAMinimalityAndExamples

end Papers.arxiv_2311_16347
