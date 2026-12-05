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

public import PaperLib.Computability.Automata.ProbabilisticConsistency
public import Papers.arxiv_2311_16347.MinimalDFA

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Generation via Deterministic Probabilistic Finite Automata and Symmetric-Group Path Counts

This module formalizes the probabilistic uniform-generation theorems, symmetric-group path counts,
reversal/inversion duality, and concrete `S_4` deterministic and probabilistic automata of
`arXiv:2311.16347v1`:

1. **Accepting DFA paths, edge multiplicities, and uniform DPFAs**: explicit accepting path carrier
   `DFAAcceptingPath` (including length-zero paths), canonical bijection with `M.acceptsFrom q`,
   path counts `dfaAcceptingPathCount` (`π_a`), edge multiplicities `dfaEdgeCount` (`E(q_a, q_b)`),
   the useful-state path-count recurrence, acyclicity of useful states versus trap-state cycles,
   and the canonical uniform DPFA `dfaUniformDPFA` generating every accepted word of a finite
   nonempty DFA language with probability `1 / |L|`.
2. **Accepting path counts in `symmMinimalDFA`**: the `(a_0 + 1)`-to-one step correspondence
   `symmAcceptsFromStepEquiv`, the recurrence `π_{a_0} = (a_0 + 1) π_{a_0 + 1}`, and the closed
   formula `π_a = n! / a!` (`dfaAcceptingPathCount_symmMinimalDFA`).
3. **Symmetric-group DPFA, word-reversal bridge, and `S_4` automata**: the `n`-state DPFA
   `symmDPFA` with transition probabilities `a! / b!` and halting probabilities `a! / n!`,
   sequential transposition evaluation `applyTranspSeq` and its reversal/inversion duality with
   `wordEval`, uniform `1 / n!` generation over `Equiv.Perm (Fin n)` under both acceptor and
   sequential-swap semantics, explicit `S_4` transition/halting probabilities, and Myhill–Nerode
   state counts (`11` vs `5`) for the two `S_4` transposition presentations.

## Main declarations

* `Papers.arxiv_2311_16347.DFAAcceptingPath`,
  `Papers.arxiv_2311_16347.dfaAcceptingPathEquivAcceptsFrom`,
  `Papers.arxiv_2311_16347.dfaAcceptingPathCount`,
  `Papers.arxiv_2311_16347.dfaEdgeCount`,
  `Papers.arxiv_2311_16347.dfaUniformDPFA`,
  `Papers.arxiv_2311_16347.dfaUniformDPFA_wordProb`: accepting paths, path counts `π_a`, edge
  multiplicities `E(q_a, q_b)`, and uniform DPFA generation with probability `1 / |L|`.
* `Papers.arxiv_2311_16347.symmAcceptsFromStepEquiv`,
  `Papers.arxiv_2311_16347.dfaAcceptingPathCount_symmMinimalDFA`: `(a_0 + 1)`-to-one step
  bijection and path-count formula `n! / (i + 1)!` on `symmMinimalDFA n`.
* `Papers.arxiv_2311_16347.symmDPFA`, `Papers.arxiv_2311_16347.symmDPFA_wordProb`,
  `Papers.arxiv_2311_16347.applyTranspSeq`,
  `Papers.arxiv_2311_16347.symmDPFA_tsum_wordEval_eq`,
  `Papers.arxiv_2311_16347.symmDPFA_tsum_applyTranspSeq_eq`: symmetric-group DPFA and uniform
  `1 / n!` permutation generation under acceptor and sequential-swap insights.
* `Papers.arxiv_2311_16347.s4FirstLanguage`, `Papers.arxiv_2311_16347.s4FirstDFA`,
  `Papers.arxiv_2311_16347.card_nerodeQuotient_s4FirstLanguage`,
  `Papers.arxiv_2311_16347.s4SecondLanguage`, `Papers.arxiv_2311_16347.s4SecondDFA`,
  `Papers.arxiv_2311_16347.card_nerodeQuotient_s4SecondLanguage`: minimal DFAs of size `11`
  (`10` useful + `1` trap) and `5` (`4` useful + `1` trap) for the two `S_4` presentations.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 3 Example, Step 2 & Figures 1–2 (`lines 662-708`): `s4FirstWords`, `s4FirstLanguage`,
    `s4FirstDFA`, `s4FirstDFA_accepts`, `reindex_s4FirstDFANerodeEquiv`,
    `card_nerodeQuotient_s4FirstLanguage`, `s4SecondWords`, `s4SecondLanguage`, `s4SecondDFA`,
    `s4SecondDFA_accepts`, `reindex_s4SecondDFANerodeEquiv`,
    `card_nerodeQuotient_s4SecondLanguage`, `card_nerodeQuotient_s4Second_lt_first`.
  - Section 3 Step 3 (`line 688`): `applyTranspSeq`, `applyTranspSeq_eq_wordEval_reverse`,
    `wordEval_posWord_reverse`, `applyTranspSeq_eq_inv_wordEval`, `s4_step3_abd_dba`.
  - Section 3.1 remark & `\label{prob_thm}` (`lines 851-882`): `DFAAcceptingPath`,
    `dfaAcceptingPathEquivAcceptsFrom`, `dfaAcceptingPathCount`, `natCard_dfaAcceptingPath_eq`,
    `dfaAcceptingPathCount_start`, `dfaAcceptingPathCount_pos_of_isUseful`,
    `dfaAcceptingPathCount_eq_zero_of_not_canAccept`, `dfa_useful_no_two_cycle`,
    `symmMinimalDFA_two_not_dag_witness`, `dfaEdgeCount`,
    `dfaAcceptingPathCount_eq_ite_add_sum_erase`, `dfaUniformDPFA`, `isDPFA_dfaUniformDPFA`,
    `forall_isUseful_dfaUniformDPFA`, `isConsistent_dfaUniformDPFA`, `dfaUniformDPFA_wordProb`.
  - Section 3.1 `\label{number_of_paths}` & Figure 6 (`lines 884-902`):
    `symmMinimalDFA_step_castSucc_eq_of_lt`, `symmAcceptsFromStepEquiv`,
    `dfaAcceptingPathCount_symmMinimalDFA_succ_mul`, `dfaAcceptingPathCount_symmMinimalDFA`.
  - Section 3.1 `\label{final_probs}` & Figure 7 (`lines 904-918`): `symmFactorialRatio_eq`,
    `symmFactorialHaltRatio_eq`, `symmDPFA`, `isDPFA_symmDPFA`, `forall_isUseful_symmDPFA`,
    `isConsistent_symmDPFA`, `symmDPFA_wordProb`, `symmDPFA_tsum_wordEval_eq`,
    `symmDPFA_tsum_applyTranspSeq_eq`, `symmDPFA_four_final`, `symmDPFA_four_trans`.

## Formalization Notes

None; the uniform-generation construction implicitly assumes the finite language `L` is nonempty
(`|L| ≥ 1`, so `1 / |L|` and `I(q_1) = 1` on useful states are well-defined), which is stated
explicitly via `(M.accepts : Set (List α)).Nonempty` (satisfied for all `S_n` with `1 ≤ n`).
-/

public section

namespace Papers.arxiv_2311_16347

section AcceptingPathsAndUniformDPFA

/-- Scoped `Fintype` instance on `{q : Q // M.IsUseful q}` for a finite-state `DFA`. -/
noncomputable scoped instance instFintypeDFAUsefulState {α Q : Type*} [Fintype Q]
    (M : DFA α Q) : Fintype {q : Q // M.IsUseful q} :=
  Fintype.ofFinite {q : Q // M.IsUseful q}

/-- An explicit accepting path in a deterministic finite automaton `M` starting from state `q`,
including length-zero paths (`word = []` when `q ∈ M.accept`). -/
structure DFAAcceptingPath {α Q : Type*} (M : DFA α Q) (q : Q) where
  /-- Sequence of input symbols read along the path. -/
  word : List α
  /-- Sequence of visited states `(s_0, s_1, ..., s_t)` of length `word.length + 1`. -/
  states : Fin (word.length + 1) → Q
  /-- Initial state of the path equals `q`. -/
  states_zero : states 0 = q
  /-- Each transition along `word` follows `M.step`. -/
  states_succ : ∀ j : Fin word.length, states j.succ = M.step (states j.castSucc) word[j]
  /-- Terminal state of the path belongs to `M.accept`. -/
  states_last : states (Fin.last word.length) ∈ M.accept

private lemma dfaAcceptingPath_states_eq_take {α Q : Type*} {M : DFA α Q} {q : Q}
    (p : DFAAcceptingPath M q) :
    ∀ (k : ℕ) (hk : k < p.word.length + 1), p.states ⟨k, hk⟩ = M.evalFrom q (p.word.take k)
  | 0, _ => by simpa using p.states_zero
  | k + 1, hk => by
    have hklt : k < p.word.length := Nat.lt_of_succ_lt_succ hk
    have htake : p.word.take (k + 1) = p.word.take k ++ [p.word[k]] := by simp
    rw [htake, DFA.evalFrom_of_append, DFA.evalFrom_singleton]
    exact (p.states_succ ⟨k, hklt⟩).trans (congrArg (fun s ↦ M.step s p.word[k])
      (dfaAcceptingPath_states_eq_take p k (Nat.lt_succ_of_lt hklt)))

/-- Every state along `p : DFAAcceptingPath M q` equals `M.evalFrom q` on the prefix of `p.word`. -/
theorem DFAAcceptingPath.states_eq_evalFrom_take {α Q : Type*} {M : DFA α Q} {q : Q}
    (p : DFAAcceptingPath M q) (i : Fin (p.word.length + 1)) :
    p.states i = M.evalFrom q (p.word.take i.val) :=
  dfaAcceptingPath_states_eq_take p i.val i.isLt

/-- The word of any `DFAAcceptingPath M q` belongs to `M.acceptsFrom q`. -/
theorem DFAAcceptingPath.word_mem_acceptsFrom {α Q : Type*} {M : DFA α Q} {q : Q}
    (p : DFAAcceptingPath M q) : p.word ∈ M.acceptsFrom q := by
  have hlast := p.states_eq_evalFrom_take (Fin.last p.word.length)
  simp only [Fin.val_last, List.take_length] at hlast
  rw [DFA.mem_acceptsFrom, ← hlast]; exact p.states_last

/-- Two accepting paths from `q` in a deterministic automaton `M` coincide iff their words
coincide. -/
@[ext]
theorem DFAAcceptingPath.ext {α Q : Type*} {M : DFA α Q} {q : Q}
    {p₁ p₂ : DFAAcceptingPath M q} (h : p₁.word = p₂.word) : p₁ = p₂ := by
  have h1 := p₁.states_eq_evalFrom_take
  have h2 := p₂.states_eq_evalFrom_take
  rcases p₁ with ⟨w₁, s₁, _, _, _⟩; rcases p₂ with ⟨w₂, s₂, _, _, _⟩
  dsimp only at h h1 h2; subst h; congr; funext i
  exact (h1 i).trans (h2 i).symm

/-- Canonical accepting path from `q` associated with a word `w ∈ M.acceptsFrom q`. -/
def DFAAcceptingPath.ofAcceptsFrom {α Q : Type*} {M : DFA α Q} {q : Q}
    (w : List α) (hw : w ∈ M.acceptsFrom q) : DFAAcceptingPath M q where
  word := w
  states i := M.evalFrom q (w.take i.val)
  states_zero := rfl
  states_succ j := by
    have htake : w.take (j.val + 1) = w.take j.val ++ [w[j.val]] := by simp
    change M.evalFrom q (w.take (j.val + 1)) = M.step (M.evalFrom q (w.take j.val)) w[j]
    rw [htake, DFA.evalFrom_of_append, DFA.evalFrom_singleton]; rfl
  states_last := by simp only [Fin.val_last, List.take_length]; exact hw

/-- Length-zero accepting path at an accepting state `q ∈ M.accept`. -/
def DFAAcceptingPath.nil {α Q : Type*} {M : DFA α Q} {q : Q}
    (hq : q ∈ M.accept) : DFAAcceptingPath M q :=
  DFAAcceptingPath.ofAcceptsFrom [] (by simpa [DFA.mem_acceptsFrom] using hq)

/-- Canonical bijection between accepting paths `DFAAcceptingPath M q` starting at `q` and words in
`M.acceptsFrom q`. -/
def dfaAcceptingPathEquivAcceptsFrom {α Q : Type*} (M : DFA α Q) (q : Q) :
    DFAAcceptingPath M q ≃ {w : List α // w ∈ M.acceptsFrom q} where
  toFun p := ⟨p.word, p.word_mem_acceptsFrom⟩
  invFun w := DFAAcceptingPath.ofAcceptsFrom w.1 w.2
  left_inv _ := DFAAcceptingPath.ext rfl
  right_inv _ := rfl

@[simp, grind =]
theorem dfaAcceptingPathEquivAcceptsFrom_apply {α Q : Type*} (M : DFA α Q) (q : Q)
    (p : DFAAcceptingPath M q) : (dfaAcceptingPathEquivAcceptsFrom M q p).1 = p.word := by rfl

@[simp, grind =]
theorem dfaAcceptingPathEquivAcceptsFrom_symm_apply {α Q : Type*} (M : DFA α Q) (q : Q)
    (w : {w : List α // w ∈ M.acceptsFrom q}) :
    ((dfaAcceptingPathEquivAcceptsFrom M q).symm w).word = w.1 := by rfl

/-- Number `π_a` of accepting paths starting from state `q` (including length-zero paths). -/
noncomputable def dfaAcceptingPathCount {α Q : Type*} (M : DFA α Q) (q : Q) : ℕ :=
  Nat.card {w : List α // w ∈ M.acceptsFrom q}

/-- Definitional unfolding of `dfaAcceptingPathCount`. -/
theorem dfaAcceptingPathCount_def {α Q : Type*} (M : DFA α Q) (q : Q) :
    dfaAcceptingPathCount M q = Nat.card {w : List α // w ∈ M.acceptsFrom q} := by rfl

/-- `Nat.card (DFAAcceptingPath M q)` equals `dfaAcceptingPathCount M q`. -/
theorem natCard_dfaAcceptingPath_eq {α Q : Type*} (M : DFA α Q) (q : Q) :
    Nat.card (DFAAcceptingPath M q) = dfaAcceptingPathCount M q :=
  Nat.card_congr (dfaAcceptingPathEquivAcceptsFrom M q)

/-- At `M.start`, `π_1 = |L|`
(`dfaAcceptingPathCount M M.start = Nat.card {w // w ∈ M.accepts}`). -/
theorem dfaAcceptingPathCount_start {α Q : Type*} (M : DFA α Q) :
    dfaAcceptingPathCount M M.start = Nat.card {w : List α // w ∈ M.accepts} := by rfl

/-- In a finite-language `DFA`, every useful state `q` has `0 < dfaAcceptingPathCount M q`. -/
theorem dfaAcceptingPathCount_pos_of_isUseful {α Q : Type*} {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsUseful q) :
    0 < dfaAcceptingPathCount M q := by
  have _ : Finite {w : List α // w ∈ M.acceptsFrom q} :=
    (M.finite_acceptsFrom_of_finite_accepts_of_isUseful hfin hq).to_subtype
  obtain ⟨_, hcan⟩ := (M.isUseful_iff q).mp hq
  obtain ⟨v, hv⟩ := (M.canAccept_iff q).mp hcan
  have _ : Nonempty {w : List α // w ∈ M.acceptsFrom q} := ⟨⟨v, hv⟩⟩
  exact Nat.card_pos

/-- Any state `q` with `¬ M.CanAccept q` has `dfaAcceptingPathCount M q = 0`. -/
theorem dfaAcceptingPathCount_eq_zero_of_not_canAccept {α Q : Type*} {M : DFA α Q} {q : Q}
    (hq : ¬ M.CanAccept q) : dfaAcceptingPathCount M q = 0 := by
  have hempty : IsEmpty {w : List α // w ∈ M.acceptsFrom q} :=
    ⟨fun ⟨w, hw⟩ ↦ hq ((M.canAccept_iff q).mpr ⟨w, hw⟩)⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

/-- In a finite-language `DFA`, if a transition goes from a useful state `q_a` to `q_b`, no
transition can return from `q_b` to `q_a`. -/
theorem dfa_useful_no_two_cycle {α Q : Type*} {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q_a q_b : Q} (hq : M.IsUseful q_a)
    {e₁ e₂ : α} (h₁ : M.step q_a e₁ = q_b) : M.step q_b e₂ ≠ q_a :=
  M.not_step_step_of_finite_accepts_of_isUseful hfin hq h₁

/-- Concrete witness that useful-state acyclicity is weaker than the full `DFA` graph being a DAG:
`symmMinimalDFA 2` accepts a finite nonempty language while its non-useful trap state `Fin.last 2`
has a self-loop on `s2Transp01`. -/
theorem symmMinimalDFA_two_not_dag_witness :
    ((symmMinimalDFA 2).accepts : Set (List (TranspIndex 2))).Finite ∧
      ((symmMinimalDFA 2).accepts : Set (List (TranspIndex 2))).Nonempty ∧
      ¬ (symmMinimalDFA 2).IsUseful (Fin.last 2) ∧
      (symmMinimalDFA 2).step (Fin.last 2) s2Transp01 = Fin.last 2 := by
  have hfin : ((symmMinimalDFA 2).accepts : Set (List (TranspIndex 2))).Finite := by
    rw [← symmCanonicalLanguage_def]; exact finite_symmCanonicalLanguage 2
  have hnil : ([] : List (TranspIndex 2)) ∈ (symmMinimalDFA 2).accepts := by
    rw [← symmCanonicalLanguage_def, mem_symmCanonicalLanguage_iff (by decide : 1 ≤ 2)]; exact .nil
  refine ⟨hfin, ⟨[], hnil⟩, ?_, symmMinimalDFA_step_last 2 s2Transp01⟩
  rw [symmMinimalDFA_isUseful_iff (by decide : 1 ≤ 2)]; simp

/-- Edge multiplicity `E(q₁, q₂)`: number of input symbols `e : α` transitioning `q₁` to `q₂`. -/
def dfaEdgeCount {α Q : Type*} [Fintype α] [DecidableEq Q] (M : DFA α Q) (q₁ q₂ : Q) : ℕ :=
  (Finset.univ.filter fun e : α ↦ M.step q₁ e = q₂).card

/-- Definitional unfolding of `dfaEdgeCount`. -/
theorem dfaEdgeCount_def {α Q : Type*} [Fintype α] [DecidableEq Q] (M : DFA α Q) (q₁ q₂ : Q) :
    dfaEdgeCount M q₁ q₂ = (Finset.univ.filter fun e : α ↦ M.step q₁ e = q₂).card := by rfl

private def acceptsFromSplitEquiv {α Q : Type*} (M : DFA α Q) (q : Q) :
    {w : List α // w ∈ M.acceptsFrom q} ≃
      {_u : Unit // q ∈ M.accept} ⊕ Σ e : α, {v : List α // v ∈ M.acceptsFrom (M.step q e)} where
  toFun
    | ⟨[], hw⟩ => Sum.inl ⟨(), by simpa [DFA.mem_acceptsFrom] using hw⟩
    | ⟨e :: v, hw⟩ => Sum.inr ⟨e, ⟨v, hw⟩⟩
  invFun
    | Sum.inl ⟨(), hq⟩ => ⟨[], by simpa [DFA.mem_acceptsFrom] using hq⟩
    | Sum.inr ⟨e, ⟨v, hv⟩⟩ => ⟨e :: v, hv⟩
  left_inv | ⟨[], _⟩ => rfl | ⟨_ :: _, _⟩ => rfl
  right_inv | Sum.inl ⟨(), _⟩ => rfl | Sum.inr ⟨_, ⟨_, _⟩⟩ => rfl

/-- One-step decomposition of `dfaAcceptingPathCount M q` along outgoing transitions `e : α` at any
reachable state `q` of a finite-language `DFA`. -/
theorem dfaAcceptingPathCount_eq_ite_add_sum_step {α Q : Type*} [Fintype α] {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) {q : Q} (hq : M.IsReachable q) :
    dfaAcceptingPathCount M q =
      @ite ℕ (q ∈ M.accept) (Classical.propDecidable _) 1 0 +
        ∑ e : α, dfaAcceptingPathCount M (M.step q e) := by
  have _ : Finite {w : List α // w ∈ M.acceptsFrom q} :=
    (M.finite_acceptsFrom_of_finite_accepts_of_isReachable hfin hq).to_subtype
  have _ : ∀ e : α, Finite {v : List α // v ∈ M.acceptsFrom (M.step q e)} := fun e ↦
    (M.finite_acceptsFrom_of_finite_accepts_of_isReachable hfin (hq.step e)).to_subtype
  rw [dfaAcceptingPathCount_def, Nat.card_congr (acceptsFromSplitEquiv M q), Nat.card_sum,
    Nat.card_sigma]
  congr 1
  by_cases hacc : q ∈ M.accept
  · have _ : Unique {_u : Unit // q ∈ M.accept} := ⟨⟨(), hacc⟩, fun ⟨(), _⟩ ↦ rfl⟩
    rw [ite_eq_left hacc, Nat.card_unique]
  · have hempty : IsEmpty {_u : Unit // q ∈ M.accept} := ⟨fun ⟨_, h⟩ ↦ hacc h⟩
    rw [ite_eq_right hacc, Nat.card_eq_zero.mpr (Or.inl hempty)]

/-- Exact path-count identity for any useful state `q_a` in a finite-language `DFA`:
`π_a = χ_F(q_a) + ∑_{b ≠ a} π_b E(q_a, q_b)`, using self-loop exclusion on useful states. -/
theorem dfaAcceptingPathCount_eq_ite_add_sum_erase {α Q : Type*} [Fintype α] [Fintype Q]
    [DecidableEq Q] {M : DFA α Q} (hfin : (M.accepts : Set (List α)).Finite) {q_a : Q}
    (hq : M.IsUseful q_a) :
    dfaAcceptingPathCount M q_a =
      @ite ℕ (q_a ∈ M.accept) (Classical.propDecidable _) 1 0 +
        ∑ q_b ∈ Finset.univ.erase q_a,
          dfaAcceptingPathCount M q_b * dfaEdgeCount M q_a q_b := by
  obtain ⟨hreach, _⟩ := (M.isUseful_iff q_a).mp hq
  rw [dfaAcceptingPathCount_eq_ite_add_sum_step hfin hreach]
  congr 1
  have hfib : (∑ e : α, dfaAcceptingPathCount M (M.step q_a e)) =
      ∑ q_b : Q, dfaAcceptingPathCount M q_b * dfaEdgeCount M q_a q_b := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun e : α ↦ M.step q_a e)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q_b _ ↦ ?_
    rw [Finset.sum_congr rfl (fun e he ↦ by rw [(Finset.mem_filter.mp he).2]),
      Finset.sum_const, smul_eq_mul, mul_comm, dfaEdgeCount_def]
  rw [hfib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q_a)]
  have hself : dfaEdgeCount M q_a q_a = 0 := by
    rw [dfaEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun e _ ↦ M.step_ne_self_of_finite_accepts_of_isUseful hfin hq e
  rw [hself, mul_zero, zero_add]

private noncomputable def dfaUniformStep {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) (e : α) : Option {q : Q // M.IsUseful q} :=
  @dite _ (M.IsUseful (M.step q.1 e)) (Classical.propDecidable _)
    (fun h ↦ some ⟨M.step q.1 e, h⟩) (fun _ ↦ none)

private noncomputable def dfaUniformTransProb {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) (e : α) : ℝ :=
  (dfaAcceptingPathCount M (M.step q.1 e) : ℝ) / (dfaAcceptingPathCount M q.1 : ℝ)

private noncomputable def dfaUniformFinalProb {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) : ℝ :=
  (@ite ℝ (q.1 ∈ M.accept) (Classical.propDecidable _) 1 0) / (dfaAcceptingPathCount M q.1 : ℝ)

private lemma dfaUniformTransProb_nonneg {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) (e : α) : 0 ≤ dfaUniformTransProb M q e :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma dfaUniformTransProb_none {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) (e : α) (h : dfaUniformStep M q e = none) :
    dfaUniformTransProb M q e = 0 := by
  have hnot_use : ¬ M.IsUseful (M.step q.1 e) := fun huse ↦ by
    dsimp [dfaUniformStep] at h; rw [dite_eq_left huse] at h; simp at h
  obtain ⟨hreach, _⟩ := (M.isUseful_iff q.1).mp q.2
  have hnot_can : ¬ M.CanAccept (M.step q.1 e) := fun hcan ↦
    hnot_use (M.isUseful_step_of_canAccept hreach hcan)
  simp [dfaUniformTransProb, dfaAcceptingPathCount_eq_zero_of_not_canAccept hnot_can]

private lemma dfaUniformFinalProb_nonneg {α Q : Type*} (M : DFA α Q)
    (q : {q : Q // M.IsUseful q}) : 0 ≤ dfaUniformFinalProb M q := by
  dsimp [dfaUniformFinalProb]; refine div_nonneg ?_ (Nat.cast_nonneg _); split_ifs <;> norm_num

private lemma dfaUniformSum_eq_one {α Q : Type*} [Fintype α] {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) (q : {q : Q // M.IsUseful q}) :
    dfaUniformFinalProb M q + ∑ e : α, dfaUniformTransProb M q e = 1 := by
  have hpos : (0 : ℝ) < (dfaAcceptingPathCount M q.1 : ℝ) :=
    Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin q.2)
  obtain ⟨hreach, _⟩ := (M.isUseful_iff q.1).mp q.2
  have hrec := congrArg (fun k : ℕ ↦ (k : ℝ))
    (dfaAcceptingPathCount_eq_ite_add_sum_step hfin hreach)
  push_cast at hrec
  dsimp [dfaUniformFinalProb, dfaUniformTransProb]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, ← hrec, mul_inv_cancel₀ (ne_of_gt hpos)]

/-- Canonical deterministic probabilistic finite automaton (`DPFA`) on the useful states of a
finite-language `DFA` `M` accepting a nonempty language: starts at `M.start` (`I(q_1) = 1`),
transitions with probability `π_b / π_a`, and halts with probability `χ_F(q_a) / π_a`. -/
noncomputable def dfaUniformDPFA {α Q : Type*} [Fintype α] [Fintype Q]
    (M : DFA α Q) (hfin : (M.accepts : Set (List α)).Finite)
    (hne : (M.accepts : Set (List α)).Nonempty) :
    Automata.PFA α {q : Q // M.IsUseful q} :=
  Automata.PFA.ofDet (dfaUniformStep M) ⟨M.start, (M.isUseful_start_iff).mpr hne⟩
    (dfaUniformTransProb M) (dfaUniformFinalProb M) (dfaUniformTransProb_nonneg M)
    (dfaUniformTransProb_none M) (dfaUniformFinalProb_nonneg M) (dfaUniformSum_eq_one hfin)

/-- `dfaUniformDPFA M hfin hne` is a deterministic probabilistic finite automaton (`IsDPFA`). -/
theorem isDPFA_dfaUniformDPFA {α Q : Type*} [Fintype α] [Fintype Q]
    (M : DFA α Q) (hfin : (M.accepts : Set (List α)).Finite)
    (hne : (M.accepts : Set (List α)).Nonempty) :
    (dfaUniformDPFA M hfin hne).IsDPFA :=
  Automata.PFA.isDPFA_ofDet _ _ _ _ _ _ _ _

private lemma isUseful_evalFrom_of_canAccept {α Q : Type*} {M : DFA α Q}
    (q : {q : Q // M.IsUseful q}) {w : List α} (hcan : M.CanAccept (M.evalFrom q.1 w)) :
    M.IsUseful (M.evalFrom q.1 w) :=
  (M.isUseful_iff _).mpr ⟨((M.isUseful_iff q.1).mp q.2).1.evalFrom w, hcan⟩

private lemma dfaUniformStep_evalOpt_and_prefixProd {α Q : Type*} {M : DFA α Q}
    (hfin : (M.accepts : Set (List α)).Finite) :
    ∀ (w : List α) (q : {q : Q // M.IsUseful q}) (hcan : M.CanAccept (M.evalFrom q.1 w)),
      Automata.PFA.evalOpt (dfaUniformStep M) q w =
          some ⟨M.evalFrom q.1 w, isUseful_evalFrom_of_canAccept q hcan⟩ ∧
        Automata.PFA.detPrefixProd (dfaUniformStep M) (dfaUniformTransProb M) q w =
          (dfaAcceptingPathCount M (M.evalFrom q.1 w) : ℝ) / (dfaAcceptingPathCount M q.1 : ℝ)
  | [], q, _ => by
    have hpos : (dfaAcceptingPathCount M q.1 : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin q.2))
    exact ⟨by simp, by simp [div_self hpos]⟩
  | e :: x, q, hcan => by
    have hcan₁ : M.CanAccept (M.step q.1 e) := DFA.CanAccept.of_evalFrom hcan
    have huse₁ : M.IsUseful (M.step q.1 e) :=
      M.isUseful_step_of_canAccept ((M.isUseful_iff q.1).mp q.2).1 hcan₁
    let q₁ : {r : Q // M.IsUseful r} := ⟨M.step q.1 e, huse₁⟩
    have hstep : dfaUniformStep M q e = some q₁ := dite_eq_left huse₁
    obtain ⟨heval, hprod⟩ := dfaUniformStep_evalOpt_and_prefixProd hfin x q₁ hcan
    refine ⟨?_, ?_⟩
    · simp only [Automata.PFA.evalOpt_cons, hstep, Option.bind_some]; exact heval
    · rw [Automata.PFA.detPrefixProd_cons_some (dfaUniformTransProb M) hstep x, hprod]
      dsimp [dfaUniformTransProb, q₁]
      have hnz₁ : (dfaAcceptingPathCount M (M.step q.1 e) : ℝ) ≠ 0 :=
        ne_of_gt (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin huse₁))
      exact div_mul_div_cancel₀' hnz₁ _ _

private lemma dfaUniformStep_evalOpt_some_val {α Q : Type*} {M : DFA α Q} :
    ∀ {w : List α} {q r : {q : Q // M.IsUseful q}},
      Automata.PFA.evalOpt (dfaUniformStep M) q w = some r → r.1 = M.evalFrom q.1 w
  | [], _, _, hw => by
    simp only [Automata.PFA.evalOpt_nil, Option.some.injEq] at hw
    exact congrArg Subtype.val hw.symm
  | e :: x, q, _, hw => by
    by_cases huse : M.IsUseful (M.step q.1 e)
    · have hstep : dfaUniformStep M q e = some ⟨M.step q.1 e, huse⟩ := dite_eq_left huse
      simp only [Automata.PFA.evalOpt_cons, hstep, Option.bind_some] at hw
      exact dfaUniformStep_evalOpt_some_val (w := x) hw
    · have hstep : dfaUniformStep M q e = none := dite_eq_right huse
      simp [hstep] at hw

/-- Every state in `dfaUniformDPFA M hfin hne` is useful (`Automata.PFA.IsUseful`). -/
theorem forall_isUseful_dfaUniformDPFA {α Q : Type*} [Fintype α] [Fintype Q]
    (M : DFA α Q) (hfin : (M.accepts : Set (List α)).Finite)
    (hne : (M.accepts : Set (List α)).Nonempty) :
    ∀ q : {q : Q // M.IsUseful q}, (dfaUniformDPFA M hfin hne).IsUseful q := by
  intro q
  obtain ⟨hreach_q, hcan_q⟩ := (M.isUseful_iff q.1).mp q.2
  obtain ⟨u, hu⟩ := (M.isReachable_iff q.1).mp hreach_q
  obtain ⟨v, hv⟩ := (M.canAccept_iff q.1).mp hcan_q
  let q₀ : {r : Q // M.IsUseful r} := ⟨M.start, (M.isUseful_start_iff).mpr hne⟩
  have hcan_u : M.CanAccept (M.evalFrom q₀.1 u) := by
    change M.CanAccept (M.eval u); rw [hu]; exact hcan_q
  obtain ⟨heval_u, hprod_u⟩ := dfaUniformStep_evalOpt_and_prefixProd hfin u q₀ hcan_u
  have hq_eq : (⟨M.evalFrom q₀.1 u, isUseful_evalFrom_of_canAccept q₀ hcan_u⟩ :
      {r : Q // M.IsUseful r}) = q := Subtype.ext hu
  rw [hq_eq] at heval_u
  have hcan_v : M.CanAccept (M.evalFrom q.1 v) := M.canAccept_of_mem_accept hv
  obtain ⟨heval_v, hprod_v⟩ := dfaUniformStep_evalOpt_and_prefixProd hfin v q hcan_v
  let r : {s : Q // M.IsUseful s} := ⟨M.evalFrom q.1 v, isUseful_evalFrom_of_canAccept q hcan_v⟩
  have hpu : 0 < Automata.PFA.detPrefixProd (dfaUniformStep M) (dfaUniformTransProb M) q₀ u := by
    rw [hprod_u]
    exact div_pos (Nat.cast_pos.mpr
        (dfaAcceptingPathCount_pos_of_isUseful hfin (isUseful_evalFrom_of_canAccept q₀ hcan_u)))
      (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin q₀.2))
  have hpv : 0 < Automata.PFA.detPrefixProd (dfaUniformStep M) (dfaUniformTransProb M) q v := by
    rw [hprod_v]
    exact div_pos (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin r.2))
      (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin q.2))
  have hfr : 0 < dfaUniformFinalProb M r := by
    dsimp [dfaUniformFinalProb, r]; rw [ite_eq_left hv]
    exact div_pos one_pos (Nat.cast_pos.mpr (dfaAcceptingPathCount_pos_of_isUseful hfin r.2))
  exact Automata.PFA.isUseful_ofDet_of_evalOpt heval_u heval_v hpu hpv hfr

/-- `dfaUniformDPFA M hfin hne` is consistent (`∑' w, wordProb w = 1`). -/
theorem isConsistent_dfaUniformDPFA {α Q : Type*} [Fintype α] [Fintype Q]
    (M : DFA α Q) (hfin : (M.accepts : Set (List α)).Finite)
    (hne : (M.accepts : Set (List α)).Nonempty) :
    (dfaUniformDPFA M hfin hne).IsConsistent :=
  Automata.PFA.isConsistent_of_forall_isUseful (forall_isUseful_dfaUniformDPFA M hfin hne)

/-- Uniform generation for finite-language DFAs: `dfaUniformDPFA M hfin hne` generates every
accepted word `w ∈ M.accepts` with probability `1 / |L|` and assigns probability `0` to all
rejected words, via the telescoping path product `(π_{s_2} / π_1) ⋯ (1 / π_{s_t}) = 1 / |L|`. -/
theorem dfaUniformDPFA_wordProb {α Q : Type*} [Fintype α] [Fintype Q]
    (M : DFA α Q) (hfin : (M.accepts : Set (List α)).Finite)
    (hne : (M.accepts : Set (List α)).Nonempty) (w : List α) :
    (dfaUniformDPFA M hfin hne).wordProb w =
      @ite ℝ (w ∈ M.accepts) (Classical.propDecidable _)
        (1 / (Nat.card {u : List α // u ∈ M.accepts} : ℝ)) 0 := by
  let q₀ : {q : Q // M.IsUseful q} := ⟨M.start, (M.isUseful_start_iff).mpr hne⟩
  rw [dfaUniformDPFA, Automata.PFA.wordProb_ofDet]
  by_cases hw : w ∈ M.accepts
  · rw [ite_eq_left hw]
    have hacc : M.evalFrom q₀.1 w ∈ M.accept := hw
    have hcan : M.CanAccept (M.evalFrom q₀.1 w) := M.canAccept_of_mem_accept hacc
    obtain ⟨heval, hprod⟩ := dfaUniformStep_evalOpt_and_prefixProd hfin w q₀ hcan
    rw [Automata.PFA.detWordWeight_eq_detPrefixProd_mul_finalProb _ _ heval, hprod]
    dsimp [dfaUniformFinalProb]; rw [ite_eq_left hacc]
    have hnz_end : (dfaAcceptingPathCount M (M.evalFrom q₀.1 w) : ℝ) ≠ 0 :=
      ne_of_gt (Nat.cast_pos.mpr
        (dfaAcceptingPathCount_pos_of_isUseful hfin (isUseful_evalFrom_of_canAccept q₀ hcan)))
    rw [div_mul_div_cancel₀' hnz_end]
    change 1 / (dfaAcceptingPathCount M M.start : ℝ) =
      1 / (Nat.card {u : List α // u ∈ M.accepts} : ℝ)
    rw [dfaAcceptingPathCount_start]
  · rw [ite_eq_right hw]
    cases heval : Automata.PFA.evalOpt (dfaUniformStep M) q₀ w with
    | none => exact Automata.PFA.detWordWeight_eq_zero_of_evalOpt_none _ _ heval
    | some r =>
      rw [Automata.PFA.detWordWeight_eq_detPrefixProd_mul_finalProb _ _ heval]
      have hnot_acc : r.1 ∉ M.accept := by rw [dfaUniformStep_evalOpt_some_val heval]; exact hw
      have hf0 : dfaUniformFinalProb M r = 0 := by
        dsimp [dfaUniformFinalProb]; rw [ite_eq_right hnot_acc, zero_div]
      rw [hf0, mul_zero]

end AcceptingPathsAndUniformDPFA

section SymmetricGroupPathCounts

/-- In `symmMinimalDFA n`, any word transition valid from `(i + 1).castSucc` (`e.1.2 > i + 1`)
takes the exact same target state from `i.castSucc` (`e.1.2 > i`). -/
theorem symmMinimalDFA_step_castSucc_eq_of_lt {n : ℕ} {i : Fin n} (h : i.val + 1 < n)
    {e : TranspIndex n} (he : (⟨i.val + 1, h⟩ : Fin n) < e.1.2) :
    (symmMinimalDFA n).step i.castSucc e =
      (symmMinimalDFA n).step (⟨i.val + 1, h⟩ : Fin n).castSucc e := by
  have hi : i.val < e.1.2.val := Nat.lt_trans (Nat.lt_succ_self i.val) he
  have hi1 : (⟨i.val + 1, h⟩ : Fin n).val < e.1.2.val := he
  rw [symmMinimalDFA_step_of_lt hi, symmMinimalDFA_step_of_lt hi1]

private lemma symmStepInv_cons_some {n : ℕ} {i : Fin n} (h : i.val + 1 < n)
    {e : TranspIndex n} {w : List (TranspIndex n)}
    (hu : e :: w ∈ (symmMinimalDFA n).acceptsFrom i.castSucc) (he : e.1.2.val = i.val + 1) :
    w ∈ (symmMinimalDFA n).acceptsFrom (⟨i.val + 1, h⟩ : Fin n).castSucc := by
  have hstep : (symmMinimalDFA n).step i.castSucc e = (⟨i.val + 1, h⟩ : Fin n).castSucc := by
    rw [symmMinimalDFA_step_of_lt (show i.val < e.1.2.val by omega)]; exact Fin.ext he
  rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, hstep, ← DFA.mem_acceptsFrom] at hu
  exact hu

private lemma symmStepInv_cons_none {n : ℕ} {i : Fin n} (h : i.val + 1 < n)
    {e : TranspIndex n} {w : List (TranspIndex n)}
    (hu : e :: w ∈ (symmMinimalDFA n).acceptsFrom i.castSucc) (he : e.1.2.val ≠ i.val + 1) :
    e :: w ∈ (symmMinimalDFA n).acceptsFrom (⟨i.val + 1, h⟩ : Fin n).castSucc := by
  obtain ⟨hgt, hpair⟩ := (mem_symmMinimalDFA_acceptsFrom_castSucc_iff i).mp hu
  have he_gt : i.val < e.1.2.val := hgt e List.mem_cons_self
  have he_gt1 : (⟨i.val + 1, h⟩ : Fin n) < e.1.2 := by change i.val + 1 < e.1.2.val; omega
  refine (mem_symmMinimalDFA_acceptsFrom_castSucc_iff ⟨i.val + 1, h⟩).mpr ⟨?_, hpair⟩
  intro e' he'
  rcases List.mem_cons.mp he' with rfl | hw_mem
  · exact he_gt1
  · exact lt_trans he_gt1 ((List.pairwise_cons.mp hpair).1 e' hw_mem)

/-- Explicit `(a_0 + 1)`-to-one step correspondence for `symmMinimalDFA n`: accepting words from
`i.castSucc` (`1`-indexed `a_0 = i + 1`) correspond bijectively to `Option (Fin (i + 1))` paired
with accepting words from `(i + 1).castSucc` (`none` keeps `w`; `some x` prepends `(x, i + 1)`). -/
def symmAcceptsFromStepEquiv {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    Option (Fin (i.val + 1)) ×
      {w : List (TranspIndex n) //
        w ∈ (symmMinimalDFA n).acceptsFrom (⟨i.val + 1, h⟩ : Fin n).castSucc} ≃
    {w : List (TranspIndex n) // w ∈ (symmMinimalDFA n).acceptsFrom i.castSucc} where
  toFun
    | (none, ⟨w, hw⟩) =>
      ⟨w, by
        obtain ⟨hgt, hpair⟩ := (mem_symmMinimalDFA_acceptsFrom_castSucc_iff _).mp hw
        exact (mem_symmMinimalDFA_acceptsFrom_castSucc_iff i).mpr
          ⟨fun e he ↦ lt_trans (show i < ⟨i.val + 1, h⟩ from Nat.lt_succ_self i.val) (hgt e he),
            hpair⟩⟩
    | (some x, ⟨w, hw⟩) =>
      let σ : TranspIndex n := ⟨(⟨x.val, lt_trans x.isLt h⟩, ⟨i.val + 1, h⟩), x.isLt⟩
      ⟨σ :: w, by
        rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons,
          symmMinimalDFA_step_of_lt (show i.val < σ.1.2.val from Nat.lt_succ_self i.val)]
        exact hw⟩
  invFun
    | ⟨[], _⟩ =>
      (none, ⟨[], (mem_symmMinimalDFA_acceptsFrom_castSucc_iff ⟨i.val + 1, h⟩).mpr
        ⟨by simp, List.Pairwise.nil⟩⟩)
    | ⟨e :: w, hu⟩ =>
      if he : e.1.2.val = i.val + 1 then
        (some ⟨e.1.1.val, he ▸ e.2⟩, ⟨w, symmStepInv_cons_some h hu he⟩)
      else
        (none, ⟨e :: w, symmStepInv_cons_none h hu he⟩)
  left_inv
    | (none, ⟨[], _⟩) => rfl
    | (none, ⟨e :: w, hw⟩) => by
      obtain ⟨hgt, _⟩ := (mem_symmMinimalDFA_acceptsFrom_castSucc_iff ⟨i.val + 1, h⟩).mp hw
      have hne : e.1.2.val ≠ i.val + 1 := ne_of_gt (hgt e List.mem_cons_self)
      dsimp only; rw [dite_eq_right hne]
    | (some _, ⟨_, _⟩) => by dsimp only; rw [dite_eq_left rfl]
  right_inv
    | ⟨[], _⟩ => rfl
    | ⟨e :: w, _⟩ => by
      dsimp only
      by_cases he : e.1.2.val = i.val + 1
      · rw [dite_eq_left he]
        exact Subtype.ext (congrArg (· :: w)
          (Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext he.symm))))
      · rw [dite_eq_right he]

/-- Multiplicative recurrence for accepting path counts in `symmMinimalDFA n`:
`π_{a_0} = (a_0 + 1) π_{a_0 + 1}` (0-indexed `π_i = (i + 2) π_{i + 1}`). -/
theorem dfaAcceptingPathCount_symmMinimalDFA_succ_mul {n : ℕ} {i : Fin n} (h : i.val + 1 < n) :
    dfaAcceptingPathCount (symmMinimalDFA n) i.castSucc =
      (i.val + 2) *
        dfaAcceptingPathCount (symmMinimalDFA n) (⟨i.val + 1, h⟩ : Fin n).castSucc := by
  rw [dfaAcceptingPathCount_def, dfaAcceptingPathCount_def,
    ← Nat.card_congr (symmAcceptsFromStepEquiv h), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_option, Fintype.card_fin]

/-- Accepting path count formula in `symmMinimalDFA n`: for every state `i : Fin n` (`1`-indexed
`a = i + 1` with `1 ≤ a ≤ n`), `π_a = n! / a!` (`n.factorial / (i.val + 1).factorial`). -/
theorem dfaAcceptingPathCount_symmMinimalDFA {n : ℕ} (i : Fin n) :
    dfaAcceptingPathCount (symmMinimalDFA n) i.castSucc =
      n.factorial / (i.val + 1).factorial := by
  have hind : ∀ k : ℕ, (hk : k < n) →
      dfaAcceptingPathCount (symmMinimalDFA n) (⟨k, hk⟩ : Fin n).castSucc =
        n.factorial / (k + 1).factorial := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hstart : (⟨0, hk⟩ : Fin n).castSucc = (symmMinimalDFA n).start := by
        rw [symmMinimalDFA_start]; rfl
      rw [hstart, dfaAcceptingPathCount_start]
      simp_rw [← symmCanonicalLanguage_def]
      rw [Nat.card_eq_fintype_card, card_symmCanonicalWord (by omega)]; simp
    | succ k ih =>
      intro hk
      have hk0 : k < n := Nat.lt_of_succ_lt hk
      have hrec := dfaAcceptingPathCount_symmMinimalDFA_succ_mul (i := ⟨k, hk0⟩) hk
      rw [ih hk0] at hrec
      obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial (show k + 2 ≤ n by omega)
      have hdiv1 : n.factorial / (k + 1).factorial = (k + 2) * c := by
        have hmul : n.factorial = (k + 1).factorial * ((k + 2) * c) := by
          rw [hc, Nat.factorial_succ (k + 1)]; ring
        rw [hmul, Nat.mul_div_cancel_left _ (Nat.factorial_pos (k + 1))]
      have hdiv2 : n.factorial / (k + 2).factorial = c := by
        rw [hc, Nat.mul_div_cancel_left _ (Nat.factorial_pos (k + 2))]
      rw [hdiv1] at hrec; rw [hdiv2]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 2) hrec.symm
  exact hind i.val i.isLt

/-- At the non-useful trap state `Fin.last n`, `symmMinimalDFA n` has `0` accepting paths. -/
@[simp, grind =]
theorem dfaAcceptingPathCount_symmMinimalDFA_last (n : ℕ) :
    dfaAcceptingPathCount (symmMinimalDFA n) (Fin.last n) = 0 := by
  refine dfaAcceptingPathCount_eq_zero_of_not_canAccept ?_
  rw [DFA.canAccept_iff]
  rintro ⟨v, hv⟩
  rw [symmMinimalDFA_evalFrom_last, mem_symmMinimalDFA_accept_iff, Fin.val_last] at hv
  exact lt_irrefl n hv

end SymmetricGroupPathCounts

section SymmetricGroupDPFAAndUniformGeneration

private lemma natCast_factorial_div_eq {n k : ℕ} (hk : k ≤ n) :
    ((n.factorial / k.factorial : ℕ) : ℝ) = (n.factorial : ℝ) / (k.factorial : ℝ) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hk
  have hdiv : n.factorial / k.factorial = c := by
    rw [hc, Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]
  have hkc : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hdiv]
  have hcast : (n.factorial : ℝ) = (k.factorial : ℝ) * (c : ℝ) := by exact_mod_cast hc
  rw [hcast, mul_div_cancel_left₀ _ hkc]

/-- Factorial ratio identity `(n! / b!) / (n! / a!) = a! / b!` for `a, b : Fin n` (`1`-indexed
`a + 1, b + 1 ≤ n`), simplifying path-count ratios to `S_n` DPFA transition probabilities. -/
theorem symmFactorialRatio_eq {n : ℕ} (a b : Fin n) :
    ((n.factorial / (b.val + 1).factorial : ℕ) : ℝ) /
        ((n.factorial / (a.val + 1).factorial : ℕ) : ℝ) =
      ((a.val + 1).factorial : ℝ) / ((b.val + 1).factorial : ℝ) := by
  have hna : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have ha : ((a.val + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a.val + 1))
  have hb : ((b.val + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (b.val + 1))
  rw [natCast_factorial_div_eq (Nat.succ_le_of_lt b.isLt),
    natCast_factorial_div_eq (Nat.succ_le_of_lt a.isLt)]
  field_simp

/-- Halting ratio identity `1 / (n! / a!) = a! / n!` for `a : Fin n`. -/
theorem symmFactorialHaltRatio_eq {n : ℕ} (a : Fin n) :
    (1 : ℝ) / ((n.factorial / (a.val + 1).factorial : ℕ) : ℝ) =
      ((a.val + 1).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [natCast_factorial_div_eq (Nat.succ_le_of_lt a.isLt), one_div_div]

private def symmDPFAStep (n : ℕ) (s : Fin n) (e : TranspIndex n) : Option (Fin n) :=
  if s < e.1.2 then some e.1.2 else none

private noncomputable def symmDPFATransProb (n : ℕ) (s : Fin n) (e : TranspIndex n) : ℝ :=
  if s < e.1.2 then ((s.val + 1).factorial : ℝ) / ((e.1.2.val + 1).factorial : ℝ) else 0

private noncomputable def symmDPFAFinalProb (n : ℕ) (s : Fin n) : ℝ :=
  ((s.val + 1).factorial : ℝ) / (n.factorial : ℝ)

private lemma symmDPFATransProb_eq_uniform {n : ℕ} (hn : 1 ≤ n) (s : Fin n) (e : TranspIndex n) :
    symmDPFATransProb n s e =
      dfaUniformTransProb (symmMinimalDFA n)
        ⟨s.castSucc, (symmMinimalDFA_isUseful_iff hn s.castSucc).mpr s.isLt⟩ e := by
  dsimp [symmDPFATransProb, dfaUniformTransProb]
  by_cases hlt : s < e.1.2
  · have hlt_val : s.castSucc.val < e.1.2.val := hlt
    rw [ite_eq_left hlt, symmMinimalDFA_step_of_lt hlt_val, dfaAcceptingPathCount_symmMinimalDFA,
      dfaAcceptingPathCount_symmMinimalDFA, symmFactorialRatio_eq]
  · have hle_val : e.1.2.val ≤ s.castSucc.val := not_lt.mp hlt
    rw [ite_eq_right hlt, symmMinimalDFA_step_of_le hle_val,
      dfaAcceptingPathCount_symmMinimalDFA_last, Nat.cast_zero, zero_div]

private lemma symmDPFAFinalProb_eq_uniform {n : ℕ} (hn : 1 ≤ n) (s : Fin n) :
    symmDPFAFinalProb n s =
      dfaUniformFinalProb (symmMinimalDFA n)
        ⟨s.castSucc, (symmMinimalDFA_isUseful_iff hn s.castSucc).mpr s.isLt⟩ := by
  dsimp [symmDPFAFinalProb, dfaUniformFinalProb]
  rw [ite_eq_left (mem_symmMinimalDFA_accept_iff.mpr s.isLt),
    dfaAcceptingPathCount_symmMinimalDFA, symmFactorialHaltRatio_eq]

private lemma symmDPFATransProb_nonneg (n : ℕ) (s : Fin n) (e : TranspIndex n) :
    0 ≤ symmDPFATransProb n s e := by
  dsimp [symmDPFATransProb]
  split_ifs; exacts [div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), le_rfl]

private lemma symmDPFATransProb_none (n : ℕ) (s : Fin n) (e : TranspIndex n)
    (h : symmDPFAStep n s e = none) : symmDPFATransProb n s e = 0 := by
  dsimp [symmDPFAStep, symmDPFATransProb] at h ⊢; split_ifs at h ⊢; rfl

private lemma symmDPFAFinalProb_nonneg (n : ℕ) (s : Fin n) :
    0 ≤ symmDPFAFinalProb n s :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma symmDPFASum_eq_one {n : ℕ} (hn : 1 ≤ n) (s : Fin n) :
    symmDPFAFinalProb n s + ∑ e : TranspIndex n, symmDPFATransProb n s e = 1 := by
  have hfin : ((symmMinimalDFA n).accepts : Set (List (TranspIndex n))).Finite := by
    rw [← symmCanonicalLanguage_def]; exact finite_symmCanonicalLanguage n
  rw [symmDPFAFinalProb_eq_uniform hn s]
  simp_rw [symmDPFATransProb_eq_uniform hn s]
  exact dfaUniformSum_eq_one hfin
    ⟨s.castSucc, (symmMinimalDFA_isUseful_iff hn s.castSucc).mpr s.isLt⟩

/-- The canonical deterministic probabilistic finite automaton (`DPFA`) on `Fin n` (`1 ≤ n`) for
the symmetric group `S_n`, starting at `0`, transitioning from `s` on `e = (i, j)` (`s < j`) to
`j` with probability `(s + 1)! / (j + 1)!`, and halting at `s` with probability
`(s + 1)! / n!`. -/
noncomputable def symmDPFA (n : ℕ) (hn : 1 ≤ n) : Automata.PFA (TranspIndex n) (Fin n) :=
  Automata.PFA.ofDet (symmDPFAStep n) ⟨0, hn⟩ (symmDPFATransProb n) (symmDPFAFinalProb n)
    (symmDPFATransProb_nonneg n) (symmDPFATransProb_none n) (symmDPFAFinalProb_nonneg n)
    (symmDPFASum_eq_one hn)

/-- `symmDPFA n hn` is a deterministic probabilistic finite automaton (`IsDPFA`). -/
theorem isDPFA_symmDPFA (n : ℕ) (hn : 1 ≤ n) : (symmDPFA n hn).IsDPFA :=
  Automata.PFA.isDPFA_ofDet _ _ _ _ _ _ _ _

/-- Initial probability of `symmDPFA n hn` at state `0` equals `1`. -/
@[simp, grind =]
theorem symmDPFA_init_self (n : ℕ) (hn : 1 ≤ n) : (symmDPFA n hn).init ⟨0, hn⟩ = 1 :=
  Automata.PFA.init_ofDet_self

/-- Initial probability of `symmDPFA n hn` at any state `q ≠ 0` equals `0`. -/
theorem symmDPFA_init_of_ne {n : ℕ} (hn : 1 ≤ n) {q : Fin n} (hq : q ≠ ⟨0, hn⟩) :
    (symmDPFA n hn).init q = 0 :=
  Automata.PFA.init_ofDet_of_ne hq

/-- Halting probability of `symmDPFA n hn` at state `s` equals `(s + 1)! / n!`. -/
@[simp, grind =]
theorem symmDPFA_final (n : ℕ) (hn : 1 ≤ n) (s : Fin n) :
    (symmDPFA n hn).final s = ((s.val + 1).factorial : ℝ) / (n.factorial : ℝ) := by
  rw [symmDPFA, Automata.PFA.final_ofDet]; rfl

/-- Transition probability of `symmDPFA n hn` from `s` on `e = (i, j)` to `j` (`s < j`) equals
`(s + 1)! / (j + 1)!`. -/
theorem symmDPFA_trans_of_lt {n : ℕ} (hn : 1 ≤ n) {s : Fin n} {e : TranspIndex n}
    (hlt : s < e.1.2) :
    (symmDPFA n hn).trans s e e.1.2 =
      ((s.val + 1).factorial : ℝ) / ((e.1.2.val + 1).factorial : ℝ) := by
  have hstep : symmDPFAStep n s e = some e.1.2 := ite_eq_left hlt
  rw [symmDPFA, Automata.PFA.trans_ofDet_eq_some hstep]
  exact ite_eq_left hlt

/-- Transition probability of `symmDPFA n hn` from `s` on `e` to `q` vanishes whenever `e.1.2 ≤ s`
or `q ≠ e.1.2`. -/
theorem symmDPFA_trans_eq_zero {n : ℕ} (hn : 1 ≤ n) {s q : Fin n} {e : TranspIndex n}
    (h : ¬ s < e.1.2 ∨ q ≠ e.1.2) : (symmDPFA n hn).trans s e q = 0 := by
  rcases h with hle | hne
  · exact Automata.PFA.trans_ofDet_eq_none (ite_eq_right hle)
  · refine (symmDPFA n hn).trans_eq_zero_of_not_delta s e q ?_
    rw [symmDPFA, Automata.PFA.delta_ofDet]
    intro hstep
    by_cases hlt : s < e.1.2
    · rw [show symmDPFAStep n s e = some e.1.2 from ite_eq_left hlt, Option.some.injEq] at hstep
      exact hne hstep.symm
    · rw [show symmDPFAStep n s e = none from ite_eq_right hlt] at hstep
      cases hstep

/-- Every state `s : Fin n` of `symmDPFA n hn` is useful (`Automata.PFA.IsUseful`). -/
theorem forall_isUseful_symmDPFA (n : ℕ) (hn : 1 ≤ n) :
    ∀ s : Fin n, (symmDPFA n hn).IsUseful s := by
  intro s
  have hf : 0 < symmDPFAFinalProb n s :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
  by_cases hs0 : s.val = 0
  · have hseq : s = ⟨0, hn⟩ := Fin.ext hs0
    subst hseq
    exact Automata.PFA.isUseful_ofDet_of_evalOpt (u := []) (v := [])
      (Automata.PFA.evalOpt_nil _ _) (Automata.PFA.evalOpt_nil _ _) (by simp) (by simp) hf
  · have hpos : (⟨0, hn⟩ : Fin n) < s := Nat.pos_of_ne_zero hs0
    let e : TranspIndex n := ⟨(⟨0, hn⟩, s), hpos⟩
    have hstep : symmDPFAStep n ⟨0, hn⟩ e = some s := ite_eq_left hpos
    have hpu : 0 < Automata.PFA.detPrefixProd (symmDPFAStep n) (symmDPFATransProb n)
        ⟨0, hn⟩ [e] := by
      rw [Automata.PFA.detPrefixProd_cons_some (symmDPFATransProb n) hstep [],
        Automata.PFA.detPrefixProd_nil, mul_one]
      dsimp [symmDPFATransProb]; rw [ite_eq_left hpos]
      exact div_pos (Nat.cast_pos.mpr (Nat.factorial_pos 1))
        (Nat.cast_pos.mpr (Nat.factorial_pos (s.val + 1)))
    exact Automata.PFA.isUseful_ofDet_of_evalOpt (u := [e]) (v := [])
      (by simp [hstep]) (Automata.PFA.evalOpt_nil _ _) hpu (by simp) hf

/-- `symmDPFA n hn` is consistent (`∑' w, (symmDPFA n hn).wordProb w = 1`). -/
theorem isConsistent_symmDPFA (n : ℕ) (hn : 1 ≤ n) : (symmDPFA n hn).IsConsistent :=
  Automata.PFA.isConsistent_of_forall_isUseful (forall_isUseful_symmDPFA n hn)

private lemma symmDPFA_detWordWeight_eq_uniform {n : ℕ} (hn : 1 ≤ n) :
    ∀ (w : List (TranspIndex n)) (s : Fin n),
      Automata.PFA.detWordWeight (symmDPFAStep n) (symmDPFATransProb n) (symmDPFAFinalProb n) s w =
        Automata.PFA.detWordWeight (dfaUniformStep (symmMinimalDFA n))
          (dfaUniformTransProb (symmMinimalDFA n)) (dfaUniformFinalProb (symmMinimalDFA n))
          ⟨s.castSucc, (symmMinimalDFA_isUseful_iff hn s.castSucc).mpr s.isLt⟩ w
  | [], s => by simp only [Automata.PFA.detWordWeight_nil]; exact symmDPFAFinalProb_eq_uniform hn s
  | e :: x, s => by
    let sU : {q : Fin (n + 1) // (symmMinimalDFA n).IsUseful q} :=
      ⟨s.castSucc, (symmMinimalDFA_isUseful_iff hn s.castSucc).mpr s.isLt⟩
    by_cases hlt : s < e.1.2
    · have hstep1 : symmDPFAStep n s e = some e.1.2 := ite_eq_left hlt
      have hlt_val : sU.1.val < e.1.2.val := hlt
      have huse2 : (symmMinimalDFA n).IsUseful ((symmMinimalDFA n).step sU.1 e) := by
        rw [symmMinimalDFA_step_of_lt hlt_val, symmMinimalDFA_isUseful_iff hn]; exact e.1.2.isLt
      have hstep2 : dfaUniformStep (symmMinimalDFA n) sU e =
          some ⟨(symmMinimalDFA n).step sU.1 e, huse2⟩ := dite_eq_left huse2
      have htarget : (⟨(symmMinimalDFA n).step sU.1 e, huse2⟩ :
          {q : Fin (n + 1) // (symmMinimalDFA n).IsUseful q}) =
          ⟨e.1.2.castSucc, (symmMinimalDFA_isUseful_iff hn e.1.2.castSucc).mpr e.1.2.isLt⟩ :=
        Subtype.ext (symmMinimalDFA_step_of_lt hlt_val)
      rw [Automata.PFA.detWordWeight_cons_some _ _ hstep1 x,
        Automata.PFA.detWordWeight_cons_some _ _ hstep2 x, htarget,
        symmDPFATransProb_eq_uniform hn s e, symmDPFA_detWordWeight_eq_uniform hn x e.1.2]
    · have hstep1 : symmDPFAStep n s e = none := ite_eq_right hlt
      have hle_val : e.1.2.val ≤ sU.1.val := not_lt.mp hlt
      have hnot_use2 : ¬ (symmMinimalDFA n).IsUseful ((symmMinimalDFA n).step sU.1 e) := by
        rw [symmMinimalDFA_step_of_le hle_val, symmMinimalDFA_isUseful_iff hn]; simp
      have hstep2 : dfaUniformStep (symmMinimalDFA n) sU e = none := dite_eq_right hnot_use2
      rw [Automata.PFA.detWordWeight_cons_none _ _ hstep1 x,
        Automata.PFA.detWordWeight_cons_none _ _ hstep2 x]

/-- Word probability formula for `symmDPFA n hn` (`1 ≤ n`): every canonical word
`w ∈ symmCanonicalLanguage n` is generated with probability `1 / n!`, and every non-canonical word
has probability `0`. -/
theorem symmDPFA_wordProb {n : ℕ} (hn : 1 ≤ n) (w : List (TranspIndex n)) :
    (symmDPFA n hn).wordProb w =
      @ite ℝ (w ∈ symmCanonicalLanguage n) (Classical.propDecidable _)
        (1 / (n.factorial : ℝ)) 0 := by
  have hfin : ((symmMinimalDFA n).accepts : Set (List (TranspIndex n))).Finite := by
    rw [← symmCanonicalLanguage_def]; exact finite_symmCanonicalLanguage n
  have hnil : ([] : List (TranspIndex n)) ∈ (symmMinimalDFA n).accepts := by
    rw [← symmCanonicalLanguage_def, mem_symmCanonicalLanguage_iff hn]; exact .nil
  have hne : ((symmMinimalDFA n).accepts : Set (List (TranspIndex n))).Nonempty := ⟨[], hnil⟩
  have hunif := dfaUniformDPFA_wordProb (symmMinimalDFA n) hfin hne w
  rw [symmDPFA, Automata.PFA.wordProb_ofDet, symmDPFA_detWordWeight_eq_uniform hn w ⟨0, hn⟩]
  have hstart : (⟨(⟨0, hn⟩ : Fin n).castSucc,
      (symmMinimalDFA_isUseful_iff hn _).mpr hn⟩ :
      {q : Fin (n + 1) // (symmMinimalDFA n).IsUseful q}) =
      ⟨(symmMinimalDFA n).start, ((symmMinimalDFA n).isUseful_start_iff).mpr hne⟩ := by
    apply Subtype.ext
    change (⟨0, hn⟩ : Fin n).castSucc = (symmMinimalDFA n).start; rw [symmMinimalDFA_start]; rfl
  rw [hstart, ← Automata.PFA.wordProb_ofDet]
  change (dfaUniformDPFA (symmMinimalDFA n) hfin hne).wordProb w = _
  rw [hunif]
  have hcard : Nat.card {u : List (TranspIndex n) // u ∈ (symmMinimalDFA n).accepts} =
      n.factorial := by
    simp_rw [← symmCanonicalLanguage_def]
    rw [Nat.card_eq_fintype_card, card_symmCanonicalWord hn]
  rw [hcard]
  by_cases hw : w ∈ symmCanonicalLanguage n
  · have hw' : w ∈ (symmMinimalDFA n).accepts := by rwa [← symmCanonicalLanguage_def]
    rw [ite_eq_left hw, ite_eq_left hw']
  · have hw' : w ∉ (symmMinimalDFA n).accepts := by rwa [← symmCanonicalLanguage_def]
    rw [ite_eq_right hw, ite_eq_right hw']

/-- Sequential transposition action `applyTranspSeq w`: applies the transpositions of
`w = [e_1, e_2, ..., e_t]` consecutively starting from `1` (`e_t ⋯ e_2 e_1`), modeling the
machinelike finite-state shuffling action. -/
def applyTranspSeq {n : ℕ} (w : List (TranspIndex n)) : Equiv.Perm (Fin n) :=
  w.foldl (fun π e ↦ transpToPerm e * π) 1

/-- Definitional unfolding of `applyTranspSeq`. -/
theorem applyTranspSeq_def {n : ℕ} (w : List (TranspIndex n)) :
    applyTranspSeq w = w.foldl (fun π e ↦ transpToPerm e * π) 1 := by rfl

@[simp, grind =]
theorem applyTranspSeq_nil {n : ℕ} : applyTranspSeq ([] : List (TranspIndex n)) = 1 := by rfl

private lemma foldl_mul_eq_reverse_prod {α G : Type*} [Group G] (φ : α → G) :
    ∀ (w : List α) (g : G), w.foldl (fun acc a ↦ φ a * acc) g = (w.reverse.map φ).prod * g
  | [], g => by simp
  | a :: u, g => by simp [List.foldl_cons, foldl_mul_eq_reverse_prod φ u (φ a * g), mul_assoc]

/-- Consecutive swap application `applyTranspSeq w` coincides with group evaluation `wordEval` on
the reversed word `posWord w.reverse` (`d(b(a(1))) = dba`). -/
theorem applyTranspSeq_eq_wordEval_reverse {n : ℕ} (w : List (TranspIndex n)) :
    applyTranspSeq w = wordEval transpToPerm (posWord w.reverse) := by
  rw [applyTranspSeq_def, foldl_mul_eq_reverse_prod, mul_one, wordEval_posWord]

/-- For any generator map `φ : α → G` into involutions (`∀ a, (φ a)⁻¹ = φ a`), evaluating
`posWord w.reverse` yields `(wordEval φ (posWord w))⁻¹`. -/
theorem wordEval_posWord_reverse_of_inv_eq {α G : Type*} [Group G] (φ : α → G)
    (hinv : ∀ a : α, (φ a)⁻¹ = φ a) (w : List α) :
    wordEval φ (posWord w.reverse) = (wordEval φ (posWord w))⁻¹ := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [List.reverse_cons, posWord_append, wordEval_append, ih, posWord_cons, posWord_nil,
      wordEval_cons, wordEval_nil, mul_one, Bool.cond_true, posWord_cons, wordEval_cons,
      Bool.cond_true, mul_inv_rev, hinv a]

/-- Reversing a transposition word inverts its evaluated permutation (`L_n⁻¹` presents
`S_n⁻¹ = S_n`). -/
theorem wordEval_posWord_reverse {n : ℕ} (w : List (TranspIndex n)) :
    wordEval transpToPerm (posWord w.reverse) = (wordEval transpToPerm (posWord w))⁻¹ :=
  wordEval_posWord_reverse_of_inv_eq transpToPerm (fun e ↦ by simp) w

/-- `applyTranspSeq w` evaluates to the inverse of `wordEval transpToPerm (posWord w)`. -/
theorem applyTranspSeq_eq_inv_wordEval {n : ℕ} (w : List (TranspIndex n)) :
    applyTranspSeq w = (wordEval transpToPerm (posWord w))⁻¹ :=
  (applyTranspSeq_eq_wordEval_reverse w).trans (wordEval_posWord_reverse w)

private lemma symmDPFA_wordEval_ite_eq_zero_of_ne {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n))
    {w : List (TranspIndex n)} (hw_ne : w ≠ ((symmCanonicalWordEquivPerm hn).symm σ).1) :
    (if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0) = 0 := by
  let wσ := (symmCanonicalWordEquivPerm hn).symm σ
  have hwσ_eval : wordEval transpToPerm (posWord wσ.1) = σ := by
    simpa only [symmCanonicalWordEquivPerm_apply] using
      (symmCanonicalWordEquivPerm hn).apply_symm_apply σ
  by_cases hmem : w ∈ symmCanonicalLanguage n
  · have hne_eval : wordEval transpToPerm (posWord w) ≠ σ := by
      intro heq
      have hsub : (⟨w, hmem⟩ : {u // u ∈ symmCanonicalLanguage n}) = wσ :=
        (symmCanonicalWordEquivPerm hn).injective
          (by rw [symmCanonicalWordEquivPerm_apply, heq, ← hwσ_eval,
                symmCanonicalWordEquivPerm_apply])
      exact hw_ne (congrArg Subtype.val hsub)
    exact ite_eq_right hne_eval
  · rw [symmDPFA_wordProb hn w, ite_eq_right hmem, ite_self]

/-- Summability of the fiber probability indicator of `symmDPFA n hn` under `wordEval`. -/
theorem summable_symmDPFA_wordEval_ite {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Summable (fun w : List (TranspIndex n) ↦
      if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0) := by
  classical
  refine summable_of_ne_finset_zero (s := {((symmCanonicalWordEquivPerm hn).symm σ).1}) ?_
  exact fun w hw ↦ symmDPFA_wordEval_ite_eq_zero_of_ne hn σ (by simpa using hw)

/-- Uniform permutation generation under the acceptor insight: for `1 ≤ n` and every permutation
`σ : Equiv.Perm (Fin n)`, the total probability of words generated by `symmDPFA n hn` that
evaluate via `wordEval` to `σ` equals `1 / n!`. -/
theorem symmDPFA_tsum_wordEval_eq {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∑' w : List (TranspIndex n),
      if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0) =
      1 / (n.factorial : ℝ) := by
  let wσ := (symmCanonicalWordEquivPerm hn).symm σ
  have hwσ_eval : wordEval transpToPerm (posWord wσ.1) = σ := by
    simpa only [symmCanonicalWordEquivPerm_apply] using
      (symmCanonicalWordEquivPerm hn).apply_symm_apply σ
  rw [tsum_eq_single wσ.1]
  · rw [ite_eq_left hwσ_eval, symmDPFA_wordProb hn wσ.1, ite_eq_left wσ.2]
  · exact fun w hw_ne ↦ symmDPFA_wordEval_ite_eq_zero_of_ne hn σ hw_ne

private lemma symmDPFA_applyTranspSeq_ite_eq_wordEval_inv {n : ℕ} (hn : 1 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    (fun w : List (TranspIndex n) ↦
      if applyTranspSeq w = σ then (symmDPFA n hn).wordProb w else 0) =
    fun w : List (TranspIndex n) ↦
      if wordEval transpToPerm (posWord w) = σ⁻¹ then (symmDPFA n hn).wordProb w else 0 := by
  funext w
  have hiff : applyTranspSeq w = σ ↔ wordEval transpToPerm (posWord w) = σ⁻¹ := by
    rw [applyTranspSeq_eq_inv_wordEval, inv_eq_iff_eq_inv]
  by_cases h : applyTranspSeq w = σ
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]

/-- Summability of the fiber probability indicator of `symmDPFA n hn` under `applyTranspSeq`. -/
theorem summable_symmDPFA_applyTranspSeq_ite {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Summable (fun w : List (TranspIndex n) ↦
      if applyTranspSeq w = σ then (symmDPFA n hn).wordProb w else 0) := by
  rw [symmDPFA_applyTranspSeq_ite_eq_wordEval_inv hn σ]
  exact summable_symmDPFA_wordEval_ite hn σ⁻¹

/-- Uniform permutation generation under the machinelike sequential-swap FSM insight (`L_n⁻¹`):
for `1 ≤ n` and every permutation `σ : Equiv.Perm (Fin n)`, the total probability that
`symmDPFA n hn` generates a transposition sequence whose consecutive application `applyTranspSeq`
equals `σ` is `1 / n!`. -/
theorem symmDPFA_tsum_applyTranspSeq_eq {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (∑' w : List (TranspIndex n),
      if applyTranspSeq w = σ then (symmDPFA n hn).wordProb w else 0) =
      1 / (n.factorial : ℝ) := by
  rw [symmDPFA_applyTranspSeq_ite_eq_wordEval_inv hn σ]
  exact symmDPFA_tsum_wordEval_eq hn σ⁻¹

/-- Explicit enumeration of the six transpositions `(0,1), (0,2), (1,2), (0,3), (1,3), (2,3)` of
`TranspIndex 4` (corresponding to `a, b, c, d, e, f` on `{0, 1, 2, 3}`). -/
def fin6ToTranspIndex4 : Fin 6 → TranspIndex 4
  | 0 => ⟨(0, 1), by decide⟩ | 1 => ⟨(0, 2), by decide⟩ | 2 => ⟨(1, 2), by decide⟩
  | 3 => ⟨(0, 3), by decide⟩ | 4 => ⟨(1, 3), by decide⟩ | 5 => ⟨(2, 3), by decide⟩

/-- Explicit `S_4` reversal and inversion identity on `[a, b, d]` (`[0, 1, 3]`) and `[d, b, a]`
(`[3, 1, 0]`): reversing `[a, b, d]` yields `[d, b, a]`, consecutive application `applyTranspSeq`
evaluates `dba = c[0, 1, 2, 3]`, and `dba = (abd)⁻¹`. -/
theorem s4_step3_abd_dba :
    let abd : List (TranspIndex 4) := ([0, 1, 3] : List (Fin 6)).map fin6ToTranspIndex4
    let dba : List (TranspIndex 4) := ([3, 1, 0] : List (Fin 6)).map fin6ToTranspIndex4
    ([0, 1, 3] : List (Fin 6)).reverse = [3, 1, 0] ∧
      applyTranspSeq abd = wordEval transpToPerm (posWord dba) ∧
      wordEval transpToPerm (posWord dba) = (wordEval transpToPerm (posWord abd))⁻¹ ∧
      wordEval transpToPerm (posWord dba) = c[0, 1, 2, 3] := by
  dsimp only
  have hrev : (([0, 1, 3] : List (Fin 6)).map fin6ToTranspIndex4).reverse =
      ([3, 1, 0] : List (Fin 6)).map fin6ToTranspIndex4 := rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [applyTranspSeq_eq_wordEval_reverse, hrev]
  · rw [← hrev, wordEval_posWord_reverse]
  · simp only [List.map, wordEval_posWord, transpToPerm_apply, fin6ToTranspIndex4,
      List.prod_cons, List.prod_nil, mul_one]
    decide

/-- Explicit halting probabilities `1/24, 1/12, 1/4, 1` of the `S_4` DPFA (`symmDPFA 4`). -/
theorem symmDPFA_four_final :
    let A := symmDPFA 4 (by decide)
    A.final 0 = 1 / 24 ∧ A.final 1 = 1 / 12 ∧ A.final 2 = 1 / 4 ∧ A.final 3 = 1 := by
  dsimp only; simp only [symmDPFA, Automata.PFA.final_ofDet, symmDPFAFinalProb]
  norm_num [Nat.factorial]

/-- Explicit transition probabilities `1/2, 1/6, 1/24, 1/3, 1/12, 1/4` and terminal `0` row of
the `S_4` DPFA (`symmDPFA 4`). -/
theorem symmDPFA_four_trans :
    let A := symmDPFA 4 (by decide)
    A.trans 0 (fin6ToTranspIndex4 0) 1 = 1 / 2 ∧
      A.trans 0 (fin6ToTranspIndex4 1) 2 = 1 / 6 ∧
      A.trans 0 (fin6ToTranspIndex4 3) 3 = 1 / 24 ∧
      A.trans 1 (fin6ToTranspIndex4 1) 2 = 1 / 3 ∧
      A.trans 1 (fin6ToTranspIndex4 3) 3 = 1 / 12 ∧
      A.trans 2 (fin6ToTranspIndex4 3) 3 = 1 / 4 ∧
      (∀ (e : TranspIndex 4) (q : Fin 4), A.trans 3 e q = 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun e _ ↦ Automata.PFA.trans_ofDet_eq_none ?_⟩
  any_goals
    rw [symmDPFA, Automata.PFA.trans_ofDet_eq_some rfl]
    dsimp [symmDPFATransProb, fin6ToTranspIndex4]; norm_num [Nat.factorial]
  dsimp [symmDPFAStep]
  exact ite_eq_right (by have := e.1.2.isLt; change ¬ 3 < e.1.2.val; omega)

end SymmetricGroupDPFAAndUniformGeneration

section S4PresentationMinimalDFAs

private noncomputable def dfaStateEquivNerode {α Q : Type*} {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) (reach : Q → List α) (hreach : ∀ q : Q, M.eval (reach q) = q)
    (hinj : Function.Injective M.acceptsFrom) : Q ≃ L.NerodeQuotient :=
  Equiv.ofBijective (fun q ↦ L.nerodeQuotientMk (reach q))
    ⟨fun q₁ q₂ h ↦ hinj <| by
      rw [Language.nerodeQuotientMk_eq_iff, Language.nerodeCongruence_iff, ← hM,
        Language.leftQuotient_accepts_apply, Language.leftQuotient_accepts_apply,
        hreach, hreach] at h
      exact h,
     fun c ↦ by
      obtain ⟨u, rfl⟩ := L.nerodeQuotientMk_surjective c
      exact ⟨M.eval u, (L.nerodeQuotientMk_eq_iff).mpr
        (Language.nerodeCongruence_of_eval_eq hM (hreach (M.eval u)))⟩⟩

private lemma reindex_dfaStateEquivNerode {α Q : Type*} {M : DFA α Q} {L : Language α}
    (hM : M.accepts = L) (reach : Q → List α) (hreach : ∀ q : Q, M.eval (reach q) = q)
    (hinj : Function.Injective M.acceptsFrom) (hstart : reach M.start = []) :
    M.reindex (dfaStateEquivNerode hM reach hreach hinj) = L.nerodeDFA := by
  let eqv := dfaStateEquivNerode hM reach hreach hinj
  refine DFA.ext ?_ (by
    change L.nerodeQuotientMk (reach M.start) = L.nerodeDFA.start
    rw [hstart, Language.nerodeDFA_start]) ?_
  · funext c e
    obtain ⟨q, rfl⟩ := eqv.surjective c
    change eqv (M.step (eqv.symm (eqv q)) e) = L.nerodeDFA.step (L.nerodeQuotientMk (reach q)) e
    rw [Equiv.symm_apply_apply, Language.nerodeDFA_step]
    change L.nerodeQuotientMk (reach (M.step q e)) = L.nerodeQuotientMk (reach q ++ [e])
    rw [Language.nerodeQuotientMk_eq_iff]
    refine Language.nerodeCongruence_of_eval_eq hM ?_
    rw [hreach, DFA.eval_append_singleton, hreach]
  · ext c
    obtain ⟨q, rfl⟩ := eqv.surjective c
    change eqv.symm (eqv q) ∈ M.accept ↔ L.nerodeQuotientMk (reach q) ∈ L.nerodeDFA.accept
    rw [Equiv.symm_apply_apply, Language.nerodeQuotientMk_mem_accept_nerodeDFA, ← hM,
      DFA.mem_accepts, hreach]

/-- Explicit 24-word list of the disjoint-cycle transposition presentation of `S_4` over `Fin 6`. -/
def s4FirstWords : List (List (Fin 6)) :=
  [ [], [0], [1], [2], [3], [4], [5],
    [1, 0], [0, 1], [3, 0], [0, 3], [3, 1], [1, 3], [4, 2], [2, 4],
    [0, 5], [1, 4], [3, 2],
    [3, 1, 0], [1, 3, 0], [3, 0, 1], [0, 3, 1], [1, 0, 3], [0, 1, 3] ]

/-- Language over `Fin 6` of the first 24-word `S_4` transposition presentation. -/
def s4FirstLanguage : Language (Fin 6) := {w | w ∈ s4FirstWords}

/-- Definitional unfolding of `s4FirstLanguage`. -/
theorem s4FirstLanguage_def : s4FirstLanguage = {w | w ∈ s4FirstWords} := by rfl

@[simp, grind =]
theorem mem_s4FirstLanguage_iff {w : List (Fin 6)} :
    w ∈ s4FirstLanguage ↔ w ∈ s4FirstWords := by rfl

private def s4FirstStep : Fin 11 → Fin 6 → Fin 11
  | 0, 0 => 1 | 0, 1 => 3 | 0, 2 => 6 | 0, 3 => 8 | 0, 4 => 7 | 0, 5 => 9
  | 1, 1 => 2 | 1, 3 => 5 | 1, 5 => 9 | 2, 3 => 9
  | 3, 0 => 2 | 3, 3 => 4 | 3, 4 => 9 | 4, 0 => 9 | 5, 1 => 9 | 6, 4 => 9 | 7, 2 => 9
  | 8, 0 => 5 | 8, 1 => 4 | 8, 2 => 9 | _, _ => 10

/-- Explicit 11-state minimal `DFA` (`10` useful accepting states `0..9` plus trap state `10`)
recognizing `s4FirstLanguage`. -/
def s4FirstDFA : DFA (Fin 6) (Fin 11) where
  step := s4FirstStep
  start := 0
  accept := {q : Fin 11 | q.val < 10}

private def s4FirstLayer : Fin 11 → ℕ
  | 0 => 0 | 1 | 3 | 8 => 1 | 2 | 4 | 5 | 6 | 7 => 2 | 9 => 3 | 10 => 4

private lemma s4FirstLayer_step :
    ∀ (q : Fin 11) (e : Fin 6), min 4 (s4FirstLayer q + 1) ≤ s4FirstLayer (s4FirstDFA.step q e) :=
  by decide

private lemma s4FirstLayer_evalFrom_ge_four :
    ∀ (w : List (Fin 6)) (q : Fin 11), 4 ≤ s4FirstLayer q →
      4 ≤ s4FirstLayer (s4FirstDFA.evalFrom q w)
  | [], _, hq => hq
  | e :: u, q, hq => s4FirstLayer_evalFrom_ge_four u _ (by have := s4FirstLayer_step q e; omega)

/-- `s4FirstDFA` recognizes `s4FirstLanguage`. -/
theorem s4FirstDFA_accepts : s4FirstDFA.accepts = s4FirstLanguage := by
  ext w
  change (s4FirstDFA.evalFrom 0 w).val < 10 ↔ w ∈ s4FirstWords
  match w with
  | [] => decide
  | [a] => revert a; decide
  | [a, b] => revert a b; decide
  | [a, b, c] => fin_cases a <;> (revert b c; decide)
  | a :: b :: c :: d :: rest =>
    have hl1 := s4FirstLayer_step 0 a
    have hl2 := s4FirstLayer_step (s4FirstDFA.step 0 a) b
    have hl3 := s4FirstLayer_step (s4FirstDFA.step (s4FirstDFA.step 0 a) b) c
    have hl4 := s4FirstLayer_step (s4FirstDFA.step (s4FirstDFA.step (s4FirstDFA.step 0 a) b) c) d
    have h0 : s4FirstLayer 0 = 0 := rfl
    have hge4 : 4 ≤ s4FirstLayer (s4FirstDFA.evalFrom 0 (a :: b :: c :: d :: rest)) := by
      simp only [DFA.evalFrom_cons]; exact s4FirstLayer_evalFrom_ge_four rest _ (by omega)
    have hq10 : ∀ q : Fin 11, 4 ≤ s4FirstLayer q → ¬ q.val < 10 := by decide
    have hmax : ∀ u ∈ s4FirstWords, u.length ≤ 3 := by decide
    exact ⟨fun hacc ↦ absurd hacc (hq10 _ hge4),
      fun hmem ↦ False.elim (by
        have hlen := hmax _ hmem; simp only [List.length_cons] at hlen; omega)⟩

private def s4FirstReach : Fin 11 → List (Fin 6)
  | 0 => [] | 1 => [0] | 2 => [0, 1] | 3 => [1] | 4 => [1, 3] | 5 => [0, 3]
  | 6 => [2] | 7 => [4] | 8 => [3] | 9 => [5] | 10 => [5, 0]

private lemma s4FirstDFA_eval_reach : ∀ q : Fin 11, s4FirstDFA.eval (s4FirstReach q) = q :=
  by decide

private def s4FirstSig (q : Fin 11) : List Bool :=
  ([[], [0], [1], [2], [3], [4], [5]] : List (List (Fin 6))).map fun w ↦
    decide ((s4FirstDFA.evalFrom q w).val < 10)

private lemma s4FirstSig_injective :
    ∀ q₁ q₂ : Fin 11, s4FirstSig q₁ = s4FirstSig q₂ → q₁ = q₂ := by decide

private lemma s4FirstDFA_acceptsFrom_injective : Function.Injective s4FirstDFA.acceptsFrom := by
  intro q₁ q₂ h
  refine s4FirstSig_injective q₁ q₂ (congrArg (List.map · _) (funext fun w ↦ ?_))
  have hw : w ∈ s4FirstDFA.acceptsFrom q₁ ↔ w ∈ s4FirstDFA.acceptsFrom q₂ := by rw [h]
  exact decide_eq_decide.mpr hw

/-- Canonical `Fintype` instance on `s4FirstLanguage.NerodeQuotient`. -/
noncomputable instance instFintypeS4FirstNerodeQuotient :
    Fintype s4FirstLanguage.NerodeQuotient :=
  Language.fintypeNerodeQuotientOfAcceptsEq s4FirstDFA_accepts

/-- Bijection between `Fin 11` and the Myhill–Nerode quotient of `s4FirstLanguage`. -/
noncomputable def s4FirstDFANerodeEquiv : Fin 11 ≃ s4FirstLanguage.NerodeQuotient :=
  dfaStateEquivNerode s4FirstDFA_accepts s4FirstReach s4FirstDFA_eval_reach
    s4FirstDFA_acceptsFrom_injective

/-- Reindexing `s4FirstDFA` along `s4FirstDFANerodeEquiv` yields `s4FirstLanguage.nerodeDFA`. -/
theorem reindex_s4FirstDFANerodeEquiv :
    s4FirstDFA.reindex s4FirstDFANerodeEquiv = s4FirstLanguage.nerodeDFA :=
  reindex_dfaStateEquivNerode s4FirstDFA_accepts s4FirstReach s4FirstDFA_eval_reach
    s4FirstDFA_acceptsFrom_injective rfl

/-- The minimal `DFA` of `s4FirstLanguage` has `11` states (`10` useful states + `1` trap). -/
theorem card_nerodeQuotient_s4FirstLanguage :
    Fintype.card s4FirstLanguage.NerodeQuotient = 11 := by
  rw [← Fintype.card_congr s4FirstDFANerodeEquiv, Fintype.card_fin]

/-- Explicit 24-word list of the standard representative system for `S_4` over `Fin 6`. -/
def s4SecondWords : List (List (Fin 6)) :=
  [ [], [0], [1], [2], [3], [4], [5],
    [0, 2], [0, 1], [0, 4], [0, 3], [1, 5], [1, 3], [2, 5], [2, 4],
    [0, 5], [1, 4], [2, 3],
    [0, 2, 5], [0, 2, 4], [0, 1, 4], [0, 1, 5], [0, 2, 3], [0, 1, 3] ]

/-- Language over `Fin 6` of the standard representative system for `S_4`. -/
def s4SecondLanguage : Language (Fin 6) := {w | w ∈ s4SecondWords}

/-- Definitional unfolding of `s4SecondLanguage`. -/
theorem s4SecondLanguage_def : s4SecondLanguage = {w | w ∈ s4SecondWords} := by rfl

@[simp, grind =]
theorem mem_s4SecondLanguage_iff {w : List (Fin 6)} :
    w ∈ s4SecondLanguage ↔ w ∈ s4SecondWords := by rfl

private def s4SecondTarget : Fin 6 → Fin 5
  | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | 4 => 3 | 5 => 3

/-- Explicit 5-state minimal `DFA` (`4` useful accepting states `0..3` plus trap state `4`)
recognizing `s4SecondLanguage`. -/
def s4SecondDFA : DFA (Fin 6) (Fin 5) where
  step q a := if q < s4SecondTarget a then s4SecondTarget a else 4
  start := 0
  accept := {q : Fin 5 | q.val < 4}

private lemma s4SecondDFA_step_val_ge :
    ∀ (q : Fin 5) (e : Fin 6), min 4 (q.val + 1) ≤ (s4SecondDFA.step q e).val := by decide

private lemma s4SecondDFA_evalFrom_ge_four :
    ∀ (w : List (Fin 6)) (q : Fin 5), 4 ≤ q.val → 4 ≤ (s4SecondDFA.evalFrom q w).val
  | [], _, hq => hq
  | e :: u, q, hq =>
    s4SecondDFA_evalFrom_ge_four u _ (by have := s4SecondDFA_step_val_ge q e; omega)

/-- `s4SecondDFA` recognizes `s4SecondLanguage`. -/
theorem s4SecondDFA_accepts : s4SecondDFA.accepts = s4SecondLanguage := by
  ext w
  change (s4SecondDFA.evalFrom 0 w).val < 4 ↔ w ∈ s4SecondWords
  match w with
  | [] => decide
  | [a] => revert a; decide
  | [a, b] => revert a b; decide
  | [a, b, c] => fin_cases a <;> (revert b c; decide)
  | a :: b :: c :: d :: rest =>
    have hl1 := s4SecondDFA_step_val_ge 0 a
    have hl2 := s4SecondDFA_step_val_ge (s4SecondDFA.step 0 a) b
    have hl3 := s4SecondDFA_step_val_ge (s4SecondDFA.step (s4SecondDFA.step 0 a) b) c
    have hl4 :=
      s4SecondDFA_step_val_ge (s4SecondDFA.step (s4SecondDFA.step (s4SecondDFA.step 0 a) b) c) d
    have h0 : (0 : Fin 5).val = 0 := rfl
    have hge4 : 4 ≤ (s4SecondDFA.evalFrom 0 (a :: b :: c :: d :: rest)).val := by
      simp only [DFA.evalFrom_cons]; exact s4SecondDFA_evalFrom_ge_four rest _ (by omega)
    have hmax : ∀ u ∈ s4SecondWords, u.length ≤ 3 := by decide
    exact ⟨fun _ ↦ by omega,
      fun hmem ↦ False.elim (by
        have hlen := hmax _ hmem; simp only [List.length_cons] at hlen; omega)⟩

private def s4SecondReach : Fin 5 → List (Fin 6)
  | 0 => [] | 1 => [0] | 2 => [1] | 3 => [3] | 4 => [3, 0]

private lemma s4SecondDFA_eval_reach : ∀ q : Fin 5, s4SecondDFA.eval (s4SecondReach q) = q :=
  by decide

private def s4SecondSig (q : Fin 5) : List Bool :=
  ([[], [0], [1], [3]] : List (List (Fin 6))).map fun w ↦
    decide ((s4SecondDFA.evalFrom q w).val < 4)

private lemma s4SecondSig_injective :
    ∀ q₁ q₂ : Fin 5, s4SecondSig q₁ = s4SecondSig q₂ → q₁ = q₂ := by decide

private lemma s4SecondDFA_acceptsFrom_injective : Function.Injective s4SecondDFA.acceptsFrom := by
  intro q₁ q₂ h
  refine s4SecondSig_injective q₁ q₂ (congrArg (List.map · _) (funext fun w ↦ ?_))
  have hw : w ∈ s4SecondDFA.acceptsFrom q₁ ↔ w ∈ s4SecondDFA.acceptsFrom q₂ := by rw [h]
  exact decide_eq_decide.mpr hw

/-- Canonical `Fintype` instance on `s4SecondLanguage.NerodeQuotient`. -/
noncomputable instance instFintypeS4SecondNerodeQuotient :
    Fintype s4SecondLanguage.NerodeQuotient :=
  Language.fintypeNerodeQuotientOfAcceptsEq s4SecondDFA_accepts

/-- Bijection between `Fin 5` and the Myhill–Nerode quotient of `s4SecondLanguage`. -/
noncomputable def s4SecondDFANerodeEquiv : Fin 5 ≃ s4SecondLanguage.NerodeQuotient :=
  dfaStateEquivNerode s4SecondDFA_accepts s4SecondReach s4SecondDFA_eval_reach
    s4SecondDFA_acceptsFrom_injective

/-- Reindexing `s4SecondDFA` along `s4SecondDFANerodeEquiv` yields `s4SecondLanguage.nerodeDFA`. -/
theorem reindex_s4SecondDFANerodeEquiv :
    s4SecondDFA.reindex s4SecondDFANerodeEquiv = s4SecondLanguage.nerodeDFA :=
  reindex_dfaStateEquivNerode s4SecondDFA_accepts s4SecondReach s4SecondDFA_eval_reach
    s4SecondDFA_acceptsFrom_injective rfl

/-- The minimal `DFA` of `s4SecondLanguage` has `5` states (`4` useful states + `1` trap). -/
theorem card_nerodeQuotient_s4SecondLanguage :
    Fintype.card s4SecondLanguage.NerodeQuotient = 5 := by
  rw [← Fintype.card_congr s4SecondDFANerodeEquiv, Fintype.card_fin]

/-- Choosing the standard shortlex representative presentation of `S_4` strictly reduces the
minimal `DFA` state count from `11` (`10` useful + `1` trap) to `5` (`4` useful + `1` trap). -/
theorem card_nerodeQuotient_s4Second_lt_first :
    Fintype.card s4SecondLanguage.NerodeQuotient <
      Fintype.card s4FirstLanguage.NerodeQuotient := by
  rw [card_nerodeQuotient_s4SecondLanguage, card_nerodeQuotient_s4FirstLanguage]
  decide

end S4PresentationMinimalDFAs

end Papers.arxiv_2311_16347
