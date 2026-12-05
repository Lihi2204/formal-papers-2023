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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2311_16347.CanonicalForm
public import Papers.arxiv_2311_16347.HardwareDesign
public import Papers.arxiv_2311_16347.ProbabilisticGen

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# End-to-End Integration: DPFA Expected Length and Multi-Round Hardware Simulation

This module bridges the theoretical canonical-form, probabilistic-automaton, and hardware circuit
components of `arXiv:2311.16347v1` under standard Lean axioms:

1. **Corollary 6**: combines the minimum swap-length property of
   `symmCanonicalLanguage n` (`CanonicalForm`), the expected minimum swap count `n - H_n`, and the
   exact `1 / n!` word distribution of `symmDPFA n hn` (`ProbabilisticGen`) to prove summability
   and the exact expected DPFA word length
   `∑' w, (symmDPFA n hn).wordProb w * (w.length : ℝ) = n - harmonic n`.
2. **Section 4 multi-round hardware trajectory (`lines 908-947`, Figure 10)**: defines bounded-round
   and `n`-round execution of `hardwareStep` from `(some ⟨0, hn⟩, ram₀, [])` over uniform random
   inputs `rs : Fin k → HardwareRngInput n` (`HardwareRngInput n := {r // r ∈ Icc 1 n!}`), proves
   that every `n`-round trajectory halts (`hardwareRunState n hn ram₀ rs = none`), links the final
   dual-port RAM state to `ram₀ ∘ wordEval transpToPerm (posWord (hardwareRunWord ...))` and
   `ram₀ ∘ ... ∘ applyTranspSeq ... = ram₀`, proves step-level and exact multi-round
   word-distribution agreement with `symmDPFA n hn`, and proves exact `1 / n!` uniform permutation
   output on `dpramSwap` / `hardwareRunRam` starting from `id`.

## Main declarations

* `Papers.arxiv_2311_16347.summable_symmDPFA_wordProb_mul_length`,
  `Papers.arxiv_2311_16347.symmDPFA_expected_word_length`: Corollary 6 expected output length
  `n - H_n` of `symmDPFA n hn`.
* `Papers.arxiv_2311_16347.HardwareRngInput`, `Papers.arxiv_2311_16347.hardwareRngStep`,
  `Papers.arxiv_2311_16347.hardwareRun`, `Papers.arxiv_2311_16347.hardwareRunState`,
  `Papers.arxiv_2311_16347.hardwareRunRam`, `Papers.arxiv_2311_16347.hardwareRunWord`,
  `Papers.arxiv_2311_16347.hardwareRunState_eq_none_at_n`,
  `Papers.arxiv_2311_16347.hardwareRunRam_eq_wordEval`,
  `Papers.arxiv_2311_16347.hardwareRunRam_comp_applyTranspSeq`: iterated `hardwareStep`
  trajectory starting from `(some 0, ram₀, [])`, guaranteed `n`-round termination, and DPRAM
  permutation identities.
* `Papers.arxiv_2311_16347.hardwareStep_prob_transition_eq_symmDPFA`,
  `Papers.arxiv_2311_16347.hardwareStep_prob_halt_eq_symmDPFA`,
  `Papers.arxiv_2311_16347.hardwareRun_prob_word_eq_symmDPFA`,
  `Papers.arxiv_2311_16347.hardwareRun_uniform_perm_prob`: exact step-level, word-level, and
  uniform `1 / n!` output permutation correspondence between `hardwareRun` and `symmDPFA n hn`.

## Source correspondence

* `main.tex` (`arXiv:2311.16347v1`):
  - Section 3.1, Corollary `\ref{avg_length}` (`lines 847-849`):
    `summable_symmDPFA_wordProb_mul_length`, `symmDPFA_expected_word_length`.
  - Section 4, Hardware Execution & Figure 10 (`lines 908-947`): `HardwareRngInput`,
    `card_hardwareRngInput`, `hardwareRngStep`, `hardwareRngStep_some_fst_snd`, `hardwareRun`,
    `hardwareRunState`, `hardwareRunRam`, `hardwareRunWord`, `hardwareRunRam_eq_wordEval`,
    `hardwareRunRam_comp_applyTranspSeq`, `hardwareRunState_eq_none_at_n`,
    `hardwareStep_prob_transition_eq_symmDPFA`, `hardwareStep_prob_halt_eq_symmDPFA`,
    `hardwareRun_prob_word_eq_symmDPFA`, `hardwareRun_uniform_perm_prob`.

## Formalization Notes

None for the results in this module; all hardware input distributions use the corrected first-false
encoder `indexEncoder` (where `r ≤ s[k]`) rather than the reversed prose parenthetical `r > s[k]`
on line 940 documented in `HardwareDesign.lean`.
-/

public section

namespace Papers.arxiv_2311_16347

section ExpectedDPFALength

/-- Summability of `(symmDPFA n hn).wordProb w * (w.length : ℝ)` over `List (TranspIndex n)`. -/
theorem summable_symmDPFA_wordProb_mul_length (n : ℕ) (hn : 1 ≤ n) :
    Summable (fun w : List (TranspIndex n) ↦ (symmDPFA n hn).wordProb w * (w.length : ℝ)) := by
  classical
  refine summable_of_ne_finset_zero
    (s := (Finset.univ : Finset {u : List (TranspIndex n) // u ∈ symmCanonicalLanguage n}).map
      ⟨Subtype.val, Subtype.val_injective⟩) ?_
  intro w hw
  have hnot : w ∉ symmCanonicalLanguage n := fun hmem ↦
    hw (Finset.mem_map.mpr ⟨⟨w, hmem⟩, Finset.mem_univ _, rfl⟩)
  rw [symmDPFA_wordProb hn w, ite_eq_right hnot, zero_mul]

/-- The expected length of words generated by `symmDPFA n hn` (`1 ≤ n`) equals `n - H_n`,
where `H_n` is the `n`th harmonic number. -/
theorem symmDPFA_expected_word_length (n : ℕ) (hn : 1 ≤ n) :
    (∑' w : List (TranspIndex n), (symmDPFA n hn).wordProb w * (w.length : ℝ)) =
      (n : ℝ) - (harmonic n : ℝ) := by
  classical
  let s : Finset (List (TranspIndex n)) :=
    (Finset.univ : Finset {u : List (TranspIndex n) // u ∈ symmCanonicalLanguage n}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hzero : ∀ w : List (TranspIndex n), w ∉ s →
      (symmDPFA n hn).wordProb w * (w.length : ℝ) = 0 := by
    intro w hw
    have hnot : w ∉ symmCanonicalLanguage n := fun hmem ↦
      hw (Finset.mem_map.mpr ⟨⟨w, hmem⟩, Finset.mem_univ _, rfl⟩)
    rw [symmDPFA_wordProb hn w, ite_eq_right hnot, zero_mul]
  rw [tsum_eq_sum hzero]
  dsimp only [s]
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ u : {u : List (TranspIndex n) // u ∈ symmCanonicalLanguage n},
      (symmDPFA n hn).wordProb u.1 * (u.1.length : ℝ) =
        (u.1.length : ℝ) / (n.factorial : ℝ) := fun u ↦ by
    rw [symmDPFA_wordProb hn u.1, ite_eq_left u.2, one_div, inv_mul_eq_div]
  simp_rw [hterm, ← Finset.sum_div]
  exact expected_canonicalWord_length hn

end ExpectedDPFALength

section HardwareMultiRoundSimulation

/-- Uniform random input `r ∈ {1, ..., n!}` supplied to the hardware roulette circuit in one clock
round. -/
abbrev HardwareRngInput (n : ℕ) : Type := {r : ℕ // r ∈ Finset.Icc 1 n.factorial}

/-- `Fintype` cardinality of `HardwareRngInput n` equals `n!`. -/
theorem card_hardwareRngInput (n : ℕ) : Fintype.card (HardwareRngInput n) = n.factorial := by
  rw [Fintype.card_coe, Nat.card_Icc, add_tsub_cancel_right]

/-- Single clock-round transition updating `(state, ram, emittedWord)` using `hardwareStep`. -/
def hardwareRngStep {α : Type*} (n : ℕ) :
    (Option (Fin n) × (Fin n → α) × List (TranspIndex n)) → ℕ →
      (Option (Fin n) × (Fin n → α) × List (TranspIndex n))
  | (none, ram, w), _ => (none, ram, w)
  | (some s, ram, w), r =>
    match indexEncoder n s r with
    | some e => (some e.1.2, dpramSwap ram e, w ++ [e])
    | none => (none, ram, w)

/-- Definitional unfolding of `hardwareRngStep`. -/
theorem hardwareRngStep_def {α : Type*} (n : ℕ)
    (st : Option (Fin n) × (Fin n → α) × List (TranspIndex n)) (r : ℕ) :
    hardwareRngStep n st r =
      match st with
      | (none, ram, w) => (none, ram, w)
      | (some s, ram, w) =>
        match indexEncoder n s r with
        | some e => (some e.1.2, dpramSwap ram e, w ++ [e])
        | none => (none, ram, w) := by
  cases st with
  | mk s rw => cases s <;> rfl

/-- On an active state `some s`, `hardwareRngStep` matches `hardwareStep` on state and DPRAM
while appending any emitted transposition `e` to the word trace. -/
theorem hardwareRngStep_some_fst_snd {α : Type*} (n : ℕ) (s : Fin n) (ram : Fin n → α)
    (w : List (TranspIndex n)) (r : ℕ) :
    (hardwareRngStep n (some s, ram, w) r).1 = (hardwareStep n s ram r).1 ∧
      (hardwareRngStep n (some s, ram, w) r).2.1 = (hardwareStep n s ram r).2 := by
  rw [hardwareRngStep_def, hardwareStep_def]
  dsimp only
  cases he : indexEncoder n s r <;> simp

/-- Multi-round execution of `hardwareRngStep` for `k` rounds over RNG inputs
`rs : Fin k → HardwareRngInput n`, starting from `(some 0, ram₀, [])`. -/
def hardwareRun {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) :
    ∀ {k : ℕ}, (Fin k → HardwareRngInput n) →
      Option (Fin n) × (Fin n → α) × List (TranspIndex n)
  | 0, _ => (some ⟨0, hn⟩, ram₀, [])
  | k + 1, rs =>
    hardwareRngStep n (hardwareRun n hn ram₀ (Fin.init rs)) (rs (Fin.last k)).1

/-- Resulting state option (`none` if halted, `some s` if active) after `k` hardware rounds. -/
def hardwareRunState {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) {k : ℕ}
    (rs : Fin k → HardwareRngInput n) : Option (Fin n) :=
  (hardwareRun n hn ram₀ rs).1

/-- Resulting DPRAM contents after `k` hardware rounds from initial memory `ram₀`. -/
def hardwareRunRam {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) {k : ℕ}
    (rs : Fin k → HardwareRngInput n) : Fin n → α :=
  (hardwareRun n hn ram₀ rs).2.1

/-- Resulting sequence of transpositions executed by the DPRAM during `k` hardware rounds. -/
def hardwareRunWord {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) {k : ℕ}
    (rs : Fin k → HardwareRngInput n) : List (TranspIndex n) :=
  (hardwareRun n hn ram₀ rs).2.2

@[simp, grind =]
theorem hardwareRun_zero {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α)
    (rs : Fin 0 → HardwareRngInput n) :
    hardwareRun n hn ram₀ rs = (some ⟨0, hn⟩, ram₀, []) := by
  unfold hardwareRun; rfl

@[simp, grind =]
theorem hardwareRun_succ {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) {k : ℕ}
    (rs : Fin (k + 1) → HardwareRngInput n) :
    hardwareRun n hn ram₀ rs =
      hardwareRngStep n (hardwareRun n hn ram₀ (Fin.init rs)) (rs (Fin.last k)).1 := by
  rw [hardwareRun]

private lemma hardwareRunWord_independent {α β : Type*} (n : ℕ) (hn : 1 ≤ n)
    (ram₁ : Fin n → α) (ram₂ : Fin n → β) :
    ∀ {k : ℕ} (rs : Fin k → HardwareRngInput n),
      hardwareRunState n hn ram₁ rs = hardwareRunState n hn ram₂ rs ∧
        hardwareRunWord n hn ram₁ rs = hardwareRunWord n hn ram₂ rs
  | 0, _ => ⟨rfl, rfl⟩
  | k + 1, rs => by
    obtain ⟨hs, hw⟩ := hardwareRunWord_independent n hn ram₁ ram₂ (Fin.init rs)
    dsimp [hardwareRunState, hardwareRunWord] at hs hw ⊢
    rw [hardwareRun_succ, hardwareRun_succ]
    rcases st1 : hardwareRun n hn ram₁ (Fin.init rs) with ⟨o₁, m₁, w₁⟩
    rcases st2 : hardwareRun n hn ram₂ (Fin.init rs) with ⟨o₂, m₂, w₂⟩
    rw [st1] at hs hw; rw [st2] at hs hw; dsimp only at hs hw
    subst hs; subst hw
    cases o₁ with
    | none => exact ⟨rfl, rfl⟩
    | some s =>
      simp only [hardwareRngStep]
      cases indexEncoder n s (rs (Fin.last k)).1 <;> exact ⟨rfl, rfl⟩

private lemma dpramSwap_eq_comp_wordEval_snoc {α : Type*} {n : ℕ} (ram₀ : Fin n → α)
    (w : List (TranspIndex n)) (e : TranspIndex n) :
    dpramSwap (ram₀ ∘ ⇑(wordEval transpToPerm (posWord w))) e =
      ram₀ ∘ ⇑(wordEval transpToPerm (posWord (w ++ [e]))) := by
  ext i
  rw [dpramSwap_def, posWord_append, wordEval_append, posWord_cons, posWord_nil,
    wordEval_cons, wordEval_nil, Bool.cond_true, mul_one]
  rfl

/-- At every step of `hardwareRun`, the DPRAM contents equal
`ram₀ ∘ ⇑(wordEval transpToPerm (posWord w))` for the emitted transposition word
`w = hardwareRunWord n hn ram₀ rs`. -/
theorem hardwareRunRam_eq_wordEval {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α) :
    ∀ {k : ℕ} (rs : Fin k → HardwareRngInput n),
      hardwareRunRam n hn ram₀ rs =
        ram₀ ∘ ⇑(wordEval transpToPerm (posWord (hardwareRunWord n hn ram₀ rs)))
  | 0, _ => by simp [hardwareRunRam, hardwareRunWord]
  | k + 1, rs => by
    have ih := hardwareRunRam_eq_wordEval n hn ram₀ (Fin.init rs)
    dsimp [hardwareRunRam, hardwareRunWord] at ih ⊢
    rw [hardwareRun_succ]
    rcases st : hardwareRun n hn ram₀ (Fin.init rs) with ⟨o, m, w⟩
    rw [st] at ih; dsimp only at ih; rw [ih]
    cases o with
    | none => exact rfl
    | some s =>
      simp only [hardwareRngStep]
      cases he : indexEncoder n s (rs (Fin.last k)).1 with
      | none => exact rfl
      | some e => exact dpramSwap_eq_comp_wordEval_snoc ram₀ w e

/-- `applyTranspSeq (hardwareRunWord n hn ram₀ rs)` inverts the DPRAM address permutation,
restoring initial memory contents `ram₀` (`ram_final ∘ applyTranspSeq w = ram₀`). -/
theorem hardwareRunRam_comp_applyTranspSeq {α : Type*} (n : ℕ) (hn : 1 ≤ n) (ram₀ : Fin n → α)
    {k : ℕ} (rs : Fin k → HardwareRngInput n) :
    hardwareRunRam n hn ram₀ rs ∘ ⇑(applyTranspSeq (hardwareRunWord n hn ram₀ rs)) = ram₀ := by
  rw [hardwareRunRam_eq_wordEval, applyTranspSeq_eq_inv_wordEval]
  ext i
  simp

private lemma indexEncoder_lt_of_eq_some {n : ℕ} {s : Fin n} {r : ℕ} {e : TranspIndex n}
    (hr : r ∈ Finset.Icc 1 n.factorial) (he : indexEncoder n s r = some e) : s < e.1.2 := by
  by_contra hle
  have hc : ((Finset.Icc 1 n.factorial).filter fun r' ↦ indexEncoder n s r' = some e).card = 0 := by
    rw [card_indexEncoder_eq_some, romTransWeight_of_le (not_lt.mp hle)]
  have hmem : r ∈ (Finset.Icc 1 n.factorial).filter fun r' ↦ indexEncoder n s r' = some e :=
    Finset.mem_filter.mpr ⟨hr, he⟩
  have hpos : 0 < ((Finset.Icc 1 n.factorial).filter fun r' ↦
      indexEncoder n s r' = some e).card := Finset.card_pos.mpr ⟨r, hmem⟩
  omega

private lemma hardwareRun_invariant {n : ℕ} (hn : 1 ≤ n) (ram₀ : Fin n → Fin n) :
    ∀ {k : ℕ} (rs : Fin k → HardwareRngInput n),
      let w := hardwareRunWord n hn ram₀ rs
      w ∈ symmCanonicalLanguage n ∧
        (∀ s : Fin n, hardwareRunState n hn ram₀ rs = some s →
          (symmMinimalDFA n).eval w = s.castSucc ∧ k ≤ s.val) ∧
        w.length ≤ k
  | 0, _ => by
    refine ⟨(mem_symmCanonicalLanguage_iff hn).mpr .nil, fun s hs ↦ ?_, le_rfl⟩
    change some ⟨0, hn⟩ = some s at hs
    obtain rfl := Option.some.inj hs
    simp only [hardwareRunWord, hardwareRun_zero, DFA.eval_nil, symmMinimalDFA_start,
      le_refl, and_true]
    ext; rfl
  | k + 1, rs => by
    obtain ⟨hw_mem, hstate, hw_len⟩ := hardwareRun_invariant hn ram₀ (Fin.init rs)
    dsimp [hardwareRunWord, hardwareRunState] at hw_mem hstate hw_len ⊢
    rw [hardwareRun_succ]
    rcases hst : hardwareRun n hn ram₀ (Fin.init rs) with ⟨o, m, w⟩
    rw [hst] at hw_mem hstate hw_len; dsimp only at hw_mem hstate hw_len
    cases o with
    | none =>
      refine ⟨hw_mem, fun s hs ↦ ?_, Nat.le_succ_of_le hw_len⟩
      simp [hardwareRngStep] at hs
    | some s₀ =>
      obtain ⟨heval, hs_ge⟩ := hstate s₀ rfl
      simp only [hardwareRngStep]
      cases he : indexEncoder n s₀ (rs (Fin.last k)).1 with
      | none =>
        refine ⟨hw_mem, fun s hs ↦ ?_, Nat.le_succ_of_le hw_len⟩
        simp at hs
      | some e =>
        have hlt : s₀ < e.1.2 := indexEncoder_lt_of_eq_some (rs (Fin.last k)).2 he
        have hw'_mem : w ++ [e] ∈ symmCanonicalLanguage n := by
          rw [symmCanonicalLanguage_def, DFA.mem_accepts, DFA.eval_append_singleton, heval,
            symmMinimalDFA_step_of_lt (show s₀.castSucc.val < e.1.2.val from hlt),
            mem_symmMinimalDFA_accept_iff]
          exact e.1.2.isLt
        have hs'_ge : k + 1 ≤ e.1.2.val := by
          have : s₀.val < e.1.2.val := hlt
          omega
        have heval' : (symmMinimalDFA n).eval (w ++ [e]) = e.1.2.castSucc := by
          rw [DFA.eval_append_singleton, heval,
            symmMinimalDFA_step_of_lt (show s₀.castSucc.val < e.1.2.val from hlt)]
        refine ⟨hw'_mem, fun s hs ↦ ?_, by simp; omega⟩
        simp only [Option.some.injEq] at hs
        subst hs
        exact ⟨heval', hs'_ge⟩

/-- In `n` clock rounds (`1 ≤ n`), every hardware execution halts by the `n`-th round
(`hardwareRunState n hn ram₀ rs = none`). -/
theorem hardwareRunState_eq_none_at_n {α : Type*} {n : ℕ} (hn : 1 ≤ n) (ram₀ : Fin n → α)
    (rs : Fin n → HardwareRngInput n) :
    hardwareRunState n hn ram₀ rs = none := by
  obtain ⟨hs_ind, _⟩ := hardwareRunWord_independent n hn ram₀ id rs
  rw [hs_ind]
  by_contra hne
  cases hs : hardwareRunState n hn id rs with
  | none => exact hne hs
  | some s =>
    have ⟨_, hge⟩ := (hardwareRun_invariant hn id rs).2.1 s hs
    exact absurd hge (not_le_of_gt s.isLt)

/-- Step-level transition probability agreement between the hardware circuit (`hardwareStep`) and
`symmDPFA n hn`: for any `s < e.1.2`, the fraction of RNG inputs `r ∈ {1, ..., n!}` stepping to
`(some e.1.2, dpramSwap ram e)` equals `(symmDPFA n hn).trans s e e.1.2`. -/
theorem hardwareStep_prob_transition_eq_symmDPFA {α : Type*} [DecidableEq α] {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n) (ram : Fin n → α) (e : TranspIndex n) (hsj : s < e.1.2) :
    (((Finset.univ : Finset (HardwareRngInput n)).filter fun r : HardwareRngInput n ↦
        (hardwareRngStep n (some s, ram, []) r.1).1 = some e.1.2 ∧
          hardwareRngStep n (some s, ram, []) r.1 = (some e.1.2, dpramSwap ram e, [e])).card :
        ℝ) / (Fintype.card (HardwareRngInput n) : ℝ) =
      (symmDPFA n hn).trans s e e.1.2 := by
  have hfilt : (Finset.univ.filter fun r : HardwareRngInput n ↦
        (hardwareRngStep n (some s, ram, []) r.1).1 = some e.1.2 ∧
          hardwareRngStep n (some s, ram, []) r.1 = (some e.1.2, dpramSwap ram e, [e])) =
      (Finset.univ.filter fun r : HardwareRngInput n ↦ indexEncoder n s r.1 = some e) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ by simp [hardwareRngStep, h]⟩
    dsimp [hardwareRngStep] at h
    cases he' : indexEncoder n s r.1 with
    | none => simp [he'] at h
    | some e' =>
      simp only [he', Prod.mk.injEq, List.cons.injEq, and_true] at h
      exact congrArg some h.2.2
  rw [hfilt, card_hardwareRngInput, symmDPFA_trans_of_lt hn hsj]
  have hbij : (Finset.univ.filter fun r : HardwareRngInput n ↦
        indexEncoder n s r.1 = some e).card =
      ((Finset.Icc 1 n.factorial).filter fun r : ℕ ↦ indexEncoder n s r = some e).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨r.2, hr⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ by
      simp only [Finset.mem_filter] at hr
      exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩)
  rw [hbij]
  exact prob_indexEncoder_eq_some n s e hsj

/-- Step-level halting probability agreement between the hardware circuit (`hardwareStep`) and
`symmDPFA n hn`: the fraction of RNG inputs `r ∈ {1, ..., n!}` triggering termination at state `s`
equals `(symmDPFA n hn).final s`. -/
theorem hardwareStep_prob_halt_eq_symmDPFA {α : Type*} {n : ℕ} (hn : 1 ≤ n) (s : Fin n)
    (ram : Fin n → α) :
    (((Finset.univ : Finset (HardwareRngInput n)).filter fun r : HardwareRngInput n ↦
        (hardwareStep n s ram r.1).1 = none).card : ℝ) /
        (Fintype.card (HardwareRngInput n) : ℝ) =
      (symmDPFA n hn).final s := by
  have hbij : (Finset.univ.filter fun r : HardwareRngInput n ↦
        (hardwareStep n s ram r.1).1 = none).card =
      ((Finset.Icc 1 n.factorial).filter fun r : ℕ ↦ indexEncoder n s r = none).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        hardwareStep_fst_eq_none_iff] at hr ⊢
      exact ⟨r.2, hr⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        hardwareStep_fst_eq_none_iff] at hr ⊢
      exact ⟨⟨r, hr.1⟩, hr.2, rfl⟩)
  rw [hbij, card_hardwareRngInput, symmDPFA_final]
  exact prob_indexEncoder_eq_none n s

private def hardwareRunAux (n : ℕ) :
    ∀ {k : ℕ}, Option (Fin n) × List (TranspIndex n) → (Fin k → HardwareRngInput n) →
      Option (Fin n) × List (TranspIndex n)
  | 0, st, _ => st
  | k + 1, st, rs =>
    let prev := hardwareRunAux n st (Fin.init rs)
    match prev.1 with
    | none => prev
    | some s =>
      match indexEncoder n s (rs (Fin.last k)).1 with
      | some e => (some e.1.2, prev.2 ++ [e])
      | none => (none, prev.2)

private lemma hardwareRunAux_eq_hardwareRun {n : ℕ} (hn : 1 ≤ n) :
    ∀ {k : ℕ} (rs : Fin k → HardwareRngInput n),
      hardwareRunAux n (some ⟨0, hn⟩, []) rs =
        (hardwareRunState n hn id rs, hardwareRunWord n hn id rs)
  | 0, _ => rfl
  | k + 1, rs => by
    have ih := hardwareRunAux_eq_hardwareRun hn (Fin.init rs)
    simp only [hardwareRunAux]
    rw [ih]
    dsimp [hardwareRunState, hardwareRunWord]
    rw [hardwareRun_succ]
    rcases st : hardwareRun n hn id (Fin.init rs) with ⟨o, m, w⟩
    dsimp only
    cases o with
    | none => rfl
    | some s =>
      simp only [hardwareRngStep]
      cases indexEncoder n s (rs (Fin.last k)).1 <;> rfl

private lemma hardwareRunAux_none {n : ℕ} :
    ∀ {k : ℕ} (w : List (TranspIndex n)) (rs : Fin k → HardwareRngInput n),
      hardwareRunAux n (none, w) rs = (none, w)
  | 0, _, _ => rfl
  | k + 1, w, rs => by simp [hardwareRunAux, hardwareRunAux_none w (Fin.init rs)]

private lemma hardwareRunAux_step_zero {n : ℕ} (st : Option (Fin n) × List (TranspIndex n))
    (k : ℕ) (rs : Fin (k + 1) → HardwareRngInput n) :
    hardwareRunAux n st rs =
      match st.1 with
      | none => st
      | some s =>
        let st₁ :=
          match indexEncoder n s (rs 0).1 with
          | some e => (some e.1.2, st.2 ++ [e])
          | none => (none, st.2)
        hardwareRunAux n st₁ (Fin.tail rs) := by
  induction k generalizing st with
  | zero =>
    have hinit : Fin.init rs = Fin.elim0 := Subsingleton.elim _ _
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    have htail : Fin.tail rs = Fin.elim0 := Subsingleton.elim _ _
    rcases st with ⟨o, w⟩
    cases o with
    | none =>
      rw [hardwareRunAux, hinit, hardwareRunAux]
    | some s =>
      rw [hardwareRunAux, hinit, hardwareRunAux, hlast]
      dsimp only
      cases indexEncoder n s (rs 0).1 with
      | none => rw [htail, hardwareRunAux]
      | some e => rw [htail, hardwareRunAux]
  | succ k ih =>
    let rsInit : Fin (k + 1) → HardwareRngInput n := Fin.init rs
    have htail_init : Fin.tail rsInit = Fin.init (Fin.tail rs) := by
      ext i; simp [rsInit, Fin.init, Fin.tail]
    have hrs0 : rsInit 0 = rs 0 := rfl
    have hlast : rs (Fin.last (k + 1)) = (Fin.tail rs) (Fin.last k) := by
      ext; simp [Fin.tail]
    rcases st with ⟨o, w⟩
    cases o with
    | none => exact hardwareRunAux_none w rs
    | some s =>
      rw [hardwareRunAux]
      change (let prev := hardwareRunAux n (some s, w) rsInit; _) = _
      rw [ih (some s, w) rsInit, hrs0, htail_init]
      dsimp only
      cases he : indexEncoder n s (rs 0).1 with
      | none =>
        have hnone1 : hardwareRunAux n (none, w) (Fin.init (Fin.tail rs)) = (none, w) :=
          hardwareRunAux_none w _
        have hnone2 : hardwareRunAux n (none, w) (Fin.tail rs) = (none, w) :=
          hardwareRunAux_none w _
        rw [hnone1, hnone2]
      | some e =>
        change (match (hardwareRunAux n (some e.1.2, w ++ [e]) (Fin.init (Fin.tail rs))).1 with
            | none => hardwareRunAux n (some e.1.2, w ++ [e]) (Fin.init (Fin.tail rs))
            | some s' =>
              match indexEncoder n s' (rs (Fin.last (k + 1))).1 with
              | some e' =>
                (some e'.1.2, (hardwareRunAux n (some e.1.2, w ++ [e])
                  (Fin.init (Fin.tail rs))).2 ++ [e'])
              | none => (none, (hardwareRunAux n (some e.1.2, w ++ [e])
                  (Fin.init (Fin.tail rs))).2)) =
          hardwareRunAux n (some e.1.2, w ++ [e]) (Fin.tail rs)
        rw [hlast]
        conv_rhs => rw [hardwareRunAux]

private lemma hardwareRunAux_eq_append_suf {n : ℕ} :
    ∀ {m : ℕ} (o₀ : Option (Fin n)) (u₀ : List (TranspIndex n))
      (ts₀ : Fin m → HardwareRngInput n),
      u₀.length ≤ (hardwareRunAux n (o₀, u₀) ts₀).2.length ∧
        ∃ suf, (hardwareRunAux n (o₀, u₀) ts₀).2 = u₀ ++ suf
  | 0, _, _, _ => ⟨le_rfl, ⟨[], by simp [hardwareRunAux]⟩⟩
  | m + 1, o₀, u₀, ts₀ => by
    rw [hardwareRunAux]
    obtain ⟨hlen, suf, hsuf⟩ := hardwareRunAux_eq_append_suf o₀ u₀ (Fin.init ts₀)
    rcases hpr : hardwareRunAux n (o₀, u₀) (Fin.init ts₀) with ⟨o₁, v₁⟩
    rw [hpr] at hlen hsuf; dsimp only at hlen hsuf
    cases o₁ with
    | none => exact ⟨hlen, suf, hsuf⟩
    | some s₁ =>
      dsimp only
      cases indexEncoder n s₁ (ts₀ (Fin.last m)).1 with
      | none => exact ⟨hlen, suf, hsuf⟩
      | some e₁ => exact ⟨by simp; omega, suf ++ [e₁], by simp [hsuf]⟩

private lemma foldl_romTransWeight_mul {n : ℕ} (acc : ℕ × Fin n) (l : List (TranspIndex n)) :
    (l.foldl (fun a x ↦ (a.1 * romTransWeight n a.2 x, x.1.2)) acc).1 =
      acc.1 * (l.foldl (fun a x ↦ (a.1 * romTransWeight n a.2 x, x.1.2)) (1, acc.2)).1 := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ihl =>
    simp only [List.foldl_cons, one_mul]
    rw [ihl (acc.1 * romTransWeight n acc.2 x, x.1.2),
      ihl (romTransWeight n acc.2 x, x.1.2), mul_assoc]

private lemma card_hardwareRunAux_filter {n : ℕ} :
    ∀ (k : ℕ) (s : Fin n) (u w : List (TranspIndex n)),
      w.length < k →
      (∀ e ∈ w, s < e.1.2) →
      w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) →
      ((Finset.univ : Finset (Fin k → HardwareRngInput n)).filter fun rs ↦
          hardwareRunAux n (some s, u) rs = (none, u ++ w)).card =
        n.factorial ^ (k - (w.length + 1)) *
          (w.foldl (fun (acc : ℕ × Fin n) e ↦
            (acc.1 * romTransWeight n acc.2 e, e.1.2)) (1, s)).1 *
          (((w.getLast?).map fun e ↦ e.1.2).getD s).val.succ.factorial := by
  intro k
  induction k with
  | zero =>
    intro s u w hlt _ _
    omega
  | succ k ih =>
    intro s u w hlt hgt hpair
    let eSplit : (Fin (k + 1) → HardwareRngInput n) ≃
        HardwareRngInput n × (Fin k → HardwareRngInput n) :=
      ⟨fun rs ↦ (rs 0, Fin.tail rs), fun p ↦ Fin.cons p.1 p.2,
        fun rs ↦ Fin.cons_self_tail rs,
        fun ⟨r₀, rs'⟩ ↦ Prod.ext rfl (by simp)⟩
    cases w with
    | nil =>
      simp only [List.append_nil, List.length_nil, zero_add,
        List.foldl_nil, mul_one, List.getLast?_nil, Option.map_none, Option.getD_none,
        Nat.succ_eq_add_one]
      have hfilt : (Finset.univ.filter fun rs : Fin (k + 1) → HardwareRngInput n ↦
            hardwareRunAux n (some s, u) rs = (none, u)) =
          Finset.univ.filter fun rs ↦ indexEncoder n s (rs 0).1 = none := by
        ext rs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hardwareRunAux_step_zero]
        dsimp only
        cases he : indexEncoder n s (rs 0).1 with
        | none =>
          rw [hardwareRunAux_none]; simp
        | some e =>
          refine ⟨fun hEq ↦ ?_, fun hfalse ↦ by cases hfalse⟩
          have hlen_ge := (hardwareRunAux_eq_append_suf (some e.1.2) (u ++ [e])
            (Fin.tail rs)).1
          rw [hEq] at hlen_ge
          simp at hlen_ge
      rw [hfilt, ← Finset.card_map eSplit.toEmbedding]
      have hmap : (Finset.univ.filter fun rs : Fin (k + 1) → HardwareRngInput n ↦
            indexEncoder n s (rs 0).1 = none).map eSplit.toEmbedding =
          (Finset.univ.filter fun r : HardwareRngInput n ↦ indexEncoder n s r.1 = none) ×ˢ
            (Finset.univ : Finset (Fin k → HardwareRngInput n)) := by
        ext ⟨r₀, ts⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
          Equiv.coe_toEmbedding, Finset.mem_product, eSplit]
        refine ⟨fun ⟨rs, h0, hrs⟩ ↦ ?_, fun h0 ↦ ⟨Fin.cons r₀ ts, h0, ?_⟩⟩
        · obtain ⟨rfl, _⟩ := Prod.mk.inj hrs
          exact h0
        · simp [Fin.tail_cons]
      rw [hmap, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        card_hardwareRngInput]
      have hcard_halt : (Finset.univ.filter fun r : HardwareRngInput n ↦
            indexEncoder n s r.1 = none).card = (s.val + 1).factorial := by
        have hbij : (Finset.univ.filter fun r : HardwareRngInput n ↦
              indexEncoder n s r.1 = none).card =
            ((Finset.Icc 1 n.factorial).filter fun r : ℕ ↦ indexEncoder n s r = none).card := by
          refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact ⟨r.2, hr⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ by
            simp only [Finset.mem_filter] at hr
            exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩)
        rw [hbij, card_indexEncoder_eq_none]
      rw [hcard_halt, Nat.add_sub_cancel_right, mul_comm]
    | cons e w' =>
      have hse : s < e.1.2 := hgt e List.mem_cons_self
      have hgt' : ∀ e' ∈ w', e.1.2 < e'.1.2 := fun e' he' ↦
        (List.pairwise_cons.mp hpair).1 e' he'
      have hpair' : w'.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) :=
        (List.pairwise_cons.mp hpair).2
      have hlt' : w'.length < k := by simp at hlt; omega
      have hfilt : (Finset.univ.filter fun rs : Fin (k + 1) → HardwareRngInput n ↦
            hardwareRunAux n (some s, u) rs = (none, u ++ e :: w')) =
          Finset.univ.filter fun rs ↦
            indexEncoder n s (rs 0).1 = some e ∧
              hardwareRunAux n (some e.1.2, u ++ [e]) (Fin.tail rs) =
                (none, (u ++ [e]) ++ w') := by
        ext rs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hardwareRunAux_step_zero]
        dsimp only
        cases he0 : indexEncoder n s (rs 0).1 with
        | none =>
          rw [hardwareRunAux_none]
          refine ⟨fun hEq ↦ ?_, fun ⟨hfalse, _⟩ ↦ by cases hfalse⟩
          have hlen := congrArg (List.length ∘ Prod.snd) hEq
          simp at hlen
        | some e' =>
          constructor
          · intro hEq
            obtain ⟨suf, hsuf⟩ := (hardwareRunAux_eq_append_suf (some e'.1.2) (u ++ [e'])
              (Fin.tail rs)).2
            rw [hEq] at hsuf
            have hcons : e :: w' = e' :: suf := by
              have happ : u ++ (e :: w') = u ++ (e' :: suf) := by
                simpa [List.append_assoc] using hsuf
              exact List.append_cancel_left happ
            obtain ⟨rfl, _⟩ := List.cons.inj hcons
            exact ⟨rfl, by simpa [List.append_assoc] using hEq⟩
          · rintro ⟨hEq, htail⟩
            obtain rfl := Option.some.inj hEq
            simpa [List.append_assoc] using htail
      rw [hfilt, ← Finset.card_map eSplit.toEmbedding]
      have hmap : (Finset.univ.filter fun rs : Fin (k + 1) → HardwareRngInput n ↦
            indexEncoder n s (rs 0).1 = some e ∧
              hardwareRunAux n (some e.1.2, u ++ [e]) (Fin.tail rs) =
                (none, (u ++ [e]) ++ w')).map eSplit.toEmbedding =
          (Finset.univ.filter fun r : HardwareRngInput n ↦ indexEncoder n s r.1 = some e) ×ˢ
            (Finset.univ.filter fun ts : Fin k → HardwareRngInput n ↦
              hardwareRunAux n (some e.1.2, u ++ [e]) ts = (none, (u ++ [e]) ++ w')) := by
        ext ⟨r₀, ts⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Finset.mem_product, eSplit]
        refine ⟨fun ⟨rs, ⟨h0, htail⟩, hrs⟩ ↦ ?_, fun ⟨h0, htail⟩ ↦ ⟨Fin.cons r₀ ts, ?_, ?_⟩⟩
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrs
          exact ⟨h0, htail⟩
        · exact ⟨h0, by simpa [Fin.tail_cons] using htail⟩
        · simp [Fin.tail_cons]
      rw [hmap, Finset.card_product]
      have hcard_step : (Finset.univ.filter fun r : HardwareRngInput n ↦
            indexEncoder n s r.1 = some e).card = romTransWeight n s e := by
        have hbij : (Finset.univ.filter fun r : HardwareRngInput n ↦
              indexEncoder n s r.1 = some e).card =
            ((Finset.Icc 1 n.factorial).filter fun r : ℕ ↦ indexEncoder n s r = some e).card := by
          refine Finset.card_bij (fun r _ ↦ r.1) (fun r hr ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
            exact ⟨r.2, hr⟩) (fun _ _ _ _ h ↦ Subtype.ext h) (fun r hr ↦ by
            simp only [Finset.mem_filter] at hr
            exact ⟨⟨r, hr.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩, rfl⟩)
        rw [hbij, card_indexEncoder_eq_some]
      have ih_w' := ih e.1.2 (u ++ [e]) w' hlt' hgt' hpair'
      rw [hcard_step, ih_w']
      have hlast : (((e :: w').getLast?).map fun x ↦ x.1.2).getD s =
          ((w'.getLast?).map fun x ↦ x.1.2).getD e.1.2 := by
        cases w' with | nil => rfl | cons _ _ => rfl
      rw [show (k + 1) - ((e :: w').length + 1) = k - (w'.length + 1) by simp,
        List.foldl_cons, one_mul, foldl_romTransWeight_mul (romTransWeight n s e, e.1.2) w',
        hlast]
      ring

private lemma romTransWeight_foldl_eq_symmDPFA_wordProb {n : ℕ} (hn : 1 ≤ n) :
    ∀ (s : Fin n) (w : List (TranspIndex n)),
      (∀ e ∈ w, s < e.1.2) →
      w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) →
      (((w.foldl (fun (acc : ℕ × Fin n) e ↦
            (acc.1 * romTransWeight n acc.2 e, e.1.2)) (1, s)).1 *
          (((w.getLast?).map fun e ↦ e.1.2).getD s).val.succ.factorial : ℕ) : ℝ) =
        ((n.factorial ^ (w.length + 1) : ℕ) : ℝ) *
          ((s.val + 1).factorial : ℝ) / (n.factorial : ℝ)
  | s, [], _, _ => by
    simp only [List.foldl_nil, List.getLast?_nil, Option.map_none, Option.getD_none, one_mul,
      List.length_nil, zero_add, pow_one]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    change ((s.val + 1).factorial : ℝ) = _
    field_simp
  | s, e :: w', hgt, hpair => by
    have hse : s < e.1.2 := hgt e List.mem_cons_self
    have hgt' : ∀ e' ∈ w', e.1.2 < e'.1.2 := fun e' he' ↦
      (List.pairwise_cons.mp hpair).1 e' he'
    have hpair' : w'.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) :=
      (List.pairwise_cons.mp hpair).2
    have ih := romTransWeight_foldl_eq_symmDPFA_wordProb hn e.1.2 w' hgt' hpair'
    have hlast : (((e :: w').getLast?).map fun x ↦ x.1.2).getD s =
        ((w'.getLast?).map fun x ↦ x.1.2).getD e.1.2 := by
      cases w' with | nil => rfl | cons _ _ => rfl
    rw [List.foldl_cons, one_mul, foldl_romTransWeight_mul (romTransWeight n s e, e.1.2) w',
      hlast]
    dsimp only
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc]
    have ih' : ((List.foldl (fun acc x ↦ (acc.1 * romTransWeight n acc.2 x, x.1.2))
          (1, e.1.2) w').1 : ℝ) *
          ((((w'.getLast?).map fun x ↦ x.1.2).getD e.1.2).val.succ.factorial : ℝ) =
        ((n.factorial ^ (w'.length + 1) : ℕ) : ℝ) *
          ((e.1.2.val + 1).factorial : ℝ) / (n.factorial : ℝ) := by
      simpa [Nat.cast_mul] using ih
    rw [ih', romTransWeight_of_lt hse]
    have hdvd : (e.1.2.val + 1).factorial ∣ n.factorial * (s.val + 1).factorial :=
      dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial e.1.2.isLt) _
    have hdiv_real : ((n.factorial * (s.val + 1).factorial / (e.1.2.val + 1).factorial : ℕ) : ℝ) =
        ((n.factorial : ℝ) * ((s.val + 1).factorial : ℝ)) /
          ((e.1.2.val + 1).factorial : ℝ) := by
      have hepos : ((e.1.2.val + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_iff hepos]
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hepos : ((e.1.2.val + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hnpos : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [hdiv_real]
    simp only [List.length_cons, pow_succ]
    push_cast
    field_simp

/-- End-to-end word-distribution equivalence between `n`-round execution of `hardwareStep`
(`hardwareRun n hn ram₀`) and `symmDPFA n hn`: for every transposition word
`w : List (TranspIndex n)`, the fraction of RNG input sequences `rs : Fin n → HardwareRngInput n`
emitting `w` equals `(symmDPFA n hn).wordProb w`. -/
theorem hardwareRun_prob_word_eq_symmDPFA {α : Type*} {n : ℕ} (hn : 1 ≤ n) (ram₀ : Fin n → α)
    (w : List (TranspIndex n)) :
    (((Finset.univ : Finset (Fin n → HardwareRngInput n)).filter fun rs ↦
        hardwareRunWord n hn ram₀ rs = w).card : ℝ) /
        (Fintype.card (Fin n → HardwareRngInput n) : ℝ) =
      (symmDPFA n hn).wordProb w := by
  have hind : (Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
        hardwareRunWord n hn ram₀ rs = w) =
      Finset.univ.filter fun rs ↦ hardwareRunWord n hn id rs = w := by
    ext rs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [(hardwareRunWord_independent n hn ram₀ id rs).2]
  rw [hind, Fintype.card_fun, Fintype.card_fin, card_hardwareRngInput, symmDPFA_wordProb hn w]
  by_cases hw : w ∈ symmCanonicalLanguage n
  · rw [ite_eq_left hw]
    have hfilt : (Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
          hardwareRunWord n hn id rs = w) =
        Finset.univ.filter fun rs ↦
          hardwareRunAux n (some ⟨0, hn⟩, []) rs = (none, [] ++ w) := by
      ext rs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.nil_append]
      rw [hardwareRunAux_eq_hardwareRun hn rs, hardwareRunState_eq_none_at_n hn id rs]
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ (Prod.mk.inj h).2⟩
    have hgt : ∀ e ∈ w, (⟨0, hn⟩ : Fin n) < e.1.2 := fun e _ ↦ Nat.zero_lt_of_lt e.2
    have hpair : w.Pairwise (fun e₁ e₂ ↦ e₁.1.2 < e₂.1.2) :=
      (mem_symmCanonicalLanguage_iff hn).mp hw
    have hlt : w.length < n :=
      Nat.lt_of_le_of_lt (length_le_of_mem_symmCanonicalLanguage hw) (Nat.sub_lt hn Nat.one_pos)
    rw [hfilt, card_hardwareRunAux_filter n ⟨0, hn⟩ [] w hlt hgt hpair, Nat.cast_mul, Nat.cast_mul]
    have hfold := romTransWeight_foldl_eq_symmDPFA_wordProb hn ⟨0, hn⟩ w hgt hpair
    have hpow : (n.factorial ^ (n - (w.length + 1)) : ℝ) * (n.factorial ^ (w.length + 1) : ℝ) =
        (n.factorial : ℝ) ^ n := by
      rw [← pow_add, show n - (w.length + 1) + (w.length + 1) = n by omega]
    have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [mul_assoc, ← Nat.cast_mul, hfold, Nat.cast_pow, Nat.cast_pow]
    have hgoal_eq :
        ((n.factorial : ℝ) ^ (n - (w.length + 1)) *
            ((n.factorial : ℝ) ^ (w.length + 1) * ((0 + 1 : ℕ).factorial : ℝ) /
              (n.factorial : ℝ))) /
          ((n.factorial ^ n : ℕ) : ℝ) =
        1 / (n.factorial : ℝ) := by
      rw [Nat.cast_pow, mul_div_assoc', ← mul_assoc, hpow]
      simp only [zero_add, Nat.factorial_one, Nat.cast_one, mul_one]
      field_simp
    simpa only [Fin.val_mk] using hgoal_eq
  · rw [ite_eq_right hw]
    have hempty : Finset.univ.filter (fun rs : Fin n → HardwareRngInput n ↦
          hardwareRunWord n hn id rs = w) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro rs _ heq
      have hmem := (hardwareRun_invariant hn id rs).1
      rw [heq] at hmem
      exact hw hmem
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]

/-- End-to-end uniform permutation generation of the hardware device: executing `hardwareStep`
for `n` clock rounds (`1 ≤ n`) starting from `(some 0, id)` produces every permutation
`σ : Equiv.Perm (Fin n)` in the DPRAM (`hardwareRunRam n hn id rs`) with exact probability `1 / n!`
over uniform `rs : Fin n → HardwareRngInput n`. -/
theorem hardwareRun_uniform_perm_prob {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    (((Finset.univ : Finset (Fin n → HardwareRngInput n)).filter fun rs ↦
        hardwareRunRam n hn id rs = σ).card : ℝ) /
        (Fintype.card (Fin n → HardwareRngInput n) : ℝ) =
      1 / (n.factorial : ℝ) := by
  let S : Finset (List (TranspIndex n)) :=
    (Finset.univ : Finset {w : List (TranspIndex n) // w ∈ symmCanonicalLanguage n}).map
      ⟨Subtype.val, Subtype.val_injective⟩
  have hram : ∀ rs : Fin n → HardwareRngInput n,
      hardwareRunRam n hn id rs = σ ↔
        wordEval transpToPerm (posWord (hardwareRunWord n hn id rs)) = σ := by
    intro rs
    have hcomp := hardwareRunRam_eq_wordEval n hn id rs
    change hardwareRunRam n hn id rs =
        ⇑(wordEval transpToPerm (posWord (hardwareRunWord n hn id rs))) at hcomp
    exact ⟨fun h ↦ Equiv.coe_fn_injective (hcomp.symm.trans h),
      fun h ↦ hcomp.trans (congrArg DFunLike.coe h)⟩
  have hfilt : (Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
        hardwareRunRam n hn id rs = σ) =
      (S.filter fun w ↦ wordEval transpToPerm (posWord w) = σ).biUnion fun w ↦
        Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
          hardwareRunWord n hn id rs = w := by
    ext rs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_map, Function.Embedding.coeFn_mk, S]
    constructor
    · intro hrs
      refine ⟨hardwareRunWord n hn id rs,
        ⟨⟨⟨hardwareRunWord n hn id rs, (hardwareRun_invariant hn id rs).1⟩, rfl⟩,
          (hram rs).mp hrs⟩, rfl⟩
    · rintro ⟨w, ⟨_, hw⟩, hword⟩
      exact (hram rs).mpr (hword ▸ hw)
  have hdisj : Set.PairwiseDisjoint
      (↑(S.filter fun w ↦ wordEval transpToPerm (posWord w) = σ) : Set (List (TranspIndex n)))
      (fun w ↦ Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
        hardwareRunWord n hn id rs = w) := by
    intro w₁ _ w₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro rs h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  rw [hfilt, Finset.card_biUnion hdisj, Nat.cast_sum, Finset.sum_div]
  have hterm : ∀ w ∈ S.filter (fun w ↦ wordEval transpToPerm (posWord w) = σ),
      ((Finset.univ.filter fun rs : Fin n → HardwareRngInput n ↦
          hardwareRunWord n hn id rs = w).card : ℝ) /
        (Fintype.card (Fin n → HardwareRngInput n) : ℝ) =
      if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0 := by
    intro w hw
    rw [hardwareRun_prob_word_eq_symmDPFA hn id w, ite_eq_left (Finset.mem_filter.mp hw).2]
  rw [Finset.sum_congr rfl hterm]
  have hsum_eq : (∑ w ∈ S.filter (fun w ↦ wordEval transpToPerm (posWord w) = σ),
        if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0) =
      ∑' w : List (TranspIndex n),
        if wordEval transpToPerm (posWord w) = σ then (symmDPFA n hn).wordProb w else 0 := by
    rw [eq_comm]
    refine tsum_eq_sum fun w hw ↦ ?_
    by_cases hcond : wordEval transpToPerm (posWord w) = σ
    · have hnot : w ∉ symmCanonicalLanguage n := fun hmem ↦
        hw (Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨⟨w, hmem⟩, Finset.mem_univ _, rfl⟩, hcond⟩)
      rw [ite_eq_left hcond, symmDPFA_wordProb hn w, ite_eq_right hnot]
    · rw [ite_eq_right hcond]
  rw [hsum_eq]
  exact symmDPFA_tsum_wordEval_eq hn σ

end HardwareMultiRoundSimulation

end Papers.arxiv_2311_16347
