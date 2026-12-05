module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovanni Pighizzini, Luca Prigioniero,
   "Once-Marking and Always-Marking 1-Limited Automata", arXiv:2309.02763,
   https://arxiv.org/abs/2309.02763, DOI: https://doi.org/10.4204/EPTCS.386.17. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2309_02763.Defs
public import Papers.arxiv_2309_02763.OnceMarkingAutomaton

import Papers.arxiv_2309_02763.LowerBounds
import Papers.arxiv_2309_02763.TransitionTables

/-!
# Language Equivalence for `omAutomatonK` and Theorems 1, 3, and 4

This module proves `(omAutomatonK n hn).language = langK n` for the `(10 * n + 1)`-state sweeping
once-marking `1`-limited automaton constructed in `OnceMarkingAutomaton.lean`, and deduces
Theorems 1 (`th:Kn`), 3 (`th:KnOnceMarking`), and 4 (`th:boundsOnceMaking`) of Giovanni Pighizzini
and Luca Prigioniero, *"Once-Marking and Always-Marking 1-Limited Automata"* (`arXiv:2309.02763`).

## Main results

- `omAutomatonK_language`: `(omAutomatonK n hn).language = langK n` for all `n > 0`.
- `langK_accepted_by_linear_oneLA`: **Theorem 1 (`th:Kn`, `main.tex:582-587`)**.
- `langK_accepted_by_sweeping_omLA`: **Theorem 3 (`th:KnOnceMarking`, `main.tex:692-696`)**.
- `omLA_simulation_bounds`: **Theorem 4 (`th:boundsOnceMaking`, `main.tex:739-743`)** — matching
  exponential (`1NFA`/`2NFA`) and double-exponential (`1DFA`) bounds for `OM-1-LA`s.
-/

public section

namespace Papers.arxiv_2309_02763

/-! ### Deterministic Phase-2 Macro-Steps and Language Equivalence `L(omAutomatonK n) = K_n` -/

section LanguageProof

/-- A macro-step along which every source configuration is not `sweep1Before` and not halted. -/
private inductive Phase2Run {n : ℕ} (hn : 0 < n) (w : List Bool) :
    OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w →
    OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w → Prop
  | refl (c) : Phase2Run hn w c c
  | head {a b c} :
      (∀ k, a.state ≠ .sweep1Before k) →
      a.pos.val ≤ w.length + 1 →
      (omAutomatonK n hn).Step w a b →
      Phase2Run hn w b c →
      Phase2Run hn w a c

private lemma phase2Run_trans {n : ℕ} {hn : 0 < n} {w : List Bool} {a b c}
    (h1 : Phase2Run hn w a b) (h2 : Phase2Run hn w b c) : Phase2Run hn w a c := by
  induction h1 with
  | refl => exact h2
  | head hq hp hs _ ih => exact Phase2Run.head hq hp hs (ih h2)

private lemma phase2Run_to_rtg {n : ℕ} {hn : 0 < n} {w : List Bool} {a b}
    (h : Phase2Run hn w a b) : Relation.ReflTransGen ((omAutomatonK n hn).Step w) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | head _ _ hs _ ih => exact Relation.ReflTransGen.head hs ih

/-- Determinism of Phase 2 lets us advance an accepting suffix across any `Phase2Run`. -/
private lemma phase2Run_advance_accept {n : ℕ} {hn : 0 < n} {w : List Bool} {a b c_acc}
    (hrun : Phase2Run hn w a b)
    (hacc : (omAutomatonK n hn).IsAcceptingCfg c_acc)
    (hreach : Relation.ReflTransGen ((omAutomatonK n hn).Step w) a c_acc) :
    Relation.ReflTransGen ((omAutomatonK n hn).Step w) b c_acc := by
  induction hrun with
  | refl => exact hreach
  | @head u v z hq hp huv _ ih =>
    rcases Relation.ReflTransGen.cases_head hreach with rfl | ⟨v', huv', hrest⟩
    · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc
      omega
    · have hv : v' = v := omAutomatonK_step_unique_of_not_sweep1Before hn hq huv' huv
      subst hv
      exact ih hrest

private lemma step_phase2_cell {n : ℕ} (hn : 0 < n) {w : List Bool} {m : Fin w.length}
    {q q' : OMStateK n} {p p' : ℕ} (hp1 : 1 ≤ p) (hple : p ≤ w.length)
    {γ : MarkedSym Bool} {d : Dir} (hp' : p' = d.stepPos p)
    (htr : (q', γ, d) ∈ (omAutomatonK n hn).step q (.sym (tapeMarked w m ⟨p - 1, by omega⟩))) :
    (omAutomatonK n hn).Step w
      ⟨q, ⟨p, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨q', ⟨p', by cases d <;> simp at hp' <;> omega⟩, tapeMarked w m, visAll w⟩ := by
  rw [OneLimitedAutomaton.step_cell_iff _ (by simp; omega) (by simp; omega)]
  refine ⟨γ, d, htr, by simp [hp'], ?_, ?_⟩
  · simp
  · funext i
    by_cases hi : i = ⟨p - 1, by omega⟩
    · rw [hi, Function.update_self]; simp
    · rw [Function.update_of_ne hi]

private lemma idx_last_lt {n B : ℕ} (hn : 0 < n) (hB : 2 ≤ B) (k : ℕ) :
    B * n - 1 - k < B * n := by
  have hpos : 0 < B * n := Nat.mul_pos (by omega) hn
  omega

private lemma run_readLastBlock {n : ℕ} (hn : 0 < n) {w : List Bool} {B : ℕ}
    (hB : 2 ≤ B) (hlen : w.length = B * n) {m : Fin w.length}
    (hm_lt : m.val + 1 ≤ (B - 1) * n) (i : Fin n) :
    Phase2Run hn w
      ⟨.readLastBlock i, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨.seekMarked (w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _))
          (decMod hn ⟨0, hn⟩),
        ⟨B * n - i.val - 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  have hB1 : (B - 1) * n = B * n - n := by
    cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
  have hBn_ge : n ≤ B * n := by
    have := Nat.mul_le_mul_right n (show 1 ≤ B by omega); simpa using this
  have hgen : ∀ k (hk : k ≤ i.val),
      Phase2Run hn w
        ⟨.readLastBlock ⟨k, by omega⟩, ⟨B * n - (i.val - k), by omega⟩,
          tapeMarked w m, visAll w⟩
        ⟨.seekMarked (w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _))
            (decMod hn ⟨0, hn⟩),
          ⟨B * n - i.val - 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
    intro k
    induction k with
    | zero =>
      intro _
      have hp1 : 1 ≤ B * n - i.val := by have := i.isLt; omega
      have hple : B * n - i.val ≤ w.length := by rw [hlen]; omega
      have hne_m : (⟨B * n - i.val - 1, by omega⟩ : Fin w.length) ≠ m := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; have := i.isLt; omega
      have hidx : B * n - i.val - 1 = B * n - 1 - i.val := by omega
      have htr : (.seekMarked (w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _))
            (decMod hn ⟨0, hn⟩),
            .unmarked (w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)), Dir.left) ∈
          (omAutomatonK n hn).step (.readLastBlock ⟨0, hn⟩)
            (.sym (tapeMarked w m ⟨B * n - i.val - 1, by omega⟩)) := by
        simp only [tapeMarked_apply, hne_m, ite_false]
        simp [hidx]
      have hs := step_phase2_cell hn hp1 hple (p' := B * n - i.val - 1) rfl htr
      exact Phase2Run.head (by intro _; simp) (by simp; omega)
        (by simpa [Nat.sub_zero] using hs) (Phase2Run.refl _)
    | succ k ih =>
      intro hk
      set p := B * n - (i.val - (k + 1))
      have hp1 : 1 ≤ p := by have := i.isLt; omega
      have hple : p ≤ w.length := by rw [hlen]; omega
      have hne_m : (⟨p - 1, by omega⟩ : Fin w.length) ≠ m := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; have := i.isLt; omega
      have hdec : decMod hn ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := by
        ext; simp only [decMod_val]
        have : k + 1 + n - 1 = k + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have htr : (.readLastBlock ⟨k, by omega⟩, .unmarked (w[p - 1]'(by omega)), Dir.left) ∈
          (omAutomatonK n hn).step (.readLastBlock ⟨k + 1, by omega⟩)
            (.sym (tapeMarked w m ⟨p - 1, by omega⟩)) := by
        simp [hne_m, hdec]
      have hnext : B * n - (i.val - k) = Dir.stepPos p Dir.left := by
        simp only [Dir.stepPos_left, p]; omega
      have hs := step_phase2_cell hn hp1 hple hnext htr
      exact Phase2Run.head (by intro _; simp) (by simp; omega) hs (ih (by omega))
  have h := hgen i.val le_rfl
  simpa only [Nat.sub_self, Nat.sub_zero, Fin.eta] using h

private lemma run_seekMarked {n : ℕ} (hn : 0 < n) {w : List Bool} {m : Fin w.length}
    (hm_mod : (m.val + 1) % n = 0) (i : Fin n) (sym : Bool) :
    ∀ (d : ℕ) (hd : m.val + 1 + d ≤ w.length),
      Phase2Run hn w
        ⟨.seekMarked sym ⟨(i.val + (m.val + 1 + d)) % n, Nat.mod_lt _ hn⟩,
          ⟨m.val + 1 + d, by omega⟩, tapeMarked w m, visAll w⟩
        ⟨.seekMarked sym i, ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  intro d
  induction d with
  | zero =>
    intro _
    have hmod : (i.val + (m.val + 1 + 0)) % n = i.val := by
      rw [Nat.add_zero, Nat.add_mod, hm_mod, Nat.add_zero, Nat.mod_mod,
        Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(i.val + (m.val + 1 + 0)) % n, Nat.mod_lt _ hn⟩ : Fin n) = i :=
      Fin.ext hmod
    simpa [hfin] using Phase2Run.refl (hn := hn) (w := w)
      ⟨.seekMarked sym i, ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩
  | succ d ih =>
    intro hd
    set p := m.val + 1 + (d + 1)
    have hne_m : (⟨p - 1, by omega⟩ : Fin w.length) ≠ m := by
      intro heq; have := congrArg Fin.val heq; simp [p] at this; omega
    have hdec : decMod hn ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩ =
        ⟨(i.val + (m.val + 1 + d)) % n, Nat.mod_lt _ hn⟩ := by
      rw [decMod_of_mod hn (by omega)]
      ext; simp [p]
    have htr : (.seekMarked sym ⟨(i.val + (m.val + 1 + d)) % n, Nat.mod_lt _ hn⟩,
          .unmarked (w[p - 1]'(by omega)), Dir.left) ∈
        (omAutomatonK n hn).step
          (.seekMarked sym ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩)
          (.sym (tapeMarked w m ⟨p - 1, by omega⟩)) := by
      simp [hne_m, hdec]
    have hnext : m.val + 1 + d = Dir.stepPos p Dir.left := by simp [p]
    have hs := step_phase2_cell hn (by omega : 1 ≤ p) (by omega) hnext htr
    exact Phase2Run.head (by intro _; simp) (by simp; omega) hs (ih (by omega))

private lemma run_seekTarget {n : ℕ} (hn : 0 < n) {w : List Bool} {m : Fin w.length}
    (hm_ge : n ≤ m.val + 1) (i : Fin n) (sym : Bool) :
    ∀ k (hk : k < i.val),
      Phase2Run hn w
        ⟨.seekTarget sym ⟨k, by omega⟩, ⟨m.val + 1 - (i.val - k), by have := m.isLt; omega⟩,
          tapeMarked w m, visAll w⟩
        ⟨.seekTarget sym ⟨0, hn⟩, ⟨m.val + 1 - i.val, by have := m.isLt; omega⟩,
          tapeMarked w m, visAll w⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using Phase2Run.refl (hn := hn) (w := w)
      ⟨.seekTarget sym ⟨0, hn⟩, ⟨m.val + 1 - i.val, by have := m.isLt; omega⟩,
        tapeMarked w m, visAll w⟩
  | succ k ih =>
    intro hk
    set p := m.val + 1 - (i.val - (k + 1))
    have hp1 : 1 ≤ p := by have := i.isLt; omega
    have hple : p ≤ w.length := by have := m.isLt; omega
    have hne_m : (⟨p - 1, by omega⟩ : Fin w.length) ≠ m := by
      intro heq; have := congrArg Fin.val heq; simp [p] at this; omega
    have hdec : decMod hn ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := by
      ext; simp only [decMod_val]
      have : k + 1 + n - 1 = k + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have htr : (.seekTarget sym ⟨k, by omega⟩, .unmarked (w[p - 1]'(by omega)), Dir.left) ∈
        (omAutomatonK n hn).step (.seekTarget sym ⟨k + 1, by omega⟩)
          (.sym (tapeMarked w m ⟨p - 1, by omega⟩)) := by
      simp [hne_m, hdec]
    have hnext : m.val + 1 - (i.val - k) = Dir.stepPos p Dir.left := by
      simp only [Dir.stepPos_left, p]; have := i.isLt; omega
    have hs := step_phase2_cell hn hp1 hple hnext htr
    exact Phase2Run.head (by intro _; simp) (by simp; omega) hs (ih (by omega))

private lemma run_matched {n : ℕ} (hn : 0 < n) {w : List Bool} {m : Fin w.length} (i : Fin n) :
    ∀ p (hp : p ≤ m.val),
      Phase2Run hn w
        ⟨.matched ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩, ⟨p, by have := m.isLt; omega⟩,
          tapeMarked w m, visAll w⟩
        ⟨.returnRight i, ⟨1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  intro p
  induction p with
  | zero =>
    intro _
    have hmod : (i.val + 0) % n = i.val := by rw [Nat.add_zero, Nat.mod_eq_of_lt i.isLt]
    have hfin : (⟨(i.val + 0) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hmod
    refine Phase2Run.head (by intro _; simp) (by simp) ?_ (Phase2Run.refl _)
    rw [OneLimitedAutomaton.step_lend_iff _ rfl]
    refine ⟨.unmarked false, ?_, rfl, rfl, rfl⟩
    rw [hfin]
    simp
  | succ p ih =>
    intro hp
    have hne_m : (⟨p, by have := m.isLt; omega⟩ : Fin w.length) ≠ m := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    have hdec : decMod hn ⟨(i.val + (p + 1)) % n, Nat.mod_lt _ hn⟩ =
        ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩ := by
      rw [decMod_of_mod hn (by omega)]; simp
    have htr : (.matched ⟨(i.val + p) % n, Nat.mod_lt _ hn⟩,
          .unmarked (w[p]'(by have := m.isLt; omega)), Dir.left) ∈
        (omAutomatonK n hn).step (.matched ⟨(i.val + (p + 1)) % n, Nat.mod_lt _ hn⟩)
          (.sym (tapeMarked w m ⟨p, by have := m.isLt; omega⟩)) := by
      simp [hne_m, hdec]
    have hs := step_phase2_cell hn (by omega : 1 ≤ p + 1) (by have := m.isLt; omega)
      (p' := p) rfl htr
    exact Phase2Run.head (by intro _; simp) (by simp; have := m.isLt; omega) hs (ih (by omega))

private lemma run_returnRight {n : ℕ} (hn : 0 < n) {w : List Bool} {m : Fin w.length} (i : Fin n) :
    ∀ k (hk : k ≤ w.length),
      Phase2Run hn w
        ⟨.returnRight i, ⟨w.length + 1 - k, by omega⟩, tapeMarked w m, visAll w⟩
        ⟨.returnRight i, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    simpa using Phase2Run.refl (hn := hn) (w := w)
      ⟨.returnRight i, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩
  | succ k ih =>
    intro hk
    set p := w.length + 1 - (k + 1)
    have htr : (.returnRight i, tapeMarked w m ⟨p - 1, by omega⟩, Dir.right) ∈
        (omAutomatonK n hn).step (.returnRight i)
          (.sym (tapeMarked w m ⟨p - 1, by omega⟩)) := by
      simp
    have hnext : w.length + 1 - k = Dir.stepPos p Dir.right := by
      simp only [Dir.stepPos_right, p]; omega
    have hs := step_phase2_cell hn (by omega : 1 ≤ p) (by omega) hnext htr
    exact Phase2Run.head (by intro _; simp) (by simp; omega) hs (ih (by omega))

/-- Shared Phase-2 prefix of round `i`: runs deterministically from `(readLastBlock i, B * n)`
to `(seekMarked w[B * n - 1 - i] i, m + 1)`. -/
private lemma run_round_to_mark {n : ℕ} (hn : 0 < n) {w : List Bool} {B : ℕ}
    (hB : 2 ≤ B) (hlen : w.length = B * n) {m : Fin w.length}
    (hm_mod : (m.val + 1) % n = 0) (hm_lt : m.val + 1 ≤ (B - 1) * n) (i : Fin n) :
    Phase2Run hn w
      ⟨.readLastBlock i, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨.seekMarked (w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)) i,
        ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  have hB1 : (B - 1) * n = B * n - n := by
    cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
  set sym := w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)
  have h1 := run_readLastBlock hn hB hlen hm_lt i
  set d := B * n - i.val - 1 - (m.val + 1)
  have hd_eq : m.val + 1 + d = B * n - i.val - 1 := by
    have := i.isLt; omega
  have hdec0 : decMod hn ⟨0, hn⟩ = ⟨(i.val + (m.val + 1 + d)) % n, Nat.mod_lt _ hn⟩ := by
    rw [hd_eq]
    ext
    simp only [decMod_val, Nat.zero_add]
    have h2 : i.val + (B * n - i.val - 1) = (B - 1) * n + (n - 1) := by
      have := i.isLt; omega
    rw [h2, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod]
  have h2 := run_seekMarked hn hm_mod i sym d (by omega)
  refine phase2Run_trans h1 ?_
  have hcfg : (⟨.seekMarked sym (decMod hn ⟨0, hn⟩), ⟨B * n - i.val - 1, by omega⟩,
      tapeMarked w m, visAll w⟩ : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w) =
      ⟨.seekMarked sym ⟨(i.val + (m.val + 1 + d)) % n, Nat.mod_lt _ hn⟩,
        ⟨m.val + 1 + d, by omega⟩, tapeMarked w m, visAll w⟩ := by
    ext
    · rw [hdec0]
    · simp [hd_eq]
    · rfl
    · rfl
  rw [hcfg]
  exact h2

/-- Single round `i` of Phase 2: given `w[m - i] = w[B * n - 1 - i]`, runs deterministically from
`(readLastBlock i, pos = B * n)` to `(returnRight i, pos = w.length + 1)`. -/
private lemma run_round_of_match {n : ℕ} (hn : 0 < n) {w : List Bool} {B : ℕ}
    (hB : 2 ≤ B) (hlen : w.length = B * n) {m : Fin w.length}
    (hm_mod : (m.val + 1) % n = 0) (hm_lt : m.val + 1 ≤ (B - 1) * n) (i : Fin n)
    (heq : w[m.val - i.val]'(by have := m.isLt; omega) =
           w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)) :
    Phase2Run hn w
      ⟨.readLastBlock i, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨.returnRight i, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
  have hm_ge : n ≤ m.val + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hm_mod)
  set sym := w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)
  have h12 := run_round_to_mark hn hB hlen hm_mod hm_lt i
  have h_to_matched : Phase2Run hn w
      ⟨.seekMarked sym i, ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨.matched ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩,
        ⟨m.val - i.val, by have := m.isLt; omega⟩, tapeMarked w m, visAll w⟩ := by
    by_cases hi0 : i.val = 0
    · have hwm : w[m] = sym := by simpa [hi0, sym] using heq
      have hdec_i : decMod hn i = ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩ := by
        have hi_eq : i = ⟨(i.val + (m.val + 1)) % n, Nat.mod_lt _ hn⟩ := by
          apply Fin.ext
          change i.val = (i.val + (m.val + 1)) % n
          rw [Nat.add_mod, hm_mod, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
        conv_lhs => rw [hi_eq]
        rw [decMod_of_mod hn (by omega)]
        ext; simp [hi0]
      have htr : (.matched ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩,
            .marked w[m], Dir.left) ∈
          (omAutomatonK n hn).step (.seekMarked sym i)
            (.sym (tapeMarked w m ⟨m.val + 1 - 1, by have := m.isLt; omega⟩)) := by
        simp [hi0, hwm, hdec_i]
      have hnext : m.val - i.val = Dir.stepPos (m.val + 1) Dir.left := by simp [hi0]
      have hs := step_phase2_cell hn (by omega : 1 ≤ m.val + 1) (by have := m.isLt; omega)
        hnext htr
      exact Phase2Run.head (by intro _; simp) (by simp) hs (Phase2Run.refl _)
    · have hdec_i : decMod hn i = ⟨i.val - 1, by omega⟩ := by
        ext; simp only [decMod_val]
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have htr_m : (.seekTarget sym ⟨i.val - 1, by omega⟩, .marked w[m], Dir.left) ∈
          (omAutomatonK n hn).step (.seekMarked sym i)
            (.sym (tapeMarked w m ⟨m.val + 1 - 1, by have := m.isLt; omega⟩)) := by
        simp [hi0, hdec_i]
      have hs_m := step_phase2_cell hn (by omega : 1 ≤ m.val + 1) (by have := m.isLt; omega)
        (p' := m.val) rfl htr_m
      have hstep_m : Phase2Run hn w
          ⟨.seekMarked sym i, ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩
          ⟨.seekTarget sym ⟨i.val - 1, by omega⟩, ⟨m.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩ :=
        Phase2Run.head (by intro _; simp) (by simp) hs_m (Phase2Run.refl _)
      have hst : Phase2Run hn w
          ⟨.seekTarget sym ⟨i.val - 1, by omega⟩, ⟨m.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩
          ⟨.seekTarget sym ⟨0, hn⟩, ⟨m.val + 1 - i.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩ := by
        have h := run_seekTarget hn hm_ge i sym (i.val - 1) (by omega)
        have hpos_eq : m.val + 1 - (i.val - (i.val - 1)) = m.val := by omega
        simpa [hpos_eq] using h
      have hne_m : (⟨m.val + 1 - i.val - 1, by have := m.isLt; omega⟩ : Fin w.length) ≠ m := by
        intro heq_m; have := congrArg Fin.val heq_m; simp at this; omega
      have hidx_eq : m.val + 1 - i.val - 1 = m.val - i.val := by omega
      have hwm : w[m.val + 1 - i.val - 1]'(by have := m.isLt; omega) = sym := by
        simpa [hidx_eq, sym] using heq
      have hdec0_m : decMod hn ⟨0, hn⟩ = ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩ := by
        have h0_eq : (⟨0, hn⟩ : Fin n) = ⟨(i.val + (m.val + 1 - i.val)) % n, Nat.mod_lt _ hn⟩ := by
          apply Fin.ext
          change 0 = (i.val + (m.val + 1 - i.val)) % n
          have hsum : i.val + (m.val + 1 - i.val) = m.val + 1 := by
            have := i.isLt; omega
          rw [hsum, hm_mod]
        conv_lhs => rw [h0_eq]
        rw [decMod_of_mod hn (by have := i.isLt; omega)]
        apply Fin.ext
        change (i.val + (m.val + 1 - i.val - 1)) % n = (i.val + (m.val - i.val)) % n
        rw [hidx_eq]
      have htr_t : (.matched ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩,
            .unmarked sym, Dir.left) ∈
          (omAutomatonK n hn).step (.seekTarget sym ⟨0, hn⟩)
            (.sym (tapeMarked w m ⟨m.val + 1 - i.val - 1, by have := m.isLt; omega⟩)) := by
        simp [hne_m, hwm, hdec0_m]
      have hnext_t : m.val - i.val = Dir.stepPos (m.val + 1 - i.val) Dir.left := by
        simp only [Dir.stepPos_left]; omega
      have hs_t := step_phase2_cell hn (by have := i.isLt; omega : 1 ≤ m.val + 1 - i.val)
        (by have := m.isLt; omega) hnext_t htr_t
      have hstep_t : Phase2Run hn w
          ⟨.seekTarget sym ⟨0, hn⟩, ⟨m.val + 1 - i.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩
          ⟨.matched ⟨(i.val + (m.val - i.val)) % n, Nat.mod_lt _ hn⟩,
            ⟨m.val - i.val, by have := m.isLt; omega⟩, tapeMarked w m, visAll w⟩ :=
        Phase2Run.head (by intro _; simp) (by simp; have := m.isLt; omega) hs_t (Phase2Run.refl _)
      exact phase2Run_trans (phase2Run_trans hstep_m hst) hstep_t
  have h3 := run_matched hn i (m.val - i.val) (Nat.sub_le _ _)
  have h4 := run_returnRight hn (m := m) i w.length le_rfl
  have h4' : Phase2Run hn w
      ⟨.returnRight i, ⟨1, by omega⟩, tapeMarked w m, visAll w⟩
      ⟨.returnRight i, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
    simpa [Nat.add_sub_cancel_left] using h4
  exact phase2Run_trans (phase2Run_trans (phase2Run_trans h12 h_to_matched) h3) h4'

/-- Soundness of round `i`: if `accept` is reachable from `(readLastBlock i, pos = B * n)`, then
`w[m - i] = w[B * n - 1 - i]` and if `i + 1 < n` then `accept` is reachable from round `i + 1`. -/
private lemma round_sound_step {n : ℕ} (hn : 0 < n) {w : List Bool} {B : ℕ}
    (hB : 2 ≤ B) (hlen : w.length = B * n) {m : Fin w.length}
    (hm_mod : (m.val + 1) % n = 0) (hm_lt : m.val + 1 ≤ (B - 1) * n) (i : Fin n)
    {c_acc : OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w}
    (hacc : (omAutomatonK n hn).IsAcceptingCfg c_acc)
    (hreach : Relation.ReflTransGen ((omAutomatonK n hn).Step w)
      ⟨.readLastBlock i, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ c_acc) :
    w[m.val - i.val]'(by have := m.isLt; omega) =
      w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _) ∧
    (∀ hi : i.val + 1 < n,
      Relation.ReflTransGen ((omAutomatonK n hn).Step w)
        ⟨.readLastBlock ⟨i.val + 1, hi⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ c_acc) := by
  have hm_ge : n ≤ m.val + 1 :=
    Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hm_mod)
  set sym := w[B * n - 1 - i.val]'(by rw [hlen]; exact idx_last_lt hn hB _)
  have hr_at_m := phase2Run_advance_accept
    (run_round_to_mark hn hB hlen hm_mod hm_lt i) hacc hreach
  have hmatch : w[m.val - i.val]'(by have := m.isLt; omega) = sym := by
    by_cases hi0 : i.val = 0
    · rcases Relation.ReflTransGen.cases_head hr_at_m with rfl | ⟨nxt, hst, _⟩
      · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc; simp at hacc
      · rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp)] at hst
        rcases hst with ⟨_, _, htr, -, -, -⟩
        have hidx : (⟨(m.val + 1) - 1, by have := m.isLt; omega⟩ : Fin w.length) = m :=
          Fin.ext (by simp)
        rw [hidx] at htr
        simp only [tapeMarked_apply, ite_true, omAutomatonK_step_seekMarked_marked, hi0,
          ite_true] at htr
        split_ifs at htr with heq
        · simpa [hi0, sym] using heq
        · exact False.elim htr
    · have hdec_i : decMod hn i = ⟨i.val - 1, by omega⟩ := by
        ext; simp only [decMod_val]
        have : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have htr_m : (.seekTarget sym ⟨i.val - 1, by omega⟩, .marked w[m], Dir.left) ∈
          (omAutomatonK n hn).step (.seekMarked sym i)
            (.sym (tapeMarked w m ⟨m.val + 1 - 1, by have := m.isLt; omega⟩)) := by
        simp [hi0, hdec_i]
      have hs_m := step_phase2_cell hn (by omega : 1 ≤ m.val + 1) (by have := m.isLt; omega)
        (p' := m.val) rfl htr_m
      have hstep_m : Phase2Run hn w
          ⟨.seekMarked sym i, ⟨m.val + 1, by omega⟩, tapeMarked w m, visAll w⟩
          ⟨.seekTarget sym ⟨i.val - 1, by omega⟩, ⟨m.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩ :=
        Phase2Run.head (by intro _; simp) (by simp) hs_m (Phase2Run.refl _)
      have hst : Phase2Run hn w
          ⟨.seekTarget sym ⟨i.val - 1, by omega⟩, ⟨m.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩
          ⟨.seekTarget sym ⟨0, hn⟩, ⟨m.val + 1 - i.val, by have := m.isLt; omega⟩,
            tapeMarked w m, visAll w⟩ := by
        have h := run_seekTarget hn hm_ge i sym (i.val - 1) (by omega)
        have hpos_eq : m.val + 1 - (i.val - (i.val - 1)) = m.val := by omega
        simpa [hpos_eq] using h
      have hr_at_t := phase2Run_advance_accept (phase2Run_trans hstep_m hst) hacc hr_at_m
      rcases Relation.ReflTransGen.cases_head hr_at_t with rfl | ⟨nxt, hstep_t, _⟩
      · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc; simp at hacc
      · rw [OneLimitedAutomaton.step_cell_iff _ (by simp; have := i.isLt; omega)
          (by simp; have := m.isLt; omega)] at hstep_t
        rcases hstep_t with ⟨_, _, htr, -, -, -⟩
        have hne_m : (⟨m.val + 1 - i.val - 1, by have := m.isLt; omega⟩ : Fin w.length) ≠ m := by
          intro heq_m; have := congrArg Fin.val heq_m; simp at this; omega
        simp only [tapeMarked_apply, hne_m, ite_false, omAutomatonK_step_seekTarget_unmarked,
          ite_true] at htr
        split_ifs at htr with heq
        · have hidx_eq : m.val + 1 - i.val - 1 = m.val - i.val := by omega
          simpa [hidx_eq] using heq
        · exact False.elim htr
  refine ⟨hmatch, ?_⟩
  intro hi
  have hr_rend := phase2Run_advance_accept
    (run_round_of_match hn hB hlen hm_mod hm_lt i hmatch) hacc hreach
  rcases Relation.ReflTransGen.cases_head hr_rend with rfl | ⟨nxt, hstep_r, hrest⟩
  · rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc; simp at hacc
  · have hne : i.val + 1 ≠ n := by omega
    have hstep_exp : (omAutomatonK n hn).Step w
        ⟨.returnRight i, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩
        ⟨.readLastBlock ⟨i.val + 1, hi⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ := by
      rw [OneLimitedAutomaton.step_rend_iff _ rfl]
      have hinc : incMod hn i = ⟨i.val + 1, hi⟩ := by
        ext; simp [Nat.mod_eq_of_lt hi]
      refine ⟨.unmarked false, Dir.left, by simp [hne, hinc], by simp [hlen], rfl, rfl⟩
    have hnxt := omAutomatonK_step_unique_of_not_sweep1Before hn (by intro _; simp)
      hstep_r hstep_exp
    subst hnxt
    exact hrest

/-- Phase-1 prefix walk in `sweep1Before` from `pos = 1` up to `pos = k + 1`. -/
private lemma run_sweep1Before {n : ℕ} (hn : 0 < n) (w : List Bool) :
    ∀ k (hk : k ≤ w.length),
      Relation.ReflTransGen ((omAutomatonK n hn).Step w)
        ((omAutomatonK n hn).initCfg w)
        ⟨.sweep1Before ⟨k % n, Nat.mod_lt _ hn⟩, ⟨k + 1, by omega⟩,
          fun i => .unmarked w[i], fun i => decide (i.val < k)⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    have hcfg : (⟨.sweep1Before ⟨0 % n, Nat.mod_lt _ hn⟩, ⟨0 + 1, by omega⟩,
        fun i => .unmarked w[i], fun i => decide (i.val < 0)⟩ :
        OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w) =
        (omAutomatonK n hn).initCfg w := by
      ext
      · simp
      · simp
      · simp
      · simp
    rw [hcfg]
  | succ k ih =>
    intro hk
    refine (ih (by omega)).tail ?_
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp; omega)]
    have htr : (.sweep1Before ⟨(k + 1) % n, Nat.mod_lt _ hn⟩, .unmarked w[k], Dir.right) ∈
        (omAutomatonK n hn).step (.sweep1Before ⟨k % n, Nat.mod_lt _ hn⟩)
          (.sym (.unmarked w[k])) := by
      rw [omAutomatonK_step_sweep1Before_unmarked]
      split_ifs with hmod
      · left
        have hzero : (k + 1) % n = 0 := by
          rw [← Nat.mod_add_mod, hmod, Nat.mod_self]
        ext <;> simp [hzero]
      · simp only [Set.mem_singleton_iff, Prod.mk.injEq, OMStateK.sweep1Before.injEq, and_true]
        ext
        simp only [incMod_val]
        symm
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    refine ⟨.unmarked w[k], Dir.right, htr, by simp, ?_, ?_⟩
    · simp only [Nat.add_sub_cancel, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false]
      funext i
      by_cases hi : i = ⟨k, hk⟩
      · rw [hi, Function.update_self]; rfl
      · rw [Function.update_of_ne hi]
    · simp only [Nat.add_sub_cancel]
      funext i
      by_cases hi : i = ⟨k, hk⟩
      · rw [hi, Function.update_self]; simp
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ k := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < k
        · simp [hlt, show i.val < k + 1 by omega]
        · simp [hlt, show ¬ i.val < k + 1 by omega]

/-- Phase-1 suffix walk in `sweep1After` after marking cell `m`. -/
private lemma run_sweep1After {n : ℕ} (hn : 0 < n) (w : List Bool) (m : Fin w.length) :
    ∀ k (hk : m.val + 1 + k ≤ w.length),
      Relation.ReflTransGen ((omAutomatonK n hn).Step w)
        ⟨.sweep1After false ⟨0, hn⟩, ⟨m.val + 2, by have := m.isLt; omega⟩,
          tapeMarked w m, fun i => decide (i.val < m.val + 1)⟩
        ⟨.sweep1After (decide (0 < k)) ⟨k % n, Nat.mod_lt _ hn⟩,
          ⟨m.val + 2 + k, by omega⟩,
          tapeMarked w m, fun i => decide (i.val < m.val + 1 + k)⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [lt_self_iff_false, decide_false, Nat.zero_mod, Nat.add_zero]
    exact Relation.ReflTransGen.refl
  | succ k ih =>
    intro hk
    refine (ih (by omega)).tail ?_
    rw [OneLimitedAutomaton.step_cell_iff _ (by simp; omega) (by simp; omega)]
    set idx : Fin w.length := ⟨m.val + 1 + k, by omega⟩
    have hne_m : idx ≠ m := fun h => by have := congrArg Fin.val h; simp [idx] at this; omega
    have hidx_eq : (⟨m.val + 2 + k - 1, by omega⟩ : Fin w.length) = idx :=
      Fin.ext (by simp [idx])
    rw [hidx_eq]
    have htr : (.sweep1After true ⟨(k + 1) % n, Nat.mod_lt _ hn⟩, .unmarked w[idx], Dir.right) ∈
        (omAutomatonK n hn).step (.sweep1After (decide (0 < k)) ⟨k % n, Nat.mod_lt _ hn⟩)
          (.sym (tapeMarked w m idx)) := by
      simp only [tapeMarked_apply, hne_m, ite_false, omAutomatonK_step_sweep1After_unmarked,
        Set.mem_singleton_iff, Prod.mk.injEq, OMStateK.sweep1After.injEq, true_and, and_true]
      ext
      simp only [incMod_val]
      symm
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    refine ⟨.unmarked w[idx], Dir.right, by simpa using htr, by simp; omega, ?_, ?_⟩
    · simp only [idx, lt_self_iff_false, decide_false, Bool.false_eq_true, ite_false]
      funext i
      by_cases hi : i = idx
      · rw [hi, Function.update_self]; simp [hne_m, idx]
      · rw [Function.update_of_ne hi]
    · funext i
      by_cases hi : i = idx
      · rw [hi, Function.update_self]; simp [idx]
      · rw [Function.update_of_ne hi]
        have hne : i.val ≠ m.val + 1 + k := fun h => hi (Fin.ext h)
        by_cases hlt : i.val < m.val + 1 + k
        · simp [hlt, show i.val < m.val + 1 + (k + 1) by omega]
        · simp [hlt, show ¬ i.val < m.val + 1 + (k + 1) by omega]

private def inPhase1 {n : ℕ} : OMStateK n → Bool
  | .sweep1Before _ => true
  | .sweep1After _ _ => true
  | _ => false

/-- `omAutomatonK n hn` accepts the exact witness language `langK n`. -/
theorem omAutomatonK_language (n : ℕ) (hn : 0 < n) :
    (omAutomatonK n hn).language = langK n := by
  ext w
  rw [OneLimitedAutomaton.mem_language_iff, OneLimitedAutomaton.accepts_iff,
    mem_langK_iff_blocks n]
  constructor
  · rintro ⟨c_acc, hreach, hacc⟩
    rw [OneLimitedAutomaton.reachable_iff] at hreach
    have hacc_not_p1 : inPhase1 c_acc.state = false := by
      rw [OneLimitedAutomaton.isAcceptingCfg_iff] at hacc
      have hq : c_acc.state = .accept := by simpa using hacc.2
      rw [hq]; rfl
    have hex_cross : ∃ u v,
        (omAutomatonK n hn).Reachable w u ∧ inPhase1 u.state = true ∧
        (omAutomatonK n hn).Step w u v ∧ inPhase1 v.state = false ∧
        Relation.ReflTransGen ((omAutomatonK n hn).Step w) v c_acc := by
      have hgen : ∀ a b,
          Relation.ReflTransGen ((omAutomatonK n hn).Step w) a b →
          (omAutomatonK n hn).Reachable w a →
          inPhase1 a.state = true → inPhase1 b.state = false →
          ∃ u v, (omAutomatonK n hn).Reachable w u ∧ inPhase1 u.state = true ∧
            (omAutomatonK n hn).Step w u v ∧ inPhase1 v.state = false ∧
            Relation.ReflTransGen ((omAutomatonK n hn).Step w) v b := by
        intro a b hab
        induction hab using Relation.ReflTransGen.head_induction_on with
        | refl => intro _ ha hb; rw [ha] at hb; cases hb
        | @head x y hxy hrest ih =>
          intro hrx hx hb
          cases hy : inPhase1 y.state with
          | false => exact ⟨x, y, hrx, hx, hxy, hy, hrest⟩
          | true =>
            have hry : (omAutomatonK n hn).Reachable w y := by
              rw [OneLimitedAutomaton.reachable_iff] at hrx ⊢
              exact hrx.tail hxy
            exact ih hry hy hb
      exact hgen _ _ hreach
        ((OneLimitedAutomaton.reachable_iff _ _ _).mpr Relation.ReflTransGen.refl)
        (by simp [inPhase1]) hacc_not_p1
    rcases hex_cross with ⟨u, v, hru, hu_p1, huv, hv_p1, hv_acc⟩
    have hinv_u := reachInv_of_reachable hn hru
    have hu_enter : ∃ m : Fin w.length,
        w.length % n = 0 ∧ (m.val + 1) % n = 0 ∧ m.val + 1 < w.length ∧
        v = ⟨.readLastBlock ⟨0, hn⟩, ⟨w.length, by omega⟩, tapeMarked w m, visAll w⟩ := by
      cases hqu : u.state with
      | sweep1Before k =>
        rw [reachInv_sweep1Before_iff hqu] at hinv_u
        rcases hinv_u with ⟨hp1, hple, -, htape, -⟩
        by_cases hle : u.pos.val ≤ w.length
        · rw [OneLimitedAutomaton.step_cell_iff _ hp1 hle] at huv
          rcases huv with ⟨_, _, htr, -, -, -⟩
          rw [hqu, htape _, omAutomatonK_step_sweep1Before_unmarked] at htr
          split_ifs at htr
          · rcases htr with h1 | h2
            · simp only [Prod.mk.injEq] at h1; rw [h1.1] at hv_p1; simp [inPhase1] at hv_p1
            · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h2
              rw [h2.1] at hv_p1; simp [inPhase1] at hv_p1
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr
            rw [htr.1] at hv_p1; simp [inPhase1] at hv_p1
        · rw [OneLimitedAutomaton.step_rend_iff _ (by omega)] at huv
          rcases huv with ⟨_, _, htr, -, -, -⟩
          rw [hqu, omAutomatonK_step_sweep1Before_rend] at htr
          exact False.elim htr
      | sweep1After b k =>
        rw [reachInv_sweep1After_iff hqu] at hinv_u
        rcases hinv_u with ⟨hp1, hple, hkval, hvis, m, hm_mod, hm_lt, hhas, htape⟩
        by_cases hle : u.pos.val ≤ w.length
        · rw [OneLimitedAutomaton.step_cell_iff _ hp1 hle] at huv
          rcases huv with ⟨_, _, htr, -, -, -⟩
          have hne_m : (⟨u.pos.val - 1, by omega⟩ : Fin w.length) ≠ m := fun heq => by
            have := congrArg Fin.val heq; simp at this; omega
          rw [hqu, htape] at htr
          simp only [tapeMarked_apply, hne_m, ite_false, omAutomatonK_step_sweep1After_unmarked,
            Set.mem_singleton_iff, Prod.mk.injEq] at htr
          rw [htr.1] at hv_p1; simp [inPhase1] at hv_p1
        · have hr1 : u.pos.val = w.length + 1 := by omega
          rw [OneLimitedAutomaton.step_rend_iff _ hr1] at huv
          rcases huv with ⟨_, _, htr, hpv, htv, hvv⟩
          rw [hqu, omAutomatonK_step_sweep1After_rend] at htr
          split_ifs at htr with hbk
          · simp only [Set.mem_singleton_iff, Prod.mk.injEq] at htr
            rcases htr with ⟨hqv, -, rfl⟩
            have hwmod : w.length % n = 0 := by rw [hr1, Nat.add_sub_cancel] at hkval; omega
            have hmlt : m.val + 1 < w.length := by
              have := hhas.mp hbk.1; omega
            refine ⟨m, hwmod, hm_mod, hmlt, ?_⟩
            ext
            · exact hqv
            · simp [hpv, hr1]
            · exact congrFun (htv.trans htape) _
            · rw [hvv, hvis, hr1]; simp
          · exact False.elim htr
      | _ => rw [hqu] at hu_p1; simp [inPhase1] at hu_p1
    rcases hu_enter with ⟨m, hwmod, hm_mod, hm_lt, hv_eq⟩
    rw [hv_eq] at hv_acc
    set B := w.length / n
    have hlen : w.length = B * n := by
      have := Nat.div_add_mod w.length n
      rw [hwmod, Nat.add_zero, mul_comm] at this
      exact this.symm
    have hq_m : (m.val + 1) / n * n = m.val + 1 := by
      have := Nat.div_add_mod (m.val + 1) n
      rw [hm_mod, Nat.add_zero, mul_comm] at this
      exact this
    have hpos_q : 1 ≤ (m.val + 1) / n :=
      Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero hm_mod)) hn
    set j := (m.val + 1) / n - 1
    have hj_m : m.val + 1 = (j + 1) * n := by
      have : j + 1 = (m.val + 1) / n := by omega
      rw [this, hq_m]
    have hj_lt : j < B - 1 := by
      have h1 : (j + 1) * n < B * n := by omega
      have h2 : j + 1 < B := Nat.lt_of_mul_lt_mul_right h1
      omega
    have hB : 2 ≤ B := by omega
    have hm_le : m.val + 1 ≤ (B - 1) * n := by
      rw [hj_m]; exact Nat.mul_le_mul_right n (by omega)
    have hreach_all : ∀ k (hk : k < n),
        Relation.ReflTransGen ((omAutomatonK n hn).Step w)
          ⟨.readLastBlock ⟨k, hk⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ c_acc := by
      intro k
      induction k with
      | zero => intro _; simpa [hlen] using hv_acc
      | succ k ih =>
        intro hk
        exact (round_sound_step hn hB hlen hm_mod hm_le ⟨k, by omega⟩ hacc
          (ih (by omega))).2 hk
    refine ⟨B, j, hB, hlen, hj_lt, ?_⟩
    intro r hr
    have hstep := (round_sound_step hn hB hlen hm_mod hm_le ⟨n - 1 - r, by omega⟩ hacc
      (hreach_all (n - 1 - r) (by omega))).1
    have h1 : m.val - (n - 1 - r) = j * n + r := by
      have : (j + 1) * n = j * n + n := Nat.succ_mul j n
      omega
    have h2 : B * n - 1 - (n - 1 - r) = (B - 1) * n + r := by
      have : (B - 1) * n = B * n - n := by
        cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
      omega
    simpa [h1, h2] using hstep
  · rintro ⟨B, j, hB, hlen, hj, hmatch⟩
    have hj_mul_pos : 0 < (j + 1) * n := Nat.mul_pos (by omega) hn
    have hj_mul_le : (j + 1) * n ≤ B * n := Nat.mul_le_mul_right n (by omega)
    set m : Fin w.length := ⟨(j + 1) * n - 1, by rw [hlen]; omega⟩
    have hm_val : m.val + 1 = (j + 1) * n := by
      simp only [m]; omega
    have hm_mod : (m.val + 1) % n = 0 := by rw [hm_val]; exact Nat.mul_mod_left _ _
    have hm_le : m.val + 1 ≤ (B - 1) * n := by
      rw [hm_val]; exact Nat.mul_le_mul_right n (by omega)
    have hp1a := run_sweep1Before hn w m.val (by omega)
    have hmod_m : m.val % n = n - 1 := by
      have h1 : m.val = j * n + (n - 1) := by
        have : (j + 1) * n = j * n + n := Nat.succ_mul j n
        omega
      rw [h1, Nat.add_mod, Nat.mul_mod_left, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    have hp1b : (omAutomatonK n hn).Step w
        ⟨.sweep1Before ⟨m.val % n, Nat.mod_lt _ hn⟩, ⟨m.val + 1, by have := m.isLt; omega⟩,
          fun i => .unmarked w[i], fun i => decide (i.val < m.val)⟩
        ⟨.sweep1After false ⟨0, hn⟩, ⟨m.val + 2, by have := m.isLt; omega⟩,
          tapeMarked w m, fun i => decide (i.val < m.val + 1)⟩ := by
      rw [OneLimitedAutomaton.step_cell_iff _ (by simp) (by simp)]
      have htr : (.sweep1After false ⟨0, hn⟩, .marked w[m], Dir.right) ∈
          (omAutomatonK n hn).step (.sweep1Before ⟨m.val % n, Nat.mod_lt _ hn⟩)
            (.sym (.unmarked w[m])) := by
        simp only [omAutomatonK_step_sweep1Before_unmarked, hmod_m,
          show n - 1 + 1 = n by omega, ite_true]
        exact Or.inr rfl
      refine ⟨.marked w[m], Dir.right, by simpa using htr, by simp, ?_, ?_⟩
      · simp only [Nat.add_sub_cancel, lt_self_iff_false, decide_false, Bool.false_eq_true,
          ite_false]
        funext i
        by_cases hi : i = m
        · rw [hi, Function.update_self]; simp
        · rw [Function.update_of_ne hi]; simp [hi]
      · simp only [Nat.add_sub_cancel]
        funext i
        by_cases hi : i = m
        · rw [hi, Function.update_self]; simp
        · rw [Function.update_of_ne hi]
          have hne : i.val ≠ m.val := fun h => hi (Fin.ext h)
          by_cases hlt : i.val < m.val
          · simp [hlt, show i.val < m.val + 1 by omega]
          · simp [hlt, show ¬ i.val < m.val + 1 by omega]
    set rem := w.length - (m.val + 1)
    have hrem_pos : 0 < rem := by
      have h1 : (j + 1) * n < B * n := Nat.mul_lt_mul_of_pos_right (by omega) hn
      omega
    have hrem_mod : rem % n = 0 := by
      have : rem = (B - (j + 1)) * n := by
        have h1 : (B - (j + 1)) * n = B * n - (j + 1) * n := Nat.sub_mul _ _ _
        omega
      rw [this]; exact Nat.mul_mod_left _ _
    have hp1c := run_sweep1After hn w m rem (by omega)
    have hp1c' : Relation.ReflTransGen ((omAutomatonK n hn).Step w)
        ⟨.sweep1After false ⟨0, hn⟩, ⟨m.val + 2, by have := m.isLt; omega⟩,
          tapeMarked w m, fun i => decide (i.val < m.val + 1)⟩
        ⟨.sweep1After true ⟨0, hn⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
      have hcfg : (⟨.sweep1After (decide (0 < rem)) ⟨rem % n, Nat.mod_lt _ hn⟩,
          ⟨m.val + 2 + rem, by omega⟩, tapeMarked w m,
          fun i => decide (i.val < m.val + 1 + rem)⟩ :
          OneLimitedAutomaton.Cfg (OMStateK n) (MarkedSym Bool) w) =
          ⟨.sweep1After true ⟨0, hn⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
        ext
        · simp [hrem_pos, hrem_mod]
        · simp [rem]; omega
        · rfl
        · simp [rem]
      rw [← hcfg]
      exact hp1c
    have hp_enter : (omAutomatonK n hn).Step w
        ⟨.sweep1After true ⟨0, hn⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩
        ⟨.readLastBlock ⟨0, hn⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ := by
      rw [OneLimitedAutomaton.step_rend_iff _ rfl]
      refine ⟨.unmarked false, Dir.left, by simp, by simp [hlen], rfl, rfl⟩
    have hrounds : ∀ k (hk : k < n),
        Relation.ReflTransGen ((omAutomatonK n hn).Step w)
          ⟨.readLastBlock ⟨0, hn⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩
          ⟨.returnRight ⟨k, hk⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩ := by
      intro k
      induction k with
      | zero =>
        intro _
        have hm0 : w[m.val - 0]'(by have := m.isLt; omega) =
            w[B * n - 1 - 0]'(by rw [hlen]; exact idx_last_lt hn hB _) := by
          have := hmatch (n - 1) (by omega)
          have h1 : j * n + (n - 1) = m.val - 0 := by
            have : (j + 1) * n = j * n + n := Nat.succ_mul j n; omega
          have h2 : (B - 1) * n + (n - 1) = B * n - 1 - 0 := by
            have : (B - 1) * n = B * n - n := by
              cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
            omega
          simpa [h1, h2] using this
        exact phase2Run_to_rtg (run_round_of_match hn hB hlen hm_mod hm_le ⟨0, hn⟩ hm0)
      | succ k ih =>
        intro hk
        have hstep_next : (omAutomatonK n hn).Step w
            ⟨.returnRight ⟨k, by omega⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩
            ⟨.readLastBlock ⟨k + 1, hk⟩, ⟨B * n, by omega⟩, tapeMarked w m, visAll w⟩ := by
          rw [OneLimitedAutomaton.step_rend_iff _ rfl]
          have hne : k + 1 ≠ n := by omega
          have hinc : incMod hn ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
            ext; simp [Nat.mod_eq_of_lt hk]
          refine ⟨.unmarked false, Dir.left, by simp [hne, hinc], by simp [hlen], rfl, rfl⟩
        have hmk : w[m.val - (k + 1)]'(by have := m.isLt; omega) =
            w[B * n - 1 - (k + 1)]'(by rw [hlen]; exact idx_last_lt hn hB _) := by
          have := hmatch (n - 1 - (k + 1)) (by omega)
          have h1 : j * n + (n - 1 - (k + 1)) = m.val - (k + 1) := by
            have : (j + 1) * n = j * n + n := Nat.succ_mul j n; omega
          have h2 : (B - 1) * n + (n - 1 - (k + 1)) = B * n - 1 - (k + 1) := by
            have : (B - 1) * n = B * n - n := by
              cases B with | zero => omega | succ B' => simp [Nat.succ_mul]
            omega
          simpa [h1, h2] using this
        exact ((ih (by omega)).tail hstep_next).trans
          (phase2Run_to_rtg (run_round_of_match hn hB hlen hm_mod hm_le ⟨k + 1, hk⟩ hmk))
    have hp_acc : (omAutomatonK n hn).Step w
        ⟨.returnRight ⟨n - 1, by omega⟩, ⟨w.length + 1, by omega⟩, tapeMarked w m, visAll w⟩
        ⟨.accept, ⟨w.length + 2, by omega⟩, tapeMarked w m, visAll w⟩ := by
      rw [OneLimitedAutomaton.step_rend_iff _ rfl]
      refine ⟨.unmarked false, Dir.right, by simp [show n - 1 + 1 = n by omega], by simp, rfl, rfl⟩
    refine ⟨⟨.accept, ⟨w.length + 2, by omega⟩, tapeMarked w m, visAll w⟩, ?_,
      (OneLimitedAutomaton.isAcceptingCfg_iff _ _).mpr ⟨rfl, by simp⟩⟩
    rw [OneLimitedAutomaton.reachable_iff]
    exact ((((hp1a.tail hp1b).trans hp1c').tail hp_enter).trans
      (hrounds (n - 1) (by omega))).tail hp_acc

end LanguageProof

/-! ### Theorems 1 (`th:Kn`), 3 (`th:KnOnceMarking`), and 4 (`th:boundsOnceMaking`) -/

section Headlines

/-- **Theorem 1 (`th:Kn`, `main.tex:582-587`)**: For every `n > 0`, the language `K_n` is accepted
by a `1-LA` with `10 * n + 1` (`O(n)`) states that, in every accepting computation, replaces the
content of a unique tape cell while leaving all other cells unchanged. -/
theorem langK_accepted_by_linear_oneLA (n : ℕ) (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : OneLimitedAutomaton Q Bool (MarkedSym Bool)),
      M.language = langK n ∧
      Fintype.card Q = 10 * n + 1 ∧
      M.IsOnceMarking ∧
      M.MarksUniqueCellOnAccept :=
  ⟨OMStateK n, inferInstance, omAutomatonK n hn,
    omAutomatonK_language n hn, card_omStateK n,
    omAutomatonK_isOnceMarking n hn, omAutomatonK_marksUniqueCellOnAccept n hn⟩

/-- **Theorem 3 (`th:KnOnceMarking`, `main.tex:692-696`)**: For every `n > 0`, the language `K_n`
is accepted by a `(10 * n + 1)`-state (`O(n)`) once-marking `1-LA` that is sweeping and uses
nondeterministic transitions only in its first traversal of the tape (and only on first visits to
cells). -/
theorem langK_accepted_by_sweeping_omLA (n : ℕ) (hn : 0 < n) :
    ∃ (Q : Type) (_ : Fintype Q) (M : OneLimitedAutomaton Q Bool (MarkedSym Bool)),
      M.language = langK n ∧
      Fintype.card Q = 10 * n + 1 ∧
      M.IsOnceMarking ∧
      M.MarksUniqueCellOnAccept ∧
      M.IsSweeping ∧
      M.IsDetAfterFirstVisit ∧
      M.IsDetAfterFirstSweep :=
  ⟨OMStateK n, inferInstance, omAutomatonK n hn,
    omAutomatonK_language n hn, card_omStateK n,
    omAutomatonK_isOnceMarking n hn, omAutomatonK_marksUniqueCellOnAccept n hn,
    omAutomatonK_isSweeping n hn, omAutomatonK_isDetAfterFirstVisit n hn,
    omAutomatonK_isDetAfterFirstSweep n hn⟩

/-- **Theorem 4 (`th:boundsOnceMaking`, `main.tex:739-743`)**:
1. (*Upper bounds*) Every `k`-state `OM-1-LA` can be simulated by a `1NFA` and by a `2NFA` with
   `k · 2^{k^2}` (exponential) states, and by a complete `1DFA` with `2^{k · 2^{k^2}}`
   (double-exponential) states.
2. (*Matching lower bounds*) For every `n > 0`, there is a `(10 * n + 1)`-state sweeping `OM-1-LA`
   (accepting `K_n`) such that every equivalent `1NFA` has at least `2^n` states, every equivalent
   `2NFA` has at least `2^{(n - 1) / 2}` states (and `2^n ≤ k + k^2`), and every equivalent
   `1DFA` has at least `2^{2^n}` states. -/
theorem omLA_simulation_bounds :
    (∀ {Q : Type} {α : Type} [Fintype Q] (M : OneLimitedAutomaton Q α (MarkedSym α)),
      M.IsOnceMarking →
      (∃ (S₁ : Type) (_ : Fintype S₁) (N : NFA α S₁),
        N.accepts = M.language ∧
        Fintype.card S₁ = Fintype.card Q * 2 ^ (Fintype.card Q ^ 2)) ∧
      (∃ (S₂ : Type) (_ : Fintype S₂) (A : TwoWayNFA S₂ α),
        A.language = M.language ∧
        Fintype.card S₂ = Fintype.card Q * 2 ^ (Fintype.card Q ^ 2)) ∧
      (∃ (S₃ : Type) (_ : Fintype S₃) (D : DFA α S₃),
        D.accepts = M.language ∧
        Fintype.card S₃ = 2 ^ (Fintype.card Q * 2 ^ (Fintype.card Q ^ 2)))) ∧
    (∀ n : ℕ, 0 < n →
      ∃ (Q : Type) (_ : Fintype Q) (M : OneLimitedAutomaton Q Bool (MarkedSym Bool)),
        Fintype.card Q = 10 * n + 1 ∧
        M.IsOnceMarking ∧ M.IsSweeping ∧ M.IsDetAfterFirstSweep ∧
        (∀ {S : Type} [Fintype S] (N : NFA Bool S), N.accepts = M.language →
          2 ^ n ≤ Fintype.card S) ∧
        (∀ {S : Type} [Fintype S] (A : TwoWayNFA S Bool), A.language = M.language →
          2 ^ n ≤ Fintype.card S + Fintype.card S ^ 2 ∧
          (2 : ℝ) ^ (((n : ℝ) - 1) / 2) ≤ (Fintype.card S : ℝ)) ∧
        (∀ {S : Type} [Fintype S] (D : DFA Bool S), D.accepts = M.language →
          2 ^ (2 ^ n) ≤ Fintype.card S)) := by
  refine ⟨?_, ?_⟩
  · intro Q α _ M _
    exact ⟨oneLA_to_nfa_bound M, oneLA_to_twoWayNFA_bound M, oneLA_to_dfa_bound M⟩
  · intro n hn
    refine ⟨OMStateK n, inferInstance, omAutomatonK n hn, card_omStateK n,
      omAutomatonK_isOnceMarking n hn, omAutomatonK_isSweeping n hn,
      omAutomatonK_isDetAfterFirstSweep n hn, ?_, ?_, ?_⟩
    · intro S _ N hN
      rw [omAutomatonK_language n hn] at hN
      exact langK_nfa_lower_bound hn N hN
    · intro S _ A hA
      rw [omAutomatonK_language n hn] at hA
      have hb := langK_twoWayNFA_lower_bound hn A hA
      exact ⟨hb.1, hb.2.2⟩
    · intro S _ D hD
      rw [omAutomatonK_language n hn] at hD
      exact langK_dfa_lower_bound hn D hD

end Headlines

end Papers.arxiv_2309_02763
