module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Grobler, Sebastian Siebertz,
   "Büchi-like characterizations for Parikh-recognizable omega-languages", arXiv:2302.04087,
   https://arxiv.org/abs/2302.04087. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Languages.OmegaLanguage
public import Cslib.Computability.Languages.OmegaRegularLanguage
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Logic.Relation
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Parikh Automata on Finite and Infinite Words

This module defines the automata models, acceptance conditions, $\omega$-language classes,
generalized Büchi automata, and strongly connected component / condensation notions from
Sections 2–5 of Mario Grobler and Sebastian Siebertz,
"Büchi-like characterizations for Parikh-recognizable omega-languages" (`arXiv:2302.04087`).

## Main definitions

- `LabeledTransition`, `ParikhAutomaton`, `LimitParikhAutomaton`, `MultiInitParikhAutomaton`
- `FinRunFrom`, `OmegaRun`, `parikhImage`, `limitParikhImage`
- `ParikhAutomaton.language`, `spbaLanguage`, `rpaLanguage`, `ppbaLanguage`, `rpbaLanguage`,
  `LimitParikhAutomaton.lpbaLanguage`
- `IsParikhRecognizable`, `IsBuchiForm`, `IsLRegReg`, `IsLPAReg`, `IsLRegPA`, `IsLPAPA`
- `IsLSPBA`, `IsLPPBA`, `IsLRPA`, `IsCompleteLRPA`, `IsLRPBA`, `IsLLPBA`, `IsDetLLPBA`
- `GeneralizedBuchiAutomaton`, `GeneralizedTransitionBuchiAutomaton`
- `DigraphReaches`, `DigraphSameSCC`, `digraphCondensation`, `DigraphIsLeafSCC`
- `ParikhAutomaton.HasLeafAccepting`, `ParikhAutomaton.HasUniqueLeafEntry`,
  `ParikhAutomaton.HasLeafOnlyNonzeroVec`, and multi-initial-state counterparts
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage

/-! ### Labeled transitions and extended Parikh images -/

/-- A labeled transition `(src, sym, vec, dst)` of a Parikh automaton of dimension `d`. -/
@[ext]
structure LabeledTransition (Q α : Type*) (d : ℕ) where
  /-- Source state of the transition. -/
  src : Q
  /-- Input symbol read by the transition. -/
  sym : α
  /-- Non-negative counter increment vector in `ℕ^d`. -/
  vec : Fin d → ℕ
  /-- Target state of the transition. -/
  dst : Q

/-- The extended Parikh image `ρ(r)` of a finite sequence of labeled transitions: the
componentwise sum of all transition vectors (with the empty sum equal to `0`). -/
@[expose]
def parikhImage {Q α : Type*} {d : ℕ} (trs : List (LabeledTransition Q α d)) : Fin d → ℕ :=
  (trs.map LabeledTransition.vec).sum

@[simp]
theorem parikhImage_nil {Q α : Type*} {d : ℕ} :
    parikhImage ([] : List (LabeledTransition Q α d)) = 0 :=
  rfl

@[simp]
theorem parikhImage_cons {Q α : Type*} {d : ℕ} (t : LabeledTransition Q α d)
    (trs : List (LabeledTransition Q α d)) :
    parikhImage (t :: trs) = t.vec + parikhImage trs :=
  rfl

theorem parikhImage_singleton {Q α : Type*} {d : ℕ} (t : LabeledTransition Q α d) :
    parikhImage [t] = t.vec := by
  simp [parikhImage]

@[simp]
theorem parikhImage_append {Q α : Type*} {d : ℕ}
    (trs₁ trs₂ : List (LabeledTransition Q α d)) :
    parikhImage (trs₁ ++ trs₂) = parikhImage trs₁ + parikhImage trs₂ := by
  simp [parikhImage, List.map_append, List.sum_append]

theorem parikhImage_apply {Q α : Type*} {d : ℕ}
    (trs : List (LabeledTransition Q α d)) (j : Fin d) :
    parikhImage trs j = (trs.map (fun t ↦ t.vec j)).sum := by
  induction trs with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- The state sequence `p_0, p_1, ...` of an infinite transition sequence `r`, where
`runState r n = (r n).src`. For a valid run, `runState r 0 = q₀` and
`runState r (i + 1) = (r i).dst`. -/
@[expose]
def runState {Q α : Type*} {d : ℕ} (r : ωSequence (LabeledTransition Q α d)) : ωSequence Q :=
  ⟨fun n ↦ (r n).src⟩

@[simp]
theorem runState_apply {Q α : Type*} {d : ℕ} (r : ωSequence (LabeledTransition Q α d)) (n : ℕ) :
    runState r n = (r n).src :=
  rfl

/-- The extended Parikh image `ρ(r) ∈ (ℕ ∪ {∞})^d` of an infinite transition sequence `r`:
the `j`-th component is the supremum in `ℕ∞` of the finite prefix sums, which equals `⊤` iff
`(r n).vec j ≠ 0` for infinitely many `n`, and the finite sum otherwise. -/
noncomputable def limitParikhImage {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) : Fin d → ℕ∞ :=
  fun j ↦ ⨆ N : ℕ, ((parikhImage (r.extract 0 N) j : ℕ) : ℕ∞)

theorem limitParikhImage_apply {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) :
    limitParikhImage r j = ⨆ N : ℕ, ((parikhImage (r.extract 0 N) j : ℕ) : ℕ∞) := by
  rfl

theorem parikhImage_extract_succ {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (m n : ℕ) (hmn : m ≤ n) :
    parikhImage (r.extract m (n + 1)) = parikhImage (r.extract m n) + (r n).vec := by
  rw [extract_succ_right hmn, parikhImage_append, parikhImage_singleton]

theorem parikhImage_extract_split {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    parikhImage (r.extract k n) = parikhImage (r.extract k m) + parikhImage (r.extract m n) := by
  rw [← append_extract_extract hkm hmn, parikhImage_append]

theorem parikhImage_extract_mono {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) :
    Monotone (fun N ↦ parikhImage (r.extract 0 N) j) := by
  intro m n hmn
  dsimp only
  rw [parikhImage_extract_split r (Nat.zero_le m) hmn]
  exact Nat.le_add_right _ _

theorem limitParikhImage_eq_top_iff {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) :
    limitParikhImage r j = ⊤ ↔ ∃ᶠ n in atTop, (r n).vec j ≠ 0 := by
  rw [limitParikhImage, ENat.iSup_natCast_eq_top]
  constructor
  · intro hnot
    rw [Filter.frequently_atTop]
    intro N
    by_contra hall
    push Not at hall
    apply hnot
    refine ⟨parikhImage (r.extract 0 N) j, ?_⟩
    rintro _ ⟨M, rfl⟩
    rcases le_total M N with hMN | hNM
    · exact parikhImage_extract_mono r j hMN
    · have hzero : parikhImage (r.extract N M) j = 0 := by
        rw [parikhImage_apply]
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rw [List.mem_iff_getElem] at ht
        rcases ht with ⟨i, hi, rfl⟩
        have hlt : i < M - N := by simpa [length_extract] using hi
        have heq : (r.extract N M)[i] = r (N + i) := get_extract hlt
        rw [heq]
        exact hall (N + i) (Nat.le_add_right N i)
      dsimp only
      rw [parikhImage_extract_split r (Nat.zero_le N) hNM, Pi.add_apply, hzero, add_zero]
  · intro hfreq ⟨B, hB⟩
    have hstep : ∀ k : ℕ, ∃ N : ℕ, k ≤ parikhImage (r.extract 0 N) j := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
        rcases ih with ⟨N, hN⟩
        rcases (Filter.frequently_atTop.mp hfreq) N with ⟨M, hNM, hM⟩
        refine ⟨M + 1, ?_⟩
        rw [parikhImage_extract_succ r 0 M (Nat.zero_le M), Pi.add_apply]
        have hle : parikhImage (r.extract 0 N) j ≤ parikhImage (r.extract 0 M) j :=
          parikhImage_extract_mono r j hNM
        have hpos : 1 ≤ (r M).vec j := Nat.pos_of_ne_zero hM
        linarith
    rcases hstep (B + 1) with ⟨N, hN⟩
    have hle : parikhImage (r.extract 0 N) j ≤ B := hB ⟨N, rfl⟩
    linarith

theorem limitParikhImage_ne_top_iff {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) :
    limitParikhImage r j ≠ ⊤ ↔ ∀ᶠ n in atTop, (r n).vec j = 0 := by
  rw [ne_eq, limitParikhImage_eq_top_iff, Filter.not_frequently]
  simp only [ne_eq, not_not]

theorem limitParikhImage_eq_natCast_of_forall_zero {Q α : Type*} {d : ℕ}
    (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) (N : ℕ)
    (hz : ∀ n ≥ N, (r n).vec j = 0) :
    limitParikhImage r j = (parikhImage (r.extract 0 N) j : ℕ∞) := by
  rw [limitParikhImage]
  apply le_antisymm
  · refine iSup_le fun M ↦ ?_
    rcases le_total M N with hMN | hNM
    · exact Nat.cast_le.mpr (parikhImage_extract_mono r j hMN)
    · have hzero : parikhImage (r.extract N M) j = 0 := by
        rw [parikhImage_apply]
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨t, ht, rfl⟩
        rw [List.mem_iff_getElem] at ht
        rcases ht with ⟨i, hi, rfl⟩
        have hlt : i < M - N := by simpa [length_extract] using hi
        have heq : (r.extract N M)[i] = r (N + i) := get_extract hlt
        rw [heq]
        exact hz (N + i) (Nat.le_add_right N i)
      rw [parikhImage_extract_split r (Nat.zero_le N) hNM, Pi.add_apply, hzero, add_zero]
  · exact le_iSup (fun M ↦ ((parikhImage (r.extract 0 M) j : ℕ) : ℕ∞)) N

theorem limitParikhImage_append {Q α : Type*} {d : ℕ}
    (trs : List (LabeledTransition Q α d)) (r : ωSequence (LabeledTransition Q α d)) (j : Fin d) :
    limitParikhImage (trs ++ω r) j = (parikhImage trs j : ℕ∞) + limitParikhImage r j := by
  rw [limitParikhImage, limitParikhImage, ENat.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N ↦ ?_
    rcases le_total N trs.length with hN | hN
    · have hmono : parikhImage ((trs ++ω r).extract 0 N) j ≤
          parikhImage ((trs ++ω r).extract 0 trs.length) j :=
        parikhImage_extract_mono (trs ++ω r) j hN
      have heq : (trs ++ω r).extract 0 trs.length = trs := by
        rw [extract_append_zero_right le_rfl]
        simp [extract_eq_nil]
      rw [heq] at hmono
      calc ((parikhImage ((trs ++ω r).extract 0 N) j : ℕ) : ℕ∞)
          ≤ (parikhImage trs j : ℕ∞) := Nat.cast_le.mpr hmono
        _ = (parikhImage trs j : ℕ∞) + ((parikhImage (r.extract 0 0) j : ℕ) : ℕ∞) := by
            simp [extract_eq_nil]
        _ ≤ _ := le_iSup (fun M ↦ (parikhImage trs j : ℕ∞) +
            ((parikhImage (r.extract 0 M) j : ℕ) : ℕ∞)) 0
    · rw [extract_append_zero_right hN, parikhImage_append, Pi.add_apply, Nat.cast_add]
      exact le_iSup (fun M ↦ (parikhImage trs j : ℕ∞) +
        ((parikhImage (r.extract 0 M) j : ℕ) : ℕ∞)) (N - trs.length)
  · refine iSup_le fun M ↦ ?_
    have heq : (trs ++ω r).extract 0 (trs.length + M) = trs ++ r.extract 0 M := by
      rw [extract_append_zero_right (Nat.le_add_right _ _)]
      simp
    calc (parikhImage trs j : ℕ∞) + ((parikhImage (r.extract 0 M) j : ℕ) : ℕ∞)
        = ((parikhImage ((trs ++ω r).extract 0 (trs.length + M)) j : ℕ) : ℕ∞) := by
          rw [heq, parikhImage_append, Pi.add_apply, Nat.cast_add]
      _ ≤ _ := le_iSup (fun N ↦ ((parikhImage ((trs ++ω r).extract 0 N) j : ℕ) : ℕ∞))
          (trs.length + M)

/-! ### Finite and infinite runs -/

/-- A finite run in transition set `transitions` starting at state `p`, ending at state `q`,
reading word `w`, and using transition sequence `trs`. -/
inductive FinRunFrom {Q α : Type*} {d : ℕ}
    (transitions : Set (LabeledTransition Q α d)) :
    Q → Q → List α → List (LabeledTransition Q α d) → Prop
  | nil (p : Q) : FinRunFrom transitions p p [] []
  | cons {p q r : Q} {a : α} {v : Fin d → ℕ} {w : List α}
      {trs : List (LabeledTransition Q α d)}
      (hmem : ⟨p, a, v, q⟩ ∈ transitions)
      (hrest : FinRunFrom transitions q r w trs) :
      FinRunFrom transitions p r (a :: w) (⟨p, a, v, q⟩ :: trs)

theorem FinRunFrom.length_eq {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom transitions p q w trs) :
    trs.length = w.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

theorem FinRunFrom.append {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p q r : Q} {u v : List α}
    {trs₁ trs₂ : List (LabeledTransition Q α d)}
    (h₁ : FinRunFrom transitions p q u trs₁) (h₂ : FinRunFrom transitions q r v trs₂) :
    FinRunFrom transitions p r (u ++ v) (trs₁ ++ trs₂) := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hmem _ ih => exact FinRunFrom.cons hmem (ih h₂)

theorem FinRunFrom.split {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p r : Q} {u v : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom transitions p r (u ++ v) trs) :
    ∃ q trs₁ trs₂, trs = trs₁ ++ trs₂ ∧
      FinRunFrom transitions p q u trs₁ ∧ FinRunFrom transitions q r v trs₂ := by
  induction u generalizing p trs with
  | nil => exact ⟨p, [], trs, rfl, FinRunFrom.nil p, h⟩
  | cons a u ih =>
    cases h with
    | cons hmem hrest =>
      rcases ih hrest with ⟨q, trs₁, trs₂, rfl, h₁, h₂⟩
      exact ⟨q, _ :: trs₁, trs₂, rfl, FinRunFrom.cons hmem h₁, h₂⟩

theorem FinRunFrom.mem_transitions {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom transitions p q w trs)
    {t : LabeledTransition Q α d} (ht : t ∈ trs) : t ∈ transitions := by
  induction h with
  | nil _ => cases ht
  | cons hmem _ ih =>
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact hmem
    · exact ih ht'

theorem FinRunFrom.mono {Q α : Type*} {d : ℕ}
    {transitions₁ transitions₂ : Set (LabeledTransition Q α d)}
    (hsub : transitions₁ ⊆ transitions₂) {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom transitions₁ p q w trs) :
    FinRunFrom transitions₂ p q w trs := by
  induction h with
  | nil p => exact FinRunFrom.nil p
  | cons hmem _ ih => exact FinRunFrom.cons (hsub hmem) ih

/-- An infinite run in transition set `transitions` starting at `q₀` on infinite word `w`. -/
structure OmegaRun {Q α : Type*} {d : ℕ}
    (transitions : Set (LabeledTransition Q α d)) (q₀ : Q)
    (w : ωSequence α) (r : ωSequence (LabeledTransition Q α d)) : Prop where
  /-- The first transition starts at the initial state `q₀`. -/
  init : (r 0).src = q₀
  /-- Consecutive transitions match target and source states. -/
  chain : ∀ n, (r n).dst = (r (n + 1)).src
  /-- Each transition reads the corresponding symbol of `w`. -/
  sym : ∀ n, (r n).sym = w n
  /-- Every transition belongs to `transitions`. -/
  mem : ∀ n, r n ∈ transitions

theorem OmegaRun.runState_zero {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (h : OmegaRun transitions q₀ w r) :
    runState r 0 = q₀ :=
  h.init

theorem OmegaRun.dst_eq_runState_succ {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (h : OmegaRun transitions q₀ w r) (n : ℕ) :
    (r n).dst = runState r (n + 1) :=
  h.chain n

theorem OmegaRun.drop {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (h : OmegaRun transitions q₀ w r) (k : ℕ) :
    OmegaRun transitions (runState r k) (w.drop k) (r.drop k) where
  init := by simp [ωSequence.drop, runState]
  chain n := by
    have := h.chain (n + k)
    simpa [ωSequence.drop, Nat.add_right_comm] using this
  sym n := h.sym (n + k)
  mem n := h.mem (n + k)

theorem OmegaRun.extract_finRunFrom {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {q₀ : Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (h : OmegaRun transitions q₀ w r) {m n : ℕ} (hmn : m ≤ n) :
    FinRunFrom transitions (runState r m) (runState r n) (w.extract m n) (r.extract m n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k generalizing m with
  | zero =>
    simp only [Nat.add_zero, extract_eq_nil]
    exact FinRunFrom.nil (runState r m)
  | succ k ih =>
    have hstep : m + (k + 1) = (m + 1) + k := by omega
    have h1 : w.extract m (m + (k + 1)) = w m :: w.extract (m + 1) (m + (k + 1)) := by
      refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
      · simp [length_extract]; omega
      · rw [get_extract (by simpa [length_extract] using hi₁)]
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ]
          rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
          congr 1; omega
    have h2 : r.extract m (m + (k + 1)) = r m :: r.extract (m + 1) (m + (k + 1)) := by
      refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
      · simp [length_extract]; omega
      · rw [get_extract (by simpa [length_extract] using hi₁)]
        cases i with
        | zero => simp
        | succ i =>
          simp only [List.getElem_cons_succ]
          rw [get_extract (by simp [length_extract] at hi₂ ⊢; omega)]
          congr 1; omega
    rw [h1, h2]
    have hmem : LabeledTransition.mk (runState r m) (w m) (r m).vec (runState r (m + 1)) ∈
        transitions := by
      have heq :
          LabeledTransition.mk (runState r m) (w m) (r m).vec (runState r (m + 1)) = r m := by
        ext
        · rfl
        · exact (h.sym m).symm
        · rfl
        · exact (h.chain m).symm
      rw [heq]
      exact h.mem m
    have heq' :
        r m = LabeledTransition.mk (runState r m) (w m) (r m).vec (runState r (m + 1)) := by
      ext
      · rfl
      · exact h.sym m
      · rfl
      · exact h.chain m
    rw [heq']
    have ih' := @ih (m + 1) (Nat.le_add_right _ _)
    rw [← hstep] at ih'
    exact FinRunFrom.cons hmem ih'

theorem FinRunFrom.prepend_omegaRun {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p q : Q} {u : List α}
    {trs : List (LabeledTransition Q α d)} {w : ωSequence α}
    {r : ωSequence (LabeledTransition Q α d)}
    (hfin : FinRunFrom transitions p q u trs) (hinf : OmegaRun transitions q w r) :
    OmegaRun transitions p (u ++ω w) (trs ++ω r) := by
  induction hfin with
  | nil _ => exact hinf
  | @cons p' q' r' a v u' trs' hmem hrest ih =>
    have htail := ih hinf
    refine ⟨rfl, ?_, ?_, ?_⟩
    · intro n
      cases n with
      | zero => exact htail.init.symm
      | succ n => exact htail.chain n
    · intro n
      cases n with
      | zero => rfl
      | succ n => exact htail.sym n
    · intro n
      cases n with
      | zero => exact hmem
      | succ n => exact htail.mem n

/-! ### Parikh automata and acceptance conditions -/

/-- A Parikh automaton (PA) `𝒜 = (Q, Σ, q₀, Δ, F, C)` of dimension `d` (Section 2.4).
As in the literature, the transition set `Δ` is finite and `C ⊆ ℕ^d` is semi-linear. -/
@[ext]
structure ParikhAutomaton (Q α : Type*) (d : ℕ) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Finite set of labeled transitions `Δ ⊆ Q × Σ × ℕ^d × Q`. -/
  transitions : Set (LabeledTransition Q α d)
  /-- Finiteness of `Δ`. -/
  finite_transitions : transitions.Finite
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q
  /-- Semi-linear target set `C ⊆ ℕ^d`. -/
  target : Set (Fin d → ℕ)
  /-- Semi-linearity of `C`. -/
  semilinear_target : IsSemilinearSet target

namespace ParikhAutomaton

variable {Q α : Type*} {d : ℕ}

/-- A Parikh automaton is *complete* if every state and input symbol has at least one
outgoing transition (Section 3, Remark 3.1). -/
def IsComplete (A : ParikhAutomaton Q α d) : Prop :=
  ∀ (p : Q) (a : α), ∃ v q, ⟨p, a, v, q⟩ ∈ A.transitions

/-- A Parikh automaton is *deterministic* if for every state and symbol there is at most
one outgoing labeled transition. -/
def IsDeterministic (A : ParikhAutomaton Q α d) : Prop :=
  ∀ p a v₁ q₁ v₂ q₂, ⟨p, a, v₁, q₁⟩ ∈ A.transitions → ⟨p, a, v₂, q₂⟩ ∈ A.transitions →
    v₁ = v₂ ∧ q₁ = q₂

/-- The finite-word language `L(𝒜)` recognized by a Parikh automaton `𝒜` (Section 2.4). -/
def language (A : ParikhAutomaton Q α d) : Language α :=
  { w | ∃ q trs, FinRunFrom A.transitions A.init q w trs ∧ q ∈ A.accept ∧
    parikhImage trs ∈ A.target }

theorem mem_language_iff (A : ParikhAutomaton Q α d) (w : List α) :
    w ∈ A.language ↔ ∃ q trs, FinRunFrom A.transitions A.init q w trs ∧ q ∈ A.accept ∧
      parikhImage trs ∈ A.target :=
  Iff.rfl

/-- SPBA acceptance condition on an infinite run `r` (Section 3):
accepting states occur at strictly increasing positive positions `k 1 < k 2 < ...` (with
`k 0 = 0`), and every segment `r_{k_m + 1} ... r_{k_{m+1}}` has Parikh image in `A.target`. -/
def spbaAccepts (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧
    (∀ i, 0 < i → (runState r i ∈ A.accept ↔ ∃ m, i = k (m + 1))) ∧
    (∀ m, parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target)

/-- The $\omega$-language `S_ω(𝒜)` recognized by `𝒜` as a strong reset PBA (SPBA). -/
def spbaLanguage (A : ParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ r, OmegaRun A.transitions A.init w r ∧ A.spbaAccepts r }⟩

theorem mem_spbaLanguage_iff (A : ParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.spbaLanguage ↔ ∃ r, OmegaRun A.transitions A.init w r ∧ A.spbaAccepts r :=
  Iff.rfl

/-- RPA acceptance condition: there is an accepting hit at some position `i ≥ 1`. -/
def rpaAccepts (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  ∃ i, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target

/-- The $\omega$-language `R_ω(𝒜)` recognized by `𝒜` as a reachability PA (RPA). -/
def rpaLanguage (A : ParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ r, OmegaRun A.transitions A.init w r ∧ A.rpaAccepts r }⟩

theorem mem_rpaLanguage_iff (A : ParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.rpaLanguage ↔ ∃ r, OmegaRun A.transitions A.init w r ∧ A.rpaAccepts r :=
  Iff.rfl

/-- PPBA acceptance condition: there are infinitely many accepting hits `i ≥ 1`. -/
def ppbaAccepts (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  ∃ᶠ i in atTop, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target

/-- The $\omega$-language `P_ω(𝒜)` recognized by `𝒜` as a prefix PBA (PPBA). -/
def ppbaLanguage (A : ParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ r, OmegaRun A.transitions A.init w r ∧ A.ppbaAccepts r }⟩

theorem mem_ppbaLanguage_iff (A : ParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.ppbaLanguage ↔ ∃ r, OmegaRun A.transitions A.init w r ∧ A.ppbaAccepts r :=
  Iff.rfl

/-- RPBA acceptance condition: at least one accepting hit `i ≥ 1`, and infinitely many
visits to accepting states. -/
def rpbaAccepts (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  (∃ i, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target) ∧
    (∃ᶠ j in atTop, runState r j ∈ A.accept)

/-- The $\omega$-language `B_ω(𝒜)` recognized by `𝒜` as a reachability PBA (RPBA). -/
def rpbaLanguage (A : ParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ r, OmegaRun A.transitions A.init w r ∧ A.rpbaAccepts r }⟩

theorem mem_rpbaLanguage_iff (A : ParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.rpbaLanguage ↔ ∃ r, OmegaRun A.transitions A.init w r ∧ A.rpbaAccepts r :=
  Iff.rfl

end ParikhAutomaton

/-- A limit Parikh-Büchi automaton (LPBA) `𝒜 = (Q, Σ, q₀, Δ, F, C)` where `C ⊆ (ℕ ∪ {∞})^d`
is semi-linear (Section 3). -/
@[ext]
structure LimitParikhAutomaton (Q α : Type*) (d : ℕ) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Finite set of labeled transitions `Δ ⊆ Q × Σ × ℕ^d × Q`. -/
  transitions : Set (LabeledTransition Q α d)
  /-- Finiteness of `Δ`. -/
  finite_transitions : transitions.Finite
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q
  /-- Semi-linear target set `C ⊆ (ℕ ∪ {∞})^d`. -/
  target : Set (Fin d → ℕ∞)
  /-- Semi-linearity of `C` in `(ℕ ∪ {∞})^d`. -/
  semilinear_target : IsSemilinearSet target

namespace LimitParikhAutomaton

variable {Q α : Type*} {d : ℕ}

/-- An LPBA is deterministic if every state and input symbol has at most one transition. -/
def IsDeterministic (A : LimitParikhAutomaton Q α d) : Prop :=
  ∀ p a v₁ q₁ v₂ q₂, ⟨p, a, v₁, q₁⟩ ∈ A.transitions → ⟨p, a, v₂, q₂⟩ ∈ A.transitions →
    v₁ = v₂ ∧ q₁ = q₂

/-- LPBA acceptance condition: infinitely many visits to `A.accept`, and the infinite
extended Parikh image `limitParikhImage r` lies in `A.target`. -/
def lpbaAccepts (A : LimitParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  (∃ᶠ i in atTop, runState r i ∈ A.accept) ∧ limitParikhImage r ∈ A.target

/-- The $\omega$-language `L_ω(𝒜)` recognized by an LPBA `𝒜`. -/
def lpbaLanguage (A : LimitParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ r, OmegaRun A.transitions A.init w r ∧ A.lpbaAccepts r }⟩

theorem mem_lpbaLanguage_iff (A : LimitParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.lpbaLanguage ↔ ∃ r, OmegaRun A.transitions A.init w r ∧ A.lpbaAccepts r :=
  Iff.rfl

end LimitParikhAutomaton

/-! ### Language classes -/

/-- A language `L ⊆ Σ*` is *Parikh-recognizable* (`L ∈ 𝓛_PA`) if it is recognized by some
finite-state Parikh automaton (Section 2.4). -/
def IsParikhRecognizable {α : Type*} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.language = L

/-- An $\omega$-language `L ⊆ Σ^ω` has Büchi form over classes `(P₁, P₂)` if it is a finite
union `⋃ i : Fin n, U_i · V_i^ω` with `P₁ (U i)` and `P₂ (V i)`. -/
def IsBuchiForm {α : Type*} [Inhabited α] (P₁ P₂ : Language α → Prop)
    (L : ωLanguage α) : Prop :=
  ∃ (n : ℕ) (U V : Fin n → Language α),
    (∀ i, P₁ (U i) ∧ P₂ (V i)) ∧ L = ⨆ i, U i * (V i)^ω

/-- The class `𝓛_{Reg, Reg}^ω` of finite unions `⋃_i U_i V_i^ω` with `U_i, V_i` regular. -/
def IsLRegReg {α : Type*} [Inhabited α] (L : ωLanguage α) : Prop :=
  IsBuchiForm Language.IsRegular Language.IsRegular L

/-- The class `𝓛_{PA, Reg}^ω` of finite unions `⋃_i U_i V_i^ω` with `U_i` Parikh-recognizable
and `V_i` regular. -/
def IsLPAReg {α : Type*} [Inhabited α] (L : ωLanguage α) : Prop :=
  IsBuchiForm IsParikhRecognizable Language.IsRegular L

/-- The class `𝓛_{Reg, PA}^ω` of finite unions `⋃_i U_i V_i^ω` with `U_i` regular and `V_i`
Parikh-recognizable. -/
def IsLRegPA {α : Type*} [Inhabited α] (L : ωLanguage α) : Prop :=
  IsBuchiForm Language.IsRegular IsParikhRecognizable L

/-- The class `𝓛_{PA, PA}^ω` of finite unions `⋃_i U_i V_i^ω` with `U_i, V_i`
Parikh-recognizable. -/
def IsLPAPA {α : Type*} [Inhabited α] (L : ωLanguage α) : Prop :=
  IsBuchiForm IsParikhRecognizable IsParikhRecognizable L

/-- The class `𝓛_SPBA` of SPBA-recognizable $\omega$-languages. -/
def IsLSPBA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.spbaLanguage = L

/-- The class `𝓛_PPBA` of PPBA-recognizable $\omega$-languages. -/
def IsLPPBA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.ppbaLanguage = L

/-- The class `𝓛_RPA` of RPA-recognizable $\omega$-languages. -/
def IsLRPA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.rpaLanguage = L

/-- The class of $\omega$-languages recognized by complete RPAs (Remark 3.1). -/
def IsCompleteLRPA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
    A.IsComplete ∧ A.rpaLanguage = L

/-- The class `𝓛_RPBA` of RPBA-recognizable $\omega$-languages. -/
def IsLRPBA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.rpbaLanguage = L

/-- The class `𝓛_LPBA` of LPBA-recognizable $\omega$-languages. -/
def IsLLPBA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : LimitParikhAutomaton Q α d), A.lpbaLanguage = L

/-- The class of deterministic LPBA-recognizable $\omega$-languages (Remark 3.2). -/
def IsDetLLPBA {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : LimitParikhAutomaton Q α d),
    A.IsDeterministic ∧ A.lpbaLanguage = L

/-! ### Generalized Büchi automata (GBA) and Generalized Transition Büchi automata (GTBA) -/

/-- A transition triple `(src, sym, dst)` for unlabeled finite/Büchi automata. -/
@[ext]
structure Transition (Q α : Type*) where
  /-- Source state. -/
  src : Q
  /-- Input symbol. -/
  sym : α
  /-- Target state. -/
  dst : Q

/-- A Generalized Büchi Automaton (GBA) `𝒜 = (Q, Σ, q₀, Δ, ℱ)` (Section 4). -/
@[ext]
structure GeneralizedBuchiAutomaton (Q α : Type*) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Transition relation `Δ ⊆ Q × Σ × Q`. -/
  transitions : Set (Transition Q α)
  /-- Family of accepting state sets `ℱ ⊆ 2^Q`. -/
  acceptSets : Set (Set Q)

/-- An infinite run of a GBA/GTBA on `w`. -/
structure UnlabeledOmegaRun {Q α : Type*} (transitions : Set (Transition Q α)) (q₀ : Q)
    (w : ωSequence α) (r : ωSequence (Transition Q α)) : Prop where
  /-- Initial state match. -/
  init : (r 0).src = q₀
  /-- Consecutive state chaining. -/
  chain : ∀ n, (r n).dst = (r (n + 1)).src
  /-- Symbol match. -/
  sym : ∀ n, (r n).sym = w n
  /-- Transition membership. -/
  mem : ∀ n, r n ∈ transitions

/-- The $\omega$-language recognized by a GBA. -/
def GeneralizedBuchiAutomaton.language {Q α : Type*}
    (A : GeneralizedBuchiAutomaton Q α) : ωLanguage α :=
  ⟨{ w | ∃ r, UnlabeledOmegaRun A.transitions A.init w r ∧
    ∀ F ∈ A.acceptSets, ∃ᶠ i in atTop, (r i).dst ∈ F }⟩

theorem GeneralizedBuchiAutomaton.mem_language_iff {Q α : Type*}
    (A : GeneralizedBuchiAutomaton Q α) (w : ωSequence α) :
    w ∈ A.language ↔ ∃ r, UnlabeledOmegaRun A.transitions A.init w r ∧
      ∀ F ∈ A.acceptSets, ∃ᶠ i in atTop, (r i).dst ∈ F :=
  Iff.rfl

/-- An $\omega$-language is GBA-recognizable if recognized by a finite-state GBA with finite
acceptance family. -/
def IsGBARecognizable {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GeneralizedBuchiAutomaton Q α),
    A.acceptSets.Finite ∧ A.language = L

/-- A Generalized Transition Büchi Automaton (GTBA) `𝒜 = (Q, Σ, q₀, Δ, 𝒯)` (Section 4). -/
@[ext]
structure GeneralizedTransitionBuchiAutomaton (Q α : Type*) where
  /-- Initial state `q₀`. -/
  init : Q
  /-- Transition set `Δ ⊆ Q × Σ × Q`. -/
  transitions : Set (Transition Q α)
  /-- Family of accepting transition sets `𝒯 ⊆ 2^Δ`. -/
  acceptTransSets : Set (Set (Transition Q α))

/-- The $\omega$-language recognized by a GTBA. -/
def GeneralizedTransitionBuchiAutomaton.language {Q α : Type*}
    (A : GeneralizedTransitionBuchiAutomaton Q α) : ωLanguage α :=
  ⟨{ w | ∃ r, UnlabeledOmegaRun A.transitions A.init w r ∧
    ∀ T ∈ A.acceptTransSets, ∃ᶠ i in atTop, r i ∈ T }⟩

theorem GeneralizedTransitionBuchiAutomaton.mem_language_iff {Q α : Type*}
    (A : GeneralizedTransitionBuchiAutomaton Q α) (w : ωSequence α) :
    w ∈ A.language ↔ ∃ r, UnlabeledOmegaRun A.transitions A.init w r ∧
      ∀ T ∈ A.acceptTransSets, ∃ᶠ i in atTop, r i ∈ T :=
  Iff.rfl

/-- An $\omega$-language is GTBA-recognizable if recognized by a finite-state GTBA with finite
transition set and finite acceptance family. -/
def IsGTBARecognizable {α : Type*} (L : ωLanguage α) : Prop :=
  ∃ (Q : Type) (_ : Finite Q) (A : GeneralizedTransitionBuchiAutomaton Q α),
    A.transitions.Finite ∧ A.acceptTransSets.Finite ∧ A.language = L

/-! ### Digraph reachability, strongly connected components, and condensation -/

/-- Reachability in a directed graph `G : Digraph V` (Section 2.5). -/
def DigraphReaches {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  Relation.ReflTransGen G.Adj u v

theorem digraphReaches_refl {V : Type*} (G : Digraph V) (u : V) :
    DigraphReaches G u u :=
  Relation.ReflTransGen.refl

theorem digraphReaches_trans {V : Type*} {G : Digraph V} {u v w : V}
    (h₁ : DigraphReaches G u v) (h₂ : DigraphReaches G v w) :
    DigraphReaches G u w :=
  h₁.trans h₂

theorem digraphReaches_single {V : Type*} {G : Digraph V} {u v : V} (h : G.Adj u v) :
    DigraphReaches G u v :=
  Relation.ReflTransGen.single h

/-- Mutual reachability (same strongly connected component) in `G : Digraph V`. -/
def DigraphSameSCC {V : Type*} (G : Digraph V) (u v : V) : Prop :=
  DigraphReaches G u v ∧ DigraphReaches G v u

/-- The equivalence relation partitioning `V` into strongly connected components of `G`. -/
def digraphSCCSetoid {V : Type*} (G : Digraph V) : Setoid V where
  r := DigraphSameSCC G
  iseqv := ⟨fun u ↦ ⟨digraphReaches_refl G u, digraphReaches_refl G u⟩,
    fun h ↦ ⟨h.2, h.1⟩,
    fun h₁ h₂ ↦ ⟨digraphReaches_trans h₁.1 h₂.1, digraphReaches_trans h₂.2 h₁.2⟩⟩

/-- The type of strongly connected components `SCC(G)` of a directed graph `G`. -/
@[expose]
def DigraphSCC {V : Type*} (G : Digraph V) : Type _ :=
  Quotient (digraphSCCSetoid G)

/-- Projection of a vertex to its strongly connected component in `DigraphSCC G`. -/
def digraphToSCC {V : Type*} (G : Digraph V) (v : V) : DigraphSCC G :=
  Quotient.mk (digraphSCCSetoid G) v

theorem digraphToSCC_eq_iff {V : Type*} {G : Digraph V} {u v : V} :
    digraphToSCC G u = digraphToSCC G v ↔ DigraphSameSCC G u v :=
  Quotient.eq

/-- The condensation DAG `C(G)` of `G` (Section 2.5): vertices are SCCs, with a directed edge
`(U, V)` iff `U ≠ V` and some `u ∈ U`, `v ∈ V` satisfy `G.Adj u v`. -/
def digraphCondensation {V : Type*} (G : Digraph V) : Digraph (DigraphSCC G) where
  Adj U V := U ≠ V ∧ ∃ u v, digraphToSCC G u = U ∧ digraphToSCC G v = V ∧ G.Adj u v

/-- An SCC `U` is a *leaf* of `C(G)` if it has no outgoing edges in `C(G)` (Section 2.5). -/
def DigraphIsLeafSCC {V : Type*} (G : Digraph V) (U : DigraphSCC G) : Prop :=
  ∀ W : DigraphSCC G, ¬ (digraphCondensation G).Adj U W

/-- A vertex `v` lies in a leaf SCC of `G` iff every vertex reachable from `v` can reach `v`. -/
theorem digraphIsLeafSCC_mk_iff {V : Type*} {G : Digraph V} {u : V} :
    DigraphIsLeafSCC G (digraphToSCC G u) ↔
      ∀ v w, DigraphSameSCC G u v → G.Adj v w → DigraphSameSCC G u w := by
  constructor
  · intro hleaf v w huv hvw
    by_contra hne
    have hq : digraphToSCC G u ≠ digraphToSCC G w := by
      intro heq
      exact hne (digraphToSCC_eq_iff.mp heq)
    exact hleaf (digraphToSCC G w) ⟨hq, v, w, digraphToSCC_eq_iff.mpr huv.symm, rfl, hvw⟩
  · intro h W ⟨hne, v, w, hv, hw, hvw⟩
    have huv : DigraphSameSCC G u v := (digraphToSCC_eq_iff.mp hv).symm
    have huw : DigraphSameSCC G u w := h v w huv hvw
    exact hne ((digraphToSCC_eq_iff.mpr huw).trans hw)

theorem digraphIsLeafSCC_reaches_closed {V : Type*} {G : Digraph V} {u v : V}
    (hleaf : DigraphIsLeafSCC G (digraphToSCC G u)) (hreach : DigraphReaches G u v) :
    DigraphSameSCC G u v := by
  induction hreach with
  | refl => exact ⟨digraphReaches_refl G u, digraphReaches_refl G u⟩
  | tail _ hstep ih =>
    exact (digraphIsLeafSCC_mk_iff.mp hleaf) _ _ ih hstep

/-- A directed graph `G` has a single strongly connected component (`SCC(G) = {V(G)}`),
i.e., every pair of vertices is mutually reachable. -/
def DigraphIsSingleSCC {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, DigraphSameSCC G u v

/-! ### Underlying graph and structural restrictions on SPBAs (Section 5) -/

/-- The underlying directed graph of a transition set `transitions` (Section 2.5). -/
def transitionsDigraph {Q α : Type*} {d : ℕ}
    (transitions : Set (LabeledTransition Q α d)) : Digraph Q where
  Adj p q := ∃ a v, ⟨p, a, v, q⟩ ∈ transitions

/-- The underlying directed graph of a Parikh automaton. -/
def ParikhAutomaton.underlyingDigraph {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) : Digraph Q :=
  transitionsDigraph A.transitions

theorem ParikhAutomaton.underlyingDigraph_eq {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) :
    A.underlyingDigraph = transitionsDigraph A.transitions := by
  rfl

theorem ParikhAutomaton.underlyingDigraph_adj {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) (p q : Q) :
    A.underlyingDigraph.Adj p q ↔ ∃ a v, ⟨p, a, v, q⟩ ∈ A.transitions :=
  Iff.rfl

theorem FinRunFrom.reaches {Q α : Type*} {d : ℕ}
    {transitions : Set (LabeledTransition Q α d)} {p q : Q} {w : List α}
    {trs : List (LabeledTransition Q α d)} (h : FinRunFrom transitions p q w trs) :
    DigraphReaches (transitionsDigraph transitions) p q := by
  induction h with
  | nil p => exact digraphReaches_refl _ p
  | @cons p q r a v _ _ hmem _ ih =>
    exact digraphReaches_trans (digraphReaches_single ⟨a, v, hmem⟩) ih

/-- Property of Theorem 5.1 (`thm:lpapa`): accepting states appear only in leaves of the
condensation `C(𝒜)`, and there is at most one accepting state per leaf. -/
def ParikhAutomaton.HasLeafAccepting {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) : Prop :=
  (∀ f ∈ A.accept, DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph f)) ∧
    (∀ f₁ ∈ A.accept, ∀ f₂ ∈ A.accept,
      digraphToSCC A.underlyingDigraph f₁ = digraphToSCC A.underlyingDigraph f₂ → f₁ = f₂)

/-- Literal property (a) of Theorem 5.2 (`thm:lregpa`): accepting states appear only in leaves
with at most one accepting state per leaf, and any state in a leaf with an ingoing transition
from outside the leaf must be that unique accepting state. -/
def ParikhAutomaton.HasUniqueLeafEntry {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) : Prop :=
  A.HasLeafAccepting ∧
    ∀ p a v q, ⟨p, a, v, q⟩ ∈ A.transitions →
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
      digraphToSCC A.underlyingDigraph p ≠ digraphToSCC A.underlyingDigraph q →
      q ∈ A.accept

/-- Property (b) of Theorem 5.2 (`thm:lregpa`): only transitions connecting two states in a
leaf SCC may be labeled with a non-zero vector. -/
def ParikhAutomaton.HasLeafOnlyNonzeroVec {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) : Prop :=
  ∀ t ∈ A.transitions, t.vec ≠ 0 →
    DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph t.src) ∧
      digraphToSCC A.underlyingDigraph t.src = digraphToSCC A.underlyingDigraph t.dst

/-- A Parikh automaton with a set of initial states `Q₀ ⊆ Q`, used in the sharp repair of
Theorem 5.2 (`thm:lregpa`). -/
@[ext]
structure MultiInitParikhAutomaton (Q α : Type*) (d : ℕ) where
  /-- Set of initial states `Q₀ ⊆ Q`. -/
  init : Set Q
  /-- Finite set of labeled transitions `Δ ⊆ Q × Σ × ℕ^d × Q`. -/
  transitions : Set (LabeledTransition Q α d)
  /-- Finiteness of `Δ`. -/
  finite_transitions : transitions.Finite
  /-- Set of accepting states `F ⊆ Q`. -/
  accept : Set Q
  /-- Semi-linear target set `C ⊆ ℕ^d`. -/
  target : Set (Fin d → ℕ)
  /-- Semi-linearity of `C`. -/
  semilinear_target : IsSemilinearSet target

namespace MultiInitParikhAutomaton

variable {Q α : Type*} {d : ℕ}

/-- Underlying directed graph of a multi-initial-state Parikh automaton. -/
def underlyingDigraph (A : MultiInitParikhAutomaton Q α d) : Digraph Q :=
  transitionsDigraph A.transitions

theorem underlyingDigraph_eq (A : MultiInitParikhAutomaton Q α d) :
    A.underlyingDigraph = transitionsDigraph A.transitions := by
  rfl

/-- SPBA acceptance condition on an infinite run `r` of a multi-initial-state PA. -/
def spbaAccepts (A : MultiInitParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) : Prop :=
  ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧
    (∀ i, 0 < i → (runState r i ∈ A.accept ↔ ∃ m, i = k (m + 1))) ∧
    (∀ m, parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target)

/-- The $\omega$-language `S_ω(𝒜)` recognized by a multi-initial-state SPBA. -/
def spbaLanguage (A : MultiInitParikhAutomaton Q α d) : ωLanguage α :=
  ⟨{ w | ∃ q₀ ∈ A.init, ∃ r, OmegaRun A.transitions q₀ w r ∧ A.spbaAccepts r }⟩

theorem mem_spbaLanguage_iff (A : MultiInitParikhAutomaton Q α d) (w : ωSequence α) :
    w ∈ A.spbaLanguage ↔
      ∃ q₀ ∈ A.init, ∃ r, OmegaRun A.transitions q₀ w r ∧ A.spbaAccepts r :=
  Iff.rfl

/-- Repaired property (a') of Theorem 5.2 (`thm:lregpa`): accepting states appear only in
leaves of `C(𝒜)` with at most one per leaf, and any state in a leaf that is either initial
or has an ingoing transition from outside the leaf must be that unique accepting state. -/
def HasUniqueLeafEntryOrInit (A : MultiInitParikhAutomaton Q α d) : Prop :=
  (∀ f ∈ A.accept, DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph f)) ∧
    (∀ f₁ ∈ A.accept, ∀ f₂ ∈ A.accept,
      digraphToSCC A.underlyingDigraph f₁ = digraphToSCC A.underlyingDigraph f₂ → f₁ = f₂) ∧
    (∀ p a v q, ⟨p, a, v, q⟩ ∈ A.transitions →
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
      digraphToSCC A.underlyingDigraph p ≠ digraphToSCC A.underlyingDigraph q →
      q ∈ A.accept) ∧
    (∀ q ∈ A.init,
      DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
      q ∈ A.accept)

/-- Property (b) for multi-initial-state SPBAs: only transitions connecting states in a leaf
may carry a non-zero vector. -/
def HasLeafOnlyNonzeroVec (A : MultiInitParikhAutomaton Q α d) : Prop :=
  ∀ t ∈ A.transitions, t.vec ≠ 0 →
    DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph t.src) ∧
      digraphToSCC A.underlyingDigraph t.src = digraphToSCC A.underlyingDigraph t.dst

theorem underlyingDigraph_adj (A : MultiInitParikhAutomaton Q α d) (p q : Q) :
    A.underlyingDigraph.Adj p q ↔ ∃ a v, ⟨p, a, v, q⟩ ∈ A.transitions :=
  Iff.rfl

theorem spbaAccepts_iff (A : MultiInitParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) :
    A.spbaAccepts r ↔
      ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧
        (∀ i, 0 < i → (runState r i ∈ A.accept ↔ ∃ m, i = k (m + 1))) ∧
        (∀ m, parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target) :=
  Iff.rfl

theorem hasUniqueLeafEntryOrInit_iff (A : MultiInitParikhAutomaton Q α d) :
    A.HasUniqueLeafEntryOrInit ↔
      (∀ f ∈ A.accept,
          DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph f)) ∧
        (∀ f₁ ∈ A.accept, ∀ f₂ ∈ A.accept,
          digraphToSCC A.underlyingDigraph f₁ = digraphToSCC A.underlyingDigraph f₂ → f₁ = f₂) ∧
        (∀ p a v q, ⟨p, a, v, q⟩ ∈ A.transitions →
          DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
          digraphToSCC A.underlyingDigraph p ≠ digraphToSCC A.underlyingDigraph q →
          q ∈ A.accept) ∧
        (∀ q ∈ A.init,
          DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
          q ∈ A.accept) :=
  Iff.rfl

theorem hasLeafOnlyNonzeroVec_iff (A : MultiInitParikhAutomaton Q α d) :
    A.HasLeafOnlyNonzeroVec ↔
      ∀ t ∈ A.transitions, t.vec ≠ 0 →
        DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph t.src) ∧
          digraphToSCC A.underlyingDigraph t.src = digraphToSCC A.underlyingDigraph t.dst :=
  Iff.rfl

end MultiInitParikhAutomaton

/-! ### Characterization (`*_iff`) lemmas for public predicates -/

theorem ParikhAutomaton.isComplete_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d) :
    A.IsComplete ↔ ∀ (p : Q) (a : α), ∃ v q, ⟨p, a, v, q⟩ ∈ A.transitions :=
  Iff.rfl

theorem ParikhAutomaton.isDeterministic_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d) :
    A.IsDeterministic ↔
      ∀ p a v₁ q₁ v₂ q₂, ⟨p, a, v₁, q₁⟩ ∈ A.transitions → ⟨p, a, v₂, q₂⟩ ∈ A.transitions →
        v₁ = v₂ ∧ q₁ = q₂ :=
  Iff.rfl

theorem ParikhAutomaton.spbaAccepts_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) :
    A.spbaAccepts r ↔
      ∃ k : ℕ → ℕ, k 0 = 0 ∧ StrictMono k ∧
        (∀ i, 0 < i → (runState r i ∈ A.accept ↔ ∃ m, i = k (m + 1))) ∧
        (∀ m, parikhImage (r.extract (k m) (k (m + 1))) ∈ A.target) :=
  Iff.rfl

theorem ParikhAutomaton.rpaAccepts_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) :
    A.rpaAccepts r ↔
      ∃ i, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target :=
  Iff.rfl

theorem ParikhAutomaton.ppbaAccepts_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) :
    A.ppbaAccepts r ↔
      ∃ᶠ i in atTop, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target :=
  Iff.rfl

theorem ParikhAutomaton.rpbaAccepts_iff {Q α : Type*} {d : ℕ} (A : ParikhAutomaton Q α d)
    (r : ωSequence (LabeledTransition Q α d)) :
    A.rpbaAccepts r ↔
      (∃ i, 0 < i ∧ runState r i ∈ A.accept ∧ parikhImage (r.extract 0 i) ∈ A.target) ∧
        (∃ᶠ j in atTop, runState r j ∈ A.accept) :=
  Iff.rfl

theorem LimitParikhAutomaton.isDeterministic_iff {Q α : Type*} {d : ℕ}
    (A : LimitParikhAutomaton Q α d) :
    A.IsDeterministic ↔
      ∀ p a v₁ q₁ v₂ q₂, ⟨p, a, v₁, q₁⟩ ∈ A.transitions → ⟨p, a, v₂, q₂⟩ ∈ A.transitions →
        v₁ = v₂ ∧ q₁ = q₂ :=
  Iff.rfl

theorem LimitParikhAutomaton.lpbaAccepts_iff {Q α : Type*} {d : ℕ}
    (A : LimitParikhAutomaton Q α d) (r : ωSequence (LabeledTransition Q α d)) :
    A.lpbaAccepts r ↔
      (∃ᶠ i in atTop, runState r i ∈ A.accept) ∧ limitParikhImage r ∈ A.target :=
  Iff.rfl

theorem isParikhRecognizable_iff {α : Type*} (L : Language α) :
    IsParikhRecognizable L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.language = L :=
  Iff.rfl

theorem isBuchiForm_iff {α : Type*} [Inhabited α] (P₁ P₂ : Language α → Prop)
    (L : ωLanguage α) :
    IsBuchiForm P₁ P₂ L ↔
      ∃ (n : ℕ) (U V : Fin n → Language α),
        (∀ i, P₁ (U i) ∧ P₂ (V i)) ∧ L = ⨆ i, U i * (V i)^ω :=
  Iff.rfl

theorem isLRegReg_iff {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLRegReg L ↔ IsBuchiForm Language.IsRegular Language.IsRegular L :=
  Iff.rfl

theorem isLPAReg_iff {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLPAReg L ↔ IsBuchiForm IsParikhRecognizable Language.IsRegular L :=
  Iff.rfl

theorem isLRegPA_iff {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLRegPA L ↔ IsBuchiForm Language.IsRegular IsParikhRecognizable L :=
  Iff.rfl

theorem isLPAPA_iff {α : Type*} [Inhabited α] (L : ωLanguage α) :
    IsLPAPA L ↔ IsBuchiForm IsParikhRecognizable IsParikhRecognizable L :=
  Iff.rfl

theorem isLSPBA_iff {α : Type*} (L : ωLanguage α) :
    IsLSPBA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.spbaLanguage = L :=
  Iff.rfl

theorem isLPPBA_iff {α : Type*} (L : ωLanguage α) :
    IsLPPBA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.ppbaLanguage = L :=
  Iff.rfl

theorem isLRPA_iff {α : Type*} (L : ωLanguage α) :
    IsLRPA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.rpaLanguage = L :=
  Iff.rfl

theorem isCompleteLRPA_iff {α : Type*} (L : ωLanguage α) :
    IsCompleteLRPA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d),
        A.IsComplete ∧ A.rpaLanguage = L :=
  Iff.rfl

theorem isLRPBA_iff {α : Type*} (L : ωLanguage α) :
    IsLRPBA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : ParikhAutomaton Q α d), A.rpbaLanguage = L :=
  Iff.rfl

theorem isLLPBA_iff {α : Type*} (L : ωLanguage α) :
    IsLLPBA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : LimitParikhAutomaton Q α d),
        A.lpbaLanguage = L :=
  Iff.rfl

theorem isDetLLPBA_iff {α : Type*} (L : ωLanguage α) :
    IsDetLLPBA L ↔
      ∃ (Q : Type) (_ : Finite Q) (d : ℕ) (A : LimitParikhAutomaton Q α d),
        A.IsDeterministic ∧ A.lpbaLanguage = L :=
  Iff.rfl

theorem isGBARecognizable_iff {α : Type*} (L : ωLanguage α) :
    IsGBARecognizable L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : GeneralizedBuchiAutomaton Q α),
        A.acceptSets.Finite ∧ A.language = L :=
  Iff.rfl

theorem isGTBARecognizable_iff {α : Type*} (L : ωLanguage α) :
    IsGTBARecognizable L ↔
      ∃ (Q : Type) (_ : Finite Q) (A : GeneralizedTransitionBuchiAutomaton Q α),
        A.transitions.Finite ∧ A.acceptTransSets.Finite ∧ A.language = L :=
  Iff.rfl

theorem digraphReaches_iff {V : Type*} (G : Digraph V) (u v : V) :
    DigraphReaches G u v ↔ Relation.ReflTransGen G.Adj u v :=
  Iff.rfl

theorem digraphSameSCC_iff {V : Type*} (G : Digraph V) (u v : V) :
    DigraphSameSCC G u v ↔ DigraphReaches G u v ∧ DigraphReaches G v u :=
  Iff.rfl

theorem digraphIsSingleSCC_iff {V : Type*} (G : Digraph V) :
    DigraphIsSingleSCC G ↔ ∀ u v : V, DigraphSameSCC G u v :=
  Iff.rfl

theorem transitionsDigraph_adj {Q α : Type*} {d : ℕ}
    (transitions : Set (LabeledTransition Q α d)) (p q : Q) :
    (transitionsDigraph transitions).Adj p q ↔ ∃ a v, ⟨p, a, v, q⟩ ∈ transitions :=
  Iff.rfl

theorem ParikhAutomaton.hasLeafAccepting_iff {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) :
    A.HasLeafAccepting ↔
      (∀ f ∈ A.accept,
          DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph f)) ∧
        (∀ f₁ ∈ A.accept, ∀ f₂ ∈ A.accept,
          digraphToSCC A.underlyingDigraph f₁ = digraphToSCC A.underlyingDigraph f₂ → f₁ = f₂) :=
  Iff.rfl

theorem ParikhAutomaton.hasUniqueLeafEntry_iff {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) :
    A.HasUniqueLeafEntry ↔
      A.HasLeafAccepting ∧
        ∀ p a v q, ⟨p, a, v, q⟩ ∈ A.transitions →
          DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph q) →
          digraphToSCC A.underlyingDigraph p ≠ digraphToSCC A.underlyingDigraph q →
          q ∈ A.accept :=
  Iff.rfl

theorem ParikhAutomaton.hasLeafOnlyNonzeroVec_iff {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) :
    A.HasLeafOnlyNonzeroVec ↔
      ∀ t ∈ A.transitions, t.vec ≠ 0 →
        DigraphIsLeafSCC A.underlyingDigraph (digraphToSCC A.underlyingDigraph t.src) ∧
          digraphToSCC A.underlyingDigraph t.src = digraphToSCC A.underlyingDigraph t.dst :=
  Iff.rfl

end Papers.arxiv_2302_04087
