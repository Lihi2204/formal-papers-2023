module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keya Prakash, "Checking History-Determinism
   is NP-hard for Parity Automata", arXiv:2310.13498, https://arxiv.org/abs/2310.13498. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import Papers.arxiv_2310_13498.Encodings
public import Papers.arxiv_2310_13498.SimulationNP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Mathlib.Tactic.Linarith

/-!
# Inclusion-to-Simulation, Priority Compression, and Parity-to-Büchi Conversion (§5)

Formalizes the foundational components of Section 5 (`main.tex:488–528`) of Keya Prakash,
*"Checking History-Determinism is NP-hard for Parity Automata"* (`arXiv:2310.13498`):

* Lemma `lem:inclusion-to-sim` (`[Sch20, BHLST23]`): for any nondeterministic parity automaton `A`
  and history-deterministic parity automaton `B` over the same alphabet,
  `Simulates B A ↔ LanguageSubset A B`.
* Priority compression `compressAutomatonPriorities`: reduces `A.maxPrio` to
  `min A.maxPrio (2 * A.trans.length)` in polynomial time while preserving `WellFormed`, `language`,
  and `IsHistoryDeterministic`, and makes the compressed `maxPrio` computable in unary.
* Wait-and-guess parity-to-Büchi conversion `parityToBuchi`: converts a parity automaton `A` into a
  language-equivalent Büchi automaton (`minPrio = 1, maxPrio = 2`) with
  `A.numStates * (A.maxPrio / 2 + 2)` states (`computableInPolyTime_parityToBuchi_compressed`).
* Compiling Case-1 witness `coBuchi_not_oneState_buchi` showing why the literal `n₁ * d₁` state
  count in `main.tex:517, 526–528` fails for a 1-state co-Büchi automaton (`d₁ = 1`).

## Main definitions

* `Papers.arxiv_2310_13498.compressAutomatonPriorities`: polynomial-time priority compression.
* `Papers.arxiv_2310_13498.parityToBuchi`: wait-and-guess parity-to-Büchi conversion.
* `Papers.arxiv_2310_13498.oneStateCoBuchi`: 1-state co-Büchi automaton for `(0 + 1)* 1^ω`.

## Main results

* `Papers.arxiv_2310_13498.simulates_iff_languageSubset_of_hd`: Lemma `lem:inclusion-to-sim`.
* `Papers.arxiv_2310_13498.compressAutomatonPriorities_spec`,
  `Papers.arxiv_2310_13498.computableInPolyTime_compressAutomatonPriorities`,
  `Papers.arxiv_2310_13498.computableInPolyTime_compressAutomatonPriorities_maxPrio_unary`:
  correctness and polynomial-time computability of priority compression.
* `Papers.arxiv_2310_13498.parityToBuchi_wellFormed`,
  `Papers.arxiv_2310_13498.parityToBuchi_language_eq`,
  `Papers.arxiv_2310_13498.computableInPolyTime_parityToBuchi_compressed`:
  correctness and polynomial-time computability of parity-to-Büchi conversion.
* `Papers.arxiv_2310_13498.coBuchi_not_oneState_buchi`: witness refuting 1-state Büchi
  recognition of `oneStateCoBuchi`.
-/

public section

namespace Papers.arxiv_2310_13498

open Filter Turing.MultiTapeTM Cslib.Complexity Cslib

private theorem ptb_stepRun_to_lang {A : ParityAutomaton}
    {w : ωSequence (Fin A.alphabetSize)} {ρ : ℕ → A.Step}
    (hrun : A.IsStepRun w ρ) (hpar : SatisfiesParity fun n ↦ (ρ n).prio) :
    w ∈ A.language := by
  have hnosink : ∀ n, ρ n ≠ .sink := by
    intro k hk
    have hall : ∀ d, ρ (k + d) = .sink := by
      intro d
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        have hv := hrun.2 (k + d)
        rw [ih, ParityAutomaton.Step.dst_sink] at hv
        cases h : ρ (k + d + 1) with
        | sink => rfl
        | trans i => rw [h] at hv; simp at hv
    have hev : ∀ᶠ n in atTop, (ρ n).prio = 1 :=
      eventually_atTop.mpr ⟨k, fun n hn ↦ by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [hall d, ParityAutomaton.Step.prio_sink]⟩
    obtain ⟨m, hm_ev, hmf, hmb⟩ := hpar
    have hm1 := eq_of_max_infOcc hmf hmb hev.frequently (hev.mono fun _ h ↦ le_of_eq h)
    rw [hm1] at hm_ev
    exact Nat.not_even_one hm_ev
  classical
  have hex : ∀ n, ∃ i : Fin A.trans.length, ρ n = .trans i := fun n ↦ by
    cases h : ρ n with
    | sink => exact absurd h (hnosink n)
    | trans i => exact ⟨i, rfl⟩
  let r : ℕ → Fin A.trans.length := fun n ↦ (hex n).choose
  have hr_eq : ∀ n, ρ n = .trans (r n) := fun n ↦ (hex n).choose_spec
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h0 := hrun.1; rw [hr_eq 0] at h0; exact (Option.some.inj h0.1).symm
  · intro n
    have hn : (ρ n).ValidFrom (match n with | 0 => some A.init | j + 1 => (ρ j).dst) (w n).1 := by
      cases n with | zero => exact hrun.1 | succ j => exact hrun.2 j
    rw [hr_eq n] at hn; exact hn.2
  · intro n
    have hn := hrun.2 n; rw [hr_eq n, hr_eq (n + 1)] at hn
    exact (Option.some.inj hn.1).symm
  · convert hpar using 1; ext n; rw [hr_eq n]; rfl

/-! ### Lemma `lem:inclusion-to-sim` (§5, `main.tex:495–506`) -/

/-- Simulation always implies language inclusion (`(1) ⇒ (2)` of Lemma `lem:inclusion-to-sim`). -/
theorem languageSubset_of_simulates {A B : ParityAutomaton} (hsim : Simulates B A) :
    LanguageSubset A B := by
  obtain ⟨hα, σ, hσv, hσw⟩ := hsim
  refine ⟨hα.symm, fun w hw ↦ ?_⟩
  obtain ⟨rA, hrA, hparA⟩ := hw
  let ρA : ℕ → A.Step := fun n ↦ .trans (rA n)
  have hrunA : A.IsStepRun w ρA :=
    ⟨⟨congrArg some hrA.1.symm, hrA.2.1 0⟩,
     fun n ↦ ⟨congrArg some (hrA.2.2 n).symm, hrA.2.1 (n + 1)⟩⟩
  let pref : ℕ → List (Fin A.alphabetSize × A.Step × B.Step) :=
    Nat.rec [] fun n h ↦ h ++ [(w n, ρA n, σ h (w n) (ρA n))]
  let ρB : ℕ → B.Step := fun n ↦ σ (pref n) (w n) (ρA n)
  have hpref_eq : ∀ n, pref n = List.ofFn fun i : Fin n ↦ (w i.1, ρA i.1, ρB i.1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change pref n ++ [(w n, ρA n, ρB n)] = _
      rw [List.ofFn_succ', List.concat_eq_append, ih]
      simp only [Fin.val_castSucc, Fin.val_last]
  have hrunB : B.IsStepRun ⟨fun n ↦ (w n).cast hα.symm⟩ ρB := by
    refine ⟨?_, ?_⟩
    · have hv := hσv [] (w 0) (ρA 0) hrunA.1
      change (σ [] (w 0) (ρA 0)).ValidFrom (some B.init) ((w 0).cast hα.symm).1
      simpa only [List.map_nil, ParityAutomaton.stepsState_nil, Fin.val_cast] using hv
    · intro n
      have hstA : A.stepsState ((pref (n + 1)).map fun r ↦ r.2.1) = (ρA n).dst := by
        change A.stepsState ((pref n ++ [(w n, ρA n, ρB n)]).map fun r ↦ r.2.1) = (ρA n).dst
        simp
      have hstB : B.stepsState ((pref (n + 1)).map fun r ↦ r.2.2) = (ρB n).dst := by
        change B.stepsState ((pref n ++ [(w n, ρA n, ρB n)]).map fun r ↦ r.2.2) = (ρB n).dst
        simp
      have hv := hσv (pref (n + 1)) (w (n + 1)) (ρA (n + 1)) (hstA.symm ▸ hrunA.2 n)
      change (ρB (n + 1)).ValidFrom (ρB n).dst ((w (n + 1)).cast hα.symm).1
      simpa only [ρB, hstB, Fin.val_cast] using hv
  have hfol : FollowsSimStrategy B A σ w ρA ρB := fun n ↦ by dsimp only [ρB]; rw [hpref_eq n]
  have hparB := hσw w ρA ρB ⟨hrunA, hrunB⟩ hfol hparA
  exact ptb_stepRun_to_lang hrunB hparB

/-- **Lemma `lem:inclusion-to-sim` (§5, `[Sch20, BHLST23]`):**
Given a nondeterministic parity automaton `A` and a history-deterministic parity automaton `B` over
the same alphabet, `B` simulates `A` if and only if `L(A) ⊆ L(B)`. -/
theorem simulates_iff_languageSubset_of_hd {A B : ParityAutomaton}
    (hα : B.alphabetSize = A.alphabetSize) (hB_hd : IsHistoryDeterministic B) :
    Simulates B A ↔ LanguageSubset A B := by
  refine ⟨languageSubset_of_simulates, fun ⟨_, hsub⟩ ↦ ?_⟩
  obtain ⟨σB, hσBv, hσBw⟩ := hB_hd
  let σ : SimStrategy B A := fun hist a _ ↦
    σB (hist.map fun r ↦ (r.1.cast hα.symm, r.2.2)) (a.cast hα.symm)
  refine ⟨hα, σ, ?_, ?_⟩
  · intro hist a _ _
    have hmap : ((hist.map fun r ↦ (r.1.cast hα.symm, r.2.2)).map Prod.snd) =
        hist.map fun r ↦ r.2.2 := by rw [List.map_map]; rfl
    have hv := hσBv (hist.map fun r ↦ (r.1.cast hα.symm, r.2.2)) (a.cast hα.symm)
    simpa only [hmap, Fin.val_cast] using hv
  · intro w ρA ρB hplay hfol hparA
    have hwA : w ∈ A.language := ptb_stepRun_to_lang hplay.1 hparA
    have hwB : (⟨fun n ↦ (w n).cast hα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈ B.language :=
      hsub w hwA
    have hfolB : FollowsLetterStrategy B σB ⟨fun n ↦ (w n).cast hα.symm⟩ ρB := fun n ↦ by
      have hf := hfol n
      dsimp only [σ] at hf
      change ρB n = σB (List.ofFn fun i : Fin n ↦ ((w i.1).cast hα.symm, ρB i.1))
        ((w n).cast hα.symm)
      simpa only [List.map_ofFn, Function.comp_def] using hf
    exact hσBw ⟨fun n ↦ (w n).cast hα.symm⟩ ρB hplay.2 hfolB hwB

/-! ### Priority Compression for Parity Automata -/

/-- Compress transition priorities of a parity automaton whenever `2 * |Δ| < maxPrio`, mapping each
priority `p` to `2 * #{distinct q ∈ ps | q < p} + (p % 2)` so that
`maxPrio ≤ min A.maxPrio (2 * A.trans.length)` while preserving relative order, parity, language,
and history-determinism. -/
@[expose] def compressAutomatonPriorities (A : ParityAutomaton) : ParityAutomaton :=
  if decide (2 * A.trans.length < A.maxPrio) then
    let ps := (A.trans.map Transition.prio).eraseDupsBy fun a b ↦ decide (a = b)
    { numStates := A.numStates
      alphabetSize := A.alphabetSize
      init := A.init
      trans := A.trans.map fun t ↦
        { src := t.src
          sym := t.sym
          dst := t.dst
          prio := 2 * (ps.filter fun q ↦ decide (q < t.prio)).length + (t.prio &&& 1) }
      minPrio := 0
      maxPrio := 2 * A.trans.length }
  else A

/-- `compressAutomatonPriorities` preserves `numStates`. -/
theorem compressAutomatonPriorities_numStates (A : ParityAutomaton) :
    (compressAutomatonPriorities A).numStates = A.numStates := by
  unfold compressAutomatonPriorities; split_ifs <;> rfl

/-- `compressAutomatonPriorities` preserves `alphabetSize`. -/
theorem compressAutomatonPriorities_alphabetSize (A : ParityAutomaton) :
    (compressAutomatonPriorities A).alphabetSize = A.alphabetSize := by
  unfold compressAutomatonPriorities; split_ifs <;> rfl

/-- `compressAutomatonPriorities` bounds `maxPrio` by `min A.maxPrio (2 * A.trans.length)`. -/
theorem compressAutomatonPriorities_maxPrio_le (A : ParityAutomaton) :
    (compressAutomatonPriorities A).maxPrio ≤ min A.maxPrio (2 * A.trans.length) := by
  unfold compressAutomatonPriorities
  by_cases h : 2 * A.trans.length < A.maxPrio
  · simp only [h, decide_true, ↓reduceIte]; exact le_min (by omega) le_rfl
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; exact le_min le_rfl (by omega)

private theorem ptb_mem_eraseDupsBy_iff {α : Type*} [DecidableEq α] (l : List α) (x : α) :
    x ∈ l.eraseDupsBy (fun a b ↦ decide (a = b)) ↔ x ∈ l := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [List.eraseDupsBy_cons, List.mem_cons]
      have hlen : (as.filter fun b ↦ decide (decide (b = a) = false)).length < n := by
        have := List.length_filter_le (fun b ↦ decide (decide (b = a) = false)) as
        simp only [List.length_cons] at hn; omega
      have hih := ih _ hlen (as.filter fun b ↦ decide (decide (b = a) = false)) rfl
      rw [hih, List.mem_filter]
      by_cases hxa : x = a
      · subst hxa; simp
      · simp [hxa]

private theorem ptb_eraseDupsBy_length_le {α : Type*} (r : α → α → Bool) (l : List α) :
    (l.eraseDupsBy r).length ≤ l.length := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | ind n ih =>
    cases l with
    | nil => simp
    | cons a as =>
      simp only [List.eraseDupsBy_cons, List.length_cons] at hn ⊢
      have hfl := List.length_filter_le (fun b ↦ decide (r b a = false)) as
      have hih := ih _ (by omega) (as.filter fun b ↦ decide (r b a = false)) rfl
      omega

private theorem ptb_filter_len_le {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact le_rfl
  | cons c cs ih =>
    simp only [List.filter_cons]
    have h1 := ih fun x hx ↦ himp x (List.mem_cons_of_mem _ hx)
    by_cases hpc : p c = true
    · have hqc := himp c List.mem_cons_self hpc
      simp only [hpc, hqc, ↓reduceIte, List.length_cons]; exact Nat.succ_le_succ h1
    · have hpcf : p c = false := Bool.eq_false_iff.mpr hpc
      simp only [hpcf, Bool.false_eq_true, ↓reduceIte]
      by_cases hqc : q c = true
      · simp only [hqc, ↓reduceIte, List.length_cons]; omega
      · have hqcf : q c = false := Bool.eq_false_iff.mpr hqc
        simp only [hqcf, Bool.false_eq_true, ↓reduceIte]; exact h1

private theorem ptb_filter_len_lt {α : Type*} (l : List α) (p q : α → Bool)
    (himp : ∀ x ∈ l, p x = true → q x = true) {a : α} (ha : a ∈ l)
    (hp : p a = false) (hq : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => simp at ha
  | cons b bs ih =>
    have himp' : ∀ x ∈ bs, p x = true → q x = true := fun x hx ↦ himp x (List.mem_cons_of_mem _ hx)
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | ha'
    · simp only [hp, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      exact Nat.lt_succ_of_le (ptb_filter_len_le bs p q himp')
    · by_cases hpb : p b = true
      · have hqb := himp b List.mem_cons_self hpb
        simp only [hpb, hqb, ↓reduceIte, List.length_cons]
        exact Nat.succ_lt_succ (ih himp' ha')
      · have hpbf : p b = false := Bool.eq_false_iff.mpr hpb
        simp only [hpbf, Bool.false_eq_true, ↓reduceIte]
        by_cases hqb : q b = true
        · simp only [hqb, ↓reduceIte, List.length_cons]; exact Nat.lt_succ_of_lt (ih himp' ha')
        · have hqbf : q b = false := Bool.eq_false_iff.mpr hqb
          simp only [hqbf, Bool.false_eq_true, ↓reduceIte]; exact ih himp' ha'

/-- `compressAutomatonPriorities` preserves `WellFormed`, exact `language`, and
`IsHistoryDeterministic`. -/
theorem compressAutomatonPriorities_spec {A : ParityAutomaton} (hA : A.WellFormed) :
    (compressAutomatonPriorities A).WellFormed ∧
      (∀ w : ωSequence (Fin A.alphabetSize),
        (⟨fun n ↦ (w n).cast (compressAutomatonPriorities_alphabetSize A).symm⟩ :
          ωSequence (Fin (compressAutomatonPriorities A).alphabetSize)) ∈
            (compressAutomatonPriorities A).language ↔ w ∈ A.language) ∧
      (IsHistoryDeterministic (compressAutomatonPriorities A) ↔ IsHistoryDeterministic A) := by
  by_cases hgt : decide (2 * A.trans.length < A.maxPrio) = true
  · set ps := (A.trans.map Transition.prio).eraseDupsBy fun a b ↦ decide (a = b)
    let c : ℕ → ℕ := fun p ↦ 2 * (ps.filter fun q ↦ decide (q < p)).length + (p &&& 1)
    let A' : ParityAutomaton :=
      { numStates := A.numStates
        alphabetSize := A.alphabetSize
        init := A.init
        trans := A.trans.map fun t ↦ { src := t.src, sym := t.sym, dst := t.dst, prio := c t.prio }
        minPrio := 0
        maxPrio := 2 * A.trans.length }
    have hcomp : compressAutomatonPriorities A = A' := by
      unfold compressAutomatonPriorities; simp [hgt, A', c, ps]
    have hps_mem : ∀ t ∈ A.trans, t.prio ∈ ps := fun t ht ↦
      (ptb_mem_eraseDupsBy_iff _ _).mpr (List.mem_map.mpr ⟨t, ht, rfl⟩)
    have hps_len : ps.length ≤ A.trans.length := by
      have := ptb_eraseDupsBy_length_le (fun a b : ℕ ↦ decide (a = b)) (A.trans.map Transition.prio)
      simpa using this
    have hc_lt_len : ∀ {p}, p ∈ ps → (ps.filter fun q ↦ decide (q < p)).length < ps.length := by
      intro p hp
      have h1 := ptb_filter_len_lt ps (fun q ↦ decide (q < p)) (fun _ ↦ true)
        (fun _ _ _ ↦ rfl) hp (by simp) rfl
      simpa using h1
    have hc_even : ∀ p, Even (c p) ↔ Even p := fun p ↦ by
      simp only [c, Nat.and_one_is_mod, Nat.even_iff]; omega
    have hc_lt : ∀ {a b}, a ∈ ps → b ∈ ps → a < b → c a < c b := fun {a b} ha hb hab ↦ by
      have hlt := ptb_filter_len_lt ps (fun q ↦ decide (q < a)) (fun q ↦ decide (q < b))
        (fun q _ hq ↦ by simp only [decide_eq_true_eq] at hq ⊢; omega) ha (by simp) (by simp [hab])
      simp only [c, Nat.and_one_is_mod]; omega
    have hc_le_iff : ∀ {a b}, a ∈ ps → b ∈ ps → (c a ≤ c b ↔ a ≤ b) := fun ha hb ↦ by
      constructor
      · intro h; by_contra hlt; have := hc_lt hb ha (by omega); omega
      · intro h
        rcases eq_or_lt_of_le h with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hc_lt ha hb hlt)
    have hc_eq_iff : ∀ {a b}, a ∈ ps → b ∈ ps → (c a = c b ↔ a = b) := fun ha hb ↦
      ⟨fun h ↦ le_antisymm ((hc_le_iff ha hb).mp h.le) ((hc_le_iff hb ha).mp h.ge),
       fun h ↦ h ▸ rfl⟩
    have hwf' : A'.WellFormed := by
      refine ⟨hA.1, hA.2.1, hA.2.2.1, Nat.zero_le _, ?_, ?_⟩
      · intro t' ht'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
        have hw := hA.2.2.2.2.1 t ht
        refine ⟨hw.1, hw.2.1, hw.2.2.1, Nat.zero_le _, ?_⟩
        have hfl := hc_lt_len (hps_mem t ht)
        simp only [A', c, Nat.and_one_is_mod]; omega
      · have hmap : (A'.trans.map fun t ↦ (t.src, t.sym, t.dst)) =
            A.trans.map fun t ↦ (t.src, t.sym, t.dst) := by
          simp only [A', List.map_map]; rfl
        rw [hmap]; exact hA.2.2.2.2.2
    have hlen : A'.trans.length = A.trans.length := List.length_map _
    let castFin : Fin A'.trans.length ≃ Fin A.trans.length := finCongr hlen
    have hpar_seq : ∀ r : ℕ → Fin A'.trans.length,
        SatisfiesParity (fun n ↦ (A'.trans[r n]).prio) ↔
          SatisfiesParity (fun n ↦ (A.trans[castFin (r n)]).prio) := by
      intro r
      have hprio : ∀ n, (A'.trans[r n]).prio = c (A.trans[castFin (r n)]).prio := fun n ↦ by
        simp [A', castFin]
      have hmem : ∀ n, (A.trans[castFin (r n)]).prio ∈ ps := fun n ↦
        hps_mem _ (List.getElem_mem _)
      simp only [hprio]
      constructor
      · rintro ⟨M, hMe, hMf, hMb⟩
        obtain ⟨n0, hn0⟩ := hMf.exists
        have hMeq : M = c (A.trans[castFin (r n0)]).prio := hn0.symm
        rw [hMeq] at hMe hMf hMb
        exact ⟨_, (hc_even _).mp hMe,
          hMf.mono fun n hn ↦ (hc_eq_iff (hmem n) (hmem n0)).mp hn,
          hMb.mono fun n hn ↦ (hc_le_iff (hmem n) (hmem n0)).mp hn⟩
      · rintro ⟨m, hme, hmf, hmb⟩
        obtain ⟨n0, hn0⟩ := hmf.exists
        have hmps : m ∈ ps := hn0 ▸ hmem n0
        exact ⟨c m, (hc_even m).mpr hme,
          hmf.mono fun n hn ↦ (hc_eq_iff (hmem n) hmps).mpr hn,
          hmb.mono fun n hn ↦ (hc_le_iff (hmem n) hmps).mpr hn⟩
    have hlang : ∀ w : ωSequence (Fin A.alphabetSize), w ∈ A'.language ↔ w ∈ A.language := by
      intro w
      constructor
      · rintro ⟨r, hr, hpar⟩
        refine ⟨fun n ↦ castFin (r n), ⟨?_, ?_, ?_⟩, (hpar_seq r).mp hpar⟩
        · simpa [A', castFin] using hr.1
        · intro n; simpa [A', castFin] using hr.2.1 n
        · intro n; simpa [A', castFin] using hr.2.2 n
      · rintro ⟨r, hr, hpar⟩
        refine ⟨fun n ↦ castFin.symm (r n), ⟨?_, ?_, ?_⟩, ?_⟩
        · simpa [A', castFin] using hr.1
        · intro n; simpa [A', castFin] using hr.2.1 n
        · intro n; simpa [A', castFin] using hr.2.2 n
        · exact (hpar_seq (fun n ↦ castFin.symm (r n))).mpr (by simpa using hpar)
    -- Step bijection `A'.Step ≃ A.Step` preserving `ValidFrom`, `dst`, and `SatisfiesParity`!
    let castStep : A'.Step ≃ A.Step :=
      { toFun := fun s ↦ match s with | .sink => .sink | .trans i => .trans (castFin i)
        invFun := fun s ↦ match s with | .sink => .sink | .trans i => .trans (castFin.symm i)
        left_inv := fun s ↦ by cases s <;> simp
        right_inv := fun s ↦ by cases s <;> simp }
    have hdst_cast : ∀ s : A'.Step, (castStep s).dst = s.dst := fun s ↦ by
      cases s with | sink => rfl | trans i => simp [castStep, A', castFin]
    have hval_cast : ∀ q a (s : A'.Step), (castStep s).ValidFrom q a ↔ s.ValidFrom q a :=
      fun q a s ↦ by
        cases s with
        | sink =>
          cases q with
          | none => simp [castStep]
          | some x =>
            simp only [castStep, ParityAutomaton.Step.validFrom_some_sink_iff, A', List.mem_map]
            constructor
            · rintro h _ ⟨t, ht, rfl⟩; exact h t ht
            · intro h t ht
              exact h { src := t.src, sym := t.sym, dst := t.dst, prio := c t.prio } ⟨t, ht, rfl⟩
        | trans i =>
          simp [castStep, ParityAutomaton.Step.validFrom_trans_iff, A', castFin]
    have hsteps_cast : ∀ l : List A'.Step, A.stepsState (l.map castStep) = A'.stepsState l := by
      intro l; cases l using List.reverseRecOn with
      | nil => rfl
      | append_singleton xs x =>
        simp [List.map_append, hdst_cast]
    have hpar_step : ∀ {w ρ}, A'.IsStepRun w ρ →
        (SatisfiesParity (fun n ↦ (ρ n).prio) ↔
          SatisfiesParity (fun n ↦ (castStep (ρ n)).prio)) := by
      intro w ρ hrun
      have hrunA : A.IsStepRun w (fun n ↦ castStep (ρ n)) :=
        ⟨(hval_cast _ _ _).mpr hrun.1,
          fun n ↦ by rw [hdst_cast]; exact (hval_cast _ _ _).mpr (hrun.2 n)⟩
      constructor
      · intro hp
        have hnosink : ∀ n, ρ n ≠ .sink := by
          intro k hk
          have hall : ∀ d, ρ (k + d) = .sink := by
            intro d; induction d with
            | zero => simpa using hk
            | succ d ih =>
              have hv := hrun.2 (k + d); rw [ih, ParityAutomaton.Step.dst_sink] at hv
              cases h : ρ (k + d + 1) with
              | sink => rfl
              | trans i => rw [h] at hv; simp at hv
          have hev : ∀ᶠ n in atTop, (ρ n).prio = 1 :=
            eventually_atTop.mpr ⟨k, fun n hn ↦ by
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hall d]; rfl⟩
          obtain ⟨m, hme, hmf, hmb⟩ := hp
          have := eq_of_max_infOcc hmf hmb hev.frequently (hev.mono fun _ h ↦ le_of_eq h)
          rw [this] at hme; exact Nat.not_even_one hme
        classical
        have hex : ∀ n, ∃ i : Fin A'.trans.length, ρ n = .trans i := fun n ↦ by
          cases h : ρ n with | sink => exact absurd h (hnosink n) | trans i => exact ⟨i, rfl⟩
        obtain ⟨r, hr⟩ := Classical.axiomOfChoice hex
        have h1 : SatisfiesParity fun n ↦ (A'.trans[r n]).prio := by
          convert hp using 1; ext n; rw [hr n]; rfl
        have h2 := (hpar_seq r).mp h1
        convert h2 using 1; ext n; rw [hr n]; rfl
      · intro hp
        have hnosink : ∀ n, castStep (ρ n) ≠ .sink := by
          intro k hk
          have hall : ∀ d, castStep (ρ (k + d)) = .sink := by
            intro d; induction d with
            | zero => simpa using hk
            | succ d ih =>
              have hv := hrunA.2 (k + d); dsimp only at hv
              rw [ih, ParityAutomaton.Step.dst_sink] at hv
              cases h : castStep (ρ (k + d + 1)) with
              | sink => rfl
              | trans i => rw [h] at hv; simp at hv
          have hev : ∀ᶠ n in atTop, (castStep (ρ n)).prio = 1 :=
            eventually_atTop.mpr ⟨k, fun n hn ↦ by
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn; rw [hall d]; rfl⟩
          obtain ⟨m, hme, hmf, hmb⟩ := hp
          have := eq_of_max_infOcc hmf hmb hev.frequently (hev.mono fun _ h ↦ le_of_eq h)
          rw [this] at hme; exact Nat.not_even_one hme
        classical
        have hex : ∀ n, ∃ i : Fin A'.trans.length, ρ n = .trans i := fun n ↦ by
          cases h : ρ n with
          | sink => exfalso; exact hnosink n (by rw [h]; rfl)
          | trans i => exact ⟨i, rfl⟩
        obtain ⟨r, hr⟩ := Classical.axiomOfChoice hex
        have h1 : SatisfiesParity fun n ↦ (A.trans[castFin (r n)]).prio := by
          convert hp using 1; ext n; rw [hr n]; rfl
        have h2 := (hpar_seq r).mpr h1
        convert h2 using 1; ext n; rw [hr n]; rfl
    have hhd : IsHistoryDeterministic A' ↔ IsHistoryDeterministic A := by
      constructor
      · rintro ⟨σ', hσ'v, hσ'w⟩
        let σ : LetterStrategy A := fun hist a ↦
          castStep (σ' (hist.map fun p ↦ (p.1, castStep.symm p.2)) a)
        refine ⟨σ, ?_, ?_⟩
        · intro hist a
          rw [hval_cast]
          have hm : ((hist.map fun p ↦ (p.1, castStep.symm p.2)).map Prod.snd) =
              (hist.map Prod.snd).map castStep.symm := by rw [List.map_map, List.map_map]; rfl
          have hst : A'.stepsState ((hist.map Prod.snd).map castStep.symm) =
              A.stepsState (hist.map Prod.snd) := by
            rw [← hsteps_cast]; congr 1; simp [List.map_map, Function.comp_def]
          have hv := hσ'v (hist.map fun p ↦ (p.1, castStep.symm p.2)) a
          rwa [hm, hst] at hv
        · intro w ρ hrun hfol hw
          let ρ' : ℕ → A'.Step := fun n ↦ castStep.symm (ρ n)
          have hrun' : A'.IsStepRun w ρ' := by
            refine ⟨(hval_cast _ _ _).mp (by simpa [ρ'] using hrun.1), fun n ↦ ?_⟩
            have h1 := hrun.2 n
            rw [← hdst_cast (ρ' n)]; exact (hval_cast _ _ _).mp (by simpa [ρ'] using h1)
          have hfol' : FollowsLetterStrategy A' σ' w ρ' := fun n ↦ by
            have hf := hfol n; dsimp only [σ] at hf
            apply castStep.injective
            simpa only [ρ', Equiv.apply_symm_apply, List.map_ofFn, Function.comp_def] using hf
          have hp' := hσ'w w ρ' hrun' hfol' ((hlang w).mpr hw)
          have hp := (hpar_step hrun').mp hp'
          simpa [ρ'] using hp
      · rintro ⟨σ, hσv, hσw⟩
        let σ' : LetterStrategy A' := fun hist a ↦
          castStep.symm (σ (hist.map fun p ↦ (p.1, castStep p.2)) a)
        refine ⟨σ', ?_, ?_⟩
        · intro hist a
          rw [← hval_cast]; simp only [σ', Equiv.apply_symm_apply]
          have hm : ((hist.map fun p ↦ (p.1, castStep p.2)).map Prod.snd) =
              (hist.map Prod.snd).map castStep := by rw [List.map_map, List.map_map]; rfl
          have hv := hσv (hist.map fun p ↦ (p.1, castStep p.2)) a
          rwa [hm, hsteps_cast] at hv
        · intro w ρ' hrun' hfol' hw'
          let ρ : ℕ → A.Step := fun n ↦ castStep (ρ' n)
          have hrun : A.IsStepRun w ρ :=
            ⟨(hval_cast _ _ _).mpr hrun'.1, fun n ↦ by
              rw [hdst_cast]; exact (hval_cast _ _ _).mpr (hrun'.2 n)⟩
          have hfol : FollowsLetterStrategy A σ w ρ := fun n ↦ by
            have hf := hfol' n; dsimp only [σ'] at hf
            have := congrArg castStep hf
            simpa only [ρ, Equiv.apply_symm_apply, List.map_ofFn, Function.comp_def] using this
          exact (hpar_step hrun').mpr (hσw w ρ hrun hfol ((hlang w).mp hw'))
    refine ⟨hcomp.symm ▸ hwf', fun w ↦ ?_, hcomp.symm ▸ hhd⟩
    have hmem : ∀ (B : ParityAutomaton) (h : B = A') (hα : B.alphabetSize = A.alphabetSize),
        (⟨fun n ↦ (w n).cast hα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈ B.language ↔
          w ∈ A.language := by rintro _ rfl _; exact hlang w
    exact hmem _ hcomp (compressAutomatonPriorities_alphabetSize A)
  · have hcomp : compressAutomatonPriorities A = A := by
      unfold compressAutomatonPriorities; simp [hgt]
    refine ⟨hcomp.symm ▸ hA, fun w ↦ ?_, hcomp.symm ▸ Iff.rfl⟩
    have hmem : ∀ (B : ParityAutomaton) (h : B = A) (hα : B.alphabetSize = A.alphabetSize),
        (⟨fun n ↦ (w n).cast hα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈ B.language ↔
          w ∈ A.language := by rintro _ rfl _; rfl
    exact hmem _ hcomp (compressAutomatonPriorities_alphabetSize A)

/-- `compressAutomatonPriorities` is computable in polynomial time. -/
theorem computableInPolyTime_compressAutomatonPriorities :
    ComputableInPolyTime compressAutomatonPriorities encParityAutomaton encParityAutomaton := by
  have hps : ComputableInPolyTime
      (fun A : ParityAutomaton ↦
        (A.trans.map Transition.prio).eraseDupsBy fun a b ↦ decide (a = b))
      encParityAutomaton (encList encNat) := by
    have hmap : ComputableInPolyTime (fun A : ParityAutomaton ↦ A.trans.map Transition.prio)
        encParityAutomaton (encList encNat) :=
      ComputableInPolyTime.mapWithInput
        (computableInPolyTime_parityAutomaton_trans ComputableInPolyTime.id')
        (computableInPolyTime_transition_prio
          (ComputableInPolyTime.snd encParityAutomaton encTransition))
    exact ComputableInPolyTime.eraseDupsByWithInput hmap
      (ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.fst (encPair encParityAutomaton encNat) encNat).snd')
        (ComputableInPolyTime.snd (encPair encParityAutomaton encNat) encNat))
  have h2m_u : ComputableInPolyTime (fun A : ParityAutomaton ↦ 2 * A.trans.length)
      encParityAutomaton encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encTransition).comp
        (computableInPolyTime_parityAutomaton_trans ComputableInPolyTime.id'))
  have h2m_b : ComputableInPolyTime (fun A : ParityAutomaton ↦ 2 * A.trans.length)
      encParityAutomaton encNat := ComputableInPolyTime.unary_to_binary.comp h2m_u
  have hcond : ComputableInPolyTime
      (fun A : ParityAutomaton ↦ decide (2 * A.trans.length < A.maxPrio))
      encParityAutomaton encBool :=
    ComputableInPolyTime.binary_lt' h2m_b
      (computableInPolyTime_parityAutomaton_maxPrio ComputableInPolyTime.id')
  have hprios : ComputableInPolyTime
      (fun p : (ParityAutomaton × List ℕ) × Transition ↦
        2 * (p.1.2.filter fun q ↦ decide (q < p.2.prio)).length + (p.2.prio &&& 1))
      (encPair (encPair encParityAutomaton (encList encNat)) encTransition) encNat := by
    let encIn := encPair (encPair encParityAutomaton (encList encNat)) encTransition
    have hp1 := ComputableInPolyTime.fst (encPair encParityAutomaton (encList encNat)) encTransition
    have ht := ComputableInPolyTime.snd (encPair encParityAutomaton (encList encNat)) encTransition
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (p : (ParityAutomaton × List ℕ) × Transition) (q : ℕ) ↦ decide (q < p.2.prio))
      hp1.snd'
      (ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.snd encIn encNat)
        (computableInPolyTime_transition_prio ((ComputableInPolyTime.fst encIn encNat).snd')))
    have h2cnt := ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        ((ComputableInPolyTime.length_list encNat).comp hfilt))
    have hmod := ComputableInPolyTime.binary_and' (computableInPolyTime_transition_prio ht)
      (ComputableInPolyTime.const 1)
    exact ComputableInPolyTime.binary_add' h2cnt hmod
  have htrans : ComputableInPolyTime
      (fun p : ParityAutomaton × List ℕ ↦
        p.1.trans.map fun t ↦
          { src := t.src, sym := t.sym, dst := t.dst,
            prio := 2 * (p.2.filter fun q ↦ decide (q < t.prio)).length + (t.prio &&& 1) })
      (encPair encParityAutomaton (encList encNat)) (encList encTransition) :=
    ComputableInPolyTime.mapWithInput
      (computableInPolyTime_parityAutomaton_trans
        (ComputableInPolyTime.fst encParityAutomaton (encList encNat)))
      (computableInPolyTime_transition_mk
        (computableInPolyTime_transition_src
          (ComputableInPolyTime.snd (encPair encParityAutomaton (encList encNat)) encTransition))
        (computableInPolyTime_transition_sym
          (ComputableInPolyTime.snd (encPair encParityAutomaton (encList encNat)) encTransition))
        (computableInPolyTime_transition_dst
          (ComputableInPolyTime.snd (encPair encParityAutomaton (encList encNat)) encTransition))
        hprios)
  have hcomp : ComputableInPolyTime
      (fun A : ParityAutomaton ↦
        let ps := (A.trans.map Transition.prio).eraseDupsBy fun a b ↦ decide (a = b)
        { numStates := A.numStates
          alphabetSize := A.alphabetSize
          init := A.init
          trans := A.trans.map fun t ↦
            { src := t.src, sym := t.sym, dst := t.dst,
              prio := 2 * (ps.filter fun q ↦ decide (q < t.prio)).length + (t.prio &&& 1) }
          minPrio := 0
          maxPrio := 2 * A.trans.length })
      encParityAutomaton encParityAutomaton :=
    computableInPolyTime_parityAutomaton_mk
      (computableInPolyTime_parityAutomaton_numStates ComputableInPolyTime.id')
      (computableInPolyTime_parityAutomaton_alphabetSize ComputableInPolyTime.id')
      (computableInPolyTime_parityAutomaton_init ComputableInPolyTime.id')
      (htrans.comp (ComputableInPolyTime.id'.prod hps))
      (ComputableInPolyTime.const 0) h2m_b
  exact ComputableInPolyTime.ite' hcond hcomp ComputableInPolyTime.id'

/-- The compressed priority bound `(compressAutomatonPriorities A).maxPrio` is computable in
**unary** in polynomial time (since it is bounded by `2 * A.trans.length`). -/
theorem computableInPolyTime_compressAutomatonPriorities_maxPrio_unary :
    ComputableInPolyTime (fun A : ParityAutomaton ↦ (compressAutomatonPriorities A).maxPrio)
      encParityAutomaton encUnary := by
  have h2m_u : ComputableInPolyTime (fun A : ParityAutomaton ↦ 2 * A.trans.length)
      encParityAutomaton encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encTransition).comp
        (computableInPolyTime_parityAutomaton_trans ComputableInPolyTime.id'))
  have hfilt : ComputableInPolyTime
      (fun A : ParityAutomaton ↦
        ((List.range (2 * A.trans.length)).filter fun k ↦ decide (k < A.maxPrio)).length)
      encParityAutomaton encUnary :=
    (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp h2m_u)
        (ComputableInPolyTime.binary_lt'
          (ComputableInPolyTime.unary_to_binary.comp
            (ComputableInPolyTime.snd encParityAutomaton encUnary))
          (computableInPolyTime_parityAutomaton_maxPrio
            (ComputableInPolyTime.fst encParityAutomaton encUnary))))
  have hcond : ComputableInPolyTime
      (fun A : ParityAutomaton ↦ decide (2 * A.trans.length < A.maxPrio))
      encParityAutomaton encBool :=
    ComputableInPolyTime.binary_lt' (ComputableInPolyTime.unary_to_binary.comp h2m_u)
      (computableInPolyTime_parityAutomaton_maxPrio ComputableInPolyTime.id')
  have hite := ComputableInPolyTime.ite' hcond h2m_u hfilt
  convert hite using 1
  funext A
  unfold compressAutomatonPriorities
  by_cases h : 2 * A.trans.length < A.maxPrio
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hle : A.maxPrio ≤ 2 * A.trans.length := by omega
    have hsub : (List.range (2 * A.trans.length)).filter (fun k ↦ decide (k < A.maxPrio)) =
        List.range A.maxPrio := by
      have hgen : ∀ n m : ℕ, m ≤ n →
          (List.range n).filter (fun k ↦ decide (k < m)) = List.range m := by
        intro n m hmn
        induction n with
        | zero =>
          have hm0 : m = 0 := by omega
          subst hm0; rfl
        | succ n ih =>
          rw [List.range_succ, List.filter_append, List.filter_cons, List.filter_nil]
          by_cases hm : m = n + 1
          · subst hm
            have hall : (List.range n).filter (fun k ↦ decide (k < n + 1)) = List.range n := by
              rw [List.filter_eq_self]; intro k hk; simp only [List.mem_range] at hk
              simp only [decide_eq_true_eq]; omega
            rw [hall]; simp [List.range_succ]
          · have hlt : ¬ (n < m) := by omega
            simp [hlt, ih (by omega)]
      exact hgen _ _ hle
    rw [hsub, List.length_range]

/-! ### Wait-and-Guess Parity-to-Büchi Conversion (§5, `main.tex:517`) -/

/-- Wait-and-guess parity-to-Büchi conversion (`[Cho74, SN99]`, §5): converts a parity automaton `A`
into a language-equivalent nondeterministic Büchi automaton (`minPrio = 1, maxPrio = 2`) with
`A.numStates * (A.maxPrio / 2 + 2)` states (`layer 0` = waiting copy, `layer k + 1` = committed
copy guessing max even priority `2 * k`). -/
@[expose] def parityToBuchi (A : ParityAutomaton) : ParityAutomaton :=
  let K := A.maxPrio / 2 + 1
  let L := K + 1
  let waitTrans := A.trans.map fun t ↦
    { src := t.src * L, sym := t.sym, dst := t.dst * L, prio := 1 : Transition }
  let jumpTrans := (List.range K).flatMap fun k ↦
    (A.trans.filter fun t ↦ decide (t.prio ≤ 2 * k)).map fun t ↦
      { src := t.src * L, sym := t.sym, dst := t.dst * L + (k + 1),
        prio := if decide (t.prio = 2 * k) then 2 else 1 : Transition }
  let commitTrans := (List.range K).flatMap fun k ↦
    (A.trans.filter fun t ↦ decide (t.prio ≤ 2 * k)).map fun t ↦
      { src := t.src * L + (k + 1), sym := t.sym, dst := t.dst * L + (k + 1),
        prio := if decide (t.prio = 2 * k) then 2 else 1 : Transition }
  { numStates := A.numStates * L
    alphabetSize := A.alphabetSize
    init := A.init * L
    trans := waitTrans ++ jumpTrans ++ commitTrans
    minPrio := 1
    maxPrio := 2 }

/-- State count of `parityToBuchi A` is `A.numStates * (A.maxPrio / 2 + 2)`. -/
theorem parityToBuchi_numStates (A : ParityAutomaton) :
    (parityToBuchi A).numStates = A.numStates * (A.maxPrio / 2 + 2) := rfl

/-- `parityToBuchi` preserves `alphabetSize`. -/
theorem parityToBuchi_alphabetSize (A : ParityAutomaton) :
    (parityToBuchi A).alphabetSize = A.alphabetSize := rfl

private theorem parityToBuchi_mem_trans_iff (A : ParityAutomaton) (t' : Transition) :
    let K := A.maxPrio / 2 + 1
    let L := K + 1
    t' ∈ (parityToBuchi A).trans ↔
      (∃ t ∈ A.trans, t' = { src := t.src * L, sym := t.sym, dst := t.dst * L, prio := 1 }) ∨
      (∃ k < K, ∃ t ∈ A.trans, t.prio ≤ 2 * k ∧
        t' = { src := t.src * L, sym := t.sym, dst := t.dst * L + (k + 1),
               prio := if decide (t.prio = 2 * k) then 2 else 1 }) ∨
      (∃ k < K, ∃ t ∈ A.trans, t.prio ≤ 2 * k ∧
        t' = { src := t.src * L + (k + 1), sym := t.sym, dst := t.dst * L + (k + 1),
               prio := if decide (t.prio = 2 * k) then 2 else 1 }) := by
  intro K L
  unfold parityToBuchi
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter,
    decide_eq_true_eq, or_assoc]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨k, hk, t, ⟨ht, hle⟩, rfl⟩ | ⟨k, hk, t, ⟨ht, hle⟩, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨k, hk, t, ht, hle, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk, t, ht, hle, rfl⟩)
  · rintro (⟨t, ht, rfl⟩ | ⟨k, hk, t, ht, hle, rfl⟩ | ⟨k, hk, t, ht, hle, rfl⟩)
    · exact Or.inl ⟨t, ht, rfl⟩
    · exact Or.inr (Or.inl ⟨k, hk, t, ⟨ht, hle⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk, t, ⟨ht, hle⟩, rfl⟩)

/-- Every transition of `parityToBuchi A` has priority `1` or `2`. -/
theorem parityToBuchi_prio_mem (A : ParityAutomaton) (t' : Transition)
    (ht' : t' ∈ (parityToBuchi A).trans) : t'.prio = 1 ∨ t'.prio = 2 := by
  rcases (parityToBuchi_mem_trans_iff A t').mp ht' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, rfl⟩
  · exact Or.inl rfl
  · dsimp only; split_ifs <;> simp
  · dsimp only; split_ifs <;> simp

/-- `parityToBuchi A` is well-formed whenever `A` is well-formed. -/
theorem parityToBuchi_wellFormed {A : ParityAutomaton} (hA : A.WellFormed) :
    (parityToBuchi A).WellFormed := by
  set K := A.maxPrio / 2 + 1
  set L := K + 1
  have hLpos : 0 < L := by omega
  have hmul_lt : ∀ {q r : ℕ}, q < A.numStates → r < L → q * L + r < A.numStates * L :=
    fun {q _} hq hr ↦ by
      have : (q + 1) * L ≤ A.numStates * L := Nat.mul_le_mul_right L hq
      nlinarith
  have hdiv_inj : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < L → r₂ < L → q₁ * L + r₁ = q₂ * L + r₂ →
      q₁ = q₂ ∧ r₁ = r₂ := fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
    have hq : q₁ = q₂ := by
      have d1 : (q₁ * L + r₁) / L = q₁ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hr₁, Nat.zero_add]
      have d2 : (q₂ * L + r₂) / L = q₂ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hr₂, Nat.zero_add]
      rw [← d1, heq, d2]
    exact ⟨hq, by subst hq; omega⟩
  refine ⟨Nat.mul_pos hA.1 hLpos, hA.2.1, ?_, by change 1 ≤ 2; decide, ?_, ?_⟩
  · change A.init * L < A.numStates * L
    simpa using hmul_lt hA.2.2.1 hLpos
  · intro t' ht'
    rcases (parityToBuchi_mem_trans_iff A t').mp ht' with ⟨t, ht, rfl⟩ |
      ⟨k, hk, t, ht, _, rfl⟩ | ⟨k, hk, t, ht, _, rfl⟩
    · have hw := hA.2.2.2.2.1 t ht
      refine ⟨?_, hw.2.1, ?_, by change 1 ≤ 1; decide, by change 1 ≤ 2; decide⟩
      · change t.src * L < A.numStates * L; simpa using hmul_lt hw.1 hLpos
      · change t.dst * L < A.numStates * L; simpa using hmul_lt hw.2.2.1 hLpos
    · have hw := hA.2.2.2.2.1 t ht
      refine ⟨?_, hw.2.1, hmul_lt hw.2.2.1 (by omega), ?_, ?_⟩
      · change t.src * L < A.numStates * L; simpa using hmul_lt hw.1 hLpos
      · change 1 ≤ if decide (t.prio = 2 * k) then 2 else 1; split_ifs <;> decide
      · change (if decide (t.prio = 2 * k) then 2 else 1) ≤ 2; split_ifs <;> decide
    · have hw := hA.2.2.2.2.1 t ht
      refine ⟨hmul_lt hw.1 (by omega), hw.2.1, hmul_lt hw.2.2.1 (by omega), ?_, ?_⟩
      · change 1 ≤ if decide (t.prio = 2 * k) then 2 else 1; split_ifs <;> decide
      · change (if decide (t.prio = 2 * k) then 2 else 1) ≤ 2; split_ifs <;> decide
  · -- Prove `Nodup` on `(src, sym, dst)` across the 3 blocks (`wait`, `jump`, `commit`).
    have hnodA : (A.trans.map fun t ↦ (t.src, t.sym, t.dst)).Nodup := hA.2.2.2.2.2
    have hblock_nod : ∀ (r₁ r₂ : ℕ), r₁ < L → r₂ < L →
        ∀ (p : Transition → Bool) (pr : Transition → ℕ),
        (((A.trans.filter p).map fun t ↦
          { src := t.src * L + r₁, sym := t.sym,
            dst := t.dst * L + r₂, prio := pr t : Transition }).map
          fun t ↦ (t.src, t.sym, t.dst)).Nodup := by
      intro r₁ r₂ hr₁ hr₂ p pr
      rw [List.map_map]
      have hfn : ((fun t : Transition ↦ (t.src, t.sym, t.dst)) ∘ fun t : Transition ↦
          { src := t.src * L + r₁, sym := t.sym, dst := t.dst * L + r₂, prio := pr t }) =
          (fun x : ℕ × ℕ × ℕ ↦ (x.1 * L + r₁, x.2.1, x.2.2 * L + r₂)) ∘
            (fun t : Transition ↦ (t.src, t.sym, t.dst)) := rfl
      rw [hfn, ← List.map_map]
      refine (hnodA.sublist (List.Sublist.map _ List.filter_sublist)).map ?_
      rintro ⟨s1, a1, d1⟩ ⟨s2, a2, d2⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hdiv_inj hr₁ hr₁ h.1).1 (Prod.ext h.2.1 (hdiv_inj hr₂ hr₂ h.2.2).1)
    unfold parityToBuchi
    simp only [List.map_append]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have h := hblock_nod 0 0 hLpos hLpos (fun _ ↦ true) (fun _ ↦ 1)
      simpa using h
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k hk ↦ ?_, (List.nodup_range (n := K)).imp_of_mem ?_⟩
      · simp only [List.mem_range] at hk
        have h := hblock_nod 0 (k + 1) hLpos (by omega) (fun t ↦ decide (t.prio ≤ 2 * k))
          (fun t ↦ if decide (t.prio = 2 * k) then 2 else 1)
        simpa using h
      · intro k₁ k₂ hk₁ hk₂ hne x hx₁ hx₂
        simp only [List.mem_range] at hk₁ hk₂
        simp only [List.mem_map, List.mem_filter] at hx₁ hx₂
        obtain ⟨_, ⟨t₁, _, rfl⟩, rfl⟩ := hx₁
        obtain ⟨_, ⟨t₂, _, rfl⟩, heq⟩ := hx₂
        simp only [Prod.mk.injEq] at heq
        have := (hdiv_inj (by omega : k₂ + 1 < L) (by omega : k₁ + 1 < L) heq.2.2).2
        omega
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_map, List.mem_flatMap, List.mem_range, List.mem_filter] at hx hy
      obtain ⟨_, ⟨t₁, _, rfl⟩, rfl⟩ := hx
      obtain ⟨_, ⟨k, hk, t₂, _, rfl⟩, heq⟩ := hy
      simp only [Prod.mk.injEq] at heq
      have h0 : t₂.dst * L + (k + 1) = t₁.dst * L + 0 := by simpa using heq.2.2
      have := (hdiv_inj (by omega : k + 1 < L) hLpos h0).2; omega
    · rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨fun k hk ↦ ?_, (List.nodup_range (n := K)).imp_of_mem ?_⟩
      · simp only [List.mem_range] at hk
        exact hblock_nod (k + 1) (k + 1) (by omega) (by omega) (fun t ↦ decide (t.prio ≤ 2 * k))
          (fun t ↦ if decide (t.prio = 2 * k) then 2 else 1)
      · intro k₁ k₂ hk₁ hk₂ hne x hx₁ hx₂
        simp only [List.mem_range] at hk₁ hk₂
        simp only [List.mem_map, List.mem_filter] at hx₁ hx₂
        obtain ⟨_, ⟨t₁, _, rfl⟩, rfl⟩ := hx₁
        obtain ⟨_, ⟨t₂, _, rfl⟩, heq⟩ := hx₂
        simp only [Prod.mk.injEq] at heq
        have := (hdiv_inj (by omega : k₂ + 1 < L) (by omega : k₁ + 1 < L) heq.1).2
        omega
    · intro x hx y hy hxy; subst hxy
      simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
        List.mem_filter] at hx hy
      obtain ⟨_, ⟨k₂, hk₂, t₂, _, rfl⟩, rfl⟩ := hy
      rcases hx with ⟨_, ⟨t₁, _, rfl⟩, heq⟩ | ⟨_, ⟨k₁, _, t₁, _, rfl⟩, heq⟩
      · simp only [Prod.mk.injEq] at heq
        have h0 : t₂.src * L + (k₂ + 1) = t₁.src * L + 0 := by simpa using heq.1.symm
        have := (hdiv_inj (by omega : k₂ + 1 < L) hLpos h0).2; omega
      · simp only [Prod.mk.injEq] at heq
        have h0 : t₂.src * L + (k₂ + 1) = t₁.src * L + 0 := by simpa using heq.1.symm
        have := (hdiv_inj (by omega : k₂ + 1 < L) hLpos h0).2; omega

/-- **Correctness of parity-to-Büchi conversion:** `(parityToBuchi A).language = A.language`
whenever `A` is well-formed. -/
theorem parityToBuchi_language_eq {A : ParityAutomaton} (hA : A.WellFormed) :
    (parityToBuchi A).language = A.language := by
  classical
  set K := A.maxPrio / 2 + 1
  set L := K + 1
  have hLpos : 0 < L := by omega
  have hdiv_inj : ∀ {q₁ r₁ q₂ r₂ : ℕ}, r₁ < L → r₂ < L → q₁ * L + r₁ = q₂ * L + r₂ →
      q₁ = q₂ ∧ r₁ = r₂ := fun {q₁ r₁ q₂ r₂} hr₁ hr₂ heq ↦ by
    have hq : q₁ = q₂ := by
      have d1 : (q₁ * L + r₁) / L = q₁ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hr₁, Nat.zero_add]
      have d2 : (q₂ * L + r₂) / L = q₂ := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt hr₂, Nat.zero_add]
      rw [← d1, heq, d2]
    exact ⟨hq, by subst hq; omega⟩
  ext w
  constructor
  · rintro ⟨r', hr', hpar'⟩
    -- Every priority in `parityToBuchi A` is `1` or `2`, so `2` occurs infinitely often.
    have hf2 : ∃ᶠ n in atTop, ((parityToBuchi A).trans[r' n]).prio = 2 := by
      obtain ⟨m, hme, hmf, hmb⟩ := hpar'
      obtain ⟨n0, hn0⟩ := hmf.exists
      have hm12 : m = 1 ∨ m = 2 := hn0 ▸ parityToBuchi_prio_mem A _ (List.getElem_mem (r' n0).2)
      rcases hm12 with rfl | rfl
      · exact absurd hme Nat.not_even_one
      · exact hmf
    -- Extract underlying transition `t_n ∈ A.trans` and layer `lay_n` at each step `n`.
    have hstep_dec : ∀ n, ∃ t : Fin A.trans.length,
        ((parityToBuchi A).trans[r' n]).sym = (A.trans[t]).sym ∧
        (((parityToBuchi A).trans[r' n] =
            { src := (A.trans[t]).src * L, sym := (A.trans[t]).sym,
              dst := (A.trans[t]).dst * L, prio := 1 }) ∨
         (∃ k < K, (A.trans[t]).prio ≤ 2 * k ∧
           (parityToBuchi A).trans[r' n] =
             { src := (A.trans[t]).src * L, sym := (A.trans[t]).sym,
               dst := (A.trans[t]).dst * L + (k + 1),
               prio := if decide ((A.trans[t]).prio = 2 * k) then 2 else 1 }) ∨
         (∃ k < K, (A.trans[t]).prio ≤ 2 * k ∧
           (parityToBuchi A).trans[r' n] =
             { src := (A.trans[t]).src * L + (k + 1), sym := (A.trans[t]).sym,
               dst := (A.trans[t]).dst * L + (k + 1),
               prio := if decide ((A.trans[t]).prio = 2 * k) then 2 else 1 })) := by
      intro n
      rcases (parityToBuchi_mem_trans_iff A _).mp (List.getElem_mem (r' n).2) with
        ⟨t, ht, heq⟩ | ⟨k, hk, t, ht, hle, heq⟩ | ⟨k, hk, t, ht, hle, heq⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨⟨i, hi⟩, by simpa using congrArg Transition.sym heq, Or.inl (by simpa using heq)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨⟨i, hi⟩, by simpa using congrArg Transition.sym heq,
          Or.inr (Or.inl ⟨k, hk, hle, by simpa using heq⟩)⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
        exact ⟨⟨i, hi⟩, by simpa using congrArg Transition.sym heq,
          Or.inr (Or.inr ⟨k, hk, hle, by simpa using heq⟩)⟩
    obtain ⟨r, hr_spec⟩ := Classical.axiomOfChoice hstep_dec
    have hr_src_div : ∀ n, ((parityToBuchi A).trans[r' n]).src / L = (A.trans[r n]).src :=
      fun n ↦ by
      rcases (hr_spec n).2 with heq | ⟨k, hk, _, heq⟩ | ⟨k, hk, _, heq⟩
      · rw [heq]; dsimp only; exact Nat.mul_div_cancel _ hLpos
      · rw [heq]; dsimp only; exact Nat.mul_div_cancel _ hLpos
      · rw [heq]; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
    have hr_dst_div : ∀ n, ((parityToBuchi A).trans[r' n]).dst / L = (A.trans[r n]).dst :=
      fun n ↦ by
      rcases (hr_spec n).2 with heq | ⟨k, hk, _, heq⟩ | ⟨k, hk, _, heq⟩
      · rw [heq]; dsimp only; exact Nat.mul_div_cancel _ hLpos
      · rw [heq]; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
      · rw [heq]; dsimp only
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt (by omega),
          Nat.zero_add]
    have hrunA : A.IsRun w r := by
      refine ⟨?_, ?_, ?_⟩
      · have h0 := congrArg (· / L) hr'.1
        rw [hr_src_div 0] at h0
        simpa [parityToBuchi, L, K, Nat.mul_div_cancel _ hLpos] using h0
      · intro n; rw [← (hr_spec n).1]; exact hr'.2.1 n
      · intro n; have h := congrArg (· / L) (hr'.2.2 n); rwa [hr_src_div (n + 1), hr_dst_div n] at h
    -- Since priority `2` occurs at some `N`, `r' N` is NOT a wait transition, so `r' N` lands in
    -- some committed layer `k + 1` and stays in layer `k + 1` for all `n ≥ N + 1`!
    obtain ⟨N, hN2⟩ := hf2.exists
    have hcommit_N : ∃ k < K, ((parityToBuchi A).trans[r' N]).dst % L = k + 1 := by
      rcases (hr_spec N).2 with heq | ⟨k, hk, _, heq⟩ | ⟨k, hk, _, heq⟩
      · rw [heq] at hN2; simp at hN2
      · refine ⟨k, hk, ?_⟩; rw [heq]; dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      · refine ⟨k, hk, ?_⟩; rw [heq]; dsimp only
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨k, hk, hlayN⟩ := hcommit_N
    have hstay : ∀ n ≥ N + 1,
        (A.trans[r n]).prio ≤ 2 * k ∧
        (((parityToBuchi A).trans[r' n]).prio = 2 → (A.trans[r n]).prio = 2 * k) ∧
        ((parityToBuchi A).trans[r' n]).dst % L = k + 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have hsrc_mod : ((parityToBuchi A).trans[r' (N + 1)]).src % L = k + 1 := by
          rw [hr'.2.2 N]; exact hlayN
        rcases (hr_spec (N + 1)).2 with heq | ⟨_, _, _, heq⟩ | ⟨k', hk', hle, heq⟩
        · exfalso; rw [heq] at hsrc_mod; simp [Nat.mul_mod_left] at hsrc_mod
        · exfalso; rw [heq] at hsrc_mod; simp [Nat.mul_mod_left] at hsrc_mod
        · have hk'k : k' = k := by
            rw [heq] at hsrc_mod; dsimp only at hsrc_mod
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hsrc_mod; omega
          subst hk'k
          refine ⟨hle, fun hp2 ↦ ?_, ?_⟩
          · rw [heq] at hp2; dsimp only at hp2; split_ifs at hp2 with h
            · exact of_decide_eq_true h
            · omega
          · rw [heq]; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      | succ n _ ih =>
        have hsrc_mod : ((parityToBuchi A).trans[r' (n + 1)]).src % L = k + 1 := by
          rw [hr'.2.2 n]; exact ih.2.2
        rcases (hr_spec (n + 1)).2 with heq | ⟨_, _, _, heq⟩ | ⟨k', hk', hle, heq⟩
        · exfalso; rw [heq] at hsrc_mod; simp [Nat.mul_mod_left] at hsrc_mod
        · exfalso; rw [heq] at hsrc_mod; simp [Nat.mul_mod_left] at hsrc_mod
        · have hk'k : k' = k := by
            rw [heq] at hsrc_mod; dsimp only at hsrc_mod
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hsrc_mod; omega
          subst hk'k
          refine ⟨hle, fun hp2 ↦ ?_, ?_⟩
          · rw [heq] at hp2; dsimp only at hp2; split_ifs at hp2 with h
            · exact of_decide_eq_true h
            · omega
          · rw [heq]; dsimp only; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    refine ⟨r, hrunA, 2 * k, ⟨k, by omega⟩, ?_,
      eventually_atTop.mpr ⟨N + 1, fun n hn ↦ (hstay n hn).1⟩⟩
    rw [frequently_atTop] at hf2 ⊢
    intro M
    obtain ⟨n, hn, hp2⟩ := hf2 (max M (N + 1))
    exact ⟨n, le_trans (le_max_left _ _) hn, (hstay n (le_trans (le_max_right _ _) hn)).2.1 hp2⟩
  · rintro ⟨r, hr, m, ⟨k, rfl⟩, hmf, hmb⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hmb
    have hk_lt : k < K := by
      obtain ⟨n0, hn0⟩ := hmf.exists
      have hle := (hA.2.2.2.2.1 _ (List.getElem_mem (r n0).2)).2.2.2.2
      dsimp only at hn0; rw [Fin.getElem_fin] at hn0; rw [hn0] at hle; omega
    have h2k : k + k = 2 * k := by omega
    rw [h2k] at hmf hN
    have hex_wait : ∀ n, ∃ idx : Fin (parityToBuchi A).trans.length,
        (parityToBuchi A).trans[idx] =
          { src := (A.trans[r n]).src * L, sym := (A.trans[r n]).sym,
            dst := (A.trans[r n]).dst * L, prio := 1 } := fun n ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem
        ((parityToBuchi_mem_trans_iff A _).mpr (Or.inl ⟨A.trans[r n], List.getElem_mem _, rfl⟩))
      exact ⟨⟨i, hi⟩, heq⟩
    have hex_jump : ∃ idx : Fin (parityToBuchi A).trans.length,
        (parityToBuchi A).trans[idx] =
          { src := (A.trans[r N]).src * L, sym := (A.trans[r N]).sym,
            dst := (A.trans[r N]).dst * L + (k + 1),
            prio := if decide ((A.trans[r N]).prio = 2 * k) then 2 else 1 } := by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((parityToBuchi_mem_trans_iff A _).mpr
        (Or.inr (Or.inl ⟨k, hk_lt, A.trans[r N], List.getElem_mem _, hN N le_rfl, rfl⟩)))
      exact ⟨⟨i, hi⟩, heq⟩
    have hex_comm : ∀ n ≥ N + 1, ∃ idx : Fin (parityToBuchi A).trans.length,
        (parityToBuchi A).trans[idx] =
          { src := (A.trans[r n]).src * L + (k + 1), sym := (A.trans[r n]).sym,
            dst := (A.trans[r n]).dst * L + (k + 1),
            prio := if decide ((A.trans[r n]).prio = 2 * k) then 2 else 1 } := fun n hn ↦ by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem ((parityToBuchi_mem_trans_iff A _).mpr
        (Or.inr (Or.inr ⟨k, hk_lt, A.trans[r n], List.getElem_mem _, hN n (by omega), rfl⟩)))
      exact ⟨⟨i, hi⟩, heq⟩
    let r' : ℕ → Fin (parityToBuchi A).trans.length := fun n ↦
      if h1 : n < N then (hex_wait n).choose
      else if h2 : n = N then hex_jump.choose
      else (hex_comm n (by omega)).choose
    have hr'_lt : ∀ n < N, (parityToBuchi A).trans[r' n] =
        { src := (A.trans[r n]).src * L, sym := (A.trans[r n]).sym,
          dst := (A.trans[r n]).dst * L, prio := 1 } := fun n hn ↦ by
      have h : r' n = (hex_wait n).choose := by simp [r', hn]
      rw [show (parityToBuchi A).trans[r' n] = (parityToBuchi A).trans[(hex_wait n).choose] from
        congrArg (fun idx : Fin (parityToBuchi A).trans.length ↦ (parityToBuchi A).trans[idx]) h]
      exact (hex_wait n).choose_spec
    have hr'_N : (parityToBuchi A).trans[r' N] =
        { src := (A.trans[r N]).src * L, sym := (A.trans[r N]).sym,
          dst := (A.trans[r N]).dst * L + (k + 1),
          prio := if decide ((A.trans[r N]).prio = 2 * k) then 2 else 1 } := by
      have h : r' N = hex_jump.choose := by simp [r']
      rw [show (parityToBuchi A).trans[r' N] = (parityToBuchi A).trans[hex_jump.choose] from
        congrArg (fun idx : Fin (parityToBuchi A).trans.length ↦ (parityToBuchi A).trans[idx]) h]
      exact hex_jump.choose_spec
    have hr'_gt : ∀ n (hn : N + 1 ≤ n), (parityToBuchi A).trans[r' n] =
        { src := (A.trans[r n]).src * L + (k + 1), sym := (A.trans[r n]).sym,
          dst := (A.trans[r n]).dst * L + (k + 1),
          prio := if decide ((A.trans[r n]).prio = 2 * k) then 2 else 1 } := fun n hn ↦ by
      have h1 : ¬ (n < N) := by omega
      have h2 : n ≠ N := by omega
      have h : r' n = (hex_comm n hn).choose := by simp [r', h1, h2]
      rw [show (parityToBuchi A).trans[r' n] = (parityToBuchi A).trans[(hex_comm n hn).choose] from
        congrArg (fun idx : Fin (parityToBuchi A).trans.length ↦ (parityToBuchi A).trans[idx]) h]
      exact (hex_comm n hn).choose_spec
    refine ⟨r', ⟨?_, ?_, ?_⟩, 2, ⟨1, rfl⟩, ?_, ?_⟩
    · by_cases hN0 : N = 0
      · subst hN0; rw [hr'_N]; dsimp only [parityToBuchi]; rw [hr.1]
      · rw [hr'_lt 0 (by omega)]; dsimp only [parityToBuchi]; rw [hr.1]
    · intro n
      by_cases h1 : n < N
      · rw [hr'_lt n h1]; exact hr.2.1 n
      · by_cases h2 : n = N
        · subst h2; rw [hr'_N]; exact hr.2.1 n
        · rw [hr'_gt n (by omega)]; exact hr.2.1 n
    · intro n
      by_cases h1 : n + 1 < N
      · rw [hr'_lt (n + 1) h1, hr'_lt n (by omega)]; dsimp only; rw [hr.2.2 n]
      · by_cases h2 : n + 1 = N
        · have hstepN : (parityToBuchi A).trans[r' (n + 1)] = (parityToBuchi A).trans[r' N] := by
            simp [h2]
          rw [hstepN, hr'_N, hr'_lt n (by omega)]; dsimp only; rw [← h2, hr.2.2 n]
        · by_cases h3 : n = N
          · subst h3; rw [hr'_gt (n + 1) le_rfl, hr'_N]; dsimp only; rw [hr.2.2 n]
          · rw [hr'_gt (n + 1) (by omega), hr'_gt n (by omega)]; dsimp only; rw [hr.2.2 n]
    · rw [frequently_atTop] at hmf ⊢
      intro M
      obtain ⟨n, hn, hp⟩ := hmf (max M (N + 1))
      refine ⟨n, le_trans (le_max_left _ _) hn, ?_⟩
      dsimp only at hp ⊢
      rw [hr'_gt n (le_trans (le_max_right _ _) hn)]
      dsimp only
      rw [hp]; simp
    · refine eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
      dsimp only
      have hm := parityToBuchi_prio_mem A _ (List.getElem_mem (r' n).2)
      rw [← Fin.getElem_fin] at hm
      rcases hm with h | h <;> omega

/-- `fun A ↦ parityToBuchi (compressAutomatonPriorities A)` is computable in polynomial time. -/
theorem computableInPolyTime_parityToBuchi_compressed :
    ComputableInPolyTime (fun A : ParityAutomaton ↦ parityToBuchi (compressAutomatonPriorities A))
      encParityAutomaton encParityAutomaton := by
  have hC := computableInPolyTime_compressAutomatonPriorities
  have hQ : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).numStates)
      encParityAutomaton encUnary := computableInPolyTime_parityAutomaton_numStates hC
  have hα : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).alphabetSize)
      encParityAutomaton encUnary := computableInPolyTime_parityAutomaton_alphabetSize hC
  have hI : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).init)
      encParityAutomaton encUnary := computableInPolyTime_parityAutomaton_init hC
  have hT : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).trans)
      encParityAutomaton (encList encTransition) := computableInPolyTime_parityAutomaton_trans hC
  have hMaxU := computableInPolyTime_compressAutomatonPriorities_maxPrio_unary
  have hK : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).maxPrio / 2 + 1)
      encParityAutomaton encUnary :=
    ComputableInPolyTime.unary_add'
      ((ComputableInPolyTime.unary_div_const 2).comp hMaxU) (ComputableInPolyTime.const 1)
  have hL : ComputableInPolyTime (fun A ↦ (compressAutomatonPriorities A).maxPrio / 2 + 1 + 1)
      encParityAutomaton encUnary :=
    ComputableInPolyTime.unary_add' hK (ComputableInPolyTime.const 1)
  have hWait : ComputableInPolyTime (fun A : ParityAutomaton ↦
      let L := (compressAutomatonPriorities A).maxPrio / 2 + 1 + 1
      (compressAutomatonPriorities A).trans.map fun t ↦
        { src := t.src * L, sym := t.sym, dst := t.dst * L, prio := 1 : Transition })
      encParityAutomaton (encList encTransition) := by
    refine ComputableInPolyTime.mapWithInput hT ?_
    have hA := ComputableInPolyTime.fst encParityAutomaton encTransition
    have ht := ComputableInPolyTime.snd encParityAutomaton encTransition
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_src ht) (hL.comp hA))
      (computableInPolyTime_transition_sym ht)
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_dst ht) (hL.comp hA))
      (ComputableInPolyTime.const 1)
  have hJump : ComputableInPolyTime (fun A : ParityAutomaton ↦
      let K := (compressAutomatonPriorities A).maxPrio / 2 + 1
      let L := K + 1
      (List.range K).flatMap fun k ↦
        ((compressAutomatonPriorities A).trans.filter fun t ↦ decide (t.prio ≤ 2 * k)).map fun t ↦
          { src := t.src * L, sym := t.sym, dst := t.dst * L + (k + 1),
            prio := if decide (t.prio = 2 * k) then 2 else 1 : Transition })
      encParityAutomaton (encList encTransition) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hK) ?_
    let encAk := encPair encParityAutomaton encUnary
    have hA := ComputableInPolyTime.fst encParityAutomaton encUnary
    have hk := ComputableInPolyTime.snd encParityAutomaton encUnary
    have h2k_b : ComputableInPolyTime (fun p : ParityAutomaton × ℕ ↦ 2 * p.2)
        encAk encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (ak : ParityAutomaton × ℕ) (t : Transition) ↦ decide (t.prio ≤ 2 * ak.2))
      (hT.comp hA)
      (ComputableInPolyTime.binary_le'
        (computableInPolyTime_transition_prio (ComputableInPolyTime.snd encAk encTransition))
        (h2k_b.comp (ComputableInPolyTime.fst encAk encTransition)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have h1 := ComputableInPolyTime.fst encAk encTransition
    have ht := ComputableInPolyTime.snd encAk encTransition
    have hk1 := ComputableInPolyTime.unary_add' (hk.comp h1) (ComputableInPolyTime.const 1)
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_src ht)
        ((hL.comp hA).comp h1))
      (computableInPolyTime_transition_sym ht)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_dst ht)
          ((hL.comp hA).comp h1)) hk1)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' (computableInPolyTime_transition_prio ht) (h2k_b.comp h1))
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
  have hCommit : ComputableInPolyTime (fun A : ParityAutomaton ↦
      let K := (compressAutomatonPriorities A).maxPrio / 2 + 1
      let L := K + 1
      (List.range K).flatMap fun k ↦
        ((compressAutomatonPriorities A).trans.filter fun t ↦ decide (t.prio ≤ 2 * k)).map fun t ↦
          { src := t.src * L + (k + 1), sym := t.sym, dst := t.dst * L + (k + 1),
            prio := if decide (t.prio = 2 * k) then 2 else 1 : Transition })
      encParityAutomaton (encList encTransition) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hK) ?_
    let encAk := encPair encParityAutomaton encUnary
    have hA := ComputableInPolyTime.fst encParityAutomaton encUnary
    have hk := ComputableInPolyTime.snd encParityAutomaton encUnary
    have h2k_b : ComputableInPolyTime (fun p : ParityAutomaton × ℕ ↦ 2 * p.2)
        encAk encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hk)
    have hfilt := ComputableInPolyTime.filterWithInput
      (test := fun (ak : ParityAutomaton × ℕ) (t : Transition) ↦ decide (t.prio ≤ 2 * ak.2))
      (hT.comp hA)
      (ComputableInPolyTime.binary_le'
        (computableInPolyTime_transition_prio (ComputableInPolyTime.snd encAk encTransition))
        (h2k_b.comp (ComputableInPolyTime.fst encAk encTransition)))
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have h1 := ComputableInPolyTime.fst encAk encTransition
    have ht := ComputableInPolyTime.snd encAk encTransition
    have hk1 := ComputableInPolyTime.unary_add' (hk.comp h1) (ComputableInPolyTime.const 1)
    exact computableInPolyTime_transition_mk
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_src ht)
          ((hL.comp hA).comp h1)) hk1)
      (computableInPolyTime_transition_sym ht)
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (computableInPolyTime_transition_dst ht)
          ((hL.comp hA).comp h1)) hk1)
      (ComputableInPolyTime.ite'
        (ComputableInPolyTime.decide_eq' (computableInPolyTime_transition_prio ht) (h2k_b.comp h1))
        (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 1))
  exact computableInPolyTime_parityAutomaton_mk
    (ComputableInPolyTime.unary_mul' hQ hL) hα
    (ComputableInPolyTime.unary_mul' hI hL)
    (ComputableInPolyTime.listAppend' (ComputableInPolyTime.listAppend' hWait hJump) hCommit)
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)

/-! ### Case-1 Witness Refuting 1-State Büchi Conversion of Co-Büchi (`main.tex:517, 526`) -/

/-- The 1-state `d₁ = 1` co-Büchi automaton recognizing `(0 + 1)* 1^ω` over `{0, 1}`. -/
@[expose] def oneStateCoBuchi : ParityAutomaton where
  numStates := 1
  alphabetSize := 2
  init := 0
  trans :=
    [ { src := 0, sym := 0, dst := 0, prio := 1 }
    , { src := 0, sym := 1, dst := 0, prio := 0 } ]
  minPrio := 0
  maxPrio := 1

/-- **Compiling Case-1 witness (`main.tex:517, 526–528`):**
`oneStateCoBuchi` is a well-formed 1-state parity automaton with `maxPrio = 1`, yet no well-formed
1-state Büchi automaton (with priorities in `{1, 2}`) recognizes `oneStateCoBuchi.language`. This
witnesses why parity-to-Büchi conversion cannot meet the literal `n₁ * d₁ = 1` state bound and
requires the wait-and-guess state bound `n₁ * (d₁ / 2 + 2)`. -/
theorem coBuchi_not_oneState_buchi :
    oneStateCoBuchi.WellFormed ∧ oneStateCoBuchi.numStates = 1 ∧ oneStateCoBuchi.maxPrio = 1 ∧
      ∀ B : ParityAutomaton, B.WellFormed → B.numStates = 1 → B.alphabetSize = 2 →
        (∀ t ∈ B.trans, t.prio = 1 ∨ t.prio = 2) →
        ¬ (LanguageSubset B oneStateCoBuchi ∧ LanguageSubset oneStateCoBuchi B) := by
  have hwf : oneStateCoBuchi.WellFormed := by
    refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
    intro t ht
    simp only [oneStateCoBuchi, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> decide
  refine ⟨hwf, rfl, rfl, fun B hB hB1 hBα hBbuchi ⟨hsubBC, hsubCB⟩ ↦ ?_⟩
  -- 1. `w₁ = 1^ω ∈ oneStateCoBuchi.language ⊆ B.language` gives a `sym = 1, prio = 2` transition.
  let w1 : ωSequence (Fin 2) := ⟨fun _ ↦ ⟨1, by decide⟩⟩
  have hw1_in : w1 ∈ oneStateCoBuchi.language := by
    refine ⟨fun _ ↦ ⟨1, by decide⟩, ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩,
      0, Even.zero, frequently_atTop.mpr fun K ↦ ⟨K, le_rfl, rfl⟩,
      eventually_atTop.mpr ⟨0, fun _ _ ↦ le_rfl⟩⟩
  have hw1_B : (⟨fun n ↦ (w1 n).cast hBα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈ B.language :=
    hsubCB.2 w1 hw1_in
  obtain ⟨r1, hr1, m1, hm1e, hm1f, hm1b⟩ := hw1_B
  obtain ⟨n1, hn1⟩ := hm1f.exists
  dsimp only at hn1
  have hm1_2 : m1 = 2 := by
    have hb := hBbuchi _ (List.getElem_mem (r1 n1).2)
    rw [← Fin.getElem_fin] at hb
    rcases hb with h | h
    · exfalso; rw [← hn1, h] at hm1e; exact Nat.not_even_one hm1e
    · exact hn1.symm.trans h
  let idx1 : Fin B.trans.length := r1 n1
  have hidx1_spec : (B.trans[idx1.1]).src = 0 ∧ (B.trans[idx1.1]).sym = 1 ∧
      (B.trans[idx1.1]).dst = 0 ∧ (B.trans[idx1.1]).prio = 2 := by
    have hw := hB.2.2.2.2.1 _ (List.getElem_mem idx1.2)
    have hsym := hr1.2.1 n1
    rw [Fin.getElem_fin] at hsym hn1
    exact ⟨by omega, by simpa [w1, idx1] using hsym, by omega, hn1.trans hm1_2⟩
  -- 2. `w01 = 0 1^ω ∈ oneStateCoBuchi.language ⊆ B.language` gives a `sym = 0` transition.
  let w01 : ωSequence (Fin 2) := ⟨fun n ↦ if n = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩⟩
  have hw01_in : w01 ∈ oneStateCoBuchi.language := by
    refine ⟨fun n ↦ if n = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩, ⟨rfl, fun n ↦ ?_, fun n ↦ ?_⟩,
      0, Even.zero, frequently_atTop.mpr fun K ↦ ⟨K + 1, by omega, by simp [oneStateCoBuchi]⟩,
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hne : n ≠ 0 := by omega
        simp [hne, oneStateCoBuchi]⟩⟩
    · by_cases hn : n = 0
      · subst hn; rfl
      · change _ = (if n = 0 then (0 : Fin 2) else 1).1
        simp [hn, oneStateCoBuchi]
    · by_cases hn : n = 0 <;> simp [hn, oneStateCoBuchi]
  have hw01_B : (⟨fun n ↦ (w01 n).cast hBα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈
      B.language := hsubCB.2 w01 hw01_in
  obtain ⟨r01, hr01, _⟩ := hw01_B
  let idx0 : Fin B.trans.length := r01 0
  have hidx0_spec : (B.trans[idx0.1]).src = 0 ∧ (B.trans[idx0.1]).sym = 0 ∧
      (B.trans[idx0.1]).dst = 0 := by
    have hw := hB.2.2.2.2.1 _ (List.getElem_mem idx0.2)
    have hsym := hr01.2.1 0
    rw [Fin.getElem_fin] at hsym
    exact ⟨by omega, by simpa [w01, idx0] using hsym, by omega⟩
  -- 3. `w_alt = (0 1)^ω` is accepted by `B` but rejected by `oneStateCoBuchi`.
  let wAlt : ωSequence (Fin 2) := ⟨fun n ↦ if n % 2 = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩⟩
  have hwAlt_B : (⟨fun n ↦ (wAlt n).cast hBα.symm⟩ : ωSequence (Fin B.alphabetSize)) ∈
      B.language := by
    let rA : ℕ → Fin B.trans.length := fun n ↦ if n % 2 = 0 then idx0 else idx1
    have hinitB : B.init = 0 := by have := hB.2.2.1; omega
    refine ⟨rA, ⟨?_, fun n ↦ ?_, fun n ↦ ?_⟩,
      2, ⟨1, rfl⟩, frequently_atTop.mpr fun K ↦ ⟨2 * K + 1, by omega, ?_⟩,
      eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
    · rw [Fin.getElem_fin]; simp only [rA, Nat.zero_mod, ↓reduceIte, hidx0_spec.1, hinitB]
    · rw [Fin.getElem_fin]
      by_cases hev : n % 2 = 0
      · simp [rA, wAlt, hev, hidx0_spec.2.1]
      · simp [rA, wAlt, hev, hidx1_spec.2.1]
    · rw [Fin.getElem_fin, Fin.getElem_fin]
      by_cases hev : n % 2 = 0
      · have hne : (n + 1) % 2 ≠ 0 := by omega
        simp [rA, hev, hne, hidx0_spec.2.2, hidx1_spec.1]
      · have hne : (n + 1) % 2 = 0 := by omega
        simp [rA, hev, hne, hidx0_spec.1, hidx1_spec.2.2.1]
    · dsimp only; rw [Fin.getElem_fin]
      simp [rA, hidx1_spec.2.2.2]
    · dsimp only; rw [Fin.getElem_fin]
      rcases hBbuchi _ (List.getElem_mem (rA n).2) with h | h <;> omega
  have hwAlt_in : wAlt ∈ oneStateCoBuchi.language := by
    have h := hsubBC.2 ⟨fun n ↦ (wAlt n).cast hBα.symm⟩ hwAlt_B
    have heq : (⟨fun n ↦ ((⟨fun n ↦ (wAlt n).cast hBα.symm⟩ :
        ωSequence (Fin B.alphabetSize)) n).cast hsubBC.1⟩ : ωSequence (Fin 2)) = wAlt := by
      ext n
      change (Fin.cast hsubBC.1 (Fin.cast hBα.symm (wAlt n))).1 = (wAlt n).1
      simp
    exact heq ▸ h
  obtain ⟨rC, hrC, mC, hmCe, hmCf, hmCb⟩ := hwAlt_in
  have hrC_prio : ∀ n, (oneStateCoBuchi.trans[rC n]).prio = if n % 2 = 0 then 1 else 0 := by
    intro n
    have hsym := hrC.2.1 n
    have hi2 : (rC n).1 = 0 ∨ (rC n).1 = 1 := by
      have := (rC n).2; simp [oneStateCoBuchi] at this; omega
    rcases hi2 with h0 | h1
    · let i0 : Fin oneStateCoBuchi.trans.length := ⟨0, by decide⟩
      have hr0 : rC n = i0 := Fin.ext h0
      have hsym' : (oneStateCoBuchi.trans[i0]).sym = (wAlt n).1 := by
        have := congrArg (fun i : Fin oneStateCoBuchi.trans.length ↦ (oneStateCoBuchi.trans[i]).sym)
          hr0
        exact this.symm.trans hsym
      have hev : n % 2 = 0 := by
        by_contra hne
        change 0 = (if n % 2 = 0 then (0 : Fin 2) else 1).1 at hsym'
        simp [hne] at hsym'
      have hp' := congrArg (fun i : Fin oneStateCoBuchi.trans.length ↦
        (oneStateCoBuchi.trans[i]).prio) hr0
      rw [hp']; simp [i0, hev, oneStateCoBuchi]
    · let i1 : Fin oneStateCoBuchi.trans.length := ⟨1, by decide⟩
      have hr1 : rC n = i1 := Fin.ext h1
      have hsym' : (oneStateCoBuchi.trans[i1]).sym = (wAlt n).1 := by
        have := congrArg (fun i : Fin oneStateCoBuchi.trans.length ↦ (oneStateCoBuchi.trans[i]).sym)
          hr1
        exact this.symm.trans hsym
      have hne : n % 2 ≠ 0 := by
        intro hev
        change 1 = (if n % 2 = 0 then (0 : Fin 2) else 1).1 at hsym'
        simp [hev] at hsym'
      have hp' := congrArg (fun i : Fin oneStateCoBuchi.trans.length ↦
        (oneStateCoBuchi.trans[i]).prio) hr1
      rw [hp']; simp [i1, hne, oneStateCoBuchi]
  have hf1 : ∃ᶠ n in atTop, (oneStateCoBuchi.trans[rC n]).prio = 1 :=
    frequently_atTop.mpr fun K ↦ ⟨2 * K, by omega, by rw [hrC_prio]; simp⟩
  have hb1 : ∀ᶠ n in atTop, (oneStateCoBuchi.trans[rC n]).prio ≤ 1 :=
    eventually_atTop.mpr ⟨0, fun n _ ↦ by rw [hrC_prio]; split_ifs <;> decide⟩
  have hm1 := eq_of_max_infOcc hmCf hmCb hf1 hb1
  rw [hm1] at hmCe
  exact Nat.not_even_one hmCe

end Papers.arxiv_2310_13498
