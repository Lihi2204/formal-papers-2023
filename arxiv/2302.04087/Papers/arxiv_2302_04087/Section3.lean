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

public import Papers.arxiv_2302_04087.BasicProps

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3: Inclusions and Separations of Parikh Automata on Infinite Words

This module formalizes the inclusions and strict separations of Section 3 of `arXiv:2302.04087`:
- **Lemma 3.1** (`lem:RPAregular`, `main.tex:293-303`): there is an $\omega$-regular language
  not recognized by any RPA.
- **Remark 3.1** (`remark:RPA`, `main.tex:304-307`): complete RPAs are strictly weaker than
  general RPAs.
- **Lemma 3.2** (`lem:RPARPBA`, `main.tex:394-416`): `𝓛_RPA ⊊ 𝓛_RPBA`.
- **Corollary 3.1** (`cor:LRPBAtoLPPBA`, `main.tex:419-422`): `𝓛_RPBA ⊆ 𝓛_PPBA`.
- **Lemma 3.3** (`lem:LRPBAstrict`, `main.tex:425-435`): there is a PPBA-recognizable
  $\omega$-language not recognized by any RPBA.
-/

public section

namespace Papers.arxiv_2302_04087

open Filter Set Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata

/-- **Lemma 3.1** (`lem:RPAregular`, `main.tex:293-303`): there is an $\omega$-regular language
that is not recognized by any RPA. Witnessed by `{α ∈ {0, 1}^ω | |α|₁ = ∞}`. -/
theorem exists_omegaRegular_not_rpa :
    ∃ L : ωLanguage (Fin 2), L.IsRegular ∧ ¬ IsLRPA L := by
  let L : ωLanguage (Fin 2) := ⟨{ w | ∃ᶠ i in atTop, w i = 1 }⟩
  refine ⟨L, ?_, ?_⟩
  · let na : NA.Buchi (Fin 2) (Fin 2) := {
      Tr _ x q := q = x
      start := {0}
      accept := {1}
    }
    refine ⟨Fin 2, inferInstance, na, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    change (∃ ss, na.Run w ss ∧ ∃ᶠ k in atTop, ss k = 1) ↔ ∃ᶠ i in atTop, w i = 1
    constructor
    · rintro ⟨ss, hrun, hinf⟩
      rw [Filter.frequently_atTop] at hinf ⊢
      intro N
      rcases hinf (N + 1) with ⟨k, hk, hk1⟩
      cases k with
      | zero => omega
      | succ m =>
        refine ⟨m, by omega, ?_⟩
        have ht : ss (m + 1) = w m := hrun.trans m
        rw [← ht, hk1]
    · intro hinf
      let ss : ωSequence (Fin 2) := ⟨fun k ↦ match k with
        | 0 => 0
        | m + 1 => w m⟩
      refine ⟨ss, ⟨rfl, fun _ ↦ rfl⟩, ?_⟩
      rw [Filter.frequently_atTop] at hinf ⊢
      intro N
      rcases hinf N with ⟨m, hm, hm1⟩
      exact ⟨m + 1, by omega, hm1⟩
  · intro hlrpa
    rw [isLRPA_iff] at hlrpa
    rcases hlrpa with ⟨Q, hQfin, d, A, hA⟩
    have : Nonempty Q := ⟨A.init⟩
    have hnpos : 0 < Nat.card Q := Nat.card_pos
    set n := Nat.card Q
    have hαmem : alternatingBlocks n ∈ L := by
      change ∃ᶠ k in atTop, alternatingBlocks n k = 1
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * n * N, by nlinarith, ?_⟩
      simp [alternatingBlocks_apply, hnpos]
    rw [← hA, ParikhAutomaton.mem_rpaLanguage_iff] at hαmem
    rcases hαmem with ⟨r, hrun, hrpa⟩
    rw [ParikhAutomaton.rpaAccepts_iff] at hrpa
    rcases hrpa with ⟨i, hi, hiacc, hisum⟩
    have hstart_ge : i ≤ 2 * n * i - n := by
      have h1 : i + n ≤ 2 * n * i := by nlinarith
      omega
    rcases exists_cycle_in_window r (2 * n * i - n) with ⟨c, d', hsc, hcd, hdle, hceq⟩
    have hic : i ≤ c := le_trans hstart_ge hsc
    let w' := repeatCycle (alternatingBlocks n) c d'
    let r' := repeatCycle r c d'
    have hrun' : OmegaRun A.transitions A.init w' r' :=
      repeatCycle_omegaRun hrun hcd hceq
    have hrpa' : A.rpaAccepts r' := by
      rw [ParikhAutomaton.rpaAccepts_iff]
      refine ⟨i, hi, ?_, ?_⟩
      · by_cases hlt : i < c
        · simpa [r', runState_apply, repeatCycle_apply, hlt] using hiacc
        · have hci : i = c := by omega
          subst hci
          have h1 : runState r' i = (r' (i - 1)).dst := by
            have := (hrun'.chain (i - 1)).symm
            simpa [Nat.sub_add_cancel hi] using this
          have h2 : runState r i = (r (i - 1)).dst := by
            have := (hrun.chain (i - 1)).symm
            simpa [Nat.sub_add_cancel hi] using this
          rw [h1, show r' (i - 1) = r (i - 1) from
            repeatCycle_eq_of_lt r (Nat.sub_lt hi Nat.one_pos), ← h2]
          exact hiacc
      · rw [repeatCycle_extract_eq_of_le r hic]
        exact hisum
    have hw'mem : w' ∈ L := by
      rw [← hA, ParikhAutomaton.mem_rpaLanguage_iff]
      exact ⟨r', hrun', hrpa'⟩
    rcases (Filter.frequently_atTop.mp hw'mem) c with ⟨m, hcm, hm1⟩
    have hnotlt : ¬ m < c := not_lt.mpr hcm
    have hidx_ge : 2 * n * i - n ≤ c + (m - c) % (d' - c) := by omega
    have hidx_lt : c + (m - c) % (d' - c) < 2 * n * i := by
      have := Nat.mod_lt (m - c) (Nat.sub_pos_of_lt hcd)
      omega
    have hmod_ge : n ≤ (c + (m - c) % (d' - c)) % (2 * n) := by
      have hi1 : 2 * n * (i - 1) + n = 2 * n * i - n := by
        cases i with
        | zero => omega
        | succ i' =>
          simp only [Nat.add_sub_cancel, Nat.mul_add, mul_one]
          omega
      have hi2 : 2 * n * (i - 1) + 2 * n = 2 * n * i := by
        cases i with
        | zero => omega
        | succ i' =>
          simp only [Nat.add_sub_cancel, Nat.mul_add, mul_one]
      have hsub : c + (m - c) % (d' - c) = 2 * n * (i - 1) +
          (c + (m - c) % (d' - c) - 2 * n * (i - 1)) := by omega
      have hrem_lt : c + (m - c) % (d' - c) - 2 * n * (i - 1) < 2 * n := by omega
      have hrem_ge : n ≤ c + (m - c) % (d' - c) - 2 * n * (i - 1) := by omega
      rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      exact hrem_ge
    have hm0 : w' m = 0 := by
      simp [w', repeatCycle_apply, hnotlt, alternatingBlocks_apply, not_lt.mpr hmod_ge]
    rw [hm0] at hm1
    exact absurd hm1 (by decide)

/-- Every complete-RPA-recognizable $\omega$-language is RPA-recognizable. -/
theorem isLRPA_of_isCompleteLRPA {α : Type*} {L : ωLanguage α} (hL : IsCompleteLRPA L) :
    IsLRPA L := by
  rw [isCompleteLRPA_iff] at hL
  rw [isLRPA_iff]
  rcases hL with ⟨Q, hQ, d, A, _, hA⟩
  exact ⟨Q, hQ, d, A, hA⟩

/-- **Remark 3.1** (`remark:RPA`, `main.tex:304-307`): complete RPAs are strictly weaker than
general RPAs, witnessed by `{1}^ω` over `{0, 1}`. -/
theorem exists_rpa_not_completeRPA :
    ∃ L : ωLanguage (Fin 2), IsLRPA L ∧ ¬ IsCompleteLRPA L := by
  let L : ωLanguage (Fin 2) := ⟨{ωSequence.const (1 : Fin 2)}⟩
  refine ⟨L, ?_, ?_⟩
  · rw [isLRPA_iff]
    let A : ParikhAutomaton Unit (Fin 2) 1 := {
      init := ()
      transitions := {⟨(), 1, 0, ()⟩}
      finite_transitions := Set.finite_singleton _
      accept := {()}
      target := {0}
      semilinear_target := IsSemilinearSet.singleton 0
    }
    refine ⟨Unit, inferInstance, 1, A, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [ParikhAutomaton.mem_rpaLanguage_iff]
    simp_rw [ParikhAutomaton.rpaAccepts_iff]
    constructor
    · rintro ⟨r, hrun, _⟩
      apply ωSequence.ext
      intro n
      have hm := hrun.mem n
      simp only [A, mem_singleton_iff] at hm
      have hsym := hrun.sym n
      rw [hm] at hsym
      exact hsym.symm
    · intro hw
      have hweq : w = ωSequence.const (1 : Fin 2) := hw
      subst hweq
      let r : ωSequence (LabeledTransition Unit (Fin 2) 1) :=
        ωSequence.const ⟨(), 1, 0, ()⟩
      refine ⟨r, ⟨rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩, 1, Nat.zero_lt_one, rfl, ?_⟩
      simp [r, extract_eq_take, take_one, A]
  · intro hcomp_rpa
    rw [isCompleteLRPA_iff] at hcomp_rpa
    rcases hcomp_rpa with ⟨Q, _, d, A, hcomp, hA⟩
    rw [ParikhAutomaton.isComplete_iff] at hcomp
    have hmem : ωSequence.const (1 : Fin 2) ∈ A.rpaLanguage := by
      rw [hA]; rfl
    rw [ParikhAutomaton.mem_rpaLanguage_iff] at hmem
    rcases hmem with ⟨r, hrun, hrpa⟩
    rw [ParikhAutomaton.rpaAccepts_iff] at hrpa
    rcases hrpa with ⟨i, hi, hiacc, hisum⟩
    have hex : ∀ p : Q, ∃ t : LabeledTransition Q (Fin 2) d,
        t.src = p ∧ t.sym = 0 ∧ t ∈ A.transitions := by
      intro p
      rcases hcomp p 0 with ⟨v, q, hmem'⟩
      exact ⟨⟨p, 0, v, q⟩, rfl, rfl, hmem'⟩
    choose step hstep_src hstep_sym hstep_mem using hex
    let tailRun : ωSequence (LabeledTransition Q (Fin 2) d) :=
      ⟨fun n ↦ Nat.rec (step (runState r i)) (fun _ prev ↦ step prev.dst) n⟩
    have htail : OmegaRun A.transitions (runState r i) (ωSequence.const 0) tailRun := by
      refine ⟨hstep_src _, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
      · exact (hstep_src _).symm
      · cases n <;> exact hstep_sym _
      · cases n <;> exact hstep_mem _
    have hfin := hrun.extract_finRunFrom (Nat.zero_le i)
    rw [hrun.runState_zero] at hfin
    let w' := (ωSequence.const (1 : Fin 2)).extract 0 i ++ω ωSequence.const (0 : Fin 2)
    let r' := r.extract 0 i ++ω tailRun
    have hrun' : OmegaRun A.transitions A.init w' r' := hfin.prepend_omegaRun htail
    have hlen : (r.extract 0 i).length = i := by simp [length_extract]
    have hacc' : A.rpaAccepts r' := by
      rw [ParikhAutomaton.rpaAccepts_iff]
      refine ⟨i, hi, ?_, ?_⟩
      · have h1 : runState r' i = (r' (i - 1)).dst := by
          have := (hrun'.chain (i - 1)).symm
          simpa [Nat.sub_add_cancel hi] using this
        have h2 : runState r i = (r (i - 1)).dst := by
          have := (hrun.chain (i - 1)).symm
          simpa [Nat.sub_add_cancel hi] using this
        have hlt : i - 1 < (r.extract 0 i).length := by omega
        have hget : r' (i - 1) = r (i - 1) := by
          simp only [r', ωSequence.get_append_left _ _ _ hlt]
          simpa [Nat.zero_add] using get_extract (xs := r) (m := 0) (n := i) (k := i - 1)
            (by omega)
        rw [h1, hget, ← h2]
        exact hiacc
      · have hextr : r'.extract 0 i = r.extract 0 i := by
          rw [show i = (r.extract 0 i).length from hlen.symm]
          rw [extract_append_zero_right le_rfl]
          simp [extract_eq_nil]
        rw [hextr]
        exact hisum
    have hw'mem : w' ∈ L := by
      rw [← hA, ParikhAutomaton.mem_rpaLanguage_iff]
      exact ⟨r', hrun', hacc'⟩
    have hweq : w' = ωSequence.const (1 : Fin 2) := hw'mem
    have hval : w' i = (ωSequence.const (1 : Fin 2)) i := congrArg (fun s ↦ s i) hweq
    have hlenw : ((ωSequence.const (1 : Fin 2)).extract 0 i).length = i := by simp [length_extract]
    have hzero : w' i = 0 := by
      simp [w', ωSequence.get_append_right' (le_of_eq hlenw)]
    rw [hzero] at hval
    simp [ωSequence.const] at hval

/-! ### Lemma 3.2 (`lem:RPARPBA`), Corollary 3.1 (`cor:LRPBAtoLPPBA`), Lemma 3.3 -/

/-- Two-copy freezing construction shared by Lemma 3.2 (`lem:RPARPBA`) and Corollary 3.1
(`cor:LRPBAtoLPPBA`). -/
private def freezeCopyAutomaton {Q α : Type*} {d : ℕ}
    (A : ParikhAutomaton Q α d) (acceptCopy : Set Q) : ParikhAutomaton (Q × Bool) α d where
  init := (A.init, false)
  transitions :=
    ((fun t : LabeledTransition Q α d ↦ ⟨(t.src, false), t.sym, t.vec, (t.dst, false)⟩) ''
      A.transitions) ∪
    ((fun t : LabeledTransition Q α d ↦ ⟨(t.src, true), t.sym, 0, (t.dst, true)⟩) ''
      A.transitions) ∪
    ((fun t : LabeledTransition Q α d ↦ ⟨(t.src, false), t.sym, t.vec, (t.dst, true)⟩) ''
      { t ∈ A.transitions | t.dst ∈ A.accept })
  finite_transitions :=
    ((A.finite_transitions.image _).union (A.finite_transitions.image _)).union
      ((A.finite_transitions.subset (Set.sep_subset _ _)).image _)
  accept := { p | p.2 = true ∧ p.1 ∈ acceptCopy }
  target := A.target
  semilinear_target := A.semilinear_target

private lemma freezeCopy_run_phase {Q α : Type*} {d : ℕ}
    {A : ParikhAutomaton Q α d} {acceptCopy : Set Q}
    {w : ωSequence α} {r' : ωSequence (LabeledTransition (Q × Bool) α d)}
    (hrun : OmegaRun (freezeCopyAutomaton A acceptCopy).transitions (A.init, false) w r') :
    (∀ n, (r' n).src.2 = true → (r' n).dst.2 = true ∧ (r' n).vec = 0) ∧
    (∀ n, (r' n).src.2 = false → (r' n).dst.2 = true →
      (r' n).dst.1 ∈ A.accept ∧ ⟨(r' n).src.1, (r' n).sym, (r' n).vec, (r' n).dst.1⟩ ∈
        A.transitions) ∧
    (∀ n, ∃ v, ⟨(r' n).src.1, (r' n).sym, v, (r' n).dst.1⟩ ∈ A.transitions ∧
      ((r' n).src.2 = false → v = (r' n).vec)) := by
  refine ⟨fun n hsrc ↦ ?_, fun n hsrc hdst ↦ ?_, fun n ↦ ?_⟩
  · rcases hrun.mem n with (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, _, hteq⟩
    · rw [← hteq] at hsrc; cases hsrc
    · rw [← hteq]; exact ⟨rfl, rfl⟩
    · rw [← hteq] at hsrc; cases hsrc
  · rcases hrun.mem n with (⟨t, _, hteq⟩ | ⟨t, _, hteq⟩) | ⟨t, ⟨ht, htdst⟩, hteq⟩
    · rw [← hteq] at hdst; cases hdst
    · rw [← hteq] at hsrc; cases hsrc
    · rw [← hteq]; exact ⟨htdst, ht⟩
  · rcases hrun.mem n with (⟨t, ht, hteq⟩ | ⟨t, ht, hteq⟩) | ⟨t, ⟨ht, _⟩, hteq⟩
    · rw [← hteq]; exact ⟨t.vec, ht, fun _ ↦ rfl⟩
    · rw [← hteq]; exact ⟨t.vec, ht, fun h ↦ by cases h⟩
    · rw [← hteq]; exact ⟨t.vec, ht, fun _ ↦ rfl⟩

/-- Extract the underlying run of `A` and first-jump accepting hit from a run of
`freezeCopyAutomaton`. -/
private lemma freezeCopy_extract_hit {Q α : Type*} {d : ℕ}
    {A : ParikhAutomaton Q α d} {acceptCopy : Set Q}
    {w : ωSequence α} {r' : ωSequence (LabeledTransition (Q × Bool) α d)}
    (hrun' : OmegaRun (freezeCopyAutomaton A acceptCopy).transitions (A.init, false) w r')
    {i : ℕ} (hi_true : (r' i).src.2 = true) (hisum : parikhImage (r'.extract 0 i) ∈ A.target) :
    ∃ r, OmegaRun A.transitions A.init w r ∧ (∀ n, runState r n = (runState r' n).1) ∧
      ∃ j, 0 < j ∧ runState r j ∈ A.accept ∧ parikhImage (r.extract 0 j) ∈ A.target := by
  classical
  rcases freezeCopy_run_phase hrun' with ⟨htrue, hjump, hproj⟩
  have hstay : ∀ m k, (r' m).src.2 = true → m ≤ k → (r' k).src.2 = true := by
    intro m k hm hmk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hmk
    clear hmk
    induction t with
    | zero => exact hm
    | succ t ih =>
      rw [← Nat.add_assoc, ← hrun'.chain]
      exact (htrue _ ih).1
  have hex_true : ∃ n, (r' n).src.2 = true := ⟨i, hi_true⟩
  let j := Nat.find hex_true
  have hj_true : (r' j).src.2 = true := Nat.find_spec hex_true
  have hj_le : j ≤ i := Nat.find_min' hex_true hi_true
  have hj_pos : 0 < j := by
    by_contra h0
    have hj0 : j = 0 := by omega
    rw [hj0, hrun'.init] at hj_true
    cases hj_true
  have hbefore : ∀ m < j, (r' m).src.2 = false := by
    intro m hm
    have hnt := Nat.find_min hex_true hm
    cases h : (r' m).src.2
    · rfl
    · exact (hnt h).elim
  have hjump_j := hjump (j - 1) (hbefore (j - 1) (by omega))
    (by rw [hrun'.chain, Nat.sub_add_cancel hj_pos]; exact hj_true)
  choose vfn hvmem hveq using hproj
  let r : ωSequence (LabeledTransition Q α d) :=
    ⟨fun n ↦ ⟨(r' n).src.1, (r' n).sym, vfn n, (r' n).dst.1⟩⟩
  have hOrun : OmegaRun A.transitions A.init w r := by
    refine ⟨by simp [r, hrun'.init], fun n ↦ ?_, fun n ↦ hrun'.sym n, fun n ↦ hvmem n⟩
    simp [r, hrun'.chain n]
  refine ⟨r, hOrun, fun _ ↦ rfl, j, hj_pos, ?_, ?_⟩
  · have h1 : runState r j = (r (j - 1)).dst := by
      have := (hOrun.chain (j - 1)).symm
      simpa [Nat.sub_add_cancel hj_pos] using this
    rw [h1]
    exact hjump_j.1
  · have hzero : parikhImage (r'.extract j i) = 0 := by
      ext c
      rw [parikhImage_apply]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨m, hm, rfl⟩
      have hlt : m < i - j := by simpa [length_extract] using hm
      rw [get_extract hlt]
      have ht' := (htrue (j + m) (hstay j (j + m) hj_true (Nat.le_add_right _ _))).2
      simpa using congrFun ht' c
    have hsame : parikhImage (r.extract 0 j) = parikhImage (r'.extract 0 j) := by
      ext c
      rw [parikhImage_apply, parikhImage_apply]
      congr 1
      refine List.ext_getElem (by simp [length_extract]) fun m hm₁ hm₂ ↦ ?_
      have hlt : m < j := by simpa [length_extract] using hm₁
      simp only [List.getElem_map]
      rw [get_extract (by simpa [length_extract] using hlt),
        get_extract (by simpa [length_extract] using hlt), Nat.zero_add]
      exact congrFun (hveq m (hbefore m hlt)) c
    rw [hsame]
    have hsplit := parikhImage_extract_split r' (Nat.zero_le j) hj_le
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    exact hisum

/-- Lift a run `r` of `A` with accepting hit at `i ≥ 1` into `freezeCopyAutomaton`. -/
private lemma freezeCopy_lift_run {Q α : Type*} {d : ℕ}
    {A : ParikhAutomaton Q α d} {acceptCopy : Set Q}
    {w : ωSequence α} {r : ωSequence (LabeledTransition Q α d)}
    (hrun : OmegaRun A.transitions A.init w r) {i : ℕ} (hi : 0 < i)
    (hiacc : runState r i ∈ A.accept) :
    ∃ r', OmegaRun (freezeCopyAutomaton A acceptCopy).transitions (A.init, false) w r' ∧
      (∀ n, i ≤ n → runState r' n = (runState r n, true)) ∧
      (∀ n, i ≤ n → parikhImage (r'.extract 0 n) = parikhImage (r.extract 0 i)) := by
  let r' : ωSequence (LabeledTransition (Q × Bool) α d) :=
    ⟨fun n ↦
      if n < i - 1 then ⟨((r n).src, false), (r n).sym, (r n).vec, ((r n).dst, false)⟩
      else if n = i - 1 then ⟨((r n).src, false), (r n).sym, (r n).vec, ((r n).dst, true)⟩
      else ⟨((r n).src, true), (r n).sym, 0, ((r n).dst, true)⟩⟩
  have hr'_apply : ∀ n, r' n =
      if n < i - 1 then ⟨((r n).src, false), (r n).sym, (r n).vec, ((r n).dst, false)⟩
      else if n = i - 1 then ⟨((r n).src, false), (r n).sym, (r n).vec, ((r n).dst, true)⟩
      else ⟨((r n).src, true), (r n).sym, 0, ((r n).dst, true)⟩ := fun _ ↦ rfl
  have hrun' : OmegaRun (freezeCopyAutomaton A acceptCopy).transitions (A.init, false) w r' := by
    refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
    · rw [hr'_apply 0]; split_ifs <;> try omega
      · simp [hrun.init]
      · simp [hrun.init]
    · rw [hr'_apply n, hr'_apply (n + 1)]
      split_ifs <;> try omega
      · simp [hrun.chain n]
      · simp [hrun.chain n]
      · simp [hrun.chain n]
      · simp [hrun.chain n]
    · rw [hr'_apply n]; split_ifs <;> exact hrun.sym n
    · rw [hr'_apply n]
      split_ifs with h1 h2
      · exact Or.inl (Or.inl ⟨r n, hrun.mem n, rfl⟩)
      · refine Or.inr ⟨r n, ⟨hrun.mem n, ?_⟩, rfl⟩
        rw [hrun.chain n, h2, Nat.sub_add_cancel hi]
        exact hiacc
      · exact Or.inl (Or.inr ⟨r n, hrun.mem n, rfl⟩)
  have hsum_i : parikhImage (r'.extract 0 i) = parikhImage (r.extract 0 i) := by
    ext c
    rw [parikhImage_apply, parikhImage_apply]
    congr 1
    refine List.ext_getElem (by simp [length_extract]) fun m hm₁ hm₂ ↦ ?_
    have hlt : m < i := by simpa [length_extract] using hm₁
    simp only [List.getElem_map]
    rw [get_extract (by simpa [length_extract] using hlt),
      get_extract (by simpa [length_extract] using hlt), Nat.zero_add, hr'_apply m]
    split_ifs <;> try omega
    · rfl
    · rfl
  refine ⟨r', hrun', fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [runState_apply, hr'_apply n]
    split_ifs <;> try omega
    rfl
  · have hzero : parikhImage (r'.extract i n) = 0 := by
      ext c
      rw [parikhImage_apply]
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      rcases hx with ⟨t, ht, rfl⟩
      rw [List.mem_iff_getElem] at ht
      rcases ht with ⟨m, hm, rfl⟩
      have hlt : m < n - i := by simpa [length_extract] using hm
      rw [get_extract hlt, hr'_apply (i + m)]
      split_ifs <;> try omega
      rfl
    rw [parikhImage_extract_split r' (Nat.zero_le i) hn, hzero, add_zero, hsum_i]

/-- **Lemma 3.2 (inclusion)** (`lem:RPARPBA`, `main.tex:394-416`): `𝓛_RPA ⊆ 𝓛_RPBA`. -/
theorem isLRPBA_of_isLRPA {α : Type*} {L : ωLanguage α} (hL : IsLRPA L) : IsLRPBA L := by
  rw [isLRPA_iff] at hL
  rw [isLRPBA_iff]
  rcases hL with ⟨Q, hQfin, d, A, rfl⟩
  let A' := freezeCopyAutomaton A Set.univ
  refine ⟨Q × Bool, inferInstance, d, A', ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_rpbaLanguage_iff, ParikhAutomaton.mem_rpaLanguage_iff]
  simp_rw [ParikhAutomaton.rpbaAccepts_iff, ParikhAutomaton.rpaAccepts_iff]
  constructor
  · rintro ⟨r', hrun', ⟨i, _, hiacc, hisum⟩, _⟩
    rcases freezeCopy_extract_hit hrun' hiacc.1 hisum with ⟨r, hrun, _, j, hj, hjacc, hjsum⟩
    exact ⟨r, hrun, j, hj, hjacc, hjsum⟩
  · rintro ⟨r, hrun, i, hi, hiacc, hisum⟩
    rcases freezeCopy_lift_run (acceptCopy := Set.univ) hrun hi hiacc with ⟨r', hrun', hst, hsum⟩
    refine ⟨r', hrun', ⟨i, hi, ?_, (hsum i le_rfl).symm ▸ hisum⟩, ?_⟩
    · rw [hst i le_rfl]; exact ⟨rfl, trivial⟩
    · rw [Filter.frequently_atTop]
      intro N
      refine ⟨max N i, le_max_left N i, ?_⟩
      rw [hst (max N i) (le_max_right N i)]
      exact ⟨rfl, trivial⟩

/-- **Lemma 3.2** (`lem:RPARPBA`, `main.tex:394-416`): `𝓛_RPA ⊊ 𝓛_RPBA`. -/
theorem rpa_ssubset_rpba :
    (∀ {α : Type*} (L : ωLanguage α), IsLRPA L → IsLRPBA L) ∧
      ∃ L : ωLanguage (Fin 2), IsLRPBA L ∧ ¬ IsLRPA L := by
  refine ⟨fun _ h ↦ isLRPBA_of_isLRPA h, ?_⟩
  rcases exists_omegaRegular_not_rpa with ⟨L, hreg, hnot⟩
  exact ⟨L, isLRPBA_of_isOmegaRegular hreg, hnot⟩

/-- **Corollary 3.1** (`cor:LRPBAtoLPPBA`, `main.tex:419-422`): `𝓛_RPBA ⊆ 𝓛_PPBA`. -/
theorem isLPPBA_of_isLRPBA {α : Type*} {L : ωLanguage α} (hL : IsLRPBA L) : IsLPPBA L := by
  rw [isLRPBA_iff] at hL
  rw [isLPPBA_iff]
  rcases hL with ⟨Q, hQfin, d, A, rfl⟩
  let A' := freezeCopyAutomaton A A.accept
  refine ⟨Q × Bool, inferInstance, d, A', ?_⟩
  apply ωLanguage.mem_ext
  intro w
  rw [ParikhAutomaton.mem_ppbaLanguage_iff, ParikhAutomaton.mem_rpbaLanguage_iff]
  simp_rw [ParikhAutomaton.ppbaAccepts_iff, ParikhAutomaton.rpbaAccepts_iff]
  constructor
  · rintro ⟨r', hrun', hinf'⟩
    rcases (Filter.frequently_atTop.mp hinf') 1 with ⟨i, _, _, hiacc, hisum⟩
    rcases freezeCopy_extract_hit hrun' hiacc.1 hisum with ⟨r, hrun, hst, j, hj, hjacc, hjsum⟩
    refine ⟨r, hrun, ⟨j, hj, hjacc, hjsum⟩, hinf'.mono fun m hm ↦ ?_⟩
    rw [hst m]
    exact hm.2.1.2
  · rintro ⟨r, hrun, ⟨i, hi, hiacc, hisum⟩, hinf⟩
    rcases freezeCopy_lift_run (acceptCopy := A.accept) hrun hi hiacc with ⟨r', hrun', hst, hsum⟩
    refine ⟨r', hrun', ?_⟩
    rw [Filter.frequently_atTop] at hinf ⊢
    intro N
    rcases hinf (max N i) with ⟨j, hj, hjacc⟩
    have hji : i ≤ j := le_trans (le_max_right N i) hj
    refine ⟨j, le_trans (le_max_left N i) hj, by omega, ?_, (hsum j hji).symm ▸ hisum⟩
    rw [hst j hji]
    exact ⟨rfl, hjacc⟩

/-- **Lemma 3.3** (`lem:LRPBAstrict`, `main.tex:425-435`): there is an $\omega$-language that
is PPBA-recognizable but not RPBA-recognizable. Witnessed by
`L = { α ∈ {0, 1}^ω | |α[1, i]|₁ = |α[1, i]|₀ for infinitely many i }`. -/
theorem exists_ppba_not_rpba :
    ∃ L : ωLanguage (Fin 2), IsLPPBA L ∧ ¬ IsLRPBA L := by
  let L : ωLanguage (Fin 2) :=
    ⟨{ w | ∃ᶠ i in atTop, 0 < i ∧ (w.take i).count 1 = (w.take i).count 0 }⟩
  refine ⟨L, ?_, ?_⟩
  · rw [isLPPBA_iff]
    let A : ParikhAutomaton Unit (Fin 2) 2 := {
      init := ()
      transitions := {⟨(), 1, ![1, 0], ()⟩, ⟨(), 0, ![0, 1], ()⟩}
      finite_transitions := (Set.finite_singleton _).insert _
      accept := {()}
      target := { v | v 0 = v 1 }
      semilinear_target := isSemilinearSet_diag_nat
    }
    refine ⟨Unit, inferInstance, 2, A, ?_⟩
    apply ωLanguage.mem_ext
    intro w
    rw [ParikhAutomaton.mem_ppbaLanguage_iff]
    simp_rw [ParikhAutomaton.ppbaAccepts_iff]
    have hrun_count : ∀ r, OmegaRun A.transitions () w r → ∀ i,
        parikhImage (r.extract 0 i) 0 = (w.take i).count 1 ∧
        parikhImage (r.extract 0 i) 1 = (w.take i).count 0 := by
      intro r hrun i
      induction i with
      | zero => simp [extract_eq_nil]
      | succ i ih =>
        rw [parikhImage_extract_succ r 0 i (Nat.zero_le i), take_succ', List.count_append,
          List.count_append, Pi.add_apply, Pi.add_apply, ih.1, ih.2]
        have hm := hrun.mem i
        have hs := hrun.sym i
        simp only [A, mem_insert_iff, mem_singleton_iff] at hm
        rcases hm with h1 | h0
        · rw [h1] at hs; simp only at hs; rw [← hs, h1]; simp
        · rw [h0] at hs; simp only at hs; rw [← hs, h0]; simp
    constructor
    · rintro ⟨r, hrun, hinf⟩
      refine hinf.mono fun i hi ↦ ?_
      rcases hrun_count r hrun i with ⟨h1, h0⟩
      exact ⟨hi.1, h1.symm.trans (hi.2.2.trans h0)⟩
    · intro hinf
      let r : ωSequence (LabeledTransition Unit (Fin 2) 2) :=
        ⟨fun n ↦ if w n = 1 then ⟨(), 1, ![1, 0], ()⟩ else ⟨(), 0, ![0, 1], ()⟩⟩
      have hr_apply : ∀ n, r n =
          if w n = 1 then ⟨(), 1, ![1, 0], ()⟩ else ⟨(), 0, ![0, 1], ()⟩ := fun _ ↦ rfl
      have hOrun : OmegaRun A.transitions () w r := by
        have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
        refine ⟨rfl, fun _ ↦ rfl, fun n ↦ ?_, fun n ↦ ?_⟩
        · rw [hr_apply n]
          rcases hfin2 (w n) with h | h <;> simp [h]
        · rw [hr_apply n]
          rcases hfin2 (w n) with h | h <;> simp [h, A]
      refine ⟨r, hOrun, hinf.mono fun i hi ↦ ?_⟩
      rcases hrun_count r hOrun i with ⟨h1, h0⟩
      exact ⟨hi.1, rfl, h1.trans (hi.2.trans h0.symm)⟩
  · intro hlrpba
    rw [isLRPBA_iff] at hlrpba
    rcases hlrpba with ⟨Q, hQfin, d, A, hA⟩
    have : Nonempty Q := ⟨A.init⟩
    have hnpos : 0 < Nat.card Q := Nat.card_pos
    set n := Nat.card Q
    have hbal : ∀ t, ((alternatingBlocks n).take (2 * n * t)).count 1 =
        ((alternatingBlocks n).take (2 * n * t)).count 0 ∧
        ∀ r ≤ 2 * n,
          ((alternatingBlocks n).take (2 * n * t + r)).count 0 ≤
          ((alternatingBlocks n).take (2 * n * t + r)).count 1 := by
      intro t
      have hblock : ∀ t',
          ((alternatingBlocks n).extract (2 * n * t') (2 * n * (t' + 1))).count 1 = n ∧
          ((alternatingBlocks n).extract (2 * n * t') (2 * n * (t' + 1))).count 0 = n := by
        intro t'
        have hsucc : 2 * n * (t' + 1) = 2 * n * t' + 2 * n := by ring
        have hsplit : (alternatingBlocks n).extract (2 * n * t') (2 * n * (t' + 1)) =
            (alternatingBlocks n).extract (2 * n * t') (2 * n * t' + n) ++
            (alternatingBlocks n).extract (2 * n * t' + n) (2 * n * (t' + 1)) := by
          rw [append_extract_extract (by omega) (by omega)]
        have hall1 : ∀ x ∈ (alternatingBlocks n).extract (2 * n * t') (2 * n * t' + n),
            x = 1 := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hlt : j < n := by simp [length_extract] at hj; omega
          rw [get_extract (by simpa [length_extract] using hj)]
          simp [alternatingBlocks_apply, Nat.mod_eq_of_lt (show j < 2 * n by omega), hlt]
        have hall0 : ∀ x ∈ (alternatingBlocks n).extract (2 * n * t' + n) (2 * n * (t' + 1)),
            x = 0 := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hlt : j < n := by simp [length_extract] at hj; omega
          rw [get_extract (by simpa [length_extract] using hj)]
          simp only [alternatingBlocks_apply,
            show 2 * n * t' + n + j = 2 * n * t' + (n + j) by omega,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (show n + j < 2 * n by omega)]
          simp [not_lt.mpr (Nat.le_add_right n j)]
        have h1_1 : ((alternatingBlocks n).extract (2 * n * t') (2 * n * t' + n)).count 1 = n := by
          have := List.count_eq_length.mpr (fun b hb ↦ (hall1 b hb).symm)
          simp [this, length_extract]
        have h1_0 : ((alternatingBlocks n).extract (2 * n * t') (2 * n * t' + n)).count 0 = 0 := by
          rw [List.count_eq_zero]
          intro hm
          exact absurd (hall1 0 hm) (by decide)
        have h0_0 : ((alternatingBlocks n).extract (2 * n * t' + n) (2 * n * (t' + 1))).count 0 =
            n := by
          have := List.count_eq_length.mpr (fun b hb ↦ (hall0 b hb).symm)
          simp [this, length_extract]; omega
        have h0_1 : ((alternatingBlocks n).extract (2 * n * t' + n) (2 * n * (t' + 1))).count 1 =
            0 := by
          rw [List.count_eq_zero]
          intro hm
          exact absurd (hall0 1 hm) (by decide)
        rw [hsplit, List.count_append, List.count_append, h1_1, h0_1, h1_0, h0_0]
        exact ⟨add_zero n, zero_add n⟩
      have heq_t : ((alternatingBlocks n).take (2 * n * t)).count 1 =
          ((alternatingBlocks n).take (2 * n * t)).count 0 := by
        induction t with
        | zero => simp
        | succ t ih =>
          have hsucc : 2 * n * (t + 1) = 2 * n * t + 2 * n := by ring
          rw [← extract_eq_take, ← append_extract_extract (Nat.zero_le (2 * n * t)) (by omega),
            extract_eq_take, List.count_append, List.count_append, ih, (hblock t).1, (hblock t).2]
      refine ⟨heq_t, fun r hr ↦ ?_⟩
      rw [← extract_eq_take, ← append_extract_extract (Nat.zero_le (2 * n * t)) (by omega),
        extract_eq_take, List.count_append, List.count_append, heq_t]
      apply Nat.add_le_add_left
      rcases le_or_gt r n with hrn | hrn
      · have hall1 : ∀ x ∈ (alternatingBlocks n).extract (2 * n * t) (2 * n * t + r), x = 1 := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hlt : j < r := by simp [length_extract] at hj; omega
          rw [get_extract (by simpa [length_extract] using hj)]
          simp [alternatingBlocks_apply, Nat.mod_eq_of_lt (show j < 2 * n by omega),
            show j < n by omega]
        have h0 : ((alternatingBlocks n).extract (2 * n * t) (2 * n * t + r)).count 0 = 0 := by
          rw [List.count_eq_zero]; intro hm; exact absurd (hall1 0 hm) (by decide)
        rw [h0]; exact Nat.zero_le _
      · have hsplit : (alternatingBlocks n).extract (2 * n * t) (2 * n * t + r) =
            (alternatingBlocks n).extract (2 * n * t) (2 * n * t + n) ++
            (alternatingBlocks n).extract (2 * n * t + n) (2 * n * t + r) :=
          (append_extract_extract (by omega) (by omega)).symm
        rw [hsplit, List.count_append, List.count_append]
        have hall1 : ∀ x ∈ (alternatingBlocks n).extract (2 * n * t) (2 * n * t + n), x = 1 := by
          intro x hx
          rw [List.mem_iff_getElem] at hx
          rcases hx with ⟨j, hj, rfl⟩
          have hlt : j < n := by simp [length_extract] at hj; omega
          rw [get_extract (by simpa [length_extract] using hj)]
          simp [alternatingBlocks_apply, Nat.mod_eq_of_lt (show j < 2 * n by omega), hlt]
        have h1_1 : ((alternatingBlocks n).extract (2 * n * t) (2 * n * t + n)).count 1 = n := by
          have := List.count_eq_length.mpr (fun b hb ↦ (hall1 b hb).symm)
          simp [this, length_extract]
        have h1_0 : ((alternatingBlocks n).extract (2 * n * t) (2 * n * t + n)).count 0 = 0 := by
          rw [List.count_eq_zero]; intro hm; exact absurd (hall1 0 hm) (by decide)
        have hle2 : ((alternatingBlocks n).extract (2 * n * t + n) (2 * n * t + r)).count 0 ≤
            r - n := by
          calc _ ≤ ((alternatingBlocks n).extract (2 * n * t + n) (2 * n * t + r)).length :=
                List.count_le_length
            _ = r - n := by simp [length_extract]; omega
        omega
    have hge_all : ∀ m,
        ((alternatingBlocks n).take m).count 0 ≤ ((alternatingBlocks n).take m).count 1 := by
      intro m
      have hdiv : 2 * n * (m / (2 * n)) + m % (2 * n) = m := Nat.div_add_mod m (2 * n)
      have hlt : m % (2 * n) ≤ 2 * n := le_of_lt (Nat.mod_lt m (by omega))
      simpa [hdiv] using (hbal (m / (2 * n))).2 (m % (2 * n)) hlt
    have hαmem : alternatingBlocks n ∈ L := by
      change ∃ᶠ i in atTop, 0 < i ∧
        ((alternatingBlocks n).take i).count 1 = ((alternatingBlocks n).take i).count 0
      rw [Filter.frequently_atTop]
      intro N
      refine ⟨2 * n * (N + 1), by nlinarith, by nlinarith, (hbal (N + 1)).1⟩
    rw [← hA, ParikhAutomaton.mem_rpbaLanguage_iff] at hαmem
    rcases hαmem with ⟨r, hrun, hrpba⟩
    rw [ParikhAutomaton.rpbaAccepts_iff] at hrpba
    rcases hrpba with ⟨⟨k, hkpos, hkacc, hksum⟩, hinf⟩
    have hstart : k ≤ 2 * n * k := by nlinarith
    rcases exists_cycle_in_window r (2 * n * k) with ⟨c, d', hsc, hcd, hdle, hceq⟩
    let w' := insertCycle (alternatingBlocks n) c d'
    let r' := insertCycle r c d'
    have hrun' : OmegaRun A.transitions A.init w' r' := insertCycle_omegaRun hrun hcd hceq
    have hrpba' : A.rpbaAccepts r' := by
      rw [ParikhAutomaton.rpbaAccepts_iff]
      refine ⟨⟨k, hkpos, ?_, ?_⟩, ?_⟩
      · have hkd : k < d' := by omega
        simpa [r', runState_apply, insertCycle_apply, hkd] using hkacc
      · have hex : r'.extract 0 k = r.extract 0 k := by
          refine List.ext_getElem (by simp [length_extract]) fun m hm₁ hm₂ ↦ ?_
          have hlt : m < k := by simpa [length_extract] using hm₁
          rw [get_extract (by simpa [length_extract] using hm₁),
            get_extract (by simpa [length_extract] using hm₂), Nat.zero_add]
          simp [r', insertCycle_apply, show m < d' by omega]
        rw [hex]
        exact hksum
      · rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        rcases hinf (max N d') with ⟨j, hj, hjacc⟩
        refine ⟨j + (d' - c), by omega, ?_⟩
        have hnotlt : ¬ j + (d' - c) < d' := by omega
        simpa [r', runState_apply, insertCycle_apply, hnotlt] using hjacc
    have hw'mem : w' ∈ L := by
      rw [← hA, ParikhAutomaton.mem_rpbaLanguage_iff]
      exact ⟨r', hrun', hrpba'⟩
    rcases (Filter.frequently_atTop.mp hw'mem) d' with ⟨m, hdm, _, hmeq⟩
    have hw'_split : w'.take m =
        (alternatingBlocks n).extract 0 d' ++
        (alternatingBlocks n).extract c (m - (d' - c)) := by
      rw [← extract_eq_take, ← append_extract_extract (Nat.zero_le d') hdm]
      congr 1
      · refine List.ext_getElem (by simp [length_extract]) fun j hj₁ hj₂ ↦ ?_
        have hlt : j < d' := by simpa [length_extract] using hj₁
        rw [get_extract (by simpa [length_extract] using hj₁),
          get_extract (by simpa [length_extract] using hj₂), Nat.zero_add]
        simp [w', insertCycle_apply, hlt]
      · refine List.ext_getElem (by simp [length_extract]; omega) fun j hj₁ hj₂ ↦ ?_
        have hlt : j < m - d' := by simpa [length_extract] using hj₁
        rw [get_extract (by simpa [length_extract] using hj₁),
          get_extract (by simpa [length_extract] using hj₂)]
        have hnotlt : ¬ d' + j < d' := by omega
        simp only [w', insertCycle_apply, hnotlt, ↓reduceIte]
        congr 1; omega
    have hcount_add : ∀ b : Fin 2,
        (w'.take m).count b =
          ((alternatingBlocks n).take (m - (d' - c))).count b +
          ((alternatingBlocks n).extract c d').count b := by
      intro b
      rw [hw'_split, List.count_append,
        ← append_extract_extract (Nat.zero_le c) (le_of_lt hcd), List.count_append]
      have hjoin : ((alternatingBlocks n).extract 0 c).count b +
          ((alternatingBlocks n).extract c (m - (d' - c))).count b =
          ((alternatingBlocks n).take (m - (d' - c))).count b := by
        rw [← List.count_append, append_extract_extract (Nat.zero_le c) (by omega),
          extract_eq_take]
      omega
    have hall1_cd : ∀ x ∈ (alternatingBlocks n).extract c d', x = 1 := by
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      have hlt : j < d' - c := by simpa [length_extract] using hj
      rw [get_extract (by simpa [length_extract] using hj)]
      have hsub : c + j = 2 * n * k + (c + j - 2 * n * k) := by omega
      have hrem : c + j - 2 * n * k < n := by omega
      rw [hsub]
      simp [alternatingBlocks_apply,
        Nat.mod_eq_of_lt (show c + j - 2 * n * k < 2 * n by omega), hrem]
    have hcd1 : ((alternatingBlocks n).extract c d').count 1 = d' - c := by
      have := List.count_eq_length.mpr (fun b hb ↦ (hall1_cd b hb).symm)
      simp [this, length_extract]
    have hcd0 : ((alternatingBlocks n).extract c d').count 0 = 0 := by
      rw [List.count_eq_zero]
      intro hm
      exact absurd (hall1_cd 0 hm) (by decide)
    have h1 := hcount_add 1
    have h0 := hcount_add 0
    have hge := hge_all (m - (d' - c))
    omega

end Papers.arxiv_2302_04087
