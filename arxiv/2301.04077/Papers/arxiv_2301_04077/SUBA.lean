module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nevin George, "ALMA: Automata Learner using
   Modulo 2 Multiplicity Automata", arXiv:2301.04077, https://arxiv.org/abs/2301.04077. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.NA.Basic
public import CslibFrontier.Computability.Automata.Weighted.Rep
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2301_04077.Defs
public import Papers.arxiv_2301_04077.M2MA
import Cslib.Foundations.Data.OmegaSequence.InfOcc
import Cslib.Foundations.Data.OmegaSequence.Init
import Cslib.Foundations.Semantics.LTS.Basic
import Cslib.Foundations.Semantics.LTS.Execution
import Cslib.Foundations.Semantics.LTS.OmegaExecution
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# SUBA-to-UFA and UFA-to-M2MA Conversions (Section 4.4)

This module formalizes the two-stage reduction in Section 4.4 (`main.tex:232-234`) of
Nevin George, *ALMA: Automata Learner using Modulo 2 Multiplicity Automata* (`arXiv:2301.04077`),
following Bousquet–Löding (2010) and Angluin et al. (2020):

1. Converting an `n`-state strongly unambiguous Büchi automaton (SUBA) `B` into an equivalent
   unambiguous finite automaton (UFA) `subaToUFA B` of exact size `2 n^2 + n` accepting
   `L_$(B) = dollarLanguage (ωAcceptor.language B)`.
2. Converting any finite NFA/UFA `A` of size `m` into an M2MA `ufaToM2MA A` of the same size `m`
   counting accepting runs modulo `2`, which accepts the exact same language whenever `A` is a UFA.
3. Composing the two conversions to obtain `subaToM2MA B`, an M2MA of dimension `2 n^2 + n`
   representing `L_$(B)`.

## Main definitions

* `subaToUFA`: the `(2 n^2 + n)`-state NFA on `Option Sym` built from a Büchi automaton `B`.
* `ufaToM2MA`: the `ZMod 2` multiplicity automaton obtained from the indicator vectors and
  transition adjacency matrices of an NFA `A`.
* `subaToM2MA`: the composed `(2 n^2 + n)`-dimensional M2MA for a SUBA `B`.
* `nondetSUBAWitness`: a concrete non-deterministic 2-state SUBA accepting `a^+ b^ω` (yielding a
  10-state UFA/M2MA).

## Main results

* `subaToUFA_state_card`: `Fintype.card (Q ⊕ (Q × Q × Bool)) = 2 * n^2 + n`.
* `subaToUFA_language_eq`: for every SUBA `B`, `Acceptor.language (subaToUFA B) = L_$(B)`.
* `subaToUFA_isUFA`: for every SUBA `B`, `subaToUFA B` is unambiguous (`IsUFA`).
* `ufaToM2MA_series_eq_card_mod_two`: for any finite NFA `A`, `(ufaToM2MA A).series w` is the
  number of accepting runs of `A` on `w` modulo `2`.
* `ufaToM2MA_language_eq`: for every finite UFA `A`, `m2maLanguage (ufaToM2MA A) = language A`.
* `subaToM2MA_language_eq`: for every finite SUBA `B`, `m2maLanguage (subaToM2MA B) = L_$(B)`.
-/

public section

namespace Papers.arxiv_2301_04077

open Cslib Cslib.Automata Cslib.Automata.Weighted Filter Matrix

/-! ### Stage 1: SUBA to UFA Conversion (`2 n^2 + n` states, `main.tex:233`) -/

section SUBAToUFA

variable {Q Sym : Type*}

/-- State space of the `(2 n^2 + n)`-state UFA constructed from an `n`-state SUBA
(`main.tex:233`). -/
abbrev SUBAUFAState (Q : Type*) := Q ⊕ (Q × Q × Bool)

/-- Exact state-count formula `2 n^2 + n` for the SUBA-to-UFA construction (`main.tex:233`). -/
theorem subaToUFA_state_card [Fintype Q] :
    Fintype.card (SUBAUFAState Q) = 2 * (Fintype.card Q) ^ 2 + Fintype.card Q := by
  simp only [SUBAUFAState, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  ring

/-- The Bousquet–Löding / Angluin et al. UFA construction from a Büchi automaton `B` over
alphabet `Option Sym` (`none` = `$`, `some a` = `a`) (`main.tex:233`). -/
noncomputable def subaToUFA (B : NA.Buchi Q Sym) : NA.FinAcc (SUBAUFAState Q) (Option Sym) := by
  classical
  exact
    { Tr := fun s a s' =>
        match s, a, s' with
        | Sum.inl q, some c, Sum.inl q' => B.Tr q c q'
        | Sum.inl q, none, Sum.inr (q₀, q', b) => q₀ = q ∧ q' = q ∧ b = false
        | Sum.inr (q₀, q, b), some c, Sum.inr (q₀', q', b') =>
            q₀' = q₀ ∧ B.Tr q c q' ∧ b' = (b || decide (q' ∈ B.accept))
        | _, _, _ => False
      start := Sum.inl '' B.start
      accept := { s | ∃ q, s = Sum.inr (q, q, true) } }

/-- Track whether a finite state list visits `B.accept` after its starting index `0`, starting
from an initial flag `b`. -/
private noncomputable def seenFlag (B : NA.Buchi Q Sym) (b : Bool) : List Q → Bool
  | [] => b
  | q :: qs => by
      classical
      exact seenFlag B (b || decide (q ∈ B.accept)) qs

/-- Build the `Sum.inr` state trajectory along a `B`-execution starting from flag `b`. -/
private noncomputable def buildInrStates (B : NA.Buchi Q Sym) (q₀ : Q) (b : Bool) :
    List Q → List (SUBAUFAState Q)
  | [] => []
  | [q] => [Sum.inr (q₀, q, b)]
  | q :: q' :: qs => by
      classical
      exact Sum.inr (q₀, q, b) :: buildInrStates B q₀ (b || decide (q' ∈ B.accept)) (q' :: qs)

private theorem seenFlag_eq_true_iff (B : NA.Buchi Q Sym) (b : Bool) (qs : List Q) :
    seenFlag B b qs = true ↔ b = true ∨ ∃ q ∈ qs, q ∈ B.accept := by
  induction qs generalizing b with
  | nil => simp [seenFlag]
  | cons q qs ih =>
    simp only [seenFlag, ih, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ((hb | hq) | ⟨r, hr, hacc⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨q, Or.inl rfl, hq⟩
      · exact Or.inr ⟨r, Or.inr hr, hacc⟩
    · rintro (hb | ⟨r, rfl | hr, hacc⟩)
      · exact Or.inl (Or.inl hb)
      · exact Or.inl (Or.inr hacc)
      · exact Or.inr ⟨r, hr, hacc⟩

/-- Phase-1 executions of `subaToUFA B` on `u.map some` stay in `Sum.inl` and correspond 1-to-1
with executions of `B` on `u`. -/
private theorem subaToUFA_inl_exec_of_exec (B : NA.Buchi Q Sym) {q₀ q : Q} {u : List Sym}
    {ss : List Q} (hex : B.Execution q₀ u q ss) :
    (subaToUFA B).Execution (Sum.inl q₀) (u.map some) (Sum.inl q) (ss.map Sum.inl) := by
  induction hex with
  | refl s => exact LTS.Execution.refl (Sum.inl s)
  | stepL htr _ ih =>
    exact LTS.Execution.stepL (by simpa [subaToUFA] using htr) ih

/-- Phase-2 executions of `subaToUFA B` on `v.map some` stay in `Sum.inr` with deterministic
`Bool` tracking. -/
private theorem subaToUFA_inr_exec_of_exec (B : NA.Buchi Q Sym) (q₀ : Q) (b : Bool)
    {q q' : Q} {v : List Sym} {ss : List Q} (hex : B.Execution q v q' ss) :
    (subaToUFA B).Execution (Sum.inr (q₀, q, b)) (v.map some)
      (Sum.inr (q₀, q', seenFlag B b ss.tail)) (buildInrStates B q₀ b ss) := by
  classical
  induction hex generalizing b with
  | refl s =>
    simp only [List.map_nil, List.tail_cons, seenFlag, buildInrStates]
    exact LTS.Execution.refl (Sum.inr (q₀, s, b))
  | @stepL p p' r c w ss' htr hex' ih =>
    have hss_ne : ss' ≠ [] := hex'.ss_ne_nil
    obtain ⟨t, ts, hss'⟩ := List.exists_cons_of_ne_nil hss_ne
    have ht : t = p' := by
      simpa [hss'] using hex'.head
    subst ht
    rw [hss'] at hex' ih ⊢
    simp only [List.map_cons, List.tail_cons, seenFlag, buildInrStates]
    have hstep : (subaToUFA B).Tr (Sum.inr (q₀, p, b)) (some c)
        (Sum.inr (q₀, t, b || decide (t ∈ B.accept))) := by
      exact ⟨rfl, htr, rfl⟩
    exact LTS.Execution.stepL hstep (ih (b || decide (t ∈ B.accept)))

/-- Every execution of `subaToUFA B` starting in `Sum.inr` reads only `some`-letters, preserves
the remembered anchor `q₀`, projects to a `B`-execution, and follows `buildInrStates`. -/
private theorem subaToUFA_inr_exec_decompose (B : NA.Buchi Q Sym) {q₀ q : Q} {b : Bool}
    {w : List (Option Sym)} {sf : SUBAUFAState Q} {ss : List (SUBAUFAState Q)}
    (hex : (subaToUFA B).Execution (Sum.inr (q₀, q, b)) w sf ss) :
    ∃ (v : List Sym) (q' : Q) (qs : List Q),
      w = v.map some ∧
      sf = Sum.inr (q₀, q', seenFlag B b qs.tail) ∧
      B.Execution q v q' qs ∧
      ss = buildInrStates B q₀ b qs := by
  classical
  generalize hs : (Sum.inr (q₀, q, b) : SUBAUFAState Q) = s₀ at hex
  induction hex generalizing q₀ q b with
  | refl s =>
    subst hs
    exact ⟨[], q, [q], rfl, rfl, LTS.Execution.refl q, rfl⟩
  | @stepL s₁ s₂ sf' a w' ss' htr hex' ih =>
    subst hs
    cases a with
    | none => simp [subaToUFA] at htr
    | some c =>
      cases s₂ with
      | inl _ => simp [subaToUFA] at htr
      | inr p =>
        rcases p with ⟨q₀', q₂, b₂⟩
        obtain ⟨rfl, hBtr, rfl⟩ : q₀' = q₀ ∧ B.Tr q c q₂ ∧ b₂ = (b || decide (q₂ ∈ B.accept)) := by
          simpa [subaToUFA] using htr
        obtain ⟨v, q', qs, rfl, rfl, hBex, rfl⟩ := ih rfl
        have hqs_ne : qs ≠ [] := hBex.ss_ne_nil
        obtain ⟨t, ts, hqs⟩ := List.exists_cons_of_ne_nil hqs_ne
        have ht : t = q₂ := by
          simpa [hqs] using hBex.head
        subst ht
        rw [hqs] at hBex ⊢
        refine ⟨c :: v, q', q :: t :: ts, rfl, ?_, LTS.Execution.stepL hBtr hBex, ?_⟩
        · simp [seenFlag]
        · simp [buildInrStates]

/-- Every execution of `subaToUFA B` from `Sum.inl qI` to `Sum.inr (q₀, qf, true)` decomposes
uniquely as `u $ v` (`v ≠ []`) with `u`-execution `qI → q₀` and `v`-execution `q₀ → qf` visiting
`B.accept` after index `0`. -/
private theorem subaToUFA_exec_inl_to_inr (B : NA.Buchi Q Sym) {qI q₀ qf : Q}
    {w : List (Option Sym)} {ss : List (SUBAUFAState Q)}
    (hex : (subaToUFA B).Execution (Sum.inl qI) w (Sum.inr (q₀, qf, true)) ss) :
    ∃ (u v : List Sym) (qsU qsV : List Q),
      w = dollarWord u v ∧
      v ≠ [] ∧
      B.Execution qI u q₀ qsU ∧
      B.Execution q₀ v qf qsV ∧
      (∃ r ∈ qsV.tail, r ∈ B.accept) ∧
      ss = qsU.map Sum.inl ++ buildInrStates B q₀ false qsV := by
  generalize hs : (Sum.inl qI : SUBAUFAState Q) = s₀ at hex
  generalize ht : (Sum.inr (q₀, qf, true) : SUBAUFAState Q) = sf at hex
  induction hex generalizing qI with
  | refl s =>
    rw [← hs] at ht
    cases ht
  | @stepL s₁ s₂ sf' a w' ss' htr hex' ih =>
    subst hs
    subst ht
    cases a with
    | none =>
      cases s₂ with
      | inl _ => simp [subaToUFA] at htr
      | inr p =>
        rcases p with ⟨q₁, q₂, b₂⟩
        obtain ⟨hq1, hq2, hb2⟩ : q₁ = qI ∧ q₂ = qI ∧ b₂ = false := by
          simpa [subaToUFA] using htr
        rw [hq1, hq2, hb2] at hex'
        obtain ⟨v, q', qsV, rfl, hsf, hBexV, rfl⟩ := subaToUFA_inr_exec_decompose B hex'
        have hpair : (qI, q', seenFlag B false qsV.tail) = (q₀, qf, true) :=
          Sum.inr.inj hsf.symm
        obtain ⟨hq0, hrest⟩ := Prod.mk.inj hpair
        obtain ⟨hqf, htrue⟩ := Prod.mk.inj hrest
        subst hq0; subst hqf
        have hacc : ∃ r ∈ qsV.tail, r ∈ B.accept := by
          simpa using (seenFlag_eq_true_iff B false qsV.tail).mp htrue
        have hvne : v ≠ [] := by
          intro hnil
          subst hnil
          cases hBexV
          simp at hacc
        exact ⟨[], v, [qI], qsV, (dollarWord_nil v).symm, hvne, LTS.Execution.refl qI, hBexV,
          hacc, rfl⟩
    | some c =>
      cases s₂ with
      | inr _ => simp [subaToUFA] at htr
      | inl q₂ =>
        have hBtr : B.Tr qI c q₂ := by simpa [subaToUFA] using htr
        obtain ⟨u, v, qsU, qsV, rfl, hvne, hBexU, hBexV, hacc, rfl⟩ := ih rfl rfl
        exact ⟨c :: u, v, qI :: qsU, qsV, (dollarWord_cons c u v).symm, hvne,
          LTS.Execution.stepL hBtr hBexU, hBexV, hacc, rfl⟩

/-- Glue a finite `u`-execution `qI → q` and a `v`-loop `q → q` (`v ≠ []`) visiting `B.accept`
into an accepting infinite run of `B` on `ultimatelyPeriodic u v hv`. -/
private def gluePeriodicRun (qsU qsV : List Q) (u v : List Sym) (hv : v ≠ [])
    (hU : qsU.length = u.length + 1) (hV : qsV.length = v.length + 1) : ωSequence Q :=
  ⟨fun n =>
    if h : n < u.length then qsU[n]'(by omega)
    else qsV[(n - u.length) % v.length]'(by
      have hpos : 0 < v.length := List.length_pos_iff.mpr hv
      have hmod := Nat.mod_lt (n - u.length) hpos
      omega)⟩

private theorem gluePeriodicRun_accepting (B : NA.Buchi Q Sym) {qI q : Q} {u v : List Sym}
    (hv : v ≠ []) {qsU qsV : List Q}
    (hqI : qI ∈ B.start)
    (hU : B.Execution qI u q qsU) (hV : B.Execution q v q qsV)
    (hacc : ∃ r ∈ qsV.tail, r ∈ B.accept) :
    Buchi.IsAcceptingRun B (ultimatelyPeriodic u v hv)
      (gluePeriodicRun qsU qsV u v hv hU.length hV.length) := by
  rw [Buchi.isAcceptingRun_iff]
  have hpos : 0 < v.length := List.length_pos_iff.mpr hv
  have hlenU := hU.length
  have hlenV := hV.length
  set ss := gluePeriodicRun qsU qsV u v hv hlenU hlenV
  have hss_u : ss u.length = q := by
    have hlt : ¬ u.length < u.length := Nat.lt_irrefl _
    simp only [ss, gluePeriodicRun, ωSequence.get_fun, hlt, ↓reduceDIte, Nat.sub_self,
      Nat.zero_mod]
    exact hV.start
  have hstart : ss 0 ∈ B.start := by
    by_cases hu : 0 < u.length
    · simp only [ss, gluePeriodicRun, ωSequence.get_fun, hu, ↓reduceDIte]
      rw [hU.start]
      exact hqI
    · have hu0 : u.length = 0 := by omega
      have hunil : u = [] := List.length_eq_zero_iff.mp hu0
      subst hunil
      cases hU
      have hss0 : ss 0 = qI := hss_u
      rw [hss0]
      exact hqI
  have htrans : B.OmegaExecution ss (ultimatelyPeriodic u v hv) := by
    intro n
    by_cases hn : n < u.length
    · rw [ultimatelyPeriodic_get_lt u v hv hn]
      have hleft : ss n = qsU[n]'(by omega) := by
        simp [ss, gluePeriodicRun, hn]
      rw [hleft]
      by_cases hsucc : n + 1 < u.length
      · have hright : ss (n + 1) = qsU[n + 1]'(by omega) := by
          simp [ss, gluePeriodicRun, hsucc]
        rw [hright]
        exact hU.trans n hn
      · have heq : n + 1 = u.length := by omega
        have hright : ss (n + 1) = q := heq ▸ hss_u
        rw [hright]
        have hlast : qsU[n + 1]'(by omega) = q := by
          simpa [heq] using hU.last'
        rw [← hlast]
        exact hU.trans n hn
    · have hge : u.length ≤ n := Nat.le_of_not_lt hn
      have hge1 : u.length ≤ n + 1 := by omega
      rw [ultimatelyPeriodic_get_ge u v hv hge]
      have hleft : ss n = qsV[(n - u.length) % v.length]'(by
          have := Nat.mod_lt (n - u.length) hpos; omega) := by
        simp [ss, gluePeriodicRun, hn]
      rw [hleft]
      set r := (n - u.length) % v.length
      have hr : r < v.length := Nat.mod_lt _ hpos
      have hsub1 : n + 1 - u.length = (n - u.length) + 1 := by omega
      by_cases hr1 : r + 1 < v.length
      · have hmod1 : (n + 1 - u.length) % v.length = r + 1 := by
          rw [hsub1, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < v.length by omega)]
          exact Nat.mod_eq_of_lt hr1
        have hright : ss (n + 1) = qsV[r + 1]'(by omega) := by
          have hnot1 : ¬ n + 1 < u.length := Nat.not_lt.mpr hge1
          simp [ss, gluePeriodicRun, hnot1, hmod1]
        rw [hright]
        exact hV.trans r hr
      · have hreq : r + 1 = v.length := by omega
        have hmod1 : (n + 1 - u.length) % v.length = 0 := by
          rw [hsub1, Nat.add_mod]
          change (r + 1 % v.length) % v.length = 0
          by_cases hv1 : v.length = 1
          · simp [hv1, Nat.mod_one]
          · rw [Nat.mod_eq_of_lt (show 1 < v.length by omega), hreq, Nat.mod_self]
        have hright : ss (n + 1) = q := by
          have hnot1 : ¬ n + 1 < u.length := Nat.not_lt.mpr hge1
          simp only [ss, gluePeriodicRun, ωSequence.get_fun, hnot1, ↓reduceDIte, hmod1]
          exact hV.start
        rw [hright]
        have hlast : qsV[r + 1]'(by omega) = q := by
          simpa [hreq] using hV.last'
        rw [← hlast]
        exact hV.trans r hr
  have hinf : ∃ᶠ k in atTop, ss k ∈ B.accept := by
    obtain ⟨r, hr_tail, hr_acc⟩ := hacc
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hr_tail
    have hi_len : i < v.length := by
      have htl : qsV.tail.length = v.length := by simp [hlenV]
      omega
    have hqsV_i : qsV[i + 1]'(by omega) = r := by
      simpa [List.getElem_tail] using hget
    have hex_j : ∃ j, ∃ (_ : j < v.length), qsV[j]'(by omega) ∈ B.accept := by
      by_cases hi1 : i + 1 < v.length
      · exact ⟨i + 1, hi1, hqsV_i.symm ▸ hr_acc⟩
      · have heq : i + 1 = v.length := by omega
        have hq_acc : q ∈ B.accept := by
          have hlast := hV.last'
          have hidx : qsV[v.length]'(by omega) = qsV[i + 1]'(by omega) := by congr 1; omega
          rw [← hlast, hidx, hqsV_i]
          exact hr_acc
        exact ⟨0, hpos, hV.start.symm ▸ hq_acc⟩
    obtain ⟨j, hj, hj_acc⟩ := hex_j
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨u.length + N * v.length + j, ?_, ?_⟩
    · have hN : N ≤ N * v.length := Nat.le_mul_of_pos_right N hpos
      omega
    · have hnot : ¬ (u.length + N * v.length + j) < u.length := by omega
      have hsub : u.length + N * v.length + j - u.length = j + N * v.length := by omega
      have hmod : (j + N * v.length) % v.length = j := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      simp only [ss, gluePeriodicRun, ωSequence.get_fun, hnot, ↓reduceDIte, hsub, hmod]
      exact hj_acc
  exact ⟨⟨hstart, htrans⟩, hinf⟩

/-- **SUBA-to-UFA language theorem** (`main.tex:233`): for every SUBA `B`, `subaToUFA B` accepts
the exact `$L_\$$` language `dollarLanguage (ωAcceptor.language B)`. -/
theorem subaToUFA_language_eq {B : NA.Buchi Q Sym} (hSUBA : IsSUBA B) :
    Acceptor.language (subaToUFA B) = dollarLanguage (ωAcceptor.language B) := by
  ext w
  rw [finAcc_mem_language_iff_exists_isAcceptingRun, mem_dollarLanguage_iff]
  constructor
  · rintro ⟨ss, hss⟩
    rw [FinAcc.isAcceptingRun_iff] at hss
    obtain ⟨s₀, hs₀, sf, hsf, hex⟩ := hss
    obtain ⟨qI, hqI, rfl⟩ := hs₀
    obtain ⟨q₀, rfl⟩ := hsf
    obtain ⟨u, v, qsU, qsV, rfl, hvne, hU, hV, hacc, _⟩ := subaToUFA_exec_inl_to_inr B hex
    have hrun := (Buchi.isAcceptingRun_iff _ _ _).mp
      (gluePeriodicRun_accepting B hvne hqI hU hV hacc)
    exact ⟨u, v, hvne, rfl, _, hrun⟩
  · rintro ⟨u, v, hvne, rfl, ss, hrun, hinf⟩
    have hpos : 0 < v.length := List.length_pos_iff.mpr hvne
    let ss₁ : ωSequence Q := ss.drop u.length
    let ss₂ : ωSequence Q := ss.drop (u.length + v.length)
    have hfinal_drop : ∀ k, Buchi.IsFinalRun B ((ultimatelyPeriodic u v hvne).drop k)
        (ss.drop k) := by
      intro k
      rw [Buchi.isFinalRun_iff]
      refine ⟨?_, ?_⟩
      · intro n
        simpa [ωSequence.get_drop, Nat.add_assoc] using hrun.trans (k + n)
      · rw [Filter.frequently_atTop] at hinf ⊢
        intro N
        obtain ⟨m, hm, hm_acc⟩ := hinf (k + N)
        refine ⟨m - k, by omega, ?_⟩
        simpa [ωSequence.get_drop, Nat.add_sub_of_le (by omega : k ≤ m)] using hm_acc
    have hf₁ : Buchi.IsFinalRun B (ultimatelyPeriodic [] v hvne) ss₁ := by
      simpa [ss₁, ultimatelyPeriodic_drop_prefix u v hvne] using hfinal_drop u.length
    have hf₂ : Buchi.IsFinalRun B (ultimatelyPeriodic [] v hvne) ss₂ := by
      have hdrop : (ultimatelyPeriodic u v hvne).drop (u.length + v.length) =
          ultimatelyPeriodic [] v hvne := by
        simpa using ultimatelyPeriodic_drop_prefix_add_mul u v hvne 1
      simpa [ss₂, hdrop] using hfinal_drop (u.length + v.length)
    have heq_ss : ss₁ = ss₂ := (isSUBA_iff B).mp hSUBA _ ss₁ ss₂ hf₁ hf₂
    have hper : ∀ t, ss₁ (t + v.length) = ss₁ t := by
      intro t
      have h := congrFun (congrArg DFunLike.coe heq_ss) t
      simpa [ss₁, ss₂, ωSequence.get_drop, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        using h.symm
    have hper_mod : ∀ t, ss₁ t = ss₁ (t % v.length) := by
      intro t
      have hdiv : ∀ q r, ss₁ (r + q * v.length) = ss₁ r := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
      have h := hdiv (t / v.length) (t % v.length)
      rw [Nat.mul_comm, Nat.mod_add_div] at h
      exact h
    have hf₁' := (Buchi.isFinalRun_iff _ _ _).mp hf₁
    have hU_raw := hrun.trans.extract_execution (Nat.zero_le u.length)
    rw [ultimatelyPeriodic_extract_prefix u v hvne] at hU_raw
    have hV_raw := hf₁'.1.extract_execution (Nat.zero_le v.length)
    rw [ultimatelyPeriodic_extract_period v hvne] at hV_raw
    have hq_eq : ss₁ v.length = ss u.length := by
      have h := hper 0
      simpa [ss₁] using h
    have hV : B.Execution (ss u.length) v (ss u.length) (ss₁.extract 0 (v.length + 1)) := by
      simpa [ss₁, hq_eq] using hV_raw
    have hacc_tail : ∃ r ∈ (ss₁.extract 0 (v.length + 1)).tail, r ∈ B.accept := by
      obtain ⟨m, _, hm_acc⟩ := Filter.frequently_atTop.mp hf₁'.2 0
      rw [hper_mod m] at hm_acc
      set r0 := m % v.length
      have hr0 : r0 < v.length := Nat.mod_lt m hpos
      by_cases hr0_zero : r0 = 0
      · refine ⟨ss₁ v.length, ?_, ?_⟩
        · rw [List.mem_iff_getElem]
          refine ⟨v.length - 1, by simp [ωSequence.length_extract]; omega, ?_⟩
          have hlt : v.length < v.length + 1 - 0 := by omega
          simp [List.getElem_tail, show v.length - 1 + 1 = v.length by omega,
            ωSequence.get_extract hlt]
        · have : ss₁ v.length = ss₁ 0 := by simpa using hper 0
          rw [this]
          exact hr0_zero ▸ hm_acc
      · refine ⟨ss₁ r0, ?_, hm_acc⟩
        rw [List.mem_iff_getElem]
        refine ⟨r0 - 1, by simp [ωSequence.length_extract]; omega, ?_⟩
        have hlt : r0 < v.length + 1 - 0 := by omega
        simp [List.getElem_tail, show r0 - 1 + 1 = r0 by omega, ωSequence.get_extract hlt]
    have hexU := subaToUFA_inl_exec_of_exec B hU_raw
    have hexV := subaToUFA_inr_exec_of_exec B (ss u.length) false hV
    have hflag : seenFlag B false (ss₁.extract 0 (v.length + 1)).tail = true :=
      (seenFlag_eq_true_iff B false _).mpr (Or.inr hacc_tail)
    rw [hflag] at hexV
    have hdollar : (subaToUFA B).Tr (Sum.inl (ss u.length)) none
        (Sum.inr (ss u.length, ss u.length, false)) :=
      ⟨rfl, rfl, rfl⟩
    have hexDollarV : (subaToUFA B).Execution (Sum.inl (ss u.length))
        (none :: v.map some) (Sum.inr (ss u.length, ss u.length, true))
        (Sum.inl (ss u.length) :: buildInrStates B (ss u.length) false
          (ss₁.extract 0 (v.length + 1))) :=
      LTS.Execution.stepL hdollar hexV
    have hexFull := hexU.comp hexDollarV
    rw [← dollarWord_eq_append_cons u v] at hexFull
    exact ⟨_, (FinAcc.isAcceptingRun_iff _ _ _).mpr
      ⟨Sum.inl (ss 0), ⟨ss 0, hrun.start, rfl⟩,
        Sum.inr (ss u.length, ss u.length, true), ⟨ss u.length, rfl⟩, hexFull⟩⟩

/-- **SUBA-to-UFA unambiguity theorem** (`main.tex:233`): for every SUBA `B`, `subaToUFA B` is an
unambiguous finite automaton (`IsUFA`). -/
theorem subaToUFA_isUFA {B : NA.Buchi Q Sym} (hSUBA : IsSUBA B) : IsUFA (subaToUFA B) := by
  rw [isUFA_iff]
  intro w ss₁ ss₂ h₁ h₂
  rw [FinAcc.isAcceptingRun_iff] at h₁ h₂
  obtain ⟨s₁, hs₁, sf₁, hsf₁, hex₁⟩ := h₁
  obtain ⟨s₂, hs₂, sf₂, hsf₂, hex₂⟩ := h₂
  obtain ⟨qI₁, hqI₁, rfl⟩ := hs₁
  obtain ⟨q₀₁, rfl⟩ := hsf₁
  obtain ⟨qI₂, hqI₂, rfl⟩ := hs₂
  obtain ⟨q₀₂, rfl⟩ := hsf₂
  obtain ⟨u₁, v₁, qsU₁, qsV₁, hw₁, hv₁, hU₁, hV₁, hacc₁, rfl⟩ := subaToUFA_exec_inl_to_inr B hex₁
  obtain ⟨u₂, v₂, qsU₂, qsV₂, hw₂, hv₂, hU₂, hV₂, hacc₂, rfl⟩ := subaToUFA_exec_inl_to_inr B hex₂
  obtain ⟨rfl, rfl⟩ := dollarWord_injective (hw₁.symm.trans hw₂)
  have hrun₁ := gluePeriodicRun_accepting B hv₁ hqI₁ hU₁ hV₁ hacc₁
  have hrun₂ := gluePeriodicRun_accepting B hv₁ hqI₂ hU₂ hV₂ hacc₂
  have hrun_eq : gluePeriodicRun qsU₁ qsV₁ u₁ v₁ hv₁ hU₁.length hV₁.length =
      gluePeriodicRun qsU₂ qsV₂ u₁ v₁ hv₁ hU₂.length hV₂.length :=
    (isUBA_iff B).mp hSUBA.isUBA (ultimatelyPeriodic u₁ v₁ hv₁) _ _ hrun₁ hrun₂
  have hq0_eq : q₀₁ = q₀₂ := by
    have h := congrFun (congrArg DFunLike.coe hrun_eq) u₁.length
    have hlt : ¬ u₁.length < u₁.length := Nat.lt_irrefl _
    simp only [gluePeriodicRun, ωSequence.get_fun, hlt, ↓reduceDIte, Nat.sub_self,
      Nat.zero_mod] at h
    rw [hV₁.start, hV₂.start] at h
    exact h
  subst hq0_eq
  have hqsU_eq : qsU₁ = qsU₂ := by
    apply List.ext_getElem (by rw [hU₁.length, hU₂.length])
    intro i hi₁ hi₂
    by_cases hlt : i < u₁.length
    · have h := congrFun (congrArg DFunLike.coe hrun_eq) i
      simpa [gluePeriodicRun, hlt] using h
    · have heq : i = u₁.length := by have := hU₁.length; omega
      subst heq
      rw [hU₁.last', hU₂.last']
  have hqsV_eq : qsV₁ = qsV₂ := by
    apply List.ext_getElem (by rw [hV₁.length, hV₂.length])
    intro i hi₁ hi₂
    by_cases hlt : i < v₁.length
    · have h := congrFun (congrArg DFunLike.coe hrun_eq) (u₁.length + i)
      have hnot : ¬ u₁.length + i < u₁.length := by omega
      simp only [gluePeriodicRun, ωSequence.get_fun, hnot, ↓reduceDIte,
        Nat.add_sub_cancel_left, Nat.mod_eq_of_lt hlt] at h
      exact h
    · have heq : i = v₁.length := by have := hV₁.length; omega
      subst heq
      rw [hV₁.last', hV₂.last']
  rw [hqsU_eq, hqsV_eq]

end SUBAToUFA

/-! ### Stage 2: UFA to M2MA Conversion (Same Size, `main.tex:233`) -/

section UFAToM2MA

variable {Q Sym : Type*} [Fintype Q]

/-- Convert a finite NFA/UFA `A` on state space `Q` into an M2MA on the same state space `Q`
using indicator vectors for `start`/`accept` and `0`/`1` adjacency matrices for `Tr`
(`main.tex:233`). -/
noncomputable def ufaToM2MA (A : NA.FinAcc Q Sym) : Rep (ZMod 2) Sym Q := by
  classical
  exact
    { lam := fun q => if q ∈ A.start then 1 else 0
      mu := fun a => Matrix.of fun p q => if A.Tr p a q then 1 else 0
      gam := fun q => if q ∈ A.accept then 1 else 0 }

/-- Finite set of accepting `A`-runs on word `w` starting at a fixed state `p`, represented as
state functions `Fin (w.length + 1) → Q`. -/
noncomputable def tailRuns (A : NA.FinAcc Q Sym) (p : Q) (w : List Sym) :
    Finset (Fin (w.length + 1) → Q) := by
  classical
  exact Finset.univ.filter fun f =>
    f 0 = p ∧ f (Fin.last w.length) ∈ A.accept ∧
      ∀ i : Fin w.length, A.Tr (f i.castSucc) w[i] (f i.succ)

/-- Finite set of all accepting runs of `A` on `w`, represented as functions
`Fin (w.length + 1) → Q`. -/
noncomputable def acceptingRuns (A : NA.FinAcc Q Sym) (w : List Sym) :
    Finset (Fin (w.length + 1) → Q) := by
  classical
  exact Finset.univ.filter fun f =>
    f 0 ∈ A.start ∧ f (Fin.last w.length) ∈ A.accept ∧
      ∀ i : Fin w.length, A.Tr (f i.castSucc) w[i] (f i.succ)

/-- Membership characterization of `tailRuns A p w`. -/
theorem mem_tailRuns_iff (A : NA.FinAcc Q Sym) (p : Q) (w : List Sym)
    (f : Fin (w.length + 1) → Q) :
    f ∈ tailRuns A p w ↔
      f 0 = p ∧ f (Fin.last w.length) ∈ A.accept ∧
        ∀ i : Fin w.length, A.Tr (f i.castSucc) w[i] (f i.succ) := by
  classical
  simp [tailRuns]

/-- Membership characterization of `acceptingRuns A w`. -/
theorem mem_acceptingRuns_iff (A : NA.FinAcc Q Sym) (w : List Sym)
    (f : Fin (w.length + 1) → Q) :
    f ∈ acceptingRuns A w ↔
      f 0 ∈ A.start ∧ f (Fin.last w.length) ∈ A.accept ∧
        ∀ i : Fin w.length, A.Tr (f i.castSucc) w[i] (f i.succ) := by
  classical
  simp [acceptingRuns]

/-- `(ufaToM2MA A).tail w p` equals the number of accepting runs starting at `p` along `w`,
modulo `2`. -/
theorem ufaToM2MA_tail_eq_card (A : NA.FinAcc Q Sym) (w : List Sym) (p : Q) :
    (ufaToM2MA A).tail w p = ((tailRuns A p w).card : ZMod 2) := by
  classical
  induction w generalizing p with
  | nil =>
    have hcard : (tailRuns A p []).card = if p ∈ A.accept then 1 else 0 := by
      by_cases hp : p ∈ A.accept
      · simp only [hp, ↓reduceIte]
        have heq : tailRuns A p [] = {fun _ => p} := by
          ext f
          rw [mem_tailRuns_iff, Finset.mem_singleton]
          constructor
          · rintro ⟨hf0, _, _⟩
            ext i
            have hi : i = 0 := Fin.ext (by
              have := i.isLt
              simp only [List.length_nil, Fin.val_zero] at this ⊢
              omega)
            exact hi ▸ hf0
          · rintro rfl
            exact ⟨rfl, hp, fun i => Fin.elim0 i⟩
        rw [heq, Finset.card_singleton]
      · simp only [hp, ↓reduceIte]
        have heq : tailRuns A p [] = ∅ := by
          ext f
          rw [mem_tailRuns_iff]
          simp only [Finset.notMem_empty, iff_false]
          rintro ⟨hf0, hacc, _⟩
          have hlast0 : Fin.last ([] : List Sym).length = 0 := rfl
          rw [hlast0, hf0] at hacc
          exact hp hacc
        rw [heq, Finset.card_empty]
    rw [hcard]
    by_cases hp : p ∈ A.accept <;> simp [Rep.tail, ufaToM2MA, hp]
  | cons a w ih =>
    have hcard : (tailRuns A p (a :: w)).card =
        ∑ q : Q, if A.Tr p a q then (tailRuns A q w).card else 0 := by
      have hbi : (tailRuns A p (a :: w)).card =
          (Finset.univ.sigma fun q : Q =>
            if A.Tr p a q then tailRuns A q w else ∅).card := by
        refine Finset.card_bij
          (fun f _ => ⟨f ⟨1, by simp⟩, fun i => f i.succ⟩)
          ?_ ?_ ?_
        · intro f hf
          rw [mem_tailRuns_iff] at hf
          obtain ⟨hf0, hflast, hftr⟩ := hf
          have htr0 : A.Tr p a (f ⟨1, by simp⟩) := by
            have h0 := hftr ⟨0, by simp⟩
            simpa [hf0] using h0
          rw [Finset.mem_sigma]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp only [htr0, ↓reduceIte, mem_tailRuns_iff]
          refine ⟨rfl, ?_, ?_⟩
          · simpa [Fin.last] using hflast
          · intro i
            simpa using hftr i.succ
        · intro f₁ hf₁ f₂ hf₂ heq
          rw [mem_tailRuns_iff] at hf₁ hf₂
          have htail : (fun i : Fin (w.length + 1) => f₁ i.succ) =
              (fun i : Fin (w.length + 1) => f₂ i.succ) :=
            eq_of_heq (Sigma.mk.inj heq).2
          ext k
          refine Fin.cases ?_ (fun i => congrFun htail i) k
          rw [hf₁.1, hf₂.1]
        · rintro ⟨q, g⟩ hqg
          rw [Finset.mem_sigma] at hqg
          rcases hqg with ⟨_, hg⟩
          by_cases htr : A.Tr p a q
          · simp only [htr, ↓reduceIte, mem_tailRuns_iff] at hg
            obtain ⟨hg0, hglast, hgtr⟩ := hg
            let f : Fin ((a :: w).length + 1) → Q := Fin.cons (α := fun _ => Q) p g
            refine ⟨f, ?_, ?_⟩
            · rw [mem_tailRuns_iff]
              refine ⟨rfl, ?_, ?_⟩
              · change Fin.cons (α := fun _ => Q) p g (Fin.last w.length).succ ∈ A.accept
                rw [Fin.cons_succ]
                exact hglast
              · intro i
                refine Fin.cases ?_ (fun j => ?_) i
                · change A.Tr (Fin.cons (α := fun _ => Q) p g 0) a
                    (Fin.cons (α := fun _ => Q) p g (0 : Fin (w.length + 1)).succ)
                  rw [Fin.cons_zero, Fin.cons_succ, hg0]
                  exact htr
                · simpa [f] using hgtr j
            · refine Sigma.ext ?_ ?_
              · simpa [f] using hg0
              · exact heq_of_eq (by ext i; rfl)
          · simp only [htr, ↓reduceIte] at hg
            exact absurd hg (Finset.notMem_empty g)
      rw [hbi, Finset.card_sigma]
      refine Finset.sum_congr rfl fun q _ => ?_
      split_ifs <;> simp
    rw [Rep.tail, hcard, Nat.cast_sum]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [ih q]
    by_cases htr : A.Tr p a q <;> simp [ufaToM2MA, htr]

/-- **Run-counting theorem modulo 2**: for any finite NFA `A`, `(ufaToM2MA A).series w` equals the
number of accepting runs of `A` on `w` modulo `2` (`main.tex:233`). -/
theorem ufaToM2MA_series_eq_card_mod_two (A : NA.FinAcc Q Sym) (w : List Sym) :
    (ufaToM2MA A).series w = ((acceptingRuns A w).card : ZMod 2) := by
  classical
  have hcard : (acceptingRuns A w).card =
      ∑ p : Q, if p ∈ A.start then (tailRuns A p w).card else 0 := by
    have hbi : (acceptingRuns A w).card =
        (Finset.univ.sigma fun p : Q => if p ∈ A.start then tailRuns A p w else ∅).card := by
      refine Finset.card_bij (fun f _ => ⟨f 0, f⟩) ?_ ?_ ?_
      · intro f hf
        rw [mem_acceptingRuns_iff] at hf
        rw [Finset.mem_sigma]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp only [hf.1, ↓reduceIte, mem_tailRuns_iff]
        exact ⟨trivial, hf.2.1, hf.2.2⟩
      · intro f₁ _ f₂ _ heq
        exact eq_of_heq (Sigma.mk.inj heq).2
      · rintro ⟨p, f⟩ hpf
        rw [Finset.mem_sigma] at hpf
        rcases hpf with ⟨_, hf⟩
        by_cases hp : p ∈ A.start
        · simp only [hp, ↓reduceIte, mem_tailRuns_iff] at hf
          obtain ⟨hf0, hflast, hftr⟩ := hf
          refine ⟨f, ?_, ?_⟩
          · rw [mem_acceptingRuns_iff]
            exact ⟨hf0.symm ▸ hp, hflast, hftr⟩
          · exact Sigma.ext hf0 (heq_of_eq rfl)
        · simp only [hp, ↓reduceIte] at hf
          exact absurd hf (Finset.notMem_empty f)
    rw [hbi, Finset.card_sigma]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [Rep.series, hcard, Nat.cast_sum]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ufaToM2MA_tail_eq_card A w p]
  by_cases hp : p ∈ A.start <;> simp [ufaToM2MA, hp]

/-- Each element `f ∈ acceptingRuns A w` yields an accepting run `List.ofFn f` of `A` on `w`. -/
private theorem ofFn_isAcceptingRun {A : NA.FinAcc Q Sym} {w : List Sym}
    {f : Fin (w.length + 1) → Q} (hf : f ∈ acceptingRuns A w) :
    FinAcc.IsAcceptingRun A w (List.ofFn f) := by
  rw [FinAcc.isAcceptingRun_iff]
  rw [mem_acceptingRuns_iff] at hf
  obtain ⟨hf0, hflast, hftr⟩ := hf
  refine ⟨f 0, hf0, f (Fin.last w.length), hflast, ?_⟩
  refine LTS.Execution.mk (List.length_ofFn) ?_ ?_ ?_
  · rw [List.getElem_ofFn]; rfl
  · rw [List.getElem_ofFn]; exact congrArg f (Fin.ext (by simp [Fin.last]))
  · intro k hk
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact hftr ⟨k, hk⟩

/-- Every accepting run `ss` of `A` on `w` comes from a member of `acceptingRuns A w`. -/
private theorem exists_mem_acceptingRuns_of_isAcceptingRun {A : NA.FinAcc Q Sym} {w : List Sym}
    {ss : List Q} (h : FinAcc.IsAcceptingRun A w ss) :
    ∃ f ∈ acceptingRuns A w, List.ofFn f = ss := by
  rw [FinAcc.isAcceptingRun_iff] at h
  obtain ⟨q₀, hq₀, qf, hqf, hex⟩ := h
  let f : Fin (w.length + 1) → Q := fun i => ss[i.val]'(by have := hex.length; omega)
  refine ⟨f, ?_, ?_⟩
  · rw [mem_acceptingRuns_iff]
    refine ⟨?_, ?_, ?_⟩
    · simpa [f] using hex.start.symm ▸ hq₀
    · simpa [f, Fin.last] using hex.last'.symm ▸ hqf
    · intro i
      exact hex.trans i.val i.isLt
  · apply List.ext_getElem
    · simp [hex.length]
    · intro i hi₁ hi₂
      rw [List.getElem_ofFn]

/-- **UFA-to-M2MA equivalence theorem** (`main.tex:233`): if `A` is a finite UFA, then
`ufaToM2MA A` accepts the exact same language as `A`. -/
theorem ufaToM2MA_language_eq {A : NA.FinAcc Q Sym} (hUFA : IsUFA A) :
    m2maLanguage (ufaToM2MA A) = Acceptor.language A := by
  ext w
  rw [mem_m2maLanguage_iff, ufaToM2MA_series_eq_card_mod_two,
    finAcc_mem_language_iff_exists_isAcceptingRun]
  have hle1 : (acceptingRuns A w).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro f₁ hf₁ f₂ hf₂
    have heq := (isUFA_iff A).mp hUFA w _ _ (ofFn_isAcceptingRun hf₁) (ofFn_isAcceptingRun hf₂)
    exact List.ofFn_injective heq
  constructor
  · intro h1
    have hpos : 0 < (acceptingRuns A w).card := by
      by_contra h0
      have hcz : (acceptingRuns A w).card = 0 := by omega
      rw [hcz] at h1
      simp at h1
    obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
    exact ⟨List.ofFn f, ofFn_isAcceptingRun hf⟩
  · rintro ⟨ss, hss⟩
    obtain ⟨f, hf, _⟩ := exists_mem_acceptingRuns_of_isAcceptingRun hss
    have hpos : 0 < (acceptingRuns A w).card := Finset.card_pos.mpr ⟨f, hf⟩
    have hcard1 : (acceptingRuns A w).card = 1 := by omega
    simp [hcard1]

/-- Composed SUBA-to-M2MA conversion of dimension `2 n^2 + n` (`main.tex:233`). -/
noncomputable def subaToM2MA (B : NA.Buchi Q Sym) :
    Rep (ZMod 2) (Option Sym) (SUBAUFAState Q) :=
  ufaToM2MA (subaToUFA B)

/-- **End-to-end SUBA-to-M2MA theorem** (`main.tex:233`): for every finite SUBA `B`,
`subaToM2MA B` has dimension `2 n^2 + n` and accepts `dollarLanguage (ωAcceptor.language B)`. -/
theorem subaToM2MA_language_eq {B : NA.Buchi Q Sym} (hSUBA : IsSUBA B) :
    m2maLanguage (subaToM2MA B) = dollarLanguage (ωAcceptor.language B) := by
  rw [subaToM2MA, ufaToM2MA_language_eq (subaToUFA_isUFA hSUBA), subaToUFA_language_eq hSUBA]

end UFAToM2MA

/-! ### Concrete Non-Degenerate Witness: Nondeterministic 2-State SUBA for `a^+ b^ω` -/

section SUBAWitness

/-- A concrete, genuinely nondeterministic 2-state SUBA over `{a, b}` accepting `a^+ b^ω`:
`0 --a--> 0`, `0 --a--> 1`, `1 --b--> 1`, with `start = {0}` and `accept = {1}`.
Its SUBA-to-UFA and SUBA-to-M2MA images have exact size `2 * 2^2 + 2 = 10`. -/
def nondetSUBAWitness : NA.Buchi (Fin 2) ExampleSym where
  Tr q x q' :=
    (q = 0 ∧ x = .a ∧ (q' = 0 ∨ q' = 1)) ∨ (q = 1 ∧ x = .b ∧ q' = 1)
  start := {0}
  accept := {1}

/-- `nondetSUBAWitness` is genuinely nondeterministic (`0` has two `a`-successors `0` and `1`). -/
theorem nondetSUBAWitness_not_deterministic : ¬ nondetSUBAWitness.Deterministic := by
  intro hdet
  have h0 : nondetSUBAWitness.Tr 0 .a 0 := Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  have h1 : nondetSUBAWitness.Tr 0 .a 1 := Or.inl ⟨rfl, rfl, Or.inr rfl⟩
  have heq : (0 : Fin 2) = 1 := LTS.Deterministic.eq_of_tr h0 h1
  exact absurd heq (by decide)

/-- `nondetSUBAWitness` is a strongly unambiguous Büchi automaton (`IsSUBA`). -/
theorem nondetSUBAWitness_isSUBA : IsSUBA nondetSUBAWitness := by
  rw [isSUBA_iff]
  intro w ss₁ ss₂ h₁ h₂
  rw [Buchi.isFinalRun_iff] at h₁ h₂
  have hdet_pos : ∀ ss, nondetSUBAWitness.OmegaExecution ss w →
      ∀ k, ss k = match w k with | .a => 0 | .b => 1 := by
    intro ss hex k
    rcases hex k with ⟨hss, ha, _⟩ | ⟨hss, hb, _⟩
    · rw [hss, ha]
    · rw [hss, hb]
  ext k
  rw [hdet_pos ss₁ h₁.1 k, hdet_pos ss₂ h₂.1 k]

/-- The UFA and M2MA obtained from `nondetSUBAWitness` have exact dimension `10 = 2 * 2^2 + 2`
and accept `a $ b` while rejecting `b $ b`. -/
theorem nondetSUBAWitness_pipeline :
    Fintype.card (SUBAUFAState (Fin 2)) = 10 ∧
    dollarWord [ExampleSym.a] [ExampleSym.b] ∈ m2maLanguage (subaToM2MA nondetSUBAWitness) ∧
    dollarWord [ExampleSym.b] [ExampleSym.b] ∉ m2maLanguage (subaToM2MA nondetSUBAWitness) := by
  refine ⟨by rw [subaToUFA_state_card]; decide, ?_, ?_⟩
  · rw [subaToM2MA_language_eq nondetSUBAWitness_isSUBA, mem_dollarLanguage_dollarWord_iff]
    refine ⟨by simp, ⟨fun n => if n = 0 then 0 else 1⟩, ⟨?_, ?_⟩, ?_⟩
    · simp [nondetSUBAWitness]
    · intro k
      cases k with
      | zero =>
        have h0 : ultimatelyPeriodic [ExampleSym.a] [ExampleSym.b] (by simp) 0 = ExampleSym.a :=
          ultimatelyPeriodic_get_lt [ExampleSym.a] [ExampleSym.b] (by simp) (by decide)
        left
        exact ⟨rfl, h0, Or.inr rfl⟩
      | succ k =>
        have hk : ultimatelyPeriodic [ExampleSym.a] [ExampleSym.b] (by simp) (k + 1) =
            ExampleSym.b := by
          rw [ultimatelyPeriodic_get_ge [ExampleSym.a] [ExampleSym.b] (by simp)
            (by simp : [ExampleSym.a].length ≤ k + 1)]
          simp
        right
        exact ⟨rfl, hk, rfl⟩
    · rw [Filter.frequently_atTop]
      intro N
      exact ⟨N + 1, by omega, by simp [nondetSUBAWitness]⟩
  · rw [subaToM2MA_language_eq nondetSUBAWitness_isSUBA, mem_dollarLanguage_dollarWord_iff]
    rintro ⟨hv, ss, hrun, _⟩
    have h0 : ultimatelyPeriodic [ExampleSym.b] [ExampleSym.b] hv 0 = ExampleSym.b :=
      ultimatelyPeriodic_get_lt [ExampleSym.b] [ExampleSym.b] hv (by decide)
    have htr0 := hrun.trans 0
    have hs0 : ss 0 = 0 := hrun.start
    rw [hs0, h0] at htr0
    rcases htr0 with ⟨_, hcontra, _⟩ | ⟨hcontra, _, _⟩
    · exact absurd hcontra (by decide)
    · exact absurd hcontra (by decide)

end SUBAWitness

attribute [nolint defsWithUnderscore]
  SUBAUFAState subaToUFA ufaToM2MA tailRuns acceptingRuns subaToM2MA nondetSUBAWitness

end Papers.arxiv_2301_04077
