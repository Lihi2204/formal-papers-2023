module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eli Gafni, Giuliano Losa, "Time is not a
   Healer, but it Sure Makes Hindsight 20:20", arXiv:2305.02295,
   https://arxiv.org/abs/2305.02295. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_02295.Models
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Equivalence of Fail-to-Send and Fail-to-Receive via Get-Core

Formalizes Section 3.1 (`sec:equiv`, `main.tex:286-333`) of Eli Gafni and Giuliano Losa,
*"Time is not a Healer, but it Sure Makes Hindsight 20:20"* (`arXiv:2305.02295`):
the equivalence `fail-to-receive ≡ fail-to-send` for `n > 2` processes.

## Main definitions

- `ftrHeard`: the set of other processes heard by `q` in one fail-to-receive round.
- `getCorePhase1`, `getCorePhase2`, `getCorePhase3`: the three phases of Gafni's get-core
  algorithm with self-retention (`main.tex:302-311`).
- `getCoreCompile`: the 3-phase synchronous compiler simulating any fail-to-send algorithm in the
  fail-to-receive model.
- `literalGetCorePhase1`, `literalGetCorePhase2`, `literalGetCorePhase3`: the literal
  no-self-retention reading of `main.tex:305-310` under `main.tex:201`.

## Main results

- `ftr_simulates_by_fts` (`main.tex:151, 289-292`): `fail-to-receive ≤ fail-to-send` (every
  fail-to-send round is a special case of a fail-to-receive round).
- `getCore_emulation` (`main.tex:313-329`, Lemma `lem:emulation`): when `3 ≤ Fintype.card P`,
  every 3-phase get-core round admits a subset `S` of `n - 1` processes whose messages every
  process simulates receiving.
- `fts_simulates_by_ftr` (`main.tex:293-333`): `fail-to-send ≤ fail-to-receive` for `n > 2`.
- `fts_equiv_ftr`: `ModelEquiv P .fts .ftr` for `n > 2`.
- `literalGetCore_emulation_false`: counterexample on `Fin 3` showing that without
  self-retention across phases 1–3, no nonempty set `S` is received by all processes.
-/

namespace Papers.arxiv_2305_02295

public section

universe u v

/-! ### Direction 1: `fail-to-receive ≤ fail-to-send` (`main.tex:151, 289-292`) -/

/-- Every fail-to-send execution of a synchronous algorithm is identically a fail-to-receive
execution (`main.tex:290`). -/
theorem ftsExec_eq_ftrExec {P : Type u} {V : Type v} {S M : Type*} [DecidableEq P]
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtsAdv P) (r : ℕ) :
    A.ftsExec inp adv r =
      A.ftrExec inp (fun k q => if q ∈ (adv k).2 then some (adv k).1 else none) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [SyncAlg.ftsExec_succ, SyncAlg.ftrExec_succ]
    rw [ih, A.ftsStep_eq_ftrStep]

/-- **Section 3.1.1 (`main.tex:151, 289-292`)**: The fail-to-send model trivially simulates the
fail-to-receive model (`fail-to-receive ≤ fail-to-send`). Note that the subsubsection headers at
`main.tex:289` and `main.tex:293` transpose the `≤` direction relative to `main.tex:146, 151, 247`;
here `Simulates P .ftr .fts` matches `B ≤ A` = "`A` simulates `B`". -/
theorem ftr_simulates_by_fts {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) : Simulates.{u, v} P .ftr .fts := by
  refine ⟨fun ⟨S, M, A⟩ hTerm => ?_⟩
  let algA : ModelAlg P _ .fts := ⟨S, M, A⟩
  refine ⟨algA, ?_, ?_⟩
  · intro inp adv p
    let ftrAdv : FtrAdv P := fun k q => if q ∈ (adv.down k).2 then some (adv.down k).1 else none
    rcases hTerm inp (ULift.up ftrAdv) p with ⟨r, v, hv⟩
    exact ⟨r, v, by simpa [ftsExec_eq_ftrExec] using hv⟩
  · intro inp adv
    let ftrAdv : FtrAdv P := fun k q => if q ∈ (adv.down k).2 then some (adv.down k).1 else none
    refine ⟨ULift.up ftrAdv, ?_, ?_⟩
    · have hlive : (adv : ModelExec algA inp).allLiveOutput := by
        intro p
        rcases hTerm inp (ULift.up ftrAdv) p with ⟨r, v, hv⟩
        exact ⟨r, v, by simpa [ftsExec_eq_ftrExec] using hv⟩
      exact ModelExec.outputs_nonempty hcard adv hlive
    · intro w hw
      rcases hw with ⟨r, p, hp⟩
      exact ⟨r, p, by simpa [ftsExec_eq_ftrExec] using hp⟩

/-! ### Direction 2: Get-Core Combinatorics and Lemma `lem:emulation` (`main.tex:302-329`) -/

/-- Set of other processes from which `q` receives a message in one fail-to-receive round with
omission map `miss`. -/
@[expose] def ftrHeard {P : Type u} [Fintype P] [DecidableEq P]
    (miss : P → Option P) (q : P) : Finset P :=
  Finset.univ.filter fun s => s ≠ q ∧ miss q ≠ some s

/-- Membership characterization of `ftrHeard`. -/
theorem mem_ftrHeard_iff {P : Type u} [Fintype P] [DecidableEq P]
    {miss : P → Option P} {q s : P} :
    s ∈ ftrHeard miss q ↔ s ≠ q ∧ miss q ≠ some s := by
  simp [ftrHeard]

/-- A process never hears from itself in `ftrHeard`. -/
theorem self_notMem_ftrHeard {P : Type u} [Fintype P] [DecidableEq P]
    (miss : P → Option P) (q : P) : q ∉ ftrHeard miss q := by
  simp [ftrHeard]

/-- In each fail-to-receive round, every process hears from at least `n - 2` other processes
(`main.tex:322`). -/
theorem card_ftrHeard_ge {P : Type u} [Fintype P] [DecidableEq P]
    (miss : P → Option P) (q : P) :
    Fintype.card P - 2 ≤ (ftrHeard miss q).card := by
  cases hm : miss q with
  | none =>
    have hEq : ftrHeard miss q = Finset.univ.erase q := by
      ext s
      simp [ftrHeard, hm]
    rw [hEq, Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
    omega
  | some p =>
    have hEq : ftrHeard miss q = (Finset.univ.erase q).erase p := by
      ext s
      simp [ftrHeard, hm, eq_comm, and_comm]
    rw [hEq]
    have h1 := Finset.card_erase_le (s := Finset.univ.erase q) (a := p)
    have h2 : (Finset.univ.erase q).card = Fintype.card P - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ q), Finset.card_univ]
    by_cases hp : p ∈ Finset.univ.erase q
    · rw [Finset.card_erase_of_mem hp, h2]
      omega
    · rw [Finset.erase_eq_of_notMem hp, h2]
      omega

/-- Phase 1 of get-core (with self-retention): process `p` retains its own message together with
all messages received from other processes in phase 1 (`main.tex:305`). -/
@[expose] def getCorePhase1 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ : P → Option P) (p : P) : Finset P :=
  insert p (ftrHeard miss₁ p)

/-- Phase 2 of get-core (with self-retention): process `p` retains its phase-1 set together with
the union of phase-1 sets received in phase 2 (`main.tex:307`). -/
@[expose] def getCorePhase2 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ miss₂ : P → Option P) (p : P) : Finset P :=
  getCorePhase1 miss₁ p ∪ (ftrHeard miss₂ p).biUnion (getCorePhase1 miss₁)

/-- Phase 3 of get-core (with self-retention): process `p` retains its phase-2 set together with
the union of phase-2 sets received in phase 3 (`main.tex:309-310`). -/
@[expose] def getCorePhase3 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ miss₂ miss₃ : P → Option P) (p : P) : Finset P :=
  getCorePhase2 miss₁ miss₂ p ∪ (ftrHeard miss₃ p).biUnion (getCorePhase2 miss₁ miss₂)

/-- Every process retains at least `n - 1` messages after phase 1 when `2 ≤ n`. -/
theorem card_getCorePhase1_ge {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 2 ≤ Fintype.card P) (miss₁ : P → Option P) (p : P) :
    Fintype.card P - 1 ≤ (getCorePhase1 miss₁ p).card := by
  rw [getCorePhase1, Finset.card_insert_of_notMem (self_notMem_ftrHeard miss₁ p)]
  have h := card_ftrHeard_ge miss₁ p
  omega

/-- Double-counting step of `lem:emulation` (`main.tex:319-323`): in any fail-to-receive round with
`n ≥ 1`, there exists a process `p_l` heard by at least `n - 2` other processes. -/
theorem exists_wellHeard_sender {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 1 ≤ Fintype.card P) (miss : P → Option P) :
    ∃ pl : P, Fintype.card P - 2 ≤ (Finset.univ.filter fun q => pl ∈ ftrHeard miss q).card := by
  by_contra hAll
  push Not at hAll
  have hSumLt :
      ∑ s : P, (Finset.univ.filter fun q => s ∈ ftrHeard miss q).card <
      ∑ _s : P, (Fintype.card P - 2) := by
    have hne : (Finset.univ : Finset P).Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_univ]; omega)
    exact Finset.sum_lt_sum_of_nonempty hne (fun s _ => hAll s)
  have hDouble :
      ∑ s : P, (Finset.univ.filter fun q => s ∈ ftrHeard miss q).card =
      ∑ q : P, (ftrHeard miss q).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.card_filter]
    congr 1
    ext s
    simp
  have hSumGe : ∑ _q : P, (Fintype.card P - 2) ≤ ∑ q : P, (ftrHeard miss q).card :=
    Finset.sum_le_sum (fun q _ => card_ftrHeard_ge miss q)
  omega

/-- **Lemma `lem:emulation` (`main.tex:313-329`)**: When `n > 2`, after the 3 phases of get-core
(with self-retention), there exists a set `S` of `n - 1` processes such that every process
simulates receiving the messages of all members of `S`. -/
theorem getCore_emulation {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (miss₁ miss₂ miss₃ : P → Option P) :
    ∃ S : Finset P, S.card = Fintype.card P - 1 ∧
      ∀ q : P, S ⊆ getCorePhase3 miss₁ miss₂ miss₃ q := by
  -- Step 1: find `pl` heard by at least `n - 2` other processes in phase 2.
  rcases exists_wellHeard_sender (by omega) miss₂ with ⟨pl, hpl⟩
  let listeners : Finset P := Finset.univ.filter fun q => pl ∈ ftrHeard miss₂ q
  let H : Finset P := insert pl listeners
  have hplNotMem : pl ∉ listeners := by
    simp [listeners, self_notMem_ftrHeard]
  have hHcard : Fintype.card P - 1 ≤ H.card := by
    rw [Finset.card_insert_of_notMem hplNotMem]
    have hpl' : Fintype.card P - 2 ≤ listeners.card := hpl
    omega
  -- Step 2: every member of `H` holds `S₀ := getCorePhase1 miss₁ pl` by the end of phase 2.
  let S₀ : Finset P := getCorePhase1 miss₁ pl
  have hS₀card : Fintype.card P - 1 ≤ S₀.card := card_getCorePhase1_ge (by omega) miss₁ pl
  have hPhase2 : ∀ r ∈ H, S₀ ⊆ getCorePhase2 miss₁ miss₂ r := by
    intro r hr
    rw [Finset.mem_insert] at hr
    rcases hr with rfl | hr
    · exact Finset.subset_union_left
    · have hplHeard : pl ∈ ftrHeard miss₂ r := (Finset.mem_filter.mp hr).2
      exact (Finset.subset_biUnion_of_mem (getCorePhase1 miss₁) hplHeard).trans
        Finset.subset_union_right
  -- Step 3: in phase 3, every process `q` either lies in `H` or hears from some `r ∈ H`.
  have hPhase3 : ∀ q : P, S₀ ⊆ getCorePhase3 miss₁ miss₂ miss₃ q := by
    intro q
    by_cases hqH : q ∈ H
    · exact (hPhase2 q hqH).trans Finset.subset_union_left
    · have hExistsR : ∃ r ∈ H, r ∈ ftrHeard miss₃ q := by
        cases hm : miss₃ q with
        | none =>
          have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
          rcases hHne with ⟨r, hr⟩
          refine ⟨r, hr, ?_⟩
          rw [mem_ftrHeard_iff]
          exact ⟨fun h => hqH (h ▸ hr), by simp [hm]⟩
        | some dropped =>
          have hSubCard : 1 ≤ (H.erase dropped).card := by
            by_cases hd : dropped ∈ H
            · rw [Finset.card_erase_of_mem hd]; omega
            · rw [Finset.erase_eq_of_notMem hd]; omega
          rcases Finset.card_pos.mp (by omega : 0 < (H.erase dropped).card) with ⟨r, hr⟩
          have hrNe : r ≠ dropped := (Finset.mem_erase.mp hr).1
          have hrH : r ∈ H := (Finset.mem_erase.mp hr).2
          refine ⟨r, hrH, ?_⟩
          rw [mem_ftrHeard_iff]
          exact ⟨fun h => hqH (h ▸ hrH), by simp [hm, hrNe.symm]⟩
      rcases hExistsR with ⟨r, hrH, hrHeard⟩
      exact (hPhase2 r hrH).trans
        ((Finset.subset_biUnion_of_mem (getCorePhase2 miss₁ miss₂) hrHeard).trans
          Finset.subset_union_right)
  -- Step 4: extract a subset `S ⊆ S₀` of exact size `n - 1`.
  rcases Finset.exists_subset_card_eq hS₀card with ⟨S, hSub, hScard⟩
  exact ⟨S, hScard, fun q => hSub.trans (hPhase3 q)⟩

/-- Every 3-phase get-core delivery pattern (excluding self-delivery) is realized by a single
fail-to-send adversary move `(p*, drop)` (`main.tex:331-332`). -/
theorem getCore_exists_fts_move {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (miss₁ miss₂ miss₃ : P → Option P) :
    ∃ (p : P) (drop : Finset P), ∀ q s : P,
      (s ≠ q ∧ s ∈ getCorePhase3 miss₁ miss₂ miss₃ q) ↔ ¬ (s = q ∨ (s = p ∧ q ∈ drop)) := by
  rcases getCore_emulation hcard miss₁ miss₂ miss₃ with ⟨S, hScard, hS⟩
  have hComplCard : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hScard]
    omega
  rcases Finset.card_eq_one.mp hComplCard with ⟨p, hp⟩
  let drop : Finset P := Finset.univ.filter fun q => p ∉ getCorePhase3 miss₁ miss₂ miss₃ q
  refine ⟨p, drop, fun q s => ?_⟩
  by_cases hsq : s = q
  · simp [hsq]
  · by_cases hsp : s = p
    · subst hsp
      simp [hsq, drop]
    · have hsS : s ∈ S := by
        by_contra hsNotS
        have hsMem : s ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s, hsNotS⟩
        rw [hp, Finset.mem_singleton] at hsMem
        exact hsp hsMem
      simp [hsq, hsp, hS q hsS]

/-! ### Full 3-Phase Get-Core Protocol Compiler (`fail-to-send ≤ fail-to-receive`) -/

/-- Local state of the 3-phase get-core compiler simulating a fail-to-send algorithm in the
fail-to-receive model. -/
@[ext] structure GetCoreState (P : Type u) (S M : Type*) where
  /-- Simulated internal state of the underlying fail-to-send algorithm. -/
  sim : S
  /-- Current phase within the 3-phase simulated round (`0`, `1`, or `2`). -/
  phase : Fin 3
  /-- Map of simulated messages collected so far during the current simulated round. -/
  collected : P → Option M

/-- Merge a process's own collected simulated-message map with maps received from other
processes. -/
noncomputable def mergeCollected {P : Type u} {M : Type*} [Fintype P]
    (own : P → Option M) (recv : P → Option (P → Option M)) (s : P) : Option M :=
  match own s with
  | some m => some m
  | none =>
    (Finset.univ.toList.filterMap fun r => (recv r).bind fun mp => mp s).head?

/-- Exact specification of `mergeCollected` when all available copies of sender `s`'s message agree
with a canonical payload `msg s`. -/
theorem mergeCollected_eq_ite {P : Type u} {M : Type*} [Fintype P] [DecidableEq P]
    {own : P → Option M} {recv : P → Option (P → Option M)} {msg : P → M}
    {ownSet : Finset P} {recvSet : P → Finset P} {heard : Finset P}
    (hOwn : ∀ s, own s = if s ∈ ownSet then some (msg s) else none)
    (hRecv : ∀ r, recv r =
      if r ∈ heard then some (fun s => if s ∈ recvSet r then some (msg s) else none) else none)
    (s : P) :
    mergeCollected own recv s =
      if s ∈ ownSet ∪ heard.biUnion recvSet then some (msg s) else none := by
  unfold mergeCollected
  rw [hOwn s]
  by_cases hsOwn : s ∈ ownSet
  · simp [hsOwn]
  · simp only [hsOwn, ↓reduceIte, Finset.mem_union, false_or, Finset.mem_biUnion]
    set fl := Finset.univ.toList.filterMap fun r => (recv r).bind fun mp => mp s
    have hMem : ∀ m, m ∈ fl ↔ m = msg s ∧ ∃ r ∈ heard, s ∈ recvSet r := by
      intro m
      simp only [fl, List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr⟩
        rw [hRecv r] at hr
        by_cases hrh : r ∈ heard
        · simp only [hrh, ↓reduceIte, Option.bind_some] at hr
          by_cases hsr : s ∈ recvSet r
          · simp only [hsr, ↓reduceIte, Option.some.injEq] at hr
            exact ⟨hr.symm, r, hrh, hsr⟩
          · simp [hsr] at hr
        · simp [hrh] at hr
      · rintro ⟨rfl, r, hrh, hsr⟩
        refine ⟨r, ?_⟩
        rw [hRecv r]
        simp [hrh, hsr]
    cases hfl : fl with
    | nil =>
      have hNo : ¬ ∃ r ∈ heard, s ∈ recvSet r := by
        intro h
        have : msg s ∈ fl := (hMem (msg s)).mpr ⟨rfl, h⟩
        simp [hfl] at this
      simp [hNo]
    | cons m tl =>
      have hm : m ∈ fl := by simp [hfl]
      rcases (hMem m).mp hm with ⟨rfl, hEx⟩
      simp [hEx]

/-- Compiled fail-to-receive algorithm that simulates any fail-to-send algorithm `A` using three
fail-to-receive rounds per simulated fail-to-send round (`main.tex:302-311`). -/
noncomputable def getCoreCompile {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (A : SyncAlg P V S M) :
    SyncAlg P V (GetCoreState P S M) (P → Option M) where
  init p v := ⟨A.init p v, 0, fun _ => none⟩
  send p v st :=
    if st.phase = 0 then
      fun s => if s = p then some (A.send p v st.sim) else none
    else
      st.collected
  update p v st recv :=
    if st.phase = 0 then
      let own := fun s => if s = p then some (A.send p v st.sim) else none
      ⟨st.sim, 1, mergeCollected own recv⟩
    else if st.phase = 1 then
      ⟨st.sim, 2, mergeCollected st.collected recv⟩
    else
      let finalMap := mergeCollected st.collected recv
      let simRecv := fun s => if s = p then none else finalMap s
      ⟨A.update p v st.sim simRecv, 0, fun _ => none⟩
  output p v st recv :=
    if st.phase = 0 then none
    else if st.phase = 1 then none
    else
      let finalMap := mergeCollected st.collected recv
      let simRecv := fun s => if s = p then none else finalMap s
      A.output p v st.sim simRecv

/-- Extract the induced fail-to-send adversary schedule from a fail-to-receive adversary schedule
when `3 ≤ Fintype.card P`. -/
noncomputable def getCoreFtsAdv {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) (adv : FtrAdv P) : FtsAdv P :=
  fun t =>
    let h := getCore_exists_fts_move hcard (adv (3 * t)) (adv (3 * t + 1)) (adv (3 * t + 2))
    (Classical.choose h, Classical.choose (Classical.choose_spec h))

/-- Key simulation invariant: after every 3 fail-to-receive rounds of `getCoreCompile A`, every
process's simulated state and output match `A.ftsExec` on `getCoreFtsAdv`, and outputs do not
change during intermediate phases `3 * t + 1` and `3 * t + 2`. -/
theorem getCoreCompile_invariant {P : Type u} {V : Type v} {S M : Type*}
    [Fintype P] [DecidableEq P] (hcard : 3 ≤ Fintype.card P)
    (A : SyncAlg P V S M) (inp : P → V) (adv : FtrAdv P) :
    ∀ t : ℕ, ∀ q : P,
      let c := (getCoreCompile A).ftrExec inp adv (3 * t) q
      let cSim := A.ftsExec inp (getCoreFtsAdv hcard adv) t q
      c.input = cSim.input ∧ c.internal.sim = cSim.internal ∧
        c.internal.phase = 0 ∧ c.out = cSim.out ∧
        ((getCoreCompile A).ftrExec inp adv (3 * t + 1) q).out = cSim.out ∧
        ((getCoreCompile A).ftrExec inp adv (3 * t + 2) q).out = cSim.out := by
  have hMain : ∀ t : ℕ, ∀ q : P,
      let c := (getCoreCompile A).ftrExec inp adv (3 * t) q
      let cSim := A.ftsExec inp (getCoreFtsAdv hcard adv) t q
      c.input = cSim.input ∧ c.internal.sim = cSim.internal ∧
        c.internal.phase = 0 ∧ c.out = cSim.out := by
    intro t
    induction t with
    | zero =>
      intro q
      simp [getCoreCompile]
    | succ t ih =>
      set c₀ := (getCoreCompile A).ftrExec inp adv (3 * t)
      set c₁ := (getCoreCompile A).ftrExec inp adv (3 * t + 1)
      set c₂ := (getCoreCompile A).ftrExec inp adv (3 * t + 2)
      set c₃ := (getCoreCompile A).ftrExec inp adv (3 * (t + 1))
      set cSim := A.ftsExec inp (getCoreFtsAdv hcard adv) t
      let m₁ := adv (3 * t)
      let m₂ := adv (3 * t + 1)
      let m₃ := adv (3 * t + 2)
      let msg : P → M := fun s => A.send s (cSim s).input (cSim s).internal
      -- Phase 1 characterization at `c₁`.
      have hc₁ : ∀ q : P,
          (c₁ q).input = (cSim q).input ∧
          (c₁ q).out = (cSim q).out ∧
          (c₁ q).internal.sim = (cSim q).internal ∧
          (c₁ q).internal.phase = 1 ∧
          (∀ s, (c₁ q).internal.collected s =
            if s ∈ getCorePhase1 m₁ q then some (msg s) else none) := by
        intro q
        have hq := ih q
        have hStep : c₁ q = (getCoreCompile A).ftrStep m₁ c₀ q := rfl
        have hRecv : ∀ r, (getCoreCompile A).ftrRecv m₁ c₀ q r =
            if r ∈ ftrHeard m₁ q then
              some (fun s => if s ∈ ({r} : Finset P) then some (msg s) else none)
            else none := by
          intro r
          by_cases hr : r ∈ ftrHeard m₁ q
          · have hr' := mem_ftrHeard_iff.mp hr
            rw [ite_eq_left hr, SyncAlg.ftrRecv_of_ne_of_ne_miss _ _ hr'.1 hr'.2]
            congr 1
            have hr0 := ih r
            funext s
            by_cases hsr : s = r
            · subst hsr; simp [getCoreCompile, hr0.2.2.1, hr0.1, hr0.2.1, msg]
            · simp [getCoreCompile, hr0.2.2.1, hsr]
          · rw [ite_eq_right hr, (SyncAlg.ftrRecv_eq_none_iff ..).mpr (by
              rw [mem_ftrHeard_iff] at hr; tauto)]
        have hOwn : ∀ s,
            (if s = q then some (A.send q (c₀ q).input (c₀ q).internal.sim) else none) =
            if s ∈ ({q} : Finset P) then some (msg s) else none := by
          intro s
          by_cases hsq : s = q
          · subst hsq; simp [hq.1, hq.2.1, msg]
          · simp [hsq]
        have hMerge := mergeCollected_eq_ite hOwn hRecv
        have hSetEq : ({q} : Finset P) ∪ (ftrHeard m₁ q).biUnion (fun r => {r}) =
            getCorePhase1 m₁ q := by
          ext s; simp [getCorePhase1]
        rw [hStep]
        refine ⟨hq.1, ?_, ?_, ?_, ?_⟩
        · rw [SyncAlg.ftrStep_out]; simp [getCoreCompile, hq.2.2.1, hq.2.2.2]
        · rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.1, hq.2.1]
        · rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.1]
        · intro s
          have hUpd : ((getCoreCompile A).ftrStep m₁ c₀ q).internal.collected s =
              mergeCollected
                (fun s => if s = q then some (A.send q (c₀ q).input (c₀ q).internal.sim) else none)
                ((getCoreCompile A).ftrRecv m₁ c₀ q) s := by
            rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.1]
          rw [hUpd, hMerge s, hSetEq]
      -- Phase 2 characterization at `c₂`.
      have hc₂ : ∀ q : P,
          (c₂ q).input = (cSim q).input ∧
          (c₂ q).out = (cSim q).out ∧
          (c₂ q).internal.sim = (cSim q).internal ∧
          (c₂ q).internal.phase = 2 ∧
          (∀ s, (c₂ q).internal.collected s =
            if s ∈ getCorePhase2 m₁ m₂ q then some (msg s) else none) := by
        intro q
        have hq := hc₁ q
        have hStep : c₂ q = (getCoreCompile A).ftrStep m₂ c₁ q := rfl
        have hRecv : ∀ r, (getCoreCompile A).ftrRecv m₂ c₁ q r =
            if r ∈ ftrHeard m₂ q then
              some (fun s => if s ∈ getCorePhase1 m₁ r then some (msg s) else none)
            else none := by
          intro r
          by_cases hr : r ∈ ftrHeard m₂ q
          · have hr' := mem_ftrHeard_iff.mp hr
            rw [ite_eq_left hr, SyncAlg.ftrRecv_of_ne_of_ne_miss _ _ hr'.1 hr'.2]
            congr 1
            have hr1 := hc₁ r
            funext s
            simp [getCoreCompile, hr1.2.2.2.1, hr1.2.2.2.2 s]
          · rw [ite_eq_right hr, (SyncAlg.ftrRecv_eq_none_iff ..).mpr (by
              rw [mem_ftrHeard_iff] at hr; tauto)]
        have hMerge := mergeCollected_eq_ite
          (own := (c₁ q).internal.collected)
          (recv := (getCoreCompile A).ftrRecv m₂ c₁ q)
          (msg := msg) (ownSet := getCorePhase1 m₁ q) (recvSet := getCorePhase1 m₁)
          (heard := ftrHeard m₂ q) hq.2.2.2.2 hRecv
        rw [hStep]
        refine ⟨hq.1, ?_, ?_, ?_, ?_⟩
        · rw [SyncAlg.ftrStep_out]; simp [getCoreCompile, hq.2.2.2.1, hq.2.1]
        · rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.2.1, hq.2.2.1]
        · rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.2.1]
        · intro s
          have hUpd : ((getCoreCompile A).ftrStep m₂ c₁ q).internal.collected s =
              mergeCollected (c₁ q).internal.collected ((getCoreCompile A).ftrRecv m₂ c₁ q) s := by
            rw [SyncAlg.ftrStep_internal]; simp [getCoreCompile, hq.2.2.2.1]
          rw [hUpd, hMerge s]
          rfl
      -- Phase 3 matches the FTS step at `3 * (t + 1)`.
      intro q
      have hq := hc₂ q
      have hStep : c₃ q = (getCoreCompile A).ftrStep m₃ c₂ q := by
        have hIdx : 3 * (t + 1) = (3 * t + 2) + 1 := by omega
        simp only [c₃, c₂, m₃, hIdx, SyncAlg.ftrExec_succ]
      have hRecv : ∀ r, (getCoreCompile A).ftrRecv m₃ c₂ q r =
          if r ∈ ftrHeard m₃ q then
            some (fun s => if s ∈ getCorePhase2 m₁ m₂ r then some (msg s) else none)
          else none := by
        intro r
        by_cases hr : r ∈ ftrHeard m₃ q
        · have hr' := mem_ftrHeard_iff.mp hr
          rw [ite_eq_left hr, SyncAlg.ftrRecv_of_ne_of_ne_miss _ _ hr'.1 hr'.2]
          congr 1
          have hr2 := hc₂ r
          funext s
          simp [getCoreCompile, hr2.2.2.2.1, hr2.2.2.2.2 s]
        · rw [ite_eq_right hr, (SyncAlg.ftrRecv_eq_none_iff ..).mpr (by
            rw [mem_ftrHeard_iff] at hr; tauto)]
      have hMerge := mergeCollected_eq_ite
        (own := (c₂ q).internal.collected)
        (recv := (getCoreCompile A).ftrRecv m₃ c₂ q)
        (msg := msg) (ownSet := getCorePhase2 m₁ m₂ q) (recvSet := getCorePhase2 m₁ m₂)
        (heard := ftrHeard m₃ q) hq.2.2.2.2 hRecv
      have hSpec := Classical.choose_spec
        (Classical.choose_spec (getCore_exists_fts_move hcard m₁ m₂ m₃))
      have hSimRecvEq :
          (fun s => if s = q then none else
            mergeCollected (c₂ q).internal.collected ((getCoreCompile A).ftrRecv m₃ c₂ q) s) =
          A.ftsRecv (getCoreFtsAdv hcard adv t).1 (getCoreFtsAdv hcard adv t).2 cSim q := by
        funext s
        rw [hMerge s]
        change (if s = q then none else
            if s ∈ getCorePhase3 m₁ m₂ m₃ q then some (msg s) else none) =
          if s = q ∨ (s = (getCoreFtsAdv hcard adv t).1 ∧
              q ∈ (getCoreFtsAdv hcard adv t).2) then none else some (msg s)
        have hIff := hSpec q s
        by_cases hsq : s = q
        · simp [hsq]
        · by_cases hsIn : s ∈ getCorePhase3 m₁ m₂ m₃ q
          · have hNotDrop : ¬ (s = q ∨ (s = (getCoreFtsAdv hcard adv t).1 ∧
                q ∈ (getCoreFtsAdv hcard adv t).2)) := hIff.mp ⟨hsq, hsIn⟩
            rw [ite_eq_right hsq, ite_eq_left hsIn, ite_eq_right hNotDrop]
          · have hDrop : s = q ∨ (s = (getCoreFtsAdv hcard adv t).1 ∧
                q ∈ (getCoreFtsAdv hcard adv t).2) := by
              by_contra h
              exact hsIn (hIff.mpr h).2
            rw [ite_eq_right hsq, ite_eq_right hsIn, ite_eq_left hDrop]
      have hSimNext :
          A.ftsExec inp (getCoreFtsAdv hcard adv) (t + 1) q =
          A.ftsStep (getCoreFtsAdv hcard adv t).1 (getCoreFtsAdv hcard adv t).2 cSim q := rfl
      rw [hStep, hSimNext]
      refine ⟨hq.1, ?_, ?_, ?_⟩
      · change ((getCoreCompile A).update q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q)).sim = _
        have hph : (c₂ q).internal.phase = 2 := hq.2.2.2.1
        have hUpd : (getCoreCompile A).update q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q) =
            ⟨A.update q (c₂ q).input (c₂ q).internal.sim (fun s => if s = q then none else
              mergeCollected (c₂ q).internal.collected ((getCoreCompile A).ftrRecv m₃ c₂ q) s),
              0, fun _ => none⟩ := by
          change (if (c₂ q).internal.phase = 0 then _ else
            if (c₂ q).internal.phase = 1 then _ else _) = _
          rw [hph, ite_eq_right (by decide), ite_eq_right (by decide)]
        rw [hUpd, SyncAlg.ftsStep_internal, hq.1, hq.2.2.1, hSimRecvEq]
      · change ((getCoreCompile A).update q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q)).phase = 0
        have hph : (c₂ q).internal.phase = 2 := hq.2.2.2.1
        have hUpd : (getCoreCompile A).update q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q) =
            ⟨A.update q (c₂ q).input (c₂ q).internal.sim (fun s => if s = q then none else
              mergeCollected (c₂ q).internal.collected ((getCoreCompile A).ftrRecv m₃ c₂ q) s),
              0, fun _ => none⟩ := by
          change (if (c₂ q).internal.phase = 0 then _ else
            if (c₂ q).internal.phase = 1 then _ else _) = _
          rw [hph, ite_eq_right (by decide), ite_eq_right (by decide)]
        rw [hUpd]
      · change writeOnce (c₂ q).out ((getCoreCompile A).output q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q)) = _
        have hph : (c₂ q).internal.phase = 2 := hq.2.2.2.1
        have hOut : (getCoreCompile A).output q (c₂ q).input (c₂ q).internal
            ((getCoreCompile A).ftrRecv m₃ c₂ q) =
            A.output q (c₂ q).input (c₂ q).internal.sim (fun s => if s = q then none else
              mergeCollected (c₂ q).internal.collected ((getCoreCompile A).ftrRecv m₃ c₂ q) s) := by
          change (if (c₂ q).internal.phase = 0 then none else
            if (c₂ q).internal.phase = 1 then none else _) = _
          rw [hph, ite_eq_right (by decide), ite_eq_right (by decide)]
        rw [hOut, SyncAlg.ftsStep_out, hq.1, hq.2.1, hq.2.2.1, hSimRecvEq]
  intro t q
  have hm := hMain t q
  dsimp only at hm
  have h1out : ((getCoreCompile A).ftrExec inp adv (3 * t + 1) q).out =
      (A.ftsExec inp (getCoreFtsAdv hcard adv) t q).out := by
    change writeOnce (((getCoreCompile A).ftrExec inp adv) (3 * t) q).out
      (if (((getCoreCompile A).ftrExec inp adv) (3 * t) q).internal.phase = 0
        then none else _) = _
    rw [hm.2.2.1, hm.2.2.2]
    simp
  have h1phase : ((getCoreCompile A).ftrExec inp adv (3 * t + 1) q).internal.phase = 1 := by
    change (if (((getCoreCompile A).ftrExec inp adv) (3 * t) q).internal.phase = 0
      then ({ sim := _, phase := (1 : Fin 3), collected := _ } : GetCoreState P S M)
      else _).phase = 1
    rw [hm.2.2.1]
    simp
  have h2out : ((getCoreCompile A).ftrExec inp adv (3 * t + 2) q).out =
      (A.ftsExec inp (getCoreFtsAdv hcard adv) t q).out := by
    change writeOnce (((getCoreCompile A).ftrExec inp adv) (3 * t + 1) q).out
      (if (((getCoreCompile A).ftrExec inp adv) (3 * t + 1) q).internal.phase = 0
        then none else if (((getCoreCompile A).ftrExec inp adv) (3 * t + 1) q).internal.phase = 1
        then none else _) = _
    rw [h1phase, h1out]
    simp
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2, h1out, h2out⟩

/-- **Section 3.1.2 (`main.tex:293-333`)**: When `n > 2`, the fail-to-receive model simulates the
fail-to-send model (`fail-to-send ≤ fail-to-receive`) via the 3-phase get-core compiler. -/
theorem fts_simulates_by_ftr {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : Simulates.{u, v} P .fts .ftr := by
  refine ⟨fun ⟨S, M, A⟩ hTerm => ?_⟩
  let algA : ModelAlg P _ .ftr := ⟨GetCoreState P S M, P → Option M, getCoreCompile A⟩
  refine ⟨algA, ?_, ?_⟩
  · intro inp adv p
    rcases hTerm inp (ULift.up (getCoreFtsAdv hcard adv.down)) p with ⟨t, v, hv⟩
    have hInv := getCoreCompile_invariant hcard A inp adv.down t p
    exact ⟨3 * t, v, by simpa [hInv.2.2.2.1] using hv⟩
  · intro inp adv
    refine ⟨ULift.up (getCoreFtsAdv hcard adv.down), ?_, ?_⟩
    · have hlive : (adv : ModelExec algA inp).allLiveOutput := by
        intro p
        rcases hTerm inp (ULift.up (getCoreFtsAdv hcard adv.down)) p with ⟨t, v, hv⟩
        have hInv := getCoreCompile_invariant hcard A inp adv.down t p
        exact ⟨3 * t, v, by simpa [hInv.2.2.2.1] using hv⟩
      exact ModelExec.outputs_nonempty (by omega) adv hlive
    · intro w hw
      rcases hw with ⟨r, p, hp⟩
      have hDiv : r = 3 * (r / 3) + r % 3 := (Nat.div_add_mod r 3).symm
      have hInv := getCoreCompile_invariant hcard A inp adv.down (r / 3) p
      have hMod : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases hMod with h0 | h1 | h2
      · rw [hDiv, h0, Nat.add_zero] at hp
        exact ⟨r / 3, p, by simpa [hInv.2.2.2.1] using hp⟩
      · rw [hDiv, h1] at hp
        exact ⟨r / 3, p, hInv.2.2.2.2.1.symm.trans hp⟩
      · rw [hDiv, h2] at hp
        exact ⟨r / 3, p, hInv.2.2.2.2.2.symm.trans hp⟩

/-- **Section 3.1 (`main.tex:286-333`)**: For `n > 2`, the fail-to-send and fail-to-receive models
are equivalent (`fail-to-send ≡ fail-to-receive`). -/
theorem fts_equiv_ftr {P : Type u} [Fintype P] [DecidableEq P]
    (hcard : 3 ≤ Fintype.card P) : ModelEquiv.{u, v} P .fts .ftr :=
  ⟨fts_simulates_by_ftr hcard, ftr_simulates_by_fts (by omega)⟩

/-! ### Counterexample: Literal No-Self-Retention Reading of Get-Core (`main.tex:305-315`) -/

/-- Literal phase 1 of `main.tex:305` under `main.tex:201` (without self-inclusion): only messages
received from other processes. -/
@[expose] def literalGetCorePhase1 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ : P → Option P) (p : P) : Finset P :=
  ftrHeard miss₁ p

/-- Literal phase 2 of `main.tex:307` (without self-retention): union of phase-1 sets received from
other processes. -/
@[expose] def literalGetCorePhase2 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ miss₂ : P → Option P) (p : P) : Finset P :=
  (ftrHeard miss₂ p).biUnion (literalGetCorePhase1 miss₁)

/-- Literal phase 3 of `main.tex:309-310` (without self-retention): union of phase-2 sets received
from other processes. -/
@[expose] def literalGetCorePhase3 {P : Type u} [Fintype P] [DecidableEq P]
    (miss₁ miss₂ miss₃ : P → Option P) (p : P) : Finset P :=
  (ftrHeard miss₃ p).biUnion (literalGetCorePhase2 miss₁ miss₂)

/-- **Counterexample (`main.tex:201, 305-315`)**: On `Fin 3` (`n = 3 > 2`), under the
literal reading of `main.tex:305-310` without self-retention across phases 1–3, the cyclic
fail-to-receive omission schedule `q ↦ some (q + 1)` leaves every process `q` with only `{q}` at
the end of phase 3, so no nonempty set `S` (in particular no set of size `n - 1 = 2`) is contained
in every process's simulated received set. -/
theorem literalGetCore_emulation_false :
    ∃ miss₁ miss₂ miss₃ : Fin 3 → Option (Fin 3),
      (∀ q : Fin 3, literalGetCorePhase3 miss₁ miss₂ miss₃ q = {q}) ∧
      ¬ ∃ S : Finset (Fin 3), S.card = 2 ∧
        ∀ q : Fin 3, S ⊆ literalGetCorePhase3 miss₁ miss₂ miss₃ q := by
  let miss : Fin 3 → Option (Fin 3) := fun q => some (q + 1)
  refine ⟨miss, miss, miss, ?_, ?_⟩
  · intro q
    fin_cases q <;> decide
  · rintro ⟨S, hCard, hSub⟩
    have h0 : S ⊆ {0} := by
      have := hSub 0
      have hEq : literalGetCorePhase3 miss miss miss 0 = {0} := by decide
      rwa [hEq] at this
    have hLe : S.card ≤ 1 := by
      calc S.card ≤ ({0} : Finset (Fin 3)).card := Finset.card_le_card h0
      _ = 1 := rfl
    omega

end

end Papers.arxiv_2305_02295
