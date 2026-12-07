module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishnu Murali, Ashutosh Trivedi, Majid
   Zamani, "Co-Buchi Barrier Certificates for Discrete-time Dynamical Systems",
   arXiv:2311.07695v1, https://arxiv.org/abs/2311.07695. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_07695.Product
public import Cslib.Foundations.Semantics.LTS.Execution

import Mathlib.Tactic.Linarith

/-!
# The Lifting Theorem: Subsuming the State Triplet Approach

This module formalizes Section 7 of Murali, Trivedi, and Zamani,
*Co-Büchi Barrier Certificates for Discrete-time Dynamical Systems* (`arXiv:2311.07695v1`,
`main.tex:613-864`).

## Main definitions

- `Papers.arxiv_2311_07695.ReachableFromAccept`: states reachable from `Q_{Acc}` in at least
  one step (`main.tex:630`).
- `Papers.arxiv_2311_07695.unroll`: the unrolled NBA `\Aa'_b = (\Sigma, Q', Q_0, \delta',
  Q'_{Acc})` obtained by unrolling cycles leaving accepting states (`main.tex:629-641`).
- `Papers.arxiv_2311_07695.StateTriplet`, `Papers.arxiv_2311_07695.IsTripletBarrier`, and
  `Papers.arxiv_2311_07695.StateTripletProof`: the state triplet approach (`main.tex:694,
  738-746, 771`).
- `Papers.arxiv_2311_07695.CounterReachable`: inductive reachability in the counter-extended
  synchronous product used to construct the lifted CBBC.

## Main results

- `Papers.arxiv_2311_07695.language_unroll`: `L(\Aa'_b) = L(\Aa_b)` (`main.tex:629`).
- `Papers.arxiv_2311_07695.unroll_start_disjoint_accept`: `Q'_0 ∩ Q'_{Acc} = ∅` (`main.tex:821`).
- `Papers.arxiv_2311_07695.double_unroll_triplet_labels`: repeating the unrolling construction
  introduces no new state-triplet label pairs (`main.tex:695-710`).
- `Papers.arxiv_2311_07695.isBarrierCertificate_max` and
  `Papers.arxiv_2311_07695.isBarrierCertificate_min`: merging two barrier certificates sharing
  an incoming or outgoing label (`main.tex:778-783`).
- `Papers.arxiv_2311_07695.traces_disjoint_buchi_of_stateTripletProof`: soundness of the state
  triplet approach (`main.tex:694`).
- `Papers.arxiv_2311_07695.lifting_theorem_unroll` and
  `Papers.arxiv_2311_07695.lifting_theorem`: Theorem 4 (The Lifting Theorem, `thm:subsumption`,
  `main.tex:618-621`), producing both a `k = 0` product CBBC on `\Aa'_b` and a `k = 1` product
  CBBC directly on the original NBA `\Aa_b`.
-/

public section

open Filter Set
open Cslib Cslib.Automata Cslib.Automata.NA Cslib.Automata.ωAcceptor

namespace Papers.arxiv_2311_07695

variable {X Q Symbol : Type*}

/-! ### Unrolling accepting-state cycles (Section 7.1, `main.tex:629-641`) -/

/-- A state `q` is reachable from `A.accept` if there is a nonempty multi-step transition from
some accepting state `q₀ ∈ A.accept` to `q` (`main.tex:630`). -/
def ReachableFromAccept (A : NA.Buchi Q Symbol) (q : Q) : Prop :=
  ∃ q₀ ∈ A.accept, ∃ w : List Symbol, w ≠ [] ∧ A.MTr q₀ w q

/-- One-step reachability from an accepting state. -/
theorem reachableFromAccept_of_tr {A : NA.Buchi Q Symbol} {q₀ q : Q} {a : Symbol}
    (hq₀ : q₀ ∈ A.accept) (htr : A.Tr q₀ a q) : ReachableFromAccept A q :=
  ⟨q₀, hq₀, [a], List.cons_ne_nil a [], LTS.MTr.single _ htr⟩

/-- Reachability from `A.accept` is preserved along transitions. -/
theorem ReachableFromAccept.step {A : NA.Buchi Q Symbol} {q q' : Q} {a : Symbol}
    (hq : ReachableFromAccept A q) (htr : A.Tr q a q') : ReachableFromAccept A q' := by
  obtain ⟨q₀, hq₀, w, hne, hmtr⟩ := hq
  exact ⟨q₀, hq₀, w ++ [a], by simp, hmtr.stepR _ htr⟩

/-- State type `Q'` of the unrolled automaton `\Aa'_b`: original states `Q` plus primed copies of
states reachable from `A.accept` (`main.tex:630`). -/
abbrev UnrollState (A : NA.Buchi Q Symbol) : Type _ :=
  Q ⊕ { q : Q // ReachableFromAccept A q }

/-- Projection from `UnrollState A` back to `Q`. -/
def unrollProj {A : NA.Buchi Q Symbol} : UnrollState A → Q :=
  Sum.elim id Subtype.val

/-- The unrolled NBA `\Aa'_b = (\Sigma, Q', Q_0, \delta', Q'_{Acc})` (`main.tex:629-641`):
transitions leaving `Q_{Acc}` are redirected into the primed copy, and accepting states are the
primed copies of accepting states reachable from `Q_{Acc}`. -/
def unroll (A : NA.Buchi Q Symbol) : NA.Buchi (UnrollState A) Symbol where
  Tr p₁ a p₂ :=
    match p₁, p₂ with
    | Sum.inl q₁, Sum.inl q₂ => q₁ ∉ A.accept ∧ A.Tr q₁ a q₂
    | Sum.inl q₁, Sum.inr q₂ => q₁ ∈ A.accept ∧ A.Tr q₁ a q₂.1
    | Sum.inr q₁, Sum.inr q₂ => A.Tr q₁.1 a q₂.1
    | Sum.inr _, Sum.inl _ => False
  start := Sum.inl '' A.start
  accept := { p : UnrollState A | ∃ q : { r : Q // ReachableFromAccept A r },
    p = Sum.inr q ∧ q.1 ∈ A.accept }

/-- `unrollProj` is a transition homomorphism from `unroll A` to `A`. -/
theorem unroll_tr_proj {A : NA.Buchi Q Symbol} {p₁ p₂ : UnrollState A} {a : Symbol}
    (htr : (unroll A).Tr p₁ a p₂) : A.Tr (unrollProj p₁) a (unrollProj p₂) := by
  cases p₁ with
  | inl q₁ =>
    cases p₂ with
    | inl q₂ => exact htr.2
    | inr q₂ => exact htr.2
  | inr q₁ =>
    cases p₂ with
    | inl q₂ => exact False.elim htr
    | inr q₂ => exact htr

/-- Characterization of initial states of `unroll A`. -/
theorem mem_unroll_start_iff {A : NA.Buchi Q Symbol} {p : UnrollState A} :
    p ∈ (unroll A).start ↔ ∃ q ∈ A.start, Sum.inl q = p := by rfl

/-- Characterization of accepting states of `unroll A`. -/
theorem mem_unroll_accept_iff {A : NA.Buchi Q Symbol} {p : UnrollState A} :
    p ∈ (unroll A).accept ↔
      ∃ q : { r : Q // ReachableFromAccept A r }, p = Sum.inr q ∧ q.1 ∈ A.accept := by rfl

/-- Transitions in `unroll A` between two unprimed states. -/
theorem unroll_tr_inl_inl {A : NA.Buchi Q Symbol} {q₁ q₂ : Q} {a : Symbol} :
    (unroll A).Tr (Sum.inl q₁) a (Sum.inl q₂) ↔ q₁ ∉ A.accept ∧ A.Tr q₁ a q₂ := by rfl

/-- Transitions in `unroll A` from an unprimed state to a primed state. -/
theorem unroll_tr_inl_inr {A : NA.Buchi Q Symbol} {q₁ : Q}
    {q₂ : { r : Q // ReachableFromAccept A r }} {a : Symbol} :
    (unroll A).Tr (Sum.inl q₁) a (Sum.inr q₂) ↔ q₁ ∈ A.accept ∧ A.Tr q₁ a q₂.1 := by rfl

/-- Transitions in `unroll A` between two primed states. -/
theorem unroll_tr_inr_inr {A : NA.Buchi Q Symbol}
    {q₁ q₂ : { r : Q // ReachableFromAccept A r }} {a : Symbol} :
    (unroll A).Tr (Sum.inr q₁) a (Sum.inr q₂) ↔ A.Tr q₁.1 a q₂.1 := by rfl

/-- There are no transitions in `unroll A` from a primed state back to an unprimed state. -/
theorem not_unroll_tr_inr_inl {A : NA.Buchi Q Symbol}
    {q₁ : { r : Q // ReachableFromAccept A r }} {q₂ : Q} {a : Symbol} :
    ¬ (unroll A).Tr (Sum.inr q₁) a (Sum.inl q₂) := by intro h; exact h

/-- No initial state of `unroll A` is an accepting state (`main.tex:821`). -/
theorem unroll_start_disjoint_accept (A : NA.Buchi Q Symbol) :
    (unroll A).start ∩ (unroll A).accept = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro ⟨q, _, rfl⟩ ⟨r, hr, _⟩
  exact Sum.inl_ne_inr hr

/-- Language preservation of unrolling (`main.tex:629`): `L(\Aa'_b) = L(\Aa_b)`. -/
theorem language_unroll (A : NA.Buchi Q Symbol) : language (unroll A) = language A := by
  apply ωLanguage.mem_ext
  intro w
  rw [mem_language, mem_language]
  constructor
  · rintro ⟨ρ', hrun', hfreq'⟩
    refine ⟨ρ'.map unrollProj, ⟨?_, fun t ↦ unroll_tr_proj (hrun'.trans t)⟩, ?_⟩
    · obtain ⟨q₀, hq₀, heq⟩ := hrun'.start
      change unrollProj (ρ' 0) ∈ A.start
      rw [← heq]
      exact hq₀
    · refine hfreq'.mono fun t ht ↦ ?_
      obtain ⟨r, hr, hacc⟩ := ht
      change unrollProj (ρ' t) ∈ A.accept
      rw [hr]
      exact hacc
  · rintro ⟨ρ, hrun, hfreq⟩
    classical
    have hex : ∃ t : ℕ, ρ t ∈ A.accept := by
      obtain ⟨t, _, ht⟩ := Filter.frequently_atTop.mp hfreq 0
      exact ⟨t, ht⟩
    let t₀ : ℕ := Nat.find hex
    have ht₀ : ρ t₀ ∈ A.accept := Nat.find_spec hex
    have hmin : ∀ j < t₀, ρ j ∉ A.accept := fun j hj ↦ Nat.find_min hex hj
    have hreach : ∀ t : ℕ, t₀ < t → ReachableFromAccept A (ρ t) := fun t hlt ↦ by
      have hmtr := hrun.trans.extract_mTr (Nat.le_of_lt hlt)
      refine ⟨ρ t₀, ht₀, w.extract t₀ t, ?_, hmtr⟩
      intro hnil
      have hlen : (w.extract t₀ t).length = t - t₀ := ωSequence.length_extract
      rw [hnil, List.length_nil] at hlen
      omega
    let ρ' : ωSequence (UnrollState A) :=
      ⟨fun t ↦ if h : t₀ < t then Sum.inr ⟨ρ t, hreach t h⟩ else Sum.inl (ρ t)⟩
    refine ⟨ρ', ⟨?_, ?_⟩, ?_⟩
    · change (if h : t₀ < 0 then Sum.inr ⟨ρ 0, hreach 0 h⟩ else Sum.inl (ρ 0)) ∈ Sum.inl '' A.start
      have hnot : ¬ t₀ < 0 := Nat.not_lt_zero t₀
      simp only [hnot, ↓reduceDIte]
      exact ⟨ρ 0, hrun.start, rfl⟩
    · intro t
      change (unroll A).Tr
        (if h : t₀ < t then Sum.inr ⟨ρ t, hreach t h⟩ else Sum.inl (ρ t)) (w t)
        (if h : t₀ < t + 1 then Sum.inr ⟨ρ (t + 1), hreach (t + 1) h⟩ else Sum.inl (ρ (t + 1)))
      by_cases ht1 : t₀ < t
      · have ht2 : t₀ < t + 1 := Nat.lt_trans ht1 (Nat.lt_succ_self t)
        simp only [ht1, ht2, ↓reduceDIte]
        exact hrun.trans t
      · by_cases ht2 : t₀ < t + 1
        · have heq : t = t₀ := by omega
          simp only [ht1, ht2, ↓reduceDIte]
          exact ⟨heq ▸ ht₀, hrun.trans t⟩
        · have hlt : t < t₀ := by omega
          simp only [ht1, ht2, ↓reduceDIte]
          exact ⟨hmin t hlt, hrun.trans t⟩
    · have hev : ∀ᶠ t in atTop, t₀ < t :=
        Filter.eventually_atTop.mpr ⟨t₀ + 1, fun t ht ↦ by omega⟩
      refine (hfreq.and_eventually hev).mono fun t ⟨hacc, hlt⟩ ↦ ?_
      change (if h : t₀ < t then Sum.inr ⟨ρ t, hreach t h⟩ else Sum.inl (ρ t)) ∈ (unroll A).accept
      simp only [hlt, ↓reduceDIte]
      exact ⟨⟨ρ t, hreach t hlt⟩, rfl, hacc⟩

/-! ### State triplets and double-unrolling invariance (`main.tex:695-710, 771-786`) -/

/-- A state triplet (edge pair) `q₁ --a--> q₂ --b--> q₃` in an automaton `A` (`main.tex:771`). -/
@[ext]
structure StateTriplet (A : NA.Buchi Q Symbol) where
  /-- Source state `q_i`. -/
  q₁ : Q
  /-- Middle state `q'_i`. -/
  q₂ : Q
  /-- Target state `q''_i`. -/
  q₃ : Q
  /-- Incoming edge label `a_i`. -/
  a : Symbol
  /-- Outgoing edge label `b_i`. -/
  b : Symbol
  /-- First transition `q₂ ∈ δ(q₁, a)`. -/
  tr₁ : A.Tr q₁ a q₂
  /-- Second transition `q₃ ∈ δ(q₂, b)`. -/
  tr₂ : A.Tr q₂ b q₃

/-- Repeating the unrolling construction adds no new state-triplet label pairs
(`main.tex:695-710`): every state triplet in `unroll (unroll A)` projects to a state triplet in
`unroll A` with identical labels `(a, b)`. -/
theorem double_unroll_triplet_labels (A : NA.Buchi Q Symbol)
    (T : StateTriplet (unroll (unroll A))) :
    ∃ T' : StateTriplet (unroll A), T'.a = T.a ∧ T'.b = T.b :=
  ⟨{ q₁ := unrollProj T.q₁
     q₂ := unrollProj T.q₂
     q₃ := unrollProj T.q₃
     a := T.a
     b := T.b
     tr₁ := unroll_tr_proj T.tr₁
     tr₂ := unroll_tr_proj T.tr₂ }, rfl, rfl⟩

/-- Merging two barrier certificates sharing the initial set by taking their pointwise maximum
(`main.tex:778-780`). -/
theorem isBarrierCertificate_max {S : DiscreteSystem X} {U₁ U₂ : Set X} {B₁ B₂ : X → ℝ}
    (h₁ : IsBarrierCertificate S U₁ B₁) (h₂ : IsBarrierCertificate S U₂ B₂) :
    IsBarrierCertificate S (U₁ ∪ U₂) (fun x ↦ max (B₁ x) (B₂ x)) where
  init_nonpos x hx := max_le (h₁.init_nonpos x hx) (h₂.init_nonpos x hx)
  unsafe_pos x hx := by
    rcases hx with hx₁ | hx₂
    · exact lt_of_lt_of_le (h₁.unsafe_pos x hx₁) (le_max_left _ _)
    · exact lt_of_lt_of_le (h₂.unsafe_pos x hx₂) (le_max_right _ _)
  step_noninc x hx := by
    have h1 := h₁.step_noninc x hx
    have h2 := h₂.step_noninc x hx
    have hle : max (B₁ (S.step x)) (B₂ (S.step x)) ≤ max (B₁ x) (B₂ x) :=
      max_le_max (by linarith) (by linarith)
    linarith

/-- Merging two barrier certificates sharing the unsafe set by taking their pointwise minimum
(`main.tex:781-783`). -/
theorem isBarrierCertificate_min {X : Type*} {stateSet I₁ I₂ U : Set X}
    {step : X → X} (hI₁ : I₁ ⊆ stateSet) (hI₂ : I₂ ⊆ stateSet)
    (hmap : Set.MapsTo step stateSet stateSet) {B₁ B₂ : X → ℝ}
    (h₁ : IsBarrierCertificate ⟨stateSet, I₁, hI₁, step, hmap⟩ U B₁)
    (h₂ : IsBarrierCertificate ⟨stateSet, I₂, hI₂, step, hmap⟩ U B₂) :
    IsBarrierCertificate ⟨stateSet, I₁ ∪ I₂, Set.union_subset hI₁ hI₂, step, hmap⟩ U
      (fun x ↦ min (B₁ x) (B₂ x)) where
  init_nonpos x hx := by
    rcases hx with hx₁ | hx₂
    · exact le_trans (min_le_left _ _) (h₁.init_nonpos x hx₁)
    · exact le_trans (min_le_right _ _) (h₂.init_nonpos x hx₂)
  unsafe_pos x hx := lt_min (h₁.unsafe_pos x hx) (h₂.unsafe_pos x hx)
  step_noninc x hx := by
    have h1 := h₁.step_noninc x hx
    have h2 := h₂.step_noninc x hx
    have hle : min (B₁ (step x)) (B₂ (step x)) ≤ min (B₁ x) (B₂ x) :=
      min_le_min (by linarith) (by linarith)
    linarith

/-! ### State triplet cutting and proof certificates (`main.tex:694, 738-746, 771`) -/

/-- A barrier certificate `B : X → ℝ` cuts a state triplet `T` of `A` under labeling `L` if `B` is
a standard barrier certificate (Definition 2.1) for `S` with initial set `{x ∈ \Xx | L x = T.a}`
and unsafe set `{x ∈ \Xx | L x = T.b}` (`main.tex:741, 771`). -/
def IsTripletBarrier (S : DiscreteSystem X) (L : X → Symbol) {A : NA.Buchi Q Symbol}
    (T : StateTriplet A) (B : X → ℝ) : Prop :=
  IsBarrierCertificate
    { stateSet := S.stateSet
      init := { x ∈ S.stateSet | L x = T.a }
      init_subset := fun _ hx ↦ hx.1
      step := S.step
      step_mapsTo := S.step_mapsTo }
    { x ∈ S.stateSet | L x = T.b } B

/-- Characterization of `IsTripletBarrier`. -/
theorem isTripletBarrier_iff {S : DiscreteSystem X} {L : X → Symbol} {A : NA.Buchi Q Symbol}
    {T : StateTriplet A} {B : X → ℝ} :
    IsTripletBarrier S L T B ↔
      (∀ x ∈ S.stateSet, L x = T.a → B x ≤ 0) ∧
      (∀ x ∈ S.stateSet, L x = T.b → 0 < B x) ∧
      (∀ x ∈ S.stateSet, B (S.step x) - B x ≤ 0) := by
  constructor
  · intro h
    exact ⟨fun x hx hL ↦ h.init_nonpos x ⟨hx, hL⟩, fun x hx hL ↦ h.unsafe_pos x ⟨hx, hL⟩,
      h.step_noninc⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun x hx ↦ h1 x hx.1 hx.2, fun x hx ↦ h2 x hx.1 hx.2, h3⟩

/-- A state triplet `T` occurs along a finite execution `(μs, ss)` if there is a position `j`
matching `(ss[j], μs[j], ss[j + 1], μs[j + 1], ss[j + 2]) = (T.q₁, T.a, T.q₂, T.b, T.q₃)`. -/
def StateTriplet.OccursIn {A : NA.Buchi Q Symbol} (T : StateTriplet A)
    (μs : List Symbol) (ss : List Q) : Prop :=
  ∃ (j : ℕ) (hμ : j + 1 < μs.length) (hss : j + 2 < ss.length),
    ss[j] = T.q₁ ∧ μs[j] = T.a ∧ ss[j + 1] = T.q₂ ∧ μs[j + 1] = T.b ∧ ss[j + 2] = T.q₃

/-- Characterization of `StateTriplet.OccursIn`. -/
theorem StateTriplet.occursIn_iff {A : NA.Buchi Q Symbol} {T : StateTriplet A}
    {μs : List Symbol} {ss : List Q} :
    T.OccursIn μs ss ↔
      ∃ (j : ℕ) (hμ : j + 1 < μs.length) (hss : j + 2 < ss.length),
        ss[j] = T.q₁ ∧ μs[j] = T.a ∧ ss[j + 1] = T.q₂ ∧ μs[j + 1] = T.b ∧ ss[j + 2] = T.q₃ := by
  rfl

/-- A state-triplet proof witnessing that no trace of `S` under `L` lies in `L(A)`: a finite family
of `count` state triplets `T₁, ..., T_m` in `unroll A` and barrier certificates `B₁, ..., B_m`
cutting every simple path in `unroll A` from `(unroll A).start` to `(unroll A).accept`
(`main.tex:620, 694, 771`). -/
structure StateTripletProof (S : DiscreteSystem X) (L : X → Symbol) (A : NA.Buchi Q Symbol) where
  /-- Number `m` of barrier certificates. -/
  count : ℕ
  /-- The cut state triplets in `unroll A`. -/
  triplets : Fin count → StateTriplet (unroll A)
  /-- The associated barrier certificates `B₁, ..., B_m`. -/
  barriers : Fin count → (X → ℝ)
  /-- Each `barriers i` is a valid barrier certificate for `triplets i`. -/
  valid : ∀ i : Fin count, IsTripletBarrier S L (triplets i) (barriers i)
  /-- Every simple execution (`ss.Nodup`) from `(unroll A).start` to `(unroll A).accept` contains
  one of the cut triplets. -/
  cuts_all_simple : ∀ (q₀ : UnrollState A) (μs : List Symbol) (qf : UnrollState A)
      (ss : List (UnrollState A)),
    (unroll A).Execution q₀ μs qf ss →
    q₀ ∈ (unroll A).start → qf ∈ (unroll A).accept → ss.Nodup →
    ∃ i : Fin count, (triplets i).OccursIn μs ss

/-! ### Loop erasure preserving time-ordered trajectory labels -/

private theorem iterate_step_mem {S : DiscreteSystem X} {x₀ : X} (hx₀ : x₀ ∈ S.stateSet) (t : ℕ) :
    S.step^[t] x₀ ∈ S.stateSet := by
  induction t with
  | zero => exact hx₀
  | succ t ih => rw [Function.iterate_succ_apply']; exact S.step_mapsTo ih

private theorem tripletBarrier_forbids_ordered_times {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {T : StateTriplet A} {B : X → ℝ}
    (hB : IsTripletBarrier S L T B) {x₀ : X} (hx₀ : x₀ ∈ S.stateSet) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) (h1 : L (S.step^[t₁] x₀) = T.a) (h2 : L (S.step^[t₂] x₀) = T.b) : False := by
  have hx1 : S.step^[t₁] x₀ ∈ S.stateSet := iterate_step_mem hx₀ t₁
  have hx2 : S.step^[t₂] x₀ ∈ S.stateSet := iterate_step_mem hx₀ t₂
  let S' : DiscreteSystem X :=
    { stateSet := S.stateSet
      init := { x ∈ S.stateSet | L x = T.a }
      init_subset := fun _ hx ↦ hx.1
      step := S.step
      step_mapsTo := S.step_mapsTo }
  have hxs : S'.IsStateSeq (S'.stateSeq (S.step^[t₁] x₀)) :=
    S'.isStateSeq_stateSeq ⟨hx1, h1⟩
  have hnonpos : B (S'.stateSeq (S.step^[t₁] x₀) (t₂ - t₁)) ≤ 0 :=
    hB.eval_nonpos hxs (t₂ - t₁)
  have heq : S'.stateSeq (S.step^[t₁] x₀) (t₂ - t₁) = S.step^[t₂] x₀ := by
    rw [hxs.eq_iterate (t₂ - t₁), DiscreteSystem.stateSeq_zero]
    change S.step^[t₂ - t₁] (S.step^[t₁] x₀) = S.step^[t₂] x₀
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  rw [heq] at hnonpos
  have hpos : 0 < B (S.step^[t₂] x₀) := hB.unsafe_pos _ ⟨hx2, h2⟩
  linarith

private theorem exists_dup_indices {α : Type*} {l : List α} (h : ¬ l.Nodup) :
    ∃ (i j : ℕ) (hi : i < l.length) (hj : j < l.length), i < j ∧ l[i] = l[j] := by
  classical
  rw [List.nodup_iff_injective_getElem] at h
  unfold Function.Injective at h
  push Not at h
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, heq, hne⟩ := h
  have hne' : i ≠ j := fun hij ↦ hne (Fin.ext hij)
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · exact ⟨i, j, hi, hj, hlt, heq⟩
  · exact ⟨j, i, hj, hi, hgt, heq.symm⟩

private theorem exists_simple_subexecution_of_timed {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {x₀ : X} {q₀ qf : Q} :
    ∀ (n : ℕ) (μs : List Symbol) (ss : List Q), ss.length = n →
      A.Execution q₀ μs qf ss →
      (∃ τ : ℕ → ℕ, (∀ r₁ r₂, r₁ < r₂ → r₂ < μs.length → τ r₁ < τ r₂) ∧
        ∀ (r : ℕ) (hr : r < μs.length), μs[r] = L (S.step^[τ r] x₀)) →
      ∃ (μs' : List Symbol) (ss' : List Q) (τ' : ℕ → ℕ),
        A.Execution q₀ μs' qf ss' ∧ ss'.Nodup ∧
        (∀ r₁ r₂, r₁ < r₂ → r₂ < μs'.length → τ' r₁ < τ' r₂) ∧
        ∀ (r : ℕ) (hr : r < μs'.length), μs'[r] = L (S.step^[τ' r] x₀) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μs ss hlen hex ⟨τ, hτ_mono, hτ_lab⟩
    classical
    by_cases hnd : ss.Nodup
    · exact ⟨μs, ss, τ, hex, hnd, hτ_mono, hτ_lab⟩
    · obtain ⟨i, j, hi, hj, hij, hss_eq⟩ := exists_dup_indices hnd
      have hss_len : ss.length = μs.length + 1 := hex.length
      let ss' : List Q := ss.take (i + 1) ++ ss.drop (j + 1)
      let μs' : List Symbol := μs.take i ++ μs.drop j
      let τ' : ℕ → ℕ := fun r ↦ if r < i then τ r else τ (r + (j - i))
      have hlen_ss' : ss'.length = ss.length - (j - i) := by
        simp only [ss', List.length_append, List.length_take, List.length_drop]
        omega
      have hlen_μs' : μs'.length = μs.length - (j - i) := by
        simp only [μs', List.length_append, List.length_take, List.length_drop]
        omega
      have hss'_len : ss'.length = μs'.length + 1 := by omega
      have hss'_lt : ss'.length < n := by omega
      have hss'_get : ∀ (k : ℕ) (hk : k < ss'.length),
          ss'[k] = if h : k ≤ i then ss[k]'(by omega) else ss[k + (j - i)]'(by omega) := by
        intro k hk
        simp only [ss']
        by_cases hki : k ≤ i
        · have hk1 : k < (ss.take (i + 1)).length := by simp; omega
          rw [List.getElem_append_left hk1, List.getElem_take]
          simp [hki]
        · have hk1 : (ss.take (i + 1)).length ≤ k := by simp; omega
          rw [List.getElem_append_right hk1, List.getElem_drop]
          simp only [hki, ↓reduceDIte]
          congr 1
          simp only [List.length_take]
          omega
      have hμs'_get : ∀ (k : ℕ) (hk : k < μs'.length),
          μs'[k] = if h : k < i then μs[k]'(by omega) else μs[k + (j - i)]'(by omega) := by
        intro k hk
        simp only [μs']
        by_cases hki : k < i
        · have hk1 : k < (μs.take i).length := by simp; omega
          rw [List.getElem_append_left hk1, List.getElem_take]
          simp [hki]
        · have hk1 : (μs.take i).length ≤ k := by simp; omega
          rw [List.getElem_append_right hk1, List.getElem_drop]
          simp only [hki, ↓reduceDIte]
          congr 1
          simp only [List.length_take]
          omega
      have hex' : A.Execution q₀ μs' qf ss' := by
        refine LTS.Execution.mk hss'_len ?_ ?_ ?_
        · rw [hss'_get 0 (by omega)]
          simp only [Nat.zero_le, ↓reduceDIte]
          exact hex.start
        · rw [hss'_get (ss'.length - 1) (by omega)]
          by_cases hle : ss'.length - 1 ≤ i
          · have hj_last : j = ss.length - 1 := by
              simp only [ss', List.length_append, List.length_take, List.length_drop] at hle
              omega
            have hi_eq : ss'.length - 1 = i := by
              simp only [ss', List.length_append, List.length_take, List.length_drop] at hle ⊢
              omega
            simp only [hle, ↓reduceDIte]
            calc ss[ss'.length - 1]'(by omega) = ss[i] := by congr 1
              _ = ss[j] := hss_eq
              _ = ss[ss.length - 1]'(by omega) := by congr 1
              _ = qf := hex.last
          · simp only [hle, ↓reduceDIte]
            have hidx : ss'.length - 1 + (j - i) = ss.length - 1 := by
              simp only [ss', List.length_append, List.length_take, List.length_drop] at hle ⊢
              omega
            simpa [hidx] using hex.last
        · intro k hk
          rw [hss'_get k (by omega), hμs'_get k hk, hss'_get (k + 1) (by omega)]
          by_cases hki : k < i
          · have hk1 : k ≤ i := Nat.le_of_lt hki
            have hk2 : k + 1 ≤ i := hki
            simp only [hki, hk1, hk2, ↓reduceDIte]
            exact hex.trans k (by omega)
          · by_cases hkeq : k = i
            · have hk1 : k ≤ i := Nat.le_of_eq hkeq
              have hk2 : ¬ k + 1 ≤ i := by omega
              simp only [hki, hk1, hk2, ↓reduceDIte]
              have hsrc : ss[k]'(by omega) = ss[j] := by
                simpa [hkeq] using hss_eq
              have hidx1 : k + (j - i) = j := by omega
              have hidx2 : k + 1 + (j - i) = j + 1 := by omega
              rw [hsrc]
              simpa [hidx1, hidx2] using hex.trans j (by omega)
            · have hk1 : ¬ k ≤ i := by omega
              have hk2 : ¬ k + 1 ≤ i := by omega
              simp only [hki, hk1, hk2, ↓reduceDIte]
              have hidx2 : k + 1 + (j - i) = k + (j - i) + 1 := by omega
              simpa [hidx2] using hex.trans (k + (j - i)) (by omega)
      refine ih ss'.length hss'_lt μs' ss' rfl hex' ⟨τ', ?_, ?_⟩
      · intro r₁ r₂ hr₁₂ hr₂
        simp only [τ']
        split_ifs with h1 h2 h2
        · exact hτ_mono r₁ r₂ hr₁₂ (by omega)
        · exact hτ_mono r₁ (r₂ + (j - i)) (by omega) (by omega)
        · omega
        · exact hτ_mono (r₁ + (j - i)) (r₂ + (j - i)) (by omega) (by omega)
      · intro r hr
        rw [hμs'_get r hr]
        simp only [τ']
        split_ifs with hri
        · exact hτ_lab r (by omega)
        · exact hτ_lab (r + (j - i)) (by omega)

/-! ### Inductive counter-product reachability and the Lifting Theorem (Theorem 4) -/

/-- Inductive reachability in the counter-extended synchronous product of `S`, `L`, and `A`:
`CounterReachable S L A x q ℓ` holds iff `(x, q, ℓ)` is reachable from an initial state
`(x₀, q₀, c₀)` in finitely many synchronous steps (`c₀ = 1` if `q₀ ∈ A.accept`, else `0`). -/
inductive CounterReachable (S : DiscreteSystem X) (L : X → Symbol) (A : NA.Buchi Q Symbol) :
    X → Q → ℕ → Prop where
  /-- Zero-step reachability from `x ∈ S.init`, `q ∈ A.start \ A.accept` with counter `0`. -/
  | init_not_acc {x : X} {q : Q} (hx : x ∈ S.init) (hq : q ∈ A.start \ A.accept) :
      CounterReachable S L A x q 0
  /-- Zero-step reachability from `x ∈ S.init`, `q ∈ A.start ∩ A.accept` with counter `1`. -/
  | init_acc {x : X} {q : Q} (hx : x ∈ S.init) (hq : q ∈ A.start ∩ A.accept) :
      CounterReachable S L A x q 1
  /-- One-step transition into `q' ∉ A.accept` keeping the counter `ℓ`. -/
  | step_not_acc {x : X} {q q' : Q} {ℓ : ℕ} (h : CounterReachable S L A x q ℓ)
      (htr : A.Tr q (L x) q') (hnot : q' ∉ A.accept) :
      CounterReachable S L A (S.step x) q' ℓ
  /-- One-step transition into `q' ∈ A.accept` incrementing the counter to `ℓ + 1`. -/
  | step_acc {x : X} {q q' : Q} {ℓ : ℕ} (h : CounterReachable S L A x q ℓ)
      (htr : A.Tr q (L x) q') (hacc : q' ∈ A.accept) :
      CounterReachable S L A (S.step x) q' (ℓ + 1)

/-- The reachability indicator barrier `0` on `CounterReachable` triples and `1` elsewhere. -/
noncomputable def reachabilityBarrier (S : DiscreteSystem X) (L : X → Symbol)
    (A : NA.Buchi Q Symbol) (x : X) (q : Q) (ℓ : ℕ) : ℝ := by
  classical
  exact if CounterReachable S L A x q ℓ then 0 else 1

/-- If no triple `(x, q, k + 1)` with `q ∈ A.accept` is `CounterReachable`, then
`reachabilityBarrier` is a valid product CBBC for `(S, L, A, k)`. -/
theorem isProductCoBuchiBarrier_reachabilityBarrier {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {k : ℕ}
    (hno : ∀ x ∈ S.stateSet, ∀ q ∈ A.accept, ¬ CounterReachable S L A x q (k + 1)) :
    IsProductCoBuchiBarrier S L A k (reachabilityBarrier S L A) where
  init_not_acc x hx q hq := by
    classical
    unfold reachabilityBarrier
    simp [CounterReachable.init_not_acc hx hq]
  init_acc x hx q hq := by
    classical
    unfold reachabilityBarrier
    simp [CounterReachable.init_acc hx hq]
  exceed_pos x hx q hq := by
    classical
    unfold reachabilityBarrier
    simp [hno x hx q hq]
  step_not_acc x _ ℓ _ q q' htr hnot := by
    classical
    unfold reachabilityBarrier
    by_cases hr : CounterReachable S L A x q ℓ
    · simp [hr, CounterReachable.step_not_acc hr htr hnot]
    · simp only [hr, ↓reduceIte]
      split_ifs <;> linarith
  step_acc x _ ℓ _ q q' htr hacc := by
    classical
    unfold reachabilityBarrier
    by_cases hr : CounterReachable S L A x q ℓ
    · simp [hr, CounterReachable.step_acc hr htr hacc]
    · simp only [hr, ↓reduceIte]
      split_ifs <;> linarith

private noncomputable def listAcceptCount (A : NA.Buchi Q Symbol) (ss : List Q) : ℕ := by
  classical
  exact ss.countP (fun q ↦ decide (q ∈ A.accept))

private theorem listAcceptCount_singleton (A : NA.Buchi Q Symbol) (q : Q) :
    listAcceptCount A [q] = by classical exact if q ∈ A.accept then 1 else 0 := by
  classical
  unfold listAcceptCount
  by_cases h : q ∈ A.accept <;> simp [h]

private theorem listAcceptCount_append (A : NA.Buchi Q Symbol) (ss₁ ss₂ : List Q) :
    listAcceptCount A (ss₁ ++ ss₂) = listAcceptCount A ss₁ + listAcceptCount A ss₂ := by
  classical
  unfold listAcceptCount
  exact List.countP_append

private theorem counterReachable_to_execution {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} {x : X} {q : Q} {ℓ : ℕ} (h : CounterReachable S L A x q ℓ) :
    ∃ (x₀ : X) (q₀ : Q) (μs : List Symbol) (ss : List Q),
      x₀ ∈ S.init ∧ q₀ ∈ A.start ∧ A.Execution q₀ μs q ss ∧
      x = S.step^[μs.length] x₀ ∧
      (∀ (r : ℕ) (hr : r < μs.length), μs[r] = L (S.step^[r] x₀)) ∧
      listAcceptCount A ss = ℓ := by
  classical
  induction h with
  | @init_not_acc x q hx hq =>
    refine ⟨x, q, [], [q], hx, hq.1, LTS.Execution.refl q, rfl, fun r hr ↦ by simp at hr, ?_⟩
    rw [listAcceptCount_singleton]
    simp [hq.2]
  | @init_acc x q hx hq =>
    refine ⟨x, q, [], [q], hx, hq.1, LTS.Execution.refl q, rfl, fun r hr ↦ by simp at hr, ?_⟩
    rw [listAcceptCount_singleton]
    simp [hq.2]
  | @step_not_acc x q q' ℓ _ htr hnot ih =>
    obtain ⟨x₀, q₀, μs, ss, hx₀, hq₀, hex, rfl, hlab, hcnt⟩ := ih
    have hex' : A.Execution q₀ (μs ++ [L (S.step^[μs.length] x₀)]) q' (ss ++ [q']) := by
      simpa using hex.comp (LTS.Execution.of_tr htr)
    refine ⟨x₀, q₀, μs ++ [L (S.step^[μs.length] x₀)], ss ++ [q'], hx₀, hq₀, hex', ?_, ?_, ?_⟩
    · simp [Function.iterate_succ_apply']
    · intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hlt : r < μs.length
      · rw [List.getElem_append_left hlt]
        exact hlab r hlt
      · have heq : r = μs.length := by omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        simp
    · rw [listAcceptCount_append, listAcceptCount_singleton, hcnt]
      simp [hnot]
  | @step_acc x q q' ℓ _ htr hacc ih =>
    obtain ⟨x₀, q₀, μs, ss, hx₀, hq₀, hex, rfl, hlab, hcnt⟩ := ih
    have hex' : A.Execution q₀ (μs ++ [L (S.step^[μs.length] x₀)]) q' (ss ++ [q']) := by
      simpa using hex.comp (LTS.Execution.of_tr htr)
    refine ⟨x₀, q₀, μs ++ [L (S.step^[μs.length] x₀)], ss ++ [q'], hx₀, hq₀, hex', ?_, ?_, ?_⟩
    · simp [Function.iterate_succ_apply']
    · intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hlt : r < μs.length
      · rw [List.getElem_append_left hlt]
        exact hlab r hlt
      · have heq : r = μs.length := by omega
        subst heq
        rw [List.getElem_append_right (le_refl _)]
        simp
    · rw [listAcceptCount_append, listAcceptCount_singleton, hcnt]
      simp [hacc]

/-- Under a `StateTripletProof`, no finite product execution of `S` and `unroll A` can reach an
accepting state of `unroll A`. -/
theorem not_execution_to_accept_unroll_of_stateTripletProof {S : DiscreteSystem X}
    {L : X → Symbol} {A : NA.Buchi Q Symbol} (P : StateTripletProof S L A)
    {x₀ : X} {q₀ qf : UnrollState A} {μs : List Symbol} {ss : List (UnrollState A)}
    (hx₀ : x₀ ∈ S.init) (hq₀ : q₀ ∈ (unroll A).start) (hqf : qf ∈ (unroll A).accept)
    (hex : (unroll A).Execution q₀ μs qf ss)
    (hlab : ∀ (r : ℕ) (hr : r < μs.length), μs[r] = L (S.step^[r] x₀)) : False := by
  obtain ⟨μs', ss', τ', hex', hnd', hτ_mono, hτ_lab⟩ :=
    exists_simple_subexecution_of_timed (S := S) (L := L) (A := unroll A) (x₀ := x₀)
      ss.length μs ss rfl hex ⟨id, fun _ _ h _ ↦ h, hlab⟩
  obtain ⟨i, j, hμ, hss, _, hμ0, _, hμ1, _⟩ := P.cuts_all_simple q₀ μs' qf ss' hex' hq₀ hqf hnd'
  have ht12 : τ' j ≤ τ' (j + 1) :=
    Nat.le_of_lt (hτ_mono j (j + 1) (Nat.lt_succ_self j) hμ)
  have hL1 : L (S.step^[τ' j] x₀) = (P.triplets i).a := by
    rw [← hτ_lab j (Nat.lt_of_succ_lt hμ), hμ0]
  have hL2 : L (S.step^[τ' (j + 1)] x₀) = (P.triplets i).b := by
    rw [← hτ_lab (j + 1) hμ, hμ1]
  exact tripletBarrier_forbids_ordered_times (P.valid i) (S.init_subset hx₀) ht12 hL1 hL2

/-- Under a `StateTripletProof`, no accepting state of `unroll A` is `CounterReachable` with
counter `1`. -/
theorem not_counterReachable_one_unroll_of_stateTripletProof {S : DiscreteSystem X}
    {L : X → Symbol} {A : NA.Buchi Q Symbol} (P : StateTripletProof S L A)
    {x : X} {q : UnrollState A} (hq : q ∈ (unroll A).accept)
    (hreach : CounterReachable S L (unroll A) x q 1) : False := by
  obtain ⟨x₀, q₀, μs, ss, hx₀, hq₀, hex, _, hlab, _⟩ := counterReachable_to_execution hreach
  exact not_execution_to_accept_unroll_of_stateTripletProof P hx₀ hq₀ hq hex hlab

/-- Lifting a finite execution of `A` that visits `A.accept` at least twice to a finite execution
of `unroll A` ending in `(unroll A).accept`. -/
private theorem lift_two_accept_execution_to_unroll {A : NA.Buchi Q Symbol}
    {q₀ qf : Q} {μs : List Symbol} {ss : List Q}
    (hq₀ : q₀ ∈ A.start) (hqf : qf ∈ A.accept) (hex : A.Execution q₀ μs qf ss)
    (hcnt : 2 ≤ listAcceptCount A ss) :
    ∃ (p₀ pf : UnrollState A) (ss' : List (UnrollState A)),
      p₀ ∈ (unroll A).start ∧ pf ∈ (unroll A).accept ∧ (unroll A).Execution p₀ μs pf ss' := by
  classical
  have hexAcc : ∃ r : ℕ, ∃ hr : r < ss.length, ss[r] ∈ A.accept := by
    have hpos : 0 < ss.countP (fun q ↦ decide (q ∈ A.accept)) := by
      unfold listAcceptCount at hcnt
      omega
    obtain ⟨q, hqmem, hqacc⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hqmem
    exact ⟨r, hr, of_decide_eq_true hqacc⟩
  let t₁ : ℕ := Nat.find hexAcc
  have ht₁_spec : ∃ hr : t₁ < ss.length, ss[t₁] ∈ A.accept := Nat.find_spec hexAcc
  have ht₁_lt : t₁ < ss.length := ht₁_spec.1
  have ht₁_acc : ss[t₁] ∈ A.accept := ht₁_spec.2
  have ht₁_min : ∀ r < t₁, ∀ hr : r < ss.length, ss[r] ∉ A.accept := fun r hr hlen hmem ↦
    Nat.find_min hexAcc hr ⟨hlen, hmem⟩
  have ht₁_lt_last : t₁ < ss.length - 1 := by
    by_contra hge
    have htake : ss.take (ss.length - 1) ++ [ss.getLast hex.ss_ne_nil] = ss := by
      rw [← List.dropLast_eq_take]
      exact ss.dropLast_append_getLast hex.ss_ne_nil
    have hzero : listAcceptCount A (ss.take (ss.length - 1)) = 0 := by
      unfold listAcceptCount
      rw [List.countP_eq_zero]
      intro q hqmem
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hqmem
      have hr' : r < ss.length - 1 := by simpa [List.length_take] using hr
      have hget : (ss.take (ss.length - 1))[r] = ss[r]'(by omega) := List.getElem_take
      rw [hget]
      simp [ht₁_min r (by omega) (by omega)]
    have hle1 : listAcceptCount A ss ≤ 1 := by
      rw [← htake, listAcceptCount_append, hzero, zero_add, listAcceptCount_singleton]
      split_ifs <;> omega
    omega
  have hreach : ∀ (r : ℕ) (hr : r < ss.length), t₁ < r → ReachableFromAccept A ss[r] := by
    intro r hr hlt
    have htake := (hex.take r hr).drop t₁ (by simp; omega)
    have hmtr : A.MTr ((ss.take (r + 1))[t₁]'(by simp; omega)) ((μs.take r).drop t₁) ss[r] := by
      have hlast_eq : (ss.take (r + 1))[r]'(by simp; omega) = ss[r] := List.getElem_take
      have hm := htake.to_mTr
      simpa [hlast_eq] using hm
    have hstart_eq : (ss.take (r + 1))[t₁]'(by simp; omega) = ss[t₁] := List.getElem_take
    rw [hstart_eq] at hmtr
    refine ⟨ss[t₁], ht₁_acc, (μs.take r).drop t₁, ?_, hmtr⟩
    intro hnil
    have hlen_drop : ((μs.take r).drop t₁).length = r - t₁ := by
      have hss_len := hex.length
      simp [List.length_drop, List.length_take]
      omega
    rw [hnil, List.length_nil] at hlen_drop
    omega
  let ss' : List (UnrollState A) :=
    List.ofFn fun idx : Fin ss.length ↦
      if h : t₁ < idx.1 then Sum.inr ⟨ss[idx.1], hreach idx.1 idx.2 h⟩ else Sum.inl ss[idx.1]
  have hss'_len : ss'.length = μs.length + 1 := by
    simp [ss', hex.length]
  have hlast_gt : t₁ < ss.length - 1 := ht₁_lt_last
  let pf : UnrollState A :=
    Sum.inr ⟨ss[ss.length - 1]'(by omega), hreach (ss.length - 1) (by omega) hlast_gt⟩
  refine ⟨Sum.inl q₀, pf, ss', ⟨q₀, hq₀, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨ss[ss.length - 1]'(by omega), hreach (ss.length - 1) (by omega) hlast_gt⟩, rfl, ?_⟩
    simpa [hex.last] using hqf
  · refine LTS.Execution.mk hss'_len ?_ ?_ ?_
    · simp only [ss', List.getElem_ofFn]
      have hnot : ¬ t₁ < 0 := Nat.not_lt_zero t₁
      simp only [hnot, ↓reduceDIte]
      exact congrArg Sum.inl hex.start
    · simp only [ss', pf, List.length_ofFn, List.getElem_ofFn, hlast_gt, ↓reduceDIte]
    · intro k hk
      simp only [ss', List.getElem_ofFn]
      by_cases hk1 : t₁ < k
      · have hk2 : t₁ < k + 1 := Nat.lt_trans hk1 (Nat.lt_succ_self k)
        simp only [hk1, hk2, ↓reduceDIte]
        exact hex.trans k hk
      · by_cases hk2 : t₁ < k + 1
        · have heq : k = t₁ := by omega
          simp only [hk1, hk2, ↓reduceDIte]
          exact ⟨by simpa [heq] using ht₁_acc, hex.trans k hk⟩
        · have hlt : k < t₁ := by omega
          simp only [hk1, hk2, ↓reduceDIte]
          exact ⟨ht₁_min k hlt (by have := hex.length; omega), hex.trans k hk⟩

/-- Under a `StateTripletProof`, no accepting state of the original NBA `A` is `CounterReachable`
with counter `2`. -/
theorem not_counterReachable_two_of_stateTripletProof {S : DiscreteSystem X}
    {L : X → Symbol} {A : NA.Buchi Q Symbol} (P : StateTripletProof S L A)
    {x : X} {q : Q} (hq : q ∈ A.accept) (hreach : CounterReachable S L A x q 2) : False := by
  obtain ⟨x₀, q₀, μs, ss, hx₀, hq₀, hex, _, hlab, hcnt⟩ := counterReachable_to_execution hreach
  obtain ⟨p₀, pf, ss', hp₀, hpf, hex'⟩ :=
    lift_two_accept_execution_to_unroll hq₀ hq hex (by omega)
  exact not_execution_to_accept_unroll_of_stateTripletProof P hx₀ hp₀ hpf hex' hlab

/-- Soundness of the state triplet approach (`main.tex:694`): a `StateTripletProof` guarantees
that no trace of `S` under `L` belongs to `L(A)`. -/
theorem traces_disjoint_buchi_of_stateTripletProof {S : DiscreteSystem X} {L : X → Symbol}
    {A : NA.Buchi Q Symbol} (P : StateTripletProof S L A) :
    ∀ w ∈ S.traces L, w ∉ language A := by
  have hB : IsProductCoBuchiBarrier S L A 1 (reachabilityBarrier S L A) :=
    isProductCoBuchiBarrier_reachabilityBarrier fun _ _ q hq ↦
      not_counterReachable_two_of_stateTripletProof P hq
  exact traces_disjoint_buchi_of_isProductCoBuchiBarrier hB

/-- Theorem 4 (The Lifting Theorem, unrolled-automaton form, `thm:subsumption`,
`main.tex:618-621, 809-827`): if there exists a state triplet proof for `(S, L, A)`, then there
exists a `k = 0` product CBBC `B` for `S` and `unroll A` witnessing `TR(S, L) ∩ L(A) = ∅`. -/
theorem lifting_theorem_unroll {S : DiscreteSystem X} {L : X → Symbol} {A : NA.Buchi Q Symbol}
    (P : StateTripletProof S L A) :
    ∃ B : X → UnrollState A → ℕ → ℝ,
      IsProductCoBuchiBarrier S L (unroll A) 0 B ∧
        (∀ w ∈ S.traces L, w ∉ language A) := by
  refine ⟨reachabilityBarrier S L (unroll A), ?_, ?_⟩
  · exact isProductCoBuchiBarrier_reachabilityBarrier fun _ _ q hq ↦
      not_counterReachable_one_unroll_of_stateTripletProof P hq
  · intro w hw hmem
    rw [← language_unroll A] at hmem
    have hB : IsProductCoBuchiBarrier S L (unroll A) 0 (reachabilityBarrier S L (unroll A)) :=
      isProductCoBuchiBarrier_reachabilityBarrier fun _ _ q hq ↦
        not_counterReachable_one_unroll_of_stateTripletProof P hq
    exact traces_disjoint_buchi_of_isProductCoBuchiBarrier hB w hw hmem

/-- Theorem 4 (The Lifting Theorem, original-automaton form, `thm:subsumption`,
`main.tex:618-621`): if there exists a state triplet proof for `(S, L, A)`, then there exists a
`k = 1` product CBBC `B` directly for `S` and the original NBA `A` witnessing
`TR(S, L) ∩ L(A) = ∅`. -/
theorem lifting_theorem {S : DiscreteSystem X} {L : X → Symbol} {A : NA.Buchi Q Symbol}
    (P : StateTripletProof S L A) :
    ∃ B : X → Q → ℕ → ℝ,
      IsProductCoBuchiBarrier S L A 1 B ∧
        (∀ w ∈ S.traces L, w ∉ language A) := by
  have hB : IsProductCoBuchiBarrier S L A 1 (reachabilityBarrier S L A) :=
    isProductCoBuchiBarrier_reachabilityBarrier fun _ _ q hq ↦
      not_counterReachable_two_of_stateTripletProof P hq
  exact ⟨reachabilityBarrier S L A, hB, traces_disjoint_buchi_of_isProductCoBuchiBarrier hB⟩

end Papers.arxiv_2311_07695
