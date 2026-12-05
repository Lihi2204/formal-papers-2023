module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz Fernando Afra Brito, Marcelo Keese
   Albertini, Bruno Augusto Nassif Travençolo, Gonzalo Navarro, "Dynamic Compact Data Structure
   for Temporal Reachability with Unsorted Contact Insertions", arXiv:2308.11734,
   https://arxiv.org/abs/2308.11734. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11734.CompactIntervals
import Mathlib.Tactic.Ring

/-!
# Temporal Reachability and Compact Timed Transitive Closure

This module formalizes Section 2.1 (`sec:background`, `main.tex:258-345`) of Brito et al.
(`arXiv:2308.11734`) and connects the compact two-bitvector data structure (`CompactIntervalSet`
with sparse B+-trees, Section 3) to the Timed Transitive Closure (TTC) operations:

- **Temporal graphs, contacts, journeys, and reachability** (`Contact`, `TemporalGraph`,
  `IsJourney`, `ReachableWithin`, `IsTemporallyConnected`, `main.tex:260-272`).
- **Unsorted contact decomposition** (`reachableWithin_addContact_iff`): for constant positive
  latency `δ ≥ 1`, every journey in `G ∪ {(u, v, t)}` uses `(u, v, t)` at most once.
- **Compact Timed Transitive Closure (`CompactTTC`)** storing an `n × n` table of
  `CompactIntervalSet` entries (`main.tex:312-345`):
  - `CompactTTC.canReachM`: `can_reach(u, v, t₁, t₂)` in `O(log τ)` worst-case time.
  - `CompactTTC.isConnectedM`: `is_connected(t₁, t₂)` in `O(n² log τ)` worst-case time.
  - `CompactTTC.addContactM`: unsorted `add_contact(u, v, t)` in `O(n² log τ)` worst-case time
    using `CompactIntervalSet.insertFastM` (Theorem 2).

Journey reconstruction with successor pointers (`reconstruct_journey`, `main.tex:343-344`) and
the Figure 1 witness (`main.tex:274-310`) are formalized in `JourneyReconstruction.lean`.

## Main definitions

- `Contact`, `TemporalGraph`, `TemporalGraph.Valid`, `TemporalGraph.addContact`.
- `IsJourneyChain`, `IsJourney`, `journeyDeparture`, `journeyArrival`, `ReachableWithin`,
  `IsTemporallyConnected`.
- `CompactTTC`, `CompactTTC.Invariant`, `CompactTTC.canReachM`, `CompactTTC.isConnectedM`,
  `CompactTTC.addContactM`.

## Main results

- `reachableWithin_addContact_iff`: exact reachability characterization under unsorted contact
  insertion for any `δ ≥ 1`.
- `CompactTTC.canReachM_spec`: correctness and `O(log τ)` time bound for `can_reach`.
- `CompactTTC.isConnectedM_spec`: correctness and `O(n² log τ)` time bound for `is_connected`.
- `CompactTTC.addContactM_spec`: correctness and `O(n² log τ)` worst-case time bound for unsorted
  `add_contact`.
-/

public section

namespace Papers.arxiv_2308_11734

open Cslib.Algorithms.Lean

/-! ### Section 2.1: Temporal Graphs, Journeys, and Reachability (`main.tex:260-272`) -/

/-- A directed temporal contact `(u, v, t)` representing an interaction from `src` to `dst`
starting at discrete timestamp `time` (`main.tex:267`). -/
@[ext]
structure Contact (V : Type*) where
  /-- Source vertex `u`. -/
  src : V
  /-- Destination vertex `v`. -/
  dst : V
  /-- Contact timestamp `t`. -/
  time : ℕ
  deriving DecidableEq, Repr

/-- A discrete directed temporal graph `𝒢 = (V, E, [1, τ], ρ, δ)` with lifetime `τ = lifetime`,
constant latency `δ = latency`, and finite set of contacts (`main.tex:260-267`). -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- Lifetime upper bound `τ` (`𝒯 = [1, τ]`). -/
  lifetime : ℕ
  /-- Constant positive interaction duration `δ`. -/
  latency : ℕ
  /-- Active contacts `(u, v, t)` with `ρ((u, v), t) = 1`. -/
  contacts : Finset (Contact V)

namespace TemporalGraph

/-- Empty temporal graph on lifetime `τ` and latency `δ`. -/
@[expose] def empty {V : Type*} (τ δ : ℕ) : TemporalGraph V :=
  ⟨τ, δ, ∅⟩

theorem empty_contacts {V : Type*} (τ δ : ℕ) : (empty (V := V) τ δ).contacts = ∅ := rfl

theorem empty_latency {V : Type*} (τ δ : ℕ) : (empty (V := V) τ δ).latency = δ := rfl

/-- Validity of a temporal graph: positive latency `δ ≥ 1` and all contact timestamps in
`[1, τ]` (`main.tex:266`). -/
@[expose] def Valid {V : Type*} (G : TemporalGraph V) : Prop :=
  1 ≤ G.latency ∧ ∀ c ∈ G.contacts, 1 ≤ c.time ∧ c.time ≤ G.lifetime

theorem valid_empty {V : Type*} {τ δ : ℕ} (hδ : 1 ≤ δ) :
    (empty (V := V) τ δ).Valid :=
  ⟨hδ, fun _ hc => by simp [empty] at hc⟩

/-- Insert a contact `(u, v, t)` at any timestamp `t` (unsorted contact insertion). -/
@[expose] def addContact {V : Type*} [DecidableEq V] (G : TemporalGraph V)
    (u v : V) (t : ℕ) : TemporalGraph V :=
  ⟨G.lifetime, G.latency, insert ⟨u, v, t⟩ G.contacts⟩

theorem addContact_contacts {V : Type*} [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ) :
    (G.addContact u v t).contacts = insert ⟨u, v, t⟩ G.contacts := rfl

theorem addContact_latency {V : Type*} [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ) :
    (G.addContact u v t).latency = G.latency := rfl

theorem Valid.addContact {V : Type*} [DecidableEq V] {G : TemporalGraph V}
    (hG : G.Valid) (u v : V) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.lifetime) :
    (G.addContact u v t).Valid := by
  refine ⟨hG.1, fun c hc => ?_⟩
  simp only [TemporalGraph.addContact, Finset.mem_insert] at hc
  rcases hc with rfl | hc
  · exact ⟨ht1, ht2⟩
  · exact hG.2 c hc

end TemporalGraph

/-- Adjacent-contact chaining condition for a journey with latency `δ`: each consecutive pair
`(cᵢ, cᵢ₊₁)` satisfies `cᵢ.dst = cᵢ₊₁.src` and `cᵢ.time + δ ≤ cᵢ₊₁.time` (`main.tex:270`). -/
@[expose] def IsJourneyChain {V : Type*} (δ : ℕ) : List (Contact V) → Prop
  | [] => True
  | [_] => True
  | c₁ :: c₂ :: rest =>
      c₁.dst = c₂.src ∧ c₁.time + δ ≤ c₂.time ∧ IsJourneyChain δ (c₂ :: rest)

/-- Departure timestamp `departure(𝒥) = t₁` of a journey (`main.tex:271`). -/
@[expose] def journeyDeparture {V : Type*} : List (Contact V) → ℕ
  | [] => 0
  | c :: _ => c.time

/-- Arrival timestamp `arrival(𝒥) = tₖ + δ` of a journey (`main.tex:271`). -/
@[expose] def journeyArrival {V : Type*} (δ : ℕ) (J : List (Contact V)) : ℕ :=
  match J.getLast? with
  | none => 0
  | some c => c.time + δ

/-- `IsJourney G u v J` states that `J = ⟨c₁, ..., cₖ⟩` (`k ≥ 1`) is a valid temporal journey
from `u` to `v` in `G` (`main.tex:270`). -/
@[expose] def IsJourney {V : Type*} (G : TemporalGraph V) (u v : V)
    (J : List (Contact V)) : Prop :=
  ∃ (hne : J ≠ []),
    (J.head hne).src = u ∧
    (J.getLast hne).dst = v ∧
    (∀ c ∈ J, c ∈ G.contacts) ∧
    IsJourneyChain G.latency J

/-- Temporal reachability within `[t₁, t₂]`: `u` can reach `v` within `[t₁, t₂]` iff there exists
a journey `J` from `u` to `v` with `t₁ ≤ departure(J)` and `arrival(J) ≤ t₂` (`main.tex:272`). -/
@[expose] def ReachableWithin {V : Type*} (G : TemporalGraph V) (u v : V)
    (t₁ t₂ : ℕ) : Prop :=
  ∃ J, IsJourney G u v J ∧ t₁ ≤ journeyDeparture J ∧ journeyArrival G.latency J ≤ t₂

/-- Temporal connectivity within `[t₁, t₂]`: every ordered pair of distinct vertices can reach
each other within `[t₁, t₂]` (`main.tex:326`). -/
@[expose] def IsTemporallyConnected {V : Type*} (G : TemporalGraph V) (t₁ t₂ : ℕ) : Prop :=
  ∀ u v : V, u ≠ v → ReachableWithin G u v t₁ t₂

/-! ### Journey Algebra and Unsorted Contact Decomposition -/

theorem journeyDeparture_cons {V : Type*} (c : Contact V) (rest : List (Contact V)) :
    journeyDeparture (c :: rest) = c.time := rfl

theorem journeyArrival_singleton {V : Type*} (δ : ℕ) (c : Contact V) :
    journeyArrival δ [c] = c.time + δ := rfl

theorem journeyArrival_cons_cons {V : Type*} (δ : ℕ) (c₁ c₂ : Contact V) (rest : List (Contact V)) :
    journeyArrival δ (c₁ :: c₂ :: rest) = journeyArrival δ (c₂ :: rest) := rfl

theorem journeyDeparture_eq_head {V : Type*} {J : List (Contact V)} (hne : J ≠ []) :
    journeyDeparture J = (J.head hne).time := by
  cases J with
  | nil => exact absurd rfl hne
  | cons c rest => rfl

theorem journeyArrival_eq_getLast {V : Type*} (δ : ℕ) {J : List (Contact V)}
    (hne : J ≠ []) :
    journeyArrival δ J = (J.getLast hne).time + δ := by
  unfold journeyArrival
  rw [List.getLast?_eq_some_getLast hne]

private theorem isJourneyChain_head_le_mem {V : Type*} {δ : ℕ} :
    ∀ {J : List (Contact V)} (hne : J ≠ []),
      IsJourneyChain δ J → ∀ c ∈ J, (J.head hne).time ≤ c.time
  | [], hne, _, _, _ => absurd rfl hne
  | [c₀], _, _, c, hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact le_rfl
  | c₀ :: c₁ :: rest, _, hch, c, hc => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact le_rfl
      · have hih := isJourneyChain_head_le_mem (List.cons_ne_nil c₁ rest) hch.2.2 c hc'
        have hstep := hch.2.1
        simp only [List.head_cons] at hih ⊢
        omega

private theorem isJourneyChain_mem_le_getLast {V : Type*} {δ : ℕ} :
    ∀ {J : List (Contact V)} (hne : J ≠ []),
      IsJourneyChain δ J → ∀ c ∈ J, c.time ≤ (J.getLast hne).time
  | [], hne, _, _, _ => absurd rfl hne
  | [c₀], _, _, c, hc => by
      simp only [List.mem_singleton] at hc; subst hc; exact le_rfl
  | c₀ :: c₁ :: rest, _, hch, c, hc => by
      have hne1 : c₁ :: rest ≠ [] := List.cons_ne_nil _ _
      have hlast : (c₀ :: c₁ :: rest).getLast (List.cons_ne_nil _ _) =
          (c₁ :: rest).getLast hne1 := List.getLast_cons hne1
      rw [hlast]
      rcases List.mem_cons.mp hc with rfl | hc'
      · have h1 := isJourneyChain_mem_le_getLast hne1 hch.2.2 c₁ List.mem_cons_self
        have hstep := hch.2.1
        omega
      · exact isJourneyChain_mem_le_getLast hne1 hch.2.2 c hc'

private theorem isJourneyChain_append {V : Type*} {δ : ℕ} :
    ∀ {J₁ J₂ : List (Contact V)} (h1 : J₁ ≠ []) (h2 : J₂ ≠ []),
      IsJourneyChain δ J₁ → IsJourneyChain δ J₂ →
      (J₁.getLast h1).dst = (J₂.head h2).src →
      (J₁.getLast h1).time + δ ≤ (J₂.head h2).time →
      IsJourneyChain δ (J₁ ++ J₂)
  | [], _, h1, _, _, _, _, _ => absurd rfl h1
  | [_], _ :: _, _, _, _, hch2, hdst, htime => ⟨hdst, htime, hch2⟩
  | c₁ :: c₂ :: rest₁, J₂, _, h2, hch1, hch2, hdst, htime => by
      have hne1 : c₂ :: rest₁ ≠ [] := List.cons_ne_nil _ _
      have hlast : (c₁ :: c₂ :: rest₁).getLast (List.cons_ne_nil _ _) =
          (c₂ :: rest₁).getLast hne1 := List.getLast_cons hne1
      rw [hlast] at hdst htime
      exact ⟨hch1.1, hch1.2.1, isJourneyChain_append hne1 h2 hch1.2.2 hch2 hdst htime⟩

private theorem isJourneyChain_split {V : Type*} {δ : ℕ} :
    ∀ {J₁ : List (Contact V)} {c : Contact V} {J₂ : List (Contact V)},
      IsJourneyChain δ (J₁ ++ c :: J₂) →
      IsJourneyChain δ J₁ ∧
      IsJourneyChain δ J₂ ∧
      (∀ (h1 : J₁ ≠ []), (J₁.getLast h1).dst = c.src ∧ (J₁.getLast h1).time + δ ≤ c.time) ∧
      (∀ (h2 : J₂ ≠ []), c.dst = (J₂.head h2).src ∧ c.time + δ ≤ (J₂.head h2).time)
  | [], _, [], _ =>
      ⟨trivial, trivial, fun h1 => absurd rfl h1, fun h2 => absurd rfl h2⟩
  | [], _, _ :: _, hch =>
      ⟨trivial, hch.2.2, fun h1 => absurd rfl h1, fun _ => ⟨hch.1, hch.2.1⟩⟩
  | [_], c, J₂, hch => by
      have hrest := isJourneyChain_split (J₁ := []) (c := c) (J₂ := J₂) hch.2.2
      exact ⟨trivial, hrest.2.1, fun _ => ⟨hch.1, hch.2.1⟩, hrest.2.2.2⟩
  | _ :: c₂ :: rest₁, c, J₂, hch => by
      have hih := isJourneyChain_split (J₁ := c₂ :: rest₁) (c := c) (J₂ := J₂) hch.2.2
      refine ⟨⟨hch.1, hch.2.1, hih.1⟩, hih.2.1, fun _ => ?_, hih.2.2.2⟩
      have hne : c₂ :: rest₁ ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_cons hne]
      exact hih.2.2.1 hne

theorem IsJourney.departure_le_arrival {V : Type*} {G : TemporalGraph V} {u v : V}
    {J : List (Contact V)} (hJ : IsJourney G u v J) :
    journeyDeparture J + G.latency ≤ journeyArrival G.latency J := by
  rcases hJ with ⟨hne, _, _, _, hch⟩
  rw [journeyDeparture_eq_head hne, journeyArrival_eq_getLast G.latency hne]
  have hle := isJourneyChain_head_le_mem hne hch (J.getLast hne) (List.getLast_mem hne)
  omega

theorem IsJourney.mono_contacts {V : Type*} {G₁ G₂ : TemporalGraph V}
    (hsub : G₁.contacts ⊆ G₂.contacts) (hlat : G₁.latency = G₂.latency)
    {u v : V} {J : List (Contact V)} (hJ : IsJourney G₁ u v J) :
    IsJourney G₂ u v J := by
  rcases hJ with ⟨hne, hu, hv, hmem, hch⟩
  exact ⟨hne, hu, hv, fun c hc => hsub (hmem c hc), hlat ▸ hch⟩

theorem ReachableWithin.mono_contacts {V : Type*} {G₁ G₂ : TemporalGraph V}
    (hsub : G₁.contacts ⊆ G₂.contacts) (hlat : G₁.latency = G₂.latency)
    {u v : V} {t₁ t₂ : ℕ} (h : ReachableWithin G₁ u v t₁ t₂) :
    ReachableWithin G₂ u v t₁ t₂ := by
  rcases h with ⟨J, hJ, hd, ha⟩
  exact ⟨J, hJ.mono_contacts hsub hlat, hd, hlat ▸ ha⟩

theorem ReachableWithin.weaken {V : Type*} {G : TemporalGraph V} {u v : V}
    {t₁ t₂ t₁' t₂' : ℕ} (h : ReachableWithin G u v t₁ t₂) (h1 : t₁' ≤ t₁) (h2 : t₂ ≤ t₂') :
    ReachableWithin G u v t₁' t₂' := by
  rcases h with ⟨J, hJ, hd, ha⟩
  exact ⟨J, hJ, h1.trans hd, ha.trans h2⟩

theorem ReachableWithin.single {V : Type*} {G : TemporalGraph V} {u v : V} {t : ℕ}
    (hc : ⟨u, v, t⟩ ∈ G.contacts) :
    ReachableWithin G u v t (t + G.latency) := by
  refine ⟨[⟨u, v, t⟩], ⟨List.cons_ne_nil _ _, rfl, rfl, ?_, trivial⟩, le_rfl, ?_⟩
  · intro c hcm; simp only [List.mem_singleton] at hcm; rwa [hcm]
  · simp [journeyArrival]

theorem ReachableWithin.trans {V : Type*} {G : TemporalGraph V} {u w v : V}
    {t₁ tm t₂ : ℕ} (h1 : ReachableWithin G u w t₁ tm) (h2 : ReachableWithin G w v tm t₂) :
    ReachableWithin G u v t₁ t₂ := by
  rcases h1 with ⟨J₁, ⟨hne1, hu1, hw1, hmem1, hch1⟩, hd1, ha1⟩
  rcases h2 with ⟨J₂, ⟨hne2, hw2, hv2, hmem2, hch2⟩, hd2, ha2⟩
  rw [journeyArrival_eq_getLast G.latency hne1] at ha1
  rw [journeyDeparture_eq_head hne2] at hd2
  have hne : J₁ ++ J₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne1 J₂
  refine ⟨J₁ ++ J₂, ⟨hne, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hne1]; exact hu1
  · rw [List.getLast_append_of_ne_nil _ hne2]; exact hv2
  · intro c hc
    rcases List.mem_append.mp hc with h | h
    · exact hmem1 c h
    · exact hmem2 c h
  · exact isJourneyChain_append hne1 hne2 hch1 hch2 (hw1.trans hw2.symm) (ha1.trans hd2)
  · rw [journeyDeparture_eq_head hne, List.head_append_of_ne_nil hne1]
    rw [journeyDeparture_eq_head hne1] at hd1; exact hd1
  · rw [journeyArrival_eq_getLast G.latency hne, List.getLast_append_of_ne_nil _ hne2]
    rw [journeyArrival_eq_getLast G.latency hne2] at ha2; exact ha2

/-- **Exact journey decomposition under unsorted contact insertion**: when `G.latency ≥ 1`,
no journey can traverse the newly inserted contact `(u, v, t)` twice, so reachability from `x`
to `y` within `[t₁, t₂]` in `G.addContact u v t` decomposes into existing reachability in `G`
plus at most one traversal of `(u, v, t)`. -/
theorem reachableWithin_addContact_iff {V : Type*} [DecidableEq V]
    {G : TemporalGraph V} (hδ : 1 ≤ G.latency) (u v x y : V) (t t₁ t₂ : ℕ) :
    ReachableWithin (G.addContact u v t) x y t₁ t₂ ↔
      ReachableWithin G x y t₁ t₂ ∨
      (x = u ∧ y = v ∧ t₁ ≤ t ∧ t + G.latency ≤ t₂) ∨
      (y = v ∧ t + G.latency ≤ t₂ ∧ ReachableWithin G x u t₁ t) ∨
      (x = u ∧ t₁ ≤ t ∧ ReachableWithin G v y (t + G.latency) t₂) ∨
      (ReachableWithin G x u t₁ t ∧ ReachableWithin G v y (t + G.latency) t₂) := by
  have hsub : G.contacts ⊆ (G.addContact u v t).contacts :=
    fun c hc => Finset.mem_insert_of_mem hc
  have hlat : (G.addContact u v t).latency = G.latency := rfl
  have hcmem : (⟨u, v, t⟩ : Contact V) ∈ (G.addContact u v t).contacts :=
    Finset.mem_insert_self _ _
  constructor
  · rintro ⟨J, ⟨hne, hx, hy, hmem, hch⟩, hd, ha⟩
    rw [hlat] at hch ha
    by_cases hcin : (⟨u, v, t⟩ : Contact V) ∈ J
    · rcases List.append_of_mem hcin with ⟨J₁, J₂, rfl⟩
      have hsp := isJourneyChain_split hch
      have hmem1 : ∀ c' ∈ J₁, c' ∈ G.contacts := by
        intro c' hc'
        have hne1 : J₁ ≠ [] := List.ne_nil_of_mem hc'
        have hle := isJourneyChain_mem_le_getLast hne1 hsp.1 c' hc'
        have hlt := (hsp.2.2.1 hne1).2
        have hne_c : c' ≠ ⟨u, v, t⟩ := fun heq => by rw [heq] at hle; omega
        have hm := hmem c' (List.mem_append_left _ hc')
        simp only [TemporalGraph.addContact, Finset.mem_insert] at hm
        exact hm.resolve_left hne_c
      have hmem2 : ∀ c' ∈ J₂, c' ∈ G.contacts := by
        intro c' hc'
        have hne2 : J₂ ≠ [] := List.ne_nil_of_mem hc'
        have hle := isJourneyChain_head_le_mem hne2 hsp.2.1 c' hc'
        have hlt := (hsp.2.2.2 hne2).2
        have hne_c : c' ≠ ⟨u, v, t⟩ := fun heq => by rw [heq] at hle; omega
        have hm := hmem c' (List.mem_append_right _ (List.mem_cons_of_mem _ hc'))
        simp only [TemporalGraph.addContact, Finset.mem_insert] at hm
        exact hm.resolve_left hne_c
      by_cases h1 : J₁ = []
      · subst h1
        simp only [List.nil_append] at hx hy hd ha ⊢
        have hxu : x = u := hx.symm
        have ht1 : t₁ ≤ t := by simpa [journeyDeparture] using hd
        by_cases h2 : J₂ = []
        · subst h2
          have hyv : y = v := hy.symm
          have ht2 : t + G.latency ≤ t₂ := by simpa [journeyArrival] using ha
          exact Or.inr (Or.inl ⟨hxu, hyv, ht1, ht2⟩)
        · have h2hd := hsp.2.2.2 h2
          have hJ2 : ReachableWithin G v y (t + G.latency) t₂ := by
            refine ⟨J₂, ⟨h2, h2hd.1.symm, ?_, hmem2, hsp.2.1⟩, ?_, ?_⟩
            · rw [List.getLast_cons h2] at hy; exact hy
            · rw [journeyDeparture_eq_head h2]; exact h2hd.2
            · rw [journeyArrival_eq_getLast G.latency h2]
              rw [journeyArrival_eq_getLast G.latency (List.cons_ne_nil _ _),
                List.getLast_cons h2] at ha
              exact ha
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxu, ht1, hJ2⟩)))
      · have h1last := hsp.2.2.1 h1
        have hJ1 : ReachableWithin G x u t₁ t := by
          refine ⟨J₁, ⟨h1, ?_, h1last.1, hmem1, hsp.1⟩, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil h1] at hx; exact hx
          · rw [journeyDeparture_eq_head h1]
            rw [journeyDeparture_eq_head hne, List.head_append_of_ne_nil h1] at hd
            exact hd
          · rw [journeyArrival_eq_getLast G.latency h1]; exact h1last.2
        by_cases h2 : J₂ = []
        · subst h2
          have hyv : y = v := by
            rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hy
            exact hy.symm
          have ht2 : t + G.latency ≤ t₂ := by
            rw [journeyArrival_eq_getLast G.latency hne,
              List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)] at ha
            exact ha
          exact Or.inr (Or.inr (Or.inl ⟨hyv, ht2, hJ1⟩))
        · have h2hd := hsp.2.2.2 h2
          have hJ2 : ReachableWithin G v y (t + G.latency) t₂ := by
            refine ⟨J₂, ⟨h2, h2hd.1.symm, ?_, hmem2, hsp.2.1⟩, ?_, ?_⟩
            · rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast_cons h2] at hy
              exact hy
            · rw [journeyDeparture_eq_head h2]; exact h2hd.2
            · rw [journeyArrival_eq_getLast G.latency h2]
              rw [journeyArrival_eq_getLast G.latency hne,
                List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
                List.getLast_cons h2] at ha
              exact ha
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hJ1, hJ2⟩)))
    · left
      refine ⟨J, ⟨hne, hx, hy, fun c hc => ?_, hch⟩, hd, ha⟩
      have hm := hmem c hc
      simp only [TemporalGraph.addContact, Finset.mem_insert] at hm
      exact hm.resolve_left (fun heq => hcin (heq ▸ hc))
  · rintro (hG | ⟨rfl, rfl, ht1, ht2⟩ | ⟨rfl, ht2, hJ1⟩ | ⟨rfl, ht1, hJ2⟩ | ⟨hJ1, hJ2⟩)
    · exact hG.mono_contacts hsub rfl
    · exact (ReachableWithin.single hcmem).weaken ht1 ht2
    · exact (hJ1.mono_contacts hsub rfl).trans ((ReachableWithin.single hcmem).weaken le_rfl ht2)
    · exact ((ReachableWithin.single hcmem).weaken ht1 le_rfl).trans (hJ2.mono_contacts hsub rfl)
    · exact ((hJ1.mono_contacts hsub rfl).trans (ReachableWithin.single hcmem)).trans
        (hJ2.mono_contacts hsub rfl)

/-! ### Timed Iteration Helper over `Fin n` -/

/-- Timed fold over indices `0, 1, ..., k - 1` of `Fin n` (`k ≤ n`), charging 1 tick per
iteration to account for loop control overhead. -/
@[expose] def foldFinM {α : Type*} {n : ℕ} (f : Fin n → α → TimeM ℕ α) :
    (k : ℕ) → k ≤ n → α → TimeM ℕ α
  | 0, _, acc => pure acc
  | k + 1, hk, acc => do
      let acc₁ ← foldFinM f k (by omega) acc
      TimeM.tick 1
      f ⟨k, hk⟩ acc₁

private theorem foldFinM_spec {α : Type*} {n : ℕ} (f : Fin n → α → TimeM ℕ α)
    (P : ℕ → α → Prop) (B : ℕ)
    (hstep : ∀ (i : ℕ) (hi : i < n) (acc : α), P i acc →
      P (i + 1) (f ⟨i, hi⟩ acc).ret ∧ (f ⟨i, hi⟩ acc).time ≤ B) :
    ∀ (k : ℕ) (hk : k ≤ n) (acc : α), P 0 acc →
      P k (foldFinM f k hk acc).ret ∧ (foldFinM f k hk acc).time ≤ k * (B + 1)
  | 0, _, acc, h0 => by simp [foldFinM, h0]
  | k + 1, hk, acc, h0 => by
      have hih := foldFinM_spec f P B hstep k (by omega) acc h0
      have hs := hstep k hk (foldFinM f k (by omega) acc).ret hih.1
      unfold foldFinM
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      refine ⟨hs.1, ?_⟩
      have hmul : (k + 1) * (B + 1) = k * (B + 1) + (B + 1) := by ring
      omega

/-! ### Compact Timed Transitive Closure (`CompactTTC`, `main.tex:312-345`) -/

/-- Compact Timed Transitive Closure storing an `n × n` matrix of compact two-bitvector
non-nested interval sets (`CompactIntervalSet`, Section 2.1 & Section 3). -/
@[ext]
structure CompactTTC (n : ℕ) where
  /-- Compact two-bitvector interval set `T(u, v)` for each ordered pair `(u, v)`. -/
  table : Fin n → Fin n → CompactIntervalSet

namespace CompactTTC

/-- Empty TTC on `n` vertices. -/
@[expose] def empty (n : ℕ) : CompactTTC n :=
  ⟨fun _ _ => CompactIntervalSet.empty⟩

theorem empty_table {n : ℕ} (u v : Fin n) :
    (empty n).table u v = CompactIntervalSet.empty := rfl

/-- Update a single matrix cell `(x, y)` of the TTC. -/
@[expose] def set {n : ℕ} (T : CompactTTC n) (x y : Fin n)
    (S : CompactIntervalSet) : CompactTTC n :=
  ⟨fun u v => if u = x ∧ v = y then S else T.table u v⟩

/-- Full TTC invariant connecting `T : CompactTTC n` to temporal graph `G`:
every cell `(u, v)` is a valid `(m, l)` compact interval set whose intervals have departures in
`[1, G.lifetime]` and faithfully answer all reachability queries `ReachableWithin G u v t₁ t₂`. -/
@[expose] def Invariant {n : ℕ} (m l : ℕ) (G : TemporalGraph (Fin n)) (T : CompactTTC n) : Prop :=
  ∀ u v : Fin n,
    (T.table u v).Valid m l ∧
    (∀ I ∈ (T.table u v).intervals, 1 ≤ I.dep ∧ I.dep ≤ G.lifetime) ∧
    (∀ t₁ t₂ : ℕ, ReachableWithin G u v t₁ t₂ ↔
      ∃ I ∈ (T.table u v).intervals, I.SubInterval ⟨t₁, t₂⟩)

theorem invariant_empty {n : ℕ} (m l τ δ : ℕ) :
    Invariant m l (TemporalGraph.empty (V := Fin n) τ δ) (empty n) := by
  intro u v
  refine ⟨CompactIntervalSet.valid_empty m l, ?_, ?_⟩
  · intro I hI
    simp [empty, CompactIntervalSet.intervals_empty] at hI
  · intro t₁ t₂
    simp only [empty, CompactIntervalSet.intervals_empty, Finset.notMem_empty, false_and,
      exists_false, iff_false]
    rintro ⟨J, ⟨hne, _, _, hmem, _⟩, _, _⟩
    have hc := hmem (J.head hne) (List.head_mem hne)
    simp [TemporalGraph.empty] at hc

theorem Invariant.card_le_lifetime {n m l : ℕ} {G : TemporalGraph (Fin n)} {T : CompactTTC n}
    (hT : Invariant m l G T) (u v : Fin n) :
    (T.table u v).intervals.card ≤ G.lifetime :=
  (hT u v).1.isNonNested.card_le_of_dep_bounds (hT u v).2.1

theorem Invariant.dep_le_arr {n m l : ℕ} {G : TemporalGraph (Fin n)} {T : CompactTTC n}
    (hT : Invariant m l G T) (u v : Fin n) {I : TimeInterval} (hI : I ∈ (T.table u v).intervals) :
    I.dep ≤ I.arr := by
  rcases mem_bvIntervalSet_iff.mp hI with ⟨j, hj1, hj2, rfl⟩
  exact (hT u v).1.2.2.dep_le_arr j hj1 hj2

/-! #### `can_reach(u, v, t₁, t₂)` (`main.tex:325, 340-341`) -/

/-- `can_reach(u, v, t₁, t₂)`: tests whether `u` can reach `v` within `[t₁, t₂]` by a single call
to `findNextM` (`main.tex:340-341`). -/
@[expose] def canReachM {n : ℕ} (T : CompactTTC n) (u v : Fin n) (t₁ t₂ : ℕ) :
    TimeM ℕ Bool := do
  let optI ← (T.table u v).findNextM t₁
  match optI with
  | none => pure false
  | some I => pure (decide (I.arr ≤ t₂))

/-- Correctness and `O(log τ)` worst-case time bound for `can_reach` (`main.tex:340-341`). -/
theorem canReachM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    (u v : Fin n) (t₁ t₂ : ℕ) :
    ((T.canReachM u v t₁ t₂).ret = true ↔ ReachableWithin G u v t₁ t₂) ∧
    (T.canReachM u v t₁ t₂).time ≤ (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) := by
  have hfn := CompactIntervalSet.findNextM_spec hm hl (hT u v).1 (hT.card_le_lifetime u v) t₁
  have hex := CompactIntervalSet.exists_subInterval_iff_findNextM hm hl (hT u v).1
    (hT.card_le_lifetime u v) t₁ t₂
  unfold canReachM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  cases hopt : ((T.table u v).findNextM t₁).ret with
  | none =>
      simp only [TimeM.ret_pure, TimeM.time_pure, Bool.false_eq_true, false_iff, add_zero]
      refine ⟨?_, hfn.2.2.2⟩
      rw [(hT u v).2.2 t₁ t₂, hex, hopt]
      rintro ⟨I, hcontra, _⟩; cases hcontra
  | some I =>
      simp only [TimeM.ret_pure, TimeM.time_pure, decide_eq_true_eq, add_zero]
      refine ⟨?_, hfn.2.2.2⟩
      rw [(hT u v).2.2 t₁ t₂, hex, hopt]
      constructor
      · intro hle; exact ⟨I, rfl, hle⟩
      · rintro ⟨I', heq, hle⟩; cases heq; exact hle

/-! #### `is_connected(t₁, t₂)` (`main.tex:326, 342`) -/

/-- `is_connected(t₁, t₂)`: tests whether every ordered pair of distinct vertices `(u, v)`
satisfies `can_reach(u, v, t₁, t₂)` (`main.tex:342`). -/
@[expose] def isConnectedM {n : ℕ} (T : CompactTTC n) (t₁ t₂ : ℕ) : TimeM ℕ Bool :=
  foldFinM (fun u accU =>
    foldFinM (fun v accV =>
      if u = v then pure accV
      else do
        let ok ← T.canReachM u v t₁ t₂
        pure (accV && ok)) n le_rfl accU) n le_rfl true

/-- Correctness and `O(n² log τ)` worst-case time bound for `is_connected` (`main.tex:342`). -/
theorem isConnectedM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    (t₁ t₂ : ℕ) :
    ((T.isConnectedM t₁ t₂).ret = true ↔ IsTemporallyConnected G t₁ t₂) ∧
    (T.isConnectedM t₁ t₂).time ≤
      (4 * m + 4 * l + 6) * n * n * (Nat.log 2 G.lifetime + 1) := by
  set B := (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1)
  have hinner : ∀ (u : Fin n) (accU : Bool),
      ((foldFinM (fun v accV =>
          if u = v then pure accV
          else do
            let ok ← T.canReachM u v t₁ t₂
            pure (accV && ok)) n le_rfl accU).ret = true ↔
        accU = true ∧ ∀ v : Fin n, u ≠ v → ReachableWithin G u v t₁ t₂) ∧
      (foldFinM (fun v accV =>
          if u = v then pure accV
          else do
            let ok ← T.canReachM u v t₁ t₂
            pure (accV && ok)) n le_rfl accU).time ≤ n * (B + 1) := by
    intro u accU
    have h := foldFinM_spec
      (f := fun (v : Fin n) (accV : Bool) =>
        if u = v then pure accV
        else do
          let ok ← T.canReachM u v t₁ t₂
          pure (accV && ok))
      (P := fun j acc => acc = true ↔
        accU = true ∧ ∀ (v : Fin n), v.val < j → u ≠ v → ReachableWithin G u v t₁ t₂)
      (B := B)
      (fun j hj acc hacc => by
        by_cases heq : u = ⟨j, hj⟩
        · subst heq
          simp only [↓reduceIte, TimeM.ret_pure, TimeM.time_pure]
          refine ⟨?_, Nat.zero_le _⟩
          rw [hacc]
          constructor
          · rintro ⟨ha, hall⟩
            refine ⟨ha, fun v hv hne => ?_⟩
            by_cases hlt : v.val < j
            · exact hall v hlt hne
            · have hvj : v = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
              exact absurd hvj.symm hne
          · rintro ⟨ha, hall⟩
            exact ⟨ha, fun v hv hne => hall v (by omega) hne⟩
        · simp only [heq, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind,
            TimeM.time_pure, Bool.and_eq_true, add_zero]
          have hcr := canReachM_spec hm hl hT u ⟨j, hj⟩ t₁ t₂
          refine ⟨?_, hcr.2⟩
          rw [hacc, hcr.1]
          constructor
          · rintro ⟨⟨ha, hall⟩, hcur⟩
            refine ⟨ha, fun v hv hne => ?_⟩
            by_cases hlt : v.val < j
            · exact hall v hlt hne
            · have hvj : v = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
              rwa [hvj]
          · rintro ⟨ha, hall⟩
            exact ⟨⟨ha, fun v hv hne => hall v (by omega) hne⟩,
              hall ⟨j, hj⟩ (by simp) heq⟩)
      n le_rfl accU (by simp)
    refine ⟨?_, h.2⟩
    rw [h.1]
    exact ⟨fun ⟨ha, hall⟩ => ⟨ha, fun v hne => hall v v.isLt hne⟩,
      fun ⟨ha, hall⟩ => ⟨ha, fun v _ hne => hall v hne⟩⟩
  have houter := foldFinM_spec
    (f := fun (u : Fin n) (accU : Bool) =>
      foldFinM (fun v accV =>
        if u = v then pure accV
        else do
          let ok ← T.canReachM u v t₁ t₂
          pure (accV && ok)) n le_rfl accU)
    (P := fun i acc => acc = true ↔
      ∀ (u v : Fin n), u.val < i → u ≠ v → ReachableWithin G u v t₁ t₂)
    (B := n * (B + 1))
    (fun i hi acc hacc => by
      have hin := hinner ⟨i, hi⟩ acc
      refine ⟨?_, hin.2⟩
      rw [hin.1, hacc]
      constructor
      · rintro ⟨hall, hcur⟩ u v hu hne
        by_cases hlt : u.val < i
        · exact hall u v hlt hne
        · have hui : u = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          rw [hui] at hne ⊢
          exact hcur v hne
      · intro hall
        exact ⟨fun u v hu hne => hall u v (by omega) hne,
          fun v hne => hall ⟨i, hi⟩ v (by simp) hne⟩)
    n le_rfl true (by simp)
  unfold isConnectedM
  refine ⟨?_, ?_⟩
  · rw [houter.1]
    exact ⟨fun h u v hne => h u v u.isLt hne, fun h u v _ hne => h u v hne⟩
  · have hlog1 : 1 ≤ Nat.log 2 G.lifetime + 1 := by omega
    have hstep_le : n * (n * (B + 1) + 1) ≤ (4 * m + 4 * l + 6) * n * n *
        (Nat.log 2 G.lifetime + 1) := by
      cases n with
      | zero => simp
      | succ k =>
          have h1 : B + 1 ≤ (4 * m + 4 * l + 5) * (Nat.log 2 G.lifetime + 1) := by
            dsimp only [B]
            have : 1 ≤ 1 * (Nat.log 2 G.lifetime + 1) := by omega
            have hadd : (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) +
                1 * (Nat.log 2 G.lifetime + 1) =
                (4 * m + 4 * l + 5) * (Nat.log 2 G.lifetime + 1) := by ring
            omega
          have h2 : (k + 1) * (B + 1) + 1 ≤
              (k + 1) * ((4 * m + 4 * l + 6) * (Nat.log 2 G.lifetime + 1)) := by
            have hmul := Nat.mul_le_mul_left (k + 1) h1
            have hone : 1 ≤ (k + 1) * (Nat.log 2 G.lifetime + 1) :=
              Nat.mul_le_mul (by omega : 1 ≤ k + 1) hlog1
            have heq : (k + 1) * ((4 * m + 4 * l + 5) * (Nat.log 2 G.lifetime + 1)) +
                (k + 1) * (Nat.log 2 G.lifetime + 1) =
                (k + 1) * ((4 * m + 4 * l + 6) * (Nat.log 2 G.lifetime + 1)) := by ring
            omega
          calc (k + 1) * ((k + 1) * (B + 1) + 1)
              ≤ (k + 1) * ((k + 1) * ((4 * m + 4 * l + 6) * (Nat.log 2 G.lifetime + 1))) :=
                Nat.mul_le_mul_left _ h2
            _ = (4 * m + 4 * l + 6) * (k + 1) * (k + 1) * (Nat.log 2 G.lifetime + 1) := by ring
    exact houter.2.trans hstep_le

/-! #### `add_contact(u, v, t)` for Unsorted Contact Insertions (`main.tex:324, 334-338`) -/

/-- Phase 1 of `add_contact(u, v, t)`: precompute `prevs w = find_prev(T(w, u), t)` for all
`w : Fin n` (`main.tex:337`). -/
@[expose] def computePrevsM {n : ℕ} (T : CompactTTC n) (u : Fin n) (t : ℕ) :
    TimeM ℕ (Fin n → Option TimeInterval) :=
  foldFinM (fun w prevs => do
    let r ← (T.table w u).findPrevM t
    pure (fun x => if x = w then r else prevs x)) n le_rfl (fun _ => none)

/-- Phase 2 of `add_contact(u, v, t)`: precompute `nexts z = find_next(T(v, z), t + δ)` for all
`z : Fin n` (`main.tex:337`). -/
@[expose] def computeNextsM {n : ℕ} (T : CompactTTC n) (v : Fin n) (tPlus : ℕ) :
    TimeM ℕ (Fin n → Option TimeInterval) :=
  foldFinM (fun z nexts => do
    let r ← (T.table v z).findNextM tPlus
    pure (fun y => if y = z then r else nexts y)) n le_rfl (fun _ => none)

/-- The unique candidate new interval for pair `(x, y)` induced by inserting contact `(u, v, t)`
with latency `δ`, given precomputed `prevs` and `nexts` (`main.tex:335-338`). -/
@[expose] def candidateInterval {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval) (x y : Fin n) : Option TimeInterval :=
  let dOpt : Option ℕ := if x = u then some t else (prevs x).map TimeInterval.dep
  let aOpt : Option ℕ := if y = v then some (t + δ) else (nexts y).map TimeInterval.arr
  match dOpt, aOpt with
  | some d, some a => some ⟨d, a⟩
  | _, _ => none

theorem candidateInterval_self {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval) :
    candidateInterval u v t δ prevs nexts u v = some ⟨t, t + δ⟩ := by
  simp [candidateInterval]

theorem candidateInterval_left_eq {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval) {y : Fin n} (hy : y ≠ v) :
    candidateInterval u v t δ prevs nexts u y =
      (nexts y).map (fun Iy => ⟨t, Iy.arr⟩) := by
  unfold candidateInterval
  simp only [↓reduceIte, hy]
  cases nexts y <;> rfl

theorem candidateInterval_right_eq {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval) {x : Fin n} (hx : x ≠ u) :
    candidateInterval u v t δ prevs nexts x v =
      (prevs x).map (fun Ix => ⟨Ix.dep, t + δ⟩) := by
  unfold candidateInterval
  simp only [hx, ↓reduceIte]
  cases prevs x <;> rfl

theorem candidateInterval_ne {n : ℕ} (u v : Fin n) (t δ : ℕ)
    (prevs nexts : Fin n → Option TimeInterval) {x y : Fin n} (hx : x ≠ u) (hy : y ≠ v) :
    candidateInterval u v t δ prevs nexts x y =
      match prevs x, nexts y with
      | some Ix, some Iy => some ⟨Ix.dep, Iy.arr⟩
      | _, _ => none := by
  unfold candidateInterval
  simp only [hx, hy, ↓reduceIte]
  cases prevs x <;> cases nexts y <;> rfl

/-- Phase 3 of `add_contact(u, v, t)`: insert each pair's candidate interval using
`CompactIntervalSet.insertFastM` (Theorem 2). -/
@[expose] def applyCandidateUpdatesM {n : ℕ} (m l : ℕ) (T : CompactTTC n)
    (u v : Fin n) (t δ : ℕ) (prevs nexts : Fin n → Option TimeInterval) :
    TimeM ℕ (CompactTTC n) :=
  foldFinM (fun x T_x =>
    foldFinM (fun y T_xy =>
      match candidateInterval u v t δ prevs nexts x y with
      | none => pure T_xy
      | some Ic => do
          let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
          pure (T_xy.set x y S')) n le_rfl T_x) n le_rfl T

/-- `add_contact(u, v, t)` for **unsorted** contact insertions (`main.tex:324, 334-338`) using
`CompactIntervalSet.insertFastM` (Theorem 2), achieving worst-case `O(n² log τ)` time. -/
@[expose] def addContactM {n : ℕ} (m l δ : ℕ) (T : CompactTTC n)
    (u v : Fin n) (t : ℕ) : TimeM ℕ (CompactTTC n) := do
  let prevs ← T.computePrevsM u t
  let nexts ← T.computeNextsM v (t + δ)
  T.applyCandidateUpdatesM m l u v t δ prevs nexts

theorem addContactM_time {n : ℕ} (m l δ : ℕ) (T : CompactTTC n) (u v : Fin n) (t : ℕ) :
    (T.addContactM m l δ u v t).time =
      (T.computePrevsM u t).time +
      ((T.computeNextsM v (t + δ)).time +
        (T.applyCandidateUpdatesM m l u v t δ (T.computePrevsM u t).ret
          (T.computeNextsM v (t + δ)).ret).time) := by
  simp [addContactM, TimeM.time_bind]

theorem computePrevsM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    (u : Fin n) (t : ℕ) :
    (∀ w : Fin n, (T.computePrevsM u t).ret w = ((T.table w u).findPrevM t).ret) ∧
    (T.computePrevsM u t).time ≤
      n * ((3 * m + 3 * l + 3) * (Nat.log 2 G.lifetime + 1) + 1) := by
  have h := foldFinM_spec
    (f := fun (w : Fin n) (prevs : Fin n → Option TimeInterval) => do
      let r ← (T.table w u).findPrevM t
      pure (fun x => if x = w then r else prevs x))
    (P := fun k prevs => ∀ (w : Fin n), w.val < k → prevs w = ((T.table w u).findPrevM t).ret)
    (B := (3 * m + 3 * l + 3) * (Nat.log 2 G.lifetime + 1))
    (fun k hk prevs hprevs => by
      have hfp := CompactIntervalSet.findPrevM_spec hm hl (hT ⟨k, hk⟩ u).1
        (hT.card_le_lifetime ⟨k, hk⟩ u) t
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
      refine ⟨fun w hw => ?_, hfp.2.2.2⟩
      by_cases heq : w = ⟨k, hk⟩
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hlt : w.val < k := by
          have : w.val ≠ k := fun hval => heq (Fin.ext hval)
          omega
        exact hprevs w hlt)
    n le_rfl (fun _ => none) (fun _ hw => by omega)
  exact ⟨fun w => h.1 w w.isLt, h.2⟩

theorem computeNextsM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    (v : Fin n) (tPlus : ℕ) :
    (∀ z : Fin n, (T.computeNextsM v tPlus).ret z = ((T.table v z).findNextM tPlus).ret) ∧
    (T.computeNextsM v tPlus).time ≤
      n * ((4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1) + 1) := by
  have h := foldFinM_spec
    (f := fun (z : Fin n) (nexts : Fin n → Option TimeInterval) => do
      let r ← (T.table v z).findNextM tPlus
      pure (fun y => if y = z then r else nexts y))
    (P := fun k nexts => ∀ (z : Fin n), z.val < k → nexts z = ((T.table v z).findNextM tPlus).ret)
    (B := (4 * m + 4 * l + 4) * (Nat.log 2 G.lifetime + 1))
    (fun k hk nexts hnexts => by
      have hfn := CompactIntervalSet.findNextM_spec hm hl (hT v ⟨k, hk⟩).1
        (hT.card_le_lifetime v ⟨k, hk⟩) tPlus
      simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
      refine ⟨fun z hz => ?_, hfn.2.2.2⟩
      by_cases heq : z = ⟨k, hk⟩
      · simp [heq]
      · simp only [heq, ↓reduceIte]
        have hlt : z.val < k := by
          have : z.val ≠ k := fun hval => heq (Fin.ext hval)
          omega
        exact hnexts z hlt)
    n le_rfl (fun _ => none) (fun _ hz => by omega)
  exact ⟨fun z => h.1 z z.isLt, h.2⟩

theorem prevs_reach_iff {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    {u : Fin n} {t : ℕ} {prevs : Fin n → Option TimeInterval}
    (hprevs : ∀ w : Fin n, prevs w = ((T.table w u).findPrevM t).ret)
    (x : Fin n) (t₁ : ℕ) :
    ReachableWithin G x u t₁ t ↔ ∃ Ix, prevs x = some Ix ∧ t₁ ≤ Ix.dep := by
  have hfp := CompactIntervalSet.findPrevM_spec hm hl (hT x u).1 (hT.card_le_lifetime x u) t
  rw [(hT x u).2.2 t₁ t, hprevs x]
  constructor
  · rintro ⟨I, hI, hsub⟩
    cases hopt : ((T.table x u).findPrevM t).ret with
    | none =>
        have hgt := (hfp.2.1.mp hopt) I hI
        exact absurd hsub.2 (by dsimp only; omega)
    | some Ix =>
        have hsp := (hfp.2.2.1 Ix).mp hopt
        have hle := hsp.2.2 I hI hsub.2
        exact ⟨Ix, rfl, hsub.1.trans hle.1⟩
  · rintro ⟨Ix, hopt, hd⟩
    have hsp := (hfp.2.2.1 Ix).mp hopt
    exact ⟨Ix, hsp.1, hd, hsp.2.1⟩

theorem nexts_reach_iff {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    {v : Fin n} {t : ℕ} {nexts : Fin n → Option TimeInterval}
    (hnexts : ∀ z : Fin n, nexts z = ((T.table v z).findNextM (t + G.latency)).ret)
    (y : Fin n) (t₂ : ℕ) :
    ReachableWithin G v y (t + G.latency) t₂ ↔ ∃ Iy, nexts y = some Iy ∧ Iy.arr ≤ t₂ := by
  have hfn := CompactIntervalSet.findNextM_spec hm hl (hT v y).1 (hT.card_le_lifetime v y)
    (t + G.latency)
  rw [(hT v y).2.2 (t + G.latency) t₂, hnexts y]
  constructor
  · rintro ⟨I, hI, hsub⟩
    cases hopt : ((T.table v y).findNextM (t + G.latency)).ret with
    | none =>
        have hlt := (hfn.2.1.mp hopt) I hI
        exact absurd hsub.1 (by dsimp only; omega)
    | some Iy =>
        have hsp := (hfn.2.2.1 Iy).mp hopt
        have hle := hsp.2.2 I hI hsub.1
        exact ⟨Iy, rfl, hle.2.trans hsub.2⟩
  · rintro ⟨Iy, hopt, ha⟩
    have hsp := (hfn.2.2.1 Iy).mp hopt
    exact ⟨Iy, hsp.1, hsp.2.1, ha⟩

private theorem candidateInterval_bounds {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} {T : CompactTTC n} (hT : Invariant m l G T)
    (u v : Fin n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.lifetime)
    {prevs nexts : Fin n → Option TimeInterval}
    (hprevs : ∀ w : Fin n, prevs w = ((T.table w u).findPrevM t).ret)
    (hnexts : ∀ z : Fin n, nexts z = ((T.table v z).findNextM (t + G.latency)).ret)
    (x y : Fin n) {Ic : TimeInterval}
    (hIc : candidateInterval u v t G.latency prevs nexts x y = some Ic) :
    1 ≤ Ic.dep ∧ Ic.dep ≤ G.lifetime ∧ Ic.dep ≤ Ic.arr := by
  unfold candidateInterval at hIc
  have hdep : ∀ d, (if x = u then some t else (prevs x).map TimeInterval.dep) = some d →
      1 ≤ d ∧ d ≤ G.lifetime ∧ d ≤ t := by
    intro d hd
    by_cases hxu : x = u
    · simp only [hxu, ↓reduceIte, Option.some.injEq] at hd
      subst hd; exact ⟨ht1, ht2, le_rfl⟩
    · simp only [hxu, ↓reduceIte, Option.map_eq_some_iff] at hd
      rcases hd with ⟨Ix, hpx, rfl⟩
      rw [hprevs x] at hpx
      have hfp := CompactIntervalSet.findPrevM_spec hm hl (hT x u).1 (hT.card_le_lifetime x u) t
      have hsp := (hfp.2.2.1 Ix).mp hpx
      have hb := (hT x u).2.1 Ix hsp.1
      have hle := hT.dep_le_arr x u hsp.1
      exact ⟨hb.1, hb.2, hle.trans hsp.2.1⟩
  have harr : ∀ a, (if y = v then some (t + G.latency) else (nexts y).map TimeInterval.arr) =
      some a → t + G.latency ≤ a := by
    intro a ha
    by_cases hyv : y = v
    · simp only [hyv, ↓reduceIte, Option.some.injEq] at ha
      subst ha; exact le_rfl
    · simp only [hyv, ↓reduceIte, Option.map_eq_some_iff] at ha
      rcases ha with ⟨Iy, hny, rfl⟩
      rw [hnexts y] at hny
      have hfn := CompactIntervalSet.findNextM_spec hm hl (hT v y).1 (hT.card_le_lifetime v y)
        (t + G.latency)
      have hsp := (hfn.2.2.1 Iy).mp hny
      have hle := hT.dep_le_arr v y hsp.1
      exact hsp.2.1.trans hle
  cases hdOpt : (if x = u then some t else (prevs x).map TimeInterval.dep) with
  | none => simp [hdOpt] at hIc
  | some d =>
      cases haOpt : (if y = v then some (t + G.latency) else (nexts y).map TimeInterval.arr) with
      | none => simp [hdOpt, haOpt] at hIc
      | some a =>
          simp only [hdOpt, haOpt, Option.some.injEq] at hIc
          subst hIc
          have h1 := hdep d hdOpt
          have h2 := harr a haOpt
          dsimp only
          exact ⟨h1.1, h1.2.1, by omega⟩

private theorem reachableWithin_addContact_candidate_iff {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hδ : 1 ≤ G.latency) {T : CompactTTC n} (hT : Invariant m l G T)
    (u v : Fin n) (t : ℕ)
    {prevs nexts : Fin n → Option TimeInterval}
    (hprevs : ∀ w : Fin n, prevs w = ((T.table w u).findPrevM t).ret)
    (hnexts : ∀ z : Fin n, nexts z = ((T.table v z).findNextM (t + G.latency)).ret)
    (x y : Fin n) (t₁ t₂ : ℕ) :
    ReachableWithin (G.addContact u v t) x y t₁ t₂ ↔
      (∃ Ic, candidateInterval u v t G.latency prevs nexts x y = some Ic ∧
        Ic.SubInterval ⟨t₁, t₂⟩) ∨
      ∃ I ∈ (T.table x y).intervals, I.SubInterval ⟨t₁, t₂⟩ := by
  rw [reachableWithin_addContact_iff hδ u v x y t t₁ t₂, (hT x y).2.2 t₁ t₂,
    prevs_reach_iff hm hl hT hprevs x t₁, nexts_reach_iff hm hl hT hnexts y t₂]
  have hpx_le : ∀ Ix, prevs x = some Ix → Ix.dep ≤ t := by
    intro Ix hpx
    rw [hprevs x] at hpx
    have hfp := CompactIntervalSet.findPrevM_spec hm hl (hT x u).1 (hT.card_le_lifetime x u) t
    have hsp := (hfp.2.2.1 Ix).mp hpx
    exact (hT.dep_le_arr x u hsp.1).trans hsp.2.1
  have hny_ge : ∀ Iy, nexts y = some Iy → t + G.latency ≤ Iy.arr := by
    intro Iy hny
    rw [hnexts y] at hny
    have hfn := CompactIntervalSet.findNextM_spec hm hl (hT v y).1 (hT.card_le_lifetime v y)
      (t + G.latency)
    have hsp := (hfn.2.2.1 Iy).mp hny
    exact hsp.2.1.trans (hT.dep_le_arr v y hsp.1)
  unfold candidateInterval
  by_cases hxu : x = u <;> by_cases hyv : y = v
  · subst hxu; subst hyv
    simp only [↓reduceIte, Option.some.injEq, exists_eq_left', TimeInterval.subInterval_iff,
      true_and]
    constructor
    · rintro (h | ⟨ht1, ht2⟩ | ⟨ht2, Ix, hpx, ht1⟩ | ⟨ht1, Iy, hny, ht2⟩ |
          ⟨⟨Ix, hpx, ht1⟩, ⟨Iy, hny, ht2⟩⟩)
      · exact Or.inr h
      · exact Or.inl ⟨ht1, ht2⟩
      · exact Or.inl ⟨ht1.trans (hpx_le Ix hpx), ht2⟩
      · exact Or.inl ⟨ht1, (hny_ge Iy hny).trans ht2⟩
      · exact Or.inl ⟨ht1.trans (hpx_le Ix hpx), (hny_ge Iy hny).trans ht2⟩
    · rintro (⟨ht1, ht2⟩ | h)
      · exact Or.inr (Or.inl ⟨ht1, ht2⟩)
      · exact Or.inl h
  · subst hxu
    cases hny : nexts y with
    | none =>
        simp only [↓reduceIte, hyv, Option.map_none, reduceCtorEq, false_and, and_false,
          exists_false, false_or, or_false]
    | some Iy =>
        simp only [↓reduceIte, hyv, Option.map_some, Option.some.injEq, exists_eq_left',
          true_and, false_and, false_or, TimeInterval.subInterval_iff]
        constructor
        · rintro (h | ⟨ht1, ht2⟩ | ⟨⟨Ix, hpx, ht1⟩, ht2⟩)
          · exact Or.inr h
          · exact Or.inl ⟨ht1, ht2⟩
          · exact Or.inl ⟨ht1.trans (hpx_le Ix hpx), ht2⟩
        · rintro (⟨ht1, ht2⟩ | h)
          · exact Or.inr (Or.inl ⟨ht1, ht2⟩)
          · exact Or.inl h
  · subst hyv
    cases hpx : prevs x with
    | none =>
        simp only [hxu, ↓reduceIte, Option.map_none, reduceCtorEq, false_and, and_false,
          exists_false, false_or, or_false]
    | some Ix =>
        simp only [hxu, ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left',
          true_and, false_and, false_or, TimeInterval.subInterval_iff]
        constructor
        · rintro (h | ⟨ht2, ht1⟩ | ⟨ht1, ⟨Iy, hny, ht2⟩⟩)
          · exact Or.inr h
          · exact Or.inl ⟨ht1, ht2⟩
          · exact Or.inl ⟨ht1, (hny_ge Iy hny).trans ht2⟩
        · rintro (⟨ht1, ht2⟩ | h)
          · exact Or.inr (Or.inl ⟨ht2, ht1⟩)
          · exact Or.inl h
  · cases hpx : prevs x with
    | none =>
        simp only [hxu, hyv, ↓reduceIte, Option.map_none, reduceCtorEq, false_and, and_false,
          exists_false, false_or, or_false]
    | some Ix =>
        cases hny : nexts y with
        | none =>
            simp only [hxu, hyv, ↓reduceIte, Option.map_some, Option.map_none, reduceCtorEq,
              false_and, and_false, exists_false, false_or, or_false]
        | some Iy =>
            simp only [hxu, hyv, ↓reduceIte, Option.map_some, Option.some.injEq, exists_eq_left',
              false_and, false_or, TimeInterval.subInterval_iff]
            constructor
            · rintro (h | ⟨ht1, ht2⟩)
              · exact Or.inr h
              · exact Or.inl ⟨ht1, ht2⟩
            · rintro (⟨ht1, ht2⟩ | h)
              · exact Or.inr ⟨ht1, ht2⟩
              · exact Or.inl h

theorem applyCandidateUpdatesM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hG : G.Valid) {T : CompactTTC n} (hT : Invariant m l G T)
    (u v : Fin n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.lifetime)
    {prevs nexts : Fin n → Option TimeInterval}
    (hprevs : ∀ w : Fin n, prevs w = ((T.table w u).findPrevM t).ret)
    (hnexts : ∀ z : Fin n, nexts z = ((T.table v z).findNextM (t + G.latency)).ret) :
    Invariant m l (G.addContact u v t)
      (T.applyCandidateUpdatesM m l u v t G.latency prevs nexts).ret ∧
    (∀ x y : Fin n,
      ((T.applyCandidateUpdatesM m l u v t G.latency prevs nexts).ret.table x y).intervals =
      match candidateInterval u v t G.latency prevs nexts x y with
      | none => (T.table x y).intervals
      | some Ic => insertNonNested (T.table x y).intervals Ic) ∧
    (T.applyCandidateUpdatesM m l u v t G.latency prevs nexts).time ≤
      n * (n * ((124 * m + 100 * l + 114) * (Nat.log 2 G.lifetime + 1) + 1) + 1) := by
  set B := (124 * m + 100 * l + 114) * (Nat.log 2 G.lifetime + 1)
  let CellDone (x y : Fin n) (S : CompactIntervalSet) : Prop :=
    S.Valid m l ∧
    S.intervals =
      (match candidateInterval u v t G.latency prevs nexts x y with
       | none => (T.table x y).intervals
       | some Ic => insertNonNested (T.table x y).intervals Ic)
  have hinner : ∀ (x : Fin n) (T_x : CompactTTC n),
      (∀ y : Fin n, T_x.table x y = T.table x y) →
      (∀ (x' y : Fin n), x' ≠ x →
        (foldFinM (fun y T_xy =>
          match candidateInterval u v t G.latency prevs nexts x y with
          | none => pure T_xy
          | some Ic => do
              let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
              pure (T_xy.set x y S')) n le_rfl T_x).ret.table x' y = T_x.table x' y) ∧
      (∀ y : Fin n, CellDone x y
        ((foldFinM (fun y T_xy =>
          match candidateInterval u v t G.latency prevs nexts x y with
          | none => pure T_xy
          | some Ic => do
              let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
              pure (T_xy.set x y S')) n le_rfl T_x).ret.table x y)) ∧
      (foldFinM (fun y T_xy =>
        match candidateInterval u v t G.latency prevs nexts x y with
        | none => pure T_xy
        | some Ic => do
            let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
            pure (T_xy.set x y S')) n le_rfl T_x).time ≤ n * (B + 1) := by
    intro x T_x hTx
    have h := foldFinM_spec
      (f := fun (y : Fin n) (T_xy : CompactTTC n) =>
        match candidateInterval u v t G.latency prevs nexts x y with
        | none => pure T_xy
        | some Ic => do
            let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
            pure (T_xy.set x y S'))
      (P := fun j T_xy =>
        (∀ x' y : Fin n, x' ≠ x → T_xy.table x' y = T_x.table x' y) ∧
        (∀ y : Fin n, j ≤ y.val → T_xy.table x y = T.table x y) ∧
        (∀ y : Fin n, y.val < j → CellDone x y (T_xy.table x y)))
      (B := B)
      (fun j hj T_xy ⟨hother, hrest, hdone⟩ => by
        cases hcand : candidateInterval u v t G.latency prevs nexts x ⟨j, hj⟩ with
        | none =>
            simp only [TimeM.ret_pure, TimeM.time_pure]
            refine ⟨⟨hother, fun y hy => hrest y (by omega), fun y hy => ?_⟩, Nat.zero_le _⟩
            by_cases hlt : y.val < j
            · exact hdone y hlt
            · have hyj : y = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
              subst hyj
              rw [hrest ⟨j, hj⟩ le_rfl]
              exact ⟨(hT x ⟨j, hj⟩).1, by simp [hcand]⟩
        | some Ic =>
            simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_pure, add_zero]
            have hcur : T_xy.table x ⟨j, hj⟩ = T.table x ⟨j, hj⟩ := hrest ⟨j, hj⟩ le_rfl
            have hbd := candidateInterval_bounds hm hl hT u v ht1 ht2 hprevs hnexts x ⟨j, hj⟩ hcand
            have hins := CompactIntervalSet.insertFastM_spec hm hl (hT x ⟨j, hj⟩).1
              (hT.card_le_lifetime x ⟨j, hj⟩) hbd.1 hbd.2.2
            rw [hcur]
            refine ⟨⟨?_, ?_, ?_⟩, hins.2.2.2⟩
            · intro x' y hne
              simp [CompactTTC.set, hne, hother x' y hne]
            · intro y hy
              have hne : y ≠ ⟨j, hj⟩ := fun heq => by
                have hv : y.val = j := congrArg Fin.val heq
                omega
              simp [CompactTTC.set, hne, hrest y (by omega)]
            · intro y hy
              by_cases hlt : y.val < j
              · have hne : y ≠ ⟨j, hj⟩ := fun heq => by
                  have hv : y.val = j := congrArg Fin.val heq
                  omega
                simp only [CompactTTC.set, hne, and_false, ↓reduceIte]
                exact hdone y hlt
              · have hyj : y = ⟨j, hj⟩ := Fin.ext (by dsimp only; omega)
                subst hyj
                simp only [CompactTTC.set, and_self, ↓reduceIte]
                exact ⟨hins.1, by simp [hcand, hins.2.1]⟩)
      n le_rfl T_x ⟨fun _ _ _ => rfl, fun y _ => hTx y, fun _ hy => by omega⟩
    exact ⟨h.1.1, fun y => h.1.2.2 y y.isLt, h.2⟩
  have houter := foldFinM_spec
    (f := fun (x : Fin n) (T_x : CompactTTC n) =>
      foldFinM (fun y T_xy =>
        match candidateInterval u v t G.latency prevs nexts x y with
        | none => pure T_xy
        | some Ic => do
            let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
            pure (T_xy.set x y S')) n le_rfl T_x)
    (P := fun i T_x =>
      (∀ x y : Fin n, i ≤ x.val → T_x.table x y = T.table x y) ∧
      (∀ x y : Fin n, x.val < i → CellDone x y (T_x.table x y)))
    (B := n * (B + 1))
    (fun i hi T_x ⟨hrest, hdone⟩ => by
      have hin := hinner ⟨i, hi⟩ T_x (fun y => hrest ⟨i, hi⟩ y le_rfl)
      refine ⟨⟨?_, ?_⟩, hin.2.2⟩
      · intro x y hx
        have hne : x ≠ ⟨i, hi⟩ := fun heq => by
          have hv : x.val = i := congrArg Fin.val heq
          omega
        rw [hin.1 x y hne]
        exact hrest x y (by omega)
      · intro x y hx
        by_cases hlt : x.val < i
        · have hne : x ≠ ⟨i, hi⟩ := fun heq => by
            have hv : x.val = i := congrArg Fin.val heq
            omega
          rw [hin.1 x y hne]
          exact hdone x y hlt
        · have hxi : x = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
          subst hxi
          exact hin.2.1 y)
    n le_rfl T ⟨fun _ _ _ => rfl, fun _ _ hx => by omega⟩
  unfold applyCandidateUpdatesM
  have hcells : ∀ x y : Fin n, CellDone x y
      ((foldFinM (fun x T_x =>
        foldFinM (fun y T_xy =>
          match candidateInterval u v t G.latency prevs nexts x y with
          | none => pure T_xy
          | some Ic => do
              let S' ← (T_xy.table x y).insertFastM m l Ic.dep Ic.arr
              pure (T_xy.set x y S')) n le_rfl T_x) n le_rfl T).ret.table x y) :=
    fun x y => houter.1.2 x y x.isLt
  refine ⟨?_, fun x y => (hcells x y).2, houter.2⟩
  intro x y
  rcases hcells x y with ⟨hval, hint⟩
  refine ⟨hval, ?_, ?_⟩
  · intro I hI
    rw [hint] at hI
    cases hcand : candidateInterval u v t G.latency prevs nexts x y with
    | none =>
        simp only [hcand] at hI
        exact (hT x y).2.1 I hI
    | some Ic =>
        simp only [hcand] at hI
        by_cases hEq : I = Ic
        · subst hEq
          have hbd := candidateInterval_bounds hm hl hT u v ht1 ht2 hprevs hnexts x y hcand
          exact ⟨hbd.1, hbd.2.1⟩
        · exact (hT x y).2.1 I (mem_insertNonNested_of_ne hI hEq)
  · intro t₁ t₂
    rw [reachableWithin_addContact_candidate_iff hm hl hG.1 hT u v t hprevs hnexts x y t₁ t₂, hint]
    cases hcand : candidateInterval u v t G.latency prevs nexts x y with
    | none => simp
    | some Ic =>
        simp only [Option.some.injEq, exists_eq_left']
        exact (exists_subInterval_insertNonNested_iff Ic ⟨t₁, t₂⟩).symm

/-- **Correctness and `O(n² log τ)` worst-case time bound for unsorted `add_contact(u, v, t)`**
(`main.tex:324, 334-338`, upgraded to worst-case via Theorem 2 `insertFastM`). -/
theorem addContactM_spec {n m l : ℕ} (hm : 3 ≤ m) (hl : 2 ≤ l)
    {G : TemporalGraph (Fin n)} (hG : G.Valid) {T : CompactTTC n} (hT : Invariant m l G T)
    (u v : Fin n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ G.lifetime) :
    Invariant m l (G.addContact u v t) (T.addContactM m l G.latency u v t).ret ∧
    (T.addContactM m l G.latency u v t).time ≤
      (131 * m + 107 * l + 125) * n * n * (Nat.log 2 G.lifetime + 1) := by
  have hp := computePrevsM_spec hm hl hT u t
  have hn := computeNextsM_spec hm hl hT v (t + G.latency)
  have ha := applyCandidateUpdatesM_spec hm hl hG hT u v ht1 ht2 hp.1 hn.1
  unfold addContactM
  simp only [TimeM.ret_bind, TimeM.time_bind]
  refine ⟨ha.1, ?_⟩
  set L := Nat.log 2 G.lifetime + 1
  have hL : 1 ≤ L := by omega
  cases n with
  | zero =>
      have hp0 : (T.computePrevsM u t).time = 0 := Nat.eq_zero_of_le_zero (by simpa using hp.2)
      have hn0 : (T.computeNextsM v (t + G.latency)).time = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using hn.2)
      have ha0 : (T.applyCandidateUpdatesM m l u v t G.latency (T.computePrevsM u t).ret
          (T.computeNextsM v (t + G.latency)).ret).time = 0 :=
        Nat.eq_zero_of_le_zero (by simpa using ha.2.2)
      omega
  | succ k =>
      have hnn : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
      have hp' : (T.computePrevsM u t).time ≤ (3 * m + 3 * l + 4) * (k + 1) * (k + 1) * L := by
        have h1 : (3 * m + 3 * l + 3) * L + 1 ≤ (3 * m + 3 * l + 4) * L := by
          have : (3 * m + 3 * l + 3) * L + L = (3 * m + 3 * l + 4) * L := by ring
          omega
        calc (T.computePrevsM u t).time
            ≤ (k + 1) * ((3 * m + 3 * l + 3) * L + 1) := hp.2
          _ ≤ (k + 1) * ((3 * m + 3 * l + 4) * L) := Nat.mul_le_mul_left _ h1
          _ ≤ ((k + 1) * (k + 1)) * ((3 * m + 3 * l + 4) * L) := Nat.mul_le_mul_right _ hnn
          _ = (3 * m + 3 * l + 4) * (k + 1) * (k + 1) * L := by ring
      have hn' : (T.computeNextsM v (t + G.latency)).time ≤
          (4 * m + 4 * l + 5) * (k + 1) * (k + 1) * L := by
        have h1 : (4 * m + 4 * l + 4) * L + 1 ≤ (4 * m + 4 * l + 5) * L := by
          have : (4 * m + 4 * l + 4) * L + L = (4 * m + 4 * l + 5) * L := by ring
          omega
        calc (T.computeNextsM v (t + G.latency)).time
            ≤ (k + 1) * ((4 * m + 4 * l + 4) * L + 1) := hn.2
          _ ≤ (k + 1) * ((4 * m + 4 * l + 5) * L) := Nat.mul_le_mul_left _ h1
          _ ≤ ((k + 1) * (k + 1)) * ((4 * m + 4 * l + 5) * L) := Nat.mul_le_mul_right _ hnn
          _ = (4 * m + 4 * l + 5) * (k + 1) * (k + 1) * L := by ring
      have ha' : (T.applyCandidateUpdatesM m l u v t G.latency (T.computePrevsM u t).ret
          (T.computeNextsM v (t + G.latency)).ret).time ≤
          (124 * m + 100 * l + 116) * (k + 1) * (k + 1) * L := by
        have h1 : (124 * m + 100 * l + 114) * L + 1 ≤ (124 * m + 100 * l + 115) * L := by
          have : (124 * m + 100 * l + 114) * L + L = (124 * m + 100 * l + 115) * L := by ring
          omega
        have h2 : (k + 1) * ((124 * m + 100 * l + 114) * L + 1) + 1 ≤
            (k + 1) * ((124 * m + 100 * l + 116) * L) := by
          have hmul := Nat.mul_le_mul_left (k + 1) h1
          have hone : 1 ≤ (k + 1) * L := Nat.mul_le_mul (by omega : 1 ≤ k + 1) hL
          have heq : (k + 1) * ((124 * m + 100 * l + 115) * L) + (k + 1) * L =
              (k + 1) * ((124 * m + 100 * l + 116) * L) := by ring
          omega
        calc (T.applyCandidateUpdatesM m l u v t G.latency (T.computePrevsM u t).ret
              (T.computeNextsM v (t + G.latency)).ret).time
            ≤ (k + 1) * ((k + 1) * ((124 * m + 100 * l + 114) * L + 1) + 1) := ha.2.2
          _ ≤ (k + 1) * ((k + 1) * ((124 * m + 100 * l + 116) * L)) :=
              Nat.mul_le_mul_left _ h2
          _ = (124 * m + 100 * l + 116) * (k + 1) * (k + 1) * L := by ring
      have htot : (3 * m + 3 * l + 4) * (k + 1) * (k + 1) * L +
          (4 * m + 4 * l + 5) * (k + 1) * (k + 1) * L +
          (124 * m + 100 * l + 116) * (k + 1) * (k + 1) * L =
          (131 * m + 107 * l + 125) * (k + 1) * (k + 1) * L := by ring
      omega

end CompactTTC

end Papers.arxiv_2308_11734
