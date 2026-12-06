module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luiz F. Afra Brito, Marcelo Keese
   Albertini, Bruno A. N. Travençolo, "A Dynamic Data Structure for Representing Timed
   Transitive Closures on Disk", arXiv:2306.13937, https://arxiv.org/abs/2306.13937. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Filter.Prod

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Temporal Graphs, Journeys, Reachability, and Expanded R-Tuples

Formalization of Sections 2 and 3.1 of Brito, Albertini, and Travençolo,
*"A Dynamic Data Structure for Representing Timed Transitive Closures on Disk"*
(`arXiv:2306.13937`), covering temporal graphs with constant latency, journeys
(Definition 1, `def:journey`), reachability (Definition 2, `def:reachability`),
R-tuples (Definition 3), left and right expansions (Definition 4), left and right
inclusion (Definition 5), left and right redundancy (Definition 6, `def:redundancy`),
and the $\Theta(n^2 \tau)$ maximum-size bound for non-redundant expanded R-tuple sets
(Lemma 1, `lemma:number`).

## Main definitions

* `Papers.arxiv_2306_13937.Contact`: a directed contact `(u, v, t)` in a temporal graph.
* `Papers.arxiv_2306_13937.TemporalGraph`: a directed temporal graph
  $\mathcal{G} = (V, E, \mathcal{T}, \rho, \delta)$ with lifetime $\mathcal{T} = [1, \tau]$
  and constant latency $\delta$.
* `Papers.arxiv_2306_13937.IsJourney`: time-respecting journey from `u` to `v`
  (Definition 1, `def:journey`).
* `Papers.arxiv_2306_13937.CanReach`: reachability within `[t₁, t₂]`
  (Definition 2, `def:reachability`).
* `Papers.arxiv_2306_13937.RTuple`, `ValidRTuple`: reachability tuples (Definition 3).
* `Papers.arxiv_2306_13937.leftExpansion`, `rightExpansion`, `leftExpandedSet`,
  `rightExpandedSet`: left and right expansions (Definition 4).
* `Papers.arxiv_2306_13937.LeftIncluded`, `RightIncluded`: inclusion orders (Definition 5).
* `Papers.arxiv_2306_13937.IsLeftRedundant`, `IsRightRedundant`,
  `IsLeftNonRedundant`, `IsRightNonRedundant`: redundancy and non-redundancy
  (Definition 6, `def:redundancy`).

## Main results

* `isJourney_iff_chain`: equivalence of inductive `IsJourney` with the explicit
  indexed-contact condition of Definition 1 (`def:journey`).
* `canReach_addContact_iff`: exact reachability update law when inserting a contact
  `(u, v, t)` with positive latency `1 ≤ G.latency`.
* `card_le_of_isLeftNonRedundant`, `card_le_of_isRightNonRedundant`:
  $|\mathcal{R}^*_{\mathrm{left}}| \le n^2 \tau$ and
  $|\mathcal{R}^*_{\mathrm{right}}| \le n^2 \tau$ (upper bound of Lemma 1, `lemma:number`).
* `maxLeftNonRedundantCard_eq`, `maxRightNonRedundantCard_eq`,
  `maxLeftNonRedundantCard_isTheta`, `maxRightNonRedundantCard_isTheta`:
  exact realization and asymptotic $\Theta(n^2 \tau)$ characterization
  (Lemma 1, `lemma:number`).
-/

public section

namespace Papers.arxiv_2306_13937

open Asymptotics Filter

section TemporalGraphs

variable {V : Type*}

/-- A directed contact `(u, v, t)` representing an interaction from vertex `src` to vertex
`dst` occurring at timestamp `time`. -/
@[ext]
structure Contact (V : Type*) where
  /-- Source vertex of the contact. -/
  src : V
  /-- Destination vertex of the contact. -/
  dst : V
  /-- Timestamp at which the contact occurs. -/
  time : ℕ
  deriving DecidableEq, Repr

/-- A directed temporal graph $\mathcal{G} = (V, E, \mathcal{T}, \rho, \delta)$ with
lifetime $\mathcal{T} = [1, \tau]$ (`lifetime`) and constant latency $\delta$ (`latency`),
following Section 2 (`sec:definitions`). -/
@[ext]
structure TemporalGraph (V : Type*) where
  /-- Underlying directed edge set $E \subseteq V \times V$. -/
  edges : Set (V × V)
  /-- Number of timestamps $\tau$, defining lifetime $\mathcal{T} = [1, \tau]$. -/
  lifetime : ℕ
  /-- Presence indicator $\rho : (V \times V) \times \mathbb{N} \to \{0, 1\}$. -/
  presence : V × V → ℕ → Bool
  /-- Constant traversal latency $\delta \in \mathbb{N}$. -/
  latency : ℕ
  /-- Presence is only true on edges of `G`, matching $\rho : E \times \mathcal{T} \to \{0, 1\}$. -/
  presence_mem_edges : ∀ e t, presence e t = true → e ∈ edges

namespace TemporalGraph

/-- A contact `c = (u, v, t)` is active in `G` when `(u, v) ∈ E`, `t ∈ [1, τ]`, and
`ρ((u, v), t) = 1`. -/
@[expose] def HasContact (G : TemporalGraph V) (c : Contact V) : Prop :=
  (c.src, c.dst) ∈ G.edges ∧ 1 ≤ c.time ∧ c.time ≤ G.lifetime ∧
    G.presence (c.src, c.dst) c.time = true

/-- The empty temporal graph on vertex type `V` with lifetime `τ` and latency `δ`. -/
@[expose] def empty (τ δ : ℕ) : TemporalGraph V where
  edges := ∅
  lifetime := τ
  presence := fun _ _ ↦ false
  latency := δ
  presence_mem_edges := by simp

/-- Insert a contact `(u, v, t)` into temporal graph `G` (non-chronological update). -/
@[expose] def addContact [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ) :
    TemporalGraph V where
  edges := insert (u, v) G.edges
  lifetime := G.lifetime
  presence := fun e s ↦ if e = (u, v) ∧ s = t then true else G.presence e s
  latency := G.latency
  presence_mem_edges := by
    intro e s hs
    split_ifs at hs with h
    · exact h.1 ▸ Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (G.presence_mem_edges e s hs)

/-- Complete temporal graph on `V` with lifetime `τ` and latency `δ` (all pairs present at
every timestamp in `[1, τ]`). -/
@[expose] def complete (τ δ : ℕ) : TemporalGraph V where
  edges := Set.univ
  lifetime := τ
  presence := fun _ _ ↦ true
  latency := δ
  presence_mem_edges := fun _ _ _ ↦ Set.mem_univ _

/-- Loopless complete temporal graph on `V` with lifetime `τ` and latency `δ` (all distinct
ordered pairs `u ≠ v` present at every timestamp in `[1, τ]`). -/
@[expose] def completeSimple [DecidableEq V] (τ δ : ℕ) : TemporalGraph V where
  edges := { e | e.1 ≠ e.2 }
  lifetime := τ
  presence := fun e _ ↦ decide (e.1 ≠ e.2)
  latency := δ
  presence_mem_edges := by
    intro e _ h
    exact of_decide_eq_true h

/-- No contact is active in `TemporalGraph.empty`. -/
@[simp]
theorem not_hasContact_empty (τ δ : ℕ) (c : Contact V) :
    ¬ (TemporalGraph.empty (V := V) τ δ).HasContact c := by
  intro ⟨he, _⟩
  exact he

/-- The lifetime of `TemporalGraph.empty τ δ` is `τ`. -/
@[simp]
theorem lifetime_empty (τ δ : ℕ) : (TemporalGraph.empty (V := V) τ δ).lifetime = τ := rfl

/-- The latency of `TemporalGraph.empty τ δ` is `δ`. -/
@[simp]
theorem latency_empty (τ δ : ℕ) : (TemporalGraph.empty (V := V) τ δ).latency = δ := rfl

/-- Every contact with timestamp in `[1, τ]` is active in `TemporalGraph.complete`. -/
theorem hasContact_complete_iff (τ δ : ℕ) (c : Contact V) :
    (TemporalGraph.complete (V := V) τ δ).HasContact c ↔ 1 ≤ c.time ∧ c.time ≤ τ := by
  simp [HasContact, complete]

/-- A contact is active in `TemporalGraph.completeSimple` iff `src ≠ dst` and `t ∈ [1, τ]`. -/
theorem hasContact_completeSimple_iff [DecidableEq V] (τ δ : ℕ) (c : Contact V) :
    (TemporalGraph.completeSimple (V := V) τ δ).HasContact c ↔
      c.src ≠ c.dst ∧ 1 ≤ c.time ∧ c.time ≤ τ := by
  simp only [HasContact, completeSimple, Set.mem_ofPred_eq, decide_eq_true_eq]
  tauto

/-- Adding a contact `(u, v, t)` with `1 ≤ t ≤ G.lifetime` activates `(u, v, t)` and preserves
all previously active contacts. -/
theorem hasContact_addContact_iff [DecidableEq V] (G : TemporalGraph V) {u v : V} {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ G.lifetime) (c : Contact V) :
    (G.addContact u v t).HasContact c ↔ G.HasContact c ∨ c = ⟨u, v, t⟩ := by
  constructor
  · rintro ⟨_, hc₁, hc₂, hp⟩
    by_cases hct : c = ⟨u, v, t⟩
    · exact Or.inr hct
    · left
      have hne : ¬ ((c.src, c.dst) = (u, v) ∧ c.time = t) := by
        rintro ⟨h1, h2⟩
        apply hct
        cases c
        simp only [Prod.mk.injEq] at h1
        simp only [Contact.mk.injEq]
        exact ⟨h1.1, h1.2, h2⟩
      simp only [addContact, hne, ↓reduceIte] at hp
      exact ⟨G.presence_mem_edges _ _ hp, hc₁, hc₂, hp⟩
  · rintro (h | rfl)
    · refine ⟨Set.mem_insert_of_mem _ h.1, h.2.1, h.2.2.1, ?_⟩
      simp only [addContact]
      split_ifs
      · rfl
      · exact h.2.2.2
    · exact ⟨Set.mem_insert _ _, ht₁, ht₂, by simp [addContact]⟩

/-- Adding a contact does not change the lifetime of `G`. -/
@[simp]
theorem lifetime_addContact [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ) :
    (G.addContact u v t).lifetime = G.lifetime := rfl

/-- Adding a contact does not change the latency of `G`. -/
@[simp]
theorem latency_addContact [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ) :
    (G.addContact u v t).latency = G.latency := rfl

/-- Adding a contact is monotone on active contacts. -/
theorem hasContact_mono_addContact [DecidableEq V] (G : TemporalGraph V) (u v : V) (t : ℕ)
    {c : Contact V} (hc : G.HasContact c) : (G.addContact u v t).HasContact c := by
  refine ⟨Set.mem_insert_of_mem _ hc.1, hc.2.1, hc.2.2.1, ?_⟩
  simp only [addContact]
  split_ifs
  · rfl
  · exact hc.2.2.2

end TemporalGraph

/-! ### Journeys and Reachability (Definitions 1 and 2) -/

/-- Departure timestamp $departure(\mathcal{J}) = t_1$ of a nonempty journey
(Definition 1, `def:journey`); defaults to `0` on `[]`. -/
@[expose] def journeyDeparture : List (Contact V) → ℕ
  | [] => 0
  | c :: _ => c.time

/-- Arrival timestamp $arrival(\mathcal{J}) = t_k + \delta$ of a nonempty journey with
constant latency `δ` (Definition 1, `def:journey`); defaults to `0` on `[]`. -/
@[expose] def journeyArrival (δ : ℕ) : List (Contact V) → ℕ
  | [] => 0
  | [c] => c.time + δ
  | _ :: c :: cs => journeyArrival δ (c :: cs)

/-- Duration $duration(\mathcal{J}) = arrival(\mathcal{J}) - departure(\mathcal{J})$
(Definition 1, `def:journey`). -/
@[expose] def journeyDuration (δ : ℕ) (J : List (Contact V)) : ℕ :=
  journeyArrival δ J - journeyDeparture J

/-- A journey is trivial if it consists of a single contact (Definition 1, `def:journey`). -/
@[expose] def IsTrivialJourney (J : List (Contact V)) : Prop :=
  J.length = 1

/-- Departure of a singleton journey `[c]` is `c.time`. -/
@[simp]
theorem journeyDeparture_cons (c : Contact V) (cs : List (Contact V)) :
    journeyDeparture (c :: cs) = c.time := rfl

/-- Arrival of a singleton journey `[c]` is `c.time + δ`. -/
@[simp]
theorem journeyArrival_singleton (δ : ℕ) (c : Contact V) :
    journeyArrival δ [c] = c.time + δ := rfl

/-- Arrival of a journey `c :: J` with nonempty tail `J` equals `journeyArrival δ J`. -/
theorem journeyArrival_cons_of_ne_nil (δ : ℕ) (c : Contact V) {J : List (Contact V)}
    (hJ : J ≠ []) : journeyArrival δ (c :: J) = journeyArrival δ J := by
  cases J with
  | nil => exact absurd rfl hJ
  | cons c' cs => rfl

/-- Departure of a concatenation `J₁ ++ J₂` with nonempty prefix `J₁`. -/
theorem journeyDeparture_append_of_ne_nil {J₁ : List (Contact V)} (hJ₁ : J₁ ≠ [])
    (J₂ : List (Contact V)) :
    journeyDeparture (J₁ ++ J₂) = journeyDeparture J₁ := by
  cases J₁ with
  | nil => exact absurd rfl hJ₁
  | cons c cs => rfl

/-- Arrival of a concatenation `J₁ ++ J₂` with nonempty suffix `J₂`. -/
theorem journeyArrival_append_of_ne_nil (δ : ℕ) (J₁ : List (Contact V)) {J₂ : List (Contact V)}
    (hJ₂ : J₂ ≠ []) :
    journeyArrival δ (J₁ ++ J₂) = journeyArrival δ J₂ := by
  induction J₁ with
  | nil => rfl
  | cons c cs ih =>
    have hne : cs ++ J₂ ≠ [] := fun h ↦ hJ₂ (List.append_eq_nil_iff.mp h).2
    rw [List.cons_append, journeyArrival_cons_of_ne_nil δ c hne, ih]

/-- A journey from `u` to `v` in temporal graph `G` (Definition 1, `def:journey`): a nonempty
sequence of contacts $\langle c_1, \dots, c_k \rangle$ in `G` whose underlying edges form a
directed walk from `u` to `v` with $t_{i+1} \ge t_i + \delta$ for all $1 \le i < k$. -/
inductive IsJourney (G : TemporalGraph V) : V → V → List (Contact V) → Prop
  /-- A trivial (single-contact) journey $\langle (u, v, t) \rangle$. -/
  | single {u v : V} {t : ℕ} (h : G.HasContact ⟨u, v, t⟩) :
      IsJourney G u v [⟨u, v, t⟩]
  /-- Prepending a contact `(u, w, t)` to a journey from `w` to `v` departing at `≥ t + δ`. -/
  | cons {u w v : V} {t : ℕ} {J : List (Contact V)}
      (hc : G.HasContact ⟨u, w, t⟩)
      (hJ : IsJourney G w v J)
      (ht : t + G.latency ≤ journeyDeparture J) :
      IsJourney G u v (⟨u, w, t⟩ :: J)

namespace IsJourney

/-- Every journey is nonempty. -/
theorem ne_nil {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : J ≠ [] := by
  cases h <;> simp

/-- Every contact in a journey is active in `G`. -/
theorem hasContact_of_mem {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) {c : Contact V} (hc : c ∈ J) : G.HasContact c := by
  induction h with
  | single h0 =>
    simp only [List.mem_singleton] at hc
    exact hc ▸ h0
  | cons h0 _ _ ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact h0
    · exact ih hmem

/-- Every journey departs at timestamp at least `1`. -/
theorem one_le_departure {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : 1 ≤ journeyDeparture J := by
  cases h with
  | single h0 => exact h0.2.1
  | cons h0 _ _ => exact h0.2.1

/-- Every journey departs at timestamp at most `G.lifetime`. -/
theorem departure_le_lifetime {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : journeyDeparture J ≤ G.lifetime := by
  cases h with
  | single h0 => exact h0.2.2.1
  | cons h0 _ _ => exact h0.2.2.1

/-- For every journey `J`, `departure J + G.latency ≤ arrival J`. -/
theorem departure_add_latency_le_arrival {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : journeyDeparture J + G.latency ≤ journeyArrival G.latency J := by
  induction h with
  | single _ => exact le_rfl
  | cons _ hJ ht ih =>
    rw [journeyDeparture_cons, journeyArrival_cons_of_ne_nil G.latency _ hJ.ne_nil]
    exact le_trans ht (le_trans (Nat.le_add_right _ _) ih)

/-- Every journey arrives at timestamp at least `1 + G.latency`. -/
theorem one_add_latency_le_arrival {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : 1 + G.latency ≤ journeyArrival G.latency J :=
  le_trans (Nat.add_le_add_right h.one_le_departure _) h.departure_add_latency_le_arrival

/-- Every journey arrives at timestamp at most `G.lifetime + G.latency`. -/
theorem arrival_le_lifetime_add_latency {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : journeyArrival G.latency J ≤ G.lifetime + G.latency := by
  induction h with
  | single h0 => exact Nat.add_le_add_right h0.2.2.1 _
  | cons _ hJ _ ih =>
    rw [journeyArrival_cons_of_ne_nil G.latency _ hJ.ne_nil]
    exact ih

/-- Concatenating two compatible journeys produces a valid journey. -/
theorem append {G : TemporalGraph V} {u w v : V} {J₁ J₂ : List (Contact V)}
    (h₁ : IsJourney G u w J₁) (h₂ : IsJourney G w v J₂)
    (ht : journeyArrival G.latency J₁ ≤ journeyDeparture J₂) :
    IsJourney G u v (J₁ ++ J₂) := by
  induction h₁ with
  | single h0 =>
    exact IsJourney.cons h0 h₂ ht
  | cons h0 hJ hstep ih =>
    rw [List.cons_append]
    rw [journeyArrival_cons_of_ne_nil G.latency _ hJ.ne_nil] at ht
    refine IsJourney.cons h0 (ih h₂ ht) ?_
    rwa [journeyDeparture_append_of_ne_nil hJ.ne_nil]

/-- Adding a contact to `G` preserves every existing journey. -/
theorem mono_addContact [DecidableEq V] {G : TemporalGraph V} {u v a b : V} {t : ℕ}
    {J : List (Contact V)} (h : IsJourney G a b J) :
    IsJourney (G.addContact u v t) a b J := by
  induction h with
  | single h0 => exact IsJourney.single (G.hasContact_mono_addContact u v t h0)
  | cons h0 _ ht ih => exact IsJourney.cons (G.hasContact_mono_addContact u v t h0) ih ht

/-- The first contact of a journey starts at `u`. -/
theorem head_src {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : (J.head h.ne_nil).src = u := by
  cases h <;> rfl

/-- The last contact of a journey ends at `v`. -/
theorem getLast_dst {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) : (J.getLast h.ne_nil).dst = v := by
  induction h with
  | single _ => rfl
  | cons _ hJ _ ih =>
    simpa [List.getLast_cons hJ.ne_nil] using ih

/-- Equivalence of inductive `IsJourney` with the explicit indexed-contact condition
of Definition 1 (`def:journey`, `main.tex:239-244`). -/
theorem iff_chain (G : TemporalGraph V) (u v : V) (J : List (Contact V)) :
    IsJourney G u v J ↔
      ∃ (hne : J ≠ []),
        (J.head hne).src = u ∧
        (J.getLast hne).dst = v ∧
        (∀ c ∈ J, G.HasContact c) ∧
        (∀ (i : ℕ) (hi : i + 1 < J.length),
          (J[i]'(Nat.lt_of_succ_lt hi)).dst = (J[i + 1]'hi).src ∧
          (J[i]'(Nat.lt_of_succ_lt hi)).time + G.latency ≤ (J[i + 1]'hi).time) := by
  constructor
  · intro h
    refine ⟨h.ne_nil, h.head_src, h.getLast_dst, fun _ hc ↦ h.hasContact_of_mem hc, ?_⟩
    induction h with
    | single _ =>
      intro i hi
      simp at hi
    | cons h0 hJ ht ih =>
      intro i hi
      cases i with
      | zero =>
        cases hJ with
        | single _ => exact ⟨rfl, ht⟩
        | cons _ _ _ => exact ⟨rfl, ht⟩
      | succ j =>
        exact ih j (by simpa using hi)
  · rintro ⟨hne, hhead, hlast, hmem, hchain⟩
    induction J generalizing u with
    | nil => exact absurd rfl hne
    | cons c cs ih =>
      cases cs with
      | nil =>
        simp only [List.head_cons] at hhead
        simp only [List.getLast_singleton] at hlast
        have hc := hmem c List.mem_cons_self
        cases c
        simp only at hhead hlast
        subst hhead hlast
        exact IsJourney.single hc
      | cons c' cs' =>
        have hne' : c' :: cs' ≠ [] := List.cons_ne_nil _ _
        simp only [List.head_cons] at hhead
        simp only [List.getLast_cons hne'] at hlast
        have hc := hmem c List.mem_cons_self
        have hstep := hchain 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep
        have htail : IsJourney G c.dst v (c' :: cs') := by
          apply ih (u := c.dst) hne' hstep.1.symm hlast
          · intro x hx
            exact hmem x (List.mem_cons_of_mem _ hx)
          · intro i hi
            exact hchain (i + 1) (by simpa using hi)
        cases c
        simp only at hhead
        subst hhead
        exact IsJourney.cons hc htail hstep.2

/-- Every contact in a journey occurs at timestamp at least `journeyDeparture J`. -/
theorem departure_le_time_of_mem {G : TemporalGraph V} {u v : V} {J : List (Contact V)}
    (h : IsJourney G u v J) {c : Contact V} (hc : c ∈ J) : journeyDeparture J ≤ c.time := by
  induction h with
  | single _ =>
    simp only [List.mem_singleton] at hc
    subst hc
    exact le_rfl
  | cons _ _ ht ih =>
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hmem
    · exact le_rfl
    · exact le_trans (le_trans (Nat.le_add_right _ _) ht) (ih hmem)

/-- In a journey with positive latency `1 ≤ G.latency`, every contact after the first occurs
strictly later than the first contact. -/
theorem departure_lt_time_of_mem_tail {G : TemporalGraph V} {u v : V} {c : Contact V}
    {cs : List (Contact V)} (h : IsJourney G u v (c :: cs)) (hδ : 1 ≤ G.latency)
    {c' : Contact V} (hc' : c' ∈ cs) : c.time < c'.time := by
  cases h with
  | single _ => simp at hc'
  | cons _ hJ ht =>
    have hle := hJ.departure_le_time_of_mem hc'
    dsimp only
    omega

/-- Decomposition of a journey in `G.addContact u v t` when `1 ≤ G.latency` and
`1 ≤ t ≤ G.lifetime`: either the journey already lies in `G`, or it splits at the unique
occurrence of `(u, v, t)` into a (possibly empty) prefix in `G` arriving at `≤ t` and a
(possibly empty) suffix in `G` departing at `≥ t + G.latency`. -/
theorem split_addContact [DecidableEq V] {G : TemporalGraph V} {u v a b : V} {t : ℕ}
    (hδ : 1 ≤ G.latency) (ht₁ : 1 ≤ t) (ht₂ : t ≤ G.lifetime)
    {J : List (Contact V)} (hJ : IsJourney (G.addContact u v t) a b J) :
    IsJourney G a b J ∨
      ((a = u ∧ journeyDeparture J = t) ∨
        ∃ J₁, IsJourney G a u J₁ ∧ journeyDeparture J₁ = journeyDeparture J ∧
          journeyArrival G.latency J₁ ≤ t) ∧
      ((b = v ∧ journeyArrival G.latency J = t + G.latency) ∨
        ∃ J₂, IsJourney G v b J₂ ∧ t + G.latency ≤ journeyDeparture J₂ ∧
          journeyArrival G.latency J₂ = journeyArrival G.latency J) := by
  induction hJ with
  | @single x y s hs =>
    rw [G.hasContact_addContact_iff ht₁ ht₂] at hs
    rcases hs with hG | heq
    · exact Or.inl (IsJourney.single hG)
    · injection heq with hx hy hs'
      exact Or.inr ⟨Or.inl ⟨hx, hs'⟩, Or.inl ⟨hy, by simp [hs']⟩⟩
  | @cons x w y s J' hs hJ' hstep ih =>
    rw [G.hasContact_addContact_iff ht₁ ht₂] at hs
    rcases hs with hG | heq
    · rcases ih with hJ'G | ⟨hpre, hsuf⟩
      · exact Or.inl (IsJourney.cons hG hJ'G hstep)
      · right
        constructor
        · rcases hpre with ⟨h1, hdep⟩ | ⟨J₁, hJ₁, hdep, harr⟩
          · subst h1
            refine Or.inr ⟨[⟨x, w, s⟩], IsJourney.single hG, rfl, ?_⟩
            simpa [hdep] using hstep
          · refine Or.inr ⟨⟨x, w, s⟩ :: J₁, IsJourney.cons hG hJ₁ (hdep ▸ hstep), rfl, ?_⟩
            rwa [journeyArrival_cons_of_ne_nil G.latency _ hJ₁.ne_nil]
        · rcases hsuf with ⟨h2, harr⟩ | ⟨J₂, hJ₂, hdep₂, harr₂⟩
          · refine Or.inl ⟨h2, ?_⟩
            simpa [journeyArrival_cons_of_ne_nil G.latency _ hJ'.ne_nil] using harr
          · refine Or.inr ⟨J₂, hJ₂, hdep₂, ?_⟩
            simpa [journeyArrival_cons_of_ne_nil G.latency _ hJ'.ne_nil] using harr₂
    · injection heq with hx hw hs'
      have hJ'G : IsJourney G w y J' := by
        rcases ih with h | ⟨hpre, _⟩
        · exact h
        · exfalso
          have hdep : s + G.latency ≤ journeyDeparture J' := hstep
          rcases hpre with ⟨_, hdep_eq⟩ | ⟨J₁, hJ₁, hdep_eq, harr⟩
          · omega
          · have h1 := hJ₁.departure_add_latency_le_arrival
            omega
      right
      refine ⟨Or.inl ⟨hx, hs'⟩, Or.inr ⟨J', hw ▸ hJ'G, hs' ▸ hstep, ?_⟩⟩
      rw [journeyArrival_cons_of_ne_nil G.latency _ hJ'G.ne_nil]

end IsJourney

/-- Reachability within time interval `[t₁, t₂]` (Definition 2, `def:reachability`,
`main.tex:247-250`): vertex `u` can reach vertex `v` in `[t₁, t₂]` iff there exists a
journey from `u` to `v` in `G` departing at `≥ t₁` and arriving at `≤ t₂`. -/
@[expose] def CanReach (G : TemporalGraph V) (u v : V) (t₁ t₂ : ℕ) : Prop :=
  ∃ J, IsJourney G u v J ∧ t₁ ≤ journeyDeparture J ∧ journeyArrival G.latency J ≤ t₂

/-- Temporal connectivity within `[t₁, t₂]` (`is_connected`, `main.tex:119, 513`):
every ordered pair of vertices `(u, v)` can reach each other within `[t₁, t₂]`. -/
@[expose] def IsTemporallyConnected (G : TemporalGraph V) (t₁ t₂ : ℕ) : Prop :=
  ∀ u v : V, CanReach G u v t₁ t₂

/-- Characterization of `IsTemporallyConnected` in terms of pairwise `CanReach`. -/
theorem isTemporallyConnected_iff {G : TemporalGraph V} {t₁ t₂ : ℕ} :
    IsTemporallyConnected G t₁ t₂ ↔ ∀ u v : V, CanReach G u v t₁ t₂ :=
  Iff.rfl

/-- No reachability holds in the empty temporal graph. -/
@[simp]
theorem not_canReach_empty (τ δ : ℕ) (u v : V) (t₁ t₂ : ℕ) :
    ¬ CanReach (TemporalGraph.empty (V := V) τ δ) u v t₁ t₂ := by
  rintro ⟨J, hJ, _⟩
  cases hJ with
  | single h => exact TemporalGraph.not_hasContact_empty τ δ _ h
  | cons h _ _ => exact TemporalGraph.not_hasContact_empty τ δ _ h

/-- Reachability is antitone in the departure lower bound `t₁` and monotone in the arrival
upper bound `t₂`. -/
theorem CanReach.mono_interval {G : TemporalGraph V} {u v : V} {t₁ t₁' t₂ t₂' : ℕ}
    (h : CanReach G u v t₁ t₂) (h₁ : t₁' ≤ t₁) (h₂ : t₂ ≤ t₂') :
    CanReach G u v t₁' t₂' := by
  rcases h with ⟨J, hJ, hd, ha⟩
  exact ⟨J, hJ, le_trans h₁ hd, le_trans ha h₂⟩

/-- Adding a contact is monotone on reachability. -/
theorem CanReach.mono_addContact [DecidableEq V] {G : TemporalGraph V} {u v a b : V}
    {t t₁ t₂ : ℕ} (h : CanReach G a b t₁ t₂) :
    CanReach (G.addContact u v t) a b t₁ t₂ := by
  rcases h with ⟨J, hJ, hd, ha⟩
  exact ⟨J, hJ.mono_addContact, hd, ha⟩

/-- Exact reachability update characterization for inserting a single contact `(u, v, t)`
into `G` when `1 ≤ G.latency` and `1 ≤ t ≤ G.lifetime`: `a` can reach `b` in `[t₁, t₂]`
after adding `(u, v, t)` iff either it already could in `G`, or `a` reaches `u` by `t`
(or `a = u` with `t₁ ≤ t`) and `v` reaches `b` from `t + δ` (or `b = v` with `t + δ ≤ t₂`). -/
theorem canReach_addContact_iff [DecidableEq V] (G : TemporalGraph V) {u v a b : V}
    {t t₁ t₂ : ℕ} (hδ : 1 ≤ G.latency) (ht₁ : 1 ≤ t) (ht₂ : t ≤ G.lifetime) :
    CanReach (G.addContact u v t) a b t₁ t₂ ↔
      CanReach G a b t₁ t₂ ∨
        ((a = u ∧ t₁ ≤ t) ∨ CanReach G a u t₁ t) ∧
        ((b = v ∧ t + G.latency ≤ t₂) ∨ CanReach G v b (t + G.latency) t₂) := by
  constructor
  · rintro ⟨J, hJ, hd, ha⟩
    rcases hJ.split_addContact hδ ht₁ ht₂ with hG | ⟨hpre, hsuf⟩
    · exact Or.inl ⟨J, hG, hd, ha⟩
    · right
      constructor
      · rcases hpre with ⟨rfl, hdep⟩ | ⟨J₁, hJ₁, hdep, harr⟩
        · exact Or.inl ⟨rfl, hdep ▸ hd⟩
        · exact Or.inr ⟨J₁, hJ₁, hdep.symm ▸ hd, harr⟩
      · rcases hsuf with ⟨rfl, harr⟩ | ⟨J₂, hJ₂, hdep₂, harr₂⟩
        · exact Or.inl ⟨rfl, harr ▸ ha⟩
        · exact Or.inr ⟨J₂, hJ₂, hdep₂, harr₂.symm ▸ ha⟩
  · rintro (hG | ⟨hpre, hsuf⟩)
    · exact hG.mono_addContact
    · have htriv : IsJourney (G.addContact u v t) u v [⟨u, v, t⟩] :=
        IsJourney.single ((G.hasContact_addContact_iff ht₁ ht₂ _).mpr (Or.inr rfl))
      rcases hpre with ⟨ha, hle₁⟩ | ⟨J₁, hJ₁, hd₁, ha₁⟩
      · rcases hsuf with ⟨hb, hle₂⟩ | ⟨J₂, hJ₂, hd₂, ha₂⟩
        · exact ⟨[⟨u, v, t⟩], ha.symm ▸ hb.symm ▸ htriv, hle₁, hle₂⟩
        · refine ⟨⟨u, v, t⟩ :: J₂,
            ha.symm ▸ IsJourney.cons ((G.hasContact_addContact_iff ht₁ ht₂ _).mpr (Or.inr rfl))
              hJ₂.mono_addContact hd₂, hle₁, ?_⟩
          rwa [journeyArrival_cons_of_ne_nil _ _ hJ₂.ne_nil]
      · rcases hsuf with ⟨hb, hle₂⟩ | ⟨J₂, hJ₂, hd₂, ha₂⟩
        · refine ⟨J₁ ++ [⟨u, v, t⟩], hb.symm ▸ hJ₁.mono_addContact.append htriv ha₁, ?_, ?_⟩
          · rwa [journeyDeparture_append_of_ne_nil hJ₁.ne_nil]
          · simpa [journeyArrival_append_of_ne_nil _ _ (List.cons_ne_nil _ _)] using hle₂
        · have hmid : IsJourney (G.addContact u v t) u b (⟨u, v, t⟩ :: J₂) :=
            IsJourney.cons ((G.hasContact_addContact_iff ht₁ ht₂ _).mpr (Or.inr rfl))
              hJ₂.mono_addContact hd₂
          refine ⟨J₁ ++ (⟨u, v, t⟩ :: J₂), hJ₁.mono_addContact.append hmid ha₁, ?_, ?_⟩
          · rwa [journeyDeparture_append_of_ne_nil hJ₁.ne_nil]
          · rw [journeyArrival_append_of_ne_nil _ _ (List.cons_ne_nil _ _),
              journeyArrival_cons_of_ne_nil _ _ hJ₂.ne_nil]
            exact ha₂

/-! ### R-Tuples, Left/Right Expansions, Inclusion, Redundancy, and Lemma 1 -/

/-- A reachability tuple (R-tuple) $r = (u, v, t^-, t^+)$ (Definition 3, `main.tex:258-260`). -/
@[ext]
structure RTuple (V : Type*) where
  /-- Source vertex $u$. -/
  src : V
  /-- Destination vertex $v$. -/
  dst : V
  /-- Departure timestamp $t^-$. -/
  dep : ℕ
  /-- Arrival timestamp $t^+$. -/
  arr : ℕ
  deriving DecidableEq, Repr

/-- An R-tuple `(u, v, t⁻, t⁺)` is realized in `G` if there is a journey from `u` to `v`
departing at `t⁻` and arriving at `t⁺` (Definition 3, `main.tex:258-260`). -/
@[expose] def ValidRTuple (G : TemporalGraph V) (r : RTuple V) : Prop :=
  ∃ J, IsJourney G r.src r.dst J ∧ journeyDeparture J = r.dep ∧
    journeyArrival G.latency J = r.arr

/-- The set of all realized R-tuples of temporal graph `G`. -/
@[expose] def validRTuples (G : TemporalGraph V) : Set (RTuple V) :=
  { r | ValidRTuple G r }

/-- Left expansion of an R-tuple $r = (u, v, t^-, t^+)$ (Definition 4, `main.tex:290-293`):
all tuples $(u, v, t, t^+)$ with $1 \le t \le t^-$. -/
@[expose] def leftExpansion (r : RTuple V) : Set (RTuple V) :=
  { r' | r'.src = r.src ∧ r'.dst = r.dst ∧ 1 ≤ r'.dep ∧ r'.dep ≤ r.dep ∧ r'.arr = r.arr }

/-- Right expansion of an R-tuple $r = (u, v, t^-, t^+)$ with respect to lifetime `τ` and
latency `δ` (Definition 4, `main.tex:290-293`): all tuples $(u, v, t^-, t)$ with
$t^+ \le t \le \tau + \delta$. -/
@[expose] def rightExpansion (τ δ : ℕ) (r : RTuple V) : Set (RTuple V) :=
  { r' | r'.src = r.src ∧ r'.dst = r.dst ∧ r'.dep = r.dep ∧ r.arr ≤ r'.arr ∧ r'.arr ≤ τ + δ }

/-- Left-expanded set $\mathcal{R}_{\mathrm{left}}$ of a set of R-tuples `R`
(Section 3.1, `main.tex:299`). -/
@[expose] def leftExpandedSet (R : Set (RTuple V)) : Set (RTuple V) :=
  ⋃ r ∈ R, leftExpansion r

/-- Right-expanded set $\mathcal{R}_{\mathrm{right}}$ of a set of R-tuples `R`
(Section 3.1, `main.tex:299`). -/
@[expose] def rightExpandedSet (τ δ : ℕ) (R : Set (RTuple V)) : Set (RTuple V) :=
  ⋃ r ∈ R, rightExpansion τ δ r

/-- Membership characterization for `leftExpandedSet`. -/
theorem mem_leftExpandedSet_iff {R : Set (RTuple V)} {r : RTuple V} :
    r ∈ leftExpandedSet R ↔ ∃ r' ∈ R, r ∈ leftExpansion r' := by
  simp [leftExpandedSet]

/-- Membership characterization for `rightExpandedSet`. -/
theorem mem_rightExpandedSet_iff {τ δ : ℕ} {R : Set (RTuple V)} {r : RTuple V} :
    r ∈ rightExpandedSet τ δ R ↔ ∃ r' ∈ R, r ∈ rightExpansion τ δ r' := by
  simp [rightExpandedSet]

/-- Left inclusion $r_1 \subseteq_{\mathrm{left}} r_2$ (Definition 5, `main.tex:302-305`):
same source, destination, and departure timestamp, with $t_1^+ \le t_2^+$. -/
@[expose] def LeftIncluded (r₁ r₂ : RTuple V) : Prop :=
  r₁.src = r₂.src ∧ r₁.dst = r₂.dst ∧ r₁.dep = r₂.dep ∧ r₁.arr ≤ r₂.arr

/-- Right inclusion $r_1 \subseteq_{\mathrm{right}} r_2$ (Definition 5, `main.tex:302-305`):
same source, destination, and arrival timestamp, with $t_1^- \ge t_2^-$. -/
@[expose] def RightIncluded (r₁ r₂ : RTuple V) : Prop :=
  r₁.src = r₂.src ∧ r₁.dst = r₂.dst ∧ r₂.dep ≤ r₁.dep ∧ r₁.arr = r₂.arr

/-- Left-redundancy in a set `R` (Definition 6, `def:redundancy`, `main.tex:313-317`):
`r ∈ R` is left-redundant if there is a distinct `r' ∈ R` with $r' \subseteq_{\mathrm{left}} r$. -/
@[expose] def IsLeftRedundant (R : Set (RTuple V)) (r : RTuple V) : Prop :=
  r ∈ R ∧ ∃ r' ∈ R, r' ≠ r ∧ LeftIncluded r' r

/-- Right-redundancy in a set `R` (Definition 6, `def:redundancy`, `main.tex:313-317`):
`r ∈ R` is right-redundant if there is a distinct `r' ∈ R` with
$r' \subseteq_{\mathrm{right}} r$. -/
@[expose] def IsRightRedundant (R : Set (RTuple V)) (r : RTuple V) : Prop :=
  r ∈ R ∧ ∃ r' ∈ R, r' ≠ r ∧ RightIncluded r' r

/-- A set `R` is left non-redundant ($\mathcal{R}^*_{\mathrm{left}}$) if no element of `R` is
left-redundant in `R` (Definition 6, `def:redundancy`). -/
@[expose] def IsLeftNonRedundant (R : Set (RTuple V)) : Prop :=
  ∀ r ∈ R, ¬ IsLeftRedundant R r

/-- A set `R` is right non-redundant ($\mathcal{R}^*_{\mathrm{right}}$) if no element of `R` is
right-redundant in `R` (Definition 6, `def:redundancy`). -/
@[expose] def IsRightNonRedundant (R : Set (RTuple V)) : Prop :=
  ∀ r ∈ R, ¬ IsRightRedundant R r

/-- Every tuple in the left expansion of valid R-tuples validly witnesses reachability
(Section 3.1, `main.tex:295`). -/
theorem canReach_of_mem_leftExpandedSet {G : TemporalGraph V} {r : RTuple V}
    (hr : r ∈ leftExpandedSet (validRTuples G)) :
    CanReach G r.src r.dst r.dep r.arr := by
  simp only [leftExpandedSet, Set.mem_iUnion, exists_prop] at hr
  rcases hr with ⟨r₀, ⟨J, hJ, hdep, harr⟩, hsrc, hdst, _, hle, harr'⟩
  exact ⟨J, hsrc.symm ▸ hdst.symm ▸ hJ, hdep ▸ hle, harr' ▸ harr.le⟩

/-- Every tuple in the right expansion of valid R-tuples validly witnesses reachability
(Section 3.1, `main.tex:296`). -/
theorem canReach_of_mem_rightExpandedSet {G : TemporalGraph V} {r : RTuple V}
    (hr : r ∈ rightExpandedSet G.lifetime G.latency (validRTuples G)) :
    CanReach G r.src r.dst r.dep r.arr := by
  simp only [rightExpandedSet, Set.mem_iUnion, exists_prop] at hr
  rcases hr with ⟨r₀, ⟨J, hJ, hdep, harr⟩, hsrc, hdst, hdep', hle, _⟩
  exact ⟨J, hsrc.symm ▸ hdst.symm ▸ hJ, hdep' ▸ hdep.ge, harr ▸ hle⟩

/-- Every tuple in `leftExpandedSet (validRTuples G)` has departure in `[1, G.lifetime]`. -/
theorem dep_bounds_of_mem_leftExpandedSet {G : TemporalGraph V} {r : RTuple V}
    (hr : r ∈ leftExpandedSet (validRTuples G)) :
    1 ≤ r.dep ∧ r.dep ≤ G.lifetime := by
  simp only [leftExpandedSet, Set.mem_iUnion, exists_prop] at hr
  rcases hr with ⟨r₀, ⟨J, hJ, hdep, _⟩, _, _, h1, hle, _⟩
  exact ⟨h1, le_trans hle (hdep ▸ hJ.departure_le_lifetime)⟩

/-- Every tuple in `rightExpandedSet G.lifetime G.latency (validRTuples G)` has arrival
timestamp in `[1 + G.latency, G.lifetime + G.latency]`. -/
theorem arr_bounds_of_mem_rightExpandedSet {G : TemporalGraph V} {r : RTuple V}
    (hr : r ∈ rightExpandedSet G.lifetime G.latency (validRTuples G)) :
    1 + G.latency ≤ r.arr ∧ r.arr ≤ G.lifetime + G.latency := by
  simp only [rightExpandedSet, Set.mem_iUnion, exists_prop] at hr
  rcases hr with ⟨r₀, ⟨J, hJ, _, harr⟩, _, _, _, hle, htop⟩
  exact ⟨le_trans hJ.one_add_latency_le_arrival (harr ▸ hle), htop⟩

/-- Two elements of a left non-redundant set with the same source, destination, and departure
timestamp must be equal. -/
theorem eq_of_isLeftNonRedundant {R : Set (RTuple V)} (hR : IsLeftNonRedundant R)
    {r₁ r₂ : RTuple V} (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hsrc : r₁.src = r₂.src) (hdst : r₁.dst = r₂.dst) (hdep : r₁.dep = r₂.dep) :
    r₁ = r₂ := by
  by_contra hne
  rcases le_total r₁.arr r₂.arr with hle | hle
  · exact hR r₂ h₂ ⟨h₂, r₁, h₁, hne, hsrc, hdst, hdep, hle⟩
  · exact hR r₁ h₁ ⟨h₁, r₂, h₂, Ne.symm hne, hsrc.symm, hdst.symm, hdep.symm, hle⟩

/-- Two elements of a right non-redundant set with the same source, destination, and arrival
timestamp must be equal. -/
theorem eq_of_isRightNonRedundant {R : Set (RTuple V)} (hR : IsRightNonRedundant R)
    {r₁ r₂ : RTuple V} (h₁ : r₁ ∈ R) (h₂ : r₂ ∈ R)
    (hsrc : r₁.src = r₂.src) (hdst : r₁.dst = r₂.dst) (harr : r₁.arr = r₂.arr) :
    r₁ = r₂ := by
  by_contra hne
  rcases le_total r₂.dep r₁.dep with hle | hle
  · exact hR r₂ h₂ ⟨h₂, r₁, h₁, hne, hsrc, hdst, hle, harr⟩
  · exact hR r₁ h₁ ⟨h₁, r₂, h₂, Ne.symm hne, hsrc.symm, hdst.symm, hle, harr.symm⟩

/-- Upper bound of Lemma 1 (`lemma:number`, `main.tex:319-330`) for left non-redundant sets:
any finite left non-redundant set of R-tuples with departure times in `[1, τ]` has cardinality
at most `|V|² · τ`. -/
theorem card_le_of_isLeftNonRedundant [Fintype V] {τ : ℕ} (R : Finset (RTuple V))
    (hNR : IsLeftNonRedundant (R : Set (RTuple V)))
    (hdep : ∀ r ∈ R, 1 ≤ r.dep ∧ r.dep ≤ τ) :
    R.card ≤ Fintype.card V ^ 2 * τ := by
  classical
  have hinj : Set.InjOn (fun r : RTuple V ↦ (r.src, r.dst, r.dep)) (R : Set (RTuple V)) := by
    intro r₁ h₁ r₂ h₂ heq
    simp only [Prod.mk.injEq] at heq
    exact eq_of_isLeftNonRedundant hNR h₁ h₂ heq.1 heq.2.1 heq.2.2
  have hsub :
      R.image (fun r ↦ (r.src, r.dst, r.dep)) ⊆
        (Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V) ×ˢ Finset.Icc 1 τ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact hdep r hr
  calc
    R.card = (R.image (fun r ↦ (r.src, r.dst, r.dep))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V) ×ˢ Finset.Icc 1 τ)).card :=
      Finset.card_le_card hsub
    _ = Fintype.card V ^ 2 * τ := by
      simp [Finset.card_product, Nat.card_Icc, sq, mul_assoc]

/-- Upper bound of Lemma 1 (`lemma:number`, `main.tex:319-330`) for right non-redundant sets:
any finite right non-redundant set of R-tuples with arrival times in `[1 + δ, τ + δ]` has
cardinality at most `|V|² · τ`. -/
theorem card_le_of_isRightNonRedundant [Fintype V] {τ δ : ℕ} (R : Finset (RTuple V))
    (hNR : IsRightNonRedundant (R : Set (RTuple V)))
    (harr : ∀ r ∈ R, 1 + δ ≤ r.arr ∧ r.arr ≤ τ + δ) :
    R.card ≤ Fintype.card V ^ 2 * τ := by
  classical
  have hinj : Set.InjOn (fun r : RTuple V ↦ (r.src, r.dst, r.arr)) (R : Set (RTuple V)) := by
    intro r₁ h₁ r₂ h₂ heq
    simp only [Prod.mk.injEq] at heq
    exact eq_of_isRightNonRedundant hNR h₁ h₂ heq.1 heq.2.1 heq.2.2
  have hsub :
      R.image (fun r ↦ (r.src, r.dst, r.arr)) ⊆
        (Finset.univ : Finset V) ×ˢ ((Finset.univ : Finset V) ×ˢ Finset.Icc (1 + δ) (τ + δ)) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc]
    exact harr r hr
  calc
    R.card = (R.image (fun r ↦ (r.src, r.dst, r.arr))).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset V) ×ˢ
          ((Finset.univ : Finset V) ×ˢ Finset.Icc (1 + δ) (τ + δ))).card :=
      Finset.card_le_card hsub
    _ = Fintype.card V ^ 2 * τ := by
      simp only [Finset.card_product, Finset.card_univ, Nat.card_Icc]
      have hsub_eq : τ + δ + 1 - (1 + δ) = τ := by omega
      rw [hsub_eq]
      ring

/-- Upper bound of Lemma 1 (`lemma:number`) specialized to left-expanded valid R-tuples
of any finite temporal graph `G`. -/
theorem card_leftNonRedundant_valid_le [Fintype V] (G : TemporalGraph V)
    (R : Finset (RTuple V)) (hsub : (R : Set (RTuple V)) ⊆ leftExpandedSet (validRTuples G))
    (hNR : IsLeftNonRedundant (R : Set (RTuple V))) :
    R.card ≤ Fintype.card V ^ 2 * G.lifetime :=
  card_le_of_isLeftNonRedundant R hNR fun _ hr ↦
    dep_bounds_of_mem_leftExpandedSet (G := G) (hsub hr)

/-- Upper bound of Lemma 1 (`lemma:number`) specialized to right-expanded valid R-tuples
of any finite temporal graph `G`. -/
theorem card_rightNonRedundant_valid_le [Fintype V] (G : TemporalGraph V)
    (R : Finset (RTuple V))
    (hsub : (R : Set (RTuple V)) ⊆ rightExpandedSet G.lifetime G.latency (validRTuples G))
    (hNR : IsRightNonRedundant (R : Set (RTuple V))) :
    R.card ≤ Fintype.card V ^ 2 * G.lifetime :=
  card_le_of_isRightNonRedundant R hNR fun _ hr ↦
    arr_bounds_of_mem_rightExpandedSet (G := G) (hsub hr)

/-- Tightness construction for Lemma 1 (`lemma:number`): on the complete temporal graph
on `Fin n` with lifetime `τ` and latency `δ`, the set of trivial R-tuples
`{(u, v, t, t + δ) | u, v ∈ Fin n, t ∈ [1, τ]}` is simultaneously left non-redundant,
right non-redundant, contained in both expanded valid sets, and has exact size `n² · τ`. -/
theorem exists_nonRedundant_card_eq (n τ δ : ℕ) :
    ∃ (G : TemporalGraph (Fin n)) (R : Finset (RTuple (Fin n))),
      G.lifetime = τ ∧ G.latency = δ ∧
      (R : Set (RTuple (Fin n))) ⊆ leftExpandedSet (validRTuples G) ∧
      (R : Set (RTuple (Fin n))) ⊆ rightExpandedSet τ δ (validRTuples G) ∧
      IsLeftNonRedundant (R : Set (RTuple (Fin n))) ∧
      IsRightNonRedundant (R : Set (RTuple (Fin n))) ∧
      R.card = n ^ 2 * τ := by
  let G : TemporalGraph (Fin n) := TemporalGraph.complete τ δ
  let S : Finset (Fin n × Fin n × ℕ) :=
    (Finset.univ : Finset (Fin n)) ×ˢ ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Icc 1 τ)
  let f : Fin n × Fin n × ℕ → RTuple (Fin n) := fun x ↦ ⟨x.1, x.2.1, x.2.2, x.2.2 + δ⟩
  let R : Finset (RTuple (Fin n)) := S.image f
  have hf_inj : Function.Injective f := by
    intro ⟨u₁, v₁, t₁⟩ ⟨u₂, v₂, t₂⟩ h
    simp only [f, RTuple.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2.1)
  have hmemR : ∀ r ∈ R, 1 ≤ r.dep ∧ r.dep ≤ τ ∧ r.arr = r.dep + δ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨u, v, t⟩, hS, rfl⟩
    simp only [S, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc] at hS
    exact ⟨hS.1, hS.2, rfl⟩
  have hvalid : ∀ r ∈ R, ValidRTuple G r := by
    intro r hr
    obtain ⟨h1, h2, harr⟩ := hmemR r hr
    refine ⟨[⟨r.src, r.dst, r.dep⟩], IsJourney.single ?_, rfl, ?_⟩
    · exact (TemporalGraph.hasContact_complete_iff τ δ _).mpr ⟨h1, h2⟩
    · simp [G, TemporalGraph.complete, harr]
  refine ⟨G, R, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [leftExpandedSet, Set.mem_iUnion, exists_prop]
    exact ⟨r, hvalid r hr, rfl, rfl, (hmemR r hr).1, le_rfl, rfl⟩
  · intro r hr
    simp only [rightExpandedSet, Set.mem_iUnion, exists_prop]
    obtain ⟨_, h2, harr⟩ := hmemR r hr
    exact ⟨r, hvalid r hr, rfl, rfl, rfl, le_rfl, by omega⟩
  · intro r hr ⟨_, r', hr', hne, hsrc, hdst, hdep, _⟩
    have h1 := (hmemR r hr).2.2
    have h2 := (hmemR r' hr').2.2
    exact hne (RTuple.ext hsrc hdst hdep (by omega))
  · intro r hr ⟨_, r', hr', hne, hsrc, hdst, _, harr⟩
    have h1 := (hmemR r hr).2.2
    have h2 := (hmemR r' hr').2.2
    exact hne (RTuple.ext hsrc hdst (by omega) harr)
  · rw [Finset.card_image_of_injective S hf_inj]
    simp only [S, Finset.card_product, Finset.card_univ, Fintype.card_fin, Nat.card_Icc]
    have hsub : τ + 1 - 1 = τ := by omega
    rw [hsub]
    ring

/-- Loopless tightness construction for Lemma 1 (`lemma:number`): even restricting to
loopless graphs (`u ≠ v` for every edge), there is a temporal graph on `Fin n` with
left and right non-redundant expanded R-tuple sets of exact size `n · (n - 1) · τ`. -/
theorem exists_simple_nonRedundant_card_eq (n τ δ : ℕ) :
    ∃ (G : TemporalGraph (Fin n)) (R : Finset (RTuple (Fin n))),
      G.lifetime = τ ∧ G.latency = δ ∧ (∀ e ∈ G.edges, e.1 ≠ e.2) ∧
      (R : Set (RTuple (Fin n))) ⊆ leftExpandedSet (validRTuples G) ∧
      (R : Set (RTuple (Fin n))) ⊆ rightExpandedSet τ δ (validRTuples G) ∧
      IsLeftNonRedundant (R : Set (RTuple (Fin n))) ∧
      IsRightNonRedundant (R : Set (RTuple (Fin n))) ∧
      R.card = n * (n - 1) * τ := by
  let G : TemporalGraph (Fin n) := TemporalGraph.completeSimple τ δ
  let pairs : Finset (Fin n × Fin n) := Finset.offDiag (Finset.univ : Finset (Fin n))
  let S : Finset ((Fin n × Fin n) × ℕ) := pairs ×ˢ Finset.Icc 1 τ
  let f : (Fin n × Fin n) × ℕ → RTuple (Fin n) := fun x ↦ ⟨x.1.1, x.1.2, x.2, x.2 + δ⟩
  let R : Finset (RTuple (Fin n)) := S.image f
  have hf_inj : Function.Injective f := by
    intro ⟨⟨u₁, v₁⟩, t₁⟩ ⟨⟨u₂, v₂⟩, t₂⟩ h
    simp only [f, RTuple.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1 h.2.1) h.2.2.1
  have hmemR : ∀ r ∈ R, r.src ≠ r.dst ∧ 1 ≤ r.dep ∧ r.dep ≤ τ ∧ r.arr = r.dep + δ := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨⟨u, v⟩, t⟩, hS, rfl⟩
    simp only [S, pairs, Finset.mem_product, Finset.mem_offDiag, Finset.mem_univ, true_and,
      Finset.mem_Icc] at hS
    exact ⟨hS.1, hS.2.1, hS.2.2, rfl⟩
  have hvalid : ∀ r ∈ R, ValidRTuple G r := by
    intro r hr
    obtain ⟨hne, h1, h2, harr⟩ := hmemR r hr
    refine ⟨[⟨r.src, r.dst, r.dep⟩], IsJourney.single ?_, rfl, ?_⟩
    · exact (TemporalGraph.hasContact_completeSimple_iff τ δ _).mpr ⟨hne, h1, h2⟩
    · simp [G, TemporalGraph.completeSimple, harr]
  refine ⟨G, R, rfl, rfl, fun _ h ↦ h, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [leftExpandedSet, Set.mem_iUnion, exists_prop]
    exact ⟨r, hvalid r hr, rfl, rfl, (hmemR r hr).2.1, le_rfl, rfl⟩
  · intro r hr
    simp only [rightExpandedSet, Set.mem_iUnion, exists_prop]
    obtain ⟨_, _, h2, harr⟩ := hmemR r hr
    exact ⟨r, hvalid r hr, rfl, rfl, rfl, le_rfl, by omega⟩
  · intro r hr ⟨_, r', hr', hne, hsrc, hdst, hdep, _⟩
    have h1 := (hmemR r hr).2.2.2
    have h2 := (hmemR r' hr').2.2.2
    exact hne (RTuple.ext hsrc hdst hdep (by omega))
  · intro r hr ⟨_, r', hr', hne, hsrc, hdst, _, harr⟩
    have h1 := (hmemR r hr).2.2.2
    have h2 := (hmemR r' hr').2.2.2
    exact hne (RTuple.ext hsrc hdst (by omega) harr)
  · rw [Finset.card_image_of_injective S hf_inj]
    simp only [S, pairs, Finset.card_product, Finset.offDiag_card, Finset.card_univ,
      Fintype.card_fin, Nat.card_Icc]
    have hsub : τ + 1 - 1 = τ := by omega
    rw [hsub]
    have hmul : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ m => simp [Nat.mul_succ, Nat.succ_mul]
    rw [hmul]

/-- Maximum cardinality of a left non-redundant subset of `leftExpandedSet (validRTuples G)`
over all temporal graphs `G` on `Fin n` with lifetime `τ` and latency `δ`. -/
noncomputable def maxLeftNonRedundantCard (n τ δ : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (G : TemporalGraph (Fin n)) (R : Finset (RTuple (Fin n))),
    G.lifetime = τ ∧ G.latency = δ ∧
    (R : Set (RTuple (Fin n))) ⊆ leftExpandedSet (validRTuples G) ∧
    IsLeftNonRedundant (R : Set (RTuple (Fin n))) ∧ R.card = k }

/-- Maximum cardinality of a right non-redundant subset of
`rightExpandedSet τ δ (validRTuples G)` over all temporal graphs `G` on `Fin n` with
lifetime `τ` and latency `δ`. -/
noncomputable def maxRightNonRedundantCard (n τ δ : ℕ) : ℕ :=
  sSup { k : ℕ | ∃ (G : TemporalGraph (Fin n)) (R : Finset (RTuple (Fin n))),
    G.lifetime = τ ∧ G.latency = δ ∧
    (R : Set (RTuple (Fin n))) ⊆ rightExpandedSet τ δ (validRTuples G) ∧
    IsRightNonRedundant (R : Set (RTuple (Fin n))) ∧ R.card = k }

/-- Exact maximum cardinality of a left non-redundant expanded R-tuple set (Lemma 1,
`lemma:number`, `main.tex:319-330`): equals `n² · τ`. -/
theorem maxLeftNonRedundantCard_eq (n τ δ : ℕ) :
    maxLeftNonRedundantCard n τ δ = n ^ 2 * τ := by
  apply le_antisymm
  · apply csSup_le
    · rcases exists_nonRedundant_card_eq n τ δ with ⟨G, R, hτ, hδ, hL, _, hLNR, _, hcard⟩
      exact ⟨n ^ 2 * τ, G, R, hτ, hδ, hL, hLNR, hcard⟩
    · rintro k ⟨G, R, hτ, _, hL, hLNR, rfl⟩
      have hle := card_leftNonRedundant_valid_le G R hL hLNR
      simpa [hτ] using hle
  · apply le_csSup
    · refine ⟨n ^ 2 * τ, ?_⟩
      rintro k ⟨G, R, hτ, _, hL, hLNR, rfl⟩
      have hle := card_leftNonRedundant_valid_le G R hL hLNR
      simpa [hτ] using hle
    · rcases exists_nonRedundant_card_eq n τ δ with ⟨G, R, hτ, hδ, hL, _, hLNR, _, hcard⟩
      exact ⟨G, R, hτ, hδ, hL, hLNR, hcard⟩

/-- Exact maximum cardinality of a right non-redundant expanded R-tuple set (Lemma 1,
`lemma:number`, `main.tex:319-330`): equals `n² · τ`. -/
theorem maxRightNonRedundantCard_eq (n τ δ : ℕ) :
    maxRightNonRedundantCard n τ δ = n ^ 2 * τ := by
  apply le_antisymm
  · apply csSup_le
    · rcases exists_nonRedundant_card_eq n τ δ with ⟨G, R, hτ, hδ, _, hR, _, hRNR, hcard⟩
      exact ⟨n ^ 2 * τ, G, R, hτ, hδ, hR, hRNR, hcard⟩
    · rintro k ⟨G, R, hτ, hδ, hR, hRNR, rfl⟩
      have hle := card_rightNonRedundant_valid_le G R (hτ ▸ hδ ▸ hR) hRNR
      simpa [hτ] using hle
  · apply le_csSup
    · refine ⟨n ^ 2 * τ, ?_⟩
      rintro k ⟨G, R, hτ, hδ, hR, hRNR, rfl⟩
      have hle := card_rightNonRedundant_valid_le G R (hτ ▸ hδ ▸ hR) hRNR
      simpa [hτ] using hle
    · rcases exists_nonRedundant_card_eq n τ δ with ⟨G, R, hτ, hδ, _, hR, _, hRNR, hcard⟩
      exact ⟨G, R, hτ, hδ, hR, hRNR, hcard⟩

/-- Lemma 1 (`lemma:number`, `main.tex:319-330`) in asymptotic $\Theta(n^2 \tau)$ form for
left non-redundant sets of expanded R-tuples. -/
theorem maxLeftNonRedundantCard_isTheta (δ : ℕ) :
    (fun p : ℕ × ℕ ↦ (maxLeftNonRedundantCard p.1 p.2 δ : ℝ)) =Θ[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
  have heq : (fun p : ℕ × ℕ ↦ (maxLeftNonRedundantCard p.1 p.2 δ : ℝ)) =
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
    funext ⟨n, τ⟩
    rw [maxLeftNonRedundantCard_eq]
    push_cast
    ring
  rw [heq]
  exact ⟨isBigO_refl _ _, isBigO_refl _ _⟩

/-- Lemma 1 (`lemma:number`, `main.tex:319-330`) in asymptotic $\Theta(n^2 \tau)$ form for
right non-redundant sets of expanded R-tuples. -/
theorem maxRightNonRedundantCard_isTheta (δ : ℕ) :
    (fun p : ℕ × ℕ ↦ (maxRightNonRedundantCard p.1 p.2 δ : ℝ)) =Θ[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
  have heq : (fun p : ℕ × ℕ ↦ (maxRightNonRedundantCard p.1 p.2 δ : ℝ)) =
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
    funext ⟨n, τ⟩
    rw [maxRightNonRedundantCard_eq]
    push_cast
    ring
  rw [heq]
  exact ⟨isBigO_refl _ _, isBigO_refl _ _⟩

/-- Even restricting to loopless temporal graphs (`u ≠ v`), the lower-bound witness
`n · (n - 1) · τ` is $\Theta(n^2 \tau)$ along `atTop ×ˢ atTop`. -/
theorem simple_nonRedundant_card_isTheta :
    (fun p : ℕ × ℕ ↦ ((p.1 * (p.1 - 1) * p.2 : ℕ) : ℝ)) =Θ[atTop ×ˢ atTop]
      (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ)) := by
  constructor
  · refine IsBigO.of_bound 1 ?_
    filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with ⟨n, τ⟩ ⟨hn, hτ⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : (n - 1 : ℕ) ≤ n := Nat.sub_le n 1
    have h2 : n * (n - 1) * τ ≤ n ^ 2 * τ := by
      have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n h1
      simpa [sq] using Nat.mul_le_mul_right τ this
    have h3 : ((n * (n - 1) * τ : ℕ) : ℝ) ≤ ((n ^ 2 * τ : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3 ⊢
    linarith
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [(eventually_ge_atTop 2).prod_mk (eventually_ge_atTop 1)] with ⟨n, τ⟩ ⟨hn, hτ⟩
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have h1 : n ≤ 2 * (n - 1) := by omega
    have h2 : n ^ 2 * τ ≤ 2 * (n * (n - 1) * τ) := by
      have : n * n ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n h1
      have : n * n * τ ≤ n * (2 * (n - 1)) * τ := Nat.mul_le_mul_right τ this
      linarith [show n ^ 2 * τ = n * n * τ by ring,
        show n * (2 * (n - 1)) * τ = 2 * (n * (n - 1) * τ) by ring]
    have h3 : ((n ^ 2 * τ : ℕ) : ℝ) ≤ ((2 * (n * (n - 1) * τ) : ℕ) : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3 ⊢
    linarith

end TemporalGraphs

end Papers.arxiv_2306_13937
