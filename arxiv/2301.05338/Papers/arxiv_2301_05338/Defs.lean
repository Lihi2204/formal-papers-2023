module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Conte, Nicola Cotumaccio, Travis
   Gagie, Giovanni Manzini, Nicola Prezza, Marinella Sciortino, "Computing matching statistics
   on Wheeler DFAs", arXiv:2301.05338, https://arxiv.org/abs/2301.05338. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.PiLex
public import Mathlib.Order.WithBot
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# Wheeler DFAs, Incoming Infinite Strings, Forward Search, and Matching Statistics

Core definitions and foundational lemmas for *Computing matching statistics on Wheeler DFAs*
(`arXiv:2301.05338`), Sections 2–3:

- Standing deterministic, input-consistent, reachable automata (`InputConsistentDFA`) built on
  `Cslib.LTS` and `Cslib.LTS.Deterministic`, with augmented label alphabet `WithBot α` (`⊥`
  representing the sentinel `#` with `# ≺ a` for all `a ∈ α`).
- Definition 1: `IsWheelerOrder`, `IsWheeler`, `WheelerDFA`, equivalence
  with the forward Wheeler axioms of Gagie–Manzini–Sirén / Alanko et al.
  (`isWheelerOrder_iff_forward`), and uniqueness of the Wheeler order (`isWheelerOrder_unique`).
- Definition 2 (`main.tex:248-256`): the `#`-self-loop extension `extEdge` and the set
  `incomingStrings` (`I_u`) of infinite strings read backward from each state `u`.
- Lemma 3: `lemma_suffixInterval`, showing that `u < v` implies
  `γ ≤ δ` for all `γ ∈ I_u` and `δ ∈ I_v`.
- Forward search (`forwardStep`), path coherence (`forwardStep_isOrdConnected`), reachable state
  intervals `T(π)` (`reachSet`, `mem_reachSet_iff_path`, `mem_reachSet_iff_incoming`,
  `reachSet_isOrdConnected`), and the formal matching statistics specification (`IsMatchingStat`).
-/

public section

namespace Papers.arxiv_2301_05338

universe u v

/-- A deterministic automaton `𝒜 = (Q, E, s₀, F)` over alphabet `α` satisfying the standing
assumptions of Section 2 (`main.tex:126`): deterministic transitions, no incoming edge at the
initial state `start`, every state reachable from `start`, and input-consistency with sentinel
label `⊥` (`#`) at `start`. -/
structure InputConsistentDFA (α : Type u) (Q : Type v) where
  /-- Underlying labeled transition system `(Q, E)`. -/
  lts : Cslib.LTS Q α
  /-- Initial state `s₀`. -/
  start : Q
  /-- Set of accepting states `F`. -/
  accept : Set Q
  /-- Determinism: for every `u ∈ Q` and `a ∈ α`, at most one `a`-labeled edge leaves `u`. -/
  det : lts.Deterministic
  /-- The initial state has no incoming edges. -/
  no_in_start : ∀ u : Q, ∀ a : α, ¬ lts.Tr u a start
  /-- Every state is reachable from `start`. -/
  reachable : ∀ u : Q, lts.CanReach start u
  /-- Incoming edge label `λ(u) ∈ α ∪ {#}`, where `⊥` denotes `#`. -/
  label : Q → WithBot α
  /-- The initial state carries the sentinel label `# = ⊥`. -/
  label_start : label start = ⊥
  /-- Input-consistency: every edge entering `v` is labeled `λ(v)`. -/
  input_consistent : ∀ u : Q, ∀ a : α, ∀ v : Q, lts.Tr u a v → label v = (a : WithBot α)

namespace InputConsistentDFA

variable {α : Type u} {Q : Type v} (A : InputConsistentDFA α Q)

/-- Every non-initial state has at least one incoming edge in `A.lts`. -/
theorem exists_incoming_of_ne_start {u : Q} (hu : u ≠ A.start) :
    ∃ (v : Q) (a : α), A.lts.Tr v a u := by
  obtain ⟨w, hw⟩ := A.reachable u
  cases hw with
  | refl => exact (hu rfl).elim
  | @stepL _ a s2 ws _ htr hm =>
    have aux : ∀ {x y : Q} {ws : List α}, A.lts.MTr x ws y → y ≠ x →
        ∃ (v : Q) (a : α), A.lts.Tr v a y := by
      intro x y ws h
      induction h with
      | refl => intro hne; exact (hne rfl).elim
      | @stepL s1 μ s2 μs s3 h1 h2 ih =>
        intro _
        by_cases h23 : s3 = s2
        · subst h23; exact ⟨s1, μ, h1⟩
        · exact ih h23
    by_cases h2 : u = s2
    · exact ⟨A.start, a, h2 ▸ htr⟩
    · exact aux hm h2

/-- A state carries the sentinel label `⊥` (`#`) if and only if it is the initial state `s₀`. -/
theorem label_eq_bot_iff {u : Q} : A.label u = ⊥ ↔ u = A.start := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, a, htr⟩ := A.exists_incoming_of_ne_start hne
    have hlab := A.input_consistent v a u htr
    rw [h] at hlab
    exact WithBot.bot_ne_coe hlab
  · rintro rfl
    exact A.label_start

/-- Every non-initial state has an incoming label in `α`. -/
theorem exists_label_of_ne_start {u : Q} (hu : u ≠ A.start) :
    ∃ a : α, A.label u = (a : WithBot α) := by
  obtain ⟨v, a, htr⟩ := A.exists_incoming_of_ne_start hu
  exact ⟨a, A.input_consistent v a u htr⟩

/-- The label function `λ` is uniquely determined by `A.lts` and `A.start`. -/
theorem label_unique {f : Q → WithBot α} (hf0 : f A.start = ⊥)
    (hf : ∀ u a v, A.lts.Tr u a v → f v = (a : WithBot α)) : f = A.label := by
  funext u
  by_cases hu : u = A.start
  · rw [hu, hf0, A.label_start]
  · obtain ⟨v, a, htr⟩ := A.exists_incoming_of_ne_start hu
    rw [hf v a u htr, A.input_consistent v a u htr]

/-- Any two transitions entering the same state have the same label. -/
theorem label_eq_of_tr {u₁ u₂ v : Q} {a₁ a₂ : α}
    (h₁ : A.lts.Tr u₁ a₁ v) (h₂ : A.lts.Tr u₂ a₂ v) : a₁ = a₂ := by
  have e₁ := A.input_consistent u₁ a₁ v h₁
  have e₂ := A.input_consistent u₂ a₂ v h₂
  exact WithBot.coe_injective (e₁.symm.trans e₂)

/-- Determinism of transitions in `A`. -/
theorem eq_of_tr {u v₁ v₂ : Q} {a : α} (h₁ : A.lts.Tr u a v₁) (h₂ : A.lts.Tr u a v₂) :
    v₁ = v₂ :=
  let _ := A.det
  Cslib.LTS.Deterministic.eq_of_tr h₁ h₂

/-- Determinism of multi-step transitions in `A`. -/
theorem eq_of_mTr {u v₁ v₂ : Q} {w : List α} (h₁ : A.lts.MTr u w v₁) (h₂ : A.lts.MTr u w v₂) :
    v₁ = v₂ :=
  let _ := A.det
  Cslib.LTS.Deterministic.eq_of_mTr h₁ h₂

/-- Unlabeled edge relation `(u', u) ∈ E`: there exists `a ∈ α` with `u' —a→ u`. -/
def hasEdge (u' u : Q) : Prop :=
  ∃ a : α, A.lts.Tr u' a u

/-- Extended edge relation `E^#` obtained by adding a `#`-labeled self-loop `(s₀, s₀)` at the
initial state (`main.tex:246`). -/
def extEdge (u' u : Q) : Prop :=
  (u' = A.start ∧ u = A.start) ∨ A.hasEdge u' u

/-- Every genuine transition `u' —a→ u` is an extended edge in `E^#`. -/
theorem extEdge_of_tr {u' u : Q} {a : α} (h : A.lts.Tr u' a u) : A.extEdge u' u :=
  Or.inr ⟨a, h⟩

/-- Every state has at least one incoming extended edge in `E^#`. -/
theorem exists_extEdge (u : Q) : ∃ u' : Q, A.extEdge u' u := by
  by_cases hu : u = A.start
  · exact ⟨A.start, Or.inl ⟨rfl, hu⟩⟩
  · obtain ⟨v, a, htr⟩ := A.exists_incoming_of_ne_start hu
    exact ⟨v, Or.inr ⟨a, htr⟩⟩

/-- An incoming extended edge to `start` must be the `#`-self-loop `(start, start)`. -/
theorem extEdge_start_iff {u' : Q} : A.extEdge u' A.start ↔ u' = A.start := by
  constructor
  · rintro (⟨rfl, _⟩ | ⟨a, htr⟩)
    · rfl
    · exact (A.no_in_start u' a htr).elim
  · rintro rfl
    exact Or.inl ⟨rfl, rfl⟩

/-- An incoming extended edge to a non-initial state is a genuine edge of `A.lts`. -/
theorem extEdge_ne_start_iff {u' u : Q} (hu : u ≠ A.start) :
    A.extEdge u' u ↔ A.hasEdge u' u := by
  constructor
  · rintro (⟨_, h⟩ | h)
    · exact (hu h).elim
    · exact h
  · exact Or.inr

end InputConsistentDFA

/-- Definition 1 (`\label{def:wheeler}`, `main.tex:179-191`): a *Wheeler order* on a DFA `A` is a
total order `r` on `Q` with `s₀ ≤ u` for every `u ∈ Q` satisfying Axioms 1 and 2. -/
structure IsWheelerOrder {α : Type u} {Q : Type v} [LinearOrder α]
    (A : InputConsistentDFA α Q) (r : LinearOrder Q) : Prop where
  /-- The initial state `s₀` is the minimum element in the Wheeler order. -/
  start_le : ∀ u : Q, r.le A.start u
  /-- Axiom 1: if `u < v`, then `λ(u) ≤ λ(v)`. -/
  axiom1 : ∀ u v : Q, r.lt u v → A.label u ≤ A.label v
  /-- Axiom 2: if `(u', u), (v', v) ∈ E` have the same label `a` and `u < v`, then `u' < v'`. -/
  axiom2 : ∀ u' u v' v : Q, ∀ a : α,
    A.lts.Tr u' a u → A.lts.Tr v' a v → r.lt u v → r.lt u' v'

/-- Definition 1: a DFA `A` is *Wheeler* if it admits a Wheeler order. -/
def IsWheeler {α : Type u} {Q : Type v} [LinearOrder α] (A : InputConsistentDFA α Q) : Prop :=
  ∃ r : LinearOrder Q, IsWheelerOrder A r

/-- Forward formulation of the Wheeler order axioms (Gagie–Manzini–Sirén 2017 / Alanko et al.
2020), referenced at `main.tex:188, 244`: `s₀ ≤ u`, edges with `a < b` satisfy `u < v`, and edges
with the same label `a` satisfy `u' < v' → u ≤ v`. -/
structure IsForwardWheelerOrder {α : Type u} {Q : Type v} [LinearOrder α]
    (A : InputConsistentDFA α Q) (r : LinearOrder Q) : Prop where
  /-- The initial state `s₀` is the minimum element. -/
  start_le : ∀ u : Q, r.le A.start u
  /-- Forward Axiom 1: if `u' —a→ u`, `v' —b→ v` and `a < b`, then `u < v`. -/
  fwd_axiom1 : ∀ u' u v' v : Q, ∀ a b : α,
    A.lts.Tr u' a u → A.lts.Tr v' b v → a < b → r.lt u v
  /-- Forward Axiom 2: if `u' —a→ u`, `v' —a→ v` and `u' < v'`, then `u ≤ v`. -/
  fwd_axiom2 : ∀ u' u v' v : Q, ∀ a : α,
    A.lts.Tr u' a u → A.lts.Tr v' a v → r.lt u' v' → r.le u v

/-- Equivalence between Definition 1 (`IsWheelerOrder`) and the original forward Wheeler axioms
(`IsForwardWheelerOrder`, `main.tex:244`). -/
theorem isWheelerOrder_iff_forward {α : Type u} {Q : Type v} [LinearOrder α]
    (A : InputConsistentDFA α Q) (r : LinearOrder Q) :
    IsWheelerOrder A r ↔ IsForwardWheelerOrder A r := by
  let _ := r
  constructor
  · intro h
    refine ⟨h.start_le, ?_, ?_⟩
    · intro u' u v' v a b hu hv hab
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact hlt
      · have heq := A.label_eq_of_tr hu hv
        exact (ne_of_lt hab heq).elim
      · have hle := h.axiom1 v u hgt
        rw [A.input_consistent v' b v hv, A.input_consistent u' a u hu] at hle
        exact (not_lt_of_ge (WithBot.coe_le_coe.mp hle) hab).elim
    · intro u' u v' v a hu hv huv'
      by_contra hnot
      have hvu : v < u := lt_of_not_ge hnot
      have hlt' : v' < u' := h.axiom2 v' v u' u a hv hu hvu
      exact not_lt_of_gt huv' hlt'
  · intro h
    refine ⟨h.start_le, ?_, ?_⟩
    · intro u v huv
      by_cases hu : u = A.start
      · rw [hu, A.label_start]; exact bot_le
      · have hv : v ≠ A.start := by
          intro hv0
          subst hv0
          exact not_le_of_gt huv (h.start_le u)
        obtain ⟨u', a, htru⟩ := A.exists_incoming_of_ne_start hu
        obtain ⟨v', b, htrv⟩ := A.exists_incoming_of_ne_start hv
        rw [A.input_consistent u' a u htru, A.input_consistent v' b v htrv]
        apply WithBot.coe_le_coe.mpr
        by_contra hnot
        have hba : b < a := lt_of_not_ge hnot
        exact not_lt_of_gt huv (h.fwd_axiom1 v' v u' u b a htrv htru hba)
    · intro u' u v' v a hu hv huv
      rcases lt_trichotomy u' v' with hlt | rfl | hgt
      · exact hlt
      · exact (ne_of_lt huv (A.eq_of_tr hu hv)).elim
      · exact (not_le_of_gt huv (h.fwd_axiom2 v' v u' u a hv hu hgt)).elim

/-- A Wheeler DFA: an `InputConsistentDFA` equipped with a Wheeler total order on `Q`. -/
structure WheelerDFA (α : Type u) (Q : Type v) [LinearOrder α] [rQ : LinearOrder Q]
    extends InputConsistentDFA α Q where
  /-- The linear order on `Q` is a Wheeler order. -/
  isWheeler : IsWheelerOrder toInputConsistentDFA rQ

namespace WheelerDFA

variable {α : Type u} {Q : Type v} [LinearOrder α] [LinearOrder Q] (A : WheelerDFA α Q)

/-- Axiom 2 stated in the label-equality form of `main.tex:183` for the extended edge relation
`E^#` (`main.tex:246`). -/
theorem extEdge_axiom2 {u' u v' v : Q} (hu : A.extEdge u' u) (hv : A.extEdge v' v)
    (hlab : A.label u = A.label v) (huv : u < v) : u' < v' := by
  have hv_ne : v ≠ A.start := by
    intro h0
    subst h0
    exact not_le_of_gt huv (A.isWheeler.start_le u)
  have hu_ne : u ≠ A.start := by
    intro h0
    rw [h0, A.label_start] at hlab
    exact hv_ne (A.label_eq_bot_iff.mp hlab.symm)
  obtain ⟨a, htru⟩ := (A.extEdge_ne_start_iff hu_ne).mp hu
  obtain ⟨b, htrv⟩ := (A.extEdge_ne_start_iff hv_ne).mp hv
  have hab : a = b := by
    have e₁ := A.input_consistent u' a u htru
    have e₂ := A.input_consistent v' b v htrv
    exact WithBot.coe_injective (e₁.symm.trans (hlab.trans e₂))
  subst hab
  exact A.isWheeler.axiom2 u' u v' v a htru htrv huv

/-- Infinite strings over the augmented alphabet `α ∪ {#}` ordered lexicographically. -/
abbrev InfString (α : Type u) := Lex (ℕ → WithBot α)

/-- Definition 2 (`main.tex:248-256`): the set `I_u` of infinite strings over `α ∪ {#}` readable
backward from state `u` along extended edges `E^#`. -/
def incomingStrings (u : Q) : Set (InfString α) :=
  {γ | ∃ f : ℕ → Q, f 0 = u ∧ (∀ k : ℕ, A.extEdge (f (k + 1)) (f k)) ∧
    ∀ k : ℕ, ofLex γ k = A.label (f k)}

/-- Characterization of membership in `incomingStrings u`. -/
theorem mem_incomingStrings_iff {u : Q} {γ : InfString α} :
    γ ∈ A.incomingStrings u ↔
      ∃ f : ℕ → Q, f 0 = u ∧ (∀ k : ℕ, A.extEdge (f (k + 1)) (f k)) ∧
        ∀ k : ℕ, ofLex γ k = A.label (f k) :=
  Iff.rfl

/-- Every state has at least one incoming infinite string (`I_u` is nonempty). -/
theorem incomingStrings_nonempty (u : Q) : (A.incomingStrings u).Nonempty := by
  classical
  let step : Q → Q := fun x ↦ (A.exists_extEdge x).choose
  have hstep : ∀ x, A.extEdge (step x) x := fun x ↦ (A.exists_extEdge x).choose_spec
  refine ⟨toLex (fun k ↦ A.label (step^[k] u)), fun k ↦ step^[k] u, rfl, ?_, fun _ ↦ rfl⟩
  intro k
  dsimp only
  rw [Function.iterate_succ_apply']
  exact hstep (step^[k] u)

/-- Every finite word reaching `u` from `start` yields an infinite string in `I_u` whose prefix is
`w.reverse` followed by `#^ω`. -/
theorem mem_incomingStrings_of_mTr_start {u : Q} {w : List α} (hw : A.lts.MTr A.start w u) :
    ∃ γ ∈ A.incomingStrings u,
      (∀ k (hk : k < w.length), ofLex γ k = (w.reverse[k]'(by simpa using hk) : WithBot α)) ∧
      (∀ k, w.length ≤ k → ofLex γ k = ⊥) := by
  induction w using List.reverseRecOn generalizing u with
  | nil =>
    have hu : u = A.start := hw.nil_eq.symm
    subst hu
    exact ⟨toLex (fun _ ↦ ⊥), ⟨fun _ ↦ A.start, rfl, fun _ ↦ Or.inl ⟨rfl, rfl⟩,
      fun _ ↦ A.label_start.symm⟩, fun k hk ↦ (Nat.not_lt_zero k hk).elim, fun _ _ ↦ rfl⟩
  | append_singleton w' c ih =>
    obtain ⟨y, hw', hc⟩ := hw.split
    have htr' : A.lts.Tr y c u := hc.single_invert
    obtain ⟨γ, ⟨f, hf0, hfstep, hflab⟩, hpref, hbot⟩ := ih hw'
    let g : ℕ → Q := fun k ↦ match k with
      | 0 => u
      | k + 1 => f k
    refine ⟨toLex (fun k ↦ A.label (g k)), ⟨g, rfl, ?_, fun _ ↦ rfl⟩, ?_, ?_⟩
    · intro k
      cases k with
      | zero => exact Or.inr ⟨c, by simpa [g, hf0] using htr'⟩
      | succ k => exact hfstep k
    · intro k hk
      cases k with
      | zero =>
        simp only [Pi.ofLex_apply, Pi.toLex_apply, g, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append, List.getElem_cons_zero]
        exact A.input_consistent y c u htr'
      | succ k =>
        have hk' : k < w'.length := by simp at hk; omega
        have h1 := hpref k hk'
        simp only [Pi.ofLex_apply, Pi.toLex_apply, g, List.reverse_append, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.singleton_append, List.getElem_cons_succ]
        rw [← hflab k, h1]
    · intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
        have hk' : w'.length ≤ k := by simp at hk; omega
        simp only [Pi.ofLex_apply, Pi.toLex_apply, g]
        rw [← hflab k, hbot k hk']

/-- Lemma 3 (`\label{lem:suffixinterval}`, `main.tex:261-267`): if `u < v` in the Wheeler order,
then every infinite string `γ ∈ I_u` is lexicographically `≤` every infinite string `δ ∈ I_v`. -/
theorem lemma_suffixInterval {u v : Q} (huv : u < v) {γ δ : InfString α}
    (hγ : γ ∈ A.incomingStrings u) (hδ : δ ∈ A.incomingStrings v) : γ ≤ δ := by
  classical
  by_cases heq : γ = δ
  · exact le_of_eq heq
  · apply le_of_lt
    obtain ⟨f, hf0, hfstep, hflab⟩ := hγ
    obtain ⟨g, hg0, hgstep, hglab⟩ := hδ
    have hex : ∃ k : ℕ, ofLex γ k ≠ ofLex δ k := by
      by_contra hall
      push Not at hall
      apply heq
      apply ofLex.injective
      funext k
      exact hall k
    let p : ℕ := Nat.find hex
    have hp_ne : ofLex γ p ≠ ofLex δ p := Nat.find_spec hex
    have hp_min : ∀ k < p, ofLex γ k = ofLex δ k := fun k hk ↦
      not_not.mp (Nat.find_min hex hk)
    have hfg : ∀ k ≤ p, f k < g k := by
      intro k
      induction k with
      | zero =>
        intro _
        rw [hf0, hg0]
        exact huv
      | succ k ih =>
        intro hkp
        have hklt : k < p := Nat.lt_of_succ_le hkp
        have hlt_k : f k < g k := ih (le_of_lt hklt)
        have hlab_k : A.label (f k) = A.label (g k) := by
          rw [← hflab k, ← hglab k]
          exact hp_min k hklt
        exact A.extEdge_axiom2 (hfstep k) (hgstep k) hlab_k hlt_k
    have hlab_le : A.label (f p) ≤ A.label (g p) := A.isWheeler.axiom1 (f p) (g p) (hfg p le_rfl)
    have hlab_lt : ofLex γ p < ofLex δ p := by
      rw [hflab p, hglab p]
      exact lt_of_le_of_ne hlab_le (by rwa [← hflab p, ← hglab p])
    exact ⟨p, hp_min, hlab_lt⟩

/-- One step of forward search (`main.tex:269`): the set of states reachable from some state in `S`
through an `a`-labeled edge. -/
def forwardStep (S : Set Q) (a : α) : Set Q :=
  {v | ∃ u ∈ S, A.lts.Tr u a v}

/-- Characterization of membership in `forwardStep S a`. -/
theorem mem_forwardStep_iff {S : Set Q} {a : α} {v : Q} :
    v ∈ A.forwardStep S a ↔ ∃ u ∈ S, A.lts.Tr u a v :=
  Iff.rfl

/-- Path coherence (`main.tex:269`): forward search maps every interval (order-connected set) in the
Wheeler order to an interval in the Wheeler order. -/
theorem forwardStep_isOrdConnected {S : Set Q} (hS : S.OrdConnected) (a : α) :
    (A.forwardStep S a).OrdConnected := by
  refine ⟨?_⟩
  rintro u ⟨u', hu'S, htru⟩ w ⟨w', hw'S, htrw⟩ v ⟨huv, hvw⟩
  rcases eq_or_lt_of_le huv with rfl | huv_lt
  · exact ⟨u', hu'S, htru⟩
  rcases eq_or_lt_of_le hvw with rfl | hvw_lt
  · exact ⟨w', hw'S, htrw⟩
  have hlu : A.label u = (a : WithBot α) := A.input_consistent u' a u htru
  have hlw : A.label w = (a : WithBot α) := A.input_consistent w' a w htrw
  have hlv_ge : (a : WithBot α) ≤ A.label v := hlu ▸ A.isWheeler.axiom1 u v huv_lt
  have hlv_le : A.label v ≤ (a : WithBot α) := hlw ▸ A.isWheeler.axiom1 v w hvw_lt
  have hlv : A.label v = (a : WithBot α) := le_antisymm hlv_le hlv_ge
  have hv_ne : v ≠ A.start := by
    intro h0
    rw [h0, A.label_start] at hlv
    exact WithBot.bot_ne_coe hlv
  obtain ⟨v', b, htrv⟩ := A.exists_incoming_of_ne_start hv_ne
  have hba : b = a := WithBot.coe_injective ((A.input_consistent v' b v htrv).symm.trans hlv)
  subst hba
  have huv' : u' < v' := A.isWheeler.axiom2 u' u v' v b htru htrv huv_lt
  have hvw' : v' < w' := A.isWheeler.axiom2 v' v w' w b htrv htrw hvw_lt
  exact ⟨v', hS.out hu'S hw'S ⟨le_of_lt huv', le_of_lt hvw'⟩, htrv⟩

/-- The interval `T(π)` (`main.tex:270`) reached by repeatedly applying forward search to `π`
starting from the set of all states `Q`. -/
def reachSet (π : List α) : Set Q :=
  π.foldl A.forwardStep Set.univ

/-- `T(ε)` is the set of all states. -/
@[simp]
theorem reachSet_nil : A.reachSet [] = Set.univ := by
  simp [reachSet]

/-- Appending one character applies a single forward step: `T(π c) = forwardStep (T(π)) c`. -/
@[simp]
theorem reachSet_append_singleton (π : List α) (c : α) :
    A.reachSet (π ++ [c]) = A.forwardStep (A.reachSet π) c := by
  simp [reachSet, List.foldl_append]

/-- `T(π)` is always an interval (order-connected set) in the Wheeler order (`main.tex:270`). -/
theorem reachSet_isOrdConnected (π : List α) : (A.reachSet π).OrdConnected := by
  induction π using List.reverseRecOn with
  | nil =>
    rw [reachSet_nil]
    exact Set.ordConnected_univ
  | append_singleton π c ih =>
    rw [reachSet_append_singleton]
    exact A.forwardStep_isOrdConnected ih c

/-- Path characterization of `T(π)` (`main.tex:272`): `u ∈ T(π)` iff `π` can be read along a
directed path ending at `u`. -/
theorem mem_reachSet_iff_path (π : List α) (u : Q) :
    u ∈ A.reachSet π ↔ ∃ v : Q, A.lts.MTr v π u := by
  induction π using List.reverseRecOn generalizing u with
  | nil =>
    simp only [reachSet_nil, Set.mem_univ, true_iff]
    exact ⟨u, .refl⟩
  | append_singleton π c ih =>
    rw [reachSet_append_singleton, mem_forwardStep_iff]
    constructor
    · rintro ⟨w, hw, htr⟩
      obtain ⟨v, hmtr⟩ := (ih w).mp hw
      exact ⟨v, Cslib.LTS.MTr.stepR A.lts hmtr htr⟩
    · rintro ⟨v, hmtr⟩
      obtain ⟨w, hw1, hw2⟩ := hmtr.split
      exact ⟨w, (ih w).mpr ⟨v, hw1⟩, hw2.single_invert⟩

/-- An infinite string `γ` is prefixed by a finite string `w : List α` if `γ(k) = w[k]` for all
`k < w.length`. -/
def HasPrefix (γ : InfString α) (w : List α) : Prop :=
  ∀ (k : ℕ) (hk : k < w.length), ofLex γ k = (w[k] : WithBot α)

omit [LinearOrder α] in
/-- Characterization of `HasPrefix`. -/
theorem hasPrefix_iff {γ : InfString α} {w : List α} :
    HasPrefix γ w ↔ ∀ (k : ℕ) (hk : k < w.length), ofLex γ k = (w[k] : WithBot α) :=
  Iff.rfl

/-- Incoming-string characterization of `T(π)` (`main.tex:270`): `u ∈ T(π)` iff there exists
`γ ∈ I_u` prefixed by `π^R`. -/
theorem mem_reachSet_iff_incoming (π : List α) (u : Q) :
    u ∈ A.reachSet π ↔ ∃ γ ∈ A.incomingStrings u, HasPrefix γ π.reverse := by
  rw [mem_reachSet_iff_path]
  constructor
  · rintro ⟨v, hmtr⟩
    induction π using List.reverseRecOn generalizing u with
    | nil =>
      obtain ⟨γ, hγ⟩ := A.incomingStrings_nonempty u
      exact ⟨γ, hγ, fun k hk ↦ by simp at hk⟩
    | append_singleton p' c ih =>
      obtain ⟨z, hz1, hz2⟩ := hmtr.split
      have htr' : A.lts.Tr z c u := hz2.single_invert
      obtain ⟨γ, ⟨f, hf0, hfstep, hflab⟩, hpref⟩ := ih z hz1
      let g : ℕ → Q := fun k ↦ match k with
        | 0 => u
        | k + 1 => f k
      refine ⟨toLex (fun k ↦ A.label (g k)), ⟨g, rfl, ?_, fun _ ↦ rfl⟩, ?_⟩
      · intro k
        cases k with
        | zero => exact Or.inr ⟨c, by simpa [g, hf0] using htr'⟩
        | succ k => exact hfstep k
      · intro k hk
        cases k with
        | zero =>
          simp only [Pi.ofLex_apply, Pi.toLex_apply, g, List.reverse_append, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.singleton_append, List.getElem_cons_zero]
          exact A.input_consistent z c u htr'
        | succ k =>
          have hk' : k < p'.reverse.length := by simp at hk ⊢; omega
          have h1 := hpref k hk'
          simp only [Pi.ofLex_apply, Pi.toLex_apply, g, List.reverse_append, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.singleton_append, List.getElem_cons_succ]
          rw [← hflab k, h1]
  · rintro ⟨γ, ⟨f, hf0, hfstep, hflab⟩, hpref⟩
    have aux : ∀ (k : ℕ) (hk : k ≤ π.length),
        A.lts.MTr (f k) (π.drop (π.length - k)) (f 0) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero, List.drop_length]
        exact .refl
      | succ k ih =>
        intro hk
        have hklt : k < π.reverse.length := by simp; omega
        have hlab_k : A.label (f k) = (π.reverse[k]'hklt : WithBot α) := by
          rw [← hflab k]
          exact hpref k hklt
        have hfk_ne : f k ≠ A.start := by
          intro h0
          rw [h0, A.label_start] at hlab_k
          exact WithBot.bot_ne_coe hlab_k
        obtain ⟨a, htr⟩ := (A.extEdge_ne_start_iff hfk_ne).mp (hfstep k)
        have ha : a = π.reverse[k]'hklt :=
          WithBot.coe_injective ((A.input_consistent (f (k + 1)) a (f k) htr).symm.trans hlab_k)
        subst ha
        have hdrop : π.drop (π.length - (k + 1)) =
            (π.reverse[k]'hklt) :: π.drop (π.length - k) := by
          have hidx : π.length - (k + 1) < π.length := by omega
          rw [List.drop_eq_getElem_cons hidx]
          congr 1
          · rw [List.getElem_reverse]
            congr 1
            omega
          · congr 1
            omega
        rw [hdrop]
        exact Cslib.LTS.MTr.stepL htr (ih (Nat.le_of_succ_le hk))
    refine ⟨f π.length, ?_⟩
    have h := aux π.length le_rfl
    simpa only [Nat.sub_self, List.drop_zero, hf0] using h

/-- If `π'` is a suffix of `π`, then `T(π) ⊆ T(π')`. -/
theorem reachSet_subset_of_suffix {π' π : List α} (hsuf : π' <:+ π) :
    A.reachSet π ⊆ A.reachSet π' := by
  obtain ⟨pref, rfl⟩ := hsuf
  intro u hu
  obtain ⟨v, hmtr⟩ := (A.mem_reachSet_iff_path (pref ++ π') u).mp hu
  obtain ⟨w, _, hw⟩ := hmtr.split
  exact (A.mem_reachSet_iff_path π' u).mpr ⟨w, hw⟩

/-- The initial state belongs to `T(π)` if and only if `π = []`. -/
theorem start_mem_reachSet_iff (π : List α) : A.start ∈ A.reachSet π ↔ π = [] := by
  constructor
  · intro h
    cases hπ : π using List.reverseRecOn with
    | nil => rfl
    | append_singleton π' c =>
      rw [hπ, reachSet_append_singleton, mem_forwardStep_iff] at h
      obtain ⟨u, _, htr⟩ := h
      exact (A.no_in_start u c htr).elim
  · rintro rfl
    simp

/-- `T(π) = Set.univ` if and only if `π = []`. -/
theorem reachSet_eq_univ_iff (π : List α) : A.reachSet π = Set.univ ↔ π = [] := by
  constructor
  · intro h
    have hstart : A.start ∈ A.reachSet π := by rw [h]; trivial
    exact (A.start_mem_reachSet_iff π).mp hstart
  · rintro rfl
    exact reachSet_nil A

/-- A pattern `π` occurs in `A` iff `T(π)` is nonempty. -/
def Occurs (π : List α) : Prop :=
  (A.reachSet π).Nonempty

/-- Equivalence between `A.Occurs π` and `(A.reachSet π).Nonempty`. -/
theorem occurs_iff (π : List α) : A.Occurs π ↔ (A.reachSet π).Nonempty := by
  simp [Occurs]

/-- A matching statistic `(ℓ, r, s)` at 0-based position `i < P.length` of a pattern `P` with
respect to a finite Wheeler DFA `A` indexed by `e : Fin n ≃o Q` (`main.tex:272`):
1. `ℓ ≤ i + 1`, and the suffix `π'` of `P.take (i + 1)` of length `ℓ` occurs in `A`;
2. every longer suffix of `P.take (i + 1)` of length `ℓ' > ℓ` does not occur in `A`;
3. `r ≤ s < n`, and `T(π')` is exactly the Wheeler-order interval `[r, s]`. -/
structure IsMatchingStat {n : ℕ} (e : Fin n ≃o Q) (P : List α) (i : ℕ)
    (ℓ r s : ℕ) : Prop where
  /-- The matched suffix length is at most `i + 1`. -/
  len_le : ℓ ≤ i + 1
  /-- The suffix of `P[0..i]` of length `ℓ` occurs in `A`. -/
  occurs : A.Occurs ((P.take (i + 1)).drop (i + 1 - ℓ))
  /-- No longer suffix of `P[0..i]` occurs in `A`. -/
  maximal : ∀ ℓ' : ℕ, ℓ < ℓ' → ℓ' ≤ i + 1 → ¬ A.Occurs ((P.take (i + 1)).drop (i + 1 - ℓ'))
  /-- Left endpoint is at most right endpoint. -/
  r_le_s : r ≤ s
  /-- Right endpoint is in bounds. -/
  s_lt : s < n
  /-- Exact interval equality: `T(π') = { e(k) | r ≤ k ≤ s }`. -/
  interval_eq : ∀ k : Fin n, e k ∈ A.reachSet ((P.take (i + 1)).drop (i + 1 - ℓ)) ↔
    r ≤ k.val ∧ k.val ≤ s

end WheelerDFA

private theorem wheeler_le_of_lt {α : Type u} {Q : Type v} [LinearOrder α]
    (A : InputConsistentDFA α Q) (rA rB : LinearOrder Q)
    (hA : IsWheelerOrder A rA) (hB : IsWheelerOrder A rB)
    {u v : Q} (huv : rA.lt u v) : rB.le u v := by
  let WA : @WheelerDFA α Q _ rA := @WheelerDFA.mk α Q _ rA A hA
  let WB : @WheelerDFA α Q _ rB := @WheelerDFA.mk α Q _ rB A hB
  by_contra hnot
  have hvu : rB.lt v u := @lt_of_not_ge Q rB _ _ hnot
  obtain ⟨wu, hwu⟩ := A.reachable u
  obtain ⟨wv, hwv⟩ := A.reachable v
  have hne_w : wu ≠ wv := by
    intro heq
    subst heq
    exact @ne_of_lt Q rA.toPreorder _ _ huv (A.eq_of_mTr hwu hwv)
  obtain ⟨γ, hγ, hγ_pref, hγ_bot⟩ :=
    @WheelerDFA.mem_incomingStrings_of_mTr_start α Q _ rA WA u wu hwu
  obtain ⟨δ, hδ, hδ_pref, hδ_bot⟩ :=
    @WheelerDFA.mem_incomingStrings_of_mTr_start α Q _ rA WA v wv hwv
  have hγB : γ ∈ @WheelerDFA.incomingStrings α Q _ rB WB u := hγ
  have hδB : δ ∈ @WheelerDFA.incomingStrings α Q _ rB WB v := hδ
  have hle1 : γ ≤ δ := @WheelerDFA.lemma_suffixInterval α Q _ rA WA u v huv γ δ hγ hδ
  have hle2 : δ ≤ γ := @WheelerDFA.lemma_suffixInterval α Q _ rB WB v u hvu δ γ hδB hγB
  have hγδ : γ = δ := le_antisymm hle1 hle2
  apply hne_w
  have hlen : wu.length = wv.length := by
    by_contra hlen_ne
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
    · have h1 := hγ_bot wu.length le_rfl
      have h2 := hδ_pref wu.length hlt
      rw [hγδ] at h1
      exact WithBot.bot_ne_coe (h1.symm.trans h2)
    · have h1 := hδ_bot wv.length le_rfl
      have h2 := hγ_pref wv.length hgt
      rw [← hγδ] at h1
      exact WithBot.bot_ne_coe (h1.symm.trans h2)
  apply List.reverse_injective
  apply List.ext_getElem (by simpa using hlen)
  intro k hk1 hk2
  have h1 := hγ_pref k (by simpa using hk1)
  have h2 := hδ_pref k (by simpa using hk2)
  rw [hγδ] at h1
  exact WithBot.coe_injective (h1.symm.trans h2)

/-- Uniqueness of the Wheeler order (`main.tex:244`): if a DFA admits two Wheeler orders `r₁` and
`r₂`, they induce the exact same linear order relation on `Q`. -/
theorem isWheelerOrder_unique {α : Type u} {Q : Type v} [LinearOrder α]
    (A : InputConsistentDFA α Q) (r₁ r₂ : LinearOrder Q)
    (h₁ : IsWheelerOrder A r₁) (h₂ : IsWheelerOrder A r₂) :
    ∀ u v : Q, r₁.le u v ↔ r₂.le u v := by
  intro u v
  constructor
  · intro huv
    rcases @eq_or_lt_of_le Q r₁.toPartialOrder _ _ huv with rfl | hlt
    · exact r₂.le_refl u
    · exact wheeler_le_of_lt A r₁ r₂ h₁ h₂ hlt
  · intro huv
    rcases @eq_or_lt_of_le Q r₂.toPartialOrder _ _ huv with rfl | hlt
    · exact r₁.le_refl u
    · exact wheeler_le_of_lt A r₂ r₁ h₂ h₁ hlt

end Papers.arxiv_2301_05338
