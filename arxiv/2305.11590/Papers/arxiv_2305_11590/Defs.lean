module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Eguchi, Fukuhito Ooshita, Michiko
   Inoue, Sébastien Tixeuil, "Meeting Times of Non-atomic Random Walks", arXiv:2305.11590 (v1),
   https://arxiv.org/abs/2305.11590. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import PaperLib.Probability.RandomWalk.ElectricalNetwork.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import TauCeti.Probability.Kernel.PMF

import PaperLib.Probability.CoveringHittingTimes.TailBounds
import PaperLib.Probability.RandomWalk.ElectricalNetwork.CommuteTime

/-!
# Definitions for Non-Atomic Random Walks on Undirected Graphs

This module formalizes the foundational objects from Section 2 (`sec:preliminaries`) and
Section 4 (`sec:upperbound`) of Ryota Eguchi, Fukuhito Ooshita, Michiko Inoue, and Sébastien
Tixeuil, *Meeting Times of Non-atomic Random Walks* (`arXiv:2305.11590v1`):

* `SubdividedVertex G` (`V ⊕ G.edgeSet`) and `subdividedGraph G`: the subdivided graph `G̃`
  with vertex set `Ṽ = V ∪ V_intm`, where each undirected edge `{v, w} ∈ E(G)` is subdivided
  by an intermediate vertex `π_{v,w}`.
* `WalkState G` (`V ⊕ G.Dart`): the union `V ∪ S_intm` of original vertex states `Sum.inl v` and
  directed intermediate edge states `Sum.inr d` (`s_{d.toProd.1, d.toProd.2}` at the midpoint
  `π_{d.toProd.1, d.toProd.2}` moving from `d.toProd.1` to `d.toProd.2`), together with the
  location projection `statePos : WalkState G → SubdividedVertex G`.
* `bar`: the direction-reversal involution (`bar (inl v) = inl v`, `bar (inr d) = inr d.symm`).
* `originVertex` and `destVertex`: the projections `f, g : V ∪ S_intm → V` sending `v ↦ v` and
  `s_{ab} ↦ a` (respectively `s_{ab} ↦ b`).
* `adjacentStates` and `stateDegree`: the adjacent state set `N_as(s)` and degree `d_s`.
* `Config G`, `IsMeeting`, `IsOrigMeeting`: two-agent configurations `(V ∪ S_intm)^2`, general
  meeting configurations (`s = s' ∨ s = bar s'`), and original-vertex-only meeting configurations.
* `Strategy G`, `IsDeterministic`, and `IsOptimal`: memoryless adversarial scheduler strategies
  `𝒞 → [0, 1]`, deterministic strategies, and optimal (longest) strategies.
* `nonAtomicWalkKernel`, `origHittingTime`, `extendedHittingTime`: single-agent transition kernel
  and expected hitting times `H(x, y)` and `H̃(s₁, s₂)`.
* `twoAgentKernel`, `strategyMeetingTime`, `strategyMeetingTimeReal`, `worstMeetingTime`:
  two-agent adversarial Markov chain, expected meeting time `M̃_S(x, y)`, and worst-case meeting
  time `M̃_G(x, y)`.

## Source correspondence

* `arxiv.tex`, Section 2 (`sec:preliminaries`, lines 134--152) and
  Section 4 (`sec:upperbound`, lines 173--296).
-/

public section

namespace Papers.arxiv_2305_11590

open ProbabilityTheory MeasureTheory Finset ENNReal

section StateSpace

variable {V : Type*} (G : SimpleGraph V)

/-- The state space `V ∪ S_intm` of an agent in a non-atomic random walk on `G`: `Sum.inl v`
represents an original vertex `v ∈ V`, while `Sum.inr d` represents the intermediate state
`s_{d.toProd.1, d.toProd.2} ∈ S_intm` located on the subdivided edge `{d.toProd.1, d.toProd.2}`
with direction from `d.toProd.1` to `d.toProd.2`. -/
abbrev WalkState := V ⊕ G.Dart

/-- Direction-reversal involution `s ↦ s̄` on `V ∪ S_intm`: fixes original states and reverses the
orientation of intermediate states (`s_{xy} ↦ s_{yx}`). -/
@[expose] def bar : WalkState G → WalkState G
  | Sum.inl v => Sum.inl v
  | Sum.inr d => Sum.inr d.symm

@[simp]
theorem bar_inl (v : V) : bar G (Sum.inl v) = Sum.inl v := rfl

@[simp]
theorem bar_inr (d : G.Dart) : bar G (Sum.inr d) = Sum.inr d.symm := rfl

@[simp]
theorem bar_bar (s : WalkState G) : bar G (bar G s) = s := by
  cases s <;> simp

@[simp]
theorem bar_eq_inl_iff {s : WalkState G} {v : V} : bar G s = Sum.inl v ↔ s = Sum.inl v := by
  cases s <;> simp

@[simp]
theorem bar_eq_inr_iff {s : WalkState G} {d : G.Dart} :
    bar G s = Sum.inr d ↔ s = Sum.inr d.symm := by
  cases s with
  | inl v => simp
  | inr d' =>
    simp only [bar_inr, Sum.inr.injEq]
    exact ⟨fun h ↦ by rw [← h, SimpleGraph.Dart.symm_symm],
      fun h ↦ by rw [h, SimpleGraph.Dart.symm_symm]⟩

theorem inr_ne_bar_inr (d : G.Dart) : (Sum.inr d : WalkState G) ≠ bar G (Sum.inr d) := by
  simp only [bar_inr, ne_eq, Sum.inr.injEq]
  intro h
  have hfst : d.toProd.1 = d.symm.toProd.1 := congrArg (fun x : G.Dart ↦ x.toProd.1) h
  exact d.adj.ne hfst

/-- The origin vertex projection `f : V ∪ S_intm → V` (`f(v) = v` and `f(s_{ab}) = a`). -/
@[expose] def originVertex : WalkState G → V
  | Sum.inl v => v
  | Sum.inr d => d.toProd.1

@[simp]
theorem originVertex_inl (v : V) : originVertex G (Sum.inl v) = v := rfl

@[simp]
theorem originVertex_inr (d : G.Dart) : originVertex G (Sum.inr d) = d.toProd.1 := rfl

/-- The destination vertex projection `g : V ∪ S_intm → V` (`g(v) = v` and `g(s_{ab}) = b`). -/
@[expose] def destVertex : WalkState G → V
  | Sum.inl v => v
  | Sum.inr d => d.toProd.2

@[simp]
theorem destVertex_inl (v : V) : destVertex G (Sum.inl v) = v := rfl

@[simp]
theorem destVertex_inr (d : G.Dart) : destVertex G (Sum.inr d) = d.toProd.2 := rfl

@[simp]
theorem originVertex_bar_eq_destVertex (s : WalkState G) :
    originVertex G (bar G s) = destVertex G s := by
  cases s <;> rfl

@[simp]
theorem destVertex_bar_eq_originVertex (s : WalkState G) :
    destVertex G (bar G s) = originVertex G s := by
  cases s <;> rfl

/-- The set of adjacent states `N_as(s)` of a state `s ∈ V ∪ S_intm`. -/
noncomputable def adjacentStates [Fintype V] : WalkState G → Finset (WalkState G)
  | Sum.inl v =>
      let _ := Classical.decEq V
      let _ := Classical.decRel G.Adj
      Finset.univ.filterMap
        (fun d : G.Dart ↦ if d.toProd.1 = v then some (Sum.inr d) else none)
        (by
          intro d₁ d₂ s hs₁ hs₂
          split_ifs at hs₁ hs₂ <;> cases hs₁ <;> cases hs₂
          rfl)
  | Sum.inr d => {Sum.inl d.toProd.2}

theorem mem_adjacentStates_inl_iff [Fintype V] (v : V) (s : WalkState G) :
    s ∈ adjacentStates G (Sum.inl v) ↔ ∃ d : G.Dart, d.toProd.1 = v ∧ s = Sum.inr d := by
  classical
  simp only [adjacentStates, Finset.mem_filterMap, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨d, hd⟩
    split_ifs at hd with h
    · cases hd
      exact ⟨d, h, rfl⟩
  · rintro ⟨d, h, rfl⟩
    refine ⟨d, ?_⟩
    simp [h]

@[simp]
theorem mem_adjacentStates_inr_iff [Fintype V] (d : G.Dart) (s : WalkState G) :
    s ∈ adjacentStates G (Sum.inr d) ↔ s = Sum.inl d.toProd.2 := by
  simp [adjacentStates]

/-- The out-degree `d_s = |N_as(s)|` of a state `s ∈ V ∪ S_intm`. -/
@[expose] noncomputable def stateDegree [Fintype V] (s : WalkState G) : ℕ :=
  (adjacentStates G s).card

theorem stateDegree_def [Fintype V] (s : WalkState G) :
    stateDegree G s = (adjacentStates G s).card := rfl

@[simp]
theorem stateDegree_inr [Fintype V] (d : G.Dart) :
    stateDegree G (Sum.inr d) = 1 := by
  simp [stateDegree, adjacentStates]

theorem stateDegree_inl_eq_degree [Fintype V] [DecidableRel G.Adj] (v : V) :
    stateDegree G (Sum.inl v) = G.degree v := by
  classical
  rw [stateDegree_def]
  change (adjacentStates G (Sum.inl v)).card = (G.neighborFinset v).card
  refine Finset.card_bij (fun s _ ↦ destVertex G s) ?_ ?_ ?_
  · intro s hs
    obtain ⟨d, hfst, rfl⟩ := (mem_adjacentStates_inl_iff G v s).mp hs
    rw [SimpleGraph.mem_neighborFinset, ← hfst]
    exact d.adj
  · intro s₁ hs₁ s₂ hs₂ heq
    obtain ⟨d₁, hfst₁, rfl⟩ := (mem_adjacentStates_inl_iff G v s₁).mp hs₁
    obtain ⟨d₂, hfst₂, rfl⟩ := (mem_adjacentStates_inl_iff G v s₂).mp hs₂
    simp only [destVertex_inr] at heq
    have hd : d₁ = d₂ := SimpleGraph.Dart.ext _ _ (Prod.ext (hfst₁.trans hfst₂.symm) heq)
    rw [hd]
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    let d : G.Dart := ⟨(v, w), hw⟩
    refine ⟨Sum.inr d, (mem_adjacentStates_inl_iff G v (Sum.inr d)).mpr ⟨d, rfl, rfl⟩, rfl⟩

theorem one_le_stateDegree_of_connected [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) (s : WalkState G) : 1 ≤ stateDegree G s := by
  classical
  cases s with
  | inr d => simp
  | inl v =>
    rw [stateDegree_inl_eq_degree]
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hadj _ =>
      exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩

/-- Two-agent configurations `𝒞 = (V ∪ S_intm)^2`. -/
abbrev Config := WalkState G × WalkState G

/-- Meeting predicate for non-atomic random walks (`s = s' ∨ s = s̄'`). -/
@[expose] def IsMeeting (c : Config G) : Prop :=
  c.1 = c.2 ∨ c.1 = bar G c.2

theorem isMeeting_def (c : Config G) :
    IsMeeting G c ↔ c.1 = c.2 ∨ c.1 = bar G c.2 := Iff.rfl

@[simp]
theorem isMeeting_self (s : WalkState G) : IsMeeting G (s, s) :=
  Or.inl rfl

theorem isMeeting_symm {c : Config G} (h : IsMeeting G c) : IsMeeting G (c.2, c.1) := by
  rcases h with h1 | h2
  · exact Or.inl h1.symm
  · right
    rw [h2, bar_bar]

@[simp]
theorem isMeeting_inl_inl_iff (u v : V) :
    IsMeeting G (Sum.inl u, Sum.inl v) ↔ u = v := by
  simp [IsMeeting]

@[simp]
theorem not_isMeeting_inl_inr (u : V) (d : G.Dart) :
    ¬ IsMeeting G (Sum.inl u, Sum.inr d) := by
  simp [IsMeeting]

@[simp]
theorem not_isMeeting_inr_inl (d : G.Dart) (u : V) :
    ¬ IsMeeting G (Sum.inr d, Sum.inl u) := by
  simp [IsMeeting]

/-- Meeting predicate restricted to original vertices only (`s = s' ∈ V`). -/
@[expose] def IsOrigMeeting (c : Config G) : Prop :=
  ∃ v : V, c = (Sum.inl v, Sum.inl v)

theorem isOrigMeeting_def (c : Config G) :
    IsOrigMeeting G c ↔ ∃ v : V, c = (Sum.inl v, Sum.inl v) := Iff.rfl

@[simp]
theorem isOrigMeeting_inl_inl_iff (u v : V) :
    IsOrigMeeting G (Sum.inl u, Sum.inl v) ↔ u = v := by
  simp [IsOrigMeeting, eq_comm]

@[simp]
theorem not_isOrigMeeting_inl_inr (u : V) (d : G.Dart) :
    ¬ IsOrigMeeting G (Sum.inl u, Sum.inr d) := by
  simp [IsOrigMeeting]

@[simp]
theorem not_isOrigMeeting_inr_inl (d : G.Dart) (u : V) :
    ¬ IsOrigMeeting G (Sum.inr d, Sum.inl u) := by
  simp [IsOrigMeeting]

@[simp]
theorem not_isOrigMeeting_inr_inr (d₁ d₂ : G.Dart) :
    ¬ IsOrigMeeting G (Sum.inr d₁, Sum.inr d₂) := by
  simp [IsOrigMeeting]

theorem isMeeting_of_isOrigMeeting {c : Config G} (h : IsOrigMeeting G c) :
    IsMeeting G c := by
  obtain ⟨v, rfl⟩ := h
  exact isMeeting_self G (Sum.inl v)

/-- A memoryless adversarial scheduler strategy `S : 𝒞 → [0, 1]`, where `S(c)` is the probability
of activating the first agent in configuration `c` (and `1 - S(c)` is the probability of activating
the second agent). -/
@[expose] def Strategy := { S : Config G → ℝ // ∀ c, 0 ≤ S c ∧ S c ≤ 1 }

/-- A strategy is deterministic if at every configuration it activates one of the two agents with
probability `1`. -/
@[expose] def IsDeterministic (S : Strategy G) : Prop :=
  ∀ c, S.1 c = 0 ∨ S.1 c = 1

/-- The vertex set `Ṽ = V ∪ V_intm` of the subdivided graph `G̃`, where `V_intm` consists of
intermediate midpoint vertices `π_{v,w}` indexed by undirected edges `{v, w} ∈ E(G)`. -/
abbrev SubdividedVertex := V ⊕ G.edgeSet

/-- The subdivided graph `G̃` obtained by inserting an intermediate vertex `π_{v,w}` on each
undirected edge `{v, w} ∈ E(G)` and connecting `v` and `w` to `π_{v,w}`. -/
@[expose] def subdividedGraph : SimpleGraph (SubdividedVertex G) where
  Adj
    | Sum.inl v, Sum.inr e => v ∈ e.1
    | Sum.inr e, Sum.inl v => v ∈ e.1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

@[simp] theorem subdividedGraph_adj_inl_inr (v : V) (e : G.edgeSet) :
    (subdividedGraph G).Adj (Sum.inl v) (Sum.inr e) ↔ v ∈ e.1 := Iff.rfl

@[simp] theorem subdividedGraph_adj_inr_inl (e : G.edgeSet) (v : V) :
    (subdividedGraph G).Adj (Sum.inr e) (Sum.inl v) ↔ v ∈ e.1 := Iff.rfl

@[simp] theorem not_subdividedGraph_adj_inl_inl (u v : V) :
    ¬ (subdividedGraph G).Adj (Sum.inl u) (Sum.inl v) := not_false

@[simp] theorem not_subdividedGraph_adj_inr_inr (e₁ e₂ : G.edgeSet) :
    ¬ (subdividedGraph G).Adj (Sum.inr e₁) (Sum.inr e₂) := not_false

/-- The underlying vertex position in `Ṽ = V ∪ V_intm` of an agent state `s ∈ V ∪ S_intm`:
`v ↦ v` and `s_{xy} ↦ π_{x,y}`. -/
@[expose] def statePos : WalkState G → SubdividedVertex G
  | Sum.inl v => Sum.inl v
  | Sum.inr d => Sum.inr ⟨s(d.toProd.1, d.toProd.2), d.adj⟩

@[simp] theorem statePos_inl (v : V) : statePos G (Sum.inl v) = Sum.inl v := rfl

@[simp] theorem statePos_inr (d : G.Dart) :
    statePos G (Sum.inr d) = Sum.inr ⟨s(d.toProd.1, d.toProd.2), d.adj⟩ := rfl

@[simp] theorem statePos_bar (s : WalkState G) : statePos G (bar G s) = statePos G s := by
  cases s with
  | inl v => rfl
  | inr d =>
    simp only [bar_inr, statePos_inr, Sum.inr.injEq]
    exact Subtype.ext Sym2.eq_swap

theorem isMeeting_iff_statePos_eq (c : Config G) :
    IsMeeting G c ↔ statePos G c.1 = statePos G c.2 := by
  refine ⟨?_, ?_⟩
  · rintro (h | h)
    · rw [h]
    · rw [h, statePos_bar]
  · intro h
    rcases c with ⟨s₁, s₂⟩
    cases s₁ with
    | inl u =>
      cases s₂ with
      | inl v =>
        simp only [statePos_inl, Sum.inl.injEq] at h
        exact Or.inl (congrArg Sum.inl h)
      | inr d => cases h
    | inr d₁ =>
      cases s₂ with
      | inl v => cases h
      | inr d₂ =>
        simp only [statePos_inr] at h
        have hs : s(d₁.toProd.1, d₁.toProd.2) = s(d₂.toProd.1, d₂.toProd.2) :=
          congrArg Subtype.val (Sum.inr.inj h)
        rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (congrArg Sum.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)))
        · exact Or.inr (congrArg Sum.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2)))

private lemma exists_subdividedWalk {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∃ q : (subdividedGraph G).Walk (Sum.inl u) (Sum.inl v), q.length = 2 * p.length := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons u w _ hadj _ ih =>
    obtain ⟨q, hq⟩ := ih
    let e : G.edgeSet := ⟨s(u, w), G.mem_edgeSet.mpr hadj⟩
    have h1 : (subdividedGraph G).Adj (Sum.inl u) (Sum.inr e) := Sym2.mem_mk_left u w
    have h2 : (subdividedGraph G).Adj (Sum.inr e) (Sum.inl w) := Sym2.mem_mk_right u w
    refine ⟨.cons h1 (.cons h2 q), ?_⟩
    simp only [SimpleGraph.Walk.length_cons, hq]
    omega

private lemma exists_walk_two_mul_length_le {G : SimpleGraph V} :
    ∀ (n : ℕ) {u v : V} (q : (subdividedGraph G).Walk (Sum.inl u) (Sum.inl v)),
      q.length = n → ∃ p : G.Walk u v, 2 * p.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u v q hq
    cases q with
    | nil => exact ⟨SimpleGraph.Walk.nil, by simp [← hq]⟩
    | @cons _ y _ hadj₁ q₁ =>
      cases y with
      | inl w => exact absurd hadj₁ (not_subdividedGraph_adj_inl_inl G u w)
      | inr e =>
        cases q₁ with
        | @cons _ z _ hadj₂ q₂ =>
          cases z with
          | inr e' => exact absurd hadj₂ (not_subdividedGraph_adj_inr_inr G e e')
          | inl w =>
            have hlt : q₂.length < n := by simp only [SimpleGraph.Walk.length_cons] at hq; omega
            obtain ⟨p₂, hp₂⟩ := ih q₂.length hlt q₂ rfl
            have huw : u = w ∨ G.Adj u w := by
              obtain ⟨⟨a, b⟩, he⟩ := e
              change G.Adj a b at he
              have hu : u ∈ s(a, b) := hadj₁
              have hw : w ∈ s(a, b) := hadj₂
              simp only [Sym2.mem_iff] at hu hw
              rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr he
              · exact Or.inr he.symm
              · exact Or.inl rfl
            rcases huw with rfl | hadj
            · refine ⟨p₂, ?_⟩; simp only [SimpleGraph.Walk.length_cons] at hq; omega
            · refine ⟨SimpleGraph.Walk.cons hadj p₂, ?_⟩
              simp only [SimpleGraph.Walk.length_cons] at hq ⊢; omega

theorem subdividedGraph_connected {G : SimpleGraph V} (hG : G.Connected) :
    (subdividedGraph G).Connected := by
  have : Nonempty (SubdividedVertex G) := hG.nonempty.map Sum.inl
  have hreach_inl : ∀ u v : V, (subdividedGraph G).Reachable (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨p⟩ := hG.preconnected u v
    obtain ⟨q, _⟩ := exists_subdividedWalk p
    exact ⟨q⟩
  have hreach_inr : ∀ e : G.edgeSet, ∃ u : V,
      (subdividedGraph G).Reachable (Sum.inr e) (Sum.inl u) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : (subdividedGraph G).Adj (Sum.inr ⟨s(u, v), he⟩) (Sum.inl u) :=
        Sym2.mem_mk_left u v
      exact ⟨u, hadj.reachable⟩
  refine ⟨fun x y ↦ ?_⟩
  cases x with
  | inl u =>
    cases y with
    | inl v => exact hreach_inl u v
    | inr e => obtain ⟨v, hv⟩ := hreach_inr e; exact (hreach_inl u v).trans hv.symm
  | inr e₁ =>
    obtain ⟨u, hu⟩ := hreach_inr e₁
    cases y with
    | inl v => exact hu.trans (hreach_inl u v)
    | inr e₂ => obtain ⟨v, hv⟩ := hreach_inr e₂; exact hu.trans ((hreach_inl u v).trans hv.symm)

theorem subdividedGraph_dist_inl_inl {G : SimpleGraph V} (hG : G.Connected) (u v : V) :
    (subdividedGraph G).dist (Sum.inl u) (Sum.inl v) = 2 * G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    obtain ⟨q, hq⟩ := exists_subdividedWalk p
    calc (subdividedGraph G).dist (Sum.inl u) (Sum.inl v)
      _ ≤ q.length := SimpleGraph.dist_le q
      _ = 2 * p.length := hq
      _ = 2 * G.dist u v := by rw [hp]
  · obtain ⟨q, hq⟩ :=
      (subdividedGraph_connected hG).exists_walk_length_eq_dist (Sum.inl u) (Sum.inl v)
    obtain ⟨p, hp⟩ := exists_walk_two_mul_length_le q.length q rfl
    calc 2 * G.dist u v
      _ ≤ 2 * p.length := Nat.mul_le_mul_left 2 (SimpleGraph.dist_le p)
      _ ≤ q.length := hp
      _ = (subdividedGraph G).dist (Sum.inl u) (Sum.inl v) := hq

theorem subdividedGraph_dist_statePos_inr {G : SimpleGraph V} (d : G.Dart) :
    (subdividedGraph G).dist (statePos G (Sum.inr d)) (Sum.inl d.toProd.2) = 1 := by
  rw [SimpleGraph.dist_eq_one_iff_adj]
  exact Sym2.mem_mk_right d.toProd.1 d.toProd.2

end StateSpace

section KernelsAndHittingTimes

/-- Discrete measurable space on `G.Dart`. -/
local instance instMeasurableSpaceDart {V : Type*} {G : SimpleGraph V} :
    MeasurableSpace G.Dart := ⊤

local instance instMeasurableSingletonClassDart {V : Type*} {G : SimpleGraph V} :
    MeasurableSingletonClass G.Dart := ⟨fun _ ↦ trivial⟩

local instance instMeasurableSingletonClassWalkState {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} :
    MeasurableSingletonClass (WalkState G) := by
  refine ⟨fun s ↦ ?_⟩
  cases s with
  | inl v =>
    have h : ({Sum.inl v} : Set (WalkState G)) = Sum.inl '' ({v} : Set V) := by simp
    rw [h]
    exact MeasurableSet.inl_image (measurableSet_singleton v)
  | inr d =>
    have h : ({Sum.inr d} : Set (WalkState G)) = Sum.inr '' ({d} : Set G.Dart) := by simp
    rw [h]
    exact MeasurableSet.inr_image (measurableSet_singleton d)

local instance instMeasurableSingletonClassConfig {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] {G : SimpleGraph V} :
    MeasurableSingletonClass (Config G) := by
  refine ⟨fun c ↦ ?_⟩
  have h : ({c} : Set (Config G)) = ({c.1} : Set (WalkState G)) ×ˢ ({c.2} : Set (WalkState G)) :=
    Set.singleton_prod_singleton.symm
  rw [h]
  exact (measurableSet_singleton c.1).prod (measurableSet_singleton c.2)

local instance instCountableDart {V : Type*} [Countable V] {G : SimpleGraph V} :
    Countable G.Dart :=
  Function.Injective.countable SimpleGraph.Dart.toProd_injective

private noncomputable def stepWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (s s' : WalkState G) : ℝ≥0∞ :=
  let _ := Classical.decEq V
  if stateDegree G s = 0 then
    if s' = s then 1 else 0
  else
    if s' ∈ adjacentStates G s then (stateDegree G s : ℝ≥0∞)⁻¹ else 0

private lemma hasSum_stepWeight {V : Type*} [Fintype V] (G : SimpleGraph V) (s : WalkState G) :
    HasSum (stepWeight G s) 1 := by
  classical
  have hsum : ∑ s' : WalkState G, stepWeight G s s' = 1 := by
    simp only [stepWeight]
    split_ifs with h0
    · simp
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, ← stateDegree_def]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top _)
  rw [← hsum]
  exact hasSum_fintype _

/-- Single-step transition distribution `PMF (WalkState G)` of an agent performing a non-atomic
random walk on `G`. -/
noncomputable def stepPMF {V : Type*} [Fintype V] (G : SimpleGraph V) (s : WalkState G) :
    PMF (WalkState G) :=
  ⟨stepWeight G s, hasSum_stepWeight G s⟩

/-- Single-agent Markov kernel on `WalkState G = V ∪ S_intm`. -/
@[expose] noncomputable def nonAtomicWalkKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) : Kernel (WalkState G) (WalkState G) :=
  Kernel.ofPMF (stepPMF G)

theorem nonAtomicWalkKernel_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    nonAtomicWalkKernel G = Kernel.ofPMF (stepPMF G) := rfl

instance instIsMarkovKernelNonAtomicWalkKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) :
    IsMarkovKernel (nonAtomicWalkKernel G) := by
  rw [nonAtomicWalkKernel_def]
  infer_instance

theorem nonAtomicWalkKernel_apply_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s s' : WalkState G) :
    nonAtomicWalkKernel G s {s'} = stepPMF G s s' :=
  Kernel.ofPMF_apply_singleton (stepPMF G) s s'

theorem nonAtomicWalkKernel_apply_singleton_of_pos {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) {s : WalkState G}
    (hdeg : 0 < stateDegree G s) (s' : WalkState G) :
    nonAtomicWalkKernel G s {s'} =
      @ite ℝ≥0∞ (s' ∈ adjacentStates G s) (Classical.propDecidable _)
        (stateDegree G s : ℝ≥0∞)⁻¹ 0 := by
  classical
  rw [nonAtomicWalkKernel_apply_singleton]
  change stepWeight G s s' = _
  simp only [stepWeight, hdeg.ne', ↓reduceIte]
  split_ifs <;> rfl

theorem nonAtomicWalkKernel_inr_apply_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (d : G.Dart) (s' : WalkState G) :
    nonAtomicWalkKernel G (Sum.inr d) {s'} =
      @ite ℝ≥0∞ (s' = Sum.inl d.toProd.2) (Classical.propDecidable _) 1 0 := by
  classical
  have hdeg : 0 < stateDegree G (Sum.inr d) := by simp
  rw [nonAtomicWalkKernel_apply_singleton_of_pos G hdeg s']
  simp

theorem isIrreducible_nonAtomicWalkKernel {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected) :
    Kernel.IsIrreducible Measure.count (nonAtomicWalkKernel G) := by
  classical
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  have hstep_inl : ∀ (v : V) (d : G.Dart), d.toProd.1 = v →
      (nonAtomicWalkKernel G).Reaches (Sum.inl v) (Sum.inr d) := by
    intro v d hfst
    apply Kernel.reaches_of_pos
    have hdeg := one_le_stateDegree_of_connected hG (Sum.inl v)
    rw [nonAtomicWalkKernel_apply_singleton_of_pos G (lt_of_lt_of_le Nat.zero_lt_one hdeg)
        (Sum.inr d),
      ite_eq_left ((mem_adjacentStates_inl_iff G v (Sum.inr d)).mpr ⟨d, hfst, rfl⟩)]
    exact pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
  have hstep_inr : ∀ d : G.Dart,
      (nonAtomicWalkKernel G).Reaches (Sum.inr d) (Sum.inl d.toProd.2) := by
    intro d
    apply Kernel.reaches_of_pos
    rw [nonAtomicWalkKernel_inr_apply_singleton, ite_eq_left rfl]
    exact zero_lt_one
  have hadj_inl : ∀ {u v : V}, G.Adj u v →
      (nonAtomicWalkKernel G).Reaches (Sum.inl u) (Sum.inl v) := by
    intro u v huv
    let d : G.Dart := ⟨(u, v), huv⟩
    exact (hstep_inl u d rfl).trans (hstep_inr d)
  have hreach_inl : ∀ u v : V, (nonAtomicWalkKernel G).Reaches (Sum.inl u) (Sum.inl v) := by
    intro u v
    obtain ⟨w⟩ := hG.preconnected u v
    induction w with
    | nil => exact Kernel.Reaches.refl _
    | cons hadj _ ih => exact (hadj_inl hadj).trans ih
  intro s₁ s₂
  have hto_inl : ∀ s : WalkState G, ∃ v : V, (nonAtomicWalkKernel G).Reaches s (Sum.inl v) := by
    intro s
    cases s with
    | inl v => exact ⟨v, Kernel.Reaches.refl _⟩
    | inr d => exact ⟨d.toProd.2, hstep_inr d⟩
  have hfrom_inl : ∀ s : WalkState G, ∃ w : V, (nonAtomicWalkKernel G).Reaches (Sum.inl w) s := by
    intro s
    cases s with
    | inl w => exact ⟨w, Kernel.Reaches.refl _⟩
    | inr d => exact ⟨d.toProd.1, hstep_inl d.toProd.1 d rfl⟩
  obtain ⟨v, hv⟩ := hto_inl s₁
  obtain ⟨w, hw⟩ := hfrom_inl s₂
  exact hv.trans ((hreach_inl v w).trans hw)

theorem extendedHittingTime_ne_top {V : Type*} [Fintype V] [Nontrivial V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {G : SimpleGraph V} (hG : G.Connected)
    (s₁ s₂ : WalkState G) :
    (nonAtomicWalkKernel G).meanHittingTime s₁ s₂ ≠ ⊤ := by
  classical
  have : Kernel.IsIrreducible Measure.count (nonAtomicWalkKernel G) :=
    isIrreducible_nonAtomicWalkKernel hG
  exact (nonAtomicWalkKernel G).meanHittingTime_ne_top_of_isIrreducible s₁ s₂

/-- Expected hitting time `H(x, y)` in the original graph `G`. -/
@[expose] noncomputable def origHittingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x y : V) : ℝ :=
  (G.randomWalkKernel.meanHittingTime x y).toReal

theorem origHittingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x y : V) :
    origHittingTime G x y = (G.randomWalkKernel.meanHittingTime x y).toReal := rfl

@[simp]
theorem origHittingTime_self {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x : V) : origHittingTime G x x = 0 := by
  simp [origHittingTime]

theorem origHittingTime_nonneg {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (x y : V) : 0 ≤ origHittingTime G x y :=
  ENNReal.toReal_nonneg

/-- Extended expected hitting time `H̃(s₁, s₂)` in `V ∪ S_intm`. -/
@[expose] noncomputable def extendedHittingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s₁ s₂ : WalkState G) : ℝ :=
  ((nonAtomicWalkKernel G).meanHittingTime s₁ s₂).toReal

theorem extendedHittingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s₁ s₂ : WalkState G) :
    extendedHittingTime G s₁ s₂ = ((nonAtomicWalkKernel G).meanHittingTime s₁ s₂).toReal := rfl

@[simp]
theorem extendedHittingTime_self {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s : WalkState G) :
    extendedHittingTime G s s = 0 := by
  simp [extendedHittingTime]

theorem extendedHittingTime_nonneg {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s₁ s₂ : WalkState G) :
    0 ≤ extendedHittingTime G s₁ s₂ :=
  ENNReal.toReal_nonneg

private noncomputable def twoAgentWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Strategy G) (c c' : Config G) : ℝ≥0∞ :=
  let _ := Classical.decEq V
  ENNReal.ofReal (S.1 c) * (if c'.2 = c.2 then stepPMF G c.1 c'.1 else 0) +
    ENNReal.ofReal (1 - S.1 c) * (if c'.1 = c.1 then stepPMF G c.2 c'.2 else 0)

private lemma hasSum_twoAgentWeight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Strategy G) (c : Config G) :
    HasSum (twoAgentWeight G S c) 1 := by
  classical
  have hsum : ∑ c' : Config G, twoAgentWeight G S c c' = 1 := by
    simp only [twoAgentWeight, Finset.sum_add_distrib]
    have hstep_sum : ∀ s : WalkState G, ∑ i : WalkState G, stepPMF G s i = 1 :=
      fun s ↦ (hasSum_fintype _).unique (hasSum_stepWeight G s)
    have h1 :
        ∑ c' : Config G, ENNReal.ofReal (S.1 c) * (if c'.2 = c.2 then stepPMF G c.1 c'.1 else 0) =
          ENNReal.ofReal (S.1 c) := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
        hstep_sum, mul_one]
    have h2 :
        ∑ c' : Config G,
          ENNReal.ofReal (1 - S.1 c) * (if c'.1 = c.1 then stepPMF G c.2 c'.2 else 0) =
          ENNReal.ofReal (1 - S.1 c) := by
      rw [Fintype.sum_prod_type_right]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
        hstep_sum, mul_one]
    rw [h1, h2, ← ENNReal.ofReal_add (S.2 c).1 (sub_nonneg.mpr (S.2 c).2),
      add_sub_cancel, ENNReal.ofReal_one]
  rw [← hsum]
  exact hasSum_fintype _

/-- Single-step joint transition distribution of the two agents under strategy `S`. -/
noncomputable def twoAgentStepPMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Strategy G) (c : Config G) : PMF (Config G) :=
  ⟨twoAgentWeight G S c, hasSum_twoAgentWeight G S c⟩

/-- Two-agent Markov transition kernel on `𝒞 = (V ∪ S_intm)^2` under strategy `S`. -/
@[expose] noncomputable def twoAgentKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) :
    Kernel (Config G) (Config G) :=
  Kernel.ofPMF (twoAgentStepPMF G S)

theorem twoAgentKernel_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) :
    twoAgentKernel G S = Kernel.ofPMF (twoAgentStepPMF G S) := rfl

instance instIsMarkovKernelTwoAgentKernel {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) :
    IsMarkovKernel (twoAgentKernel G S) := by
  rw [twoAgentKernel_def]
  infer_instance

theorem twoAgentKernel_apply_singleton {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) (c c' : Config G) :
    twoAgentKernel G S c {c'} = twoAgentStepPMF G S c c' :=
  Kernel.ofPMF_apply_singleton (twoAgentStepPMF G S) c c'

theorem twoAgentKernel_apply_singleton_eq {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) (c c' : Config G) :
    twoAgentKernel G S c {c'} =
      ENNReal.ofReal (S.1 c) *
        (@ite ℝ≥0∞ (c'.2 = c.2) (Classical.propDecidable _) (stepPMF G c.1 c'.1) 0) +
      ENNReal.ofReal (1 - S.1 c) *
        (@ite ℝ≥0∞ (c'.1 = c.1) (Classical.propDecidable _) (stepPMF G c.2 c'.2) 0) := by
  classical
  rw [twoAgentKernel_apply_singleton]
  change twoAgentWeight G S c c' = _
  simp [twoAgentWeight]

/-- Extended-real expected meeting time `M̃_S(c)` starting from configuration `c` under
strategy `S`. -/
@[expose] noncomputable def strategyMeetingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) (c : Config G) : ℝ≥0∞ :=
  (twoAgentKernel G S).meanSetHittingTime {c' : Config G | IsMeeting G c'} c

theorem strategyMeetingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) (c : Config G) :
    strategyMeetingTime G S c =
      (twoAgentKernel G S).meanSetHittingTime {c' : Config G | IsMeeting G c'} c := rfl

/-- Real-valued expected meeting time `M̃_S(s₁, s₂)` under strategy `S`. -/
@[expose] noncomputable def strategyMeetingTimeReal {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G)
    (s₁ s₂ : WalkState G) : ℝ :=
  (strategyMeetingTime G S (s₁, s₂)).toReal

theorem strategyMeetingTimeReal_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G)
    (s₁ s₂ : WalkState G) :
    strategyMeetingTimeReal G S s₁ s₂ = (strategyMeetingTime G S (s₁, s₂)).toReal := rfl

/-- Worst-case adversarial meeting time `M̃_G(s₁, s₂) = sup_S M̃_S(s₁, s₂)` over all strategies
`S`. -/
@[expose] noncomputable def worstMeetingTime {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s₁ s₂ : WalkState G) : ℝ :=
  sSup (Set.range fun S : Strategy G ↦ strategyMeetingTimeReal G S s₁ s₂)

theorem worstMeetingTime_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (s₁ s₂ : WalkState G) :
    worstMeetingTime G s₁ s₂ =
      sSup (Set.range fun S : Strategy G ↦ strategyMeetingTimeReal G S s₁ s₂) := rfl

/-- An adversarial scheduler strategy `S` is optimal if for every pair of initial states
`(s₁, s₂)`, its expected meeting time `M̃_S(s₁, s₂)` equals `M̃_G(s₁, s₂)`. -/
@[expose] def IsOptimal {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) : Prop :=
  ∀ s₁ s₂ : WalkState G, worstMeetingTime G s₁ s₂ = strategyMeetingTimeReal G S s₁ s₂

theorem isOptimal_def {V : Type*} [Fintype V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (S : Strategy G) :
    IsOptimal G S ↔
      ∀ s₁ s₂ : WalkState G, worstMeetingTime G s₁ s₂ = strategyMeetingTimeReal G S s₁ s₂ :=
  Iff.rfl

end KernelsAndHittingTimes

end Papers.arxiv_2305_11590
