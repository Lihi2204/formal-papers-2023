module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12269.Discrete
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimePrimitives
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# `(0,1,1,0)-pm` Problem Definition and Elementary Popularity Tools

This module defines the discrete problem $\textsc{(0,1,1,0)-pm}$ (`PM0110Instance`, `encPM0110`,
`PM0110Instance.Valid`, `PM0110`) invoked in Section 6 (`main.tex:561`) of `arXiv:2310.12269`,
along with self-contained popularity criteria on finite strict-acceptability bipartite instances:

* `PrefInstance.isPopular_of_dual_witness`: dual certificate sufficiency for standard popularity;
* `PrefInstance.no_unmatched_pair`: no popular matching leaves both endpoints of an edge unmatched;
* `PrefInstance.not_isPopular_of_altPathU` and `PrefInstance.not_isPopular_of_altPathW`: alternating
  path dominating-matching refutations of arbitrary even length $2(n+1)$ starting at an unmatched
  agent on side $U$ or side $W$, together with their length-$1,2,3,4$ specializations.

## Main definitions

* `Papers.arxiv_2310_12269.PM0110Instance`, `Papers.arxiv_2310_12269.encPM0110`,
  `Papers.arxiv_2310_12269.PM0110Instance.Valid`, `Papers.arxiv_2310_12269.PM0110`:
  formal encodable formulation of $\textsc{(0,1,1,0)-pm}$ (`main.tex:561`).
* `Papers.arxiv_2310_12269.noPM0110Instance`: a 6-vertex valid no-instance of `PM0110`.
* `Papers.arxiv_2310_12269.PrefInstance.swapSides`: side-reversing duality $U \leftrightarrow W$.

## Main results

* `Papers.arxiv_2310_12269.PrefInstance.isPopular_of_dual_witness`: dual witness sufficiency.
* `Papers.arxiv_2310_12269.PrefInstance.not_isPopular_of_altPathU`,
  `Papers.arxiv_2310_12269.PrefInstance.not_isPopular_of_altPathW`: general alternating-path
  refutation lemmas.
* `Papers.arxiv_2310_12269.noPM0110Instance_valid`,
  `Papers.arxiv_2310_12269.noPM0110Instance_notMem`.
-/

open Finset Turing.MultiTapeTM

namespace Papers.arxiv_2310_12269

public section

/-! ### Formal problem definition of `(0,1,1,0)-pm` (`main.tex:561`) -/

/-- An instance of $\textsc{(0,1,1,0)-pm}$ (`main.tex:561`): a discrete bipartite preference
instance with distinguished forbidden edge $(x, y)$ ($x \in U$, $y \in W$), unique other neighbor
$z \in U$ of $y$, and forced vertex $t \in U$ ($t \ne x$; automatically $t \ne y$ across sides). -/
@[ext]
structure PM0110Instance where
  /-- Underlying discrete bipartite preference instance. -/
  inst : DiscretePrefInstance
  /-- Forbidden edge $U$-endpoint $x$ (a leaf adjacent only to $y$). -/
  x : ℕ
  /-- Forbidden edge $W$-endpoint $y$ (adjacent only to $z$ and $x$). -/
  y : ℕ
  /-- Unique other neighbor $z \in U$ of $y$ (mutually top-ranked with $y$). -/
  z : ℕ
  /-- Forced vertex $t \in U$ ($t \ne x$). -/
  t : ℕ
  deriving DecidableEq, Inhabited

/-- Tuple encoding underlying `encPM0110`. -/
abbrev encPM0110Tuple :
    (DiscretePrefInstance × DiscreteEdge) ↪ List Bool :=
  encPair encDiscretePrefInstance encDiscreteEdge

/-- Injective bitstring encoding of `PM0110Instance`. -/
@[expose] def encPM0110 : PM0110Instance ↪ List Bool :=
  ⟨fun P => encPM0110Tuple (P.inst, P.x, P.y, P.z, P.t), fun P₁ P₂ h => by
    have h' := encPM0110Tuple.injective h
    rcases P₁ with ⟨i1, x1, y1, z1, t1⟩
    rcases P₂ with ⟨i2, x2, y2, z2, t2⟩
    simp only [Prod.mk.injEq] at h'
    rw [h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1, h'.2.2.2.2]⟩

/-- Unpacking a `PM0110Instance` into its encoded tuple is polynomial-time. -/
theorem computableInPolyTime_pm0110ToTuple :
    ComputableInPolyTime (fun P : PM0110Instance => (P.inst, P.x, P.y, P.z, P.t))
      encPM0110 encPM0110Tuple :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Packing a tuple into a `PM0110Instance` is polynomial-time. -/
theorem computableInPolyTime_pm0110OfTuple :
    ComputableInPolyTime
      (fun q : DiscretePrefInstance × ℕ × ℕ × ℕ × ℕ =>
        PM0110Instance.mk q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      encPM0110Tuple encPM0110 :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting `PM0110Instance.inst` is polynomial-time. -/
theorem computableInPolyTime_pm0110_inst {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => (f a).inst) encIn encDiscretePrefInstance :=
  ComputableInPolyTime.fst' (computableInPolyTime_pm0110ToTuple.comp' hf)

private lemma computableInPolyTime_pm0110_quad {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => ((f a).x, (f a).y, (f a).z, (f a).t)) encIn
      (encPair encNat (encPair encNat (encPair encNat encNat))) :=
  ComputableInPolyTime.snd' (computableInPolyTime_pm0110ToTuple.comp' hf)

/-- Projecting `PM0110Instance.x` is polynomial-time. -/
theorem computableInPolyTime_pm0110_x {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => (f a).x) encIn encNat :=
  ComputableInPolyTime.fst' (computableInPolyTime_pm0110_quad hf)

/-- Projecting `PM0110Instance.y` is polynomial-time. -/
theorem computableInPolyTime_pm0110_y {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => (f a).y) encIn encNat :=
  ComputableInPolyTime.fst' (ComputableInPolyTime.snd' (computableInPolyTime_pm0110_quad hf))

/-- Projecting `PM0110Instance.z` is polynomial-time. -/
theorem computableInPolyTime_pm0110_z {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => (f a).z) encIn encNat :=
  ComputableInPolyTime.fst'
    (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (computableInPolyTime_pm0110_quad hf)))

/-- Projecting `PM0110Instance.t` is polynomial-time. -/
theorem computableInPolyTime_pm0110_t {α : Type} {encIn : α ↪ List Bool}
    {f : α → PM0110Instance} (hf : ComputableInPolyTime f encIn encPM0110) :
    ComputableInPolyTime (fun a => (f a).t) encIn encNat :=
  ComputableInPolyTime.snd'
    (ComputableInPolyTime.snd' (ComputableInPolyTime.snd' (computableInPolyTime_pm0110_quad hf)))

/-- Constructing a `PM0110Instance` from a polynomial-time instance and coordinate 4-tuple is
polynomial-time. -/
theorem computableInPolyTime_pm0110_mk {α : Type} {encIn : α ↪ List Bool}
    {fI : α → DiscretePrefInstance} {fc : α → DiscreteEdge}
    (hI : ComputableInPolyTime fI encIn encDiscretePrefInstance)
    (hc : ComputableInPolyTime fc encIn encDiscreteEdge) :
    ComputableInPolyTime
      (fun a => PM0110Instance.mk (fI a) (fc a).1 (fc a).2.1 (fc a).2.2.1 (fc a).2.2.2)
      encIn encPM0110 := by
  have h1 : ComputableInPolyTime (fun a => (fI a, fc a)) encIn encPM0110Tuple :=
    hI.prod hc
  have h2 := h1.trans computableInPolyTime_pm0110OfTuple
  exact h2

/-- Structural preconditions of $\textsc{(0,1,1,0)-pm}$ (`main.tex:561`): simple bipartite graph
with strict preferences, distinguished vertices $x, z, t \in U$ and $y \in W$ with $x \ne z$,
$t \ne x$, forbidden edge $(x, y)$, edge $(z, y)$, $x$ a leaf adjacent only to $y$, $y$ adjacent
only to $z$ and $x$, and $y, z$ each other's strict top-ranked agents. -/
structure PM0110Instance.Valid (P : PM0110Instance) : Prop where
  /-- The graph is simple (no parallel edges). -/
  simple : P.inst.Simple
  /-- Preferences are strict on both sides. -/
  strict : P.inst.StrictPrefs
  /-- $x$ is a valid $U$-agent. -/
  hx : P.x < P.inst.nU
  /-- $y$ is a valid $W$-agent. -/
  hy : P.y < P.inst.nW
  /-- $z$ is a valid $U$-agent. -/
  hz : P.z < P.inst.nU
  /-- $t$ is a valid $U$-agent. -/
  ht : P.t < P.inst.nU
  /-- $x \ne z$. -/
  x_ne_z : P.x ≠ P.z
  /-- $t \ne x$ (and $t \ne y$ since $t \in U$, $y \in W$). -/
  t_ne_x : P.t ≠ P.x
  /-- Edge $(x, y)$ exists. -/
  exists_xy : ∃ e : P.inst.Edge,
    P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hx⟩ ∧
    P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hy⟩
  /-- Edge $(z, y)$ exists. -/
  exists_zy : ∃ e : P.inst.Edge,
    P.inst.toPrefInstance.graph.uEnd e = ⟨P.z, hz⟩ ∧
    P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hy⟩
  /-- $x$ is a leaf adjacent only to $y$. -/
  x_leaf : ∀ e : P.inst.Edge,
    P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hx⟩ →
    P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hy⟩
  /-- $y$ has only neighbors $z$ and $x$. -/
  y_deg2 : ∀ e : P.inst.Edge,
    P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hy⟩ →
    P.inst.toPrefInstance.graph.uEnd e = ⟨P.z, hz⟩ ∨
    P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hx⟩
  /-- $y$ strictly prefers $z$ over $x$. -/
  y_prefers_z : ∀ e₁ e₂ : P.inst.Edge,
    P.inst.toPrefInstance.graph.uEnd e₁ = ⟨P.x, hx⟩ →
    P.inst.toPrefInstance.graph.wEnd e₁ = ⟨P.y, hy⟩ →
    P.inst.toPrefInstance.graph.uEnd e₂ = ⟨P.z, hz⟩ →
    P.inst.toPrefInstance.graph.wEnd e₂ = ⟨P.y, hy⟩ →
    P.inst.toPrefInstance.valW e₁ < P.inst.toPrefInstance.valW e₂
  /-- $z$ strictly prefers $y$ over every other neighbor. -/
  z_prefers_y : ∀ e₁ e₂ : P.inst.Edge,
    P.inst.toPrefInstance.graph.uEnd e₁ = ⟨P.z, hz⟩ →
    P.inst.toPrefInstance.graph.wEnd e₁ ≠ ⟨P.y, hy⟩ →
    P.inst.toPrefInstance.graph.uEnd e₂ = ⟨P.z, hz⟩ →
    P.inst.toPrefInstance.graph.wEnd e₂ = ⟨P.y, hy⟩ →
    P.inst.toPrefInstance.valU e₁ < P.inst.toPrefInstance.valU e₂

/-- The formal decision problem $\textsc{(0,1,1,0)-pm}$ (`main.tex:561`): valid strict instances
admitting a popular matching avoiding $(x, y)$ and covering $t$. -/
@[expose] def PM0110 : Set PM0110Instance :=
  { P | ∃ hV : P.Valid, ∃ M : Finset P.inst.Edge,
    P.inst.toPrefInstance.IsPopular M ∧
    (∀ e ∈ M, ¬ (P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hV.hx⟩ ∧
      P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hV.hy⟩)) ∧
    P.inst.toPrefInstance.graph.MatchedU M ⟨P.t, hV.ht⟩ }

theorem mem_pm0110_iff {P : PM0110Instance} :
    P ∈ PM0110 ↔ ∃ hV : P.Valid, ∃ M : Finset P.inst.Edge,
      P.inst.toPrefInstance.IsPopular M ∧
      (∀ e ∈ M, ¬ (P.inst.toPrefInstance.graph.uEnd e = ⟨P.x, hV.hx⟩ ∧
        P.inst.toPrefInstance.graph.wEnd e = ⟨P.y, hV.hy⟩)) ∧
      P.inst.toPrefInstance.graph.MatchedU M ⟨P.t, hV.ht⟩ := Iff.rfl

/-! ### Side-swapping duality and elementary popularity tools -/

namespace PrefInstance

variable {U W E : Type*}

/-- Sign comparison of two real preference scores (`1` if `a > b`, `-1` if `a < b`, `0` if eq). -/
noncomputable def prefSign (a b : ℝ) : ℤ := by
  classical
  exact if a > b then 1 else if a < b then -1 else 0

theorem prefSign_of_gt {a b : ℝ} (h : b < a) : prefSign a b = 1 := by
  classical
  unfold prefSign
  simp [h]

theorem prefSign_of_lt {a b : ℝ} (h : a < b) : prefSign a b = -1 := by
  classical
  unfold prefSign
  have hnot : ¬ b < a := not_lt_of_gt h
  simp [h, hnot]

theorem prefSign_self (a : ℝ) : prefSign a a = 0 := by
  classical
  unfold prefSign
  simp

theorem voteU_eq_prefSign (I : PrefInstance U W E) (M N : Finset E) (u : U) :
    I.voteU M N u =
      prefSign (I.valOptU u (I.graph.partnerU M u)) (I.valOptU u (I.graph.partnerU N u)) := by
  rcases lt_trichotomy (I.valOptU u (I.graph.partnerU M u))
      (I.valOptU u (I.graph.partnerU N u)) with hlt | heq | hgt
  · rw [I.voteU_eq_neg_one hlt, prefSign_of_lt hlt]
  · rw [I.voteU_eq_zero_of_val_eq heq, heq, prefSign_self]
  · rw [I.voteU_eq_one hgt, prefSign_of_gt hgt]

theorem voteW_eq_prefSign (I : PrefInstance U W E) (M N : Finset E) (w : W) :
    I.voteW M N w =
      prefSign (I.valOptW w (I.graph.partnerW M w)) (I.valOptW w (I.graph.partnerW N w)) := by
  rcases lt_trichotomy (I.valOptW w (I.graph.partnerW M w))
      (I.valOptW w (I.graph.partnerW N w)) with hlt | heq | hgt
  · rw [I.voteW_eq_neg_one hlt, prefSign_of_lt hlt]
  · rw [I.voteW_eq_zero_of_val_eq heq, heq, prefSign_self]
  · rw [I.voteW_eq_one hgt, prefSign_of_gt hgt]

/-- Side-swapped instance exchanging $U$ and $W$. -/
def swapSides (I : PrefInstance U W E) : PrefInstance W U E where
  graph := { uEnd := I.graph.wEnd, wEnd := I.graph.uEnd }
  valU := I.valW
  valW := I.valU
  emptyU := I.emptyW
  emptyW := I.emptyU
  valU_nonneg := I.valW_nonneg
  valW_nonneg := I.valU_nonneg
  emptyU_nonpos := I.emptyW_nonpos
  emptyW_nonpos := I.emptyU_nonpos

theorem swapSides_strictAcceptable {I : PrefInstance U W E} (hSA : I.StrictAcceptable) :
    I.swapSides.StrictAcceptable :=
  ⟨hSA.w_lt, hSA.u_lt⟩

theorem swapSides_isMatching_iff (I : PrefInstance U W E) (M : Finset E) :
    I.swapSides.graph.IsMatching M ↔ I.graph.IsMatching M :=
  ⟨fun h => ⟨h.wEnd_inj, h.uEnd_inj⟩, fun h => ⟨h.wEnd_inj, h.uEnd_inj⟩⟩

theorem swapSides_matchedU_iff (I : PrefInstance U W E) (M : Finset E) (w : W) :
    I.swapSides.graph.MatchedU M w ↔ I.graph.MatchedW M w := by
  rw [BipartiteGraph.matchedU_iff, BipartiteGraph.matchedW_iff]
  rfl

theorem swapSides_matchedW_iff (I : PrefInstance U W E) (M : Finset E) (u : U) :
    I.swapSides.graph.MatchedW M u ↔ I.graph.MatchedU M u := by
  rw [BipartiteGraph.matchedW_iff, BipartiteGraph.matchedU_iff]
  rfl

private theorem swapSides_partnerU (I : PrefInstance U W E) {M : Finset E}
    (hM : I.graph.IsMatching M) (w : W) :
    I.swapSides.graph.partnerU M w = I.graph.partnerW M w := by
  have hMs : I.swapSides.graph.IsMatching M := (I.swapSides_isMatching_iff M).2 hM
  cases hp : I.graph.partnerW M w with
  | none =>
    rw [I.swapSides.graph.partnerU_eq_none_iff, swapSides_matchedU_iff]
    exact (I.graph.partnerW_eq_none_iff).1 hp
  | some e =>
    have ⟨heM, hew⟩ := (I.graph.partnerW_eq_some_iff hM).1 hp
    exact (I.swapSides.graph.partnerU_eq_some_iff hMs).2 ⟨heM, hew⟩

private theorem swapSides_partnerW (I : PrefInstance U W E) {M : Finset E}
    (hM : I.graph.IsMatching M) (u : U) :
    I.swapSides.graph.partnerW M u = I.graph.partnerU M u := by
  have hMs : I.swapSides.graph.IsMatching M := (I.swapSides_isMatching_iff M).2 hM
  cases hp : I.graph.partnerU M u with
  | none =>
    rw [I.swapSides.graph.partnerW_eq_none_iff, swapSides_matchedW_iff]
    exact (I.graph.partnerU_eq_none_iff).1 hp
  | some e =>
    have ⟨heM, heu⟩ := (I.graph.partnerU_eq_some_iff hM).1 hp
    exact (I.swapSides.graph.partnerW_eq_some_iff hMs).2 ⟨heM, heu⟩

theorem swapSides_deltaVote [Fintype U] [Fintype W] (I : PrefInstance U W E)
    {M N : Finset E} (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) :
    I.swapSides.deltaVote M N = I.deltaVote M N := by
  rw [deltaVote_eq_sum_add, deltaVote_eq_sum_add, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun u _ => ?_
    rw [voteW_eq_prefSign, voteU_eq_prefSign, I.swapSides_partnerW hM u,
      I.swapSides_partnerW hN u]
    cases I.graph.partnerU M u <;> cases I.graph.partnerU N u <;>
      simp only [valOptW_none, valOptW_some, valOptU_none, valOptU_some] <;> rfl
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [voteU_eq_prefSign, voteW_eq_prefSign, I.swapSides_partnerU hM w,
      I.swapSides_partnerU hN w]
    cases I.graph.partnerW M w <;> cases I.graph.partnerW N w <;>
      simp only [valOptU_none, valOptU_some, valOptW_none, valOptW_some] <;> rfl

theorem swapSides_isPopular_iff [Fintype U] [Fintype W] (I : PrefInstance U W E) (M : Finset E) :
    I.swapSides.IsPopular M ↔ I.IsPopular M := by
  constructor
  · intro h
    have hM : I.graph.IsMatching M := (I.swapSides_isMatching_iff M).1 h.isMatching
    refine ⟨hM, fun N hN => ?_⟩
    rw [← I.swapSides_deltaVote hM hN]
    exact h.delta_nonneg N ((I.swapSides_isMatching_iff N).2 hN)
  · intro h
    have hMs : I.swapSides.graph.IsMatching M := (I.swapSides_isMatching_iff M).2 h.isMatching
    refine ⟨hMs, fun N hN => ?_⟩
    have hN' := (I.swapSides_isMatching_iff N).1 hN
    rw [I.swapSides_deltaVote h.isMatching hN']
    exact h.delta_nonneg N hN'

/-! ### Dual witness sufficiency for standard popularity -/

/-- Vote of `uEnd e` for matching `M` over edge `e`. -/
noncomputable def voteEdgeU (I : PrefInstance U W E) (M : Finset E) (e : E) : ℤ :=
  prefSign (I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e))) (I.valU e)

/-- Vote of `wEnd e` for matching `M` over edge `e`. -/
noncomputable def voteEdgeW (I : PrefInstance U W E) (M : Finset E) (e : E) : ℤ :=
  prefSign (I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e))) (I.valW e)

/-- Characterization of `voteEdgeU` via `prefSign`. -/
theorem voteEdgeU_eq_prefSign (I : PrefInstance U W E) (M : Finset E) (e : E) :
    I.voteEdgeU M e =
      prefSign (I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e))) (I.valU e) := by
  unfold voteEdgeU; rfl

/-- Characterization of `voteEdgeW` via `prefSign`. -/
theorem voteEdgeW_eq_prefSign (I : PrefInstance U W E) (M : Finset E) (e : E) :
    I.voteEdgeW M e =
      prefSign (I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e))) (I.valW e) := by
  unfold voteEdgeW; rfl

private lemma sum_over_matchedU [Fintype U] [DecidableEq U]
    (G : BipartiteGraph U W E) {M : Finset E} (hM : G.IsMatching M) (f : U → ℤ) :
    ∑ u : U, f u =
      (∑ e ∈ M, f (G.uEnd e)) +
        ∑ u ∈ Finset.univ \ M.image G.uEnd, f u := by
  have hpart :
      ∑ u : U, f u =
        (∑ u ∈ M.image G.uEnd, f u) +
          ∑ u ∈ Finset.univ \ M.image G.uEnd, f u := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have : M.image G.uEnd ∪ (Finset.univ \ M.image G.uEnd) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [this]
  rw [hpart]
  congr 1
  rw [Finset.sum_image]
  intro e₁ h₁ e₂ h₂ heq
  exact hM.uEnd_inj e₁ h₁ e₂ h₂ heq

private lemma sum_over_matchedW [Fintype W] [DecidableEq W]
    (G : BipartiteGraph U W E) {M : Finset E} (hM : G.IsMatching M) (g : W → ℤ) :
    ∑ w : W, g w =
      (∑ e ∈ M, g (G.wEnd e)) +
        ∑ w ∈ Finset.univ \ M.image G.wEnd, g w := by
  have hpart :
      ∑ w : W, g w =
        (∑ w ∈ M.image G.wEnd, g w) +
          ∑ w ∈ Finset.univ \ M.image G.wEnd, g w := by
    rw [← Finset.sum_union Finset.disjoint_sdiff]
    have : M.image G.wEnd ∪ (Finset.univ \ M.image G.wEnd) = Finset.univ :=
      Finset.union_sdiff_of_subset (Finset.subset_univ _)
    rw [this]
  rw [hpart]
  congr 1
  rw [Finset.sum_image]
  intro e₁ h₁ e₂ h₂ heq
  exact hM.wEnd_inj e₁ h₁ e₂ h₂ heq

/-- **Dual certificate sufficiency for standard popularity**: if there exist potentials
$\alpha : U \to \mathbb{Z}_{\ge -1}$ and $\beta : W \to \mathbb{Z}_{\ge -1}$ vanishing on
$M$-unmatched vertices, summing to $0$ on every edge of $M$, and satisfying
$\alpha(u) + \beta(w) + \mathrm{vote}_u(M, \{e\}) + \mathrm{vote}_w(M, \{e\}) \ge 0$ on every
edge $e = (u, w)$, then $M$ is popular. -/
theorem isPopular_of_dual_witness [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hM : I.graph.IsMatching M)
    (α : U → ℤ) (β : W → ℤ)
    (hα_lb : ∀ u, -1 ≤ α u) (hβ_lb : ∀ w, -1 ≤ β w)
    (hα_unm : ∀ u, ¬I.graph.MatchedU M u → α u = 0)
    (hβ_unm : ∀ w, ¬I.graph.MatchedW M w → β w = 0)
    (hM_zero : ∀ e ∈ M, α (I.graph.uEnd e) + β (I.graph.wEnd e) = 0)
    (hEdge : ∀ e : E,
      0 ≤ α (I.graph.uEnd e) + β (I.graph.wEnd e) + I.voteEdgeU M e + I.voteEdgeW M e) :
    I.IsPopular M := by
  classical
  refine ⟨hM, fun N hN => ?_⟩
  have hPotZero : (∑ u : U, α u) + (∑ w : W, β w) = 0 := by
    rw [sum_over_matchedU I.graph hM α, sum_over_matchedW I.graph hM β]
    have hU0 : ∑ u ∈ Finset.univ \ M.image I.graph.uEnd, α u = 0 := by
      refine Finset.sum_eq_zero fun u hu => hα_unm u ?_
      rw [BipartiteGraph.matchedU_iff]
      rintro ⟨e, heM, heu⟩
      exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_image.2 ⟨e, heM, heu⟩)
    have hW0 : ∑ w ∈ Finset.univ \ M.image I.graph.wEnd, β w = 0 := by
      refine Finset.sum_eq_zero fun w hw => hβ_unm w ?_
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨e, heM, hew⟩
      exact (Finset.mem_sdiff.1 hw).2 (Finset.mem_image.2 ⟨e, heM, hew⟩)
    rw [hU0, hW0, add_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero hM_zero
  have hShift :
      I.deltaVote M N =
        (∑ u : U, (I.voteU M N u + α u)) + (∑ w : W, (I.voteW M N w + β w)) := by
    rw [deltaVote_eq_sum_add, Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith
  rw [hShift, sum_over_matchedU I.graph hN (fun u => I.voteU M N u + α u),
    sum_over_matchedW I.graph hN (fun w => I.voteW M N w + β w)]
  have hEdgesNonneg :
      0 ≤ (∑ e ∈ N, (I.voteU M N (I.graph.uEnd e) + α (I.graph.uEnd e))) +
          (∑ e ∈ N, (I.voteW M N (I.graph.wEnd e) + β (I.graph.wEnd e))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun e heN => ?_
    have hpU : I.graph.partnerU N (I.graph.uEnd e) = some e :=
      (I.graph.partnerU_eq_some_iff hN).2 ⟨heN, rfl⟩
    have hpW : I.graph.partnerW N (I.graph.wEnd e) = some e :=
      (I.graph.partnerW_eq_some_iff hN).2 ⟨heN, rfl⟩
    have hvU : I.voteU M N (I.graph.uEnd e) = I.voteEdgeU M e := by
      rw [voteU_eq_prefSign, hpU, valOptU_some]; rfl
    have hvW : I.voteW M N (I.graph.wEnd e) = I.voteEdgeW M e := by
      rw [voteW_eq_prefSign, hpW, valOptW_some]; rfl
    rw [hvU, hvW]
    linarith [hEdge e]
  have hUnmU :
      0 ≤ ∑ u ∈ Finset.univ \ N.image I.graph.uEnd, (I.voteU M N u + α u) := by
    refine Finset.sum_nonneg fun u hu => ?_
    have hunmN : ¬I.graph.MatchedU N u := by
      rw [BipartiteGraph.matchedU_iff]
      rintro ⟨e, heN, heu⟩
      exact (Finset.mem_sdiff.1 hu).2 (Finset.mem_image.2 ⟨e, heN, heu⟩)
    have hpN : I.graph.partnerU N u = none := (I.graph.partnerU_eq_none_iff).2 hunmN
    rw [voteU_eq_prefSign, hpN, valOptU_none]
    cases hpM : I.graph.partnerU M u with
    | none =>
      have hunmM : ¬I.graph.MatchedU M u := (I.graph.partnerU_eq_none_iff).1 hpM
      rw [valOptU_none, prefSign_self, hα_unm u hunmM]
      norm_num
    | some e =>
      have ⟨_, heu⟩ := (I.graph.partnerU_eq_some_iff hM).1 hpM
      rw [valOptU_some, prefSign_of_gt (heu ▸ hSA.u_lt e)]
      linarith [hα_lb u]
  have hUnmW :
      0 ≤ ∑ w ∈ Finset.univ \ N.image I.graph.wEnd, (I.voteW M N w + β w) := by
    refine Finset.sum_nonneg fun w hw => ?_
    have hunmN : ¬I.graph.MatchedW N w := by
      rw [BipartiteGraph.matchedW_iff]
      rintro ⟨e, heN, hew⟩
      exact (Finset.mem_sdiff.1 hw).2 (Finset.mem_image.2 ⟨e, heN, hew⟩)
    have hpN : I.graph.partnerW N w = none := (I.graph.partnerW_eq_none_iff).2 hunmN
    rw [voteW_eq_prefSign, hpN, valOptW_none]
    cases hpM : I.graph.partnerW M w with
    | none =>
      have hunmM : ¬I.graph.MatchedW M w := (I.graph.partnerW_eq_none_iff).1 hpM
      rw [valOptW_none, prefSign_self, hβ_unm w hunmM]
      norm_num
    | some e =>
      have ⟨_, hew⟩ := (I.graph.partnerW_eq_some_iff hM).1 hpM
      rw [valOptW_some, prefSign_of_gt (hew ▸ hSA.w_lt e)]
      linarith [hβ_lb w]
  linarith

/-! ### Unmatched-edge and alternating-path refutation lemmas -/

/-- No popular matching under strict acceptability can leave both endpoints of an edge unmatched. -/
theorem no_unmatched_pair [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M) (e : E)
    (hu : ¬I.graph.MatchedU M (I.graph.uEnd e))
    (hw : ¬I.graph.MatchedW M (I.graph.wEnd e)) : False := by
  classical
  let N := insert e M
  have hN : I.graph.IsMatching N := by
    constructor
    · intro e₁ h₁ e₂ h₂ heq
      rcases mem_insert.1 h₁ with rfl | h₁' <;> rcases mem_insert.1 h₂ with rfl | h₂'
      · rfl
      · exact absurd (BipartiteGraph.matchedU_iff.2 ⟨e₂, h₂', heq.symm⟩) hu
      · exact absurd (BipartiteGraph.matchedU_iff.2 ⟨e₁, h₁', heq⟩) hu
      · exact hPop.isMatching.uEnd_inj e₁ h₁' e₂ h₂' heq
    · intro e₁ h₁ e₂ h₂ heq
      rcases mem_insert.1 h₁ with rfl | h₁' <;> rcases mem_insert.1 h₂ with rfl | h₂'
      · rfl
      · exact absurd (BipartiteGraph.matchedW_iff.2 ⟨e₂, h₂', heq.symm⟩) hw
      · exact absurd (BipartiteGraph.matchedW_iff.2 ⟨e₁, h₁', heq⟩) hw
      · exact hPop.isMatching.wEnd_inj e₁ h₁' e₂ h₂' heq
  have hsumU : ∑ u : U, I.voteU M N u = -1 := by
    rw [Finset.sum_eq_single (I.graph.uEnd e)]
    · rw [voteU_eq_prefSign,
        (I.graph.partnerU_eq_none_iff).2 hu,
        (I.graph.partnerU_eq_some_iff hN).2 ⟨mem_insert_self e M, rfl⟩,
        valOptU_none, valOptU_some, prefSign_of_lt (hSA.u_lt e)]
    · intro u _ hne
      have hp : I.graph.partnerU N u = I.graph.partnerU M u := by
        cases hm : I.graph.partnerU M u with
        | none =>
          rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
          rintro ⟨e', he'N, he'u⟩
          rcases mem_insert.1 he'N with rfl | he'M
          · exact hne he'u.symm
          · exact (I.graph.partnerU_eq_none_iff.1 hm)
              (BipartiteGraph.matchedU_iff.2 ⟨e', he'M, he'u⟩)
        | some e' =>
          have ⟨he'M, he'u⟩ := (I.graph.partnerU_eq_some_iff hPop.isMatching).1 hm
          exact (I.graph.partnerU_eq_some_iff hN).2 ⟨mem_insert_of_mem he'M, he'u⟩
      rw [voteU_eq_prefSign, hp, prefSign_self]
    · intro h; exact absurd (mem_univ _) h
  have hsumW : ∑ w : W, I.voteW M N w = -1 := by
    rw [Finset.sum_eq_single (I.graph.wEnd e)]
    · rw [voteW_eq_prefSign,
        (I.graph.partnerW_eq_none_iff).2 hw,
        (I.graph.partnerW_eq_some_iff hN).2 ⟨mem_insert_self e M, rfl⟩,
        valOptW_none, valOptW_some, prefSign_of_lt (hSA.w_lt e)]
    · intro w _ hne
      have hp : I.graph.partnerW N w = I.graph.partnerW M w := by
        cases hm : I.graph.partnerW M w with
        | none =>
          rw [I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
          rintro ⟨e', he'N, he'w⟩
          rcases mem_insert.1 he'N with rfl | he'M
          · exact hne he'w.symm
          · exact (I.graph.partnerW_eq_none_iff.1 hm)
              (BipartiteGraph.matchedW_iff.2 ⟨e', he'M, he'w⟩)
        | some e' =>
          have ⟨he'M, he'w⟩ := (I.graph.partnerW_eq_some_iff hPop.isMatching).1 hm
          exact (I.graph.partnerW_eq_some_iff hN).2 ⟨mem_insert_of_mem he'M, he'w⟩
      rw [voteW_eq_prefSign, hp, prefSign_self]
    · intro h; exact absurd (mem_univ _) h
  have hdelta := hPop.delta_nonneg N hN
  rw [deltaVote_eq_sum_add, hsumU, hsumW] at hdelta
  linarith

/-- **General $U$-started alternating-path refutation**: for any $n \ge 0$ and alternating path
$u_0 \xrightarrow{f_0} w_0 \xleftarrow{e_0} u_1 \xrightarrow{f_1} \dots \xleftarrow{e_n} u_{n+1}$
with $u_0$ unmatched in $M$, distinct $u_0,\dots,u_{n+1}$, distinct $w_0,\dots,w_n$, and
$e_0,\dots,e_n \in M$, flipping along the path produces a matching $N$ with
$\Delta(M, N) = \sum_{j<n} \mathrm{sign}(p_{u_{j+1}}(e_j) - p_{u_{j+1}}(f_{j+1}))
+ \sum_{j \le n} \mathrm{sign}(p_{w_j}(e_j) - p_{w_j}(f_j))$.
If this sum is strictly negative, $M$ is not popular. -/
theorem not_isPopular_of_altPathU [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {n : ℕ} (u : Fin (n + 2) → U) (w : Fin (n + 1) → W)
    (e f : Fin (n + 1) → E)
    (hu_inj : Function.Injective u) (hw_inj : Function.Injective w)
    (hu0 : ¬I.graph.MatchedU M (u 0))
    (heM : ∀ j : Fin (n + 1), e j ∈ M)
    (heU : ∀ j : Fin (n + 1), I.graph.uEnd (e j) = u j.succ)
    (heW : ∀ j : Fin (n + 1), I.graph.wEnd (e j) = w j)
    (hfU : ∀ j : Fin (n + 1), I.graph.uEnd (f j) = u j.castSucc)
    (hfW : ∀ j : Fin (n + 1), I.graph.wEnd (f j) = w j)
    (hneg :
      (∑ j : Fin n, prefSign (I.valU (e j.castSucc)) (I.valU (f j.succ))) +
      (∑ j : Fin (n + 1), prefSign (I.valW (e j)) (I.valW (f j))) < 0) : False := by
  classical
  let Eset : Finset E := Finset.univ.image e
  let Fset : Finset E := Finset.univ.image f
  let N : Finset E := (M \ Eset) ∪ Fset
  have hM := hPop.isMatching
  have hN : I.graph.IsMatching N := by
    constructor
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases mem_union.1 hx₁ with hx₁' | hx₁' <;> rcases mem_union.1 hx₂ with hx₂' | hx₂'
      · exact hM.uEnd_inj x₁ (mem_sdiff.1 hx₁').1 x₂ (mem_sdiff.1 hx₂').1 heq
      · obtain ⟨hx₁M, hx₁notE⟩ := mem_sdiff.1 hx₁'
        obtain ⟨j, _, rfl⟩ := mem_image.1 hx₂'
        rw [hfU j] at heq
        cases j using Fin.cases with
        | zero => exact absurd (BipartiteGraph.matchedU_iff.2 ⟨x₁, hx₁M, heq⟩) hu0
        | succ j' =>
          have h1 : I.graph.uEnd x₁ = I.graph.uEnd (e j'.castSucc) := by
            rw [heq, heU, Fin.succ_castSucc]
          have hEq := hM.uEnd_inj x₁ hx₁M (e j'.castSucc) (heM _) h1
          exact absurd (hEq ▸ mem_image_of_mem e (mem_univ _)) hx₁notE
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hx₁'
        obtain ⟨hx₂M, hx₂notE⟩ := mem_sdiff.1 hx₂'
        rw [hfU j] at heq
        cases j using Fin.cases with
        | zero => exact absurd (BipartiteGraph.matchedU_iff.2 ⟨x₂, hx₂M, heq.symm⟩) hu0
        | succ j' =>
          have h1 : I.graph.uEnd x₂ = I.graph.uEnd (e j'.castSucc) := by
            rw [← heq, heU, Fin.succ_castSucc]
          have hEq := hM.uEnd_inj x₂ hx₂M (e j'.castSucc) (heM _) h1
          exact absurd (hEq ▸ mem_image_of_mem e (mem_univ _)) hx₂notE
      · obtain ⟨j₁, _, rfl⟩ := mem_image.1 hx₁'
        obtain ⟨j₂, _, rfl⟩ := mem_image.1 hx₂'
        rw [hfU j₁, hfU j₂] at heq
        have hj : j₁ = j₂ := Fin.castSucc_injective _ (hu_inj heq)
        rw [hj]
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases mem_union.1 hx₁ with hx₁' | hx₁' <;> rcases mem_union.1 hx₂ with hx₂' | hx₂'
      · exact hM.wEnd_inj x₁ (mem_sdiff.1 hx₁').1 x₂ (mem_sdiff.1 hx₂').1 heq
      · obtain ⟨hx₁M, hx₁notE⟩ := mem_sdiff.1 hx₁'
        obtain ⟨j, _, rfl⟩ := mem_image.1 hx₂'
        have h1 : I.graph.wEnd x₁ = I.graph.wEnd (e j) := by rw [heq, hfW j, heW j]
        have hEq := hM.wEnd_inj x₁ hx₁M (e j) (heM j) h1
        exact absurd (hEq ▸ mem_image_of_mem e (mem_univ _)) hx₁notE
      · obtain ⟨j, _, rfl⟩ := mem_image.1 hx₁'
        obtain ⟨hx₂M, hx₂notE⟩ := mem_sdiff.1 hx₂'
        have h1 : I.graph.wEnd x₂ = I.graph.wEnd (e j) := by rw [← heq, hfW j, heW j]
        have hEq := hM.wEnd_inj x₂ hx₂M (e j) (heM j) h1
        exact absurd (hEq ▸ mem_image_of_mem e (mem_univ _)) hx₂notE
      · obtain ⟨j₁, _, rfl⟩ := mem_image.1 hx₁'
        obtain ⟨j₂, _, rfl⟩ := mem_image.1 hx₂'
        rw [hfW j₁, hfW j₂] at heq
        rw [hw_inj heq]
  have hvoteU_out : ∀ x : U, x ∉ Finset.univ.image u → I.voteU M N x = 0 := by
    intro x hx
    have hEq : I.graph.partnerU N x = I.graph.partnerU M x := by
      cases hp : I.graph.partnerU M x with
      | none =>
        rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨a, haN, hax⟩
        rcases mem_union.1 haN with ha' | ha'
        · exact (I.graph.partnerU_eq_none_iff.1 hp)
            (BipartiteGraph.matchedU_iff.2 ⟨a, (mem_sdiff.1 ha').1, hax⟩)
        · obtain ⟨j, _, rfl⟩ := mem_image.1 ha'
          rw [hfU j] at hax
          exact hx (hax ▸ mem_image_of_mem u (mem_univ _))
      | some a =>
        have ⟨haM, hax⟩ := (I.graph.partnerU_eq_some_iff hM).1 hp
        have hanotE : a ∉ Eset := by
          intro haE
          obtain ⟨j, _, rfl⟩ := mem_image.1 haE
          rw [heU j] at hax
          exact hx (hax ▸ mem_image_of_mem u (mem_univ _))
        exact (I.graph.partnerU_eq_some_iff hN).2
          ⟨mem_union_left _ (mem_sdiff.2 ⟨haM, hanotE⟩), hax⟩
    rw [voteU_eq_prefSign, hEq, prefSign_self]
  have hvoteW_out : ∀ y : W, y ∉ Finset.univ.image w → I.voteW M N y = 0 := by
    intro y hy
    have hEq : I.graph.partnerW N y = I.graph.partnerW M y := by
      cases hp : I.graph.partnerW M y with
      | none =>
        rw [I.graph.partnerW_eq_none_iff, BipartiteGraph.matchedW_iff]
        rintro ⟨a, haN, hay⟩
        rcases mem_union.1 haN with ha' | ha'
        · exact (I.graph.partnerW_eq_none_iff.1 hp)
            (BipartiteGraph.matchedW_iff.2 ⟨a, (mem_sdiff.1 ha').1, hay⟩)
        · obtain ⟨j, _, rfl⟩ := mem_image.1 ha'
          rw [hfW j] at hay
          exact hy (hay ▸ mem_image_of_mem w (mem_univ _))
      | some a =>
        have ⟨haM, hay⟩ := (I.graph.partnerW_eq_some_iff hM).1 hp
        have hanotE : a ∉ Eset := by
          intro haE
          obtain ⟨j, _, rfl⟩ := mem_image.1 haE
          rw [heW j] at hay
          exact hy (hay ▸ mem_image_of_mem w (mem_univ _))
        exact (I.graph.partnerW_eq_some_iff hN).2
          ⟨mem_union_left _ (mem_sdiff.2 ⟨haM, hanotE⟩), hay⟩
    rw [voteW_eq_prefSign, hEq, prefSign_self]
  have hsumU :
      ∑ x : U, I.voteU M N x =
        ∑ j : Fin n, prefSign (I.valU (e j.castSucc)) (I.valU (f j.succ)) := by
    have hsub : ∑ x : U, I.voteU M N x = ∑ x ∈ Finset.univ.image u, I.voteU M N x := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hvoteU_out x hx
    rw [hsub, Finset.sum_image (fun a _ b _ h => hu_inj h)]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : I.voteU M N (u 0) = -1 := by
      have hpM : I.graph.partnerU M (u 0) = none := (I.graph.partnerU_eq_none_iff).2 hu0
      have hpN : I.graph.partnerU N (u 0) = some (f 0) :=
        (I.graph.partnerU_eq_some_iff hN).2
          ⟨mem_union_right _ (mem_image_of_mem f (mem_univ 0)), hfU 0⟩
      rw [voteU_eq_prefSign, hpM, hpN, valOptU_none, valOptU_some,
        prefSign_of_lt ((hfU 0) ▸ hSA.u_lt (f 0))]
    have hlast : I.voteU M N (u (Fin.last (n + 1))) = 1 := by
      have hlast_eq : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
      have hpM : I.graph.partnerU M (u (Fin.last (n + 1))) = some (e (Fin.last n)) :=
        (I.graph.partnerU_eq_some_iff hM).2
          ⟨heM (Fin.last n), by rw [heU, hlast_eq]⟩
      have hpN : I.graph.partnerU N (u (Fin.last (n + 1))) = none := by
        rw [I.graph.partnerU_eq_none_iff, BipartiteGraph.matchedU_iff]
        rintro ⟨a, haN, hau⟩
        rcases mem_union.1 haN with ha' | ha'
        · obtain ⟨haM, hanotE⟩ := mem_sdiff.1 ha'
          have hEq := hM.uEnd_inj a haM (e (Fin.last n)) (heM _)
            (by rw [hau, heU, hlast_eq])
          exact hanotE (hEq ▸ mem_image_of_mem e (mem_univ _))
        · obtain ⟨j, _, rfl⟩ := mem_image.1 ha'
          rw [hfU j] at hau
          have h1 : j.castSucc = Fin.last (n + 1) := hu_inj hau
          have h2 : j.val = n + 1 := congrArg Fin.val h1
          omega
      rw [voteU_eq_prefSign, hpM, hpN, valOptU_some, valOptU_none,
        prefSign_of_gt (by rw [← hlast_eq, ← heU (Fin.last n)]; exact hSA.u_lt (e (Fin.last n)))]
    have hmid :
        ∀ j : Fin n,
          I.voteU M N (u j.castSucc.succ) =
            prefSign (I.valU (e j.castSucc)) (I.valU (f j.succ)) := by
      intro j
      have hpM : I.graph.partnerU M (u j.castSucc.succ) = some (e j.castSucc) :=
        (I.graph.partnerU_eq_some_iff hM).2 ⟨heM j.castSucc, heU j.castSucc⟩
      have hpN : I.graph.partnerU N (u j.castSucc.succ) = some (f j.succ) :=
        (I.graph.partnerU_eq_some_iff hN).2
          ⟨mem_union_right _ (mem_image_of_mem f (mem_univ j.succ)),
           by rw [hfU j.succ, Fin.succ_castSucc]⟩
      rw [voteU_eq_prefSign, hpM, hpN, valOptU_some, valOptU_some]
    have hlast' : (Fin.last n).succ = Fin.last (n + 1) := by ext; simp
    rw [h0, hlast', hlast]
    have hsum_mid :
        (∑ x : Fin n, I.voteU M N (u x.castSucc.succ)) =
          ∑ j : Fin n, prefSign (I.valU (e j.castSucc)) (I.valU (f j.succ)) :=
      Finset.sum_congr rfl fun j _ => hmid j
    rw [hsum_mid]
    linarith
  have hsumW :
      ∑ y : W, I.voteW M N y =
        ∑ j : Fin (n + 1), prefSign (I.valW (e j)) (I.valW (f j)) := by
    have hsub : ∑ y : W, I.voteW M N y = ∑ y ∈ Finset.univ.image w, I.voteW M N y := by
      symm
      exact Finset.sum_subset (Finset.subset_univ _) fun y _ hy => hvoteW_out y hy
    rw [hsub, Finset.sum_image (fun a _ b _ h => hw_inj h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hpM : I.graph.partnerW M (w j) = some (e j) :=
      (I.graph.partnerW_eq_some_iff hM).2 ⟨heM j, heW j⟩
    have hpN : I.graph.partnerW N (w j) = some (f j) :=
      (I.graph.partnerW_eq_some_iff hN).2
        ⟨mem_union_right _ (mem_image_of_mem f (mem_univ j)), hfW j⟩
    rw [voteW_eq_prefSign, hpM, hpN, valOptW_some, valOptW_some]
  have hdelta := hPop.delta_nonneg N hN
  rw [deltaVote_eq_sum_add, hsumU, hsumW] at hdelta
  linarith

/-- **General $W$-started alternating-path refutation** (side-swapped dual of
`not_isPopular_of_altPathU`). -/
theorem not_isPopular_of_altPathW [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {n : ℕ} (w : Fin (n + 2) → W) (u : Fin (n + 1) → U)
    (e f : Fin (n + 1) → E)
    (hw_inj : Function.Injective w) (hu_inj : Function.Injective u)
    (hw0 : ¬I.graph.MatchedW M (w 0))
    (heM : ∀ j : Fin (n + 1), e j ∈ M)
    (heW : ∀ j : Fin (n + 1), I.graph.wEnd (e j) = w j.succ)
    (heU : ∀ j : Fin (n + 1), I.graph.uEnd (e j) = u j)
    (hfW : ∀ j : Fin (n + 1), I.graph.wEnd (f j) = w j.castSucc)
    (hfU : ∀ j : Fin (n + 1), I.graph.uEnd (f j) = u j)
    (hneg :
      (∑ j : Fin n, prefSign (I.valW (e j.castSucc)) (I.valW (f j.succ))) +
      (∑ j : Fin (n + 1), prefSign (I.valU (e j)) (I.valU (f j))) < 0) : False :=
  not_isPopular_of_altPathU (I.swapSides_strictAcceptable hSA)
    ((I.swapSides_isPopular_iff M).2 hPop) w u e f hw_inj hu_inj
    (by rwa [I.swapSides_matchedU_iff]) heM heW heU hfW hfU hneg

/-! ### Unrolled length 1, 2, 3, and 4 alternating-path specializations -/

/-- No popular matching has an unmatched $u_0$ forming a blocking edge $f = (u_0, w)$ against
$e = (u_1, w) \in M$ with $w$ strictly preferring $f$ over $e$. -/
theorem no_blocking_unmatched_u [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {e f : E} (heM : e ∈ M)
    (hu0 : ¬I.graph.MatchedU M (I.graph.uEnd f))
    (hw : I.graph.wEnd e = I.graph.wEnd f)
    (hpref : I.valW e < I.valW f) : False := by
  have hu_ne : I.graph.uEnd f ≠ I.graph.uEnd e := by
    intro h; exact hu0 (BipartiteGraph.matchedU_iff.2 ⟨e, heM, h.symm⟩)
  let u : Fin 2 → U := ![I.graph.uEnd f, I.graph.uEnd e]
  let w : Fin 1 → W := ![I.graph.wEnd f]
  let es : Fin 1 → E := ![e]
  let fs : Fin 1 → E := ![f]
  refine not_isPopular_of_altPathU hSA hPop u w es fs ?_ ?_ hu0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [u]
  · intro i j _; fin_cases i; fin_cases j; rfl
  · intro j; fin_cases j; exact heM
  · intro j; fin_cases j; rfl
  · intro j; fin_cases j; exact hw
  · intro j; fin_cases j; rfl
  · intro j; fin_cases j; rfl
  · simp [es, fs, prefSign_of_lt hpref]

/-- Symmetric dual: no popular matching has an unmatched $w_0$ forming a blocking edge
$f = (u, w_0)$ against $e = (u, w_1) \in M$ with $u$ strictly preferring $f$ over $e$. -/
theorem no_blocking_unmatched_w [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {e f : E} (heM : e ∈ M)
    (hw0 : ¬I.graph.MatchedW M (I.graph.wEnd f))
    (hu : I.graph.uEnd e = I.graph.uEnd f)
    (hpref : I.valU e < I.valU f) : False :=
  no_blocking_unmatched_u (I.swapSides_strictAcceptable hSA)
    ((I.swapSides_isPopular_iff M).2 hPop) heM
    (by rwa [I.swapSides_matchedU_iff]) hu hpref

/-- Length-4 (2-removed, 2-added) $W$-started alternating-path refutation:
$w_0 \xrightarrow{f_0} u_0 \xleftarrow{e_0} w_1 \xrightarrow{f_1} u_1 \xleftarrow{e_1} w_2$
with $w_0$ unmatched and `prefSign(w1) + prefSign(u0) + prefSign(u1) < 0`. -/
theorem not_isPopular_of_altPathW_2 [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {w₀ w₁ w₂ : W} {u₀ u₁ : U} {e₀ e₁ f₀ f₁ : E}
    (hw01 : w₀ ≠ w₁) (hw02 : w₀ ≠ w₂) (hw12 : w₁ ≠ w₂) (hu01 : u₀ ≠ u₁)
    (hw0 : ¬I.graph.MatchedW M w₀)
    (he0M : e₀ ∈ M) (he1M : e₁ ∈ M)
    (he0U : I.graph.uEnd e₀ = u₀) (he0W : I.graph.wEnd e₀ = w₁)
    (he1U : I.graph.uEnd e₁ = u₁) (he1W : I.graph.wEnd e₁ = w₂)
    (hf0U : I.graph.uEnd f₀ = u₀) (hf0W : I.graph.wEnd f₀ = w₀)
    (hf1U : I.graph.uEnd f₁ = u₁) (hf1W : I.graph.wEnd f₁ = w₁)
    (hneg : prefSign (I.valW e₀) (I.valW f₁) +
      prefSign (I.valU e₀) (I.valU f₀) + prefSign (I.valU e₁) (I.valU f₁) < 0) : False := by
  let ws : Fin 3 → W := ![w₀, w₁, w₂]
  let us : Fin 2 → U := ![u₀, u₁]
  let es : Fin 2 → E := ![e₀, e₁]
  let fs : Fin 2 → E := ![f₀, f₁]
  refine not_isPopular_of_altPathW hSA hPop ws us es fs ?_ ?_ hw0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [ws, hw01.symm, hw02.symm, hw12.symm]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [us, hu01.symm]
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · rw [Fin.sum_univ_one, Fin.sum_univ_succ, Fin.sum_univ_one]
    dsimp [es, fs]
    linarith

private lemma vec3_injective {α : Type*} {a₀ a₁ a₂ : α} (h : [a₀, a₁, a₂].Nodup) :
    Function.Injective (![a₀, a₁, a₂] : Fin 3 → α) := by
  have hget := (List.nodup_iff_injective_get.1 h)
  intro i j hij
  have : (⟨i.1, by simp⟩ : Fin [a₀, a₁, a₂].length) = ⟨j.1, by simp⟩ := by
    apply hget
    fin_cases i <;> fin_cases j <;> exact hij
  exact Fin.ext (congrArg Fin.val this)

private lemma vec4_injective {α : Type*} {a₀ a₁ a₂ a₃ : α} (h : [a₀, a₁, a₂, a₃].Nodup) :
    Function.Injective (![a₀, a₁, a₂, a₃] : Fin 4 → α) := by
  have hget := (List.nodup_iff_injective_get.1 h)
  intro i j hij
  have : (⟨i.1, by simp⟩ : Fin [a₀, a₁, a₂, a₃].length) = ⟨j.1, by simp⟩ := by
    apply hget
    fin_cases i <;> fin_cases j <;> exact hij
  exact Fin.ext (congrArg Fin.val this)

private lemma vec5_injective {α : Type*} {a₀ a₁ a₂ a₃ a₄ : α} (h : [a₀, a₁, a₂, a₃, a₄].Nodup) :
    Function.Injective (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) := by
  have hget := (List.nodup_iff_injective_get.1 h)
  intro i j hij
  have : (⟨i.1, by simp⟩ : Fin [a₀, a₁, a₂, a₃, a₄].length) = ⟨j.1, by simp⟩ := by
    apply hget
    fin_cases i <;> fin_cases j <;> exact hij
  exact Fin.ext (congrArg Fin.val this)

/-- Length-6 (3-removed, 3-added) $U$-started alternating-path refutation. -/
theorem not_isPopular_of_altPathU_3 [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {u₀ u₁ u₂ u₃ : U} {w₀ w₁ w₂ : W} {e₀ e₁ e₂ f₀ f₁ f₂ : E}
    (hu_nodup : [u₀, u₁, u₂, u₃].Nodup) (hw_nodup : [w₀, w₁, w₂].Nodup)
    (hu0 : ¬I.graph.MatchedU M u₀)
    (he0M : e₀ ∈ M) (he1M : e₁ ∈ M) (he2M : e₂ ∈ M)
    (he0U : I.graph.uEnd e₀ = u₁) (he0W : I.graph.wEnd e₀ = w₀)
    (he1U : I.graph.uEnd e₁ = u₂) (he1W : I.graph.wEnd e₁ = w₁)
    (he2U : I.graph.uEnd e₂ = u₃) (he2W : I.graph.wEnd e₂ = w₂)
    (hf0U : I.graph.uEnd f₀ = u₀) (hf0W : I.graph.wEnd f₀ = w₀)
    (hf1U : I.graph.uEnd f₁ = u₁) (hf1W : I.graph.wEnd f₁ = w₁)
    (hf2U : I.graph.uEnd f₂ = u₂) (hf2W : I.graph.wEnd f₂ = w₂)
    (hneg :
      prefSign (I.valU e₀) (I.valU f₁) + prefSign (I.valU e₁) (I.valU f₂) +
      prefSign (I.valW e₀) (I.valW f₀) + prefSign (I.valW e₁) (I.valW f₁) +
      prefSign (I.valW e₂) (I.valW f₂) < 0) : False := by
  let us : Fin 4 → U := ![u₀, u₁, u₂, u₃]
  let ws : Fin 3 → W := ![w₀, w₁, w₂]
  let es : Fin 3 → E := ![e₀, e₁, e₂]
  let fs : Fin 3 → E := ![f₀, f₁, f₂]
  refine not_isPopular_of_altPathU hSA hPop us ws es fs
    (vec4_injective hu_nodup) (vec3_injective hw_nodup) hu0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · rw [Fin.sum_univ_succ, Fin.sum_univ_one, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    dsimp [es, fs]
    linarith

/-- Length-6 (3-removed, 3-added) $W$-started alternating-path refutation. -/
theorem not_isPopular_of_altPathW_3 [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {w₀ w₁ w₂ w₃ : W} {u₀ u₁ u₂ : U} {e₀ e₁ e₂ f₀ f₁ f₂ : E}
    (hw_nodup : [w₀, w₁, w₂, w₃].Nodup) (hu_nodup : [u₀, u₁, u₂].Nodup)
    (hw0 : ¬I.graph.MatchedW M w₀)
    (he0M : e₀ ∈ M) (he1M : e₁ ∈ M) (he2M : e₂ ∈ M)
    (he0U : I.graph.uEnd e₀ = u₀) (he0W : I.graph.wEnd e₀ = w₁)
    (he1U : I.graph.uEnd e₁ = u₁) (he1W : I.graph.wEnd e₁ = w₂)
    (he2U : I.graph.uEnd e₂ = u₂) (he2W : I.graph.wEnd e₂ = w₃)
    (hf0U : I.graph.uEnd f₀ = u₀) (hf0W : I.graph.wEnd f₀ = w₀)
    (hf1U : I.graph.uEnd f₁ = u₁) (hf1W : I.graph.wEnd f₁ = w₁)
    (hf2U : I.graph.uEnd f₂ = u₂) (hf2W : I.graph.wEnd f₂ = w₂)
    (hneg :
      prefSign (I.valW e₀) (I.valW f₁) + prefSign (I.valW e₁) (I.valW f₂) +
      prefSign (I.valU e₀) (I.valU f₀) + prefSign (I.valU e₁) (I.valU f₁) +
      prefSign (I.valU e₂) (I.valU f₂) < 0) : False :=
  not_isPopular_of_altPathU_3 (I.swapSides_strictAcceptable hSA)
    ((I.swapSides_isPopular_iff M).2 hPop) hw_nodup hu_nodup
    (by rwa [I.swapSides_matchedU_iff]) he0M he1M he2M
    he0W he0U he1W he1U he2W he2U hf0W hf0U hf1W hf1U hf2W hf2U hneg

/-- Length-8 (4-removed, 4-added) $U$-started alternating-path refutation. -/
theorem not_isPopular_of_altPathU_4 [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hSA : I.StrictAcceptable)
    {M : Finset E} (hPop : I.IsPopular M)
    {u₀ u₁ u₂ u₃ u₄ : U} {w₀ w₁ w₂ w₃ : W} {e₀ e₁ e₂ e₃ f₀ f₁ f₂ f₃ : E}
    (hu_nodup : [u₀, u₁, u₂, u₃, u₄].Nodup) (hw_nodup : [w₀, w₁, w₂, w₃].Nodup)
    (hu0 : ¬I.graph.MatchedU M u₀)
    (he0M : e₀ ∈ M) (he1M : e₁ ∈ M) (he2M : e₂ ∈ M) (he3M : e₃ ∈ M)
    (he0U : I.graph.uEnd e₀ = u₁) (he0W : I.graph.wEnd e₀ = w₀)
    (he1U : I.graph.uEnd e₁ = u₂) (he1W : I.graph.wEnd e₁ = w₁)
    (he2U : I.graph.uEnd e₂ = u₃) (he2W : I.graph.wEnd e₂ = w₂)
    (he3U : I.graph.uEnd e₃ = u₄) (he3W : I.graph.wEnd e₃ = w₃)
    (hf0U : I.graph.uEnd f₀ = u₀) (hf0W : I.graph.wEnd f₀ = w₀)
    (hf1U : I.graph.uEnd f₁ = u₁) (hf1W : I.graph.wEnd f₁ = w₁)
    (hf2U : I.graph.uEnd f₂ = u₂) (hf2W : I.graph.wEnd f₂ = w₂)
    (hf3U : I.graph.uEnd f₃ = u₃) (hf3W : I.graph.wEnd f₃ = w₃)
    (hneg :
      prefSign (I.valU e₀) (I.valU f₁) + prefSign (I.valU e₁) (I.valU f₂) +
      prefSign (I.valU e₂) (I.valU f₃) +
      prefSign (I.valW e₀) (I.valW f₀) + prefSign (I.valW e₁) (I.valW f₁) +
      prefSign (I.valW e₂) (I.valW f₂) + prefSign (I.valW e₃) (I.valW f₃) < 0) : False := by
  let us : Fin 5 → U := ![u₀, u₁, u₂, u₃, u₄]
  let ws : Fin 4 → W := ![w₀, w₁, w₂, w₃]
  let es : Fin 4 → E := ![e₀, e₁, e₂, e₃]
  let fs : Fin 4 → E := ![f₀, f₁, f₂, f₃]
  refine not_isPopular_of_altPathU hSA hPop us ws es fs
    (vec5_injective hu_nodup) (vec4_injective hw_nodup) hu0 ?_ ?_ ?_ ?_ ?_ ?_
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · intro j; fin_cases j <;> assumption
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
    dsimp [es, fs]
    linarith

end PrefInstance

/-! ### Fixed valid no-instance of `PM0110` -/

/-- A 6-vertex valid no-instance of `PM0110`: $U = \{x, z, t, u_t\}$, $W = \{y, w_t\}$, with
edges $(x,y), (z,y), (t, w_t), (u_t, w_t)$ and $w_t : u_t \succ t$. Covering $t$ forces $(t, w_t)$,
leaving $u_t$ unmatched to block with $w_t$. -/
@[expose] def noPM0110Instance : PM0110Instance where
  inst := ⟨4, 2, [(0, 0, 1, 1), (1, 0, 2, 2), (2, 1, 1, 1), (3, 1, 1, 2)]⟩
  x := 0
  y := 0
  z := 1
  t := 2

/-- `noPM0110Instance` satisfies all structural preconditions of `PM0110Instance.Valid`. -/
theorem noPM0110Instance_valid : noPM0110Instance.Valid where
  simple := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hu hw
    fin_cases i <;> fin_cases j <;> simp [noPM0110Instance] at hu hw ⊢
  strict := by
    refine ⟨?_, ?_⟩
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hne hu hv
      fin_cases i <;> fin_cases j <;> simp [noPM0110Instance] at hne hu hv
    · intro ⟨i, hi⟩ ⟨j, hj⟩ hne hw hv
      fin_cases i <;> fin_cases j <;> simp [noPM0110Instance] at hne hw hv
  hx := by decide
  hy := by decide
  hz := by decide
  ht := by decide
  x_ne_z := by decide
  t_ne_x := by decide
  exists_xy := ⟨⟨⟨0, by decide⟩, by decide⟩, rfl, rfl⟩
  exists_zy := ⟨⟨⟨1, by decide⟩, by decide⟩, rfl, rfl⟩
  x_leaf := by
    intro ⟨i, hi⟩ hu
    fin_cases i <;> simp [noPM0110Instance] at hu ⊢
  y_deg2 := by
    intro ⟨i, hi⟩ hw
    fin_cases i <;> simp [noPM0110Instance] at hw ⊢
  y_prefers_z := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3 h4
    fin_cases i <;> fin_cases j <;> simp [noPM0110Instance] at h1 h2 h3 h4 ⊢
  z_prefers_y := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ h1 h2 h3 h4
    fin_cases i <;> fin_cases j <;> simp [noPM0110Instance] at h1 h2 h3 h4

/-- `noPM0110Instance` admits no popular matching covering $t = 2$. -/
theorem noPM0110Instance_notMem : noPM0110Instance ∉ PM0110 := by
  rintro ⟨_, M, hPop, _, ht⟩
  rw [BipartiteGraph.matchedU_iff] at ht
  obtain ⟨e, heM, het⟩ := ht
  let e2 : noPM0110Instance.inst.Edge := ⟨⟨2, by decide⟩, by decide⟩
  let e3 : noPM0110Instance.inst.Edge := ⟨⟨3, by decide⟩, by decide⟩
  have he_eq : e = e2 := by
    rcases e with ⟨i, hi⟩
    fin_cases i <;> simp [noPM0110Instance] at het
    rfl
  subst he_eq
  have hu3 : ¬noPM0110Instance.inst.toPrefInstance.graph.MatchedU M
      (noPM0110Instance.inst.toPrefInstance.graph.uEnd e3) := by
    rw [BipartiteGraph.matchedU_iff]
    rintro ⟨a, haM, hau⟩
    have ha_eq : a = e3 := by
      rcases a with ⟨i, hi⟩
      fin_cases i <;> simp [noPM0110Instance, e3] at hau
      rfl
    subst ha_eq
    have hEq := hPop.isMatching.wEnd_inj e2 heM e3 haM rfl
    simp [e2, e3] at hEq
  exact PrefInstance.no_blocking_unmatched_u
    noPM0110Instance.inst.strictAcceptable_toPrefInstance hPop heM hu3 rfl
    (by simp [noPM0110Instance, e2, e3])

end

end Papers.arxiv_2310_12269
