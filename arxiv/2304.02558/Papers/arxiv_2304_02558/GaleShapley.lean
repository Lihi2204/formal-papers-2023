module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "A Simple 1.5-Approximation
   Algorithm for a Wide Range of Max-SMTI Problems", arXiv:2304.02558,
   https://arxiv.org/abs/2304.02558. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02558.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Strict Stable Matchings and Gale-Shapley on Bipartite Multigraphs

This module formalizes strict-preference stable matching instances on bipartite multigraphs
(allowing parallel contracts between the same pair of agents) and implements the proposer-proposing
Gale-Shapley deferred acceptance algorithm as a finite fixed-point iteration over rejected edge
sets, as used in Section 3 of `arXiv:2304.02558`.

## Main definitions

- `StrictMultigraphInstance`: a bipartite multigraph equipped with strict total preference orders
  `betterU` on each $E(u)$ and `betterW` on each $E(w)$.
- `StrictMultigraphInstance.StrictBlocks`, `StrictMultigraphInstance.IsStrictStable`: blocking
  edges and stability under strict preferences (with every acceptable edge preferred to being
  unmatched).
- `StrictMultigraphInstance.gsRun`, `StrictMultigraphInstance.gsMatching`,
  `StrictMultigraphInstance.gsSteps`: iterative proposer-proposing Gale-Shapley algorithm, its
  output matching, and its exact number of rejection rounds.

## Main results

- `StrictMultigraphInstance.gsMatching_isMatching`: the Gale-Shapley output is a matching.
- `StrictMultigraphInstance.gsMatching_isStrictStable`: the Gale-Shapley output is strictly stable.
- `StrictMultigraphInstance.gsSteps_le_card`: the algorithm terminates in at most `|E|` rounds.
- `StrictMultigraphInstance.gsRejected_card_le`: the total number of rejected proposals is at most
  `|E|`.
-/

public section

namespace Papers.arxiv_2304_02558

open Set

/-- A bipartite multigraph with strict total preference orders on the incident edges of every
vertex (`betterU a b` means `a` is strictly preferred to `b` by their shared $U$-endpoint, and
similarly for `betterW`). -/
@[ext]
structure StrictMultigraphInstance (U W E : Type*) where
  /-- Underlying bipartite multigraph $G = (U, W; E)$. -/
  graph : BipartiteMultigraph U W E
  /-- Strict preference on the $U$ side: `betterU a b` denotes $a \succ_u b$. -/
  betterU : E → E → Prop
  /-- Strict preference on the $W$ side: `betterW a b` denotes $a \succ_w b$. -/
  betterW : E → E → Prop
  /-- Irreflexivity of `betterU`. -/
  betterU_irrefl : ∀ e, ¬ betterU e e
  /-- Transitivity of `betterU`. -/
  betterU_trans : ∀ {a b c}, betterU a b → betterU b c → betterU a c
  /-- Totality of `betterU` among edges sharing the same $U$-endpoint. -/
  betterU_total : ∀ {a b}, graph.left a = graph.left b → a ≠ b → betterU a b ∨ betterU b a
  /-- Irreflexivity of `betterW`. -/
  betterW_irrefl : ∀ e, ¬ betterW e e
  /-- Transitivity of `betterW`. -/
  betterW_trans : ∀ {a b c}, betterW a b → betterW b c → betterW a c
  /-- Totality of `betterW` among edges sharing the same $W$-endpoint. -/
  betterW_total : ∀ {a b}, graph.right a = graph.right b → a ≠ b → betterW a b ∨ betterW b a

namespace StrictMultigraphInstance

variable {U W E : Type*}

/-- Asymmetry of `betterU`. -/
theorem betterU_asymm (I : StrictMultigraphInstance U W E) {a b : E}
    (h : I.betterU a b) : ¬ I.betterU b a :=
  fun hba ↦ I.betterU_irrefl a (I.betterU_trans h hba)

/-- Asymmetry of `betterW`. -/
theorem betterW_asymm (I : StrictMultigraphInstance U W E) {a b : E}
    (h : I.betterW a b) : ¬ I.betterW b a :=
  fun hba ↦ I.betterW_irrefl a (I.betterW_trans h hba)

/-- Edge `e` strictly blocks a matching `M` in `I` if `e ∉ M`, the $U$-endpoint of `e` either is
unmatched in `M` or prefers `e` to its matched edge, and the $W$-endpoint of `e` either is
unmatched in `M` or prefers `e` to its matched edge. -/
def StrictBlocks (I : StrictMultigraphInstance U W E) (M : Finset E) (e : E) : Prop :=
  e ∉ M ∧
    (∀ f ∈ M, I.graph.left f = I.graph.left e → I.betterU e f) ∧
    (∀ g ∈ M, I.graph.right g = I.graph.right e → I.betterW e g)

/-- Characterization of `StrictBlocks`. -/
theorem strictBlocks_iff {I : StrictMultigraphInstance U W E} {M : Finset E} {e : E} :
    I.StrictBlocks M e ↔
      e ∉ M ∧
        (∀ f ∈ M, I.graph.left f = I.graph.left e → I.betterU e f) ∧
        (∀ g ∈ M, I.graph.right g = I.graph.right e → I.betterW e g) :=
  Iff.rfl

/-- A matching `M` is strictly stable in `I` if it is a matching and no edge strictly blocks it. -/
def IsStrictStable (I : StrictMultigraphInstance U W E) (M : Finset E) : Prop :=
  I.graph.IsMatching M ∧ ∀ e : E, ¬ I.StrictBlocks M e

/-- Characterization of `IsStrictStable`. -/
theorem isStrictStable_iff {I : StrictMultigraphInstance U W E} {M : Finset E} :
    I.IsStrictStable M ↔ I.graph.IsMatching M ∧ ∀ e : E, ¬ I.StrictBlocks M e :=
  Iff.rfl

/-- Equivalently, in a strictly stable matching every edge `e ∉ M` is dominated by some matched
edge incident to `left e` or `right e`. -/
theorem IsStrictStable.dominated {I : StrictMultigraphInstance U W E} {M : Finset E}
    (hM : I.IsStrictStable M) {e : E} (he : e ∉ M) :
    (∃ f ∈ M, I.graph.left f = I.graph.left e ∧ I.betterU f e) ∨
      (∃ g ∈ M, I.graph.right g = I.graph.right e ∧ I.betterW g e) := by
  by_contra hnot
  push Not at hnot
  refine hM.2 e ⟨he, fun f hfM hfl ↦ ?_, fun g hgM hgr ↦ ?_⟩
  · have hne : f ≠ e := fun h ↦ he (h ▸ hfM)
    rcases I.betterU_total hfl hne with hfe | hef
    · exact (hnot.1 f hfM hfl hfe).elim
    · exact hef
  · have hne : g ≠ e := fun h ↦ he (h ▸ hgM)
    rcases I.betterW_total hgr hne with hge | heg
    · exact (hnot.2 g hgM hgr hge).elim
    · exact heg

/-- Every strictly stable matching is inclusion-maximal among matchings. -/
theorem IsStrictStable.maximal {I : StrictMultigraphInstance U W E} {M : Finset E}
    (hM : I.IsStrictStable M) {e : E} (he : e ∉ M) :
    I.graph.CoversU M (I.graph.left e) ∨ I.graph.CoversW M (I.graph.right e) := by
  rcases hM.dominated he with ⟨f, hfM, hfl, _⟩ | ⟨g, hgM, hgr, _⟩
  · exact Or.inl (BipartiteMultigraph.coversU_iff.mpr ⟨f, hfM, hfl⟩)
  · exact Or.inr (BipartiteMultigraph.coversW_iff.mpr ⟨g, hgM, hgr⟩)

/-! ### Finite Maximum Helper for Strict Total Orders -/

private lemma exists_best_of_nonempty {α : Type*} {r : α → α → Prop}
    (htrans : ∀ {a b c}, r a b → r b c → r a c)
    {S : Finset α} (htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r a b ∨ r b a)
    (hne : S.Nonempty) :
    ∃ m ∈ S, ∀ x ∈ S, x ≠ m → r m x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert a S ha ih =>
    by_cases hS : S.Nonempty
    · have htotS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r x y ∨ r y x :=
        fun x hx y hy ↦ htot x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
      obtain ⟨m, hmS, hmax⟩ := ih htotS hS
      have ham : a ≠ m := fun h ↦ ha (h ▸ hmS)
      rcases htot a (Finset.mem_insert_self a S) m (Finset.mem_insert_of_mem hmS) ham with
        hram | hrma
      · refine ⟨a, Finset.mem_insert_self a S, fun x hx hxa ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact absurd rfl hxa
        · by_cases hxm : x = m
          · exact hxm ▸ hram
          · exact htrans hram (hmax x hxS hxm)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun x hx hxm ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact hrma
        · exact hmax x hxS hxm
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨a, Finset.mem_singleton_self a, fun x hx hxa ↦ ?_⟩
      exact absurd (Finset.mem_singleton.mp hx) hxa

/-! ### Proposer-Proposing Gale-Shapley Algorithm -/

section GaleShapley

variable [Fintype E]

/-- The set of currently proposed edges given rejected set `R : Finset E`: an edge `e ∉ R` is
proposed by `u = left e` iff `e` is the `betterU`-best unrejected edge incident to `u`. -/
noncomputable def gsProposals (I : StrictMultigraphInstance U W E) (R : Finset E) : Finset E := by
  classical
  exact Finset.univ.filter fun e ↦
    e ∉ R ∧ ∀ f : E, f ∉ R → I.graph.left f = I.graph.left e → f ≠ e → I.betterU e f

/-- Membership characterization of `gsProposals`. -/
theorem mem_gsProposals_iff {I : StrictMultigraphInstance U W E} {R : Finset E} {e : E} :
    e ∈ I.gsProposals R ↔
      e ∉ R ∧ ∀ f : E, f ∉ R → I.graph.left f = I.graph.left e → f ≠ e → I.betterU e f := by
  classical
  simp only [gsProposals, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every vertex `u` proposes at most one edge in `gsProposals R`. -/
theorem gsProposals_left_unique (I : StrictMultigraphInstance U W E) (R : Finset E)
    {e₁ e₂ : E} (h₁ : e₁ ∈ I.gsProposals R) (h₂ : e₂ ∈ I.gsProposals R)
    (heq : I.graph.left e₁ = I.graph.left e₂) : e₁ = e₂ := by
  by_contra hne
  rw [mem_gsProposals_iff] at h₁ h₂
  have h12 : I.betterU e₁ e₂ := h₁.2 e₂ h₂.1 heq.symm (Ne.symm hne)
  have h21 : I.betterU e₂ e₁ := h₂.2 e₁ h₁.1 heq hne
  exact I.betterU_asymm h12 h21

/-- If `e ∉ R`, then `left e` proposes some edge `e' ∈ gsProposals R` with `e' = e` or
`betterU e' e`. -/
theorem exists_mem_gsProposals_of_notMem (I : StrictMultigraphInstance U W E) (R : Finset E)
    {e : E} (heR : e ∉ R) :
    ∃ e' ∈ I.gsProposals R, I.graph.left e' = I.graph.left e ∧ (e' = e ∨ I.betterU e' e) := by
  classical
  let S : Finset E := Finset.univ.filter fun f ↦ f ∉ R ∧ I.graph.left f = I.graph.left e
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ e, heR, rfl⟩
  have htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → I.betterU a b ∨ I.betterU b a := by
    intro a ha b hb hne
    rw [Finset.mem_filter] at ha hb
    exact I.betterU_total (ha.2.2.trans hb.2.2.symm) hne
  obtain ⟨m, hmS, hmax⟩ := exists_best_of_nonempty (r := I.betterU) I.betterU_trans htot ⟨e, heS⟩
  have hm_filt := Finset.mem_filter.mp hmS
  refine ⟨m, mem_gsProposals_iff.mpr ⟨hm_filt.2.1, fun f hfR hfl hne ↦ ?_⟩, hm_filt.2.2, ?_⟩
  · exact hmax f (Finset.mem_filter.mpr ⟨Finset.mem_univ f, hfR, hfl.trans hm_filt.2.2⟩) hne
  · by_cases hme : m = e
    · exact Or.inl hme
    · exact Or.inr (hmax e heS (Ne.symm hme))

/-- Proposed edges turned down by their $W$-endpoint in round `R`: those `e ∈ gsProposals R` for
which some strictly `betterW`-preferred edge `e' ∈ gsProposals R` shares `right e`. -/
noncomputable def gsRejectedNow (I : StrictMultigraphInstance U W E) (R : Finset E) : Finset E := by
  classical
  exact (I.gsProposals R).filter fun e ↦
    ∃ e' ∈ I.gsProposals R, I.graph.right e' = I.graph.right e ∧ I.betterW e' e

/-- Membership characterization of `gsRejectedNow`. -/
theorem mem_gsRejectedNow_iff {I : StrictMultigraphInstance U W E} {R : Finset E} {e : E} :
    e ∈ I.gsRejectedNow R ↔
      e ∈ I.gsProposals R ∧
        ∃ e' ∈ I.gsProposals R, I.graph.right e' = I.graph.right e ∧ I.betterW e' e := by
  classical
  simp only [gsRejectedNow, Finset.mem_filter]

/-- One round of Gale-Shapley: permanently add all edges rejected in the current round to `R`. -/
noncomputable def gsStep (I : StrictMultigraphInstance U W E) (R : Finset E) : Finset E := by
  classical
  exact R ∪ I.gsRejectedNow R

/-- The rejected set after `k` rounds of Gale-Shapley starting from `∅`. -/
noncomputable def gsRun (I : StrictMultigraphInstance U W E) (k : ℕ) : Finset E :=
  I.gsStep^[k] ∅

/-- `R ⊆ gsStep R`. -/
theorem subset_gsStep (I : StrictMultigraphInstance U W E) (R : Finset E) :
    R ⊆ I.gsStep R := by
  classical
  exact Finset.subset_union_left

/-- `gsRejectedNow R` is disjoint from `R`. -/
theorem disjoint_gsRejectedNow (I : StrictMultigraphInstance U W E) (R : Finset E) :
    Disjoint R (I.gsRejectedNow R) := by
  rw [Finset.disjoint_left]
  intro e heR heRej
  exact (mem_gsProposals_iff.mp (mem_gsRejectedNow_iff.mp heRej).1).1 heR

/-- Every accepted proposal (in `gsProposals R` and not in `gsRejectedNow R`) remains a proposal
after `gsStep R`. -/
theorem mem_gsProposals_gsStep_of_notMem_rejected (I : StrictMultigraphInstance U W E)
    {R : Finset E} {e : E} (heP : e ∈ I.gsProposals R) (heNotRej : e ∉ I.gsRejectedNow R) :
    e ∈ I.gsProposals (I.gsStep R) := by
  classical
  rw [mem_gsProposals_iff] at heP ⊢
  refine ⟨fun heStep ↦ ?_, fun f hfNotStep hfl hne ↦ ?_⟩
  · rcases Finset.mem_union.mp heStep with heR | heRej
    · exact heP.1 heR
    · exact heNotRej heRej
  · exact heP.2 f (fun hfR ↦ hfNotStep (I.subset_gsStep R hfR)) hfl hne

/-- The Gale-Shapley invariant on rejected edge sets: every rejected edge is strictly beaten at its
$W$-endpoint by some currently proposed edge. -/
def GSInv (I : StrictMultigraphInstance U W E) (R : Finset E) : Prop :=
  ∀ e ∈ R, ∃ e' ∈ I.gsProposals R, I.graph.right e' = I.graph.right e ∧ I.betterW e' e

/-- Helper: any proposed edge at `w` is weakly dominated by an accepted (unrejected) proposed edge
at `w`. -/
private lemma exists_unrejected_proposal_ge (I : StrictMultigraphInstance U W E) (R : Finset E)
    {e : E} (heP : e ∈ I.gsProposals R) :
    ∃ m ∈ I.gsProposals R, m ∉ I.gsRejectedNow R ∧
      I.graph.right m = I.graph.right e ∧ (m = e ∨ I.betterW m e) := by
  classical
  let S : Finset E := (I.gsProposals R).filter fun f ↦ I.graph.right f = I.graph.right e
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨heP, rfl⟩
  have htot : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → I.betterW a b ∨ I.betterW b a := by
    intro a ha b hb hne
    rw [Finset.mem_filter] at ha hb
    exact I.betterW_total (ha.2.trans hb.2.symm) hne
  obtain ⟨m, hmS, hmax⟩ := exists_best_of_nonempty (r := I.betterW) I.betterW_trans htot ⟨e, heS⟩
  have hm_filt := Finset.mem_filter.mp hmS
  refine ⟨m, hm_filt.1, fun hmRej ↦ ?_, hm_filt.2, ?_⟩
  · obtain ⟨_, e', he'P, he'r, hbet⟩ := mem_gsRejectedNow_iff.mp hmRej
    have hne : e' ≠ m := fun h ↦ I.betterW_irrefl m (h ▸ hbet)
    have hm_gt := hmax e' (Finset.mem_filter.mpr ⟨he'P, he'r.trans hm_filt.2⟩) hne
    exact I.betterW_asymm hbet hm_gt
  · by_cases hme : m = e
    · exact Or.inl hme
    · exact Or.inr (hmax e heS (Ne.symm hme))

/-- The empty rejected set satisfies `GSInv`. -/
theorem gsInv_empty (I : StrictMultigraphInstance U W E) : I.GSInv ∅ :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)

/-- `gsStep` preserves `GSInv`. -/
theorem GSInv.step {I : StrictMultigraphInstance U W E} {R : Finset E} (hR : I.GSInv R) :
    I.GSInv (I.gsStep R) := by
  classical
  intro e heStep
  have hdom : ∃ e₁ ∈ I.gsProposals R, I.graph.right e₁ = I.graph.right e ∧ I.betterW e₁ e := by
    rcases Finset.mem_union.mp heStep with heR | heRej
    · exact hR e heR
    · exact (mem_gsRejectedNow_iff.mp heRej).2
  obtain ⟨e₁, he₁P, he₁r, hbet₁⟩ := hdom
  obtain ⟨m, hmP, hmNotRej, hmr, hme₁⟩ := I.exists_unrejected_proposal_ge R he₁P
  refine ⟨m, I.mem_gsProposals_gsStep_of_notMem_rejected hmP hmNotRej, hmr.trans he₁r, ?_⟩
  rcases hme₁ with rfl | hbetm
  · exact hbet₁
  · exact I.betterW_trans hbetm hbet₁

/-- Every iterate `gsRun k` satisfies `GSInv`. -/
theorem gsInv_gsRun (I : StrictMultigraphInstance U W E) (k : ℕ) : I.GSInv (I.gsRun k) := by
  induction k with
  | zero => exact I.gsInv_empty
  | succ k ih =>
    simpa only [gsRun, Function.iterate_succ_apply'] using ih.step

/-- If a round has no rejections, `gsStep` fixes `R`. -/
theorem gsStep_eq_self_of_rejected_empty {I : StrictMultigraphInstance U W E} {R : Finset E}
    (h : I.gsRejectedNow R = ∅) : I.gsStep R = R := by
  classical
  simp only [gsStep, h, Finset.union_empty]

/-- If a round has a rejection, `gsStep` strictly increases the cardinality of `R`. -/
theorem card_lt_card_gsStep_of_rejected_nonempty {I : StrictMultigraphInstance U W E} {R : Finset E}
    (h : (I.gsRejectedNow R).Nonempty) : R.card < (I.gsStep R).card := by
  classical
  rw [gsStep, Finset.card_union_of_disjoint (I.disjoint_gsRejectedNow R)]
  have hpos : 0 < (I.gsRejectedNow R).card := Finset.card_pos.mpr h
  omega

/-- Once `gsStep` fixes `gsRun j`, all later iterates `gsRun k` (`j ≤ k`) remain fixed. -/
theorem gsRun_eq_of_fixed {I : StrictMultigraphInstance U W E} {j k : ℕ} (hjk : j ≤ k)
    (hfix : I.gsStep (I.gsRun j) = I.gsRun j) : I.gsRun k = I.gsRun j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← Nat.add_assoc, gsRun, Function.iterate_succ_apply']
    change I.gsStep (I.gsRun (j + d)) = I.gsRun j
    rw [ih (Nat.le_add_right j d), hfix]

/-- Gale-Shapley reaches a fixed point within at most `Fintype.card E` rounds. -/
theorem gsRejectedNow_gsRun_card_eq_empty (I : StrictMultigraphInstance U W E) :
    I.gsRejectedNow (I.gsRun (Fintype.card E)) = ∅ := by
  by_contra hne
  have hne' : (I.gsRejectedNow (I.gsRun (Fintype.card E))).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr hne
  have hstrict : ∀ k ≤ Fintype.card E, k ≤ (I.gsRun k).card := by
    intro k hk
    induction k with
    | zero => simp [gsRun]
    | succ k ih =>
      have hk_le : k ≤ Fintype.card E := Nat.le_of_succ_le hk
      have hne_k : (I.gsRejectedNow (I.gsRun k)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hfix : I.gsStep (I.gsRun k) = I.gsRun k :=
          I.gsStep_eq_self_of_rejected_empty hemp
        have heq := I.gsRun_eq_of_fixed hk_le hfix
        rw [heq] at hne
        exact hne hemp
      have hlt : (I.gsRun k).card < (I.gsRun (k + 1)).card := by
        simpa only [gsRun, Function.iterate_succ_apply'] using
          I.card_lt_card_gsStep_of_rejected_nonempty hne_k
      have := ih hk_le
      omega
  have hcard_ge := hstrict (Fintype.card E) le_rfl
  have hlt := I.card_lt_card_gsStep_of_rejected_nonempty hne'
  have hle : (I.gsStep (I.gsRun (Fintype.card E))).card ≤ Fintype.card E :=
    Finset.card_le_univ _
  omega

/-- The final rejected set of Gale-Shapley. -/
noncomputable def gsFinalRejected (I : StrictMultigraphInstance U W E) : Finset E :=
  I.gsRun (Fintype.card E)

/-- The matching output by Gale-Shapley. -/
noncomputable def gsMatching (I : StrictMultigraphInstance U W E) : Finset E :=
  I.gsProposals I.gsFinalRejected

/-- The exact number of rounds until Gale-Shapley terminates (first round with empty rejections). -/
noncomputable def gsSteps (I : StrictMultigraphInstance U W E) : ℕ := by
  classical
  exact Nat.find (⟨Fintype.card E, I.gsRejectedNow_gsRun_card_eq_empty⟩ :
    ∃ k, I.gsRejectedNow (I.gsRun k) = ∅)

/-- Gale-Shapley terminates in at most `|E|` rounds. -/
theorem gsSteps_le_card (I : StrictMultigraphInstance U W E) :
    I.gsSteps ≤ Fintype.card E := by
  classical
  exact Nat.find_min' _ I.gsRejectedNow_gsRun_card_eq_empty

/-- At round `gsSteps`, no further rejections occur and the output equals `gsMatching`. -/
theorem gsProposals_gsRun_gsSteps (I : StrictMultigraphInstance U W E) :
    I.gsProposals (I.gsRun I.gsSteps) = I.gsMatching := by
  classical
  have hspec : I.gsRejectedNow (I.gsRun I.gsSteps) = ∅ :=
    Nat.find_spec (⟨Fintype.card E, I.gsRejectedNow_gsRun_card_eq_empty⟩ :
      ∃ k, I.gsRejectedNow (I.gsRun k) = ∅)
  have hfix : I.gsStep (I.gsRun I.gsSteps) = I.gsRun I.gsSteps :=
    I.gsStep_eq_self_of_rejected_empty hspec
  rw [gsMatching, gsFinalRejected, I.gsRun_eq_of_fixed I.gsSteps_le_card hfix]

/-- The total number of rejected proposals is at most `|E|`. -/
theorem gsFinalRejected_card_le (I : StrictMultigraphInstance U W E) :
    I.gsFinalRejected.card ≤ Fintype.card E :=
  Finset.card_le_univ _

/-- The Gale-Shapley output is a valid matching. -/
theorem gsMatching_isMatching (I : StrictMultigraphInstance U W E) :
    I.graph.IsMatching I.gsMatching := by
  rw [BipartiteMultigraph.isMatching_iff]
  refine ⟨fun e₁ h₁ e₂ h₂ heq ↦ I.gsProposals_left_unique _ h₁ h₂ heq,
    fun e₁ h₁ e₂ h₂ heq ↦ ?_⟩
  by_contra hne
  have hemp := I.gsRejectedNow_gsRun_card_eq_empty
  rcases I.betterW_total heq hne with h12 | h21
  · have hmem : e₂ ∈ I.gsRejectedNow I.gsFinalRejected :=
      mem_gsRejectedNow_iff.mpr ⟨h₂, e₁, h₁, heq, h12⟩
    rw [gsFinalRejected, hemp] at hmem
    exact Finset.notMem_empty e₂ hmem
  · have hmem : e₁ ∈ I.gsRejectedNow I.gsFinalRejected :=
      mem_gsRejectedNow_iff.mpr ⟨h₁, e₂, h₂, heq.symm, h21⟩
    rw [gsFinalRejected, hemp] at hmem
    exact Finset.notMem_empty e₁ hmem

/-- The Gale-Shapley output is strictly stable. -/
theorem gsMatching_isStrictStable (I : StrictMultigraphInstance U W E) :
    I.IsStrictStable I.gsMatching := by
  refine ⟨I.gsMatching_isMatching, fun e ⟨heNotM, hU, hW⟩ ↦ ?_⟩
  by_cases heR : e ∈ I.gsFinalRejected
  · obtain ⟨e', he'M, he'r, hbet⟩ := I.gsInv_gsRun (Fintype.card E) e heR
    exact I.betterW_asymm hbet (hW e' he'M he'r)
  · obtain ⟨e', he'M, he'l, hcase⟩ := I.exists_mem_gsProposals_of_notMem I.gsFinalRejected heR
    rcases hcase with rfl | hbet
    · exact heNotM he'M
    · exact I.betterU_asymm hbet (hU e' he'M he'l)

end GaleShapley

end StrictMultigraphInstance

end Papers.arxiv_2304_02558
