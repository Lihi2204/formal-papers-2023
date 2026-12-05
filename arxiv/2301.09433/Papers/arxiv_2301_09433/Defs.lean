module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CleanGraph
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.RingTheory.Idempotents.CleanExchange
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Data.ENat.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card

/-!
# Definitions for the Clean Graph of a Ring

This module formalizes the foundational graph-theoretic and ring-theoretic definitions of
Section 2 (*Preliminary*) of Randhir Singh and S. C. Patekar, *On the Clean Graph of a Ring*
(`arXiv:2301.09433`), instantiating canonical `Mathlib` and `PaperLib` carriers
(`SimpleGraph.cleanGraph`, `SimpleGraph.cleanGraphTwo`, `SimpleGraph.wienerIndex`,
`SimpleGraph.matchingNumber`, `Ring.IsCleanRing`, `IsIdempotentElem`, `Units`).

## Main declarations

- `Papers.arxiv_2301_09433.matchingNumber`: abbreviation for `SimpleGraph.matchingNumber`, the
  matching number $\mu(G)$ of a simple graph.
- `Papers.arxiv_2301_09433.wienerIndex`: the Wiener index $W(G) \in \mathbb{N}_\infty$ of a
  finite simple graph $G$, equal to `↑(G.wienerIndex)` when $G$ is connected and $\top$ ($\infty$)
  otherwise.
- `Papers.arxiv_2301_09433.IsCleanElem`, `Papers.arxiv_2301_09433.IsCleanRing`: abbreviations
  for `Ring.IsCleanElem` and `Ring.IsCleanRing` (Nicholson, 1977).
- `Papers.arxiv_2301_09433.IdempotentSub`, `Papers.arxiv_2301_09433.NonzeroIdempotent`,
  `Papers.arxiv_2301_09433.SelfInvUnits`, `Papers.arxiv_2301_09433.NonSelfInvUnits`:
  the sets $Id(R)$, $Id(R)^*$, $U'(R)$, and $U''(R)$.
- `Papers.arxiv_2301_09433.cleanGraph`, `Papers.arxiv_2301_09433.nonzeroCleanGraph`:
  abbreviations for `SimpleGraph.cleanGraph R` and `SimpleGraph.cleanGraphTwo R` (Habibi et al.,
  2021).

## Source correspondence

- `main.tex`: Section 2 (`Preliminary`), Definitions 2.1–2.7
  and .

## Formalization Notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2301_09433

section GraphInvariants

variable {V : Type*}

/-- The matching number $\mu(G)$ of a simple graph $G$, defined via the canonical
`SimpleGraph.matchingNumber`. -/
noncomputable abbrev matchingNumber (G : SimpleGraph V) : ℕ :=
  G.matchingNumber

/-- The cardinality of any matching in a finite graph is at most `matchingNumber G`. -/
lemma le_matchingNumber [Finite V] {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ matchingNumber G := by
  have hcoe : M.coe.edgeSet.ncard = M.edgeSet.ncard := by
    have hbij : Set.BijOn (Sym2.map Subtype.val) M.coe.edgeSet M.edgeSet := by
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        induction e using Sym2.ind with
        | _ a b => exact he
      · intro e₁ _ e₂ _ h
        exact Sym2.map.injective Subtype.val_injective h
      · intro e he
        induction e using Sym2.ind with
        | _ a b =>
          have hab : M.Adj a b := he
          exact ⟨s(⟨a, M.edge_vert hab⟩, ⟨b, M.edge_vert hab.symm⟩), hab, rfl⟩
    exact hbij.ncard_eq
  rw [← hcoe]
  exact hM.ncard_coe_edgeSet_le_matchingNumber

/-- On any finite graph, `matchingNumber G ≤ Fintype.card V / 2`. -/
lemma matchingNumber_le_card_div_two [Fintype V] (G : SimpleGraph V) :
    matchingNumber G ≤ Fintype.card V / 2 := by
  dsimp [matchingNumber]
  have h2 := G.matchingNumber_le_card_div_two
  rw [Nat.card_eq_fintype_card] at h2
  omega

/-- Twice the number of edges in a matching equals the number of matched vertices. -/
private lemma isMatching_two_mul_edgeSet_ncard [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) :
    2 * M.edgeSet.ncard =
      (by classical exact (Finset.univ.filter (fun v : V ↦ v ∈ M.verts)).card) := by
  classical
  let mverts := Finset.univ.filter (fun v : V ↦ v ∈ M.verts)
  let darts := (Finset.univ ×ˢ Finset.univ).filter (fun p : V × V ↦ M.Adj p.1 p.2)
  have hdarts_verts : darts.card = mverts.card := by
    have heqv : darts ≃ mverts :=
      { toFun := fun p ↦
          have hp := (Finset.mem_filter.mp p.2).2
          ⟨p.1.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.edge_vert hp⟩⟩
        invFun := fun v ↦
          have hv : v.1 ∈ M.verts := (Finset.mem_filter.mp v.2).2
          ⟨(v.1, (hM hv).choose),
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
              (hM hv).choose_spec.1⟩⟩
        left_inv := fun p ↦ by
          have hp := (Finset.mem_filter.mp p.2).2
          ext
          · rfl
          · exact ((hM (M.edge_vert hp)).choose_spec.2 p.1.2 hp).symm
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe darts, Fintype.card_congr heqv, Fintype.card_coe]
  let edgeFin : Finset (Sym2 V) := Finset.univ.filter (fun e ↦ e ∈ M.edgeSet)
  have hedge_card : edgeFin.card = M.edgeSet.ncard := by
    have hcoe : (edgeFin : Set (Sym2 V)) = M.edgeSet := by
      ext e
      simp [edgeFin]
    rw [← hcoe, Set.ncard_coe_finset]
  have hdarts_edges : darts.card = 2 * edgeFin.card := by
    have hfiber : ∀ e ∈ edgeFin, (darts.filter (fun p : V × V ↦ s(p.1, p.2) = e)).card = 2 := by
      intro e he
      have heM : e ∈ M.edgeSet := (Finset.mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ a b =>
        have hab : M.Adj a b := heM
        have hne : a ≠ b := hab.ne
        have hset : darts.filter (fun p : V × V ↦ s(p.1, p.2) = s(a, b)) = {(a, b), (b, a)} := by
          ext p
          simp only [darts, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
            Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hab.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hset, Finset.card_pair (fun h ↦ hne (congrArg Prod.fst h))]
    have hmaps : ∀ p ∈ darts, s(p.1, p.2) ∈ edgeFin := by
      intro p hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hsum := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsum, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hedge_card, ← hdarts_edges, hdarts_verts]

/-- A perfect matching on a finite graph has `Fintype.card V / 2` edges and witnesses
`matchingNumber G = Fintype.card V / 2`. -/
lemma isPerfectMatching_matchingNumber_eq [Fintype V] {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsPerfectMatching) :
    M.edgeSet.ncard = Fintype.card V / 2 ∧ matchingNumber G = Fintype.card V / 2 := by
  classical
  have h2 := isMatching_two_mul_edgeSet_ncard hM.1
  have h2' : 2 * M.edgeSet.ncard = (Finset.univ.filter (fun v : V ↦ v ∈ M.verts)).card := by
    convert h2
  have hverts : (Finset.univ.filter (fun v : V ↦ v ∈ M.verts)).card = Fintype.card V := by
    have huniv : Finset.univ.filter (fun v : V ↦ v ∈ M.verts) = Finset.univ := by
      ext x
      simp [hM.2 x]
    rw [huniv, Finset.card_univ]
  have hedge : M.edgeSet.ncard = Fintype.card V / 2 := by omega
  refine ⟨hedge, le_antisymm (matchingNumber_le_card_div_two G) ?_⟩
  rw [← hedge]
  exact le_matchingNumber hM.1

/-- The Wiener index $W(G) \in \mathbb{N}_\infty$ of a finite simple graph $G$, equal to the
canonical `↑(G.wienerIndex)` when $G$ is connected and $\top$ ($\infty$) otherwise. -/
noncomputable def wienerIndex (G : SimpleGraph V) [Fintype V] : ℕ∞ := by
  classical
  exact if G.Connected then ↑(G.wienerIndex) else ⊤

/-- When $G$ is connected, `wienerIndex G` equals `↑(G.wienerIndex)`. -/
lemma wienerIndex_of_connected [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    wienerIndex G = ↑(G.wienerIndex) := by
  classical
  simp [wienerIndex, hG]

/-- When $G$ is not connected, `wienerIndex G = ⊤`. -/
lemma wienerIndex_eq_top_of_not_connected [Fintype V] {G : SimpleGraph V} (hG : ¬ G.Connected) :
    wienerIndex G = ⊤ := by
  classical
  simp [wienerIndex, hG]

/-- For every nonempty finite simple graph $G$,
$2 \cdot W(G) = \sum_{u, v \in V(G)} \mathrm{edist}(u, v)$ in $\mathbb{N}_\infty$. -/
lemma two_mul_wienerIndex_eq_sum_edist [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    2 * wienerIndex G = ∑ u : V, ∑ v : V, G.edist u v := by
  classical
  by_cases hG : G.Connected
  · rw [wienerIndex_of_connected hG, ← Nat.cast_ofNat, ← Nat.cast_mul, G.two_mul_wienerIndex]
    have hed : ∀ u v : V, G.edist u v = ↑(G.dist u v) := fun u v ↦
      (ENat.natCast_toNat (SimpleGraph.edist_ne_top_iff_reachable.mpr (hG u v))).symm
    have hsum_coe : ∀ (s : Finset V) (f : V → ℕ),
        ∑ i ∈ s, (f i : ℕ∞) = ↑(∑ i ∈ s, f i) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, ih, Finset.sum_insert ha, Nat.cast_add]
    have h1 : (∑ u : V, ∑ v : V, G.edist u v) =
        ∑ u : V, ((∑ v : V, G.dist u v : ℕ) : ℕ∞) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← hsum_coe]
      exact Finset.sum_congr rfl fun v _ ↦ hed u v
    rw [h1, hsum_coe]
    rfl
  · rw [wienerIndex_eq_top_of_not_connected hG, ENat.mul_top (by decide : (2 : ℕ∞) ≠ 0)]
    symm
    rw [SimpleGraph.connected_iff_exists_forall_reachable] at hG
    push Not at hG
    let u₀ := Classical.choice ‹Nonempty V›
    obtain ⟨v, hv⟩ := hG u₀
    have htop_inner : ∑ w : V, G.edist u₀ w = ⊤ := by
      rw [eq_top_iff, ← SimpleGraph.edist_eq_top_of_not_reachable hv]
      exact Finset.single_le_sum (f := fun w ↦ G.edist u₀ w)
        (fun _ _ ↦ zero_le) (Finset.mem_univ v)
    rw [eq_top_iff, ← htop_inner]
    exact Finset.single_le_sum (f := fun u ↦ ∑ w : V, G.edist u w)
      (fun _ _ ↦ zero_le) (Finset.mem_univ u₀)

/-- A subsingleton finite graph has Wiener index `0`. -/
lemma wienerIndex_eq_zero_of_subsingleton [Fintype V] [Nonempty V] [Subsingleton V]
    (G : SimpleGraph V) : wienerIndex G = 0 := by
  have hconn : G.Connected :=
    (SimpleGraph.connected_iff G).mpr
      ⟨fun u v ↦ Subsingleton.elim u v ▸ SimpleGraph.Reachable.refl u, ‹_›⟩
  rw [wienerIndex_of_connected hconn, G.wienerIndex_eq_zero_of_subsingleton, Nat.cast_zero]

end GraphInvariants

section CleanRingAndGraph

/-- An element $a \in R$ is *clean* if it is the sum of an idempotent and a unit
(Nicholson, 1977), instantiated via `Ring.IsCleanElem`. -/
abbrev IsCleanElem {R : Type*} [Ring R] (a : R) : Prop :=
  Ring.IsCleanElem a

/-- A ring $R$ is *clean* if every element of $R$ is clean, instantiated via
`Ring.IsCleanRing`. -/
abbrev IsCleanRing (R : Type*) [Ring R] : Prop :=
  Ring.IsCleanRing R

/-- The subtype $Id(R) = \{e \in R \mid e^2 = e\}$ of idempotents of $R$. -/
abbrev IdempotentSub (R : Type*) [Ring R] :=
  {e : R // IsIdempotentElem e}

/-- The subtype $Id(R)^* = \{e \in R \mid e^2 = e \land e \neq 0\}$ of nonzero idempotents
of $R$. -/
abbrev NonzeroIdempotent (R : Type*) [Ring R] :=
  {e : R // IsIdempotentElem e ∧ e ≠ 0}

/-- The subtype $U'(R) = \{u \in R^\times \mid u^2 = 1\}$ of self-invertible units of $R$. -/
abbrev SelfInvUnits (R : Type*) [Monoid R] :=
  {u : Rˣ // u ^ 2 = 1}

/-- The subtype $U''(R) = \{u \in R^\times \mid u^2 \neq 1\}$ of non-self-invertible units
of $R$. -/
abbrev NonSelfInvUnits (R : Type*) [Monoid R] :=
  {u : Rˣ // u ^ 2 ≠ 1}

namespace CleanGraph

/-- Decidable `Fintype` instance on `IdempotentSub R` for a finite ring `R`. -/
scoped instance instFintypeIdempotentSub {R : Type*} [Ring R] [Fintype R]
    [DecidableEq R] : Fintype (IdempotentSub R) :=
  Subtype.fintype (fun e : R ↦ e * e = e)

/-- Decidable `Fintype` instance on `NonzeroIdempotent R` for a finite ring `R`. -/
scoped instance instFintypeNonzeroIdempotent {R : Type*} [Ring R] [Fintype R]
    [DecidableEq R] : Fintype (NonzeroIdempotent R) :=
  Subtype.fintype (fun e : R ↦ e * e = e ∧ e ≠ 0)

/-- Decidable `Fintype` instance on `SelfInvUnits R` for a finite monoid `R`. -/
scoped instance instFintypeSelfInvUnits {R : Type*} [Monoid R] [Fintype R]
    [DecidableEq R] : Fintype (SelfInvUnits R) :=
  Subtype.fintype (fun u : Rˣ ↦ u ^ 2 = 1)

/-- Decidable `Fintype` instance on `NonSelfInvUnits R` for a finite monoid `R`. -/
scoped instance instFintypeNonSelfInvUnits {R : Type*} [Monoid R] [Fintype R]
    [DecidableEq R] : Fintype (NonSelfInvUnits R) :=
  Subtype.fintype (fun u : Rˣ ↦ u ^ 2 ≠ 1)

end CleanGraph

/-- The clean graph $Cl(R)$ of a ring $R$, instantiated via `SimpleGraph.cleanGraph R`
(Habibi et al., 2021). -/
abbrev cleanGraph (R : Type*) [Ring R] : SimpleGraph (IdempotentSub R × Rˣ) :=
  SimpleGraph.cleanGraph R

/-- Adjacency characterization for `cleanGraph`. -/
lemma cleanGraph_adj {R : Type*} [Ring R] {x y : IdempotentSub R × Rˣ} :
    (cleanGraph R).Adj x y ↔
      x ≠ y ∧ ((x.1.1 * y.1.1 = 0 ∧ y.1.1 * x.1.1 = 0) ∨ (x.2 * y.2 = 1 ∧ y.2 * x.2 = 1)) :=
  SimpleGraph.cleanGraph_adj_iff_mul_units

/-- The subgraph $Cl_2(R)$ of $Cl(R)$ induced by vertices $(e, u)$ with $e \in Id(R)^*$,
instantiated via `SimpleGraph.cleanGraphTwo R`. -/
abbrev nonzeroCleanGraph (R : Type*) [Ring R] : SimpleGraph (NonzeroIdempotent R × Rˣ) :=
  SimpleGraph.cleanGraphTwo R

/-- Adjacency characterization for `nonzeroCleanGraph`. -/
lemma nonzeroCleanGraph_adj {R : Type*} [Ring R] {x y : NonzeroIdempotent R × Rˣ} :
    (nonzeroCleanGraph R).Adj x y ↔
      x ≠ y ∧ ((x.1.1 * y.1.1 = 0 ∧ y.1.1 * x.1.1 = 0) ∨ (x.2 * y.2 = 1 ∧ y.2 * x.2 = 1)) :=
  SimpleGraph.cleanGraphTwo_adj_iff_mul_units

/-- Simpler adjacency characterization for `nonzeroCleanGraph` over a commutative ring. -/
lemma nonzeroCleanGraph_adj_comm {C : Type*} [CommRing C] {x y : NonzeroIdempotent C × Cˣ} :
    (nonzeroCleanGraph C).Adj x y ↔ x ≠ y ∧ (x.1.1 * y.1.1 = 0 ∨ x.2 * y.2 = 1) :=
  SimpleGraph.cleanGraphTwo_adj_iff_comm

end CleanRingAndGraph

end Papers.arxiv_2301_09433
