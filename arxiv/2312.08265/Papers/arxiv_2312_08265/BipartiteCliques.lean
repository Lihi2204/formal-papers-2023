module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2312_08265.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Cliques from Bipartite Graphs (`arXiv:2312.08265`)

This module formalizes the clique-graph construction and bipartite extremal estimates of
Subsection 3.2 of Dubroff–Gunby–Narayanan–Spiro,
*Clique Supersaturation* (`Temp_Clique_Supersaturation.tex`,
`arXiv:2312.08265`, SIAM J. Discrete Math. 2025), isolated inside
`namespace Papers.arxiv_2312_08265`:

1. **Clique graph `K(B)` (`cliqueGraph`, Definition at lines 500–502)**: for a graph `B` on
   `U ⊕ V`, `cliqueGraph B` has vertex set `V` and joins distinct `v, v' : V` sharing a common
   neighbor in `U`.
2. **Avoidance of `(ℓ + 1)`-fold paths of length at most `4` (`IsBipartiteOnSum`, `AvoidsP4Power`,
   `bipartiteP4ExtremalNumber`)**: formalizes the condition that `B` is bipartite between `U` and
   `V` and has at most `ℓ` simple paths of length at most `4` between any two distinct vertices of
   `V`.
3. **Counting `K_{2, t}` in `K(B)` (`cliqueGraph_k2t_copyCount_le`)**: if
   every `u : U` has degree at most `d` in `B` and `B` avoids `(ℓ + 1)` paths of length at most `4`
   between pairs in `V` (`ℓ ≥ 2`, `t > ℓ`), then
   `N(K_{2, t}, K(B)) ≤ ℓ ^ (2 * t) * d ^ (2 + t) * |U|`.
4. **Bipartite extremal bound (`bipartiteP4ExtremalNumber_lt`)**:
   `ex(m, n, 𝒫_{≤ 4}^{ℓ + 1}) < 4 * ℓ ^ (1 / 4) * n ^ (3 / 4) * m ^ (1 / 2) + 10 * m + 10 * n`.

## Main declarations

- `cliqueGraph`, `cliqueGraph_def`, `cliqueGraph_adj`
- `IsBipartiteOnSum`, `isBipartiteOnSum_def`, `isBipartiteOnSum_iff`
- `AvoidsP4Power`, `avoidsP4Power_def`, `avoidsP4Power_iff`
- `bipartiteP4ExtremalNumber`, `bipartiteP4ExtremalNumber_def`
- `cliqueGraph_k2t_copyCount_le`
- `cliqueGraph_k2t_copyCount_le_of_one_le`
- `bipartiteP4ExtremalNumber_lt`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph
open scoped Topology Asymptotics

/-! ### 1. The Clique Graph `K(B)` and Path-Avoidance Predicates -/

section BipartiteDefs

/-- The *clique graph* `K(B)` associated to a graph `B` on `U ⊕ V` with ordered bipartition
`(U, V)`: its vertex set is `V`, and distinct vertices `v, v' : V` are adjacent if and only if
they share a common neighbor in `U`. -/
def cliqueGraph {U V : Type*} (B : SimpleGraph (U ⊕ V)) : SimpleGraph V where
  Adj v v' := v ≠ v' ∧ ∃ u : U, B.Adj (Sum.inl u) (Sum.inr v) ∧ B.Adj (Sum.inl u) (Sum.inr v')
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, hv, hv'⟩ := h.2; ⟨u, hv', hv⟩⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `cliqueGraph`. -/
lemma cliqueGraph_def {U V : Type*} (B : SimpleGraph (U ⊕ V)) :
    cliqueGraph B =
      { Adj := fun v v' ↦
          v ≠ v' ∧ ∃ u : U, B.Adj (Sum.inl u) (Sum.inr v) ∧ B.Adj (Sum.inl u) (Sum.inr v')
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, let ⟨u, hv, hv'⟩ := h.2; ⟨u, hv', hv⟩⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization for `cliqueGraph B`. -/
@[simp]
theorem cliqueGraph_adj {U V : Type*} (B : SimpleGraph (U ⊕ V)) (v v' : V) :
    (cliqueGraph B).Adj v v' ↔
      v ≠ v' ∧ ∃ u : U, B.Adj (Sum.inl u) (Sum.inr v) ∧ B.Adj (Sum.inl u) (Sum.inr v') :=
  Iff.rfl

/-- Predicate that a simple graph `B` on `U ⊕ V` is bipartite with parts `U` and `V` (every edge
joins a vertex of `U` to a vertex of `V`). -/
def IsBipartiteOnSum {U V : Type*} (B : SimpleGraph (U ⊕ V)) : Prop :=
  ∀ x y : U ⊕ V, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)

/-- Definitional unfolding of `IsBipartiteOnSum`. -/
lemma isBipartiteOnSum_def {U V : Type*} (B : SimpleGraph (U ⊕ V)) :
    IsBipartiteOnSum B =
      (∀ x y : U ⊕ V, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft)) := rfl

/-- Characterization of `IsBipartiteOnSum`. -/
@[simp]
theorem isBipartiteOnSum_iff {U V : Type*} (B : SimpleGraph (U ⊕ V)) :
    IsBipartiteOnSum B ↔
      ∀ x y : U ⊕ V, B.Adj x y → (x.isLeft ∧ y.isRight) ∨ (x.isRight ∧ y.isLeft) :=
  Iff.rfl

/-- Predicate that `B` is bipartite on `(U, V)` and avoids `𝒫_{≤ 4}^{ℓ + 1}`: between any two
distinct vertices `v₁, v₂ : V`, there are at most `ℓ` simple paths of length at most `4` in `B`. -/
def AvoidsP4Power {U V : Type*} (B : SimpleGraph (U ⊕ V)) (ℓ : ℕ) : Prop :=
  IsBipartiteOnSum B ∧
    ∀ v₁ v₂ : V, v₁ ≠ v₂ →
      Nat.card {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} ≤ ℓ

/-- Definitional unfolding of `AvoidsP4Power`. -/
lemma avoidsP4Power_def {U V : Type*} (B : SimpleGraph (U ⊕ V)) (ℓ : ℕ) :
    AvoidsP4Power B ℓ =
      (IsBipartiteOnSum B ∧
        ∀ v₁ v₂ : V, v₁ ≠ v₂ →
          Nat.card {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} ≤ ℓ) := rfl

/-- Characterization of `AvoidsP4Power`. -/
@[simp]
theorem avoidsP4Power_iff {U V : Type*} (B : SimpleGraph (U ⊕ V)) (ℓ : ℕ) :
    AvoidsP4Power B ℓ ↔
      IsBipartiteOnSum B ∧
        ∀ v₁ v₂ : V, v₁ ≠ v₂ →
          Nat.card {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} ≤ ℓ :=
  Iff.rfl

/-- The bipartite extremal number `ex(m, n, 𝒫_{≤ 4}^{ℓ + 1})`: the maximum number of edges in a
bipartite graph on `Fin m ⊕ Fin n` having at most `ℓ` simple paths of length at most `4` between
any two distinct vertices in `Fin n`. -/
noncomputable def bipartiteP4ExtremalNumber (m n ℓ : ℕ) : ℕ :=
  sSup {e : ℕ | ∃ B : SimpleGraph (Fin m ⊕ Fin n), AvoidsP4Power B ℓ ∧ B.edgeSet.ncard = e}

/-- Definitional unfolding of `bipartiteP4ExtremalNumber`. -/
lemma bipartiteP4ExtremalNumber_def (m n ℓ : ℕ) :
    bipartiteP4ExtremalNumber m n ℓ =
      sSup {e : ℕ | ∃ B : SimpleGraph (Fin m ⊕ Fin n), AvoidsP4Power B ℓ ∧ B.edgeSet.ncard = e} :=
  rfl

end BipartiteDefs

/-! ### 2. Path-Counting Helpers and `K_{2, t}` Count in `K(B)` -/

section BipartitePathHelpers

private lemma ncard_edgeSet_bipartite_le_mul {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) (hbip : IsBipartiteOnSum B) :
    B.edgeSet.ncard ≤ Fintype.card U * Fintype.card V := by
  classical
  let E_uv := (Finset.univ ×ˢ Finset.univ).filter fun p : U × V ↦ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  let emb : E_uv → B.edgeSet := fun p ↦
    ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), (Finset.mem_filter.mp p.2).2⟩
  have hbij : Function.Bijective emb := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact absurd h1 (by simp)
    · induction e using Sym2.ind with | _ x y =>
      rcases hbip x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hx
        obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
      · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hx
        obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩,
          Subtype.ext (Sym2.eq_swap)⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

private lemma sum_degree_left_eq_ncard_edgeSet {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] (hbip : IsBipartiteOnSum B) :
    ∑ u : U, B.degree (Sum.inl u) = B.edgeSet.ncard := by
  classical
  let E_uv := (Finset.univ ×ˢ Finset.univ).filter fun p : U × V ↦ B.Adj (Sum.inl p.1) (Sum.inr p.2)
  have hsum : E_uv.card = ∑ u : U, B.degree (Sum.inl u) := by
    have hfib : E_uv.card = ∑ u : U, (E_uv.filter fun p : U × V ↦ p.1 = u).card :=
      Finset.card_eq_sum_card_fiberwise (fun p _ ↦ Finset.mem_univ p.1)
    rw [hfib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun p _ ↦ Sum.inr p.2) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hpE, rfl⟩ := Finset.mem_filter.mp hp
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hpE).2
    · intro p₁ hp₁ p₂ hp₂ h2
      have h1 := (Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm
      exact Prod.ext h1 (Sum.inr.inj h2)
    · intro y hy
      have hadj : B.Adj (Sum.inl u) y := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
      rcases hbip _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
      · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
        exact ⟨(u, v), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩, rfl⟩
      · simp at hL
  let emb : E_uv → B.edgeSet := fun p ↦
    ⟨s(Sum.inl p.1.1, Sum.inr p.1.2), (Finset.mem_filter.mp p.2).2⟩
  have hbij : Function.Bijective emb := by
    refine ⟨fun p₁ p₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have heq := congrArg Subtype.val h
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2))
      · exact absurd h1 (by simp)
    · induction e using Sym2.ind with | _ x y =>
      rcases hbip x y he with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hx
        obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩, rfl⟩
      · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hx
        obtain ⟨u, rfl⟩ := Sum.isLeft_iff.mp hy
        exact ⟨⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm⟩⟩,
          Subtype.ext (Sym2.eq_swap)⟩
  rw [← hsum, ← Nat.card_coe_set_eq, ← Nat.card_congr (Equiv.ofBijective emb hbij),
    Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma finite_walk_isPath_length_le_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (x y : V) :
    Finite {p : G.Walk x y // p.IsPath ∧ p.length ≤ 4} := by
  let f : {p : G.Walk x y // p.IsPath ∧ p.length ≤ 4} →
      Fin 5 × V × V × V × V × V := fun q ↦
    (⟨q.1.length, Nat.lt_succ_of_le q.2.2⟩,
     q.1.support.getD 0 x, q.1.support.getD 1 x,
     q.1.support.getD 2 x, q.1.support.getD 3 x,
     q.1.support.getD 4 x)
  refine Finite.of_injective f fun q₁ q₂ h ↦ Subtype.ext (Walk.support_injective ?_)
  have hlen : q₁.1.length = q₂.1.length := congrArg (fun z ↦ z.1.1) h
  have hlen_sup : q₁.1.support.length = q₂.1.support.length := by
    simp [Walk.length_support, hlen]
  refine List.ext_getElem hlen_sup fun i hi₁ hi₂ ↦ ?_
  have hi5 : i < 5 := by
    have hsup1 : q₁.1.support.length = q₁.1.length + 1 := Walk.length_support _
    have hle4 := q₁.2.2
    omega
  have h0 := congrArg (fun z ↦ z.2.1) h
  have h1 := congrArg (fun z ↦ z.2.2.1) h
  have h2 := congrArg (fun z ↦ z.2.2.2.1) h
  have h3 := congrArg (fun z ↦ z.2.2.2.2.1) h
  have h4 := congrArg (fun z ↦ z.2.2.2.2.2) h
  interval_cases i
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h0
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h1
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h2
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h3
  · rw [List.getElem_eq_getD, List.getElem_eq_getD]; exact h4

private lemma card_commonNeighborsU_le_of_avoidsP4Power {U V : Type*} [Finite U] [Finite V]
    {B : SimpleGraph (U ⊕ V)} {ℓ : ℕ} (hav : AvoidsP4Power B ℓ) {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    Set.ncard {u : U | B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)} ≤ ℓ := by
  classical
  have := Fintype.ofFinite U
  let S := Finset.univ.filter fun u : U ↦
    B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)
  let toWalk : S → {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} := fun u ↦
    let hu := (Finset.mem_filter.mp u.2).2
    let p : B.Walk (Sum.inr v₁) (Sum.inr v₂) :=
      Walk.cons hu.1.symm (Walk.cons hu.2 Walk.nil)
    ⟨p, ⟨by
      dsimp only [p]
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_nil,
        List.nodup_cons, List.nodup_cons]
      refine ⟨by simp [hv], by simp, by simp⟩,
      by dsimp only [p]; simp⟩⟩
  have hinj : Function.Injective toWalk := by
    intro u₁ u₂ h
    have hsup := congrArg (fun q ↦ q.1.support.getD 1 (Sum.inr v₁)) h
    simp only [toWalk, Walk.support_cons, Walk.support_nil, List.getD_cons_succ,
      List.getD_cons_zero] at hsup
    exact Subtype.ext (Sum.inl.inj hsup)
  have : Finite {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} :=
    finite_walk_isPath_length_le_four (Sum.inr v₁) (Sum.inr v₂)
  have hle := Nat.card_le_card_of_injective toWalk hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hset : {u : U | B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)} =
      (S : Set U) := by
    ext u; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hle.trans (hav.2 v₁ v₂ hv)

private lemma card_lengthFourTuples_le_of_avoidsP4Power {U V : Type*} [Finite U] [Finite V]
    {B : SimpleGraph (U ⊕ V)} {ℓ : ℕ} (hav : AvoidsP4Power B ℓ) {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    Set.ncard {q : U × V × U |
      q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
        B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
        B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)} ≤ ℓ := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite V
  let S := Finset.univ.filter fun q : U × V × U ↦
    q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
      B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
      B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)
  let toWalk : S → {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} := fun q ↦
    let hq := (Finset.mem_filter.mp q.2).2
    let p : B.Walk (Sum.inr v₁) (Sum.inr v₂) :=
      Walk.cons hq.2.2.2.1.symm
        (Walk.cons hq.2.2.2.2.1 (Walk.cons hq.2.2.2.2.2.1.symm (Walk.cons hq.2.2.2.2.2.2 Walk.nil)))
    ⟨p, ⟨by
      obtain ⟨hu12, hvv1, hvv2, _⟩ := hq
      dsimp only [p]
      rw [Walk.isPath_def, Walk.support_cons, Walk.support_cons, Walk.support_cons,
        Walk.support_cons, Walk.support_nil, List.nodup_cons, List.nodup_cons,
        List.nodup_cons, List.nodup_cons]
      refine ⟨by simp [hvv1.symm, hv], by simp [hu12], by simp [hvv2], by simp⟩,
      by dsimp only [p]; simp⟩⟩
  have hinj : Function.Injective toWalk := by
    intro q₁ q₂ h
    have h1 := congrArg (fun z ↦ z.1.support.getD 1 (Sum.inr v₁)) h
    have h2 := congrArg (fun z ↦ z.1.support.getD 2 (Sum.inr v₁)) h
    have h3 := congrArg (fun z ↦ z.1.support.getD 3 (Sum.inr v₁)) h
    simp only [toWalk, Walk.support_cons, Walk.support_nil, List.getD_cons_succ,
      List.getD_cons_zero] at h1 h2 h3
    exact Subtype.ext (Prod.ext (Sum.inl.inj h1) (Prod.ext (Sum.inr.inj h2) (Sum.inl.inj h3)))
  have : Finite {p : B.Walk (Sum.inr v₁) (Sum.inr v₂) // p.IsPath ∧ p.length ≤ 4} :=
    finite_walk_isPath_length_le_four (Sum.inr v₁) (Sum.inr v₂)
  have hle := Nat.card_le_card_of_injective toWalk hinj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hle
  have hset : {q : U × V × U |
      q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
        B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
        B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)} =
      (S : Set (U × V × U)) := by
    ext q; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hle.trans (hav.2 v₁ v₂ hv)

private lemma cliqueGraph_commonNeighbors_card_le {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] {d ℓ : ℕ}
    (hdeg : ∀ u : U, B.degree (Sum.inl u) ≤ d)
    (hav : AvoidsP4Power B ℓ) {v₁ v₂ : V} (hv : v₁ ≠ v₂) :
    Set.ncard {w : V | (cliqueGraph B).Adj v₁ w ∧ (cliqueGraph B).Adj v₂ w} ≤ 2 * ℓ * d := by
  classical
  let CN := Finset.univ.filter fun w : V ↦ (cliqueGraph B).Adj v₁ w ∧ (cliqueGraph B).Adj v₂ w
  have hCN_set : {w : V | (cliqueGraph B).Adj v₁ w ∧ (cliqueGraph B).Adj v₂ w} = (CN : Set V) := by
    ext w; simp [CN]
  rw [hCN_set, Set.ncard_coe_finset]
  let CN_same := CN.filter fun w ↦
    ∃ u : U, B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂) ∧
      B.Adj (Sum.inl u) (Sum.inr w)
  let CN_diff := CN.filter fun w ↦
    ¬ ∃ u : U, B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂) ∧
      B.Adj (Sum.inl u) (Sum.inr w)
  have hsplit : CN.card = CN_same.card + CN_diff.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  let U_cn := Finset.univ.filter fun u : U ↦
    B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)
  have hsame_sub : CN_same ⊆ U_cn.biUnion fun u ↦
      Finset.univ.filter fun w : V ↦ B.Adj (Sum.inl u) (Sum.inr w) := by
    intro w hw
    obtain ⟨_, u, hv₁, hv₂, hwu⟩ := Finset.mem_filter.mp hw
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁, hv₂⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩⟩
  have hsame_le : CN_same.card ≤ ℓ * d := by
    have hdeg_w (u : U) :
        (Finset.univ.filter fun w : V ↦ B.Adj (Sum.inl u) (Sum.inr w)).card ≤ d := by
      have hinj : (Finset.univ.filter fun w : V ↦ B.Adj (Sum.inl u) (Sum.inr w)).card ≤
          (B.neighborFinset (Sum.inl u)).card := by
        refine Finset.card_le_card_of_injOn (fun w ↦ Sum.inr w) ?_ ?_
        · intro w hw
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2
        · intro _ _ _ _ h; exact Sum.inr.inj h
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hinj
      exact hinj.trans (hdeg u)
    have hU_cn_le : U_cn.card ≤ ℓ := by
      rw [← Set.ncard_coe_finset]
      have hset : (U_cn : Set U) =
          {u : U | B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)} := by
        ext u; simp [U_cn]
      rw [hset]
      exact card_commonNeighborsU_le_of_avoidsP4Power hav hv
    calc CN_same.card ≤ (U_cn.biUnion fun u ↦
            Finset.univ.filter fun w : V ↦ B.Adj (Sum.inl u) (Sum.inr w)).card :=
          Finset.card_le_card hsame_sub
      _ ≤ ∑ u ∈ U_cn, (Finset.univ.filter fun w : V ↦ B.Adj (Sum.inl u) (Sum.inr w)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ U_cn, d := Finset.sum_le_sum fun u _ ↦ hdeg_w u
      _ = U_cn.card * d := by simp
      _ ≤ ℓ * d := Nat.mul_le_mul_right d hU_cn_le
  let L4 := Finset.univ.filter fun q : U × V × U ↦
    q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
      B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
      B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)
  have hdiff_sub : CN_diff ⊆ L4.image fun q ↦ q.2.1 := by
    intro w hw
    obtain ⟨hwCN, hnot_same⟩ := Finset.mem_filter.mp hw
    obtain ⟨⟨hwv₁, u₁, hu₁v₁, hu₁w⟩, ⟨hwv₂, u₂, hu₂v₂, hu₂w⟩⟩ := (Finset.mem_filter.mp hwCN).2
    have hu12 : u₁ ≠ u₂ := fun heq ↦ hnot_same ⟨u₁, hu₁v₁, heq ▸ hu₂v₂, hu₁w⟩
    exact Finset.mem_image.mpr ⟨(u₁, w, u₂), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hu12, hwv₁.symm, hwv₂.symm, hu₁v₁, hu₁w, hu₂w, hu₂v₂⟩, rfl⟩
  have hL4_le : L4.card ≤ ℓ := by
    rw [← Set.ncard_coe_finset]
    have hset : (L4 : Set (U × V × U)) = {q : U × V × U |
        q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
          B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
          B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)} := by
      ext q; simp [L4]
    rw [hset]
    exact card_lengthFourTuples_le_of_avoidsP4Power hav hv
  have hdiff_le : CN_diff.card ≤ ℓ :=
    (Finset.card_le_card hdiff_sub).trans (Finset.card_image_le.trans hL4_le)
  by_cases hd0 : d = 0
  · subst hd0
    have hCN0 : CN = ∅ := by
      ext w
      simp only [Finset.notMem_empty, iff_false]
      intro hw
      obtain ⟨⟨_, u, hu₁, _⟩, _⟩ := (Finset.mem_filter.mp hw).2
      have hpos : 0 < B.degree (Sum.inl u) := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨Sum.inr v₁, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu₁⟩
      have := hdeg u; omega
    change CN.card ≤ 2 * ℓ * 0
    rw [hCN0]; simp
  · have h1d : 1 ≤ d := by omega
    nlinarith

private lemma pow_two_mul_le_factorial_mul_pow {t ℓ : ℕ} (hℓ : 2 ≤ ℓ) (ht : 1 ≤ t) :
    (2 * ℓ) ^ t ≤ t.factorial * ℓ ^ (2 * t) := by
  have h2t : 2 ^ t ≤ 2 * t.factorial := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      rw [pow_succ, Nat.factorial_succ]
      have h2k : 2 ≤ k + 1 := by omega
      calc 2 ^ k * 2 ≤ (2 * k.factorial) * (k + 1) := Nat.mul_le_mul ih h2k
        _ = 2 * ((k + 1) * k.factorial) := by ring
  have hℓt : 2 ≤ ℓ ^ t := by
    calc 2 ≤ ℓ := hℓ
      _ = ℓ ^ 1 := (pow_one ℓ).symm
      _ ≤ ℓ ^ t := Nat.pow_le_pow_right (by omega) ht
  calc (2 * ℓ) ^ t = 2 ^ t * ℓ ^ t := Nat.mul_pow 2 ℓ t
    _ ≤ (2 * t.factorial) * ℓ ^ t := Nat.mul_le_mul_right _ h2t
    _ = t.factorial * (2 * ℓ ^ t) := by ring
    _ ≤ t.factorial * (ℓ ^ t * ℓ ^ t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hℓt)
    _ = t.factorial * ℓ ^ (2 * t) := by rw [← pow_add, two_mul]

private lemma cliqueGraph_k2t_copyCount_le_aux {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] {d ℓ t : ℕ}
    (hdeg : ∀ u : U, B.degree (Sum.inl u) ≤ d)
    (hav : AvoidsP4Power B ℓ) (ht : ℓ < t) :
    (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      d ^ 2 * Fintype.card U * (2 * ℓ * d).choose t := by
  classical
  let K := cliqueGraph B
  let AdjPairs := (Finset.univ ×ˢ Finset.univ).filter fun p : V × V ↦ K.Adj p.1 p.2
  have hAdjPairs_le : AdjPairs.card ≤ d ^ 2 * Fintype.card U := by
    have hsub : AdjPairs ⊆ (Finset.univ : Finset U).biUnion fun u ↦
        (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)) ×ˢ
          (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)) := by
      intro ⟨v₁, v₂⟩ hp
      obtain ⟨_, u, hu₁, hu₂⟩ := (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ u, Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩⟩⟩
    have hdeg_v (u : U) :
        (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)).card ≤ d := by
      have hinj : (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)).card ≤
          (B.neighborFinset (Sum.inl u)).card := by
        refine Finset.card_le_card_of_injOn (fun v ↦ Sum.inr v) ?_ ?_
        · intro v hv
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
        · intro _ _ _ _ h; exact Sum.inr.inj h
      rw [SimpleGraph.card_neighborFinset_eq_degree] at hinj
      exact hinj.trans (hdeg u)
    calc AdjPairs.card
        ≤ ((Finset.univ : Finset U).biUnion fun u ↦
            (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)) ×ˢ
              (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ u : U, ((Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v)) ×ˢ
            (Finset.univ.filter fun v : V ↦ B.Adj (Sum.inl u) (Sum.inr v))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _u : U, d ^ 2 := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          rw [Finset.card_product, sq]
          exact Nat.mul_le_mul (hdeg_v u) (hdeg_v u)
      _ = d ^ 2 * Fintype.card U := by simp [mul_comm]
  let Cand := AdjPairs.sigma fun p ↦
    (Finset.univ.filter fun w : V ↦ K.Adj p.1 w ∧ K.Adj p.2 w).powersetCard t
  have hCand_le : Cand.card ≤ d ^ 2 * Fintype.card U * (2 * ℓ * d).choose t := by
    rw [Finset.card_sigma]
    calc ∑ p ∈ AdjPairs,
            ((Finset.univ.filter fun w : V ↦ K.Adj p.1 w ∧ K.Adj p.2 w).powersetCard t).card
        ≤ ∑ _p ∈ AdjPairs, (2 * ℓ * d).choose t := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.card_powersetCard]
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2.1
          refine Nat.choose_le_choose t ?_
          rw [← Set.ncard_coe_finset]
          have hset : ((Finset.univ.filter fun w : V ↦ K.Adj p.1 w ∧ K.Adj p.2 w : Finset V) :
              Set V) = {w : V | (cliqueGraph B).Adj p.1 w ∧ (cliqueGraph B).Adj p.2 w} := by
            ext w; simp [K]
          rw [hset]
          exact cliqueGraph_commonNeighbors_card_le B hdeg hav hne
      _ = AdjPairs.card * (2 * ℓ * d).choose t := by simp
      _ ≤ d ^ 2 * Fintype.card U * (2 * ℓ * d).choose t :=
          Nat.mul_le_mul_right _ hAdjPairs_le
  let toSub : (Σ _p : V × V, Finset V) → K.Subgraph := fun q ↦
    { verts := ({q.1.1, q.1.2} : Set V) ∪ (q.2 : Set V)
      Adj := fun x y ↦ ((x ∈ ({q.1.1, q.1.2} : Finset V) ∧ y ∈ q.2) ∨
        (x ∈ q.2 ∧ y ∈ ({q.1.1, q.1.2} : Finset V))) ∧ K.Adj x y
      adj_sub := fun h ↦ h.2
      edge_vert := fun h ↦ by
        rcases h.1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact Or.inl (by simpa using hx)
        · exact Or.inr (Finset.mem_coe.mpr hx)
      symm := ⟨fun _ _ h ↦
        ⟨h.1.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩), h.2.symm⟩⟩ }
  have hcopy_le : (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      (Finset.univ.filter fun H : K.Subgraph ↦
        Nonempty (completeBipartiteGraph (Fin 2) (Fin t) ≃g H.coe)).card := by
    unfold copyCount
    convert le_rfl
  refine hcopy_le.trans ((Finset.card_le_card (t := Cand.image toSub) fun H hH ↦ ?_).trans
    (Finset.card_image_le.trans hCand_le))
  obtain ⟨φ⟩ := (Finset.mem_filter.mp hH).2
  let v₁ : V := (φ (Sum.inl 0)).1
  let v₂ : V := (φ (Sum.inl 1)).1
  let W : Finset V := Finset.univ.image fun j : Fin t ↦ (φ (Sum.inr j)).1
  have hv12_ne : v₁ ≠ v₂ := fun h ↦ by
    have : (Sum.inl 0 : Fin 2 ⊕ Fin t) = Sum.inl 1 := φ.injective (Subtype.ext h)
    simp at this
  have hW_card : W.card = t := by
    rw [Finset.card_image_of_injective _ fun j₁ j₂ h ↦
      Sum.inr.inj (φ.injective (Subtype.ext h)), Finset.card_univ, Fintype.card_fin]
  have hW_adj : ∀ w ∈ W, K.Adj v₁ w ∧ K.Adj v₂ w := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨H.adj_sub (φ.map_rel_iff.mpr (by simp)), H.adj_sub (φ.map_rel_iff.mpr (by simp))⟩
  have hW_disj : ∀ w ∈ W, w ≠ v₁ ∧ w ≠ v₂ := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact ⟨fun h ↦ by have := φ.injective (Subtype.ext h); simp at this,
      fun h ↦ by have := φ.injective (Subtype.ext h); simp at this⟩
  have hv12_adj : K.Adj v₁ v₂ := by
    by_contra hnot
    have hno_cn : ∀ u : U, ¬ (B.Adj (Sum.inl u) (Sum.inr v₁) ∧ B.Adj (Sum.inl u) (Sum.inr v₂)) :=
      fun u hu ↦ hnot ⟨hv12_ne, u, hu⟩
    let L4 := Finset.univ.filter fun q : U × V × U ↦
      q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
        B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
        B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)
    have hW_le_L4 : W.card ≤ L4.card := by
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn
        (fun w : W ↦ ((hW_adj w.1 w.2).1.2.choose, w.1, (hW_adj w.1 w.2).2.2.choose))
        (fun w _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext (Prod.mk.inj (Prod.mk.inj h).2).1)
      obtain ⟨hwv₁, hwv₂⟩ := hW_disj w.1 w.2
      have hu₁ := (hW_adj w.1 w.2).1.2.choose_spec
      have hu₂ := (hW_adj w.1 w.2).2.2.choose_spec
      have hu12 : (hW_adj w.1 w.2).1.2.choose ≠ (hW_adj w.1 w.2).2.2.choose := fun heq ↦
        hno_cn _ ⟨hu₁.1, heq ▸ hu₂.1⟩
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hu12, hwv₁, hwv₂, hu₁.1, hu₁.2, hu₂.2, hu₂.1⟩)
    have hL4_le : L4.card ≤ ℓ := by
      rw [← Set.ncard_coe_finset]
      have hset : (L4 : Set (U × V × U)) = {q : U × V × U |
          q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
            B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
            B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)} := by
        ext q; simp [L4]
      rw [hset]
      exact card_lengthFourTuples_le_of_avoidsP4Power hav hv12_ne
    omega
  refine Finset.mem_image.mpr ⟨⟨(v₁, v₂), W⟩, Finset.mem_sigma.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv12_adj⟩,
     Finset.mem_powersetCard.mpr ⟨fun w hw ↦
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW_adj w hw⟩, hW_card⟩⟩, ?_⟩
  ext x y
  · simp only [toSub, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Finset.mem_coe, W, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ((rfl | rfl) | ⟨j, rfl⟩)
      · exact (φ (Sum.inl 0)).2
      · exact (φ (Sum.inl 1)).2
      · exact (φ (Sum.inr j)).2
    · intro hx
      obtain ⟨z, hz⟩ := φ.surjective ⟨x, hx⟩
      have hxz : (φ z).1 = x := congrArg Subtype.val hz
      rcases z with i | j
      · fin_cases i
        · exact Or.inl (Or.inl hxz.symm)
        · exact Or.inl (Or.inr hxz.symm)
      · exact Or.inr ⟨j, hxz⟩
  · simp only [toSub, Finset.mem_insert, Finset.mem_singleton, W, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨hx, hy⟩ | ⟨hx, hy⟩, hadj⟩
      · obtain ⟨j, rfl⟩ := hy
        rcases hx with rfl | rfl
        · exact (H.coe_adj (φ (Sum.inl 0)) (φ (Sum.inr j))).mp (φ.map_rel_iff.mpr (by simp))
        · exact (H.coe_adj (φ (Sum.inl 1)) (φ (Sum.inr j))).mp (φ.map_rel_iff.mpr (by simp))
      · obtain ⟨j, rfl⟩ := hx
        rcases hy with rfl | rfl
        · exact (H.coe_adj (φ (Sum.inr j)) (φ (Sum.inl 0))).mp (φ.map_rel_iff.mpr (by simp))
        · exact (H.coe_adj (φ (Sum.inr j)) (φ (Sum.inl 1))).mp (φ.map_rel_iff.mpr (by simp))
    · intro hadj
      obtain ⟨zx, hzx⟩ := φ.surjective ⟨x, H.edge_vert hadj⟩
      obtain ⟨zy, hzy⟩ := φ.surjective ⟨y, H.edge_vert hadj.symm⟩
      have hx_eq : (φ zx).1 = x := congrArg Subtype.val hzx
      have hy_eq : (φ zy).1 = y := congrArg Subtype.val hzy
      have hadj_bip : (completeBipartiteGraph (Fin 2) (Fin t)).Adj zx zy :=
        φ.map_rel_iff.mp ((H.coe_adj _ _).mpr (by rw [hx_eq, hy_eq]; exact hadj))
      rcases zx with ix | jx <;> rcases zy with iy | jy
      · simp at hadj_bip
      · refine ⟨Or.inl ⟨?_, ⟨jy, hy_eq⟩⟩, H.adj_sub hadj⟩
        fin_cases ix
        · exact Or.inl hx_eq.symm
        · exact Or.inr hx_eq.symm
      · refine ⟨Or.inr ⟨⟨jx, hx_eq⟩, ?_⟩, H.adj_sub hadj⟩
        fin_cases iy
        · exact Or.inl hy_eq.symm
        · exact Or.inr hy_eq.symm
      · simp at hadj_bip

/-- **Counting `K_{2, t}` in the clique graph `K(B)`**: if `B` is a
bipartite graph on `(U, V)` in which every vertex of `U` has degree at most `d` and there are at
most `ℓ ≥ 2` distinct simple paths of length at most `4` between any two distinct vertices of `V`,
then for all `t > ℓ`, `N(K_{2, t}, K(B)) ≤ ℓ ^ (2 * t) * d ^ (2 + t) * |U|`. -/
theorem cliqueGraph_k2t_copyCount_le {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] {d ℓ t : ℕ}
    (hdeg : ∀ u : U, B.degree (Sum.inl u) ≤ d)
    (hav : AvoidsP4Power B ℓ) (hℓ : 2 ≤ ℓ) (ht : ℓ < t) :
    (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      ℓ ^ (2 * t) * d ^ (2 + t) * Fintype.card U := by
  have h1 := cliqueGraph_k2t_copyCount_le_aux B hdeg hav ht
  have hchoose : (2 * ℓ * d).choose t ≤ ℓ ^ (2 * t) * d ^ t := by
    have hfac : t.factorial * (2 * ℓ * d).choose t ≤ t.factorial * (ℓ ^ (2 * t) * d ^ t) := by
      calc t.factorial * (2 * ℓ * d).choose t = (2 * ℓ * d).descFactorial t :=
            (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
        _ ≤ (2 * ℓ * d) ^ t := Nat.descFactorial_le_pow _ _
        _ = (2 * ℓ) ^ t * d ^ t := Nat.mul_pow (2 * ℓ) d t
        _ ≤ (t.factorial * ℓ ^ (2 * t)) * d ^ t :=
            Nat.mul_le_mul_right _ (pow_two_mul_le_factorial_mul_pow hℓ (by omega))
        _ = t.factorial * (ℓ ^ (2 * t) * d ^ t) := by ring
    exact Nat.le_of_mul_le_mul_left hfac (Nat.factorial_pos t)
  calc (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
      ≤ d ^ 2 * Fintype.card U * (2 * ℓ * d).choose t := h1
    _ ≤ d ^ 2 * Fintype.card U * (ℓ ^ (2 * t) * d ^ t) := Nat.mul_le_mul_left _ hchoose
    _ = ℓ ^ (2 * t) * d ^ (2 + t) * Fintype.card U := by rw [pow_add]; ring

/-- Variant of `cliqueGraph_k2t_copyCount_le` valid for all `ℓ < t` (including `ℓ = 1`, `t = 2`),
bounding `N(K_{2, t}, K(B)) ≤ (2 * ℓ) ^ t * d ^ (2 + t) * |U|`. -/
theorem cliqueGraph_k2t_copyCount_le_of_one_le {U V : Type*} [Fintype U] [Fintype V]
    (B : SimpleGraph (U ⊕ V)) [DecidableRel B.Adj] {d ℓ t : ℕ}
    (hdeg : ∀ u : U, B.degree (Sum.inl u) ≤ d)
    (hav : AvoidsP4Power B ℓ) (ht : ℓ < t) :
    (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t)) ≤
      (2 * ℓ) ^ t * d ^ (2 + t) * Fintype.card U := by
  have h1 := cliqueGraph_k2t_copyCount_le_aux B hdeg hav ht
  have hchoose : (2 * ℓ * d).choose t ≤ (2 * ℓ) ^ t * d ^ t :=
    (Nat.choose_le_pow _ _).trans_eq (Nat.mul_pow (2 * ℓ) d t)
  calc (cliqueGraph B).copyCount (completeBipartiteGraph (Fin 2) (Fin t))
      ≤ d ^ 2 * Fintype.card U * (2 * ℓ * d).choose t := h1
    _ ≤ d ^ 2 * Fintype.card U * ((2 * ℓ) ^ t * d ^ t) := Nat.mul_le_mul_left _ hchoose
    _ = (2 * ℓ) ^ t * d ^ (2 + t) * Fintype.card U := by rw [pow_add]; ring

end BipartitePathHelpers

/-! ### 3. Bipartite Extremal Bound -/

section BipartiteP4Extremal

private lemma ncard_edgeSet_lt_of_avoidsP4Power {m n ℓ : ℕ}
    (hm_pos : 1 ≤ m) (hn_pos : 1 ≤ n)
    (B : SimpleGraph (Fin m ⊕ Fin n)) (hav : AvoidsP4Power B ℓ) :
    (B.edgeSet.ncard : ℝ) <
      4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2) +
        10 * (m : ℝ) + 10 * (n : ℝ) := by
  classical
  let e : ℕ := B.edgeSet.ncard
  have hbase_nn : 0 ≤ 4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) *
      (m : ℝ) ^ ((1 : ℝ) / 2) := by positivity
  by_cases hem : e < 10 * m
  · have hemR : (e : ℝ) < 10 * (m : ℝ) := by exact_mod_cast hem
    have hn_nn : (0 : ℝ) ≤ 10 * (n : ℝ) := by positivity
    linarith
  by_cases hen : e < 10 * n
  · have henR : (e : ℝ) < 10 * (n : ℝ) := by exact_mod_cast hen
    have hm_nn : (0 : ℝ) ≤ 10 * (m : ℝ) := by positivity
    linarith
  push Not at hem hen
  have he_le_mn : e ≤ m * n := by
    simpa [e] using ncard_edgeSet_bipartite_le_mul B hav.1
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have heR_pos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hℓ_pos : 1 ≤ ℓ := by
    by_contra h0; have hℓ0 : ℓ = 0 := by omega
    have hdeg1 : ∀ u : Fin m, B.degree (Sum.inl u) ≤ 1 := by
      intro u
      by_contra hgt
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hgt
      obtain ⟨y₁, hy₁, y₂, hy₂, hy12⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < (B.neighborFinset (Sum.inl u)).card)
      have hadj₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
      have hadj₂ := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
      rcases hav.1 _ _ hadj₁ with ⟨_, hy₁R⟩ | ⟨hL, _⟩
      · obtain ⟨v₁, rfl⟩ := Sum.isRight_iff.mp hy₁R
        rcases hav.1 _ _ hadj₂ with ⟨_, hy₂R⟩ | ⟨hL, _⟩
        · obtain ⟨v₂, rfl⟩ := Sum.isRight_iff.mp hy₂R
          have hv12 : v₁ ≠ v₂ := fun h ↦ hy12 (congrArg Sum.inr h)
          have hcn := card_commonNeighborsU_le_of_avoidsP4Power hav hv12
          rw [hℓ0] at hcn
          have hpos : 0 < Set.ncard {u' : Fin m |
              B.Adj (Sum.inl u') (Sum.inr v₁) ∧ B.Adj (Sum.inl u') (Sum.inr v₂)} :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, hadj₁, hadj₂⟩
          omega
        · simp at hL
      · simp at hL
    have hsum := sum_degree_left_eq_ncard_edgeSet B hav.1
    have hle_m : e ≤ m := by
      calc e = ∑ u : Fin m, B.degree (Sum.inl u) := hsum.symm
        _ ≤ ∑ _u : Fin m, 1 := Finset.sum_le_sum fun u _ ↦ hdeg1 u
        _ = m := by simp
    omega
  have hℓR_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ_pos
  let U' : Finset (Fin m) := Finset.univ.filter fun u : Fin m ↦
    (e : ℝ) / (2 * (m : ℝ)) ≤ (B.degree (Sum.inl u) : ℝ)
  let d' : Fin n → ℕ := fun v ↦ (U'.filter fun u : Fin m ↦ B.Adj (Sum.inl u) (Sum.inr v)).card
  have hsum_d' : (e : ℝ) / 2 < ∑ v : Fin n, (d' v : ℝ) := by
    have hhand : ∑ v : Fin n, d' v = ∑ u ∈ U', B.degree (Sum.inl u) := by
      simp only [d', Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v _ ↦ Sum.inr v) ?_ ?_ ?_
      · intro v hv
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hv).2
      · intro _ _ _ _ h; exact Sum.inr.inj h
      · intro y hy
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
        rcases hav.1 _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
        · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
        · simp at hL
    have htot : ∑ u : Fin m, (B.degree (Sum.inl u) : ℝ) = (e : ℝ) := by
      exact_mod_cast sum_degree_left_eq_ncard_edgeSet B hav.1
    have hcompl : ∑ u ∈ Finset.univ \ U', (B.degree (Sum.inl u) : ℝ) < (e : ℝ) / 2 := by
      rcases (Finset.univ \ U').eq_empty_or_nonempty with hemp | hne
      · simp [hemp, heR_pos]
      · calc ∑ u ∈ Finset.univ \ U', (B.degree (Sum.inl u) : ℝ)
            < ∑ _u ∈ Finset.univ \ U', ((e : ℝ) / (2 * (m : ℝ))) := by
              refine Finset.sum_lt_sum_of_nonempty hne fun u hu ↦ ?_
              have hnot : ¬ (e : ℝ) / (2 * (m : ℝ)) ≤ (B.degree (Sum.inl u) : ℝ) := by
                intro hle
                exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hle⟩)
              linarith
          _ = ((Finset.univ \ U').card : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) := by simp
          _ ≤ (m : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) := by
              gcongr
              exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
          _ = (e : ℝ) / 2 := by field_simp [hmR_pos.ne']
    have hpart := Finset.sum_sdiff (f := fun u : Fin m ↦ (B.degree (Sum.inl u) : ℝ))
      (Finset.subset_univ U')
    rw [htot] at hpart
    have hhandR : ∑ v : Fin n, (d' v : ℝ) = ∑ u ∈ U', (B.degree (Sum.inl u) : ℝ) := by
      exact_mod_cast hhand
    rw [← hhandR] at hpart
    have hsum_eq : ∑ u ∈ Finset.univ \ U', (B.degree (Sum.inl u) : ℝ) +
        ∑ v : Fin n, (d' v : ℝ) = (e : ℝ) := hpart
    calc (e : ℝ) / 2 = (e : ℝ) - (e : ℝ) / 2 := by ring
      _ < (e : ℝ) - ∑ u ∈ Finset.univ \ U', (B.degree (Sum.inl u) : ℝ) := by linarith [hcompl]
      _ = ∑ v : Fin n, (d' v : ℝ) := by rw [← hsum_eq]; ring
  let Paths4 := Finset.univ.filter fun t : Fin n × Fin m × Fin m × Fin n × Fin n ↦
    let ⟨v, u₁, u₂, v₁, v₂⟩ := t
    u₁ ∈ U' ∧ u₂ ∈ U' ∧ u₁ ≠ u₂ ∧ v₁ ≠ v ∧ v₂ ≠ v ∧ v₁ ≠ v₂ ∧
      B.Adj (Sum.inl u₁) (Sum.inr v) ∧ B.Adj (Sum.inl u₂) (Sum.inr v) ∧
      B.Adj (Sum.inl u₁) (Sum.inr v₁) ∧ B.Adj (Sum.inl u₂) (Sum.inr v₂)
  have hPaths4_upper : (Paths4.card : ℝ) ≤ (ℓ : ℝ) * (n : ℝ) ^ 2 := by
    let VPairs := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
    have hfib : Paths4.card =
        ∑ p ∈ VPairs, (Paths4.filter fun t ↦ (t.2.2.2.1, t.2.2.2.2) = p).card :=
      Finset.card_eq_sum_card_fiberwise fun t ht ↦ by
        obtain ⟨_, _, _, _, _, hv12, _⟩ := (Finset.mem_filter.mp ht).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv12⟩
    have hfib_le : ∀ p ∈ VPairs,
        (Paths4.filter fun t ↦ (t.2.2.2.1, t.2.2.2.2) = p).card ≤ ℓ := by
      intro ⟨v₁, v₂⟩ hp
      have hv12 : v₁ ≠ v₂ := (Finset.mem_filter.mp hp).2
      let L4 := Finset.univ.filter fun q : Fin m × Fin n × Fin m ↦
        q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
          B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
          B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)
      have hinj : (Paths4.filter fun t ↦ (t.2.2.2.1, t.2.2.2.2) = (v₁, v₂)).card ≤ L4.card := by
        refine Finset.card_le_card_of_injOn (fun t ↦ (t.2.1, t.1, t.2.2.1)) ?_ ?_
        · intro ⟨v, u₁, u₂, v₁', v₂'⟩ ht
          obtain ⟨htP, heq⟩ := Finset.mem_filter.mp ht
          obtain ⟨_, _, hu12, hvv₁, hvv₂, _, hu₁v, hu₂v, hu₁v₁, hu₂v₂⟩ :=
            (Finset.mem_filter.mp htP).2
          have hv1_eq : v₁' = v₁ := (Prod.mk.inj heq).1
          have hv2_eq : v₂' = v₂ := (Prod.mk.inj heq).2
          subst hv1_eq; subst hv2_eq
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hu12, hvv₁.symm, hvv₂.symm, hu₁v₁, hu₁v, hu₂v, hu₂v₂⟩)
        · intro t₁ ht₁ t₂ ht₂ hq
          have heq1 := (Finset.mem_filter.mp ht₁).2
          have heq2 := (Finset.mem_filter.mp ht₂).2
          have h1 := congrArg Prod.fst hq
          have h2 := congrArg (fun z : Fin m × Fin n × Fin m ↦ z.2.1) hq
          have h3 := congrArg (fun z : Fin m × Fin n × Fin m ↦ z.2.2) hq
          exact Prod.ext h2 (Prod.ext h1 (Prod.ext h3 (heq1.trans heq2.symm)))
      have hL4_le : L4.card ≤ ℓ := by
        rw [← Set.ncard_coe_finset]
        have hset : (L4 : Set (Fin m × Fin n × Fin m)) = {q : Fin m × Fin n × Fin m |
            q.1 ≠ q.2.2 ∧ q.2.1 ≠ v₁ ∧ q.2.1 ≠ v₂ ∧
              B.Adj (Sum.inl q.1) (Sum.inr v₁) ∧ B.Adj (Sum.inl q.1) (Sum.inr q.2.1) ∧
              B.Adj (Sum.inl q.2.2) (Sum.inr q.2.1) ∧ B.Adj (Sum.inl q.2.2) (Sum.inr v₂)} := by
          ext q; simp [L4]
        rw [hset]
        exact card_lengthFourTuples_le_of_avoidsP4Power hav hv12
      exact hinj.trans hL4_le
    have hVPairs_le : (VPairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hnat : VPairs.card ≤ n ^ 2 :=
        (Finset.card_filter_le _ _).trans_eq (by simp [sq])
      exact_mod_cast hnat
    have hcard_le : Paths4.card ≤ VPairs.card * ℓ := by
      rw [hfib]
      exact (Finset.sum_le_sum hfib_le).trans_eq (by rw [Finset.sum_const, smul_eq_mul])
    have hcardR : (Paths4.card : ℝ) ≤ (VPairs.card : ℝ) * (ℓ : ℝ) := by exact_mod_cast hcard_le
    nlinarith
  have hPaths4_lower : (e : ℝ) ^ 4 / (256 * (m : ℝ) ^ 2 * (n : ℝ)) < (Paths4.card : ℝ) := by
    have hfib_v : Paths4.card = ∑ v : Fin n, (Paths4.filter fun t ↦ t.1 = v).card :=
      Finset.card_eq_sum_card_fiberwise fun t _ ↦ Finset.mem_univ t.1
    have hper_v : ∀ v : Fin n,
        ((d' v * (d' v - 1) : ℕ) : ℝ) * (((e : ℝ) / (2 * (m : ℝ)) - 1) *
          ((e : ℝ) / (2 * (m : ℝ)) - 2)) ≤
          ((Paths4.filter fun t ↦ t.1 = v).card : ℝ) := by
      intro v
      let N' := U'.filter fun u : Fin m ↦ B.Adj (Sum.inl u) (Sum.inr v)
      let PairsU := N'.offDiag
      have hPairsU_card : PairsU.card = d' v * (d' v - 1) := by
        rw [Finset.offDiag_card, Nat.mul_sub_one]
      let Fibers (p : Fin m × Fin m) :=
        (Paths4.filter fun t ↦ t.1 = v).filter fun t ↦ (t.2.1, t.2.2.1) = p
      have hfib_u : (Paths4.filter fun t ↦ t.1 = v).card =
          ∑ p ∈ PairsU, (Fibers p).card :=
        Finset.card_eq_sum_card_fiberwise fun t ht ↦ by
          obtain ⟨htP, hv_eq⟩ := Finset.mem_filter.mp ht
          obtain ⟨hu1U, hu2U, hu12, _, _, _, hu1v, hu2v, _, _⟩ := (Finset.mem_filter.mp htP).2
          subst hv_eq
          exact Finset.mem_offDiag.mpr ⟨Finset.mem_filter.mpr ⟨hu1U, hu1v⟩,
            Finset.mem_filter.mpr ⟨hu2U, hu2v⟩, hu12⟩
      have hper_u : ∀ p ∈ PairsU,
          ((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2) ≤
            ((Fibers p).card : ℝ) := by
        intro ⟨u₁, u₂⟩ hp
        obtain ⟨hu1N, hu2N, hu12⟩ := Finset.mem_offDiag.mp hp
        have hu1U : u₁ ∈ U' := (Finset.mem_filter.mp hu1N).1
        have hu2U : u₂ ∈ U' := (Finset.mem_filter.mp hu2N).1
        have hu1v : B.Adj (Sum.inl u₁) (Sum.inr v) := (Finset.mem_filter.mp hu1N).2
        have hu2v : B.Adj (Sum.inl u₂) (Sum.inr v) := (Finset.mem_filter.mp hu2N).2
        let V1 := (Finset.univ.erase v).filter fun v₁ : Fin n ↦ B.Adj (Sum.inl u₁) (Sum.inr v₁)
        have hV1_ge : (e : ℝ) / (2 * (m : ℝ)) - 1 ≤ (V1.card : ℝ) := by
          have hdeg_le : B.degree (Sum.inl u₁) ≤ V1.card + 1 := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : B.neighborFinset (Sum.inl u₁) ⊆ insert (Sum.inr v) (V1.image Sum.inr) := by
              intro y hy
              have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
              rcases hav.1 _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
              · obtain ⟨v₁, hv₁_eq⟩ := Sum.isRight_iff.mp hyR
                subst hv₁_eq
                by_cases hv1v : v₁ = v
                · subst hv1v; exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
                    ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv1v, Finset.mem_univ _⟩,
                      hadj⟩, rfl⟩)
              · simp at hL
            exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
              (Nat.add_le_add_right Finset.card_image_le 1))
          have hdeg_u1 : (e : ℝ) / (2 * (m : ℝ)) ≤ (B.degree (Sum.inl u₁) : ℝ) :=
            (Finset.mem_filter.mp hu1U).2
          have hcast : (B.degree (Sum.inl u₁) : ℝ) ≤ (V1.card : ℝ) + 1 := by exact_mod_cast hdeg_le
          linarith
        have hV1_nn : 0 ≤ (e : ℝ) / (2 * (m : ℝ)) - 1 := by
          rw [sub_nonneg, one_le_div (by positivity)]; exact_mod_cast (by omega : 2 * m ≤ e)
        have hfib_v1 : (Fibers (u₁, u₂)).card =
            ∑ v₁ ∈ V1, ((Fibers (u₁, u₂)).filter fun t ↦ t.2.2.2.1 = v₁).card :=
          Finset.card_eq_sum_card_fiberwise fun t ht ↦ by
            obtain ⟨htv, heq⟩ := Finset.mem_filter.mp ht
            obtain ⟨htP, hv_eq⟩ := Finset.mem_filter.mp htv
            obtain ⟨_, _, _, hv1v, _, _, _, _, hu1v1, _⟩ := (Finset.mem_filter.mp htP).2
            have hu1_eq : t.2.1 = u₁ := (Prod.mk.inj heq).1
            rw [hv_eq] at hv1v; rw [hu1_eq] at hu1v1
            exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv1v, Finset.mem_univ _⟩, hu1v1⟩
        have hper_v1 : ∀ v₁ ∈ V1,
            (e : ℝ) / (2 * (m : ℝ)) - 2 ≤
              (((Fibers (u₁, u₂)).filter fun t ↦ t.2.2.2.1 = v₁).card : ℝ) := by
          intro v₁ hv₁
          obtain ⟨hv1_er, hu1v1⟩ := Finset.mem_filter.mp hv₁
          have hv1v : v₁ ≠ v := (Finset.mem_erase.mp hv1_er).1
          let V2 := ((Finset.univ.erase v).erase v₁).filter fun v₂ : Fin n ↦
            B.Adj (Sum.inl u₂) (Sum.inr v₂)
          have hV2_ge : (e : ℝ) / (2 * (m : ℝ)) - 2 ≤ (V2.card : ℝ) := by
            have hdeg_le : B.degree (Sum.inl u₂) ≤ V2.card + 2 := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]
              have hsub : B.neighborFinset (Sum.inl u₂) ⊆
                  insert (Sum.inr v) (insert (Sum.inr v₁) (V2.image Sum.inr)) := by
                intro y hy
                have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
                rcases hav.1 _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
                · obtain ⟨v₂, hv₂_eq⟩ := Sum.isRight_iff.mp hyR
                  subst hv₂_eq
                  by_cases hv2v : v₂ = v
                  · subst hv2v; exact Finset.mem_insert_self _ _
                  · by_cases hv2v1 : v₂ = v₁
                    · subst hv2v1; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                        (Finset.mem_image.mpr ⟨v₂, Finset.mem_filter.mpr
                          ⟨Finset.mem_erase.mpr ⟨hv2v1, Finset.mem_erase.mpr
                            ⟨hv2v, Finset.mem_univ _⟩⟩, hadj⟩, rfl⟩))
                · simp at hL
              exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
                (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans
                  (Nat.add_le_add_right Finset.card_image_le 1)) 1))
            have hdeg_u2 : (e : ℝ) / (2 * (m : ℝ)) ≤ (B.degree (Sum.inl u₂) : ℝ) :=
              (Finset.mem_filter.mp hu2U).2
            have hcast : (B.degree (Sum.inl u₂) : ℝ) ≤ (V2.card : ℝ) + 2 := by
              exact_mod_cast hdeg_le
            linarith
          have hV2_le : V2.card ≤ ((Fibers (u₁, u₂)).filter fun t ↦ t.2.2.2.1 = v₁).card := by
            refine Finset.card_le_card_of_injOn
              (fun v₂ ↦ (v, u₁, u₂, v₁, v₂)) (fun v₂ hv₂ ↦ ?_)
              (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2).2)
            obtain ⟨hv2_er, hu2v2⟩ := Finset.mem_filter.mp hv₂
            have hv2v1 : v₂ ≠ v₁ := (Finset.mem_erase.mp hv2_er).1
            have hv2v : v₂ ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hv2_er).2).1
            exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1U, hu2U, hu12, hv1v, hv2v,
                  hv2v1.symm, hu1v, hu2v, hu1v1, hu2v2⟩, rfl⟩, rfl⟩, rfl⟩)
          exact hV2_ge.trans (Nat.cast_le.mpr hV2_le)
        have hV2_nn : 0 ≤ (e : ℝ) / (2 * (m : ℝ)) - 2 := by
          rw [sub_nonneg, le_div_iff₀ (by positivity)]
          have h4m : (4 : ℝ) * (m : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 4 * m ≤ e)
          linarith
        have hsum_v1 : ((Fibers (u₁, u₂)).card : ℝ) ≥
            (V1.card : ℝ) * ((e : ℝ) / (2 * (m : ℝ)) - 2) := by
          rw [hfib_v1, Nat.cast_sum]
          calc ∑ v₁ ∈ V1, (((Fibers (u₁, u₂)).filter fun t ↦ t.2.2.2.1 = v₁).card : ℝ)
              ≥ ∑ _v₁ ∈ V1, ((e : ℝ) / (2 * (m : ℝ)) - 2) := Finset.sum_le_sum hper_v1
            _ = (V1.card : ℝ) * ((e : ℝ) / (2 * (m : ℝ)) - 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hV1_ge hV2_nn).trans hsum_v1
      rw [hfib_u, Nat.cast_sum]
      calc ((d' v * (d' v - 1) : ℕ) : ℝ) *
              (((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2))
          = ∑ _p ∈ PairsU, (((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hPairsU_card]
        _ ≤ ∑ p ∈ PairsU, ((Fibers p).card : ℝ) := Finset.sum_le_sum hper_u
    have hem_ratio : (3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2 ≤
        ((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2) := by
      have hem10 : 10 * (m : ℝ) ≤ (e : ℝ) := by exact_mod_cast hem
      have hpos2m : 0 < 2 * (m : ℝ) := by positivity
      have hcancel : 2 * (m : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) = (e : ℝ) :=
        mul_div_cancel₀ _ hpos2m.ne'
      have h1 : (4 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) ≤ (e : ℝ) / (2 * (m : ℝ)) - 1 := by
        rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hpos2m]
        nlinarith
      have h2 : (3 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) ≤ (e : ℝ) / (2 * (m : ℝ)) - 2 := by
        rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hpos2m]
        nlinarith
      have h1_nn : 0 ≤ (4 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) := by positivity
      have h2_nn : 0 ≤ (3 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ))) := by positivity
      calc (3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2
          = ((4 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ)))) *
              ((3 / 5 : ℝ) * ((e : ℝ) / (2 * (m : ℝ)))) := by ring
        _ ≤ ((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2) :=
            mul_le_mul h1 h2 h2_nn (h1_nn.trans h1)
    have hcs : (∑ v : Fin n, (d' v : ℝ)) ^ 2 ≤
        (n : ℝ) * ∑ v : Fin n, (d' v : ℝ) ^ 2 := by
      have hnn : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, ((d' u : ℝ) - (d' v : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : ∑ u : Fin n, ∑ v : Fin n, ((d' u : ℝ) - (d' v : ℝ)) ^ 2 =
          2 * ((n : ℝ) * ∑ v : Fin n, (d' v : ℝ) ^ 2) - 2 * (∑ v : Fin n, (d' v : ℝ)) ^ 2 := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        have hmid : ∑ x : Fin n, 2 * (d' x : ℝ) * ∑ i : Fin n, (d' i : ℝ) =
            2 * (∑ i : Fin n, (d' i : ℝ)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          ring
        rw [hmid]
        ring
      linarith
    have hsum_pairs : 3 * (e : ℝ) ^ 2 / (20 * (n : ℝ)) <
        ∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ) := by
      have hcast_id : ∀ v : Fin n,
          ((d' v * (d' v - 1) : ℕ) : ℝ) = (d' v : ℝ) ^ 2 - (d' v : ℝ) := fun v ↦ by
        rcases Nat.eq_zero_or_pos (d' v) with h0 | hpos
        · simp [h0]
        · rw [Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_one]; ring
      simp_rw [hcast_id, Finset.sum_sub_distrib]
      have hsq_gt : ((e : ℝ) / 2) ^ 2 < (∑ v : Fin n, (d' v : ℝ)) ^ 2 :=
        pow_lt_pow_left₀ hsum_d' (by positivity) (by decide)
      have hen10 : 10 * (n : ℝ) ≤ (e : ℝ) := by exact_mod_cast hen
      have hsum_le_e : ∑ v : Fin n, (d' v : ℝ) ≤ (e : ℝ) := by
        have h1 : ∀ v : Fin n, d' v ≤ (Finset.univ.filter fun u : Fin m ↦
            B.Adj (Sum.inl u) (Sum.inr v)).card := fun v ↦
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ U'))
        have h2 : ∑ v : Fin n, (Finset.univ.filter fun u : Fin m ↦
            B.Adj (Sum.inl u) (Sum.inr v)).card = ∑ u : Fin m, B.degree (Sum.inl u) := by
          simp only [Finset.card_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun v _ ↦ Sum.inr v)
            (fun v hv ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
              (Finset.mem_filter.mp hv).2)
            (fun _ _ _ _ h ↦ Sum.inr.inj h)
            (fun y hy ↦ ?_)
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          rcases hav.1 _ _ hadj with ⟨_, hyR⟩ | ⟨hL, _⟩
          · obtain ⟨v, rfl⟩ := Sum.isRight_iff.mp hyR
            exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
          · simp at hL
        exact_mod_cast ((Finset.sum_le_sum fun v _ ↦ h1 v).trans_eq h2).trans_eq
          (sum_degree_left_eq_ncard_edgeSet B hav.1)
      have hsum_sq_gt : (e : ℝ) ^ 2 / (4 * (n : ℝ)) < ∑ v : Fin n, (d' v : ℝ) ^ 2 := by
        rw [div_lt_iff₀ (by positivity)]; linarith
      have hdiff_gt : (e : ℝ) ^ 2 / (4 * (n : ℝ)) - (e : ℝ) <
          (∑ v : Fin n, (d' v : ℝ) ^ 2) - ∑ v : Fin n, (d' v : ℝ) := by linarith
      have halg : 3 * (e : ℝ) ^ 2 / (20 * (n : ℝ)) ≤ (e : ℝ) ^ 2 / (4 * (n : ℝ)) - (e : ℝ) := by
        have hpos20n : 0 < 20 * (n : ℝ) := by positivity
        rw [le_sub_iff_add_le, ← mul_le_mul_iff_left₀ hpos20n, add_mul]
        have hc3 : (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) * (20 * (n : ℝ)) = 3 * (e : ℝ) ^ 2 :=
          div_mul_cancel₀ _ hpos20n.ne'
        have hc4 : ((e : ℝ) ^ 2 / (4 * (n : ℝ))) * (20 * (n : ℝ)) = 5 * (e : ℝ) ^ 2 := by
          have : 20 * (n : ℝ) = (4 * (n : ℝ)) * 5 := by ring
          rw [this, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]; ring
        rw [hc3, hc4]
        nlinarith
      linarith
    have hprod_gt : (e : ℝ) ^ 4 / (256 * (m : ℝ) ^ 2 * (n : ℝ)) <
        (∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ)) *
          (((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2)) := by
      have h1 : (e : ℝ) ^ 4 / (256 * (m : ℝ) ^ 2 * (n : ℝ)) <
          (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) * ((3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2) := by
        rw [div_lt_iff₀ (by positivity)]
        have hrewrite :
            (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) * ((3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2) *
              (256 * (m : ℝ) ^ 2 * (n : ℝ)) =
            (576 / 125 : ℝ) * (e : ℝ) ^ 4 := by
          rw [div_pow]
          have hcn : (n : ℝ) * (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) = 3 * (e : ℝ) ^ 2 / 20 := by
            rw [mul_div_assoc', show 20 * (n : ℝ) = (n : ℝ) * 20 by ring,
              mul_div_mul_left _ _ hnR_pos.ne']
          have hcm : (m : ℝ) ^ 2 * ((e : ℝ) ^ 2 / (m : ℝ) ^ 2) = (e : ℝ) ^ 2 :=
            mul_div_cancel₀ _ (pow_ne_zero 2 hmR_pos.ne')
          calc (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) * ((3 / 25 : ℝ) * ((e : ℝ) ^ 2 / (m : ℝ) ^ 2)) *
                  (256 * (m : ℝ) ^ 2 * (n : ℝ))
              = (3 / 25 : ℝ) * 256 * ((n : ℝ) * (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ)))) *
                  ((m : ℝ) ^ 2 * ((e : ℝ) ^ 2 / (m : ℝ) ^ 2)) := by ring
            _ = (3 / 25 : ℝ) * 256 * (3 * (e : ℝ) ^ 2 / 20) * (e : ℝ) ^ 2 := by rw [hcn, hcm]
            _ = (576 / 125 : ℝ) * (e : ℝ) ^ 4 := by ring
        rw [hrewrite]
        have he4_pos : 0 < (e : ℝ) ^ 4 := pow_pos heR_pos 4
        linarith
      have hstep1 : (3 * (e : ℝ) ^ 2 / (20 * (n : ℝ))) * ((3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2) <
          (∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ)) * ((3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2) :=
        mul_lt_mul_of_pos_right hsum_pairs (by positivity)
      have hsum_nn : 0 ≤ ∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hstep2 : (∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ)) *
            ((3 / 25 : ℝ) * ((e : ℝ) / (m : ℝ)) ^ 2) ≤
          (∑ v : Fin n, ((d' v * (d' v - 1) : ℕ) : ℝ)) *
            (((e : ℝ) / (2 * (m : ℝ)) - 1) * ((e : ℝ) / (2 * (m : ℝ)) - 2)) :=
        mul_le_mul_of_nonneg_left hem_ratio hsum_nn
      exact h1.trans (hstep1.trans_le hstep2)
    rw [hfib_v, Nat.cast_sum]
    exact hprod_gt.trans_le ((Finset.sum_mul _ _ _).trans_le
      (Finset.sum_le_sum fun v _ ↦ hper_v v))
  have he4_lt : (e : ℝ) ^ 4 <
      (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 := by
    have h1 : (e : ℝ) ^ 4 < 256 * (ℓ : ℝ) * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
      have h := hPaths4_lower.trans_le hPaths4_upper
      rw [div_lt_iff₀ (by positivity)] at h
      linarith [show (ℓ : ℝ) * (n : ℝ) ^ 2 * (256 * (m : ℝ) ^ 2 * (n : ℝ)) =
        256 * (ℓ : ℝ) * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 by ring]
    have h4_eq :
        (4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2)) ^ 4 =
          256 * (ℓ : ℝ) * (n : ℝ) ^ 3 * (m : ℝ) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast ((ℓ : ℝ) ^ ((1 : ℝ) / 4)) 4,
        ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 4)) 4,
        ← Real.rpow_natCast ((m : ℝ) ^ ((1 : ℝ) / 2)) 4,
        ← Real.rpow_mul hℓR_pos.le, ← Real.rpow_mul hnR_pos.le, ← Real.rpow_mul hmR_pos.le]
      norm_num
    rwa [h4_eq]
  have he_lt_main : (e : ℝ) <
      4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
    (pow_lt_pow_iff_left₀ heR_pos.le hbase_nn (by decide : 4 ≠ 0)).mp he4_lt
  have hm_nn : (0 : ℝ) ≤ 10 * (m : ℝ) := by positivity
  have hn_nn : (0 : ℝ) ≤ 10 * (n : ℝ) := by positivity
  linarith

/-- **Bipartite extremal bound for avoiding `(ℓ + 1)`-fold paths of length at most `4`**:
`ex(m, n, 𝒫_{≤ 4}^{ℓ + 1}) < 4 * ℓ ^ (1 / 4) * n ^ (3 / 4) * m ^ (1 / 2) + 10 * m + 10 * n`. -/
theorem bipartiteP4ExtremalNumber_lt {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (ℓ : ℕ) :
    (bipartiteP4ExtremalNumber m n ℓ : ℝ) <
      4 * (ℓ : ℝ) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 2) +
        10 * (m : ℝ) + 10 * (n : ℝ) := by
  let S := {e : ℕ | ∃ B : SimpleGraph (Fin m ⊕ Fin n), AvoidsP4Power B ℓ ∧ B.edgeSet.ncard = e}
  have hS_ne : S.Nonempty := by
    refine ⟨0, ⊥, ⟨fun _ _ h ↦ False.elim h, fun v₁ v₂ hv12 ↦ ?_⟩, by simp⟩
    have : IsEmpty
        {p : (⊥ : SimpleGraph (Fin m ⊕ Fin n)).Walk (Sum.inr v₁) (Sum.inr v₂) //
          p.IsPath ∧ p.length ≤ 4} := ⟨fun p ↦ by
      cases p with
      | mk p _ =>
        cases p with
        | nil => exact absurd rfl hv12
        | cons h _ => exact False.elim h⟩
    simp
  have hS_bdd : BddAbove S := ⟨m * n, by
    rintro e ⟨B, hav, rfl⟩
    have h := ncard_edgeSet_bipartite_le_mul B hav.1
    rwa [Fintype.card_fin, Fintype.card_fin] at h⟩
  obtain ⟨B, hav, hB_eq⟩ := Nat.sSup_mem hS_ne hS_bdd
  change ((sSup S : ℕ) : ℝ) < _
  rw [← hB_eq]
  exact ncard_edgeSet_lt_of_avoidsP4Power hm hn B hav

end BipartiteP4Extremal

end Papers.arxiv_2312_08265
