module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Gong, Zhi-Zhong Chen, Guohui Lin,
   Zhaohui Zhan, "An Approximation Algorithm for Covering Vertices by 4^+-Paths",
   arXiv:2304.12779, https://arxiv.org/abs/2304.12779. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12779.Phase1
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Phase 2, Part A: Graph $G_1$, Saturation Weight, and Lemma 4 ($[f, g]$-Factor Reduction)

This module formalizes Step 2.1, **Definition 4 (`def04`, `main.tex:461`)**, and **Lemma 4
(`lemma04`, `main.tex:468`)** of Gong–Chen–Lin–Zhan (`arXiv:2304.12779`):

- `step21Graph`: the spanning subgraph `G₁` of `G` consisting of edges between distinct components
  of `H` with at least one bad endpoint.
- `Saturates`, `pccWeight`, `maxPCCWeight`, `IsMaxWeightPCC`, `IsMinimalMaxPCC`: bad-component
  saturation and maximum-weight / inclusion-minimal path-cycle covers (Steps 2.1–2.3).
- `auxFactorGraph`, `auxF`, `auxG`, `auxFactorWeight`: the auxiliary edge-weighted graph `G'` and
  degree bounds `[f, g]` from the proof of Lemma 4.
- `lemma04_card_verts_le`, `lemma04_ncard_edges_le`, `lemma04_forward`, `lemma04_backward`,
  `lemma04_max_eq`: exact size bounds `|V(G')| ≤ 4n`, `|E(G')| ≤ m + 4n` and equivalence between
  maximum-weight path-cycle covers of `G₁` and maximum-weight `[f, g]`-factors of `G'`.
- `lemma04_gabow_counterexample_dense` and `lemma04_gabow_repaired_bound`: documents the Case-1
  asymptotic slip in `main.tex:470, 538` (`O(min(nm, n^2) log n)` vs `O((m + n) n log n)`) and
  verifies that the repaired bound still lies within Theorem 1's per-call `O(min(m^2 n, n^4))`
  budget.
-/

public section

namespace Papers.arxiv_2304_12779

open SimpleGraph

section Step21AndWeights

variable {V : Type*}

/-- **Step 2.1 (`main.tex:454`)**: The spanning subgraph `G₁` of `G` whose edges connect vertices
in two distinct components of `H`, at least one of which is bad. -/
def Phase1Result.step21Graph {G : SimpleGraph V} (res : Phase1Result G) : SimpleGraph V where
  Adj u v :=
    G.Adj u v ∧
      ∃ K₁ ∈ res.comps, ∃ K₂ ∈ res.comps,
        K₁ ≠ K₂ ∧ u ∈ K₁.verts ∧ v ∈ K₂.verts ∧ (K₁.isBad ∨ K₂.isBad)
  symm := ⟨fun _ _ ⟨hadj, K₁, h1, K₂, h2, hne, hu, hv, hbad⟩ =>
    ⟨hadj.symm, K₂, h2, K₁, h1, hne.symm, hv, hu, hbad.symm⟩⟩
  loopless := ⟨fun x ⟨hadj, _⟩ => G.loopless.irrefl x hadj⟩

/-- `G₁` is a spanning subgraph of `G`. -/
theorem Phase1Result.step21Graph_le {G : SimpleGraph V} (res : Phase1Result G) :
    res.step21Graph ≤ G := fun _ _ h => h.1

/-- Adjacency characterization of `step21Graph`. -/
theorem Phase1Result.step21Graph_adj_iff {G : SimpleGraph V} (res : Phase1Result G) (u v : V) :
    res.step21Graph.Adj u v ↔
      G.Adj u v ∧
        ∃ K₁ ∈ res.comps, ∃ K₂ ∈ res.comps,
          K₁ ≠ K₂ ∧ u ∈ K₁.verts ∧ v ∈ K₂.verts ∧ (K₁.isBad ∨ K₂.isBad) := by rfl

/-- **Definition 4 (`def04`, `main.tex:461`)**: A spanning subgraph `C` saturates a component `K`
of `H` if at least one edge of `C` is incident to a vertex of `K`. -/
def Saturates {G : SimpleGraph V} (C : SimpleGraph V) (K : HComp G) : Prop :=
  ∃ v ∈ K.verts, ∃ w : V, C.Adj v w

/-- Characterization of `Saturates`. -/
theorem saturates_iff {G : SimpleGraph V} {C : SimpleGraph V} {K : HComp G} :
    Saturates C K ↔ ∃ v ∈ K.verts, ∃ w : V, C.Adj v w := by rfl

/-- Monotonicity of saturation under edge inclusion. -/
theorem Saturates.mono {G : SimpleGraph V} {C₁ C₂ : SimpleGraph V} {K : HComp G}
    (hle : C₁ ≤ C₂) (h : Saturates C₁ K) : Saturates C₂ K := by
  obtain ⟨v, hv, w, hvw⟩ := h
  exact ⟨v, hv, w, hle hvw⟩

/-- **Definition 4 (weight, `main.tex:464`)**: The weight of `C` is the number of bad components
of `H` saturated by `C`. -/
noncomputable def pccWeight {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) : ℕ :=
  {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K}.ncard

/-- The maximum weight of a path-cycle cover of `G₁`. -/
noncomputable def maxPCCWeight {G : SimpleGraph V} (res : Phase1Result G) : ℕ :=
  sSup {k : ℕ | ∃ C : SimpleGraph V, IsPathCycleCover res.step21Graph C ∧ pccWeight res C = k}

/-- `C` is a maximum-weight path-cycle cover of `G₁`. -/
def IsMaxWeightPCC {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) : Prop :=
  IsPathCycleCover res.step21Graph C ∧ pccWeight res C = maxPCCWeight res

/-- `C` is an inclusion-minimal maximum-weight path-cycle cover of `G₁` (after Step 2.3). -/
def IsMinimalMaxPCC {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) : Prop :=
  IsMaxWeightPCC res C ∧ ∀ C' : SimpleGraph V, C' < C → pccWeight res C' < pccWeight res C

/-- Characterization of `pccWeight`. -/
theorem pccWeight_eq {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) :
    pccWeight res C = {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K}.ncard := by rfl

/-- Characterization of `IsMaxWeightPCC`. -/
theorem isMaxWeightPCC_iff {G : SimpleGraph V} {res : Phase1Result G} {C : SimpleGraph V} :
    IsMaxWeightPCC res C ↔
      IsPathCycleCover res.step21Graph C ∧ pccWeight res C = maxPCCWeight res := by rfl

/-- Characterization of `IsMinimalMaxPCC`. -/
theorem isMinimalMaxPCC_iff {G : SimpleGraph V} {res : Phase1Result G} {C : SimpleGraph V} :
    IsMinimalMaxPCC res C ↔
      IsMaxWeightPCC res C ∧
        ∀ C' : SimpleGraph V, C' < C → pccWeight res C' < pccWeight res C := by rfl

/-- Every `pccWeight` is bounded by `res.comps.length`. -/
theorem pccWeight_le_length {G : SimpleGraph V} (res : Phase1Result G) (C : SimpleGraph V) :
    pccWeight res C ≤ res.comps.length := by
  classical
  have hsub : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K} ⊆
      (res.comps.toFinset : Set (HComp G)) := fun K hK => by
    simpa using hK.1
  calc
    pccWeight res C ≤ (res.comps.toFinset : Set (HComp G)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = res.comps.toFinset.card := Set.ncard_coe_finset _
    _ ≤ res.comps.length := List.toFinset_card_le res.comps

/-- Monotonicity of `pccWeight` under subgraph inclusion. -/
theorem pccWeight_mono {G : SimpleGraph V} (res : Phase1Result G) {C₁ C₂ : SimpleGraph V}
    (hle : C₁ ≤ C₂) : pccWeight res C₁ ≤ pccWeight res C₂ := by
  have hfin : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C₂ K}.Finite :=
    (List.finite_toSet res.comps).subset fun _ h => h.1
  exact Set.ncard_le_ncard (fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.mono hle⟩) hfin

/-- The set of achievable path-cycle cover weights is bounded above. -/
theorem bddAbove_pccWeights {G : SimpleGraph V} (res : Phase1Result G) :
    BddAbove {k : ℕ | ∃ C : SimpleGraph V,
      IsPathCycleCover res.step21Graph C ∧ pccWeight res C = k} :=
  ⟨res.comps.length, fun _ ⟨C, _, hC⟩ => hC ▸ pccWeight_le_length res C⟩

/-- Every path-cycle cover of `G₁` has weight at most `maxPCCWeight res`. -/
theorem pccWeight_le_maxPCCWeight {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsPathCycleCover res.step21Graph C) :
    pccWeight res C ≤ maxPCCWeight res :=
  le_csSup (bddAbove_pccWeights res) ⟨C, hC, rfl⟩

/-- Existence of a maximum-weight path-cycle cover of `G₁` (Step 2.2). -/
theorem exists_maxWeightPCC {G : SimpleGraph V} (res : Phase1Result G) :
    ∃ C : SimpleGraph V, IsMaxWeightPCC res C := by
  have hbot : IsPathCycleCover res.step21Graph ⊥ := by
    rw [isPathCycleCover_iff]
    exact ⟨bot_le, fun v => by simp⟩
  have hne : {k : ℕ | ∃ C : SimpleGraph V,
      IsPathCycleCover res.step21Graph C ∧ pccWeight res C = k}.Nonempty :=
    ⟨pccWeight res ⊥, ⊥, hbot, rfl⟩
  obtain ⟨C, hC, hmax⟩ := Nat.sSup_mem hne (bddAbove_pccWeights res)
  exact ⟨C, hC, hmax⟩

/-- Existence of an inclusion-minimal maximum-weight path-cycle cover of `G₁` (Step 2.3). -/
theorem exists_minimalMaxPCC [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    ∃ C : SimpleGraph V, IsMinimalMaxPCC res C := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_maxWeightPCC res
  let S : Set ℕ := {k | ∃ C : SimpleGraph V, IsMaxWeightPCC res C ∧ C.edgeSet.ncard = k}
  have hSne : S.Nonempty := ⟨C₀.edgeSet.ncard, C₀, hC₀, rfl⟩
  let kmin := Nat.find hSne
  obtain ⟨C, hC, hCcard⟩ := Nat.find_spec hSne
  refine ⟨C, hC, fun C' hlt => ?_⟩
  have hle : C' ≤ C := le_of_lt hlt
  have hC'_pcc : IsPathCycleCover res.step21Graph C' := by
    rw [isPathCycleCover_iff]
    have hCp := (isPathCycleCover_iff.mp hC.1)
    refine ⟨hle.trans hCp.1, fun v => ?_⟩
    exact (Set.ncard_le_ncard (fun w hw => hle hw) (Set.toFinite _)).trans (hCp.2 v)
  have hw_le : pccWeight res C' ≤ pccWeight res C := pccWeight_mono res hle
  by_contra hnotlt
  have hw_eq : pccWeight res C' = pccWeight res C := by omega
  have hC'_max : IsMaxWeightPCC res C' := ⟨hC'_pcc, hw_eq.trans hC.2⟩
  have hsub : C'.edgeSet ⊂ C.edgeSet := by
    refine ⟨SimpleGraph.edgeSet_mono hle, ?_⟩
    intro hsup
    have heq : C' = C := by
      ext u v
      have hiff : s(u, v) ∈ C'.edgeSet ↔ s(u, v) ∈ C.edgeSet :=
        ⟨fun h => SimpleGraph.edgeSet_mono hle h, fun h => hsup h⟩
      simpa using hiff
    exact hlt.ne heq
  have hcard_lt : C'.edgeSet.ncard < C.edgeSet.ncard :=
    Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hmin_le : kmin ≤ C'.edgeSet.ncard := Nat.find_min' hSne ⟨C', hC'_max, rfl⟩
  omega

end Step21AndWeights

section Lemma04

variable {V : Type*}

/-- Subtype indexing the bad components of `H` in a `Phase1Result`. -/
abbrev BadIdx {G : SimpleGraph V} (res : Phase1Result G) : Type _ :=
  {B : HComp G // B ∈ res.comps ∧ B.isBad}

/-- Auxiliary vertex set `V(G') = V(G) ∪ {x_i, y_i, z_i | 1 ≤ i ≤ h}` for Lemma 4
(`main.tex:484-487`), with `0 ↦ x_i`, `1 ↦ y_i`, `2 ↦ z_i`. -/
abbrev AuxVert {G : SimpleGraph V} (res : Phase1Result G) : Type _ :=
  V ⊕ (BadIdx res × Fin 3)

/-- Auxiliary graph `G' = (V(G) ∪ X, E(G₁) ∪ F₁ ∪ F₂)` in the proof of Lemma 4 (`main.tex:484`). -/
def auxFactorGraph {G : SimpleGraph V} (res : Phase1Result G) : SimpleGraph (AuxVert res) where
  Adj a b :=
    match a, b with
    | Sum.inl u, Sum.inl v => res.step21Graph.Adj u v
    | Sum.inl v, Sum.inr (B, k) => v ∈ B.1.verts ∧ (k = 0 ∨ k = 1)
    | Sum.inr (B, k), Sum.inl v => v ∈ B.1.verts ∧ (k = 0 ∨ k = 1)
    | Sum.inr (B₁, k₁), Sum.inr (B₂, k₂) =>
      B₁ = B₂ ∧ (((k₁ = 0 ∨ k₁ = 1) ∧ k₂ = 2) ∨ (k₁ = 2 ∧ (k₂ = 0 ∨ k₂ = 1)))
  symm := ⟨by
    intro a b h
    cases a <;> cases b <;> simp only at h ⊢
    · exact h.symm
    · exact h
    · exact h
    · rcases h with ⟨hB, h | h⟩
      · exact ⟨hB.symm, Or.inr ⟨h.2, h.1⟩⟩
      · exact ⟨hB.symm, Or.inl ⟨h.2, h.1⟩⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | inl v => exact res.step21Graph.loopless.irrefl v h
    | inr p =>
      rcases p with ⟨B, k⟩
      simp only at h
      rcases h.2 with ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩ <;> omega⟩

/-- Lower degree bound `f` on `AuxVert res` (`main.tex:494-498`). -/
noncomputable def auxF {G : SimpleGraph V} (res : Phase1Result G) : AuxVert res → ℕ := by
  classical
  exact fun a =>
    match a with
    | Sum.inl v => if ∃ B : BadIdx res, v ∈ B.1.verts then 2 else 0
    | Sum.inr _ => 0

/-- Upper degree bound `g` on `AuxVert res` (`main.tex:494-498`). -/
noncomputable def auxG {G : SimpleGraph V} (res : Phase1Result G) : AuxVert res → ℕ
  | Sum.inl _ => 2
  | Sum.inr (B, k) => if k = 2 then 1 else B.1.verts.ncard

/-- The weight-`1` edge set `F₂ = {{x_i, z_i}, {y_i, z_i}}` of `G'` (`main.tex:490, 492`). -/
def auxF2Edges {G : SimpleGraph V} (res : Phase1Result G) : Set (Sym2 (AuxVert res)) :=
  {e | ∃ B : BadIdx res,
    e = s(Sum.inr (B, (0 : Fin 3)), Sum.inr (B, (2 : Fin 3))) ∨
    e = s(Sum.inr (B, (1 : Fin 3)), Sum.inr (B, (2 : Fin 3)))}

/-- Weight of an `[f, g]`-factor `F` of `G'`: number of edges of `F` in `F₂`
(`main.tex:479, 492`). -/
noncomputable def auxFactorWeight {G : SimpleGraph V} (res : Phase1Result G)
    (F : SimpleGraph (AuxVert res)) : ℕ :=
  (F.edgeSet ∩ auxF2Edges res).ncard

private theorem finite_badIdx {G : SimpleGraph V} (res : Phase1Result G) :
    Finite (BadIdx res) := by
  have hfin : ({B : HComp G | B ∈ res.comps}).Finite := List.finite_toSet res.comps
  have : Finite {B : HComp G // B ∈ res.comps} := hfin.to_subtype
  exact Finite.of_injective (fun B : BadIdx res => (⟨B.1, B.2.1⟩ : {B // B ∈ res.comps}))
    (fun _ _ h => Subtype.ext (congrArg (fun x : {B : HComp G // B ∈ res.comps} => x.1) h))

/-- Number of bad components of `H` is at most `|V| / 2`. -/
theorem two_mul_card_badIdx_le [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    2 * Nat.card (BadIdx res) ≤ Nat.card V := by
  classical
  have : Finite (BadIdx res) := finite_badIdx res
  let s : Finset (BadIdx res) := Set.toFinite (Set.univ : Set (BadIdx res)) |>.toFinset
  have hs_card : s.card = Nat.card (BadIdx res) := by
    rw [← Set.ncard_coe_finset]
    simp [s, Set.ncard_univ]
  have hdisj : (s : Set (BadIdx res)).Pairwise fun B₁ B₂ => Disjoint B₁.1.verts B₂.1.verts := by
    intro B₁ _ B₂ _ hne
    exact res.disjoint_comps B₁.2.1 B₂.2.1 (fun h => hne (Subtype.ext h))
  have hun : (⋃ B ∈ s, B.1.verts).ncard = ∑ B ∈ s, B.1.verts.ncard :=
    ncard_biUnion_finset_of_pairwiseDisjoint s (fun B => B.1.verts) hdisj
  have h2 : 2 * s.card ≤ ∑ B ∈ s, B.1.verts.ncard := by
    calc
      2 * s.card = ∑ _B ∈ s, 2 := by simp [mul_comm]
      _ ≤ ∑ B ∈ s, B.1.verts.ncard := Finset.sum_le_sum fun B _ => B.1.two_le_ncard_verts
  have hleV : (⋃ B ∈ s, B.1.verts).ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ
  omega

/-- **Lemma 4 (vertex size bound, `main.tex:538`)**: `|V(G')| ≤ 4 |V(G)|`. -/
theorem lemma04_card_verts_le [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    Nat.card (AuxVert res) ≤ 4 * Nat.card V := by
  have : Finite (BadIdx res) := finite_badIdx res
  have hsum : Nat.card (AuxVert res) = Nat.card V + Nat.card (BadIdx res × Fin 3) :=
    Nat.card_sum
  have hprod : Nat.card (BadIdx res × Fin 3) = Nat.card (BadIdx res) * 3 := by
    rw [Nat.card_prod, Nat.card_fin]
  have hbad := two_mul_card_badIdx_le res
  omega

/-- **Lemma 4 (edge size bound, `main.tex:538`)**: `|E(G')| ≤ |E(G)| + 4 |V(G)|`. -/
theorem lemma04_ncard_edges_le [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    (auxFactorGraph res).edgeSet.ncard ≤ G.edgeSet.ncard + 4 * Nat.card V := by
  classical
  have : Finite (BadIdx res) := finite_badIdx res
  -- Partition `E(G')` into `E₀` (within `V`), `F₁` (`V × {0,1}`), and `F₂` (`BadIdx × {0,1}`).
  let E₀ : Set (Sym2 (AuxVert res)) :=
    (Sym2.map Sum.inl) '' G.edgeSet
  let F₁_set : Set (Sym2 (AuxVert res)) :=
    Set.range (fun p : {v : V // ∃ B : BadIdx res, v ∈ B.1.verts} × Fin 2 =>
      let B := p.1.2.choose
      s(Sum.inl p.1.1, Sum.inr (B, ⟨p.2.1, by omega⟩)))
  let F₂_set : Set (Sym2 (AuxVert res)) :=
    Set.range (fun p : BadIdx res × Fin 2 =>
      s(Sum.inr (p.1, ⟨p.2.1, by omega⟩), Sum.inr (p.1, (2 : Fin 3))))
  have hsub : (auxFactorGraph res).edgeSet ⊆ E₀ ∪ (F₁_set ∪ F₂_set) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : (auxFactorGraph res).Adj a b := he
      cases a with
      | inl u =>
        cases b with
        | inl v =>
          refine Or.inl ⟨s(u, v), res.step21Graph_le hadj, rfl⟩
        | inr q =>
          rcases q with ⟨B, k⟩
          obtain ⟨huB, hk⟩ := hadj
          have hex : ∃ B' : BadIdx res, u ∈ B'.1.verts := ⟨B, huB⟩
          have hBeq : hex.choose = B := by
            by_contra hne
            exact Set.disjoint_left.mp (res.disjoint_comps hex.choose.2.1 B.2.1
              (fun h => hne (Subtype.ext h))) hex.choose_spec huB
          refine Or.inr (Or.inl ?_)
          rcases hk with rfl | rfl
          · refine ⟨(⟨u, hex⟩, (0 : Fin 2)), ?_⟩
            simp [hBeq]
          · refine ⟨(⟨u, hex⟩, (1 : Fin 2)), ?_⟩
            simp [hBeq]
      | inr p =>
        cases b with
        | inl v =>
          rcases p with ⟨B, k⟩
          obtain ⟨hvB, hk⟩ := hadj
          have hex : ∃ B' : BadIdx res, v ∈ B'.1.verts := ⟨B, hvB⟩
          have hBeq : hex.choose = B := by
            by_contra hne
            exact Set.disjoint_left.mp (res.disjoint_comps hex.choose.2.1 B.2.1
              (fun h => hne (Subtype.ext h))) hex.choose_spec hvB
          refine Or.inr (Or.inl ?_)
          rcases hk with rfl | rfl
          · refine ⟨(⟨v, hex⟩, (0 : Fin 2)), ?_⟩
            simp [hBeq, Sym2.eq_swap]
          · refine ⟨(⟨v, hex⟩, (1 : Fin 2)), ?_⟩
            simp [hBeq, Sym2.eq_swap]
        | inr q =>
          rcases p with ⟨B₁, k₁⟩
          rcases q with ⟨B₂, k₂⟩
          rcases hadj with ⟨rfl, ⟨h1 | h1, h2⟩ | ⟨h1, h2 | h2⟩⟩
          · subst h1; subst h2
            exact Or.inr (Or.inr ⟨(B₁, (0 : Fin 2)), rfl⟩)
          · subst h1; subst h2
            exact Or.inr (Or.inr ⟨(B₁, (1 : Fin 2)), rfl⟩)
          · subst h1; subst h2
            exact Or.inr (Or.inr ⟨(B₁, (0 : Fin 2)), by simp [Sym2.eq_swap]⟩)
          · subst h1; subst h2
            exact Or.inr (Or.inr ⟨(B₁, (1 : Fin 2)), by simp [Sym2.eq_swap]⟩)
  have hE0 : E₀.ncard ≤ G.edgeSet.ncard := Set.ncard_image_le (Set.toFinite _)
  have hF1 : F₁_set.ncard ≤ 2 * Nat.card V := by
    calc
      F₁_set.ncard ≤ Nat.card ({v : V // ∃ B : BadIdx res, v ∈ B.1.verts} × Fin 2) := by
        dsimp only [F₁_set]
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
      _ = Nat.card {v : V // ∃ B : BadIdx res, v ∈ B.1.verts} * 2 := by
        rw [Nat.card_prod, Nat.card_fin]
      _ ≤ Nat.card V * 2 :=
        Nat.mul_le_mul_right 2 (Finite.card_subtype_le _)
      _ = 2 * Nat.card V := mul_comm _ _
  have hF2 : F₂_set.ncard ≤ Nat.card V := by
    calc
      F₂_set.ncard ≤ Nat.card (BadIdx res × Fin 2) := by
        dsimp only [F₂_set]
        rw [← Set.image_univ]
        exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ _)
      _ = Nat.card (BadIdx res) * 2 := by rw [Nat.card_prod, Nat.card_fin]
      _ = 2 * Nat.card (BadIdx res) := mul_comm _ _
      _ ≤ Nat.card V := two_mul_card_badIdx_le res
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := Set.ncard_union_le E₀ (F₁_set ∪ F₂_set)
  have h3 := Set.ncard_union_le F₁_set F₂_set
  omega

/-- **Lemma 4 (forward direction, `main.tex:504-524`)**: Every path-cycle cover `C` of `G₁` lifts
to an `[f, g]`-factor `F` of `G'` with `auxFactorWeight res F ≥ pccWeight res C`. -/
theorem lemma04_forward [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {C : SimpleGraph V} (hC : IsPathCycleCover res.step21Graph C) :
    ∃ F : SimpleGraph (AuxVert res),
      IsFGFactor (auxFactorGraph res) (auxF res) (auxG res) F ∧
      pccWeight res C ≤ auxFactorWeight res F := by
  classical
  have : Finite (BadIdx res) := finite_badIdx res
  have hCp := isPathCycleCover_iff.mp hC
  -- Construct `F` as in lines 505–518 of `main.tex`.
  let F : SimpleGraph (AuxVert res) :=
    { Adj := fun a b =>
        match a, b with
        | Sum.inl u, Sum.inl v => C.Adj u v
        | Sum.inl v, Sum.inr (B, k) =>
          v ∈ B.1.verts ∧
            ((k = 0 ∧ (C.neighborSet v).ncard ≤ 1) ∨
             (k = 1 ∧ (C.neighborSet v).ncard = 0))
        | Sum.inr (B, k), Sum.inl v =>
          v ∈ B.1.verts ∧
            ((k = 0 ∧ (C.neighborSet v).ncard ≤ 1) ∨
             (k = 1 ∧ (C.neighborSet v).ncard = 0))
        | Sum.inr (B₁, k₁), Sum.inr (B₂, k₂) =>
          B₁ = B₂ ∧ Saturates C B₁.1 ∧ ((k₁ = 1 ∧ k₂ = 2) ∨ (k₁ = 2 ∧ k₂ = 1))
      symm := ⟨by
        intro a b h
        cases a <;> cases b <;> simp only at h ⊢
        · exact h.symm
        · exact h
        · exact h
        · rcases h with ⟨hB, hsat, h | h⟩
          · exact ⟨hB.symm, hB ▸ hsat, Or.inr ⟨h.2, h.1⟩⟩
          · exact ⟨hB.symm, hB ▸ hsat, Or.inl ⟨h.2, h.1⟩⟩⟩
      loopless := ⟨by
        intro a h
        cases a with
        | inl v => exact C.loopless.irrefl v h
        | inr p =>
          rcases p with ⟨B, k⟩
          simp only at h
          rcases h.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  have hF_le : F ≤ auxFactorGraph res := by
    intro a b h
    cases a <;> cases b <;> simp only [F, auxFactorGraph] at h ⊢
    · exact hCp.1 h
    · exact ⟨h.1, h.2.imp And.left And.left⟩
    · exact ⟨h.1, h.2.imp And.left And.left⟩
    · rcases h with ⟨hB, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨hB, Or.inl ⟨Or.inr h1, h2⟩⟩
      · exact ⟨hB, Or.inr ⟨h1, Or.inr h2⟩⟩
  have hF_deg : ∀ a : AuxVert res,
      auxF res a ≤ (F.neighborSet a).ncard ∧ (F.neighborSet a).ncard ≤ auxG res a := by
    intro a
    cases a with
    | inl v =>
      -- Partition `F.neighborSet (inl v)` into `inl '' C.neighborSet v` and `inr` neighbors.
      have hdv : (C.neighborSet v).ncard ≤ 2 := hCp.2 v
      by_cases hbad : ∃ B : BadIdx res, v ∈ B.1.verts
      · obtain ⟨B, hvB⟩ := hbad
        have huniqB : ∀ B' : BadIdx res, v ∈ B'.1.verts → B' = B := by
          intro B' hvB'
          by_contra hne
          exact Set.disjoint_left.mp (res.disjoint_comps B'.2.1 B.2.1
            (fun h => hne (Subtype.ext h))) hvB' hvB
        have hauxF : auxF res (Sum.inl v) = 2 := by
          simp [auxF, show ∃ B : BadIdx res, v ∈ B.1.verts from ⟨B, hvB⟩]
        have hauxG : auxG res (Sum.inl v) = 2 := rfl
        rw [hauxF, hauxG]
        have hdeg_eq : (F.neighborSet (Sum.inl v)).ncard = 2 := by
          let S_in : Set (AuxVert res) := Sum.inl '' C.neighborSet v
          have hSin_card : S_in.ncard = (C.neighborSet v).ncard :=
            Set.ncard_image_of_injective _ Sum.inl_injective
          have hcases : (C.neighborSet v).ncard = 0 ∨ (C.neighborSet v).ncard = 1 ∨
              (C.neighborSet v).ncard = 2 := by omega
          rcases hcases with hd0 | hd1 | hd2
          · have hns : F.neighborSet (Sum.inl v) =
                {Sum.inr (B, (0 : Fin 3)), Sum.inr (B, (1 : Fin 3))} := by
              ext y
              cases y with
              | inl w =>
                simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff,
                  reduceCtorEq, or_self, iff_false]
                intro hvw
                have : (C.neighborSet v).Nonempty := ⟨w, hvw⟩
                have hpos := (Set.ncard_pos (Set.toFinite _)).mpr this
                omega
              | inr q =>
                rcases q with ⟨B', k⟩
                simp only [mem_neighborSet, F, Set.mem_insert_iff, Set.mem_singleton_iff,
                  Sum.inr.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨hvB', ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
                  · exact Or.inl ⟨huniqB B' hvB', rfl⟩
                  · exact Or.inr ⟨huniqB B' hvB', rfl⟩
                · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
                  · exact ⟨hvB, Or.inl ⟨rfl, by omega⟩⟩
                  · exact ⟨hvB, Or.inr ⟨rfl, hd0⟩⟩
            rw [hns, Set.ncard_pair (by simp)]
          · have hns : F.neighborSet (Sum.inl v) =
                insert (Sum.inr (B, (0 : Fin 3))) S_in := by
              ext y
              cases y with
              | inl w =>
                simp [S_in, F]
              | inr q =>
                rcases q with ⟨B', k⟩
                simp only [mem_neighborSet, F, Set.mem_insert_iff, S_in, Set.mem_image,
                  reduceCtorEq, and_false, exists_false, or_false, Sum.inr.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨hvB', ⟨rfl, _⟩ | ⟨rfl, h0⟩⟩
                  · exact ⟨huniqB B' hvB', rfl⟩
                  · omega
                · rintro ⟨rfl, rfl⟩
                  exact ⟨hvB, Or.inl ⟨rfl, by omega⟩⟩
            rw [hns, Set.ncard_insert_of_notMem (by simp [S_in]) (Set.toFinite _), hSin_card, hd1]
          · have hns : F.neighborSet (Sum.inl v) = S_in := by
              ext y
              cases y with
              | inl w => simp [S_in, F]
              | inr q =>
                rcases q with ⟨B', k⟩
                simp only [mem_neighborSet, F, S_in, Set.mem_image, reduceCtorEq, and_false,
                  exists_false, iff_false]
                rintro ⟨_, ⟨_, h1⟩ | ⟨_, h0⟩⟩ <;> omega
            rw [hns, hSin_card, hd2]
        omega
      · have hauxF : auxF res (Sum.inl v) = 0 := by simp [auxF, hbad]
        have hauxG : auxG res (Sum.inl v) = 2 := rfl
        rw [hauxF, hauxG]
        have hns : F.neighborSet (Sum.inl v) = Sum.inl '' C.neighborSet v := by
          ext y
          cases y with
          | inl w => simp [F]
          | inr q =>
            rcases q with ⟨B', k⟩
            simp only [mem_neighborSet, F, Set.mem_image, reduceCtorEq, and_false,
              exists_false, iff_false]
            rintro ⟨hvB', _⟩
            exact hbad ⟨B', hvB'⟩
        rw [hns, Set.ncard_image_of_injective _ Sum.inl_injective]
        exact ⟨Nat.zero_le _, hdv⟩
    | inr q =>
      rcases q with ⟨B, k⟩
      refine ⟨Nat.zero_le _, ?_⟩
      fin_cases k
      · -- `k = 0` (`x_i`): neighbors are a subset of `Sum.inl '' B.1.verts`.
        have hsub : F.neighborSet (Sum.inr (B, (0 : Fin 3))) ⊆ Sum.inl '' B.1.verts := by
          intro y hy
          cases y with
          | inl v => exact ⟨v, hy.1, rfl⟩
          | inr r =>
            rcases r with ⟨B', k'⟩
            simp only [mem_neighborSet, F] at hy
            rcases hy.2.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact absurd h1 (by decide)
        calc
          (F.neighborSet (Sum.inr (B, (0 : Fin 3)))).ncard
            ≤ (Sum.inl '' B.1.verts).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = B.1.verts.ncard := Set.ncard_image_of_injective _ Sum.inl_injective
          _ = auxG res (Sum.inr (B, (0 : Fin 3))) := by simp [auxG]
      · -- `k = 1` (`y_i`): if `Saturates C B`, at least one `v ∈ B` has deg ≥ 1 so is missing!
        by_cases hsat : Saturates C B.1
        · obtain ⟨v₀, hv₀B, w₀, hv₀w₀⟩ := hsat
          have hv₀_pos : 0 < (C.neighborSet v₀).ncard :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨w₀, hv₀w₀⟩
          have hsub : F.neighborSet (Sum.inr (B, (1 : Fin 3))) ⊆
              insert (Sum.inr (B, (2 : Fin 3))) (Sum.inl '' (B.1.verts \ {v₀})) := by
            intro y hy
            cases y with
            | inl v =>
              have hvB : v ∈ B.1.verts := hy.1
              have hv0 : (C.neighborSet v).ncard = 0 := by
                rcases hy.2 with ⟨h0, _⟩ | ⟨_, h0⟩
                · exact absurd h0 (by decide)
                · exact h0
              have hvne : v ≠ v₀ := fun h => by rw [h] at hv0; omega
              exact Or.inr ⟨v, ⟨hvB, hvne⟩, rfl⟩
            | inr r =>
              rcases r with ⟨B', k'⟩
              simp only [mem_neighborSet, F] at hy
              rcases hy with ⟨rfl, _, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
              · exact Or.inl rfl
              · exact absurd h1 (by decide)
          have hcard : (insert (Sum.inr (B, (2 : Fin 3)))
              (Sum.inl '' (B.1.verts \ {v₀})) : Set (AuxVert res)).ncard = B.1.verts.ncard := by
            rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
              Set.ncard_image_of_injective _ Sum.inl_injective,
              Set.ncard_sdiff_singleton_of_mem hv₀B]
            have hpos : 0 < B.1.verts.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, hv₀B⟩
            omega
          calc
            (F.neighborSet (Sum.inr (B, (1 : Fin 3)))).ncard
              ≤ (insert (Sum.inr (B, (2 : Fin 3)))
                  (Sum.inl '' (B.1.verts \ {v₀})) : Set (AuxVert res)).ncard :=
                Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = B.1.verts.ncard := hcard
            _ = auxG res (Sum.inr (B, (1 : Fin 3))) := by simp [auxG]
        · have hsub : F.neighborSet (Sum.inr (B, (1 : Fin 3))) ⊆ Sum.inl '' B.1.verts := by
            intro y hy
            cases y with
            | inl v => exact ⟨v, hy.1, rfl⟩
            | inr r =>
              rcases r with ⟨B', k'⟩
              simp only [mem_neighborSet, F] at hy
              exact absurd hy.2.1 hsat
          calc
            (F.neighborSet (Sum.inr (B, (1 : Fin 3)))).ncard
              ≤ (Sum.inl '' B.1.verts).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ = B.1.verts.ncard := Set.ncard_image_of_injective _ Sum.inl_injective
            _ = auxG res (Sum.inr (B, (1 : Fin 3))) := by simp [auxG]
      · -- `k = 2` (`z_i`): at most one neighbor `Sum.inr (B, 1)`.
        have hsub : F.neighborSet (Sum.inr (B, (2 : Fin 3))) ⊆ {Sum.inr (B, (1 : Fin 3))} := by
          intro y hy
          cases y with
          | inl v =>
            simp only [mem_neighborSet, F] at hy
            rcases hy.2 with ⟨h0, _⟩ | ⟨h0, _⟩ <;> exact absurd h0 (by decide)
          | inr r =>
            rcases r with ⟨B', k'⟩
            simp only [mem_neighborSet, F] at hy
            rcases hy with ⟨rfl, _, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
            · exact absurd h1 (by decide)
            · rfl
        calc
          (F.neighborSet (Sum.inr (B, (2 : Fin 3)))).ncard
            ≤ ({Sum.inr (B, (1 : Fin 3))} : Set (AuxVert res)).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton _
          _ = auxG res (Sum.inr (B, (2 : Fin 3))) := by simp [auxG]
  -- Weight bound: every saturated bad component `B` contributes `{y_i, z_i} ∈ F.edgeSet ∩ F₂`.
  let emb : {K : HComp G // K ∈ res.comps ∧ K.isBad ∧ Saturates C K} → Sym2 (AuxVert res) :=
    fun K => s(Sum.inr (⟨K.1, K.2.1, K.2.2.1⟩, (1 : Fin 3)),
               Sum.inr (⟨K.1, K.2.1, K.2.2.1⟩, (2 : Fin 3)))
  have hemb_inj : Function.Injective emb := by
    intro K₁ K₂ h
    simp only [emb, Sym2.eq_iff, Sum.inr.injEq, Prod.mk.injEq] at h
    rcases h with ⟨⟨hB, _⟩, _⟩ | ⟨⟨_, h12⟩, _⟩
    · exact Subtype.ext (congrArg (fun x : BadIdx res => x.1) hB)
    · exact absurd h12 (by decide)
  have hemb_mem : ∀ K, emb K ∈ F.edgeSet ∩ auxF2Edges res := by
    intro K
    refine ⟨?_, ⟨⟨K.1, K.2.1, K.2.2.1⟩, Or.inr rfl⟩⟩
    exact ⟨rfl, K.2.2.2, Or.inl ⟨rfl, rfl⟩⟩
  have hwt : pccWeight res C ≤ auxFactorWeight res F := by
    have hfinS : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K}.Finite :=
      (List.finite_toSet res.comps).subset fun _ h => h.1
    have hfinE : (F.edgeSet ∩ auxF2Edges res).Finite := Set.toFinite _
    have : Finite {K : HComp G // K ∈ res.comps ∧ K.isBad ∧ Saturates C K} := hfinS.to_subtype
    calc
      pccWeight res C = Nat.card {K : HComp G // K ∈ res.comps ∧ K.isBad ∧ Saturates C K} :=
        (Nat.card_coe_set_eq _).symm
      _ = (Set.range emb).ncard := by
        rw [Set.ncard_range_of_injective hemb_inj]
      _ ≤ (F.edgeSet ∩ auxF2Edges res).ncard := by
        refine Set.ncard_le_ncard ?_ hfinE
        rintro _ ⟨K, rfl⟩
        exact hemb_mem K
  exact ⟨F, (isFGFactor_iff).mpr ⟨hF_le, hF_deg⟩, hwt⟩

/-- **Lemma 4 (backward direction, `main.tex:526-535`)**: Restricting any `[f, g]`-factor `F` of
`G'` to `E(G₁)` yields a path-cycle cover `C` of `G₁` with
`auxFactorWeight res F ≤ pccWeight res C`. -/
theorem lemma04_backward [Finite V] {G : SimpleGraph V} (res : Phase1Result G)
    {F : SimpleGraph (AuxVert res)}
    (hF : IsFGFactor (auxFactorGraph res) (auxF res) (auxG res) F) :
    ∃ C : SimpleGraph V,
      IsPathCycleCover res.step21Graph C ∧
      auxFactorWeight res F ≤ pccWeight res C := by
  classical
  have : Finite (BadIdx res) := finite_badIdx res
  have hFp := isFGFactor_iff.mp hF
  let C : SimpleGraph V :=
    { Adj := fun u v => F.Adj (Sum.inl u) (Sum.inl v)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun v h => F.loopless.irrefl (Sum.inl v) h⟩ }
  have hC_pcc : IsPathCycleCover res.step21Graph C := by
    rw [isPathCycleCover_iff]
    refine ⟨fun u v huv => hFp.1 huv, fun v => ?_⟩
    have hsub : Sum.inl '' C.neighborSet v ⊆ F.neighborSet (Sum.inl v) := by
      rintro _ ⟨w, hw, rfl⟩
      exact hw
    calc
      (C.neighborSet v).ncard = (Sum.inl '' C.neighborSet v).ncard :=
        (Set.ncard_image_of_injective _ Sum.inl_injective).symm
      _ ≤ (F.neighborSet (Sum.inl v)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ auxG res (Sum.inl v) := (hFp.2 (Sum.inl v)).2
      _ = 2 := rfl
  -- Every `B` with `{x_i, z_i} ∈ F` or `{y_i, z_i} ∈ F` is saturated by `C`.
  have hsat_of_F2 : ∀ B : BadIdx res,
      (F.Adj (Sum.inr (B, (0 : Fin 3))) (Sum.inr (B, (2 : Fin 3))) ∨
       F.Adj (Sum.inr (B, (1 : Fin 3))) (Sum.inr (B, (2 : Fin 3)))) →
      Saturates C B.1 := by
    intro B hxz
    have hstep : ∀ k : Fin 3, (k = 0 ∨ k = 1) →
        F.Adj (Sum.inr (B, k)) (Sum.inr (B, (2 : Fin 3))) → Saturates C B.1 := by
      intro k hk hadj
      have hdeg_k : (F.neighborSet (Sum.inr (B, k))).ncard ≤ B.1.verts.ncard := by
        have := (hFp.2 (Sum.inr (B, k))).2
        have hk2 : k ≠ 2 := by rcases hk with rfl | rfl <;> decide
        simpa [auxG, hk2] using this
      -- If every `v ∈ B.1.verts` were adjacent to `(B, k)` in `F`, then `(B, k)` would have
      -- `|V(B)| + 1` neighbors in `F` (including `(B, 2)`), contradicting `g(B, k) = |V(B)|`.
      have hex_miss : ∃ v ∈ B.1.verts, ¬F.Adj (Sum.inl v) (Sum.inr (B, k)) := by
        by_contra hall
        push Not at hall
        have hsub : insert (Sum.inr (B, (2 : Fin 3))) (Sum.inl '' B.1.verts) ⊆
            F.neighborSet (Sum.inr (B, k)) := by
          intro y hy
          rcases hy with rfl | ⟨v, hvB, rfl⟩
          · exact hadj
          · exact (hall v hvB).symm
        have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
          Set.ncard_image_of_injective _ Sum.inl_injective] at hcard
        omega
      obtain ⟨v, hvB, hnot_k⟩ := hex_miss
      have hdeg_v : 2 ≤ (F.neighborSet (Sum.inl v)).ncard := by
        have := (hFp.2 (Sum.inl v)).1
        simpa [auxF, show ∃ B' : BadIdx res, v ∈ B'.1.verts from ⟨B, hvB⟩] using this
      -- At most one neighbor of `Sum.inl v` in `F` can be `Sum.inr _` (namely `(B, 1 - k)`).
      let k' : Fin 3 := if k = 0 then 1 else 0
      have huniqB : ∀ B' : BadIdx res, v ∈ B'.1.verts → B' = B := by
        intro B' hvB'
        by_contra hne
        exact Set.disjoint_left.mp (res.disjoint_comps B'.2.1 B.2.1
          (fun h => hne (Subtype.ext h))) hvB' hvB
      have hex_inl : ∃ w : V, F.Adj (Sum.inl v) (Sum.inl w) := by
        by_contra hno
        push Not at hno
        have hsub : F.neighborSet (Sum.inl v) ⊆ {Sum.inr (B, k')} := by
          intro y hy
          cases y with
          | inl w => exact absurd hy (hno w)
          | inr r =>
            rcases r with ⟨B', j⟩
            have hyG := hFp.1 hy
            obtain ⟨hvB', hj⟩ := hyG
            have hBB' : B' = B := huniqB B' hvB'
            subst hBB'
            have hjk : j ≠ k := fun h => hnot_k (h ▸ hy)
            have hjk' : j = k' := by
              rcases hk with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [k'] at hjk ⊢
            rw [hjk']
            rfl
        have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
        rw [Set.ncard_singleton] at hle1
        omega
      obtain ⟨w, hvw⟩ := hex_inl
      exact ⟨v, hvB, w, hvw⟩
    rcases hxz with h0 | h1
    · exact hstep 0 (Or.inl rfl) h0
    · exact hstep 1 (Or.inr rfl) h1
  -- Map each edge `e ∈ F.edgeSet ∩ auxF2Edges res` injectively to its bad component `B`
  -- (injective because `g(z_i) = 1` prevents both `{x_i, z_i}` and `{y_i, z_i}` from being in `F`).
  have huniq_F2 : ∀ B : BadIdx res,
      ¬(F.Adj (Sum.inr (B, (0 : Fin 3))) (Sum.inr (B, (2 : Fin 3))) ∧
        F.Adj (Sum.inr (B, (1 : Fin 3))) (Sum.inr (B, (2 : Fin 3)))) := by
    intro B ⟨h0, h1⟩
    have hsub : ({Sum.inr (B, (0 : Fin 3)), Sum.inr (B, (1 : Fin 3))} : Set (AuxVert res)) ⊆
        F.neighborSet (Sum.inr (B, (2 : Fin 3))) := by
      intro y hy
      rcases hy with rfl | rfl
      · exact h0.symm
      · exact h1.symm
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_pair (by simp)] at hle
    have hg := (hFp.2 (Sum.inr (B, (2 : Fin 3)))).2
    simp only [auxG, ↓reduceIte] at hg
    omega
  let proj : {e : Sym2 (AuxVert res) // e ∈ F.edgeSet ∩ auxF2Edges res} → HComp G :=
    fun e => e.2.2.choose.1
  have hproj_mem : ∀ e, proj e ∈ {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K} := by
    intro e
    let B := e.2.2.choose
    have hBeq := e.2.2.choose_spec
    have hF_in : e.1 ∈ F.edgeSet := e.2.1
    have hsat : Saturates C B.1 := by
      apply hsat_of_F2 B
      rcases hBeq with h0 | h1
      · rw [h0] at hF_in; exact Or.inl hF_in
      · rw [h1] at hF_in; exact Or.inr hF_in
    exact ⟨B.2.1, B.2.2, hsat⟩
  have hproj_inj : Function.Injective proj := by
    intro e₁ e₂ heq
    have hB : e₁.2.2.choose = e₂.2.2.choose := Subtype.ext heq
    set B := e₁.2.2.choose
    have h1 := e₁.2.2.choose_spec
    have h2 : e₂.1 = s(Sum.inr (B, (0 : Fin 3)), Sum.inr (B, (2 : Fin 3))) ∨
        e₂.1 = s(Sum.inr (B, (1 : Fin 3)), Sum.inr (B, (2 : Fin 3))) := hB ▸ e₂.2.2.choose_spec
    have hF1 : e₁.1 ∈ F.edgeSet := e₁.2.1
    have hF2 : e₂.1 ∈ F.edgeSet := e₂.2.1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Subtype.ext (h1.trans h2.symm)
    · rw [h1] at hF1; rw [h2] at hF2; exact absurd ⟨hF1, hF2⟩ (huniq_F2 B)
    · rw [h1] at hF1; rw [h2] at hF2; exact absurd ⟨hF2, hF1⟩ (huniq_F2 B)
    · exact Subtype.ext (h1.trans h2.symm)
  have hwt : auxFactorWeight res F ≤ pccWeight res C := by
    have hfinE : (F.edgeSet ∩ auxF2Edges res).Finite := Set.toFinite _
    have hfinS : {K : HComp G | K ∈ res.comps ∧ K.isBad ∧ Saturates C K}.Finite :=
      (List.finite_toSet res.comps).subset fun _ h => h.1
    have : Finite {e // e ∈ F.edgeSet ∩ auxF2Edges res} := hfinE.to_subtype
    calc
      auxFactorWeight res F = Nat.card {e // e ∈ F.edgeSet ∩ auxF2Edges res} :=
        (Nat.card_coe_set_eq _).symm
      _ = (Set.range proj).ncard := (Set.ncard_range_of_injective hproj_inj).symm
      _ ≤ pccWeight res C := by
        refine Set.ncard_le_ncard ?_ hfinS
        rintro _ ⟨e, rfl⟩
        exact hproj_mem e
  exact ⟨C, hC_pcc, hwt⟩

/-- **Lemma 4 (exact maximum-weight equivalence, `main.tex:502, 536`)**: The maximum weight of an
`[f, g]`-factor of `G'` equals the maximum weight of a path-cycle cover of `G₁`. -/
theorem lemma04_max_eq [Finite V] {G : SimpleGraph V} (res : Phase1Result G) :
    sSup {k : ℕ | ∃ F : SimpleGraph (AuxVert res),
      IsFGFactor (auxFactorGraph res) (auxF res) (auxG res) F ∧
      auxFactorWeight res F = k} = maxPCCWeight res := by
  have hbddF : BddAbove {k : ℕ | ∃ F : SimpleGraph (AuxVert res),
      IsFGFactor (auxFactorGraph res) (auxF res) (auxG res) F ∧
      auxFactorWeight res F = k} := by
    refine ⟨maxPCCWeight res, ?_⟩
    rintro k ⟨F, hF, rfl⟩
    obtain ⟨C, hC, hle⟩ := lemma04_backward res hF
    exact hle.trans (pccWeight_le_maxPCCWeight res hC)
  have hneF : {k : ℕ | ∃ F : SimpleGraph (AuxVert res),
      IsFGFactor (auxFactorGraph res) (auxF res) (auxG res) F ∧
      auxFactorWeight res F = k}.Nonempty := by
    obtain ⟨C, hC⟩ := exists_maxWeightPCC res
    obtain ⟨F, hF, _⟩ := lemma04_forward res hC.1
    exact ⟨auxFactorWeight res F, F, hF, rfl⟩
  apply le_antisymm
  · refine csSup_le hneF ?_
    rintro k ⟨F, hF, rfl⟩
    obtain ⟨C, hC, hle⟩ := lemma04_backward res hF
    exact hle.trans (pccWeight_le_maxPCCWeight res hC)
  · obtain ⟨C, hC⟩ := exists_maxWeightPCC res
    obtain ⟨F, hF, hle⟩ := lemma04_forward res hC.1
    rw [← hC.2]
    exact hle.trans (le_csSup hbddF ⟨F, hF, rfl⟩)

/-- **Formalization Note on Lemma 4 (`main.tex:470, 538`)**: Disproof that Gabow's `[f, g]`-factor
time bound `m' * n' * log n'` on `n' = 4n`, `m' = m + 4n` is bounded by `O(min(nm, n^2) log n)` on
dense graphs `m = n(n - 1)/2` (`K_n`). -/
theorem lemma04_gabow_counterexample_dense :
    ∀ C : ℝ, ∃ n : ℕ, 2 ≤ n ∧
      let m : ℕ := n * (n - 1) / 2
      C * (min (n * m) (n ^ 2) : ℝ) * Real.log n <
        ((m + 4 * n) * (4 * n) : ℝ) * Real.log (4 * n) := by
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt C
  let n : ℕ := max 4 (k + 2)
  have hn2 : 2 ≤ n := by omega
  have hn4 : 4 ≤ n := le_max_left _ _
  have hnk : C < (n : ℝ) - 1 := by
    have h1 : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast le_max_right 4 (k + 2)
    linarith
  refine ⟨n, hn2, ?_⟩
  dsimp only
  let m : ℕ := n * (n - 1) / 2
  have hm_ge : n * (n - 1) ≤ 2 * m + 1 := by omega
  have hnm_ge : n ^ 2 ≤ n * m := by
    have : n ≤ m := by
      have : 2 * n ≤ n * (n - 1) := by
        have h3 : 2 ≤ n - 1 := by omega
        calc 2 * n = n * 2 := mul_comm _ _
          _ ≤ n * (n - 1) := Nat.mul_le_mul_left n h3
      omega
    nlinarith
  have hmin : (min (n * m) (n ^ 2) : ℝ) = (n : ℝ) ^ 2 := by
    have : min (n * m) (n ^ 2) = n ^ 2 := min_eq_right hnm_ge
    exact_mod_cast this
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog_le : Real.log (n : ℝ) ≤ Real.log (4 * (n : ℝ)) :=
    Real.log_le_log (by positivity) (by linarith [show (0 : ℝ) < n by positivity])
  have hm_real : ((n : ℝ) * ((n : ℝ) - 1) - 1) / 2 ≤ (m : ℝ) := by
    have h1 : (n : ℝ) * ((n : ℝ) - 1) ≤ 2 * (m : ℝ) + 1 := by
      have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hm_ge
      have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      push_cast at hcast
      rw [hsub] at hcast
      exact hcast
    linarith
  have hcoeff : C * (n : ℝ) ^ 2 < ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have h1 : (n : ℝ) - 1 < 2 * ((n : ℝ) - 1) + 16 - 2 / (n : ℝ) := by
      have : (2 : ℝ) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]
        exact_mod_cast (show 2 ≤ n by omega)
      linarith
    have h2 : ((n : ℝ) ^ 2) * ((n : ℝ) - 1) <
        ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) := by
      nlinarith
    nlinarith
  have hstep1 : C * (min (n * m) (n ^ 2) : ℝ) * Real.log (n : ℝ) <
      ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * Real.log (n : ℝ) := by
    rw [hmin]
    exact mul_lt_mul_of_pos_right hcoeff hlog_pos
  have hstep2 : ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * Real.log (n : ℝ) ≤
      ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) := by
    have hpos : 0 ≤ ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) := by positivity
    exact mul_le_mul_of_nonneg_left hlog_le hpos
  linarith

/-- **Repaired Lemma 4 asymptotic bound**: On any graph with `n ≥ 2`, `n - 1 ≤ m ≤ n^2`, Gabow's
bound `(m + 4n) * (4n) * log(4n)` satisfies both `O(min(nm, n^3) log n)` and
`≤ 288 * min(m^2 * n, n^4)`, so Theorem 1's `O(min(m^2 * n^2, n^5))` bound remains valid. -/
theorem lemma04_gabow_repaired_bound {n m : ℕ} (hn : 2 ≤ n) (hmlo : n - 1 ≤ m) (hmhi : m ≤ n ^ 2) :
    ((m + 4 * n) * (4 * n) : ℝ) * Real.log (4 * n) ≤
      288 * (min (m ^ 2 * n) (n ^ 4) : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog : Real.log (4 * (n : ℝ)) ≤ 4 * (n : ℝ) := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 * n by positivity)
    linarith
  have hm_ge_half : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have h1 : (n : ℝ) - 1 ≤ (m : ℝ) := by
      have hcast : ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmlo
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
    have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hm_add : (m : ℝ) + 4 * (n : ℝ) ≤ 9 * (m : ℝ) := by linarith
  have h1 : ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * Real.log (4 * (n : ℝ)) ≤
      144 * (m : ℝ) * (n : ℝ) ^ 2 := by
    have hpos : 0 ≤ ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) := by positivity
    have h16 : 0 ≤ (4 * (n : ℝ)) * (4 * (n : ℝ)) := by positivity
    calc
      ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * Real.log (4 * (n : ℝ))
        ≤ ((m : ℝ) + 4 * (n : ℝ)) * (4 * (n : ℝ)) * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog hpos
      _ = ((m : ℝ) + 4 * (n : ℝ)) * ((4 * (n : ℝ)) * (4 * (n : ℝ))) := by ring
      _ ≤ (9 * (m : ℝ)) * ((4 * (n : ℝ)) * (4 * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_add h16
      _ = 144 * (m : ℝ) * (n : ℝ) ^ 2 := by ring
  have hm_le_sq : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hmhi
  have hbound_n4 : 144 * (m : ℝ) * (n : ℝ) ^ 2 ≤ 288 * (n : ℝ) ^ 4 := by
    have h0 : 0 ≤ 144 * (n : ℝ) ^ 2 := by positivity
    have hle : (m : ℝ) * (144 * (n : ℝ) ^ 2) ≤ (n : ℝ) ^ 2 * (144 * (n : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_right hm_le_sq h0
    linarith [show (0 : ℝ) ≤ 144 * (n : ℝ) ^ 4 by positivity]
  have hbound_m2n : 144 * (m : ℝ) * (n : ℝ) ^ 2 ≤ 288 * ((m : ℝ) ^ 2 * (n : ℝ)) := by
    have h0 : 0 ≤ 144 * (m : ℝ) * (n : ℝ) := by positivity
    have hn_le : (n : ℝ) ≤ 2 * (m : ℝ) := by linarith
    have hle := mul_le_mul_of_nonneg_left hn_le h0
    linarith
  have hmin_cast : (min (m ^ 2 * n) (n ^ 4) : ℝ) = min ((m : ℝ) ^ 2 * (n : ℝ)) ((n : ℝ) ^ 4) := by
    simp
  rw [hmin_cast, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 288)]
  exact le_min (h1.trans hbound_m2n) (h1.trans hbound_n4)

end Lemma04

end Papers.arxiv_2304_12779
