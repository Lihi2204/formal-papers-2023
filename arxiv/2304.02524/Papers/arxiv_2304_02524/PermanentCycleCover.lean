module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Papers.arxiv_2304_02524.Defs

import CslibFrontier.Foundations.Data.Matrix.Permanent.Split
import Mathlib.Data.Fintype.Pi

/-!
# Appendix D (Part 1): Cycle-Covers, Graph `G_φ`, and Lemma 15 (`twoSAT_perm_lemma`)

This module formalizes Definitions 7 & 8 (`qpl_paper.tex:818–845`), the Cycle-Cover Permanent Lemma
(`permanent_adjMatrix_eq_sum_cycleCovers`), the weighted digraph `G_φ` (`monTwoSATPermGraph`),
**Lemma 15** (, `twoSAT_perm_lemma`), and the exact permanent identity
`perm(A(G_φ)) = 4^m · #(φ)` (`permanent_monTwoSATPermGraph`) of Laakkonen, Meichanetzidis, and van
de Wetering (`arXiv:2304.02524`, Appendix D).
-/

public section

namespace Papers.arxiv_2304_02524

open scoped BigOperators

/-! ### 1. Definitions 7 & 8, Cycle-Cover Permanent Lemma, and Graph `G_φ` -/

/-- Finite directed edge-weighted graph permitting self-loops (`Definition 7`,
`qpl_paper.tex:818–820`). -/
@[ext]
structure WeightedDigraph (V : Type*) [DecidableEq V] where
  /-- Declared directed edges `E ⊆ V × V` (self-loops allowed). -/
  edges : Finset (V × V)
  /-- Integer edge weights `w_{ij}`, vanishing outside `edges`. -/
  weight : V → V → ℤ
  /-- Non-edges carry zero weight. -/
  weight_zero : ∀ u v : V, (u, v) ∉ edges → weight u v = 0

/-- **Definition 7 (`Cycle-Cover`, `qpl_paper.tex:818–820`)**: a subset `E' ⊆ E` partitioning `V`
into simple directed cycles (including self-loops), i.e. every vertex has exact out-degree `1` and
in-degree `1` in `E'`. -/
@[expose]
def WeightedDigraph.IsCycleCover {V : Type*} [DecidableEq V] (G : WeightedDigraph V)
    (E' : Finset (V × V)) : Prop :=
  E' ⊆ G.edges ∧ (∀ u : V, ∃! v : V, (u, v) ∈ E') ∧ (∀ v : V, ∃! u : V, (u, v) ∈ E')

instance instDecidableIsCycleCover {V : Type*} [Fintype V] [DecidableEq V] (G : WeightedDigraph V) :
    DecidablePred G.IsCycleCover := fun _ ↦ by
  unfold WeightedDigraph.IsCycleCover ExistsUnique
  infer_instance

/-- Weight of a cycle-cover `E'` (`∏_{e ∈ E'} w(e)`, `Definition 7`). -/
@[expose]
def WeightedDigraph.cycleCoverWeight {V : Type*} [DecidableEq V] (G : WeightedDigraph V)
    (E' : Finset (V × V)) : ℤ :=
  ∏ e ∈ E', G.weight e.1 e.2

/-- Adjacency matrix `A_{ij} = w_{ij}` of `G : WeightedDigraph V` (`qpl_paper.tex:822–824`). -/
@[expose]
def WeightedDigraph.adjMatrix {V : Type*} [DecidableEq V] (G : WeightedDigraph V) :
    Matrix V V ℤ :=
  Matrix.of G.weight

theorem WeightedDigraph.adjMatrix_entry {V : Type*} [DecidableEq V] (G : WeightedDigraph V)
    (u v : V) : G.adjMatrix u v = G.weight u v := rfl

/-- Sum `#(G)` of weights of all cycle-covers of `G` (`qpl_paper.tex:822–824`). -/
@[expose]
def WeightedDigraph.totalCycleCoverWeight {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedDigraph V) : ℤ :=
  ∑ E' ∈ G.edges.powerset.filter G.IsCycleCover, G.cycleCoverWeight E'

/-- **Cycle-Cover Permanent Lemma (`qpl_paper.tex:822–824`)**: for any finite directed edge-weighted
graph `G` with self-loops, the permanent of `G.adjMatrix` equals the sum `#(G)` of weights of all
cycle-covers of `G`. -/
theorem permanent_adjMatrix_eq_sum_cycleCovers {V : Type*} [Fintype V] [DecidableEq V]
    (G : WeightedDigraph V) :
    G.adjMatrix.permanent = G.totalCycleCoverWeight := by
  have hperm : G.adjMatrix.permanent = ∑ σ : Equiv.Perm V, ∏ u : V, G.weight u (σ u) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    rfl
  rw [hperm, WeightedDigraph.totalCycleCoverWeight]
  have hfilt : (∑ σ : Equiv.Perm V, ∏ u : V, G.weight u (σ u)) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm V ↦ ∀ u : V, (u, σ u) ∈ G.edges),
        ∏ u : V, G.weight u (σ u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    split_ifs with h
    · rfl
    · obtain ⟨u, hu⟩ := not_forall.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ u) (G.weight_zero u (σ u) hu)
  rw [hfilt]
  let nextOf (E' : Finset (V × V)) (hE' : E' ∈ G.edges.powerset.filter G.IsCycleCover) (u : V) :
      V :=
    ((Finset.mem_filter.mp hE').2.2.1 u).exists.choose
  have hnext_mem : ∀ E' (hE' : E' ∈ G.edges.powerset.filter G.IsCycleCover) u,
      (u, nextOf E' hE' u) ∈ E' := fun E' hE' u ↦
    ((Finset.mem_filter.mp hE').2.2.1 u).exists.choose_spec
  refine Finset.sum_bij'
    (fun σ _ ↦ Finset.univ.image fun u : V ↦ (u, σ u))
    (fun E' hE' ↦
      have hcc : G.IsCycleCover E' := (Finset.mem_filter.mp hE').2
      have hf_inj : Function.Injective (nextOf E' hE') := fun u₁ u₂ heq ↦ by
        have h1 := hnext_mem E' hE' u₁
        have h2 := heq ▸ hnext_mem E' hE' u₂
        exact (hcc.2.2 (nextOf E' hE' u₁)).unique h1 h2
      Equiv.ofBijective (nextOf E' hE') (Finite.injective_iff_bijective.mp hf_inj))
    (fun σ hσ ↦ by
      have hmem := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, ?_, ?_, ?_⟩
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he; exact hmem u
      · intro e he; obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp he; exact hmem u
      · intro u
        refine ⟨σ u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩, fun v hv ↦ ?_⟩
        obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hv
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · intro v
        refine ⟨σ.symm v, Finset.mem_image.mpr ⟨σ.symm v, Finset.mem_univ _, by simp⟩,
          fun u hu ↦ ?_⟩
        obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hu
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp)
    (fun E' hE' ↦ by
      have hcc : G.IsCycleCover E' := (Finset.mem_filter.mp hE').2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ hcc.1 (hnext_mem E' hE' u)⟩)
    (fun σ hσ ↦ by
      ext u
      have himg : Finset.univ.image (fun w : V ↦ (w, σ w)) ∈
          G.edges.powerset.filter G.IsCycleCover := by
        have hmem := (Finset.mem_filter.mp hσ).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun e he ↦ ?_, ?_, ?_, ?_⟩
        · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he; exact hmem w
        · intro e he; obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp he; exact hmem w
        · intro w
          refine ⟨σ w, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, fun v hv ↦ ?_⟩
          obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hv
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · intro v
          refine ⟨σ.symm v, Finset.mem_image.mpr ⟨σ.symm v, Finset.mem_univ _, by simp⟩,
            fun w hw ↦ ?_⟩
          obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hw
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      have hmem_u := hnext_mem _ himg u
      obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hmem_u
      rcases Prod.mk.inj heq with ⟨rfl, hval⟩
      exact hval.symm)
    (fun E' hE' ↦ by
      have hcc : G.IsCycleCover E' := (Finset.mem_filter.mp hE').2
      ext ⟨u, v⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, exists_eq_left]
      change nextOf E' hE' u = v ↔ (u, v) ∈ E'
      constructor
      · rintro rfl; exact hnext_mem E' hE' u
      · intro huv; exact (hcc.2.1 u).unique (hnext_mem E' hE' u) huv)
    (fun σ _ ↦ by
      dsimp only [WeightedDigraph.cycleCoverWeight]
      rw [Finset.prod_image (fun u₁ _ u₂ _ h ↦ (Prod.mk.inj h).1)])

/-- Vertex set of `G_φ` (`qpl_paper.tex:828–829`): `n` variable vertices `Sum.inl v` and `m`
`4`-vertex clause gadgets `Sum.inr (j, k)` (`k = 0, 1` are the two inputs). -/
abbrev PermGraphVert (n m : ℕ) : Type :=
  Fin n ⊕ (Fin m × Fin 4)

/-- Clause-input vertex corresponding to slot `(j, isSecond)` in `G_φ`. -/
@[expose]
def permSlotVert {n m : ℕ} (p : Fin m × Bool) : PermGraphVert n m :=
  Sum.inr (p.1, if p.2 then 1 else 0)

theorem permSlotVert_eq {n m : ℕ} (p : Fin m × Bool) :
    permSlotVert (n := n) p = Sum.inr (p.1, if p.2 then 1 else 0) := rfl

private lemma permSlotVert_injective {n m : ℕ} :
    Function.Injective (@permSlotVert n m) := by
  rintro ⟨j₁, b₁⟩ ⟨j₂, b₂⟩ h
  simp only [permSlotVert, Sum.inr.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, hb⟩
  cases b₁ <;> cases b₂ <;> simp at hb ⊢

private lemma nodup_varSlots {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    (varSlots φ v).Nodup := by
  rw [varSlots_eq_filter]
  refine List.Nodup.filter _ ?_
  rw [List.nodup_flatMap]
  refine ⟨fun j _ ↦ by simp, ?_⟩
  refine (List.nodup_finRange φ.length).pairwise_of_forall_ne fun j₁ _ j₂ _ hne ↦ ?_
  intro x hx₁ hx₂
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
  rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> exact hne (Prod.mk.inj h).1

/-- Ordered cycle vertices `(v, c_1, …, c_{d_v})` of variable `v` in `G_φ`. -/
@[expose]
def varCycleVert {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    Fin ((varSlots φ v).length + 1) → PermGraphVert n φ.length :=
  Fin.cons (Sum.inl v) (fun r ↦ permSlotVert ((varSlots φ v)[r.1]'r.2))

@[simp] theorem varCycleVert_zero {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    varCycleVert φ v 0 = Sum.inl v := rfl

@[simp] theorem varCycleVert_succ {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n)
    (r : Fin (varSlots φ v).length) :
    varCycleVert φ v r.succ = permSlotVert ((varSlots φ v)[r.1]'r.2) := rfl

theorem varCycleVert_injective {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n) :
    Function.Injective (varCycleVert φ v) := by
  intro r₁ r₂ heq
  cases r₁ using Fin.cases with
  | zero =>
    cases r₂ using Fin.cases with
    | zero => rfl
    | succ i₂ => simp [varCycleVert, permSlotVert] at heq
  | succ i₁ =>
    cases r₂ using Fin.cases with
    | zero => simp [varCycleVert, permSlotVert] at heq
    | succ i₂ =>
      simp only [varCycleVert, Fin.cons_succ] at heq
      exact congrArg Fin.succ (Fin.ext ((nodup_varSlots φ v).getElem_inj_iff.mp
        (permSlotVert_injective heq)))

theorem varCycleVert_disjoint {n : ℕ} (φ : List (Fin n × Fin n)) {v₁ v₂ : Fin n}
    (r₁ : Fin ((varSlots φ v₁).length + 1)) (r₂ : Fin ((varSlots φ v₂).length + 1))
    (heq : varCycleVert φ v₁ r₁ = varCycleVert φ v₂ r₂) :
    v₁ = v₂ := by
  cases r₁ using Fin.cases with
  | zero =>
    cases r₂ using Fin.cases with
    | zero => simpa [varCycleVert] using heq
    | succ i₂ => simp [varCycleVert, permSlotVert] at heq
  | succ i₁ =>
    cases r₂ using Fin.cases with
    | zero => simp [varCycleVert, permSlotVert] at heq
    | succ i₂ =>
      simp only [varCycleVert, Fin.cons_succ] at heq
      have hp := permSlotVert_injective heq
      have hmem₁ : (varSlots φ v₁)[i₁.1] ∈ varSlots φ v₁ := List.getElem_mem i₁.2
      have hmem₂ : (varSlots φ v₂)[i₂.1] ∈ varSlots φ v₂ := List.getElem_mem i₂.2
      have hs₁ : slotVar φ ((varSlots φ v₁)[i₁.1]) = v₁ := by
        have h' := Eq.mp (congrArg ((varSlots φ v₁)[i₁.1] ∈ ·) (varSlots_eq_filter φ v₁)) hmem₁
        simpa using (List.mem_filter.mp h').2
      have hs₂ : slotVar φ ((varSlots φ v₂)[i₂.1]) = v₂ := by
        have h' := Eq.mp (congrArg ((varSlots φ v₂)[i₂.1] ∈ ·) (varSlots_eq_filter φ v₂)) hmem₂
        simpa using (List.mem_filter.mp h').2
      rw [← hs₁, ← hs₂, hp]

/-- Cyclic successor on `Fin (d + 1)`. -/
@[expose]
def cycleNext {d : ℕ} (r : Fin (d + 1)) : Fin (d + 1) :=
  if h : r.1 + 1 < d + 1 then ⟨r.1 + 1, h⟩ else 0

theorem cycleNext_eq_dite {d : ℕ} (r : Fin (d + 1)) :
    cycleNext r = if h : r.1 + 1 < d + 1 then ⟨r.1 + 1, h⟩ else 0 := rfl

/-- Directed edge `c_{v, r}` along the occurrence cycle of variable `v` in `G_φ`. -/
@[expose]
def varCycleEdge {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n)
    (r : Fin ((varSlots φ v).length + 1)) :
    PermGraphVert n φ.length × PermGraphVert n φ.length :=
  (varCycleVert φ v r, varCycleVert φ v (cycleNext r))

theorem varCycleEdge_eq_pair {n : ℕ} (φ : List (Fin n × Fin n)) (v : Fin n)
    (r : Fin ((varSlots φ v).length + 1)) :
    varCycleEdge φ v r = (varCycleVert φ v r, varCycleVert φ v (cycleNext r)) := rfl

/-- External edge set `E_r` of `G_φ`: all variable self-loops `s_v` and variable-cycle edges
`c_{v, r}` (`qpl_paper.tex:830–841`). -/
@[expose]
def permExtEdges {n : ℕ} (φ : List (Fin n × Fin n)) :
    Finset (PermGraphVert n φ.length × PermGraphVert n φ.length) :=
  (Finset.univ.image fun v : Fin n ↦ ((Sum.inl v : PermGraphVert n φ.length), Sum.inl v)) ∪
    Finset.univ.biUnion fun v : Fin n ↦ Finset.univ.image (varCycleEdge φ v)

theorem permExtEdges_eq_union {n : ℕ} (φ : List (Fin n × Fin n)) :
    permExtEdges φ =
      (Finset.univ.image fun v : Fin n ↦ ((Sum.inl v : PermGraphVert n φ.length), Sum.inl v)) ∪
        Finset.univ.biUnion fun v : Fin n ↦ Finset.univ.image (varCycleEdge φ v) := rfl

/-- Internal clause-gadget edge set `E_c` of `G_φ` (`qpl_paper.tex:838–841`). -/
@[expose]
def permGadgetEdges {n : ℕ} (φ : List (Fin n × Fin n)) :
    Finset (PermGraphVert n φ.length × PermGraphVert n φ.length) :=
  (Finset.univ.biUnion fun j : Fin φ.length ↦
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin 4 × Fin 4 ↦
      permClauseGadgetMatrix p.1 p.2 ≠ 0) |>.image
      fun p ↦ ((Sum.inr (j, p.1) : PermGraphVert n φ.length), Sum.inr (j, p.2)))

private lemma disjoint_permExtEdges_permGadgetEdges {n : ℕ} (φ : List (Fin n × Fin n)) :
    Disjoint (permExtEdges φ) (permGadgetEdges φ) := by
  rw [Finset.disjoint_left]
  intro e he_ext he_gad
  obtain ⟨j, _, hp_img⟩ := Finset.mem_biUnion.mp he_gad
  obtain ⟨⟨k₁, k₂⟩, hp_filt, rfl⟩ := Finset.mem_image.mp hp_img
  have hnz : permClauseGadgetMatrix k₁ k₂ ≠ 0 := (Finset.mem_filter.mp hp_filt).2
  have hk_not01 : ¬(k₁.1 < 2 ∧ k₂.1 < 2) := by
    rintro ⟨h1, h2⟩
    rcases k₁ with ⟨_ | _ | _, hk₁⟩ <;> rcases k₂ with ⟨_ | _ | _, hk₂⟩ <;>
      (simp only at h1 h2; first | omega | (apply hnz; simp [permClauseGadgetMatrix_entry]))
  simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_biUnion] at he_ext
  rcases he_ext with ⟨v, hv⟩ | ⟨v, r, hce⟩
  · simp at hv
  · apply hk_not01
    dsimp only [varCycleEdge] at hce
    rcases Prod.mk.inj hce with ⟨h1, h2⟩
    constructor
    · cases r using Fin.cases with
      | zero => simp [varCycleVert] at h1
      | succ i =>
        simp only [varCycleVert, Fin.cons_succ, permSlotVert, Sum.inr.injEq, Prod.mk.injEq] at h1
        rcases h1 with ⟨_, hk₁_eq⟩; rw [← hk₁_eq]; split_ifs <;> decide
    · obtain ⟨q, hq⟩ : ∃ q, cycleNext r = q := ⟨_, rfl⟩
      rw [hq] at h2
      cases q using Fin.cases with
      | zero => simp [varCycleVert] at h2
      | succ i =>
        simp only [varCycleVert, Fin.cons_succ, permSlotVert, Sum.inr.injEq, Prod.mk.injEq] at h2
        rcases h2 with ⟨_, hk₂_eq⟩; rw [← hk₂_eq]; split_ifs <;> decide

/-- Directed edge-weighted graph `G_φ` of a monotone `2-SAT` formula `φ` (`qpl_paper.tex:827–841`).
-/
@[expose]
def monTwoSATPermGraph {n : ℕ} (φ : List (Fin n × Fin n)) :
    WeightedDigraph (PermGraphVert n φ.length) where
  edges := permExtEdges φ ∪ permGadgetEdges φ
  weight u w :=
    if (u, w) ∈ permExtEdges φ then 1
    else
      match u, w with
      | Sum.inr (j₁, k₁), Sum.inr (j₂, k₂) =>
        if j₁ = j₂ then permClauseGadgetMatrix k₁ k₂ else 0
      | _, _ => 0
  weight_zero u w hnot := by
    simp only [Finset.mem_union, not_or] at hnot
    rw [ite_eq_right hnot.1]
    rcases u with v₁ | ⟨j₁, k₁⟩ <;> rcases w with v₂ | ⟨j₂, k₂⟩ <;> try rfl
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte]
      by_contra hnz
      apply hnot.2
      exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁,
        Finset.mem_image.mpr ⟨(k₁, k₂),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
            hnz⟩, rfl⟩⟩
    · simp [hj]

theorem monTwoSATPermGraph_weight {n : ℕ} (φ : List (Fin n × Fin n))
    (u w : PermGraphVert n φ.length) :
    (monTwoSATPermGraph φ).weight u w =
      if (u, w) ∈ permExtEdges φ then 1
      else
        match u, w with
        | Sum.inr (j₁, k₁), Sum.inr (j₂, k₂) =>
          if j₁ = j₂ then permClauseGadgetMatrix k₁ k₂ else 0
        | _, _ => 0 := rfl

/-- **Definition 8 (`Partial Cover`, `qpl_paper.tex:843–845`)**: a subset `E_r' ⊆ E_r`. -/
@[expose]
def IsPartialCover {n : ℕ} (φ : List (Fin n × Fin n))
    (Er : Finset (PermGraphVert n φ.length × PermGraphVert n φ.length)) : Prop :=
  Er ⊆ permExtEdges φ

/-- **Definition 8 (`Weight of a Partial Cover`, `qpl_paper.tex:843–845`)**: sum of cycle-cover
weights over all completions `E_r' ∪ E_c'` (`E_c' ⊆ E_c`) of `E_r'`. -/
@[expose]
def partialCoverWeight {n : ℕ} (φ : List (Fin n × Fin n))
    (Er : Finset (PermGraphVert n φ.length × PermGraphVert n φ.length)) : ℤ :=
  ∑ Ec ∈ (permGadgetEdges φ).powerset.filter (fun Ec ↦
      (monTwoSATPermGraph φ).IsCycleCover (Er ∪ Ec)),
    (monTwoSATPermGraph φ).cycleCoverWeight (Er ∪ Ec)

/-- Partitioning cycle-covers of `G_φ` by their external part `E_r' = E' ∩ E_r`
(`qpl_paper.tex:866`). -/
theorem sum_partialCoverWeight_eq_totalCycleCoverWeight {n : ℕ} (φ : List (Fin n × Fin n)) :
    (∑ Er ∈ (permExtEdges φ).powerset, partialCoverWeight φ Er) =
      (monTwoSATPermGraph φ).totalCycleCoverWeight := by
  have hdisj := disjoint_permExtEdges_permGadgetEdges φ
  dsimp only [partialCoverWeight, WeightedDigraph.totalCycleCoverWeight]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij'
    (fun p _ ↦ p.1 ∪ p.2)
    (fun E' _ ↦ ⟨E' ∩ permExtEdges φ, E' ∩ permGadgetEdges φ⟩)
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      rw [Finset.mem_powerset] at hp1
      obtain ⟨hp2_sub, hcc⟩ := Finset.mem_filter.mp hp2
      rw [Finset.mem_powerset] at hp2_sub
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, hcc⟩
      exact Finset.union_subset_union hp1 hp2_sub)
    (fun E' hE' ↦ by
      obtain ⟨hsub, hcc⟩ := Finset.mem_filter.mp hE'
      have hsub' : E' ⊆ permExtEdges φ ∪ permGadgetEdges φ := Finset.mem_powerset.mp hsub
      have hunion : (E' ∩ permExtEdges φ) ∪ (E' ∩ permGadgetEdges φ) = E' := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub']
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩⟩
      rwa [hunion])
    (fun p hp ↦ by
      obtain ⟨hp1, hp2⟩ := Finset.mem_sigma.mp hp
      rw [Finset.mem_powerset] at hp1
      have hp2_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
      have h1 : (p.1 ∪ p.2) ∩ permExtEdges φ = p.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp2_sub hdisj.symm),
          Finset.union_empty]
      have h2 : (p.1 ∪ p.2) ∩ permGadgetEdges φ = p.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2_sub,
          Finset.disjoint_iff_inter_eq_empty.mp (Disjoint.mono_left hp1 hdisj),
          Finset.empty_union]
      exact Sigma.ext h1 (heq_of_eq h2))
    (fun E' hE' ↦ by
      obtain ⟨hsub, _⟩ := Finset.mem_filter.mp hE'
      have hsub' : E' ⊆ permExtEdges φ ∪ permGadgetEdges φ := Finset.mem_powerset.mp hsub
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hsub'])
    (fun _ _ ↦ rfl)

/-! ### 2. Induced Partial Covers and Lemma 15 (`twoSAT_perm_lemma`) -/

/-- Partial cover `E_r'(x) ⊆ E_r` induced by a Boolean assignment `x : Fin n → Bool`
(`qpl_paper.tex:847`). -/
def inducedPartialCover {n : ℕ} (φ : List (Fin n × Fin n)) (x : Fin n → Bool) :
    Finset (PermGraphVert n φ.length × PermGraphVert n φ.length) :=
  Finset.univ.biUnion fun v : Fin n ↦
    if x v then Finset.univ.image (varCycleEdge φ v)
    else {((Sum.inl v : PermGraphVert n φ.length), Sum.inl v)}

/-- Evaluation of a monotone `2-SAT` clause-pair list `φ : List (Fin n × Fin n)` on `x`. -/
@[expose]
def evalMonTwoSATPairs {n : ℕ} (φ : List (Fin n × Fin n)) (x : Fin n → Bool) : Bool :=
  (List.finRange φ.length).all fun j ↦ x φ[j].1 || x φ[j].2

theorem inducedPartialCover_subset {n : ℕ} (φ : List (Fin n × Fin n)) (x : Fin n → Bool) :
    inducedPartialCover φ x ⊆ permExtEdges φ := by
  intro e he
  simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and] at he
  obtain ⟨v, hv⟩ := he
  cases hxv : x v
  · simp only [hxv, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv
    subst hv
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  · simp only [hxv, ↓reduceIte] at hv
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, hv⟩)

/-- Unique assignment recovery from `inducedPartialCover φ x` (`Lemma 15`, uniqueness). -/
theorem inducedPartialCover_injective {n : ℕ} {φ : List (Fin n × Fin n)}
    (hocc : ∀ v : Fin n, 0 < (varSlots φ v).length) :
    Function.Injective (inducedPartialCover φ) := by
  intro x₁ x₂ heq
  ext v
  have hloop_iff : ∀ x : Fin n → Bool,
      ((Sum.inl v : PermGraphVert n φ.length), Sum.inl v) ∈ inducedPartialCover φ x ↔
        x v = false := by
    intro x
    simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw⟩
      by_cases hxw : x w = true
      · simp only [hxw, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hw
        obtain ⟨r, hr⟩ := hw
        dsimp only [varCycleEdge] at hr
        rcases Prod.mk.inj hr with ⟨h1, h2⟩
        cases r using Fin.cases with
        | zero =>
          have hc0 : cycleNext (0 : Fin ((varSlots φ w).length + 1)) =
              Fin.succ ⟨0, hocc w⟩ := by
            ext; simp [cycleNext, Nat.succ_lt_succ (hocc w)]
          rw [hc0] at h2
          simp only [varCycleVert, Fin.cons_succ, permSlotVert] at h2
          cases h2
        | succ i => simp [varCycleVert, permSlotVert] at h1
      · have hxwf : x w = false := Bool.eq_false_iff.mpr hxw
        simp only [hxwf, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq,
          Sum.inl.injEq] at hw
        rcases hw with ⟨rfl, _⟩; exact hxwf
    · intro hxf
      exact ⟨v, by simp [hxf]⟩
  have hiff : (x₁ v = false) ↔ (x₂ v = false) :=
    (hloop_iff x₁).symm.trans (by rw [heq]; exact hloop_iff x₂)
  cases h1 : x₁ v <;> cases h2 : x₂ v <;> simp [h1, h2] at hiff ⊢

private def gadgetKeptRows (out₀ out₁ : Bool) : List (Fin 4) :=
  (if out₀ then [] else [0]) ++ (if out₁ then [] else [1]) ++ [2, 3]

private def gadgetKeptCols (in₀ in₁ : Bool) : List (Fin 4) :=
  (if in₀ then [] else [0]) ++ (if in₁ then [] else [1]) ++ [2, 3]

private lemma gadgetKeptRows_nodup (out₀ out₁ : Bool) : (gadgetKeptRows out₀ out₁).Nodup := by
  cases out₀ <;> cases out₁ <;> decide

private lemma gadgetKeptCols_nodup (in₀ in₁ : Bool) : (gadgetKeptCols in₀ in₁).Nodup := by
  cases in₀ <;> cases in₁ <;> decide

private lemma mem_gadgetKeptRows (out₀ out₁ : Bool) (k : Fin 4) :
    k ∈ gadgetKeptRows out₀ out₁ ↔ ¬((k = 0 ∧ out₀ = true) ∨ (k = 1 ∧ out₁ = true)) := by
  revert out₀ out₁ k; decide

private lemma mem_gadgetKeptCols (in₀ in₁ : Bool) (k : Fin 4) :
    k ∈ gadgetKeptCols in₀ in₁ ↔ ¬((k = 0 ∧ in₀ = true) ∨ (k = 1 ∧ in₁ = true)) := by
  revert in₀ in₁ k; decide

private lemma permOn_permClauseGadgetMatrix (in₀ out₀ in₁ out₁ : Bool) :
    Matrix.permOn permClauseGadgetMatrix
      (gadgetKeptRows out₀ out₁).toFinset (gadgetKeptCols in₀ in₁).toFinset =
      permClauseGadgetWeight in₀ out₀ in₁ out₁ := by
  rw [Matrix.permOn_eq_permOnList _ _ _ (gadgetKeptRows_nodup out₀ out₁)
    (gadgetKeptCols_nodup in₀ in₁), permClauseGadgetWeight_spec]
  revert in₀ out₀ in₁ out₁
  decide +kernel

private def gadgetBlockEmb {n m : ℕ} (j : Fin m) : Fin 4 ↪ PermGraphVert n m :=
  ⟨fun k ↦ Sum.inr (j, k), fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2⟩

private def permGadMatrix {n : ℕ} (φ : List (Fin n × Fin n)) :
    Matrix (PermGraphVert n φ.length) (PermGraphVert n φ.length) ℤ :=
  Matrix.of fun u w ↦
    match u, w with
    | Sum.inr (j₁, k₁), Sum.inr (j₂, k₂) =>
      if j₁ = j₂ then permClauseGadgetMatrix k₁ k₂ else 0
    | _, _ => 0

private lemma permOn_permGadMatrix_blockDiag {n : ℕ} (φ : List (Fin n × Fin n))
    (R C : Fin φ.length → Finset (Fin 4)) :
    Matrix.permOn (permGadMatrix φ)
      (Finset.univ.biUnion fun j ↦ (R j).map (gadgetBlockEmb j))
      (Finset.univ.biUnion fun j ↦ (C j).map (gadgetBlockEmb j)) =
      ∏ j : Fin φ.length, Matrix.permOn permClauseGadgetMatrix (R j) (C j) := by
  have hstep : ∀ k ≤ φ.length,
      Matrix.permOn (permGadMatrix φ)
        ((Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k).biUnion
          fun j ↦ (R j).map (gadgetBlockEmb j))
        ((Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k).biUnion
          fun j ↦ (C j).map (gadgetBlockEmb j)) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin φ.length ↦ j.1 < k),
        Matrix.permOn permClauseGadgetMatrix (R j) (C j) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hemp : (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < 0) = ∅ := by ext j; simp
      rw [hemp]
      simp [Matrix.permOn_empty_left]
    | succ k ih =>
      intro hk
      let j₀ : Fin φ.length := ⟨k, hk⟩
      have hfilt_eq : (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k + 1) =
          insert j₀ (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, j₀]; omega
      have hj₀_not : j₀ ∉ Finset.univ.filter (fun j : Fin φ.length ↦ j.1 < k) := by
        simp [j₀]
      let S₀ : Finset (PermGraphVert n φ.length) := (R j₀).map (gadgetBlockEmb j₀)
      let S_rest : Finset (PermGraphVert n φ.length) :=
        (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k).biUnion
          fun j ↦ (R j).map (gadgetBlockEmb j)
      let T₀ : Finset (PermGraphVert n φ.length) := (C j₀).map (gadgetBlockEmb j₀)
      let T_rest : Finset (PermGraphVert n φ.length) :=
        (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < k).biUnion
          fun j ↦ (C j).map (gadgetBlockEmb j)
      have hdisjS : Disjoint S₀ S_rest := by
        rw [Finset.disjoint_left]
        intro u hu₀ hu_r
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu₀
        obtain ⟨j, hj, hu_j⟩ := Finset.mem_biUnion.mp hu_r
        obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hu_j
        have hjeq : j = j₀ := (Prod.mk.inj (Sum.inr.inj heq)).1
        exact hj₀_not (hjeq ▸ hj)
      have hdisjT : Disjoint T₀ T_rest := by
        rw [Finset.disjoint_left]
        intro u hu₀ hu_r
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu₀
        obtain ⟨j, hj, hu_j⟩ := Finset.mem_biUnion.mp hu_r
        obtain ⟨b, _, heq⟩ := Finset.mem_map.mp hu_j
        have hjeq : j = j₀ := (Prod.mk.inj (Sum.inr.inj heq)).1
        exact hj₀_not (hjeq ▸ hj)
      rw [hfilt_eq, Finset.biUnion_insert, Finset.biUnion_insert,
        Finset.prod_insert hj₀_not]
      change Matrix.permOn (permGadMatrix φ) (S₀ ∪ S_rest) (T₀ ∪ T_rest) = _
      rw [Matrix.permOn_split (permGadMatrix φ) Finset.subset_union_left (T₀ ∪ T_rest)]
      rw [Finset.sum_eq_single T₀]
      · have hsS : (S₀ ∪ S_rest) \ S₀ = S_rest := Finset.union_sdiff_cancel_left hdisjS
        have hsT : (T₀ ∪ T_rest) \ T₀ = T_rest := Finset.union_sdiff_cancel_left hdisjT
        rw [hsS, hsT, ih (Nat.le_of_succ_le hk)]
        congr 1
        let lR := (R j₀).toList
        let lC := (C j₀).toList
        have hlR_nd : lR.Nodup := Finset.nodup_toList _
        have hlC_nd : lC.Nodup := Finset.nodup_toList _
        have hS₀_eq : S₀ = (lR.map (gadgetBlockEmb j₀)).toFinset := by
          ext u; simp [S₀, lR]
        have hT₀_eq : T₀ = (lC.map (gadgetBlockEmb j₀)).toFinset := by
          ext u; simp [T₀, lC]
        rw [hS₀_eq, hT₀_eq,
          Matrix.permOn_eq_permOnList _ _ _ (hlR_nd.map (gadgetBlockEmb j₀).injective)
            (hlC_nd.map (gadgetBlockEmb j₀).injective),
          show R j₀ = lR.toFinset by simp [lR],
          show C j₀ = lC.toFinset by simp [lC],
          Matrix.permOn_eq_permOnList _ _ _ hlR_nd hlC_nd]
        have hmap : ∀ (la lc : List (Fin 4)),
            Matrix.permOnList (permGadMatrix φ) (la.map (gadgetBlockEmb j₀))
              (lc.map (gadgetBlockEmb j₀)) =
              Matrix.permOnList permClauseGadgetMatrix la lc := by
          intro la
          induction la with
          | nil => intro lc; cases lc <;> rfl
          | cons a as iha =>
            intro lc
            let emb0 : Fin 4 ↪ PermGraphVert n φ.length := gadgetBlockEmb j₀
            let _ : BEq (PermGraphVert n φ.length) := instBEqOfDecidableEq
            have herase : ∀ (l : List (Fin 4)) (x : Fin 4),
                (l.map emb0).erase (emb0 x) = (l.erase x).map emb0 := by
              intro l x
              induction l with
              | nil => rfl
              | cons hd tl iht =>
                by_cases h : hd = x
                · subst h; simp
                · have hne : emb0 hd ≠ emb0 x := emb0.injective.ne h
                  simp [h, hne, iht]
            simp only [List.map_cons, Matrix.permOnList, List.map_map]
            congr 1
            refine List.map_congr_left fun b _ ↦ ?_
            refine congrArg₂ HMul.hMul ?_ ?_
            · change (if j₀ = j₀ then permClauseGadgetMatrix a b else 0) =
                permClauseGadgetMatrix a b
              simp only [↓reduceIte]
            · exact (congrArg (Matrix.permOnList (permGadMatrix φ) (as.map emb0))
                (herase lc b)).trans (iha (lc.erase b))
        exact hmap lR lC
      · intro T' hT'_mem hT'_ne
        have hT'_sub : T' ⊆ T₀ ∪ T_rest := Finset.mem_powerset.mp hT'_mem
        by_cases hsub0 : T' ⊆ T₀
        · have hex : ∃ w ∈ T₀, w ∉ T' := by
            by_contra hno; push Not at hno
            exact hT'_ne (Finset.Subset.antisymm hsub0 hno)
          obtain ⟨w, hw0, hw_not⟩ := hex
          have hw_sdiff : w ∈ (T₀ ∪ T_rest) \ T' :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hw0, hw_not⟩
          rw [Matrix.permOn_eq_zero_of_col hw_sdiff, mul_zero]
          intro u hu
          have hu_r : u ∈ S_rest := (Finset.mem_sdiff.mp hu).1 |> fun h ↦
            (Finset.mem_union.mp h).resolve_left (Finset.mem_sdiff.mp hu).2
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hw0
          obtain ⟨j, hj, hu_j⟩ := Finset.mem_biUnion.mp hu_r
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu_j
          have hne_j : j ≠ j₀ := fun heq ↦ hj₀_not (heq ▸ hj)
          dsimp only [permGadMatrix, gadgetBlockEmb, Matrix.of_apply]
          exact ite_eq_right hne_j
        · obtain ⟨w, hwT', hw_not0⟩ := Finset.not_subset.mp hsub0
          have hw_r : w ∈ T_rest := (Finset.mem_union.mp (hT'_sub hwT')).resolve_left hw_not0
          rw [Matrix.permOn_eq_zero_of_col hwT', zero_mul]
          intro u hu0
          obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hu0
          obtain ⟨j, hj, hw_j⟩ := Finset.mem_biUnion.mp hw_r
          obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hw_j
          have hne_j : j₀ ≠ j := fun heq ↦ hj₀_not (heq ▸ hj)
          dsimp only [permGadMatrix, gadgetBlockEmb, Matrix.of_apply]
          exact ite_eq_right hne_j
      · intro hnot
        exact (hnot (Finset.mem_powerset.mpr Finset.subset_union_left)).elim
  have hall : (Finset.univ.filter fun j : Fin φ.length ↦ j.1 < φ.length) = Finset.univ := by
    ext j; simp
  simpa [hall] using hstep φ.length le_rfl

private lemma partialCoverWeight_eq_permOn {n : ℕ} (φ : List (Fin n × Fin n))
    {Er : Finset (PermGraphVert n φ.length × PermGraphVert n φ.length)}
    (hEr : Er ⊆ permExtEdges φ)
    (hinj1 : Set.InjOn Prod.fst
      (Er : Set (PermGraphVert n φ.length × PermGraphVert n φ.length)))
    (hinj2 : Set.InjOn Prod.snd
      (Er : Set (PermGraphVert n φ.length × PermGraphVert n φ.length))) :
    partialCoverWeight φ Er =
      Matrix.permOn (permGadMatrix φ)
        (Finset.univ \ Er.image Prod.fst) (Finset.univ \ Er.image Prod.snd) := by
  set S' := Er.image Prod.fst
  set T' := Er.image Prod.snd
  have hdisj := disjoint_permExtEdges_permGadgetEdges φ
  have hgad_nz : ∀ u w, permGadMatrix φ u w ≠ 0 ↔ (u, w) ∈ permGadgetEdges φ := by
    intro u w
    rcases u with v₁ | ⟨j₁, k₁⟩ <;> rcases w with v₂ | ⟨j₂, k₂⟩
    · simp [permGadMatrix, permGadgetEdges]
    · simp [permGadMatrix, permGadgetEdges]
    · simp [permGadMatrix, permGadgetEdges]
    · constructor
      · intro hnz
        dsimp only [permGadMatrix, Matrix.of_apply] at hnz
        by_cases hj : j₁ = j₂
        · subst hj
          rw [ite_eq_left rfl] at hnz
          exact Finset.mem_biUnion.mpr ⟨j₁, Finset.mem_univ j₁,
            Finset.mem_image.mpr ⟨(k₁, k₂),
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hnz⟩, rfl⟩⟩
        · rw [ite_eq_right hj] at hnz; exact (hnz rfl).elim
      · intro hmem
        obtain ⟨j, _, hp_img⟩ := Finset.mem_biUnion.mp hmem
        obtain ⟨⟨a, b⟩, hp_filt, heq⟩ := Finset.mem_image.mp hp_img
        have hnz := (Finset.mem_filter.mp hp_filt).2
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        rcases Prod.mk.inj (Sum.inr.inj h1) with ⟨rfl, rfl⟩
        rcases Prod.mk.inj (Sum.inr.inj h2) with ⟨rfl, rfl⟩
        simpa [permGadMatrix] using hnz
  dsimp only [partialCoverWeight, Matrix.permOn]
  have hfilt_bij :
      (∑ f ∈ Matrix.bijOn (Finset.univ \ S') (Finset.univ \ T'),
        ∏ u ∈ Finset.univ \ S', permGadMatrix φ u (f u)) =
      ∑ f ∈ (Matrix.bijOn (Finset.univ \ S') (Finset.univ \ T')).filter
          (fun f ↦ ∀ u ∈ Finset.univ \ S', (u, f u) ∈ permGadgetEdges φ),
        ∏ u ∈ Finset.univ \ S', permGadMatrix φ u (f u) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with h
    · rfl
    · obtain ⟨u, hu, hnot⟩ := not_forall₂.mp h
      have hz : permGadMatrix φ u (f u) = 0 := not_not.mp (mt (hgad_nz u (f u)).mp hnot)
      exact Finset.prod_eq_zero hu hz
  rw [hfilt_bij]
  let G := monTwoSATPermGraph φ
  let domEc := (permGadgetEdges φ).powerset.filter (fun Ec ↦ G.IsCycleCover (Er ∪ Ec))
  have hex_ec : ∀ Ec ∈ domEc, ∀ u ∈ Finset.univ \ S', ∃ w, (u, w) ∈ Ec := by
    intro Ec hEc u hu
    have hcc := (Finset.mem_filter.mp hEc).2
    obtain ⟨w, hw, _⟩ := hcc.2.1 u
    rcases Finset.mem_union.mp hw with h1 | h2
    · exact False.elim ((Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨(u, w), h1, rfl⟩))
    · exact ⟨w, h2⟩
  let toFunEc (Ec : Finset (PermGraphVert n φ.length × PermGraphVert n φ.length))
      (hEc : Ec ∈ domEc) (u : PermGraphVert n φ.length) : PermGraphVert n φ.length :=
    if hu : u ∈ Finset.univ \ S' then (hex_ec Ec hEc u hu).choose else u
  have htoFunEc_mem : ∀ Ec (hEc : Ec ∈ domEc) u (hu : u ∈ Finset.univ \ S'),
      (u, toFunEc Ec hEc u) ∈ Ec := fun Ec hEc u hu ↦ by
    dsimp only [toFunEc]; rw [dite_eq_left hu]; exact (hex_ec Ec hEc u hu).choose_spec
  refine Finset.sum_bij'
    toFunEc
    (fun f _ ↦ (Finset.univ \ S').image fun u ↦ (u, f u))
    (fun Ec hEc ↦ by
      obtain ⟨hEc_sub, hcc⟩ := Finset.mem_filter.mp hEc
      rw [Finset.mem_powerset] at hEc_sub
      refine Finset.mem_filter.mpr ⟨Matrix.mem_bijOn.mpr ⟨?_, ?_, ?_, ?_⟩, fun u hu ↦
        hEc_sub (htoFunEc_mem Ec hEc u hu)⟩
      · intro u hu
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT ↦ ?_⟩
        obtain ⟨⟨u', w'⟩, he_r, hw_eq⟩ := Finset.mem_image.mp hT
        dsimp only at hw_eq; subst hw_eq
        have h1 : (u', toFunEc Ec hEc u) ∈ Er ∪ Ec := Finset.mem_union_left _ he_r
        have h2 : (u, toFunEc Ec hEc u) ∈ Er ∪ Ec :=
          Finset.mem_union_right _ (htoFunEc_mem Ec hEc u hu)
        have hueq : u' = u := (hcc.2.2 (toFunEc Ec hEc u)).unique h1 h2
        subst hueq
        exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_image.mpr ⟨_, he_r, rfl⟩)
      · intro u₁ hu₁ u₂ hu₂ hfeq
        have h1 : (u₁, toFunEc Ec hEc u₁) ∈ Er ∪ Ec :=
          Finset.mem_union_right _ (htoFunEc_mem Ec hEc u₁ hu₁)
        have h2 : (u₂, toFunEc Ec hEc u₁) ∈ Er ∪ Ec :=
          hfeq ▸ Finset.mem_union_right _ (htoFunEc_mem Ec hEc u₂ hu₂)
        exact (hcc.2.2 (toFunEc Ec hEc u₁)).unique h1 h2
      · intro w hw
        obtain ⟨u, hu_mem, _⟩ := hcc.2.2 w
        rcases Finset.mem_union.mp hu_mem with h1 | h2
        · exact False.elim ((Finset.mem_sdiff.mp hw).2 (Finset.mem_image.mpr ⟨(u, w), h1, rfl⟩))
        · have hu_sdiff : u ∈ Finset.univ \ S' := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hS ↦ ?_⟩
            obtain ⟨⟨u', w'⟩, he_r, hu_eq⟩ := Finset.mem_image.mp hS
            dsimp only at hu_eq; subst hu_eq
            have hw_eq : w' = w :=
              (hcc.2.1 u').unique (Finset.mem_union_left _ he_r) (Finset.mem_union_right _ h2)
            subst hw_eq
            exact Finset.disjoint_left.mp hdisj (hEr he_r) (hEc_sub h2)
          refine ⟨u, hu_sdiff, ?_⟩
          exact (hcc.2.1 u).unique (Finset.mem_union_right _ (htoFunEc_mem Ec hEc u hu_sdiff))
            (Finset.mem_union_right _ h2)
      · intro u hu; dsimp only [toFunEc]; exact dite_eq_right hu)
    (fun f hf ↦ by
      obtain ⟨hbij, hgad⟩ := Finset.mem_filter.mp hf
      obtain ⟨hm, hinj, hsurj, _⟩ := Matrix.mem_bijOn.mp hbij
      have hEc_sub : ((Finset.univ \ S').image fun u ↦ (u, f u)) ⊆ permGadgetEdges φ := by
        intro e he; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he; exact hgad u hu
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEc_sub,
        Finset.union_subset_union hEr hEc_sub, ?_, ?_⟩
      · intro u
        by_cases huS : u ∈ S'
        · obtain ⟨⟨u', w₀⟩, he_r, hu_eq⟩ := Finset.mem_image.mp huS
          dsimp only at hu_eq; subst hu_eq
          refine ⟨w₀, Finset.mem_union_left _ he_r, fun w hw ↦ ?_⟩
          rcases Finset.mem_union.mp hw with h1 | h2
          · have heq := hinj1 h1 he_r rfl
            exact (Prod.mk.inj heq).2
          · obtain ⟨u'', hu'', heq⟩ := Finset.mem_image.mp h2
            rcases Prod.mk.inj heq with ⟨rfl, _⟩
            exact False.elim ((Finset.mem_sdiff.mp hu'').2 huS)
        · have hu_sd : u ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
          refine ⟨f u, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu_sd, rfl⟩),
            fun w hw ↦ ?_⟩
          rcases Finset.mem_union.mp hw with h1 | h2
          · exact False.elim (huS (Finset.mem_image.mpr ⟨(u, w), h1, rfl⟩))
          · obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
      · intro w
        by_cases hwT : w ∈ T'
        · obtain ⟨⟨u₀, w'⟩, he_r, hw_eq⟩ := Finset.mem_image.mp hwT
          dsimp only at hw_eq; subst hw_eq
          refine ⟨u₀, Finset.mem_union_left _ he_r, fun u hu ↦ ?_⟩
          rcases Finset.mem_union.mp hu with h1 | h2
          · have heq := hinj2 h1 he_r rfl
            exact (Prod.mk.inj heq).1
          · obtain ⟨u'', hu'', heq⟩ := Finset.mem_image.mp h2
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact False.elim ((Finset.mem_sdiff.mp (hm u'' hu'')).2 hwT)
        · have hw_sd : w ∈ Finset.univ \ T' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
          obtain ⟨u₀, hu₀, rfl⟩ := hsurj w hw_sd
          refine ⟨u₀, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩),
            fun u hu ↦ ?_⟩
          rcases Finset.mem_union.mp hu with h1 | h2
          · exact False.elim (hwT (Finset.mem_image.mpr ⟨(u, f u₀), h1, rfl⟩))
          · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h2
            rcases Prod.mk.inj heq with ⟨rfl, hfeq⟩
            exact hinj u' hu' u₀ hu₀ hfeq)
    (fun Ec hEc ↦ by
      obtain ⟨hEc_sub, hcc⟩ := Finset.mem_filter.mp hEc
      rw [Finset.mem_powerset] at hEc_sub
      ext ⟨u, w⟩
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u', hu', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact htoFunEc_mem Ec hEc u' hu'
      · intro hec
        have hu_sd : u ∈ Finset.univ \ S' := by
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hS ↦ ?_⟩
          obtain ⟨⟨u', w'⟩, he_r, hu_eq⟩ := Finset.mem_image.mp hS
          dsimp only at hu_eq; subst hu_eq
          have hweq : w' = w :=
            (hcc.2.1 u').unique (Finset.mem_union_left _ he_r) (Finset.mem_union_right _ hec)
          subst hweq
          exact Finset.disjoint_left.mp hdisj (hEr he_r) (hEc_sub hec)
        refine ⟨u, hu_sd, Prod.ext rfl ?_⟩
        exact (hcc.2.1 u).unique
          (Finset.mem_union_right _ (htoFunEc_mem Ec hEc u hu_sd))
          (Finset.mem_union_right _ hec))
    (fun f hf ↦ by
      obtain ⟨hbij, hgad⟩ := Finset.mem_filter.mp hf
      obtain ⟨hm, hinj, hsurj, hout⟩ := Matrix.mem_bijOn.mp hbij
      have hEc_dom : ((Finset.univ \ S').image fun x ↦ (x, f x)) ∈ domEc := by
        have hEc_sub : ((Finset.univ \ S').image fun u ↦ (u, f u)) ⊆ permGadgetEdges φ := by
          intro e he; obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he; exact hgad u hu
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hEc_sub,
          Finset.union_subset_union hEr hEc_sub, ?_, ?_⟩
        · intro u
          by_cases huS : u ∈ S'
          · obtain ⟨⟨u', w₀⟩, he_r, hu_eq⟩ := Finset.mem_image.mp huS
            dsimp only at hu_eq; subst hu_eq
            refine ⟨w₀, Finset.mem_union_left _ he_r, fun w hw ↦ ?_⟩
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact (Prod.mk.inj (hinj1 h1 he_r rfl)).2
            · obtain ⟨u'', hu'', heq⟩ := Finset.mem_image.mp h2
              rcases Prod.mk.inj heq with ⟨rfl, _⟩
              exact False.elim ((Finset.mem_sdiff.mp hu'').2 huS)
          · have hu_sd : u ∈ Finset.univ \ S' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huS⟩
            refine ⟨f u, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u, hu_sd, rfl⟩),
              fun w hw ↦ ?_⟩
            rcases Finset.mem_union.mp hw with h1 | h2
            · exact False.elim (huS (Finset.mem_image.mpr ⟨(u, w), h1, rfl⟩))
            · obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · intro w
          by_cases hwT : w ∈ T'
          · obtain ⟨⟨u₀, w'⟩, he_r, hw_eq⟩ := Finset.mem_image.mp hwT
            dsimp only at hw_eq; subst hw_eq
            refine ⟨u₀, Finset.mem_union_left _ he_r, fun u hu ↦ ?_⟩
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact (Prod.mk.inj (hinj2 h1 he_r rfl)).1
            · obtain ⟨u'', hu'', heq⟩ := Finset.mem_image.mp h2
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              exact False.elim ((Finset.mem_sdiff.mp (hm u'' hu'')).2 hwT)
          · have hw_sd : w ∈ Finset.univ \ T' := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwT⟩
            obtain ⟨u₀, hu₀, rfl⟩ := hsurj w hw_sd
            refine ⟨u₀, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨u₀, hu₀, rfl⟩),
              fun u hu ↦ ?_⟩
            rcases Finset.mem_union.mp hu with h1 | h2
            · exact False.elim (hwT (Finset.mem_image.mpr ⟨(u, f u₀), h1, rfl⟩))
            · obtain ⟨u', hu', heq⟩ := Finset.mem_image.mp h2
              rcases Prod.mk.inj heq with ⟨rfl, hfeq⟩
              exact hinj u' hu' u₀ hu₀ hfeq
      ext u
      by_cases hu : u ∈ Finset.univ \ S'
      · have hmem := htoFunEc_mem _ hEc_dom u hu
        obtain ⟨u', _, heq⟩ := Finset.mem_image.mp hmem
        rcases Prod.mk.inj heq with ⟨rfl, hfeq⟩
        exact hfeq.symm
      · dsimp only [toFunEc]; rw [dite_eq_right hu, hout u hu])
    (fun Ec hEc ↦ by
      obtain ⟨hEc_sub, hcc⟩ := Finset.mem_filter.mp hEc
      rw [Finset.mem_powerset] at hEc_sub
      have hdisj_rc : Disjoint Er Ec := Disjoint.mono hEr hEc_sub hdisj
      dsimp only [WeightedDigraph.cycleCoverWeight]
      rw [Finset.prod_union hdisj_rc]
      have hEr_one : (∏ e ∈ Er, (monTwoSATPermGraph φ).weight e.1 e.2) = 1 :=
        Finset.prod_eq_one fun e he ↦ by simp [monTwoSATPermGraph, hEr he]
      rw [hEr_one, one_mul]
      let g : PermGraphVert n φ.length → PermGraphVert n φ.length × PermGraphVert n φ.length :=
        fun u ↦ (u, toFunEc Ec hEc u)
      have hg_img : (Finset.univ \ S').image g = Ec := by
        ext ⟨u, w⟩; simp only [Finset.mem_image, g]
        constructor
        · rintro ⟨u', hu', heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact htoFunEc_mem Ec hEc u' hu'
        · intro hec
          have hu_sd : u ∈ Finset.univ \ S' := by
            refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hS ↦ ?_⟩
            obtain ⟨⟨u', w'⟩, he_r, hu_eq⟩ := Finset.mem_image.mp hS
            dsimp only at hu_eq; subst hu_eq
            have hweq : w' = w :=
              (hcc.2.1 u').unique (Finset.mem_union_left _ he_r) (Finset.mem_union_right _ hec)
            subst hweq
            exact Finset.disjoint_left.mp hdisj (hEr he_r) (hEc_sub hec)
          refine ⟨u, hu_sd, Prod.ext rfl ?_⟩
          exact (hcc.2.1 u).unique
            (Finset.mem_union_right _ (htoFunEc_mem Ec hEc u hu_sd))
            (Finset.mem_union_right _ hec)
      have hprod_eq : (∏ e ∈ Ec, (monTwoSATPermGraph φ).weight e.1 e.2) =
          ∏ e ∈ (Finset.univ \ S').image g, (monTwoSATPermGraph φ).weight e.1 e.2 := by
        rw [hg_img]
      rw [hprod_eq, Finset.prod_image (fun u₁ _ u₂ _ h ↦ (Prod.mk.inj h).1)]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hec : g u ∈ Ec := hg_img ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hnot_ext : g u ∉ permExtEdges φ := Finset.disjoint_right.mp hdisj (hEc_sub hec)
      change (if g u ∈ permExtEdges φ then 1 else _) = _
      rw [ite_eq_right hnot_ext]
      rfl)

/-- **Lemma 15 (, `qpl_paper.tex:849–864`)**: for any monotone `2-SAT`
formula `φ` in which every variable appears (`∀ v, 0 < (varSlots φ v).length`) and any partial
cover `E_r' ⊆ E_r` of `G_φ`, the weight of `E_r'` equals `4^m` if `E_r'` is induced by a satisfying
assignment of `φ`, and `0` otherwise; moreover, any such satisfying assignment is unique. -/
theorem twoSAT_perm_lemma {n : ℕ} (φ : List (Fin n × Fin n))
    (hocc : ∀ v : Fin n, 0 < (varSlots φ v).length)
    (Er : Finset (PermGraphVert n φ.length × PermGraphVert n φ.length))
    (hEr : IsPartialCover φ Er) :
    (partialCoverWeight φ Er =
      if ∃ x : Fin n → Bool, evalMonTwoSATPairs φ x = true ∧ Er = inducedPartialCover φ x then
        (4 : ℤ) ^ φ.length
      else 0) ∧
    (∀ x₁ x₂ : Fin n → Bool,
      Er = inducedPartialCover φ x₁ → Er = inducedPartialCover φ x₂ → x₁ = x₂) := by
  refine ⟨?_, fun x₁ x₂ h1 h2 ↦ inducedPartialCover_injective hocc (h1.symm.trans h2)⟩
  set S' := Er.image Prod.fst
  set T' := Er.image Prod.snd
  have hslot_uniq_out : ∀ {v : Fin n} (j : Fin φ.length) (s : Bool),
      slotVar φ (j, s) = v →
      ∃ r : Fin (varSlots φ v).length,
        (varSlots φ v)[r.1]'r.2 = (j, s) ∧
        (∀ e ∈ permExtEdges φ, e.2 = permSlotVert (j, s) ↔ e = varCycleEdge φ v r.castSucc) ∧
        (∀ e ∈ permExtEdges φ, e.1 = permSlotVert (j, s) ↔ e = varCycleEdge φ v r.succ) := by
    intro v j s hsv
    have hmem : (j, s) ∈ varSlots φ v := by
      simp only [varSlots_eq_filter, List.mem_filter, List.mem_flatMap, List.mem_finRange, true_and,
        List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq]
      cases s
      · exact ⟨⟨j, Or.inl rfl⟩, hsv⟩
      · exact ⟨⟨j, Or.inr rfl⟩, hsv⟩
    obtain ⟨r_idx, hr_lt, hget⟩ := List.getElem_of_mem hmem
    let r : Fin (varSlots φ v).length := ⟨r_idx, hr_lt⟩
    have hv_r : varCycleVert φ v r.succ = permSlotVert (j, s) := by
      simp only [varCycleVert, Fin.cons_succ]
      exact congrArg permSlotVert hget
    refine ⟨r, hget, ?_, ?_⟩
    · intro e he
      constructor
      · intro he2
        simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at he
        rcases he with ⟨w, rfl⟩ | ⟨w, q, rfl⟩
        · simp [permSlotVert] at he2
        · dsimp only [varCycleEdge] at he2
          have hvw : w = v := varCycleVert_disjoint φ (cycleNext q) r.succ (he2.trans hv_r.symm)
          subst w
          have hq_eq : cycleNext q = r.succ :=
            varCycleVert_injective φ v (he2.trans hv_r.symm)
          have hqr : q = r.castSucc := by
            dsimp only [cycleNext] at hq_eq
            split_ifs at hq_eq with hlt
            · exact Fin.ext (by simpa [Fin.ext_iff] using hq_eq)
            · simp [Fin.ext_iff] at hq_eq
          rw [hqr]
      · rintro rfl
        dsimp only [varCycleEdge, cycleNext]
        have hlt : r.castSucc.1 + 1 < (varSlots φ v).length + 1 := Nat.succ_lt_succ r.2
        rw [dite_eq_left hlt]
        exact hv_r
    · intro e he
      constructor
      · intro he1
        simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.mem_biUnion] at he
        rcases he with ⟨w, rfl⟩ | ⟨w, q, rfl⟩
        · simp [permSlotVert] at he1
        · dsimp only [varCycleEdge] at he1
          have hvw : w = v := varCycleVert_disjoint φ q r.succ (he1.trans hv_r.symm)
          subst w
          have hq_eq : q = r.succ := varCycleVert_injective φ v (he1.trans hv_r.symm)
          rw [hq_eq]
      · rintro rfl
        exact hv_r
  have hvar_edges : ∀ v : Fin n,
      (∀ e ∈ permExtEdges φ, e.1 = Sum.inl v ↔
        e = (Sum.inl v, Sum.inl v) ∨ e = varCycleEdge φ v 0) ∧
      (∀ e ∈ permExtEdges φ, e.2 = Sum.inl v ↔
        e = (Sum.inl v, Sum.inl v) ∨ e = varCycleEdge φ v (Fin.last (varSlots φ v).length)) := by
    intro v
    refine ⟨fun e he ↦ ⟨fun he1 ↦ ?_, ?_⟩, fun e he ↦ ⟨fun he2 ↦ ?_, ?_⟩⟩
    · simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at he
      rcases he with ⟨w, rfl⟩ | ⟨w, q, rfl⟩
      · simp only [Sum.inl.injEq] at he1; subst he1; exact Or.inl rfl
      · right; dsimp only [varCycleEdge] at he1
        have hvw : w = v := varCycleVert_disjoint φ q 0 (by simpa [varCycleVert] using he1)
        subst w
        have hq0 : q = 0 := varCycleVert_injective φ v (by simpa [varCycleVert] using he1)
        rw [hq0]
    · rintro (rfl | rfl) <;> simp [varCycleEdge, varCycleVert]
    · simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at he
      rcases he with ⟨w, rfl⟩ | ⟨w, q, rfl⟩
      · simp only [Sum.inl.injEq] at he2; subst he2; exact Or.inl rfl
      · right; dsimp only [varCycleEdge] at he2
        have hvw : w = v :=
          varCycleVert_disjoint φ (cycleNext q) 0 (by simpa [varCycleVert] using he2)
        subst w
        have hcn0 : cycleNext q = 0 :=
          varCycleVert_injective φ v (by simpa [varCycleVert] using he2)
        have hqlast : q = Fin.last (varSlots φ v).length := by
          dsimp only [cycleNext] at hcn0
          split_ifs at hcn0 with hlt
          · exfalso
            have hval := congrArg Fin.val hcn0
            dsimp only [Fin.val_zero] at hval
            omega
          · exact Fin.ext (by have hq2 := q.2; dsimp [Fin.last]; omega)
        rw [hqlast]
    · rintro (rfl | rfl)
      · rfl
      · dsimp only [varCycleEdge, cycleNext, Fin.last]
        rw [dite_eq_right (lt_irrefl _)]; rfl
  by_cases hvalid :
      Set.InjOn Prod.fst (Er : Set (PermGraphVert n φ.length × PermGraphVert n φ.length)) ∧
      Set.InjOn Prod.snd (Er : Set (PermGraphVert n φ.length × PermGraphVert n φ.length)) ∧
        ∀ v : Fin n, (Sum.inl v : PermGraphVert n φ.length) ∈ S' ∧
          (Sum.inl v : PermGraphVert n φ.length) ∈ T'
  · rcases hvalid with ⟨hinj1, hinj2, hcov⟩
    rw [partialCoverWeight_eq_permOn φ hEr hinj1 hinj2]
    let in₀ (j : Fin φ.length) : Bool := decide (permSlotVert (j, false) ∈ T')
    let out₀ (j : Fin φ.length) : Bool := decide (permSlotVert (j, false) ∈ S')
    let in₁ (j : Fin φ.length) : Bool := decide (permSlotVert (j, true) ∈ T')
    let out₁ (j : Fin φ.length) : Bool := decide (permSlotVert (j, true) ∈ S')
    have hnot23_S : ∀ (j : Fin φ.length) (k : Fin 4), 2 ≤ k.1 →
        (Sum.inr (j, k) : PermGraphVert n φ.length) ∉ S' := by
      intro j k hk hmem
      obtain ⟨e, he_Er, he1⟩ := Finset.mem_image.mp hmem
      have he_ext := hEr he_Er
      simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at he_ext
      rcases he_ext with ⟨v, rfl⟩ | ⟨v, r, rfl⟩
      · simp at he1
      · dsimp only [varCycleEdge] at he1
        cases r using Fin.cases with
        | zero => simp [varCycleVert] at he1
        | succ i =>
          simp only [varCycleVert, Fin.cons_succ, permSlotVert, Sum.inr.injEq,
            Prod.mk.injEq] at he1
          rcases he1 with ⟨_, hk_eq⟩; rw [← hk_eq] at hk; split_ifs at hk <;> omega
    have hnot23_T : ∀ (j : Fin φ.length) (k : Fin 4), 2 ≤ k.1 →
        (Sum.inr (j, k) : PermGraphVert n φ.length) ∉ T' := by
      intro j k hk hmem
      obtain ⟨e, he_Er, he2⟩ := Finset.mem_image.mp hmem
      have he_ext := hEr he_Er
      simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_biUnion] at he_ext
      rcases he_ext with ⟨v, rfl⟩ | ⟨v, r, rfl⟩
      · simp at he2
      · dsimp only [varCycleEdge] at he2
        obtain ⟨q, hq⟩ : ∃ q, cycleNext r = q := ⟨_, rfl⟩
        rw [hq] at he2
        cases q using Fin.cases with
        | zero => simp [varCycleVert] at he2
        | succ i =>
          simp only [varCycleVert, Fin.cons_succ, permSlotVert, Sum.inr.injEq,
            Prod.mk.injEq] at he2
          rcases he2 with ⟨_, hk_eq⟩; rw [← hk_eq] at hk; split_ifs at hk <;> omega
    have hsdiff_S : Finset.univ \ S' =
        Finset.univ.biUnion fun j ↦
          (gadgetKeptRows (out₀ j) (out₁ j)).toFinset.map (gadgetBlockEmb j) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        List.mem_toFinset, mem_gadgetKeptRows]
      rcases u with v | ⟨j, k⟩
      · simp [(hcov v).1, gadgetBlockEmb]
      · constructor
        · intro hnotS
          refine ⟨j, ⟨k, ?_, rfl⟩⟩
          rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩)
          · exact hnotS (decide_eq_true_eq.mp h0)
          · exact hnotS (decide_eq_true_eq.mp h1)
        · rintro ⟨j', k', hk', heq⟩
          rcases Prod.mk.inj (Sum.inr.inj heq) with ⟨rfl, rfl⟩
          rcases k' with ⟨_ | _ | k'', hk''⟩
          · intro hS; exact hk' (Or.inl ⟨rfl, decide_eq_true hS⟩)
          · intro hS; exact hk' (Or.inr ⟨rfl, decide_eq_true hS⟩)
          · exact hnot23_S j' ⟨k'' + 2, hk''⟩ (by dsimp; omega)
    have hsdiff_T : Finset.univ \ T' =
        Finset.univ.biUnion fun j ↦
          (gadgetKeptCols (in₀ j) (in₁ j)).toFinset.map (gadgetBlockEmb j) := by
      ext u
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_map,
        List.mem_toFinset, mem_gadgetKeptCols]
      rcases u with v | ⟨j, k⟩
      · simp [(hcov v).2, gadgetBlockEmb]
      · constructor
        · intro hnotT
          refine ⟨j, ⟨k, ?_, rfl⟩⟩
          rintro (⟨rfl, h0⟩ | ⟨rfl, h1⟩)
          · exact hnotT (decide_eq_true_eq.mp h0)
          · exact hnotT (decide_eq_true_eq.mp h1)
        · rintro ⟨j', k', hk', heq⟩
          rcases Prod.mk.inj (Sum.inr.inj heq) with ⟨rfl, rfl⟩
          rcases k' with ⟨_ | _ | k'', hk''⟩
          · intro hT; exact hk' (Or.inl ⟨rfl, decide_eq_true hT⟩)
          · intro hT; exact hk' (Or.inr ⟨rfl, decide_eq_true hT⟩)
          · exact hnot23_T j' ⟨k'' + 2, hk''⟩ (by dsimp; omega)
    rw [hsdiff_S, hsdiff_T, permOn_permGadMatrix_blockDiag]
    simp_rw [permOn_permClauseGadgetMatrix]
    let cycleEdges (v : Fin n) (r : Fin ((varSlots φ v).length + 1)) : Bool :=
      decide (varCycleEdge φ v r ∈ Er)
    have hlink : ∀ (v : Fin n) (r : Fin (varSlots φ v).length),
        let p := (varSlots φ v)[r]
        (if p.2 then in₁ p.1 else in₀ p.1) = cycleEdges v r.castSucc ∧
        (if p.2 then out₁ p.1 else out₀ p.1) = cycleEdges v r.succ := by
      intro v r
      have hp_mem : (varSlots φ v)[r] ∈ varSlots φ v := List.getElem_mem r.2
      have hsv : slotVar φ ((varSlots φ v)[r]) = v := by
        have h' := Eq.mp (congrArg ((varSlots φ v)[r] ∈ ·) (varSlots_eq_filter φ v)) hp_mem
        simpa using (List.mem_filter.mp h').2
      obtain ⟨r', hget', hin_char, hout_char⟩ :=
        hslot_uniq_out ((varSlots φ v)[r]).1 ((varSlots φ v)[r]).2
          (by simpa only [Prod.mk.eta] using hsv)
      have hrr' : r' = r := Fin.ext ((nodup_varSlots φ v).getElem_inj_iff.mp
        (hget'.trans (Prod.mk.eta (p := (varSlots φ v)[r]))))
      subst r'
      have hin_eq : (permSlotVert ((varSlots φ v)[r].1, (varSlots φ v)[r].2) ∈ T') ↔
          varCycleEdge φ v r.castSucc ∈ Er := by
        constructor
        · intro hT
          obtain ⟨e, he_Er, he2⟩ := Finset.mem_image.mp hT
          rwa [← (hin_char e (hEr he_Er)).mp he2]
        · intro hmem
          exact Finset.mem_image.mpr ⟨_, hmem, (hin_char _ (hEr hmem)).mpr rfl⟩
      have hout_eq : (permSlotVert ((varSlots φ v)[r].1, (varSlots φ v)[r].2) ∈ S') ↔
          varCycleEdge φ v r.succ ∈ Er := by
        constructor
        · intro hS
          obtain ⟨e, he_Er, he1⟩ := Finset.mem_image.mp hS
          rwa [← (hout_char e (hEr he_Er)).mp he1]
        · intro hmem
          exact Finset.mem_image.mpr ⟨_, hmem, (hout_char _ (hEr hmem)).mpr rfl⟩
      dsimp only
      cases hp2 : ((varSlots φ v)[r]).2
      · rw [hp2] at hin_eq hout_eq
        simp [in₀, out₀, cycleEdges, ← hin_eq, ← hout_eq]
      · rw [hp2] at hin_eq hout_eq
        simp [in₁, out₁, cycleEdges, ← hin_eq, ← hout_eq]
    rw [monTwoSAT_gadget_prod_spec φ cycleEdges in₀ out₀ in₁ out₁ hlink]
    have hloop_vs_c0 : ∀ v : Fin n,
        ((Sum.inl v : PermGraphVert n φ.length), Sum.inl v) ∈ Er ↔
          cycleEdges v 0 = false := by
      intro v
      have h0_ne : varCycleEdge φ v 0 ≠ (Sum.inl v, Sum.inl v) := by
        intro heq
        have h2 := (Prod.mk.inj heq).2
        have hc0 : cycleNext (0 : Fin ((varSlots φ v).length + 1)) =
            Fin.succ ⟨0, hocc v⟩ := by
          ext; simp [cycleNext, Nat.succ_lt_succ (hocc v)]
        rw [hc0] at h2
        simp only [varCycleVert, Fin.cons_succ, permSlotVert] at h2
        cases h2
      constructor
      · intro hloop
        dsimp only [cycleEdges]; rw [decide_eq_false_iff_not]
        intro hc0_mem
        exact h0_ne (hinj1 hc0_mem hloop rfl)
      · intro hc0_false
        dsimp only [cycleEdges] at hc0_false
        have hc0_not : varCycleEdge φ v 0 ∉ Er := decide_eq_false_iff_not.mp hc0_false
        obtain ⟨e, he_Er, he1⟩ := Finset.mem_image.mp (hcov v).1
        rcases ((hvar_edges v).1 e (hEr he_Er)).mp he1 with rfl | rfl
        · exact he_Er
        · exact False.elim (hc0_not he_Er)
    have hcond_equiv :
        (∃ x : Fin n → Bool,
          (∀ v : Fin n, ∀ r : Fin ((varSlots φ v).length + 1), cycleEdges v r = x v) ∧
          (∀ j : Fin φ.length, (x φ[j].1 || x φ[j].2) = true)) ↔
        (∃ x : Fin n → Bool, evalMonTwoSATPairs φ x = true ∧ Er = inducedPartialCover φ x) := by
      constructor
      · rintro ⟨x, hcyc, hcl⟩
        refine ⟨x, List.all_eq_true.mpr fun j _ ↦ hcl j, ?_⟩
        ext e
        constructor
        · intro he_Er
          have he_ext := hEr he_Er
          simp only [permExtEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
            Finset.mem_biUnion] at he_ext
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
          rcases he_ext with ⟨v, rfl⟩ | ⟨v, r, rfl⟩
          · have hx0 : x v = false := (hcyc v 0).symm.trans ((hloop_vs_c0 v).mp he_Er)
            exact ⟨v, by simp [hx0]⟩
          · have hxr : x v = true := (hcyc v r).symm.trans (decide_eq_true he_Er)
            exact ⟨v, by simp [hxr]⟩
        · intro he_ind
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and] at he_ind
          obtain ⟨v, hv⟩ := he_ind
          cases hxv : x v
          · simp only [hxv, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv
            subst hv
            exact (hloop_vs_c0 v).mpr ((hcyc v 0).trans hxv)
          · simp only [hxv, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv
            obtain ⟨r, rfl⟩ := hv
            exact of_decide_eq_true ((hcyc v r).trans hxv)
      · rintro ⟨x, hsat, rfl⟩
        refine ⟨x, fun v r ↦ ?_, fun j ↦ List.all_eq_true.mp hsat j (List.mem_finRange j)⟩
        dsimp only [cycleEdges]
        cases hxv : x v
        · rw [decide_eq_false_iff_not]
          intro hmem
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and] at hmem
          obtain ⟨w, hw⟩ := hmem
          cases hxw : x w
          · simp only [hxw, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hw
            have hvw : w = v :=
              (varCycleVert_disjoint φ r 0 (by simpa [varCycleVert] using (Prod.mk.inj hw).1)).symm
            subst w
            have hr0 : r = 0 :=
              varCycleVert_injective φ v (by simpa [varCycleVert] using (Prod.mk.inj hw).1)
            subst hr0
            have hc0 : cycleNext (0 : Fin ((varSlots φ v).length + 1)) =
                Fin.succ ⟨0, hocc v⟩ := by
              ext; simp [cycleNext, Nat.succ_lt_succ (hocc v)]
            have h2 := (Prod.mk.inj hw).2
            rw [hc0] at h2
            simp only [varCycleVert, Fin.cons_succ, permSlotVert] at h2
            cases h2
          · simp only [hxw, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hw
            obtain ⟨q, hq⟩ := hw
            have hvw : w = v := varCycleVert_disjoint φ q r (Prod.mk.inj hq).1
            subst w; rw [hxw] at hxv; cases hxv
        · rw [decide_eq_true_eq]
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨v, by simp [hxv]⟩
    by_cases h : ∃ x : Fin n → Bool,
        (∀ v : Fin n, ∀ r : Fin ((varSlots φ v).length + 1), cycleEdges v r = x v) ∧
        (∀ j : Fin φ.length, (x φ[j].1 || x φ[j].2) = true)
    · rw [ite_eq_left h, ite_eq_left (hcond_equiv.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hcond_equiv.mpr h)]
  · have hzero_wt : partialCoverWeight φ Er = 0 := by
      dsimp only [partialCoverWeight]
      refine Finset.sum_eq_zero fun Ec hEc ↦ ?_
      exfalso
      obtain ⟨hEc_sub, hcc⟩ := Finset.mem_filter.mp hEc
      rw [Finset.mem_powerset] at hEc_sub
      apply hvalid
      refine ⟨fun e₁ h₁ e₂ h₂ hf ↦ ?_, fun e₁ h₁ e₂ h₂ hs ↦ ?_, fun v ↦ ⟨?_, ?_⟩⟩
      · have hw_eq := (hcc.2.1 e₁.1).unique (Finset.mem_union_left _ h₁)
          (Finset.mem_union_left _ (show (e₁.1, e₂.2) ∈ Er by rw [hf]; exact h₂))
        exact Prod.ext hf hw_eq
      · have hu_eq := (hcc.2.2 e₁.2).unique (Finset.mem_union_left _ h₁)
          (Finset.mem_union_left _ (show (e₂.1, e₁.2) ∈ Er by rw [hs]; exact h₂))
        exact Prod.ext hu_eq hs
      · obtain ⟨w, hw, _⟩ := hcc.2.1 (Sum.inl v)
        rcases Finset.mem_union.mp hw with h1 | h2
        · exact Finset.mem_image.mpr ⟨(Sum.inl v, w), h1, rfl⟩
        · have hgad := hEc_sub h2
          simp [permGadgetEdges] at hgad
      · obtain ⟨u, hu, _⟩ := hcc.2.2 (Sum.inl v)
        rcases Finset.mem_union.mp hu with h1 | h2
        · exact Finset.mem_image.mpr ⟨(u, Sum.inl v), h1, rfl⟩
        · have hgad := hEc_sub h2
          simp [permGadgetEdges] at hgad
    have hno_sat :
        ¬(∃ x : Fin n → Bool, evalMonTwoSATPairs φ x = true ∧ Er = inducedPartialCover φ x) := by
      rintro ⟨x, _, rfl⟩
      apply hvalid
      refine ⟨fun e₁ h₁ e₂ h₂ hf ↦ ?_, fun e₁ h₁ e₂ h₂ hs ↦ ?_, fun v ↦ ⟨?_, ?_⟩⟩
      · simp only [Finset.mem_coe, inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at h₁ h₂
        obtain ⟨v₁, hv₁⟩ := h₁; obtain ⟨v₂, hv₂⟩ := h₂
        cases hx₁ : x v₁ <;> cases hx₂ : x v₂
        · simp only [hx₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₁
          simp only [hx₂, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₂
          subst hv₁ hv₂
          simp only [Sum.inl.injEq] at hf; subst hf; rfl
        · simp only [hx₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₁
          subst hv₁
          simp only [hx₂, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₂
          obtain ⟨r₂, rfl⟩ := hv₂
          have hvv : v₂ = v₁ :=
            varCycleVert_disjoint φ r₂ 0 (by simpa [varCycleEdge, varCycleVert] using hf.symm)
          subst hvv; rw [hx₁] at hx₂; cases hx₂
        · simp only [hx₂, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₂
          subst hv₂
          simp only [hx₁, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₁
          obtain ⟨r₁, rfl⟩ := hv₁
          have hvv : v₁ = v₂ :=
            varCycleVert_disjoint φ r₁ 0 (by simpa [varCycleEdge, varCycleVert] using hf)
          subst hvv; rw [hx₁] at hx₂; cases hx₂
        · simp only [hx₁, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₁
          simp only [hx₂, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₂
          obtain ⟨r₁, rfl⟩ := hv₁; obtain ⟨r₂, rfl⟩ := hv₂
          have hvv : v₁ = v₂ := varCycleVert_disjoint φ r₁ r₂ hf
          subst hvv
          have hrr : r₁ = r₂ := varCycleVert_injective φ v₁ hf
          rw [hrr]
      · simp only [Finset.mem_coe, inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at h₁ h₂
        obtain ⟨v₁, hv₁⟩ := h₁; obtain ⟨v₂, hv₂⟩ := h₂
        cases hx₁ : x v₁ <;> cases hx₂ : x v₂
        · simp only [hx₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₁
          simp only [hx₂, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₂
          subst hv₁ hv₂
          simp only [Sum.inl.injEq] at hs; subst hs; rfl
        · simp only [hx₁, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₁
          subst hv₁
          simp only [hx₂, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₂
          obtain ⟨r₂, rfl⟩ := hv₂
          have hvv : v₂ = v₁ := varCycleVert_disjoint φ (cycleNext r₂) 0
            (by simpa [varCycleEdge, varCycleVert] using hs.symm)
          subst hvv; rw [hx₁] at hx₂; cases hx₂
        · simp only [hx₂, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hv₂
          subst hv₂
          simp only [hx₁, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₁
          obtain ⟨r₁, rfl⟩ := hv₁
          have hvv : v₁ = v₂ := varCycleVert_disjoint φ (cycleNext r₁) 0
            (by simpa [varCycleEdge, varCycleVert] using hs)
          subst hvv; rw [hx₁] at hx₂; cases hx₂
        · simp only [hx₁, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₁
          simp only [hx₂, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and] at hv₂
          obtain ⟨r₁, rfl⟩ := hv₁; obtain ⟨r₂, rfl⟩ := hv₂
          have hvv : v₁ = v₂ := varCycleVert_disjoint φ (cycleNext r₁) (cycleNext r₂) hs
          subst hvv
          have hcn : cycleNext r₁ = cycleNext r₂ := varCycleVert_injective φ v₁ hs
          have hrr : r₁ = r₂ := by
            dsimp only [cycleNext] at hcn
            by_cases h1 : r₁.1 + 1 < (varSlots φ v₁).length + 1
            · rw [dite_eq_left h1] at hcn
              by_cases h2 : r₂.1 + 1 < (varSlots φ v₁).length + 1
              · rw [dite_eq_left h2] at hcn
                have hval := congrArg Fin.val hcn; dsimp at hval
                exact Fin.ext (by omega)
              · rw [dite_eq_right h2] at hcn
                have hval := congrArg Fin.val hcn; dsimp at hval; omega
            · rw [dite_eq_right h1] at hcn
              by_cases h2 : r₂.1 + 1 < (varSlots φ v₁).length + 1
              · rw [dite_eq_left h2] at hcn
                have hval := congrArg Fin.val hcn; dsimp at hval; omega
              · have := r₁.2; have := r₂.2; exact Fin.ext (by omega)
          rw [hrr]
      · cases hxv : x v
        · refine Finset.mem_image.mpr ⟨(Sum.inl v, Sum.inl v), ?_, rfl⟩
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨v, by simp [hxv]⟩
        · refine Finset.mem_image.mpr ⟨varCycleEdge φ v 0, ?_, rfl⟩
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨v, by simp [hxv]⟩
      · cases hxv : x v
        · refine Finset.mem_image.mpr ⟨(Sum.inl v, Sum.inl v), ?_, rfl⟩
          simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
          exact ⟨v, by simp [hxv]⟩
        · refine Finset.mem_image.mpr ⟨varCycleEdge φ v (Fin.last (varSlots φ v).length), ?_, ?_⟩
          · simp only [inducedPartialCover, Finset.mem_biUnion, Finset.mem_univ, true_and]
            exact ⟨v, by simp [hxv]⟩
          · dsimp only [varCycleEdge, cycleNext, Fin.last]
            rw [dite_eq_right (lt_irrefl _)]; rfl
    rw [hzero_wt, ite_eq_right hno_sat]

/-- **Exact Permanent Identity for `G_φ` (`qpl_paper.tex:866`)**: summing Lemma 15 over all partial
covers `E_r' ⊆ E_r` yields `perm(A(G_φ)) = #(G_φ) = 4^m · #(φ)`. -/
theorem permanent_monTwoSATPermGraph {n : ℕ} (φ : List (Fin n × Fin n))
    (hocc : ∀ v : Fin n, 0 < (varSlots φ v).length) :
    (monTwoSATPermGraph φ).adjMatrix.permanent =
      (4 : ℤ) ^ φ.length *
        ((Finset.univ.filter fun x : Fin n → Bool ↦ evalMonTwoSATPairs φ x = true).card : ℤ) := by
  rw [permanent_adjMatrix_eq_sum_cycleCovers, ← sum_partialCoverWeight_eq_totalCycleCoverWeight]
  have hterm : ∀ Er ∈ (permExtEdges φ).powerset,
      partialCoverWeight φ Er =
        if ∃ x : Fin n → Bool, evalMonTwoSATPairs φ x = true ∧ Er = inducedPartialCover φ x then
          (4 : ℤ) ^ φ.length
        else 0 := fun Er hEr ↦ (twoSAT_perm_lemma φ hocc Er (Finset.mem_powerset.mp hEr)).1
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 2
  symm
  refine Finset.card_bij
    (fun x _ ↦ inducedPartialCover φ x)
    (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (inducedPartialCover_subset φ x),
       x, (Finset.mem_filter.mp hx).2, rfl⟩)
    (fun _ _ _ _ h ↦ inducedPartialCover_injective hocc h)
    (fun Er hEr ↦ by
      obtain ⟨_, x, hx, rfl⟩ := Finset.mem_filter.mp hEr
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩, rfl⟩)

end Papers.arxiv_2304_02524

end
