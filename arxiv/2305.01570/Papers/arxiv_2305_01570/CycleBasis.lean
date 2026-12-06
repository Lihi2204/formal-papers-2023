module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Grasegger, Jan Legerský, "Flexibility
   and rigidity of frameworks consisting of triangles and parallelograms", arXiv:2305.01570v2,
   https://arxiv.org/abs/2305.01570, DOI: https://doi.org/10.1016/j.comgeo.2023.102055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Basis.Basic
public import Papers.arxiv_2305_01570.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.SetTheory.Cardinal.Order

/-!
# Appendix A: Verification of Walk-Independence via Fundamental Cycle Basis

This file formalizes Appendix A (*Verification of walk-independence*) of Grasegger and Legerský's
*Flexibility and rigidity of frameworks consisting of triangles and parallelograms*
(`arXiv:2305.01570v2`):

* `GraphOrientation`, `IsCirculation`, `circulationSubmodule`, `walkCirculation`, and
  `walkCirculation_isCirculation` (Definition A.2): orientations of simple graphs, the
  $\mathbb{Q}$-vector space of circulations, and the circulation associated to a closed walk.
* `uniqueTreePath`, `fundamentalCycle`, `fundamentalCycleBasis`,
  `card_nonTreeEdges_add_card_vertex`, and `finrank_circulationSubmodule_add_card_vertex`:
  fundamental cycles associated to a spanning tree $T$ form a basis of the circulation space of
  dimension $|E_G| - |V_G| + 1$.
* `prop_zeroSumCheck` (Proposition A.1): a parallelogram placement $(G, \rho)$ is walk-independent
  if and only if the zero-sum condition holds on every fundamental cycle $C_e^T$
  ($e \in E_G \setminus E_T$).
* `treePotential`, `walkClassSum_fundamentalCycle_eq_zero_iff_treePotential`, and
  `card_APClass_le_card_vertex_sub_one`: tree-potential formulation of the fundamental-cycle check
  and the bound $|{\rm APClass}(G)| \le |V_G| - 1$ for walk-independent connected frameworks.
-/

public section

namespace Papers.arxiv_2305_01570

/-! ### Graph Orientations and Circulations (Definition A.2) -/

section Circulations

variable {V : Type*}

/-- An orientation $\vec{G} = (V_G, A)$ of a simple graph $G$: each undirected edge $\{u, v\}$
of $G$ is assigned a unique direction $(u, v)$ or $(v, u)$. -/
structure GraphOrientation (G : SimpleGraph V) where
  /-- The directed arc set $A \subseteq V \times V$. -/
  arcSet : Set (V × V)
  /-- Every arc underlies an edge of $G$. -/
  adj_of_arc : ∀ {u v : V}, (u, v) ∈ arcSet → G.Adj u v
  /-- Every edge of $G$ is oriented in at least one direction. -/
  or_of_adj : ∀ {u v : V}, G.Adj u v → (u, v) ∈ arcSet ∨ (v, u) ∈ arcSet
  /-- No edge is oriented in both directions. -/
  not_both : ∀ {u v : V}, (u, v) ∈ arcSet → (v, u) ∉ arcSet

attribute [nolint defsWithUnderscore] GraphOrientation.arcSet

/-- The directed arc relation $A \subseteq V \times V$ of an orientation `O`. -/
@[nolint defsWithUnderscore]
abbrev GraphOrientation.arc {G : SimpleGraph V} (O : GraphOrientation G) (u v : V) : Prop :=
  (u, v) ∈ O.arcSet

/-- Every simple graph admits an orientation (via a well-ordering of its vertex set). -/
theorem exists_graphOrientation (G : SimpleGraph V) : Nonempty (GraphOrientation G) := by
  refine ⟨⟨{ p : V × V | G.Adj p.1 p.2 ∧ WellOrderingRel p.1 p.2 }, ?_, ?_, ?_⟩⟩
  · intro u v h
    exact h.1
  · intro u v h
    have hne : u ≠ v := G.ne_of_adj h
    rcases trichotomous_of WellOrderingRel u v with hlt | rfl | hgt
    · exact Or.inl ⟨h, hlt⟩
    · exact (hne rfl).elim
    · exact Or.inr ⟨h.symm, hgt⟩
  · intro u v h1 h2
    exact asymm_of WellOrderingRel h1.2 h2.2

/-- The subtype of oriented arcs $A = \{(u, v) \in V \times V \mid \mathrm{arc}(u, v)\}$. -/
@[nolint defsWithUnderscore]
abbrev GraphOrientation.Arc {G : SimpleGraph V} (O : GraphOrientation G) : Type _ :=
  { p : V × V // O.arc p.1 p.2 }

/-- Conservation law: a vector $c \in \mathbb{Q}^A$ is a circulation if at
every vertex $v \in V_G$, the incoming sum equals the outgoing sum. -/
@[nolint defsWithUnderscore]
def IsCirculation {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] (c : O.Arc → ℚ) : Prop :=
  ∀ v : V,
    ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = v), c e =
      ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = v), c e

theorem isCirculation_def {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] (c : O.Arc → ℚ) :
    IsCirculation O c =
      (∀ v : V,
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = v), c e =
          ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = v), c e) := by rfl

/-- The $\mathbb{Q}$-subspace of all circulations on an oriented graph $\vec{G}$. -/
@[nolint defsWithUnderscore]
def circulationSubmodule {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] : Submodule ℚ (O.Arc → ℚ) where
  carrier := { c | IsCirculation O c }
  zero_mem' := by
    intro v
    simp
  add_mem' := by
    intro c₁ c₂ h₁ h₂ v
    simp only [Pi.add_apply, Finset.sum_add_distrib, h₁ v, h₂ v]
  smul_mem' := by
    intro q c hc v
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hc v]

@[simp] theorem mem_circulationSubmodule {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] {c : O.Arc → ℚ} :
    c ∈ circulationSubmodule O ↔ IsCirculation O c := by rfl

/-- Single-step indicator vector on arcs: `+1` on `(u, v)`, `-1` on `(v, u)`, and `0` elsewhere. -/
private def stepVec {G : SimpleGraph V} (O : GraphOrientation G) [DecidableEq V]
    (u v : V) (e : O.Arc) : ℚ :=
  if e.1 = (u, v) then 1 else if e.1 = (v, u) then -1 else 0

/-- The signed traversal count $\mathbf{c}_W \in \mathbb{Q}^A$ of a walk $W$ in $G$: `+1` for
each forward traversal of an arc and `-1` for each backward traversal. -/
@[nolint defsWithUnderscore]
def walkCirculation {G : SimpleGraph V} (O : GraphOrientation G) [DecidableEq V] :
    ∀ {u v : V}, G.Walk u v → (O.Arc → ℚ)
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ W => fun e ↦ stepVec O u v e + walkCirculation O W e

@[simp] theorem walkCirculation_nil {G : SimpleGraph V} (O : GraphOrientation G) [DecidableEq V]
    (u : V) :
    walkCirculation O (SimpleGraph.Walk.nil : G.Walk u u) = 0 := by rfl

theorem walkCirculation_cons {G : SimpleGraph V} (O : GraphOrientation G) [DecidableEq V]
    {u v w : V} (h : G.Adj u v) (W : G.Walk v w) (e : O.Arc) :
    walkCirculation O (SimpleGraph.Walk.cons h W) e =
      (if e.1 = (u, v) then (1 : ℚ) else if e.1 = (v, u) then -1 else 0) +
        walkCirculation O W e := by rfl

@[simp] theorem walkCirculation_append {G : SimpleGraph V} (O : GraphOrientation G)
    [DecidableEq V] {u v w : V} (W₁ : G.Walk u v) (W₂ : G.Walk v w) :
    walkCirculation O (W₁.append W₂) = walkCirculation O W₁ + walkCirculation O W₂ := by
  induction W₁ with
  | nil =>
    ext e
    simp [walkCirculation_nil O]
  | cons h W ih =>
    ext e
    simp only [SimpleGraph.Walk.cons_append, walkCirculation_cons, Pi.add_apply]
    rw [ih]
    simp only [Pi.add_apply]
    ring

private theorem stepVec_netFlow {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] {u v : V} (h : G.Adj u v) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), stepVec O u v e) -
      (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), stepVec O u v e) =
      (if v = x then (1 : ℚ) else 0) - (if u = x then 1 else 0) := by
  have hne : u ≠ v := G.ne_of_adj h
  rcases O.or_of_adj h with harc | harc
  · let e₀ : O.Arc := ⟨(u, v), harc⟩
    have hzero : ∀ e : O.Arc, e ≠ e₀ → stepVec O u v e = 0 := by
      intro e hne₀
      have h1 : e.1 ≠ (u, v) := fun heq ↦ hne₀ (Subtype.ext heq)
      have h2 : e.1 ≠ (v, u) := by
        intro heq
        have ha : O.arc v u := by
          have h := e.2; rw [heq] at h; exact h
        exact O.not_both harc ha
      simp [stepVec, h1, h2]
    have he₀_val : stepVec O u v e₀ = 1 := by simp [stepVec, e₀]
    have hin :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), stepVec O u v e =
          if v = x then 1 else 0 := by
      by_cases hvx : v = x
      · rw [Finset.sum_eq_single e₀]
        · rw [he₀_val]; simp [hvx]
        · intro e _ hene; exact hzero e hene
        · intro hnot
          exfalso
          apply hnot
          simp [e₀, hvx]
      · simp only [hvx, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro e he
        apply hzero e
        rintro rfl
        simp [e₀, hvx] at he
    have hout :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), stepVec O u v e =
          if u = x then 1 else 0 := by
      by_cases hux : u = x
      · rw [Finset.sum_eq_single e₀]
        · rw [he₀_val]; simp [hux]
        · intro e _ hene; exact hzero e hene
        · intro hnot
          exfalso
          apply hnot
          simp [e₀, hux]
      · simp only [hux, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro e he
        apply hzero e
        rintro rfl
        simp [e₀, hux] at he
    rw [hin, hout]
  · let e₀ : O.Arc := ⟨(v, u), harc⟩
    have hzero : ∀ e : O.Arc, e ≠ e₀ → stepVec O u v e = 0 := by
      intro e hne₀
      have h2 : e.1 ≠ (v, u) := fun heq ↦ hne₀ (Subtype.ext heq)
      have h1 : e.1 ≠ (u, v) := by
        intro heq
        have ha : O.arc u v := by
          have h := e.2; rw [heq] at h; exact h
        exact O.not_both harc ha
      simp [stepVec, h1, h2]
    have he₀_val : stepVec O u v e₀ = -1 := by
      have hne_pair : (v, u) ≠ (u, v) := fun heq ↦ hne (Prod.mk.inj heq).1.symm
      simp [stepVec, e₀, hne_pair]
    have hin :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), stepVec O u v e =
          if u = x then -1 else 0 := by
      by_cases hux : u = x
      · rw [Finset.sum_eq_single e₀]
        · rw [he₀_val]; simp [hux]
        · intro e _ hene; exact hzero e hene
        · intro hnot
          exfalso
          apply hnot
          simp [e₀, hux]
      · simp only [hux, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro e he
        apply hzero e
        rintro rfl
        simp [e₀, hux] at he
    have hout :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), stepVec O u v e =
          if v = x then -1 else 0 := by
      by_cases hvx : v = x
      · rw [Finset.sum_eq_single e₀]
        · rw [he₀_val]; simp [hvx]
        · intro e _ hene; exact hzero e hene
        · intro hnot
          exfalso
          apply hnot
          simp [e₀, hvx]
      · simp only [hvx, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro e he
        apply hzero e
        rintro rfl
        simp [e₀, hvx] at he
    rw [hin, hout]
    split_ifs <;> ring

private theorem walkCirculation_netFlow {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] {a b : V} (W : G.Walk a b) (x : V) :
    (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), walkCirculation O W e) -
      (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), walkCirculation O W e) =
      (if b = x then (1 : ℚ) else 0) - (if a = x then 1 else 0) := by
  induction W with
  | nil => simp
  | cons h W ih =>
    rename_i u v b
    have hstep := stepVec_netFlow O h x
    have hsum_in :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x),
          walkCirculation O (SimpleGraph.Walk.cons h W) e =
        (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), stepVec O u v e) +
          ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = x), walkCirculation O W e := by
      rw [← Finset.sum_add_distrib]
      rfl
    have hsum_out :
        ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x),
          walkCirculation O (SimpleGraph.Walk.cons h W) e =
        (∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), stepVec O u v e) +
          ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = x), walkCirculation O W e := by
      rw [← Finset.sum_add_distrib]
      rfl
    rw [hsum_in, hsum_out]
    linarith

/-- Every closed walk $C$ in $G$ induces a circulation $\mathbf{c}_C \in \mathbb{Q}^A$. -/
theorem walkCirculation_isCirculation {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] {u : V} (C : G.Walk u u) :
    IsCirculation O (walkCirculation O C) := by
  intro x
  have h := walkCirculation_netFlow O C x
  linarith

end Circulations

/-! ### Fundamental Cycles and Fundamental Cycle Basis -/

section FundamentalCycleBasis

variable {V : Type*}

/-- The unique simple path between two vertices `u` and `v` in a tree `T`. -/
@[nolint defsWithUnderscore]
noncomputable def uniqueTreePath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

theorem uniqueTreePath_isPath {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (uniqueTreePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

theorem uniqueTreePath_unique {T : SimpleGraph V} (hT : T.IsTree) {u v : V}
    (p : T.Walk u v) (hp : p.IsPath) :
    p = uniqueTreePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

@[simp] theorem uniqueTreePath_self {T : SimpleGraph V} (hT : T.IsTree) (u : V) :
    uniqueTreePath hT u u = SimpleGraph.Walk.nil :=
  (uniqueTreePath_unique hT SimpleGraph.Walk.nil SimpleGraph.Walk.IsPath.nil).symm

theorem uniqueTreePath_reverse {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    (uniqueTreePath hT u v).reverse = uniqueTreePath hT v u :=
  uniqueTreePath_unique hT _ (uniqueTreePath_isPath hT u v).reverse

/-- The fundamental cycle $C_e^T$ determined by a spanning tree $T \le G$ and an edge $u \sim v$
of $G$: traverse $(u, v)$ followed by the unique path in $T$ from $v$ back to $u$. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalCycle {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {u v : V} (h : G.Adj u v) : G.Walk u u :=
  SimpleGraph.Walk.cons h ((uniqueTreePath hT v u).mapLe hTG)

/-- The subtype of arcs of an orientation `O` of `G` that do not belong to the spanning tree `T`. -/
@[nolint defsWithUnderscore]
abbrev NonTreeArc {G : SimpleGraph V} (O : GraphOrientation G) (T : SimpleGraph V) : Type _ :=
  { e : O.Arc // ¬T.Adj e.1.1 e.1.2 }

/-- The circulation vector $\mathbf{c}_{C_e^T}$ of the fundamental cycle associated to a
non-tree arc $e \in A \setminus E_T$. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalCycleVec {G T : SimpleGraph V} (O : GraphOrientation G)
    [DecidableEq V] (hTG : T ≤ G) (hT : T.IsTree) (e : NonTreeArc O T) : O.Arc → ℚ :=
  walkCirculation O (fundamentalCycle hTG hT (O.adj_of_arc e.1.2))

theorem fundamentalCycleVec_isCirculation {G T : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] (hTG : T ≤ G) (hT : T.IsTree) (e : NonTreeArc O T) :
    IsCirculation O (fundamentalCycleVec O hTG hT e) :=
  walkCirculation_isCirculation O (fundamentalCycle hTG hT (O.adj_of_arc e.1.2))

private theorem walkCirculation_mapLe_eq_zero_of_not_adj {G T : SimpleGraph V}
    (O : GraphOrientation G) [DecidableEq V] (hTG : T ≤ G)
    {a b : V} (W : T.Walk a b) {e : O.Arc} (hnot : ¬T.Adj e.1.1 e.1.2) :
    walkCirculation O (W.mapLe hTG) e = 0 := by
  induction W with
  | nil => rfl
  | cons h W ih =>
    rename_i u v b
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, walkCirculation_cons, ih,
      add_zero]
    have h1 : e.1 ≠ (u, v) := by
      intro heq
      apply hnot
      have h1' : e.1.1 = u := congrArg Prod.fst heq
      have h2' : e.1.2 = v := congrArg Prod.snd heq
      rw [h1', h2']
      exact h
    have h2 : e.1 ≠ (v, u) := by
      intro heq
      apply hnot
      have h1' : e.1.1 = v := congrArg Prod.fst heq
      have h2' : e.1.2 = u := congrArg Prod.snd heq
      rw [h1', h2']
      exact h.symm
    simp [h1, h2]

/-- On non-tree arcs, the fundamental cycle vectors satisfy the Kronecker delta relation
$\mathbf{c}_{C_e^T}(e') = \delta_{e, e'}$. -/
theorem fundamentalCycleVec_apply_nonTree {G T : SimpleGraph V} (O : GraphOrientation G)
    [DecidableEq V] (hTG : T ≤ G) (hT : T.IsTree) (e e' : NonTreeArc O T) :
    fundamentalCycleVec O hTG hT e e'.1 = if e' = e then 1 else 0 := by
  simp only [fundamentalCycleVec, fundamentalCycle, walkCirculation_cons]
  rw [walkCirculation_mapLe_eq_zero_of_not_adj O hTG _ e'.2, add_zero]
  by_cases heq : e' = e
  · subst heq
    simp
  · have h1 : e'.1.1 ≠ (e.1.1.1, e.1.1.2) := fun h ↦ heq (Subtype.ext (Subtype.ext h))
    have h2 : e'.1.1 ≠ (e.1.1.2, e.1.1.1) := by
      intro h
      have harc : O.arc e.1.1.2 e.1.1.1 := by
        have := e'.1.2
        rw [h] at this
        exact this
      exact O.not_both e.1.2 harc
    simp [heq, h1, h2]

private theorem exists_degree_one_of_isAcyclic_ne_bot [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) (hne : T ≠ ⊥) :
    ∃ v : V, T.degree v = 1 := by
  classical
  by_contra hall
  push Not at hall
  let W : Finset V := Finset.univ.filter (fun v ↦ 0 < T.degree v)
  have hW_nonempty : W.Nonempty := by
    have hedge : T.edgeFinset.Nonempty := SimpleGraph.edgeFinset_nonempty.mpr hne
    rcases hedge with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.degree_pos_left⟩⟩
  have hdeg_ge2 : ∀ v ∈ W, 2 ≤ T.degree v := by
    intro v hv
    have hpos : 0 < T.degree v := (Finset.mem_filter.mp hv).2
    have hne1 : T.degree v ≠ 1 := hall v
    omega
  have hsum_eq : ∑ v ∈ W, T.degree v = ∑ v : V, T.degree v := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v _ hv
    have hnot : ¬0 < T.degree v := fun hp ↦ hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hp⟩)
    omega
  have hcard_le : W.card ≤ T.edgeFinset.card := by
    have h2 : 2 * W.card ≤ 2 * T.edgeFinset.card := by
      calc
        2 * W.card = ∑ _v ∈ W, 2 := by simp [mul_comm]
        _ ≤ ∑ v ∈ W, T.degree v := Finset.sum_le_sum hdeg_ge2
        _ = ∑ v : V, T.degree v := hsum_eq
        _ = 2 * T.edgeFinset.card := T.sum_degrees_eq_twice_card_edges
    exact Nat.le_of_mul_le_mul_left h2 (by decide : 0 < 2)
  let H : SimpleGraph W := T.induce (W : Set V)
  have hW_ne : Nonempty W := ⟨⟨hW_nonempty.choose, hW_nonempty.choose_spec⟩⟩
  have hedge_le : T.edgeFinset.card ≤ H.edgeSet.ncard := by
    have hfin : H.edgeSet.Finite := Set.toFinite _
    rw [← Set.ncard_coe_finset T.edgeFinset]
    let f : Sym2 W → Sym2 V := Sym2.map Subtype.val
    have hf_inj : Function.Injective f := Sym2.map.injective Subtype.val_injective
    have hsub : (T.edgeFinset : Set (Sym2 V)) ⊆ f '' H.edgeSet := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have hadj : T.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hu : u ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hadj.degree_pos_left⟩
        have hv : v ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hadj.degree_pos_right⟩
        refine ⟨s(⟨u, hu⟩, ⟨v, hv⟩), ?_, rfl⟩
        exact hadj
    calc
      (T.edgeFinset : Set (Sym2 V)).ncard ≤ (f '' H.edgeSet).ncard :=
        Set.ncard_le_ncard hsub (hfin.image f)
      _ = H.edgeSet.ncard := Set.ncard_image_of_injective H.edgeSet hf_inj
  have hV_le : Nat.card W ≤ H.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    exact le_trans hcard_le hedge_le
  rcases SimpleGraph.exists_isCycle_of_card_le hV_le with ⟨v, c, hc⟩
  let emb : H ↪g T := SimpleGraph.Embedding.induce (W : Set V)
  exact hT (c.map emb.toHom) (hc.map emb.injective)

/-- Any circulation on an oriented graph `O` that vanishes outside an acyclic subgraph `T`
must be identically zero. -/
theorem circulation_eq_zero_of_supported_on_acyclic [Finite V] [DecidableEq V]
    {G : SimpleGraph V} (O : GraphOrientation G) [Fintype O.Arc]
    {T : SimpleGraph V} (hT : T.IsAcyclic)
    {c : O.Arc → ℚ} (hc : IsCirculation O c)
    (hsupp : ∀ e : O.Arc, ¬T.Adj e.1.1 e.1.2 → c e = 0) :
    c = 0 := by
  have := Fintype.ofFinite V
  classical
  suffices hgen : ∀ n : ℕ, ∀ (F : SimpleGraph V),
      F.IsAcyclic → F.edgeFinset.card = n →
      (∀ e : O.Arc, ¬F.Adj e.1.1 e.1.2 → c e = 0) → c = 0 by
    exact hgen T.edgeFinset.card T hT rfl hsupp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F hF hcard hsuppF
    by_cases hbot : F = ⊥
    · ext e
      apply hsuppF e
      rw [hbot]
      exact fun h ↦ h
    · rcases exists_degree_one_of_isAcyclic_ne_bot hF hbot with ⟨v, hv⟩
      rcases (SimpleGraph.degree_eq_one_iff_existsUnique_adj (G := F) (v := v)).mp hv with
        ⟨u, hvu, huniq⟩
      have hce_zero : ∀ e : O.Arc, (e.1 = (v, u) ∨ e.1 = (u, v)) → c e = 0 := by
        intro e₀ he₀
        have hcons := hc v
        have hother : ∀ e : O.Arc, (e.1.2 = v ∨ e.1.1 = v) → e ≠ e₀ → c e = 0 := by
          intro e hinc hne₀
          apply hsuppF e
          intro hadjF
          rcases hinc with htgt | hsrc
          · have heq_u : e.1.1 = u := huniq e.1.1 (htgt ▸ hadjF.symm)
            have hp : e.1 = (u, v) := Prod.ext heq_u htgt
            rcases he₀ with he₀' | he₀'
            · have harc1 : O.arc v u := by
                have h := e₀.2; rw [he₀'] at h; exact h
              have harc2 : O.arc u v := by
                have h := e.2; rw [hp] at h; exact h
              exact O.not_both harc1 harc2
            · exact hne₀ (Subtype.ext (hp.trans he₀'.symm))
          · have heq_u : e.1.2 = u := huniq e.1.2 (hsrc ▸ hadjF)
            have hp : e.1 = (v, u) := Prod.ext hsrc heq_u
            rcases he₀ with he₀' | he₀'
            · exact hne₀ (Subtype.ext (hp.trans he₀'.symm))
            · have harc1 : O.arc u v := by
                have h := e₀.2; rw [he₀'] at h; exact h
              have harc2 : O.arc v u := by
                have h := e.2; rw [hp] at h; exact h
              exact O.not_both harc1 harc2
        rcases he₀ with he₀_out | he₀_in
        · have hne_uv : u ≠ v := F.ne_of_adj hvu.symm
          have hin0 :
              ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = v), c e = 0 := by
            apply Finset.sum_eq_zero
            intro e he
            have htgt : e.1.2 = v := (Finset.mem_filter.mp he).2
            apply hother e (Or.inl htgt)
            rintro rfl
            rw [he₀_out] at htgt
            exact hne_uv htgt
          have hout :
              ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = v), c e = c e₀ := by
            rw [Finset.sum_eq_single e₀]
            · intro e he hne₀
              exact hother e (Or.inr (Finset.mem_filter.mp he).2) hne₀
            · intro hnot
              exfalso
              apply hnot
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, by rw [he₀_out]⟩
          rw [hin0, hout] at hcons
          exact hcons.symm
        · have hne_vu : v ≠ u := F.ne_of_adj hvu
          have hout0 :
              ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.1 = v), c e = 0 := by
            apply Finset.sum_eq_zero
            intro e he
            have hsrc : e.1.1 = v := (Finset.mem_filter.mp he).2
            apply hother e (Or.inr hsrc)
            rintro rfl
            rw [he₀_in] at hsrc
            exact hne_vu hsrc.symm
          have hin :
              ∑ e ∈ Finset.univ.filter (fun e : O.Arc ↦ e.1.2 = v), c e = c e₀ := by
            rw [Finset.sum_eq_single e₀]
            · intro e he hne₀
              exact hother e (Or.inl (Finset.mem_filter.mp he).2) hne₀
            · intro hnot
              exfalso
              apply hnot
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ e₀, by rw [he₀_in]⟩
          rw [hin, hout0] at hcons
          exact hcons
      let F' : SimpleGraph V := F.deleteEdges {s(v, u)}
      have hF'_le : F' ≤ F := SimpleGraph.deleteEdges_le {s(v, u)}
      have hF'_acyc : F'.IsAcyclic := hF.anti hF'_le
      have hmem_vu : s(v, u) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvu
      have hnotmem_vu : s(v, u) ∉ F'.edgeFinset := by
        rw [SimpleGraph.mem_edgeFinset]
        simp [F']
      have hssub : F'.edgeFinset ⊂ F.edgeFinset := by
        rw [Finset.ssubset_iff_of_subset (SimpleGraph.edgeFinset_subset_edgeFinset.mpr hF'_le)]
        exact ⟨s(v, u), hmem_vu, hnotmem_vu⟩
      have hlt : F'.edgeFinset.card < n := by
        rw [← hcard]
        exact Finset.card_lt_card hssub
      have hsuppF' : ∀ e : O.Arc, ¬F'.Adj e.1.1 e.1.2 → c e = 0 := by
        intro e hnF'
        by_cases hFadj : F.Adj e.1.1 e.1.2
        · have hsym : s(e.1.1, e.1.2) = s(v, u) := by
            by_contra hne_s
            apply hnF'
            rw [SimpleGraph.deleteEdges_adj]
            exact ⟨hFadj, by simp [hne_s]⟩
          rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hce_zero e (Or.inl (Prod.ext h1 h2))
          · exact hce_zero e (Or.inr (Prod.ext h1 h2))
        · exact hsuppF e hFadj
      exact ih F'.edgeFinset.card hlt F' hF'_acyc (by convert rfl) hsuppF'

/-- The fundamental cycle circulations form a linearly independent family over $\mathbb{Q}$. -/
theorem fundamentalCycleVec_linearIndependent {G T : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] (hTG : T ≤ G) (hT : T.IsTree) :
    LinearIndependent ℚ
      (fun e : NonTreeArc O T ↦
        (⟨fundamentalCycleVec O hTG hT e,
          (mem_circulationSubmodule O).mpr
            (fundamentalCycleVec_isCirculation O hTG hT e)⟩ : circulationSubmodule O)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro f hf e₀
  have heval := congrArg (fun x : circulationSubmodule O ↦ x.1 e₀.1) hf
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, ZeroMemClass.coe_zero, Pi.zero_apply] at heval
  have hdelta :
      ∑ e : NonTreeArc O T, f e * fundamentalCycleVec O hTG hT e e₀.1 = f e₀ := by
    rw [Finset.sum_eq_single e₀]
    · rw [fundamentalCycleVec_apply_nonTree]
      simp
    · intro e _ hne
      rw [fundamentalCycleVec_apply_nonTree]
      have hne' : e₀ ≠ e := Ne.symm hne
      simp [hne']
    · intro hnot
      exact (hnot (Finset.mem_univ e₀)).elim
  rw [← hdelta]
  exact heval

/-- Every circulation on a finite oriented graph $\vec{G}$ is a $\mathbb{Q}$-linear
combination of the fundamental cycle circulations associated to a spanning tree $T \le G$. -/
theorem fundamentalCycleVec_span [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    (O : GraphOrientation G) [Fintype O.Arc] (hTG : T ≤ G) (hT : T.IsTree) :
    Submodule.span ℚ
      (Set.range (fun e : NonTreeArc O T ↦
        (⟨fundamentalCycleVec O hTG hT e,
          (mem_circulationSubmodule O).mpr
            (fundamentalCycleVec_isCirculation O hTG hT e)⟩ : circulationSubmodule O))) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro c _
  let c₀ : circulationSubmodule O :=
    ∑ e : NonTreeArc O T,
      c.1 e.1 • (⟨fundamentalCycleVec O hTG hT e,
        (mem_circulationSubmodule O).mpr
          (fundamentalCycleVec_isCirculation O hTG hT e)⟩ : circulationSubmodule O)
  have hc₀_mem : c₀ ∈ Submodule.span ℚ
      (Set.range (fun e : NonTreeArc O T ↦
        (⟨fundamentalCycleVec O hTG hT e,
          (mem_circulationSubmodule O).mpr
            (fundamentalCycleVec_isCirculation O hTG hT e)⟩ : circulationSubmodule O))) := by
    apply Submodule.sum_mem
    intro e _
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
  have hdiff_zero : (c - c₀).1 = 0 := by
    apply circulation_eq_zero_of_supported_on_acyclic O hT.isAcyclic
      ((mem_circulationSubmodule O).mp (c - c₀).2)
    intro e hnT
    let e' : NonTreeArc O T := ⟨e, hnT⟩
    simp only [Submodule.coe_sub, Pi.sub_apply, c₀, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum :
        ∑ a : NonTreeArc O T, c.1 a.1 * fundamentalCycleVec O hTG hT a e'.1 = c.1 e'.1 := by
      rw [Finset.sum_eq_single e']
      · rw [fundamentalCycleVec_apply_nonTree]
        simp
      · intro a _ hne
        rw [fundamentalCycleVec_apply_nonTree]
        have hne' : e' ≠ a := Ne.symm hne
        simp [hne']
      · intro hnot
        exact (hnot (Finset.mem_univ e')).elim
    change c.1 e'.1 - ∑ a : NonTreeArc O T, c.1 a.1 * fundamentalCycleVec O hTG hT a e'.1 = 0
    rw [hsum, sub_self]
  have heq : c = c₀ := sub_eq_zero.mp (Subtype.ext hdiff_zero)
  rw [heq]
  exact hc₀_mem

/-- **Fundamental cycle basis**: the fundamental cycle circulations form a $\mathbb{Q}$-basis
of the circulation space `circulationSubmodule O`. -/
@[nolint defsWithUnderscore]
noncomputable def fundamentalCycleBasis [Finite V] [DecidableEq V] {G T : SimpleGraph V}
    (O : GraphOrientation G) [Fintype O.Arc] (hTG : T ≤ G) (hT : T.IsTree) :
    Module.Basis (NonTreeArc O T) ℚ (circulationSubmodule O) :=
  Module.Basis.mk (fundamentalCycleVec_linearIndependent O hTG hT)
    (le_of_eq (fundamentalCycleVec_span O hTG hT).symm)

/-- There are exactly $|E_G| - |V_G| + 1$ non-tree edges (fundamental cycles) for any spanning
tree $T$ of a finite graph $G$. -/
theorem card_nonTreeEdges_add_card_vertex [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hTG : T ≤ G) (hT : T.IsTree) :
    (G.edgeFinset \ T.edgeFinset).card + Fintype.card V = G.edgeFinset.card + 1 := by
  have hsub : T.edgeFinset ⊆ G.edgeFinset :=
    SimpleGraph.edgeFinset_subset_edgeFinset.mpr hTG
  have hsdiff : (G.edgeFinset \ T.edgeFinset).card + T.edgeFinset.card = G.edgeFinset.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have htree : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  omega

/-- The non-tree arcs of an orientation `O` are in bijection with $E_G \setminus E_T$. -/
theorem card_nonTreeArc_eq [Fintype V] [DecidableEq V] {G T : SimpleGraph V}
    (O : GraphOrientation G) [Fintype O.Arc] [DecidableRel G.Adj] [DecidableRel T.Adj] :
    Fintype.card (NonTreeArc O T) = (G.edgeFinset \ T.edgeFinset).card := by
  classical
  let f : NonTreeArc O T → ↑(G.edgeFinset \ T.edgeFinset) :=
    fun e ↦ ⟨s(e.1.1.1, e.1.1.2), Finset.mem_sdiff.mpr
      ⟨SimpleGraph.mem_edgeFinset.mpr (O.adj_of_arc e.1.2),
       fun h ↦ e.2 (SimpleGraph.mem_edgeFinset.mp h)⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro a b hab
      have hsym : s(a.1.1.1, a.1.1.2) = s(b.1.1.1, b.1.1.2) := congrArg Subtype.val hab
      rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
      · exfalso
        have harc : O.arc b.1.1.2 b.1.1.1 := by
          have := a.1.2
          rw [h1, h2] at this
          exact this
        exact O.not_both b.1.2 harc
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        rcases Finset.mem_sdiff.mp he with ⟨hG, hnotT⟩
        have hadjG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hG
        have hnadjT : ¬T.Adj u v := fun h ↦ hnotT (SimpleGraph.mem_edgeFinset.mpr h)
        rcases O.or_of_adj hadjG with harc | harc
        · exact ⟨⟨⟨(u, v), harc⟩, hnadjT⟩, rfl⟩
        · exact ⟨⟨⟨(v, u), harc⟩, fun h ↦ hnadjT h.symm⟩, Subtype.ext Sym2.eq_swap⟩
  have hcard := Fintype.card_of_bijective hbij
  rw [Fintype.card_coe] at hcard
  exact hcard

/-- The dimension of the circulation space equals $|E_G| - |V_G| + 1$. -/
theorem finrank_circulationSubmodule_add_card_vertex [Fintype V] [DecidableEq V]
    {G T : SimpleGraph V} (O : GraphOrientation G) [Fintype O.Arc]
    [DecidableRel G.Adj] (hTG : T ≤ G) (hT : T.IsTree) :
    Module.finrank ℚ (circulationSubmodule O) + Fintype.card V = G.edgeFinset.card + 1 := by
  classical
  rw [Module.finrank_eq_card_basis (fundamentalCycleBasis O hTG hT),
    card_nonTreeArc_eq O, card_nonTreeEdges_add_card_vertex hTG hT]

end FundamentalCycleBasis

/-! ### Proposition A.1: Checking Walk-Independence on Fundamental Cycles -/

section ZeroSumCheck

variable {V : Type*}

/-- Evaluate a circulation $c \in \mathbb{Q}^A$ against the edge displacements of a single
angle-preserving class $r$:
$\sum_{(u, v) \in r \cap A} c(u, v) (\rho(v) - \rho(u))$. -/
@[nolint defsWithUnderscore]
noncomputable def circulationClassEval {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G)
    (c : O.Arc → ℚ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ e : O.Arc,
    @ite _ (apClassOfAdj G (O.adj_of_arc e.2) = r) (Classical.propDecidable _)
      (((c e : ℚ) : ℝ) • (ρ e.1.2 - ρ e.1.1)) 0

private theorem circulationClassEval_add {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G)
    (c₁ c₂ : O.Arc → ℚ) :
    circulationClassEval O ρ r (c₁ + c₂) =
      circulationClassEval O ρ r c₁ + circulationClassEval O ρ r c₂ := by
  simp only [circulationClassEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  by_cases hr : apClassOfAdj G (O.adj_of_arc e.2) = r
  · simp only [hr, ↓reduceIte, Pi.add_apply, Rat.cast_add, add_smul]
  · simp only [hr, ↓reduceIte, add_zero]

private theorem circulationClassEval_smul {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G)
    (q : ℚ) (c : O.Arc → ℚ) :
    circulationClassEval O ρ r (q • c) =
      ((q : ℚ) : ℝ) • circulationClassEval O ρ r c := by
  simp only [circulationClassEval, Finset.smul_sum]
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  by_cases hr : apClassOfAdj G (O.adj_of_arc e.2) = r
  · simp only [hr, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul]
  · simp only [hr, ↓reduceIte, smul_zero]

private theorem circulationClassEval_zero {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G) :
    circulationClassEval O ρ r 0 = 0 := by
  simp only [circulationClassEval]
  apply Finset.sum_eq_zero
  intro e _
  by_cases hr : apClassOfAdj G (O.adj_of_arc e.2) = r
  · simp [hr]
  · simp [hr]

private theorem circulationClassEval_sum {ι : Type*} {G : SimpleGraph V}
    (O : GraphOrientation G) [Fintype O.Arc] (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) (s : Finset ι) (f : ι → O.Arc → ℚ) :
    circulationClassEval O ρ r (∑ i ∈ s, f i) =
      ∑ i ∈ s, circulationClassEval O ρ r (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circulationClassEval_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, circulationClassEval_add, ih, Finset.sum_insert ha]

/-- For every walk $W$ and every angle-preserving class $r$, the walk sum equals the
evaluation of the walk's circulation vector:
$\sum_{(u,v) \in r \cap W} (\rho(v) - \rho(u)) =
 \sum_{(u,v) \in r \cap A} \mathbf{c}_W(u,v) (\rho(v) - \rho(u))$. -/
theorem walkClassSum_eq_circulationClassEval {G : SimpleGraph V} (O : GraphOrientation G)
    [Fintype O.Arc] [DecidableEq V] (ρ : V → EuclideanSpace ℝ (Fin 2))
    (r : APClass G) {a b : V} (W : G.Walk a b) :
    walkClassSum G ρ r W = circulationClassEval O ρ r (walkCirculation O W) := by
  induction W with
  | nil =>
    simp [circulationClassEval_zero]
  | cons h W ih =>
    rename_i u v b
    have hsplit : walkCirculation O (SimpleGraph.Walk.cons h W) =
        stepVec O u v + walkCirculation O W := rfl
    rw [hsplit, circulationClassEval_add, ← ih, walkClassSum_cons]
    congr 1
    have hne : u ≠ v := G.ne_of_adj h
    rcases O.or_of_adj h with harc | harc
    · let e₀ : O.Arc := ⟨(u, v), harc⟩
      have hsum : circulationClassEval O ρ r (stepVec O u v) =
          @ite _ (apClassOfAdj G (O.adj_of_arc e₀.2) = r) (Classical.propDecidable _)
            (((stepVec O u v e₀ : ℚ) : ℝ) • (ρ e₀.1.2 - ρ e₀.1.1)) 0 := by
        simp only [circulationClassEval]
        rw [Finset.sum_eq_single e₀]
        · intro e _ hne₀
          have h1 : e.1 ≠ (u, v) := fun heq ↦ hne₀ (Subtype.ext heq)
          have h2 : e.1 ≠ (v, u) := by
            intro heq
            have ha : O.arc v u := by
              have h := e.2
              rw [heq] at h
              exact h
            exact O.not_both harc ha
          have hz : stepVec O u v e = 0 := by simp [stepVec, h1, h2]
          by_cases hr : apClassOfAdj G (O.adj_of_arc e.2) = r <;> simp [hr, hz]
        · intro hnot
          exact (hnot (Finset.mem_univ e₀)).elim
      rw [hsum]
      have hv1 : stepVec O u v e₀ = 1 := by simp [stepVec, e₀]
      rw [hv1]
      simp [e₀]
    · let e₀ : O.Arc := ⟨(v, u), harc⟩
      have hsum : circulationClassEval O ρ r (stepVec O u v) =
          @ite _ (apClassOfAdj G (O.adj_of_arc e₀.2) = r) (Classical.propDecidable _)
            (((stepVec O u v e₀ : ℚ) : ℝ) • (ρ e₀.1.2 - ρ e₀.1.1)) 0 := by
        simp only [circulationClassEval]
        rw [Finset.sum_eq_single e₀]
        · intro e _ hne₀
          have h2 : e.1 ≠ (v, u) := fun heq ↦ hne₀ (Subtype.ext heq)
          have h1 : e.1 ≠ (u, v) := by
            intro heq
            have ha : O.arc u v := by
              have h := e.2
              rw [heq] at h
              exact h
            exact O.not_both harc ha
          have hz : stepVec O u v e = 0 := by simp [stepVec, h1, h2]
          by_cases hr : apClassOfAdj G (O.adj_of_arc e.2) = r <;> simp [hr, hz]
        · intro hnot
          exact (hnot (Finset.mem_univ e₀)).elim
      rw [hsum]
      have hne_pair : (v, u) ≠ (u, v) := fun heq ↦ hne (Prod.mk.inj heq).1.symm
      have hv1 : stepVec O u v e₀ = -1 := by simp [stepVec, e₀, hne_pair]
      rw [hv1]
      have hcls : apClassOfAdj G (O.adj_of_arc e₀.2) = apClassOfAdj G h :=
        apClassOfAdj_symm G h
      rw [hcls]
      by_cases hr : apClassOfAdj G h = r
      · simp only [hr, ↓reduceIte, e₀, Rat.cast_neg, Rat.cast_one, neg_smul, one_smul]
        abel
      · simp [hr]

/-- **Fundamental-cycle walk-independence test**: Let $(G, \rho)$ be a finite framework with a
parallelogram placement $\rho$, and let $T$ be a spanning tree of $G$. Then $(G, \rho)$ is
walk-independent if and only if the zero-sum condition holds on every fundamental cycle $C_e^T$
($e \in E_G \setminus E_T$). -/
theorem prop_zeroSumCheck [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hρ : IsParallelogramPlacement G ρ) :
    IsWalkIndependent G ρ ↔
      ∀ (r : APClass G) (u v : V) (h : G.Adj u v), ¬T.Adj u v →
        walkClassSum G ρ r (fundamentalCycle hTG hT h) = 0 := by
  rw [isWalkIndependent_def, hasZeroAPWalkSum_def]
  constructor
  · intro hwi r u v h _
    exact hwi.2 r u (fundamentalCycle hTG hT h)
  · intro hfund
    refine ⟨hρ, fun r u C ↦ ?_⟩
    have := Fintype.ofFinite V
    classical
    obtain ⟨O⟩ := exists_graphOrientation G
    let b := fundamentalCycleBasis O hTG hT
    let cC : circulationSubmodule O :=
      ⟨walkCirculation O C, (mem_circulationSubmodule O).mpr (walkCirculation_isCirculation O C)⟩
    have hrepr : cC = ∑ e : NonTreeArc O T, (b.repr cC e) • b e := (b.sum_repr cC).symm
    have hval : walkCirculation O C =
        ∑ e : NonTreeArc O T, (b.repr cC e) • fundamentalCycleVec O hTG hT e := by
      have hcoe := congrArg Subtype.val hrepr
      simpa only [cC, Submodule.coe_sum, Submodule.coe_smul_of_tower, b, fundamentalCycleBasis,
        Module.Basis.mk_apply] using hcoe
    rw [walkClassSum_eq_circulationClassEval O ρ r C, hval, circulationClassEval_sum]
    apply Finset.sum_eq_zero
    intro e _
    rw [circulationClassEval_smul]
    have heval : circulationClassEval O ρ r (fundamentalCycleVec O hTG hT e) =
        walkClassSum G ρ r (fundamentalCycle hTG hT (O.adj_of_arc e.1.2)) :=
      (walkClassSum_eq_circulationClassEval O ρ r _).symm
    rw [heval, hfund r e.1.1.1 e.1.1.2 (O.adj_of_arc e.1.2) e.2, smul_zero]

end ZeroSumCheck

/-! ### Tree-Potential Characterization and AP-Class Count Bound -/

section TreePotential

variable {V : Type*}

/-- The tree potential $z_r(v) = \sum_{(a, b) \in r \cap W} (\rho(b) - \rho(a))$ where $W$ is
the unique path from the fixed root $w_0$ to $v$ in the spanning tree $T$. -/
@[nolint defsWithUnderscore]
noncomputable def treePotential {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (w₀ : V) (r : APClass G) (v : V) :
    EuclideanSpace ℝ (Fin 2) :=
  walkClassSum G ρ r ((uniqueTreePath hT w₀ v).mapLe hTG)

theorem treePotential_root {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (w₀ : V) (r : APClass G) :
    treePotential hTG hT ρ w₀ r w₀ = 0 := by
  simp [treePotential]

/-- For any two vertices $u, v$ in a finite spanning tree $T \le G$, the walk sum along the
unique tree path from $v$ to $u$ equals $z_r(u) - z_r(v)$. -/
theorem walkClassSum_uniqueTreePath_eq_sub_treePotential [Finite V] {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (ρ : V → EuclideanSpace ℝ (Fin 2))
    (w₀ : V) (r : APClass G) (u v : V) :
    walkClassSum G ρ r ((uniqueTreePath hT v u).mapLe hTG) =
      treePotential hTG hT ρ w₀ r u - treePotential hTG hT ρ w₀ r v := by
  have := Fintype.ofFinite V
  classical
  obtain ⟨O⟩ := exists_graphOrientation G
  let C : T.Walk w₀ w₀ :=
    (uniqueTreePath hT w₀ v).append
      ((uniqueTreePath hT v u).append (uniqueTreePath hT u w₀))
  have hcirc_zero : walkCirculation O (C.mapLe hTG) = 0 := by
    apply circulation_eq_zero_of_supported_on_acyclic O hT.isAcyclic
      (walkCirculation_isCirculation O (C.mapLe hTG))
    intro e hnT
    exact walkCirculation_mapLe_eq_zero_of_not_adj O hTG C hnT
  have hsum_zero : walkClassSum G ρ r (C.mapLe hTG) = 0 := by
    rw [walkClassSum_eq_circulationClassEval O ρ r (C.mapLe hTG), hcirc_zero,
      circulationClassEval_zero]
  have hmap_append : C.mapLe hTG =
      ((uniqueTreePath hT w₀ v).mapLe hTG).append
        (((uniqueTreePath hT v u).mapLe hTG).append
          ((uniqueTreePath hT u w₀).mapLe hTG)) := by
    simp only [C, SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_append]
  rw [hmap_append, walkClassSum_append, walkClassSum_append] at hsum_zero
  have hrev : (uniqueTreePath hT u w₀).mapLe hTG =
      ((uniqueTreePath hT w₀ u).mapLe hTG).reverse := by
    rw [← uniqueTreePath_reverse hT w₀ u]
    have hmap_rev : ∀ {a b : V} (p : T.Walk a b),
        p.reverse.mapLe hTG = (p.mapLe hTG).reverse := by
      intro a b p
      induction p with
      | nil => rfl
      | cons h p ih =>
        simp only [SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.mapLe,
          SimpleGraph.Walk.map_append, SimpleGraph.Walk.map_cons, SimpleGraph.Walk.map_nil] at ih ⊢
        rw [ih]
    exact hmap_rev (uniqueTreePath hT w₀ u)
  rw [hrev, walkClassSum_reverse] at hsum_zero
  have heq :
      walkClassSum G ρ r ((uniqueTreePath hT v u).mapLe hTG) -
        (treePotential hTG hT ρ w₀ r u - treePotential hTG hT ρ w₀ r v) =
      walkClassSum G ρ r ((uniqueTreePath hT w₀ v).mapLe hTG) +
        (walkClassSum G ρ r ((uniqueTreePath hT v u).mapLe hTG) +
          -walkClassSum G ρ r ((uniqueTreePath hT w₀ u).mapLe hTG)) := by
    simp only [treePotential]
    abel
  exact sub_eq_zero.mp (heq.trans hsum_zero)

/-- Checking the zero-sum condition on a fundamental cycle $C_{uv}^T$ for class $r$ is
equivalent to $z_r(v) - z_r(u) = \rho(v) - \rho(u)$ when $uv \in r$, and $z_r(v) = z_r(u)$
otherwise. -/
theorem walkClassSum_fundamentalCycle_eq_zero_iff_treePotential [Finite V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (w₀ : V) (r : APClass G)
    {u v : V} (h : G.Adj u v) :
    walkClassSum G ρ r (fundamentalCycle hTG hT h) = 0 ↔
      treePotential hTG hT ρ w₀ r v - treePotential hTG hT ρ w₀ r u =
        @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 := by
  rw [fundamentalCycle, walkClassSum_cons,
    walkClassSum_uniqueTreePath_eq_sub_treePotential hTG hT ρ w₀ r u v]
  constructor
  · intro h0
    have hdiff :
        (treePotential hTG hT ρ w₀ r v - treePotential hTG hT ρ w₀ r u) -
          @ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 =
        -(@ite _ (apClassOfAdj G h = r) (Classical.propDecidable _) (ρ v - ρ u) 0 +
          (treePotential hTG hT ρ w₀ r u - treePotential hTG hT ρ w₀ r v)) := by abel
    exact sub_eq_zero.mp (by rw [hdiff, h0, neg_zero])
  · intro heq
    rw [← heq]
    abel

/-- For the angle-preserving class $r$ of edge $uv$, the zero-sum condition on $C_{uv}^T$
holds if and only if $z_r(v) - z_r(u) = \rho(v) - \rho(u)$. -/
theorem walkClassSum_fundamentalCycle_ownClass_iff [Finite V]
    {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (ρ : V → EuclideanSpace ℝ (Fin 2)) (w₀ : V) {u v : V} (h : G.Adj u v) :
    walkClassSum G ρ (apClassOfAdj G h) (fundamentalCycle hTG hT h) = 0 ↔
      treePotential hTG hT ρ w₀ (apClassOfAdj G h) v -
        treePotential hTG hT ρ w₀ (apClassOfAdj G h) u = ρ v - ρ u := by
  rw [walkClassSum_fundamentalCycle_eq_zero_iff_treePotential hTG hT ρ w₀ (apClassOfAdj G h) h]
  simp

private theorem walkClassSum_mapLe_eq_zero_of_no_tree_edge {G T : SimpleGraph V}
    (hTG : T ≤ G) (ρ : V → EuclideanSpace ℝ (Fin 2)) (r : APClass G)
    (hnone : ∀ ⦃a b : V⦄ (hab : T.Adj a b), apClassOfAdj G (hTG hab) ≠ r)
    {u v : V} (W : T.Walk u v) :
    walkClassSum G ρ r (W.mapLe hTG) = 0 := by
  induction W with
  | nil => simp
  | cons hab W ih =>
    simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons]
    rw [walkClassSum_cons_of_ne G ρ (hTG hab) (hnone hab)]
    exact ih

/-- **AP-class upper bound**: If $(G, \rho)$ is a finite
connected walk-independent framework, then the number of angle-preserving classes is at most
$|V_G| - 1$ (every angle-preserving class must occur in any spanning tree $T$, which has
$|V_G| - 1$ edges). -/
theorem card_APClass_le_card_vertex_sub_one [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected)
    {ρ : V → EuclideanSpace ℝ (Fin 2)} (hwi : IsWalkIndependent G ρ) :
    Nat.card (APClass G) + 1 ≤ Fintype.card V := by
  rw [isWalkIndependent_def, hasZeroAPWalkSum_def] at hwi
  rcases hG.exists_isTree_le with ⟨T, hTG, hT⟩
  let f : T.edgeSet → APClass G := fun e ↦ apClassOf G ⟨e.1, SimpleGraph.edgeSet_mono hTG e.2⟩
  have hsurj : Function.Surjective f := by
    intro r
    rcases apClassOf_surjective G r with ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadjG : G.Adj u v := G.mem_edgeSet.mp he
      have hcls_eq : apClassOfAdj G hadjG = apClassOf G ⟨s(u, v), he⟩ :=
        apClassOfAdj_def G hadjG
      by_cases hex : ∃ a b, ∃ hab : T.Adj a b,
          apClassOfAdj G (hTG hab) = apClassOfAdj G hadjG
      · rcases hex with ⟨a, b, hab, hcls⟩
        refine ⟨⟨s(a, b), T.mem_edgeSet.mpr hab⟩, ?_⟩
        change apClassOf G ⟨s(a, b), _⟩ = apClassOf G ⟨s(u, v), he⟩
        rw [← apClassOfAdj_def G (hTG hab), hcls, hcls_eq]
      · exfalso
        push Not at hex
        have hnone : ∀ ⦃a b : V⦄ (hab : T.Adj a b),
            apClassOfAdj G (hTG hab) ≠ apClassOfAdj G hadjG :=
          fun a b hab ↦ hex a b hab
        have htail :
            walkClassSum G ρ (apClassOfAdj G hadjG) ((uniqueTreePath hT v u).mapLe hTG) = 0 :=
          walkClassSum_mapLe_eq_zero_of_no_tree_edge hTG ρ (apClassOfAdj G hadjG) hnone _
        have hzero := hwi.2 (apClassOfAdj G hadjG) u (fundamentalCycle hTG hT hadjG)
        rw [fundamentalCycle, walkClassSum_cons_of_eq G ρ hadjG rfl, htail, add_zero] at hzero
        have hpl := hwi.1.isPlacement
        rw [isPlacement_def] at hpl
        exact hpl hadjG (sub_eq_zero.mp hzero).symm
  have hle : Nat.card (APClass G) ≤ Nat.card T.edgeSet :=
    Nat.card_le_card_of_surjective f hsurj
  have htree : T.edgeSet.ncard + 1 = Nat.card V := hT.ncard_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq] at htree
  omega

end TreePotential

end Papers.arxiv_2305_01570
