module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Kumar Gautam, Anjeneya Swami Kare, S.
   Durga Bhavani, "Approximation Algorithms for the Graph Burning on Cactus and Directed Trees",
   arXiv:2307.08505, https://arxiv.org/abs/2307.08505. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Digraph.Branching
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block

import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith

/-!
# Core Definitions and Base Burning Bounds for `arXiv:2307.08505`

Defines cactus graphs (`IsCactus`), directed graph reachability within a step bound
(`DigraphReachIn`), directed graph burning (`DigraphIsBurningSeq`, `digraphBurningNumber`),
multi-rooted directed trees / polytrees (`IsPolytree`), and single-rooted directed trees /
arborescences (`IsSingleRootedTree`), reusing
`PaperLib.Combinatorics.SimpleGraph.GraphBurning`,
`TauCeti.Combinatorics.SimpleGraph.Connectivity.Block`, and
`CslibFrontier.Foundations.Combinatorics.Digraph.Branching`.

Also proves the foundational pairwise-distance lower bounds on undirected burning
(Lemma `lemma:r2rm1`, `main.tex:328-331`, and Corollary `cor:r2rm1`, `main.tex:335-349`)
and the in-degree-zero lower bound on directed burning.

## Main definitions

* `Papers.arxiv_2307_08505.IsCactus`: undirected cactus graph (any two edge-distinct simple
  cycles share at most one vertex).
* `Papers.arxiv_2307_08505.DigraphReachIn`: directed walk reachability in at most `k` steps.
* `Papers.arxiv_2307_08505.DigraphIsBurningSeq`, `digraphBurningNumber`: directed graph burning
  sequences and directed burning number.
* `Papers.arxiv_2307_08505.IsPolytree`: finite orientation of a tree (multi-rooted directed tree).
* `Papers.arxiv_2307_08505.IsSingleRootedTree`: single-rooted directed tree (out-arborescence).

## Main results

* `Papers.arxiv_2307_08505.le_burningNumber_of_pairwise_dist` (Lemma `lemma:r2rm1`).
* `Papers.arxiv_2307_08505.succ_le_burningNumber_of_pairwise_dist` (Corollary `cor:r2rm1`).
* `Papers.arxiv_2307_08505.card_inDegZero_le_digraphBurningNumber`.
-/

public section

namespace Papers.arxiv_2307_08505

open SimpleGraph

/-! ### Undirected cactus graphs and pairwise-distance burning bounds -/

section Undirected

variable {V : Type*}

/-- An undirected simple graph is a *cactus graph* if any two simple cycles with distinct edge sets
share at most one vertex (`main.tex:180`). -/
def IsCactus (G : SimpleGraph V) : Prop :=
  ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
    c₁.IsCycle → c₂.IsCycle →
    ({e : Sym2 V | e ∈ c₁.edges} ≠ {e : Sym2 V | e ∈ c₂.edges}) →
    ({x : V | x ∈ c₁.support} ∩ {x : V | x ∈ c₂.support}).Subsingleton

theorem IsCactus.inter_support_subsingleton {G : SimpleGraph V} (hG : IsCactus G)
    {u₁ u₂ : V} (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂)
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hne : {e : Sym2 V | e ∈ c₁.edges} ≠ {e : Sym2 V | e ∈ c₂.edges}) :
    ({x : V | x ∈ c₁.support} ∩ {x : V | x ∈ c₂.support}).Subsingleton :=
  hG c₁ c₂ hc₁ hc₂ hne

theorem isCactus_iff {G : SimpleGraph V} :
    IsCactus G ↔ ∀ ⦃u₁ u₂ : V⦄ (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
      c₁.IsCycle → c₂.IsCycle →
      ({e : Sym2 V | e ∈ c₁.edges} ≠ {e : Sym2 V | e ∈ c₂.edges}) →
      ({x : V | x ∈ c₁.support} ∩ {x : V | x ∈ c₂.support}).Subsingleton :=
  Iff.rfl

/-- **Lemma `lemma:r2rm1` (`main.tex:328-331`, from Bonato et al. 2019)**:
For a positive integer `b`, if `G` contains a set `S` of `b` vertices at pairwise distance at
least `2 * b - 1` (in extended distance `G.edist`), then `G.burningNumber ≥ b`. -/
theorem le_burningNumber_of_pairwise_dist [Fintype V] {G : SimpleGraph V} {b : ℕ}
    (hb : 1 ≤ b) {S : Finset V} (hcard : S.card = b)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((2 * b - 1 : ℕ) : ℕ∞) ≤ G.edist u v) :
    b ≤ G.burningNumber := by
  classical
  have hne : Nonempty V := by
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hS.choose⟩
  by_contra hlt
  push Not at hlt
  have hle : G.burningNumber ≤ b - 1 := by omega
  obtain ⟨x, hx⟩ := (G.burningNumber_le_iff).mp hle
  rw [SimpleGraph.isBurningSeq_iff] at hx
  have hcov : ∀ u ∈ S, ∃ k : Fin (b - 1), G.edist (x k) u ≤ ((b - 1 - 1 - k.val : ℕ) : ℕ∞) :=
    fun u _ ↦ hx u
  choose f hf using hcov
  have hinj : Set.InjOn (fun u : S ↦ f u.1 u.2) Set.univ := by
    intro ⟨u, hu⟩ _ ⟨v, hv⟩ _ heq
    by_contra huv
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    have hdu : G.edist (x (f u hu)) u ≤ ((b - 1 - 1 - (f u hu).val : ℕ) : ℕ∞) := hf u hu
    have hdv : G.edist (x (f v hv)) v ≤ ((b - 1 - 1 - (f v hv).val : ℕ) : ℕ∞) := hf v hv
    dsimp only at heq
    rw [← heq] at hdv
    have htri : G.edist u v ≤ G.edist u (x (f u hu)) + G.edist (x (f u hu)) v :=
      G.edist_triangle
    rw [SimpleGraph.edist_comm] at hdu
    have hsum : G.edist u v ≤
        ((b - 1 - 1 - (f u hu).val : ℕ) : ℕ∞) + ((b - 1 - 1 - (f u hu).val : ℕ) : ℕ∞) :=
      le_trans htri (add_le_add hdu hdv)
    have hle2 : ((2 * b - 1 : ℕ) : ℕ∞) ≤
        (((b - 1 - 1 - (f u hu).val) + (b - 1 - 1 - (f u hu).val) : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]
      exact le_trans (hdist u hu v hv huv') hsum
    have hnat : 2 * b - 1 ≤ (b - 1 - 1 - (f u hu).val) + (b - 1 - 1 - (f u hu).val) :=
      Nat.cast_le.mp hle2
    omega
  have hcard_le : Fintype.card S ≤ Fintype.card (Fin (b - 1)) :=
    Fintype.card_le_of_injective (fun u : S ↦ f u.1 u.2)
      (fun a b h ↦ hinj (Set.mem_univ a) (Set.mem_univ b) h)
  simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
  omega

/-- Connected-graph specialization of Lemma `lemma:r2rm1` using `G.dist`. -/
theorem le_burningNumber_of_pairwise_dist_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {b : ℕ} (hb : 1 ≤ b) {S : Finset V} (hcard : S.card = b)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * b - 1 ≤ G.dist u v) :
    b ≤ G.burningNumber := by
  refine le_burningNumber_of_pairwise_dist hb hcard fun u hu v hv huv ↦ ?_
  have hne : G.edist u v ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr (hG.preconnected u v)
  rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le.mpr (hdist u hu v hv huv)

/-- **Corollary `cor:r2rm1` (`main.tex:335-349`)**:
For a positive integer `b`, if `G` contains `b + 1` vertices at pairwise distance at least
`2 * b - 1`, then `G.burningNumber ≥ b + 1`. -/
theorem succ_le_burningNumber_of_pairwise_dist [Fintype V] {G : SimpleGraph V} {b : ℕ}
    (hb : 1 ≤ b) {S : Finset V} (hcard : S.card = b + 1)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ((2 * b - 1 : ℕ) : ℕ∞) ≤ G.edist u v) :
    b + 1 ≤ G.burningNumber := by
  classical
  have hne : Nonempty V := by
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hS.choose⟩
  by_contra hlt
  push Not at hlt
  have hle : G.burningNumber ≤ b := by omega
  obtain ⟨x, hx⟩ := (G.burningNumber_le_iff).mp hle
  rw [SimpleGraph.isBurningSeq_iff] at hx
  have hcov : ∀ u ∈ S, ∃ k : Fin b, G.edist (x k) u ≤ ((b - 1 - k.val : ℕ) : ℕ∞) :=
    fun u _ ↦ hx u
  choose f hf using hcov
  have hinj : Function.Injective (fun u : S ↦ f u.1 u.2) := by
    intro ⟨u, hu⟩ ⟨v, hv⟩ heq
    by_contra huv
    have huv' : u ≠ v := fun h ↦ huv (Subtype.ext h)
    have hdu : G.edist (x (f u hu)) u ≤ ((b - 1 - (f u hu).val : ℕ) : ℕ∞) := hf u hu
    have hdv : G.edist (x (f v hv)) v ≤ ((b - 1 - (f v hv).val : ℕ) : ℕ∞) := hf v hv
    dsimp only at heq
    rw [← heq] at hdv
    have htri : G.edist u v ≤ G.edist u (x (f u hu)) + G.edist (x (f u hu)) v :=
      G.edist_triangle
    rw [SimpleGraph.edist_comm] at hdu
    have hsum : G.edist u v ≤
        ((b - 1 - (f u hu).val : ℕ) : ℕ∞) + ((b - 1 - (f u hu).val : ℕ) : ℕ∞) :=
      le_trans htri (add_le_add hdu hdv)
    have hle2 : ((2 * b - 1 : ℕ) : ℕ∞) ≤
        (((b - 1 - (f u hu).val) + (b - 1 - (f u hu).val) : ℕ) : ℕ∞) := by
      rw [Nat.cast_add]
      exact le_trans (hdist u hu v hv huv') hsum
    have hnat : 2 * b - 1 ≤ (b - 1 - (f u hu).val) + (b - 1 - (f u hu).val) :=
      Nat.cast_le.mp hle2
    omega
  have hcard_le : Fintype.card S ≤ Fintype.card (Fin b) :=
    Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
  omega

/-- Connected-graph specialization of Corollary `cor:r2rm1` using `G.dist`. -/
theorem succ_le_burningNumber_of_pairwise_dist_connected [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {b : ℕ} (hb : 1 ≤ b) {S : Finset V} (hcard : S.card = b + 1)
    (hdist : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → 2 * b - 1 ≤ G.dist u v) :
    b + 1 ≤ G.burningNumber := by
  refine succ_le_burningNumber_of_pairwise_dist hb hcard fun u hu v hv huv ↦ ?_
  have hne : G.edist u v ≠ ⊤ := G.edist_ne_top_iff_reachable.mpr (hG.preconnected u v)
  rw [← ENat.natCast_toNat hne]
  exact Nat.cast_le.mpr (hdist u hu v hv huv)

end Undirected

/-! ### Directed graph reachability, burning, polytrees, and single-rooted trees -/

section Directed

variable {V : Type*}

/-- `DigraphReachIn D k u v` holds when there is a directed walk in `D` from `u` to `v` of length
at most `k`. -/
inductive DigraphReachIn (D : Digraph V) : ℕ → V → V → Prop where
  | refl (k : ℕ) (u : V) : DigraphReachIn D k u u
  | step {k : ℕ} {u w v : V} : D.Adj u w → DigraphReachIn D k w v → DigraphReachIn D (k + 1) u v

theorem DigraphReachIn.mono {D : Digraph V} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {u v : V}
    (h : DigraphReachIn D k₁ u v) : DigraphReachIn D k₂ u v := by
  induction h generalizing k₂ with
  | refl _ u => exact .refl k₂ u
  | step hadj _ ih =>
    obtain ⟨k₂', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k₂ by omega)
    exact .step hadj (ih (by omega))

theorem DigraphReachIn.trans {D : Digraph V} {k₁ k₂ : ℕ} {u w v : V}
    (h₁ : DigraphReachIn D k₁ u w) (h₂ : DigraphReachIn D k₂ w v) :
    DigraphReachIn D (k₁ + k₂) u v := by
  induction h₁ with
  | refl k u => exact h₂.mono (Nat.le_add_left k₂ k)
  | step hadj _ ih =>
    rw [Nat.succ_add]
    exact .step hadj (ih h₂)

theorem DigraphReachIn.of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) :
    DigraphReachIn D 1 u v :=
  .step h (.refl 0 v)

theorem digraphReachIn_zero_iff {D : Digraph V} {u v : V} :
    DigraphReachIn D 0 u v ↔ u = v := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .refl 0 u

theorem digraphReachIn_succ_iff {D : Digraph V} {k : ℕ} {u v : V} :
    DigraphReachIn D (k + 1) u v ↔ u = v ∨ ∃ w, D.Adj u w ∧ DigraphReachIn D k w v := by
  constructor
  · intro h
    cases h with
    | refl => exact Or.inl rfl
    | step hadj hrest => exact Or.inr ⟨_, hadj, hrest⟩
  · rintro (rfl | ⟨w, hadj, hrest⟩)
    · exact .refl (k + 1) u
    · exact .step hadj hrest

theorem DigraphReachIn.to_reflTransGen {D : Digraph V} {k : ℕ} {u v : V}
    (h : DigraphReachIn D k u v) : Relation.ReflTransGen D.Adj u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | step hadj _ ih => exact Relation.ReflTransGen.head hadj ih

theorem exists_digraphReachIn_of_reflTransGen {D : Digraph V} {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) : ∃ k, DigraphReachIn D k u v := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .refl 0 v⟩
  | head hadj _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, .step hadj hk⟩

theorem DigraphReachIn.eq_of_forall_not_adj {D : Digraph V} {k : ℕ} {u v : V}
    (h : DigraphReachIn D k u v) (hin : ∀ w, ¬ D.Adj w v) : u = v := by
  induction h with
  | refl => rfl
  | step hadj hrest ih =>
    have hEq := ih hin
    subst hEq
    exact absurd hadj (hin _)

/-- Exact directed distance in `D` when `v` is reachable from `u` (0 when unreachable). -/
noncomputable def digraphDist (D : Digraph V) (u v : V) : ℕ :=
  sInf {k : ℕ | DigraphReachIn D k u v}

theorem digraphReachIn_digraphDist {D : Digraph V} {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) :
    DigraphReachIn D (digraphDist D u v) u v := by
  obtain ⟨k, hk⟩ := exists_digraphReachIn_of_reflTransGen h
  exact Nat.sInf_mem (s := {k : ℕ | DigraphReachIn D k u v}) ⟨k, hk⟩

theorem digraphDist_le_of_reachIn {D : Digraph V} {k : ℕ} {u v : V}
    (h : DigraphReachIn D k u v) : digraphDist D u v ≤ k :=
  Nat.sInf_le h

theorem digraphReachIn_iff_reachable_and_dist_le {D : Digraph V} {k : ℕ} {u v : V} :
    DigraphReachIn D k u v ↔ Relation.ReflTransGen D.Adj u v ∧ digraphDist D u v ≤ k := by
  constructor
  · intro h
    exact ⟨h.to_reflTransGen, digraphDist_le_of_reachIn h⟩
  · rintro ⟨hr, hle⟩
    exact (digraphReachIn_digraphDist hr).mono hle

theorem digraphDist_self (D : Digraph V) (u : V) : digraphDist D u u = 0 :=
  Nat.eq_zero_of_le_zero (digraphDist_le_of_reachIn (.refl 0 u))

theorem digraphDist_triangle {D : Digraph V} {u w v : V}
    (h₁ : Relation.ReflTransGen D.Adj u w) (h₂ : Relation.ReflTransGen D.Adj w v) :
    digraphDist D u v ≤ digraphDist D u w + digraphDist D w v :=
  digraphDist_le_of_reachIn
    ((digraphReachIn_digraphDist h₁).trans (digraphReachIn_digraphDist h₂))

/-- Directed closed out-ball of radius `k` around `x` in `D`. -/
noncomputable def digraphOutBallFinset [Fintype V] (D : Digraph V) (x : V) (k : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter fun y ↦ DigraphReachIn D k x y

@[simp]
theorem mem_digraphOutBallFinset [Fintype V] {D : Digraph V} {x y : V} {k : ℕ} :
    y ∈ digraphOutBallFinset D x k ↔ DigraphReachIn D k x y := by
  classical
  simp [digraphOutBallFinset]

/-- The set of vertices burned in `m` rounds by a directed fire sequence `x : Fin m → V`
(`main.tex:138`). -/
noncomputable def digraphBurnedFinset [Fintype V] (D : Digraph V) (m : ℕ) (x : Fin m → V) :
    Finset V := by
  classical
  exact Finset.univ.biUnion fun k : Fin m ↦ digraphOutBallFinset D (x k) (m - 1 - k.val)

theorem mem_digraphBurnedFinset [Fintype V] {D : Digraph V} {m : ℕ} {x : Fin m → V} {y : V} :
    y ∈ digraphBurnedFinset D m x ↔
      ∃ k : Fin m, DigraphReachIn D (m - 1 - k.val) (x k) y := by
  classical
  simp [digraphBurnedFinset]

/-- `x : Fin m → V` is a valid directed burning sequence of length `m` for `D` (`main.tex:138`). -/
def DigraphIsBurningSeq (D : Digraph V) (m : ℕ) (x : Fin m → V) : Prop :=
  ∀ y : V, ∃ k : Fin m, DigraphReachIn D (m - 1 - k.val) (x k) y

theorem digraphIsBurningSeq_iff {D : Digraph V} {m : ℕ} {x : Fin m → V} :
    DigraphIsBurningSeq D m x ↔
      ∀ y : V, ∃ k : Fin m, DigraphReachIn D (m - 1 - k.val) (x k) y :=
  Iff.rfl

theorem card_digraphBurnedFinset_le [Fintype V] {D : Digraph V} {m : ℕ} {x : Fin m → V} :
    (digraphBurnedFinset D m x).card ≤
      ∑ k : Fin m, (digraphOutBallFinset D (x k) (m - 1 - k.val)).card := by
  classical
  exact Finset.card_biUnion_le

theorem digraphIsBurningSeq_iff_burnedFinset [Fintype V] {D : Digraph V} {m : ℕ} {x : Fin m → V} :
    DigraphIsBurningSeq D m x ↔ digraphBurnedFinset D m x = Finset.univ := by
  rw [Finset.eq_univ_iff_forall]
  simp only [mem_digraphBurnedFinset, DigraphIsBurningSeq]

/-- The directed burning number `b(D)` of a digraph `D` (`main.tex:133, 138`). -/
noncomputable def digraphBurningNumber (D : Digraph V) : ℕ :=
  sInf {m : ℕ | ∃ x : Fin m → V, DigraphIsBurningSeq D m x}

theorem exists_digraphIsBurningSeq_card [Fintype V] (D : Digraph V) :
    ∃ x : Fin (Fintype.card V) → V, DigraphIsBurningSeq D (Fintype.card V) x := by
  let e := Fintype.equivFin V
  refine ⟨e.symm, fun y ↦ ⟨e y, ?_⟩⟩
  simpa using DigraphReachIn.refl (Fintype.card V - 1 - (e y).val) y

theorem digraphBurningNumber_le_of_isBurningSeq {D : Digraph V} {m : ℕ}
    {x : Fin m → V} (hx : DigraphIsBurningSeq D m x) :
    digraphBurningNumber D ≤ m :=
  Nat.sInf_le ⟨x, hx⟩

theorem exists_digraphIsBurningSeq_burningNumber [Finite V] (D : Digraph V) :
    ∃ x : Fin (digraphBurningNumber D) → V, DigraphIsBurningSeq D (digraphBurningNumber D) x := by
  have := Fintype.ofFinite V
  exact Nat.sInf_mem (s := {m : ℕ | ∃ x : Fin m → V, DigraphIsBurningSeq D m x})
    ⟨Fintype.card V, exists_digraphIsBurningSeq_card D⟩

theorem digraphBurningNumber_pos [Finite V] [Nonempty V] (D : Digraph V) :
    0 < digraphBurningNumber D := by
  obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D
  by_contra h
  have h0 : digraphBurningNumber D = 0 := by omega
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨k, -⟩ := hx v
  exact absurd k.isLt (by omega)

theorem digraphBurningNumber_le_card [Fintype V] (D : Digraph V) :
    digraphBurningNumber D ≤ Fintype.card V :=
  Nat.sInf_le (exists_digraphIsBurningSeq_card D)

theorem DigraphIsBurningSeq.exists_of_le [Nonempty V] {D : Digraph V}
    {m m' : ℕ} {x : Fin m → V} (hx : DigraphIsBurningSeq D m x) (hm : m ≤ m') :
    ∃ x' : Fin m' → V, DigraphIsBurningSeq D m' x' := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  refine ⟨fun k ↦ if h : k.val < m then x ⟨k.val, h⟩ else v₀, fun y ↦ ?_⟩
  obtain ⟨k, hk⟩ := hx y
  refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hm⟩, ?_⟩
  simp only [k.isLt, ↓reduceDIte]
  exact hk.mono (by omega)

theorem digraphBurningNumber_le_iff [Finite V] [Nonempty V] {D : Digraph V} {m : ℕ} :
    digraphBurningNumber D ≤ m ↔ ∃ x : Fin m → V, DigraphIsBurningSeq D m x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D
    exact hx.exists_of_le h
  · rintro ⟨x, hx⟩
    exact digraphBurningNumber_le_of_isBurningSeq hx

theorem lt_digraphBurningNumber_iff [Finite V] [Nonempty V] {D : Digraph V} {m : ℕ} :
    m < digraphBurningNumber D ↔ ∀ x : Fin m → V, ¬ DigraphIsBurningSeq D m x := by
  rw [← not_le, digraphBurningNumber_le_iff]
  push Not
  rfl

/-- Every in-degree-zero vertex of `D` must appear in any directed burning sequence of `D`, so the
number of in-degree-zero vertices lower-bounds `digraphBurningNumber D`. -/
theorem card_inDegZero_le_digraphBurningNumber [Fintype V] (D : Digraph V)
    [DecidablePred fun v : V ↦ ∀ u : V, ¬ D.Adj u v] :
    (Finset.univ.filter fun v : V ↦ ∀ u : V, ¬ D.Adj u v).card ≤ digraphBurningNumber D := by
  classical
  obtain ⟨x, hx⟩ := exists_digraphIsBurningSeq_burningNumber D
  set R := Finset.univ.filter fun v : V ↦ ∀ u : V, ¬ D.Adj u v
  have hsub : R ⊆ Finset.univ.image x := by
    intro v hv
    have hno : ∀ u : V, ¬ D.Adj u v := (Finset.mem_filter.mp hv).2
    obtain ⟨k, hk⟩ := hx v
    have heq : x k = v := hk.eq_of_forall_not_adj hno
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq⟩
  calc
    R.card ≤ (Finset.univ.image x).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin (digraphBurningNumber D))).card := Finset.card_image_le
    _ = digraphBurningNumber D := by simp

/-- A *multi-rooted directed tree* (*polytree*) is an orientation of a finite tree: a loopless,
asymmetric digraph whose underlying undirected graph `SimpleGraph.fromRel D.Adj` is a tree
(`main.tex:426`). -/
structure IsPolytree (D : Digraph V) : Prop where
  loopless : ∀ v : V, ¬ D.Adj v v
  asymm : ∀ ⦃u v : V⦄, D.Adj u v → ¬ D.Adj v u
  underlying_isTree : (SimpleGraph.fromRel D.Adj).IsTree

/-- A *single-rooted directed tree* (*arborescence*) is an out-arborescence rooted at some vertex
`r` (`main.tex:426, 578`), reusing `Digraph.IsOutArborescence` from `CslibFrontier`. -/
def IsSingleRootedTree (D : Digraph V) : Prop :=
  ∃ r : V, D.IsOutArborescence r

theorem isSingleRootedTree_iff {D : Digraph V} :
    IsSingleRootedTree D ↔ ∃ r : V, D.IsOutArborescence r :=
  Iff.rfl

/-- Every single-rooted directed tree (out-arborescence) is a polytree. -/
theorem IsSingleRootedTree.isPolytree {D : Digraph V} (hD : IsSingleRootedTree D) :
    IsPolytree D := by
  obtain ⟨r, hr⟩ := hD
  have hB : D.IsBranching := Digraph.IsBranching.of_isOutArborescence hr
  have hne : Nonempty V := ⟨r⟩
  refine ⟨hB.loopless, fun _ _ h ↦ hB.no_two_cycle h, ⟨⟨fun u v ↦ ?_⟩, hB.toSimpleGraph_isAcyclic⟩⟩
  have hru : (SimpleGraph.fromRel D.Adj).Reachable r u := by
    have h1 := (Digraph.isOutArborescence_iff.mp hr).2.2 u
    induction h1 with
    | refl => exact SimpleGraph.Reachable.refl r
    | tail _ hab ih =>
      exact ih.trans (SimpleGraph.Adj.reachable
        ⟨fun h ↦ hB.loopless _ (h ▸ hab), Or.inl hab⟩)
  have hrv : (SimpleGraph.fromRel D.Adj).Reachable r v := by
    have h1 := (Digraph.isOutArborescence_iff.mp hr).2.2 v
    induction h1 with
    | refl => exact SimpleGraph.Reachable.refl r
    | tail _ hab ih =>
      exact ih.trans (SimpleGraph.Adj.reachable
        ⟨fun h ↦ hB.loopless _ (h ▸ hab), Or.inl hab⟩)
  exact hru.symm.trans hrv

/-- Every polytree is nonempty (its underlying tree is connected). -/
theorem IsPolytree.nonempty {D : Digraph V} (hD : IsPolytree D) : Nonempty V :=
  hD.underlying_isTree.1.nonempty

end Directed

end Papers.arxiv_2307_08505
