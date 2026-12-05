module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Farrokhi Derakhshandeh Ghouchan,
   Ali Akbar Yazdan Pour, "Gr\"obner basis and Krull dimension of Lov\'asz-Saks-Sherijver ideal
   associated to a tree", arXiv:2305.18587, https://arxiv.org/abs/2305.18587. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18587.Defs
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Star

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Iterative Pendant-Path Decomposition and Forest Dimension Formula

This module develops the forest component-counting function `dFunc T U = |U| + c(T[U])`, the
repaired iterative pendant-path decomposition `(pendantDecompPaths T, pendantDecompVerts T,
pendantAttachVerts T)` (correcting the unconditional deletion of single-pendant attachment vertices
in Proposition 3.4 of the paper), the dimension maximization identity
`Finset.univ.sup (dFunc T) = |P(T)| + |P*(T)|`, the combinatorial Remark 3 witness, computations
for paths `P_n`, stars `S_n`, and Figure 1 trees, and the 8-vertex counterexample to the literal
peeling algorithm. All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_18587

/-! ### 1. Forest Component-Counting Function `d(U) = |U| + c(T[U])` -/

section ForestCounting

/-- Forest component-counting function `d(U) = |U| + c(T[U])` (`main.tex:687, 783`). -/
noncomputable def dFunc {V : Type*} (T : SimpleGraph V) (U : Finset V) : ℕ :=
  U.card + Nat.card (T.induce (U : Set V)).ConnectedComponent

/-- Definitional equation for `dFunc`. -/
theorem dFunc_def {V : Type*} (T : SimpleGraph V) (U : Finset V) :
    dFunc T U = U.card + Nat.card (T.induce (U : Set V)).ConnectedComponent := by rfl

/-- On the empty set, `dFunc` vanishes. -/
@[simp]
theorem dFunc_empty {V : Type*} (T : SimpleGraph V) : dFunc T ∅ = 0 := by
  rw [dFunc_def, Finset.card_empty, zero_add]
  have : IsEmpty (T.induce ((∅ : Finset V) : Set V)).ConnectedComponent :=
    ⟨fun c ↦ by obtain ⟨v, _⟩ := c.exists_rep; exact Finset.notMem_empty v.1 v.2⟩
  exact @Nat.card_of_isEmpty _ this

private lemma nat_card_finset_coe {V : Type*} (U : Finset V) :
    Nat.card (U : Set V) = U.card := by
  rw [Nat.card_eq_fintype_card]; simp

/-- In any acyclic graph `T`, `dFunc T U + |E(T[U])| = 2 * |U|`. -/
theorem dFunc_add_card_edgeFinset {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (U : Finset V) :
    dFunc T U + (T.induce (U : Set V)).edgeFinset.card = 2 * U.card := by
  classical
  have hnc := (hT.induce (U : Set V)).ncard_edgeSet_add_card_connectedComponent
  have hcardE : (T.induce (U : Set V)).edgeSet.ncard =
      (T.induce (U : Set V)).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [nat_card_finset_coe U, hcardE] at hnc; rw [dFunc_def]; omega

/-- Every induced subgraph `T[U]` of an acyclic graph has at most `|U|` edges. -/
theorem card_edgeFinset_induce_le_card {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (U : Finset V) :
    (T.induce (U : Set V)).edgeFinset.card ≤ U.card := by
  have h := dFunc_add_card_edgeFinset hT U; rw [dFunc_def] at h; omega

/-- For any acyclic graph `T`, `dFunc T U = 2 * |U| - |E(T[U])|`. -/
theorem dFunc_eq_two_mul_card_sub_card_edges {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    (hT : T.IsAcyclic) (U : Finset V) :
    dFunc T U = 2 * U.card - (T.induce (U : Set V)).edgeFinset.card := by
  have h := dFunc_add_card_edgeFinset hT U; omega

/-- For any acyclic graph `T`, `dFunc T U ≤ 2 * |U|`. -/
theorem dFunc_le_two_mul_card {V : Type*} {T : SimpleGraph V} (hT : T.IsAcyclic)
    (U : Finset V) : dFunc T U ≤ 2 * U.card := by
  classical
  have h := dFunc_add_card_edgeFinset hT U; omega

end ForestCounting

/-! ### 2. Induced Degrees, Edge Counting, and Maximal Pendant Paths -/

section PendantPathStructure

private lemma induce_degree_eq_card_filter {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    {H : Finset V} {v : V} (hv : v ∈ H) :
    (T.induce (H : Set V)).degree ⟨v, hv⟩ = (H.filter (T.Adj v)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_filter.mpr
      ⟨w.2, SimpleGraph.induce_adj.mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, (Finset.mem_filter.mp hw).1⟩,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr (Finset.mem_filter.mp hw).2, rfl⟩)

private lemma induce_degree_split {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {C H : Finset V} (hCH : C ⊆ H)
    {v : V} (hv : v ∈ C) :
    (T.induce (H : Set V)).degree ⟨v, hCH hv⟩ =
      (T.induce (C : Set V)).degree ⟨v, hv⟩ + ((H \ C).filter (T.Adj v)).card := by
  rw [induce_degree_eq_card_filter (hCH hv), induce_degree_eq_card_filter hv]
  have hpart : H.filter (T.Adj v) = C.filter (T.Adj v) ∪ (H \ C).filter (T.Adj v) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
    exact ⟨fun ⟨hxH, hadj⟩ ↦ if hxC : x ∈ C then Or.inl ⟨hxC, hadj⟩ else Or.inr ⟨⟨hxH, hxC⟩, hadj⟩,
      fun h ↦ h.elim (fun ⟨hxC, hadj⟩ ↦ ⟨hCH hxC, hadj⟩) fun ⟨⟨hxH, _⟩, hadj⟩ ↦ ⟨hxH, hadj⟩⟩
  have hdisj : Disjoint (C.filter (T.Adj v)) ((H \ C).filter (T.Adj v)) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
  rw [hpart, Finset.card_union_of_disjoint hdisj]

private lemma filterProd_card_eq_sum {V : Type*} (A B : Finset V) (R : V → V → Prop)
    [DecidableRel R] :
    ((A ×ˢ B).filter (fun p ↦ R p.1 p.2)).card = ∑ a ∈ A, (B.filter (R a)).card := by
  simp only [Finset.card_filter, Finset.sum_product]

private lemma crossEdges_card_comm {V : Type*} {T : SimpleGraph V} [DecidableRel T.Adj]
    (A B : Finset V) :
    ((A ×ˢ B).filter (fun p ↦ T.Adj p.1 p.2)).card =
      ((B ×ˢ A).filter (fun p ↦ T.Adj p.1 p.2)).card := by
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
    (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      exact ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq.1.2, hq.1.1⟩, hq.2.symm⟩, rfl⟩)

private lemma twice_card_edgeFinset_induce {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj]
    (S : Finset V) :
    2 * (T.induce (S : Set V)).edgeFinset.card = ∑ v ∈ S, (S.filter (T.Adj v)).card := by
  classical
  rw [← (T.induce (S : Set V)).sum_degrees_eq_twice_card_edges,
    ← Finset.sum_coe_sort S (fun v ↦ (S.filter (T.Adj v)).card)]
  exact Finset.sum_congr rfl fun v _ ↦ induce_degree_eq_card_filter v.2

private lemma card_edgeFinset_induce_union {V : Type*} [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {X Y : Finset V} (hXY : Disjoint X Y) :
    (T.induce ((X ∪ Y : Finset V) : Set V)).edgeFinset.card =
      (T.induce (X : Set V)).edgeFinset.card +
        ((X ×ˢ Y).filter (fun p ↦ T.Adj p.1 p.2)).card +
        (T.induce (Y : Set V)).edgeFinset.card := by
  have hsum (v : V) : ((X ∪ Y).filter (T.Adj v)).card =
      (X.filter (T.Adj v)).card + (Y.filter (T.Adj v)).card := by
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hXY.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have h2U := twice_card_edgeFinset_induce T (X ∪ Y)
  have h2X := twice_card_edgeFinset_induce T X; have h2Y := twice_card_edgeFinset_induce T Y
  rw [Finset.sum_union hXY] at h2U
  simp_rw [hsum, Finset.sum_add_distrib] at h2U
  rw [← filterProd_card_eq_sum X Y T.Adj, ← filterProd_card_eq_sum Y X T.Adj,
    crossEdges_card_comm Y X] at h2U
  omega

/-- A subset `C ⊆ H` is a *maximal pendant path* in `T[H]` (`main.tex:691`) if it is nonempty,
connected in `T`, every vertex of `C` has degree `≤ 2` in `T[H]`, at least one vertex of `C` has
degree `≤ 1` in `T[H]`, and any neighbor of `C` in `H \ C` has degree `≥ 3` in `T[H]`. -/
def IsPendantPath {V : Type*} [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (H C : Finset V) : Prop :=
  C.Nonempty ∧ ∃ hCH : C ⊆ H, (T.induce (C : Set V)).Connected ∧
    (∀ v : C, (T.induce (H : Set V)).degree ⟨v.1, hCH v.2⟩ ≤ 2) ∧
    (∃ v : C, (T.induce (H : Set V)).degree ⟨v.1, hCH v.2⟩ ≤ 1) ∧
    (∀ c ∈ C, ∀ w, ∀ hw : w ∈ H \ C,
      T.Adj c w → 3 ≤ (T.induce (H : Set V)).degree ⟨w, (Finset.mem_sdiff.mp hw).1⟩)

/-- Definitional equation for `IsPendantPath`. -/
theorem isPendantPath_def {V : Type*} [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (H C : Finset V) :
    IsPendantPath T H C ↔
      C.Nonempty ∧ ∃ hCH : C ⊆ H, (T.induce (C : Set V)).Connected ∧
        (∀ v : C, (T.induce (H : Set V)).degree ⟨v.1, hCH v.2⟩ ≤ 2) ∧
        (∃ v : C, (T.induce (H : Set V)).degree ⟨v.1, hCH v.2⟩ ≤ 1) ∧
        (∀ c ∈ C, ∀ w, ∀ hw : w ∈ H \ C,
          T.Adj c w → 3 ≤ (T.induce (H : Set V)).degree ⟨w, (Finset.mem_sdiff.mp hw).1⟩) :=
  Iff.rfl

theorem IsPendantPath.nonempty {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) : C.Nonempty := h.1

theorem IsPendantPath.subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) : C ⊆ H := h.2.1

theorem IsPendantPath.connected {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) :
    (T.induce (C : Set V)).Connected := h.2.2.1

theorem IsPendantPath.degree_le_two {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) {v : V} (hv : v ∈ C) :
    (T.induce (H : Set V)).degree ⟨v, h.subset hv⟩ ≤ 2 :=
  h.2.2.2.1 ⟨v, hv⟩

theorem IsPendantPath.exists_degree_le_one {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) :
    ∃ v, ∃ hv : v ∈ C, (T.induce (H : Set V)).degree ⟨v, h.subset hv⟩ ≤ 1 := by
  obtain ⟨⟨v, hv⟩, hdeg⟩ := h.2.2.2.2.1; exact ⟨v, hv, hdeg⟩

theorem IsPendantPath.three_le_degree_of_adj {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} (h : IsPendantPath T H C) {c w : V}
    (hc : c ∈ C) (hw : w ∈ H \ C) (hadj : T.Adj c w) :
    3 ≤ (T.induce (H : Set V)).degree ⟨w, (Finset.mem_sdiff.mp hw).1⟩ :=
  h.2.2.2.2.2 c hc w hw hadj

private lemma exists_adj_across_of_connected {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} {C₁ C₂ : Finset V}
    (hconn : (T.induce (C₂ : Set V)).Connected) {x y : V}
    (hx₁ : x ∈ C₁) (hx₂ : x ∈ C₂) (hy₁ : y ∉ C₁) (hy₂ : y ∈ C₂) :
    ∃ c ∈ C₁ ∩ C₂, ∃ w ∈ C₂ \ C₁, T.Adj c w := by
  obtain ⟨p⟩ := hconn ⟨x, hx₂⟩ ⟨y, hy₂⟩
  suffices ∀ {a b : (C₂ : Set V)} (q : (T.induce (C₂ : Set V)).Walk a b),
      a.1 ∈ C₁ → b.1 ∉ C₁ → ∃ c ∈ C₁ ∩ C₂, ∃ w ∈ C₂ \ C₁, T.Adj c w from this p hx₁ hy₁
  intro a b q ha hb
  induction q with
  | nil => exact absurd ha hb
  | @cons u v _ huv _ ih =>
    by_cases hv : v.1 ∈ C₁
    · exact ih hv hb
    · exact ⟨u.1, Finset.mem_inter.mpr ⟨ha, u.2⟩, v.1, Finset.mem_sdiff.mpr ⟨v.2, hv⟩, huv⟩

/-- Distinct maximal pendant paths in `T[H]` are disjoint. -/
theorem IsPendantPath.disjoint_of_ne {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C₁ C₂ : Finset V} (h₁ : IsPendantPath T H C₁)
    (h₂ : IsPendantPath T H C₂) (hne : C₁ ≠ C₂) : Disjoint C₁ C₂ := by
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  have step (A B : Finset V) (hA : IsPendantPath T H A) (hB : IsPendantPath T H B)
      (hxA : x ∈ A) (hxB : x ∈ B) : B ⊆ A := fun y hyB ↦ by
    by_contra hyA
    obtain ⟨c, hc, w, hw, hadj⟩ := exists_adj_across_of_connected hB.connected hxA hxB hyA hyB
    have h3 := hA.three_le_degree_of_adj (Finset.mem_inter.mp hc).1
      (Finset.mem_sdiff.mpr ⟨hB.subset (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩)
      hadj
    have h2 := hB.degree_le_two (Finset.mem_sdiff.mp hw).1; omega
  exact hne (Finset.Subset.antisymm (step C₂ C₁ h₂ h₁ hx₂ hx₁) (step C₁ C₂ h₁ h₂ hx₁ hx₂))

/-- Any maximal pendant path `C` in an acyclic induced subgraph `T[H]` has at most one edge
leaving `C` to `H \ C`. -/
theorem IsPendantPath.card_crossEdges_le_one {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H C : Finset V}
    (hC : IsPendantPath T H C) :
    ((C ×ˢ (H \ C)).filter (fun p ↦ T.Adj p.1 p.2)).card ≤ 1 := by
  rw [filterProd_card_eq_sum]
  rcases Nat.lt_trichotomy C.card 1 with h0 | h1 | hge2
  · exact absurd (Finset.card_eq_zero.mp (by omega)) (Finset.nonempty_iff_ne_empty.mp hC.nonempty)
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
    rw [Finset.sum_singleton]; obtain ⟨v₀, hv₀, hle1⟩ := hC.exists_degree_le_one
    obtain rfl : v₀ = v := Finset.mem_singleton.mp hv₀
    have hsp := induce_degree_split T hC.subset (Finset.mem_singleton_self v₀); omega
  · have hTree : (T.induce (C : Set V)).IsTree := ⟨hC.connected, hT.induce (C : Set V)⟩
    have hcardE : (T.induce (C : Set V)).edgeFinset.card + 1 = C.card := by
      simpa [Fintype.card_coe] using hTree.card_edgeFinset
    have hhand := (T.induce (C : Set V)).sum_degrees_eq_twice_card_edges
    obtain ⟨v₀, hv₀, hv₀_le⟩ := hC.exists_degree_le_one
    let v₀' : (C : Set V) := ⟨v₀, hv₀⟩
    have hsplit := (Finset.add_sum_erase Finset.univ
      (fun v : (C : Set V) ↦ (T.induce (H : Set V)).degree ⟨v.1, hC.subset v.2⟩)
      (Finset.mem_univ v₀')).symm
    have hrest : ∑ v ∈ Finset.univ.erase v₀',
        (T.induce (H : Set V)).degree ⟨v.1, hC.subset v.2⟩ ≤ 2 * (C.card - 1) := by
      calc ∑ v ∈ Finset.univ.erase v₀', (T.induce (H : Set V)).degree ⟨v.1, hC.subset v.2⟩
          ≤ ∑ _v ∈ Finset.univ.erase v₀', 2 := Finset.sum_le_sum fun v _ ↦ hC.degree_le_two v.2
        _ = 2 * (C.card - 1) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ v₀'),
            Finset.card_univ]; simp [mul_comm]
    have hsum_split : ∑ v : (C : Set V), (T.induce (H : Set V)).degree ⟨v.1, hC.subset v.2⟩ =
        ∑ v : (C : Set V), (T.induce (C : Set V)).degree v +
        ∑ c ∈ C, ((H \ C).filter (T.Adj c)).card := by
      rw [Finset.sum_congr rfl fun v _ ↦ induce_degree_split T hC.subset v.2,
        Finset.sum_add_distrib]
      congr 1; exact Finset.sum_coe_sort C (fun c ↦ ((H \ C).filter (T.Adj c)).card)
    have hdeg_v₀ : (T.induce (H : Set V)).degree ⟨v₀'.1, hC.subset v₀'.2⟩ ≤ 1 := hv₀_le
    omega

/-- Any maximal pendant path in an acyclic graph `T[H]` has at most one incident edge to
`H \ C`. -/
theorem IsPendantPath.unique_exit_edge {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H C : Finset V}
    (hC : IsPendantPath T H C) {c₁ c₂ w₁ w₂ : V} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hw₁ : w₁ ∈ H \ C) (hw₂ : w₂ ∈ H \ C) (hadj₁ : T.Adj c₁ w₁) (hadj₂ : T.Adj c₂ w₂) :
    c₁ = c₂ ∧ w₁ = w₂ :=
  Prod.ext_iff.mp (Finset.card_le_one.mp (hC.card_crossEdges_le_one hT)
    (c₁, w₁) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₁, hw₁⟩, hadj₁⟩)
    (c₂, w₂) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hc₂, hw₂⟩, hadj₂⟩))

/-- If a vertex `c` of a maximal pendant path `C` in `T[H]` is adjacent to a vertex `w ∈ H \ C`,
then `c` has degree at most `1` in `T[C]`. -/
theorem IsPendantPath.degree_induce_le_one_of_adj_sdiff {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {H C : Finset V} (hC : IsPendantPath T H C)
    {c w : V} (hc : c ∈ C) (hw : w ∈ H \ C) (hadj : T.Adj c w) :
    (T.induce (C : Set V)).degree ⟨c, hc⟩ ≤ 1 := by
  have hsp := induce_degree_split T hC.subset hc; have hle := hC.degree_le_two hc
  have hpos : 1 ≤ ((H \ C).filter (T.Adj c)).card :=
    Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
  omega

/-- The finite set of all maximal pendant paths in `T[H]`. -/
noncomputable def pendantPathsFinset {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset (Finset V) :=
  @Finset.filter (Finset V) (IsPendantPath T H) (Classical.decPred _) H.powerset

/-- Definitional equation for `pendantPathsFinset`. -/
theorem pendantPathsFinset_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    pendantPathsFinset T H = @Finset.filter (Finset V) (IsPendantPath T H)
      (Classical.decPred _) H.powerset := by rfl

@[simp]
theorem mem_pendantPathsFinset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} :
    C ∈ pendantPathsFinset T H ↔ IsPendantPath T H C := by
  classical
  rw [pendantPathsFinset_def]
  convert (Finset.mem_filter (p := IsPendantPath T H) (s := H.powerset) (a := C)).trans _
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_powerset.mpr h.subset, h⟩⟩

/-- Every maximal pendant path either has no external neighbors in `H` (i.e. is an isolated
path component of `T[H]`) or has a unique attachment vertex `q ∈ H \ C` of degree `≥ 3`. -/
theorem IsPendantPath.isolated_or_existsUnique_attach {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H C : Finset V}
    (hC : IsPendantPath T H C) :
    (∀ c ∈ C, ∀ w ∈ H \ C, ¬T.Adj c w) ∨
      ∃ q, ∃ hq : q ∈ H \ C,
        3 ≤ (T.induce (H : Set V)).degree ⟨q, (Finset.mem_sdiff.mp hq).1⟩ ∧
        ∃! c, c ∈ C ∧ T.Adj c q := by
  by_cases hnone : ∀ c ∈ C, ∀ w ∈ H \ C, ¬T.Adj c w
  · exact Or.inl hnone
  · push Not at hnone; obtain ⟨c₀, hc₀, q, hq, hadj₀⟩ := hnone
    exact Or.inr ⟨q, hq, hC.three_le_degree_of_adj hc₀ hq hadj₀, c₀, ⟨hc₀, hadj₀⟩,
      fun c ⟨hc, hadj⟩ ↦ (hC.unique_exit_edge hT hc hc₀ hq hq hadj hadj₀).1⟩

end PendantPathStructure

/-! ### 3. Repaired Iterative Pendant-Path Decomposition -/

section RepairedDecomposition

/-- The attachment set `Q_i` at one repaired peeling step on `H`: vertices `q ∈ H` not in any
maximal pendant path of `T[H]` that are adjacent to at least `2` vertices in maximal pendant
paths of `T[H]`. -/
noncomputable def repairedAttachStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  let pall := (pendantPathsFinset T H).biUnion id
  H.filter fun q ↦ q ∉ pall ∧ 2 ≤ (pall.filter (T.Adj q)).card

theorem repairedAttachStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    repairedAttachStep T H = H.filter fun q ↦
      q ∉ (pendantPathsFinset T H).biUnion id ∧
      2 ≤ (((pendantPathsFinset T H).biUnion id).filter (T.Adj q)).card := by rfl

@[simp]
theorem mem_repairedAttachStep {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} {q : V} :
    q ∈ repairedAttachStep T H ↔
      q ∈ H ∧ q ∉ (pendantPathsFinset T H).biUnion id ∧
      2 ≤ (((pendantPathsFinset T H).biUnion id).filter (T.Adj q)).card := by
  rw [repairedAttachStep_def, Finset.mem_filter]

/-- Characterization of `repairedAttachStep T H` as vertices in `H` adjacent to at least two
maximal pendant paths of `T[H]`. -/
theorem mem_repairedAttachStep_iff_two_paths {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H : Finset V} {q : V} :
    q ∈ repairedAttachStep T H ↔
      q ∈ H ∧ 2 ≤ ((pendantPathsFinset T H).filter fun C ↦ ∃ c ∈ C, T.Adj q c).card := by
  classical
  rw [mem_repairedAttachStep]
  constructor
  · rintro ⟨hqH, hqn, h2⟩; refine ⟨hqH, ?_⟩
    obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_filter, Finset.mem_biUnion] at hc₁ hc₂
    obtain ⟨⟨C₁, hC₁, hc₁C⟩, hadj₁⟩ := hc₁; obtain ⟨⟨C₂, hC₂, hc₂C⟩, hadj₂⟩ := hc₂
    have hCne : C₁ ≠ C₂ := fun heq ↦ by
      subst heq
      have hq_sdiff : q ∈ H \ C₁ :=
        Finset.mem_sdiff.mpr ⟨hqH, fun hqC ↦ hqn (Finset.mem_biUnion.mpr ⟨C₁, hC₁, hqC⟩)⟩
      exact hne ((mem_pendantPathsFinset.mp hC₁).unique_exit_edge
        hT hc₁C hc₂C hq_sdiff hq_sdiff hadj₁.symm hadj₂.symm).1
    exact Finset.one_lt_card.mpr ⟨C₁, Finset.mem_filter.mpr ⟨hC₁, c₁, hc₁C, hadj₁⟩,
      C₂, Finset.mem_filter.mpr ⟨hC₂, c₂, hc₂C, hadj₂⟩, hCne⟩
  · rintro ⟨hqH, h2⟩
    obtain ⟨C₁, hC₁, C₂, hC₂, hCne⟩ := Finset.one_lt_card.mp h2
    rw [Finset.mem_filter] at hC₁ hC₂
    obtain ⟨hC₁m, c₁, hc₁C, hadj₁⟩ := hC₁; obtain ⟨hC₂m, c₂, hc₂C, hadj₂⟩ := hC₂
    have hP₁ := mem_pendantPathsFinset.mp hC₁m; have hP₂ := mem_pendantPathsFinset.mp hC₂m
    have hdisj := hP₁.disjoint_of_ne hP₂ hCne
    have hqn : q ∉ (pendantPathsFinset T H).biUnion id := fun hq ↦ by
      obtain ⟨C₃, hC₃m, hqC₃⟩ := Finset.mem_biUnion.mp hq
      have hP₃ := mem_pendantPathsFinset.mp hC₃m
      have h3le : 3 ≤ (T.induce (H : Set V)).degree ⟨q, hqH⟩ := by
        by_cases h13 : C₁ = C₃
        · subst h13; exact hP₂.three_le_degree_of_adj hc₂C
            (Finset.mem_sdiff.mpr ⟨hqH, Finset.disjoint_left.mp hdisj hqC₃⟩) hadj₂.symm
        · exact hP₁.three_le_degree_of_adj hc₁C
            (Finset.mem_sdiff.mpr ⟨hqH, fun hqC₁ ↦
              Finset.disjoint_left.mp (hP₁.disjoint_of_ne hP₃ h13) hqC₁ hqC₃⟩) hadj₁.symm
      have h2le := hP₃.degree_le_two hqC₃; omega
    have hne : c₁ ≠ c₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hc₁C (heq ▸ hc₂C)
    exact ⟨hqH, hqn, Finset.one_lt_card.mpr
      ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C₁, hC₁m, hc₁C⟩, hadj₁⟩,
       c₂, Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨C₂, hC₂m, hc₂C⟩, hadj₂⟩, hne⟩⟩

/-- Committed maximal pendant paths `P_i*` at one repaired peeling step on `H`. -/
noncomputable def repairedPendantPathsStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset (Finset V) :=
  (pendantPathsFinset T H).filter fun C ↦
    ∀ c ∈ C, ∀ q ∈ H \ C, T.Adj c q → q ∈ repairedAttachStep T H

theorem repairedPendantPathsStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    repairedPendantPathsStep T H = (pendantPathsFinset T H).filter fun C ↦
      ∀ c ∈ C, ∀ q ∈ H \ C, T.Adj c q → q ∈ repairedAttachStep T H := by rfl

@[simp]
theorem mem_repairedPendantPathsStep {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H C : Finset V} :
    C ∈ repairedPendantPathsStep T H ↔
      IsPendantPath T H C ∧ ∀ c ∈ C, ∀ q ∈ H \ C, T.Adj c q → q ∈ repairedAttachStep T H := by
  rw [repairedPendantPathsStep_def, Finset.mem_filter, mem_pendantPathsFinset]

/-- Vertices belonging to committed maximal pendant paths at one repaired peeling step. -/
noncomputable def repairedPendantVertsStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  (repairedPendantPathsStep T H).biUnion id

theorem repairedPendantVertsStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    repairedPendantVertsStep T H = (repairedPendantPathsStep T H).biUnion id := by rfl

/-- Remaining vertices after one repaired peeling step on `H`. -/
noncomputable def repairedRemainStep {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) : Finset V :=
  H \ (repairedPendantVertsStep T H ∪ repairedAttachStep T H)

theorem repairedRemainStep_def {V : Type*} [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (H : Finset V) :
    repairedRemainStep T H = H \ (repairedPendantVertsStep T H ∪ repairedAttachStep T H) := by rfl

theorem repairedPendantVertsStep_subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} : repairedPendantVertsStep T H ⊆ H := by
  intro v hv; rw [repairedPendantVertsStep_def, Finset.mem_biUnion] at hv
  obtain ⟨C, hC, hvC⟩ := hv; exact (mem_repairedPendantPathsStep.mp hC).1.subset hvC

theorem repairedAttachStep_subset {V : Type*} [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] {H : Finset V} : repairedAttachStep T H ⊆ H :=
  fun _ hq ↦ (mem_repairedAttachStep.mp hq).1

theorem disjoint_repairedPendantVertsStep_repairedAttachStep {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {H : Finset V} :
    Disjoint (repairedPendantVertsStep T H) (repairedAttachStep T H) := by
  rw [Finset.disjoint_left]; intro v hvP hvQ
  rw [repairedPendantVertsStep_def, Finset.mem_biUnion] at hvP; obtain ⟨C, hC, hvC⟩ := hvP
  exact (mem_repairedAttachStep.mp hvQ).2.1 (Finset.mem_biUnion.mpr
    ⟨C, mem_pendantPathsFinset.mpr (mem_repairedPendantPathsStep.mp hC).1, hvC⟩)

/-- Every maximal pendant path adjacent to `q ∈ repairedAttachStep T H` is committed at the same
step. -/
theorem mem_repairedPendantPathsStep_of_adj_repairedAttachStep {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H C : Finset V}
    (hC : IsPendantPath T H C) {c q : V} (hc : c ∈ C) (hq : q ∈ repairedAttachStep T H)
    (hadj : T.Adj c q) : C ∈ repairedPendantPathsStep T H := by
  refine mem_repairedPendantPathsStep.mpr ⟨hC, fun c' hc' w hw hadj' ↦ ?_⟩
  have hqH : q ∈ H \ C := Finset.mem_sdiff.mpr ⟨(mem_repairedAttachStep.mp hq).1, fun hqC ↦
    (mem_repairedAttachStep.mp hq).2.1
      (Finset.mem_biUnion.mpr ⟨C, mem_pendantPathsFinset.mpr hC, hqC⟩)⟩
  obtain ⟨_, rfl⟩ := hC.unique_exit_edge hT hc' hc hw hqH hadj' hadj; exact hq

private lemma component_branch_dist_gt {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    {r q u : V} (hqu : G.Adj q u) (hdu : G.dist r u = G.dist r q + 1)
    {v : ({q}ᶜ : Set V)} (hv : (G.induce ({q}ᶜ : Set V)).Reachable
      ⟨u, Set.mem_compl_singleton_iff.mpr (G.ne_of_adj hqu).symm⟩ v) :
    G.dist r q < G.dist r v.1 := by
  classical
  obtain ⟨Prq, hPrq, hPrq_len⟩ := hG.connected.exists_path_of_dist r q
  obtain ⟨Q, hQ⟩ := hv.exists_isPath
  let ind := SimpleGraph.Embedding.induce (G := G) ({q}ᶜ : Set V)
  have hq_not_Q' : q ∉ (Q.map ind.toHom).support := by
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    rintro ⟨w, _, hw⟩; exact w.2 hw
  let Q' : G.Walk u v.1 := Q.map ind.toHom
  have hQ'_path : Q'.IsPath := hQ.map ind.injective
  have hu_not_tail : u ∉ Q'.support.tail := by
    have hnd := hQ'_path.support_nodup
    have hcons : ∀ {a b : V} (W : G.Walk a b), W.IsPath → a ∉ W.support.tail := by
      intro a b W hW
      cases W with
      | nil => simp
      | cons _ _ => simpa using (List.nodup_cons.mp hW.support_nodup).1
    exact hcons Q' hQ'_path
  have hu_not_Prq : u ∉ Prq.support := fun hu ↦ by
    have := SimpleGraph.dist_le (Prq.takeUntil u hu)
    have := Prq.length_takeUntil_le_length hu; omega
  have hdisj : ∀ z ∈ Q'.support, z ∉ Prq.support := fun z hzQ hzP ↦ by
    let W₁ : G.Walk q z := SimpleGraph.Walk.cons hqu (Q'.takeUntil z hzQ)
    have hW₁ : W₁.IsPath := (SimpleGraph.Walk.cons_isPath_iff hqu _).mpr
      ⟨hQ'_path.takeUntil hzQ, fun hq' ↦ hq_not_Q' (Q'.support_takeUntil_subset_support hzQ hq')⟩
    let W₂ : G.Walk q z := (Prq.dropUntil z hzP).reverse
    have hWeq : W₁ = W₂ := congrArg Subtype.val
      ((hG.isAcyclic.subsingleton_path q z).elim ⟨W₁, hW₁⟩ ⟨W₂, (hPrq.dropUntil hzP).reverse⟩)
    have hmem : u ∈ W₂.support := by rw [← hWeq]; simp [W₁]
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hmem
    exact hu_not_Prq (Prq.support_dropUntil_subset_support hzP hmem)
  let R : G.Walk r v.1 := (Prq.concat hqu).append Q'
  have hR_path : R.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
    refine (hPrq.concat hu_not_Prq hqu).support_nodup.append hQ'_path.support_nodup.tail ?_
    intro z hzP hzQ
    have hzQ' : z ∈ Q'.support := List.mem_of_mem_tail hzQ
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hzP
    rcases hzP with hzP | rfl
    · exact hdisj z hzQ' hzP
    · exact hu_not_tail hzQ
  obtain ⟨S, hS, hS_len⟩ := hG.connected.exists_path_of_dist r v.1
  have hlen : R.length = S.length := congrArg (fun p : G.Path r v.1 ↦ p.1.length)
    ((hG.isAcyclic.subsingleton_path r v.1).elim ⟨R, hR_path⟩ ⟨S, hS⟩)
  have hR_len : R.length = G.dist r q + 1 + Q'.length := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat, hPrq_len]
  omega

private lemma degree_connectedComponent_toSimpleGraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (K : G.ConnectedComponent)
    [Fintype K] [DecidableRel K.toSimpleGraph.Adj] (v : K) :
    G.degree v.1 = K.toSimpleGraph.degree v := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij
    (fun w hw ↦ ⟨w, (SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hw).reachable).symm.trans v.2⟩)
    (fun w hw ↦ (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((K.toSimpleGraph_adj v.2 _).mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)))
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun w hw ↦ ⟨w.1, (SimpleGraph.mem_neighborFinset _ _ _).mpr
      ((K.toSimpleGraph_adj v.2 w.2).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hw)), rfl⟩)

private lemma exists_component_or_repairedAttach {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H : Finset V}
    (hH : H.Nonempty) :
    (∃ C ∈ pendantPathsFinset T H, ∀ c ∈ C, ∀ w ∈ H \ C, ¬T.Adj c w) ∨
      (repairedAttachStep T H).Nonempty := by
  classical
  let G := T.induce (H : Set V)
  by_cases hcomp : ∃ K : G.ConnectedComponent, ∀ v : K, G.degree v.1 ≤ 2
  · obtain ⟨K, hKdeg⟩ := hcomp
    let C : Finset V := H.filter fun x ↦ ∃ hx : x ∈ H, G.connectedComponentMk ⟨x, hx⟩ = K
    have hCH : C ⊆ H := Finset.filter_subset _ _
    obtain ⟨⟨x₀, hx₀⟩, hK₀⟩ := K.exists_rep
    have hx₀C : x₀ ∈ C := Finset.mem_filter.mpr ⟨hx₀, hx₀, hK₀⟩
    have hCconn : (T.induce (C : Set V)).Connected := by
      have : Nonempty (C : Set V) := ⟨⟨x₀, hx₀C⟩⟩
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨haH, _, haK⟩ := Finset.mem_filter.mp a.2
      obtain ⟨hbH, _, hbK⟩ := Finset.mem_filter.mp b.2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (haK.trans hbK.symm)
      suffices ∀ {u v : (H : Set V)} (q : G.Walk u v) (huK : G.connectedComponentMk u = K)
          (huC : u.1 ∈ C) (hvC : v.1 ∈ C),
          (T.induce (C : Set V)).Reachable ⟨u.1, huC⟩ ⟨v.1, hvC⟩ from this p haK a.2 b.2
      intro u v q huK huC hvC
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a' b' _ hab' r ih =>
        have hbK' : G.connectedComponentMk b' = K :=
          (SimpleGraph.ConnectedComponent.sound hab'.reachable).symm.trans huK
        have hbC' : b'.1 ∈ C := Finset.mem_filter.mpr ⟨b'.2, b'.2, hbK'⟩
        have hadjC : (T.induce (C : Set V)).Adj ⟨a'.1, huC⟩ ⟨b'.1, hbC'⟩ := hab'
        exact hadjC.reachable.trans (ih hbK' hbC' hvC)
    have hKtree : K.toSimpleGraph.IsTree := (hT.induce (H : Set V)).isTree_connectedComponent K
    have : Nonempty K := ⟨⟨⟨x₀, hx₀⟩, hK₀⟩⟩
    obtain ⟨v₀, hv₀⟩ := hKtree.isAcyclic.exists_degree_le_one
    have hv₀_deg : G.degree v₀.1 ≤ 1 := by
      rw [degree_connectedComponent_toSimpleGraph K v₀]; exact hv₀
    have hCiso : ∀ c ∈ C, ∀ w ∈ H \ C, ¬T.Adj c w := by
      intro c hc w hw hadj
      obtain ⟨hcH, _, hcK⟩ := Finset.mem_filter.mp hc; obtain ⟨hwH, hwC⟩ := Finset.mem_sdiff.mp hw
      have hadjG : G.Adj ⟨c, hcH⟩ ⟨w, hwH⟩ := hadj
      exact hwC (Finset.mem_filter.mpr ⟨hwH, hwH,
        (SimpleGraph.ConnectedComponent.sound hadjG.reachable).symm.trans hcK⟩)
    exact Or.inl ⟨C, mem_pendantPathsFinset.mpr ⟨⟨x₀, hx₀C⟩, hCH, hCconn,
      fun v ↦ by obtain ⟨hvH, _, hvK⟩ := Finset.mem_filter.mp v.2; exact hKdeg ⟨⟨v.1, hvH⟩, hvK⟩,
      ⟨⟨v₀.1.1, Finset.mem_filter.mpr ⟨v₀.1.2, v₀.1.2, v₀.2⟩⟩, hv₀_deg⟩,
      fun c hc w hw hadj ↦ absurd hadj (hCiso c hc w hw)⟩, hCiso⟩
  · push Not at hcomp; obtain ⟨x₀, hx₀⟩ := hH
    let K := G.connectedComponentMk ⟨x₀, hx₀⟩; obtain ⟨r₀, hr₀⟩ := hcomp K
    let T_K := K.toSimpleGraph
    have hKtree : T_K.IsTree := (hT.induce (H : Set V)).isTree_connectedComponent K
    let S₃ : Finset K := Finset.univ.filter fun v : K ↦ 3 ≤ G.degree v.1
    obtain ⟨q, hqS₃, hqmax⟩ := S₃.exists_max_image (fun v ↦ T_K.dist r₀ v)
      ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hqdeg3 : 3 ≤ T_K.degree q := by
      rw [← degree_connectedComponent_toSimpleGraph K q]; exact (Finset.mem_filter.mp hqS₃).2
    let childNbrs : Finset K :=
      (T_K.neighborFinset q).filter fun u ↦ T_K.dist r₀ u = T_K.dist r₀ q + 1
    have hchild2 : 2 ≤ childNbrs.card := by
      let nonChildNbrs : Finset K :=
        (T_K.neighborFinset q).filter fun u ↦ T_K.dist r₀ u ≠ T_K.dist r₀ q + 1
      have hcard_split : childNbrs.card + nonChildNbrs.card = T_K.degree q := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_filter_add_card_filter_not (s := T_K.neighborFinset q) _
      have hnon_le1 : nonChildNbrs.card ≤ 1 := Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
        have h1 : T_K.dist r₀ q = T_K.dist r₀ u₁ + 1 :=
          (hKtree.dist_eq_dist_add_one_of_adj r₀ hu₁.1).resolve_right hu₁.2
        have h2 : T_K.dist r₀ q = T_K.dist r₀ u₂ + 1 :=
          (hKtree.dist_eq_dist_add_one_of_adj r₀ hu₂.1).resolve_right hu₂.2
        obtain ⟨P₁, hP₁, hP₁_len⟩ := hKtree.connected.exists_path_of_dist r₀ u₁
        obtain ⟨P₂, hP₂, hP₂_len⟩ := hKtree.connected.exists_path_of_dist r₀ u₂
        have hq_not {u : K} {P : T_K.Walk r₀ u} (hPlen : P.length = T_K.dist r₀ u)
            (hdu : T_K.dist r₀ q = T_K.dist r₀ u + 1) :
            q ∉ P.support := fun hqP ↦ by
          have := SimpleGraph.dist_le (P.takeUntil q hqP)
          have := P.length_takeUntil_le_length hqP; omega
        have hpeq := congrArg Subtype.val ((hKtree.isAcyclic.subsingleton_path r₀ q).elim
          ⟨P₁.concat hu₁.1.symm, hP₁.concat (hq_not hP₁_len h1) hu₁.1.symm⟩
          ⟨P₂.concat hu₂.1.symm, hP₂.concat (hq_not hP₂_len h2) hu₂.1.symm⟩)
        simpa [SimpleGraph.Walk.penultimate_concat] using congrArg SimpleGraph.Walk.penultimate hpeq
      omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hune⟩ := Finset.one_lt_card.mp hchild2
    rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hu₁ hu₂
    let mkBranch (u : K) (hu : T_K.Adj q u) : Finset V :=
      H.filter fun x ↦ ∃ (hxH : x ∈ H) (hxK : G.connectedComponentMk ⟨x, hxH⟩ = K)
        (hxq : (⟨⟨x, hxH⟩, hxK⟩ : K) ≠ q),
        (T_K.induce ({q}ᶜ : Set K)).Reachable
          ⟨u, Set.mem_compl_singleton_iff.mpr (T_K.ne_of_adj hu).symm⟩ ⟨⟨⟨x, hxH⟩, hxK⟩, hxq⟩
    have hbranch (u : K) (hu : T_K.Adj q u) (hdu : T_K.dist r₀ u = T_K.dist r₀ q + 1) :
        IsPendantPath T H (mkBranch u hu) ∧ u.1.1 ∈ mkBranch u hu := by
      let C := mkBranch u hu
      have huC : u.1.1 ∈ C := Finset.mem_filter.mpr
        ⟨u.1.2, u.1.2, u.2, (T_K.ne_of_adj hu).symm, SimpleGraph.Reachable.refl _⟩
      have hCH : C ⊆ H := Finset.filter_subset _ _
      have hCconn : (T.induce (C : Set V)).Connected := by
        have : Nonempty (C : Set V) := ⟨⟨u.1.1, huC⟩⟩; refine ⟨fun a b ↦ ?_⟩
        suffices ∀ z : C, (T.induce (C : Set V)).Reachable ⟨u.1.1, huC⟩ z from
          (this a).symm.trans (this b)
        intro z; obtain ⟨_, _, _, _, hreach⟩ := Finset.mem_filter.mp z.2; obtain ⟨p⟩ := hreach
        suffices ∀ {x y : ({q}ᶜ : Set K)} (w : (T_K.induce ({q}ᶜ : Set K)).Walk x y)
            (hxC : x.1.1.1 ∈ C) (hyC : y.1.1.1 ∈ C),
            (T.induce (C : Set V)).Reachable ⟨x.1.1.1, hxC⟩ ⟨y.1.1.1, hyC⟩ from this p huC z.2
        intro x y w hxC hyC
        induction w with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a' b' _ hab' r ih =>
          obtain ⟨_, _, _, _, hr⟩ := Finset.mem_filter.mp hxC
          have hbC : b'.1.1.1 ∈ C := Finset.mem_filter.mpr
            ⟨b'.1.1.2, b'.1.1.2, b'.1.2, b'.2, hr.trans (SimpleGraph.Adj.reachable hab')⟩
          have hadjT : (T.induce (C : Set V)).Adj ⟨a'.1.1.1, hxC⟩ ⟨b'.1.1.1, hbC⟩ :=
            (K.toSimpleGraph_adj a'.1.2 b'.1.2).mp hab'
          exact hadjT.reachable.trans (ih hbC hyC)
      have hCdeg_le2 : ∀ v : C, G.degree ⟨v.1, hCH v.2⟩ ≤ 2 := fun v ↦ by
        obtain ⟨_, hvH, hvK, _, hreach⟩ := Finset.mem_filter.mp v.2
        have hgt : T_K.dist r₀ q < T_K.dist r₀ ⟨⟨v.1, hvH⟩, hvK⟩ :=
          component_branch_dist_gt hKtree hu hdu hreach
        by_contra h3; push Not at h3
        have h3' : 3 ≤ G.degree (⟨⟨v.1, hvH⟩, hvK⟩ : K).1 := h3
        have := hqmax ⟨⟨v.1, hvH⟩, hvK⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3'⟩); omega
      have hC_exit : ∀ c ∈ C, ∀ w ∈ H \ C, T.Adj c w → w = q.1.1 := by
        intro c hc w hw hadj
        obtain ⟨_, hcH, hcK, hcq, hreach⟩ := Finset.mem_filter.mp hc
        obtain ⟨hwH, hwC⟩ := Finset.mem_sdiff.mp hw
        have hadjG : G.Adj ⟨c, hcH⟩ ⟨w, hwH⟩ := hadj
        have hwK : G.connectedComponentMk ⟨w, hwH⟩ = K :=
          (SimpleGraph.ConnectedComponent.sound hadjG.reachable).symm.trans hcK
        by_contra hwq
        have hwq' : (⟨⟨w, hwH⟩, hwK⟩ : K) ≠ q :=
          fun heq ↦ hwq (congrArg (fun z : K ↦ z.1.1) heq)
        have hadjK : (T_K.induce ({q}ᶜ : Set K)).Adj
            ⟨⟨⟨c, hcH⟩, hcK⟩, hcq⟩ ⟨⟨⟨w, hwH⟩, hwK⟩, hwq'⟩ :=
          (K.toSimpleGraph_adj hcK hwK).mpr hadjG
        exact hwC (Finset.mem_filter.mpr ⟨hwH, hwH, hwK, hwq', hreach.trans hadjK.reachable⟩)
      have hq_uniq : ∀ c ∈ C, T.Adj c q.1.1 → c = u.1.1 := fun c hc hadj ↦ by
        obtain ⟨_, hcH, hcK, hcq, hreach⟩ := Finset.mem_filter.mp hc
        obtain ⟨Q, hQ⟩ := hreach.exists_isPath
        let ind := SimpleGraph.Embedding.induce (G := T_K) ({q}ᶜ : Set K)
        have hq_not_Q' : q ∉ (Q.map ind.toHom).support := by
          rw [SimpleGraph.Walk.support_map, List.mem_map]
          rintro ⟨z, _, hz⟩; exact z.2 hz
        let Q' : T_K.Walk u ⟨⟨c, hcH⟩, hcK⟩ := Q.map ind.toHom
        have hadjK : T_K.Adj ⟨⟨c, hcH⟩, hcK⟩ q := (K.toSimpleGraph_adj hcK q.2).mpr hadj
        have hP1 : (SimpleGraph.Walk.cons hu Q').IsPath :=
          (SimpleGraph.Walk.cons_isPath_iff hu Q').mpr ⟨hQ.map ind.injective, hq_not_Q'⟩
        have hP2 : (SimpleGraph.Walk.cons hadjK.symm .nil).IsPath := by
          rw [SimpleGraph.Walk.isPath_def]; simp [hcq.symm]
        have hlen : (SimpleGraph.Walk.cons hu Q').length =
            (SimpleGraph.Walk.cons hadjK.symm .nil).length :=
          congrArg (fun p : T_K.Path q ⟨⟨c, hcH⟩, hcK⟩ ↦ p.1.length)
            ((hKtree.isAcyclic.subsingleton_path q ⟨⟨c, hcH⟩, hcK⟩).elim
              ⟨SimpleGraph.Walk.cons hu Q', hP1⟩ ⟨SimpleGraph.Walk.cons hadjK.symm .nil, hP2⟩)
        have hQ0 : Q'.length = 0 := by
          simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen; omega
        exact (congrArg (fun z : K ↦ z.1.1) (SimpleGraph.Walk.eq_of_length_eq_zero hQ0)).symm
      have hdeg_le1 : ∃ v : C, G.degree ⟨v.1, hCH v.2⟩ ≤ 1 := by
        by_cases hC1_le : C.card ≤ 1
        · have hC1 : C = {u.1.1} := by
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp
              (Nat.le_antisymm hC1_le (Finset.card_pos.mpr ⟨u.1.1, huC⟩))
            rw [hz] at huC; rw [hz, Finset.mem_singleton.mp huC]
          refine ⟨⟨u.1.1, huC⟩, ?_⟩
          have hdeg0 : (T.induce (C : Set V)).degree ⟨u.1.1, huC⟩ = 0 := by
            rw [induce_degree_eq_card_filter huC, Finset.card_eq_zero,
              Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [Finset.mem_filter, hC1, Finset.mem_singleton] at hw
            exact T.loopless.irrefl _ (hw.1 ▸ hw.2)
          have hcross1 : ((H \ C).filter (T.Adj u.1.1)).card ≤ 1 :=
            Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ by
              rw [Finset.mem_filter] at hw₁ hw₂
              exact (hC_exit u.1.1 huC w₁ hw₁.1 hw₁.2).trans
                (hC_exit u.1.1 huC w₂ hw₂.1 hw₂.2).symm
          change (T.induce (H : Set V)).degree ⟨u.1.1, hCH huC⟩ ≤ 1
          rw [induce_degree_split T hCH huC, hdeg0, zero_add]; exact hcross1
        · have hTreeC : (T.induce (C : Set V)).IsTree := ⟨hCconn, hT.induce (C : Set V)⟩
          have : Nontrivial (C : Set V) :=
            Fintype.one_lt_card_iff_nontrivial.mp (by simpa [Fintype.card_coe] using hC1_le)
          obtain ⟨v₁, v₂, hv12, hv₁deg, hv₂deg⟩ := hTreeC.exists_ne_and_degree_eq_one
          obtain ⟨v, hvu, hvdeg⟩ :
              ∃ v : (C : Set V), v.1 ≠ u.1.1 ∧ (T.induce (C : Set V)).degree v = 1 :=
            if h1 : v₁.1 = u.1.1 then ⟨v₂, fun h2 ↦ hv12 (Subtype.ext (h1 ▸ h2.symm)), hv₂deg⟩
            else ⟨v₁, h1, hv₁deg⟩
          refine ⟨v, ?_⟩
          have hcross0 : ((H \ C).filter (T.Adj v.1)).card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro w hw; rw [Finset.mem_filter] at hw
            exact hvu (hq_uniq v.1 v.2 ((hC_exit v.1 v.2 w hw.1 hw.2) ▸ hw.2))
          change (T.induce (H : Set V)).degree ⟨v.1, hCH v.2⟩ ≤ 1
          rw [induce_degree_split T hCH v.2, hvdeg, hcross0]
      refine ⟨⟨⟨u.1.1, huC⟩, hCH, hCconn, hCdeg_le2, hdeg_le1, fun c hc w hw hadj ↦ ?_⟩, huC⟩
      have hsubeq : (⟨w, (Finset.mem_sdiff.mp hw).1⟩ : (H : Set V)) = ⟨q.1.1, q.1.2⟩ :=
        Subtype.ext (hC_exit c hc w hw hadj)
      rw [hsubeq]; exact (Finset.mem_filter.mp hqS₃).2
    obtain ⟨hP₁, hu₁C₁⟩ := hbranch u₁ hu₁.1 hu₁.2; obtain ⟨hP₂, hu₂C₂⟩ := hbranch u₂ hu₂.1 hu₂.2
    have hqn : q.1.1 ∉ (pendantPathsFinset T H).biUnion id := fun hmem ↦ by
      obtain ⟨C₃, hC₃, hqC₃⟩ := Finset.mem_biUnion.mp hmem
      have h2 := (mem_pendantPathsFinset.mp hC₃).degree_le_two hqC₃
      have h3 : 3 ≤ G.degree ⟨q.1.1, (mem_pendantPathsFinset.mp hC₃).subset hqC₃⟩ :=
        (Finset.mem_filter.mp hqS₃).2
      dsimp only [G] at h3; omega
    exact Or.inr ⟨q.1.1, mem_repairedAttachStep.mpr ⟨q.1.2, hqn, Finset.one_lt_card.mpr
      ⟨u₁.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨_, mem_pendantPathsFinset.mpr hP₁, hu₁C₁⟩,
          (K.toSimpleGraph_adj q.2 u₁.2).mp hu₁.1⟩,
       u₂.1.1, Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨_, mem_pendantPathsFinset.mpr hP₂, hu₂C₂⟩,
          (K.toSimpleGraph_adj q.2 u₂.2).mp hu₂.1⟩,
       fun heq ↦ hune (Subtype.ext (Subtype.ext heq))⟩⟩⟩

/-- When `T` is acyclic and `H` is nonempty, every repaired peeling step removes at least one
vertex. -/
theorem repairedStep_nonempty_of_isAcyclic {V : Type*} [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {H : Finset V}
    (hH : H.Nonempty) :
    (repairedPendantVertsStep T H ∪ repairedAttachStep T H).Nonempty := by
  rcases exists_component_or_repairedAttach hT hH with ⟨C, hCmem, hCiso⟩ | ⟨q, hq⟩
  · have hC := mem_pendantPathsFinset.mp hCmem
    obtain ⟨v, hv⟩ := hC.nonempty
    exact ⟨v, Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨C, mem_repairedPendantPathsStep.mpr
      ⟨hC, fun c hc w hw hadj ↦ absurd hadj (hCiso c hc w hw)⟩, hv⟩)⟩
  · exact ⟨q, Finset.mem_union_right _ hq⟩

private noncomputable def levelHAux {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ → Finset V
  | 0 => Finset.univ
  | i + 1 => repairedRemainStep T (levelHAux T i)

/-- The remaining vertex set `H_i = V(T_i)` before stage `i` (`H_0 = H_1 = V(T)`, and
`H_{i+1} = H_i \ (P_i ∪ Q_i)` for `i ≥ 1`). -/
noncomputable def pendantDecompLevelH {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ → Finset V
  | 0 => Finset.univ
  | i + 1 => levelHAux T i

@[simp] theorem pendantDecompLevelH_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : pendantDecompLevelH T 0 = Finset.univ := by rfl

@[simp] theorem pendantDecompLevelH_one {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : pendantDecompLevelH T 1 = Finset.univ := by rfl

/-- The committed maximal pendant paths `P_i*(T)` at level `i`. -/
noncomputable def pendantDecompPathsAt {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ → Finset (Finset V)
  | 0 => ∅
  | i + 1 => repairedPendantPathsStep T (pendantDecompLevelH T (i + 1))

@[simp] theorem pendantDecompPathsAt_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : pendantDecompPathsAt T 0 = ∅ := by rfl

theorem pendantDecompPathsAt_succ {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) :
    pendantDecompPathsAt T (i + 1) =
      repairedPendantPathsStep T (pendantDecompLevelH T (i + 1)) := by rfl

/-- The pendant-path vertices `P_i(T)` committed at level `i`. -/
noncomputable def pendantDecompVertsAt {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ → Finset V
  | 0 => ∅
  | i + 1 => repairedPendantVertsStep T (pendantDecompLevelH T (i + 1))

@[simp] theorem pendantDecompVertsAt_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : pendantDecompVertsAt T 0 = ∅ := by rfl

theorem pendantDecompVertsAt_succ {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) :
    pendantDecompVertsAt T (i + 1) = (pendantDecompPathsAt T (i + 1)).biUnion id := by rfl

/-- The attachment vertices `Q_i(T)` removed at level `i`. -/
noncomputable def pendantAttachAt {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : ℕ → Finset V
  | 0 => ∅
  | i + 1 => repairedAttachStep T (pendantDecompLevelH T (i + 1))

@[simp] theorem pendantAttachAt_zero {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : pendantAttachAt T 0 = ∅ := by rfl

theorem pendantAttachAt_succ {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) :
    pendantAttachAt T (i + 1) = repairedAttachStep T (pendantDecompLevelH T (i + 1)) := by rfl

theorem pendantDecompLevelH_succ_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {i : ℕ} (hi : 1 ≤ i) :
    pendantDecompLevelH T (i + 1) =
      pendantDecompLevelH T i \ (pendantDecompVertsAt T i ∪ pendantAttachAt T i) := by
  cases i with | zero => omega | succ k => rfl

theorem pendantDecompLevelH_succ_eq_repairedRemainStep {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {i : ℕ} (hi : 1 ≤ i) :
    pendantDecompLevelH T (i + 1) = repairedRemainStep T (pendantDecompLevelH T i) := by
  rw [pendantDecompLevelH_succ_of_pos T hi, repairedRemainStep_def]
  cases i with | zero => omega | succ k => rfl

/-- Total set `P*(T)` of committed maximal pendant paths across all levels. -/
noncomputable def pendantDecompPaths {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Finset (Finset V) :=
  (Finset.range (Fintype.card V + 1)).biUnion (pendantDecompPathsAt T)

theorem pendantDecompPaths_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    pendantDecompPaths T =
      (Finset.range (Fintype.card V + 1)).biUnion (pendantDecompPathsAt T) := by rfl

/-- Total set `P(T)` of vertices in committed maximal pendant paths. -/
noncomputable def pendantDecompVerts {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  (Finset.range (Fintype.card V + 1)).biUnion (pendantDecompVertsAt T)

theorem pendantDecompVerts_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    pendantDecompVerts T =
      (Finset.range (Fintype.card V + 1)).biUnion (pendantDecompVertsAt T) := by rfl

/-- Total set `Q(T)` of attachment vertices removed during the decomposition. -/
noncomputable def pendantAttachVerts {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] : Finset V :=
  (Finset.range (Fintype.card V + 1)).biUnion (pendantAttachAt T)

theorem pendantAttachVerts_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    pendantAttachVerts T =
      (Finset.range (Fintype.card V + 1)).biUnion (pendantAttachAt T) := by rfl

theorem pendantDecompVertsAt_subset_levelH {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) :
    pendantDecompVertsAt T i ⊆ pendantDecompLevelH T i := by
  cases i with | zero => simp | succ k => exact repairedPendantVertsStep_subset

theorem pendantAttachAt_subset_levelH {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (i : ℕ) :
    pendantAttachAt T i ⊆ pendantDecompLevelH T i := by
  cases i with | zero => simp | succ k => exact repairedAttachStep_subset

theorem pendantDecompLevelH_antitone_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    pendantDecompLevelH T j ⊆ pendantDecompLevelH T i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij; clear hij
  induction d with
  | zero => simp
  | succ d ih =>
    intro v hv; rw [← add_assoc, pendantDecompLevelH_succ_of_pos T (by omega)] at hv
    exact ih (Finset.mem_sdiff.mp hv).1

theorem pendantDecompLevelH_eq_empty_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {i : ℕ}
    (hi : Fintype.card V < i) : pendantDecompLevelH T i = ∅ := by
  have hle : ∀ k : ℕ, (levelHAux T k).card ≤ Fintype.card V - k := fun k ↦ by
    induction k with
    | zero => simp [levelHAux]
    | succ k ih =>
      rw [levelHAux, repairedRemainStep_def]
      by_cases hne : (levelHAux T k).Nonempty
      · obtain ⟨w, hw⟩ := repairedStep_nonempty_of_isAcyclic hT hne
        have hlt := Finset.card_lt_card (Finset.sdiff_ssubset
          (Finset.union_subset repairedPendantVertsStep_subset repairedAttachStep_subset) ⟨w, hw⟩)
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.empty_sdiff, Finset.card_empty]; omega
  cases i with
  | zero => omega
  | succ k =>
    exact Finset.card_eq_zero.mp (by change (levelHAux T k).card = 0; have := hle k; omega)

theorem pendantDecompPathsAt_eq_empty_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {i : ℕ}
    (hi : Fintype.card V < i) : pendantDecompPathsAt T i = ∅ := by
  cases i with
  | zero => simp
  | succ k =>
    rw [pendantDecompPathsAt_succ, pendantDecompLevelH_eq_empty_of_card_lt hT hi,
      Finset.eq_empty_iff_forall_notMem]
    intro C hC; exact Finset.notMem_empty _ ((mem_repairedPendantPathsStep.mp hC).1.subset
      (mem_repairedPendantPathsStep.mp hC).1.nonempty.choose_spec)

theorem pendantDecompVertsAt_eq_empty_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {i : ℕ}
    (hi : Fintype.card V < i) : pendantDecompVertsAt T i = ∅ := by
  cases i with
  | zero => simp
  | succ k =>
    rw [pendantDecompVertsAt_succ, pendantDecompPathsAt_eq_empty_of_card_lt hT hi,
      Finset.biUnion_empty]

theorem pendantAttachAt_eq_empty_of_card_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {i : ℕ}
    (hi : Fintype.card V < i) : pendantAttachAt T i = ∅ := by
  cases i with
  | zero => simp
  | succ k =>
    rw [pendantAttachAt_succ, pendantDecompLevelH_eq_empty_of_card_lt hT hi,
      Finset.eq_empty_iff_forall_notMem]
    intro q hq; exact Finset.notMem_empty _ (mem_repairedAttachStep.mp hq).1

private lemma mem_range_biUnion_of_empty {α : Type*} [DecidableEq α] {V : Type*} [Fintype V]
    {f : ℕ → Finset α} (hempty : ∀ i, Fintype.card V < i → f i = ∅) {x : α} :
    x ∈ (Finset.range (Fintype.card V + 1)).biUnion f ↔ ∃ i : ℕ, x ∈ f i := by
  classical
  rw [Finset.mem_biUnion]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ?_⟩
  by_cases hle : i ≤ Fintype.card V
  · exact ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hi⟩
  · rw [hempty i (Nat.lt_of_not_le hle)] at hi; exact absurd hi (Finset.notMem_empty _)

theorem mem_pendantDecompPaths_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {C : Finset V} :
    C ∈ pendantDecompPaths T ↔ ∃ i : ℕ, C ∈ pendantDecompPathsAt T i :=
  mem_range_biUnion_of_empty fun _ hi ↦ pendantDecompPathsAt_eq_empty_of_card_lt hT hi

theorem mem_pendantDecompVerts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {v : V} :
    v ∈ pendantDecompVerts T ↔ ∃ i : ℕ, v ∈ pendantDecompVertsAt T i :=
  mem_range_biUnion_of_empty fun _ hi ↦ pendantDecompVertsAt_eq_empty_of_card_lt hT hi

theorem mem_pendantAttachVerts_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) {q : V} :
    q ∈ pendantAttachVerts T ↔ ∃ i : ℕ, q ∈ pendantAttachAt T i :=
  mem_range_biUnion_of_empty fun _ hi ↦ pendantAttachAt_eq_empty_of_card_lt hT hi

theorem pendantDecompVerts_eq_biUnion_pendantDecompPaths {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    pendantDecompVerts T = (pendantDecompPaths T).biUnion id := by
  ext v; simp only [pendantDecompVerts_def, pendantDecompPaths_def, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨i, hiR, hv⟩; cases i with
    | zero => simp at hv
    | succ k =>
      rw [pendantDecompVertsAt_succ, Finset.mem_biUnion] at hv
      obtain ⟨C, hC, hvC⟩ := hv; exact ⟨C, ⟨k + 1, hiR, hC⟩, hvC⟩
  · rintro ⟨C, ⟨i, hiR, hC⟩, hvC⟩; refine ⟨i, hiR, ?_⟩; cases i with
    | zero => simp at hC
    | succ k => rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨C, hC, hvC⟩

private lemma disjoint_at_different_levels {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {i j : ℕ} (hij : i < j) :
    Disjoint (pendantDecompVertsAt T i ∪ pendantAttachAt T i)
      (pendantDecompVertsAt T j ∪ pendantAttachAt T j) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rw [Finset.disjoint_left]; intro v hvi hvj
    have hvH : v ∈ pendantDecompLevelH T j := (Finset.mem_union.mp hvj).elim
      (fun h ↦ pendantDecompVertsAt_subset_levelH T j h)
      (fun h ↦ pendantAttachAt_subset_levelH T j h)
    have hvHi1 := pendantDecompLevelH_antitone_of_pos T (i := i + 1) (Nat.succ_pos i) hij hvH
    rw [pendantDecompLevelH_succ_of_pos T (Nat.pos_of_ne_zero hi0)] at hvHi1
    exact (Finset.mem_sdiff.mp hvHi1).2 hvi

/-- `pendantDecompVerts T` and `pendantAttachVerts T` are disjoint. -/
theorem disjoint_pendantDecompVerts_pendantAttachVerts {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    Disjoint (pendantDecompVerts T) (pendantAttachVerts T) := by
  rw [Finset.disjoint_left]; intro v hvP hvQ
  obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hvP; obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hvQ
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact Finset.disjoint_left.mp (disjoint_at_different_levels T hij)
      (Finset.mem_union_left _ hvi) (Finset.mem_union_right _ hvj)
  · cases i with
    | zero => simp at hvi
    | succ k =>
      exact Finset.disjoint_left.mp disjoint_repairedPendantVertsStep_repairedAttachStep hvi hvj
  · exact Finset.disjoint_left.mp (disjoint_at_different_levels T hji)
      (Finset.mem_union_right _ hvj) (Finset.mem_union_left _ hvi)

/-- For any finite acyclic `T`, `pendantDecompVerts T ∪ pendantAttachVerts T = Finset.univ`. -/
theorem pendantDecompVerts_union_pendantAttachVerts {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    pendantDecompVerts T ∪ pendantAttachVerts T = Finset.univ := by
  ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
  by_contra hnot; push Not at hnot
  have hmem : ∀ k : ℕ, 1 ≤ k → v ∈ pendantDecompLevelH T k := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · rw [pendantDecompLevelH_succ_of_pos T (Nat.pos_of_ne_zero hk0)]
        exact Finset.mem_sdiff.mpr ⟨ih (Nat.pos_of_ne_zero hk0), fun hu ↦
          (Finset.mem_union.mp hu).elim
            (fun h ↦ hnot.1 ((mem_pendantDecompVerts_iff hT).mpr ⟨k, h⟩))
            (fun h ↦ hnot.2 ((mem_pendantAttachVerts_iff hT).mpr ⟨k, h⟩))⟩
  have hmem_top := hmem (Fintype.card V + 1) (by omega)
  rw [pendantDecompLevelH_eq_empty_of_card_lt hT (Nat.lt_succ_self _)] at hmem_top
  exact Finset.notMem_empty v hmem_top

/-- Distinct paths in `pendantDecompPaths T` are disjoint. -/
theorem disjoint_of_mem_pendantDecompPaths_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ pendantDecompPaths T) (h₂ : C₂ ∈ pendantDecompPaths T) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  obtain ⟨i, _, hC₁⟩ := Finset.mem_biUnion.mp h₁; obtain ⟨j, _, hC₂⟩ := Finset.mem_biUnion.mp h₂
  have diff {A B : Finset V} {ia ib : ℕ} (hij : ia < ib) (hA : A ∈ pendantDecompPathsAt T ia)
      (hB : B ∈ pendantDecompPathsAt T ib) : Disjoint A B := by
    cases ia with
    | zero => simp at hA
    | succ ki => cases ib with
      | zero => omega
      | succ kj =>
        rw [Finset.disjoint_left]; intro v hvA hvB
        exact Finset.disjoint_left.mp (disjoint_at_different_levels T hij)
          (Finset.mem_union_left _
            (by rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩))
          (Finset.mem_union_left _
            (by rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩))
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact diff hij hC₁ hC₂
  · cases i with
    | zero => simp at hC₁
    | succ k =>
      exact (mem_repairedPendantPathsStep.mp hC₁).1.disjoint_of_ne
        (mem_repairedPendantPathsStep.mp hC₂).1 hne
  · exact (diff hji hC₂ hC₁).symm

/-- Every `C ∈ pendantDecompPaths T` arises at some stage `i ∈ [1, |V|]` as a maximal pendant
path in `pendantDecompLevelH T i`. -/
theorem mem_pendantDecompPaths_isPendantPath {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C : Finset V} (hC : C ∈ pendantDecompPaths T) :
    ∃ i ∈ Finset.range (Fintype.card V + 1),
      1 ≤ i ∧ C ∈ pendantDecompPathsAt T i ∧ IsPendantPath T (pendantDecompLevelH T i) C := by
  obtain ⟨i, hiR, hCi⟩ := Finset.mem_biUnion.mp hC
  cases i with
  | zero => simp at hCi
  | succ k => exact ⟨k + 1, hiR, Nat.succ_pos _, hCi, (mem_repairedPendantPathsStep.mp hCi).1⟩

theorem mem_pendantDecompPaths_nonempty {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C : Finset V} (hC : C ∈ pendantDecompPaths T) :
    C.Nonempty := (mem_pendantDecompPaths_isPendantPath hC).choose_spec.2.2.2.nonempty

theorem mem_pendantDecompPaths_connected {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C : Finset V} (hC : C ∈ pendantDecompPaths T) :
    (T.induce (C : Set V)).Connected :=
  (mem_pendantDecompPaths_isPendantPath hC).choose_spec.2.2.2.connected

/-- No edge of `T` joins distinct maximal pendant paths in `pendantDecompPaths T`. -/
theorem not_adj_of_mem_pendantDecompPaths_ne {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {C₁ C₂ : Finset V}
    (h₁ : C₁ ∈ pendantDecompPaths T) (h₂ : C₂ ∈ pendantDecompPaths T) (hne : C₁ ≠ C₂)
    {c₁ c₂ : V} (hc₁ : c₁ ∈ C₁) (hc₂ : c₂ ∈ C₂) : ¬T.Adj c₁ c₂ := by
  intro hadj
  obtain ⟨i₁, hi₁R, hi₁, hCi₁, hP₁⟩ := mem_pendantDecompPaths_isPendantPath h₁
  obtain ⟨i₂, hi₂R, hi₂, hCi₂, hP₂⟩ := mem_pendantDecompPaths_isPendantPath h₂
  have hdisj := disjoint_of_mem_pendantDecompPaths_ne h₁ h₂ hne
  have step {A B : Finset V} {ia ib : ℕ} (hiaR : ia ∈ Finset.range (Fintype.card V + 1))
      (hia : 1 ≤ ia) (hib : ia ≤ ib) (hBmem : B ∈ pendantDecompPaths T)
      (hAi : A ∈ pendantDecompPathsAt T ia) (hB : IsPendantPath T (pendantDecompLevelH T ib) B)
      (hAB : Disjoint A B) {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hab : T.Adj a b) : False := by
    have hbnA : b ∈ pendantDecompLevelH T ia \ A := Finset.mem_sdiff.mpr
      ⟨pendantDecompLevelH_antitone_of_pos T hia hib (hB.subset hb),
        Finset.disjoint_right.mp hAB hb⟩
    cases ia with
    | zero => omega
    | succ k =>
      rw [pendantDecompPathsAt_succ, mem_repairedPendantPathsStep] at hAi
      have hbQ : b ∈ pendantAttachVerts T :=
        Finset.mem_biUnion.mpr ⟨k + 1, hiaR, hAi.2 a ha b hbnA hab⟩
      have hbP : b ∈ pendantDecompVerts T := by
        rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths]
        exact Finset.mem_biUnion.mpr ⟨B, hBmem, hb⟩
      exact Finset.disjoint_left.mp (disjoint_pendantDecompVerts_pendantAttachVerts T) hbP hbQ
  rcases le_total i₁ i₂ with hle | hle
  · exact step hi₁R hi₁ hle h₂ hCi₁ hP₂ hdisj hc₁ hc₂ hadj
  · exact step hi₂R hi₂ hle h₁ hCi₂ hP₁ hdisj.symm hc₂ hc₁ hadj.symm

private lemma walk_induce_pendantDecompVerts_stays_in_component {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] {C : Finset V}
    (hC : C ∈ pendantDecompPaths T) {a b : (pendantDecompVerts T : Set V)}
    (w : (T.induce (pendantDecompVerts T : Set V)).Walk a b) (ha : a.1 ∈ C) : b.1 ∈ C := by
  induction w with
  | nil => exact ha
  | @cons u v z huv r ih =>
    apply ih
    have hvP : v.1 ∈ (pendantDecompPaths T).biUnion id := by
      simpa [pendantDecompVerts_eq_biUnion_pendantDecompPaths] using v.2
    obtain ⟨C', hC', hvC'⟩ := Finset.mem_biUnion.mp hvP
    exact if heq : C = C' then heq ▸ hvC' else
      absurd huv (not_adj_of_mem_pendantDecompPaths_ne hC hC' heq ha hvC')

/-- `dFunc T (pendantDecompVerts T) = |pendantDecompVerts T| + |pendantDecompPaths T|`. -/
theorem dFunc_pendantDecompVerts {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] :
    dFunc T (pendantDecompVerts T) =
      (pendantDecompVerts T).card + (pendantDecompPaths T).card := by
  classical
  rw [dFunc_def]; congr 1
  let G := T.induce (pendantDecompVerts T : Set V)
  let rep (C : (pendantDecompPaths T : Set (Finset V))) : V :=
    (mem_pendantDecompPaths_nonempty C.2).choose
  have hrep_mem (C : (pendantDecompPaths T : Set (Finset V))) : rep C ∈ C.1 :=
    (mem_pendantDecompPaths_nonempty C.2).choose_spec
  have hrep_vert (C : (pendantDecompPaths T : Set (Finset V))) :
      rep C ∈ pendantDecompVerts T := by
    rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths]
    exact Finset.mem_biUnion.mpr ⟨C.1, C.2, hrep_mem C⟩
  let f (C : (pendantDecompPaths T : Set (Finset V))) : G.ConnectedComponent :=
    G.connectedComponentMk ⟨rep C, hrep_vert C⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun C₁ C₂ heq ↦ ?_, fun K ↦ ?_⟩
    · obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp heq
      have hmem := walk_induce_pendantDecompVerts_stays_in_component C₁.2 w (hrep_mem C₁)
      by_contra hne
      exact Finset.disjoint_left.mp
        (disjoint_of_mem_pendantDecompPaths_ne C₁.2 C₂.2 (fun h ↦ hne (Subtype.ext h)))
        hmem (hrep_mem C₂)
    · obtain ⟨v, hvK⟩ := K.exists_rep
      have hvP : v.1 ∈ (pendantDecompPaths T).biUnion id := by
        simpa [pendantDecompVerts_eq_biUnion_pendantDecompPaths] using v.2
      obtain ⟨C, hC, hvC⟩ := Finset.mem_biUnion.mp hvP
      obtain ⟨w⟩ :=
        mem_pendantDecompPaths_connected hC ⟨rep ⟨C, hC⟩, hrep_mem ⟨C, hC⟩⟩ ⟨v.1, hvC⟩
      let emb : (T.induce (C : Set V)) →g G :=
        ⟨fun z ↦ ⟨z.1, by
          rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths]
          exact Finset.mem_biUnion.mpr ⟨C, hC, z.2⟩⟩, fun hab ↦ hab⟩
      refine ⟨⟨C, hC⟩, (SimpleGraph.ConnectedComponent.sound ⟨w.map emb⟩).trans hvK⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card]
  convert Fintype.card_coe (pendantDecompPaths T)

private lemma degree_pendantDecompVerts_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] {p : V} (hp : p ∈ pendantDecompVerts T) :
    (pendantDecompVerts T |>.filter (T.Adj p)).card ≤ 2 := by
  have hp' := hp; rw [pendantDecompVerts_eq_biUnion_pendantDecompPaths, Finset.mem_biUnion] at hp'
  obtain ⟨C, hC, hpC⟩ := hp'; obtain ⟨i, _, hi, _, hP⟩ := mem_pendantDecompPaths_isPendantPath hC
  have hsub : (pendantDecompVerts T |>.filter (T.Adj p)) ⊆
      ((pendantDecompLevelH T i).filter (T.Adj p)) := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢; obtain ⟨hwP, hadj⟩ := hw
    have hwP' : w ∈ (pendantDecompPaths T).biUnion id := by
      rwa [← pendantDecompVerts_eq_biUnion_pendantDecompPaths]
    obtain ⟨C', hC', hwC'⟩ := Finset.mem_biUnion.mp hwP'
    have hCC' : C = C' := by
      by_contra hne; exact absurd hadj (not_adj_of_mem_pendantDecompPaths_ne hC hC' hne hpC hwC')
    exact ⟨hP.subset (hCC' ▸ hwC'), hadj⟩
  have hle := hP.degree_le_two hpC; rw [induce_degree_eq_card_filter (hP.subset hpC)] at hle
  exact (Finset.card_le_card hsub).trans hle

/-- Upper bound for `dFunc` (`main.tex` Proposition 3.4): for every subset `U` of an acyclic
graph `T`, `dFunc T U ≤ |pendantDecompVerts T| + |pendantDecompPaths T|`. -/
theorem dFunc_le_pendantDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) (U : Finset V) :
    dFunc T U ≤ (pendantDecompVerts T).card + (pendantDecompPaths T).card := by
  classical
  let Pall := pendantDecompVerts T; let Qall := pendantAttachVerts T
  let A := U ∩ Pall; let P := Pall \ U; let Q := U ∩ Qall
  have hdisjPQ_all : Disjoint Pall Qall := disjoint_pendantDecompVerts_pendantAttachVerts T
  have hunionPQ_all : Pall ∪ Qall = Finset.univ := pendantDecompVerts_union_pendantAttachVerts hT
  have hdisjAP : Disjoint A P := Finset.disjoint_left.mpr fun _ hvA hvP ↦
    (Finset.mem_sdiff.mp hvP).2 (Finset.mem_inter.mp hvA).1
  have hunionAP : A ∪ P = Pall := by
    ext v; simp only [A, P, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisjAQ : Disjoint A Q :=
    (hdisjPQ_all.mono_left Finset.inter_subset_right).mono_right Finset.inter_subset_right
  have hunionAQ : A ∪ Q = U := by
    ext v; simp only [A, Q, Finset.mem_union, Finset.mem_inter]
    have hv : v ∈ Pall ∨ v ∈ Qall := by
      rw [← Finset.mem_union, hunionPQ_all]; exact Finset.mem_univ v
    tauto
  have hcardPall : Pall.card = A.card + P.card := by
    rw [← hunionAP, Finset.card_union_of_disjoint hdisjAP]
  have hcardU : U.card = A.card + Q.card := by
    rw [← hunionAQ, Finset.card_union_of_disjoint hdisjAQ]
  have hEPall := card_edgeFinset_induce_union T hdisjAP; rw [hunionAP] at hEPall
  have hEU := card_edgeFinset_induce_union T hdisjAQ; rw [hunionAQ] at hEU
  let P₂ := P.filter fun p ↦ (Pall.filter (T.Adj p)).card ≤ 1
  let P₁ := P \ P₂; have hP₂sub : P₂ ⊆ P := Finset.filter_subset _ _
  have hcardP : P.card = P₁.card + P₂.card := (Finset.card_sdiff_add_card_eq_card hP₂sub).symm
  have hsum_deg_P : ∑ p ∈ P, (Pall.filter (T.Adj p)).card =
      ((A ×ˢ P).filter fun p ↦ T.Adj p.1 p.2).card +
        2 * (T.induce (P : Set V)).edgeFinset.card := by
    have h1 (p : V) : (Pall.filter (T.Adj p)).card =
        (A.filter (T.Adj p)).card + (P.filter (T.Adj p)).card := by
      rw [← hunionAP, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjAP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [Finset.sum_congr rfl fun p _ ↦ h1 p, Finset.sum_add_distrib, ← filterProd_card_eq_sum,
      crossEdges_card_comm P A, ← twice_card_edgeFinset_induce T P]
  have hsum_deg_P_le : ∑ p ∈ P, (Pall.filter (T.Adj p)).card ≤ 2 * P₁.card + P₂.card := by
    rw [← Finset.sum_sdiff hP₂sub]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ p ∈ P₁, (Pall.filter (T.Adj p)).card ≤ ∑ _p ∈ P₁, 2 := Finset.sum_le_sum fun p hp ↦
            degree_pendantDecompVerts_le_two (Finset.mem_sdiff.mp (Finset.sdiff_subset hp)).1
        _ = 2 * P₁.card := by simp [mul_comm]
    · calc ∑ p ∈ P₂, (Pall.filter (T.Adj p)).card ≤ ∑ _p ∈ P₂, 1 :=
            Finset.sum_le_sum fun p hp ↦ (Finset.mem_filter.mp hp).2
        _ = P₂.card := by simp
  have hpiece1 : ((A ×ˢ P).filter fun p ↦ T.Adj p.1 p.2).card +
      (T.induce (P : Set V)).edgeFinset.card + P₂.card ≤ 2 * P.card := by omega
  let levelP (p : V) : ℕ := if h : ∃ i, p ∈ pendantDecompVertsAt T i then Nat.find h else 0
  let levelQ (q : V) : ℕ := if h : ∃ i, q ∈ pendantAttachAt T i then Nat.find h else 0
  have hlevelP_eq {p : V} {i : ℕ} (hp : p ∈ pendantDecompVertsAt T i) : levelP p = i := by
    have hex : ∃ k, p ∈ pendantDecompVertsAt T k := ⟨i, hp⟩
    dsimp only [levelP]; simp only [hex, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex hp) (not_lt.mp fun hlt ↦ Finset.disjoint_left.mp
      (disjoint_at_different_levels T hlt) (Finset.mem_union_left _ (Nat.find_spec hex))
      (Finset.mem_union_left _ hp))
  have hlevelQ_eq {q : V} {i : ℕ} (hq : q ∈ pendantAttachAt T i) : levelQ q = i := by
    have hex : ∃ k, q ∈ pendantAttachAt T k := ⟨i, hq⟩
    dsimp only [levelQ]; simp only [hex, ↓reduceDIte]
    refine le_antisymm (Nat.find_min' hex hq) (not_lt.mp fun hlt ↦ Finset.disjoint_left.mp
      (disjoint_at_different_levels T hlt) (Finset.mem_union_right _ (Nat.find_spec hex))
      (Finset.mem_union_right _ hq))
  have hnot_lt {p q : V} (hp : p ∈ Pall) (hq : q ∈ Qall) (hadj : T.Adj p q) :
      ¬levelP p < levelQ q := fun hlt ↦ by
    obtain ⟨ip, hip⟩ := (mem_pendantDecompVerts_iff hT).mp hp
    obtain ⟨iq, hiq⟩ := (mem_pendantAttachVerts_iff hT).mp hq
    rw [hlevelP_eq hip, hlevelQ_eq hiq] at hlt
    cases ip with
    | zero => simp at hip
    | succ kp => cases iq with
      | zero => simp at hiq
      | succ kq =>
        rw [pendantDecompVertsAt_succ, pendantDecompPathsAt_succ, Finset.mem_biUnion] at hip
        obtain ⟨C, hC, hpC⟩ := hip
        have hqH := pendantDecompLevelH_antitone_of_pos T (i := kp + 1) (j := kq + 1)
          (Nat.succ_pos _) (Nat.le_of_lt hlt) (pendantAttachAt_subset_levelH T (kq + 1) hiq)
        have hqnC : q ∈ pendantDecompLevelH T (kp + 1) \ C := Finset.mem_sdiff.mpr ⟨hqH, fun hqC ↦
          Finset.disjoint_left.mp (disjoint_at_different_levels T hlt)
            (Finset.mem_union_left _ (by
              rw [pendantDecompVertsAt_succ, pendantDecompPathsAt_succ]
              exact Finset.mem_biUnion.mpr ⟨C, hC, hqC⟩))
            (Finset.mem_union_right _ hiq)⟩
        exact Finset.disjoint_left.mp (disjoint_at_different_levels T hlt)
          (Finset.mem_union_right _ ((mem_repairedPendantPathsStep.mp hC).2 p hpC q hqnC hadj))
          (Finset.mem_union_right _ hiq)
  let dGt (q : V) : ℕ := (Pall.filter fun p ↦ T.Adj q p ∧ levelQ q < levelP p).card
  have hq_deg_ge {q : V} (hqQ : q ∈ Q) : 2 + dGt q ≤ (Pall.filter (T.Adj q)).card := by
    obtain ⟨iq, hiq⟩ := (mem_pendantAttachVerts_iff hT).mp (Finset.mem_inter.mp hqQ).2
    have hlevq : levelQ q = iq := hlevelQ_eq hiq
    cases iq with
    | zero => simp at hiq
    | succ kq =>
      rw [pendantAttachAt_succ, mem_repairedAttachStep] at hiq
      have hsub_eq : (((pendantPathsFinset T (pendantDecompLevelH T (kq + 1))).biUnion id).filter
          (T.Adj q)) ⊆ (Pall.filter fun p ↦ T.Adj q p ∧ levelP p = levelQ q) := by
        intro p hp; rw [Finset.mem_filter, Finset.mem_biUnion] at hp
        obtain ⟨⟨C, hC, hpC⟩, hadj⟩ := hp
        have hCstep := mem_repairedPendantPathsStep_of_adj_repairedAttachStep hT
          (mem_pendantPathsFinset.mp hC) hpC (mem_repairedAttachStep.mpr hiq) hadj.symm
        have hp_at : p ∈ pendantDecompVertsAt T (kq + 1) := by
          rw [pendantDecompVertsAt_succ, pendantDecompPathsAt_succ]
          exact Finset.mem_biUnion.mpr ⟨C, hCstep, hpC⟩
        exact Finset.mem_filter.mpr ⟨(mem_pendantDecompVerts_iff hT).mpr ⟨kq + 1, hp_at⟩,
          hadj, (hlevelP_eq hp_at).trans hlevq.symm⟩
      have hge2 := hiq.2.2.trans (Finset.card_le_card hsub_eq)
      have hdisj_q : Disjoint (Pall.filter fun p ↦ T.Adj q p ∧ levelP p = levelQ q)
          (Pall.filter fun p ↦ T.Adj q p ∧ levelQ q < levelP p) := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have h1' := (Finset.mem_filter.mp h1).2.2; have h2' := (Finset.mem_filter.mp h2).2.2; omega
      have hcard_un :
          ((Pall.filter fun p ↦ T.Adj q p ∧ levelP p = levelQ q) ∪
            (Pall.filter fun p ↦ T.Adj q p ∧ levelQ q < levelP p)).card ≤
            (Pall.filter (T.Adj q)).card :=
        Finset.card_le_card (Finset.union_subset
          (fun _ hp ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩)
          (fun _ hp ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩))
      rw [Finset.card_union_of_disjoint hdisj_q] at hcard_un; dsimp only [dGt]; omega
  have hsum_q_ge : 2 * Q.card + ∑ q ∈ Q, dGt q ≤
      ((Q ×ˢ Pall).filter fun p ↦ T.Adj p.1 p.2).card := by
    rw [filterProd_card_eq_sum]
    calc 2 * Q.card + ∑ q ∈ Q, dGt q = (∑ _q ∈ Q, 2) + ∑ q ∈ Q, dGt q := by simp [mul_comm]
      _ = ∑ q ∈ Q, (2 + dGt q) := Finset.sum_add_distrib.symm
      _ ≤ ∑ q ∈ Q, (Pall.filter (T.Adj q)).card := Finset.sum_le_sum fun q hq ↦ hq_deg_ge hq
  let eEq := (P ×ˢ Q).filter fun pq ↦ T.Adj pq.1 pq.2 ∧ levelQ pq.2 = levelP pq.1
  let eLt := (P ×ˢ Q).filter fun pq ↦ T.Adj pq.1 pq.2 ∧ levelQ pq.2 < levelP pq.1
  have hePQ_split : ((P ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2).card ≤ eEq.card + eLt.card := by
    refine (Finset.card_le_card fun pq hpq ↦ ?_).trans (Finset.card_union_le _ _)
    rw [Finset.mem_filter, Finset.mem_product] at hpq
    have hnot := hnot_lt (Finset.mem_sdiff.mp hpq.1.1).1 (Finset.mem_inter.mp hpq.1.2).2 hpq.2
    rw [Finset.mem_union]
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hlt | heq
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpq.1, hpq.2, hlt⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hpq.1, hpq.2, heq⟩)
  have heLt_le : eLt.card ≤ ∑ q ∈ Q, dGt q := by
    rw [← (filterProd_card_eq_sum Q Pall (fun q p ↦ T.Adj q p ∧ levelQ q < levelP p))]
    refine Finset.card_le_card_of_injOn (fun pq ↦ (pq.2, pq.1))
      (fun pq hpq ↦ by
        simp only [eLt, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq ⊢
        exact ⟨⟨hpq.1.2, (Finset.mem_sdiff.mp hpq.1.1).1⟩, hpq.2.1.symm, hpq.2.2⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
  have hpath_of_eq {p q : V} (hp : p ∈ Pall) (hq : q ∈ Qall) (hadj : T.Adj p q)
      (hlev : levelQ q = levelP p) :
      ∃ (kp : ℕ) (C : Finset V), C ∈ pendantDecompPathsAt T (kp + 1) ∧ p ∈ C ∧
        q ∈ pendantDecompLevelH T (kp + 1) \ C ∧ q ∈ pendantAttachAt T (kp + 1) := by
    obtain ⟨ip, hip⟩ := (mem_pendantDecompVerts_iff hT).mp hp
    obtain ⟨iq, hiq⟩ := (mem_pendantAttachVerts_iff hT).mp hq
    have hipq : ip = iq := by rw [← hlevelP_eq hip, ← hlevelQ_eq hiq, hlev]
    subst hipq
    cases ip with
    | zero => simp at hip
    | succ kp =>
      rw [pendantDecompVertsAt_succ, Finset.mem_biUnion] at hip; obtain ⟨C, hC, hpC⟩ := hip
      exact ⟨kp, C, hC, hpC, Finset.mem_sdiff.mpr ⟨pendantAttachAt_subset_levelH T (kp + 1) hiq,
        fun hqC ↦ Finset.disjoint_left.mp disjoint_repairedPendantVertsStep_repairedAttachStep
          (Finset.mem_biUnion.mpr ⟨C, hC, hqC⟩) hiq⟩, hiq⟩
  have heEq_le : eEq.card ≤ P₂.card := by
    refine Finset.card_le_card_of_injOn (fun pq ↦ pq.1) (fun pq hpq ↦ ?_)
      (fun pq₁ hpq₁ pq₂ hpq₂ heq ↦ ?_)
    · simp only [eEq, P₂, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq ⊢
      obtain ⟨⟨hpP, hqQ⟩, hadj, hlev⟩ := hpq
      obtain ⟨kp, C, hC, hpC, hqH, _⟩ :=
        hpath_of_eq (Finset.mem_sdiff.mp hpP).1 (Finset.mem_inter.mp hqQ).2 hadj hlev
      have hdeg1 :=
        (mem_repairedPendantPathsStep.mp hC).1.degree_induce_le_one_of_adj_sdiff hpC hqH hadj
      rw [induce_degree_eq_card_filter hpC] at hdeg1
      refine ⟨hpP, le_trans (Finset.card_le_card fun w hw ↦ ?_) hdeg1⟩
      rw [Finset.mem_filter] at hw ⊢
      have hw' : w ∈ (pendantDecompPaths T).biUnion id := by
        rw [← pendantDecompVerts_eq_biUnion_pendantDecompPaths]; exact hw.1
      obtain ⟨C', hC', hwC'⟩ := Finset.mem_biUnion.mp hw'
      have hCC' : C = C' := by
        by_contra hne; exact absurd hw.2 (not_adj_of_mem_pendantDecompPaths_ne
          ((mem_pendantDecompPaths_iff hT).mpr ⟨kp + 1, hC⟩) hC' hne hpC hwC')
      exact ⟨hCC' ▸ hwC', hw.2⟩
    · simp only [eEq, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hpq₁ hpq₂
      dsimp only at heq
      obtain ⟨kp₁, C₁, hC₁, hpC₁, hq₁H, _⟩ := hpath_of_eq
        (Finset.mem_sdiff.mp hpq₁.1.1).1 (Finset.mem_inter.mp hpq₁.1.2).2 hpq₁.2.1 hpq₁.2.2
      obtain ⟨kp₂, C₂, hC₂, hpC₂, hq₂H, _⟩ := hpath_of_eq
        (Finset.mem_sdiff.mp hpq₂.1.1).1 (Finset.mem_inter.mp hpq₂.1.2).2 hpq₂.2.1 hpq₂.2.2
      have hCeq : C₁ = C₂ := by
        by_contra hne; exact Finset.disjoint_left.mp (disjoint_of_mem_pendantDecompPaths_ne
          ((mem_pendantDecompPaths_iff hT).mpr ⟨kp₁ + 1, hC₁⟩)
          ((mem_pendantDecompPaths_iff hT).mpr ⟨kp₂ + 1, hC₂⟩) hne) hpC₁ (heq ▸ hpC₂)
      have hkeq : kp₁ = kp₂ := by
        by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Finset.disjoint_left.mp
            (disjoint_at_different_levels T (i := kp₁ + 1) (j := kp₂ + 1) (by omega))
            (Finset.mem_union_left _
              (by rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨C₁, hC₁, hpC₁⟩))
            (Finset.mem_union_left _ (by
              rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨C₂, hC₂, heq ▸ hpC₂⟩))
        · exact Finset.disjoint_left.mp
            (disjoint_at_different_levels T (i := kp₂ + 1) (j := kp₁ + 1) (by omega))
            (Finset.mem_union_left _ (by
              rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨C₂, hC₂, heq ▸ hpC₂⟩))
            (Finset.mem_union_left _
              (by rw [pendantDecompVertsAt_succ]; exact Finset.mem_biUnion.mpr ⟨C₁, hC₁, hpC₁⟩))
      subst hkeq hCeq
      exact Prod.ext heq ((mem_repairedPendantPathsStep.mp hC₁).1.unique_exit_edge hT
        hpC₁ hpC₁ hq₁H hq₂H hpq₁.2.1 (heq ▸ hpq₂.2.1)).2
  have heQ_Pall : ((Q ×ˢ Pall).filter fun p ↦ T.Adj p.1 p.2).card =
      ((A ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2).card +
        ((P ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2).card := by
    rw [crossEdges_card_comm Q Pall, ← hunionAP]
    have hsplit : ((A ∪ P) ×ˢ Q).filter (fun p ↦ T.Adj p.1 p.2) =
        ((A ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2) ∪ ((P ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2) := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union]; tauto
    have hdisj : Disjoint ((A ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2)
        ((P ×ˢ Q).filter fun p ↦ T.Adj p.1 p.2) := by
      rw [Finset.disjoint_left]; intro ⟨x, y⟩ hx hy
      rw [Finset.mem_filter, Finset.mem_product] at hx hy
      exact Finset.disjoint_left.mp hdisjAP hx.1.1 hy.1.1
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
  have hdU := dFunc_add_card_edgeFinset hT U
  have hdPall := dFunc_add_card_edgeFinset hT Pall
  rw [dFunc_pendantDecompVerts T] at hdPall; omega

/-- **Main Dimension Formula (`main.tex` Proposition 3.4)**: for any finite acyclic graph `T`,
`Finset.univ.sup (dFunc T) = |pendantDecompVerts T| + |pendantDecompPaths T|`. -/
theorem sup_dFunc_eq_card_pendantDecomp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    Finset.univ.sup (dFunc T) =
      (pendantDecompVerts T).card + (pendantDecompPaths T).card :=
  le_antisymm (Finset.sup_le fun U _ ↦ dFunc_le_pendantDecomp hT U)
    (by rw [← dFunc_pendantDecompVerts T]; exact Finset.le_sup (Finset.mem_univ _))

end RepairedDecomposition

end Papers.arxiv_2305_18587
