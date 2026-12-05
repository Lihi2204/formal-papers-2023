module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza
   Gilani, "Generalized T-Edge Distance-Balanced Graphs", arXiv:2312.14863 (v1),
   https://arxiv.org/abs/2312.14863. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14863.Defs

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Complete Bipartite Graphs, Diameter-2 Bipartite Graphs, and Edge-Szeged Index

This module formalizes Section 2 of Aliannejadi, Alaeiyan, and Gilani
(*Generalized $t$-Edge Distance-Balanced Graphs*, `arXiv:2312.14863v1`) under standard Lean
axioms, covering complete bipartite graphs, diameter-$2$ bipartite generalized $t$-edge
distance-balanced graphs, and edge-Szeged index identities, together with repaired statements and
explicit counterexamples where the preprint's formulas differ by an offset or overclaim
equivalence.

## Main declarations

* `Papers.arxiv_2312_14863.isNicelyGenEdgeDistBalanced_completeBipartiteGraph_repaired`,
  `Papers.arxiv_2312_14863.isGenEdgeDistBalanced_completeBipartiteGraph_repaired`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_completeBipartiteGraph_mul`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_completeBipartiteGraph_two_four`: repaired
  complete bipartite family `K_{n, t(n-1)+1}` and refutation of the `K_{n, tn}` claim.
* `Papers.arxiv_2312_14863.isBipartite_diam_two_exists_iso_completeBipartiteGraph`,
  `Papers.arxiv_2312_14863.degree_sub_one_eq_mul_of_isBipartite_diam_two`,
  `Papers.arxiv_2312_14863.exists_bipartite_diam_two_isGenEdgeDistBalanced_degree_ne_mul`,
  `Papers.arxiv_2312_14863.isBipartite_diam_two_isGenEdgeDistBalanced_iff`,
  `Papers.arxiv_2312_14863.exists_bipartite_diam_two_isGenEdgeDistBalanced_not_iso_mul`:
  diameter-$2$ bipartite classification, repaired degree relation `deg(a) - 1 = t * (deg(b) - 1)`,
  and `K_{2,3}` counterexamples.
* `Papers.arxiv_2312_14863.mul_sq_edgeSzegedIndex_of_isGenEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.edgeSzegedIndex_completeBipartiteGraph`,
  `Papers.arxiv_2312_14863.edgeSzegedIndex_completeBipartiteGraph_repaired`,
  `Papers.arxiv_2312_14863.four_mul_edgeSzegedIndex_iff_isEdgeDistBalanced`,
  `Papers.arxiv_2312_14863.not_edgeSzegedIndex_prop_two_four_k23`,
  `Papers.arxiv_2312_14863.counterexampleGraph`,
  `Papers.arxiv_2312_14863.connected_counterexampleGraph`,
  `Papers.arxiv_2312_14863.isBipartite_counterexampleGraph`,
  `Papers.arxiv_2312_14863.edgeSzegedIndex_counterexampleGraph`,
  `Papers.arxiv_2312_14863.not_isGenEdgeDistBalanced_counterexampleGraph`,
  `Papers.arxiv_2312_14863.exists_bipartite_not_isGenEdgeDistBalanced_with_prop_two_four_rhs`:
  general edge-Szeged identity for `Gt-EDB` graphs, exact `K_{n, t(n-1)+1}` formula, sharp `t = 1`
  `EDB` characterization, and counterexamples to both directions of the stated formula.

## Source correspondence

Formalizes Section 2 of `template.tex` (`arXiv:2312.14863v1`):

* Example 2.1: `isNicelyGenEdgeDistBalanced_completeBipartiteGraph_repaired`,
  `isGenEdgeDistBalanced_completeBipartiteGraph_repaired`,
  `not_isGenEdgeDistBalanced_completeBipartiteGraph_mul`,
  `not_isGenEdgeDistBalanced_completeBipartiteGraph_two_four`.
* Proposition 2.2: `isBipartite_diam_two_exists_iso_completeBipartiteGraph`,
  `degree_sub_one_eq_mul_of_isBipartite_diam_two`,
  `exists_bipartite_diam_two_isGenEdgeDistBalanced_degree_ne_mul`.
* Lemma 2.3: `isBipartite_diam_two_isGenEdgeDistBalanced_iff`,
  `exists_bipartite_diam_two_isGenEdgeDistBalanced_not_iso_mul`.
* Proposition 2.4: `mul_sq_edgeSzegedIndex_of_isGenEdgeDistBalanced`,
  `edgeSzegedIndex_completeBipartiteGraph`, `edgeSzegedIndex_completeBipartiteGraph_repaired`,
  `four_mul_edgeSzegedIndex_iff_isEdgeDistBalanced`, `not_edgeSzegedIndex_prop_two_four_k23`,
  `counterexampleGraph`, `connected_counterexampleGraph`, `isBipartite_counterexampleGraph`,
  `edgeSzegedIndex_counterexampleGraph`, `not_isGenEdgeDistBalanced_counterexampleGraph`,
  `exists_bipartite_not_isGenEdgeDistBalanced_with_prop_two_four_rhs`.

See `README.md#formalization-notes` for full details on the four Section 2 discrepancies in
`arXiv:2312.14863v1`: (1) Example 2.1 (`K_{n, t(n-1)+1}` vs `K_{n, tn}`), (2) Proposition 2.2
(`deg(a) - 1 = t(deg(b) - 1)` vs `deg(a) = t deg(b)`), (3) Lemma 2.3 (`K_{n, t(n-1)+1}`
classification), and (4) Proposition 2.4 (`(t + 1)^2 S_{z_e}(G) = t \sum (|E(G)| - m_0(e))^2` and
counterexamples `K_{2,3}` and `counterexampleGraph`).
-/

public section

namespace Papers.arxiv_2312_14863

open SimpleGraph

/-! ### 1. Complete bipartite graphs -/

section CompleteBipartite

/-- For `2 ≤ n`, the complete bipartite graph `K_{n, t(n-1)+1}` is nicely generalized `t`-edge
distance-balanced for every `t : ℕ`. -/
theorem isNicelyGenEdgeDistBalanced_completeBipartiteGraph_repaired {n t : ℕ} (hn : 2 ≤ n) :
    IsNicelyGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * (n - 1) + 1))) t :=
  isNicelyGenEdgeDistBalanced_completeBipartiteGraph
    (α := Fin n) (β := Fin (t * (n - 1) + 1)) (by simp; omega) (by simp)

/-- For `2 ≤ n`, the complete bipartite graph `K_{n, t(n-1)+1}` is generalized `t`-edge
distance-balanced for every `t : ℕ`. -/
theorem isGenEdgeDistBalanced_completeBipartiteGraph_repaired {n t : ℕ} (hn : 2 ≤ n) :
    IsGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * (n - 1) + 1))) t :=
  (isNicelyGenEdgeDistBalanced_completeBipartiteGraph_repaired hn).isGenEdgeDistBalanced

/-- For all `1 ≤ n` and `1 < t`, the complete bipartite graph `K_{n, tn}` is not generalized
`t`-edge distance-balanced. -/
theorem not_isGenEdgeDistBalanced_completeBipartiteGraph_mul {n t : ℕ}
    (hn : 1 ≤ n) (ht : 1 < t) :
    ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin n) (Fin (t * n))) t := by
  intro h
  have htn : 1 ≤ t * n := Nat.mul_pos (by omega) hn
  have hadj : (completeBipartiteGraph (Fin n) (Fin (t * n))).Adj (.inl ⟨0, hn⟩) (.inr ⟨0, htn⟩) :=
    by simp
  rcases (isGenEdgeDistBalanced_def _ _).mp h hadj with h1 | h2
  · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at h1
    zify [hn, htn] at h1; nlinarith
  · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at h2
    zify [hn, htn] at h2; nlinarith

/-- Concrete counterexample: `K_{2, 4}` is not generalized `2`-edge distance-balanced. -/
theorem not_isGenEdgeDistBalanced_completeBipartiteGraph_two_four :
    ¬ IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 4)) 2 :=
  not_isGenEdgeDistBalanced_completeBipartiteGraph_mul (n := 2) (t := 2) (by decide) (by decide)

end CompleteBipartite

/-! ### 2. Bipartite diameter-2 classification and degree relation -/

section BipartiteDiamTwo

private def completeBipartiteGraphSwap (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' := by rintro (a | b) (a' | b') <;> simp

private lemma degree_completeBipartiteGraph_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (i : α) :
    (completeBipartiteGraph α β).degree (.inl i) = Fintype.card β := by
  classical
  have hnf : (completeBipartiteGraph α β).neighborFinset (.inl i) = Finset.univ.image .inr := by
    ext (a | b) <;> simp
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_univ]

private lemma degree_completeBipartiteGraph_inr {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (j : β) :
    (completeBipartiteGraph α β).degree (.inr j) = Fintype.card α := by
  classical
  have hnf : (completeBipartiteGraph α β).neighborFinset (.inr j) = Finset.univ.image .inl := by
    ext (a | b) <;> simp
  rw [← card_neighborFinset_eq_degree, hnf, Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_univ]

/-- Any finite connected bipartite graph of diameter `2` is isomorphic to a complete bipartite
graph `completeBipartiteGraph (Fin a) (Fin b)` with `1 ≤ a`, `1 ≤ b`, and `2 ≤ a ∨ 2 ≤ b`. -/
theorem isBipartite_diam_two_exists_iso_completeBipartiteGraph {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (hdiam : G.diam = 2) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ (2 ≤ a ∨ 2 ≤ b) ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨c₂⟩ := hbip
  let c : G.Coloring Bool :=
    Coloring.mk (fun v ↦ decide (c₂ v = 0)) fun {u v} huv ↦ by
      have hu := Fin.isLt (c₂ u); have hv := Fin.isLt (c₂ v); have hne : c₂ u ≠ c₂ v := c₂.valid huv
      simp only [ne_eq, decide_eq_decide, Fin.ext_iff] at hne ⊢; omega
  have hadj_iff : ∀ u v : V, G.Adj u v ↔ c u ≠ c v := fun u v ↦ ⟨c.valid, fun hne ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist u v
    have hdist_le : p.length ≤ 2 := by
      rw [hp, ← hdiam]; exact dist_le_diam (connected_iff_ediam_ne_top.mp hconn)
    have hodd : Odd p.length := by
      rw [c.odd_length_iff_not_congr p]; cases hu : c u <;> cases hv : c v <;> simp_all
    have hlen1 : p.length = 1 := by rcases Nat.odd_iff.mp hodd with hmod; omega
    exact dist_eq_one_iff_adj.mp (hp.symm.trans hlen1)⟩
  let A : Set V := {v | c v = false}
  let B : Set V := {v | c v = true}
  let eqv : V ≃ A ⊕ B :=
    { toFun := fun v ↦ if hv : c v = false then .inl ⟨v, hv⟩
        else .inr ⟨v, Bool.eq_true_of_not_eq_false hv⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases hv : c v = false <;> simp [hv]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [show c v = false from hv]
        · simp [show c v ≠ false by simp [show c v = true from hv]] }
  let isoAB : G ≃g completeBipartiteGraph A B :=
    { toEquiv := eqv
      map_rel_iff' := fun {u v} ↦ by
        simp only [eqv, Equiv.coe_fn_mk, completeBipartiteGraph_adj]
        by_cases hu : c u = false <;> by_cases hv : c v = false <;> simp [hu, hv, hadj_iff] }
  let a := Nat.card A
  let b := Nat.card B
  let f : G ≃g completeBipartiteGraph (Fin a) (Fin b) :=
    isoAB.trans (completeBipartiteGraphCongr (Finite.equivFin A) (Finite.equivFin B))
  have ha : 1 ≤ a := by
    by_contra ha0
    have ha' : a = 0 := by omega
    have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ by
      have hadjf := f.map_adj_iff.mpr huv
      rcases hfu : f u with i | j <;> rcases hfv : f v with i' | j' <;> rw [hfu, hfv] at hadjf
      · simp at hadjf
      · exact Fin.elim0 (ha' ▸ i)
      · exact Fin.elim0 (ha' ▸ i')
      · simp at hadjf
    rw [hbot, diam_bot] at hdiam; omega
  have hb : 1 ≤ b := by
    by_contra hb0
    have hb' : b = 0 := by omega
    have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v huv ↦ by
      have hadjf := f.map_adj_iff.mpr huv
      rcases hfu : f u with i | j <;> rcases hfv : f v with i' | j' <;> rw [hfu, hfv] at hadjf
      · simp at hadjf
      · exact Fin.elim0 (hb' ▸ j')
      · exact Fin.elim0 (hb' ▸ j)
      · simp at hadjf
    rw [hbot, diam_bot] at hdiam; omega
  have h2 : 2 ≤ a ∨ 2 ≤ b := by
    by_contra hnot
    have ha1 : a = 1 := by omega
    have hb1 : b = 1 := by omega
    have hed1 : G.ediam ≤ 1 := ediam_le_of_edist_le fun u v ↦ by
      by_cases huv : u = v
      · subst huv; simp
      · have hne : f u ≠ f v := f.injective.ne huv
        have hadjf : (completeBipartiteGraph (Fin a) (Fin b)).Adj (f u) (f v) := by
          rcases hu : f u with i | j <;> rcases hv : f v with i' | j'
          · exfalso; apply hne; rw [hu, hv]; exact congrArg Sum.inl (Fin.ext (by omega))
          · simp
          · simp
          · exfalso; apply hne; rw [hu, hv]; exact congrArg Sum.inr (Fin.ext (by omega))
        exact (edist_eq_one_iff_adj.mpr (f.map_adj_iff.mp hadjf)).le
    have hdiam_le : G.diam ≤ 1 := ENat.toNat_le_of_le_natCast hed1; omega
  exact ⟨a, b, ha, hb, h2, ⟨f⟩⟩

/-- In a finite connected bipartite graph of diameter `2` that is generalized `t`-edge
distance-balanced, any two adjacent vertices `a` and `b` satisfy
`G.degree a - 1 = t * (G.degree b - 1) ∨ G.degree b - 1 = t * (G.degree a - 1)`. -/
theorem degree_sub_one_eq_mul_of_isBipartite_diam_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) (hbip : G.IsBipartite)
    (hdiam : G.diam = 2) {t : ℕ} (hgedb : IsGenEdgeDistBalanced G t)
    {a b : V} (hab : G.Adj a b) :
    G.degree a - 1 = t * (G.degree b - 1) ∨ G.degree b - 1 = t * (G.degree a - 1) := by
  obtain ⟨m, k, -, -, -, ⟨f⟩⟩ :=
    isBipartite_diam_two_exists_iso_completeBipartiteGraph hconn hbip hdiam
  let K := completeBipartiteGraph (Fin m) (Fin k)
  let instK : DecidableRel K.Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft = true ∧ v.isRight = true ∨
      u.isRight = true ∧ v.isLeft = true))
  have hKgedb : IsGenEdgeDistBalanced K t := (isGenEdgeDistBalanced_iff_of_iso f t).mpr hgedb
  have hKadj : K.Adj (f a) (f b) := f.map_adj_iff.mpr hab
  rw [← f.degree_eq a, ← f.degree_eq b]
  rcases hfa : f a with i | j <;> rcases hfb : f b with i' | j'
  · simp [hfa, hfb, K] at hKadj
  · rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr,
      Fintype.card_fin, Fintype.card_fin]
    simpa [K, closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl] using
      (isGenEdgeDistBalanced_def _ _).mp hKgedb (by simp [K] : K.Adj (.inl i) (.inr j'))
  · rw [degree_completeBipartiteGraph_inr, degree_completeBipartiteGraph_inl,
      Fintype.card_fin, Fintype.card_fin]
    simpa [K, closerEdgeCard_completeBipartiteGraph_inl_inr,
      closerEdgeCard_completeBipartiteGraph_inr_inl] using
      (isGenEdgeDistBalanced_def _ _).mp hKgedb (by simp [K] : K.Adj (.inr j) (.inl i'))
  · simp [hfa, hfb, K] at hKadj

/-- Counterexample to the unshifted degree ratio `deg(a) = t * deg(b)`: there exist a finite
connected bipartite graph of diameter `2` that is generalized `2`-edge distance-balanced (namely
`completeBipartiteGraph (Fin 2) (Fin 3)`) and adjacent vertices whose degrees satisfy neither
`deg(a) = 2 * deg(b)` nor `deg(b) = 2 * deg(a)`. -/
theorem exists_bipartite_diam_two_isGenEdgeDistBalanced_degree_ne_mul :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsBipartite ∧ G.diam = 2 ∧ IsGenEdgeDistBalanced G 2 ∧
        ∃ a b : V, G.Adj a b ∧ G.degree a ≠ 2 * G.degree b ∧ G.degree b ≠ 2 * G.degree a := by
  let K := completeBipartiteGraph (Fin 2) (Fin 3)
  let instK : DecidableRel K.Adj := fun u v ↦
    inferInstanceAs (Decidable (u.isLeft = true ∧ v.isRight = true ∨
      u.isRight = true ∧ v.isLeft = true))
  refine ⟨Fin 2 ⊕ Fin 3, inferInstance, K, instK,
    connected_iff_ediam_ne_top.mpr
      (by rw [ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance)]; simp),
    IsBipartite.completeBipartiteGraph _ _,
    diam_completeBipartiteGraph_eq_two (Or.inl inferInstance),
    isGenEdgeDistBalanced_completeBipartite_fin_two_three,
    .inl 0, .inr 0, by simp [K], ?_, ?_⟩ <;>
    (rw [degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr]; decide)

/-- Repaired classification of diameter-`2` bipartite generalized `t`-edge distance-balanced
graphs for any `t : ℕ`: a finite connected bipartite graph of diameter `2` is generalized `t`-edge
distance-balanced if and only if it is isomorphic to `K_{n, t(n-1)+1}` for some `2 ≤ n`. -/
theorem isBipartite_diam_two_isGenEdgeDistBalanced_iff {V : Type*} [Finite V]
    {G : SimpleGraph V} (hconn : G.Connected) (hbip : G.IsBipartite) (hdiam : G.diam = 2)
    {t : ℕ} :
    IsGenEdgeDistBalanced G t ↔
      ∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g completeBipartiteGraph (Fin n) (Fin (t * (n - 1) + 1))) := by
  constructor
  · intro hgedb
    obtain ⟨a, b, ha, hb, h2, ⟨f⟩⟩ :=
      isBipartite_diam_two_exists_iso_completeBipartiteGraph hconn hbip hdiam
    let K := completeBipartiteGraph (Fin a) (Fin b)
    have hK : IsGenEdgeDistBalanced K t := (isGenEdgeDistBalanced_iff_of_iso f t).mpr hgedb
    have hadj : K.Adj (.inl ⟨0, ha⟩) (.inr ⟨0, hb⟩) := by simp [K]
    rcases (isGenEdgeDistBalanced_def _ _).mp hK hadj with h1 | h1
    · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
        closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at h1
      have ha2 : 2 ≤ a := by
        by_contra hna
        obtain rfl : a = 1 := by omega
        simp only [Nat.sub_self, mul_zero] at h1; omega
      obtain rfl : b = t * (a - 1) + 1 := by omega
      exact ⟨a, ha2, ⟨f⟩⟩
    · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
        closerEdgeCard_completeBipartiteGraph_inr_inl, Nat.card_fin, Nat.card_fin] at h1
      have hb2 : 2 ≤ b := by
        by_contra hnb
        obtain rfl : b = 1 := by omega
        simp only [Nat.sub_self, mul_zero] at h1; omega
      obtain rfl : a = t * (b - 1) + 1 := by omega
      exact ⟨b, hb2, ⟨f.trans (completeBipartiteGraphSwap _ _)⟩⟩
  · rintro ⟨n, hn, ⟨f⟩⟩
    exact (isGenEdgeDistBalanced_iff_of_iso f t).mp
      (isGenEdgeDistBalanced_completeBipartiteGraph_repaired hn)

/-- Counterexample to the `K_{n, tn}` classification: there exists a finite connected bipartite
graph of diameter `2` that is generalized `2`-edge distance-balanced (namely
`completeBipartiteGraph (Fin 2) (Fin 3)`) and is not isomorphic to `K_{n, 2n}` for any `n`. -/
theorem exists_bipartite_diam_two_isGenEdgeDistBalanced_not_iso_mul :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧ G.diam = 2 ∧ IsGenEdgeDistBalanced G 2 ∧
        ∀ n : ℕ, IsEmpty (G ≃g completeBipartiteGraph (Fin n) (Fin (2 * n))) := by
  refine ⟨Fin 2 ⊕ Fin 3, inferInstance, completeBipartiteGraph (Fin 2) (Fin 3),
    connected_iff_ediam_ne_top.mpr
      (by rw [ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance)]; simp),
    IsBipartite.completeBipartiteGraph _ _,
    diam_completeBipartiteGraph_eq_two (Or.inl inferInstance),
    isGenEdgeDistBalanced_completeBipartite_fin_two_three, fun n ↦ ⟨fun iso ↦ ?_⟩⟩
  have hcard := iso.card_eq
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard; omega

end BipartiteDiamTwo

/-! ### 3. Edge-Szeged index -/

section EdgeSzeged

/-- On any finite generalized `t`-edge distance-balanced graph `G`,
`(t + 1) ^ 2 * G.edgeSzegedIndex` equals `t` times the sum over all edges `e` of
`(Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2`. -/
theorem mul_sq_edgeSzegedIndex_of_isGenEdgeDistBalanced {V : Type*} [Finite V]
    {G : SimpleGraph V} {t : ℕ} (h : IsGenEdgeDistBalanced G t) :
    (t + 1) ^ 2 * G.edgeSzegedIndex = t * ∑ᶠ e : G.edgeSet, e.1.lift
      ⟨fun a b ↦ (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2,
        fun _ _ ↦ by dsimp only; rw [equidistEdgeCard_comm]⟩ := by
  have : Fintype G.edgeSet := Fintype.ofFinite _
  rw [edgeSzegedIndex_eq_sum, finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ ↦ ?_
  induction s using Sym2.ind with
  | _ a b =>
    rw [mem_edgeSet] at hs
    change (t + 1) ^ 2 * (G.closerEdgeCard a b * G.closerEdgeCard b a) =
      t * (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2
    have hpart := G.closerEdgeCard_add_add_equidistEdgeCard a b
    have hsub : Nat.card G.edgeSet - G.equidistEdgeCard a b =
        G.closerEdgeCard a b + G.closerEdgeCard b a := by omega
    rw [hsub]
    rcases (isGenEdgeDistBalanced_def _ _).mp h hs with h1 | h2
    · rw [h1]; ring
    · rw [h2]; ring

private lemma natCard_edgeSet_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β] :
    Nat.card (completeBipartiteGraph α β).edgeSet = Nat.card α * Nat.card β := by
  have h1 := encard_edgeSet_completeBipartiteGraph (W₁ := α) (W₂ := β)
  rw [ENat.card_eq_coe_natCard, ENat.card_eq_coe_natCard, ← Nat.cast_mul] at h1
  have hfin : (completeBipartiteGraph α β).edgeSet.Finite := Set.toFinite _
  rw [← hfin.cast_ncard_eq, Nat.cast_inj] at h1
  simpa [Set.ncard_coe_finset] using h1

/-- Exact edge-Szeged index of a finite complete bipartite graph `completeBipartiteGraph α β`:
`Nat.card α * Nat.card β * ((Nat.card α - 1) * (Nat.card β - 1))`. -/
theorem edgeSzegedIndex_completeBipartiteGraph (α β : Type*) [Finite α] [Finite β] :
    (completeBipartiteGraph α β).edgeSzegedIndex =
      Nat.card α * Nat.card β * ((Nat.card α - 1) * (Nat.card β - 1)) := by
  let K := completeBipartiteGraph α β
  have : Fintype K.edgeSet := Fintype.ofFinite _
  rw [edgeSzegedIndex_eq_sum]
  have hterm : ∀ e : K.edgeSet, e.1.lift
      ⟨fun a b ↦ K.closerEdgeCard a b * K.closerEdgeCard b a, fun _ _ ↦ mul_comm _ _⟩ =
      (Nat.card α - 1) * (Nat.card β - 1) := by
    rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      change K.closerEdgeCard u v * K.closerEdgeCard v u = (Nat.card α - 1) * (Nat.card β - 1)
      rcases u with i | j <;> rcases v with i' | j'
      · simp [K] at hs
      · rw [closerEdgeCard_completeBipartiteGraph_inl_inr,
          closerEdgeCard_completeBipartiteGraph_inr_inl]; ring
      · rw [closerEdgeCard_completeBipartiteGraph_inr_inl,
          closerEdgeCard_completeBipartiteGraph_inl_inr]
      · simp [K] at hs
  rw [Finset.sum_congr rfl fun e _ ↦ hterm e, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Nat.card_eq_fintype_card]
  dsimp [K]
  change Nat.card (completeBipartiteGraph α β).edgeSet * _ = _
  rw [natCard_edgeSet_completeBipartiteGraph]

/-- For any `n, t : ℕ`, the edge-Szeged index of `K_{n, t(n-1)+1}` equals
`t * n * (n - 1) ^ 2 * (t * (n - 1) + 1)`. -/
theorem edgeSzegedIndex_completeBipartiteGraph_repaired (n t : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin (t * (n - 1) + 1))).edgeSzegedIndex =
      t * n * (n - 1) ^ 2 * (t * (n - 1) + 1) := by
  rw [edgeSzegedIndex_completeBipartiteGraph, Nat.card_fin, Nat.card_fin]
  simp only [Nat.add_sub_cancel]; ring

/-- Sharp `t = 1` characterization: a finite simple graph `G` is edge distance-balanced if and
only if `4 * G.edgeSzegedIndex` equals the sum over all edges `e` of
`(Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2`. -/
theorem four_mul_edgeSzegedIndex_iff_isEdgeDistBalanced {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    (4 * G.edgeSzegedIndex = ∑ᶠ e : G.edgeSet, e.1.lift
      ⟨fun a b ↦ (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2,
        fun _ _ ↦ by dsimp only; rw [equidistEdgeCard_comm]⟩) ↔ G.IsEdgeDistBalanced := by
  constructor
  · intro heq
    have : Fintype G.edgeSet := Fintype.ofFinite _
    rw [edgeSzegedIndex_eq_sum, finsum_eq_sum_of_fintype, Finset.mul_sum] at heq
    have hle : ∀ e ∈ (Finset.univ : Finset G.edgeSet),
        4 * e.1.lift ⟨fun a b ↦ G.closerEdgeCard a b * G.closerEdgeCard b a,
          fun _ _ ↦ mul_comm _ _⟩ ≤
        e.1.lift ⟨fun a b ↦ (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2,
          fun _ _ ↦ by dsimp only; rw [equidistEdgeCard_comm]⟩ := by
      rintro ⟨s, hs⟩ _
      induction s using Sym2.ind with
      | _ a b =>
        change 4 * (G.closerEdgeCard a b * G.closerEdgeCard b a) ≤
          (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2
        have hpart := G.closerEdgeCard_add_add_equidistEdgeCard a b
        have hsub : Nat.card G.edgeSet - G.equidistEdgeCard a b =
            G.closerEdgeCard a b + G.closerEdgeCard b a := by omega
        rw [hsub]; zify
        nlinarith [sq_nonneg ((G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a)]
    have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq
    rw [isEdgeDistBalanced_def]
    intro a b hadj
    have hmem := hall ⟨s(a, b), hadj⟩ (Finset.mem_univ _)
    change 4 * (G.closerEdgeCard a b * G.closerEdgeCard b a) =
      (Nat.card G.edgeSet - G.equidistEdgeCard a b) ^ 2 at hmem
    have hpart := G.closerEdgeCard_add_add_equidistEdgeCard a b
    have hsub : Nat.card G.edgeSet - G.equidistEdgeCard a b =
        G.closerEdgeCard a b + G.closerEdgeCard b a := by omega
    rw [hsub] at hmem; zify at hmem
    have hsq : ((G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a) ^ 2 = 0 := by linarith
    have hdiff : (G.closerEdgeCard a b : ℤ) - G.closerEdgeCard b a = 0 := sq_eq_zero_iff.mp hsq
    omega
  · intro hed
    simpa using mul_sq_edgeSzegedIndex_of_isGenEdgeDistBalanced
      ((isGenEdgeDistBalanced_one_iff G).mpr hed)

/-- Counterexample to the forward implication of the unadjusted edge-Szeged formula: `K_{2, 3}` is
connected, bipartite, and generalized `2`-edge distance-balanced with `edgeSzegedIndex = 12`, yet
`9 * 12 ≠ 2 * (2n + 3)^2 * (2n^2)` for every `n : ℕ`. -/
theorem not_edgeSzegedIndex_prop_two_four_k23 :
    (completeBipartiteGraph (Fin 2) (Fin 3)).Connected ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).IsBipartite ∧
    IsGenEdgeDistBalanced (completeBipartiteGraph (Fin 2) (Fin 3)) 2 ∧
    (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSzegedIndex = 12 ∧
    ∀ n : ℕ, 9 * (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSzegedIndex ≠
      2 * (2 * n + 2 + 1) ^ 2 * (2 * n ^ 2) := by
  have hsz : (completeBipartiteGraph (Fin 2) (Fin 3)).edgeSzegedIndex = 12 := by
    rw [edgeSzegedIndex_completeBipartiteGraph, Nat.card_fin, Nat.card_fin]
  refine ⟨connected_iff_ediam_ne_top.mpr
      (by rw [ediam_completeBipartiteGraph_eq_two (Or.inl inferInstance)]; simp),
    IsBipartite.completeBipartiteGraph _ _,
    isGenEdgeDistBalanced_completeBipartite_fin_two_three, hsz, fun n ↦ ?_⟩
  rw [hsz]
  rcases n with _ | _ | n
  · norm_num
  · norm_num
  · simp only [sq]; nlinarith

/-- The bipartite counterexample graph on `Fin 3 ⊕ Fin 7` obtained from
`completeBipartiteGraph (Fin 3) (Fin 7)` by deleting the two edges `s(.inl 0, .inr 0)` and
`s(.inl 1, .inr 1)`. -/
def counterexampleGraph : SimpleGraph (Fin 3 ⊕ Fin 7) :=
  (completeBipartiteGraph (Fin 3) (Fin 7)).deleteEdges {s(.inl 0, .inr 0), s(.inl 1, .inr 1)}

/-- Definitional expansion of `counterexampleGraph`. -/
theorem counterexampleGraph_def : counterexampleGraph =
    (completeBipartiteGraph (Fin 3) (Fin 7)).deleteEdges
      {s(.inl 0, .inr 0), s(.inl 1, .inr 1)} := by rfl

private def cgAdj (i : Fin 3) (j : Fin 7) : Bool :=
  !((i == 0 && j == 0) || (i == 1 && j == 1))

/-- Adjacency characterization for `counterexampleGraph`. -/
@[simp] theorem counterexampleGraph_adj (u v : Fin 3 ⊕ Fin 7) :
    counterexampleGraph.Adj u v ↔
      (∃ i j, u = .inl i ∧ v = .inr j ∧ ¬ (i = 0 ∧ j = 0) ∧ ¬ (i = 1 ∧ j = 1)) ∨
      (∃ i j, u = .inr j ∧ v = .inl i ∧ ¬ (i = 0 ∧ j = 0) ∧ ¬ (i = 1 ∧ j = 1)) := by
  rw [counterexampleGraph_def, deleteEdges_adj, completeBipartiteGraph_adj]
  rcases u with i | j <;> rcases v with i' | j'
  · simp
  · simp only [Sum.isLeft_inl, Sum.isRight_inr, and_self, Sum.isRight_inl, Sum.isLeft_inr, or_false,
      true_and, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, false_and, or_false, exists_and_left, exists_eq_left',
      exists_false]
    tauto
  · simp only [Sum.isLeft_inr, Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, false_or,
      true_and, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff, Sum.inl.injEq,
      Sum.inr.injEq, reduceCtorEq, false_and, false_or, exists_eq_left', exists_false, not_and]
    tauto
  · simp

private lemma cgAdj_inl_inr (i : Fin 3) (j : Fin 7) :
    counterexampleGraph.Adj (.inl i) (.inr j) ↔ cgAdj i j = true := by
  simp only [counterexampleGraph_adj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and,
    exists_false, or_false, exists_and_left, exists_eq_left', cgAdj, Bool.not_eq_true',
    Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, not_and]
  tauto

/-- `counterexampleGraph` is bipartite. -/
theorem isBipartite_counterexampleGraph : counterexampleGraph.IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ match v with | .inl _ => 0 | .inr _ => 1) fun {u v} huv ↦ ?_⟩
  rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all

private lemma edist_cg_inl_inl (i₁ i₂ : Fin 3) :
    counterexampleGraph.edist (.inl i₁) (.inl i₂) = if i₁ = i₂ then 0 else 2 := by
  by_cases h : i₁ = i₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    exact edist_eq_two_iff.mpr ⟨by simp [h], by simp, ⟨.inr 2, by simp [mem_commonNeighbors]⟩⟩

private lemma edist_cg_inr_inr (j₁ j₂ : Fin 7) :
    counterexampleGraph.edist (.inr j₁) (.inr j₂) = if j₁ = j₂ then 0 else 2 := by
  by_cases h : j₁ = j₂
  · subst h; simp
  · simp only [h, ↓reduceIte]
    exact edist_eq_two_iff.mpr ⟨by simp [h], by simp, ⟨.inl 2, by simp [mem_commonNeighbors]⟩⟩

private lemma edist_cg_inl_inr (i : Fin 3) (j : Fin 7) :
    counterexampleGraph.edist (.inl i) (.inr j) = if cgAdj i j then 1 else 3 := by
  by_cases h : cgAdj i j = true
  · simp only [h, ↓reduceIte]; exact edist_eq_one_iff_adj.mpr ((cgAdj_inl_inr i j).mpr h)
  · have hf : cgAdj i j = false := Bool.eq_false_iff.mpr h
    simp only [hf, Bool.false_eq_true, ↓reduceIte]
    have h1 : counterexampleGraph.Adj (.inl i) (.inr 2) := (cgAdj_inl_inr _ _).mpr (by simp [cgAdj])
    have h2 : counterexampleGraph.Adj (.inr 2) (.inl 2) :=
      adj_comm _ _ _ |>.mpr ((cgAdj_inl_inr _ _).mpr (by simp [cgAdj]))
    have h3 : counterexampleGraph.Adj (.inl 2) (.inr j) := (cgAdj_inl_inr _ _).mpr (by simp [cgAdj])
    have hle : counterexampleGraph.edist (.inl i) (.inr j) ≤ 3 :=
      edist_le (Walk.cons h1 (Walk.cons h2 (Walk.cons h3 .nil)))
    have hreach : counterexampleGraph.Reachable (.inl i) (.inr j) :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hle)
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    let hcol : counterexampleGraph.Coloring Bool :=
      ⟨fun v ↦ match v with | .inl _ => false | .inr _ => true, fun {u v} huv ↦ by
        rcases u with _ | _ <;> rcases v with _ | _ <;> simp_all⟩
    have hodd : Odd p.length := (hcol.odd_length_iff_not_congr p).mpr (by simp [hcol])
    have hne1 : p.length ≠ 1 := fun hlen ↦ h ((cgAdj_inl_inr i j).mp
      (dist_eq_one_iff_adj.mp (hp.symm.trans hlen)))
    have h3le : 3 ≤ p.length := by rcases Nat.odd_iff.mp hodd with hmod; omega
    have hcoe := hreach.coe_dist_eq_edist
    rw [← hp] at hcoe
    exact le_antisymm hle (hcoe ▸ Nat.cast_le.mpr h3le)

/-- `counterexampleGraph` is connected. -/
theorem connected_counterexampleGraph : counterexampleGraph.Connected := by
  have hed : counterexampleGraph.ediam ≤ 3 := ediam_le_of_edist_le fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · rw [edist_cg_inl_inl]; split_ifs <;> norm_num
    · rw [edist_cg_inl_inr]; split_ifs <;> norm_num
    · rw [edist_comm, edist_cg_inl_inr]; split_ifs <;> norm_num
    · rw [edist_cg_inr_inr]; split_ifs <;> norm_num
  exact connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp) hed)

private def cgEdgeDistInl (i i' : Fin 3) (j' : Fin 7) : ℕ :=
  min (if i == i' then 0 else 2) (if cgAdj i j' then 1 else 3)

private def cgEdgeDistInr (j : Fin 7) (i' : Fin 3) (j' : Fin 7) : ℕ :=
  min (if cgAdj i' j then 1 else 3) (if j == j' then 0 else 2)

private lemma edgeEDist_cg_inl (i i' : Fin 3) (j' : Fin 7) :
    counterexampleGraph.edgeEDist (.inl i) s(.inl i', .inr j') = (cgEdgeDistInl i i' j' : ℕ∞) := by
  rw [edgeEDist_mk, edist_cg_inl_inl, edist_cg_inl_inr]
  simp only [cgEdgeDistInl, beq_iff_eq]; split_ifs <;> norm_num

private lemma edgeEDist_cg_inr (j : Fin 7) (i' : Fin 3) (j' : Fin 7) :
    counterexampleGraph.edgeEDist (.inr j) s(.inl i', .inr j') = (cgEdgeDistInr j i' j' : ℕ∞) := by
  rw [edgeEDist_mk, edist_comm (G := counterexampleGraph), edist_cg_inl_inr, edist_cg_inr_inr]
  simp only [cgEdgeDistInr, beq_iff_eq]; split_ifs <;> norm_num

private def cgSum3 (g : Fin 3 → ℕ) : ℕ := g 0 + g 1 + g 2

private def cgSum7 (g : Fin 7 → ℕ) : ℕ := g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6

private lemma sum_fin3 (g : Fin 3 → ℕ) : (∑ i : Fin 3, g i) = cgSum3 g := Fin.sum_univ_three g

private lemma sum_fin7 (g : Fin 7 → ℕ) : (∑ j : Fin 7, g j) = cgSum7 g := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, cgSum7]
  simp [Fin.succ_zero_eq_one, add_assoc]

private def cgCloserL (i : Fin 3) (j : Fin 7) : ℕ :=
  cgSum3 fun i' ↦ cgSum7 fun j' ↦
    if cgAdj i' j' && decide (cgEdgeDistInl i i' j' < cgEdgeDistInr j i' j') then 1 else 0

private def cgCloserR (i : Fin 3) (j : Fin 7) : ℕ :=
  cgSum3 fun i' ↦ cgSum7 fun j' ↦
    if cgAdj i' j' && decide (cgEdgeDistInr j i' j' < cgEdgeDistInl i i' j') then 1 else 0

private def cgEdgeMap (x : {p : Fin 3 × Fin 7 // cgAdj p.1 p.2 = true}) :
    counterexampleGraph.edgeSet :=
  ⟨s(.inl x.1.1, .inr x.1.2), (cgAdj_inl_inr x.1.1 x.1.2).mpr x.2⟩

private lemma cgEdgeMap_bijective : Function.Bijective cgEdgeMap := by
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ heq
    have hval := congrArg Subtype.val heq
    simp only [cgEdgeMap, Sym2.eq_iff] at hval
    rcases hval with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb))
    · exact absurd ha Sum.inl_ne_inr
  · rintro ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hs
      rcases u with i | j <;> rcases v with i' | j'
      · simp at hs
      · exact ⟨⟨(i, j'), (cgAdj_inl_inr i j').mp hs⟩, rfl⟩
      · exact ⟨⟨(i', j), (cgAdj_inl_inr i' j).mp hs.symm⟩, Subtype.ext Sym2.eq_swap⟩
      · simp at hs

private lemma cg_ncard_eq_sum (Q : Fin 3 × Fin 7 → Bool)
    (P : counterexampleGraph.edgeSet → Prop)
    (hPQ : ∀ (p : Fin 3 × Fin 7) (hp : cgAdj p.1 p.2 = true),
      P (cgEdgeMap ⟨p, hp⟩) ↔ Q p = true) :
    {e : counterexampleGraph.edgeSet | P e}.ncard =
      cgSum3 fun i' ↦ cgSum7 fun j' ↦ if cgAdj i' j' && Q (i', j') then 1 else 0 := by
  let f : Fin 3 × Fin 7 → Sym2 (Fin 3 ⊕ Fin 7) := fun p ↦ s(.inl p.1, .inr p.2)
  have hf : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    simp only [f, Sym2.eq_iff] at h
    rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
    · exact Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb)
    · exact absurd ha Sum.inl_ne_inr
  let F : Finset (Fin 3 × Fin 7) := Finset.univ.filter fun p ↦ cgAdj p.1 p.2 && Q p
  have himg : Subtype.val '' {e : counterexampleGraph.edgeSet | P e} = f '' (F : Set _) := by
    ext s; constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨⟨p, hp⟩, rfl⟩ := cgEdgeMap_bijective.2 e
      refine ⟨p, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), rfl⟩
      simp [hp, (hPQ p hp).mp he]
    · rintro ⟨p, hp, rfl⟩
      have hmem := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hadj : cgAdj p.1 p.2 = true := (Bool.and_eq_true _ _ ▸ hmem.2).1
      have hq : Q p = true := (Bool.and_eq_true _ _ ▸ hmem.2).2
      exact ⟨cgEdgeMap ⟨p, hadj⟩, (hPQ p hadj).mpr hq, rfl⟩
  have hnc : {e : counterexampleGraph.edgeSet | P e}.ncard = F.card := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg,
      Set.ncard_image_of_injective _ hf, Set.ncard_coe_finset]
  rw [hnc, Finset.card_filter, Fintype.sum_prod_type, sum_fin3]
  simp only [sum_fin7]

private lemma closerEdgeCard_cg_inl_inr (i : Fin 3) (j : Fin 7) :
    counterexampleGraph.closerEdgeCard (.inl i) (.inr j) = cgCloserL i j := by
  rw [closerEdgeCard_def, closerEdgeSet_def]
  exact cg_ncard_eq_sum (fun p ↦ decide (cgEdgeDistInl i p.1 p.2 < cgEdgeDistInr j p.1 p.2)) _
    fun ⟨i', j'⟩ _ ↦ by rw [cgEdgeMap, edgeEDist_cg_inl, edgeEDist_cg_inr]; simp

private lemma closerEdgeCard_cg_inr_inl (i : Fin 3) (j : Fin 7) :
    counterexampleGraph.closerEdgeCard (.inr j) (.inl i) = cgCloserR i j := by
  rw [closerEdgeCard_def, closerEdgeSet_def]
  exact cg_ncard_eq_sum (fun p ↦ decide (cgEdgeDistInr j p.1 p.2 < cgEdgeDistInl i p.1 p.2)) _
    fun ⟨i', j'⟩ _ ↦ by rw [cgEdgeMap, edgeEDist_cg_inl, edgeEDist_cg_inr]; simp

private lemma cgCloser_formula :
    ∀ (i : Fin 3) (j : Fin 7), cgAdj i j = true →
      cgCloserL i j * cgCloserR i j = if i = 2 then 12 else 20 := by decide

/-- The edge-Szeged index of `counterexampleGraph` equals `324`. -/
theorem edgeSzegedIndex_counterexampleGraph : counterexampleGraph.edgeSzegedIndex = 324 := by
  have : Fintype counterexampleGraph.edgeSet := Fintype.ofFinite _
  rw [edgeSzegedIndex_eq_sum]
  let eMap := Equiv.ofBijective cgEdgeMap cgEdgeMap_bijective
  rw [Fintype.sum_equiv eMap.symm _ (fun x ↦ cgCloserL x.1.1 x.1.2 * cgCloserR x.1.1 x.1.2)]
  · have hsum : ∑ x : {p : Fin 3 × Fin 7 // cgAdj p.1 p.2 = true},
        cgCloserL x.1.1 x.1.2 * cgCloserR x.1.1 x.1.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 7 ↦ cgAdj p.1 p.2 = true),
          cgCloserL p.1 p.2 * cgCloserR p.1 p.2 :=
      (Finset.sum_subtype (Finset.univ.filter fun p : Fin 3 × Fin 7 ↦ cgAdj p.1 p.2 = true)
        (fun _ ↦ by simp) (fun p ↦ cgCloserL p.1 p.2 * cgCloserR p.1 p.2)).symm
    rw [hsum]
    have hcongr : ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 7 ↦ cgAdj p.1 p.2 = true),
        cgCloserL p.1 p.2 * cgCloserR p.1 p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 7 ↦ cgAdj p.1 p.2 = true),
          (if p.1 = 2 then 12 else 20) :=
      Finset.sum_congr rfl fun p hp ↦ cgCloser_formula p.1 p.2 (Finset.mem_filter.mp hp).2
    rw [hcongr, Finset.sum_filter, Fintype.sum_prod_type, sum_fin3]
    simp only [sum_fin7]; decide
  · intro e
    obtain ⟨x, rfl⟩ := cgEdgeMap_bijective.2 e
    rw [show eMap.symm (cgEdgeMap x) = x from eMap.symm_apply_apply x]
    change counterexampleGraph.closerEdgeCard (.inl x.1.1) (.inr x.1.2) *
      counterexampleGraph.closerEdgeCard (.inr x.1.2) (.inl x.1.1) = _
    rw [closerEdgeCard_cg_inl_inr, closerEdgeCard_cg_inr_inl]

/-- `counterexampleGraph` is not generalized `2`-edge distance-balanced. -/
theorem not_isGenEdgeDistBalanced_counterexampleGraph :
    ¬ IsGenEdgeDistBalanced counterexampleGraph 2 := by
  intro h
  have hadj : counterexampleGraph.Adj (.inl 0) (.inr 1) := (cgAdj_inl_inr 0 1).mpr (by decide)
  rcases (isGenEdgeDistBalanced_def _ _).mp h hadj with h1 | h2
  · rw [closerEdgeCard_cg_inl_inr, closerEdgeCard_cg_inr_inl] at h1; revert h1; decide
  · rw [closerEdgeCard_cg_inl_inr, closerEdgeCard_cg_inr_inl] at h2; revert h2; decide

/-- Counterexample to the converse of the unadjusted edge-Szeged formula: there exists a finite
connected bipartite graph (namely `Papers.arxiv_2312_14863.counterexampleGraph`) satisfying
`9 * G.edgeSzegedIndex = 2 * (2 * 3 + 2 + 1)^2 * (2 * 3^2)` that is not generalized `2`-edge
distance-balanced. -/
theorem exists_bipartite_not_isGenEdgeDistBalanced_with_prop_two_four_rhs :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      G.Connected ∧ G.IsBipartite ∧
        9 * G.edgeSzegedIndex = 2 * (2 * 3 + 2 + 1) ^ 2 * (2 * 3 ^ 2) ∧
        ¬ IsGenEdgeDistBalanced G 2 := by
  exact ⟨Fin 3 ⊕ Fin 7, inferInstance, counterexampleGraph, connected_counterexampleGraph,
    isBipartite_counterexampleGraph,
    by rw [edgeSzegedIndex_counterexampleGraph]; norm_num,
    not_isGenEdgeDistBalanced_counterexampleGraph⟩

end EdgeSzeged

end Papers.arxiv_2312_14863
