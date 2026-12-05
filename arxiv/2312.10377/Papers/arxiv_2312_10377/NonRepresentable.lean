module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumin Huang, Sergey Kitaev, Artem Pyatkin,
   "An embedding technique in the study of word-representabiliy of graphs", arXiv:2312.10377 (v1),
   https://arxiv.org/abs/2312.10377. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10377.Defs

/-!
# Non-Word-Representability of $S_1(2, 4)$ and $S_m(2, k)$ for $k \ge 3m + 1$

This module formalizes the non-word-representability of the gap-word simplified de Bruijn graphs
$S_1(2, 4)$ and, more generally, $S_m(2, k)$ for all $m \ge 1$ and $k \ge 3m + 1$, completing the
negative half of the $n = 2$ dichotomy in Sumin Huang, Sergey Kitaev, and Artem Pyatkin,
"An embedding technique in the study of word-representabiliy of graphs" (`arXiv:2312.10377v1`),
formalized under standard Lean axioms:

1. **Base obstruction $S_1(2, 4)$**:
   `not_isWordRepresentable_subSimplifiedDeBruijnGraph_one_two_four` uses the source-shifting
   theorem `SimpleGraph.IsWordRepresentable.exists_isSemiTransitiveOrientationOf_isSource` to
   obtain a semi-transitive orientation having vertex `01` (`v6`) as a source, and closes a
   10-branch case analysis via 4-cycle opposite-orientation forcing
   (`Digraph.IsSemiTransitiveOrientationOf.cycle_opposite_of_not_isClique`) and triangle
   acyclicity.
2. **General $n = 2$ non-representability**:
   `not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le` follows from $S_1(2, 4)$ via the
   scaling embedding `not_isWordRepresentable_subSimplifiedDeBruijnGraph_mul` (giving
   $S_m(2, 3m + 1)$) and alphabet monotonicity
   `not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le` (giving $S_m(2, k)$ for
   $k \ge 3m + 1$).

## Main declarations

- `not_isWordRepresentable_subSimplifiedDeBruijnGraph_one_two_four`
- `not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le`

## Source correspondence

Corresponds to `simpl-deBruijn-final.tex`:
- Section 1.4 (`\label{thmsnk}`, negative part for $n = 2$) and Section 4.1:
  `not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le`.
- Appendix: `not_isWordRepresentable_subSimplifiedDeBruijnGraph_one_two_four`.
-/

@[expose] public section

open scoped SimpleGraph

namespace Papers.arxiv_2312_10377

section NonRepresentableBase

private def v1 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [1, 2] rfl, by decide⟩
private def v2 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [3, 2] rfl, by decide⟩
private def v3 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [0, 2] rfl, by decide⟩
private def v4 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [2, 1] rfl, by decide⟩
private def v5 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [3, 1] rfl, by decide⟩
private def v6 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [0, 1] rfl, by decide⟩
private def v7 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [2, 3] rfl, by decide⟩
private def v8 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [1, 3] rfl, by decide⟩
private def v9 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [0, 3] rfl, by decide⟩
private def v10 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [2, 0] rfl, by decide⟩
private def v11 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [1, 0] rfl, by decide⟩
private def v12 : GapWordVertex 1 2 4 := ⟨DeBruijnVertex.mk [3, 0] rfl, by decide⟩

private lemma shortcut4_absurd {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hcd : D.Adj c d) (had : D.Adj a d)
    (hn : ¬ G.Adj a c ∨ ¬ G.Adj b d) : False := by
  let l : List V := [a, b, c, d]
  have hch : l.IsChain D.Adj :=
    List.isChain_cons_cons.mpr ⟨hab,
      List.isChain_cons_cons.mpr ⟨hbc,
        List.isChain_cons_cons.mpr ⟨hcd, List.isChain_singleton _⟩⟩⟩
  have hcord : ∀ x ∈ l.head?, ∀ y ∈ l.getLast?, D.Adj x y := by
    intro x hx y hy
    simp only [l, List.head?_cons, List.getLast?_cons_cons, List.getLast?_singleton] at hx hy
    obtain rfl := Option.some.inj hx.symm
    obtain rfl := Option.some.inj hy.symm
    exact had
  have hac : D.Adj a c :=
    hD.isSemiTransitive.adj_of_chain (by simp [l]) hch hcord (i := 0) (j := 2)
      (by simp [l]) (by simp [l]) (by decide)
  have hbd : D.Adj b d :=
    hD.isSemiTransitive.adj_of_chain (by simp [l]) hch hcord (i := 1) (j := 3)
      (by simp [l]) (by simp [l]) (by decide)
  rcases hn with hnac | hnbd
  · exact hnac (hD.1.adj_of_adj hac)
  · exact hnbd (hD.1.adj_of_adj hbd)

private lemma force_c4_adj {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c : V} (d : V)
    (hab : D.Adj a b) (hbc : D.Adj b c)
    (hG : G.Adj c d ∧ G.Adj d a ∧ (¬ G.Adj a c ∨ ¬ G.Adj b d)) :
    D.Adj a d ∧ D.Adj d c := by
  refine hD.cycle_opposite_of_not_isClique [a, b, c, d] (by simp) (fun i hi ↦ ?_) ?_
    (fun i hi ↦ ?_)
  · rcases i with _ | _ | _ | _ | i
    · dsimp; exact hD.1.adj_of_adj hab
    · dsimp; exact hD.1.adj_of_adj hbc
    · dsimp; exact hG.1
    · dsimp; exact hG.2.1
    · simp at hi; omega
  · rcases hG.2.2 with hnac | hnbd
    · exact ⟨0, 2, by simp, by simp, by decide, hnac⟩
    · exact ⟨1, 3, by simp, by simp, by decide, hnbd⟩
  · rcases i with _ | _ | i
    · dsimp; exact hab
    · dsimp; exact hbc
    · simp at hi; omega

private lemma force_c4_adj_mid {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c d : V}
    (hab : D.Adj a b) (hcd : D.Adj c d) (had : D.Adj a d)
    (hG : G.Adj b c ∧ (¬ G.Adj a c ∨ ¬ G.Adj b d)) :
    D.Adj c b := by
  rcases hD.1.adj_or_adj_of_adj hG.1 with hbc | hcb
  · exact False.elim (shortcut4_absurd hD hab hbc hcd had hG.2)
  · exact hcb

private lemma force_c3_adj {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : D.IsSemiTransitiveOrientationOf G) {a b c : V}
    (hab : D.Adj a b) (hbc : D.Adj b c) (hac : G.Adj a c) :
    D.Adj a c := by
  rcases hD.1.adj_or_adj_of_adj hac with h | hca
  · exact h
  · exact absurd ((Relation.TransGen.single hab |>.tail hbc).tail hca) (hD.isAcyclic a)

private lemma branch_1 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10)
    (h6_12 : D.Adj v6 v12) (h1_10 : D.Adj v1 v10) (h7_12 : D.Adj v7 v12)
    (h8_12 : D.Adj v8 v12) : False := by
  have h7_1 := force_c4_adj_mid hD h6_1 h7_12 h6_12 (by decide)
  obtain ⟨h7_2, h2_10⟩ := force_c4_adj hD v2 h7_1 h1_10 (by decide)
  have h8_2 := force_c4_adj_mid hD h7_2 h8_12 h7_12 (by decide)
  exact shortcut4_absurd hD h6_8 h8_2 h2_10 h6_10 (by decide)

private lemma branch_2 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10) (h6_12 : D.Adj v6 v12)
    (h1_10 : D.Adj v1 v10) (h8_12 : D.Adj v8 v12) (h12_7 : D.Adj v12 v7) : False := by
  obtain ⟨_, h1_7⟩ := force_c4_adj hD v1 h6_12 h12_7 (by decide)
  obtain ⟨h8_2, h2_7⟩ := force_c4_adj hD v2 h8_12 h12_7 (by decide)
  have h2_10 := force_c4_adj_mid hD h1_10 h2_7 h1_7 (by decide)
  exact shortcut4_absurd hD h6_8 h8_2 h2_10 h6_10 (by decide)

private lemma branch_3 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_8 : D.Adj v6 v8) (h6_11 : D.Adj v6 v11)
    (h8_12 : D.Adj v8 v12) (h10_1 : D.Adj v10 v1) (h7_1 : D.Adj v7 v1)
    (h9_10 : D.Adj v9 v10) : False := by
  obtain ⟨h9_5, h5_1⟩ := force_c4_adj hD v5 h9_10 h10_1 (by decide)
  have h5_8 := force_c4_adj_mid hD h6_8 h5_1 h6_1 (by decide)
  have h5_11 := force_c4_adj_mid hD h6_11 h5_1 h6_1 (by decide)
  have h9_11 := force_c3_adj hD h9_5 h5_11 (by decide)
  obtain ⟨h9_2, h2_8⟩ := force_c4_adj hD v2 h9_5 h5_8 (by decide)
  obtain ⟨h2_7, _⟩ := force_c4_adj hD v7 h2_8 h8_12 (by decide)
  obtain ⟨h2_4, h4_1⟩ := force_c4_adj hD v4 h2_7 h7_1 (by decide)
  have h4_11 := force_c4_adj_mid hD h5_11 h4_1 h5_1 (by decide)
  exact shortcut4_absurd hD h9_2 h2_4 h4_11 h9_11 (by decide)

private lemma branch_4 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10)
    (h8_12 : D.Adj v8 v12) (h10_1 : D.Adj v10 v1) (h7_12 : D.Adj v7 v12)
    (h10_9 : D.Adj v10 v9) : False := by
  obtain ⟨_, h12_9⟩ := force_c4_adj hD v12 h6_10 h10_9 (by decide)
  obtain ⟨h7_2, h2_9⟩ := force_c4_adj hD v2 h7_12 h12_9 (by decide)
  obtain ⟨h7_5, h5_9⟩ := force_c4_adj hD v5 h7_2 h2_9 (by decide)
  have h5_1 := force_c4_adj_mid hD h10_1 h5_9 h10_9 (by decide)
  have h5_8 := force_c4_adj_mid hD h6_8 h5_1 h6_1 (by decide)
  exact shortcut4_absurd hD h5_8 h8_12 h12_9 h5_9 (by decide)

private lemma branch_5 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10) (h6_12 : D.Adj v6 v12)
    (h8_12 : D.Adj v8 v12) (h10_1 : D.Adj v10 v1) (h12_7 : D.Adj v12 v7) : False := by
  obtain ⟨_, h1_7⟩ := force_c4_adj hD v1 h6_12 h12_7 (by decide)
  obtain ⟨h10_2, h2_7⟩ := force_c4_adj hD v2 h10_1 h1_7 (by decide)
  obtain ⟨h8_2, _⟩ := force_c4_adj hD v2 h8_12 h12_7 (by decide)
  obtain ⟨h8_5, h5_7⟩ := force_c4_adj hD v5 h8_2 h2_7 (by decide)
  obtain ⟨_, h1_5⟩ := force_c4_adj hD v1 h6_8 h8_5 (by decide)
  obtain ⟨h10_9, h9_5⟩ := force_c4_adj hD v9 h10_1 h1_5 (by decide)
  obtain ⟨_, h9_2⟩ := force_c4_adj
    (Digraph.isSemiTransitiveOrientationOf_reverse_iff.mpr hD) v2 h5_7 h9_5 (by decide)
  obtain ⟨h9_12, _⟩ := force_c4_adj hD v12 h9_2 h2_7 (by decide)
  exact shortcut4_absurd hD h6_10 h10_9 h9_12 h6_12 (by decide)

private lemma branch_6 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10)
    (h6_12 : D.Adj v6 v12) (h12_8 : D.Adj v12 v8) (h1_10 : D.Adj v1 v10)
    (h7_12 : D.Adj v7 v12) : False := by
  have h7_1 := force_c4_adj_mid hD h6_1 h7_12 h6_12 (by decide)
  obtain ⟨h7_2, _⟩ := force_c4_adj hD v2 h7_1 h1_10 (by decide)
  obtain ⟨_, h2_8⟩ := force_c4_adj hD v2 h7_12 h12_8 (by decide)
  obtain ⟨h7_5, h5_8⟩ := force_c4_adj hD v5 h7_2 h2_8 (by decide)
  have h5_1 := force_c4_adj_mid hD h6_1 h5_8 h6_8 (by decide)
  obtain ⟨h5_9, h9_10⟩ := force_c4_adj hD v9 h5_1 h1_10 (by decide)
  obtain ⟨_, h2_9⟩ := force_c4_adj hD v2 h7_5 h5_9 (by decide)
  obtain ⟨_, h12_9⟩ := force_c4_adj hD v12 h7_2 h2_9 (by decide)
  exact shortcut4_absurd hD h6_12 h12_9 h9_10 h6_10 (by decide)

private lemma branch_7 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_10 : D.Adj v6 v10) (h6_12 : D.Adj v6 v12)
    (h12_8 : D.Adj v12 v8) (h1_10 : D.Adj v1 v10) (h12_7 : D.Adj v12 v7)
    (h9_10 : D.Adj v9 v10) : False := by
  have h9_12 := force_c4_adj_mid hD h6_12 h9_10 h6_10 (by decide)
  obtain ⟨h9_2, h2_7⟩ := force_c4_adj hD v2 h9_12 h12_7 (by decide)
  obtain ⟨h9_5, _⟩ := force_c4_adj hD v5 h9_2 h2_7 (by decide)
  have h1_5 := force_c4_adj_mid hD h9_5 h1_10 h9_10 (by decide)
  obtain ⟨_, h8_5⟩ := force_c4_adj hD v8 h6_1 h1_5 (by decide)
  exact shortcut4_absurd hD h9_12 h12_8 h8_5 h9_5 (by decide)

private lemma branch_8 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h12_8 : D.Adj v12 v8) (h1_10 : D.Adj v1 v10)
    (h1_7 : D.Adj v1 v7) (h10_9 : D.Adj v10 v9) : False := by
  obtain ⟨h1_5, h5_9⟩ := force_c4_adj hD v5 h1_10 h10_9 (by decide)
  obtain ⟨_, h8_5⟩ := force_c4_adj hD v8 h6_1 h1_5 (by decide)
  obtain ⟨_, h11_5⟩ := force_c4_adj hD v11 h6_1 h1_5 (by decide)
  have h11_9 := force_c3_adj hD h11_5 h5_9 (by decide)
  obtain ⟨h8_2, h2_9⟩ := force_c4_adj hD v2 h8_5 h5_9 (by decide)
  obtain ⟨_, h7_2⟩ := force_c4_adj hD v7 h12_8 h8_2 (by decide)
  obtain ⟨h1_4, h4_2⟩ := force_c4_adj hD v4 h1_7 h7_2 (by decide)
  have h11_4 := force_c4_adj_mid hD h1_4 h11_5 h1_5 (by decide)
  exact shortcut4_absurd hD h11_4 h4_2 h2_9 h11_9 (by decide)

private lemma branch_9 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_1 : D.Adj v6 v1) (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10)
    (h6_12 : D.Adj v6 v12) (h12_8 : D.Adj v12 v8) (h10_1 : D.Adj v10 v1)
    (h7_12 : D.Adj v7 v12) : False := by
  have h7_1 := force_c4_adj_mid hD h6_1 h7_12 h6_12 (by decide)
  obtain ⟨h7_2, h2_8⟩ := force_c4_adj hD v2 h7_12 h12_8 (by decide)
  have h10_2 := force_c4_adj_mid hD h7_2 h10_1 h7_1 (by decide)
  exact shortcut4_absurd hD h6_10 h10_2 h2_8 h6_8 (by decide)

private lemma branch_10 {D : Digraph (GapWordVertex 1 2 4)}
    (hD : D.IsSemiTransitiveOrientationOf (subSimplifiedDeBruijnGraph 1 2 4))
    (h6_8 : D.Adj v6 v8) (h6_10 : D.Adj v6 v10) (h6_12 : D.Adj v6 v12)
    (h12_8 : D.Adj v12 v8) (h10_1 : D.Adj v10 v1) (h12_7 : D.Adj v12 v7) : False := by
  obtain ⟨_, h1_7⟩ := force_c4_adj hD v1 h6_12 h12_7 (by decide)
  obtain ⟨h10_2, h2_7⟩ := force_c4_adj hD v2 h10_1 h1_7 (by decide)
  have h2_8 := force_c4_adj_mid hD h12_8 h2_7 h12_7 (by decide)
  exact shortcut4_absurd hD h6_10 h10_2 h2_8 h6_8 (by decide)

/-- The gap-word simplified de Bruijn graph $S_1(2, 4)$ is not word-representable. -/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_one_two_four :
    ¬ (subSimplifiedDeBruijnGraph 1 2 4).IsWordRepresentable := by
  intro h
  obtain ⟨D, hD, hsrc⟩ := h.exists_isSemiTransitiveOrientationOf_isSource v6
  have hsrc_adj : ∀ u, (subSimplifiedDeBruijnGraph 1 2 4).Adj v6 u → D.Adj v6 u :=
    fun u hu ↦ (hD.1.adj_or_adj_of_adj hu).elim id fun hbad ↦ absurd hbad (hsrc.not_adj u)
  have h6_1 : D.Adj v6 v1 := hsrc_adj v1 (by decide)
  have h6_8 : D.Adj v6 v8 := hsrc_adj v8 (by decide)
  have h6_10 : D.Adj v6 v10 := hsrc_adj v10 (by decide)
  have h6_11 : D.Adj v6 v11 := hsrc_adj v11 (by decide)
  have h6_12 : D.Adj v6 v12 := hsrc_adj v12 (by decide)
  rcases hD.1.adj_or_adj_of_adj (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v8 v12 by decide) with
    h8_12 | h12_8
  · rcases hD.1.adj_or_adj_of_adj
        (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v1 v10 by decide) with h1_10 | h10_1
    · rcases hD.1.adj_or_adj_of_adj
          (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v7 v12 by decide) with h7_12 | h12_7
      · exact branch_1 hD h6_1 h6_8 h6_10 h6_12 h1_10 h7_12 h8_12
      · exact branch_2 hD h6_8 h6_10 h6_12 h1_10 h8_12 h12_7
    · rcases hD.1.adj_or_adj_of_adj
          (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v7 v12 by decide) with h7_12 | h12_7
      · have h7_1 := force_c4_adj_mid hD h6_1 h7_12 h6_12 (by decide)
        rcases hD.1.adj_or_adj_of_adj
            (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v9 v10 by decide) with h9_10 | h10_9
        · exact branch_3 hD h6_1 h6_8 h6_11 h8_12 h10_1 h7_1 h9_10
        · exact branch_4 hD h6_1 h6_8 h6_10 h8_12 h10_1 h7_12 h10_9
      · exact branch_5 hD h6_8 h6_10 h6_12 h8_12 h10_1 h12_7
  · rcases hD.1.adj_or_adj_of_adj
        (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v1 v10 by decide) with h1_10 | h10_1
    · rcases hD.1.adj_or_adj_of_adj
          (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v7 v12 by decide) with h7_12 | h12_7
      · exact branch_6 hD h6_1 h6_8 h6_10 h6_12 h12_8 h1_10 h7_12
      · obtain ⟨_, h1_7⟩ := force_c4_adj hD v1 h6_12 h12_7 (by decide)
        rcases hD.1.adj_or_adj_of_adj
            (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v9 v10 by decide) with h9_10 | h10_9
        · exact branch_7 hD h6_1 h6_10 h6_12 h12_8 h1_10 h12_7 h9_10
        · exact branch_8 hD h6_1 h12_8 h1_10 h1_7 h10_9
    · rcases hD.1.adj_or_adj_of_adj
          (show (subSimplifiedDeBruijnGraph 1 2 4).Adj v7 v12 by decide) with h7_12 | h12_7
      · exact branch_9 hD h6_1 h6_8 h6_10 h6_12 h12_8 h10_1 h7_12
      · exact branch_10 hD h6_8 h6_10 h6_12 h12_8 h10_1 h12_7

/-- For all `m ≥ 1` and `k ≥ 3 * m + 1`, the gap-word simplified de Bruijn graph $S_m(2, k)$
is not word-representable. -/
theorem not_isWordRepresentable_subSimplifiedDeBruijnGraph_two_of_le {m k : ℕ}
    (hm : 1 ≤ m) (hk : 3 * m + 1 ≤ k) :
    ¬ (subSimplifiedDeBruijnGraph m 2 k).IsWordRepresentable :=
  not_isWordRepresentable_subSimplifiedDeBruijnGraph_of_le hk
    (not_isWordRepresentable_subSimplifiedDeBruijnGraph_mul hm (by decide)
      not_isWordRepresentable_subSimplifiedDeBruijnGraph_one_two_four)

end NonRepresentableBase

end Papers.arxiv_2312_10377
