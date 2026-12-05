module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali S. Jain, B. Surendranath Reddy,
   Wajid M. Shaikh, "Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_{n})$",
   arXiv:2307.05169, https://arxiv.org/abs/2307.05169. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05169.Section2

/-!
# Boundary-Hypothesis Counterexample Witnesses (`ZMod 3` and `ZMod 2`)

This module constructs concrete finite ring and graph counterexamples demonstrating the boundary
hypotheses made explicit in `Papers.arxiv_2307_05169.Section2` and
`Papers.arxiv_2307_05169.PrimePower`.

## Main declarations

* `erratum_thm7_part1_zmod3`: `Nat.card (ZMod 3)ˣ = 2` while `unitGraph (ZMod 3)` is acyclic
  (`egirth = ⊤`, `girth = 0 ∉ {3, 4, 6}`).
* `erratum_thm6_zmod3_tree`: `unitGraph (ZMod 3)` is a connected tree (`egirth = ⊤`), and for
  every prime `q` its dual incidence code is `⊥` with minimum distance `0`.
* `erratum_sec3_dual_two_pow_one`: at `n = 1`, `unitGraph (ZMod (2 ^ 1))` is connected and
  bipartite with `|E| = 1`, while its dual incidence code is `⊥` with minimum distance `0 ≠ 4`.

## Source correspondence

`Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`),
Sections 2 and 3 (see `README.md#formalization-notes`):
* Theorem 2.15, Part 1: `erratum_thm7_part1_zmod3`.
* Theorem 2.18: `erratum_thm6_zmod3_tree`.
* Corollary 3.8, Part 2 (`n = 1`): `erratum_sec3_dual_two_pow_one`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05169

open SimpleGraph TauCeti

/-- `ZMod 3` is a finite commutative ring with `Nat.card (ZMod 3)ˣ = 2`, yet `unitGraph (ZMod 3)`
is acyclic (`egirth = ⊤`) and has `girth ∉ {3, 4, 6}`. -/
theorem erratum_thm7_part1_zmod3 :
    Nat.card (ZMod 3)ˣ = 2 ∧
      (unitGraph (ZMod 3)).IsAcyclic ∧
      (unitGraph (ZMod 3)).egirth = ⊤ ∧
      (unitGraph (ZMod 3)).girth ∉ ({3, 4, 6} : Set ℕ) := by
  refine ⟨card_units_zmod_three, isAcyclic_unitGraph_zmod_three,
    egirth_unitGraph_zmod_three, ?_⟩
  rw [girth_unitGraph_zmod_three]
  decide

private lemma connected_unitGraph_zmod_three : (unitGraph (ZMod 3)).Connected :=
  connected_unitGraph_zmod_of_odd (n := 3) (by decide)

private lemma isTree_unitGraph_zmod_three : (unitGraph (ZMod 3)).IsTree :=
  ⟨connected_unitGraph_zmod_three, isAcyclic_unitGraph_zmod_three⟩

/-- `unitGraph (ZMod 3)` is a connected finite tree (`egirth = ⊤`), and for every prime `q`
(in particular `q = 2`) its dual incidence code is `⊥` with minimum distance `0`. -/
theorem erratum_thm6_zmod3_tree (q : ℕ) [Fact q.Prime] :
    (unitGraph (ZMod 3)).Connected ∧
      (unitGraph (ZMod 3)).egirth = ⊤ ∧
      ((unitGraph (ZMod 3)).incidenceCode (ZMod q)).euclideanDual = ⊥ ∧
      (((unitGraph (ZMod 3)).incidenceCode (ZMod q)).euclideanDual :
        Set ((unitGraph (ZMod 3)).edgeFinset → ZMod q)).hammingMinDist = 0 := by
  have htree := isTree_unitGraph_zmod_three
  have hdual : ((unitGraph (ZMod 3)).incidenceCode (ZMod q)).euclideanDual = ⊥ :=
    htree.euclideanDual_incidenceCode_eq_bot (ZMod q)
  refine ⟨htree.connected, egirth_unitGraph_zmod_three, hdual, ?_⟩
  rw [hdual]
  simp

private lemma isTree_unitGraph_zmod_two : (unitGraph (ZMod 2)).IsTree := by
  refine ⟨connected_unitGraph_zmod_of_even (n := 2) (by decide), ?_⟩
  intro v w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hcard : w.support.tail.length = w.length := by
    rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel]
  have hle2 : w.length ≤ 2 := by simpa [hcard] using hw.support_nodup.length_le_card
  omega

/-- For `n = 1`, `unitGraph (ZMod (2 ^ 1))` is a connected bipartite graph (`K₂`) with `|V| = 2`
and `|E| = 2 ^ (2 * (1 - 1)) = 1`, yet for every prime `q` its dual incidence code is `⊥` and
has minimum distance `0 ≠ 4`. -/
theorem erratum_sec3_dual_two_pow_one (q : ℕ) [Fact q.Prime] :
    (unitGraph (ZMod (2 ^ 1))).Connected ∧
      (unitGraph (ZMod (2 ^ 1))).IsBipartite ∧
      (unitGraph (ZMod (2 ^ 1))).edgeFinset.card = 2 ^ (2 * (1 - 1)) ∧
      ((unitGraph (ZMod (2 ^ 1))).incidenceCode (ZMod q)).euclideanDual = ⊥ ∧
      (((unitGraph (ZMod (2 ^ 1))).incidenceCode (ZMod q)).euclideanDual :
        Set ((unitGraph (ZMod (2 ^ 1))).edgeFinset → ZMod q)).hammingMinDist ≠ 4 := by
  have htree : (unitGraph (ZMod (2 ^ 1))).IsTree := by
    simpa using isTree_unitGraph_zmod_two
  have hdual : ((unitGraph (ZMod (2 ^ 1))).incidenceCode (ZMod q)).euclideanDual = ⊥ :=
    htree.euclideanDual_incidenceCode_eq_bot (ZMod q)
  have hedge : (unitGraph (ZMod (2 ^ 1))).edgeFinset.card = 2 ^ (2 * (1 - 1)) := by
    rw [card_edgeFinset_unitGraph_zmod_of_even (n := 2 ^ 1) (by decide)]
    decide
  refine ⟨htree.connected, htree.isBipartite, hedge, hdual, ?_⟩
  rw [hdual]
  simp

end Papers.arxiv_2307_05169
