module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
public import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
public import Papers.arxiv_2303_18003.C5Case2Cliques
public import Papers.arxiv_2303_18003.GraphFamilies

import TauCeti.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Main Theorems of `arXiv:2303.18003`: `(2K₂, P₄ ∨ Kₙ)`-Free Graphs and `(H₁, H₂)`-Free Dichotomy

Formalization of the main theorems of Yiao Ju and Shenwei Huang,
*Near Optimal Colourability on Hereditary Graph Families* (`arXiv:2303.18003v2`,
`main.tex`), using standard Lean axioms together with the Strong Perfect Graph Theorem
(`PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`, cited as Theorem 4 `\label{thm:SPGT}`):

1. **Lemma 3 (`\label{thm:big_antihole}`), Theorem 8 (`\label{thm:c5}`), and
   Theorem 7 (`\label{thm:2k2p4kp}`)**:
   - `c5Threshold`: explicit inductive clique threshold `g_n` for `C₅`-containing
     `(2K₂, P₄ ∨ Kₙ)`-free graphs without antiholes on `6` or more vertices.
   - `exists_chromaticNumber_bound_of_hasAntiholeGe_six` (`\label{thm:big_antihole}`):
     uniform chromatic-number bound for `(2K₂, P₄ ∨ Kₙ)`-free graphs containing an antihole on
     `6` or more vertices.
   - `chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six`,
     `exists_threshold_chromaticNumber_eq_cliqueNum_of_no_antiholeGe_six`, and
     `isNearOptimalColorable_twoK2_p4JoinClique_no_antiholeGe_six` (`\label{thm:c5}`):
     for every `n ≥ 1`, every finite `(2K₂, P₄ ∨ Kₙ)`-free graph with no antihole on `≥ 6`
     vertices and `ω(G) ≥ c5Threshold n` satisfies `χ(G) = ω(G)` (hence the class is
     near-optimal colourable).
   - `isNearOptimalColorable_twoK2_p4JoinClique` (`\label{thm:2k2p4kp}`): for every `n ≥ 1`, the
     family of `(2K₂, P₄ ∨ Kₙ)`-free graphs is near-optimal colourable.
2. **Single-graph characterization (`\label{sec:intro}`, lines 135–136)**:
   - `isChiBoundedForWith_id_of_isIndContained_pathGraph_four` and
     `not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four`: `Free(H)` has a linear
     `χ`-binding function if and only if `H` is an induced subgraph of `P₄`, whence
     `isNearOptimalColorableFor_iff_isIndContained_pathGraph_four`.
3. **Theorem 2 (`\label{thm:dividing}`): Near-optimal colourability of `(H₁, H₂)`-free graphs**:
   - `thm_dividing_one`, `thm_dividing_two`, `thm_dividing_three`, `thm_dividing_four_one`,
     `thm_dividing_four_two`, and `thm_dividing` proving all parts of Theorem 2.
4. **Remaining open cases and equivalence with the Gyárfás conjecture (`\label{sec:conc}`)**:
   - `gyarfasSumnerConjecture_iff_forall_case1_isNearOptimalColorable` and
     `case3_paw_reduces_to_case1_cliqueThree`.

## Main declarations

- `c5Threshold`,
  `exists_chromaticNumber_bound_of_hasAntiholeGe_six`,
  `chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six`,
  `exists_threshold_chromaticNumber_eq_cliqueNum_of_no_antiholeGe_six`,
  `isNearOptimalColorable_twoK2_p4JoinClique_no_antiholeGe_six`,
  `isNearOptimalColorable_twoK2_p4JoinClique`
- `isChiBoundedForWith_id_of_isIndContained_pathGraph_four`,
  `not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four`,
  `isNearOptimalColorableFor_iff_isIndContained_pathGraph_four`
- `thm_dividing_one`, `thm_dividing_two`, `thm_dividing_three`, `thm_dividing_four_one`,
  `thm_dividing_four_two`, `thm_dividing`
- `gyarfasSumnerConjecture_iff_forall_case1_isNearOptimalColorable`,
  `case3_paw_reduces_to_case1_cliqueThree`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- Single-graph linear `χ`-boundedness / near-optimal colourability (`\label{sec:intro}`,
  lines 135–136; `\label{obs:linearbound}`):
  `isChiBoundedForWith_id_of_isIndContained_pathGraph_four`,
  `not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four`,
  `isNearOptimalColorableFor_iff_isIndContained_pathGraph_four`.
- Theorem 2 (`\label{thm:dividing}`, lines 166–191, proof lines 314–326): `thm_dividing_one`,
  `thm_dividing_two`, `thm_dividing_three`, `thm_dividing_four_one`, `thm_dividing_four_two`,
  `thm_dividing`.
- Section 5 (`\label{sec:conc}`, line 600): paw-free reduction and Gyárfás–Sumner equivalence
  (`gyarfasSumnerConjecture_iff_forall_case1_isNearOptimalColorable`,
  `case3_paw_reduces_to_case1_cliqueThree`).
- Theorem 7 (`\label{thm:2k2p4kp}`, lines 308–310): `isNearOptimalColorable_twoK2_p4JoinClique`.
- Lemma 3 (`\label{thm:big_antihole}`, lines 336–350):
  `exists_chromaticNumber_bound_of_hasAntiholeGe_six`.
- Theorem 8 (`\label{thm:c5}`, lines 354–596): `c5Threshold`,
  `chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six`,
  `exists_threshold_chromaticNumber_eq_cliqueNum_of_no_antiholeGe_six`,
  `isNearOptimalColorable_twoK2_p4JoinClique_no_antiholeGe_six`.

## Formalization notes

Depends on `PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite` (Strong Perfect Graph Theorem,
Theorem 4 `\label{thm:SPGT}`). The algorithmic complexity corollaries (Theorem 1
`\label{thm:reduce_omega}` and Theorem 3 `\label{thm:2k2p4kp_poly}`) are not formalized here
(the Lovász `ϑ`-function ceiling reduction underlying Theorem 1 is in `PaperLib`).
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 1. Inductive Proof of Theorem 8 (`\label{thm:c5}`) and Theorem 7 (`\label{thm:2k2p4kp}`) -/

section TheoremC5And2K2P4Kn

/-- Explicit inductive clique-number threshold `g_n` in Theorem 8 (`\label{thm:c5}`):
`g_0 = 0`, `g_1 = 4`, and `g_n = max(g_{n-1}, 4n + 2) + 10n` for `n ≥ 2`. -/
def c5Threshold (n : ℕ) : ℕ :=
  Nat.rec 0
    (fun m prev ↦ match m with
      | 0 => 4
      | k + 1 => max prev (4 * (k + 2) + 2) + 10 * (k + 2))
    n

@[simp] theorem c5Threshold_zero : c5Threshold 0 = 0 := rfl
@[simp] theorem c5Threshold_one : c5Threshold 1 = 4 := rfl
@[simp] theorem c5Threshold_add_two (n : ℕ) :
    c5Threshold (n + 2) = max (c5Threshold (n + 1)) (4 * (n + 2) + 2) + 10 * (n + 2) := rfl

private lemma cliqueNum_le_eleven_mul_of_all_partB_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {n : ℕ}
    (hn : 1 ≤ n) (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hB_le : ∀ i : ZMod 5, (G.induce (partB q i)).cliqueNum ≤ n) :
    G.cliqueNum ≤ 11 * n := by
  have hS_le (i : ZMod 5) : (G.induce (partS q i)).cliqueNum ≤ 1 := by
    obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
      (le_rfl : (G.induce (partS q i)).cliqueNum ≤ _)
    rw [← hK.card_eq]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      exact isIndepSet_partS h2k2 q i (hK_sub ha) (hK_sub hb) hab (hK.isClique ha hb hab)
  have hD_le (i : ZMod 5) : (G.induce (partD q i)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_left).trans (clm_dfomega hn hp4k q i)
  have hF_le : (G.induce (partF q)).cliqueNum ≤ n - 1 :=
    (cliqueNum_induce_mono Set.subset_union_right).trans (clm_dfomega hn hp4k q 0)
  have hZ_le : (G.induce (partZ q)).cliqueNum ≤ 1 := by
    obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
      (le_rfl : (G.induce (partZ q)).cliqueNum ≤ _)
    rw [← hK.card_eq]
    exact Finset.card_le_one.mpr fun a ha b hb ↦ by
      by_contra hab
      exact isIndepSet_partZ h2k2 q (hK_sub ha) (hK_sub hb) hab (hK.isClique ha hb hab)
  have hsub : (Set.univ : Set V) ⊆
      (partS q 0 ∪ partS q 1 ∪ partS q 2 ∪ partS q 3 ∪ partS q 4) ∪
        (partB q 0 ∪ partB q 1 ∪ partB q 2 ∪ partB q 3 ∪ partB q 4) ∪
        (partD q 0 ∪ partD q 1 ∪ partD q 2 ∪ partD q 3 ∪ partD q 4) ∪
        partF q ∪ partZ q := by
    intro u _
    have hu : u ∈ (Set.univ : Set V) := trivial
    rw [clm_whole h2k2 q] at hu
    rcases hu with ((((huQ | huA) | huB) | huD) | huF) | huZ
    · obtain ⟨j, rfl⟩ := huQ
      have hjS : qZMod q j ∈ partS q j := Or.inr rfl
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp [hjS, Set.mem_union]
    · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp huA
      have hjS : u ∈ partS q j := Or.inl hjA
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp [hjS, Set.mem_union]
    · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp huB
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp [hjB, Set.mem_union]
    · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp huD
      rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
        simp [hjD, Set.mem_union]
    · exact Or.inl (Or.inr huF)
    · exact Or.inr huZ
  have h_univ_eq : G.cliqueNum = (G.induce (Set.univ : Set V)).cliqueNum :=
    cliqueNum_congr G.induceUnivIso.symm
  have h1 := h_univ_eq ▸ cliqueNum_induce_mono (G := G) hsub
  have h2 := (cliqueNum_induce_union_le (G := G) _ (partZ q)).trans
    (add_le_add
      ((cliqueNum_induce_union_le (G := G) _ (partF q)).trans
        (add_le_add
          ((cliqueNum_induce_union_le (G := G) _
              (partD q 0 ∪ partD q 1 ∪ partD q 2 ∪ partD q 3 ∪ partD q 4)).trans
            (add_le_add
              ((cliqueNum_induce_union_le (G := G)
                  (partS q 0 ∪ partS q 1 ∪ partS q 2 ∪ partS q 3 ∪ partS q 4)
                  (partB q 0 ∪ partB q 1 ∪ partB q 2 ∪ partB q 3 ∪ partB q 4)).trans
                (add_le_add
                  ((cliqueNum_induce_union_le (G := G) _ (partS q 4)).trans
                    (add_le_add
                      ((cliqueNum_induce_union_le (G := G) _ (partS q 3)).trans
                        (add_le_add
                          ((cliqueNum_induce_union_le (G := G) _ (partS q 2)).trans
                            (add_le_add
                              ((cliqueNum_induce_union_le (G := G) (partS q 0) (partS q 1)).trans
                                (add_le_add (hS_le 0) (hS_le 1)))
                              (hS_le 2)))
                          (hS_le 3)))
                      (hS_le 4)))
                  ((cliqueNum_induce_union_le (G := G) _ (partB q 4)).trans
                    (add_le_add
                      ((cliqueNum_induce_union_le (G := G) _ (partB q 3)).trans
                        (add_le_add
                          ((cliqueNum_induce_union_le (G := G) _ (partB q 2)).trans
                            (add_le_add
                              ((cliqueNum_induce_union_le (G := G) (partB q 0) (partB q 1)).trans
                                (add_le_add (hB_le 0) (hB_le 1)))
                              (hB_le 2)))
                          (hB_le 3)))
                      (hB_le 4)))))
              ((cliqueNum_induce_union_le (G := G) _ (partD q 4)).trans
                (add_le_add
                  ((cliqueNum_induce_union_le (G := G) _ (partD q 3)).trans
                    (add_le_add
                      ((cliqueNum_induce_union_le (G := G) _ (partD q 2)).trans
                        (add_le_add
                          ((cliqueNum_induce_union_le (G := G) (partD q 0) (partD q 1)).trans
                            (add_le_add (hD_le 0) (hD_le 1)))
                          (hD_le 2)))
                      (hD_le 3)))
                  (hD_le 4)))))
          hF_le))
      hZ_le)
  omega

/-- **Theorem 8 (`\label{thm:c5}`, quantitative form)**: For every `n ≥ 1`, every finite
`(2K₂, P₄ ∨ Kₙ)`-free simple graph `G` with no antihole on `6` or more vertices and
`c5Threshold n ≤ G.cliqueNum` satisfies `χ(G) = ω(G)`. -/
theorem chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six.{u} :
    ∀ {n : ℕ}, 1 ≤ n →
      ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
        G.IsInducedSubgraphFree twoK2Graph →
        G.IsInducedSubgraphFree (p4JoinClique n) →
        ¬ HasAntiholeGe G 6 →
        c5Threshold n ≤ G.cliqueNum →
        G.chromaticNumber = (G.cliqueNum : ℕ∞)
  | 0, hn, _, _, _, _, _, _, _ => by omega
  | 1, _, V, _, G, h2k2, hgem, _, homega => by
    refine le_antisymm ?_ G.cliqueNum_le_chromaticNumber
    have hbound := chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free G h2k2 hgem
    rw [c5Threshold_one] at homega
    have hmax : max 3 G.cliqueNum = G.cliqueNum := max_eq_right (by omega)
    simpa [hmax] using hbound
  | m + 2, _, V, _, G, h2k2, hp4k, hno_ah, homega => by
    let n := m + 2
    have hn : 2 ≤ n := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨S, hno_comp, hchiS, homegaS⟩ :=
      exists_induce_no_comparable_chromaticNumber_cliqueNum G
    rw [← hchiS, ← homegaS]
    let G' := G.induce S
    have h2k2' : G'.IsInducedSubgraphFree twoK2Graph := h2k2.induce S
    have hp4k' : G'.IsInducedSubgraphFree (p4JoinClique n) := hp4k.induce S
    have hno_ah' : ¬ HasAntiholeGe G' 6 := not_hasAntiholeGe_induce hno_ah S
    have homega' : c5Threshold n ≤ G'.cliqueNum := homegaS ▸ homega
    by_cases hc5 : G'.IsInducedSubgraphFree (cycleGraph 5)
    · exact (isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
        h2k2' hno_ah' hc5).chromaticNumber_eq_cliqueNum
    · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hc5
      obtain ⟨q⟩ := hc5
      have hex_big : ∃ i : ZMod 5, n + 1 ≤ (G'.induce (partB q i)).cliqueNum := by
        by_contra! hall
        have hle11 := cliqueNum_le_eleven_mul_of_all_partB_le hn1 h2k2' hp4k' q
          fun i ↦ Nat.lt_succ_iff.mp (hall i)
        have h14 : 14 * (m + 2) + 2 ≤ c5Threshold (m + 2) := by
          rw [c5Threshold_add_two]
          have := le_max_right (c5Threshold (m + 1)) (4 * (m + 2) + 2)
          omega
        change G'.cliqueNum ≤ 11 * (m + 2) at hle11
        change c5Threshold (m + 2) ≤ G'.cliqueNum at homega'
        omega
      obtain ⟨i₀, hi₀⟩ := hex_big
      let q' := dihedralCycleFiveEmbedding q false i₀
      have hb0 : n + 1 ≤ (G'.induce (partB q' 0)).cliqueNum := by
        have hpart : partB q' 0 = partB q i₀ := by simp [q']
        rwa [hpart]
      by_cases hb1 : n + 1 ≤ (G'.induce (partB q' 1)).cliqueNum
      · exact chromaticNumber_eq_cliqueNum_case1 h2k2' hp4k' hno_ah' hno_comp q' hb0 hb1
      · by_cases hb4 : n + 1 ≤ (G'.induce (partB q' 4)).cliqueNum
        · let q'' := dihedralCycleFiveEmbedding q' true 0
          have hb0'' : n + 1 ≤ (G'.induce (partB q'' 0)).cliqueNum := by
            have hpart : partB q'' 0 = partB q' 0 := by simp [q'']
            rwa [hpart]
          have hb1'' : n + 1 ≤ (G'.induce (partB q'' 1)).cliqueNum := by
            have hpart : partB q'' 1 = partB q' 4 := by
              simp [q'', show -(1 : ZMod 5) + 0 = 4 by decide]
            rwa [hpart]
          exact chromaticNumber_eq_cliqueNum_case1 h2k2' hp4k' hno_ah' hno_comp q'' hb0'' hb1''
        · push Not at hb1 hb4
          have hih : ∀ (W : Type u) [Finite W] (H' : SimpleGraph W),
              H'.IsInducedSubgraphFree twoK2Graph →
              H'.IsInducedSubgraphFree (p4JoinClique (n - 1)) →
              ¬ HasAntiholeGe H' 6 →
              c5Threshold (n - 1) ≤ H'.cliqueNum →
              H'.chromaticNumber = (H'.cliqueNum : ℕ∞) := fun W _ H' h2 hp ha ho ↦
            chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six
              (by omega : 1 ≤ n - 1) H' h2 hp ha ho
          have homega_case2 : max (c5Threshold (n - 1)) (4 * n + 2) + 10 * n ≤ G'.cliqueNum := by
            simpa [n, c5Threshold_add_two] using homega'
          exact chromaticNumber_eq_cliqueNum_case2 hn h2k2' hp4k' hno_ah' hno_comp q'
            hb0 (Nat.lt_succ_iff.mp hb1) (Nat.lt_succ_iff.mp hb4) homega_case2 hih

/-- **Lemma 3 (`\label{thm:big_antihole}`)**: For every positive integer `n ≥ 1`, there exists
a constant `c : ℕ` such that every finite `(2K₂, P₄ ∨ Kₙ)`-free graph `G` containing an antihole
on `6` or more vertices satisfies `χ(G) ≤ c`. -/
theorem exists_chromaticNumber_bound_of_hasAntiholeGe_six (n : ℕ) (hn : 1 ≤ n) :
    ∃ c : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree twoK2Graph →
      G.IsInducedSubgraphFree (p4JoinClique n) →
      HasAntiholeGe G 6 →
      G.chromaticNumber ≤ (c : ℕ∞) := by
  refine ⟨Nat.choose (bigAntiholeCliqueBound n + 1) 2, fun V _ G h2k2 hp4k hah ↦ ?_⟩
  have hchi := isChiBoundedForWith_twoK2Graph V G h2k2
  have hcl := cliqueNum_le_bigAntiholeCliqueBound hn h2k2 hp4k hah
  exact hchi.trans (Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.add_le_add_right hcl 1)))

/-- **Theorem 8 (`\label{thm:c5}`, threshold form)**: For every positive integer `n ≥ 1`, there
exists `g : ℕ` such that every finite `(2K₂, P₄ ∨ Kₙ)`-free graph `G` with no antihole on `6` or
more vertices and `ω(G) ≥ g` satisfies `χ(G) = ω(G)`. -/
theorem exists_threshold_chromaticNumber_eq_cliqueNum_of_no_antiholeGe_six (n : ℕ) (hn : 1 ≤ n) :
    ∃ g : ℕ, ∀ (V : Type) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree twoK2Graph →
      G.IsInducedSubgraphFree (p4JoinClique n) →
      ¬ HasAntiholeGe G 6 →
      g ≤ G.cliqueNum →
      G.chromaticNumber = (G.cliqueNum : ℕ∞) :=
  ⟨c5Threshold n, fun _ _ G h2k2 hp4k hno_ah homega ↦
    chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six
      hn G h2k2 hp4k hno_ah homega⟩

/-- **Theorem 8 (`\label{thm:c5}`, near-optimal colourability form)**: For every positive integer
`n ≥ 1`, the family of `(2K₂, P₄ ∨ Kₙ)`-free graphs containing no antiholes on `6` or more
vertices is near-optimal colourable. -/
theorem isNearOptimalColorable_twoK2_p4JoinClique_no_antiholeGe_six (n : ℕ) (hn : 1 ≤ n) :
    IsNearOptimalColorable
      (fun {V} (G : SimpleGraph V) ↦
        G.IsInducedSubgraphFree twoK2Graph ∧
          G.IsInducedSubgraphFree (p4JoinClique n) ∧
          ¬ HasAntiholeGe G 6) := by
  have hchi : IsChiBoundedClass
      (fun {V} (G : SimpleGraph V) ↦
        G.IsInducedSubgraphFree twoK2Graph ∧
          G.IsInducedSubgraphFree (p4JoinClique n) ∧
          ¬ HasAntiholeGe G 6) :=
    ⟨fun ω ↦ Nat.choose (ω + 1) 2, fun V _ G hG ↦ isChiBoundedForWith_twoK2Graph V G hG.1⟩
  rw [isNearOptimalColorable_iff_exists_forall_cliqueNum_ge hchi]
  exact ⟨c5Threshold n, fun _ _ G ⟨h2k2, hp4k, hno_ah⟩ homega ↦
    chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six
      hn G h2k2 hp4k hno_ah homega⟩

/-- **Theorem 7 (`\label{thm:2k2p4kp}`)**: For every positive integer `n ≥ 1`, the family of
`(2K₂, P₄ ∨ Kₙ)`-free graphs is near-optimal colourable. -/
theorem isNearOptimalColorable_twoK2_p4JoinClique (n : ℕ) (hn : 1 ≤ n) :
    IsNearOptimalColorable (FreePairGraphClass twoK2Graph (p4JoinClique n)) := by
  have hchi : IsChiBoundedClass (FreePairGraphClass twoK2Graph (p4JoinClique n)) :=
    ⟨fun ω ↦ Nat.choose (ω + 1) 2, fun V _ G hG ↦ isChiBoundedForWith_twoK2Graph V G hG.1⟩
  rw [isNearOptimalColorable_iff_exists_forall_cliqueNum_ge hchi]
  refine ⟨max (bigAntiholeCliqueBound n + 1) (c5Threshold n), fun V _ G ⟨h2k2, hp4k⟩ homega ↦ ?_⟩
  by_cases hah : HasAntiholeGe G 6
  · have hle := cliqueNum_le_bigAntiholeCliqueBound hn h2k2 hp4k hah
    have hgt := (le_max_left _ _).trans homega
    omega
  · exact chromaticNumber_eq_cliqueNum_of_twoK2_p4JoinClique_free_of_not_hasAntiholeGe_six
      hn G h2k2 hp4k hah ((le_max_right _ _).trans homega)

end TheoremC5And2K2P4Kn

/-! ### 2. Single-Graph Characterization (`\label{sec:intro}`, lines 135–136) -/

section LinearBoundObservation

private lemma exists_isCycle_of_cycleGraph_embedding {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 3 ≤ m) (f : cycleGraph m ↪g G) :
    ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = m := by
  have aux : ∀ (k : ℕ) (g : cycleGraph (k + 3) ↪g G),
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ p.length = k + 3 := fun k g ↦
    ⟨g 0, (cycleGraph.cycle (n := k)).map g.toHom,
      cycleGraph.isCycle_cycle.map g.injective, by simp⟩
  have hm_eq : m - 3 + 3 = m := by omega
  obtain ⟨u, p, hp, hlen⟩ := aux (m - 3) (by rw [hm_eq]; exact f)
  exact ⟨u, p, hp, hlen.trans hm_eq⟩

/-- **Observation 1 (`\label{obs:linearbound}`, positive direction)**: If `H` is an induced
subgraph of `P₄`, then `Free(H)` has the optimal `χ`-binding function `ω ↦ ω`. -/
theorem isChiBoundedForWith_id_of_isIndContained_pathGraph_four {W : Type*}
    {H : SimpleGraph W} (hH : H ⊴ pathGraph 4) :
    H.IsChiBoundedForWith id := by
  intro V _ G hG
  simpa using isNearOptimalColorableForWith_pathGraph_four V G (hG.mono_right hH)

/-- **Observation 1 (`\label{obs:linearbound}`, negative direction)**: If `H` is not an induced
subgraph of `P₄`, then `Free(H)` admits no linear `χ`-binding function `ω ↦ a * ω + b`. -/
theorem not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four {W : Type*} [Finite W]
    {H : SimpleGraph W} (hnot_p4 : ¬ (H ⊴ pathGraph 4)) :
    ¬ ∃ a b : ℕ, H.IsChiBoundedForWith (fun ω ↦ a * ω + b) := by
  classical
  rintro ⟨a, b, hlin⟩
  by_cases hacyc : H.IsAcyclic
  · -- `H` is a forest not induced in `P₄`; by `lem:2k23k1`, `H ≃g 2K₂` or `3K₁ ⊴ H`.
    -- Using Erdős's high-girth small-independence theorem with `g = 5` and `k = 2 * (a + b + 1)`,
    -- the complement `G = G₀ᶜ` is `(2K₂, 3K₁)`-free (hence `H`-free) with `χ(G) > a * ω(G) + b`.
    let k : ℕ := 2 * (a + b + 1)
    obtain ⟨n, G₀, hn_pos, heg5, hk_ind⟩ :=
      exists_egirth_ge_and_mul_indepNum_lt 5 (by omega : 1 ≤ k)
    let G : SimpleGraph (Fin n) := G₀ᶜ
    have hcf3_G₀ : G₀.CliqueFree 3 :=
      cliqueFree_of_lt_egirth (by decide) (lt_of_lt_of_le (Nat.cast_lt.mpr (by decide)) heg5)
    have hfree_c4 : G₀.IsInducedSubgraphFree (cycleGraph 4) := by
      rintro ⟨f⟩
      obtain ⟨_, p, hp, hlen⟩ := exists_isCycle_of_cycleGraph_embedding (by decide) f
      have hle_eg : G₀.egirth ≤ (4 : ℕ∞) := by simpa [hlen] using hp.egirth_le_length
      have hcast : ((5 : ℕ) : ℕ∞) ≤ (4 : ℕ∞) := heg5.trans hle_eg
      exact absurd (WithTop.coe_le_coe.mp hcast) (by decide)
    have hfree_3k1 : G.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := by
      rintro ⟨f⟩
      refine hcf3_G₀ (Finset.univ.image f) ⟨fun x hx y hy hxy ↦ ?_,
        by rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      have hnot := mt f.map_adj_iff.mp (by simp : ¬ (⊥ : SimpleGraph (Fin 3)).Adj i j)
      rw [compl_adj, not_and_or, not_not] at hnot
      rcases hnot with h1 | h2
      · exact absurd h1 hxy
      · exact not_not.mp h2
    have hfree_2k2 : G.IsInducedSubgraphFree twoK2Graph := by
      have hc4_compl : G.IsInducedSubgraphFree (cycleGraph 4)ᶜ :=
        (isInducedSubgraphFree_compl_iff G₀ (cycleGraph 4)).mpr hfree_c4
      exact (twoK2GraphIsoComplCycleFour.isInducedSubgraphFree_iff_right G).mpr hc4_compl
    have hfree_H : G.IsInducedSubgraphFree H := by
      by_cases h3k1 : H.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))
      · rcases isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free hacyc h3k1 with
          ⟨⟨e⟩⟩ | hp4
        · exact (e.isInducedSubgraphFree_iff_right G).mpr hfree_2k2
        · exact absurd hp4 hnot_p4
      · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at h3k1
        obtain ⟨emb3⟩ := h3k1
        exact hfree_3k1.mono_right ⟨emb3⟩
    have homega_eq : G.cliqueNum = G₀.indepNum := by
      apply le_antisymm
      · obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
        rw [← hs.card_eq]
        refine IsIndepSet.card_le_indepNum (t := s) fun {x} hx {y} hy hxy hadj ↦ ?_
        have hcl := hs.isClique (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
        dsimp [G] at hcl
        exact hcl.2 hadj
      · obtain ⟨s, hs⟩ := G₀.exists_isNIndepSet_indepNum
        rw [← hs.card_eq]
        exact IsClique.card_le_cliqueNum fun x hx y hy hxy ↦
          ⟨hxy, hs.isIndepSet hx hy hxy⟩
    have homega_pos : 1 ≤ G.cliqueNum := by
      have hcl : G.IsClique (({⟨0, hn_pos⟩} : Finset (Fin n)) : Set (Fin n)) := by simp
      simpa using hcl.card_le_cliqueNum
    have hchi_bound := hlin (Fin n) G hfree_H
    have hcol : G.Colorable (a * G.cliqueNum + b) :=
      chromaticNumber_le_iff_colorable.mp hchi_bound
    obtain ⟨c⟩ := hcol
    have hfiber_le (q : Fin (a * G.cliqueNum + b)) :
        (Finset.univ.filter fun v : Fin n ↦ c v = q).card ≤ 2 := by
      by_contra! hgt
      obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
      obtain ⟨x, y, z, hxy, hxz, hyz, ht_eq⟩ := Finset.card_eq_three.mp hcard
      have hx := hts (ht_eq ▸ Finset.mem_insert_self x {y, z})
      have hy := hts (ht_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self y {z}))
      have hz := hts (ht_eq ▸ Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
      have hcx : c x = q := (Finset.mem_filter.mp hx).2
      have hcy : c y = q := (Finset.mem_filter.mp hy).2
      have hcz : c z = q := (Finset.mem_filter.mp hz).2
      have hna_xy : ¬ G.Adj x y := fun h ↦ c.valid h (hcx.trans hcy.symm)
      have hna_xz : ¬ G.Adj x z := fun h ↦ c.valid h (hcx.trans hcz.symm)
      have hna_yz : ¬ G.Adj y z := fun h ↦ c.valid h (hcy.trans hcz.symm)
      have hG0_xy : G₀.Adj x y := by by_contra hna; exact hna_xy ⟨hxy, hna⟩
      have hG0_xz : G₀.Adj x z := by by_contra hna; exact hna_xz ⟨hxz, hna⟩
      have hG0_yz : G₀.Adj y z := by by_contra hna; exact hna_yz ⟨hyz, hna⟩
      exact hcf3_G₀ {x, y, z} ⟨by
        simp only [Finset.coe_insert, Finset.coe_singleton]; intro u hu v hv huv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        exacts [absurd rfl huv, hG0_xy, hG0_xz, hG0_xy.symm, absurd rfl huv, hG0_yz,
          hG0_xz.symm, hG0_yz.symm, absurd rfl huv],
        by rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]⟩
    have hn_le : n ≤ 2 * (a * G.cliqueNum + b) := by
      have hsum := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ)
        (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      calc n = ∑ q ∈ (Finset.univ : Finset (Fin (a * G.cliqueNum + b))),
              (Finset.univ.filter fun v : Fin n ↦ c v = q).card := hsum
        _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin (a * G.cliqueNum + b))), 2 :=
              Finset.sum_le_sum fun q _ ↦ hfiber_le q
        _ = 2 * (a * G.cliqueNum + b) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    have hmul_le : a * G.cliqueNum + b ≤ (a + b) * G.cliqueNum := by nlinarith
    dsimp [k] at hk_ind
    rw [← homega_eq] at hk_ind
    nlinarith
  · obtain ⟨m, hm3, ⟨fC⟩⟩ := exists_cycleGraph_embedding_of_not_isAcyclic hacyc
    obtain ⟨n, G, hG_nac, hg, hchi⟩ :=
      exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge (max (m + 1) 4) (a * 2 + b + 1)
    have heg : (max (m + 1) 4 : ℕ∞) ≤ G.egirth := by
      rw [egirth_eq_coe_girth_of_not_isAcyclic hG_nac]
      exact WithTop.coe_le_coe.mpr hg
    have hfree_H : G.IsInducedSubgraphFree H := by
      rintro ⟨fH⟩
      obtain ⟨_, p, hp, hlen⟩ := exists_isCycle_of_cycleGraph_embedding hm3 (fH.comp fC)
      have hle_eg : G.egirth ≤ (m : ℕ∞) := by simpa [hlen] using hp.egirth_le_length
      have hcast : ((max (m + 1) 4 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := heg.trans hle_eg
      have hle := WithTop.coe_le_coe.mp hcast
      have hmax := le_max_left (m + 1) 4
      omega
    have hcf3 : G.CliqueFree 3 :=
      cliqueFree_of_lt_egirth (by decide)
        (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 3 < max (m + 1) 4)) heg)
    have homega_le2 : G.cliqueNum ≤ 2 := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      rw [← hs.card_eq]
      by_contra! hgt
      obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
      exact hcf3 t ⟨fun u hu v hv huv ↦ hs.isClique (hts hu) (hts hv) huv, hcard⟩
    have hbound := hlin (Fin n) G hfree_H
    have htot := hchi.trans hbound
    have hnat : a * 2 + b + 1 ≤ a * G.cliqueNum + b := by exact_mod_cast htot
    nlinarith

/-- **Corollary of Observation 1 (`\label{sec:intro}`, line 122)**: For every finite graph `H`,
the family of `H`-free graphs is near-optimal colourable if and only if `H` is an induced subgraph
of `P₄`. -/
theorem isNearOptimalColorableFor_iff_isIndContained_pathGraph_four {W : Type*} [Finite W]
    (H : SimpleGraph W) :
    H.IsNearOptimalColorableFor ↔ H ⊴ pathGraph 4 := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_,
    fun hH ↦ ⟨0, isChiBoundedForWith_id_of_isIndContained_pathGraph_four hH⟩⟩
  by_contra hnot
  refine not_exists_linear_chiBound_of_not_isIndContained_pathGraph_four hnot ⟨1, c, ?_⟩
  intro V _ G hG
  have hb := hc V G hG
  have hmax : max c G.cliqueNum ≤ 1 * G.cliqueNum + c := by omega
  exact hb.trans (Nat.cast_le.mpr hmax)

end LinearBoundObservation

/-! ### 3. Theorem 2 (`\label{thm:dividing}`): Dichotomy for `(H₁, H₂)`-Free Graphs -/

section TheoremDividing

/-- **Theorem 2(1) (`\label{thm:dividing}`)**: If `H₁` or `H₂` is an induced subgraph of `P₄`, then
the family of `(H₁, H₂)`-free graphs is near-optimal colourable. -/
theorem thm_dividing_one {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h : H₁ ⊴ pathGraph 4 ∨ H₂ ⊴ pathGraph 4) :
    IsNearOptimalColorable (FreePairGraphClass H₁ H₂) := by
  rcases h with h₁ | h₂
  · exact (isNearOptimalColorableFor_pathGraph_four.mono_left h₁).mono fun _ _ hG ↦ hG.1
  · exact (isNearOptimalColorableFor_pathGraph_four.mono_left h₂).mono fun _ _ hG ↦ hG.2

/-- **Theorem 2(2) (`\label{thm:dividing}`)**: If neither `H₁` nor `H₂` is a forest, then the
family of `(H₁, H₂)`-free graphs is not near-optimal colourable. -/
theorem thm_dividing_two {W₁ W₂ : Type*} (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁ : ¬ H₁.IsAcyclic) (h₂ : ¬ H₂.IsAcyclic) :
    ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂) := by
  rintro ⟨c, hc⟩
  obtain ⟨m₁, hm₁, ⟨f₁⟩⟩ := exists_cycleGraph_embedding_of_not_isAcyclic h₁
  obtain ⟨m₂, hm₂, ⟨f₂⟩⟩ := exists_cycleGraph_embedding_of_not_isAcyclic h₂
  obtain ⟨n, G, hG_nac, hg, hchi⟩ :=
    exists_not_isAcyclic_and_girth_ge_and_chromaticNumber_ge
      (max (max m₁ m₂ + 1) 4) (max c 2 + 1)
  have heg : (max (max m₁ m₂ + 1) 4 : ℕ∞) ≤ G.egirth := by
    rw [egirth_eq_coe_girth_of_not_isAcyclic hG_nac]
    exact WithTop.coe_le_coe.mpr hg
  have hfree₁ : G.IsInducedSubgraphFree H₁ := by
    rintro ⟨fH⟩
    obtain ⟨_, p, hp, hlen⟩ := exists_isCycle_of_cycleGraph_embedding hm₁ (fH.comp f₁)
    have hle_eg : G.egirth ≤ (m₁ : ℕ∞) := by simpa [hlen] using hp.egirth_le_length
    have hcast : ((max (max m₁ m₂ + 1) 4 : ℕ) : ℕ∞) ≤ (m₁ : ℕ∞) := heg.trans hle_eg
    have hle := WithTop.coe_le_coe.mp hcast
    have := ((le_max_left m₁ m₂).trans (Nat.le_succ _)).trans
      ((le_max_left (max m₁ m₂ + 1) 4).trans hle)
    omega
  have hfree₂ : G.IsInducedSubgraphFree H₂ := by
    rintro ⟨fH⟩
    obtain ⟨_, p, hp, hlen⟩ := exists_isCycle_of_cycleGraph_embedding hm₂ (fH.comp f₂)
    have hle_eg : G.egirth ≤ (m₂ : ℕ∞) := by simpa [hlen] using hp.egirth_le_length
    have hcast : ((max (max m₁ m₂ + 1) 4 : ℕ) : ℕ∞) ≤ (m₂ : ℕ∞) := heg.trans hle_eg
    have hle := WithTop.coe_le_coe.mp hcast
    have := ((le_max_right m₁ m₂).trans (Nat.le_succ _)).trans
      ((le_max_left (max m₁ m₂ + 1) 4).trans hle)
    omega
  have hcf3 : G.CliqueFree 3 :=
    cliqueFree_of_lt_egirth (by decide)
      (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : 3 < max (max m₁ m₂ + 1) 4)) heg)
  have homega_le2 : G.cliqueNum ≤ 2 := by
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    rw [← hs.card_eq]
    by_contra! hgt
    obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
    exact hcf3 t ⟨fun u hu v hv huv ↦ hs.isClique (hts hu) (hts hv) huv, hcard⟩
  have hbound := hc (Fin n) G ⟨hfree₁, hfree₂⟩
  have htot := hchi.trans hbound
  have hnat : max c 2 + 1 ≤ max c G.cliqueNum := by exact_mod_cast htot
  omega

private lemma isInducedSubgraphFree_compl_cycleGraph_of_not_compl_isLinearForest
    {W : Type*} [Fintype W] {H : SimpleGraph W} {r : ℕ} (hr5 : 5 ≤ r)
    (hcard : Fintype.card W < r) (hnotLF : ¬ Hᶜ.IsLinearForest) :
    ((cycleGraph r)ᶜ).IsInducedSubgraphFree H := by
  classical
  rintro ⟨f⟩
  let fC : Hᶜ ↪g cycleGraph r := (complLeftEmbeddingEquiv (cycleGraph r) H).symm f
  have hnot_surj : ¬ Function.Surjective fC := fun hsurj ↦
    absurd (Fintype.card_le_of_surjective fC hsurj) (by simp only [Fintype.card_fin]; omega)
  have hex_not_mem : ∃ v₀ : Fin r, ∀ y : W, fC y ≠ v₀ := by
    by_contra! hall
    exact hnot_surj hall
  obtain ⟨v₀, hv₀⟩ := hex_not_mem
  have hacyc_Hc : Hᶜ.IsAcyclic := by
    intro x w hw
    let w' := w.map fC.toHom
    have hw' : w'.IsCycle := hw.map (f := fC.toHom) fC.injective
    have hlen : w'.length = r := by
      have hle1 := hw'.egirth_le_length
      rw [egirth_cycleGraph_of_three_le (by omega)] at hle1
      have hle1_nat := WithTop.coe_le_coe.mp hle1
      have hnd : w'.support.tail.Nodup := hw'.support_nodup
      have hlen_tail : w'.support.tail.length = w'.length := by
        rw [List.length_tail, Walk.length_support]; simp
      have hle2 : w'.length ≤ r := by
        rw [← hlen_tail]
        simpa using hnd.length_le_card
      omega
    have huniv : w'.support.tail.toFinset = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [List.toFinset_card_of_nodup hw'.support_nodup, List.length_tail, Walk.length_support]
      simp [hlen]
    have hmem : v₀ ∈ w'.support.tail :=
      List.mem_toFinset.mp (huniv ▸ Finset.mem_univ v₀)
    have hmem_map : v₀ ∈ w.support.map fC.toHom := by
      rw [← Walk.support_map]
      exact List.mem_of_mem_tail hmem
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hmem_map
    exact hv₀ y hy
  have hclaw_Hc : Hᶜ.IsInducedSubgraphFree (optionStarGraph 3) := by
    rintro ⟨fClaw⟩
    let g := fC.comp fClaw
    have h0 : (cycleGraph r).Adj (g none) (g (some 0)) := g.map_adj_iff.mpr (by simp)
    have h1 : (cycleGraph r).Adj (g none) (g (some 1)) := g.map_adj_iff.mpr (by simp)
    have h2 : (cycleGraph r).Adj (g none) (g (some 2)) := g.map_adj_iff.mpr (by simp)
    have : NeZero r := ⟨by omega⟩
    have hcycle_adj : ∀ {u v : Fin r}, (cycleGraph r).Adj u v → v = u - 1 ∨ v = u + 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      intro u v huv
      have hm_mem : v ∈ (cycleGraph (m + 2)).neighborSet u := huv
      rw [cycleGraph_neighborSet] at hm_mem
      exact hm_mem
    have hm0 := hcycle_adj h0
    have hm1 := hcycle_adj h1
    have hm2 := hcycle_adj h2
    have hne01 : g (some 0) ≠ g (some 1) := g.injective.ne (by decide)
    have hne02 : g (some 0) ≠ g (some 2) := g.injective.ne (by decide)
    have hne12 : g (some 1) ≠ g (some 2) := g.injective.ne (by decide)
    rcases hm0 with h0' | h0' <;> rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2'
    · exact hne01 (h0'.trans h1'.symm)
    · exact hne01 (h0'.trans h1'.symm)
    · exact hne02 (h0'.trans h2'.symm)
    · exact hne12 (h1'.trans h2'.symm)
    · exact hne12 (h1'.trans h2'.symm)
    · exact hne02 (h0'.trans h2'.symm)
    · exact hne01 (h0'.trans h1'.symm)
    · exact hne01 (h0'.trans h1'.symm)
  exact hnotLF ((isLinearForest_iff_isAcyclic_and_optionStarGraph_three_free Hᶜ).mpr
    ⟨hacyc_Hc, hclaw_Hc⟩)

/-- **Theorem 2(3) (`\label{thm:dividing}`)**: If neither `H₁` nor `H₂` is the complement of a
linear forest, then the family of `(H₁, H₂)`-free graphs is not near-optimal colourable. -/
theorem thm_dividing_three {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁ : ¬ H₁ᶜ.IsLinearForest) (h₂ : ¬ H₂ᶜ.IsLinearForest) :
    ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂) := by
  classical
  cases nonempty_fintype W₁
  cases nonempty_fintype W₂
  rintro ⟨c, hc⟩
  let m : ℕ := max (Fintype.card W₁) (Fintype.card W₂)
  let k : ℕ := max (max c 2) m
  let r : ℕ := 2 * k + 1
  let L : SimpleGraph (Fin r) := (cycleGraph r)ᶜ
  have hr5 : 5 ≤ r := by omega
  have hodd : Odd r := ⟨k, rfl⟩
  have hL_in : FreePairGraphClass H₁ H₂ L :=
    ⟨isInducedSubgraphFree_compl_cycleGraph_of_not_compl_isLinearForest hr5 (by omega) h₁,
     isInducedSubgraphFree_compl_cycleGraph_of_not_compl_isLinearForest hr5 (by omega) h₂⟩
  have hbound := hc (Fin r) L hL_in
  have homegaL : L.cliqueNum = k := by
    have h := cliqueNum_compl_cycleGraph_eq_div_two (r := r) (by omega)
    dsimp [L, r] at h ⊢
    omega
  have hnot_col : ¬ L.Colorable k :=
    PaperLib.SimpleGraph.not_colorable_compl_cycleGraph_of_odd_five_le (k := k) (by omega)
  have hchiL : (k + 1 : ℕ∞) ≤ L.chromaticNumber := by
    by_contra! hlt
    have hle : L.chromaticNumber ≤ (k : ℕ∞) := Order.le_of_lt_add_one hlt
    exact hnot_col (chromaticNumber_le_iff_colorable.mp hle)
  have htot := hchiL.trans hbound
  rw [homegaL] at htot
  have hnat : k + 1 ≤ max c k := by exact_mod_cast htot
  omega

/-- **Theorem 2(4.1) (`\label{thm:dividing}`)**: If `H₁` is a forest, `H₂` is a complement of a
linear forest, neither `H₁` nor `H₂` is an induced subgraph of `P₄`, and `H₂` is not isomorphic
to `P₄ ∨ Kₙ`, `(K₂ + K₁) ∨ Kₙ`, `Kₙ - e`, or `Kₙ` for any `n`, then the family of
`(H₁, H₂)`-free graphs is not near-optimal colourable. -/
theorem thm_dividing_four_one {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁_acyc : H₁.IsAcyclic) (h₂_lf : H₂ᶜ.IsLinearForest)
    (h₁_not_p4 : ¬ (H₁ ⊴ pathGraph 4)) (_h₂_not_p4 : ¬ (H₂ ⊴ pathGraph 4))
    (h₂_not_list : ∀ n : ℕ,
      IsEmpty (H₂ ≃g p4JoinClique n) ∧
      IsEmpty (H₂ ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
        (⊤ : SimpleGraph (Fin n))) ∧
      IsEmpty (H₂ ≃g completeGraphMinusEdge n) ∧
      IsEmpty (H₂ ≃g (⊤ : SimpleGraph (Fin n)))) :
    ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂) := by
  have hH₂_has_c4 : ¬ H₂.IsInducedSubgraphFree (cycleGraph 4) := by
    intro hC4
    obtain ⟨_, n, hcases⟩ := compl_linearForest_fourCycleFree_cases h₂_lf hC4
    rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    exacts [(h₂_not_list n).1.false e, (h₂_not_list n).2.1.false e,
      (h₂_not_list (n + 2)).2.2.1.false e, (h₂_not_list n).2.2.2.false e]
  rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hH₂_has_c4
  obtain ⟨fC4⟩ := hH₂_has_c4
  rintro ⟨c, hc⟩
  let X := c5JoinClique c
  have hX_free := c5JoinClique_forbidden_free c
  have hX_H₁ : X.IsInducedSubgraphFree H₁ := by
    by_cases h3k1 : H₁.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3))
    · rcases isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free h₁_acyc h3k1 with
        ⟨⟨e⟩⟩ | hp4
      · exact (e.isInducedSubgraphFree_iff_right X).mpr hX_free.1
      · exact absurd hp4 h₁_not_p4
    · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at h3k1
      obtain ⟨e3⟩ := h3k1
      exact hX_free.2.1.mono_right ⟨e3⟩
  have hX_H₂ : X.IsInducedSubgraphFree H₂ := fun ⟨hH₂⟩ ↦
    ((isInducedSubgraphFree_iff X (cycleGraph 4)).mp hX_free.2.2).false (hH₂.comp fC4)
  have hbound := hc (Fin 5 ⊕ Fin c) X ⟨hX_H₁, hX_H₂⟩
  rw [chromaticNumber_c5JoinClique, cliqueNum_c5JoinClique] at hbound
  have hnat : c + 3 ≤ max c (c + 2) := by exact_mod_cast hbound
  omega

/-- Helper: `(K₂ + K₁) ∨ K_n` embeds as an induced subgraph into `P₄ ∨ K_n`. -/
theorem k2PlusK1JoinClique_isIndContained_p4JoinClique (n : ℕ) :
    ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
        (⊤ : SimpleGraph (Fin n)) ⊴ p4JoinClique n := by
  let fn : (Fin 2 ⊕ Fin 1) ⊕ Fin n → Fin 4 ⊕ Fin n := fun
    | .inl (.inl 0) => .inl 0
    | .inl (.inl 1) => .inl 1
    | .inl (.inr 0) => .inl 3
    | .inr j => .inr j
  refine ⟨⟨⟨fn, fun x y h ↦ ?_⟩, fun {x y} ↦ ?_⟩⟩
  · rcases x with (a | b) | j <;> rcases y with (c | d) | k
    · fin_cases a <;> fin_cases c <;> simp [fn] at h ⊢
    · fin_cases a <;> fin_cases d <;> simp [fn] at h
    · fin_cases a <;> simp [fn] at h
    · fin_cases b; fin_cases c <;> simp [fn] at h
    · fin_cases b; fin_cases d; rfl
    · fin_cases b; simp [fn] at h
    · fin_cases c <;> simp [fn] at h
    · fin_cases d; simp [fn] at h
    · simp only [fn, Sum.inr.injEq] at h
      exact congrArg Sum.inr h
  · change (p4JoinClique n).Adj (fn x) (fn y) ↔
      (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
        (⊤ : SimpleGraph (Fin n))).Adj x y
    rcases x with (a | b) | j <;> rcases y with (c | d) | k
    · fin_cases a <;> fin_cases c <;> simp [fn, pathGraph_adj]
    · fin_cases a <;> fin_cases d <;> simp [fn, pathGraph_adj]
    · fin_cases a <;> simp [fn]
    · fin_cases b; fin_cases c <;> simp [fn, pathGraph_adj]
    · fin_cases b; fin_cases d; simp [fn]
    · fin_cases b; simp [fn]
    · fin_cases c <;> simp [fn]
    · fin_cases d; simp [fn]
    · simp [fn]

/-- **Theorem 2(4.2) (`\label{thm:dividing}`)**: If `H₁` is a forest, `H₂` is a complement of a
linear forest, neither `H₁` nor `H₂` is an induced subgraph of `P₄`, and `H₂` is isomorphic to
`P₄ ∨ Kₙ` or `(K₂ + K₁) ∨ K_{n+1}` for some `n ≥ 1`, then the family of `(H₁, H₂)`-free graphs
is near-optimal colourable if and only if `H₁` is isomorphic to `2K₂`. -/
theorem thm_dividing_four_two {W₁ W₂ : Type*} [Finite W₁]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂)
    (h₁_acyc : H₁.IsAcyclic) (_h₂_lf : H₂ᶜ.IsLinearForest)
    (h₁_not_p4 : ¬ (H₁ ⊴ pathGraph 4)) (_h₂_not_p4 : ¬ (H₂ ⊴ pathGraph 4))
    (h₂_form : ∃ n ≥ 1,
      Nonempty (H₂ ≃g p4JoinClique n) ∨
      Nonempty (H₂ ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
        (⊤ : SimpleGraph (Fin (n + 1))))) :
    IsNearOptimalColorable (FreePairGraphClass H₁ H₂) ↔ Nonempty (H₁ ≃g twoK2Graph) := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨e₁⟩ ↦ ?_⟩
  · by_contra hnot_2k2
    have hnot_3k1 : ¬ H₁.IsInducedSubgraphFree (⊥ : SimpleGraph (Fin 3)) := fun h3 ↦
      (isTwoK2_or_isIndContained_pathGraph_four_of_isAcyclic_of_threeK1Free h₁_acyc h3).elim
        hnot_2k2 h₁_not_p4
    rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hnot_3k1
    obtain ⟨e3⟩ := hnot_3k1
    obtain ⟨n, hn, h₂_cases⟩ := h₂_form
    let m := max c 1
    let Y := blowupC5TwoNonadj m
    have hY_free := blowupC5TwoNonadj_forbidden_free m
    have hY_H₁ : Y.IsInducedSubgraphFree H₁ := hY_free.2.2.1.mono_right ⟨e3⟩
    have hY_H₂ : Y.IsInducedSubgraphFree H₂ := by
      rcases h₂_cases with ⟨⟨e₂⟩⟩ | ⟨⟨e₂⟩⟩
      · exact (e₂.isInducedSubgraphFree_iff_right Y).mpr
          (isInducedSubgraphFree_p4JoinClique_mono hn hY_free.1)
      · let fn : (Fin 2 ⊕ Fin 1) ⊕ Fin 2 → (Fin 2 ⊕ Fin 1) ⊕ Fin (n + 1) := fun
          | .inl x => .inl x
          | .inr j => .inr ⟨j.val, by omega⟩
        let emb_join :
            (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
              (⊤ : SimpleGraph (Fin 2))) ↪g
            (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
              (⊤ : SimpleGraph (Fin (n + 1)))) :=
          { toEmbedding := ⟨fn, fun x y h ↦ by
              rcases x with a | j <;> rcases y with b | k
              · simp only [fn, Sum.inl.injEq] at h; exact congrArg Sum.inl h
              · simp only [fn, reduceCtorEq] at h
              · simp only [fn, reduceCtorEq] at h
              · simp only [fn, Sum.inr.injEq, Fin.ext_iff] at h
                exact congrArg Sum.inr (Fin.ext h)⟩
            map_rel_iff' {x y} := by
              change (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
                  (⊤ : SimpleGraph (Fin (n + 1)))).Adj (fn x) (fn y) ↔
                (((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
                  (⊤ : SimpleGraph (Fin 2))).Adj x y
              rcases x with a | j <;> rcases y with b | k <;> simp [fn, Fin.ext_iff] }
        exact (e₂.isInducedSubgraphFree_iff_right Y).mpr
          (hY_free.2.1.mono_right (hvnGraphIsoJoin.isIndContained.trans ⟨emb_join⟩))
    have hbound := hc (Fin 3 ⊕ (Fin m ⊕ Fin m)) Y ⟨hY_H₁, hY_H₂⟩
    rw [chromaticNumber_blowupC5TwoNonadj (by omega : 1 ≤ m),
      cliqueNum_blowupC5TwoNonadj (by omega : 1 ≤ m)] at hbound
    have hnat : m + 2 ≤ max c (m + 1) := by exact_mod_cast hbound
    omega
  · obtain ⟨n, hn, h₂_cases⟩ := h₂_form
    rcases h₂_cases with ⟨⟨e₂⟩⟩ | ⟨⟨e₂⟩⟩
    · exact (isNearOptimalColorable_twoK2_p4JoinClique n hn).mono_freePairGraphClass
        e₁.isIndContained e₂.isIndContained
    · exact (isNearOptimalColorable_twoK2_p4JoinClique (n + 1) (by omega)).mono_freePairGraphClass
        e₁.isIndContained
        (e₂.isIndContained.trans (k2PlusK1JoinClique_isIndContained_p4JoinClique (n + 1)))

/-- **Theorem 2 (`\label{thm:dividing}`, full characterization)**: Complete statement combining
parts (1), (2), (3), (4.1), and (4.2) for near-optimal colourability of `(H₁, H₂)`-free graphs. -/
theorem thm_dividing {W₁ W₂ : Type*} [Finite W₁] [Finite W₂]
    (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂) :
    ((H₁ ⊴ pathGraph 4 ∨ H₂ ⊴ pathGraph 4) →
      IsNearOptimalColorable (FreePairGraphClass H₁ H₂)) ∧
    ((¬ H₁.IsAcyclic ∧ ¬ H₂.IsAcyclic) →
      ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂)) ∧
    ((¬ H₁ᶜ.IsLinearForest ∧ ¬ H₂ᶜ.IsLinearForest) →
      ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂)) ∧
    ((H₁.IsAcyclic ∧ H₂ᶜ.IsLinearForest ∧
        ¬ (H₁ ⊴ pathGraph 4) ∧ ¬ (H₂ ⊴ pathGraph 4)) →
      ((∀ n : ℕ,
          IsEmpty (H₂ ≃g p4JoinClique n) ∧
          IsEmpty (H₂ ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
            (⊤ : SimpleGraph (Fin n))) ∧
          IsEmpty (H₂ ≃g completeGraphMinusEdge n) ∧
          IsEmpty (H₂ ≃g (⊤ : SimpleGraph (Fin n)))) →
        ¬ IsNearOptimalColorable (FreePairGraphClass H₁ H₂)) ∧
      ((∃ n ≥ 1,
          Nonempty (H₂ ≃g p4JoinClique n) ∨
          Nonempty (H₂ ≃g ((⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin 1))).join
            (⊤ : SimpleGraph (Fin (n + 1))))) →
        (IsNearOptimalColorable (FreePairGraphClass H₁ H₂) ↔ Nonempty (H₁ ≃g twoK2Graph)))) :=
  ⟨thm_dividing_one H₁ H₂,
   fun ⟨h₁, h₂⟩ ↦ thm_dividing_two H₁ H₂ h₁ h₂,
   fun ⟨h₁, h₂⟩ ↦ thm_dividing_three H₁ H₂ h₁ h₂,
   fun ⟨h₁_acyc, h₂_lf, h₁_np4, h₂_np4⟩ ↦
     ⟨thm_dividing_four_one H₁ H₂ h₁_acyc h₂_lf h₁_np4 h₂_np4,
      thm_dividing_four_two H₁ H₂ h₁_acyc h₂_lf h₁_np4 h₂_np4⟩⟩

end TheoremDividing

/-! ### 4. Residual Cases 1–3 and Equivalence with the Gyárfás Conjecture -/

section ResidualCasesAndGyarfas

/-- **Case 3 reduction (`\label{sec:intro}`, line 168)**: For every graph `H₁`, near-optimal
colourability of `(H₁, paw)`-free graphs is equivalent to near-optimal colourability of
`(H₁, K₃)`-free graphs (Case 1 at `n = 3`). -/
theorem case3_paw_reduces_to_case1_cliqueThree {W : Type*} (H₁ : SimpleGraph W) :
    IsNearOptimalColorable (FreePairGraphClass H₁ pawGraph) ↔
      IsNearOptimalColorable (FreePairGraphClass H₁ (⊤ : SimpleGraph (Fin 3))) :=
  isNearOptimalColorable_pawGraph_iff_cliqueThree H₁

/-- **Equivalence with the Gyárfás–Sumner Conjecture (`\label{sec:intro}`, line 168)**: The
Gyárfás–Sumner conjecture holds if and only if for every finite forest `H₁` that is not an
induced subgraph of `P₄` and every `n ≥ 3`, the family of `(H₁, Kₙ)`-free graphs (Case 1) is
near-optimal colourable. -/
theorem gyarfasSumnerConjecture_iff_forall_case1_isNearOptimalColorable :
    GyarfasSumnerConjecture ↔
      ∀ (W : Type) [Finite W] (H₁ : SimpleGraph W),
        H₁.IsAcyclic → ¬ (H₁ ⊴ pathGraph 4) →
        ∀ n : ℕ, 3 ≤ n →
          IsNearOptimalColorable (FreePairGraphClass H₁ (⊤ : SimpleGraph (Fin n))) := by
  rw [gyarfasSumnerConjecture_iff_forall_isAcyclic]
  refine ⟨fun hGS W _ H₁ hacyc _ n _ ↦
      (isChiBoundedFor_iff_forall_completeGraph_isNearOptimalColorable H₁).mp
        (hGS W H₁ hacyc) n,
    fun hCase1 W _ H₁ hacyc ↦ ?_⟩
  rw [isChiBoundedFor_iff_forall_completeGraph_isNearOptimalColorable]
  intro n
  by_cases hp4 : H₁ ⊴ pathGraph 4
  · exact thm_dividing_one H₁ (⊤ : SimpleGraph (Fin n)) (Or.inl hp4)
  · by_cases hn3 : 3 ≤ n
    · exact hCase1 W H₁ hacyc hp4 n hn3
    · have hle3 : (⊤ : SimpleGraph (Fin n)) ⊴ (⊤ : SimpleGraph (Fin 3)) :=
        ⟨⟨⟨fun i ↦ ⟨i.val, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, by simp⟩⟩
      exact (hCase1 W H₁ hacyc hp4 3 le_rfl).mono_freePairGraphClass ⟨Embedding.refl⟩ hle3

end ResidualCasesAndGyarfas

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness for Theorem 7 (`\label{thm:2k2p4kp}`): the `5`-cycle `cycleGraph 5`
belongs to `FreePairGraphClass twoK2Graph (p4JoinClique 1)` and satisfies `χ(C₅) = 3` and
`ω(C₅) = 2`. -/
theorem cycleGraph_five_in_twoK2_gem_free :
    FreePairGraphClass twoK2Graph (p4JoinClique 1) (cycleGraph 5) ∧
      (cycleGraph 5).cliqueNum = 2 ∧ (cycleGraph 5).chromaticNumber = 3 := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [isInducedSubgraphFree_iff]; exact isEmpty_twoK2Graph_embedding_cycleGraph_five
  · rintro ⟨f⟩
    have h4 : 5 ≤ Fintype.card (Fin 4 ⊕ Fin 1) := by decide
    have hle := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at hle
    -- `p4JoinClique 1` has `5` vertices and a universal vertex `.inr 0` of degree `4`, whereas
    -- every vertex of `cycleGraph 5` has degree `2`.
    let iso : p4JoinClique 1 ≃g cycleGraph 5 :=
      { toEquiv := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
          ⟨f.injective, by decide⟩)
        map_rel_iff' := f.map_rel_iff' }
    have hdeg0 : (p4JoinClique 1).degree (.inr 0) = 4 := by decide
    have hdeg : (cycleGraph 5).degree (iso (.inr 0)) = 4 :=
      (iso.degree_eq (.inr 0)).trans hdeg0
    have hdeg2 : (cycleGraph 5).degree (iso (.inr 0)) = 2 := by
      generalize hx : iso (.inr 0) = x
      fin_cases x <;> decide
    omega
  · apply le_antisymm
    · obtain ⟨s, hs⟩ := (cycleGraph 5).exists_isNClique_cliqueNum
      rw [← hs.card_eq]
      by_contra! hgt
      obtain ⟨t, hts, hcard⟩ := Finset.exists_subset_card_eq hgt
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
      have hadj_ab := hs.isClique (hts (by simp)) (hts (by simp)) hab
      have hadj_ac := hs.isClique (hts (by simp)) (hts (by simp)) hac
      have hadj_bc := hs.isClique (hts (by simp)) (hts (by simp)) hbc
      have hno3 : ∀ x y z : Fin 5,
          (cycleGraph 5).Adj x y → (cycleGraph 5).Adj x z → (cycleGraph 5).Adj y z → False := by
        decide
      exact hno3 a b c hadj_ab hadj_ac hadj_bc
    · have hcl : (cycleGraph 5).IsClique (({0, 1} : Finset (Fin 5)) : Set (Fin 5)) := by decide
      simpa using hcl.card_le_cliqueNum
  · apply le_antisymm
    · refine chromaticNumber_le_iff_colorable.mpr ⟨Coloring.mk
        (fun | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1 | 4 => 2) ?_⟩
      intro i j hadj
      fin_cases i <;> fin_cases j <;>
        simp_all only [Fin.isValue, ne_eq, not_true_eq_false] <;> revert hadj <;> decide
    · rcases hchi : (cycleGraph 5).chromaticNumber with _ | k
      · exact le_top
      · have hnot2 : ¬ (cycleGraph 5).chromaticNumber ≤ (2 : ℕ) := by
          rw [chromaticNumber_le_iff_colorable]; rintro ⟨c⟩
          have h01 : c 0 ≠ c 1 := c.valid (by decide)
          have h12 : c 1 ≠ c 2 := c.valid (by decide)
          have h23 : c 2 ≠ c 3 := c.valid (by decide)
          have h34 : c 3 ≠ c 4 := c.valid (by decide)
          have h40 : c 4 ≠ c 0 := c.valid (by decide)
          generalize c 0 = x0, c 1 = x1, c 2 = x2, c 3 = x3, c 4 = x4
            at h01 h12 h23 h34 h40
          fin_cases x0 <;> fin_cases x1 <;> fin_cases x2 <;> fin_cases x3 <;> fin_cases x4 <;>
            simp_all
        rw [hchi] at hnot2
        exact WithTop.coe_le_coe.mpr
          (by have := mt WithTop.coe_le_coe.mpr hnot2; dsimp only; omega)

/-- Sharpness witness for Theorem 7 (`\label{thm:2k2p4kp}`): replacing `P₄ ∨ Kₙ` by `C₅ ∨ Kₙ`
destroys near-optimal colourability (`FreePairGraphClass twoK2Graph (c5JoinClique n)` is not
near-optimal colourable for any `n : ℕ`, witnessed by odd antiholes `(cycleGraph (2 * k + 1))ᶜ`). -/
theorem not_isNearOptimalColorable_twoK2_c5JoinClique (n : ℕ) :
    ¬ IsNearOptimalColorable (FreePairGraphClass twoK2Graph (c5JoinClique n)) := by
  rintro ⟨c, hc⟩
  let k : ℕ := max c 3
  let r : ℕ := 2 * k + 1
  let L : SimpleGraph (Fin r) := (cycleGraph r)ᶜ
  have hL_2k2 : L.IsInducedSubgraphFree twoK2Graph :=
    isInducedSubgraphFree_compl_cycleGraph_twoK2Graph (by omega : 5 ≤ r)
  have hL_c5 : L.IsInducedSubgraphFree (cycleGraph 5) := by
    rintro ⟨f⟩
    let iso5 : cycleGraph 5 ≃g (cycleGraph 5)ᶜ :=
      { toEquiv :=
          { toFun := fun i ↦ 2 * i
            invFun := fun i ↦ 3 * i
            left_inv := fun i ↦ by fin_cases i <;> decide
            right_inv := fun i ↦ by fin_cases i <;> decide }
        map_rel_iff' {i j} := by fin_cases i <;> fin_cases j <;> decide }
    let fC : cycleGraph 5 ↪g cycleGraph r :=
      { toEmbedding := ⟨fun i ↦ f (iso5 i), f.injective.comp iso5.injective⟩
        map_rel_iff' {i j} := by
          by_cases hij : i = j
          · subst hij; simp
          · have hadj := f.map_rel_iff' (a := iso5 i) (b := iso5 j)
            have h5_iff : (cycleGraph 5).Adj (iso5 i) (iso5 j) ↔ (cycleGraph 5)ᶜ.Adj i j := by
              fin_cases i <;> fin_cases j <;> decide
            dsimp [L] at hadj
            rw [h5_iff, compl_adj, compl_adj, f.injective.ne_iff, iso5.injective.ne_iff] at hadj
            exact not_iff_not.mp ⟨fun h ↦ (hadj.mp ⟨hij, h⟩).2, fun h ↦ (hadj.mpr ⟨hij, h⟩).2⟩ }
    obtain ⟨_, p, hp, hlen⟩ := exists_isCycle_of_cycleGraph_embedding (by decide) fC
    have hle := hp.egirth_le_length
    rw [egirth_cycleGraph_of_three_le (by omega : 3 ≤ r), hlen] at hle
    have hle_nat := WithTop.coe_le_coe.mp hle
    omega
  have hc5_emb : cycleGraph 5 ↪g c5JoinClique n :=
    { toEmbedding := ⟨Sum.inl, Sum.inl_injective⟩
      map_rel_iff' := Iff.rfl }
  have hL_c5n : L.IsInducedSubgraphFree (c5JoinClique n) := fun ⟨g⟩ ↦
    ((isInducedSubgraphFree_iff L (cycleGraph 5)).mp hL_c5).false (g.comp hc5_emb)
  have hbound := hc (Fin r) L ⟨hL_2k2, hL_c5n⟩
  have homegaL : L.cliqueNum = k := by
    have h := cliqueNum_compl_cycleGraph_eq_div_two (r := r) (by omega)
    dsimp [L, r] at h ⊢
    omega
  have hnot_col : ¬ L.Colorable k :=
    PaperLib.SimpleGraph.not_colorable_compl_cycleGraph_of_odd_five_le (k := k) (by omega)
  have hchiL : (k + 1 : ℕ∞) ≤ L.chromaticNumber := by
    by_contra! hlt
    have hle : L.chromaticNumber ≤ (k : ℕ∞) := Order.le_of_lt_add_one hlt
    exact hnot_col (chromaticNumber_le_iff_colorable.mp hle)
  have htot := hchiL.trans hbound
  rw [homegaL] at htot
  have hnat : k + 1 ≤ max c k := by exact_mod_cast htot
  omega

end Witnesses

end Papers.arxiv_2303_18003
