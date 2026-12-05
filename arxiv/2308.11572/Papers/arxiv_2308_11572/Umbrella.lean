module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Jazaeri, "Neumaier Cayley graphs",
   arXiv:2308.11572v1, https://arxiv.org/abs/2308.11572. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11572.Prelims
public import Papers.arxiv_2308_11572.DiameterTwo
public import Papers.arxiv_2308_11572.Circulant
public import Papers.arxiv_2308_11572.SchurRing
public import Papers.arxiv_2308_11572.SmallValencyCommon
public import Papers.arxiv_2308_11572.SmallValencyEliminations
public import Papers.arxiv_2308_11572.SmallValencyElimFifteen
public import Papers.arxiv_2308_11572.SmallValencyTwoToSeven
public import Papers.arxiv_2308_11572.SmallValencyEight
public import Papers.arxiv_2308_11572.SmallValencyNine
public import Papers.arxiv_2308_11572.SmallValencyTen
public import Papers.arxiv_2308_11572.ErrataCounterexamples

/-!
# Neumaier Cayley Graphs (`arXiv:2308.11572v1`)

Complete, `sorry`-free Lean 4 formalization of Mojtaba Jazaeri, *Neumaier Cayley graphs*,
`arXiv:2308.11572v1` (2023), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Module overview

- `Papers.«arxiv-2308.11572».Prelims`: Section 2 preliminaries — `IsNeumaierWith` and `IsNeumaier`
  predicates, diameter-`{2, 3}` dichotomy, regular-clique parameter invariance, Remark 2.1
  complete-graph criterion (`eq_top_of_isRegularCliqueWith_eq`), Remark 2.2 equitable-partition
  quotient matrix and spectrum (`isEquitablePartition_cliquePartition`,
  `IsNeumaierWith.isRoot_charpoly_deg`, `IsNeumaierWith.isRoot_charpoly_clique_eig`), Remark 2.3
  `c = 2` / `l = 0` bipartite characterizations and diameter-`2` order bound
  (`card_le_of_ediam_le_two`), Lemma 2.1 edge double-counting (`lemma_2_1`), and right-translation
  Cayley graph lemmas on `SimpleGraph.rightCayley` (`exists_regularClique_one_mem`).
- `Papers.«arxiv-2308.11572».DiameterTwo`: Section 3 — double-counting identities `eq_3_1` and
  `eq_3_2`, Theorem 3.1 (`theorem_3_1`, `theorem_3_1_isSRGWith`), Corollary 3.2 (`corollary_3_2`),
  Remark 3.1 nexus-one inequality (`remark_3_1`), Theorem 3.3 edge lower bound and equality
  characterization (`theorem_3_3_bound`, `theorem_3_3_eq`), Remark 3.2 even-valency criteria
  (`remark_3_2`), Lemma 3.4 `c ≥ k` rigidity (`lemma_3_4`), Proposition 3.5 Hoffman clique bound
  and integer eigenvalues (`proposition_3_5`), and concrete witnesses on `ZMod 4`,
  `ZMod 3 × ZMod 3`, and `ZMod 6`.
- `Papers.«arxiv-2308.11572».Circulant`: Section 4.2 — isomorphism between `circulantGraph` and
  `SimpleGraph.rightCayley`, regular partial difference set bridges, and non-existence of
  non-trivial strongly regular Neumaier circulant / cyclic Cayley graphs
  (`no_nontrivial_srg_neumaier_circulant_zmod`, `no_nontrivial_srg_neumaier_cayley_isCyclic`),
  backed by Ma's Type II cyclic PDS triviality theorem in
  `PaperLib.Combinatorics.DifferenceSet.CyclicPDS`.
- `Papers.«arxiv-2308.11572».SchurRing`: Section 4 preamble, Section 4.1, and Section 5 — group-ring
  subset sums (`subsetSum`), involution (`invElem`), Schur partitions and Schur rings
  (`IsSchurPartition`, `IsSchurRing`), `eq_4_1`, Observation 4.1 (`observation_4_1`), Section 5
  diameter-`3` non-existence (`no_diam_three_neumaier_cayley`), Proposition 4.2 (`proposition_4_2`),
  Lemma 4.3 (`lemma_4_3`), Remark 4.1 (`remark_4_1`), Proposition 4.4 (`proposition_4_4`), repaired
  Eq. (4.2) and Theorem 4.5 (`eq_4_2_repaired`, `theorem_4_5_repaired`), Example 4.6
  (`example_4_6_completeEquipartite`, `example_4_6_lattice`), complement products, and repaired
  Proposition 4.7 (`proposition_4_7_repaired`).
- `Papers.«arxiv-2308.11572».SmallValencyCommon`, `.SmallValencyEliminations`,
  `.SmallValencyElimFifteen`: shared handshaking divisibilities (`2 ∣ n * k`, `6 ∣ n * k * l`,
  `2 ∣ (k + 1 - c) * l`), complement-clique obstruction (`l_eq_of_compl_clique_of_isNeumaierWith`),
  uniqueness of `completeEquipartiteGraph` and `squareGridGraph`, classifications of groups of
  orders `10`, `15`, and `35`, and parameter eliminations for `(10, 6, 3; 2, 4)`,
  `(15, 10, 6; 3, 5)`, `(16, 10, 6; 3, 6)`, `(21, 8, 1; 1, 3)`, `(24, 8, 2, μ)`, `(28, 9, 2, μ)`,
  and `(30, 9, 3; 1, 5)`.
- `Papers.«arxiv-2308.11572».SmallValencyTwoToSeven`, `.SmallValencyEight`, `.SmallValencyNine`,
  `.SmallValencyTen`: Section 4.3 complete classification of feasible parameters and Cayley vs.
  non-Cayley realizations for valencies `k = 2, ..., 10`, including `W(2)` (`GQ(2, 2)`), `H(2, 4)`,
  Shrikhande, `(petersenGraph)ᶜ`, the four `(24, 8, 2; 1, 4)` strictly Neumaier Cayley graphs over
  `S_4` and `Z_2 × A_4`, `T(6)`, the two non-isomorphic `(28, 9, 2; 1, 4)` strictly Neumaier Cayley
  graphs over `Z_{28}` and `Z_2 × Z_{14}`, `D_{16} ≃g Z_8 × Z_2`, `(H(2, 4))ᶜ`, Lemma 4.8
  eliminating `(35, 10, 3; 1, 5)`, `T(7) ≃g Cay(Z_7 ⋊ Z_3, S)`, the Clebsch complement, and the
  `(27, 10, 1; 1, 3)` Cayley realizations over `Heis_3` and `Z_9 ⋊ Z_3`.
- `Papers.«arxiv-2308.11572».ErrataCounterexamples`: machine-checked counterexamples and witnesses
  for all mathematical discrepancies documented in `README.md#formalization-notes`.

## Formalization notes

See `README.md#formalization-notes` for a complete catalog of mathematical corrections and
machine-checked counterexamples in `arXiv:2308.11572v1`.
-/

@[expose] public section

namespace Papers.arxiv_2308_11572

open SimpleGraph

/-- Exact list of the `26` realizable parameter tuples `(n, k, l, a, c)` of Neumaier Cayley graphs
of valency `k ≤ 10`. -/
def smallValencyCayleyTuples : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(4, 2, 0, 1, 2),
   (6, 3, 0, 1, 2),
   (8, 4, 0, 1, 2), (6, 4, 2, 2, 3), (9, 4, 1, 1, 3),
   (10, 5, 0, 1, 2),
   (12, 6, 0, 1, 2), (9, 6, 3, 2, 3), (16, 6, 2, 1, 4), (8, 6, 4, 3, 4),
   (14, 7, 0, 1, 2),
   (16, 8, 0, 1, 2), (12, 8, 4, 2, 3), (24, 8, 2, 1, 4),
   (25, 8, 3, 1, 5), (10, 8, 6, 4, 5),
   (18, 9, 0, 1, 2), (28, 9, 2, 1, 4), (16, 9, 4, 2, 4), (12, 9, 6, 3, 4),
   (20, 10, 0, 1, 2), (27, 10, 1, 1, 3), (15, 10, 5, 2, 3),
   (36, 10, 4, 1, 6), (21, 10, 5, 2, 6), (12, 10, 8, 5, 6)]

/-- Forward classification of Neumaier Cayley parameters across valencies `k ≤ 10`: every Neumaier
Cayley graph has diameter `2`, and every Neumaier Cayley graph of valency `k ≤ 10` belongs to
`smallValencyCayleyTuples` (excluding the non-Cayley tuples `(15, 6, 1; 1, 3)`, `(10, 6, 3; 2, 4)`,
`(15, 8, 4; 2, 5)`, and `(35, 10, 3; 1, 5)`). -/
theorem small_valency_neumaier_cayley_classification
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] {S : Set G}
    [DecidableRel (rightCayley S).Adj] {n k l a c : ℕ}
    (hN : IsNeumaierWith (rightCayley S) n k l a c) (hk : k ≤ 10) :
    (rightCayley S).diam = 2 ∧ (n, k, l, a, c) ∈ smallValencyCayleyTuples := by
  have hdiam2 : (rightCayley S).diam = 2 := hN.rightCayley_diam_eq_two
  have hediam2 : (rightCayley S).ediam ≤ 2 := hN.rightCayley_ediam_eq_two.le
  have hk2 : 2 ≤ k := hN.two_le_k
  refine ⟨hdiam2, ?_⟩
  interval_cases k
  · rcases valency_two_classification hN with ⟨rfl, rfl, rfl, rfl, _⟩; decide
  · rcases valency_three_classification hN hediam2 with ⟨rfl, rfl, rfl, rfl, _⟩; decide
  · rcases valency_four_feasible hN hediam2 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  · rcases valency_five_classification hN hediam2 with ⟨rfl, rfl, rfl, rfl, _⟩; decide
  · rcases valency_six_feasible hN hediam2 with
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · decide
    · exact (no_neumaier_cayley_fifteen_six S hN).elim
    · decide
    · decide
    · exact (no_neumaier_cayley_ten_six S hN).elim
    · decide
  · rcases valency_seven_classification hN hediam2 with ⟨rfl, rfl, rfl, rfl, _⟩; decide
  · have hf := valency_eight_cayley_feasible hN
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  · obtain ⟨_, _, hf⟩ := valency_nine_cayley_feasible hN
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hf
    rcases hf with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ <;> decide
  · rcases valency_ten_feasible hN with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · decide
    · decide
    · decide
    · exact (lemma_4_8_thirtyfive_ten_three hN).elim
    · decide
    · decide
    · decide

private lemma exists_cayley_of_equipartite (r t : ℕ) {n k l a c : ℕ} (hr : 2 ≤ r) (ht : 2 ≤ t)
    (hn : r * t = n) (hk : (r - 1) * t = k) (hl : (r - 2) * t = l)
    (ha : r - 1 = a) (hc : r = c) :
    ∃ (G : Type) (hG : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (S : Set G) (hAdj : DecidableRel (@rightCayley G hG S).Adj),
      @IsNeumaierWith G _ _ (@rightCayley G hG S) hAdj n k l a c := by
  classical
  have : NeZero r := ⟨by omega⟩
  have : NeZero t := ⟨by omega⟩
  obtain ⟨_, hN, ⟨φ⟩⟩ := example_4_6_completeEquipartite hr ht
  subst hn hk hl ha hc
  exact ⟨Multiplicative (ZMod r × ZMod t), inferInstance, inferInstance, inferInstance,
    _, inferInstance, (iso_isNeumaierWith_iff φ).mp hN⟩

private lemma exists_cayley_of_lattice (m : ℕ) {n k l : ℕ} (hm : 2 ≤ m)
    (hn : m ^ 2 = n) (hk : 2 * (m - 1) = k) (hl : m - 2 = l) :
    ∃ (G : Type) (hG : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (S : Set G) (hAdj : DecidableRel (@rightCayley G hG S).Adj),
      @IsNeumaierWith G _ _ (@rightCayley G hG S) hAdj n k l 1 m := by
  classical
  have : NeZero m := ⟨by omega⟩
  obtain ⟨_, hN, ⟨φ⟩⟩ := example_4_6_lattice hm
  subst hn hk hl
  exact ⟨Multiplicative (ZMod m × ZMod m), inferInstance, inferInstance, inferInstance,
    _, inferInstance, (iso_isNeumaierWith_iff φ).mp hN⟩

/-- Exact bidirectional classification of Neumaier Cayley parameter tuples of valency `k ≤ 10`:
`(n, k, l, a, c) ∈ smallValencyCayleyTuples` if and only if `k ≤ 10` and there exists a finite group
`G` and connection set `S : Set G` such that `SimpleGraph.rightCayley S` is a Neumaier graph with
parameters `(n, k, l; a, c)`. -/
theorem small_valency_neumaier_cayley_iff {n k l a c : ℕ} :
    (n, k, l, a, c) ∈ smallValencyCayleyTuples ↔
      k ≤ 10 ∧ ∃ (G : Type) (hG : Group G) (_ : Fintype G) (_ : DecidableEq G)
        (S : Set G) (hAdj : DecidableRel (@rightCayley G hG S).Adj),
        @IsNeumaierWith G _ _ (@rightCayley G hG S) hAdj n k l a c := by
  refine ⟨fun hmem ↦ ?_, fun ⟨hk, G, hG, hF, hD, S, hAdj, hN⟩ ↦
    (small_valency_neumaier_cayley_classification hN hk).2⟩
  dsimp only [smallValencyCayleyTuples] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 2 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 3 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 4 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 3 2 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_lattice 3 (by decide) rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 5 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 6 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 3 3 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_lattice 4 (by decide) rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 4 2 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 7 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 8 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 3 4 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, Equiv.Perm (Fin 4), inferInstance, inferInstance, inferInstance,
      (s4Set1 : Set _), inferInstance, witness_cayley_s4_set1.1⟩
  · exact ⟨by decide, exists_cayley_of_lattice 5 (by decide) rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 5 2 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 9 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, Multiplicative (ZMod 28), inferInstance, inferInstance, inferInstance,
      (zmod28CayleySet : Set _), inferInstance, witness_zmod28_strict_neumaier.1⟩
  · exact ⟨by decide, DihedralGroup 8, inferInstance, inferInstance, inferInstance,
      (dihedral8CayleySet : Set _), inferInstance, witness_dihedral8_strict_neumaier.1⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 4 3 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 2 10 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, Heis3, inferInstance, inferInstance, inferInstance,
      (heis3S : Set _), inferInstance, witness_heis3_twentyseven_ten_one.1⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 3 5 (by decide) (by decide) rfl rfl rfl rfl rfl⟩
  · exact ⟨by decide, exists_cayley_of_lattice 6 (by decide) rfl rfl rfl⟩
  · exact ⟨by decide, T7Group, inferInstance, inferInstance, inferInstance,
      (t7S : Set _), inferInstance, witness_t7_semidirect_cayley.1⟩
  · exact ⟨by decide, exists_cayley_of_equipartite 6 2 (by decide) (by decide) rfl rfl rfl rfl rfl⟩

end Papers.arxiv_2308_11572
