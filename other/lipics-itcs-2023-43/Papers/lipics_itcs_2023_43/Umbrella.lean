module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Dobrokhotova-Maikova,
   Alexander Kozachinskiy, and Vladimir Podolskii, "Constant-Depth Sorting Networks",
   lipics-itcs-2023-43, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2023_43.Network
public import Papers.lipics_itcs_2023_43.Access
public import Papers.lipics_itcs_2023_43.DepthLeTwo
public import Papers.lipics_itcs_2023_43.Cubes
public import Papers.lipics_itcs_2023_43.DepthThree
public import Papers.lipics_itcs_2023_43.ColumnSort
public import Papers.lipics_itcs_2023_43.SecondCubes
public import Papers.lipics_itcs_2023_43.DepthFour

/-!
# Constant-Depth Sorting Networks (`lipics-itcs-2023-43`)

Lean 4 formalization of Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir
Podolskii, *"Constant-Depth Sorting Networks"* (LIPIcs ITCS 2023,
`doi:10.4230/LIPIcs.ITCS.2023.43`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module Structure

* `Network`: multi-way `k`-ary comparator layers, sorting networks, and the Zero-One Principle
  (`SortingNetwork.zero_one_principle`, Lemma 1).
* `Access`: Boolean access relation, flip paths, general `⌈d/2⌉` lower bound
  (`arity_ge_of_sorts`, Theorem 4), and growing-branch lemma (`lastLayerArity_ge_of_growingBranch`,
  Lemma 6).
* `DepthLeTwo`: exact arity `n` for depths `1 ≤ d ≤ 2` (`arity_eq_of_sorts_depth_le_two`,
  Proposition 7).
* `Cubes`: combinatorial stack game (Cubes Problem), Lemmas 9 and 10 (`cubes_lemma_nine`,
  `cubes_lemma_ten`).
* `DepthThree`: depth-3 Batcher mod-3 construction (`sorts_batcherMod3`), lower bound for `n ≥ 3`
  (`depth_three_min_arity`), `n = 2` boundary witness (`theorem_8_n_eq_two`), and exact minimal
  arity for all `n` (`depth_three_min_arity_exact`, Theorem 8).
* `ColumnSort`: ColumnSort depth-4 construction (`sorts_columnSort4`, `exists_sorts_depth_four`) and
  comparator joining (`joinFirstLayer`).
* `SecondCubes`: probabilistic Second Cubes Problem via Hoeffding's inequality
  (`secondCubes_lemma_twelve`, Lemma 12) and greedy access maintenance (`secondCubes_greedy`).
* `DepthFour`: depth-4 `Θ(n^(2/3))` tight arity bound (`theorem_11_depth_four`, Theorem 11).
-/

public section

namespace Papers.lipics_itcs_2023_43

/-! ### Non-vacuity and Boundary Witnesses -/

example : ∃ N : SortingNetwork 4 2, N.Sorts ∧ N.arity = 4 :=
  exists_sorts_depth_le_two 4 2 (by decide) (by decide)

example : ∃ N : SortingNetwork 4 3, N.Sorts ∧ N.arity = 2 :=
  (depth_three_min_arity (n := 4) (by decide)).1

example : ¬ ∃ N : SortingNetwork 2 3, N.Sorts ∧ N.arity ≤ 1 :=
  theorem_8_n_eq_two

example : (columnSort4 2 1).Sorts ∧ (columnSort4 2 1).arity ≤ 2 :=
  ⟨sorts_columnSort4 (r := 2) (s := 1) le_rfl (one_dvd 2) (by decide),
    arity_columnSort4_le (r := 2) (s := 1) (one_dvd 2) (by decide)⟩

example : (∀ N : SortingNetwork 10 4, N.Sorts →
    (1 / 10 ^ 8 : ℝ) * (10 : ℝ) ^ ((2 : ℝ) / 3) ≤ (N.arity : ℝ)) ∧
    ∃ N : SortingNetwork 10 4, N.Sorts ∧
      (N.arity : ℝ) ≤ 8 * (10 : ℝ) ^ ((2 : ℝ) / 3) :=
  theorem_11_depth_four 10

end Papers.lipics_itcs_2023_43
