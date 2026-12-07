# Constant-Depth Sorting Networks (`lipics-itcs-2023-43`)

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.ITCS.2023.43`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir Podolskii, *"Constant-Depth Sorting Networks"* (LIPIcs ITCS 2023), proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Constant-Depth Sorting Networks*
- **Author(s)**: Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir Podolskii
- **Copyright**: Copyright © Natalia Dobrokhotova-Maikova, Alexander Kozachinskiy, and Vladimir Podolskii (retained under CC BY 4.0).
- **Source**: `lipics-itcs-2023-43`; DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.43; LIPIcs ITCS 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Main Results

| Source Result | Lean Declaration (`Papers.lipics_itcs_2023_43`) | Module |
| :--- | :--- | :--- |
| Zero-One Principle (Lemma 1) | `SortingNetwork.zero_one_principle` | `Network.lean` |
| General `⌈d/2⌉` Lower Bound (Theorem 4) | `arity_ge_of_sorts`, `two_mul_arity_pow_ge` | `Access.lean` |
| Growing Branch Lemma (Lemma 6) | `lastLayerArity_ge_of_growingBranch` | `Access.lean` |
| Depth `d ≤ 2` Exact Arity (Proposition 7) | `arity_eq_of_sorts_depth_le_two`, `exists_sorts_depth_le_two` | `DepthLeTwo.lean` |
| Cubes Game (Lemmas 9–10) | `cubes_lemma_nine`, `cubes_lemma_ten` | `Cubes.lean` |
| Depth `3` Exact Arity (Theorem 8) | `depth_three_min_arity`, `depth_three_min_arity_exact`, `theorem_8_n_eq_two` | `DepthThree.lean` |
| ColumnSort Depth `4` & Joining | `sorts_columnSort4`, `exists_sorts_depth_four`, `joinFirstLayer` | `ColumnSort.lean` |
| Second Cubes Problem (Lemma 12 & Greedy) | `secondCubes_lemma_twelve`, `secondCubes_greedy` | `SecondCubes.lean` |
| Depth `4` Tight `Θ(n^(2/3))` Bound (Theorem 11) | `depth_four_lower_bound`, `depth_four_upper_bound`, `theorem_11_depth_four` | `DepthFour.lean` |

## Formalization Notes

- **Depth-3 small-wire boundary (`n = 2`) in Theorem 8:** The source states that for depth `3` and `n` inputs, the minimal arity of a sorting network is `⌈n / 2⌉` (with a construction of arity `⌈n / 2⌉` given for all `n ≥ 1` and matching lower bound derived for `n ≥ 3`). At `n = 2`, however, `⌈2 / 2⌉ = 1`, while any depth-3 network of arity `≤ 1` has only singleton comparator subsets, acts as the identity, and fails to sort `[true, false]`. The formalization captures the impossibility at `n = 2` via `Papers.lipics_itcs_2023_43.theorem_8_n_eq_two`, proves the `⌈n / 2⌉` tight bound for all `n ≥ 3` in `Papers.lipics_itcs_2023_43.depth_three_min_arity`, and records the exact piecewise characterization `if n = 2 then 2 else (n + 1) / 2` across all `n : ℕ` in `Papers.lipics_itcs_2023_43.depth_three_min_arity_exact`. Notice also `Papers.lipics_itcs_2023_43.exists_sorts_depth_three` separately constructs sorting networks of arity `≤ if n = 2 then 2 else (n + 1) / 2` for every `n`.
- **Explicit asymptotic constants in Theorem 11:** The `Θ(n^(2/3))` depth-4 arity bound (`Papers.lipics_itcs_2023_43.theorem_11_depth_four`) is formalized with explicit universal constants: `(1 / 10 ^ 8) * n ^ (2 / 3) ≤ N.arity` for every depth-4 sorting network on `n` wires (`Papers.lipics_itcs_2023_43.depth_four_lower_bound`), and existence of a depth-4 sorting network with `N.arity ≤ 8 * n ^ (2 / 3)` (`Papers.lipics_itcs_2023_43.depth_four_upper_bound`, proved via `columnSort4` and wire restriction).
- **Upstream probabilistic infrastructure:** `secondCubes_lemma_twelve` reuses `Cslib.Probability.PMF.pi_sum_ge_mean_add` (Hoeffding's inequality for product PMFs in `CslibFrontier`).
