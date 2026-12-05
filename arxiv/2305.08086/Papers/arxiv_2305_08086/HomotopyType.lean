module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2305_08086.Acyclicity
public import Papers.arxiv_2305_08086.Complex
public import Papers.arxiv_2305_08086.VectorField

import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
import Mathlib.Data.Nat.Factorial.Basic
import Papers.arxiv_2305_08086.IncreasingForest

/-!
# Homotopy Type of the Complex of Disconnected Labelled Graphs

Combines the critical-simplex classification (`VectorField`) and the unconditional acyclicity proof
(`Acyclicity`) with the sphere-wedge corollary of discrete Morse theory (`FundamentalTheorem`) to
establish Theorem `\label{thm}` of Mondal and Pramanik (`arXiv:2305.08086`) unconditionally under
standard Lean axioms: for all `n ≥ 3`, the geometric realization of the complex $\mathcal{N}_n$ of
disconnected labelled graphs of order `n` is homotopy equivalent to the wedge of `(n - 1)!` spheres
of dimension `n - 3`.

Also includes concrete non-vacuity checks witnessing `|N_3| ≃ₕ S^0 ∨ S^0`, `|N_4| ≃ₕ ⋁_6 S^1`,
the critical-simplex count `3` at `n = 3`, and the empty-complex boundary witness at `n = 2`.

## Main declarations

- `Papers.arxiv_2305_08086.disconnectedGraphSimplicialComplex_homotopyEquiv_sphereBouquet`:
  **Main theorem (`Theorem thm`)** for `AbstractSimplicialComplex.Realization`.
- `Papers.arxiv_2305_08086.disconnectedGraphComplex_homotopyEquiv_sphereBouquet`:
  **Main theorem (`Theorem thm`)** for `PreAbstractSimplicialComplex.Realization`.
- `Papers.arxiv_2305_08086.disconnectedGraphSimplicialComplex_three_homotopyEquiv`:
  concrete `n = 3` witness (`2` spheres of dimension `0`).
- `Papers.arxiv_2305_08086.disconnectedGraphSimplicialComplex_four_homotopyEquiv`:
  concrete `n = 4` witness (`6` circles of dimension `1`).
- `Papers.arxiv_2305_08086.disconnectedGraphComplex_two_faces_empty`:
  boundary note showing that for `n = 2` the complex of nonempty disconnected graphs has no faces.

## Source correspondence

- `main.tex`, Section 1 (`Theorem \label{thm}`, L88--90) and
  Section 3.1 (L146--148), resolved unconditionally via Section 5 (`\label{alt-proof}`, L336--392).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open Finset PreAbstractSimplicialComplex SimpleGraph
open scoped ContinuousMap

/-- **Main theorem (`Theorem \label{thm}` of `arXiv:2305.08086`)**: for every `n ≥ 3`, the
geometric realization of the abstract simplicial complex $\mathcal{N}_n$ of disconnected labelled
graphs of order `n` is homotopy equivalent to the wedge of `(n - 1)!` spheres of dimension `n - 3`,
proved unconditionally under standard Lean axioms. -/
theorem disconnectedGraphSimplicialComplex_homotopyEquiv_sphereBouquet
    (n : ℕ) (hn : 3 ≤ n) :
    Nonempty (AbstractSimplicialComplex.Realization (disconnectedGraphSimplicialComplex n hn) ≃ₕ
      TopCat.sphereBouquet (n - 1).factorial (n - 3)) :=
  homotopyEquiv_sphereBouquet_of_isGradient_vf hn (isGradient_vf hn)

/-- Precomplex form of **Theorem \label{thm}**: for every `n ≥ 3`, the geometric realization of
`disconnectedGraphComplex n` is homotopy equivalent to `TopCat.sphereBouquet (n - 1)! (n - 3)`. -/
theorem disconnectedGraphComplex_homotopyEquiv_sphereBouquet (n : ℕ) (hn : 3 ≤ n) :
    Nonempty ((disconnectedGraphComplex n).Realization ≃ₕ
      TopCat.sphereBouquet (n - 1).factorial (n - 3)) :=
  DiscreteVectorField.exists_homotopyEquiv_sphereBouquet (disconnectedGraphComplex_faces_finite n)
    (isGradient_vf hn) (n - 1).factorial (n - 3) (card_critical_vf hn)

/-- Non-vacuity witness for `n = 3`: $\mathcal{N}_3$ is homotopy equivalent to the wedge of `2`
`0`-spheres (`TopCat.sphereBouquet 2 0`, matching the three isolated `0`-simplices
`{(0, 1)}`, `{(0, 2)}`, `{(1, 2)}`). -/
theorem disconnectedGraphSimplicialComplex_three_homotopyEquiv :
    Nonempty (AbstractSimplicialComplex.Realization
      (disconnectedGraphSimplicialComplex 3 le_rfl) ≃ₕ TopCat.sphereBouquet 2 0) := by
  have hfac : (3 - 1).factorial = 2 := by decide
  have hdim : 3 - 3 = 0 := rfl
  have h := disconnectedGraphSimplicialComplex_homotopyEquiv_sphereBouquet 3 le_rfl
  rwa [hfac, hdim] at h

/-- Non-vacuity witness for `n = 4`: $\mathcal{N}_4$ is homotopy equivalent to the wedge of `6`
circles (`TopCat.sphereBouquet 6 1`). -/
theorem disconnectedGraphSimplicialComplex_four_homotopyEquiv :
    Nonempty (AbstractSimplicialComplex.Realization
      (disconnectedGraphSimplicialComplex 4 (by omega)) ≃ₕ TopCat.sphereBouquet 6 1) := by
  have hfac : (4 - 1).factorial = 6 := by decide
  have hdim : 4 - 3 = 1 := rfl
  have h := disconnectedGraphSimplicialComplex_homotopyEquiv_sphereBouquet 4 (by omega)
  rwa [hfac, hdim] at h

/-- For `n = 3`, the critical simplices of `vf` comprise one paired `0`-simplex `{edgeZeroOne}` and
two unpaired `0`-simplices (the two increasing two-component forests on `Fin 3`). -/
theorem card_critical_vf_three :
    Nat.card {σ : Finset (GraphEdge 3) // (vf le_rfl).IsCritical σ ∧ σ.card = 1} = 3 := by
  simpa using card_critical_vf le_rfl 0

/-- Boundary observation: for `n = 2`, there are no nonempty disconnected graphs, so the
assumption `3 ≤ n` (ensuring `N_n` is nonempty and `0 ≤ n - 3`) is sharp. -/
theorem disconnectedGraphComplex_two_faces_empty :
    (disconnectedGraphComplex 2).faces = ∅ :=
  congrArg PreAbstractSimplicialComplex.faces disconnectedGraphComplex_two

end Papers.arxiv_2305_08086
