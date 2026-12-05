# Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions (`arXiv:2301.11420`)

Lean 4 (`v4.36.0`) formalization of Reyhaneh Aghaei Saem and Ali Hamed Moosavian,
*Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
(`arXiv:2301.11420`).

## Source & Attribution

- **Title**: *Classical Algorithm for the Mean Value problem over Short-Time Hamiltonian Evolutions*
- **Author(s)**: Reyhaneh Aghaei Saem, Ali Hamed Moosavian
- **Copyright**: Copyright © 2023 Reyhaneh Aghaei Saem, Ali Hamed Moosavian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11420 (`arXiv:2301.11420`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, theorems, algorithmic constructions, and
error analyses in `main.tex` under standard Lean axioms:

- **Time-ordered Hamiltonian evolution and Schrödinger ODEs** (§1, eqs. (1)–(3); §4.2, eq. (14)),
  built directly on `TauCeti.Analysis.ODE.DysonSeries`, `CslibFrontier.Foundations.Quantum.Measurement`,
  and `Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap`.
- **Trotterization error bound** (§4.1, Theorem 2, eqs. (11)–(13)): proved both with the sharp
  constant `1` (`theorem_2_sharp`) and the paper's constant `6` (`theorem_2`), with `W(t, N)`
  ordered right-to-left (`W_N ⋯ W_1`) and `H'` continuous on `[0, T]` so `max_{0 ≤ t ≤ T} ‖H'(t)‖`
  is attained at some `t* ∈ [0, T]`.
- **Lieb-Robinson lightcone localization** (§3, eqs. (6)–(10)): proved from first principles as an
  exact Poisson-tail bound (`lieb_robinson_poisson_bound`) and an unconditional repaired Stirling
  bound (`lieb_robinson_bound` / `lieb_robinson_bound_exp`), accompanied by a concrete
  counterexample (`lieb_robinson_literal_eq10_counterexample`) showing why the Stirling factor `e`
  omitted in the printed eq. (10) (`main.tex:167`) is necessary.
- **Algorithm 1, strip factorization, BGM importance sampling, and Theorem 1** (§2, eqs. (4)–(5),
  Algorithm 1, Theorem 1): 2D and 3D lattice lightcone volume bounds (`O(L²)` and `O(L³)`),
  overlapping `4L`-wide strip partitions `{Aᵢ}, {Bⱼ}` with central regions `{Aᵢ⁰}, {Bⱼ⁰}`,
  the exact tensor-product strip factorization identity (`strip_factorization_identity`, applying
  the full conjugated local Heisenberg operators `W_j†(T, N) O_j W_j(T, N)` under the Algorithm 1
  input bound `‖O_j‖ ≤ 1`), unbiased Bravyi–Gosset–Movassagh (BGM) strip importance sampling with
  unit second moment and Chebyshev tail bound `1 / (S (ε^{SSC})²)` (`bgmSampleMean_chebyshev`),
  the three-part error decomposition (`three_part_error_decomposition`), and Theorem 1 in general
  (`theorem_1_general`), deterministic 2D/3D strip-contraction (`theorem_1_grid2D`,
  `theorem_1_grid3D`, where `ε^{SSC} = 0`), and randomized BGM 2D forms
  (`theorem_1_grid2D_randomized`, achieving `‖μ̂_S - μ‖ ≤ δ` with probability at least `1 - η`
  using `S = ⌈9 / (η δ²)⌉ + 1` independent strip samples), together with an unconditional
  non-degenerate joint-hypothesis witness (`main_theorems_nonvacuity_witness`).

The empirical Julia `DifferentialEquations.jl` runtime and memory benchmark in Section 4.2
(Figure 2, `main.tex:205-211`) is an experimental numerical comparison and is not formalized.

## Module Structure

All declarations live in `namespace Papers.arxiv_2301_11420` and are re-exported by
`Papers/arxiv_2301_11420.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Multi-qubit space `QubitSpace`, operator algebra `QubitOp`, `zeroState`, `expectationValue`, isometric ⋆-algebra embeddings `embedOp` / `embedSingle`, `tensorObservable`, `dysonEvolution`, `trotterUnitary`, `graphBall`, `LocalHamiltonian`, `gridGraph2D`, `gridGraph3D`. |
| `Trotter.lean` | `trotter_unitary_error`, `theorem_2_sharp`, `theorem_2` (§4.1), `schrodinger_unitary_ode_iff`, `schrodinger_state_ode_iff` (§4.2). |
| `LiebRobinson.lean` | `epsilonLR`, `epsilonLRLiteral`, `lieb_robinson_poisson_bound`, `poisson_tail_min_two_le_stirling`, `lieb_robinson_bound`, `lieb_robinson_bound_exp`, `global_to_local_product_error` (§3). |
| `PauliChain.lean` | Single-qubit Pauli operators `pauliX`/`pauliY`/`pauliZ`, `pathGraph`, alternating `XX`/`ZZ` spin chain `chainHamiltonian`, anticommuting Majorana basis `chainMajorana`. |
| `LiebRobinsonCounterexample.lean` | `lieb_robinson_literal_eq10_counterexample`: 18-qubit counterexample to the literal printed eq. (10). |
| `Strips.lean` | 2D/3D degree & lightcone volume bounds, `4L`-wide strip partitions, `tensorStripState`, `strip_factorization_identity`, BGM importance sampling (`bgmEstimator`, `bgmSampleMean_chebyshev`). |
| `Algorithm.lean` | `three_part_error_decomposition`, `exists_lightcone_radius`, `exists_trotter_steps`, `theorem_1_general`, `theorem_1_grid2D`, `theorem_1_grid2D_randomized`, `theorem_1_grid3D`, `main_theorems_nonvacuity_witness`. |

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Eqs. (1)–(3) (`main.tex:68,74,80`) | `LocalHamiltonian.meanValue`, `dysonEvolution`, `tensorObservable` |
| Theorem 1, eq. (4) (`main.tex:90-95`) | `theorem_1_general`, `theorem_1_grid2D`, `theorem_1_grid2D_randomized`, `theorem_1_grid3D` |
| Eq. (5) (`main.tex:101`) | `three_part_error_decomposition` |
| Telescoping bound `ε^{LR} ≤ n ε^{(LR)}(L, T)` (`main.tex:104`) | `global_to_local_product_error` |
| Algorithm 1 (`main.tex:106-134`) | `stripAIndex`, `stripBIndex`, `stripStateA`, `stripStateB`, `strip_factorization_identity`, `bgmSampleMean`, `bgmSampleMean_chebyshev` |
| Lightcone size bounds (`main.tex:136-138`) | `card_graphBall_gridGraph2D_le`, `card_graphBall_gridGraph3D_le` |
| Local Hamiltonian & unitary (§3, eqs. (6)–(9), `main.tex:149-163`) | `LocalHamiltonian.localTotal`, `LocalHamiltonian.localIntrinsic`, `LocalHamiltonian.localEvolution`, `lieb_robinson_poisson_bound` |
| Eq. (10) Lieb-Robinson formula (`main.tex:167`) | `lieb_robinson_bound`, `lieb_robinson_bound_exp` (repaired Stirling bound); `lieb_robinson_literal_eq10_counterexample` (counterexample to literal printed form) |
| Theorem 2 (§4.1, eqs. (11)–(13), `main.tex:178-191`) | `trotterUnitary`, `trotter_unitary_error`, `theorem_2_sharp`, `theorem_2` |
| Schrödinger unitary & state ODEs (§4.2, eq. (14), `main.tex:197-203`) | `schrodinger_unitary_ode_iff`, `schrodinger_state_ode_iff` |

## Formalization Notes

1. **Stirling factor, degree notation, and `ℏ` in eq. (10) (`main.tex:167`, `arXiv:2301.11420`)**:
   Equation (10) of `main.tex:167` prints
   `ε^{(LR)}(L, T) = √(2/π) |A| ‖O_A‖ exp(-L(log L - log T - log(4 g (δ - 1))) - (1/2) log L)`,
   where `δ` is a typographical substitution for the maximum graph degree `Δ` (`main.tex:150`) and
   `ℏ` is set to `1` (whereas eqs. (2), (8), (11), (12), and (14) retain `ℏ` explicitly). Even
   after replacing `δ` with `Δ` and taking `ℏ = 1`, the printed formula omits the Stirling factor
   `e` arising from `L! ≥ √(2 π L) (L / e)^L` inside `log(4 g (Δ - 1))`. The theorem
   `Papers.arxiv_2301_11420.lieb_robinson_literal_eq10_counterexample` proves under standard Lean
   axioms that this literal formula fails on an 18-qubit 1D alternating `XX`/`ZZ` spin chain
   (`pathGraph 18`, `Δ = 2`, `g = 1`, `ℏ = 1`, `T = 1/2`, `L = 16`, `A = {0}`, `O_A = Z₀`), where
   every edge term has exact norm `1` and all Section 3 hypotheses hold, yet
   `‖U†(1/2) Z₀ U(1/2) - V_A†(1/2) Z₀ V_A(1/2)‖ > epsilonLRLiteral 1 (1/2) 2 16 1 1`.
   Restoring the Stirling factor `e` and Planck constant `ℏ` yields the repaired bound `epsilonLR`
   with constant `4 e g (Δ - 1) / ℏ`, which is proved unconditionally for all `L ≥ 1`, `Δ ≥ 2`,
   `T ≥ 0`, `g ≥ 0`, `ℏ > 0`, and nonempty `A` in `Papers.arxiv_2301_11420.lieb_robinson_bound`
   and `lieb_robinson_bound_exp`. Because this changes only the constant inside the logarithm by
   `e / ℏ`, the asymptotic lightcone radius scaling `L = O(T + log(n / δ))` and all downstream
   Section 2 results (Theorem 1 and Algorithm 1) remain intact.
