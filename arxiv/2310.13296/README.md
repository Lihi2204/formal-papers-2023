# Formalization of `arXiv:2310.13296v3`: *Trotterization in Quantum Theory*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Physics Claire Kluber, *Trotterization in Quantum Theory*
(`arXiv:2310.13296v3`, `main.tex`).

## Scope and Verification

All compiled mathematical results in `arXiv:2310.13296v3` are formalized in `Papers/arxiv_2310_13296/`
(namespace `Papers.arxiv_2310_13296`) under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no additional axioms.

For the main Claim (Section 2, `main.tex:177-186`), the source omits the standard hypothesis that
$S + T$ is self-adjoint on $D(S) \cap D(T)$ and asserts at `main.tex:198` that the sum of two
self-adjoint operators is self-adjoint. As documented in [Formalization Notes](#formalization-notes), we provide formal
counterexamples on $\ell^2(\mathbb{N}, \mathbb{C})$ under standard Lean axioms showing this
hypothesis is necessary, prove the sharply repaired Trotter Product Formula on $D(S + T)$ and as a
strong operator limit on $\mathcal{H}$ following the paper's exact Uniform Boundedness Principle and
telescoping proof, and exhibit an unbounded noncommuting witness satisfying all repaired hypotheses.
Prose-only discussion remarks at the end of Section 3 (`main.tex:262-264`, informal discussion of
$\hat{H} = \hat{p}^2/2m + \hat{x}$ and circuit-optimality citations) and Section 4
(`main.tex:266-269`, conclusion and citations for the anticommutative case) contain no proofs in the
source and are not formalized as standalone theorems.

## Module Structure

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2310_13296/IntroExamples.lean` | Section 1 (`main.tex:82-166`, Eqs. `(1)–(10)`) | `diagHamiltonian`, `diagHamiltonian_mulVec_single`, `exp_diagHamiltonian`, `exp_diagHamiltonian_mem_unitaryGroup`, `diagHamiltonian_timeEvolution`, `diagHamiltonian_timeEvolution_norm_sq`, `commute_add_pow_div_factorial`, `exp_add_of_commute_apply`, `exists_noncommuting_hermitian_matrices` |
| `Papers/arxiv_2310_13296/UnitaryGroups.lean` | Section 1 (`main.tex:167-173`, Eq. `(11)`) | `expNegI`, `expNegI_isUnitary`, `expNegI_complexGenerator`, `expNegI_infinitesimal_generator`, `physicsGenerator`, `stone_infinitesimal_generator_isSelfAdjoint`, `expNegI_physicsGenerator`, `expNegI_ofBounded`, `existsUnique_selfAdjoint_extension_of_dense_domain`, `stronglyContinuousGroup_of_weaklyMeasurable`, `stone_of_weaklyMeasurable` |
| `Papers/arxiv_2310_13296/TrotterFormula.lean` | Section 2 (`main.tex:175-236`, Claim / Eqs. `(12)–(13)`) | `trotterDiffQuotient`, `trotterDiffQuotient_decomp`, `tendsto_trotterDiffQuotient_zero`, `exists_uniform_graph_bound_trotterDiffQuotient`, `tendsto_sup_trotterDiffQuotient_orbit`, `pow_sub_pow_eq_sum_left`, `pow_sub_pow_eq_sum_right`, `norm_expNegI_sub_trotterPow_le`, `trotter_product_formula_domain`, `trotter_product_formula_strong`, `trotter_product_formula_bounded` |
| `Papers/arxiv_2310_13296/ErrataCounterexamples.lean` | Section 2 counterexamples (`main.tex:178, 198`) & non-vacuity | `exists_selfAdjoint_add_not_isClosed_not_isSelfAdjoint`, `exists_selfAdjoint_add_not_dense_not_isEssentiallySelfAdjoint`, `exists_unbounded_noncommuting_trotter_witness` |
| `Papers/arxiv_2310_13296/Applications.lean` | Section 3 (`main.tex:238-260`, Eq. `(14)`) | `hermitian_spectral_decomp`, `hermitian_pow_spectral`, `hermitian_exp_spectral`, `hermitian_exp_spectral_diagonal`, `one_add_mul_one_add_eq`, `tendsto_trotter_exp_mul_exp`, `tendsto_trotter_firstOrder_prod`, `tendsto_trotter_euler_sum`, `matrix_tendsto_trotter_exp`, `matrix_tendsto_trotter_firstOrder_prod`, `matrix_tendsto_trotter_euler_sum`, `real_exp_eq_lim_one_add_div_pow` |

## Source & Attribution

- **Title**: *Trotterization in Quantum Theory*
- **Author(s)**: Physics Claire Kluber
- **Copyright**: Copyright © 2023 Physics Claire Kluber (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.13296 (`arXiv:2310.13296v3`); arXiv quant-ph (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

These notes record a mathematical discrepancy and a technical refinement relative to the compiled
source of Physics Claire Kluber, *Trotterization in Quantum Theory* (`arXiv:2310.13296v3`,
`main.tex`), together with formal counterexamples and sharp repairs verified under standard Lean
axioms.

### 1. Omitted Self-Adjointness Hypothesis for `S + T` (`main.tex:178, 198`)

* **Compiled source statement**:
  * Section 2, Claim (`main.tex:177-186`, Eq. `(12)`): assumes only that $S$ and $T$ are
    *(potentially unbounded) self-adjoint operators on $\mathcal{H}$*, and asserts the Trotter
    Product Formula for $e^{-it(S+T)}$ on $D(S+T) = D(S) \cap D(T)$ and as a strong operator limit.
  * Section 2, Proof (`main.tex:198`): states that $S + T$ is closed *"because the sum of two
    self-adjoint operators is self-adjoint and every self-adjoint operator is closed"*.
* **Discrepancy**: For unbounded self-adjoint operators $S$ and $T$ on an infinite-dimensional
  complex Hilbert space $\mathcal{H}$, the algebraic sum $S + T$ on $D(S) \cap D(T)$ need not be
  self-adjoint, need not be closed, and need not even be densely defined or essentially
  self-adjoint. Consequently, the unitary evolution group $e^{-it(S+T)}$ need not exist as the
  Stone group generated by $-i(S + T)$. (Separately, the display at `main.tex:190` writes
  $e^{-it(S+T)}$ without $\xi$, which is immediately corrected to $e^{-ih(S+T)}\xi$ at
  `main.tex:194`.)
* **Formal counterexamples** (all proved on the canonical Hilbert space
  $\ell^2(\mathbb{N}, \mathbb{C})$ under standard Lean axioms in
  `Papers/arxiv_2310_13296/ErrataCounterexamples.lean`):
  1. `Papers.arxiv_2310_13296.exists_selfAdjoint_add_not_isClosed_not_isSelfAdjoint`:
     taking $S$ to be the unbounded number operator $(Sx)_n = n x_n$ and $T = -S$, both $S$ and $T$
     are self-adjoint and $D(S + T) = D(S)$ is dense, yet $S + T$ is neither closed nor
     self-adjoint, and no strongly continuous unitary group $U$ has complex generator
     $-i(S + T)$.
  2. `Papers.arxiv_2310_13296.exists_selfAdjoint_add_not_dense_not_isEssentiallySelfAdjoint`:
     taking $S$ to be the number operator and $T = R_v S R_v$ where $R_v$ is the Householder
     reflection across $v^\perp$ for $v_n = (n + 1)^{-1} \in \ell^2(\mathbb{N}, \mathbb{C})
     \setminus D(S)$, both $S$ and $T$ are self-adjoint, yet
     $D(S + T) = D(S) \cap D(T) \subseteq \{v\}^\perp$ is not dense, so $S + T$ is neither
     self-adjoint nor essentially self-adjoint.
* **Sharp repair**: Add the standard hypothesis `IsSelfAdjoint (S + T)` on
  $D(S + T) = D(S) \cap D(T)$ (matching the textbook hypothesis in C. R. de Oliveira's
  *Intermediate Spectral Theory and Quantum Dynamics*, cited at `main.tex:176, 198`). Under this
  hypothesis, the paper's Uniform Boundedness Principle and telescoping proof goes through in full
  generality:
  * `Papers.arxiv_2310_13296.trotter_product_formula_domain` (Claim / Eq. `(12)` on $D(S + T)$),
  * `Papers.arxiv_2310_13296.trotter_product_formula_strong` (strong operator limit on all of
    $\mathcal{H}$),
  * `Papers.arxiv_2310_13296.trotter_product_formula_bounded` (bounded self-adjoint
    specialization, where `IsSelfAdjoint (S + T)` holds automatically), and
  * `Papers.arxiv_2310_13296.exists_unbounded_noncommuting_trotter_witness` (non-vacuity witness
    of genuinely unbounded, noncommuting self-adjoint operators on $\ell^2(\mathbb{N}, \mathbb{C})$
    satisfying all repaired hypotheses).

### 2. Weak Measurability and Strong Continuity in Stone's Theorem (`main.tex:171`)

Section 1 (`main.tex:171`) informally invokes "weak measurability" as a regularity condition for
Stone's theorem on one-parameter unitary groups. On separable complex Hilbert spaces, weak
measurability of a one-parameter unitary group implies strong continuity by von Neumann's theorem,
which is formalized in `Papers.arxiv_2310_13296.stronglyContinuousGroup_of_weaklyMeasurable` and
combined with Stone's correspondence in `Papers.arxiv_2310_13296.stone_of_weaklyMeasurable`
(`Papers/arxiv_2310_13296/UnitaryGroups.lean`). On general (possibly non-separable) Hilbert spaces,
weak measurability does not imply strong continuity; `Papers.arxiv_2310_13296.stone_infinitesimal_generator_isSelfAdjoint`
states Stone's correspondence using the standard `TauCeti.Semigroups.StronglyContinuousGroup`
carrier, which holds on arbitrary complex Hilbert spaces without requiring separability.
