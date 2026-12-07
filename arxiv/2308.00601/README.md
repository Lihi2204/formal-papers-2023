# Lean 4 Formalization of `arXiv:2308.00601v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On Simultaneous Symplectic Diagonalization in the sense of Williamson's Theorem*
- **Author(s)**: Rudra Kamat
- **Copyright**: Copyright © 2023 Rudra Kamat (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.00601 (`arXiv:2308.00601v4`, submitted 2023-07-05); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

This project formalizes every compiled definition, construction, lemma, proposition, theorem, corollary, example, and appendix computation in `main.tex` (`arXiv:2308.00601v4`) inside `namespace Papers.arxiv_2308_00601`, verified strictly **under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)** with zero `sorry`s, zero megatheorems, and zero conjecture axioms.

Several statement and sign discrepancies in the source preprint are formalized with standard-Lean-axioms counterexamples alongside their sharp repaired theorems and all downstream results; see [Formalization Notes](#formalization-notes) for details (`re1`, `will`, `horm1`, `claim1`, `lem4`, `simul`, `simul2`, `constr`, and Section 4.2 non-squeezing). Sections 1 (historical prose), 5 (Conclusion), and the Acknowledgement contain no standalone formal theorems beyond the formalized statements.

## Module Structure

- [`Defs.lean`](Papers/arxiv_2308_00601/Defs.lean) — orthogonal, symplectic, and orthosymplectic automorphism groups (`orthogonalEndGroup`, `symplecticEndGroup`, `orthosymplecticEndGroup`), `ℝ^{2n}` coordinate equivalences (`darbouxSumEquiv`, `stdCoordEquiv`, `matrixSymplecticForm`, `stdComplexStructure`), associated bilinear form `assocForm`, skew-adjoint quadratic-form operators (`skewEnd`, `hamEnd`), complexification bridges (`complexSymplectic`, `complexAssoc`, `complexSkewEnd`), and Darboux-basis splitting (`joinDarbouxBasis`).
- [`Williamson.lean`](Papers/arxiv_2308_00601/Williamson.lean) — Section 1 and Section 2 preliminaries (`lem1`–`lem3`), sign-discrepancy witnesses (`re1_matrix_sign_discrepancy`, `will_sign_discrepancy`), positive-definite Williamson's theorem (`williamson_posDef`, `williamson_posDef_hamEnd`, `williamson_posDef_matrix`), symplectic eigenspace direct sum (`williamson_eigenspace_directSum`, Eq. 1), and quadratic Hamiltonian flows in `Sp(ℝ^{2n})` (`hamiltonian_flow_mem_symplecticGroup`).
- [`PosSemidefHormander.lean`](Papers/arxiv_2308_00601/PosSemidefHormander.lean) — Section 2 positive-semidefinite Hörmander results (`lem9`, `prop1`, `lem7`, `lem6`, `lem8`), counterexample `horm1_k_ge_one_counterexample` and repaired theorem `hormander_posSemidef` / `hormander_posSemidef_matrix`, Corollary `semi` (`hormander_posSemidef_of_isSymplectic_ker`), and Appendix 6.1 (`posSemidef_matrix_williamson_of_isSymplectic_ker`).
- [`HyperbolicHormander.lean`](Papers/arxiv_2308_00601/HyperbolicHormander.lean) — Section 2 quadratic-form signatures and Sylvester's law (`formSignature`, `formSignature_eq_of_equivalent`), hyperbolic plane example (`ex1`: `hypMatrix`, `hypForm`), isotropic/definite/complexified eigenspace claims (`claim1_bot_counterexample`, `claim1_radical_counterexample`, `claim1`, `claim2`, `claim3`), and hyperbolic Hörmander normal-form theorem (`hormander_hyperbolic`, `hormander_hyperbolic_matrix`).
- [`SimultaneousDiagonalization.lean`](Papers/arxiv_2308_00601/SimultaneousDiagonalization.lean) — Section 3 invariant complex subspace analysis (`lem4_backward_counterexample`, `lem4_forward`, `lem4_iff`), commutator vs. Poisson bracket (`lem5`, `lem5_quadratic`, `lem5_matrix_remark`), and simultaneous Williamson diagonalization for positive-definite pairs and families (`simul_sign_discrepancy`, `simultaneous_williamson_posDef`, `simultaneous_williamson_posDef_hamEnd`, `simultaneous_williamson_posDef_matrix`, `simultaneous_williamson_family_posDef`, `simultaneous_williamson_family_posDef_matrix`).
- [`SimultaneousCorollaries.lean`](Papers/arxiv_2308_00601/SimultaneousCorollaries.lean) — Section 3 positive-semidefinite simultaneous diagonalization (`simul2_nested_index_counterexample`, `simultaneous_williamson_posSemidef`, `ker_skewEnd_isSymplectic_of_posSemidef_commute`, `simultaneous_williamson_posSemidef_matrix`), non-simultaneous Jordanizability of `J_n` and `J_n^2` (`jordanBlock_not_simultaneously_jordanizable`), Corollary 3.4 (`orthosymplectic_williamson_iff_commute_symplecticJ`), fractional power commutativity `[J A^s, J B^s] = 0` (`commute_symplecticJ_rpow`), and weighted geometric means `A #_t B` (`simultaneous_williamson_weightedGeometricMean`).
- [`Applications.lean`](Papers/arxiv_2308_00601/Applications.lean) — Section 4.1 non-interacting and interacting partition functions (`partitionFunction_nonInteracting`, `partitionFunction_interacting`), Section 4.2 Hörmander constraints and Proposition `constr` (`hormanderConstraints`, `hormanderConstraints_second_class`, `hormander_constraint_extension`), symplectic capacities, cylinders/balls, and Gromov non-squeezing (`symplecticCylinderAt`, `cylMatrix`, `ellMatrix`, `gromov_chained_ineq_false`, `gromov_constraint_disjunction`, `gromov_hypersurface_characterization`, `gromov_hypersurface_sharpness`), Appendix 6.2 explicit $2 \times 2$ and $4 \times 4$ computations (`example_2x2_symplecticEigenvalues`, `example_4x4_symplecticEigenvalues`), and Appendix 6.3 one-parameter Gaussian integral evaluation (`gaussian_integral_via_param`).

## Source-to-Lean Correspondence

| Paper section / label (`main.tex`) | Formalized module(s) & key declarations |
| :--- | :--- |
| Sec 1 (`re1` L21–30, groups L32–38, complex structure L41–42) | `Defs.lean` (`orthogonalEndGroup`, `symplecticEndGroup`, `orthosymplecticEndGroup`, `matrixSymplecticForm`, `stdComplexStructure`); `Williamson.lean` (`matrixSymplecticForm_apply_eq_sum`, `matrixSymplecticForm_eq_dotProduct_stdComplexStructure`, `complexModule_smul_eq`, `stdComplexStructure_complexModule_smul`) |
| Sec 2 (`back`, symplectic subspaces & dimension L58–76, `A`, `F`, `re1`, `V^ℂ` L78–87) | `Defs.lean` (`assocForm`, `skewEnd`, `hamEnd`, `skewEnd_toMatrix_eq`, `hamEnd_toMatrix_eq`, `complexSymplectic`, `complexAssoc`, `complexSkewEnd`); `Williamson.lean` (`symplectic_finrank_add_orthogonal`, `even_finrank_of_symplectic`, `isSymplectic_iff_forall_ne_zero_exists`, `isSymplectic_iff_exists_darboux_basis`, `re1_matrix_sign_discrepancy`, `complexSymplecticBasis`, `isDarboux_complexSymplecticBasis`) |
| Sec 2 (`lem1`, `lem2`, `lem3`, L89–126) | `Williamson.lean` (`complexSymplectic_eq_zero_of_mem_eigenspace`, `eigenspace_complexSkewEnd_nonzero_purelyImaginary`, `eigenspace_purelyImaginary_real_imag_parts`) |
| Sec 2 (`will`, Eq. 1, Hamiltonian flow, L130–196) | `Williamson.lean` (`will_sign_discrepancy`, `williamson_posDef`, `williamson_posDef_hamEnd`, `williamson_posDef_matrix`, `williamson_eigenspace_directSum`, `hamiltonian_flow_mem_symplecticGroup`) |
| Sec 2 (`lem9`, `prop1`, `lem7`, `lem6`, `lem8`, L212–265) | `PosSemidefHormander.lean` (`complexSymplectic_eq_zero_of_mem_maxGenEigenspace`, `assocForm_eq_zero_of_apply_eq_zero_of_nonneg`, `mem_ker_skewEnd_of_apply_eq_zero_of_nonneg`, `maxGenEigenspace_skewEnd_nonzero_purelyImaginary`, `range_eq_orthogonal_ker_of_skewAdjoint`, `maxGenEigenspace_skewEnd_eq_eigenspace`) |
| Sec 2 (`horm1`, `semi`, L266–328) | `PosSemidefHormander.lean` (`horm1_k_ge_one_counterexample`, `hormander_posSemidef`, `hormander_posSemidef_matrix`, `hormander_posSemidef_of_isSymplectic_ker`, `hormander_posSemidef_of_isSymplectic_ker_matrix`) |
| Sec 2 (`def1`, `ex1`, `claim1`, `claim2`, `claim3`, `horm2`, L331–495) | `HyperbolicHormander.lean` (`formSignature`, `formSignature_eq_of_equivalent`, `hypMatrix`, `hypForm`, `hypForm_signature`, `hypForm_example_subspaces`, `claim1_bot_counterexample`, `claim1_radical_counterexample`, `claim1`, `claim2`, `claim3`, `hormander_hyperbolic`, `hormander_hyperbolic_matrix`) |
| Sec 3 (`lem4` / `eq:2`, `lem5`, Remark L529, `simul`, L504–543) | `SimultaneousDiagonalization.lean` (`lem4_backward_counterexample`, `lem4_forward`, `lem4_iff`, `lem5`, `lem5_quadratic`, `lem5_matrix_remark`, `simul_sign_discrepancy`, `simultaneous_williamson_posDef`, `simultaneous_williamson_posDef_hamEnd`, `simultaneous_williamson_posDef_matrix`) |
| Sec 3 (`simul2`, `J_n` example, `3.4`, `simulcor`, rpow thm, `#_t` cor, L546–612) | `SimultaneousCorollaries.lean` (`simul2_nested_index_counterexample`, `simultaneous_williamson_posSemidef`, `ker_skewEnd_isSymplectic_of_posSemidef_commute`, `simultaneous_williamson_posSemidef_matrix`, `jordanBlock_not_simultaneously_jordanizable`, `orthosymplectic_williamson_iff_commute_symplecticJ`, `commute_symplecticJ_rpow`, `simultaneous_williamson_weightedGeometricMean`); `SimultaneousDiagonalization.lean` (`simultaneous_williamson_family_posDef`, `simultaneous_williamson_family_posDef_matrix`) |
| Sec 4.1 (partition functions, L615–641) | `Applications.lean` (`partitionFunction_nonInteracting`, `partitionFunction_interacting`) |
| Sec 4.2 (`constr`, symplectic capacity, `cyl`, `ell`, Gromov non-squeezing, L643–781) | `Applications.lean` (`hormanderConstraints`, `hormanderConstraintSurface`, `hormanderConstraints_second_class`, `hormander_constraint_extension`, `symplecticCapacity_apply_symplecticBall`, `symplecticCapacity_apply_symplecticCylinderAt`, `symplecticCapacity_rescaling_ne_zero`, `symplecticCylinderAt`, `cylMatrix`, `ellMatrix`, `gromov_chained_ineq_false`, `gromov_nonSqueezing_at`, `gromov_constraint_disjunction`, `gromov_hypersurface_characterization`, `gromov_hypersurface_sharpness`) |
| App 6.1, 6.2, 6.3 (`appen`, `6.3`, L787–1002) | `PosSemidefHormander.lean` (`posSemidef_matrix_williamson_of_isSymplectic_ker`); `Applications.lean` (`ex2Q`, `example_2x2_symplecticEigenvalues`, `ex4Q`, `example_4x4_symplecticEigenvalues`, `gaussianParam`, `gaussian_integral_via_param`) |

## Formalization Notes

During formalization of Rudra Kamat, *"On Simultaneous Symplectic Diagonalization in the sense of Williamson's Theorem"* (`arXiv:2308.00601v4`, `main.tex`), several minor literal-text statement and sign discrepancies were identified. Each literal discrepancy is witnessed by a compiling standard-Lean-axioms counterexample theorem in `Papers.arxiv_2308_00601`, paired with a sharp repaired theorem and all downstream results.

### 1. Sign Convention for `F` (`re1`, `will`, `simul`, `simul2`)

- **Source location**: `main.tex:82-84` (Remark `re1`), `main.tex:130-145` (Theorem `will`), `main.tex:532-540` (Theorem `simul`), `main.tex:546-554` (Theorem `simul2`).
- **Discrepancy**: With the paper's conventions $\omega(x, y) = x^T J_{2n} y$ (`main.tex:29`, $J_{2n}^2 = -I_{2n}$), $\omega(x_j, y_j) = 1$ (`main.tex:58-60`), and $A(v, w) = \omega(v, F w)$ (`main.tex:80`), the matrix representing $F$ is $-J_{2n} M_A$ rather than $+J_{2n} M_A$. Correspondingly, for a positive-definite quadratic form $f(v) = \sum_{j=1}^n \mu_j (s_j^2 + t_j^2)$ with $\mu_j > 0$, positivity requires $F x_j = \mu_j y_j$ and $F y_j = -\mu_j x_j$, whereas the negated operator $-F = \mathrm{hamEnd}\,\omega\,f$ has matrix $+J_{2n} M_A$ and satisfies $(-F) x_j = -\mu_j y_j$ and $(-F) y_j = \mu_j x_j$. (In the proof of `will` at `main.tex:134`, choosing $x_1 = c x, y_1 = c y$ with $c = \omega(y, x)^{-1/2}$ gives $\omega(y_1, x_1) = 1$ rather than $\omega(x_1, y_1) = 1$.)
- **Counterexamples**: `Papers.arxiv_2308_00601.re1_matrix_sign_discrepancy`, `Papers.arxiv_2308_00601.will_sign_discrepancy` (`Williamson.lean`), and `Papers.arxiv_2308_00601.simul_sign_discrepancy` (`SimultaneousDiagonalization.lean`).
- **Repaired statements**: `Papers.arxiv_2308_00601.skewEnd_toMatrix_eq`, `Papers.arxiv_2308_00601.hamEnd_toMatrix_eq` (`Defs.lean`), `Papers.arxiv_2308_00601.williamson_posDef`, `Papers.arxiv_2308_00601.williamson_posDef_hamEnd` (`Williamson.lean`), `Papers.arxiv_2308_00601.simultaneous_williamson_posDef`, `Papers.arxiv_2308_00601.simultaneous_williamson_posDef_hamEnd` (`SimultaneousDiagonalization.lean`), and `Papers.arxiv_2308_00601.simultaneous_williamson_posSemidef` (`SimultaneousCorollaries.lean`).

### 2. Lower Bound `1 ≤ k` in Positive-Semidefinite Results (`horm1`, `constr`)

- **Source location**: `main.tex:267` (Theorem `horm1`) and `main.tex:714` (Proposition `constr`).
- **Discrepancy**: Theorem `horm1` writes $1 \le k \le k + l \le n$ and Proposition `constr` writes $1 \le k \le n$. However, a positive-semidefinite quadratic form $f$ can have zero nonzero symplectic eigenvalues (e.g., $f = 0$ or $f(q, p) = q^2$ on $\mathbb{R}^2$), in which case $k = 0$. The sharp bound is $0 \le k$ ($k + l \le n$ in `horm1`, $k \le n$ in `constr`).
- **Counterexample**: `Papers.arxiv_2308_00601.horm1_k_ge_one_counterexample` (`PosSemidefHormander.lean`).
- **Repaired theorems**: `Papers.arxiv_2308_00601.hormander_posSemidef`, `Papers.arxiv_2308_00601.hormander_posSemidef_matrix` (`PosSemidefHormander.lean`), and `Papers.arxiv_2308_00601.hormander_constraint_extension` (`Applications.lean`).

### 3. Isotropic Subspaces for Signature `(p, 1)` (`claim1`)

- **Source location**: `main.tex:351-353` (Claim `claim1`).
- **Discrepancy**: The literal statement claims that all $A$-isotropic subspaces of a symmetric bilinear form of signature $(p, 1)$ are $1$-dimensional. In general, $\{0\}$ is $A$-isotropic of dimension $0$, and $\mathrm{Rad}(A)$ is $A$-isotropic and may have dimension $\ge 2$ since signature $(p, 1)$ does not force nondegeneracy. Requiring $W \neq \{0\}$ and $W \cap \mathrm{Rad}(A) = \{0\}$ (matching Example `ex1` at `main.tex:348`) yields $\dim_{\mathbb{R}} W = 1$.
- **Counterexamples**: `Papers.arxiv_2308_00601.claim1_bot_counterexample` and `Papers.arxiv_2308_00601.claim1_radical_counterexample` (`HyperbolicHormander.lean`).
- **Repaired claim & Section 2 proof notes**: `Papers.arxiv_2308_00601.claim1` (`HyperbolicHormander.lean`). In the Section 2 hyperbolic proofs, `main.tex:365` writes $v_- - v_-$ for $v_+ - v_-$, `main.tex:455` refers to `claim3` where `claim2` is intended, and in the proof of `horm2`, $x \in V_{-\lambda}, y \in V_\lambda$ (`main.tex:404`) and $(F^3 y, F y, y, F^2 y)$ (`main.tex:460`) give the exact stated normal forms under $A(v, w) = \omega(v, F w)$; the theorem statement `horm2` itself holds verbatim (`Papers.arxiv_2308_00601.hormander_hyperbolic`, `Papers.arxiv_2308_00601.hormander_hyperbolic_matrix`).

### 4. Backward Direction of Symplectic-Eigenspace Decomposition (`lem4`)

- **Source location**: `main.tex:504-508` (Proposition `lem4`).
- **Discrepancy**: While an $F$-invariant complex subspace $P \subseteq V^{\mathbb{C}}$ decomposes as $\bigoplus_{j=1}^k (B_{\lambda_j} \cap P)$ where $B_{\lambda_j} = V_{i\mu_j} \oplus V_{-i\mu_j}$, the converse fails: taking $V = \mathbb{R}^2$, $f(q, p) = q^2 + p^2$, and $P = \mathrm{span}_{\mathbb{C}}\{1 \otimes (e_1, 0)\}$ gives $k = 1$, $B_i = V^{\mathbb{C}}$, and $P = B_i \cap P$, yet $P$ is not $F$-invariant. Replacing $B_{\lambda_j} \cap P$ by $(V_{i\mu_j} \cap P) \oplus (V_{-i\mu_j} \cap P)$ yields an exact characterization.
- **Counterexample**: `Papers.arxiv_2308_00601.lem4_backward_counterexample` (`SimultaneousDiagonalization.lean`).
- **Repaired equivalence**: `Papers.arxiv_2308_00601.lem4_forward` and `Papers.arxiv_2308_00601.lem4_iff` (`SimultaneousDiagonalization.lean`).

### 5. Nested Prefix Indexing in Semidefinite Simultaneous Diagonalization (`simul2`)

- **Source location**: `main.tex:546-554` (Theorem `simul2`).
- **Discrepancy**: The literal statement of `simul2` indexes the positive symplectic eigenvalues of $f$ and $g$ on nested prefixes $\{1, \dots, k\}$ and $\{1, \dots, l\}$ of the same Darboux basis. However, on $\mathbb{R}^4$, $f(q, p) = q_0^2 + p_0^2$ and $g(q, p) = q_1^2 + p_1^2$ are positive semidefinite, Poisson-commute, and satisfy $\ker F \cap \ker G = \{0\}$ (symplectic), yet no Darboux ordering simultaneously places both supports in prefixes $\{1, \dots, k\}$ and $\{1, \dots, l\}$. Allowing nonnegative weights $\mu_j, \gamma_j \ge 0$ over $1 \le j \le n$ gives the faithful characterization.
- **Counterexample**: `Papers.arxiv_2308_00601.simul2_nested_index_counterexample` (`SimultaneousCorollaries.lean`).
- **Repaired theorems**: `Papers.arxiv_2308_00601.simultaneous_williamson_posSemidef` and `Papers.arxiv_2308_00601.simultaneous_williamson_posSemidef_matrix` (`SimultaneousCorollaries.lean`).

### 6. Non-Squeezing Constraint Inequality and Capacity Radius Notation (`L741`, `L780`)

- **Source location**: `main.tex:738-742` (Definition of Symplectic Capacity) and `main.tex:780` (Section 4.2).
- **Discrepancy**:
  1. From $R \le R \sqrt{|1 - \chi_l C_{ll} \chi_l|}$ (`main.tex:780`), the paper writes the chained inequality $2 \le \chi_l C_{ll} \chi_l \le 0$, which has no real solutions. The condition $|1 - \alpha| \ge 1$ yields the disjunction $\alpha \le 0 \lor 2 \le \alpha$ (which for $\alpha = \sum_l C_{ll} \chi_l^2 \ge 0$ specializes to $\alpha = 0 \lor 2 \le \alpha$).
  2. In `main.tex:741`, $B(R)$ and $Z_j(R)$ are written with $\le R$ instead of $\le R^2$, whereas `main.tex:740`, Definition `cyl` (`main.tex:755`), and Definition `ell` (`main.tex:764`) use $R^2$; `main.tex:738` also writes $c(\lambda \Omega) = \lambda^2 c(\Omega)$ for all $\lambda \in \mathbb{R}$, which on open domains requires $\lambda \neq 0$ (since $0 \cdot U$ is not open for nonempty open $U \subseteq \mathbb{R}^{2n}$, $n \ge 1$).
- **Disproof & repaired results**: `Papers.arxiv_2308_00601.gromov_chained_ineq_false`, `Papers.arxiv_2308_00601.gromov_constraint_disjunction`, `Papers.arxiv_2308_00601.gromov_hypersurface_characterization`, `Papers.arxiv_2308_00601.gromov_hypersurface_sharpness`, and `Papers.arxiv_2308_00601.symplecticCapacity_rescaling_ne_zero` (`Applications.lean`).

## Verification

Verified on Lean `v4.36.0` via:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system 'Papers.arxiv_2308_00601'
```
