# Machine Learning Detects Terminal Singularities (`arXiv:2310.20458v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory in *Machine learning detects terminal singularities*
by Tom Coates, Alexander M. Kasprzyk, and Sara Veneziale (`arXiv:2310.20458v1`).

All definitions and theorems live in `namespace Papers.arxiv_2310_20458` and are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no `sorry`s and no extra
axioms.

## Formalization Notes

The notes below record mathematical discrepancies encountered when formalizing the compiled TeX
source `main.tex` of Tom Coates, Alexander M. Kasprzyk, and Sara
Veneziale, *Machine learning detects terminal singularities*, `arXiv:2310.20458v1`. Every entry
below is accompanied by a formally verified Lean 4 counterexample satisfying all standing
admissibility and standard-form assumptions of the paper, together with a proof of the repaired
statement.

---

### 1. Sign of $f_i$ for columns $i \in s_+$ in Proposition 3 and Algorithm 1

- **Source location (`arXiv:2310.20458v1`)**: `main.tex`, Section 5, Proposition 3 (lines
  292–315), Algorithm 1 (lines 319–333), and Appendix E (lines 815–838).
- **Note**: With $\alpha_i^j = (a_j b_i - b_j a_i) / g_i$, $\alpha_i = \sum_{j=1}^N \alpha_i^j$,
  and $f_i = \alpha_i g_i / \gcd(g_i, \beta_i)$, one has
  $$\alpha_i = \frac{a b_i - b a_i}{g_i} = -\frac{a_i b - b_i a}{g_i}.$$
  For every column $i \in s_+ = \{i \mid a_i b - b_i a > 0\}$, both $\alpha_i$ and $f_i$ are
  strictly negative. Taken literally, the index range $k \in \{0, \dots, f_i - 1\}$ in
  Proposition 3 (line 306) and Appendix E (line 830) is empty whenever $i \in s_+$, so the
  verbatim universal condition holds vacuously even when the simplex $\Delta_i$ contains extra
  lattice points. Since Algorithm 1 selects the smaller of $s_+$ and $s_-$, this affects both
  Proposition 3 for any $i \in s_+$ and Algorithm 1 whenever $|s_+| \le |s_-|$.
- **Verified Lean counterexample** (`Papers/arxiv_2310_20458/TerminalityCriterion.lean`):
  Consider the $2 \times 4$ standard-form admissible weight matrix
  $$W = \begin{bmatrix} 1 & 2 & 1 & 0 \\ 0 & 1 & 1 & 1 \end{bmatrix}$$
  (`W_err1`, verified by `isAdmissibleWeight_W_err1`, `isInStandardForm_W_err1`, and integral
  kernel basis `isKernelBasis_W_err1_M_err1`). For column $i = 1 \in s_+$:
  - `fSigned_W_err1_one_neg`: $f_1 < 0$ for every Bézout pair $(A, B)$;
  - `verbatimProp3Criterion_W_err1_one`: the verbatim criterion of Proposition 3 holds vacuously;
  - `not_isMostlyEmptySimplex_M_err1_one`: $\Delta_1$ is not mostly empty, as it contains the
    non-vertex, non-origin lattice point $(-1, 0) = \tfrac{1}{2} e_0 + \tfrac{1}{2} e_2$.
- **Formalized statement**: Replace $f_i$ by $|f_i|$ (`fAbs W A B i`) in both the summation bound
  $k \in \{0, \dots, |f_i| - 1\}$ and the denominator $k \alpha_i^j / |f_i|$ (combined with the
  right-hand-side refinement in Entry 2 below). Proved necessary and sufficient in
  `isMostlyEmptySimplex_iff_criterion` and `testTerminality_eq_true_iff_isTerminalFan`.

---

### 2. Fractional part on the right-hand side of Proposition 3 when $0 \notin \Delta_i$

- **Source location (`arXiv:2310.20458v1`)**: `main.tex`, Section 5, Proposition 3 (line 312),
  Algorithm 1 (lines 319–333), and Appendix E (line 836).
- **Note**: In Proposition 3 (line 312), a lattice point in $\Delta_i$ with barycentric
  coordinates $\{k \alpha_i^j / f_i + l \beta_i^j / g_i\}$ summing to $1$ is checked against the
  origin via the condition
  $$\left\{ k \frac{\alpha_i^j}{f_i} + l \frac{\beta_i^j}{g_i} \right\} = \left\{ \frac{\alpha_i^j}{\alpha_i} \right\} \quad \text{for all } j.$$
  The unique affine coordinates of the origin with respect to the vertices of $\Delta_i$ are
  $\alpha_i^j / \alpha_i$ (without taking fractional parts). When $0 \in \Delta_i$, all
  $\alpha_i^j / \alpha_i$ lie in $[0, 1)$ and $\{\alpha_i^j / \alpha_i\} = \alpha_i^j / \alpha_i$.
  However, $0$ need not lie in $\Delta_i$ (even when $i \in s_-$ and $f_i > 0$): some
  $\alpha_i^j / \alpha_i$ can be negative (or $\ge 1$). In that case, wrapping $\alpha_i^j / \alpha_i$
  through the fractional part $\{\cdot\}$ shifts it into $[0, 1)$, so a non-origin, non-vertex
  lattice point in $\Delta_i$ can match $\{\alpha_i^j / \alpha_i\}$ and pass the verbatim test.
- **Verified Lean counterexample** (`Papers/arxiv_2310_20458/TerminalityCriterion.lean`,
  `Papers/arxiv_2310_20458/WeightedProjectiveProducts.lean`):
  Consider the $2 \times 5$ standard-form admissible weight matrix
  $$W = \begin{bmatrix} 1 & 2 & 5 & 3 & 0 \\ 0 & 0 & 1 & 1 & 1 \end{bmatrix}$$
  (`W_err2`, verified by `isAdmissibleWeight_W_err2`, `isInStandardForm_W_err2`, and
  `isKernelBasis_W_err2_M_err2`). Here $s_+ = \{0, 1, 2\}$ and $s_- = \{3, 4\}$, so Algorithm 1
  selects $I = s_-$ (`chooseSide_W_err2_eq_sNeg`), on which $f_i > 0$ for every $i \in I$
  (`fSigned_W_err2_chooseSide_pos`), isolating this issue from Entry 1. Nevertheless:
  - `verbatimAlgorithm1_W_err2`: the verbatim Algorithm 1 accepts $W$;
  - `not_isMostlyEmptySimplex_M_err2_three`: $\Delta_3$ contains the non-vertex, non-origin
    lattice point $(-1, -3, -2) = \tfrac{1}{2} e_0 + \tfrac{1}{2} e_4$ (where the shifted
    fractional parts equal $\{\alpha_3^j / \alpha_3\} = (1/2, 0, 0, 0, 1/2)$ despite
    $\alpha_3^j / \alpha_3 = (1/2, 1, 1, 0, -3/2)$, with $\alpha_3^1 / \alpha_3 = \alpha_3^2 / \alpha_3 = 1$
    and $\alpha_3^4 / \alpha_3 = -3/2$);
  - `not_isMostlyEmptyPolytope_M_err2` and `not_isTerminalFan_W_err2`: the fan polytope is not
    mostly empty and the associated toric fan is not terminal;
  - `testTerminality_W_err2_eq_false`: the repaired algorithm returns `false`.
- **Formalized statement**: Remove the fractional part on the right-hand side, requiring
  $$\left\{ k \frac{\alpha_i^j}{|f_i|} + l \frac{\beta_i^j}{g_i} \right\} = \frac{\alpha_i^j}{\alpha_i} \quad \text{for all } j.$$
  Since the left-hand side lies in $[0, 1)$, this automatically excludes every non-vertex lattice
  point when $0 \notin \Delta_i$ and identifies the origin uniquely when $0 \in \Delta_i$. Proved
  necessary and sufficient for all admissible weight matrices and all columns $i$ in
  `isMostlyEmptySimplex_iff_criterion` and `testTerminality_eq_true_iff_isTerminalFan`. When
  $i \in s_-$ and $0 \in \Delta_i$, the verbatim criterion coincides with the amended criterion
  (`isMostlyEmptySimplex_iff_verbatim_of_origin_mem`).

---

### 3. Non-strict inequality in root uniqueness for Theorem 4

- **Source location (`arXiv:2310.20458v1`)**: `main.tex`, Section 6, Theorem 4 (lines 349–374,
  citing Theorem 5.2 of `[CoatesKasprzykVeneziale2022]`; root condition at lines 357–362).
- **Note**: Theorem 4 describes $[\mu : \nu] \in \mathbb{P}^1(\mathbb{R})$ as the unique
  real root of the homogeneous polynomial
  $$\prod_{i=1}^N (a_i \mu + b_i \nu)^{a_i b} - \prod_{i=1}^N (a_i \mu + b_i \nu)^{b_i a}$$
  such that $a_i \mu + b_i \nu \ge 0$ for all $i \in \{1, \dots, N\}$. Under the non-strict
  inequality $\ge 0$, any boundary point $[\mu : \nu]$ where $a_k \mu + b_k \nu = 0$ for a column
  with $a_k > 0$ and $b_k > 0$ (while $a_i \mu + b_i \nu \ge 0$ for all $i$) makes both products
  vanish simultaneously, yielding an extra real root distinct from the interior saddle point (and
  giving $p_k = 0$, for which $\log p_k$ and $1/p_k$ in (6.2) are undefined).
- **Verified Lean counterexample** (`Papers/arxiv_2310_20458/QuantumPeriodRoot.lean`):
  Consider the $2 \times 5$ standard-form admissible weight matrix
  $$W = \begin{bmatrix} 1 & 1 & 1 & 1 & 1 \\ 0 & 0 & 1 & 1 & 2 \end{bmatrix}$$
  (`erratum3Weight`, verified by `erratum3Weight_isAdmissibleWeight` and
  `erratum3Weight_isInStandardForm`). Theorem `erratum3_spurious_boundary_root` proves that
  $(\mu, \nu) = (2, -1)$ satisfies $a_i \mu + b_i \nu \ge 0$ for every $i$ and makes both products
  equal to $0$ (at $i = 4$, where $a_4 \cdot 2 + b_4 \cdot (-1) = 0$ with exponents $a_4 b = 4$
  and $b_4 a = 10$), yet fails strict positivity (`¬ IsInteriorWeightRoot erratum3Weight 2 (-1)`)
  and is not a positive scalar multiple of the canonical interior root `normalizedRoot`.
- **Formalized statement**: Require the strict interior inequality $a_i \mu + b_i \nu > 0$ for all
  $i \in \{1, \dots, N\}$ (`IsInteriorWeightRoot`). Under this condition, existence and projective
  uniqueness hold for every admissible weight matrix (`existsUnique_normalized_interiorWeightRoot`,
  `isInteriorWeightRoot_projective_unique`), every probability $p_i$ is strictly positive
  (`growthProb_pos`), and the asymptotic formulas of Theorem 4 hold
  (`tendsto_log_periodCoeff_sub`, `periodCoeff_isEquivalent`).

## Source & Attribution

- **Title**: *Machine learning detects terminal singularities*
- **Author(s)**: Tom Coates, Alexander M. Kasprzyk, Sara Veneziale
- **Copyright**: Copyright © 2023 Tom Coates, Alexander M. Kasprzyk, Sara Veneziale (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.20458 (`arXiv:2310.20458v1`); arXiv math.AG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Boundaries

This formalization proves under standard Lean axioms the mathematical definitions, structural
theorems, terminality algorithms, asymptotic growth results, and concrete geometric examples from
Sections 2, 5, 6 and Appendices A, B, E of `arXiv:2310.20458v1`. Three subtle discrepancies found
in the verbatim compiled statements of `arXiv:2310.20458v1` (Proposition 3 / Algorithm 1 and the
root-uniqueness domain in Theorem 4, citing Theorem 5.2 of `[CoatesKasprzykVeneziale2022]`) are
repaired and accompanied by formally verified counterexamples in `## Formalization Notes`.

The following non-proof or external parts of the paper are explicitly out of scope:

1. **Empirical machine-learning workflow and benchmarks** (Sections 3–4, 6–7, Appendices B–D):
   random dataset generation, Magma/PyTorch runtimes, neural-network training, hyperparameter
   tuning, accuracy measurements, and visual plots are empirical experiments rather than
   mathematical theorems.
2. **Gromov–Witten identification in Theorem 4** (Section 6, citing Theorem 5.2 of
   `[CoatesKasprzykVeneziale2022]`): Theorem 4 is formalized and proved from scratch for the
   combinatorial toric period sequence $c_d = [x^0]\bigl(\sum_{j=1}^N x^{e_j}\bigr)^d$ (which
   equals the regularized quantum period of a Fano toric variety by Givental's mirror theorem);
   Gromov–Witten invariants $r_d$ and the mirror-theorem identification $c_d = d!\, r_d$ are not
   formalized here.
3. **Large-scale enumerations in Appendix B**: exhaustive enumeration of all terminal weighted
   projective spaces with weights $\le 7$ in dimensions $1 \le d \le 7$ (Table 2, yielding 8,792
   eight-dimensional products) and Øbro's classification of the 62 smooth Fano toric 8-folds of
   Picard rank two are cited or computational enumerations and are not re-enumerated here.

## Module Structure

| Module | Paper section(s) | Main formalised results |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2310_20458/Defs.lean) | §2, §3 | Weight matrices `W`, conditions (0)–(4) (`IsAdmissibleWeight`), `SL_2(ℤ)` invariance, standard form (`IsInStandardForm`), unstable subspaces `S_+`/`S_-`, kernel bases (`IsKernelBasis`), fan polytope `fanPolytope`, omitted-vertex simplices `deletedSimplex`, and `IsMostlyEmptyPolytope` / `IsMostlyEmptySimplex`. |
| [`KernelLattice.lean`](Papers/arxiv_2310_20458/KernelLattice.lean) | §2, App. A | Reduction to standard form (`exists_standardForm_of_isAdmissibleWeight`), existence of integral kernel bases (`exists_isKernelBasis`), dual exact sequence (`IsKernelBasis.sum_smul_row_eq_zero_iff`), equivalence of well-formedness with ray primitivity (`isWellFormedWeight_iff_forall_isPrimitive`), and distinctness of ray generators (`IsAdmissibleWeight.row_injective`). |
| [`FanAndTerminality.lean`](Papers/arxiv_2310_20458/FanAndTerminality.lean) | App. A | Gale dual complete simplicial toric fan `galeDualFan` on `TauCeti.Toric.Fan` (`isComplete_galeDualFan`, `isSimplicial_galeDualFan`), ray bijection (`galeDualFanRayEquiv`), divisor class group `Cl(Σ) ≃+ ℤ²` (`galeDualFanWeilClassGroupEquiv`), Reid's cone-by-cone terminality criterion equivalent to `P` being mostly empty (`isTerminalFan_galeDualFan_iff_isMostlyEmptyPolytope`), and the index-3 quotient-grading exception `(ℙ¹ × ℙ²) / μ₃` (`quotientGrading_p1_p2_mu3`). |
| [`TerminalityCriterion.lean`](Papers/arxiv_2310_20458/TerminalityCriterion.lean) | §5, App. E | Triangulations of `P` by `Δ_i` (`fanPolytope_eq_biUnion_deletedSimplex_sPos`, `fanPolytope_eq_biUnion_deletedSimplex_sNeg`), amended Proposition 3 (`isMostlyEmptySimplex_iff_criterion`, and verbatim agreement when `i ∈ s_-` and `0 ∈ Δ_i` in `isMostlyEmptySimplex_iff_verbatim_of_origin_mem`), computable Algorithm 1 (`testTerminality`, `testTerminality_eq_true_iff_isMostlyEmptyPolytope`), verified counterexamples `W_err1` and `W_err2`, and positive witness `ℙ² × ℙ²` (`W_p2p2`). |
| [`QuantumPeriodRoot.lean`](Papers/arxiv_2310_20458/QuantumPeriodRoot.lean) | §6 | Strictly positive saddle-point root `IsInteriorWeightRoot`, equivalence with the homogeneous polynomial equation (`isInteriorWeightRoot_iff_prod_eq_of_nonneg`), existence and projective uniqueness (`existsUnique_normalized_interiorWeightRoot`, `isInteriorWeightRoot_projective_unique`), counterexample `erratum3Weight` for the non-strict inequality, growth coefficients `growthCoeffA` / `growthCoeffB`, and Shannon-entropy / log-sum bound `A ≤ log N` (`growthCoeffA_le_log`, `growthCoeffA_le_log_ten`). |
| [`QuantumPeriodAsymptotics.lean`](Papers/arxiv_2310_20458/QuantumPeriodAsymptotics.lean) | §6 (Thm. 4) | Toric constant-term period sequence `periodCoeff`, vanishing off multiples of the Fano index (`periodCoeff_eq_zero_of_not_dvd`), eventual positivity (`eventually_periodCoeff_pos`), and sharp logarithmic and multiplicative asymptotics (`tendsto_log_periodCoeff_sub`, `periodCoeff_isEquivalent`). |
| [`WeightedProjectiveProducts.lean`](Papers/arxiv_2310_20458/WeightedProjectiveProducts.lean) | §5, App. A, App. B | Headline equivalence `testTerminality_eq_true_iff_isTerminalFan`, weighted projective space fans `wpsFan`, Kasprzyk's Proposition 2.3 terminality criterion (`isTerminalWPSPolytope_iff_kasprzyk`), product fan equivalence `galeDualFan_blockDiagWeight_equiv_prod` via `TauCeti.Toric.Fan.prod`, product terminality (`isTerminalFan_blockDiagWeight_iff_fans`), and concrete examples `ℙ(1,1,2)` (cone multiplicity 2, non-regular, non-terminal), `ℙ(1,1,1,2)`, and `ℙ(1,1,1,2) × ℙ(1,1,1,2)`. |

## Verification

Build and check the top-level module:

```bash
lake build
lake exe axioms --module Papers.arxiv_2310_20458
```
