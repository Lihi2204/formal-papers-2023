# Estimation of Function's Supports Under Arithmetic Constraints (`arXiv:2311.11025`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Norbert Hegyvári's paper *"Estimation of function's supports under
arithmetic constraints"* (`arXiv:2311.11025`), proved in full under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or `sorry`s.

## Formalization Notes

- **Proof method for  / **: While both Section 3 lemmas (the spectral
  formula for total influence and the fourth-moment identity  for additive energy) are
  formalized directly, the source manuscript's truncated Hamming-weight proof of  omits
  the $S = \emptyset$ Fourier term and estimates $\sum_{1 \le |S| \le R} (1 - |S|/R)^2 \le R/3$
  without accounting for the $\binom{n}{k}$ multiplicity of $k$-element subsets. In
  `Uncertainty.lean`, `three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq` establishes the
  amended inequality for all nonempty proper subsets $A \subsetneq \mathbb{F}_2^n$ via the
  representation Cauchy–Schwarz bound $|A|^4 \le 2^n E(A)$, the discrete Poincaré inequality
  $4(|A|/2^n)(1 - |A|/2^n) \le I(\mathbf{1}_A)$, the Donoho–Stark uncertainty principle
  `donoho_stark_fin2`, and complement symmetry ($A \mapsto \mathbb{F}_2^n \setminus A$).
- **Generalization of Theorem **: `card_supportFinset_lt_rpow_of_addEnergy_le`,
  `card_supportFinset_le_rpow_of_addEnergy_le`, and `card_supportFinset_ll_of_addEnergy_eq` hold
  for every $\eta < 1$ under $E(A) \le |A|^{2+\eta}/n$ with the explicit constant
  $C = (128/3)^{1/(1-\eta)}$ independent of $n$ and $f$, without needing the asymptotic condition
  $n / |\mathrm{supp}(f)| \to 0$ (as $n$ cancels cleanly against $I(f) \le n$).
- **Prime-field uncertainty remark**: In Section 1, the informal passing reference to the
  prime-field uncertainty principle writes $f : \mathbb{Z}_p \mapsto \mathbb{Z}_p$ with bound $p$;
  `tao_prime_uncertainty` states the standard complex-valued theorem
  $p + 1 \le |\mathrm{supp}(f)| + |\mathrm{supp}(\widehat{f})|$ for nonzero
  $f : \mathbb{Z}_p \to \mathbb{C}$.

The notes below record the boundary discrepancy identified in the compiled LaTeX source
(`main.tex`, `arXiv:2311.11025`, Norbert Hegyvári,
*"Estimation of function's supports under arithmetic constraints"*) and its verified repair
in `Papers/arxiv_2311_11025/`.

### 1. Missing non-degeneracy hypotheses in Theorem  / Equation 

- **Source location**: `main.tex`, Section 3, Theorem 
  and Equation  (lines 185–190).
- **Source statement**: For $f : \{0, 1\}^n \to \{0, 1\}$ with support $A = f^{-1}(1)$,
  $$\frac{3 |A|^3}{128 E(A)} < I(f)\,|\mathrm{supp}(\widehat{f})|^2.$$
- **Note**: The statement omits the non-degeneracy assumptions $A \ne \emptyset$ and
  $A \ne \mathbb{F}_2^n$ (equivalently, that $f$ is non-constant). At both boundary sets
  $A \subseteq \mathbb{F}_2^n$, the indicator $f = \mathbf{1}_A$ satisfies every standing
  assumption of the theorem, yet the strict inequality fails:
  1. **Empty support ($A = \emptyset$, $f \equiv 0$)**: For every $n \in \mathbb{N}$,
     $E(\emptyset) = 0$, so the left-hand side divides by zero (evaluating to $0$ under totalized
     division), while $I(0) = 0$ (`totalInfZ2_boolInd_empty`) and $\mathrm{supp}(\widehat{0}) =
     \emptyset$ (`fourierSupport_boolInd_empty`), making the inequality reduce to the false
     statement $0 < 0$.
     - **Lean 4 counterexample and formalization**: `Papers.arxiv_2311_11025.not_uncertainty_ineq_empty`.
  2. **Full space ($A = \mathbb{F}_2^n$, $f \equiv 1$)**: For every $n \in \mathbb{N}$, the
     denominator $128 E(\mathbb{F}_2^n) = 128 \cdot 2^{3n} > 0$ (`addEnergy_univ`) is strictly
     positive, the left-hand side evaluates to $3 / 128$, and the right-hand side evaluates to
     $I(\mathbf{1}_{\mathbb{F}_2^n}) \cdot |\mathrm{supp}(\widehat{\mathbf{1}_{\mathbb{F}_2^n}})|^2
     = 0 \cdot 1^2 = 0$ (`totalInfZ2_boolInd_univ`, `card_fourierSupport_boolInd_univ`), reversing
     the strict inequality ($0 < 3 / 128$).
     - **Lean 4 counterexample and formalization**: `Papers.arxiv_2311_11025.not_uncertainty_ineq_univ`.
- **Formalization**: `Papers.arxiv_2311_11025.three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq`
  and `Papers.arxiv_2311_11025.uncertainty_ineq_of_isZeroOneValued` include the hypotheses
  `A.Nonempty` and `A ≠ Finset.univ` (`(Function.supportFinset f).Nonempty` and
  `Function.supportFinset f ≠ Finset.univ`), under which the strict inequality holds
  unconditionally for all $n \in \mathbb{N}$.

## Source & Attribution

- **Title**: *Estimation of function's supports under arithmetic constraints*
- **Author(s)**: Norbert Hegyvári
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2311.11025 (`arXiv:2311.11025v1`); arXiv math.CO (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Summary

- **Formalized scope**: All formalizable definitions, equations, lemmas, and theorems from the
  compiled body of `main.tex` (Sections 1–3, lines 1–326) are
  formalized inside `namespace Papers.arxiv_2311_11025` under standard Lean axioms
  (`propext`, `Classical.choice`, `Quot.sound`), with Theorem  / Equation 
  repaired by adding the missing non-degeneracy assumptions $A \ne \emptyset$ and
  $A \ne \mathbb{F}_2^n$ (see `## Formalization Notes`) and Theorem  generalized to all
  $\eta < 1$ without requiring the asymptotic condition $n / |\mathrm{supp}(f)| \to 0$.
- **Non-vacuity witnesses**:
  - `exists_noncoset_witness_uncertainty_ineq`: exhibits the non-coset subset
    $A = \{0, e_0, e_1, e_2\} \subseteq \mathbb{F}_2^3$ ($|A| = 4$, $|A|^2 < E(A) = 40 < |A|^3$)
    satisfying the repaired uncertainty inequality .
  - `exists_cubicGraph_witness_addEnergy_eq_rpow_div`: exhibits the $\mathrm{GF}(32)$ cubic graph
    $A = \{(x, x^3) : x \in \mathrm{GF}(32)\} \subseteq \mathbb{F}_2^{10}$ with $|A| = 32$,
    $E(A) = 3008$, and $\eta = \log_{32}(30080) - 2 \in (0, 1)$ satisfying
    $E(A) = |A|^{2 + \eta} / 10$ simultaneously with the explicit power-law bound of .

## Module Guide & Source Correspondence

| Module | Source items | Key declarations (`Papers.arxiv_2311_11025.*`) |
|:--- |:--- |:--- |
| `Papers.arxiv_2311_11025.Preliminaries` | Section 1 (, prime-field remark) & Section 2 (, Fourier, convolution, influences, additive energy) | `IsZeroOneValued`, `boolInd`, `expectFin2`, `innerFin2`, `walshCharZ2`, `fourierZ2`, `fourierSupport`, `convZ2`, `convZ2_assoc`, `fourierZ2_convZ2`, `innerFin2_eq_sum_fourierZ2`, `expectFin2_sq_eq_sum_fourierZ2`, `sum_fourierZ2_boolInd_sq`, `donoho_stark_finiteAbelian`, `donoho_stark_fin2`, `tao_prime_uncertainty`, `coordInfZ2`, `totalInfZ2`, `totalInfZ2_le`, `card_sq_le_addEnergy`, `addEnergy_le_card_cube` |
| `Papers.arxiv_2311_11025.InfluenceAndEnergy` | Section 3 Lemma 1 (spectral influence), Section 3 Lemma 2, discrete Poincaré & CS bridges | `totalInfZ2_eq_four_mul_sum_fourierCoeff_sq`, `totalInfZ2_eq_four_mul_sum_hammingWeight_fourierZ2_sq`, `addEnergy_div_pow_eq_expect_four`, `expect_four_eq_sum_fourierZ2_pow_four`, `addEnergy_div_pow_eq_sum_fourierZ2_pow_four`, `four_mul_density_mul_one_sub_le_totalInfZ2`, `card_pow_four_le_two_pow_mul_addEnergy` |
| `Papers.arxiv_2311_11025.Uncertainty` | Section 3 Theorem , Theorem , boundary counterexamples, non-vacuity witnesses | `three_mul_card_cube_div_addEnergy_lt_totalInfZ2_mul_sq`, `uncertainty_ineq_of_isZeroOneValued`, `card_supportFinset_lt_rpow_of_addEnergy_le`, `card_supportFinset_le_rpow_of_addEnergy_le`, `card_supportFinset_ll_of_addEnergy_eq`, `not_uncertainty_ineq_empty`, `not_uncertainty_ineq_univ`, `exists_noncoset_witness_uncertainty_ineq`, `exists_cubicGraph_witness_addEnergy_eq_rpow_div` |
| `Papers.arxiv_2311_11025` | Root module | Re-exports all three paper modules |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2311_11025'
lake exe axioms --module 'Papers.arxiv_2311_11025'
```
