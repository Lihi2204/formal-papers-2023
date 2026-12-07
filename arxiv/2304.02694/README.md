# Zeros Transfer For Recursively defined Polynomials (`arXiv:2304.02694v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Bernhard Heim, Markus Neuhauser, and Robert Tröger**, *Zeros Transfer For
Recursively defined Polynomials*, `arXiv:2304.02694v1` (*Research in Number Theory* **9**, 83
(2023), https://doi.org/10.1007/s40993-023-00480-8).

## Formalization Notes

Source: Bernhard Heim, Markus Neuhauser, and Robert Tröger, *Zeros Transfer For Recursively defined
Polynomials*, `arXiv:2304.02694v1` (`HNT_2023_Transfer_04042023.tex`).

All items below concern minor boundary-index conditions or a subscript typographical slip in the
compiled `arXiv:2304.02694v1` source; in each case, the Lean formalization provides both a concrete
counterexample to the literal boundary/subscript reading on the paper's own canonical arithmetic
functions and the sharp amended theorem under standard Lean axioms.

### 1. Theorem 1.4, Equation (1.4): `n = 1, y = 0` Boundary Case

- **Source location**: Section 1.3, Theorem 1.4 (`\label{links}`, `\eqref{xH}`,
  `\eqref{inequality}`), `HNT_2023_Transfer_04042023.tex` lines 590–609 (compare Section 2,
  line 691, which writes `y < x < -\kappa_1` at `n = 1`).
- **Note**: With `H(0) := 0` (line 590), at `n = 1` the hypothesis `y \le x H(n - 1)`
  (`\eqref{xH}`) becomes `y \le 0`, permitting `y = 0` for any `x < -\kappa_1`. At `y = 0`, both
  `(-1)^1 P_1^{g,h}(0)` and `(-1)^1 \frac{0}{x h(1)} Q_1^g(x)` equal `0`, so the strict `> 0` in
  `\eqref{inequality}` does not hold at `(n, y) = (1, 0)`. (Note that Equation `(1.5)` for
  `y < -\kappa_n H(n - 1)` already forces `y < 0` at `n = 1` and holds unconditionally for all
  `n \ge 1`.)
- **Counterexample on genuine carriers**: `Papers.arxiv_2304_02694.not_theorem_1_4_strict_at_one_zero`
  in `Papers/arxiv_2304_02694/ZeroTransfer.lean` instantiates the D'Arcais functions `g = \sigma_1`
  and `h = \mathrm{id}` (`IsNormalizedArith`, `IsPosArith`, `IsNonnegArith`) at `n = 1, \kappa = 1,
  x = -2, y = 0`.
- **Sharp amended statements**:
  - `Papers.arxiv_2304_02694.theorem_1_4_inequality_of_two_le` (strict `> 0` for all `n \ge 2`,
    where `H(n - 1) > 0` forces `y \le x H(n - 1) < 0`);
  - `Papers.arxiv_2304_02694.theorem_1_4_inequality_of_neg` (strict `> 0` for all `n \ge 1` when
    `y < 0`);
  - `Papers.arxiv_2304_02694.theorem_1_4_inequality_nonneg` (unconditional non-strict `\ge 0` for
    all `n \ge 1`);
  - `Papers.arxiv_2304_02694.alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix` (Equation
    `(1.5)`, strict `> 0` unconditionally for all `n \ge 1`).

### 2. Sections 1.1 and 1.2: Degree `n = 2` Equality in Extremal Zero Ratios

- **Source location**: Section 1.1 (`HNT_2023_Transfer_04042023.tex` lines 383 and 437; compare
  Table 1, line 356) and Section 1.2 (lines 504–510; compare Table 3, line 545).
- **Note**: Section 1.1 remarks that Theorem 1.4 implies
  `\tilde{\alpha}_n / ((n - 1)\alpha_n) < 1` for `g = \mathrm{id}` and Theorem 1.5 implies
  `\beta_n / \tilde{\beta}_n < 1`, and Section 1.2 states `\tilde{\kappa}_n / (\kappa_n (n - 1)) < 1`
  for `g = \sigma_1`. Because `n P_2^{g,\mathrm{id}}(x) = Q_2^g(x) = x(x + g(2))` (line 688), at
  degree `n = 2` the nontrivial root of `P_2^g` coincides with the nontrivial root of `Q_2^g`
  (`-g(2)`), and `(n - 1) = 1`, so all three ratios equal `1` at `n = 2` (matching the `1.0000` /
  `1.000000` entries printed in Tables 1 and 3 for `n = 2`) and are strictly `< 1` for `n \ge 3`.
- **Counterexamples at `n = 2`**:
  - `Papers.arxiv_2304_02694.chebyshev_laguerre_two_endpoint_eq` in
    `Papers/arxiv_2304_02694/ChebyshevLaguerre.lean` (`g = \mathrm{id}`, `\alpha_2 = \beta_2 =
    \tilde{\alpha}_2 = \tilde{\beta}_2 = -2`, ratios equal `1`);
  - `Papers.arxiv_2304_02694.dArcaisKappa_two_eq` in
    `Papers/arxiv_2304_02694/ExtremalZeros.lean` and
    `Papers.arxiv_2304_02694.not_dArcaisPoly_two_strict_ratio` in
    `Papers/arxiv_2304_02694/ZeroTransfer.lean` (`g = \sigma_1`, `\kappa_2 = \tilde{\kappa}_2 = 3`,
    ratio equals `1`).
- **Sharp amended statements (`n \ge 3`)**:
  - `Papers.arxiv_2304_02694.chebyshev_laguerre_ratio_lt_one_of_three_le` and
    `Papers.arxiv_2304_02694.chebyshev_laguerre_extremal_ratio_lt_one_of_three_le` in
    `Papers/arxiv_2304_02694/ChebyshevLaguerre.lean`;
  - `Papers.arxiv_2304_02694.dArcaisKappa_div_mul_sub_one_lt_one` (strict `< 1` for all
    `n \ge 3`) and `Papers.arxiv_2304_02694.dArcaisKappa_div_mul_sub_one_le_one` (non-strict
    `\le 1` for all `n \ge 2`) in `Papers/arxiv_2304_02694/ExtremalZeros.lean`.

### 3. Section 3.1: Subscript Typo `Q_{n+2}^g` for `Q_{n-2}^g` in the 5-Term Recurrence

- **Source location**: Section 3.1 (`HNT_2023_Transfer_04042023.tex` lines 878–881).
- **Note**: For the parity-halved arithmetic function `g(n) = n` (`n` odd), `g(n) = n / 2`
  (`n` even), the displayed `5`-term linear recurrence for `n \ge 5` prints
  `Q_n^g(z) = z Q_{n-1}^g(z) + (z + 2) Q_{n+2}^g(z) + z Q_{n-3}^g(z) - Q_{n-4}^g(z)` with subscript
  `n + 2` in place of `n - 2`. At `n = 5` and `z = 1`, `Q_5^g(1) = 32` while
  `Q_4^g(1) + 3 Q_7^g(1) + Q_2^g(1) - Q_1^g(1) = 548` (and `\deg Q_5^g = 5 \ne 8 = \deg((z + 2)
  Q_7^g)`).
- **Counterexample on genuine carriers**:
  `Papers.arxiv_2304_02694.not_eval_volterraPoly_parityHalvedArith_plus_two` and
  `Papers.arxiv_2304_02694.not_forall_eval_volterraPoly_parityHalvedArith_plus_two` in
  `Papers/arxiv_2304_02694/ExamplesAndLehmer.lean`.
- **Sharp amended statements**:
  `Papers.arxiv_2304_02694.volterraPoly_parityHalvedArith_of_five_le` and
  `Papers.arxiv_2304_02694.eval_volterraPoly_parityHalvedArith_of_five_le` prove
  `Q_n^g(z) = z Q_{n-1}^g(z) + (z + 2) Q_{n-2}^g(z) + z Q_{n-3}^g(z) - Q_{n-4}^g(z)` for all
  `n \ge 5`.

## Source & Attribution

- **Title**: *Zeros Transfer For Recursively defined Polynomials*
- **Author(s)**: Bernhard Heim, Markus Neuhauser, Robert Tröger
- **Copyright**: Copyright © 2023 Bernhard Heim, Markus Neuhauser, Robert Tröger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.02694 (`arXiv:2304.02694v1`); DOI: https://doi.org/10.1007/s40993-023-00480-8; *Research in Number Theory* **9**, Article 83 (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, theorems, corollaries, examples, and asymptotic
remarks of `arXiv:2304.02694v1` are formalized inside `namespace Papers.arxiv_2304_02694` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or
external megatheorems. In Section 3.3, Lehmer's open nonvanishing conjecture on Ramanujan's
$\tau$-function is referenced via the canonical predicate `ModularForm.LehmerTauConjecture : Prop`
(`∀ n ≥ 1, ramanujanTau n ≠ 0`), and the paper's polynomial variation (Equation `(3.1)`) is proved
unconditionally equivalent to `ModularForm.LehmerTauConjecture`. Minor boundary-index refinements
and a subscript typo in Section 3.1 are documented in `## Formalization Notes`.

## Canonical Shared Carriers

The formalization states its results directly on canonical shared carriers across `Mathlib`,
`TauCeti`, and `PaperLib`:

- Divisor-power sums `ArithmeticFunction.sigma` (`Mathlib.NumberTheory.ArithmeticFunction.Misc`),
  partitions `Nat.Partition`, and colored partition generating series
  `Combinatorics.weightedPartitionCount` / `PowerSeries.weightedPartitionSeries`
  (`PaperLib.Combinatorics.Enumerative.WeightedPartitionAnalytic`);
- Formal power series `PowerSeries.logOf` and `PowerSeries.exp`
  (`TauCeti.RingTheory.PowerSeries.Log`);
- Dedekind's $\eta$-function `ModularForm.eta`, modular discriminant `ModularForm.discriminant`
  (`Mathlib.NumberTheory.ModularForms.Discriminant`), Ramanujan's $\tau$-function
  `ModularForm.ramanujanTau`, and `ModularForm.LehmerTauConjecture`
  (`PaperLib.NumberTheory.ModularForms.RamanujanTau`);
- Chebyshev polynomials of the second kind `Polynomial.Chebyshev.U`
  (`Mathlib.RingTheory.Polynomial.Chebyshev`), generalized Laguerre polynomials
  `Polynomial.genLaguerre` (`PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre`), physicists'
  Hermite polynomials `Polynomial.physicistsHermite`
  (`PaperLib.RingTheory.OrthogonalPolynomial.Hermite`), Fibonacci numbers `Nat.fib`
  (`Mathlib.Data.Nat.Fib.Basic`), generalized binomials `Ring.choose`
  (`Mathlib.RingTheory.Binomial`), and Landau's `Asymptotics.IsBigO`
  (`Mathlib.Analysis.Asymptotics.Defs`).

## Section-to-Module Mapping

| Paper Section (`arXiv:2304.02694v1`) | Lean Module | Key Results |
|:--- |:--- |:--- |
| §1 (Definition 1.1) & §1.3 ($H(n)$) | `Papers/arxiv_2304_02694/Defs.lean` | `IsNormalizedArith`, `IsNonnegArith`, `IsPosArith`, `maxPrefix`, `recPoly` ($P_n^{g,h}$), `hereditaryPoly` ($P_n^g$), `volterraPoly` ($Q_n^g$), `dArcaisPoly` ($P_n$), base-change functoriality |
| §1 (degree, integrality) & §1.2 (sign of real roots) | `Papers/arxiv_2304_02694/DegreeAndRoots.lean` | `natDegree_recPoly`, `monic_volterraPoly`, `scaledDArcaisIntPoly` ($n!\, P_n \in \mathbb{Z}[X]$), `isIntegral_int_of_eval_dArcaisPoly_eq_zero`, `neg_of_eval_recPoly_eq_zero` |
| §1 ($\eta(\omega)^r$, Euler product, partitions) & §2.1 | `Papers/arxiv_2304_02694/GeneratingSeries.lean` | `hereditarySeries_eq_subst_exp`, `exists_int_eval_dArcaisPoly`, `mul_card_partition_eq_sum_sigma_one`, `hasSum_complex_eval_dArcaisPoly_neg_natCast_mul_pow`, `hasSum_dArcaisPoly_qParam_eq_eta_pow` |
| §1.3 (Lemma 1.6) & §2.1 | `Papers/arxiv_2304_02694/TransferLemma.lean` | `fundamental_transfer`, `fundamental_transfer_field`, `vorzeichen`, `fundamental_transfer_lhs_eq_sum_sub`, `divX_fundamental_transfer_field`, low-degree ($n = 1, 2, 3$) characterizations |
| §1.2, §1.3 (Theorems 1.4 & 1.5) & §2.2 | `Papers/arxiv_2304_02694/ZeroTransfer.lean` | `theorem_1_4_inequality_of_two_le`, `theorem_1_4_inequality_of_neg`, `alternating_eval_recPoly_pos_of_lt_neg_mul_maxPrefix`, `eval_recPoly_neg_of_eval_volterraPoly_neg`, `dArcaisPoly_three_zero_transfer_bounds` |
| §1.2 ($\tilde{\kappa}_n / (\kappa_n (n - 1)) < 1$) & §3.1 (parity-halved zero-transfer bounds) | `Papers/arxiv_2304_02694/ExtremalZeros.lean` | `dArcaisVolterraKappa`, `dArcaisKappa`, `dArcaisKappa_div_mul_sub_one_lt_one`, `smallest_real_zero_volterraPoly_parityHalvedArith`, `neg_sub_one_le_of_eval_hereditaryPoly_parityHalvedArith_eq_zero`, `largestNontrivialRecPolyZero_le_volterra`, `largestNontrivialHereditaryZero_parityHalvedArith_le` |
| §1.1 (Theorem 1.2 & Corollary 1.3) & §3.2 | `Papers/arxiv_2304_02694/ChebyshevLaguerre.lean` | `hereditaryPoly_natCast_eq_genLaguerre`, `volterraPoly_natCast_eq_chebyshevU`, `mem_Icc_of_eval_genLaguerre_one_neg_eq_zero`, `mem_Icc_of_eval_genLaguerre_one_eq_zero`, `eval_one_volterraPoly_natCast` ($Q_n^{\mathrm{id}}(1) = F_{2n}$), `eval_genLaguerre_one_sub_fib` |
| §3.1 (5-term recurrence & Rothe counterexample) & §3.3 (Lehmer's conjecture) | `Papers/arxiv_2304_02694/ExamplesAndLehmer.lean` | `volterraPoly_parityHalvedArith_of_five_le`, `hereditaryPoly_rotheBinomArith`, `rotheBinomArith_three_half_odd_degree_counterexample`, `cast_ramanujanTau_succ_eq_eval_dArcaisPoly`, `forall_ramanujanTau_volterraPoly_sigma_sum_ne_zero_iff_lehmerTauConjecture`, `map_eval_volterraPoly_sigma_neg_one` |
| §3.4 (Corollary 3.1 & Remark) | `Papers/arxiv_2304_02694/HermiteBounds.lean` | `map_physicistsHermite_eq_factorial_mul_sum`, `eval_volterraPoly_hermiteTruncArith_neg_sq`, `eval_hereditaryPoly_hermiteTruncArith_neg_two_mul_sq`, `abs_le_cos_mul_sqrt_of_aeval_physicistsHermite_eq_zero`, `physicistsHermite_two_root_bound_sharp`, `cos_mul_sqrt_sub_rpow_isBigO` |
