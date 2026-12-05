# Korovkin-Type Approximation Results Through Summability Methods

Formalization in Lean 4 of M. del Carmen Listán-García and María Pilar Romero de la Rosa, *Korovkin-type approximation results through summability methods in the Applied Science* (`arXiv:2307.02515v1`).

## Formalization Notes

The notes below record statement discrepancies in `main.tex` (`arXiv:2307.02515v1`) identified during formalization, together with their amended formulations and formal counterexamples.

1. **Omitted `+ ε` uniform-continuity slack in Theorem 2.3 (`main.tex`, lines 244–277)**
   - **Source statement**: In the proof of Theorem 2.3 (lines 250–277), after deriving `(L_k f)(x) - f(x) < ε((L_k 1)(x) - 1) + ε + (2M / δ^2)[...] + f(x)((L_k 1)(x) - 1)`, the standalone `+ ε` term is dropped when asserting an `ε`-independent constant `C > 0` such that `‖L_k f - f‖_∞ ≤ C(‖L_k 1 - 1‖_∞ + ‖L_k x - x‖_∞ + ‖L_k x^2 - x^2‖_∞)` (and pointwise bounds on lines 252, 262, and 267–268 omit absolute values around the right-hand side terms).
   - **Counterexample and formalization**: For the Lipschitz function `f(t) = |t - 1/2|` on `[0, 1]` and classical Bernstein operators `B_n`, `‖B_n f - f‖_∞ ≥ 3 / (32 √n)` while `‖B_n 1 - 1‖_∞ + ‖B_n t - t‖_∞ + ‖B_n t^2 - t^2‖_∞ = 1 / (4n)`, so no `ε`-independent constant `C > 0` exists (`not_exists_uniform_const_korovkin_unitInterval` in `ErrataCounterexamples.lean`). Retaining the `+ ε` slack (`norm_apply_sub_le_korovkin_Icc`, `abs_apply_sub_le_korovkin_Icc` in `KorovkinAlgebraic.lean`) and using `PreservesRelaxedInequalities` / `PreservesRelaxedOrderInequalities` (`SummabilityPreservers.lean`) makes the proof and theorem fully valid.

2. **Typographical inversion in the Bernstein polynomial formula in Remark 2.5 (`main.tex`, line 289)**
   - **Source statement**: Line 289 writes `B_n f(x) = ∑_{k=0}^n f(n/k) \binom{k}{n} x^k (1-x)^{n-k}` with `n/k` and `\binom{k}{n}` inverted.
   - **Formalization**: Formalized with the standard Bernstein nodes `k/n` and binomial coefficients `\binom{n}{k}` (`bernsteinPosLinearMap` in `KorovkinAlgebraic.lean` and `ErrataCounterexamples.lean`).

3. **Omitted `+ ε`, individual absolute values, and constant `1` in Lemma 2.6 (`main.tex`, lines 308–310)**
   - **Source statement**: Lemma 2.6 states `|L_n(f)(x) - f(x)| < C |L_n(1)(x) - x + L_n(cos(t))(x) - cos(x) + L_n(sin(t))(x) - sin(x)|` with strict `<`, `L_n(1)(x) - x` instead of `L_n(1)(x) - 1`, a single outer absolute value, and no `+ ε` slack.
   - **Counterexample and formalization**: For `L_n = id` and `f(x) = cos x`, the left-hand side is `0` while the right-hand side is `0`, giving a counterexample to strict `<` (`not_literal_lemma26_periodic` in `ErrataCounterexamples.lean`); even with `≤`, perturbations `L_n f = f + δ f(0) 1` require `+ ε` and individual absolute values. Formalized in its repaired quantitative form with `+ ε` and individual absolute values (`abs_apply_sub_le_korovkin_periodic`, `norm_apply_sub_le_korovkin_periodic` in `KorovkinPeriodic.lean`).

4. **Non-vanishing row sums and row summability in Corollary 3.6 (`main.tex`, lines 442–451)**
   - **Source statement**: Corollary 3.6 states `A`-statistical and `A`-strong Cesàro Korovkin results for an arbitrary matrix `A = (α_{ij})` with non-negative entries, without requiring row summability or non-vanishing row sums.
   - **Counterexample and formalization**: If `A = 0`, then `∑_j α_{nj} ‖x_j - L‖ = 0` for every sequence `(x_j)` and every `L`, so limits are not unique (`zeroMatrix_aStrong_nonunique` in `ErrataCounterexamples.lean`). Formalized under `IsNonnegRowSummableMatrix A` (non-negative entries, summable rows, uniformly bounded row sums, and eventually positive row-sum lower bound) in `AMatrixApps.lean`.

5. **Modulus compatibility for `f`-strong Cesàro Korovkin approximation in Corollary 3.7 (`main.tex`, lines 484–501)**
   - **Source statement**: Corollary 3.7 asserts Korovkin's statements for both `f`-statistical and `f`-strong Cesàro convergence for any unbounded modulus function `f`. While `f`-strong Cesàro convergence preserves strict norm inequalities (`fStrongCesaroSummabilityMethod_preservesInequalities` in `ModulusApps.lean`), the quantitative Korovkin bound carries an additive `+ ε` slack that does not vanish under `f(n ε) / f(n)` unless `f` is a compatible modulus function (León-Saavedra et al., *J. Inequal. Appl.* 2019, Paper No. 298).
   - **Counterexample and formalization**: For the unbounded concave modulus `f(x) = log(x + 1)` and classical Bernstein operators `B_n`, `B_n e_i → e_i` in `f`-strong Cesàro sense for `e_i ∈ {1, t, t^2}`, whereas `B_n(|t - 1/2|)` fails to `f`-strong Cesàro converge to `|t - 1/2|` (`logModulus_bernstein_test_and_not_absHalf` in `ErrataCounterexamples.lean`). Corollary 3.7 is formalized for `f`-statistical convergence under any unbounded modulus `f` (`korovkin_algebraic_fStat`, `korovkin_periodic_fStat`) and for `f`-strong Cesàro convergence under any compatible modulus `f` (`korovkin_algebraic_fStrongCesaro`, `korovkin_periodic_fStrongCesaro`) in `ModulusApps.lean`.

6. **Row-summability guard in Theorem 3.10 and Corollary 3.11 (`main.tex`, lines 548–584)**
   - **Source statement**: Theorem 3.10 and Corollary 3.11 consider an infinite non-negative regular matrix `A = (α_{ij})` on a Banach lattice without explicitly stating convergence of the infinite series `∑_j α_{nj} w_j` for unbounded sequences `(w_j)` in infinite-dimensional Banach lattices.
   - **Formalization**: Formalized in `RegularMatrixApps.lean` with explicit row-wise summability of `j ↦ A n j • w_j` (`regularMatrixSummabilityMethod_preservesOrderInequalities_of_summable`), as well as unconditional corollaries when `A` has finitely supported rows (`korovkin_algebraic_regularMatrix_of_finSupport`, `korovkin_periodic_regularMatrix_of_finSupport`) or when `(L_n 1)` is norm-bounded (`korovkin_algebraic_regularMatrix_of_bounded`, `korovkin_periodic_regularMatrix_of_bounded`).

## Source & Attribution

- **Title**: *Korovkin-type approximation results through summability methods in the Applied Science*
- **Author(s)**: M. del Carmen Listán-García, María Pilar Romero de la Rosa
- **Copyright**: Copyright © 2023 M. del Carmen Listán-García, María Pilar Romero de la Rosa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.02515 (`arXiv:2307.02515v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, quantitative estimates, theorems, corollaries, examples, and counterexamples from Sections 1–3 of `arXiv:2307.02515v1` are formalized and verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **General Summability & Inequality Preservers (Section 2)**: linear summability methods `SummabilityMethod X` on real normed spaces, shift-invariance, regularity, and both strict and `ε`-relaxed norm and order inequality-preservation (`PreservesInequalities`, `PreservesRelaxedInequalities`, `PreservesOrderInequalities`, `PreservesRelaxedOrderInequalities`, `PreservesRelaxedLinearOrderInequalities`).
- **Algebraic & Trigonometric Korovkin Theorems (Section 2)**: quantitative `ε`-relaxed bounds and three-function Korovkin approximation equivalences on `C([0, 1], ℝ)` and `C([a, b], ℝ)` for `{1, t, t^2}` (Theorem 2.3), extensions to operators taking values in bounded functions `Set.Icc a b →ᵇ ℝ` and `ℓ^∞([a, b], ℝ)` (Remark 2.4), the Bernstein polynomial quadratic-truncation counterexample on `t^3` showing necessity of inequality preservation (Remark 2.5), and the quantitative bounds and second Korovkin theorem on `C(AddCircle (2 * Real.pi), ℝ)` for `{1, sin, cos}` (Lemma 2.6, Theorem 2.7).
- **Summability Method Applications (Section 3)**: Korovkin's Statements I and II for convergence through proper ideals `I : Order.Ideal (Set ℕ)` (Theorem 3.1, Corollary 3.2), the perturbed Bernstein operator family `(1 + 1_A(n)) B_n` failing uniform convergence while `I`-converging (Example 3.3), natural summability methods agreeing with an admissible ideal on bounded sequences (Remark 3.4), statistical convergence and strong `w^p`-Cesàro convergence (`0 < p < ∞`) including Connor's (1988) equivalence on bounded sequences (Corollary 3.5), `A`-statistical and `A`-strong Cesàro convergence for non-negative row-summable matrices (Corollary 3.6), `f`-statistical convergence for unbounded modulus functions and `f`-strong Cesàro convergence for compatible modulus functions (Corollary 3.7), Lorentz almost convergence on solid normed vector lattices (Theorem 3.8, Corollary 3.9), and regular non-negative infinite matrix summability under the Silverman–Toeplitz conditions (Theorem 3.10, Corollary 3.11).
- **Amended Formulations & Counterexamples**: minor statement discrepancies in `arXiv:2307.02515v1` (such as the omitted `+ ε` uniform-continuity slack in Theorem 2.3 and Lemma 2.6, non-vanishing row sums in Corollary 3.6, and modulus compatibility for `f`-strong Cesàro Korovkin approximation in Corollary 3.7) are documented with formal counterexamples in `## Formalization Notes` and `ErrataCounterexamples.lean`. Section 4 of the preprint consists solely of concluding remarks and open research questions.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2307_02515.lean`](Papers/arxiv_2307_02515/) | Root export umbrella importing all paper modules |
| [`SummabilityPreservers.lean`](Papers/arxiv_2307_02515/SummabilityPreservers.lean) | `SummabilityMethod`, shift-invariance, regularity, norm/order inequality preservers, uniform norm and `I`-convergence |
| [`KorovkinAlgebraic.lean`](Papers/arxiv_2307_02515/KorovkinAlgebraic.lean) | Theorem 2.3 on `C([0, 1], ℝ)` and `C([a, b], ℝ)`, Remark 2.4 (`→ᵇ ℝ`), and Remark 2.5 (Bernstein truncation counterexample) |
| [`KorovkinPeriodic.lean`](Papers/arxiv_2307_02515/KorovkinPeriodic.lean) | Lemma 2.6 and Theorem 2.7 (Second Korovkin theorem on `C(AddCircle (2 * Real.pi), ℝ)`) |
| [`IdealAndStatisticalApps.lean`](Papers/arxiv_2307_02515/IdealAndStatisticalApps.lean) | Korovkin Statements I & II, `ℓ^∞([a, b])` extension, Theorem 3.1, Corollary 3.2, Example 3.3, Remark 3.4, Corollary 3.5 (`w^p`-Cesàro & statistical) |
| [`AMatrixApps.lean`](Papers/arxiv_2307_02515/AMatrixApps.lean) | Corollary 3.6 (`A`-strong Cesàro and `A`-statistical convergence, Connor's equivalence) |
| [`ModulusApps.lean`](Papers/arxiv_2307_02515/ModulusApps.lean) | Corollary 3.7 (`f`-statistical and `f`-strong Cesàro convergence via modulus functions) |
| [`AlmostConvergenceApps.lean`](Papers/arxiv_2307_02515/AlmostConvergenceApps.lean) | Theorem 3.8 and Corollary 3.9 (Lorentz almost convergence and order-inequality preservation) |
| [`RegularMatrixApps.lean`](Papers/arxiv_2307_02515/RegularMatrixApps.lean) | Theorem 3.10 and Corollary 3.11 (Silverman–Toeplitz regular non-negative infinite matrices) |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2307_02515/ErrataCounterexamples.lean) | Formal counterexamples verifying the amended hypotheses documented in `## Formalization Notes` |
