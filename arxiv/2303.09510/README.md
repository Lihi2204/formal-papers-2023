# Formalization of `arXiv:2303.09510v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of William D. Banks, *"The Generalized Riemann Hypothesis from zeros of the zeta function"* (`arXiv:2303.09510v3`, `RHvsGRH_II-v3.tex`).

## Source & Attribution

- **Title**: *The Generalized Riemann Hypothesis from zeros of the zeta function*
- **Author(s)**: William D. Banks
- **Copyright**: Copyright © 2024 William D. Banks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.09510 (`arXiv:2303.09510v3`); DOI: https://doi.org/10.1007/s40993-023-00502-5; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit `Prop` hypotheses for equivalences and companions**: Mathlib's `RiemannHypothesis` (`Mathlib.NumberTheory.LSeries.RiemannZeta`) and `PaperLib`'s `GeneralizedRiemannHypothesis` / `DirichletCharacter.RiemannHypothesis` (`PaperLib.NumberTheory.RiemannHypothesis.Generalized`) enter strictly as explicit `Prop` hypotheses in `lem_ultraclean`, `lem_blue_of_rh`, `lem_green_of_grh`, `thm_RHvsGRH`, `thm_RHvsGRH_rescaled`, and `not_thm_RHvsGRH_literal_of_grh` (while `thm_vonMangoldt_twist`, `cor_vonMangoldt_twist`, and the counterexamples `lem_conGhoGon_literal_false*`, `eq_chi_basic_literal_false`, `cor_vonMangoldt_twist_literal_false`, `not_literalStatementII` are unconditional).
- **Headline corollaries**: The two conditional lemmas `lem_blue` (assuming `RH`) and `lem_green` (assuming Dirichlet `GRH`) are also provided in unconditionalized headline form as listed under `## Conditional Axiom Dependencies (RH / GRH)` below.

## Conditional Axiom Dependencies (RH / GRH)

- `Papers.arxiv_2303_09510.lem_blue` (unconditionalized from `Papers.arxiv_2303_09510.lem_blue_of_rh` via `RH` / `PaperLib.RiemannZeta.re_eq_half_of_eq_zero`) — Lemma 2.3 (`RHvsGRH_II-v3.tex:278`): `"Assume RH. For every"`
- `Papers.arxiv_2303_09510.lem_green` (unconditionalized from `Papers.arxiv_2303_09510.lem_green_of_grh` via `Dirichlet GRH` / `PaperLib.DirichletCharacter.re_eq_half_of_LFunction_eq_zero`) — Lemma 2.4 (`RHvsGRH_II-v3.tex:327`): `"Assume GRH. For any rational number"`

## Module Map

### Supporting Shared Infrastructure (`PaperLib/`)

- `PaperLib/NumberTheory/LFunctions/FunctionalFactor.lean`: global meromorphic normal-form functional factor `RiemannZeta.functionalFactor`, symmetries, trigonometric formulas, and uniform `O(t⁻¹)` Stirling asymptotics on bounded vertical strips.
- `PaperLib/NumberTheory/LFunctions/{GonekKernel,GonekSaddle,GonekIntegral}.lean`: uniform stationary-phase evaluation of Gonek's oscillatory integral `RiemannZeta.gonekIntegral` on `1 / 2 ≤ c ≤ 2` (homogeneous) and `1 / 100 ≤ c ≤ 2` (with `+ 1` boundary error), plus Cauchy/dominated-convergence sharpness below `c = 1 / 2`.
- `PaperLib/NumberTheory/ExplicitPrimeAbundancy/ZetaLeftLine.lean`: left-line (`Re s = -1`) nonvanishing and logarithmic-derivative bounds for `riemannZeta`, uniform `O((log T)²)` horizontal bounds across `σ ∈ [-1, 3]`, and the conditional `O(√x (log x)²)` Chebyshev `ψ(x) - x` estimate under `RiemannHypothesis`.
- `PaperLib/NumberTheory/LFunctions/DirichletSmoothedEquiv.lean`: smooth Abel summation (`DirichletCharacter.smooth_abel_summation`), unconditional `O(X)` linear growth (`DirichletCharacter.isBigO_smoothed_vonMangoldt_twist`), the Mellin-analytic equivalence `GeneralizedRiemannHypothesis.iff_smoothed`, and primitive odd quadratic modulo-`3` and positive-integral bump witnesses.

### Paper Formalization (`Papers.arxiv_2303_09510`)

- `Papers/arxiv_2303_09510/Prelims.lean`: Section 2 preliminaries (`lem_conGhoGon_homogeneous`, `lem_conGhoGon_extended`, `lem_conGhoGon_literal_false*`, `lem_ultraclean`, `lem_blue_of_rh`, `lem_blue`, `lem_green_of_grh`, `lem_green`) and the corrected character Fourier inversion identity (`dirichletCharacter_apply_eq_sum_gaussSum`, `eq_chi_basic_literal_false`).
- `Papers/arxiv_2303_09510/TwistedRightLine.lean`: rectangular contour residue identity (`rect_contour_twist_identity`) and right-vertical-line Gonek evaluation (`norm_right_edge_sub_prime_le`).
- `Papers/arxiv_2303_09510/TwistedVonMangoldt.lean`: Section 3 unconditional duality (`thm_vonMangoldt_twist`), repaired smoothed corollary (`cor_vonMangoldt_twist`, `cor_vonMangoldt_twist_isBigO`, `cor_vonMangoldt_twist_isBigO_half_add`), literal-threshold disproof (`cor_vonMangoldt_twist_literal_false`), and concrete witness (`exists_witness_thm_vonMangoldt_twist`).
- `Papers/arxiv_2303_09510/MainTheorem.lean`: Section 1 & 4 main equivalence (`thm_RHvsGRH`, `thm_RHvsGRH_rescaled`), literal printed statement (`LiteralStatementII`), unconditional disproof of the unscaled statement (`not_literalStatementII`, `not_thm_RHvsGRH_literal_of_grh`), and intended-domain joint witness (`exists_intended_domain_witness_thm_RHvsGRH`).

## Formalization Notes

Below are the three compiling disproofs under standard Lean axioms and sharp repairs (Lemma 2.1, Theorem 1.1, Corollary 3.2), together with a note on the `χ(-1)` factor in Section 4, eq. (4.4).

Source file: `RHvsGRH_II-v3.tex` (`arXiv:2303.09510v3`, William D. Banks, *The Generalized Riemann Hypothesis from zeros of the zeta function*).

---

### Lemma 2.1: Homogeneous Gonek Integral Bound Below `c = 1 / 2`

1. **Source location**: `RHvsGRH_II-v3.tex` (`arXiv:2303.09510v3`), Section 2.2, lines 213–225 (Lemma 2.1).
2. **Counterexample and failure mechanism**: The lemma states the homogeneous bound
   `|(2π i)⁻¹ ∫_{c+i}^{c+iT} r^{-s} X(1 - s) ds - 1_{r ≤ T/(2π)} e(-r)| ≪ r^{-c} (T^{c - 1/2} + T^{c + 1/2} / (|T - 2π r| + T^{1/2}))`
   uniformly on `1 / 100 ≤ c ≤ 2`. When `1 / 100 ≤ c < 1 / 2`, for any fixed `r > 0` both `T^{c - 1/2} → 0` and `T^{c + 1/2} / (|T - 2π r| + T^{1/2}) → 0` as `T → ∞`. Taking a second abscissa `c₂ ∈ (c, 1 / 2)`, Cauchy's theorem on the holomorphic integrand `r^{-s} X(1 - s)` around `[c, c₂] × [1, T]` and letting `T → ∞` would force `∫_{c}^{c₂} r^{-σ} X(1 - σ - i) dσ = 0` for all `r > 0`. Setting `r = exp k` and rescaling `u = k (σ - c)` gives `X(1 - c - i) = 0` by dominated convergence, contradicting the nonvanishing of `X(1 - c - i)`.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false` (`Papers/arxiv_2303_09510/Prelims.lean`)
   - `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_one_div_hundred` (`Papers/arxiv_2303_09510/Prelims.lean`)
   - `Papers.arxiv_2303_09510.lem_conGhoGon_literal_false_of_lt_half` (`Papers/arxiv_2303_09510/Prelims.lean`)
   - Backed by `RiemannZeta.not_exists_norm_gonekIntegral_sub_le_of_lt_half` and `RiemannZeta.not_exists_norm_gonekIntegral_sub_le_one_div_hundred` (`PaperLib/NumberTheory/LFunctions/GonekIntegral.lean`).
4. **Sharp repaired theorems**:
   - Homogeneous bound on `1 / 2 ≤ c ≤ 2` (which covers Section 3's sole use at `c = 1 + 1 / log T > 1`): `Papers.arxiv_2303_09510.lem_conGhoGon_homogeneous` (`Papers/arxiv_2303_09510/Prelims.lean`) / `RiemannZeta.exists_norm_gonekIntegral_sub_le` (`PaperLib/NumberTheory/LFunctions/GonekIntegral.lean`).
   - Extended bound with the required `+ 1` boundary error term across `1 / 100 ≤ c ≤ 2`: `Papers.arxiv_2303_09510.lem_conGhoGon_extended` (`Papers/arxiv_2303_09510/Prelims.lean`) / `RiemannZeta.exists_norm_gonekIntegral_sub_le_extended` (`PaperLib/NumberTheory/LFunctions/GonekIntegral.lean`).

---

### Theorem 1.1: Scaling Factor `ξ` in Statement `(ii)` (eq. (1.1))

1. **Source location**: `RHvsGRH_II-v3.tex` (`arXiv:2303.09510v3`), Section 1, lines 101–120 (Theorem 1.1, eq. (1.1)).
2. **Counterexample and failure mechanism**: Statement `(ii)` literally writes `B(γ / (2π X))` alongside the main term `(μ(q) / φ(q)) C_B X`, omitting the scaling factor `ξ = m / q ∈ (0, 1)` inside the test-function denominator that appears in Section 4 (eq. (4.2): `B(γ / (2π ξ X))`). Substituting `X = ξ Y` aligns the zero sum with `cor_vonMangoldt_twist` at `(ξ, Y)`, whose true main term is `(μ(q) / φ(q)) C_B Y`, whereas the literal statement yields `(μ(q) / φ(q)) C_B (ξ Y)`. Specializing to `m = 1`, `q = 3` (`ξ = 1 / 3`, `μ(3) / φ(3) = -1 / 2`), `ε = 1 / 4`, and a nonnegative `B ∈ C_c^∞(ℝ_{> 0})` with `C_B > 0`, combining `cor_vonMangoldt_twist_isBigO_half_add`, `lem_blue_of_rh` (from the `RiemannHypothesis` conjunct of `(ii)`), and `cos(-2π n / 3) = -1/2 + (3/2) 1_{3 ∣ n}` yields `(-1 / 3) C_B.re Y = O(Y^{3/4})`, contradicting `C_B.re > 0`.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2303_09510.not_literalStatementII : ¬ Papers.arxiv_2303_09510.LiteralStatementII` (`Papers/arxiv_2303_09510/MainTheorem.lean`).
   - `Papers.arxiv_2303_09510.not_thm_RHvsGRH_literal_of_grh : GeneralizedRiemannHypothesis → ¬ (GeneralizedRiemannHypothesis ↔ Papers.arxiv_2303_09510.LiteralStatementII)` (`Papers/arxiv_2303_09510/MainTheorem.lean`).
4. **Sharp repaired theorems**:
   - Primary repair matching Section 4 (`B(γ / (2π (m / q) X))`): `Papers.arxiv_2303_09510.thm_RHvsGRH` (`Papers/arxiv_2303_09510/MainTheorem.lean`).
   - Equivalent rescaled repair keeping `B(γ / (2π X))` and scaling the main term to `(μ(q) / ((m / q) φ(q))) C_B X`: `Papers.arxiv_2303_09510.thm_RHvsGRH_rescaled` (`Papers/arxiv_2303_09510/MainTheorem.lean`).

---

### Corollary 3.2: Lower Threshold Guard `X ≥ max 2 (100 ξ⁻¹)`

1. **Source location**: `RHvsGRH_II-v3.tex` (`arXiv:2303.09510v3`), Section 3, lines 544–553 (Corollary 3.2, eq. (3.12)).
2. **Counterexample and failure mechanism**: For `ξ > 100`, we have `100 ξ⁻¹ < 1`, so `X = 1` satisfies the literal threshold `X > 100 ξ⁻¹` while making the right-hand side `C X^{1/2} log² X` equal `0` (`log 1 = 0`). Choosing `ξ ∈ (100, 200)` with `4π ξ` avoiding zeta-zero ordinates and a smooth bump `B ∈ C_c^∞(ℝ_{> 0})` supported close enough to `2` with `B(2) = 1` makes the zero sum identically `0` and leaves only the `n = 2` prime term of norm `log 2 > 0`, refuting `≤ 0`.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_literal_false` (`Papers/arxiv_2303_09510/TwistedVonMangoldt.lean`).
4. **Sharp repaired theorems**:
   - `Papers.arxiv_2303_09510.cor_vonMangoldt_twist` with repaired threshold `max 2 (100 * ξ⁻¹) ≤ X`, together with `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO` and `Papers.arxiv_2303_09510.cor_vonMangoldt_twist_isBigO_half_add` (`Papers/arxiv_2303_09510/TwistedVonMangoldt.lean`).

---

### Section 4, eq. (4.4): Gauss-Sum Character Fourier Identity

- **Source location**: `RHvsGRH_II-v3.tex` (`arXiv:2303.09510v3`), Section 4, lines 631–635 (eq. (4.4)), and display lines 645, 647, 650.
- **Explanation**: The proof writes `χ(n) = (χ(-1) τ(χ) / q) ∑_{m mod q} χ̄(m) e(-n m / q)` with a spurious `χ(-1)` factor. Because `τ(χ) τ(χ̄) = χ(-1) q` (both Gauss sums using `e(· / q)`) and `∑_m χ̄(m) e(-n m / q) = χ(-n) τ(χ̄) = χ(-1) χ(n) τ(χ̄)`, the two `χ(-1)` factors cancel (`χ(-1)² = 1`). The exact identity has coefficient `τ(χ) / q` without `χ(-1)`, proved as `Papers.arxiv_2303_09510.dirichletCharacter_apply_eq_sum_gaussSum` (`Papers/arxiv_2303_09510/Prelims.lean`), alongside the refutation `Papers.arxiv_2303_09510.eq_chi_basic_literal_false`. This proof typo does not falsify any theorem statement because `χ(-1) ∈ {±1}` and the character sum in Section 4 vanishes.
