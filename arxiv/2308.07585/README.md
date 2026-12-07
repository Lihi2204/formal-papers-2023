# Generalized Fourier Quasicrystals and Almost Periodic Sets (`arXiv:2308.07585v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sergii Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`), constructed on top of `Mathlib`, `TauCeti`, `PaperLib.Analysis.AlmostPeriodic.Basic`, and `PaperLib.Analysis.AlmostPeriodic.BochnerCriterion`.

## Formalization Notes

This section records mathematical statement discrepancies identified between `main.tex` (S. Yu. Favorov, *"Generalized Fourier quasicrystals and almost periodic sets"*, `arXiv:2308.07585v1`) and the exact Lean 4 theorems verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Omitted `γ = 0` Spectral Atom in Proposition 4 and Theorem 2 Intermediate Equations

* **Source locations**:
  * Proposition 4 (`main.tex:367-377`), Equations (10) (`main.tex:370`), (11) (`main.tex:374`), and (13) (`main.tex:390`).
  * Proof of Theorem 2, Equations (21) (`main.tex:473`) and (22) (`main.tex:481`).
* **Summary of discrepancy (adjusted formulation proved; all downstream theorems hold verbatim)**:
  In Proposition 4, the half-line exponential kernel is defined as `a_z(t) = -2π i e^{2π i t z}` for `t > 0` and `a_z(t) = 0` for `t ≤ 0` when `z ∈ ℂ₊` (`main.tex:360`). When pairing `μ̂ = ∑_{γ ∈ Γ} b_γ δ_γ` against the mollification `a_z * φ_ε` (`main.tex:383-390`) for a symmetric unit-mass smooth mollifier `φ_ε` (`∫ φ_ε = 1`), the jump discontinuity at `t = 0` yields the limit
  `(a_z * φ_ε)(0) → -π i` (for `z ∈ ℂ₊`) and `+π i` (for `z ∈ ℂ₋`) as `ε → 0⁺`, rather than `a_z(0) = 0`.
  Consequently, the `γ = 0` atom contributes `-π i b₀` on `ℂ₊` and `+π i b₀` on `ℂ₋`, and integrating horizontally from `0` to `x` adds `-π i b₀ x` (on `y > 0`) or `+π i b₀ x` (on `y < 0`) to Equations (21) and (22). In fact, because `μ = ∑ δ_{a_n}` is a positive integer-mass measure of strictly positive density (`multisetDensity a > 0`), `0 < (b₀).re` (`b₀ ≠ 0`) holds for *every* measure satisfying the hypotheses of Section 3 (`b_zero_pos_re`, `b_zero_ne_zero`).
* **Genuine-carrier counterexample & formal refutations (`Papers/arxiv_2308_07585/Errata.lean`)**:
  The half-integer lattice `a_n = n + 1 / 2` (`Papers.arxiv_2308_07585.halfIntSeq`) with frequency set `Γ = ℤ` (`halfIntFreq`) and coefficients `b_m = (-1)^m` (`halfIntCoeff`) satisfies every standing and local hypothesis of Section 3 (`halfIntSeq_isAlmostPeriodicMultiset`, `halfIntSeq_monotone`, `halfIntSeq_ne_zero`, `halfIntSeq_isPurePointTemperedFourier`), with `halfIntCoeff 0 = 1 ≠ 0` (`halfIntCoeff_zero`), matching the closed form `f(z) = cos(π z)` and `f'(z)/f(z) = -π tan(π z) = -π i - 2π i ∑_{m ≥ 1} (-1)^m e^{2π i m z}` on `ℂ₊`.
  Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), `Errata.lean` provides a formal counterexample to the literal missing-`b₀` forms of all four equations:
  * `Papers.arxiv_2308_07585.prop4_logDeriv_upper_uncorrected_false` (counterexample to Equation (10) at `z = i`),
  * `Papers.arxiv_2308_07585.prop4_logDeriv_lower_uncorrected_false` (counterexample to Equation (11) at `z = -i`),
  * `Papers.arxiv_2308_07585.theorem2_pr_uncorrected_false` (counterexample to Equation (21) at `y = 1, x = 1`),
  * `Papers.arxiv_2308_07585.theorem2_c_uncorrected_false` (counterexample to uniform strip boundedness in Equation (22) since `smallFreqExponent` vanishes for `Γ = ℤ` while `horizLogIntegral` grows as `-π i x`).
* **Adjusted formulations and invariance of downstream results**:
  * In `Prop4.lean`, the amended formulas `prop4_logDeriv_upper` (`-π i b₀ - 2π i ∑_{γ ∈ Γ ∩ (0, ∞)} b_γ e^{2π i γ z}`) and `prop4_logDeriv_lower` (`π i b₀ + 2π i ∑_{γ ∈ Γ ∩ (-∞, 0)} b_γ e^{2π i γ z}`) are proved unconditionally, together with `b_zero_pos_re` and `b_zero_ne_zero` showing `b₀ > 0` always holds under Section 3's assumptions.
  * In `SmallFreq.lean`, `horizLogIntegral_upper_formula`, `horizLogIntegral_lower_formula`, and `smallFreqExponent_add_horizLogIntegral_upper_bound` prove the repaired Equations (21) and (22) bounds including `±π i b₀ x`.
  * Because `μ_A` is real-valued, Hermitian symmetry (`IsPurePointTemperedFourier.conj_neg`) gives `b₀ ∈ ℝ` (`b_zero_ofReal`). Hence `-π i b₀` is constant (so `prop4_logDeriv_isBohrAlmostPeriodic` holds verbatim), and `e^{-π i b₀ x}` has unit modulus and is Bohr almost periodic on `ℝ`, so **Theorem 2, Theorem 3, and Corollary 2 hold verbatim without modification** (`theorem2_canonicalEntireAP`, `theorem3_canonicalProduct_isEntireAP`, `theorem3_entireAP_exp_type_iff`, `corollary2_canonicalProduct_isEntireAP`, `corollary2_entireAP_exp_type_of_summable`).

### 2. Explicit Enumeration-Order and Interval-Length Hypotheses

* **Nondecreasing enumeration (`Monotone a`, `main.tex:232-238, 302, 345-346`)**:
  In Section 2, Theorem 1 shows that every almost periodic multiset `a : ℤ → ℝ` can be re-indexed in nondecreasing order (`IsAlmostPeriodicMultiset.exists_perm_monotone` in `Density.lean`), and Corollary 1's proof (`main.tex:302`) and the symmetric canonical product Equation (9) (`main.tex:345-346`) fix such a nondecreasing enumeration `a_n ≤ a_{n+1}` so that the paired terms `1/(z - a_n) + 1/(z - a_{-n})` cancel at infinity.
  * All enumeration-independent results are proved **without** `Monotone a`: `favorov2019_lemma1` (`MeasureAP.lean`), `corollary1_principal_value` (`Structure.lean`), `b_zero_pos_re` and `b_zero_ne_zero` (`Prop4.lean`), and `theorem3_entireAP_exp_type_iff` and `corollary2_entireAP_exp_type_of_summable` (`Criterion.lean`).
  * Statements that explicitly depend on the ordered pairing `(a_n, a_{-n})` (`corollary1_symm_summable_norm`, `corollary1_symm_summable`, `canonicalProduct` in `CanonicalProduct.lean`, `prop4_logDeriv_*` in `Prop4.lean`, `horizLogIntegral_*` in `SmallFreq.lean`, `theorem2_canonicalEntireAP` in `EntireAP.lean`, and `theorem3_canonicalProduct_isEntireAP` / `corollary2_canonicalProduct_isEntireAP` in `Criterion.lean`) retain `(hmono : Monotone a)` explicitly. This condition is genuinely necessary for the paired-term series: permuting `halfIntSeq n = n + 1/2` by a bijection on `ℤ` that pairs two positive terms at `±(2k + 1)` preserves `IsAlmostPeriodicMultiset` and `IsPurePointTemperedFourier` while causing `∑_{n ≥ 1} (1/(z - a_n) + 1/(z - a_{-n}))` to diverge.
* **Interval and subdivision guards in Propositions 1–2 (`Density.lean`, `main.tex:166, 173-177`)**:
  * `IsAlmostPeriodicMultiset.exists_interval_bound` (Proposition 1, `main.tex:166`) requires `0 ≤ h` since `[x, x + h)` is empty for `h < 0` whereas `k₁ ≥ 1` gives negative `k₁(h + 1)` when `h < -1`.
  * `IsAlmostPeriodicMultiset.exists_shift_diff_bound` and the first inequality of `IsAlmostPeriodicMultiset.exists_subdivision_bound` (Proposition 2, `main.tex:173-174`) hold for all `h : ℝ`.
  * The subdivision inequality Equation (4) (`exists_subdivision_bound`, `main.tex:174-177, 188`) requires `0 < h` and `1 ≤ M`, matching the source's `h > 0, M ∈ ℕ` (`1/M`, `m = 1, ..., M`).

### 3. Minor Notational Notes in Source Prose

For reference when comparing with `main.tex` (not requiring changes to theorem statements):
* `main.tex:114` writes `{αn + φ(n)}_{n ∈ ℕ}` in the introductory overview; Theorem 1 (`main.tex:232-238`) uses `n ∈ ℤ` throughout.
* `main.tex:509` (Equation (24)) prints `∑_{ε ≤ γ < T₀}` in place of `∑_{ε ≤ γ < 1}`, and `main.tex:517` omits the factor `γ` in the exponent `2π i γ x - 2π γ y`.

## Source & Attribution

- **Title**: *Generalized Fourier quasicrystals and almost periodic sets*
- **Author(s)**: Sergii Favorov
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2308.07585 (`arXiv:2308.07585v1`); arXiv math.FA (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate analytic and combinatorial lemmas, and main results of `main.tex` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section 2**: Definitions 1–2, Propositions 1–3, Theorem 1, and Corollary 1 are proved verbatim.
* **Section 3**: Favorov (2019) Lemma 1, Levitan's strip almost periodicity and Bohr exponential representation theorems (Levitan 1953, Theorems 1.2.3 & 2.7.1), Levin's zero-avoidance lower bound (Levin 1980, Chapter VI, Lemma 1), Hadamard order-1 quotient factorization, Theorem 2, Theorem 3, and Corollary 2 are proved unconditionally.
* **Repaired `γ = 0` spectral atom ([Formalization Notes](#formalization-notes))**: In Proposition 4 (Equations (10)–(11)) and two proof equations in Theorem 2 (Equations (21) and (22)), the source omits the `γ = 0` atom term (`∓π i b₀` and `∓π i b₀ x`). In fact, `b_zero_pos_re` and `b_zero_ne_zero` prove `0 < (b₀).re` (`b₀ ≠ 0`) for every positive integer-mass measure satisfying Section 3's hypotheses, and in `Errata.lean`, the half-integer lattice `halfIntSeq n = n + 1/2` (`b₀ = 1`) provides a formal counterexample to the literal missing-`b₀` forms (`prop4_logDeriv_upper_uncorrected_false`, `prop4_logDeriv_lower_uncorrected_false`, `theorem2_pr_uncorrected_false`, `theorem2_c_uncorrected_false`). In `Prop4.lean` and `SmallFreq.lean`, the sharp amended formulas (`prop4_logDeriv_upper`, `prop4_logDeriv_lower`, `horizLogIntegral_upper_formula`, `horizLogIntegral_lower_formula`, `smallFreqExponent_add_horizLogIntegral_upper_bound`) are proved unconditionally; since `b₀ ∈ ℝ` (`b_zero_ofReal`), the horizontal almost periodicity of `f'/f` and all downstream statements (Theorem 2, Theorem 3, Corollary 2) hold verbatim.

## Module & Declaration Map

| Module | Source Correspondence | Key Public Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2308_07585/Defs.lean) | Definitions 1–2, Equations (1)–(3), (9), (19)–(20) | `IsStripAlmostPeriodic`, `IsEntireAlmostPeriodic`, `IsAlmostPeriodicMultiset`, `IsIntBohrAlmostPeriodic`, `canonicalProduct`, `smallFreqExponent`, `canonicalEntireAP`, `multisetMeasure`, `spectralTotalVariation`, `IsPurePointTemperedFourier` |
| [`Density.lean`](Papers/arxiv_2308_07585/Density.lean) | Propositions 1–3, Equations (4), (5) | `IsAlmostPeriodicMultiset.exists_unit_bound`, `exists_interval_bound`, `exists_shift_diff_bound`, `exists_subdivision_bound`, `exists_perm_monotone`, `multisetDensity`, `multisetDensity_pos`, `multisetDensity_spec` |
| [`Structure.lean`](Papers/arxiv_2308_07585/Structure.lean) | Theorem 1 (Equation (6)), Corollary 1 | `theorem1_representation`, `theorem1_exists_perturbation`, `theorem1_bounded_perturbation`, `corollary1_principal_value`, `corollary1_symm_summable_norm`, `corollary1_symm_summable` |
| [`CanonicalProduct.lean`](Papers/arxiv_2308_07585/CanonicalProduct.lean) | Equation (9), log-derivative of `f` | `differentiable_canonicalProduct`, `canonicalProduct_eq_zero_iff`, `canonicalProduct_analyticOrderAt`, `canonicalProduct_exponential_type`, `canonicalProduct_logDeriv` |
| [`StripAP.lean`](Papers/arxiv_2308_07585/StripAP.lean) | Strip Phragmén–Lindelöf, Levitan (1953) Theorems 1.2.3 & 2.7.1 | `bounded_on_strip_of_exp_growth`, `isStripAlmostPeriodic_of_bounded_and_line`, `IsEntireAlmostPeriodic.mul`, `bohr_exp_representation` |
| [`FavorovLemmas.lean`](Papers/arxiv_2308_07585/FavorovLemmas.lean) | Levin (1980) Ch. VI Lemma 1, Hadamard quotient | `levin_zero_avoidance_lower_bound`, `hadamard_order_one_quotient` |
| [`MeasureAP.lean`](Papers/arxiv_2308_07585/MeasureAP.lean) | Favorov (2019) Lemma 1 | `IsPurePointTemperedFourier.tsum_schwartz_eq_fourier`, `IsPurePointTemperedFourier.isBohrAlmostPeriodic_conv`, `IsPurePointTemperedFourier.exists_unit_bound`, `favorov2019_lemma1` |
| [`SpectralSeries.lean`](Papers/arxiv_2308_07585/SpectralSeries.lean) | Proposition 4 (Equation (15)), Hermitian symmetry | `IsPurePointTemperedFourier.summable_norm_Ioo`, `IsPurePointTemperedFourier.exists_poly_Ioo_bound`, `IsPurePointTemperedFourier.conj_neg`, `b_zero_ofReal`, `summable_norm_b_Ioo_zero_one`, `prop4_summable_upper`, `prop4_summable_lower` |
| [`FourierLogDeriv.lean`](Papers/arxiv_2308_07585/FourierLogDeriv.lean) | Proposition 4 (Equation (13)) mollifier kernel | `mollifier`, `mollifierSchwartz`, `mollifiedHalfExp`, `fourier_mollifiedHalfExp`, `norm_mollifiedHalfExp_le` |
| [`Prop4.lean`](Papers/arxiv_2308_07585/Prop4.lean) | Proposition 4 (Equations (10), (11)) | `prop4_logDeriv_upper`, `b_zero_pos_re`, `b_zero_ne_zero`, `prop4_logDeriv_lower`, `prop4_logDeriv_isBohrAlmostPeriodic` |
| [`SmallFreq.lean`](Papers/arxiv_2308_07585/SmallFreq.lean) | Theorem 2 (Equations (21), (22), (23), (24)) | `differentiable_smallFreqExponent`, `smallFreqExponent_sub_real_bound`, `smallFreqExponent_real_sublinear`, `isBohrAlmostPeriodic_complex_of_bounded_deriv`, `horizLogIntegral_upper_formula`, `smallFreqExponent_add_horizLogIntegral_upper_bound` |
| [`EntireAP.lean`](Papers/arxiv_2308_07585/EntireAP.lean) | Theorem 2 (Equations (19), (20)) | `theorem2_canonicalEntireAP` |
| [`Criterion.lean`](Papers/arxiv_2308_07585/Criterion.lean) | Theorem 3, Corollary 2 | `theorem3_canonicalProduct_isEntireAP`, `theorem3_entireAP_exp_type_iff`, `corollary2_canonicalProduct_isEntireAP`, `corollary2_entireAP_exp_type_of_summable` |
| [`Errata.lean`](Papers/arxiv_2308_07585/Errata.lean) | Counterexample for omitted `b₀` in Equations (10), (11), (21), (22) | `halfIntSeq`, `halfIntSeq_isAlmostPeriodicMultiset`, `halfIntSeq_isPurePointTemperedFourier`, `prop4_logDeriv_upper_uncorrected_false`, `prop4_logDeriv_lower_uncorrected_false`, `theorem2_pr_uncorrected_false`, `theorem2_c_uncorrected_false` |
