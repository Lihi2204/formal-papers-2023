# Necessary Conditions on the Support of RP-Measures (`arXiv:2304.03072v1`)

Complete, `sorry`-free Lean 4 formalization of Linus Bergqvist, *Necessary conditions on the
support of RP-measures* (`arXiv:2304.03072v1`).

## Formalization Notes

Linus Bergqvist, *Necessary conditions on the support of RP-measures* (`arXiv:2304.03072v1`).

Each entry below records the exact compiled source location in `main.tex`,
a concrete mathematical counterexample, a compiling standard-Lean-axioms disproof satisfying all
remaining original hypotheses, and the corresponding sharp amended theorems.

---

## Source & Attribution

- **Title**: *Necessary conditions on the support of RP-measures*
- **Author(s)**: Linus Bergqvist
- **Copyright**: Copyright © 2023 Linus Bergqvist (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.03072 (`arXiv:2304.03072v1`); published in *Journal of Mathematical Analysis and Applications* (2024), DOI: https://doi.org/10.1016/j.jmaa.2024.128633
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Canonical Carriers

### Shared Foundations — `PaperLib.Analysis.PolydiscBoundary`
- `BoundaryAlgebra.lean`: isometric Shilov boundary realization
  `Complex.polydiscToBoundary: Complex.DomainAlg (Metric.ball (0: Fin n → ℂ) 1) →ₐ[ℂ]
  C(Fin n → Circle, ℂ)`, norm-closed boundary algebra `Complex.polydiscBoundaryAlg n`
  ($A(\mathbb{T}^n)$), coordinate-vanishing ideal `Complex.polydiscZeroAxesSubmodule n`
  ($A_{\vec{0}}(\mathbb{T}^n)$), Gaussian boundary peaking `Complex.polydiscGaussianPeak`, and
  Rudin's Theorem 6.1.2 (`Complex.isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet`).
- `LinearMeasureZero.lean`: `Metric.HasLinearMeasureZero` (guarded via extended diameter
  `Metric.ediam`), equivalence with $\mathcal{H}^1(E) = 0$
  (`Metric.hasLinearMeasureZero_iff_hausdorffMeasure_one_eq_zero`), lower dimension bound
  `Metric.one_le_dimH_of_not_hasLinearMeasureZero`, exponential covering homomorphism
  `Complex.polytorusExpCover`, and Rudin's p. 149 peaking/interpolation theorem
  (`Complex.isInterpolationSet_polydiscBoundaryAlg_of_hasLinearMeasureZero`).
- `DecreasingGraph.lean`: Rudin's Theorem 6.3.5
  (`Complex.isInterpolationSet_polydiscBoundaryAlg_of_strictAnti_graph`) for arbitrary
  non-continuous `StrictAnti ψ` on $\mathbb{T}^2$, plus positive-slope non-interpolation on the
  diagonal circle `Complex.polytorusDiagTwo`.
- `RPMeasure.lean`: multivariate Poisson kernel `Complex.polydiscPoissonKernel` and Poisson
  integral `MeasureTheory.polydiscPoissonIntegral`, signed and positive RP-measures
  (`MeasureTheory.IsRPMeasure`, `MeasureTheory.IsPosRPMeasure`), Rudin's Theorem 2.4.1
  (`MeasureTheory.isRPMeasure_iff_forall_isMixedMultiIndex`), and last-coordinate conjugation
  `Complex.polytorusLastConj` correspondence with $A_{\vec{0}}(\mathbb{T}^n)^\perp$.

### Paper Formalization — `Papers/arxiv_2304_03072/` (`namespace Papers.arxiv_2304_03072`)
- `ConjugationTransfer.lean`: Section 1 Theorem 1; Section 2 Lemma 1, pushforward correspondence and Remark, Lemma 2, and the compiling $n = 1$ Lemma 2 counterexample
  (`Papers.arxiv_2304_03072.exists_counterexample_transform_support_dim_one`).
- `HalfPlaneSupport.lean`: rotated half-planes `Papers.arxiv_2304_03072.rotatedHalfPlane`
  ($H_\varepsilon^\theta$), Lemma 3, Lemma 4, Theorem 2, Example 1
  (`Papers.arxiv_2304_03072.bidiscLinearArcSet` and $m = 1$ strip), and compiling $n = 1$ and
  $\mu = 0$ counterexamples.
- `CurveHausdorffSupport.lean`: Section 2 Lemma 5, Theorem 3, explicit non-zero anti-diagonal positive RP-measure
  `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` ($\dim_{\mathrm{H}} = 1$), Lemma 6, Theorem 4 (linear measure zero and
  $\dim_{\mathrm{H}}(\mathrm{supp}\,\mu) \ge 1$ for $n \ge 2$), and the compiling $n = 1$
  counterexample.
- `UniformDensity.lean`: Section 3 Lemma 7, constructive
  Helson–Lowdenslager sharpness remark, Lemma 8, Theorem 5, Theorem 6 (uniform density of
  $A_{\vec{0}}(\mathbb{T}^2)|_{T_2(S)}$ in $C(T_2(S), \mathbb{C})$), and intended-domain
  non-vacuity witnesses on the infinite 1-dimensional diagonal curve `Complex.polytorusDiagTwo`
  and its anti-diagonal image `Complex.polytorusLastConj 2 '' Complex.polytorusDiagTwo`.

## Intended-Domain Non-Vacuity

- **Joint non-vacuity on genuine 1D bidisc boundary curves**:
  * `Complex.polytorusDiagTwo` ($\{(\zeta, \zeta) : \zeta \in \mathbb{T}\} \subseteq \mathbb{T}^2$)
    is a compact, infinite, 1-dimensional torus curve that is not an interpolation set for
    $A(\mathbb{T}^2)$ yet supports no non-zero positive RP-measure, jointly satisfying all
    hypotheses of Theorem 6
    (`Papers.arxiv_2304_03072.dense_restrict_polytorusLastConj_polytorusDiagTwo`). Its
    conjugate image `Complex.polytorusLastConj 2 '' Complex.polytorusDiagTwo` is compact, infinite,
    and supports no non-zero positive annihilator of $A_{\vec{0}}(\mathbb{T}^2)$
    (`Papers.arxiv_2304_03072.isCompact_and_infinite_and_no_posAnnihilatingMeasure_polytorusAntiDiag`),
    jointly witnessing all hypotheses of Lemma 7, Lemma 8, and Theorem 5.
  * `Papers.arxiv_2304_03072.polytorusAntiDiagMeasure` is an explicit non-zero finite positive
    RP-measure supported on the anti-diagonal curve $\{(\zeta, \overline{\zeta}): \zeta \in
    \mathbb{T}\}$ of Hausdorff dimension exactly $1$
    (`Papers.arxiv_2304_03072.dimH_support_polytorusAntiDiagMeasure_eq_one`), jointly witnessing
    sharpness of Theorem 3 and Theorem 4.
- **Formalization notes**: Documented with compiling Lean 4 counterexamples in `## Formalization Notes` ($n \ge 2$ in
  Lemma 2, Theorem 2, and Theorem 4; $\mu \ne 0$ in Theorem 2, Example 1 part 2, and Theorem 6).

## 1. Implicit Multivariable Hypothesis $n \ge 2$ in Conjugation Transfer, Half-Plane Obstruction, and Linear-Measure-Zero Nullity

1. **Source location**:
   - `main.tex` (`arXiv:2304.03072v1`), lines 236–247 (derivation of
     $T_*(\mu) \in A_{\vec{0}}^\perp$), lines 256–264 (Lemma 2),
     lines 324–330 (Theorem 2), and lines 390–395 (unlabeled Theorem 4).
2. **Mathematical counterexample at $n = 1$**:
   - As discussed in Section 1 of the paper (`main.tex` lines 140–152), RP-measures are nontrivial
     only for $n > 1$: when $n = 1$, every signed Borel measure on $\mathbb{T}^1$ is an RP-measure
     because $\mathbb{Z}^1$ has no mixed-sign multi-indices (`MeasureTheory.isRPMeasure_one`).
   - On `main.tex` line 242, the paper writes for $T(z_1, \dots, z_n) = (z_1, \dots, z_{n-1},
     \overline{z_n})$:
     $$\int_{\mathbb{T}^n} z_1^{k_1} \cdots z_n^{k_n}\, dT_*(\mu)(z)
       = \int_{\mathbb{T}^n} z_1^{k_1} \cdots z_{n-1}^{k_{n-1}} \overline{z_n}^{k_n}\, d\mu(z)
       = 0 \qquad (k_j \ge 1).$$
     This vanishing uses that $(k_1, \dots, k_{n-1}, -k_n)$ is a mixed multi-index, which requires
     at least one untouched coordinate $k_1 \ge 1$ alongside the negated last coordinate $-k_n \le
     -1$, i.e. $n \ge 2$. When $n = 1$, the single exponent $(-k_1) \le -1$ is unmixed and need not
     vanish for $\mu \in RP(\mathbb{T}^1)$.
   - Explicitly, let $n = 1$, $S = K = \{1\} \subseteq \mathbb{T}^1$, and $\nu = \delta_1$ (unit
     Dirac mass at $1 \in \mathbb{T}^1$). Then:
     * $\nu = \delta_1$ is a non-zero positive RP-measure on $\mathbb{T}^1$ (its Poisson integral is
       $\mathrm{Re}\bigl(\frac{1 + z_1}{1 - z_1}\bigr)$);
     * $\{1\}$ is a compact singleton of linear measure zero ($\mathcal{H}^1(\{1\}) = 0$,
       $\dim_{\mathrm{H}}(\{1\}) = 0 < 1$), supports no non-zero signed or positive measure in
       $A_{\vec{0}}(\mathbb{T}^1)^\perp$, and satisfies $|\mu|(\{1\}) = 0$ for every $\mu \in
       A_{\vec{0}}(\mathbb{T}^1)^\perp$;
     * yet $T_1^{-1}(\{1\}) = \{1\}$ contains $\mathrm{supp}(\delta_1) = \{1\}$, $\delta_1(\{1\}) =
       1 \ne 0$, and for $f(z_1) = z_1 \in A_{\vec{0}}(\mathbb{T}^1)$, $\varepsilon = \frac{1}{2} >
       0$, and $\theta = 0 \in [0, 2\pi)$, $\mathrm{supp}(\delta_1) = \{1\} \subseteq
       T_1^{-1}(f^{-1}(H_{1/2}^0))$.
3. **Compiling Lean disproofs**:
   - `MeasureTheory.not_isPosAnnihilatingMeasure_map_polytorusLastConj_dirac_one` in
     `PaperLib/Analysis/PolydiscBoundary/RPMeasure.lean` (refuting $T_1(\delta_1) \in
     A_{\vec{0}}(\mathbb{T}^1)^\perp$).
   - `Papers.arxiv_2304_03072.exists_counterexample_transform_support_dim_one` in
     `Papers/arxiv_2304_03072/ConjugationTransfer.lean` (refuting Lemma 2 at $n = 1$).
   - `Papers.arxiv_2304_03072.exists_counterexample_support_of_rp_dim_one` in
     `Papers/arxiv_2304_03072/HalfPlaneSupport.lean` (refuting Theorem 2 at $n = 1$).
   - `Papers.arxiv_2304_03072.exists_counterexample_linearMeasureZero_rp_dim_one` in
     `Papers/arxiv_2304_03072/CurveHausdorffSupport.lean` (refuting Theorem 4 at $n = 1$).
4. **Sharp amended theorems** (all in `namespace Papers.arxiv_2304_03072`):
   - Adding `(hn : 2 ≤ n)` yields the sharp unconditional theorems for all $n \ge 2$:
     * Lemma 2 (`ConjugationTransfer.lean`):
       `no_isRPMeasure_support_subset_preimage_of_no_isSignedAnnihilatingMeasure`,
       `no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure`,
       `apply_preimage_eq_zero_of_isRPMeasure`,
       `variation_preimage_eq_zero_of_isRPMeasure`, and
       `measure_preimage_eq_zero_of_isPosRPMeasure`.
     * Theorem 2 (`HalfPlaneSupport.lean`):
       `not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure` and
       `not_support_subset_preimage_levelSet_of_isPosRPMeasure`.
     * Theorem 4 (`CurveHausdorffSupport.lean`):
       `variation_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
       `apply_eq_zero_of_isRPMeasure_of_hasLinearMeasureZero`,
       `measure_eq_zero_of_isPosRPMeasure_of_hasLinearMeasureZero`,
       `not_hasLinearMeasureZero_support_of_isRPMeasure`,
       `not_hasLinearMeasureZero_support_of_isPosRPMeasure`,
       `one_le_dimH_support_of_isRPMeasure`, and
       `one_le_dimH_support_of_isPosRPMeasure`.

---

## 2. Omitted Non-Zero Measure Qualifier ($\mu \ne 0$) in Theorem 2, Example 1 ($m = 1$), and Theorem 6

1. **Source location**:
   - `main.tex` (`arXiv:2304.03072v1`), line 325 (Theorem 2,
     `\label{support of RP}`: "No positive RP-measure has support contained in..."), line 343
     (Example 1 second paragraph: "no positive RP-measure has support contained in..."), and
     line 505 (unlabeled Theorem 6: "with the property that no positive RP-measure has support
     contained in $S$"). Compare with Lemma 1 (line 206), Lemma 2 (line 258), Lemma 3 (line 289),
     Lemma 4 (line 311), Example 1 first paragraph (line 339), Theorem 3 (line 363), Theorem 4
     (line 394), Lemma 7 (line 420), Lemma 8 (line 447), and Theorem 5 (line 478), all of which
     explicitly write "non-zero".
2. **Mathematical counterexample at $\mu = 0$**:
   - The zero measure $\mu = 0$ on $\mathbb{T}^n$ is a finite positive RP-measure ($P[0] = 0 =
     \mathrm{Re}(0)$) whose support is $\mathrm{supp}(0) = \emptyset$, which is a subset of every
     set $E \subseteq \mathbb{T}^n$. Without $\mu \ne 0$:
     * Theorem 2 and the $m = 1$ claim of Example 1 are shown not to hold as stated by $\mu = 0$;
     * in Theorem 6, the hypothesis "no positive RP-measure has support contained in $S$" would be
       unsatisfiable (logically false for every $S \subseteq \mathbb{T}^2$, including $S =
       \emptyset$), making Theorem 6 vacuously true.
3. **Compiling Lean disproof**:
   - `Papers.arxiv_2304_03072.isPosRPMeasure_zero_and_support_subset` in
     `Papers/arxiv_2304_03072/HalfPlaneSupport.lean` proves `MeasureTheory.IsPosRPMeasure (0:
     Measure (Fin n → Circle)) ∧ (0: Measure (Fin n → Circle)).support ⊆ E` for every `n: ℕ` and
     `E : Set (Fin n → Circle)`.
4. **Sharp amended theorems** (all in `namespace Papers.arxiv_2304_03072`):
   - Including `μ ≠ 0` gives the sharp non-vacuous statements:
     * `not_support_subset_preimage_rotatedHalfPlane_of_isPosRPMeasure` and
       `not_support_subset_bidiscSlopeStrip_of_isPosRPMeasure` (`HalfPlaneSupport.lean`);
     * `dense_restrict_polytorusLastConj_polydiscZeroAxesSubmodule_of_no_posRPMeasure` and
       `exists_mem_polydiscZeroAxesSubmodule_norm_sub_lt_of_no_posRPMeasure` (`UniformDensity.lean`,
       where restricting `hno` to `μ ≠ 0` strictly weakens the hypothesis of Theorem 6 and makes it
       non-vacuously satisfied on genuine 1D curves such as `Complex.polytorusDiagTwo`).

---

## 3. Clarifying Note on Linear Measure Zero vs. Hausdorff Dimension (`main.tex` lines 379 & 394)

On lines 379 and 394 of `main.tex` (`arXiv:2304.03072v1`), the prose
informally equates not having linear measure zero ($\mathcal{H}^1(E) > 0$) with having Hausdorff
dimension $\dim_{\mathrm{H}}(E) \ge 1$ ("no non-zero RP-measure on $\mathbb{T}^n$ has support of
linear measure zero, or equivalently the support of a non-zero RP-measure has Hausdorff dimension
greater than or equal to one"). For general subsets of metric spaces, $\mathcal{H}^1(E) > 0 \implies
\dim_{\mathrm{H}}(E) \ge 1$ is a one-way implication (sets of Hausdorff dimension $1$ with
$\mathcal{H}^1(E) = 0$ exist). However, **both** conclusions of Theorem 4 are mathematically true
for every non-zero RP-measure on $\mathbb{T}^n$ ($n \ge 2$), and both are proved unconditionally in
`Papers/arxiv_2304_03072/CurveHausdorffSupport.lean`
(`Papers.arxiv_2304_03072.not_hasLinearMeasureZero_support_of_isRPMeasure` and
`Papers.arxiv_2304_03072.one_le_dimH_support_of_isRPMeasure`).
