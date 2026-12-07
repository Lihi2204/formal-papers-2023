# Formalization of `arXiv:2304.11792v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Mixed radial-angular bounds for Hardy-type operators on Heisenberg groups** by Zhongci Hang, Xiang Li, and Dunyan Yan.

## Formalization Notes

The notes below record four mathematical, typographical, and modeling notes on the compiled
source `main.tex` (`arXiv:2304.11792v1`), together with formal
counterexamples on `HeisenbergGroupN n` and the amended statements proved in
`Papers/arxiv_2304_11792/`.

---

### 1. Factor-of-$2$ Discrepancy in the Korányi Unit-Ball Volume $\Omega_Q$ and Norm Constants

- **Source location**: `main.tex` (`arXiv:2304.11792v1`),
  Section 1 (line 115), Section 2 (Theorems 1 and 2, lines 163,
  169, 237, 242, 274, 279), and Section 3 (Theorems 3 and 4,
  lines 290, 297, 315, 325).
- **Note**:
  1. Line 115 writes the Lebesgue/Haar volume of the Korányi unit ball $B(0, 1) \subset \mathbf{H}_n$
     ($Q = 2n + 2$) as
     $$\Omega_Q^{\text{paper}} = \frac{2\pi^{n + 1/2}\,\Gamma(n/2)}{(n + 1)\,\Gamma(n)\,\Gamma((n + 1)/2)},$$
     which has an extra factor of $2$. Integrating the vertical slice $2\sqrt{1 - \|z\|^4}$ over
     $z \in B_{\mathbb{R}^{2n}}(0, 1)$ gives
     $$\Omega_Q = |B(0, 1)| = \frac{\pi^{n + 1/2}\,\Gamma(n/2)}{(n + 1)\,\Gamma(n)\,\Gamma((n + 1)/2)},
       \qquad
       \omega_Q = Q\,\Omega_Q = |\mathbf{S}_{\mathbf{H}_n}|
         = \frac{2\pi^{n + 1/2}\,\Gamma(n/2)}{\Gamma(n)\,\Gamma((n + 1)/2)}.$$
     At $n = 1$, $\Omega_Q^{\text{paper}} = \pi^2$, whereas $|B(0, 1)| = \pi^2 / 2$ and
     $\omega_Q = 2\pi^2$.
  2. In Theorems 1–4 (lines 163, 169, 290, 297), substituting $\Omega_Q^{\text{paper}}$ into
     $(Q\,\Omega_Q)^{1/\bar p_2 - 1/\bar p_1} = \omega_Q^{1/\bar p_2 - 1/\bar p_1}$ produces
     $(2\omega_Q)^{1/\bar p_2 - 1/\bar p_1}$, which differs from the true sharp operator norm by a
     factor of $2^{1/\bar p_2 - 1/\bar p_1} \ne 1$ whenever $\bar p_1 \ne \bar p_2$.
- **Formal counterexamples**:
  - `Papers.arxiv_2304_11792.erratum1_unitKoranyiBallVol_n1`,
    `Papers.arxiv_2304_11792.erratum1_sharp_bound_factor_two_n1`, and
    `Papers.arxiv_2304_11792.erratum1_sharp_bound_factor_two_n2`
    (`Papers/arxiv_2304_11792/ErrataCounterexamples.lean`).
- **Amended statements**:
  - `HeisenbergGroupN.unitKoranyiBallVol_toReal_eq_gamma` and
    `HeisenbergGroupN.koranyiSphereArea_eq_gamma`
    (`PaperLib/Analysis/HeisenbergHeat/KoranyiPolar.lean`).
  - `Papers.arxiv_2304_11792.hardyOp_sharp_bound_gamma` and
    `Papers.arxiv_2304_11792.dualHardyOp_sharp_bound_gamma`
    (`Papers/arxiv_2304_11792/HardyBounds.lean`), and
    `Papers.arxiv_2304_11792.weightedHardyOp_sharp_bound_gamma` and
    `Papers.arxiv_2304_11792.weightedCesaroOp_sharp_bound_gamma`
    (`Papers/arxiv_2304_11792/WeightedHardyBounds.lean`).

---

### 2. Missing Angular Exponent Condition $\bar p_2 \le \bar p_1$ in Theorems 3 and 4

- **Source location**: `main.tex` (`arXiv:2304.11792v1`),
  Section 3 (Theorems 3 and 4, lines 288, 295, and proof step on
  line 305).
- **Note**: Theorems 3 and 4 state that $\mathcal{H}_{hw}$ and $\mathcal{H}^*_{hw}$ are
  bounded from $L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ to
  $L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$ for all $1 < p, \bar p_1, \bar p_2 < \infty$,
  omitting the necessary condition $\bar p_2 \le \bar p_1$. Line 305 falsely reduces the mixed norm
  of $\mathcal{H}^*_{hw} f$ to its radial average. Unlike $\mathcal{H}_h$ and $\mathcal{H}^*_h$
  (which integrate over Korányi spheres and project onto radial functions), $\mathcal{H}_{hw}$ and
  $\mathcal{H}^*_{hw}$ act purely along radial dilations $\delta_t$ and $\delta_{1/t}$ and
  preserve angular factors $u(\theta)$. Whenever $n \ge 1$ and $\bar p_2 > \bar p_1$,
  $L^{\bar p_2}(\mathbf{S}_{\mathbf{H}_n}) \subsetneq L^{\bar p_1}(\mathbf{S}_{\mathbf{H}_n})$,
  so choosing a polar tensor product $f(\eta) = u(\omega(\eta))\,v(|\eta|_{\mathbf{H}_n})$ with
  $u \in L^{\bar p_1}(\sigma_n) \setminus L^{\bar p_2}(\sigma_n)$ yields
  $f \in L^p_{|x|_h} L^{\bar p_1}_\theta(\mathbf{H}_n)$ while
  $\mathcal{H}_{hw} f, \mathcal{H}^*_{hw} f \notin L^p_{|x|_h} L^{\bar p_2}_\theta(\mathbf{H}_n)$
  (for instance with the strictly positive weight $w(t) = t^Q$ on $(0, 1]$ and $w(0) = 1$,
  which satisfies the `IntegrableOn` weight-integrability qualifiers of both Theorems 3 and 4
  for all $1 < p < \infty$, and more generally for any nonnegative measurable weight with
  positive integral on $(0, 1)$).
- **Formal counterexamples**:
  - `Papers.arxiv_2304_11792.erratum2Weight`,
    `Papers.arxiv_2304_11792.erratum2_weightedHardyOp_unbounded_of_weight`,
    `Papers.arxiv_2304_11792.erratum2_weightedCesaroOp_unbounded_of_weight`,
    `Papers.arxiv_2304_11792.erratum2_weightedHardyOp_unbounded_of_lt`, and
    `Papers.arxiv_2304_11792.erratum2_weightedCesaroOp_unbounded_of_lt`
    (`Papers/arxiv_2304_11792/ErrataCounterexamples.lean`), using the angular separation
    construction from `HeisenbergGroupN.exists_memKoranyiMixedLp_not_memKoranyiMixedLp`
    (`PaperLib/Analysis/HeisenbergHeat/KoranyiMixedWitnesses.lean`).
- **Amended statements**:
  - `Papers.arxiv_2304_11792.weightedHardyOp_mixedLp_le`,
    `Papers.arxiv_2304_11792.weightedHardyOp_sharp_bound`, and
    `Papers.arxiv_2304_11792.weightedHardyOp_sharp_bound_gamma`
    (`Papers/arxiv_2304_11792/WeightedHardyBounds.lean`) prove boundedness and the exact sharp norm
    for $1 < p < \infty$ and $1 \le \bar p_2 \le \bar p_1 < \infty$, while
    `Papers.arxiv_2304_11792.weightedHardyOp_radial_mixedLp_le` recovers all
    $1 \le \bar p_1, \bar p_2 < \infty$ for radial inputs.
  - `Papers.arxiv_2304_11792.weightedCesaroOp_mixedLp_le`,
    `Papers.arxiv_2304_11792.weightedCesaroOp_sharp_bound`, and
    `Papers.arxiv_2304_11792.weightedCesaroOp_sharp_bound_gamma`
    (`Papers/arxiv_2304_11792/WeightedHardyBounds.lean`) prove boundedness and the exact sharp norm
    for $1 < p < \infty$ and $1 \le \bar p_2 \le \bar p_1 < \infty$, while
    `Papers.arxiv_2304_11792.weightedCesaroOp_radial_mixedLp_le` recovers all
    $1 \le \bar p_1, \bar p_2 < \infty$ for radial inputs.

---

### 3. Typographical Dimension Inequality $n \leq 2$ in Theorems 3 and 4

- **Source location**: `main.tex` (`arXiv:2304.11792v1`),
  Section 3 (Theorems 3 and 4, lines 288 and 295).
- **Note**: Theorems 3 and 4 print $n \leq 2$ instead of $n \geq 2$ (the standing
  dimension condition in Definition 3 and Theorems 1 and 2, lines 152, 161, 167). The sharp operator
  norms in `weightedHardyOp_sharp_bound_gamma` and `weightedCesaroOp_sharp_bound_gamma` hold for
  all $n \ge 1$ (and in sphere-area form for all $n \in \mathbb{N}$).

---

### 4. Explicit Weight Hypotheses in Theorems 3 and 4

- **Source location**: `main.tex` (`arXiv:2304.11792v1`),
  Section 1 (Definitions 1 and 2, lines 131–147) and Section 3 (Theorems 3 and 4, lines 287–300).
- **Note**: Definitions 1–2 and Theorems 3–4 leave the measurability of the weight $w$ and the
  finiteness of the weight integrals $\int_0^1 t^{-Q/p} w(t)\,dt < \infty$ and
  $\int_0^1 t^{-Q(1 - 1/p)} w(t)\,dt < \infty$ implicit, and state $w : [0, 1] \to (0, \infty)$
  (and $[0, \infty)$ in Definition 1). In `WeightedHardyBounds.lean`, Theorems 3 and 4 formalize
  these as explicit hypotheses `Measurable w`, `∀ t ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w t`, and
  `IntegrableOn` on `Set.Ioo (0 : ℝ) 1` (weakening positivity to nonnegativity on $(0, 1)$, so
  every positive weight satisfies the hypothesis). All four operators and mixed radial–angular spaces
  are formalized over complex-valued functions `HeisenbergGroupN n → ℂ` as in Definition 2
  (`main.tex:138`).

## Source & Attribution

- **Title**: *Mixed radial-angular bounds for Hardy-type operators on Heisenberg groups*
- **Author(s)**: Zhongci Hang, Xiang Li, Dunyan Yan
- **Copyright**: Copyright © 2023 Zhongci Hang, Xiang Li, Dunyan Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.11792 (`arXiv:2304.11792v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, rotation reductions, radial Minkowski bounds, extremizer asymptotics, and sharp operator-norm theorems (Definitions 1–3 and Theorems 1–4) of `arXiv:2304.11792v1` (`main.tex`) on the $n$-dimensional Heisenberg group `HeisenbergGroupN n` (`Q = 2n + 2`).

Every declaration in `Papers.arxiv_2304_11792` and its supporting Korányi polar coordinate and mixed radial–angular Lebesgue space modules in `PaperLib.Analysis.HeisenbergHeat` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero open-conjecture hypotheses. Statement discrepancies identified in `arXiv:2304.11792v1` are documented with formal counterexamples and amended statements in `## Formalization Notes`.

## Module and Source Map

| Source section / label | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (`main.tex:89–118`) | `PaperLib/Analysis/HeisenbergHeat/KoranyiPolar.lean` | `koranyiDirection`, `homeomorphKoranyiSphereProd`, `koranyiSurfaceMeasure`, `koranyiSphereArea`, `measurePreserving_homeomorphKoranyiSphereProd`, `unitKoranyiBallVol_toReal_eq_gamma`, `koranyiSphereArea_eq_gamma` |
| Section 1 Definition 3 (`main.tex:151–157`) | `PaperLib/Analysis/HeisenbergHeat/KoranyiMixedLp.lean`, `PaperLib/Analysis/HeisenbergHeat/KoranyiMixedWitnesses.lean` | `eKoranyiMixedLpNorm`, `koranyiMixedLpNorm`, `MemKoranyiMixedLp`, `koranyiPolarTensor`, `koranyiMixedLpNorm_comp_dilation`, `koranyiMixedLpNorm_le_of_le_exponent_right`, `koranyiSphericalMean`, `koranyiMixedLpNorm_koranyiSphericalMean_le`, `exists_memKoranyiMixedLp_not_memKoranyiMixedLp` |
| Section 1 Display (1), Definitions 1–2 (`main.tex:121–147`, `174–209`) | `Papers/arxiv_2304_11792/Operators.lean` | `hardyOp`, `dualHardyOp`, `weightedHardyOp`, `weightedCesaroOp`, `mixedOpNorm`, `mixedOpNorm_eq_of_le_and_tendsto`, `hardyOp_koranyiSphericalMean`, `dualHardyOp_koranyiSphericalMean`, `weightedHardyOp_koranyiSphericalMean`, `weightedCesaroOp_koranyiSphericalMean` |
| Sections 2–3 (`main.tex:205–276`, `303–373`) | `Papers/arxiv_2304_11792/RadialKernelEngine.lean` | `radialKernel_mixedLp_bound`, `extremizerProfile`, `extremizerFn`, `memKoranyiMixedLp_extremizerFn`, `koranyiMixedLpNorm_extremizerFn`, `koranyiMixedLpNorm_extremizerFn_ne_zero`, `tailRadialNorm_rpow` |
| Section 2 Theorems 1–2 (`main.tex:160–285`) | `Papers/arxiv_2304_11792/HardyBounds.lean` | `hardyOp_mixedLp_le`, `hardyOp_extremizer_lower`, `hardyOp_sharp_bound`, `hardyOp_sharp_bound_gamma`, `dualHardyOp_mixedLp_le`, `dualHardyOp_extremizer_lower`, `dualHardyOp_sharp_bound`, `dualHardyOp_sharp_bound_gamma` |
| Section 3 Theorems 3–4 (`main.tex:287–374`) | `Papers/arxiv_2304_11792/WeightedHardyBounds.lean` | `weightedHardyOp_mixedLp_le`, `weightedHardyOp_radial_mixedLp_le`, `weightedHardyOp_extremizer_lower`, `weightedHardyOp_sharp_bound`, `weightedHardyOp_sharp_bound_gamma`, `weightedCesaroOp_mixedLp_le`, `weightedCesaroOp_radial_mixedLp_le`, `weightedCesaroOp_extremizer_lower`, `weightedCesaroOp_sharp_bound`, `weightedCesaroOp_sharp_bound_gamma` |
| Formalization notes (`main.tex:115, 163, 169, 288–325`) | `Papers/arxiv_2304_11792/ErrataCounterexamples.lean` | `paperOmegaQ`, `paperOmegaQ_def`, `erratum1_unitKoranyiBallVol_n1`, `erratum1_sharp_bound_factor_two_n1`, `erratum1_sharp_bound_factor_two_n2`, `erratum2Weight`, `erratum2_weightedHardyOp_unbounded_of_weight`, `erratum2_weightedCesaroOp_unbounded_of_weight`, `erratum2_weightedHardyOp_unbounded_of_lt`, `erratum2_weightedCesaroOp_unbounded_of_lt` |

## Verification

- Build: `lake build --no-ansi -q PaperLib.Analysis.HeisenbergHeat.KoranyiPolar PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp PaperLib.Analysis.HeisenbergHeat.KoranyiMixedWitnesses 'Papers.arxiv_2304_11792'`
- Lint: `lake exe runLinter --no-build PaperLib.Analysis.HeisenbergHeat.KoranyiPolar PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp PaperLib.Analysis.HeisenbergHeat.KoranyiMixedWitnesses 'Papers.arxiv_2304_11792'`
- Module system: `lake exe module-system PaperLib.Analysis.HeisenbergHeat.KoranyiPolar PaperLib.Analysis.HeisenbergHeat.KoranyiMixedLp PaperLib.Analysis.HeisenbergHeat.KoranyiMixedWitnesses 'Papers.arxiv_2304_11792'`
- Axiom audit: `lake exe axioms --module 'Papers.arxiv_2304_11792'`
