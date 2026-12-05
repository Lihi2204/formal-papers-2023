# Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion

Lean 4 formalization of **Photios A. Stavrou, Yanina Shkel, and Marios Kountouris**,
*Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion*
([arXiv:2305.10549v1](https://arxiv.org/abs/2305.10549)).

## Module Map

- [`Papers/arxiv_2305_10549.lean`](Papers/arxiv_2305_10549/): root export module re-exporting all
  formalized definitions, theorems, corollaries, and examples under `namespace Papers.arxiv_2305_10549`.
- [`Papers/arxiv_2305_10549/Defs.lean`](Papers/arxiv_2305_10549/Defs.lean):
  - Generalized non-negative inverse $f^{-1}$ on `[f(0), ∞)` (`fInvOnNonneg`) and $f$-separable
    block distortion $d^n(x^n, \hat{x}^n) = f^{-1}(\frac{1}{n}\sum_{i=1}^n f(d(x_i, \hat{x}_i)))$
    (`fSepDist`, Definition 1 & Remark 1, Eqs. (1)–(3)).
  - Operational average-distortion, excess-distortion, and literal block-error achievability
    predicates (`IsPaperIndirectAvgAchievable`, `IsPaperIndirectExcessAchievable`,
    `IsPaperIndirectBlockErrorAchievable`, `IsPaperDirectAvgAchievable`,
    `IsPaperDirectExcessAchievable`, Definition 2).
  - Operational $f$-separable and classical indirect and direct rate-distortion functions
    (`fSepIndirectRDF`, `fSepIndirectExcessRDF`, `sepIndirectRDF`, `sepIndirectExcessRDF`,
    `fSepDirectRDF`, `fSepDirectExcessRDF`, `sepDirectRDF`, `sepDirectExcessRDF`, Definitions 3–4,
    Eqs. (4)–(5)) and amended single-letter distortions $\bar{d}$, $\tilde{d}$, and $\hat{d}$
    (`barDist`, `tildeDist`, `hatDist`, Remark 2, Eqs. (16)–(18)).
- [`Papers/arxiv_2305_10549/Characterization.lean`](Papers/arxiv_2305_10549/Characterization.lean):
  - Background single-letter and excess/average equivalences (Section III, Eqs. (6)–(11)) and
    Section IV single-letter setup (Eq. (12)).
  - Excess-distortion reduction `fSepIndirectExcessRDF_eq_sepIndirectExcessRDF_barDist`
    (Lemma 1, Eq. (13)) and full excess-distortion equivalence chain
    `fSepIndirectExcessRDF_chain` (Corollary 1, Eq. (15)).
  - Excess-to-average achievability transfer `isPaperIndirectAvgAchievable_of_isPaperIndirectExcessAchievable`
    (Lemma 2, Eq. (22)).
  - Single-letter characterization `fSepIndirectRDF_eq_sepIndirectRDF_barDist`,
    `fSepIndirectRDF_chain`, and `fSepIndirectRDF_eq_rateDistortion` (Theorem 1, Eqs. (19)–(21)).
  - Karush–Kuhn–Tucker implicit optimizer and parametric representation
    `fSepIndirectRDF_implicit_kkt_solution` (Corollary 2, Eqs. (25)–(26)).
- [`Papers/arxiv_2305_10549/Examples.lean`](Papers/arxiv_2305_10549/Examples.lean):
  - Binary memoryless source over `BSC(β)` (`Example 1`, Eqs. (27)–(28)), closed-form rate-distortion
    function in nats and bits (`thm_closed_form_binary_hamming`, `thm_closed_form_binary_hamming_bits`,
    Theorem 2, Eq. (29)), classical `f = id` special case of Berger (`Exercise 3.8`, Eq. (30)),
    noiseless `β = 0` special case of Shkel–Verdú (`eq. (44)`), and concrete distortion
    generators (`expDistFn`, `quadDistFn`, `cubicDistFn`) with their minimum distortion thresholds.
  - Binary memoryless source over `BEC(δ)` (`Example 2`, Eq. (31)), closed-form rate-distortion
    function (`thm_closed_form_bec`, `thm_closed_form_bec_erasure_one`, Theorem 3, Eq. (32)), and
    classical `f = id` special case of Kostina–Verdú (`Eq. (76)`, Eq. (33)).
  - Compiling counterexamples (`counterexample_def2_literal_block_error` and
    `counterexample_cor2_boundary_s_zero`) supporting `## Formalization Notes`.
- `## Formalization Notes`: mathematical notes and counterexamples for two
  boundary formulations in `arXiv:2305.10549v1`.

### Supporting Shared Foundations (`PaperLib`)

Reusable, paper-independent rate-distortion theory is formalized in `PaperLib`:
- `PaperLib.InformationTheory.RateDistortion.Defs`
- `PaperLib.InformationTheory.RateDistortion.BlahutArimoto`
- `PaperLib.InformationTheory.RateDistortion.Geometry`
- `PaperLib.InformationTheory.RateDistortion.Operational`
- `PaperLib.InformationTheory.RateDistortion.IndirectReduction`
- `PaperLib.InformationTheory.RateDistortion.Achievability`
- `PaperLib.InformationTheory.RateDistortion.CodingTheorem`

## Scope and Verification

All compiled definitions, intermediate lemmas, propositions, theorems, and corollaries in
`isit_2023_final_v1.tex` (Sections II–V, lines 1–561) are formalized
and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Numerical
plot visualizations in Fig. 2 are captured via the underlying distortion functions (`expDistFn`,
`quadDistFn`, `cubicDistFn`), exact minimum distortion threshold identities, and closed-form
expressions in `Examples.lean`.

## Formalization Notes

The notes below record two mathematical edge-case discrepancies identified while formalizing
**Photios A. Stavrou, Yanina Shkel, and Marios Kountouris**, *Indirect Rate Distortion Functions
with $f$-Separable Distortion Criterion* (`arXiv:2305.10549v1`,
`isit_2023_final_v1.tex`).

### 1. Excess-Distortion Event in Definition 2(2)

- **Source location**: Section II, Definition 2, item (2) (line 269 of
  `isit_2023_final_v1.tex`).
- **Note**: Definition 2(2) defines excess-distortion achievability of $(R, D)$
  via the exact sequence-mismatch probability
  $$\epsilon_n = \mathbb{P}\bigl[\mathbf{x}^n \neq g^D(f^E(\mathbf{z}^n))\bigr] \to 0 \quad (n \to \infty)$$
  rather than the excess-distortion probability event
  $$\mathbb{P}\bigl[d^n(\mathbf{x}^n, g^D(f^E(\mathbf{z}^n))) > D + \gamma\bigr] \to 0 \quad \forall \gamma > 0.$$
  Under the literal sequence-mismatch event, for a noiseless binary memoryless source
  $X = Z \sim \mathrm{Bernoulli}(1/2)$ with single-letter Hamming distortion and $D = 1/4$, any
  code sequence of size $M_n$ misses at least $2^n - M_n$ source blocks, so $\epsilon_n \ge 1 - M_n / 2^n$.
  Requiring $\epsilon_n \to 0$ forces $M_n \ge (1 - \epsilon_n) 2^n$ and hence $R \ge \log 2$,
  whereas the indirect rate-distortion function at $D = 1/4$ is
  $\mathcal{I}_d(1/4) = \log 2 - h_b(1/4) < \log 2$, contradicting Eq. (8).
- **Formalization & Counterexample**:
  - `Papers.arxiv_2305_10549.IsPaperIndirectBlockErrorAchievable`
    ([`Defs.lean`](Papers/arxiv_2305_10549/Defs.lean)) models the literal sequence-mismatch definition.
  - `Papers.arxiv_2305_10549.IsPaperIndirectExcessAchievable`
    ([`Defs.lean`](Papers/arxiv_2305_10549/Defs.lean)) models the intended excess-distortion probability event
    $\mathbb{P}[d^n(x^n, g^D(f^E(z^n))) > D + \gamma] \to 0$, under which Lemma 1, Corollary 1,
    and Theorem 1 hold unconditionally.
  - `Papers.arxiv_2305_10549.counterexample_def2_literal_block_error`
    ([`Examples.lean`](Papers/arxiv_2305_10549/Examples.lean)) proves that for `bscJointPMF 0` and $D = 1/4$, every
    rate achievable under `IsPaperIndirectBlockErrorAchievable` satisfies $\log 2 \le R$ while
    `sepIndirectRDF` equals $\log 2 - h_b(1/4) < \log 2$.

### 2. Strict Negativity $s < 0$ at the Zero-Rate Boundary in Corollary 2

- **Source location**: Section IV, Corollary 2 (Eqs. (25)–(26),
  lines 448–456 of `isit_2023_final_v1.tex`).
- **Note**: Corollary 2 states the Karush–Kuhn–Tucker optimizer Eq. (25) with $s < 0$ without
  imposing the positive-rate guard $\mathcal{I}_{f, d}(D) > 0$ or the $D_{\min}$ interior guard, and
  while the text before Eq. (26) already states `when \mathcal{I}_{f,d}(D) > 0` for the parametric
  representation
  $$\mathcal{I}_{f, d}(D^*) = s f(D^*) - \sum_{z} p(z) \log\!\left(\sum_{\widehat{x}} p^*(\widehat{x}) e^{s \tilde{d}(z, \widehat{x})}\right),$$
  it omits the $D_{\min}$ interior guard. At the upper zero-rate boundary
  $f(D^*) = D_{\max} := \min_{\widehat{x}} \mathbb{E}[\tilde{d}(Z, \widehat{x})]$ where
  $\mathcal{I}_{f, d}(D^*) = 0$ (for example, noiseless
  $X = Z \sim \mathrm{Bernoulli}(1/2)$, $f = \mathrm{id}$, single-letter Hamming distortion, and
  $D^* = 1/2$), no $s < 0$ satisfies Eq. (26) for the symmetric marginal $p^* = \mathrm{Bernoulli}(1/2)$
  (which requires $s = 0$, since $s/2 - \log((1 + e^s)/2) < 0$ for every $s < 0$), while degenerate
  point-mass marginals satisfy Eq. (25) for every $s \le 0$.
- **Formalization & Counterexample**:
  - `Papers.arxiv_2305_10549.fSepIndirectRDF_implicit_kkt_solution`
    ([`Characterization.lean`](Papers/arxiv_2305_10549/Characterization.lean)) requires the interior and positive-rate
    conditions $D_{\min}(p_Z, \tilde{d}) < f(D)$ and $0 < R(p_Z, \tilde{d}, f(D))$, under which
    $s < 0$ exists and satisfies Eqs. (25)–(26).
  - `Papers.arxiv_2305_10549.counterexample_cor2_boundary_s_zero`
    ([`Examples.lean`](Papers/arxiv_2305_10549/Examples.lean)) proves that for `bscJointPMF 0`, $f = \mathrm{id}$, and
    $D = 1/2$, $\mathcal{I}_{f, d}(1/2) = 0$ and no $s < 0$ satisfies Eq. (26) for
    $p^* = \mathrm{Bernoulli}(1/2)$.

## Source & Attribution

- **Title**: *Indirect Rate Distortion Functions with $f$-Separable Distortion Criterion*
- **Authors / Creators**: Photios A. Stavrou, Yanina Shkel, Marios Kountouris
- **Copyright**: Copyright © 2023 Photios A. Stavrou, Yanina Shkel, Marios Kountouris
- **Source**: [https://arxiv.org/abs/2305.10549](https://arxiv.org/abs/2305.10549) (`arXiv:2305.10549v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty Disclaimer**: Provided as-is without warranties of any kind (CC BY 4.0 §5).
- **Modifications**: This directory contains an AI-generated Lean 4 formalization and mathematical
  documentation adapted from the original preprint (`arXiv:2305.10549v1`).
- **Non-Endorsement**: No endorsement of this formalization by the original authors is implied.
