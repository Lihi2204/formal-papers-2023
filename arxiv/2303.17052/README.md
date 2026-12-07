# Formalization of arXiv:2303.17052v1

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Jinbing Chen and Dmitry E. Pelinovsky, *"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"* (`arXiv:2303.17052v1`, `ALwaves.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

- **Analytical completeness**: Every compiled definition, lemma, corollary, remark, analytical computation, degeneration, continuum limit, spectral characterization, Darboux transformation, rogue-wave construction, and magnification factor in `ALwaves.tex` (`arXiv:2303.17052v1`) is formalized and proved inside `namespace Papers.arxiv_2303_17052`.
- **Numerical figures**: The numerical Floquet eigenvalue plots and graphical surface plots in Section 4 and Figures 1–4 of the preprint are visual illustrations rather than analytical theorems; the underlying analytical Floquet formulation, commensurate periodicity, Bloch-Floquet reduction, spectral coordinate inversions, and exact band-endpoint Lax-spectrum memberships are formalized in full.
- **Verified source discrepancies**: Two minor repairable discrepancies in `arXiv:2303.17052v1` (a missing non-degeneracy guard for uniqueness in Lemma 3 / `\ref{lem-relation}`, and an omitted leading minus sign in the unnumbered cnoidal origin formula at `ALwaves.tex:1173–1174` that does not affect the modulus or magnification factor) are documented with formal counterexamples and sharp repairs in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source Section(s) | Main Contents |
| --- | --- | --- |
| `Papers.arxiv_2303_17052.LaxPair` | §1, §2.1 | Ablowitz–Ladik equation `\eqref{al}`, continuum limit to NLS `\eqref{nls}`, normalized and unnormalized Lax pairs (Remark `\ref{rem-lax}`), standing-wave difference equation `\eqref{2.2}`, conserved quantities $F_0, F_1$ (Lemma `\ref{lem-conserved}`). |
| `Papers.arxiv_2303_17052.StandingWaves` | §2.2 | Dnoidal (`\eqref{2.3}`), constant-amplitude (`\eqref{2.4}`), solitary (`\eqref{2.5}`), and cnoidal (`\eqref{2.6}`) standing waves, $k \to 0^+$ and $k \to 1^-$ degenerations, and $\alpha \to 0^+$ continuum limits to NLS dnoidal and cnoidal waves. |
| `Papers.arxiv_2303_17052.SpectralStability` | §3.1–3.2 | Linearized AL equation `\eqref{3.2}`, spectral stability problem `\eqref{spec-stab}`, separated Lax system `\eqref{3.4}`–`\eqref{3.5}`, squared-eigenfunction relation (Lemma `\ref{lem-spectrum}`, Corollary `\ref{cor-squared-eigenfunction}`). |
| `Papers.arxiv_2303_17052.DispersionAndRoots` | §3.3, §4.2–4.3 | Dispersion relation $\Omega^2 + Q(\lambda) = 0$ (Corollary `\ref{lem-stab}`), octic polynomial $P(\lambda)$, repaired Lemma `\ref{lem-relation}` (`lem_relation_repaired`, `lem_relation_constant_wave_counterexample`), explicit dnoidal and cnoidal band-endpoint roots (`\eqref{3-1-1}`, `\eqref{3-1-2}`, `\eqref{3-2-2}`), ordering, eight-root factorizations, and non-degeneracy. |
| `Papers.arxiv_2303_17052.BandSpectra` | §4 | $\ell^\infty(\mathbb{Z})$ Lax and stability spectra (`laxSpectrum`, `stabilitySpectrum`), spectral symmetries, exact constant-amplitude spectra (Lemma `\ref{lem-constant-wave}`), modulational instability and maximal growth rate (Remarks `\ref{remark-mod-stab}`, `\ref{remark-Omega-0}`), symmetric Floquet system `\eqref{Floquet-spectrum}`, commensurate periodicity, Bloch-Floquet reduction `\eqref{eigenmode}`, and spectral inversions `\eqref{square-roots}`, `\eqref{square-roots-Omega}`. |
| `Papers.arxiv_2303_17052.BandEndpoints` | §4.2–4.3 | Unified branch data for all eight dnoidal and eight cnoidal roots, membership of all band endpoints in `laxSpectrum`, and membership of $\Lambda = 0$ in `stabilitySpectrum`. |
| `Papers.arxiv_2303_17052.NonperiodicSolutions` | §5 | Second Lax-pair ansatz `\eqref{eigenfunction-second}`, Wronskian and linear independence, $\theta$-difference and differential equations (Lemma `\ref{lem-second-solution}`, Remark `\ref{rem-reduction}`), global existence of $\theta_n(t)$, and unboundedness as $t \to \pm \infty$. |
| `Papers.arxiv_2303_17052.ThetaAndEndpoints` | §5 | Simplified time derivative $\dot{\theta}_n = i$ and explicit spatial difference formulas `\eqref{theta-1-1}` and `\eqref{theta-2-7}` for all eight dnoidal and cnoidal band-endpoint roots (Lemma `\ref{lem-clear-expressions}`), with telescoping spatial antiderivative `thetaSpatialPrefix`. |
| `Papers.arxiv_2303_17052.DarbouxTransform` | §6 | One-fold Darboux transformation `\eqref{5.1}` for the non-standard Lax pair, zero-curvature spatial and temporal compatibility equations `\eqref{5.4}`–`\eqref{5.8}`, and proof of Lemma `\ref{lem-one-fold}`. |
| `Papers.arxiv_2303_17052.PeriodicDarboux` | §6, §2.3 | Application of the one-fold Darboux transformation to periodic dnoidal and cnoidal eigenfunctions, recovering half-period translated dnoidal waves (Remark `\ref{remark-dn}`) and quarter-period translated cnoidal waves with unit-modulus phase factor (Remark `\ref{remark-cn}`). |
| `Papers.arxiv_2303_17052.RogueWaveSymmetries` | §2.3, §6 | Canonical global nonperiodic second Lax eigenfunctions `nonperiodicSecondEigen`, exact evaluation `\eqref{5.20}` at $\theta = 0$ and rational squared-eigenfunction expansion, and exact symmetries under $\lambda \mapsto -\lambda$, $\lambda \mapsto \bar{\lambda}^{-1}$, and $\lambda \mapsto \bar{\lambda}$. |
| `Papers.arxiv_2303_17052.RogueWaves` | §2.3, §6 | Exact Ablowitz–Ladik rogue wave solutions `dnoidalRogueWave` and `cnoidalRogueWave` across all eight band-endpoint roots, root symmetries, closed-form magnification factors `dnoidalMagnification` (`\eqref{5.19}`) and `cnoidalMagnification` (`\eqref{5.23}`), continuum limits $\alpha \to 0^+$, repaired cnoidal origin value and sign counterexample, and joint non-vacuity witness. |

## Source & Attribution

- **Title**: *Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation*
- **Author(s)**: Jinbing Chen, Dmitry E. Pelinovsky
- **Copyright**: Copyright © 2023 Jinbing Chen, Dmitry E. Pelinovsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17052 (`arXiv:2303.17052v1`); arXiv nlin.SI (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source `ALwaves.tex` (`arXiv:2303.17052v1`) of Jinbing Chen and Dmitry E. Pelinovsky, *"Rogue waves arising on the standing periodic waves in the Ablowitz-Ladik equation"*. Both items are minor, locally repairable discrepancies that do not affect any of the main rogue-wave constructions or magnification factors.

### 1. Missing non-degeneracy guard for uniqueness in Lemma 3 (`\ref{lem-relation}`)

- **Location**: `ALwaves.tex:552-571` (`\label{lem-relation}`, `\eqref{eigenfunction}`, `arXiv:2303.17052v1`).
- **Source claim**: For any solution $\{U_n\}_{n \in \mathbb{Z}} \in \mathbb{C}^{\mathbb{Z}}$ of `\eqref{2.2}`, `\eqref{2.2-1}`, `\eqref{2.2-2}` with $F_0 = 0$ and any root $\lambda_1$ of $P(\lambda)$ satisfying `\eqref{omega-relation}`, the static separated Lax eigenfunction $\{(P_n, Q_n)^{\mathrm{T}}\}_{n \in \mathbb{Z}}$ is uniquely determined up to a multiplicative constant by `\eqref{eigenfunction}`.
- **Counterexample**: Consider the constant-amplitude standing wave $U_n = \tan(\pi/4) = 1$, $\omega = \sec^2(\pi/4) = 2$ (which satisfies `\eqref{2.2}` with $F_0 = 0$ and $F_1 = 1$) at the root $\lambda_1 = 1$ with $\sigma_1 = +1$. All three right-hand sides of `\eqref{eigenfunction}` vanish identically, yet the bounded static separated Lax solution $(P_n, Q_n) = (\cos(\pi n / 4), -\sin(\pi n / 4))$ satisfies $P_0 = 1 \neq 0$ and therefore is not a scalar multiple of the zero solution produced by `\eqref{eigenfunction}`.
  - Formalized under standard Lean axioms in `Papers.arxiv_2303_17052.lem_relation_constant_wave_counterexample` (`Papers/arxiv_2303_17052/DispersionAndRoots.lean`).
- **Sharp repair**: Existence of a static separated Lax solution satisfying `\eqref{eigenfunction}` holds unconditionally (`Papers.arxiv_2303_17052.canonicalStaticEigen_spec`, `exists_staticSeparatedLaxSolution_eigenfunction`). Uniqueness up to a multiplicative constant holds whenever the non-degeneracy condition
  $$\lambda_1 U_0 - \lambda_1^{-1} U_{-1} \neq 0 \quad \text{or} \quad \lambda_1 \bar{U}_{-1} - \lambda_1^{-1} \bar{U}_0 \neq 0$$
  is satisfied (`Papers.arxiv_2303_17052.lem_relation_repaired`). This non-degeneracy guard is verified for all eight dnoidal and all eight cnoidal band-endpoint roots (`dnoidalRoot1_nondeg`, `dnoidalRoot2_nondeg`, `cnoidalRoot_nondeg`, `dnoidalEndpoints_branch_data`, `cnoidalEndpoints_branch_data`).

### 2. Omitted leading minus sign in the cnoidal rogue-wave origin formula

- **Location**: `ALwaves.tex:1172-1175` (unnumbered display for $\hat{U}_0(0)$ in the cnoidal case of Section 6, `arXiv:2303.17052v1`).
- **Source claim**: Substituting the cnoidal standing wave `\eqref{2.6}`, frequency/invariant `\eqref{3-2-2-0}`, and band-endpoint root `\eqref{3-2-2}` ($\sigma_1 = +1$) into `\eqref{5.20}` at $\theta_0(0) = 0$ yields
  $$\hat{U}_0(0) = \frac{k\,\mathrm{sn}(\alpha;k)\,(\mathrm{dn}(\alpha;k) + 1)\,(\mathrm{cn}(\alpha;k) + i\sqrt{1 - k^2}\,\mathrm{sn}(\alpha;k))}{\mathrm{dn}(\alpha;k)\,[k^2\mathrm{cn}^2(\alpha;k) + (1 - k^2)]}.$$
- **Disproof / counterexample**: Direct evaluation of `\eqref{5.20}` at $n = 0$, $t = 0$ produces the exact opposite sign (consistent with the leading minus sign in the dnoidal counterpart at `ALwaves.tex:1161`). Because the numerator and denominator are nonzero for all $k \in (0, 1)$ and $\alpha \in (0, 2 K(k))$, the literal positive-sign display is strictly unequal to $\hat{U}_0(0)$ for every admissible $(\alpha, k)$.
  - Formalized under standard Lean axioms in `Papers.arxiv_2303_17052.cnoidalRogueWave_origin_sign_counterexample` (and instantiated at $k = 1/2$, $\alpha = K(1/2)/2$ in `Papers.arxiv_2303_17052.dnoidal_and_cnoidal_rogueWaves_nonvacuous`, both in `Papers/arxiv_2303_17052/RogueWaves.lean`).
- **Sharp repair**: Restoring the leading minus sign gives the exact identity
  $$\hat{U}_0(0) = -\frac{k\,\mathrm{sn}(\alpha;k)\,(\mathrm{dn}(\alpha;k) + 1)\,(\mathrm{cn}(\alpha;k) + i\sqrt{1 - k^2}\,\mathrm{sn}(\alpha;k))}{\mathrm{dn}(\alpha;k)\,[k^2\mathrm{cn}^2(\alpha;k) + (1 - k^2)]}$$
  (`Papers.arxiv_2303_17052.cnoidalRogueWave_zero_zero`). The modulus $|\hat{U}_0(0)|$ (`ALwaves.tex:1180`, `norm_cnoidalRogueWave_zero_zero`) and the magnification factor $M_{\mathrm{cn}}(\alpha, k) = 1 + 1 / \mathrm{dn}(\alpha; k)$ (`\eqref{5.23}`, `cnoidalRogueWave_magnification`) are unaffected.
