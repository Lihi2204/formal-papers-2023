# Mathematical Properties of the Zadoff–Chu Sequences

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of David Gregoratti, Xavier Arteaga, and Joaquim Broquetas, *"Mathematical Properties of the Zadoff--Chu Sequences"* (`arXiv:2311.01035v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor discrepancies between the compiled LaTeX source of David Gregoratti, Xavier Arteaga, and Joaquim Broquetas, *"Mathematical Properties of the Zadoff--Chu Sequences"* (`zc.tex`, `arXiv:2311.01035v1`), and the exact statements formalized in Lean 4. Both discrepancies are accompanied by self-contained, compiling Lean counterexamples on the canonical sequence and transform carriers in [Errata.lean](Papers/arxiv_2311_01035/Errata.lean) and amended theorems in [FourierGauss.lean](Papers/arxiv_2311_01035/FourierGauss.lean) and [Discrete.lean](Papers/arxiv_2311_01035/Discrete.lean).

### 1. Parity of the Modular Inverse Representative in the Single-Exponential DFT Formula

- **Source location**: `zc.tex`, Section 3, lines 266–272 (`arXiv:2311.01035v1`).
- **Note**: For odd prime $N_{\mathrm{ZC}} \equiv 3 \pmod 4$ and $1 \le u \le N_{\mathrm{ZC}} - 1$, Section 3 displays
  $$X_u[k] = \sqrt{N_{\mathrm{ZC}}} \cdot \mathrm{e}^{\mathrm{j} \frac{\pi}{2 N_{\mathrm{ZC}}} \chi}, \qquad \chi = \biggl[4 u \biggl(\frac{N_{\mathrm{ZC}} + 1}{2}\biggr)^3 - \ell_{2u} N_{\mathrm{ZC}} + 2 k (u^{-1} k + 1)\biggr] \bmod (4 N_{\mathrm{ZC}}),$$
  where Section 3 (lines 183–185) characterizes $u^{-1}$ only by $u^{-1} u \equiv 1 \pmod{N_{\mathrm{ZC}}}$. Because $\chi$ is reduced modulo $4 N_{\mathrm{ZC}}$ rather than $2 N_{\mathrm{ZC}}$, shifting the integer representative $u^{-1} \mapsto u^{-1} + N_{\mathrm{ZC}}$ shifts $2 k (u^{-1} k + 1)$ by $2 k^2 N_{\mathrm{ZC}} \equiv 2 N_{\mathrm{ZC}} \pmod{4 N_{\mathrm{ZC}}}$ whenever $k$ is odd, which negates $\mathrm{e}^{\mathrm{j}\frac{\pi}{2 N_{\mathrm{ZC}}}\chi}$. Consequently, the displayed formula holds when an **odd** integer representative is chosen for $u^{-1}$, whereas an **even** integer representative (even when normalized to the canonical residue system $\{1, \dots, N_{\mathrm{ZC}} - 1\}$) negates $X_u[k]$ for odd $k$.
- **Lean counterexample**: `dft_modular_formula_even_inv_counterexample` and `exists_dft_modular_formula_counterexample` in [Errata.lean](Papers/arxiv_2311_01035/Errata.lean) exhibit $N_{\mathrm{ZC}} = 7$ (odd prime with $7 \equiv 3 \pmod 4$), $u = 2$, the canonical residue inverse $u^{-1} = 4 \in \{1, \dots, 6\}$ ($2 \cdot 4 = 8 \equiv 1 \pmod 7$), and $k = 1$, where the unmodified displayed expression evaluates to $-X_2[1] \ne X_2[1]$ (likewise at $N_{\mathrm{ZC}} = 3$, $u = 2$, $u^{-1} = 2$, $k = 1$).
- **Amended statements**:
  - `zcDFT_eq_exp_mod_four_mul_of_odd_inv` in [FourierGauss.lean](Papers/arxiv_2311_01035/FourierGauss.lean) proves the exact displayed formula under the explicit hypothesis `Odd uInv` (e.g., $u^{-1} = 11$ for $N_{\mathrm{ZC}} = 7, u = 2$).
  - `zcDFT_eq_exp_mod_four_mul` in [FourierGauss.lean](Papers/arxiv_2311_01035/FourierGauss.lean) gives an unconditional single-exponential formula valid for any integer representative $u^{-1}$ with $u \cdot u^{-1} \equiv 1 \pmod{N_{\mathrm{ZC}}}$ by writing the $k$-dependent term as $2 u^{-1} k (k + 1) - 2 k (u^{-1} - 1)(N_{\mathrm{ZC}} + 1)$ (together with the $N_{\mathrm{ZC}} \equiv 1 \pmod 4$ counterparts `zcDFT_eq_exp_mod_four_one_of_odd_inv` and `zcDFT_eq_exp_mod_four_one`).

### 2. Omitted Modulus Bars in the Discrete Cross-Correlation Display

- **Source location**: `zc.tex`, Section 2, line 152, and Appendix A, Claim 3, lines 499–505 (`arXiv:2311.01035v1`).
- **Note**: Both displays write
  $$\lvert R_{u,v}[\tau] \rvert = \sum_{n=0}^{N_{\mathrm{ZC}} - 1} x_u[n] x_v^*[n + \tau] = \sqrt{N_{\mathrm{ZC}}},$$
  omitting the complex modulus bars around the middle sum $R_{u,v}[\tau] = \sum_{n=0}^{N_{\mathrm{ZC}}-1} x_u[n] x_v^*[n + \tau]$. As shown in the proof of Claim 3 (Eq. (6)), $R_{u,v}[\tau] = x_v^*[\tau] \sum_{n=0}^{N_{\mathrm{ZC}}-1} x_{u-v}[n]$ has modulus $\sqrt{N_{\mathrm{ZC}}}$, but the complex sum itself carries a nontrivial phase and is generally non-real.
- **Lean counterexample**: `zcCorr_three_two_one_ne_sqrt` and `exists_zcCorr_ne_sqrt` in [Errata.lean](Papers/arxiv_2311_01035/Errata.lean) verify that for $N_{\mathrm{ZC}} = 3$, $u = 2$, $v = 1$ ($\gcd(\lvert 2 - 1\rvert, 3) = 1$), $c = 1 \equiv 3 \pmod 2$, $q_1 = q_2 = 0$, and $\tau = 0$, the cross-correlation sum evaluates to
  $$R_{2,1}[0] = \frac{3}{2} - \mathrm{j}\frac{\sqrt{3}}{2} \ne \sqrt{3}.$$
- **Amended statements**: `zcCrossCorr_eq_mul_sum`, `norm_zcCrossCorr`, and `norm_zcCrossCorr_of_mem_Icc` in [Discrete.lean](Papers/arxiv_2311_01035/Discrete.lean) formalize the factorization $R_{u,v}[\tau] = x_v^*[\tau] \sum_{n=0}^{N_{\mathrm{ZC}}-1} x_{u-v}[n]$ and the modulus identity $\lVert R_{u,v}[\tau] \rVert = \sqrt{N_{\mathrm{ZC}}}$.

## Source & Attribution

- **Title**: *Mathematical Properties of the Zadoff-Chu Sequences*
- **Author(s)**: David Gregoratti, Xavier Arteaga, Joaquim Broquetas
- **Copyright**: Copyright © 2023 David Gregoratti, Xavier Arteaga, Joaquim Broquetas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.01035 (`arXiv:2311.01035v1`); arXiv eess.SP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, claims, propositions, and appendix proofs across Sections 2–4 and Appendices A–C of `arXiv:2311.01035v1`, proved under standard Lean axioms (no external axioms or unproved postulates):

1. **Discrete Zadoff–Chu Sequences & Correlations** ([Discrete.lean](Papers/arxiv_2311_01035/Discrete.lean)):
   - General Zadoff–Chu sequences `zcSeqFull` and simplified odd-length sequences `zcSeq`, constant unit modulus (`norm_zcSeqFull`, `norm_zcSeq`), and $N_{\mathrm{ZC}}$-periodicity (`periodic_zcSeqFull`, `periodic_zcSeq`).
   - Ideal periodic autocorrelation `zcAutoCorr_eq_ite` ($R_{u,u}[\tau] = N_{\mathrm{ZC}} \delta_{N_{\mathrm{ZC}} \mid \tau}$), cross-correlation factorization `zcCrossCorr_eq_mul_sum`, constant cross-correlation magnitude `norm_zcCrossCorr` ($\lvert R_{u,v}[\tau] \rvert = \sqrt{N_{\mathrm{ZC}}}$ when $\gcd(\lvert u - v\rvert, N_{\mathrm{ZC}}) = 1$), and phase-offset shift reduction `zcSeqFull_eq_shift_mul`.
2. **Discrete Fourier Transform & Quadratic Gauss Sums** ([FourierGauss.lean](Papers/arxiv_2311_01035/FourierGauss.lean)):
   - DFT `zcDFT`, circular-shift reflection `zcDFT_neg_eq_sub`, inverse DFT reconstruction `zcIDFT_eq_zcSeq`, and time-scaling modulation identity `zcDFT_eq_zero_mul` ($X_u[k] = X_u[0] x_u^*[u^{-1} k]$).
   - Evaluation of quadratic Gauss sums via Legendre symbols (`gaussQuadSum_one_of_odd_prime`, `gaussQuadSum_eq_legendreSym_mul`), closed-form zero-frequency coefficient `zcDFT_zero_eq`, constant DFT magnitude `norm_zcDFT`, and repaired single-exponential modular formulas (`zcDFT_eq_exp_mod_four_mul_of_odd_inv`, `zcDFT_eq_exp_mod_four_mul`, `zcDFT_eq_exp_mod_four_one_of_odd_inv`, `zcDFT_eq_exp_mod_four_one`).
3. **Time-Continuous Chirp Signal & Dirichlet Kernel** ([ContinuousChirp.lean](Papers/arxiv_2311_01035/ContinuousChirp.lean)):
   - Periodic chirp signal `zcChirp`, unit modulus `norm_zcChirp`, discrete sampling identity `zcChirp_sample`, global continuity `continuous_zcChirp`, piecewise differentiability `hasDerivAt_zcChirp_Ioo`, non-differentiability at period multiples `not_differentiableAt_zcChirp_mul`, and instantaneous frequency excess over the sampling rate (`tendsto_zcChirp_instFreq_left_T`, `zcChirp_max_instFreq_gt`).
   - Normalized Dirichlet kernel `zcDirichletKernel`, exponential-sum representation `zcDirichletKernel_eq_sum_exp`, symmetries, and trigonometric closed forms (`zcDirichletKernel_intCast`, `zcDirichletKernel_of_not_intCast`).
4. **Low-Pass Continuous Signal & Continuous Correlations** ([ContinuousLowPass.lean](Papers/arxiv_2311_01035/ContinuousLowPass.lean)):
   - Band-limited OFDM Zadoff–Chu signal `zcLowPass`, circular-shift expansion `zcLowPass_eq_circularShift`, global smoothness (`continuous_zcLowPass`, `differentiable_zcLowPass`), Dirichlet-kernel interpolation `zcLowPass_eq_sum_dirichletKernel`, and discrete sample recovery `zcLowPass_sample`.
   - Explicit non-unimodularity witness (`exists_im_zcLowPass_gt_one`, `exists_norm_zcLowPass_ne_one` at $N_{\mathrm{ZC}} = 5, u = 4$) and unitary average power `integral_norm_sq_zcLowPass`.
   - Continuous correlation `zcLowPassCorr`, autocorrelation identity `zcLowPassAutoCorr_eq_dirichletKernel` ($R_{u,u}(\tau) = D_{N_{\mathrm{ZC}}}(\tau / T)$), discrete cross-correlation sampling `zcLowPassCrossCorr_sample`, constant sample-lag magnitude `norm_zcLowPassCrossCorr_sample`, and non-constancy of the continuous cross-correlation magnitude (`exists_norm_zcLowPassCrossCorr_ne` at $N_{\mathrm{ZC}} = 7, u = 1, v = 2$).
5. **Peak-Amplitude Logarithmic Bounds** ([PeakAmplitude.lean](Papers/arxiv_2311_01035/PeakAmplitude.lean)):
   - Midpoint extremum inequality `sum_abs_zcDirichletKernel_le_midpoint` showing $\sum_{n=0}^{N_{\mathrm{ZC}}-1} \lvert D_{N_{\mathrm{ZC}}}(z - n / N_{\mathrm{ZC}})\rvert$ is maximized at half-grid points.
   - Parabolic and sharpened reciprocal-sine bounds (`mul_one_sub_div_pi_le_sin`, `inv_sin_le_inv_mul_one_sub_div_pi_sub`), harmonic-number bound `sum_inv_sin_le_harmonic`, explicit non-asymptotic Euler–Mascheroni bound `norm_zcLowPass_le_log_eulerMascheroni` ($\lvert x_u^{(\mathrm{LP})}(t)\rvert \le \frac{2}{\pi}\ln N_{\mathrm{ZC}} + \frac{4}{\pi}\ln 2 + \frac{2}{\pi}\gamma$ for all odd $N_{\mathrm{ZC}}$), and asymptotic growth bound `isBigO_zcLowPass_log`.
6. **Source Discrepancies** (`## Formalization Notes` & [Errata.lean](Papers/arxiv_2311_01035/Errata.lean)):
   - Compiling counterexamples and repairs for two minor notation/representative-parity discrepancies in the source preprint.

## Source-to-Module Mapping

| Paper Section / Appendix | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| Section 2 & Appendix A (Claims 1–4) | General/simplified ZC sequences, periodicity, auto/cross-correlation, phase offset shift | [Discrete.lean](Papers/arxiv_2311_01035/Discrete.lean) |
| Section 3, Figure 1 & Appendix B (Claim 5, Propositions 1–3) | DFT scaling, quadratic Gauss sums, $X_u[0]$ formula, modular DFT evaluation | [FourierGauss.lean](Papers/arxiv_2311_01035/FourierGauss.lean) |
| Section 4 (Figure 2, Eq. (5)) & Appendix C.1 | Periodic chirp signal, regularity/frequency analysis, normalized Dirichlet kernel | [ContinuousChirp.lean](Papers/arxiv_2311_01035/ContinuousChirp.lean) |
| Section 4 (Figures 3–4) & Appendix C.2 | Low-pass OFDM ZC signal, unitary power, continuous auto/cross-correlation | [ContinuousLowPass.lean](Papers/arxiv_2311_01035/ContinuousLowPass.lean) |
| Section 4 (Figure 5) & Appendix C.1 | Dirichlet-kernel midpoint maximum, harmonic & Euler–Mascheroni peak bounds | [PeakAmplitude.lean](Papers/arxiv_2311_01035/PeakAmplitude.lean) |
| Section 2, Section 3 & Appendix A | Counterexamples for modular-inverse parity and omitted cross-correlation modulus bars | [Errata.lean](Papers/arxiv_2311_01035/Errata.lean) |
