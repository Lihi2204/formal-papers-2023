# Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks

## Formalization Notes

The following minor equation discrepancies and omitted terms were identified in the compiled
source (`access.tex`, `arXiv:2305.04615v1`) while formalizing the analytical derivations:

1. **Missing radial factor in Lemma 1 PDF (`access.tex` Eq. 16, line 343)**:
   `access.tex` writes
   `f_{R_{x_s^i 0}}(r_{s,i}) = 2π λ_{s,i}(r_{s,i}) exp(-∫_0^{r_{s,i}} 2π x λ_{s,i}(x) dx)`.
   Differentiating Eq. (15) with respect to `r_{s,i}` produces an additional factor `r_{s,i}`:
   `2π r_{s,i} λ_{s,i}(r_{s,i}) exp(-∫_0^{r_{s,i}} 2π x λ_{s,i}(x) dx)`.
   Formalized and proved via the fundamental theorem of calculus in
   `Papers.arxiv_2305_04615.hasDerivAt_pppContactCdf`, with compiling counterexample
   `Papers.arxiv_2305_04615.erratum_lemma1_pdf_counterexample`
   (`Papers/arxiv-2305.04615/ContactDistance.lean`).

2. **Notation typo in Lemma 2 PDF (`access.tex` Eq. 18, line 365)**:
   The second branch of `f_{R_{x_m 0}}(r_m)` prints `(2r/ξ)^{ϱ-2}` with `r` instead of `r_m`
   and writes `e{...}` rather than `exp(...)` (so the fraction is printed inline rather than as
   the exponential argument). Differentiating the second branch of Eq. (17) gives
   `2π λ_m r_m (2 r_m / ξ)^{ϱ - 2} exp(2π λ_m ξ^2 (1 - (2 r_m / ξ)^ϱ) / (ϱ (4 - π λ_m ξ^2)))`,
   proved in `Papers.arxiv_2305_04615.hasDerivAt_mhcppContactCdf_right`
   (`Papers/arxiv-2305.04615/ContactDistance.lean`).

3. **Omitted digital-SIC RSI factor in Appendix D-B (`access.tex` Appendix D-B, line 667)**:
   In Eq. (11) (`access.tex` line 294), backhaul ADC quantization noise equals
   `δ_q (G_b + η_dig η P_s / K + I_{m,b} + I_{s,b} + σ_n^2 N_R^s)`, whereas the threshold
   scaling `G_b` in Appendix D-B (line 667) uses the access-style multiplier `(1 + δ_q)` on
   `I + σ_n^2 N_R^s + η P_s / K` and omits the additional `δ_q (η_dig - 1) η P_s / K` term.
   The repaired equivalence is proved in `Papers.arxiv_2305_04615.backhaulSinr_gt_iff_threshold`
   and a compiling counterexample showing where the simplified threshold holds while
   `backhaulSinr ≤ τ` is proved in `Papers.arxiv_2305_04615.erratum_backhaul_quant_rsi_counterexample`
   (`Papers/arxiv-2305.04615/CoverageAndCapacity.lean`).

## Source & Attribution

- **Title**: *Performance Analysis of In-Band-Full-Duplex Multi-Cell Wideband IAB Networks*
- **Author(s)**: Junkai Zhang, Tharmalingam Ratnarajah
- **Copyright**: Copyright © 2023 Junkai Zhang, Tharmalingam Ratnarajah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04615 (`arXiv:2305.04615v1`); DOI: https://doi.org/10.1109/ACCESS.2024.3382719; in IEEE Access, vol. 12, pp. 47024-47040, April 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository formalizes the analytical definitions, algebraic identities, distribution laws,
stochastic-geometry contact distance and PGFL formulas, association probabilities, SINR coverage,
capacity with outage, and ergodic capacity derivations of `arXiv:2305.04615v1` (`access.tex`) in
Lean 4 (`v4.36.0`), **strictly under standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). Simulation plots and Monte Carlo numerical figures in Section VI are empirical
experiments and are outside the theorem scope.

## Module Map

- `Papers/arxiv-2305.04615.lean`: top-level umbrella importing all modules below.
- `Papers/arxiv-2305.04615/SystemModel.lean`: Section II–IV spatial MHCPP retention (Eq. 1),
  two-state blockage (Eq. 2), lognormal shadowing law & mean (`TauCeti.Probability.logNormalMeasure`),
  subarray hybrid zero-forcing precoding Frobenius norm (Remark 1), ADC quantization noise, and
  OFDM effective SINR (Assumption 1, Eq. 14).
- `Papers/arxiv-2305.04615/CompositeGL.lean`: Appendix A composite Gamma–Lognormal law
  (`gammaMeasure` × `logNormalMeasure`), exact expectation and Laplace transform, Gauss–Hermite
  quadrature approximations (`TauCeti.lowerIncompleteGamma`), and incomplete-gamma finite series
  expansion (Appendix D Eq. 31 step `(b)`).
- `Papers/arxiv-2305.04615/BeamformingGain.lean`: Section II-C.3 quantized UPA steering vectors
  and Proposition 1 multinomial inter-cell beamforming gain distribution with sidelobe gains
  (Eqs. 9–10).
- `Papers/arxiv-2305.04615/ContactDistance.lean`: Lemma 1 PPP radial contact distance via
  polar coordinates and `IsPoissonRandomMeasure.voidProb_eq` (Eqs. 15–16), Lemma 2 piecewise
  MHCPP contact distance CDF/PDF continuity & derivative (Eqs. 17–18), and Appendix C Lemma 3
  conditional Palm thinning probability (Eq. 30).
- `Papers/arxiv-2305.04615/Association.lean`: Appendix B biased mean received power equivalence
  and Propositions 2–4 association probabilities and conditional serving distance PDFs (Eqs. 19–22).
- `Papers/arxiv-2305.04615/CoverageAndCapacity.lean`: Theorems 1–3 (SINR coverage, capacity with
  outage, ergodic capacity), exact access and backhaul SINR threshold reductions, PPP PGFL Laplace
  functional (`IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`), Gauss–Hermite interference
  Laplace formulas (Eqs. 33–35), Appendix E Frullani integral identity (Eq. 36), Table II domain
  non-vacuity check, and compiling formalization note counterexample.
- `## Formalization Notes`: statement discrepancies between `arXiv:2305.04615v1`
  equations and their rigorous counterparts.
