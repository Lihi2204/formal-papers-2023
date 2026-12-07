# mmFlexible: Flexible Directional Frequency Multiplexing for Multi-user mmWave Networks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical models, algorithms, and
closed-form multi-beam synthesis theorems from **`arXiv:2301.10950v1`**.

## Formalization Notes

The notes below document minor boundary-case discrepancies encountered when formalizing the
compiled LaTeX source of **`arXiv:2301.10950v1`**. Both items concern half-integer tie-breaking
($n\sin(\theta_0) \in \mathbb{Z} + 1/2$) and modulo-$2\pi$ phase conventions; the main
multi-beam synthesis formulas and their global continuous $L^2$ line-fitting optimality hold
unconditionally.

### 1. Half-Integer Non-Uniqueness of the Wrapping Integer $k$ in Theorem 1

- **Source location**: `arXiv:2301.10950v1`, Appendix A.1, proof of Theorem 1 (`th:2beamcase`),
  `9_appendix.tex:350`.
- **Note**: The text states that $k = \mathrm{round}(n\sin(\theta_0))$ gives *"a unique
  solution for the integer constant $k$"* minimizing the line-fitting error, without excluding
  half-integers $n\sin(\theta_0) \in \mathbb{Z} + 1/2$. While the half-open interval
  $-\pi < 2\phi - 2\pi k \le \pi$ selects one deterministic tie-breaker (round-half-down, toward
  $-\infty$, whereas the opposite half-open interval $-\pi \le 2\phi - 2\pi k < \pi$ in
  `twoBeamStepSize_mem_Ico_iff` selects round-half-up, matching Mathlib's `round` and Eq. (34)),
  the underlying $L^2([-B/2, B/2])$ line-fitting error attains its global minimum at two distinct
  integers whenever $n\sin(\theta_0) \in \mathbb{Z} + 1/2$.
- **Lean counterexample**: `Papers.arxiv_2301_10950.twoBeamL2Error_min_not_unique_at_half_int`
  (`Papers/arxiv_2301_10950/TwoBeamClosedForm.lean`), showing at $n = 1$, $\theta_0 = \pi / 6$
  ($n\sin(\theta_0) = 1/2$) that both $(k = 0, \Phi = 0, \tau' = \frac{3}{4B})$ and
  $(k = 1, \Phi = \pi, \tau' = -\frac{3}{4B})$ achieve the exact same global minimum continuous
  $L^2$ error for every $B > 0$.
- **Formalized statement**: `Papers.arxiv_2301_10950.twoBeamL2Error_min_unique_of_not_half_int`
  establishes joint uniqueness of $(k, \Phi, \tau')$ whenever
  $\forall m \in \mathbb{Z},\; n\sin(\theta_0) + 1/2 \neq m$, while global optimality
  (`twoBeamL2Error_min`) holds unconditionally for all $\theta_0 \in \mathbb{R}$ and
  $n \in \mathbb{N}$.

### 2. Half-Integer Tie-Breaking and Modulo-$2\pi$ Phase Equality in the Symmetric Specialization of Corollary 1

- **Source location**: `arXiv:2301.10950v1`, Appendix A.2, discussion following Corollary 1
  (`cor:2beam`), `9_appendix.tex:454-478` (Eqs. (44)–(45)), compared with `eq:tau_derive`,
  `9_appendix.tex:364-365` (Eq. (34)).
- **Note**: Substituting $\alpha = 1/2$, $\theta_1 = -\theta_0$, $\theta_2 = \theta_0$ into
  Corollary 1 gives $k_2 = \mathrm{round}(-n\sin(\theta_0))$, $\Phi_n = k_2 \pi$, and
  $\tau_n = \frac{3}{2B}(n\sin(\theta_0) + k_2)$. The text then writes
  $k_2 = -\mathrm{round}(n\sin(\theta_0))$ and
  $-\mathrm{round}(n\sin(\theta_0))\pi = \mathrm{round}(n\sin(\theta_0))\pi$ to match Theorem 1:
  1. **Tie-breaking incompatibility at half-integers**: No rounding map $r : \mathbb{R} \to \mathbb{Z}$
     can simultaneously satisfy both the modulo identity of Eq. (34)
     ($\frac{3}{2B}(x - r(x)) + \frac{3}{4B} = (\frac{3}{2B}x + \frac{3}{4B}) \bmod \frac{3}{2B}$,
     forcing $r(1/2) = 1$ and $r(-1/2) = 0$) and odd symmetry $r(-x) = -r(x)$. At $n = 1$,
     $\theta_0 = \pi / 6$, the symmetric Corollary 1 delay is $+\frac{3}{4B}$ whereas Theorem 1's
     unshifted delay is $-\frac{3}{4B}$, and their complex phase weights $e^{j\Phi_n}$ are $1$ vs.
     $-1$.
  2. **Phase equality modulo $2\pi$**: Even away from half-integers,
     $-\mathrm{round}(n\sin(\theta_0))\pi$ and $\mathrm{round}(n\sin(\theta_0))\pi$ differ by
     $-2\,\mathrm{round}(n\sin(\theta_0))\pi$, so they agree modulo $2\pi$ (yielding equal complex
     weights $e^{j\Phi_n}$) rather than as equal real numbers whenever
     $\mathrm{round}(n\sin(\theta_0)) \neq 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2301_10950.not_exists_odd_round_compat_with_mod`
    (`Papers/arxiv_2301_10950/GeneralizedTwoBeam.lean`): proves that no $r : \mathbb{R} \to \mathbb{Z}$
    satisfies both the modulo identity of Eq. (34) and $r(-x) = -r(x)$.
  - `Papers.arxiv_2301_10950.genTwoBeam_symmetric_counterexample_half_int`
    (`Papers/arxiv_2301_10950/GeneralizedTwoBeam.lean`): concrete counterexample at $n = 1$,
    $\theta_0 = \pi / 6$ disproving both delay equality and complex-phasor equality without the
    non-half-integer guard.
  - `Papers.arxiv_2301_10950.genTwoBeamPhase_symmetric_real_ne_twoBeamRawPhase`
    (`Papers/arxiv_2301_10950/GeneralizedTwoBeam.lean`): concrete counterexample at $n = 1$,
    $\theta_0 = \pi / 2$ showing $-\pi \neq \pi$ in $\mathbb{R}$.
- **Amended statements**: Whenever $n\sin(\theta_0) \notin \mathbb{Z} + 1/2$,
  `Papers.arxiv_2301_10950.genTwoBeamDelay_symmetric` proves exact delay equality and
  `Papers.arxiv_2301_10950.exp_genTwoBeamPhase_symmetric_eq` proves equality of the complex
  phase weights $e^{j\Phi_n}$. Unconditionally (including at half-integer ties),
  `Papers.arxiv_2301_10950.genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error` proves that
  the symmetric Corollary 1 parameters achieve the exact same global minimum continuous
  $L^2([-B/2, B/2])$ line-fitting error as Theorem 1.

## Source & Attribution

- **Title**: *mmFlexible: Flexible Directional Frequency Multiplexing for Multi-user mmWave Networks*
- **Author(s)**: Ish Kumar Jain, Rohith Reddy Vennam, Raghav Subbaraman, Dinesh Bharadia
- **Copyright**: Copyright © 2023 Ish Kumar Jain, Rohith Reddy Vennam, Raghav Subbaraman, Dinesh Bharadia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.10950 (`arXiv:2301.10950v1`); arXiv eess.SY (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, derivations, theorems, and corollaries in **`arXiv:2301.10950v1`**
(Sections 2, 3, 4, and Appendix A) are formalized under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems or unproven hypotheses:

1. **Analog Array Architectures and Beamforming Gain (Sections 2 and 3.1)**:
   - Phased-array weights $w_{\mathrm{phase}}(n) = e^{j\Phi_n}$, true-time delay (TTD) array delays
     $\tau_n = n / B$ with linear-in-$N$ delay span $(N - 1) / B$, and half-wavelength uniform
     linear array steering vectors $V(n, \theta) = e^{-j n \pi \sin(\theta)}$.
   - Delay-phased array (DPA) linear frequency-phase response $h(n, f) = \Phi_n + 2\pi f \tau_n$,
     complex frequency weights, linear frequency-space locus in $(f, \sin\theta)$-space, and array
     beamforming gain $G(f, \theta) = \sum_{n=0}^{N-1} e^{j(\Phi_n + 2\pi f \tau_n)} e^{-j n \pi \sin(\theta)}$.
   - Triangle-inequality bound $\|G(f, \theta)\| \le N$, constructive phase-matching condition for
     achieving $\|G(f, \theta)\| = N$, phased-array and TTD-rainbow specializations, and invariance
     of $\|G(f, \theta)\|$ under uniform causal delay shifts across all antennas.

2. **2D FSDA Transform, Least-Squares Estimation, and Quantization (Section 4.3)**:
   - Forward 2D transform $\mathbf{G} = \mathbf{U}\mathbf{W}\mathbf{V}$, binary desired
     frequency-space gain matrix $\mathbf{G}_{\mathrm{desired}}$, and pseudoinverse estimator
     $\hat{\mathbf{W}} = \mathbf{U}^\dagger \mathbf{G}_{\mathrm{desired}} \mathbf{V}^\dagger$.
   - Exact recovery $\mathbf{U}^\dagger (\mathbf{U}\mathbf{W}\mathbf{V})\mathbf{V}^\dagger = \mathbf{W}$
     under $\mathbf{U}^\dagger \mathbf{U} = \mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^\dagger = \mathbf{I}_N$.
   - Exact Pythagorean Frobenius-norm decomposition on Mathlib's `Matrix.Norms.Frobenius` and
     canonical Moore-Penrose pseudoinverse `Matrix.pinv`
     (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`):
     $\|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\mathbf{W}\mathbf{V}\|_F^2 =
     \|\mathbf{G}_{\mathrm{desired}} - \mathbf{U}\hat{\mathbf{W}}\mathbf{V}\|_F^2 +
     \|\mathbf{U}(\mathbf{W} - \hat{\mathbf{W}})\mathbf{V}\|_F^2$ under
     $\mathbf{U}^\dagger \mathbf{U} = \mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^\dagger = \mathbf{I}_N$,
     specializing to $\|\mathbf{W} - \hat{\mathbf{W}}\|_F^2$ with $\hat{\mathbf{W}} =
     \mathbf{U}^H \mathbf{G}_{\mathrm{desired}} \mathbf{V}^H$ when $\mathbf{U}^H\mathbf{U} =
     \mathbf{I}_K$ and $\mathbf{V}\mathbf{V}^H = \mathbf{I}_N$, instantiated concretely on the
     normalized DFT transform matrix and uniform linear array steering matrix.
   - Single-tap time-antenna weight matrix $\mathbf{W}(k, n) = e^{j\Phi_n}\delta_{k, k_n}$, exact
     link between the forward transform of a single-tap matrix and `dpaBeamformingGain`, peak
     magnitude maximization at the active tap, and uniform $b$-bit phase and delay quantization on
     $[0, R)$ with step $R / 2^b$ ($0.1\text{ ns}$ step for $6$-bit delay over $6.4\text{ ns}$).

3. **Closed-Form Two-Beam and Generalized $D$-Beam Synthesis (Sections 3.2, 4.2, and Appendix A)**:
   - **Theorem 1 (`th:2beamcase`)**: Closed-form symmetric two-beam delay
     $\tau_n = \left(\frac{3}{2B}n\sin(\theta_0) + \frac{3}{4B}\right) \bmod \frac{3}{2B}$ and
     phase $\Phi_n = \mathrm{round}(n\sin(\theta_0))\pi \bmod 2\pi$, derived both from the discrete
     least-squares normal equations $x = (A^T A)^{-1} A^T b$ on the symmetric grid
     $m \in \{-H, \dots, H\}$ ($M = 2H$) as $H \to \infty$ and as the joint global minimizer of the
     continuous Lebesgue interval-integral $L^2([-B/2, B/2])$ line-fitting error over all
     $(\Phi, \tau') \in \mathbb{R}^2$ and all phase-wrapping integers $k \in \mathbb{Z}$.
   - **Delay Range Analysis (Section 3.2)**: Proof that $\tau_n \in [0, \frac{3}{2B})$ for all
     antennas $n$ independent of array size $N$ ($3.75\text{ ns}$ at $B = 400\text{ MHz}$), strictly
     smaller than the TTD array delay range $(N - 1) / B$ for all $N \ge 3$, and generalized bound
     $|\tau_n| \le \frac{3(D - 1)}{4B}$ (causal range $[0, \frac{3(D - 1)}{2B}]$) for arbitrary
     $D$ beams via Abel summation by parts.
   - **Theorem 2 (`th:generalized`)**: Generalized $D$-beam closed-form phase
     $\Phi_n = \sum_{d=1}^D \alpha_d(\phi_d + 2 k_d \pi)$ and delay
     $\tau_n = \sum_{d=1}^D \frac{3}{\pi B}(\phi_d + 2\pi k_d)\alpha_d\left(\sum_{\ell=1}^d 2\alpha_\ell - \alpha_d - 1\right)$
     with recursive wrapping integers $k_d$, consecutive inter-beam phase-jump bound
     $|(\phi_{d+1} + 2\pi k_{d+1}) - (\phi_d + 2\pi k_d)| \le \pi$, continuous
     $L^2([-B/2, B/2])$ optimality and uniqueness, and asymptotic $M = 2H \to \infty$
     normal-equation limit derivations on `freqGridMatrix`.
   - **Corollary 1 (`cor:2beam`)**: Specialization of Theorem 2 to $D = 2$ beams with directions
     $\theta_1, \theta_2$ and bandwidth fractions $\alpha, 1 - \alpha$, and its reduction to
     Theorem 1 in the symmetric equal-bandwidth case $\alpha = 1/2$, $\theta_1 = -\theta_0$,
     $\theta_2 = \theta_0$ (including unconditional $L^2$ optimality at half-integer ties; see
     `## Formalization Notes` for half-integer tie-breaking and modulo-$2\pi$ notes).

Empirical 28 GHz testbed channel-trace emulations and MAC-scheduler simulation plots in Section 5
are experimental evaluations and are not part of the formal mathematical development.

## Section-to-Module Mapping

| Paper Section / Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec:motivation`), Eqs. (1)–(2) | `Papers.arxiv_2301_10950.ArrayModel` | `phasedArrayWeight`, `ttdDelay`, `ttdDelayRange`, `ttdDelayRange_eq`, `dpaBeamformingGain_phasedArray_freq_indep`, `dpaBeamformingGain_ttd_coherent_on_rainbow` |
| Section 3.1 (`sec:design`), Eqs. (3)–(4) | `Papers.arxiv_2301_10950.ArrayModel` | `steeringVector`, `dpaLinearPhase`, `dpaFreqWeight`, `dpaBeamformingGain`, `dpaFourierPhaseMatch_iff_sin_eq`, `norm_dpaBeamformingGain_le`, `norm_dpaBeamformingGain_add_const_delay` |
| Section 3.2 (`sec:design`) | `Papers.arxiv_2301_10950.TwoBeamClosedForm`, `Papers.arxiv_2301_10950.GeneralizedMultibeam` | `twoBeamDelay_mem_Ico`, `twoBeamDelay_lt_ttdDelayRange`, `twoBeamDelay_bound_400MHz_ns`, `abs_generalizedDelay_le`, `generalizedCausalDelay_mem_Icc` |
| Section 4.2 (`sec:design_software`), Eqs. (5)–(6) | `Papers.arxiv_2301_10950.TwoBeamClosedForm` | `twoBeamDelay`, `twoBeamPhase` |
| Section 4.3 (`sec:design-est`), Eqs. (7)–(10) | `Papers.arxiv_2301_10950.FsdaTransform` | `fsdaForwardTransform`, `fsdaInverseTransform`, `frobenius_norm_sq_sub_fsdaForwardTransform_eq`, `normalizedDftMatrix`, `normalizedSteeringMatrix`, `fsda_dft_steering_leastSquares_decomp`, `singleTapWeightMatrix`, `uniformQuantize` |
| Appendix A.1 (`app:proof`, `th:2beamcase`), Eqs. (11)–(34) | `Papers.arxiv_2301_10950.TwoBeamClosedForm`, `Papers.arxiv_2301_10950.FrequencyGrid` | `twoBeam_exact_linear_match_iff`, `twoBeamDelay_eq_unshifted_add`, `twoBeamL2Error_min`, `twoBeamL2Error_min_not_unique_at_half_int`, `freqGridMatrix`, `freqGridMatrix_gram_inv_eq`, `twoBeamNormalSol`, `twoBeamDiscreteLeastSquares_decomp`, `tendsto_twoBeamNormalSol_zero`, `twoBeamNormalSol_delay_eq` |
| Appendix A.2 (`th:generalized`), Eqs. (35)–(38), (46)–(50) | `Papers.arxiv_2301_10950.GeneralizedMultibeam`, `Papers.arxiv_2301_10950.DiscreteGridLimit` | `beamWrapInt`, `wrappedBeamPhase`, `abs_wrappedBeamPhase_sub_le_pi`, `generalizedPhase`, `generalizedDelay`, `generalizedL2Error_min`, `generalizedNormalSol`, `tendsto_generalizedNormalSol_phase`, `tendsto_generalizedNormalSol_delay` |
| Appendix A.2 (`cor:2beam`), Eqs. (39)–(45) | `Papers.arxiv_2301_10950.GeneralizedTwoBeam` | `genTwoBeamWrapInt`, `genTwoBeamPhase`, `genTwoBeamDelay`, `generalizedPhase_two_eq`, `generalizedDelay_two_eq`, `genTwoBeamDelay_symmetric`, `genTwoBeam_symmetric_generalizedL2Error_eq_twoBeamL2Error`, `not_exists_odd_round_compat_with_mod` |
