# Formalization of *Kirchhoff Meets Johnson: In Pursuit of Unconditionally Secure Communication*

## Source & Attribution

- **Title**: *Kirchhoff Meets Johnson: In Pursuit of Unconditionally Secure Communication*
- **Author(s)**: Ertugrul Basar
- **Copyright**: Copyright © 2023 Ertugrul Basar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02042 (`arXiv:2312.02042v3`); DOI: https://doi.org/10.1002/eng2.12958; Wiley Engineering Reports, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical models, circuit noise derivations, statistical estimators, information-theoretic secrecy proofs, bit-error-rate exponential decay bounds, cryptographic protocols, and quantum key distribution calculations in `arXiv:2312.02042v3` (Sections II–VII and Figures 1–8). Every theorem is proved unconditionally under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`), with all paper-specific definitions, lemmas, theorems, and instances placed inside `namespace Papers.arxiv_2312_02042`.

## Section-to-Module Mapping

| Paper Section & Figures | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections II & III.A–III.B, Fig. 1 (`KLJN.pdf`) | [`Papers/arxiv_2312_02042/KLJNCircuit.lean`](Papers/arxiv_2312_02042/KLJNCircuit.lean) | `KLJNCircuit`, wire voltage PSD $S_v(f) = 4kT R_A R_B / (R_A + R_B)$, closed-form variances $\sigma_{00}^2 < \sigma_{01}^2 = \sigma_{10}^2 < \sigma_{11}^2$, $\alpha = 10$ benchmark (`20/11` and `10`), Kirchhoff Gaussian laws for $(V_{\mathrm{wire}}, I_{\mathrm{wire}})$, vanishing cross-covariance, joint $(V_{\mathrm{wire}}, I_{\mathrm{wire}})$ distribution equality on `01`/`10`, zero conditional mutual information for passive observers, and Fig. 1 trace verification |
| Section III.C, Fig. 2 (`Thresholds.pdf`) | [`Papers/arxiv_2312_02042/KLJNDetection.lean`](Papers/arxiv_2312_02042/KLJNDetection.lean) | Nyquist sampling trade-off $N R_b = 2 \Delta f$, unbiasedness and $2v^2/N$ variance of $\hat{\sigma}^2 = N^{-1} \sum_{k=1}^N x_k^2$, Chebyshev and sub-gamma exponential tail bounds, `KLJNThresholds`, exponential decay $P_b \le 2\exp(-rN)$ of KLJN bit error probability, proximity of $00 \leftrightarrow 01/10$ error boundary, and current-sample variance opposite ordering and ratio duality |
| Section IV, Figs. 3–5 (`OTP.pdf`, `THREE_PASS.pdf`, `Key_generation.pdf`) | [`Papers/arxiv_2312_02042/ClassicalCrypto.lean`](Papers/arxiv_2312_02042/ClassicalCrypto.lean) | One-time pad XOR involution and Fig. 3 example, Shannon's perfect secrecy theorem (uniform ciphertext marginal, independence, zero mutual information) and key-cardinality lower bound $\lvert\mathcal{M}\rvert \le \lvert\mathcal{K}\rvert$, Shamir's three-pass protocol with $(\mathbb{Z}/p\mathbb{Z})^\times$ modular exponentiation and XOR vulnerability, Diffie–Hellman–Merkle key agreement, reciprocal-channel key generation ($K_a = s_a s_b h_{ba} = s_b s_a h_{ab} = K_b$), and artificial noise null-space beamforming |
| Section V, Fig. 6 (`QKD_New.pdf`) | [`Papers/arxiv_2312_02042/QuantumKeyDistribution.lean`](Papers/arxiv_2312_02042/QuantumKeyDistribution.lean) | Rectilinear and diagonal qubit polarization bases on $\mathbb{C}^2$, Born-rule transition probabilities ($1$, $0$, $1/2$), BB84 sifting and verification of Fig. 6's 14-photon key (`110010010`), intercept–resend attack conditional QBER $= 1/4$ and eavesdropper accuracy $= 3/4$, B92 and SARG04 unambiguous discrimination protocols, and Poisson photon statistics $1 - e^{-\alpha}(1+\alpha) > 0$ for PNS attacks |
| Section VI | [`Papers/arxiv_2312_02042/KLJNSecurity.lean`](Papers/arxiv_2312_02042/KLJNSecurity.lean) | Generalized 4-resistor KLJN (`KLJNGeneralizedCircuit`) voltage-variance matching $\frac{1}{R_{A,0}} + \frac{1}{R_{B,1}} = \frac{1}{R_{A,1}} + \frac{1}{R_{B,0}}$ and passive current-variance vulnerability, resistive wire (`KLJNResistiveWireCircuit`) end-to-end Gaussian variance asymmetry $4kT \frac{R_w(R_A - R_B)}{R_A + R_w + R_B}\Delta f$, and KCL active current-injection detection |
| Section VII, Fig. 8 (`TherMod.pdf`) | [`Papers/arxiv_2312_02042/ThermalNoiseModulation.lean`](Papers/arxiv_2312_02042/ThermalNoiseModulation.lean) | Wireless `TherModLink` complex baseband variances $\tilde{\sigma}_0^2 < \tilde{\sigma}_1^2$, unbiased baseband sample variance, exponential decay of bit error probability for both legitimate receiver and passive eavesdropper, and full-duplex wireless noise loop modulation secrecy and self-interference cancellation |
| Umbrella Export | [`Papers/arxiv_2312_02042.lean`](Papers/arxiv_2312_02042/) | Re-exports all six formalized modules under `Papers.arxiv_2312_02042` |
