# Quantum Secure Protocols for Multiparty Computations (`arXiv:2312.16318`)

## Source & Attribution

- **Title**: *Quantum Secure Protocols for Multiparty Computations*
- **Author(s)**: Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Pantelimon Stanica
- **Copyright**: Copyright © 2023 Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Pantelimon Stanica (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.16318 (`arXiv:2312.16318`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the protocols, correctness proofs, security theorems, toy example, and complexity bounds of *Quantum Secure Protocols for Multiparty Computations* (`arXiv:2312.16318`) in Lean 4 under `namespace Papers.arxiv_2312_16318`, with zero `sorry`s and relying exclusively on standard Lean axioms:

- **Section 2.1 (`QuantumOTP.lean`)**: Quantum One-Time Pad (`qOTP`, $Z^b X^a$) exact correctness and entanglement-resistant perfect secrecy (built directly on `CslibFrontier.Crypto.Protocols.Quantum.OneTimePad` and `CslibFrontier.Foundations.Quantum.PauliTwirl`), MSB-first binary encoding of `ZMod p`, computational-basis measurement recovery, BB84 decoy states, and lossless decoy-state insertion/removal.
- **Section 3 (`QOLE.lean`)**: Quantum Oblivious Linear Evaluation (`qOLE`) algebraic and end-to-end quantum correctness, bit-exact verification of the Section 3.1 Toy Example over $\mathbb{Z}/8\mathbb{Z}$, Section 3.2.1 external-attack analysis (including a counterexample and exact unitary repair for the entangled-attack identity at `main.tex:229`, plus Born-rule $1 - (3/4)^\delta \to 1$ intercept-and-resend detection), Section 3.2.2 3-party semi-honest MPC formalization (`Cslib.Crypto.Protocols.MPC.Protocol`) establishing `PerfectSemiHonestPrivateLe 1`, `semiHonestAdvantage = 0`, and **Theorems 1–3**, and Section 3.3 payload qubit complexity ($7k$).
- **Section 4 (`QMPSI.lean`, `QMPSISecurity.lean`)**: Quantum Multiparty Private Set Intersection (`qMPSI`), exact Lagrange interpolation recovery and completeness for all $m \ge 2$, exact 2-party soundness ($m = 2$), a counterexample to the literal deterministic soundness claim (`main.tex:316-319`) for $m \ge 3$ paired with sharp probabilistic false-positive bounds ($\le 1/(p - 1)$ pointwise and $\le n/(p - 1)$ overall), **Theorem 4** ($A_1$ privacy), **Theorem 6** ($TP$ privacy), Section 4.3 complexity ($(m - 1)(3n + 1)$ calls to `qOLE` and $7(m - 1)(3n + 1)k$ payload qubits), and a **refutation of Theorem 5** (collusion resistance, `main.tex:330-337`) under all standing hypotheses.

Because Theorem 5 is refuted under all standing hypotheses of the paper (see [Refuted Key Results](#refuted-key-results) below), this package proves all sound results of the paper and commits verified disproofs of Theorem 5 rather than claiming a proof of Theorem 5.

## Refuted Key Results

- **Theorem 5 (`main.tex:330-337`, `arXiv:2312.16318`)** (*"$\mathsf{qMPSI}$ protocol is collusion resistant provided $A_1$ and $TP$ are non-collusive parties."*): Refuted under all standing hypotheses (non-vacuity witnessed by `Papers.arxiv_2312_16318.qMpsi_standing_hypotheses_nonvacuous` for both $m = 3$ and $m = 4$) by five public disproof theorems under standard Lean axioms (`Papers.arxiv_2312_16318.theorem_5_refuted_interior_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m4`, `Papers.arxiv_2312_16318.theorem_5_refuted_a1_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m3`, and `Papers.arxiv_2312_16318.theorem_5_refuted_last_party_division_attack`).

Specifically, keeping both $A_1$ and $TP$ strictly non-collusive: (1) for any $m \ge 4$ and interior victim $A_{k+1}$ ($2 \le k < m - 1$), `{A_k, A_{k+2}}` interpolates $D = P_{k+2} - P_k = P'_{A_{k+2}} r_{k+1} + P'_{A_{k+1}} r_k$ from its legitimate `qOLE` chain outputs and recovers $S_{A_{k+1}} \cap S_{A_{k+2}}$ deterministically with advantage $1$ even when $\bigcap_j S_{A_j} = \emptyset$ (`Papers.arxiv_2312_16318.theorem_5_refuted_interior_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m4`); (2) for any $m \ge 3$, `{A_2, …, A_m}` subtracts $\sum_{j=3}^m P'_{A_j} r_{j-1}$ from $A_2$'s interpolated $P_\cap$ to obtain $H = P'_{A_1} + P'_{A_2} r_1$, recovering $S_{A_1} \cap S_{A_2}$ with advantage $1$ (`Papers.arxiv_2312_16318.theorem_5_refuted_a1_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m3`); and (3) for any $m \ge 3$ (requiring zero collusion when $m = 3$, using only $A_2$'s view), `{A_2, A_{m-1}}` divides $P_\cap - P_{m-1} = P'_{A_m} r_{m-1} - u_{A_1}$ by $r_{m-1}$ (whenever $\deg r_{m-1} = n \ge \deg u_{A_1}$), obtaining $q = P'_{A_m} - c$ for a single scalar $c \in \mathbb{Z}/p\mathbb{Z}$, which is constant on $S_{A_m}$ and identifies all elements of $S_{A_m}$ once any common element $s_0 \in S_{A_m}$ is known (`Papers.arxiv_2312_16318.theorem_5_refuted_last_party_division_attack`).

Downstream results not formalized (depend on refuted Theorem 5): None (Theorem 6 and Section 4.3 are logically independent of Theorem 5 and are formalized in full).

## Formalization Notes

During formalization of `arXiv:2312.16318`, three mathematical claims in `main.tex` were found to require correction or refutation under the paper's standing hypotheses, alongside two minor parameter clarifications:

1. **Entangled-measurement attack Case II (`main.tex:229`, Section 3.2.1 — counterexample and sharp repair)**:
   For the entangled-measure probe $U_E |x\rangle |0\rangle = |x\rangle |f(x)\rangle$ acting on a Hadamard-basis decoy state $|+\rangle$ or $|-\rangle$, `main.tex:229` writes $U_E |\pm\rangle |0\rangle = \frac{1}{\sqrt{2}} |\pm\rangle \otimes \frac{|f(0)\rangle \pm |f(1)\rangle}{\sqrt{2}}$, omitting the orthogonal opposite-sign branch $\frac{1}{\sqrt{2}} |\mp\rangle \otimes \frac{|f(0)\rangle \mp |f(1)\rangle}{\sqrt{2}}$. Whenever $f(0) \neq f(1)$, the printed right-hand side has norm $1/\sqrt{2} \neq 1$ and disagrees with the unitary action (`Papers.arxiv_2312_16318.entangled_attack_case2_literal_counterexample`). The exact unitary identities are proved in `entangled_attack_case2_plus` and `entangled_attack_case2_minus`, and the exact $1/2$ Hadamard-basis disturbance probability is derived from them in `entangled_attack_hadamard_detection_prob_half`, preserving the paper's security conclusion.

2. **Deterministic soundness claim for `qMPSI` (`main.tex:316-319`, Section 4.1 — counterexample and probabilistic repair)**:
   Section 4.1 asserts deterministically that $P_\cap(x) = 0 \implies \forall j,\, P_{A_j}(x) = 0$ because each mask $r_{A_j}, r_j \in \mathcal{S}$ has no roots in $Z = \bigcup_j S_{A_j}$. For $m = 2$ parties this holds deterministically on $x \in S_{A_2}$ (`Papers.arxiv_2312_16318.qMpsi_soundness_two_party`), because $P_{A_2}(x) = 0$ leaves a single term $P_{A_1}(x) r_{A_1}(x) = 0$. For $m \ge 3$, however, two or more nonzero masked terms in $\mathbb{Z}/p\mathbb{Z}$ can cancel to zero even when $x \notin \bigcap_j S_{A_j}$; `Papers.arxiv_2312_16318.qMpsi_deterministic_soundness_counterexample` constructs an explicit valid run over $\mathbb{Z}/7\mathbb{Z}$ with $m = 3, n = 1$ and exact degree-$1$ masks in $\mathcal{S}$ producing a false positive. When any non-containing party $A_k$ ($x \notin S_{A_k}$) samples its mask $r_{A_k}$ uniformly from $\mathcal{S}$, the free scaling action of $(\mathbb{Z}/p\mathbb{Z})^\times$ on $\mathcal{S}$ yields sharp probabilistic soundness: the false-positive probability is at most $1/(p - 1)$ per candidate (`qMpsi_false_positive_prob_le_pointwise`, `qMpsi_false_positive_ratio_le`) and at most $n/(p - 1)$ over all $n$ elements of $S_{A_2}$ (`qMpsi_false_positive_prob_le_union`).

3. **Collusion resistance of `qMPSI` (`main.tex:330-337`, Theorem 5 — refuted)**:
   As detailed in [Refuted Key Results](#refuted-key-results), the additive chain structure $P_k = P'_{A_1} + u_{A_1} + \sum_{j=2}^k P'_{A_j} r_{j-1}$ exposes individual parties' masked polynomials to colluding subsets that omit both $A_1$ and $TP$ (and to $A_2$ alone for $m = 3$ via Euclidean division by $r_2$). All standing hypotheses are jointly inhabited (`Papers.arxiv_2312_16318.qMpsi_standing_hypotheses_nonvacuous`), and the refutations are proved under standard Lean axioms in `Papers.arxiv_2312_16318.theorem_5_refuted_interior_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m4`, `Papers.arxiv_2312_16318.theorem_5_refuted_a1_attack`, `Papers.arxiv_2312_16318.theorem_5_refuted_no_simulator_m3`, and `Papers.arxiv_2312_16318.theorem_5_refuted_last_party_division_attack`.

4. **Parameter clarifications (non-contradictory)**:
   - **Independent `qOTP` keys in `qOLE` Theorem 3**: Section 3.2.2 (`theorem_3_qole_tp_privacy`) requires independent one-time pad keys for $|l\rangle$ and $|V\rangle$ so that their two-register ciphertext is maximally mixed; the Section 3.1 Toy Example illustrates a single 12-bit key $K_{AB}$ whose first 6 bits encrypt $|l\rangle$ and full 12 bits encrypt $|V\rangle$. We formalize both: exact bit-for-bit verification of the Toy Example in `toy_example_verification` and independent-key two-register secrecy in `qotp_two_register_perfect_secrecy` / `theorem_3_qole_tp_privacy`.
   - **Degree of the shared mask $u$ in `qMPSI` Theorems 4 and 6**: `main.tex:297` leaves the degree of $u$ unspecified; sampling $u$ uniformly over polynomials of degree $\le 3n$ induces a uniform distribution on evaluation vectors $(u(\alpha_i))_{i=1}^{3n+1}$ via Lagrange interpolation (`evalPolyEquiv`), giving exact information-theoretic secrecy in `theorem_4_qMpsi_a1_privacy` and `theorem_6_qMpsi_tp_privacy`. In Theorem 6's proof (`main.tex:342`), intercepting both $R$ and $R' = R - u_{A_1}$ does expose $R - R' = u_{A_1}$ (`qMpsi_tp_intercept_diff_eq_u1`), yet $u$ alone still renders $(R, R')$ completely independent of every party's private set.

## Theorem Map

| Paper Claim (`main.tex`) | Status | Lean Declaration (`Papers.arxiv_2312_16318.*`) |
| --- | --- | --- |
| Sec. 2.1: `qOTP` correctness & secrecy (`main.tex:105-120`) | Proved | `qotpDec_qotpEnc`, `qotp_perfect_secrecy`, `qotp_perfect_secrecy_with_ref` |
| Sec. 3: `qOLE` correctness (`main.tex:137-166`) | Proved | `qole_correctness`, `qole_quantum_correctness`, `qoleProtocol_correct` |
| Sec. 3.1: Toy Example over $\mathbb{Z}/8\mathbb{Z}$ (`main.tex:169-199`) | Proved | `toy_example_verification` |
| Sec. 3.2.1: Entangled attack Case I (`main.tex:225-226`) | Proved | `entangled_attack_case1_zero`, `entangled_attack_case1_one` |
| Sec. 3.2.1: Entangled attack Case II (`main.tex:229`) | Repaired (Case 1) | `entangled_attack_case2_literal_counterexample`, `entangled_attack_case2_plus`, `entangled_attack_case2_minus`, `entangled_attack_hadamard_detection_prob_half` |
| Sec. 3.2.1: Intercept-and-resend $1 - (3/4)^\delta \to 1$ (`main.tex:216-218`) | Proved | `interceptResend_single_pass_prob`, `interceptResend_detection_prob_tendsto_one` |
| Sec. 3.2.2: Semi-honest 3-party MPC privacy | Proved | `qoleProtocol_perfectSemiHonestPrivateLe_one`, `qoleProtocol_semiHonestAdvantage_zero` |
| **Theorem 1** (`main.tex:241-245`): Alice privacy in `qOLE` | Proved | `theorem_1_qole_alice_privacy` |
| **Theorem 2** (`main.tex:246-251`): Bob privacy in `qOLE` | Proved | `theorem_2_qole_bob_privacy` |
| **Theorem 3** (`main.tex:253-257`): $TP$ privacy in `qOLE` | Proved | `theorem_3_qole_tp_privacy` |
| Sec. 3.3: `qOLE` qubit complexity (`main.tex:261-263`) | Proved | `qolePayloadQubits_eq` |
| Sec. 4.1: `qMPSI` recovery & completeness (`main.tex:303-315`) | Proved | `QMPSIRun.a2InterpolatedPoly_eq_intersectionPoly`, `qMpsi_completeness` |
| Sec. 4.1: `qMPSI` soundness ($m = 2$, $m \ge 3$) (`main.tex:316-319`) | Repaired (Case 1) | `qMpsi_soundness_two_party`, `qMpsi_deterministic_soundness_counterexample`, `qMpsi_false_positive_prob_le_pointwise`, `qMpsi_false_positive_prob_le_union` |
| **Theorem 4** (`main.tex:323-329`): $A_1$ privacy in `qMPSI` | Proved | `theorem_4_qMpsi_a1_privacy` |
| **Theorem 5** (`main.tex:330-337`): `qMPSI` collusion resistance | **Refuted (Case 2)** | `qMpsi_standing_hypotheses_nonvacuous`, `theorem_5_refuted_interior_attack`, `theorem_5_refuted_no_simulator_m4`, `theorem_5_refuted_a1_attack`, `theorem_5_refuted_no_simulator_m3`, `theorem_5_refuted_last_party_division_attack` |
| **Theorem 6** (`main.tex:338-343`): $TP$ privacy in `qMPSI` | Proved | `theorem_6_qMpsi_tp_privacy`, `qMpsi_tp_intercept_diff_eq_u1` |
| Sec. 4.3: `qMPSI` complexity (`main.tex:345-347`) | Proved | `qMpsiQoleCalls`, `qMpsiPayloadQubits_eq` |

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Crypto.Protocols.Quantum.OneTimePad` (`encrypt`, `decrypt`, `averageCiphertext`, `encryptWith`, `decrypt_encrypt`, `averageCiphertext_eq`)
  - `CslibFrontier.Foundations.Quantum.PauliTwirl` (`pauliXPow`, `pauliZPow`, `pauliString`, `pauliZPow_mul_pauliXPow`, `sum_pauliTwirl_kronecker_one`)
  - `CslibFrontier.Computability.Circuit.Quantum.Basic` (`Qubits`, `Gate.hadamard`, `PlacedGate`, `unitaryEquiv`)
  - `CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic` (`xorQuery`, `queryRegisters`)
  - `CslibFrontier.Foundations.Quantum.Measurement` (`ket`, `measure`, `measureProb`)
  - `CslibFrontier.Foundations.Quantum.DensityMatrix` (`IsDensityMatrix`, `pureState`, `partialTraceLeft`)
  - `CslibFrontier.Crypto.Protocols.MPC.{Basic,Advantage}` (`Protocol`, `Schedule`, `Steps`, `PartyView`, `Functionality.ofDeterministic`, `PerfectSemiHonestPrivateLe`, `perfectSemiHonestPrivateLe_of_deterministic`, `semiHonestAdvantage`)
  - `CslibFrontier.Foundations.Data.BitString.Basic` (`equivFin`, `fstBits`, `sndBits`)
  - `CslibFrontier.Probability.{PMF.Uniform,Uniform}` (`uniformOfFintype_bind_bijective`, `uniformOfFintype_bind_map`, `uniformOfFintype_map_add_right`)
- **`Mathlib`**: `Mathlib.LinearAlgebra.Lagrange`, `Mathlib.Algebra.Field.ZMod`, `Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Data.ZMod.Basic`.

## Building

```bash
lake build
```
