# Batte & Luca (`arXiv:2311.13047v1`) in Lean 4

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of *On the Largest Prime factor of the $k$-generalized Lucas numbers* by Herbert Batte and Florian Luca (`arXiv:2311.13047v1`).

## Formalization Notes

Formalized source: Herbert Batte and Florian Luca, *On the Largest Prime factor of the $k$-generalized Lucas numbers*, `arXiv:2311.13047v1` (`main.tex`).

All three discrepancies below are locally repairable while preserving the main theorems (`Theorem 1.1` and `Theorem 1.2`) intact. Both the explicit counterexamples (under standard Lean axioms) and the repaired theorems are formalized in `Papers/arxiv_2311_13047/`.

### 1. Floor-Rounded LLL Approximation Bound (Lemma 2.3, `main.tex:253–266`)

- **Statement in `arXiv:2311.13047v1`**: `main.tex:253–260` defines the approximation lattice $\mathcal{A}$ and target vector $y$ using floor rounding ($\lfloor C \eta_i \rfloor$, $\lfloor C \eta_0 \rfloor$), and Lemma 2.3 (`main.tex:261–266`) pairs these floor-rounded entries with Smart's nearest-integer threshold $T = \frac{1 + \sum_{i=1}^k X_i}{2}$.
- **Discrepancy & Counterexample**: Under floor rounding, $|\lfloor r \rfloor - r| < 1$ rather than $\le 1/2$, so the combined rounding error bound is $T_{\mathrm{floor}} = 1 + \sum_{i=1}^k X_i$ rather than $\frac{1 + \sum_{i=1}^k X_i}{2}$. At $k = 1$, taking $X_1 = 2$, $C = 2$, $c_1 = 2$, $H = 10$, $\eta_1 = \frac{7}{2}\sqrt{2}$, $\eta_0 = -\frac{19}{2} - \frac{4613}{20000}\sqrt{3}$, $x_1 = 2$ satisfies every standing and local hypothesis of Lemma 2.3 while violating the conclusion $H \le \frac{1}{c_4}(\log(C c_3) - \log(\sqrt{c_1^2 - S} - T))$. Formalized under standard Lean axioms in `Papers.arxiv_2311_13047.exists_counterexample_floor_lll_half_threshold` (`Papers/arxiv_2311_13047/LLLReduction.lean`).
- **Repair**: Formalized both the floor-rounded repair with $T_{\mathrm{floor}} = 1 + \sum_{i=1}^k X_i$ (`Papers.arxiv_2311_13047.deWeger_lll_bound_floor`) and the nearest-integer version preserving $T_{\mathrm{round}} = \frac{1 + \sum_{i=1}^k X_i}{2}$ (`Papers.arxiv_2311_13047.round_approx_error_le`).

### 2. Height Estimate $h(2\alpha(k) - 1) < 3 / k$ (`main.tex:323`)

- **Statement in `arXiv:2311.13047v1`**: In the proof of Lemma 3.1 (`main.tex:323`), the paper states $h(\gamma_{s+1}) = h(2\alpha(k) - 1) < 3 / k$ for all $k \ge 2$ and sets $A_{s+1} := 3$.
- **Discrepancy & Counterexample**: At $k = 4$, evaluating the characteristic polynomial $\Psi_4(x)$ at $x = 1/2$ gives $N_{\mathbb{Q}(\alpha(4))/\mathbb{Q}}(2\alpha(4) - 1) = -29$, which forces $4 \cdot h(2\alpha(4) - 1) \ge \log 29 > 3$, hence $h(2\alpha(4) - 1) > 3/4$. Formalized under standard Lean axioms in `Papers.arxiv_2311_13047.three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one` (`Papers/arxiv_2311_13047/HeightsAndAnalytic.lean`).
- **Repair**: Grouping $(2\alpha(k) - 1) f_k(\alpha(k))$ into a single algebraic factor in Matveev's linear form (reducing the dimension from $s + 3$ to $s + 2$) and bounding $k \cdot h((2\alpha(k) - 1) f_k(\alpha(k))) < \log 6 + (k - 1)\log(18k + 6) < 4k\log k$ directly (`Papers.arxiv_2311_13047.mul_absLogHeight₁_two_mul_sub_one_mul_binetCoeff_lt`) yields a smaller Matveev prefactor and proves Eq. (3.6), Lemma 3.1, and all downstream results in Sections 3–4 cleanly (`UpperBoundN.lean`, `SmoothBounds.lean`).

### 3. Omitted Lower Bound $n \ge k + 1$ in Lemma 4.1(b) (`main.tex:528–533`)

- **Statement in `arXiv:2311.13047v1`**: Lemma 4.1 (`main.tex:524–533`) states that if $P(L_n^{(k)}) \le 7$, then (a) $n < 1.4 \cdot 10^{27} k^7 (\log k)^3$ for $k \ge 2$ and $n \ge 3$, and (b) if $k > 1000$, then $k < 1.64 \cdot 10^{20}$ and $n < 4.6 \cdot 10^{173}$, without explicitly requiring $n \ge k + 1$ in part (b).
- **Discrepancy & Counterexample**: Without $n \ge k + 1$, every pair with $k = 10^{21} > 1000$ and $n = 2$ has $L_2^{(k)} = 3$ (so $P(L_2^{(k)}) = 3 \le 7$) while $k \ge 1.64 \cdot 10^{20}$. Formalized under standard Lean axioms in `Papers.arxiv_2311_13047.exists_counterexample_lemma4_1_b` (`Papers/arxiv_2311_13047/SmoothBounds.lean`).
- **Repair**: Adding the intended hypothesis $n \ge k + 1$ establishes Lemma 4.1(b) in `Papers.arxiv_2311_13047.lemma4_1_b` (`SmoothBounds.lean`), preserving the entire Section 4 analysis and Theorem 1.2.

### Additional Proof Notes (Preserved Statements)

- **Section 3.2 arithmetic (`main.tex:406–409`)**: Line 407 writes $3 \log(2155 s^2) = 6 \log s + \log(2155)$ (omitting the factor $3$ on $\log 2155$), and at $s = 2$ the Lemma 3.1 intermediate bound gives a slightly larger factor than $86 s \log s$. `Sec3Bounds.lean` establishes Eq. (3.8), Eq. (3.9), and $\log n < 86 s \log s$ directly at $s = 2$ from `add_one_lt_matveev_bound_of_prime_prod` (using $k \le 2971$) and from `lemma3_1_of_two_le` for all $s \ge 3$.
- **Section 4.2 typo (`main.tex:635`)**: The text writes $\tau_1 > 0$ in place of $\tau_2 > 0$.
- **Section 4.1 computational verification (`main.tex:580–625`, Appendix 1 `main.tex:736–777`)**: Rather than executing the external SageMath script of Appendix 1, the formalization proves $k \le 592$ via 4D LLL on $\tau_2$ (`SmoothBounds.lean`), eliminates $n > 620$ for $k = 2$ via homogeneous 5D LLL (`SmallKCore.lean`) and for $3 \le k \le 592$ via verified 5D inhomogeneous LLL integer certificates (`SmallKCerts1`–`3`, `MidKCerts1`–`18`), eliminates $59 \le k \le 592, n \le 620$ via 4D LLL (`SmoothBounds.lean`), and certifies the finite search $2 \le k \le 58, k + 1 \le n \le 620$ inside Lean's kernel (`SevenSmooth.lean`).

## Source & Attribution

- **Title**: *On the Largest Prime factor of the k-generalized Lucas numbers*
- **Author(s)**: Herbert Batte, Florian Luca
- **Copyright**: Copyright © 2023 Herbert Batte, Florian Luca (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.13047 (`arXiv:2311.13047v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, inequality, intermediate lemma, and both main theorems (`Papers.arxiv_2311_13047.theorem1_1` and `Papers.arxiv_2311_13047.theorem1_2`) are formalized in `Papers/arxiv_2311_13047/`.
- All three source discrepancies found in `arXiv:2311.13047v1` are verified via counterexamples and repaired cleanly so both main theorems remain intact; see [Formalization Notes](#formalization-notes).
- The computational range check of Section 4.1 (`Appendix 1` SageMath script in `main.tex:580–625, 736–777`) is completely verified inside Lean via certified 4D and 5D LLL reductions down to $k \le 58, n \le 620$ followed by a kernel-checked sliding-window recurrence over $2 \le k \le 58, k + 1 \le n \le 620$.

## Axioms

All 1,662 declarations across the 38 modules under `Papers/arxiv_2311_13047/` depend only on Lean's three standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`) together with one `PaperLib` megatheorem:

- `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (Matveev's explicit lower bound for linear forms in logarithms, invoked through `PaperLib.Real.mul_log_sub_log_lt_of_matveev` in `PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`, corresponding to Theorem 2.1 in `main.tex:184–191`).

All three counterexamples (`exists_counterexample_floor_lll_half_threshold`, `three_div_four_lt_absLogHeight₁_two_mul_dominantRoot_sub_one`, `exists_counterexample_lemma4_1_b`), all algebraic/analytic preliminaries, and all 4D/5D LLL and finite-search verifications use only standard Lean axioms.

## Main Results

- **`Papers.arxiv_2311_13047.theorem1_1`** (`Theorem1_1.lean`): For all $k \ge 2$ and $n \ge k + 1$,
  $$P(L_n^{(k)}) > \frac{1}{86}\log\log n.$$
- **`Papers.arxiv_2311_13047.theorem1_2`** (`Theorem1_2.lean`): For $k \ge 2$ and $n \ge k + 1$, $L_n^{(k)} = 2^a 3^b 5^c 7^d$ holds if and only if $(k, n)$ is one of the 10 listed solutions ($L_3^{(2)} = 4$, $L_4^{(2)} = 7$, $L_6^{(2)} = 18$, $L_4^{(3)} = 10$, $L_6^{(3)} = 35$, $L_7^{(3)} = 64$, $L_{12}^{(3)} = 1350$, $L_{15}^{(3)} = 8400$, $L_8^{(4)} = 160$, $L_{15}^{(10)} = 24500$), together with $L_n^{(k)} = 3 \cdot 2^{n - 2}$ for $2 \le n \le k$.
- **`Papers.arxiv_2311_13047.lemma3_1`** (`Theorem1_1.lean`): Full statement of Lemma 3.1 for all $s \in \mathbb{N}$.

## Module Map (`Papers/arxiv_2311_13047/`)

| Module | Contents |
|---|---|
| `Defs.lean` | `genLucasNat`, `genLucas`, `largestPrimeFactorNat`, `largestPrimeFactor`, `charPoly`, `dominantRoot`, `binetCoeff`, Eq. (2.1)–(2.6), (2.9)–(2.10) |
| `Irreducibility.lean` | Root bounds in the unit disk, Pisot property (`TauCeti.IsPisot`), irreducibility and minimal polynomial of $\Psi_k$, $[\mathbb{Q}(\alpha(k)):\mathbb{Q}] = k$ |
| `BinetFormula.lean` | Exact Binet-like identity Eq. (2.7) (left) and subunit root tail estimate |
| `BinetError.lean` | Uniform $3/2$ error bound Eq. (2.7) (right) and error decomposition Eq. (2.8) |
| `HeightsAndAnalytic.lean` | Non-integrality of $f_k(\alpha(k))$ (Lemma 2.1), Weil height bounds (Definition 2.1, Eq. (2.11), $k=4$ counterexample & combined repair), Lemma 2.4, Rosser–Schoenfeld prime bounds |
| `LLLReduction.lean` | Lattice minimum distance (Lemma 2.2), repaired floor/round de Weger LLL bounds (Lemma 2.3 + $k=1$ counterexample), integer dual-adjugate & 5D Cauchy–Schwarz verifiers |
| `LogApprox.lean` | Certified Machin and Taylor fixed-point logarithm bounds and exact floor certification |
| `SmallNApprox.lean` | Exponential approximation Eq. (3.10)–(3.15) for $n < 2^{k/2}$ |
| `UpperBoundN.lean` | $L_n^{(k)} \ge 4$, linear-form nonvanishing, Matveev bound Eq. (3.6), and Lemma 3.1 for $s \ge 2$ |
| `SevenSmooth.lean` | Kernel-certified sliding-window enumeration of $7$-smooth $L_n^{(k)}$ for $2 \le k \le 58$, $k + 1 \le n \le 620$ |
| `SmallKCore.lean` | 800-bit fixed-point logs, computable 5D LLL verifier `checkFiveDCert`, soundness theorem, and $k = 2$ elimination (`n ≤ 620`) |
| `SmallKBatch.lean` | Consecutive-interval 5D LLL batch verifier `checkFiveDBatch` and soundness theorem |
| `SmallKCerts1.lean`–`SmallKCerts3.lean` | Certified 5D LLL reductions ($n \le 620$) for $3 \le k \le 58$ |
| `MidKCerts1.lean`–`MidKCerts18.lean` | Certified 5D LLL reductions ($n \le 620$) for $59 \le k \le 592$ |
| `SmoothLinearApprox.lean` | Linear-in-$n$ $\tau_2$ approximation and 7-smooth exponent bounds |
| `SmoothBounds.lean` | Lemma 4.1 (tight bound, $k = 10^{21}$ counterexample, repaired part (b)), 4D LLL bounds $k \le 592$ and refutation of $59 \le k \le 592, n \le 620$ |
| `Sec3Bounds.lean` | Section 3.1–3.3 bounds (Eq. (3.7), Eq. (3.8), Eq. (3.9), Eq. (3.17)) and Theorem 1.1 for $P(L_n^{(k)}) \ge 8$ |
| `Theorem1_2.lean` | Theorem 1.2 (Eq. (1.1)) and $7$-smooth bound $n \le 15$ |
| `Theorem1_1.lean` | Complete Lemma 3.1 and Theorem 1.1 |
