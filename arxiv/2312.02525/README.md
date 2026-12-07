# On a Finite Field Analogue of van der Corput Differencing (`arXiv:2312.02525v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following four statement discrepancies appear in the compiled LaTeX source of Ikuya Kaneko, *"On a Finite Field Analogue of van der Corput Differencing"* (`arXiv:2312.02525v1`, `main.tex`). Each item is accompanied by a compiling counterexample in `Papers/arxiv_2312_02525/ErrataAndWitnesses.lean` and a sharp amended theorem in `Papers/arxiv_2312_02525/BilinearForm.lean` or `Papers/arxiv_2312_02525/MainTheorem.lean`.

### 1. One-sided vs. bilateral summation for even test functions in Lemma 2.1 (Section 2)

- **Source statement (Section 2, Lemma 2.1)**: Lemma 2.1 (citing Fouvry–Kowalski–Michel, *Mathematika* 61 (2015), Lemma 2.1) states that for every $c \in \mathbb{N}$, every $c$-periodic function $K$, and every even smooth compactly supported function $V \in C_c^\infty(\mathbb{R})$,
  $$\sum_{n=1}^{\infty} K(n) V(n) = \frac{1}{c} \sum_{n \in \mathbb{Z}} \widehat{K}(n) \widehat{V}\!\left(\frac{n}{c}\right).$$
- **Note**: For an even function $V \in C_c^\infty(\mathbb{R})$, Poisson summation over $\mathbb{Z}$ equates the right-hand side to the bilateral sum $\sum_{n \in \mathbb{Z}} K(n) V(n)$, which includes the terms with $n \le 0$. When $c = 1$, $K(n) \equiv 1$, and $V \in C_c^\infty(\mathbb{R})$ is an even smooth bump function with $V(-1) = V(0) = V(1) = 1$ and $V(x) = 0$ for $\lvert x \rvert \ge 3/2$, the left-hand side equals $V(1) = 1$, whereas the right-hand side equals $V(-1) + V(0) + V(1) = 3 \ne 1$. (In Section 3 of the paper, the formula is applied only to dilates $V(n/N)$ where $V \in C_c^\infty([1, 2])$ vanishes on $(-\infty, 0]$, in which case the unilateral and bilateral sums coincide.)
- **Formalization**:
  - Counterexample: `Papers.arxiv_2312_02525.erratum_fouvry_kowalski_michel_unilateral_even` (backed by `ZMod.exists_even_hasCompactSupport_tsum_nat_succ_ne`).
  - Amended theorems: `Papers.arxiv_2312_02525.fouvry_kowalski_michel_bilateral` (for even $V \in C_c^\infty(\mathbb{R})$ summed over $\mathbb{Z}$) and `Papers.arxiv_2312_02525.fouvry_kowalski_michel_pos_support` (for $V \in C_c^\infty(\mathbb{R})$ supported on $(0, \infty)$ summed over $n \ge 1$).

### 2. Coprime row restriction in Eq. (1.1) vs. general support of $\alpha$ in Theorem 1.1

- **Source statement (Section 1, Eq. (1.1) and Theorem 1.1 / Eq. (1.3))**: Eq. (1.1) defines $\lVert K \rVert_{2,\infty}^2 \coloneqq \sup_{(m, c) = 1} \frac{1}{c} \sum_{x \bmod c} \lvert K(m, x; c) \rvert^2$, taking the supremum only over rows $m$ coprime to $c$. Theorem 1.1 (Eq. (1.3)) then states the bound for arbitrary sequences $\alpha = (\alpha_m)$ supported on $[M, 2M)$ without assuming $(m, c) = 1$ on $\operatorname{supp}(\alpha)$, and Section 3 reduces to $(m, c) = 1$ as "without loss of generality".
- **Note**: When $c > 1$, taking $K(m, n; c) = \mathbf{1}_{c \mid m}$ gives a $c$-biperiodic kernel for which $K(m, x; c) = 0$ whenever $(m, c) = 1$. Hence $\lVert K \rVert_{2,\infty} = 0$ and $\lVert \Lambda_{\ell_j} \cdots \Lambda_{\ell_1} K \rVert_{2,\infty} = 0$ for every $j \ge 1$ and every tuple $(\ell_1, \dots, \ell_j)$, so the entire right-hand side of Eq. (1.3) vanishes identically, whereas for $M = N = c = 2$ and $\alpha_2 = \beta_2 = 1$ one has $\mathcal{S}_K(2, 2; 2) = 1 \ne 0$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2312_02525.erratum_main_noncoprime_row_vanishing`.
  - Amended theorems: `Papers.arxiv_2312_02525.main_theorem_coprime` (retaining `coprimeRowNorm` under the explicit hypothesis that $\alpha_m \ne 0 \implies (m, c) = 1$ for $m \in [M, 2M)$) and `Papers.arxiv_2312_02525.main_theorem_full` (valid for arbitrary sequences $\alpha$ using the unrestricted row norm `fullRowNorm`).

### 3. Exponent on $\lVert \alpha \rVert_2$ in the terminal term of Theorem 1.1 (Eq. (1.3))

- **Source statement (Theorem 1.1, Eq. (1.3))**: The terminal term inside the parenthesis of Eq. (1.3) in Theorem 1.1 is written as $M^{1/2^{k+1}} \lVert \alpha \rVert_2^{-1/2^k} \lVert \Lambda_{\ell_k} \cdots \Lambda_{\ell_1} K \rVert_{2,\infty}^{1/2^k}$, which after multiplying by the outer $\lVert \alpha \rVert_2$ yields $\lVert \alpha \rVert_2^{1 - 1/2^k}$.
- **Note**: In Section 3 (Eq. (3.1)), the prefactor on $\mathcal{S}_{\Lambda_{\ell_k} \cdots \Lambda_{\ell_1} K}(M, M; c)^{1/2^k}$ carries $\lVert \alpha \rVert_2^{1 - 1/2^{k-1}}$. Inserting the `(M, M)` bound $\mathcal{S}_{\tilde{K}}(M, M; c) \ll M^{1/2} \sqrt{c M^2} \lVert \alpha \rVert_2^2 \lVert \tilde{K} \rVert_{2,\infty}$ raised to the $1/2^k$ power produces $\lVert \alpha \rVert_2^{1 - 2/2^k + 2/2^k} = \lVert \alpha \rVert_2$, corresponding to exponent $0$ (factor $1$) rather than $-1/2^k$ inside the parenthesis. For $k = 1$, $c = M = N = 2^{2s}$, $K(m, n; c) = \mathbf{1}_{c \mid n}$, $\beta_n = \mathbf{1}_{n = c}$, $\alpha_m = A\,\mathbf{1}_{2 \nmid m}$ on $[c, 2c)$, and $A = 2^{4s}$, the left-hand side is $\frac{1}{2} c A = 2^{6s - 1}$, whereas the right-hand side with $\lVert \alpha \rVert_2^{-1/2}$ is $O(2^{5s} + 2^{4s}) = o(2^{6s - 1})$ as $s \to \infty$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2312_02525.erratum_main_alpha_norm_exponent`.
  - Amended theorems: `Papers.arxiv_2312_02525.main_theorem_coprime_exact`, `Papers.arxiv_2312_02525.main_theorem_full_exact`, `Papers.arxiv_2312_02525.main_theorem_coprime`, and `Papers.arxiv_2312_02525.main_theorem_full` (all with the corrected $\lVert \alpha \rVert_2$ scaling).

### 4. Regime $N \ll c$ in the Section 3 trivial bound and Theorem 1.1

- **Source statement (Section 3, trivial bound)**: Section 3 bounds $\sum_{n \sim N} \lvert K(m, n; c) \rvert^2 \ll \frac{N}{c} \sum_{\lvert \ell \rvert \ll c/N} \sum_{x \bmod c} \lvert K(m, x; c) \rvert^2 e(-\ell x / c) \ll c \lVert K \rVert_{2,\infty}^2$ and deduces $\mathcal{S}_K(M, N; c) \ll \min(\sqrt{M}, \sqrt{N}) \sqrt{cMN} \lVert \alpha \rVert_2 \lVert \beta \rVert_2 \lVert K \rVert_{2,\infty}$ without assuming $N \ll c$.
- **Note**: The dual frequency sum over $\lvert \ell \rvert \ll c/N$ contains $O(1 + c/N)$ terms (always including $\ell = 0$), contributing $(N/c)(1 + c/N) c \lVert K \rVert_{2,\infty}^2 = (N + c) \lVert K \rVert_{2,\infty}^2$ rather than $c \lVert K \rVert_{2,\infty}^2$ when $N / c \to \infty$. For $c = 1$, $M = 1$, $K \equiv 1$, and $\alpha \equiv \beta \equiv 1$, one has $\mathcal{S}_K(1, N; 1) = N$, whereas $\min(\sqrt{1}, \sqrt{N}) \sqrt{1 \cdot 1 \cdot N} = \sqrt{N} = o(N)$ as $N \to \infty$.
- **Formalization**:
  - Counterexample: `Papers.arxiv_2312_02525.erratum_trivial_bound_large_N`.
  - Amended theorems: `Papers.arxiv_2312_02525.norm_dyadicBilinearForm_le_trivial_coprime` and `Papers.arxiv_2312_02525.norm_dyadicBilinearForm_le_trivial_full` (retaining the explicit factor $\sqrt{1/2 + N/c}$), and `Papers.arxiv_2312_02525.main_theorem_coprime` / `Papers.arxiv_2312_02525.main_theorem_full` (explicitly imposing $N \le R c$ alongside $c_1 N \le M \le c_2 N$).

## Source & Attribution

- **Title**: *On a Finite Field Analogue of van der Corput Differencing*
- **Author(s)**: Ikuya Kaneko
- **Copyright**: Copyright © 2023 Ikuya Kaneko (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.02525 (`arXiv:2312.02525v1`); arXiv math.NT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all mathematical definitions, auxiliary lemmas, iterative bounds, and the main theorem (Theorem 1.1, Eq. (1.3)) of Ikuya Kaneko, *"On a Finite Field Analogue of van der Corput Differencing"* (`arXiv:2312.02525v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a modulus $c \in \mathbb{N}$ ($c \ge 1$), a two-variable $c$-periodic kernel $K \colon \mathbb{Z} \times \mathbb{Z} \to \mathbb{C}$, and sequences $\alpha, \beta \colon \mathbb{Z} \to \mathbb{C}$ supported on dyadic intervals $[M, 2M)$ and $[N, 2N)$, consider the bilinear form
$$\mathcal{S}_K(M, N; c) = \sum_{M \le m < 2M} \sum_{N \le n < 2N} \alpha_m \beta_n K(m, n),$$
normalized dyadic $\ell^2$ norms $\lVert \alpha \rVert_2 = \bigl(M^{-1} \sum_{M \le m < 2M} \lvert \alpha_m \rvert^2\bigr)^{1/2}$, row $(2, \infty)$ norms $\lVert K \rVert_{2,\infty}$, and the finite-field shift-correlation differencing operator
$$(\Lambda_\ell K)(m, n) = \frac{1}{\sqrt{c}} \sum_{x = 0}^{c - 1} K(m, x)\,\overline{K(n, x)}\,e\!\left(-\frac{\ell x}{c}\right).$$
Using a nonnegative band-limited Fejér–Schwartz majorant of $[1, 2]$ together with Fouvry–Kowalski–Michel periodic Poisson summation (`PaperLib.Analysis.Fourier.PeriodicPoisson`), Cauchy–Schwarz in $n$, diagonal/off-diagonal splitting, $k$-fold iteration, and closure via the Poisson-smoothed trivial bound at $(M, M)$, we establish both modulus-explicit and asymptotic ($M \asymp N$, $N \ll c$) bounds for $\mathcal{S}_K(M, N; c)$ with both the coprime-restricted row norm (`coprimeRowNorm`) and the unrestricted row norm (`fullRowNorm`).

## Section-to-Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction, Eq. (1.1)) | `Papers/arxiv_2312_02525/Norms.lean` | `IsBiperiodic`, `dyadicL2Norm`, `rowMeanSq`, `coprimeRowNorm`, `fullRowNorm` |
| Section 1 ($\Lambda_\ell K$, $k$-fold iteration) | `Papers/arxiv_2312_02525/Differencing.lean` | `shiftCorr`, `iterShiftCorr`, `sum_range_norm_shiftCorr_sq`, `IsBiperiodic.iterShiftCorr` |
| Sections 1–3 (Eq. (1.2), Lemma 2.1, trivial bound) | `Papers/arxiv_2312_02525/BilinearForm.lean` | `dyadicBilinearForm`, `dyadicDiagForm`, `dyadicOffDiagForm`, `fouvry_kowalski_michel_bilateral`, `fouvry_kowalski_michel_pos_support`, `norm_dyadicBilinearForm_le_trivial_coprime`, `norm_dyadicBilinearForm_le_trivial_full` |
| Section 3 (smoothed second moment & single-step differencing) | `Papers/arxiv_2312_02525/SingleStep.lean` | `dyadicPoissonConst`, `shiftWindow`, `sum_Ico_norm_dyadic_sq_le_sum_shiftCorr`, `single_step_offDiag_exists_coprime`, `single_step_bilinear_exists_coprime`, `single_step_bilinear_exists_full` |
| Section 3 (two-step & Eq. (3.1)) | `Papers/arxiv_2312_02525/Iteration.lean` | `iterPoissonConst`, `two_step_bilinear_exists_coprime`, `two_step_bilinear_exists_full`, `iteration_bilinear_exists_coprime`, `iteration_bilinear_exists_full` |
| Sections 1 & 3 (Theorem 1.1, Eq. (1.3), Remark 1.2) | `Papers/arxiv_2312_02525/MainTheorem.lean` | `main_theorem_coprime_exact`, `main_theorem_full_exact`, `main_theorem_coprime`, `main_theorem_full` |
| Intended-domain witness & formalization notes | `Papers/arxiv_2312_02525/ErrataAndWitnesses.lean` | `exists_nontrivial_main_theorem_witness`, `erratum_fouvry_kowalski_michel_unilateral_even`, `erratum_main_noncoprime_row_vanishing`, `erratum_main_alpha_norm_exponent`, `erratum_trivial_bound_large_N` |
| Root umbrella export | `Papers/arxiv_2312_02525.lean` | Imports and re-exports all modules above |

Reusable periodic Poisson summation and Fejér–Schwartz band-limited majorant infrastructure is housed in `PaperLib/Analysis/Fourier/PeriodicPoisson.lean`.
