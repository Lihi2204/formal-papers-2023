# Formalization of `arxiv-2308.04125`: Sorted $L_1 / L_2$ Minimization for Sparse Signal Recovery

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of *Sorted $L_1/L_2$ Minimization for Sparse Signal Recovery* (`arXiv:2308.04125v1`, `main.tex`, by Chao Wang, Ming Yan, and Junjie Yu).

## Formalization Notes

Where this formalization modifies or refines statements from `main.tex`, each note below documents the exact source location, mathematical explanation, Lean counterexample (where applicable), and corresponding theorem(s) verified under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

---

### 1. Toy-example 1-based exponential weights vs. benchmark plots (Section 2.1, Eq. (7))

1. **Source location**: `main.tex`, Section 2.1 (lines 219–247, Eq. (7); also a commented-out remark in Section 5.1, line 999).
2. **Counterexample & explanation**: Eq. (7) assigns $w_i = e^{-r(t-i)/t}$ for $i \in \Gamma_{\mathbf{x}, t}$ and $1$ otherwise. Under 1-based indexing $i \in \{1, \dots, t\}$ (acknowledged in a commented-out remark at line 999: *"actually the cardinality is $t-1$, for simplicity we omit the difference"*), the index $i = t$ evaluates to $e^0 = 1$, leaving only $t - 1 = 1$ coordinate strictly below $1$ when $t = 2, r = 5$. On the toy problem with $a = 4$, `expSortedWeight 4 2 5 = ![e^{-5/2}, 1, 1, 1]` assigns a strictly smaller objective value to the non-sparse vector $\mathbf{x}(4, -1/2) = (3, 0, -1/2, -1/2)$ than to the sparsest vector $(1, 1, 0, 0)$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_zero_unique_min_of_expSortedWeight_4_2_5` (`Papers/arxiv_2308_04125/ToyExample.lean`).
4. **Sharp amended theorem**: Using two strictly sub-unit weights `Papers.arxiv_2308_04125.toyExpWeight = ![e^{-5}, e^{-5/2}, 1, 1]` matching Figure 1, `Papers.arxiv_2308_04125.toy_sortedL1L2_strict_min` proves that `(1, 1, 0, 0)` (`k = 0`) is the strict global minimizer for all $a \in \{-3, 7/2, 4\}$.

---

### 2. Upper bound in bounded-penalty lemma (Lemma 1)

1. **Source location**: `main.tex`, Section 3, Lemma 1 (lines 289–322, Eq. (10)).
2. **Counterexample & explanation**: The published statement asserts $\delta \le R_{\mathbf{w}}(\mathbf{x}) \le \sqrt{\|\mathbf{x}\|_0} \le \sqrt{n}$ for any nonzero $\mathbf{x} \in \mathbb{R}^n$ when $w_i \ge \delta > 0$. Its proof drops $\mathbf{1} - \mathbf{w}$ from the denominator, reversing the inequality because $0 \le 1 - w_i \le 1$ shrinks $\|(1 - \mathbf{w}) \odot \mathbf{x}\|_2 \le \|\mathbf{x}\|_2$.
   - In $\mathbb{R}^2$ with $\mathbf{w} = [3/4, 7/8]$, $\delta = 3/4$, and $\mathbf{x} = (1, 0)$, all hypotheses hold yet $R_{\mathbf{w}}(\mathbf{x}) = (3/4)/(1/4) = 3 > \sqrt{2} > 1 = \sqrt{\|\mathbf{x}\|_0}$.
   - In $\mathbb{R}^4$ with the paper's exponential weight vector `expSortedWeight 4 2 2` ($\delta = e^{-1}$) and $\mathbf{x} = (1, 1, 1, 1)$, $R_{\mathbf{w}}(\mathbf{x}) = (3 + e^{-1})/(1 - e^{-1}) > 2 = \sqrt{\|\mathbf{x}\|_0}$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_fin2` and `Papers.arxiv_2308_04125.not_sortedL1L2_le_sqrt_l0Norm_exp` (`Papers/arxiv_2308_04125/SortedPenalty.lean`).
4. **Sharp amended theorems**:
   - Lower bound (true as stated): `Papers.arxiv_2308_04125.le_sortedL1L2_of_forall_le`, `Papers.arxiv_2308_04125.le_sortedL1L2_of_le_weights`.
   - Under $\omega_i \le \xi < 1$: `Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_sqrt_l0Norm` proves $R_\omega(x) \le \frac{\xi}{1-\xi} \sqrt{\|x\|_0} \le \frac{\xi}{1-\xi} \sqrt{n}$, recovering $\sqrt{\|x\|_0} \le \sqrt{n}$ when $\omega_i \le 1/2$ (`Papers.arxiv_2308_04125.sortedL1L2_le_sqrt_l0Norm_of_le_half`).
   - Unconditional for arbitrary `IsSortedWeight ω`: `Papers.arxiv_2308_04125.sortedL1L2_le_sum_div_one_sub_zero` proves $R_\omega(x) \le (\sum_{k < \|x\|_0} \omega_k)/(1 - \omega_0)$ and `Papers.arxiv_2308_04125.sortedL1L2_le_l0Norm_div_one_sub_zero` proves $R_\omega(x) \le \|x\|_0/(1 - \omega_0) \le n/(1 - \omega_0)$.

---

### 3. Nonzero optimal solution in noisy model (Theorem 3.1)

1. **Source location**: `main.tex`, Section 3, Theorem 3.1 (lines 330–383).
2. **Counterexamples & explanation**:
   - **Missing $\mathbf{b} \ne \mathbf{0}$ hypothesis**: When $\mathbf{b} = \mathbf{0}$, $F(\mathbf{x}) = \lambda R_{\mathbf{w}}(\mathbf{x}) + \frac{1}{2}\|A\mathbf{x}\|_2^2 > 0 = F(\mathbf{0})$ for every $\mathbf{x} \ne \mathbf{0}$, so $\mathbf{0}$ is the unique strict global minimizer for every $\lambda > 0$.
   - **Unscaled threshold $\lambda < \|\mathbf{b}\|_2^2 / (2\sqrt{\|\hat{\mathbf{x}}\|_0})$**: The proof applies the unscaled upper bound $R_{\mathbf{w}}(\hat{\mathbf{x}}) \le \sqrt{\|\hat{\mathbf{x}}\|_0}$ from Lemma 1. Taking $A = [1, 0]$, $\mathbf{b} = [1] \ne \mathbf{0}$, $\omega = [3/4, 7/8]$, and $\hat{\mathbf{x}} = (1, 0)$ (unique min-norm feasible vector), $\lambda = 1/3 < 1/2 = \|\mathbf{b}\|_2^2 / (2\sqrt{\|\hat{\mathbf{x}}\|_0})$, yet $F(\mathbf{0}) = 1/2 < 1 = F(\hat{\mathbf{x}})$ and $\mathbf{0}$ is a global minimizer.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_zero_not_mem_noisyMinSet_of_b_eq_zero` and `Papers.arxiv_2308_04125.exists_zero_lt_noisyObj_at_paper_threshold` (`Papers/arxiv_2308_04125/SolutionExistence.lean`).
4. **Sharp amended theorems**: Assuming $b \in \mathrm{range}(A)$ and $b \ne 0$:
   - Qualitative small-$\lambda$ exclusion: `Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_eventually`.
   - Unconditional quantitative threshold: `Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_of_lt_div_l0Norm` ($0 < \lambda < (1 - \omega_0)\|b\|_2^2 / (2\|\hat{x}\|_0)$).
   - Weighted $\omega_i \le \xi < 1$ threshold: `Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm` ($0 < \lambda < (1 - \xi)\|b\|_2^2 / (2\xi\sqrt{\|\hat{x}\|_0})$) and specialization at $\xi = 1/2$ (`Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm_le_half`).

---

### 4. Finiteness and attainment of the auxiliary kernel infimum $p^*$ (Lemma 2)

1. **Source location**: `main.tex`, Section 3, Lemma 2 (lines 388–411, Eq. (9)).
2. **Counterexample & explanation**: The lemma asserts $p^* < +\infty$ and nonemptiness of the kernel solution set for arbitrary $A \in \mathbb{R}^{m \times n}$. When $\ker(A) = \{0\}$ (e.g., $A = I_2$, $\omega \equiv 1/2$, $\delta = 1/2$), the feasible domain $\ker(A) \setminus \{0\}$ is empty, so $p^* = +\infty$ and the kernel solution set is empty.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_kernelInf_lt_top_of_ker_eq_bot` (`Papers/arxiv_2308_04125/AuxiliaryProblem.lean`).
4. **Sharp amended theorems**: Adding $\ker(A) \ne \{0\}$ (automatic whenever $m < n$), `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty` and `Papers.arxiv_2308_04125.kernelInf_lt_top_and_kernelMinSet_nonempty_of_lt` prove $\delta \le p^* < +\infty$ and `(kernelMinSet ω A).Nonempty`.

---

### 5. Comparison inequality $s^* \le p^*$ (Lemma 3)

1. **Source location**: `main.tex`, Section 3, Lemma 3 (lines 413–442, Eqs. (8)–(9)).
2. **Counterexample & explanation**: The statement asserts $s^* \le p^*$ for all $A \in \mathbb{R}^{m \times n}$ without requiring consistency of $A\mathbf{x} = \mathbf{b}$ (and misprints $\mathbf{x} \in \mathbb{R}^n$ in place of $\mathbf{b} \in \mathbb{R}^m$). Taking $A = \begin{bmatrix} 1 & 0 \\ 0 & 0 \end{bmatrix}$ and $\mathbf{b} = (0, 1)^\top \notin \mathrm{range}(A)$, $A\mathbf{x} = \mathbf{b}$ has no solution so $s^* = +\infty$, whereas $(0, 1)^\top \in \ker(A) \setminus \{0\}$ makes $p^* < +\infty$, falsifying $s^* \le p^*$.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_noiseFreeInf_le_kernelInf` (`Papers/arxiv_2308_04125/AuxiliaryProblem.lean`).
4. **Sharp amended theorem**: Adding $b \in \mathrm{range}(A)$, `Papers.arxiv_2308_04125.noiseFreeInf_le_kernelInf` proves $s^* \le p^*$.

---

### 6. Characterization of $s^* = p^*$ via unbounded minimizing sequences (Lemma 4)

1. **Source location**: `main.tex`, Section 3, Lemma 4 (lines 467–515; line 514 also misprints a reference to the Algorithm 1 label in place of Eq. (8)).
2. **Counterexample & explanation**: Again without feasibility $\mathbf{b} \in \mathrm{range}(A)$, taking $A = [1, 0]^\top \in \mathbb{R}^{2 \times 1}$ and $\mathbf{b} = (0, 1)^\top \notin \mathrm{range}(A)$ makes both feasible sets empty, so $s^* = p^* = +\infty$ holds trivially while no feasible sequence—hence no unbounded minimizing sequence—exists.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_noiseFreeInf_eq_kernelInf_iff_unbounded` (`Papers/arxiv_2308_04125/AuxiliaryProblem.lean`).
4. **Sharp amended theorem**: Assuming $b \in \mathrm{range}(A)$, `Papers.arxiv_2308_04125.noiseFreeInf_eq_kernelInf_iff_exists_unbounded` proves both directions.

---

### 7. Noise-free existence under the spherical section property (Theorem 3.2)

1. **Source location**: `main.tex`, Section 3, Theorem 3.2 (lines 546–566).
2. **Counterexample & explanation**: The statement asserts that if $\ker(A)$ satisfies the $s$-spherical section property (Section 3, Eq. (17)), $w_i \ge \delta > 0$, and $A\tilde{\mathbf{x}} = \mathbf{b}$ with $\|\tilde{\mathbf{x}}\|_0 < \delta^2 m / s$, then the noise-free problem has an optimal solution. Its proof invokes the unscaled bound $R_{\mathbf{w}}(\tilde{\mathbf{x}}) \le \sqrt{\|\tilde{\mathbf{x}}\|_0}$ from Lemma 1 without accounting for the $1/(1 - \delta)$ vs. upper-weight factor. For $A \in \mathbb{R}^{4 \times 5}$ with $\ker(A) = \mathbb{R} \cdot (9, 4, 4, 0, 0)$ (having $s$-SSP with $s = 452/289$), $\omega = [9/10, 1, 1, 1, 1]$, $\delta = 9/10$, and $\tilde{\mathbf{x}} = (0, 0, 0, 1, 1)$, we have $\|\tilde{\mathbf{x}}\|_0 = 2 < \delta^2 \cdot 4 / s = 23409/11300$, yet $p^* = s^* = 161/9$, $R_\omega(\mathbf{y}) > 161/9$ for every feasible $\mathbf{y}$, and `noiseFreeMinSet ω A b = ∅`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_noiseFreeMinSet_nonempty_of_ssp` (`Papers/arxiv_2308_04125/SolutionExistence.lean`).
4. **Sharp amended theorems**:
   - Under $\omega_i \le \xi < 1$: `Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_ssp_of_le_xi` (requiring $\|\tilde{x}\|_0 < ((\delta/(1-\delta))/(\xi/(1-\xi)))^2 (m/s)$), recovering $\|\tilde{x}\|_0 < \delta^2 m / s$ when $\omega_i \le 1/2$ (`Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_ssp_of_le_half`).
   - Unconditional without $\xi < 1$: `Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_ssp_unconditional` (requiring $\|\tilde{x}\|_0 < (1 - \omega_0) \frac{\delta}{1 - \delta} \sqrt{m/s}$).

---

### 8. Noisy existence theorem under full row rank (Theorem 3.3)

1. **Source location**: `main.tex`, Section 3, Theorem 3.3 (lines 596–629; misprints $A \in \mathbb{R}^n$ and $\mathbf{b} \notin \mathbf{0}$).
2. **Counterexample & explanation**: Proof case (ii) claims $\sqrt{\sigma_{\min}(A^\top A)} \|\mathbf{x}^{k_j}\|_2$ bounds $\|\mathbf{x}^{k_j}\|_2$, which requires $\sigma_{\min}(A^\top A) > 0$ (i.e. $\ker(A) = \{0\}$). Whenever $A \in \mathbb{R}^{m \times n}$ is underdetermined ($m < n$) with full row rank $m$, $\dim \ker(A) = n - m > 0$, so $\sigma_{\min}(A^\top A) = 0$ identically. Case (i) also uses the false bound $R_{\mathbf{w}}(\tilde{\mathbf{x}}) \le \sqrt{n}$ from Lemma 1. Even for standard unweighted $L_1/L_2$ ($\omega \equiv 1/2$, $\delta = 1/2$) with $A = \begin{bmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \end{bmatrix} \in \mathbb{R}^{2 \times 3}$ (rank $2$), $\mathbf{b} = (1, 1)^\top \ne \mathbf{0}$, and $\lambda = 1/2 < \|\mathbf{b}\|_2^2 / (2(\sqrt{3} - 1/2))$, we have $F^* = 1/2 < F(\mathbf{x})$ for all $\mathbf{x} \in \mathbb{R}^3$ (approached as $(t, 1, 1)$ with $t \to \infty$), so `noisyMinSet ω A b lam = ∅`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_noisyMinSet_nonempty_of_fullRowRank` (`Papers/arxiv_2308_04125/SolutionExistence.lean`).
4. **Sharp amended theorems**:
   - Injective regime $\ker(A) = \{0\}$ (where $\sigma_{\min}(A^\top A) > 0$ holds): `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_ker_eq_bot`.
   - Underdetermined regime $\ker(A) \ne \{0\}$: `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_noisyInf_lt_lam_mul_kernelInf` ($F^* < \lambda p^*$), `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf` ($b \in \mathrm{range}(A) \land s^* < p^*$), and SSP noisy existence (`Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_ssp_of_le_xi`, `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_ssp_of_le_half`, `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_ssp_unconditional`).

---

### 9. Unconditional non-convexity of the second DC component $H$ (Sections 4.1–4.2)

1. **Source location**: `main.tex`, Section 4.1 (line 703, asserting $G(x)$ is convex while $H(x)$ might fail to be convex) and Section 4.2 (lines 808–811).
2. **Counterexample & explanation**: Neither `noiseFreeSplitH ω α` ($\lambda = 1$) nor `noisySplitH ω lam α` ($\lambda > 0$) can ever be globally convex on $\mathbb{R}^n$ for any $\alpha \in \mathbb{R}$. Because $R_\omega$ is $0$-homogeneous on $\mathbb{R}^n \setminus \{0\}$ with $R_\omega(0) = 0$ and $R_\omega(e_0) > 0$, choosing $t > 0$ small enough that $\alpha t < \lambda R_\omega(e_0)$ yields $H(0) = 0 > \alpha t - \lambda R_\omega(e_0) = \frac{1}{2}(H(t e_0) + H(-t e_0))$, violating midpoint convexity.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_convexOn_noiseFreeSplitH` and `Papers.arxiv_2308_04125.not_convexOn_noisySplitH` (`Papers/arxiv_2308_04125/Algorithms.lean`).
4. **Sharp amended theorems**: Global convexity holds on the $G$ component (`Papers.arxiv_2308_04125.convexOn_noiseFreeSplitG_feasible`, `Papers.arxiv_2308_04125.convex_sublevel_noiseFreeSplitG`, `Papers.arxiv_2308_04125.convexOn_noisySplitG`), while $H$ is unconditionally non-convex on $\mathbb{R}^n$ for every $\alpha \in \mathbb{R}$ and differentiates smoothly on the strictly decreasing nonzero chamber (`Papers.arxiv_2308_04125.hasFDerivAt_noiseFreeSplitH_of_strictAnti`, `Papers.arxiv_2308_04125.hasFDerivAt_noisySplitH_of_strictAnti`).

---

### 10. Subgradient factor $\mathrm{sign}(\mathbf{w} \odot \mathbf{x}^k)$ in $\partial H(\mathbf{x}^k)$ (Sections 4.1–4.2, Algorithms 1–2)

1. **Source location**: `main.tex`, Section 4.1 (line 711), Algorithm 1 (line 764), and Algorithm 2 (line 888).
2. **Counterexample & explanation**: Since $w_i > 0$, $\mathrm{sign}(\mathbf{w} \odot \mathbf{x})_i = \mathrm{sign}(w_i x_i) = \mathrm{sign}(x_i)$, which omits the weight factor $\mathbf{w}$ compared to the true numerator gradient $\mathbf{w} \odot \mathrm{sign}(\mathbf{x})$. At $\omega = [1/2, 1]$ and $\mathbf{x} = (2, 1)$ (strictly decreasing nonzero magnitudes), $\mathrm{sign}(\omega \odot \mathbf{x}) = (1, 1) \ne (1/2, 1) = \omega \odot \mathrm{sign}(\mathbf{x})$, so the paper's $\mathbf{y}^k$ is not the Fréchet gradient of `noiseFreeSplitH` or `noisySplitH`.
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.coordSign_hadamard_ne_hadamard_coordSign`, `Papers.arxiv_2308_04125.not_hasFDerivAt_noiseFreeSplitH_paperSubgrad`, and `Papers.arxiv_2308_04125.not_hasFDerivAt_noisySplitH_paperSubgrad` (`Papers/arxiv_2308_04125/Algorithms.lean`).
4. **Sharp amended theorems**: Exact Fréchet gradients using $\omega \odot \mathrm{sign}(x)$ are proved in `Papers.arxiv_2308_04125.hasFDerivAt_sortedL1L2_of_strictAnti`, `Papers.arxiv_2308_04125.hasFDerivAt_noiseFreeSplitH_of_strictAnti`, and `Papers.arxiv_2308_04125.hasFDerivAt_noisySplitH_of_strictAnti`.

---

### 11. Noise-free LP objective omitting $\alpha$ and $-\langle \mathbf{x}, \mathbf{y}^k \rangle$ (Section 4.1)

1. **Source location**: `main.tex`, Section 4.1, line 731.
2. **Counterexample & explanation**: The displayed nonnegative LP minimizes $\mathbf{1}^\top \mathbf{x}$ subject to $\bar{A} \mathbf{x} = \mathbf{b}, \mathbf{x} \ge \mathbf{0}$, dropping both $\alpha$ and the DCA linear term $-\langle \mathbf{x}^+ - \mathbf{x}^-, \mathbf{y}^k \rangle$ from Eq. (28). Taking $A = [1, 1]$, $\mathbf{b} = [1]$, $\mathbf{y}^k = (2, 0)$, and $\alpha = 1$, $\mathbf{w} = (0, 1, 0, 0)$ minimizes $\mathbf{1}^\top \mathbf{w}$ on $\{\bar{A}\mathbf{w} = \mathbf{b}, \mathbf{w} \ge \mathbf{0}\}$ (sum $1$), yet $\mathbf{x} = (0, 1)$ fails to minimize $\|x\|_1 - \langle x, y^k \rangle$ (achieving $1 > -1$ at $(1, 0)$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_lp_unit_cost_equiv_noiseFreeSubproblem` (`Papers/arxiv_2308_04125/Algorithms.lean`).
4. **Sharp amended theorem**: `Papers.arxiv_2308_04125.noiseFreeSubproblem_iff_nonnegLP` proves exact equivalence for the full LP cost $\alpha \sum_j w_j - \langle \mathrm{diffSplit}(w), y^k \rangle$ when $\alpha \ge 0$.

---

### 12. Noisy ADMM $x$- and $z$-subproblem sign and $\delta^{-1}$ scaling errors (Section 4.2, Algorithm 2)

1. **Source location**: `main.tex`, Section 4.2, lines 851 & 855, and Algorithm 2, lines 893 & 894.
2. **Counterexamples & explanation**: Starting from the augmented Lagrangian in Eq. (33) ($L_\delta^k(\mathbf{x}, \mathbf{z}; \mathbf{v}) = \alpha \|\mathbf{z}\|_1 + \frac{1}{2}\|A\mathbf{x} - \mathbf{b}\|_2^2 - \langle \mathbf{z}, \mathbf{y}^k \rangle + \frac{\delta}{2}\|\mathbf{x} - \mathbf{z} + \mathbf{v}\|_2^2$):
   - **$\mathbf{x}$-update**: Eq. (35) and Algorithm 2 line 893 print $(A^\top A + \delta I)^{-1}(A^\top \mathbf{b} + \delta(\mathbf{z}_j + \mathbf{v}_j))$, inverting the sign of $\mathbf{v}_j$. Whenever $\delta > 0$ and $\mathbf{v} \ne \mathbf{0}$, this fails to minimize $L_\delta^k(\cdot, \mathbf{z}; \mathbf{v})$.
   - **$\mathbf{z}$-update**: Eq. (36) and Algorithm 2 line 894 print $\mathrm{shrink}(\mathbf{x}_{j+1} - \mathbf{v}_j + \mathbf{y}^k, \alpha/\delta)$, inverting the sign of $\mathbf{v}_j$ (disproved at $A = 0, b = 0, y = 0, x = 0, v = (2), \alpha = \delta = 1$) and omitting the $\delta^{-1}$ scaling on $\mathbf{y}^k$ (disproved at $A = 0, b = 0, x = 0, v = 0, y = (2), \alpha = 1, \delta = 2$).
3. **Lean 4 counterexample and formalization**: `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_x_paper`, `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_z_paper_of_v_ne_zero`, and `Papers.arxiv_2308_04125.not_isMinOn_noisyAugLagrangian_z_paper_of_delta_ne_one` (`Papers/arxiv_2308_04125/Algorithms.lean`).
4. **Sharp amended theorems**: Exact closed-form necessary and sufficient optimality conditions are proved in `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_x_iff`, `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_x_iff_eq_inv` ($x = (A^\top A + \delta I)^{-1}(A^\top b + \delta(z - v))$), and `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_z_iff` ($z = S_{\alpha/\delta}(x + v + \delta^{-1} y)$).

## Source & Attribution

- **Title**: *Sorted L1/L2 Minimization for Sparse Signal Recovery*
- **Author(s)**: Chao Wang, Ming Yan, Junjie Yu
- **Copyright**: Copyright © 2023 Chao Wang, Ming Yan, Junjie Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.04125 (`arXiv:2308.04125v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, model formulation, lemma, theorem, toy-example characterization, DC splitting, LP transformation, and ADMM subproblem optimality claim in Sections 2–4 is formalized (Sections 5–6 contain only empirical MATLAB experiments and future-work discussion). Where source claims do not hold as stated, both explicit Lean counterexamples and sharp amended theorems are provided; see [Formalization Notes](#formalization-notes).

## Library Dependencies

* [`PaperLib.Optimization.SparseSphere.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/SparseSphere/Basic.lean): `EuclideanSpace.l1Norm`, `EuclideanSpace.l0Norm`, `EuclideanSpace.l1Norm_le_sqrt_l0Norm_mul_norm`, `EuclideanSpace.norm_le_l1Norm`.
* [`PaperLib.Statistics.HighDimensional.SoftThresholding`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Statistics/HighDimensional/SoftThresholding.lean): `EuclideanSpace.softThreshold` and `EuclideanSpace.proximal_le_forall_iff_eq_softThreshold`.
* [`PaperLib.Analysis.Convex.Majorization`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/Majorization.lean) & `TauCeti`: decreasing rearrangement `TauCeti.decSort`, permutation invariance, and sum identities.
* [`TauCeti.Analysis.Matrix.EuclideanLin`](https://github.com/TauCetiProject/TauCeti/blob/v4.36.0/TauCeti/Analysis/Matrix/EuclideanLin.lean): `Matrix.toEuclideanLin` and adjoint transpose identity.
* [`PaperLib.Optimization.MonotoneEquation.ErrorBound`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/MonotoneEquation/ErrorBound.lean): `MonotoneEquation.minSingularValue`, `MonotoneEquation.minSingularValue_mul_norm_le`, `MonotoneEquation.minSingularValue_pos_of_ker_eq_bot`.

## Module Architecture (`namespace Papers.arxiv_2308_04125`)

1. [`SortedPenalty.lean`](Papers/arxiv_2308_04125/SortedPenalty.lean)
   * Sorted weights `Papers.arxiv_2308_04125.IsSortedWeight` ($0 < \omega_0 \le \dots \le \omega_{n-1} \le 1$, $\omega \ne \mathbf{1}$), decreasing coordinate magnitudes `Papers.arxiv_2308_04125.sortedAbs`, penalty `Papers.arxiv_2308_04125.sortedL1L2`, exponential weight family `Papers.arxiv_2308_04125.expSortedWeight`.
   * Hadamard representation, $L_1/L_2$ specialization ($\omega \equiv 1/2$), scale invariance, continuity away from $0$, radial limit in Eq. (11) (`Papers.arxiv_2308_04125.tendsto_sortedL1L2_add_smul`).
   * Lemma 1 (Eq. (10)): valid lower bound `Papers.arxiv_2308_04125.le_sortedL1L2_of_forall_le`, `Fin 2` and `Fin 4` exponential disproofs of the published upper bound, and adjusted formulations (`Papers.arxiv_2308_04125.sortedL1L2_le_div_mul_sqrt_l0Norm`, `Papers.arxiv_2308_04125.sortedL1L2_le_sqrt_l0Norm_of_le_half`, `Papers.arxiv_2308_04125.sortedL1L2_le_sum_div_one_sub_zero`, `Papers.arxiv_2308_04125.sortedL1L2_le_l0Norm_div_one_sub_zero`).

2. [`ToyExample.lean`](Papers/arxiv_2308_04125/ToyExample.lean)
   * Section 2.1: exact feasible parameterization (`Papers.arxiv_2308_04125.toyMatrix_mul_eq_toyRHS_iff`), uniqueness of $(1, 1, 0, 0)$ for $a \ne -2$, sharpness at $a = -2$, literal 1-based exponential weight failure vs. `Papers.arxiv_2308_04125.toyExpWeight` strict global optimality (`Papers.arxiv_2308_04125.toy_sortedL1L2_strict_min`), and comparisons with $L_1$ (failure at $a = -3$ and uncountably many global minimizers for $a = 4$), $L_1/L_2$, and $L_1 - L_2$.

3. [`AuxiliaryProblem.lean`](Papers/arxiv_2308_04125/AuxiliaryProblem.lean)
   * Extended-real infima `Papers.arxiv_2308_04125.noiseFreeInf` ($s^*$, Eq. (8)) and `Papers.arxiv_2308_04125.kernelInf` ($p^*$, Eq. (9)) (guarding against `sInf ∅ = 0`), solution sets `Papers.arxiv_2308_04125.noiseFreeMinSet`, `Papers.arxiv_2308_04125.kernelMinSet`, `Papers.arxiv_2308_04125.noisyMinSet`, and unbounded minimizing sequences `Papers.arxiv_2308_04125.IsUnboundedMinimizingSeq`.
   * Sharp lower bound `Papers.arxiv_2308_04125.mul_l1Norm_div_one_sub_mul_norm_le_sortedL1L2` and noise-free zero exclusion (`Papers.arxiv_2308_04125.zero_not_mem_noiseFreeMinSet_of_ne_zero`).
   * Lemmas 2, 3, and 4 with disproofs of the omitted $\ker(A) \ne \{0\}$ and $b \in \mathrm{range}(A)$ hypotheses, amended theorems, and $s^* < p^*$ existence (`Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_noiseFreeInf_lt_kernelInf`).

4. [`SolutionExistence.lean`](Papers/arxiv_2308_04125/SolutionExistence.lean)
   * Theorem 3.1: disproofs of missing $b \ne 0$ and the false unscaled threshold, plus repaired qualitative and quantitative zero-exclusion theorems (`Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_eventually`, `Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_of_lt_div_l0Norm`, `Papers.arxiv_2308_04125.zero_not_mem_noisyMinSet_of_lt_div_sqrt_l0Norm`).
   * Spherical section property (Eq. (17): `Papers.arxiv_2308_04125.HasSphericalSectionProp`, `Papers.arxiv_2308_04125.div_one_sub_mul_sqrt_div_le_kernelInf_of_hasSSP`), 5D counterexample refuting Theorem 3.2's published SSP bound (`Papers.arxiv_2308_04125.not_noiseFreeMinSet_nonempty_of_ssp`), and sharp SSP repairs (`Papers.arxiv_2308_04125.noiseFreeMinSet_nonempty_of_ssp_of_le_xi`, `_of_le_half`, `_unconditional`).
   * Theorem 3.3: 3D full-row-rank counterexample (`Papers.arxiv_2308_04125.not_noisyMinSet_nonempty_of_fullRowRank`) and repaired existence theorems in both injective (`Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_ker_eq_bot`) and underdetermined (`Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_noisyInf_lt_lam_mul_kernelInf`, `Papers.arxiv_2308_04125.noisyMinSet_nonempty_of_noiseFreeInf_lt_kernelInf`, SSP variants) regimes, plus joint non-vacuity witness `Papers.arxiv_2308_04125.exists_joint_nonvacuous_witness`.

5. [`Algorithms.lean`](Papers/arxiv_2308_04125/Algorithms.lean)
   * Section 4.1 (Eqs. (24)–(29), Algorithm 1): indicator reformulation, DC splitting, convexity of $G$, unconditional non-convexity of $H$, exact Fréchet gradients (`Papers.arxiv_2308_04125.hasFDerivAt_noiseFreeSplitH_of_strictAnti`), subgradient sign-factor disproof, nonnegative LP equivalence (`Papers.arxiv_2308_04125.noiseFreeSubproblem_iff_nonnegLP`), and simplified-LP counterexample.
   * Section 4.2 (Eqs. (30)–(37), Algorithm 2): noisy DC splitting, convexity/non-convexity, Fréchet gradient, variable splitting, augmented Lagrangian `Papers.arxiv_2308_04125.noisyAugLagrangian`, positive definiteness of `Papers.arxiv_2308_04125.admmNormalMatrix`, exact $x$- and $z$-subproblem optimality (`Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_x_iff_eq_inv`, `Papers.arxiv_2308_04125.isMinOn_noisyAugLagrangian_z_iff`), and disproofs of the published ADMM sign and $\delta^{-1}$ errors.
