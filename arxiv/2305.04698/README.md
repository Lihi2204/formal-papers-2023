# Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths

## Source & Attribution

- **Title**: *Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths*
- **Author(s)**: Abhishek Roy, Sudhan Majhi
- **Copyright**: Copyright © 2023 Abhishek Roy, Sudhan Majhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04698 (`arXiv:2305.04698v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

- **Umbrella module**: [`Papers/arxiv_2305_04698.lean`](Papers/arxiv_2305_04698/) (`Papers.arxiv_2305_04698`)
- **Compiled source**: `Abhishek_MSCS_v7.tex` (`arXiv:2305.04698v1`, lines 16–723 ending at `\end{document}`)
- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Scope

This formalization covers all definitions, multivariable function constructions, multiple shift complementary set (MSCS), Golay complementary set (GCS), and type-II Z-complementary set (ZCS) theorems, corollaries, remarks, worked examples, and peak-to-mean envelope power ratio (PMEPR) bounds in Sections II–III of `arXiv:2305.04698v1`.

The plotted simulation curve in Figure 1 (Section III-B, `PMEPR_MSCS.eps`) and its floating-point decimal peak summary (`5.9465`) are replaced by formal analytical PMEPR upper bounds (`Papers.arxiv_2305_04698.pmepr_eg2Seq_le` and `Papers.arxiv_2305_04698.setPmepr_eg2Seq_le`, proving PMEPR at most `6`) together with an exact closed-form instantaneous-to-average power ratio (IAPR) evaluation (`8 / 3` at $\Delta f \cdot t = 1/6$) and strict PMEPR lower bounds (`Papers.arxiv_2305_04698.iapr_eg2Seq_zero_one_sixth`, `Papers.arxiv_2305_04698.eight_thirds_le_pmepr_eg2Seq_zero`, and `Papers.arxiv_2305_04698.two_lt_setPmepr_eg2Seq`).

## Mathematical Carriers

All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` types:

- **Finite sequences and modular phase alphabets**: `Fin L → ℂ` for complex sequences of length $L$, `Fin p` and `Fin m → Fin p` for base-$p$ digits, `ZMod lam` for modular phase values, and `ZMod.stdAddChar` (`InformationTheory.ComplementarySeq.phaseCode`) for $\omega_\lambda = \exp(2\pi i / \lambda)$.
- **Aperiodic correlation and complementary sets**: `InformationTheory.ComplementarySeq.aperiodicCrossCorr`, `InformationTheory.ComplementarySeq.aperiodicAutoCorr`, `InformationTheory.ComplementarySeq.IsGolayComplementarySet`, `InformationTheory.ComplementarySeq.IsGolayComplementaryPair`, `InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet`, and `InformationTheory.ComplementarySeq.IsTypeIIZComplementarySet` from [`PaperLib.InformationTheory.ComplementarySeq.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Basic.lean).
- **Kronecker product calculus**: `InformationTheory.ComplementarySeq.kroneckerProd`, `InformationTheory.ComplementarySeq.zmodKroneckerAdd`, `InformationTheory.ComplementarySeq.kroneckerFamily`, and the Kronecker composition theorems from [`PaperLib.InformationTheory.ComplementarySeq.Kronecker`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Kronecker.lean).
- **OFDM envelope and PMEPR**: `InformationTheory.ComplementarySeq.ofdmEnvelope`, `InformationTheory.ComplementarySeq.iapr`, `InformationTheory.ComplementarySeq.pmepr`, `InformationTheory.ComplementarySeq.setPmepr`, and the Parseval/modulated-family bounds from [`PaperLib.InformationTheory.ComplementarySeq.Pmepr`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean).

## Module Organization and Source Mapping

| Module | Source Sections & Items | Principal Formalized Content |
| :--- | :--- | :--- |
| [`PaperLib.InformationTheory.ComplementarySeq.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Basic.lean) | Sec. II (Defs. 1–4) | Aperiodic cross-correlation and autocorrelation, double-sum and symmetry identities, GCS/GCP, $(M, L, S)$-MSCS, type-II $(M, L, Z)$-ZCS, positive-lag criteria, conjugation invariance, and modular phase codes |
| [`PaperLib.InformationTheory.ComplementarySeq.Kronecker`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Kronecker.lean) | Sec. III (Eq. (24), Kronecker composition) | Sequence Kronecker product $\mathbf{a} \otimes \mathbf{b}$, modular Kronecker sum, quotient-remainder correlation factorization, and MSCS/GCS/singleton Kronecker composition theorems |
| [`PaperLib.InformationTheory.ComplementarySeq.Pmepr`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean) | Sec. III-A–B (PMEPR, Parseval expansion) | Continuous-time OFDM envelope $P_{\mathbf{a}}(f, \Delta f, t)$, IAPR, PMEPR, set PMEPR, autocorrelation Parseval expansions, frequency-modulated companion family, and universal MSCS/GCS PMEPR bounds |
| [`Multivariable.lean`](Papers/arxiv_2305_04698/Multivariable.lean) | Sec. II-A (`Multivariable Function`) | Base-$p$ vector equivalence `radixVecEquiv`, single-digit updates `radixUpdate`, monomial degree $A^r$ and order-$r$ predicate `IsMultivarOrder`, recursive block flattening `multiBlockEquiv` / `multivarSeq`, and Kronecker splitting |
| [`SinglePrimeMscs.lean`](Papers/arxiv_2305_04698/SinglePrimeMscs.lean) | Sec. III (Theorem 1) | Single-prime multivariable construction `singlePrimePhaseSeq` of size $p$ and length $p^m$, pairwise sequence distinctness, and $(p, p^m, p^{s-1})$-MSCS proof (`thm_main`) |
| [`SinglePrimeMscs.lean`](Papers/arxiv_2305_04698/SinglePrimeMscs.lean) | Sec. III (Corollary 1, Remark 1) | High-lag vanishing for $|\tau| > p^{s-1}$ (`cor_1`) and type-II $(p, p^m, p^m - p^{s-1})$-ZCS property (`remark_typeII_zcs`) |
| [`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean) | Sec. III (Theorem 2, Remark 2, Theorem 3) | Multi-prime construction `multiPrimePhaseSeq` and Kronecker induction (`thm_gen`, `thm_gen_pairwise_ne`), GCS specialization at $s_\alpha = 1$ (`remark_1`), and extended prime-factor construction `extendedMultiPrimePhaseSeq` (`thm_gen_2`, `thm_gen_2_of_pairwise_ne`) |
| [`PmeprBounds.lean`](Papers/arxiv_2305_04698/PmeprBounds.lean) | Sec. III-B (Lemma 1, Lemma 2) | Two-sequence MSCS PMEPR bound (`lemma_xin_pmepr`), repaired $(M, L, S)$-MSCS PMEPR bounds under unit modulus (`lemma_PMEPR`) and total energy $\le ML$ (`lemma_PMEPR_of_energy_le`), and PMEPR bounds for all constructed MSCS and GCS families |
| [`Examples.lean`](Papers/arxiv_2305_04698/Examples.lean) | Sec. III (Example 1, Example 2, Figure 1) | Single-prime $(3, 27, 3)$-MSCS over $\mathbb{Z}_6$ and $\omega_3$ (`eg1Seq`, `eg1Omega3Seq`, PMEPR $\le 9$), extended $(3, 54, 2)$-MSCS (`eg2Seq`, PMEPR $\le 6$), and exact IAPR evaluation $\mathrm{IAPR}(\mathbf{b}^0, f, \Delta f, 1/(6\,\Delta f)) = 8/3$ |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean) | Sec. III (Theorem 2, Theorem 3, Lemma 2, Eq. (34)) | Explicit Lean counterexamples to un-coprime multi-prime MSCS parameters, $m_{k+1} = 2$ and unexponentiated variants of the second construction, unnormalized complex MSCS PMEPR, and the $k = 0$ summation-index offset |

## Formalization Notes

Three statement discrepancies in `arXiv:2305.04698v1` are formally disproved by Lean counterexamples and paired with sharp repaired statements below:

1. Missing prime-distinctness / block-coprimality hypothesis in the multi-prime MSCS construction (Theorem 2).
2. Extension block dimension $m_{k+1} = 1$ and $\omega_\lambda$-phase coding in the second multi-prime construction (Theorem 3).
3. Unimodularity / $\ell^2$-energy normalization in the MSCS PMEPR bound (Lemma 2) and the $k = 0$ summation-index offset in its intermediate modulated envelope identity (Equation (34)).

This section records three mathematical statement discrepancies identified in the compiled LaTeX source of Abhishek Roy and Sudhan Majhi, *Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths* (`arXiv:2305.04698v1`, submitted `2023-05-08`, `Abhishek_MSCS_v7.tex`, compiled lines 16–723 ending at `\end{document}`). Every item below is verified by an explicit Lean 4 counterexample on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean) and is paired with a sharp repaired theorem.

---

### 1. Missing prime-distinctness / block-coprimality condition in the multi-prime MSCS construction

- **Source location**: Section III, Theorem 2 (lines 447–464) and its proof (lines 538–554) in `Abhishek_MSCS_v7.tex` (`arXiv:2305.04698v1`).
- **Source statement**: Theorem 2 states: *"Let $p_1, p_2, \dots, p_k$ be $k$ primes and $\lambda$ be a positive integer such that $p_\alpha \mid \lambda, \forall \alpha = 1, 2, \dots, k$"* (without requiring the primes $p_\alpha$ to be distinct, unlike Theorem 3 which explicitly assumes $(k+1)$ distinct primes), and concludes that $\{\omega_\lambda^{a^{\bm{\gamma}}}\}$ is a $\bigl(\prod_{\alpha=1}^k p_\alpha, \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, \prod_{\alpha=1}^k p_\alpha^{s_\alpha - 1}\bigr)$-MSCS (note also that the linear sum in Equation (18), line 452, is written from $i = s_\alpha$ to $m_\alpha$ with $1 \le s_\alpha \le m_\alpha$ implicit).
- **Discrepancy**: In the Kronecker induction step from $k = n$ to $k = n + 1$ (lines 546–553), when $L_2 = \prod_{\alpha=1}^n p_\alpha^{m_\alpha}$ does not divide $\tau = \beta \prod_{\alpha=1}^{n+1} p_\alpha^{s_\alpha - 1}$, the argument requires $\prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1} \nmid \beta$, which holds for all $\beta$ not divisible by $\prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1}$ if and only if
  \[
    \gcd\!\left(p_{n+1}^{s_{n+1} - 1},\; \prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1}\right) \;=\; 1.
  \]
  If two blocks share a prime factor with $s_{n+1} > 1$ and $m_\alpha - s_\alpha + 1 \ge 1$, this coprimality fails and the constructed family need not be an MSCS. Specifically, taking $k = 2$, $(p_1, p_2) = (2, 2)$, $\lambda = 2$, $(m_1, m_2) = (1, 2)$, $(s_1, s_2) = (1, 2)$, $\pi_1 = \mathrm{id}$, $\pi_2 = \mathrm{id}$, $g = 0$, $g_0 = 0$, and $h = 0$ yields the four distinct binary phase-coded sequences $a^{(\gamma_1, \gamma_2)}(v_1, u_1, u_2) = v_1 \gamma_1 + u_2 \gamma_2 \pmod{2}$ of length $8$, whose aperiodic autocorrelation sum at shift $\tau = 2$ (a non-zero multiple of $S = 2^0 \cdot 2^1 = 2$) equals $16 \ne 0$.
- **Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.thmGenCounterSeq`: the four binary phase-coded sequences of length $8$, shown equal pointwise to `Papers.arxiv_2305_04698.multiPrimePhaseSeq` by `thmGenCounterSeq_eq_multiPrimePhaseSeq`.
  - `Papers.arxiv_2305_04698.injective_thmGenCounterSeq`: proves all four sequences are pairwise distinct.
  - `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGenCounterSeq_two`: proves $\sum_{\gamma=0}^3 \rho(\mathbf{a}^\gamma)(2) = 16$.
  - `Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq` and `not_isMscs_multiPrimePhaseSeq_counterexample`: disproves `InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet 4 8 2` directly on both `thmGenCounterSeq` and `multiPrimePhaseSeq`.
- **Repaired theorems** ([`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean)):
  - `Papers.arxiv_2305_04698.thm_gen`: proves the exact $\bigl(\prod_\alpha p_\alpha, \prod_\alpha p_\alpha^{m_\alpha}, \prod_\alpha p_\alpha^{s_\alpha - 1}\bigr)$-MSCS conclusion under the sharp block-coprimality condition `∀ n, ∀ hn : n + 1 < k, Nat.Coprime (p ⟨n + 1, hn⟩ ^ (s ⟨n + 1, hn⟩ - 1)) (∏ j : Fin (n + 1), p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1))`.
  - `Papers.arxiv_2305_04698.thm_gen_pairwise_ne`: proves the specialization when the primes $p_1, \dots, p_k$ are pairwise distinct (`Pairwise (fun α β ↦ p α ≠ p β)`).
  - `Papers.arxiv_2305_04698.remark_1`: proves (for Remark 2) that when $s_\alpha = 1$ for all $\alpha$, the coprimality condition holds automatically ($p_{n+1}^0 = 1$) without prime distinctness, yielding a Golay complementary set.

---

### 2. Dimension $m_{k+1} = 1$ and phase exponentiation in the second multi-prime MSCS construction

- **Source location**: Section III, Theorem 3 (lines 566–568) and its proof (lines 571–580) in `Abhishek_MSCS_v7.tex` (`arXiv:2305.04698v1`).
- **Source statement**: Theorem 3 states that $\{b^{\bm{\gamma}} : \bm{\gamma} \in \mathbb{Z}_{p_1} \times \cdots \times \mathbb{Z}_{p_k}\}$ is a $\bigl(\prod_{\alpha=1}^k p_\alpha, p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, p_{k+1}\bigr)$-MSCS, where $b^{\bm{\gamma}} : \mathbb{Z}_{p_1}^{m_1} \times \mathbb{Z}_{p_2}^{m_2} \times \cdots \times \mathbb{Z}_{p_{k+1}}^{m_{k+1}} \to \mathbb{Z}_\lambda$ is defined by $b^{\bm{\gamma}} = a^{\bm{\gamma}} + g_{p_{k+1}, 1} v_{p_{k+1}, 1} + g_{p_{k+1}}$.
- **Discrepancy**: Two conventions in the statement require precision:
  1. **Extension block exponent $m_{k+1} = 1$**: The domain of $b^{\bm{\gamma}}$ is written with an unrestricted exponent $m_{k+1}$, whereas the formula $b^{\bm{\gamma}} = a^{\bm{\gamma}} + g_{p_{k+1}, 1} v_{p_{k+1}, 1} + g_{p_{k+1}}$ depends only on the single coordinate $v_{p_{k+1}, 1} \in \mathbb{Z}_{p_{k+1}}$, the stated sequence length is $p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, and the proof writes $b^{\bm{\gamma}} = f_{p_{k+1}} \otimes a^{\bm{\gamma}}$ with $f_{p_{k+1}}$ of length $p_{k+1}$. If $m_{k+1} = 2$ (extending the domain to $\mathbb{Z}_{p_1}^{m_1} \times \cdots \times \mathbb{Z}_{p_{k+1}}^2$ of length $p_{k+1}^2 \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$ in the paper's Kronecker block order $f_{p_{k+1}} \otimes a^{\bm{\gamma}}$), the resulting sequences fail to form an MSCS with shift $p_{k+1}$: for $k = 1$, $p_1 = 2, m_1 = 1, s_1 = 1$, $p_2 = 3, m_2 = 2$, $\lambda = 6$, and $g_{3,1} = g_3 = 0$, the two phase-coded sequences of length $18$ have autocorrelation sum $24 \ne 0$ at $\tau = 6$.
  2. **Complex $\omega_\lambda$-phase coding**: Unlike Theorem 1 and Theorem 2, which write $\{\omega_\lambda^{a^{\bm{\gamma}}}\}$, Theorem 3 writes $\{b^{\bm{\gamma}}\}$ for the set of sequences. Taken literally as unexponentiated $\mathbb{Z}_\lambda$-valued sequences cast into $\mathbb{C}$ (for $k = 1, p_1 = 2, m_1 = 1, s_1 = 1, p_2 = 3, m_2 = 1, \lambda = 6, g_{3,1} = 0, g_3 = 1$, in the Kronecker block order $f_{p_2} \otimes a^{\bm{\gamma}}$), the autocorrelation sum at $\tau = 3$ equals $15 \ne 0$.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.thmGen2CounterSeqM2`, `thmGen2CounterSeqM2_eq_phaseCode_multivarSeq`, `injective_thmGen2CounterSeqM2`, `sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six`, `not_isMscs_thmGen2CounterSeqM2`: refutes the $(2, 18, 3)$-MSCS property when $m_2 = 2$.
  - `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`, `thmGen2CounterSeqUnexp_eq_natCast_multivarSeq`, `injective_thmGen2CounterSeqUnexp`, `sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three`, `not_isMscs_thmGen2CounterSeqUnexp`: refutes the $(2, 6, 3)$-MSCS property for unexponentiated $b^{\bm{\gamma}}$.
- **Repaired theorems** ([`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean)):
  - `Papers.arxiv_2305_04698.thm_gen_2` and `Papers.arxiv_2305_04698.thm_gen_2_of_pairwise_ne`: proves the $\bigl(\prod_{\alpha=1}^k p_\alpha, p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, p_{k+1}\bigr)$-MSCS property for $\omega_\lambda^{b^{\bm{\gamma}}}$ with $m_{k+1} = 1$ (i.e., $v_{p_{k+1}} \in \mathbb{Z}_{p_{k+1}}$).

---

### 3. Amplitude / $\ell^2$-energy normalization in the MSCS PMEPR bound and summation-index offset in Equation (34)

- **Source location**: Section III-B, Lemma 2 (lines 608–610) and Equation (34) in its proof (lines 614–619), as well as the cited two-sequence statement in Lemma 1 (citing Xin and Fair, 2004; lines 604–606), in `Abhishek_MSCS_v7.tex` (`arXiv:2305.04698v1`).
- **Source statement**: Lemma 2 states: *"If $\mathbf{x}$ is a sequence of a $(M, L, S)$-MSCS, then $\text{PMEPR}(\mathbf{x})$ is upper bounded by $M S$."* In the proof (Equation (34), lines 614–619), the modulated envelope power sum is written as
  \[
    \sum_{u=0}^{S-1} |P_{\mathbf{a}_i^u}(t)|^2
    \;=\; LS + 2\,\mathcal{R}\!\left(\sum_{k=0}^{L-1} \rho(\mathbf{a}_i)(k)\,z^{f_k} \sum_{u=0}^{S-1} \zeta^{ku}\right).
  \]
- **Discrepancy**:
  1. **Missing unit-modulus / $\ell^2$-energy normalization**: Although Section III-A introduces PMEPR for $\mathbb{Z}_\lambda$-valued phase sequences (whose complex entries $\omega_\lambda^{x_j}$ have unit modulus), Definition 3 defines $(M, L, S)$-MSCSs for general complex-valued sequences. Scaling a complex MSCS by a constant $c > 1$ preserves the MSCS property ($\sum_i \rho(c\mathbf{a}_i)(\tau) = |c|^2 \sum_i \rho(\mathbf{a}_i)(\tau) = 0$) while multiplying $\mathrm{IAPR}$ and $\mathrm{PMEPR}$ by $|c|^2$. For instance, for $M = 2, L = 2, S = 1$, the pair $\mathbf{a}_0 = (3, 0)$, $\mathbf{a}_1 = (0, 3)$ is a $(2, 2, 1)$-MSCS ($\rho(\mathbf{a}_0)(1) = \rho(\mathbf{a}_1)(1) = 0$), yet $\mathrm{IAPR}_{\mathbf{a}_0}(0, 1, 0) = |3 + 0|^2 / 2 = 9/2 > 2$. The bound $\mathrm{PMEPR}(\mathbf{a}_i) \le M S$ holds whenever $|a_{i,j}| = 1$ for all $i, j$ (and more generally whenever the total energy satisfies $\sum_{i=0}^{M-1} \sum_{j=0}^{L-1} |a_{i,j}|^2 \le M L$).
  2. **Summation lower limit $k = 0$ and phase factor in Equation (34)**: In the folded autocorrelation identity (line 617), the zero-lag term $\rho(\mathbf{a}_i)(0) = L$ is already separated into the leading $LS$ term (after summing over $u = 0, \dots, S-1$), so the remaining sum over $k$ must start at $k = 1$ rather than $k = 0$ (starting at $k = 0$ double-counts $\rho(\mathbf{a}_i)(0)$, yielding $3LS$ instead of $LS$ at $L = 1, S = 1, t = 0$), and the Fourier kernel is $\exp(-2\pi i k \Delta f t)$ (cancelling the carrier frequency $f$ in $f_k = f + k \Delta f$) with $\zeta^{-ku}$ in place of $\zeta^{ku}$.
- **Lean counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.pmeprCounterFamily`, `injective_pmeprCounterFamily`, `isMscs_pmeprCounterFamily`, `iapr_pmeprCounterFamily_zero`, `not_pmepr_le_pmeprCounterFamily`: constructs the $(2, 2, 1)$-MSCS $\mathbf{a}_0 = (3, 0), \mathbf{a}_1 = (0, 3)$ and proves $\neg (\mathrm{PMEPR}(\mathbf{a}_0, 0, 1) \le 2 \cdot 1)$.
  - `Papers.arxiv_2305_04698.eq34_zero_index_discrepancy` and `eq34_actual_envelope_sum_one`: verifies that at $L = 1, S = 1$, starting the sum at $k = 0$ yields $3 \ne 1$ whereas starting at $k = 1$ matches the actual modulated envelope sum $1$.
- **Repaired theorems** ([`PmeprBounds.lean`](Papers/arxiv_2305_04698/PmeprBounds.lean), [`PaperLib/InformationTheory/ComplementarySeq/Pmepr.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean)):
  - `InformationTheory.ComplementarySeq.norm_ofdmEnvelope_sq_eq_re_sum` and `InformationTheory.ComplementarySeq.sum_norm_ofdmEnvelope_sq_freqModSeq`: proves the exact $k = 1$ folded Parseval expansion and modulated envelope energy conservation $\sum_{i,u} |P_{\mathbf{a}_i^u}(f, \Delta f, t)|^2 = S \sum_{i,j} |a_{i,j}|^2$.
  - `Papers.arxiv_2305_04698.lemma_PMEPR`, `setPmepr_lemma_PMEPR`, `lemma_xin_pmepr`, `setPmepr_lemma_xin`: proves $\mathrm{PMEPR} \le M S$ (and $\le 2 S$) under entrywise unit modulus $|a_{i,j}| = 1$.
  - `Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le` and `setPmepr_lemma_PMEPR_of_energy_le`: proves $\mathrm{PMEPR} \le M S$ under the sharp total $\ell^2$-energy hypothesis $\sum_{i,j} |a_{i,j}|^2 \le M L$.

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2305_04698
```
