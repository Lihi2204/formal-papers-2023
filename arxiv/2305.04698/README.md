# Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths*
- **Author(s)**: Abhishek Roy, Sudhan Majhi
- **Copyright**: Copyright © 2023 Abhishek Roy, Sudhan Majhi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04698 (`arXiv:2305.04698v2`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

- **Lean modules**: [`Papers/arxiv_2305_04698/`](Papers/arxiv_2305_04698/) (`Papers.arxiv_2305_04698.*`)
- **Compiled source**: `Abhishek_MSCS_v7.tex` (`arXiv:2305.04698v2`, lines 16–723 ending at `\end{document}`)
- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

## Scope

This formalization covers all definitions, multivariable function constructions, multiple shift complementary set (MSCS), Golay complementary set (GCS), and type-II Z-complementary set (ZCS) theorems, corollaries, remarks, worked examples, and peak-to-mean envelope power ratio (PMEPR) bounds in Sections II–III of `arXiv:2305.04698v2`.

The plotted simulation curve in Figure 1 (Section III-B, `PMEPR_MSCS.eps`) and its floating-point decimal peak summary (`5.9465`) are replaced by proved analytical PMEPR bounds $5.94 \le \mathrm{PMEPR} \le 6$: upper bounds (`Papers.arxiv_2305_04698.pmepr_eg2Seq_le` and `Papers.arxiv_2305_04698.setPmepr_eg2Seq_le`, proving PMEPR at most `6`), an exact closed-form instantaneous-to-average power ratio (IAPR) evaluation (`8 / 3` at $\Delta f \cdot t = 1/6$ in `Papers.arxiv_2305_04698.iapr_eg2Seq_zero_one_sixth`, `eight_thirds_le_pmepr_eg2Seq_zero`, and `two_lt_setPmepr_eg2Seq`), and a sharp analytical lower bound `5.94 ≤ PMEPR` at $\Delta f \cdot t = 13/54$ (`Papers.arxiv_2305_04698.five_point_nine_four_le_iapr_eg2Seq_zero`, `five_point_nine_four_le_pmepr_eg2Seq_zero`, and `five_point_nine_four_le_setPmepr_eg2Seq`).

## Mathematical Carriers

All definitions and theorems are stated on canonical `Mathlib` and `PaperLib` types:

- **Finite sequences and modular phase alphabets**: `Fin L → ℂ` for complex sequences of length $L$, `Fin p` and `Fin m → Fin p` for base-$p$ digits, `ZMod lam` for modular phase values, and `ZMod.stdAddChar` (`PaperLib.InformationTheory.ComplementarySeq.phaseCode`) for $\omega_\lambda = \exp(2\pi i / \lambda)$.
- **Aperiodic correlation and complementary sets**: `aperiodicCrossCorr`, `aperiodicAutoCorr`, `IsGolayComplementarySet`, `IsGolayComplementaryPair`, `IsMultipleShiftComplementarySet`, and `IsTypeIIZComplementarySet` from [`PaperLib.InformationTheory.Coding.ComplementarySeq.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Basic.lean).
- **Kronecker product calculus**: `kroneckerProd`, `zmodKroneckerAdd`, `kroneckerFamily`, and the Kronecker composition theorems from [`PaperLib.InformationTheory.Coding.ComplementarySeq.Kronecker`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Kronecker.lean).
- **OFDM envelope and PMEPR**: `ofdmEnvelope`, `iapr`, `pmepr`, `setPmepr`, and the Parseval/modulated-family bounds from [`PaperLib.InformationTheory.Coding.ComplementarySeq.Pmepr`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean).

## Module Organization and Source Mapping

| Module | Source Sections & Items | Principal Formalized Content |
| :--- | :--- | :--- |
| [`PaperLib.InformationTheory.Coding.ComplementarySeq.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Basic.lean) | Sec. II (Defs. 1–4) | Aperiodic cross-correlation and autocorrelation, double-sum and symmetry identities, GCS/GCP, $(M, L, S)$-MSCS, type-II $(M, L, Z)$-ZCS, positive-lag criteria, conjugation invariance, and modular phase codes |
| [`PaperLib.InformationTheory.Coding.ComplementarySeq.Kronecker`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Kronecker.lean) | Sec. III (Eq. (24), Kronecker composition) | Sequence Kronecker product $\mathbf{a} \otimes \mathbf{b}$, modular Kronecker sum, quotient-remainder correlation factorization, and MSCS/GCS/singleton Kronecker composition theorems |
| [`PaperLib.InformationTheory.Coding.ComplementarySeq.Pmepr`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean) | Sec. III-A–B (PMEPR, Parseval expansion) | Continuous-time OFDM envelope $P_{\mathbf{a}}(f, \Delta f, t)$, IAPR, PMEPR, set PMEPR, autocorrelation Parseval expansions, frequency-modulated companion family, and universal MSCS/GCS PMEPR bounds |
| [`Multivariable.lean`](Papers/arxiv_2305_04698/Multivariable.lean) | Sec. II-A (`Multivariable Function`) | Base-$p$ vector equivalence `radixVecEquiv`, single-digit updates `radixUpdate`, monomial degree $A^r$ and order-$r$ predicate `IsMultivarOrder`, recursive block flattening `multiBlockEquiv` / `multivarSeq`, and Kronecker splitting |
| [`SinglePrimeMscs.lean`](Papers/arxiv_2305_04698/SinglePrimeMscs.lean) | Sec. III (Theorem 1) | Single-prime multivariable construction `singlePrimePhaseSeq` of size $p$ and length $p^m$, pairwise sequence distinctness, and $(p, p^m, p^{s-1})$-MSCS proof (`thm_main`) |
| [`SinglePrimeMscs.lean`](Papers/arxiv_2305_04698/SinglePrimeMscs.lean) | Sec. III (Corollary 1, Remark 1) | High-lag vanishing for $|\tau| > p^{s-1}$ (`cor_1`) and type-II $(p, p^m, p^m - p^{s-1})$-ZCS property (`remark_typeII_zcs`) |
| [`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean) | Sec. III (Theorem 2, Remark 2, Theorem 3) | Multi-prime construction `multiPrimePhaseSeq` and Kronecker induction (`thm_gen`, `thm_gen_pairwise_ne`), GCS specialization at $s_\alpha = 1$ (`remark_1`), and extended prime-factor construction `extendedMultiPrimePhaseSeq` (`thm_gen_2`, `thm_gen_2_of_pairwise_ne`) |
| [`PmeprBounds.lean`](Papers/arxiv_2305_04698/PmeprBounds.lean) | Sec. III-B (Lemma 1, Lemma 2) | Two-sequence MSCS PMEPR bound (`lemma_xin_pmepr`), normalized $(M, L, S)$-MSCS PMEPR bounds under unit modulus (`lemma_PMEPR`) and total energy $\le ML$ (`lemma_PMEPR_of_energy_le`), and PMEPR bounds for all constructed MSCS and GCS families |
| [`Examples.lean`](Papers/arxiv_2305_04698/Examples.lean) | Sec. III (Example 1, Example 2, Figure 1) | Single-prime $(3, 27, 3)$-MSCS over $\mathbb{Z}_6$ and $\omega_3$ (`eg1Seq`, `eg1Omega3Seq`, PMEPR $\le 9$), extended $(3, 54, 2)$-MSCS (`eg2Seq`, PMEPR $\le 6$), exact $\mathrm{IAPR}(\mathbf{b}^0, f, \Delta f, 1/(6\,\Delta f)) = 8/3$, and analytical lower bound $5.94 \le \mathrm{PMEPR}$ at $\Delta f \cdot t = 13/54$ |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean) | Sec. III (Theorem 2, Theorem 3, Lemma 2, Eq. (34)) | Concrete Lean witnesses for un-coprime multi-prime MSCS parameters, $m_{k+1} = 2$ and unexponentiated readings of Theorem 3, unnormalized complex MSCS PMEPR, and the $k = 0$ summation-index offset in Eq. (34) |

## Formalization Notes

This section records one mathematical hypothesis repair (Theorem 2) together with convention, domain-exponent, normalization, and summation-index clarifications (Theorem 3, Lemmas 1–2, Equation (34), and Example 2) relative to the compiled LaTeX source of Abhishek Roy and Sudhan Majhi, *Direct Constructions of Multiple Shift Complementary Sets of Flexible Lengths* (`arXiv:2305.04698v2`, submitted `2023-05-08`, `Abhishek_MSCS_v7.tex`, compiled lines 16–723 ending at `\end{document}`). Supporting Lean witnesses and counterexamples are formalized on canonical carriers in [`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean) alongside the sharp proved theorems:

1. **Mathematical hypothesis repair in Theorem 2**: missing prime-distinctness / block-coprimality hypothesis (`Abhishek_MSCS_v7.tex:447-464`).
2. **Notation and domain-exponent clarification in Theorem 3**: extension block exponent $m_{k+1} = 1$ and $\omega_\lambda$-phase coding (`Abhishek_MSCS_v7.tex:566-568`).
3. **Implicit normalization and index-offset clarification in Lemmas 1–2 and Equation (34)**: unimodularity / $\ell^2$-energy normalization for PMEPR and the $k = 1$ summation-index start in Equation (34) (`Abhishek_MSCS_v7.tex:604-627`).
4. **Analytical replacement for Figure 1's numerical peak in Example 2**: proved bounds $5.94 \le \mathrm{PMEPR} \le 6$ in place of the floating-point simulation peak `5.9465` (`Abhishek_MSCS_v7.tex:630-640`).

---

### 1. Missing prime-distinctness / block-coprimality condition in Theorem 2

- **Source location**: Section III, Theorem 2 (`Abhishek_MSCS_v7.tex:447-464`) and its proof (`Abhishek_MSCS_v7.tex:538-554`).
- **Source statement**: Theorem 2 states: *"Let $p_1, p_2, \dots, p_k$ be $k$ primes and $\lambda$ be a positive integer such that $p_\alpha \mid \lambda, \forall \alpha = 1, 2, \dots, k$"* (without requiring the primes $p_\alpha$ to be distinct, unlike Theorem 3 which explicitly assumes $(k+1)$ distinct primes), and concludes that $\{\omega_\lambda^{a^{\bm{\gamma}}}\}$ is a $\bigl(\prod_{\alpha=1}^k p_\alpha, \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, \prod_{\alpha=1}^k p_\alpha^{s_\alpha - 1}\bigr)$-MSCS (the linear sum in Equation (18), line 452, runs from $i = s_\alpha$ to $m_\alpha$ with $1 \le s_\alpha \le m_\alpha$, which is also stated explicitly in Table I at line 480).
- **Discrepancy**: In the Kronecker induction step from $k = n$ to $k = n + 1$ (lines 546–553), when $L_2 = \prod_{\alpha=1}^n p_\alpha^{m_\alpha}$ does not divide $\tau = \beta \prod_{\alpha=1}^{n+1} p_\alpha^{s_\alpha - 1}$, the argument requires $\prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1} \nmid \beta$, which holds for all $\beta$ not divisible by $\prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1}$ if and only if
  \[
    \gcd\!\left(p_{n+1}^{s_{n+1} - 1},\; \prod_{\alpha=1}^n p_\alpha^{m_\alpha - s_\alpha + 1}\right) \;=\; 1.
  \]
  If two blocks share a prime factor with $s_{n+1} > 1$ and $m_\alpha - s_\alpha + 1 \ge 1$, this coprimality fails and the constructed family need not be an MSCS. Specifically, taking $k = 2$, $(p_1, p_2) = (2, 2)$, $\lambda = 2$, $(m_1, m_2) = (1, 2)$, $(s_1, s_2) = (1, 2)$, $\pi_1 = \mathrm{id}$, $\pi_2 = \mathrm{id}$, $g = 0$, $g_0 = 0$, and $h = 0$ yields four distinct binary phase-coded sequences $a^{(\gamma_1, \gamma_2)}(v_1, u_1, u_2) = v_1 \gamma_1 + u_2 \gamma_2 \pmod{2}$ of length $8$, whose aperiodic autocorrelation sum at shift $\tau = 2$ (a non-zero multiple of $S = 2^0 \cdot 2^1 = 2$) equals $16 \ne 0$.
- **Lean counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.thmGenCounterSeq`: the four binary phase-coded sequences of length $8$, shown equal pointwise to `Papers.arxiv_2305_04698.multiPrimePhaseSeq` by `thmGenCounterSeq_eq_multiPrimePhaseSeq`.
  - `Papers.arxiv_2305_04698.injective_thmGenCounterSeq`: proves all four sequences are pairwise distinct.
  - `Papers.arxiv_2305_04698.sum_aperiodicAutoCorr_thmGenCounterSeq_two`: proves $\sum_{\gamma=0}^3 \rho(\mathbf{a}^\gamma)(2) = 16$.
  - `Papers.arxiv_2305_04698.not_isMscs_thmGenCounterSeq` and `not_isMscs_multiPrimePhaseSeq_counterexample`: disproves `PaperLib.InformationTheory.ComplementarySeq.IsMultipleShiftComplementarySet 4 8 2` directly on both `thmGenCounterSeq` and `multiPrimePhaseSeq`.
- **Repaired theorems** ([`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean)):
  - `Papers.arxiv_2305_04698.thm_gen`: proves the exact $\bigl(\prod_\alpha p_\alpha, \prod_\alpha p_\alpha^{m_\alpha}, \prod_\alpha p_\alpha^{s_\alpha - 1}\bigr)$-MSCS conclusion under the sharp block-coprimality condition `∀ n, ∀ hn : n + 1 < k, Nat.Coprime (p ⟨n + 1, hn⟩ ^ (s ⟨n + 1, hn⟩ - 1)) (∏ j : Fin (n + 1), p ⟨j.val, by omega⟩ ^ (m ⟨j.val, by omega⟩ - s ⟨j.val, by omega⟩ + 1))`.
  - `Papers.arxiv_2305_04698.thm_gen_pairwise_ne`: proves the specialization when the primes $p_1, \dots, p_k$ are pairwise distinct (`Pairwise (fun α β ↦ p α ≠ p β)`).
  - `Papers.arxiv_2305_04698.remark_1`: proves (for Remark 2) that when $s_\alpha = 1$ for all $\alpha$, the coprimality condition holds automatically ($p_{n+1}^0 = 1$) without prime distinctness, yielding a Golay complementary set.

---

### 2. Extension exponent $m_{k+1} = 1$ and $\omega_\lambda$-phase coding conventions in Theorem 3

- **Source location**: Section III, Theorem 3 (`Abhishek_MSCS_v7.tex:566-568`) and its proof (`Abhishek_MSCS_v7.tex:571-580`).
- **Source statement**: Theorem 3 states that $\{b^{\bm{\gamma}} : \bm{\gamma} \in \mathbb{Z}_{p_1} \times \cdots \times \mathbb{Z}_{p_k}\}$ is a $\bigl(\prod_{\alpha=1}^k p_\alpha, p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, p_{k+1}\bigr)$-MSCS, where $b^{\bm{\gamma}} : \mathbb{Z}_{p_1}^{m_1} \times \mathbb{Z}_{p_2}^{m_2} \times \cdots \times \mathbb{Z}_{p_{k+1}}^{m_{k+1}} \to \mathbb{Z}_\lambda$ is defined by $b^{\bm{\gamma}} = a^{\bm{\gamma}} + g_{p_{k+1}, 1} v_{p_{k+1}, 1} + g_{p_{k+1}}$.
- **Clarification**: Two notations in the theorem statement reflect standing conventions of the paper:
  1. **Extension block exponent $m_{k+1} = 1$**: Although the domain signature writes $\mathbb{Z}_{p_{k+1}}^{m_{k+1}}$, the defining formula $b^{\bm{\gamma}} = a^{\bm{\gamma}} + g_{p_{k+1}, 1} v_{p_{k+1}, 1} + g_{p_{k+1}}$ depends only on the single variable $v_{p_{k+1}, 1} \in \mathbb{Z}_{p_{k+1}}$, the stated sequence length is $p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}$, Table I (`Abhishek_MSCS_v7.tex:482`) lists $m_\alpha \ge 1$ only for $\alpha = 1, \dots, k$, and the proof (`Abhishek_MSCS_v7.tex:572`) writes $b^{\bm{\gamma}} = f_{p_{k+1}} \otimes a^{\bm{\gamma}}$ with $f_{p_{k+1}}$ of length $p_{k+1}$. For completeness, `ErrataCounterexamples.lean` verifies that taking $m_{k+1} = 2$ (for $k = 1$, $p_1 = 2, m_1 = 1, s_1 = 1$, $p_2 = 3, m_2 = 2$, $\lambda = 6$, and $g_{3,1} = g_3 = 0$, giving length $18$ in the Kronecker order $f_{p_2} \otimes a^{\bm{\gamma}}$) yields autocorrelation sum $24 \ne 0$ at $\tau = 6$.
  2. **Complex $\omega_\lambda$-phase coding**: Consistent with Section II-A (`Abhishek_MSCS_v7.tex:243`) and Section III-A (`Abhishek_MSCS_v7.tex:593`), where the authors identify $\mathbf{x}$ and $\psi(\mathbf{x}) = \omega_\lambda^{\mathbf{x}}$ whenever clear from context, `{b^{\bm{\gamma}}}` denotes the $\omega_\lambda$-phase-coded sequences $\{\omega_\lambda^{b^{\bm{\gamma}}}\}$ rather than unexponentiated $\mathbb{Z}_\lambda$ residues cast into $\mathbb{C}$ (`ErrataCounterexamples.lean` records that unexponentiated residues for $k = 1, p_1 = 2, m_1 = 1, s_1 = 1, p_2 = 3, m_2 = 1, \lambda = 6, g_{3,1} = 0, g_3 = 1$ have autocorrelation sum $15 \ne 0$ at $\tau = 3$).
- **Lean witnesses** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.thmGen2CounterSeqM2`, `thmGen2CounterSeqM2_eq_phaseCode_multivarSeq`, `injective_thmGen2CounterSeqM2`, `sum_aperiodicAutoCorr_thmGen2CounterSeqM2_six`, `not_isMscs_thmGen2CounterSeqM2`: verifies why $m_2 = 2$ does not satisfy the $(2, 18, 3)$-MSCS property.
  - `Papers.arxiv_2305_04698.thmGen2CounterSeqUnexp`, `thmGen2CounterSeqUnexp_eq_natCast_multivarSeq`, `injective_thmGen2CounterSeqUnexp`, `sum_aperiodicAutoCorr_thmGen2CounterSeqUnexp_three`, `not_isMscs_thmGen2CounterSeqUnexp`: verifies why unexponentiated $b^{\bm{\gamma}}$ does not satisfy the $(2, 6, 3)$-MSCS property.
- **Formalized theorems** ([`MultiPrimeMscs.lean`](Papers/arxiv_2305_04698/MultiPrimeMscs.lean)):
  - `Papers.arxiv_2305_04698.thm_gen_2` and `Papers.arxiv_2305_04698.thm_gen_2_of_pairwise_ne`: proves the $\bigl(\prod_{\alpha=1}^k p_\alpha, p_{k+1} \prod_{\alpha=1}^k p_\alpha^{m_\alpha}, p_{k+1}\bigr)$-MSCS property for $\omega_\lambda^{b^{\bm{\gamma}}}$ with $m_{k+1} = 1$ (i.e., $v_{p_{k+1}} \in \mathbb{Z}_{p_{k+1}}$).

---

### 3. Implicit normalization in Lemmas 1–2 and summation-index start in Equation (34)

- **Source location**: Section III-B, Lemma 1 (citing Xin and Fair, 2004; `Abhishek_MSCS_v7.tex:604-606`), Lemma 2 (`Abhishek_MSCS_v7.tex:608-610`), and Equation (34) (`Abhishek_MSCS_v7.tex:614-619`).
- **Source statement**: Lemma 2 states: *"If $\mathbf{x}$ is a sequence of a $(M, L, S)$-MSCS, then $\text{PMEPR}(\mathbf{x})$ is upper bounded by $M S$."* In Equation (34), the modulated envelope power sum is printed as
  \[
    \sum_{u=0}^{S-1} |P_{\mathbf{a}_i^u}(t)|^2
    \;=\; LS + 2\,\mathcal{R}\!\left(\sum_{k=0}^{L-1} \rho(\mathbf{a}_i)(k)\,z^{f_k} \sum_{u=0}^{S-1} \zeta^{ku}\right).
  \]
- **Clarification**:
  1. **Unit-modulus / $\ell^2$-energy normalization**: Section III-A (`Abhishek_MSCS_v7.tex:585-593`) defines PMEPR with denominator $L$ for $\mathbb{Z}_\lambda$-valued phase sequences (whose complex entries $\omega_\lambda^{x_j}$ have unit modulus, hence mean power $L$). Because Definition 3 (`Abhishek_MSCS_v7.tex:223-229`) permits general complex-valued sequences, scaling a complex MSCS by $c > 1$ preserves the MSCS property while scaling $\mathrm{IAPR}$ and $\mathrm{PMEPR}$ by $|c|^2$ (for instance, $\mathbf{a}_0 = (3, 0), \mathbf{a}_1 = (0, 3)$ is a $(2, 2, 1)$-MSCS with $\mathrm{IAPR}_{\mathbf{a}_0}(0, 1, 0) = 9/2 > 2$). The bound $\mathrm{PMEPR}(\mathbf{a}_i) \le M S$ holds whenever $|a_{i,j}| = 1$ for all $i, j$ (which covers all phase-coded constructions in the paper) and more generally whenever $\sum_{i=0}^{M-1} \sum_{j=0}^{L-1} |a_{i,j}|^2 \le M L$ with $0 < L$.
  2. **Summation lower limit $k = 1$ and phase factor in Equation (34)**: In the folded autocorrelation identity (`Abhishek_MSCS_v7.tex:617`), the zero-lag term $\rho(\mathbf{a}_i)(0) = L$ is already separated into the leading $LS$ term (after summing over $u = 0, \dots, S-1$), so the remaining sum over $k$ starts at $k = 1$ rather than $k = 0$ (starting at $k = 0$ double-counts $\rho(\mathbf{a}_i)(0)$, giving $3$ instead of $1$ at $L = 1, S = 1, t = 0$), and the carrier frequency $f$ cancels in the Fourier kernel, leaving $\exp(-2\pi i k \Delta f t)\,\zeta^{-ku}$.
- **Lean witnesses** ([`ErrataCounterexamples.lean`](Papers/arxiv_2305_04698/ErrataCounterexamples.lean)):
  - `Papers.arxiv_2305_04698.pmeprCounterFamily`, `injective_pmeprCounterFamily`, `isMscs_pmeprCounterFamily`, `iapr_pmeprCounterFamily_zero`, `not_pmepr_le_pmeprCounterFamily`: constructs the $(2, 2, 1)$-MSCS $\mathbf{a}_0 = (3, 0), \mathbf{a}_1 = (0, 3)$ and proves $\neg (\mathrm{PMEPR}(\mathbf{a}_0, 0, 1) \le 2 \cdot 1)$.
  - `Papers.arxiv_2305_04698.eq34_zero_index_discrepancy` and `eq34_actual_envelope_sum_one`: verifies that at $L = 1, S = 1$, starting the sum at $k = 0$ yields $3 \ne 1$ whereas starting at $k = 1$ matches the actual modulated envelope sum $1$.
- **Formalized theorems** ([`PmeprBounds.lean`](Papers/arxiv_2305_04698/PmeprBounds.lean), [`PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/ComplementarySeq/Pmepr.lean)):
  - `PaperLib.InformationTheory.ComplementarySeq.norm_ofdmEnvelope_sq_eq_re_sum` and `sum_norm_ofdmEnvelope_sq_freqModSeq`: proves the exact $k = 1$ folded Parseval expansion and modulated envelope energy conservation $\sum_{i,u} |P_{\mathbf{a}_i^u}(f, \Delta f, t)|^2 = S \sum_{i,j} |a_{i,j}|^2$.
  - `Papers.arxiv_2305_04698.lemma_PMEPR`, `setPmepr_lemma_PMEPR`, `lemma_xin_pmepr`, `setPmepr_lemma_xin`: proves $\mathrm{PMEPR} \le M S$ (and $\le 2 S$) under entrywise unit modulus $|a_{i,j}| = 1$.
  - `Papers.arxiv_2305_04698.lemma_PMEPR_of_energy_le` and `setPmepr_lemma_PMEPR_of_energy_le`: proves $\mathrm{PMEPR} \le M S$ under the sharp total $\ell^2$-energy hypothesis $\sum_{i,j} |a_{i,j}|^2 \le M L$.

---

### 4. Example 2 and Figure 1 analytical PMEPR bounds

- **Source location**: Section III-B, Example 2 and Figure 1 (`Abhishek_MSCS_v7.tex:630-640`).
- **Notes**: Example 2 writes `k = 2, p_1 = 3, p_2 = 2, m_1 = 3, m_2 = 1, s_1 = 1` when applying Theorem 3 (corresponding to `k = 1` inner block `p_1 = 3` and extension prime `p_{k+1} = 2`), and reports a numerical simulation peak `5.9465` from Figure 1 (`PMEPR_MSCS.eps`). In [`Examples.lean`](Papers/arxiv_2305_04698/Examples.lean), the $(3, 54, 2)$-MSCS property (`eg2Seq_isMscs`), the analytical upper bound `setPmepr_eg2Seq_le` ($\le 6$), the exact evaluation `iapr_eg2Seq_zero_one_sixth` ($8/3$ at $\Delta f \cdot t = 1/6$), and the sharp analytical lower bound `five_point_nine_four_le_setPmepr_eg2Seq` ($5.94 \le \mathrm{PMEPR}$ at $\Delta f \cdot t = 13/54$) establish $5.94 \le \mathrm{PMEPR}(\mathcal{B}, f, \Delta f) \le 6$ purely under standard Lean axioms.

## Verification

From the repository root:

```bash
lake build
lake exe axioms --module Papers.arxiv_2305_04698.Multivariable --module Papers.arxiv_2305_04698.SinglePrimeMscs --module Papers.arxiv_2305_04698.MultiPrimeMscs --module Papers.arxiv_2305_04698.PmeprBounds --module Papers.arxiv_2305_04698.Examples --module Papers.arxiv_2305_04698.ErrataCounterexamples
python3 .lake/packages/PaperLib/scripts/pre_commit.py --repo-root .
```
