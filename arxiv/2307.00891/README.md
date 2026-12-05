# Efficient Interpolation-Based Decoding of Reed-Solomon Codes (`arXiv:2307.00891v1`)

Lean 4 formalization of Wrya K. Kadir, Hsuan-Yin Lin, and Eirik Rosnes,
*Efficient Interpolation-Based Decoding of Reed-Solomon Codes* (`arXiv:2307.00891v1`), under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record two minor statement discrepancies identified while formalizing
Wrya K. Kadir, Hsuan-Yin Lin, and Eirik Rosnes, *Efficient Interpolation-Based Decoding of
Reed-Solomon Codes*, `arXiv:2307.00891v1` (`ISIT.tex`), together
with their compiling Lean 4 counterexamples and the amended statements proved in
`Papers/arxiv_2307_00891/`. Neither discrepancy affects the correctness of the paper's
interpolation-based Reed–Solomon decoding algorithm (Algorithm 1) or its main unique-decoding
result (Theorem 4).

---

### 1. Lemma 2 vs. Condition (iii) of Theorem 3

- **Source location (`arXiv:2307.00891v1`)**:
  Section III-B3, Theorem 3 (`ISIT.tex`, lines 616–627) and Lemma 2 (`ISIT.tex`, lines 837–842).
- **Description of discrepancy**:
  In Theorem 3, a polynomial $a(x) = h(x) \cdot s(x) \cdot r(x) \cdot x^u \in
  \mathbb{F}_q[x]$ of degree $m \le q - 1$, where $h(x)$ has $v$ distinct nonzero simple roots in
  $\mathbb{F}_q$, is required to satisfy one of three conditions (i), (ii), or (iii). In (i) and
  (ii), $s \in \mathbb{F}_q$ is a constant; in (iii) (`ISIT.tex`, line 623), $s \in \mathbb{F}_q[x]$
  is required to be a single irreducible polynomial over $\mathbb{F}_q[x]$ of degree at least two.
  Lemma 2 (`ISIT.tex`, line 838) then states that the error
  interpolation polynomial $\tilde{g}(x)$ of any weight-$t$ error vector $\bm{e} = \tilde{\bm{g}}
  \cdot \mathbf{G}_\alpha$ has the exact form of $a(x)$ in Theorem 3 with $v = n - t$. However, as
  noted in the proof of Lemma 2 itself (`ISIT.tex`, line 841: *"it has an additional irreducible
  factor(s) besides its $n - t$ distinct linear factors"*), the factor $s(x)$ collecting all
  nonlinear irreducible factors of $\tilde{g}(x)$ may be a product of **two or more** irreducible
  polynomials of degree $\ge 2$ (and thus reducible over $\mathbb{F}_q[x]$) rather than a single
  irreducible polynomial.
- **Lean 4 counterexample**:
  In `Papers/arxiv_2307_00891/ExamplesAndCounterexamples.lean`:
  - `Papers.arxiv_2307_00891.counterexamplePoly13`: over $\mathbb{F}_{13}$ (`ZMod 13`) with
    $q = 13$, $n = q - 1 = 12$, $k = 2$, primitive $12$-th root of unity $\alpha = 2$
    (`isPrimitiveRoot_two_zmod13`), and error weight $t = 5 \le \lfloor (n - k) / 2 \rfloor = 5$
    ($v = n - t = 7$), the polynomial
    $$\tilde{g}(x) = \left(\prod_{j=0}^6 (x - 2^j)\right) (x^2 + 2)^2 \in \mathbb{F}_{13}[x]$$
    has degree $m = 11 \le n - 1$ (`natDegree_counterexamplePoly13`), produces a valid weight-$5$
    error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_2$
    (`hammingNorm_dftEncode_counterexampleCoeffs13`), and satisfies
    `not_satisfiesMainFactorizationCases_counterexamplePoly13`:
    `∀ h : (ZMod 13)[X], ¬ SatisfiesMainFactorizationCases h counterexamplePoly13 7 11`.
- **Formalized statement**:
  The proof of Theorem 3(iii) (`ISIT.tex`, line 635) uses only that $s(x)$ is coprime to
  $b(x) = x^{q-1} - 1$ (equivalently, $s(x)$ has no roots in $\mathbb{F}_q$, i.e., every
  irreducible factor of $s(x)$ has degree $\ge 2$). In `Papers/arxiv_2307_00891/SubresultantToeplitz.lean`
  and `Papers/arxiv_2307_00891/DecodingAlgorithm.lean`, we formalize both the literal three-case
  statement (`SatisfiesMainFactorizationCases`, `gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`) and
  the general rootless-$s$ formulation (`SatisfiesMainFactorization`,
  `gcd_X_pow_sub_one_and_sres_ne_zero`), and prove Lemma 2 (`errorPoly_satisfiesMainFactorization`)
  and Lemma 3 (`det_errorTopRightToeplitz_ne_zero`) unconditionally for every error vector of
  Hamming weight $t$.

---

### 2. Lemma 1 and Vandermonde Exponent Indexing

- **Source location (`arXiv:2307.00891v1`)**:
  Section III-A (`ISIT.tex`, line 406) and Section III-B1, Lemma 1 (`ISIT.tex`, lines 437–439).
- **Description of discrepancy**:
  1. Lemma 1 states that over any commutative ring with identity
     $\mathbb{R}$, if $\alpha \in \mathbb{R}$ is a primitive $n$-th root of unity, then
     $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} = n \mathbf{I}$. When $\mathbb{R}$ has zero
     divisors, an element $\alpha \in \mathbb{R}$ of multiplicative order $n$ (`IsPrimitiveRoot α n`)
     need not have $\alpha^k - 1$ cancelable for $1 \le k < n$, so the geometric sums
     $\sum_{j=0}^{n-1} \alpha^{jk}$ on the off-diagonal entries of
     $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}}$ need not vanish unless $\mathbb{R}$ is an
     integral domain (as in the paper's finite-field setting $\mathbb{F}_q$) or $\alpha$ is a
     *principal* $n$-th root of unity in the sense of von zur Gathen and Gerhard (`[15]`, satisfying
     $\sum_{j=0}^{n-1} \alpha^{jk} = 0$ for all $1 \le k < n$).
  2. In Section III-A (`ISIT.tex`, line 406), the generator matrix entry is printed as
     $(\mathbf{G}_\alpha)_{i,j} = \alpha^{j(i-1)}$ for $0 \le i, j \le n - 1$, mixing 1-based row
     indexing $i - 1$ with 0-based index bounds $0 \le i, j \le n - 1$. Throughout Lemma 1, Example 1,
     and Algorithm 1, the paper uses the standard 0-based Vandermonde/DFT entry
     $(\mathbf{G}_\alpha)_{i,j} = \alpha^{ij}$ for $0 \le i, j \le n - 1$.
- **Lean 4 counterexamples**:
  In `Papers/arxiv_2307_00891/VandermondeCirculant.lean`:
  - `Papers.arxiv_2307_00891.not_dftVandermonde_mul_eq_nsmul_one_zmod8`: over the commutative ring
    $\mathbb{Z}/8\mathbb{Z}$ (`ZMod 8`) with $n = 2$ and $\alpha = 3$, `IsPrimitiveRoot (3 : ZMod 8) 2`
    holds (`isPrimitiveRoot_three_zmod8`) and $3^{-1} = 3$, yet
    $\mathbf{G}_3 \mathbf{G}_3 = \begin{pmatrix} 2 & 4 \\ 4 & 2 \end{pmatrix} \neq 2 \mathbf{I}$.
  - `Papers.arxiv_2307_00891.not_shiftedVandermonde_mul_eq_nsmul_one_zmod11`: over `ZMod 11` with
    0-based indices $i, j \in \{0, 1\}$ and the shifted exponent $\alpha^{j(i-1)}$,
    $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} \neq 2 \mathbf{I}$.
- **Formalized statement**:
  In `Papers/arxiv_2307_00891/VandermondeCirculant.lean`, `dftVandermonde` is defined with the
  standard 0-based entry $(\mathbf{G}_\alpha)_{i,j} = \alpha^{ij}$, and Lemma 1 is proved both over
  any integral domain (`dftVandermonde_mul_inv_of_isDomain`, and over any field as
  `dftVandermonde_mul_inv`) and over any commutative ring for principal $n$-th roots of unity
  (`dftVandermonde_mul_of_isPrincipalRoot`).

## Source & Attribution

- **Title**: *Efficient Interpolation-Based Decoding of Reed-Solomon Codes*
- **Author(s)**: Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes
- **Copyright**: Copyright © 2023 Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.00891 (`arXiv:2307.00891v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, remarks, algorithmic
decoding steps, and worked examples of `arXiv:2307.00891v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero imported
megatheorems:

1. **Reed–Solomon DFT Encoding, Error Interpolation, and Vandermonde Inversion (Sections II, III-A, and III-B1)**:
   - Formalizes the $n \times n$ Discrete Fourier Transform (DFT) Vandermonde matrix
     $\mathbf{G}_\alpha$ (`dftVandermonde`), zero-padded message vectors $\tilde{\bm{f}}$
     (`padMessage`), DFT encoding $\bm{c} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha$ (`rsEncodeVec`),
     and the exact bridge to the evaluation Reed–Solomon code
     `TauCeti.reedSolomonCode (evalPoints n α) k` (`mem_reedSolomonCode_iff_exists_rsEncodeVec`),
     inheriting exact dimension $k$, minimum Hamming distance $n - k + 1$, and Maximum Distance
     Separable (`TauCeti.IsMDS`) optimality.
   - Proves Lemma 1: $\alpha^{-1}$ is a primitive $n$-th root of unity
     (`isPrimitiveRoot_inv_of_isPrimitiveRoot`) and $\mathbf{G}_\alpha \mathbf{G}_{\alpha^{-1}} =
     n \mathbf{I}$ over any integral domain (`dftVandermonde_mul_inv_of_isDomain`) as well as over
     any commutative ring when $\alpha$ is a principal $n$-th root of unity
     (`dftVandermonde_mul_of_isPrincipalRoot`), yielding the IDFT recovery formula
     $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1} = \tilde{\bm{f}} + \tilde{\bm{g}}$
     (`idftDecode_receivedWord_eq_add`) and direct identification of the top $n - k$ error
     interpolation coefficients $\beta_i = g_i$ for $k \le i < n$
     (`idftDecode_receivedWord_apply_of_le`).

2. **Circulant Matrices and König–Rado's Theorem (Section III-B1)**:
   - Formalizes the right-shift circulant matrix associated with a coefficient vector
     (`circulantMatrix`, Definition 1, Eq. (4)), the finite-field splitting $X^{q-1} - 1 = \prod_{x \in \mathbb{F}_q^\times}
     (X - x)$ (`X_pow_card_sub_one_sub_one_eq_prod`), and Theorem 1 (König–Rado's theorem) in both
     exact and bidirectional forms (`konig_rado_rank_eq`, `konig_rado_rank_iff`): for any
     $a(x) = \sum_{j=0}^{q-2} a_j x^j \in \mathbb{F}_q[x]$,
     $\mathrm{rank}(\mathbf{A}) = \tau$ if and only if $a(x)$ has $q - 1 - \tau$ distinct nonzero
     roots in $\mathbb{F}_q$.
   - Deduces that for an error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ of Hamming
     weight $t$, the error interpolation polynomial $\tilde{g}(x)$ has $n - t$ distinct nonzero
     roots in $\mathbb{F}_q$ (`card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm`) and its
     circulant matrix $\tilde{\mathbf{G}}$ has rank $t$ (`rank_circulantMatrix_eq_hammingNorm`).

3. **Subresultants, Euclidean Remainder Sequences, and Toeplitz Submatrix Nonsingularity (Sections II, III-B2, and III-B3)**:
   - Formalizes the descending-degree Sylvester matrix $\mathbf{S}(b, a)$ (`sylvesterMat`),
     resultant $\mathrm{res}(b, a)$ (`res`), subresultant matrix $\mathbf{S}_l(b, a)$
     (`subresultantMat`), $l$-th subresultant $\mathrm{sres}_l(b, a)$ (`sres`), and the Euclidean
     remainder sequence (`euclideanRemainderSeq`).
   - Proves Theorem 2: a polynomial of degree $l \le m$ appears in the
     Euclidean remainder sequence of $b$ and $a$ ($\deg(b) = d \ge m = \deg(a)$) if and only if
     $\mathrm{sres}_l(b, a) \neq 0$ (`exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero`).
   - Proves Theorem 3 both under the literal three-case hypothesis of the paper
     (`gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`) and under the general rootless-factor
     formulation (`gcd_X_pow_sub_one_and_sres_ne_zero`), Remark 1 (Eq. (7),
     `sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix`,
     `det_subresultantToeplitzSubmatrix_ne_zero`), Lemma 2
     (`errorPoly_satisfiesMainFactorization`), and Lemma 3
     (`det_errorTopRightToeplitz_ne_zero`, `isUnit_errorTopRightToeplitz`) establishing that the
     top-right $t \times t$ Toeplitz submatrix of $\tilde{\mathbf{G}}$ is always nonsingular
     whenever $2t \le n + 1$.

4. **Toeplitz Linear System Reconstruction, Algorithm 1, Unique Decoding, and Worked Example 1 (Sections III-B4 and IV)**:
   - Formalizes the Step 2 Toeplitz system $\mathbf{T} \bm{\eta} = (g_{n-t-1}, \dots, g_{n-2t})^\top$
     (`solveEta`, `eq_solveEta_iff`), proves via König–Rado's rank theorem and the nonsingularity of
     $\mathbf{T}$ that the last $t$ columns of $\tilde{\mathbf{G}}$ span its column space so that
     column $n - t - 1$ satisfies the same linear combination across all $n$ rows
     (`circulantMatrix_apply_sub_one_eq_sum_solveEta`), and establishes the global Toeplitz
     recurrence $g_i = \sum_{j=1}^t \eta_j g_{i+j}$ for all $0 \le i < n - t$
     (`errorCoeff_eq_sum_solveEta_mul`).
   - Formalizes the Step 3 Toeplitz matrix $\hat{\mathbf{T}}$ (`step3ToeplitzMat`), the recursive
     reconstruction of $(g_0, \dots, g_{n-1})$ from $\bm{\beta}$ (`reconstructErrorCoeffs`,
     `reconstructErrorCoeffs_eq_of_idftDecode`), Algorithm 1 (`rsInterpolationDecode`), and
     Theorem 4 (`rsInterpolationDecode_codeword_add_error`,
     `existsUnique_codeword_of_hammingNorm_error_le`) proving unique decoding of every received
     word with $t \le \lfloor (n - k) / 2 \rfloor$ errors.
   - Verifies every intermediate computation of the running Example 1 over $\mathbb{F}_{11}$
     ($n = 10, k = 4, \alpha = 2, t = 3$) and formalizes the arithmetic step-cost dominance
     inequalities of Section IV (`fftFriendlyTotalCost_le_of_log_le`,
     `arbitraryFieldTotalCost_le`). The complexity bounds in Section IV are modeled at the level of
     explicit arithmetic step-cost expressions and dominance inequalities rather than a low-level
     machine cost model for FFT and Brent–Gustavson–Yun subroutines.

## Section-to-Module Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II & Section III-A: DFT Vandermonde matrix $\mathbf{G}_\alpha$, RS encoding, IDFT recovery, Eqs. (1)–(3) | `Papers.arxiv_2307_00891.VandermondeCirculant` | `dftVandermonde`, `padMessage`, `dftEncode`, `rsEncodeVec`, `evalPoints`, `mem_reedSolomonCode_iff_exists_rsEncodeVec`, `idftDecode`, `receivedWord_eq_dftEncode_add`, `idftDecode_receivedWord_eq_add`, `idftDecode_receivedWord_apply_of_le` |
| Section III-B1: Lemma 1 | `Papers.arxiv_2307_00891.VandermondeCirculant` | `isPrimitiveRoot_inv_of_isPrimitiveRoot`, `dftVandermonde_mul_inv_of_isDomain`, `IsPrincipalRoot`, `dftVandermonde_mul_of_isPrincipalRoot`, `dftVandermonde_inv` |
| Section III-B1: Definition 1 (Eq. (4)), Theorem 1 (König–Rado's theorem), Eq. (5) | `Papers.arxiv_2307_00891.VandermondeCirculant` | `circulantMatrix`, `nonzeroRoots`, `X_pow_card_sub_one_sub_one_eq_prod`, `konig_rado_rank_eq`, `konig_rado_rank_iff`, `card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm`, `rank_circulantMatrix_eq_hammingNorm` |
| Section II & Section III-B2: Definitions 2 & 3 (Sylvester matrix $\mathbf{S}(b,a)$, subresultant matrix $\mathbf{S}_l(b,a)$, $\mathrm{res}$, $\mathrm{sres}_l$, Euclidean remainder sequence) | `Papers.arxiv_2307_00891.SubresultantToeplitz` | `sylvesterMat`, `res`, `subresultantMat`, `sres`, `euclideanRemainderSeq`, `fullEuclideanSeq`, `getLast_euclideanRemainderSeq_associated_gcd`, `euclidean_division_step_of_euclideanRemainderSeq` |
| Section III-B3: Theorem 2, Theorem 3, Remark 1 (Eq. (7)) | `Papers.arxiv_2307_00891.SubresultantToeplitz` | `exists_mem_euclideanRemainderSeq_natDegree_eq_iff_sres_ne_zero`, `HasDistinctNonzeroSimpleRoots`, `SatisfiesMainFactorizationCases`, `SatisfiesMainFactorization`, `gcd_X_pow_sub_one_and_sres_ne_zero`, `gcd_X_pow_sub_one_and_sres_ne_zero_of_cases`, `subresultantToeplitzSubmatrix`, `sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix`, `det_subresultantToeplitzSubmatrix_ne_zero` |
| Section III-B3: Lemma 2 & Lemma 3 | `Papers.arxiv_2307_00891.DecodingAlgorithm` | `errorPoly_satisfiesMainFactorization`, `errorTopRightToeplitz`, `errorTopRightToeplitz_eq_subresultantToeplitzSubmatrix`, `det_errorTopRightToeplitz_ne_zero`, `isUnit_errorTopRightToeplitz` |
| Section III-B4 & Section IV: Steps 1–4, Algorithm 1, Theorem 4 | `Papers.arxiv_2307_00891.DecodingAlgorithm` | `step2RhsVec`, `solveEta`, `eq_solveEta_iff`, `circulantMatrix_apply_sub_one_eq_sum_solveEta`, `errorCoeff_eq_sum_solveEta_mul`, `step3ToeplitzMat`, `reconstructErrorCoeffs`, `reconstructErrorCoeffs_eq_of_idftDecode`, `rsInterpolationDecode`, `rsInterpolationDecode_codeword_add_error`, `existsUnique_codeword_of_hammingNorm_error_le` |
| Section III & Section IV: Worked Example 1, $\mathbb{F}_{13}$ counterexample, step-cost bounds | `Papers.arxiv_2307_00891.ExamplesAndCounterexamples` | `example1_idftDecode_eq_beta`, `example1_rank_circulantMatrix`, `example1_sres_seven_ne_zero`, `example1_solveEta`, `example1_reconstructErrorCoeffs`, `example1_rsInterpolationDecode`, `not_satisfiesMainFactorizationCases_counterexamplePoly13`, `fftFriendlyTotalCost_le_of_log_le`, `arbitraryFieldTotalCost_le` |
