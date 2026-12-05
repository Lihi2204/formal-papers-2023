# A Hybrid Image Encryption Scheme based on Chaos and a DPA-Resistant Sbox (`arXiv:2312.15280`)

## Source & Attribution

- **Title**: *A Hybrid Image Encryption Scheme based on Chaos and a DPA-Resistant Sbox*
- **Author(s)**: Mohammad Gholamzadeh, Behrooz Khadem
- **Copyright**: Copyright © 2023 Mohammad Gholamzadeh, Behrooz Khadem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.15280 (`arXiv:2312.15280`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes in Lean 4 (`namespace Papers.arxiv_2312_15280`, proved under standard Lean axioms) the algebraic constructions, cryptographic security metrics, formal cryptanalysis of Hosny et al.'s IEAHF scheme, and structural security properties of the proposed GH401 hybrid image encryption scheme from `arXiv:2312.15280` (original text in Persian with English title, abstract, keywords, Algorithm 1, and benchmark tables; source transcript in `paper.md`).

**Formalized scope vs. empirical benchmarks:**
- **Formalized in full (zero `sorry`, standard Lean axioms):** the Fibonacci $Q$-matrix identity (Eq. (1)) and modular invertibility of $Q^{10} \pmod{256}$; 8-bit image security metrics (histograms, Shannon entropy Eq. (4), Pearson $\chi^2$ Eq. (3), NPCR/UACI §2-2, sample correlation Eqs. (5)–(8)); Hosny et al.'s IEAHF cipher (Algorithm 1) and universal proofs of every uniform-image cryptanalytic weakness in §4 (black-image fixed point, white-image Round-1 collapse matching exact Table 1 and Table 3 values, all-rounds $2^k$-ideal invariance and constant-128 trap matching Table 4, and differential-attack low-NPCR bounds matching Tables 2 and 10); the proposed GH401 cipher (§5) with exact decryption correctness, elimination of the black-image fixed point and even-ideal/$\{0, 128\}$ traps, uniform-subkey pixel marginal uniformity, secure-channel bandwidth reduction (§4-3, §5-2-5), and Table 8 key-space enclosures.
- **Outside formal proof scope:** MATLAB numerical simulations on photographic test images (`Lena`, `Baboon`, `Peppers`, `Boat`, `AirplaneF16`), floating-point 6D hyperchaotic ODE trajectories (the ODE equations themselves are not printed in `paper.md`), wall-clock execution timings (Table 9), and the concrete 256-byte lookup table of the externally cited JAYAR S-box [29] (which is therefore parameterized over an arbitrary bijective `sbox : Equiv.Perm (ZMod 256)`).

## Module Structure

- `Papers/arxiv_2312_15280/FibonacciQMatrix.lean` — Fibonacci $Q$-matrix $Q^n$ power formula, Cassini determinant identity, $Q^{10}$ and $(Q^{10})^{-1}$ over `ZMod 256`, and constant-block actions.
- `Papers/arxiv_2312_15280/Metrics.lean` — `GrayImage`, empirical pixel `PMF`, Shannon entropy, Pearson chi-square, NPCR/UACI, sample correlation, and the Eq. (3) scaling-discrepancy witness.
- `Papers/arxiv_2312_15280/IEAHF.lean` — $2 \times 2$ block partitioning, IEAHF (Algorithm 1) as a `Cslib.Crypto.Cipher`, and formal cryptanalysis of black, white, constant-128, and 1-pixel differential inputs.
- `Papers/arxiv_2312_15280/GH401.lean` — GH401 round layers (§5-2), `Cslib.Crypto.Cipher` instantiation and decryption correctness, fixed-point and ideal-trap elimination, uniform-subkey uniformity, bandwidth and key-space theorems, and a concrete 4-round non-degenerate witness.
- `Papers/arxiv_2312_15280.lean` — Top-level umbrella re-exporting all submodules.

## Main Formalized Results

| Source reference (`paper.md`) | Lean declaration (`Papers.arxiv_2312_15280.*`) | Summary |
| :--- | :--- | :--- |
| Introduction, Eq. (1) (`paper.md:58-63`) | `fibQMatrix_pow_eq`, `fibQMatrix_pow_det` | $Q^n = \begin{pmatrix} F_{n+1} & F_n \\ F_n & F_{n-1} \end{pmatrix}$ and $\det(Q^n) = (-1)^n$ |
| Algorithm 1 Step 8 & §5-2-2 (`paper.md:131, 311-314`) | `fibQ10_entries`, `fibQ10_mul_fibQ10Inv`, `isUnit_fibQ10` | $Q^{10} = \begin{pmatrix} 89 & 55 \\ 55 & 34 \end{pmatrix}$ is invertible mod $256$ |
| §2-3, Eq. (3) & Tables 1, 12 (`paper.md:36-46, 141-142`) | `pearsonChiSquare_eq_sum`, `pearsonChiSquare_const`, `pearsonChiSquare_balanced_two`, `eq3ChiSquare_ne_pearsonChiSquare_256` | Pearson $\chi^2$ properties, exact $16{,}711{,}680$ / $8{,}323{,}072$ values, and Eq. (3) note |
| §2-4, Eq. (4) (`paper.md:48-53`) | `imageEntropy_le_eight`, `imageEntropy_const`, `imageEntropy_le_logb_card`, `imageEntropy_eq_one_of_balanced_two` | Shannon entropy bounds ($0 \le H \le 8$), ideal $8$ bits, support and two-value bounds |
| §2-2 (`paper.md:34, 75-77`) | `npcr_le_one`, `npcr_eq_zero_iff`, `uaci_le_npcr`, `uaci_le_one` | NPCR and UACI bounds and `uaci ≤ npcr` |
| §2-5, Eqs. (5)–(8) (`paper.md:84-103`) | `abs_sampleCov_le`, `abs_sampleCorr_le_one`, `sampleCorr_self`, `sampleCorr_const_sub` | Cauchy–Schwarz $|r_{xy}| \le 1$ and exact $\pm 1$ correlation cases |
| §3, Algorithm 1 (`paper.md:110-134`) | `ieahfCipher`, `ieahfCipher_correct`, `ieahfInitialX1_blackImage` | IEAHF encryption/decryption correctness (`Cslib.Crypto.Cipher.Correct`) |
| §4-1, Fig. 1, Tables 11–12 (`paper.md:182-185, 511, 533`) | `ieahfEncrypt_blackImage`, `ieahfEncrypt_blackImage_entropy`, `ieahfEncrypt_blackImage_chiSquare_256` | Black image is fixed across all rounds ($H = 0$, $\chi^2 = 16{,}711{,}680$, $\mathrm{NPCR} = 0$) |
| §4-1, Fig. 2, Tables 1 & 3 (`paper.md:142, 172, 187-197`) | `ieahfRound_whiteImage`, `ieahfRound_whiteImage_entropy`, `ieahfRound_whiteImage_chiSquare_256`, `ieahfRound_whiteImage_{vertical,horizontal,diagonal}_corr` | Round 1 white image collapses to $\{112, 167\}$ ($H = 1$, $\chi^2 = 8{,}323{,}072$, $|r| = 1$) |
| §4-1, Fig. 4–5, Table 4 (`paper.md:218-238`) | `ieahfEncrypt_preserves_mul`, `ieahfEncrypt_twoPow_entropy_le`, `ieahfEncrypt_midGrayImage_mem`, `ieahfEncrypt_midGrayImage_entropy_le_one`, `ieahfEncrypt_midGrayImage_chiSquare_ge` | All rounds preserve $2^k \mathbb{Z}/256\mathbb{Z}$; constant-$128$ stays in $\{0, 128\}$ with $H \le 1$ and $\chi^2 \ge 127 \cdot 4mn$ for all round counts |
| §4-1, Tables 2 & 10 (`paper.md:157, 479`) | `ieahfEncrypt_hammingWeight_le`, `ieahfEncrypt_black_singlePixel_npcr_le`, `ieahfRound_const_singlePixel_npcr_le` | 1-pixel differential bounds: $\mathrm{NPCR} \le 2^r / (4mn)$ on black and $\le 2 / (4mn)$ on constant images in Round 1 |
| §5-1 & §5-2 (`paper.md:241-317`) | `gh401Cipher`, `gh401Cipher_correct`, `gh401BlockEquiv_zero`, `gh401CoreRound_blackImage_round1_npcr`, `gh401BlockEquiv_escapes_even`, `gh401CoreRound_midGrayImage_round1_not_mem` | GH401 decryption correctness, 100% Round-1 pixel change on black, escape from even ideal and $\{0, 128\}$ trap |
| §5-2-3 & §5-2-4 (`paper.md:256-262`) | `pixelSubstitute_eq_spnSubstituteEquiv`, `pixelKeyMix_eq_spnKeyMixEquiv`, `gh401Round_uniform_subkey_marginal`, `gh401Round_uniform_subkey_entropy_and_chiSquare` | SPN bridges and uniform pixel marginals ($H = 8$, $\chi^2 = 0$) under uniform round subkeys |
| §4-3 & §5-2-5 (`paper.md:203-209, 349-351`) | `ieahfTransmissionSize_256_4`, `ieahfTransmissionSize_256_20`, `gh401TransmissionSize_lt_ieahf` | Constant $29$-unit key transfer vs. $n \cdot M \cdot N$ permutation array $SS$ |
| Appendix / Table 8 (`paper.md:446-465`) | `ieahfKeySpace_bounds`, `gh401KeySpace_one_bounds`, `gh401KeySpace_gt_nist`, `ieahfKeySpace_lt_gh401KeySpace` | $2^{318} < 10^{96} < 2^{319}$, $2^{446} < 2^{128} \cdot 10^{96} < 2^{447}$, exceeding NIST $2^{128}$ |
| Non-degenerate witness (`paper.md:469`) | `gh401_nondegenerate_witness` | Concrete 4-round $4 \times 4$ witness with non-identity S-box and swap permutation |

## Upstream Library Reuse

This formalization directly reuses upstream declarations from `Mathlib`, `Cslib`, and `CslibFrontier`:
- `Cslib.Probability.PMF.uniformOfFintype` (`Cslib.Probability.PMF`)
- `Cslib.Probability.PMF.entropy`, `entropy_nonneg`, `entropy_pure`, `entropy_uniform`, `entropy_le_log_card`, `entropy_map_of_injective` (`CslibFrontier.Probability.Entropy`)
- `Cslib.Probability.PMF.chiSquare`, `chiSquare_nonneg`, `chiSquare_self`, `chiSquare_eq_sum`, `chiSquare_eq_sum_div_sub_one`, `chiSquare_eq_zero_iff` (`CslibFrontier.Probability.ChiSquare`)
- `Cslib.Probability.PMF.uniformOfFintype_map_of_shift` (`CslibFrontier.Probability.Uniform`)
- `Cslib.Crypto.Cipher`, `Cslib.Crypto.Cipher.Correct` (`CslibFrontier.Crypto.Computational.Encryption.Cipher`)
- `Cslib.Crypto.SPN.SPNState`, `spnPermuteEquiv`, `spnSubstituteEquiv`, `spnKeyMixEquiv` (`CslibFrontier.Crypto.Protocols.Cipher.FeistelNetworks`)
- `Nat.fib`, `Matrix`, `Matrix.det`, `ZMod 256`, `Equiv.Perm` (`Mathlib`)

## Formalization Notes

1. **Pearson chi-square formula in Equation (3) (`paper.md:41`, `arXiv:2312.15280`):** The displayed expression in Eq. (3) writes $\chi^2_{\mathrm{test}} = \sum_{k=1}^{256} \left(\frac{v_k - e_k}{e_k}\right)^2$, squaring the expected frequency $e_k$ in the denominator, whereas the standard Pearson goodness-of-fit statistic is $\sum_{k=1}^{256} \frac{(v_k - e_k)^2}{e_k}$. On a $256 \times 256$ uniform image ($e_k = 256$), the printed expression evaluates to $65{,}280$ while standard Pearson $\chi^2$ evaluates to $16{,}711{,}680$ — matching the exact values reported in Table 1 (`paper.md:141`: `16711680` for the original white image and `8323072` for Round 1) and Table 12 (`paper.md:533`). We formalize standard Pearson $\chi^2$ as `pearsonChiSquare`, formalize the printed Eq. (3) formula as `eq3ChiSquare`, prove the exact scaling relation `eq3ChiSquare_eq_mul_pearsonChiSquare`, and prove the concrete witness `eq3ChiSquare_ne_pearsonChiSquare_256`.
2. **Entropy summation index in Equation (4) (`paper.md:51`, `arXiv:2312.15280`):** The displayed sum runs over $i = 1, \dots, 2^w - 1$ (omitting one of the $2^w$ gray levels), whereas the surrounding prose (`paper.md:48`) states that an 8-bit image attains ideal entropy $8 = \log_2 256$. We sum over all $256$ elements of `ZMod 256` via `Cslib.Probability.PMF.entropy`, recovering the ideal $8$-bit maximum (`imageEntropy_eq_eight_of_uniform`).
3. **Sub-block stride in Algorithm 1 Step 8 (`paper.md:131`, `arXiv:2312.15280`):** Step 8 of Algorithm 1 prints the index stride as `1:3:...:M` (inherited from Hosny et al. [12]), whereas partitioning into contiguous $2 \times 2$ sub-blocks uses stride `2` as written in §5-2-2 (`paper.md:245`, `i, j = 1:2:M`). Our `blockCoordEquiv` uses exact disjoint $2 \times 2$ sub-blocks of stride `2`.
4. **Parametric S-box modeling (§5-2-3, `paper.md:256-258`):** The paper incorporates the DPA-resistant JAYAR S-box by reference to Khadem & Rajavzade [29] without reproducing its 256-byte table inline. Accordingly, `gh401Round`, `gh401Encrypt`, and `gh401Cipher` are parameterized by an arbitrary bijective S-box `sbox : Equiv.Perm (ZMod 256)`.
