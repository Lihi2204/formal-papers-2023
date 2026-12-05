module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wrya K. Kadir, Hsuan-Yin Lin, Eirik Rosnes,
   "Efficient Interpolation-Based Decoding of Reed-Solomon Codes", arXiv:2307.00891 (v1),
   https://arxiv.org/abs/2307.00891. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2307_00891.DecodingAlgorithm

/-!
# Worked Example 1, Factorization Counterexample over $\mathbb{F}_{13}$, and Complexity Bounds

This module formalizes three components of W. K. Kadir, H.-Y. Lin, and E. Rosnes, *Efficient
Interpolation-Based Decoding of Reed-Solomon Codes* (`arXiv:2307.00891v1`):

1. **Worked Example 1 and all four Continuances over $\mathbb{F}_{11}$**:
   Full verification of the $(n, k) = (10, 4)$ Reed–Solomon code over $\mathbb{F}_{11}$ with
   primitive $10$-th root of unity $\alpha = 2$ and $t = 3$ errors:
   - Step 1 IDFT computation $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1}$ and known
     high-degree error coefficient extraction $(g_4, \ldots, g_9) = (2, 1, 8, 7, 4, 2)$;
   - Error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha$ of Hamming weight $t = 3$,
     $n - t = 7$ distinct nonzero roots of $\tilde{g}(x)$ in $\mathbb{F}_{11}$, and König–Rado rank
     $\mathrm{rank}(\tilde{\mathbf{G}}) = 3$;
   - Identification of the $3 \times 3$ top-right Toeplitz submatrix of $\tilde{\mathbf{G}}$ with
     the bottom-right Toeplitz submatrix of $\mathbf{S}_7(x^{10} - 1, \tilde{g})$ and verification
     that $\mathrm{sres}_7(x^{10} - 1, \tilde{g}) = \det(\mathbf{T}) = 3 \ne 0$;
   - Step 2 Toeplitz linear system $\mathbf{T} \bm{\eta} = (8, 1, 2)^\top$ with unique solution
     $\bm{\eta} = (6, 1, 3)^\top$;
   - Step 3 recursive recovery $(g_3, g_2, g_1, g_0) = (4, 7, 8, 1)$ and Step 4 codeword recovery
     $\bm{c} = \bm{r} - \bm{e} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha \in \mathcal{C}$ for
     message $\bm{f} = (7, 3, 2, 7)$.

2. **Counterexample to the literal irreducibility condition in Case (iii) over $\mathbb{F}_{13}$**:
   Over $\mathbb{F}_{13}$ with $n = 12$, $k = 2$, primitive $12$-th root of unity $\alpha = 2$,
   error weight $t = 5 \le (n - k) / 2$, and $v = n - t = 7$, the error interpolation polynomial
   $$\tilde{g}(x) = \left(\prod_{j=0}^6 (x - 2^j)\right) (x^2 + 2)^2 \in \mathbb{F}_{13}[x]$$
   of degree $m = 11 \le n - 1$ generates a valid weight-$5$ error vector
   $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_2$, satisfies the repaired rootless-$s$ factorization
   `SatisfiesMainFactorization` with $\mathrm{sres}_7(x^{12} - 1, \tilde{g}) \ne 0$, yet satisfies
   `¬ SatisfiesMainFactorizationCases h counterexamplePoly13 7 11` for every
   $h \in \mathbb{F}_{13}[x]$ because its rootless factor $s(x) = (x^2 + 2)^2$ of degree $4$ is a
   product of two quadratic irreducible factors and therefore not irreducible.

3. **Section IV Step-Cost Accounting and Asymptotic Dominance Inequalities**:
   Step-by-step arithmetic operation cost expressions for Steps 1–4 of the interpolation-based
   decoder over FFT-friendly finite fields (`fftFriendlyStep14Cost`, `fftFriendlyStep2Cost`,
   `fftFriendlyStep3Cost`, `fftFriendlyTotalCost`) and arbitrary finite fields
   (`arbitraryFieldStep14Cost`, `arbitraryFieldStep2Cost`, `arbitraryFieldStep3Cost`,
   `arbitraryFieldTotalCost`), together with dominance bounds establishing that the total cost is
   bounded by a constant multiple of $t \log^2 t$ (when $n \le c t$ and $\log n \le c' \log t$) in
   the FFT-friendly setting and by $4 n \log^2 n \log \log n$ in the arbitrary finite-field
   setting.

## Main declarations

- **Worked Example 1 ($\mathbb{F}_{11}$)**:
  `Papers.arxiv_2307_00891.example1Received`, `Papers.arxiv_2307_00891.example1Beta`,
  `Papers.arxiv_2307_00891.example1ErrorCoeffs`, `Papers.arxiv_2307_00891.example1Eta`,
  `Papers.arxiv_2307_00891.example1Error`, `Papers.arxiv_2307_00891.example1Codeword`,
  `Papers.arxiv_2307_00891.example1Message`, `Papers.arxiv_2307_00891.example1ToeplitzMat`,
  `Papers.arxiv_2307_00891.isPrimitiveRoot_two_zmod11`,
  `Papers.arxiv_2307_00891.example1_idftDecode_eq_beta`,
  `Papers.arxiv_2307_00891.example1_beta_eq_padMessage_add_errorCoeffs`,
  `Papers.arxiv_2307_00891.example1_known_high_coeffs`,
  `Papers.arxiv_2307_00891.example1_dftEncode_errorCoeffs`,
  `Papers.arxiv_2307_00891.example1_hammingNorm_error`,
  `Papers.arxiv_2307_00891.example1_card_nonzeroRoots_errorPoly`,
  `Papers.arxiv_2307_00891.example1_rank_circulantMatrix`,
  `Papers.arxiv_2307_00891.example1ToeplitzMat_eq_subresultantToeplitzSubmatrix`,
  `Papers.arxiv_2307_00891.example1_det_toeplitzMat`,
  `Papers.arxiv_2307_00891.example1_det_toeplitzMat_ne_zero`,
  `Papers.arxiv_2307_00891.example1_sres_seven`,
  `Papers.arxiv_2307_00891.example1_sres_seven_ne_zero`,
  `Papers.arxiv_2307_00891.example1_step2_system`,
  `Papers.arxiv_2307_00891.example1_step2_unique`,
  `Papers.arxiv_2307_00891.example1_step3_g3`, `Papers.arxiv_2307_00891.example1_step3_g2`,
  `Papers.arxiv_2307_00891.example1_step3_g1`, `Papers.arxiv_2307_00891.example1_step3_g0`,
  `Papers.arxiv_2307_00891.example1_step3_recovered_low_coeffs`,
  `Papers.arxiv_2307_00891.example1_codeword_recovery`,
  `Papers.arxiv_2307_00891.example1_rsEncodeVec_message`,
  `Papers.arxiv_2307_00891.example1_codeword_mem_reedSolomonCode`,
  `Papers.arxiv_2307_00891.example1_solveEta`,
  `Papers.arxiv_2307_00891.example1_reconstructErrorCoeffs`,
  `Papers.arxiv_2307_00891.example1_rsInterpolationDecode`.
- **Factorization Counterexample ($\mathbb{F}_{13}$)**:
  `Papers.arxiv_2307_00891.isPrimitiveRoot_two_zmod13`,
  `Papers.arxiv_2307_00891.counterexampleH13`, `Papers.arxiv_2307_00891.counterexampleS13`,
  `Papers.arxiv_2307_00891.counterexamplePoly13`,
  `Papers.arxiv_2307_00891.counterexampleCoeffs13`,
  `Papers.arxiv_2307_00891.circulantPoly_counterexampleCoeffs13`,
  `Papers.arxiv_2307_00891.natDegree_counterexamplePoly13`,
  `Papers.arxiv_2307_00891.hammingNorm_dftEncode_counterexampleCoeffs13`,
  `Papers.arxiv_2307_00891.satisfiesMainFactorization_counterexamplePoly13`,
  `Papers.arxiv_2307_00891.sres_counterexamplePoly13_ne_zero`,
  `Papers.arxiv_2307_00891.not_satisfiesMainFactorizationCases_counterexamplePoly13`.
- **Section IV Complexity Accounting**:
  `Papers.arxiv_2307_00891.fftFriendlyStep14Cost`,
  `Papers.arxiv_2307_00891.fftFriendlyStep2Cost`,
  `Papers.arxiv_2307_00891.fftFriendlyStep3Cost`,
  `Papers.arxiv_2307_00891.fftFriendlyTotalCost`,
  `Papers.arxiv_2307_00891.arbitraryFieldStep14Cost`,
  `Papers.arxiv_2307_00891.arbitraryFieldStep2Cost`,
  `Papers.arxiv_2307_00891.arbitraryFieldStep3Cost`,
  `Papers.arxiv_2307_00891.arbitraryFieldTotalCost`,
  `Papers.arxiv_2307_00891.fftFriendlyTotalCost_le_of_proportional`,
  `Papers.arxiv_2307_00891.fftFriendlyTotalCost_le_of_log_le`,
  `Papers.arxiv_2307_00891.arbitraryFieldTotalCost_le`.
## Source correspondence

- **Section III-B1, Example 1 (`ISIT.tex`, lines 457–462)**:
  `example1Received`, `example1Beta`, `example1_idftDecode_eq_beta`,
  `example1_beta_eq_padMessage_add_errorCoeffs`, `example1_known_high_coeffs`.
- **Section III-B1, Example 1 Continuance 1 (`ISIT.tex`,
  lines 517–536)**: `example1_dftEncode_errorCoeffs`, `example1_hammingNorm_error`,
  `example1_card_nonzeroRoots_errorPoly`, `example1_rank_circulantMatrix`.
- **Section III-B3, Lemma 2 (`ISIT.tex`, lines 837–842) vs.
  Theorem 4(iii) (`\label{Th:main}`, lines 622–623)**:
  `counterexamplePoly13`, `hammingNorm_dftEncode_counterexampleCoeffs13`,
  `satisfiesMainFactorization_counterexamplePoly13`,
  `not_satisfiesMainFactorizationCases_counterexamplePoly13`.
- **Section III-B3, Example 1 Continuance 2 (`ISIT.tex`, lines 851–866)**:
  `example1ToeplitzMat`, `example1ToeplitzMat_eq_subresultantToeplitzSubmatrix`,
  `example1_det_toeplitzMat`, `example1_sres_seven`, `example1_sres_seven_ne_zero`.
- **Section III-B4, Example 1 Continuance 3 (`ISIT.tex`, lines 877–888)**:
  `example1Eta`, `example1_step2_system`, `example1_step2_unique`.
- **Section III-B4, Example 1 Continuance 4 (`ISIT.tex`, lines 897–909)**:
  `example1_step3_g3`, `example1_step3_g2`, `example1_step3_g1`, `example1_step3_g0`,
  `example1_step3_recovered_low_coeffs`, `example1_codeword_recovery`,
  `example1_rsEncodeVec_message`, `example1_codeword_mem_reedSolomonCode`.
- **Section IV & Table I (`ISIT.tex`,
  lines 333–365, 1024–1050)**: `fftFriendlyTotalCost`, `arbitraryFieldTotalCost`,
  `fftFriendlyTotalCost_le_of_proportional`, `fftFriendlyTotalCost_le_of_log_le`,
  `arbitraryFieldTotalCost_le`.

## Formalization Notes

In Section III-B3, Case (iii) of Theorem 4 (`\label{Th:main}`, lines 622–623) requires the
nonlinear rootless factor $s(x)$ in $a(x) = h(x) \cdot s(x) \cdot r(x) \cdot x^u$ to be a single
irreducible polynomial of degree at least $2$, and the proof of Lemma 2
(`\label{Lemma:poly_g(v=n-t)}`, lines 837–842) claims that whenever the additional factors of the
error interpolation polynomial $\tilde{g}(x)$ beyond its $v = n - t$ distinct linear factors are
not all linear, $\tilde{g}(x)$ satisfies Case (iii). When $\deg(\tilde{g}) - v \ge 4$, the product
$s(x)$ of the nonlinear irreducible factors of $\tilde{g}(x)$ has no roots in $\mathbb{F}_q$ but
need not be irreducible. Over $\mathbb{F}_{13}$ with $n = 12$, $k = 2$, $\alpha = 2$, $t = 5$, and
$v = 7$, `not_satisfiesMainFactorizationCases_counterexamplePoly13` proves that
$\tilde{g}(x) = (\prod_{j=0}^6 (x - 2^j))(x^2 + 2)^2$ cannot be decomposed in any of the three
literal cases of `SatisfiesMainFactorizationCases`, while
`satisfiesMainFactorization_counterexamplePoly13` and `sres_counterexamplePoly13_ne_zero` verify
that the repaired rootless-$s$ condition `SatisfiesMainFactorization` and subresultant
nonvanishing $\mathrm{sres}_7(x^{12} - 1, \tilde{g}) \ne 0$ hold.
-/

@[expose] public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2307_00891

/-! ### Part 1: Worked Example 1 and Continuances 1–4 over $\mathbb{F}_{11}$ -/

section WorkedExample1

local instance instFactPrime11_examples : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Received word $\bm{r} = (8, 0, 4, 3, 6, 10, 1, 8, 4, 3) \in \mathbb{F}_{11}^{10}$ from the
worked decoding example over $\mathbb{F}_{11}$ with $n = 10$, $k = 4$, $\alpha = 2$, and $t = 3$
errors. -/
def example1Received : Fin 10 → ZMod 11 := ![8, 0, 4, 3, 6, 10, 1, 8, 4, 3]

/-- Defining equation for `example1Received`. -/
theorem example1Received_def :
    example1Received = (![8, 0, 4, 3, 6, 10, 1, 8, 4, 3] : Fin 10 → ZMod 11) := rfl

/-- Step 1 IDFT vector $\bm{\beta} = \bm{r} \cdot \mathbf{G}_\alpha^{-1} =
(8, 0, 9, 0, 2, 1, 8, 7, 4, 2) \in \mathbb{F}_{11}^{10}$. -/
def example1Beta : Fin 10 → ZMod 11 := ![8, 0, 9, 0, 2, 1, 8, 7, 4, 2]

/-- Defining equation for `example1Beta`. -/
theorem example1Beta_def :
    example1Beta = (![8, 0, 9, 0, 2, 1, 8, 7, 4, 2] : Fin 10 → ZMod 11) := rfl

/-- Full error interpolation coefficient vector
$\tilde{\bm{g}} = (1, 8, 7, 4, 2, 1, 8, 7, 4, 2) \in \mathbb{F}_{11}^{10}$. -/
def example1ErrorCoeffs : Fin 10 → ZMod 11 := ![1, 8, 7, 4, 2, 1, 8, 7, 4, 2]

/-- Defining equation for `example1ErrorCoeffs`. -/
theorem example1ErrorCoeffs_def :
    example1ErrorCoeffs = (![1, 8, 7, 4, 2, 1, 8, 7, 4, 2] : Fin 10 → ZMod 11) := rfl

/-- Step 2 Toeplitz linear system solution vector
$\bm{\eta} = (\eta_1, \eta_2, \eta_3) = (6, 1, 3) \in \mathbb{F}_{11}^3$. -/
def example1Eta : Fin 3 → ZMod 11 := ![6, 1, 3]

/-- Defining equation for `example1Eta`. -/
theorem example1Eta_def : example1Eta = (![6, 1, 3] : Fin 3 → ZMod 11) := rfl

/-- Reconstructed weight-$3$ channel error vector
$\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_\alpha =
(0, 0, 0, 0, 5, 0, 4, 0, 1, 0) \in \mathbb{F}_{11}^{10}$. -/
def example1Error : Fin 10 → ZMod 11 := ![0, 0, 0, 0, 5, 0, 4, 0, 1, 0]

/-- Defining equation for `example1Error`. -/
theorem example1Error_def :
    example1Error = (![0, 0, 0, 0, 5, 0, 4, 0, 1, 0] : Fin 10 → ZMod 11) := rfl

/-- Decoded Reed–Solomon codeword
$\bm{c} = \bm{r} - \bm{e} = (8, 0, 4, 3, 1, 10, 8, 8, 3, 3) \in \mathbb{F}_{11}^{10}$. -/
def example1Codeword : Fin 10 → ZMod 11 := ![8, 0, 4, 3, 1, 10, 8, 8, 3, 3]

/-- Defining equation for `example1Codeword`. -/
theorem example1Codeword_def :
    example1Codeword = (![8, 0, 4, 3, 1, 10, 8, 8, 3, 3] : Fin 10 → ZMod 11) := rfl

/-- Original length-$4$ message vector
$\bm{f} = (7, 3, 2, 7) \in \mathbb{F}_{11}^4$ satisfying
$\bm{\beta} = \tilde{\bm{f}} + \tilde{\bm{g}}$ and
$\bm{c} = \tilde{\bm{f}} \cdot \mathbf{G}_\alpha$. -/
def example1Message : Fin 4 → ZMod 11 := ![7, 3, 2, 7]

/-- Defining equation for `example1Message`. -/
theorem example1Message_def : example1Message = (![7, 3, 2, 7] : Fin 4 → ZMod 11) := rfl

/-- The $3 \times 3$ red Toeplitz submatrix located in the top-right corner of $\tilde{\mathbf{G}}$
and the bottom-right corner of $\mathbf{S}_7(x^{10} - 1, \tilde{g})$. -/
def example1ToeplitzMat : Matrix (Fin 3) (Fin 3) (ZMod 11) :=
  Matrix.of ![![7, 4, 2], ![8, 7, 4], ![1, 8, 7]]

/-- Defining equation for `example1ToeplitzMat`. -/
theorem example1ToeplitzMat_def :
    example1ToeplitzMat =
      (Matrix.of ![![7, 4, 2], ![8, 7, 4], ![1, 8, 7]] : Matrix (Fin 3) (Fin 3) (ZMod 11)) := rfl

/-- The element $\alpha = 2 \in \mathbb{F}_{11}$ is a primitive $10$-th root of unity. -/
theorem isPrimitiveRoot_two_zmod11 : IsPrimitiveRoot (2 : ZMod 11) 10 := by
  have h10 : (2 : ZMod 11) ^ 10 = 1 := by decide
  have hcheck : ∀ r : Fin 10, (2 : ZMod 11) ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
  refine ⟨h10, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 11) ^ (l % 10) = 1 := by
    have hsplit : (2 : ZMod 11) ^ l = (2 : ZMod 11) ^ (10 * (l / 10) + l % 10) := by
      rw [Nat.div_add_mod]
    rw [pow_add, pow_mul, h10, one_pow, one_mul] at hsplit
    exact hsplit.symm.trans hl
  exact Nat.dvd_of_mod_eq_zero (hcheck ⟨l % 10, Nat.mod_lt l (by decide)⟩ hmod)

/-- Forward DFT relation $\bm{\beta} \cdot \mathbf{G}_2 = \bm{r}$ for `example1Beta` and
`example1Received`. -/
theorem example1_dftEncode_beta :
    dftEncode 10 (2 : ZMod 11) example1Beta = example1Received := by decide

/-- **Step 1 IDFT computation**: $\bm{r} \cdot \mathbf{G}_2^{-1} = \bm{\beta} =
(8, 0, 9, 0, 2, 1, 8, 7, 4, 2)$ over $\mathbb{F}_{11}$. -/
theorem example1_idftDecode_eq_beta :
    idftDecode 10 (2 : ZMod 11) example1Received = example1Beta := by
  rw [← example1_dftEncode_beta, idftDecode_dftEncode isPrimitiveRoot_two_zmod11]

/-- **Decomposition $\bm{\beta} = \tilde{\bm{f}} + \tilde{\bm{g}}$**: `example1Beta` is the sum of
the zero-padded message `padMessage 4 10 example1Message` and `example1ErrorCoeffs`. -/
theorem example1_beta_eq_padMessage_add_errorCoeffs :
    example1Beta = padMessage 4 10 example1Message + example1ErrorCoeffs := by decide

/-- **Known high-degree error coefficients**: for $4 \le i < 10$, $\beta_i = g_i$, giving
$(g_4, \ldots, g_9) = (2, 1, 8, 7, 4, 2)$. -/
theorem example1_known_high_coeffs :
    ∀ i : Fin 10, 4 ≤ (i : ℕ) → example1Beta i = example1ErrorCoeffs i := by decide

/-- **Error interpolation evaluation**: $\tilde{\bm{g}} \cdot \mathbf{G}_2 = \bm{e} =
(0, 0, 0, 0, 5, 0, 4, 0, 1, 0)$. -/
theorem example1_dftEncode_errorCoeffs :
    dftEncode 10 (2 : ZMod 11) example1ErrorCoeffs = example1Error := by decide

/-- The error vector `example1Error` has Hamming weight $t = 3$. -/
theorem example1_hammingNorm_error : hammingNorm example1Error = 3 := by decide

/-- The error interpolation polynomial $\tilde{g}(x)$ has $n - t = 7$ distinct nonzero roots in
$\mathbb{F}_{11}$. -/
theorem example1_card_nonzeroRoots_errorPoly :
    (nonzeroRoots (Matrix.circulantPoly example1ErrorCoeffs)).card = 7 := by
  rw [card_nonzeroRoots_circulantPoly_eq_sub_hammingNorm
    (by decide : 10 = Fintype.card (ZMod 11) - 1) isPrimitiveRoot_two_zmod11 example1ErrorCoeffs,
    example1_dftEncode_errorCoeffs, example1_hammingNorm_error]

/-- By König–Rado's theorem, the error circulant matrix
$\tilde{\mathbf{G}} = \mathrm{circulantMatrix}(\tilde{\bm{g}})$ has rank $t = 3$. -/
theorem example1_rank_circulantMatrix :
    (circulantMatrix example1ErrorCoeffs).rank = 3 := by
  rw [rank_circulantMatrix_eq_hammingNorm
    (by decide : 10 = Fintype.card (ZMod 11) - 1) isPrimitiveRoot_two_zmod11 example1ErrorCoeffs,
    example1_dftEncode_errorCoeffs, example1_hammingNorm_error]

/-- The top-right $3 \times 3$ submatrix of $\tilde{\mathbf{G}}$ (rows $0, 1, 2$ and columns
$7, 8, 9$) coincides with `example1ToeplitzMat`. -/
theorem example1ToeplitzMat_eq_topRight_circulantMatrix (i j : Fin 3) :
    circulantMatrix example1ErrorCoeffs ⟨(i : ℕ), by omega⟩ ⟨7 + (j : ℕ), by omega⟩ =
      example1ToeplitzMat i j := by
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    first | omega | decide +revert

/-- The bottom-right $3 \times 3$ Toeplitz submatrix of $\mathbf{S}_7(x^{10} - 1, \tilde{g})$
coincides with `example1ToeplitzMat`. -/
theorem example1ToeplitzMat_eq_subresultantToeplitzSubmatrix :
    subresultantToeplitzSubmatrix (Matrix.circulantPoly example1ErrorCoeffs) 10 7 =
      example1ToeplitzMat := by
  ext i j
  simp only [subresultantToeplitzSubmatrix_apply, Matrix.coeff_circulantPoly]
  rcases i with ⟨_ | _ | _ | i, hi⟩ <;> rcases j with ⟨_ | _ | _ | j, hj⟩ <;>
    first | omega | decide +revert

/-- The determinant of the $3 \times 3$ red Toeplitz submatrix `example1ToeplitzMat` over
$\mathbb{F}_{11}$ is $3$. -/
theorem example1_det_toeplitzMat : example1ToeplitzMat.det = 3 := by decide

/-- The $3 \times 3$ red Toeplitz submatrix `example1ToeplitzMat` is nonsingular over
$\mathbb{F}_{11}$. -/
theorem example1_det_toeplitzMat_ne_zero : example1ToeplitzMat.det ≠ 0 := by decide

/-- The $7$-th subresultant $\mathrm{sres}_7(x^{10} - 1, \tilde{g})$ at formal degrees $d = 10$
and $m = 9$ equals $\det(\mathbf{T}) = 3$ in $\mathbb{F}_{11}$. -/
theorem example1_sres_seven :
    sres (Polynomial.X ^ 10 - 1) (Matrix.circulantPoly example1ErrorCoeffs) 10 9 7 = 3 := by
  have hdeg : (Matrix.circulantPoly example1ErrorCoeffs).natDegree ≤ 9 :=
    Nat.le_of_lt_succ (Matrix.natDegree_circulantPoly_lt (by decide : 0 < 10) example1ErrorCoeffs)
  rw [sres_X_pow_sub_one_eq_det_subresultantToeplitzSubmatrix _ hdeg (by decide) (by decide)
      (by decide),
    example1ToeplitzMat_eq_subresultantToeplitzSubmatrix, example1_det_toeplitzMat]

/-- The $7$-th subresultant $\mathrm{sres}_7(x^{10} - 1, \tilde{g})$ is nonzero in
$\mathbb{F}_{11}$. -/
theorem example1_sres_seven_ne_zero :
    sres (Polynomial.X ^ 10 - 1) (Matrix.circulantPoly example1ErrorCoeffs) 10 9 7 ≠ 0 := by
  rw [example1_sres_seven]; decide

/-- **Step 2 Toeplitz linear system verification**:
$\mathbf{T} \bm{\eta} = (8, 1, 2)^\top$ for $\bm{\eta} = (6, 1, 3)^\top$. -/
theorem example1_step2_system : example1ToeplitzMat *ᵥ example1Eta = ![8, 1, 2] := by decide

/-- **Uniqueness of the Step 2 Toeplitz linear system solution**: $\bm{\eta} = (6, 1, 3)^\top$ is
the unique vector in $\mathbb{F}_{11}^3$ satisfying $\mathbf{T} \bm{\eta} = (8, 1, 2)^\top$. -/
theorem example1_step2_unique (η : Fin 3 → ZMod 11) :
    example1ToeplitzMat *ᵥ η = ![8, 1, 2] ↔ η = example1Eta := by
  constructor
  · intro h
    have hdet : IsUnit example1ToeplitzMat.det :=
      isUnit_iff_ne_zero.mpr example1_det_toeplitzMat_ne_zero
    have hmul : example1ToeplitzMat *ᵥ η = example1ToeplitzMat *ᵥ example1Eta :=
      h.trans example1_step2_system.symm
    have hinv := congrArg (example1ToeplitzMat⁻¹ *ᵥ ·) hmul
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hinv
  · rintro rfl
    exact example1_step2_system

/-- **Step 3 recursion for $g_3$**:
$g_3 = 2 \eta_1 + 1 \eta_2 + 8 \eta_3 = 4$ in $\mathbb{F}_{11}$. -/
theorem example1_step3_g3 :
    example1ErrorCoeffs 3 = 2 * example1Eta 0 + 1 * example1Eta 1 + 8 * example1Eta 2 := by decide

/-- **Step 3 recursion for $g_2$**:
$g_2 = g_3 \eta_1 + 2 \eta_2 + 1 \eta_3 = 7$ in $\mathbb{F}_{11}$. -/
theorem example1_step3_g2 :
    example1ErrorCoeffs 2 =
      example1ErrorCoeffs 3 * example1Eta 0 + 2 * example1Eta 1 + 1 * example1Eta 2 := by decide

/-- **Step 3 recursion for $g_1$**:
$g_1 = g_2 \eta_1 + g_3 \eta_2 + 2 \eta_3 = 8$ in $\mathbb{F}_{11}$. -/
theorem example1_step3_g1 :
    example1ErrorCoeffs 1 =
      example1ErrorCoeffs 2 * example1Eta 0 + example1ErrorCoeffs 3 * example1Eta 1 +
        2 * example1Eta 2 := by decide

/-- **Step 3 recursion for $g_0$**:
$g_0 = g_1 \eta_1 + g_2 \eta_2 + g_3 \eta_3 = 1$ in $\mathbb{F}_{11}$. -/
theorem example1_step3_g0 :
    example1ErrorCoeffs 0 =
      example1ErrorCoeffs 1 * example1Eta 0 + example1ErrorCoeffs 2 * example1Eta 1 +
        example1ErrorCoeffs 3 * example1Eta 2 := by decide

/-- **Step 3 recovered low-degree coefficients**: $(g_3, g_2, g_1, g_0) = (4, 7, 8, 1)$. -/
theorem example1_step3_recovered_low_coeffs :
    (example1ErrorCoeffs 3, example1ErrorCoeffs 2, example1ErrorCoeffs 1, example1ErrorCoeffs 0) =
      (4, 7, 8, 1) := by decide

/-- **Step 4 codeword subtraction**:
$\bm{c} = \bm{r} - \bm{e} = (8, 0, 4, 3, 1, 10, 8, 8, 3, 3)$. -/
theorem example1_codeword_recovery :
    example1Received - example1Error = example1Codeword := by decide

/-- The recovered codeword `example1Codeword` is the Reed–Solomon encoding
$\tilde{\bm{f}} \cdot \mathbf{G}_2$ of `example1Message`. -/
theorem example1_rsEncodeVec_message :
    rsEncodeVec 4 10 (2 : ZMod 11) example1Message = example1Codeword := by decide

/-- The recovered codeword `example1Codeword` belongs to the canonical Reed–Solomon code
`TauCeti.reedSolomonCode (evalPoints 10 (2 : ZMod 11)) 4`. -/
theorem example1_codeword_mem_reedSolomonCode :
    example1Codeword ∈ TauCeti.reedSolomonCode (evalPoints 10 (2 : ZMod 11)) 4 := by
  rw [← example1_rsEncodeVec_message]
  exact rsEncodeVec_mem_reedSolomonCode 4 10 (2 : ZMod 11) example1Message

/-- `solveEta` applied to `example1Beta` returns `example1Eta = (6, 1, 3)`. -/
theorem example1_solveEta :
    solveEta example1Beta 3 (by decide) = example1Eta := by
  have hwt : hammingNorm (dftEncode 10 (2 : ZMod 11) example1ErrorCoeffs) = 3 := by
    rw [example1_dftEncode_errorCoeffs]
    exact example1_hammingNorm_error
  rw [example1_beta_eq_padMessage_add_errorCoeffs,
    solveEta_add_padMessage (htk := (by decide : 2 * 3 ≤ 10 - 4)) example1Message
      example1ErrorCoeffs]
  refine ((eq_solveEta_iff (by decide) isPrimitiveRoot_two_zmod11 example1ErrorCoeffs hwt
    (by decide) example1Eta).mp ?_).symm
  have hT : errorTopRightToeplitz example1ErrorCoeffs 3 (by decide) = example1ToeplitzMat := by
    decide
  have hb : step2RhsVec example1ErrorCoeffs 3 (by decide) = ![8, 1, 2] := by decide
  rw [hT, hb]
  exact example1_step2_system

/-- `reconstructErrorCoeffs` applied to `example1Beta` recovers the full error coefficient vector
`example1ErrorCoeffs = (1, 8, 7, 4, 2, 1, 8, 7, 4, 2)`. -/
theorem example1_reconstructErrorCoeffs :
    reconstructErrorCoeffs 4 10 3 (by decide) example1Beta = example1ErrorCoeffs := by
  have hwt : hammingNorm (dftEncode 10 (2 : ZMod 11) example1ErrorCoeffs) = 3 := by
    rw [example1_dftEncode_errorCoeffs]
    exact example1_hammingNorm_error
  rw [example1_beta_eq_padMessage_add_errorCoeffs]
  exact reconstructErrorCoeffs_add_padMessage (by decide) isPrimitiveRoot_two_zmod11
    (by decide) example1Message example1ErrorCoeffs hwt

/-- **End-to-end execution of Algorithm 1 on Example 1**: `rsInterpolationDecode` applied to
`example1Received` returns `example1Codeword = (8, 0, 4, 3, 1, 10, 8, 8, 3, 3)`. -/
theorem example1_rsInterpolationDecode :
    rsInterpolationDecode 4 10 3 (by decide) (2 : ZMod 11) example1Received =
      example1Codeword := by
  rw [rsInterpolationDecode_def, example1_idftDecode_eq_beta, example1_reconstructErrorCoeffs,
    example1_dftEncode_errorCoeffs, example1_codeword_recovery]

end WorkedExample1

/-! ### Part 2: Counterexample to Literal Case (iii) Irreducibility over $\mathbb{F}_{13}$ -/

section CounterexampleF13

local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The element $\alpha = 2 \in \mathbb{F}_{13}$ is a primitive $12$-th root of unity. -/
theorem isPrimitiveRoot_two_zmod13 : IsPrimitiveRoot (2 : ZMod 13) 12 := by
  have h12 : (2 : ZMod 13) ^ 12 = 1 := by decide
  have hcheck : ∀ r : Fin 12, (2 : ZMod 13) ^ (r : ℕ) = 1 → (r : ℕ) = 0 := by decide
  refine ⟨h12, fun l hl ↦ ?_⟩
  have hmod : (2 : ZMod 13) ^ (l % 12) = 1 := by
    have hsplit : (2 : ZMod 13) ^ l = (2 : ZMod 13) ^ (12 * (l / 12) + l % 12) := by
      rw [Nat.div_add_mod]
    rw [pow_add, pow_mul, h12, one_pow, one_mul] at hsplit
    exact hsplit.symm.trans hl
  exact Nat.dvd_of_mod_eq_zero (hcheck ⟨l % 12, Nat.mod_lt l (by decide)⟩ hmod)

/-- The degree-$7$ monic separable factor
$h(x) = \prod_{j=0}^6 (x - 2^j) \in \mathbb{F}_{13}[x]$ vanishing at the $v = 7$ distinct nonzero
elements $2^0, 2^1, \ldots, 2^6 \in \mathbb{F}_{13}^\times$. -/
noncomputable def counterexampleH13 : (ZMod 13)[X] :=
  ∏ j ∈ Finset.range 7, (Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j))

/-- Defining equation for `counterexampleH13`. -/
theorem counterexampleH13_def :
    counterexampleH13 =
      ∏ j ∈ Finset.range 7, (Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j)) := rfl

/-- The degree-$4$ rootless reducible factor
$s(x) = (x^2 + 2)^2 \in \mathbb{F}_{13}[x]$, which is the square of the quadratic irreducible
polynomial $x^2 + 2$ ($-2 = 11$ is a quadratic nonresidue modulo $13$). -/
noncomputable def counterexampleS13 : (ZMod 13)[X] :=
  (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 13)) ^ 2

/-- Defining equation for `counterexampleS13`. -/
theorem counterexampleS13_def :
    counterexampleS13 = (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 13)) ^ 2 := rfl

/-- The degree-$11$ error interpolation polynomial
$\tilde{g}(x) = h(x) \cdot s(x) = (\prod_{j=0}^6 (x - 2^j)) (x^2 + 2)^2 \in \mathbb{F}_{13}[x]$
for an $(n, k) = (12, 2)$ Reed–Solomon code over $\mathbb{F}_{13}$ with $t = 5$ errors and
$v = n - t = 7$. -/
noncomputable def counterexamplePoly13 : (ZMod 13)[X] := counterexampleH13 * counterexampleS13

/-- Defining equation for `counterexamplePoly13`. -/
theorem counterexamplePoly13_def :
    counterexamplePoly13 = counterexampleH13 * counterexampleS13 := rfl

/-- The length-$12$ coefficient vector $\tilde{\bm{g}} \in \mathbb{F}_{13}^{12}$ of
`counterexamplePoly13`. -/
noncomputable def counterexampleCoeffs13 : Fin 12 → ZMod 13 :=
  fun i ↦ counterexamplePoly13.coeff (i : ℕ)

/-- Defining equation for `counterexampleCoeffs13`. -/
theorem counterexampleCoeffs13_def :
    counterexampleCoeffs13 = fun i : Fin 12 ↦ counterexamplePoly13.coeff (i : ℕ) := rfl

/-- `counterexampleH13` is monic of degree $7$. -/
theorem monic_and_natDegree_counterexampleH13 :
    counterexampleH13.Monic ∧ counterexampleH13.natDegree = 7 := by
  refine ⟨Polynomial.monic_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _, ?_⟩
  rw [counterexampleH13_def,
    Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _,
    Finset.sum_congr rfl fun j _ ↦ Polynomial.natDegree_X_sub_C ((2 : ZMod 13) ^ j)]
  simp

private lemma monic_and_natDegree_X_sq_add_two_zmod13 :
    (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 13)).Monic ∧
      (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 13)).natDegree = 2 :=
  ⟨Polynomial.monic_X_pow_add_C (2 : ZMod 13) (by decide : (2 : ℕ) ≠ 0),
    Polynomial.natDegree_X_pow_add_C⟩

/-- `counterexampleS13` is monic of degree $4$. -/
theorem monic_and_natDegree_counterexampleS13 :
    counterexampleS13.Monic ∧ counterexampleS13.natDegree = 4 := by
  have ⟨hm, hd⟩ := monic_and_natDegree_X_sq_add_two_zmod13
  refine ⟨hm.pow 2, ?_⟩
  rw [counterexampleS13_def, Polynomial.natDegree_pow' (by simp [hm.leadingCoeff]), hd]

/-- `counterexamplePoly13` is monic of degree $11 \le n - 1$. -/
theorem monic_counterexamplePoly13 : counterexamplePoly13.Monic :=
  monic_and_natDegree_counterexampleH13.1.mul monic_and_natDegree_counterexampleS13.1

/-- `counterexamplePoly13` has degree $m = 11$. -/
theorem natDegree_counterexamplePoly13 : counterexamplePoly13.natDegree = 11 := by
  rw [counterexamplePoly13_def,
    monic_and_natDegree_counterexampleH13.1.natDegree_mul monic_and_natDegree_counterexampleS13.1,
    monic_and_natDegree_counterexampleH13.2, monic_and_natDegree_counterexampleS13.2]

/-- The representer polynomial `Matrix.circulantPoly counterexampleCoeffs13` equals
`counterexamplePoly13`. -/
theorem circulantPoly_counterexampleCoeffs13 :
    Matrix.circulantPoly counterexampleCoeffs13 = counterexamplePoly13 := by
  ext m; rw [Matrix.coeff_circulantPoly]
  by_cases hm : m < 12
  · simp [hm, counterexampleCoeffs13_def]
  · rw [dite_eq_right hm]
    have hlt : counterexamplePoly13.natDegree < m := by rw [natDegree_counterexamplePoly13]; omega
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

/-- Pointwise evaluation formula for `counterexampleH13`. -/
theorem eval_counterexampleH13 (x : ZMod 13) :
    counterexampleH13.eval x = ∏ j ∈ Finset.range 7, (x - (2 : ZMod 13) ^ j) := by
  simp [counterexampleH13_def, Polynomial.eval_prod]

/-- Pointwise evaluation formula for `counterexampleS13`. -/
theorem eval_counterexampleS13 (x : ZMod 13) :
    counterexampleS13.eval x = (x ^ 2 + 2) ^ 2 := by simp [counterexampleS13_def]

/-- `counterexampleS13` has no roots in $\mathbb{F}_{13}$. -/
theorem eval_counterexampleS13_ne_zero (x : ZMod 13) :
    counterexampleS13.eval x ≠ 0 := by rw [eval_counterexampleS13]; revert x; decide

/-- Pointwise evaluation formula for `counterexamplePoly13`. -/
theorem eval_counterexamplePoly13 (x : ZMod 13) :
    counterexamplePoly13.eval x =
      (∏ j ∈ Finset.range 7, (x - (2 : ZMod 13) ^ j)) * (x ^ 2 + 2) ^ 2 := by
  rw [counterexamplePoly13_def, Polynomial.eval_mul, eval_counterexampleH13,
    eval_counterexampleS13]

/-- `counterexampleH13` has $v = 7$ distinct nonzero simple roots in $\mathbb{F}_{13}$. -/
theorem hasDistinctNonzeroSimpleRoots_counterexampleH13 :
    HasDistinctNonzeroSimpleRoots counterexampleH13 7 := by
  rw [hasDistinctNonzeroSimpleRoots_iff]
  refine ⟨monic_and_natDegree_counterexampleH13.1.ne_zero,
    monic_and_natDegree_counterexampleH13.2, ?_⟩
  have hfilter :
      ((Finset.univ.erase (0 : ZMod 13)).filter (fun x ↦ counterexampleH13.eval x = 0)) =
        ((Finset.univ.erase (0 : ZMod 13)).filter
          (fun x ↦ ∏ j ∈ Finset.range 7, (x - (2 : ZMod 13) ^ j) = 0)) :=
    Finset.filter_congr fun x _ ↦ by rw [eval_counterexampleH13]
  rw [hfilter]; decide

/-- The encoded error vector $\bm{e} = \tilde{\bm{g}} \cdot \mathbf{G}_2$ of
`counterexampleCoeffs13` has Hamming weight $t = 5 \le (n - k) / 2 = 5$. -/
theorem hammingNorm_dftEncode_counterexampleCoeffs13 :
    hammingNorm (dftEncode 12 (2 : ZMod 13) counterexampleCoeffs13) = 5 := by
  have hfn : dftEncode 12 (2 : ZMod 13) counterexampleCoeffs13 =
      fun j : Fin 12 ↦
        (∏ i ∈ Finset.range 7, ((2 : ZMod 13) ^ (j : ℕ) - (2 : ZMod 13) ^ i)) *
          (((2 : ZMod 13) ^ (j : ℕ)) ^ 2 + 2) ^ 2 := by
    ext j
    rw [dftEncode_apply_eq_eval_circulantPoly, circulantPoly_counterexampleCoeffs13,
      eval_counterexamplePoly13]
  rw [hfn]; decide

/-- `counterexamplePoly13` satisfies the repaired rootless-$s$ factorization condition
`SatisfiesMainFactorization counterexampleH13 counterexamplePoly13 7 11`. -/
theorem satisfiesMainFactorization_counterexamplePoly13 :
    SatisfiesMainFactorization counterexampleH13 counterexamplePoly13 7 11 := by
  refine ⟨hasDistinctNonzeroSimpleRoots_counterexampleH13,
    monic_counterexamplePoly13.ne_zero, natDegree_counterexamplePoly13,
    by decide, by decide, counterexampleS13, 1, 0, by simp [counterexamplePoly13_def], by simp,
    eval_counterexampleS13_ne_zero,
    fun p hp hp1 ↦ absurd (isUnit_of_dvd_one hp1) hp.not_isUnit⟩

/-- The $7$-th subresultant $\mathrm{sres}_7(x^{12} - 1, \tilde{g})$ and the determinant of its
$5 \times 5$ bottom-right Toeplitz submatrix are both nonzero over $\mathbb{F}_{13}$. -/
theorem sres_counterexamplePoly13_ne_zero :
    sres (Polynomial.X ^ 12 - 1) counterexamplePoly13 12 11 7 ≠ 0 ∧
      (subresultantToeplitzSubmatrix counterexamplePoly13 12 7).det ≠ 0 := by
  have h1 :=
    (gcd_X_pow_sub_one_and_sres_ne_zero satisfiesMainFactorization_counterexamplePoly13).2.2
  have h2 := det_subresultantToeplitzSubmatrix_ne_zero
    satisfiesMainFactorization_counterexamplePoly13 (by decide : 11 ≤ 2 * 7)
  have hcard : Fintype.card (ZMod 13) - 1 = 12 := by decide
  rw [hcard] at h1 h2; exact ⟨h1, h2⟩

/-- `counterexampleS13` is reducible (not irreducible) in $\mathbb{F}_{13}[x]$ because it is the
product of two non-unit degree-$2$ factors $(x^2 + 2)(x^2 + 2)$. -/
theorem not_irreducible_counterexampleS13 : ¬ Irreducible counterexampleS13 := by
  intro hirr
  have hnu : ¬ IsUnit (Polynomial.X ^ 2 + Polynomial.C (2 : ZMod 13)) := fun hu ↦ by
    have hd := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [monic_and_natDegree_X_sq_add_two_zmod13.2] at hd; exact absurd hd (by decide)
  rw [counterexampleS13_def, sq] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hu | hu <;> exact hnu hu

private lemma exists_mem_of_prime_dvd_prod {p : (ZMod 13)[X]} (hp : Prime p) :
    ∀ S : Finset ℕ,
      p ∣ (∏ j ∈ S, (Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j))) →
        ∃ j ∈ S, p ∣ (Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j)) := by
  intro S; induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]; exact fun hd1 ↦ absurd (isUnit_of_dvd_one hd1) hp.not_isUnit
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]; intro hd
    rcases hp.dvd_or_dvd hd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨j, hj, hpj⟩ := ih hps; exact ⟨j, Finset.mem_insert_of_mem hj, hpj⟩

/-- **Statement-discrepancy counterexample for Lemma 2 vs. Case (iii) of Theorem 4**:
although `counterexamplePoly13` is the error interpolation polynomial of a valid weight-$5$ error
vector for the $(12, 2)$ Reed–Solomon code over $\mathbb{F}_{13}$ and satisfies
`SatisfiesMainFactorization counterexampleH13 counterexamplePoly13 7 11`, there is no polynomial
$h \in \mathbb{F}_{13}[x]$ for which `SatisfiesMainFactorizationCases h counterexamplePoly13 7 11`
holds. -/
theorem not_satisfiesMainFactorizationCases_counterexamplePoly13 (h : (ZMod 13)[X]) :
    ¬ SatisfiesMainFactorizationCases h counterexamplePoly13 7 11 := by
  intro hc
  have hgcd_h := (gcd_X_pow_sub_one_and_sres_ne_zero hc.toSatisfiesMainFactorization).1
  have hgcd_H13 :=
    (gcd_X_pow_sub_one_and_sres_ne_zero satisfiesMainFactorization_counterexamplePoly13).1
  have hassoc_h : Associated counterexampleH13 h := hgcd_H13.symm.trans hgcd_h
  rcases hc with ⟨hh, ha0, _, _, _, s, r, u, hfac, hcases⟩
  rcases hassoc_h with ⟨c, hc_eq⟩
  have hcancel : counterexampleS13 = (c : (ZMod 13)[X]) * s * r * Polynomial.X ^ u := by
    apply mul_left_cancel₀ monic_and_natDegree_counterexampleH13.1.ne_zero
    calc counterexampleH13 * counterexampleS13
        = counterexamplePoly13 := counterexamplePoly13_def.symm
      _ = h * s * r * Polynomial.X ^ u := hfac
      _ = (counterexampleH13 * (c : (ZMod 13)[X])) * s * r * Polynomial.X ^ u := by rw [hc_eq]
      _ = counterexampleH13 * ((c : (ZMod 13)[X]) * s * r * Polynomial.X ^ u) := by ring
  have hr0 : r ≠ 0 := by rintro rfl; exact ha0 (by simp [hfac])
  have hr_div : ∀ p : (ZMod 13)[X], Irreducible p → p ∣ r → p ∣ h := by
    rcases hcases with ⟨_, hr_deg, _⟩ | ⟨_, _, hr_div⟩ | ⟨_, hr_div, _, _⟩
    · intro p hp hpr
      have hru : IsUnit r := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
          hr0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, h0, map_zero]))
      exact absurd (isUnit_of_dvd_unit hpr hru) hp.not_isUnit
    · exact hr_div
    · exact hr_div
  have hr_unit : IsUnit r := by
    by_contra hnotu
    obtain ⟨p, hp_irr, hp_dvd_r⟩ := WfDvdMonoid.exists_irreducible_factor hnotu hr0
    have hp_dvd_h : p ∣ h := hr_div p hp_irr hp_dvd_r
    have hp_dvd_H13 : p ∣ counterexampleH13 := by
      rw [← hc_eq] at hp_dvd_h
      exact hp_dvd_h.trans ⟨(c⁻¹ : (ZMod 13)[X]ˣ), by simp [mul_assoc]⟩
    rw [counterexampleH13_def] at hp_dvd_H13
    have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
    obtain ⟨j, _, hp_dvd_lin⟩ := exists_mem_of_prime_dvd_prod hp_prime (Finset.range 7) hp_dvd_H13
    have hassoc_lin : Associated p (Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j)) :=
      hp_irr.associated_of_dvd (Polynomial.irreducible_X_sub_C _) hp_dvd_lin
    have hlin_dvd_S13 : Polynomial.X - Polynomial.C ((2 : ZMod 13) ^ j) ∣ counterexampleS13 := by
      refine hassoc_lin.symm.dvd.trans
        (hp_dvd_r.trans ⟨(c : (ZMod 13)[X]) * s * Polynomial.X ^ u, ?_⟩)
      rw [hcancel]; ring
    exact eval_counterexampleS13_ne_zero ((2 : ZMod 13) ^ j)
      (Polynomial.dvd_iff_isRoot.mp hlin_dvd_S13)
  have hu0 : u = 0 := by
    by_contra hu_ne
    have h0 : counterexampleS13.eval 0 = 0 := by
      rw [hcancel, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        zero_pow hu_ne, mul_zero]
    exact eval_counterexampleS13_ne_zero 0 h0
  rw [hu0, pow_zero, mul_one] at hcancel
  rcases hr_unit with ⟨ru, rfl⟩
  have hassoc_s : Associated s counterexampleS13 :=
    ⟨c * ru, by rw [hcancel]; simp [Units.val_mul]; ring⟩
  have hs_deg : s.natDegree = 4 := by
    rcases hassoc_s with ⟨u_s, hu_s⟩
    have hs0 : s ≠ 0 := by
      rintro rfl; exact monic_and_natDegree_counterexampleS13.1.ne_zero (by simp [← hu_s])
    have hdeg := Polynomial.natDegree_mul hs0 u_s.isUnit.ne_zero
    rw [hu_s, monic_and_natDegree_counterexampleS13.2,
      Polynomial.natDegree_eq_zero_of_isUnit u_s.isUnit, add_zero] at hdeg
    exact hdeg.symm
  rcases hcases with ⟨hs0, _, _⟩ | ⟨hs0, _, _⟩ | ⟨_, _, hs_irr, _⟩
  · omega
  · omega
  · exact not_irreducible_counterexampleS13 (hassoc_s.irreducible hs_irr)

end CounterexampleF13

/-! ### Part 3: Section IV Step-Cost Accounting and Asymptotic Dominance Inequalities -/

section ComplexityAnalysis

/-- Leading-order arithmetic operation count $n \log n$ of Step 1 (IDFT) and of Step 4 (DFT) via
the Cooley–Tukey FFT over an FFT-friendly finite field. -/
noncomputable def fftFriendlyStep14Cost (n : ℝ) : ℝ := n * Real.log n

/-- Defining equation for `fftFriendlyStep14Cost`. -/
theorem fftFriendlyStep14Cost_def (n : ℝ) : fftFriendlyStep14Cost n = n * Real.log n := rfl

/-- Leading-order arithmetic operation count $t \log^2 t$ of Step 2 ($t \times t$ Toeplitz linear
system solver via the Brent–Gustavson–Yun `ADT/MDT` and `SOLVE` algorithms) over an FFT-friendly
finite field. -/
noncomputable def fftFriendlyStep2Cost (t : ℝ) : ℝ := t * (Real.log t) ^ 2

/-- Defining equation for `fftFriendlyStep2Cost`. -/
theorem fftFriendlyStep2Cost_def (t : ℝ) : fftFriendlyStep2Cost t = t * (Real.log t) ^ 2 := rfl

/-- Leading-order arithmetic operation count $k \log k$ of Step 3 (length-$k$ Toeplitz convolution
via FFT) over an FFT-friendly finite field. -/
noncomputable def fftFriendlyStep3Cost (k : ℝ) : ℝ := k * Real.log k

/-- Defining equation for `fftFriendlyStep3Cost`. -/
theorem fftFriendlyStep3Cost_def (k : ℝ) : fftFriendlyStep3Cost k = k * Real.log k := rfl

/-- Combined four-step operation count
$2 n \log n + t \log^2 t + k \log k$ (Step 1 IDFT + Step 2 Toeplitz system + Step 3 convolution +
Step 4 DFT) over an FFT-friendly finite field. -/
noncomputable def fftFriendlyTotalCost (n k t : ℝ) : ℝ :=
  2 * fftFriendlyStep14Cost n + fftFriendlyStep2Cost t + fftFriendlyStep3Cost k

/-- Defining equation for `fftFriendlyTotalCost`. -/
theorem fftFriendlyTotalCost_def (n k t : ℝ) :
    fftFriendlyTotalCost n k t =
      2 * fftFriendlyStep14Cost n + fftFriendlyStep2Cost t + fftFriendlyStep3Cost k := rfl

/-- Leading-order arithmetic operation count $n \log^2 n \log \log n$ of Step 1 (IDFT) and of
Step 4 (DFT) over an arbitrary finite field. -/
noncomputable def arbitraryFieldStep14Cost (n : ℝ) : ℝ :=
  n * (Real.log n) ^ 2 * Real.log (Real.log n)

/-- Defining equation for `arbitraryFieldStep14Cost`. -/
theorem arbitraryFieldStep14Cost_def (n : ℝ) :
    arbitraryFieldStep14Cost n = n * (Real.log n) ^ 2 * Real.log (Real.log n) := rfl

/-- Leading-order arithmetic operation count $t \log^2 t \log \log t$ of Step 2 ($t \times t$
Toeplitz solver) over an arbitrary finite field. -/
noncomputable def arbitraryFieldStep2Cost (t : ℝ) : ℝ :=
  t * (Real.log t) ^ 2 * Real.log (Real.log t)

/-- Defining equation for `arbitraryFieldStep2Cost`. -/
theorem arbitraryFieldStep2Cost_def (t : ℝ) :
    arbitraryFieldStep2Cost t = t * (Real.log t) ^ 2 * Real.log (Real.log t) := rfl

/-- Leading-order arithmetic operation count $k \log k \log \log k$ of Step 3 (length-$k$ Toeplitz
convolution) over an arbitrary finite field. -/
noncomputable def arbitraryFieldStep3Cost (k : ℝ) : ℝ :=
  k * Real.log k * Real.log (Real.log k)

/-- Defining equation for `arbitraryFieldStep3Cost`. -/
theorem arbitraryFieldStep3Cost_def (k : ℝ) :
    arbitraryFieldStep3Cost k = k * Real.log k * Real.log (Real.log k) := rfl

/-- Combined four-step operation count
$2 n \log^2 n \log \log n + t \log^2 t \log \log t + k \log k \log \log k$ over an arbitrary
finite field. -/
noncomputable def arbitraryFieldTotalCost (n k t : ℝ) : ℝ :=
  2 * arbitraryFieldStep14Cost n + arbitraryFieldStep2Cost t + arbitraryFieldStep3Cost k

/-- Defining equation for `arbitraryFieldTotalCost`. -/
theorem arbitraryFieldTotalCost_def (n k t : ℝ) :
    arbitraryFieldTotalCost n k t =
      2 * arbitraryFieldStep14Cost n + arbitraryFieldStep2Cost t + arbitraryFieldStep3Cost k := rfl

/-- When $1 \le k \le n$, the Step 3 FFT convolution cost $k \log k$ is at most the Step 1/4 FFT
cost $n \log n$. -/
theorem fftFriendlyStep3Cost_le_step14Cost {n k : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fftFriendlyStep3Cost k ≤ fftFriendlyStep14Cost n := by
  rw [fftFriendlyStep3Cost_def, fftFriendlyStep14Cost_def]
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  exact mul_le_mul hkn (Real.log_le_log hk_pos hkn) (Real.log_nonneg hk1) (le_trans hk_pos.le hkn)

/-- When $1 \le k \le n$, the combined FFT-friendly cost is bounded by
$3 n \log n + t \log^2 t$. -/
theorem fftFriendlyTotalCost_le_three_step14_add_step2 {n k t : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    fftFriendlyTotalCost n k t ≤ 3 * fftFriendlyStep14Cost n + fftFriendlyStep2Cost t := by
  have h3 := fftFriendlyStep3Cost_le_step14Cost hk1 hkn
  rw [fftFriendlyTotalCost_def]; linarith

/-- **FFT-friendly complexity dominance ($\mathcal{O}(n \log n + t \log^2 t) =
\mathcal{O}(t \log^2 t)$ when $t = \Theta(n)$)**: when $1 \le k \le n$, $n \le c t$, and
$\log n \le (\log t)^2$, the total FFT-friendly cost satisfies
`fftFriendlyTotalCost n k t ≤ (3 * c + 1) * (t * (Real.log t) ^ 2)`. -/
theorem fftFriendlyTotalCost_le_of_proportional {n k t c : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hnt : n ≤ c * t) (hlog : Real.log n ≤ (Real.log t) ^ 2) :
    fftFriendlyTotalCost n k t ≤ (3 * c + 1) * (t * (Real.log t) ^ 2) := by
  have htot := fftFriendlyTotalCost_le_three_step14_add_step2 (t := t) hk1 hkn
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hstep14 : fftFriendlyStep14Cost n ≤ (c * t) * (Real.log t) ^ 2 := by
    rw [fftFriendlyStep14Cost_def]
    exact mul_le_mul hnt hlog (Real.log_nonneg hn1) (le_trans (le_trans zero_le_one hn1) hnt)
  rw [fftFriendlyStep2Cost_def] at htot; linarith

/-- **FFT-friendly complexity dominance under proportional logarithms**: when $1 \le k \le n$,
$1 \le \log t$, $n \le c t$, and $\log n \le c' \log t$ ($c' \ge 0$), the total FFT-friendly cost
satisfies `fftFriendlyTotalCost n k t ≤ (3 * c * c' + 1) * (t * (Real.log t) ^ 2)`. -/
theorem fftFriendlyTotalCost_le_of_log_le {n k t c c' : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ht_log : 1 ≤ Real.log t) (hnt : n ≤ c * t) (hc' : 0 ≤ c')
    (hlog : Real.log n ≤ c' * Real.log t) :
    fftFriendlyTotalCost n k t ≤ (3 * c * c' + 1) * (t * (Real.log t) ^ 2) := by
  have htot := fftFriendlyTotalCost_le_three_step14_add_step2 (t := t) hk1 hkn
  have hn1 : 1 ≤ n := le_trans hk1 hkn
  have hlog_sq : Real.log n ≤ c' * (Real.log t) ^ 2 :=
    le_trans hlog (mul_le_mul_of_nonneg_left (by nlinarith) hc')
  have hstep14 : fftFriendlyStep14Cost n ≤ (c * t) * (c' * (Real.log t) ^ 2) := by
    rw [fftFriendlyStep14Cost_def]
    exact mul_le_mul hnt hlog_sq (Real.log_nonneg hn1) (le_trans (le_trans zero_le_one hn1) hnt)
  rw [fftFriendlyStep2Cost_def] at htot; linarith

/-- Over an arbitrary finite field, when $1 \le t \le n$ and $1 \le \log n$, the Step 2 cost
$t \log^2 t \log \log t$ is at most $n \log^2 n \log \log n$. -/
theorem arbitraryFieldStep2Cost_le_step14Cost {n t : ℝ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (hlog_n : 1 ≤ Real.log n) :
    arbitraryFieldStep2Cost t ≤ arbitraryFieldStep14Cost n := by
  rw [arbitraryFieldStep2Cost_def, arbitraryFieldStep14Cost_def]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hn_pos : 0 < n := lt_of_lt_of_le ht_pos htn
  have hrhs_nonneg : 0 ≤ n * (Real.log n) ^ 2 * Real.log (Real.log n) :=
    mul_nonneg (mul_nonneg hn_pos.le (sq_nonneg _)) (Real.log_nonneg hlog_n)
  rcases le_or_gt (Real.log t) 1 with hlt1 | hgt1
  · have hlhs_nonpos : t * (Real.log t) ^ 2 * Real.log (Real.log t) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht_pos.le (sq_nonneg _))
        (Real.log_nonpos (Real.log_nonneg ht1) hlt1)
    exact le_trans hlhs_nonpos hrhs_nonneg
  · have hlog_le : Real.log t ≤ Real.log n := Real.log_le_log ht_pos htn
    have hsq_le : (Real.log t) ^ 2 ≤ (Real.log n) ^ 2 :=
      pow_le_pow_left₀ (Real.log_nonneg ht1) hlog_le 2
    exact mul_le_mul (mul_le_mul htn hsq_le (sq_nonneg _) hn_pos.le)
      (Real.log_le_log (lt_trans zero_lt_one hgt1) hlog_le) (Real.log_nonneg hgt1.le)
      (mul_nonneg hn_pos.le (sq_nonneg _))

/-- Over an arbitrary finite field, when $1 \le k \le n$ and $1 \le \log n$, the Step 3 cost
$k \log k \log \log k$ is at most $n \log^2 n \log \log n$. -/
theorem arbitraryFieldStep3Cost_le_step14Cost {n k : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hlog_n : 1 ≤ Real.log n) :
    arbitraryFieldStep3Cost k ≤ arbitraryFieldStep14Cost n := by
  rw [arbitraryFieldStep3Cost_def, arbitraryFieldStep14Cost_def]
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
  have hn_pos : 0 < n := lt_of_lt_of_le hk_pos hkn
  have hrhs_nonneg : 0 ≤ n * (Real.log n) ^ 2 * Real.log (Real.log n) :=
    mul_nonneg (mul_nonneg hn_pos.le (sq_nonneg _)) (Real.log_nonneg hlog_n)
  rcases le_or_gt (Real.log k) 1 with hlk1 | hgk1
  · have hlhs_nonpos : k * Real.log k * Real.log (Real.log k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hk_pos.le (Real.log_nonneg hk1))
        (Real.log_nonpos (Real.log_nonneg hk1) hlk1)
    exact le_trans hlhs_nonpos hrhs_nonneg
  · have hlog_le : Real.log k ≤ Real.log n := Real.log_le_log hk_pos hkn
    have hlog_sq : Real.log k ≤ (Real.log n) ^ 2 := by nlinarith
    exact mul_le_mul (mul_le_mul hkn hlog_sq (Real.log_nonneg hk1) hn_pos.le)
      (Real.log_le_log (lt_trans zero_lt_one hgk1) hlog_le) (Real.log_nonneg hgk1.le)
      (mul_nonneg hn_pos.le (sq_nonneg _))

/-- **Arbitrary finite-field complexity dominance ($\mathcal{O}(n \log^2 n \log \log n)$)**:
for $1 \le k \le n$ and $1 \le t \le n$ with $1 \le \log n$, the combined four-step operation
count over an arbitrary finite field satisfies
`arbitraryFieldTotalCost n k t ≤ 4 * (n * (Real.log n) ^ 2 * Real.log (Real.log n))`. -/
theorem arbitraryFieldTotalCost_le {n k t : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (ht1 : 1 ≤ t)
    (htn : t ≤ n) (hlog_n : 1 ≤ Real.log n) :
    arbitraryFieldTotalCost n k t ≤ 4 * (n * (Real.log n) ^ 2 * Real.log (Real.log n)) := by
  have h2 := arbitraryFieldStep2Cost_le_step14Cost ht1 htn hlog_n
  have h3 := arbitraryFieldStep3Cost_le_step14Cost hk1 hkn hlog_n
  rw [arbitraryFieldTotalCost_def]; rw [arbitraryFieldStep14Cost_def] at h2 h3 ⊢; linarith

end ComplexityAnalysis

end Papers.arxiv_2307_00891
