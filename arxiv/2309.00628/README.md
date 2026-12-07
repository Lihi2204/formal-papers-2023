# Algorithms for Matrix Multiplication (`arXiv:2309.00628`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. S. O. Poloi and T. O. Quinelato, *Algoritmos para Multiplicação Matricial* (`arXiv:2309.00628`, original language: Portuguese).

## Source & Attribution

- **Title**: *Algoritmos para Multiplicação Matricial*
- **Author(s)**: M. S. O. Poloi, T. O. Quinelato
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2309.00628 (`arXiv:2309.00628v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, matrix multiplication algorithm, algebraic block identity, memory-optimized register schedule, exact scalar operation count, asymptotic complexity bound, rectangular zero-padding construction, early-termination strategy, and cutoff inequality (`n ≤ 12`) in `main.tex` is formalized unconditionally under standard Lean axioms inside `namespace Papers.arxiv_2309_00628`, reusing canonical `Mathlib` matrix structures (`Matrix`, `Matrix.fromBlocks`, `Matrix.toBlocks*`) and `PaperLib.LinearAlgebra.Matrix.BilinearScheme` (`Matrix.BilinearMulScheme`, `standard`, `strassen`).

The empirical Julia 1.9.1 runtime and memory-allocation benchmark plots (`Figuras 1–10`, `main.tex:337-563`, measured on an Intel Core i7-4790 CPU with 16 GB RAM) are hardware-specific experimental measurements outside the scope of formal proof.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2309_00628.Defs` | Algorithm 1 (`Algoritmo 1`, naive multiplication), exact scalar operation counts, `O(mnk)` / `O(n ^ 3)` bounds, quadrant decomposition (`Quadrants`, `splitQuadrants`, `joinQuadrants`), and schedule state types (`TwoTempState`, `InPlaceResult`, `InPlaceState`). |
| `Papers.arxiv_2309_00628.Strassen` | Section 2.2 Strassen `2 × 2` scheme, Algorithm 2 (`Algoritmo 2`), closed-form arithmetic count `7 * n ^ (log₂ 7) - 6 * n ^ 2`, `O(n ^ (log₂ 7))` bound, and Table 1 exponent bound `log₂ 7 ≤ 2.8074`. |
| `Papers.arxiv_2309_00628.Winograd` | Section 2.3 Knuth (1997) formulation and Algorithm 3 (`Algoritmo 3`), Boyer–Dumas–Pernet–Zhou (2009) 22-operation block formulation, canonical `winogradScheme`, and complexity comparison with Strassen. |
| `Papers.arxiv_2309_00628.MemorySchedules` | Section 3.3 step-by-step register state machines for *Two Temp Winograd* (`Tabela 2`) and destructive *In-Place Winograd* (`Tabela 3`), plus auxiliary scalar memory bound. |
| `Papers.arxiv_2309_00628.VariantsAndCutoff` | Sections 3.1, 3.2, 3.4, and 3.5: rectangular zero-padding, *Strassen Mod* / *Winograd Mod*, the `n ≤ 12` cutoff derivation, *Strassen Mod2* / *Winograd Mod2*, *Two Temp / In-Place Winograd Mod*, and non-degenerate witnesses. |
| `Papers.arxiv_2309_00628` | Root re-export module for all five submodules. |

## Source-to-Lean Correspondence

Original source labels are in Portuguese (`main.tex`, `arXiv:2309.00628`):

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2309_00628` |
| :--- | :--- |
| `Tabela 1` (`main.tex:59`): Strassen exponent $\omega \le 2.8074$ | `strassen_exponent_lt`, `strassen_exponent_le` |
| `Seção 2.1`, `Algoritmo 1` (`main.tex:84-115`): *Método ingênuo* | `naiveInnerLoop`, `naiveMul`, `naiveMul_eq_mul`, `naiveMul_eq_standardScheme`, `naiveTotalOps`, `naiveTotalOps_isBigO_rect`, `naiveTotalOps_isBigO_cube` |
| `Seção 2.2` (`main.tex:116-175`): Strassen `2 × 2` products & 7 mults / 18 adds | `strassenStep`, `strassenStep_eq_mul`, `strassen2x2`, `strassen2x2_eq_scheme`, `strassen2x2_eq_mul`, `strassen2x2_addCost`, `strassen_2x2_counts` |
| `Seção 2.2`, `Algoritmo 2` (`main.tex:175-200`): recursive Strassen & $7n^{\log_2 7} - 6n^2$ | `strassenMul`, `strassenMul_eq_mul`, `strassenScalarMuls_eq`, `strassenScalarAdds_eq`, `strassenTotalOps_eq`, `strassenTotalOps_real`, `strassenTotalOps_isBigO` |
| `Seção 2.3`, `Algoritmo 3` (`main.tex:202-222`, `311-333`, `361`): Knuth (1997) Strassen-Winograd | `knuthWinogradStep`, `knuthWinogradStep_eq_mul`, `knuthWinograd2x2_eq_mul`, `winogradKnuthMul`, `winogradKnuthMul_eq_mul`, `strassenCalls_lt_winogradKnuthUnsharedCalls` |
| `Seção 2.3` (`main.tex:224-306`, `510`): Boyer–Dumas–Pernet–Zhou (2009) 22-op block formulation | `winogradBDPZStep`, `winogradBDPZStep_eq_mul`, `winogradBDPZ2x2_eq_scheme`, `winogradScheme`, `isExact_winogradScheme`, `satisfiesBrent_winogradScheme`, `isTernary_winogradScheme`, `winogradMul`, `winogradMul_eq_mul`, `winograd_2x2_counts`, `winogradTotalOps_real`, `winogradTotalOps_lt_strassenTotalOps`, `winogradTotalOps_isTheta_strassenTotalOps` |
| `Seção 3.1` (`main.tex:366-370`): *Tratando matrizes não-quadradas* (zero padding) | `padMatrix`, `unpadMatrix`, `padExp`, `dims_le_two_pow_padExp`, `unpadMatrix_padMatrix_mul`, `paddedStrassenMul_eq_mul`, `paddedWinogradMul_eq_mul` |
| `Seção 3.2` (`main.tex:371-423`): *Interrompendo a recursão mais cedo* (*Strassen Mod*, *Winograd Mod*) | `win2x2`, `win4x4`, `win8x8`, `winogradModMul`, `winogradModMul_eq_mul`, `strassenModMul`, `strassenModMul_eq_mul`, `recursiveSplitCount_lt_of_pos` |
| `Seção 3.3`, `Tabela 2` (`main.tex:429-451`): *Two Temp Winograd* | `TwoTempState`, `twoTempStep`, `twoTempStep_preserves_inputs`, `twoTempStep_correct`, `twoTempWinogradMul`, `twoTempWinogradMul_eq_mul`, `three_mul_twoTempAuxScalars` |
| `Seção 3.3`, `Tabela 3` (`main.tex:453-474`): *In-Place Winograd* | `InPlaceResult`, `InPlaceState`, `inPlaceStep`, `inPlaceStep_correct`, `inPlaceWinogradMul`, `inPlaceWinogradMul_eq_mul` |
| `Seção 3.4` (`main.tex:496-541`): cutoff criterion $n \le 12$, *Strassen Mod2*, *Winograd Mod2* | `naiveCostReal`, `addCostReal`, `winogradStepCostReal`, `cutoff_ineq_iff`, `cutoff_reciprocal_iff`, `cutoff_cost_iff_reciprocal`, `square_cutoff_iff`, `square_cutoff_nat_iff`, `strassen18_square_cutoff_iff`, `powTwo_le_twelve_iff`, `strassenMod2Mul_eq_mul`, `winogradMod2Mul_eq_mul`, `strassenMod2TotalOps_lt_naive`, `winogradMod2TotalOps_lt_naive`, `strassenMod2TotalOps_lt_strassen`, `winogradMod2TotalOps_lt_winograd` |
| `Seção 3.5` (`main.tex:542-563`): *Two Temp Winograd Mod*, *In-Place Winograd Mod* | `twoTempWinogradModMul`, `twoTempWinogradModMul_eq_mul`, `inPlaceWinogradModMul`, `inPlaceWinogradModMul_eq_mul` |

## Formalization Notes

- **Noncommutative ring generality**: While the paper states its matrices over $\mathbb{R}$, all algebraic identities and recursive multiplication algorithms (`naiveMul`, `strassenMul`, `winogradKnuthMul`, `winogradMul`, `twoTempWinogradMul`, `inPlaceWinogradMul`, and all `Mod`/`Mod2` variants) hold over an arbitrary associative (possibly noncommutative) ring `R` (`Semiring R` for naive multiplication and zero-padding). Noncommutative witnesses (`witness_noncomm_2x2`, `witness_noncomm_4x4`, `witness_inPlace_destructive_clobber`) confirm that neither commutativity nor preservation of overwritten input buffers in Table 3 is assumed.
- **Loop variable shadowing in `Algoritmo 1` (`main.tex:94-103`)**: In the pseudocode of Algorithm 1, the innermost summation variable is written `k = 1:n`, reusing the symbol `k` of the column dimension of `B_{n × k}`. Our `naiveInnerLoop` and `naiveMul` follow the defining equation `c_{ij} = \sum_{p=1}^n a_{ip} b_{pj}` (`main.tex:88`) with an explicit distinct inner index.
- **Unshared vs. shared recursive calls in `Algoritmo 3` (`main.tex:311-333`, `361`)**: The paper observes that its Knuth-formula implementation performs one additional recursive multiplication per level compared to Strassen (8 instead of 7, since `aA` is evaluated in both `W` and `C_{11}`). We prove both full correctness of Algorithm 3 (`winogradKnuthMul_eq_mul`) and the strict recursive-call comparison (`strassenCalls_lt_winogradKnuthUnsharedCalls`), alongside the 7-multiplication / 15-addition Boyer–Dumas–Pernet–Zhou schedule (`winogradMul`).
- **Exact scalar cost model in the `n ≤ 12` cutoff derivation (`main.tex:501-510`)**: The equivalence of `M(m, k, n) ≤ 7 M(m/2, k/2, n/2) + 4 G(m/2, k/2) + 4 G(k/2, n/2) + 7 G(m/2, n/2)` with `mkn ≤ 4(mk + kn + mn)` and `1 ≤ 4(1/n + 1/k + 1/m)` (yielding `n ≤ 12` for square matrices) holds identically under the exact scalar arithmetic counts `M(m, k, n) = 2mkn - mn` (multiplications plus additions) and `G(m, n) = mn`, using the 15-addition Winograd step (4 + 4 + 7 block additions, matching the coefficients in `main.tex:501`). We also prove the corresponding threshold `n ≤ 15` (`strassen18_square_cutoff_iff`) for classic 18-addition Strassen (5 + 5 + 8 block additions), so the `n ≤ 12` cutoff is valid for both hybrid variants.
- **Destructive soundness of *In-Place Winograd* (`Tabela 3`, `main.tex:455-474`)**: Modeling each recursive sub-multiplication as returning arbitrary post-call buffer contents (`InPlaceResult.leftBuf`, `InPlaceResult.rightBuf`) that are immediately written back into the operand slots confirms mathematically that Table 3 never reads any quadrant after a recursive multiplication consumes it, so zero auxiliary temporary matrices are needed at any recursion depth.
