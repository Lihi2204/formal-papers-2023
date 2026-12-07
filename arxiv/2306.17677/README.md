# Dunkl Symplectic Algebra in Generalized Calogero Models (`arXiv:2306.17677v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Dunkl symplectic algebra in generalized Calogero models*
- **Author(s)**: Tigran Hakobyan
- **Copyright**: Copyright © 2023 Tigran Hakobyan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.17677 (`arXiv:2306.17677v1`); DOI: https://doi.org/10.1088/1751-8121/adaf85; J. Phys. A: Math. Theor. 58, 065201 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of `main.tex` (`arXiv:2306.17677v1`, Sections II–V and Appendices A–B; Section I is introduction and Section VI is conclusion prose) proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

All operators (Dunkl operators $\nabla_i$, exchange matrices $S_{ij}$, creation/annihilation operators $a_i^\pm$, symplectic generators $E_{ij}, F_{ij}^\pm$, angular momentum $L_{ij}$, conformal generators $K_\pm, K_3$ and rotated $K'_\pm, K'_3$, Liouville integrals $I_n$ and descendants $I_{n,l}$) are modeled faithfully in the associative algebra `Module.End K (SmoothMap (configOpens N) K)` (aliased as `SmoothConfigFun N K` / `ConfigOp N K`) of smooth functions on the real $A_{N-1}$ hyperplane complement
$$U_N = \{ x : \mathrm{Fin}\,N \to \mathbb{R} \mid \mathrm{Function.Injective}\,x \},$$
with formal $L^2(U_N, dx)$ adjoints verified by integration by parts on compactly supported test functions $C_c^\infty(U_N, \mathbb{C})$.

Fifteen localized typographical, sign, coefficient, or index-range discrepancies in `main.tex` (documented under `## Formalization Notes` below) are explicitly refuted on `SmoothMap (configOpens N) K` / `ConfigOp N K` under standard Lean axioms and paired with their sharp repaired identities, so all downstream sections and results of the paper hold in full.

## Module Map

| Module | Source Coverage | Summary |
| :--- | :--- | :--- |
| [`ConfigSpace.lean`](Papers/arxiv_2306_17677/ConfigSpace.lean) | Preliminaries | Hyperplane complement $U_N$, `SmoothMap (configOpens N) K`, $\partial_i$, $x_i$, $(x_i-x_j)^{-1}$, $s_{ij}$, `polyToSmooth` |
| [`ConfigFunctions.lean`](Papers/arxiv_2306_17677/ConfigFunctions.lean) | Preliminaries | $r^2$, $r\partial_r$, $\partial^2$, Gaussian $e^{-r^2/2}$, Vandermonde weight $\phi$, $r^a$, $P(r^2)$ compositions |
| [`FormalAdjoint.lean`](Papers/arxiv_2306_17677/FormalAdjoint.lean) | Hermitian conjugation | Formal $L^2(U_N, dx)$ adjoints on $C_c^\infty(U_N, \mathbb{C})$ via divergence/swap invariance |
| [`DunklAlgebra.lean`](Papers/arxiv_2306_17677/DunklAlgebra.lean) | Section II (L221–442) | $\nabla_i$, $S_{ij}$, $S$, $H$, $a_i^\pm$, $A^\pm$, Fock eigenstates $\|0\rangle$, $\|{\bf n}\rangle$, $\|{\bf k}\rangle_{\mathrm{sym}}$, L435 repair |
| [`SymplecticAlgebra.lean`](Papers/arxiv_2306_17677/SymplecticAlgebra.lean) | Sections III.A–III.C (L476–710) | $E_{ij}, F_{ij}^\pm, L_{ij}, I_{ij}, H_\Omega$, $u(N)$ Casimir, crossing relation, all $[F,F^+]$ / $[F,E]$ / $[F,L]$ identities |
| [`ConformalSubalgebra.lean`](Papers/arxiv_2306_17677/ConformalSubalgebra.lean) | Section III.D (L712–809) | $sl(2,\mathbb{R}) \cong so(1,2)$ basis $K_\pm, K_3, K_1, K_2$, `IsSl2Triple`, $K^2 \leftrightarrow H_\Omega$, mixed Weyl–conformal brackets |
| [`DeformedHarmonics.lean`](Papers/arxiv_2306_17677/DeformedHarmonics.lean) | Section IV.A & App. B (L821–936, L1656–1760) | Free $H_0$, shifted $\nabla'_i$ and $H'_0$, deformed Leibniz rule, $r^{2(1-E_0)}$ harmonicity, $h_{\bf n}$, $h_{\bf k}^{\mathrm{sym}}$, Eq. (55) |
| [`Wavefunctions.lean`](Papers/arxiv_2306_17677/Wavefunctions.lean) | Sections IV.B–IV.C (L937–1234) | $H_\Omega(\phi h_{\bf n})$, radial similarity Eq. (59), $\Psi_{{\bf n},k}$, $\Psi^{\mathrm{sym}}_{\bf k}$, Laguerre recurrences, conformal ladders |
| [`WeylOrdering.lean`](Papers/arxiv_2306_17677/WeylOrdering.lean) | Appendix A (L1616–1654) | General noncommutative Weyl product $(a^l b^k)_W$, binomial theorem, inner-derivation formula |
| [`IntegralsWeyl.lean`](Papers/arxiv_2306_17677/IntegralsWeyl.lean) | Section V (L1235–1557) | Rotated $sl(2,\mathbb{R})$ ($K'_\pm, K'_3$), $\exp(\theta\,\mathrm{ad}_{K_1})$, $I_n$, $I_{n,l}$, Weyl formula, product multiplets $I^{n_1,n_2}_{n_1+n_2-2k}$, $I^{1,1}_0$ |

## Canonical Upstream Dependencies

- **`Mathlib`**: smooth differential calculus (`ContDiffOn`, `fderiv`, `lineDeriv`, integration by parts, Schwarz symmetry), `MvPolynomial` / `Polynomial`, `Mathlib.Algebra.Lie.Sl2` (`IsSl2Triple`), real trigonometric/exponential calculus.
- **`PaperLib.Analysis.Distribution.SmoothMap`**: `SmoothMap`, `SmoothMap.ofContDiff`, `SmoothMap.ofContDiffOn`, `SmoothMap.mulLeftCLM`, `SmoothMap.lineDerivCLM`, and `SmoothMap.compCLM` on `configOpens N`.
- **`PaperLib.Combinatorics.SymmetricFunction.Jack.{Cherednik,Dunkl}`**: `MvPolynomial.swapVar`, `MvPolynomial.divDiff`, and polynomial shifted Dunkl operator `MvPolynomial.dunklOp`.
- **`PaperLib.Analysis.OrthogonalPolynomials.{GenLaguerre,Laguerre.Basic}`**: `Polynomial.genLaguerre`, ODE (`Polynomial.genLaguerre_ode`), and generalized Laguerre polynomial recurrences.

## Formalization Notes

All items below refer to the compiled text of `arXiv:2306.17677v1` (`main.tex`). Each is a localized coefficient, sign, index, or range discrepancy in the source text: the formalization provides a standard-Lean-axioms disproof theorem for the literal compiled statement alongside the exact repaired identity and all downstream theorems.

1. **Center-of-mass lowering action on symmetric Fock states (`main.tex:430-436`, Eq. (19), L435)**:
   Because $A_1^\pm = \sum_{i=1}^N a_i^\pm = \sqrt{N} A^\pm$ and $[A^-, A^+] = 1$, we have $[A_1^-, A_1^+] = N$ (`powerSumAnnihil_one_comm_powerSumCreate_one`). Consequently the $l = 1$ term of $A_1^- |{\bf k}\rangle_{\mathrm{sym}}$ carries coefficient $N k_1$ rather than $1 \cdot k_1$.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L435_A1_disproof` (`DunklAlgebra.lean`, holds for all $N \ge 2$ and all $g \in \mathbb{R}$ on ${\bf k} = {\bf e}_1$).
   - Sharp repair: `Papers.arxiv_2306_17677.powerSumAnnihil_one_symFockState` (`DunklAlgebra.lean`).

2. **Sign in the Dunkl angular momentum commutator (`main.tex:550-552`, L551)**:
   Antisymmetry within each index pair ($L_{ab} = -L_{ba}$) and direct expansion from Eq. (21) require $-L_{jl} S_{ik}$ rather than $+L_{jl} S_{ik}$ as the fourth term in $[L_{ij}, L_{kl}] = \imath(L_{il} S_{jk} + L_{jk} S_{il} - L_{ik} S_{jl} - L_{jl} S_{ik})$.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L551_dunklAngMom_comm_disproof` (`SymplecticAlgebra.lean`, $N = 3$, $i = 0, j = 1, k = 0, l = 2$, arbitrary $g \in \mathbb{R}$).
   - Sharp repair: `Papers.arxiv_2306_17677.dunklAngMom_comm` (`SymplecticAlgebra.lean`).

3. **Double-contraction terms in distinct-index $[F_{ij}, F_{kl}^+]$ (`main.tex:625-626`, L626)**:
   For pairwise distinct $i, j, k, l$, commuting $a_i$ and $a_k^+$ across $F_{ij} F_{kl}^+$ via $a_j a_l^+ = E_{lj} + S_{lj}$ and $[a_i, a_k^+] = S_{ik}$ yields two additional double-contraction terms $+S_{ik} S_{jl} + S_{il} S_{jk}$ omitted in the printed identity.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L626_sympF_comm_sympFPlus_distinct_disproof` (`SymplecticAlgebra.lean`, $N = 4$, any $g \ne 0$).
   - Sharp repair: `Papers.arxiv_2306_17677.sympF_comm_sympFPlus_of_pairwise_ne` (`SymplecticAlgebra.lean`).

4. **Index typo in distinct-index $[F_{ij}, E_{kl}]$ (`main.tex:627-629`, L628)**:
   For pairwise distinct $i, j, k, l$, the second term of $[F_{ij}, E_{kl}]$ is $F_{il} S_{jk}$ (preserving index $i$), rather than $F_{kl} S_{jk}$.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L628_sympF_comm_sympE_distinct_disproof` (`SymplecticAlgebra.lean`, $N = 4$, any $g \ne 0$).
   - Sharp repair: `Papers.arxiv_2306_17677.sympF_comm_sympE_of_pairwise_ne` (`SymplecticAlgebra.lean`).

5. **Missing diagonal exchange term in $[F_{ii}, F_{ii}^+]$ (`main.tex:694-698`, Eq. (35), L695–697)**:
   Expanding $a_i S_{ii} a_i^+ = a_i(1 - \sum_{k \ne i} S_{ik})a_i^+$ contributes an additional $+S_{ii}$ term absent in Eq. (35).
   - Disproof: `Papers.arxiv_2306_17677.erratum_L695_sympFii_disproof` (`SymplecticAlgebra.lean`, holds for all $N \ge 1$ and all couplings $g$).
   - Sharp repair: `Papers.arxiv_2306_17677.sympF_self_comm_sympFPlus_self_diag` (`SymplecticAlgebra.lean`).

6. **Missing cross-exchange terms in $\sum_i S_{ii}^2$ (`main.tex:734-736`, L735)**:
   Since $\sum_j S_{ij} = 1$, $N - 2S = \sum_i S_{ii}^2 + \sum_i \sum_{k \ne i} S_{ii} S_{ik}$, whereas $\sum_i S_{ii}^2$ itself retains $g^2 N(N - 1) - 2S$ plus the three-body transposition sum relative to $N - 2S$. (The conformal algebra relations Eq. (38) still hold directly.)
   - Disproof: `Papers.arxiv_2306_17677.erratum_L735_sum_exchangeMat_sq_disproof` (`ConformalSubalgebra.lean`, $N = 2$, any $g \ne 0$).
   - Sharp repair: `Papers.arxiv_2306_17677.sum_exchangeMat_self_sq` and `Papers.arxiv_2306_17677.sum_exchangeMat_self_sq_add_offdiag` (`ConformalSubalgebra.lean`).

7. **Center-of-mass lowering coefficient in $K_- |k_1, k_2\rangle_{\mathrm{sym}}$ (`main.tex:1184-1189`, L1185–1188)**:
   Because $[K_-, A_1^+] = A_1^-$ and $[A_1^-, A_1^+] = N$, commuting $K_-$ past $(A_1^+)^{k_1}$ yields $\frac{1}{2} N k_1 (k_1 - 1) |k_1 - 2, k_2\rangle_{\mathrm{sym}}$ rather than $(k_1 - 1) |k_1 - 2, k_2\rangle_{\mathrm{sym}}$.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L1188_conformalKMinus_symFockState_disproof` (`Wavefunctions.lean`, all $N \ge 2$, any $g \in \mathbb{R}$, at $k_1 = 2, k_2 = 0$).
   - Sharp repair: `Papers.arxiv_2306_17677.conformalKMinus_symFockState_two` (`Wavefunctions.lean`).

8. **Missing factor $2^{k_2}$ in the Fock–spherical similarity map (`main.tex:1193-1195`, L1194)**:
   Because $A_2^+ = 2 K_+$ while $K_+ \Psi^{\mathrm{sym}}_{\dots k_2 - 1 \dots} = -k_2 \Psi^{\mathrm{sym}}_{\dots k_2 \dots}$ (Eq. (68)), the exact normalization carries $(-2)^{k_2} k_2!$ rather than $(-1)^{k_2} k_2!$.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L1194_similarity_disproof` (`Wavefunctions.lean`, all $N \ge 2$, any $g \in \mathbb{R}$).
   - Sharp repair: `Papers.arxiv_2306_17677.symFockState_eq_symSphericalWavefun_of_only_k2` (`Wavefunctions.lean`).

9. **Rotation angle sign in $K'_\alpha = e^{\pm \frac{\pi}{2} K_1} K_\alpha e^{\mp \frac{\pi}{2} K_1}$ (`main.tex:1258-1260`, Eq. (74), L1259)**:
   Because $[K_1, K_2] = K_3$ and $[K_1, K_3] = -K_2$, $\exp(\theta\,\mathrm{ad}_{K_1})$ acts by $K_2 \mapsto \cos\theta\,K_2 + \sin\theta\,K_3$ and $K_3 \mapsto -\sin\theta\,K_2 + \cos\theta\,K_3$. Thus $\theta = -\pi/2$ yields L1265–1278 ($K'_2 = -K_3, K'_3 = K_2$), whereas $\theta = +\pi/2$ yields $(a_i, a_i^+, H) \mapsto (\nabla_i, x_i, -2 K'_3)$ in L1290–1297.
   - Disproof: `Papers.arxiv_2306_17677.erratum_L1259_rot_sign_disproof` (`IntegralsWeyl.lean`, all $N \ge 1$ and all $g$).
   - Sharp repair: `Papers.arxiv_2306_17677.expAdK1Three_neg_pi_div_two` and `Papers.arxiv_2306_17677.expAdK1Half_pi_div_two_ladder` (`IntegralsWeyl.lean`).

10. **Adjoint conformal Casimir eigenvalue on Liouville multiplets (`main.tex:1375-1378`, Eq. (83), L1377)**:
    Substituting $s' = n / 2$ (Eq. (79)) into $-s'(s' + 1)$ gives $-\frac{1}{4} n (n + 2)$ rather than $-\frac{1}{4} n (n + 1)$.
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1377_casimir_disproof` (`IntegralsWeyl.lean`, at $n = 2, l = 0$ for all $N \ge 1$).
    - Sharp repair: `Papers.arxiv_2306_17677.adConformalCasimir_liouvilleDesc` and `Papers.arxiv_2306_17677.adConformalCasimir_liouvilleDesc_div_four` (`IntegralsWeyl.lean`).

11. **Missing exponent in $I_{n,n}$ (`main.tex:1419-1421`, L1420)**:
    From Eq. (84) at $l = n$ (e.g. $I_{2,2} = 2 r^2 = 2 \sum_i x_i^2$), the summand is $x_i^n$ rather than $x_i$.
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1420_Inn_disproof` (`IntegralsWeyl.lean`, at $n = 2$ for all $N \ge 1$).
    - Sharp repair: `Papers.arxiv_2306_17677.liouvilleDesc_self` (`IntegralsWeyl.lean`).

12. **Coefficient and sign in the descendant generating polynomial $I_n(v)$ (`main.tex:1427-1429`, L1428)**:
    Combining Eq. (84) with the Weyl binomial theorem Eq. (A2) requires $\frac{v^l}{l!}$ instead of $(-v)^l$: $\sum_{l=0}^n \frac{v^l}{l!} I_{n,l} = \sum_{i=1}^N (\nabla_i - v x_i)^n$.
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1428_generating_disproof` (`IntegralsWeyl.lean`, at $n = 1, v = 1$ for all $N \ge 1$).
    - Sharp repair: `Papers.arxiv_2306_17677.liouvilleGenPoly_eq` (`IntegralsWeyl.lean`).

13. **Summation index range for product-multiplet integrals (`main.tex:1499-1506`, L1500)**:
    The Clebsch–Gordan decomposition $s_1 \otimes s_2 = \bigoplus_{s=|s_1 - s_2|}^{s_1 + s_2} (s)$ runs for $0 \le k \le 2\min(s_1, s_2) = \min(n_1, n_2)$ rather than $0 \le k \le |n_1 - n_2|$. At $n_1 = n_2 = 2, k = 2$, $k > |2 - 2| = 0$ yet $I^{2,2}_0 = 16 K^2 \ne 0$ commutes with $H_0$; conversely at $n_1 = 1, n_2 = 4, k = 3 \le |1 - 4|$, $s = -1/2 < 0$ and $I^{1,4}_{-1} = 0$.
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1500_range_disproof` (`IntegralsWeyl.lean`, all $N \ge 1$ and all $g$).
    - Sharp repair: `Papers.arxiv_2306_17677.rotKPlus_comm_prodMultipletIntegral`, `Papers.arxiv_2306_17677.prodMultipletIntegral_eq_zero_of_lt`, and `Papers.arxiv_2306_17677.rotK3_comm_prodMultipletIntegral` (`IntegralsWeyl.lean`).

14. **Missing factor of $2$ in $I^{n,2}_n$ (`main.tex:1524-1528`, L1525–1527)**:
    Using $I_2 = 2 K'_+$ and $I_{2,1} = 4 K'_3$ (Eq. (82)) in $I^{n,2}_n = \{I_{n,1}, I_2\} - \frac{n}{2} \{I_n, I_{2,1}\}$ gives $2 \{I_{n,1}, K'_+\} - 2n \{I_n, K'_3\} = 4 [K^2, I_n] = -[H_\Omega, I_n]$, whereas L1525–1527 prints $\{I_{n,1}, K'_+\} - 2n \{I_n, K'_3\} = 2 [K^2, I_n] = -\frac{1}{2} [H_\Omega, I_n]$.
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1525_1527_disproof` (`IntegralsWeyl.lean`, at $n = 1$ for all $N \ge 2$ and all $g \in \mathbb{C}$).
    - Sharp repair: `Papers.arxiv_2306_17677.prodMultipletIntegral_two_right` and `Papers.arxiv_2306_17677.prodMultipletIntegral_two_right_angular` (`IntegralsWeyl.lean`).

15. **Sign of the component singlet $I^{1,1}_0(i,j)$ (`main.tex:1550-1554`, L1551–1553)**:
    At Eq. (23) (`main.tex:540`), `arXiv:2306.17677v1` defines $L_{ij} = +\imath (E_{ij} - E_{ji}) = +\imath (x_i \nabla_j - x_j \nabla_i)$ (formalized by `Papers.arxiv_2306_17677.dunklAngMom`). With $I_1 = \nabla_i, I_{1,1} = -x_i, I'_1 = \nabla_j, I'_{1,1} = -x_j$, expanding $\frac{1}{2}\{I_{1,1}, I'_1\} - \frac{1}{2}\{I_1, I'_{1,1}\}$ gives $x_j \nabla_i - x_i \nabla_j = +\imath L_{ij}$ rather than $-\imath L_{ij}$ (whereas the printed $-\imath L_{ij}$ at `main.tex:1553` corresponds to the opposite sign convention $L_{ij} = -\imath(E_{ij} - E_{ji})$; all quadratic and vanishing-commutator identities such as $H_\Omega$, $L^2$, $[H, L_{ij}]=0$, $[H_\Omega, L_{ij}]=0$, $[K_\alpha, L_{ij}]=0$, and $[H_0, L_{ij}]=0$ are invariant under the sign choice).
    - Disproof: `Papers.arxiv_2306_17677.erratum_L1551_singlet_sign_disproof` (`IntegralsWeyl.lean`, $N \ge 2$, $i = 0, j = 1$, all $g \in \mathbb{C}$).
    - Sharp repair: `Papers.arxiv_2306_17677.componentSinglet_eq_dunklAngMom` (`IntegralsWeyl.lean`).

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2306_17677
```
