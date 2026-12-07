# A New Lower Bound in the $abc$ Conjecture (`arXiv:2301.11056v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A New Lower Bound in the $abc$ Conjecture*
- **Author(s)**: Curtis Bright
- **Copyright**: Copyright © 2023 Curtis Bright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11056 (`arXiv:2301.11056v2`); DOI: https://doi.org/10.4153/S0008439523000784; Can. Math. Bull. 67 (2024) 369-378
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This Lean 4 formalization proves all theorems, lemmas, and corollaries of Curtis Bright's
*A new lower bound in the $abc$ conjecture* (`arXiv:2301.11056v2`, *Can. Math. Bull.* 67 (2024),
369–378) unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Main Theorem (`infinitely_many_abcTriples_explicit`)**: There exist infinitely many coprime
  positive integer triples $(a, b, c)$ with $a + b = c$ such that
  $$c \ge \mathrm{rad}(abc)\exp\!\left(\frac{6.563\sqrt{\log c}}{\log\log c}\right).$$
- **Parametric Bound (`infinitely_many_abcTriples_of_delta`)**: For any $\delta > 0$ such that
  every full-rank $n$-dimensional $\mathbb{Z}$-lattice $L$ contains a nonzero vector $v \in L$
  with $\|v\|_1 \le (n/\delta + O(\log n))\,\mathrm{covol}(L)^{1/n}$, there exist infinitely many
  $abc$ triples satisfying
  $$c \ge \mathrm{rad}(abc)\exp\!\left(\frac{4\sqrt{2(\delta/e)\log c}}{\log\log c}\right).$$
- **Blichfeldt–Rankin $\ell_1$ Lattice Packing Bound (`ZLattice.l1HermiteConst_le_rankin`,
  `ZLattice.exists_l1MinNorm_le_rankin_const`, `ZLattice.rankinDelta_opt_gt`)**: Proved from
  scratch via Blichfeldt's truncated $\ell_p$-kernel ($p = 1/x$), Hölder's inequality,
  fundamental-domain tiling, Stirling's formula, and verified rational Taylor bounds at
  $x_0 = 0.645467$ showing $\Delta(x_0) > 3.65931$.
- **$\ell_1$ Minkowski–Hlawka Lower Bound (`ZLattice.factorial_rpow_div_two_le_l1HermiteConst`,
  `ZLattice.div_two_exp_one_le_l1HermiteConst`, `ZLattice.le_two_mul_exp_one_of_l1HermiteConst_le`)**:
  Proved from scratch via prime-lattice averaging over lines in $(\mathbb{Z}/p\mathbb{Z})^n$,
  establishing $\delta_n \ge (n!)^{1/n}/2 \ge n/(2e)$ for $n \ge 2$ and $\delta \le 2e$.

## Section-to-Module Correspondence

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2301_11056.*` / `ZLattice.*`) |
|:--- |:--- |:--- |
| Section 1 ($abc$ triples and radical) | `OddPrimeLattice.lean`, `KernelAbcBound.lean` | `IsAbcTriple`, `UniqueFactorizationMonoid.radical` |
| Section 2 (Height and odd primes $p_i$) | `OddPrimeLattice.lean` | `ratHeight`, `oddPrime` |
| Subsection 2.1, Lemma 2.1 | `OddPrimeLattice.lean` | `oddPrimeLattice`, `oddPrimeLatticeMulEquiv`, `l1Norm_oddPrimeCoordEquiv_eq_two_mul_log_ratHeight` |
| Subsection 2.2, Lemma 2.2 | `OddPrimeLattice.lean` | `oddPrimeModHom`, `kernelSublattice`, `relIndex_kernelSublattice` |
| Subsection 2.3, Lemma 2.3 | `HermiteL1Bounds.lean`, `PaperLib/.../RankinL1Bound.lean` | `rankin_l1HermiteConst_le`, `rankin_bound_isEquivalent`, `ZLattice.l1HermiteConst_le_rankin` |
| Subsection 2.3, Corollary 2.4 | `HermiteL1Bounds.lean`, `PaperLib/.../RankinL1Bound.lean` | `exists_maxOn_rankinDelta_permissible`, `ZLattice.rankinDelta`, `ZLattice.exists_l1MinNorm_le_rankin_const`, `ZLattice.rankinDelta_opt_gt` |
| Subsection 2.3 ($\ell_1$ Minkowski--Hlawka bound) | `HermiteL1Bounds.lean`, `PaperLib/.../L1MinkowskiHlawka.lean` | `minkowski_hlawka_l1HermiteConst_ge`, `delta_le_two_mul_exp_one`, `ZLattice.factorial_rpow_div_two_le_l1HermiteConst`, `ZLattice.le_two_mul_exp_one_of_l1HermiteConst_le` |
| Subsection 2.4, Lemma 2.5 | `FullKernelSublattice.lean` | `fullOddPrimeLattice`, `fullKernelSublattice`, `covolume_fullKernelSublattice` |
| Subsection 2.4, Lemma 2.6 | `FullKernelSublattice.lean` | `covolume_fullKernelSublattice_rpow_isBigO` |
| Subsection 2.4, Lemma 2.7 | `FullKernelSublattice.lean` | `n_cube_mul_abs_last_le_l1Norm` |
| Subsection 2.5, Equation (2.1) | `PrimeAsymptotics.lean` | `logIntegral_expansion_isBigO` |
| Subsection 2.5 & Appendix, Lemma 2.8 | `PrimeAsymptotics.lean` | `sum_log_oddPrimes_isBigO` |
| Subsection 2.5 & Appendix, Lemma 2.9 | `PrimeAsymptotics.lean` | `sum_log_log_oddPrimes_isBigO` |
| Section 3, Lemma 3.1 | `KernelAbcBound.lean` | `exists_abcTriple_of_kernelSublattice_explicit`, `exists_abcTriple_of_kernelSublattice` |
| Subsection 3.1, Theorem 3.2 & explicit $6.563$ bound | `ExceptionalAbcTriples.lean` | `exists_large_abcTriple_of_delta`, `infinitely_many_abcTriples_of_delta`, `exists_large_abcTriple_explicit`, `infinitely_many_abcTriples_explicit` |

## Reusable Library Modules

- `PaperLib.NumberTheory.GeometryOfNumbers.RankinL1`: $\ell_p$-ball volumes
  (`MeasureTheory.volume_real_lpBall`, `MeasureTheory.volume_real_l1Ball`), coordinate $\ell_1$-norm
  (`ZLattice.l1Norm`), first $\ell_1$ successive minimum (`ZLattice.l1MinNorm`), $\ell_1$ Hermite
  constant (`ZLattice.l1HermiteConst`), and Minkowski's $\ell_1$ lattice bound
  (`ZLattice.exists_ne_zero_mem_l1Norm_le_factorial`, `ZLattice.l1HermiteConst_le_factorial_rpow`,
  `ZLattice.one_le_l1HermiteConst`).
- `PaperLib.NumberTheory.GeometryOfNumbers.RankinL1Bound`: Blichfeldt–Rankin $\ell_1$ Hermite
  constant upper bound (`ZLattice.l1HermiteConst_le_rankin`), Rankin's asymptotic constant
  (`ZLattice.rankinDelta`), Stirling asymptotic linear bound
  (`ZLattice.exists_l1MinNorm_le_rankin_const`), and numerical lower bound
  (`ZLattice.rankinDelta_opt_gt`).
- `PaperLib.NumberTheory.GeometryOfNumbers.L1MinkowskiHlawka`: attainment of the first $\ell_1$
  successive minimum (`ZLattice.exists_l1Norm_eq_l1MinNorm`), attainment form of the $\ell_1$
  Hermite inequality (`ZLattice.exists_ne_zero_mem_l1Norm_le_hermite`), and the $\ell_1$
  Minkowski–Hlawka lower bound (`ZLattice.factorial_rpow_div_two_le_l1HermiteConst`,
  `ZLattice.div_two_exp_one_le_l1HermiteConst`, `ZLattice.le_two_mul_exp_one_of_l1HermiteConst_le`).
