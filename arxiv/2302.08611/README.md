# Computing the Characteristic Polynomial of Endomorphisms of a Finite Drinfeld Module Using Crystalline Cohomology

Complete, `sorry`-free Lean 4 formalization of Yossef Musleh and Éric Schost, *Computing the Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline Cohomology* (`arXiv:2302.08611`), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Computing the Characteristic Polynomial of Endomorphisms of a finite Drinfeld Module using Crystalline Cohomology*
- **Author(s)**: Yossef Musleh, Éric Schost
- **Copyright**: \copyrightyear{2023}
- **Source**: https://arxiv.org/abs/2302.08611 (`arXiv:2302.08611`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

For a finite field $F = \mathbb{F}_q$, a finite extension $L / F$ of degree $n = [L : F]$, a structure homomorphism $\gamma : F[x] \to L$ with monic irreducible kernel generator $\mathfrak{p} \in F[x]$ of degree $m = \deg \mathfrak{p} \mid n$, and a rank-$r$ Drinfeld $F[x]$-module $\phi : F[x] \to L\{\tau\}$, this package formalizes:

1. The Ore skew polynomial ring $L\{\tau\}$ (`TauCeti.OreExtension`), Drinfeld modules and endomorphisms (**Definition 1**), and the reduced characteristic polynomial $\chi_u(Z) \in F[x][Z]$ via splitting of the central simple algebra $\mathrm{End}^0_L(\phi)$ (**Definition 2**).
2. Crystalline cohomology $H_{\mathrm{crys}}(\phi, W)$ via $\phi$-derivations (**Definition 3**) and Gekeler's canonical basis $(\tau, \dots, \tau^r)$, together with Pink's degree bound, Frobenius invariance, and **Theorem 3** (Anglès' crystalline comparison theorem, `theorem_cpoly`).
3. Truncated crystalline cohomology over $W_k = L[y]/((y - \gamma_x)^k)$, Hensel/Newton lifting, the tangling isomorphism $T_k$, the bivariate presentation $W_k \simeq (F[y]/(\mathfrak{p}^k))[t]/(G_k)$, the linear projection $\chi_k$, **Corollary 1** (`corollary_corpoly`), and exact coefficient recovery at precision $k = \lceil (\deg_\tau u + 1) / m \rceil$.
4. All Section 5 algebraic algorithms and correctness proofs: **Lemma 1** (`lemma_rec`), companion and unit-lower-triangular $r \times r$ block-recurrence transitions (`blockRecLower`, `blockRecurrence_eq`, advancing $r$ steps simultaneously in $O(r^\omega k)$ operations in $L$ for Theorem 2 part 1), arbitrary-endomorphism banded products, divide-and-conquer right Euclidean division (`dcExpand`, `dcBasisCoords`), **Lemma 2** (`lemma_frob_mod`), baby-step giant-step Frobenius factorization in the descending product order of `main.tex:1084` (`bsgs_factorization`, `charpoly_bsgsFrobMatrixWk`), and the Garai–Papikian constant-term formula $a_0 = (-1)^{n(r+1) + r} N_{L/F}(\Delta_r)^{-1} \mathfrak{p}^{n/m}$ (`drinfeldCharpoly_frob_coeff_zero`).
5. Explicit deterministic `Cslib.FreeM` algorithms and bit-complexity bounds for **Theorem 1** (`theorem_mainresult`, prime-field and general cases) and **Theorem 2** (`theorem_mainresult2`, recurrence and divide-and-conquer division), parameterized over a Section 3 `BitCostModel` with concrete witness `BitCostModel.standard`.
6. Complete verification of the Section 5.5 rank-4 worked example over $\mathbb{F}_8 = \mathbb{F}_2[t]/(t^3 + t + 1)$ (`F8Field.eval_companionProd_eq_frobMatPaper`, `F8Field.charpoly_frobMatPaper`, `F8Field.drinfeldCharpoly_frob`) and a concrete non-prime-field ($m = 1 < 2 = n$) rank-2 witness over $\mathbb{F}_4$ (`F4Field.main_theorems_witness`).

## Summary of Formalized Results

All declarations live in `namespace Papers.arxiv_2302_08611` and are re-exported by [Papers/arxiv_2302_08611.lean](Papers/arxiv_2302_08611/).

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Definition 1 (`main.tex:300-307`) | `DrinfeldModule`, `DrinfeldEnd`, `frobEnd` | [Defs.lean](Papers/arxiv_2302_08611/Defs.lean) |
| Definition 2 (`main.tex:355-360`) | `reducedCharpolyCSA`, `reducedCharpolyK`, `drinfeldCharpoly` | [ReducedCharpoly.lean](Papers/arxiv_2302_08611/ReducedCharpoly.lean) |
| Cayley–Hamilton & Pink's bound (`main.tex:363-369`) | `eval_drinfeldCharpoly_eq_zero`, `natDegree_coeff_drinfeldCharpoly_le` | [ReducedCharpoly.lean](Papers/arxiv_2302_08611/ReducedCharpoly.lean) |
| Theorem 1 (`main.tex:422-433`) | `frobCharpolyPrimeProg`, `frobCharpolyGeneralProg`, `theorem_mainresult` | [Complexity.lean](Papers/arxiv_2302_08611/Complexity.lean) |
| Theorem 2 (`main.tex:451-459`) | `endoCharpolyRecurrenceProg`, `endoCharpolyDivisionProg`, `theorem_mainresult2` | [Complexity.lean](Papers/arxiv_2302_08611/Complexity.lean) |
| Definition 3 (`main.tex:679-683`) | `DrinfeldDerivation`, `evalXEquiv`, `canonicalBasisDeriv` | [Crystalline.lean](Papers/arxiv_2302_08611/Crystalline.lean) |
| Theorem 3 (`main.tex:729-732`) | `drinfeldCharpoly_eq_crysCharpolyA`, `theorem_cpoly` | [ReducedCharpoly.lean](Papers/arxiv_2302_08611/ReducedCharpoly.lean) |
| Tangling isomorphism & `W_k` presentation (`main.tex:750-768`) | `henselLift`, `tanglingEquiv`, `truncRingBivarEquiv`, `chiK`, `chiK_iotaK` | [TruncatedCohomology.lean](Papers/arxiv_2302_08611/TruncatedCohomology.lean) |
| Corollary 1 (`main.tex:787-790`) | `corollary_corpoly`, `recover_drinfeldCharpoly`, `recover_frob_primeField_coeff` | [TruncatedCohomology.lean](Papers/arxiv_2302_08611/TruncatedCohomology.lean) |
| Lemma 1 (`main.tex:882-888`) | `lemma_rec`, `kappa_rec`, `kappaBlock_succ`, `blockRecurrence_eq` | [Algorithms.lean](Papers/arxiv_2302_08611/Algorithms.lean) |
| Section 5.1–5.2 matrix & D&C division (`main.tex:942-1034`) | `endoMatrix_transpose_eq_banded_mul`, `dcExpand_spec`, `dcBasisCoords_eq_repr` | [Algorithms.lean](Papers/arxiv_2302_08611/Algorithms.lean) |
| Lemma 2 & BSGS Frobenius (`main.tex:1103-1156`) | `lemma_frob_mod`, `bsgs_factorization`, `charpoly_bsgsFrobMatrixWk` | [Algorithms.lean](Papers/arxiv_2302_08611/Algorithms.lean) |
| Garai–Papikian constant term (`main.tex:1206-1210`) | `drinfeldCharpoly_frob_coeff_zero`, `drinfeldCharpoly_frob_coeff_zero_primeField` | [Algorithms.lean](Papers/arxiv_2302_08611/Algorithms.lean) |
| Section 5.5 example & general witness (`main.tex:1217-1258`) | `F8Field.drinfeldCharpoly_frob`, `F8Field.main_theorems_witness`, `F4Field.main_theorems_witness` | [Examples.lean](Papers/arxiv_2302_08611/Examples.lean) |

## Upstream Libraries Reused

- **Mathlib**: finite fields, Frobenius endomorphisms, polynomial rings, `AdjoinRoot`, `RatFunc`, `Algebra.IsCentral`, `Matrix.charpoly`, `Ideal.Quotient`, `PowerBasis`, and `IsGalois`.
- **TauCeti**: `TauCeti.OreExtension` (`TauCeti.RingTheory.OreExtension.Basic`) for the skew polynomial ring $L\{\tau\}$, and `TauCeti.Algebra.exists_finiteGalois_splittingField` (`TauCeti.Algebra.Central.SplittingField`) for central simple algebra splitting in Definition 2.
- **Cslib**: `Cslib.FreeM` (`Cslib.Algorithms.Lean.Query.FreeM`) for modeling deterministic query programs and their exact bit-cost accounting in Theorems 1 and 2.

## Formalization Notes

During formalization of `arXiv:2302.08611`, we documented one minor sign discrepancy in the pseudocode of Algorithm `CharPolyFrobenius` (`main.tex:1150`):

- **Sign convention in Algorithm `CharPolyFrobenius` (`main.tex:1150`, `arXiv:2302.08611`)**: Line 1150 extracts coefficients from $\det(\bar{A} - Z I)$ rather than the monic characteristic polynomial $\det(Z I - \bar{A})$ (matching `main.tex:1143` and the Section 5.5 computation `main.tex:1250`). These two polynomials differ by $(-1)^r$, so for odd rank $r$ over a field of characteristic $\neq 2$, $\det(\bar{A} - Z I)$ is neither monic nor equal to $\chi_{\tau^n}(Z)$. `Papers.arxiv_2302_08611.charPolyFrobenius_line1150_sign_counterexample` proves this counterexample on a concrete rank-$1$ matrix over $\mathbb{F}_3$ under standard Lean axioms, and our verified algorithms `frobCharpolyPrimeProg` and `frobCharpolyGeneralProg` compute the monic characteristic polynomial `Matrix.charpoly` $= \det(Z I - \bar{A})$ (jointly instantiated on standing hypotheses by `F8Field.main_theorems_witness` and `F4Field.main_theorems_witness`).
