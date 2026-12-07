# Formalization of `arXiv:2306.00285v1`: *Linear codes with arbitrary dimensional hull and pure LCD code*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of **Maouche Youcef**, *"Linear codes with arbitrary dimensional hull and pure LCD code"* (`arXiv:2306.00285v1`, submitted 2023-05-31), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):**
  - `Submodule.EvenCharNoPureLCDConjecture` / `Submodule.EvenCharNoPureLCDConjectureFor` (`PaperLib.InformationTheory.Coding.Hull`, re-exported as `Papers.arxiv_2306_00285.EvenCharNoPureLCDConjecture` / `EvenCharNoPureLCDConjectureFor`) formalizes Conjecture 4.1 of `arXiv:2306.00285v1` (excluding $d = 1$ and $k = n$ padded/ambient codes as documented below), with the $k = 1$, $d \ge 2$ case proved unconditionally in `evenCharNoPureLCDConjectureFor_one`.

## Scope Summary

- **Source version**: Formalized strictly from the compiled body of `main.tex` (`arXiv:2306.00285v1`, stopping at `\end{document}` on line 495).
- **Gilbert–Varshamov bounds (Theorems 3.5–3.6)**: Formalized unconditionally from the Pless–Pierce (1973) theorem (`PaperLib.InformationTheory.Coding.HyperbolicSubspaceCounting` and `PaperLib.InformationTheory.Coding.PlessPierceBound`) over arbitrary finite fields using Mathlib's `Real.qaryEntropy`, together with the self-dual-to-$h$-hull transfer in `Papers.arxiv_2306_00285.GilbertVarshamov` (`theorem35_*`, `theorem36_*`, and `exists_isLCD_varshamov_gilbert`).
- **Examples 3.9 & 4.3**: Verified directly inside Lean (`example39_hullDim_unitDiagScale`, `det_example43_gram_ne_zero`, and `isPureLCD_example43Code`) without external computer algebra.

## Module Structure & Source Mapping

| Paper Section / Topic | Source Reference (`arXiv:2306.00285v1`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Reusable Hull, Pure LCD, and CSS EAQECC Infrastructure | Sections 2–4 | `PaperLib.InformationTheory.Coding.Hull` | `Submodule.euclideanHull`, `Submodule.hullDim`, `Submodule.unitDiagScale`, `Submodule.IsPureLCD`, `Submodule.EvenCharNoPureLCDConjecture`, `TauCeti.cssEAQECC`, `TauCeti.IsEAQECCMDS` |
| Hyperbolic Bilinear Subspace Counting | Section 3 (Theorem 3.5 prerequisite) | `PaperLib.InformationTheory.Coding.HyperbolicSubspaceCounting` | `InformationTheory.HasHyperbolicDiscr`, `InformationTheory.natCard_selfDual_of_hasHyperbolicDiscr`, `InformationTheory.natCard_lagrangians_of_isAlt`, `InformationTheory.exists_good_code_of_natCard` |
| Pless–Pierce Self-Dual Gilbert–Varshamov Bounds | Section 3 (Theorem 3.5 prerequisite) | `PaperLib.InformationTheory.Coding.PlessPierceBound` | `InformationTheory.hammingBallVolume_le_exp_mul_qaryEntropy`, `InformationTheory.exists_isSelfDual_le_hammingMinDist`, `InformationTheory.exists_selfDual_code_seq_gilbertVarshamov` |
| Principal Submatrix Deletion & Diagonal Perturbations | Section 2 (Lemmas 2.6–2.7), Theorems 2.5, 4.4, 4.7 | `Papers.arxiv_2306_00285.MatrixMinors` | `Papers.arxiv_2306_00285.principalDelete`, `det_add_diagonal_eq_sum_powerset`, `det_add_diagonal_of_det_principalDelete_eq_zero`, `det_add_diagonal_of_det_principalDelete_subset_eq_zero`, `exists_add_diagonal_det_ne_zero`, `exists_add_diagonal_det_eq_zero_of_two_le_card`, `rank_add_diagonal_single_le` |
| Section 2 — Monomial Equivalence & Orthogonal Hull Bases | Section 2 (lines 111–147; Theorem 2.1, Corollary 2.2) | `Papers.arxiv_2306_00285.Preliminaries` | `IsMonomialMatrix`, `isMonomialEquivalent_iff_exists_isMonomialMatrix_mul`, `exists_orthogonal_basis_euclideanHull_of_odd_card`, `directSum_isInternal_span_singleton_of_basis`, `exists_isGeneratorMatrix_mul_transpose_eq_diagonal_of_odd_card` |
| Section 2 — Massey Criterion, Gram Rank, & LCD Equivalence | Section 2 (lines 150–212; Theorems 2.3, 2.5; Proposition 2.4) | `Papers.arxiv_2306_00285.GramRankAndLCD` | `massey_isLCD_tfae`, `rank_mul_transpose_eq_of_isGeneratorMatrix`, `proposition24_gram_rank_formulas`, `exists_unitDiagScale_isLCD`, `exists_isMonomialEquivalent_isLCD` |
| Section 3 — Arbitrary Hull Dimension & EAQECCs | Section 3 (Lemmas 3.1–3.2; Theorems 3.3; Corollary 3.4; Proposition 3.7; Corollary 3.8; Example 3.9) | `Papers.arxiv_2306_00285.ArbitraryHull` | `hullDim_unitDiagScale_bounds_of_eq_one_of_ne`, `exists_unitDiagScale_hullDim_eq_sub_one`, `exists_unitDiagScale_hullDim_eq`, `exists_unitDiagScale_hullDim_eq_of_isSelfDual`, `cssEAQECC_parameters`, `exists_eaqecc_of_one_le_le_hullDim`, `example39_hullDim_unitDiagScale` |
| Section 3 — Gilbert–Varshamov Bounds for Self-Dual & $h$-Hull Codes | Section 3 (Theorems 3.5–3.6) | `Papers.arxiv_2306_00285.GilbertVarshamov` | `theorem35_asymptotic_selfDual_gilbertVarshamov`, `theorem35_asymptotic_selfDual_gilbertVarshamov_odd_card`, `theorem36_asymptotic_hullDim_eq_gilbertVarshamov`, `theorem36_long_pos_hullDim_gilbertVarshamov`, `exists_isLCD_varshamov_gilbert` |
| Section 4 — Pure LCD Codes, Example 4.3, Theorem 4.4, & Lemma 4.6 | Section 4 (lines 299–355; Definition 4.1; Remark 4.2; Example 4.3; Theorem 4.4; Lemma 4.6) | `Papers.arxiv_2306_00285.PureLCD` | `isPureLCD_iff_isLCD_of_card_le_three`, `isPureLCD_example43Code`, `theorem44_not_isPureLCD_and_exists_hullDim_eq_one`, `theorem44_of_isSquare`, `lemma46_not_isPureLCD_of_det_add_diagonal_eq_zero` |
| Section 4 — Even-Char Pure LCD Criteria, Conjecture 4.1, & Infinite Family | Section 4 (lines 359–420; Theorem 4.7; Remark 4.8; Conjecture 4.1; Theorem 4.9) | `Papers.arxiv_2306_00285.PureLCDCriteria` | `theorem47_unguarded_counterexample`, `theorem47_not_isPureLCD_and_exists_hullDim_eq_one`, `conjecture41_and_remark48_unguarded_counterexample`, `EvenCharNoPureLCDConjecture`, `evenCharNoPureLCDConjectureFor_one`, `theorem49_infinite_family_isPureLCD` |

## Formalization Notes

- **Theorem 4.7, second condition (`main.tex:362`, `arXiv:2306.00285v1`)**: The compiled statement asks for a subset $J \subseteq \{1, \dots, n\}$ with $\det(M_J) \neq 0$ and $\det(M_I) = 0$ for all subsets $I \subseteq J$ with $1 \le |I| < |J|$. When $|J| = 1$, the subcondition $1 \le |I| < 1$ holds vacuously, and over $\mathbb{F}_4$ (`GaloisField 2 2`) the $[2, 1]$ padded code $G = [1 \mid 0]$ with $J = \{0\}$ satisfies $M = I_1$, $\det(M_{\{0\}}) = 1 \neq 0$, and is pure LCD (`Papers.arxiv_2306_00285.theorem47_unguarded_counterexample`). The proof in `main.tex:374–382` chooses distinct elements $j_1, j_2 \in J$, so the repaired statement (`theorem47_not_isPureLCD_and_exists_hullDim_eq_one`) adds the missing hypothesis $2 \le |J|$ (with `J : Finset κ` matching the indices of $M = G G^T$).
- **Remark 4.8 & Conjecture 4.1 (`main.tex:388–395`, `arXiv:2306.00285v1`)**: The compiled statements omit the non-degeneracy conditions $d \ge 2$ (no zero columns) and $1 \le k < n$ (proper nonzero subspace). Over $\mathbb{F}_4$, both $G_1 = [1 \mid 0]$ ($[2, 1, 1]$) and $G_2 = I_2$ ($[2, 2, 1]$) satisfy $G G^T = I_k$ and are pure LCD (`Papers.arxiv_2306_00285.conjecture41_and_remark48_unguarded_counterexample`). Accordingly, `EvenCharNoPureLCDConjecture` and `EvenCharNoPureLCDConjectureFor` require $1 \le k < n$ and $d \ge 2$.
- **Minor notation and well-posedness clarifications**:
  - Theorem 2.1 (`main.tex:131`): `Hull(\Co)=h` means $\dim(\mathrm{Hull}(\mathcal{C})) = h$.
  - Proposition 2.4 (`main.tex:157`): `rank(GG)` is a typographical omission for $\mathrm{rank}(G G^T)$.
  - Lemma 2.6 (`main.tex:190`): the right-hand side prints $\det(M_I)$ for $\det(M_J)$.
  - Lemma 3.2 (`main.tex:236`), Theorem 3.6 (`main.tex:267–271`), and Corollary 3.8 (`main.tex:283`): genuine decrement requires $h \ge 1$ (`exists_unitDiagScale_hullDim_eq_sub_one`; at $h = 0$ truncated natural-number subtraction gives $0 - 1 = 0$ in `exists_unitDiagScale_hullDim_eq_sub_one_nat`), Theorem 3.6 inherits $q > 3$ from Corollary 3.4 (while Theorem 3.5 in `PlessPierceBound` holds for every finite field, odd or even characteristic), and Corollary 3.8 also holds at $l = 0$ (`exists_eaqecc_of_le_hullDim`).
  - Theorem 3.3 (`main.tex:250`): prints $\dim(\mathrm{Hull}(\mathcal{C}_j)) = h$ instead of $= j$.
  - Theorem 4.4 (`main.tex:328`) and Lemma 4.6 (`main.tex:349`): Theorem 4.4 implicitly requires $\det(M_{\{i\}}) \neq 0$ (guarding division in $-\det(M)/\det(M_{\{i\}}) + 1$), and in Lemma 4.6 the perturbation vector $\mathbf{u}$ has length $k$ ($\mathbf{u} \in \mathbb{F}_q^k$), matching the $k \times k$ matrix $M = G G^T$.

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_2306_00285
lake exe runLinter --no-build \
  'Papers.arxiv_2306_00285.MatrixMinors' \
  'Papers.arxiv_2306_00285.Preliminaries' \
  'Papers.arxiv_2306_00285.GramRankAndLCD' \
  'Papers.arxiv_2306_00285.ArbitraryHull' \
  'Papers.arxiv_2306_00285.GilbertVarshamov' \
  'Papers.arxiv_2306_00285.PureLCD' \
  'Papers.arxiv_2306_00285.PureLCDCriteria'
lake exe module-system \
  'Papers.arxiv_2306_00285.MatrixMinors' \
  'Papers.arxiv_2306_00285.Preliminaries' \
  'Papers.arxiv_2306_00285.GramRankAndLCD' \
  'Papers.arxiv_2306_00285.ArbitraryHull' \
  'Papers.arxiv_2306_00285.GilbertVarshamov' \
  'Papers.arxiv_2306_00285.PureLCD' \
  'Papers.arxiv_2306_00285.PureLCDCriteria'
```

## Source & Attribution

- **Title**: Linear codes with arbitrary dimensional hull and pure LCD code
- **Author / Creator**: Maouche Youcef
- **Source Preprint**: [`arXiv:2306.00285v1`](https://arxiv.org/abs/2306.00285) (`arXiv:2306.00285v1`, submitted 2023-05-31)
- **Copyright Notice**: Copyright © 2023 Maouche Youcef. Retained under the Creative Commons Attribution 4.0 International license.
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source work and this formalization are provided "as-is" without representations or warranties of any kind (see Section 5 of the CC BY 4.0 legalcode).
- **Modification / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2306_00285/*.lean`, `PaperLib/InformationTheory/Coding/{Hull,HyperbolicSubspaceCounting,PlessPierceBound}.lean`, and `README.md`) is an AI-generated work adapted from the mathematical content of `arXiv:2306.00285v1`.
- **Non-Endorsement Notice**: Adaptation into Lean 4 does not imply endorsement by Maouche Youcef or any affiliated institution or attribution party.
