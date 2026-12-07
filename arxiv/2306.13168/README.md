# Formalization of `arxiv-2306.13168`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sarah Chehade, Shuzhou Wang, and Zhenhua Wang,
*Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas
in JB-Algebras* (`main.tex`, `arXiv:2306.13168v3`,
*Linear Algebra and its Applications*, 2024).

## Source & Attribution

- **Title**: *Suzuki Type Estimates for Exponentiated Sums and Generalized Lie-Trotter Formulas in JB-Algebras*
- **Author(s)**: Sarah Chehade, Shuzhou Wang, Zhenhua Wang
- **Copyright**: Copyright © 2023 Sarah Chehade, Shuzhou Wang, Zhenhua Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13168 (`arXiv:2306.13168v3`); DOI: https://doi.org/10.1016/j.laa.2023.10.004; Linear Algebra and its Applications, 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture

### Shared Foundations (`PaperLib/Algebra/Jordan/` and `PaperLib/Analysis/JordanBanach/`)
Domain-agnostic Jordan–Banach and JB-algebra infrastructure:
- `PaperLib/Algebra/Jordan/JBAlgebra.lean`: `NonUnitalJordanBanachAlgebra`,
  `JordanBanachAlgebra`, `NonUnitalJBAlgebra`, `JBAlgebra`, power-associativity,
  norm bounds, continuous operators (`mulLeftCLM`, `quadOpCLM`,
  `jordanTripleMidCLM`), normalized triple product `CommJordan.jordanTriple`,
  `ClosedJordanSubalgebra`, and scalar witnesses/separation.
- `PaperLib/Analysis/JordanBanach/Subalgebras.lean`: `JordanAlgHom`,
  `SingleGenSubalgebra`, symmetrized Banach algebra `NormSymAlg`,
  `CStarAlgebra.selfAdjointSubalgebra`, and Pauli non-associativity witnesses.
- `PaperLib/Analysis/JordanBanach/Exponential.lean`: `JordanBanach.exp`, scalar
  Suzuki Taylor/binomial tail estimates, Jordan invertibility of `exp`, local
  Lipschitz continuity, and homomorphism preservation.
- `PaperLib/Analysis/JordanBanach/ExponentialCalculus.lean`: `cauchyMul`,
  `quadCauchy`, Leibniz rules (`HasDerivAt.jordanMul`, `HasDerivAt.jordanTriple`,
  `HasDerivAt.quadOp`), and second-order exponential remainders.
- `PaperLib/Analysis/JordanBanach/LieTrotter.lean`: Escolano–Peralta–Villena
  generalized Lie–Trotter formulas (curve, `CommJordan.JordanTree`,
  `leftJordanProd`, quadratic, and triple) under standard Lean axioms, plus
  $O(1/n^2)$ bounds for `leftJordanProd` under $\|1\| \le 1$.
- `PaperLib/Analysis/JordanBanach/ShirshovCohn.lean`: JC-algebra and
  Gelfand–Naimark single-generator base cases, `ℂ` and `SpinFactor` sharpness
  counterexamples, the two-generator Shirshov–Cohn $C^*$-embedding theorem
  `JBAlgebra.shirshovCohn` (Hanche-Olsen and Størmer 1984, Theorem 7.2.5), and
  sharp quadratic-operator estimates (`JBAlgebra.norm_quadOp_le`, etc.), all
  proved unconditionally under standard Lean axioms.

### Paper Formalization (`Papers/arxiv_2306_13168/`)
All paper declarations live inside `namespace Papers.arxiv_2306_13168`:
- `Defs.lean`: `trotterProduct` ($g_n$), `symmTrotterCurve` / `symmTrotterStep` /
  `symmTrotterProduct` ($f_n$), `oddTripleCurve` / `oddTripleTrotterStep` /
  `oddTripleTrotterProduct` ($h_n$), and symmetric-to-odd reduction
  `symmToOddPair`.
- `SuzukiEstimates.lean`: Section 3 Suzuki bounds and left-nested and symmetrized JB-algebra Lie–Trotter
  corollaries.
- `CStarSuzukiEstimates.lean`: Section 3 classical factor-free $C^*$-self-adjoint
  ($B(H)_{\mathrm{sa}}$) Suzuki estimates under standard Lean axioms and
  non-associative Pauli operator witnesses.
- `JordanBanachTrotter.lean`: Section 4 generalized Lie–Trotter formulas
  (Proposition 4.1, odd-length triple formula Proposition 4.2 and JB
  specialization Corollary 4.3, and symmetrized formula Corollary 4.4) over
  both `ℝ` and `ℂ`, plus non-associative JB and complex non-JB witnesses.

## Formalization Notes

All formalizable definitions, propositions, theorems, and corollaries in
`main.tex` (`arXiv:2306.13168v3`) hold verbatim as
stated on unital JB-algebras and unital Jordan–Banach algebras (with the
standard positive-integer index assumptions $m \ge 1$ and $n \ge 1$ matching
$A_1, \dots, A_m$ and $1/n, 1/n^2$ in the source). Every theorem in this
formalization—including Theorem 3.3, whose proof uses
`JBAlgebra.norm_quadOp_le` derived from the fully proved Shirshov–Cohn theorem
`JBAlgebra.shirshovCohn` in `PaperLib.Analysis.JordanBanach.ShirshovCohn`—is
proved unconditionally using only the standard Lean foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).

*(Editorial note on informal proof prose only: `main.tex` contains minor
typographical slips inside proof bodies — line 317 writes $K$ for $F$; line 564
omits grouping parentheses around $\exp(\cdots) - (1 + \cdots)$ before $3^m$;
line 678 writes $f_k$ for $h_k$; and line 696 writes $h_1'(z)$ in the third
Leibniz summand instead of $h_1(z)$ — none of which affect any formalizable
statement.)*
