# Complete Classification of Two-Dimensional Associative and Diassociative Algebras over Any Basic Field

Lean 4 formalization of I. S. Rakhimov, *Complete classification of two-dimensional associative and diassociative algebras over any basic field*, `arXiv:2307.09927v1` (`2023-07-19`, `math.RA`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` and zero `megatheorem` axioms.

All declarations live strictly in `namespace Papers.arxiv_2307_09927`, built on the canonical dialgebra and associative-dialgebra classes (`DialgebraRing`, `DialgebraModule`, `DiassociativeRing`) from `PaperLib.Algebra.Dialgebra.*`.

Sections 1–2 (`Char0`, `Char2`, `Char3`, `char0Asso`, `char2Asso`, `char3Asso`) and Section 3.1 are proved verbatim as stated. In Sections 3.2–3.3 and Section 4 (`char0Dias`, `char2Dias`, `char3Dias`), the source preprint contains mathematical discrepancies in several automorphism formulas, two parameter-collapse redundancies (`D_3^5(\delta_1)` and `D_{3,3}^5(\delta_1)`), one missing characteristic-2 family (`(As_{4,2}^4(\beta_1), As_{4,2}^4(\beta_1))` when `\beta_1 \notin \{a + a^2\}`), and the omitted `(dashv = 0, vdash ≠ 0)` nilpotent dialgebra. For every such statement, this repository provides both a public standard-Lean-axioms disproof theorem and the sharp repaired theorem (together with full downstream proofs).

## Formalization Notes

Every item below cites the compiled source `main.tex` (`arXiv:2307.09927v1`) alongside the corresponding disproof and repaired theorems in `namespace Papers.arxiv_2307_09927`:

1. **System `(\ref{DAA3})` and AXIOM 5 header (`main.tex:254`, `main.tex:1394`)**: Both lines print `B(B \otimes I) - B(B \otimes I) = 0` instead of the intended fifth identity `B(B \otimes I) - B(I \otimes B) = 0` from `(\ref{DAA2})` (`main.tex:243`) and `AXIOM 5` (`main.tex:1397–1406`). Formalized faithfully with the intended identity in `Papers.arxiv_2307_09927.isDiasMSC_iff_poly` and `Papers.arxiv_2307_09927.isDiasAx5_iff`.
2. **System `(\ref{SEAut3})`, first equation (`main.tex:1080`)**: Prints `+\alpha_1 x` instead of `-\alpha_1 x`.
   - Disproof: `Papers.arxiv_2307_09927.disproof_seAut3_printed_sign` (on `ℚ`, `A = A3_0 1 0 0`, `g = 1`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_iff_poly`.
3. **Section 3.1 display matrix for `Aut(As_3^5(\alpha_4))` (`main.tex:1162`)**: The input matrix prints `0` in place of `\alpha_4` in the `(0, 3)` entry; the automorphism group `{diag(1, ±1)}` holds for `\alpha_4 ≠ 0` (`Papers.arxiv_2307_09927.mem_stabilizerMSC_As0_5_nz`).
4. **Section 3.2, `Aut(As_{11,2}^2(\beta_1))` (`main.tex:1187`)**: Printed as `z = \beta_1(x - 1)` instead of `z^2 = \beta_1(x^2 + 1)`.
   - Disproof: `Papers.arxiv_2307_09927.disproof_char2_aut_As11_2` (over `GF4`, `\beta_1 = \alpha`, `x = \alpha`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_A11_2`.
5. **Section 3.2, `Aut(As_{6,2}^3)` (`main.tex:1197`)**: Printed as `{I}` (from substituting `\alpha_1 = -1` without reducing `-1 = 1` in characteristic 2), whereas the true group is `{[[1, 0], [z, t]] | z \in F, t ≠ 0}`.
   - Disproof: `Papers.arxiv_2307_09927.disproof_char2_aut_As6_2` (over `ZMod 2`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_As2_3`.
6. **Section 3.2, `Aut(As_{4,2}^4(0))` and `Aut(As_{4,2}^4(\beta_1))` (`main.tex:1214, 1216`)**: The source omits `x^2 + x = 0` (`x = 1`) and `z^2 + z = 0` (`z ∈ {0, 1}`); over any characteristic-2 field the true stabilizer is `{[[1, 0], [0, 1]], [[1, 0], [1, 1]]}`.
   - Disproofs: `Papers.arxiv_2307_09927.disproof_char2_aut_As4_2_zero` and `Papers.arxiv_2307_09927.disproof_char2_aut_As4_2_nz` (over `GF4`; non-vacuity witness: `Papers.arxiv_2307_09927.witness_section3_char2`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_As2_4`.
7. **Section 3.3, `Aut(As_{13,3}^1)` (`main.tex:1243, 1251`)**: Line 1243 prints `1` in `(0, 0)` of the matrix; line 1251 omits `x ≠ 0` and writes `t = 2x^2` instead of `t = x^2`.
   - Disproof: `Papers.arxiv_2307_09927.disproof_char3_aut_As13_3` (over `ZMod 3`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_A13_3`.
8. **Section 3.3, `Aut(As_{3,3}^2)` and `Aut(As_{3,3}^3)` (`main.tex:1262, 1272`)**: The two groups are transposed between the two algebras.
   - Disproofs: `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_2` and `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_3` (over `ZMod 3`).
   - Sharp repairs: `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_2` and `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_3`.
9. **Section 3.3, `Aut(As_{3,3}^4)` (`main.tex:1283`)**: Printed with `z = 1 + 2t`; in fact `z ∈ F` is arbitrary.
   - Disproof: `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_4` (over `ZMod 3`).
   - Sharp repair: `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_4`.
10. **Section 3.3, `Aut(As_{3,3}^5(0))` and `Aut(As_{3,3}^5(\alpha_4))` (`main.tex:1314, 1320`)**: For `\alpha_4 = 0`, the true stabilizer is `{[[1, 0], [0, t]] | t ≠ 0}` (not `{I}`); for `\alpha_4 ≠ 0`, the true stabilizer is `{[[1, 0], [0, 1]], [[1, 0], [0, 2]]}` (not `{[[1, 0], [z, 1]]}`).
    - Disproofs: `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_5_zero` and `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_5_nz` (over `ZMod 3`; non-vacuity witness: `Papers.arxiv_2307_09927.witness_section3_char3`).
    - Sharp repairs: `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_5_zero` and `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_5_nz`.
11. **Section 4, omitted `(dashv = 0, vdash ≠ 0)` nilpotent dialgebra (`main.tex:1415, 1617, 1736, 1873`)**: Requiring only `(D, dashv)` to come from Section 2 (`A ≠ 0`) omits the unique non-trivial diassociative algebra with `dashv = 0` (`A = StructMatrix.zero F`, `B = ⟨0, 0, 0, 0, 1, 0, 0, 0⟩`).
    - Disproofs: `Papers.arxiv_2307_09927.disproof_char0Dias_missing_zero_left`, `Papers.arxiv_2307_09927.disproof_char2Dias_missing_zero_left`, `Papers.arxiv_2307_09927.disproof_char3Dias_missing_zero_left`.
    - Sharp repair: `Papers.arxiv_2307_09927.isDiasMSC_zero_left_normalForm` and class `.d0` in all three sharp classification theorems.
12. **Theorem `\ref{char0Dias}` (`main.tex:1617–1647`)**: Existence for `dashv ≠ 0` holds (`Papers.arxiv_2307_09927.char0Dias_exists_paper_of_left_ne_zero`), as do the `[WI]` identifications (`wi_dias1_equiv`–`wi_dias4_equiv`). However, literal uniqueness fails: every `D_3^5(\delta_1)` is isomorphic to `D_3^5(0)` under `Aut(As_3^4)` (`d0_5_equiv_zero`), and `D_3^8(\alpha_4) \cong D_3^8(a^2 \alpha_4)` (`d0_8_equiv_iff`) is stated without an equivalence relation.
    - Disproofs: `Papers.arxiv_2307_09927.disproof_char0Dias_D3_5_nonunique`, `Papers.arxiv_2307_09927.disproof_char0Dias_D3_8_nonunique` (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char0Dias`).
    - Sharp repairs: `Papers.arxiv_2307_09927.char0Dias_sharp_classification` and `Papers.arxiv_2307_09927.char0Dias_sharp_classification_left_ne_zero`.
13. **Theorem `\ref{char2Dias}` (`main.tex:1726, 1736–1778`)**: Line 1726 prints `Aut(As_{3,2}^6)` instead of `Aut(As_{3,2}^5)`. More importantly, both completeness (`D_{4,2}^6` on `main.tex:1711, 1763` sets `\beta_1 = 0`, omitting `(As_{4,2}^4(\beta_1), As_{4,2}^4(\beta_1))` whenever `\beta_1 ∉ {a + a^2}`) and uniqueness (`D_{6,2}^3(\beta_1) \cong D_{6,2}^3(0)` via `Aut(As_{6,2}^3)`, and `D_{11,2}^2(\beta_1) \cong D_{11,2}^2(b^2(\beta_1 + a^2))`) fail as stated.
    - Disproofs: `Papers.arxiv_2307_09927.disproof_char2Dias_missing_D4_2_nz` (over `GF4`), `Papers.arxiv_2307_09927.disproof_char2Dias_D6_2_nonunique` (over `ZMod 2`), `Papers.arxiv_2307_09927.disproof_char2Dias_D11_2_nonunique` (over `ZMod 2`) (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char2Dias`).
    - Sharp repairs: `Papers.arxiv_2307_09927.char2Dias_sharp_classification` and `Papers.arxiv_2307_09927.char2Dias_sharp_classification_left_ne_zero`.
14. **Theorem `\ref{char3Dias}` (`main.tex:1873–1915`)**: Existence for `dashv ≠ 0` holds (`Papers.arxiv_2307_09927.char3Dias_exists_paper_of_left_ne_zero`). Literal uniqueness fails because `D_{3,3}^5(\delta_1) \cong D_{3,3}^5(0)` for all `\delta_1` via the true `Aut(As_{3,3}^4)` (`d3_5_equiv_zero`), and `D_{3,3}^8(\alpha_4)` (`d3_8_equiv_iff`) omits the `\alpha_4 \in F` and `a^2 \alpha_4` orbit relation.
    - Disproof: `Papers.arxiv_2307_09927.disproof_char3Dias_D3_5_nonunique` (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char3Dias`).
    - Sharp repairs: `Papers.arxiv_2307_09927.char3Dias_sharp_classification` and `Papers.arxiv_2307_09927.char3Dias_sharp_classification_left_ne_zero`.

## Refuted Key Results

- **Theorem 7 (`\ref{char0Dias}`)** (main.tex:1617, `arXiv:2307.09927v1`): `Papers.arxiv_2307_09927.disproof_char0Dias_D3_5_nonunique`, `Papers.arxiv_2307_09927.disproof_char0Dias_D3_8_nonunique`, `Papers.arxiv_2307_09927.disproof_char0Dias_missing_zero_left` (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char0Dias`). Downstream coverage: existence (`Papers.arxiv_2307_09927.char0Dias_exists_paper_of_left_ne_zero`) and the sharp unique classifications (`Papers.arxiv_2307_09927.char0Dias_sharp_classification`, `Papers.arxiv_2307_09927.char0Dias_sharp_classification_left_ne_zero`) are formalized in full.
- **Theorem 8 (`\ref{char2Dias}`)** (main.tex:1736, `arXiv:2307.09927v1`): `Papers.arxiv_2307_09927.disproof_char2Dias_missing_D4_2_nz`, `Papers.arxiv_2307_09927.disproof_char2Dias_D6_2_nonunique`, `Papers.arxiv_2307_09927.disproof_char2Dias_D11_2_nonunique`, `Papers.arxiv_2307_09927.disproof_char2Dias_missing_zero_left` (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char2Dias`). Downstream coverage: the sharp complete classifications (`Papers.arxiv_2307_09927.char2Dias_sharp_classification`, `Papers.arxiv_2307_09927.char2Dias_sharp_classification_left_ne_zero`) are formalized in full.
- **Theorem 9 (`\ref{char3Dias}`)** (main.tex:1873, `arXiv:2307.09927v1`): `Papers.arxiv_2307_09927.disproof_char3Dias_D3_5_nonunique`, `Papers.arxiv_2307_09927.disproof_char3Dias_missing_zero_left` (non-vacuity witness: `Papers.arxiv_2307_09927.witness_char3Dias`). Downstream coverage: existence (`Papers.arxiv_2307_09927.char3Dias_exists_paper_of_left_ne_zero`) and the sharp unique classifications (`Papers.arxiv_2307_09927.char3Dias_sharp_classification`, `Papers.arxiv_2307_09927.char3Dias_sharp_classification_left_ne_zero`) are formalized in full.
- **Section 3.2 Automorphism Formulas** (main.tex:1187, `arXiv:2307.09927v1`): `Papers.arxiv_2307_09927.disproof_char2_aut_As11_2` (`main.tex:1187`), `Papers.arxiv_2307_09927.disproof_char2_aut_As6_2` (`main.tex:1197`), `Papers.arxiv_2307_09927.disproof_char2_aut_As4_2_zero` (`main.tex:1214`), `Papers.arxiv_2307_09927.disproof_char2_aut_As4_2_nz` (`main.tex:1216`) (non-vacuity witness: `Papers.arxiv_2307_09927.witness_section3_char2`). Downstream coverage: all Section 4 characteristic-2 classifications use the sharp repaired stabilizers `Papers.arxiv_2307_09927.mem_stabilizerMSC_A11_2`, `Papers.arxiv_2307_09927.mem_stabilizerMSC_As2_3`, and `Papers.arxiv_2307_09927.mem_stabilizerMSC_As2_4`.
- **Section 3.3 Automorphism Formulas** (main.tex:1251, `arXiv:2307.09927v1`): `Papers.arxiv_2307_09927.disproof_char3_aut_As13_3` (`main.tex:1251`), `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_2` (`main.tex:1262`), `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_3` (`main.tex:1272`), `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_4` (`main.tex:1283`), `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_5_zero` (`main.tex:1314`), `Papers.arxiv_2307_09927.disproof_char3_aut_As3_3_5_nz` (`main.tex:1320`) (non-vacuity witness: `Papers.arxiv_2307_09927.witness_section3_char3`). Downstream coverage: all Section 4 characteristic-3 classifications use the sharp repaired stabilizers `Papers.arxiv_2307_09927.mem_stabilizerMSC_A13_3`, `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_2`, `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_3`, `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_4`, `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_5_zero`, and `Papers.arxiv_2307_09927.mem_stabilizerMSC_As3_5_nz`.

## Module Structure

| Module | Scope (`main.tex`) |
| :--- | :--- |
| `Papers.arxiv_2307_09927` | Umbrella re-exporting all 17 paper modules |
| `Defs` | `changeBasis_eq_iff`, `stabilizerMSC`, `algAutMulEquiv`, `Dialg2`, `IsAssocMSC`, `IsDiasMSC` on `TwoDimAlgebra.StructMatrix` (`79–258, 565–586, 1078–1089, 1339–1408`) |
| `TraceInvariants` | Lower-triangular `GL (Fin 2) F` normalizations on `leftTrace₁/₂`/`rightTrace₁/₂`/`traceDet`, cubic determinant `detV2`, quadratic form `qForm` |
| `Algebras2DChar0Reps` | Families `A_1`–`A_{13}` (`Theorem \ref{Char0}`) and associative filters |
| `Algebras2DChar0Unique` | Stratum disjointness and orbit criteria for `A_1`–`A_9`, `A_{13}` |
| `Algebras2DChar0` | Existence, `A_{10}`–`A_{12}` orbits, and full `char0_classification` (`Theorem \ref{Char0}`, `262–350`) |
| `Algebras2DChar2Reps` | Families `A_{1,2}`–`A_{12,2}` (`Theorem \ref{Char2}`) and associative filters |
| `Algebras2DChar2Unique` | Stratum disjointness and orbit criteria for `A_{8,2}`–`A_{12,2}` |
| `Algebras2DChar2` | Existence, `A_{1,2}`–`A_{7,2}` orbits, and full `char2_classification` (`Theorem \ref{Char2}`, `351–467`) |
| `Algebras2DChar3Reps` | Families `A_{1,3}`–`A_{13,3}` (`Theorem \ref{Char3}`) and associative filters |
| `Algebras2DChar3Unique` | Stratum disjointness and orbit criteria for `A_{6,3}`–`A_{8,3}`, `A_{12,3}`, `A_{13,3}` |
| `Algebras2DChar3` | Existence, `A_{1,3}`–`A_{5,3}`, `A_{9,3}`–`A_{11,3}` orbits, and full `char3_classification` (`Theorem \ref{Char3}`, `471–556`) |
| `AssocClassification` | Section 2 associative classifications `char0Asso`, `char2Asso`, `char3Asso` (`560–1018`) |
| `Automorphisms` | Section 3 automorphism stabilizers, `GF4` field, sharp repairs, and disproofs (`1072–1330`) |
| `DialgDefs` | Dialgebra basis-change equivalences, polynomial Axiom 1–5 systems, `A = 0` classification, and `disproof_daa3_printed_ax5` (`185–258, 1331–1417`) |
| `DialgChar0` | Section 4.1 diassociative classification (`\ref{char0Dias}`), `[WI]` equivalences, disproofs (`1419–1660`) |
| `DialgChar2` | Section 4.2 diassociative classification (`\ref{char2Dias}`), sharp repair, disproofs (`1661–1778`) |
| `DialgChar3` | Section 4.3 diassociative classification (`\ref{char3Dias}`), sharp repair, disproofs (`1781–1915`) |

## Source & Attribution

- **Title**: *Complete classification of two-dimensional associative and diassociative algebras over any basic field*
- **Author(s)**: I. S. Rakhimov
- **Copyright**: Copyright © 2023 I. S. Rakhimov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09927 (`arXiv:2307.09927v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
