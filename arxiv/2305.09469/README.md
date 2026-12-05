# Formalization of `arXiv:2305.09469`: Logarithm of Multivector in Real 3D Clifford Algebras

## Source & Attribution

- **Title**: *Logarithm of multivector in real 3D Clifford algebras*
- **Author(s)**: A. Acus, A. Dargys
- **Copyright**: Copyright © 2023 A. Acus, A. Dargys (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.09469v1 (`arXiv:2305.09469v1`); arXiv math.RA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, algebraic and analytic formulas, theorems, worked examples (Examples 1–20), blade logarithms, fractional/rational powers, inverse hyperbolic/trigonometric relations, and the Appendix of A. Acus and A. Dargys, *"Logarithm of multivector in real 3D Clifford algebras"* (`arXiv:2305.09469v1`, `logarithm3D.tex`, 1,932 compiled lines). All declarations live inside `namespace Papers.arxiv_2305_09469` on canonical `CliffordAlgebra (TauCeti.realCliffordForm p q)` carriers (`p + q = 3`) and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no extra axioms or conjectures.

During formalization, several printed sign, boundary, and coefficient discrepancies in the source preprint were discovered; each is formally refuted on canonical carriers and paired with a sharp repaired statement documented in [Formalization Notes](#formalization-notes). Mathematica-specific plot remarks and symbolic checks referenced in the source prose (such as Figure 1 and CAS verification scripts) are formalized mathematically via `Real.arctan2`, piecewise characterization, and branch-jump limits, without executing external CAS software.

## Module Map

- [`Papers/arxiv_2305_09469.lean`](Papers/arxiv_2305_09469/): top-level module importing all 19 formalization modules below.
- [`Basis3D.lean`](Papers/arxiv_2305_09469/Basis3D.lean): canonical 8-element 3D basis `{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I}`, signature weights `sigWeight`, pseudoscalar centrality/squaring, and pairwise multiplication table (Section 2).
- [`GradesAndDet.lean`](Papers/arxiv_2305_09469/GradesAndDet.lean): 8-coordinate parameterization (`ofCoeffs`, `coordsEquiv`, `coeff0`–`coeff123`), grade projections (`scalPart`, `vecPart`, `bivPart`, `pseudoPart`, `vbvPart`), involutions, `vbvPart_sq`, and the 3D multivector determinant `det3D` / `detCoeff` / `detNorm` (Section 2).
- [`ExpAndIsos.lean`](Papers/arxiv_2305_09469/ExpAndIsos.lean): completeness of finite-dimensional real Clifford algebras, closed-form `NormedSpace.exp` lemmas (`exp_smul_of_sq_eq_neg_one`, `exp_smul_of_sq_eq_one`, `exp_of_sq_eq_zero`, `exp_idem_split`), and `ℝ`-algebra isomorphisms `cl03EquivQuatProd`, `cl30EquivCl12`, `cl30EquivMatComplex`, `cl12EquivMatComplex`, and `cl21EquivMatProd` (Sections 3–5).
- [`InvariantsAndDet.lean`](Papers/arxiv_2305_09469/InvariantsAndDet.lean): signature-specific invariants (`a±`, `k±²`, `a±^(2)`, `f±`), explicit determinant factorizations across all four 3D signatures, `detCoeff_mul`, `detNorm_mul`, and `detCoeff_exp_ne_zero` (Sections 2–5).
- [`GeneralProps.lean`](Papers/arxiv_2305_09469/GeneralProps.lean): Section 2 exponential/logarithmic laws (`exp_add_of_commute_log`, `exp_log_add_log_of_commute_ball`, involution laws), Mercator series convergence (`mercator_summable_of_norm_lt_one`, `mercator_exp_log_of_norm_lt_one`), Horner evaluation, Example 1, and double-argument arc tangent properties (`arctan2_piecewise`, branch-cut jump limits at `±π`, quadrant examples).
- [`Cl03.lean`](Papers/arxiv_2305_09469/Cl03.lean): Section 3 `Cl(0, 3)` logarithm theory — orthogonal idempotents `pPlus03`/`pMinus03`, Theorem 3.1 (`theoremCl03_generic`, `theoremCl03_full`), exact exponential range `cl03_mem_range_exp_iff`, regularized `log(0₊)` convergence `tendsto_log03Reg`, non-logarithm witness `one_add_volI_cl03_notMem_range_exp`, and free multivector `freeMVCl03`.
- [`Cl03Coords.lean`](Papers/arxiv_2305_09469/Cl03Coords.lean): Appendix coordinate exponential `expCl03Coeffs` and coordinate logarithm `log03Coord` (`theoremCl03_coord`), Section 3.4 blade/combination logarithms (`logVec03`, `logParavec03`, `logBiv03`, `logRotor03`, `logCenter03`), and worked Examples 2–6.
- [`Cl30Cl12.lean`](Papers/arxiv_2305_09469/Cl30Cl12.lean): Sections 4.1–4.3 uniform logarithm theory for `Cl(3, 0)` and `Cl(1, 2)` — exponential transport across `cl30EquivCl12` and `M₂(ℂ)`, idempotent splitting, `log30Generic`, `log30Full`, `log30Reg`, `theoremCl30_generic`, `theoremCl30_antipolar`, `theoremCl30_nilp`, `cl30_12_mem_range_exp_iff`, `tendsto_log30Reg`, `freeMVCl30`, and `e1_add_e12_not_mem_range_exp_cl30`.
- [`Cl30Blades.lean`](Papers/arxiv_2305_09469/Cl30Blades.lean): worked Examples 7–9, Section 4.4 blade/combination logarithms (`logVecCl30`, `logBivCl30`, `logRotorCl30`, `logRotorReg`, `logCenterCl30`, `logCenterReg`), and `Cl(1, 2)` transport theorems.
- [`Cl21.lean`](Papers/arxiv_2305_09469/Cl21.lean): Section 5 `Cl(2, 1)` idempotents `pPlus21`/`pMinus21`, block nilpotency `D_plus21`/`D_minus21`, repaired piecewise logarithm `log21Full`, `theorem51_exp_eq`, regularized limit `theorem51_tendsto_zero`, and square-root bridge identities.
- [`Cl21Cases.lean`](Papers/arxiv_2305_09469/Cl21Cases.lean): `M₂(ℝ) × M₂(ℝ)` exponential transport, `mat2_mem_range_exp_iff`, exact `Cl(2, 1)` exponential-range equivalence `cl21_mem_range_exp_iff`, non-existence theorems, coupled-condition counterexample `exists_D_paper21_not_mem_range_exp`, and worked Examples 10–11 (including `example11_cl21_zero_U`).
- [`PowersAndTrig.lean`](Papers/arxiv_2305_09469/PowersAndTrig.lean): Section 6 arbitrary multivector power `gaPow`, integer/rational power laws, worked Examples 12–18, and cubic roots of `e₁` in `Cl(0, 3)` and `Cl(3, 0)`.
- [`TrigRelations.lean`](Papers/arxiv_2305_09469/TrigRelations.lean): Section 7 hyperbolic and trigonometric multivector functions (`gaSinh`, `gaCosh`, `gaTanh`, `gaCoth`, `gaSin`, `gaCos`, `gaTan`, `gaCot`), Footnote 7 signature characterization `volI_sq_neg_one_iff`, all 8 inverse multivector definitions and inversion laws, and Footnote 6 witnesses (`footnote6_cl03_full`, `footnote6_cl30_full`, `footnote6_cl03_generic`).
- [`TrigExamplesSpectral.lean`](Papers/arxiv_2305_09469/TrigExamplesSpectral.lean): `M₂(ℂ)` diagonalization, spectral splitting `split19`, and `log30Generic` evaluation lemmas for Examples 19–20 in `Cl(3, 0)`.
- [`TrigExamplesHyp.lean`](Papers/arxiv_2305_09469/TrigExamplesHyp.lean): principal complex square root `cSqrt`, complex quadrant/sector bounds, and Example 19 `mvArctanh`/`mvArccoth` verification (`example19_arctanh_arccoth`).
- [`TrigExamplesHypBranches.lean`](Papers/arxiv_2305_09469/TrigExamplesHypBranches.lean): Example 19 square roots of `A ± 1` and `A² + 1`, 16-branch `mvArccosh` and 4-branch `mvArcsinh` verifications (`example19_roots_and_arccosh_arcsinh`), and the `arcsinh` `±` sign erratum refutation (`example19_arcsinh_neg_erratum`).
- [`TrigExamples.lean`](Papers/arxiv_2305_09469/TrigExamples.lean): Example 20 `mvArcsin`, `mvArccos`, `mvArctan`, `mvArccot`, 4-branch symmetries/distinctness, and `arctan A + arccot A = π / 2` (`example20_arcsin_arccos_arctan_arccot`), re-exporting Example 19.
- [`ErrataCounterexamples.lean`](Papers/arxiv_2305_09469/ErrataCounterexamples.lean): compiling counterexamples for Sections 2–4 errata (`erratum_sec2_1_logFormulas` through `erratum_sec4_4_rotorCl30`).
- [`ErrataSec5To8.lean`](Papers/arxiv_2305_09469/ErrataSec5To8.lean): compiling counterexamples for Sections 5–8 errata (`erratum_sec5_theorem3_boundaries` through `erratum_sec8_cl30_range`).

## Formalization Notes

Every item below cites compiled LaTeX locations in `logarithm3D.tex` (`arXiv:2305.09469v1`) together with compiling Lean 4 counterexamples/refutations and repaired statements in `namespace Papers.arxiv_2305_09469` under standard Lean axioms.

### Section 2: General Properties, Series, and `arctan2`

1. **Section 2.1, Eq. (2.3) (`logarithm3D.tex:293`)**:
   - *Printed claim*: Commutativity `A * B = B * A` alone implies `log(A * B) = log A + log B`.
   - *Note & repair*: Even for `A = B`, principal-branch wraparound (`‖log A‖ + ‖log B‖ ≥ π`) or non-convergence of `NormedSpace.log` invalidates additivity. `Papers.arxiv_2305_09469.erratum_sec2_1_logFormulas` refutes this for both `log03Generic A 0 0` (`A = -3/5 + (4/5) e₁`) and `NormedSpace.log` (`B = 1/2 + (9/20) e₁` inside `Metric.ball 1 1`, where `NormedSpace.log (B * B)` diverges to `0`). Sufficient conditions appear in `Papers.arxiv_2305_09469.exp_add_of_commute_log` and `Papers.arxiv_2305_09469.exp_log_add_log_of_commute_ball`.

2. **Section 2.2, Eq. (2.4) (`logarithm3D.tex:309`)**:
   - *Printed claim*: Determinant norm `|A - 1|_Det < 1` implies convergence of the Mercator logarithm series.
   - *Note & repair*: Because `Det` multiplies eigenvalues across blocks, one block can have norm `< 1` while another exceeds `1`. `Papers.arxiv_2305_09469.erratum_sec2_2_logSeries` constructs `A = 41/20 + (19/20) I` in `Cl(0, 3)` with `detNorm rfl (A - 1) = 1 / √5 < 1` for which both forms of the Mercator series diverge. Convergence under the operator norm bound `‖A - 1‖ < 1` is proved in `Papers.arxiv_2305_09469.mercator_summable_of_norm_lt_one` and `Papers.arxiv_2305_09469.mercator_exp_log_of_norm_lt_one`.

3. **Section 2.3, Eq. (2.6) (`logarithm3D.tex:442-443`)**:
   - *Printed formula*: For `x < 0`, the piecewise double-argument arc tangent prints `arctan(y/x) - π` when `y ≥ 0` and `arctan(y/x) + π` when `y < 0`, swapping the `+π` and `-π` signs relative to lines `432, 434` and Figure 1.
   - *Note & repair*: `Papers.arxiv_2305_09469.erratum_sec2_3_arctanPaper` shows `arctanPaper (-17) 10 ≠ Real.arctan2 10 (-17)` and `arctanPaper (-17) (-10) ≠ Real.arctan2 (-10) (-17)`. The corrected piecewise identity is `Papers.arxiv_2305_09469.arctan2_piecewise`.

### Section 3: `Cl(0, 3)` Zero-Divisors and Worked Examples

4. **Section 3.1/3.2 footnotes & prose (`logarithm3D.tex:505-506, 515-517`)**:
   - *Printed claim*: `Det(A) = 0` occurs only for `A = 0`, and every multivector in `Cl(0, 3)` has a logarithm.
   - *Note & repair*: `1 + I ≠ 0` in `Cl(0, 3)` is a zero-divisor with `Det(1 + I) = 0` that admits no finite logarithm (`Papers.arxiv_2305_09469.one_add_volI_cl03_notMem_range_exp` and `Papers.arxiv_2305_09469.erratum_sec3_footnotes_and_typos`). The exact exponential image is `detCoeff rfl A ≠ 0` (`Papers.arxiv_2305_09469.cl03_mem_range_exp_iff`), with `log(0₊)` regularization in `Papers.arxiv_2305_09469.tendsto_log03Reg`.

5. **Section 3.2, normalized vector `û` (`logarithm3D.tex:579`)**:
   - *Printed formula*: Denominator prints `√(u₁² + u₂² + u₂³)` with `u₂³` in place of `u₃²`.
   - *Note & repair*: `Papers.arxiv_2305_09469.erratum_sec3_footnotes_and_typos` checks that `unitVec03Paper 1 2 3` does not square to `-1`. The repaired definition `Papers.arxiv_2305_09469.unitVec03` uses `u₁² + u₂² + u₃²`.

6. **Section 3.2, Examples 4 and 5 (`logarithm3D.tex:724, 743`)**:
   - *Printed expressions*: Example 4 (`724`) prints `(1 + I)(ba + e₃ + cA) = 0` with an extraneous `+ e₃`; Example 5 (`743`) prints `a₀ + a₁₂₃ = 9` instead of `1 + 7 = 8` (lines `748–749` use `8`).
   - *Note & repair*: Both are verified in `Papers.arxiv_2305_09469.erratum_sec3_footnotes_and_typos`, with the repaired computations proved in `Papers.arxiv_2305_09469.example4_cl03` and `Papers.arxiv_2305_09469.example5_cl03`.

### Section 4: `Cl(3, 0)` and `Cl(1, 2)` Isomorphism, Generic Formula, and Blades

7. **Section 4 basis correspondence table (`logarithm3D.tex:892-896`)**:
   - *Printed map*: Maps `{1, e₁, e₂, e₃, e₁₂, e₁₃, e₂₃, I}` in `Cl(3, 0)` to `{1, -e₁, -e₁₂, -e₁₃, -e₂, -e₃, e₂₃, -I}` in `Cl(1, 2)`.
   - *Note & repair*: Fails multiplicativity on `e₁ * e₁₂ = e₂` (`Papers.arxiv_2305_09469.erratum_sec4_cl30ToCl12Paper`: `(-e₁)(-e₂) = +e₁₂ ≠ -e₁₂`). The repaired `ℝ`-algebra isomorphism `Papers.arxiv_2305_09469.cl30EquivCl12` (fixing the signs on `e₂, e₃, e₁₂, e₁₃, I` or mapping `{e₁, e₂, e₃} ↦ {e₁, e₁₂, e₁₃}`) preserves multiplication and `NormedSpace.exp` (`Papers.arxiv_2305_09469.exp_cl30EquivCl12`).

8. **Section 4.1, Eq. (4.4) (`logarithm3D.tex:933-934`)**:
   - *Printed formula*: Writes `(a₊ - a₀)(a₋ + a₁₂₃) - (a₊ + a₀)(a₋ - a₁₂₃)` as the second argument to `arctan`, which is the negative of `Im(z₊ conj(z₋))`.
   - *Note & repair*: `Papers.arxiv_2305_09469.erratum_sec4_1_log30GenericArctan` proves `NormedSpace.exp (log30Paper rfl example7A 0 0) ≠ example7A`. The corrected `log30ArctanY` = `(a₊ + a₀)(a₋ - a₁₂₃) - (a₊ - a₀)(a₋ + a₁₂₃)` makes `Papers.arxiv_2305_09469.theoremCl30_generic` hold.

9. **Section 4.2, Eq. (4.11) branch 1 and Example 9 (`logarithm3D.tex:1027, 1129-1141`)**:
   - *Printed formulas*: For `log30BisectorX = 0` and `log30BisectorY = 0` (antipolar eigenvalues), branch 1 writes `arctan(-a₋, a₊)` (`Real.arctan2 a₊ (-a₋)`), yielding `-A` (`exp(...) = -A ≠ A` on `e₁ ± e₂₃`). In Example 9, `A_I` drops `-π` (giving `arctan(6/13)` instead of `arctan(6/13) - π`), `A_{1,2_arctan}` writes `(-6 + 13 e₁₂₃)` instead of `(-13 + 6 e₁₂₃)`, and intermediate lines `1131, 1133` include stray `+ 6(ba + cA)` terms.
   - *Note & repair*: Refuted in `Papers.arxiv_2305_09469.erratum_sec4_2_log30AllI_antipolar` and `Papers.arxiv_2305_09469.erratum_sec4_2_example9`. Repaired in `Papers.arxiv_2305_09469.theoremCl30_antipolar` (using `Real.arctan2 (-aPlus30 ...) (aMinus30 ...)`) and `Papers.arxiv_2305_09469.example9_cl30`.

10. **Section 4.4, center norm and Eq. (4.16) (`logarithm3D.tex:1168, 1195-1197`)**:
    - *Printed formulas*: Line `1168` prints grade inversion (`\gradeinverse`) in the center norm formula while line `1206` uses reversion (`\reverse`) (both yield the same center norm `a₀² + a₁₂₃²`); Eq. (4.16) branch 2 includes `a₀ = 0` (where no finite logarithm exists), and branch 3 for `a₀ < 0` writes `2π(c₁ + 1)I`, yielding `-a₀` instead of `a₀`.
    - *Note & repair*: Refuted in `Papers.arxiv_2305_09469.erratum_sec4_4_rotorCl30`. Repaired using `π(2c₁ + 1)I` (`Papers.arxiv_2305_09469.exp_logRotorCl30_neg_scalar`), regularized `0₊` convergence (`Papers.arxiv_2305_09469.zero_notMem_range_exp_and_tendsto_logRotorReg`), and reversion norm `Papers.arxiv_2305_09469.centerNorm30` (`Papers.arxiv_2305_09469.exp_logCenterCl30`).

### Section 5: `Cl(2, 1)` Existence Boundaries and Examples 10–11

11. **Section 5, Theorem 5.1 (`logarithm3D.tex:1236, 1251-1255, 1263, 1267, 1269-1273, 1280-1284, 1336, 1341-1342`)**:
    - *Printed conditions*: (a) States `f_± ≥ 0` instead of `f_± > 0`; (b) omits `a_±^(2) < 0 ∧ a₀ ± a₁₂₃ = 0` from the excluded set; (c) uses a coupled condition `D_paper21` (`D₋ ∨ D₊`) across both blocks instead of decoupled blockwise `D₊` / `D₋`; (d) groups `a_±^(2) = 0 ∧ a₀ ± a₁₂₃ = 0` into the finite branch rather than the `log(0₊)` limit; (e) prints `-a_±^(2) = a₀ ± a₁₂₃` at `1263, 1267`; and (f) remarks `|a_±^(2)| ≤ (a₀ ± a₁₂₃)²` at `1336`.
    - *Note & repair*: Refuted on canonical `Cl(2, 1)` witnesses in `Papers.arxiv_2305_09469.exists_D_paper21_not_mem_range_exp` and `Papers.arxiv_2305_09469.erratum_sec5_theorem3_boundaries`. Exact existence (`Papers.arxiv_2305_09469.cl21_mem_range_exp_iff`), repaired `log21Full` (`Papers.arxiv_2305_09469.theorem51_exp_eq`), and `log(0₊)` limits (`Papers.arxiv_2305_09469.theorem51_tendsto_zero`) hold under the decoupled conditions.

12. **Section 5, Examples 10 and 11 (`logarithm3D.tex:1357, 1380, 1389, 1398`)**:
    - *Printed expressions*: Example 10 prints `f₋ = 144` instead of `(7 - 5)² = 4`. Example 11 prints `2/√35` instead of `1/(2√35)` in `A_{1,2_+}` (`1380`), prints `3√35 π` instead of `2√35 π` in `α₁` (`1389`), and notes `Û = 0` yields a valid `0₊` limit even though line `1398` leaves `Û` as a free unit bivector.
    - *Note & repair*: Discrepancies are refuted in `Papers.arxiv_2305_09469.erratum_sec5_examples10_11`; repaired verifications appear in `Papers.arxiv_2305_09469.example10_cl21`, `Papers.arxiv_2305_09469.example11_cl21`, and `Papers.arxiv_2305_09469.example11_cl21_zero_U`.

### Sections 6–8: Fractional Powers, Inverse Functions, and `Cl(3, 0)` Range

13. **Section 6, Examples 12, 18, and cubic root of `e₁` (`logarithm3D.tex:1434, 1513, 1523-1527`)**:
    - *Printed expressions*: Example 12 (`1434`) prints `e₁ - 2 e₁₂` where the logarithm and square root correspond to `e₁ - 2 e₂₃`. Example 18 (`1513`) prints a minus sign before `(1/√2) artanh(1/√2)(e₁ + e₁₃)`. Lines `1523-1527` write `log e₁ = (π/2) e₁` and `((√3 + e₁)/2)^3 = e₁` in `Cl(3, 0)`, which holds in `Cl(0, 3)` (`e₁² = -1`) but fails in `Cl(3, 0)` (`e₁² = +1`).
    - *Note & repair*: Refuted in `Papers.arxiv_2305_09469.example12_typo_ne`, `Papers.arxiv_2305_09469.example18_typo_ne`, `Papers.arxiv_2305_09469.cubicRootE1_cl30_counterexample`, and `Papers.arxiv_2305_09469.erratum_sec6_roots`. Repaired verifications appear in `Papers.arxiv_2305_09469.example12_cl30`, `Papers.arxiv_2305_09469.example18_cl21`, `Papers.arxiv_2305_09469.cubicRootE1_cl03`, and `Papers.arxiv_2305_09469.cubicRootE1_cl30_repaired`.

14. **Section 7, Example 19 (`logarithm3D.tex:1610, 1660, 1666`)**:
    - *Printed claims*: For `arctanh A₁₉` (`1610`), the `e₃` coefficient is printed as `+0.0712752 e₃`, whereas its exact value is strictly negative (`Papers.arxiv_2305_09469.example19_arctanh_arccoth`, `Papers.arxiv_2305_09469.erratum_sec7_example19`). For `arcsinh A₁₉` (`1660, 1666`), negating the solution branches is stated as yielding `A₁₉`, whereas `sinh(-X) = -A₁₉ ≠ A₁₉` and the second solution family is `(±π)I - X` (`Papers.arxiv_2305_09469.example19_arcsinh_neg_erratum`, `Papers.arxiv_2305_09469.example19_roots_and_arccosh_arcsinh`).

15. **Section 8 (Conclusion), `Cl(3, 0)` exponential range (`logarithm3D.tex:1788-1792`)**:
    - *Printed claim*: Non-existence of logarithms in `Cl(3, 0)` is attributed solely to `(a₊² + a₋² = 0) ∧ (a₀² + a₁₂₃² = 0)`.
    - *Note & repair*: While `e₁ ± e₁₂ ∉ Set.range NormedSpace.exp` satisfies both vanishings, `1 + e₁` in `Cl(3, 0)` satisfies `a₊² + a₋² = 1` and `a₀² + a₁₂₃² = 1` yet has `Det(1 + e₁) = 0` (since `k₋² = 0`) and lies outside `Set.range NormedSpace.exp` (`Papers.arxiv_2305_09469.erratum_sec8_cl30_range`, `Papers.arxiv_2305_09469.cl30_mem_range_exp_iff`).
