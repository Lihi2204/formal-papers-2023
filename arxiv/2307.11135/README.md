# Formalization of `arXiv:2307.11135v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of M. H. M. Rashid and Feras Bani-Ahmad, *"An estimate for
the numerical radius of the Hilbert space operators and a numerical radius inequality"*
(`arXiv:2307.11135v1`, `MOHD-1.tex`).

## Formalization Notes

The notes below record mathematical discrepancies found in the compiled LaTeX source
`MOHD-1.tex` (`arXiv:2307.11135v1`, M. H. M. Rashid and Feras
Bani-Ahmad, *"An estimate for the numerical radius of the Hilbert space operators and a numerical
radius inequality"*) together with the amended Lean statements and compiling genuine-carrier
counterexamples on `EuclideanSpace ℂ (Fin 2)` in
[ErrataCounterexamples.lean](Papers/arxiv_2307_11135/ErrataCounterexamples.lean) (and [Defs.lean](Papers/arxiv_2307_11135/Defs.lean)).

### Summary Table

| Source Location (`MOHD-1.tex`) | Printed Formula Issue | Amended Lean Statement(s) | Compiling Counterexample |
|:--- |:--- |:--- |:--- |
| Lemma 2.1 (`MOHD-1.tex:231`) | Missing modulus bars on left-hand inner products and missing homogeneity factor `‖η‖ ^ 2` on `‖⟪ξ, ζ⟫‖` | `lemma_in_prod` | `counterexample_lemma_in_prod` |
| Theorem 2.2 (`MOHD-1.tex:240`) | Middle term printed as `w(C D^* A^* B)` instead of `w(D C^* A^* B)` | `thmA1` | `counterexample_thmA1_transposed_order` |
| Theorem 2.12, Corollary 2.13 (`MOHD-1.tex:378-388, 417-427`) | Hypothesis `ψ(0) = 0` required for `lemma_Mohd2` omitted; polar corollary lacks invertibility for negative modulus powers | `thm_Prof1`, `cor_Prof1_polar`, `cor_Prof1_polarFactor` | `counterexample_thm_Prof1_nonzero_at_zero`, `counterexample_cor_Prof1_nonzero_at_zero` |
| Theorem 2.16 (`MOHD-1.tex:457-465, 482-483`) | Outer-sandwich assumption `0 < m' ≤ |BA|^2 ≤ |(DC)*|^2 ≤ M'`, mixed symbols `f`/`h`/`ψ`, and omitted `ψ(0) = 0` | `thm_Boshra22`, `furuichiGamma_mul_sqrt_le_arithMean` | `counterexample_thm_Boshra22_outer_sandwich`, `counterexample_thm_Boshra22_nonzero_at_zero`, `exists_furuichiGamma_mul_sqrt_gt_arithMean_of_lt` |
| Corollary 2.17 (`MOHD-1.tex:453-456, 468-474`) | `A ∇_ν B` defined as `ν A + (1 - ν) B` opposite to `A ♯_ν B`, and ratios `h = M/m` and `h' = M'/m'` swapped between lower and upper bounds | `cor_Boshra33` | `counterexample_cor_Boshra33_swapped_arithMean`, `counterexample_cor_Boshra33_swapped_ratios` |
| Corollary 2.21 (`MOHD-1.tex:578-585`) | Left-hand side prints unbound operator `|S|^β` instead of `|T|^β` | `cor_maka3` | `counterexample_cor_maka3_unbound_S` |
| Theorem 2.22, Corollary 2.23 (`MOHD-1.tex:607-612, 635-640`) | Infimum over `‖x‖ = 1` omits the vector argument inside the operator norm | `thm_supqad`, `cor_supqad_rpow`, `cor_supqad_two` | `counterexample_thm_supqad_opNorm`, `counterexample_cor_supqad_rpow_opNorm` |
| Theorem 3.8 (`MOHD-1.tex:736-744`) | Displayed prefactor `1 / (2m)` in place of `1 / m`, and closed `0 ≤ α ≤ 1` despite `α⁻¹`, `(1 - α)⁻¹` exponents | `thm_3_8` | `counterexample_thm_3_8_half_prefactor` |
| Theorem 3.9 (`MOHD-1.tex:766-776`) | Leading sum omits `n` factor (`1/m` instead of `n/m`) and `ψ(ξ)` omits the square on `|(D_i C_i^{m-j})^*|` | `thm_N1` | `counterexample_thm_N1_missing_n_and_sq` |

### Detailed Notes

#### 1. Homogeneous Two-Vector Inner-Product Lemma (`MOHD-1.tex:228-233`)
Lemma 2.1 prints `⟨η, ξ⟩^2 + ⟨η, ζ⟩^2 ≤ ‖η‖^2 max{‖ξ‖^2, ‖ζ‖^2} + |⟨ξ, ζ⟩|`,
omitting the modulus bars on the left-hand side and the `‖η‖^2` factor before `|⟨ξ, ζ⟩|`.
In `EuclideanSpace ℂ (Fin 2)`, choosing `ξ = ζ = e₀` and `η = 2 e₀` gives LHS `4 + 4 = 8 > 5 = 4 + 1`
(`counterexample_lemma_in_prod`). The proof of Theorem 2.2 (`MOHD-1.tex:251`) applies the
unit-vector case `‖η‖ = 1`; `lemma_in_prod` states and proves the full homogeneous form with
`‖η‖ ^ 2 * ‖⟪ξ, ζ⟫_ℂ‖`.

#### 2. Middle Numerical-Radius Term in Theorem 2.2 (`MOHD-1.tex:235-242`)
The displayed inequality in Theorem 2.2 writes `w(C D^* A^* B)`, whereas expanding
`|⟨A^* B ζ, C D^* ζ⟩|` in the proof gives `|⟨ζ, D C^* A^* B ζ⟩| ≤ w(D C^* A^* B)` (which is also
what Corollary 2.4 at `MOHD-1.tex:284` uses). Taking `A = |e₀⟩⟨e₁|`, `C = |e₁⟩⟨e₀|`,
and `B = D = 1` on `EuclideanSpace ℂ (Fin 2)` gives `C D^* A^* B = |e₁⟩⟨e₀|^2 = 0` and printed
upper bound `1 + 0 + 2 = 3 < 4` against `‖B^* A + D C^*‖^2 = ‖2 |e₀⟩⟨e₁|‖^2 = 4`
(`counterexample_thmA1_transposed_order`). `thmA1` formalizes the bound with
`w(D ∘L C† ∘L A† ∘L B)`.

#### 3. Vanishing at Zero in Separated Convex Bounds (`MOHD-1.tex:378-427`)
Theorem 2.12 and Corollary 2.13 apply Lemma 2.11 (`ψ(α t) ≤ α ψ(t)` for
`α ∈ [0, 1]`), which requires `ψ(0) = 0`, yet `ψ(0) = 0` is omitted from both statements.
Taking `ψ(t) = t + 100`, `A = B = C = 1`, `D = 2 • 1`, `δ = 1`, `Δ = 4` (and similarly
`T = 2 • 1`, `α = 2`, `β = 1`, `δ = 4`, `Δ = 16` for Corollary 2.13) yields printed upper bounds
`(2 / 5) * 205 = 82 < 102 = ψ(2)` and `(8 / 20) * 220 = 88 < 108 = ψ(8)`
(`counterexample_thm_Prof1_nonzero_at_zero`, `counterexample_cor_Prof1_nonzero_at_zero`).
In addition, `cor_Prof1_polar` assumes `IsUnit T` so that `T.modulus ^ (α - 1)` and
`T.modulus ^ (β - 1)` are well-defined when `α < 1` or `β < 1`, while `cor_Prof1_polarFactor`
establishes the polar-factor version `U |T|^β U |T|^α` without `IsUnit T` (and both generalize away
the redundant `1 ≤ α + β` assumption).

#### 4. Outer-Sandwich vs. Separated-Spectrum Condition in Theorem 2.16 (`MOHD-1.tex:457-465, 482-485`)
Theorem 2.16 mixes function names (`f`, `h`, `ψ`), omits `ψ(0) = 0`, and writes an
outer interval containment `0 < m' ≤ |BA|^2 ≤ |(DC)^*|^2 ≤ M'` instead of the separated-spectrum
hypotheses of Furuichi's result (`0 < |BA|^2 ≤ m' < M' ≤ |(DC)^*|^2` or swapped). For any
`0 < m' < M'`, the scalar inequality `γ √(σ τ) ≤ (σ + τ)/2` fails at the midpoint
`σ = τ = (m' + M') / 2` because `γ > 1` (`exists_furuichiGamma_mul_sqrt_gt_arithMean_of_lt`), and
for `ψ = id`, `A = B = C = D = 1`, `m' = 1`, `M' = 2` on `EuclideanSpace ℂ (Fin 2)` the printed
bound reads `(31 / 64) * 2 = 31 / 32 < 1` (`counterexample_thm_Boshra22_outer_sandwich`). When
`ψ(0) ≠ 0`, even the separated-spectrum version fails (`counterexample_thm_Boshra22_nonzero_at_zero`).
`thm_Boshra22` formalizes the separated-spectrum version with `ψ(0) = 0`.

#### 5. Convention and Swapped Condition-Number Ratios in Corollary 2.17 (`MOHD-1.tex:453-456, 468-474`)
Two discrepancies affect Corollary 2.17:
1. Line 455 defines `A ∇_ν B = ν A + (1 - ν) B`, whereas `A ♯_ν B = A^{1/2} (A^{-1/2} B A^{-1/2})^ν A^{1/2}`
   places weight `ν` on `B`; taking `T = 1`, `S = 4 • 1`, `ν = 3/4`, `r₁ = -1/2` violates the
   printed lower bound (`counterexample_cor_Boshra33_swapped_arithMean`).
2. Line 472–473 swaps `h = M / m` into the lower bound (which requires the inner separation ratio
   `h' = M' / m'`) and `h' = M' / m'` into the upper bound (which requires `h = M / m`). At
   `ν = 1 / 2`, both swapped displays fail on scalar multiples of the identity
   (`counterexample_cor_Boshra33_swapped_ratios`).
`cor_Boshra33` formalizes the corrected Furuichi bounds using `CStarAlgebra.weightedArithMean ν T S =
(1 - ν) • T + ν • S` with `M' / m'` in the lower bound and `M / m` in the upper bound.

#### 6. Unbound Operator Symbol in Corollary 2.21 (`MOHD-1.tex:578-585`)
Corollary 2.21 prints `|T|^α T^2 |S|^β` on the left-hand side with an unbound operator
`S` absent from the right-hand side and replaced by `A = |T|^β` in the proof (`MOHD-1.tex:587`).
Setting `T = 1`, `S = 2 • 1`, `α = β = 1`, `ν = 1 / 2`, `ψ = id` gives RHS `1` vs. LHS `4`
(`counterexample_cor_maka3_unbound_S`). `cor_maka3` uses `T.modulus ^ β`.

#### 7. Missing Vector Argument in Superquadratic Bounds (`MOHD-1.tex:607-612, 635-640`)
In Theorem 2.22 and Corollary 2.23, the infimum writes `‖ψ(||A| - ‖A‖|)^{1/2}‖^2` and
`‖||A| - ‖A‖|^{r/2}‖^2` without evaluating the operator at the unit vector `ξ` (unlike the proof at
`MOHD-1.tex:626`). For the rank-one projection `P = |e₀⟩⟨e₀|` on `EuclideanSpace ℂ (Fin 2)` and
`ψ(t) = t^2` (`r = 2`), the operator norm term is `‖1 - P‖^2 = 1`, yielding `‖P‖^2 - 1 = 0 < 1 = w(P)^2`
(`counterexample_thm_supqad_opNorm`, `counterexample_cor_supqad_rpow_opNorm`). `thm_supqad`,
`cor_supqad_rpow`, and `cor_supqad_two` evaluate the dispersion operator on the unit vector `ξ`.

#### 8. Missing Factor `1/2` Error in Theorem 3.8 (`MOHD-1.tex:736-744`)
The display at `MOHD-1.tex:739-741` prints `1 / (2m)` in front of the sum, whereas every step of
its proof (`MOHD-1.tex:749-760`) yields `1 / m` (for `n = m = 1`, `A = C = D = 1`, `α = 1/2`,
`r = 1`, the `1 / (2m)` formula evaluates to `1/2 < 1 = w(1)`,
`counterexample_thm_3_8_half_prefactor`). The statement also writes `0 ≤ α ≤ 1` although `α` and
`1 - α` appear in denominators; `thm_3_8` formalizes the `1 / m` inequality for `α ∈ Set.Ioo 0 1`.

#### 9. Missing Factor `n` and Missing Square in Theorem 3.9 (`MOHD-1.tex:766-776`)
The displayed inequality in Theorem 3.9 omits the factor `n` on the leading `1 / m` average (giving
`2 < 4` for `n = 2`, `m = 1`, `p = q = 2`, all operators `1`), and the remainder `ψ(ξ)` omits the
exponent `2` on `|(D_i C_i^{m-j})^*|` (making `inf ψ(ξ) = 4` even when `n = 1`, `A_0 = D_0 = 2 • 1`,
`C_0 = 1`, `p = q = 2`, giving `16 - 2 = 14 < 16`, refuted in both parts of
`counterexample_thm_N1_missing_n_and_sq`). `thm_N1` formalizes the proof-verified `n / m` bound with
the square-modulus gap `youngPowerGapInf`.

#### 10. Minor Notation & Index Generalizations (Repaired Silently in Statements)
* In Corollary 2.19 (`MOHD-1.tex:550-558`), negative powers `|T|^{α - 1}`, `|T|^{β - 1}` require
  invertibility (`IsUnit T`) unless expressed in polar form `U |T|^β U |T|^α`, and the proof sets
  `C = |T|^β`, `A = |T|^α` (implicitly `0 ≤ α, β`); both `cor_maka1` (`IsUnit T`) and
  `cor_maka1_polar` (arbitrary `T`) keep `0 ≤ α, β` and generalize away the redundant `1 ≤ α + β`
  hypothesis (while Corollary 2.20 explicitly assumes `0 ≤ α, β` alongside `2 ≤ α + β`).
* Theorem 3.8 (`MOHD-1.tex:736-744`) assumes `α ∈ Set.Ioo 0 1` in `thm_3_8` where the printed text
  writes `0 ≤ α ≤ 1`.
* In Remark 2.14(iii) (`MOHD-1.tex:442`), `MI` is a typographical artifact for the identity `I`,
  and in Example 2.15 (`MOHD-1.tex:450`), `7.94` truncates `257 √3 / 56 ≈ 7.948876`.
* In Corollaries 3.14–3.16 (`MOHD-1.tex:890-926`), the text writes `ψ and g` for
  `ψ and φ` and omits the range of `λ` in Corollary 3.16; `cor_okasha1` and `cor_okasha3`
  generalize `λ ∈ (0, 1)` to `rlam ∈ Set.Icc 0 1`. In Theorem 3.17 (`MOHD-1.tex:956`), `n^{2r-1}`
  is a typo for `n^{2k-1}`.

#### 11. Implicit Hilbert Space and Functional Calculus Hypotheses
* **Nontriviality (`[Nontrivial H]`):** In `Theorem 2.9` (`thm_Rahma1_T1`), `Theorem 2.18`
  (`thm_mohmmm`), `Corollary 2.19` (`cor_maka1`, `cor_maka1_polar`), `Corollary 2.20` (`cor_maka2`),
  and `Corollary 2.21` (`cor_maka3`), the formalization makes `[Nontrivial H]` explicit. When `H` is
  a subsingleton (zero-dimensional) Hilbert space, the unit sphere `Metric.sphere (0 : H) 1` is empty
  and operator norms vanish, whereas `ψ(0)` can be strictly positive (breaking `ψ(0) ≤ 0` when
  `ψ` is not required to vanish at `0`). The power specialization `thm_Rahma1_T2` (`ψ(t) = t ^ r`,
  where `ψ(0) = 0`) handles subsingleton spaces explicitly without `[Nontrivial H]`.
* **Continuity on the spectrum (`ContinuousOn ψ (spectrum ℝ T)`):** In `Lemma 2.7`
  (`lemma_yahya1_convex`, `lemma_yahya1_concave`), continuous functional calculus (`cfc ψ T`) requires
  continuity of `ψ` on `spectrum ℝ T` when the interval `J` containing `spectrum ℝ T` is not assumed
  open (on a non-open interval `J`, a convex or concave function can have a jump discontinuity at an
  endpoint).

## Source & Attribution

- **Title**: *An estimate for the numerical radius of the Hilbert space operators and a numerical radius inequality*
- **Author(s)**: M. H. M Rashid, Feras Bani-Ahmad
- **Copyright**: Copyright © 2023 M. H. M Rashid, Feras Bani-Ahmad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.11135 (`arXiv:2307.11135`, version formalized: `arXiv:2307.11135v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 41 compiled mathematical items in Sections 2–3 of `MOHD-1.tex` (plus explicit non-vacuity and
counterexample witnesses) are formalized and proved without `sorry` **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`). Bounded linear operators are modeled directly on
`H →L[ℂ] H` over a complex Hilbert space `H` using `ContinuousLinearMap.numericalRadius`,
operator modulus `T.modulus`, polar decomposition `T.polarFactor`, and continuous functional
calculus `cfc`.

Several printed formulas in `MOHD-1.tex` contain minor omissions, transposed compositions, or
swapped ratios under which the verbatim display admits elementary counterexamples on
`EuclideanSpace ℂ (Fin 2)`. For each such item, the formalization proves the proof-consistent
amended statement (and polar/bounded generalizations where invertibility is otherwise required for
negative powers) and documents the exact discrepancy with compiling counterexamples in
`## Formalization Notes`.

## Module Map

| Module | Source Coverage | Summary of Contents |
|:--- |:--- |:--- |
| [Defs.lean](Papers/arxiv_2307_11135/Defs.lean) | Sections 2–3 | `furuichiGamma`, unit-sphere convexity/dispersion remainders, operator power-sum Young gaps, and mixed-Schwarz operator families |
| [SumsAndProducts.lean](Papers/arxiv_2307_11135/SumsAndProducts.lean) | Section 2 (2.1–2.15) | Two-vector inner-product bound, sum/product inequalities, Dragomir Schwarz, Hölder–McCarthy, Mond–Pečarić, Aujla–Silva, separated-spectrum convex numerical-radius bounds, and the `2 × 2` example |
| [ConvexAndSuperquadratic.lean](Papers/arxiv_2307_11135/ConvexAndSuperquadratic.lean) | Section 2 (2.16–2.23) | Furuichi Kantorovich-type and Kubo–Ando operator-mean inequalities, midpoint-convexity refinements, and superquadratic dispersion inequalities |
| [PowerSumRefinements.lean](Papers/arxiv_2307_11135/PowerSumRefinements.lean) | Section 3 (3.1–3.11) | Scalar Jensen/Kittaneh–Manasrah Young refinements and operator power-sum numerical-radius inequalities |
| [MixedSchwarzRefinements.lean](Papers/arxiv_2307_11135/MixedSchwarzRefinements.lean) | Section 3 (3.12–3.18) | Generalized mixed Cauchy–Schwarz, mixed-Schwarz `2r`-th and `2k`-th power bounds, and a noncommuting `2 × 2` strict-refinement witness |
| [ErrataCounterexamples.lean](Papers/arxiv_2307_11135/ErrataCounterexamples.lean) | Formalization notes witnesses | Thirteen compiling `EuclideanSpace ℂ (Fin 2)` counterexamples refuting un-repaired printed formulas |

## Reusable Library Extensions

Four reusable positive-operator and functional-calculus modules were added under
`PaperLib/Analysis/PositiveOperator/` to support this formalization under standard Lean axioms:

- `PaperLib.Analysis.PositiveOperator.KuboAndo`: Kubo–Ando weighted arithmetic/geometric means,
  Tsallis `r`-exponential `expR`, and Furuichi Kantorovich-type refinements.
- `PaperLib.Analysis.PositiveOperator.Superquadratic`: real superquadratic/subquadratic
  functions and superquadratic operator/numerical-radius spectral-dispersion bounds.
- `PaperLib.Analysis.PositiveOperator.JensenCFC`: real convex continuity on `[0, ∞)`, refined
  Young/Kittaneh–Manasrah scalar bounds, quadratic-form extensions, and negative-exponent
  Hölder–McCarthy inequalities.
- `PaperLib.Analysis.PositiveOperator.OperatorConvexity`: operator-norm monotonicity for `cfc`
  on `[0, ∞)` and Aujla–Silva weighted operator-norm subadditivity.
