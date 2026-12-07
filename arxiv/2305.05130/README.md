# Zero Distribution of Generated Taylor Polynomials (`arXiv:2305.05130v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Juhoon Chung's preprint *Zero Distribution of Generated Taylor Polynomials* (`arXiv:2305.05130v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no imported external axioms or megatheorems.

## Formalization Notes

All references below are to the compiled TeX source `Dr.Tran.tex` (`arXiv:2305.05130v1`). Each discrepancy recorded here concerns an explicit theorem statement in the compiled text, carries a compiling Lean 4 counterexample under the source's stated hypotheses, and is paired with the amended theorem formalized in `Papers.arxiv_2305_05130`.

---

### 1. Theorem `\ref{t5.1}` (Conway Proposition 1.3): Unshifted Uniform-Convergence Disc

- **Source location**: `Dr.Tran.tex`, lines 592–606 (`arXiv:2305.05130v1`), especially lines 601 and 603.
- **Verbatim statement discrepancy**: For a power series `\sum_{n=0}^{\infty} a_n (z - a)^n` with convergence radius `R`, bullet 3 (line 601) states uniform convergence on `\{z ; |z| \le r\}` instead of the shifted disc `\{z ; |z - a| \le r\}`. In addition, line 603 writes `"properties 1 and 1"` instead of `"properties 1 and 2"`.
- **Counterexample (`ComplexAnalysis.lean`)**: `t5_1_verbatim_counterexample` takes `a n = 1`, center `c₀ = 2`, and `r = 1 / 2`. The convergence radius is `R = 1` with `0 < r < R`, and `0` lies in `Metric.closedBall 0 (1 / 2)`, yet `∑ (0 - 2)^n` has unbounded terms and diverges, so the partial sums fail to converge uniformly to any function on `Metric.closedBall 0 (1 / 2)`.
- **Amended Lean statements**:
  - `cauchy_hadamard_radius_dichotomy` asserts uniform convergence on `Metric.closedBall c₀ r`.
  - `radius_unique_of_dichotomy` states uniqueness from bullets 1 and 2 (`‖z - c₀‖ₑ < R'` and `R' < ‖z - c₀‖ₑ`).

---

### 2. Corollary `\ref{cor5.1}`: Absolute Value Around the Normalization Factor

- **Source location**: `Dr.Tran.tex`, lines 2214–2223 (`arXiv:2305.05130v1`), line 2222 vs. proof line 2252.
- **Verbatim statement discrepancy**: The statement (line 2222) says each zero of `P_m(z)` is a zero of `H_m(z)` multiplied by `\left|\frac{\sqrt{|ac|}}{c}\right|`, whereas the proof (line 2252) derives the signed factor `\frac{\sqrt{|ac|}}{c}` without the outer absolute value. When `c < 0`, the outer absolute value flips the sign of every root.
- **Counterexample (`GeneratedPolynomials.lean`)**: `cor5_1_verbatim_counterexample` takes `a = 1`, `b = 1`, `c = -2` (`a c = -2 ≠ 0`), and `m = 1`. Then `w = 1 / √2` is a zero of `H₁`, while `z = w * |√|a c| / c| = 1 / 2` satisfies `P₁(1 / 2) = -1 / 2 ≠ 0`; conversely `P₁(-1 / 2) = 0`, whereas `-1 / 2` is not `u * |√|a c| / c|` for any zero `u` of `H₁`.
- **Amended Lean statements**: `generated_quad_normalize_sign` and `generated_quad_normalize_zero_iff` relate `P m z` to `H m (z / (√|a * c| / c))` using the signed factor `√|a * c| / c`.

---

### 3. Theorem `\ref{t6.0}` (Sokal Theorem 1.5): Nondegeneracy and Bullet 1 Conditions

- **Source location**: `Dr.Tran.tex`, lines 2979–2993 (`arXiv:2305.05130v1`).
- **Verbatim statement discrepancies**:
  1. **Extraneous `α_i(z*), α_j(z*) ≠ 0` in bullet 1 (line 2989)**: Bullet 1 requires `α_i(z*), α_j(z*) ≠ 0` at a dominant tie `|β_i(z*)| = |β_j(z*)| ≥ |β_k(z*)|`. When all `α_k` vanish at `z*`, `z*` can still lie in `lim Z(f_m)` while violating both bullet 1 (with `α ≠ 0`) and bullet 2.
  2. **Omitted `α_k ≢ 0` hypothesis**: The hypotheses do not exclude an identically zero coefficient `α_k ≡ 0` on `D`. If `α_i ≡ 0` while `|β_i(z*)|` strictly exceeds the other `|β_k(z*)|`, bullet 2 holds at `z*` even though the `i`-th term contributes zero to `f_m`.
  3. **Omitted `n ≥ 2` hypothesis (line 2981)**: Taking `n = 1` vacuously satisfies the pairwise nondegeneracy condition `i ≠ j` while producing zeros when `β_1(z*) = 0`, which satisfy neither bullet 1 nor bullet 2.
- **Counterexamples (`SokalLimit.lean`)**:
  - `t6_0_verbatim_counterexample_alpha_zero_at_tie`: `n = 2`, `α = ![z ↦ z, z ↦ z]`, `β = ![z ↦ z + 1, z ↦ z - 1]` on `ℂ` has `0 ∈ liminfZeroSet Set.univ f ∩ limsupZeroSet Set.univ f`, while bullet 1 with `α ≠ 0` and bullet 2 both fail at `0`.
  - `t6_0_verbatim_counterexample_identically_zero_alpha`: `n = 2`, `α = ![0, 1]`, `β = ![2, 1]`, and `f m z = 1` satisfies all verbatim hypotheses with empty zero sets (`liminfZeroSet = limsupZeroSet = ∅`), yet bullet 2 holds at `0`.
  - `t6_0_verbatim_counterexample_n_eq_one`: `n = 1`, `α = ![1]`, `β = ![id]`, and `f m z = z ^ m` satisfies every explicit hypothesis (including `α_k ≢ 0`, `β_k ≢ 0`, and pairwise nondegeneracy) with `0 ∈ liminfZeroSet ∩ limsupZeroSet`, yet neither bullet 1 nor bullet 2 holds at `0`.
- **Amended Lean statement**: `sokal_zeroLimit` assumes `2 ≤ n` and `∀ k, ∃ z ∈ D, α k z ≠ 0`, drops the `α_i z ≠ 0 ∧ α_j z ≠ 0` restriction from bullet 1, and omits the redundant assumption `∀ k, ∃ z ∈ D, β k z ≠ 0` (which follows from `2 ≤ n` and pairwise nondegeneracy).

## Source & Attribution

- **Title**: *Zero Distribution of Generated Taylor Polynomials*
- **Author(s)**: Juhoon Chung
- **Copyright**: Copyright © 2023 Juhoon Chung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.05130 (`arXiv:2305.05130v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Summary

- **Compiled source covered**: Sections 1–6 up to `\end{document}` of `Dr.Tran.tex` (lines 1–3762; `New folder/Dr.Tran.tex` is an uncompiled draft excluded from formalization). All declarations reside in `namespace Papers.arxiv_2305_05130`.
- **Axiom footprint**: Every proved theorem—including Cauchy–Hadamard, Taylor expansion, Rouché's theorem, Eneström–Kakeya, and Sokal's Theorem 1.5—depends solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Open conjecture (Section 6)**: The complex-discriminant extension (`Dr.Tran.tex`, lines 3717–3724) is formalized as a `Prop` predicate `generatedQuadComplexDiscriminantConjecture` rather than asserted or proved, faithfully matching the source paper.
- **Source statement repairs**: Three compiled-source statement discrepancies (`\ref{t5.1}`, `\ref{cor5.1}`, and `\ref{t6.0}`) are amended in the main Lean theorems and documented with compiling counterexamples in `## Formalization Notes`.

## Module Overview

| Module | Source Section | Key Declarations |
|:--- |:--- |:--- |
| [`Papers.arxiv_2305_05130`](Papers/arxiv_2305_05130/) | Umbrella | Exports all six submodules below |
| [`ComplexAnalysis`](Papers/arxiv_2305_05130/ComplexAnalysis.lean) | Sec. 2 (L588–943) | `cauchy_hadamard_radius_dichotomy`, `taylor_expansion_on_ball`, `generatedSeq`, `IsGeneratedBy`, `powerSeries_add_and_cauchyProduct`, `powerSeries_iteratedDeriv`, `analyticOnNhd_of_absConv_ball`, `taylorPoly`, `tsum_rearrangement`, `isGeneratedBy_div_one_sub_reflect_taylorPoly`, `rouche_disk_eq_zero_count`, `rouche_example_one`, `rouche_example_two` |
| [`SpecialCases`](Papers/arxiv_2305_05130/SpecialCases.lean) | Sec. 3 (L950–1677) | `gPoly`, `gSeq_recurrence_and_poly`, `gParam_factorization`, `gSeq_trig_formula`, `gSeq_zeros_in_Ioi` (`(1/4, ∞)`), `jPoly`, `jSeq_recurrence_and_poly`, `jParam_factorization`, `jSeq_trig_formula`, `jSeq_zeros_in_Iio` (`(-∞, -4/27)`) |
| [`GeneratedPolynomials`](Papers/arxiv_2305_05130/GeneratedPolynomials.lean) | Sec. 4 (L1685–2254) | `generatedQuadPoly`, `generated_quad_recurrence`, `generatedNumerator_factorization`, `generated_factored_explicit_on_compl`, `analyticOnNhd_eqOn_iff_exists_mem_closure`, `generated_factored_explicit`, `generated_quad_explicit`, `generated_quad_rescale`, `generated_quad_normalize_sign`, `generated_quad_normalize_zero_iff` |
| [`DiskLocation`](Papers/arxiv_2305_05130/DiskLocation.lean) | Intro Thms 1–2, Sec. 4 (L540–556, 2260–2909) | `generated_quad_zeros_in_closedBall_of_ac_neg`, `generated_quad_zeros_outside_ball_of_ac_pos`, `enestrom_kakeya_annulus`, `generated_quad_zeros_outside_closedBall_of_ac_pos`, `generated_quad_zeros_outside_closedBall_larger_root` |
| [`SokalLimit`](Papers/arxiv_2305_05130/SokalLimit.lean) | Sec. 5 (L2932–2993, 3137–3170) | `zeroSetIn`, `limsupZeroSet`, `liminfZeroSet`, `limZeroSet`, `liminfZeroSet_subset_limsupZeroSet`, `isClosed_subtype_liminfZeroSet`, `sokal_zeroLimit` |
| [`LimitDistribution`](Papers/arxiv_2305_05130/LimitDistribution.lean) | Intro Thm 3, Sec. 5–6 (L559–569, 2995–3724) | `example_three_powers_limitZeroSet`, `generated_quad_eventually_zero_free_mid_ball`, `generated_quad_limZeroSet_eq_circle`, `generatedQuadComplexDiscriminantConjecture`, `witness_ac_neg_circle_and_limit`, `witness_ac_pos_outside_closedBall_and_limit` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2305_05130'
lake exe axioms --module 'Papers.arxiv_2305_05130'
```
