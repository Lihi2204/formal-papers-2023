# Formalization of `arXiv:2303.08853v1` (`arXiv:2303.08853v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record compiled claims in Gabriel López Garza, *Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two* (`arXiv:2303.08853v1`), that do not hold as stated under the paper's standing assumptions, together with compiling Lean 4 counterexamples in [ErrataCounterexamples.lean](Papers/arxiv_2303_08853/ErrataCounterexamples.lean) and the corrected formal statements.

---

### 1. Sign discrepancy in the transform sequences of $\mathrm{Bei}_0(t)$ and $\sin t$

- **Source location**: `arXiv:2303.08853v1`, Section 3, Example 1, Equation `(\ref{bet6})` (line 206), and Section 5, Table 1 (, rows 2 and 5, lines 443 and 449).
- **Printed statement**: Equation `(\ref{bet6})` states
  $$\mathcal{T}_{B_0}[\mathrm{Bei}_0\,t] = \{0, -1, 0, 1, \dots\} = \frac{s}{1+s^2},$$
  and Table 1 lists `{0, -1, 0, 1, ...}` as the associated sequence for both $\mathrm{Bei}_0(t)$ (row 2) and $\sin t$ (row 5).
- **Note**: By Equation `(\ref{bet4})`, the $n$-th Bessel transform coefficient of $\mathrm{Bei}_\nu(t)$ is $\sin((3\nu + 2n)\pi / 4)$. At $\nu = 0$, this evaluates to $\sin(n\pi / 2)$, yielding $\{0, 1, 0, -1, 0, 1, \dots\}$, which matches $\frac{s}{1+s^2} = s - s^3 + s^5 - \cdots$ as well as the Maclaurin coefficients $\sin^{(n)}(0) = \sin(n\pi / 2)$ (cf. Equation `(\ref{tf26})`). The sequence $\{0, -1, 0, 1, \dots\}$ instead represents $-\frac{s}{1+s^2}$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_bei_zero_and_sin_sign`](Papers/arxiv_2303_08853/ErrataCounterexamples.lean#L43-L61) proves that at $n = 1$, both $\sin((3\cdot 0 + 2\cdot 1)\pi/4)$ and $\sin'(0)$ equal $+1 \neq -1$, matching `[s^1]\, s(1+s^2)^{-1} = 1`.
  - Amended statements: [`kelvinBei_zero_transform`](Papers/arxiv_2303_08853/BesselTransform.lean#L481-L488), [`maclaurinTransform_sin`](Papers/arxiv_2303_08853/MaclaurinAndZTransform.lean#L219-L223), and [`table1_bei_sin_correspondence`](Papers/arxiv_2303_08853/MaclaurinAndZTransform.lean#L525-L529).

---

### 2. Swapped alternating signs in the scaled Bessel series $J_\nu(\sqrt{\lambda}\,t)$ and $I_\nu(\sqrt{\lambda}\,t)$

- **Source location**: `arXiv:2303.08853v1`, Section 3, Example 1, Equations `(\ref{13g})` and `(\ref{14g})` (lines 266–267).
- **Printed statement**: Equations `(\ref{13g})` and `(\ref{14g})` state
  $$J_\nu(\sqrt{\lambda}\,t) = \lambda^{\nu/2} \sum_{k=0}^\infty \lambda^k f_{k,\nu}(t), \qquad I_\nu(\sqrt{\lambda}\,t) = \lambda^{\nu/2} \sum_{k=0}^\infty (-\lambda)^k f_{k,\nu}(t).$$
- **Note**: By Equations `(\ref{bet1})` and `(\ref{bet2})`, $J_\nu(z) = \sum_{k=0}^\infty (-1)^k f_{k,\nu}(z)$ carries the alternating factor $(-1)^k$, whereas $I_\nu(z) = \sum_{k=0}^\infty f_{k,\nu}(z)$ has non-alternating positive coefficients. Substituting $z = \sqrt{\lambda}\,t$ gives $f_{k,\nu}(\sqrt{\lambda}\,t) = \lambda^{\nu/2 + k} f_{k,\nu}(t)$, so $(-\lambda)^k$ belongs in `(\ref{13g})` for $J_\nu(\sqrt{\lambda}\,t)$ and $\lambda^k$ belongs in `(\ref{14g})` for $I_\nu(\sqrt{\lambda}\,t)$ (which is also how the author uses them in `(\ref{pfB1})` below).
- **Counterexample and formalization**:
  - Counterexample: [`erratum_scaled_bessel_signs`](Papers/arxiv_2303_08853/ErrataCounterexamples.lean#L66-L97) evaluates both series at $\lambda = 1 > 0$, $\nu = 0 \ge 0$, $t = 1 > 0$, showing $\sum_{k=0}^\infty 1^k f_{k,0}(1) = I_0(1)$ and $\sum_{k=0}^\infty (-1)^k f_{k,0}(1) = J_0(1)$ with $J_0(1) < I_0(1)$.
  - Amended statements: [`hasSum_besselJ_sqrt_mul`](Papers/arxiv_2303_08853/HigherOrderBesselODE.lean#L86-L100) and [`hasSum_besselI_sqrt_mul`](Papers/arxiv_2303_08853/HigherOrderBesselODE.lean#L104-L118).

---

### 3. Missing normalization factor $f_{0,\nu}(t)$ in the limit coefficient recovery formula for $\nu > 0$

- **Source location**: `arXiv:2303.08853v1`, Section 3, Example 1, Equation `(\ref{limB})` (line 213).
- **Printed statement**: Equation `(\ref{limB})` states that if $\mathcal{T}_{B_\nu}[f(t)] = \{a_n\}_{n \ge 0}$, then
  $$a_0 = \lim_{t \to 0^+} f(t) \quad\text{and}\quad a_m = \lim_{t \to 0^+} L_\nu^{[m]} f(t), \quad m \ge 1.$$
- **Note**: For $\nu > 0$, every basis function $f_{n,\nu}(t) = \frac{(t/2)^{2n+\nu}}{n!\,\Gamma(n+\nu+1)}$ vanishes at $t = 0$, so $\lim_{t \to 0^+} L_\nu^m f(t) = 0$ regardless of $a_m$. Recovering $a_m$ for general $\nu \ge 0$ requires dividing by $f_{0,\nu}(t) = \frac{(t/2)^\nu}{\Gamma(\nu+1)}$ (which equals $1$ at $\nu = 0$): $a_m = \lim_{t \to 0^+} \frac{L_\nu^m f(t)}{f_{0,\nu}(t)}$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_limB_positive_order`](Papers/arxiv_2303_08853/ErrataCounterexamples.lean#L102-L122) instantiates $\nu = 1/2 > 0$ and $f(t) = I_{1/2}(t)$ (which has $\mathcal{T}_{B_{1/2}}[I_{1/2}] = \{1, 1, 1, \dots\}$, so $a_0 = 1$), proving $\lim_{t \to 0^+} I_{1/2}(t) = 0 \neq 1$, while $\lim_{t \to 0^+} I_{1/2}(t) / f_{0,1/2}(t) = 1$.
  - Amended statements: [`tendsto_besselSeries_div_zero`](Papers/arxiv_2303_08853/BesselTransform.lean#L380-L396) (for all $\nu \ge 0$) and [`tendsto_besselSeries_zero`](Papers/arxiv_2303_08853/BesselTransform.lean#L399-L406) (at $\nu = 0$).

---

### 4. Missing exponent $n$ in the Laurent expansion of $\frac{3z}{z-3}$

- **Source location**: `arXiv:2303.08853v1`, Section 4, Equation `(\ref{e342t2})` (line 389).
- **Printed statement**: Equation `(\ref{e342t2})` writes
  $$Y(z) = \frac{-2z}{z-1} + \frac{3z}{z-3} = -2\sum_{n=0}^\infty \frac{1}{z^n} + 3\sum_{n=0}^\infty \frac{3}{z^n}.$$
- **Note**: For $|z| > 3$, the geometric Laurent expansion of $\frac{z}{z-3}$ is $\sum_{n=0}^\infty \frac{3^n}{z^n}$, so $\frac{3z}{z-3} = 3\sum_{n=0}^\infty \frac{3^n}{z^n}$. Printing $3 / z^n$ instead of $3^n / z^n$ yields $3 \cdot \frac{3z}{z-1} = \frac{9z}{z-1}$.
- **Counterexample and formalization**:
  - Counterexample: [`erratum_ztransform_exponent`](Papers/arxiv_2303_08853/ErrataCounterexamples.lean#L127-L143) evaluates both expressions at $z = 5$ ($|z| = 5 > 3$), proving $3\sum_{n=0}^\infty 3 / 5^n = 45/4 \neq 15/2 = 3 \cdot 5 / (5 - 3)$.
  - Amended statement: [`zTransform_diff_eq_partial_fractions`](Papers/arxiv_2303_08853/MaclaurinAndZTransform.lean#L500-L518).

## Source & Attribution

- **Title**: *Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two*
- **Author(s)**: Gabriel López Garza
- **Copyright**: Copyright © 2023 Gabriel López Garza (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08853 (`arXiv:2303.08853v1`, version `arXiv:2303.08853v1`); arXiv math.CA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Gabriel López Garza,
*Finite Transforms with Applications to Bessel Differential Equations of Order Higher than Two*
(`arXiv:2303.08853v1`). All declarations are encapsulated inside
`namespace Papers.arxiv_2303_08853` and verified strictly under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| [CauchyAlgebra.lean](Papers/arxiv_2303_08853/CauchyAlgebra.lean) | Section 2 | Cauchy product ring `PowerSeries R` (`R⟦X⟧`), unit characterization (`a_0 ≠ 0`), recursive Cauchy inverse, left/right shift operators `l` and `s`, iterated shift identity `s^m l^m y = y - ∑_{k < m} y_k s^k`, rational sequence inverses `(1 - s)⁻¹`, `(1 - rs)⁻¹`, `(1 + s²)⁻¹`, `s(1 + s²)⁻¹`, and abstract finite transform shift realization. |
| [BesselTransform.lean](Papers/arxiv_2303_08853/BesselTransform.lean) | Section 3, Example 1 | Bessel monomial basis `f_{n,ν}(t) = (t/2)^{2n+ν} / (n! Γ(n+ν+1))`, Bessel operator `L_ν = t⁻¹ D_t (t D_t) - ν² / t²`, shift laws `L_ν f_{0,ν} = 0` and `L_ν f_{n+1,ν} = f_{n,ν}`, coefficient recovery `lim_{t → 0⁺} g(t) / f_{0,ν}(t) = a_0`, transforms of `J_ν`, `I_ν`, Kelvin functions `Ber_ν`, `Bei_ν` (at `ν = 0`), and `I_{±1/2}` (`sinh`, `cosh`). |
| [HigherOrderBesselODE.lean](Papers/arxiv_2303_08853/HigherOrderBesselODE.lean) | Section 3, Example 1 | Scaled series `J_ν(√λ t)` and `I_ν(√λ t)`, algebraic transform & partial fractions for Plum's fourth-order Bessel-type ODE `(L_2² - (8/μ) L_2 - (λ² + 8/μ)λ²) y = 0`, explicit eigenfunction solution `y(t) = c₁ J_2(λ t) + c₂ I_2(√(8/μ + λ²) t)`, series expansion, and initial value verification at `t → 0⁺`. |
| [MaclaurinAndZTransform.lean](Papers/arxiv_2303_08853/MaclaurinAndZTransform.lean) | Sections 3 (Ex. 2), 4, 5 | Maclaurin basis `t^n / n!`, transform `\mathcal{T}_M[f] = \{f^{(n)}(0)\}`, derivative shift `\mathcal{T}_M[y^{(m)}] = l^m \mathcal{T}_M[y]`, second-order ODE IVP `y'' - 3y' + 2y = e^{3t}`, unilateral `Z`-transform `\mathcal{T}_Z[\{g_n\}](z) = ∑ g_n / z^n`, correspondence `z⁻ⁿ ↔ sⁿ`, difference equation `y_{k+1} - 3y_k = 4`, and Table 1 correspondence `(Ber_0, Bei_0, I_ν)` ↔ `(\cos, \sin, \exp)`. |
| [ErrataCounterexamples.lean](Papers/arxiv_2303_08853/ErrataCounterexamples.lean) | Sections 3, 4, 5 | Compiling Lean 4 disproofs under the paper's standing assumptions for all four compiled formalization notes documented in [`## Formalization Notes`](#formalization-notes). |

## Key Formalized Results

- **Cauchy Product Algebra & Shift Operators (`Section 2`)**:
  - `cauchyProduct_isUnit_iff_ne_zero`: over a field `K`, a sequence in `K⟦X⟧` is invertible under the Cauchy product if and only if its zeroth term is nonzero.
  - `pow_X_mul_iterated_leftShift`: `s^m * (l^[m] y) = y - ∑_{k ∈ range m} y_k • s^k`.
  - `one_sub_X_mul_ones`, `one_sub_smul_X_mul_geom`, `one_add_X_sq_mul_cos_pi_div_two`, `one_add_X_sq_mul_sin_pi_div_two`.
  - `hasSum_concrete_shift_realization`: termwise shift compatibility for pointwise-convergent basis expansions.
- **Bessel Transform & Fourth-Order Bessel ODE (`Section 3, Example 1`)**:
  - `besselOp_besselMonomial_zero` and `besselOp_besselMonomial_succ`: `L_ν f_{0,ν} = 0` and `L_ν f_{n+1,ν} = f_{n,ν}` for `t > 0`, `ν ≥ 0`.
  - `tendsto_besselSeries_div_zero` (repaired ): `lim_{t → 0⁺} (∑' n, a_n f_{n,ν}(t)) / f_{0,ν}(t) = a_0` for all `ν ≥ 0`.
  - `hasSum_besselJ_besselMonomial`, `hasSum_besselI_besselMonomial`, `kelvinBer_zero_transform`, `kelvinBei_zero_transform` (repaired ).
  - `plum_partial_fractions`, `plumBesselSolution_ode`, `plumBesselSolution_hasSum`, `plumBesselSolution_ic_zero`, `plumBesselSolution_ic_one`.
- **Maclaurin Transform, `Z`-Transform, and Table 1 (`Sections 3.2, 4, 5`)**:
  - `maclaurinTransform_iteratedDeriv`, `maclaurin_ode_partial_fractions`, `maclaurinOdeSolution_ode` (–`(\ref{ex26})`).
  - `zTransform_eq_tsum_coeff`, `zTransform_ones`, `diff_eq_coeff_solution`, `zTransform_diff_eq_partial_fractions` (repaired ).
  - `table1_ber_cos_correspondence`, `table1_bei_sin_correspondence`, `table1_besselI_exp_correspondence`.
