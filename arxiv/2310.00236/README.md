# Half Precision Wave Simulation (`arXiv:2310.00236`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the mathematical definitions, numerical analysis, discrete conservation laws, stability bounds, and error-free compensated summation arguments from Longfei Gao and Kevin Harms, *Half precision wave simulation* (`arXiv:2310.00236`). All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled source `main.tex` of Longfei Gao and Kevin Harms, *Half precision wave simulation* (`arXiv:2310.00236`). Both items are formalized with explicit counterexamples and amended statements in `Papers/arxiv_2310_00236/CompensatedWave.lean` under standard Lean axioms.

### 1. Rescaling of Carried Compensation for Non-Unit Medium Parameters in Algorithm 2

- **Source location**: `main.tex`, Section 4 (Compensated sum), Algorithm 2 (Simulation procedure with compensated sum, lines 736–799, `arXiv:2310.00236`).
- **Note**: In Algorithm 2, the right-hand-side arrays $R^{v_x}, R^{v_y}, R^p$ store the compensation output $t$ from `sum_3op` at step $n$ (lines 3, 6, 11) and then accumulate the new spatial-derivative forcing at step $n + 1$ *before* dividing $R$ by $\rho$ or $\beta$ (lines 1–2, 4–5, 7–10). When $\rho = 1$ and $\beta = 1$ (the homogeneous acoustic baseline of Section 3), division by $\rho$ and $\beta$ is the identity and Algorithm 2 coincides with standard Kahan compensated summation (`alg2Literal_eq_kahan_of_unit`). However, when $\rho \ne 1$ or $\beta \ne 1$, dividing $R$ by $\rho$ or $\beta$ also divides the carried compensation $t$ by $\rho$ or $\beta$ on every step:
  - For $\rho = 2$ in `fp16` with $V_0 = 1$ and constant normal `fp16` forcing $f_k = 1/2048$, literal Algorithm 2 scales the carried compensation by $1/2$ at each step so $V_k = 1$ and $0 \le t_k \le 1/2048$ for all $k \in \mathbb{N}$ without ever carrying into $V$, whereas the exact sum $1 + k/4096$ grows linearly (`erratum_alg2_rho_two_decay_counterexample`, `erratum_alg2_rho_two_zero_flux_decay`).
  - For $\beta = 1/2$ in `fp16` with $P_0 = 1$ and a single initial impulse $f_0 = 1/8192$ followed by $f_{k+1} = 0$, literal Algorithm 2 doubles the residual compensation at each step ($1/4096 \to 1/2048 \to 1/1024$) and corrupts $P_3$ to $1 + 1/1024$ instead of the exact $1 + 1/4096$ (`erratum_alg2_beta_half_corruption_counterexample`); starting from $P_0 = 65504$, the spurious doubling overflows `largestFinite binary16Format = 65504` to $65536$ at step $17$ (`erratum_alg2_beta_half_blowup_counterexample`).
- **Formalization**: Scaling the new forcing by $\rho^{-1}$ or $\beta^{-1}$ *before* adding it to the carried compensation $t$ and calling `sum_3op` (`alg2RepairedCellStep` / `alg2RepairedTraj`) preserves the double-duty storage reuse of $R$, agrees identically with Algorithm 2 when $\rho = \beta = 1$ (`alg2Repaired_eq_alg2Literal_of_unit`), and satisfies the Goldberg forward error bound $\mathcal{O}(u + n u^2)$ for arbitrary positive medium parameters (`alg2Repaired_kahan_error_bound`, `alg2RepairedTraj_ieee_error_bound`).

### 2. Binade Exponent Ordering vs. Magnitude Ordering in `sum_3op`

- **Source location**: `main.tex`, Section 4 (Compensated sum), line 638 (`arXiv:2310.00236`).
- **Note**: In describing Dekker's 3-operation compensated addition `sum_3op` (Code snippet 1), the text states that `sum_3op` works only when the exponent of `a` is no less than the exponent of `b`, and adds parenthetically: `"(For binary numbers, this is equivalent to |a| ≥ |b|.)"` While $|a| \ge |b|$ implies $e(b) \le e(a)$ (and strict exponent inequality $e(b) < e(a)$ implies $|b| < |a|$), equality of binade exponents $e(b) = e(a)$ permits $|a| < |b|$ because numbers in the same binade $[2^e, 2^{e+1})$ share the exponent $e$ while differing in significand. Specifically, for normal finite `fp16` floats $a = 1$ and $b = 3/2$ (or $b = -3/2$), both have binade exponent $0$ ($e(b) \le e(a)$), yet $|a| = 1 < 3/2 = |b|$ (`erratum_line638_exp_vs_abs_counterexample`, `erratum_line638_not_exp_iff_abs`), and `sum_3op` remains an exact error-free transformation on $(1, -3/2)$ (`erratum_line638_sum3op_works_when_abs_lt`).
- **Formalization**: State the exactness precondition of `sum_3op` directly in terms of binade exponents ($a = 0$, $b = 0$, or `binadeExponent b ≤ binadeExponent a`), which holds whenever $|b| \le |a|$ and also throughout the shared top binade (`sum3Op_exact_of_binadeExponent_le`, `sum3Op_exact_of_abs_le`).

## Source & Attribution

- **Title**: *Half precision wave simulation*
- **Author(s)**: Longfei Gao, Kevin Harms
- **Copyright**: Copyright © 2023 Longfei Gao, Kevin Harms (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.00236 (`arXiv:2310.00236v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Content

Every formalizable mathematical statement in the compiled source `main.tex` (`arXiv:2310.00236`) is formalized inside `namespace Papers.arxiv_2310_00236` under standard Lean axioms (hardware GPU execution timings and empirical receiver/energy plots are non-theorem experimental observations, while all underlying PDEs, stencils, conservation laws, CFL bounds, IEEE-754 range properties, compensated summation guarantees, and error expansions are proved):

| Source Section (`main.tex`) | Lean Module | Formalized Content |
|:--- |:--- |:--- |
| Section 2 (Table 1) & Section 5 (Range) | `Papers/arxiv_2310_00236/IEEEFormats.lean` | IEEE-754 `fp64`/`fp32`/`fp16` bit widths, unit roundoff and range enclosures (Table 1), normal-range relative error bounds, SI water bulk modulus overflow (`2.25 × 10⁹ > 65504`), and unit-scaled acoustic baseline representability. |
| Section 3 & Section 5 (Operator) | `Papers/arxiv_2310_00236/StaggeredStencil.lean` | Fourth-order staggered stencil `[1/24, -9/8, 9/8, -1/24]`, Taylor consistency, 2D periodic skew-adjoint staggered operators on `ZMod Nx × ZMod Ny`, discrete summation by parts, `ℓ²` norm bounds, and `fp16` stencil quantization error (`1/24` vs `1365/32768`). |
| Section 3 (Eq. 1) & Section 4 (Algorithm 1) | `Papers/arxiv_2310_00236/AcousticWave.lean` | Continuous 2D periodic acoustic wave PDE and Bochner energy conservation, Ricker wavelet source, baseline configuration (`600 × 600`, `ppw = 10`, `Δt = 10⁻⁴`), discrete staggered leapfrog energy balance/conservation, sharp 2D CFL Schur-complement stability, and Algorithm 1 in-place vs temporary-RHS equivalence. |
| Section 4 (Compensated sum) & Appendix B (Eqs. 3–5) | `Papers/arxiv_2310_00236/CompensatedWave.lean` | `sum_3op` (Fast2Sum) and `sum_6op` (TwoSum) error-free transformations, Goldberg forward error bounds for `fp16` Kahan summation vs linear roundoff growth in naive summation, Algorithm 1 vs Algorithm 2 equivalence for unit parameters, medium-parameter repair (`alg2RepairedCellStep`), and Appendix B inner-product multiplicative vs additive rounding decomposition (Eqs. 3–5). |
| Appendix A (Eq. 2) | `Papers/arxiv_2310_00236/ElasticWave.lean` | Lamé parameters (`λ = ρ(c_p² - 2c_s²)`, `μ = ρ c_s²`), symmetric Hooke stiffness and compliance matrices, mutual inverses, positive definiteness, continuous 2D elastic wave PDE, and Bochner energy conservation under periodic `x` and free-surface `y` boundary conditions. |
| Appendix A (discrete & Marmousi2) | `Papers/arxiv_2310_00236/ElasticLeapfrog.lean` | Discrete staggered fourth-order elastic leapfrog scheme, discrete energy conservation, discrete divergence-curl identity, uniform and heterogeneous CFL stability, and Marmousi2 `fp16` normal-range verification. |
