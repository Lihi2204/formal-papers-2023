# Gonosomal Algebras and Associated Discrete-Time Dynamical Systems

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Gonosomal algebras and associated discrete-time dynamical systems* by U. A. Rozikov, S. K. Shoyimardonov, and R. Varro (`arXiv:2304.01540v1` / `arXiv:2304.01540v1`, *Journal of Algebra*, 2024).

## Formalization Notes

The notes below record seven statement boundary refinements identified while formalizing U. A. Rozikov, S. K. Shoyimardonov, and R. Varro, *Gonosomal algebras and associated discrete-time dynamical systems* (`arXiv:2304.01540v1` / `arXiv:2304.01540v1`, `main.tex`). Each entry cites the exact compiled source lines in `arXiv:2304.01540v1`, states the boundary phenomenon under the paper's standing assumptions, points to a compiling counterexample on a concrete stochastic `GonosomalModel` carrier in `Papers/arxiv_2304_01540/Counterexamples.lean` (`namespace Papers.arxiv_2304_01540.Counterexamples`), and identifies the sharp amended theorems proved in `Papers/arxiv_2304_01540/`.

---

### 1. Proposition 10(c): Marginal Recurrence Base Step and Odd-Iterate Cone Factor

- **Source location**: `main.tex`, Proposition 10(c), lines 709 and 716 (proof lines 739–792), `arXiv:2304.01540v1`.
- **Statement note**:
  1. Line 709 displays `M^{2^t - 1} ϖ(z)^{2^t} ≤ ϖ(W^t(z)) ≤ m^{2(2^t - 1)} ϖ(z)^{2^t}` for `t ≥ 0` with `m = min_{i,j} √(γ_{ij} γ̃_{ij})` and `M = max_{i,j,p,q} γ_{ij} γ̃_{pq}`. Note first that by AM–GM and `γ_{ij} + γ̃_{ij} = 1`, `m ≤ 1/2`, whereas taking `p = i, q = j` gives `m^2 ≤ M`, so at `t = 1` the displayed ordering reverses (`m^2 ≤ M`) whenever `m^2 < M`, and even when `m^2 = M` (`γ = 1/2` in type `(1, 1)`) `ϖ(W(z)) = x y` depends on the sex split rather than `ϖ(z) = x + y` alone. As derived in the proof at lines 739–765, the two-sided recurrence starts from `W(z)` (`t ≥ 1`) in the order
     `m^{2(2^{t-1} - 1)} ϖ(W(z))^{2^{t-1}} ≤ ϖ(W^t(z)) ≤ M^{2^{t-1} - 1} ϖ(W(z))^{2^{t-1}}`.
  2. Line 716 displays the odd-`t` upper bound `ϖ(W^t(z)) ≤ M^{(1/3)(4^{⌊t/2⌋} - 1)} (1 / 4^{4^{⌊t/2⌋}})` for general `z ∈ ℝ₊^{n+ν}`. As shown at lines 783–791 of the proof, on `ℝ₊^{n+ν}` the factor `1 / 4^{4^{⌊t/2⌋}}` comes from `ϖ(W(z)) ≤ (1/4) ϖ(z)^2` and therefore carries `ϖ(z)^{2 · 4^{⌊t/2⌋}}`, specializing to `1 / 4^{4^{⌊t/2⌋}}` when `z ∈ S^{n+ν-1}` (`ϖ(z) = 1`).
- **Counterexamples (`Counterexamples.lean`)**:
  - `Counterexamples.type11_weight_gonosomalOp_lt_minGeomMarginal_bound` (`Type11Model (1/2)`, `z = (1/4, 3/4) ∈ S^{1,1}`, `ϖ(W(z)) = 3/16 < 1/4 = m^2 ϖ(z)^2`).
  - `Counterexamples.type11_maxProdMarginal_bound_lt_weight_gonosomalOp` (`Type11Model (1/4)`, `z = (1/2, 1/2) ∈ S^{1,1}`, `M ϖ(z)^2 = 3/16 < 1/4 = ϖ(W(z))`).
  - `Counterexamples.type11_odd_simplex_bound_lt_weight_gonosomalOp_on_cone` (`Type11Model (1/2)`, `z = (2, 2) ∈ ℝ₊^2`, `t = 1`, `ϖ(W^[1](z)) = 4 > 1`).
- **Amended statements (`StochasticWeightBounds.lean`)**:
  - `GonosomalBasis.IsStochastic.weight_iterate_bounds_from_step_one`
  - `GonosomalBasis.IsStochastic.weight_iterate_le_of_even`
  - `GonosomalBasis.IsStochastic.weight_iterate_le_of_odd`
  - `GonosomalBasis.IsStochastic.weight_iterate_le_of_odd_of_mem_simplex`

---

### 2. Codomain of `V` and Proposition 11: Vanishing Marginals and Sex-Extinction Boundary

- **Source location**: `main.tex`, line 810 (`V : S^{n,ν} → S^{n,ν}`) and Proposition 11, lines 826–833, `arXiv:2304.01540v1`.
- **Statement note**: For a general stochastic gonosomal algebra, `V` maps the interior simplex `S^{n,ν} = S^{n+ν-1} \ 𝒪^{n,ν}` into the full simplex `S^{n+ν-1}`, and preserves `S^{n,ν}` globally if and only if every female and male marginal sum `γ_{ij}` and `γ̃_{ij}` is strictly positive (for instance, in Section 5.1 at `γ = 1`, all offspring are female, so `V(z) = (1, 0) ∈ 𝒪^{1,1}` and `W^2(z) = 0`). Consequently, the coordinate bounds of Proposition 11 hold at generation `t ≥ 1` whenever `ϖ(W^t(z)) ≠ 0` (matching the explicit guard in Proposition 13(e) at line 878), and hold unconditionally for all `t ≥ 1` when all marginals are positive.
- **Counterexample (`Counterexamples.lean`)**:
  - `Counterexamples.type11_normalizedOp_mem_extinctionSet_and_minFemaleConst_gt` (`Type11Model 1`, `z = (1/2, 1/2) ∈ S^{1,1}`, `V(z) = (1, 0) ∈ 𝒪^{1,1}`, `ϖ(W^[2](z)) = 0`, and `(V^[2](z))_0 = 0 < 1 = minFemaleConst 0`).
- **Amended statements (`NormalizedOperator.lean`)**:
  - `GonosomalBasis.IsStochastic.mapsTo_simplex_normalizedOp`
  - `GonosomalBasis.IsStochastic.mapsTo_interiorSimplex_normalizedOp_iff`
  - `GonosomalBasis.IsStochastic.coord_iterate_normalizedOp_bounds`
  - `GonosomalBasis.IsStochastic.coord_iterate_normalizedOp_bounds_of_pos_marginals`

---

### 3. Theorem 2: Radial Scaling of `W` vs. Transverse Projective Sections

- **Source location**: `main.tex`, Theorem 2, lines 944–959 (proof lines 960–1052), `arXiv:2304.01540v1`.
- **Statement note**: Because `W(z) = (1/2) z^2` is homogeneous of degree `2`, any nonzero fixed point `z*` satisfies `W^t(c z*) = c^{2^t} z*` for every `c > 0`: radial perturbations with `0 < c < 1` converge to `0`, whereas perturbations with `c > 1` diverge to `∞`. Thus no nonzero fixed point `z*` of `W` is attractive or Lyapunov stable on unrestricted ambient neighborhoods in `ℝ^{n+ν}` (moreover, Proposition 8 gives `ϖ(z*) ≥ 4`, so `‖z - z*‖₁ ≥ 3` for all `z ∈ S^{n+ν-1}`). Inspecting lines 965–1051 of the proof shows that `z ∈ S^{n,ν}` is lifted to a representative `z̃ = σ(z) ∈ ℝ₊^{n+ν}` along a Lipschitz projective section through `σ(u*) = z*` (`u* = (1/ϖ(z*)) z*`) satisfying `(ϖ(W^t(σ(z))))⁻¹ W^t(σ(z)) = V^t(z)`. Formulated relative to any such projective section (`GonosomalBasis.IsProjectiveSectionThrough`), all five stability implications (a)–(d) hold and are witnessed non-vacuously on the type-`(1, 1)` hyperbola section `x y = (γ(1 - γ))⁻¹` in `DominantLethal.lean`.
- **Counterexamples (`EquilibriumStability.lean`, `Counterexamples.lean`)**:
  - `GonosomalBasis.not_isAttractiveOn_univ_of_ne_zero_isFixedPt`
  - `GonosomalBasis.not_isStableOn_univ_of_ne_zero_isFixedPt`
  - `GonosomalBasis.three_le_l1Norm_sub_of_mem_simplex_of_nonneg_isFixedPt`
  - `Counterexamples.type11_fixedPt_not_attractive_not_stable_on_univ_and_sep` (`Type11Model (1/2)`, `z* = (2, 2)`).
- **Amended statements (`EquilibriumStability.lean`, `DominantLethal.lean`)**:
  - `GonosomalBasis.IsProjectiveSectionThrough`
  - `GonosomalBasis.IsStochastic.attractive_normalizedOp_of_section`
  - `GonosomalBasis.IsStochastic.stable_normalizedOp_of_section`
  - `GonosomalBasis.IsStochastic.uniformlyStable_normalizedOp_of_section`
  - `GonosomalBasis.IsStochastic.asymptoticallyStable_normalizedOp_of_section`
  - `GonosomalBasis.IsStochastic.exponentiallyStable_normalizedOp_of_section`
  - `theorem2_witness_dominantLethal`

---

### 4. Proposition 17: Single-Row Stochastic Boundaries in Case 1 and Denominator Guards in Case 2

- **Source location**: `main.tex`, Proposition 17, lines 1210–1243 (proof lines 1299–1355), `arXiv:2304.01540v1`.
- **Statement note**:
  1. In Case 1 (`γ₁ δ₂ - γ₂ δ₁ = 0`, `γ₁ + δ₂ ∉ {0, 1}`), lines 1218–1220 list three parameter guards (`γ₂ = δ₂ = 0`, `γ₁ = δ₁ = 0`, or all four `γ₁, γ₂, δ₁, δ₂ ≠ 0`). Single-row stochastic parameters `γ₁ > 0, γ₂ > 0, δ₁ = δ₂ = 0` with `γ₁ + γ₂ < 1` (or `γ₁ = γ₂ = 0, δ₁ > 0, δ₂ > 0` with `δ₁ + δ₂ < 1`) also satisfy `γ₁ δ₂ - γ₂ δ₁ = 0` and `γ₁ + δ₂ ∉ {0, 1}` outside those three guards and admit a unique nonzero fixed point `(1/(1 - γ₁ - γ₂), (γ₂/γ₁)/(1 - γ₁ - γ₂), 1/γ₁)` (resp. `((δ₁/δ₂)/(1 - δ₁ - δ₂), 1/(1 - δ₁ - δ₂), 1/δ₂)`).
  2. In Case 2 (`γ₁ δ₂ - γ₂ δ₁ ≠ 0`), solving the linear system `(5.2)` in subcases 2.1–2.7 divides by `1 - γ₁` (2.1, 2.3), `1 - δ₂` (2.1, 2.2, 2.5), `γ₁ + γ₂ - δ₂` (2.4), `δ₁ + δ₂ - γ₁` (2.6), and `(γ δ₁ - δ γ₁) y + δ` (2.7); when a quadratic root `y` of `(5.3)` makes the corresponding denominator vanish (e.g. `γ = δ = 0` in 2.7), that root yields no nonzero fixed point.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Counterexamples.type21_zero_det_boundary_fixedPt_outside_three_guards` (`γ₁ = 1/2, γ₂ = 1/4, δ₁ = 0, δ₂ = 0`, nonzero fixed point `(4/3, 2/3, 2)`).
  - `Counterexamples.type21_nonzero_det_two_roots_vanishing_denom_trivial_fixedPts` (`γ₁ = 3/10, γ₂ = 7/10, δ₁ = 2/5, δ₂ = 3/5`, `γ = δ = 0`, two nonzero quadratic roots `1` and `-10`, `Fix(W) = {0}`).
- **Amended statements (`RecessiveLethalFixed.lean`)**:
  - `isFixedPt_recessiveLethal_of_det_eq_zero_iff`, `fixedPoints_recessiveLethal_of_det_eq_zero`
  - `isFixedPt_recessiveLethal_of_det_ne_zero_iff`, `fixedPoints_recessiveLethal_of_det_ne_zero`

---

### 5. Theorem 3(b): Squared Cube-Root Denominator on Even Iterates and Signed Initial Step

- **Source location**: `main.tex`, Theorem 3(b), lines 1508–1512 and 1527–1531 (proof lines 1605–1607), `arXiv:2304.01540v1`.
- **Statement note**:
  1. In Case 1 (`x₁^{(0)} = 0`, `|x₂^{(0)} y^{(0)}| = c₁⁻¹` with `c₁ = (γ₂ δ₁^2 γ δ^2)^{1/3}`), the proof calculation at lines 1605–1607 obtains the even-iterate denominator `c₁^2 = ((γ₂ δ₁^2 γ δ^2)^2)^{1/3}`, whereas line 1511 prints `c₁` without the square (and similarly line 1530 prints `c₂` instead of `c₂^2` in Case 2).
  2. Over signed initial points `z^{(0)} ∈ ℝ^3` on the negative branch `x₂^{(0)} y^{(0)} = -c₁⁻¹` (or `x₁^{(0)} y^{(0)} = -c₂⁻¹` in Case 2), step `t = 0` (`W^1(z^{(0)})`, exponent `4^0 = 1`) carries a minus sign, whereas all odd steps `t ≥ 1` (`4^t` even) and all even steps `t ≥ 0` (`2 · 4^t` even) match the positive 2-cycle (and for `x₂^{(0)} y^{(0)} = +c₁⁻¹`, e.g. on `ℝ₊^3`, `t = 0` holds with `+` sign as well). Similarly, in Theorem 3(a) at line 1495 over signed `z^{(0)} ∈ ℝ^3`, `V^{t+2}(z^{(0)}) = (γ₁, 0, 1 - γ₁)` holds whenever `x₁^{(0)} + x₂^{(0)} ≠ 0` (`ϖ(W(z^{(0)})) ≠ 0`), which is automatic on `ℝ₊^3`.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Counterexamples.type21_alternating_even_iterate_ne_unsquared_cube_root` (`γ₁ = 0, γ₂ = 1/2, δ₁ = 1/2, δ₂ = 0`, `c₁ = 1/4`, `z^{(0)} = (0, 2, 2)`, `W^[2](z^{(0)}) = (0, 2, 2) ≠ (0, 1/2, 1/2)`).
  - `Counterexamples.type21_alternating_neg_branch_step_one_ne_pos_formula` (`z^{(0)} = (0, -2, 2)`, `W^[1](z^{(0)}) = (-2, 0, -2) ≠ (2, 0, 2)`).
- **Amended statements (`RecessiveLethalInfinite.lean`)**:
  - `iterate_odd_and_even_of_gamma2_ne_zero_case1`, `iterate_of_abs_eq_inv_c1_case1`, `iterate_of_eq_inv_c1_case1`
  - `iterate_odd_and_even_of_gamma2_ne_zero_case2`, `iterate_of_abs_eq_inv_c2_case2`, `iterate_of_eq_inv_c2_case2`
  - `iterate_normalizedOp_of_gamma2_eq_zero`, `iterate_normalizedOp_of_gamma2_eq_zero_of_mem_nonnegCone`

---

### 6. Theorem 4: Contraction Radius, Off-Diagonal Limit Order, Equal-Modulus Eigenvalues, and Axis Ratio

- **Source location**: `main.tex`, Theorem 4, lines 1639–1684 (proof lines 1712–1815), `arXiv:2304.01540v1`.
- **Statement note**:
  1. Convergence `W^t(z^{(0)}) → (0, 0, 0)` holds for all `z^{(0)} ∈ S^2` (and whenever `‖z^{(0)}‖₁ < 4`, or `ϖ(z^{(0)}) < 4` on `ℝ₊^3`), whereas nonzero fixed points exist on `‖z^{(0)}‖₁ = 4` with `zeroX2Set z^{(0)} = ∅`.
  2. In Theorem 4(a) (`(γ₁ - δ₂)^2 + 4 γ₂ δ₁ = 0`), lines 1654 and 1656 transposed the two off-diagonal limits derived in the proof at lines 1769–1787: when `γ₂ ≠ 0, δ₁ = 0` (`γ₁ = δ₂`), `V^t(z^{(0)}) → (0, δ₂, δ)` (including when `x₁^{(t₀)} = 0`), whereas when `γ₂ = 0, δ₁ ≠ 0` (`γ₁ = δ₂`), `V^t(z^{(0)}) → (γ₁, 0, γ)`.
  3. In Theorem 4(b) (`(γ₁ - δ₂)^2 + 4 γ₂ δ₁ > 0`), the eigenvalues `λ₁, λ₂` satisfy `|λ₁| ≤ |λ₂|` with strict inequality `|λ₁| < |λ₂|` if and only if `γ₁ + δ₂ > 0`; when `γ₁ = δ₂ = 0` and `γ₂ δ₁ > 0`, `λ₁ = -√(γ₂ δ₁)` and `λ₂ = √(γ₂ δ₁)` have equal modulus and `V^t(z^{(0)})` can oscillate in a non-convergent period-2 orbit on `S^2`.
  4. Also in Theorem 4(b), the limit formula in terms of `u(λ₁)` requires `(γ₁ - λ₁) x₁^{(t₀)} + δ₁ x₂^{(t₀)} ≠ 0`; when `(γ₁ - λ₁) x₁^{(t₀)} + δ₁ x₂^{(t₀)} = 0` (on `S^2`, when `δ₁ = 0` and either `γ₁ < δ₂` or `x₁^{(t₀)} = 0`), `V^t(z^{(0)}) → (0, δ₂, 1 - δ₂)`.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Counterexamples.type21_fixedPt_finite_zero_locus_not_tendsto_zero` (`γ₁ = 1/5, γ₂ = 3/10, δ₁ = 1/10, δ₂ = 2/5`, fixed point `z^{(0)} = (1/2, 3/2, 2)` with `zeroX2Set z^{(0)} = ∅` and `W^[t](z^{(0)}) ↛ 0`).
  - `Counterexamples.type21_repeated_root_offDiag_normalizedOp_ne_swapped_limit` (`γ₁ = 1/4, γ₂ = 1/4, δ₁ = 0, δ₂ = 1/4`, `z^{(0)} = (0, 1/2, 1/2) ∈ S^2`, `V^[t](z^{(0)}) = (0, 1/4, 3/4) ≠ (1/4, 0, 1/2)`).
  - `Counterexamples.type21_equal_modulus_eigenvalues_normalizedOp_not_convergent` (`γ₁ = 0, γ₂ = 1/2, δ₁ = 1/2, δ₂ = 0`, `z^{(0)} = (1/4, 1/2, 1/4) ∈ S^2`, period-2 oscillation between `(1/3, 1/6, 1/2)` and `(1/6, 1/3, 1/2)`).
  - `Counterexamples.type21_distinct_eigenvalues_vanishing_ratio_denom` (`γ₁ = 1/5, γ₂ = 1/5, δ₁ = 0, δ₂ = 2/5`, `z^{(0)} = (0, 1/2, 1/2) ∈ S^2`, vanishing `u(λ₁)` denominator, `V^[t](z^{(0)}) = (0, 2/5, 3/5)`).
- **Amended statements (`RecessiveLethalFinite.lean`)**:
  - `tendsto_gonosomalOp_zero_of_l1Norm_lt_four`, `tendsto_gonosomalOp_zero_of_mem_simplex`
  - `tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_zero`
  - `tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_ne_zero`
  - `tendsto_normalizedOp_of_disc_eq_zero_gamma2_ne_zero_delta1_zero`
  - `abs_recessiveLethalEig1_lt_iff`, `tendsto_normalizedOp_of_disc_pos`, `tendsto_normalizedOp_of_disc_pos_of_denom_eq_zero`
  - `iterate_normalizedOp_of_gamma1_eq_zero_of_delta2_eq_zero`

---

### 7. Proposition 19(c): Exact Quadratic Scale Factor `Q(z)` and Step-`n ≥ 2` Normalization

- **Source location**: `main.tex`, Proposition 19(c), lines 1961–1971 (proof lines 1996–2031), `arXiv:2304.01540v1`.
- **Statement note**:
  1. For `0 ≤ μ < 1` and `η = 1`, the proof at lines 1998–2025 establishes `W_{μ,1}^n(z) = Q(z)^{2^{n-2}} z^*_{μ,1}` for every `n ≥ 2`, where `z^*_{μ,1} = (0, (3 - μ)/2, (3 - μ)/2, (1 + μ)(3 - μ)/(2(1 - μ)))` is the nonzero fixed point of Proposition 18 and `Q(z) = (2(1 - μ)^2 / (3 - μ)^2) (x₁/(2 - μ) + x₂/(3 - μ)) (x₁/(2 - μ) + 2 x₂/(3 - μ)) (y₁ + y₂)^2`. Thus `W_{μ,1}^n(z) → 0` when `|Q(z)| < 1` (which holds for all `z ∈ S^{2,2}` by `hemophiliaScaleFactor_bounds_of_mem_simplex`), `W_{μ,1}^n(z) → z^*_{μ,1}` when `|Q(z)| = 1`, and `‖W_{μ,1}^n(z)‖₁ → +∞` when `|Q(z)| > 1`; by contrast, the inequality `|x₁/(2 - μ) + x₂/(3 - μ)| |y₁ + y₂| ≤ (1 - μ)^{-2}` printed at line 1963 includes `z^*_{μ,1}` itself whenever `μ` is close to `1` (for example at `μ = 3/4`, where the left-hand side equals `9/2 ≤ 16 = (1 - 3/4)^{-2}` while `W_{3/4, 1}^n(z^*_{3/4, 1}) = z^*_{3/4, 1} ↛ 0`).
  2. Line 1971 states `V_{μ,1}^n(z) = (0, (1 - μ)/(3 - μ), (1 - μ)/(3 - μ), (1 + μ)/(3 - μ))` for `n ≥ 1`. Because `x₁^{(1)} = 0` is only reached after the first iteration when `x₁ ≠ 0`, this constant vector is attained for all `n ≥ 2` whenever `Q(z) ≠ 0` (in particular, for every `z ∈ S^{2,2}`), and at `n = 1` when `x₁ = 0`.
- **Counterexamples (`Counterexamples.lean`)**:
  - `Counterexamples.hemophilia_eta_one_fixedPt_in_subcritical_region_not_tendsto_zero` (`μ = 3/4, η = 1`, `z^*_{3/4, 1} = (0, 9/8, 9/8, 63/8)`, `|x₁/(2 - μ) + x₂/(3 - μ)| |y₁ + y₂| = 9/2 ≤ 16 = (1 - μ)^{-2}`, `W_{3/4, 1}^[n](z^*_{3/4, 1}) = z^*_{3/4, 1} ↛ 0`).
  - `Counterexamples.hemophilia_eta_one_normalizedOp_step_one_ne_asymptotic_vec` (`μ = 0, η = 1`, `z = (1/2, 0, 1/2, 0) ∈ S^{2,2}`, `V_{0,1}^[1](z) = (0, 1/2, 1/2, 0) ≠ (0, 1/3, 1/3, 1/3)`).
- **Amended statements (`HemophiliaDynamics.lean`)**:
  - `hemophiliaScaleFactor`, `iterate_gonosomalOp_hemophilia_right_one`
  - `tendsto_gonosomalOp_hemophilia_right_one_zero`, `tendsto_gonosomalOp_hemophilia_right_one_fixedPt`, `tendsto_l1Norm_gonosomalOp_hemophilia_right_one_atTop`
  - `normalizedOp_hemophilia_right_one_of_inl_zero_eq_zero`, `iterate_normalizedOp_hemophilia_right_one`, `iterate_normalizedOp_hemophilia_right_one_of_mem_interiorSimplex`

## Source & Attribution

- **Title**: *Gonosomal algebras and associated discrete-time dynamical systems*
- **Author(s)**: U. A. Rozikov, S. K. Shoyimardonov, R. Varro
- **Copyright**: Copyright © 2024 U. A. Rozikov, S. K. Shoyimardonov, R. Varro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.01540 (`arXiv:2304.01540v1` / `arXiv:2304.01540v1`); DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021; *Journal of Algebra*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable definition, lemma, proposition, theorem, remark, and biological inheritance application in Sections 2–5 of `arXiv:2304.01540v1` (`main.tex`, lines 198–2052; Section 1 is introductory prose) is formalized inside `namespace Papers.arxiv_2304_01540` and verified strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero external megatheorems, and zero open-conjecture hypotheses.

Seven statement boundary refinements — where a printed range, sign, denominator guard, or ambient domain in `arXiv:2304.01540v1` requires explicit qualification — are proved in sharp amended form alongside concrete, machine-checked counterexamples on genuine stochastic `GonosomalModel` carriers in `Papers/arxiv_2304_01540/Counterexamples.lean`, as documented in `## Formalization Notes`.

## Mathematical Overview

A `K`-algebra `A` (`char(K) ≠ 2`) is *gonosomal of type `(n, ν)`* (`0 < n`, `0 < ν`) if it admits a partitioned basis `(e_i)_{1 ≤ i ≤ n} ∪ (ẽ_p)_{1 ≤ p ≤ ν}` representing female and male genetic types such that intra-sex products vanish (`e_i e_j = 0`, `ẽ_p ẽ_q = 0`), inter-sex products commute (`e_i ẽ_p = ẽ_p e_i`), and for each parental pair `(i, p)` the inheritance coefficients `γ_{ipk}, γ̃_{ipr}` sum to `1`.

All results are stated on shared upstream algebraic, convex, topological, and dynamical carriers:

- Non-unital non-associative algebras, `NonUnitalAlgEquiv` (`≃ₙₐ[K]`), `NonAssocAlgebra.idempotents`, `IsAlternative`, `IsCommJordan`, `IsPowerAssociative`, `IsFourthPowerAssociative`, and operadic identity varieties (`SatisfiesIdentities` for `assocIdentities` and `lieOperadicIdentities`).
- Standard simplices (`Convexity.StdSimplex ℝ (Fin n ⊕ Fin ν)`), `ℓ¹`-normed finite-dimensional coordinate spaces (`PiLp 1`), and discrete-time fixed-point sets (`Function.IsFixedPt`, `Function.fixedPoints`).

## Section-to-Module Mapping

| Source section (`main.tex` lines) | Module (`Papers/arxiv_2304_01540/`) | Formalized content & key declarations |
|:--- |:--- |:--- |
| §3, lines 256–304 (Definition 1, Remark 1) | `GonosomalAlgebra.lean` | `GonosomalBasis`, `IsGonosomalAlgebra`, linear forms `femaleWeight`, `maleWeight`, `weight`, coordinate carrier `GonosomalModel`, `GonosomalBasis.equivModel` |
| §3, lines 305–507 (Propositions 1–4, Theorem 1) | `GonosomalClassification.lean` | `GonosomalBasis.ofBlockChange`, `GonosomalBasis.swap`, `IsGonosomalAlgebra.exists_algEquiv_swap`, `IsGonosomalAlgebra.type_or_swap_of_algEquiv`, `IsGonosomalAlgebra.not_jacobi`, `IsGonosomalAlgebra.disjoint_classical_classes` |
| §§2 & 4, lines 198–251, 509–694 (Propositions 5–9, Definitions 2–3) | `EvolutionOperator.lean` | `gonosomalOp` (`W(z) = (1/2) z^2`), `idempotentsEquivFixedPoints`, `algEquiv_comp_gonosomalOp`, `AreConjugateOperators`, `AreConjugateOperators.nonempty_fixedPoints_and_limitPoints_equiv`, `simplexEquivStdSimplex`, `four_le_weight_of_nonneg_isFixedPt`, `mapsTo_nonnegCone_gonosomalOp_iff`, `IsGonosomalStochasticAlgebra` |
| §4, lines 695–793 (Proposition 10) | `StochasticWeightBounds.lean` | `IsStochastic.iterate_mem_nonnegCone`, `IsStochastic.antitone_weight_iterate`, `IsStochastic.tendsto_gonosomalOp_zero_of_weight_lt_four`, `IsStochastic.weight_iterate_bounds_from_step_one`, `IsStochastic.weight_iterate_le_of_even`, `IsStochastic.weight_iterate_le_of_odd`, `IsStochastic.weight_iterate_le_of_odd_of_mem_simplex` |
| §§2 & 4, lines 795–943 (Propositions 11–14, Remark 2) | `NormalizedOperator.lean` | `extinctionSet`, `interiorSimplex`, `normalizedOp` (`V`), `IsStochastic.coord_iterate_normalizedOp_bounds`, `algEquiv_conj_normalizedOp`, `IsStochastic.iterate_mem_extinctionSet_iff_weight_succ`, `IsStochastic.exists_lt_ne_zero_mem_extinctionSet`, `IsStochastic.iterate_normalizedOp_eq`, `IsStochastic.normalizableFixedPointsEquiv` |
| §4, lines 944–1052 (Theorem 2) | `EquilibriumStability.lean` | `IsAttractiveOn`, `IsStableOn`, `IsUniformlyStableOn`, `IsAsymptoticallyStableOn`, `IsExponentiallyStableOn`, `IsProjectiveSectionThrough`, `IsStochastic.attractive_normalizedOp_of_section` through `IsStochastic.exponentiallyStable_normalizedOp_of_section` |
| §5.1, lines 1095–1183 (Propositions 15–16, Remark 3, mutation application) | `DominantLethal.lean` | `DominantLethalAlgebra`, `fixedPoints_dominantLethal_of_eq_zero_or_one`, `fixedPoints_dominantLethal_of_ne_zero_ne_one`, `iterate_gonosomalOp_dominantLethalPt`, `iterate_normalizedOp_dominantLethal_of_mem_interiorSimplex`, `remark3_dominantLethal_converse_fails`, `theorem2_witness_dominantLethal`, `gametogenesis_survival_frequencies`, `mutationRateGamma_lt_maleFreq` |
| §5.2, lines 1185–1365 & 1816–1842 (Proposition 17, X-inactivation) | `RecessiveLethalFixed.lean` | `RecessiveLethalAlgebra`, `iterate_gonosomalOp_eq_zero_of_yCoord_eq_zero`, `fixedPoints_recessiveLethal_of_det_eq_zero`, `fixedPoints_recessiveLethal_of_det_ne_zero`, `XInactivationAlgebra`, `areConjugateOperators_recessiveLethal_xInactivation`, `xInactivationFixedPointsEquiv`, `xInactivationLimitPointsEquiv` |
| §5.2, lines 1366–1482 & 1636–1638 (Lemma 1) | `RecessiveLethalZeroSet.lean` | `zeroX2Set`, `zeroX2Set_infinite_of_gamma2_eq_zero_tfae`, `zeroX2Set_infinite_of_gamma2_ne_zero_tfae`, `swapFemaleAlgEquiv` |
| §5.2, lines 1483–1638 (Theorem 3) | `RecessiveLethalInfinite.lean` | `tendsto_gonosomalOp_zero_of_gamma2_eq_zero`, `tendsto_gonosomalOp_fixedPt_of_gamma2_eq_zero`, `tendsto_l1Norm_atTop_of_gamma2_eq_zero`, `iterate_normalizedOp_of_gamma2_eq_zero_of_mem_nonnegCone`, `iterate_odd_and_even_of_gamma2_ne_zero_case1`, `iterate_of_abs_eq_inv_c1_case1`, `iterate_normalizedOp_of_gamma2_ne_zero_case1` (and Case 2 counterparts) |
| §5.2, lines 1639–1815 (Theorem 4) | `RecessiveLethalFinite.lean` | `tendsto_gonosomalOp_zero_of_l1Norm_lt_four`, `tendsto_gonosomalOp_zero_of_mem_simplex`, `tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_zero`, `tendsto_normalizedOp_of_disc_eq_zero_gamma2_zero_delta1_ne_zero`, `tendsto_normalizedOp_of_disc_eq_zero_gamma2_ne_zero_delta1_zero`, `tendsto_normalizedOp_of_disc_pos`, `tendsto_normalizedOp_of_disc_pos_of_denom_eq_zero`, `iterate_normalizedOp_of_gamma1_eq_zero_of_delta2_eq_zero` |
| §5.3, lines 1843–2052 (Propositions 18–20) | `HemophiliaDynamics.lean` | `HemophiliaAlgebra`, `fixedPoints_hemophilia_one_left`, `fixedPoints_hemophilia_one_one`, `fixedPoints_hemophilia_right_one`, `iterate_gonosomalOp_hemophilia_one_left`, `iterate_gonosomalOp_hemophilia_right_one`, `iterate_normalizedOp_hemophilia_right_one_of_mem_interiorSimplex`, `hemophiliaLyapunov`, `tendsto_gonosomalOp_hemophilia_zero` |
| Statement boundary counterexamples | `Counterexamples.lean` | 15 concrete counterexample theorems in `Papers.arxiv_2304_01540.Counterexamples` on stochastic `GonosomalModel` carriers of types `(1, 1)`, `(2, 1)`, and `(2, 2)` |
