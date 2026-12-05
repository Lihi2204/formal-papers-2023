# Approximate Integer Solution Counts over Linear Arithmetic Constraints (`arXiv:2312.08776`)

Lean 4 formalization of the mathematical theory in Cunjing Ge, *"Approximate Integer Solution
Counts over Linear Arithmetic Constraints"* (`arXiv:2312.08776`). All definitions, lemmas,
theorems, and concrete non-vacuity witnesses are proved unconditionally under standard Lean axioms.

## Source & Attribution

- **Title**: *Approximate Integer Solution Counts over Linear Arithmetic Constraints*
- **Author(s)**: Cunjing Ge
- **Copyright**: Copyright © 2023 Cunjing Ge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.08776 (`arXiv:2312.08776`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, equations, lemmas, and theorems in Sections 2
and 3 of `main.tex` (`arXiv:2312.08776`), reusing canonical upstream
carriers from `Mathlib`, `TauCeti`, and `CslibFrontier` (`Cslib.Polyhedra.IsHPolytope`,
`Cslib.Polyhedra.IsPolytope`, `MeasureTheory.Measure.addHaar_image_affineEquiv`,
`ProbabilityTheory.cond`, `ProbabilityTheory.variance`, `ProbabilityTheory.iIndepFun`,
`ProbabilityTheory.meas_ge_le_variance_div_sq`, and `ProbabilityTheory.strong_law_ae_real`).
Section 4 (experimental evaluation, benchmark tables, and runtime plots) is purely empirical and
carries no mathematical theorem statements.

### Module Structure

- `Papers/arxiv_2312_08776/Defs.lean`: Section 2.1 notations and preliminaries — linear
  constraints, `≤`-system normalization over `ℤⁿ`, polytopes `P = {x ∈ ℝⁿ : A x ≤ b}` linked to
  `Cslib.Polyhedra.IsHPolytope` / `IsPolytope`, integer lattice points `P ∩ ℤⁿ`, unit cubes
  `C(x)`, half-open rounding cells, coordinatewise rounding, and Euclidean balls.
- `Papers/arxiv_2312_08776/LatticeSampling.lean`: Section 3.1 — facet-shifting optimization
  (Equation (1)), containment `C(p) ⊆ P'`, boundedness preservation of `P'`, Lemma 1
  (`lem:accept`), Theorem 1 (`lem:uniform`), Example 1, and concrete 2D triangle witnesses.
- `Papers/arxiv_2312_08776/PolytopeChain.lean`: Section 3.2 — axis-aligned bounding rectangles and
  their exact lattice-point counts, decreasing polytope chains, telescoping ratio factorization
  (Equation (2)), Theorem 2 (`O(log₂ |P₀ ∩ ℤⁿ|)` chain length), parallel-cut obstruction remark,
  sample-reuse conditional uniformity (`main.tex:778-781`), and Example 2 (`15, 8, 4`).
- `Papers/arxiv_2312_08776/DynamicStopping.lean`: Section 3.3 — variance of products of independent
  `L²` random variables (Equation (3)), Chebyshev stopping criterion (Equation (4)), group-mean
  variance and unbiased sample variance estimation, Lemma 2 (`lem:bound1`), Lemma 3 (`lem:bound2`),
  Theorem 3 (`thm:bound2`), end-to-end Bernoulli ALC `(ε, δ)`-bounds, and concrete probability-space
  non-vacuity witnesses.
- `Papers/arxiv_2312_08776.lean`: Top-level re-export umbrella.

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2312_08776.*`) | Summary |
| :--- | :--- | :--- |
| Definition 1 (`L204-207`) & `L209` | `ConstraintOp`, `LinearConstraint`, `exists_linearSystem_eq_latticePoints` | Linear constraints over `{<, ≤, >, ≥, =}` and equivalent `A x ≤ b` normalization on `ℤⁿ`. |
| Definition 2 (`L214-217`, `L219-224`) | `LinearSystem`, `LinearSystem.polytope`, `LinearSystem.isHPolytope_of_isBounded`, `LinearSystem.isPolytope_of_isBounded`, `latticePoints`, `latticeCount`, `latticePoints_finite_of_isBounded` | Bounded `n`-dimensional polytope `P = {A x ≤ b}`, Weyl–Minkowski equivalence via `Cslib.Polyhedra`, and finite lattice set `P ∩ ℤⁿ`. |
| Definition 3 (`L227-236`) | `halfSpace`, `LinearSystem.polytope_eq_iInter_halfSpace`, `unitCube`, `roundingCell`, `roundVec`, `euclideanBall`, `volume_unitCube`, `volume_roundingCell` | Half-spaces `hᵢ`, `P = ⋂ᵢ hᵢ`, unit cubes `C(x)`, rounding cells, and Euclidean balls `B(x, r)`. |
| Equation (1) (`eqn:shiftopt`, `L361-376`) & Algorithm 1 (`L378-403`) | `facetShift`, `facetShift_eq_sSup`, `LinearSystem.shiftFacets`, `LinearSystem.unitCube_subset_shiftFacets_polytope`, `LinearSystem.facetShift_minimal_of_facet_lattice_point`, `LinearSystem.isBounded_shiftFacets_polytope` | Optimal facet shifts `vᵢ = (1/2) ∑ⱼ \|Aᵢⱼ\|`, containment `C(p) ⊆ P'`, facet tightness, and boundedness of `P'`. |
| Example 1 (`L334-340`) | `exampleTriangle`, `direct_sampling_nonuniform_example`, `triangle_sampling_witness` | Non-uniform direct sampling vs. uniform shifted-polytope sampling on a 2D triangle (`\|P ∩ ℤ²\| = 10`, `det T = 6`). |
| Lemma 1 (`lem:accept`, `L431-442`) | `acceptance_prob_eq`, `acceptance_prob_real_eq`, `latticeCount_le_volume_real_shiftFacets` | Acceptance probability `\|P ∩ ℤⁿ\| / Vol(P')` under uniform Hit-and-run in `T(P')`. |
| Theorem 1 (`lem:uniform`, `L444-456`) | `pick_prob_cond_accepted_eq`, `pick_prob_cond_accepted_real_eq`, `pick_prob_cond_accepted_uniform` | Conditioned on acceptance, each `p ∈ P ∩ ℤⁿ` is picked with uniform probability `1 / \|P ∩ ℤⁿ\|`. |
| Bounding rectangle (`L518`) | `axisRectangle`, `axisRectangleLinearSystem_polytope`, `latticeCount_axisRectangle` | Axis-aligned rectangle `P₀ = Rect(P)` and exact count `∏ⱼ (⌊hiⱼ⌋ - ⌈loⱼ⌉ + 1)`. |
| Equation (2) (`eqn:subdiv`, `L463-472`) & Example 2 (`L526-534`) | `PolytopeChain`, `PolytopeChain.prod_ratios_eq`, `PolytopeChain.latticeCount_eq_prod_ratios`, `PolytopeChain.HasRatioBounds`, `exampleChain`, `exampleChain_witness` | Telescoping lattice-count factorization, `[r_min, r_max]` / `[r_min, 1)` bounds, and 2D `(15, 8, 4)` chain witness. |
| Theorem 2 (`L590-592`) & remarks (`L543-586`, `L778-781`) | `chain_length_le_logb`, `chain_length_isBigO_logb`, `ideal_subdivision_step_preserves_target`, `no_feasible_parallel_cut_example`, `uniform_cond_subset_eq_uniform` | Worst-case bound `l ≤ 1 + log₂ \|P₀ ∩ ℤⁿ\| / log₂ (1 / r_max)` (`l = O(log₂ \|P₀ ∩ ℤⁿ\|)`), parallel-cut obstruction witness, and sample-reuse uniformity invariance. |
| Equations (3)–(5) (`L609-639`) | `variance_prod_of_iIndepFun`, `relative_variance_prod_eq`, `chebyshev_rel_error_le`, `eps_delta_bound_of_variance_le`, `variance_groupMean_eq`, `integral_sampleVarOfMean_eq_variance_groupMean` | Product variance identity, Chebyshev stopping guarantee, group-mean variance `Var(Rᵢ₁)/N`, and unbiasedness `E[Vᵢ] = Var(Rᵢ)`. |
| Lemma 2 (`lem:bound1`, `L717-725`) | `empiricalRatio_mean_eq`, `empiricalRatio_variance_eq`, `empiricalRatio_tendsto_ae`, `empiricalProductRatio_tendsto_ae` | Exact mean/variance and almost-sure SLLN convergence of `rᵢ` and `r = ∏ᵢ rᵢ`. |
| Lemma 3 (`lem:bound2`, `L727-743`) | `stoppingCriterion_iff_of_scaled`, `tendsto_nat_mul_sampleVarOfMean_ae`, `approxStoppingRatio_div_exact_tendsto_ae`, `exact_relVar_le_of_approxStoppingCriterion` | Exact scale-invariance equivalence, almost-sure asymptotic ratio convergence to `1` as `N → ∞`, and quantitative perturbation stability between Equations (4) and (5). |
| Theorem 3 (`thm:bound2`, `L746-749`) | `alc_eps_delta_bound_exact`, `alc_eps_delta_bound_approx`, `approxDelta_tendsto`, `alc_bernoulli_eps_delta_bound`, `alc_bernoulli_eps_delta_bound_of_ratioBounds`, `alc_exampleChain_witness` | Exact `(ε, δ)`-bound under Equation (4), approximate `(ε, δ')`-bound under Equation (5), end-to-end Bernoulli ALC sample-complexity guarantees, and concrete probability-space witness. |

## Formalization Notes

1. **Affine volume-scaling factor (`main.tex:268`, `main.tex:429`, `arXiv:2312.08776`)**: The text
   writes `Vol(P) = Vol(T(P)) · det(T)` and divides numerator and denominator by `det(T)` in
   `main.tex:440`. For an invertible affine map `T(x) = M x + c`, Lebesgue measure scales as
   `Vol(T(P)) = |det(M)| · Vol(P)`, i.e., `Vol(P) = Vol(T(P)) / |det(M)|` (verified directly via
   `TauCeti`'s `Measure.addHaar_image_affineEquiv` and illustrated by
   `Papers.arxiv_2312_08776.affine_volume_scaling_note_example`). Because the positive Jacobian
   factor `|det(M)|` cancels between numerator and denominator, Lemma 1 (`lem:accept`) and
   Theorem 1 (`lem:uniform`) hold without modification.
2. **Algorithm 3 pseudocode typographical details (`main.tex:661`, `main.tex:663`,
   `arXiv:2312.08776`)**: Line 13 of Algorithm 3 (`main.tex:661`) prints
   `v ← ∏_{i=0}^{l-1} (vᵢ + rᵢ)² - r²` rather than `∏_{i=0}^{l-1} (vᵢ + rᵢ²) - r²` as derived in
   Equation (5) (`main.tex:638`) and Equation (6) (`main.tex:740`), and line 14 (`main.tex:663`)
   prints `while v ≤ δ · ε² · r²` whereas the accompanying prose (`main.tex:670-671`) returns when
   Equation (5) is satisfied and continues otherwise. Our `approxStoppingCriterion` follows
   Equation (5), and `Papers.arxiv_2312_08776.alg3_pseudocode_sq_typo_witness` witnesses that
   `(v + r)² ≠ v + r²` for positive `v, r`.
3. **Exact, asymptotic, and finite-sample behavior of Equations (4) and (5) (`lem:bound2`,
   `thm:bound2`, `main.tex:727-749`, `arXiv:2312.08776`)**: The paper states Lemma 3 and Theorem 3
   as approximate statements ("approximately equivalent", "approximately bounded"). At finite
   sample sizes, an empirical draw can satisfy Equation (5) even when Equation (4) fails — for
   example, when all groups observe `rᵢⱼ = 1`, giving `vᵢ = 0`
   (`Papers.arxiv_2312_08776.finite_sample_approx_stopping_gap_witness`). To capture the paper's
   arguments rigorously, Lemma 3 is formalized in three complementary ways — exact scale-invariance
   (`stoppingCriterion_iff_of_scaled`), almost-sure asymptotic equivalence of the empirical and
   exact relative-variance statistics as the number of groups `N → ∞`
   (`approxStoppingRatio_div_exact_tendsto_ae`), and quantitative stability under relative-variance
   estimation factor `K ≥ 1` (`exact_relVar_le_of_approxStoppingCriterion`) — and Theorem 3 is
   proved under Equation (4) (`alc_eps_delta_bound_exact`), under Equation (5) with explicit
   confidence degradation `δ'(K) → δ` (`alc_eps_delta_bound_approx`, `approxDelta_tendsto`), and
   end-to-end for uniform Bernoulli lattice sampling (`alc_bernoulli_eps_delta_bound`,
   `alc_bernoulli_eps_delta_bound_of_ratioBounds`).
