module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Polina Alexeenko, Vasileios Charisopoulos,
   "Reducing Aggregate Electric Vehicle Battery Capacity through Sharing", arXiv:2304.10461
   (v2), https://arxiv.org/abs/2304.10461. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10461.Algorithms
public import Papers.arxiv_2304_10461.AllocationRules
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian

/-!
# Appendix Analyses: Proportional Nonconvexity and Reliability Sample Complexity

Formalization of Appendices A and C of `arXiv:2304.10461v2` (see `GaussianBenchmark.lean` for
Appendix B):
- **Appendix A** (`\label{sec:app-nonconvex}`, `appendix.tex:1-20`): Equivalence of both two-client
  proportional allocation constraints (`i = 1, 2`) to bilinear inequalities on
  `(v_1)_+ + (v_2)_+ > 0`, non-concavity of the bilinear constraint function, and non-convexity of
  the feasible region (both for single-constraint sets with `0 ≤ s` and `0 < (v_1)_+ + (v_2)_+` and
  for the `(P-S)` chance-constrained feasible set).
- **Appendix C** (`\label{sec:app-rel}`, `appendix.tex:80-129`):
  Hoeffding/Chernoff concentration for bounded `[0, 1]` empirical averages, union bound
  `2 N \exp(-m \varepsilon^2 / 4)` across `N` clients, finite-sample deviation bound for the
  worst-client empirical reliability estimator `\widehat{\alpha} = \min_{i \in [N]} S_i^m`, verbatim
  `Finset.univ.sup'` form matching `\label{eq:chernoff-samples}`, i.i.d. specialization, sufficient
  evaluation sample size `m \ge 4 \log(2N / \delta) / \varepsilon^2`, and an unconditional
  non-degenerate joint witness.

## Main declarations

- `proportional_constraint_iff_bilinear`, `proportional_constraint_iff_bilinear_snd`,
  `not_concaveOn_proportionalBilinear`, `not_convex_proportionalPositiveShortfallSet`,
  `not_convex_proportionalBilinearSet`, `not_convex_proportionalSingleConstraint_nonneg`,
  `not_convex_feasibleSet_shared_proportionalRule`:
  Appendix A nonconvexity results.
- `bernoulli_average_dev_le`, `empiricalReliability_union_bound`,
  `empiricalReliability_max_dev_le`, `empiricalReliability_max_dev_le_iid`,
  `empiricalReliability_sample_complexity`, `empiricalReliability_dev_le`,
  `empiricalReliability_prob_dev_le_delta`, `exists_nonDegenerate_empiricalReliability_witness`:
  Appendix C empirical reliability concentration and sample complexity.

## Source correspondence

- `appendix.tex:1-20`
- `appendix.tex:80-129`

## Formalization notes

None in this module; see `Papers/arxiv_2304_10461/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2304_10461

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

public section

/-! ### Appendix A: Nonconvexity of the Proportional Allocation Rule -/

/-- On the positive-shortfall locus `(v_1)_+ + (v_2)_+ > 0`, the proportional allocation
feasibility constraint `-v_1 + s (v_1)_+ / ((v_1)_+ + (v_2)_+) \ge 0` is equivalent to the
bilinear inequality `-v_1 ((v_1)_+ + (v_2)_+) + s (v_1)_+ \ge 0` (`\label{sec:app-nonconvex}`,
`appendix.tex:8-16`). -/
theorem proportional_constraint_iff_bilinear {v₁ v₂ s : ℝ}
    (hpos : 0 < max v₁ 0 + max v₂ 0) :
    0 ≤ -v₁ + s * max v₁ 0 / (max v₁ 0 + max v₂ 0) ↔
      0 ≤ -v₁ * (max v₁ 0 + max v₂ 0) + s * max v₁ 0 := by
  have hne : max v₁ 0 + max v₂ 0 ≠ 0 := hpos.ne'
  have heq : -v₁ + s * max v₁ 0 / (max v₁ 0 + max v₂ 0) =
      (-v₁ * (max v₁ 0 + max v₂ 0) + s * max v₁ 0) / (max v₁ 0 + max v₂ 0) := by field_simp
  rw [heq, div_nonneg_iff]
  refine ⟨?_, fun h1 ↦ Or.inl ⟨h1, hpos.le⟩⟩
  rintro (⟨h1, _⟩ | ⟨_, h2⟩)
  · exact h1
  · linarith

/-- Second-driver (`i = 2`) counterpart of `proportional_constraint_iff_bilinear`: on the
positive-shortfall locus `(v_1)_+ + (v_2)_+ > 0`, the proportional allocation feasibility
constraint `-v_2 + s (v_2)_+ / ((v_1)_+ + (v_2)_+) \ge 0` is equivalent to the bilinear
inequality `-v_2 ((v_1)_+ + (v_2)_+) + s (v_2)_+ \ge 0` (`\label{sec:app-nonconvex}`,
`appendix.tex:9-16`). -/
theorem proportional_constraint_iff_bilinear_snd {v₁ v₂ s : ℝ}
    (hpos : 0 < max v₁ 0 + max v₂ 0) :
    0 ≤ -v₂ + s * max v₂ 0 / (max v₁ 0 + max v₂ 0) ↔
      0 ≤ -v₂ * (max v₁ 0 + max v₂ 0) + s * max v₂ 0 := by
  simpa only [add_comm (max v₁ 0) (max v₂ 0)] using
    proportional_constraint_iff_bilinear (v₁ := v₂) (v₂ := v₁) (s := s) (by linarith)

/-- The bilinear constraint function `(v_1, v_2, s) \mapsto -v_1 ((v_1)_+ + (v_2)_+) + s (v_1)_+`
is not concave on `\mathbb{R}^3` (`\label{sec:app-nonconvex}`, `appendix.tex:15-19`). -/
theorem not_concaveOn_proportionalBilinear :
    ¬ ConcaveOn ℝ Set.univ
      (fun p : ℝ × ℝ × ℝ ↦ -p.1 * (max p.1 0 + max p.2.1 0) + p.2.2 * max p.1 0) := by
  intro hconc
  have h := hconc.2 (Set.mem_univ ((0 : ℝ), (0 : ℝ), (0 : ℝ)))
    (Set.mem_univ ((2 : ℝ), (0 : ℝ), (4 : ℝ)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
  norm_num at h

/-- The proportional allocation feasibility set on the positive-shortfall locus
`\{(v_1, v_2, s) \mid (v_1)_+ + (v_2)_+ > 0\}` is not convex: `(2, -2, 2)` and `(-2, 2, 2)` both
belong to the set, whereas their midpoint `(0, 0, 2)` violates `(v_1)_+ + (v_2)_+ > 0`
(`\label{sec:app-nonconvex}`, `appendix.tex:12-19`). -/
theorem not_convex_proportionalPositiveShortfallSet :
    ¬ Convex ℝ {p : ℝ × ℝ × ℝ |
      0 < max p.1 0 + max p.2.1 0 ∧
      0 ≤ -p.1 + p.2.2 * max p.1 0 / (max p.1 0 + max p.2.1 0) ∧
      0 ≤ -p.2.1 + p.2.2 * max p.2.1 0 / (max p.1 0 + max p.2.1 0)} := by
  intro hconv
  let S := {p : ℝ × ℝ × ℝ |
    0 < max p.1 0 + max p.2.1 0 ∧
    0 ≤ -p.1 + p.2.2 * max p.1 0 / (max p.1 0 + max p.2.1 0) ∧
    0 ≤ -p.2.1 + p.2.2 * max p.2.1 0 / (max p.1 0 + max p.2.1 0)}
  have hp₁ : ((2 : ℝ), (-2 : ℝ), (2 : ℝ)) ∈ S := by simp only [S, Set.mem_ofPred_eq]; norm_num
  have hp₂ : ((-2 : ℝ), (2 : ℝ), (2 : ℝ)) ∈ S := by simp only [S, Set.mem_ofPred_eq]; norm_num
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  norm_num at hmid

/-- Even after clearing the denominator `(v_1)_+ + (v_2)_+`, the bilinear feasible set
`\{(v_1, v_2, s) \mid -v_i((v_1)_+ + (v_2)_+) + s(v_i)_+ \ge 0,\; i = 1, 2\}` is not convex:
`(2, 0, 2)` and `(0, 0, -2)` belong to the set, whereas their midpoint `(1, 0, 0)` violates the
first inequality (`\label{sec:app-nonconvex}`, `appendix.tex:14-19`). -/
theorem not_convex_proportionalBilinearSet :
    ¬ Convex ℝ {p : ℝ × ℝ × ℝ |
      0 ≤ -p.1 * (max p.1 0 + max p.2.1 0) + p.2.2 * max p.1 0 ∧
      0 ≤ -p.2.1 * (max p.1 0 + max p.2.1 0) + p.2.2 * max p.2.1 0} := by
  intro hconv
  let S := {p : ℝ × ℝ × ℝ |
    0 ≤ -p.1 * (max p.1 0 + max p.2.1 0) + p.2.2 * max p.1 0 ∧
    0 ≤ -p.2.1 * (max p.1 0 + max p.2.1 0) + p.2.2 * max p.2.1 0}
  have hp₁ : ((2 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ S := by simp only [S, Set.mem_ofPred_eq]; norm_num
  have hp₂ : ((0 : ℝ), (0 : ℝ), (-2 : ℝ)) ∈ S := by simp only [S, Set.mem_ofPred_eq]; norm_num
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  norm_num at hmid

/-- Genuine single-constraint nonconvexity of the proportional allocation rule with nonnegative
shared capacity `0 ≤ s` and positive total shortfall `0 < (v_1)_+ + (v_2)_+` throughout: both
`(2, 0, 2)` and `(-1, 10, 0)` lie in the single-constraint set `S` (satisfying `0 ≤ s` and
`0 < (v_1)_+ + (v_2)_+`), while their midpoint `(1 / 2, 5, 1)` satisfies `0 ≤ s` and
`0 < (v_1)_+ + (v_2)_+` yet violates the first proportional constraint
(`-1 / 2 + 1 / 11 = -9 / 22 < 0`) (`\label{sec:app-nonconvex}`, `appendix.tex:8-19`). -/
theorem not_convex_proportionalSingleConstraint_nonneg :
    ¬ Convex ℝ {p : ℝ × ℝ × ℝ |
      0 ≤ p.2.2 ∧
      0 < max p.1 0 + max p.2.1 0 ∧
      0 ≤ -p.1 + p.2.2 * max p.1 0 / (max p.1 0 + max p.2.1 0)} := by
  intro hconv
  let S := {p : ℝ × ℝ × ℝ |
    0 ≤ p.2.2 ∧
    0 < max p.1 0 + max p.2.1 0 ∧
    0 ≤ -p.1 + p.2.2 * max p.1 0 / (max p.1 0 + max p.2.1 0)}
  have hp₁ : ((2 : ℝ), (0 : ℝ), (2 : ℝ)) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, max_eq_left (by norm_num : (0 : ℝ) ≤ 2), max_self]
    norm_num
  have hp₂ : ((-1 : ℝ), (10 : ℝ), (0 : ℝ)) ∈ S := by
    simp only [S, Set.mem_ofPred_eq, max_eq_right (by norm_num : (-1 : ℝ) ≤ 0),
      max_eq_left (by norm_num : (0 : ℝ) ≤ 10)]
    norm_num
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hmid
  norm_num at hmid

private lemma uniformOn_fin3_coe_finset (s : Finset (Fin 3)) :
    ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)) (s : Set (Fin 3)) =
      (s.card : ℝ≥0∞) / 3 := by
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset]
  simp

/-- The `(P-S)` chance-constrained feasible set under `proportionalRule` restricted to
nonnegative battery capacities `nonnegCapacitySet 2` is not convex (`\label{sec:app-nonconvex}`,
`appendix.tex:1-20`): for `N = 2`, `Ω = Fin 3`, `P = uniformOn Set.univ`, `α = fun _ ↦ 2 / 3`, and
`ξ = ![![3, 4, 0], ![5 / 2, 2, 2]]`, both `p₁ = (![3, 2], 0)` and `p₂ = (![1, 5 / 2], 2)` are
feasible, whereas their midpoint `(![2, 9 / 4], 1)` achieves probability `1 / 3 < 2 / 3` for
driver `0`. -/
theorem not_convex_feasibleSet_shared_proportionalRule :
    let P : Measure (Fin 3) := ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))
    let α : Fin 2 → ℝ := fun _ ↦ 2 / 3
    let ξ : Fin 2 → Fin 3 → ℝ := ![![3, 4, 0], ![5 / 2, 2, 2]]
    ¬ Convex ℝ {p : (Fin 2 → ℝ) × ℝ |
      p ∈ nonnegCapacitySet 2 ∧ IsFeasibleShared P ξ α proportionalRule p.1 p.2} := by
  intro P α ξ hconv
  let S := {p : (Fin 2 → ℝ) × ℝ |
    p ∈ nonnegCapacitySet 2 ∧ IsFeasibleShared P ξ α proportionalRule p.1 p.2}
  let p₁ : (Fin 2 → ℝ) × ℝ := (![3, 2], 0)
  let p₂ : (Fin 2 → ℝ) × ℝ := (![1, 5 / 2], 2)
  have hp₁ : p₁ ∈ S := by
    simp only [S, Set.mem_ofPred_eq, mem_nonnegCapacitySet_iff, isFeasibleShared_iff]
    refine ⟨⟨fun i ↦ ?_, by norm_num [p₁]⟩, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [p₁]
    · fin_cases i
      · have hev : {j : Fin 3 | ξ 0 j ≤ p₁.1 0 + proportionalRule p₁.1 (fun k ↦ ξ k j) p₁.2 0} =
            (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
          ext j
          fin_cases j <;>
            simp [ξ, p₁, proportionalRule_apply, totalShortfall_def, shortfall_def,
              Fin.sum_univ_two]
          norm_num
        change ENNReal.ofReal (α 0) ≤
          P {j | ξ 0 j ≤ p₁.1 0 + proportionalRule p₁.1 (fun k ↦ ξ k j) p₁.2 0}
        rw [hev, uniformOn_fin3_coe_finset]
        norm_num [α, ENNReal.ofReal_div_of_pos]
      · have hev : {j : Fin 3 | ξ 1 j ≤ p₁.1 1 + proportionalRule p₁.1 (fun k ↦ ξ k j) p₁.2 1} =
            (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
          ext j
          fin_cases j <;>
            simp [ξ, p₁, proportionalRule_apply, totalShortfall_def, shortfall_def,
              Fin.sum_univ_two]
          norm_num
        change ENNReal.ofReal (α 1) ≤
          P {j | ξ 1 j ≤ p₁.1 1 + proportionalRule p₁.1 (fun k ↦ ξ k j) p₁.2 1}
        rw [hev, uniformOn_fin3_coe_finset]
        norm_num [α, ENNReal.ofReal_div_of_pos]
  have hp₂ : p₂ ∈ S := by
    simp only [S, Set.mem_ofPred_eq, mem_nonnegCapacitySet_iff, isFeasibleShared_iff]
    refine ⟨⟨fun i ↦ ?_, by norm_num [p₂]⟩, fun i ↦ ?_⟩
    · fin_cases i <;> norm_num [p₂]
    · fin_cases i
      · have hev : {j : Fin 3 | ξ 0 j ≤ p₂.1 0 + proportionalRule p₂.1 (fun k ↦ ξ k j) p₂.2 0} =
            (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
          ext j
          fin_cases j <;>
            simp [ξ, p₂, proportionalRule_apply, totalShortfall_def, shortfall_def,
              Fin.sum_univ_two] <;> norm_num
        change ENNReal.ofReal (α 0) ≤
          P {j | ξ 0 j ≤ p₂.1 0 + proportionalRule p₂.1 (fun k ↦ ξ k j) p₂.2 0}
        rw [hev, uniformOn_fin3_coe_finset]
        norm_num [α, ENNReal.ofReal_div_of_pos]
      · have hev : {j : Fin 3 | ξ 1 j ≤ p₂.1 1 + proportionalRule p₂.1 (fun k ↦ ξ k j) p₂.2 1} =
            ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
          ext j
          fin_cases j <;>
            simp [ξ, p₂, proportionalRule_apply, totalShortfall_def, shortfall_def,
              Fin.sum_univ_two] <;> norm_num
        change ENNReal.ofReal (α 1) ≤
          P {j | ξ 1 j ≤ p₂.1 1 + proportionalRule p₂.1 (fun k ↦ ξ k j) p₂.2 1}
        rw [hev, uniformOn_fin3_coe_finset, Finset.card_univ, Fintype.card_fin]
        rw [show ((3 : ℕ) : ℝ≥0∞) / 3 = 1 from ENNReal.div_self (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_one.mpr (by norm_num [α])
  have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid1 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).1 = ![2, 9 / 4] := by
    ext i
    fin_cases i <;> simp [p₁, p₂] <;> norm_num
  have hmid2 : ((1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂).2 = 1 := by
    simp [p₁, p₂]
  have h0 := (isFeasibleShared_iff P ξ α proportionalRule _ _).mp hmid.2 0
  rw [hmid1, hmid2] at h0
  have hev0 : {j : Fin 3 | ξ 0 j ≤ (![2, 9 / 4] : Fin 2 → ℝ) 0 +
      proportionalRule ![2, 9 / 4] (fun k ↦ ξ k j) 1 0} =
      (({2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext j
    fin_cases j <;>
      simp [ξ, proportionalRule_apply, totalShortfall_def, shortfall_def,
        Fin.sum_univ_two] <;> norm_num
  rw [hev0, uniformOn_fin3_coe_finset] at h0
  have h13 : ((({2} : Finset (Fin 3)).card : ℝ≥0∞) / 3) = ENNReal.ofReal (1 / 3) := by
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [h13, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h0
  norm_num [α] at h0

/-! ### Appendix C: Empirical Reliability Sample Complexity -/

/-- Two-sided Hoeffding/Chernoff concentration bound for the empirical average of `m` independent
`[0, 1]`-valued random variables (`\label{sec:app-rel}`, `appendix.tex:112-123`). -/
theorem bernoulli_average_dev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hmeas : ∀ j, Measurable (X j))
    (hbnd : ∀ j ω, X j ω ∈ Set.Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, X j ω -
        (1 / (m : ℝ)) * ∑ j : Fin m, P[X j]|} ≤
      2 * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, div_zero, zero_mul, sub_self, abs_zero, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    by_cases hε0 : ε = 0
    · subst hε0
      simp [probReal_univ]
    · have hemp : {ω : Ω | ε ≤ 0} = ∅ := by
        ext ω; simp [not_le.mpr (lt_of_le_of_ne hε (Ne.symm hε0))]
      rw [hemp]; simp [measureReal_empty]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    let Y : Fin m → Ω → ℝ := fun j ω ↦ X j ω - ∫ x, X j x ∂P
    have hindepY : iIndepFun Y P :=
      hindep.comp (fun j z ↦ z - ∫ x, X j x ∂P) (fun _ ↦ by fun_prop)
    have hsubG_j : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        HasSubgaussianMGF (Y j) (1 / 4 : ℝ≥0) P := by
      intro j _
      have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) (hmeas j).aemeasurable
        (Filter.Eventually.of_forall (hbnd j))
      have hparam : (‖(1 : ℝ) - 0‖₊ / 2) ^ 2 = (1 / 4 : ℝ≥0) := by
        ext
        norm_num
      rwa [hparam] at h
    let cZ : ℝ≥0 :=
      ⟨(1 / (m : ℝ)) ^ 2, sq_nonneg _⟩ * ∑ _j ∈ (Finset.univ : Finset (Fin m)), (1 / 4 : ℝ≥0)
    let Z : Ω → ℝ := fun ω ↦ (1 / (m : ℝ)) * ∑ j : Fin m, Y j ω
    have hsubG_Z : HasSubgaussianMGF Z cZ P :=
      (HasSubgaussianMGF.sum_of_iIndepFun hindepY hsubG_j).const_mul (1 / (m : ℝ))
    have hparam_Z : (cZ : ℝ) = 1 / (4 * (m : ℝ)) := by
      have hsum_nn : ∑ _j ∈ (Finset.univ : Finset (Fin m)), (1 / 4 : ℝ≥0) =
          (m : ℝ≥0) * (1 / 4 : ℝ≥0) := by
        simp
      have hcZ : (cZ : ℝ) = (1 / (m : ℝ)) ^ 2 * ((m : ℝ) * (1 / 4)) := by
        dsimp only [cZ]
        rw [hsum_nn]
        rfl
      rw [hcZ]
      field_simp
    have hbound : ∀ {W : Ω → ℝ}, HasSubgaussianMGF W cZ P →
        P.real {ω | ε ≤ W ω} ≤ Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
      intro W hW
      refine (hW.measure_ge_le hε).trans (Real.exp_le_exp.mpr ?_)
      rw [hparam_Z,
        show -ε ^ 2 / (2 * (1 / (4 * (m : ℝ)))) = -2 * (m : ℝ) * ε ^ 2 by field_simp; ring]
      linarith [show 0 ≤ (m : ℝ) * ε ^ 2 by positivity]
    have hZ_eq : ∀ ω, Z ω = (1 / (m : ℝ)) * ∑ j : Fin m, X j ω -
        (1 / (m : ℝ)) * ∑ j : Fin m, P[X j] := by
      intro ω; simp only [Z, Y, Finset.sum_sub_distrib, mul_sub]
    have hunion : {ω | ε ≤ |(1 / (m : ℝ)) * ∑ j : Fin m, X j ω -
        (1 / (m : ℝ)) * ∑ j : Fin m, P[X j]|} = {ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, ← hZ_eq ω, le_abs]
    rw [hunion]
    have h1 := @hbound Z hsubG_Z
    have h2 := @hbound (fun ω ↦ -Z ω) hsubG_Z.neg
    exact (measureReal_union_le _ _).trans (by linarith)

/-- Union bound over `N` clients (`\label{eq:chernoff-samples}`, `appendix.tex:115-123`):
the probability that at least one client's empirical satisfaction deviates from its mean by at
least `\varepsilon` is bounded by `2 N \exp(-m \varepsilon^2 / 4)`. -/
theorem empiricalReliability_union_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s})
    (hindep : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ∃ i : Fin N, ε ≤
      |(1 / (m : ℝ)) * ∑ j : Fin m,
          ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
        (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} ≤
      2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
  have hunion : {ω | ∃ i : Fin N, ε ≤
      |(1 / (m : ℝ)) * ∑ j : Fin m,
          ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
        (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} =
      ⋃ i : Fin N, {ω | ε ≤
        |(1 / (m : ℝ)) * ∑ j : Fin m,
            ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
          (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} := by
    ext ω; simp
  rw [hunion]
  refine (measureReal_iUnion_fintype_le _).trans ?_
  have hterm : ∀ i : Fin N,
      P.real {ω | ε ≤
        |(1 / (m : ℝ)) * ∑ j : Fin m,
            ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
          (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} ≤
        2 * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
    intro i
    let X : Fin m → Ω → ℝ := fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω
    have hX_bnd : ∀ j ω, X j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ω ↦ by
      by_cases hω : ω ∈ {ω' | 0 ≤ g i x (ξ j ω') s} <;> simp [X, hω]
    have hX_exp : ∀ j, P[X j] = P.real {ω' | 0 ≤ g i x (ξ j ω') s} := fun j ↦
      integral_indicator_one (hmeas i j)
    simpa [X, hX_exp] using
      bernoulli_average_dev_le (hindep i) (fun j ↦ measurable_const.indicator (hmeas i j)) hX_bnd hε
  calc ∑ i : Fin N, P.real _
    _ ≤ ∑ _i : Fin N, 2 * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = 2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Sample complexity bound (`\label{sec:app-rel}`, `appendix.tex:124-128`):
if `1 \le N`, `0 < \varepsilon`, `0 < \delta`, and
`m \ge 4 \log(2N / \delta) / \varepsilon^2`, then
`2 N \exp(-m \varepsilon^2 / 4) \le \delta`. -/
theorem empiricalReliability_sample_complexity {N m : ℕ} {ε δ : ℝ}
    (hN : 1 ≤ N) (hε : 0 < ε) (hδ₀ : 0 < δ)
    (hm : (4 * Real.log (2 * (N : ℝ) / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) ≤ δ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmul : 4 * Real.log (2 * (N : ℝ) / δ) ≤ (m : ℝ) * ε ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hε)).mp hm
  have hratio_pos : 0 < 2 * (N : ℝ) / δ := by positivity
  have hexp_le : Real.exp (-(m : ℝ) * ε ^ 2 / 4) ≤ δ / (2 * (N : ℝ)) := by
    calc Real.exp (-(m : ℝ) * ε ^ 2 / 4)
      _ ≤ Real.exp (-Real.log (2 * (N : ℝ) / δ)) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 * (N : ℝ) / δ)⁻¹ := by rw [Real.exp_neg, Real.exp_log hratio_pos]
      _ = δ / (2 * (N : ℝ)) := inv_div _ _
  calc 2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4)
    _ ≤ 2 * (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = δ := mul_div_cancel₀ _ (by positivity)

private lemma clientEmpiricalSatisfaction_eq_avg_indicator {Ω : Type*} {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ) (i : Fin N) (ω : Ω) :
    clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i =
      (1 / (m : ℝ)) * ∑ j : Fin m,
        ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω := by
  rw [clientEmpiricalSatisfaction_def, one_div_mul_eq_div]
  congr 1
  have hind : ∀ j : Fin m,
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω =
        if 0 ≤ g i x (ξ j ω) s then (1 : ℝ) else 0 := fun j ↦ by
    simp [Set.indicator]
  simp only [hind, Finset.sum_boole]

private lemma abs_inf'_sub_inf'_lt_of_forall_lt {N : ℕ} [NeZero N]
    (f h : Fin N → ℝ) {ε : ℝ} (hε : ∀ i : Fin N, |f i - h i| < ε) :
    |Finset.univ.inf' Finset.univ_nonempty f - Finset.univ.inf' Finset.univ_nonempty h| < ε := by
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f
  obtain ⟨i₁, -, hi₁⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  have hle0 : Finset.univ.inf' Finset.univ_nonempty h ≤ h i₀ :=
    Finset.inf'_le h (Finset.mem_univ i₀)
  have hle1 : Finset.univ.inf' Finset.univ_nonempty f ≤ f i₁ :=
    Finset.inf'_le f (Finset.mem_univ i₁)
  have hlt0 : -ε < f i₀ - h i₀ := (abs_lt.mp (hε i₀)).1
  have hlt1 : f i₁ - h i₁ < ε := (abs_lt.mp (hε i₁)).2
  refine abs_lt.mpr ⟨?_, ?_⟩ <;> linarith

/-- Two-sided deviation bound for the worst-client empirical reliability estimator
`\widehat{\alpha} = \min_{i \in [N]} S_i^m` (`\label{eq:chernoff-samples}`, `appendix.tex:94-123`):
the probability that `empiricalReliability` deviates from the minimum across clients of the
average satisfaction probabilities by at least `\varepsilon` is at most
`2 N \exp(-m \varepsilon^2 / 4)`. -/
theorem empiricalReliability_dev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s})
    (hindep : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤
      |empiricalReliability g (fun j ↦ ξ j ω) x s -
        Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s})|} ≤
      2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
  have hsub :
      {ω | ε ≤
        |empiricalReliability g (fun j ↦ ξ j ω) x s -
          Finset.univ.inf' Finset.univ_nonempty
            (fun i ↦ (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s})|} ⊆
      {ω | ∃ i : Fin N, ε ≤
        |(1 / (m : ℝ)) * ∑ j : Fin m,
            ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
          (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    by_contra! hall
    have hall' : ∀ i : Fin N,
        |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
          (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}| < ε := fun i ↦ by
      rw [clientEmpiricalSatisfaction_eq_avg_indicator]
      exact hall i
    have hlt := abs_inf'_sub_inf'_lt_of_forall_lt
      (clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s)
      (fun i ↦ (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}) hall'
    rw [← empiricalReliability_def] at hlt
    exact not_le_of_gt hlt hω
  exact (measureReal_mono hsub).trans (empiricalReliability_union_bound g ξ x s hmeas hindep hε)

/-- Finite-sample reliability guarantee (`\label{sec:app-rel}`, `appendix.tex:115-128`):
if `0 < \varepsilon`, `0 < \delta`, and `m \ge 4 \log(2N / \delta) / \varepsilon^2`, then
the probability that `empiricalReliability` deviates from the minimum expected client satisfaction
by at least `\varepsilon` is at most `\delta`. -/
theorem empiricalReliability_prob_dev_le_delta {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s})
    (hindep : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {ε δ : ℝ} (hε : 0 < ε) (hδ₀ : 0 < δ)
    (hm : (4 * Real.log (2 * (N : ℝ) / δ)) / ε ^ 2 ≤ (m : ℝ)) :
    P.real {ω | ε ≤
      |empiricalReliability g (fun j ↦ ξ j ω) x s -
        Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s})|} ≤ δ :=
  (empiricalReliability_dev_le g ξ x s hmeas hindep hε.le).trans
    (empiricalReliability_sample_complexity NeZero.one_le hε hδ₀ hm)

private lemma integral_clientEmpiricalSatisfaction_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N m : ℕ}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s}) (i : Fin N) :
    P[fun ω ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i] =
      (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s} := by
  classical
  let f : Fin m → Ω → ℝ := fun j ω ↦
    (1 / (m : ℝ)) * ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω
  have hf_int : ∀ j : Fin m, Integrable (f j) P := fun j ↦
    ((integrable_const (1 : ℝ)).indicator (hmeas i j)).const_mul (1 / (m : ℝ))
  have hind : (fun ω ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i) =
      fun ω ↦ ∑ j : Fin m, f j ω := by
    ext ω
    rw [clientEmpiricalSatisfaction_eq_avg_indicator, Finset.mul_sum]
  have hsum_int : ∀ S : Finset (Fin m),
      Integrable (fun ω ↦ ∑ j ∈ S, f j ω) P ∧
        P[fun ω ↦ ∑ j ∈ S, f j ω] = ∑ j ∈ S, P[f j] := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨integrable_zero _ _ _, integral_zero _ _⟩
    | @insert j S hj ih =>
      simp only [Finset.sum_insert hj]
      refine ⟨(hf_int j).add ih.1, ?_⟩
      rw [integral_add (hf_int j) ih.1, ih.2]
  rw [hind, (hsum_int Finset.univ).2]
  have hterm : ∀ j : Fin m, P[f j] = (1 / (m : ℝ)) * P.real {ω' | 0 ≤ g i x (ξ j ω') s} :=
    fun j ↦ by
      simp only [f]
      rw [integral_const_mul]
      have hind1 : (fun ω ↦ ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) =
          ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator 1 := rfl
      rw [hind1, integral_indicator_one (hmeas i j)]
  simp_rw [hterm, ← Finset.mul_sum]

/-- Verbatim `Finset.univ.sup'` form of `\label{eq:chernoff-samples}` (`appendix.tex:115-123`):
`\Pr(\max_{i \in [N]} |S_i^m -
  \mathbb{E}[S_i^m]| \ge \varepsilon) \le 2 N \exp(-m \varepsilon^2 / 4)`. -/
theorem empiricalReliability_max_dev_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} [NeZero N]
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hmeas : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s})
    (hindep : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦
      |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
        P[fun ω' ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω') x s i]|)} ≤
      2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
  have heq : {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦
      |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
        P[fun ω' ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω') x s i]|)} =
      {ω | ∃ i : Fin N, ε ≤
        |(1 / (m : ℝ)) * ∑ j : Fin m,
            ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω -
          (1 / (m : ℝ)) * ∑ j : Fin m, P.real {ω' | 0 ≤ g i x (ξ j ω') s}|} := by
    ext ω
    simp_rw [integral_clientEmpiricalSatisfaction_eq g ξ x s hmeas]
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_univ, true_and,
      clientEmpiricalSatisfaction_eq_avg_indicator]
  rw [heq]
  exact empiricalReliability_union_bound g ξ x s hmeas hindep hε

/-- I.i.d. specialization of `\label{eq:chernoff-samples}` (`appendix.tex:99-123`) for `m`
independent draws distributed as `μ` on `Fin N → ℝ`, writing `\mathbb{E}[S_i^m]` as
`μ.real {d | 0 ≤ g i x d s}` when `1 ≤ m`. -/
theorem empiricalReliability_max_dev_le_iid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {μ : Measure (Fin N → ℝ)}
    (g : Fin N → (Fin N → ℝ) → (Fin N → ℝ) → ℝ → ℝ)
    (ξ : Fin m → Ω → Fin N → ℝ) (x : Fin N → ℝ) (s : ℝ)
    (hg : ∀ i, MeasurableSet {d : Fin N → ℝ | 0 ≤ g i x d s})
    (hξ_meas : ∀ j, Measurable (ξ j))
    (hindep : iIndepFun ξ P)
    (hident : ∀ j, IdentDistrib (ξ j) id P μ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ i, P[fun ω' ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω') x s i] =
      μ.real {d | 0 ≤ g i x d s}) ∧
    P.real {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin N ↦
      |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
        μ.real {d | 0 ≤ g i x d s}|)} ≤
      2 * (N : ℝ) * Real.exp (-(m : ℝ) * ε ^ 2 / 4) := by
  have hmeas_set : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s} := fun i j ↦
    (hg i).preimage (hξ_meas j)
  have hindep_ind : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    intro i
    have hcomp := hindep.comp (fun _ d ↦
        ({d' : Fin N → ℝ | 0 ≤ g i x d' s}).indicator (fun _ ↦ (1 : ℝ)) d)
      (fun _ ↦ measurable_const.indicator (hg i))
    have hfun : (fun j (ω : Ω) ↦
        ({d' : Fin N → ℝ | 0 ≤ g i x d' s}).indicator (fun _ ↦ (1 : ℝ)) (ξ j ω)) =
        fun j ω ↦ ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      funext j ω
      by_cases hmem : 0 ≤ g i x (ξ j ω) s <;> simp [Set.indicator, hmem]
    rwa [← hfun]
  have hprob_eq : ∀ i j, P.real {ω' | 0 ≤ g i x (ξ j ω') s} = μ.real {d | 0 ≤ g i x d s} := by
    intro i j
    have hmeq := (hident j).measure_mem_eq (hg i)
    have hpre1 : ξ j ⁻¹' {d : Fin N → ℝ | 0 ≤ g i x d s} = {ω' | 0 ≤ g i x (ξ j ω') s} := rfl
    have hpre2 : (id ⁻¹' {d : Fin N → ℝ | 0 ≤ g i x d s}) = {d | 0 ≤ g i x d s} := rfl
    rw [hpre1, hpre2] at hmeq
    simp only [measureReal_def, hmeq]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  have hexp_eq : ∀ i,
      P[fun ω' ↦ clientEmpiricalSatisfaction g (fun j ↦ ξ j ω') x s i] =
        μ.real {d | 0 ≤ g i x d s} := by
    intro i
    rw [integral_clientEmpiricalSatisfaction_eq g ξ x s hmeas_set i]
    simp_rw [hprob_eq i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, one_div_mul_cancel hm_ne, one_mul]
  refine ⟨hexp_eq, ?_⟩
  have hbound := empiricalReliability_max_dev_le g ξ x s hmeas_set hindep_ind hε
  simpa only [hexp_eq] using hbound

/-- Unconditional non-degenerate joint witness for Appendix C empirical reliability concentration
(`\label{sec:app-rel}`, `appendix.tex:80-129`): `N = 2` drivers,
`m = 48` i.i.d. draws from `μ = uniformOn Set.univ` on `Fin 2 → ℝ` supported on `![0, 2]` and
`![2, 0]` (two-point Fin 2 base), `g = sharedRuleConstraint proportionalRule`, `x = ![1, 1]`,
`s = 0`, `ε = 1 / 2`, `δ = 1 / 2`, satisfying `m ≥ 4 log(2 N / δ) / ε^2` and
`2 N exp(-m ε^2 / 4) ≤ δ`. -/
theorem exists_nonDegenerate_empiricalReliability_witness :
    let ν : Measure Bool := ProbabilityTheory.uniformOn (Set.univ : Set Bool)
    let μ : Measure (Fin 2 → ℝ) := ν.map fun b ↦ if b then ![0, 2] else ![2, 0]
    let P : Measure (Fin 48 → Fin 2 → ℝ) := Measure.pi fun _ ↦ μ
    let ξ : Fin 48 → (Fin 48 → Fin 2 → ℝ) → Fin 2 → ℝ := fun j ω ↦ ω j
    let g := sharedRuleConstraint (proportionalRule (ι := Fin 2))
    let x : Fin 2 → ℝ := ![1, 1]
    let s : ℝ := 0
    let ε : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    IsProbabilityMeasure P ∧
    IsProbabilityMeasure μ ∧
    (0 < ε ∧ 0 < δ ∧ δ < 1) ∧
    (4 * Real.log (2 * (2 : ℝ) / δ)) / ε ^ 2 ≤ (48 : ℝ) ∧
    (∀ i, MeasurableSet {d : Fin 2 → ℝ | 0 ≤ g i x d s}) ∧
    iIndepFun ξ P ∧
    (∀ j, IdentDistrib (ξ j) id P μ) ∧
    (∀ i, μ.real {d : Fin 2 → ℝ | 0 ≤ g i x d s} = 1 / 2) ∧
    P.real {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
      |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
        μ.real {d : Fin 2 → ℝ | 0 ≤ g i x d s}|)} ≤ δ ∧
    P.real {ω | ε ≤
      |empiricalReliability g (fun j ↦ ξ j ω) x s -
        Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ (1 / (48 : ℝ)) * ∑ j : Fin 48, P.real {ω' | 0 ≤ g i x (ξ j ω') s})|} ≤ δ := by
  intro ν μ P ξ g x s ε δ
  have hν : IsProbabilityMeasure ν :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  let φ : Bool → Fin 2 → ℝ := fun b ↦ if b then ![0, 2] else ![2, 0]
  have hφ : Measurable φ := measurable_of_finite φ
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr hν
  have hg_meas : ∀ i : Fin 2, MeasurableSet {d : Fin 2 → ℝ | 0 ≤ g i x d s} := by
    intro i
    have hgi : Measurable (fun d : Fin 2 → ℝ ↦ g i x d s) := by
      simp only [g, sharedRuleConstraint_apply, proportionalRule_apply, s, zero_mul, add_zero]
      exact measurable_const.sub (measurable_pi_apply i)
    exact measurableSet_le measurable_const hgi
  have hξ_meas : ∀ j : Fin 48, Measurable (ξ j) := fun j ↦ measurable_pi_apply j
  have hindep : iIndepFun ξ P := ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hident : ∀ j : Fin 48, IdentDistrib (ξ j) id P μ := fun j ↦
    ⟨(hξ_meas j).aemeasurable, aemeasurable_id, by
      rw [Measure.map_id]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin 48 ↦ μ) j).map_eq⟩
  have hμ_prob : ∀ i : Fin 2, μ.real {d : Fin 2 → ℝ | 0 ≤ g i x d s} = 1 / 2 := by
    intro i
    have hpre : φ ⁻¹' {d : Fin 2 → ℝ | 0 ≤ g i x d s} =
        (({decide (i = 0)} : Finset Bool) : Set Bool) := by
      ext b
      fin_cases i <;> cases b <;>
        simp [φ, g, sharedRuleConstraint_apply, proportionalRule_apply, s, x]
    have hcard : ({decide (i = 0)} : Finset Bool).card = 1 := Finset.card_singleton _
    have hν_sing : ν (({decide (i = 0)} : Finset Bool) : Set Bool) = 1 / 2 := by
      rw [ProbabilityTheory.uniformOn_univ, Measure.count_apply_finset, hcard]
      simp [Fintype.card_bool]
    rw [measureReal_def, Measure.map_apply hφ (hg_meas i), hpre, hν_sing]
    norm_num
  have hexp_two : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_three : (8 : ℝ) < Real.exp 3 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_pos (1 : ℝ)]
  have hlog8 : Real.log 8 < 3 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hexp_three
  have hm_bound : (4 * Real.log (2 * (2 : ℝ) / δ)) / ε ^ 2 ≤ (48 : ℝ) := by
    have hval : 2 * (2 : ℝ) / δ = 8 := by norm_num [δ]
    rw [hval]
    norm_num [ε]
    linarith
  have hmax :=
    (empiricalReliability_max_dev_le_iid (by decide : 1 ≤ 48) g ξ x s hg_meas hξ_meas hindep hident
      (ε := ε) (by norm_num [ε])).2
  have hmax_delta :
      P.real {ω | ε ≤ Finset.univ.sup' Finset.univ_nonempty (fun i : Fin 2 ↦
        |clientEmpiricalSatisfaction g (fun j ↦ ξ j ω) x s i -
          μ.real {d : Fin 2 → ℝ | 0 ≤ g i x d s}|)} ≤ δ :=
    hmax.trans (empiricalReliability_sample_complexity (by decide : 1 ≤ 2)
      (by norm_num [ε]) (by norm_num [δ]) hm_bound)
  have hmeas_set : ∀ i j, MeasurableSet {ω | 0 ≤ g i x (ξ j ω) s} := fun i j ↦
    (hg_meas i).preimage (hξ_meas j)
  have hindep_ind : ∀ i, iIndepFun (fun j ω ↦
      ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω) P := by
    intro i
    have hcomp := hindep.comp (fun _ d ↦
        ({d' : Fin 2 → ℝ | 0 ≤ g i x d' s}).indicator (fun _ ↦ (1 : ℝ)) d)
      (fun _ ↦ measurable_const.indicator (hg_meas i))
    have hfun : (fun j (ω : Fin 48 → Fin 2 → ℝ) ↦
        ({d' : Fin 2 → ℝ | 0 ≤ g i x d' s}).indicator (fun _ ↦ (1 : ℝ)) (ξ j ω)) =
        fun j ω ↦ ({ω' | 0 ≤ g i x (ξ j ω') s}).indicator (fun _ ↦ (1 : ℝ)) ω := by
      funext j ω
      by_cases hmem : 0 ≤ g i x (ξ j ω) s <;> simp [Set.indicator, hmem]
    rwa [← hfun]
  have hdev_delta := empiricalReliability_prob_dev_le_delta g ξ x s hmeas_set hindep_ind
    (by norm_num [ε]) (by norm_num [δ]) hm_bound
  exact ⟨inferInstance, hμ, ⟨by norm_num [ε], by norm_num [δ], by norm_num [δ]⟩, hm_bound,
    hg_meas, hindep, hident, hμ_prob, hmax_delta, hdev_delta⟩

end

end Papers.arxiv_2304_10461
