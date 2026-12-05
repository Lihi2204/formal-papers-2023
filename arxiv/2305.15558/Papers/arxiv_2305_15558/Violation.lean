module

/- Source paper attribution (adapted work):
   Adapted from: Ahmed Sid-Ali, Ioannis Lambadaris, Yiqiang Q. Zhao, Gennady Shaikhet,
   and Shima Kheradmand, "Online Optimization for Randomized Network Resource Allocation
   with Long-Term Constraints", arXiv:2305.15558 (v2, MedComNet2024.tex),
   https://arxiv.org/abs/2305.15558. Copyright (c) 2023-2024 the authors, retained under
   Creative Commons Attribution 4.0 International (CC BY 4.0,
   https://creativecommons.org/licenses/by/4.0/, legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the source preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_15558.Algorithm

/-!
# Dual Multiplier and Cumulative Constraint Violation Bounds

Uniform Lagrange multiplier bounds, lagged and current-slot expected cumulative constraint
violation bounds, intended-domain joint non-vacuity benchmark, and concrete network counterexample
witnesses for the online proximal saddle-point reservation algorithm.

Under bounded server costs and strict Slater feasibility with slack `η > 0`, summing the unshifted
one-slot Lyapunov drift-plus-cost inequality over windows of `ℵ + 1` consecutive active slots yields
a time-uniform `O(1)` upper bound on the dual multiplier sequence `λ_t`. Telescoping the projected
dual ascent update immediately bounds the lagged cumulative violation by `λ_{T+1} / μ`, while
comparing current-slot against lagged requests via centered simplex Cauchy–Schwarz and primal
proximal Lipschitz stability establishes both the exact `O(1)` stationary bound and the general
adversarial non-stationary bound.

## Main declarations

- Source paper and repaired threshold constants:
  `Papers.arxiv_2305_15558.paperVarrho`, `Papers.arxiv_2305_15558.paperChi`,
  `Papers.arxiv_2305_15558.paperTheta`, `Papers.arxiv_2305_15558.repairedVarrho`,
  `Papers.arxiv_2305_15558.repairedVarrho_nonneg`, `Papers.arxiv_2305_15558.repairedChiTight`,
  `Papers.arxiv_2305_15558.repairedThetaTight`, `Papers.arxiv_2305_15558.repairedChi`,
  `Papers.arxiv_2305_15558.repairedTheta`,
  `Papers.arxiv_2305_15558.repairedChiTight_le_repairedChi`,
  `Papers.arxiv_2305_15558.repairedThetaTight_le_repairedTheta`.
- Uniform dual multiplier bounds:
  `Papers.arxiv_2305_15558.saddlePointDual_le_repairedTight`,
  `Papers.arxiv_2305_15558.saddlePointDual_le_repaired`.
- Lagged and current-slot cumulative constraint violation bounds:
  `Papers.arxiv_2305_15558.laggedCumulativeViolation_le_dual_div`,
  `Papers.arxiv_2305_15558.laggedCumulativeViolation_le_repairedTight`,
  `Papers.arxiv_2305_15558.laggedCumulativeViolation_le_repaired`,
  `Papers.arxiv_2305_15558.cumulativeViolation_eq_laggedCumulativeViolation_of_stationary`,
  `Papers.arxiv_2305_15558.cumulativeViolation_le_of_stationary`,
  `Papers.arxiv_2305_15558.abs_expectedIncurredCost_sub_le_norm`,
  `Papers.arxiv_2305_15558.cumulativeViolation_sub_lagged_le`,
  `Papers.arxiv_2305_15558.cumulativeViolation_le_repairedTight`,
  `Papers.arxiv_2305_15558.cumulativeViolation_le_repaired`.
- Intended-domain joint non-vacuity and active-transfer witness:
  `Papers.arxiv_2305_15558.exists_intendedDomain_violation_benchmark`.
- Standing-assumption-compliant counterexample witnesses:
  `Papers.arxiv_2305_15558.exists_counterexample_lemma_delta_bound`,
  `Papers.arxiv_2305_15558.exists_counterexample_dual_bound_paper`,
  `Papers.arxiv_2305_15558.exists_counterexample_cumulative_violation_paper`.

## Source correspondence

Anchored to `MedComNet2024.tex` (`arXiv:2305.15558v2`):
- Section V.A, Theorem 5.1:
  `paperVarrho`, `paperChi`, `paperTheta`, `repairedVarrho`, `repairedChiTight`,
  `repairedThetaTight`, `repairedChi`, `repairedTheta`, `saddlePointDual_le_repairedTight`,
  `saddlePointDual_le_repaired`, `laggedCumulativeViolation_le_dual_div`,
  `laggedCumulativeViolation_le_repairedTight`, `laggedCumulativeViolation_le_repaired`,
  `cumulativeViolation_le_of_stationary`, `cumulativeViolation_sub_lagged_le`,
  `cumulativeViolation_le_repairedTight`, `cumulativeViolation_le_repaired`.
- Appendix B, Lemma B.1:
  `saddlePointDual_le_repairedTight`, `saddlePointDual_le_repaired`.

## Formalization Notes

Three statement discrepancies in `MedComNet2024.tex` are documented with concrete counterexamples
satisfying all standing assumptions of the paper (`∀ n, 1 ≤ m n`, strictly positive server cost
functions, `IsCostBounded`, `IsUniformlyFeasibleSet`, an interior Slater distribution `P_slater`,
`P0 ∈ stdSimplex`, and `λ_1 = 0`):
1. In Appendix A, Lemma A.2, shifting
   `expectedReservationCost` from `P^t` to `P^{t-1}` with constant `α * Θ ^ 2 / 4` does not hold
   when `|ReservationSpace m| ≥ 4`
   (`Papers.arxiv_2305_15558.exists_counterexample_lemma_delta_bound`). Evaluating the dual drift
   directly via the unshifted proximal inequality avoids any `α * Θ ^ 2` term
   (`Papers.arxiv_2305_15558.repairedThetaTight`,
   `Papers.arxiv_2305_15558.saddlePointDual_le_repairedTight`).
2. In Section V.A, Theorem 5.1 and Appendix B, Lemma B.1, writing `ϱ = μ * (2 * Θ - v)` without a
   positive-part projection allows `paperTheta < 0` when `v > 2 * Θ`, whereas `λ_t ≥ 0`
   (`Papers.arxiv_2305_15558.exists_counterexample_dual_bound_paper`), and bounding the
   telescoping simplex squared distance `(1 / (2 * α)) * ‖Q^* - P^{T-ℵ-1}‖ ^ 2` requires the
   Euclidean simplex diameter bound `‖Q - P‖ ^ 2 ≤ 2`, contributing `1 / (α * (ℵ + 1))` rather
   than `1 / (2 * α * (ℵ + 1))` (`Papers.arxiv_2305_15558.repairedVarrho`,
   `Papers.arxiv_2305_15558.repairedChi`, `Papers.arxiv_2305_15558.repairedTheta`).
3. In Section V.A, Theorem 5.1, the projected dual update telescopes the
   lagged constraint residuals `𝔼_{P^t}[C(A^t, b^{t-1})] - v` (`laggedCumulativeViolation`) rather
   than the current-slot residuals `𝔼_{P^t}[C(A^t, b^t)] - v` (`cumulativeViolation`). Under
   adversarial alternating requests in the regime `2 * Θ > v`, `cumulativeViolation` can grow
   linearly in `T` while `paperTheta * ℵ / μ` remains constant
   (`Papers.arxiv_2305_15558.exists_counterexample_cumulative_violation_paper`). Both the exact
   stationary specialization (`Papers.arxiv_2305_15558.cumulativeViolation_le_of_stationary`)
   and the general non-stationary bound
   (`Papers.arxiv_2305_15558.cumulativeViolation_le_repaired`) are established.
-/

public section

namespace Papers.arxiv_2305_15558

open Optimization
open scoped RealInnerProductSpace

section ThresholdConstants

/-- Unprojected dual one-slot increment constant `μ * (2 * Θ - v)` as written in the source
statement. -/
def paperVarrho (μ Θ v : ℝ) : ℝ :=
  μ * (2 * Θ - v)

theorem paperVarrho_def (μ Θ v : ℝ) :
    paperVarrho μ Θ v = μ * (2 * Θ - v) := by rfl

/-- Auxiliary dual bound constant `χ` as written in the source statement. -/
noncomputable def paperChi (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  (1 / (η * (ℵ : ℝ))) *
      (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + α * Θ ^ 2 / 4 + 1 / (2 * α * ((ℵ : ℝ) + 1)) + Θ) +
    paperVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ))

theorem paperChi_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    paperChi μ α Θ v η ℵ =
      (1 / (η * (ℵ : ℝ))) *
          (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + α * Θ ^ 2 / 4 + 1 / (2 * α * ((ℵ : ℝ) + 1)) + Θ) +
        paperVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ)) := by rfl

/-- Dual multiplier scale constant `max (paperVarrho μ Θ v) (paperChi μ α Θ v η ℵ)` as written in
the source statement. -/
noncomputable def paperTheta (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  max (paperVarrho μ Θ v) (paperChi μ α Θ v η ℵ)

theorem paperTheta_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    paperTheta μ α Θ v η ℵ = max (paperVarrho μ Θ v) (paperChi μ α Θ v η ℵ) := by rfl

/-- Nonnegative projected dual one-slot increment constant `μ * max 0 (2 * Θ - v)`. -/
noncomputable def repairedVarrho (μ Θ v : ℝ) : ℝ :=
  μ * max 0 (2 * Θ - v)

theorem repairedVarrho_def (μ Θ v : ℝ) :
    repairedVarrho μ Θ v = μ * max 0 (2 * Θ - v) := by rfl

/-- Nonnegativity of `repairedVarrho μ Θ v` when `0 ≤ μ`. -/
theorem repairedVarrho_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (Θ v : ℝ) :
    0 ≤ repairedVarrho μ Θ v :=
  mul_nonneg hμ (le_max_left 0 _)

/-- Tight auxiliary dual bound constant obtained from the unshifted one-slot Lyapunov drift
inequality and the Euclidean simplex squared-diameter bound `‖Q - P‖ ^ 2 ≤ 2`. -/
noncomputable def repairedChiTight (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  (1 / (η * (ℵ : ℝ))) *
      (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + 1 / (α * ((ℵ : ℝ) + 1)) + Θ) +
    repairedVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ))

theorem repairedChiTight_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    repairedChiTight μ α Θ v η ℵ =
      (1 / (η * (ℵ : ℝ))) *
          (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + 1 / (α * ((ℵ : ℝ) + 1)) + Θ) +
        repairedVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ)) := by rfl

/-- Tight dual multiplier scale constant
`max (repairedVarrho μ Θ v) (repairedChiTight μ α Θ v η ℵ)`. -/
noncomputable def repairedThetaTight (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  max (repairedVarrho μ Θ v) (repairedChiTight μ α Θ v η ℵ)

theorem repairedThetaTight_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    repairedThetaTight μ α Θ v η ℵ =
      max (repairedVarrho μ Θ v) (repairedChiTight μ α Θ v η ℵ) := by rfl

/-- Repaired auxiliary dual bound constant retaining the `α * Θ ^ 2 / 4` term alongside
`repairedVarrho` and the Euclidean simplex diameter term `1 / (α * (ℵ + 1))`. -/
noncomputable def repairedChi (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  (1 / (η * (ℵ : ℝ))) *
      (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + α * Θ ^ 2 / 4 + 1 / (α * ((ℵ : ℝ) + 1)) + Θ) +
    repairedVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ))

theorem repairedChi_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    repairedChi μ α Θ v η ℵ =
      (1 / (η * (ℵ : ℝ))) *
          (μ * (4 * Θ ^ 2 + v ^ 2) / 2 + α * Θ ^ 2 / 4 + 1 / (α * ((ℵ : ℝ) + 1)) + Θ) +
        repairedVarrho μ Θ v * ((ℵ : ℝ) + 2) / (2 * (ℵ : ℝ)) := by rfl

/-- Repaired dual multiplier scale constant
`max (repairedVarrho μ Θ v) (repairedChi μ α Θ v η ℵ)`. -/
noncomputable def repairedTheta (μ α Θ v η : ℝ) (ℵ : ℕ) : ℝ :=
  max (repairedVarrho μ Θ v) (repairedChi μ α Θ v η ℵ)

theorem repairedTheta_def (μ α Θ v η : ℝ) (ℵ : ℕ) :
    repairedTheta μ α Θ v η ℵ = max (repairedVarrho μ Θ v) (repairedChi μ α Θ v η ℵ) := by rfl

/-- For `0 ≤ α` and `0 ≤ η`, the tight constant `repairedChiTight` is bounded above by
`repairedChi`. -/
theorem repairedChiTight_le_repairedChi {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (μ Θ v : ℝ) (ℵ : ℕ) :
    repairedChiTight μ α Θ v η ℵ ≤ repairedChi μ α Θ v η ℵ := by
  rw [repairedChiTight_def, repairedChi_def]
  have hden : 0 ≤ 1 / (η * (ℵ : ℝ)) :=
    div_nonneg zero_le_one (mul_nonneg hη (Nat.cast_nonneg ℵ))
  have hquad : 0 ≤ α * Θ ^ 2 / 4 :=
    div_nonneg (mul_nonneg hα (sq_nonneg Θ)) (by norm_num)
  have hprod : 0 ≤ (1 / (η * (ℵ : ℝ))) * (α * Θ ^ 2 / 4) := mul_nonneg hden hquad
  linarith

/-- For `0 ≤ α` and `0 ≤ η`, `repairedThetaTight` is bounded above by `repairedTheta`. -/
theorem repairedThetaTight_le_repairedTheta {α η : ℝ} (hα : 0 ≤ α) (hη : 0 ≤ η)
    (μ Θ v : ℝ) (ℵ : ℕ) :
    repairedThetaTight μ α Θ v η ℵ ≤ repairedTheta μ α Θ v η ℵ :=
  max_le_max_left _ (repairedChiTight_le_repairedChi hα hη μ Θ v ℵ)

end ThresholdConstants

section DualMultiplierBounds

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ s ∈ Finset.Icc a b, (g (s - 1) - g s) = g (a - 1) - g b := by
  have hbij : ∑ s ∈ Finset.Icc a b, (g (s - 1) - g s) =
      ∑ k ∈ Finset.range (b + 1 - a), (g (a + k - 1) - g (a + k)) := by
    refine Finset.sum_bij (fun s _ ↦ s - a) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨a + k, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have has : a + (s - a) = s := by omega
      rw [has]
  rw [hbij]
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (g (a + k - 1) - g (a + k)) =
      g (a - 1) - g (a + n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hpred : a + (m + 1) - 1 = a + m := by omega
      rw [hpred]
      ring
  have hlen : b + 1 - a = (b - a) + 1 := by omega
  have hab' : a + (b - a) = b := by omega
  rw [hlen, htel (b - a), hab']

private lemma sum_range_add_one (m : ℕ) :
    ∑ j ∈ Finset.range m, ((j : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_Icc_countdown {T ℵ : ℕ} (hT : ℵ + 1 ≤ T) :
    ∑ s ∈ Finset.Icc (T - ℵ) T, ((T + 1 - s : ℕ) : ℝ) =
      ((ℵ : ℝ) + 1) * ((ℵ : ℝ) + 2) / 2 := by
  have hbij : ∑ s ∈ Finset.Icc (T - ℵ) T, ((T + 1 - s : ℕ) : ℝ) =
      ∑ j ∈ Finset.range (ℵ + 1), ((j : ℝ) + 1) := by
    refine Finset.sum_bij (fun s _ ↦ T - s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ⟨T - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      have hsub : T + 1 - s = (T - s) + 1 := by omega
      rw [hsub, Nat.cast_add, Nat.cast_one]
  rw [hbij, sum_range_add_one, Nat.cast_add, Nat.cast_one]
  ring

/-- Uniform upper bound on the Lagrange multipliers generated by the online saddle-point algorithm
with `λ_1 = 0`: under nonnegative bounded server costs, `0 ≤ v`, `0 < α`, `0 < μ`, `0 < η`,
`P0 ∈ Optimization.stdSimplex`, strict Slater feasibility, and `1 ≤ ℵ`, every active slot `t ≥ 1`
satisfies `saddlePointDual fR fV fT b v α μ P0 0 t ≤ repairedThetaTight μ α Θ v η ℵ * ℵ`. -/
theorem saddlePointDual_le_repairedTight {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (ht : 1 ≤ t) (b : ℕ → ReservationSpace m) :
    saddlePointDual fR fV fT b v α μ P0 0 t ≤
      repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) := by
  set lam := saddlePointDual fR fV fT b v α μ P0 0
  set P_seq := saddlePointDist fR fV fT b v α μ P0 0
  set θ := repairedThetaTight μ α Θ v η ℵ
  set ϱ := repairedVarrho μ Θ v
  have hϱ_nn : 0 ≤ ϱ := repairedVarrho_nonneg hμ.le Θ v
  have hϱ_le : ϱ ≤ θ := le_max_left _ _
  have hχ_le : repairedChiTight μ α Θ v η ℵ ≤ θ := le_max_right _ _
  have hℵ_pos : (0 : ℝ) < (ℵ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by omega))
  induction t using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hbase : k ≤ ℵ + 1
    · have hk_eq : 1 + (k - 1) = k := Nat.add_sub_of_le ht
      have hstep := saddlePointDual_add_le hm hB hμ.le le_rfl le_rfl b v α P0 (k - 1)
      rw [hk_eq, saddlePointDual_one, zero_add, ← repairedVarrho_def] at hstep
      have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (ℵ : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ ℵ)
      calc lam k ≤ ((k - 1 : ℕ) : ℝ) * ϱ := hstep
        _ ≤ (ℵ : ℝ) * ϱ := mul_le_mul_of_nonneg_right hk_le hϱ_nn
        _ ≤ (ℵ : ℝ) * θ := mul_le_mul_of_nonneg_left hϱ_le (Nat.cast_nonneg ℵ)
        _ = θ * (ℵ : ℝ) := mul_comm _ _
    · push Not at hbase
      set T := k - 1
      have hkT : k = T + 1 := by omega
      have hT_ge : ℵ + 1 ≤ T := by omega
      rw [hkT]
      by_cases hdrop : lam (T + 1) ≤ lam (T - ℵ)
      · exact hdrop.trans (ih (T - ℵ) (by omega) (by omega))
      · push Not at hdrop
        by_contra hcontra
        push Not at hcontra
        have hcard : ((Finset.Icc (T - ℵ) T).card : ℝ) = (ℵ : ℝ) + 1 := by
          rw [Nat.card_Icc]
          have hlen : T + 1 - (T - ℵ) = ℵ + 1 := by omega
          rw [hlen, Nat.cast_add, Nat.cast_one]
        have hslater_mem : P_slater ∈ Optimization.stdSimplex (ReservationSpace m) :=
          (isSlaterDist_iff.1 hSlater).1
        have hslot (s : ℕ) (hs : s ∈ Finset.Icc (T - ℵ) T) :
            lyapunovDrift lam s / μ + η * lam s ≤
              μ * (4 * Θ ^ 2 + v ^ 2) / 2 + Θ +
                (1 / (2 * α)) * (‖P_slater - P_seq (s - 1)‖ ^ 2 - ‖P_slater - P_seq s‖ ^ 2) := by
          have hs1 : 1 ≤ s := by rw [Finset.mem_Icc] at hs; omega
          have hdrift :=
            lyapunovDrift_div_le_unshifted hm hfV hfT hB hv hα hμ hs1 hslater_mem b P0 0
          have hB_div : driftConst μ Θ v / μ = μ * (4 * Θ ^ 2 + v ^ 2) / 2 := by
            rw [driftConst_def]
            field_simp [hμ.ne']
          have hPs_mem : P_seq s ∈ Optimization.stdSimplex (ReservationSpace m) :=
            saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ 0 s
          have hR_le : expectedReservationCost fR P_slater -
              expectedReservationCost fR (P_seq s) ≤ Θ := by
            have h1 := (expectedReservationCost_mem_Icc hfR hB hslater_mem).2
            have h2 := (expectedReservationCost_mem_Icc hfR hB hPs_mem).1
            linarith
          have hlam_nn : 0 ≤ lam s := saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 s
          have hslater_ineq :
              lam s * (expectedIncurredCost fV fT P_slater (b (s - 1)) - v) ≤ -η * lam s := by
            have h := mul_le_mul_of_nonneg_left ((isSlaterDist_iff.1 hSlater).2 (b (s - 1))) hlam_nn
            linarith
          linarith
        have hsum_ineq := Finset.sum_le_sum hslot
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div,
          Finset.sum_const, nsmul_eq_mul, hcard] at hsum_ineq
        rw [sum_lyapunovDrift_Icc lam (by omega : T - ℵ ≤ T + 1),
          sum_Icc_sub_pred (fun j ↦ ‖P_slater - P_seq j‖ ^ 2) (by omega) (by omega)] at hsum_ineq
        have hd_pos : 0 < (1 / 2 * (lam (T + 1) ^ 2 - lam (T - ℵ) ^ 2)) / μ := by
          have hlam_nn : 0 ≤ lam (T - ℵ) :=
            saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 (T - ℵ)
          have hsq : lam (T - ℵ) ^ 2 < lam (T + 1) ^ 2 := by nlinarith
          exact div_pos (by linarith) hμ
        have hdiam :
            (1 / (2 * α)) *
              (‖P_slater - P_seq (T - ℵ - 1)‖ ^ 2 - ‖P_slater - P_seq T‖ ^ 2) ≤ 1 / α := by
          have hP_init : P_seq (T - ℵ - 1) ∈ Optimization.stdSimplex (ReservationSpace m) :=
            saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ 0 (T - ℵ - 1)
          have hle2 := norm_sub_sq_le_two_of_mem_stdSimplex hslater_mem hP_init
          have hnn_T : 0 ≤ ‖P_slater - P_seq T‖ ^ 2 := sq_nonneg _
          have hdiff : ‖P_slater - P_seq (T - ℵ - 1)‖ ^ 2 - ‖P_slater - P_seq T‖ ^ 2 ≤ 2 := by
            linarith
          calc (1 / (2 * α)) * (‖P_slater - P_seq (T - ℵ - 1)‖ ^ 2 - ‖P_slater - P_seq T‖ ^ 2)
              ≤ (1 / (2 * α)) * 2 := mul_le_mul_of_nonneg_left hdiff (by positivity)
            _ = 1 / α := by field_simp [hα.ne']
        have hsum_upper :
            η * ∑ s ∈ Finset.Icc (T - ℵ) T, lam s <
              ((ℵ : ℝ) + 1) * (μ * (4 * Θ ^ 2 + v ^ 2) / 2) + ((ℵ : ℝ) + 1) * Θ + 1 / α := by
          linarith
        have hlam_lb (s : ℕ) (hs : s ∈ Finset.Icc (T - ℵ) T) :
            θ * (ℵ : ℝ) - ((T + 1 - s : ℕ) : ℝ) * ϱ ≤ lam s := by
          rw [Finset.mem_Icc] at hs
          have hs1 : 1 ≤ s := by omega
          have hadd : s + (T + 1 - s) = T + 1 := by omega
          have hup := saddlePointDual_add_le hm hB hμ.le le_rfl hs1 b v α P0 (T + 1 - s)
          rw [hadd, ← repairedVarrho_def] at hup
          linarith
        have hsum_lb :
            ((ℵ : ℝ) + 1) * (θ * (ℵ : ℝ) - ϱ * ((ℵ : ℝ) + 2) / 2) ≤
              ∑ s ∈ Finset.Icc (T - ℵ) T, lam s := by
          calc ((ℵ : ℝ) + 1) * (θ * (ℵ : ℝ) - ϱ * ((ℵ : ℝ) + 2) / 2)
              = ((ℵ : ℝ) + 1) * (θ * (ℵ : ℝ)) -
                  (((ℵ : ℝ) + 1) * ((ℵ : ℝ) + 2) / 2) * ϱ := by ring
            _ = ∑ s ∈ Finset.Icc (T - ℵ) T, (θ * (ℵ : ℝ) - ((T + 1 - s : ℕ) : ℝ) * ϱ) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
                  ← Finset.sum_mul, sum_Icc_countdown hT_ge]
            _ ≤ ∑ s ∈ Finset.Icc (T - ℵ) T, lam s := Finset.sum_le_sum hlam_lb
        have hmul_lb := mul_le_mul_of_nonneg_left hsum_lb hη.le
        have hℵ1_pos : (0 : ℝ) < (ℵ : ℝ) + 1 := by positivity
        have hscale_pos : 0 < η * (ℵ : ℝ) * ((ℵ : ℝ) + 1) := by positivity
        have hχ_expand :
            η * (ℵ : ℝ) * ((ℵ : ℝ) + 1) * repairedChiTight μ α Θ v η ℵ =
              ((ℵ : ℝ) + 1) * (μ * (4 * Θ ^ 2 + v ^ 2) / 2) + ((ℵ : ℝ) + 1) * Θ + 1 / α +
                η * ((ℵ : ℝ) + 1) * (ϱ * ((ℵ : ℝ) + 2) / 2) := by
          rw [repairedChiTight_def]
          field_simp [hη.ne', hℵ_pos.ne', hℵ1_pos.ne', hα.ne']
          ring
        have hθ_ge := mul_le_mul_of_nonneg_left hχ_le hscale_pos.le
        rw [hχ_expand] at hθ_ge
        linarith

/-- Uniform upper bound on the Lagrange multipliers in terms of `repairedTheta`: for all active
slots `t ≥ 1` and `1 ≤ ℵ`,
`saddlePointDual fR fV fT b v α μ P0 0 t ≤ repairedTheta μ α Θ v η ℵ * ℵ`. -/
theorem saddlePointDual_le_repaired {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (ht : 1 ≤ t) (b : ℕ → ReservationSpace m) :
    saddlePointDual fR fV fT b v α μ P0 0 t ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) :=
  (saddlePointDual_le_repairedTight hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ ht b).trans
    (mul_le_mul_of_nonneg_right (repairedThetaTight_le_repairedTheta hα.le hη.le μ Θ v ℵ)
      (Nat.cast_nonneg ℵ))

end DualMultiplierBounds

section CumulativeViolationBounds

/-- Unconditional telescopic bound on the lagged cumulative constraint violation for `0 < μ` and
`λ_1 = 0`: `laggedCumulativeViolation ... T ≤ saddlePointDual ... (T + 1) / μ` for every `T`. -/
theorem laggedCumulativeViolation_le_dual_div {N : ℕ} {m : Fin N → ℕ}
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α : ℝ)
    {μ : ℝ} (hμ : 0 < μ) (P0 : EuclideanSpace ℝ (ReservationSpace m)) (T : ℕ) :
    laggedCumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      saddlePointDual fR fV fT b v α μ P0 0 (T + 1) / μ := by
  have htel := add_sum_le_saddlePointDual_add fR fV fT b v α μ P0 0 le_rfl T
  rw [saddlePointDual_one, zero_add, Nat.add_comm 1 T] at htel
  have hsum :
      ∑ s ∈ Finset.range T,
          (expectedIncurredCost fV fT
            (saddlePointDist fR fV fT b v α μ P0 0 (1 + s)) (b (1 + s - 1)) - v) =
        laggedCumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T := by
    rw [laggedCumulativeViolation_def]
    refine Finset.sum_bij (fun s _ ↦ 1 + s) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_range] at hs
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro s₁ _ s₂ _ heq
      omega
    · intro t ht
      rw [Finset.mem_Icc] at ht
      exact ⟨t - 1, Finset.mem_range.2 (by omega), by omega⟩
    · intro _ _
      rfl
  rw [hsum] at htel
  exact (le_div_iff₀' hμ).2 htel

/-- Time-uniform `O(1)` upper bound on `laggedCumulativeViolation` in terms of
`repairedThetaTight`. -/
theorem laggedCumulativeViolation_le_repairedTight {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (b : ℕ → ReservationSpace m) (T : ℕ) :
    laggedCumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) / μ := by
  refine (laggedCumulativeViolation_le_dual_div fR fV fT b v α hμ P0 T).trans ?_
  exact div_le_div_of_nonneg_right
    (saddlePointDual_le_repairedTight hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ
      (Nat.le_add_left 1 T) b)
    hμ.le

/-- Time-uniform `O(1)` upper bound on `laggedCumulativeViolation` in terms of `repairedTheta`. -/
theorem laggedCumulativeViolation_le_repaired {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (b : ℕ → ReservationSpace m) (T : ℕ) :
    laggedCumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ := by
  refine (laggedCumulativeViolation_le_dual_div fR fV fT b v α hμ P0 T).trans ?_
  exact div_le_div_of_nonneg_right
    (saddlePointDual_le_repaired hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ
      (Nat.le_add_left 1 T) b)
    hμ.le

/-- When job requests are stationary over `t ∈ Icc 1 T` (`b t = b 0`), the current-slot and lagged
expected cumulative constraint violations coincide. -/
theorem cumulativeViolation_eq_laggedCumulativeViolation_of_stationary {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    {b : ℕ → ReservationSpace m} (v : ℝ) {T : ℕ}
    (hb : ∀ t ∈ Finset.Icc 1 T, b t = b 0) :
    cumulativeViolation fV fT P_seq b v T = laggedCumulativeViolation fV fT P_seq b v T := by
  rw [cumulativeViolation_def, laggedCumulativeViolation_def]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have hbt : b t = b 0 := hb t ht
  rw [Finset.mem_Icc] at ht
  by_cases ht1 : t = 1
  · subst ht1
    simp [hbt]
  · have hpred : b (t - 1) = b 0 := hb (t - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    rw [hbt, hpred]

/-- Stationary-request specialization of the cumulative constraint violation bound: when
`∀ t ∈ Finset.Icc 1 T, b t = b 0`, `cumulativeViolation` is bounded by
`repairedTheta μ α Θ v η ℵ * ℵ / μ`. -/
theorem cumulativeViolation_le_of_stationary {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)}
    {b : ℕ → ReservationSpace m} {ℵ T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (hb : ∀ t ∈ Finset.Icc 1 T, b t = b 0) :
    cumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ := by
  rw [cumulativeViolation_eq_laggedCumulativeViolation_of_stationary fV fT _ v hb]
  exact laggedCumulativeViolation_le_repaired hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ b T

/-- Centered Euclidean Cauchy–Schwarz Lipschitz bound on `expectedIncurredCost` over
`Optimization.stdSimplex`: under nonnegative violation and transfer costs and
`IsCostBounded m fR fV fT Θ`, subtracting the midpoint `Θ` exploits `∑ a, (P a - Q a) = 0` to yield
Lipschitz constant `√|ReservationSpace m| * Θ`. -/
theorem abs_expectedIncurredCost_sub_le_norm {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ : ℝ} {P Q : EuclideanSpace ℝ (ReservationSpace m)}
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m))
      (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace m))
    (b : ReservationSpace m) :
    |expectedIncurredCost fV fT P b - expectedIncurredCost fV fT Q b| ≤
      Real.sqrt (Fintype.card (ReservationSpace m)) * Θ * ‖P - Q‖ := by
  have hP_std := mem_stdSimplex_iff.1 hP
  have hQ_std := mem_stdSimplex_iff.1 hQ
  have hne : (Finset.univ : Finset (ReservationSpace m)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : ∑ a : ReservationSpace m, P a = 0 := by simp [hemp]
    linarith [hP_std.2]
  obtain ⟨a₀, _⟩ := hne
  have hΘ : 0 ≤ Θ := (abs_nonneg _).trans ((isCostBounded_iff.1 hB).1 a₀)
  let u : EuclideanSpace ℝ (ReservationSpace m) :=
    WithLp.toLp 2 fun a ↦ incurredCost fV fT a b - Θ
  have hcenter : expectedIncurredCost fV fT P b - expectedIncurredCost fV fT Q b = ⟪P - Q, u⟫ := by
    rw [← expectedIncurredCost_sub, expectedIncurredCost_def]
    simp only [u, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    have hsum_zero : ∑ a : ReservationSpace m, (P a - Q a) * Θ = 0 := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, hP_std.2, hQ_std.2, sub_self, zero_mul]
    calc ∑ a, (P a - Q a) * incurredCost fV fT a b
        = ∑ a, (incurredCost fV fT a b - Θ) * (P a - Q a) +
            ∑ a, (P a - Q a) * Θ := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, (incurredCost fV fT a b - Θ) * (P a - Q a) := by rw [hsum_zero, add_zero]
  have hu_coord (a : ReservationSpace m) : |incurredCost fV fT a b - Θ| ≤ Θ := by
    have hnn : 0 ≤ incurredCost fV fT a b := incurredCost_nonneg hfV hfT a b
    have hhi : incurredCost fV fT a b ≤ 2 * Θ :=
      (le_abs_self _).trans (abs_incurredCost_le_two_mul hB a b)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hu_norm : ‖u‖ ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ := by
    have hrhs_nn : 0 ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ := by positivity
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ a : ReservationSpace m, ‖u a‖ ^ 2
          ≤ ∑ _a : ReservationSpace m, Θ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hu_coord a) 2
        _ = (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    nlinarith [norm_nonneg u]
  rw [hcenter]
  calc |⟪P - Q, u⟫|
      ≤ ‖P - Q‖ * ‖u‖ := abs_real_inner_le_norm (P - Q) u
    _ ≤ ‖P - Q‖ * (Real.sqrt (Fintype.card (ReservationSpace m)) * Θ) :=
      mul_le_mul_of_nonneg_left hu_norm (norm_nonneg _)
    _ = Real.sqrt (Fintype.card (ReservationSpace m)) * Θ * ‖P - Q‖ := mul_comm _ _

private lemma cumulativeViolation_sub_lagged_eq {N : ℕ} {m : Fin N → ℕ}
    (fV fT : Fin N → ℤ → ℝ) (P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m))
    (b : ℕ → ReservationSpace m) (v : ℝ) {T : ℕ} (hT : 1 ≤ T) :
    cumulativeViolation fV fT P_seq b v T - laggedCumulativeViolation fV fT P_seq b v T =
      expectedIncurredCost fV fT (P_seq T) (b T) - expectedIncurredCost fV fT (P_seq 1) (b 0) +
        ∑ t ∈ Finset.Icc 1 (T - 1),
          (expectedIncurredCost fV fT (P_seq t) (b t) -
            expectedIncurredCost fV fT (P_seq (t + 1)) (b t)) := by
  have hmain : ∀ k : ℕ,
      cumulativeViolation fV fT P_seq b v (k + 1) -
          laggedCumulativeViolation fV fT P_seq b v (k + 1) =
        expectedIncurredCost fV fT (P_seq (k + 1)) (b (k + 1)) -
          expectedIncurredCost fV fT (P_seq 1) (b 0) +
          ∑ t ∈ Finset.Icc 1 k,
            (expectedIncurredCost fV fT (P_seq t) (b t) -
              expectedIncurredCost fV fT (P_seq (t + 1)) (b t)) := by
    intro k
    induction k with
    | zero =>
      simp [cumulativeViolation_def, laggedCumulativeViolation_def]
    | succ n ih =>
      have hIcc1 : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hIcc2 : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : n + 2 ∉ Finset.Icc 1 (n + 1) := by simp
      have hnot2 : n + 1 ∉ Finset.Icc 1 n := by simp
      rw [cumulativeViolation_def, laggedCumulativeViolation_def] at ih
      rw [cumulativeViolation_def, laggedCumulativeViolation_def, hIcc1,
        Finset.sum_insert hnot1, Finset.sum_insert hnot1,
        show n + 2 - 1 = n + 1 by omega, show n + 1 + 1 = n + 2 by omega]
      have hlhs :
          expectedIncurredCost fV fT (P_seq (n + 2)) (b (n + 2)) - v +
              ∑ x ∈ Finset.Icc 1 (n + 1), (expectedIncurredCost fV fT (P_seq x) (b x) - v) -
            (expectedIncurredCost fV fT (P_seq (n + 2)) (b (n + 1)) - v +
              ∑ x ∈ Finset.Icc 1 (n + 1), (expectedIncurredCost fV fT (P_seq x) (b (x - 1)) - v)) =
          (expectedIncurredCost fV fT (P_seq (n + 2)) (b (n + 2)) -
              expectedIncurredCost fV fT (P_seq (n + 2)) (b (n + 1))) +
            (∑ x ∈ Finset.Icc 1 (n + 1), (expectedIncurredCost fV fT (P_seq x) (b x) - v) -
              ∑ x ∈ Finset.Icc 1 (n + 1),
                (expectedIncurredCost fV fT (P_seq x) (b (x - 1)) - v)) := by ring
      rw [hlhs, ih, hIcc2, Finset.sum_insert hnot2, show n + 1 + 1 = n + 2 by omega]
      ring
  have hTk : T - 1 + 1 = T := Nat.sub_add_cancel hT
  simpa only [hTk, Nat.add_sub_cancel] using hmain (T - 1)

/-- Bound on the discrepancy between `cumulativeViolation` and `laggedCumulativeViolation` over
horizon `T ≥ 1` via primal proximal step stability along the dual multiplier sequence. -/
theorem cumulativeViolation_sub_lagged_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ α : ℝ} {T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hα : 0 < α) (hT : 1 ≤ T)
    (b : ℕ → ReservationSpace m) (v μ : ℝ)
    (P0 : EuclideanSpace ℝ (ReservationSpace m)) (lam1 : ℝ) :
    cumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 lam1) b v T -
        laggedCumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 lam1) b v T ≤
      2 * Θ +
        ∑ t ∈ Finset.Icc 1 (T - 1),
          α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1)) := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  set P_seq := saddlePointDist fR fV fT b v α μ P0 lam1
  set lam := saddlePointDual fR fV fT b v α μ P0 lam1
  have hmem_pos (s : ℕ) (hs : 1 ≤ s) : P_seq s ∈ Optimization.stdSimplex (ReservationSpace m) := by
    rw [show P_seq s = saddlePointDist fR fV fT b v α μ P0 lam1 s from rfl,
      saddlePointDist_eq_primalStep hs]
    exact primalStep_mem_stdSimplex hm fR fV fT b v α s _ _
  have hPT : expectedIncurredCost fV fT (P_seq T) (b T) ≤ 2 * Θ :=
    (le_abs_self _).trans (abs_expectedIncurredCost_le hB (hmem_pos T hT) (b T))
  have hP1 : 0 ≤ expectedIncurredCost fV fT (P_seq 1) (b 0) := by
    rw [expectedIncurredCost_def]
    exact Finset.sum_nonneg fun a _ ↦
      mul_nonneg ((mem_stdSimplex_iff.1 (hmem_pos 1 le_rfl)).1 a)
        (incurredCost_nonneg hfV hfT a (b 0))
  have hstep (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - 1)) :
      expectedIncurredCost fV fT (P_seq t) (b t) -
          expectedIncurredCost fV fT (P_seq (t + 1)) (b t) ≤
        α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 * (1 / 2 + lam (t + 1)) := by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have hPt := hmem_pos t ht1
    have hPt1 := hmem_pos (t + 1) (by omega)
    have hcs := (le_abs_self _).trans
      (abs_expectedIncurredCost_sub_le_norm hfV hfT hB hPt hPt1 (b t))
    rw [norm_sub_rev (P_seq t) (P_seq (t + 1))] at hcs
    have hlam_nn : 0 ≤ lam (t + 1) := by
      rw [show lam (t + 1) = saddlePointDual fR fV fT b v α μ P0 lam1 (t + 1) from rfl,
        saddlePointDual_add_one ht1]
      exact dualStep_nonneg fV fT b v μ t _ _
    have hprim : P_seq (t + 1) = primalStep fR fV fT b v α (t + 1) (P_seq t) (lam (t + 1)) :=
      saddlePointDist_succ fR fV fT b v α μ P0 lam1 t
    have hnorm : ‖P_seq (t + 1) - P_seq t‖ ≤
        α * Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam (t + 1) * Θ) := by
      rw [hprim]
      exact norm_primalStep_sub_le hm hfR hfV hfT hB hα hlam_nn hPt b v (t + 1)
    have hcard_sq : Real.sqrt (Fintype.card (ReservationSpace m)) ^ 2 =
        (Fintype.card (ReservationSpace m) : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    calc expectedIncurredCost fV fT (P_seq t) (b t) -
            expectedIncurredCost fV fT (P_seq (t + 1)) (b t)
        ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ * ‖P_seq (t + 1) - P_seq t‖ := hcs
      _ ≤ Real.sqrt (Fintype.card (ReservationSpace m)) * Θ *
            (α * Real.sqrt (Fintype.card (ReservationSpace m)) * (Θ / 2 + lam (t + 1) * Θ)) :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = α * Real.sqrt (Fintype.card (ReservationSpace m)) ^ 2 * Θ ^ 2 *
            (1 / 2 + lam (t + 1)) := by ring
      _ = α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 * (1 / 2 + lam (t + 1)) := by
          rw [hcard_sq]
  rw [cumulativeViolation_sub_lagged_eq fV fT P_seq b v hT]
  linarith [Finset.sum_le_sum hstep]

/-- General non-stationary cumulative constraint violation bound over horizon `T ≥ 1` in terms of
`repairedThetaTight`. -/
theorem cumulativeViolation_le_repairedTight {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (hT : 1 ≤ T) (b : ℕ → ReservationSpace m) :
    cumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) / μ + 2 * Θ +
        ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
          (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) := by
  have hlag := laggedCumulativeViolation_le_repairedTight
    hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ b T
  have hdiff := cumulativeViolation_sub_lagged_le hm hfR hfV hfT hB hα hT b v μ P0 0
  have hsum_le :
      ∑ t ∈ Finset.Icc 1 (T - 1),
          α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + saddlePointDual fR fV fT b v α μ P0 0 (t + 1)) ≤
        ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
          (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) := by
    have hterm (t : ℕ) (_ : t ∈ Finset.Icc 1 (T - 1)) :
        α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + saddlePointDual fR fV fT b v α μ P0 0 (t + 1)) ≤
          α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) := by
      have hdual := saddlePointDual_le_repairedTight
        hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ (Nat.le_add_left 1 t) b
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcard : ((Finset.Icc 1 (T - 1)).card : ℝ) = (T : ℝ) - 1 := by
      rw [Nat.card_Icc]
      have hc : T - 1 + 1 - 1 = T - 1 := by omega
      rw [hc, Nat.cast_sub hT, Nat.cast_one]
    calc ∑ t ∈ Finset.Icc 1 (T - 1),
            α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
              (1 / 2 + saddlePointDual fR fV fT b v α μ P0 0 (t + 1))
        ≤ ∑ _t ∈ Finset.Icc 1 (T - 1),
            α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
              (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) := Finset.sum_le_sum hterm
      _ = ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  linarith

/-- General non-stationary cumulative constraint violation bound over horizon `T ≥ 1` in terms of
`repairedTheta`. -/
theorem cumulativeViolation_le_repaired {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {Θ v α μ η : ℝ}
    {P0 P_slater : EuclideanSpace ℝ (ReservationSpace m)} {ℵ T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v)
    (hα : 0 < α) (hμ : 0 < μ) (hη : 0 < η)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (hSlater : IsSlaterDist fV fT v η P_slater)
    (hℵ : 1 ≤ ℵ) (hT : 1 ≤ T) (b : ℕ → ReservationSpace m) :
    cumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ + 2 * Θ +
        ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
          (1 / 2 + repairedTheta μ α Θ v η ℵ * (ℵ : ℝ)) := by
  have htight := cumulativeViolation_le_repairedTight
    hm hfR hfV hfT hB hv hα hμ hη hP0 hSlater hℵ hT b
  have hθ := repairedThetaTight_le_repairedTheta hα.le hη.le μ Θ v ℵ
  have hθℵ : repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) :=
    mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg ℵ)
  have hdiv : repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) / μ ≤
      repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ :=
    div_le_div_of_nonneg_right hθℵ hμ.le
  have hT_nn : 0 ≤ (T : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    linarith
  have hcoef_nn : 0 ≤ ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 := by
    positivity
  have htail :
      ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
          (1 / 2 + repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ)) ≤
        ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
          (1 / 2 + repairedTheta μ α Θ v η ℵ * (ℵ : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hcoef_nn
  linarith

end CumulativeViolationBounds

section ConcreteCounterexamples

private abbrev cap22 : Fin 2 → ℕ := fun _ ↦ 2

private lemma hm_cap22 : ∀ n, 1 ≤ cap22 n := fun _ ↦ by norm_num

private def res11 : ReservationSpace cap22 := fun _ ↦ ⟨1, le_rfl, by norm_num⟩
private def res12 : ReservationSpace cap22 :=
  fun n ↦ if n = 0 then ⟨1, le_rfl, by norm_num⟩ else ⟨2, by norm_num, le_rfl⟩
private def res21 : ReservationSpace cap22 :=
  fun n ↦ if n = 0 then ⟨2, by norm_num, le_rfl⟩ else ⟨1, le_rfl, by norm_num⟩
private def res22 : ReservationSpace cap22 := fun _ ↦ ⟨2, by norm_num, le_rfl⟩

private lemma res_ne_11_12 : res11 ≠ res12 := fun h ↦ by
  have := congrArg (fun a ↦ (a 1 : ℕ)) h; norm_num [res11, res12] at this
private lemma res_ne_11_21 : res11 ≠ res21 := fun h ↦ by
  have := congrArg (fun a ↦ (a 0 : ℕ)) h; norm_num [res11, res21] at this
private lemma res_ne_11_22 : res11 ≠ res22 := fun h ↦ by
  have := congrArg (fun a ↦ (a 0 : ℕ)) h; norm_num [res11, res22] at this
private lemma res_ne_12_21 : res12 ≠ res21 := fun h ↦ by
  have := congrArg (fun a ↦ (a 0 : ℕ)) h; norm_num [res12, res21] at this
private lemma res_ne_12_22 : res12 ≠ res22 := fun h ↦ by
  have := congrArg (fun a ↦ (a 0 : ℕ)) h; norm_num [res12, res22] at this
private lemma res_ne_21_22 : res21 ≠ res22 := fun h ↦ by
  have := congrArg (fun a ↦ (a 1 : ℕ)) h; norm_num [res21, res22] at this

private lemma reservationSpace_cap22_cases (a : ReservationSpace cap22) :
    a = res11 ∨ a = res12 ∨ a = res21 ∨ a = res22 := by
  have h0 : (a 0 : ℕ) = 1 ∨ (a 0 : ℕ) = 2 := by
    have hlo := (a 0).2.1; have hhi : (a 0 : ℕ) ≤ 2 := (a 0).2.2; omega
  have h1 : (a 1 : ℕ) = 1 ∨ (a 1 : ℕ) = 2 := by
    have hlo := (a 1).2.1; have hhi : (a 1 : ℕ) ≤ 2 := (a 1).2.2; omega
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; funext n; fin_cases n <;> exact Subtype.ext (by assumption)
  · right; left; funext n; fin_cases n <;> exact Subtype.ext (by assumption)
  · right; right; left; funext n; fin_cases n <;> exact Subtype.ext (by assumption)
  · right; right; right; funext n; fin_cases n <;> exact Subtype.ext (by assumption)

private lemma univ_cap22_eq :
    (Finset.univ : Finset (ReservationSpace cap22)) = {res11, res12, res21, res22} := by
  ext a
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  exact reservationSpace_cap22_cases a

private lemma sum_cap22 (g : ReservationSpace cap22 → ℝ) :
    ∑ a : ReservationSpace cap22, g a = g res11 + g res12 + g res21 + g res22 := by
  rw [univ_cap22_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, res_ne_11_12, res_ne_11_21, res_ne_11_22,
    res_ne_12_21, res_ne_12_22, res_ne_21_22, or_self, not_false_eq_true, Finset.sum_insert,
    Finset.sum_singleton]
  ring

private lemma erase_fin2_zero : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
private lemma erase_fin2_one : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide

private lemma const_incurredCost_cap22 {c : ℝ} :
    let fV : Fin 2 → ℤ → ℝ := fun _ _ ↦ c
    let fT : Fin 2 → ℤ → ℝ := fun _ _ ↦ c
    ∀ a b : ReservationSpace cap22,
      transferCost fV fT a b = 2 * c ∧
      violationCost fV fT a b = 2 * c ∧
      incurredCost fV fT a b = 4 * c := by
  intro fV fT a b
  have hT : transferCost fV fT a b = 2 * c := by
    rw [transferCost_def, transferCostWith_def, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [fT]; ring
  have hV : violationCost fV fT a b = 2 * c := by
    rw [violationCost_def, violationCostWith_def, Fin.sum_univ_two]; simp only [fV]; ring
  exact ⟨hT, hV, by rw [incurredCost_def, hV, hT]; ring⟩

private noncomputable def unifCap22 : EuclideanSpace ℝ (ReservationSpace cap22) :=
  WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)

private lemma unifCap22_mem_stdSimplex :
    unifCap22 ∈ Optimization.stdSimplex (ReservationSpace cap22) := by
  rw [mem_stdSimplex_iff, sum_cap22]
  exact ⟨fun _ ↦ by norm_num [unifCap22], by norm_num [unifCap22]⟩

private lemma expectedIncurredCost_const_cap22 {c : ℝ}
    {Q : EuclideanSpace ℝ (ReservationSpace cap22)}
    (hQ : Q ∈ Optimization.stdSimplex (ReservationSpace cap22)) (req : ReservationSpace cap22) :
    expectedIncurredCost (fun _ _ ↦ c) (fun _ _ ↦ c) Q req = 4 * c := by
  rw [expectedIncurredCost_def]
  calc ∑ a, Q a * incurredCost (fun _ _ ↦ c) (fun _ _ ↦ c) a req
      = ∑ a, Q a * (4 * c) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [(const_incurredCost_cap22 a req).2.2]
    _ = (∑ a, Q a) * (4 * c) := (Finset.sum_mul _ _ _).symm
    _ = 4 * c := by rw [(mem_stdSimplex_iff.1 hQ).2, one_mul]

/-- Counterexample on a two-server network (`N = 2`, `m = ![2, 2]`, `|ReservationSpace m| = 4`)
satisfying all standing assumptions with an interior Slater distribution and `λ_1 = 0`, showing
that the shifted one-slot drift-plus-cost bound with residual `α * Θ ^ 2 / 4` can fail strictly at
slot `t = 1` and `P = P^1`. -/
theorem exists_counterexample_lemma_delta_bound :
    ∃ (N : ℕ) (m : Fin N → ℕ) (fR fV fT : Fin N → ℤ → ℝ)
      (b : ℕ → ReservationSpace m) (Θ v η α μ : ℝ)
      (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater P0 P : EuclideanSpace ℝ (ReservationSpace m)) (t : ℕ),
      2 ≤ N ∧ (∀ n, 1 ≤ m n) ∧
      (∀ n x, 0 < fR n x) ∧ (∀ n x, 0 < fV n x) ∧ (∀ n x, 0 < fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧ 0 < α ∧ 0 < μ ∧
      IsCostBounded m fR fV fT Θ ∧
      IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧ (∀ a, 0 < P_slater a) ∧
      IsSlaterDist fV fT v η P_slater ∧
      P0 ∈ Optimization.stdSimplex (ReservationSpace m) ∧
      P ∈ Optimization.stdSimplex (ReservationSpace m) ∧
      1 ≤ t ∧
      driftConst μ Θ v / μ + expectedReservationCost fR P -
          expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 0 (t - 1)) +
          saddlePointDual fR fV fT b v α μ P0 0 t *
            (expectedIncurredCost fV fT P (b (t - 1)) - v) +
          (1 / (2 * α)) *
            (‖P - saddlePointDist fR fV fT b v α μ P0 0 (t - 1)‖ ^ 2 -
              ‖P - saddlePointDist fR fV fT b v α μ P0 0 t‖ ^ 2) +
          α * Θ ^ 2 / 4 <
        lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 0) t / μ := by
  let fR : Fin 2 → ℤ → ℝ := fun n x ↦
    if n = 0 then (if x ≤ 1 then 1 / 10 else 9 / 10) else 1 / 10
  let fV : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1 / 100
  let fT : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1 / 100
  let b : ℕ → ReservationSpace cap22 := fun _ ↦ res11
  let P0 : EuclideanSpace ℝ (ReservationSpace cap22) :=
    WithLp.toLp 2 fun a ↦ if (a 0 : ℕ) = 2 then 1 / 2 else 0
  let P1_target : EuclideanSpace ℝ (ReservationSpace cap22) :=
    WithLp.toLp 2 fun a ↦ if (a 0 : ℕ) = 2 then 3 / 10 else 1 / 5
  have hR_vals :
      reservationCost fR res11 = 1 / 5 ∧ reservationCost fR res12 = 1 / 5 ∧
      reservationCost fR res21 = 1 ∧ reservationCost fR res22 = 1 := by
    simp only [reservationCost_def, Fin.sum_univ_two, fR, res11, res12, res21, res22]; norm_num
  have hconst := const_incurredCost_cap22 (c := 1 / 100)
  have hP0_mem : P0 ∈ Optimization.stdSimplex (ReservationSpace cap22) := by
    rw [mem_stdSimplex_iff, sum_cap22]
    refine ⟨fun a ↦ ?_, by norm_num [P0, res11, res12, res21, res22]⟩
    rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
      norm_num [P0, res11, res12, res21, res22]
  have hP1_mem : P1_target ∈ Optimization.stdSimplex (ReservationSpace cap22) := by
    rw [mem_stdSimplex_iff, sum_cap22]
    refine ⟨fun a ↦ ?_, by norm_num [P1_target, res11, res12, res21, res22]⟩
    rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
      norm_num [P1_target, res11, res12, res21, res22]
  have hP1_eq : saddlePointDist fR fV fT b 1 (1 / 2) (1 / 100) P0 0 1 = P1_target := by
    have := nonempty_reservationSpace hm_cap22
    rw [saddlePointDist_succ, saddlePointDist_zero, saddlePointDual_one, primalStep_def]
    refine (eq_projSimplex_of_eq_max (lam := -(3 / 10)) (fun a ↦ ?_)
      (mem_stdSimplex_iff.1 hP1_mem).2).symm
    rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
      simp only [P1_target, P0, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        approxLagrangianGrad_apply, zero_mul, add_zero, hR_vals.1, hR_vals.2.1,
        hR_vals.2.2.1, hR_vals.2.2.2, res11, res12, res21, res22] <;>
      norm_num
  have hlam2 : saddlePointDual fR fV fT b 1 (1 / 2) (1 / 100) P0 0 2 = 0 := by
    rw [saddlePointDual_succ_succ, saddlePointDual_one, hP1_eq, dualStep_def,
      expectedIncurredCost_const_cap22 hP1_mem (b 0)]
    norm_num
  have hdrift_zero :
      lyapunovDrift (saddlePointDual fR fV fT b 1 (1 / 2) (1 / 100) P0 0) 1 / (1 / 100) = 0 := by
    rw [lyapunovDrift_def, hlam2, saddlePointDual_one]; norm_num
  refine ⟨2, cap22, fR, fV, fT, b, 1, 1, 9 / 10, 1 / 2, 1 / 100,
    Optimization.stdSimplex (ReservationSpace cap22), unifCap22, P0, P1_target, 1,
    le_rfl, hm_cap22, ?_, fun _ _ ↦ by norm_num [fV], fun _ _ ↦ by norm_num [fT],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, unifCap22_mem_stdSimplex, fun _ ↦ by norm_num [unifCap22], ?_,
    hP0_mem, hP1_mem, le_rfl, ?_⟩
  · intro n x; fin_cases n <;> simp only [fR] <;> split_ifs <;> norm_num
  · rw [isCostBounded_iff]
    refine ⟨fun a ↦ ?_, fun a req ↦ ?_, fun a req ↦ ?_⟩
    · rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
        norm_num [hR_vals.1, hR_vals.2.1, hR_vals.2.2.1, hR_vals.2.2.2]
    · rw [(hconst a req).1]; norm_num
    · rw [(hconst a req).2.1]; norm_num
  · rw [isUniformlyFeasibleSet_iff]
    refine ⟨Set.Subset.rfl, fun Q hQ req ↦ ?_⟩
    rw [expectedIncurredCost_const_cap22 hQ req]; norm_num
  · rw [isSlaterDist_iff]
    refine ⟨unifCap22_mem_stdSimplex, fun req ↦ ?_⟩
    rw [expectedIncurredCost_const_cap22 unifCap22_mem_stdSimplex req]; norm_num
  · rw [hdrift_zero, Nat.sub_self, saddlePointDist_zero, saddlePointDual_one, hP1_eq,
      sub_self, norm_zero, driftConst_def, expectedReservationCost_def,
      expectedReservationCost_def, sum_cap22, sum_cap22, EuclideanSpace.norm_sq_eq, sum_cap22]
    simp only [P1_target, P0, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      hR_vals.1, hR_vals.2.1, hR_vals.2.2.1, hR_vals.2.2.2, res11, res12, res21, res22]
    norm_num

/-- Counterexample on a two-server network (`N = 2`, server capacities `2`) satisfying all standing
assumptions with an interior Slater distribution and `λ_1 = 0`, showing that in the large-budget
regime `v > 2 * Θ` the unprojected constant `paperTheta μ α Θ v η ℵ * ℵ` is strictly negative and
therefore strictly smaller than `saddlePointDual fR fV fT b v α μ P0 0 1` at slot `t = 1`. -/
theorem exists_counterexample_dual_bound_paper :
    ∃ (N : ℕ) (m : Fin N → ℕ) (fR fV fT : Fin N → ℤ → ℝ)
      (b : ℕ → ReservationSpace m) (Θ v η α μ : ℝ)
      (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater P0 : EuclideanSpace ℝ (ReservationSpace m)) (ℵ : ℕ),
      2 ≤ N ∧ (∀ n, 1 ≤ m n) ∧
      (∀ n x, 0 < fR n x) ∧ (∀ n x, 0 < fV n x) ∧ (∀ n x, 0 < fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧ 0 < α ∧ 0 < μ ∧
      IsCostBounded m fR fV fT Θ ∧
      IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧ (∀ a, 0 < P_slater a) ∧
      IsSlaterDist fV fT v η P_slater ∧
      P0 ∈ Optimization.stdSimplex (ReservationSpace m) ∧
      1 ≤ ℵ ∧
      paperTheta μ α Θ v η ℵ * (ℵ : ℝ) < saddlePointDual fR fV fT b v α μ P0 0 1 := by
  let fR : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1 / 4
  let fV : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1 / 8
  let fT : Fin 2 → ℤ → ℝ := fun _ _ ↦ 1 / 8
  let b : ℕ → ReservationSpace cap22 := fun _ ↦ res11
  have hconst := const_incurredCost_cap22 (c := 1 / 8)
  refine ⟨2, cap22, fR, fV, fT, b, 1, 10, 9, 1, 1 / 100,
    Optimization.stdSimplex (ReservationSpace cap22), unifCap22, unifCap22, 10,
    le_rfl, hm_cap22,
    fun _ _ ↦ by norm_num [fR], fun _ _ ↦ by norm_num [fV], fun _ _ ↦ by norm_num [fT],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ?_, ?_, unifCap22_mem_stdSimplex, fun _ ↦ by norm_num [unifCap22], ?_,
    unifCap22_mem_stdSimplex, by decide, ?_⟩
  · rw [isCostBounded_iff]
    refine ⟨fun a ↦ ?_, fun a req ↦ ?_, fun a req ↦ ?_⟩
    · rw [reservationCost_def, Fin.sum_univ_two]; norm_num [fR]
    · rw [(hconst a req).1]; norm_num
    · rw [(hconst a req).2.1]; norm_num
  · rw [isUniformlyFeasibleSet_iff]
    refine ⟨Set.Subset.rfl, fun Q hQ req ↦ ?_⟩
    rw [expectedIncurredCost_const_cap22 hQ req]; norm_num
  · rw [isSlaterDist_iff]
    refine ⟨unifCap22_mem_stdSimplex, fun req ↦ ?_⟩
    rw [expectedIncurredCost_const_cap22 unifCap22_mem_stdSimplex req]; norm_num
  · rw [saddlePointDual_one, paperTheta_def, paperChi_def, paperVarrho_def]; norm_num

private noncomputable def fR_alt : Fin 2 → ℤ → ℝ := fun _ x ↦ if x ≤ 1 then 1 / 10 else 3 / 10
private noncomputable def fV_alt : Fin 2 → ℤ → ℝ := fun _ x ↦ if x ≤ 0 then 1 / 40 else 19 / 40
private noncomputable def fT_alt : Fin 2 → ℤ → ℝ := fun _ x ↦ if x ≤ 0 then 1 / 40 else 1 / 2

private lemma optimalTransfer_alt_eq_zero (A B : ReservationSpace cap22) :
    optimalTransfer fV_alt fT_alt A B = 0 := by
  refine optimalTransfer_eq_of_strict_min fV_alt fT_alt A B (isFeasibleTransfer_zero A B) ?_
  intro δ hδ hne
  have hdiag := (isFeasibleTransfer_iff.1 hδ).1
  rw [offlineTransferObj_eq_sum_erase fV_alt fT_alt A B (fun _ ↦ rfl),
    offlineTransferObj_eq_sum_erase fV_alt fT_alt A B hdiag,
    Fin.sum_univ_two, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one]
  simp only [Finset.sum_singleton, Pi.zero_apply, Nat.cast_zero, sub_zero]
  have hne_pair : δ 0 1 ≠ 0 ∨ δ 1 0 ≠ 0 := by
    by_contra hall; push Not at hall; apply hne
    funext n k; fin_cases n <;> fin_cases k <;> simp [hdiag, hall]
  have hterm_le (n : Fin 2) (z : ℤ) (d : ℕ) :
      fT_alt n 0 + fV_alt n z ≤ fT_alt n (d : ℤ) + fV_alt n (z - (d : ℤ)) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have hd_pos : ¬ ((d : ℤ) ≤ 0) := by omega
      simp only [fT_alt, fV_alt, le_refl, ↓reduceIte, hd_pos]; split_ifs <;> norm_num
  have hterm_lt (n : Fin 2) (z : ℤ) {d : ℕ} (hd : d ≠ 0) :
      fT_alt n 0 + fV_alt n z < fT_alt n (d : ℤ) + fV_alt n (z - (d : ℤ)) := by
    have hd_pos : ¬ ((d : ℤ) ≤ 0) := by omega
    simp only [fT_alt, fV_alt, le_refl, ↓reduceIte, hd_pos]; split_ifs <;> norm_num
  rcases hne_pair with h01 | h10
  · linarith [hterm_lt 0 ((B 0 : ℤ) - (A 0 : ℤ)) h01, hterm_le 1 ((B 1 : ℤ) - (A 1 : ℤ)) (δ 1 0)]
  · linarith [hterm_le 0 ((B 0 : ℤ) - (A 0 : ℤ)) (δ 0 1), hterm_lt 1 ((B 1 : ℤ) - (A 1 : ℤ)) h10]

private lemma incurredCost_alt_eq (A B : ReservationSpace cap22) :
    transferCost fV_alt fT_alt A B = 1 / 20 ∧
      violationCost fV_alt fT_alt A B =
        fV_alt 0 ((B 0 : ℤ) - (A 0 : ℤ)) + fV_alt 1 ((B 1 : ℤ) - (A 1 : ℤ)) ∧
      incurredCost fV_alt fT_alt A B =
        1 / 20 + fV_alt 0 ((B 0 : ℤ) - (A 0 : ℤ)) + fV_alt 1 ((B 1 : ℤ) - (A 1 : ℤ)) := by
  have hopt := optimalTransfer_alt_eq_zero A B
  have hT : transferCost fV_alt fT_alt A B = 1 / 20 := by
    rw [transferCost_def, hopt, transferCostWith_def, Fin.sum_univ_two, erase_fin2_zero,
      erase_fin2_one, Finset.sum_singleton, Finset.sum_singleton]
    norm_num [fT_alt]
  have hV : violationCost fV_alt fT_alt A B =
      fV_alt 0 ((B 0 : ℤ) - (A 0 : ℤ)) + fV_alt 1 ((B 1 : ℤ) - (A 1 : ℤ)) := by
    rw [violationCost_def, hopt, violationCostWith_def, Fin.sum_univ_two]; simp
  exact ⟨hT, hV, by rw [incurredCost_def, hV, hT]; ring⟩

private lemma alt_trajectory :
    let b : ℕ → ReservationSpace cap22 := fun k ↦ if k % 2 = 0 then res21 else res12
    let P0 : EuclideanSpace ℝ (ReservationSpace cap22) := simplexDirac res11
    ∀ k : ℕ,
      saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) =
          simplexDirac res11 ∧
        saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) = 0 ∧
        saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) =
          simplexDirac res12 ∧
        saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) = 5 := by
  intro b P0
  have hR :
      reservationCost fR_alt res11 = 1 / 5 ∧ reservationCost fR_alt res12 = 2 / 5 ∧
      reservationCost fR_alt res21 = 2 / 5 ∧ reservationCost fR_alt res22 = 3 / 5 := by
    simp only [reservationCost_def, Fin.sum_univ_two, fR_alt, res11, res12, res21, res22]; norm_num
  have hC12 :
      incurredCost fV_alt fT_alt res11 res12 = 11 / 20 ∧
      incurredCost fV_alt fT_alt res12 res12 = 1 / 10 ∧
      incurredCost fV_alt fT_alt res21 res12 = 11 / 20 ∧
      incurredCost fV_alt fT_alt res22 res12 = 1 / 10 := by
    simp only [(incurredCost_alt_eq _ _).2.2, fV_alt, res11, res12, res21, res22]; norm_num
  have hC21_11 : incurredCost fV_alt fT_alt res11 res21 = 11 / 20 := by
    rw [(incurredCost_alt_eq res11 res21).2.2]; norm_num [fV_alt, res11, res21]
  have hstep_odd (k : ℕ)
      (hP_even : saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k) ∈
        Optimization.stdSimplex (ReservationSpace cap22))
      (hlam_odd : saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) = 0) :
      saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) =
          simplexDirac res11 ∧
        saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) = 5 := by
    have hP_odd :
        saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) =
          simplexDirac res11 := by
      rw [saddlePointDist_succ, hlam_odd]
      refine primalStep_eq_simplexDirac_of_gap hP_even (by norm_num) fun a ha ↦ ?_
      rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl
      · exact absurd rfl ha
      · simp only [approxLagrangianGrad_apply, zero_mul, add_zero, hR.1, hR.2.1]; norm_num
      · simp only [approxLagrangianGrad_apply, zero_mul, add_zero, hR.1, hR.2.2.1]; norm_num
      · simp only [approxLagrangianGrad_apply, zero_mul, add_zero, hR.1, hR.2.2.2]; norm_num
    have hlam_even : saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) =
      5 := by
      rw [saddlePointDual_succ_succ, hP_odd, hlam_odd, dualStep_def]
      have hb_even : b (2 * k + 1 - 1) = res21 := by simp [b]
      rw [hb_even, expectedIncurredCost_simplexDirac, hC21_11]; norm_num
    exact ⟨hP_odd, hlam_even⟩
  have hstep_even (k : ℕ)
      (hP_odd : saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) =
        simplexDirac res11)
      (hlam_even : saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) = 5) :
      saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) =
          simplexDirac res12 ∧
        saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 3) = 0 := by
    have hb_odd : b (2 * k + 2 - 1) = res12 := by
      have hmod : (2 * k + 1) % 2 = 1 := by omega
      simp [b, hmod]
    have hP_even :
        saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 2) =
          simplexDirac res12 := by
      rw [saddlePointDist_succ, hP_odd, hlam_even]
      refine primalStep_eq_simplexDirac_of_gap (simplexDirac_mem_stdSimplex res11) (by norm_num)
        fun a ha ↦ ?_
      rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl
      · simp only [approxLagrangianGrad_apply, hb_odd, hR.1, hR.2.1, hC12.1, hC12.2.1]; norm_num
      · exact absurd rfl ha
      · simp only [approxLagrangianGrad_apply, hb_odd, hR.2.1, hR.2.2.1, hC12.2.1, hC12.2.2.1]
        norm_num
      · simp only [approxLagrangianGrad_apply, hb_odd, hR.2.1, hR.2.2.2, hC12.2.1, hC12.2.2.2]
        norm_num
    have hlam_next : saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 3) =
      0 := by
      rw [saddlePointDual_succ_succ, hP_even, hlam_even, dualStep_def, hb_odd,
        expectedIncurredCost_simplexDirac, hC12.2.1]; norm_num
    exact ⟨hP_even, hlam_next⟩
  have hmain : ∀ k : ℕ,
      saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k) ∈
          Optimization.stdSimplex (ReservationSpace cap22) ∧
        saddlePointDual fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 (2 * k + 1) = 0 := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, saddlePointDist_zero, saddlePointDual_one]
      exact ⟨simplexDirac_mem_stdSimplex res11, trivial⟩
    | succ m ih =>
      obtain ⟨hP_odd, hlam_even⟩ := hstep_odd m ih.1 ih.2
      obtain ⟨hP_even, hlam_next⟩ := hstep_even m hP_odd hlam_even
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by ring, show 2 * (m + 1) = 2 * m + 2 by ring, hP_even]
      exact ⟨simplexDirac_mem_stdSimplex res12, hlam_next⟩
  intro k
  obtain ⟨hP0_k, hlam_odd⟩ := hmain k
  obtain ⟨hP_odd, hlam_even⟩ := hstep_odd k hP0_k hlam_odd
  obtain ⟨hP_even, _⟩ := hstep_even k hP_odd hlam_even
  exact ⟨hP_odd, hlam_odd, hP_even, hlam_even⟩

/-- Counterexample on a two-server network (`N = 2`, `m = ![2, 2]`) in the regime `2 * Θ > v`
(`0 < paperVarrho μ Θ v`) satisfying all standing assumptions with an interior Slater distribution
and `λ_1 = 0`, showing that under adversarial alternating job requests `cumulativeViolation` grows
linearly as `T / 5` and therefore exceeds `paperTheta μ α Θ v η ℵ * ℵ / μ` for every `ℵ ≥ 1` at
sufficiently large horizon `T ≥ 1`. -/
theorem exists_counterexample_cumulative_violation_paper :
    ∃ (N : ℕ) (m : Fin N → ℕ) (fR fV fT : Fin N → ℤ → ℝ)
      (b : ℕ → ReservationSpace m) (Θ v η α μ : ℝ)
      (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater P0 : EuclideanSpace ℝ (ReservationSpace m)),
      2 ≤ N ∧ (∀ n, 1 ≤ m n) ∧
      (∀ n x, 0 < fR n x) ∧ (∀ n x, 0 < fV n x) ∧ (∀ n x, 0 < fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧ 0 < α ∧ 0 < μ ∧ 0 < paperVarrho μ Θ v ∧
      IsCostBounded m fR fV fT Θ ∧
      IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧ (∀ a, 0 < P_slater a) ∧
      IsSlaterDist fV fT v η P_slater ∧
      P0 ∈ Optimization.stdSimplex (ReservationSpace m) ∧
      ∀ ℵ : ℕ, 1 ≤ ℵ →
        ∃ T : ℕ, 1 ≤ T ∧
          paperTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ <
            cumulativeViolation fV fT (saddlePointDist fR fV fT b v α μ P0 0) b v T := by
  let b : ℕ → ReservationSpace cap22 := fun k ↦ if k % 2 = 0 then res21 else res12
  let P0 : EuclideanSpace ℝ (ReservationSpace cap22) := simplexDirac res11
  let P_slater : EuclideanSpace ℝ (ReservationSpace cap22) :=
    WithLp.toLp 2 fun a ↦
      if (a 0 : ℕ) = 2 ∧ (a 1 : ℕ) = 2 then 37 / 40 else 1 / 40
  let E : Set (EuclideanSpace ℝ (ReservationSpace cap22)) :=
    {P | P ∈ Optimization.stdSimplex (ReservationSpace cap22) ∧
      ∀ req, expectedIncurredCost fV_alt fT_alt P req - 7 / 20 ≤ 0}
  have hPs_mem : P_slater ∈ Optimization.stdSimplex (ReservationSpace cap22) := by
    rw [mem_stdSimplex_iff, sum_cap22]
    refine ⟨fun a ↦ ?_, by norm_num [P_slater, res11, res12, res21, res22]⟩
    rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
      norm_num [P_slater, res11, res12, res21, res22]
  have hinc_le_one (a req : ReservationSpace cap22) :
      incurredCost fV_alt fT_alt a req ≤ 1 := by
    rw [(incurredCost_alt_eq a req).2.2]
    simp only [fV_alt]
    split_ifs <;> norm_num
  have hinc_22 (req : ReservationSpace cap22) :
      incurredCost fV_alt fT_alt res22 req = 1 / 10 := by
    rw [(incurredCost_alt_eq res22 req).2.2]
    have h0 : (req 0 : ℤ) - (res22 0 : ℤ) ≤ 0 := by
      have hhi : ((req 0 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (req 0).2.2
      norm_num [res22]; omega
    have h1 : (req 1 : ℤ) - (res22 1 : ℤ) ≤ 0 := by
      have hhi : ((req 1 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (req 1).2.2
      norm_num [res22]; omega
    simp only [fV_alt, h0, h1, ↓reduceIte]
    norm_num
  have hSlater : IsSlaterDist fV_alt fT_alt (7 / 20) (1 / 10) P_slater := by
    rw [isSlaterDist_iff]
    refine ⟨hPs_mem, fun req ↦ ?_⟩
    rw [expectedIncurredCost_def, sum_cap22, hinc_22 req]
    have h11 := hinc_le_one res11 req
    have h12 := hinc_le_one res12 req
    have h21 := hinc_le_one res21 req
    simp only [P_slater, res11, res12, res21, res22]
    norm_num at *
    linarith
  have hPs_in_E : P_slater ∈ E := by
    refine ⟨hPs_mem, fun req ↦ ?_⟩
    linarith [(isSlaterDist_iff.1 hSlater).2 req]
  refine ⟨2, cap22, fR_alt, fV_alt, fT_alt, b, 1, 7 / 20, 1 / 10, 20, 25,
    E, P_slater, P0, le_rfl, hm_cap22,
    fun _ _ ↦ by simp only [fR_alt]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp only [fV_alt]; split_ifs <;> norm_num,
    fun _ _ ↦ by simp only [fT_alt]; split_ifs <;> norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [paperVarrho_def]; norm_num,
    ?_, ?_, hPs_in_E, ?_, hSlater, simplexDirac_mem_stdSimplex res11, ?_⟩
  · rw [isCostBounded_iff]
    refine ⟨fun a ↦ ?_, fun a req ↦ ?_, fun a req ↦ ?_⟩
    · rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
        · rw [reservationCost_def, Fin.sum_univ_two]
          norm_num [fR_alt, res11, res12, res21, res22]
    · rw [(incurredCost_alt_eq a req).1]; norm_num
    · rw [(incurredCost_alt_eq a req).2.1]
      simp only [fV_alt]
      split_ifs <;> norm_num
  · rw [isUniformlyFeasibleSet_iff]
    exact ⟨fun _ hP ↦ hP.1, fun _ hP req ↦ hP.2 req⟩
  · intro a
    rcases reservationSpace_cap22_cases a with rfl | rfl | rfl | rfl <;>
      norm_num [P_slater, res11, res12, res21, res22]
  · intro ℵ _hℵ
    have hslot (t : ℕ) (ht : 1 ≤ t) :
        expectedIncurredCost fV_alt fT_alt
          (saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 t) (b t) - 7 / 20 =
            1 / 5 := by
      by_cases hmod : t % 2 = 1
      · have ht_eq : t = 2 * (t / 2) + 1 := by omega
        rw [ht_eq, (alt_trajectory (t / 2)).1]
        have hb_odd : b (2 * (t / 2) + 1) = res12 := by
          have hm1 : (2 * (t / 2) + 1) % 2 = 1 := by omega
          simp [b, hm1]
        rw [hb_odd, expectedIncurredCost_simplexDirac, (incurredCost_alt_eq res11 res12).2.2]
        norm_num [fV_alt, res11, res12]
      · have ht_eq : t = 2 * ((t - 2) / 2) + 2 := by omega
        rw [ht_eq, (alt_trajectory ((t - 2) / 2)).2.2.1]
        have hb_even : b (2 * ((t - 2) / 2) + 2) = res21 := by
          have hm0 : (2 * ((t - 2) / 2) + 2) % 2 = 0 := by omega
          simp [b, hm0]
        rw [hb_even, expectedIncurredCost_simplexDirac, (incurredCost_alt_eq res12 res21).2.2]
        norm_num [fV_alt, res12, res21]
    have hcum (T : ℕ) :
        cumulativeViolation fV_alt fT_alt
          (saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0) b (7 / 20) T =
            (T : ℝ) / 5 := by
      rw [cumulativeViolation_def]
      calc ∑ t ∈ Finset.Icc 1 T,
              (expectedIncurredCost fV_alt fT_alt
                (saddlePointDist fR_alt fV_alt fT_alt b (7 / 20) 20 25 P0 0 t) (b t) - 7 / 20)
          = ∑ _t ∈ Finset.Icc 1 T, (1 / 5 : ℝ) :=
            Finset.sum_congr rfl fun t ht ↦ hslot t (Finset.mem_Icc.1 ht).1
        _ = (T : ℝ) / 5 := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
            ring
    obtain ⟨T₀, hT₀⟩ := exists_nat_gt (5 * (paperTheta 25 20 1 (7 / 20) (1 / 10) ℵ * (ℵ : ℝ) / 25))
    refine ⟨T₀ + 1, by omega, ?_⟩
    rw [hcum (T₀ + 1), Nat.cast_add, Nat.cast_one]
    linarith

end ConcreteCounterexamples

section ConcreteNetworkWitness

private def benchFR : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ) + 1
private def benchFV : Fin 2 → ℤ → ℝ := fun _ x ↦ 3 * (x.toNat : ℝ) + 1
private def benchFT : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ) + 1

private lemma isCostBounded_bench : IsCostBounded cap22 benchFR benchFV benchFT 14 := by
  have hfR : ∀ n x, 0 ≤ benchFR n x := fun _ _ ↦ by dsimp only [benchFR]; positivity
  have hfV : ∀ n x, 0 ≤ benchFV n x := fun _ _ ↦ by dsimp only [benchFV]; positivity
  have hfT : ∀ n x, 0 ≤ benchFT n x := fun _ _ ↦ by dsimp only [benchFT]; positivity
  have hreq (req : ReservationSpace cap22) (n : Fin 2) : ((req n : ℕ) : ℝ) ≤ 2 :=
    Nat.cast_le.2 (req n).2.2
  refine isCostBounded_iff.2 ⟨fun a ↦ ?_, fun a req ↦ ?_, fun a req ↦ ?_⟩
  · rw [abs_of_nonneg (reservationCost_nonneg hfR a), reservationCost_def, Fin.sum_univ_two]
    simp only [benchFR, Int.toNat_natCast]
    linarith [hreq a 0, hreq a 1]
  · rw [abs_of_nonneg (transferCost_nonneg benchFV hfT a req), transferCost_def,
      transferCostWith_def, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one,
      Finset.sum_singleton, Finset.sum_singleton]
    simp only [benchFT, Int.toNat_natCast]
    have hcap := (isFeasibleTransfer_iff.1 (optimalTransfer_isFeasible benchFV benchFT a req)).2
    have htr (n k : Fin 2) (hnk : n ≠ k) : (optimalTransfer benchFV benchFT a req n k : ℝ) ≤ 2 :=
      Nat.cast_le.2 ((hcap n k hnk).trans ((min_le_left _ _).trans
        (Int.toNat_le.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (req n).2.2)))))
    linarith [htr 0 1 (by decide), htr 1 0 (by decide)]
  · rw [abs_of_nonneg (violationCost_nonneg hfV benchFT a req), violationCost_def,
      violationCostWith_def, Fin.sum_univ_two]
    simp only [benchFV]
    have hv_n (n : Fin 2) :
        ((((req n : ℤ) - (a n : ℤ) -
          ∑ k : Fin 2, (optimalTransfer benchFV benchFT a req n k : ℤ)).toNat : ℕ) : ℝ) ≤ 2 :=
      Nat.cast_le.2 (Int.toNat_le.2 ((sub_le_self _
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)).trans
        ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (req n).2.2))))
    linarith [hv_n 0, hv_n 1]

private lemma incurredCost_bench_bounds (a req : ReservationSpace cap22) :
    incurredCost benchFV benchFT res22 req ≤ 4 ∧ incurredCost benchFV benchFT a req ≤ 10 := by
  refine ⟨?_, ?_⟩
  · have hle0 := incurredCost_le_of_isFeasibleTransfer benchFV benchFT res22 req
      (isFeasibleTransfer_zero res22 req)
    have hobj0 : offlineTransferObj benchFV benchFT res22 req 0 = 4 := by
      rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
        Fin.sum_univ_two, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one]
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero,
        Finset.sum_singleton, res22, benchFT, benchFV, Int.toNat_zero, Nat.cast_ofNat]
      have hb0 : (req 0 : ℤ) - 2 ≤ 0 := by have h := (req 0).2.2; change (req 0 : ℕ) ≤ 2 at h; omega
      have hb1 : (req 1 : ℤ) - 2 ≤ 0 := by have h := (req 1).2.2; change (req 1 : ℕ) ≤ 2 at h; omega
      rw [Int.toNat_of_nonpos hb0, Int.toNat_of_nonpos hb1]; norm_num
    linarith
  · have hle0 := incurredCost_le_of_isFeasibleTransfer benchFV benchFT a req
      (isFeasibleTransfer_zero a req)
    have hobj0 : offlineTransferObj benchFV benchFT a req 0 ≤ 10 := by
      rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
        Fin.sum_univ_two, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one]
      simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero,
        Finset.sum_singleton, benchFT, benchFV, Int.toNat_zero]
      have hd (n : Fin 2) : ((((req n : ℤ) - (a n : ℤ)).toNat : ℕ) : ℝ) ≤ 1 := by
        have hnat : (req n : ℕ) ≤ 1 + (a n : ℕ) := by
          have h1 : (req n : ℕ) ≤ 2 := (req n).2.2
          have h2 : 1 ≤ (a n : ℕ) := (a n).2.1
          omega
        simpa only [Nat.cast_one] using (Nat.cast_le (α := ℝ)).2 (Int.toNat_le.2
          ((sub_le_iff_le_add.2 (by exact_mod_cast hnat)) : ((req n : ℤ) - (a n : ℤ)) ≤ (1 : ℕ)))
      linarith [hd 0, hd 1]
    linarith

private lemma optimalTransfer_bench_ne_zero : optimalTransfer benchFV benchFT res12 res21 ≠ 0 := by
  let δ₁ : Fin 2 → Fin 2 → ℕ := fun n k ↦ if n = 0 ∧ k = 1 then 1 else 0
  have hδ₁ : IsFeasibleTransfer res12 res21 δ₁ := by
    refine isFeasibleTransfer_iff.2 ⟨fun n ↦ by fin_cases n <;> simp [δ₁], fun n k hnk ↦ ?_⟩
    fin_cases n <;> fin_cases k <;> simp_all [δ₁, res12, res21]
  have hspec := optimalTransfer_spec benchFV benchFT res12 res21 hδ₁
  have hval₁ : offlineTransferObj benchFV benchFT res12 res21 δ₁ = 5 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one]
    norm_num [δ₁, res12, res21, benchFT, benchFV]
  have hval₀ : offlineTransferObj benchFV benchFT res12 res21 0 = 7 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, erase_fin2_zero, erase_fin2_one]
    norm_num [res12, res21, benchFT, benchFV]
  intro heq0; rw [heq0, hval₀, hval₁] at hspec; norm_num at hspec

/-- Concrete intended-domain joint non-vacuity and active-transfer benchmark on a two-server
network (`N = 2`, capacities `m = ![2, 2]`, `λ_1 = 0`): strictly positive server cost functions,
strict Slater feasibility at an interior simplex distribution `P_slater`, active inter-server job
transfers (`optimalTransfer fV fT A_ex B_ex ≠ 0`), and simultaneous instantiation of all five
repaired dual multiplier, lagged violation, stationary violation, and general non-stationary
cumulative constraint violation bounds. -/
theorem exists_intendedDomain_violation_benchmark :
    let m : Fin 2 → ℕ := ![2, 2]
    ∃ (fR fV fT : Fin 2 → ℤ → ℝ) (b_stat b_gen : ℕ → ReservationSpace m)
      (Θ v η α μ : ℝ) (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater P0 : EuclideanSpace ℝ (ReservationSpace m))
      (A_ex B_ex : ReservationSpace m) (ℵ t T : ℕ),
      (∀ n, 1 ≤ m n) ∧
      (∀ n x, 0 < fR n x) ∧ (∀ n x, 0 < fV n x) ∧ (∀ n x, 0 < fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧ 0 < α ∧ 0 < μ ∧
      IsCostBounded m fR fV fT Θ ∧ IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧ (∀ a, 0 < P_slater a) ∧ IsSlaterDist fV fT v η P_slater ∧
      P0 ∈ Optimization.stdSimplex (ReservationSpace m) ∧
      1 ≤ ℵ ∧ 1 ≤ t ∧ 1 ≤ T ∧ optimalTransfer fV fT A_ex B_ex ≠ 0 ∧
      (∀ s ∈ Finset.Icc 1 T, b_stat s = b_stat 0) ∧
      saddlePointDual fR fV fT b_gen v α μ P0 0 t ≤
        repairedThetaTight μ α Θ v η ℵ * (ℵ : ℝ) ∧
      saddlePointDual fR fV fT b_gen v α μ P0 0 t ≤
        repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) ∧
      laggedCumulativeViolation fV fT
          (saddlePointDist fR fV fT b_gen v α μ P0 0) b_gen v T ≤
        repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ ∧
      cumulativeViolation fV fT
          (saddlePointDist fR fV fT b_stat v α μ P0 0) b_stat v T ≤
        repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ ∧
      cumulativeViolation fV fT
          (saddlePointDist fR fV fT b_gen v α μ P0 0) b_gen v T ≤
        repairedTheta μ α Θ v η ℵ * (ℵ : ℝ) / μ + 2 * Θ +
          ((T : ℝ) - 1) * α * (Fintype.card (ReservationSpace m) : ℝ) * Θ ^ 2 *
            (1 / 2 + repairedTheta μ α Θ v η ℵ * (ℵ : ℝ)) := by
  dsimp only
  rw [show (![2, 2] : Fin 2 → ℕ) = cap22 by ext n; fin_cases n <;> rfl]
  have hfR_pos : ∀ n x, 0 < benchFR n x := fun _ _ ↦ by dsimp only [benchFR]; positivity
  have hfV_pos : ∀ n x, 0 < benchFV n x := fun _ _ ↦ by dsimp only [benchFV]; positivity
  have hfT_pos : ∀ n x, 0 < benchFT n x := fun _ _ ↦ by dsimp only [benchFT]; positivity
  have hfR : ∀ n x, 0 ≤ benchFR n x := fun n x ↦ (hfR_pos n x).le
  have hfV : ∀ n x, 0 ≤ benchFV n x := fun n x ↦ (hfV_pos n x).le
  have hfT : ∀ n x, 0 ≤ benchFT n x := fun n x ↦ (hfT_pos n x).le
  let P_slater : EuclideanSpace ℝ (ReservationSpace cap22) :=
    (3 / 4 : ℝ) • simplexDirac res22 + (1 / 4 : ℝ) • unifCap22
  have hP_slater_pos : ∀ a : ReservationSpace cap22, 0 < P_slater a := fun a ↦ by
    have hdir := (mem_stdSimplex_iff.1 (simplexDirac_mem_stdSimplex res22)).1 a
    simp only [P_slater, unifCap22, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  have hP_slater_mem : P_slater ∈ Optimization.stdSimplex (ReservationSpace cap22) := by
    rw [mem_stdSimplex_iff, sum_cap22]
    refine ⟨fun a ↦ (hP_slater_pos a).le, ?_⟩
    simp only [P_slater, unifCap22, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      simplexDirac_apply, res_ne_11_22, res_ne_12_22, res_ne_21_22, ↓reduceIte]
    norm_num
  have hS : IsSlaterDist benchFV benchFT 6 (1 / 2) P_slater := by
    refine isSlaterDist_iff.2 ⟨hP_slater_mem, fun req ↦ ?_⟩
    have hunif_le : expectedIncurredCost benchFV benchFT unifCap22 req ≤ 10 := by
      rw [expectedIncurredCost_def, sum_cap22]
      have h11 := (incurredCost_bench_bounds res11 req).2
      have h12 := (incurredCost_bench_bounds res12 req).2
      have h21 := (incurredCost_bench_bounds res21 req).2
      have h22 := (incurredCost_bench_bounds res22 req).2
      simp only [unifCap22]; linarith
    rw [show P_slater = (3 / 4 : ℝ) • simplexDirac res22 + (1 / 4 : ℝ) • unifCap22 from rfl,
      expectedIncurredCost_add, expectedIncurredCost_smul, expectedIncurredCost_smul,
      expectedIncurredCost_simplexDirac]
    linarith [(incurredCost_bench_bounds res22 req).1]
  let E : Set (EuclideanSpace ℝ (ReservationSpace cap22)) :=
    {P ∈ Optimization.stdSimplex (ReservationSpace cap22) |
      ∀ req, expectedIncurredCost benchFV benchFT P req - 6 ≤ 0}
  have hE : IsUniformlyFeasibleSet benchFV benchFT 6 E :=
    isUniformlyFeasibleSet_iff.2 ⟨fun _ hP ↦ hP.1, fun _ hP req ↦ hP.2 req⟩
  let b_stat : ℕ → ReservationSpace cap22 := fun _ ↦ res22
  let b_gen : ℕ → ReservationSpace cap22 := fun s ↦ if s % 2 = 0 then res21 else res22
  exact ⟨benchFR, benchFV, benchFT, b_stat, b_gen, 14, 6, 1 / 2, 1, 1, E, P_slater, unifCap22,
    res12, res21, 1, 1, 2, hm_cap22, hfR_pos, hfV_pos, hfT_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, isCostBounded_bench, hE,
    ⟨hP_slater_mem, fun req ↦ by linarith [(isSlaterDist_iff.1 hS).2 req]⟩,
    hP_slater_pos, hS, unifCap22_mem_stdSimplex, by decide, by decide, by decide,
    optimalTransfer_bench_ne_zero, fun _ _ ↦ rfl,
    saddlePointDual_le_repairedTight hm_cap22 hfR hfV hfT isCostBounded_bench
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) unifCap22_mem_stdSimplex hS
      (by decide) (by decide) _,
    saddlePointDual_le_repaired hm_cap22 hfR hfV hfT isCostBounded_bench
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) unifCap22_mem_stdSimplex hS
      (by decide) (by decide) _,
    laggedCumulativeViolation_le_repaired hm_cap22 hfR hfV hfT isCostBounded_bench
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) unifCap22_mem_stdSimplex hS
      (by decide) b_gen 2,
    cumulativeViolation_le_of_stationary hm_cap22 hfR hfV hfT isCostBounded_bench
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) unifCap22_mem_stdSimplex hS
      (by decide) (fun _ _ ↦ rfl),
    cumulativeViolation_le_repaired hm_cap22 hfR hfV hfT isCostBounded_bench
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) unifCap22_mem_stdSimplex hS
      (by decide) (by decide) _⟩

end ConcreteNetworkWitness

end Papers.arxiv_2305_15558
