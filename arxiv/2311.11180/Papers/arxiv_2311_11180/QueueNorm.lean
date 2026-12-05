module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Kamiar Asgari, Michael J. Neely,
"Nonsmooth Projection-Free Optimization with Functional Constraints", arXiv:2311.11180,
https://arxiv.org/abs/2311.11180. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_11180.ObjectiveGap
public import Papers.arxiv_2311_11180.ConstraintViolation

/-!
# Nonsmooth PF-FC: Consensus Virtual-Queue Bound (Theorem 3) and Joint Benchmark

This module proves Theorem 3 (Appendix A.2) of Kamiar Asgari and Michael J. Neely, *Nonsmooth
Projection-Free Optimization with Functional Constraints* (`arXiv:2311.11180`), together with a
simultaneous 2D intended-domain non-vacuity verification of Theorems 1, 2, and 3:

1. **General consensus virtual-queue bound (`eq:general-bound-Q`)**: for any iteration `t < T`
   (1-based index `t + 1 ∈ {1, ..., T}`), both with an explicit separated Lagrange multiplier
   `lam` (`expected_queue_norm_of_sep_le`) and in closed form eliminating `lam` via Lemma 2
   (`expected_queue_norm_le`).
2. **Parameter Selection 1 (`eq:par1-Q`)**: explicit `O(√(t + 1) + 1 / ε)` bound for all `0 < ε`.
3. **Parameter Selection 2 (`eq:par2-Q`)**: exact `B_1 * √(t + 1) + B_2 * √T` bound, both with
   explicit `lam` (`expected_queue_norm_parSel2_of_sep_le`) and with `‖lam‖ ≤ L + G * ‖μ‖_2`
   (`expected_queue_norm_parSel2_le`).
4. **Joint intended-domain non-vacuity benchmark**: simultaneous instantiation of all hypotheses
   and conclusions of Theorems 1, 2, and 3 on `unitBallTrajectoryWitness`.

## Main declarations

- **Explicit constants**: `pffcConstB1`, `pffcConstB2`, `pffcQueueConst1`, `pffcQueueConst2`
  (and `_def` lemmas).
- **Queue-norm guarantees**: `PFFCTrajectory.expected_queue_norm_of_sep_le`,
  `PFFCTrajectory.expected_queue_norm_le`, `PFFCTrajectory.expected_queue_norm_parSel1_le`,
  `PFFCTrajectory.expected_queue_norm_parSel2_of_sep_le`,
  `PFFCTrajectory.expected_queue_norm_parSel2_le`.
- **Joint intended-domain benchmark**: `unitBallTrajectoryWitness_joint_convergence`.

## Source correspondence

Anchored to `sn-article.tex`:
- `\label{thm:Q-theorem}`, `\label{eq:par2-Q}`
  (lines 2561–2692): `pffcConstB1`, `pffcConstB2`, `pffcQueueConst1`, `pffcQueueConst2`,
  `PFFCTrajectory.expected_queue_norm_of_sep_le`, `PFFCTrajectory.expected_queue_norm_le`,
  `PFFCTrajectory.expected_queue_norm_parSel1_le`,
  `PFFCTrajectory.expected_queue_norm_parSel2_of_sep_le`,
  `PFFCTrajectory.expected_queue_norm_parSel2_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_11180

open MeasureTheory Optimization
open scoped InnerProductSpace

section Constants

/-- Constant `B_1` in the Parameter Selection 2 consensus-queue norm bound. -/
noncomputable def pffcConstB1 (L G D δ muNorm : ℝ) : ℝ :=
  Real.sqrt ((D / L) * (L + 2 * G * muNorm ^ 2) * Real.sqrt (D ^ 2 + 2 * δ) + (D ^ 2 + 2 * δ))

/-- Definitional unfolding of `pffcConstB1`. -/
theorem pffcConstB1_def (L G D δ muNorm : ℝ) :
    pffcConstB1 L G D δ muNorm =
      Real.sqrt ((D / L) * (L + 2 * G * muNorm ^ 2) * Real.sqrt (D ^ 2 + 2 * δ) +
        (D ^ 2 + 2 * δ)) := by rfl

/-- Constant `B_2` in the Parameter Selection 2 consensus-queue norm bound. -/
noncomputable def pffcConstB2 (L G D δ hStarNorm muNorm lamBound : ℝ) : ℝ :=
  (lamBound / L) * Real.sqrt (D ^ 2 + 2 * δ) +
    Real.sqrt (Real.sqrt (D ^ 2 + 2 * δ) *
        (2 / (G * L * D) * hStarNorm ^ 2 + 2 * G * D / L + D) +
      (L + G * muNorm) ^ 2 * (D ^ 2 + 2 * δ) / L ^ 2)

/-- Definitional unfolding of `pffcConstB2`. -/
theorem pffcConstB2_def (L G D δ hStarNorm muNorm lamBound : ℝ) :
    pffcConstB2 L G D δ hStarNorm muNorm lamBound =
      (lamBound / L) * Real.sqrt (D ^ 2 + 2 * δ) +
        Real.sqrt (Real.sqrt (D ^ 2 + 2 * δ) *
            (2 / (G * L * D) * hStarNorm ^ 2 + 2 * G * D / L + D) +
          (L + G * muNorm) ^ 2 * (D ^ 2 + 2 * δ) / L ^ 2) := by rfl

/-- Coefficient of `√(k + 1)` in the Parameter Selection 1 queue-norm bound. -/
noncomputable def pffcQueueConst1 (L D δ muNorm : ℝ) : ℝ :=
  Real.sqrt (2 * muNorm ^ 2 + L ^ 2 + D ^ 2 + 2 * δ)

/-- Definitional unfolding of `pffcQueueConst1`. -/
theorem pffcQueueConst1_def (L D δ muNorm : ℝ) :
    pffcQueueConst1 L D δ muNorm = Real.sqrt (2 * muNorm ^ 2 + L ^ 2 + D ^ 2 + 2 * δ) := by rfl

/-- Coefficient of `1 / ε` in the Parameter Selection 1 queue-norm bound. -/
noncomputable def pffcQueueConst2 (L G D hStarNorm muNorm : ℝ) : ℝ :=
  Real.sqrt (2 * hStarNorm ^ 2 + 2 * G ^ 2 * D ^ 2 + D ^ 2 + (L + G * muNorm) ^ 2) +
    (L + G * muNorm)

/-- Definitional unfolding of `pffcQueueConst2`. -/
theorem pffcQueueConst2_def (L G D hStarNorm muNorm : ℝ) :
    pffcQueueConst2 L G D hStarNorm muNorm =
      Real.sqrt (2 * hStarNorm ^ 2 + 2 * G ^ 2 * D ^ 2 + D ^ 2 + (L + G * muNorm) ^ 2) +
        (L + G * muNorm) := by rfl

end Constants

namespace PFFCTrajectory

section QueueNorm

variable {V : Type*} {k : ℕ} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {Ω : Type*} {m₀ : MeasurableSpace Ω}

/-- **Theorem 3 (General queue-norm bound with explicit separated multiplier `lam`,
`eq:general-bound-Q`)**: for any step `t < T` (1-based index `t + 1`) and any separated Lagrange
multiplier `(μ, lam)` with `‖lam‖ ≤ L + G * ‖μ‖_2`,
`E[‖Q_t‖] ≤ √(t + 1) * √(2 * ‖μ‖_2 ^ 2 / (β * η) + L ^ 2 / (α * η) + D ^ 2 + 2 * δ)
+ √(2 * β / η * ‖h(x^*)‖_2 ^ 2 + 2 * G ^ 2 * D ^ 2 * β / η + α * D ^ 2 / η
+ (L + G * ‖μ‖_2) ^ 2 / η ^ 2) + ‖lam‖ / η`. -/
theorem expected_queue_norm_of_sep_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (t : ℕ) (ht : t < T) (hXY : prob.X ⊆ prob.Y)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) {μ : Fin k → ℝ} {lam : V}
    (hsep : IsSeparatedLagrangeMultiplier prob.X prob.Y prob.f prob.h (prob.f xStar) μ lam)
    (hlam_le : ‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖) :
    ∫ ω, ‖traj.Q t ω‖ ∂P ≤
      Real.sqrt ((t + 1 : ℕ) : ℝ) * Real.sqrt
          (2 * ‖WithLp.toLp 2 μ‖ ^ 2 / (params.β * params.η) + L ^ 2 / (params.α * params.η) +
            D ^ 2 + 2 * δ) +
        Real.sqrt (2 * params.β / params.η * ‖vecEval prob.h xStar‖ ^ 2 +
            2 * G ^ 2 * D ^ 2 * params.β / params.η + params.α * D ^ 2 / params.η +
            (L + G * ‖WithLp.toLp 2 μ‖) ^ 2 / params.η ^ 2) +
        ‖lam‖ / params.η := by
  have ht1_le : t + 1 ≤ T := by omega
  have ht1_pos : 1 ≤ t + 1 := Nat.succ_pos t
  have ht1_r : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr ht1_pos
  let trajN := traj.take (t + 1) ht1_le
  have hadaptN : trajN.IsAdaptedOracle L := hadapt.take ht1_le
  obtain ⟨hb1, _, _⟩ := trajN.three_core_bounds_of_sep hadaptN ht1_pos hXY hη hα hβ hL hG hδ
    hdiam hf_lip hh_lip hG_sum hxFeas hsep
  have hQ_norm_eq : (fun ω ↦ ‖traj.Q t ω‖) = fun ω ↦ ((t + 1 : ℕ) : ℝ) *
      ‖pffcAvg (fun r ↦ trajN.y r ω) (t + 1) - pffcAvg (fun r ↦ trajN.x r ω) (t + 1)‖ := by
    ext ω
    have hq := trajN.Q_final_eq_card_smul_avg_sub ht1_pos ω
    change traj.Q t ω = ((t + 1 : ℕ) : ℝ) •
      (pffcAvg (fun r ↦ trajN.y r ω) (t + 1) - pffcAvg (fun r ↦ trajN.x r ω) (t + 1)) at hq
    rw [hq, norm_smul, Real.norm_of_nonneg ht1_r.le]
  have hQ_int_eq : ∫ ω, ‖traj.Q t ω‖ ∂P = ((t + 1 : ℕ) : ℝ) *
      ∫ ω, ‖pffcAvg (fun r ↦ trajN.y r ω) (t + 1) -
        pffcAvg (fun r ↦ trajN.x r ω) (t + 1)‖ ∂P := by
    rw [hQ_norm_eq, integral_const_mul]
  have hmul_b1 := mul_le_mul_of_nonneg_left hb1 ht1_r.le
  rw [← hQ_int_eq] at hmul_b1
  set hN := ‖vecEval prob.h xStar‖
  set mN := ‖WithLp.toLp 2 μ‖
  set Γ := pffcGamma params.η params.α params.β L G D δ hN mN ‖lam‖ (t + 1)
  have hsq_pull : ((t + 1 : ℕ) : ℝ) * Real.sqrt (2 / (((t + 1 : ℕ) : ℝ) ^ 2 * params.η) * Γ) =
      Real.sqrt (2 / params.η * Γ) := by
    calc ((t + 1 : ℕ) : ℝ) * Real.sqrt (2 / (((t + 1 : ℕ) : ℝ) ^ 2 * params.η) * Γ)
        = Real.sqrt (((t + 1 : ℕ) : ℝ) ^ 2) *
            Real.sqrt (2 / (((t + 1 : ℕ) : ℝ) ^ 2 * params.η) * Γ) := by
          rw [Real.sqrt_sq ht1_r.le]
      _ = Real.sqrt (((t + 1 : ℕ) : ℝ) ^ 2 *
            (2 / (((t + 1 : ℕ) : ℝ) ^ 2 * params.η) * Γ)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt (2 / params.η * Γ) := by congr 1; field_simp
  have hdiv_pull : ((t + 1 : ℕ) : ℝ) * (‖lam‖ / (((t + 1 : ℕ) : ℝ) * params.η)) =
      ‖lam‖ / params.η := by field_simp
  have hΓ_split : 2 / params.η * Γ ≤
      ((t + 1 : ℕ) : ℝ) * (2 * mN ^ 2 / (params.β * params.η) + L ^ 2 / (params.α * params.η) +
          D ^ 2 + 2 * δ) +
        (2 * params.β / params.η * hN ^ 2 + 2 * G ^ 2 * D ^ 2 * params.β / params.η +
          params.α * D ^ 2 / params.η + (L + G * mN) ^ 2 / params.η ^ 2) := by
    have htp1 : (((t + 1 : ℕ) : ℝ) + 1) / (2 * params.β) ≤ ((t + 1 : ℕ) : ℝ) / params.β := by
      rw [div_le_div_iff₀ (by positivity) hβ]
      have h1 : (1 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos t
      nlinarith
    have hm_le := mul_le_mul_of_nonneg_right htp1 (sq_nonneg mN)
    have hlam_sq : ‖lam‖ ^ 2 / (2 * params.η) ≤ (L + G * mN) ^ 2 / (2 * params.η) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg lam) hlam_le 2) (by positivity)
    have hΓ_bound : Γ ≤ params.β * hN ^ 2 + G ^ 2 * D ^ 2 * params.β +
        ((t + 1 : ℕ) : ℝ) * (mN ^ 2 / params.β) +
        ((t + 1 : ℕ) : ℝ) * (L ^ 2 / (2 * params.α)) + params.α * D ^ 2 / 2 +
        ((t + 1 : ℕ) : ℝ) * (params.η * ((D ^ 2 + 2 * δ) / 2)) +
        (L + G * mN) ^ 2 / (2 * params.η) := by
      simp only [Γ, pffcGamma_def]
      have h1 : (((t + 1 : ℕ) : ℝ) / params.β) * mN ^ 2 =
          ((t + 1 : ℕ) : ℝ) * (mN ^ 2 / params.β) := by ring
      have h2 : ((t + 1 : ℕ) : ℝ) * L ^ 2 / (2 * params.α) =
          ((t + 1 : ℕ) : ℝ) * (L ^ 2 / (2 * params.α)) := by ring
      have h3 : ((t + 1 : ℕ) : ℝ) * params.η * ((D ^ 2 + 2 * δ) / 2) =
          ((t + 1 : ℕ) : ℝ) * (params.η * ((D ^ 2 + 2 * δ) / 2)) := by ring
      linarith
    have hmul2 := mul_le_mul_of_nonneg_left hΓ_bound (by positivity : 0 ≤ 2 / params.η)
    have hid : 2 / params.η * (params.β * hN ^ 2 + G ^ 2 * D ^ 2 * params.β +
          ((t + 1 : ℕ) : ℝ) * (mN ^ 2 / params.β) +
          ((t + 1 : ℕ) : ℝ) * (L ^ 2 / (2 * params.α)) + params.α * D ^ 2 / 2 +
          ((t + 1 : ℕ) : ℝ) * (params.η * ((D ^ 2 + 2 * δ) / 2)) +
          (L + G * mN) ^ 2 / (2 * params.η)) =
        ((t + 1 : ℕ) : ℝ) * (2 * mN ^ 2 / (params.β * params.η) +
            L ^ 2 / (params.α * params.η) + D ^ 2 + 2 * δ) +
          (2 * params.β / params.η * hN ^ 2 + 2 * G ^ 2 * D ^ 2 * params.β / params.η +
            params.α * D ^ 2 / params.η + (L + G * mN) ^ 2 / params.η ^ 2) := by
      field_simp; ring
    linarith
  have hsqrt_split := sqrt_add_le
    (by positivity : 0 ≤ ((t + 1 : ℕ) : ℝ) * (2 * mN ^ 2 / (params.β * params.η) +
      L ^ 2 / (params.α * params.η) + D ^ 2 + 2 * δ))
    (by positivity : 0 ≤ 2 * params.β / params.η * hN ^ 2 +
      2 * G ^ 2 * D ^ 2 * params.β / params.η + params.α * D ^ 2 / params.η +
      (L + G * mN) ^ 2 / params.η ^ 2)
  have hsqrt_mul := Real.sqrt_mul ht1_r.le
    (2 * mN ^ 2 / (params.β * params.η) + L ^ 2 / (params.α * params.η) + D ^ 2 + 2 * δ)
  have hfinal_sq := le_trans (Real.sqrt_le_sqrt hΓ_split) hsqrt_split
  rw [hsqrt_mul] at hfinal_sq
  rw [mul_add, hsq_pull, hdiv_pull] at hmul_b1
  linarith

/-- **Theorem 3 (General queue-norm bound, `eq:general-bound-Q`, multiplier-eliminated form)**:
for any step `t < T` (corresponding to 1-based iteration index `t + 1 ∈ {1, ..., T}`),
`E[‖Q_t‖] ≤ √(t + 1) * √(2 * ‖μ‖_2 ^ 2 / (β * η) + L ^ 2 / (α * η) + D ^ 2 + 2 * δ)
+ √(2 * β / η * ‖h(x^*)‖_2 ^ 2 + 2 * G ^ 2 * D ^ 2 * β / η + α * D ^ 2 / η
+ (L + G * ‖μ‖_2) ^ 2 / η ^ 2) + (L + G * ‖μ‖_2) / η`. -/
theorem expected_queue_norm_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {params : PFFCParams} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ params G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (t : ℕ) (ht : t < T) (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hη : 0 < params.η) (hα : 0 < params.α) (hβ : 0 < params.β)
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    ∫ ω, ‖traj.Q t ω‖ ∂P ≤
      Real.sqrt ((t + 1 : ℕ) : ℝ) * Real.sqrt
          (2 * ‖WithLp.toLp 2 μ‖ ^ 2 / (params.β * params.η) + L ^ 2 / (params.α * params.η) +
            D ^ 2 + 2 * δ) +
        Real.sqrt (2 * params.β / params.η * ‖vecEval prob.h xStar‖ ^ 2 +
            2 * G ^ 2 * D ^ 2 * params.β / params.η + params.α * D ^ 2 / params.η +
            (L + G * ‖WithLp.toLp 2 μ‖) ^ 2 / params.η ^ 2) +
        (L + G * ‖WithLp.toLp 2 μ‖) / params.η := by
  obtain ⟨lam, hsep, hlam_le⟩ := exists_separatedLagrangeMultiplier hXY hX traj.Y_convex
    hf_conv hh_conv hL hGi hG hf_lip hh_lip hG_sum hxOpt hμ
  have hmain := traj.expected_queue_norm_of_sep_le hadapt t ht hXY hη hα hβ hL hG hδ
    hdiam hf_lip hh_lip hG_sum hxOpt.1 hsep hlam_le
  have hdiv := div_le_div_of_nonneg_right hlam_le hη.le
  linarith

/-- **Theorem 3 (Parameter Selection 1, `eq:par1-Q`)**: under `parSel1 ε` with `0 < ε` and any
`t < T`, `E[‖Q_t‖] ≤ pffcQueueConst1 L D δ ‖μ‖_2 * √(t + 1) +
pffcQueueConst2 L G D ‖h(x^*)‖_2 ‖μ‖_2 * (1 / ε)`. -/
theorem expected_queue_norm_parSel1_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D ε : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel1 ε) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (t : ℕ) (ht : t < T) (hε : 0 < ε)
    (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hL : 0 ≤ L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 ≤ G) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    ∫ ω, ‖traj.Q t ω‖ ∂P ≤
      pffcQueueConst1 L D δ ‖WithLp.toLp 2 μ‖ * Real.sqrt ((t + 1 : ℕ) : ℝ) +
        pffcQueueConst2 L G D ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ * (1 / ε) := by
  have hmain := traj.expected_queue_norm_le hadapt t ht hXY hX
    (parSel1_η_pos hε) (parSel1_α_pos hε) (parSel1_β_pos hε)
    hL hGi hG hδ hf_conv hh_conv hdiam hf_lip hh_lip hG_sum hxOpt hμ
  simp only [parSel1_η, parSel1_α, parSel1_β] at hmain
  set hN := ‖vecEval prob.h xStar‖
  set mN := ‖WithLp.toLp 2 μ‖
  have h1 : 2 * mN ^ 2 / (ε⁻¹ * ε) + L ^ 2 / (ε⁻¹ * ε) + D ^ 2 + 2 * δ =
      2 * mN ^ 2 + L ^ 2 + D ^ 2 + 2 * δ := by field_simp
  have h2 : 2 * ε⁻¹ / ε * hN ^ 2 + 2 * G ^ 2 * D ^ 2 * ε⁻¹ / ε + ε⁻¹ * D ^ 2 / ε +
        (L + G * mN) ^ 2 / ε ^ 2 =
      (2 * hN ^ 2 + 2 * G ^ 2 * D ^ 2 + D ^ 2 + (L + G * mN) ^ 2) * (1 / ε) ^ 2 := by
    field_simp
  rw [h1, h2, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity : 0 ≤ 1 / ε)] at hmain
  rw [pffcQueueConst1_def, pffcQueueConst2_def]
  have h3 : (L + G * mN) / ε = (L + G * mN) * (1 / ε) := by ring
  linarith

/-- **Theorem 3 (Parameter Selection 2, `eq:par2-Q`, explicit separated multiplier `lam`)**: under
`parSel2 L G D δ T` with `0 < L`, `0 < G`, `0 < D`, `0 ≤ δ`, any `t < T`, and any separated
Lagrange multiplier `(μ, lam)` satisfying `‖lam‖ ≤ L + G * ‖μ‖_2`,
`E[‖Q_t‖] ≤ pffcConstB1 L G D δ ‖μ‖_2 * √(t + 1) +
pffcConstB2 L G D δ ‖h(x^*)‖_2 ‖μ‖_2 ‖lam‖ * √T`. -/
theorem expected_queue_norm_parSel2_of_sep_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel2 L G D δ T) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (t : ℕ) (ht : t < T) (hXY : prob.X ⊆ prob.Y)
    (hL : 0 < L) (hG : 0 < G) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxFeas : IsFeasible prob.X prob.h xStar) {μ : Fin k → ℝ} {lam : V}
    (hsep : IsSeparatedLagrangeMultiplier prob.X prob.Y prob.f prob.h (prob.f xStar) μ lam)
    (hlam_le : ‖lam‖ ≤ L + G * ‖WithLp.toLp 2 μ‖) :
    ∫ ω, ‖traj.Q t ω‖ ∂P ≤
      pffcConstB1 L G D δ ‖WithLp.toLp 2 μ‖ * Real.sqrt ((t + 1 : ℕ) : ℝ) +
        pffcConstB2 L G D δ ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ *
          Real.sqrt (T : ℝ) := by
  have hT : 1 ≤ T := by omega
  have hmain := traj.expected_queue_norm_of_sep_le hadapt t ht hXY
    (parSel2_η_pos (G := G) hL hD hδ hT) (parSel2_α_pos (G := G) (δ := δ) hL hD hT)
    (parSel2_β_pos (L := L) (δ := δ) hG hD hT)
    hL.le hG.le hδ hdiam hf_lip hh_lip hG_sum hxFeas hsep hlam_le
  simp only [parSel2_η, parSel2_α, parSel2_β] at hmain
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqrtT : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hTpos
  set S := Real.sqrt (D ^ 2 + 2 * δ)
  have hSpos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_mul : Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)) = Real.sqrt (T : ℝ) * S :=
    Real.sqrt_mul hTpos.le _
  have hsqT : Real.sqrt (T : ℝ) ^ 2 = (T : ℝ) := Real.sq_sqrt hTpos.le
  have hsqS : S ^ 2 = D ^ 2 + 2 * δ := Real.sq_sqrt (by positivity)
  set hN := ‖vecEval prob.h xStar‖
  set mN := ‖WithLp.toLp 2 μ‖
  have hb1_eq : 2 * mN ^ 2 / (Real.sqrt (T : ℝ) / (G * D) *
        (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)))) +
      L ^ 2 / (L * Real.sqrt (T : ℝ) / D * (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ)))) +
      D ^ 2 + 2 * δ =
      (D / L) * (L + 2 * G * mN ^ 2) * S + (D ^ 2 + 2 * δ) := by
    rw [hsqrt_mul]; field_simp; ring
  have hb2_eq : 2 * (Real.sqrt (T : ℝ) / (G * D)) /
        (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) * hN ^ 2 +
      2 * G ^ 2 * D ^ 2 * (Real.sqrt (T : ℝ) / (G * D)) /
        (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) +
      L * Real.sqrt (T : ℝ) / D * D ^ 2 / (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) +
      (L + G * mN) ^ 2 / (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) ^ 2 =
      (T : ℝ) * (S * (2 / (G * L * D) * hN ^ 2 + 2 * G * D / L + D) +
        (L + G * mN) ^ 2 * (D ^ 2 + 2 * δ) / L ^ 2) := by
    rw [hsqrt_mul]; field_simp; rw [hsqT, ← hsqS]; ring
  have hlin_eq : ‖lam‖ / (L / Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * δ))) =
      (‖lam‖ / L * S) * Real.sqrt (T : ℝ) := by
    rw [hsqrt_mul]; field_simp
  rw [hb1_eq, hb2_eq, Real.sqrt_mul hTpos.le, hlin_eq] at hmain
  rw [pffcConstB1_def, pffcConstB2_def]
  linarith

/-- **Theorem 3 (Parameter Selection 2, `eq:par2-Q`, multiplier-eliminated form)**: under
`parSel2 L G D δ T` with `0 < L`, `0 < G`, `0 < D`, `0 ≤ δ`, and any `t < T`,
`E[‖Q_t‖] ≤ pffcConstB1 L G D δ ‖μ‖_2 * √(t + 1) +
pffcConstB2 L G D δ ‖h(x^*)‖_2 ‖μ‖_2 (L + G * ‖μ‖_2) * √T`. -/
theorem expected_queue_norm_parSel2_le {prob : ConstrainedConvexProblem V k}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    {ℱ : MeasureTheory.Filtration ℕ m₀} {G δ L D : ℝ} {Gi : Fin k → ℝ} {T : ℕ}
    (traj : PFFCTrajectory prob P ℱ (parSel2 L G D δ T) G δ T)
    (hadapt : traj.IsAdaptedOracle L)
    (t : ℕ) (ht : t < T) (hXY : prob.X ⊆ prob.Y) (hX : Convex ℝ prob.X)
    (hL : 0 < L) (hGi : ∀ i : Fin k, 0 ≤ Gi i) (hG : 0 < G) (hD : 0 < D) (hδ : 0 ≤ δ)
    (hf_conv : ConvexOn ℝ prob.Y prob.f)
    (hh_conv : ∀ i : Fin k, ConvexOn ℝ prob.Y (prob.h i))
    (hdiam : ∀ u ∈ prob.X, ∀ v ∈ prob.X, ‖u - v‖ ≤ D)
    (hf_lip : ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.f u - prob.f v| ≤ L * ‖u - v‖)
    (hh_lip : ∀ i : Fin k, ∀ u ∈ prob.Y, ∀ v ∈ prob.Y, |prob.h i u - prob.h i v| ≤ Gi i * ‖u - v‖)
    (hG_sum : ∑ i : Fin k, (Gi i) ^ 2 ≤ G ^ 2)
    {xStar : V} (hxOpt : IsOptimalSolution prob.X prob.f prob.h xStar) {μ : Fin k → ℝ}
    (hμ : IsLagrangeMultiplier prob.X prob.f prob.h (prob.f xStar) μ) :
    ∫ ω, ‖traj.Q t ω‖ ∂P ≤
      pffcConstB1 L G D δ ‖WithLp.toLp 2 μ‖ * Real.sqrt ((t + 1 : ℕ) : ℝ) +
        pffcConstB2 L G D δ ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ (L + G * ‖WithLp.toLp 2 μ‖) *
          Real.sqrt (T : ℝ) := by
  obtain ⟨lam, hsep, hlam_le⟩ := exists_separatedLagrangeMultiplier hXY hX traj.Y_convex
    hf_conv hh_conv hL.le hGi hG.le hf_lip hh_lip hG_sum hxOpt hμ
  have hmain := traj.expected_queue_norm_parSel2_of_sep_le hadapt t ht hXY
    hL hG hD hδ hdiam hf_lip hh_lip hG_sum hxOpt.1 hsep hlam_le
  have hB2_le : pffcConstB2 L G D δ ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ ‖lam‖ ≤
      pffcConstB2 L G D δ ‖vecEval prob.h xStar‖ ‖WithLp.toLp 2 μ‖ (L + G * ‖WithLp.toLp 2 μ‖) := by
    rw [pffcConstB2_def, pffcConstB2_def]
    have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlam_le hL.le)
      (Real.sqrt_nonneg (D ^ 2 + 2 * δ))
    linarith
  have hmulT := mul_le_mul_of_nonneg_right hB2_le (Real.sqrt_nonneg (T : ℝ))
  linarith

end QueueNorm

end PFFCTrajectory

/-! ### Joint intended-domain non-vacuity verification -/

section JointWitness

/-- Simultaneous intended-domain instantiation of Theorems 1, 2, and 3 on
`unitBallTrajectoryWitness` (`V = EuclideanSpace ℝ (Fin 2)`, `X = closedBall 0 1`,
`Y = closedBall 0 2`, `f(x) = ‖x‖`, `h_0(x) = x_0 - 1/2`, `x^* = 0`, `μ = 0`,
`L = 1`, `G = 1`, `D = 2`, `δ = 0`, `T = 2`, `parSel1 1`) with zero remaining hypotheses. -/
theorem unitBallTrajectoryWitness_joint_convergence :
    let P : Measure[⊤] PUnit.{1} := Measure.dirac PUnit.unit.{1}
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let μ : Fin 1 → ℝ := fun _ ↦ 0
    (∫ ω, unitBallNonsmoothProblem.f
        (pffcAvg (fun t ↦ unitBallTrajectoryWitness.x t ω) 2) ∂P -
        unitBallNonsmoothProblem.f xStar ≤
      (1 ^ 2 + 2 ^ 2 + 0 + 1 ^ 2 * 2 ^ 2) * 1) ∧
      (∫ ω, ‖vecPosPart (fun i ↦ unitBallNonsmoothProblem.h i
          (pffcAvg (fun t ↦ unitBallTrajectoryWitness.x t ω) 2))‖ ∂P ≤
        pffcConstPar1 1 1 2 0 ‖vecEval unitBallNonsmoothProblem.h xStar‖
          ‖WithLp.toLp 2 μ‖ * 1) ∧
      (∀ t < 2, ∫ ω, ‖unitBallTrajectoryWitness.Q t ω‖ ∂P ≤
        pffcQueueConst1 1 2 0 ‖WithLp.toLp 2 μ‖ * Real.sqrt ((t + 1 : ℕ) : ℝ) +
          pffcQueueConst2 1 1 2 ‖vecEval unitBallNonsmoothProblem.h xStar‖
            ‖WithLp.toLp 2 μ‖ * (1 / 1)) := by
  intro P xStar μ
  have hadapt : unitBallTrajectoryWitness.IsAdaptedOracle 1 :=
    { x_zero_meas := aestronglyMeasurable_const
      x_succ_meas := fun _ _ ↦ aestronglyMeasurable_const
      s_meas := fun _ _ ↦ aestronglyMeasurable_const
      s_memLp := fun _ _ ↦ memLp_const _
      s_cond_norm_sq := fun t _ ↦ by
        simp only [MeasureTheory.Filtration.const_apply]
        have hconst := condExp_const (m := (⊤ : MeasurableSpace PUnit.{1}))
          (m₀ := (⊤ : MeasurableSpace PUnit.{1})) (μ := P) le_rfl
          (‖unitBallTrajectoryWitness.s t PUnit.unit.{1}‖ ^ 2)
        have heq_fn : (fun ω : PUnit.{1} ↦ ‖unitBallTrajectoryWitness.s t ω‖ ^ 2) =
            fun _ ↦ ‖unitBallTrajectoryWitness.s t PUnit.unit.{1}‖ ^ 2 := by
          ext ω; cases ω; rfl
        rw [heq_fn, hconst]
        refine Filter.Eventually.of_forall fun _ ↦ ?_
        have hs_norm : ‖unitBallTrajectoryWitness.s t PUnit.unit.{1}‖ ≤ 1 :=
          unitBallTrajectoryWitness_s_norm_le t PUnit.unit.{1}
        nlinarith [norm_nonneg (unitBallTrajectoryWitness.s t PUnit.unit.{1})]
      g_meas_step := fun _ _ _ ↦ aestronglyMeasurable_const
      g_meas := fun _ _ _ ↦ aestronglyMeasurable_const }
  have hXY : unitBallNonsmoothProblem.X ⊆ unitBallNonsmoothProblem.Y := fun x hx ↦ by
    simp only [unitBallNonsmoothProblem_X, unitBallNonsmoothProblem_Y, Metric.mem_closedBall,
      dist_zero_right] at hx ⊢
    linarith
  have hX : Convex ℝ unitBallNonsmoothProblem.X := by
    rw [unitBallNonsmoothProblem_X]; exact convex_closedBall 0 1
  have hf_conv : ConvexOn ℝ unitBallNonsmoothProblem.Y unitBallNonsmoothProblem.f := by
    rw [unitBallNonsmoothProblem_Y]
    have hf_eq : unitBallNonsmoothProblem.f = fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ :=
      funext unitBallNonsmoothProblem_f
    rw [hf_eq]
    exact (convexOn_norm convex_univ).subset (Set.subset_univ _) (convex_closedBall 0 2)
  have hh_conv : ∀ i : Fin 1,
      ConvexOn ℝ unitBallNonsmoothProblem.Y (unitBallNonsmoothProblem.h i) := fun _ ↦
    ⟨by rw [unitBallNonsmoothProblem_Y]; exact convex_closedBall 0 2, fun u _ v _ a b ha hb hab ↦ by
      simp only [unitBallNonsmoothProblem_h, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
      linarith⟩
  have hdiam : ∀ u ∈ unitBallNonsmoothProblem.X, ∀ v ∈ unitBallNonsmoothProblem.X,
      ‖u - v‖ ≤ 2 := fun u hu v hv ↦ by
    simp only [unitBallNonsmoothProblem_X, Metric.mem_closedBall, dist_zero_right] at hu hv
    calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ 2 := by linarith
  have hf_lip : ∀ u ∈ unitBallNonsmoothProblem.Y, ∀ v ∈ unitBallNonsmoothProblem.Y,
      |unitBallNonsmoothProblem.f u - unitBallNonsmoothProblem.f v| ≤ 1 * ‖u - v‖ :=
    fun u _ v _ ↦ by
      simpa only [unitBallNonsmoothProblem_f, one_mul] using abs_norm_sub_norm_le u v
  have hh_lip : ∀ i : Fin 1, ∀ u ∈ unitBallNonsmoothProblem.Y, ∀ v ∈ unitBallNonsmoothProblem.Y,
      |unitBallNonsmoothProblem.h i u - unitBallNonsmoothProblem.h i v| ≤ 1 * ‖u - v‖ := by
    intro _ u _ v _
    simp only [unitBallNonsmoothProblem_h, one_mul]
    have h1 : |u 0 - v 0| ≤ ‖u - v‖ := by
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0
    have hsub : u 0 - 1 / 2 - (v 0 - 1 / 2) = u 0 - v 0 := by ring
    rwa [hsub]
  have hxOpt : IsOptimalSolution unitBallNonsmoothProblem.X unitBallNonsmoothProblem.f
      unitBallNonsmoothProblem.h xStar := by
    refine ⟨⟨by simp [unitBallNonsmoothProblem_X, xStar], fun _ ↦ by
      simp [unitBallNonsmoothProblem_h, xStar]⟩, fun x _ ↦ by
      simp [unitBallNonsmoothProblem_f, xStar]⟩
  have hμ : IsLagrangeMultiplier unitBallNonsmoothProblem.X unitBallNonsmoothProblem.f
      unitBallNonsmoothProblem.h (unitBallNonsmoothProblem.f xStar) μ :=
    ⟨fun _ ↦ le_rfl, fun x _ ↦ by simp [unitBallNonsmoothProblem_f, xStar, μ]⟩
  refine ⟨?_, ?_, ?_⟩
  · exact unitBallTrajectoryWitness.expected_objective_gap_parSel1_le hadapt (by norm_num)
      (by norm_num) (by norm_num) hXY zero_le_one zero_le_one le_rfl hf_conv hdiam hf_lip
      (fun i ↦ hh_lip i) hxOpt.1
  · exact unitBallTrajectoryWitness.expected_constraint_violation_parSel1_le hadapt (by norm_num)
      (by norm_num) (by norm_num) hXY hX zero_le_one (fun _ ↦ zero_le_one) zero_le_one
      le_rfl hf_conv hh_conv hdiam hf_lip hh_lip (by simp) hxOpt hμ
  · exact fun t ht ↦ unitBallTrajectoryWitness.expected_queue_norm_parSel1_le hadapt t ht
      (by norm_num) hXY hX zero_le_one (fun _ ↦ zero_le_one) zero_le_one
      le_rfl hf_conv hh_conv hdiam hf_lip hh_lip (by simp) hxOpt hμ

end JointWitness

end Papers.arxiv_2311_11180
