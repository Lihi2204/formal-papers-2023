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

import Mathlib.Probability.Moments.SubGaussian

/-!
# Regret Analysis for Randomized Online Resource Reservation

Finite-horizon deterministic and high-probability `K`-benchmark regret bounds for the online
proximal saddle-point algorithm on multi-server communication networks with job transfers and
long-term budget constraints.

Starting from zero initial dual multiplier `λ_1 = 0` and any initial reservation distribution
`P0 ∈ Optimization.stdSimplex (ReservationSpace m)`, combining the unshifted one-slot Lyapunov
drift-plus-cost inequality (`Papers.arxiv_2305_15558.lyapunovDrift_div_le_unshifted`) with
one-step proximal three-point comparisons
(`Papers.arxiv_2305_15558.approxLagrangian_primalStep_le`), multi-step dual increment
envelopes, and `K`-window summation establishes the deterministic `K`-benchmark regret bound over
arbitrary finite horizons `1 ≤ K ≤ T`. Equipping the finite-horizon trajectory space
`TrajectorySpace m T` with the product probability measure
`Papers.arxiv_2305_15558.randomizedPolicyMeasure` induced by
`Papers.arxiv_2305_15558.saddlePointDist` and applying Hoeffding's sub-Gaussian concentration
inequality yields the corresponding `(1 - δ)` high-probability bound on realized `K`-benchmark
regret, instantiated jointly on a concrete two-server network with active inter-server job
transfers and an interior Slater distribution.

## Main declarations

- Deterministic `K`-benchmark regret upper bound:
  `Papers.arxiv_2305_15558.regretUpperBound`,
  `Papers.arxiv_2305_15558.regretUpperBound_def`,
  `Papers.arxiv_2305_15558.deterministicRegret_le_of_isRandomizedKFeasible`,
  `Papers.arxiv_2305_15558.deterministicRegret_le`.
- Finite-horizon trajectory probability space and realized high-probability regret bounds:
  `Papers.arxiv_2305_15558.TrajectorySpace`,
  `Papers.arxiv_2305_15558.trajectoryToSeq`,
  `Papers.arxiv_2305_15558.trajectoryToSeq_def`,
  `Papers.arxiv_2305_15558.trajectoryToSeq_of_mem`,
  `Papers.arxiv_2305_15558.trajectoryRegret`,
  `Papers.arxiv_2305_15558.trajectoryRegret_def`,
  `Papers.arxiv_2305_15558.randomizedRegret_trajectoryToSeq`,
  `Papers.arxiv_2305_15558.randomizedPolicyMeasure`,
  `Papers.arxiv_2305_15558.randomizedPolicyMeasure_def`,
  `Papers.arxiv_2305_15558.instIsProbabilityMeasureRandomizedPolicyMeasure`,
  `Papers.arxiv_2305_15558.integral_reservationCost_eval_randomizedPolicyMeasure`,
  `Papers.arxiv_2305_15558.randomizedRegret_prob_le`,
  `Papers.arxiv_2305_15558.randomizedRegret_prob_explicit_bound`.
- Concrete two-server intended-domain joint benchmark:
  `Papers.arxiv_2305_15558.exists_intendedDomain_joint_benchmark`.

## Source correspondence

Anchored to `MedComNet2024.tex` (`arXiv:2305.15558v2`):
- Section V.B and Appendix C: `regretUpperBound`, `deterministicRegret_le_of_isRandomizedKFeasible`,
  `deterministicRegret_le`.
- Section V.B and Appendix D: `TrajectorySpace`, `trajectoryToSeq`, `trajectoryRegret`,
  `randomizedRegret_trajectoryToSeq`, `randomizedPolicyMeasure`,
  `instIsProbabilityMeasureRandomizedPolicyMeasure`, `randomizedRegret_prob_le`,
  `randomizedRegret_prob_explicit_bound`.

## Formalization Notes

In Appendix C, the intermediate derivation invokes the shifted drift
lemma and shifts slot indices between `P^{t-1}` and `P^t`. Using the
unshifted proximal drift-plus-cost bound
(`Papers.arxiv_2305_15558.lyapunovDrift_div_le_unshifted`) together with direct three-point
proximal bounds (`Papers.arxiv_2305_15558.approxLagrangian_primalStep_le`) at the boundary slots
establishes the exact stated deterministic and high-probability regret bounds of Section V.B
unconditionally for arbitrary finite network reservation
spaces `ReservationSpace m`.
-/

public section

namespace Papers.arxiv_2305_15558

open Optimization MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace

section SumHelpers

private lemma sum_range_id_mul_two (K : ℕ) :
    2 * ∑ τ ∈ Finset.range K, (τ : ℝ) = (K : ℝ) * ((K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_range_sq_mul_six (K : ℕ) :
    6 * ∑ τ ∈ Finset.range K, (τ : ℝ) ^ 2 =
      ((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma sum_Icc_add_right (f : ℕ → ℝ) (a b τ : ℕ) :
    ∑ t ∈ Finset.Icc a b, f (t + τ) = ∑ s ∈ Finset.Icc (a + τ) (b + τ), f s := by
  refine Finset.sum_bij (fun t _ ↦ t + τ) ?_ ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_Icc] at ht ⊢
    omega
  · intro _ _ _ _ heq
    omega
  · intro s hs
    rw [Finset.mem_Icc] at hs
    exact ⟨s - τ, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro _ _
    rfl

private lemma sum_Icc_sub_pred (g : ℕ → ℝ) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b + 1) :
    ∑ s ∈ Finset.Icc a b, (g (s - 1) - g s) = g (a - 1) - g b := by
  have hbij : ∑ s ∈ Finset.Icc a b, (g (s - 1) - g s) =
      ∑ k ∈ Finset.range (b + 1 - a), (g (a - 1 + k) - g (a - 1 + (k + 1))) := by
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
      exact congrArg₂ (· - ·) (congrArg g (by omega)) (congrArg g (by omega))
  have htel : ∀ n, ∑ k ∈ Finset.range n, (g (a - 1 + k) - g (a - 1 + (k + 1))) =
      g (a - 1) - g (a - 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  have hba : a - 1 + (b + 1 - a) = b := by omega
  rw [hbij, htel, hba]

private lemma sum_Icc_one_split (f : ℕ → ℝ) {T : ℕ} (hT : 2 ≤ T) :
    ∑ s ∈ Finset.Icc 1 T, f s = f 1 + (∑ s ∈ Finset.Icc 2 (T - 1), f s) + f T := by
  have hbij : ∑ s ∈ Finset.Icc 1 T, f s = ∑ k ∈ Finset.range T, f (k + 1) := by
    refine Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Icc] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Icc] at hs₁ hs₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; rw [Finset.mem_Icc] at hs; exact congrArg f (by omega)
  have hmid : ∑ s ∈ Finset.Icc 2 (T - 1), f s = ∑ k ∈ Finset.range (T - 2), f (k + 2) := by
    refine Finset.sum_bij (fun s _ ↦ s - 2) ?_ ?_ ?_ ?_
    · intro s hs
      rw [Finset.mem_Icc] at hs
      rw [Finset.mem_range]
      omega
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [Finset.mem_Icc] at hs₁ hs₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 2, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
    · intro s hs
      rw [Finset.mem_Icc] at hs
      exact congrArg f (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, T = m + 2 := ⟨T - 2, by omega⟩
  rw [hbij, hmid]
  simp only [Nat.add_sub_cancel]
  rw [Finset.sum_range_succ, Finset.sum_range_succ' _ m]
  simp only [Nat.zero_add, Nat.add_assoc]
  ring

private lemma sum_Icc_shift_partition (f : ℕ → ℝ) {K T τ : ℕ} (hKT : K ≤ T) (hτ : τ < K) :
    ∑ s ∈ Finset.Icc 1 T, f s =
      (∑ t ∈ Finset.Icc 1 (T - K), f (t + τ)) +
        (∑ s ∈ Finset.Icc 1 τ, f s) +
        (∑ s ∈ Finset.Icc (T - K + τ + 1) T, f s) := by
  rw [sum_Icc_add_right f 1 (T - K) τ, Nat.add_comm 1 τ]
  have hdisj₁ : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) (T - K + τ)) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_Icc] at hs₁ hs₂
    omega
  have hdisj₂ :
      Disjoint (Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) (T - K + τ))
        (Finset.Icc (T - K + τ + 1) T) := by
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc] at hs₁
    rw [Finset.mem_Icc] at hs₂
    omega
  have hunion :
      (Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) (T - K + τ)) ∪ Finset.Icc (T - K + τ + 1) T =
        Finset.Icc 1 T := by
    ext s
    simp only [Finset.mem_union, Finset.mem_Icc]
    omega
  rw [← hunion, Finset.sum_union hdisj₂, Finset.sum_union hdisj₁]
  ring

private lemma mul_sum_Icc_eq_window_add_boundaries (f : ℕ → ℝ) {K T : ℕ} (hKT : K ≤ T) :
    (K : ℝ) * ∑ s ∈ Finset.Icc 1 T, f s =
      (∑ τ ∈ Finset.range K, ∑ t ∈ Finset.Icc 1 (T - K), f (t + τ)) +
        (∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 τ, f s) +
        (∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc (T - K + τ + 1) T, f s) := by
  have hconst : (K : ℝ) * ∑ s ∈ Finset.Icc 1 T, f s =
      ∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 T, f s := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hconst, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun τ hτ ↦ sum_Icc_shift_partition f hKT (Finset.mem_range.1 hτ)

private lemma sum_boundaries_le {f : ℕ → ℝ} {Θ : ℝ} {K T : ℕ} (hKT : K ≤ T)
    (hf : ∀ s, f s ≤ Θ) :
    (∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 τ, f s) +
        (∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc (T - K + τ + 1) T, f s) ≤
      (K : ℝ) ^ 2 * Θ := by
  have hleft : ∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc 1 τ, f s ≤
      ∑ τ ∈ Finset.range K, (τ : ℝ) * Θ := by
    refine Finset.sum_le_sum fun τ _ ↦ ?_
    calc ∑ s ∈ Finset.Icc 1 τ, f s
        ≤ ∑ _s ∈ Finset.Icc 1 τ, Θ := Finset.sum_le_sum fun s _ ↦ hf s
      _ = (τ : ℝ) * Θ := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hright : ∑ τ ∈ Finset.range K, ∑ s ∈ Finset.Icc (T - K + τ + 1) T, f s ≤
      ∑ τ ∈ Finset.range K, ((K : ℝ) - (τ : ℝ)) * Θ := by
    refine Finset.sum_le_sum fun τ hτ ↦ ?_
    have hτK : τ < K := Finset.mem_range.1 hτ
    have hcard : (Finset.Icc (T - K + τ + 1) T).card = K - τ := by
      rw [Nat.card_Icc]
      omega
    have hcast : ((K - τ : ℕ) : ℝ) = (K : ℝ) - (τ : ℝ) := Nat.cast_sub hτK.le
    calc ∑ s ∈ Finset.Icc (T - K + τ + 1) T, f s
        ≤ ∑ _s ∈ Finset.Icc (T - K + τ + 1) T, Θ := Finset.sum_le_sum fun s _ ↦ hf s
      _ = ((K - τ : ℕ) : ℝ) * Θ := by simp [Finset.sum_const, hcard, nsmul_eq_mul]
      _ = ((K : ℝ) - (τ : ℝ)) * Θ := by rw [hcast]
  have hcomb :
      (∑ τ ∈ Finset.range K, (τ : ℝ) * Θ) +
          (∑ τ ∈ Finset.range K, ((K : ℝ) - (τ : ℝ)) * Θ) =
        (K : ℝ) ^ 2 * Θ := by
    rw [← Finset.sum_add_distrib, show ∑ τ ∈ Finset.range K,
        ((τ : ℝ) * Θ + ((K : ℝ) - (τ : ℝ)) * Θ) = ∑ _τ ∈ Finset.range K, (K : ℝ) * Θ from
      Finset.sum_congr rfl fun _ _ ↦ by ring]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  linarith

private lemma max_zero_sq_le_sq (x : ℝ) : max 0 x ^ 2 ≤ x ^ 2 := by
  rcases le_total x 0 with hx | hx
  · simpa [max_eq_left hx] using sq_nonneg x
  · rw [max_eq_right hx]

end SumHelpers

section DeterministicRegret

/-- Explicit upper bound on the deterministic `K`-benchmark regret over horizon `T` for primal
step size `α`, dual step size `μ`, cost bound `Θ`, and per-slot budget threshold `v`. -/
noncomputable def regretUpperBound (μ α Θ v : ℝ) (K T : ℕ) : ℝ :=
  μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6) +
    ((T : ℝ) - (K : ℝ)) * ((1 / 2) * (K : ℝ) * (4 * Θ ^ 2 + v ^ 2) * μ + (Θ ^ 2 / 4) * α) +
    (K : ℝ) * ((K : ℝ) - 1) * Θ + 1 / α

theorem regretUpperBound_def (μ α Θ v : ℝ) (K T : ℕ) :
    regretUpperBound μ α Θ v K T =
      μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6) +
        ((T : ℝ) - (K : ℝ)) *
          ((1 / 2) * (K : ℝ) * (4 * Θ ^ 2 + v ^ 2) * μ + (Θ ^ 2 / 4) * α) +
        (K : ℝ) * ((K : ℝ) - 1) * Θ + 1 / α := by rfl

private lemma expectedIncurredCost_nonneg_of_simplex {N : ℕ} {m : Fin N → ℕ}
    {fV fT : Fin N → ℤ → ℝ} {P : EuclideanSpace ℝ (ReservationSpace m)}
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hP : P ∈ Optimization.stdSimplex (ReservationSpace m)) (b : ReservationSpace m) :
    0 ≤ expectedIncurredCost fV fT P b := by
  rw [expectedIncurredCost_def]
  exact Finset.sum_nonneg fun a _ ↦
    mul_nonneg ((mem_stdSimplex_iff.1 hP).1 a) (incurredCost_nonneg hfV hfT a b)

private lemma saddlePointDual_two_sq_div_add_quad_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)} {T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hμ : 0 < μ) :
    (saddlePointDual fR fV fT b v α μ P0 0 2 ^ 2 -
        saddlePointDual fR fV fT b v α μ P0 0 T ^ 2) / (2 * μ) +
      saddlePointDual fR fV fT b v α μ P0 0 T * v ≤
      (1 / 2) * μ * (4 * Θ ^ 2 + v ^ 2) := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  set lam := saddlePointDual fR fV fT b v α μ P0 0
  have hlam2_sq : lam 2 ^ 2 / (2 * μ) ≤ 2 * μ * Θ ^ 2 := by
    have hstep := saddlePointDual_add_one_sub_le hm hB hμ.le le_rfl le_rfl b v α P0
    have hlam1 : lam 1 = 0 := saddlePointDual_one fR fV fT b v α μ P0 0
    have hlam2_nn : 0 ≤ lam 2 := saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 2
    have hmax_le : max 0 (2 * Θ - v) ≤ 2 * Θ := max_le (by positivity) (by linarith)
    have hlam2_le : lam 2 ≤ 2 * μ * Θ := by
      have h1 : lam 2 ≤ μ * max 0 (2 * Θ - v) := by
        change saddlePointDual fR fV fT b v α μ P0 0 (1 + 1) ≤ _
        linarith
      linarith [mul_le_mul_of_nonneg_left hmax_le hμ.le]
    have hsq := pow_le_pow_left₀ hlam2_nn hlam2_le 2
    rw [div_le_iff₀ (by positivity : 0 < 2 * μ)]
    linarith [show (2 * μ * Θ) ^ 2 = 2 * μ * Θ ^ 2 * (2 * μ) by ring]
  have hlamT_quad : -lam T ^ 2 / (2 * μ) + lam T * v ≤ (1 / 2) * μ * v ^ 2 := by
    have hsq_nn : 0 ≤ (lam T - μ * v) ^ 2 / (2 * μ) := by positivity
    have hid : -lam T ^ 2 / (2 * μ) + lam T * v =
        (1 / 2) * μ * v ^ 2 - (lam T - μ * v) ^ 2 / (2 * μ) := by
      field_simp [hμ.ne']
      ring
    linarith
  have hsplit : (lam 2 ^ 2 - lam T ^ 2) / (2 * μ) =
      lam 2 ^ 2 / (2 * μ) + (-lam T ^ 2 / (2 * μ)) := by ring
  linarith

private lemma deterministicRegret_le_case_one {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 P_star : EuclideanSpace ℝ (ReservationSpace m)} {T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (hT1 : 1 ≤ T)
    (hP_star : IsRandomizedKFeasible fV fT b v 1 T P_star) :
    deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star T ≤
      regretUpperBound μ α Θ v 1 T := by
  obtain ⟨hP_star_mem, hP_star_feas⟩ := isRandomizedKFeasible_iff.1 hP_star
  set P_seq := saddlePointDist fR fV fT b v α μ P0 0
  set lam := saddlePointDual fR fV fT b v α μ P0 0
  set d : ℕ → ℝ := fun s ↦ expectedReservationCost fR (P_seq s) - expectedReservationCost fR P_star
  have hslot1 : d 1 ≤ (1 / (2 * α)) * (‖P_star - P0‖ ^ 2 - ‖P_star - P_seq 1‖ ^ 2) := by
    have hprim := approxLagrangian_primalStep_le hm hα le_rfl hP_star_mem fR fV fT b v μ P0 0
    simp only [Nat.sub_self, saddlePointDual_one, saddlePointDist_zero, zero_mul, add_zero] at hprim
    have hnn : 0 ≤ (1 / (2 * α)) * ‖P_seq 1 - P0‖ ^ 2 := by positivity
    change expectedReservationCost fR (P_seq 1) - expectedReservationCost fR P_star ≤ _
    linarith
  have hdiam0 : (1 / (2 * α)) * ‖P_star - P0‖ ^ 2 ≤ 1 / α := by
    have h2 := norm_sub_sq_le_two_of_mem_stdSimplex hP_star_mem hP0
    calc (1 / (2 * α)) * ‖P_star - P0‖ ^ 2
        ≤ (1 / (2 * α)) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / α := by field_simp [hα.ne']
  have hrhs_ge :
      ((T : ℝ) - 1) * ((1 / 2) * μ * (4 * Θ ^ 2 + v ^ 2)) + 1 / α ≤
        regretUpperBound μ α Θ v 1 T := by
    rw [regretUpperBound_def]
    have hT_cast : 0 ≤ (T : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
      linarith
    have hα_term : 0 ≤ ((T : ℝ) - 1) * ((Θ ^ 2 / 4) * α) := by positivity
    simp only [Nat.cast_one, sub_self, zero_mul, zero_div, mul_zero, add_zero, zero_add]
    linarith
  rcases eq_or_lt_of_le hT1 with rfl | hT_ge2
  · rw [deterministicRegret_def, show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    have hnn1 : 0 ≤ (1 / (2 * α)) * ‖P_star - P_seq 1‖ ^ 2 := by positivity
    have hd1 : d 1 ≤ 1 / α := by linarith
    exact hd1.trans (by simpa using hrhs_ge)
  · have hfeas1 (r : ℕ) (hr : r ∈ Finset.Icc 1 T) :
        expectedIncurredCost fV fT P_star (b r) - v ≤ 0 := by
      have hwin := hP_star_feas r (by rwa [Nat.sub_add_cancel hT1])
      rw [Nat.add_sub_cancel, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, one_mul] at hwin
      linarith
    have hmid_pt (s : ℕ) (hs : s ∈ Finset.Icc 2 (T - 1)) :
        d s ≤ driftConst μ Θ v / μ - lyapunovDrift lam s / μ +
          (1 / (2 * α)) * (‖P_star - P_seq (s - 1)‖ ^ 2 - ‖P_star - P_seq s‖ ^ 2) := by
      have hs_mem := Finset.mem_Icc.1 hs
      have hdrift := lyapunovDrift_div_le_unshifted hm hfV hfT hB hv hα hμ
        (by omega : 1 ≤ s) hP_star_mem b P0 0
      have hlam_nn : 0 ≤ lam s := saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 s
      have hneg := mul_nonpos_of_nonneg_of_nonpos hlam_nn
        (hfeas1 (s - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      change expectedReservationCost fR (P_seq s) - expectedReservationCost fR P_star ≤ _
      linarith
    have hmid_sum :
        ∑ s ∈ Finset.Icc 2 (T - 1), d s ≤
          ((T : ℝ) - 2) * ((1 / 2) * μ * (4 * Θ ^ 2 + v ^ 2)) +
            (lam 2 ^ 2 - lam T ^ 2) / (2 * μ) +
            (1 / (2 * α)) * (‖P_star - P_seq 1‖ ^ 2 - ‖P_star - P_seq (T - 1)‖ ^ 2) := by
      have hcard : (Finset.Icc 2 (T - 1)).card = T - 2 := by rw [Nat.card_Icc]; omega
      have hcast : ((T - 2 : ℕ) : ℝ) = (T : ℝ) - 2 := by
        rw [Nat.cast_sub hT_ge2]
        norm_num
      have hdr := sum_lyapunovDrift_Icc lam (a := 2) (b := T - 1) (by omega)
      rw [show T - 1 + 1 = T by omega] at hdr
      have hprox := sum_Icc_sub_pred (fun s ↦ ‖P_star - P_seq s‖ ^ 2)
        (a := 2) (b := T - 1) (by omega) (by omega)
      have hconst : driftConst μ Θ v / μ = (1 / 2) * μ * (4 * Θ ^ 2 + v ^ 2) := by
        rw [driftConst_def]; field_simp [hμ.ne']
      calc ∑ s ∈ Finset.Icc 2 (T - 1), d s
          ≤ ∑ s ∈ Finset.Icc 2 (T - 1),
              (driftConst μ Θ v / μ - lyapunovDrift lam s / μ +
                (1 / (2 * α)) * (‖P_star - P_seq (s - 1)‖ ^ 2 - ‖P_star - P_seq s‖ ^ 2)) :=
            Finset.sum_le_sum hmid_pt
        _ = (∑ _s ∈ Finset.Icc 2 (T - 1), driftConst μ Θ v / μ) -
              (∑ s ∈ Finset.Icc 2 (T - 1), lyapunovDrift lam s) / μ +
              (1 / (2 * α)) *
                ∑ s ∈ Finset.Icc 2 (T - 1),
                  (‖P_star - P_seq (s - 1)‖ ^ 2 - ‖P_star - P_seq s‖ ^ 2) := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              show (∑ s ∈ Finset.Icc 2 (T - 1), lyapunovDrift lam s / μ) =
                (∑ s ∈ Finset.Icc 2 (T - 1), lyapunovDrift lam s) / μ from
                (Finset.sum_div _ _ _).symm]
        _ = ((T : ℝ) - 2) * ((1 / 2) * μ * (4 * Θ ^ 2 + v ^ 2)) +
              (lam 2 ^ 2 - lam T ^ 2) / (2 * μ) +
              (1 / (2 * α)) * (‖P_star - P_seq 1‖ ^ 2 - ‖P_star - P_seq (T - 1)‖ ^ 2) := by
            simp only [Finset.sum_const, hcard, nsmul_eq_mul, hcast, hdr, hprox, hconst]
            ring
    have hslotT :
        d T ≤ lam T * v +
          (1 / (2 * α)) * (‖P_star - P_seq (T - 1)‖ ^ 2 - ‖P_star - P_seq T‖ ^ 2) := by
      have hprim := approxLagrangian_primalStep_le hm hα hT1 hP_star_mem fR fV fT b v μ P0 0
      have hlamT : 0 ≤ lam T := saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 T
      have hPT : P_seq T ∈ Optimization.stdSimplex (ReservationSpace m) :=
        saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ 0 T
      have hE_nn := expectedIncurredCost_nonneg_of_simplex hfV hfT hPT (b (T - 1))
      have hstar_le := mul_nonpos_of_nonneg_of_nonpos hlamT
        (hfeas1 (T - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      have hPT_ge : -lam T * v ≤ lam T * (expectedIncurredCost fV fT (P_seq T) (b (T - 1)) - v) :=
        by nlinarith
      have hstep_nn : 0 ≤ (1 / (2 * α)) * ‖P_seq T - P_seq (T - 1)‖ ^ 2 := by positivity
      change expectedReservationCost fR (P_seq T) - expectedReservationCost fR P_star ≤ _
      linarith
    have hcomb_lam := saddlePointDual_two_sq_div_add_quad_le hm hB hv hμ
      (b := b) (α := α) (P0 := P0) (T := T)
    have hPT_nn : 0 ≤ (1 / (2 * α)) * ‖P_star - P_seq T‖ ^ 2 := by positivity
    rw [deterministicRegret_def, sum_Icc_one_split d hT_ge2]
    linarith

private lemma dual_residual_window_sum_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 P_star : EuclideanSpace ℝ (ReservationSpace m)} {K T t : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hμ : 0 < μ)
    (hK1 : 1 ≤ K) (ht : t ∈ Finset.Icc 1 (T - K))
    (hP_star : IsRandomizedKFeasible fV fT b v K T P_star) :
    ∑ τ ∈ Finset.range K,
        saddlePointDual fR fV fT b v α μ P0 0 (t + τ) *
          (expectedIncurredCost fV fT P_star (b (t + τ - 1)) - v) ≤
      (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  obtain ⟨hP_star_mem, hP_star_feas⟩ := isRandomizedKFeasible_iff.1 hP_star
  set lam := saddlePointDual fR fV fT b v α μ P0 0
  set z : ℕ → ℝ := fun τ ↦ expectedIncurredCost fV fT P_star (b (t + τ - 1)) - v
  have ht_mem := Finset.mem_Icc.1 ht
  have ht1 : 1 ≤ t := ht_mem.1
  have hz_lb (τ : ℕ) : -v ≤ z τ := by
    have hnn := expectedIncurredCost_nonneg_of_simplex hfV hfT hP_star_mem (b (t + τ - 1))
    dsimp only [z]
    linarith
  have hz_ub (τ : ℕ) : z τ ≤ max 0 (2 * Θ - v) := by
    have hub : expectedIncurredCost fV fT P_star (b (t + τ - 1)) ≤ 2 * Θ :=
      (le_abs_self _).trans (abs_expectedIncurredCost_le hB hP_star_mem (b (t + τ - 1)))
    exact (by dsimp only [z]; linarith : z τ ≤ 2 * Θ - v).trans (le_max_right 0 (2 * Θ - v))
  have hmax_sq : max 0 (2 * Θ - v) ^ 2 ≤ 4 * Θ ^ 2 + v ^ 2 :=
    (max_zero_sq_le_sq (2 * Θ - v)).trans (by nlinarith)
  have hsum_id :
      ∑ τ ∈ Finset.range K, (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) =
        (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) := by
    have hmul : ∑ τ ∈ Finset.range K, (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) =
        (∑ τ ∈ Finset.range K, (τ : ℝ)) * (μ * (4 * Θ ^ 2 + v ^ 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul]
    linarith [congrArg (fun x ↦ (1 / 2 : ℝ) * x * (μ * (4 * Θ ^ 2 + v ^ 2)))
      (sum_range_id_mul_two K)]
  rcases eq_or_lt_of_le ht1 with rfl | ht2
  · calc ∑ τ ∈ Finset.range K, lam (1 + τ) * z τ
        ≤ ∑ τ ∈ Finset.range K, (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          refine Finset.sum_le_sum fun τ _ ↦ ?_
          have hlam_nn : 0 ≤ lam (1 + τ) :=
            saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 (1 + τ)
          rcases le_or_gt (z τ) 0 with hz0 | hz0
          · exact (mul_nonpos_of_nonneg_of_nonpos hlam_nn hz0).trans (by positivity)
          · have hlam_le := saddlePointDual_add_le hm hB hμ.le le_rfl le_rfl b v α P0 τ
            have hlam1 : lam 1 = 0 := saddlePointDual_one fR fV fT b v α μ P0 0
            have h1 : lam (1 + τ) ≤ (τ : ℝ) * (μ * max 0 (2 * Θ - v)) := by
              change saddlePointDual fR fV fT b v α μ P0 0 (1 + τ) ≤ _
              linarith
            calc lam (1 + τ) * z τ
                ≤ ((τ : ℝ) * (μ * max 0 (2 * Θ - v))) * max 0 (2 * Θ - v) :=
                  mul_le_mul h1 (hz_ub τ) hz0.le (by positivity)
              _ = (τ : ℝ) * μ * max 0 (2 * Θ - v) ^ 2 := by ring
              _ ≤ (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) :=
                  mul_le_mul_of_nonneg_left hmax_sq (by positivity)
      _ = (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) := hsum_id
  · have hpt (τ : ℕ) :
        lam (t + τ) * z τ ≤ lam t * z τ + (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
      rcases le_or_gt 0 (z τ) with hz0 | hz0
      · have hmul := mul_le_mul_of_nonneg_right
          (saddlePointDual_add_le hm hB hμ.le le_rfl ht1 b v α P0 τ) hz0
        have hprod : max 0 (2 * Θ - v) * z τ ≤ max 0 (2 * Θ - v) ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (hz_ub τ) (le_max_left 0 _)
        have hterm : (τ : ℝ) * (μ * max 0 (2 * Θ - v)) * z τ ≤
            (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          calc (τ : ℝ) * (μ * max 0 (2 * Θ - v)) * z τ
              = (τ : ℝ) * μ * (max 0 (2 * Θ - v) * z τ) := by ring
            _ ≤ (τ : ℝ) * μ * max 0 (2 * Θ - v) ^ 2 :=
                mul_le_mul_of_nonneg_left hprod (by positivity)
            _ ≤ (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) :=
                mul_le_mul_of_nonneg_left hmax_sq (by positivity)
        change saddlePointDual fR fV fT b v α μ P0 0 (t + τ) * z τ ≤ _
        linarith
      · have hmul := mul_le_mul_of_nonpos_right
          (saddlePointDual_add_ge_sub hm hfV hfT hμ.le ht1 fR b v α P0 0 τ) hz0.le
        have hv_sq : v * (-z τ) ≤ 4 * Θ ^ 2 + v ^ 2 := by nlinarith [hz_lb τ]
        have hterm : -((τ : ℝ) * (μ * v)) * z τ ≤ (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          calc -((τ : ℝ) * (μ * v)) * z τ
              = (τ : ℝ) * μ * (v * (-z τ)) := by ring
            _ ≤ (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) :=
                mul_le_mul_of_nonneg_left hv_sq (by positivity)
        change saddlePointDual fR fV fT b v α μ P0 0 (t + τ) * z τ ≤ _
        linarith
    have hfeas_win : ∑ τ ∈ Finset.range K, z τ ≤ 0 := by
      have hwin := hP_star_feas (t - 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
      have hbij : ∑ τ ∈ Finset.range K, expectedIncurredCost fV fT P_star (b (t + τ - 1)) =
          ∑ k ∈ Finset.Icc (t - 1) (t - 1 + K - 1), expectedIncurredCost fV fT P_star (b k) := by
        refine Finset.sum_bij (fun τ _ ↦ t - 1 + τ) ?_ ?_ ?_ ?_
        · intro τ hτ; rw [Finset.mem_range] at hτ; rw [Finset.mem_Icc]; omega
        · intro _ _ _ _ heq; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          exact ⟨k - (t - 1), Finset.mem_range.2 (by omega), by omega⟩
        · intro τ _
          exact congrArg (fun idx ↦ expectedIncurredCost fV fT P_star (b idx)) (by omega)
      dsimp only [z]
      rw [Finset.sum_sub_distrib, hbij]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      linarith
    have hlam_t_nn : 0 ≤ lam t := saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 t
    calc ∑ τ ∈ Finset.range K, lam (t + τ) * z τ
        ≤ ∑ τ ∈ Finset.range K, (lam t * z τ + (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2)) :=
          Finset.sum_le_sum fun τ _ ↦ hpt τ
      _ = lam t * (∑ τ ∈ Finset.range K, z τ) +
            ∑ τ ∈ Finset.range K, (τ : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 0 + (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          rw [hsum_id]
          linarith [mul_nonpos_of_nonneg_of_nonpos hlam_t_nn hfeas_win]
      _ = (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) := zero_add _

private lemma sum_lyapunovDrift_window_neg_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)} {K T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hμ : 0 < μ) :
    -(∑ t ∈ Finset.Icc 1 (T - K), ∑ τ ∈ Finset.range K,
        lyapunovDrift (saddlePointDual fR fV fT b v α μ P0 0) (t + τ) / μ) ≤
      μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6) := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  set lam := saddlePointDual fR fV fT b v α μ P0 0
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  have hτ_bound (τ : ℕ) :
      -(∑ t ∈ Finset.Icc 1 (T - K), lyapunovDrift lam (t + τ) / μ) ≤
        μ * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 := by
    rw [← Finset.sum_div, sum_Icc_add_right (lyapunovDrift lam) 1 (T - K) τ,
      sum_lyapunovDrift_Icc lam (by omega)]
    have hlam_nn : 0 ≤ lam (1 + τ) :=
      saddlePointDual_nonneg le_rfl fR fV fT b v α μ P0 (1 + τ)
    have hlam_up := saddlePointDual_add_le hm hB hμ.le le_rfl le_rfl b v α P0 τ
    have hlam1 : lam 1 = 0 := saddlePointDual_one fR fV fT b v α μ P0 0
    have hmax_le : max 0 (2 * Θ - v) ≤ 2 * Θ + v := max_le (by positivity) (by linarith)
    have hlam_le : lam (1 + τ) ≤ (τ : ℝ) * μ * (2 * Θ + v) := by
      have h1 : lam (1 + τ) ≤ (τ : ℝ) * (μ * max 0 (2 * Θ - v)) := by
        change saddlePointDual fR fV fT b v α μ P0 0 (1 + τ) ≤ _
        linarith
      linarith [mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hmax_le hμ.le) (by positivity : (0 : ℝ) ≤ τ)]
    have hsq := pow_le_pow_left₀ hlam_nn hlam_le 2
    have hdiv_le :
        -((1 / 2) * (lam (T - K + τ + 1) ^ 2 - lam (1 + τ) ^ 2) / μ) ≤
          lam (1 + τ) ^ 2 / (2 * μ) := by
      have hsq_end : 0 ≤ lam (T - K + τ + 1) ^ 2 / (2 * μ) := by positivity
      have hid : -((1 / 2) * (lam (T - K + τ + 1) ^ 2 - lam (1 + τ) ^ 2) / μ) =
          lam (1 + τ) ^ 2 / (2 * μ) - lam (T - K + τ + 1) ^ 2 / (2 * μ) := by
        field_simp [hμ.ne']
        ring
      linarith
    have hhalf : lam (1 + τ) ^ 2 / (2 * μ) ≤ μ * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * μ)]
      have hrhs_nn : 0 ≤ μ ^ 2 * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 := by positivity
      linarith [show ((τ : ℝ) * μ * (2 * Θ + v)) ^ 2 =
          μ ^ 2 * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 by ring,
        show μ * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 * (2 * μ) =
          2 * (μ ^ 2 * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2) by ring]
    exact hdiv_le.trans hhalf
  calc ∑ τ ∈ Finset.range K, -(∑ t ∈ Finset.Icc 1 (T - K), lyapunovDrift lam (t + τ) / μ)
      ≤ ∑ τ ∈ Finset.range K, μ * (2 * Θ + v) ^ 2 * (τ : ℝ) ^ 2 :=
        Finset.sum_le_sum fun τ _ ↦ hτ_bound τ
    _ = μ * (2 * Θ + v) ^ 2 * (∑ τ ∈ Finset.range K, (τ : ℝ) ^ 2) := by rw [← Finset.mul_sum]
    _ = μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6) := by
        congr 1
        linarith [sum_range_sq_mul_six K]

private lemma sum_proximal_window_le {N : ℕ} {m : Fin N → ℕ}
    {P_seq : ℕ → EuclideanSpace ℝ (ReservationSpace m)}
    {P_star : EuclideanSpace ℝ (ReservationSpace m)} {α : ℝ} {K T : ℕ}
    (hα : 0 < α) (hP_star : P_star ∈ Optimization.stdSimplex (ReservationSpace m))
    (hPs : ∀ s, P_seq s ∈ Optimization.stdSimplex (ReservationSpace m)) :
    (1 / (2 * α)) *
        ∑ t ∈ Finset.Icc 1 (T - K), ∑ τ ∈ Finset.range K,
          (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) ≤
      (K : ℝ) / α := by
  rw [Finset.sum_comm]
  have hτ_prox (τ : ℕ) :
      ∑ t ∈ Finset.Icc 1 (T - K),
          (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) ≤ 2 := by
    rw [sum_Icc_add_right (fun s ↦ ‖P_star - P_seq (s - 1)‖ ^ 2 - ‖P_star - P_seq s‖ ^ 2)
        1 (T - K) τ,
      sum_Icc_sub_pred (fun s ↦ ‖P_star - P_seq s‖ ^ 2)
        (a := 1 + τ) (b := T - K + τ) (by omega) (by omega),
      show 1 + τ - 1 = τ by omega]
    linarith [norm_sub_sq_le_two_of_mem_stdSimplex hP_star (hPs τ),
      sq_nonneg ‖P_star - P_seq (T - K + τ)‖]
  have hsum2 :
      ∑ τ ∈ Finset.range K,
          ∑ t ∈ Finset.Icc 1 (T - K),
            (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) ≤
        (K : ℝ) * 2 := by
    calc ∑ τ ∈ Finset.range K,
          ∑ t ∈ Finset.Icc 1 (T - K),
            (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2)
        ≤ ∑ _τ ∈ Finset.range K, (2 : ℝ) := Finset.sum_le_sum fun τ _ ↦ hτ_prox τ
      _ = (K : ℝ) * 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  calc (1 / (2 * α)) *
        ∑ τ ∈ Finset.range K,
          ∑ t ∈ Finset.Icc 1 (T - K),
            (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2)
      ≤ (1 / (2 * α)) * ((K : ℝ) * 2) := mul_le_mul_of_nonneg_left hsum2 (by positivity)
    _ = (K : ℝ) / α := by field_simp [hα.ne']

/-- Upper bound on `deterministicRegret` over horizon `T` (`1 ≤ K ≤ T`) against any randomized
`K`-feasible stationary comparator `P_star` along the `saddlePointDist` trajectory initialized at
`lam1 = 0`. -/
theorem deterministicRegret_le_of_isRandomizedKFeasible {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 P_star : EuclideanSpace ℝ (ReservationSpace m)} {K T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hP_star : IsRandomizedKFeasible fV fT b v K T P_star) :
    deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star T ≤
      regretUpperBound μ α Θ v K T := by
  rcases eq_or_lt_of_le hK1 with rfl | hK2
  · exact deterministicRegret_le_case_one hm hfV hfT hB hv hα hμ hP0 hKT hP_star
  · have := nonempty_reservationSpace hm
    have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
    have hP_star_mem : P_star ∈ Optimization.stdSimplex (ReservationSpace m) :=
      (isRandomizedKFeasible_iff.1 hP_star).1
    set P_seq := saddlePointDist fR fV fT b v α μ P0 0
    set lam := saddlePointDual fR fV fT b v α μ P0 0
    set d : ℕ → ℝ := fun s ↦
      expectedReservationCost fR (P_seq s) - expectedReservationCost fR P_star
    have hPs (s : ℕ) : P_seq s ∈ Optimization.stdSimplex (ReservationSpace m) :=
      saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ 0 s
    have hd_le (s : ℕ) : d s ≤ Θ :=
      (le_abs_self _).trans (abs_expectedReservationCost_sub_le hfR hB (hPs s) hP_star_mem)
    have hK_real2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
    rcases eq_or_lt_of_le hKT with rfl | hK_lt_T
    · rw [deterministicRegret_def, regretUpperBound_def]
      have hsum_le : ∑ s ∈ Finset.Icc 1 K, d s ≤ (K : ℝ) * Θ := by
        calc ∑ s ∈ Finset.Icc 1 K, d s
            ≤ ∑ _s ∈ Finset.Icc 1 K, Θ := Finset.sum_le_sum fun s _ ↦ hd_le s
          _ = (K : ℝ) * Θ := by simp [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hKK : (K : ℝ) * Θ ≤ (K : ℝ) * ((K : ℝ) - 1) * Θ := by
        have hKΘ : 0 ≤ (K : ℝ) * Θ := by positivity
        have hid : (K : ℝ) * ((K : ℝ) - 1) * Θ - (K : ℝ) * Θ =
            ((K : ℝ) * Θ) * ((K : ℝ) - 2) := by ring
        nlinarith
      have hterm1 : 0 ≤ μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6) := by
        have hpoly : 0 ≤ ((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6 := by nlinarith
        positivity
      have hterm4 : 0 ≤ 1 / α := by positivity
      simp only [sub_self, zero_mul]
      linarith
    · have hwin_t (t : ℕ) (ht : t ∈ Finset.Icc 1 (T - K)) :
          ∑ τ ∈ Finset.range K, d (t + τ) ≤
            (1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2) -
              ∑ τ ∈ Finset.range K, lyapunovDrift lam (t + τ) / μ +
              (1 / (2 * α)) *
                ∑ τ ∈ Finset.range K,
                  (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) := by
        have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
        have hstep (τ : ℕ) :
            d (t + τ) ≤ driftConst μ Θ v / μ - lyapunovDrift lam (t + τ) / μ +
              lam (t + τ) * (expectedIncurredCost fV fT P_star (b (t + τ - 1)) - v) +
              (1 / (2 * α)) *
                (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) := by
          have hdr := lyapunovDrift_div_le_unshifted hm hfV hfT hB hv hα hμ
            (by omega : 1 ≤ t + τ) hP_star_mem b P0 0
          change expectedReservationCost fR (P_seq (t + τ)) - expectedReservationCost fR P_star ≤ _
          linarith
        have hdual_win := dual_residual_window_sum_le hm hfV hfT hB hv hμ hK1 ht hP_star
          (α := α) (P0 := P0)
        have hdr_const :
            ∑ _τ ∈ Finset.range K, driftConst μ Θ v / μ =
              (1 / 2) * (K : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, driftConst_def]
          field_simp [hμ.ne']
        calc ∑ τ ∈ Finset.range K, d (t + τ)
            ≤ ∑ τ ∈ Finset.range K,
                (driftConst μ Θ v / μ - lyapunovDrift lam (t + τ) / μ +
                  lam (t + τ) * (expectedIncurredCost fV fT P_star (b (t + τ - 1)) - v) +
                  (1 / (2 * α)) *
                    (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2)) :=
              Finset.sum_le_sum fun τ _ ↦ hstep τ
          _ = (∑ _τ ∈ Finset.range K, driftConst μ Θ v / μ) -
                (∑ τ ∈ Finset.range K, lyapunovDrift lam (t + τ) / μ) +
                (∑ τ ∈ Finset.range K,
                  lam (t + τ) * (expectedIncurredCost fV fT P_star (b (t + τ - 1)) - v)) +
                (1 / (2 * α)) *
                  ∑ τ ∈ Finset.range K,
                    (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.mul_sum]
          _ ≤ (1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2) -
                ∑ τ ∈ Finset.range K, lyapunovDrift lam (t + τ) / μ +
                (1 / (2 * α)) *
                  ∑ τ ∈ Finset.range K,
                    (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) := by
              rw [hdr_const]
              linarith [show (1 / 2) * (K : ℝ) * μ * (4 * Θ ^ 2 + v ^ 2) +
                  (1 / 2) * (K : ℝ) * ((K : ℝ) - 1) * μ * (4 * Θ ^ 2 + v ^ 2) =
                  (1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2) by ring]
      have hdr_double := sum_lyapunovDrift_window_neg_le hm hB hv hμ
        (b := b) (α := α) (P0 := P0) (K := K) (T := T)
      have hprox_double := sum_proximal_window_le hα hP_star_mem hPs (K := K) (T := T)
      have hdouble_d :
          ∑ τ ∈ Finset.range K, ∑ t ∈ Finset.Icc 1 (T - K), d (t + τ) ≤
            μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6) +
              ((T : ℝ) - (K : ℝ)) * ((1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2)) +
              (K : ℝ) / α := by
        rw [Finset.sum_comm]
        have hcard_TK : (Finset.Icc 1 (T - K)).card = T - K := by rw [Nat.card_Icc]; omega
        have hcast_TK : ((T - K : ℕ) : ℝ) = (T : ℝ) - (K : ℝ) := Nat.cast_sub hKT
        calc ∑ t ∈ Finset.Icc 1 (T - K), ∑ τ ∈ Finset.range K, d (t + τ)
            ≤ ∑ t ∈ Finset.Icc 1 (T - K),
                ((1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2) -
                  ∑ τ ∈ Finset.range K, lyapunovDrift lam (t + τ) / μ +
                  (1 / (2 * α)) *
                    ∑ τ ∈ Finset.range K,
                      (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2)) :=
              Finset.sum_le_sum hwin_t
          _ = ((T : ℝ) - (K : ℝ)) * ((1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2)) -
                (∑ t ∈ Finset.Icc 1 (T - K), ∑ τ ∈ Finset.range K,
                  lyapunovDrift lam (t + τ) / μ) +
                (1 / (2 * α)) *
                  ∑ t ∈ Finset.Icc 1 (T - K), ∑ τ ∈ Finset.range K,
                    (‖P_star - P_seq (t + τ - 1)‖ ^ 2 - ‖P_star - P_seq (t + τ)‖ ^ 2) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard_TK,
                nsmul_eq_mul, hcast_TK, ← Finset.mul_sum]
          _ ≤ μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6) +
                ((T : ℝ) - (K : ℝ)) * ((1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2)) +
                (K : ℝ) / α := by linarith
      have hpart := mul_sum_Icc_eq_window_add_boundaries d hKT
      have hbound := sum_boundaries_le hKT hd_le
      have hK_pos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hmul_K :
          (K : ℝ) * deterministicRegret fR P_seq P_star T ≤
            (K : ℝ) * regretUpperBound μ α Θ v K T := by
        rw [deterministicRegret_def, hpart, regretUpperBound_def]
        have hTK_nn : 0 ≤ (T : ℝ) - (K : ℝ) := by
          have : (K : ℝ) ≤ (T : ℝ) := by exact_mod_cast hKT
          linarith
        have hα_extra : 0 ≤ (K : ℝ) * (((T : ℝ) - (K : ℝ)) * ((Θ ^ 2 / 4) * α)) := by positivity
        have hΘ_extra : (K : ℝ) ^ 2 * Θ ≤ (K : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) * Θ) := by
          have h1 : 0 ≤ (K : ℝ) ^ 2 * Θ := by positivity
          have h2 : (K : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) * Θ) - (K : ℝ) ^ 2 * Θ =
              (K : ℝ) ^ 2 * Θ * ((K : ℝ) - 2) := by ring
          nlinarith
        have hexpand :
            (K : ℝ) *
                (μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6) +
                  ((T : ℝ) - (K : ℝ)) *
                    ((1 / 2) * (K : ℝ) * (4 * Θ ^ 2 + v ^ 2) * μ + (Θ ^ 2 / 4) * α) +
                  (K : ℝ) * ((K : ℝ) - 1) * Θ + 1 / α) =
              μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (K : ℝ) * (2 * (K : ℝ) - 1) / 6) +
                ((T : ℝ) - (K : ℝ)) * ((1 / 2) * (K : ℝ) ^ 2 * μ * (4 * Θ ^ 2 + v ^ 2)) +
                (K : ℝ) * (((T : ℝ) - (K : ℝ)) * ((Θ ^ 2 / 4) * α)) +
                (K : ℝ) * ((K : ℝ) * ((K : ℝ) - 1) * Θ) + (K : ℝ) / α := by
          field_simp [hK_pos.ne']
          ring
        rw [hexpand]
        linarith
      exact le_of_mul_le_mul_left hmul_K hK_pos

/-- Upper bound on the deterministic `K`-benchmark regret over horizon `T` (`1 ≤ K ≤ T`) for the
sequence of reservation distributions generated by the online saddle-point algorithm initialized at
`lam1 = 0` against an optimal randomized `K`-benchmark `P_star`. -/
theorem deterministicRegret_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ : ℝ}
    {P0 P_star : EuclideanSpace ℝ (ReservationSpace m)} {K T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hP_star : IsRandomizedKOptimal fR fV fT b v K T P_star) :
    deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star T ≤
      μ * (2 * Θ + v) ^ 2 * (((K : ℝ) - 1) * (2 * (K : ℝ) - 1) / 6) +
        ((T : ℝ) - (K : ℝ)) *
          ((1 / 2) * (K : ℝ) * (4 * Θ ^ 2 + v ^ 2) * μ + (Θ ^ 2 / 4) * α) +
        (K : ℝ) * ((K : ℝ) - 1) * Θ + 1 / α := by
  rw [← regretUpperBound_def]
  exact deterministicRegret_le_of_isRandomizedKFeasible hm hfR hfV hfT hB hv hα hμ hP0 hK1 hKT
    (isRandomizedKOptimal_iff.1 hP_star).1

end DeterministicRegret

section TrajectoryMeasureAndConcentration

/-- Product sample space `∏ t : Set.Icc 1 T, ReservationSpace m` of network reservation
trajectories over finite horizon `{1, ..., T}`. -/
abbrev TrajectorySpace {N : ℕ} (m : Fin N → ℕ) (T : ℕ) : Type :=
  ∀ _ : Set.Icc 1 T, ReservationSpace m

/-- Extension of a finite-horizon trajectory `ω : TrajectorySpace m T` to a full sequence
`ℕ → ReservationSpace m` taking value `defaultA` outside `Set.Icc 1 T`. -/
def trajectoryToSeq {N : ℕ} {m : Fin N → ℕ} {T : ℕ} (defaultA : ReservationSpace m)
    (ω : TrajectorySpace m T) (t : ℕ) : ReservationSpace m :=
  if ht : t ∈ Set.Icc 1 T then ω ⟨t, ht⟩ else defaultA

theorem trajectoryToSeq_def {N : ℕ} {m : Fin N → ℕ} {T : ℕ} (defaultA : ReservationSpace m)
    (ω : TrajectorySpace m T) (t : ℕ) :
    trajectoryToSeq defaultA ω t =
      if ht : t ∈ Set.Icc 1 T then ω ⟨t, ht⟩ else defaultA := by rfl

@[simp, grind =]
theorem trajectoryToSeq_of_mem {N : ℕ} {m : Fin N → ℕ} {T : ℕ} (defaultA : ReservationSpace m)
    (ω : TrajectorySpace m T) {t : ℕ} (ht : t ∈ Set.Icc 1 T) :
    trajectoryToSeq defaultA ω t = ω ⟨t, ht⟩ := by
  simp [trajectoryToSeq_def, ht]

private lemma sum_Icc_trajectoryToSeq {N : ℕ} {m : Fin N → ℕ} {T : ℕ}
    (defaultA : ReservationSpace m) (ω : TrajectorySpace m T)
    (g : ReservationSpace m → ℕ → ℝ) :
    ∑ s ∈ Finset.Icc 1 T, g (trajectoryToSeq defaultA ω s) s =
      ∑ t : Set.Icc 1 T, g (ω t) t.1 := by
  refine (Finset.sum_bij (fun (t : Set.Icc 1 T) _ ↦ (t : ℕ)) ?_ ?_ ?_ ?_).symm
  · intro t _
    exact Finset.mem_Icc.2 t.2
  · intro _ _ _ _ heq
    exact Subtype.ext heq
  · intro s hs
    exact ⟨⟨s, Finset.mem_Icc.1 hs⟩, Finset.mem_univ _, rfl⟩
  · intro t _
    rw [trajectoryToSeq_of_mem defaultA ω t.2]

/-- Realized `K`-benchmark regret `∑ t : Set.Icc 1 T, (C_R(ω t) - C_R(A_star))` of a finite-horizon
reservation trajectory `ω : TrajectorySpace m T` against static benchmark `A_star`. -/
def trajectoryRegret {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ) {T : ℕ}
    (ω : TrajectorySpace m T) (A_star : ReservationSpace m) : ℝ :=
  ∑ t : Set.Icc 1 T, (reservationCost fR (ω t) - reservationCost fR A_star)

theorem trajectoryRegret_def {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ) {T : ℕ}
    (ω : TrajectorySpace m T) (A_star : ReservationSpace m) :
    trajectoryRegret fR ω A_star =
      ∑ t : Set.Icc 1 T, (reservationCost fR (ω t) - reservationCost fR A_star) := by rfl

/-- Extending `ω : TrajectorySpace m T` via `trajectoryToSeq defaultA ω` preserves realized
`randomizedRegret` over `{1, ..., T}` regardless of `defaultA`. -/
@[simp, grind =]
theorem randomizedRegret_trajectoryToSeq {N : ℕ} {m : Fin N → ℕ} (fR : Fin N → ℤ → ℝ) {T : ℕ}
    (defaultA : ReservationSpace m) (ω : TrajectorySpace m T) (A_star : ReservationSpace m) :
    randomizedRegret fR (trajectoryToSeq defaultA ω) A_star T = trajectoryRegret fR ω A_star := by
  rw [randomizedRegret_def, trajectoryRegret_def]
  exact sum_Icc_trajectoryToSeq defaultA ω fun a _ ↦
    reservationCost fR a - reservationCost fR A_star

/-- Product probability measure on `TrajectorySpace m T` drawing each slot-`t` reservation `ω t`
independently from `simplexToPMF (saddlePointDist fR fV fT b v α μ P0 lam1 t.1) ...`. -/
noncomputable def randomizedPolicyMeasure {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    {P0 : EuclideanSpace ℝ (ReservationSpace m)}
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (lam1 : ℝ) (T : ℕ) : MeasureTheory.Measure (TrajectorySpace m T) :=
  MeasureTheory.Measure.pi fun t : Set.Icc 1 T ↦
    (simplexToPMF (saddlePointDist fR fV fT b v α μ P0 lam1 t.1)
      (saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ lam1 t.1)).toMeasure

theorem randomizedPolicyMeasure_def {N : ℕ} {m : Fin N → ℕ} (hm : ∀ n, 1 ≤ m n)
    (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    {P0 : EuclideanSpace ℝ (ReservationSpace m)}
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (lam1 : ℝ) (T : ℕ) :
    randomizedPolicyMeasure hm fR fV fT b v α μ hP0 lam1 T =
      MeasureTheory.Measure.pi fun t : Set.Icc 1 T ↦
        (simplexToPMF (saddlePointDist fR fV fT b v α μ P0 lam1 t.1)
          (saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ lam1 t.1)).toMeasure := by rfl

/-- Product probability-measure instance for `randomizedPolicyMeasure` on `TrajectorySpace m T`. -/
instance instIsProbabilityMeasureRandomizedPolicyMeasure {N : ℕ} {m : Fin N → ℕ}
    (hm : ∀ n, 1 ≤ m n) (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    {P0 : EuclideanSpace ℝ (ReservationSpace m)}
      (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (lam1 : ℝ) (T : ℕ) :
    MeasureTheory.IsProbabilityMeasure
      (randomizedPolicyMeasure hm fR fV fT b v α μ hP0 lam1 T) := by
  rw [randomizedPolicyMeasure_def]
  infer_instance

/-- Coordinate expectation identity: under `randomizedPolicyMeasure`, the expected slot-`t`
reservation cost `∫ ω, reservationCost fR (ω t)` equals `expectedReservationCost fR` at
`saddlePointDist ... t.1`. -/
theorem integral_reservationCost_eval_randomizedPolicyMeasure {N : ℕ} {m : Fin N → ℕ}
    (hm : ∀ n, 1 ≤ m n) (fR fV fT : Fin N → ℤ → ℝ) (b : ℕ → ReservationSpace m) (v α μ : ℝ)
    {P0 : EuclideanSpace ℝ (ReservationSpace m)}
      (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m))
    (lam1 : ℝ) {T : ℕ} (t : Set.Icc 1 T) :
    ∫ ω, reservationCost fR (ω t)
        ∂(randomizedPolicyMeasure hm fR fV fT b v α μ hP0 lam1 T) =
      expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 t.1) := by
  rw [randomizedPolicyMeasure_def]
  set ν : ∀ s : Set.Icc 1 T, Measure (ReservationSpace m) := fun s ↦
    (simplexToPMF (saddlePointDist fR fV fT b v α μ P0 lam1 s.1)
      (saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ lam1 s.1)).toMeasure
  have hmp := measurePreserving_eval ν t
  have hmeas_eval : AEMeasurable (Function.eval t) (Measure.pi ν) :=
    (measurable_pi_apply t).aemeasurable
  have hmeas_cost : AEStronglyMeasurable (reservationCost (m := m) fR)
      (Measure.map (Function.eval t) (Measure.pi ν)) :=
    Measurable.of_discrete.aestronglyMeasurable
  calc ∫ ω, reservationCost fR (ω t) ∂Measure.pi ν
      = ∫ a, reservationCost fR a ∂Measure.map (Function.eval t) (Measure.pi ν) :=
        (integral_map hmeas_eval hmeas_cost).symm
    _ = ∫ a, reservationCost fR a ∂ν t := by rw [hmp.map_eq]
    _ = expectedReservationCost fR (saddlePointDist fR fV fT b v α μ P0 lam1 t.1) :=
        integral_reservationCost_simplexToPMF fR _ _

/-- High-probability `K`-benchmark regret comparison: with probability at least `1 - δ`
(`0 < δ < 1`) under `randomizedPolicyMeasure` initialized at `lam1 = 0`, realized
`trajectoryRegret` exceeds `deterministicRegret` by at most `√(2 * log (δ⁻¹) * T * Θ ^ 2)`. -/
theorem randomizedRegret_prob_le {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ δ : ℝ}
    {P0 P_star : EuclideanSpace ℝ (ReservationSpace m)} {A_star : ReservationSpace m}
    {K T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hB : IsCostBounded m fR fV fT Θ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hP_star : IsRandomizedKOptimal fR fV fT b v K T P_star)
    (hA_star : IsDeterministicKOptimal fR fV fT b v K T A_star) :
    1 - δ ≤
      (randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 T).real
        {ω | trajectoryRegret fR ω A_star ≤
          deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star T +
            Real.sqrt (2 * Real.log (δ⁻¹) * (T : ℝ) * Θ ^ 2)} := by
  have := nonempty_reservationSpace hm
  have hΘ : 0 ≤ Θ := nonneg_of_isCostBounded hB
  have hT : 1 ≤ T := le_trans hK1 hKT
  set ℙ_T := randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 T
  set P_seq := saddlePointDist fR fV fT b v α μ P0 0
  set ε := Real.sqrt (2 * Real.log (δ⁻¹) * (T : ℝ) * Θ ^ 2)
  set X : Set.Icc 1 T → TrajectorySpace m T → ℝ := fun t ω ↦
    reservationCost fR (ω t) - expectedReservationCost fR (P_seq t.1)
  set Y : TrajectorySpace m T → ℝ := fun ω ↦ ∑ t : Set.Icc 1 T, X t ω
  have hdom :
      {ω : TrajectorySpace m T | Y ω ≤ ε} ⊆
        {ω : TrajectorySpace m T |
          trajectoryRegret fR ω A_star ≤ deterministicRegret fR P_seq P_star T + ε} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcomp := randomizedRegret_le_deterministicRegret_add_sum (trajectoryToSeq A_star ω)
      P_seq hP_star (isDeterministicKOptimal_iff.1 hA_star).1
    rw [randomizedRegret_trajectoryToSeq, sum_Icc_trajectoryToSeq A_star ω
      (fun a s ↦ reservationCost fR a - expectedReservationCost fR (P_seq s))] at hcomp
    linarith
  have hmono :
      ℙ_T.real {ω | Y ω ≤ ε} ≤
        ℙ_T.real
          {ω | trajectoryRegret fR ω A_star ≤ deterministicRegret fR P_seq P_star T + ε} :=
    measureReal_mono hdom
  rcases eq_or_lt_of_le hΘ with hΘ0 | hΘ_pos
  · subst hΘ0
    have hε0 : ε = 0 := by simp [ε]
    have hY0 (ω : TrajectorySpace m T) : Y ω = 0 := by
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hR0 : reservationCost fR (ω t) = 0 :=
        abs_nonpos_iff.1 ((isCostBounded_iff.1 hB).1 (ω t))
      have hPt : P_seq t.1 ∈ Optimization.stdSimplex (ReservationSpace m) :=
        saddlePointDist_mem_stdSimplex hm hP0 fR fV fT b v α μ 0 t.1
      have hE0 : expectedReservationCost fR (P_seq t.1) = 0 :=
        abs_nonpos_iff.1 (abs_expectedReservationCost_le hB hPt)
      simp [X, hR0, hE0]
    have huniv : {ω : TrajectorySpace m T | Y ω ≤ ε} = Set.univ := by
      ext ω
      simp [hY0 ω, hε0]
    have hprob1 : ℙ_T.real {ω | Y ω ≤ ε} = 1 := by rw [huniv, probReal_univ]
    linarith
  · have hlog_pos : 0 < Real.log (δ⁻¹) := Real.log_pos ((one_lt_inv₀ hδ0).2 hδ1)
    have hT_pos : 0 < (T : ℝ) := by exact_mod_cast hT
    have hε_nn : 0 ≤ ε := Real.sqrt_nonneg _
    have hε_sq : ε ^ 2 = 2 * Real.log (δ⁻¹) * (T : ℝ) * Θ ^ 2 := Real.sq_sqrt (by positivity)
    have hindep : iIndepFun X ℙ_T := by
      rw [show ℙ_T = randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 T from rfl,
        randomizedPolicyMeasure_def]
      exact iIndepFun_pi (X := fun (t : Set.Icc 1 T) (a : ReservationSpace m) ↦
        reservationCost fR a - expectedReservationCost fR (P_seq t.1))
        fun _ ↦ Measurable.of_discrete.aemeasurable
    let cParam : ℝ≥0 := ⟨Θ ^ 2, sq_nonneg Θ⟩
    have hsubG (t : Set.Icc 1 T) : HasSubgaussianMGF (X t) cParam ℙ_T := by
      let Z : TrajectorySpace m T → ℝ := fun ω ↦ reservationCost fR (ω t)
      have hsg := hasSubgaussianMGF_of_mem_Icc (X := Z) (μ := ℙ_T)
        Measurable.of_discrete.aemeasurable
        (ae_of_all ℙ_T fun ω ↦ abs_le.1 ((isCostBounded_iff.1 hB).1 (ω t)))
      have hint_eq : ℙ_T[Z] = expectedReservationCost fR (P_seq t.1) :=
        integral_reservationCost_eval_randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 t
      have hc_eq : ((‖Θ - -Θ‖₊ / 2) ^ 2 : ℝ≥0) = cParam := by
        ext
        push_cast
        change (‖Θ - -Θ‖ / 2) ^ 2 = Θ ^ 2
        rw [Real.norm_eq_abs, show Θ - -Θ = 2 * Θ by ring,
          abs_of_nonneg (by positivity : 0 ≤ 2 * Θ)]
        ring
      have hfun_eq : (fun ω ↦ Z ω - ℙ_T[Z]) = X t := by
        ext ω
        simp only [Z, X, hint_eq]
      rwa [hfun_eq, hc_eq] at hsg
    have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep
      (c := fun _ ↦ cParam) (s := Finset.univ) (fun t _ ↦ hsubG t) hε_nn
    have hsum_c :
        ((∑ _t ∈ (Finset.univ : Finset (Set.Icc 1 T)), cParam : ℝ≥0) : ℝ) = (T : ℝ) * Θ ^ 2 := by
      rw [NNReal.coe_sum, Finset.sum_const, Finset.card_univ, card_serverReservation T,
        nsmul_eq_mul]
      rfl
    have hexp_eq :
        Real.exp
            (-ε ^ 2 /
              (2 * ((∑ _t ∈ (Finset.univ : Finset (Set.Icc 1 T)), cParam : ℝ≥0) : ℝ))) = δ := by
      rw [hsum_c, hε_sq]
      have hden_ne : 2 * ((T : ℝ) * Θ ^ 2) ≠ 0 := by positivity
      have hquot :
          -(2 * Real.log (δ⁻¹) * (T : ℝ) * Θ ^ 2) / (2 * ((T : ℝ) * Θ ^ 2)) = Real.log δ := by
        rw [Real.log_inv]
        field_simp [hden_ne]
      rw [hquot]
      exact Real.exp_log hδ0
    rw [hexp_eq] at htail
    have hcompl_sub :
        ({ω : TrajectorySpace m T | Y ω ≤ ε})ᶜ ⊆ {ω : TrajectorySpace m T | ε ≤ Y ω} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      exact hω.le
    have hcompl_le : ℙ_T.real ({ω : TrajectorySpace m T | Y ω ≤ ε})ᶜ ≤ δ :=
      (measureReal_mono hcompl_sub).trans htail
    have hprob_compl := probReal_compl_eq_one_sub (μ := ℙ_T)
      (s := {ω : TrajectorySpace m T | Y ω ≤ ε}) MeasurableSet.of_discrete
    linarith

/-- Explicit high-probability `K`-benchmark regret bound: with probability at least `1 - δ`
(`0 < δ < 1`) under `randomizedPolicyMeasure` initialized at `lam1 = 0`, realized
`trajectoryRegret` is at most `regretUpperBound μ α Θ v K T + √(2 * log (δ⁻¹) * T * Θ ^ 2)`. -/
theorem randomizedRegret_prob_explicit_bound {N : ℕ} {m : Fin N → ℕ}
    {fR fV fT : Fin N → ℤ → ℝ} {b : ℕ → ReservationSpace m} {Θ v α μ δ : ℝ}
    {P0 : EuclideanSpace ℝ (ReservationSpace m)} {A_star : ReservationSpace m}
    {K T : ℕ}
    (hm : ∀ n, 1 ≤ m n) (hfR : ∀ n x, 0 ≤ fR n x)
    (hfV : ∀ n x, 0 ≤ fV n x) (hfT : ∀ n x, 0 ≤ fT n x)
    (hB : IsCostBounded m fR fV fT Θ) (hv : 0 ≤ v) (hα : 0 < α) (hμ : 0 < μ)
    (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)) (hK1 : 1 ≤ K) (hKT : K ≤ T)
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hA_star : IsDeterministicKOptimal fR fV fT b v K T A_star) :
    1 - δ ≤
      (randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 T).real
        {ω | trajectoryRegret fR ω A_star ≤
          regretUpperBound μ α Θ v K T +
            Real.sqrt (2 * Real.log (δ⁻¹) * (T : ℝ) * Θ ^ 2)} := by
  obtain ⟨P_star, hP_star⟩ := exists_isRandomizedKOptimal fR
    ⟨simplexDirac A_star,
      isRandomizedKFeasible_simplexDirac (isDeterministicKOptimal_iff.1 hA_star).1⟩
  have hprob := randomizedRegret_prob_le hm hB hP0 hK1 hKT hδ0 hδ1 hP_star hA_star
    (v := v) (α := α) (μ := μ)
  have hdet := deterministicRegret_le hm hfR hfV hfT hB hv hα hμ hP0 hK1 hKT hP_star
  rw [← regretUpperBound_def] at hdet
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

end TrajectoryMeasureAndConcentration

section IntendedDomainBenchmark

private abbrev benchCap : Fin 2 → ℕ := ![2, 2]

private def benchFR : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ) + 1

private def benchFV : Fin 2 → ℤ → ℝ := fun _ x ↦ 3 * (x.toNat : ℝ) + 1

private def benchFT : Fin 2 → ℤ → ℝ := fun _ x ↦ (x.toNat : ℝ) + 1

private def benchFullRes : ReservationSpace benchCap := fun n ↦ ⟨2, by fin_cases n <;> decide⟩

private def benchMinRes : ReservationSpace benchCap := fun n ↦ ⟨1, by fin_cases n <;> decide⟩

private def benchAEx : ReservationSpace benchCap
  | 0 => ⟨1, by decide⟩
  | 1 => ⟨2, by decide⟩

private def benchBEx : ReservationSpace benchCap
  | 0 => ⟨2, by decide⟩
  | 1 => ⟨1, by decide⟩

private def benchReqSeq (t : ℕ) : ReservationSpace benchCap :=
  if t % 2 = 0 then benchBEx else benchFullRes

private lemma isCostBounded_bench : IsCostBounded benchCap benchFR benchFV benchFT 14 := by
  have hfR : ∀ n x, 0 ≤ benchFR n x := fun _ _ ↦ by dsimp only [benchFR]; positivity
  have hfV : ∀ n x, 0 ≤ benchFV n x := fun _ _ ↦ by dsimp only [benchFV]; positivity
  have hfT : ∀ n x, 0 ≤ benchFT n x := fun _ _ ↦ by dsimp only [benchFT]; positivity
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  refine isCostBounded_iff.2 ⟨fun a ↦ ?_, fun a req ↦ ?_, fun a req ↦ ?_⟩
  · rw [abs_of_nonneg (reservationCost_nonneg hfR a), reservationCost_def, Fin.sum_univ_two]
    simp only [benchFR, Int.toNat_natCast]
    have h0 : ((a 0 : ℕ) : ℝ) ≤ 2 := Nat.cast_le.2 (a 0).2.2
    have h1 : ((a 1 : ℕ) : ℝ) ≤ 2 := Nat.cast_le.2 (a 1).2.2
    linarith
  · rw [abs_of_nonneg (transferCost_nonneg benchFV hfT a req), transferCost_def,
      transferCostWith_def, Fin.sum_univ_two, he0, he1, Finset.sum_singleton, Finset.sum_singleton]
    simp only [benchFT, Int.toNat_natCast]
    have hcap := isFeasibleTransfer_iff.1 (optimalTransfer_isFeasible benchFV benchFT a req)
    have h01 : (optimalTransfer benchFV benchFT a req 0 1 : ℝ) ≤ 2 := by
      refine Nat.cast_le.2 ((hcap.2 0 1 (by decide)).trans ((min_le_left _ _).trans ?_))
      exact Int.toNat_le.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (req 0).2.2))
    have h10 : (optimalTransfer benchFV benchFT a req 1 0 : ℝ) ≤ 2 := by
      refine Nat.cast_le.2 ((hcap.2 1 0 (by decide)).trans ((min_le_left _ _).trans ?_))
      exact Int.toNat_le.2 ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.2 (req 1).2.2))
    linarith
  · rw [abs_of_nonneg (violationCost_nonneg hfV benchFT a req), violationCost_def,
      violationCostWith_def, Fin.sum_univ_two]
    simp only [benchFV]
    have hv_n (n : Fin 2) :
        ((((req n : ℤ) - (a n : ℤ) -
          ∑ k : Fin 2, (optimalTransfer benchFV benchFT a req n k : ℤ)).toNat : ℕ) : ℝ) ≤ 2 := by
      refine Nat.cast_le.2 (Int.toNat_le.2 ?_)
      have hdn : 0 ≤ ∑ k : Fin 2, (optimalTransfer benchFV benchFT a req n k : ℤ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hbn : ((req n : ℕ) : ℤ) ≤ (2 : ℕ) := by fin_cases n <;> exact Nat.cast_le.2 (req _).2.2
      exact (sub_le_self _ hdn).trans ((sub_le_self _ (Nat.cast_nonneg _)).trans hbn)
    linarith [hv_n 0, hv_n 1]

private lemma incurredCost_benchFullRes_le (req : ReservationSpace benchCap) :
    incurredCost benchFV benchFT benchFullRes req ≤ 4 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hle0 := incurredCost_le_of_isFeasibleTransfer benchFV benchFT benchFullRes req
    (isFeasibleTransfer_zero benchFullRes req)
  have hobj0 : offlineTransferObj benchFV benchFT benchFullRes req 0 = 4 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero,
      Finset.sum_singleton, benchFullRes, benchFT, benchFV, Int.toNat_zero, Nat.cast_ofNat]
    have hb0 : ((req 0 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (req 0).2.2
    have hb1 : ((req 1 : ℕ) : ℤ) ≤ 2 := by exact_mod_cast (req 1).2.2
    rw [Int.toNat_of_nonpos (by linarith : (req 0 : ℤ) - 2 ≤ 0),
      Int.toNat_of_nonpos (by linarith : (req 1 : ℤ) - 2 ≤ 0)]
    norm_num
  linarith

private lemma incurredCost_bench_le_ten (a req : ReservationSpace benchCap) :
    incurredCost benchFV benchFT a req ≤ 10 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hle0 := incurredCost_le_of_isFeasibleTransfer benchFV benchFT a req
    (isFeasibleTransfer_zero a req)
  have hobj0 : offlineTransferObj benchFV benchFT a req 0 ≤ 10 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    simp only [Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, sub_zero,
      Finset.sum_singleton, benchFT, benchFV, Int.toNat_zero]
    have hd0 : ((((req 0 : ℤ) - (a 0 : ℤ)).toNat : ℕ) : ℝ) ≤ 1 := by
      have hm0 : benchCap 0 = 2 := rfl
      have hnat : ((req 0 : ℤ) - (a 0 : ℤ)).toNat ≤ 1 :=
        Int.toNat_le.2 (by have := (req 0).2.2; have := (a 0).2.1; omega)
      exact_mod_cast hnat
    have hd1 : ((((req 1 : ℤ) - (a 1 : ℤ)).toNat : ℕ) : ℝ) ≤ 1 := by
      have hm1 : benchCap 1 = 2 := rfl
      have hnat : ((req 1 : ℤ) - (a 1 : ℤ)).toNat ≤ 1 :=
        Int.toNat_le.2 (by have := (req 1).2.2; have := (a 1).2.1; omega)
      exact_mod_cast hnat
    linarith
  linarith

private lemma optimalTransfer_bench_ne_zero :
    optimalTransfer benchFV benchFT benchAEx benchBEx ≠ 0 := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  let δ₁ : Fin 2 → Fin 2 → ℕ := fun n k ↦ if n = 0 ∧ k = 1 then 1 else 0
  have hδ₁ : IsFeasibleTransfer benchAEx benchBEx δ₁ := by
    refine isFeasibleTransfer_iff.2 ⟨fun n ↦ by fin_cases n <;> simp [δ₁], fun n k hnk ↦ ?_⟩
    fin_cases n <;> fin_cases k
    · exact absurd rfl hnk
    · simp [δ₁, benchAEx, benchBEx]
    · simp [δ₁, benchAEx, benchBEx]
    · exact absurd rfl hnk
  have hspec := optimalTransfer_spec benchFV benchFT benchAEx benchBEx hδ₁
  have hval₁ : offlineTransferObj benchFV benchFT benchAEx benchBEx δ₁ = 5 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    norm_num [δ₁, benchAEx, benchBEx, benchFT, benchFV]
  have hval₀ : offlineTransferObj benchFV benchFT benchAEx benchBEx 0 = 7 := by
    rw [offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    norm_num [benchAEx, benchBEx, benchFT, benchFV]
  intro heq0
  rw [heq0, hval₀, hval₁] at hspec
  norm_num at hspec

private lemma not_isDeterministicKFeasible_benchMinRes :
    ¬ IsDeterministicKFeasible benchFV benchFT benchReqSeq 6 2 4 benchMinRes := by
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  intro hfeas
  have hwin1 := (isDeterministicKFeasible_iff.1 hfeas) 1 (by decide)
  rw [show Finset.Icc 1 (1 + 2 - 1) = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide)] at hwin1
  have hcap_zero (req : ReservationSpace benchCap) {δ : Fin 2 → Fin 2 → ℕ}
      (hδ : IsFeasibleTransfer benchMinRes req δ) : δ = 0 := by
    ext n k
    have hle := (isFeasibleTransfer_iff_le_transferCap.1 hδ) n k
    by_cases hnk : n = k
    · subst hnk; simpa using hle
    · rw [transferCap_of_ne benchMinRes req hnk] at hle
      have hzero : ((benchMinRes k : ℤ) - (req k : ℤ)).toNat = 0 := by
        have hrk : (1 : ℤ) ≤ ((req k : ℕ) : ℤ) := by exact_mod_cast (req k).2.1
        have hmk : ((benchMinRes k : ℕ) : ℤ) = 1 := by fin_cases k <;> rfl
        exact Int.toNat_of_nonpos (by linarith)
      rw [hzero, Nat.min_zero] at hle
      exact Nat.le_zero.1 hle
  have hmin_b1 : incurredCost benchFV benchFT benchMinRes (benchReqSeq 1) = 10 := by
    rw [incurredCost_eq_offlineTransferObj_optimalTransfer,
      hcap_zero (benchReqSeq 1) (optimalTransfer_isFeasible benchFV benchFT benchMinRes _),
      offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    norm_num [benchReqSeq, benchMinRes, benchFullRes, benchFT, benchFV]
  have hmin_b2 : incurredCost benchFV benchFT benchMinRes (benchReqSeq 2) = 7 := by
    rw [incurredCost_eq_offlineTransferObj_optimalTransfer,
      hcap_zero (benchReqSeq 2) (optimalTransfer_isFeasible benchFV benchFT benchMinRes _),
      offlineTransferObj_def, transferCostWith_def, violationCostWith_def,
      Fin.sum_univ_two, Fin.sum_univ_two, he0, he1]
    norm_num [benchReqSeq, benchMinRes, benchBEx, benchFT, benchFV]
  rw [hmin_b1, hmin_b2] at hwin1
  norm_num at hwin1

/-- Concrete intended-domain joint non-vacuity and active-transfer benchmark on a two-server
network (`N = 2`, capacities `m = ![2, 2]`, horizon `T = 4`, window `K = 2`, confidence failure
level `δ = 1 / 10`): there exist strictly positive server reservation, violation, and transfer
cost functions `fR, fV, fT`, parameters `0 < Θ, v, η, α, μ`, a uniformly feasible set `E`, an
interior Slater distribution `P_slater ∈ E` (`∀ a, 0 < P_slater a`), an initial simplex
distribution `P0`, a job-request sequence `b` where unconstrained minimum reservation is
`K`-infeasible while inter-server job transfer is genuinely active (`optimalTransfer ≠ 0`), and
optimal randomized and deterministic `K`-benchmarks `P_star` and `A_star` simultaneously
instantiating both the deterministic and high-probability `K`-benchmark regret bounds. -/
theorem exists_intendedDomain_joint_benchmark :
    let m : Fin 2 → ℕ := ![2, 2]
    ∃ (fR fV fT : Fin 2 → ℤ → ℝ) (b : ℕ → ReservationSpace m)
      (Θ v η α μ : ℝ)
      (E : Set (EuclideanSpace ℝ (ReservationSpace m)))
      (P_slater P0 P_star : EuclideanSpace ℝ (ReservationSpace m))
      (A_star A_ex B_ex A_min : ReservationSpace m)
      (hm : ∀ n, 1 ≤ m n)
      (hP0 : P0 ∈ Optimization.stdSimplex (ReservationSpace m)),
      (∀ n x, 0 < fR n x) ∧ (∀ n x, 0 < fV n x) ∧ (∀ n x, 0 < fT n x) ∧
      0 < Θ ∧ 0 < v ∧ 0 < η ∧ 0 < α ∧ 0 < μ ∧
      IsCostBounded m fR fV fT Θ ∧
      IsUniformlyFeasibleSet fV fT v E ∧
      P_slater ∈ E ∧
      (∀ a, 0 < P_slater a) ∧
      IsSlaterDist fV fT v η P_slater ∧
      optimalTransfer fV fT A_ex B_ex ≠ 0 ∧
      ¬ IsDeterministicKFeasible fV fT b v 2 4 A_min ∧
      IsRandomizedKOptimal fR fV fT b v 2 4 P_star ∧
      IsDeterministicKOptimal fR fV fT b v 2 4 A_star ∧
      deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star 4 ≤
        regretUpperBound μ α Θ v 2 4 ∧
      1 - (1 / 10 : ℝ) ≤
        (randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 4).real
          {ω | trajectoryRegret fR ω A_star ≤
            deterministicRegret fR (saddlePointDist fR fV fT b v α μ P0 0) P_star 4 +
              Real.sqrt (2 * Real.log ((1 / 10 : ℝ)⁻¹) * (4 : ℝ) * Θ ^ 2)} ∧
      1 - (1 / 10 : ℝ) ≤
        (randomizedPolicyMeasure hm fR fV fT b v α μ hP0 0 4).real
          {ω | trajectoryRegret fR ω A_star ≤
            regretUpperBound μ α Θ v 2 4 +
              Real.sqrt (2 * Real.log ((1 / 10 : ℝ)⁻¹) * (4 : ℝ) * Θ ^ 2)} := by
  dsimp only
  have hm : ∀ n : Fin 2, 1 ≤ benchCap n := fun n ↦ by fin_cases n <;> decide
  have hfR_pos : ∀ n x, 0 < benchFR n x := fun _ _ ↦ by dsimp only [benchFR]; positivity
  have hfV_pos : ∀ n x, 0 < benchFV n x := fun _ _ ↦ by dsimp only [benchFV]; positivity
  have hfT_pos : ∀ n x, 0 < benchFT n x := fun _ _ ↦ by dsimp only [benchFT]; positivity
  have hfR : ∀ n x, 0 ≤ benchFR n x := fun n x ↦ (hfR_pos n x).le
  have hfV : ∀ n x, 0 ≤ benchFV n x := fun n x ↦ (hfV_pos n x).le
  have hfT : ∀ n x, 0 ≤ benchFT n x := fun n x ↦ (hfT_pos n x).le
  have hcard_R : Fintype.card (ReservationSpace benchCap) = 4 := by
    rw [card_reservationSpace, Fin.prod_univ_two]; decide
  let P_unif : EuclideanSpace ℝ (ReservationSpace benchCap) := WithLp.toLp 2 fun _ ↦ (1 / 4 : ℝ)
  have hP_unif : P_unif ∈ Optimization.stdSimplex (ReservationSpace benchCap) := by
    rw [mem_stdSimplex_iff]
    refine ⟨fun _ ↦ by norm_num [P_unif], ?_⟩
    simp [P_unif, Finset.sum_const, hcard_R, nsmul_eq_mul]
  let P_slater : EuclideanSpace ℝ (ReservationSpace benchCap) :=
    (3 / 4 : ℝ) • simplexDirac benchFullRes + (1 / 4 : ℝ) • P_unif
  have hP_slater_pos : ∀ a : ReservationSpace benchCap, 0 < P_slater a := by
    intro a
    have hdir_nn := (mem_stdSimplex_iff.1 (simplexDirac_mem_stdSimplex benchFullRes)).1 a
    simp only [P_slater, P_unif, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hP_slater_mem : P_slater ∈ Optimization.stdSimplex (ReservationSpace benchCap) := by
    rw [mem_stdSimplex_iff]
    refine ⟨fun a ↦ (hP_slater_pos a).le, ?_⟩
    simp only [P_slater, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      (mem_stdSimplex_iff.1 (simplexDirac_mem_stdSimplex benchFullRes)).2,
      (mem_stdSimplex_iff.1 hP_unif).2]
    norm_num
  have hS : IsSlaterDist benchFV benchFT 6 (1 / 2) P_slater := by
    refine isSlaterDist_iff.2 ⟨hP_slater_mem, fun req ↦ ?_⟩
    have hunif_le : expectedIncurredCost benchFV benchFT P_unif req ≤ 10 := by
      rw [expectedIncurredCost_def]
      calc ∑ a : ReservationSpace benchCap, P_unif a * incurredCost benchFV benchFT a req
          ≤ ∑ a : ReservationSpace benchCap, P_unif a * 10 :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (incurredCost_bench_le_ten a req) ((mem_stdSimplex_iff.1 hP_unif).1 a)
        _ = (∑ a : ReservationSpace benchCap, P_unif a) * 10 := (Finset.sum_mul _ _ _).symm
        _ = 10 := by rw [(mem_stdSimplex_iff.1 hP_unif).2, one_mul]
    rw [show P_slater = (3 / 4 : ℝ) • simplexDirac benchFullRes + (1 / 4 : ℝ) • P_unif from rfl,
      expectedIncurredCost_add, expectedIncurredCost_smul, expectedIncurredCost_smul,
      expectedIncurredCost_simplexDirac]
    linarith [incurredCost_benchFullRes_le req]
  let E : Set (EuclideanSpace ℝ (ReservationSpace benchCap)) :=
    {P ∈ Optimization.stdSimplex (ReservationSpace benchCap) |
      ∀ req, expectedIncurredCost benchFV benchFT P req - 6 ≤ 0}
  have hE : IsUniformlyFeasibleSet benchFV benchFT 6 E :=
    isUniformlyFeasibleSet_iff.2 ⟨fun _ hP ↦ hP.1, fun _ hP req ↦ hP.2 req⟩
  have hP_slater_E : P_slater ∈ E :=
    ⟨hP_slater_mem, fun req ↦ by linarith [(isSlaterDist_iff.1 hS).2 req]⟩
  have hfull_det_feas : IsDeterministicKFeasible benchFV benchFT benchReqSeq 6 2 4 benchFullRes :=
    by
    refine isDeterministicKFeasible_iff.2 fun t ht ↦ ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.1 ht).1
    have hcard : (Finset.Icc t (t + 2 - 1)).card = 2 := by rw [Nat.card_Icc]; omega
    calc ∑ k ∈ Finset.Icc t (t + 2 - 1), incurredCost benchFV benchFT benchFullRes (benchReqSeq k)
        ≤ ∑ _k ∈ Finset.Icc t (t + 2 - 1), (4 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ incurredCost_benchFullRes_le (benchReqSeq k)
      _ = 8 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num
      _ ≤ (2 : ℝ) * 6 := by norm_num
  obtain ⟨P_star, hP_star⟩ := exists_isRandomizedKOptimal_of_isSlaterDist benchFR
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hS benchReqSeq 2 4
  obtain ⟨A_star, hA_star⟩ := exists_isDeterministicKOptimal benchFR ⟨benchFullRes, hfull_det_feas⟩
  have hdet_bound := deterministicRegret_le hm hfR hfV hfT isCostBounded_bench
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hP_unif (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) hP_star
  rw [← regretUpperBound_def] at hdet_bound
  have hprob_rel := randomizedRegret_prob_le hm isCostBounded_bench hP_unif
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) hP_star hA_star (v := 6) (α := 1) (μ := 1)
  have hprob_exp := randomizedRegret_prob_explicit_bound hm hfR hfV hfT isCostBounded_bench
    (by norm_num : (0 : ℝ) ≤ 6) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    hP_unif (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (1 / 10 : ℝ) < 1) hA_star
  exact ⟨benchFR, benchFV, benchFT, benchReqSeq, 14, 6, 1 / 2, 1, 1, E, P_slater, P_unif, P_star,
    A_star, benchAEx, benchBEx, benchMinRes, hm, hP_unif, hfR_pos, hfV_pos, hfT_pos,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, isCostBounded_bench, hE,
    hP_slater_E, hP_slater_pos, hS, optimalTransfer_bench_ne_zero,
    not_isDeterministicKFeasible_benchMinRes, hP_star, hA_star, hdet_bound, hprob_rel, hprob_exp⟩

end IntendedDomainBenchmark

end Papers.arxiv_2305_15558
