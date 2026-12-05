/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.Assumptions

/-!
# Iterate Boundedness, Lagrangian/Gradient Bounds, and Conditional Variance Bounds

Uniform primal-dual iterate boundedness, asymptotic primal feasibility `v^t - ∇z^t → 0`,
explicit uniform augmented-Lagrangian and exact-gradient bounds, IPM coordinatewise lower
bounds, and uniform conditional second-moment variance bounds (`arXiv:2301.02386v1`,
`main.tex`, Section 3 and Appendix B):

1. **Last-visit constancy**: `admmRun_u_eq_at_lastVisitSucc` and
   `admmRun_lambda_eq_at_lastVisitSucc` relating unvisited blocks `(u_j^t, Λ_j^t)` back to the
   most recent batch visit.
2. **Explicit ball and IPM lower bounds**: `augLagrangian_abs_le`, `gradOmegaAugLagrangian_norm_le`,
   `gradZAugLagrangian_norm_le`, and `ipm_iter_norm_lower_bound`.
3. **Uniform trajectory & variance bounds (`Lemma \ref{lemma:bounded_sequence}`)**:
   `bounded_iterates_and_variance` yielding `(M, B, G, σ > 0)` bounding all iterates,
   augmented Lagrangians, exact gradients, and conditional second moments `≤ ‖∇ℒ‖² + σ²`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.02386v1`):
- Iterate boundedness and variance bound `Lemma \ref{lemma:bounded_sequence}` (`lines 547–553`,
  proof `lines 973–1067`): `bounded_iterates_and_variance`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology ENNReal NNReal

namespace Papers.arxiv_2301_02386

section BoundedSequence

private lemma u_eq_at_lastVisitSucc {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (ω₀ : Ω₀) (j : Fin N) (t : ℕ) :
    (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j =
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).u j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastVisitSucc_succ]
    by_cases hj : j ∈ batch t ω₀
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      rw [admmRun_succ, admmStep_u_apply]
      simp only [hj, ↓reduceIte]
      exact ih

private lemma lambda_eq_at_lastVisitSucc {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (ω₀ : Ω₀) (j : Fin N) (t : ℕ) :
    (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ j =
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).Λ j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [lastVisitSucc_succ]
    by_cases hj : j ∈ batch t ω₀
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      rw [admmRun_succ, admmStep_Λ_apply]
      dsimp only
      simp only [hj, ↓reduceIte]
      exact ih

/-- Exported constancy of `u_j^t` back to `lastVisitSucc j (batch · ω₀) t`. -/
theorem admmRun_u_eq_at_lastVisitSucc {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (ω₀ : Ω₀) (j : Fin N) (t : ℕ) :
    (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j =
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).u j :=
  u_eq_at_lastVisitSucc m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ ω₀ j t

/-- Exported constancy of `Λ_j^t` back to `lastVisitSucc j (batch · ω₀) t`. -/
theorem admmRun_lambda_eq_at_lastVisitSucc {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (ω₀ : Ω₀) (j : Fin N) (t : ℕ) :
    (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ j =
      (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
        (lastVisitSucc j (fun k ↦ batch k ω₀) t) ω₀).Λ j :=
  lambda_eq_at_lastVisitSucc m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ ω₀ j
    t

private lemma norm_probeMaskMul_le {m n : ℕ}
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : IsBinarySubwindowMask S)
    {M : ℝ} (hM : 0 ≤ M) {ω : EuclideanSpace ℂ (Fin (m * m))}
    {z : EuclideanSpace ℂ (Fin (n * n))} (hω : ‖ω‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖probeMaskMul S ω z‖ ≤ M ^ 2 := by
  rw [probeMaskMul_def]
  calc ‖vecMul ω (maskMul S z)‖
      ≤ linfNorm ω * ‖maskMul S z‖ := norm_vecMul_le_linfNorm_mul _ _
    _ ≤ ‖ω‖ * ‖z‖ := mul_le_mul (linfNorm_le_norm ω) (hS.norm_maskMul_le z)
        (norm_nonneg _) (norm_nonneg _)
    _ ≤ M * M := mul_le_mul hω hz (norm_nonneg _) hM
    _ = M ^ 2 := (sq M).symm

private lemma norm_dft_probeMaskMul_le {m n : ℕ} [NeZero m]
    (S : Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : IsBinarySubwindowMask S)
    {M : ℝ} (hM : 0 ≤ M) {ω : EuclideanSpace ℂ (Fin (m * m))}
    {z : EuclideanSpace ℂ (Fin (n * n))} (hω : ‖ω‖ ≤ M) (hz : ‖z‖ ≤ M) :
    ‖dftEquiv m (probeMaskMul S ω z)‖ ≤ M ^ 2 :=
  (dftEquiv m).norm_map _ |>.le.trans (norm_probeMaskMul_le S hS hM hω hz)

private lemma fidelityTerm_abs_le {m : ℕ} (metric : FidelityMetric) (d : Fin (m * m) → ℝ)
    {rMin R : ℝ} (hrMin : 0 < rMin) (hR : 0 ≤ R)
    {u : EuclideanSpace ℂ (Fin (m * m))} (hu : ‖u‖ ≤ R)
    (hlow : metric = .ipm → ∀ k, d k ≠ 0 → rMin ≤ ‖u k‖) :
    |fidelityTerm metric d u| ≤
      ∑ k : Fin (m * m),
        (1 / 2 * (R + Real.sqrt |d k|) ^ 2 + 1 / 2 * R ^ 2 +
          |d k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|)) := by
  rw [fidelityTerm_def]
  cases metric with
  | agm =>
    refine (Finset.abs_sum_le_sum_abs (fun k ↦ agmScalar (d k) ‖u k‖) Finset.univ).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    have huk_le : ‖u k‖ ≤ R := (PiLp.norm_apply_le u k).trans hu
    have hlog_nn : 0 ≤ |d k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|) := by
      positivity
    rw [agmScalar_def, abs_of_nonneg (by positivity)]
    have hsub : |‖u k‖ - Real.sqrt (d k)| ≤ R + Real.sqrt |d k| := by
      have hsq_le : Real.sqrt (d k) ≤ Real.sqrt |d k| := Real.sqrt_le_sqrt (le_abs_self _)
      rw [abs_le]
      exact ⟨by linarith [norm_nonneg (u k), Real.sqrt_nonneg |d k|],
        by linarith [Real.sqrt_nonneg (d k)]⟩
    have hpow : (‖u k‖ - Real.sqrt (d k)) ^ 2 ≤ (R + Real.sqrt |d k|) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    linarith [sq_nonneg R]
  | ipm =>
    refine (Finset.abs_sum_le_sum_abs (fun k ↦ ipmScalarReal (d k) ‖u k‖) Finset.univ).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)
    have huk_le : ‖u k‖ ≤ R := (PiLp.norm_apply_le u k).trans hu
    have hlog_nn : 0 ≤ |d k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|) := by
      positivity
    rw [ipmScalarReal_def]
    have h1 : 0 ≤ 1 / 2 * (R + Real.sqrt |d k|) ^ 2 := by positivity
    have hsq_le : ‖u k‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) huk_le 2
    by_cases hdk : d k = 0
    · simp only [hdk, ↓reduceIte, sub_zero, abs_zero, zero_mul, add_zero]
      rw [abs_of_nonneg (by positivity)]
      have h0 : 0 ≤ 1 / 2 * (R + Real.sqrt 0) ^ 2 := by positivity
      linarith
    · simp only [hdk, ↓reduceIte]
      have hmin_k : rMin ≤ ‖u k‖ := hlow rfl k hdk
      have hr2_pos : 0 < rMin ^ 2 := sq_pos_of_pos hrMin
      have hu2_pos : 0 < ‖u k‖ ^ 2 := sq_pos_of_pos (hrMin.trans_le hmin_k)
      have hR1_pos : 0 < (R + 1) ^ 2 := by positivity
      have hlo : Real.log (rMin ^ 2) ≤ Real.log (‖u k‖ ^ 2) :=
        Real.log_le_log hr2_pos (pow_le_pow_left₀ hrMin.le hmin_k 2)
      have hhi : Real.log (‖u k‖ ^ 2) ≤ Real.log ((R + 1) ^ 2) :=
        Real.log_le_log hu2_pos (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
      have habs_log : |Real.log (‖u k‖ ^ 2)| ≤
          max (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|) := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le (Real.log (rMin ^ 2)),
            le_max_left (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|)],
          by linarith [le_abs_self (Real.log ((R + 1) ^ 2)),
            le_max_right (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|)]⟩
      have hprod : |d k * Real.log (‖u k‖ ^ 2)| ≤
          |d k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((R + 1) ^ 2)|) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left habs_log (abs_nonneg _)
      have htri : |1 / 2 * (‖u k‖ ^ 2 - d k * Real.log (‖u k‖ ^ 2))| ≤
          1 / 2 * ‖u k‖ ^ 2 + 1 / 2 * |d k * Real.log (‖u k‖ ^ 2)| := by
        rw [mul_sub]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg (show 0 ≤ 1 / 2 * ‖u k‖ ^ 2 by positivity),
          abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      linarith

private lemma aitvReg_abs_le_ball {n : ℕ} (lam α : ℝ) {M : ℝ} (hM : 0 ≤ M)
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))} (hv : ‖v‖ ≤ M) :
    |lam * aitvReg α v| ≤ |lam| * (1 + |α|) * Real.sqrt (2 * (n * n : ℕ)) * M := by
  rw [abs_mul, aitvReg_def]
  have hl1 : l1NormGradPair v ≤ Real.sqrt (2 * (n * n : ℕ)) * M := by
    rw [l1NormGradPair_eq_sum, Finset.sum_add_distrib]
    have hcs : ∀ c : Fin 2, ∑ i : Fin (n * n), ‖v c i‖ ≤ Real.sqrt (n * n : ℕ) * ‖v c‖ :=
      fun c ↦ by
        refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), norm_sq_eq_sum_norm_sq (v c)]
        have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun i : Fin (n * n) ↦ ‖v c i‖) (fun _ ↦ (1 : ℝ))
        simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
          using h1
    have hnorm_sum : ‖v 0‖ + ‖v 1‖ ≤ Real.sqrt 2 * ‖v‖ := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hsq : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
        have h := PiLp.norm_sq_eq_of_L2 _ v
        rw [Fin.sum_univ_two] at h
        exact h
      rw [mul_pow, Real.sq_sqrt zero_le_two, hsq]
      nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
    calc (∑ i : Fin (n * n), ‖v 0 i‖) + ∑ i : Fin (n * n), ‖v 1 i‖
        ≤ Real.sqrt (n * n : ℕ) * (‖v 0‖ + ‖v 1‖) := by linarith [hcs 0, hcs 1]
      _ ≤ Real.sqrt (n * n : ℕ) * (Real.sqrt 2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (n * n : ℕ) * (Real.sqrt 2 * M) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = Real.sqrt (2 * (n * n : ℕ)) * M := by
          rw [Real.sqrt_mul zero_le_two]; ring
  have hl21 : l21NormGradPair v ≤ Real.sqrt (n * n : ℕ) * M := by
    rw [l21NormGradPair_def]
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin (n * n) ↦ ‖gradEntry v i‖) (fun _ ↦ (1 : ℝ))
    have hsum_sq : (∑ i : Fin (n * n), ‖gradEntry v i‖ ^ 2) = ‖v‖ ^ 2 := by
      have hiso := (gradSplitEquiv n).norm_map v
      have hnorm_sq := PiLp.norm_sq_eq_of_L2 _ (gradSplitEquiv n v)
      simp only [gradSplitEquiv_apply] at hnorm_sq
      exact hnorm_sq.symm.trans (congrArg (· ^ 2) hiso)
    have hv2 : ‖v‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have hcard : (∑ _i : Fin (n * n), (1 : ℝ) ^ 2) = (n * n : ℕ) := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [mul_one] at h1
    rw [hsum_sq, hcard] at h1
    nlinarith
  have hl21_le : l21NormGradPair v ≤ Real.sqrt (2 * (n * n : ℕ)) * M := by
    refine hl21.trans (mul_le_mul_of_nonneg_right ?_ hM)
    have hnn : (0 : ℝ) ≤ (n * n : ℕ) := Nat.cast_nonneg _
    exact Real.sqrt_le_sqrt (by linarith)
  have habs : |l1NormGradPair v - α * l21NormGradPair v| ≤
      (1 + |α|) * (Real.sqrt (2 * (n * n : ℕ)) * M) := by
    refine (abs_sub _ _).trans ?_
    have hl1_nn : 0 ≤ l1NormGradPair v := by
      rw [l1NormGradPair_def]; exact Finset.sum_nonneg fun _ _ ↦ l1Norm_nonneg _
    have hl21_nn : 0 ≤ l21NormGradPair v := by
      rw [l21NormGradPair_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    rw [abs_of_nonneg hl1_nn, abs_mul, abs_of_nonneg hl21_nn]
    nlinarith [abs_nonneg α]
  calc |lam| * |l1NormGradPair v - α * l21NormGradPair v|
      ≤ |lam| * ((1 + |α|) * (Real.sqrt (2 * (n * n : ℕ)) * M)) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    _ = |lam| * (1 + |α|) * Real.sqrt (2 * (n * n : ℕ)) * M := by ring

/-- Explicit uniform upper bound on `|augLagrangian|` on balls of radius `M` with IPM lower
bound `rMin`. -/
theorem augLagrangian_abs_le (m n N : ℕ) [NeZero m] [NeZero n]
    (metric : FidelityMetric) (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (hS : ∀ j, IsBinarySubwindowMask (S j))
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {rMin M : ℝ} (hrMin : 0 < rMin) (hM : 0 ≤ M)
    {u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω : EuclideanSpace ℂ (Fin (m * m))}
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {z : EuclideanSpace ℂ (Fin (n * n))}
    {Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : ‖u‖ ≤ M) (hω : ‖ω‖ ≤ M) (hv : ‖v‖ ≤ M) (hz : ‖z‖ ≤ M) (hΛ : ‖Λ‖ ≤ M) (hy : ‖y‖ ≤ M)
    (hlow : metric = .ipm → ∀ j k, d j k ≠ 0 → rMin ≤ ‖u j k‖) :
    |augLagrangian m n N metric S d lam α β₁ β₂ u ω v z Λ y| ≤
      (∑ j : Fin N, ∑ k : Fin (m * m),
        (1 / 2 * (M + Real.sqrt |d j k|) ^ 2 + 1 / 2 * M ^ 2 +
          |d j k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((M + 1) ^ 2)|))) +
      (N : ℝ) * (M * (M + M ^ 2) + β₁ / 2 * (M + M ^ 2) ^ 2) +
      |lam| * (1 + |α|) * Real.sqrt (2 * (n * n : ℕ)) * M +
      M * (M + Real.sqrt 8 * M) + β₂ / 2 * (M + Real.sqrt 8 * M) ^ 2 := by
  rw [augLagrangian_def]
  have hpm_le : ∀ j : Fin N, ‖dftEquiv m (probeMaskMul (S j) ω z)‖ ≤ M ^ 2 := fun j ↦
    norm_dft_probeMaskMul_le (S j) (hS j) hM hω hz
  have hres_u : ∀ j : Fin N, ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ≤ M + M ^ 2 := fun j ↦
    (norm_sub_le _ _).trans (add_le_add ((PiLp.norm_apply_le u j).trans hu) (hpm_le j))
  have hsum_le : |∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)| ≤
      (∑ j : Fin N, ∑ k : Fin (m * m),
        (1 / 2 * (M + Real.sqrt |d j k|) ^ 2 + 1 / 2 * M ^ 2 +
          |d j k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((M + 1) ^ 2)|))) +
      (N : ℝ) * (M * (M + M ^ 2) + β₁ / 2 * (M + M ^ 2) ^ 2) := by
    refine (Finset.abs_sum_le_sum_abs (fun j ↦ fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2) Finset.univ).trans ?_
    have hterm : ∀ j : Fin N, |fidelityTerm metric (d j) (u j) +
        ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
        β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2| ≤
        (∑ k : Fin (m * m),
          (1 / 2 * (M + Real.sqrt |d j k|) ^ 2 + 1 / 2 * M ^ 2 +
            |d j k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((M + 1) ^ 2)|))) +
        (M * (M + M ^ 2) + β₁ / 2 * (M + M ^ 2) ^ 2) := fun j ↦ by
      have hf := fidelityTerm_abs_le metric (d j) hrMin hM ((PiLp.norm_apply_le u j).trans hu)
        (fun hm k hk ↦ hlow hm j k hk)
      have hi : |⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ| ≤ M * (M + M ^ 2) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul ((PiLp.norm_apply_le Λ j).trans hΛ) (hres_u j) (norm_nonneg _) hM)
      have hq : |β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2| ≤
          β₁ / 2 * (M + M ^ 2) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hres_u j) 2)
          (half_pos hβ₁).le
      have htri := (abs_add_le
        (fidelityTerm metric (d j) (u j) +
          ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ)
        (β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)).trans
        (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have haitv_le := aitvReg_abs_le_ball lam α hM hv
  have hres_v : ‖v - grad2D n z‖ ≤ M + Real.sqrt 8 * M :=
    (norm_sub_le _ _).trans (add_le_add hv ((norm_grad2D_le n z).trans
      (mul_le_mul_of_nonneg_left hz (Real.sqrt_nonneg _))))
  have hy_in : |⟪y, v - grad2D n z⟫_ℝ| ≤ M * (M + Real.sqrt 8 * M) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy hres_v (norm_nonneg _) hM)
  have hy_q : |β₂ / 2 * ‖v - grad2D n z‖ ^ 2| ≤ β₂ / 2 * (M + Real.sqrt 8 * M) ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hres_v 2) (half_pos hβ₂).le
  have htri1 := abs_add_le
    ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
      lam * aitvReg α v + ⟪y, v - grad2D n z⟫_ℝ)
    (β₂ / 2 * ‖v - grad2D n z‖ ^ 2)
  have htri2 := abs_add_le
    ((∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2)) +
      lam * aitvReg α v)
    (⟪y, v - grad2D n z⟫_ℝ)
  have htri3 := abs_add_le
    (∑ j : Fin N, (fidelityTerm metric (d j) (u j) +
      ⟪Λ j, u j - dftEquiv m (probeMaskMul (S j) ω z)⟫_ℝ +
      β₁ / 2 * ‖u j - dftEquiv m (probeMaskMul (S j) ω z)‖ ^ 2))
    (lam * aitvReg α v)
  linarith

/-- Uniform norm bound on `gradOmegaAugLagrangian` over balls of radius `M`. -/
theorem gradOmegaAugLagrangian_norm_le (m n N : ℕ) [NeZero m]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (hS : ∀ j, IsBinarySubwindowMask (S j)) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    {M : ℝ} (hM : 0 ≤ M)
    {u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω : EuclideanSpace ℂ (Fin (m * m))}
    {z : EuclideanSpace ℂ (Fin (n * n))}
    {Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    (hu : ‖u‖ ≤ M) (hω : ‖ω‖ ≤ M) (hz : ‖z‖ ≤ M) (hΛ : ‖Λ‖ ≤ M) :
    ‖gradOmegaAugLagrangian m n N S β₁ u ω z Λ‖ ≤
      (N : ℝ) * β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := by
  rw [gradOmegaAugLagrangian_def, norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ j : Fin N,
      ‖β₁ • vecMul (vecConj (maskMul (S j) z))
          ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)‖ ≤
        β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := fun j ↦ by
    rw [norm_smul, Real.norm_of_nonneg hβ₁.le]
    have h1 := norm_vecMul_le_linfNorm_mul (vecConj (maskMul (S j) z))
      ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)
    have hconj : linfNorm (vecConj (maskMul (S j) z)) ≤ M := by
      rw [linfNorm_le_iff _ hM]
      intro p
      rw [vecConj_apply, norm_star]
      exact ((hS j).norm_maskMul_apply_le_linfNorm z p).trans ((linfNorm_le_norm z).trans hz)
    have hdiff : ‖(dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z‖ ≤
        M + β₁⁻¹ * M + M ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [(dftEquiv m).symm.norm_map]
      have ha : ‖u j + β₁⁻¹ • Λ j‖ ≤ M + β₁⁻¹ * M := by
        refine (norm_add_le _ _).trans (add_le_add ((PiLp.norm_apply_le u j).trans hu) ?_)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ₁.le)]
        exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le Λ j).trans hΛ) (inv_nonneg.mpr hβ₁.le)
      have hb : ‖probeMaskMul (S j) ω z‖ ≤ M ^ 2 :=
        norm_probeMaskMul_le (S j) (hS j) hM hω hz
      linarith
    calc β₁ * ‖vecMul (vecConj (maskMul (S j) z))
            ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)‖
        ≤ β₁ * (linfNorm (vecConj (maskMul (S j) z)) *
            ‖(dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z‖) :=
          mul_le_mul_of_nonneg_left h1 hβ₁.le
      _ ≤ β₁ * (M * (M + β₁⁻¹ * M + M ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hconj hdiff (norm_nonneg _) hM) hβ₁.le
      _ = β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := by ring
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf; rfl

/-- Uniform norm bound on `gradZAugLagrangian` over balls of radius `M`. -/
theorem gradZAugLagrangian_norm_le (m n N : ℕ) [NeZero m] [NeZero n]
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (hS : ∀ j, IsBinarySubwindowMask (S j)) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {M : ℝ} (hM : 0 ≤ M)
    {u : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {ω : EuclideanSpace ℂ (Fin (m * m))}
    {v : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    {z : EuclideanSpace ℂ (Fin (n * n))}
    {Λ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℂ (Fin (m * m)))}
    {y : PiLp 2 (fun _ : Fin 2 ↦ EuclideanSpace ℂ (Fin (n * n)))}
    (hu : ‖u‖ ≤ M) (hω : ‖ω‖ ≤ M) (hv : ‖v‖ ≤ M) (hz : ‖z‖ ≤ M) (hΛ : ‖Λ‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖gradZAugLagrangian m n N S β₁ β₂ u ω v z Λ y‖ ≤
      (N : ℝ) * β₁ * M * (M + β₁⁻¹ * M + M ^ 2) +
        β₂ * (Real.sqrt 8 * (M + β₂⁻¹ * M) + 8 * M) := by
  rw [gradZAugLagrangian_def]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have h1 : ‖∑ j : Fin N, β₁ • probeMaskAdjMul (S j) ω
      ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)‖ ≤
      (N : ℝ) * β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j : Fin N,
        ‖β₁ • probeMaskAdjMul (S j) ω
            ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)‖ ≤
          β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := fun j ↦ by
      rw [norm_smul, Real.norm_of_nonneg hβ₁.le, probeMaskAdjMul_def]
      have hmt := (hS j).norm_maskTransposeMul_le
        (vecMul (vecConj ω) ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z))
      have hvm := norm_vecMul_le_linfNorm_mul (vecConj ω)
        ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z)
      have hconj : linfNorm (vecConj ω) ≤ M := by
        rw [linfNorm_le_iff _ hM]; intro p; rw [vecConj_apply, norm_star]
        exact (norm_apply_le_linfNorm ω p).trans ((linfNorm_le_norm ω).trans hω)
      have hdiff : ‖(dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z‖ ≤
          M + β₁⁻¹ * M + M ^ 2 := by
        refine (norm_sub_le _ _).trans ?_
        rw [(dftEquiv m).symm.norm_map]
        have ha : ‖u j + β₁⁻¹ • Λ j‖ ≤ M + β₁⁻¹ * M := by
          refine (norm_add_le _ _).trans (add_le_add ((PiLp.norm_apply_le u j).trans hu) ?_)
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ₁.le)]
          exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le Λ j).trans hΛ)
            (inv_nonneg.mpr hβ₁.le)
        have hb : ‖probeMaskMul (S j) ω z‖ ≤ M ^ 2 :=
          norm_probeMaskMul_le (S j) (hS j) hM hω hz
        linarith
      calc β₁ * ‖maskTransposeMul (S j)
              (vecMul (vecConj ω)
                ((dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z))‖
          ≤ β₁ * (linfNorm (vecConj ω) *
              ‖(dftEquiv m).symm (u j + β₁⁻¹ • Λ j) - probeMaskMul (S j) ω z‖) :=
            mul_le_mul_of_nonneg_left (hmt.trans hvm) hβ₁.le
        _ ≤ β₁ * (M * (M + β₁⁻¹ * M + M ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hconj hdiff (norm_nonneg _) hM) hβ₁.le
        _ = β₁ * M * (M + β₁⁻¹ * M + M ^ 2) := by ring
    refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring_nf; rfl
  have h2 : ‖β₂ • (grad2DTranspose n (v + β₂⁻¹ • y) + laplacian2D n z)‖ ≤
      β₂ * (Real.sqrt 8 * (M + β₂⁻¹ * M) + 8 * M) := by
    rw [norm_smul, Real.norm_of_nonneg hβ₂.le]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hβ₂.le
    have hgt : ‖grad2DTranspose n (v + β₂⁻¹ • y)‖ ≤ Real.sqrt 8 * (M + β₂⁻¹ * M) := by
      refine (norm_grad2DTranspose_le n _).trans (mul_le_mul_of_nonneg_left ?_
        (Real.sqrt_nonneg _))
      refine (norm_add_le _ _).trans (add_le_add hv ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hβ₂.le)]
      exact mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr hβ₂.le)
    have hlap : ‖laplacian2D n z‖ ≤ 8 * M :=
      (norm_laplacian2D_le n z).trans (mul_le_mul_of_nonneg_left hz (by norm_num))
    exact add_le_add hgt hlap
  exact add_le_add h1 h2

/-- Uniform positive coordinatewise lower bound on `u`-iterates in IPM mode whenever `d j k ≠ 0`. -/
theorem ipm_iter_norm_lower_bound {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (hinit : ∀ j k, 0 < d j k → pt₀.u j k ≠ 0) :
    ∃ rMin : ℝ, 0 < rMin ∧ ∀ t ω₀ j k, d j k ≠ 0 →
      rMin ≤
        ‖(admmRun m n N blind c₀ .ipm S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j k‖ := by
  classical
  let posPairs : Finset (Fin N × Fin (m * m)) :=
    Finset.univ.filter (fun p : Fin N × Fin (m * m) ↦ d p.1 p.2 ≠ 0)
  by_cases hne : posPairs.Nonempty
  · let f : Fin N × Fin (m * m) → ℝ := fun p ↦
      min ‖pt₀.u p.1 p.2‖ (Real.sqrt (d p.1 p.2 / (1 + β₁)))
    have hf_pos : ∀ p ∈ posPairs, 0 < f p := fun p hp ↦ by
      have hd_ne : d p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hd_pos : 0 < d p.1 p.2 := lt_of_le_of_ne (hd p.1 p.2) (Ne.symm hd_ne)
      exact lt_min (norm_pos_iff.mpr (hinit p.1 p.2 hd_pos))
        (Real.sqrt_pos.mpr (div_pos hd_pos (by linarith)))
    let rMin := posPairs.inf' hne f
    have hrMin_pos : 0 < rMin := (Finset.lt_inf'_iff hne).mpr hf_pos
    refine ⟨rMin, hrMin_pos, fun t ω₀ j k hdk ↦ ?_⟩
    have hmem : (j, k) ∈ posPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩
    exact (Finset.inf'_le f hmem).trans
      (norm_admmRun_u_ge_of_ipm m n N blind hc₀ S hd lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀
        t ω₀ j k)
  · refine ⟨1, zero_lt_one, fun _ _ j k hdk ↦ ?_⟩
    exact (hne ⟨(j, k), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩⟩).elim

private lemma dual_diff_norm_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ β₂ : ℝ) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    {R_dual : ℝ} (hRd : 0 ≤ R_dual)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual) (t : ℕ) (ω₀ : Ω₀) :
    ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ≤
        Real.sqrt R_dual ∧
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ≤
        Real.sqrt R_dual := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hstep : ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ^ 2 +
      ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2 ≤ R_dual :=
    ((hsum_dual ω₀).1.le_tsum t fun k _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)).trans
      (hsum_dual ω₀).2
  constructor <;> refine le_of_pow_le_pow_left₀ two_ne_zero (Real.sqrt_nonneg _) ?_ <;>
    rw [Real.sq_sqrt hRd]
  · linarith [sq_nonneg ‖(run (t + 1) ω₀).y - (run t ω₀).y‖]
  · linarith [sq_nonneg ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖]

private lemma run_v_sub_grad_tendsto {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
    (ω₀ : Ω₀) :
    Tendsto (fun t ↦
      let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
      pt.v - grad2D n pt.z) atTop (𝓝 0) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have h0 := (hsum_dual ω₀).tendsto_atTop_zero
  have hy_sq0 : Tendsto (fun t ↦ ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (fun t ↦ by linarith [sq_nonneg ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖]) h0
  have hcmp : (fun t ↦ ‖(run (t + 1) ω₀).y - (run t ω₀).y‖) =
      fun t ↦ Real.sqrt (‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ^ 2) :=
    funext fun t ↦ (Real.sqrt_sq (norm_nonneg _)).symm
  have hy_n0 : Tendsto (fun t ↦ ‖(run (t + 1) ω₀).y - (run t ω₀).y‖) atTop (𝓝 0) := by
    rw [hcmp]
    simpa [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hy_sq0
  have hy_rel : ∀ t, (run (t + 1) ω₀).y - (run t ω₀).y =
      β₂ • ((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) := fun t ↦ by
    dsimp only [run]
    rw [admmRun_succ, admmStep_y]
    dsimp only
    abel
  have hsucc : Tendsto (fun t ↦ (run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have heq : (fun t ↦ ‖(run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z‖) =
        fun t ↦ β₂⁻¹ * ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ := funext fun t ↦ by
      rw [hy_rel t, norm_smul, Real.norm_of_nonneg hβ₂.le,
        ← mul_assoc, inv_mul_cancel₀ hβ₂.ne', one_mul]
    rw [heq]
    simpa using hy_n0.const_mul β₂⁻¹
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

private lemma run_v_norm_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) (lam α β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂) (δω δz : ℕ → ℝ)
    (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    {R_primal R_dual : ℝ}
    (hz_bdd : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤
        R_primal)
    (hy_diff_le : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ≤
        Real.sqrt R_dual)
    (t : ℕ) (ω₀ : Ω₀) :
    ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v‖ ≤
      max ‖pt₀.v‖ (β₂⁻¹ * Real.sqrt R_dual + Real.sqrt 8 * R_primal) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  cases t with
  | zero => exact le_max_left _ _
  | succ t =>
    refine le_trans ?_ (le_max_right _ _)
    have hy_rel : (run (t + 1) ω₀).y - (run t ω₀).y =
        β₂ • ((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) := by
      dsimp only [run]
      rw [admmRun_succ, admmStep_y]
      dsimp only
      abel
    have hv_sub : ‖(run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z‖ ≤
        β₂⁻¹ * Real.sqrt R_dual := by
      have h1 := mul_le_mul_of_nonneg_left (hy_diff_le t ω₀) (inv_nonneg.mpr hβ₂.le)
      rw [show (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀).y -
          (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y =
        (run (t + 1) ω₀).y - (run t ω₀).y from rfl,
        hy_rel, norm_smul, Real.norm_of_nonneg hβ₂.le,
        ← mul_assoc, inv_mul_cancel₀ hβ₂.ne', one_mul] at h1
      exact h1
    calc ‖(run (t + 1) ω₀).v‖
        = ‖((run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z) +
            grad2D n (run (t + 1) ω₀).z‖ := by rw [sub_add_cancel]
      _ ≤ ‖(run (t + 1) ω₀).v - grad2D n (run (t + 1) ω₀).z‖ +
            ‖grad2D n (run (t + 1) ω₀).z‖ := norm_add_le _ _
      _ ≤ β₂⁻¹ * Real.sqrt R_dual + Real.sqrt 8 * R_primal :=
          add_le_add hv_sub ((norm_grad2D_le n _).trans
            (mul_le_mul_of_nonneg_left (hz_bdd (t + 1) ω₀) (Real.sqrt_nonneg _)))

private lemma run_u_coord_norm_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (hS : ∀ j, IsBinarySubwindowMask (S j))
    (d : Fin N → Fin (m * m) → ℝ) (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    {R_primal R_dual : ℝ} (hRp : 0 ≤ R_primal)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤
          R_primal ∧
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤
          R_primal)
    (hΛ_diff_le : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
        (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ≤
        Real.sqrt R_dual)
    (t : ℕ) (ω₀ : Ω₀) (j : Fin N) :
    ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j‖ ≤
      max ‖pt₀.u‖ (β₁⁻¹ * Real.sqrt R_dual + R_primal ^ 2) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  rw [admmRun_u_eq_at_lastVisitSucc m n N blind c₀ metric S d lam α β₁ β₂ δω δz
    gOmega gZ batch pt₀ ω₀ j t]
  set s := lastVisitSucc j (fun k ↦ batch k ω₀) t
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · rw [hs0]
    exact (PiLp.norm_apply_le pt₀.u j).trans (le_max_left _ _)
  · obtain ⟨τ, hτ⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
    have hj_mem : j ∈ batch τ ω₀ := by
      have hm := mem_pred_of_lastVisitSucc_pos hs_pos
      rw [show lastVisitSucc j (fun k ↦ batch k ω₀) t = τ + 1 from hτ, Nat.succ_sub_one] at hm
      exact hm
    rw [hτ]
    refine le_trans ?_ (le_max_right _ _)
    have hΛj_eq : (run (τ + 1) ω₀).Λ j - (run τ ω₀).Λ j =
        β₁ • ((run (τ + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)) := by
      dsimp only [run]
      rw [admmRun_succ, admmStep_Λ_apply]
      dsimp only
      simp only [hj_mem, ↓reduceIte, add_sub_cancel_left]
    have hu_sub : ‖(run (τ + 1) ω₀).u j -
        dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)‖ ≤
        β₁⁻¹ * Real.sqrt R_dual := by
      have h1 : ‖(run (τ + 1) ω₀).Λ j - (run τ ω₀).Λ j‖ ≤ Real.sqrt R_dual :=
        (PiLp.norm_apply_le ((run (τ + 1) ω₀).Λ - (run τ ω₀).Λ) j).trans (hΛ_diff_le τ ω₀)
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hβ₁.le)
      rwa [hΛj_eq, norm_smul, Real.norm_of_nonneg hβ₁.le,
        ← mul_assoc, inv_mul_cancel₀ hβ₁.ne', one_mul] at h2
    have hpm := norm_dft_probeMaskMul_le (S j) (hS j) hRp
      (hbdd_primal (τ + 1) ω₀).1 (hbdd_primal (τ + 1) ω₀).2
    calc ‖(run (τ + 1) ω₀).u j‖
        = ‖((run (τ + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)) +
            dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖(run (τ + 1) ω₀).u j -
            dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)‖ +
            ‖dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)‖ :=
          norm_add_le _ _
      _ ≤ β₁⁻¹ * Real.sqrt R_dual + R_primal ^ 2 := add_le_add hu_sub hpm

private lemma run_lambda_coord_norm_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    (lam α : ℝ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (β₂ : ℝ)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    {R_primal Mu_coord : ℝ} (hRp : 0 ≤ R_primal)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤
          R_primal ∧
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤
          R_primal)
    (huj_le : ∀ t ω₀ j,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).u j‖ ≤
        Mu_coord)
    (t : ℕ) (ω₀ : Ω₀) (j : Fin N) :
    ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ j‖ ≤
      max ‖pt₀.Λ‖ ((1 + 2 * β₁) * Mu_coord + 2 * β₁ * R_primal ^ 2) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  rw [admmRun_lambda_eq_at_lastVisitSucc m n N blind c₀ metric S d lam α β₁ β₂ δω δz
    gOmega gZ batch pt₀ ω₀ j t]
  set s := lastVisitSucc j (fun k ↦ batch k ω₀) t
  rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
  · rw [hs0]
    exact (PiLp.norm_apply_le pt₀.Λ j).trans (le_max_left _ _)
  · obtain ⟨τ, hτ⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
    have hj_mem : j ∈ batch τ ω₀ := by
      have hm := mem_pred_of_lastVisitSucc_pos hs_pos
      rw [show lastVisitSucc j (fun k ↦ batch k ω₀) t = τ + 1 from hτ, Nat.succ_sub_one] at hm
      exact hm
    rw [hτ]
    refine le_trans ?_ (le_max_right _ _)
    have hu_eq : (run (τ + 1) ω₀).u j = uUpdateVec c₀ metric β₁ (d j)
        (dftEquiv m (probeMaskMul (S j) (run τ ω₀).ω (run τ ω₀).z) - β₁⁻¹ • (run τ ω₀).Λ j) := by
      dsimp only [run]
      rw [admmRun_succ, admmStep_u_apply]
      simp only [hj_mem, ↓reduceIte]
    have hΛ_prev : ‖(run τ ω₀).Λ j‖ ≤ (1 + β₁) * ‖(run (τ + 1) ω₀).u j‖ +
        β₁ * ‖dftEquiv m (probeMaskMul (S j) (run τ ω₀).ω (run τ ω₀).z)‖ := by
      have hb := norm_le_of_uUpdateVec hc₀ metric hβ₁ (hd j)
        (dftEquiv m (probeMaskMul (S j) (run τ ω₀).ω (run τ ω₀).z)) ((run τ ω₀).Λ j)
      rwa [← hu_eq] at hb
    have hΛ_step : (run (τ + 1) ω₀).Λ j = (run τ ω₀).Λ j +
        β₁ • ((run (τ + 1) ω₀).u j -
          dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)) := by
      dsimp only [run]
      rw [admmRun_succ, admmStep_Λ_apply]
      dsimp only
      simp only [hj_mem, ↓reduceIte]
    have hpm_τ := norm_dft_probeMaskMul_le (S j) (hS j) hRp
      (hbdd_primal τ ω₀).1 (hbdd_primal τ ω₀).2
    have hpm_τ1 := norm_dft_probeMaskMul_le (S j) (hS j) hRp
      (hbdd_primal (τ + 1) ω₀).1 (hbdd_primal (τ + 1) ω₀).2
    have htri : ‖(run (τ + 1) ω₀).Λ j‖ ≤ ‖(run τ ω₀).Λ j‖ +
        β₁ * (‖(run (τ + 1) ω₀).u j‖ +
          ‖dftEquiv m (probeMaskMul (S j) (run (τ + 1) ω₀).ω (run (τ + 1) ω₀).z)‖) := by
      rw [hΛ_step]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg hβ₁.le]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) hβ₁.le
    have hu_c := huj_le (τ + 1) ω₀ j
    nlinarith

private lemma run_y_norm_le {Ω₀ : Type*} (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) (c₀ : ℂ) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ)
    (d : Fin N → Fin (m * m) → ℝ) {lam α β₁ β₂ : ℝ}
    (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (pt₀ : ADMMPoint m n N)
    {R_primal Mv : ℝ}
    (hz_bdd : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤
        R_primal)
    (hv_le : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).v‖ ≤ Mv)
    (t : ℕ) (ω₀ : Ω₀) :
    ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ≤
      Real.sqrt (2 * (n * n : ℕ)) * (lam + β₂ * (Mv + Real.sqrt 8 * R_primal)) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  let My_linf : ℝ := lam + β₂ * (Mv + Real.sqrt 8 * R_primal)
  have hlinf := linfNormGradPair_y_le_of_vUpdate hlam hα0 hβ₂ (run t ω₀).z (run t ω₀).y
  have hv_eq : vUpdate lam α β₂ (run t ω₀).z (run t ω₀).y = (run (t + 1) ω₀).v := by
    dsimp only [run]
    rw [admmRun_succ, admmStep_v]
  rw [hv_eq] at hlinf
  have hlinf_le : linfNormGradPair (run t ω₀).y ≤ My_linf := by
    refine hlinf.trans ?_
    dsimp only [My_linf]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hβ₂.le)
    · exact (linfNormGradPair_le_norm _).trans (hv_le (t + 1) ω₀)
    · exact (linfNormGradPair_le_norm _).trans ((norm_grad2D_le n _).trans
        (mul_le_mul_of_nonneg_left (hz_bdd t ω₀) (Real.sqrt_nonneg _)))
  have hMy_nn : 0 ≤ My_linf :=
    (le_max_of_le_left (linfNorm_nonneg ((run t ω₀).y 0))).trans
      ((linfNormGradPair_def _).symm.le.trans hlinf_le)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2 _ (run t ω₀).y, Fin.sum_univ_two]
  have hc : ∀ c : Fin 2, ‖(run t ω₀).y c‖ ^ 2 ≤ (n * n : ℕ) * My_linf ^ 2 := fun c ↦ by
    have hc_linf : linfNorm ((run t ω₀).y c) ≤ My_linf := by
      rw [linfNormGradPair_def] at hlinf_le
      fin_cases c
      · exact (le_max_left _ _).trans hlinf_le
      · exact (le_max_right _ _).trans hlinf_le
    have h1 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_le_sqrt_card_mul_linfNorm ((run t ω₀).y c)).trans
        (mul_le_mul_of_nonneg_left hc_linf (Real.sqrt_nonneg _))) 2
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h1
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith [hc 0, hc 1]

private lemma piLp_finN_norm_le {E : Type*} [NormedAddCommGroup E] (N : ℕ) {C : ℝ}
    (hC : 0 ≤ C) {x : PiLp 2 (fun _ : Fin N ↦ E)} (hx : ∀ j : Fin N, ‖x j‖ ≤ C) :
    ‖x‖ ≤ Real.sqrt N * C := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2 _ x]
  calc ∑ j : Fin N, ‖x j‖ ^ 2
      ≤ ∑ _j : Fin N, C ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx j) 2
    _ = (Real.sqrt N * C) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Uniform iterate boundedness, primal gradient-splitting convergence `v^t - ∇z^t → 0`, uniform
augmented-Lagrangian and exact-gradient bounds, and uniform conditional variance bounds `≤ σ ^ 2`
under `StochasticGradAssumption`, uniform `(ω^t, z^t)` boundedness, and uniform dual-difference
square-summability. -/
theorem bounded_iterates_and_variance {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    (m n N : ℕ) [NeZero m] [NeZero n]
    (blind : Bool) {c₀ : ℂ} (hc₀ : ‖c₀‖ = 1) (metric : FidelityMetric)
    (S : Fin N → Matrix (Fin (m * m)) (Fin (n * n)) ℝ) (hS : ∀ j, IsBinarySubwindowMask (S j))
    {d : Fin N → Fin (m * m) → ℝ} (hd : ∀ j k, 0 ≤ d j k)
    {lam α β₁ β₂ : ℝ} (hlam : 0 < lam) (hα0 : 0 ≤ α) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator m n N) (gZ : ℕ → ZEstimator m n N)
    (batch : ℕ → Ω₀ → Finset (Fin N)) (hbatch : ∀ t, Measurable (batch t))
    (pt₀ : ADMMPoint m n N) (hinit_ipm : metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0)
    {A₁ A₂ A₃ : ℝ}
    (hassume : StochasticGradAssumption μ m n N blind c₀ metric S d lam α β₁ β₂ δω δz
      gOmega gZ batch hbatch pt₀ A₁ A₂ A₃)
    {R_primal R_dual : ℝ} (hRp : 0 ≤ R_primal) (hRd : 0 ≤ R_dual)
    (hbdd_primal : ∀ t ω₀,
      ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).ω‖ ≤
          R_primal ∧
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).z‖ ≤
          R_primal)
    (hsum_dual : ∀ ω₀,
      Summable (fun t ↦
        ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2) ∧
      (∑' t,
        (‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).Λ -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).Λ‖ ^ 2 +
          ‖(admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ (t + 1) ω₀).y -
            (admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀).y‖ ^ 2))
        ≤ R_dual) :
    ∃ (M B G σ : ℝ), 0 < M ∧ 0 < B ∧ 0 < G ∧ 0 < σ ∧
      (∀ t ω₀,
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        ‖pt.u‖ ≤ M ∧ ‖pt.ω‖ ≤ M ∧ ‖pt.v‖ ≤ M ∧ ‖pt.z‖ ≤ M ∧ ‖pt.Λ‖ ≤ M ∧ ‖pt.y‖ ≤ M) ∧
      (∀ ω₀, Tendsto (fun t ↦
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        pt.v - grad2D n pt.z) atTop (𝓝 0)) ∧
      (∀ t ω₀,
        let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
        let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
          (t + 1) ω₀
        |augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt.ω pt.v pt.z pt.Λ pt.y| ≤ B ∧
        |augLagrangian m n N metric S d lam α β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y| ≤ B ∧
        |augLagrangian m n N metric S d lam α β₁ β₂ pt.u pt.ω pt.v pt.z pt.Λ pt.y| ≤ B ∧
        ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 ≤ G ∧
        ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 ≤ G) ∧
      (∀ t,
        (μ[fun ω₀ ↦
          let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gOmega t (batch t ω₀) pt1.u pt.ω pt.v pt.z pt.Λ pt.y‖ ^ 2 |
          omegaStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
          ≤ᵐ[μ]
        fun ω₀ ↦
          let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradOmegaAugLagrangian m n N S β₁ pt1.u pt.ω pt.z pt.Λ‖ ^ 2 + σ ^ 2) ∧
        (μ[fun ω₀ ↦
          let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gZ t (batch t ω₀) pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 |
          zStepSigma m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch hbatch pt₀ t]
          ≤ᵐ[μ]
        fun ω₀ ↦
          let pt := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ t ω₀
          let pt1 := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
            (t + 1) ω₀
          ‖gradZAugLagrangian m n N S β₁ β₂ pt1.u pt1.ω pt1.v pt.z pt.Λ pt.y‖ ^ 2 + σ ^ 2)) := by
  let run := admmRun m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀
  have hΛ_diff_le : ∀ t ω₀, ‖(run (t + 1) ω₀).Λ - (run t ω₀).Λ‖ ≤ Real.sqrt R_dual := fun t ω₀ ↦
    (dual_diff_norm_le m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ hRd
      hsum_dual t ω₀).1
  have hy_diff_le : ∀ t ω₀, ‖(run (t + 1) ω₀).y - (run t ω₀).y‖ ≤ Real.sqrt R_dual := fun t ω₀ ↦
    (dual_diff_norm_le m n N blind c₀ metric S d lam α β₁ β₂ δω δz gOmega gZ batch pt₀ hRd
      hsum_dual t ω₀).2
  have hv_tendsto : ∀ ω₀, Tendsto (fun t ↦ (run t ω₀).v - grad2D n (run t ω₀).z) atTop (𝓝 0) :=
    run_v_sub_grad_tendsto m n N blind c₀ metric S d lam α β₁ hβ₂ δω δz gOmega gZ batch pt₀
      fun ω₀ ↦ (hsum_dual ω₀).1
  let Mv : ℝ := max ‖pt₀.v‖ (β₂⁻¹ * Real.sqrt R_dual + Real.sqrt 8 * R_primal)
  have hv_le : ∀ t ω₀, ‖(run t ω₀).v‖ ≤ Mv := fun t ω₀ ↦
    run_v_norm_le m n N blind c₀ metric S d lam α β₁ hβ₂ δω δz gOmega gZ batch pt₀
      (fun t' ω' ↦ (hbdd_primal t' ω').2) hy_diff_le t ω₀
  let Mu_coord : ℝ := max ‖pt₀.u‖ (β₁⁻¹ * Real.sqrt R_dual + R_primal ^ 2)
  have hMu_coord_nn : 0 ≤ Mu_coord := le_max_of_le_left (norm_nonneg _)
  have huj_le : ∀ t ω₀ j, ‖(run t ω₀).u j‖ ≤ Mu_coord :=
    run_u_coord_norm_le m n N blind c₀ metric S hS d lam α hβ₁ β₂ δω δz gOmega gZ batch pt₀ hRp
      hbdd_primal hΛ_diff_le
  let Mu : ℝ := Real.sqrt N * Mu_coord
  have hu_le : ∀ t ω₀, ‖(run t ω₀).u‖ ≤ Mu := fun t ω₀ ↦
    piLp_finN_norm_le N hMu_coord_nn (huj_le t ω₀)
  let MΛ_coord : ℝ := max ‖pt₀.Λ‖ ((1 + 2 * β₁) * Mu_coord + 2 * β₁ * R_primal ^ 2)
  have hMΛ_coord_nn : 0 ≤ MΛ_coord := le_max_of_le_left (norm_nonneg _)
  have hΛj_le : ∀ t ω₀ j, ‖(run t ω₀).Λ j‖ ≤ MΛ_coord :=
    run_lambda_coord_norm_le m n N blind hc₀ metric S hS hd lam α hβ₁ β₂ δω δz gOmega gZ batch
      pt₀ hRp hbdd_primal huj_le
  let MΛ : ℝ := Real.sqrt N * MΛ_coord
  have hΛ_le : ∀ t ω₀, ‖(run t ω₀).Λ‖ ≤ MΛ := fun t ω₀ ↦
    piLp_finN_norm_le N hMΛ_coord_nn (hΛj_le t ω₀)
  let My : ℝ := Real.sqrt (2 * (n * n : ℕ)) * (lam + β₂ * (Mv + Real.sqrt 8 * R_primal))
  have hy_le : ∀ t ω₀, ‖(run t ω₀).y‖ ≤ My :=
    run_y_norm_le m n N blind c₀ metric S d hlam hα0 hβ₂ δω δz gOmega gZ batch pt₀
      (fun t' ω' ↦ (hbdd_primal t' ω').2) hv_le
  let M : ℝ := max 1 (max R_primal (max Mv (max Mu (max MΛ My))))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hpt_bdd : ∀ t ω₀,
      ‖(run t ω₀).u‖ ≤ M ∧ ‖(run t ω₀).ω‖ ≤ M ∧ ‖(run t ω₀).v‖ ≤ M ∧
        ‖(run t ω₀).z‖ ≤ M ∧ ‖(run t ω₀).Λ‖ ≤ M ∧ ‖(run t ω₀).y‖ ≤ M := fun t ω₀ ↦ by
    have hRp_M : R_primal ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have hMv_M : Mv ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hMu_M : Mu ≤ M := (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    have hMΛ_M : MΛ ≤ M := (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    have hMy_M : My ≤ M := (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
    exact ⟨(hu_le t ω₀).trans hMu_M, (hbdd_primal t ω₀).1.trans hRp_M,
      (hv_le t ω₀).trans hMv_M, (hbdd_primal t ω₀).2.trans hRp_M,
      (hΛ_le t ω₀).trans hMΛ_M, (hy_le t ω₀).trans hMy_M⟩
  have hrMin_ex : ∃ rMin : ℝ, 0 < rMin ∧ ∀ t ω₀,
      metric = .ipm → ∀ j k, d j k ≠ 0 → rMin ≤ ‖(run t ω₀).u j k‖ := by
    cases metric with
    | agm => exact ⟨1, zero_lt_one, fun _ _ h ↦ by cases h⟩
    | ipm =>
      obtain ⟨rMin, hrMin, hlow⟩ := ipm_iter_norm_lower_bound m n N blind hc₀ S hd lam α hβ₁ β₂
        δω δz gOmega gZ batch pt₀ (hinit_ipm rfl)
      exact ⟨rMin, hrMin, fun t ω₀ _ j k hdk ↦ hlow t ω₀ j k hdk⟩
  obtain ⟨rMin, hrMin_pos, hrMin_low⟩ := hrMin_ex
  let B0 : ℝ :=
    (∑ j : Fin N, ∑ k : Fin (m * m),
      (1 / 2 * (M + Real.sqrt |d j k|) ^ 2 + 1 / 2 * M ^ 2 +
        |d j k| * max (|Real.log (rMin ^ 2)|) (|Real.log ((M + 1) ^ 2)|))) +
    (N : ℝ) * (M * (M + M ^ 2) + β₁ / 2 * (M + M ^ 2) ^ 2) +
    |lam| * (1 + |α|) * Real.sqrt (2 * (n * n : ℕ)) * M +
    M * (M + Real.sqrt 8 * M) + β₂ / 2 * (M + Real.sqrt 8 * M) ^ 2
  let B : ℝ := max 1 B0
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let G0_ω : ℝ := ((N : ℝ) * β₁ * M * (M + β₁⁻¹ * M + M ^ 2)) ^ 2
  let G0_z : ℝ :=
    ((N : ℝ) * β₁ * M * (M + β₁⁻¹ * M + M ^ 2) +
      β₂ * (Real.sqrt 8 * (M + β₂⁻¹ * M) + 8 * M)) ^ 2
  let G : ℝ := max 1 (max G0_ω G0_z)
  have hG_pos : 0 < G := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBG_bounds : ∀ t ω₀,
      |augLagrangian m n N metric S d lam α β₁ β₂
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y| ≤
        B ∧
      |augLagrangian m n N metric S d lam α β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run t ω₀).z
        (run t ω₀).Λ (run t ω₀).y| ≤ B ∧
      |augLagrangian m n N metric S d lam α β₁ β₂
        (run t ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y| ≤ B ∧
      ‖gradOmegaAugLagrangian m n N S β₁
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).z (run t ω₀).Λ‖ ^ 2 ≤ G ∧
      ‖gradZAugLagrangian m n N S β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run t ω₀).z
        (run t ω₀).Λ (run t ω₀).y‖ ^ 2 ≤ G := fun t ω₀ ↦ by
    obtain ⟨hu0, hω0, hv0, hz0, hΛ0, hy0⟩ := hpt_bdd t ω₀
    obtain ⟨hu1, hω1, hv1, _, _, _⟩ := hpt_bdd (t + 1) ω₀
    have hL1 := (augLagrangian_abs_le m n N metric S hS d lam α β₁ β₂ hβ₁ hβ₂ hrMin_pos hM_pos.le
      hu1 hω0 hv0 hz0 hΛ0 hy0 (hrMin_low (t + 1) ω₀)).trans (le_max_right 1 B0)
    have hL2 := (augLagrangian_abs_le m n N metric S hS d lam α β₁ β₂ hβ₁ hβ₂ hrMin_pos hM_pos.le
      hu1 hω1 hv1 hz0 hΛ0 hy0 (hrMin_low (t + 1) ω₀)).trans (le_max_right 1 B0)
    have hL3 := (augLagrangian_abs_le m n N metric S hS d lam α β₁ β₂ hβ₁ hβ₂ hrMin_pos hM_pos.le
      hu0 hω0 hv0 hz0 hΛ0 hy0 (hrMin_low t ω₀)).trans (le_max_right 1 B0)
    have hgω := (pow_le_pow_left₀ (norm_nonneg _)
      (gradOmegaAugLagrangian_norm_le m n N S hS hβ₁ hM_pos.le hu1 hω0 hz0 hΛ0) 2).trans
      ((le_max_left G0_ω G0_z).trans (le_max_right 1 _))
    have hgz := (pow_le_pow_left₀ (norm_nonneg _)
      (gradZAugLagrangian_norm_le m n N S hS hβ₁ hβ₂ hM_pos.le hu1 hω1 hv1 hz0 hΛ0 hy0) 2).trans
      ((le_max_right G0_ω G0_z).trans (le_max_right 1 _))
    exact ⟨hL1, hL2, hL3, hgω, hgz⟩
  let σ : ℝ := Real.sqrt (A₁ * B + A₂ * G + A₃)
  have hσ_arg_pos : 0 < A₁ * B + A₂ * G + A₃ :=
    add_pos (add_pos (mul_pos hassume.hA₁ hB_pos) (mul_pos hassume.hA₂ hG_pos)) hassume.hA₃
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_arg_pos
  have hσ_sq : σ ^ 2 = A₁ * B + A₂ * G + A₃ := Real.sq_sqrt hσ_arg_pos.le
  refine ⟨M, B, G, σ, hM_pos, hB_pos, hG_pos, hσ_pos, hpt_bdd, hv_tendsto, hBG_bounds, fun t ↦ ?_⟩
  constructor
  · filter_upwards [hassume.smooth_omega t] with ω₀ hω₀
    obtain ⟨hL1, _, _, hgω, _⟩ := hBG_bounds t ω₀
    have hL1' : augLagrangian m n N metric S d lam α β₁ β₂
        (run (t + 1) ω₀).u (run t ω₀).ω (run t ω₀).v (run t ω₀).z (run t ω₀).Λ (run t ω₀).y ≤ B :=
      (le_abs_self _).trans hL1
    dsimp only at hω₀ ⊢
    rw [hσ_sq]
    nlinarith [hassume.hA₁, hassume.hA₂]
  · filter_upwards [hassume.smooth_z t] with ω₀ hω₀
    obtain ⟨_, hL2, _, _, hgz⟩ := hBG_bounds t ω₀
    have hL2' : augLagrangian m n N metric S d lam α β₁ β₂
        (run (t + 1) ω₀).u (run (t + 1) ω₀).ω (run (t + 1) ω₀).v (run t ω₀).z
        (run t ω₀).Λ (run t ω₀).y ≤ B := (le_abs_self _).trans hL2
    dsimp only at hω₀ ⊢
    rw [hσ_sq]
    nlinarith [hassume.hA₁, hassume.hA₂]

end BoundedSequence

end Papers.arxiv_2301_02386
