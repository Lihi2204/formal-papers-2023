module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Behrendt, Matthew Longmire, Zachary
   I. Bell, Matthew Hale, "Distributed Asynchronous Discrete-Time Feedback Optimization",
   arXiv:2312.00646, https://arxiv.org/abs/2312.00646. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_00646/README.md.
-/

public import Papers.arxiv_2312_00646.AsyncTrajectory

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Delay Perturbation Bounds: Lemmas 3, 4, 5, 9, and 13

Projection, outdated input, plant-measurement, two-window output-step, and bounded step-window
bounds (Lemmas 3, 4, 5, 9, and 13 of `arXiv:2312.00646v1`, Section 5 and Appendices B--C).

## Formalization notes

In `Lemmas/Lemma9.tex:1-6`, the single-window bound
$\delta(k) \le B^2 m \lVert C\rVert^2 \beta(k)$ fails for $B \ge 2$
(`lemma9_unrepaired_counterexample`) because a measurement at
$\tau \in [k - B, k - 1] \cap \mathcal{M}^j$ compares $y_j(\tau)$ against
$y_j(\mu^j_j(\tau))$ with $\mu^j_j(\tau) \ge k - 2B$. Pairwise disjointness of
$[\mu^j_j(\tau), \tau)$ gives $\delta(k) \le B N \lVert C\rVert^2 (\beta(k - B) + \beta(k))$
(`lemma9_q_bound_sharp`, `lemma9_q_bound_two_window`), and for $B = 1$ gives $\delta(1) = 0$ and
$\delta(k) \le \lVert C\rVert^2 \beta(k - 1)$ (`lemma9_q_bound_one`).
-/

public section

open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Lemmas 3, 4, 5, 9, and 13 -/

section DelayLemmas

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

/-- **Lemma 3** (`\label{lem:projection}`, `Lemmas/Lemma3.tex:1-16`): projected-gradient inner
product bound for agent $i$'s input increment $s_i(k)$ against its block feedback gradient. -/
theorem lemma3_projection {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {sched : AsyncSchedule N} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {k : ℕ} (hγ : 0 < γ (epochOf k)) (i : Fin N) :
    ⟪stepX P epochOf γ sched x₀ k i,
      P.blockFeedbackGrad (epochOf k) i
        (onboardX P epochOf γ sched x₀ i k) (onboardY P epochOf γ sched x₀ i k)⟫_ℝ ≤
      -(1 / γ (epochOf k)) * ‖stepX P epochOf γ sched x₀ k i‖ ^ 2 := by
  by_cases hk : k ∈ sched.compSet i
  · have hmem : trueX P epochOf γ sched x₀ k i ∈ P.xBlock i :=
      (P.mem_xSet_iff.mp (trueX_mem_xSet hC hx₀ k)) i
    rw [P.hasPolyhedralConstraints_def] at hC
    rw [stepX_apply_of_mem P epochOf γ sched x₀ hk, P.localUpdateMap_def, onboardX_self,
      real_inner_comm]
    exact Optimization.inner_neg_smul_metricProj_le
      (hC.2.2.2.1 i).2.2.isClosed (hC.2.2.2.1 i).2.2.convex hmem _ hγ
  · simp [stepX_apply_of_notMem P epochOf γ sched x₀ hk]

/-- **Lemma 4** (`\label{lem:outOfDate}`, `Lemmas/Lemma4.tex:1-4`): norm bound on agent $i$'s
outdated input discrepancy $x^i(k) - x(k)$ over the preceding $B$ ticks. -/
theorem lemma4_out_of_date (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    ‖onboardX P epochOf γ sched x₀ i k - trueX P epochOf γ sched x₀ k‖ ≤
      ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepXInt P epochOf γ sched x₀ τ‖ := by
  classical
  rw [isPartiallyAsynchronous_def] at hPA
  let masked : ℤ → InputSpace nBlock := fun τ ↦
    WithLp.toLp 2 fun j : Fin N ↦
      if (sched.tau i j k : ℤ) ≤ τ then stepXInt P epochOf γ sched x₀ τ j else 0
  have hdecomp : trueX P epochOf γ sched x₀ k - onboardX P epochOf γ sched x₀ i k =
      ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), masked τ := PiLp.ext fun j ↦ by
    have htau := hPA.2.2.2.1 i j k
    rw [PiLp.sub_apply, onboardX_apply_of_le P epochOf γ sched x₀ htau.2,
      trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ htau.2 j]
    simp only [masked, WithLp.ofLp_sum, Finset.sum_apply, ← Finset.sum_filter]
    congr 1; ext τ; simp only [Finset.mem_Ico, Finset.mem_filter]; omega
  have hle : ∀ τ : ℤ, ‖masked τ‖ ≤ ‖stepXInt P epochOf γ sched x₀ τ‖ := fun τ ↦ by
    have hsq : ‖masked τ‖ ^ 2 ≤ ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) (masked τ),
        PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) (stepXInt P epochOf γ sched x₀ τ)]
      refine Finset.sum_le_sum fun j _ ↦ ?_; dsimp [masked]; split_ifs <;> simp
    nlinarith [norm_nonneg (masked τ), norm_nonneg (stepXInt P epochOf γ sched x₀ τ)]
  rw [norm_sub_rev, hdecomp]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ hle τ)

/-- **Lemma 5** (`\label{lem:measurement}`, `Lemmas/Lemma5.tex:1-6`): norm bound on agent $i$'s
outdated plant-measurement discrepancy $y^i(k) - y(k)$ over the preceding $B$ ticks. -/
theorem lemma5_measurement (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (i : Fin N) (k : ℕ) :
    ‖onboardY P epochOf γ sched x₀ i k - trueY P epochOf γ sched x₀ k‖ ≤
      (N : ℝ) * ‖P.C‖ *
        ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepXInt P epochOf γ sched x₀ τ‖ := by
  rw [isPartiallyAsynchronous_def] at hPA
  set diff : OutputSpace mBlock := trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i k
  set S : ℝ := ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepXInt P epochOf γ sched x₀ τ‖
  have hnorm_le : ‖diff‖ ≤ ∑ j : Fin N, ‖diff j‖ := by
    have hsq : ‖diff‖ ^ 2 ≤ (∑ j : Fin N, ‖diff j‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := AgentOutputSpace mBlock) diff]
      exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun j _ ↦ norm_nonneg (diff j)
    have hnn : 0 ≤ ∑ j : Fin N, ‖diff j‖ := Finset.sum_nonneg fun j _ ↦ norm_nonneg (diff j)
    nlinarith [norm_nonneg diff]
  have hcoord : ∀ j : Fin N, ‖diff j‖ ≤ ‖P.C‖ * S := fun j ↦ by
    have hmu := hPA.2.2.2.2 i j k
    have hdj : diff j = rowBlock P.C j
        (trueX P epochOf γ sched x₀ k - trueX P epochOf γ sched x₀ (sched.mu i j k)) := by
      simp [diff, onboardY_apply_of_le P epochOf γ sched x₀ hmu.2, trueY_def, map_sub]
    have hsub : Finset.Ico (sched.mu i j k : ℤ) (k : ℤ) ⊆
        Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) := fun τ hτ ↦ by
      rw [Finset.mem_Ico] at hτ ⊢; omega
    have hC_step : ‖diff j‖ ≤ ‖P.C‖ *
        ‖trueX P epochOf γ sched x₀ k - trueX P epochOf γ sched x₀ (sched.mu i j k)‖ := by
      rw [hdj]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_rowBlock_le P.C j) (norm_nonneg _))
    refine hC_step.trans ?_
    rw [trueX_sub_eq_sum_stepXInt P epochOf γ sched x₀ hmu.2]
    exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)) (norm_nonneg P.C)
  rw [norm_sub_rev]
  calc ‖diff‖ ≤ ∑ j : Fin N, ‖diff j‖ := hnorm_le
    _ ≤ ∑ _ : Fin N, ‖P.C‖ * S := Finset.sum_le_sum fun j _ ↦ hcoord j
    _ = (N : ℝ) * ‖P.C‖ * S := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Sharp Lemma 9** (`\label{lem:qBound}`, `Lemmas/Lemma9.tex:1-6`, repaired two-window bound):
pairwise disjointness of $[\mu^j_j(\tau), \tau)$ for $\tau \in [k - B, k) \cap \mathcal{M}^j$ gives
$\delta(k) \le B N \lVert C\rVert^2 (\beta(k - B) + \beta(k))$. -/
theorem lemma9_q_bound_sharp (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (k : ℕ) :
    deltaMetric P epochOf γ sched x₀ B k ≤
      (B : ℝ) * (N : ℝ) * ‖P.C‖ ^ 2 *
        (betaMetric P epochOf γ sched x₀ B (k - B) + betaMetric P epochOf γ sched x₀ B k) := by
  classical
  rw [isPartiallyAsynchronous_def] at hPA
  have hdelta_nat : deltaMetric P epochOf γ sched x₀ B k =
      ∑ t ∈ Finset.Ico (k - B) k, ‖stepY P epochOf γ sched x₀ t‖ ^ 2 := by
    rw [deltaMetric_def, ← Finset.sum_filter_add_sum_filter_not _ (fun τ : ℤ ↦ 0 ≤ τ)]
    have hneg0 : ∑ τ ∈ (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ)).filter (fun τ ↦ ¬ 0 ≤ τ),
        ‖stepYInt P epochOf γ sched x₀ τ‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun τ hτ ↦ by
        simp [stepYInt_of_neg P epochOf γ sched x₀ (not_le.mp (Finset.mem_filter.mp hτ).2)]
    rw [hneg0, add_zero]; symm
    refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ)) ?_ ?_ ?_ fun _ _ ↦ by simp
    · intro t ht; rw [Finset.mem_Ico] at ht; rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨by omega, Int.ofNat_lt.mpr ht.2⟩, Int.natCast_nonneg t⟩
    · intro _ _ _ _ h; exact Int.ofNat.inj h
    · intro τ hτ; rw [Finset.mem_filter, Finset.mem_Ico] at hτ
      exact ⟨τ.toNat, Finset.mem_Ico.mpr (by omega), Int.toNat_of_nonneg hτ.2⟩
  set wSum : ℝ := betaMetric P epochOf γ sched x₀ B (k - B) + betaMetric P epochOf γ sched x₀ B k
  have hagent : ∀ j : Fin N, ∑ t ∈ Finset.Ico (k - B) k, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 ≤
      (B : ℝ) * ‖P.C‖ ^ 2 * wSum := fun j ↦ by
    let Mj := (Finset.Ico (k - B) k).filter (fun t ↦ t ∈ sched.measSet j)
    let I : ℕ → Finset ℤ := fun t ↦ Finset.Ico (sched.mu j j t : ℤ) (t : ℤ)
    have hfilt : ∑ t ∈ Finset.Ico (k - B) k, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 =
        ∑ t ∈ Mj, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun t : ℕ ↦ t ∈ sched.measSet j)]
      have h0 : ∑ t ∈ (Finset.Ico (k - B) k).filter (fun t ↦ t ∉ sched.measSet j),
          ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          simp [stepY_apply_of_notMem P epochOf γ sched x₀ (Finset.mem_filter.mp ht).2]
      dsimp [Mj]; linarith
    have hdisj : (Mj : Set ℕ).PairwiseDisjoint I := fun t₁ ht₁ t₂ ht₂ hne ↦ by
      change Disjoint (I t₁) (I t₂); rw [Finset.disjoint_left]; intro s hs₁ hs₂
      rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂; rw [Finset.mem_Ico] at hs₁ hs₂
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := sched.le_mu_self_of_lt_of_mem hlt ht₁.2; omega
      · have := sched.le_mu_self_of_lt_of_mem hgt ht₂.2; omega
    have hstep : ∀ t ∈ Mj, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 ≤
        (B : ℝ) * ‖P.C‖ ^ 2 * ∑ s ∈ I t, ‖stepXInt P epochOf γ sched x₀ s‖ ^ 2 := fun t ht ↦ by
      have hmu_le := sched.mu_self_le j t
      have hmu_lb := (hPA.2.2.2.2 j j t).1
      have hnorm : ‖stepY P epochOf γ sched x₀ t j‖ ≤
          ‖P.C‖ * ‖trueX P epochOf γ sched x₀ t - trueX P epochOf γ sched x₀ (sched.mu j j t)‖ := by
        rw [stepY_apply_of_mem P epochOf γ sched x₀ (Finset.mem_filter.mp ht).2]
        simp only [trueY_def, ← rowBlock_apply, ← map_sub]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_rowBlock_le P.C j) (norm_nonneg _))
      have hsq1 : ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 ≤ ‖P.C‖ ^ 2 *
          ‖trueX P epochOf γ sched x₀ t - trueX P epochOf γ sched x₀ (sched.mu j j t)‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have hcs : ‖trueX P epochOf γ sched x₀ t - trueX P epochOf γ sched x₀ (sched.mu j j t)‖ ^ 2 ≤
          (B : ℝ) * ∑ s ∈ I t, ‖stepXInt P epochOf γ sched x₀ s‖ ^ 2 := by
        rw [trueX_sub_eq_sum_stepXInt P epochOf γ sched x₀ hmu_le]
        exact norm_sum_Ico_sq_le _ (by omega) le_rfl le_rfl
      linarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg ‖P.C‖)]
    have hunion : ∑ s ∈ Mj.biUnion I, ‖stepXInt P epochOf γ sched x₀ s‖ ^ 2 ≤ wSum := by
      rcases le_or_gt k B with hkB | hBk
      · have hsub : Mj.biUnion I ⊆ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) := fun s hs ↦ by
          rcases Finset.mem_biUnion.mp hs with ⟨t, ht, hst⟩
          have := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
          have := Finset.mem_Ico.mp hst; rw [Finset.mem_Ico]; omega
        dsimp [wSum]; rw [Nat.sub_eq_zero_of_le hkB, betaMetric_zero, zero_add, betaMetric_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      · have hsub : Mj.biUnion I ⊆
            Finset.Ico (((k - B : ℕ) : ℤ) - (B : ℤ)) ((k - B : ℕ) : ℤ) ∪
              Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) := fun s hs ↦ by
          rcases Finset.mem_biUnion.mp hs with ⟨t, ht, hst⟩
          have := Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1
          have := Finset.mem_Ico.mp hst; have := (hPA.2.2.2.2 j j t).1
          rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]; omega
        have hdisj_w : Disjoint (Finset.Ico (((k - B : ℕ) : ℤ) - (B : ℤ)) ((k - B : ℕ) : ℤ))
            (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ)) := by
          rw [Finset.disjoint_left]; intro s h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
        dsimp [wSum]; rw [betaMetric_def, betaMetric_def, ← Finset.sum_union hdisj_w]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    rw [hfilt]
    calc ∑ t ∈ Mj, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2
        ≤ ∑ t ∈ Mj, (B : ℝ) * ‖P.C‖ ^ 2 * ∑ s ∈ I t, ‖stepXInt P epochOf γ sched x₀ s‖ ^ 2 :=
          Finset.sum_le_sum hstep
      _ = (B : ℝ) * ‖P.C‖ ^ 2 * ∑ s ∈ Mj.biUnion I, ‖stepXInt P epochOf γ sched x₀ s‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
      _ ≤ (B : ℝ) * ‖P.C‖ ^ 2 * wSum := mul_le_mul_of_nonneg_left hunion (by positivity)
  rw [hdelta_nat]
  calc ∑ t ∈ Finset.Ico (k - B) k, ‖stepY P epochOf γ sched x₀ t‖ ^ 2
      = ∑ j : Fin N, ∑ t ∈ Finset.Ico (k - B) k, ‖stepY P epochOf γ sched x₀ t j‖ ^ 2 := by
        simp_rw [norm_stepY_sq_eq_sum]; exact Finset.sum_comm
    _ ≤ ∑ _ : Fin N, (B : ℝ) * ‖P.C‖ ^ 2 * wSum := Finset.sum_le_sum fun j _ ↦ hagent j
    _ = (B : ℝ) * (N : ℝ) * ‖P.C‖ ^ 2 * wSum := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem lemma9_q_bound_sharp_of_le (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) {sched : AsyncSchedule N} {B k : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (hk : k ≤ B) (x₀ : InputSpace nBlock) :
    deltaMetric P epochOf γ sched x₀ B k ≤
      (B : ℝ) * (N : ℝ) * ‖P.C‖ ^ 2 * betaMetric P epochOf γ sched x₀ B k := by
  have h := lemma9_q_bound_sharp P epochOf γ hPA x₀ k
  rwa [Nat.sub_eq_zero_of_le hk, betaMetric_zero, zero_add] at h

/-- **Repaired Lemma 9** (`\label{lem:qBound}`, with the $B^2 m \lVert C\rVert^2$ coefficient):
under Assumptions 2 and 5, $\delta(k) \le B^2 m \lVert C\rVert^2 (\beta(k - B) + \beta(k))$. -/
theorem lemma9_q_bound_two_window {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hPA : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (k : ℕ) :
    deltaMetric P epochOf γ sched x₀ B k ≤
      (B : ℝ) ^ 2 * (totalOutputDim mBlock : ℝ) * ‖P.C‖ ^ 2 *
        (betaMetric P epochOf γ sched x₀ B (k - B) + betaMetric P epochOf γ sched x₀ B k) := by
  have hB1 : 1 ≤ B := ((isPartiallyAsynchronous_def _ _).mp hPA).1
  have hBN : B * N ≤ B ^ 2 * totalOutputDim mBlock := by
    rw [P.hasPolyhedralConstraints_def] at hC
    have hNm : N ≤ totalOutputDim mBlock := by
      rw [totalOutputDim_def]
      exact (by simp : N = ∑ _ : Fin N, 1).trans_le (Finset.sum_le_sum fun i _ ↦ hC.2.2.1 i)
    exact Nat.mul_le_mul (by nlinarith) hNm
  have hBNr : (B : ℝ) * (N : ℝ) ≤ (B : ℝ) ^ 2 * (totalOutputDim mBlock : ℝ) := by
    exact_mod_cast hBN
  have hw_nn : 0 ≤ betaMetric P epochOf γ sched x₀ B (k - B) +
      betaMetric P epochOf γ sched x₀ B k :=
    add_nonneg (betaMetric_nonneg _ _ _ _ _ _ _) (betaMetric_nonneg _ _ _ _ _ _ _)
  exact (lemma9_q_bound_sharp P epochOf γ hPA x₀ k).trans (by
    have := mul_le_mul_of_nonneg_right hBNr (mul_nonneg (sq_nonneg ‖P.C‖) hw_nn); linarith)

theorem deltaMetric_one_one (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} (hPA : IsPartiallyAsynchronous sched 1) (x₀ : InputSpace nBlock) :
    deltaMetric P epochOf γ sched x₀ 1 1 = 0 := by
  rw [isPartiallyAsynchronous_def] at hPA
  have h0_mem : ∀ j : Fin N, 0 ∈ sched.measSet j := fun j ↦ by
    obtain ⟨τ, hτ, hmem⟩ := hPA.2.2.1 j 0
    rwa [show τ = 0 by rw [Finset.mem_Ico] at hτ; omega] at hmem
  have hstep0 : stepY P epochOf γ sched x₀ 0 = 0 := PiLp.ext fun j ↦ by
    rw [stepY_apply_of_mem P epochOf γ sched x₀ (h0_mem j), sched.mu_self_zero, sub_self]; rfl
  have hIco : Finset.Ico (((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) = {((0 : ℕ) : ℤ)} := by
    decide
  rw [deltaMetric_def, hIco, Finset.sum_singleton, stepYInt_natCast, hstep0, norm_zero,
    zero_pow (by decide)]

/-- **Lemma 9 for $B = 1$**: when $B = 1$, every agent measures at every tick
so $\mu^j_j(k - 1) = k - 2$ is independent of $j$, giving $\delta(k) \le \lVert C\rVert^2
\beta(k - 1)$ for all $k \ge 0$. -/
theorem lemma9_q_bound_one (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} (hPA : IsPartiallyAsynchronous sched 1) (x₀ : InputSpace nBlock)
    (k : ℕ) :
    deltaMetric P epochOf γ sched x₀ 1 k ≤
      ‖P.C‖ ^ 2 * betaMetric P epochOf γ sched x₀ 1 (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [deltaMetric_one_one P epochOf γ hPA x₀]
    | succ r =>
      have hPA' := (isPartiallyAsynchronous_def _ _).mp hPA
      have hall_meas : ∀ (j : Fin N) (t : ℕ), t ∈ sched.measSet j := fun j t ↦ by
        obtain ⟨τ, hτ, hmem⟩ := hPA'.2.2.1 j t
        rwa [show τ = t by rw [Finset.mem_Ico] at hτ; omega] at hmem
      have hstep_eq : stepY P epochOf γ sched x₀ (r + 1) =
          P.C (stepX P epochOf γ sched x₀ r) := PiLp.ext fun j ↦ by
        have hmu : sched.mu j j (r + 1) = r := by
          rw [sched.mu_self_succ, ite_eq_left (hall_meas j r)]
        simp [stepY_apply_of_mem P epochOf γ sched x₀ (hall_meas j (r + 1)), hmu, trueY_def,
          stepX_def, map_sub]
      have hIco1 : Finset.Ico (((r + 1 + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) ((r + 1 + 1 : ℕ) : ℤ) =
          {((r + 1 : ℕ) : ℤ)} := by ext τ; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      have hIco2 : Finset.Ico (((r + 1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
          {(r : ℤ)} := by ext τ; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp only [Nat.add_sub_cancel]
      rw [deltaMetric_def, betaMetric_def, hIco1, hIco2, Finset.sum_singleton,
        Finset.sum_singleton, stepYInt_natCast, stepXInt_natCast, hstep_eq]
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
        (ContinuousLinearMap.le_opNorm P.C (stepX P epochOf γ sched x₀ r)) 2

private noncomputable def ceAgentUnit : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)

private noncomputable def ceInputUnit : InputSpace (fun _ : Fin 1 ↦ 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦ ceAgentUnit

private lemma ceAgent_ext {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i; fin_cases i; exact h

private lemma ceInput_ext {x y : InputSpace (fun _ : Fin 1 ↦ 1)} (h : (x 0) 0 = (y 0) 0) :
    x = y := PiLp.ext fun i ↦ by fin_cases i; exact ceAgent_ext h

private lemma ceQuadratic_props (c : InputSpace (fun _ : Fin 1 ↦ 1)) :
    ContDiff ℝ 2 (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) ∧
      StrongConvexOn Set.univ 1 (fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) ∧
      ∀ x, gradient (fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) x = x - c := by
  have hsc : StrongConvexOn Set.univ 1
      (fun x : InputSpace (fun _ : Fin 1 ↦ 1) ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]
    have haff : (fun x : InputSpace (fun _ : Fin 1 ↦ 1) ↦
          (1 / 2 : ℝ) * ‖x - c‖ ^ 2 - (1 : ℝ) / 2 * ‖x‖ ^ 2) =
        fun x ↦ -⟪c, x⟫_ℝ + (1 / 2 : ℝ) * ‖c‖ ^ 2 :=
      funext fun x ↦ by rw [norm_sub_sq_real, real_inner_comm]; ring
    rw [haff]; exact ((-(innerSL ℝ c).toLinearMap).convexOn convex_univ).add_const _
  have hcd : ContDiff ℝ 2 (fun x : InputSpace (fun _ : Fin 1 ↦ 1) ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2) := by
    have hsub : ContDiff ℝ 2 (fun x : InputSpace (fun _ : Fin 1 ↦ 1) ↦ x - c) :=
      ContDiff.sub contDiff_id contDiff_const
    exact ContDiff.mul contDiff_const (ContDiff.norm_sq (𝕜 := ℝ) hsub)
  refine ⟨hcd, hsc, fun x ↦ ?_⟩
  change gradient ((1 / 2 : ℝ) • fun y ↦ ‖y - c‖ ^ 2) x = x - c
  rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, TauCeti.gradient_norm_sq_sub,
    smul_smul]; norm_num

/-- **Counterexample to the unrepaired single-window inequality of Lemma 9**
(`Lemmas/Lemma9.tex:1-6`): on a $1$-agent, $1$-dimensional strongly convex quadratic problem over
$\mathcal{X}_0 = [0, 1]$ with $C = I$ and $B = 2$ satisfying Assumptions 1, 2, 3, and 5, for every
epoch schedule and every positive stepsize sequence $\gamma_\ell > 0$, there exists $x_0 \in
\mathcal{X}$ with $\beta(3) = 0 < \delta(3)$ at tick $k = 3$. -/
theorem lemma9_unrepaired_counterexample :
    ∃ (P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1)) (sched : AsyncSchedule 1),
      P.HasConvexObjectivesInf 1 ∧ P.HasPolyhedralConstraints ∧
      P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) ∧ IsPartiallyAsynchronous sched 2 ∧
      ∀ (epochOf : ℕ → ℕ) (γ : ℕ → ℝ), (∀ ℓ, 0 < γ ℓ) →
        ∃ x₀ ∈ P.xSet, betaMetric P epochOf γ sched x₀ 2 3 = 0 ∧
          0 < deltaMetric P epochOf γ sched x₀ 2 3 ∧
          (2 : ℝ) ^ 2 * (totalOutputDim (fun _ : Fin 1 ↦ 1) : ℝ) * ‖P.C‖ ^ 2 *
              betaMetric P epochOf γ sched x₀ 2 3 <
            deltaMetric P epochOf γ sched x₀ 2 3 := by
  let c : InputSpace (fun _ : Fin 1 ↦ 1) := (-2 : ℝ) • ceInputUnit
  let qObj : InputSpace (fun _ : Fin 1 ↦ 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x - c‖ ^ 2
  let xBox : Set (EuclideanSpace ℝ (Fin 1)) := {u | 0 ≤ u 0 ∧ u 0 ≤ 1}
  let P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { f := fun _ ↦ qObj, g := fun _ ↦ qObj, C := ContinuousLinearMap.id ℝ _,
      xBlock := fun _ ↦ xBox, t := fun ℓ ↦ (ℓ : ℝ) }
  let sched : AsyncSchedule 1 := synchronousSchedule 1
  obtain ⟨hq_cd, hq_sc, hq_grad⟩ := ceQuadratic_props c
  have hxBox_ne : xBox.Nonempty := ⟨0, by simp [xBox]⟩
  have hxBox_poly : TauCeti.IsConvexPolyhedron xBox := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 1 ↦ ℝ) 0
    let a1 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.mk
      { toFun := fun u ↦ u 0 - 1, linear := p0.toLinearMap,
        map_vadd' := fun _ _ ↦ by simp [p0]; ring } (p0.continuous.sub continuous_const)
    have hset : xBox = {u | (-p0.toContinuousAffineMap) u ≤ 0} ∩ {u | a1 u ≤ 0} := by
      ext u; change (0 ≤ u 0 ∧ u 0 ≤ 1) ↔ (-u 0 ≤ 0 ∧ u 0 - 1 ≤ 0)
      constructor <;> intro h <;> constructor <;> linarith
    rw [hset]
    exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
  have hxBox_comp : IsCompact xBox := by
    let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
    have himg : emb '' Set.Icc (0 : ℝ) 1 = xBox := by
      ext u; refine ⟨fun ⟨r, hr, hru⟩ ↦ hru ▸ hr, fun hu ↦ ⟨u 0, hu, ceAgent_ext rfl⟩⟩
    have hemb : Continuous emb := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦
      continuous_id)
    exact himg ▸ isCompact_Icc.image hemb
  have hPoly : P.HasPolyhedralConstraints := by
    rw [P.hasPolyhedralConstraints_def]
    refine ⟨Nat.zero_lt_one, fun _ ↦ Nat.zero_lt_one, fun _ ↦ Nat.zero_lt_one,
      fun _ ↦ ⟨hxBox_ne, hxBox_comp, hxBox_poly⟩, 0, ?_, ceInputUnit, ?_, fun h01 ↦ ?_⟩
    · rw [P.mem_xSet_iff]; intro i; fin_cases i; simp [P, xBox]
    · rw [P.mem_xSet_iff]; intro i; fin_cases i; simp [P, xBox, ceInputUnit, ceAgentUnit]
    · have := congr_arg (fun v : InputSpace (fun _ : Fin 1 ↦ 1) ↦ (v 0) 0) h01
      simp [ceInputUnit, ceAgentUnit] at this
  have hTime : P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) := by
    rw [P.hasBoundedTimeVariationInf_def]
    refine ⟨one_pos, one_pos, fun _ ↦ one_pos, fun ℓ ↦ ?_⟩
    have hred : P.reducedObj (ℓ + 1) = P.reducedObj ℓ :=
      funext fun x ↦ by rw [P.reducedObj_def, P.reducedObj_def]
    have hxStar : P.xStar (ℓ + 1) = P.xStar ℓ := by rw [P.xStar_def, P.xStar_def, hred]
    have htdiff : |P.t (ℓ + 1) - P.t ℓ| = 1 := by simp [P]
    refine ⟨by simp [hxStar], fun x _ y _ ↦ ?_, by simp [htdiff]⟩
    have hobj : P.obj (ℓ + 1) x y = P.obj ℓ x y := by rw [P.obj_def, P.obj_def]
    simp [hobj, htdiff]
  refine ⟨P, sched, (P.hasConvexObjectivesInf_def 1).mpr ⟨one_pos, fun _ ↦ ⟨hq_cd, hq_cd, hq_sc,
    hq_sc⟩⟩, hPoly, hTime, isPartiallyAsynchronous_synchronous_of_pos (by decide), ?_⟩
  intro epochOf γ hγ
  let α : ℝ := min (1 / 2 : ℝ) (γ (epochOf 0))
  have hα_pos : 0 < α := lt_min (by norm_num) (hγ (epochOf 0))
  have hα_half : α ≤ 1 / 2 := min_le_left _ _
  have hα_γ0 : α ≤ γ (epochOf 0) := min_le_right _ _
  let x₀ : InputSpace (fun _ : Fin 1 ↦ 1) := α • ceInputUnit
  have hx₀ : x₀ ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro i; fin_cases i
    change 0 ≤ α * 1 ∧ α * 1 ≤ 1; exact ⟨by linarith, by linarith⟩
  have hproj0 : ∀ z : EuclideanSpace ℝ (Fin 1), z 0 ≤ 0 → Optimization.metricProj xBox z = 0 :=
    fun z hz ↦ by
      symm; rw [Optimization.eq_metricProj_iff hxBox_ne hxBox_poly.isClosed hxBox_poly.convex]
      refine ⟨by simp [xBox], fun y hy ↦ ?_⟩
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos hy.1 hz
  have hgrad : ∀ (ℓ : ℕ) (x y : InputSpace (fun _ : Fin 1 ↦ 1)),
      (P.blockFeedbackGrad ℓ 0 x y) 0 = (x 0) 0 + (y 0) 0 + 4 := fun ℓ x y ↦ by
    rw [← P.feedbackGrad_apply ℓ 0 x y, P.feedbackGrad_def]
    have hgx : gradient (P.f ℓ) x = x - c := hq_grad x
    have hgy : gradient (P.g ℓ) y = y - c := hq_grad y
    have hadj : ContinuousLinearMap.adjoint P.C = ContinuousLinearMap.id ℝ _ :=
      ContinuousLinearMap.adjoint_id
    rw [hgx, hgy, hadj, ContinuousLinearMap.id_apply]; simp [c, ceInputUnit, ceAgentUnit]; ring
  have hsdef := synchronousSchedule_def 1
  have hstep0 : ∀ k : ℕ, ((onboardX P epochOf γ sched x₀ 0 k 0) 0 -
      γ (epochOf k) * ((onboardX P epochOf γ sched x₀ 0 k 0) 0 +
        (onboardY P epochOf γ sched x₀ 0 k 0) 0 + 4) ≤ 0) →
      trueX P epochOf γ sched x₀ (k + 1) = 0 := fun k hle ↦ ceInput_ext (by
    have hcomp : k ∈ sched.compSet 0 := by simp [sched, hsdef.1]
    rw [trueX_succ_apply, ite_eq_left hcomp, P.localUpdateMap_def]
    have hneg : (onboardX P epochOf γ sched x₀ 0 k 0 -
        γ (epochOf k) • P.blockFeedbackGrad (epochOf k) 0
          (onboardX P epochOf γ sched x₀ 0 k) (onboardY P epochOf γ sched x₀ 0 k)) 0 ≤ 0 := by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hgrad]; exact hle
    change (Optimization.metricProj xBox _) 0 = 0; rw [hproj0 _ hneg]; simp)
  have hx00 : (x₀ 0) 0 = α := by simp [x₀, ceInputUnit, ceAgentUnit]
  have hx1 : trueX P epochOf γ sched x₀ 1 = 0 := hstep0 0 (by
    have honX : (onboardX P epochOf γ sched x₀ 0 0 0) 0 = α := by
      simp [onboardX_def, sched, hsdef.2.2.1, hx00]
    have honY : (onboardY P epochOf γ sched x₀ 0 0 0) 0 = α := by
      simp [onboardY_def, sched, hsdef.2.2.2, P, hx00]
    rw [honX, honY]; nlinarith)
  have hx2 : trueX P epochOf γ sched x₀ 2 = 0 := hstep0 1 (by
    have honX : (onboardX P epochOf γ sched x₀ 0 1 0) 0 = 0 := by
      simp [onboardX_def, sched, hsdef.2.2.1, hx1]
    have honY : (onboardY P epochOf γ sched x₀ 0 1 0) 0 = α := by
      simp [onboardY_def, sched, hsdef.2.2.2, P, hx00]
    rw [honX, honY]; nlinarith [(hγ (epochOf 1)).le])
  have hx3 : trueX P epochOf γ sched x₀ 3 = 0 := hstep0 2 (by
    have honX : (onboardX P epochOf γ sched x₀ 0 2 0) 0 = 0 := by
      simp [onboardX_def, sched, hsdef.2.2.1, hx2]
    have honY : (onboardY P epochOf γ sched x₀ 0 2 0) 0 = 0 := by
      simp [onboardY_def, sched, hsdef.2.2.2, P, hx1]
    rw [honX, honY]; nlinarith [(hγ (epochOf 2)).le])
  have hIco : Finset.Ico (((3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ)) ((3 : ℕ) : ℤ) =
      {((1 : ℕ) : ℤ), ((2 : ℕ) : ℤ)} := by decide
  have hbeta0 : betaMetric P epochOf γ sched x₀ 2 3 = 0 := by
    have hs1 : stepX P epochOf γ sched x₀ 1 = 0 := by simp [stepX_def, hx1, hx2]
    have hs2 : stepX P epochOf γ sched x₀ 2 = 0 := by simp [stepX_def, hx2, hx3]
    rw [betaMetric_def, hIco, Finset.sum_pair (by decide), stepXInt_natCast, stepXInt_natCast,
      hs1, hs2]; simp
  have hdelta_pos : 0 < deltaMetric P epochOf γ sched x₀ 2 3 := by
    have hmeas1 : 1 ∈ sched.measSet 0 := by simp [sched, hsdef.2.1]
    have hq1_ne : stepY P epochOf γ sched x₀ 1 ≠ 0 := fun hq0 ↦ by
      have hcoord := congr_arg (fun v : OutputSpace (fun _ : Fin 1 ↦ 1) ↦ (v 0) 0) hq0
      have hmu1 : sched.mu 0 0 1 = 0 := by simp [sched, hsdef.2.2.2]
      rw [stepY_apply_of_mem P epochOf γ sched x₀ hmeas1, hmu1] at hcoord
      simp only [trueY_def, P, ContinuousLinearMap.id_apply, hx1, trueX_zero, PiLp.zero_apply,
        zero_sub, PiLp.neg_apply, neg_eq_zero, hx00] at hcoord
      linarith
    rw [deltaMetric_def, hIco, Finset.sum_pair (by decide), stepYInt_natCast]
    exact add_pos_of_pos_of_nonneg (pow_pos (norm_pos_iff.mpr hq1_ne) 2) (sq_nonneg _)
  exact ⟨x₀, hx₀, hbeta0, hdelta_pos, by simpa [hbeta0] using hdelta_pos⟩

/-- Uniform window bound $\beta(k) \le b_\ell = B \mathrm{diam}(\mathcal{X})^2$ for every tick
$k \ge 0$ (`Lemmas/Lemma13.tex:12`). -/
theorem betaMetric_le_bConst {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {sched : AsyncSchedule N} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet) (B k : ℕ) :
    betaMetric P epochOf γ sched x₀ B k ≤ P.bAt B := by
  have hcard : (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ)).card = B := by rw [Int.card_Ico]; omega
  rw [betaMetric_def, P.bAt_def, bConst_def]
  calc ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2
      ≤ ∑ _ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), Metric.diam P.xSet ^ 2 :=
        Finset.sum_le_sum fun τ _ ↦ pow_le_pow_left₀ (norm_nonneg _)
          (norm_stepXInt_le_diam hC hx₀ τ) 2
    _ = (B : ℝ) * Metric.diam P.xSet ^ 2 := by simp [Finset.sum_const, hcard, nsmul_eq_mul]

/-- **Lemma 13** (`\label{lem:betaBound2}`, `Lemmas/Lemma13.tex:1-14`): for any $b_\ell \ge
B \mathrm{diam}(\mathcal{X})^2$, both $\beta(\eta_{\ell - 1}) \le b_\ell$ and
$\beta(\eta_{\ell - 1} + B) \le b_\ell$ hold at every epoch $\ell \ge 0$. -/
theorem lemma13_beta_bound {P : FeedbackProblem N nBlock mBlock}
    (hC : P.HasPolyhedralConstraints) {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {sched : AsyncSchedule N} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {B : ℕ} {b : ℝ} (hb : (B : ℝ) * Metric.diam P.xSet ^ 2 ≤ b) (r : ℕ → ℕ) (ℓ : ℕ) :
    betaMetric P epochOf γ sched x₀ B (etaBefore r B ℓ) ≤ b ∧
      betaMetric P epochOf γ sched x₀ B (etaBefore r B ℓ + B) ≤ b := by
  have hAt : P.bAt B ≤ b := by rwa [P.bAt_def, bConst_def]
  exact ⟨(betaMetric_le_bConst hC hx₀ B (etaBefore r B ℓ)).trans hAt,
    (betaMetric_le_bConst hC hx₀ B (etaBefore r B ℓ + B)).trans hAt⟩

end DelayLemmas

end Papers.arxiv_2312_00646
