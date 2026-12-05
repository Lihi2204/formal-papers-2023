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

public import Papers.arxiv_2312_00646.AsyncBounds
public import Papers.arxiv_2312_00646.ErrorBound

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Projection Residual, Delay Perturbation, and Technical Update Bounds

Proofs of Lemma 7 (`\label{lem:update}`, both the printed step bound and the centralized-step
residual bound with delay) and Lemma 8 (`\label{lem:technical}`, with an uncoupled counterexample
and the repaired coupled inequality) for `arXiv:2312.00646v1`.

## Main declarations

- `Papers.arxiv_2312_00646.norm_centralUpdateMap_sub_sq_le_with_delay`,
  `Papers.arxiv_2312_00646.norm_trueX_sub_onboardX_sq_le`,
  `Papers.arxiv_2312_00646.norm_trueY_sub_onboardY_sq_le`,
  `Papers.arxiv_2312_00646.norm_centralUpdateMap_sub_sq_le`,
  `Papers.arxiv_2312_00646.lemma7_update`: Lemma 7 projection-residual and delay bounds.
- `Papers.arxiv_2312_00646.lemma8_unrepaired_counterexample`,
  `Papers.arxiv_2312_00646.lemma8_technical`,
  `Papers.arxiv_2312_00646.lemma8_technical_localUpdate`: Lemma 8 and counterexample.

## Source correspondence

- `Lemmas/Lemma7.tex`, `Lemmas/Lemma8.tex`,
  `arXiv:2312.00646v1`.

## Formalization notes

- In `Lemmas/Lemma8.tex:3-4`, $y$ is quantified without $y = C x$
  (`lemma8_unrepaired_counterexample`); `lemma8_technical` assumes $y = C x$ and
  $x^i \in \mathcal{X}$, $y^i \in \widehat{\mathcal{Y}}$, matching Lemma 10's application.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Lemma 7: Projection-Residual and Delay Perturbation Bounds -/

section Lemma7Bounds

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

private lemma norm_piLp_apply_le {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (x : PiLp 2 F) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := F) x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  exact le_of_pow_le_pow_left₀ (by decide) (norm_nonneg x) hsq

private lemma betaMetric_add_eq_sum (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) :
    betaMetric P epochOf γ sched x₀ B (k + B) =
      ∑ t ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ t‖ ^ 2 := by
  rw [betaMetric_def]; symm
  refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ)) ?_ ?_ ?_ fun _ _ ↦ by simp
  · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro τ hτ; rw [Finset.mem_Ico] at hτ
    exact ⟨τ.toNat, Finset.mem_Ico.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩

/-- Key projection-residual inequality of Lemma 7 (`Lemmas/Lemma7.tex:53-57`, `\eqref{eq:6}`
summed over $i \in [N]$) parameterized by any first-computation tick family `ki`. -/
theorem norm_centralUpdateMap_sub_sq_le_with_delay {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) {ℓ k B : ℕ} (hℓ : ℓ ≤ T) (hγ : 0 < γ ℓ) (ki : Fin N → ℕ)
    (hki : ∀ i : Fin N, ki i ∈ Finset.Ico k (k + B) ∧
      trueX P epochOf γ sched x₀ (ki i) i = trueX P epochOf γ sched x₀ k i ∧
      trueX P epochOf γ sched x₀ (ki i + 1) i = P.localUpdateMap ℓ (γ ℓ) i
        (onboardX P epochOf γ sched x₀ i (ki i)) (onboardY P epochOf γ sched x₀ i (ki i))) :
    (1 - γ ℓ) * ‖P.centralUpdateMap ℓ (γ ℓ) (trueX P epochOf γ sched x₀ k)
          (trueY P epochOf γ sched x₀ k) - trueX P epochOf γ sched x₀ k‖ ^ 2 ≤
      betaMetric P epochOf γ sched x₀ B (k + B) +
        γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * ∑ i : Fin N,
          ‖jointPair (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) -
            jointPair (onboardX P epochOf γ sched x₀ i (ki i))
              (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 := by
  set xk := trueX P epochOf γ sched x₀ k; set yk := trueY P epochOf γ sched x₀ k
  have hcoord : ∀ i : Fin N, (1 - γ ℓ) * ‖P.centralUpdateMap ℓ (γ ℓ) xk yk i - xk i‖ ^ 2 ≤
      ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 + γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 *
        ‖jointPair xk yk - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 := fun i ↦ by
    set xi := onboardX P epochOf γ sched x₀ i (ki i)
    set yi := onboardY P epochOf γ sched x₀ i (ki i)
    have hself : xi i = xk i := by rw [onboardX_self]; exact (hki i).2.1
    have hstep_eq : P.localUpdateMap ℓ (γ ℓ) i xi yi - xk i =
        stepX P epochOf γ sched x₀ (ki i) i := by
      rw [stepX_def, PiLp.sub_apply, (hki i).2.1, (hki i).2.2]
    have hlip_proj : ‖P.localUpdateMap ℓ (γ ℓ) i xk yk - P.localUpdateMap ℓ (γ ℓ) i xi yi‖ ≤
        γ ℓ * (P.Lt ℓ * ‖jointPair xk yk - jointPair xi yi‖) := by
      rw [P.localUpdateMap_def, P.localUpdateMap_def, hself]
      have h1 := (Optimization.lipschitzWith_one_metricProj (P.xBlock i)).dist_le_mul
        (xk i - γ ℓ • P.blockFeedbackGrad ℓ i xk yk)
        (xk i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show (xk i - γ ℓ • P.blockFeedbackGrad ℓ i xk yk) -
            (xk i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi) =
          -(γ ℓ • (P.blockFeedbackGrad ℓ i xk yk - P.blockFeedbackGrad ℓ i xi yi)) by
          rw [smul_sub]; abel, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le] at h1
      have h2 : ‖P.blockFeedbackGrad ℓ i xk yk - P.blockFeedbackGrad ℓ i xi yi‖ ≤
          ‖P.feedbackGrad ℓ xk yk - P.feedbackGrad ℓ xi yi‖ := by
        rw [← P.feedbackGrad_apply, ← P.feedbackGrad_apply]
        exact norm_piLp_apply_le (P.feedbackGrad ℓ xk yk - P.feedbackGrad ℓ xi yi) i
      exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (P.norm_feedbackGrad_sub_le hConv hC hℓ
        (trueX_mem_xSet hC hx₀ k) (onboardX_mem_xSet hC hx₀ i (ki i))
        (trueY_mem_yBox hC hx₀ k) (onboardY_mem_yBox hC hx₀ i (ki i)))) hγ.le)
    set a := ‖P.centralUpdateMap ℓ (γ ℓ) xk yk i - xk i‖
    set b := P.Lt ℓ * ‖jointPair xk yk - jointPair xi yi‖
    set s := ‖stepX P epochOf γ sched x₀ (ki i) i‖
    have ha_le : a ≤ γ ℓ * b + s := by
      dsimp only [a, s]; rw [P.centralUpdateMap_apply hC, ← hstep_eq,
        show P.localUpdateMap ℓ (γ ℓ) i xk yk - xk i =
          (P.localUpdateMap ℓ (γ ℓ) i xk yk - P.localUpdateMap ℓ (γ ℓ) i xi yi) +
            (P.localUpdateMap ℓ (γ ℓ) i xi yi - xk i) by abel]
      exact (norm_add_le _ _).trans (add_le_add hlip_proj le_rfl)
    have hsq_alg : (1 - γ ℓ) * a ^ 2 ≤ s ^ 2 + γ ℓ * (1 + γ ℓ) * b ^ 2 := by
      rcases le_total a (γ ℓ * b) with h | h
      · rcases le_total (1 - γ ℓ) 0 with hg | hg
        · have : (1 - γ ℓ) * a ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg (sq_nonneg a)
          have h1g : 0 ≤ 1 + γ ℓ := by linarith
          linarith [sq_nonneg s, mul_nonneg (mul_nonneg hγ.le h1g) (sq_nonneg b)]
        · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h 2) hg
          have hdiff : γ ℓ * (1 + γ ℓ) * b ^ 2 - (1 - γ ℓ) * (γ ℓ * b) ^ 2 =
              γ ℓ * (1 + γ ℓ ^ 2) * b ^ 2 := by ring
          have : 0 ≤ γ ℓ * (1 + γ ℓ ^ 2) * b ^ 2 := by positivity
          linarith [sq_nonneg s]
      · have hsq1 : (a - γ ℓ * b) ^ 2 ≤ s ^ 2 :=
          pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith) 2
        have hsq2 : (a - γ ℓ * b) ^ 2 - ((1 - γ ℓ) * a ^ 2 - γ ℓ * (1 + γ ℓ) * b ^ 2) =
            γ ℓ * (a - b) ^ 2 + 2 * γ ℓ ^ 2 * b ^ 2 := by ring
        nlinarith [sq_nonneg (a - b), sq_nonneg (γ ℓ * b)]
    exact hsq_alg.trans_eq (by dsimp only [b]; ring)
  have hstep_sum : ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 ≤
      betaMetric P epochOf γ sched x₀ B (k + B) := by
    rw [betaMetric_add_eq_sum]
    calc ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2
        ≤ ∑ i : Fin N, ∑ t ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ t i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            Finset.single_le_sum (f := fun t ↦ ‖stepX P epochOf γ sched x₀ t i‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (hki i).1
      _ = ∑ t ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ t‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (norm_stepX_sq_eq_sum P epochOf γ sched x₀ t).symm
  calc (1 - γ ℓ) * ‖P.centralUpdateMap ℓ (γ ℓ) xk yk - xk‖ ^ 2
      = ∑ i : Fin N, (1 - γ ℓ) * ‖P.centralUpdateMap ℓ (γ ℓ) xk yk i - xk i‖ ^ 2 := by
        rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock)]; rfl
    _ ≤ ∑ i : Fin N, (‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 +
          γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 *
            ‖jointPair xk yk - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
              (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ ≤ betaMetric P epochOf γ sched x₀ B (k + B) + γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * ∑ i : Fin N,
          ‖jointPair xk yk - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
            (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; exact add_le_add hstep_sum le_rfl

private lemma sum_Ico_sub_add_eq_beta (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) :
    (∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
        ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2) =
      betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B) := by
  have hdisj : Disjoint (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ))
      (Finset.Ico (k : ℤ) ((k : ℤ) + (B : ℤ))) := by
    rw [Finset.disjoint_left]; intro τ h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hunion : Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)) =
      Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) ∪ Finset.Ico (k : ℤ) ((k : ℤ) + (B : ℤ)) := by
    ext τ; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hunion, Finset.sum_union hdisj, betaMetric_def, betaMetric_def]
  congr 2; ext τ; simp only [Finset.mem_Ico]; omega

/-- Input delay bound for $x(k) - x^i(m)$ at any tick $m \in [k, k + B)$. -/
theorem norm_trueX_sub_onboardX_sq_le (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (i : Fin N) {k m : ℕ} (hm : m ∈ Finset.Ico k (k + B)) :
    ‖trueX P epochOf γ sched x₀ k - onboardX P epochOf γ sched x₀ i m‖ ^ 2 ≤
      (B : ℝ) *
        (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
  rw [Finset.mem_Ico] at hm; rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock)]
  calc ∑ j : Fin N, ‖(trueX P epochOf γ sched x₀ k - onboardX P epochOf γ sched x₀ i m) j‖ ^ 2
      ≤ ∑ j : Fin N, (B : ℝ) * ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
          ‖stepXInt P epochOf γ sched x₀ τ j‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have htau := ((isPartiallyAsynchronous_def _ _).mp hAsync).2.2.2.1 i j m
        rw [PiLp.sub_apply, onboardX_apply_of_le P epochOf γ sched x₀ htau.2]
        exact norm_trueX_sub_apply_sq_le_sum_stepXInt P epochOf γ sched x₀ (by omega) (by omega) j
    _ = (B : ℝ) * ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
          ∑ j : Fin N, ‖stepXInt P epochOf γ sched x₀ τ j‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ = (B : ℝ) *
          (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
        simp_rw [← PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock)]
        rw [sum_Ico_sub_add_eq_beta]

/-- Output delay bound for $y(k) - y^i(m)$ at any tick $m \in [k, k + B)$. -/
theorem norm_trueY_sub_onboardY_sq_le (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (i : Fin N) {k m : ℕ} (hm : m ∈ Finset.Ico k (k + B)) :
    ‖trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i m‖ ^ 2 ≤
      (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 *
        (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
  rw [Finset.mem_Ico] at hm; rw [PiLp.norm_sq_eq_of_L2 (β := AgentOutputSpace mBlock)]
  calc ∑ j : Fin N, ‖(trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i m) j‖ ^ 2
      ≤ ∑ _ : Fin N, (B : ℝ) * ‖P.C‖ ^ 2 *
          (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) :=
        Finset.sum_le_sum fun j _ ↦ by
          have hmu := ((isPartiallyAsynchronous_def _ _).mp hAsync).2.2.2.2 i j m
          have hdj : (trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i m) j =
              rowBlock P.C j (trueX P epochOf γ sched x₀ k -
                trueX P epochOf γ sched x₀ (sched.mu i j m)) := by
            simp [onboardY_apply_of_le P epochOf γ sched x₀ hmu.2, trueY_def, map_sub]
          have h1 : ‖(trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i m) j‖ ≤
              ‖P.C‖ * ‖trueX P epochOf γ sched x₀ k -
                trueX P epochOf γ sched x₀ (sched.mu i j m)‖ :=
            hdj ▸ (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_rowBlock_le P.C j) (norm_nonneg _))
          have h2 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (mul_pow _ _ 2)
          have h3 := norm_trueX_sub_sq_le_sum_stepXInt P epochOf γ sched x₀
            (by omega : k ≤ sched.mu i j m + B) (by omega : sched.mu i j m ≤ k + B)
          rw [sum_Ico_sub_add_eq_beta] at h3
          exact h2.trans ((mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq (by ring))
    _ = (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 *
          (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Closed-form centralized-step residual bound from Lemma 7 without $\delta$. -/
theorem norm_centralUpdateMap_sub_sq_le {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1) :
    ‖P.centralUpdateMap ℓ (γ ℓ) (trueX P epochOf γ sched x₀ k)
        (trueY P epochOf γ sched x₀ k) - trueX P epochOf γ sched x₀ k‖ ^ 2 ≤
      (1 / (1 - γ ℓ)) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * (N : ℝ) * (B : ℝ) * (1 + (N : ℝ) * ‖P.C‖ ^ 2) /
          (1 - γ ℓ)) *
          (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
  choose ki hki using fun i : Fin N ↦ exists_first_comp_tick P epochOf γ hAsync x₀ i k
  have hbase := norm_centralUpdateMap_sub_sq_le_with_delay hConv hC hx₀ hℓ hγ0 ki fun i ↦
    ⟨(hki i).1, (hki i).2.2.1 (ki i) (Finset.mem_Ico.mp (hki i).1).1 le_rfl,
      by rw [← hepoch (ki i) (hki i).1]; exact (hki i).2.2.2⟩
  have hjoint : ∑ i : Fin N,
      ‖jointPair (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) -
        jointPair (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 ≤
      (N : ℝ) * (B : ℝ) * (1 + (N : ℝ) * ‖P.C‖ ^ 2) *
        (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
    calc _ = ∑ i : Fin N, (‖trueX P epochOf γ sched x₀ k -
              onboardX P epochOf γ sched x₀ i (ki i)‖ ^ 2 +
            ‖trueY P epochOf γ sched x₀ k - onboardY P epochOf γ sched x₀ i (ki i)‖ ^ 2) := by
          simp_rw [norm_jointPair_sub_sq]
      _ ≤ ∑ _ : Fin N, ((B : ℝ) * (betaMetric P epochOf γ sched x₀ B k +
              betaMetric P epochOf γ sched x₀ B (k + B)) +
            (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 * (betaMetric P epochOf γ sched x₀ B k +
              betaMetric P epochOf γ sched x₀ B (k + B))) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add
            (norm_trueX_sub_onboardX_sq_le P epochOf γ hAsync x₀ i (hki i).1)
            (norm_trueY_sub_onboardY_sq_le P epochOf γ hAsync x₀ i (hki i).1)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hcombined := hbase.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hjoint
    (by positivity)))
  rw [← le_div_iff₀' (sub_pos.mpr hγ1)] at hcombined; exact hcombined.trans_eq (by ring)

/-- **Printed Lemma 7** (`\label{lem:update}`, `Lemmas/Lemma7.tex:1-15`). -/
theorem lemma7_update (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ) (γ : ℕ → ℝ)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    (x₀ : InputSpace nBlock) (ℓ k : ℕ) (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1) :
    let chi : ℝ := 2 * γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ)
    ‖trueX P epochOf γ sched x₀ (k + 1) - trueX P epochOf γ sched x₀ k‖ ^ 2 ≤
      ((1 + chi) / (1 - γ ℓ)) * betaMetric P epochOf γ sched x₀ B (k + B) +
        (chi / (1 - γ ℓ)) *
          (deltaMetric P epochOf γ sched x₀ B (k + B) +
            betaMetric P epochOf γ sched x₀ B k +
            deltaMetric P epochOf γ sched x₀ B k) := by
  intro chi
  have hB := ((isPartiallyAsynchronous_def _ _).mp hAsync).1
  have h1γ : 0 < 1 - γ ℓ := sub_pos.mpr hγ1
  have hstep_le : ‖trueX P epochOf γ sched x₀ (k + 1) - trueX P epochOf γ sched x₀ k‖ ^ 2 ≤
      betaMetric P epochOf γ sched x₀ B (k + B) := by
    rw [← stepX_def, betaMetric_add_eq_sum]
    exact Finset.single_le_sum (f := fun t ↦ ‖stepX P epochOf γ sched x₀ t‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hB⟩)
  have hchi_nn : 0 ≤ chi := by dsimp only [chi]; positivity
  exact (hstep_le.trans (le_mul_of_one_le_left (betaMetric_nonneg _ _ _ _ _ _ _)
    ((one_le_div h1γ).mpr (by linarith)))).trans (le_add_of_nonneg_right (mul_nonneg
    (div_nonneg hchi_nn h1γ.le) (add_nonneg (add_nonneg (deltaMetric_nonneg _ _ _ _ _ _ _)
      (betaMetric_nonneg _ _ _ _ _ _ _)) (deltaMetric_nonneg _ _ _ _ _ _ _))))

end Lemma7Bounds

/-! ### Lemma 8: Technical Bound and Uncoupled Counterexample -/

section Lemma8Bounds

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

private lemma intervalBox_props (B : ℝ) :
    let xBox : Set (EuclideanSpace ℝ (Fin 1)) := {u | -B ≤ u 0 ∧ u 0 ≤ B}
    IsCompact xBox ∧ TauCeti.IsConvexPolyhedron xBox := by
  intro xBox
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) := fun r ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ r)
  have hc : IsCompact xBox := by
    rw [show xBox = emb '' Icc (-B) B by
      ext u; exact ⟨fun hu ↦ ⟨u 0, hu, PiLp.ext fun j ↦ by fin_cases j; rfl⟩,
        fun ⟨_, hr, hru⟩ ↦ hru ▸ hr⟩]
    exact isCompact_Icc.image
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id))
  have hp : TauCeti.IsConvexPolyhedron xBox := by
    let p0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ ↦ ℝ) 0
    let a0 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.mk
      { toFun := fun u ↦ -u 0 - B, linear := (-p0).toLinearMap,
        map_vadd' := fun _ _ ↦ by simp [p0]; ring } ((-p0).continuous.sub continuous_const)
    let a1 : EuclideanSpace ℝ (Fin 1) →ᴬ[ℝ] ℝ := ContinuousAffineMap.mk
      { toFun := fun u ↦ u 0 - B, linear := p0.toLinearMap,
        map_vadd' := fun _ _ ↦ by simp [p0]; ring } (p0.continuous.sub continuous_const)
    rw [show xBox = {u | a0 u ≤ 0} ∩ {u | a1 u ≤ 0} by
      ext u; change (-B ≤ u 0 ∧ u 0 ≤ B) ↔ (-u 0 - B ≤ 0 ∧ u 0 - B ≤ 0); constructor <;>
        intro h <;> constructor <;> linarith]
    exact (TauCeti.isConvexPolyhedron_setOf_le _).inter (TauCeti.isConvexPolyhedron_setOf_le _)
  exact ⟨hc, hp⟩

private lemma constTimeVar_of_stationary {N : ℕ} {nBlock mBlock : Fin N → ℕ}
    {P : FeedbackProblem N nBlock mBlock} (hf : ∀ ℓ x, P.f ℓ x = P.f 0 x)
    (hg : ∀ ℓ y, P.g ℓ y = P.g 0 y) (ht : ∀ ℓ, P.t ℓ = ℓ) :
    P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) := by
  rw [P.hasBoundedTimeVariationInf_def]
  refine ⟨one_pos, one_pos, fun _ ↦ one_pos, fun ℓ ↦ ?_⟩
  have hred : P.reducedObj (ℓ + 1) = P.reducedObj ℓ :=
    funext fun x ↦ by rw [P.reducedObj_def, P.reducedObj_def, hf (ℓ + 1), hf ℓ, hg (ℓ + 1), hg ℓ]
  have hxStar : P.xStar (ℓ + 1) = P.xStar ℓ := by rw [P.xStar_def, P.xStar_def, hred]
  have htdiff : |P.t (ℓ + 1) - P.t ℓ| = 1 := by simp [ht]
  refine ⟨by simp [hxStar], fun x _ y _ ↦ ?_, by simp [htdiff]⟩
  rw [P.obj_def, P.obj_def, hf (ℓ + 1), hf ℓ, hg (ℓ + 1), hg ℓ]; simp [htdiff]

/-- **Counterexample to uncoupled Lemma 8** (`Lemmas/Lemma8.tex:3-4`, `arXiv:2312.00646v1`): on
$\mathcal{X}_0 = [-1000, 1000]$ with $C = I$, $x = x^0 = 0$, $\bar{x} = e_0$, and
$y = y^0 = 1000 e_0 \in \mathcal{Y}$ ($y \neq C x$) give $a = \bar{a} = 0$ and
$J(a, b) - J(\bar{x}, \bar{y}) = 999 > 17 / 2$. -/
theorem lemma8_unrepaired_counterexample :
    ∃ (P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1)),
      P.HasConvexObjectivesInf 1 ∧ P.HasPolyhedralConstraints ∧
      P.HasBoundedTimeVariationInf 1 1 (fun _ ↦ 1) ∧
      ∃ (x xbar : InputSpace (fun _ ↦ 1)) (y ybar : OutputSpace (fun _ ↦ 1))
        (xj : Fin 1 → InputSpace (fun _ ↦ 1)) (yj : Fin 1 → OutputSpace (fun _ ↦ 1)),
        x ∈ P.xSet ∧ xbar ∈ P.xSet ∧ ybar = P.C xbar ∧
        y ∈ P.ySet ∧ xj 0 ∈ P.xSet ∧ yj 0 ∈ P.yBox ∧ xj 0 = x ∧
        let γ : ℝ := 1
        let K : ℝ := P.KConst 0
        let M : ℝ := (3 / 2 : ℝ) * (K + 1 / γ) ^ 2 + 5 / 2
        let a : InputSpace (fun _ ↦ 1) :=
          WithLp.toLp 2 fun i ↦ P.localUpdateMap 0 γ i (xj i) (yj i)
        let b : OutputSpace (fun _ ↦ 1) := P.C a
        let abar : InputSpace (fun _ ↦ 1) := P.centralUpdateMap 0 γ x y
        ((1 : ℝ) * M * γ ^ 2 * P.Lt 0 ^ 2 + (3 / 2 : ℝ) * P.Lx 0 ^ 2) *
            ∑ j : Fin 1, ‖x - xj j‖ ^ 2 +
          ((1 : ℝ) * M * γ ^ 2 * P.Lt 0 ^ 2 + (3 / 2 : ℝ) * P.Ly 0 ^ 2 * ‖P.C‖ ^ 2) *
            ∑ j : Fin 1, ‖y - yj j‖ ^ 2 +
          (1 : ℝ) * M * ‖abar - x‖ ^ 2 +
          (1 : ℝ) * ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * ‖xbar - x‖ ^ 2 <
            P.obj 0 a b - P.obj 0 xbar ybar := by
  let S1 := InputSpace (fun _ : Fin 1 ↦ 1)
  let e : S1 := WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let c : S1 := (1000 : ℝ) • e
  let xBox : Set (EuclideanSpace ℝ (Fin 1)) := {u | -1000 ≤ u 0 ∧ u 0 ≤ 1000}
  let fFun : S1 → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let gFun : S1 → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2
  let P : FeedbackProblem 1 (fun _ ↦ 1) (fun _ ↦ 1) :=
    { f := fun _ ↦ fFun, g := fun _ ↦ gFun, C := ContinuousLinearMap.id ℝ S1,
      xBlock := fun _ ↦ xBox, t := fun ℓ ↦ (ℓ : ℝ) }
  have he_norm : ‖e‖ = 1 := by
    have hsq : ‖e‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      change ‖(1 : ℝ)‖ ^ 2 = 1; norm_num
    nlinarith [norm_nonneg e]
  have hsc_of : ∀ w : S1, StrongConvexOn univ 1 (fun z : S1 ↦ (1 / 2 : ℝ) * ‖z - w‖ ^ 2) :=
    fun w ↦ by
      rw [strongConvexOn_iff_convex, show (fun z : S1 ↦ (1 / 2 : ℝ) * ‖z - w‖ ^ 2 -
        (1 : ℝ) / 2 * ‖z‖ ^ 2) = fun z ↦ -⟪w, z⟫_ℝ + (1 / 2 : ℝ) * ‖w‖ ^ 2 from
        funext fun z ↦ by rw [norm_sub_sq_real, real_inner_comm]; ring]
      exact ((-(innerSL ℝ w).toLinearMap).convexOn convex_univ).add_const _
  have hcd_of : ∀ w : S1, ContDiff ℝ 2 (fun z : S1 ↦ (1 / 2 : ℝ) * ‖z - w‖ ^ 2) := fun _ ↦
    contDiff_const.mul (ContDiff.norm_sq ℝ (contDiff_id.sub contDiff_const))
  have hgrad_of : ∀ w z : S1, gradient (fun u : S1 ↦ (1 / 2 : ℝ) * ‖u - w‖ ^ 2) z = z - w :=
    fun w z ↦ by
      change gradient ((1 / 2 : ℝ) • fun u ↦ ‖u - w‖ ^ 2) z = z - w
      rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial,
        TauCeti.gradient_norm_sq_sub, smul_smul]; norm_num
  have hConvInf : P.HasConvexObjectivesInf 1 := (P.hasConvexObjectivesInf_def 1).mpr
    ⟨one_pos, fun _ ↦ ⟨by simpa only [sub_zero] using hcd_of 0, hcd_of c,
      by simpa only [sub_zero] using hsc_of 0, hsc_of c⟩⟩
  obtain ⟨hxBox_comp, hxBox_poly⟩ := intervalBox_props 1000
  have hsmul_mem : ∀ r : ℝ, -1000 ≤ r → r ≤ 1000 → r • e ∈ P.xSet := fun r hr1 hr2 ↦ by
    rw [P.mem_xSet_iff]; intro i; fin_cases i; change (r • e) 0 ∈ xBox
    change -1000 ≤ r * 1 ∧ r * 1 ≤ 1000; exact ⟨by linarith, by linarith⟩
  have hx0_mem : (0 : S1) ∈ P.xSet := by simpa using hsmul_mem 0 (by norm_num) (by norm_num)
  have he_mem : e ∈ P.xSet := by simpa using hsmul_mem 1 (by norm_num) (by norm_num)
  have hC : P.HasPolyhedralConstraints := by
    rw [P.hasPolyhedralConstraints_def]
    refine ⟨Nat.one_pos, fun _ ↦ Nat.one_pos, fun _ ↦ Nat.one_pos,
      fun _ ↦ ⟨⟨0, by simp [P, xBox]⟩, hxBox_comp, hxBox_poly⟩, 0, hx0_mem, e, he_mem,
      fun h0e ↦ by have := congrArg norm h0e; rw [norm_zero, he_norm] at this; norm_num at this⟩
  have hTime := constTimeVar_of_stationary (P := P) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  have : Nontrivial S1 := ⟨⟨0, e, fun h ↦ by simpa [he_norm] using congrArg norm h⟩⟩
  have hLx : P.Lx 0 = 1 := by
    have hfd : ∀ z, ‖fderiv ℝ (gradient (P.f 0)) z‖ = 1 := fun z ↦ by
      rw [show gradient (P.f 0) = (fun w ↦ w) from
          funext fun w ↦ by simpa [P, fFun] using hgrad_of 0 w,
        fderiv_fun_id, ContinuousLinearMap.norm_id]
    rw [P.Lx_def]; simp_rw [hfd]
    exact le_antisymm
      (csSup_le ((P.nonempty_xSet hC).image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
      (le_csSup (bddAbove_singleton.mono (by rintro _ ⟨_, _, rfl⟩; exact rfl))
        ⟨0, hx0_mem, rfl⟩)
  have hLy : P.Ly 0 = 1 := by
    have hfd : ∀ z, ‖fderiv ℝ (gradient (P.g 0)) z‖ = 1 := fun z ↦ by
      rw [show gradient (P.g 0) = (id - fun _ ↦ c) from funext fun w ↦ hgrad_of c w,
        ((hasFDerivAt_id z).sub (hasFDerivAt_const c z)).fderiv, sub_zero,
        ContinuousLinearMap.norm_id]
    rw [P.Ly_def]; simp_rw [hfd]
    exact le_antisymm
      (csSup_le ((P.nonempty_yBox hC).image _) (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
      (le_csSup (bddAbove_singleton.mono (by rintro _ ⟨_, _, rfl⟩; exact rfl))
        ⟨0, P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨0, hx0_mem, rfl⟩), rfl⟩)
  have hK : P.KConst 0 = 2 := by
    rw [P.KConst_def, hLx, hLy, ContinuousLinearMap.norm_id]; norm_num
  have hc_mem : c ∈ P.ySet := P.mem_ySet_iff.mpr
    ⟨c, hsmul_mem 1000 (by norm_num) (by norm_num), rfl⟩
  have hfg : P.feedbackGrad 0 0 c = 0 := by
    rw [P.feedbackGrad_def]; dsimp only [P]
    rw [show gradient fFun 0 = 0 by simpa [fFun] using hgrad_of 0 0,
      hgrad_of c c, sub_self, map_zero, add_zero]
  have habar : P.centralUpdateMap 0 1 0 c = 0 := by
    rw [P.centralUpdateMap_def, hfg, smul_zero, sub_zero, Optimization.metricProj_eq_self hx0_mem]
  have ha : (WithLp.toLp 2 fun i : Fin 1 ↦ P.localUpdateMap 0 1 i 0 c) = 0 := PiLp.ext fun i ↦ by
    fin_cases i; change P.localUpdateMap 0 1 0 0 c = 0
    rw [P.localUpdateMap_def, ← P.feedbackGrad_apply, hfg]
    simp only [Fin.isValue, PiLp.zero_apply, smul_zero, sub_self]
    exact Optimization.metricProj_eq_self (P.mem_xSet_iff.mp hx0_mem 0)
  refine ⟨P, hConvInf, hC, hTime, 0, e, c, e, (fun _ ↦ 0), (fun _ ↦ c),
    hx0_mem, he_mem, rfl, hc_mem, hx0_mem, P.ySet_subset_yBox hc_mem, rfl, ?_⟩
  dsimp only; rw [habar, ha]
  have hobj_a : P.obj 0 0 (P.C 0) = 500000 := by
    rw [P.obj_def]; dsimp only [P, fFun, gFun]
    rw [map_zero, norm_zero, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num),
      he_norm]; norm_num
  have hobj_bar : P.obj 0 e e = 1 / 2 + 999 ^ 2 / 2 := by
    rw [P.obj_def]; dsimp only [P, fFun, gFun]
    have hec : e - c = (-999 : ℝ) • e := by
      dsimp [c]; calc e - (1000 : ℝ) • e = (1 : ℝ) • e - (1000 : ℝ) • e := by rw [one_smul]
        _ = (-999 : ℝ) • e := by rw [← sub_smul]; norm_num
    rw [hec, norm_smul, Real.norm_eq_abs, he_norm]; norm_num
  simp only [sub_self, sub_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, one_smul, hK, one_pow, mul_one, hobj_a, hobj_bar]
  rw [he_norm]; norm_num

private lemma exists_mem_segment_sub_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ) (u v : E) :
    ∃ z ∈ segment ℝ u v, φ v - φ u = ⟪v - u, gradient φ z⟫_ℝ := by
  let h : ℝ → ℝ := fun t ↦ φ (u + t • (v - u))
  have hder : ∀ t : ℝ, HasDerivAt h ⟪v - u, gradient φ (u + t • (v - u))⟫_ℝ t := fun t ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ u + s • (v - u)) (v - u) t := by
      simpa using ((hasDerivAt_id t).smul_const (v - u)).const_add u
    have hf := hasGradientAt_iff_hasFDerivAt.mp
      ((hφ.differentiable one_ne_zero (u + t • (v - u))).hasGradientAt)
    have hcomp := hf.comp_hasDerivAt t hline
    rwa [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun t ↦ ⟪v - u, gradient φ (u + t • (v - u))⟫_ℝ) zero_lt_one
    (fun t _ ↦ (hder t).continuousAt.continuousWithinAt)
    (fun t _ ↦ hder t)
  refine ⟨u + c • (v - u), ⟨1 - c, c, sub_nonneg.mpr hc.2.le, hc.1.le, sub_add_cancel 1 c, ?_⟩, ?_⟩
  · rw [sub_smul, one_smul, smul_sub]; abel
  · dsimp only [h] at hslope
    simpa [zero_smul, add_zero, one_smul, sub_zero, div_one] using hslope.symm

/-- **Repaired Lemma 8** (`\label{lem:technical}`, `Lemmas/Lemma8.tex:5-10`): holds for all
$x, \bar{x}, x^j \in \mathcal{X}$ and $y^j \in \widehat{\mathcal{Y}}$ with coupled $y = C x$ and
$\bar{y} = C \bar{x}$. -/
theorem lemma8_technical {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {ℓ : ℕ} (hℓ : ℓ ≤ T) {γ : ℝ} (hγ : 0 < γ)
    {x xbar : InputSpace nBlock} (hx : x ∈ P.xSet) (hxbar : xbar ∈ P.xSet)
    {xj : Fin N → InputSpace nBlock} {yj : Fin N → OutputSpace mBlock}
    (hxj : ∀ j : Fin N, xj j ∈ P.xSet) (hyj : ∀ j : Fin N, yj j ∈ P.yBox) :
    let y : OutputSpace mBlock := P.C x
    let ybar : OutputSpace mBlock := P.C xbar
    let a : InputSpace nBlock := WithLp.toLp 2 fun i ↦
      Optimization.metricProj (P.xBlock i) (x i - γ • P.blockFeedbackGrad ℓ i (xj i) (yj i))
    let b : OutputSpace mBlock := P.C a
    let abar : InputSpace nBlock := P.centralUpdateMap ℓ γ x y
    let K : ℝ := P.KConst ℓ
    let M : ℝ := (3 / 2 : ℝ) * (K + 1 / γ) ^ 2 + 5 / 2
    P.obj ℓ a b - P.obj ℓ xbar ybar ≤
      ((N : ℝ) * M * γ ^ 2 * P.Lt ℓ ^ 2 + (3 / 2 : ℝ) * P.Lx ℓ ^ 2) *
          ∑ j : Fin N, ‖x - xj j‖ ^ 2 +
        ((N : ℝ) * M * γ ^ 2 * P.Lt ℓ ^ 2 + (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2) *
          ∑ j : Fin N, ‖y - yj j‖ ^ 2 +
        (N : ℝ) * M * ‖abar - x‖ ^ 2 +
        (N : ℝ) * ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * ‖xbar - x‖ ^ 2 := by
  intro y ybar a b abar K M
  have ha_mem : a ∈ P.xSet := P.mem_xSet_iff.mpr fun i ↦
    Optimization.metricProj_mem (P.nonempty_xBlock hC i) (P.isClosed_xBlock hC i)
      (P.convex_xBlock hC i) _
  have hvi : ∀ i : Fin N,
      0 ≤ ⟪a i - xbar i, -P.blockFeedbackGrad ℓ i (xj i) (yj i) + (1 / γ) • (x i - a i)⟫_ℝ :=
    fun i ↦ by
      have h0 := Optimization.inner_sub_metricProj_le_zero (P.nonempty_xBlock hC i)
        (P.isClosed_xBlock hC i) (P.convex_xBlock hC i)
        (x i - γ • P.blockFeedbackGrad ℓ i (xj i) (yj i)) (P.mem_xSet_iff.mp hxbar i)
      change ⟪x i - γ • P.blockFeedbackGrad ℓ i (xj i) (yj i) - a i, xbar i - a i⟫_ℝ ≤ 0 at h0
      rw [show x i - γ • P.blockFeedbackGrad ℓ i (xj i) (yj i) - a i =
          γ • (-P.blockFeedbackGrad ℓ i (xj i) (yj i) + (1 / γ) • (x i - a i)) by
          rw [smul_add, smul_neg, smul_smul, mul_one_div_cancel hγ.ne', one_smul]; abel,
        show xbar i - a i = -(a i - xbar i) by abel, inner_smul_left, inner_neg_right,
        starRingEnd_apply, star_trivial, real_inner_comm] at h0
      exact nonneg_of_mul_nonneg_right (by linarith) hγ
  rcases ((P.hasConvexObjectives_def T p).mp hConv).2 ℓ hℓ with ⟨hf, hg, _, _⟩
  obtain ⟨φ, hφ_seg, hφ_eq⟩ :=
    exists_mem_segment_sub_eq_inner_gradient (hf.of_le (by norm_num)) xbar a
  obtain ⟨ν, hν_seg, hν_eq⟩ :=
    exists_mem_segment_sub_eq_inner_gradient (hg.of_le (by norm_num)) ybar b
  have hφ_mem : φ ∈ P.xSet := (P.convex_xSet hC).segment_subset hxbar ha_mem hφ_seg
  have hν_mem : ν ∈ P.yBox := (P.convex_yBox hC).segment_subset
    (P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨xbar, hxbar, rfl⟩))
    (P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨a, ha_mem, rfl⟩)) hν_seg
  have hφ_dist : ‖φ - x‖ ≤ ‖a - x‖ + ‖xbar - x‖ := by
    rcases hφ_seg with ⟨s, t, hs, ht, hst, rfl⟩
    rw [show s • xbar + t • a - x = s • (xbar - x) + t • (a - x) by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hst, one_smul]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith [norm_nonneg (xbar - x), norm_nonneg (a - x)]
  have hν_dist : ‖ν - y‖ ≤ ‖b - y‖ + ‖ybar - y‖ := by
    rcases hν_seg with ⟨s, t, hs, ht, hst, rfl⟩
    rw [show s • ybar + t • b - y = s • (ybar - y) + t • (b - y) by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hst, one_smul]]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    nlinarith [norm_nonneg (ybar - y), norm_nonneg (b - y)]
  have hLx_nn := (P.Lx_pos hConv hC hℓ).le; have hLy_nn := (P.Ly_pos hConv hC hℓ).le
  set u := ‖a - abar‖; set v := ‖abar - x‖; set w := ‖xbar - x‖; set R := K + 1 / γ
  have hax_le : ‖a - x‖ ≤ u + v := by simpa [u, v] using norm_add_le (a - abar) (abar - x)
  have haxbar_le : ‖a - xbar‖ ≤ u + v + w := by
    calc ‖a - xbar‖ = ‖(a - abar) + (abar - x) + (x - xbar)‖ := by congr 1; abel
      _ ≤ u + v + w :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq
          (by rw [norm_sub_rev x xbar])
  have hterm : ∀ i : Fin N, ⟪a i - xbar i, (gradient (P.f ℓ) φ) i +
        ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν)⟫_ℝ ≤
      M * (u ^ 2 + v ^ 2) + ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * w ^ 2 +
        (3 / 2 : ℝ) * P.Lx ℓ ^ 2 * ‖x - xj i‖ ^ 2 +
        (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2 * ‖y - yj i‖ ^ 2 := fun i ↦ by
    have h1 : ⟪a i - xbar i, (gradient (P.f ℓ) φ) i +
          ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν)⟫_ℝ ≤
        ⟪a i - xbar i, (gradient (P.f ℓ) φ) i +
          ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν) +
          (-P.blockFeedbackGrad ℓ i (xj i) (yj i) + (1 / γ) • (x i - a i))⟫_ℝ := by
      exact (le_add_of_nonneg_right (hvi i)).trans_eq (inner_add_right _ _ _).symm
    have hgrad_split : (gradient (P.f ℓ) φ) i +
          ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν) +
          (-P.blockFeedbackGrad ℓ i (xj i) (yj i) + (1 / γ) • (x i - a i)) =
        ((gradient (P.f ℓ) φ) i - (gradient (P.f ℓ) (xj i)) i) +
          ContinuousLinearMap.adjoint (colBlock P.C i)
            (gradient (P.g ℓ) ν - gradient (P.g ℓ) (yj i)) + (1 / γ) • (x i - a i) := by
      rw [P.blockFeedbackGrad_def, map_sub]; abel
    have hf_diff : ‖(gradient (P.f ℓ) φ) i - (gradient (P.f ℓ) (xj i)) i‖ ≤
        P.Lx ℓ * (‖a - x‖ + w + ‖x - xj i‖) := by
      have := (norm_piLp_apply_le (gradient (P.f ℓ) φ - gradient (P.f ℓ) (xj i)) i).trans
        (P.norm_gradient_f_sub_le hConv hC hℓ hφ_mem (hxj i))
      exact this.trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le_norm_sub_add_norm_sub φ x (xj i)).trans (add_le_add hφ_dist le_rfl)) hLx_nn)
    have hg_diff : ‖ContinuousLinearMap.adjoint (colBlock P.C i)
          (gradient (P.g ℓ) ν - gradient (P.g ℓ) (yj i))‖ ≤
        P.Ly ℓ * ‖P.C‖ * (‖P.C‖ * ‖a - x‖ + ‖P.C‖ * w + ‖y - yj i‖) := by
      have h_adj : ‖ContinuousLinearMap.adjoint (colBlock P.C i)
            (gradient (P.g ℓ) ν - gradient (P.g ℓ) (yj i))‖ ≤
          ‖P.C‖ * ‖gradient (P.g ℓ) ν - gradient (P.g ℓ) (yj i)‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          (by rw [ContinuousLinearMap.adjoint.norm_map]; exact norm_colBlock_le P.C i)
          (norm_nonneg _))
      have htri : ‖ν - yj i‖ ≤ ‖P.C‖ * ‖a - x‖ + ‖P.C‖ * w + ‖y - yj i‖ := by
        have hb_y : ‖b - y‖ ≤ ‖P.C‖ * ‖a - x‖ := by
          simpa [b, y, map_sub] using P.C.le_opNorm (a - x)
        have hybar_y : ‖ybar - y‖ ≤ ‖P.C‖ * w := by
          simpa [ybar, y, w, map_sub] using P.C.le_opNorm (xbar - x)
        exact (norm_sub_le_norm_sub_add_norm_sub ν y (yj i)).trans
          (add_le_add (hν_dist.trans (add_le_add hb_y hybar_y)) le_rfl)
      exact h_adj.trans ((mul_le_mul_of_nonneg_left ((P.norm_gradient_g_sub_le hConv hC hℓ hν_mem
        (hyj i)).trans (mul_le_mul_of_nonneg_left htri hLy_nn)) (norm_nonneg P.C)).trans_eq
        (by ring))
    have hxa : ‖(1 / γ) • (x i - a i)‖ ≤ (1 / γ) * ‖a - x‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
      exact mul_le_mul_of_nonneg_left (norm_piLp_apply_le (a - x) i) (by positivity)
    have hnorm_rhs : ‖((gradient (P.f ℓ) φ) i - (gradient (P.f ℓ) (xj i)) i) +
          ContinuousLinearMap.adjoint (colBlock P.C i)
            (gradient (P.g ℓ) ν - gradient (P.g ℓ) (yj i)) + (1 / γ) • (x i - a i)‖ ≤
        R * u + R * v + K * w + P.Lx ℓ * ‖x - xj i‖ + P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖ := by
      have hR_nn : 0 ≤ R := by dsimp only [R, K]; rw [P.KConst_def]; positivity
      have hK_eq := P.KConst_def ℓ
      calc _ ≤ P.Lx ℓ * (‖a - x‖ + w + ‖x - xj i‖) +
              P.Ly ℓ * ‖P.C‖ * (‖P.C‖ * ‖a - x‖ + ‖P.C‖ * w + ‖y - yj i‖) +
              (1 / γ) * ‖a - x‖ :=
            (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
              (add_le_add hf_diff hg_diff)) hxa)
        _ = R * ‖a - x‖ + K * w + P.Lx ℓ * ‖x - xj i‖ + P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖ := by
            dsimp only [R, K]; rw [hK_eq]; ring
        _ ≤ R * (u + v) + K * w + P.Lx ℓ * ‖x - xj i‖ + P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖ := by gcongr
        _ = R * u + R * v + K * w + P.Lx ℓ * ‖x - xj i‖ + P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖ := by ring
    have hcs : ⟪a i - xbar i, (gradient (P.f ℓ) φ) i +
          ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν)⟫_ℝ ≤
        (u + v + w) * (R * u + R * v + K * w + P.Lx ℓ * ‖x - xj i‖ +
          P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖) :=
      h1.trans (hgrad_split ▸ (real_inner_le_norm _ _).trans (mul_le_mul
        ((norm_piLp_apply_le (a - xbar) i).trans haxbar_le) hnorm_rhs (norm_nonneg _)
        (by positivity)))
    set dx := P.Lx ℓ * ‖x - xj i‖; set dy := P.Ly ℓ * ‖P.C‖ * ‖y - yj i‖
    have hsos : 0 ≤ (u - R * u) ^ 2 + (u - R * v) ^ 2 + (u - K * w) ^ 2 + (u - dx) ^ 2 +
        (u - dy) ^ 2 + (v - R * u) ^ 2 + (v - R * v) ^ 2 + (v - K * w) ^ 2 + (v - dx) ^ 2 +
        (v - dy) ^ 2 + (w - R * u) ^ 2 + (w - R * v) ^ 2 + (w - K * w) ^ 2 + (w - dx) ^ 2 +
        (w - dy) ^ 2 := by positivity
    have hid : M * (u ^ 2 + v ^ 2) + ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * w ^ 2 +
          (3 / 2 : ℝ) * P.Lx ℓ ^ 2 * ‖x - xj i‖ ^ 2 +
          (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2 * ‖y - yj i‖ ^ 2 -
        (u + v + w) * (R * u + R * v + K * w + dx + dy) =
        ((u - R * u) ^ 2 + (u - R * v) ^ 2 + (u - K * w) ^ 2 + (u - dx) ^ 2 + (u - dy) ^ 2 +
          (v - R * u) ^ 2 + (v - R * v) ^ 2 + (v - K * w) ^ 2 + (v - dx) ^ 2 + (v - dy) ^ 2 +
          (w - R * u) ^ 2 + (w - R * v) ^ 2 + (w - K * w) ^ 2 + (w - dx) ^ 2 +
          (w - dy) ^ 2) / 2 := by dsimp only [M, R, dx, dy]; ring
    linarith
  have hobj_eq : P.obj ℓ a b - P.obj ℓ xbar ybar = ∑ i : Fin N, ⟪a i - xbar i,
      (gradient (P.f ℓ) φ) i +
        ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν)⟫_ℝ := by
    rw [P.obj_def, P.obj_def, show P.f ℓ a + P.g ℓ b - (P.f ℓ xbar + P.g ℓ ybar) =
        (P.f ℓ a - P.f ℓ xbar) + (P.g ℓ b - P.g ℓ ybar) by ring, hφ_eq, hν_eq,
      show b - ybar = P.C (a - xbar) by simp [b, ybar, map_sub],
      ← sum_colBlock_eq P.C (a - xbar), sum_inner, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_add_right, ContinuousLinearMap.adjoint_inner_right]; rfl
  have hu_sq : u ^ 2 ≤ γ ^ 2 * P.Lt ℓ ^ 2 * ∑ j : Fin N, (‖x - xj j‖ ^ 2 + ‖y - yj j‖ ^ 2) := by
    dsimp only [u]; rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock), Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj1 : ‖a j - abar j‖ ≤ γ * P.Lt ℓ * ‖jointPair x y - jointPair (xj j) (yj j)‖ := by
      dsimp only [a, abar]
      rw [WithLp.ofLp_toLp, P.centralUpdateMap_apply hC, P.localUpdateMap_def]
      have h1 := (Optimization.lipschitzWith_one_metricProj (P.xBlock j)).dist_le_mul
        (x j - γ • P.blockFeedbackGrad ℓ j (xj j) (yj j)) (x j - γ • P.blockFeedbackGrad ℓ j x y)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
        show (x j - γ • P.blockFeedbackGrad ℓ j (xj j) (yj j)) -
            (x j - γ • P.blockFeedbackGrad ℓ j x y) =
          γ • (P.feedbackGrad ℓ x y j - P.feedbackGrad ℓ (xj j) (yj j) j) by
          rw [P.feedbackGrad_apply, P.feedbackGrad_apply, smul_sub]; abel,
        norm_smul, Real.norm_of_nonneg hγ.le] at h1
      have h2 := (norm_piLp_apply_le (P.feedbackGrad ℓ x y -
          P.feedbackGrad ℓ (xj j) (yj j)) j).trans
        (P.norm_feedbackGrad_sub_le hConv hC hℓ hx (hxj j)
          (P.ySet_subset_yBox (P.mem_ySet_iff.mpr ⟨x, hx, rfl⟩)) (hyj j))
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hγ.le).trans_eq (by ring))
    have hj2 := pow_le_pow_left₀ (norm_nonneg _) hj1 2
    rwa [mul_pow, mul_pow, norm_jointPair_sub_sq] at hj2
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hsum : P.obj ℓ a b - P.obj ℓ xbar ybar ≤
      (N : ℝ) * M * (u ^ 2 + v ^ 2) + (N : ℝ) * ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * w ^ 2 +
        (3 / 2 : ℝ) * P.Lx ℓ ^ 2 * ∑ i : Fin N, ‖x - xj i‖ ^ 2 +
        (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2 * ∑ i : Fin N, ‖y - yj i‖ ^ 2 := by
    rw [hobj_eq]
    calc ∑ i : Fin N, ⟪a i - xbar i, (gradient (P.f ℓ) φ) i +
            ContinuousLinearMap.adjoint (colBlock P.C i) (gradient (P.g ℓ) ν)⟫_ℝ
        ≤ ∑ i : Fin N, (M * (u ^ 2 + v ^ 2) + ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * w ^ 2 +
            (3 / 2 : ℝ) * P.Lx ℓ ^ 2 * ‖x - xj i‖ ^ 2 +
            (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2 * ‖y - yj i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hNM : (N : ℝ) * M * u ^ 2 ≤ (N : ℝ) * M * γ ^ 2 * P.Lt ℓ ^ 2 *
      (∑ j : Fin N, ‖x - xj j‖ ^ 2 + ∑ j : Fin N, ‖y - yj j‖ ^ 2) := by
    rw [← Finset.sum_add_distrib]
    exact (mul_le_mul_of_nonneg_left hu_sq (by positivity)).trans_eq (by ring)
  linarith

/-- Specialization of `lemma8_technical` to `P.localUpdateMap` under `∀ i, xj i i = x i`. -/
theorem lemma8_technical_localUpdate {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {ℓ : ℕ} (hℓ : ℓ ≤ T) {γ : ℝ} (hγ : 0 < γ)
    {x xbar : InputSpace nBlock} (hx : x ∈ P.xSet) (hxbar : xbar ∈ P.xSet)
    {xj : Fin N → InputSpace nBlock} {yj : Fin N → OutputSpace mBlock}
    (hxj : ∀ j : Fin N, xj j ∈ P.xSet) (hyj : ∀ j : Fin N, yj j ∈ P.yBox)
    (hxj_self : ∀ i : Fin N, xj i i = x i) :
    let y : OutputSpace mBlock := P.C x
    let ybar : OutputSpace mBlock := P.C xbar
    let a : InputSpace nBlock := WithLp.toLp 2 fun i ↦ P.localUpdateMap ℓ γ i (xj i) (yj i)
    let b : OutputSpace mBlock := P.C a
    let abar : InputSpace nBlock := P.centralUpdateMap ℓ γ x y
    let K : ℝ := P.KConst ℓ
    let M : ℝ := (3 / 2 : ℝ) * (K + 1 / γ) ^ 2 + 5 / 2
    P.obj ℓ a b - P.obj ℓ xbar ybar ≤
      ((N : ℝ) * M * γ ^ 2 * P.Lt ℓ ^ 2 + (3 / 2 : ℝ) * P.Lx ℓ ^ 2) *
          ∑ j : Fin N, ‖x - xj j‖ ^ 2 +
        ((N : ℝ) * M * γ ^ 2 * P.Lt ℓ ^ 2 + (3 / 2 : ℝ) * P.Ly ℓ ^ 2 * ‖P.C‖ ^ 2) *
          ∑ j : Fin N, ‖y - yj j‖ ^ 2 +
        (N : ℝ) * M * ‖abar - x‖ ^ 2 +
        (N : ℝ) * ((3 / 2 : ℝ) * K ^ 2 + 5 / 2) * ‖xbar - x‖ ^ 2 := by
  have ha_eq : (WithLp.toLp 2 fun i ↦ P.localUpdateMap ℓ γ i (xj i) (yj i)) =
      WithLp.toLp 2 fun i ↦
        Optimization.metricProj (P.xBlock i) (x i - γ • P.blockFeedbackGrad ℓ i (xj i) (yj i)) :=
    PiLp.ext fun i ↦ by simp only [P.localUpdateMap_def, hxj_self i]
  simpa [ha_eq] using lemma8_technical hConv hC hℓ hγ hx hxbar hxj hyj

end Lemma8Bounds

end Papers.arxiv_2312_00646
