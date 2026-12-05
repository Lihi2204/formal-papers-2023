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

public import Papers.arxiv_2312_00646.CostConstants

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Auxiliary Delay, Projection, and Convexity Bounds for Lemmas 10 and 11

Internal algebraic, delay-perturbation, and strongly-convex anchor-residual bounds supporting the
sharp and printed forms of Lemma 10 and Lemma 11
for `arXiv:2312.00646v1`.
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

/-! ### Delay and Projection Helpers -/

section Helpers

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

private lemma sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, f i ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_add, Nat.cast_one]
    have hdiff : 0 ≤ ∑ i ∈ s, (f a - f i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : ∑ i ∈ s, (f a - f i) ^ 2 =
        (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
      calc ∑ i ∈ s, (f a - f i) ^ 2
          = ∑ i ∈ s, (f a ^ 2 - 2 * f a * f i + f i ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _ ∈ s, f a ^ 2) - (∑ i ∈ s, 2 * f a * f i) + ∑ i ∈ s, f i ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (s.card : ℝ) * f a ^ 2 - 2 * f a * (∑ i ∈ s, f i) + ∑ i ∈ s, f i ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc, ← Finset.mul_sum]
    linarith

private lemma norm_le_sum_norm_piLp {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (v : PiLp 2 F) : ‖v‖ ≤ ∑ i : ι, ‖v i‖ := by
  have hsq : ‖v‖ ^ 2 ≤ (∑ i : ι, ‖v i‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := F) v]
    exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun i _ ↦ norm_nonneg (v i)
  have hnn : 0 ≤ ∑ i : ι, ‖v i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg (v i)
  nlinarith [norm_nonneg v]

private lemma norm_sub_coord_le_sum_Ico {P : FeedbackProblem N nBlock mBlock}
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    {a b : ℕ} {L R : ℤ} (hL : L ≤ (a : ℤ)) (hLb : L ≤ (b : ℤ))
    (haR : (a : ℤ) ≤ R) (hbR : (b : ℤ) ≤ R) (j : Fin N) :
    ‖trueX P epochOf γ sched x₀ a j - trueX P epochOf γ sched x₀ b j‖ ≤
      ∑ ζ ∈ Finset.Ico L R, ‖stepXInt P epochOf γ sched x₀ ζ j‖ := by
  rcases le_total b a with hba | hab
  · rw [trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hba j]
    have hsub : Finset.Ico (b : ℤ) (a : ℤ) ⊆ Finset.Ico L R := fun ζ hζ ↦ by
      rw [Finset.mem_Ico] at hζ ⊢; exact ⟨hLb.trans hζ.1, hζ.2.trans_le haR⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)
  · rw [norm_sub_rev, trueX_sub_apply_eq_sum_stepXInt P epochOf γ sched x₀ hab j]
    have hsub : Finset.Ico (a : ℤ) (b : ℤ) ⊆ Finset.Ico L R := fun ζ hζ ↦ by
      rw [Finset.mem_Ico] at hζ ⊢; exact ⟨hL.trans hζ.1, hζ.2.trans_le hbR⟩
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _)

private lemma sum_Ico_nat_stepX_sq_eq_beta (P : FeedbackProblem N nBlock mBlock)
    (epochOf : ℕ → ℕ) (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock)
    (B k : ℕ) :
    ∑ τ ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ τ‖ ^ 2 =
      betaMetric P epochOf γ sched x₀ B (k + B) := by
  rw [betaMetric_def]; symm
  refine Finset.sum_bij (fun (τ : ℤ) _ ↦ τ.toNat) ?_ ?_ ?_ fun τ hτ ↦ by
    rw [Finset.mem_Ico] at hτ
    rw [← stepXInt_natCast, Int.toNat_of_nonneg (by omega)]
  · intro τ hτ; rw [Finset.mem_Ico] at hτ ⊢; omega
  · intro τ₁ h₁ τ₂ h₂ heq; rw [Finset.mem_Ico] at h₁ h₂; omega
  · intro t ht; rw [Finset.mem_Ico] at ht
    exact ⟨(t : ℤ), Finset.mem_Ico.mpr (by omega), Int.toNat_natCast t⟩

theorem local_proj_residual_ki_bound
    {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} {epochOf : ℕ → ℕ} {γ : ℕ → ℝ}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1)
    {ki : Fin N → ℕ}
    (hki_mem : ∀ i : Fin N, ki i ∈ Finset.Ico k (k + B))
    (hki_const : ∀ i : Fin N, trueX P epochOf γ sched x₀ (ki i) i =
      trueX P epochOf γ sched x₀ k i)
    (hki_upd : ∀ i : Fin N, trueX P epochOf γ sched x₀ (ki i + 1) i =
      P.localUpdateMap ℓ (γ ℓ) i (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))) :
    let x := trueX P epochOf γ sched x₀ k
    let y := trueY P epochOf γ sched x₀ k
    let Z_sq : ℝ := ∑ i : Fin N,
      ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2
    (1 - γ ℓ) * ‖P.centralUpdateMap ℓ (γ ℓ) x y - x‖ ^ 2 ≤
      betaMetric P epochOf γ sched x₀ B (k + B) + γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * Z_sq := by
  intro x y Z_sq
  have hx_mem : x ∈ P.xSet := trueX_mem_xSet hC hx₀ k
  let abar := P.centralUpdateMap ℓ (γ ℓ) x y
  have hcoord : ∀ i : Fin N, (1 - γ ℓ) * ‖abar i - x i‖ ^ 2 ≤
      ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 +
        γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 *
          ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
            (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 := fun i ↦ by
    let xi := onboardX P epochOf γ sched x₀ i (ki i)
    let yi := onboardY P epochOf γ sched x₀ i (ki i)
    have hs_eq : trueX P epochOf γ sched x₀ (ki i + 1) i - x i =
        stepX P epochOf γ sched x₀ (ki i) i := by
      rw [stepX_def, PiLp.sub_apply, hki_const i]
    have ha_bar : ‖abar i - trueX P epochOf γ sched x₀ (ki i + 1) i‖ ≤
        γ ℓ * P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖ := by
      rw [P.centralUpdateMap_apply hC, hki_upd i, P.localUpdateMap_def, P.localUpdateMap_def]
      have hlip := (Optimization.lipschitzWith_one_metricProj (P.xBlock i)).dist_le_mul
        (x i - γ ℓ • P.blockFeedbackGrad ℓ i x y)
        (xi i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi)
      rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at hlip
      have hsub : (x i - γ ℓ • P.blockFeedbackGrad ℓ i x y) -
          (xi i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi) =
          -(γ ℓ • (P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi) i) := by
        have hxi_self : xi i = x i := by dsimp [xi]; rw [onboardX_self, hki_const i]
        rw [hxi_self, ← P.feedbackGrad_apply ℓ i x y, ← P.feedbackGrad_apply ℓ i xi yi,
          PiLp.sub_apply, smul_sub]
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le] at hlip
      have hgrad_i := norm_coord_le_norm_piLp (P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi) i
      have hfg : ‖P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi‖ ≤
          P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖ :=
        P.norm_feedbackGrad_sub_le hConv hC hℓ hx_mem
          (onboardX_mem_xSet hC hx₀ i (ki i)) (trueY_mem_yBox hC hx₀ k)
          (onboardY_mem_yBox hC hx₀ i (ki i))
      exact hlip.trans ((mul_le_mul_of_nonneg_left (hgrad_i.trans hfg) hγ0.le).trans_eq (by ring))
    have htri : ‖abar i - x i‖ ≤
        ‖stepX P epochOf γ sched x₀ (ki i) i‖ +
          γ ℓ * (P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖) := by
      have h1 := norm_add_le (abar i - trueX P epochOf γ sched x₀ (ki i + 1) i)
        (trueX P epochOf γ sched x₀ (ki i + 1) i - x i)
      rw [sub_add_sub_cancel, hs_eq] at h1; linarith
    set s := ‖stepX P epochOf γ sched x₀ (ki i) i‖
    set b := P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖
    have hsq : ‖abar i - x i‖ ^ 2 ≤ (s + γ ℓ * b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hid : s ^ 2 + γ ℓ * (1 + γ ℓ) * b ^ 2 - (1 - γ ℓ) * (s + γ ℓ * b) ^ 2 =
        γ ℓ * (s - (1 - γ ℓ) * b) ^ 2 + 2 * γ ℓ ^ 2 * b ^ 2 := by ring
    have hpos_id : 0 ≤ γ ℓ * (s - (1 - γ ℓ) * b) ^ 2 + 2 * γ ℓ ^ 2 * b ^ 2 := by
      have := hγ0.le; positivity
    have hbound : (1 - γ ℓ) * ‖abar i - x i‖ ^ 2 ≤ s ^ 2 + γ ℓ * (1 + γ ℓ) * b ^ 2 := by
      nlinarith [sub_pos.mpr hγ1]
    refine hbound.trans_eq ?_; dsimp only [b]; ring
  have hsum_beta :
      ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 ≤
        betaMetric P epochOf γ sched x₀ B (k + B) := by
    calc ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2
        ≤ ∑ i : Fin N, ∑ τ ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.single_le_sum (f := fun τ ↦
            ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (hki_mem i)
      _ = ∑ τ ∈ Finset.Ico k (k + B), ∑ i : Fin N, ‖stepX P epochOf γ sched x₀ τ i‖ ^ 2 :=
          Finset.sum_comm
      _ = ∑ τ ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ τ‖ ^ 2 :=
          Finset.sum_congr rfl fun τ _ ↦ (norm_stepX_sq_eq_sum _ _ _ _ _ τ).symm
      _ = betaMetric P epochOf γ sched x₀ B (k + B) :=
          sum_Ico_nat_stepX_sq_eq_beta P epochOf γ sched x₀ B k
  have hnorm_sum : (1 - γ ℓ) * ‖abar - x‖ ^ 2 = ∑ i : Fin N, (1 - γ ℓ) * ‖abar i - x i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) (abar - x), Finset.mul_sum]; rfl
  calc (1 - γ ℓ) * ‖abar - x‖ ^ 2
      = ∑ i : Fin N, (1 - γ ℓ) * ‖abar i - x i‖ ^ 2 := hnorm_sum
    _ ≤ ∑ i : Fin N, (‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2 +
          γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 *
            ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
              (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = (∑ i : Fin N, ‖stepX P epochOf γ sched x₀ (ki i) i‖ ^ 2) +
          γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * Z_sq := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ betaMetric P epochOf γ sched x₀ B (k + B) + γ ℓ * (1 + γ ℓ) * P.Lt ℓ ^ 2 * Z_sq :=
        add_le_add hsum_beta le_rfl

theorem delay_Z_sq_le
    {P : FeedbackProblem N nBlock mBlock} (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock}
    {k : ℕ} {ki : Fin N → ℕ} (hki_mem : ∀ i : Fin N, ki i ∈ Finset.Ico k (k + B)) :
    let x := trueX P epochOf γ sched x₀ k
    let y := trueY P epochOf γ sched x₀ k
    let Z_sq : ℝ := ∑ i : Fin N,
      ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2
    Z_sq ≤ (N : ℝ) * (B : ℝ) * (1 + A6Const B (totalOutputDim mBlock) ‖P.C‖) *
      (betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)) := by
  intro x y Z_sq
  have hPA := (isPartiallyAsynchronous_def sched B).mp hAsync
  let W_sq : ℝ :=
    betaMetric P epochOf γ sched x₀ B k + betaMetric P epochOf γ sched x₀ B (k + B)
  have hX_le : ∀ i : Fin N, ‖x - onboardX P epochOf γ sched x₀ i (ki i)‖ ^ 2 ≤
      (B : ℝ) * W_sq := fun i ↦ by
    have hki := Finset.mem_Ico.mp (hki_mem i)
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) _]
    calc ∑ j : Fin N, ‖(x - onboardX P epochOf γ sched x₀ i (ki i)) j‖ ^ 2
        ≤ ∑ j : Fin N, (B : ℝ) *
            ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
              ‖stepXInt P epochOf γ sched x₀ τ j‖ ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have htau := hPA.2.2.2.1 i j (ki i)
          rw [PiLp.sub_apply, onboardX_apply_of_le P epochOf γ sched x₀ htau.2]
          exact norm_trueX_sub_apply_sq_le_sum_stepXInt P epochOf γ sched x₀
            (by omega) (by omega) j
      _ = (B : ℝ) * ∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) ((k : ℤ) + (B : ℤ)),
            ∑ j : Fin N, ‖stepXInt P epochOf γ sched x₀ τ j‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (B : ℝ) * W_sq := by
          dsimp only [W_sq]; rw [← betaMetric_split_two_windows P epochOf γ sched x₀ B k]
          congr 1; refine Finset.sum_congr rfl fun τ _ ↦ ?_
          exact (PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) _).symm
  have hY_le : ∀ i : Fin N, ‖y - onboardY P epochOf γ sched x₀ i (ki i)‖ ^ 2 ≤
      (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 * W_sq := fun i ↦ by
    have hki := Finset.mem_Ico.mp (hki_mem i)
    rw [PiLp.norm_sq_eq_of_L2 (β := AgentOutputSpace mBlock) _]
    calc ∑ j : Fin N, ‖(y - onboardY P epochOf γ sched x₀ i (ki i)) j‖ ^ 2
        ≤ ∑ _ : Fin N, (B : ℝ) * ‖P.C‖ ^ 2 * W_sq := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmu := hPA.2.2.2.2 i j (ki i)
          have hdiff : (y - onboardY P epochOf γ sched x₀ i (ki i)) j =
              rowBlock P.C j (x - trueX P epochOf γ sched x₀ (sched.mu i j (ki i))) := by
            dsimp only [y]
            rw [PiLp.sub_apply, onboardY_apply_of_le P epochOf γ sched x₀ hmu.2, trueY_def,
              trueY_def, ← rowBlock_apply, ← rowBlock_apply, ← map_sub]
          have hnorm : ‖(y - onboardY P epochOf γ sched x₀ i (ki i)) j‖ ≤
              ‖P.C‖ * ‖x - trueX P epochOf γ sched x₀ (sched.mu i j (ki i))‖ := by
            rw [hdiff]
            exact (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (norm_rowBlock_le P.C j) (norm_nonneg _))
          have hsq := (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (mul_pow _ _ 2)
          have hX := norm_trueX_sub_sq_le_sum_stepXInt P epochOf γ sched x₀
            (k := k) (m := sched.mu i j (ki i)) (B := B) (by omega) (by omega)
          rw [betaMetric_split_two_windows P epochOf γ sched x₀ B k] at hX
          exact (hsq.trans (mul_le_mul_of_nonneg_left hX (sq_nonneg ‖P.C‖))).trans_eq
            (by dsimp only [W_sq]; ring)
      _ = (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 * W_sq := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hstep : (N : ℝ) * ‖P.C‖ ^ 2 ≤ (B : ℝ) ^ 2 * (totalOutputDim mBlock : ℝ) * ‖P.C‖ ^ 2 := by
    have hB1 : 1 ≤ B := hPA.1
    have hNm := P.N_le_totalOutputDim hC
    have hnat : N ≤ B ^ 2 * totalOutputDim mBlock :=
      hNm.trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnat) (sq_nonneg ‖P.C‖)
  have hW_nn : 0 ≤ W_sq :=
    add_nonneg (betaMetric_nonneg _ _ _ _ _ _ _) (betaMetric_nonneg _ _ _ _ _ _ _)
  calc Z_sq = ∑ i : Fin N, (‖x - onboardX P epochOf γ sched x₀ i (ki i)‖ ^ 2 +
          ‖y - onboardY P epochOf γ sched x₀ i (ki i)‖ ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ norm_jointPair_sub_sq _ _ _ _
    _ ≤ ∑ _ : Fin N, ((B : ℝ) * W_sq + (N : ℝ) * (B : ℝ) * ‖P.C‖ ^ 2 * W_sq) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add (hX_le i) (hY_le i)
    _ = (N : ℝ) * (B : ℝ) * (1 + (N : ℝ) * ‖P.C‖ ^ 2) * W_sq := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (N : ℝ) * (B : ℝ) * (1 + A6Const B (totalOutputDim mBlock) ‖P.C‖) * W_sq := by
        rw [A6Const_def]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hW_nn

theorem anchor_xStar_convex_bound
    {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N}
    {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hγ0 : 0 < γ ℓ) (hγ1 : γ ℓ < 1)
    {ki : Fin N → ℕ}
    (hki_const : ∀ i : Fin N, trueX P epochOf γ sched x₀ (ki i) i =
      trueX P epochOf γ sched x₀ k i)
    (hki_upd : ∀ i : Fin N, trueX P epochOf γ sched x₀ (ki i + 1) i =
      P.localUpdateMap ℓ (γ ℓ) i (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))) :
    let x := trueX P epochOf γ sched x₀ k
    let y := trueY P epochOf γ sched x₀ k
    let a : InputSpace nBlock :=
      WithLp.toLp 2 fun i : Fin N ↦ trueX P epochOf γ sched x₀ (ki i + 1) i
    let Z_sq : ℝ := ∑ i : Fin N,
      ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2
    let z := P.Lt ℓ * Real.sqrt Z_sq
    let v := ‖P.centralUpdateMap ℓ (γ ℓ) x y - x‖
    P.obj ℓ a (P.C a) - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) ≤
      (γ ℓ * z + (1 + P.errBoundLam p ℓ / γ ℓ) * v) *
        ((γ ℓ * P.KConst ℓ + 2) * z + (P.KConst ℓ + 1 / γ ℓ) * v) := by
  intro x y a Z_sq z v
  have hp : 0 < p := ((P.hasConvexObjectives_def T p).mp hConv).1
  have hx_mem : x ∈ P.xSet := trueX_mem_xSet hC hx₀ k
  have ha_mem : a ∈ P.xSet := by
    rw [P.mem_xSet_iff]; intro i
    exact (P.mem_xSet_iff.mp (trueX_mem_xSet hC hx₀ (ki i + 1))) i
  have hxs_mem : P.xStar ℓ ∈ P.xSet := P.xStar_mem hConv hC hℓ
  have hred_conv : ConvexOn ℝ Set.univ (P.reducedObj ℓ) :=
    strongConvexOn_zero.mp ((P.strongConvexOn_reducedObj hConv hℓ).mono hp.le)
  have hconv_sub : P.obj ℓ a (P.C a) - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ) ≤
      ⟪P.feedbackGrad ℓ a (P.C a), a - P.xStar ℓ⟫_ℝ := by
    rw [P.yStar_def, P.obj_apply_C, P.obj_apply_C]
    let d := a - P.xStar ℓ
    let line : ℝ → ℝ := fun t ↦ P.reducedObj ℓ (P.xStar ℓ + t • d)
    have hline_conv : ConvexOn ℝ Set.univ line :=
      ⟨convex_univ, fun t₁ _ t₂ _ c₁ c₂ hc₁ hc₂ hsum ↦ by
      have hpt : P.xStar ℓ + (c₁ • t₁ + c₂ • t₂) • d =
          c₁ • (P.xStar ℓ + t₁ • d) + c₂ • (P.xStar ℓ + t₂ • d) := by
        calc P.xStar ℓ + (c₁ • t₁ + c₂ • t₂) • d
            = (c₁ + c₂) • P.xStar ℓ + (c₁ * t₁ + c₂ * t₂) • d := by rw [hsum, one_smul]; rfl
          _ = c₁ • (P.xStar ℓ + t₁ • d) + c₂ • (P.xStar ℓ + t₂ • d) := by
              simp only [add_smul, smul_add, mul_smul]; abel
      dsimp only [line]; rw [hpt]; exact hred_conv.2 trivial trivial hc₁ hc₂ hsum⟩
    have hgrad_a := hasGradientAt_iff_hasFDerivAt.mp (P.hasGradientAt_reducedObj hConv hℓ a)
    have hline_pt : P.xStar ℓ + (1 : ℝ) • d = a := by dsimp [d]; rw [one_smul]; abel
    have hline_pt' : P.xStar ℓ + d = a := by dsimp [d]; abel
    have hline_der : HasDerivAt (fun s : ℝ ↦ P.xStar ℓ + s • d) d 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const d).const_add (P.xStar ℓ)
    have hd1 : HasDerivAt line ⟪P.feedbackGrad ℓ a (P.C a), d⟫_ℝ 1 := by
      have hgrad_pt : HasFDerivAt (P.reducedObj ℓ)
          ((InnerProductSpace.toDual ℝ (InputSpace nBlock)) (P.feedbackGrad ℓ a (P.C a)))
          (P.xStar ℓ + (1 : ℝ) • d) := by rwa [hline_pt]
      have hc := hgrad_pt.comp_hasDerivAt 1 hline_der
      rwa [InnerProductSpace.toDual_apply_apply] at hc
    have hslope := hline_conv.slope_le_of_hasDerivAt trivial trivial zero_lt_one hd1
    simpa [line, slope_def_field, hline_pt'] using hslope
  have hvi_sum : ∑ i : Fin N,
      ⟪P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ ≤
      (1 / γ ℓ) * ⟪x - a, a - P.xStar ℓ⟫_ℝ := by
    have hterm : ∀ i : Fin N,
        ⟪P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ ≤
          (1 / γ ℓ) * ⟪x i - a i, a i - P.xStar ℓ i⟫_ℝ := fun i ↦ by
      let xi := onboardX P epochOf γ sched x₀ i (ki i)
      let yi := onboardY P epochOf γ sched x₀ i (ki i)
      let gi := P.blockFeedbackGrad ℓ i xi yi
      have ha_proj : a i = Optimization.metricProj (P.xBlock i) (x i - γ ℓ • gi) := by
        dsimp only [a, gi]; rw [hki_upd i, P.localUpdateMap_def, onboardX_self, hki_const i]
      have hvi := Optimization.inner_sub_metricProj_le_zero (P.nonempty_xBlock hC i)
        (P.isClosed_xBlock hC i) (P.convex_xBlock hC i) (x i - γ ℓ • gi)
        (P.mem_xSet_iff.mp hxs_mem i)
      rw [← ha_proj, show (x i - γ ℓ • gi) - a i = (x i - a i) - γ ℓ • gi by abel,
        show P.xStar ℓ i - a i = -(a i - P.xStar ℓ i) by abel,
        inner_sub_left, inner_neg_right, inner_neg_right, real_inner_smul_left] at hvi
      rw [one_div]; exact (le_inv_mul_iff₀ hγ0).mpr (by linarith)
    calc ∑ i : Fin N, ⟪P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
            (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ
        ≤ ∑ i : Fin N, (1 / γ ℓ) * ⟪x i - a i, a i - P.xStar ℓ i⟫_ℝ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (1 / γ ℓ) * ⟪x - a, a - P.xStar ℓ⟫_ℝ := by
          rw [← Finset.mul_sum, PiLp.inner_apply]; rfl
  have hZ_sum : ∑ i : Fin N,
      ⟪P.blockFeedbackGrad ℓ i x y -
        P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ ≤
      z * ‖a - P.xStar ℓ‖ := by
    let dvec : Fin N → ℝ := fun i ↦
      P.Lt ℓ * ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
        (onboardY P epochOf γ sched x₀ i (ki i))‖
    have hterm : ∀ i : Fin N,
        ⟪P.blockFeedbackGrad ℓ i x y -
          P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
            (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ ≤
          dvec i * ‖a i - P.xStar ℓ i‖ := fun i ↦ by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [← P.feedbackGrad_apply, ← P.feedbackGrad_apply, ← PiLp.sub_apply]
      have hnorm_i := norm_coord_le_norm_piLp (P.feedbackGrad ℓ x y -
        P.feedbackGrad ℓ (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i))) i
      exact hnorm_i.trans (P.norm_feedbackGrad_sub_le hConv hC hℓ hx_mem
        (onboardX_mem_xSet hC hx₀ i (ki i)) (trueY_mem_yBox hC hx₀ k)
        (onboardY_mem_yBox hC hx₀ i (ki i)))
    have hcs_fin : ∑ i : Fin N, dvec i * ‖a i - P.xStar ℓ i‖ ≤ z * ‖a - P.xStar ℓ‖ := by
      have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ dvec (fun i ↦ ‖a i - P.xStar ℓ i‖)
      have hd_eq : Real.sqrt (∑ i : Fin N, dvec i ^ 2) = z := by
        dsimp only [dvec, z, Z_sq]; simp_rw [mul_pow, ← Finset.mul_sum]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (P.Lt_pos hConv hC hℓ).le]
      have ha_eq : Real.sqrt (∑ i : Fin N, ‖a i - P.xStar ℓ i‖ ^ 2) = ‖a - P.xStar ℓ‖ := by
        have hs : ∑ i : Fin N, ‖a i - P.xStar ℓ i‖ ^ 2 = ‖a - P.xStar ℓ‖ ^ 2 :=
          (PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) (a - P.xStar ℓ)).symm
        rw [hs, Real.sqrt_sq (norm_nonneg _)]
      rwa [hd_eq, ha_eq] at hcs
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans hcs_fin
  have ha_abar : ‖a - P.centralUpdateMap ℓ (γ ℓ) x y‖ ≤ γ ℓ * z := by
    have hsq : ‖a - P.centralUpdateMap ℓ (γ ℓ) x y‖ ^ 2 ≤ (γ ℓ * z) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 (β := AgentInputSpace nBlock) _]
      calc ∑ i : Fin N, ‖(a - P.centralUpdateMap ℓ (γ ℓ) x y) i‖ ^ 2
          ≤ ∑ i : Fin N, (γ ℓ * P.Lt ℓ) ^ 2 *
              ‖jointPair x y - jointPair (onboardX P epochOf γ sched x₀ i (ki i))
                (onboardY P epochOf γ sched x₀ i (ki i))‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            let xi := onboardX P epochOf γ sched x₀ i (ki i)
            let yi := onboardY P epochOf γ sched x₀ i (ki i)
            rw [PiLp.sub_apply, P.centralUpdateMap_apply hC]
            have hlip := (Optimization.lipschitzWith_one_metricProj (P.xBlock i)).dist_le_mul
              (xi i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi)
              (x i - γ ℓ • P.blockFeedbackGrad ℓ i x y)
            rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← P.localUpdateMap_def,
              ← P.localUpdateMap_def, ← hki_upd i] at hlip
            have hsub : (xi i - γ ℓ • P.blockFeedbackGrad ℓ i xi yi) -
                (x i - γ ℓ • P.blockFeedbackGrad ℓ i x y) =
                γ ℓ • (P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi) i := by
              have hxi_self : xi i = x i := by dsimp [xi]; rw [onboardX_self, hki_const i]
              rw [hxi_self, ← P.feedbackGrad_apply ℓ i x y, ← P.feedbackGrad_apply ℓ i xi yi,
                PiLp.sub_apply, smul_sub]
              abel
            rw [hsub, norm_smul, Real.norm_of_nonneg hγ0.le] at hlip
            have hgrad_i :=
              norm_coord_le_norm_piLp (P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi) i
            have hfg : ‖P.feedbackGrad ℓ x y - P.feedbackGrad ℓ xi yi‖ ≤
                P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖ :=
              P.norm_feedbackGrad_sub_le hConv hC hℓ hx_mem
                (onboardX_mem_xSet hC hx₀ i (ki i)) (trueY_mem_yBox hC hx₀ k)
                (onboardY_mem_yBox hC hx₀ i (ki i))
            have hnorm_le : ‖a i - P.localUpdateMap ℓ (γ ℓ) i x y‖ ≤
                γ ℓ * P.Lt ℓ * ‖jointPair x y - jointPair xi yi‖ :=
              hlip.trans ((mul_le_mul_of_nonneg_left (hgrad_i.trans hfg) hγ0.le).trans_eq (by ring))
            exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans_eq (by ring)
        _ = (γ ℓ * P.Lt ℓ) ^ 2 * Z_sq := by rw [← Finset.mul_sum]
        _ = (γ ℓ * z) ^ 2 := by
            have hsqrt : Real.sqrt Z_sq ^ 2 = Z_sq :=
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            dsimp only [z]; rw [mul_pow, mul_pow, mul_pow, hsqrt]; ring
    have hz_nn : 0 ≤ z := mul_nonneg (P.Lt_pos hConv hC hℓ).le (Real.sqrt_nonneg _)
    nlinarith [norm_nonneg (a - P.centralUpdateMap ℓ (γ ℓ) x y), mul_nonneg hγ0.le hz_nn]
  have ha_x : ‖a - x‖ ≤ γ ℓ * z + v := by
    have htri := norm_add_le (a - P.centralUpdateMap ℓ (γ ℓ) x y)
      (P.centralUpdateMap ℓ (γ ℓ) x y - x)
    rw [sub_add_sub_cancel] at htri
    exact htri.trans (add_le_add ha_abar le_rfl)
  have hx_xs : ‖x - P.xStar ℓ‖ ≤ (P.errBoundLam p ℓ / γ ℓ) * v := by
    have hglob := lemma1_error_bound_global hConv hC hℓ hx_mem hγ0
    have hmax : max 1 (γ ℓ)⁻¹ = (γ ℓ)⁻¹ := max_eq_right ((one_le_inv₀ hγ0).mpr hγ1.le)
    rw [hmax, norm_sub_rev x (P.centralUpdateMap ℓ (γ ℓ) x (P.C x))] at hglob
    dsimp only [v, y]
    rw [trueY_def]
    simpa [div_eq_mul_inv] using hglob
  have ha_xs : ‖a - P.xStar ℓ‖ ≤ γ ℓ * z + (1 + P.errBoundLam p ℓ / γ ℓ) * v := by
    have htri := norm_add_le (a - x) (x - P.xStar ℓ)
    rw [sub_add_sub_cancel] at htri; linarith
  have hgrad_split : ⟪P.feedbackGrad ℓ a (P.C a), a - P.xStar ℓ⟫_ℝ =
      ⟪P.feedbackGrad ℓ a (P.C a) - P.feedbackGrad ℓ x (P.C x), a - P.xStar ℓ⟫_ℝ +
        ∑ i : Fin N, ⟪P.blockFeedbackGrad ℓ i x y -
          P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
            (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ +
        ∑ i : Fin N, ⟪P.blockFeedbackGrad ℓ i (onboardX P epochOf γ sched x₀ i (ki i))
          (onboardY P epochOf γ sched x₀ i (ki i)), a i - P.xStar ℓ i⟫_ℝ := by
    rw [PiLp.inner_apply (P.feedbackGrad ℓ a (P.C a) - P.feedbackGrad ℓ x (P.C x)),
      PiLp.inner_apply (P.feedbackGrad ℓ a (P.C a)), ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply, P.feedbackGrad_apply, ← inner_add_left, y, trueY_def]
    congr 1; abel
  have hred_lip : ⟪P.feedbackGrad ℓ a (P.C a) - P.feedbackGrad ℓ x (P.C x), a - P.xStar ℓ⟫_ℝ ≤
      P.KConst ℓ * ‖a - x‖ * ‖a - P.xStar ℓ‖ :=
    (real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right
      (P.norm_reducedGrad_sub_le hConv hC hℓ ha_mem hx_mem) (norm_nonneg _)).trans_eq (by ring))
  have hxa_norm : (1 / γ ℓ) * ⟪x - a, a - P.xStar ℓ⟫_ℝ ≤
      (1 / γ ℓ) * ‖a - x‖ * ‖a - P.xStar ℓ‖ := by
    have h1 := (real_inner_le_norm (x - a) (a - P.xStar ℓ)).trans_eq (by rw [norm_sub_rev])
    exact (mul_le_mul_of_nonneg_left h1 (one_div_nonneg.mpr hγ0.le)).trans_eq (by ring)
  have hmid : ⟪P.feedbackGrad ℓ a (P.C a), a - P.xStar ℓ⟫_ℝ ≤
      ‖a - P.xStar ℓ‖ * ((P.KConst ℓ + 1 / γ ℓ) * ‖a - x‖ + z) := by
    linarith
  have hrhs1 : (P.KConst ℓ + 1 / γ ℓ) * ‖a - x‖ + z ≤
      (γ ℓ * P.KConst ℓ + 2) * z + (P.KConst ℓ + 1 / γ ℓ) * v := by
    have hKγ : 0 ≤ P.KConst ℓ + 1 / γ ℓ := by
      have := (P.KConst_pos hConv hC hℓ).le; positivity
    calc (P.KConst ℓ + 1 / γ ℓ) * ‖a - x‖ + z
        ≤ (P.KConst ℓ + 1 / γ ℓ) * (γ ℓ * z + v) + z :=
          add_le_add_left (mul_le_mul_of_nonneg_left ha_x hKγ) z
      _ = (γ ℓ * P.KConst ℓ + 2) * z + (P.KConst ℓ + 1 / γ ℓ) * v := by
          field_simp [hγ0.ne']; ring
  have hz_nn : 0 ≤ z := mul_nonneg (P.Lt_pos hConv hC hℓ).le (Real.sqrt_nonneg _)
  have hK_nn : 0 ≤ P.KConst ℓ := (P.KConst_pos hConv hC hℓ).le
  have hrhs2_nn : 0 ≤ (γ ℓ * P.KConst ℓ + 2) * z + (P.KConst ℓ + 1 / γ ℓ) * v := by positivity
  exact hconv_sub.trans (hmid.trans ((mul_le_mul_of_nonneg_left hrhs1 (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ha_xs hrhs2_nn)))

theorem quad_form_sos_bound
    {K p γ lam v z : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hK0 : 0 < K) (hγK : γ * K < 1 / 2)
    (hp0 : 0 < p) (hpK : p ≤ K) (hlam : lam = (K + 1) / p) (hv : 0 ≤ v) (hz : 0 ≤ z) :
    (γ * z + (1 + lam / γ) * v) * ((γ * K + 2) * z + (K + 1 / γ) * v) ≤
      (5 / 2) * (lam / γ) ^ 2 * v ^ 2 +
        (3 / 5) * ((5 / 2) * (lam / γ) ^ 2) * (γ * (1 + γ) / (1 - γ)) * z ^ 2 := by
  have hlam_pos : 0 < lam := by rw [hlam]; positivity
  have h1 : (γ * z + (1 + lam / γ) * v) * ((γ * K + 2) * z + (K + 1 / γ) * v) ≤
      (γ * z + (1 + lam / γ) * v) * ((5 / 2) * z + (3 / (2 * γ)) * v) := by
    have hK_half : K < 1 / (2 * γ) := by rw [lt_div_iff₀ (by positivity)]; linarith
    have h1a : γ * K + 2 ≤ 5 / 2 := by linarith
    have h1b : K + 1 / γ ≤ 3 / (2 * γ) := by
      have : 1 / (2 * γ) + 1 / γ = 3 / (2 * γ) := by field_simp [hγ0.ne']; ring
      linarith
    have hL : 0 ≤ γ * z + (1 + lam / γ) * v := by positivity
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right h1a hz)
      (mul_le_mul_of_nonneg_right h1b hv)) hL
  let u : ℝ := 1 / γ - 1
  have hu : 0 < u := by dsimp [u]; rw [sub_pos, one_lt_div hγ0]; exact hγ1
  have hK_lb : 2 * γ < 1 / K := by rw [lt_div_iff₀ hK0]; linarith
  have hlam_lb : 1 + 2 * γ < lam := by
    rw [hlam]
    have h1' : (K + 1) / K ≤ (K + 1) / p := div_le_div_of_nonneg_left (by positivity) hp0 hpK
    have h2' : (K + 1) / K = 1 + 1 / K := by field_simp [hK0.ne']
    linarith
  let d : ℝ := lam / γ - (u + 3)
  have hd : 0 ≤ d := by
    have h3 : (1 + 2 * γ) / γ = u + 3 := by dsimp [u]; field_simp [hγ0.ne']; ring
    have h4 : (1 + 2 * γ) / γ < lam / γ := div_lt_div_of_pos_right hlam_lb hγ0
    dsimp [d]; linarith
  let Q0_lb : ℝ := (5 / 2) * (lam / γ) ^ 2
  let Avv : ℝ := Q0_lb - (1 + lam / γ) * (3 / (2 * γ))
  let Czz : ℝ := (3 / 5) * Q0_lb * (γ * (1 + γ) / (1 - γ)) - γ * (5 / 2)
  let Bvz : ℝ := γ * (3 / (2 * γ)) + (1 + lam / γ) * (5 / 2)
  have hγ_u : γ = 1 / (u + 1) := by dsimp [u]; field_simp [hγ0.ne']; ring
  have hlam_ud : lam / γ = u + d + 3 := by dsimp [d]; ring
  have hAvv_eq : 2 * Avv = 5 * d ^ 2 + 7 * d * u + 27 * d + 2 * u ^ 2 + 15 * u + 33 := by
    dsimp only [Avv, Q0_lb]; rw [hlam_ud, hγ_u]; field_simp [(by linarith : u + 1 ≠ 0)]; ring
  have hAvv_pos : 0 < Avv := by nlinarith [sq_nonneg d, sq_nonneg u, mul_nonneg hd hu.le]
  have hdisc_eq : 4 * u * (u + 1) * (4 * Avv * Czz - Bvz ^ 2) =
      60 * d ^ 4 * u + 120 * d ^ 4 + 204 * d ^ 3 * u ^ 2 + 1092 * d ^ 3 * u + 1368 * d ^ 3 +
        252 * d ^ 2 * u ^ 3 + 2171 * d ^ 2 * u ^ 2 + 6139 * d ^ 2 * u + 5760 * d ^ 2 +
        132 * d * u ^ 4 + 1546 * d * u ^ 3 + 6816 * d * u ^ 2 + 13666 * d * u + 10584 * d +
        24 * u ^ 5 + 347 * u ^ 4 + 2045 * u ^ 3 + 6321 * u ^ 2 + 10367 * u + 7128 := by
    dsimp only [Avv, Czz, Bvz, Q0_lb]; rw [hlam_ud, hγ_u]
    have hu1 : u + 1 ≠ 0 := by linarith
    have h1g : 1 - 1 / (u + 1) ≠ 0 := by
      rw [one_sub_div hu1, add_sub_cancel_right]; exact div_ne_zero hu.ne' hu1
    field_simp [hu.ne', hu1, h1g]; ring
  have hdisc_nn : 0 ≤ 4 * Avv * Czz - Bvz ^ 2 := by
    have hnum_nn : 0 ≤ 4 * u * (u + 1) * (4 * Avv * Czz - Bvz ^ 2) := by rw [hdisc_eq]; positivity
    exact nonneg_of_mul_nonneg_right hnum_nn (by positivity)
  have hquad_nn : 0 ≤ Avv * v ^ 2 - Bvz * v * z + Czz * z ^ 2 := by
    have hmul : 0 ≤ 4 * Avv * (Avv * v ^ 2 - Bvz * v * z + Czz * z ^ 2) := by
      have hid : 4 * Avv * (Avv * v ^ 2 - Bvz * v * z + Czz * z ^ 2) =
          (2 * Avv * v - Bvz * z) ^ 2 + (4 * Avv * Czz - Bvz ^ 2) * z ^ 2 := by ring
      rw [hid]; positivity
    exact nonneg_of_mul_nonneg_right hmul (by linarith)
  have hsplit : Q0_lb * v ^ 2 + (3 / 5) * Q0_lb * (γ * (1 + γ) / (1 - γ)) * z ^ 2 -
      (γ * z + (1 + lam / γ) * v) * ((5 / 2) * z + (3 / (2 * γ)) * v) =
      Avv * v ^ 2 - Bvz * v * z + Czz * z ^ 2 := by
    dsimp only [Avv, Czz, Bvz]; field_simp [hγ0.ne']; ring
  dsimp only [Q0_lb] at hsplit
  linarith

theorem EAt_le_one_fifth_Q0_coeff
    {N B : ℕ} {nBlock mBlock : Fin N → ℕ} {P : FeedbackProblem N nBlock mBlock}
    {T : ℕ} {p : ℝ} (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    (hB : 0 < B) {ℓ : ℕ} (hℓ : ℓ ≤ T) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    P.EAt B ℓ ≤ (1 / 5) * ((N : ℝ) * ((3 / 2) * P.KConst ℓ ^ 2 + 5 / 2) *
      (P.errBoundLam p ℓ / γ) ^ 2) * (2 * γ * (1 + γ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) /
      (1 - γ)) := by
  have hp : 0 < p := ((P.hasConvexObjectives_def T p).mp hConv).1
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (P.hasPolyhedralConstraints_def.mp hC).1
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hLx_ge := P.p_le_Lx hConv hC hℓ
  have hK := (P.KConst_pos hConv hC hℓ).le
  have h1g : 0 < 1 - γ := sub_pos.mpr hγ1
  have hLt_sq : P.Lt ℓ ^ 2 = P.Lx ℓ ^ 2 + (‖P.C‖ * P.Ly ℓ) ^ 2 := by
    rw [P.Lt_def]; exact Real.sq_sqrt (by positivity)
  have hLt_div : 1 ≤ P.Lt ℓ ^ 2 / p ^ 2 := by
    rw [one_le_div (sq_pos_of_pos hp), hLt_sq]
    have hsq : p ^ 2 ≤ P.Lx ℓ ^ 2 := pow_le_pow_left₀ hp.le hLx_ge 2
    nlinarith [sq_nonneg (‖P.C‖ * P.Ly ℓ)]
  have hlam_Lt : 4 * P.KConst ℓ ≤ (P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2 := by
    have hlam : (P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2 =
        (P.KConst ℓ + 1) ^ 2 * (P.Lt ℓ ^ 2 / p ^ 2) := by
      rw [P.errBoundLam_def]; ring
    have h1 : 4 * P.KConst ℓ ≤ (P.KConst ℓ + 1) ^ 2 := by nlinarith [sq_nonneg (P.KConst ℓ - 1)]
    rw [hlam]; exact h1.trans (le_mul_of_one_le_right (by positivity) hLt_div)
  have hK_N : P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2 ≤ (N : ℝ) * P.KConst ℓ := by
    rw [P.KConst_def]
    have : 0 ≤ ((N : ℝ) - 1) * P.Lx ℓ := mul_nonneg (by linarith) (P.Lx_pos hConv hC hℓ).le
    nlinarith
  have h8E : 8 * P.EAt B ℓ ≤ (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2) := by
    rw [P.EAt_def, EConst_def]
    calc 8 * ((N : ℝ) * (B : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2)
        = (N : ℝ) * (B : ℝ) * (4 * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2)) := by ring
      _ ≤ (N : ℝ) * (B : ℝ) * ((N : ℝ) * (4 * P.KConst ℓ)) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ (N : ℝ) * (B : ℝ) * ((N : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlam_Lt (by positivity))
            (by positivity)
      _ = (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2) := by ring
  have hQ0_lb : (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2) ≤
      (1 / 5) * ((N : ℝ) * ((3 / 2) * P.KConst ℓ ^ 2 + 5 / 2) *
        (P.errBoundLam p ℓ / γ) ^ 2) * (2 * γ * (1 + γ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) /
        (1 - γ)) := by
    have hK2 : (5 / 2 : ℝ) ≤ (3 / 2) * P.KConst ℓ ^ 2 + 5 / 2 := by
      nlinarith [sq_nonneg (P.KConst ℓ)]
    have hfrac : 1 ≤ (1 + γ) / (γ * (1 - γ)) := by
      rw [one_le_div (mul_pos hγ0 h1g)]; nlinarith [sq_nonneg γ]
    have hsub : (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2) *
          ((1 + γ) / (γ * (1 - γ))) =
        (1 / 5) * ((N : ℝ) * (5 / 2) * (P.errBoundLam p ℓ / γ) ^ 2) *
          (2 * γ * (1 + γ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ)) := by
      field_simp [hγ0.ne', h1g.ne']
    calc (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2)
        ≤ (N : ℝ) ^ 2 * (B : ℝ) * ((P.errBoundLam p ℓ) ^ 2 * P.Lt ℓ ^ 2) *
            ((1 + γ) / (γ * (1 - γ))) := le_mul_of_one_le_right (by positivity) hfrac
      _ = (1 / 5) * ((N : ℝ) * (5 / 2) * (P.errBoundLam p ℓ / γ) ^ 2) *
            (2 * γ * (1 + γ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ)) := hsub
      _ ≤ (1 / 5) * ((N : ℝ) * ((3 / 2) * P.KConst ℓ ^ 2 + 5 / 2) *
            (P.errBoundLam p ℓ / γ) ^ 2) *
            (2 * γ * (1 + γ) * P.Lt ℓ ^ 2 * (B : ℝ) * (N : ℝ) / (1 - γ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK2 (by positivity))
              (sq_nonneg _)) (by norm_num)) (by positivity)
  have hE_nn : 0 ≤ P.EAt B ℓ := by
    rw [P.EAt_def, EConst_def]
    have := (P.Lx_pos hConv hC hℓ).le
    have := (P.Ly_pos hConv hC hℓ).le
    positivity
  linarith

end Helpers

end Papers.arxiv_2312_00646
