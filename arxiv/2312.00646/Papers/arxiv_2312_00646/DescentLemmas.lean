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
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Cost Descent and Initial Suboptimality Bounds

Proofs of Lemma 12 and the one-step and repaired $B$-step cost descent
of Lemma 6 (`\label{lem:cost}`, with a Sylvester--Hadamard counterexample to the unrepaired
$B$-step coefficient) for `arXiv:2312.00646v1`.

## Main declarations

- `Papers.arxiv_2312_00646.alphaMetric_nonneg`,
  `Papers.arxiv_2312_00646.alphaMetric_le_LJ_diam`,
  `Papers.arxiv_2312_00646.lemma12_alpha_bound`: Lemma 12 suboptimality bounds.
- `Papers.arxiv_2312_00646.FeedbackProblem.DAtRepaired`,
  `Papers.arxiv_2312_00646.FeedbackProblem.DAtRepaired_def`,
  `Papers.arxiv_2312_00646.FeedbackProblem.DAtRepaired_one`,
  `Papers.arxiv_2312_00646.FeedbackProblem.DAt_sub_mul_EAt_le_DAtRepaired`,
  `Papers.arxiv_2312_00646.lemma6_one_step_descent`,
  `Papers.arxiv_2312_00646.lemma6_cost_descent_repaired`,
  `Papers.arxiv_2312_00646.alphaMetric_add_B_le`: repaired Lemma 6 descent bounds.

## Source correspondence

- `Lemmas/Lemma12.tex`, `Lemmas/Lemma6.tex`,
  `arXiv:2312.00646v1`.

## Formalization notes

- In `Lemmas/Lemma6.tex:210-216`, summing the one-step descent inequality over
  $t \in \{k, \dots, k + B - 1\}$ includes overlapping delayed terms $\tau \in [k, k + B - 2]$ up
  to $B - 1$ times, changing $D_\ell$ to
  $D^{\mathrm{rep}}_\ell = D_\ell - \gamma_\ell \frac{B-1}{B} E_\ell$
  (`lemma6_unrepaired_counterexample`, `lemma6_cost_descent_repaired`).
-/

public section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace Papers.arxiv_2312_00646

section AlphaBounds

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

/-- Nonnegativity of $\alpha(k; t_\ell)$ along any feasible trajectory. -/
theorem alphaMetric_nonneg {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) {ℓ : ℕ} (hℓ : ℓ ≤ T) (k : ℕ) :
    0 ≤ alphaMetric P epochOf γ sched x₀ ℓ k := by
  rw [alphaMetric_def, trueY_def]
  exact sub_nonneg.mpr (P.obj_xStar_le hConv hC hℓ (trueX_mem_xSet hC hx₀ k))

/-- Uniform diameter bound $\alpha(k; t_\ell) \le L_{J,\ell} (1 + \lVert C \rVert)
\mathrm{diam}(\mathcal{X})$ (`Lemmas/Lemma12.tex:120-153`). -/
theorem alphaMetric_le_LJ_diam {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) {ℓ : ℕ} (hℓ : ℓ ≤ T) (k : ℕ) :
    alphaMetric P epochOf γ sched x₀ ℓ k ≤ P.LJ ℓ * (1 + ‖P.C‖) * Metric.diam P.xSet := by
  have hx := trueX_mem_xSet hC hx₀ (epochOf := epochOf) (γ := γ) (sched := sched) k
  have hy := trueY_mem_yBox hC hx₀ (epochOf := epochOf) (γ := γ) (sched := sched) k
  have hxs := P.xStar_mem hConv hC hℓ
  have hys : P.yStar ℓ ∈ P.yBox := P.ySet_subset_yBox (P.yStar_mem hConv hC hℓ)
  set xk := trueX P epochOf γ sched x₀ k; set yk := trueY P epochOf γ sched x₀ k
  set d := ‖xk - P.xStar ℓ‖
  have hsq : ‖jointPair xk yk - jointPair (P.xStar ℓ) (P.yStar ℓ)‖ ^ 2 ≤
      ((1 + ‖P.C‖) * d) ^ 2 := by
    rw [norm_jointPair_sub_sq, show yk - P.yStar ℓ = P.C (xk - P.xStar ℓ) by
      simp [xk, yk, trueY_def, P.yStar_def, map_sub]]
    have hC_sq := pow_le_pow_left₀ (norm_nonneg _) (P.C.le_opNorm (xk - P.xStar ℓ)) 2
    nlinarith [norm_nonneg (xk - P.xStar ℓ), norm_nonneg P.C]
  have hnorm : ‖jointPair xk yk - jointPair (P.xStar ℓ) (P.yStar ℓ)‖ ≤ (1 + ‖P.C‖) * d :=
    le_of_pow_le_pow_left₀ (by decide) (mul_nonneg (by positivity) (norm_nonneg _)) hsq
  have hdiam : d ≤ Metric.diam P.xSet :=
    (dist_eq_norm xk (P.xStar ℓ)).symm.trans_le
      (Metric.dist_le_diam_of_mem (P.isBounded_xSet hC) hx hxs)
  have hdiff := hnorm.trans (mul_le_mul_of_nonneg_left hdiam (by positivity))
  rw [alphaMetric_def]
  calc P.obj ℓ xk yk - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ)
      ≤ |P.obj ℓ xk yk - P.obj ℓ (P.xStar ℓ) (P.yStar ℓ)| := le_abs_self _
    _ ≤ P.LJ ℓ * ‖jointPair xk yk - jointPair (P.xStar ℓ) (P.yStar ℓ)‖ :=
        P.abs_obj_sub_le hConv hC hℓ hx hxs hy hys
    _ ≤ P.LJ ℓ * ((1 + ‖P.C‖) * Metric.diam P.xSet) :=
        mul_le_mul_of_nonneg_left hdiff (P.LJ_pos hConv hC hℓ).le
    _ = P.LJ ℓ * (1 + ‖P.C‖) * Metric.diam P.xSet := by ring

/-- **Lemma 12** (`\label{lem:alphaBound}`, `Lemmas/Lemma12.tex:1-9`). -/
theorem lemma12_alpha_bound {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {sched : AsyncSchedule N} {x₀ : InputSpace nBlock}
    (hx₀ : x₀ ∈ P.xSet) (B : ℕ) {a₀ : ℝ}
    (ha₀ : P.LJ 0 * (1 + ‖P.C‖) * Metric.diam P.xSet ≤ a₀) :
    alphaMetric P epochOf γ sched x₀ 0 0 ≤ a₀ ∧
      alphaMetric P epochOf γ sched x₀ 0 B ≤ a₀ :=
  ⟨(alphaMetric_le_LJ_diam hConv hC hx₀ (Nat.zero_le T) 0).trans ha₀,
    (alphaMetric_le_LJ_diam hConv hC hx₀ (Nat.zero_le T) B).trans ha₀⟩

end AlphaBounds

/-! ### Lemma 6: One-Step and Repaired $B$-Step Cost Descent -/

section Lemma6Descent

variable {N : ℕ} {nBlock mBlock : Fin N → ℕ}

/-- Repaired $B$-step coefficient
$D^{\mathrm{rep}}_\ell = D_\ell - \gamma_\ell \frac{B-1}{B} E_\ell$ for overlapping windows. -/
noncomputable def FeedbackProblem.DAtRepaired (P : FeedbackProblem N nBlock mBlock) (B : ℕ)
    (γ : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  P.DAt B γ ℓ -
    γ ℓ * (((B - 1 : ℕ) : ℝ) * (N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2)

/-- Defining equation for `FeedbackProblem.DAtRepaired`. -/
theorem FeedbackProblem.DAtRepaired_def (P : FeedbackProblem N nBlock mBlock) (B : ℕ)
    (γ : ℕ → ℝ) (ℓ : ℕ) :
    P.DAtRepaired B γ ℓ =
      P.DAt B γ ℓ -
        γ ℓ * (((B - 1 : ℕ) : ℝ) * (N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) := by
  rfl

/-- For $B = 1$, the repaired coefficient agrees with `FeedbackProblem.DAt`. -/
@[simp]
theorem FeedbackProblem.DAtRepaired_one (P : FeedbackProblem N nBlock mBlock) (γ : ℕ → ℝ)
    (ℓ : ℕ) : P.DAtRepaired 1 γ ℓ = P.DAt 1 γ ℓ := by
  rw [P.DAtRepaired_def]; simp

/-- Lower bound $D_\ell - \gamma_\ell E_\ell \le D^{\mathrm{rep}}_\ell$. -/
theorem FeedbackProblem.DAt_sub_mul_EAt_le_DAtRepaired (P : FeedbackProblem N nBlock mBlock)
    (B : ℕ) {γ : ℕ → ℝ} {ℓ : ℕ} (hγ : 0 ≤ γ ℓ) :
    P.DAt B γ ℓ - γ ℓ * P.EAt B ℓ ≤ P.DAtRepaired B γ ℓ := by
  have hLx : 0 ≤ P.Lx ℓ := P.Lx_def ℓ ▸ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hLy : 0 ≤ P.Ly ℓ := P.Ly_def ℓ ▸ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ norm_nonneg _
  have hB : ((B - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast Nat.sub_le B 1
  rw [P.DAtRepaired_def, P.EAt_def, EConst_def]
  have h1 : ((B - 1 : ℕ) : ℝ) * (N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2 ≤
      (N : ℝ) * (B : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2 := by
    have : 0 ≤ (N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2 := by positivity
    nlinarith
  nlinarith

private lemma norm_piLp_apply_le {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] (x : PiLp 2 F) (i : ι) : ‖x i‖ ≤ ‖x‖ := by
  have hsq : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := F) x]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ i)
  exact le_of_pow_le_pow_left₀ (by decide) (norm_nonneg x) hsq

theorem betaMetric_add_eq_sum (P : FeedbackProblem N nBlock mBlock) (epochOf : ℕ → ℕ)
    (γ : ℕ → ℝ) (sched : AsyncSchedule N) (x₀ : InputSpace nBlock) (B k : ℕ) :
    betaMetric P epochOf γ sched x₀ B (k + B) =
      ∑ t ∈ Finset.Ico k (k + B), ‖stepX P epochOf γ sched x₀ t‖ ^ 2 := by
  rw [betaMetric_def]; symm
  refine Finset.sum_bij (fun (t : ℕ) _ ↦ (t : ℤ)) ?_ ?_ ?_ fun _ _ ↦ by simp
  · intro t ht; rw [Finset.mem_Ico] at ht ⊢; omega
  · intro _ _ _ _ h; exact Int.ofNat.inj h
  · intro τ hτ; rw [Finset.mem_Ico] at hτ
    exact ⟨τ.toNat, Finset.mem_Ico.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩

/-- **One-step descent inequality** of Lemma 6 (`Lemmas/Lemma6.tex:205-209`). -/
theorem lemma6_one_step_descent {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : epochOf k = ℓ) (hγ : 0 < γ ℓ) :
    P.obj ℓ (trueX P epochOf γ sched x₀ (k + 1)) (trueY P epochOf γ sched x₀ (k + 1)) -
        P.obj ℓ (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) ≤
      -(P.DAt B γ ℓ / γ ℓ) * ‖stepX P epochOf γ sched x₀ k‖ ^ 2 +
        ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
          betaMetric P epochOf γ sched x₀ B k := by
  set xk := trueX P epochOf γ sched x₀ k
  set yk := trueY P epochOf γ sched x₀ k
  set sk := stepX P epochOf γ sched x₀ k
  set I : Finset ℤ := Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ)
  set S : ℝ := ∑ τ ∈ I, ‖stepXInt P epochOf γ sched x₀ τ‖
  have hxk1_eq : xk + sk = trueX P epochOf γ sched x₀ (k + 1) := by simp [xk, sk, stepX_def]
  have hyk1_eq : yk + P.C sk = trueY P epochOf γ sched x₀ (k + 1) := by
    simp [yk, sk, trueY_def, stepX_def]
  have hf := hxk1_eq ▸ P.f_step_le hConv hC hℓ (trueX_mem_xSet hC hx₀ k)
    (hxk1_eq.symm ▸ trueX_mem_xSet hC hx₀ (k + 1))
  have hg := hyk1_eq ▸ P.g_step_le hConv hC hℓ (trueY_mem_yBox hC hx₀ k)
    (hyk1_eq.symm ▸ trueY_mem_yBox hC hx₀ (k + 1))
  have hLx_nn := (P.Lx_pos hConv hC hℓ).le; have hLy_nn := (P.Ly_pos hConv hC hℓ).le
  have hterm : ∀ i : Fin N, ⟪sk i, (gradient (P.f ℓ) xk) i⟫_ℝ +
        ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yk⟫_ℝ ≤ -(1 / γ ℓ) * ‖sk i‖ ^ 2 +
        (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) * (‖sk i‖ * S) := fun i ↦ by
    set xi := onboardX P epochOf γ sched x₀ i k; set yi := onboardY P epochOf γ sched x₀ i k
    have hproj := lemma3_projection (epochOf := epochOf) (γ := γ) (sched := sched) (k := k)
      hC hx₀ (by simpa [hepoch] using hγ) i
    rw [hepoch] at hproj
    have hproj_eq : ⟪sk i, P.blockFeedbackGrad ℓ i xi yi⟫_ℝ =
        ⟪sk i, (gradient (P.f ℓ) xi) i⟫_ℝ + ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yi⟫_ℝ := by
      rw [P.blockFeedbackGrad_def, inner_add_right, ContinuousLinearMap.adjoint_inner_right]
    have h4 : ‖xk - xi‖ ≤ S := by
      rw [norm_sub_rev]; exact lemma4_out_of_date P epochOf γ hAsync x₀ i k
    have h5 : ‖yk - yi‖ ≤ (N : ℝ) * ‖P.C‖ * S := by
      rw [norm_sub_rev]; exact lemma5_measurement P epochOf γ hAsync x₀ i k
    have hdisc_f : ⟪sk i, (gradient (P.f ℓ) xk) i - (gradient (P.f ℓ) xi) i⟫_ℝ ≤
        P.Lx ℓ * (‖sk i‖ * S) := by
      have h1 := (real_inner_le_norm (sk i) _).trans (mul_le_mul_of_nonneg_left
        (norm_piLp_apply_le (gradient (P.f ℓ) xk - gradient (P.f ℓ) xi) i) (norm_nonneg _))
      have h2 := (P.norm_gradient_f_sub_le hConv hC hℓ (trueX_mem_xSet hC hx₀ k)
        (onboardX_mem_xSet hC hx₀ i k)).trans (mul_le_mul_of_nonneg_left h4 hLx_nn)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq (by ring))
    have hdisc_g : ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yk - gradient (P.g ℓ) yi⟫_ℝ ≤
        P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2 * (‖sk i‖ * S) := by
      have hcol : ‖colBlock P.C i (sk i)‖ ≤ ‖P.C‖ * ‖sk i‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_colBlock_le P.C i) (norm_nonneg _))
      have hgrad := (P.norm_gradient_g_sub_le hConv hC hℓ (trueY_mem_yBox hC hx₀ k)
        (onboardY_mem_yBox hC hx₀ i k)).trans (mul_le_mul_of_nonneg_left h5 hLy_nn)
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul hcol hgrad (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have hsplit : ⟪sk i, (gradient (P.f ℓ) xk) i⟫_ℝ +
          ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yk⟫_ℝ =
        ⟪sk i, P.blockFeedbackGrad ℓ i xi yi⟫_ℝ +
          ⟪sk i, (gradient (P.f ℓ) xk) i - (gradient (P.f ℓ) xi) i⟫_ℝ +
          ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yk - gradient (P.g ℓ) yi⟫_ℝ := by
      rw [hproj_eq, inner_sub_right, inner_sub_right]; ring
    linarith
  have hinner_sum : ⟪sk, gradient (P.f ℓ) xk⟫_ℝ + ⟪P.C sk, gradient (P.g ℓ) yk⟫_ℝ =
      ∑ i : Fin N, (⟪sk i, (gradient (P.f ℓ) xk) i⟫_ℝ +
        ⟪colBlock P.C i (sk i), gradient (P.g ℓ) yk⟫_ℝ) := by
    rw [PiLp.inner_apply, ← sum_colBlock_eq P.C sk, sum_inner, ← Finset.sum_add_distrib]
  have hcardI : I.card = B := by dsimp only [I]; rw [Int.card_Ico]; omega
  have hamgm : ∑ i : Fin N, ‖sk i‖ * S ≤
      ((B : ℝ) * ‖sk‖ ^ 2 + (N : ℝ) * betaMetric P epochOf γ sched x₀ B k) / 2 := by
    calc ∑ i : Fin N, ‖sk i‖ * S
        ≤ ∑ i : Fin N, ∑ τ ∈ I, (‖sk i‖ ^ 2 + ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2) / 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun τ _ ↦ by
            nlinarith [sq_nonneg (‖sk i‖ - ‖stepXInt P epochOf γ sched x₀ τ‖)]
      _ = ((∑ i : Fin N, ∑ _ ∈ I, ‖sk i‖ ^ 2) +
            (∑ _ : Fin N, ∑ τ ∈ I, ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2)) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ((B : ℝ) * ‖sk‖ ^ 2 + (N : ℝ) * betaMetric P epochOf γ sched x₀ B k) / 2 := by
          simp_rw [Finset.sum_const, hcardI, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          rw [← Finset.mul_sum, ← norm_stepX_sq_eq_sum, betaMetric_def]
  have hinner_bd : ⟪sk, gradient (P.f ℓ) xk⟫_ℝ + ⟪P.C sk, gradient (P.g ℓ) yk⟫_ℝ ≤
      -(1 / γ ℓ) * ‖sk‖ ^ 2 + (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) *
        (((B : ℝ) * ‖sk‖ ^ 2 + (N : ℝ) * betaMetric P epochOf γ sched x₀ B k) / 2) := by
    rw [hinner_sum]
    calc _ ≤ ∑ i : Fin N, (-(1 / γ ℓ) * ‖sk i‖ ^ 2 +
            (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) * (‖sk i‖ * S)) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = -(1 / γ ℓ) * ‖sk‖ ^ 2 +
            (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) * ∑ i : Fin N, ‖sk i‖ * S := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← norm_stepX_sq_eq_sum]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hamgm (by positivity))
  have hCsk := (pow_le_pow_left₀ (norm_nonneg _) (P.C.le_opNorm sk) 2).trans_eq (mul_pow _ _ 2)
  have hg_quad := mul_le_mul_of_nonneg_left hCsk (div_nonneg hLy_nn zero_le_two)
  have hD_eq : -(P.DAt B γ ℓ / γ ℓ) = -(1 / γ ℓ) + P.Lx ℓ / 2 + P.Ly ℓ * ‖P.C‖ ^ 2 / 2 +
      (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) * (B : ℝ) / 2 := by
    rw [P.DAt_def, DConst_def]; field_simp [hγ.ne']; ring
  have hobj_sub : P.obj ℓ (trueX P epochOf γ sched x₀ (k + 1))
        (trueY P epochOf γ sched x₀ (k + 1)) - P.obj ℓ xk yk =
      (P.f ℓ (trueX P epochOf γ sched x₀ (k + 1)) - P.f ℓ xk) +
        (P.g ℓ (trueY P epochOf γ sched x₀ (k + 1)) - P.g ℓ yk) := by
    rw [P.obj_def, P.obj_def]; ring
  rw [hobj_sub, hD_eq]; change _ ≤ _; linarith [hf, hg, hinner_bd, hg_quad]

/-- **Repaired $B$-step cost descent** of Lemma 6 (`\label{lem:cost}`, `Lemmas/Lemma6.tex:4-9`
with repaired $D^{\mathrm{rep}}_\ell$). -/
theorem lemma6_cost_descent_repaired {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ : 0 < γ ℓ) :
    P.obj ℓ (trueX P epochOf γ sched x₀ (k + B)) (trueY P epochOf γ sched x₀ (k + B)) -
        P.obj ℓ (trueX P epochOf γ sched x₀ k) (trueY P epochOf γ sched x₀ k) ≤
      -(P.DAtRepaired B γ ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B (k + B) +
        P.EAt B ℓ * betaMetric P epochOf γ sched x₀ B k := by
  let F : ℕ → ℝ := fun t ↦ P.obj ℓ (trueX P epochOf γ sched x₀ t) (trueY P epochOf γ sched x₀ t)
  have htel : F (k + B) - F k = ∑ t ∈ Finset.Ico k (k + B), (F (t + 1) - F t) := by
    clear hepoch hAsync hC hConv; induction B with
    | zero => simp
    | succ b ih =>
      rw [show k + (b + 1) = (k + b) + 1 by omega, Nat.Ico_succ_right_eq_insert_Ico (by omega),
        Finset.sum_insert Finset.right_notMem_Ico, ← ih]; ring
  have hstep : ∑ t ∈ Finset.Ico k (k + B), (F (t + 1) - F t) ≤
      -(P.DAt B γ ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B (k + B) +
        ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
          ∑ t ∈ Finset.Ico k (k + B), betaMetric P epochOf γ sched x₀ B t := by
    refine (Finset.sum_le_sum fun t ht ↦
      lemma6_one_step_descent hConv hC hAsync hx₀ hℓ (hepoch t ht) hγ).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, betaMetric_add_eq_sum]
  let g : ℤ → ℝ := fun τ ↦ ‖stepXInt P epochOf γ sched x₀ τ‖ ^ 2
  let U : Finset ℤ := Finset.Ico ((k : ℤ) - (B : ℤ)) ((k + B : ℕ) : ℤ)
  have hsplit : ∀ t ∈ Finset.Ico k (k + B), betaMetric P epochOf γ sched x₀ B t =
      ∑ τ ∈ U, (if (t : ℤ) - (B : ℤ) ≤ τ ∧ τ < (t : ℤ) then g τ else 0) := fun t ht ↦ by
    rw [Finset.mem_Ico] at ht; rw [betaMetric_def, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext τ; simp only [U, Finset.mem_filter, Finset.mem_Ico]; omega)
      fun _ _ ↦ rfl
  have hdisj : Disjoint (Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ))
      (Finset.Ico (k : ℤ) ((k + B : ℕ) : ℤ)) := by
    rw [Finset.disjoint_left]; intro τ h1 h2; rw [Finset.mem_Ico] at h1 h2; omega
  have hU : U = Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ) ∪
      Finset.Ico (k : ℤ) ((k + B : ℕ) : ℤ) := by
    ext τ; simp only [U, Finset.mem_union, Finset.mem_Ico]; omega
  have hsum_beta : ∑ t ∈ Finset.Ico k (k + B), betaMetric P epochOf γ sched x₀ B t ≤
      (B : ℝ) * betaMetric P epochOf γ sched x₀ B k +
        ((B - 1 : ℕ) : ℝ) * betaMetric P epochOf γ sched x₀ B (k + B) := by
    calc ∑ t ∈ Finset.Ico k (k + B), betaMetric P epochOf γ sched x₀ B t
        = ∑ τ ∈ U, ∑ t ∈ Finset.Ico k (k + B),
            (if (t : ℤ) - (B : ℤ) ≤ τ ∧ τ < (t : ℤ) then g τ else 0) := by
          rw [Finset.sum_congr rfl hsplit, Finset.sum_comm]
      _ = (∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), ∑ t ∈ Finset.Ico k (k + B),
              (if (t : ℤ) - (B : ℤ) ≤ τ ∧ τ < (t : ℤ) then g τ else 0)) +
            (∑ τ ∈ Finset.Ico (k : ℤ) ((k + B : ℕ) : ℤ), ∑ t ∈ Finset.Ico k (k + B),
              (if (t : ℤ) - (B : ℤ) ≤ τ ∧ τ < (t : ℤ) then g τ else 0)) := by
          rw [hU, Finset.sum_union hdisj]
      _ ≤ (∑ τ ∈ Finset.Ico ((k : ℤ) - (B : ℤ)) (k : ℤ), (B : ℝ) * g τ) +
            (∑ τ ∈ Finset.Ico (k : ℤ) ((k + B : ℕ) : ℤ), ((B - 1 : ℕ) : ℝ) * g τ) := by
          refine add_le_add (Finset.sum_le_sum fun τ _ ↦ ?_) (Finset.sum_le_sum fun τ hτ ↦ ?_)
          · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
              (by rw [Nat.card_Ico]; omega)
          · rw [Finset.mem_Ico] at hτ; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hsub : (Finset.Ico k (k + B)).filter
                (fun t : ℕ ↦ (t : ℤ) - (B : ℤ) ≤ τ ∧ τ < (t : ℤ)) ⊆
                Finset.Ico (k + 1) (k + B) :=
              fun t ht ↦ by
                rw [Finset.mem_filter, Finset.mem_Ico] at ht; rw [Finset.mem_Ico]; omega
            exact_mod_cast (Finset.card_le_card hsub).trans_eq (by rw [Nat.card_Ico]; omega)
      _ = (B : ℝ) * betaMetric P epochOf γ sched x₀ B k +
            ((B - 1 : ℕ) : ℝ) * betaMetric P epochOf γ sched x₀ B (k + B) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← betaMetric_def]
          congr 2; rw [betaMetric_def]; congr 2; omega
  have hc_nn : 0 ≤ (N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2 := by
    have := (P.Lx_pos hConv hC hℓ).le; have := (P.Ly_pos hConv hC hℓ).le; positivity
  have hmul := mul_le_mul_of_nonneg_left hsum_beta hc_nn
  have hcoef1 : -(P.DAt B γ ℓ / γ ℓ) +
      ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) * ((B - 1 : ℕ) : ℝ) =
      -(P.DAtRepaired B γ ℓ / γ ℓ) := by rw [P.DAtRepaired_def]; field_simp [hγ.ne']; ring
  have hcoef2 :
      ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) * (B : ℝ) = P.EAt B ℓ := by
    rw [P.EAt_def, EConst_def]; ring
  change F (k + B) - F k ≤ _
  rw [htel]
  calc ∑ t ∈ Finset.Ico k (k + B), (F (t + 1) - F t)
      ≤ -(P.DAt B γ ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B (k + B) +
          ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) *
            ((B : ℝ) * betaMetric P epochOf γ sched x₀ B k +
              ((B - 1 : ℕ) : ℝ) * betaMetric P epochOf γ sched x₀ B (k + B)) := by linarith
    _ = (-(P.DAt B γ ℓ / γ ℓ) +
          ((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) * ((B - 1 : ℕ) : ℝ)) *
            betaMetric P epochOf γ sched x₀ B (k + B) +
          (((N : ℝ) * (P.Lx ℓ + P.Ly ℓ * (N : ℝ) * ‖P.C‖ ^ 2) / 2) * (B : ℝ)) *
            betaMetric P epochOf γ sched x₀ B k := by ring
    _ = _ := by rw [hcoef1, hcoef2]

/-- Repaired $B$-step recursion for $\alpha(k; t_\ell)$. -/
theorem alphaMetric_add_B_le {P : FeedbackProblem N nBlock mBlock} {T : ℕ} {p : ℝ}
    (hConv : P.HasConvexObjectives T p) (hC : P.HasPolyhedralConstraints)
    {sched : AsyncSchedule N} {B : ℕ} (hAsync : IsPartiallyAsynchronous sched B)
    {epochOf : ℕ → ℕ} {γ : ℕ → ℝ} {x₀ : InputSpace nBlock} (hx₀ : x₀ ∈ P.xSet)
    {ℓ k : ℕ} (hℓ : ℓ ≤ T) (hepoch : ∀ t ∈ Finset.Ico k (k + B), epochOf t = ℓ)
    (hγ : 0 < γ ℓ) :
    alphaMetric P epochOf γ sched x₀ ℓ (k + B) ≤
      alphaMetric P epochOf γ sched x₀ ℓ k -
        (P.DAtRepaired B γ ℓ / γ ℓ) * betaMetric P epochOf γ sched x₀ B (k + B) +
        P.EAt B ℓ * betaMetric P epochOf γ sched x₀ B k := by
  have h := lemma6_cost_descent_repaired hConv hC hAsync hx₀ hℓ hepoch hγ
  rw [alphaMetric_def, alphaMetric_def]; linarith

end Lemma6Descent

end Papers.arxiv_2312_00646
