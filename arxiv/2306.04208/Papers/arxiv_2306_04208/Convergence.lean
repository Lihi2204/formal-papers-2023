module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DiscreteKLRate
public import Papers.arxiv_2306_04208.Subgradient

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Global Convergence and Convergence Rates under the Kurdyka–Łojasiewicz Property

This module formalizes Theorems 3.1 and 3.2 and the Algorithm 2
convergence and rate corollaries of Chenzheng Guo and Jing Zhao
(`arXiv:2306.04208v1`).

## Main declarations & source correspondence (`ABPLM.tex`)

- Theorem 3.1 (`\label{th31}`, eqs. `(3.31)`–`(3.42)`, lines 920–1071):
  `summable_norm_sub_hat_of_isSubdiffKLFun`, `norm_sub_tiBASAP_inertial_le`,
  `summable_norm_sub_tiBASAP`, `tiBASAP_global_convergence`.
- Theorem 3.2 (`\label{th32}`, lines 1073–1089): `tiBASAP_kl_power_recurrence`,
  `tiBASAP_rate_theta_eq_one`, `tiBASAP_iterates_stationary_theta_eq_one_of_zero_extrap`,
  `tiBASAP_rate_theta_mem_Ico`, `tiBASAP_rate_theta_mem_Ioo`, `tiBASAP_convergence_rate`,
  `tiBASAP_convergence_rate_of_effDom`.
- Algorithm 2 (`\label{alg2}`, line 608): `adaptiveTiBASAP_global_convergence`,
  `adaptiveTiBASAP_rate_theta_eq_one`, `adaptiveTiBASAP_rate_theta_mem_Ico`,
  `adaptiveTiBASAP_rate_theta_mem_Ioo`.

## Formalization Notes

1. In Theorem 3.1 (line 930) and Theorem 3.2(i) (line 1077), `L(z_{k̂}) = L*` yields `z_{k+1} = ω_k`
   and `z_{k+1} ∈ crit L` for `k ≥ k̂`, while nonzero `(α_k, β_k)` can move `ω_k` along a flat
   optimal valley; `z_{k+1} = z_k` holds when `α_k = β_k = 0` eventually (see
   `README.md#formalization-notes`).
2. In Theorem 3.2(ii) (line 1082), `O(exp(-ω / ϱ))` omits the factor `k - k₀`; we prove both
   `M * exp(-(ω / ϱ) * (k - k₀))` and `Optimization.ConvergesRLinearlyTo`.
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

section ConvergenceAndRates

private lemma sum_range_sub_succ_real (u : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (u k - u (k + 1)) = u 0 - u N := by
  induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_Ico_sub_succ_real (u : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (u (k + 1) - u k) = u b - u a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a m), ih]; ring

private lemma jointPair_prevIterate {n m : ℕ} (xPrev : EuclideanSpace ℝ (Fin n))
    (yPrev : EuclideanSpace ℝ (Fin m)) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    jointPair (prevIterate xPrev x k) (prevIterate yPrev y k) =
      prevIterate (jointPair xPrev yPrev) (fun j ↦ jointPair (x j) (y j)) k := by cases k <;> simp

private lemma rpow_mul_rpow_neg {x : ℝ} (hx : 0 < x) (q : ℝ) : x ^ q * x ^ (-q) = 1 := by
  rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]

variable {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {g : EuclideanSpace ℝ (Fin m) → ℝ}
  {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
  {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {ϕ₂ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Lf Lg θ₁ θ₂ η₁ η₂ t αMax βMax : ℝ} {α β : ℕ → ℝ}
  {xPrev : EuclideanSpace ℝ (Fin n)} {yPrev : EuclideanSpace ℝ (Fin m)}
  {x xHat : ℕ → EuclideanSpace ℝ (Fin n)} {y yHat : ℕ → EuclideanSpace ℝ (Fin m)}

/-! ### Finite Trajectory Length and Global Convergence under KŁ (Theorem 3.1) -/

/-- Summability of subproblem step residuals `∑_k ‖z_{k+1} - ω_k‖ < ∞` under KŁ
(`\label{th31}`, eqs. `(3.31)`–`(3.35)`). -/
theorem summable_norm_sub_hat_of_isSubdiffKLFun
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) :
    Summable (fun k ↦ ‖jointPair (x (k + 1)) (y (k + 1)) - jointPair (xHat k) (yHat k)‖) := by
  let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
  let u := fun k ↦ realObjectiveL f Q g (z k); let s := fun k ↦ ‖z (k + 1) - ω k‖
  let ρ : ℝ := descentModulus Lf Lg θ₁ θ₂; have hρ : 0 < ρ := hA1.descentModulus_pos
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ w, objectiveL f Q g w ≠ ⊥ := objectiveL_ne_bot hQ_bot
  have hanti : Antitone u := antitone_realObjectiveL_tiBASAP hA1 htr
  obtain ⟨LStar', hu_ge', hu_lim', _⟩ := exists_common_limit_realObjectiveL_tiBASAP hA1 htr
  obtain ⟨⟨hne, hcomp, hsub_domL, LStar, hu_lim, hconst⟩, _, hdist_lim⟩ :=
    tiBASAP_clusterSet_properties hA1 hA2 htr
  have hu_ge : ∀ k, LStar ≤ u k := fun k ↦ (tendsto_nhds_unique hu_lim' hu_lim) ▸ hu_ge' k
  have hdec : ∀ k, ρ * s k ^ 2 ≤ u k - u (k + 1) := fun k ↦ by
    have hd := realObjectiveL_succ_le_sub_sq hA1 htr k
    rw [jointPair_sub] at hd; dsimp only [u, s, z, ω, ρ] at hd ⊢; linarith
  by_cases hexact : ∃ k₀ : ℕ, u k₀ = LStar
  · obtain ⟨k₀, hk₀⟩ := hexact
    have hs_zero : ∀ j : ℕ, s (j + k₀) = 0 := fun j ↦ by
      have huk := le_antisymm (hk₀ ▸ hanti (Nat.le_add_left k₀ j)) (hu_ge (j + k₀))
      have huk1 := le_antisymm (hk₀ ▸ hanti ((Nat.le_add_left k₀ j).trans (Nat.le_succ _)))
        (hu_ge (j + k₀ + 1))
      have hd := hdec (j + k₀); rw [huk, huk1, sub_self] at hd
      exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg (s (j + k₀))]) (sq_nonneg _))
    exact (summable_nat_add_iff k₀).1 (summable_zero.congr fun j ↦ (hs_zero j).symm)
  · push Not at hexact
    have hu_gt : ∀ k, LStar < u k := fun k ↦ lt_of_le_of_ne (hu_ge k) (hexact k).symm
    obtain ⟨ε, hε, η, _, φ, hdes, _, hkl_unif⟩ := uniformized_kl_property hcomp hne
      (fun w hw ↦ (hconst w hw).1)
      (fun w hw ↦ (isSubdiffKLFun_iff_forall_effDom hbotL).1 hKL w (hsub_domL hw))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
      (hu_lim (Iio_mem_nhds (lt_add_of_pos_right LStar hdes.eta_pos)))
    have hu_lt : ∀ k ≥ N₀, u k < LStar + η := fun k hk ↦ Set.mem_Iio.1 (hN₀ k hk)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (hdist_lim (Iio_mem_nhds hε)); let l : ℕ := max N₀ N₁
    obtain ⟨q, _, _, ϱ, hϱ, hsubgrad⟩ := tiBASAP_subgradient_relative_error hA1 hA2 htr
    let Δ : ℕ → ℝ := fun k ↦ φ (u k - LStar)
    have hΔ_nn : ∀ k ≥ l, 0 ≤ Δ k := fun k hk ↦
      hdes.nonneg ⟨sub_nonneg.2 (hu_ge k), by linarith [hu_lt k ((le_max_left N₀ N₁).trans hk)]⟩
    have hstep_amgm : ∀ j : ℕ, s (j + (l + 1)) ≤
        (ϱ / ρ) * (Δ (l + 1 + j) - Δ (l + 1 + (j + 1))) + (s (l + j) - s (l + (j + 1))) := by
      intro j; let k := l + j
      have hkl1 : l ≤ k + 1 := (Nat.le_add_right l j).trans (Nat.le_succ k)
      have hkN₀ : N₀ ≤ k + 1 := (le_max_left N₀ N₁).trans hkl1
      have hdom1 : z (k + 1) ∈ effDom (objectiveL f Q g) := by
        rw [effDom_objectiveL_eq hQ_bot]; exact (htr.mem_effDom hQ_bot (k + 1)).1
      have hval1 : (objectiveL f Q g (z (k + 1))).toReal ∈ Set.Ioo LStar (LStar + η) := by
        rw [← realObjectiveL_def]; exact ⟨hu_gt (k + 1), hu_lt (k + 1) hkN₀⟩
      let pk := jointPair (subgradPx q f ϕ₁ (x (k + 1)) (y (k + 1)) (xHat k) (yHat k))
        (subgradPy g ϕ₂ (y (k + 1)) (yHat k))
      have hkl_ineq := hkl_unif (z (k + 1)) (hN₁ (k + 1) ((le_max_right N₀ N₁).trans hkl1))
        (hbotL (z (k + 1))) hdom1 hval1 ⟨pk, (hsubgrad k).1⟩
      rw [← realObjectiveL_def] at hkl_ineq
      have hinf_le : Metric.infDist (0 : WithLp 2 _)
          (VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g) (z (k + 1))) ≤ ϱ * s k := by
        have hd := Metric.infDist_le_dist_of_mem (x := (0 : WithLp 2 _)) (hsubgrad k).1
        rw [dist_zero_left] at hd
        exact hd.trans (by simpa only [pk, s, z, ω, jointPair_sub] using (hsubgrad k).2)
      have hderiv_pos : 0 < deriv φ (u (k + 1) - LStar) :=
        hdes.deriv_pos ⟨sub_pos.2 (hu_gt (k + 1)), by linarith [hu_lt (k + 1) hkN₀]⟩
      have hone_le : 1 ≤ deriv φ (u (k + 1) - LStar) * (ϱ * s k) :=
        hkl_ineq.trans (mul_le_mul_of_nonneg_left hinf_le hderiv_pos.le)
      have hconc := hdes.mul_sub_le_sub (sub_nonneg.2 (hu_ge (k + 2)))
        (sub_le_sub_right (hanti (Nat.le_succ (k + 1))) LStar)
        (by linarith [hu_lt (k + 1) hkN₀]) (sub_pos.2 (hu_gt (k + 1)))
      rw [show (u (k + 1) - LStar) - (u (k + 2) - LStar) = u (k + 1) - u (k + 2) by ring] at hconc
      have hu_diff_nn : 0 ≤ u (k + 1) - u (k + 2) := sub_nonneg.2 (hanti (Nat.le_succ (k + 1)))
      have hprod_le : ρ * s (k + 1) ^ 2 ≤ (ϱ * s k) * (Δ (k + 1) - Δ (k + 2)) := by
        calc ρ * s (k + 1) ^ 2 ≤ u (k + 1) - u (k + 2) := hdec (k + 1)
          _ ≤ (u (k + 1) - u (k + 2)) * (deriv φ (u (k + 1) - LStar) * (ϱ * s k)) :=
              le_mul_of_one_le_right hu_diff_nn hone_le
          _ = (ϱ * s k) * (deriv φ (u (k + 1) - LStar) * (u (k + 1) - u (k + 2))) := by ring
          _ ≤ (ϱ * s k) * (Δ (k + 1) - Δ (k + 2)) :=
              mul_le_mul_of_nonneg_left hconc (mul_nonneg hϱ.le (norm_nonneg _))
      have hsq_le : s (k + 1) ^ 2 ≤ ((ϱ / ρ) * (Δ (k + 1) - Δ (k + 2))) * s k := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hρ]; linarith
      have ha_nn : 0 ≤ (ϱ / ρ) * (Δ (k + 1) - Δ (k + 2)) + s k := add_nonneg
        (mul_nonneg (div_pos hϱ hρ).le ((mul_nonneg hderiv_pos.le hu_diff_nn).trans hconc))
        (norm_nonneg _)
      have hs1_nn : 0 ≤ s (k + 1) := norm_nonneg _
      have hbound : s (k + 1) ≤ (ϱ / ρ) * (Δ (k + 1) - Δ (k + 2)) + (s k - s (k + 1)) := by
        nlinarith [sq_nonneg ((ϱ / ρ) * (Δ (k + 1) - Δ (k + 2)) - s k)]
      rwa [show j + (l + 1) = k + 1 by omega, show l + 1 + j = k + 1 by omega,
        show l + 1 + (j + 1) = k + 2 by omega, show l + (j + 1) = k + 1 by omega]
    have htail : Summable (fun j ↦ s (j + (l + 1))) := by
      refine summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
          (c := (ϱ / ρ) * Δ (l + 1) + s l) fun N ↦ ?_
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep_amgm j
      rw [Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_range_sub_succ_real (fun j ↦ Δ (l + 1 + j)) N,
        sum_range_sub_succ_real (fun j ↦ s (l + j)) N] at h1
      simp only [Nat.add_zero] at h1; have hsN_nn : 0 ≤ s (l + N) := norm_nonneg _
      have hmul_le : (ϱ / ρ) * (Δ (l + 1) - Δ (l + 1 + N)) ≤ (ϱ / ρ) * Δ (l + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [hΔ_nn (l + 1 + N) (by omega)]) (div_pos hϱ hρ).le
      linarith
    exact (summable_nat_add_iff (l + 1)).1 htail

/-- Two-step inertial step inequality (`\label{th31}`, eqs. `(3.37)` and `(3.39)`). -/
theorem norm_sub_tiBASAP_inertial_le
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    {k : ℕ} (hk : 1 ≤ k) :
    let z := fun j ↦ jointPair (x j) (y j); let ω := fun j ↦ jointPair (xHat j) (yHat j)
    ‖z (k + 1) - z k‖ - αMax * ‖z k - z (k - 1)‖ -
        βMax * ‖z (k - 1) - prevIterate (jointPair xPrev yPrev) z (k - 1)‖ ≤
      ‖z (k + 1) - ω k‖ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; rw [Nat.add_comm 1 j]
  let z := fun i ↦ jointPair (x i) (y i); let ω := fun i ↦ jointPair (xHat i) (yHat i)
  let zPrev := jointPair xPrev yPrev
  change ‖z (j + 2) - z (j + 1)‖ - αMax * ‖z (j + 1) - z j‖ -
      βMax * ‖z j - prevIterate zPrev z j‖ ≤ ‖z (j + 2) - ω (j + 1)‖
  have hα := htr.mem_Icc_α j; have hβ := htr.mem_Icc_β j; have hstep := htr.step_hat j
  dsimp only at hstep; split_ifs at hstep with hle <;> rcases hstep with ⟨hx, hy⟩
  · have hω_eq : ω (j + 1) = z (j + 1) + α j • (z (j + 1) - z j) +
        β j • (z j - prevIterate zPrev z j) := by
      change jointPair (xHat (j + 1)) (yHat (j + 1)) = _
      rw [hx, hy, twoStepExtrapolate_def, twoStepExtrapolate_def, jointPair_add, jointPair_add,
        jointPair_smul, jointPair_smul, jointPair_sub, jointPair_sub,
        jointPair_prevIterate xPrev yPrev x y j]
    have htri : ‖z (j + 2) - z (j + 1)‖ ≤ ‖z (j + 2) - ω (j + 1)‖ +
        ‖α j • (z (j + 1) - z j)‖ + ‖β j • (z j - prevIterate zPrev z j)‖ := by
      rw [show z (j + 2) - z (j + 1) = (z (j + 2) - ω (j + 1)) +
        α j • (z (j + 1) - z j) + β j • (z j - prevIterate zPrev z j) by rw [hω_eq]; abel]
      linarith [norm_add_le ((z (j + 2) - ω (j + 1)) + α j • (z (j + 1) - z j))
          (β j • (z j - prevIterate zPrev z j)),
        norm_add_le (z (j + 2) - ω (j + 1)) (α j • (z (j + 1) - z j))]
    rw [norm_smul, Real.norm_of_nonneg hα.1, norm_smul, Real.norm_of_nonneg hβ.1] at htri
    linarith [mul_le_mul_of_nonneg_right hα.2 (norm_nonneg (z (j + 1) - z j)),
      mul_le_mul_of_nonneg_right hβ.2 (norm_nonneg (z j - prevIterate zPrev z j))]
  · have hω_eq : ω (j + 1) = z (j + 1) := by dsimp only [ω, z]; rw [hx, hy]
    rw [hω_eq]
    linarith [mul_nonneg (hα.1.trans hα.2) (norm_nonneg (z (j + 1) - z j)),
      mul_nonneg (hβ.1.trans hβ.2) (norm_nonneg (z j - prevIterate zPrev z j))]

/-- Finite trajectory length `∑_k ‖z_{k+1} - z_k‖ < ∞` (`\label{th31}`(i), eq. `(3.42)`). -/
theorem summable_norm_sub_tiBASAP
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) :
    Summable (fun k ↦ ‖jointPair (x (k + 1)) (y (k + 1)) - jointPair (x k) (y k)‖) := by
  let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
  let d := fun k ↦ ‖z (k + 1) - z k‖; let s := fun k ↦ ‖z (k + 1) - ω k‖
  have hs2_sum : Summable (fun j ↦ s (j + 2)) :=
    (summable_nat_add_iff 2).2 (summable_norm_sub_hat_of_isSubdiffKLFun hA1 hA2 htr hKL)
  have hαMax_nn : 0 ≤ αMax := (htr.mem_Icc_α 0).1.trans (htr.mem_Icc_α 0).2
  have hβMax_nn : 0 ≤ βMax := (htr.mem_Icc_β 0).1.trans (htr.mem_Icc_β 0).2
  have hgap : 0 < 1 - αMax - βMax := by linarith [htr.sum_max_lt_one]
  let aux : ℕ → ℝ := fun j ↦ αMax * d (j + 1) + βMax * (d j + d (j + 1))
  have haux_nn : ∀ j, 0 ≤ aux j := fun j ↦ add_nonneg (mul_nonneg hαMax_nn (norm_nonneg _))
    (mul_nonneg hβMax_nn (add_nonneg (norm_nonneg _) (norm_nonneg _)))
  have hstep : ∀ j : ℕ, (1 - αMax - βMax) * d (j + 2) ≤ s (j + 2) + (aux j - aux (j + 1)) := by
    intro j
    have hinert : ‖z (j + 3) - z (j + 2)‖ - αMax * ‖z (j + 2) - z (j + 1)‖ -
        βMax * ‖z (j + 1) - prevIterate (jointPair xPrev yPrev) z (j + 1)‖ ≤ s (j + 2) :=
      norm_sub_tiBASAP_inertial_le htr (k := j + 2) (by omega)
    rw [prevIterate_succ] at hinert
    change d (j + 2) - αMax * d (j + 1) - βMax * d j ≤ s (j + 2) at hinert
    dsimp only [aux]; linarith
  refine (summable_nat_add_iff 2).1 <| summable_of_sum_range_le (fun _ ↦ norm_nonneg _)
      (c := ((∑' j, s (j + 2)) + aux 0) / (1 - αMax - βMax)) fun N ↦ ?_
  rw [le_div_iff₀ hgap, Finset.sum_mul]
  have h1 : ∑ j ∈ Finset.range N, d (j + 2) * (1 - αMax - βMax) ≤
      ∑ j ∈ Finset.range N, (s (j + 2) + (aux j - aux (j + 1))) :=
    Finset.sum_le_sum fun j _ ↦ by rw [mul_comm]; exact hstep j
  rw [Finset.sum_add_distrib, sum_range_sub_succ_real aux N] at h1
  linarith [hs2_sum.sum_le_tsum (Finset.range N) (fun _ _ ↦ norm_nonneg _), haux_nn N]

/-- Global convergence of Algorithm 1 (TiBASAP) to a critical point of `L` with finite trajectory
length under `VariationalAnalysis.IsSubdiffKLFun`. -/
theorem tiBASAP_global_convergence
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) :
    let z := fun k ↦ jointPair (x k) (y k)
    Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ zStar ∈ critSet (objectiveL f Q g), Tendsto z atTop (𝓝 zStar) := by
  let z := fun k ↦ jointPair (x k) (y k)
  have hsum : Summable (fun k ↦ ‖z (k + 1) - z k‖) := summable_norm_sub_tiBASAP hA1 hA2 htr hKL
  have hpart : Tendsto (fun N ↦ z N - z 0) atTop (𝓝 (∑' k, (z (k + 1) - z k))) :=
    (Summable.of_norm hsum).hasSum.tendsto_sum_nat.congr fun N ↦ Finset.sum_range_sub z N
  have hz_lim : Tendsto z atTop (𝓝 ((∑' k, (z (k + 1) - z k)) + z 0)) :=
    (hpart.add_const (z 0)).congr fun N ↦ sub_add_cancel (z N) (z 0)
  have hz_mem : (∑' k, (z (k + 1) - z k)) + z 0 ∈ Optimization.clusterSet z := by
    rw [Optimization.clusterSet_eq_singleton_of_tendsto hz_lim]; exact Set.mem_singleton _
  exact ⟨hsum, _, tiBASAP_clusterSet_subset_critSet hA1 hA2 htr hz_mem, hz_lim⟩

/-- Global convergence corollary for Algorithm 2 (Adaptive TiBASAP). -/
theorem adaptiveTiBASAP_global_convergence
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) :
    let z := fun k ↦ jointPair (x k) (y k)
    Summable (fun k ↦ ‖z (k + 1) - z k‖) ∧
      ∃ zStar ∈ critSet (objectiveL f Q g), Tendsto z atTop (𝓝 zStar) :=
  tiBASAP_global_convergence hA1 hA2 had.isTiBASAPTrace hKL

/-! ### Convergence Rates under Power Desingularizing Functions (Theorem 3.2) -/

private lemma tendsto_realObjectiveL_of_forall_clusterSet
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat) {LStar : ℝ}
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar) :
    Tendsto (fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k))) atTop (𝓝 LStar) ∧
      ∀ k, LStar ≤ realObjectiveL f Q g (jointPair (x k) (y k)) := by
  obtain ⟨LStar₀, hge₀, hlim₀, _⟩ := exists_common_limit_realObjectiveL_tiBASAP hA1 htr
  obtain ⟨⟨⟨z₀, hz₀⟩, _, _, LStar', hlim', hconst⟩, _, _⟩ :=
    tiBASAP_clusterSet_properties hA1 hA2 htr
  have heq1 : LStar₀ = LStar' := tendsto_nhds_unique hlim₀ hlim'
  have heq2 : LStar' = LStar := (hconst z₀ hz₀).2.symm.trans (hLStar z₀ hz₀)
  subst heq2; subst heq1; exact ⟨hlim₀, hge₀⟩

/-- Master Kurdyka–Łojasiewicz power-profile recurrence: for the Lemma 3.2
subgradient bound constant `ϱ > 0`, eventually whenever `0 < r_{k+1}`,
`r_{k+1}^{2 - 2θ} ≤ (C² ϱ² / ρ) * (r_k - r_{k+1})`. -/
theorem tiBASAP_kl_power_recurrence
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ioc 0 1)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let r := fun k ↦ realObjectiveL f Q g (jointPair (x k) (y k)) - LStar
    ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
        (jointPair (x (k + 1)) (y (k + 1))),
      ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
      ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < r (k + 1) → r (k + 1) ^ (2 - 2 * θ) ≤
        (C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂) * (r k - r (k + 1)) := by
  let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
  let r := fun k ↦ realObjectiveL f Q g (z k) - LStar
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ w, objectiveL f Q g w ≠ ⊥ := objectiveL_ne_bot hQ_bot
  obtain ⟨q, _, _, ϱ, hϱ, hsub⟩ := tiBASAP_subgradient_relative_error hA1 hA2 htr
  have hex : ∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g) (z (k + 1)),
      ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖ :=
    fun k ↦ ⟨_, (hsub k).1, (hsub k).2⟩
  obtain ⟨hlim_L, _⟩ := tendsto_realObjectiveL_of_forall_clusterSet hA1 hA2 htr hLStar
  obtain ⟨_, zStar, _, hz_lim⟩ := tiBASAP_global_convergence hA1 hA2 htr hKL
  have hzStar_mem : zStar ∈ Optimization.clusterSet z := by
    rw [Optimization.clusterSet_eq_singleton_of_tendsto hz_lim]; exact Set.mem_singleton zStar
  obtain ⟨U, hU_nhds, η, hη, hsat_pow⟩ := hφ zStar hzStar_mem
  rw [hLStar zStar hzStar_mem] at hsat_pow
  have hsat_loj := (satisfiesSubdiffKLOn_power_iff_lojasiewiczProfile hη hC hθ).1 hsat_pow
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((tendsto_add_atTop_nat 1).eventually (hz_lim hU_nhds))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 ((tendsto_add_atTop_nat 1).eventually
    (hlim_L (Iio_mem_nhds (by linarith : LStar < LStar + η))))
  refine ⟨ϱ, hϱ, hex, max N₀ N₁, fun k hk hr_pos ↦ ?_⟩
  change r (k + 1) ^ (2 - 2 * θ) ≤
    (C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂) * (r k - r (k + 1))
  have htop1 : objectiveL f Q g (z (k + 1)) ≠ ⊤ := mem_effDom_iff.1 <| by
    rw [effDom_objectiveL_eq hQ_bot]; exact (htr.mem_effDom hQ_bot (k + 1)).1
  have hval1 : (objectiveL f Q g (z (k + 1))).toReal ∈ Set.Ioo LStar (LStar + η) := by
    rw [← realObjectiveL_def]
    exact ⟨by dsimp [r] at hr_pos; linarith, Set.mem_Iio.1 (hN₁ k ((le_max_right N₀ N₁).trans hk))⟩
  obtain ⟨pk, hpk_mem, hpk_norm⟩ := hex k
  have hkl_ineq := one_le_deriv_mul_infDist_of_satisfiesSubdiffKLOn hsat_loj
    (hN₀ k ((le_max_left N₀ N₁).trans hk)) (hbotL (z (k + 1))) htop1 hval1 ⟨pk, hpk_mem⟩
  rw [show (objectiveL f Q g (z (k + 1))).toReal - LStar = r (k + 1) by rw [← realObjectiveL_def],
    TauCeti.deriv_lojasiewiczProfile (by linarith [hθ.1]) hr_pos] at hkl_ineq
  have hinf_le : Metric.infDist (0 : WithLp 2 _)
      (VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g) (z (k + 1))) ≤
      ϱ * ‖z (k + 1) - ω k‖ := by
    have hd := Metric.infDist_le_dist_of_mem (x := (0 : WithLp 2 _)) hpk_mem
    rw [dist_zero_left] at hd; exact hd.trans (by simpa only [z, ω, jointPair_sub] using hpk_norm)
  have hone_le : 1 ≤ C * r (k + 1) ^ (-(1 - θ)) * (ϱ * ‖z (k + 1) - ω k‖) :=
    hkl_ineq.trans (mul_le_mul_of_nonneg_left hinf_le
      (mul_nonneg hC.le (Real.rpow_nonneg hr_pos.le _)))
  have hrpow_le : r (k + 1) ^ (1 - θ) ≤ C * ϱ * ‖z (k + 1) - ω k‖ := by
    have hmul := le_mul_of_one_le_right (Real.rpow_nonneg hr_pos.le (1 - θ)) hone_le
    rwa [show r (k + 1) ^ (1 - θ) * (C * r (k + 1) ^ (-(1 - θ)) * (ϱ * ‖z (k + 1) - ω k‖)) =
        C * ϱ * (r (k + 1) ^ (1 - θ) * r (k + 1) ^ (-(1 - θ))) * ‖z (k + 1) - ω k‖ by ring,
      rpow_mul_rpow_neg hr_pos, mul_one] at hmul
  have hsq_rpow : (r (k + 1) ^ (1 - θ)) ^ 2 = r (k + 1) ^ (2 - 2 * θ) := by
    rw [← Real.rpow_natCast (r (k + 1) ^ (1 - θ)) 2, ← Real.rpow_mul hr_pos.le]
    congr 1; push_cast; ring
  have hρ : 0 < descentModulus Lf Lg θ₁ θ₂ := hA1.descentModulus_pos
  have hdec : descentModulus Lf Lg θ₁ θ₂ * ‖z (k + 1) - ω k‖ ^ 2 ≤ r k - r (k + 1) := by
    have hd := realObjectiveL_succ_le_sub_sq hA1 htr k
    rw [jointPair_sub] at hd; dsimp only [r, z, ω] at hd ⊢; linarith
  calc r (k + 1) ^ (2 - 2 * θ) = (r (k + 1) ^ (1 - θ)) ^ 2 := hsq_rpow.symm
    _ ≤ (C * ϱ * ‖z (k + 1) - ω k‖) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg hr_pos.le _) hrpow_le 2
    _ = (C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂) *
          (descentModulus Lf Lg θ₁ θ₂ * ‖z (k + 1) - ω k‖ ^ 2) := by field_simp [hρ.ne']
    _ ≤ (C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂) * (r k - r (k + 1)) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)

/-- Finite-step optimality of objective values and subproblem steps when `θ = 1`
(`\label{th32}`(i)): for any two-step inertial parameters with `α_max + β_max < 1`, there exists
`k₀ ∈ ℕ` such that for all `k ≥ k₀`, `L(z_k) = L*`, `z_{k+1} = ω_k`, and `z_{k+1} ∈ crit L`. -/
theorem tiBASAP_rate_theta_eq_one
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C LStar : ℝ} (hC : 0 < C)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / 1) * s ^ (1 : ℝ))) :
    let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
    ∃ k₀ : ℕ, ∀ k ≥ k₀, realObjectiveL f Q g (z k) = LStar ∧
      z (k + 1) = ω k ∧ z (k + 1) ∈ critSet (objectiveL f Q g) := by
  let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
  let r := fun k ↦ realObjectiveL f Q g (z k) - LStar
  obtain ⟨_, hu_ge⟩ := tendsto_realObjectiveL_of_forall_clusterSet hA1 hA2 htr hLStar
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ sub_nonneg.2 (hu_ge k)
  have hanti := antitone_realObjectiveL_tiBASAP hA1 htr
  have hr_anti : ∀ k, r (k + 1) ≤ r k := fun k ↦ sub_le_sub_right (hanti (Nat.le_succ k)) LStar
  obtain ⟨ϱ, hϱ, hsub, N, hrec⟩ :=
    tiBASAP_kl_power_recurrence hA1 hA2 htr hKL hC ⟨zero_lt_one, le_rfl⟩ hLStar hφ
  have hρ : 0 < descentModulus Lf Lg θ₁ θ₂ := hA1.descentModulus_pos
  let K : ℝ := C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂; have hK_pos : 0 < K := by positivity
  have hconst_step : ∀ k ≥ N, 0 < r (k + 1) → K⁻¹ ≤ r k - r (k + 1) := fun k hk hr_pos ↦ by
    have h1 : r (k + 1) ^ (2 - 2 * (1 : ℝ)) ≤ K * (r k - r (k + 1)) := hrec k hk hr_pos
    rw [show (2 : ℝ) - 2 * 1 = 0 by ring, Real.rpow_zero] at h1
    rwa [inv_le_iff_one_le_mul₀ hK_pos, mul_comm]
  obtain ⟨k₁, _, hk₁⟩ := Optimization.exists_forall_eq_zero_of_pos_imp_const_le_sub_succ
    (inv_pos.2 hK_pos) (fun k _ ↦ hr_nn (k + 1)) (fun k _ ↦ hr_anti (k + 1))
    (fun k _ ↦ hr_nn k) hconst_step
  refine ⟨k₁ + 1, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; let idx := k₁ + 1 + j
  have hr0 : r idx = 0 := by
    simpa [idx, Nat.add_assoc, Nat.add_comm 1 j] using hk₁ (k₁ + j) (Nat.le_add_right k₁ j)
  have hr1 : r (idx + 1) = 0 := by
    simpa [idx, Nat.add_assoc, Nat.add_comm 1 (j + 1)] using
      hk₁ (k₁ + (j + 1)) (Nat.le_add_right k₁ (j + 1))
  have hdec := realObjectiveL_succ_le_sub_sq hA1 htr idx
  let stepVec := jointPair (x (idx + 1) - xHat idx) (y (idx + 1) - yHat idx)
  have hnorm0 : ‖stepVec‖ = 0 := by
    have hdiff0 : realObjectiveL f Q g (z idx) - realObjectiveL f Q g (z (idx + 1)) = 0 := by
      dsimp only [r] at hr0 hr1; linarith
    change _ ≤ _ - descentModulus Lf Lg θ₁ θ₂ * ‖stepVec‖ ^ 2 at hdec
    exact sq_eq_zero_iff.1 (le_antisymm (by nlinarith [sq_nonneg ‖stepVec‖]) (sq_nonneg _))
  have hz_eq_ω : z (idx + 1) = ω idx := by
    have h0 := hnorm0; dsimp only [stepVec] at h0; rw [jointPair_sub] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 h0)
  obtain ⟨pk, hpk_mem, hpk_norm⟩ := hsub idx
  change ‖pk‖ ≤ ϱ * ‖stepVec‖ at hpk_norm; rw [hnorm0, mul_zero] at hpk_norm
  rw [norm_eq_zero.1 (le_antisymm hpk_norm (norm_nonneg pk))] at hpk_mem
  exact ⟨sub_eq_zero.1 hr0, hz_eq_ω, mem_critSet_iff.2 hpk_mem⟩

/-- Exact iterate finite termination when `θ = 1` and inertial extrapolations eventually vanish
(e.g., ASAP with `α_k = β_k = 0`, `\label{th32}`(i)). -/
theorem tiBASAP_iterates_stationary_theta_eq_one_of_zero_extrap
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C LStar : ℝ} (hC : 0 < C)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / 1) * s ^ (1 : ℝ)))
    (hzero : ∀ᶠ k in atTop, α k = 0 ∧ β k = 0) :
    let z := fun k ↦ jointPair (x k) (y k)
    ∃ k₀ : ℕ, ∀ k ≥ k₀, z (k + 1) = z k ∧ z k ∈ critSet (objectiveL f Q g) := by
  let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
  obtain ⟨N₀, hN₀⟩ := tiBASAP_rate_theta_eq_one hA1 hA2 htr hKL hC hLStar hφ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hzero
  refine ⟨max N₀ N₁ + 1, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk; let idx := max N₀ N₁ + j
  have hjN₀ : N₀ ≤ idx := le_trans (le_max_left N₀ N₁) (Nat.le_add_right _ j)
  obtain ⟨hα0, hβ0⟩ := hN₁ idx (le_trans (le_max_right N₀ N₁) (Nat.le_add_right _ j))
  have hstep := htr.step_hat idx; dsimp only at hstep
  have hω_eq_z : ω (idx + 1) = z (idx + 1) := by
    split_ifs at hstep with hle <;> rcases hstep with ⟨hx, hy⟩
    · change jointPair (xHat (idx + 1)) (yHat (idx + 1)) = jointPair (x (idx + 1)) (y (idx + 1))
      rw [hx, hy, twoStepExtrapolate_def, twoStepExtrapolate_def, hα0, hβ0]; simp
    · change jointPair (xHat (idx + 1)) (yHat (idx + 1)) = jointPair (x (idx + 1)) (y (idx + 1))
      rw [hx, hy]
  change z (max N₀ N₁ + 1 + j + 1) = z (max N₀ N₁ + 1 + j) ∧
    z (max N₀ N₁ + 1 + j) ∈ critSet (objectiveL f Q g)
  rw [show max N₀ N₁ + 1 + j = idx + 1 by dsimp [idx]; omega]
  exact ⟨((hN₀ (idx + 1) (hjN₀.trans (Nat.le_succ idx))).2.1).trans hω_eq_z, (hN₀ idx hjN₀).2.2⟩

/-- Exponential / R-linear convergence rate of `L(z_k) - L*` when `θ ∈ [1 / 2, 1)`
(`\label{th32}`(ii)). -/
theorem tiBASAP_rate_theta_mem_Ico
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ico (1 / 2) 1)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k)
    Optimization.ConvergesRLinearlyTo (fun k ↦ realObjectiveL f Q g (z k)) LStar ∧
      ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
          (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
        ∃ ω > (0 : ℝ), ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
          M * Real.exp (-(ω / ϱ) * ((k - k₀ : ℕ) : ℝ)) := by
  let z := fun k ↦ jointPair (x k) (y k); let r := fun k ↦ realObjectiveL f Q g (z k) - LStar
  obtain ⟨hlim_L, hu_ge⟩ := tendsto_realObjectiveL_of_forall_clusterSet hA1 hA2 htr hLStar
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ sub_nonneg.2 (hu_ge k)
  have hr_lim : Tendsto r atTop (𝓝 0) := by simpa [r] using hlim_L.sub_const LStar
  obtain ⟨ϱ, hϱ, hsub, N₀, hrec⟩ := tiBASAP_kl_power_recurrence hA1 hA2 htr hKL hC
    ⟨by linarith [hθ.1], hθ.2.le⟩ hLStar hφ
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
    ((tendsto_add_atTop_nat 1).eventually (hr_lim (Iic_mem_nhds zero_lt_one)))
  let k₀ : ℕ := max N₀ N₁; have hρ : 0 < descentModulus Lf Lg θ₁ θ₂ := hA1.descentModulus_pos
  let K : ℝ := C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂; have hK_pos : 0 < K := by positivity
  let β₀ : ℝ := K⁻¹; have hβ₀_pos : 0 < β₀ := inv_pos.2 hK_pos
  have hq_step : ∀ k ≥ k₀, r (k + 1) ≤ (1 + β₀)⁻¹ * r k := fun k hk ↦ by
    rcases eq_or_lt_of_le (hr_nn (k + 1)) with hr0 | hr_pos
    · rw [← hr0]; exact mul_nonneg (inv_nonneg.2 (by linarith)) (hr_nn k)
    · have hr1_le1 : r (k + 1) ≤ 1 := Set.mem_Iic.1 (hN₁ k ((le_max_right N₀ N₁).trans hk))
      have hexp_le : 2 - 2 * θ ≤ 1 := by linarith [hθ.1]
      have hrpow_ge : r (k + 1) ≤ r (k + 1) ^ (2 - 2 * θ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr_pos hr1_le1 hexp_le
      have h2 : β₀ * r (k + 1) ≤ r k - r (k + 1) :=
        (inv_mul_le_iff₀ hK_pos).2 (hrpow_ge.trans (hrec k ((le_max_left N₀ N₁).trans hk) hr_pos))
      rw [inv_mul_eq_div, le_div_iff₀ (by linarith : 0 < 1 + β₀)]; linarith
  have hpow_le : ∀ j : ℕ, r (k₀ + j) ≤ ((1 + β₀)⁻¹) ^ j * r k₀ := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      calc r (k₀ + (j + 1)) = r (k₀ + j + 1) := by rw [Nat.add_assoc]
        _ ≤ (1 + β₀)⁻¹ * r (k₀ + j) := hq_step (k₀ + j) (Nat.le_add_right k₀ j)
        _ ≤ (1 + β₀)⁻¹ * (((1 + β₀)⁻¹) ^ j * r k₀) :=
            mul_le_mul_of_nonneg_left ih (inv_nonneg.2 (by linarith))
        _ = ((1 + β₀)⁻¹) ^ (j + 1) * r k₀ := by rw [pow_succ']; ring
  let q : ℝ := (1 + β₀)⁻¹; have hq_pos : 0 < q := inv_pos.2 (by linarith)
  have hrlin : Optimization.ConvergesRLinearlyTo (fun k ↦ realObjectiveL f Q g (z k)) LStar := by
    refine Optimization.convergesRLinearlyTo_of_eventually_le hq_pos
      (inv_lt_one_of_one_lt₀ (by linarith)) (C := (r k₀ + 1) / q ^ k₀) ?_
    filter_upwards [eventually_ge_atTop k₀] with k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Real.dist_eq, abs_of_nonneg (hr_nn (k₀ + j))]
    have hqk0 : 0 < q ^ k₀ := pow_pos hq_pos k₀
    calc r (k₀ + j) ≤ q ^ j * r k₀ := hpow_le j
      _ ≤ q ^ j * (r k₀ + 1) := mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hq_pos.le j)
      _ = ((r k₀ + 1) / q ^ k₀) * q ^ (k₀ + j) := by rw [pow_add]; field_simp [hqk0.ne']
  let γ : ℝ := β₀ / (1 + β₀); have hγ_pos : 0 < γ := div_pos hβ₀_pos (by linarith)
  have hq_le_exp : ∀ j : ℕ, q ^ j ≤ Real.exp (-γ * (j : ℝ)) := by
    have hstep_exp : q ≤ Real.exp (-γ) := by
      rw [show q = -γ + 1 by dsimp only [q, γ]; field_simp [(by linarith : (1 + β₀ : ℝ) ≠ 0)]; ring]
      exact Real.add_one_le_exp (-γ)
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      calc q ^ (j + 1) = q ^ j * q := pow_succ q j
        _ ≤ Real.exp (-γ * (j : ℝ)) * Real.exp (-γ) :=
            mul_le_mul ih hstep_exp hq_pos.le (Real.exp_pos _).le
        _ = Real.exp (-γ * ((j + 1 : ℕ) : ℝ)) := by rw [← Real.exp_add]; congr 1; push_cast; ring
  let M : ℝ := r k₀ + 1; have hM_pos : 0 < M := by linarith [hr_nn k₀]
  refine ⟨hrlin, ϱ, hϱ, hsub, ϱ * γ, mul_pos hϱ hγ_pos, M, hM_pos, k₀, fun k hk ↦ ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk.le
  change r (k₀ + j) ≤ M * Real.exp (-(ϱ * γ / ϱ) * ((k₀ + j - k₀ : ℕ) : ℝ))
  rw [Nat.add_sub_cancel_left k₀ j, mul_div_cancel_left₀ γ hϱ.ne']
  calc r (k₀ + j) ≤ q ^ j * r k₀ := hpow_le j
    _ ≤ q ^ j * M := mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) (pow_nonneg hq_pos.le j)
    _ ≤ Real.exp (-γ * (j : ℝ)) * M := mul_le_mul_of_nonneg_right (hq_le_exp j) hM_pos.le
    _ = M * Real.exp (-γ * (j : ℝ)) := mul_comm _ _

/-- Sublinear polynomial convergence rate `O(((k - k₀) / ϱ) ^ (-1 / (1 - 2θ)))` of `L(z_k) - L*`
when `θ ∈ (0, 1 / 2)` (`\label{th32}`(iii)). -/
theorem tiBASAP_rate_theta_mem_Ioo
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ioo 0 (1 / 2))
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k)
    ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
        (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
      ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
        M * (((k - k₀ : ℕ) : ℝ) / ϱ) ^ (-1 / (1 - 2 * θ)) := by
  let z := fun k ↦ jointPair (x k) (y k); let r := fun k ↦ realObjectiveL f Q g (z k) - LStar
  obtain ⟨_, hu_ge⟩ := tendsto_realObjectiveL_of_forall_clusterSet hA1 hA2 htr hLStar
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ sub_nonneg.2 (hu_ge k)
  have hanti_L := antitone_realObjectiveL_tiBASAP hA1 htr
  have hr_anti : Antitone r := fun i j hij ↦ sub_le_sub_right (hanti_L hij) LStar
  obtain ⟨ϱ, hϱ, hsub, k₀, hrec⟩ :=
    tiBASAP_kl_power_recurrence hA1 hA2 htr hKL hC ⟨hθ.1, by linarith [hθ.2]⟩ hLStar hφ
  refine ⟨ϱ, hϱ, hsub, ?_⟩
  let p : ℝ := 1 - 2 * θ; have hp_pos : 0 < p := by dsimp [p]; linarith [hθ.2]
  have h1p_pos : 0 < 1 + p := by linarith
  rcases eq_or_lt_of_le (hr_nn k₀) with hrk0_zero | hrk0_pos
  · exact ⟨1, zero_lt_one, k₀, fun k hk ↦ ((hr_anti hk.le).trans_eq hrk0_zero.symm).trans
      (mul_nonneg zero_le_one (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hϱ.le) _))⟩
  · have hρ : 0 < descentModulus Lf Lg θ₁ θ₂ := hA1.descentModulus_pos
    let K : ℝ := C ^ 2 * ϱ ^ 2 / descentModulus Lf Lg θ₁ θ₂; have hK_pos : 0 < K := by positivity
    let β₀ : ℝ := K⁻¹; have hβ₀_pos : 0 < β₀ := inv_pos.2 hK_pos
    let q : ℝ := (2 : ℝ) ^ (p / (1 + p))
    have hq_gt1 : 1 < q := Real.one_lt_rpow one_lt_two (div_pos hp_pos h1p_pos)
    let c₀ : ℝ := min (p * β₀ / 2) ((q - 1) * r k₀ ^ (-p))
    have hc₀_pos : 0 < c₀ := lt_min (by positivity)
      (mul_pos (sub_pos.2 hq_gt1) (Real.rpow_pos_of_pos hrk0_pos (-p)))
    have hstep_inv : ∀ idx ≥ k₀, 0 < r (idx + 1) → c₀ ≤ r (idx + 1) ^ (-p) - r idx ^ (-p) := by
      intro idx hidx hb_pos
      let a := r idx; let b := r (idx + 1)
      have hba : b ≤ a := hr_anti (Nat.le_succ idx); have ha_pos : 0 < a := hb_pos.trans_le hba
      have hrec_n : b ^ (2 - 2 * θ) ≤ K * (a - b) := hrec idx hidx hb_pos
      rw [show 2 - 2 * θ = 1 + p by dsimp [p]; ring] at hrec_n
      have hβ_le : β₀ * b ^ (1 + p) ≤ a - b := (inv_mul_le_iff₀ hK_pos).2 hrec_n
      have hba_lt : b < a := by linarith [mul_pos hβ₀_pos (Real.rpow_pos_of_pos hb_pos (1 + p))]
      by_cases hcase : a ^ (1 + p) ≤ 2 * b ^ (1 + p)
      · have hcont : ContinuousOn (fun s : ℝ ↦ -s ^ (-p)) (Set.Icc b a) :=
          fun s hs ↦ (Real.continuousAt_rpow_const s (-p)
            (Or.inl (hb_pos.trans_le hs.1).ne')).neg.continuousWithinAt
        have hderiv : ∀ s ∈ Set.Ioo b a,
            HasDerivAt (fun w : ℝ ↦ -w ^ (-p)) (p * s ^ (-(1 + p))) s := fun s hs ↦ by
          convert (Real.hasDerivAt_rpow_const (x := s) (p := -p)
            (Or.inl (hb_pos.trans hs.1).ne')).neg using 1
          rw [neg_mul_eq_neg_mul, neg_neg, show -p - 1 = -(1 + p) by ring]
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ ↦ -s ^ (-p))
          (fun s ↦ p * s ^ (-(1 + p))) hba_lt hcont hderiv
        have hc_pos : 0 < c := hb_pos.trans hc_mem.1; have hdiff_pos : 0 < a - b := sub_pos.2 hba_lt
        have hmvt : b ^ (-p) - a ^ (-p) = p * c ^ (-(1 + p)) * (a - b) := by
          rw [eq_div_iff hdiff_pos.ne'] at hc_eq; linarith
        have hc_pow : a ^ (-(1 + p)) ≤ c ^ (-(1 + p)) := by
          rw [Real.rpow_neg ha_pos.le, Real.rpow_neg hc_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hc_pos (1 + p))
            (Real.rpow_le_rpow hc_pos.le hc_mem.2.le h1p_pos.le)
        have ha_le_diff : (β₀ / 2) * a ^ (1 + p) ≤ a - b := by
          calc (β₀ / 2) * a ^ (1 + p)
              ≤ (β₀ / 2) * (2 * b ^ (1 + p)) := mul_le_mul_of_nonneg_left hcase (by positivity)
            _ = β₀ * b ^ (1 + p) := by ring
            _ ≤ a - b := hβ_le
        have hcancel : p * a ^ (-(1 + p)) * ((β₀ / 2) * a ^ (1 + p)) = p * β₀ / 2 := by
          rw [show p * a ^ (-(1 + p)) * ((β₀ / 2) * a ^ (1 + p)) =
              (p * β₀ / 2) * (a ^ (1 + p) * a ^ (-(1 + p))) by ring,
            rpow_mul_rpow_neg ha_pos, mul_one]
        rw [hmvt]
        calc c₀ ≤ p * β₀ / 2 := min_le_left _ _
          _ = p * a ^ (-(1 + p)) * ((β₀ / 2) * a ^ (1 + p)) := hcancel.symm
          _ ≤ p * a ^ (-(1 + p)) * (a - b) :=
              mul_le_mul_of_nonneg_left ha_le_diff
                (mul_nonneg hp_pos.le (Real.rpow_nonneg ha_pos.le _))
          _ ≤ p * c ^ (-(1 + p)) * (a - b) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_pow hp_pos.le) hdiff_pos.le
      · push Not at hcase
        have hrpow_q : q * b ^ p ≤ a ^ p := by
          have h1 := Real.rpow_le_rpow (by positivity) hcase.le (div_pos hp_pos h1p_pos).le
          rwa [Real.mul_rpow zero_le_two (Real.rpow_nonneg hb_pos.le _),
            ← Real.rpow_mul hb_pos.le, mul_div_cancel₀ _ h1p_pos.ne',
            ← Real.rpow_mul ha_pos.le, mul_div_cancel₀ _ h1p_pos.ne'] at h1
        have hinv_q : q * a ^ (-p) ≤ b ^ (-p) := by
          have hmul := mul_le_mul_of_nonneg_right hrpow_q
            (mul_nonneg (Real.rpow_nonneg ha_pos.le (-p)) (Real.rpow_nonneg hb_pos.le (-p)))
          have hlhs : q * b ^ p * (a ^ (-p) * b ^ (-p)) = q * a ^ (-p) := by
            rw [show q * b ^ p * (a ^ (-p) * b ^ (-p)) = q * a ^ (-p) * (b ^ p * b ^ (-p)) by ring,
              rpow_mul_rpow_neg hb_pos, mul_one]
          have hrhs : a ^ p * (a ^ (-p) * b ^ (-p)) = b ^ (-p) := by
            rw [← mul_assoc, rpow_mul_rpow_neg ha_pos, one_mul]
          rwa [hlhs, hrhs] at hmul
        have hark0_inv : r k₀ ^ (-p) ≤ a ^ (-p) := by
          rw [Real.rpow_neg hrk0_pos.le, Real.rpow_neg ha_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos p)
            (Real.rpow_le_rpow ha_pos.le (hr_anti hidx) hp_pos.le)
        calc c₀ ≤ (q - 1) * r k₀ ^ (-p) := min_le_right _ _
          _ ≤ (q - 1) * a ^ (-p) := mul_le_mul_of_nonneg_left hark0_inv (sub_pos.2 hq_gt1).le
          _ ≤ b ^ (-p) - a ^ (-p) := by linarith
    let M : ℝ := (c₀ * ϱ) ^ (-1 / p); have hM_pos : 0 < M := Real.rpow_pos_of_pos (by positivity) _
    refine ⟨M, hM_pos, k₀, fun k hk ↦ ?_⟩
    change r k ≤ M * (((k - k₀ : ℕ) : ℝ) / ϱ) ^ (-1 / p)
    have hdiv_pos : 0 < ((k - k₀ : ℕ) : ℝ) / ϱ := div_pos (Nat.cast_pos.2 (Nat.sub_pos_of_lt hk)) hϱ
    rcases eq_or_lt_of_le (hr_nn k) with hrk0 | hrk_pos
    · rw [← hrk0]; exact mul_nonneg hM_pos.le (Real.rpow_nonneg hdiv_pos.le _)
    · have hsum : ((k - k₀ : ℕ) : ℝ) * c₀ ≤ r k ^ (-p) - r k₀ ^ (-p) := by
        have h1 : ∑ _idx ∈ Finset.Ico k₀ k, c₀ ≤
            ∑ idx ∈ Finset.Ico k₀ k, (r (idx + 1) ^ (-p) - r idx ^ (-p)) :=
          Finset.sum_le_sum fun idx hidx ↦ hstep_inv idx (Finset.mem_Ico.1 hidx).1
            (hrk_pos.trans_le (hr_anti (Finset.mem_Ico.1 hidx).2))
        rwa [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          sum_Ico_sub_succ_real (fun idx ↦ r idx ^ (-p)) hk.le] at h1
      have hlower : (c₀ * ϱ) * (((k - k₀ : ℕ) : ℝ) / ϱ) ≤ r k ^ (-p) := by
        have heq : (c₀ * ϱ) * (((k - k₀ : ℕ) : ℝ) / ϱ) = ((k - k₀ : ℕ) : ℝ) * c₀ := by
          field_simp [hϱ.ne']
        linarith [Real.rpow_pos_of_pos hrk0_pos (-p)]
      have hprod_pos : 0 < (c₀ * ϱ) * (((k - k₀ : ℕ) : ℝ) / ϱ) := by positivity
      have hinv_le : r k ^ p ≤ ((c₀ * ϱ) * (((k - k₀ : ℕ) : ℝ) / ϱ))⁻¹ := by
        rw [Real.rpow_neg hrk_pos.le] at hlower
        exact (le_inv_comm₀ (Real.rpow_pos_of_pos hrk_pos p) hprod_pos).2 hlower
      have hrpow_le := Real.rpow_le_rpow (Real.rpow_pos_of_pos hrk_pos p).le hinv_le
        (one_div_pos.2 hp_pos).le
      rwa [← Real.rpow_mul hrk_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one,
        ← Real.rpow_neg_one, ← Real.rpow_mul hprod_pos.le,
        show (-1 : ℝ) * (1 / p) = -1 / p by ring,
        Real.mul_rpow (mul_pos hc₀_pos hϱ).le hdiv_pos.le] at hrpow_le

/-- Complete Kurdyka–Łojasiewicz convergence-rate trichotomy for Algorithm 1. -/
theorem tiBASAP_convergence_rate
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ioc 0 1)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
    (θ = 1 → ∃ k₀ : ℕ, ∀ k ≥ k₀, realObjectiveL f Q g (z k) = LStar ∧
      z (k + 1) = ω k ∧ z (k + 1) ∈ critSet (objectiveL f Q g)) ∧
    (θ ∈ Set.Ico (1 / 2) 1 →
      Optimization.ConvergesRLinearlyTo (fun k ↦ realObjectiveL f Q g (z k)) LStar ∧
        ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
            (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
          ∃ ω₀ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
            M * Real.exp (-(ω₀ / ϱ) * ((k - k₀ : ℕ) : ℝ))) ∧
    (θ ∈ Set.Ioo 0 (1 / 2) →
      ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
          (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
        ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
          M * (((k - k₀ : ℕ) : ℝ) / ϱ) ^ (-1 / (1 - 2 * θ))) := by
  refine ⟨fun h1 ↦ ?_, fun hIco ↦ tiBASAP_rate_theta_mem_Ico hA1 hA2 htr hKL hC hIco hLStar hφ,
    fun hIoo ↦ tiBASAP_rate_theta_mem_Ioo hA1 hA2 htr hKL hC hIoo hLStar hφ⟩
  subst h1; exact tiBASAP_rate_theta_eq_one hA1 hA2 htr hKL hC hLStar hφ

/-- Convenience wrapper for `tiBASAP_convergence_rate` when the power KŁ profile holds at every
point of `effDom Q` (automatically implying `VariationalAnalysis.IsSubdiffKLFun`). -/
theorem tiBASAP_convergence_rate_of_effDom
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (htr : IsTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev α β αMax βMax x y xHat yHat)
    {C θ LStar : ℝ} (hC : 0 < C) (hθ : θ ∈ Set.Ioc 0 1)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ effDom Q, ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ),
      VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
    (θ = 1 → ∃ k₀ : ℕ, ∀ k ≥ k₀, realObjectiveL f Q g (z k) = LStar ∧
      z (k + 1) = ω k ∧ z (k + 1) ∈ critSet (objectiveL f Q g)) ∧
    (θ ∈ Set.Ico (1 / 2) 1 →
      Optimization.ConvergesRLinearlyTo (fun k ↦ realObjectiveL f Q g (z k)) LStar ∧
        ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
            (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
          ∃ ω₀ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
            M * Real.exp (-(ω₀ / ϱ) * ((k - k₀ : ℕ) : ℝ))) ∧
    (θ ∈ Set.Ioo 0 (1 / 2) →
      ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
          (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
        ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
          M * (((k - k₀ : ℕ) : ℝ) / ϱ) ^ (-1 / (1 - 2 * θ))) := by
  have hQ_bot : ∀ w, Q w ≠ ⊥ := (isProper_iff_nonempty_effDom.1 hA1.proper_Q).1
  have hbotL : ∀ w, objectiveL f Q g w ≠ ⊥ := objectiveL_ne_bot hQ_bot
  have hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g) := by
    rw [isSubdiffKLFun_iff_forall_effDom hbotL]; intro w hw
    obtain ⟨U, hU, η, _, hsat⟩ := hφ w (by rwa [← effDom_objectiveL_eq hQ_bot])
    rw [realObjectiveL_def] at hsat
    exact VariationalAnalysis.hasLocalSubdiffKLAt_iff.2
      ⟨hbotL w, mem_effDom_iff.1 hw, U, hU, η, _, hsat⟩
  have hsub_Q : Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)) ⊆ effDom Q := by
    rw [← effDom_objectiveL_eq hQ_bot]; exact (tiBASAP_clusterSet_properties hA1 hA2 htr).1.2.2.1
  exact tiBASAP_convergence_rate hA1 hA2 htr hKL hC hθ hLStar fun w hw ↦ hφ w (hsub_Q hw)

/-! ### Algorithm 2 (Adaptive TiBASAP) Convergence Rate Corollaries -/

/-- Finite-step optimality for Algorithm 2 when `θ = 1` (`\label{alg2}`, `\label{th32}`(i)). -/
theorem adaptiveTiBASAP_rate_theta_eq_one
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C LStar : ℝ} (hC : 0 < C)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / 1) * s ^ (1 : ℝ))) :
    let z := fun k ↦ jointPair (x k) (y k); let ω := fun k ↦ jointPair (xHat k) (yHat k)
    ∃ k₀ : ℕ, ∀ k ≥ k₀, realObjectiveL f Q g (z k) = LStar ∧
      z (k + 1) = ω k ∧ z (k + 1) ∈ critSet (objectiveL f Q g) :=
  tiBASAP_rate_theta_eq_one hA1 hA2 had.isTiBASAPTrace hKL hC hLStar hφ

/-- R-linear rate for Algorithm 2 when `θ ∈ [1 / 2, 1)` (`\label{alg2}`, `\label{th32}`(ii)). -/
theorem adaptiveTiBASAP_rate_theta_mem_Ico
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ico (1 / 2) 1)
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k)
    Optimization.ConvergesRLinearlyTo (fun k ↦ realObjectiveL f Q g (z k)) LStar ∧
      ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
          (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
        ∃ ω > (0 : ℝ), ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
          M * Real.exp (-(ω / ϱ) * ((k - k₀ : ℕ) : ℝ)) :=
  tiBASAP_rate_theta_mem_Ico hA1 hA2 had.isTiBASAPTrace hKL hC hθ hLStar hφ

/-- Polynomial rate for Algorithm 2 when `θ ∈ (0, 1 / 2)` (`\label{alg2}`, `\label{th32}`(iii)). -/
theorem adaptiveTiBASAP_rate_theta_mem_Ioo
    (hA1 : IsBregmanSplitting f Q g ϕ₁ ϕ₂ Lf Lg θ₁ θ₂ η₁ η₂) (hA2 : IsRegularCoupledSplitting f Q g)
    (had : IsAdaptiveTiBASAPTrace f Q g ϕ₁ ϕ₂ xPrev yPrev t αMax βMax α β x y xHat yHat)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (objectiveL f Q g)) {C θ LStar : ℝ}
    (hC : 0 < C) (hθ : θ ∈ Set.Ioo 0 (1 / 2))
    (hLStar : ∀ zHat ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      realObjectiveL f Q g zHat = LStar)
    (hφ : ∀ zStar ∈ Optimization.clusterSet (fun k ↦ jointPair (x k) (y k)),
      ∃ U ∈ 𝓝 zStar, ∃ η > (0 : ℝ), VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL f Q g) U
        (realObjectiveL f Q g zStar) η (fun s ↦ (C / θ) * s ^ θ)) :
    let z := fun k ↦ jointPair (x k) (y k)
    ∃ ϱ > (0 : ℝ), (∀ k : ℕ, ∃ p ∈ VariationalAnalysis.innerLimitingSubdiff (objectiveL f Q g)
        (z (k + 1)), ‖p‖ ≤ ϱ * ‖jointPair (x (k + 1) - xHat k) (y (k + 1) - yHat k)‖) ∧
      ∃ M > (0 : ℝ), ∃ k₀ : ℕ, ∀ k > k₀, realObjectiveL f Q g (z k) - LStar ≤
        M * (((k - k₀ : ℕ) : ℝ) / ϱ) ^ (-1 / (1 - 2 * θ)) :=
  tiBASAP_rate_theta_mem_Ioo hA1 hA2 had.isTiBASAPTrace hKL hC hθ hLStar hφ
end ConvergenceAndRates
end Papers.arxiv_2306_04208
