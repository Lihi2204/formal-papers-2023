module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.Defs

import Papers.arxiv_2311_06849.Preliminaries
import Papers.arxiv_2311_06849.AsymptoticTriple
import Papers.arxiv_2311_06849.FourthOrderStability
import Papers.arxiv_2311_06849.RemainderEstimates
import Papers.arxiv_2311_06849.LayerResiduals
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Main Analytic Regularity and Asymptotic Expansion Theorem (Theorem 7)

This module proves Theorem 7 (`\label{thm:main}`) of Constantinou and Xenophontos, establishing
the full asymptotic decomposition $u = u_M^S + \tilde{u}_M^{BL} + \hat{u}_M^{BL} + r_M$ with
analytic derivative bounds on the smooth outer expansion $u_M^S$, boundary-layer derivative and
exponential decay bounds on $\tilde{u}_M^{BL}$ and $\hat{u}_M^{BL}$, and uniform exponential
smallness of the remainder $r_M$ in both boundary norms and the balanced energy norm, together
with a concrete non-vacuity witness.

## Main declarations

- `thm_main`: Theorem 7 (`\label{thm:main}`).
- `thm_main_nonvacuous`: combined non-vacuity witness with $\alpha \equiv 1$, $\beta \equiv 0$,
  $f \equiv 1$ and the full `thm_main` conclusion.

## Source correspondence

- `thm_main`: Section 3.3, Theorem 7 (`\label{thm:main}`).
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff NNReal Topology
open Filter MeasureTheory Set

public section

/-! ### Operator Linearity and Geometric Series Helpers -/

private lemma fourthOrderOp_add {ε : ℝ} {α β f g : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 4 f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 4 g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    FourthOrderOp ε α β (fun t ↦ f t + g t) x =
      FourthOrderOp ε α β f x + FourthOrderOp ε α β g x := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hnb : s ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [fourthOrderOp_def, fourthOrderOp_def, fourthOrderOp_def]
  have h4 : iteratedDeriv 4 (fun t ↦ f t + g t) x = iteratedDeriv 4 f x + iteratedDeriv 4 g x :=
    iteratedDeriv_add (hf.contDiffAt hnb) (hg.contDiffAt hnb)
  have hderiv_nhds : (fun t ↦ α t * deriv (fun r ↦ f r + g r) t) =ᶠ[𝓝 x]
      (fun t ↦ α t * deriv f t + α t * deriv g t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hnb_t : s ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdf : DifferentiableAt ℝ f t :=
      ((hf.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
    have hdg : DifferentiableAt ℝ g t :=
      ((hg.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
    change α t * deriv (f + g) t = _
    rw [deriv_add hdf hdg]; ring
  have hα_at : DifferentiableAt ℝ α x :=
    ((hα.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt hnb
  have hdf'_at : DifferentiableAt ℝ (deriv f) x := by
    have heq : deriv f =ᶠ[𝓝 x] derivWithin f s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
    exact (hf.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4) hs x
      (Ioo_subset_Icc_self hx)).differentiableAt hnb
  have hdg'_at : DifferentiableAt ℝ (deriv g) x := by
    have heq : deriv g =ᶠ[𝓝 x] derivWithin g s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
    exact (hg.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4) hs x
      (Ioo_subset_Icc_self hx)).differentiableAt hnb
  rw [h4, hderiv_nhds.deriv_eq,
    deriv_fun_add (hα_at.fun_mul hdf'_at) (hα_at.fun_mul hdg'_at)]
  ring

private lemma fourthOrderOp_sub {ε : ℝ} {α β f g : ℝ → ℝ}
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1))
    (hf : ContDiffOn ℝ 4 f (Icc (0 : ℝ) 1)) (hg : ContDiffOn ℝ 4 g (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    FourthOrderOp ε α β (fun t ↦ f t - g t) x =
      FourthOrderOp ε α β f x - FourthOrderOp ε α β g x := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hnb : s ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  rw [fourthOrderOp_def, fourthOrderOp_def, fourthOrderOp_def]
  have h4 : iteratedDeriv 4 (fun t ↦ f t - g t) x = iteratedDeriv 4 f x - iteratedDeriv 4 g x :=
    iteratedDeriv_sub (hf.contDiffAt hnb) (hg.contDiffAt hnb)
  have hderiv_nhds : (fun t ↦ α t * deriv (fun r ↦ f r - g r) t) =ᶠ[𝓝 x]
      (fun t ↦ α t * deriv f t - α t * deriv g t) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have hnb_t : s ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hdf : DifferentiableAt ℝ f t :=
      ((hf.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
    have hdg : DifferentiableAt ℝ g t :=
      ((hg.differentiableOn (by norm_num)) t (Ioo_subset_Icc_self ht)).differentiableAt hnb_t
    change α t * deriv (f - g) t = _
    rw [deriv_sub hdf hdg]; ring
  have hα_at : DifferentiableAt ℝ α x :=
    ((hα.differentiableOn (by simp)) x (Ioo_subset_Icc_self hx)).differentiableAt hnb
  have hdf'_at : DifferentiableAt ℝ (deriv f) x := by
    have heq : deriv f =ᶠ[𝓝 x] derivWithin f s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
    exact (hf.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4) hs x
      (Ioo_subset_Icc_self hx)).differentiableAt hnb
  have hdg'_at : DifferentiableAt ℝ (deriv g) x := by
    have heq : deriv g =ᶠ[𝓝 x] derivWithin g s :=
      Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦
        (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
    rw [heq.differentiableAt_iff, ← iteratedDerivWithin_one]
    exact (hg.differentiableOn_iteratedDerivWithin (by norm_num : (1 : ℕ∞ω) < 4) hs x
      (Ioo_subset_Icc_self hx)).differentiableAt hnb
  rw [h4, hderiv_nhds.deriv_eq,
    deriv_fun_sub (hα_at.fun_mul hdf'_at) (hα_at.fun_mul hdg'_at)]
  ring

private lemma geom_Icc_one_half_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (N : ℕ) :
    ∑ j ∈ Finset.Icc 1 N, r ^ (j - 1) ≤ 2 := by
  have hsum_eq : ∑ j ∈ Finset.Icc 1 N, r ^ (j - 1) = ∑ j ∈ Finset.range N, r ^ j := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Finset.sum_range_succ, ← ih, hIcc, Finset.sum_insert (by simp), Nat.add_sub_cancel,
        add_comm]
  rw [hsum_eq]
  exact geom_sum_half_pow_le hr0 hr1 N

private lemma one_div_exp_one_le_half : 1 / Real.exp 1 ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-! ### Smooth and Boundary-Layer Expansion Bounds -/

private lemma smoothExpansion_bounds {U : ℕ → ℝ → ℝ} {a γstar C₀ K₀ ε : ℝ} {M : ℕ}
    (ha : 1 < a) (hγstar : 1 < γstar) (hC₀ : 0 < C₀) (hK₀ : 0 < K₀) (hε : 0 < ε)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hU_cd : ∀ j : ℕ, ContDiffOn ℝ ⊤ (U j) (Icc (0 : ℝ) 1))
    (hUw : ∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
      C₀ * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
        K₀ ^ n * (n.factorial : ℝ))
    (n : ℕ) :
    supNormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
        2 * C₀ * K₀ ^ n * (n.factorial : ℝ) ∧
      supNormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
        2 * C₀ * K₀ ^ n * (n.factorial : ℝ) ∧
      l2NormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
        2 * C₀ * K₀ ^ n * (n.factorial : ℝ) ∧
      l2NormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
        2 * C₀ * K₀ ^ n * (n.factorial : ℝ) := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let S : ℝ → ℝ := smoothExpansion U M ε
  have hS_eq : S = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
    funext fun t ↦ smoothExpansion_def U M ε t
  have hS_cd : ContDiffOn ℝ ⊤ S s := by
    rw [hS_eq]; exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_cd j)
  have hr_geom : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / 2 :=
    hM_cond.trans one_div_exp_one_le_half
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγ_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hsup_within : supNormI (iteratedDerivWithin n S s) ≤
      2 * C₀ * K₀ ^ n * (n.factorial : ℝ) := by
    refine supNormI_le (by positivity) fun x hx ↦ ?_
    have hsum_d : iteratedDerivWithin n S s x =
        ∑ j ∈ Finset.range (M + 1), ε ^ j * iteratedDerivWithin n (U j) s x := by
      rw [hS_eq, iteratedDerivWithin_fun_sum hx hs fun j _ ↦
        (contDiffOn_const.mul (hU_cd j)).contDiffWithinAt hx |>.of_le le_top]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      exact iteratedDerivWithin_const_smul hx hs (ε ^ j)
        ((hU_cd j).contDiffWithinAt hx |>.of_le le_top)
    rw [hsum_d]
    calc |∑ j ∈ Finset.range (M + 1), ε ^ j * iteratedDerivWithin n (U j) s x|
        ≤ ∑ j ∈ Finset.range (M + 1), |ε ^ j * iteratedDerivWithin n (U j) s x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (M + 1),
            C₀ * K₀ ^ n * (n.factorial : ℝ) *
              (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ j := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : (j : ℝ) ≤ (M : ℝ) + 1 := by
            exact_mod_cast (by have := Finset.mem_range.mp hj; omega : j ≤ M + 1)
          have hUj_cont : ContinuousOn (iteratedDerivWithin n (U j) s) s :=
            (hU_cd j).continuousOn_iteratedDerivWithin (by simp) hs
          have h1 := (abs_le_supNormI hUj_cont hx).trans (hUw j n)
          rw [mul_div_assoc] at h1
          have hpow_fac : (j : ℝ) ^ (2 * j) / (j.factorial : ℝ) ≤
              (Real.exp 1) ^ j * ((M : ℝ) + 1) ^ j := by
            rw [two_mul, pow_add, mul_div_right_comm]
            have hexp := pow_div_factorial_le_exp j
            rw [show Real.exp (j : ℝ) = (Real.exp 1) ^ j by rw [← Real.exp_nat_mul, mul_one]]
              at hexp
            exact mul_le_mul hexp (pow_le_pow_left₀ (by positivity) hj_le j)
              (by positivity) (by positivity)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le j)]
          calc ε ^ j * |iteratedDerivWithin n (U j) s x|
              ≤ ε ^ j * (C₀ * γstar ^ j *
                  (a ^ (2 * j) * ((j : ℝ) ^ (2 * j) / (j.factorial : ℝ))) *
                  K₀ ^ n * (n.factorial : ℝ)) := by gcongr
            _ ≤ ε ^ j * (C₀ * γstar ^ j *
                  ((a ^ 2) ^ j * ((Real.exp 1) ^ j * ((M : ℝ) + 1) ^ j)) *
                  K₀ ^ n * (n.factorial : ℝ)) := by
                rw [← pow_mul a 2 j]; gcongr
            _ = C₀ * K₀ ^ n * (n.factorial : ℝ) *
                  (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ j := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = C₀ * K₀ ^ n * (n.factorial : ℝ) *
            ∑ j ∈ Finset.range (M + 1), (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ j := by
          rw [← Finset.mul_sum]
      _ ≤ C₀ * K₀ ^ n * (n.factorial : ℝ) * 2 := by
          gcongr; exact geom_sum_half_pow_le (by positivity) hr_geom (M + 1)
      _ = 2 * C₀ * K₀ ^ n * (n.factorial : ℝ) := by ring
  have hsup_glob : supNormI (iteratedDeriv n S) ≤ 2 * C₀ * K₀ ^ n * (n.factorial : ℝ) :=
    (supNormI_iteratedDeriv_le_within hS_cd n).trans hsup_within
  have hS_cont : ContinuousOn (iteratedDerivWithin n S s) s :=
    hS_cd.continuousOn_iteratedDerivWithin (by simp) hs
  have hl2_within : l2NormI (iteratedDerivWithin n S s) ≤ 2 * C₀ * K₀ ^ n * (n.factorial : ℝ) :=
    (l2NormI_le_supNormI hS_cont).trans hsup_within
  have hl2_eq : l2NormI (iteratedDeriv n S) = l2NormI (iteratedDerivWithin n S s) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by rw [ae_iff]; simp
    rw [l2NormI_def, l2NormI_def]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with x hx1 hxI
    rw [uIoc_of_le zero_le_one] at hxI
    rw [(iteratedDeriv_eqOn_Ioo_and_abs_le hS_cd n).1 ⟨hxI.1, lt_of_le_of_ne hxI.2 hx1⟩]
  exact ⟨hsup_within, hsup_glob, hl2_within, hl2_eq ▸ hl2_within⟩

private lemma leftLayerExpansion_bounds {Utilde : ℕ → ℂ → ℂ}
    {a γstar Cbl_L Kbl_L κL b₀ ε : ℝ} {M : ℕ}
    (hUt_diff : ∀ j : ℕ, Differentiable ℂ (Utilde j))
    (hUt0 : ∀ z : ℂ, Utilde 0 z = 0)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0)
    (hCbl : 0 < Cbl_L) (hKbl : 0 < Kbl_L) (ha : 1 < a) (hγstar : 1 < γstar)
    (hb₀_le : b₀ ≤ κL / 2) (hε : 0 < ε)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hUt_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Utilde j) (x : ℂ)‖ ≤
        Cbl_L * Kbl_L ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κL / 2) * x))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
        2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
          Real.exp (-b₀ * x / ε) ∧
      |iteratedDerivWithin n (leftLayerExpansion Utilde M ε) (Icc 0 1) x| ≤
        2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
          Real.exp (-b₀ * x / ε) := by
  have hv_cd : ContDiff ℝ ⊤ (leftLayerExpansion Utilde M ε) :=
    leftLayerExpansion_contDiff hUt_diff M ε
  have hwithin_eq : iteratedDerivWithin n (leftLayerExpansion Utilde M ε) (Icc 0 1) x =
      iteratedDeriv n (leftLayerExpansion Utilde M ε) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hv_cd.contDiffAt.of_le le_top) hx
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγ_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hr_geom : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / 2 :=
    hM_cond.trans one_div_exp_one_le_half
  have hxe : 0 ≤ x / ε := div_nonneg hx.1 hε.le
  have hexp_le : Real.exp (-(κL / 2) * (x / ε)) ≤ Real.exp (-b₀ * x / ε) :=
    Real.exp_le_exp.mpr (by rw [show -b₀ * x / ε = -b₀ * (x / ε) by ring]; nlinarith)
  have hglob : |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
      2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
        Real.exp (-b₀ * x / ε) := by
    rw [leftLayerExpansion_iteratedDeriv hUt_diff hUt0 hreal M ε n x]
    calc |∑ j ∈ Finset.Icc 1 (M + 1),
            ε ^ j * (1 / ε) ^ n * (iteratedDeriv n (Utilde j) ((x / ε : ℝ) : ℂ)).re|
        ≤ ∑ j ∈ Finset.Icc 1 (M + 1),
            |ε ^ j * (1 / ε) ^ n * (iteratedDeriv n (Utilde j) ((x / ε : ℝ) : ℂ)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (M + 1),
            Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
              Real.exp (-b₀ * x / ε) *
              (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hj_le : (j : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have heps_j : ε ^ j = ε * ε ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have hbase_j : (a ^ 2 * Real.exp 1 * γstar) ^ j =
              (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have hpow_j : (j : ℝ) ^ (j - 1) ≤ ((M : ℝ) + 1) ^ (j - 1) :=
            pow_le_pow_left₀ (by positivity) hj_le (j - 1)
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le j),
            abs_of_nonneg (pow_nonneg (by positivity) n)]
          calc ε ^ j * (1 / ε) ^ n * |(iteratedDeriv n (Utilde j) ((x / ε : ℝ) : ℂ)).re|
              ≤ ε ^ j * (1 / ε) ^ n * ‖iteratedDeriv n (Utilde j) ((x / ε : ℝ) : ℂ)‖ :=
                mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
            _ ≤ (ε * ε ^ (j - 1)) * (1 / ε) ^ n *
                  (Cbl_L * Kbl_L ^ n *
                    ((a ^ 2 * Real.exp 1 * γstar) *
                      (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1)) *
                    ((M : ℝ) + 1) ^ (j - 1) * Real.exp (-b₀ * x / ε)) := by
                rw [heps_j]
                refine mul_le_mul_of_nonneg_left
                  ((hUt_der_bd j hj1 n (x / ε) hxe).trans ?_) (by positivity)
                rw [hbase_j]; gcongr
            _ = Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
                  Real.exp (-b₀ * x / ε) *
                  (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * x / ε) *
            ∑ j ∈ Finset.Icc 1 (M + 1),
              (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * x / ε) * 2 := by
          gcongr; exact geom_Icc_one_half_le (by positivity) hr_geom (M + 1)
      _ = 2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) * Kbl_L ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * x / ε) := by ring
  exact ⟨hglob, hwithin_eq ▸ hglob⟩

private lemma rightLayerExpansion_bounds {Uhat : ℕ → ℂ → ℂ}
    {a γstar Cbl_R Kbl_R κR b₀ ε : ℝ} {M : ℕ}
    (hUh_diff : ∀ j : ℕ, Differentiable ℂ (Uhat j))
    (hUh0 : ∀ z : ℂ, Uhat 0 z = 0)
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Uhat j (x : ℂ)).im = 0)
    (hCbl : 0 < Cbl_R) (hKbl : 0 < Kbl_R) (ha : 1 < a) (hγstar : 1 < γstar)
    (hb₀_le : b₀ ≤ κR / 2) (hε : 0 < ε)
    (hM_cond : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hUh_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Uhat j) (x : ℂ)‖ ≤
        Cbl_R * Kbl_R ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κR / 2) * x))
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
        2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
          Real.exp (-b₀ * (1 - x) / ε) ∧
      |iteratedDerivWithin n (rightLayerExpansion Uhat M ε) (Icc 0 1) x| ≤
        2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
          Real.exp (-b₀ * (1 - x) / ε) := by
  have hv_cd : ContDiff ℝ ⊤ (rightLayerExpansion Uhat M ε) :=
    rightLayerExpansion_contDiff hUh_diff M ε
  have hwithin_eq : iteratedDerivWithin n (rightLayerExpansion Uhat M ε) (Icc 0 1) x =
      iteratedDeriv n (rightLayerExpansion Uhat M ε) x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hv_cd.contDiffAt.of_le le_top) hx
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγ_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  have hr_geom : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / 2 :=
    hM_cond.trans one_div_exp_one_le_half
  have hxe : 0 ≤ (1 - x) / ε := div_nonneg (sub_nonneg.mpr hx.2) hε.le
  have hexp_le : Real.exp (-(κR / 2) * ((1 - x) / ε)) ≤ Real.exp (-b₀ * (1 - x) / ε) :=
    Real.exp_le_exp.mpr
      (by rw [show -b₀ * (1 - x) / ε = -b₀ * ((1 - x) / ε) by ring]; nlinarith)
  have habs_inv : |(-1 / ε) ^ n| = (1 / ε) ^ n := by
    rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos hε]
  have hglob : |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
      2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
        Real.exp (-b₀ * (1 - x) / ε) := by
    rw [rightLayerExpansion_iteratedDeriv hUh_diff hUh0 hreal M ε n x]
    calc |∑ j ∈ Finset.Icc 1 (M + 1),
            ε ^ j * (-1 / ε) ^ n * (iteratedDeriv n (Uhat j) (((1 - x) / ε : ℝ) : ℂ)).re|
        ≤ ∑ j ∈ Finset.Icc 1 (M + 1),
            |ε ^ j * (-1 / ε) ^ n * (iteratedDeriv n (Uhat j) (((1 - x) / ε : ℝ) : ℂ)).re| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc 1 (M + 1),
            Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
              Real.exp (-b₀ * (1 - x) / ε) *
              (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 := (Finset.mem_Icc.mp hj).1
          have hj_le : (j : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast (Finset.mem_Icc.mp hj).2
          have heps_j : ε ^ j = ε * ε ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have hbase_j : (a ^ 2 * Real.exp 1 * γstar) ^ j =
              (a ^ 2 * Real.exp 1 * γstar) * (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hj1]
          have hpow_j : (j : ℝ) ^ (j - 1) ≤ ((M : ℝ) + 1) ^ (j - 1) :=
            pow_le_pow_left₀ (by positivity) hj_le (j - 1)
          rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hε.le j), habs_inv]
          calc ε ^ j * (1 / ε) ^ n * |(iteratedDeriv n (Uhat j) (((1 - x) / ε : ℝ) : ℂ)).re|
              ≤ ε ^ j * (1 / ε) ^ n * ‖iteratedDeriv n (Uhat j) (((1 - x) / ε : ℝ) : ℂ)‖ :=
                mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
            _ ≤ (ε * ε ^ (j - 1)) * (1 / ε) ^ n *
                  (Cbl_R * Kbl_R ^ n *
                    ((a ^ 2 * Real.exp 1 * γstar) *
                      (a ^ 2 * Real.exp 1 * γstar) ^ (j - 1)) *
                    ((M : ℝ) + 1) ^ (j - 1) * Real.exp (-b₀ * (1 - x) / ε)) := by
                rw [heps_j]
                refine mul_le_mul_of_nonneg_left
                  ((hUh_der_bd j hj1 n ((1 - x) / ε) hxe).trans ?_) (by positivity)
                rw [hbase_j]; gcongr
            _ = Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
                  Real.exp (-b₀ * (1 - x) / ε) *
                  (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
                rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
      _ = Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * (1 - x) / ε) *
            ∑ j ∈ Finset.Icc 1 (M + 1),
              (a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)) ^ (j - 1) := by
          rw [← Finset.mul_sum]
      _ ≤ Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * (1 - x) / ε) * 2 := by
          gcongr; exact geom_Icc_one_half_le (by positivity) hr_geom (M + 1)
      _ = 2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) * Kbl_R ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * (1 - x) / ε) := by ring
  exact ⟨hglob, hwithin_eq ▸ hglob⟩

/-! ### Remainder Estimate Assembly -/

private lemma remainder_full_bound {α β f : ℝ → ℝ}
    {Cα γα Cβ γβ a γstar C₀ K₀ Cbl_L Kbl_L Cbl_R Kbl_R C_stab : ℝ}
    {U : ℕ → ℝ → ℝ} {Utilde Uhat : ℕ → ℂ → ℂ} {ε σ : ℝ} {M : ℕ}
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (ha : 1 < a) (hγstar : 1 < γstar) (hC₀ : 0 < C₀) (hK₀ : 0 < K₀)
    (hCbl_L : 0 < Cbl_L) (hKbl_L : 0 < Kbl_L) (hCbl_R : 0 < Cbl_R) (hKbl_R : 0 < Kbl_R)
    (hα0 : 0 < α 0) (hα1 : 0 < α 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM_ge : 1 ≤ M)
    (hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1)
    (hM_cond2_L :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * Real.sqrt (α 0)) ≤ 1 / Real.exp 1)
    (hM_cond2_R :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * Real.sqrt (α 1)) ≤ 1 / Real.exp 1)
    (hσ_M_half : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε))
    (hσ_L : Real.exp (-(Real.sqrt (α 0) / 2) * (1 / ε)) ≤ Real.exp (-σ / ε))
    (hσ_R : Real.exp (-(Real.sqrt (α 1) / 2) * (1 / ε)) ≤ Real.exp (-σ / ε))
    (htriple : IsAsymptoticTriple α β f U Utilde Uhat)
    (hUw : ∀ j n : ℕ, supNormI (iteratedDerivWithin n (U j) (Icc 0 1)) ≤
      C₀ * γstar ^ j * (a ^ (2 * j) * (j : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
        K₀ ^ n * (n.factorial : ℝ))
    (hUt0_bd : ‖Utilde (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
      (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) * Real.exp (-Real.sqrt (α 0) * (0 : ℂ).re))
    (hUh0_bd : ‖Uhat (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
      (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) * Real.exp (-Real.sqrt (α 1) * (0 : ℂ).re))
    (hreal : ∀ j : ℕ, ∀ x : ℝ, (Utilde j (x : ℂ)).im = 0 ∧ (Uhat j (x : ℂ)).im = 0)
    (hUt_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Utilde j) (x : ℂ)‖ ≤
        Cbl_L * Kbl_L ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 0) / 2) * x))
    (hUh_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Uhat j) (x : ℂ)‖ ≤
        Cbl_R * Kbl_R ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(Real.sqrt (α 1) / 2) * x))
    (hstab : ∀ (ε : ℝ) (r : ℝ → ℝ) (η_b η_g : ℝ),
      0 < ε → ε ≤ 1 → 0 ≤ η_b → 0 ≤ η_g →
      ContDiffOn ℝ 4 r (Icc (0 : ℝ) 1) →
      boundarySupNorm r + boundarySupNorm (derivWithin r (Icc (0 : ℝ) 1)) ≤ η_b →
      (∀ x ∈ Ioo (0 : ℝ) 1, |FourthOrderOp ε α β r x| ≤ η_g) →
      l2NormI r + ε * l2NormI (derivWithin r (Icc (0 : ℝ) 1)) ≤ C_stab * (η_b + η_g))
    {u : ℝ → ℝ} (hu : IsModelBVPSolution ε α β f u) :
    let r := remainderExpansion u U Utilde Uhat M ε
    let C_bdry := 2 * C₀ * γstar + 4 * a ^ 2 * Real.exp 1 * γstar *
      (Cbl_L * (1 + Kbl_L) + Cbl_R * (1 + Kbl_R))
    let C_out := 24 * (1 + Real.exp 1) * C₀ * K₀ ^ 4
    let C_inL := 216 * Real.exp (1 / 2) * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) *
      (Kbl_L ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * Real.sqrt (α 0))) +
        Kbl_L * Cα * max γα γβ + Real.exp 1 * Cβ)
    let C_inR := 216 * Real.exp (1 / 2) * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) *
      (Kbl_R ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * Real.sqrt (α 1))) +
        Kbl_R * Cα * max γα γβ + Real.exp 1 * Cβ)
    boundarySupNorm r + boundarySupNorm (derivWithin r (Icc (0 : ℝ) 1)) +
        l2NormI r + ε * l2NormI (derivWithin r (Icc (0 : ℝ) 1)) ≤
      (C_bdry + C_stab * (C_bdry + C_out + C_inL + C_inR)) * Real.exp (-σ / ε) := by
  intro r C_bdry C_out C_inL C_inR
  have hσ_M : Real.exp (-(M : ℝ)) ≤ Real.exp (-σ / ε) :=
    (Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (M : ℝ) from Nat.cast_nonneg M])).trans
      hσ_M_half
  have hbdry := remainder_boundary_bound ha hγstar hC₀ hCbl_L hKbl_L hCbl_R hKbl_R
    hα0 hα1 hε hε1 hM_cond1 hσ_M hσ_L hσ_R htriple hreal hUt0_bd hUh0_bd hUt_der_bd
    hUh_der_bd hu
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨hU_cd, hUt_diff, hUh_diff, _⟩
  rcases (isModelBVPSolution_iff ε α β f u).mp hu with ⟨hu_cd, _⟩
  have hS_cd : ContDiffOn ℝ ⊤ (smoothExpansion U M ε) (Icc (0 : ℝ) 1) := by
    have heq : smoothExpansion U M ε = fun t ↦ ∑ j ∈ Finset.range (M + 1), ε ^ j * U j t :=
      funext fun t ↦ smoothExpansion_def U M ε t
    rw [heq]; exact ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hU_cd j)
  have hL_cd : ContDiffOn ℝ 4 (leftLayerExpansion Utilde M ε) (Icc (0 : ℝ) 1) :=
    (leftLayerExpansion_contDiff hUt_diff M ε).contDiffOn.of_le (by simp)
  have hR_cd : ContDiffOn ℝ 4 (rightLayerExpansion Uhat M ε) (Icc (0 : ℝ) 1) :=
    (rightLayerExpansion_contDiff hUh_diff M ε).contDiffOn.of_le (by simp)
  have hw_cd : ContDiffOn ℝ 4 (fun t ↦ u t - smoothExpansion U M ε t) (Icc (0 : ℝ) 1) :=
    hu_cd.sub (hS_cd.of_le (by simp))
  have hr_eq : r = fun t ↦
      (u t - smoothExpansion U M ε t) -
        (leftLayerExpansion Utilde M ε t + rightLayerExpansion Uhat M ε t) := by
    ext t; dsimp [r]; rw [remainderExpansion_def]; ring
  have hr_cd : ContDiffOn ℝ 4 r (Icc (0 : ℝ) 1) := by
    rw [hr_eq]; exact hw_cd.sub (hL_cd.add hR_cd)
  have hint : ∀ x ∈ Ioo (0 : ℝ) 1,
      |FourthOrderOp ε α β r x| ≤ (C_out + C_inL + C_inR) * Real.exp (-σ / ε) := by
    intro x hx
    have hsplit : FourthOrderOp ε α β r x =
        FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x -
          (FourthOrderOp ε α β (leftLayerExpansion Utilde M ε) x +
            FourthOrderOp ε α β (rightLayerExpansion Uhat M ε) x) := by
      rw [hr_eq, fourthOrderOp_sub hα.contDiffOn hw_cd (hL_cd.add hR_cd) hx,
        fourthOrderOp_add hα.contDiffOn hL_cd hR_cd hx]
    have h1 := outer_residual_bound hα ha hγstar hC₀ hK₀ hε hε1 hM_ge hM_cond1 hσ_M htriple
      hUw hu hx
    have h2 := leftLayer_residual_bound hα hβ hCα hγα hCβ hγβ ha hγstar hCbl_L hKbl_L hα0
      hε hε1 hM_ge hM_cond1 hM_cond2_L hσ_M_half htriple (fun j x ↦ (hreal j x).1)
      hUt_der_bd hx
    have h3 := rightLayer_residual_bound hα hβ hCα hγα hCβ hγβ ha hγstar hCbl_R hKbl_R hα1
      hε hε1 hM_ge hM_cond1 hM_cond2_R hσ_M_half htriple (fun j x ↦ (hreal j x).2)
      hUh_der_bd hx
    rw [hsplit]
    calc |FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x -
            (FourthOrderOp ε α β (leftLayerExpansion Utilde M ε) x +
              FourthOrderOp ε α β (rightLayerExpansion Uhat M ε) x)|
        ≤ |FourthOrderOp ε α β (fun t ↦ u t - smoothExpansion U M ε t) x| +
            (|FourthOrderOp ε α β (leftLayerExpansion Utilde M ε) x| +
              |FourthOrderOp ε α β (rightLayerExpansion Uhat M ε) x|) :=
          (abs_sub _ _).trans (add_le_add le_rfl (abs_add_le _ _))
      _ ≤ C_out * Real.exp (-σ / ε) +
            (C_inL * Real.exp (-σ / ε) + C_inR * Real.exp (-σ / ε)) :=
          add_le_add h1 (add_le_add h2 h3)
      _ = (C_out + C_inL + C_inR) * Real.exp (-σ / ε) := by ring
  have hstab_r := hstab ε r (C_bdry * Real.exp (-σ / ε))
    ((C_out + C_inL + C_inR) * Real.exp (-σ / ε)) hε hε1 (by dsimp [C_bdry]; positivity)
    (by dsimp [C_out, C_inL, C_inR]; positivity) hr_cd hbdry hint
  have hsum_alg : C_bdry * Real.exp (-σ / ε) +
      C_stab * (C_bdry * Real.exp (-σ / ε) + (C_out + C_inL + C_inR) * Real.exp (-σ / ε)) =
      (C_bdry + C_stab * (C_bdry + C_out + C_inL + C_inR)) * Real.exp (-σ / ε) := by ring
  linarith

/-! ### Main Theorem (`\label{thm:main}`) and Non-Vacuity -/

/-- Main analytic regularity and asymptotic expansion theorem for the singularly perturbed
fourth-order reaction-diffusion boundary value problem on $[0, 1]$. For sufficiently small
$\varepsilon \in (0, \varepsilon_0]$, choosing the truncation order $M \ge 1$ depending only on
$\varepsilon$, every classical solution $u$ decomposes as
$u = u_M^S + \tilde{u}_M^{BL} + \hat{u}_M^{BL} + r_M$ with analytic derivative estimates on the
smooth part $u_M^S$, boundary-layer derivative and exponential decay estimates on
$\tilde{u}_M^{BL}$ and $\hat{u}_M^{BL}$, and uniform exponential smallness of the remainder
$r_M$. -/
theorem thm_main {α β f : ℝ → ℝ} {Cα γα Cβ γβ Cf γf : ℝ}
    (hdata : IsModelBVPData α β f Cα γα Cβ γβ Cf γf) :
    ∃ (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ)
      (C K Ktilde Khat K_rem b₀ ε₀ σ : ℝ),
      1 < C ∧ 1 < K ∧ 0 < Ktilde ∧ 0 < Khat ∧ 0 < K_rem ∧ 0 < b₀ ∧ 0 < ε₀ ∧ 0 < σ ∧
      b₀ = min (Real.sqrt (α 0) / 2) (Real.sqrt (α 1) / 2) ∧
      IsAsymptoticTriple α β f U Utilde Uhat ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ M : ℕ, 1 ≤ M ∧
          (∀ n : ℕ,
            supNormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
              C * K ^ n * (n.factorial : ℝ) ∧
            supNormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
              C * K ^ n * (n.factorial : ℝ) ∧
            l2NormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
              C * K ^ n * (n.factorial : ℝ) ∧
            l2NormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
              C * K ^ n * (n.factorial : ℝ)) ∧
          (∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
            |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
              C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) ∧
            |iteratedDerivWithin n (leftLayerExpansion Utilde M ε) (Icc 0 1) x| ≤
              C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) ∧
            |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
              C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) ∧
            |iteratedDerivWithin n (rightLayerExpansion Uhat M ε) (Icc 0 1) x| ≤
              C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) ∧
            |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| +
              |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
              C * (max Ktilde Khat) ^ n * ε * (1 / ε) ^ n *
                Real.exp (-b₀ * distBoundaryI x / ε)) ∧
          ∀ u : ℝ → ℝ, IsModelBVPSolution ε α β f u →
            (u = fun x ↦ smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
              rightLayerExpansion Uhat M ε x + remainderExpansion u U Utilde Uhat M ε x) ∧
            boundarySupNorm (remainderExpansion u U Utilde Uhat M ε) +
              boundarySupNorm (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) +
              l2NormI (remainderExpansion u U Utilde Uhat M ε) +
              ε * l2NormI (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) ≤
              K_rem * Real.exp (-σ / ε) ∧
            l2NormI (remainderExpansion u U Utilde Uhat M ε) +
              ε * l2NormI (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) ≤
              K_rem * Real.exp (-σ / ε) := by
  obtain ⟨hCα, hγα, hCβ, hγβ, _, _, hα, hβ, _, ⟨αmin, hαmin, hα_lb⟩, hβ_lb⟩ :=
    (isModelBVPData_iff α β f Cα γα Cβ γβ Cf γf).mp hdata
  have hα0 : 0 < α 0 := lt_of_lt_of_le hαmin (hα_lb 0 (left_mem_Icc.mpr zero_le_one))
  have hα1 : 0 < α 1 := lt_of_lt_of_le hαmin (hα_lb 1 (right_mem_Icc.mpr zero_le_one))
  obtain ⟨U, Utilde, Uhat, a, γstar, C₀, K₀, ha, hγstar, hC₀, hK₀, ha_κL, ha_κR,
    htriple, hUw, _, hUt, hUh, hreal⟩ := exists_asymptoticTriple_regularity hdata
  have htr := (isAsymptoticTriple_iff α β f U Utilde Uhat).mp htriple
  rcases htr with ⟨hU_cd, hUt_diff, hUh_diff, _, _, _, hUt0, hUh0, _⟩
  obtain ⟨C_stab, hC_stab, hstab⟩ :=
    fourthOrder_stability hCα hγα hCβ hγβ hα hβ hαmin hα_lb hβ_lb
  have hC₀_pos : 0 < C₀ := lt_trans zero_lt_one hC₀
  have hK₀_pos : 0 < K₀ := lt_trans zero_lt_one hK₀
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hγstar_pos : 0 < γstar := lt_trans zero_lt_one hγstar
  let κL : ℝ := Real.sqrt (α 0)
  let κR : ℝ := Real.sqrt (α 1)
  have hκL_pos : 0 < κL := Real.sqrt_pos.mpr hα0
  have hκR_pos : 0 < κR := Real.sqrt_pos.mpr hα1
  let κmin : ℝ := min κL κR
  have hκmin_pos : 0 < κmin := lt_min hκL_pos hκR_pos
  let b₀ : ℝ := κmin / 2
  have hb₀_pos : 0 < b₀ := by dsimp [b₀]; positivity
  have hb₀_eq : b₀ = min (Real.sqrt (α 0) / 2) (Real.sqrt (α 1) / 2) := by
    dsimp [b₀, κmin, κL, κR]
    rcases le_total (Real.sqrt (α 0)) (Real.sqrt (α 1)) with h | h
    · rw [min_eq_left h, min_eq_left (by linarith)]
    · rw [min_eq_right h, min_eq_right (by linarith)]
  have hb₀_L : b₀ ≤ κL / 2 := by
    dsimp [b₀, κmin]; exact div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  have hb₀_R : b₀ ≤ κR / 2 := by
    dsimp [b₀, κmin]; exact div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  let Ktilde : ℝ := κL * Real.exp (1 + 2 / (a * κL))
  let Khat : ℝ := κR * Real.exp (1 + 2 / (a * κR))
  let Cbl_L : ℝ := C₀ * Real.exp (1 + 2 / (a * κL)) / (a ^ 2 * Real.exp 1)
  let Cbl_R : ℝ := C₀ * Real.exp (1 + 2 / (a * κR)) / (a ^ 2 * Real.exp 1)
  have hKtilde_pos : 0 < Ktilde := by dsimp [Ktilde]; positivity
  have hKhat_pos : 0 < Khat := by dsimp [Khat]; positivity
  have hCbl_L : 0 < Cbl_L := by dsimp [Cbl_L]; positivity
  have hCbl_R : 0 < Cbl_R := by dsimp [Cbl_R]; positivity
  let C_blL' : ℝ := 2 * Cbl_L * (a ^ 2 * Real.exp 1 * γstar)
  let C_blR' : ℝ := 2 * Cbl_R * (a ^ 2 * Real.exp 1 * γstar)
  let C : ℝ := max (2 * C₀) (2 * max C_blL' C_blR')
  have hC_gt1 : 1 < C := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hC_smooth : 2 * C₀ ≤ C := le_max_left _ _
  have hC_blL : C_blL' ≤ C / 2 := by
    have := (le_max_left C_blL' C_blR').trans (show max C_blL' C_blR' ≤ C / 2 by
      linarith [le_max_right (2 * C₀) (2 * max C_blL' C_blR')])
    exact this
  have hC_blR : C_blR' ≤ C / 2 := by
    have := (le_max_right C_blL' C_blR').trans (show max C_blL' C_blR' ≤ C / 2 by
      linarith [le_max_right (2 * C₀) (2 * max C_blL' C_blR')])
    exact this
  let C_bdry : ℝ := 2 * C₀ * γstar + 4 * a ^ 2 * Real.exp 1 * γstar *
    (Cbl_L * (1 + Ktilde) + Cbl_R * (1 + Khat))
  let C_out : ℝ := 24 * (1 + Real.exp 1) * C₀ * K₀ ^ 4
  let C_inL : ℝ := 216 * Real.exp (1 / 2) * Cbl_L * (a ^ 2 * Real.exp 1 * γstar) *
    (Ktilde ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * κL)) +
      Ktilde * Cα * max γα γβ + Real.exp 1 * Cβ)
  let C_inR : ℝ := 216 * Real.exp (1 / 2) * Cbl_R * (a ^ 2 * Real.exp 1 * γstar) *
    (Khat ^ 2 * Cα * (4 * max γα γβ / (Real.exp 1 * κR)) +
      Khat * Cα * max γα γβ + Real.exp 1 * Cβ)
  let K_rem : ℝ := C_bdry + C_stab * (C_bdry + C_out + C_inL + C_inR)
  have hC_bdry_pos : 0 < C_bdry := by dsimp [C_bdry]; positivity
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  have hC_inL_pos : 0 < C_inL := by dsimp [C_inL]; positivity
  have hC_inR_pos : 0 < C_inR := by dsimp [C_inR]; positivity
  have hK_rem_pos : 0 < K_rem := by dsimp only [K_rem]; positivity
  have hγab_pos : 0 < max γα γβ := lt_of_lt_of_le hγα (le_max_left _ _)
  let q₀ : ℝ := min (1 / (a ^ 2 * γstar * (Real.exp 1) ^ 2))
    (κmin / (4 * max γα γβ * (Real.exp 1) ^ 2))
  have hq₀_pos : 0 < q₀ := lt_min (by positivity) (by positivity)
  let ε₀ : ℝ := min 1 (q₀ / 2)
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (by positivity)
  let σ : ℝ := min (q₀ / 6) (κmin / 2)
  have hσ_pos : 0 < σ := lt_min (by positivity) (by positivity)
  have hUt_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Utilde j) (x : ℂ)‖ ≤
        Cbl_L * Ktilde ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κL / 2) * x) := fun j hj n x hx ↦
    cor_BLn_single hj hC₀_pos hγstar_pos ha hα0 ha_κL (hUt_diff j) (hUt j hj) n hx
  have hUh_der_bd : ∀ j : ℕ, 1 ≤ j → ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x →
      ‖iteratedDeriv n (Uhat j) (x : ℂ)‖ ≤
        Cbl_R * Khat ^ n * (a ^ 2 * Real.exp 1 * γstar) ^ j * (j : ℝ) ^ (j - 1) *
          Real.exp (-(κR / 2) * x) := fun j hj n x hx ↦
    cor_BLn_single hj hC₀_pos hγstar_pos ha hα1 ha_κR (hUh_diff j) (hUh j hj) n hx
  refine ⟨U, Utilde, Uhat, C, K₀, Ktilde, Khat, K_rem, b₀, ε₀, σ,
    hC_gt1, hK₀, hKtilde_pos, hKhat_pos, hK_rem_pos, hb₀_pos, hε₀_pos, hσ_pos, hb₀_eq, htriple,
    ?_⟩
  intro ε hε hε_le
  have hε1 : ε ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_q : ε ≤ q₀ / 2 := hε_le.trans (min_le_right _ _)
  let M : ℕ := Nat.floor (q₀ / ε) - 1
  have h2_le : 2 ≤ Nat.floor (q₀ / ε) := Nat.le_floor (by
    rw [Nat.cast_ofNat, le_div_iff₀ hε]; linarith)
  have hM_ge : 1 ≤ M := by dsimp [M]; omega
  have hM_succ : M + 1 = Nat.floor (q₀ / ε) := by dsimp [M]; omega
  have hM_ub : (M : ℝ) + 1 ≤ q₀ / ε := by
    have hfl : ((M + 1 : ℕ) : ℝ) ≤ q₀ / ε := hM_succ ▸ Nat.floor_le (by positivity)
    push_cast at hfl; exact hfl
  have hM_lb : q₀ / (3 * ε) ≤ (M : ℝ) := by
    have hfl : q₀ / ε < ((Nat.floor (q₀ / ε) : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hM_succ] at hfl
    push_cast at hfl
    have hM1_r : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
    rw [div_le_iff₀ (by positivity)]
    have hdiv : q₀ ≤ ((M : ℝ) + 2) * ε := (div_lt_iff₀ hε).mp (by linarith) |>.le
    exact hdiv.trans
      ((mul_le_mul_of_nonneg_right (show (M : ℝ) + 2 ≤ 3 * (M : ℝ) by linarith) hε.le).trans_eq
        (by ring))
  have hM_cond1 : a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1) ≤ 1 / Real.exp 1 := by
    have hq_1 : q₀ ≤ 1 / (a ^ 2 * γstar * (Real.exp 1) ^ 2) := min_le_left _ _
    have hεM : ε * ((M : ℝ) + 1) ≤ 1 / (a ^ 2 * γstar * (Real.exp 1) ^ 2) :=
      ((mul_le_mul_of_nonneg_left hM_ub hε.le).trans_eq (mul_div_cancel₀ q₀ hε.ne')).trans hq_1
    calc a ^ 2 * ε * Real.exp 1 * γstar * ((M : ℝ) + 1)
        = (a ^ 2 * Real.exp 1 * γstar) * (ε * ((M : ℝ) + 1)) := by ring
      _ ≤ (a ^ 2 * Real.exp 1 * γstar) * (1 / (a ^ 2 * γstar * (Real.exp 1) ^ 2)) := by
          gcongr
      _ = 1 / Real.exp 1 := by
          field_simp [ha_pos.ne', hγstar_pos.ne', (Real.exp_pos 1).ne']
  have hexp_cub : 1 / (Real.exp 1) ^ 3 ≤ 1 / Real.exp 1 := by
    have h1e : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    exact one_div_le_one_div_of_le (Real.exp_pos 1)
      (calc Real.exp 1 = Real.exp 1 * 1 * 1 := by ring
        _ ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 := by gcongr
        _ = (Real.exp 1) ^ 3 := by ring)
  have hM_cond2_L :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κL) ≤ 1 / Real.exp 1 := by
    have hεM : ε * ((M : ℝ) + 1) ≤ κL / (4 * max γα γβ * (Real.exp 1) ^ 2) :=
      ((mul_le_mul_of_nonneg_left hM_ub hε.le).trans_eq (mul_div_cancel₀ q₀ hε.ne')).trans
        ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
    calc 4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κL)
        = (4 * max γα γβ / (Real.exp 1 * κL)) * (ε * ((M : ℝ) + 1)) := by ring
      _ ≤ (4 * max γα γβ / (Real.exp 1 * κL)) * (κL / (4 * max γα γβ * (Real.exp 1) ^ 2)) := by
          gcongr
      _ = 1 / (Real.exp 1) ^ 3 := by
          field_simp [hγab_pos.ne', hκL_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ 1 / Real.exp 1 := hexp_cub
  have hM_cond2_R :
      4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κR) ≤ 1 / Real.exp 1 := by
    have hεM : ε * ((M : ℝ) + 1) ≤ κR / (4 * max γα γβ * (Real.exp 1) ^ 2) :=
      ((mul_le_mul_of_nonneg_left hM_ub hε.le).trans_eq (mul_div_cancel₀ q₀ hε.ne')).trans
        ((min_le_right _ _).trans (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
    calc 4 * max γα γβ * ε * ((M : ℝ) + 1) / (Real.exp 1 * κR)
        = (4 * max γα γβ / (Real.exp 1 * κR)) * (ε * ((M : ℝ) + 1)) := by ring
      _ ≤ (4 * max γα γβ / (Real.exp 1 * κR)) * (κR / (4 * max γα γβ * (Real.exp 1) ^ 2)) := by
          gcongr
      _ = 1 / (Real.exp 1) ^ 3 := by
          field_simp [hγab_pos.ne', hκR_pos.ne', (Real.exp_pos 1).ne']
      _ ≤ 1 / Real.exp 1 := hexp_cub
  have hσ_M_half : Real.exp (-(M : ℝ) / 2) ≤ Real.exp (-σ / ε) := by
    refine Real.exp_le_exp.mpr ?_
    have hσ_q : σ ≤ q₀ / 6 := min_le_left _ _
    have hdiv_le : σ / ε ≤ (M : ℝ) / 2 := calc
      σ / ε ≤ (q₀ / 6) / ε := div_le_div_of_nonneg_right hσ_q hε.le
      _ = (q₀ / (3 * ε)) / 2 := by ring
      _ ≤ (M : ℝ) / 2 := div_le_div_of_nonneg_right hM_lb zero_le_two
    rw [neg_div, neg_div]
    linarith
  have hσ_L : Real.exp (-(κL / 2) * (1 / ε)) ≤ Real.exp (-σ / ε) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : σ ≤ κL / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have h2 : σ / ε ≤ (κL / 2) / ε := div_le_div_of_nonneg_right h1 hε.le
    rw [show -(κL / 2) * (1 / ε) = -((κL / 2) / ε) by ring, neg_div]
    linarith
  have hσ_R : Real.exp (-(κR / 2) * (1 / ε)) ≤ Real.exp (-σ / ε) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : σ ≤ κR / 2 := (min_le_right _ _).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have h2 : σ / ε ≤ (κR / 2) / ε := div_le_div_of_nonneg_right h1 hε.le
    rw [show -(κR / 2) * (1 / ε) = -((κR / 2) / ε) by ring, neg_div]
    linarith
  refine ⟨M, hM_ge, ?_, ?_, ?_⟩
  · intro n
    obtain ⟨h1, h2, h3, h4⟩ := smoothExpansion_bounds ha hγstar hC₀_pos hK₀_pos hε hM_cond1
      hU_cd hUw n
    refine ⟨h1.trans (by gcongr), h2.trans (by gcongr), h3.trans (by gcongr),
      h4.trans (by gcongr)⟩
  · intro n x hx
    obtain ⟨hL1, hL2⟩ := leftLayerExpansion_bounds hUt_diff hUt0 (fun j t ↦ (hreal j t).1)
      hCbl_L hKtilde_pos ha hγstar hb₀_L hε hM_cond1 hUt_der_bd n hx
    obtain ⟨hR1, hR2⟩ := rightLayerExpansion_bounds hUh_diff hUh0 (fun j t ↦ (hreal j t).2)
      hCbl_R hKhat_pos ha hγstar hb₀_R hε hM_cond1 hUh_der_bd n hx
    have hC_L : C_blL' ≤ C := hC_blL.trans (by linarith)
    have hC_R : C_blR' ≤ C := hC_blR.trans (by linarith)
    have hL1' : |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
        C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) :=
      hL1.trans (by dsimp [C_blL'] at hC_L; gcongr)
    have hL2' : |iteratedDerivWithin n (leftLayerExpansion Utilde M ε) (Icc 0 1) x| ≤
        C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) :=
      hL2.trans (by dsimp [C_blL'] at hC_L; gcongr)
    have hR1' : |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
        C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) :=
      hR1.trans (by dsimp [C_blR'] at hC_R; gcongr)
    have hR2' : |iteratedDerivWithin n (rightLayerExpansion Uhat M ε) (Icc 0 1) x| ≤
        C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) :=
      hR2.trans (by dsimp [C_blR'] at hC_R; gcongr)
    have hexp_dist_L : Real.exp (-b₀ * x / ε) ≤ Real.exp (-b₀ * distBoundaryI x / ε) := by
      refine Real.exp_le_exp.mpr ?_
      rw [distBoundaryI_def, show -b₀ * x / ε = -(b₀ / ε) * x by ring,
        show -b₀ * min x (1 - x) / ε = -(b₀ / ε) * min x (1 - x) by ring]
      exact mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr (by positivity))
    have hexp_dist_R : Real.exp (-b₀ * (1 - x) / ε) ≤ Real.exp (-b₀ * distBoundaryI x / ε) := by
      refine Real.exp_le_exp.mpr ?_
      rw [distBoundaryI_def, show -b₀ * (1 - x) / ε = -(b₀ / ε) * (1 - x) by ring,
        show -b₀ * min x (1 - x) / ε = -(b₀ / ε) * min x (1 - x) by ring]
      exact mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr (by positivity))
    have hK_L : Ktilde ≤ max Ktilde Khat := le_max_left _ _
    have hK_R : Khat ≤ max Ktilde Khat := le_max_right _ _
    have hsum : |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| +
        |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
        C * (max Ktilde Khat) ^ n * ε * (1 / ε) ^ n *
          Real.exp (-b₀ * distBoundaryI x / ε) := by
      have hL_half : |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
          (C / 2) * (max Ktilde Khat) ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * distBoundaryI x / ε) :=
        hL1.trans (by dsimp [C_blL'] at hC_blL; gcongr)
      have hR_half : |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
          (C / 2) * (max Ktilde Khat) ^ n * ε * (1 / ε) ^ n *
            Real.exp (-b₀ * distBoundaryI x / ε) :=
        hR1.trans (by dsimp [C_blR'] at hC_blR; gcongr)
      linarith
    exact ⟨hL1', hL2', hR1', hR2', hsum⟩
  · intro u hu
    have hdecomp : u = fun x ↦ smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
        rightLayerExpansion Uhat M ε x + remainderExpansion u U Utilde Uhat M ε x :=
      funext fun x ↦ decomposition_eq u U Utilde Uhat M ε x
    have hUt0_bd : ‖Utilde (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
        (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) *
        Real.exp (-Real.sqrt (α 0) * (0 : ℂ).re) := by
      have h := hUt (M + 1) (by omega) 0
      rwa [Nat.add_sub_cancel] at h
    have hUh0_bd : ‖Uhat (M + 1) 0‖ ≤ C₀ * γstar ^ (M + 1) * (1 / (M.factorial : ℝ)) *
        (a * ((M + 1 : ℕ) : ℝ) + ‖(0 : ℂ)‖) ^ (2 * M) *
        Real.exp (-Real.sqrt (α 1) * (0 : ℂ).re) := by
      have h := hUh (M + 1) (by omega) 0
      rwa [Nat.add_sub_cancel] at h
    have hrem_full := remainder_full_bound hα hβ hCα hγα hCβ hγβ ha hγstar hC₀_pos hK₀_pos
      hCbl_L hKtilde_pos hCbl_R hKhat_pos hα0 hα1 hε hε1 hM_ge hM_cond1 hM_cond2_L
      hM_cond2_R hσ_M_half hσ_L hσ_R htriple hUw hUt0_bd hUh0_bd hreal hUt_der_bd hUh_der_bd
      hstab hu
    have hrem_l2 : l2NormI (remainderExpansion u U Utilde Uhat M ε) +
        ε * l2NormI (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) ≤
        K_rem * Real.exp (-σ / ε) := by
      have hb1 : 0 ≤ boundarySupNorm (remainderExpansion u U Utilde Uhat M ε) :=
        boundarySupNorm_nonneg _
      have hb2 : 0 ≤ boundarySupNorm
          (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) :=
        boundarySupNorm_nonneg _
      dsimp only [K_rem]
      linarith
    exact ⟨hdecomp, hrem_full, hrem_l2⟩

/-- Non-vacuity of the main asymptotic expansion theorem: the constant-coefficient problem with
$\alpha \equiv 1$, $\beta \equiv 0$, and $f \equiv 1$ satisfies `IsModelBVPData`, admits a
nontrivial classical solution $u$ with $u(1/2) > 0$ for every $\varepsilon > 0$, and satisfies
every conclusion of `thm_main`. -/
theorem thm_main_nonvacuous :
    let α : ℝ → ℝ := fun _ ↦ 1
    let β : ℝ → ℝ := fun _ ↦ 0
    let f : ℝ → ℝ := fun _ ↦ 1
    IsModelBVPData α β f 1 1 1 1 1 1 ∧
      (∀ ε : ℝ, 0 < ε → ∃ u : ℝ → ℝ, IsModelBVPSolution ε α β f u ∧ 0 < u (1 / 2)) ∧
      ∃ (U : ℕ → ℝ → ℝ) (Utilde Uhat : ℕ → ℂ → ℂ)
        (C K Ktilde Khat K_rem b₀ ε₀ σ : ℝ),
        1 < C ∧ 1 < K ∧ 0 < Ktilde ∧ 0 < Khat ∧ 0 < K_rem ∧ 0 < b₀ ∧ 0 < ε₀ ∧ 0 < σ ∧
        b₀ = min (Real.sqrt (α 0) / 2) (Real.sqrt (α 1) / 2) ∧
        IsAsymptoticTriple α β f U Utilde Uhat ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          ∃ M : ℕ, 1 ≤ M ∧
            (∀ n : ℕ,
              supNormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
                C * K ^ n * (n.factorial : ℝ) ∧
              supNormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
                C * K ^ n * (n.factorial : ℝ) ∧
              l2NormI (iteratedDerivWithin n (smoothExpansion U M ε) (Icc 0 1)) ≤
                C * K ^ n * (n.factorial : ℝ) ∧
              l2NormI (iteratedDeriv n (smoothExpansion U M ε)) ≤
                C * K ^ n * (n.factorial : ℝ)) ∧
            (∀ n : ℕ, ∀ x ∈ Icc (0 : ℝ) 1,
              |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| ≤
                C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) ∧
              |iteratedDerivWithin n (leftLayerExpansion Utilde M ε) (Icc 0 1) x| ≤
                C * Ktilde ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * x / ε) ∧
              |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
                C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) ∧
              |iteratedDerivWithin n (rightLayerExpansion Uhat M ε) (Icc 0 1) x| ≤
                C * Khat ^ n * ε * (1 / ε) ^ n * Real.exp (-b₀ * (1 - x) / ε) ∧
              |iteratedDeriv n (leftLayerExpansion Utilde M ε) x| +
                |iteratedDeriv n (rightLayerExpansion Uhat M ε) x| ≤
                C * (max Ktilde Khat) ^ n * ε * (1 / ε) ^ n *
                  Real.exp (-b₀ * distBoundaryI x / ε)) ∧
            ∀ u : ℝ → ℝ, IsModelBVPSolution ε α β f u →
              (u = fun x ↦ smoothExpansion U M ε x + leftLayerExpansion Utilde M ε x +
                rightLayerExpansion Uhat M ε x + remainderExpansion u U Utilde Uhat M ε x) ∧
              boundarySupNorm (remainderExpansion u U Utilde Uhat M ε) +
                boundarySupNorm (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) +
                l2NormI (remainderExpansion u U Utilde Uhat M ε) +
                ε * l2NormI (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) ≤
                K_rem * Real.exp (-σ / ε) ∧
              l2NormI (remainderExpansion u U Utilde Uhat M ε) +
                ε * l2NormI (derivWithin (remainderExpansion u U Utilde Uhat M ε) (Icc 0 1)) ≤
                K_rem * Real.exp (-σ / ε) :=
  ⟨modelBVP_nonvacuous.1, modelBVP_nonvacuous.2, thm_main modelBVP_nonvacuous.1⟩

end

end Papers.arxiv_2311_06849
