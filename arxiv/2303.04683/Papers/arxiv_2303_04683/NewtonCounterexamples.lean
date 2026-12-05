module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Zhao, Xinyu Zhou, Yang Li, Liangxin
   Qian, "Optimizing Utility-Energy Efficiency for the Metaverse over Wireless Networks under
   Physical Layer Security", arXiv:2303.04683 (v1), https://arxiv.org/abs/2303.04683. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04683.ModifiedNewton

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-User Appendix A and Diagonal-Armijo Counterexamples

This module formalizes the two compiling `FDMANetwork` counterexamples refuting the multi-user
varying-optimum residual derivative identity in Appendix A and the
diagonal-step Armijo backtracking condition in Algorithm 1 of
`arXiv:2303.04683v1`:

1. **Two-User Counterexample to Varying-Optimum Residual Derivatives**:
   `exists_counterexample_appendixA_bothequal_two_users` constructs a well-formed 2-user network
   satisfying `Condition1`, `Condition2`, `HasBoundaryContinuity`, strict concavity of $f_n$, and
   $\lim_{x \to \infty} f_n'(x) = 0$ on which, along the unique global-maximizer map
   $(\bm{p}^{\#}(\bm{\beta}, \bm{\nu}), \bm{B}^{\#}(\bm{\beta}, \bm{\nu}))$ of
   $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$, neither $\partial \phi_{1,0} / \partial \beta_0$ nor
   $\partial \phi_{2,0} / \partial \nu_0$ equals $p_0^{\#} + p_0^{\mathrm{cir}}$ due to cross-user
   bandwidth coupling through $\lambda^{\#}(\bm{\beta}, \bm{\nu})$.
2. **Diagonal-Step Armijo Line-Search Counterexample (`\label{newton_method}`, Algorithm 1)**:
   `exists_counterexample_algo1_diagonal_armijo` proves that even on a well-formed 1-user network
   using the repaired diagonal modified Newton direction (`FDMANetwork.newtonStepBeta`,
   `FDMANetwork.newtonStepNu`), omitting the off-diagonal Jacobian entry
   $\partial \phi_{2,0} / \partial \beta_0 = \nu_0 \, \partial p_0^{\#} / \partial \beta_0$ can
   cause $\|\bm{\phi}(\bm{\beta}^{(0)} + \xi^J \bm{\sigma}_1,
   \bm{\nu}^{(0)} + \xi^J \bm{\sigma}_2)\|_2 > \|\bm{\phi}(\bm{\beta}^{(0)}, \bm{\nu}^{(0)})\|_2$
   for every $\xi \in (0, 1)$, every $\epsilon \in (0, 1)$, and every $J \in \mathbb{N}$.

## Main declarations

* `Papers.arxiv_2303_04683.exists_counterexample_appendixA_bothequal_two_users`
* `Papers.arxiv_2303_04683.exists_counterexample_algo1_diagonal_armijo`

## Source correspondence

* Section 5.2 (`\label{bothequal}`, line 1470) & Appendix A
  (`\label{appbothequal}`, lines 2846–2958):
  `exists_counterexample_appendixA_bothequal_two_users`.
* Section 5.1–§5.2 Algorithm 1 (`\label{algo:MN}`, lines 1393–1448) &
  Theorem 1 (`\label{thm:main}`, lines 1504–1515): `exists_counterexample_algo1_diagonal_armijo`.

## Formalization Notes

1. **Appendix A Eq. (`\label{bothequalv2}`, lines 2850–2958) for $N \ge 2$**: Along the true
   varying global optimum $(\bm{p}^{\#}(\bm{\beta}, \bm{\nu}), \bm{B}^{\#}(\bm{\beta}, \bm{\nu}))$
   of $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$, cross-user bandwidth coupling via $\lambda^{\#}$
   invalidates $\partial \phi_{1,n} / \partial \beta_n = \partial \phi_{2,n} / \partial \nu_n =
   p_n^{\#} + p_n^{\mathrm{cir}}$ when $N \ge 2$; see
   `exists_counterexample_appendixA_bothequal_two_users`.
2. **Algorithm 1 diagonal Armijo line search (`\label{newton_method}`, line 1416)**: Even for
   $N = 1$ with repaired diagonal step directions (`newtonStepBeta`, `newtonStepNu`), omitting the
   off-diagonal derivative $\partial \phi_{2,0} / \partial \beta_0$ can make
   $\|\bm{\phi}(\bm{\beta}^{(0)} + \xi^J \bm{\sigma}_1,
   \bm{\nu}^{(0)} + \xi^J \bm{\sigma}_2)\|_2 > \|\bm{\phi}(\bm{\beta}^{(0)}, \bm{\nu}^{(0)})\|_2$
   for all $J \in \mathbb{N}$; see `exists_counterexample_algo1_diagonal_armijo`. Single-user
   full-step ($\zeta = 1$) convergence is proved in `NewtonConvergence`.
-/

public section
noncomputable section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2303_04683

/-! ### 1. Two-User Counterexample to Varying-Optimum Residual Derivatives (Appendix A) -/

private lemma log_two_bounds : (7 / 12 : ℝ) < Real.log 2 ∧ Real.log 2 < 1 := by
  have h34 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num)
  have h23 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
  rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv] at h34
  rw [show (2 / 3 : ℝ) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h23
  have hsum : Real.log 2 = Real.log (4 / 3) + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  exact ⟨by linarith, by linarith [Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num)]⟩

private def kktAuxG (u : ℝ) : ℝ := u * Real.log u - u + 1

private lemma kktAuxG_sub_bounds {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) * Real.log x ≤ kktAuxG y - kktAuxG x ∧
      kktAuxG y - kktAuxG x ≤ (y - x) * Real.log y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h1
  have h1_mul : y - x ≤ y * (Real.log y - Real.log x) := by
    have hm := mul_le_mul_of_nonneg_left (show 1 - x / y ≤ Real.log y - Real.log x by linarith)
      hy.le
    rwa [show y * (1 - x / y) = y - x by field_simp [hy.ne']] at hm
  have h2 := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h2
  have h2_mul : x * (Real.log y - Real.log x) ≤ y - x := by
    have hm := mul_le_mul_of_nonneg_left h2 hx.le
    rwa [show x * (y / x - 1) = y - x by field_simp [hx.ne']] at hm
  dsimp only [kktAuxG]; exact ⟨by linarith, by linarith⟩

private lemma power_at_minRate_two_upper {B : ℝ} (hB1 : 1 < B) (hB32 : B < 3 / 2) :
    B * ((2 : ℝ) ^ (2 / B) - 1) - 3 ≤ -(B - 1) / 4 := by
  have hB_pos : 0 < B := by linarith
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_bounds
  set z : ℝ := 2 * Real.log 2 * (B - 1) / B
  have hz_pos : 0 < z := by dsimp [z]; positivity
  have hrpow : (2 : ℝ) ^ (2 / B) = 4 * (Real.exp z)⁻¹ := by
    have hexp4 : Real.exp (2 * Real.log 2) = 4 := by
      rw [mul_comm, ← Real.rpow_def_of_pos zero_lt_two]; norm_num
    rw [Real.rpow_def_of_pos zero_lt_two,
      show Real.log 2 * (2 / B) = 2 * Real.log 2 + (-z) by dsimp [z]; field_simp [hB_pos.ne']; ring,
      Real.exp_add, hexp4, Real.exp_neg]
  have h1z_pos : 0 < 1 + z := by linarith
  have hexp_inv : (Real.exp z)⁻¹ ≤ (1 + z)⁻¹ :=
    inv_anti₀ h1z_pos (by linarith [Real.add_one_le_exp z])
  set D : ℝ := B + 2 * Real.log 2 * (B - 1)
  have hD_pos : 0 < D := by dsimp [D]; nlinarith
  have hD_lt3 : D < 3 := by dsimp [D]; nlinarith
  have h1z_eq : (1 + z)⁻¹ = B / D := by
    dsimp [z, D]; field_simp [hB_pos.ne', hD_pos.ne', h1z_pos.ne']
  have hp_le : B * ((2 : ℝ) ^ (2 / B) - 1) - 3 ≤ (4 * B ^ 2 - (B + 3) * D) / D := by
    rw [hrpow]
    have hmul : B * (4 * (Real.exp z)⁻¹ - 1) ≤ B * (4 * (B / D) - 1) := by
      rw [← h1z_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hB_pos.le
    linarith [show B * (4 * (B / D) - 1) - 3 = (4 * B ^ 2 - (B + 3) * D) / D by
      field_simp [hD_pos.ne']; ring]
  have hnum : 4 * B ^ 2 - (B + 3) * D ≤ -(B - 1) / 4 * D := by
    have hident : 4 * B ^ 2 - (B + 3) * D =
        ((3 - 8 * Real.log 2) + (3 - 2 * Real.log 2) * (B - 1)) * (B - 1) := by dsimp [D]; ring
    have hlin1 : (3 - 2 * Real.log 2) * (B - 1) ≤ (11 / 6) * (1 / 2) := by nlinarith
    have hlin : (3 - 8 * Real.log 2) + (3 - 2 * Real.log 2) * (B - 1) ≤ -D / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hlin (sub_nonneg.mpr hB1.le)
    rw [hident]; linarith
  exact hp_le.trans ((div_le_iff₀ hD_pos).mpr hnum)

private lemma bandwidth_shift_lb_of_kkt_ratio {B w : ℝ}
    (hB_pos : 0 < B) (hB_lt2 : B < 2) (hw4 : 4 < w) (hw5 : w ≤ 5)
    (hkkt : w * kktAuxG ((2 : ℝ) ^ (2 / B)) = 4 * kktAuxG ((2 : ℝ) ^ (2 / (2 - B)))) :
    1 < B ∧ B < 3 / 2 ∧ (w - 4) / 12288 ≤ B - 1 := by
  obtain ⟨hlog_lo, hlog_hi⟩ := log_two_bounds
  have h2B_pos : 0 < 2 - B := by linarith
  set u₀ : ℝ := (2 : ℝ) ^ (2 / B)
  set u₁ : ℝ := (2 : ℝ) ^ (2 / (2 - B))
  have hu₀_gt1 : 1 < u₀ := Real.one_lt_rpow one_lt_two (by positivity)
  have hu₁_gt1 : 1 < u₁ := Real.one_lt_rpow one_lt_two (by positivity)
  have hG1 : kktAuxG 1 = 0 := by simp [kktAuxG]
  have hG2_gt : 1 / 6 < kktAuxG 2 := by dsimp [kktAuxG]; linarith
  have hG4_eq : kktAuxG 4 = 8 * Real.log 2 - 3 := by
    dsimp [kktAuxG]
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num; ring
  have hG_nonneg : ∀ u : ℝ, 1 ≤ u → 0 ≤ kktAuxG u := fun u hu ↦ by
    have hb := (kktAuxG_sub_bounds one_pos hu).1
    rw [Real.log_one, mul_zero, hG1, sub_zero] at hb; exact hb
  have hB_gt1 : 1 < B := by
    by_contra hle; push Not at hle
    have hexp_le : 2 / (2 - B) ≤ 2 / B := div_le_div_of_nonneg_left zero_le_two hB_pos (by linarith)
    have hu₁_le_u₀ : u₁ ≤ u₀ := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
    have hu₀_ge4 : 4 ≤ u₀ := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ hB_pos).mpr (by linarith))
    have hG_le : kktAuxG u₁ ≤ kktAuxG u₀ := by
      have hb := (kktAuxG_sub_bounds (by linarith) hu₁_le_u₀).1
      nlinarith [Real.log_pos hu₁_gt1]
    have hG₀_pos : 0 < kktAuxG u₀ := by
      have hb := (kktAuxG_sub_bounds zero_lt_two (by linarith : (2 : ℝ) ≤ u₀)).1
      nlinarith [Real.log_pos one_lt_two]
    nlinarith [hG_nonneg u₁ hu₁_gt1.le]
  have hB_lt32 : B < 3 / 2 := by
    by_contra hge; push Not at hge
    have hu₁_ge16 : 16 ≤ u₁ := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ h2B_pos).mpr (by linarith))
    have hu₀_le4 : u₀ ≤ 4 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two ((div_le_iff₀ hB_pos).mpr (by linarith))
    have hG₁_lb : 15 < kktAuxG u₁ := by
      have hb1 := (kktAuxG_sub_bounds (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) ≤ 16)).1
      have hb2 := (kktAuxG_sub_bounds (by norm_num : (0 : ℝ) < 16) hu₁_ge16).1
      have hlog4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      have hlog16 : 0 ≤ Real.log 16 := (Real.log_pos (by norm_num)).le
      nlinarith
    have hG₀_ub : kktAuxG u₀ < 5 := by
      have hb := (kktAuxG_sub_bounds (by positivity) hu₀_le4).1
      nlinarith [Real.log_pos hu₀_gt1]
    nlinarith [hG_nonneg u₀ hu₀_gt1.le]
  refine ⟨hB_gt1, hB_lt32, ?_⟩
  have hu₀_ge2 : 2 ≤ u₀ := by
    rw [show (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) by norm_num]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two ((le_div_iff₀ hB_pos).mpr (by linarith))
  have hG₀_gt : 1 / 6 < kktAuxG u₀ := by
    have hb := (kktAuxG_sub_bounds zero_lt_two hu₀_ge2).1
    nlinarith [Real.log_pos one_lt_two]
  have hu₁_lt16 : u₁ < 16 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀ h2B_pos).mpr (by linarith))
  have hu₀_le_u₁ : u₀ ≤ u₁ := Real.rpow_le_rpow_of_exponent_le one_le_two
    (div_le_div_of_nonneg_left zero_le_two h2B_pos (by linarith))
  have hlog_u₁_lt4 : Real.log u₁ < 4 := by
    rw [Real.log_rpow zero_lt_two]
    have : 2 / (2 - B) < 4 := (div_lt_iff₀ h2B_pos).mpr (by linarith)
    nlinarith [Real.log_pos one_lt_two]
  have hu_diff_le : u₁ - u₀ ≤ 128 * (B - 1) := by
    set a : ℝ := Real.log 2 * (2 / B)
    set b : ℝ := Real.log 2 * (2 / (2 - B))
    have hu₀_exp : u₀ = Real.exp a := Real.rpow_def_of_pos zero_lt_two (2 / B)
    have hu₁_exp : u₁ = Real.exp b := Real.rpow_def_of_pos zero_lt_two (2 / (2 - B))
    have hexp_bound : Real.exp b - Real.exp a ≤ Real.exp b * (b - a) := by
      have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a - b)) (Real.exp_pos b).le
      linarith [show Real.exp b * Real.exp (a - b) = Real.exp a by rw [← Real.exp_add]; ring_nf]
    have hba_le : b - a ≤ 8 * (B - 1) := by
      have hprod : 1 / 2 < B * (2 - B) := by nlinarith
      have hident : b - a = 4 * Real.log 2 * (B - 1) / (B * (2 - B)) := by
        dsimp [a, b]; field_simp [hB_pos.ne', h2B_pos.ne']; ring
      rw [hident, div_le_iff₀ (by positivity)]; nlinarith
    have hba_nonneg : 0 ≤ b - a := by
      dsimp [a, b]; rw [← mul_sub]
      exact mul_nonneg (Real.log_pos one_lt_two).le
        (sub_nonneg.mpr (div_le_div_of_nonneg_left zero_le_two h2B_pos (by linarith)))
    rw [hu₁_exp] at hu₁_lt16; rw [hu₁_exp, hu₀_exp]
    nlinarith [Real.exp_pos b]
  have hG_diff_le : kktAuxG u₁ - kktAuxG u₀ ≤ 512 * (B - 1) := by
    have hb := (kktAuxG_sub_bounds (by positivity) hu₀_le_u₁).2
    nlinarith [sub_nonneg.mpr hu₀_le_u₁]
  nlinarith

/-- Explicit 2-user counterexample to the multi-user varying-optimum residual partial derivative
identities: on a well-formed 2-user network satisfying `Condition1`, `Condition2`,
`HasBoundaryContinuity`, strict concavity of $f_n$, and $\lim_{x \to \infty} f_n'(x) = 0$, along
the unique global-maximizer map $(\bm{p}^{\#}(\bm{\beta}, \bm{\nu}),
\bm{B}^{\#}(\bm{\beta}, \bm{\nu}))$ of $\mathbb{P}_3(\bm{\beta}, \bm{\nu})$ at positive parameters
$(\bm{\beta}_0, \bm{\nu}_0)$, neither $b \mapsto \phi_{1,0}(\bm{p}^{\#}(\mathrm{update}\
\bm{\beta}_0\ 0\ b, \bm{\nu}_0), \bm{B}^{\#}(\mathrm{update}\ \bm{\beta}_0\ 0\ b, \bm{\nu}_0),
\mathrm{update}\ \bm{\beta}_0\ 0\ b)$ at $\beta_{0,0}$ nor $v \mapsto \phi_{2,0}(\bm{p}^{\#}(
\bm{\beta}_0, \mathrm{update}\ \bm{\nu}_0\ 0\ v), \mathrm{update}\ \bm{\nu}_0\ 0\ v)$ at
$\nu_{0,0}$ has derivative $p_0^{\#}(\bm{\beta}_0, \bm{\nu}_0) + p_0^{\mathrm{cir}}$. -/
theorem exists_counterexample_appendixA_bothequal_two_users :
    ∃ (sys : FDMANetwork 2) (β₀ ν₀ : Fin 2 → ℝ)
      (pSharp BSharp : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 2, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 2, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      (∀ n : Fin 2, 0 < β₀ n ∧ 0 < ν₀ n) ∧
      (∀ β ν : Fin 2 → ℝ, (∀ n : Fin 2, 0 < β n) → (∀ n : Fin 2, 0 < ν n) →
        ∀ p B : Fin 2 → ℝ, sys.IsGlobalOptP3 β ν p B ↔ p = pSharp β ν ∧ B = BSharp β ν) ∧
      ¬ HasDerivAt
        (fun b : ℝ ↦ sys.phi1 (pSharp (Function.update β₀ 0 b) ν₀)
          (BSharp (Function.update β₀ 0 b) ν₀) (Function.update β₀ 0 b) 0)
        (pSharp β₀ ν₀ 0 + sys.circuitPower 0) (β₀ 0) ∧
      ¬ HasDerivAt
        (fun v : ℝ ↦ sys.phi2 (pSharp β₀ (Function.update ν₀ 0 v))
          (Function.update ν₀ 0 v) 0)
        (pSharp β₀ ν₀ 0 + sys.circuitPower 0) (ν₀ 0) := by
  let sys : FDMANetwork 2 :=
    { bTotal := 2, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
      minRate := fun _ ↦ 2, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
      utilityFun := fun _ ↦ type2Utility 1 1 1 }
  let β₀ : Fin 2 → ℝ := fun _ ↦ 4
  let ν₀ : Fin 2 → ℝ := fun _ ↦ 1
  have hwf : sys.IsWellFormed :=
    ⟨zero_lt_two, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : sys.Condition1 :=
    sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ zero_lt_two)
  obtain ⟨hcond2, hstrict, hcont0, htend0⟩ :=
    sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inr (Or.inl ⟨1, 1, 1, one_pos, one_pos, rfl⟩)
  have hbdry : sys.HasBoundaryContinuity := fun n ↦ Or.inr (hcont0 n)
  let lamSharp : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun β ν ↦
    if h : (∀ n : Fin 2, 0 < β n) ∧ (∀ n : Fin 2, 0 < ν n) then
      (sys.existsUnique_lambdaSharp hwf hcond1 hcond2 zero_lt_two hstrict htend0 h.1 h.2).choose
    else 1
  let pSharp : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun β ν ↦ sys.optPowerP3 β ν (lamSharp β ν)
  let BSharp : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 2 → ℝ :=
    fun β ν ↦ sys.optBandwidthP3 β ν (lamSharp β ν)
  have hlam_spec : ∀ {β ν : Fin 2 → ℝ} (hβ : ∀ n, 0 < β n) (hν : ∀ n, 0 < ν n),
      0 < lamSharp β ν ∧ sys.totalBandwidthFn β ν (lamSharp β ν) = sys.bTotal := by
    intro β ν hβ hν
    have hcond : (∀ n : Fin 2, 0 < β n) ∧ (∀ n : Fin 2, 0 < ν n) := ⟨hβ, hν⟩
    simp only [lamSharp, hcond]
    exact (sys.existsUnique_lambdaSharp hwf hcond1 hcond2 zero_lt_two hstrict htend0
      hβ hν).choose_spec.1
  have hopt_iff : ∀ β ν : Fin 2 → ℝ, (∀ n : Fin 2, 0 < β n) → (∀ n : Fin 2, 0 < ν n) →
      ∀ p B : Fin 2 → ℝ, sys.IsGlobalOptP3 β ν p B ↔ p = pSharp β ν ∧ B = BSharp β ν := by
    intro β ν hβ hν p B
    obtain ⟨hl_pos, hl_eq⟩ := hlam_spec hβ hν
    exact sys.isGlobalOptP3_iff_eq_optP3 hwf hcond1 hcond2 hstrict htend0 hbdry hβ hν hl_pos hl_eq
  have hgamma_zero : ∀ {β ν : Fin 2 → ℝ} (n : Fin 2), 2 < β n → 0 < ν n →
      ∀ {lam : ℝ}, 0 < lam → sys.gammaRate β ν n lam = 0 := by
    intro β ν n hβ2 hν_pos lam hlam
    have hβ_pos : 0 < β n := by linarith
    have hpsi_pos : 0 < sys.psiSNR β ν n lam := sys.psiSNR_pos hwf n hβ_pos hν_pos hlam
    have hlog2_gt : (7 / 12 : ℝ) < Real.log 2 := log_two_bounds.1
    have harg_gt1 : 1 < sys.gammaArg β ν n lam := by
      rw [FDMANetwork.gammaArg_def]; simp only [sys, mul_one, div_one]
      have h1 : 2 < β n * (1 + sys.psiSNR β ν n lam) := by nlinarith
      nlinarith
    have hno_root : ¬ ∃ ξ : ℝ, 0 < ξ ∧ deriv (sys.utilityFun n) ξ = sys.gammaArg β ν n lam := by
      rintro ⟨ξ, hξ, hder⟩
      simp only [sys] at hder; rw [deriv_type2Utility] at hder
      have hexp_lt1 : Real.exp (-1 * ξ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    rw [FDMANetwork.gammaRate_def, sys.marginalUtilityInv_of_not_exists n hno_root]; simp [sys]
  have hbase_vals : pSharp β₀ ν₀ 0 = 3 ∧ BSharp β₀ ν₀ 0 = 1 := by
    have hpB_feas : sys.IsFeasibleP1 (fun _ ↦ 3) (fun _ ↦ 1) := by
      refine ⟨fun _ ↦ by norm_num, fun _ ↦ one_pos, by simp [sys], fun _ ↦ ?_⟩
      simp only [sys, FDMANetwork.transmissionRate_def, one_mul, div_one]
      rw [show (1 + 3 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        Real.logb_rpow zero_lt_two one_lt_two.ne']
    have hβ0_pos : ∀ n : Fin 2, 0 < β₀ n := fun _ ↦ by norm_num [β₀]
    have hν0_pos : ∀ n : Fin 2, 0 < ν₀ n := fun _ ↦ by norm_num [ν₀]
    obtain ⟨hl0_pos, hl0_sum⟩ := hlam_spec hβ0_pos hν0_pos
    have hfn_eq : sys.bandwidthFn β₀ ν₀ 0 (lamSharp β₀ ν₀) =
        sys.bandwidthFn β₀ ν₀ 1 (lamSharp β₀ ν₀) := by
      simp [FDMANetwork.bandwidthFn_def,
        hgamma_zero (β := β₀) (ν := ν₀) 0 (by norm_num [β₀]) (hν0_pos 0) hl0_pos,
        hgamma_zero (β := β₀) (ν := ν₀) 1 (by norm_num [β₀]) (hν0_pos 1) hl0_pos,
        FDMANetwork.psiSNR_def, FDMANetwork.psiArg_def, β₀, ν₀, sys]
    have hsum2 : sys.bandwidthFn β₀ ν₀ 0 (lamSharp β₀ ν₀) +
        sys.bandwidthFn β₀ ν₀ 1 (lamSharp β₀ ν₀) = 2 := by
      simpa [FDMANetwork.totalBandwidthFn_def, Fin.sum_univ_two, sys] using hl0_sum
    have hB0_eq1 : BSharp β₀ ν₀ 0 = 1 := by
      dsimp [BSharp]; rw [FDMANetwork.optBandwidthP3_def]; linarith
    have hbw_def : sys.bandwidthFn β₀ ν₀ 0 (lamSharp β₀ ν₀) =
        2 / Real.logb 2 (1 + sys.psiSNR β₀ ν₀ 0 (lamSharp β₀ ν₀)) := by
      rw [FDMANetwork.bandwidthFn_def,
        hgamma_zero (β := β₀) (ν := ν₀) 0 (by norm_num [β₀]) (hν0_pos 0) hl0_pos]
      simp [sys]
    have hlogb_eq2 : Real.logb 2 (1 + sys.psiSNR β₀ ν₀ 0 (lamSharp β₀ ν₀)) = 2 := by
      have hpos := sys.logb_one_add_psiSNR_pos hwf 0 (hβ0_pos 0) (hν0_pos 0) hl0_pos
      have hdiv1 : 2 / Real.logb 2 (1 + sys.psiSNR β₀ ν₀ 0 (lamSharp β₀ ν₀)) = 1 := by linarith
      exact ((div_eq_one_iff_eq hpos.ne').mp hdiv1).symm
    have hpsi_eq3 : sys.psiSNR β₀ ν₀ 0 (lamSharp β₀ ν₀) = 3 := by
      have harg_pos : 0 < 1 + sys.psiSNR β₀ ν₀ 0 (lamSharp β₀ ν₀) := by
        linarith [sys.psiSNR_pos hwf 0 (hβ0_pos 0) (hν0_pos 0) hl0_pos]
      have hrpow := (Real.logb_eq_iff_rpow_eq zero_lt_two one_lt_two.ne' harg_pos).mp hlogb_eq2
      norm_num at hrpow; linarith
    have hp0_eq3 : pSharp β₀ ν₀ 0 = 3 := by
      dsimp [pSharp]; rw [FDMANetwork.optPowerP3_def,
        show sys.optBandwidthP3 β₀ ν₀ (lamSharp β₀ ν₀) 0 = 1 from hB0_eq1, hpsi_eq3]
      norm_num [sys]
    exact ⟨hp0_eq3, hB0_eq1⟩
  have hregime : ∀ {β ν : Fin 2 → ℝ}, 2 < β 0 → β 1 = 4 → 0 < ν 0 → ν 1 = 1 →
      sys.weightedUtility 0 (pSharp β ν 0) (BSharp β ν 0) = 1 - Real.exp (-2) ∧
        (4 < ν 0 * β 0 → ν 0 * β 0 ≤ 5 → pSharp β ν 0 - 3 ≤ -(ν 0 * β 0 - 4) / 49152) := by
    intro β ν hβ0_gt2 hβ1_eq hν0_pos hν1_eq
    have hβ_pos : ∀ n : Fin 2, 0 < β n := fun | 0 => by linarith | 1 => by linarith
    have hν_pos : ∀ n : Fin 2, 0 < ν n := fun | 0 => hν0_pos | 1 => by linarith
    obtain ⟨hlam_pos, hlam_sum⟩ := hlam_spec hβ_pos hν_pos
    set lam : ℝ := lamSharp β ν
    have hg0 : sys.gammaRate β ν 0 lam = 0 := hgamma_zero 0 hβ0_gt2 hν0_pos hlam_pos
    have hrate0 : sys.transmissionRate 0 (pSharp β ν 0) (BSharp β ν 0) = 2 := by
      have hr := sys.transmissionRate_optP3_eq_max hwf hcond1 0 (hβ_pos 0) hν0_pos hlam_pos
      dsimp only [pSharp, BSharp]; rw [hr, hg0]; simp [sys]
    have hwut0 : sys.weightedUtility 0 (pSharp β ν 0) (BSharp β ν 0) = 1 - Real.exp (-2) := by
      rw [FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def, hrate0]
      simp [type2Utility_def, sys]
    refine ⟨hwut0, fun hw4 hw5 ↦ ?_⟩
    set B₀ : ℝ := BSharp β ν 0; set B₁ : ℝ := BSharp β ν 1
    have hB₀_pos : 0 < B₀ := sys.optBandwidthP3_pos hwf hcond1 0 (hβ_pos 0) hν0_pos hlam_pos
    have hB₁_pos : 0 < B₁ := sys.optBandwidthP3_pos hwf hcond1 1 (hβ_pos 1) (hν_pos 1) hlam_pos
    have hB_sum : B₀ + B₁ = 2 := by
      simpa [B₀, B₁, BSharp, FDMANetwork.optBandwidthP3_def, FDMANetwork.totalBandwidthFn_def,
        Fin.sum_univ_two, sys] using hlam_sum
    have hB₀_lt2 : B₀ < 2 := by linarith
    have hB₁_eq : B₁ = 2 - B₀ := by linarith
    have huser_pow_kkt : ∀ (n : Fin 2), 2 < β n →
        1 + sys.psiSNR β ν n lam = (2 : ℝ) ^ (2 / BSharp β ν n) ∧
          lam = (ν n * β n) * kktAuxG ((2 : ℝ) ^ (2 / BSharp β ν n)) := by
      intro n hβn2
      have hBn_pos := sys.optBandwidthP3_pos hwf hcond1 n (hβ_pos n) (hν_pos n) hlam_pos
      have hψ_pos := sys.psiSNR_pos hwf n (hβ_pos n) (hν_pos n) hlam_pos
      have h1ψ_pos : 0 < 1 + sys.psiSNR β ν n lam := by linarith
      have hbw : BSharp β ν n = 2 / Real.logb 2 (1 + sys.psiSNR β ν n lam) := by
        have hB_def : BSharp β ν n = sys.optBandwidthP3 β ν lam n := rfl
        rw [hB_def, FDMANetwork.optBandwidthP3_def, FDMANetwork.bandwidthFn_def,
          hgamma_zero n hβn2 (hν_pos n) hlam_pos]
        simp [sys]
      have hlogb_pos := sys.logb_one_add_psiSNR_pos hwf n (hβ_pos n) (hν_pos n) hlam_pos
      have hlogb_eq : Real.logb 2 (1 + sys.psiSNR β ν n lam) = 2 / BSharp β ν n := by
        rw [eq_div_iff hBn_pos.ne', mul_comm]
        exact (eq_div_iff hlogb_pos.ne').mp hbw
      have h1ψ_eq : 1 + sys.psiSNR β ν n lam = (2 : ℝ) ^ (2 / BSharp β ν n) :=
        ((Real.logb_eq_iff_rpow_eq zero_lt_two one_lt_two.ne' h1ψ_pos).mp hlogb_eq).symm
      have hkkt := sys.psiSNR_kkt_identity hwf n (hβ_pos n) (hν_pos n) hlam_pos
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      simp only [Real.logb] at hkkt
      have hcg : sys.channelGain n = 1 := rfl
      have hnpsd : sys.noisePSD n = 1 := rfl
      rw [hcg, hnpsd] at hkkt
      have hkkt' : ((1 + sys.psiSNR β ν n lam) * Real.log (1 + sys.psiSNR β ν n lam) -
          sys.psiSNR β ν n lam) * (ν n * β n) = lam := by
        have h2 := congrArg (· * β n) hkkt
        rw [div_mul_cancel₀ _ (hβ_pos n).ne'] at h2
        conv_rhs => rw [← h2]
        field_simp [h1ψ_pos.ne', hlog2_pos.ne']
      have hlam_eq : lam = (ν n * β n) * kktAuxG (1 + sys.psiSNR β ν n lam) := by
        dsimp [kktAuxG]
        conv_lhs => rw [← hkkt']
        ring
      rw [h1ψ_eq] at hlam_eq; exact ⟨h1ψ_eq, hlam_eq⟩
    obtain ⟨h1ψ₀, hlam0⟩ := huser_pow_kkt 0 hβ0_gt2
    obtain ⟨_, hlam1⟩ := huser_pow_kkt 1 (by linarith)
    have hkkt_ratio : (ν 0 * β 0) * kktAuxG ((2 : ℝ) ^ (2 / B₀)) =
        4 * kktAuxG ((2 : ℝ) ^ (2 / (2 - B₀))) := by
      have h1 : ν 1 * β 1 = 4 := by rw [hν1_eq, hβ1_eq]; norm_num
      rw [show BSharp β ν 1 = 2 - B₀ from hB₁_eq, h1] at hlam1; linarith
    obtain ⟨hB₀_gt1, hB₀_lt32, hB₀_lb⟩ :=
      bandwidth_shift_lb_of_kkt_ratio hB₀_pos hB₀_lt2 hw4 hw5 hkkt_ratio
    have hp₀_formula : pSharp β ν 0 = B₀ * ((2 : ℝ) ^ (2 / B₀) - 1) := by
      dsimp [pSharp]; rw [FDMANetwork.optPowerP3_def]; simp only [sys, one_mul, div_one]
      change B₀ * sys.psiSNR β ν 0 lam = _
      rw [show sys.psiSNR β ν 0 lam = (2 : ℝ) ^ (2 / B₀) - 1 by linarith [h1ψ₀]]
    have hp₀_ub := power_at_minRate_two_upper hB₀_gt1 hB₀_lt32
    rw [hp₀_formula]; linarith
  have hnot_phi1 : ¬ HasDerivAt
      (fun b : ℝ ↦ sys.phi1 (pSharp (Function.update β₀ 0 b) ν₀)
        (BSharp (Function.update β₀ 0 b) ν₀) (Function.update β₀ 0 b) 0)
      (pSharp β₀ ν₀ 0 + sys.circuitPower 0) (β₀ 0) := by
    intro hd1
    have hβ0_0 : β₀ 0 = 4 := rfl
    have hval_deriv : pSharp β₀ ν₀ 0 + sys.circuitPower 0 = 4 := by
      rw [hbase_vals.1]; norm_num [sys]
    rw [hβ0_0, hval_deriv] at hd1
    let pCurve : ℝ → ℝ := fun b ↦ pSharp (Function.update β₀ 0 b) ν₀ 0
    have hpCurve4 : pCurve 4 = 3 := by
      dsimp [pCurve]; rw [show Function.update β₀ 0 4 = β₀ by ext i; fin_cases i <;> rfl]
      exact hbase_vals.1
    let qCurve : ℝ → ℝ := fun b ↦
      (sys.phi1 (pSharp (Function.update β₀ 0 b) ν₀)
        (BSharp (Function.update β₀ 0 b) ν₀) (Function.update β₀ 0 b) 0 +
        (1 - Real.exp (-2))) / b - 1
    have hnum4 : sys.phi1 (pSharp (Function.update β₀ 0 4) ν₀)
        (BSharp (Function.update β₀ 0 4) ν₀) (Function.update β₀ 0 4) 0 +
        (1 - Real.exp (-2)) = 16 := by
      have hup : Function.update β₀ 0 4 = β₀ := by ext i; fin_cases i <;> rfl
      rw [hup, FDMANetwork.phi1_def,
        (hregime (by norm_num [β₀]) rfl (by norm_num [ν₀]) rfl).1, hbase_vals.1]
      norm_num [β₀, sys]; ring
    have hq_deriv : HasDerivAt qCurve 0 4 := by
      have hd_div := (hd1.add_const (1 - Real.exp (-2))).div (hasDerivAt_id (4 : ℝ)) (by norm_num)
      rw [hnum4, id_eq] at hd_div
      exact (hd_div.sub_const 1).congr_deriv (by norm_num)
    have hev_pq : qCurve =ᶠ[𝓝 4] pCurve := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (2 : ℝ) < 4)] with b hb2
      have hb_ne : b ≠ 0 := by linarith [mem_Ioi.mp hb2]
      have hwut := (hregime (β := Function.update β₀ 0 b) (ν := ν₀)
        (by simpa using hb2) (by simp [β₀]) (by norm_num [ν₀]) rfl).1
      dsimp [qCurve, pCurve]; rw [FDMANetwork.phi1_def, hwut, Function.update_self]
      simp only [sys]; field_simp [hb_ne]; ring
    have hp_deriv : HasDerivAt pCurve 0 4 := hq_deriv.congr_of_eventuallyEq hev_pq.symm
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hasDerivAt_iff_tendsto.mp hp_deriv) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 100000)))
    set b : ℝ := min (4 + δ / 2) 5
    have hb_gt4 : 4 < b := lt_min (by linarith) (by norm_num)
    have hb_le5 : b ≤ 5 := min_le_right _ _
    have hb_dist : dist b 4 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (4 + δ / 2) 5]
    have hquot := hball hb_dist
    simp only [mem_Iio, hpCurve4, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hb_gt4)] at hquot
    have hub := (hregime (β := Function.update β₀ 0 b) (ν := ν₀)
      (by simp; linarith) (by simp [β₀]) (by norm_num [ν₀]) rfl).2
      (by simp [ν₀]; linarith) (by simp [ν₀]; linarith)
    simp only [Function.update_self, ν₀, one_mul] at hub
    have habs_lt : |pCurve b - 3| < (b - 4) * (1 / 100000) := by
      have hm := mul_lt_mul_of_pos_left hquot (sub_pos.mpr hb_gt4)
      rwa [mul_inv_cancel_left₀ (sub_pos.mpr hb_gt4).ne'] at hm
    linarith [(abs_lt.mp habs_lt).1]
  have hnot_phi2 : ¬ HasDerivAt
      (fun v : ℝ ↦ sys.phi2 (pSharp β₀ (Function.update ν₀ 0 v))
        (Function.update ν₀ 0 v) 0)
      (pSharp β₀ ν₀ 0 + sys.circuitPower 0) (ν₀ 0) := by
    intro hd2
    have hν0_0 : ν₀ 0 = 1 := rfl
    have hval_deriv : pSharp β₀ ν₀ 0 + sys.circuitPower 0 = 4 := by
      rw [hbase_vals.1]; norm_num [sys]
    rw [hν0_0, hval_deriv] at hd2
    let pCurve : ℝ → ℝ := fun v ↦ pSharp β₀ (Function.update ν₀ 0 v) 0
    have hpCurve1 : pCurve 1 = 3 := by
      dsimp [pCurve]; rw [show Function.update ν₀ 0 1 = ν₀ by ext i; fin_cases i <;> rfl]
      exact hbase_vals.1
    let qCurve : ℝ → ℝ := fun v ↦
      (sys.phi2 (pSharp β₀ (Function.update ν₀ 0 v)) (Function.update ν₀ 0 v) 0 + 1) / v - 1
    have hnum1 : sys.phi2 (pSharp β₀ (Function.update ν₀ 0 1)) (Function.update ν₀ 0 1) 0 + 1 =
        4 := by
      have hup : Function.update ν₀ 0 1 = ν₀ := by ext i; fin_cases i <;> rfl
      rw [hup, FDMANetwork.phi2_def, hbase_vals.1]; norm_num [ν₀, sys]
    have hq_deriv : HasDerivAt qCurve 0 1 := by
      have hd_div := (hd2.add_const (1 : ℝ)).div (hasDerivAt_id (1 : ℝ)) one_ne_zero
      rw [hnum1, id_eq] at hd_div; exact (hd_div.sub_const 1).congr_deriv (by norm_num)
    have hev_pq : qCurve =ᶠ[𝓝 1] pCurve := by
      filter_upwards [Ioi_mem_nhds one_pos] with v hv_pos
      dsimp [qCurve, pCurve]; rw [FDMANetwork.phi2_def, Function.update_self]
      simp only [sys]; field_simp [hv_pos.ne']; ring
    have hp_deriv : HasDerivAt pCurve 0 1 := hq_deriv.congr_of_eventuallyEq hev_pq.symm
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hasDerivAt_iff_tendsto.mp hp_deriv) (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 20000)))
    set v : ℝ := min (1 + δ / 2) (5 / 4)
    have hv_gt1 : 1 < v := lt_min (by linarith) (by norm_num)
    have hv_le54 : v ≤ 5 / 4 := min_le_right _ _
    have hv_dist : dist v 1 < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [min_le_left (1 + δ / 2) (5 / 4)]
    have hquot := hball hv_dist
    simp only [mem_Iio, hpCurve1, smul_eq_mul, mul_zero, sub_zero, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hv_gt1)] at hquot
    have hub := (hregime (β := β₀) (ν := Function.update ν₀ 0 v)
      (by norm_num [β₀]) rfl (by simp; linarith) (by simp [ν₀])).2
      (by simp [β₀]; linarith) (by simp [β₀]; linarith)
    simp only [Function.update_self, β₀] at hub
    have habs_lt : |pCurve v - 3| < (v - 1) * (1 / 20000) := by
      have hm := mul_lt_mul_of_pos_left hquot (sub_pos.mpr hv_gt1)
      rwa [mul_inv_cancel_left₀ (sub_pos.mpr hv_gt1).ne'] at hm
    linarith [(abs_lt.mp habs_lt).1]
  exact ⟨sys, β₀, ν₀, pSharp, BSharp, hwf, hcond1, hcond2, hbdry, hstrict, htend0,
    fun _ ↦ ⟨by norm_num [β₀], by norm_num [ν₀]⟩, hopt_iff, hnot_phi1, hnot_phi2⟩

/-! ### 2. Diagonal-Step Armijo Line-Search Counterexample (§5.1–§5.2) -/

/-- 1-user FDMA network used to refute Armijo residual decrease along diagonal Newton steps. -/
private def algo1Sys : FDMANetwork 1 :=
  { bTotal := 1, channelGain := fun _ ↦ 1, noisePSD := fun _ ↦ 1, eavesdropRate := fun _ ↦ 0,
    minRate := fun _ ↦ 1, circuitPower := fun _ ↦ 1, priorityWeight := fun _ ↦ 1,
    utilityFun := fun _ ↦ type2Utility 1 1 (Real.log 2) }

private lemma algo1Sys_closed_opt (hwf : algo1Sys.IsWellFormed) (hcond1 : algo1Sys.Condition1)
    (hcond2 : algo1Sys.Condition2) (hbdry : algo1Sys.HasBoundaryContinuity)
    (hstrict : ∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (algo1Sys.utilityFun n))
    {β ν : Fin 1 → ℝ} (hβ_pos : 0 < β 0) (hβ_le : β 0 ≤ 1 / 4) (hν_pos : 0 < ν 0) :
    (∀ p B : Fin 1 → ℝ, algo1Sys.IsGlobalOptP3 β ν p B ↔
      p = (fun _ ↦ 1 / Real.sqrt (β 0) - 1) ∧ B = fun _ ↦ 1) ∧
    algo1Sys.phi1 (fun _ ↦ 1 / Real.sqrt (β 0) - 1) (fun _ ↦ 1) β 0 =
      2 * Real.sqrt (β 0) - 1 ∧
    algo1Sys.phi2 (fun _ ↦ 1 / Real.sqrt (β 0) - 1) ν 0 = -1 + ν 0 / Real.sqrt (β 0) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let pClosed : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt (β 0) - 1
  let BClosed : Fin 1 → ℝ := fun _ ↦ 1
  set r : ℝ := Real.sqrt (β 0)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hβ_pos
  have hr_sq : r ^ 2 = β 0 := Real.sq_sqrt hβ_pos.le
  have hr_le_half : r ≤ 1 / 2 := by
    have h1 := Real.sqrt_le_sqrt hβ_le
    have hsq4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rwa [hsq4] at h1
  have hinv_ge2 : 2 ≤ 1 / r := (le_div_iff₀ hr_pos).mpr (by linarith)
  have h1p_eq : 1 + pClosed 0 = 1 / r := by dsimp [pClosed, r]; ring
  have hfeas_c : algo1Sys.IsFeasibleP1 pClosed BClosed := by
    refine ⟨fun _ ↦ by dsimp [pClosed, r]; linarith, fun _ ↦ one_pos, by simp [BClosed, algo1Sys],
      fun n ↦ ?_⟩
    rw [Subsingleton.elim n 0]
    simp only [algo1Sys, FDMANetwork.transmissionRate_def, BClosed, one_mul, div_one, h1p_eq]
    have hlog := Real.logb_le_logb_of_le one_lt_two zero_lt_two hinv_ge2
    rwa [Real.logb_self_eq_one one_lt_two] at hlog
  have hwut_c : algo1Sys.weightedUtility 0 (pClosed 0) 1 = 1 - r := by
    rw [FDMANetwork.weightedUtility_def, FDMANetwork.secrecyRate_def,
      FDMANetwork.transmissionRate_def]
    simp only [type2Utility_def, algo1Sys, one_mul, div_one, sub_zero, Real.logb, h1p_eq]
    have hexp : Real.exp (-Real.log 2 * (Real.log (1 / r) / Real.log 2)) = r := by
      rw [show -Real.log 2 * (Real.log (1 / r) / Real.log 2) = -Real.log (1 / r) by
        field_simp [hlog2_pos.ne'], one_div, Real.log_inv, neg_neg, Real.exp_log hr_pos]
    rw [hexp]
  have hopt_c : algo1Sys.IsGlobalOptP3 β ν pClosed BClosed := by
    refine ⟨hfeas_c, fun p' B' hfeas' ↦ ?_⟩
    have hB_pos : 0 < B' 0 := hfeas'.2.1 0
    have hB_le1 : B' 0 ≤ 1 := by simpa [Fin.sum_univ_one, algo1Sys] using hfeas'.2.2.1
    have hlog_conc : B' 0 * Real.log (1 + p' 0 / B' 0) ≤ Real.log (1 + p' 0) := by
      have hx : 1 + p' 0 / B' 0 ∈ Ioi (0 : ℝ) :=
        add_pos_of_pos_of_nonneg one_pos (div_nonneg (hfeas'.1 0) hB_pos.le)
      have hineq := strictConcaveOn_log_Ioi.concaveOn.2 hx (one_pos : (1 : ℝ) ∈ Ioi 0)
        hB_pos.le (sub_nonneg.mpr hB_le1) (add_sub_cancel (B' 0) 1)
      rw [show B' 0 • (1 + p' 0 / B' 0) + (1 - B' 0) • (1 : ℝ) = 1 + p' 0 by
        simp only [smul_eq_mul]; field_simp [hB_pos.ne']; ring] at hineq
      simpa [smul_eq_mul] using hineq
    have h1p'_pos : 0 < 1 + p' 0 := by linarith [hfeas'.1 0]
    have hexp_lb :
        (1 + p' 0)⁻¹ ≤ Real.exp (-Real.log 2 * algo1Sys.secrecyRate 0 (p' 0) (B' 0)) := by
      have harg_le : -Real.log (1 + p' 0) ≤ -Real.log 2 * algo1Sys.secrecyRate 0 (p' 0) (B' 0) := by
        simp only [FDMANetwork.secrecyRate_def, FDMANetwork.transmissionRate_def, Real.logb,
          algo1Sys, one_mul, sub_zero]
        have hcancel : -Real.log 2 * (B' 0 * (Real.log (1 + p' 0 / B' 0) / Real.log 2)) =
            -(B' 0 * Real.log (1 + p' 0 / B' 0)) := by field_simp [hlog2_pos.ne']
        linarith
      calc (1 + p' 0)⁻¹
          = Real.exp (-Real.log (1 + p' 0)) := by rw [Real.exp_neg, Real.exp_log h1p'_pos]
        _ ≤ Real.exp (-Real.log 2 * algo1Sys.secrecyRate 0 (p' 0) (B' 0)) :=
            Real.exp_le_exp.mpr harg_le
    have hwut' : algo1Sys.weightedUtility 0 (p' 0) (B' 0) ≤ 1 - (1 + p' 0)⁻¹ := by
      simp only [FDMANetwork.weightedUtility_def, type2Utility_def, algo1Sys, one_mul]
      dsimp only [algo1Sys] at hexp_lb
      linarith
    set u : ℝ := p' 0 + 1
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hamgm : 2 * r ≤ 1 / u + β 0 * u := by
      have hsq : 0 ≤ (1 - r * u) ^ 2 / u := by positivity
      rw [← hr_sq]
      linarith [show 1 / u + r ^ 2 * u - 2 * r = (1 - r * u) ^ 2 / u by
        field_simp [hu_pos.ne']; ring]
    have hterm_le :
        algo1Sys.weightedUtility 0 (p' 0) (B' 0) - β 0 * (p' 0 + algo1Sys.circuitPower 0) ≤
          algo1Sys.weightedUtility 0 (pClosed 0) (BClosed 0) -
            β 0 * (pClosed 0 + algo1Sys.circuitPower 0) := by
      dsimp [BClosed]
      rw [hwut_c, show pClosed 0 + algo1Sys.circuitPower 0 = 1 / r by
        simp only [algo1Sys]; linarith [h1p_eq], ← hr_sq]
      have hbr : r ^ 2 * (1 / r) = r := by field_simp [hr_pos.ne']
      have hinv_u : (1 + p' 0)⁻¹ = 1 / u := by dsimp [u]; rw [one_div]; ring_nf
      simp only [algo1Sys]
      change algo1Sys.weightedUtility 0 (p' 0) (B' 0) - r ^ 2 * u ≤ _
      rw [← hr_sq] at hamgm; linarith
    simp only [FDMANetwork.objP3_def, Fin.sum_univ_one, FDMANetwork.parametricTermP3_def]
    exact mul_le_mul_of_nonneg_left hterm_le hν_pos.le
  have hν_all : ∀ n : Fin 1, 0 < ν n := fun n ↦ Subsingleton.elim n 0 ▸ hν_pos
  have hiff : ∀ p B : Fin 1 → ℝ, algo1Sys.IsGlobalOptP3 β ν p B ↔ p = pClosed ∧ B = BClosed :=
    fun p B ↦ ⟨fun h ↦
      algo1Sys.isGlobalOptP3_unique hwf hcond1 hcond2 hstrict hbdry hν_all h hopt_c,
      fun ⟨hp, hB⟩ ↦ hp ▸ hB ▸ hopt_c⟩
  have hphi1_c : algo1Sys.phi1 pClosed BClosed β 0 = 2 * r - 1 := by
    rw [FDMANetwork.phi1_def, show BClosed 0 = 1 from rfl, hwut_c,
      show pClosed 0 + algo1Sys.circuitPower 0 = 1 / r by
        simp only [algo1Sys]; linarith [h1p_eq], ← hr_sq]
    field_simp [hr_pos.ne']; ring
  have hphi2_c : algo1Sys.phi2 pClosed ν 0 = -1 + ν 0 / r := by
    rw [FDMANetwork.phi2_def, show pClosed 0 + algo1Sys.circuitPower 0 = 1 / r by
      simp only [algo1Sys]; linarith [h1p_eq]]
    ring
  exact ⟨hiff, hphi1_c, hphi2_c⟩

private lemma algo1_diagonal_armijo_sq_gap {s : ℝ} (hs1 : 1 < s) (hs10 : s ≤ 10) :
    (-49 / 50 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 <
      ((s - 50) / 50) ^ 2 + ((s ^ 2 - 196 * s + 97) / (196 * s)) ^ 2 := by
  have hs_pos : 0 < s := by linarith
  have hdiff1 : ((s - 50) / 50) ^ 2 - (-49 / 50 : ℝ) ^ 2 = (s - 1) * (s - 99) / 2500 := by ring
  have hdiff2 : ((s ^ 2 - 196 * s + 97) / (196 * s)) ^ 2 - (-1 / 2 : ℝ) ^ 2 =
      (s - 1) * (97 - s) * (294 * s - s ^ 2 - 97) / (38416 * s ^ 2) := by
    field_simp [hs_pos.ne']; ring
  have ht1_lb : -(98 * (s - 1)) / 2500 ≤ (s - 1) * (s - 99) / 2500 := by
    have : -98 ≤ s - 99 := by linarith
    nlinarith
  have hquad_lb : 187 * s ≤ 294 * s - s ^ 2 - 97 := by nlinarith
  have hprod_lb : 1600 * s ^ 2 ≤ (97 - s) * (294 * s - s ^ 2 - 97) := by
    have h1 : 87 * (187 * s) ≤ (97 - s) * (294 * s - s ^ 2 - 97) :=
      mul_le_mul (by linarith) hquad_lb (by positivity) (by linarith)
    nlinarith
  have ht2_lb : (s - 1) * (1600 / 38416) ≤
      (s - 1) * (97 - s) * (294 * s - s ^ 2 - 97) / (38416 * s ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hcomb : ((-49 / 50 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2) +
      (s - 1) * (1600 / 38416 - 98 / 2500) ≤
      ((s - 50) / 50) ^ 2 + ((s ^ 2 - 196 * s + 97) / (196 * s)) ^ 2 := by linarith
  have hpos_gap : 0 < (s - 1) * (1600 / 38416 - 98 / 2500) := mul_pos (by linarith) (by norm_num)
  norm_num at hcomb ⊢; linarith

/-- Explicit 1-user counterexample to the Armijo residual-decrease condition along the repaired
diagonal modified Newton direction: on a well-formed 1-user network satisfying `Condition1`,
`Condition2`, `HasBoundaryContinuity`, strict concavity of $f_0$, and
$\lim_{x \to \infty} f_0'(x) = 0$, there exist positive parameters $(\bm{\beta}_0, \bm{\nu}_0)$
with unique $\mathbb{P}_3$-maximizer $(\bm{p}_0, \bm{B}_0)$ and nonzero residual norm such that for
every backtracking factor $\xi \in (0, 1)$, every Armijo parameter $\epsilon \in (0, 1)$, and every
$J \in \mathbb{N}$, the trial parameters $\bm{\beta}_J = \mathrm{newtonStepBeta}(\bm{p}_0,
\bm{B}_0, \bm{\beta}_0, \xi^J)$ and $\bm{\nu}_J = \mathrm{newtonStepNu}(\bm{p}_0, \bm{\nu}_0,
\xi^J)$ remain strictly positive, admit a unique $\mathbb{P}_3$-maximizer $(\bm{p}_J, \bm{B}_J)$,
and strictly increase the residual norm:
$(1 - \xi^J \epsilon) \|\bm{\phi}_0\|_2 < \|\bm{\phi}_0\|_2 < \|\bm{\phi}_J\|_2$. -/
theorem exists_counterexample_algo1_diagonal_armijo :
    ∃ (sys : FDMANetwork 1) (p₀ B₀ β₀ ν₀ : Fin 1 → ℝ),
      sys.IsWellFormed ∧ sys.Condition1 ∧ sys.Condition2 ∧ sys.HasBoundaryContinuity ∧
      (∀ n : Fin 1, StrictConcaveOn ℝ (Ioi (0 : ℝ)) (sys.utilityFun n)) ∧
      (∀ n : Fin 1, Tendsto (deriv (sys.utilityFun n)) atTop (𝓝 0)) ∧
      (∀ n : Fin 1, 0 < β₀ n ∧ 0 < ν₀ n) ∧
      (∀ p B : Fin 1 → ℝ, sys.IsGlobalOptP3 β₀ ν₀ p B ↔ p = p₀ ∧ B = B₀) ∧
      sys.residualNorm p₀ B₀ β₀ ν₀ ≠ 0 ∧
      ∀ ⦃ξ ε : ℝ⦄, ξ ∈ Ioo (0 : ℝ) 1 → ε ∈ Ioo (0 : ℝ) 1 → ∀ J : ℕ,
        let βJ := sys.newtonStepBeta p₀ B₀ β₀ (ξ ^ J)
        let νJ := sys.newtonStepNu p₀ ν₀ (ξ ^ J)
        (∀ n : Fin 1, 0 < βJ n ∧ 0 < νJ n) ∧
        ∃ pJ BJ : Fin 1 → ℝ,
          (∀ p B : Fin 1 → ℝ, sys.IsGlobalOptP3 βJ νJ p B ↔ p = pJ ∧ B = BJ) ∧
          sys.residualNorm p₀ B₀ β₀ ν₀ < sys.residualNorm pJ BJ βJ νJ ∧
          (1 - ξ ^ J * ε) * sys.residualNorm p₀ B₀ β₀ ν₀ < sys.residualNorm pJ BJ βJ νJ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hwf : algo1Sys.IsWellFormed :=
    ⟨one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos, fun _ ↦ one_pos⟩
  have hcond1 : algo1Sys.Condition1 :=
    algo1Sys.condition1_of_eavesdropRate_eq_zero (fun _ ↦ rfl) (fun _ ↦ one_pos)
  obtain ⟨hcond2, hstrict, hcont0, htend0⟩ :=
    algo1Sys.strictConcave_and_tendsto_zero_of_heterogeneous_utilities fun _ ↦
      Or.inr (Or.inl ⟨1, 1, Real.log 2, one_pos, hlog2_pos, rfl⟩)
  have hbdry : algo1Sys.HasBoundaryContinuity := fun n ↦ Or.inr (hcont0 n)
  let β₀ : Fin 1 → ℝ := fun _ ↦ 1 / 10000
  let ν₀ : Fin 1 → ℝ := fun _ ↦ 1 / 200
  let p₀ : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt (β₀ 0) - 1
  let B₀ : Fin 1 → ℝ := fun _ ↦ 1
  have hsqrt0 : Real.sqrt (β₀ 0) = 1 / 100 := by
    dsimp [β₀]
    rw [show (1 / 10000 : ℝ) = (1 / 100) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp₀_val : p₀ 0 = 99 := by dsimp [p₀]; rw [hsqrt0]; norm_num
  obtain ⟨hopt0_iff, hphi1_0, hphi2_0⟩ := algo1Sys_closed_opt hwf hcond1 hcond2 hbdry hstrict
    (β := β₀) (ν := ν₀) (by norm_num [β₀]) (by norm_num [β₀]) (by norm_num [ν₀])
  have hphi1_0_val : algo1Sys.phi1 p₀ B₀ β₀ 0 = -49 / 50 := by
    dsimp [p₀, B₀]; rw [hphi1_0, hsqrt0]; norm_num
  have hphi2_0_val : algo1Sys.phi2 p₀ ν₀ 0 = -1 / 2 := by
    dsimp [p₀]; rw [hphi2_0, hsqrt0]; norm_num [ν₀]
  have hsq0_val : algo1Sys.residualSqNorm p₀ B₀ β₀ ν₀ = 3026 / 2500 := by
    rw [FDMANetwork.residualSqNorm_def, Fin.sum_univ_one, hphi1_0_val, hphi2_0_val]; norm_num
  have hres0_pos : 0 < algo1Sys.residualNorm p₀ B₀ β₀ ν₀ := by
    rw [FDMANetwork.residualNorm_def, hsq0_val]; positivity
  refine ⟨algo1Sys, p₀, B₀, β₀, ν₀, hwf, hcond1, hcond2, hbdry, hstrict, htend0,
    fun n ↦ by rw [Subsingleton.elim n 0]; norm_num [β₀, ν₀], hopt0_iff, hres0_pos.ne', ?_⟩
  intro ξ ε hξ hε J
  set t : ℝ := ξ ^ J
  have ht_pos : 0 < t := pow_pos hξ.1 J
  have ht_le1 : t ≤ 1 := pow_le_one₀ hξ.1.le hξ.2.le
  let βJ : Fin 1 → ℝ := algo1Sys.newtonStepBeta p₀ B₀ β₀ t
  let νJ : Fin 1 → ℝ := algo1Sys.newtonStepNu p₀ ν₀ t
  have hβJ_val : βJ 0 = (1 + 98 * t) / 10000 := by
    dsimp [βJ]; rw [FDMANetwork.newtonStepBeta_def, hphi1_0_val, hp₀_val]
    simp only [β₀, algo1Sys]; ring
  have hνJ_val : νJ 0 = (1 + t) / 200 := by
    dsimp [νJ]; rw [FDMANetwork.newtonStepNu_def, hphi2_0_val, hp₀_val]
    simp only [ν₀, algo1Sys]; ring
  have hβJ_pos : 0 < βJ 0 := by rw [hβJ_val]; positivity
  have hβJ_le : βJ 0 ≤ 1 / 4 := by rw [hβJ_val]; linarith
  have hνJ_pos : 0 < νJ 0 := by rw [hνJ_val]; positivity
  obtain ⟨hoptJ_iff, hphi1_J, hphi2_J⟩ :=
    algo1Sys_closed_opt hwf hcond1 hcond2 hbdry hstrict (β := βJ) (ν := νJ) hβJ_pos hβJ_le hνJ_pos
  set s : ℝ := Real.sqrt (1 + 98 * t)
  have hs_sq : s ^ 2 = 1 + 98 * t := Real.sq_sqrt (by positivity)
  have hs_gt1 : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hs_le10 : s ≤ 10 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10)]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hs_pos : 0 < s := by linarith
  have hsqrtJ : Real.sqrt (βJ 0) = s / 100 := by
    have h100 : Real.sqrt (10000 : ℝ) = 100 := by
      rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hβJ_val, Real.sqrt_div (by positivity), h100]
  let pJ : Fin 1 → ℝ := fun _ ↦ 1 / Real.sqrt (βJ 0) - 1
  let BJ : Fin 1 → ℝ := fun _ ↦ 1
  have hphi1_J_s : algo1Sys.phi1 pJ BJ βJ 0 = (s - 50) / 50 := by
    dsimp [pJ, BJ]; rw [hphi1_J, hsqrtJ]; ring
  have hphi2_J_s : algo1Sys.phi2 pJ νJ 0 = (s ^ 2 - 196 * s + 97) / (196 * s) := by
    have ht_s : t = (s ^ 2 - 1) / 98 := by linarith
    dsimp [pJ]; rw [hphi2_J, hνJ_val, hsqrtJ, ht_s]; field_simp [hs_pos.ne']; ring
  have hsq_lt : algo1Sys.residualSqNorm p₀ B₀ β₀ ν₀ < algo1Sys.residualSqNorm pJ BJ βJ νJ := by
    rw [hsq0_val, FDMANetwork.residualSqNorm_def, Fin.sum_univ_one, hphi1_J_s, hphi2_J_s,
      show (3026 / 2500 : ℝ) = (-49 / 50 : ℝ) ^ 2 + (-1 / 2 : ℝ) ^ 2 by norm_num]
    exact algo1_diagonal_armijo_sq_gap hs_gt1 hs_le10
  have hnorm_lt : algo1Sys.residualNorm p₀ B₀ β₀ ν₀ < algo1Sys.residualNorm pJ BJ βJ νJ := by
    rw [FDMANetwork.residualNorm_def, FDMANetwork.residualNorm_def]
    exact Real.sqrt_lt_sqrt (by rw [hsq0_val]; positivity) hsq_lt
  have harmijo_fail :
      (1 - t * ε) * algo1Sys.residualNorm p₀ B₀ β₀ ν₀ < algo1Sys.residualNorm pJ BJ βJ νJ :=
    (mul_lt_of_lt_one_left hres0_pos (sub_lt_self 1 (mul_pos ht_pos hε.1))).trans hnorm_lt
  exact ⟨fun n ↦ by rw [Subsingleton.elim n 0]; exact ⟨hβJ_pos, hνJ_pos⟩,
    pJ, BJ, hoptJ_iff, hnorm_lt, harmijo_fail⟩

end Papers.arxiv_2303_04683
