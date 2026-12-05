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

public import Papers.arxiv_2311_06849.SturmLiouvilleBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Real Energy Estimates for Sturm-Liouville Systems

This module establishes uniform real energy estimates for the second-order Sturm-Liouville
operator $-(\alpha w')' + \beta w = g$ on $[0, 1]$ without requiring $V^{(3)}$ or $V^{(4)}$
bounds when $g = -V^{(4)}$, using the shift $u = w - V'' / \alpha$ and $q = \alpha w' - V^{(3)}$.

## Main declarations

- `contDiffOn_iteratedDerivWithin`: smoothness of within-interval iterated derivatives.
- `sturmLiouville_real_bound_of_bounded`: energy estimate for bounded smooth forcing $g$.
- `sturmLiouville_real_bound_of_fourthDeriv`: energy estimate for $g = -V^{(4)}$ depending only on
  $\|V''\|_{\infty, I}$.

## Source correspondence

- Supports Section 3.2 (`\label{thm:main0}`) outer asymptotic regularity bounds.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Interval NNReal Topology
open Filter MeasureTheory Set

public section

/-- Smoothness of within-interval iterated derivatives on a `UniqueDiffOn` set. -/
theorem contDiffOn_iteratedDerivWithin {f : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ ⊤ f s) : ∀ k : ℕ, ContDiffOn ℝ ⊤ (iteratedDerivWithin k f s) s
  | 0 => by simpa using hf
  | k + 1 => by
      rw [iteratedDerivWithin_succ]
      exact (contDiffOn_iteratedDerivWithin hs hf k).derivWithin hs (by simp)

private lemma sl_coeff_bounds {α β : ℝ → ℝ} {Cα γα Cβ γβ : ℝ}
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ) :
    (∀ x ∈ Icc (0 : ℝ) 1, |α x| ≤ Cα) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |derivWithin α (Icc (0 : ℝ) 1) x| ≤ Cα * γα) ∧
    (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ Cβ) := by
  have hs : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  refine ⟨fun x hx ↦ (abs_le_supNormI hα.contDiffOn.continuousOn hx).trans
      (by simpa using hα.bound 0),
    fun x hx ↦ ?_,
    fun x hx ↦ (abs_le_supNormI hβ.contDiffOn.continuousOn hx).trans
      (by simpa using hβ.bound 0)⟩
  have h1 := abs_le_supNormI (hα.contDiffOn.continuousOn_derivWithin hs (by simp)) hx
  simpa [iteratedDerivWithin_one] using h1.trans (by simpa using hα.bound 1)

private lemma sl_energy_amgm {φ' : ℝ → ℝ} {αmin K : ℝ}
    (hαmin : 0 < αmin) (hK : 0 ≤ K) (hφ' : ContinuousOn φ' (Icc (0 : ℝ) 1))
    (henergy : αmin * (∫ x in (0 : ℝ)..1, φ' x ^ 2) ≤ K * ∫ x in (0 : ℝ)..1, |φ' x|) :
    ∫ x in (0 : ℝ)..1, |φ' x| ≤ K / αmin := by
  set I₁ : ℝ := ∫ x in (0 : ℝ)..1, |φ' x|
  set I₂ : ℝ := ∫ x in (0 : ℝ)..1, φ' x ^ 2
  have hamg : K * I₁ ≤ K ^ 2 / (2 * αmin) + (αmin / 2) * I₂ := by
    have h_pt : ∫ x in (0 : ℝ)..1, (K * |φ' x|) ≤
        ∫ x in (0 : ℝ)..1, (K ^ 2 / (2 * αmin) + (αmin / 2) * φ' x ^ 2) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul hφ'.abs).intervalIntegrable_of_Icc zero_le_one)
        ((continuousOn_const.add (continuousOn_const.mul (hφ'.pow 2))).intervalIntegrable_of_Icc
          zero_le_one) fun x _ ↦ ?_
      have hsq : 0 ≤ (K - αmin * |φ' x|) ^ 2 / (2 * αmin) := by positivity
      calc K * |φ' x| ≤ K * |φ' x| + (K - αmin * |φ' x|) ^ 2 / (2 * αmin) := by linarith
        _ = K ^ 2 / (2 * αmin) + (αmin / 2) * φ' x ^ 2 := by
            rw [← sq_abs (φ' x)]; field_simp [hαmin.ne']; ring
    rw [intervalIntegral.integral_const_mul K (fun x ↦ |φ' x|),
      intervalIntegral.integral_add (f := fun _ ↦ K ^ 2 / (2 * αmin))
        (g := fun x ↦ (αmin / 2) * φ' x ^ 2) intervalIntegrable_const
        ((continuousOn_const.mul (hφ'.pow 2)).intervalIntegrable_of_Icc zero_le_one),
      intervalIntegral.integral_const_mul (αmin / 2) (fun x ↦ φ' x ^ 2)] at h_pt
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h_pt
    exact h_pt
  have hI₂ : I₂ ≤ (K / αmin) ^ 2 := by
    have h1 : (αmin / 2) * I₂ ≤ K ^ 2 / (2 * αmin) := by linarith
    have h2 := (le_div_iff₀' (show 0 < αmin / 2 by positivity)).mpr h1
    exact h2.trans (by field_simp [hαmin.ne']; rfl)
  set M₀ : ℝ := K / αmin
  have hM₀_nn : 0 ≤ M₀ := by positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set μ : ℝ := M₀ + δ
  have hμ : 0 < μ := by linarith
  have h_pt : I₁ ≤ ∫ x in (0 : ℝ)..1, (μ / 2 + φ' x ^ 2 / (2 * μ)) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hφ'.abs.intervalIntegrable_of_Icc
      zero_le_one) ((continuousOn_const.add ((hφ'.pow 2).div_const _)).intervalIntegrable_of_Icc
      zero_le_one) fun x _ ↦ ?_
    have hsq : 0 ≤ (μ - |φ' x|) ^ 2 / (2 * μ) := by positivity
    calc |φ' x| ≤ |φ' x| + (μ - |φ' x|) ^ 2 / (2 * μ) := by linarith
      _ = μ / 2 + φ' x ^ 2 / (2 * μ) := by
          rw [← sq_abs (φ' x)]; field_simp [hμ.ne']; ring
  rw [intervalIntegral.integral_add (f := fun _ ↦ μ / 2)
    (g := fun x ↦ φ' x ^ 2 / (2 * μ)) intervalIntegrable_const
    (((hφ'.pow 2).div_const (2 * μ)).intervalIntegrable_of_Icc zero_le_one),
    intervalIntegral.integral_div (2 * μ) (fun x ↦ φ' x ^ 2)] at h_pt
  simp only [intervalIntegral.integral_const, sub_zero, one_smul] at h_pt
  have hI₂_div : I₂ / (2 * μ) ≤ M₀ / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]
    calc I₂ * 2 ≤ M₀ ^ 2 * 2 := mul_le_mul_of_nonneg_right hI₂ zero_lt_two.le
      _ = M₀ * (2 * M₀) := by ring
      _ ≤ M₀ * (2 * μ) := mul_le_mul_of_nonneg_left (by linarith) hM₀_nn
  linarith

private lemma sturmLiouville_real_energy_aux {α β w V2 V3 g0 : ℝ → ℝ}
    {Cα γα Cβ αmin M2 Mg0 : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hαmin : 0 < αmin)
    (hM2 : 0 ≤ M2) (_hMg0 : 0 ≤ Mg0)
    (hα : ContDiffOn ℝ ⊤ α (Icc (0 : ℝ) 1)) (hβ : ContDiffOn ℝ ⊤ β (Icc (0 : ℝ) 1))
    (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    (hV2_cont : ContinuousOn V2 (Icc (0 : ℝ) 1))
    (hV3_cont : ContinuousOn V3 (Icc (0 : ℝ) 1))
    (hg0_cont : ContinuousOn g0 (Icc (0 : ℝ) 1))
    (hV2_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V2 (V3 x) (Icc (0 : ℝ) 1) x)
    (hq_deriv : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t ↦ α t * derivWithin w (Icc (0 : ℝ) 1) t - V3 t)
        (β x * w x - g0 x) (Icc (0 : ℝ) 1) x)
    (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hα_ub : ∀ x ∈ Icc (0 : ℝ) 1, |α x| ≤ Cα)
    (hα'_ub : ∀ x ∈ Icc (0 : ℝ) 1, |derivWithin α (Icc (0 : ℝ) 1) x| ≤ Cα * γα)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    (hβ_ub : ∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ Cβ)
    (hV2_ub : ∀ x ∈ Icc (0 : ℝ) 1, |V2 x| ≤ M2)
    (hg0_ub : ∀ x ∈ Icc (0 : ℝ) 1, |g0 x| ≤ Mg0) :
    let a₀ := max 1 (3 / αmin)
    let K₁ := 1 + Cβ * a₀ + Cα * a₀ + Cα * γα / αmin
    let Cw := K₁ / αmin + a₀
    let Cq := Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) + (Cβ * Cw + 1)
    let E := |w 0| + |w 1| + M2 + Mg0
    supNormI w ≤ Cw * E ∧
      ∀ x₀ ∈ Icc (0 : ℝ) 1, |α x₀ * derivWithin w (Icc (0 : ℝ) 1) x₀ - V3 x₀| ≤ Cq * E := by
  intro a₀ K₁ Cw Cq E
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have ha₀_ge1 : 1 ≤ a₀ := le_max_left _ _
  have ha₀_3 : 3 / αmin ≤ a₀ := le_max_right _ _
  have ha₀_2 : 2 / αmin ≤ a₀ := le_trans (div_le_div_of_nonneg_right (by norm_num) hαmin.le) ha₀_3
  have hK₁_pos : 0 < K₁ := by dsimp [K₁]; positivity
  have hα_pos : ∀ x ∈ s, 0 < α x := fun x hx ↦ lt_of_lt_of_le hαmin (hα_lb x hx)
  let u : ℝ → ℝ := fun x ↦ w x - V2 x / α x
  let q : ℝ → ℝ := fun x ↦ α x * derivWithin w s x - V3 x
  let ell : ℝ → ℝ := fun x ↦ (1 - x) * u 0 + x * u 1
  let φ : ℝ → ℝ := fun x ↦ u x - ell x
  let u' : ℝ → ℝ := fun x ↦ derivWithin w s x - (V3 x * α x - V2 x * derivWithin α s x) / α x ^ 2
  let φ' : ℝ → ℝ := fun x ↦ u' x - (u 1 - u 0)
  have hu_cont : ContinuousOn u s :=
    hw.continuousOn.sub (hV2_cont.div hα.continuousOn fun x hx ↦ (hα_pos x hx).ne')
  have hell_cont : ContinuousOn ell s := by dsimp [ell]; fun_prop
  have hφ_cont : ContinuousOn φ s := hu_cont.sub hell_cont
  have hu'_cont : ContinuousOn u' s :=
    (hw.continuousOn_derivWithin hs (by simp)).sub
      (((hV3_cont.mul hα.continuousOn).sub
        (hV2_cont.mul (hα.continuousOn_derivWithin hs (by simp)))).div
        (hα.continuousOn.pow 2) fun x hx ↦ pow_ne_zero 2 (hα_pos x hx).ne')
  have hφ'_cont : ContinuousOn φ' s := hu'_cont.sub continuousOn_const
  have hq_cont : ContinuousOn q s :=
    (hα.continuousOn.mul (hw.continuousOn_derivWithin hs (by simp))).sub hV3_cont
  have hφ_0 : φ 0 = 0 := by simp [φ, ell]
  have hφ_1 : φ 1 = 0 := by simp [φ, ell]
  have hu_deriv : ∀ x ∈ s, HasDerivWithinAt u (u' x) s x := fun x hx ↦
    ((hw.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x hx).hasDerivWithinAt.sub
      (HasDerivWithinAt.fun_div (hV2_deriv x hx)
        ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x hx).hasDerivWithinAt
        (hα_pos x hx).ne')
  have hell_deriv : ∀ x ∈ s, HasDerivWithinAt ell (u 1 - u 0) s x := fun x _ ↦ by
    have hd : HasDerivAt ell (-1 * u 0 + 1 * u 1) x := by
      simpa [ell] using (((hasDerivAt_id x).const_sub 1).mul_const (u 0)).fun_add
        ((hasDerivAt_id x).mul_const (u 1))
    convert hd.hasDerivWithinAt using 1; ring
  have hφ_deriv : ∀ x ∈ s, HasDerivWithinAt φ (φ' x) s x :=
    fun x hx ↦ (hu_deriv x hx).sub (hell_deriv x hx)
  have hq_rel : ∀ x ∈ s, q x = α x * u' x - (derivWithin α s x / α x) * V2 x := fun x hx ↦ by
    dsimp [q, u']; field_simp [(hα_pos x hx).ne']; ring
  have hu_pt : ∀ x ∈ s, |u x| ≤ |w x| + M2 / αmin := fun x hx ↦ by
    have hdiv : |V2 x / α x| ≤ M2 / αmin := by
      rw [abs_div, abs_of_pos (hα_pos x hx)]
      exact div_le_div₀ hM2 (hV2_ub x hx) hαmin (hα_lb x hx)
    calc |u x| ≤ |w x| + |V2 x / α x| := by
          simpa [u, sub_eq_add_neg] using abs_add_le (w x) (-(V2 x / α x))
      _ ≤ |w x| + M2 / αmin := by linarith
  have hu0_ub := hu_pt 0 (left_mem_Icc.mpr zero_le_one)
  have hu1_ub := hu_pt 1 (right_mem_Icc.mpr zero_le_one)
  have hell_ub : ∀ x ∈ s, |ell x| ≤ |w 0| + |w 1| + 2 * (M2 / αmin) := fun x hx ↦ by
    calc |ell x| ≤ (1 - x) * |u 0| + x * |u 1| := by
          calc |(1 - x) * u 0 + x * u 1| ≤ |(1 - x) * u 0| + |x * u 1| := abs_add_le _ _
            _ = (1 - x) * |u 0| + x * |u 1| := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2), abs_of_nonneg hx.1]
      _ ≤ 1 * |u 0| + 1 * |u 1| := by
          exact add_le_add (mul_le_mul_of_nonneg_right (by linarith [hx.1]) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _))
      _ ≤ |w 0| + |w 1| + 2 * (M2 / αmin) := by linarith
  have h_mul2 : 2 * (M2 / αmin) ≤ a₀ * M2 := by
    rw [show 2 * (M2 / αmin) = (2 / αmin) * M2 by ring]
    exact mul_le_mul_of_nonneg_right ha₀_2 hM2
  have h_mul3 : 3 * (M2 / αmin) ≤ a₀ * M2 := by
    rw [show 3 * (M2 / αmin) = (3 / αmin) * M2 by ring]
    exact mul_le_mul_of_nonneg_right ha₀_3 hM2
  have h_w01 : |w 0| + |w 1| ≤ a₀ * (|w 0| + |w 1|) := le_mul_of_one_le_left (by positivity) ha₀_ge1
  have hu10_ub : |u 1 - u 0| ≤ a₀ * E := by
    have : a₀ * (|w 0| + |w 1|) + a₀ * M2 ≤ a₀ * E := by
      dsimp [E]; nlinarith [show 0 ≤ a₀ by positivity, _hMg0]
    linarith [abs_sub (u 1) (u 0)]
  have hshift_ub : ∀ x ∈ s, |ell x + V2 x / α x| ≤ a₀ * E := fun x hx ↦ by
    have hdiv : |V2 x / α x| ≤ M2 / αmin := by
      rw [abs_div, abs_of_pos (hα_pos x hx)]
      exact div_le_div₀ hM2 (hV2_ub x hx) hαmin (hα_lb x hx)
    have : a₀ * (|w 0| + |w 1|) + a₀ * M2 ≤ a₀ * E := by
      dsimp [E]; nlinarith [show 0 ≤ a₀ by positivity, _hMg0]
    linarith [abs_add_le (ell x) (V2 x / α x), hell_ub x hx]
  set I₁ : ℝ := ∫ t in (0 : ℝ)..1, |φ' t|
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hφ_pt : ∀ x ∈ s, |φ x| ≤ I₁ := fun x hx ↦ by
    have hftc : ∫ t in (0 : ℝ)..x, φ' t = φ x - φ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
        (hφ_cont.mono (Icc_subset_Icc_right hx.2))
        (fun t ht ↦ (hφ_deriv t (Icc_subset_Icc_right hx.2 (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2)))
        ((hφ'_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    rw [hφ_0, sub_zero] at hftc
    calc |φ x| = |∫ t in (0 : ℝ)..x, φ' t| := by rw [hftc]
      _ ≤ ∫ t in (0 : ℝ)..x, |φ' t| := intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ I₁ := intervalIntegral.integral_mono_interval (le_refl 0) hx.1 hx.2
          (Eventually.of_forall fun _ ↦ abs_nonneg _)
          (hφ'_cont.abs.intervalIntegrable_of_Icc zero_le_one)
  have hibp_0 : ∫ x in (0 : ℝ)..1, ((β x * w x - g0 x) * φ x + q x * φ' x) = 0 := by
    have hprod_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun t ↦ q t * φ t) ((β x * w x - g0 x) * φ x + q x * φ' x) x :=
      fun x hx ↦ ((hq_deriv x (Ioo_subset_Icc_self hx)).fun_mul
        (hφ_deriv x (Ioo_subset_Icc_self hx))).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hcont_int : ContinuousOn (fun x ↦ (β x * w x - g0 x) * φ x + q x * φ' x) s :=
      (((hβ.continuousOn.mul hw.continuousOn).sub hg0_cont).mul hφ_cont).add
        (hq_cont.mul hφ'_cont)
    simpa [hφ_0, hφ_1] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      (hq_cont.mul hφ_cont) hprod_deriv (hcont_int.intervalIntegrable_of_Icc zero_le_one)
  have henergy : αmin * (∫ t in (0 : ℝ)..1, φ' t ^ 2) ≤ (K₁ * E) * I₁ := by
    let lhsFn : ℝ → ℝ := fun x ↦ α x * φ' x ^ 2 + β x * φ x ^ 2
    let rhsFn : ℝ → ℝ := fun x ↦
      g0 x * φ x - β x * (ell x + V2 x / α x) * φ x -
        (α x * (u 1 - u 0) - (derivWithin α s x / α x) * V2 x) * φ' x
    have hi_lhs : IntervalIntegrable lhsFn volume 0 1 :=
      ((hα.continuousOn.mul (hφ'_cont.pow 2)).add
        (hβ.continuousOn.mul (hφ_cont.pow 2))).intervalIntegrable_of_Icc zero_le_one
    have hi_rhs : IntervalIntegrable rhsFn volume 0 1 :=
      ((((hg0_cont.mul hφ_cont).sub ((hβ.continuousOn.mul (hell_cont.add
        (hV2_cont.div hα.continuousOn fun x hx ↦ (hα_pos x hx).ne'))).mul hφ_cont)).sub
        (((hα.continuousOn.mul continuousOn_const).sub
          (((hα.continuousOn_derivWithin hs (by simp)).div hα.continuousOn
            fun x hx ↦ (hα_pos x hx).ne').mul hV2_cont)).mul hφ'_cont)).intervalIntegrable_of_Icc
        zero_le_one)
    have h_eq : ∫ x in (0 : ℝ)..1, lhsFn x = ∫ x in (0 : ℝ)..1, rhsFn x := by
      have hdiff_zero : ∫ x in (0 : ℝ)..1, (lhsFn x - rhsFn x) = 0 := by
        calc ∫ x in (0 : ℝ)..1, (lhsFn x - rhsFn x)
            = ∫ x in (0 : ℝ)..1, ((β x * w x - g0 x) * φ x + q x * φ' x) := by
                refine intervalIntegral.integral_congr fun x hx ↦ ?_
                rw [uIcc_of_le zero_le_one] at hx
                have hw_eq : w x = φ x + (ell x + V2 x / α x) := by dsimp [φ, u]; ring
                have hu'_eq : u' x = φ' x + (u 1 - u 0) := by dsimp [φ']; ring
                rw [hq_rel x hx, hw_eq, hu'_eq]; dsimp [lhsFn, rhsFn]; ring
          _ = 0 := hibp_0
      linarith [(intervalIntegral.integral_sub hi_lhs hi_rhs).symm]
    have h_lhs : αmin * (∫ t in (0 : ℝ)..1, φ' t ^ 2) ≤ ∫ x in (0 : ℝ)..1, lhsFn x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        ((continuousOn_const.mul (hφ'_cont.pow 2)).intervalIntegrable_of_Icc zero_le_one)
        hi_lhs fun x hx ↦ ?_
      have h1 := mul_le_mul_of_nonneg_right (hα_lb x hx) (sq_nonneg (φ' x))
      have h2 := mul_nonneg (hβ_lb x hx) (sq_nonneg (φ x))
      dsimp [lhsFn]; linarith
    have hMg0_E : Mg0 ≤ E := by
      dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1), hM2]
    have hM2_E : M2 ≤ E := by
      dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1), _hMg0]
    have h_rhs : ∫ x in (0 : ℝ)..1, rhsFn x ≤ (K₁ * E) * I₁ := by
      have h_int : ∫ x in (0 : ℝ)..1, rhsFn x ≤
          ∫ x in (0 : ℝ)..1,
            ((1 + Cβ * a₀) * E * I₁ + (Cα * a₀ + Cα * γα / αmin) * E * |φ' x|) := by
        refine intervalIntegral.integral_mono_on zero_le_one hi_rhs
          ((continuousOn_const.add (continuousOn_const.mul hφ'_cont.abs)).intervalIntegrable_of_Icc
            zero_le_one) fun x hx ↦ ?_
        have h1 : g0 x * φ x ≤ E * I₁ := by
          refine (le_abs_self _).trans ?_; rw [abs_mul]
          exact mul_le_mul ((hg0_ub x hx).trans hMg0_E) (hφ_pt x hx) (abs_nonneg _) hE_nn
        have h2 : -(β x * (ell x + V2 x / α x) * φ x) ≤ Cβ * a₀ * E * I₁ := by
          refine (neg_le_abs _).trans ?_; rw [abs_mul, abs_mul]
          exact (mul_le_mul (mul_le_mul (hβ_ub x hx) (hshift_ub x hx) (abs_nonneg _) hCβ.le)
            (hφ_pt x hx) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h3 : -((α x * (u 1 - u 0) - (derivWithin α s x / α x) * V2 x) * φ' x) ≤
            (Cα * a₀ + Cα * γα / αmin) * E * |φ' x| := by
          refine (neg_le_abs _).trans ?_; rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          have h3a : |α x * (u 1 - u 0)| ≤ Cα * a₀ * E := by
            rw [abs_mul]
            exact (mul_le_mul (hα_ub x hx) hu10_ub (abs_nonneg _) hCα.le).trans_eq (by ring)
          have h3b : |(derivWithin α s x / α x) * V2 x| ≤ (Cα * γα / αmin) * E := by
            rw [abs_mul, abs_div, abs_of_pos (hα_pos x hx)]
            calc |derivWithin α s x| / α x * |V2 x|
                ≤ ((Cα * γα) / αmin) * M2 := by
                  gcongr; exacts [hα'_ub x hx, hα_lb x hx, hV2_ub x hx]
              _ ≤ (Cα * γα / αmin) * E := by gcongr
          exact ((abs_sub _ _).trans (add_le_add h3a h3b)).trans_eq (by ring)
        dsimp [rhsFn]; linarith
      have h_eval : ∫ x in (0 : ℝ)..1,
          ((1 + Cβ * a₀) * E * I₁ + (Cα * a₀ + Cα * γα / αmin) * E * |φ' x|) = K₁ * E * I₁ := by
        rw [intervalIntegral.integral_add (f := fun _ ↦ (1 + Cβ * a₀) * E * I₁)
          (g := fun x ↦ (Cα * a₀ + Cα * γα / αmin) * E * |φ' x|) intervalIntegrable_const
          ((continuousOn_const.mul hφ'_cont.abs).intervalIntegrable_of_Icc zero_le_one),
          intervalIntegral.integral_const_mul ((Cα * a₀ + Cα * γα / αmin) * E) (fun x ↦ |φ' x|)]
        simp only [intervalIntegral.integral_const, sub_zero, one_smul]
        change (1 + Cβ * a₀) * E * I₁ + (Cα * a₀ + Cα * γα / αmin) * E * I₁ = K₁ * E * I₁
        dsimp [K₁]; ring
      linarith
    linarith
  have hI₁_bound : I₁ ≤ K₁ * E / αmin :=
    sl_energy_amgm hαmin (by positivity) hφ'_cont henergy
  have hw_bound : supNormI w ≤ Cw * E := by
    apply supNormI_le (by dsimp [Cw]; positivity)
    intro x hx
    have hw_eq : w x = φ x + (ell x + V2 x / α x) := by dsimp [φ, u]; ring
    calc |w x| ≤ |φ x| + |ell x + V2 x / α x| := by rw [hw_eq]; exact abs_add_le _ _
      _ ≤ K₁ * E / αmin + a₀ * E := add_le_add ((hφ_pt x hx).trans hI₁_bound) (hshift_ub x hx)
      _ = Cw * E := by dsimp [Cw]; ring
  have hq_ftc : ∀ a b : ℝ, a ∈ s → b ∈ s → a ≤ b →
      ∫ t in a..b, (β t * w t - g0 t) = q b - q a := fun a b ha hb hab ↦
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hq_cont.mono (Icc_subset_Icc ha.1 hb.2))
      (fun t ht ↦ (hq_deriv t (Icc_subset_Icc ha.1 hb.2 (Ioo_subset_Icc_self ht))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt ha.1 ht.1) (lt_of_lt_of_le ht.2 hb.2)))
      ((((hβ.continuousOn.mul hw.continuousOn).sub hg0_cont).mono
        (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable_of_Icc hab)
  have hq_int_bd : ∀ t ∈ s, |∫ r in (0 : ℝ)..t, (β r * w r - g0 r)| ≤ (Cβ * Cw + 1) * E := by
    intro t ht
    have hcont_r : ContinuousOn (fun r ↦ β r * w r - g0 r) (Icc (0 : ℝ) t) :=
      ((hβ.continuousOn.mul hw.continuousOn).sub hg0_cont).mono (Icc_subset_Icc_right ht.2)
    have hMg0_E : Mg0 ≤ E := by
      dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1), hM2]
    calc |∫ r in (0 : ℝ)..t, (β r * w r - g0 r)|
        ≤ ∫ r in (0 : ℝ)..t, |β r * w r - g0 r| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ _ in (0 : ℝ)..t, ((Cβ * Cw + 1) * E) :=
          intervalIntegral.integral_mono_on ht.1
            (hcont_r.abs.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const fun r hr ↦ by
              have hrs := Icc_subset_Icc_right ht.2 hr
              have hwr : |w r| ≤ Cw * E := (abs_le_supNormI hw.continuousOn hrs).trans hw_bound
              have hgr := (hg0_ub r hrs).trans hMg0_E
              calc |β r * w r - g0 r| ≤ |β r| * |w r| + |g0 r| := by
                    simpa [abs_mul] using abs_sub (β r * w r) (g0 r)
                _ ≤ Cβ * (Cw * E) + E := by gcongr; exact hβ_ub r hrs
                _ = (Cβ * Cw + 1) * E := by ring
      _ = (Cβ * Cw + 1) * E * t := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ (Cβ * Cw + 1) * E * 1 := by
          refine mul_le_mul_of_nonneg_left ht.2 (by dsimp [Cw]; positivity)
      _ = (Cβ * Cw + 1) * E := mul_one _
  have hq0_bound : |q 0| ≤
      Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E := by
    have hcont_inv : ContinuousOn (fun t ↦ (1 : ℝ) / α t) s :=
      continuousOn_const.div hα.continuousOn fun t ht ↦ (hα_pos t ht).ne'
    have hcont_V2_div : ContinuousOn (fun t ↦ V2 t / α t) s :=
      hV2_cont.div hα.continuousOn fun t ht ↦ (hα_pos t ht).ne'
    have hcont_V3_div : ContinuousOn (fun t ↦ V3 t / α t) s :=
      hV3_cont.div hα.continuousOn fun t ht ↦ (hα_pos t ht).ne'
    have hcont_α'V2 : ContinuousOn (fun t ↦ (derivWithin α s t / α t ^ 2) * V2 t) s :=
      (((hα.continuousOn_derivWithin hs (by simp)).div (hα.continuousOn.pow 2)
        fun t ht ↦ pow_ne_zero 2 (hα_pos t ht).ne').mul hV2_cont)
    have hcont_qrem : ContinuousOn (fun t ↦ (q t - q 0) / α t) s :=
      (hq_cont.sub continuousOn_const).div hα.continuousOn fun t ht ↦ (hα_pos t ht).ne'
    have hV2_ibp : ∫ t in (0 : ℝ)..1, V3 t / α t =
        (V2 1 / α 1 - V2 0 / α 0) + ∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t := by
      have hd : ∀ t ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun r ↦ V2 r / α r)
            (V3 t / α t - (derivWithin α s t / α t ^ 2) * V2 t) t := fun t ht ↦ by
        have hts := Ioo_subset_Icc_self ht
        have hα_d := ((hα.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero t
          hts).hasDerivWithinAt
        refine ((HasDerivWithinAt.fun_div (hV2_deriv t hts) hα_d (hα_pos t hts).ne').hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_
        field_simp [(hα_pos t hts).ne']; ring
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont_V2_div hd
        ((hcont_V3_div.sub hcont_α'V2).intervalIntegrable_of_Icc zero_le_one)
      rw [intervalIntegral.integral_sub (hcont_V3_div.intervalIntegrable_of_Icc zero_le_one)
        (hcont_α'V2.intervalIntegrable_of_Icc zero_le_one)] at heq
      linarith
    have hw_ftc : w 1 - w 0 = ∫ t in (0 : ℝ)..1, derivWithin w s t := by
      have hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (derivWithin w s t) t := fun t ht ↦
        (((hw.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero t
          (Ioo_subset_Icc_self ht)).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hw.continuousOn hd
        ((hw.continuousOn_derivWithin hs (by simp)).intervalIntegrable_of_Icc zero_le_one)).symm
    have hw_split : ∫ t in (0 : ℝ)..1, derivWithin w s t =
        q 0 * (∫ t in (0 : ℝ)..1, (1 : ℝ) / α t) + (∫ t in (0 : ℝ)..1, V3 t / α t) +
          ∫ t in (0 : ℝ)..1, (q t - q 0) / α t := by
      have hi1 : IntervalIntegrable (fun t ↦ q 0 * ((1 : ℝ) / α t)) volume 0 1 :=
        (continuousOn_const.mul hcont_inv).intervalIntegrable_of_Icc zero_le_one
      have hi2 := hcont_V3_div.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      have hi3 := hcont_qrem.intervalIntegrable_of_Icc (μ := volume) zero_le_one
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2,
        ← intervalIntegral.integral_add (hi1.add hi2) hi3]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le zero_le_one] at ht
      have hq_def : q t = α t * derivWithin w s t - V3 t := rfl
      rw [hq_def]; field_simp [(hα_pos t ht).ne']; ring
    have hinv_lb : 1 / Cα ≤ ∫ t in (0 : ℝ)..1, (1 : ℝ) / α t := by
      have h1 : ∫ _ in (0 : ℝ)..1, (1 : ℝ) / Cα = 1 / Cα := by simp
      rw [← h1]
      refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (hcont_inv.intervalIntegrable_of_Icc zero_le_one) fun t ht ↦
          div_le_div_of_nonneg_left zero_le_one (hα_pos t ht) (abs_le.mp (hα_ub t ht)).2
    have hM2_E : M2 ≤ E := by dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1), _hMg0]
    have hbnd_w : |w 1 - w 0| ≤ E := by
      calc |w 1 - w 0| ≤ |w 1| + |w 0| := abs_sub _ _
        _ ≤ E := by dsimp [E]; linarith
    have hbnd_V2_end : |V2 1 / α 1 - V2 0 / α 0| ≤ (2 / αmin) * E := by
      have hpt : ∀ x ∈ s, |V2 x / α x| ≤ (1 / αmin) * E := fun x hx ↦ by
        rw [abs_div, abs_of_pos (hα_pos x hx)]
        calc |V2 x| / α x ≤ M2 / αmin := div_le_div₀ hM2 (hV2_ub x hx) hαmin (hα_lb x hx)
          _ ≤ E / αmin := div_le_div_of_nonneg_right hM2_E hαmin.le
          _ = (1 / αmin) * E := by ring
      calc |V2 1 / α 1 - V2 0 / α 0| ≤ |V2 1 / α 1| + |V2 0 / α 0| := abs_sub _ _
        _ ≤ (1 / αmin) * E + (1 / αmin) * E :=
            add_le_add (hpt 1 (right_mem_Icc.mpr zero_le_one))
              (hpt 0 (left_mem_Icc.mpr zero_le_one))
        _ = (2 / αmin) * E := by ring
    have hbnd_α'V2 : |∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t| ≤
        (Cα * γα / αmin ^ 2) * E := by
      calc |∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t|
          ≤ ∫ t in (0 : ℝ)..1, |(derivWithin α s t / α t ^ 2) * V2 t| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, ((Cα * γα / αmin ^ 2) * E) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hcont_α'V2.abs.intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const fun t ht ↦ by
                rw [abs_mul, abs_div, abs_pow, abs_of_pos (hα_pos t ht)]
                calc |derivWithin α s t| / α t ^ 2 * |V2 t|
                    ≤ (Cα * γα / αmin ^ 2) * M2 := by
                      gcongr; exacts [hα'_ub t ht, hα_lb t ht, hV2_ub t ht]
                  _ ≤ (Cα * γα / αmin ^ 2) * E := by gcongr
        _ = (Cα * γα / αmin ^ 2) * E := by simp
    have hbnd_qrem : |∫ t in (0 : ℝ)..1, (q t - q 0) / α t| ≤ ((Cβ * Cw + 1) / αmin) * E := by
      calc |∫ t in (0 : ℝ)..1, (q t - q 0) / α t|
          ≤ ∫ t in (0 : ℝ)..1, |(q t - q 0) / α t| :=
            intervalIntegral.abs_integral_le_integral_abs zero_le_one
        _ ≤ ∫ _ in (0 : ℝ)..1, (((Cβ * Cw + 1) / αmin) * E) :=
            intervalIntegral.integral_mono_on zero_le_one
              (hcont_qrem.abs.intervalIntegrable_of_Icc zero_le_one)
              intervalIntegrable_const fun t ht ↦ by
                have hqt := hq_ftc 0 t (left_mem_Icc.mpr zero_le_one) ht ht.1
                rw [abs_div, abs_of_pos (hα_pos t ht), ← hqt]
                calc |∫ r in (0 : ℝ)..t, (β r * w r - g0 r)| / α t
                    ≤ ((Cβ * Cw + 1) * E) / αmin :=
                      div_le_div₀ (by dsimp [Cw]; positivity) (hq_int_bd t ht) hαmin (hα_lb t ht)
                  _ = ((Cβ * Cw + 1) / αmin) * E := by ring
        _ = ((Cβ * Cw + 1) / αmin) * E := by simp
    have hq0_mul : |q 0| * (1 / Cα) ≤
        (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E := by
      have hq0_eq : q 0 * (∫ t in (0 : ℝ)..1, (1 : ℝ) / α t) =
          (w 1 - w 0) - (V2 1 / α 1 - V2 0 / α 0) -
            (∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t) -
            ∫ t in (0 : ℝ)..1, (q t - q 0) / α t := by linarith
      have hinv_pos : 0 < ∫ t in (0 : ℝ)..1, (1 : ℝ) / α t := lt_of_lt_of_le (by positivity) hinv_lb
      calc |q 0| * (1 / Cα) ≤ |q 0| * (∫ t in (0 : ℝ)..1, (1 : ℝ) / α t) :=
            mul_le_mul_of_nonneg_left hinv_lb (abs_nonneg _)
        _ = |q 0 * (∫ t in (0 : ℝ)..1, (1 : ℝ) / α t)| := by rw [abs_mul, abs_of_pos hinv_pos]
        _ ≤ |w 1 - w 0| + |V2 1 / α 1 - V2 0 / α 0| +
              |∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t| +
              |∫ t in (0 : ℝ)..1, (q t - q 0) / α t| := by
            rw [hq0_eq]
            have h1 := abs_sub ((w 1 - w 0) - (V2 1 / α 1 - V2 0 / α 0) -
              ∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t)
              (∫ t in (0 : ℝ)..1, (q t - q 0) / α t)
            have h2 := abs_sub ((w 1 - w 0) - (V2 1 / α 1 - V2 0 / α 0))
              (∫ t in (0 : ℝ)..1, (derivWithin α s t / α t ^ 2) * V2 t)
            have h3 := abs_sub (w 1 - w 0) (V2 1 / α 1 - V2 0 / α 0)
            linarith
        _ ≤ (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E := by linarith
    calc |q 0| = Cα * (|q 0| * (1 / Cα)) := by field_simp [hCα.ne']
      _ ≤ Cα * ((1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E) :=
          mul_le_mul_of_nonneg_left hq0_mul hCα.le
      _ = Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E := by ring
  refine ⟨hw_bound, fun x₀ hx₀ ↦ ?_⟩
  have hqx := hq_ftc 0 x₀ (left_mem_Icc.mpr zero_le_one) hx₀ hx₀.1
  have hq_eq : q x₀ = q 0 + ∫ r in (0 : ℝ)..x₀, (β r * w r - g0 r) := by linarith
  calc |α x₀ * derivWithin w s x₀ - V3 x₀| = |q x₀| := rfl
    _ ≤ |q 0| + |∫ r in (0 : ℝ)..x₀, (β r * w r - g0 r)| := by rw [hq_eq]; exact abs_add_le _ _
    _ ≤ Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) * E +
          (Cβ * Cw + 1) * E := add_le_add hq0_bound (hq_int_bd x₀ hx₀)
    _ = Cq * E := by dsimp [Cq]; ring

/-- Real energy estimate for $-(\alpha w')' + \beta w = g$ with bounded smooth $g$ on $[0, 1]$,
returning constants independent of $g$, $M_g$, and $w$. -/
theorem sturmLiouville_real_bound_of_bounded {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (_hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) :
    ∃ Cw Cq : ℝ, 0 < Cw ∧ 0 < Cq ∧
      ∀ (g w : ℝ → ℝ) (Mg : ℝ), 0 ≤ Mg →
        ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
        (∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Mg) →
        supNormI w ≤ Cw * (|w 0| + |w 1| + Mg) ∧
          ∀ x₀ ∈ Icc (0 : ℝ) 1,
            |α x₀ * derivWithin w (Icc (0 : ℝ) 1) x₀| ≤ Cq * (|w 0| + |w 1| + Mg) := by
  let a₀ : ℝ := max 1 (3 / αmin)
  let K₁ : ℝ := 1 + Cβ * a₀ + Cα * a₀ + Cα * γα / αmin
  let Cw : ℝ := K₁ / αmin + a₀
  let Cq : ℝ := Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) + (Cβ * Cw + 1)
  refine ⟨Cw, Cq, by dsimp [Cw, K₁, a₀]; positivity, by dsimp [Cq]; positivity,
    fun g w Mg hMg hg hw hode hg_ub ↦ ?_⟩
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  obtain ⟨hα_ub, hα'_ub, hβ_ub⟩ := sl_coeff_bounds hα hβ
  have hode_Icc := sturmLiouville_ode_Icc hα.contDiffOn hβ.contDiffOn hg hw hode
  have hq_deriv : ∀ x ∈ s,
      HasDerivWithinAt (fun t ↦ α t * derivWithin w s t - (0 : ℝ)) (β x * w x - g x) s x := by
    intro x hx
    have ha := ((hα.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
      hx).hasDerivWithinAt
    have hw1 : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s x) s x := by
      simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
        (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs x
          hx).hasDerivWithinAt
    simpa using (ha.fun_mul hw1).congr_deriv (hode_Icc x hx)
  have hres := sturmLiouville_real_energy_aux (V2 := fun _ ↦ 0) (V3 := fun _ ↦ 0)
    hCα hγα hCβ hαmin le_rfl hMg hα.contDiffOn hβ.contDiffOn hw continuousOn_const
    continuousOn_const hg.continuousOn (fun _ _ ↦ hasDerivWithinAt_const _ _ _) hq_deriv
    hα_lb hα_ub hα'_ub hβ_lb hβ_ub (fun _ _ ↦ by simp) hg_ub
  simpa using hres

/-- Real energy estimate for $-(\alpha w')' + \beta w = -V^{(4)}$ on $(0, 1)$ using
$u = w - V'' / \alpha$ and $q = \alpha w' - V^{(3)}$ so only $\|V''\|_{\infty, I}$ enters. -/
theorem sturmLiouville_real_bound_of_fourthDeriv {α β : ℝ → ℝ} {Cα γα Cβ γβ αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (_hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x) :
    ∃ Cw Cq : ℝ, 0 < Cw ∧ 0 < Cq ∧
      ∀ (V w : ℝ → ℝ),
        ContDiffOn ℝ ⊤ V (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = -iteratedDeriv 4 V x) →
        let M2 := supNormI (iteratedDerivWithin 2 V (Icc (0 : ℝ) 1))
        supNormI w ≤ Cw * (|w 0| + |w 1| + M2) ∧
          ∀ x₀ ∈ Icc (0 : ℝ) 1,
            |α x₀ * derivWithin w (Icc (0 : ℝ) 1) x₀ -
              iteratedDerivWithin 3 V (Icc (0 : ℝ) 1) x₀| ≤ Cq * (|w 0| + |w 1| + M2) := by
  let a₀ : ℝ := max 1 (3 / αmin)
  let K₁ : ℝ := 1 + Cβ * a₀ + Cα * a₀ + Cα * γα / αmin
  let Cw : ℝ := K₁ / αmin + a₀
  let Cq : ℝ := Cα * (1 + 2 / αmin + Cα * γα / αmin ^ 2 + (Cβ * Cw + 1) / αmin) + (Cβ * Cw + 1)
  refine ⟨Cw, Cq, by dsimp [Cw, K₁, a₀]; positivity, by dsimp [Cq]; positivity,
    fun V w hV hw hode ↦ ?_⟩
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  let V2 : ℝ → ℝ := iteratedDerivWithin 2 V s
  let V3 : ℝ → ℝ := iteratedDerivWithin 3 V s
  let g : ℝ → ℝ := fun x ↦ -iteratedDerivWithin 4 V s x
  have hg_cd : ContDiffOn ℝ ⊤ g s := (contDiffOn_iteratedDerivWithin hs hV 4).neg
  have hode_g : ∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x := fun x hx ↦ by
    rw [hode x hx]; dsimp [g]; rw [(iteratedDeriv_eqOn_Ioo_and_abs_le hV 4).1 hx]
  have hode_Icc := sturmLiouville_ode_Icc hα.contDiffOn hβ.contDiffOn hg_cd hw hode_g
  have hV2_cont : ContinuousOn V2 s := hV.continuousOn_iteratedDerivWithin (by simp) hs
  have hV3_cont : ContinuousOn V3 s := hV.continuousOn_iteratedDerivWithin (by simp) hs
  have hV2_deriv : ∀ x ∈ s, HasDerivWithinAt V2 (V3 x) s x := fun x hx ↦ by
    have hd := (hV.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_top (2 : ℕ∞)) hs x
      hx).hasDerivWithinAt
    change HasDerivWithinAt (iteratedDerivWithin 2 V s) (iteratedDerivWithin 3 V s x) s x
    rwa [← iteratedDerivWithin_succ] at hd
  have hq_deriv : ∀ x ∈ s,
      HasDerivWithinAt (fun t ↦ α t * derivWithin w s t - V3 t) (β x * w x - 0) s x := by
    intro x hx
    have ha := ((hα.contDiffOn.of_le (by simp : (1 : ℕ∞ω) ≤ ⊤)).differentiableOn one_ne_zero x
      hx).hasDerivWithinAt
    have hw1 : HasDerivWithinAt (derivWithin w s) (iteratedDerivWithin 2 w s x) s x := by
      simpa [iteratedDerivWithin_one, iteratedDerivWithin_succ] using
        (hw.differentiableOn_iteratedDerivWithin (by simp : (1 : ℕ∞ω) < ⊤) hs x
          hx).hasDerivWithinAt
    have hv3 : HasDerivWithinAt V3 (iteratedDerivWithin 4 V s x) s x := by
      have hd := (hV.differentiableOn_iteratedDerivWithin (WithTop.coe_lt_top (3 : ℕ∞)) hs x
        hx).hasDerivWithinAt
      change HasDerivWithinAt (iteratedDerivWithin 3 V s) (iteratedDerivWithin 4 V s x) s x
      rwa [← iteratedDerivWithin_succ] at hd
    refine ((ha.fun_mul hw1).sub hv3).congr_deriv ?_
    have ho := hode_Icc x hx; dsimp [g] at ho; linarith
  obtain ⟨hα_ub, hα'_ub, hβ_ub⟩ := sl_coeff_bounds hα hβ
  have hV2_ub : ∀ x ∈ s, |V2 x| ≤ supNormI V2 := fun x hx ↦ abs_le_supNormI hV2_cont hx
  have hres := sturmLiouville_real_energy_aux hCα hγα hCβ hαmin (supNormI_nonneg V2) le_rfl
    hα.contDiffOn hβ.contDiffOn hw hV2_cont hV3_cont continuousOn_const hV2_deriv hq_deriv
    hα_lb hα_ub hα'_ub hβ_lb hβ_ub hV2_ub (fun _ _ ↦ by simp)
  simpa using hres

end

end Papers.arxiv_2311_06849
