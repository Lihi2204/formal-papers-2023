module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2307_07679.IntegralEq

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Target Integral Equation Solution for Matching Pursuit

This file verifies all hypotheses of `schauder_integralEq_solution` for the target right-hand side
`targetG β τ a = c(β, τ) τ^(-β) a^(β - 1)` when `0 < β < 1/2` satisfies `betaCondition β` and
`τ` lies in a suitable left neighborhood of `tauStar β`, under standard Lean axioms:
1. `eventually_rGConst_targetG_lt_one`: contraction bound `rGConst τ (targetG β τ) < 1`.
2. `eventually_iter_three_targetG_pos`: positivity of the third modified iterate `f₃ > 0` on
   `[τ, 1]` using the power-coordinate rescaling `psiIter` and polynomial/Bernstein envelopes.
3. `exists_targetG_solution`: existence of `τ ∈ (0, tauStar β)` satisfying all parameter conditions
   and a strictly positive `C¹` solution `f` of `integralEqLHS τ f a = targetG β τ a` on `[τ, 1]`.

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `differential-integral-equation` (line 1211): `targetG`.
* `definition-of-rg` and `f_3 > 0` (lines 1218, 1264–1276): `eventually_rGConst_targetG_lt_one`,
  `eventually_iter_three_targetG_pos`, `exists_targetG_solution`.
-/

public section

open Filter Topology MeasureTheory Set Metric
open scoped NNReal

namespace Papers.arxiv_2307_07679

/-- Target right-hand side `G(a) = c(β, τ) τ^(-β) a^(β - 1)` of the integral equation. -/
noncomputable def targetG (β τ a : ℝ) : ℝ := cParam β τ * τ ^ (-β) * a ^ (β - 1)

/-- Definitional equation for `targetG`. -/
theorem targetG_def (β τ a : ℝ) : targetG β τ a = cParam β τ * τ ^ (-β) * a ^ (β - 1) := by
  unfold targetG; rfl

/-- For `0 < β < 1/2` satisfying `betaCondition β`, `rGConst τ (targetG β τ) < 1` holds eventually
for `τ` in a left neighborhood of `tauStar β`. -/
theorem eventually_rGConst_targetG_lt_one {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) : ∀ᶠ τ in 𝓝[<] (tauStar β), rGConst τ (targetG β τ) < 1 := by
  have hβ_lt : β < 7 / 22 :=
    ((betaCondition_iff_lt_betaStar hβ0 hβhalf).mp hβ).trans betaStar_lt_seven_twentyseconds
  have hτs0 : 0 < tauStar β := tauStar_pos hβ0 hβhalf
  have hτs1 : tauStar β < 1 := tauStar_lt_one hβ0 hβhalf
  have h_at : 1 < (1 + β) * (tauStar β) ^ β := by
    have hinv : (tauStar β) ^ β = (1 - 2 * β) / (1 - β) ^ 2 := by
      have hneg := tauStar_rpow_neg_beta hβ0 hβhalf
      rw [Real.rpow_neg hτs0.le] at hneg
      exact inv_eq_iff_eq_inv.mp hneg ▸ (inv_div _ _)
    rw [hinv, mul_div_assoc', one_lt_div (pow_pos (by linarith) 2)]; nlinarith
  have hev_prod : ∀ᶠ τ in 𝓝[<] (tauStar β), 1 ≤ (1 + β) * τ ^ β := by
    have hc : ContinuousAt (fun τ : ℝ ↦ (1 + β) * τ ^ β) (tauStar β) :=
      continuousAt_const.mul (continuousAt_id.rpow continuousAt_const (Or.inl hτs0.ne'))
    exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (Filter.mem_of_superset (Ioi_mem_nhds h_at) fun _ h ↦ h.le)
  filter_upwards [Ioo_mem_nhdsLT hτs0, hev_prod] with τ hτ hprod
  have hτ0 : 0 < τ := hτ.1
  have hτ_lt1 : τ < 1 := hτ.2.trans hτs1
  have hc_pos : 0 < cParam β τ := cParam_pos hβ0 hβhalf hτ0 hτ_lt1
  have hden0 : τ ^ (-β) - 1 ≠ 0 := by
    have h1lt : 1 < τ ^ (-β) := by
      rw [Real.rpow_neg hτ0.le, one_lt_inv_iff₀]
      exact ⟨Real.rpow_pos_of_pos hτ0 β, Real.rpow_lt_one hτ0.le hτ_lt1 hβ0⟩
    linarith
  have hval_at_1 : (cParam β τ / β) * (τ ^ (-β) - 1) = β / (1 - 2 * β) := by
    rw [cParam_def]; field_simp [hβ0.ne', (by linarith : 1 - 2 * β ≠ 0), hden0]
  have hbound : β / (1 - 2 * β) < 1 := by rw [div_lt_one (by linarith)]; linarith
  rw [rGConst_def]
  refine (csSup_le ((nonempty_Icc.mpr hτ_lt1.le).image _) ?_).trans_lt hbound
  rintro _ ⟨a, ha, rfl⟩
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  have hint_eq : a⁻¹ ^ 2 * ∫ x in τ..a, targetG β τ (a⁻¹ * x) =
      (cParam β τ / β) * (τ ^ (-β) * a⁻¹ - a ^ (-(β + 1))) := by
    let P : ℝ → ℝ := fun x ↦ (cParam β τ / β) * τ ^ (-β) * a ^ (1 - β) * x ^ β
    have hP_deriv : ∀ x ∈ uIcc τ a, HasDerivAt P (targetG β τ (a⁻¹ * x)) x := fun x hx ↦ by
      rw [uIcc_of_le ha.1] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
      refine ((Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := β)).const_mul
        ((cParam β τ / β) * τ ^ (-β) * a ^ (1 - β))).congr_deriv ?_
      rw [targetG_def, Real.mul_rpow (inv_pos.mpr ha0).le hx0.le, Real.inv_rpow ha0.le,
        ← Real.rpow_neg ha0.le, show -(β - 1) = 1 - β by ring]
      field_simp [hβ0.ne']
    have hcont : ContinuousOn (fun x ↦ targetG β τ (a⁻¹ * x)) (uIcc τ a) := by
      rw [uIcc_of_le ha.1]
      exact continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (mul_pos (inv_pos.mpr ha0) (lt_of_lt_of_le hτ0 hx.1)).ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hcont.intervalIntegrable]
    dsimp [P]
    have h1 : τ ^ (-β) * τ ^ β = 1 := by rw [← Real.rpow_add hτ0, neg_add_cancel, Real.rpow_zero]
    have h2 : a⁻¹ ^ 2 * (a ^ (1 - β) * a ^ β) = a⁻¹ := by
      rw [← Real.rpow_add ha0, show 1 - β + β = 1 by ring, Real.rpow_one]; field_simp [ha0.ne']
    have h3 : a⁻¹ ^ 2 * a ^ (1 - β) = a ^ (-(β + 1)) := by
      rw [show a⁻¹ ^ 2 = a ^ (-2 : ℝ) by
            rw [Real.rpow_neg ha0.le, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast,
              inv_pow],
          ← Real.rpow_add ha0, show (-2 : ℝ) + (1 - β) = -(β + 1) by ring]
    calc a⁻¹ ^ 2 * (cParam β τ / β * τ ^ (-β) * a ^ (1 - β) * a ^ β -
            cParam β τ / β * τ ^ (-β) * a ^ (1 - β) * τ ^ β)
        = (cParam β τ / β) * (τ ^ (-β) * (a⁻¹ ^ 2 * (a ^ (1 - β) * a ^ β)) -
            (a⁻¹ ^ 2 * a ^ (1 - β)) * (τ ^ (-β) * τ ^ β)) := by ring
      _ = (cParam β τ / β) * (τ ^ (-β) * a⁻¹ - a ^ (-(β + 1))) := by rw [h1, h2, h3]; ring
  dsimp only; rw [hint_eq, ← hval_at_1]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos hc_pos hβ0).le
  let g : ℝ → ℝ := fun y ↦ τ ^ (-β) * y⁻¹ - y ^ (-(β + 1))
  suffices hmono : MonotoneOn g (Icc τ 1) by
    simpa [g, Real.one_rpow] using hmono ha ⟨hτ_lt1.le, le_rfl⟩ ha.2
  have hg_diff : ∀ y ∈ Ioo τ 1, HasDerivAt g
      (y ^ (-(β + 2)) * ((β + 1) - τ ^ (-β) * y ^ β)) y := fun y hy ↦ by
    have hy0 : 0 < y := lt_of_lt_of_le hτ0 hy.1.le
    refine (((hasDerivAt_inv hy0.ne').const_mul (τ ^ (-β))).sub
      (Real.hasDerivAt_rpow_const (Or.inl hy0.ne') (p := -(β + 1)))).congr_deriv ?_
    have hy2 : (y ^ 2)⁻¹ = y ^ (-(β + 2)) * y ^ β := by
      rw [← Real.rpow_add hy0, show -(β + 2) + β = -2 by ring, Real.rpow_neg hy0.le,
        show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [show -(β + 1) - 1 = -(β + 2) by ring, hy2]; ring
  have hg_cont : ContinuousOn g (Icc τ 1) :=
    (continuousOn_const.mul
      (continuousOn_id.inv₀ fun y (hy : y ∈ Icc τ 1) ↦ (lt_of_lt_of_le hτ0 hy.1).ne')).sub
      (continuousOn_id.rpow_const fun y (hy : y ∈ Icc τ 1) ↦ Or.inl (lt_of_lt_of_le hτ0 hy.1).ne')
  refine monotoneOn_of_deriv_nonneg (convex_Icc τ 1) hg_cont
    (fun y hy ↦ (hg_diff y (by rwa [interior_Icc] at hy)).differentiableAt.differentiableWithinAt)
    fun y hy ↦ ?_
  rw [interior_Icc] at hy; rw [(hg_diff y hy).deriv]
  have hy0 : 0 < y := lt_of_lt_of_le hτ0 hy.1.le
  refine mul_nonneg (Real.rpow_nonneg hy0.le _) (sub_nonneg.mpr ?_)
  have h1 : τ ^ (-β) * y ^ β ≤ τ ^ (-β) :=
    mul_le_of_le_one_right (Real.rpow_nonneg hτ0.le _) (Real.rpow_le_one hy0.le hy.2.le hβ0.le)
  have h2 : τ ^ (-β) ≤ β + 1 := by
    rw [Real.rpow_neg hτ0.le, inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hτ0 β)]; linarith [hprod]
  exact h1.trans h2

private noncomputable def psiIter (κ W : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 1
  | k + 1 => fun u ↦ max 0 (1 - (κ / u) * ∫ w in u..W, psiIter κ W k w * psiIter κ W k (w / u))

private theorem integralIter_targetG_eq_psiIter {β τ : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    let q := 1 - 2 * β; let W := τ ^ (-q); let κ := cParam β τ * τ ^ (-β) / q
    ∀ k : ℕ, (∀ a ∈ Icc τ 1,
        integralIter τ (targetG β τ) k a = targetG β τ a * psiIter κ W k (a ^ (-q))) ∧
      ContinuousOn (psiIter κ W k) (Icc 1 W) := by
  intro q W κ
  have hq0 : 0 < q := by dsimp [q]; linarith
  have hA0 : 0 < cParam β τ * τ ^ (-β) :=
    mul_pos (cParam_pos hβ0 hβhalf hτ0 hτ1) (Real.rpow_pos_of_pos hτ0 _)
  have hG_contDiff : ContDiffOn ℝ 1 (targetG β τ) (Icc τ 1) :=
    (contDiffOn_const (c := cParam β τ * τ ^ (-β))).mul
      (ContDiffOn.rpow_const_of_ne contDiffOn_id fun x hx ↦ (lt_of_lt_of_le hτ0 hx.1).ne')
  have hG_pos : ∀ x ∈ Icc τ 1, 0 < targetG β τ x := fun x hx ↦ by
    rw [targetG_def]; exact mul_pos hA0 (Real.rpow_pos_of_pos (lt_of_lt_of_le hτ0 hx.1) _)
  have hiter_lip := integralIter_lipschitz_and_bounds hτ0 hτ1 hG_contDiff
    fun x hx ↦ (hG_pos x hx).le
  intro k; induction k with
  | zero => exact ⟨fun a _ ↦ by simp [psiIter], continuousOn_const⟩
  | succ k ih =>
    obtain ⟨hconj, hΨ_cont⟩ := ih
    have hconj_succ : ∀ a ∈ Icc τ 1, integralIter τ (targetG β τ) (k + 1) a =
        targetG β τ a * psiIter κ W (k + 1) (a ^ (-q)) := by
      intro a ha
      have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
      let u := a ^ (-q)
      have hu1 : 1 ≤ u := by
        dsimp [u]; rw [Real.rpow_neg ha0.le, one_le_inv₀ (Real.rpow_pos_of_pos ha0 q)]
        exact Real.rpow_le_one ha0.le ha.2 hq0.le
      have huW : u ≤ W := by
        dsimp [u, W]; rw [Real.rpow_neg ha0.le, Real.rpow_neg hτ0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hτ0 q) (Real.rpow_le_rpow hτ0.le ha.1 hq0.le)
      have hconv_eq : a⁻¹ * ∫ x in τ..a,
          integralIter τ (targetG β τ) k x * integralIter τ (targetG β τ) k (a⁻¹ * x) =
          targetG β τ a * ((κ / u) * ∫ w in u..W, psiIter κ W k w * psiIter κ W k (w / u)) := by
        let φ : ℝ → ℝ := fun x ↦ x ^ (-q)
        let φ' : ℝ → ℝ := fun x ↦ -q * x ^ (-q - 1)
        let g : ℝ → ℝ := fun w ↦ psiIter κ W k w * psiIter κ W k (w / u)
        have hφ_deriv : ∀ x ∈ uIcc τ a, HasDerivAt φ (φ' x) x := fun x hx ↦ by
          rw [uIcc_of_le ha.1] at hx
          simpa [φ, φ', mul_comm] using
            Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hτ0 hx.1).ne') (p := -q)
        have hφ'_cont : ContinuousOn φ' (uIcc τ a) := by
          rw [uIcc_of_le ha.1]
          exact continuousOn_const.mul
            (continuousOn_id.rpow_const fun x hx ↦ Or.inl (lt_of_lt_of_le hτ0 hx.1).ne')
        have hg_cont : ContinuousOn g (φ '' uIcc τ a) := by
          have hsub : φ '' uIcc τ a ⊆ Icc u W := by
            rw [uIcc_of_le ha.1]; rintro _ ⟨x, hx, rfl⟩
            have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
            exact ⟨by dsimp [u, φ]; rw [Real.rpow_neg ha0.le, Real.rpow_neg hx0.le]
                      exact inv_anti₀ (Real.rpow_pos_of_pos hx0 q)
                        (Real.rpow_le_rpow hx0.le hx.2 hq0.le),
                   by dsimp [W, φ]; rw [Real.rpow_neg hx0.le, Real.rpow_neg hτ0.le]
                      exact inv_anti₀ (Real.rpow_pos_of_pos hτ0 q)
                        (Real.rpow_le_rpow hτ0.le hx.1 hq0.le)⟩
          refine (hΨ_cont.mono (hsub.trans (Icc_subset_Icc_left hu1))).mul
            (hΨ_cont.comp (continuousOn_id.div_const u) fun w hw ↦ ?_)
          have hw' := hsub hw
          exact ⟨(one_le_div (lt_of_lt_of_le zero_lt_one hu1)).mpr hw'.1,
                 (div_le_iff₀ (lt_of_lt_of_le zero_lt_one hu1)).mpr
                   (hw'.2.trans (le_mul_of_one_le_right (zero_le_one.trans (hu1.trans huW)) hu1))⟩
        have hsub_int := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hg_cont
        have hcongr : (∫ x in τ..a,
            integralIter τ (targetG β τ) k x * integralIter τ (targetG β τ) k (a⁻¹ * x)) =
            -(a * targetG β τ a * (κ / u)) * ∫ x in τ..a, (g ∘ φ) x * φ' x := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x hx ↦ ?_
          rw [uIcc_of_le ha.1] at hx
          obtain ⟨hx1, hax1⟩ := mem_Icc_of_scaled hτ0 ha hx
          have hx0 : 0 < x := lt_of_lt_of_le hτ0 hx.1
          rw [hconj x hx1, hconj _ hax1]
          have hax_pow : (a⁻¹ * x) ^ (-q) = φ x / u := by
            dsimp [φ, u]; rw [Real.mul_rpow (inv_pos.mpr ha0).le hx0.le, Real.inv_rpow ha0.le,
              div_eq_mul_inv, mul_comm]
          have hx_pow : x ^ (β - 1) * (a⁻¹ * x) ^ (β - 1) = a ^ (1 - β) * x ^ (-q - 1) := by
            rw [Real.mul_rpow (inv_pos.mpr ha0).le hx0.le, Real.inv_rpow ha0.le,
              ← Real.rpow_neg ha0.le, show -(β - 1) = 1 - β by ring, mul_left_comm (x ^ (β - 1)),
              ← Real.rpow_add hx0, show (β - 1) + (β - 1) = -q - 1 by dsimp [q]; ring]
          have ha_pow : a * a ^ (β - 1) / u = a ^ (1 - β) := by
            dsimp [u]; rw [div_eq_mul_inv, Real.rpow_neg ha0.le, inv_inv,
              ← Real.rpow_one_add' ha0.le (by linarith : 1 + (β - 1) ≠ 0),
              ← Real.rpow_add ha0, show 1 + (β - 1) + q = 1 - β by dsimp [q]; ring]
          have hκ : κ * q = cParam β τ * τ ^ (-β) := div_mul_cancel₀ _ hq0.ne'
          simp only [Function.comp_apply, g, φ', targetG_def, hax_pow]
          calc cParam β τ * τ ^ (-β) * x ^ (β - 1) * psiIter κ W k (φ x) *
                (cParam β τ * τ ^ (-β) * (a⁻¹ * x) ^ (β - 1) * psiIter κ W k (φ x / u))
              = (cParam β τ * τ ^ (-β)) * (κ * q) * (x ^ (β - 1) * (a⁻¹ * x) ^ (β - 1)) *
                  (psiIter κ W k (φ x) * psiIter κ W k (φ x / u)) := by rw [hκ]; ring
            _ = _ := by rw [hx_pow, ← ha_pow]; ring
        rw [hcongr, hsub_int, show φ τ = W from rfl, show φ a = u from rfl,
          intervalIntegral.integral_symm u W]; field_simp [ha0.ne']; ring
      rw [integralIter_succ, integralOpTGMod_def, integralOpTG_def, hconv_eq]
      calc max 0 (targetG β τ a -
              targetG β τ a * ((κ / u) * ∫ w in u..W, psiIter κ W k w * psiIter κ W k (w / u)))
          = max (targetG β τ a * 0) (targetG β τ a *
              (1 - (κ / u) * ∫ w in u..W, psiIter κ W k w * psiIter κ W k (w / u))) := by ring_nf
        _ = targetG β τ a * psiIter κ W (k + 1) u := by
            rw [← mul_max_of_nonneg _ _ (hG_pos a ha).le]; rfl
    refine ⟨hconj_succ, ?_⟩
    let invφ : ℝ → ℝ := fun u ↦ u ^ (-1 / q)
    have hinv_mem : ∀ u ∈ Icc 1 W, invφ u ∈ Icc τ 1 := fun u hu ↦ by
      have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
      refine ⟨?_, ?_⟩
      · have hW_inv : W ^ (-1 / q) = τ := by
          dsimp [W]; rw [← Real.rpow_mul hτ0.le, show -q * (-1 / q) = 1 by field_simp [hq0.ne'],
            Real.rpow_one]
        dsimp [invφ]; rw [← hW_inv, neg_div, Real.rpow_neg hu0.le, Real.rpow_neg (hτ0.le.trans
          (by have := hu.1.trans hu.2; linarith))]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu0 _)
          (Real.rpow_le_rpow hu0.le hu.2 (one_div_nonneg.mpr hq0.le))
      · dsimp [invφ]; rw [neg_div, Real.rpow_neg hu0.le, inv_le_one_iff₀]
        exact Or.inr (Real.one_le_rpow hu.1 (one_div_nonneg.mpr hq0.le))
    have hinv_cont : ContinuousOn invφ (Icc 1 W) :=
      continuousOn_id.rpow_const fun u hu ↦ Or.inl (lt_of_lt_of_le zero_lt_one hu.1).ne'
    have hfk_cont : ContinuousOn (integralIter τ (targetG β τ) (k + 1)) (Icc τ 1) :=
      (Classical.choose_spec (hiter_lip (k + 1)).1).continuousOn
    refine (((hfk_cont.comp hinv_cont hinv_mem).div
      (hG_contDiff.continuousOn.comp hinv_cont hinv_mem)
      fun u hu ↦ (hG_pos _ (hinv_mem u hu)).ne')).congr fun u hu ↦ ?_
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hcan : (invφ u) ^ (-q) = u := by
      dsimp [invφ]; rw [← Real.rpow_mul hu0.le, show -1 / q * -q = 1 by field_simp [hq0.ne'],
        Real.rpow_one]
    simp only [Pi.div_apply, Function.comp_apply]
    rw [hconj_succ _ (hinv_mem u hu), hcan,
      mul_div_cancel_left₀ _ (hG_pos _ (hinv_mem u hu)).ne']

private theorem psiIter_succ (κ W : ℝ) (k : ℕ) (u : ℝ) :
    psiIter κ W (k + 1) u =
      max 0 (1 - (κ / u) * ∫ w in u..W, psiIter κ W k w * psiIter κ W k (w / u)) := rfl

private theorem psiIter_two_le_one {κ W u : ℝ} (hκ : 0 < κ) (hu : u ∈ Icc 1 W) :
    psiIter κ W 2 u ≤ 1 := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hint0 : 0 ≤ ∫ w in u..W, psiIter κ W 1 w * psiIter κ W 1 (w / u) :=
    intervalIntegral.integral_nonneg hu.2 fun _ _ ↦ mul_nonneg (le_max_left 0 _) (le_max_left 0 _)
  rw [psiIter_succ]; exact max_le zero_le_one (by linarith [mul_nonneg (div_pos hκ hu0).le hint0])

private theorem continuousOn_psiIter_prod {κ W u : ℝ} {k : ℕ} (hW0 : 0 ≤ W) (hu : u ∈ Icc 1 W)
    (hc : ContinuousOn (psiIter κ W k) (Icc 1 W)) :
    ContinuousOn (fun w ↦ psiIter κ W k w * psiIter κ W k (w / u)) (Icc u W) := by
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  exact (hc.mono (Icc_subset_Icc_left hu.1)).mul (hc.comp (continuousOn_id.div_const u) fun w hw ↦
    ⟨(one_le_div hu0).mpr hw.1,
      (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right hW0 hu.1))⟩)

private theorem psiIter_three_pos_of_small {κ W : ℝ} (hκ : 0 < κ) (hW : 1 < W)
    (hsmall : κ * (W - 1) < 1) (hcont2 : ContinuousOn (psiIter κ W 2) (Icc 1 W)) :
    ∀ u ∈ Icc 1 W, 0 < psiIter κ W 3 u := fun u hu ↦ by
  have hW0 : 0 ≤ W := zero_le_one.trans hW.le
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hint_le : ∫ w in u..W, psiIter κ W 2 w * psiIter κ W 2 (w / u) ≤ W - u := by
    refine (intervalIntegral.integral_mono_on hu.2
      (uIcc_of_le hu.2 ▸ continuousOn_psiIter_prod hW0 hu hcont2).intervalIntegrable
      (intervalIntegrable_const (c := (1 : ℝ))) fun w hw ↦ ?_).trans_eq (by simp)
    have hwu1 : w / u ∈ Icc 1 W := ⟨(one_le_div hu0).mpr hw.1,
      (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right hW0 hu.1))⟩
    exact (mul_le_mul (psiIter_two_le_one hκ ⟨hu.1.trans hw.1, hw.2⟩) (psiIter_two_le_one hκ hwu1)
      (le_max_left 0 _) zero_le_one).trans_eq (one_mul 1)
  have h1 : (κ / u) * ∫ w in u..W, psiIter κ W 2 w * psiIter κ W 2 (w / u) ≤ (κ / u) * (W - u) :=
    mul_le_mul_of_nonneg_left hint_le (div_pos hκ hu0).le
  have h2 : (κ / u) * (W - u) ≤ κ * (W - 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hu0]
    linarith [mul_nonneg (mul_nonneg hκ.le hW0) (sub_nonneg.mpr hu.1),
      show κ * (W - 1) * u - κ * (W - u) = κ * W * (u - 1) by ring]
  rw [psiIter_succ]; exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

private noncomputable def quadEnv (x : ℝ) : ℝ := 17 / 25 + 9 / 4 * (x - 1) - 7 / 2 * (x - 1) ^ 2

private theorem continuous_quadEnv : Continuous quadEnv :=
  (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
    (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))

private noncomputable def antiderivQQNum (u w : ℝ) : ℝ :=
  (-507 / 100) ^ 2 * u ^ 2 * w + (-507 / 100) * (37 / 4) * (u ^ 2 + u) * (w ^ 2 / 2) +
    ((-507 / 100) * (-7 / 2) * (u ^ 2 + 1) + (37 / 4) ^ 2 * u) * (w ^ 3 / 3) +
    (37 / 4) * (-7 / 2) * (u + 1) * (w ^ 4 / 4) + (-7 / 2) ^ 2 * (w ^ 5 / 5)

private theorem psiIter_two_le_quadEnv {κ W : ℝ}
    (hκ_lo : 78 / 25 ≤ κ) (hκ_hi : κ ≤ 88 / 25) (hW_lo : 164 / 125 ≤ W) (hW_hi : W ≤ 53 / 40)
    (hge1 : 1 ≤ κ * (W - 1)) (hcont1 : ContinuousOn (psiIter κ W 1) (Icc 1 W)) :
    ∀ u ∈ Icc 1 W, psiIter κ W 2 u ≤ quadEnv u := by
  have hκ0 : 0 < κ := by linarith
  have hW0 : 0 < W := by linarith
  let L : ℝ → ℝ := fun u ↦ max 0 (((1 + κ) * u - κ * W) / W)
  have hL_cont : Continuous L :=
    continuous_const.max (((continuous_const.mul continuous_id).sub continuous_const).div_const W)
  have h1_ge_L : ∀ u ∈ Icc 1 W, L u ≤ psiIter κ W 1 u := fun u hu ↦ by
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    rw [psiIter_succ]; dsimp only [psiIter, L]; rw [show (∫ w in u..W, (1 : ℝ) * 1) = W - u by simp]
    by_cases hle : (1 + κ) * u ≤ κ * W
    · rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hW0.le)]; exact le_max_left 0 _
    · push Not at hle
      refine max_le (le_max_left 0 _) (le_trans (b := 1 - κ / u * (W - u)) ?_ (le_max_right 0 _))
      have hdiff : (1 - κ / u * (W - u)) - ((1 + κ) * u - κ * W) / W =
          (W - u) * ((1 + κ) * u - κ * W) / (u * W) := by field_simp [hu0.ne', hW0.ne']; ring
      have hnonneg : 0 ≤ (W - u) * ((1 + κ) * u - κ * W) / (u * W) :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hle.le)) (mul_pos hu0 hW0).le
      linarith
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  by_cases hku : 1 < κ * (u - 1)
  · have hu_gt : 113 / 88 < u := by nlinarith [hκ_hi, hu.1]
    exact (psiIter_two_le_one hκ0 hu).trans (by dsimp [quadEnv]; nlinarith [hu_gt, hu.2, hW_hi])
  · push Not at hku
    let w₀ := κ * W * u / (1 + κ)
    have hw₀_ge_u : u ≤ w₀ := by dsimp [w₀]; rw [le_div_iff₀ (by positivity)]; nlinarith [hge1, hu0]
    have hw₀_le_W : w₀ ≤ W := by dsimp [w₀]; rw [div_le_iff₀ (by positivity)]; nlinarith [hku, hW0]
    let A : ℝ → ℝ := fun w ↦ ((1 + κ) ^ 2 * (w ^ 3 / 3) -
      (1 + κ) * κ * W * (1 + u) * (w ^ 2 / 2) + κ ^ 2 * W ^ 2 * u * w) / (u * W ^ 2)
    have hA_deriv : ∀ w ∈ uIcc w₀ W,
        HasDerivAt A ((((1 + κ) * w - κ * W) / W) * (((1 + κ) * (w / u) - κ * W) / W)) w :=
      fun w _ ↦ (((((hasDerivAt_pow 3 w).div_const 3).const_mul ((1 + κ) ^ 2)).sub
        (((hasDerivAt_pow 2 w).div_const 2).const_mul ((1 + κ) * κ * W * (1 + u)))).add
        ((hasDerivAt_id w).const_mul (κ ^ 2 * W ^ 2 * u)) |>.div_const (u * W ^ 2)).congr_deriv
        (by field_simp [hu0.ne', hW0.ne']; ring)
    have hlin_cont : Continuous
        (fun w ↦ (((1 + κ) * w - κ * W) / W) * (((1 + κ) * (w / u) - κ * W) / W)) :=
      (((continuous_const.mul continuous_id).sub continuous_const).div_const W).mul
        (((continuous_const.mul (continuous_id.div_const u)).sub continuous_const).div_const W)
    have hint_LL : ∫ w in w₀..W, L w * L (w / u) =
        W / (6 * (1 + κ) * u) * (1 - κ * (u - 1)) ^ 2 * (2 + κ * (u - 1)) := by
      have hcongr : ∫ w in w₀..W, L w * L (w / u) =
          ∫ w in w₀..W, (((1 + κ) * w - κ * W) / W) * (((1 + κ) * (w / u) - κ * W) / W) := by
        refine intervalIntegral.integral_congr fun w hw ↦ ?_
        rw [uIcc_of_le hw₀_le_W] at hw
        have hw₀u : (1 + κ) * (w₀ / u) = κ * W := by
          dsimp [w₀]; field_simp [hu0.ne', (by positivity : (1 + κ) ≠ 0)]
        have hwu0 : 0 ≤ (1 + κ) * (w / u) - κ * W := by
          nlinarith [div_le_div_of_nonneg_right hw.1 hu0.le]
        have hw_ge0 : 0 ≤ (1 + κ) * w - κ * W := by
          nlinarith [div_le_self ((hu0.le.trans hw₀_ge_u).trans hw.1) hu.1]
        dsimp [L]
        rw [max_eq_right (div_nonneg hw_ge0 hW0.le), max_eq_right (div_nonneg hwu0 hW0.le)]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hA_deriv
        (hlin_cont.intervalIntegrable (μ := volume) _ _)]
      dsimp [A, w₀]; field_simp [hu0.ne', hW0.ne', (by positivity : 1 + κ ≠ 0)]; ring
    have hint_ge : ∫ w in w₀..W, L w * L (w / u) ≤
        ∫ w in u..W, psiIter κ W 1 w * psiIter κ W 1 (w / u) := by
      have hint_1c := continuousOn_psiIter_prod hW0.le hu hcont1
      have hint_l := (uIcc_of_le hw₀_ge_u ▸
        hint_1c.mono (Icc_subset_Icc_right hw₀_le_W)).intervalIntegrable (μ := volume)
      have hint_r := (uIcc_of_le hw₀_le_W ▸
        hint_1c.mono (Icc_subset_Icc_left hw₀_ge_u)).intervalIntegrable (μ := volume)
      have hadj := intervalIntegral.integral_add_adjacent_intervals hint_l hint_r
      have hleft0 : 0 ≤ ∫ w in u..w₀, psiIter κ W 1 w * psiIter κ W 1 (w / u) :=
        intervalIntegral.integral_nonneg hw₀_ge_u fun _ _ ↦
          mul_nonneg (le_max_left 0 _) (le_max_left 0 _)
      have hright : ∫ w in w₀..W, L w * L (w / u) ≤
          ∫ w in w₀..W, psiIter κ W 1 w * psiIter κ W 1 (w / u) :=
        intervalIntegral.integral_mono_on hw₀_le_W
          ((hL_cont.mul (hL_cont.comp (continuous_id.div_const u))).intervalIntegrable
            (μ := volume) _ _)
          hint_r fun w hw ↦ mul_le_mul (h1_ge_L w ⟨hu.1.trans (hw₀_ge_u.trans hw.1), hw.2⟩)
            (h1_ge_L _ ⟨(one_le_div hu0).mpr (hw₀_ge_u.trans hw.1),
              (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right hW0.le hu.1))⟩)
            (le_max_left 0 _) (le_max_left 0 _)
      linarith
    have hP2_le_Q : 1 - (κ / u) * (W / (6 * (1 + κ) * u) * (1 - κ * (u - 1)) ^ 2 *
        (2 + κ * (u - 1))) ≤ quadEnv u := by
      by_cases hu_hi : 113 / 88 ≤ u
      · have hQ_ge1 : 1 ≤ quadEnv u := by dsimp [quadEnv]; nlinarith [hu_hi, hu.2, hW_hi]
        have : 0 ≤ 2 + κ * (u - 1) := by nlinarith [hu.1, hκ0]
        linarith [show 0 ≤ (κ / u) * (W / (6 * (1 + κ) * u) * (1 - κ * (u - 1)) ^ 2 *
          (2 + κ * (u - 1))) by positivity]
      · push Not at hu_hi
        let z := u - 1; let y := 25 / 88 - z
        have hz0 : 0 ≤ z := sub_nonneg.mpr hu.1; have hy0 : 0 ≤ y := by dsimp [y, z]; linarith
        have hcub_mono : (1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z) ≤
            (1 - κ * z) ^ 2 * (2 + κ * z) := by
          let s := κ * z; let t := 88 / 25 * z
          have hs0 : 0 ≤ s := mul_nonneg hκ0.le hz0
          have hst : s ≤ t := mul_le_mul_of_nonneg_right hκ_hi hz0
          have ht1 : t ≤ 1 := by dsimp [t]; linarith [hy0]
          have hfac : (1 - s) ^ 2 * (2 + s) - (1 - t) ^ 2 * (2 + t) =
              (t - s) * (3 - (t ^ 2 + t * s + s ^ 2)) := by ring
          have hpos : 0 ≤ (t - s) * (3 - (t ^ 2 + t * s + s ^ 2)) :=
            mul_nonneg (sub_nonneg.mpr hst) (by nlinarith)
          dsimp only [s, t] at hfac hpos; linarith
        have hc_min : 2132 / 12875 ≤ κ * W / (6 * (1 + κ)) := by
          rw [le_div_iff₀ (by positivity)]; nlinarith [hκ_lo, hW_lo]
        have hprod_ge : (2132 / 12875 / u ^ 2) * ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z)) ≤
            (κ / u) * (W / (6 * (1 + κ) * u) * (1 - κ * z) ^ 2 * (2 + κ * z)) := by
          rw [show (κ / u) * (W / (6 * (1 + κ) * u) * (1 - κ * z) ^ 2 * (2 + κ * z)) =
              ((κ * W / (6 * (1 + κ))) / u ^ 2) * ((1 - κ * z) ^ 2 * (2 + κ * z)) by
            field_simp [hu0.ne', (by positivity : 1 + κ ≠ 0)]]
          exact mul_le_mul (div_le_div_of_nonneg_right hc_min (sq_nonneg u)) hcub_mono
            (by positivity) (by positivity)
        suffices hpoly : 1 - (2132 / 12875 / u ^ 2) *
            ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z)) ≤ quadEnv u by linarith
        have hbern : (1 + z) ^ 2 * (quadEnv (1 + z) - 1) +
            2132 / 12875 * ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z)) =
            8635613184 / 5029296875 * y ^ 4 + 825773696 / 1005859375 * z * y ^ 3 +
              2947126336 / 5029296875 * z ^ 2 * y ^ 2 + 139447198 / 9765625 * z ^ 3 * y +
              181587949 / 19531250 * z ^ 4 := by dsimp [quadEnv, y]; ring
        have hbern_pos : 0 ≤ (1 + z) ^ 2 * (quadEnv (1 + z) - 1) +
            2132 / 12875 * ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z)) := by rw [hbern]; positivity
        rw [show u = 1 + z by dsimp [z]; ring]
        have h1z_pos : 0 < (1 + z) ^ 2 := pow_pos (by linarith) 2
        have hdiv := div_nonneg hbern_pos h1z_pos.le
        have hsimp : ((1 + z) ^ 2 * (quadEnv (1 + z) - 1) +
            2132 / 12875 * ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z))) / (1 + z) ^ 2 =
            quadEnv (1 + z) - (1 - (2132 / 12875 / (1 + z) ^ 2) *
              ((1 - 88 / 25 * z) ^ 2 * (2 + 88 / 25 * z))) := by
          rw [add_div, mul_div_cancel_left₀ _ h1z_pos.ne', mul_div_right_comm]; ring
        linarith
    rw [psiIter_succ]
    refine max_le (by dsimp [quadEnv]; nlinarith [hu.1, hu.2, hW_hi]) ?_
    linarith [mul_le_mul_of_nonneg_left (hint_LL ▸ hint_ge) (div_pos hκ0 hu0).le]

private theorem psiIter_three_pos_of_box {κ W : ℝ}
    (hκ_lo : 78 / 25 ≤ κ) (hκ_hi : κ ≤ 88 / 25) (hW_lo : 164 / 125 ≤ W) (hW_hi : W ≤ 53 / 40)
    (hge1 : 1 ≤ κ * (W - 1)) (hcont1 : ContinuousOn (psiIter κ W 1) (Icc 1 W))
    (hcont2 : ContinuousOn (psiIter κ W 2) (Icc 1 W)) :
    ∀ u ∈ Icc 1 W, 0 < psiIter κ W 3 u := by
  have hκ0 : 0 < κ := by linarith
  have hW0 : 0 < W := by linarith
  have h2_le_Q := psiIter_two_le_quadEnv hκ_lo hκ_hi hW_lo hW_hi hge1 hcont1
  have hQ_nonneg : ∀ x ∈ Icc (1 : ℝ) (53 / 40), 0 ≤ quadEnv x := fun x hx ↦ by
    dsimp [quadEnv]; nlinarith [hx.1, hx.2]
  intro u hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have hu_hi : u ≤ 53 / 40 := hu.2.trans hW_hi
  have hQQ_cont : Continuous (fun w ↦ quadEnv w * quadEnv (w / u)) :=
    continuous_quadEnv.mul (continuous_quadEnv.comp (continuous_id.div_const u))
  have hint_2_le_Q : ∫ w in u..W, psiIter κ W 2 w * psiIter κ W 2 (w / u) ≤
      ∫ w in u..(53 / 40), quadEnv w * quadEnv (w / u) := by
    have hmono_uW : ∫ w in u..W, psiIter κ W 2 w * psiIter κ W 2 (w / u) ≤
        ∫ w in u..W, quadEnv w * quadEnv (w / u) :=
      intervalIntegral.integral_mono_on hu.2
        (uIcc_of_le hu.2 ▸ continuousOn_psiIter_prod hW0.le hu hcont2).intervalIntegrable
        (hQQ_cont.intervalIntegrable (μ := volume) _ _) fun w hw ↦ by
          have hw1 : w ∈ Icc 1 W := ⟨hu.1.trans hw.1, hw.2⟩
          have hwu1 : w / u ∈ Icc 1 W := ⟨(one_le_div hu0).mpr hw.1,
            (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right hW0.le hu.1))⟩
          exact mul_le_mul (h2_le_Q w hw1) (h2_le_Q _ hwu1) (le_max_left 0 _)
            (hQ_nonneg w ⟨hw1.1, hw1.2.trans hW_hi⟩)
    have htail_pos : 0 ≤ ∫ w in W..(53 / 40), quadEnv w * quadEnv (w / u) :=
      intervalIntegral.integral_nonneg hW_hi fun w hw ↦
        mul_nonneg (hQ_nonneg w ⟨(hu.1.trans hu.2).trans hw.1, hw.2⟩)
          (hQ_nonneg _ ⟨(one_le_div hu0).mpr (hu.2.trans hw.1),
            (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right (by norm_num) hu.1))⟩)
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hQQ_cont.intervalIntegrable (μ := volume) u W)
      (hQQ_cont.intervalIntegrable (μ := volume) W (53 / 40))]
  have hint_QQ_eq : ∫ w in u..(53 / 40), quadEnv w * quadEnv (w / u) =
      (antiderivQQNum u (53 / 40) - antiderivQQNum u u) / u ^ 2 := by
    have hderiv : ∀ w ∈ uIcc u (53 / 40),
        HasDerivAt (fun w ↦ antiderivQQNum u w / u ^ 2) (quadEnv w * quadEnv (w / u)) w :=
      fun w _ ↦ by
        have hd1 := (hasDerivAt_id w).const_mul ((-507 / 100) ^ 2 * u ^ 2)
        have hd2 := ((hasDerivAt_pow 2 w).div_const 2).const_mul
          ((-507 / 100) * (37 / 4) * (u ^ 2 + u))
        have hd3 := ((hasDerivAt_pow 3 w).div_const 3).const_mul
          ((-507 / 100) * (-7 / 2) * (u ^ 2 + 1) + (37 / 4) ^ 2 * u)
        have hd4 := ((hasDerivAt_pow 4 w).div_const 4).const_mul ((37 / 4) * (-7 / 2) * (u + 1))
        have hd5 := ((hasDerivAt_pow 5 w).div_const 5).const_mul ((-7 / 2) ^ 2)
        refine ((((((hd1.add hd2).add hd3).add hd4).add hd5).div_const (u ^ 2))).congr_deriv ?_
        dsimp [quadEnv]; field_simp [hu0.ne']; ring
    rw [sub_div]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hQQ_cont.intervalIntegrable (μ := volume) _ _)
  have hQQ_nonneg : 0 ≤ (antiderivQQNum u (53 / 40) - antiderivQQNum u u) / u ^ 2 := by
    rw [← hint_QQ_eq]
    exact intervalIntegral.integral_nonneg hu_hi fun w hw ↦
      mul_nonneg (hQ_nonneg w ⟨hu.1.trans hw.1, hw.2⟩)
        (hQ_nonneg _ ⟨(one_le_div hu0).mpr hw.1,
          (div_le_iff₀ hu0).mpr (hw.2.trans (le_mul_of_one_le_right (by norm_num) hu.1))⟩)
  have hstep_ub : (κ / u) * ∫ w in u..W, psiIter κ W 2 w * psiIter κ W 2 (w / u) ≤
      (88 / 25) * (antiderivQQNum u (53 / 40) - antiderivQQNum u u) / u ^ 3 :=
    ((mul_le_mul_of_nonneg_left (hint_QQ_eq ▸ hint_2_le_Q) (div_pos hκ0 hu0).le).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hκ_hi hu0.le) hQQ_nonneg)).trans_eq
      (by ring)
  let a := u - 1; let b := 53 / 40 - u
  have ha_ge : 0 ≤ a := sub_nonneg.mpr hu.1; have hb_ge : 0 ≤ b := sub_nonneg.mpr hu_hi
  have hbern3 : u ^ 3 - (88 / 25) * (antiderivQQNum u (53 / 40) - antiderivQQNum u u) =
      512156578 / 139234875 * b ^ 5 + 13585675941 / 37129300 * a * b ^ 4 +
        49146906142 / 27846975 * a ^ 2 * b ^ 3 + 1441278583037 / 464116250 * a ^ 3 * b ^ 2 +
        543794051572 / 232058125 * a ^ 4 * b + 238203200 / 371293 * a ^ 5 := by
    dsimp [antiderivQQNum, a, b]; ring
  have hbern3_pos : 0 < u ^ 3 - (88 / 25) * (antiderivQQNum u (53 / 40) - antiderivQQNum u u) := by
    rw [hbern3]
    by_cases hmid : a ≤ 13 / 80
    · have hb_pos : 0 < b := by dsimp [a, b] at hmid ⊢; linarith
      positivity
    · push Not at hmid; have ha_pos : 0 < a := by linarith
      positivity
  have h1_pos : 0 < 1 - (88 / 25) * (antiderivQQNum u (53 / 40) - antiderivQQNum u u) / u ^ 3 := by
    have := div_pos hbern3_pos (pow_pos hu0 3)
    rwa [sub_div, div_self (pow_ne_zero 3 hu0.ne')] at this
  rw [psiIter_succ]; exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

private theorem nonneg_of_deriv_nonneg_on_Ici (f f' : ℝ → ℝ) (hf0 : f 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivAt f (f' t) t) (hpos : ∀ t ≥ 0, 0 ≤ f' t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hd t (by rw [interior_Ici] at ht; exact ht.le)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact ht.le
      rw [(hd t ht0).deriv]; exact hpos t ht0
  exact hf0 ▸ hmono (le_rfl : (0 : ℝ) ∈ Ici 0) hx hx

private theorem log_exp_rational_bounds :
    (∀ x ≥ 0, x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x)) ∧
    (∀ x ≥ 0, Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5) ∧
    (∀ y ≥ 0, 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y) ∧
    (∀ y ≥ 0, 0 < 1 - y + y ^ 2 / 2 - y ^ 3 / 6 →
      Real.exp y ≤ (1 - y + y ^ 2 / 2 - y ^ 3 / 6)⁻¹) := by
  have hlog_lo : ∀ x ≥ 0, x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 ≤ Real.log (1 + x) :=
    fun x hx ↦ sub_nonneg.mp <| nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4))
      (fun t ↦ t ^ 4 / (1 + t)) (by simp)
      (fun t ht ↦ by
        have h1t : 1 + t ≠ 0 := by linarith
        exact (((hasDerivAt_id t).const_add 1).log h1t |>.sub
          ((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4))).congr_deriv
          (by dsimp only [id]; field_simp [h1t]; ring))
      (fun _ _ ↦ by positivity) hx
  have hlog_hi5 : ∀ x ≥ 0, Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 :=
    fun x hx ↦ sub_nonneg.mp <| nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5) - Real.log (1 + t))
      (fun t ↦ t ^ 5 / (1 + t)) (by simp)
      (fun t ht ↦ by
        have h1t : 1 + t ≠ 0 := by linarith
        exact ((((((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 3)).sub ((hasDerivAt_pow 4 t).div_const 4)).add
          ((hasDerivAt_pow 5 t).div_const 5)).sub
          (((hasDerivAt_id t).const_add 1).log h1t)).congr_deriv
          (by dsimp only [id]; field_simp [h1t]; ring))
      (fun _ _ ↦ by positivity) hx
  have hexp2 : ∀ y ≥ 0, 0 ≤ Real.exp y - (1 + y + y ^ 2 / 2) :=
    fun y hy ↦ nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)) (fun t ↦ Real.exp t - (1 + t)) (by simp)
      (fun t _ ↦ ((Real.hasDerivAt_exp t).sub
        (((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv
        (by ring)) (fun y _ ↦ by linarith [Real.add_one_le_exp y]) hy
  have hexp3 : ∀ y ≥ 0, 1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y :=
    fun y hy ↦ sub_nonneg.mp <| nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6))
      (fun t ↦ Real.exp t - (1 + t + t ^ 2 / 2)) (by simp)
      (fun t _ ↦ ((Real.hasDerivAt_exp t).sub
        ((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by ring)) hexp2 hy
  have hexpm2 : ∀ y ≥ 0, 0 ≤ (1 - y + y ^ 2 / 2) - Real.exp (-y) :=
    fun y hy ↦ nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)) (fun t ↦ Real.exp (-t) - (1 - t)) (by simp)
      (fun t _ ↦ ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_id t).neg.exp)).congr_deriv
        (by dsimp only [Pi.neg_apply, id]; ring))
      (fun y _ ↦ by linarith [Real.add_one_le_exp (-y)]) hy
  have hexpm3 : ∀ y ≥ 0, 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ Real.exp (-y) :=
    fun y hy ↦ sub_nonneg.mp <| nonneg_of_deriv_nonneg_on_Ici
      (fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6))
      (fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)) (by simp)
      (fun t _ ↦ (((hasDerivAt_id t).neg.exp).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv
        (by dsimp only [Pi.neg_apply, id]; ring)) hexpm2 hy
  refine ⟨hlog_lo, hlog_hi5, hexp3, fun y hy hpos ↦ ?_⟩
  rw [show Real.exp y = (Real.exp (-y))⁻¹ by rw [Real.exp_neg, inv_inv],
    inv_le_inv₀ (Real.exp_pos _) hpos]
  exact hexpm3 y hy

private noncomputable def wStarLog (β : ℝ) : ℝ :=
  ((1 - 2 * β) / β) * Real.log ((1 - β) ^ 2 / (1 - 2 * β))

private theorem monotoneOn_wStarLog : MonotoneOn wStarLog (Ioo 0 (1 / 3)) := by
  have hd : ∀ b ∈ Ioo (0 : ℝ) (1 / 3), HasDerivAt wStarLog
      (-(Real.log ((1 - b) ^ 2 / (1 - 2 * b)) / b ^ 2) + 2 / (1 - b)) b := fun b hb ↦ by
    have hb0 : 0 < b := hb.1; have h1b : 0 < 1 - b := by linarith [hb.2]
    have h12b : 0 < 1 - 2 * b := by linarith [hb.2]
    have hq_pos : 0 < (1 - b) ^ 2 / (1 - 2 * b) := div_pos (pow_pos h1b 2) h12b
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - 2 * x) / x) (-1 / b ^ 2) b :=
      (((hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).const_mul 2)).div
        (hasDerivAt_id b) hb0.ne').congr_deriv (by simp only [Pi.sub_apply, id]; exact
          (div_eq_div_iff (pow_ne_zero 2 hb0.ne') (pow_ne_zero 2 hb0.ne')).mpr (by ring))
    have hd_rat : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2 / (1 - 2 * x))
        (2 * b * (1 - b) / (1 - 2 * b) ^ 2) b :=
      ((((hasDerivAt_const b (1 : ℝ)).sub (hasDerivAt_id b)).pow 2).div
        ((hasDerivAt_const b (1 : ℝ)).sub ((hasDerivAt_id b).const_mul 2)) h12b.ne').congr_deriv
        (by simp only [Pi.sub_apply, Pi.pow_apply, id]; exact
          (div_eq_div_iff (pow_ne_zero 2 h12b.ne') (pow_ne_zero 2 h12b.ne')).mpr (by ring))
    refine (hd1.mul (hd_rat.log hq_pos.ne')).congr_deriv ?_
    have hmul : ((1 - 2 * b) / b) * (2 * b * (1 - b) / (1 - 2 * b) ^ 2 /
        ((1 - b) ^ 2 / (1 - 2 * b))) = 2 / (1 - b) := by field_simp [hb0.ne', h1b.ne', h12b.ne']
    rw [hmul]; ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 (1 / 3))
    (fun b hb ↦ (hd b hb).continuousAt.continuousWithinAt)
    (fun b hb ↦
      (hd b (by rwa [isOpen_Ioo.interior_eq] at hb)).differentiableAt.differentiableWithinAt)
    fun b hb ↦ ?_
  rw [isOpen_Ioo.interior_eq] at hb; rw [(hd b hb).deriv]
  have hb0 : 0 < b := hb.1; have h1b : 0 < 1 - b := by linarith [hb.2]
  have h12b : 0 < 1 - 2 * b := by linarith [hb.2]
  have hlog_le : Real.log ((1 - b) ^ 2 / (1 - 2 * b)) ≤ b ^ 2 / (1 - 2 * b) := by
    rw [show (1 - b) ^ 2 / (1 - 2 * b) = 1 + b ^ 2 / (1 - 2 * b) by rw [one_add_div h12b.ne']; ring]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + b ^ 2 / (1 - 2 * b) by positivity)]
  have hdiv_le : Real.log ((1 - b) ^ 2 / (1 - 2 * b)) / b ^ 2 ≤ 1 / (1 - 2 * b) :=
    (div_le_div_of_nonneg_right hlog_le (sq_nonneg b)).trans_eq (by field_simp [hb0.ne', h12b.ne'])
  have hgap : 1 / (1 - 2 * b) ≤ 2 / (1 - b) := by rw [div_le_div_iff₀ h12b h1b]; linarith [hb.2]
  linarith

/-- For `0 < β < 1/2` satisfying `betaCondition β`, the third modified iterate
`integralIter τ (targetG β τ) 3` is strictly positive on `[τ, 1]` for all `τ` in a left
neighborhood of `tauStar β`. -/
theorem eventually_iter_three_targetG_pos {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∀ᶠ τ in 𝓝[<] (tauStar β), ∀ a ∈ Icc τ 1, 0 < integralIter τ (targetG β τ) 3 a := by
  obtain ⟨hlog_lo, hlog_hi5, hexp_lo, hexp_ub_fn⟩ := log_exp_rational_bounds
  have hβ_lt : β < 7 / 22 :=
    ((betaCondition_iff_lt_betaStar hβ0 hβhalf).mp hβ).trans betaStar_lt_seven_twentyseconds
  have hβ_mem : β ∈ Ioo (0 : ℝ) (1 / 3) := ⟨hβ0, by linarith⟩
  have hτs0 : 0 < tauStar β := tauStar_pos hβ0 hβhalf
  have hτs1 : tauStar β < 1 := tauStar_lt_one hβ0 hβhalf
  let q := 1 - 2 * β; have hq0 : 0 < q := by dsimp [q]; linarith
  let W_fn : ℝ → ℝ := fun τ ↦ τ ^ (-q)
  let κ_fn : ℝ → ℝ := fun τ ↦ cParam β τ * τ ^ (-β) / q
  have hW_cont : ContinuousAt W_fn (tauStar β) :=
    continuousAt_id.rpow continuousAt_const (Or.inl hτs0.ne')
  have hκ_cont : ContinuousAt κ_fn (tauStar β) :=
    (continuousAt_cParam_mul_rpow_tauStar hβ0 hβhalf).div_const q
  have hW_star : W_fn (tauStar β) = Real.exp (wStarLog β) := by
    dsimp [W_fn, q, wStarLog]
    rw [show (tauStar β) ^ (-(1 - 2 * β)) = ((tauStar β) ^ (-β)) ^ ((1 - 2 * β) / β) by
          rw [← Real.rpow_mul hτs0.le, show -β * ((1 - 2 * β) / β) = -(1 - 2 * β) by
            field_simp [hβ0.ne']],
      tauStar_rpow_neg_beta hβ0 hβhalf,
      Real.rpow_def_of_pos (div_pos (pow_pos (by linarith) 2) (by linarith)), mul_comm]
  have hκ_star : κ_fn (tauStar β) = (1 - β) ^ 2 / (1 - 2 * β) ^ 2 := by
    dsimp [κ_fn, q]
    rw [cParam_tauStar_eq_one hβ0 hβhalf, one_mul, tauStar_rpow_neg_beta hβ0 hβhalf, div_div, ← sq]
  have hb0_mem : (38 / 125 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3) := by norm_num
  have hb1_mem : (7 / 22 : ℝ) ∈ Ioo (0 : ℝ) (1 / 3) := by norm_num
  have hW_b0_bounds : 164 / 125 < Real.exp (wStarLog (38 / 125)) ∧
      (87 / 49) ^ 2 * (Real.exp (wStarLog (38 / 125)) - 1) < 1 := by
    let x0 : ℝ := (38 / 125) ^ 2 / (1 - 2 * (38 / 125))
    have hw_eq : wStarLog (38 / 125) = (49 / 38 : ℝ) * Real.log (1 + x0) := by
      dsimp [wStarLog]
      rw [show (1 - (38 / 125 : ℝ)) ^ 2 / (1 - 2 * (38 / 125)) = 1 + x0 by norm_num [x0]]; norm_num
    let y0_lo : ℝ := (49 / 38) * (x0 - x0 ^ 2 / 2 + x0 ^ 3 / 3 - x0 ^ 4 / 4)
    let y0_hi : ℝ := (49 / 38) * (x0 - x0 ^ 2 / 2 + x0 ^ 3 / 3 - x0 ^ 4 / 4 + x0 ^ 5 / 5)
    have hy_lo_le : y0_lo ≤ wStarLog (38 / 125) :=
      hw_eq ▸ mul_le_mul_of_nonneg_left (hlog_lo x0 (by norm_num [x0])) (by norm_num)
    have hy_hi_ge : wStarLog (38 / 125) ≤ y0_hi :=
      hw_eq ▸ mul_le_mul_of_nonneg_left (hlog_hi5 x0 (by norm_num [x0])) (by norm_num)
    refine ⟨(by norm_num [y0_lo, x0] :
          (164 / 125 : ℝ) < 1 + y0_lo + y0_lo ^ 2 / 2 + y0_lo ^ 3 / 6).trans_le
        ((hexp_lo y0_lo (by norm_num [y0_lo, x0])).trans (Real.exp_le_exp.mpr hy_lo_le)), ?_⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right ((Real.exp_le_exp.mpr hy_hi_ge).trans
      (hexp_ub_fn y0_hi (by norm_num [y0_hi, x0]) (by norm_num [y0_hi, x0]))) 1)
      (by norm_num)).trans_lt (by norm_num [y0_hi, x0])
  have hW_b1_ub : Real.exp (wStarLog (7 / 22)) < 53 / 40 := by
    let x1 : ℝ := (7 / 22) ^ 2 / (1 - 2 * (7 / 22))
    have hw_eq : wStarLog (7 / 22) = (8 / 7 : ℝ) * Real.log (1 + x1) := by
      dsimp [wStarLog]
      rw [show (1 - (7 / 22 : ℝ)) ^ 2 / (1 - 2 * (7 / 22)) = 1 + x1 by norm_num [x1]]; norm_num
    let y1_hi : ℝ := (8 / 7) * (x1 - x1 ^ 2 / 2 + x1 ^ 3 / 3 - x1 ^ 4 / 4 + x1 ^ 5 / 5)
    have hy1_ge : wStarLog (7 / 22) ≤ y1_hi :=
      hw_eq ▸ mul_le_mul_of_nonneg_left (hlog_hi5 x1 (by norm_num [x1])) (by norm_num)
    exact ((Real.exp_le_exp.mpr hy1_ge).trans
      (hexp_ub_fn y1_hi (by norm_num [y1_hi, x1]) (by norm_num [y1_hi, x1]))).trans_lt
      (by norm_num [y1_hi, x1])
  have hκ_mono : ∀ {b₁ b₂ : ℝ}, 0 < b₁ → b₁ ≤ b₂ → b₂ < 1 / 2 →
      (1 - b₁) ^ 2 / (1 - 2 * b₁) ^ 2 ≤ (1 - b₂) ^ 2 / (1 - 2 * b₂) ^ 2 :=
    fun {b₁ b₂} _ hb12 _ ↦ by
      have hle : (1 - b₁) / (1 - 2 * b₁) ≤ (1 - b₂) / (1 - 2 * b₂) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
      simpa [div_pow] using pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) hle 2
  have hev_psi3 : ∀ᶠ τ in 𝓝[<] (tauStar β),
      0 < τ ∧ τ < 1 ∧ (∀ u ∈ Icc 1 (W_fn τ), 0 < psiIter (κ_fn τ) (W_fn τ) 3 u) := by
    by_cases hcase : β ≤ 38 / 125
    · have hκ_le : κ_fn (tauStar β) ≤ (87 / 49) ^ 2 :=
        hκ_star ▸ (hκ_mono hβ0 hcase (by norm_num)).trans_eq (by norm_num)
      have hW_le : W_fn (tauStar β) ≤ Real.exp (wStarLog (38 / 125)) :=
        hW_star ▸ Real.exp_le_exp.mpr (monotoneOn_wStarLog hβ_mem hb0_mem hcase)
      have hW_gt1 : 1 < W_fn (tauStar β) := by
        dsimp [W_fn]; rw [Real.rpow_neg hτs0.le, one_lt_inv_iff₀]
        exact ⟨Real.rpow_pos_of_pos hτs0 q, Real.rpow_lt_one hτs0.le hτs1 hq0⟩
      have hprod_lt1 : κ_fn (tauStar β) * (W_fn (tauStar β) - 1) < 1 :=
        (mul_le_mul hκ_le (sub_le_sub_right hW_le 1) (by linarith) (by norm_num)).trans_lt
          hW_b0_bounds.2
      have hev_lt1 : ∀ᶠ τ in 𝓝[<] (tauStar β), κ_fn τ * (W_fn τ - 1) < 1 :=
        (((hκ_cont.mul (hW_cont.sub continuousAt_const)).tendsto).mono_left
          nhdsWithin_le_nhds).eventually (Iio_mem_nhds hprod_lt1)
      filter_upwards [Ioo_mem_nhdsLT hτs0, hev_lt1] with τ hτ hlt1
      have hτ0 : 0 < τ := hτ.1; have hτ1 : τ < 1 := hτ.2.trans hτs1
      have hκ_pos : 0 < κ_fn τ :=
        div_pos (mul_pos (cParam_pos hβ0 hβhalf hτ0 hτ1) (Real.rpow_pos_of_pos hτ0 _)) hq0
      have hW_gt : 1 < W_fn τ := by
        dsimp [W_fn]; rw [Real.rpow_neg hτ0.le, one_lt_inv_iff₀]
        exact ⟨Real.rpow_pos_of_pos hτ0 q, Real.rpow_lt_one hτ0.le hτ1 hq0⟩
      exact ⟨hτ0, hτ1, psiIter_three_pos_of_small hκ_pos hW_gt hlt1
        (integralIter_targetG_eq_psiIter hβ0 hβhalf hτ0 hτ1 2).2⟩
    · push Not at hcase
      have hκ_in : κ_fn (tauStar β) ∈ Ioo (78 / 25 : ℝ) (88 / 25) := by
        rw [hκ_star]
        refine ⟨lt_of_lt_of_le (by norm_num : (78 / 25 : ℝ) < (87 / 49) ^ 2 / 1) ?_,
                lt_of_le_of_lt (hκ_mono hβ0 hβ_lt.le (by norm_num)) (by norm_num)⟩
        exact (by norm_num : (87 / 49 : ℝ) ^ 2 / 1 = (1 - 38 / 125) ^ 2 / (1 - 2 * (38 / 125)) ^ 2)
          ▸ hκ_mono (by norm_num) hcase.le hβhalf
      have hW_in : W_fn (tauStar β) ∈ Ioo (164 / 125 : ℝ) (53 / 40) := by
        rw [hW_star]
        exact ⟨hW_b0_bounds.1.trans_le
                (Real.exp_le_exp.mpr (monotoneOn_wStarLog hb0_mem hβ_mem hcase.le)),
              (Real.exp_le_exp.mpr (monotoneOn_wStarLog hβ_mem hb1_mem hβ_lt.le)).trans_lt hW_b1_ub⟩
      have hev_κ : ∀ᶠ τ in 𝓝[<] (tauStar β), κ_fn τ ∈ Ioo (78 / 25 : ℝ) (88 / 25) :=
        (hκ_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds hκ_in.1 hκ_in.2)
      have hev_W : ∀ᶠ τ in 𝓝[<] (tauStar β), W_fn τ ∈ Ioo (164 / 125 : ℝ) (53 / 40) :=
        (hW_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually (Ioo_mem_nhds hW_in.1 hW_in.2)
      filter_upwards [Ioo_mem_nhdsLT hτs0, hev_κ, hev_W] with τ hτ hκ_mem hW_mem
      have hτ0 : 0 < τ := hτ.1; have hτ1 : τ < 1 := hτ.2.trans hτs1
      have hconj := integralIter_targetG_eq_psiIter hβ0 hβhalf hτ0 hτ1
      refine ⟨hτ0, hτ1, ?_⟩
      by_cases hsm : κ_fn τ * (W_fn τ - 1) < 1
      · exact psiIter_three_pos_of_small (by linarith [hκ_mem.1]) (by linarith [hW_mem.1]) hsm
          (hconj 2).2
      · push Not at hsm
        exact psiIter_three_pos_of_box hκ_mem.1.le hκ_mem.2.le hW_mem.1.le hW_mem.2.le hsm
          (hconj 1).2 (hconj 2).2
  filter_upwards [hev_psi3] with τ ⟨hτ0, hτ1, hpsi3⟩ a ha
  have ha0 : 0 < a := lt_of_lt_of_le hτ0 ha.1
  have hu_mem : a ^ (-q) ∈ Icc 1 (W_fn τ) :=
    ⟨by rw [Real.rpow_neg ha0.le, one_le_inv₀ (Real.rpow_pos_of_pos ha0 q)]
        exact Real.rpow_le_one ha0.le ha.2 hq0.le,
     by dsimp [W_fn]; rw [Real.rpow_neg ha0.le, Real.rpow_neg hτ0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hτ0 q) (Real.rpow_le_rpow hτ0.le ha.1 hq0.le)⟩
  rw [(integralIter_targetG_eq_psiIter hβ0 hβhalf hτ0 hτ1 3).1 a ha, targetG_def]
  exact mul_pos (mul_pos (mul_pos (cParam_pos hβ0 hβhalf hτ0 hτ1) (Real.rpow_pos_of_pos hτ0 _))
    (Real.rpow_pos_of_pos ha0 _)) (hpsi3 _ hu_mem)

/-- For any `0 < β < 1/2` satisfying `betaCondition β`, there exist `τ ∈ (0, tauStar β)` satisfying
all three parameter inequalities and a strictly positive `C¹` function `f` on `[τ, 1]` solving
`integralEqLHS τ f a = targetG β τ a` on `[τ, 1]`. -/
theorem exists_targetG_solution {β : ℝ} (hβ0 : 0 < β) (hβhalf : β < 1 / 2)
    (hβ : betaCondition β) :
    ∃ τ : ℝ, 0 < τ ∧ τ < tauStar β ∧ τ < 1 ∧
      cParam β τ < 1 ∧ -1 < paramCond2LHS β τ ∧ paramCond3LHS β τ < 1 ∧
      ∃ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc τ 1) ∧
        (∀ x ∈ Icc τ 1, 0 < f x ∧ f x ≤ targetG β τ x) ∧
        (∀ a ∈ Icc τ 1, integralEqLHS τ f a = targetG β τ a) := by
  obtain ⟨τ, ⟨hτ0, hτ_lt, hc_lt1, hcond2, hcond3⟩, hrG, hf3_pos⟩ :=
    ((eventually_tau_param_conditions hβ0 hβhalf hβ).and
      ((eventually_rGConst_targetG_lt_one hβ0 hβhalf hβ).and
        (eventually_iter_three_targetG_pos hβ0 hβhalf hβ))).exists
  have hτ1 : τ < 1 := hτ_lt.trans (tauStar_lt_one hβ0 hβhalf)
  have hG_contDiff : ContDiffOn ℝ 1 (targetG β τ) (Icc τ 1) :=
    (contDiffOn_const (c := cParam β τ * τ ^ (-β))).mul
      (ContDiffOn.rpow_const_of_ne contDiffOn_id fun x hx ↦ (lt_of_lt_of_le hτ0 hx.1).ne')
  have hG0 : ∀ x ∈ Icc τ 1, 0 ≤ targetG β τ x := fun x hx ↦ by
    rw [targetG_def]
    exact mul_nonneg (mul_nonneg (cParam_pos hβ0 hβhalf hτ0 hτ1).le (Real.rpow_nonneg hτ0.le _))
      (Real.rpow_nonneg (lt_of_lt_of_le hτ0 hx.1).le _)
  obtain ⟨L₁, hL₁, hg₂_c, hord, hsub, hsuper⟩ :=
    sub_super_of_integralIter_three_pos hτ0 hτ1 hG_contDiff hG0 hf3_pos
  obtain ⟨f, hf_c1, hf_bd, hf_eq⟩ :=
    schauder_integralEq_solution hτ0 hτ1 hG_contDiff hrG hL₁.continuousOn hg₂_c
      (fun x hx ↦ ⟨(hord x hx).1.le, (hord x hx).2.1, (hord x hx).2.2⟩) hsub hsuper
  exact ⟨τ, hτ0, hτ_lt, hτ1, hc_lt1, hcond2, hcond3, f, hf_c1,
    fun x hx ↦ ⟨lt_of_lt_of_le (hord x hx).1 (hf_bd x hx).1,
      (hf_bd x hx).2.trans ((hord x hx).2.2)⟩, hf_eq⟩

end Papers.arxiv_2307_07679
