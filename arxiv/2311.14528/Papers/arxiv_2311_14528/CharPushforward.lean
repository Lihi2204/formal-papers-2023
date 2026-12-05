module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Colombo, Gianluca Crippa, Elio
   Marconi, Laura V. Spinolo, "An overview on the local limit of non-local conservation laws,
   and a new proof of a compactness estimate", arXiv:2311.14528,
   https://arxiv.org/abs/2311.14528. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14528.GlobalFlow

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Characteristic Pushforward Integration and Restriction Identities for `arXiv:2311.14528`

This module establishes characteristic pushforward and restriction identities used in verifying
the distributional weak PDE formulation (`\eqref{e:nlc}`):

* `continuous_charLine_of_lip`: joint continuity of `(t, y) ↦ charLine V w t y 0`.
* `integral_mul_eq_integral_comp_charLine`: pushforward integration formula along the flow
  `y ↦ charLine V w t y 0` against any continuous compactly supported test function `ψ`.
* `charLine_eq_of_eq_on_nonneg`: agreement of characteristic lines on `[0, ∞)` when velocities
  agree on `[0, ∞) × ℝ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_14528

open Filter Function MeasureTheory Set
open scoped Topology

section CharPushforward

/-- Joint continuity of `(t, y) ↦ charLine V w t y 0` for bounded Lipschitz velocities. -/
theorem continuous_charLine_of_lip {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    {M_V : ℝ} (hbd : ∀ τ x : ℝ, |V (w τ x)| ≤ M_V) (hLx : 0 ≤ L_x) :
    Continuous (fun p : ℝ × ℝ ↦ charLine V w p.1 p.2 0) := by
  have hMV : 0 ≤ M_V := (abs_nonneg _).trans (hbd 0 0)
  refine continuous_iff_continuousAt.mpr fun (t₀, y₀) ↦ ?_
  refine Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_
  let E := Real.exp (((K_V : ℝ) * L_x) * (|t₀| + 1))
  let C := M_V + E + 1
  have hC : 0 < C := by positivity
  refine ⟨min 1 (δ / C), lt_min zero_lt_one (div_pos hδ hC), fun (t, y) hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hdist
  rw [Real.dist_eq]
  have htime : |charLine V w t y 0 - charLine V w t₀ y 0| ≤ M_V * |t - t₀| := by
    have hcomp' : charLine V w t y 0 = charLine V w t (charLine V w t₀ y 0) t₀ :=
      (charLine_comp_of_lip hV_lip hw_cont hw_lip 0 t₀ t y).symm
    rw [hcomp']
    exact charLine_time_diff_le hV_lip hw_cont hw_lip hbd t (charLine V w t₀ y 0) t₀
  have hspace : |charLine V w t₀ y 0 - charLine V w t₀ y₀ 0| ≤ E * |y - y₀| := by
    have hbd_exp := (charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip t₀ 0).2
    have hE_le : Real.exp (((K_V : ℝ) * L_x) * |t₀ - 0|) ≤ E := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [sub_zero]; linarith
    rcases le_total y₀ y with hle | hle
    · have h1 := hbd_exp y₀ y hle
      have hnn : 0 ≤ charLine V w t₀ y 0 - charLine V w t₀ y₀ 0 := by
        have hpos : 0 ≤ Real.exp (-((K_V : ℝ) * L_x) * |t₀ - 0|) * (y - y₀) := by positivity
        linarith [h1.1]
      rw [abs_of_nonneg hnn, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1.2.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr hle))
    · have h1 := hbd_exp y y₀ hle
      have hnn : 0 ≤ charLine V w t₀ y₀ 0 - charLine V w t₀ y 0 := by
        have hpos : 0 ≤ Real.exp (-((K_V : ℝ) * L_x) * |t₀ - 0|) * (y₀ - y) := by positivity
        linarith [h1.1]
      rw [abs_sub_comm (charLine V w t₀ y 0), abs_of_nonneg hnn,
        abs_sub_comm y y₀, abs_of_nonneg (sub_nonneg.mpr hle)]
      exact h1.2.trans (mul_le_mul_of_nonneg_right hE_le (sub_nonneg.mpr hle))
  have hm_bd : |t - t₀| < δ / C ∧ |y - y₀| < δ / C :=
    ⟨hdist.1.trans_le (min_le_right _ _), hdist.2.trans_le (min_le_right _ _)⟩
  calc |charLine V w t y 0 - charLine V w t₀ y₀ 0|
      ≤ |charLine V w t y 0 - charLine V w t₀ y 0| +
          |charLine V w t₀ y 0 - charLine V w t₀ y₀ 0| := abs_sub_le _ _ _
    _ ≤ M_V * |t - t₀| + E * |y - y₀| := add_le_add htime hspace
    _ ≤ M_V * max |t - t₀| |y - y₀| + E * max |t - t₀| |y - y₀| :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hMV)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
    _ = (M_V + E) * max |t - t₀| |y - y₀| := by ring
    _ ≤ C * max |t - t₀| |y - y₀| :=
        mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (le_max_of_le_left (abs_nonneg _))
    _ < C * (δ / C) := mul_lt_mul_of_pos_left (max_lt hm_bd.1 hm_bd.2) hC
    _ = δ := mul_div_cancel₀ δ hC.ne'

/-- Pushforward integration formula along `y ↦ charLine V w t y 0` against any continuous
compactly supported test function `ψ`. -/
theorem integral_mul_eq_integral_comp_charLine {V : ℝ → ℝ} {K_V : NNReal}
    (hV_lip : LipschitzWith K_V V) {w : ℝ → ℝ → ℝ} (hw_cont : Continuous (uncurry w))
    {L_x : ℝ} (hLx : 0 ≤ L_x)
    (hw_lip : ∀ τ x₁ x₂ : ℝ, |w τ x₁ - w τ x₂| ≤ L_x * |x₁ - x₂|)
    {u₀ ut : ℝ → ℝ} (hu₀_meas : AEStronglyMeasurable u₀ volume)
    (hu₀_bd : ∀ᵐ y : ℝ ∂volume, 0 ≤ u₀ y ∧ u₀ y ≤ 1)
    (hut_meas : AEStronglyMeasurable ut volume)
    (hut_bd : ∀ᵐ x : ℝ ∂volume, 0 ≤ ut x ∧ ut x ≤ 1)
    {t : ℝ}
    (hut_id : ∀ a b : ℝ, a ≤ b →
      ∫ x in a..b, ut x = ∫ y in (charLine V w 0 a t)..(charLine V w 0 b t), u₀ y)
    {ψ : ℝ → ℝ} (hψ_cont : Continuous ψ) (hψ_supp : HasCompactSupport ψ) :
    ∫ x : ℝ, ut x * ψ x = ∫ y : ℝ, u₀ y * ψ (charLine V w t y 0) := by
  let g : ℝ → ℝ := fun y ↦ charLine V w t y 0
  let gInv : ℝ → ℝ := fun x ↦ charLine V w 0 x t
  have hg_strict : StrictMono g :=
    (charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip t 0).1
  have hgInv_strict : StrictMono gInv :=
    (charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip 0 t).1
  have hg_inv_l : ∀ y : ℝ, gInv (g y) = y := fun y ↦ by
    dsimp [g, gInv]; exact charLine_inv_of_lip hV_lip hw_cont hw_lip 0 t y
  have hg_inv_r : ∀ x : ℝ, g (gInv x) = x := fun x ↦ by
    dsimp [g, gInv]; exact charLine_inv_of_lip hV_lip hw_cont hw_lip t 0 x
  have hg_cont : Continuous g := by
    refine Metric.continuous_iff.mpr fun y₀ δ hδ ↦ ?_
    let E := Real.exp (((K_V : ℝ) * L_x) * |t - 0|) + 1
    have hE : 0 < E := by positivity
    refine ⟨δ / E, div_pos hδ hE, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hbd := (charLine_exp_bounds_of_lip hV_lip hw_cont hLx hw_lip t 0).2
    rcases le_total y₀ y with hle | hle
    · have h := hbd y₀ y hle
      have hnn : 0 ≤ g y - g y₀ := by
        have hpos : 0 ≤ Real.exp (-((K_V : ℝ) * L_x) * |t - 0|) * (y - y₀) := by positivity
        dsimp [g]; linarith [h.1]
      rw [abs_of_nonneg hnn]
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy
      calc g y - g y₀ ≤ Real.exp (((K_V : ℝ) * L_x) * |t - 0|) * (y - y₀) := h.2
        _ ≤ E * (y - y₀) := by gcongr; dsimp [E]; linarith
        _ < E * (δ / E) := mul_lt_mul_of_pos_left hy hE
        _ = δ := mul_div_cancel₀ δ hE.ne'
    · have h := hbd y y₀ hle
      have hnn : 0 ≤ g y₀ - g y := by
        have hpos : 0 ≤ Real.exp (-((K_V : ℝ) * L_x) * |t - 0|) * (y₀ - y) := by positivity
        dsimp [g]; linarith [h.1]
      rw [abs_sub_comm, abs_of_nonneg hnn]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hy
      calc g y₀ - g y ≤ Real.exp (((K_V : ℝ) * L_x) * |t - 0|) * (y₀ - y) := h.2
        _ ≤ E * (y₀ - y) := by gcongr; dsimp [E]; linarith
        _ < E * (δ / E) := mul_lt_mul_of_pos_left hy hE
        _ = δ := mul_div_cancel₀ δ hE.ne'
  obtain ⟨R, hR_pos, hR_sub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport ψ ⊆ Ioo (-R) R := by
    obtain ⟨C, hC⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
    refine ⟨max C 0 + 1, by positivity, fun x hx ↦ ?_⟩
    have hcb := hC hx
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hcb
    exact ⟨by linarith [(abs_le.mp hcb).1, le_max_left C 0],
      by linarith [(abs_le.mp hcb).2, le_max_left C 0]⟩
  have hψ_out : ∀ x : ℝ, x ∉ Ioc (-R) R → ψ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (Ioo_subset_Ioc_self (hR_sub hmem))
  have hψ_comp_out : ∀ y : ℝ, y ∉ Ioc (gInv (-R)) (gInv R) → ψ (g y) = 0 := fun y hy ↦ by
    apply hψ_out
    intro hmem
    apply hy
    exact ⟨(hg_inv_l y) ▸ hgInv_strict hmem.1, (hg_inv_l y) ▸ hgInv_strict.monotone hmem.2⟩
  have hstep_Ioc : ∀ a b c : ℝ, a ≤ b →
      ∫ x : ℝ, ut x * (Ioc a b).indicator (fun _ ↦ c) x =
        ∫ y : ℝ, u₀ y * (Ioc a b).indicator (fun _ ↦ c) (g y) := by
    intro a b c hab
    have hL_eq : (fun x : ℝ ↦ ut x * (Ioc a b).indicator (fun _ ↦ c) x) =
        (Ioc a b).indicator (fun x ↦ c * ut x) := by
      ext x; by_cases hx : x ∈ Ioc a b <;> simp [hx, mul_comm]
    have hR_eq : (fun y : ℝ ↦ u₀ y * (Ioc a b).indicator (fun _ ↦ c) (g y)) =
        (Ioc (gInv a) (gInv b)).indicator (fun y ↦ c * u₀ y) := by
      ext y
      have hiff : g y ∈ Ioc a b ↔ y ∈ Ioc (gInv a) (gInv b) := by
        rw [mem_Ioc, mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨(hg_inv_l y) ▸ hgInv_strict h1, (hg_inv_l y) ▸ hgInv_strict.monotone h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨(hg_inv_r a) ▸ hg_strict h1, (hg_inv_r b) ▸ hg_strict.monotone h2⟩
      by_cases hy : y ∈ Ioc (gInv a) (gInv b)
      · simp [hy, hiff.mpr hy, mul_comm]
      · simp [hy, show g y ∉ Ioc a b from fun hc ↦ hy (hiff.mp hc)]
    rw [hL_eq, hR_eq, integral_indicator measurableSet_Ioc, integral_indicator measurableSet_Ioc]
    simp only [integral_const_mul]
    rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_of_le (hgInv_strict.monotone hab), hut_id a b hab]
  let part (n : ℕ) (k : ℕ) : ℝ := -R + (k : ℝ) * (2 * R / (2 ^ n : ℝ))
  let stepFn (n : ℕ) (x : ℝ) : ℝ :=
    ∑ k ∈ Finset.range (2 ^ n),
      (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) x
  have hint_pieceL : ∀ n k : ℕ,
      Integrable (fun x : ℝ ↦ ut x *
        (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) x) volume := by
    intro n k
    have heq : (fun x : ℝ ↦ ut x *
        (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) x) =
        (Ioc (part n k) (part n (k + 1))).indicator (fun x ↦ ψ (part n k) * ut x) := by
      ext x; by_cases hx : x ∈ Ioc (part n k) (part n (k + 1)) <;> simp [hx, mul_comm]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    refine (integrableOn_const (C := |ψ (part n k)|) measure_Ioc_lt_top.ne).mono'
      (hut_meas.const_mul _).restrict (ae_restrict_of_ae ?_)
    filter_upwards [hut_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hx.2
  have hint_pieceR : ∀ n k : ℕ,
      Integrable (fun y : ℝ ↦ u₀ y *
        (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) (g y)) volume := by
    intro n k
    have heq : (fun y : ℝ ↦ u₀ y *
        (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) (g y)) =
        (Ioc (gInv (part n k)) (gInv (part n (k + 1)))).indicator
          (fun y ↦ ψ (part n k) * u₀ y) := by
      ext y
      have hiff : g y ∈ Ioc (part n k) (part n (k + 1)) ↔
          y ∈ Ioc (gInv (part n k)) (gInv (part n (k + 1))) := by
        rw [mem_Ioc, mem_Ioc]
        constructor
        · intro ⟨h1, h2⟩
          exact ⟨(hg_inv_l y) ▸ hgInv_strict h1, (hg_inv_l y) ▸ hgInv_strict.monotone h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨(hg_inv_r (part n k)) ▸ hg_strict h1,
            (hg_inv_r (part n (k + 1))) ▸ hg_strict.monotone h2⟩
      by_cases hy : y ∈ Ioc (gInv (part n k)) (gInv (part n (k + 1)))
      · simp [hy, hiff.mpr hy, mul_comm]
      · simp [hy, show g y ∉ Ioc (part n k) (part n (k + 1)) from fun hc ↦ hy (hiff.mp hc)]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    refine (integrableOn_const (C := |ψ (part n k)|) measure_Ioc_lt_top.ne).mono'
      (hu₀_meas.const_mul _).restrict (ae_restrict_of_ae ?_)
    filter_upwards [hu₀_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hy.2
  have hstep_eq : ∀ n : ℕ, ∫ x : ℝ, ut x * stepFn n x = ∫ y : ℝ, u₀ y * stepFn n (g y) := by
    intro n
    simp only [stepFn, Finset.mul_sum]
    rw [integral_finsetSum _ (fun k _ ↦ hint_pieceL n k),
      integral_finsetSum _ (fun k _ ↦ hint_pieceR n k)]
    refine Finset.sum_congr rfl fun k _ ↦ hstep_Ioc _ _ _ ?_
    dsimp [part]; push_cast
    have hnn : (0 : ℝ) ≤ 2 * R / (2 ^ n : ℝ) := by positivity
    linarith
  have hpart_mem : ∀ n : ℕ, ∀ k ≤ 2 ^ n, part n k ∈ Icc (-R) R := by
    intro n k hk
    dsimp [part]
    have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    have hk_le : (k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
    have hdiv : (k : ℝ) * (2 * R / 2 ^ n) ≤ 2 ^ n * (2 * R / 2 ^ n) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    rw [mul_div_cancel₀ _ h2n] at hdiv
    have hnn : (0 : ℝ) ≤ (k : ℝ) * (2 * R / 2 ^ n) := by positivity
    exact ⟨by linarith, by linarith⟩
  have hstep_out : ∀ n : ℕ, ∀ x : ℝ, x ∉ Ioc (-R) R → stepFn n x = 0 := by
    intro n x hx
    dsimp [stepFn]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    refine Set.indicator_of_notMem (fun hmem ↦ hx ?_) _
    exact ⟨(hpart_mem n k hk.le).1.trans_lt hmem.1, hmem.2.trans (hpart_mem n (k + 1) hk).2⟩
  have hψ_unif : UniformContinuousOn ψ (Icc (-R) R) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hψ_cont.continuousOn
  have hunif_step : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x : ℝ,
      |ψ x - stepFn n x| ≤ δ := by
    intro δ hδ
    obtain ⟨η₁, hη₁, huc⟩ := Metric.uniformContinuousOn_iff.mp hψ_unif δ hδ
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hη₁ (by positivity : 0 < 2 * R))
      (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn x ↦ ?_⟩
    by_cases hx : x ∈ Ioc (-R) R
    · let s : ℝ := 2 * R / (2 ^ n : ℝ)
      have hs_pos : 0 < s := by positivity
      have hs_lt : s < η₁ := by
        have hpow : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ N :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
        have hlt1 : (1 / 2 : ℝ) ^ n < η₁ / (2 * R) := hpow.trans_lt hN
        have hlt2 := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hlt1
        have heq : (1 / 2 : ℝ) ^ n * (2 * R) = s := by
          dsimp [s]; rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
        linarith
      let m : ℕ := ⌈(x + R) / s⌉₊
      have hm_pos : 0 < m := Nat.ceil_pos.mpr (div_pos (by linarith [hx.1]) hs_pos)
      have hm_le : m ≤ 2 ^ n := by
        refine Nat.ceil_le.mpr ?_
        rw [div_le_iff₀ hs_pos]
        have h2n : ((2 ^ n : ℕ) : ℝ) * s = 2 * R := by
          dsimp [s]; push_cast; rw [mul_div_cancel₀ _ (by positivity)]
        linarith [hx.2]
      let k : ℕ := m - 1
      have hk_lt : k < 2 ^ n := by omega
      have hkm : k + 1 = m := by omega
      have hk_lo : part n k < x := by
        have hlt_m : (k : ℝ) < (x + R) / s := Nat.lt_ceil.mp (by omega : k < m)
        have := (lt_div_iff₀ hs_pos).mp hlt_m
        dsimp [part]; linarith
      have hx_hi : x ≤ part n (k + 1) := by
        have hle_m : (x + R) / s ≤ (m : ℝ) := Nat.le_ceil _
        have := (div_le_iff₀ hs_pos).mp hle_m
        dsimp [part]; rw [hkm]; linarith
      have hstep_val : stepFn n x = ψ (part n k) := by
        dsimp [stepFn]
        rw [Finset.sum_eq_single k]
        · exact Set.indicator_of_mem (⟨hk_lo, hx_hi⟩ : x ∈ Ioc (part n k) (part n (k + 1))) _
        · intro j hj hne
          refine Set.indicator_of_notMem (fun hmem ↦ hne ?_) _
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hjp : part n (j + 1) ≤ part n k := by
              dsimp [part]; push_cast
              have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
              have hmul : ((j : ℝ) + 1) * (2 * R / 2 ^ n) ≤ (k : ℝ) * (2 * R / 2 ^ n) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
              linarith
            linarith [hmem.2]
          · have hkj : part n (k + 1) ≤ part n j := by
              dsimp [part]; push_cast
              have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
              have hmul : ((k : ℝ) + 1) * (2 * R / 2 ^ n) ≤ (j : ℝ) * (2 * R / 2 ^ n) :=
                mul_le_mul_of_nonneg_right hle (by positivity)
              linarith
            linarith [hmem.1]
        · intro hnot; exact absurd (Finset.mem_range.mpr hk_lt) hnot
      rw [hstep_val]
      have hdiff_s : part n (k + 1) - part n k = s := by
        dsimp [part, s]; push_cast; ring
      have hdist : dist x (part n k) < η₁ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hk_lo)]
        linarith
      exact (huc x (Ioc_subset_Icc_self hx) (part n k) (hpart_mem n k hk_lt.le) hdist).le
    · rw [hψ_out x hx, hstep_out n x hx, sub_self, abs_zero]
      exact hδ.le
  obtain ⟨C_ψ, hC_ψ⟩ := hψ_cont.bounded_above_of_compact_support hψ_supp
  have hint_L : Integrable (fun x : ℝ ↦ ut x * ψ x) volume := by
    have heq : (fun x : ℝ ↦ ut x * ψ x) = (Ioc (-R) R).indicator (fun x ↦ ut x * ψ x) := by
      ext x; by_cases hx : x ∈ Ioc (-R) R
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, hψ_out x hx, mul_zero]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    refine (integrableOn_const (C := C_ψ) measure_Ioc_lt_top.ne).mono'
      (hut_meas.mul hψ_cont.aestronglyMeasurable).restrict (ae_restrict_of_ae ?_)
    filter_upwards [hut_bd] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)).trans (by simpa using hC_ψ x)
  have hint_R : Integrable (fun y : ℝ ↦ u₀ y * ψ (g y)) volume := by
    have heq : (fun y : ℝ ↦ u₀ y * ψ (g y)) =
        (Ioc (gInv (-R)) (gInv R)).indicator (fun y ↦ u₀ y * ψ (g y)) := by
      ext y; by_cases hy : y ∈ Ioc (gInv (-R)) (gInv R)
      · rw [Set.indicator_of_mem hy]
      · rw [Set.indicator_of_notMem hy, hψ_comp_out y hy, mul_zero]
    rw [heq, integrable_indicator_iff measurableSet_Ioc]
    refine (integrableOn_const (C := C_ψ) measure_Ioc_lt_top.ne).mono'
      (hu₀_meas.mul (hψ_cont.comp hg_cont).aestronglyMeasurable).restrict (ae_restrict_of_ae ?_)
    filter_upwards [hu₀_bd] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
    exact (mul_le_mul_of_nonneg_right hy.2 (abs_nonneg _)).trans (by simpa using hC_ψ _)
  have hint_stepL : ∀ n : ℕ, Integrable (fun x : ℝ ↦ ut x * stepFn n x) volume := fun n ↦ by
    have heq : (fun x : ℝ ↦ ut x * stepFn n x) =
        ∑ k ∈ Finset.range (2 ^ n),
          fun x ↦ ut x * (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) x := by
      ext x; simp [stepFn, Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum' _ fun k _ ↦ hint_pieceL n k
  have hint_stepR : ∀ n : ℕ, Integrable (fun y : ℝ ↦ u₀ y * stepFn n (g y)) volume := fun n ↦ by
    have heq : (fun y : ℝ ↦ u₀ y * stepFn n (g y)) =
        ∑ k ∈ Finset.range (2 ^ n),
          fun y ↦ u₀ y *
            (Ioc (part n k) (part n (k + 1))).indicator (fun _ ↦ ψ (part n k)) (g y) := by
      ext y; simp [stepFn, Finset.mul_sum]
    rw [heq]
    exact integrable_finsetSum' _ fun k _ ↦ hint_pieceR n k
  have hdiff_close : ∀ δ : ℝ, 0 < δ →
      |(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| ≤
        ((2 * R) + (gInv R - gInv (-R)) + 1) * δ := by
    intro δ hδ
    obtain ⟨N, hN⟩ := hunif_step δ hδ
    have hL_bd : |(∫ x : ℝ, ut x * ψ x) - ∫ x : ℝ, ut x * stepFn N x| ≤ (2 * R) * δ := by
      rw [← integral_sub hint_L (hint_stepL N)]
      have heq_sub : (fun x : ℝ ↦ ut x * ψ x - ut x * stepFn N x) =
          (Ioc (-R) R).indicator (fun x ↦ ut x * (ψ x - stepFn N x)) := by
        ext x; by_cases hx : x ∈ Ioc (-R) R
        · simp [hx, mul_sub]
        · simp [hx, hψ_out x hx, hstep_out N x hx]
      rw [heq_sub, integral_indicator measurableSet_Ioc, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_dom : IntegrableOn (fun _ : ℝ ↦ δ) (Ioc (-R) R) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hle_dom : ∫ x in Ioc (-R) R, ‖ut x * (ψ x - stepFn N x)‖ ≤
          ∫ _ in Ioc (-R) R, δ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_dom (ae_restrict_of_ae ?_)
        filter_upwards [hut_bd] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
        exact (mul_le_mul hx.2 (hN N le_rfl x) (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
      have hint_c : ∫ _ in Ioc (-R) R, δ = (2 * R) * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by linarith)]
        ring
      exact hle_dom.trans_eq hint_c
    have hR_bd : |(∫ y : ℝ, u₀ y * ψ (g y)) - ∫ y : ℝ, u₀ y * stepFn N (g y)| ≤
        (gInv R - gInv (-R)) * δ := by
      rw [← integral_sub hint_R (hint_stepR N)]
      have heq_sub : (fun y : ℝ ↦ u₀ y * ψ (g y) - u₀ y * stepFn N (g y)) =
          (Ioc (gInv (-R)) (gInv R)).indicator (fun y ↦ u₀ y * (ψ (g y) - stepFn N (g y))) := by
        ext y; by_cases hy : y ∈ Ioc (gInv (-R)) (gInv R)
        · simp [hy, mul_sub]
        · have hgy_out : g y ∉ Ioc (-R) R := fun hmem ↦ hy
            ⟨(hg_inv_l y) ▸ hgInv_strict hmem.1, (hg_inv_l y) ▸ hgInv_strict.monotone hmem.2⟩
          simp [hy, hψ_out (g y) hgy_out, hstep_out N (g y) hgy_out]
      rw [heq_sub, integral_indicator measurableSet_Ioc, ← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint_dom : IntegrableOn (fun _ : ℝ ↦ δ) (Ioc (gInv (-R)) (gInv R)) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      have hle_dom : ∫ y in Ioc (gInv (-R)) (gInv R), ‖u₀ y * (ψ (g y) - stepFn N (g y))‖ ≤
          ∫ _ in Ioc (gInv (-R)) (gInv R), δ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          hint_dom (ae_restrict_of_ae ?_)
        filter_upwards [hu₀_bd] with y hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy.1]
        exact (mul_le_mul hy.2 (hN N le_rfl (g y)) (abs_nonneg _) zero_le_one).trans_eq
          (one_mul δ)
      have hle_gInv : gInv (-R) ≤ gInv R := hgInv_strict.monotone (by linarith)
      have hint_c : ∫ _ in Ioc (gInv (-R)) (gInv R), δ = (gInv R - gInv (-R)) * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hle_gInv]
      exact hle_dom.trans_eq hint_c
    calc |(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)|
        = |((∫ x : ℝ, ut x * ψ x) - ∫ x : ℝ, ut x * stepFn N x) -
            ((∫ y : ℝ, u₀ y * ψ (g y)) - ∫ y : ℝ, u₀ y * stepFn N (g y))| := by
          rw [hstep_eq N]; ring_nf
      _ ≤ |(∫ x : ℝ, ut x * ψ x) - ∫ x : ℝ, ut x * stepFn N x| +
            |(∫ y : ℝ, u₀ y * ψ (g y)) - ∫ y : ℝ, u₀ y * stepFn N (g y)| := abs_sub _ _
      _ ≤ (2 * R) * δ + (gInv R - gInv (-R)) * δ := add_le_add hL_bd hR_bd
      _ ≤ ((2 * R) + (gInv R - gInv (-R)) + 1) * δ := by nlinarith
  by_contra hne
  have hpos : 0 < |(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| := by
    dsimp [g]; exact abs_pos.mpr (sub_ne_zero.mpr hne)
  have hKpos : 0 < (2 * R) + (gInv R - gInv (-R)) + 1 := by
    have : gInv (-R) ≤ gInv R := hgInv_strict.monotone (by linarith)
    linarith
  have hδ := hdiff_close (|(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| /
    (2 * ((2 * R) + (gInv R - gInv (-R)) + 1))) (by positivity)
  have hmul_lt : ((2 * R) + (gInv R - gInv (-R)) + 1) *
      (|(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| /
        (2 * ((2 * R) + (gInv R - gInv (-R)) + 1))) <
      |(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| := by
    have heq : ((2 * R) + (gInv R - gInv (-R)) + 1) *
        (|(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| /
          (2 * ((2 * R) + (gInv R - gInv (-R)) + 1))) =
        |(∫ x : ℝ, ut x * ψ x) - ∫ y : ℝ, u₀ y * ψ (g y)| / 2 := by
      field_simp
    linarith
  linarith

/-- Agreement of characteristic lines on `[0, ∞)` when velocities agree on `[0, ∞) × ℝ`. -/
theorem charLine_eq_of_eq_on_nonneg {V : ℝ → ℝ} {K_V : NNReal} (hV_lip : LipschitzWith K_V V)
    {w₁ w₂ : ℝ → ℝ → ℝ} (hw₁_cont : Continuous (uncurry w₁)) (hw₂_cont : Continuous (uncurry w₂))
    {L_x : ℝ} (hw₁_lip : ∀ τ x₁ x₂ : ℝ, |w₁ τ x₁ - w₁ τ x₂| ≤ L_x * |x₁ - x₂|)
    (hw₂_lip : ∀ τ x₁ x₂ : ℝ, |w₂ τ x₁ - w₂ τ x₂| ≤ L_x * |x₁ - x₂|)
    (heq : ∀ τ : ℝ, 0 ≤ τ → ∀ x : ℝ, w₁ τ x = w₂ τ x)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (y : ℝ) :
    charLine V w₁ t y s = charLine V w₂ t y s := by
  let a : ℝ := min s t
  let b : ℝ := max s t
  have ha_nn : 0 ≤ a := le_min hs ht
  have hs_mem : s ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht_mem : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  let F₂ : ℝ → ℝ → ℝ := fun τ x ↦ V (w₂ τ x)
  have hF₂_cont : ContinuousOn (uncurry F₂) (Icc a b ×ˢ univ) :=
    (hV_lip.continuous.comp hw₂_cont).continuousOn
  have hF₂_lip : ∀ τ ∈ Icc a b, ∀ x₁ x₂ : ℝ,
      ‖F₂ τ x₁ - F₂ τ x₂‖ ≤ ((K_V : ℝ) * L_x) * ‖x₁ - x₂‖ := fun τ _ x₁ x₂ ↦ by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hV := hV_lip.dist_le_mul (w₂ τ x₁) (w₂ τ x₂)
    rw [Real.dist_eq, Real.dist_eq] at hV
    exact (hV.trans (mul_le_mul_of_nonneg_left (hw₂_lip τ x₁ x₂) K_V.coe_nonneg)).trans_eq (by ring)
  let γ : ℝ → ℝ := fun τ ↦ charLine V w₁ τ y s
  have hγ_cont : ContinuousOn γ (Icc a b) :=
    (continuous_iff_continuousAt.mpr fun τ ↦
      (charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_lip y s τ).continuousAt).continuousOn
  have hγ_deriv : ∀ τ ∈ Icc a b, HasDerivWithinAt γ (F₂ τ (γ τ)) (Icc a b) τ := fun τ hτ ↦ by
    have hd := charLine_hasDerivAt_of_lip hV_lip hw₁_cont hw₁_lip y s τ
    have heqτ : V (w₁ τ (γ τ)) = F₂ τ (γ τ) := by
      dsimp [F₂]; rw [heq τ (ha_nn.trans hτ.1)]
    exact (heqτ ▸ hd).hasDerivWithinAt
  have hflow := ODE.eq_nonautFlow_of_hasDerivWithinAt hs_mem hF₂_cont hF₂_lip hγ_cont
    (charLine_self V w₁ s y) hγ_deriv ht_mem
  have hgl := ODE.nonautFlowGlobal_eq_nonautFlow (F := F₂) hs_mem ht_mem hF₂_cont hF₂_lip y
  change γ t = charLine V w₂ t y s
  rw [hflow, ← hgl, charLine_apply]

end CharPushforward

end Papers.arxiv_2311_14528
