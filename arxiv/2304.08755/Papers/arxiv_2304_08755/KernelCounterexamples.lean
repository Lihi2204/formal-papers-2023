module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zhanpeng Gu, Dunyan Yan, Zhongci
   Hang, "Sharp bounds for a class of integral operators in weighted-type spaces on Heisenberg
   group", arXiv:2304.08755, https://arxiv.org/abs/2304.08755. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08755.HorizontalKernels

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Horizontal Invariance Counterexamples for Multilinear Kernels on $\mathbb{H}^n$

Counterexamples showing why Definition 2 (`main.tex:130–145`) and Theorem 2 (`main.tex:155–166`)
require full Korányi spherical symmetry (`IsHomogeneousSphericalKernel` / `HasDilationReduction`)
and Carnot homogeneity degree `-mQ` rather than diagonal `SO(n)` invariance alone:

1. `soInvariantVerticalKernel_counterexample`: nonnegative, continuous away from
   `(1, fun _ ↦ 1)`, Carnot `-Q`-homogeneous, and `O(n) × O(n)` (hence diagonal `SO(n)`)
   invariant with `H_1 = 0 < ∞`:
   - at `α = fun _ ↦ 1`, `T_1` is bounded on `H^\infty_1`, yet fails `HasDilationReduction` and
     satisfies `‖T_1‖ ≠ H_1 = 0`;
   - at `α = fun _ ↦ 4` (`0 < α`), `H_1 = 0 < ∞`, yet `T_1` maps a truncated power function in
     `H^\infty_4` (with integrable kernel product everywhere) outside `H^\infty_4`.
2. `soInvariantUnboundedKernel_counterexample`: at `α = fun _ ↦ 1` (`0 < 1 < Q`),
   `soInvariantUnboundedKernel 1` is nonnegative, Carnot `-Q`-homogeneous, and `O(n) × O(n)`
   (hence diagonal `SO(n)`) invariant with `H_1 = 0 < ∞`, yet maps `extremalPowerFun 1 1`
   outside `H^\infty_1`.
-/

namespace Papers.arxiv_2304_08755

open MeasureTheory Set Filter
open scoped ENNReal NNReal

public section

section LocalHelpers

private instance instSigmaFiniteVolumeHeisenbergCex (n : ℕ) :
    SigmaFinite (volume : Measure (HeisenbergGroupN n)) where
  out' := ⟨⟨fun k : ℕ ↦ Metric.closedBall (1 : HeisenbergGroupN n) (k : ℝ),
    fun _ ↦ Set.mem_univ _,
    fun k ↦ by
      rw [HeisenbergGroupN.volume_closedBall_eq (1 : HeisenbergGroupN n) (Nat.cast_nonneg k)]
      exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
        (HeisenbergGroupN.unitKoranyiBallVol_lt_top n).ne ENNReal.ofReal_ne_top),
    Metric.iUnion_closedBall_nat (1 : HeisenbergGroupN n)⟩⟩

private lemma continuous_koranyiNorm_cex {n : ℕ} :
    Continuous (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have heq : (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 := by
    ext η; rw [HeisenbergGroupN.dist_one_right]
  rw [heq]; exact continuous_id.dist continuous_const

private lemma continuous_τ_cex {n : ℕ} : Continuous (fun η : HeisenbergGroupN n ↦ η.τ) :=
  continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)

private lemma continuous_x_norm_cex {n : ℕ} : Continuous (fun η : HeisenbergGroupN n ↦ ‖η.x‖) :=
  continuous_norm.comp (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)

private lemma continuous_y_norm_cex {n : ℕ} : Continuous (fun η : HeisenbergGroupN n ↦ ‖η.y‖) :=
  continuous_norm.comp
    (continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous))

private lemma integrable_soInvariantVertical_ext {x : HeisenbergGroupN 1} (hx : x ≠ 1) :
    Integrable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
      soInvariantVerticalKernel 1 x y * extremalPowerFun 1 1 (y 0)) volume := by
  classical
  have hrx : 0 < HeisenbergGroupN.koranyiNorm x :=
    lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
      (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx))
  have hdom := integrable_koranyiRadial_pi_ext hrx rfl
  have hmeas : AEStronglyMeasurable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
      soInvariantVerticalKernel 1 x y * extremalPowerFun 1 1 (y 0)) volume := by
    have hK : Continuous (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        soInvariantVerticalKernel 1 x y) :=
      ContinuousOn.comp_continuous soInvariantVerticalKernel_continuousOn
        (continuous_const.prodMk continuous_id) fun y h ↦ hx h.1
    have h0 : Continuous fun y : Fin 1 → HeisenbergGroupN 1 ↦
        HeisenbergGroupN.koranyiNorm (y 0) :=
      continuous_koranyiNorm_cex.comp (continuous_apply 0)
    have hset : MeasurableSet
        {y : Fin 1 → HeisenbergGroupN 1 | HeisenbergGroupN.koranyiNorm (y 0) = 0} :=
      measurableSet_eq_fun h0.measurable measurable_const
    have hf : Measurable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        extremalPowerFun 1 1 (y 0)) := by
      change Measurable fun y : Fin 1 → HeisenbergGroupN 1 ↦
        if HeisenbergGroupN.koranyiNorm (y 0) = 0 then 0
        else HeisenbergGroupN.koranyiNorm (y 0) ^ (-1 : ℝ)
      exact Measurable.ite hset measurable_const (h0.measurable.pow_const (-1 : ℝ))
    exact (hK.measurable.mul hf).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  have hf_nn : 0 ≤ extremalPowerFun 1 1 (y 0) := by
    by_cases hy0 : y 0 = 1
    · rw [hy0, extremalPowerFun_one]
    · rw [extremalPowerFun_of_ne_one hy0]
      exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (soInvariantVerticalKernel_nonneg 1 x y) hf_nn)]
  exact mul_le_mul_of_nonneg_right (soInvariantVerticalKernel_le_koranyiRadialKernel hx y) hf_nn

end LocalHelpers

/-- Explicit unboundedness witness for `soInvariantVerticalKernel 1` at `α = fun _ ↦ 4` (`0 < α`):
`H_1 = 0 < ∞`, yet a truncated power function in `H^\infty_4` (with everywhere-integrable kernel
product) maps outside `H^\infty_4`. -/
theorem soInvariantVerticalKernel_unbounded_four :
    ∃ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
      (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (4 : ℝ) (f i)) ∧
      (∀ x : HeisenbergGroupN 1, Integrable
        (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f i (y i)) volume) ∧
      multilinearSharpConst (n := 1) 1 (soInvariantVerticalKernel 1)
        (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 4) = 0 ∧
      ¬ MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (4 : ℝ))
        (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) := by
  classical
  let f4_0 : HeisenbergGroupN 1 → ℝ := fun η ↦
    if 1 < HeisenbergGroupN.koranyiNorm η then HeisenbergGroupN.koranyiNorm η ^ (-4 : ℝ) else 0
  let f4 : Fin 1 → HeisenbergGroupN 1 → ℝ := fun _ ↦ f4_0
  have hf4_meas : Measurable f4_0 :=
    Measurable.ite (isOpen_lt continuous_const continuous_koranyiNorm_cex).measurableSet
      (continuous_koranyiNorm_cex.measurable.pow_const (-4)) measurable_const
  have hf4_mem : MemHeisenbergWeightedInfty 1 4 f4_0 := by
    rw [memHeisenbergWeightedInfty_iff]
    refine ⟨hf4_meas.aemeasurable.aestronglyMeasurable, ?_⟩
    have hess : essSup (fun η : HeisenbergGroupN 1 ↦
        ENNReal.ofReal (HeisenbergGroupN.koranyiNorm η ^ (4 : ℝ) * |f4_0 η|)) volume ≤ 1 := by
      refine essSup_le_of_ae_le 1 (Eventually.of_forall fun η ↦ ?_)
      dsimp only [f4_0]
      split_ifs with hη
      · have hη_pos : 0 < HeisenbergGroupN.koranyiNorm η := zero_lt_one.trans hη
        rw [abs_of_nonneg (Real.rpow_nonneg hη_pos.le _), ← Real.rpow_add hη_pos,
          add_neg_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      · simp
    exact hess.trans_lt ENNReal.one_lt_top
  have hint_all : ∀ x : HeisenbergGroupN 1, Integrable
      (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) volume := by
    intro x
    let dom1 : HeisenbergGroupN 1 → ℝ := fun η ↦
      if 1 < HeisenbergGroupN.koranyiNorm η then HeisenbergGroupN.koranyiNorm η ^ (-8 : ℝ) else 0
    have hdom_rad : IntegrableOn
        (fun s : ℝ ↦ (sphereMeasureFormula 1 * s ^ (2 * 1 + 1)) *
          (if 1 < s then s ^ (-8 : ℝ) else 0)) (Set.Ioi 0) volume := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1), integrableOn_union]
      refine ⟨?_, ?_⟩
      · refine (integrableOn_zero (μ := volume) (s := Set.Ioc 0 1)).congr_fun (fun s hs ↦ ?_)
          measurableSet_Ioc
        have hnot : ¬1 < s := not_lt.mpr hs.2
        simp [hnot]
      · have hdom : IntegrableOn (fun s : ℝ ↦ sphereMeasureFormula 1 * s ^ (-5 : ℝ))
            (Set.Ioi 1) volume :=
          (integrableOn_Ioi_rpow_of_lt (by norm_num : (-5 : ℝ) < -1) zero_lt_one).const_mul _
        refine hdom.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
        have hs1 : 1 < s := hs
        have hs0 : 0 < s := zero_lt_one.trans hs1
        simp only [hs1, ↓reduceIte]
        rw [← Real.rpow_natCast s (2 * 1 + 1), mul_assoc, ← Real.rpow_add hs0]
        congr 2; norm_num
    have hdom1_int : Integrable dom1 volume := by
      have hmeas_g : Measurable (fun s : ℝ ↦ if 1 < s then s ^ (-8 : ℝ) else 0) :=
        Measurable.ite measurableSet_Ioi (measurable_id.pow_const (-8)) measurable_const
      exact (integrable_comp_koranyiNorm_iff le_rfl hmeas_g).mpr hdom_rad
    let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
    have hdom_pi : Integrable (fun y : Fin 1 → HeisenbergGroupN 1 ↦ dom1 (y 0)) volume := by
      refine ((he.integrable_comp_emb e.measurableEmbedding).mpr hdom1_int).congr ?_
      exact Eventually.of_forall fun y ↦ by simp [e]
    have hmeas_int : AEStronglyMeasurable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) volume := by
      have hK : Measurable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          soInvariantVerticalKernel 1 x y) := by
        have heq : (fun y : Fin 1 → HeisenbergGroupN 1 ↦ soInvariantVerticalKernel 1 x y) =
            fun y ↦ by
              classical
              exact if x = 1 ∧ ∀ i : Fin 1, y i = 1 then 0
                else x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
                  ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^
                    (-((1 : ℕ) : ℝ) * homDim 1 / 4 - 1) := by
          ext y; rw [soInvariantVerticalKernel_def]
        rw [heq]
        by_cases hx1 : x = 1
        · subst hx1
          simp only [HeisenbergGroupN.one_τ, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_mul, ite_self, measurable_const]
        · have heq2 : (fun y : Fin 1 → HeisenbergGroupN 1 ↦ by
              classical
              exact if x = 1 ∧ ∀ i : Fin 1, y i = 1 then (0 : ℝ)
                else x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
                  ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^
                    (-((1 : ℕ) : ℝ) * homDim 1 / 4 - 1)) =
              fun y ↦ x.τ ^ 2 * (HeisenbergGroupN.koranyiNorm x ^ 4 +
                HeisenbergGroupN.koranyiNorm (y 0) ^ 4) ^
                  (-((1 : ℕ) : ℝ) * homDim 1 / 4 - 1) := by
            ext y; simp [hx1]
          rw [heq2]
          have h0 : Continuous fun y : Fin 1 → HeisenbergGroupN 1 ↦
              HeisenbergGroupN.koranyiNorm (y 0) :=
            continuous_koranyiNorm_cex.comp (continuous_apply 0)
          exact Measurable.const_mul
            (((h0.measurable.pow_const 4).const_add _).pow_const _) _
      simp_rw [Fin.prod_univ_one]
      exact (hK.mul (hf4_meas.comp (measurable_pi_apply 0))).aestronglyMeasurable
    refine hdom_pi.mono' hmeas_int (Eventually.of_forall fun y ↦ ?_)
    rw [Fin.prod_univ_one]
    dsimp only [f4, f4_0, dom1]
    split_ifs with hy
    · have hy_pos : 0 < HeisenbergGroupN.koranyiNorm (y 0) := zero_lt_one.trans hy
      have hy_ne : y 0 ≠ 1 :=
        mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mpr hy_pos.ne'
      have hne : ¬(x = 1 ∧ ∀ i : Fin 1, y i = 1) := fun h ↦ hy_ne (h.2 0)
      have hnn : 0 ≤ soInvariantVerticalKernel 1 x y *
          HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) :=
        mul_nonneg (soInvariantVerticalKernel_nonneg 1 x y) (Real.rpow_nonneg hy_pos.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have he1 : -((1 : ℕ) : ℝ) * homDim 1 / 4 - 1 = (-2 : ℝ) := by rw [homDim_def]; norm_num
      have hS_pos : 0 < HeisenbergGroupN.koranyiNorm x ^ 4 +
          HeisenbergGroupN.koranyiNorm (y 0) ^ 4 := by
        linarith [pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg x) 4, pow_pos hy_pos 4]
      have hτ : x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 +
          HeisenbergGroupN.koranyiNorm (y 0) ^ 4 := by
        have h1 := HeisenbergGroupN.abs_τ_le_koranyiNorm_sq x
        have h2 : x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 := by
          calc x.τ ^ 2 = |x.τ| ^ 2 := (sq_abs x.τ).symm
            _ ≤ (HeisenbergGroupN.koranyiNorm x ^ 2) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) h1 2
            _ = HeisenbergGroupN.koranyiNorm x ^ 4 := by ring
        linarith [pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg (y 0)) 4]
      have hK_le : soInvariantVerticalKernel 1 x y ≤
          HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) := by
        rw [soInvariantVerticalKernel_of_ne 1 hne, Fin.sum_univ_one, he1,
          Real.rpow_neg hS_pos.le, Real.rpow_two, ← div_eq_mul_inv]
        have h1 : x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 4 +
              HeisenbergGroupN.koranyiNorm (y 0) ^ 4) ^ 2 ≤
            (HeisenbergGroupN.koranyiNorm x ^ 4 +
              HeisenbergGroupN.koranyiNorm (y 0) ^ 4)⁻¹ := by
          rw [div_le_iff₀ (sq_pos_of_pos hS_pos)]
          calc x.τ ^ 2 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 +
                HeisenbergGroupN.koranyiNorm (y 0) ^ 4 := hτ
            _ = (HeisenbergGroupN.koranyiNorm x ^ 4 +
                  HeisenbergGroupN.koranyiNorm (y 0) ^ 4)⁻¹ *
                  (HeisenbergGroupN.koranyiNorm x ^ 4 +
                    HeisenbergGroupN.koranyiNorm (y 0) ^ 4) ^ 2 := by
                rw [sq, ← mul_assoc, inv_mul_cancel₀ hS_pos.ne', one_mul]
        have h2 : (HeisenbergGroupN.koranyiNorm x ^ 4 +
              HeisenbergGroupN.koranyiNorm (y 0) ^ 4)⁻¹ ≤
            HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) := by
          rw [Real.rpow_neg hy_pos.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
            Real.rpow_natCast, inv_le_inv₀ hS_pos (pow_pos hy_pos 4)]
          linarith [pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg x) 4]
        exact h1.trans h2
      calc soInvariantVerticalKernel 1 x y * HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)
          ≤ HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) *
              HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) :=
            mul_le_mul_of_nonneg_right hK_le (Real.rpow_nonneg hy_pos.le _)
        _ = HeisenbergGroupN.koranyiNorm (y 0) ^ (-8 : ℝ) := by
            rw [← Real.rpow_add hy_pos]; norm_num
    · simp
  have hH_zero : multilinearSharpConst (n := 1) 1 (soInvariantVerticalKernel 1)
      (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 4) = 0 := by
    rw [multilinearSharpConst_def]
    have hzero : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        soInvariantVerticalKernel 1 (koranyiUnitE1 (le_rfl : 1 ≤ 1)) y *
          ∏ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ (-(4 : ℝ))) =
        fun _ ↦ 0 := by
      ext y; simp
    rw [hzero, integral_zero]
  refine ⟨f4, fun _ ↦ hf4_mem, hint_all, hH_zero, ?_⟩
  intro hmem
  have hmem4 : MemHeisenbergWeightedInfty 1 4
      (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4) := by simpa using hmem
  let M : ℝ := heisenbergWeightedNorm 1 4
    (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4)
  have hω_pos : 0 < sphereMeasureFormula 1 := sphereMeasureFormula_pos le_rfl
  let R : ℝ := max 2 (Real.exp (36 * (M + 1) / sphereMeasureFormula 1 + 1))
  have hR_ge2 : 2 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hlog_ge : 36 * (M + 1) / sphereMeasureFormula 1 + 1 ≤ Real.log R := by
    rw [Real.le_log_iff_exp_le hR_pos]; exact le_max_right _ _
  have hM_lt_log : M + 1 ≤ (1 / 36 : ℝ) * sphereMeasureFormula 1 * Real.log R := by
    have h1 : 36 * (M + 1) / sphereMeasureFormula 1 ≤ Real.log R := by linarith
    have h2 : 36 * (M + 1) ≤ sphereMeasureFormula 1 * Real.log R := by
      linarith [(div_le_iff₀ hω_pos).mp h1]
    linarith
  let U_R : Set (HeisenbergGroupN 1) :=
    {x | R ^ 2 < x.τ ∧ x.τ < 2 * R ^ 2 ∧ ‖x.x‖ < R / 2 ∧ ‖x.y‖ < R / 2}
  have hUR_open : IsOpen U_R :=
    (isOpen_lt continuous_const continuous_τ_cex).inter
      ((isOpen_lt continuous_τ_cex continuous_const).inter
        ((isOpen_lt continuous_x_norm_cex continuous_const).inter
          (isOpen_lt continuous_y_norm_cex continuous_const)))
  have hUR_ne : U_R.Nonempty := ⟨⟨0, 0, (3 / 2) * R ^ 2⟩, by
    simp only [U_R, mem_ofPred_eq, norm_zero]
    refine ⟨?_, ?_, by positivity, by positivity⟩ <;> nlinarith [sq_pos_of_pos hR_pos]⟩
  let S_R : Set (Fin 1 → HeisenbergGroupN 1) :=
    {y | 1 < HeisenbergGroupN.koranyiNorm (y 0) ∧ HeisenbergGroupN.koranyiNorm (y 0) < R}
  let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
  have he : MeasurePreserving e volume volume :=
    volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
  let V_R : Set (HeisenbergGroupN 1) :=
    {η | 1 < HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < R}
  have hVR_open : IsOpen V_R :=
    (isOpen_lt continuous_const continuous_koranyiNorm_cex).inter
      (isOpen_lt continuous_koranyiNorm_cex continuous_const)
  have hS_meas : MeasurableSet S_R := by
    have heq : S_R = e ⁻¹' V_R := rfl
    rw [heq]; exact e.measurable hVR_open.measurableSet
  have hS_fin : volume S_R < ⊤ := by
    let Box : Set (HeisenbergGroupN 1) := Metric.closedBall 1 R
    have hVR_sub : V_R ⊆ Box := fun η hη ↦ by
      simp only [Box, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right]; exact hη.2.le
    have hVR_fin : volume V_R < ⊤ := (measure_mono hVR_sub).trans_lt (by
      rw [HeisenbergGroupN.volume_closedBall_eq 1 hR_pos.le]
      exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top 1)
        ENNReal.ofReal_lt_top)
    have heq : S_R = e ⁻¹' V_R := rfl
    rwa [heq, he.measure_preimage hVR_open.measurableSet.nullMeasurableSet]
  have hSR_int : (∫ y in S_R, HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) =
      sphereMeasureFormula 1 * Real.log R := by
    let g_rad : ℝ → ℝ := (Ioo (1 : ℝ) R).indicator (fun r ↦ r ^ (-4 : ℝ))
    have hg_meas : Measurable g_rad :=
      (measurable_id.pow_const (-4)).indicator measurableSet_Ioo
    have hpreV : V_R = (HeisenbergGroupN.koranyiNorm : HeisenbergGroupN 1 → ℝ) ⁻¹' Ioo 1 R := by
      ext η; simp [V_R, mem_Ioo]
    have hrad_comp : (∫ η : HeisenbergGroupN 1, g_rad (HeisenbergGroupN.koranyiNorm η)) =
        sphereMeasureFormula 1 * Real.log R := by
      rw [integral_comp_koranyiNorm le_rfl hg_meas]
      have heq_on : EqOn (fun r : ℝ ↦ (sphereMeasureFormula 1 * r ^ (2 * 1 + 1)) * g_rad r)
          ((Ioo (1 : ℝ) R).indicator (fun r : ℝ ↦ sphereMeasureFormula 1 * r ^ (-1 : ℝ)))
          (Ioi 0) := by
        intro r _
        by_cases hr : r ∈ Ioo (1 : ℝ) R
        · have hr0 : 0 < r := zero_lt_one.trans hr.1
          simp only [g_rad, indicator_of_mem hr]
          rw [mul_assoc, ← Real.rpow_natCast r (2 * 1 + 1), ← Real.rpow_add hr0]
          congr 2; norm_num
        · simp [g_rad, indicator_of_notMem hr]
      rw [setIntegral_congr_fun measurableSet_Ioi heq_on,
        setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi zero_le_one)),
        ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith : 1 ≤ R),
        intervalIntegral.integral_const_mul]
      have hlog_eq : (∫ r in (1 : ℝ)..R, r ^ (-1 : ℝ)) = Real.log R := by
        simp_rw [Real.rpow_neg_one]
        have h0_not : (0 : ℝ) ∉ uIcc 1 R := by
          rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ R)]; exact fun h ↦ by linarith [h.1]
        rw [integral_inv h0_not, div_one]
      rw [hlog_eq]
    have heq_ind : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        g_rad (HeisenbergGroupN.koranyiNorm (e y))) =
        S_R.indicator (fun y ↦ HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) := by
      ext y
      have he0 : e y = y 0 := rfl
      by_cases hy : y ∈ S_R
      · have hy' : (y 0).koranyiNorm ∈ Ioo (1 : ℝ) R := hy
        rw [indicator_of_mem hy, he0]; exact indicator_of_mem hy' _
      · have hy' : (y 0).koranyiNorm ∉ Ioo (1 : ℝ) R := hy
        rw [indicator_of_notMem hy, he0]; exact indicator_of_notMem hy' _
    rw [← hrad_comp, ← he.integral_comp' (fun η ↦ g_rad (HeisenbergGroupN.koranyiNorm η)),
      heq_ind, integral_indicator hS_meas]
  have hpt_UR : ∀ x ∈ U_R, M + 1 ≤
      HeisenbergGroupN.koranyiNorm x ^ (4 : ℝ) *
        |multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4 x| := by
    intro x hx
    have hx_norm4_lo : R ^ 4 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 := by
      rw [HeisenbergGroupN.koranyiNorm_pow_four]
      have hτ : R ^ 4 ≤ x.τ ^ 2 := by nlinarith [hx.1, sq_nonneg R]
      linarith [sq_nonneg (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2)]
    have hx_ne : x ≠ 1 := by
      intro h1; subst h1
      simp only [U_R, mem_ofPred_eq, HeisenbergGroupN.one_τ] at hx
      linarith [hx.1, sq_pos_of_pos hR_pos]
    have hint_x := hint_all x
    have hlo_S : (1 / 36 : ℝ) * (sphereMeasureFormula 1 * Real.log R) ≤
        R ^ 4 * multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4 x := by
      have hpt_y : ∀ y ∈ S_R, (1 / 36 : ℝ) * HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) ≤
          R ^ 4 * (soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) := by
        intro y hy
        have hne : ¬(x = 1 ∧ ∀ i : Fin 1, y i = 1) := fun h ↦ hx_ne h.1
        have hy_gt1 : 1 < HeisenbergGroupN.koranyiNorm (y 0) := hy.1
        have hx_norm4_hi : HeisenbergGroupN.koranyiNorm x ^ 4 ≤ 5 * R ^ 4 := by
          rw [HeisenbergGroupN.koranyiNorm_pow_four]
          have h1 : ‖x.x‖ ^ 2 ≤ (R / 2) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg x.x, hx.2.2.1]) hx.2.2.1.le
          have h2 : ‖x.y‖ ^ 2 ≤ (R / 2) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg x.y, hx.2.2.2]) hx.2.2.2.le
          have hτ : x.τ ^ 2 ≤ 4 * R ^ 4 := by nlinarith [hx.1, hx.2.1, sq_nonneg R]
          nlinarith
        have hy4 : HeisenbergGroupN.koranyiNorm (y 0) ^ 4 ≤ R ^ 4 :=
          pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg _) hy.2.le 4
        have hS_pos : 0 < HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 := by
          rw [Fin.sum_univ_one]; linarith [pow_pos (zero_lt_one.trans hy_gt1) 4]
        have hS_le : HeisenbergGroupN.koranyiNorm x ^ 4 +
            ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 ≤ 6 * R ^ 4 := by
          rw [Fin.sum_univ_one]; linarith
        have he1 : -((1 : ℕ) : ℝ) * homDim 1 / 4 - 1 = (-2 : ℝ) := by rw [homDim_def]; norm_num
        rw [Fin.prod_univ_one]
        dsimp only [f4, f4_0]
        rw [soInvariantVerticalKernel_of_ne 1 hne,
          ite_eq_left_iff.mpr (fun h ↦ absurd hy_gt1 h),
          he1, Real.rpow_neg hS_pos.le, Real.rpow_two]
        have h1 : R ^ 4 ≤ x.τ ^ 2 := by nlinarith [hx.1, sq_nonneg R]
        have h2 : (1 / (36 * R ^ 8) : ℝ) ≤
            ((HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹ := by
          rw [one_div, inv_le_inv₀ (by positivity) (sq_pos_of_pos hS_pos)]
          calc (HeisenbergGroupN.koranyiNorm x ^ 4 +
                ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2
              ≤ (6 * R ^ 4) ^ 2 := pow_le_pow_left₀ hS_pos.le hS_le 2
            _ = 36 * R ^ 8 := by ring
        have hK_lo : (1 / 36 : ℝ) ≤ R ^ 4 * (x.τ ^ 2 *
            ((HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹) := by
          calc (1 / 36 : ℝ) = R ^ 4 * (R ^ 4 * (1 / (36 * R ^ 8) : ℝ)) := by
                field_simp [hR_pos.ne']
            _ ≤ R ^ 4 * (x.τ ^ 2 * ((HeisenbergGroupN.koranyiNorm x ^ 4 +
                  ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹) := by gcongr
        calc (1 / 36 : ℝ) * HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)
            ≤ (R ^ 4 * (x.τ ^ 2 * ((HeisenbergGroupN.koranyiNorm x ^ 4 +
                  ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹)) *
                HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ) :=
              mul_le_mul_of_nonneg_right hK_lo
                (Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)
          _ = R ^ 4 * (x.τ ^ 2 * ((HeisenbergGroupN.koranyiNorm x ^ 4 +
                  ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹ *
                HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) := by ring
      have hint_L : IntegrableOn (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          (1 / 36 : ℝ) * HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) S_R volume := by
        refine Integrable.const_mul ?_ (1 / 36 : ℝ)
        have h0 : Continuous fun y : Fin 1 → HeisenbergGroupN 1 ↦
            HeisenbergGroupN.koranyiNorm (y 0) :=
          continuous_koranyiNorm_cex.comp (continuous_apply 0)
        have hI_meas : AEStronglyMeasurable (fun y : Fin 1 → HeisenbergGroupN 1 ↦
            HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) (volume.restrict S_R) :=
          (h0.measurable.pow_const (-4)).aestronglyMeasurable
        refine ⟨hI_meas, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun y ↦
          Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _)]
        have hle_const : ∀ᵐ y : Fin 1 → HeisenbergGroupN 1 ∂(volume.restrict S_R),
            ENNReal.ofReal (HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)) ≤ 1 := by
          filter_upwards [ae_restrict_mem hS_meas] with y hy
          have hy1 : 1 < HeisenbergGroupN.koranyiNorm (y 0) := hy.1
          rw [Real.rpow_neg (zero_le_one.trans hy1.le)]
          exact (ENNReal.ofReal_le_ofReal
            (inv_le_one_of_one_le₀ (Real.one_le_rpow hy1.le (by norm_num)))).trans_eq
            ENNReal.ofReal_one
        exact (lintegral_mono_ae hle_const).trans_lt (by simpa using hS_fin)
      have hnn_y : ∀ y : Fin 1 → HeisenbergGroupN 1,
          0 ≤ R ^ 4 * (soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) := fun y ↦ by
        refine mul_nonneg (pow_nonneg hR_pos.le 4)
          (mul_nonneg (soInvariantVerticalKernel_nonneg 1 x y) ?_)
        rw [Fin.prod_univ_one]; dsimp only [f4, f4_0]; split_ifs
        · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
        · exact le_rfl
      rw [← hSR_int, multilinearIntegralOp_apply, ← integral_const_mul, ← integral_const_mul]
      calc ∫ y in S_R, (1 / 36 : ℝ) * HeisenbergGroupN.koranyiNorm (y 0) ^ (-4 : ℝ)
          ≤ ∫ y in S_R, R ^ 4 * (soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) :=
            setIntegral_mono_on hint_L ((hint_x.const_mul (R ^ 4)).integrableOn) hS_meas hpt_y
        _ ≤ ∫ y : Fin 1 → HeisenbergGroupN 1,
              R ^ 4 * (soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f4 i (y i)) :=
            setIntegral_le_integral (hint_x.const_mul (R ^ 4)) (Eventually.of_forall hnn_y)
    have hop_nn : 0 ≤ multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4 x := by
      rw [multilinearIntegralOp_apply]
      refine integral_nonneg fun y ↦ mul_nonneg (soInvariantVerticalKernel_nonneg 1 x y) ?_
      rw [Fin.prod_univ_one]; dsimp only [f4, f4_0]; split_ifs
      · exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
      · exact le_rfl
    have hx_rpow : HeisenbergGroupN.koranyiNorm x ^ (4 : ℝ) =
        HeisenbergGroupN.koranyiNorm x ^ 4 := Real.rpow_natCast _ 4
    rw [hx_rpow, abs_of_nonneg hop_nn]
    calc M + 1 ≤ (1 / 36 : ℝ) * sphereMeasureFormula 1 * Real.log R := hM_lt_log
      _ = (1 / 36 : ℝ) * (sphereMeasureFormula 1 * Real.log R) := by ring
      _ ≤ R ^ 4 * multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4 x := hlo_S
      _ ≤ HeisenbergGroupN.koranyiNorm x ^ 4 *
            multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f4 x :=
          mul_le_mul_of_nonneg_right hx_norm4_lo hop_nn
  have hcontra := le_heisenbergWeightedNorm_of_forall_mem_open hmem4 hUR_open hUR_ne hpt_UR
  linarith

/-- Explicit counterexample showing that diagonal `SO(n)` invariance + continuity away from the
origin + Carnot `-m Q` homogeneity (yielding `H_m = 0 < ∞`) do NOT imply `HasDilationReduction`,
`‖T_m‖ = H_m`, or boundedness of `T_m` (`main.tex:160`):
- `soInvariantVerticalKernel 1` is nonnegative, continuous away from `(1, fun _ ↦ 1)`, Carnot
  `-Q`-homogeneous, and invariant under `O(n) × O(n)` (hence diagonal `SO(n)`), with `H_1 = 0`.
- At `α = fun _ ↦ 1`, `T_1` is bounded on `H^\infty_1`, yet fails `HasDilationReduction` and
  satisfies `‖T_1‖ ≠ H_1`.
- At `α = fun _ ↦ 4` (`0 < α`), `H_1 = 0 < ∞`, yet `T_1` maps a truncated power function in
  `H^\infty_4` (with integrable kernel product everywhere) outside `H^\infty_4`. -/
theorem soInvariantVerticalKernel_counterexample :
    (∀ x y, 0 ≤ soInvariantVerticalKernel (n := 1) 1 x y) ∧
      ContinuousOn
        (fun p : HeisenbergGroupN 1 × (Fin 1 → HeisenbergGroupN 1) ↦
          soInvariantVerticalKernel 1 p.1 p.2)
        {p | ¬(p.1 = 1 ∧ ∀ i : Fin 1, p.2 i = 1)} ∧
      (∀ {r : ℝ}, 0 < r → ∀ x y,
        soInvariantVerticalKernel (n := 1) 1 (HeisenbergGroupN.dilation r x)
            (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
          r ^ (-(1 : ℝ) * homDim 1) * soInvariantVerticalKernel 1 x y) ∧
      (∀ (R : Matrix.specialOrthogonalGroup (Fin 1) ℝ) x y,
        soInvariantVerticalKernel (n := 1) 1
            (horizIsomMap (soEquiv R) (soEquiv R) x)
            (fun i ↦ horizIsomMap (soEquiv R) (soEquiv R) (y i)) =
          soInvariantVerticalKernel 1 x y) ∧
      multilinearSharpConst (n := 1) 1 (soInvariantVerticalKernel 1)
          (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) = 0 ∧
      ¬ HasDilationReduction (n := 1) 1 (soInvariantVerticalKernel 1)
          (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ extremalPowerFun 1 1) ∧
      (∀ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
        (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (1 : ℝ) (f i)) →
          MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (1 : ℝ))
            (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) ∧
          heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
              (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) ≤
            multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1)
              (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) *
              ∏ i : Fin 1, heisenbergWeightedNorm 1 (1 : ℝ) (f i)) ∧
      sSup { r : ℝ | ∃ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
        (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (1 : ℝ) (f i) ∧
          heisenbergWeightedNorm 1 (1 : ℝ) (f i) = 1) ∧
        r = heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
          (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f) } ≠
        multilinearSharpConst (n := 1) 1 (soInvariantVerticalKernel 1)
          (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) ∧
      (∃ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
        (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (4 : ℝ) (f i)) ∧
        (∀ x : HeisenbergGroupN 1, Integrable
          (fun y : Fin 1 → HeisenbergGroupN 1 ↦
            soInvariantVerticalKernel 1 x y * ∏ i : Fin 1, f i (y i)) volume) ∧
        multilinearSharpConst (n := 1) 1 (soInvariantVerticalKernel 1)
          (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 4) = 0 ∧
        ¬ MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (4 : ℝ))
          (multilinearIntegralOp 1 (soInvariantVerticalKernel 1) f)) := by
  classical
  let K := soInvariantVerticalKernel (n := 1) 1
  let e₁ := koranyiUnitE1 (le_rfl : 1 ≤ 1)
  let f_ext : Fin 1 → HeisenbergGroupN 1 → ℝ := fun _ ↦ extremalPowerFun 1 1
  have hH_zero : multilinearSharpConst 1 K e₁ (fun _ ↦ 1) = 0 := by
    rw [multilinearSharpConst_def]
    have hzero : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        K e₁ y * ∏ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ (-(1 : ℝ))) = fun _ ↦ 0 := by
      ext y; simp [K, e₁]
    rw [hzero, integral_zero]
  have hnorm_pos : 0 < heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
      (multilinearIntegralOp 1 K f_ext) := by
    let U_x : Set (HeisenbergGroupN 1) :=
      {x | (1 / 2 : ℝ) < x.τ ∧ x.τ < 1 ∧ ‖x.x‖ < 1 / 2 ∧ ‖x.y‖ < 1 / 2}
    have hUx_open : IsOpen U_x :=
      (isOpen_lt continuous_const continuous_τ_cex).inter
        ((isOpen_lt continuous_τ_cex continuous_const).inter
          ((isOpen_lt continuous_x_norm_cex continuous_const).inter
            (isOpen_lt continuous_y_norm_cex continuous_const)))
    have hUx_ne : U_x.Nonempty := ⟨⟨0, 0, 3 / 4⟩, by simp [U_x]; norm_num⟩
    let S_y : Set (Fin 1 → HeisenbergGroupN 1) :=
      {y | 1 < HeisenbergGroupN.koranyiNorm (y 0) ∧ HeisenbergGroupN.koranyiNorm (y 0) < 2}
    let e := MeasurableEquiv.funUnique (Fin 1) (HeisenbergGroupN 1)
    have he : MeasurePreserving e volume volume :=
      volume_preserving_funUnique (Fin 1) (HeisenbergGroupN 1)
    let U_y : Set (HeisenbergGroupN 1) :=
      {η | 1 < HeisenbergGroupN.koranyiNorm η ∧ HeisenbergGroupN.koranyiNorm η < 2}
    have hUy_open : IsOpen U_y :=
      (isOpen_lt continuous_const continuous_koranyiNorm_cex).inter
        (isOpen_lt continuous_koranyiNorm_cex continuous_const)
    have hUy_ne : U_y.Nonempty := ⟨HeisenbergGroupN.dilation (3 / 2) e₁, by
      simp [U_y, e₁, HeisenbergGroupN.koranyiNorm_dilation]; norm_num⟩
    have hS_meas : MeasurableSet S_y := by
      have heq : S_y = e ⁻¹' U_y := rfl
      rw [heq]; exact e.measurable hUy_open.measurableSet
    have hS_pos : 0 < volume S_y := by
      have heq : S_y = e ⁻¹' U_y := rfl
      rw [heq, he.measure_preimage hUy_open.measurableSet.nullMeasurableSet]
      exact volume_open_pos_heisenberg hUy_open hUy_ne
    have hS_fin : volume S_y < ⊤ := by
      let Box : Set (HeisenbergGroupN 1) := Metric.closedBall 1 2
      have hUy_sub : U_y ⊆ Box := fun η hη ↦ by
        simp only [Box, Metric.mem_closedBall, HeisenbergGroupN.dist_one_right]; exact hη.2.le
      have hUy_fin : volume U_y < ⊤ := (measure_mono hUy_sub).trans_lt (by
        rw [HeisenbergGroupN.volume_closedBall_eq 1 zero_le_two]
        exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top 1)
          ENNReal.ofReal_lt_top)
      have heq : S_y = e ⁻¹' U_y := rfl
      rwa [heq, he.measure_preimage hUy_open.measurableSet.nullMeasurableSet]
    have hS_real : 0 < volume.real S_y := ENNReal.toReal_pos hS_pos.ne' hS_fin.ne
    let c₀ : ℝ :=
      (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) * volume.real S_y)
    have hc₀_pos : 0 < c₀ := by positivity
    have hpt_Ux : ∀ x ∈ U_x, c₀ ≤
        HeisenbergGroupN.koranyiNorm x ^ (∑ _i : Fin 1, (1 : ℝ)) *
          |multilinearIntegralOp 1 K f_ext x| := by
      intro x hx
      have hx_ne : x ≠ 1 := by
        intro h1; subst h1
        simp only [U_x, mem_ofPred_eq, HeisenbergGroupN.one_τ] at hx
        linarith [hx.1]
      have hx_norm4_lo : 1 / 4 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 := by
        rw [HeisenbergGroupN.koranyiNorm_pow_four]
        have hτ : (1 / 4 : ℝ) ≤ x.τ ^ 2 := by nlinarith [hx.1]
        linarith [sq_nonneg (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2)]
      have hx_norm_lo : (1 / 2 : ℝ) ≤ HeisenbergGroupN.koranyiNorm x := by
        have hnn := HeisenbergGroupN.koranyiNorm_nonneg x
        have h4 : (1 / 2 : ℝ) ^ 4 ≤ HeisenbergGroupN.koranyiNorm x ^ 4 := by linarith
        by_contra hlt; push Not at hlt
        have hlt4 : HeisenbergGroupN.koranyiNorm x ^ 4 < (1 / 2 : ℝ) ^ 4 := by gcongr
        linarith
      have hint_x := integrable_soInvariantVertical_ext hx_ne
      have hint_S : (1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) * volume.real S_y ≤
          multilinearIntegralOp 1 K f_ext x := by
        have hlo_y : ∀ y ∈ S_y, (1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) ≤
            K x y * f_ext 0 (y 0) := by
          intro y hy
          have hx_norm4_hi : HeisenbergGroupN.koranyiNorm x ^ 4 ≤ 2 := by
            rw [HeisenbergGroupN.koranyiNorm_pow_four]
            have h1 : ‖x.x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg x.x, hx.2.2.1]) hx.2.2.1.le
            have h2 : ‖x.y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg x.y, hx.2.2.2]) hx.2.2.2.le
            have hτ : x.τ ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
            nlinarith
          have hne : ¬(x = 1 ∧ ∀ i : Fin 1, y i = 1) := fun h ↦ hx_ne h.1
          have hy_ne : y 0 ≠ 1 := by
            intro h1
            have hy1 : 1 < HeisenbergGroupN.koranyiNorm (y 0) := hy.1
            rw [h1, HeisenbergGroupN.koranyiNorm_one] at hy1
            linarith
          have hy4 : HeisenbergGroupN.koranyiNorm (y 0) ^ 4 ≤ 16 := by
            have := pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg (y 0)) hy.2.le 4
            linarith
          have hS_le : HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 ≤ 32 := by
            rw [Fin.sum_univ_one]; linarith
          have hS_pos2 : 0 < HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4 := by
            rw [Fin.sum_univ_one]; linarith [pow_pos (zero_lt_one.trans hy.1) 4]
          have he1 : -((1 : ℕ) : ℝ) * homDim 1 / 4 - 1 = (-2 : ℝ) := by rw [homDim_def]; norm_num
          dsimp only [K, f_ext]
          rw [soInvariantVerticalKernel_of_ne 1 hne, extremalPowerFun_of_ne_one hy_ne,
            he1, Real.rpow_neg hS_pos2.le, Real.rpow_two, Real.rpow_neg_one]
          have h1 : (1 / 4 : ℝ) ≤ x.τ ^ 2 := by nlinarith [hx.1]
          have h2 : (1 / 1024 : ℝ) ≤ ((HeisenbergGroupN.koranyiNorm x ^ 4 +
              ∑ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ 4) ^ 2)⁻¹ := by
            rw [one_div, inv_le_inv₀ (by norm_num) (sq_pos_of_pos hS_pos2)]
            nlinarith
          have h3 : (1 / 2 : ℝ) ≤ (HeisenbergGroupN.koranyiNorm (y 0))⁻¹ := by
            rw [one_div, inv_le_inv₀ (by norm_num) (zero_lt_one.trans hy.1)]; exact hy.2.le
          exact mul_le_mul (mul_le_mul h1 h2 (by norm_num) (by positivity)) h3
            (by norm_num) (by positivity)
        have hnn_y : ∀ y : Fin 1 → HeisenbergGroupN 1,
            0 ≤ K x y * ∏ i : Fin 1, f_ext i (y i) := fun y ↦ by
          rw [Fin.prod_univ_one]
          refine mul_nonneg (soInvariantVerticalKernel_nonneg 1 x y) ?_
          dsimp only [f_ext]
          by_cases hy0 : y 0 = 1
          · rw [hy0, extremalPowerFun_one]
          · rw [extremalPowerFun_of_ne_one hy0]
            exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
        rw [multilinearIntegralOp_apply]
        calc (1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) * volume.real S_y
            = ∫ _ in S_y, (1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) := by
              simp [Measure.real, smul_eq_mul, mul_comm]
          _ ≤ ∫ y in S_y, K x y * ∏ i : Fin 1, f_ext i (y i) := by
              refine setIntegral_mono_on (integrableOn_const hS_fin.ne)
                (by simpa only [Fin.prod_univ_one] using hint_x.integrableOn)
                hS_meas fun y hy ↦ ?_
              simpa only [Fin.prod_univ_one] using hlo_y y hy
          _ ≤ ∫ y : Fin 1 → HeisenbergGroupN 1, K x y * ∏ i : Fin 1, f_ext i (y i) := by
              refine setIntegral_le_integral ?_ (Eventually.of_forall hnn_y)
              simpa only [Fin.prod_univ_one] using hint_x
      have hop_nn : 0 ≤ multilinearIntegralOp 1 K f_ext x :=
        (by positivity :
          (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 1024 : ℝ) * (1 / 2 : ℝ) * volume.real S_y).trans hint_S
      simp only [Fin.sum_univ_one, Real.rpow_one, abs_of_nonneg hop_nn]
      exact mul_le_mul hx_norm_lo hint_S (by positivity) (HeisenbergGroupN.koranyiNorm_nonneg _)
    have hf_mem : MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (1 : ℝ))
        (multilinearIntegralOp 1 K f_ext) :=
      (soInvariantVerticalKernel_bounded_one f_ext fun _ ↦
        memHeisenbergWeightedInfty_extremalPowerFun 1 1).1
    exact hc₀_pos.trans_le (le_heisenbergWeightedNorm_of_forall_mem_open hf_mem hUx_open hUx_ne
      hpt_Ux)
  refine ⟨soInvariantVerticalKernel_nonneg 1, soInvariantVerticalKernel_continuousOn,
    fun hr x y ↦ by simpa only [Nat.cast_one] using
      soInvariantVerticalKernel_homog_dilation 1 hr x y,
    fun R x y ↦ soInvariantVerticalKernel_so 1 R x y, hH_zero, ?_,
    soInvariantVerticalKernel_bounded_one, ?_, soInvariantVerticalKernel_unbounded_four⟩
  · intro hred
    have heq := (multilinearIntegralOp_extremal_norm
      (fun y ↦ soInvariantVerticalKernel_nonneg 1 e₁ y) hred).2
    rw [hH_zero] at heq; linarith
  · let S : Set ℝ := { r : ℝ | ∃ f : Fin 1 → HeisenbergGroupN 1 → ℝ,
      (∀ i : Fin 1, MemHeisenbergWeightedInfty 1 (1 : ℝ) (f i) ∧
        heisenbergWeightedNorm 1 (1 : ℝ) (f i) = 1) ∧
      r = heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ)) (multilinearIntegralOp 1 K f) }
    have hmem : heisenbergWeightedNorm 1 (∑ _i : Fin 1, (1 : ℝ))
        (multilinearIntegralOp 1 K f_ext) ∈ S :=
      ⟨f_ext, fun _ ↦ ⟨memHeisenbergWeightedInfty_extremalPowerFun 1 1,
        heisenbergWeightedNorm_extremalPowerFun 1 1⟩, rfl⟩
    have hbdd : BddAbove S := by
      refine ⟨multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1) e₁ (fun _ ↦ 1), ?_⟩
      rintro r ⟨f, hf, rfl⟩
      have hbd := (soInvariantVerticalKernel_bounded_one f fun i ↦ (hf i).1).2
      have hprod : (∏ i : Fin 1, heisenbergWeightedNorm 1 (1 : ℝ) (f i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ (hf i).2
      rwa [hprod, mul_one] at hbd
    have hle_sup := le_csSup hbdd hmem
    rw [hH_zero]; linarith

/-- Explicit counterexample at `n = 1, m = 1, α = fun _ ↦ 1` (`0 < 1 < Q`):
`soInvariantUnboundedKernel 1` is nonnegative, Carnot `-Q`-homogeneous, and `O(n) × O(n)`
(hence diagonal `SO(n)`) invariant with `H_1 = 0 < ∞`, and `K x y * extremalPowerFun 1 1 (y 0)`
is integrable for every `x`, yet `multilinearIntegralOp 1 (soInvariantUnboundedKernel 1)` maps
`extremalPowerFun 1 1 ∈ H^\infty_1` outside `H^\infty_1`. -/
theorem soInvariantUnboundedKernel_counterexample :
    (∀ x y, 0 ≤ soInvariantUnboundedKernel (n := 1) 1 x y) ∧
      (∀ {r : ℝ}, 0 < r → ∀ x y,
        soInvariantUnboundedKernel (n := 1) 1 (HeisenbergGroupN.dilation r x)
            (fun i ↦ HeisenbergGroupN.dilation r (y i)) =
          r ^ (-(1 : ℝ) * homDim 1) * soInvariantUnboundedKernel 1 x y) ∧
      (∀ (R : Matrix.specialOrthogonalGroup (Fin 1) ℝ) x y,
        soInvariantUnboundedKernel (n := 1) 1
            (horizIsomMap (soEquiv R) (soEquiv R) x)
            (fun i ↦ horizIsomMap (soEquiv R) (soEquiv R) (y i)) =
          soInvariantUnboundedKernel 1 x y) ∧
      multilinearSharpConst (n := 1) 1 (soInvariantUnboundedKernel 1)
          (koranyiUnitE1 (le_rfl : 1 ≤ 1)) (fun _ ↦ 1) = 0 ∧
      (∀ x : HeisenbergGroupN 1, Integrable
        (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          soInvariantUnboundedKernel 1 x y * extremalPowerFun 1 1 (y 0)) volume) ∧
      ¬ MemHeisenbergWeightedInfty 1 (∑ _i : Fin 1, (1 : ℝ))
        (multilinearIntegralOp 1 (soInvariantUnboundedKernel 1)
          (fun _ ↦ extremalPowerFun 1 1)) := by
  classical
  let K := soInvariantUnboundedKernel (n := 1) 1
  let e₁ := koranyiUnitE1 (le_rfl : 1 ≤ 1)
  let f_ext : Fin 1 → HeisenbergGroupN 1 → ℝ := fun _ ↦ extremalPowerFun 1 1
  have hH_zero : multilinearSharpConst 1 K e₁ (fun _ ↦ 1) = 0 := by
    rw [multilinearSharpConst_def]
    have hzero : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        K e₁ y * ∏ i : Fin 1, HeisenbergGroupN.koranyiNorm (y i) ^ (-(1 : ℝ))) = fun _ ↦ 0 := by
      ext y; simp [K, e₁]
    rw [hzero, integral_zero]
  have hint_all : ∀ x : HeisenbergGroupN 1, Integrable
      (fun y : Fin 1 → HeisenbergGroupN 1 ↦
        K x y * extremalPowerFun 1 1 (y 0)) volume := by
    intro x
    by_cases hx0 : ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 = 0
    · have hzero : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          K x y * extremalPowerFun 1 1 (y 0)) = 0 := by
        ext y; dsimp only [K]; rw [soInvariantUnboundedKernel_def]; simp [hx0]
      rw [hzero]; exact integrable_zero _ _ _
    · have hrx : 0 < HeisenbergGroupN.koranyiNorm x := by
        rw [HeisenbergGroupN.koranyiNorm_def]
        have hsq : 0 < ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hx0)
        positivity
      have heq_mul : (fun y : Fin 1 → HeisenbergGroupN 1 ↦
          K x y * extremalPowerFun 1 1 (y 0)) = fun y ↦
          (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
            Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) *
            (koranyiRadialKernel 1 x y * extremalPowerFun 1 1 (y 0)) := by
        ext y; dsimp only [K]; rw [soInvariantUnboundedKernel_of_ne 1 hx0]; ring
      rw [heq_mul]
      exact (integrable_koranyiRadial_pi_ext hrx rfl).const_mul _
  refine ⟨soInvariantUnboundedKernel_nonneg 1,
    fun hr x y ↦ by simpa only [Nat.cast_one] using
      soInvariantUnboundedKernel_homog_dilation 1 hr x y,
    fun R x y ↦ soInvariantUnboundedKernel_so 1 R x y, hH_zero, hint_all, ?_⟩
  intro hmem
  have hmem1 : MemHeisenbergWeightedInfty 1 1 (multilinearIntegralOp 1 K f_ext) := by
    simpa using hmem
  let M : ℝ := heisenbergWeightedNorm 1 1 (multilinearIntegralOp 1 K f_ext)
  let H_rad := multilinearSharpConst (n := 1) 1 (koranyiRadialKernel 1) e₁ (fun _ ↦ 1)
  have hH_pos : 0 < H_rad := koranyiRadial_sharpConst_pos
  have hM_nn : 0 ≤ M := heisenbergWeightedNorm_nonneg 1 1 _
  let δ : ℝ := min (1 / 2) (H_rad / (4 * 8 * Real.sqrt 2 * (M + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_bound : H_rad / (4 * 8 * Real.sqrt 2 * (M + 1)) ≥ δ := min_le_right _ _
  let V : Set (HeisenbergGroupN 1) :=
    {x | (1 / 2 : ℝ) < x.τ ∧ x.τ < 1 ∧ 0 < ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 ∧
      ‖x.x‖ < δ ∧ ‖x.y‖ < δ}
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const continuous_τ_cex).inter
      ((isOpen_lt continuous_τ_cex continuous_const).inter
        ((isOpen_lt continuous_const
          ((continuous_x_norm_cex.pow 2).add (continuous_y_norm_cex.pow 2))).inter
          ((isOpen_lt continuous_x_norm_cex continuous_const).inter
            (isOpen_lt continuous_y_norm_cex continuous_const))))
  let v₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (δ / 2)
  have hv₀_norm : ‖v₀‖ = δ / 2 := by simp [v₀, abs_of_pos hδ_pos]
  have hV_ne : V.Nonempty := ⟨⟨v₀, 0, 3 / 4⟩, by
    simp only [V, mem_ofPred_eq, hv₀_norm, norm_zero]
    refine ⟨by norm_num, by norm_num, by positivity, by linarith, hδ_pos⟩⟩
  have hpt_V : ∀ x ∈ V, M + 1 ≤
      HeisenbergGroupN.koranyiNorm x ^ (1 : ℝ) * |multilinearIntegralOp 1 K f_ext x| := by
    intro x hx
    have hx_ne : x ≠ 1 := by
      intro h1; subst h1
      simp only [V, mem_ofPred_eq, HeisenbergGroupN.one_τ] at hx
      linarith [hx.1]
    have hx_norm4_le : HeisenbergGroupN.koranyiNorm x ^ 4 ≤ 2 := by
      rw [HeisenbergGroupN.koranyiNorm_pow_four]
      have h1 : ‖x.x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x.x, hx.2.2.2.1]) (hx.2.2.2.1.le.trans hδ_le_half)
      have h2 : ‖x.y‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg x.y, hx.2.2.2.2]) (hx.2.2.2.2.le.trans hδ_le_half)
      have hτ : x.τ ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2.1]
      nlinarith
    have hx_norm_le : HeisenbergGroupN.koranyiNorm x ≤ 2 := by
      by_contra hlt; push Not at hlt
      have h16 : (2 : ℝ) ^ 4 < HeisenbergGroupN.koranyiNorm x ^ 4 := by gcongr
      linarith
    have hx_norm3_le : HeisenbergGroupN.koranyiNorm x ^ 3 ≤ 8 := by
      have : HeisenbergGroupN.koranyiNorm x ^ 3 ≤ 2 ^ 3 :=
        pow_le_pow_left₀ (HeisenbergGroupN.koranyiNorm_nonneg _) hx_norm_le 3
      linarith
    have hxy_pos : 0 < ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 := hx.2.2.1
    have hxy_lt : ‖x.x‖ ^ 2 + ‖x.y‖ ^ 2 < 2 * δ ^ 2 := by
      have h1 : ‖x.x‖ ^ 2 < δ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg x.x, hx.2.2.2.1]) hx.2.2.2.1
      have h2 : ‖x.y‖ ^ 2 < δ ^ 2 :=
        sq_lt_sq' (by linarith [norm_nonneg x.y, hx.2.2.2.2]) hx.2.2.2.2
      linarith
    have hsqrt_le : Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) ≤ Real.sqrt 2 * δ := by
      calc Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) ≤ Real.sqrt (2 * δ ^ 2) :=
            Real.sqrt_le_sqrt hxy_lt.le
        _ = Real.sqrt 2 * δ := by rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hδ_pos.le]
    have hcoeff_ge : M + 1 ≤
        (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * H_rad := by
      have hden_pos : 0 < HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) :=
        mul_pos (pow_pos (lt_of_le_of_ne (HeisenbergGroupN.koranyiNorm_nonneg x)
          (Ne.symm (mt HeisenbergGroupN.koranyiNorm_eq_zero_iff.mp hx_ne))) 3)
          (Real.sqrt_pos.mpr hxy_pos)
      have hden_le : HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2) ≤ 8 * (Real.sqrt 2 * δ) :=
        mul_le_mul hx_norm3_le hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      have hτ_ge : (1 / 4 : ℝ) ≤ x.τ ^ 2 := by nlinarith [hx.1]
      have hinv : (1 / (8 * (Real.sqrt 2 * δ)) : ℝ) ≤
          (HeisenbergGroupN.koranyiNorm x ^ 3 * Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))⁻¹ := by
        rw [one_div, inv_le_inv₀ (by positivity) hden_pos]; exact hden_le
      have h1 : (M + 1) * (4 * 8 * Real.sqrt 2 * δ) ≤ H_rad := by
        have hM1 : (0 : ℝ) < M + 1 := by linarith
        calc (M + 1) * (4 * 8 * Real.sqrt 2 * δ)
            ≤ (M + 1) * (4 * 8 * Real.sqrt 2 * (H_rad / (4 * 8 * Real.sqrt 2 * (M + 1)))) := by
              gcongr
          _ = H_rad := by
              have hrt2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
              field_simp [hM1.ne', hrt2]
      have hnum : (1 / 4 : ℝ) * (1 / (8 * (Real.sqrt 2 * δ))) * H_rad =
          H_rad / (4 * 8 * Real.sqrt 2 * δ) := by ring
      calc M + 1 ≤ H_rad / (4 * 8 * Real.sqrt 2 * δ) := by
            rw [le_div_iff₀ (by positivity)]; exact h1
        _ = (1 / 4 : ℝ) * (1 / (8 * (Real.sqrt 2 * δ))) * H_rad := hnum.symm
        _ ≤ (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
              Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * H_rad := by
            rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hτ_ge hinv (by positivity) (by positivity)) hH_pos.le
    have hop_eq : multilinearIntegralOp 1 K f_ext x =
        (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
          Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) *
          multilinearIntegralOp 1 (koranyiRadialKernel 1) f_ext x := by
      have heq_int : (fun y : Fin 1 → HeisenbergGroupN 1 ↦ K x y * ∏ i : Fin 1, f_ext i (y i)) =
          fun y ↦ (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
            Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) *
            (koranyiRadialKernel 1 x y * ∏ i : Fin 1, f_ext i (y i)) := by
        ext y; dsimp only [K]; rw [soInvariantUnboundedKernel_of_ne 1 hxy_pos.ne']; ring
      rw [multilinearIntegralOp_apply, heq_int, integral_const_mul, ← multilinearIntegralOp_apply]
    have hrad_pt := multilinearIntegralOp_extremal_pointwise (n := 1) (m := 1) (α := fun _ ↦ 1)
      (fun y ↦ (isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y)
      ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).hasDilationReduction f_ext) hx_ne
    have hrad_nn : 0 ≤ multilinearIntegralOp 1 (koranyiRadialKernel 1) f_ext x := by
      rw [multilinearIntegralOp_apply]
      refine integral_nonneg fun y ↦ mul_nonneg
        ((isHomogeneousSphericalKernel_koranyiRadialKernel le_rfl 1).nonneg _ y) ?_
      rw [Fin.prod_univ_one]; dsimp only [f_ext]
      by_cases hy0 : y 0 = 1
      · rw [hy0, extremalPowerFun_one]
      · rw [extremalPowerFun_of_ne_one hy0]
        exact Real.rpow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) _
    simp only [Fin.sum_univ_one, Real.rpow_one] at hrad_pt
    rw [abs_of_nonneg hrad_nn] at hrad_pt
    have hop_nn : 0 ≤ multilinearIntegralOp 1 K f_ext x := by
      rw [hop_eq]
      exact mul_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg (pow_nonneg (HeisenbergGroupN.koranyiNorm_nonneg _) 3)
          (Real.sqrt_nonneg _))) hrad_nn
    rw [Real.rpow_one, abs_of_nonneg hop_nn, hop_eq]
    calc M + 1 ≤ (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
            Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) * H_rad := hcoeff_ge
      _ = (x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
            Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) *
            (HeisenbergGroupN.koranyiNorm x *
              multilinearIntegralOp 1 (koranyiRadialKernel 1) f_ext x) := by rw [hrad_pt]
      _ = HeisenbergGroupN.koranyiNorm x *
            ((x.τ ^ 2 / (HeisenbergGroupN.koranyiNorm x ^ 3 *
              Real.sqrt (‖x.x‖ ^ 2 + ‖x.y‖ ^ 2))) *
              multilinearIntegralOp 1 (koranyiRadialKernel 1) f_ext x) := by ring
  have hcontra := le_heisenbergWeightedNorm_of_forall_mem_open hmem1 hV_open hV_ne hpt_V
  linarith

end

end Papers.arxiv_2304_08755
