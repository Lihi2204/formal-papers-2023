module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.CharacteristicIntegral
public import Papers.arxiv_2308_08439.CharacteristicKernel
public import Papers.arxiv_2308_08439.Defs
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Characteristic Integral Representations, Entirety, and Growth Order

This module formalizes the characteristic integral representations, entirety (`Differentiable
ℂ`), exponential-type bounds, and growth
order at most $1$ (`TauCeti.OrderLE · 1`) for the characteristic functions $\Delta_j^m(\lambda)$ of
two-delay Dirac operators from Section 2 of `arXiv:2308.08439v1` (under standard Lean axioms),
re-exporting the ODE-Volterra equivalence, fundamental solution theory, and $L^2([0, \pi])$ kernel
regularity from `CharacteristicIntegral` and `CharacteristicKernel`.

## Main declarations

* **Characteristic integral representations**:
  `charFun_zero_eq_charIntegral1`, `charFun_one_eq_charIntegral2`, `charFun_eq_charIntegral`.
* **Entirety of characteristic integrals and characteristic functions**:
  `differentiable_charIntegral1`, `differentiable_charIntegral2`,
  `differentiable_charIntegral`, `differentiable_charFun`.
* **Exponential-type bounds and order-at-most-one growth**:
  `norm_charIntegral1_sub_sin_le`, `norm_charIntegral2_add_cos_le`,
  `orderLE_charIntegral1_one`, `orderLE_charIntegral2_one`, `orderLE_charFun_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-! ### 1. Characteristic Integral Representations -/

private lemma charFun_zero_and_one_eq_charIntegral
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    charFun P Q a₁ a₂ m 0 lam =
      charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) lam ∧
    charFun P Q a₁ a₂ m 1 lam =
      charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) lam := by
  classical
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₁pi : a₁ ≤ Real.pi := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hfin : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
    ⟨isCompact_Icc.measure_lt_top⟩
  let Y₀ : ℝ → Fin 2 → ℂ := fun t ↦ diracFreeSol t lam
  let V₁ : ℝ → Fin 2 → ℂ := volterraDelayOp P a₁ lam Y₀
  let V₂ : ℝ → Fin 2 → ℂ := volterraDelayOp Q a₂ lam Y₀
  have hV₁_cont : ContinuousOn V₁ (Set.Icc 0 Real.pi) := by
    have h2 : twoDelayOp P 0 a₁ 0 0 lam Y₀ = V₁ := by ext t i; simp [V₁, twoDelayOp_apply]
    rw [← h2]
    exact twoDelayOp_continuousOn ha₁0 ha₁pi le_rfl Real.pi_nonneg hP (IsDiracPotential.zero 0)
      0 lam (continuousOn_diracFreeSol lam)
  have hV₂_cont : ContinuousOn V₂ (Set.Icc 0 Real.pi) := by
    have h2 : twoDelayOp Q 0 a₂ 0 0 lam Y₀ = V₂ := by ext t i; simp [V₂, twoDelayOp_apply]
    rw [← h2]
    exact twoDelayOp_continuousOn ha₂0 ha₂pi.le le_rfl Real.pi_nonneg hQ (IsDiracPotential.zero 0)
      0 lam (continuousOn_diracFreeSol lam)
  have hT2 : twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀) Real.pi =
      volterraDelayOp P a₁ lam V₁ Real.pi + volterraDelayOp Q a₂ lam V₂ Real.pi +
        paritySign m • volterraDelayOp P a₁ lam V₂ Real.pi +
        paritySign m • volterraDelayOp Q a₂ lam V₁ Real.pi := by
    have hT1_eq : twoDelayOp P Q a₁ a₂ m lam Y₀ = fun t ↦ paritySign m • V₁ t + V₂ t := by
      ext t i; simp [V₁, V₂, twoDelayOp_apply]
    rw [twoDelayOp_apply, hT1_eq,
      volterraDelayOp_add_smul_right ha₁0 ha₁pi hP (paritySign m) lam hV₁_cont hV₂_cont,
      volterraDelayOp_add_smul_right ha₂0 ha₂pi.le hQ (paritySign m) lam hV₁_cont hV₂_cont,
      smul_add, smul_smul, paritySign_sq]
    module
  have hK1_int : MeasureTheory.IntegrableOn (kernelK1 P a₁ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelK1 ha₁0 hP m).integrable one_le_two
  have hG1_int : MeasureTheory.IntegrableOn (kernelG1 P a₁ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelG1 ha₁0 hP m).integrable one_le_two
  have hK2_int : MeasureTheory.IntegrableOn (kernelK2 Q a₂) (Set.Icc 0 Real.pi) :=
    (memLp_kernelK2 ha₂0 hQ).integrable one_le_two
  have hG2_int : MeasureTheory.IntegrableOn (kernelG2 Q a₂) (Set.Icc 0 Real.pi) :=
    (memLp_kernelG2 ha₂0 hQ).integrable one_le_two
  have hK12_int : MeasureTheory.IntegrableOn (kernelK12 P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelK12 ha₁0 ha₂0 hP hQ m).integrable one_le_two
  have hG12_int : MeasureTheory.IntegrableOn (kernelG12 P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelG12 ha₁0 ha₂0 hP hQ m).integrable one_le_two
  have hK21_int : MeasureTheory.IntegrableOn (kernelK21 P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelK21 ha₁0 ha₂0 hP hQ m).integrable one_le_two
  have hG21_int : MeasureTheory.IntegrableOn (kernelG21 P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
    (memLp_kernelG21 ha₁0 ha₂0 hP hQ m).integrable one_le_two
  have hcos_cont : Continuous (fun x : ℝ ↦ Complex.cos (lam * (Real.pi - 2 * x))) := by fun_prop
  have hsin_cont : Continuous (fun x : ℝ ↦ Complex.sin (lam * (Real.pi - 2 * x))) := by fun_prop
  have hmul_int (f : ℝ → ℂ) (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi))
      (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      MeasureTheory.IntegrableOn (fun x ↦ f x * Φ x) (Set.Icc 0 Real.pi) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (s := Set.Icc 0 Real.pi) hΦ.norm)
    refine (hf.norm.mul_const (max M 0)).mono'
      (hf.aestronglyMeasurable.mul hΦ.aestronglyMeasurable) ?_
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    rw [norm_mul]
    gcongr
    have hle := hM x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
    exact hle.trans (le_max_left _ _)
  have hmul_ii (f : ℝ → ℂ) (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi))
      (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      IntervalIntegrable (fun x ↦ f x * Φ x) MeasureTheory.volume (a₁ / 2) (Real.pi - a₁ / 2) :=
    ((hmul_int f hf Φ hΦ).mono_set (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩)).intervalIntegrable
  have hV1 := volterraDelayOp_diracFreeSol_pi ha₁0 ha₁pi hP lam
  have hV2 := volterraDelayOp_diracFreeSol_pi ha₂0 ha₂pi.le hQ lam
  have hV11 := volterraDelayOp_twice_diracFreeSol_pi ha₁0 ha₁pi ha₁0 ha₁pi hP hP lam
  have hV22 := volterraDelayOp_twice_diracFreeSol_pi ha₂0 ha₂pi.le ha₂0 ha₂pi.le hQ hQ lam
  have hV12 := volterraDelayOp_twice_diracFreeSol_pi ha₁0 ha₁pi ha₂0 ha₂pi.le hP hQ lam
  have hV21 := volterraDelayOp_twice_diracFreeSol_pi ha₂0 ha₂pi.le ha₁0 ha₁pi hQ hP lam
  have hK_split (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK P Q a₁ a₂ m x * Φ x) =
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK1 P a₁ m x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK2 Q a₂ x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK12 P Q a₁ a₂ m x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK21 P Q a₁ a₂ m x * Φ x) := by
    have heq : (fun x ↦ kernelK P Q a₁ a₂ m x * Φ x) =
        fun x ↦ ((kernelK1 P a₁ m x * Φ x + kernelK2 Q a₂ x * Φ x) +
          kernelK12 P Q a₁ a₂ m x * Φ x) + kernelK21 P Q a₁ a₂ m x * Φ x := by
      ext x; simp [kernelK_def, add_mul]
    rw [heq,
      intervalIntegral.integral_add
        (((hmul_ii _ hK1_int Φ hΦ).add (hmul_ii _ hK2_int Φ hΦ)).add (hmul_ii _ hK12_int Φ hΦ))
        (hmul_ii _ hK21_int Φ hΦ),
      intervalIntegral.integral_add
        ((hmul_ii _ hK1_int Φ hΦ).add (hmul_ii _ hK2_int Φ hΦ)) (hmul_ii _ hK12_int Φ hΦ),
      intervalIntegral.integral_add (hmul_ii _ hK1_int Φ hΦ) (hmul_ii _ hK2_int Φ hΦ)]
  have hG_split (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelG P Q a₁ a₂ m x * Φ x) =
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelG1 P a₁ m x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelG2 Q a₂ x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelG12 P Q a₁ a₂ m x * Φ x) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelG21 P Q a₁ a₂ m x * Φ x) := by
    have heq : (fun x ↦ kernelG P Q a₁ a₂ m x * Φ x) =
        fun x ↦ ((kernelG1 P a₁ m x * Φ x + kernelG2 Q a₂ x * Φ x) +
          kernelG12 P Q a₁ a₂ m x * Φ x) + kernelG21 P Q a₁ a₂ m x * Φ x := by
      ext x; simp [kernelG_def, add_mul]
    rw [heq,
      intervalIntegral.integral_add
        (((hmul_ii _ hG1_int Φ hΦ).add (hmul_ii _ hG2_int Φ hΦ)).add (hmul_ii _ hG12_int Φ hΦ))
        (hmul_ii _ hG21_int Φ hΦ),
      intervalIntegral.integral_add
        ((hmul_ii _ hG1_int Φ hΦ).add (hmul_ii _ hG2_int Φ hΦ)) (hmul_ii _ hG12_int Φ hΦ),
      intervalIntegral.integral_add (hmul_ii _ hG1_int Φ hΦ) (hmul_ii _ hG2_int Φ hΦ)]
  have hextend {c : ℝ} (hc : a₁ / 2 ≤ c) {f : ℝ → ℂ}
      (hf_ind : f = (Set.Ioo c (Real.pi - c)).indicator f)
      (Φ : ℝ → ℂ) :
      (∫ x in c..(Real.pi - c), f x * Φ x) =
        ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), f x * Φ x := by
    have h1 : (fun x ↦ f x * Φ x) =
        (Set.Ioo c (Real.pi - c)).indicator (fun y ↦ f y * Φ y) := by
      ext x
      conv_lhs => rw [hf_ind]
      by_cases hx : x ∈ Set.Ioo c (Real.pi - c)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    rw [h1]
    exact integral_Icc_sub_eq_integral_Icc hc _
  have hpiece1 :
      (paritySign m * V₁ Real.pi 0 + volterraDelayOp P a₁ lam V₁ Real.pi 0 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK1 P a₁ m x * Complex.cos (lam * (Real.pi - 2 * x))) -
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG1 P a₁ m x * Complex.sin (lam * (Real.pi - 2 * x)))) ∧
      (paritySign m * V₁ Real.pi 1 + volterraDelayOp P a₁ lam V₁ Real.pi 1 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK1 P a₁ m x * Complex.sin (lam * (Real.pi - 2 * x))) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG1 P a₁ m x * Complex.cos (lam * (Real.pi - 2 * x)))) := by
    have ha1_half : (a₁ + a₁) / 2 = a₁ := by ring
    have ha12_1_mem := (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry2 hP.memLp_potEntry1).sub
      (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry1 hP.memLp_potEntry2)
    have ha12_2_mem := (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry1 hP.memLp_potEntry1).neg.sub
      (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry2 hP.memLp_potEntry2)
    have ha12_1_eq :
        ((Set.Ioo ((a₁ + a₁) / 2) (Real.pi - (a₁ + a₁) / 2)).indicator
          (fun y ↦ alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y)) =
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦ alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y)) := by
      ext x; simp [ha1_half]
    have ha12_2_eq :
        ((Set.Ioo ((a₁ + a₁) / 2) (Real.pi - (a₁ + a₁) / 2)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y)) =
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y)) := by
      ext x; simp [ha1_half]
    have ha12_1_int : MeasureTheory.IntegrableOn
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦ alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y)) (Set.Icc 0 Real.pi) := by
      rw [← ha12_1_eq]
      exact MeasureTheory.IntegrableOn.congr_fun (ha12_1_mem.integrable one_le_two)
        (fun x _ ↦ by simp [Set.indicator_sub]) measurableSet_Icc
    have ha12_2_int : MeasureTheory.IntegrableOn
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
            alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y)) (Set.Icc 0 Real.pi) := by
      rw [← ha12_2_eq]
      exact MeasureTheory.IntegrableOn.congr_fun (ha12_2_mem.integrable one_le_two)
        (fun x _ ↦ by simp [Set.indicator_sub, Set.indicator_neg]) measurableSet_Icc
    have hne1 : ({Real.pi - a₁ / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact MeasureTheory.measure_singleton _)
    have hV1_0_ii : IntervalIntegrable
        (fun x ↦ potEntry1 P (x + a₁ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) -
          potEntry2 P (x + a₁ / 2) * Complex.sin (lam * (Real.pi - 2 * x)))
        MeasureTheory.volume (a₁ / 2) (Real.pi - a₁ / 2) := by
      have h1 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry1).integrable one_le_two
      have h2 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry2).integrable one_le_two
      refine ((hmul_ii _ h1 _ hcos_cont).sub (hmul_ii _ h2 _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne1] with x hx2 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_open : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
        ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩
      simp [Set.indicator_of_mem hx_open]
    have hV1_1_ii : IntervalIntegrable
        (fun x ↦ potEntry2 P (x + a₁ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) +
          potEntry1 P (x + a₁ / 2) * Complex.sin (lam * (Real.pi - 2 * x)))
        MeasureTheory.volume (a₁ / 2) (Real.pi - a₁ / 2) := by
      have h1 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry2).integrable one_le_two
      have h2 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry1).integrable one_le_two
      refine ((hmul_ii _ h1 _ hcos_cont).add (hmul_ii _ h2 _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne1] with x hx2 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_open : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
        ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩
      simp [Set.indicator_of_mem hx_open]
    have hV11_0_ii : IntervalIntegrable
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
              alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
              Complex.cos (lam * (Real.pi - 2 * y)) -
            (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
              alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
              Complex.sin (lam * (Real.pi - 2 * y))))
        MeasureTheory.volume (a₁ / 2) (Real.pi - a₁ / 2) := by
      refine ((hmul_ii _ ha12_1_int _ hcos_cont).sub (hmul_ii _ ha12_2_int _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hV11_1_ii : IntervalIntegrable
        ((Set.Ioo a₁ (Real.pi - a₁)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
              alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
              Complex.sin (lam * (Real.pi - 2 * y)) +
            (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
              alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
              Complex.cos (lam * (Real.pi - 2 * y))))
        MeasureTheory.volume (a₁ / 2) (Real.pi - a₁ / 2) := by
      refine ((hmul_ii _ ha12_1_int _ hsin_cont).add (hmul_ii _ ha12_2_int _ hcos_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hshift0 :
        (∫ x in a₁..(Real.pi - a₁),
          (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
                Complex.cos (lam * (Real.pi - 2 * y)) -
              (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
                Complex.sin (lam * (Real.pi - 2 * y))) x) =
        ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
                Complex.cos (lam * (Real.pi - 2 * y)) -
              (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
                Complex.sin (lam * (Real.pi - 2 * y))) x :=
      integral_Icc_sub_eq_integral_Icc (by linarith) _
    have hshift1 :
        (∫ x in a₁..(Real.pi - a₁),
          (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
                Complex.sin (lam * (Real.pi - 2 * y)) +
              (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
                Complex.cos (lam * (Real.pi - 2 * y))) x) =
        ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          (Set.Ioo a₁ (Real.pi - a₁)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry1 P) (potEntry2 P) a₁ a₁ y) *
                Complex.sin (lam * (Real.pi - 2 * y)) +
              (-alpha12PQ (potEntry1 P) (potEntry1 P) a₁ a₁ y -
                alpha12PQ (potEntry2 P) (potEntry2 P) a₁ a₁ y) *
                Complex.cos (lam * (Real.pi - 2 * y))) x :=
      integral_Icc_sub_eq_integral_Icc (by linarith) _
    have hnull_x : ({a₁ / 2, Real.pi - a₁ / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    refine ⟨?_, ?_⟩
    · have hV1_0 : paritySign m * V₁ Real.pi 0 =
          paritySign m * (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            potEntry1 P (x + a₁ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) -
              potEntry2 P (x + a₁ / 2) * Complex.sin (lam * (Real.pi - 2 * x))) := by
        dsimp only [V₁]; rw [hV1.1]
      rw [hV1_0, hV11.1, ha1_half, hshift0, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hV1_0_ii.const_mul _) hV11_0_ii,
        ← intervalIntegral.integral_sub (hmul_ii _ hK1_int _ hcos_cont)
          (hmul_ii _ hG1_int _ hsin_cont)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull_x] with x hx hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hx_open : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
      simp only [kernelK1_def, kernelG1_def, Set.indicator_of_mem hx_open]
      by_cases hx2 : x ∈ Set.Ioo a₁ (Real.pi - a₁)
      · simp only [Set.indicator_of_mem hx2, alpha1_def, alpha12PQ_def, ha1_half,
          sub_self, zero_div, sub_zero]
        ring
      · simp only [Set.indicator_of_notMem hx2]
        ring
    · have hV1_1 : paritySign m * V₁ Real.pi 1 =
          paritySign m * (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            potEntry2 P (x + a₁ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) +
              potEntry1 P (x + a₁ / 2) * Complex.sin (lam * (Real.pi - 2 * x))) := by
        dsimp only [V₁]; rw [hV1.2]
      rw [hV1_1, hV11.2, ha1_half, hshift1, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hV1_1_ii.const_mul _) hV11_1_ii,
        ← intervalIntegral.integral_add (hmul_ii _ hK1_int _ hsin_cont)
          (hmul_ii _ hG1_int _ hcos_cont)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull_x] with x hx hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hx_open : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
      simp only [kernelK1_def, kernelG1_def, Set.indicator_of_mem hx_open]
      by_cases hx2 : x ∈ Set.Ioo a₁ (Real.pi - a₁)
      · simp only [Set.indicator_of_mem hx2, alpha1_def, alpha12PQ_def, ha1_half,
          sub_self, zero_div, sub_zero]
        ring
      · simp only [Set.indicator_of_notMem hx2]
        ring
  have hpiece2 :
      (V₂ Real.pi 0 + volterraDelayOp Q a₂ lam V₂ Real.pi 0 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK2 Q a₂ x * Complex.cos (lam * (Real.pi - 2 * x))) -
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG2 Q a₂ x * Complex.sin (lam * (Real.pi - 2 * x)))) ∧
      (V₂ Real.pi 1 + volterraDelayOp Q a₂ lam V₂ Real.pi 1 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK2 Q a₂ x * Complex.sin (lam * (Real.pi - 2 * x))) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG2 Q a₂ x * Complex.cos (lam * (Real.pi - 2 * x)))) := by
    have ha2_half : (a₂ + a₂) / 2 = a₂ := by ring
    have ha12_1_mem := (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry2 hQ.memLp_potEntry1).sub
      (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry1 hQ.memLp_potEntry2)
    have ha12_2_mem := (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry1 hQ.memLp_potEntry1).neg.sub
      (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry2 hQ.memLp_potEntry2)
    have ha12_1_eq :
        ((Set.Ioo ((a₂ + a₂) / 2) (Real.pi - (a₂ + a₂) / 2)).indicator
          (fun y ↦ alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y)) =
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦ alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y)) := by
      ext x; simp [ha2_half]
    have ha12_2_eq :
        ((Set.Ioo ((a₂ + a₂) / 2) (Real.pi - (a₂ + a₂) / 2)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y)) =
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y)) := by
      ext x; simp [ha2_half]
    have ha12_1_int : MeasureTheory.IntegrableOn
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦ alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y)) (Set.Icc 0 Real.pi) := by
      rw [← ha12_1_eq]
      exact MeasureTheory.IntegrableOn.congr_fun (ha12_1_mem.integrable one_le_two)
        (fun x _ ↦ by simp [Set.indicator_sub]) measurableSet_Icc
    have ha12_2_int : MeasureTheory.IntegrableOn
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦ -alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
            alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y)) (Set.Icc 0 Real.pi) := by
      rw [← ha12_2_eq]
      exact MeasureTheory.IntegrableOn.congr_fun (ha12_2_mem.integrable one_le_two)
        (fun x _ ↦ by simp [Set.indicator_sub, Set.indicator_neg]) measurableSet_Icc
    have hmul_ii2 (f : ℝ → ℂ) (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi))
        (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
        IntervalIntegrable (fun x ↦ f x * Φ x) MeasureTheory.volume (a₂ / 2) (Real.pi - a₂ / 2) :=
      ((hmul_int f hf Φ hΦ).mono_set (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hne2 : ({Real.pi - a₂ / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact MeasureTheory.measure_singleton _)
    have hV2_0_ii : IntervalIntegrable
        (fun x ↦ potEntry1 Q (x + a₂ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) -
          potEntry2 Q (x + a₂ / 2) * Complex.sin (lam * (Real.pi - 2 * x)))
        MeasureTheory.volume (a₂ / 2) (Real.pi - a₂ / 2) := by
      have h1 := (memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry1).integrable one_le_two
      have h2 := (memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry2).integrable one_le_two
      refine ((hmul_ii2 _ h1 _ hcos_cont).sub (hmul_ii2 _ h2 _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne2] with x hx2 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_open : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
        ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩
      simp [Set.indicator_of_mem hx_open]
    have hV2_1_ii : IntervalIntegrable
        (fun x ↦ potEntry2 Q (x + a₂ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) +
          potEntry1 Q (x + a₂ / 2) * Complex.sin (lam * (Real.pi - 2 * x)))
        MeasureTheory.volume (a₂ / 2) (Real.pi - a₂ / 2) := by
      have h1 := (memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry2).integrable one_le_two
      have h2 := (memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry1).integrable one_le_two
      refine ((hmul_ii2 _ h1 _ hcos_cont).add (hmul_ii2 _ h2 _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [hne2] with x hx2 hx
      rw [Set.uIoc_of_le (by linarith)] at hx
      have hx_open : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
        ⟨hx.1, lt_of_le_of_ne hx.2 hx2⟩
      simp [Set.indicator_of_mem hx_open]
    have hV22_0_ii : IntervalIntegrable
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
              alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
              Complex.cos (lam * (Real.pi - 2 * y)) -
            (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
              alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
              Complex.sin (lam * (Real.pi - 2 * y))))
        MeasureTheory.volume (a₂ / 2) (Real.pi - a₂ / 2) := by
      refine
        ((hmul_ii2 _ ha12_1_int _ hcos_cont).sub (hmul_ii2 _ ha12_2_int _ hsin_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      by_cases hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hV22_1_ii : IntervalIntegrable
        ((Set.Ioo a₂ (Real.pi - a₂)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
              alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
              Complex.sin (lam * (Real.pi - 2 * y)) +
            (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
              alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
              Complex.cos (lam * (Real.pi - 2 * y))))
        MeasureTheory.volume (a₂ / 2) (Real.pi - a₂ / 2) := by
      refine
        ((hmul_ii2 _ ha12_1_int _ hsin_cont).add (hmul_ii2 _ ha12_2_int _ hcos_cont)).congr_ae ?_
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      by_cases hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx]
    have hshift0 :
        (∫ x in a₂..(Real.pi - a₂),
          (Set.Ioo a₂ (Real.pi - a₂)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.cos (lam * (Real.pi - 2 * y)) -
              (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.sin (lam * (Real.pi - 2 * y))) x) =
        ∫ x in (a₂ / 2)..(Real.pi - a₂ / 2),
          (Set.Ioo a₂ (Real.pi - a₂)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.cos (lam * (Real.pi - 2 * y)) -
              (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.sin (lam * (Real.pi - 2 * y))) x :=
      integral_Icc_sub_eq_integral_Icc (by linarith) _
    have hshift1 :
        (∫ x in a₂..(Real.pi - a₂),
          (Set.Ioo a₂ (Real.pi - a₂)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.sin (lam * (Real.pi - 2 * y)) +
              (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.cos (lam * (Real.pi - 2 * y))) x) =
        ∫ x in (a₂ / 2)..(Real.pi - a₂ / 2),
          (Set.Ioo a₂ (Real.pi - a₂)).indicator
            (fun y ↦
              (alpha12PQ (potEntry2 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry1 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.sin (lam * (Real.pi - 2 * y)) +
              (-alpha12PQ (potEntry1 Q) (potEntry1 Q) a₂ a₂ y -
                alpha12PQ (potEntry2 Q) (potEntry2 Q) a₂ a₂ y) *
                Complex.cos (lam * (Real.pi - 2 * y))) x :=
      integral_Icc_sub_eq_integral_Icc (by linarith) _
    have hnull_x : ({a₂ / 2, Real.pi - a₂ / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    have hK2_ind : kernelK2 Q a₂ =
        (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator (kernelK2 Q a₂) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelK2_def, Set.indicator_of_notMem hx]
    have hG2_ind : kernelG2 Q a₂ =
        (Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)).indicator (kernelG2 Q a₂) := by
      ext x
      by_cases hx : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelG2_def, Set.indicator_of_notMem hx]
    refine ⟨?_, ?_⟩
    · have hV2_0 : V₂ Real.pi 0 =
          ∫ x in (a₂ / 2)..(Real.pi - a₂ / 2),
            potEntry1 Q (x + a₂ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) -
              potEntry2 Q (x + a₂ / 2) * Complex.sin (lam * (Real.pi - 2 * x)) := by
        dsimp only [V₂]; rw [hV2.1]
      rw [hV2_0, hV22.1, ha2_half, hshift0, ← intervalIntegral.integral_add hV2_0_ii hV22_0_ii,
        ← hextend (by linarith) hK2_ind _,
        ← hextend (by linarith) hG2_ind _,
        ← intervalIntegral.integral_sub (hmul_ii2 _ hK2_int _ hcos_cont)
          (hmul_ii2 _ hG2_int _ hsin_cont)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull_x] with x hx hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hx_open : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
      simp only [kernelK2_def, kernelG2_def, Set.indicator_of_mem hx_open]
      by_cases hx2 : x ∈ Set.Ioo a₂ (Real.pi - a₂)
      · simp only [Set.indicator_of_mem hx2, alpha2_def, alpha12PQ_def, ha2_half,
          sub_self, zero_div, sub_zero]
        ring
      · simp only [Set.indicator_of_notMem hx2]
        ring
    · have hV2_1 : V₂ Real.pi 1 =
          ∫ x in (a₂ / 2)..(Real.pi - a₂ / 2),
            potEntry2 Q (x + a₂ / 2) * Complex.cos (lam * (Real.pi - 2 * x)) +
              potEntry1 Q (x + a₂ / 2) * Complex.sin (lam * (Real.pi - 2 * x)) := by
        dsimp only [V₂]; rw [hV2.2]
      rw [hV2_1, hV22.2, ha2_half, hshift1, ← intervalIntegral.integral_add hV2_1_ii hV22_1_ii,
        ← hextend (by linarith) hK2_ind _,
        ← hextend (by linarith) hG2_ind _,
        ← intervalIntegral.integral_add (hmul_ii2 _ hK2_int _ hsin_cont)
          (hmul_ii2 _ hG2_int _ hcos_cont)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull_x] with x hx hmem
      rw [Set.uIoc_of_le (by linarith)] at hmem
      have hx_open : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
      simp only [kernelK2_def, kernelG2_def, Set.indicator_of_mem hx_open]
      by_cases hx2 : x ∈ Set.Ioo a₂ (Real.pi - a₂)
      · simp only [Set.indicator_of_mem hx2, alpha2_def, alpha12PQ_def, ha2_half,
          sub_self, zero_div, sub_zero]
        ring
      · simp only [Set.indicator_of_notMem hx2]
        ring
  have hpiece12 :
      (paritySign m * volterraDelayOp P a₁ lam V₂ Real.pi 0 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK12 P Q a₁ a₂ m x * Complex.cos (lam * (Real.pi - 2 * x))) -
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG12 P Q a₁ a₂ m x * Complex.sin (lam * (Real.pi - 2 * x)))) ∧
      (paritySign m * volterraDelayOp P a₁ lam V₂ Real.pi 1 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK12 P Q a₁ a₂ m x * Complex.sin (lam * (Real.pi - 2 * x))) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG12 P Q a₁ a₂ m x * Complex.cos (lam * (Real.pi - 2 * x)))) := by
    have hmul_ii12 (f : ℝ → ℂ) (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi))
        (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
        IntervalIntegrable (fun x ↦ f x * Φ x) MeasureTheory.volume
          ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
      ((hmul_int f hf Φ hΦ).mono_set (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hK12_ind : kernelK12 P Q a₁ a₂ m =
        (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
          (kernelK12 P Q a₁ a₂ m) := by
      ext x
      by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelK12_def, Set.indicator_of_notMem hx]
    have hG12_ind : kernelG12 P Q a₁ a₂ m =
        (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
          (kernelG12 P Q a₁ a₂ m) := by
      ext x
      by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelG12_def, Set.indicator_of_notMem hx]
    by_cases hsum : (a₁ + a₂) / 2 ≤ Real.pi - (a₁ + a₂) / 2
    · have hnull_x : ({(a₁ + a₂) / 2, Real.pi - (a₁ + a₂) / 2} : Set ℝ)ᶜ ∈
          MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      refine ⟨?_, ?_⟩
      · dsimp only [V₂]
        rw [hV12.1, ← hextend (by linarith) hK12_ind _,
          ← hextend (by linarith) hG12_ind _,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hmul_ii12 _ hK12_int _ hcos_cont)
            (hmul_ii12 _ hG12_int _ hsin_cont)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull_x] with x hx hmem
        rw [Set.uIoc_of_le hsum] at hmem
        have hx_open : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
        simp only [kernelK12_def, kernelG12_def, Set.indicator_of_mem hx_open]
        ring
      · dsimp only [V₂]
        rw [hV12.2, ← hextend (by linarith) hK12_ind _,
          ← hextend (by linarith) hG12_ind _,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hmul_ii12 _ hK12_int _ hsin_cont)
            (hmul_ii12 _ hG12_int _ hcos_cont)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull_x] with x hx hmem
        rw [Set.uIoc_of_le hsum] at hmem
        have hx_open : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
        simp only [kernelK12_def, kernelG12_def, Set.indicator_of_mem hx_open]
        ring
    · have hempty : Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) = ∅ :=
        Set.Ioo_eq_empty (by linarith)
      have hK0 : kernelK12 P Q a₁ a₂ m = 0 := by rw [hK12_ind, hempty, Set.indicator_empty]; rfl
      have hG0 : kernelG12 P Q a₁ a₂ m = 0 := by rw [hG12_ind, hempty, Set.indicator_empty]; rfl
      dsimp only [V₂]
      rw [hV12.1, hV12.2, hempty, hK0, hG0]
      simp
  have hpiece21 :
      (paritySign m * volterraDelayOp Q a₂ lam V₁ Real.pi 0 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK21 P Q a₁ a₂ m x * Complex.cos (lam * (Real.pi - 2 * x))) -
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG21 P Q a₁ a₂ m x * Complex.sin (lam * (Real.pi - 2 * x)))) ∧
      (paritySign m * volterraDelayOp Q a₂ lam V₁ Real.pi 1 =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK21 P Q a₁ a₂ m x * Complex.sin (lam * (Real.pi - 2 * x))) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG21 P Q a₁ a₂ m x * Complex.cos (lam * (Real.pi - 2 * x)))) := by
    have hcomm_a : (a₂ + a₁) / 2 = (a₁ + a₂) / 2 := by ring
    have hmul_ii21 (f : ℝ → ℂ) (hf : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi))
        (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
        IntervalIntegrable (fun x ↦ f x * Φ x) MeasureTheory.volume
          ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
      ((hmul_int f hf Φ hΦ).mono_set (Set.uIcc_subset_Icc ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩)).intervalIntegrable
    have hK21_ind : kernelK21 P Q a₁ a₂ m =
        (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
          (kernelK21 P Q a₁ a₂ m) := by
      ext x
      by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelK21_def, Set.indicator_of_notMem hx]
    have hG21_ind : kernelG21 P Q a₁ a₂ m =
        (Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)).indicator
          (kernelG21 P Q a₁ a₂ m) := by
      ext x
      by_cases hx : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2)
      · simp [Set.indicator_of_mem hx]
      · simp [kernelG21_def, Set.indicator_of_notMem hx]
    by_cases hsum : (a₁ + a₂) / 2 ≤ Real.pi - (a₁ + a₂) / 2
    · have hnull_x : ({(a₁ + a₂) / 2, Real.pi - (a₁ + a₂) / 2} : Set ℝ)ᶜ ∈
          MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      refine ⟨?_, ?_⟩
      · dsimp only [V₁]
        rw [hV21.1, hcomm_a, ← hextend (by linarith) hK21_ind _,
          ← hextend (by linarith) hG21_ind _,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hmul_ii21 _ hK21_int _ hcos_cont)
            (hmul_ii21 _ hG21_int _ hsin_cont)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull_x] with x hx hmem
        rw [Set.uIoc_of_le hsum] at hmem
        have hx_open : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
        simp only [kernelK21_def, kernelG21_def, alpha12QP_eq_alpha12PQ_swap,
          Set.indicator_of_mem hx_open]
        ring
      · dsimp only [V₁]
        rw [hV21.2, hcomm_a, ← hextend (by linarith) hK21_ind _,
          ← hextend (by linarith) hG21_ind _,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hmul_ii21 _ hK21_int _ hsin_cont)
            (hmul_ii21 _ hG21_int _ hcos_cont)]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull_x] with x hx hmem
        rw [Set.uIoc_of_le hsum] at hmem
        have hx_open : x ∈ Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) :=
          ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
        simp only [kernelK21_def, kernelG21_def, alpha12QP_eq_alpha12PQ_swap,
          Set.indicator_of_mem hx_open]
        ring
    · have hempty : Set.Ioo ((a₁ + a₂) / 2) (Real.pi - (a₁ + a₂) / 2) = ∅ :=
        Set.Ioo_eq_empty (by linarith)
      have hK0 : kernelK21 P Q a₁ a₂ m = 0 := by rw [hK21_ind, hempty, Set.indicator_empty]; rfl
      have hG0 : kernelG21 P Q a₁ a₂ m = 0 := by rw [hG21_ind, hempty, Set.indicator_empty]; rfl
      dsimp only [V₁]
      rw [hV21.1, hV21.2, hcomm_a, hempty, hK0, hG0]
      simp
  refine ⟨?_, ?_⟩
  · rw [charFun_apply, fundamentalSol_apply]
    change (diracFreeSol Real.pi lam + twoDelayOp P Q a₁ a₂ m lam Y₀ Real.pi +
      twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀) Real.pi) 0 = _
    rw [hT2, charIntegral1_def, hK_split _ hcos_cont, hG_split _ hsin_cont]
    simp only [diracFreeSol_def, twoDelayOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero]
    linear_combination hpiece1.1 + hpiece2.1 + hpiece12.1 + hpiece21.1
  · rw [charFun_apply, fundamentalSol_apply]
    change (diracFreeSol Real.pi lam + twoDelayOp P Q a₁ a₂ m lam Y₀ Real.pi +
      twoDelayOp P Q a₁ a₂ m lam (twoDelayOp P Q a₁ a₂ m lam Y₀) Real.pi) 1 = _
    rw [hT2, charIntegral2_def, hK_split _ hsin_cont, hG_split _ hcos_cont]
    simp only [diracFreeSol_def, twoDelayOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    linear_combination hpiece1.2 + hpiece2.2 + hpiece12.2 + hpiece21.2

/-- For $\pi / 3 \le a_1 \le a_2 < \pi$, the first component $\Delta_1^m(\lambda)$ of the
characteristic function admits the integral representation `\label{14}` (`charIntegral1`). -/
theorem charFun_zero_eq_charIntegral1 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    charFun P Q a₁ a₂ m 0 lam =
      charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) lam :=
  (charFun_zero_and_one_eq_charIntegral ha₁ ha₁₂ ha₂pi hP hQ m lam).1

/-- For $\pi / 3 \le a_1 \le a_2 < \pi$, the second component $\Delta_2^m(\lambda)$ of the
characteristic function admits the integral representation `\label{15}` (`charIntegral2`). -/
theorem charFun_one_eq_charIntegral2 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m : Fin 2) (lam : ℂ) :
    charFun P Q a₁ a₂ m 1 lam =
      charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) lam :=
  (charFun_zero_and_one_eq_charIntegral ha₁ ha₁₂ ha₂pi hP hQ m lam).2

/-- Unified characteristic integral representation for $\Delta_j^m(\lambda)$
($j \in \mathrm{Fin}\, 2$) when $\pi / 3 \le a_1 \le a_2 < \pi$. -/
theorem charFun_eq_charIntegral {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) (lam : ℂ) :
    charFun P Q a₁ a₂ m j lam =
      charIntegral (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) j lam := by
  fin_cases j
  · simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
  · simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam

/-! ### 2. Entirety, Exponential-Type Bounds, and Growth Order -/

private lemma continuous_cos_mul_sub (lam : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.cos (lam * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by
  fun_prop

private lemma continuous_sin_mul_sub (lam : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.sin (lam * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by
  fun_prop

private lemma integrableOn_mul_cos_of_integrableOn {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) (lam : ℂ) :
    MeasureTheory.IntegrableOn (fun x ↦ f x * Complex.cos (lam * (Real.pi - 2 * x)))
      (Set.Icc b (Real.pi - b)) := by
  refine (hf.norm.mul_const (Real.exp (‖lam‖ * Real.pi))).mono'
    (hf.aestronglyMeasurable.mul (continuous_cos_mul_sub lam).aestronglyMeasurable) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [norm_mul]
  gcongr
  refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
  have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
    simp [Complex.mul_im, abs_mul]
  rw [him]
  have habs : |Real.pi - 2 * x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  calc |lam.im| * |Real.pi - 2 * x|
      ≤ ‖lam‖ * |Real.pi - 2 * x| := by gcongr; exact Complex.abs_im_le_norm lam
    _ ≤ ‖lam‖ * Real.pi := by gcongr

private lemma integrableOn_mul_sin_of_integrableOn {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) (lam : ℂ) :
    MeasureTheory.IntegrableOn (fun x ↦ f x * Complex.sin (lam * (Real.pi - 2 * x)))
      (Set.Icc b (Real.pi - b)) := by
  refine (hf.norm.mul_const (Real.exp (‖lam‖ * Real.pi))).mono'
    (hf.aestronglyMeasurable.mul (continuous_sin_mul_sub lam).aestronglyMeasurable) ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x hx ↦ ?_
  rw [norm_mul]
  gcongr
  refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
  have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
    simp [Complex.mul_im, abs_mul]
  rw [him]
  have habs : |Real.pi - 2 * x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  calc |lam.im| * |Real.pi - 2 * x|
      ≤ ‖lam‖ * |Real.pi - 2 * x| := by gcongr; exact Complex.abs_im_le_norm lam
    _ ≤ ‖lam‖ * Real.pi := by gcongr

private lemma differentiable_integral_mul_cos {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) :
    Differentiable ℂ
      (fun lam : ℂ ↦ ∫ x in b..(Real.pi - b), f x * Complex.cos (lam * (Real.pi - 2 * x))) := by
  intro lam₀
  have hb_le : b ≤ Real.pi - b := by linarith
  let μ := MeasureTheory.volume.restrict (Set.Ioc b (Real.pi - b))
  let F : ℂ → ℝ → ℂ := fun lam x ↦ f x * Complex.cos (lam * (Real.pi - 2 * x))
  let F' : ℂ → ℝ → ℂ := fun lam x ↦
    f x * (-Complex.sin (lam * (Real.pi - 2 * x)) * (Real.pi - 2 * x))
  let bound : ℝ → ℝ := fun x ↦ ‖f x‖ * (Real.exp ((‖lam₀‖ + 1) * Real.pi) * Real.pi)
  have hF_meas : ∀ᶠ lam in nhds lam₀, MeasureTheory.AEStronglyMeasurable (F lam) μ :=
    Filter.Eventually.of_forall fun lam ↦
      ((hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable).mul
        (continuous_cos_mul_sub lam).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F lam₀) μ :=
    (integrableOn_mul_cos_of_integrableOn hb0 hf lam₀).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' lam₀) μ := by
    have hcont : Continuous (fun x : ℝ ↦
        -Complex.sin (lam₀ * ((Real.pi : ℂ) - 2 * (x : ℂ))) * ((Real.pi : ℂ) - 2 * (x : ℂ))) := by
      fun_prop
    exact ((hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable).mul
      hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ lam ∈ Metric.ball lam₀ 1, ‖F' lam x‖ ≤ bound x := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx lam hlam ↦ ?_
    have hlam_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      have hdist : ‖lam - lam₀‖ < 1 := by simpa [dist_eq_norm] using hlam
      calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
        _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖lam₀‖ := by linarith
        _ = ‖lam₀‖ + 1 := add_comm _ _
    have habs : |Real.pi - 2 * x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hnorm_sub : ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ = |Real.pi - 2 * x| := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hsin_le : ‖Complex.sin (lam * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤
        Real.exp ((‖lam₀‖ + 1) * Real.pi) := by
      refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
        simp [Complex.mul_im, abs_mul]
      rw [him]
      calc |lam.im| * |Real.pi - 2 * x|
          ≤ ‖lam‖ * |Real.pi - 2 * x| := by gcongr; exact Complex.abs_im_le_norm lam
        _ ≤ (‖lam₀‖ + 1) * Real.pi := by gcongr
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, hnorm_sub]
    gcongr
  have hbound_int : MeasureTheory.Integrable bound μ :=
    ((hf.mono_set Set.Ioc_subset_Icc_self).norm).mul_const _
  have h_diff : ∀ᵐ x ∂μ, ∀ lam ∈ Metric.ball lam₀ 1, HasDerivAt (F · x) (F' lam x) lam := by
    refine Filter.Eventually.of_forall fun x lam _ ↦ ?_
    have harg : HasDerivAt (fun z : ℂ ↦ z * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        ((Real.pi : ℂ) - 2 * (x : ℂ)) lam := by
      simpa using (hasDerivAt_id lam).mul_const ((Real.pi : ℂ) - 2 * (x : ℂ))
    exact ((Complex.hasDerivAt_cos _).comp lam harg).const_mul (f x)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq_fn : (fun lam : ℂ ↦ ∫ x in b..(Real.pi - b), F lam x) =
      fun lam : ℂ ↦ ∫ x, F lam x ∂μ := by
    ext lam; exact intervalIntegral.integral_of_le hb_le
  rw [heq_fn]
  exact hd.differentiableAt

private lemma differentiable_integral_mul_sin {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hf : MeasureTheory.IntegrableOn f (Set.Icc b (Real.pi - b))) :
    Differentiable ℂ
      (fun lam : ℂ ↦ ∫ x in b..(Real.pi - b), f x * Complex.sin (lam * (Real.pi - 2 * x))) := by
  intro lam₀
  have hb_le : b ≤ Real.pi - b := by linarith
  let μ := MeasureTheory.volume.restrict (Set.Ioc b (Real.pi - b))
  let F : ℂ → ℝ → ℂ := fun lam x ↦ f x * Complex.sin (lam * (Real.pi - 2 * x))
  let F' : ℂ → ℝ → ℂ := fun lam x ↦
    f x * (Complex.cos (lam * (Real.pi - 2 * x)) * (Real.pi - 2 * x))
  let bound : ℝ → ℝ := fun x ↦ ‖f x‖ * (Real.exp ((‖lam₀‖ + 1) * Real.pi) * Real.pi)
  have hF_meas : ∀ᶠ lam in nhds lam₀, MeasureTheory.AEStronglyMeasurable (F lam) μ :=
    Filter.Eventually.of_forall fun lam ↦
      ((hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable).mul
        (continuous_sin_mul_sub lam).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (F lam₀) μ :=
    (integrableOn_mul_sin_of_integrableOn hb0 hf lam₀).mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (F' lam₀) μ := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.cos (lam₀ * ((Real.pi : ℂ) - 2 * (x : ℂ))) * ((Real.pi : ℂ) - 2 * (x : ℂ))) := by
      fun_prop
    exact ((hf.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable).mul
      hcont.aestronglyMeasurable
  have h_bound : ∀ᵐ x ∂μ, ∀ lam ∈ Metric.ball lam₀ 1, ‖F' lam x‖ ≤ bound x := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun x hx lam hlam ↦ ?_
    have hlam_norm : ‖lam‖ ≤ ‖lam₀‖ + 1 := by
      have hdist : ‖lam - lam₀‖ < 1 := by simpa [dist_eq_norm] using hlam
      calc ‖lam‖ = ‖(lam - lam₀) + lam₀‖ := by ring_nf
        _ ≤ ‖lam - lam₀‖ + ‖lam₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖lam₀‖ := by linarith
        _ = ‖lam₀‖ + 1 := add_comm _ _
    have habs : |Real.pi - 2 * x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hnorm_sub : ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ = |Real.pi - 2 * x| := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hcos_le : ‖Complex.cos (lam * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤
        Real.exp ((‖lam₀‖ + 1) * Real.pi) := by
      refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
      have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
        simp [Complex.mul_im, abs_mul]
      rw [him]
      calc |lam.im| * |Real.pi - 2 * x|
          ≤ ‖lam‖ * |Real.pi - 2 * x| := by gcongr; exact Complex.abs_im_le_norm lam
        _ ≤ (‖lam₀‖ + 1) * Real.pi := by gcongr
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, hnorm_sub]
    gcongr
  have hbound_int : MeasureTheory.Integrable bound μ :=
    ((hf.mono_set Set.Ioc_subset_Icc_self).norm).mul_const _
  have h_diff : ∀ᵐ x ∂μ, ∀ lam ∈ Metric.ball lam₀ 1, HasDerivAt (F · x) (F' lam x) lam := by
    refine Filter.Eventually.of_forall fun x lam _ ↦ ?_
    have harg : HasDerivAt (fun z : ℂ ↦ z * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        ((Real.pi : ℂ) - 2 * (x : ℂ)) lam := by
      simpa using (hasDerivAt_id lam).mul_const ((Real.pi : ℂ) - 2 * (x : ℂ))
    exact ((Complex.hasDerivAt_sin _).comp lam harg).const_mul (f x)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds lam₀ zero_lt_one) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  have heq_fn : (fun lam : ℂ ↦ ∫ x in b..(Real.pi - b), F lam x) =
      fun lam : ℂ ↦ ∫ x, F lam x ∂μ := by
    ext lam; exact intervalIntegral.integral_of_le hb_le
  rw [heq_fn]
  exact hd.differentiableAt

/-- For $0 \le b \le \pi / 2$ and $K, G \in L^1([b, \pi - b])$, the first characteristic integral
`charIntegral1 K G b` is entire (`Differentiable ℂ`). -/
theorem differentiable_charIntegral1 {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Differentiable ℂ (charIntegral1 K G b) := by
  have hsin : Differentiable ℂ (fun lam : ℂ ↦ Complex.sin (lam * Real.pi)) :=
    Complex.differentiable_sin.comp (differentiable_id.mul_const _)
  have hc := differentiable_integral_mul_cos hb0 hbpi hK
  have hs := differentiable_integral_mul_sin hb0 hbpi hG
  have heq : charIntegral1 K G b =
      fun lam ↦ (Complex.sin (lam * Real.pi) +
        ∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x)) := by
    ext lam; exact charIntegral1_def K G b lam
  rw [heq]
  exact (hsin.add hc).sub hs

/-- For $0 \le b \le \pi / 2$ and $K, G \in L^1([b, \pi - b])$, the second characteristic integral
`charIntegral2 K G b` is entire (`Differentiable ℂ`). -/
theorem differentiable_charIntegral2 {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    Differentiable ℂ (charIntegral2 K G b) := by
  have hcos : Differentiable ℂ (fun lam : ℂ ↦ -Complex.cos (lam * Real.pi)) :=
    (Complex.differentiable_cos.comp (differentiable_id.mul_const _)).neg
  have hs := differentiable_integral_mul_sin hb0 hbpi hK
  have hc := differentiable_integral_mul_cos hb0 hbpi hG
  have heq : charIntegral2 K G b =
      fun lam ↦ (-Complex.cos (lam * Real.pi) +
        ∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))) +
        ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x)) := by
    ext lam; exact charIntegral2_def K G b lam
  rw [heq]
  exact (hcos.add hs).add hc

/-- Unified entirety of `charIntegral K G b j` for every $j \in \mathrm{Fin}\, 2$. -/
theorem differentiable_charIntegral {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b)))
    (j : Fin 2) :
    Differentiable ℂ (charIntegral K G b j) := by
  fin_cases j
  · simpa using differentiable_charIntegral1 hb0 hbpi hK hG
  · simpa using differentiable_charIntegral2 hb0 hbpi hK hG

/-- For $\pi / 3 \le a_1 \le a_2 < \pi$, the characteristic function $\Delta_j^m(\lambda)$ is
entire (`Differentiable ℂ`). -/
theorem differentiable_charFun {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) :
    Differentiable ℂ (charFun P Q a₁ a₂ m j) := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hK := (integrableOn_kernelK ha₁0 ha₂0 hP hQ m).mono_set hsub
  have hG := (integrableOn_kernelG ha₁0 ha₂0 hP hQ m).mono_set hsub
  have heq : charFun P Q a₁ a₂ m j =
      charIntegral (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) j := by
    ext lam; exact charFun_eq_charIntegral ha₁ ha₁₂ ha₂pi hP hQ m j lam
  rw [heq]
  exact differentiable_charIntegral (by linarith) (by linarith) hK hG j

/-- Exponential-type bound for the perturbation $\Delta_1(\lambda) - \sin(\lambda \pi)$ of the
first characteristic integral. -/
theorem norm_charIntegral1_sub_sin_le {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ,
      ‖charIntegral1 K G b lam - Complex.sin (lam * Real.pi)‖ ≤
        C * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
  have hb_le : b ≤ Real.pi - b := by linarith
  let C : ℝ := (∫ x in b..(Real.pi - b), ‖K x‖) + ∫ x in b..(Real.pi - b), ‖G x‖
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _)
      (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _)
  refine ⟨C, hC_nonneg, fun lam ↦ ?_⟩
  have hsub_eq : charIntegral1 K G b lam - Complex.sin (lam * Real.pi) =
      (∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x)) := by
    rw [charIntegral1_def]; abel
  have hcos_bd {x : ℝ} (hx : x ∈ Set.Icc b (Real.pi - b)) :
      ‖Complex.cos (lam * (Real.pi - 2 * x))‖ ≤ Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
      simp [Complex.mul_im, abs_mul]
    rw [him]
    have habs : |Real.pi - 2 * x| ≤ Real.pi - 2 * b :=
      abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    gcongr
  have hsin_bd {x : ℝ} (hx : x ∈ Set.Icc b (Real.pi - b)) :
      ‖Complex.sin (lam * (Real.pi - 2 * x))‖ ≤ Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
      simp [Complex.mul_im, abs_mul]
    rw [him]
    have habs : |Real.pi - 2 * x| ≤ Real.pi - 2 * b :=
      abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    gcongr
  have h1 : ‖∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))‖ ≤
      (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    calc ‖∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))‖
        ≤ ∫ x in b..(Real.pi - b), ‖K x * Complex.cos (lam * (Real.pi - 2 * x))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_le
      _ ≤ ∫ x in b..(Real.pi - b), ‖K x‖ * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
          refine intervalIntegral.integral_mono_on hb_le
            (MeasureTheory.IntegrableOn.mono_set
              (integrableOn_mul_cos_of_integrableOn hb0 hK lam).norm
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            (MeasureTheory.IntegrableOn.mono_set (hK.norm.mul_const _)
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            fun x hx ↦ ?_
          rw [norm_mul]
          gcongr
          exact hcos_bd hx
      _ = (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
          intervalIntegral.integral_mul_const _ _
  have h2 : ‖∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x))‖ ≤
      (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    calc ‖∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x))‖
        ≤ ∫ x in b..(Real.pi - b), ‖G x * Complex.sin (lam * (Real.pi - 2 * x))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_le
      _ ≤ ∫ x in b..(Real.pi - b), ‖G x‖ * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
          refine intervalIntegral.integral_mono_on hb_le
            (MeasureTheory.IntegrableOn.mono_set
              (integrableOn_mul_sin_of_integrableOn hb0 hG lam).norm
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            (MeasureTheory.IntegrableOn.mono_set (hG.norm.mul_const _)
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            fun x hx ↦ ?_
          rw [norm_mul]
          gcongr
          exact hsin_bd hx
      _ = (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
          intervalIntegral.integral_mul_const _ _
  rw [hsub_eq]
  calc ‖(∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))) -
          ∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x))‖
      ≤ ‖∫ x in b..(Real.pi - b), K x * Complex.cos (lam * (Real.pi - 2 * x))‖ +
          ‖∫ x in b..(Real.pi - b), G x * Complex.sin (lam * (Real.pi - 2 * x))‖ :=
        norm_sub_le _ _
    _ ≤ (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) +
          (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
        add_le_add h1 h2
    _ = C * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by dsimp only [C]; ring

/-- Exponential-type bound for the perturbation $\Delta_2(\lambda) + \cos(\lambda \pi)$ of the
second characteristic integral. -/
theorem norm_charIntegral2_add_cos_le {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℂ,
      ‖charIntegral2 K G b lam + Complex.cos (lam * Real.pi)‖ ≤
        C * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
  have hb_le : b ≤ Real.pi - b := by linarith
  let C : ℝ := (∫ x in b..(Real.pi - b), ‖K x‖) + ∫ x in b..(Real.pi - b), ‖G x‖
  have hC_nonneg : 0 ≤ C :=
    add_nonneg (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _)
      (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _)
  refine ⟨C, hC_nonneg, fun lam ↦ ?_⟩
  have hadd_eq : charIntegral2 K G b lam + Complex.cos (lam * Real.pi) =
      (∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))) +
        ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x)) := by
    rw [charIntegral2_def]; abel
  have hcos_bd {x : ℝ} (hx : x ∈ Set.Icc b (Real.pi - b)) :
      ‖Complex.cos (lam * (Real.pi - 2 * x))‖ ≤ Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    refine (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
      simp [Complex.mul_im, abs_mul]
    rw [him]
    have habs : |Real.pi - 2 * x| ≤ Real.pi - 2 * b :=
      abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    gcongr
  have hsin_bd {x : ℝ} (hx : x ∈ Set.Icc b (Real.pi - b)) :
      ‖Complex.sin (lam * (Real.pi - 2 * x))‖ ≤ Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    refine (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr ?_)
    have him : |(lam * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |lam.im| * |Real.pi - 2 * x| := by
      simp [Complex.mul_im, abs_mul]
    rw [him]
    have habs : |Real.pi - 2 * x| ≤ Real.pi - 2 * b :=
      abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
    gcongr
  have h1 : ‖∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))‖ ≤
      (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    calc ‖∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))‖
        ≤ ∫ x in b..(Real.pi - b), ‖K x * Complex.sin (lam * (Real.pi - 2 * x))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_le
      _ ≤ ∫ x in b..(Real.pi - b), ‖K x‖ * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
          refine intervalIntegral.integral_mono_on hb_le
            (MeasureTheory.IntegrableOn.mono_set
              (integrableOn_mul_sin_of_integrableOn hb0 hK lam).norm
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            (MeasureTheory.IntegrableOn.mono_set (hK.norm.mul_const _)
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            fun x hx ↦ ?_
          rw [norm_mul]
          gcongr
          exact hsin_bd hx
      _ = (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
          intervalIntegral.integral_mul_const _ _
  have h2 : ‖∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x))‖ ≤
      (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
    calc ‖∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x))‖
        ≤ ∫ x in b..(Real.pi - b), ‖G x * Complex.cos (lam * (Real.pi - 2 * x))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_le
      _ ≤ ∫ x in b..(Real.pi - b), ‖G x‖ * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by
          refine intervalIntegral.integral_mono_on hb_le
            (MeasureTheory.IntegrableOn.mono_set
              (integrableOn_mul_cos_of_integrableOn hb0 hG lam).norm
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            (MeasureTheory.IntegrableOn.mono_set (hG.norm.mul_const _)
              (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            fun x hx ↦ ?_
          rw [norm_mul]
          gcongr
          exact hcos_bd hx
      _ = (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
          intervalIntegral.integral_mul_const _ _
  rw [hadd_eq]
  calc ‖(∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))) +
          ∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x))‖
      ≤ ‖∫ x in b..(Real.pi - b), K x * Complex.sin (lam * (Real.pi - 2 * x))‖ +
          ‖∫ x in b..(Real.pi - b), G x * Complex.cos (lam * (Real.pi - 2 * x))‖ :=
        norm_add_le _ _
    _ ≤ (∫ x in b..(Real.pi - b), ‖K x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) +
          (∫ x in b..(Real.pi - b), ‖G x‖) * Real.exp (|lam.im| * (Real.pi - 2 * b)) :=
        add_le_add h1 h2
    _ = C * Real.exp (|lam.im| * (Real.pi - 2 * b)) := by dsimp only [C]; ring

private lemma orderLE_sin_mul_pi :
    TauCeti.OrderLE (fun lam : ℂ ↦ Complex.sin (lam * Real.pi)) 1 := by
  have heq : (fun lam : ℂ ↦ Complex.sin (lam * Real.pi)) =
      fun lam : ℂ ↦ (Complex.exp ((-Real.pi * Complex.I) * lam) -
        Complex.exp ((Real.pi * Complex.I) * lam)) * (Complex.I / 2) := by
    ext lam
    rw [Complex.sin]
    ring_nf
  rw [heq]
  exact ((TauCeti.orderLE_cexp_mul (-Real.pi * Complex.I)).sub
    (TauCeti.orderLE_cexp_mul (Real.pi * Complex.I))).mul (TauCeti.orderLE_const _ 1)

private lemma orderLE_neg_cos_mul_pi :
    TauCeti.OrderLE (fun lam : ℂ ↦ -Complex.cos (lam * Real.pi)) 1 := by
  have heq : (fun lam : ℂ ↦ -Complex.cos (lam * Real.pi)) =
      fun lam : ℂ ↦ -((Complex.exp ((Real.pi * Complex.I) * lam) +
        Complex.exp ((-Real.pi * Complex.I) * lam)) * (1 / 2 : ℂ)) := by
    ext lam
    rw [Complex.cos]
    ring_nf
  rw [heq]
  exact (((TauCeti.orderLE_cexp_mul (Real.pi * Complex.I)).add
    (TauCeti.orderLE_cexp_mul (-Real.pi * Complex.I))).mul (TauCeti.orderLE_const _ 1)).neg

/-- The first characteristic integral `charIntegral1 K G b` is an entire function of growth
order at most $1$ (`TauCeti.OrderLE · 1`). -/
theorem orderLE_charIntegral1_one {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    TauCeti.OrderLE (charIntegral1 K G b) 1 := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_charIntegral1_sub_sin_le hb0 hbpi hK hG
  have hdiff_ord : TauCeti.OrderLE
      (fun lam : ℂ ↦ charIntegral1 K G b lam - Complex.sin (lam * Real.pi)) 1 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    refine (Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun lam ↦ ?_)).trans
      (TauCeti.isBigO_exp_mul_norm_rpow Real.pi hA')
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    have hexp_le : |lam.im| * (Real.pi - 2 * b) ≤ Real.pi * ‖lam‖ := by
      calc |lam.im| * (Real.pi - 2 * b)
          ≤ ‖lam‖ * Real.pi :=
            mul_le_mul (Complex.abs_im_le_norm lam) (by linarith) (by linarith) (norm_nonneg lam)
        _ = Real.pi * ‖lam‖ := mul_comm _ _
    exact (hC lam).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_nonneg)
  have heq : charIntegral1 K G b =
      fun lam ↦ (charIntegral1 K G b lam - Complex.sin (lam * Real.pi)) +
        Complex.sin (lam * Real.pi) := by
    ext lam; abel
  rw [heq]
  exact hdiff_ord.add orderLE_sin_mul_pi

/-- The second characteristic integral `charIntegral2 K G b` is an entire function of growth
order at most $1$ (`TauCeti.OrderLE · 1`). -/
theorem orderLE_charIntegral2_one {K G : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hK : MeasureTheory.IntegrableOn K (Set.Icc b (Real.pi - b)))
    (hG : MeasureTheory.IntegrableOn G (Set.Icc b (Real.pi - b))) :
    TauCeti.OrderLE (charIntegral2 K G b) 1 := by
  obtain ⟨C, hC_nonneg, hC⟩ := norm_charIntegral2_add_cos_le hb0 hbpi hK hG
  have hdiff_ord : TauCeti.OrderLE
      (fun lam : ℂ ↦ charIntegral2 K G b lam + Complex.cos (lam * Real.pi)) 1 := by
    rw [TauCeti.orderLE_def]
    intro A' hA'
    refine (Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun lam ↦ ?_)).trans
      (TauCeti.isBigO_exp_mul_norm_rpow Real.pi hA')
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_one]
    have hexp_le : |lam.im| * (Real.pi - 2 * b) ≤ Real.pi * ‖lam‖ := by
      calc |lam.im| * (Real.pi - 2 * b)
          ≤ ‖lam‖ * Real.pi :=
            mul_le_mul (Complex.abs_im_le_norm lam) (by linarith) (by linarith) (norm_nonneg lam)
        _ = Real.pi * ‖lam‖ := mul_comm _ _
    exact (hC lam).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hC_nonneg)
  have heq : charIntegral2 K G b =
      fun lam ↦ (charIntegral2 K G b lam + Complex.cos (lam * Real.pi)) +
        (-Complex.cos (lam * Real.pi)) := by
    ext lam; abel
  rw [heq]
  exact hdiff_ord.add orderLE_neg_cos_mul_pi

/-- For $\pi / 3 \le a_1 \le a_2 < \pi$, the characteristic function $\Delta_j^m(\lambda)$ has
growth order at most $1$ (`TauCeti.OrderLE · 1`). -/
theorem orderLE_charFun_one {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) :
    TauCeti.OrderLE (charFun P Q a₁ a₂ m j) 1 := by
  have hpi := Real.pi_pos
  have ha₁0 : 0 ≤ a₁ := by linarith
  have ha₂0 : 0 ≤ a₂ := by linarith
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hK := (integrableOn_kernelK ha₁0 ha₂0 hP hQ m).mono_set hsub
  have hG := (integrableOn_kernelG ha₁0 ha₂0 hP hQ m).mono_set hsub
  fin_cases j
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨0, by decide⟩) =
        charIntegral1 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ m lam
    rw [heq]
    exact orderLE_charIntegral1_one (by linarith) (by linarith) hK hG
  · have heq : charFun P Q a₁ a₂ m ((fun i ↦ i) ⟨1, by decide⟩) =
        charIntegral2 (kernelK P Q a₁ a₂ m) (kernelG P Q a₁ a₂ m) (a₁ / 2) := by
      ext lam; simpa using charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ m lam
    rw [heq]
    exact orderLE_charIntegral2_one (by linarith) (by linarith) hK hG

end Papers.arxiv_2308_08439
