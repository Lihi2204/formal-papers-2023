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
public import Papers.arxiv_2308_08439.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Iterated Volterra Delay Evaluation and $L^2([0, \pi])$ Kernel Regularity

This module establishes the explicit iterated Volterra delay integral identities at $x = \pi$ and
proves $L^2([0, \pi])$ and $L^1([0, \pi])$ regularity for the characteristic kernels $K^m(x)$ and
$G^m(x)$ of two-delay Dirac operators from Section 2 of `arXiv:2308.08439v1` (in Lean with
standard axioms).

## Main declarations

* **Iterated Volterra delay evaluations at $x = \pi$**:
  `volterraDelayOp_add_smul_right`, `volterraDelayOp_diracFreeSol_pi`,
  `volterraDelayOp_twice_diracFreeSol_pi`.
* **Kernel $L^2([0, \pi])$ and $L^1([0, \pi])$ regularity**:
  `memLp_kernelK`, `memLp_kernelG`, `integrableOn_kernelK`, `integrableOn_kernelG`.
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2308_08439

/-! ### 1. Iterated Volterra Delay Integral Identities at $x = \pi$ -/

private lemma vec_fin2_ext' {u v : Fin 2 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma intervalIntegrable_diracPot_mul_invS_mulVec
    {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a x : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hx0 : 0 ≤ x) (hxpi : x ≤ Real.pi)
    (hP : IsDiracPotential a P) (lam : ℂ)
    {Z : ℝ → Fin 2 → ℂ} (hZ : ContinuousOn Z (Set.Icc 0 Real.pi)) :
    IntervalIntegrable (fun t ↦ (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a))
      MeasureTheory.volume a x := by
  let f : ℝ → Fin 2 → ℂ := fun t ↦ (P t * (diracMatrixS (x - t) lam)⁻¹) *ᵥ Z (t - a)
  let P₀ := diracPotentialMatrix (potEntry1 P) (potEntry2 P)
  let R₀ : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ diracMatrixS (x - t) lam * P₀ t
  have hZ_shift : ContinuousOn (fun t ↦ Z (t - a)) (Set.Icc a Real.pi) :=
    hZ.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨MZ, hMZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hZ_shift
  have hS_cont (j k : Fin 2) : Continuous (fun t : ℝ ↦ diracMatrixS (x - t) lam j k) := by
    have harg : Continuous (fun t : ℝ ↦ lam * ((x - t : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
    fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, diracMatrixS_zero_zero,
      diracMatrixS_zero_one, diracMatrixS_one_zero, diracMatrixS_one_one]
    · exact Complex.continuous_sin.comp harg
    · exact Complex.continuous_cos.comp harg
    · exact (Complex.continuous_cos.comp harg).neg
    · exact Complex.continuous_sin.comp harg
  let MR : ℝ := Real.exp (‖lam‖ * (|x| + Real.pi))
  have hae : f =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)]
      (Set.Icc a Real.pi).indicator (fun t ↦ R₀ t *ᵥ Z (t - a)) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    have hnull : ({0, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with t ht hmem
    have ht0 : t ≠ 0 := fun h ↦ ht (by simp [h])
    have htpi : t ≠ Real.pi := fun h ↦ ht (by simp [h])
    have ht_open : t ∈ Set.Ioo 0 Real.pi :=
      ⟨lt_of_le_of_ne hmem.1 ht0.symm, lt_of_le_of_ne hmem.2 htpi⟩
    by_cases hta : t ∈ Set.Icc a Real.pi
    · rw [Set.indicator_of_mem hta]
      dsimp only [f, R₀, P₀]
      rw [hP.eq_diracPotentialMatrix ht_open, diracPotentialMatrix_mul_inv_diracMatrixS]
    · rw [Set.indicator_of_notMem hta]
      have hlt : t < a := by
        by_contra hge
        exact hta ⟨not_lt.mp hge, hmem.2⟩
      simp [f, hP.eq_zero_of_mem_Ioo ⟨ht_open.1, hlt⟩]
  have hmeas : MeasureTheory.AEStronglyMeasurable
      ((Set.Icc a Real.pi).indicator (fun t ↦ R₀ t *ᵥ Z (t - a)))
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
    rw [aestronglyMeasurable_indicator_iff measurableSet_Icc,
      MeasureTheory.Measure.restrict_restrict_of_subset (Set.Icc_subset_Icc_left ha0)]
    have hP_sm (j k : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ P₀ t j k) (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) := by
      refine MeasureTheory.AEStronglyMeasurable.mono_measure ?_
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left ha0) le_rfl)
      fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, P₀,
        diracPotentialMatrix_zero_zero, diracPotentialMatrix_zero_one,
        diracPotentialMatrix_one_zero, diracPotentialMatrix_one_one]
      · exact hP.integrableOn_potEntry1.aestronglyMeasurable
      · exact hP.integrableOn_potEntry2.aestronglyMeasurable
      · exact hP.integrableOn_potEntry2.aestronglyMeasurable
      · exact hP.integrableOn_potEntry1.neg.aestronglyMeasurable
    have hY_sm (k : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ Z (t - a) k) (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) :=
      ((continuous_apply k).comp_continuousOn hZ_shift).aestronglyMeasurable measurableSet_Icc
    have hcomp_sm (i : Fin 2) : MeasureTheory.AEStronglyMeasurable
        (fun t : ℝ ↦ (R₀ t *ᵥ Z (t - a)) i)
        (MeasureTheory.volume.restrict (Set.Icc a Real.pi)) := by
      have hcomp_eq : (fun t : ℝ ↦ (R₀ t *ᵥ Z (t - a)) i) =
          fun t : ℝ ↦
            (diracMatrixS (x - t) lam i 0 * P₀ t 0 0 + diracMatrixS (x - t) lam i 1 * P₀ t 1 0) *
              Z (t - a) 0 +
            (diracMatrixS (x - t) lam i 0 * P₀ t 0 1 + diracMatrixS (x - t) lam i 1 * P₀ t 1 1) *
              Z (t - a) 1 := by
        ext t
        rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
        simp only [Fin.isValue, R₀, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hcomp_eq]
      exact (((hS_cont i 0).aestronglyMeasurable.mul (hP_sm 0 0)).add
        ((hS_cont i 1).aestronglyMeasurable.mul (hP_sm 1 0))).mul (hY_sm 0) |>.add
        ((((hS_cont i 0).aestronglyMeasurable.mul (hP_sm 0 1)).add
        ((hS_cont i 1).aestronglyMeasurable.mul (hP_sm 1 1))).mul (hY_sm 1))
    have hpair : Continuous (fun p : ℂ × ℂ ↦ ![p.1, p.2]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      · exact continuous_fst
      · exact continuous_snd
    have hvec_eq : (fun t : ℝ ↦ R₀ t *ᵥ Z (t - a)) =
        fun t : ℝ ↦ ![(R₀ t *ᵥ Z (t - a)) 0, (R₀ t *ᵥ Z (t - a)) 1] := by
      ext t i; fin_cases i <;> rfl
    rw [hvec_eq]
    exact hpair.comp_aestronglyMeasurable ((hcomp_sm 0).prodMk (hcomp_sm 1))
  have hdom : MeasureTheory.IntegrableOn
      (fun t ↦ (4 * MR * max MZ 0) * (‖potEntry1 P t‖ + ‖potEntry2 P t‖))
      (Set.Icc 0 Real.pi) :=
    (hP.integrableOn_potEntry1.norm.add hP.integrableOn_potEntry2.norm).const_mul _
  have hint_Icc : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi) := by
    refine (hdom.mono' hmeas ?_).congr hae.symm
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    by_cases hta : t ∈ Set.Icc a Real.pi
    · rw [Set.indicator_of_mem hta, pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      have hS_le (j k : Fin 2) : ‖diracMatrixS (x - t) lam j k‖ ≤ MR := by
        have him : |(lam * ((x - t : ℝ) : ℂ)).im| ≤ ‖lam‖ * (|x| + Real.pi) := by
          calc |(lam * ((x - t : ℝ) : ℂ)).im| = |lam.im * (x - t)| := by simp [Complex.mul_im]
            _ = |lam.im| * |x - t| := abs_mul _ _
            _ ≤ ‖lam‖ * (|x| + Real.pi) := by
                gcongr
                · exact Complex.abs_im_le_norm lam
                · calc |x - t| ≤ |x| + |t| := abs_sub _ _
                    _ ≤ |x| + Real.pi := by
                        gcongr
                        exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        dsimp only [MR]
        fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, diracMatrixS_zero_zero,
          diracMatrixS_zero_one, diracMatrixS_one_zero, diracMatrixS_one_one, norm_neg]
        · exact (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
        · exact (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
        · exact (norm_cos_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
        · exact (norm_sin_le_exp_abs_im _).trans (Real.exp_le_exp.mpr him)
      have hP_le (j k : Fin 2) : ‖P₀ t j k‖ ≤ ‖potEntry1 P t‖ + ‖potEntry2 P t‖ := by
        fin_cases j <;> fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, P₀,
          diracPotentialMatrix_zero_zero, diracPotentialMatrix_zero_one,
          diracPotentialMatrix_one_zero, diracPotentialMatrix_one_one, norm_neg]
        · exact le_add_of_nonneg_right (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_left (norm_nonneg _)
        · exact le_add_of_nonneg_right (norm_nonneg _)
      have hZ_le (k : Fin 2) : ‖Z (t - a) k‖ ≤ max MZ 0 :=
        (norm_le_pi_norm _ k).trans ((hMZ t hta).trans (le_max_left _ _))
      rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
      simp only [Fin.isValue, R₀, Matrix.mul_apply, Fin.sum_univ_two]
      calc ‖(diracMatrixS (x - t) lam i 0 * P₀ t 0 0 + diracMatrixS (x - t) lam i 1 * P₀ t 1 0) *
              Z (t - a) 0 +
            (diracMatrixS (x - t) lam i 0 * P₀ t 0 1 + diracMatrixS (x - t) lam i 1 * P₀ t 1 1) *
              Z (t - a) 1‖
          ≤ ‖(diracMatrixS (x - t) lam i 0 * P₀ t 0 0 +
                diracMatrixS (x - t) lam i 1 * P₀ t 1 0) * Z (t - a) 0‖ +
            ‖(diracMatrixS (x - t) lam i 0 * P₀ t 0 1 +
                diracMatrixS (x - t) lam i 1 * P₀ t 1 1) * Z (t - a) 1‖ := norm_add_le _ _
        _ ≤ (‖diracMatrixS (x - t) lam i 0‖ * ‖P₀ t 0 0‖ +
              ‖diracMatrixS (x - t) lam i 1‖ * ‖P₀ t 1 0‖) * ‖Z (t - a) 0‖ +
            (‖diracMatrixS (x - t) lam i 0‖ * ‖P₀ t 0 1‖ +
              ‖diracMatrixS (x - t) lam i 1‖ * ‖P₀ t 1 1‖) * ‖Z (t - a) 1‖ := by
            rw [norm_mul, norm_mul]
            gcongr
            · exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
            · exact (norm_add_le _ _).trans (by simp only [norm_mul]; rfl)
        _ ≤ (MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) +
              MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖)) * max MZ 0 +
            (MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) +
              MR * (‖potEntry1 P t‖ + ‖potEntry2 P t‖)) * max MZ 0 := by
            gcongr <;> first | exact hS_le _ _ | exact hP_le _ _ | exact hZ_le _
        _ = (4 * MR * max MZ 0) * (‖potEntry1 P t‖ + ‖potEntry2 P t‖) := by ring
    · rw [Set.indicator_of_notMem hta, norm_zero]
      positivity
  exact (hint_Icc.mono_set (Set.uIcc_subset_Icc ⟨ha0, hapi⟩ ⟨hx0, hxpi⟩)).intervalIntegrable

/-- Linearity of `volterraDelayOp P a lam · Real.pi` with respect to linear combinations
`fun t ↦ c • Z₁ t + Z₂ t` of continuous curves on `[0, π]`. -/
theorem volterraDelayOp_add_smul_right {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hP : IsDiracPotential a P)
    (c : ℂ) (lam : ℂ) {Z₁ Z₂ : ℝ → Fin 2 → ℂ}
    (hZ₁ : ContinuousOn Z₁ (Set.Icc 0 Real.pi)) (hZ₂ : ContinuousOn Z₂ (Set.Icc 0 Real.pi)) :
    volterraDelayOp P a lam (fun t ↦ c • Z₁ t + Z₂ t) Real.pi =
      c • volterraDelayOp P a lam Z₁ Real.pi + volterraDelayOp P a lam Z₂ Real.pi := by
  have hint1 := intervalIntegrable_diracPot_mul_invS_mulVec
    ha0 hapi Real.pi_nonneg le_rfl hP lam hZ₁
  have hint2 := intervalIntegrable_diracPot_mul_invS_mulVec
    ha0 hapi Real.pi_nonneg le_rfl hP lam hZ₂
  have hint1' : IntervalIntegrable
      (fun t ↦ c • ((P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ Z₁ (t - a)))
      MeasureTheory.volume a Real.pi := hint1.smul c
  rw [volterraDelayOp_apply, volterraDelayOp_apply, volterraDelayOp_apply]
  have hcongr :
      (fun t ↦ (P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ (c • Z₁ (t - a) + Z₂ (t - a))) =
      fun t ↦ c • ((P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ Z₁ (t - a)) +
        (P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ Z₂ (t - a) := by
    ext t; rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [hcongr, intervalIntegral.integral_add hint1' hint2, intervalIntegral.integral_smul]

/-- Single-delay Volterra image of the free solution `diracFreeSol · lam` evaluated at $x = \pi$,
shifted to the symmetric interval $[a/2, \pi - a/2]$. -/
theorem volterraDelayOp_diracFreeSol_pi {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a : ℝ}
    (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hP : IsDiracPotential a P) (lam : ℂ) :
    volterraDelayOp P a lam (fun t ↦ diracFreeSol t lam) Real.pi 0 =
      ∫ x in (a / 2)..(Real.pi - a / 2),
        potEntry1 P (x + a / 2) * Complex.cos (lam * (Real.pi - 2 * x)) -
          potEntry2 P (x + a / 2) * Complex.sin (lam * (Real.pi - 2 * x)) ∧
    volterraDelayOp P a lam (fun t ↦ diracFreeSol t lam) Real.pi 1 =
      ∫ x in (a / 2)..(Real.pi - a / 2),
        potEntry2 P (x + a / 2) * Complex.cos (lam * (Real.pi - 2 * x)) +
          potEntry1 P (x + a / 2) * Complex.sin (lam * (Real.pi - 2 * x)) := by
  let Y₀ : ℝ → Fin 2 → ℂ := fun t ↦ diracFreeSol t lam
  let f : ℝ → Fin 2 → ℂ := fun t ↦ (P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ Y₀ (t - a)
  have hf_int : IntervalIntegrable f MeasureTheory.volume a Real.pi :=
    intervalIntegrable_diracPot_mul_invS_mulVec ha0 hapi Real.pi_nonneg le_rfl hP lam
      (continuousOn_diracFreeSol lam)
  have hcomp (j : Fin 2) :
      volterraDelayOp P a lam Y₀ Real.pi j = ∫ t in a..Real.pi, f t j := by
    let proj : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
    rw [volterraDelayOp_apply]
    exact (proj.intervalIntegral_comp_comm hf_int).symm
  have hshift (g : ℝ → ℂ) :
      (∫ t in a..Real.pi, g t) = ∫ x in (a / 2)..(Real.pi - a / 2), g (x + a / 2) := by
    have h1 := intervalIntegral.integral_comp_add_right g (a / 2)
      (a := a / 2) (b := Real.pi - a / 2)
    have ha_eq : a / 2 + a / 2 = a := by ring
    have hpi_eq : Real.pi - a / 2 + a / 2 = Real.pi := sub_add_cancel _ _
    rw [ha_eq, hpi_eq] at h1
    exact h1.symm
  refine ⟨?_, ?_⟩
  · rw [hcomp 0, hshift]
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ({a / 2, Real.pi - a / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hx2 : x ≠ Real.pi - a / 2 := fun h ↦ hx (by simp [h])
    have ht_open : x + a / 2 ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hx2]⟩
    have harg : ((Real.pi - (x + a / 2) : ℝ) : ℂ) - ((x + a / 2 - a : ℝ) : ℂ) =
        (Real.pi : ℂ) - 2 * (x : ℂ) := by push_cast; ring
    dsimp only [f, Y₀]
    rw [hP.eq_diracPotentialMatrix ht_open, congr_fun (Matrix.mulVec_mulVec _ _ _).symm 0,
      inv_diracMatrixS_mulVec_diracFreeSol, harg, diracPotentialMatrix_def,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  · rw [hcomp 1, hshift]
    refine intervalIntegral.integral_congr_ae ?_
    have hnull : ({a / 2, Real.pi - a / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hx2 : x ≠ Real.pi - a / 2 := fun h ↦ hx (by simp [h])
    have ht_open : x + a / 2 ∈ Set.Ioo 0 Real.pi :=
      ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hx2]⟩
    have harg : ((Real.pi - (x + a / 2) : ℝ) : ℂ) - ((x + a / 2 - a : ℝ) : ℂ) =
        (Real.pi : ℂ) - 2 * (x : ℂ) := by push_cast; ring
    dsimp only [f, Y₀]
    rw [hP.eq_diracPotentialMatrix ht_open, congr_fun (Matrix.mulVec_mulVec _ _ _).symm 1,
      inv_diracMatrixS_mulVec_diracFreeSol, harg, diracPotentialMatrix_def,
      Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    simp [add_comm]

private lemma iterated_corr_integral_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b < Real.pi) {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    {Φ : ℝ → ℂ} (hΦ : Continuous Φ) :
    ∫ t in (a + b)..Real.pi,
      f t * ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b) =
    ∫ x in ((a + b) / 2)..(Real.pi - (a + b) / 2),
      (∫ t in (x + (a + b) / 2)..Real.pi, f t * g (t - x - (a - b) / 2)) *
        Φ (Real.pi - 2 * x) := by
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let f' : ℝ → ℂ := hf.aestronglyMeasurable.mk f
  let g' : ℝ → ℂ := hg.aestronglyMeasurable.mk g
  have hf_ae : f =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)] f' :=
    hf.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)] g' :=
    hg.aestronglyMeasurable.ae_eq_mk
  let f₀ : ℝ → ℂ := (Set.Icc 0 Real.pi).indicator f'
  let g₀ : ℝ → ℂ := (Set.Icc 0 Real.pi).indicator g'
  have hf₀_sm : MeasureTheory.StronglyMeasurable f₀ :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Icc
  have hg₀_sm : MeasureTheory.StronglyMeasurable g₀ :=
    hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Icc
  have hf₀_int : MeasureTheory.Integrable f₀ :=
    MeasureTheory.IntegrableOn.integrable_indicator
      ((hf.integrable one_le_two).congr hf_ae) measurableSet_Icc
  have hg₀_int : MeasureTheory.Integrable g₀ :=
    MeasureTheory.IntegrableOn.integrable_indicator
      ((hg.integrable one_le_two).congr hg_ae) measurableSet_Icc
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Continuous.continuousOn (s := Set.Icc (-2 * Real.pi) (4 * Real.pi)) hΦ.norm)
  let M : ℝ := max M₀ 0
  let T : Set (ℝ × ℝ) := {p | a + b < p.1 ∧ p.1 < Real.pi ∧ b < p.2 ∧ p.2 < p.1 - a}
  have hT_meas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_fst continuous_const).measurableSet.inter
        ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
          (isOpen_lt continuous_snd (continuous_fst.sub continuous_const)).measurableSet))
  let H : ℝ × ℝ → ℂ :=
    T.indicator (fun p ↦ f₀ p.1 * g₀ p.2 * Φ (Real.pi - 2 * p.1 + 2 * p.2 + a - b))
  have hH_sm : MeasureTheory.StronglyMeasurable H := by
    refine MeasureTheory.StronglyMeasurable.indicator ?_ hT_meas
    have h1 : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ ↦ f₀ p.1) :=
      hf₀_sm.comp_measurable measurable_fst
    have h2 : MeasureTheory.StronglyMeasurable (fun p : ℝ × ℝ ↦ g₀ p.2) :=
      hg₀_sm.comp_measurable measurable_snd
    have h3 : Continuous (fun p : ℝ × ℝ ↦ Φ (Real.pi - 2 * p.1 + 2 * p.2 + a - b)) :=
      hΦ.comp ((((continuous_const.sub (continuous_const.mul continuous_fst)).add
        (continuous_const.mul continuous_snd)).add continuous_const).sub continuous_const)
    exact (h1.mul h2).mul h3.stronglyMeasurable
  have hH_int : MeasureTheory.Integrable H (MeasureTheory.volume.prod MeasureTheory.volume) := by
    refine ((hf₀_int.mul_prod hg₀_int).norm.const_mul M).mono' hH_sm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only [H]
    by_cases hp : p ∈ T
    · rw [Set.indicator_of_mem hp]
      have harg_mem : Real.pi - 2 * p.1 + 2 * p.2 + a - b ∈
          Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
        ⟨by linarith [hp.1, hp.2.1, hp.2.2.1], by linarith [hp.1, hp.2.1, hp.2.2.2]⟩
      have hle := hM₀ _ harg_mem
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      calc ‖f₀ p.1 * g₀ p.2 * Φ (Real.pi - 2 * p.1 + 2 * p.2 + a - b)‖
          = ‖f₀ p.1 * g₀ p.2‖ * ‖Φ (Real.pi - 2 * p.1 + 2 * p.2 + a - b)‖ := norm_mul _ _
        _ ≤ ‖f₀ p.1 * g₀ p.2‖ * M := by gcongr; exact hle.trans (le_max_left _ _)
        _ = M * ‖f₀ p.1 * g₀ p.2‖ := mul_comm _ _
    · rw [Set.indicator_of_notMem hp, norm_zero]
      positivity
  let K : ℝ × ℝ → ℂ := fun p ↦ H (p.1, p.1 - p.2 - (a - b) / 2)
  have hK_sm : MeasureTheory.StronglyMeasurable K :=
    hH_sm.comp_measurable (measurable_fst.prodMk
      ((measurable_fst.sub measurable_snd).sub measurable_const))
  have hK_int : MeasureTheory.Integrable K (MeasureTheory.volume.prod MeasureTheory.volume) := by
    rw [MeasureTheory.integrable_prod_iff hK_sm.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hH_int.prod_right_ae] with t ht
      have hmp1 := MeasureTheory.Measure.measurePreserving_neg (G := ℝ) MeasureTheory.volume
      have hmp2 := MeasureTheory.measurePreserving_add_left MeasureTheory.volume (t - (a - b) / 2)
      have ht1 : MeasureTheory.Integrable (fun u : ℝ ↦ H (t, (t - (a - b) / 2) + u))
          MeasureTheory.volume :=
        (hmp2.integrable_comp_emb (Homeomorph.addLeft _).measurableEmbedding).mpr ht
      have ht2 : MeasureTheory.Integrable (fun x : ℝ ↦ H (t, (t - (a - b) / 2) + (-x)))
          MeasureTheory.volume :=
        (hmp1.integrable_comp_emb (Homeomorph.neg ℝ).measurableEmbedding).mpr ht1
      convert ht2 using 1
      ext x; simp only [K, sub_eq_add_neg]; ring_nf
    · have heq : (fun t : ℝ ↦ ∫ x : ℝ, ‖K (t, x)‖) = fun t : ℝ ↦ ∫ s : ℝ, ‖H (t, s)‖ := by
        ext t
        have h1 : (fun x : ℝ ↦ ‖K (t, x)‖) = fun x : ℝ ↦ ‖H (t, (t - (a - b) / 2) - x)‖ := by
          ext x; simp [K, sub_sub, add_comm]
        rw [h1]
        exact MeasureTheory.integral_sub_left_eq_self (fun s ↦ ‖H (t, s)‖) MeasureTheory.volume _
      rw [heq]
      exact hH_int.norm.integral_prod_left
  have hLHS :
      (∫ t in (a + b)..Real.pi,
        f t * ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b)) =
      ∫ t : ℝ, ∫ s : ℝ, H (t, s) := by
    rw [intervalIntegral.integral_of_le hab.le,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    have hnull : ({a + b, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    have hf_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hf_ae
    filter_upwards [hnull, hf_ae'] with t ht hft
    by_cases htm : t ∈ Set.Ioo (a + b) Real.pi
    · have htoc : t ∈ Set.Ioc (a + b) Real.pi := Set.Ioo_subset_Ioc_self htm
      have ht_Icc : t ∈ Set.Icc 0 Real.pi := ⟨by linarith [htm.1], htm.2.le⟩
      rw [Set.indicator_of_mem htoc, intervalIntegral.integral_of_le (by linarith [htm.1]),
        ← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae ?_
      have hsnull : ({b, t - a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      have hg_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hg_ae
      filter_upwards [hsnull, hg_ae'] with s hs hgs
      by_cases hsm : s ∈ Set.Ioo b (t - a)
      · have hs_Icc : s ∈ Set.Icc 0 Real.pi := ⟨by linarith [hsm.1], by linarith [hsm.2, htm.2]⟩
        have hpT : (t, s) ∈ T := ⟨htm.1, htm.2, hsm.1, hsm.2⟩
        rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hsm)]
        simp [H, Set.indicator_of_mem hpT, f₀, g₀, Set.indicator_of_mem ht_Icc,
          Set.indicator_of_mem hs_Icc, hft ht_Icc, hgs hs_Icc, mul_assoc]
      · have hs_not_oc : s ∉ Set.Ioc b (t - a) := by
          intro hoc
          apply hsm
          refine ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ hs (by simp [h])⟩
        have hp_not_T : (t, s) ∉ T := fun hpT ↦ hsm ⟨hpT.2.2.1, hpT.2.2.2⟩
        rw [Set.indicator_of_notMem hs_not_oc, mul_zero]
        simp [H, Set.indicator_of_notMem hp_not_T]
    · have ht_not_oc : t ∉ Set.Ioc (a + b) Real.pi := by
        intro hoc
        apply htm
        refine ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ ht (by simp [h])⟩
      rw [Set.indicator_of_notMem ht_not_oc]
      have hzero : (fun s : ℝ ↦ H (t, s)) = 0 := by
        ext s
        have hp_not_T : (t, s) ∉ T := fun hpT ↦ htm ⟨hpT.1, hpT.2.1⟩
        simp [H, Set.indicator_of_notMem hp_not_T]
      simp [hzero]
  have hRHS :
      (∫ x in ((a + b) / 2)..(Real.pi - (a + b) / 2),
        (∫ t in (x + (a + b) / 2)..Real.pi, f t * g (t - x - (a - b) / 2)) *
          Φ (Real.pi - 2 * x)) =
      ∫ x : ℝ, ∫ t : ℝ, K (t, x) := by
    rw [intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    have hxnull : ({(a + b) / 2, Real.pi - (a + b) / 2} : Set ℝ)ᶜ ∈
        MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hxnull] with x hx
    by_cases hxm : x ∈ Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)
    · rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hxm),
        intervalIntegral.integral_of_le (by linarith [hxm.2]),
        ← MeasureTheory.integral_indicator measurableSet_Ioc, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae ?_
      have htnull : ({x + (a + b) / 2, Real.pi} : Set ℝ)ᶜ ∈
          MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      have hf_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hf_ae
      have hg_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hg_ae
      have hmp_shift : MeasureTheory.MeasurePreserving
          (fun t : ℝ ↦ t - x - (a - b) / 2) MeasureTheory.volume MeasureTheory.volume := by
        have h_eq : (fun t : ℝ ↦ t - x - (a - b) / 2) = fun t ↦ t + (-(x + (a - b) / 2)) := by
          ext t; ring
        rw [h_eq]
        exact MeasureTheory.measurePreserving_add_right MeasureTheory.volume _
      have hg_shift_ae := hmp_shift.quasiMeasurePreserving.ae hg_ae'
      filter_upwards [htnull, hf_ae', hg_shift_ae] with t ht hft hgt
      by_cases htm : t ∈ Set.Ioo (x + (a + b) / 2) Real.pi
      · have ht_Icc : t ∈ Set.Icc 0 Real.pi := ⟨by linarith [htm.1, hxm.1], htm.2.le⟩
        have hs_Icc : t - x - (a - b) / 2 ∈ Set.Icc 0 Real.pi :=
          ⟨by linarith [htm.1], by linarith [htm.2, hxm.1]⟩
        have hpT : (t, t - x - (a - b) / 2) ∈ T :=
          ⟨by linarith [htm.1, hxm.1], htm.2, by linarith [htm.1], by linarith [hxm.1]⟩
        have harg : Real.pi - 2 * t + 2 * (t - x - (a - b) / 2) + a - b = Real.pi - 2 * x := by
          ring
        rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self htm)]
        simp [K, H, Set.indicator_of_mem hpT, f₀, g₀, Set.indicator_of_mem ht_Icc,
          Set.indicator_of_mem hs_Icc, hft ht_Icc, hgt hs_Icc, harg]
      · have ht_not_oc : t ∉ Set.Ioc (x + (a + b) / 2) Real.pi := by
          intro hoc
          apply htm
          refine ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ ht (by simp [h])⟩
        have hp_not_T : (t, t - x - (a - b) / 2) ∉ T := by
          intro hpT
          apply htm
          refine ⟨by linarith [hpT.2.2.1], hpT.2.1⟩
        rw [Set.indicator_of_notMem ht_not_oc, zero_mul]
        simp [K, H, Set.indicator_of_notMem hp_not_T]
    · have hx_not_oc : x ∉ Set.Ioc ((a + b) / 2) (Real.pi - (a + b) / 2) := by
        intro hoc
        apply hxm
        refine ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ hx (by simp [h])⟩
      rw [Set.indicator_of_notMem hx_not_oc]
      have hzero : (fun t : ℝ ↦ K (t, x)) = 0 := by
        ext t
        have hp_not_T : (t, t - x - (a - b) / 2) ∉ T := by
          intro hpT
          apply hxm
          refine ⟨by linarith [hpT.2.2.2], by linarith [hpT.2.1, hpT.2.2.1]⟩
        simp [K, H, Set.indicator_of_notMem hp_not_T]
      simp [hzero]
  have hK_unc : MeasureTheory.Integrable (Function.uncurry fun t x ↦ K (t, x))
      (MeasureTheory.volume.prod MeasureTheory.volume) := hK_int
  rw [hLHS, hRHS, ← MeasureTheory.integral_integral_swap hK_unc]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  have h1 : (fun x : ℝ ↦ K (t, x)) = fun x : ℝ ↦ H (t, (t - (a - b) / 2) - x) := by
    ext x; simp [K, sub_sub, add_comm]
  rw [h1]
  exact (MeasureTheory.integral_sub_left_eq_self (fun s ↦ H (t, s)) MeasureTheory.volume _).symm

private lemma norm_integral_corr_le {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ Set.Icc ((a + b) / 2) (Real.pi - (a + b) / 2))
    {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    ‖∫ t in (x + (a + b) / 2)..Real.pi, f t * g (t - x - (a - b) / 2)‖ ≤
      (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) *
        MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))).toReal := by
  have hf2 := hf.eLpNorm_lt_top
  have hg2 := hg.eLpNorm_lt_top
  have hab_nonneg : 0 ≤ (a + b) / 2 := by linarith
  have hmp : MeasureTheory.MeasurePreserving
      (fun t : ℝ ↦ t + (-(x + (a - b) / 2))) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume _
  have hmaps : Set.MapsTo (fun t : ℝ ↦ t + (-(x + (a - b) / 2)))
      (Set.Icc (x + (a + b) / 2) Real.pi) (Set.Icc 0 Real.pi) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2, hx.1]⟩
  have hg_s : MeasureTheory.MemLp (fun t ↦ g (t - x - (a - b) / 2)) 2
      (MeasureTheory.volume.restrict (Set.Icc (x + (a + b) / 2) Real.pi)) := by
    have h_eq : (fun t ↦ g (t - x - (a - b) / 2)) =
        g ∘ fun t ↦ t + (-(x + (a - b) / 2)) := by
      ext t; simp [sub_eq_add_neg]; ring_nf
    rw [h_eq]
    exact (hg.comp_measurePreserving (hmp.restrict_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding (Set.Icc 0 Real.pi))).mono_measure
      (MeasureTheory.Measure.restrict_mono (fun t ht ↦ hmaps ht) le_rfl)
  have hf_s : MeasureTheory.MemLp f 2
      (MeasureTheory.volume.restrict (Set.Icc (x + (a + b) / 2) Real.pi)) :=
    hf.mono_measure (MeasureTheory.Measure.restrict_mono
      (Set.Icc_subset_Icc_left (by linarith [hx.1, hab_nonneg])) le_rfl)
  have hprod_int := hf_s.integrable_mul hg_s
  rw [intervalIntegral.integral_of_le (by linarith [hx.2])]
  calc ‖∫ t in Set.Ioc (x + (a + b) / 2) Real.pi, f t * g (t - x - (a - b) / 2)‖
      ≤ ∫ t in Set.Ioc (x + (a + b) / 2) Real.pi,
          ‖f t * g (t - x - (a - b) / 2)‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Icc (x + (a + b) / 2) Real.pi,
          ‖f t * g (t - x - (a - b) / 2)‖ :=
        MeasureTheory.integral_mono_measure
          (MeasureTheory.Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hprod_int.norm
    _ ≤ (MeasureTheory.eLpNorm f 2
          (MeasureTheory.volume.restrict (Set.Icc (x + (a + b) / 2) Real.pi)) *
        MeasureTheory.eLpNorm (fun t ↦ g (t - x - (a - b) / 2)) 2
          (MeasureTheory.volume.restrict (Set.Icc (x + (a + b) / 2) Real.pi))).toReal := by
        have h2 : ENNReal.ofReal 2 = 2 := by norm_num
        have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
          Real.HolderConjugate.two_two (h2 ▸ hf_s) (h2 ▸ hg_s)
        rw [MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hf_s,
          MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hg_s,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
          ENNReal.toReal_ofReal (by positivity)]
        simpa [norm_mul] using hholder
    _ ≤ (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) *
        MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))).toReal := by
        refine ENNReal.toReal_mono (ENNReal.mul_ne_top hf2.ne hg2.ne) (mul_le_mul' ?_ ?_)
        · exact MeasureTheory.eLpNorm_mono_measure _
            (MeasureTheory.Measure.restrict_mono
              (Set.Icc_subset_Icc_left (add_nonneg (hab_nonneg.trans hx.1) hab_nonneg)) le_rfl)
        · have h_eq : (fun t ↦ g (t - x - (a - b) / 2)) =
              g ∘ fun t ↦ t + (-(x + (a - b) / 2)) := by
            ext t; simp [sub_eq_add_neg]; ring_nf
          rw [h_eq]
          calc MeasureTheory.eLpNorm (g ∘ fun t : ℝ ↦ t + (-(x + (a - b) / 2))) 2
                (MeasureTheory.volume.restrict (Set.Icc (x + (a + b) / 2) Real.pi))
              ≤ MeasureTheory.eLpNorm (g ∘ fun t : ℝ ↦ t + (-(x + (a - b) / 2))) 2
                  (MeasureTheory.volume.restrict
                    ((fun t : ℝ ↦ t + (-(x + (a - b) / 2))) ⁻¹' Set.Icc 0 Real.pi)) :=
                MeasureTheory.eLpNorm_mono_measure _
                  (MeasureTheory.Measure.restrict_mono (fun t ht ↦ hmaps ht) le_rfl)
            _ = MeasureTheory.eLpNorm g 2
                  (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
                MeasureTheory.eLpNorm_comp_measurePreserving hg.aestronglyMeasurable
                  (hmp.restrict_preimage_emb
                    (Homeomorph.addRight _).measurableEmbedding (Set.Icc 0 Real.pi))

private lemma aestronglyMeasurable_alpha12PQ {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    MeasureTheory.AEStronglyMeasurable (alpha12PQ f g a b)
      (MeasureTheory.volume.restrict (Set.Icc ((a + b) / 2) (Real.pi - (a + b) / 2))) := by
  let f₀ := (Set.Icc 0 Real.pi).indicator (hf.aestronglyMeasurable.mk f)
  let g₀ := (Set.Icc 0 Real.pi).indicator (hg.aestronglyMeasurable.mk g)
  let Ψ : ℝ × ℝ → ℂ :=
    {p : ℝ × ℝ | p.1 + (a + b) / 2 < p.2 ∧ p.2 < Real.pi}.indicator
      (fun p ↦ f₀ p.2 * g₀ (p.2 - p.1 - (a - b) / 2))
  have hΨ_sm : MeasureTheory.StronglyMeasurable Ψ := by
    refine MeasureTheory.StronglyMeasurable.indicator ?_
      ((isOpen_lt (continuous_fst.add continuous_const) continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const)).measurableSet
    exact (hf.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Icc
      |>.comp_measurable measurable_snd).mul
      (hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Icc
        |>.comp_measurable ((measurable_snd.sub measurable_fst).sub measurable_const))
  have hae_int : alpha12PQ f g a b =ᵐ[
      MeasureTheory.volume.restrict (Set.Icc ((a + b) / 2) (Real.pi - (a + b) / 2))]
      fun x ↦ ∫ t : ℝ, Ψ (x, t) := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards with x hx
    rw [alpha12PQ_def, intervalIntegral.integral_of_le (by linarith [hx.2]),
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    have htnull : ({x + (a + b) / 2, Real.pi} : Set ℝ)ᶜ ∈
        MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    have hf_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp
      hf.aestronglyMeasurable.ae_eq_mk
    have hmp : MeasureTheory.MeasurePreserving
        (fun t : ℝ ↦ t + (-(x + (a - b) / 2))) MeasureTheory.volume MeasureTheory.volume :=
      MeasureTheory.measurePreserving_add_right MeasureTheory.volume _
    have hg_ae' := hmp.quasiMeasurePreserving.ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hg.aestronglyMeasurable.ae_eq_mk)
    filter_upwards [htnull, hf_ae', hg_ae'] with t ht hft hgt
    by_cases htm : t ∈ Set.Ioo (x + (a + b) / 2) Real.pi
    · have ht_Icc : t ∈ Set.Icc 0 Real.pi := ⟨by linarith [htm.1, hx.1], htm.2.le⟩
      have hs_Icc : t - x - (a - b) / 2 ∈ Set.Icc 0 Real.pi :=
        ⟨by linarith [htm.1], by linarith [htm.2, hx.1]⟩
      have hshift_eq : t + (-(x + (a - b) / 2)) = t - x - (a - b) / 2 := by ring
      rw [hshift_eq] at hgt
      have hp_mem : (x, t) ∈ {p : ℝ × ℝ | p.1 + (a + b) / 2 < p.2 ∧ p.2 < Real.pi} := htm
      rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self htm)]
      dsimp only [Ψ]
      rw [Set.indicator_of_mem hp_mem]
      simp [f₀, g₀, Set.indicator_of_mem ht_Icc, Set.indicator_of_mem hs_Icc, hft ht_Icc,
        hgt hs_Icc]
    · have ht_not_oc : t ∉ Set.Ioc (x + (a + b) / 2) Real.pi := by
        intro hoc; apply htm
        exact ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ ht (by simp [h])⟩
      have hp_not : (x, t) ∉ {p : ℝ × ℝ | p.1 + (a + b) / 2 < p.2 ∧ p.2 < Real.pi} := htm
      rw [Set.indicator_of_notMem ht_not_oc]
      dsimp only [Ψ]
      rw [Set.indicator_of_notMem hp_not]
  exact hΨ_sm.integral_prod_right'.aestronglyMeasurable.congr hae_int.symm

/-- Iterated two-delay Volterra operator applied to the free solution `diracFreeSol · lam` at
$x = \pi$, expressed via the correlation integrals `alpha12PQ`. -/
theorem volterraDelayOp_twice_diracFreeSol_pi {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    {a b : ℝ} (ha0 : 0 ≤ a) (hapi : a ≤ Real.pi) (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi)
    (hP : IsDiracPotential a P) (hQ : IsDiracPotential b Q) (lam : ℂ) :
    volterraDelayOp P a lam (volterraDelayOp Q b lam (fun t ↦ diracFreeSol t lam)) Real.pi 0 =
      ∫ x in ((a + b) / 2)..(Real.pi - (a + b) / 2),
        (Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 P) (potEntry1 Q) a b y -
              alpha12PQ (potEntry1 P) (potEntry2 Q) a b y) * Complex.cos (lam * (Real.pi - 2 * y)) -
            (-alpha12PQ (potEntry1 P) (potEntry1 Q) a b y -
              alpha12PQ (potEntry2 P) (potEntry2 Q) a b y) * Complex.sin (lam * (Real.pi - 2 * y)))
          x ∧
    volterraDelayOp P a lam (volterraDelayOp Q b lam (fun t ↦ diracFreeSol t lam)) Real.pi 1 =
      ∫ x in ((a + b) / 2)..(Real.pi - (a + b) / 2),
        (Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)).indicator
          (fun y ↦
            (alpha12PQ (potEntry2 P) (potEntry1 Q) a b y -
              alpha12PQ (potEntry1 P) (potEntry2 Q) a b y) * Complex.sin (lam * (Real.pi - 2 * y)) +
            (-alpha12PQ (potEntry1 P) (potEntry1 Q) a b y -
              alpha12PQ (potEntry2 P) (potEntry2 Q) a b y) * Complex.cos (lam * (Real.pi - 2 * y)))
          x := by
  by_cases hab : Real.pi ≤ a + b
  · have hIoo_empty : Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2) = ∅ :=
      Set.Ioo_eq_empty_of_le (by linarith)
    have hvan : volterraDelayOp P a lam
        (volterraDelayOp Q b lam (fun t ↦ diracFreeSol t lam)) Real.pi = 0 := by
      rw [volterraDelayOp_apply, intervalIntegral.integral_of_le hapi]
      have hcongr : Set.EqOn
          (fun t ↦ (P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ
            volterraDelayOp Q b lam (fun s ↦ diracFreeSol s lam) (t - a)) 0
          (Set.Ioc a Real.pi) := by
        intro t ht
        dsimp only
        rw [Pi.zero_apply, hQ.volterraDelayOp_eq_zero_of_mem_Icc lam (fun s ↦ diracFreeSol s lam)
          ⟨by linarith [ht.1], by linarith [ht.2]⟩, Matrix.mulVec_zero]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
      simp
    simp [hvan, hIoo_empty]
  push Not at hab
  let Y₀ : ℝ → Fin 2 → ℂ := fun t ↦ diracFreeSol t lam
  let Z : ℝ → Fin 2 → ℂ := volterraDelayOp Q b lam Y₀
  let F : ℝ → Fin 2 → ℂ := fun t ↦ (P t * (diracMatrixS (Real.pi - t) lam)⁻¹) *ᵥ Z (t - a)
  have hZ_cont : ContinuousOn Z (Set.Icc 0 Real.pi) := by
    have h2 : twoDelayOp Q 0 b 0 0 lam Y₀ = Z := by
      ext t i; simp [Z, twoDelayOp_apply]
    rw [← h2]
    exact twoDelayOp_continuousOn hb0 hbpi le_rfl Real.pi_nonneg hQ (IsDiracPotential.zero 0)
      0 lam (continuousOn_diracFreeSol lam)
  have hF_int : IntervalIntegrable F MeasureTheory.volume a Real.pi :=
    intervalIntegrable_diracPot_mul_invS_mulVec ha0 hapi Real.pi_nonneg le_rfl hP lam hZ_cont
  have hF_int_on : MeasureTheory.IntegrableOn F (Set.Icc a Real.pi) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hapi).mp hF_int
  have hsplit_F : (∫ t in a..Real.pi, F t) = ∫ t in (a + b)..Real.pi, F t := by
    have h1 : IntervalIntegrable F MeasureTheory.volume a (a + b) :=
      (hF_int_on.mono_set (by
        rw [Set.uIcc_of_le (by linarith [hb0])]
        exact Set.Icc_subset_Icc_right hab.le)).intervalIntegrable
    have h2 : IntervalIntegrable F MeasureTheory.volume (a + b) Real.pi :=
      (hF_int_on.mono_set (by
        rw [Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc_left (by linarith [hb0]))).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_of_le (by linarith [hb0])]
    have hcongr : Set.EqOn F 0 (Set.Ioc a (a + b)) := by
      intro t ht
      dsimp only [F, Z]
      rw [Pi.zero_apply, hQ.volterraDelayOp_eq_zero_of_mem_Icc lam Y₀
        ⟨by linarith [ht.1], by linarith [ht.2]⟩, Matrix.mulVec_zero]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
    simp
  have hinner_eq {t : ℝ} (ht : t ∈ Set.Ioo (a + b) Real.pi) :
      F t = ![
        potEntry1 P t * (∫ s in b..(t - a),
          (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
            potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))) +
        potEntry2 P t * (∫ s in b..(t - a),
          (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
            potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))),
        potEntry2 P t * (∫ s in b..(t - a),
          (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
            potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))) -
        potEntry1 P t * (∫ s in b..(t - a),
          (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
            potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))))] := by
    let G_s : ℝ → Fin 2 → ℂ := fun s ↦ (Q s * (diracMatrixS (t - a - s) lam)⁻¹) *ᵥ Y₀ (s - b)
    have hGs_int : IntervalIntegrable G_s MeasureTheory.volume b (t - a) :=
      intervalIntegrable_diracPot_mul_invS_mulVec hb0 hbpi
        (by linarith [ht.1]) (by linarith [ht.2]) hQ lam (continuousOn_diracFreeSol lam)
    let M_t : Matrix (Fin 2) (Fin 2) ℂ := P t * (diracMatrixS (Real.pi - t) lam)⁻¹
    let L_t : (Fin 2 → ℂ) →L[ℂ] (Fin 2 → ℂ) := (Matrix.mulVecLin M_t).toContinuousLinearMap
    have hF_pull : F t = ∫ s in b..(t - a), M_t *ᵥ G_s s := by
      dsimp only [F, Z, M_t, G_s]
      rw [volterraDelayOp_apply]
      exact (L_t.intervalIntegral_comp_comm hGs_int).symm
    have ht_open : t ∈ Set.Ioo 0 Real.pi := ⟨by linarith [ht.1], ht.2⟩
    have hGs_ptwise {s : ℝ} (hs_open : s ∈ Set.Ioo 0 Real.pi) :
        M_t *ᵥ G_s s = ![
          potEntry1 P t * (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
            potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))) +
          potEntry2 P t * (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
            potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))),
          potEntry2 P t * (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
            potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))) -
          potEntry1 P t * (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
            potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))] := by
      have harg : (Real.pi - t) - (t - a - s) + (s - b) = Real.pi - 2 * t + 2 * s + a - b := by
        ring
      have hmat : M_t * (Q s * (diracMatrixS (t - a - s) lam)⁻¹) =
          (diracPotentialMatrix (potEntry1 P) (potEntry2 P) t *
            diracPotentialMatrix (potEntry1 Q) (potEntry2 Q) s) *
            diracMatrixR ((Real.pi - t) - (t - a - s)) lam := by
        dsimp only [M_t]
        rw [hP.eq_diracPotentialMatrix ht_open, hQ.eq_diracPotentialMatrix hs_open,
          ← diracMatrixS_mul_inv_diracMatrixS]
        calc (diracPotentialMatrix (potEntry1 P) (potEntry2 P) t *
              (diracMatrixS (Real.pi - t) lam)⁻¹) *
              (diracPotentialMatrix (potEntry1 Q) (potEntry2 Q) s *
                (diracMatrixS (t - a - s) lam)⁻¹)
            = diracPotentialMatrix (potEntry1 P) (potEntry2 P) t *
                ((diracMatrixS (Real.pi - t) lam)⁻¹ *
                  diracPotentialMatrix (potEntry1 Q) (potEntry2 Q) s) *
                (diracMatrixS (t - a - s) lam)⁻¹ := by noncomm_ring
          _ = diracPotentialMatrix (potEntry1 P) (potEntry2 P) t *
                (diracPotentialMatrix (potEntry1 Q) (potEntry2 Q) s *
                  diracMatrixS (Real.pi - t) lam) *
                (diracMatrixS (t - a - s) lam)⁻¹ := by
              rw [inv_diracMatrixS_mul_diracPotentialMatrix]
          _ = (diracPotentialMatrix (potEntry1 P) (potEntry2 P) t *
                diracPotentialMatrix (potEntry1 Q) (potEntry2 Q) s) *
                (diracMatrixS (Real.pi - t) lam * (diracMatrixS (t - a - s) lam)⁻¹) := by
              noncomm_ring
      dsimp only [G_s, Y₀]
      rw [Matrix.mulVec_mulVec, hmat, ← Matrix.mulVec_mulVec,
        diracMatrixR_mulVec_diracFreeSol, harg]
      refine vec_fin2_ext' ?_ ?_
      · rw [diracPotentialMatrix_def, diracPotentialMatrix_def, diracFreeSol_def,
          congr_fun (Matrix.mulVec_mulVec _ _ _).symm 0, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_two]
        simp
        ring
      · rw [diracPotentialMatrix_def, diracPotentialMatrix_def, diracFreeSol_def,
          congr_fun (Matrix.mulVec_mulVec _ _ _).symm 1, Matrix.mulVec_apply_eq_sum,
          Fin.sum_univ_two]
        simp
        ring
    have hcomp_int (g : ℝ → ℂ) (hg : MeasureTheory.MemLp g 2
        (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
        (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
        IntervalIntegrable (fun s ↦ g s * Φ (Real.pi - 2 * t + 2 * s + a - b))
          MeasureTheory.volume b (t - a) := by
      have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
        ⟨isCompact_Icc.measure_lt_top⟩
      have hg_int := hg.integrable one_le_two
      have hΦ_cont : Continuous (fun s : ℝ ↦ Φ (Real.pi - 2 * t + 2 * s + a - b)) :=
        hΦ.comp (((continuous_const.sub continuous_const).add
          (continuous_const.mul continuous_id)).add continuous_const |>.sub continuous_const)
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (Continuous.continuousOn (s := Set.Icc 0 Real.pi) hΦ_cont.norm)
      have hint_Icc : MeasureTheory.IntegrableOn
          (fun s ↦ g s * Φ (Real.pi - 2 * t + 2 * s + a - b)) (Set.Icc 0 Real.pi) := by
        refine (hg_int.norm.mul_const (max M 0)).mono'
          (hg_int.aestronglyMeasurable.mul hΦ_cont.aestronglyMeasurable) ?_
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun s hs ↦ ?_
        rw [norm_mul]
        gcongr
        have hle := hM s hs
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
        exact hle.trans (le_max_left _ _)
      exact (hint_Icc.mono_set (Set.uIcc_subset_Icc ⟨hb0, hbpi⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
    have hsin_cont : Continuous (fun u : ℝ ↦ Complex.sin (lam * (u : ℂ))) :=
      Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)
    have hcos_cont : Continuous (fun u : ℝ ↦ Complex.cos (lam * (u : ℂ))) :=
      Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
    have h1s := hcomp_int (potEntry1 Q) hQ.memLp_potEntry1 _ hsin_cont
    have h2c := hcomp_int (potEntry2 Q) hQ.memLp_potEntry2 _ hcos_cont
    have h2s := hcomp_int (potEntry2 Q) hQ.memLp_potEntry2 _ hsin_cont
    have h1c := hcomp_int (potEntry1 Q) hQ.memLp_potEntry1 _ hcos_cont
    have hnull : ({b, t - a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    rw [hF_pull]
    refine vec_fin2_ext' ?_ ?_
    · let p0 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 0
      have hp0_eq : (∫ s in b..(t - a), M_t *ᵥ G_s s) 0 = ∫ s in b..(t - a), (M_t *ᵥ G_s s) 0 :=
        (p0.intervalIntegral_comp_comm
          ⟨L_t.integrable_comp hGs_int.1, L_t.integrable_comp hGs_int.2⟩).symm
      rw [hp0_eq]
      have hcongr0 : (∫ s in b..(t - a), (M_t *ᵥ G_s s) 0) =
          ∫ s in b..(t - a),
            (potEntry1 P t *
              (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
                potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))) +
            potEntry2 P t *
              (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
                potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull] with s hs hmem
        rw [Set.uIoc_of_le (by linarith [ht.1])] at hmem
        have hs2 : s ≠ t - a := fun h ↦ hs (by simp [h])
        have hs_open : s ∈ Set.Ioo 0 Real.pi :=
          ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hs2, ht.2]⟩
        rw [hGs_ptwise hs_open]
        simp only [Matrix.cons_val_zero]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        at h1s h2c h2s h1c
      rw [hcongr0, intervalIntegral.integral_add ((h1s.sub h2c).const_mul _)
        ((h2s.add h1c).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [Matrix.cons_val_zero]
    · let p1 : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) 1
      have hp1_eq : (∫ s in b..(t - a), M_t *ᵥ G_s s) 1 = ∫ s in b..(t - a), (M_t *ᵥ G_s s) 1 :=
        (p1.intervalIntegral_comp_comm
          ⟨L_t.integrable_comp hGs_int.1, L_t.integrable_comp hGs_int.2⟩).symm
      rw [hp1_eq]
      have hcongr1 : (∫ s in b..(t - a), (M_t *ᵥ G_s s) 1) =
          ∫ s in b..(t - a),
            (potEntry2 P t *
              (potEntry1 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) -
                potEntry2 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b))) -
            potEntry1 P t *
              (potEntry2 Q s * Complex.sin (lam * (Real.pi - 2 * t + 2 * s + a - b)) +
                potEntry1 Q s * Complex.cos (lam * (Real.pi - 2 * t + 2 * s + a - b)))) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [hnull] with s hs hmem
        rw [Set.uIoc_of_le (by linarith [ht.1])] at hmem
        have hs2 : s ≠ t - a := fun h ↦ hs (by simp [h])
        have hs_open : s ∈ Set.Ioo 0 Real.pi :=
          ⟨by linarith [hmem.1], by linarith [lt_of_le_of_ne hmem.2 hs2, ht.2]⟩
        rw [hGs_ptwise hs_open]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        at h1s h2c h2s h1c
      rw [hcongr1, intervalIntegral.integral_sub ((h1s.sub h2c).const_mul _)
        ((h2s.add h1c).const_mul _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  have hsin_cont : Continuous (fun u : ℝ ↦ Complex.sin (lam * (u : ℂ))) :=
    Complex.continuous_sin.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcos_cont : Continuous (fun u : ℝ ↦ Complex.cos (lam * (u : ℂ))) :=
    Complex.continuous_cos.comp (continuous_const.mul Complex.continuous_ofReal)
  have hcorr_int (f g : ℝ → ℂ)
      (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
      (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
      (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      IntervalIntegrable
        (fun t ↦ f t * ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b))
        MeasureTheory.volume (a + b) Real.pi := by
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    have hf_int := hf.integrable one_le_two
    have hg_int := hg.integrable one_le_two
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (s := Set.Icc (-2 * Real.pi) (4 * Real.pi)) hΦ.norm)
    let C : ℝ := (∫ s in (0 : ℝ)..Real.pi, ‖g s‖) * max M 0
    have hae_meas : MeasureTheory.AEStronglyMeasurable
        (fun t ↦ f t * ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b))
        (MeasureTheory.volume.restrict (Set.Icc (a + b) Real.pi)) := by
      let g₀ := (Set.Icc 0 Real.pi).indicator (hg.aestronglyMeasurable.mk g)
      let Ψ : ℝ × ℝ → ℂ :=
        {p : ℝ × ℝ | b < p.2 ∧ p.2 < p.1 - a}.indicator
          (fun p ↦ g₀ p.2 * Φ (Real.pi - 2 * p.1 + 2 * p.2 + a - b))
      have hΨ_sm : MeasureTheory.StronglyMeasurable Ψ := by
        refine MeasureTheory.StronglyMeasurable.indicator ?_
          ((isOpen_lt continuous_const continuous_snd).inter
            (isOpen_lt continuous_snd (continuous_fst.sub continuous_const))).measurableSet
        have hg₀_sm : MeasureTheory.StronglyMeasurable g₀ :=
          hg.aestronglyMeasurable.stronglyMeasurable_mk.indicator measurableSet_Icc
        exact (hg₀_sm.comp_measurable measurable_snd).mul
          (hΦ.comp ((((continuous_const.sub (continuous_const.mul continuous_fst)).add
            (continuous_const.mul continuous_snd)).add continuous_const).sub
            continuous_const)).stronglyMeasurable
      have hae_int : (fun t ↦ ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b)) =ᵐ[
          MeasureTheory.volume.restrict (Set.Icc (a + b) Real.pi)]
          fun t ↦ ∫ s : ℝ, Ψ (t, s) := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards with t ht
        rw [intervalIntegral.integral_of_le (by linarith [ht.1]),
          ← MeasureTheory.integral_indicator measurableSet_Ioc]
        refine MeasureTheory.integral_congr_ae ?_
        have hsnull : ({b, t - a} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
          MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
        have hg_ae' := (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp
          hg.aestronglyMeasurable.ae_eq_mk
        filter_upwards [hsnull, hg_ae'] with s hs hgs
        by_cases hsm : s ∈ Set.Ioo b (t - a)
        · have hs_Icc : s ∈ Set.Icc 0 Real.pi := ⟨by linarith [hsm.1], by linarith [hsm.2, ht.2]⟩
          have hp_mem : (t, s) ∈ {p : ℝ × ℝ | b < p.2 ∧ p.2 < p.1 - a} := hsm
          rw [Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hsm)]
          dsimp only [Ψ]
          rw [Set.indicator_of_mem hp_mem]
          simp [g₀, Set.indicator_of_mem hs_Icc, hgs hs_Icc]
        · have hs_not_oc : s ∉ Set.Ioc b (t - a) := by
            intro hoc; apply hsm
            exact ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ hs (by simp [h])⟩
          have hp_not : (t, s) ∉ {p : ℝ × ℝ | b < p.2 ∧ p.2 < p.1 - a} := hsm
          rw [Set.indicator_of_notMem hs_not_oc]
          dsimp only [Ψ]
          rw [Set.indicator_of_notMem hp_not]
      exact (hf_int.aestronglyMeasurable.mono_measure
        (MeasureTheory.Measure.restrict_mono (Set.Icc_subset_Icc_left (by linarith)) le_rfl)).mul
        (hΨ_sm.integral_prod_right'.aestronglyMeasurable.congr hae_int.symm)
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun t ↦ f t * ∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b))
        (Set.Icc (a + b) Real.pi) := by
      refine ((MeasureTheory.IntegrableOn.mono_set hf_int
        (Set.Icc_subset_Icc_left (by linarith))).norm.mul_const C).mono' hae_meas ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [norm_mul]
      gcongr
      calc ‖∫ s in b..(t - a), g s * Φ (Real.pi - 2 * t + 2 * s + a - b)‖
          ≤ ∫ s in b..(t - a), ‖g s * Φ (Real.pi - 2 * t + 2 * s + a - b)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith [ht.1])
        _ ≤ ∫ s in b..(t - a), ‖g s‖ * max M 0 := by
            refine intervalIntegral.integral_mono_on (by linarith [ht.1]) ?_ ?_ fun s hs ↦ ?_
            · have hΦ_cont : Continuous (fun s : ℝ ↦ Φ (Real.pi - 2 * t + 2 * s + a - b)) :=
                hΦ.comp ((((continuous_const.sub continuous_const).add
                  (continuous_const.mul continuous_id)).add continuous_const).sub
                  continuous_const)
              obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
                (Continuous.continuousOn (s := Set.Icc 0 Real.pi) hΦ_cont.norm)
              have hI : MeasureTheory.IntegrableOn
                  (fun s ↦ ‖g s * Φ (Real.pi - 2 * t + 2 * s + a - b)‖) (Set.Icc 0 Real.pi) := by
                refine (hg_int.norm.mul_const (max M₁ 0)).mono'
                  (hg_int.aestronglyMeasurable.mul hΦ_cont.aestronglyMeasurable).norm ?_
                rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
                refine Filter.Eventually.of_forall fun s hs' ↦ ?_
                rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
                gcongr
                have hle := hM₁ s hs'
                rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
                exact hle.trans (le_max_left _ _)
              exact (hI.mono_set (by
                rw [Set.uIcc_of_le (by linarith [ht.1])]
                exact Set.Icc_subset_Icc hb0 (by linarith [ht.2, ha0]))).intervalIntegrable
            · exact (MeasureTheory.IntegrableOn.mono_set (hg_int.norm.mul_const (max M 0)) (by
                rw [Set.uIcc_of_le (by linarith [ht.1])]
                exact Set.Icc_subset_Icc hb0 (by linarith [ht.2, ha0]))).intervalIntegrable
            · rw [norm_mul]
              gcongr
              have harg_mem : Real.pi - 2 * t + 2 * s + a - b ∈
                  Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
                ⟨by linarith [ht.1, ht.2, hs.1], by linarith [ht.1, ht.2, hs.2]⟩
              have hle := hM _ harg_mem
              rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
              exact hle.trans (le_max_left _ _)
        _ = (∫ s in b..(t - a), ‖g s‖) * max M 0 := intervalIntegral.integral_mul_const _ _
        _ ≤ C := by
            dsimp only [C]
            gcongr
            exact intervalIntegral.integral_mono_interval hb0 (by linarith [ht.1])
              (by linarith [ht.2, ha0]) (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
              (MeasureTheory.IntegrableOn.mono_set hg_int.norm
                (by rw [Set.uIcc_of_le Real.pi_nonneg])).intervalIntegrable
    exact (hint_Icc.mono_set (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable
  have hinner_split_int (g : ℝ → ℂ)
      (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
      (Φ : ℝ → ℂ) (hΦ : Continuous Φ) (t : ℝ) (ht : t ∈ Set.Ioo (a + b) Real.pi) :
      IntervalIntegrable (fun s ↦ g s * Φ (Real.pi - 2 * t + 2 * s + a - b))
        MeasureTheory.volume b (t - a) := by
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    have hg_int := hg.integrable one_le_two
    have hΦ_cont : Continuous (fun s : ℝ ↦ Φ (Real.pi - 2 * t + 2 * s + a - b)) :=
      hΦ.comp (((continuous_const.sub continuous_const).add
        (continuous_const.mul continuous_id)).add continuous_const |>.sub continuous_const)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (s := Set.Icc 0 Real.pi) hΦ_cont.norm)
    have hint_Icc : MeasureTheory.IntegrableOn
        (fun s ↦ g s * Φ (Real.pi - 2 * t + 2 * s + a - b)) (Set.Icc 0 Real.pi) := by
      refine (hg_int.norm.mul_const (max M 0)).mono'
        (hg_int.aestronglyMeasurable.mul hΦ_cont.aestronglyMeasurable) ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun s hs ↦ ?_
      rw [norm_mul]
      gcongr
      have hle := hM s hs
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
      exact hle.trans (le_max_left _ _)
    exact (hint_Icc.mono_set (Set.uIcc_subset_Icc ⟨hb0, hbpi⟩
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)).intervalIntegrable
  have h11s :=
    hcorr_int (potEntry1 P) (potEntry1 Q) hP.memLp_potEntry1 hQ.memLp_potEntry1 _ hsin_cont
  have h12c :=
    hcorr_int (potEntry1 P) (potEntry2 Q) hP.memLp_potEntry1 hQ.memLp_potEntry2 _ hcos_cont
  have h22s :=
    hcorr_int (potEntry2 P) (potEntry2 Q) hP.memLp_potEntry2 hQ.memLp_potEntry2 _ hsin_cont
  have h21c :=
    hcorr_int (potEntry2 P) (potEntry1 Q) hP.memLp_potEntry2 hQ.memLp_potEntry1 _ hcos_cont
  have h21s :=
    hcorr_int (potEntry2 P) (potEntry1 Q) hP.memLp_potEntry2 hQ.memLp_potEntry1 _ hsin_cont
  have h22c :=
    hcorr_int (potEntry2 P) (potEntry2 Q) hP.memLp_potEntry2 hQ.memLp_potEntry2 _ hcos_cont
  have h12s :=
    hcorr_int (potEntry1 P) (potEntry2 Q) hP.memLp_potEntry1 hQ.memLp_potEntry2 _ hsin_cont
  have h11c :=
    hcorr_int (potEntry1 P) (potEntry1 Q) hP.memLp_potEntry1 hQ.memLp_potEntry1 _ hcos_cont
  have hcomp (j : Fin 2) :
      volterraDelayOp P a lam (volterraDelayOp Q b lam (fun t ↦ diracFreeSol t lam)) Real.pi j =
        ∫ t in (a + b)..Real.pi, F t j := by
    let proj : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) j
    rw [volterraDelayOp_apply, hsplit_F]
    exact (proj.intervalIntegral_comp_comm
      ((hF_int_on.mono_set (by
        rw [Set.uIcc_of_le hab.le]
        exact Set.Icc_subset_Icc_left (by linarith [hb0]))).intervalIntegrable)).symm
  have hnull : ({a + b, Real.pi} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
    MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
  have hnull_x : ({(a + b) / 2, Real.pi - (a + b) / 2} : Set ℝ)ᶜ ∈
      MeasureTheory.ae MeasureTheory.volume :=
    MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
  have hpost_ii (f g : ℝ → ℂ)
      (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
      (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
      (Φ : ℝ → ℂ) (hΦ : Continuous Φ) :
      IntervalIntegrable
        (fun x ↦ (∫ t in (x + (a + b) / 2)..Real.pi, f t * g (t - x - (a - b) / 2)) *
          Φ (Real.pi - 2 * x))
        MeasureTheory.volume ((a + b) / 2) (Real.pi - (a + b) / 2) := by
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Continuous.continuousOn (s := Set.Icc (-Real.pi) Real.pi) hΦ.norm)
    have hΦ_cont : Continuous (fun x : ℝ ↦ Φ (Real.pi - 2 * x)) :=
      hΦ.comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hae_meas : MeasureTheory.AEStronglyMeasurable
        (fun x ↦ alpha12PQ f g a b x * Φ (Real.pi - 2 * x))
        (MeasureTheory.volume.restrict (Set.Icc ((a + b) / 2) (Real.pi - (a + b) / 2))) :=
      (aestronglyMeasurable_alpha12PQ ha0 hb0 hf hg).mul hΦ_cont.aestronglyMeasurable
    have hB_bound : MeasureTheory.IntegrableOn (fun _ : ℝ ↦
        (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) *
          MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))).toReal *
          max M 0)
        (Set.Icc ((a + b) / 2) (Real.pi - (a + b) / 2)) :=
      MeasureTheory.integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
    refine (MeasureTheory.IntegrableOn.mono_set (hB_bound.mono' hae_meas ?_)
      (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable.congr_ae ?_
    · rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      obtain ⟨hx1, hx2⟩ := hx
      have hhalf : (2 : ℝ) * ((a + b) / 2) = a + b := by ring
      rw [alpha12PQ_def, norm_mul]
      have hnorm_Φ : ‖Φ (Real.pi - 2 * x)‖ ≤ max M 0 := by
        have hle := hM (Real.pi - 2 * x)
          ⟨by linarith [hx2, ha0, hb0, hhalf], by linarith [hx1, ha0, hb0, hhalf]⟩
        rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
        exact hle.trans (le_max_left _ _)
      exact mul_le_mul (norm_integral_corr_le ha0 hb0 ⟨hx1, hx2⟩ hf hg) hnorm_Φ (norm_nonneg _)
        ENNReal.toReal_nonneg
    · exact Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [alpha12PQ_def]
  have hp11s :=
    hpost_ii (potEntry1 P) (potEntry1 Q) hP.memLp_potEntry1 hQ.memLp_potEntry1 _ hsin_cont
  have hp12c :=
    hpost_ii (potEntry1 P) (potEntry2 Q) hP.memLp_potEntry1 hQ.memLp_potEntry2 _ hcos_cont
  have hp22s :=
    hpost_ii (potEntry2 P) (potEntry2 Q) hP.memLp_potEntry2 hQ.memLp_potEntry2 _ hsin_cont
  have hp21c :=
    hpost_ii (potEntry2 P) (potEntry1 Q) hP.memLp_potEntry2 hQ.memLp_potEntry1 _ hcos_cont
  have hp21s :=
    hpost_ii (potEntry2 P) (potEntry1 Q) hP.memLp_potEntry2 hQ.memLp_potEntry1 _ hsin_cont
  have hp22c :=
    hpost_ii (potEntry2 P) (potEntry2 Q) hP.memLp_potEntry2 hQ.memLp_potEntry2 _ hcos_cont
  have hp12s :=
    hpost_ii (potEntry1 P) (potEntry2 Q) hP.memLp_potEntry1 hQ.memLp_potEntry2 _ hsin_cont
  have hp11c :=
    hpost_ii (potEntry1 P) (potEntry1 Q) hP.memLp_potEntry1 hQ.memLp_potEntry1 _ hcos_cont
  refine ⟨?_, ?_⟩
  · rw [hcomp 0]
    have hcongr0 : (∫ t in (a + b)..Real.pi, F t 0) =
        ∫ t in (a + b)..Real.pi,
          (potEntry1 P t * ∫ s in b..(t - a),
            potEntry1 Q s * Complex.sin (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) -
          (potEntry1 P t * ∫ s in b..(t - a),
            potEntry2 Q s * Complex.cos (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) +
          ((potEntry2 P t * ∫ s in b..(t - a),
            potEntry2 Q s * Complex.sin (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) +
          (potEntry2 P t * ∫ s in b..(t - a),
            potEntry1 Q s * Complex.cos (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b)))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le hab.le] at hmem
      have ht_open : t ∈ Set.Ioo (a + b) Real.pi :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ ht (by simp [h]))⟩
      rw [hinner_eq ht_open]
      have hs1 := hinner_split_int (potEntry1 Q) hQ.memLp_potEntry1
        (fun u : ℝ ↦ Complex.sin (lam * u)) hsin_cont t ht_open
      have hs2 := hinner_split_int (potEntry2 Q) hQ.memLp_potEntry2
        (fun u : ℝ ↦ Complex.cos (lam * u)) hcos_cont t ht_open
      have hs3 := hinner_split_int (potEntry2 Q) hQ.memLp_potEntry2
        (fun u : ℝ ↦ Complex.sin (lam * u)) hsin_cont t ht_open
      have hs4 := hinner_split_int (potEntry1 Q) hQ.memLp_potEntry1
        (fun u : ℝ ↦ Complex.cos (lam * u)) hcos_cont t ht_open
      simp only [Matrix.cons_val_zero, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
        ← Complex.ofReal_add, ← Complex.ofReal_sub]
      rw [intervalIntegral.integral_sub hs1 hs2, intervalIntegral.integral_add hs3 hs4]
      ring
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      at h11s h12c h22s h21c
    rw [hcongr0, intervalIntegral.integral_add (h11s.sub h12c) (h22s.add h21c),
      intervalIntegral.integral_sub h11s h12c, intervalIntegral.integral_add h22s h21c]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub]
    rw [iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry1 hQ.memLp_potEntry1 hsin_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry1 hQ.memLp_potEntry2 hcos_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry2 hQ.memLp_potEntry2 hsin_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry2 hQ.memLp_potEntry1 hcos_cont,
      ← intervalIntegral.integral_sub hp11s hp12c,
      ← intervalIntegral.integral_add hp22s hp21c,
      ← intervalIntegral.integral_add (hp11s.sub hp12c) (hp22s.add hp21c)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hnull_x] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hx_open : x ∈ Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2) :=
      ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hx (by simp [h]))⟩
    rw [Set.indicator_of_mem hx_open]
    simp only [alpha12PQ_def]
    set I11 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry1 P t * potEntry1 Q (t - x - (a - b) / 2)
    set I12 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry1 P t * potEntry2 Q (t - x - (a - b) / 2)
    set I22 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry2 P t * potEntry2 Q (t - x - (a - b) / 2)
    set I21 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry2 P t * potEntry1 Q (t - x - (a - b) / 2)
    ring
  · rw [hcomp 1]
    have hcongr1 : (∫ t in (a + b)..Real.pi, F t 1) =
        ∫ t in (a + b)..Real.pi,
          (potEntry2 P t * ∫ s in b..(t - a),
            potEntry1 Q s * Complex.sin (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) -
          (potEntry2 P t * ∫ s in b..(t - a),
            potEntry2 Q s * Complex.cos (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) -
          ((potEntry1 P t * ∫ s in b..(t - a),
            potEntry2 Q s * Complex.sin (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b))) +
          (potEntry1 P t * ∫ s in b..(t - a),
            potEntry1 Q s * Complex.cos (lam * ((Real.pi : ℂ) - 2 * t + 2 * s + a - b)))) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hnull] with t ht hmem
      rw [Set.uIoc_of_le hab.le] at hmem
      have ht_open : t ∈ Set.Ioo (a + b) Real.pi :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ ht (by simp [h]))⟩
      rw [hinner_eq ht_open]
      have hs1 := hinner_split_int (potEntry1 Q) hQ.memLp_potEntry1
        (fun u : ℝ ↦ Complex.sin (lam * u)) hsin_cont t ht_open
      have hs2 := hinner_split_int (potEntry2 Q) hQ.memLp_potEntry2
        (fun u : ℝ ↦ Complex.cos (lam * u)) hcos_cont t ht_open
      have hs3 := hinner_split_int (potEntry2 Q) hQ.memLp_potEntry2
        (fun u : ℝ ↦ Complex.sin (lam * u)) hsin_cont t ht_open
      have hs4 := hinner_split_int (potEntry1 Q) hQ.memLp_potEntry1
        (fun u : ℝ ↦ Complex.cos (lam * u)) hcos_cont t ht_open
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← Complex.ofReal_ofNat,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_sub]
      rw [show (∫ s in b..(t - a),
            potEntry1 Q s * Complex.sin (lam * ↑(Real.pi - 2 * t + 2 * s + a - b)) -
              potEntry2 Q s * Complex.cos (lam * ↑(Real.pi - 2 * t + 2 * s + a - b))) =
          (∫ s in b..(t - a),
            potEntry1 Q s * Complex.sin (lam * ↑(Real.pi - 2 * t + 2 * s + a - b))) -
          (∫ s in b..(t - a),
            potEntry2 Q s * Complex.cos (lam * ↑(Real.pi - 2 * t + 2 * s + a - b))) from
          intervalIntegral.integral_sub hs1 hs2,
        intervalIntegral.integral_add hs3 hs4]
      ring
    simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
      at h21s h22c h12s h11c
    rw [hcongr1, intervalIntegral.integral_sub (h21s.sub h22c) (h12s.add h11c),
      intervalIntegral.integral_sub h21s h22c, intervalIntegral.integral_add h12s h11c]
    simp only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← Complex.ofReal_sub]
    rw [iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry2 hQ.memLp_potEntry1 hsin_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry2 hQ.memLp_potEntry2 hcos_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry1 hQ.memLp_potEntry2 hsin_cont,
      iterated_corr_integral_eq ha0 hb0 hab hP.memLp_potEntry1 hQ.memLp_potEntry1 hcos_cont,
      ← intervalIntegral.integral_sub hp21s hp22c,
      ← intervalIntegral.integral_add hp12s hp11c,
      ← intervalIntegral.integral_sub (hp21s.sub hp22c) (hp12s.add hp11c)]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hnull_x] with x hx hmem
    rw [Set.uIoc_of_le (by linarith)] at hmem
    have hx_open : x ∈ Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2) :=
      ⟨hmem.1, lt_of_le_of_ne hmem.2 (fun h ↦ hx (by simp [h]))⟩
    rw [Set.indicator_of_mem hx_open]
    simp only [alpha12PQ_def]
    set I21 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry2 P t * potEntry1 Q (t - x - (a - b) / 2)
    set I22 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry2 P t * potEntry2 Q (t - x - (a - b) / 2)
    set I12 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry1 P t * potEntry2 Q (t - x - (a - b) / 2)
    set I11 := ∫ t in (x + (a + b) / 2)..Real.pi,
      potEntry1 P t * potEntry1 Q (t - x - (a - b) / 2)
    ring

/-- Extending the integration interval of an open-interval indicator
`(Set.Ioo c (π - c)).indicator h` from $[c, \pi - c]$ to $[b, \pi - b]$ for $b \le c$. -/
theorem integral_Icc_sub_eq_integral_Icc {b c : ℝ} (hbc : b ≤ c) (h : ℝ → ℂ) :
    (∫ x in c..(Real.pi - c), (Set.Ioo c (Real.pi - c)).indicator h x) =
      ∫ x in b..(Real.pi - b), (Set.Ioo c (Real.pi - c)).indicator h x := by
  by_cases hc : c ≤ Real.pi - c
  · have hb_le : b ≤ Real.pi - b := by linarith
    rw [intervalIntegral.integral_of_le hc, intervalIntegral.integral_of_le hb_le]
    have hae1 : (Set.Ioo c (Real.pi - c)).indicator h =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc c (Real.pi - c))] h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hnull : ({c, Real.pi - c} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      filter_upwards [hnull] with x hx hmem
      have hxo : x ∈ Set.Ioo c (Real.pi - c) :=
        ⟨hmem.1, lt_of_le_of_ne hmem.2 fun h ↦ hx (by simp [h])⟩
      exact Set.indicator_of_mem hxo h
    have hae2 : (Set.Ioo c (Real.pi - c)).indicator h =ᵐ[
        MeasureTheory.volume.restrict (Set.Ioc b (Real.pi - b))]
        (Set.Ioc c (Real.pi - c)).indicator h := by
      rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      have hnull : ({c, Real.pi - c} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
        MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
      filter_upwards [hnull] with x hx _
      by_cases hxo : x ∈ Set.Ioo c (Real.pi - c)
      · rw [Set.indicator_of_mem hxo, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hxo)]
      · have hxoc : x ∉ Set.Ioc c (Real.pi - c) := by
          intro hoc; apply hxo
          exact ⟨hoc.1, lt_of_le_of_ne hoc.2 fun h ↦ hx (by simp [h])⟩
        rw [Set.indicator_of_notMem hxo, Set.indicator_of_notMem hxoc]
    rw [MeasureTheory.integral_congr_ae hae1, MeasureTheory.integral_congr_ae hae2,
      MeasureTheory.integral_indicator measurableSet_Ioc,
      MeasureTheory.Measure.restrict_restrict_of_subset
        (Set.Ioc_subset_Ioc hbc (by linarith))]
  · push Not at hc
    have hemp : Set.Ioo c (Real.pi - c) = ∅ := Set.Ioo_eq_empty_of_le hc.le
    simp [hemp]

/-! ### 2. Kernel $L^2([0, \pi])$ Regularity -/

/-- Shifted $L^2([0, \pi])$ potential entry restricted by indicator to $(a/2, \pi - a/2)$ belongs
to $L^2([0, \pi])$. -/
theorem memLp_potEntry_shift_Ioo {a : ℝ} (ha0 : 0 ≤ a)
    {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    MeasureTheory.MemLp
      ((Set.Ioo (a / 2) (Real.pi - a / 2)).indicator (fun y ↦ f (y + a / 2)))
      2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hmp : MeasureTheory.MeasurePreserving
      (fun y : ℝ ↦ y + a / 2) MeasureTheory.volume MeasureTheory.volume :=
    MeasureTheory.measurePreserving_add_right MeasureTheory.volume _
  have hmaps : Set.MapsTo (fun y : ℝ ↦ y + a / 2)
      (Set.Ioo (a / 2) (Real.pi - a / 2)) (Set.Icc 0 Real.pi) :=
    fun y hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hshift : MeasureTheory.MemLp (fun y ↦ f (y + a / 2)) 2
      ((MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)).restrict
        (Set.Ioo (a / 2) (Real.pi - a / 2))) := by
    have heq : (fun y ↦ f (y + a / 2)) = f ∘ fun y ↦ y + a / 2 := rfl
    rw [heq, MeasureTheory.Measure.restrict_restrict_of_subset
      (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))]
    exact (hf.comp_measurePreserving (hmp.restrict_preimage_emb
      (Homeomorph.addRight _).measurableEmbedding (Set.Icc 0 Real.pi))).mono_measure
      (MeasureTheory.Measure.restrict_mono (fun y hy ↦ hmaps hy) le_rfl)
  exact (MeasureTheory.memLp_indicator_iff_restrict
    (measurableSet_Ioo : MeasurableSet (Set.Ioo (a / 2) (Real.pi - a / 2))).nullMeasurableSet).mpr
    hshift

/-- The correlation kernel `alpha12PQ f g a b` restricted by indicator to
$((a+b)/2, \pi - (a+b)/2)$ belongs to $L^2([0, \pi])$. -/
theorem memLp_alpha12PQ_Ioo {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (hg : MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    MeasureTheory.MemLp
      ((Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)).indicator (alpha12PQ f g a b))
      2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  let B : ℝ := (MeasureTheory.eLpNorm f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) *
    MeasureTheory.eLpNorm g 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))).toReal
  have hmeas : MeasureTheory.AEStronglyMeasurable
      ((Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)).indicator (alpha12PQ f g a b))
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
    rw [aestronglyMeasurable_indicator_iff
      (measurableSet_Ioo : MeasurableSet (Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2))),
      MeasureTheory.Measure.restrict_restrict_of_subset
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))]
    exact (aestronglyMeasurable_alpha12PQ ha hb hf hg).mono_measure
      (MeasureTheory.Measure.restrict_mono Set.Ioo_subset_Icc_self le_rfl)
  refine MeasureTheory.MemLp.of_bound hmeas B ?_
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
  refine Filter.Eventually.of_forall fun x _ ↦ ?_
  by_cases hxm : x ∈ Set.Ioo ((a + b) / 2) (Real.pi - (a + b) / 2)
  · rw [Set.indicator_of_mem hxm, alpha12PQ_def]
    exact norm_integral_corr_le ha hb (Set.Ioo_subset_Icc_self hxm) hf hg
  · rw [Set.indicator_of_notMem hxm, norm_zero]
    positivity

/-- The first-delay kernel component `kernelK1 P a₁ m` belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelK1 {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ : ℝ}
    (ha₁0 : 0 ≤ a₁) (hP : IsDiracPotential a₁ P) (m : Fin 2) :
    MeasureTheory.MemLp (kernelK1 P a₁ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hp1 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry1).const_mul (paritySign m)
  have ha12 := (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry1 hP.memLp_potEntry2).sub
    (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry2 hP.memLp_potEntry1)
  convert hp1.sub ha12 using 2
  ext x; have h1 : (a₁ + a₁) / 2 = a₁ := by ring
  simp only [kernelK1_def, Pi.sub_apply, h1]
  by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁)
  · have hx' : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', alpha12PQ_def, alpha1_def]
  · by_cases hx' : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) <;>
      simp [Set.indicator_of_notMem hx, hx']

/-- The second-delay kernel component `kernelK2 Q a₂` belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelK2 {Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₂ : ℝ}
    (ha₂0 : 0 ≤ a₂) (hQ : IsDiracPotential a₂ Q) :
    MeasureTheory.MemLp (kernelK2 Q a₂) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hq1 := memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry1
  have ha12 := (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry1 hQ.memLp_potEntry2).sub
    (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry2 hQ.memLp_potEntry1)
  convert hq1.sub ha12 using 2
  ext x; have h1 : (a₂ + a₂) / 2 = a₂ := by ring
  simp only [kernelK2_def, Pi.sub_apply, h1]
  by_cases hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)
  · have hx' : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', alpha12PQ_def, alpha2_def]
  · by_cases hx' : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) <;>
      simp [Set.indicator_of_notMem hx, hx']

/-- The mixed-delay kernel component `kernelK12 P Q a₁ a₂ m` belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelK12 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelK12 P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have h := ((memLp_alpha12PQ_Ioo ha₁0 ha₂0 hP.memLp_potEntry2 hQ.memLp_potEntry1).const_mul
    (paritySign m)).sub
    ((memLp_alpha12PQ_Ioo ha₁0 ha₂0 hP.memLp_potEntry1 hQ.memLp_potEntry2).const_mul (paritySign m))
  convert h using 2; ext x; simp [kernelK12_def, Set.indicator_sub, Set.indicator_const_mul]

/-- The swapped mixed-delay kernel component `kernelK21 P Q a₁ a₂ m` belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelK21 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelK21 P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have h := ((memLp_alpha12PQ_Ioo ha₂0 ha₁0 hQ.memLp_potEntry2 hP.memLp_potEntry1).const_mul
    (paritySign m)).sub
    ((memLp_alpha12PQ_Ioo ha₂0 ha₁0 hQ.memLp_potEntry1 hP.memLp_potEntry2).const_mul (paritySign m))
  convert h using 2; ext x
  simp only [kernelK21_def, Pi.sub_apply, alpha12QP_eq_alpha12PQ_swap, add_comm a₁ a₂,
    Set.indicator_sub, Set.indicator_const_mul]

/-- When $0 \le a_1, a_2$ and $P, Q$ are Dirac potentials, the characteristic kernel
$K^m(x)$ belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelK {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelK P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hsum : kernelK P Q a₁ a₂ m =
      fun x ↦ ((kernelK1 P a₁ m x + kernelK2 Q a₂ x) + kernelK12 P Q a₁ a₂ m x) +
        kernelK21 P Q a₁ a₂ m x := by ext x; simp [kernelK_def]
  rw [hsum]
  exact (((memLp_kernelK1 ha₁0 hP m).add (memLp_kernelK2 ha₂0 hQ)).add
    (memLp_kernelK12 ha₁0 ha₂0 hP hQ m)).add (memLp_kernelK21 ha₁0 ha₂0 hP hQ m)

/-- The complementary first-delay kernel component `kernelG1 P a₁ m` belongs to
$L^2([0, \pi])$. -/
theorem memLp_kernelG1 {P : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ : ℝ}
    (ha₁0 : 0 ≤ a₁) (hP : IsDiracPotential a₁ P) (m : Fin 2) :
    MeasureTheory.MemLp (kernelG1 P a₁ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hp2 := (memLp_potEntry_shift_Ioo ha₁0 hP.memLp_potEntry2).const_mul (paritySign m)
  have ha12 := (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry1 hP.memLp_potEntry1).add
    (memLp_alpha12PQ_Ioo ha₁0 ha₁0 hP.memLp_potEntry2 hP.memLp_potEntry2)
  convert hp2.sub ha12 using 2
  ext x; have h1 : (a₁ + a₁) / 2 = a₁ := by ring
  simp only [kernelG1_def, Pi.sub_apply, h1]
  by_cases hx : x ∈ Set.Ioo a₁ (Real.pi - a₁)
  · have hx' : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', alpha12PQ_def, alpha1_def]
  · by_cases hx' : x ∈ Set.Ioo (a₁ / 2) (Real.pi - a₁ / 2) <;>
      simp [Set.indicator_of_notMem hx, hx']

/-- The complementary second-delay kernel component `kernelG2 Q a₂` belongs to
$L^2([0, \pi])$. -/
theorem memLp_kernelG2 {Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₂ : ℝ}
    (ha₂0 : 0 ≤ a₂) (hQ : IsDiracPotential a₂ Q) :
    MeasureTheory.MemLp (kernelG2 Q a₂) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have hq2 := memLp_potEntry_shift_Ioo ha₂0 hQ.memLp_potEntry2
  have ha12 := (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry1 hQ.memLp_potEntry1).add
    (memLp_alpha12PQ_Ioo ha₂0 ha₂0 hQ.memLp_potEntry2 hQ.memLp_potEntry2)
  convert hq2.sub ha12 using 2
  ext x; have h1 : (a₂ + a₂) / 2 = a₂ := by ring
  simp only [kernelG2_def, Pi.sub_apply, h1]
  by_cases hx : x ∈ Set.Ioo a₂ (Real.pi - a₂)
  · have hx' : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [Set.indicator_of_mem hx, Set.indicator_of_mem hx', alpha12PQ_def, alpha2_def]
  · by_cases hx' : x ∈ Set.Ioo (a₂ / 2) (Real.pi - a₂ / 2) <;>
      simp [Set.indicator_of_notMem hx, hx']

/-- The complementary mixed-delay kernel component `kernelG12 P Q a₁ a₂ m` belongs to
$L^2([0, \pi])$. -/
theorem memLp_kernelG12 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelG12 P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have h := ((memLp_alpha12PQ_Ioo ha₁0 ha₂0 hP.memLp_potEntry1 hQ.memLp_potEntry1).const_mul
    (-paritySign m)).sub
    ((memLp_alpha12PQ_Ioo ha₁0 ha₂0 hP.memLp_potEntry2 hQ.memLp_potEntry2).const_mul (paritySign m))
  convert h using 2; ext x
  simp only [kernelG12_def, Pi.sub_apply, Set.indicator_sub, Set.indicator_const_mul]

/-- The complementary swapped mixed-delay kernel component `kernelG21 P Q a₁ a₂ m` belongs to
$L^2([0, \pi])$. -/
theorem memLp_kernelG21 {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelG21 P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  have h := ((memLp_alpha12PQ_Ioo ha₂0 ha₁0 hQ.memLp_potEntry1 hP.memLp_potEntry1).const_mul
    (-paritySign m)).sub
    ((memLp_alpha12PQ_Ioo ha₂0 ha₁0 hQ.memLp_potEntry2 hP.memLp_potEntry2).const_mul (paritySign m))
  convert h using 2; ext x
  simp only [kernelG21_def, Pi.sub_apply, alpha12QP_eq_alpha12PQ_swap, add_comm a₁ a₂,
    Set.indicator_sub, Set.indicator_const_mul]

/-- When $0 \le a_1, a_2$ and $P, Q$ are Dirac potentials, the complementary characteristic
kernel $G^m(x)$ belongs to $L^2([0, \pi])$. -/
theorem memLp_kernelG {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.MemLp (kernelG P Q a₁ a₂ m) 2
      (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) := by
  convert (((memLp_kernelG1 ha₁0 hP m).add (memLp_kernelG2 ha₂0 hQ)).add
    (memLp_kernelG12 ha₁0 ha₂0 hP hQ m)).add (memLp_kernelG21 ha₁0 ha₂0 hP hQ m) using 2
  ext x; exact kernelG_def P Q a₁ a₂ m x

/-- The characteristic kernel $K^m(x)$ is Bochner-integrable on $[0, \pi]$. -/
theorem integrableOn_kernelK {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.IntegrableOn (kernelK P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  (memLp_kernelK ha₁0 ha₂0 hP hQ m).integrable one_le_two

/-- The complementary characteristic kernel $G^m(x)$ is Bochner-integrable on $[0, \pi]$. -/
theorem integrableOn_kernelG {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₂0 : 0 ≤ a₂)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m : Fin 2) :
    MeasureTheory.IntegrableOn (kernelG P Q a₁ a₂ m) (Set.Icc 0 Real.pi) :=
  have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  (memLp_kernelG ha₁0 ha₂0 hP hQ m).integrable one_le_two

end Papers.arxiv_2308_08439
