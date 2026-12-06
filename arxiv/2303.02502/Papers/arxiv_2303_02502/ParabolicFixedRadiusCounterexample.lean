module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502v1, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2303_02502.ParabolicViscPassage

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fixed-Radius Counterexample for the Parabolic Finite-Difference Scheme

Formalizes the fixed-radius (`r = 1 / 4`, `d = 1`, `p = 3`, `s = 1 / 2`, `a = 1`, `T = 1`)
counterexample showing that Theorem 2.8 fails if `h_k, \tau_k \to 0^+` without `r_k \to 0^+`.

## Main declarations
* `not_parabolic_convergence_fixed_radius`.

## Source correspondence
* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  Theorem 2.8 (lines 562–570).

## Formalization notes
* **Missing `r \to 0^+` hypothesis in Theorem 2.8**: When `r = 1 / 4` is held fixed while
  `h_k, \tau_k \to 0^+`, the scheme converges to a solution driven by `\mathcal{M}_{1/4}^{s,p}`
  rather than `-(-\Delta)_p^s` (`not_parabolic_convergence_fixed_radius`).
-/

public section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 4: Fixed-Radius Counterexample (`r = 1 / 4`) -/

section FixedRadiusCounterexample

private def fixedRadInit (x : EuclideanSpace ℝ (Fin 1)) : ℝ := unitBump 1 ((32 : ℝ) • x)

private def fixedRadForcing (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  -asympExpFracPLap (1 / 2) 3 fixedRadInit (1 / 4) x

private lemma norm_fin1_eq_abs (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

private lemma fixedRadInit_bounds :
    (∀ x, 0 ≤ fixedRadInit x) ∧ (∀ x, fixedRadInit x ≤ 1) ∧ fixedRadInit 0 = 1 ∧
      (∀ x, 1 / 32 ≤ ‖x‖ → fixedRadInit x = 0) ∧ ContDiff ℝ (⊤ : ℕ∞) fixedRadInit := by
  refine ⟨fun _ ↦ (unitBump 1).nonneg, fun _ ↦ (unitBump 1).le_one, ?_, fun x hx ↦ ?_, ?_⟩
  · dsimp [fixedRadInit]; rw [smul_zero]
    exact (unitBump 1).one_of_mem_closedBall (mem_closedBall_self (unitBump 1).rIn_pos.le)
  · dsimp [fixedRadInit]; apply (unitBump 1).zero_of_le_dist
    rw [unitBump_def, dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  · exact (unitBump 1).contDiff.comp (contDiff_id.const_smul (32 : ℝ))

private lemma fixedRadInit_isBoundedContDiffOn {k : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 1))}
    (hΩ : Bornology.IsBounded Ω) : IsBoundedContDiffOn k Ω fixedRadInit :=
  ContDiff.isBoundedContDiffOn_of_isBounded
    (ContDiff.of_le fixedRadInit_bounds.2.2.2.2 (by simp : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) hΩ

private lemma exists_lipschitz_fixedRadInit :
    ∃ L₀ : ℝ≥0, 0 < (L₀ : ℝ) ∧ LipschitzWith L₀ fixedRadInit ∧
      IsBoundedHolderData 1 fixedRadInit := by
  obtain ⟨hnn, hle1, _, hzero, _⟩ := fixedRadInit_bounds
  have hcd1 : IsBoundedContDiffOn 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) fixedRadInit :=
    fixedRadInit_isBoundedContDiffOn Metric.isBounded_ball
  let M1 := iteratedFDerivSupNorm 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2) fixedRadInit
  let L_real := max 2 M1
  have hL_pos : 0 < L_real := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  let L₀ : ℝ≥0 := L_real.toNNReal
  have hL_coe : (L₀ : ℝ) = L_real := Real.coe_toNNReal L_real hL_pos.le
  have hseg_le {x y : EuclideanSpace ℝ (Fin 1)} (hx : ‖x‖ < 2) (hy : ‖y‖ < 2) :
      |fixedRadInit x - fixedRadInit y| ≤ L_real * ‖x - y‖ := by
    have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fixedRadInit)
      (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 2)
      (fun z hz ↦ (hcd1.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
        (by norm_num))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one]
        exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hcd1 le_rfl hz)
      (convex_ball 0 2) (mem_ball_zero_iff.mpr hy) (mem_ball_zero_iff.mpr hx)
    rw [Real.norm_eq_abs] at hseg
    exact hseg.trans (mul_le_mul_of_nonneg_right (le_max_right 2 M1) (norm_nonneg _))
  have hlip : LipschitzWith L₀ fixedRadInit := by
    rw [lipschitzWith_iff_dist_le_mul, hL_coe]
    intro x y; rw [Real.dist_eq, dist_eq_norm]
    by_cases hxy : 1 ≤ ‖x - y‖
    · exact ((abs_sub _ _).trans (by
        rw [abs_of_nonneg (hnn x), abs_of_nonneg (hnn y)]; linarith [hle1 x, hle1 y])).trans
        ((le_max_left 2 M1).trans (le_mul_of_one_le_right hL_pos.le hxy))
    · push Not at hxy
      by_cases hx_in : ‖x‖ < 1 / 2
      · have htri : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := by
          simpa only [add_sub_cancel] using norm_add_le x (y - x)
        rw [norm_sub_rev] at htri; exact hseg_le (by linarith) (by linarith)
      · by_cases hy_in : ‖y‖ < 1 / 2
        · have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by
            simpa only [add_sub_cancel] using norm_add_le y (x - y)
          exact hseg_le (by linarith) (by linarith)
        · rw [hzero x (by linarith), hzero y (by linarith), sub_self, abs_zero]
          exact mul_nonneg hL_pos.le (norm_nonneg _)
  have hbh : IsBoundedHolderData 1 fixedRadInit :=
    isBoundedHolderData_iff.mpr ⟨⟨1, by
        rintro _ ⟨x, _, rfl⟩
        change |fixedRadInit x| ≤ 1; rw [abs_of_nonneg (hnn x)]; exact hle1 x⟩,
      L₀, by rwa [Real.toNNReal_one, holderWith_one]⟩
  exact ⟨L₀, hL_coe ▸ hL_pos, hlip, hbh⟩

private lemma pLaplaceVec_three_diff_le {φ : EuclideanSpace ℝ (Fin 1) → ℝ} {L : ℝ}
    (hbd : ∀ x, |φ x| ≤ 1) (hlip : ∀ x z, |φ x - φ z| ≤ L * ‖x - z‖) :
    (∀ x y, |pLaplaceVec 3 (φ (x + y) - φ x)| ≤ 4) ∧
      (∀ x y₁ y₂, |pLaplaceVec 3 (φ (x + y₁) - φ x) - pLaplaceVec 3 (φ (x + y₂) - φ x)| ≤
        4 * L * ‖y₁ - y₂‖) ∧
      (∀ x₁ x₂ y, |pLaplaceVec 3 (φ (x₁ + y) - φ x₁) - pLaplaceVec 3 (φ (x₂ + y) - φ x₂)| ≤
        8 * L * ‖x₁ - x₂‖) := by
  have hd2 (x z : EuclideanSpace ℝ (Fin 1)) : |φ x - φ z| ≤ 2 :=
    (abs_sub _ _).trans (by linarith [hbd x, hbd z])
  have hp3 (a b : ℝ) (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
      |pLaplaceVec 3 a - pLaplaceVec 3 b| ≤ 4 * |a - b| := by
    have h1 := abs_pLaplaceVec_sub_le_of_two_le (by norm_num : (2 : ℝ) ≤ 3) a b
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [max_le ha hb]) (abs_nonneg _))
  refine ⟨fun x y ↦ ?_, fun x y₁ y₂ ↦ ?_, fun x₁ x₂ y ↦ ?_⟩
  · rw [← Real.norm_eq_abs, norm_pLaplaceVec (by norm_num), Real.norm_eq_abs,
      show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    nlinarith [hd2 (x + y) x, abs_nonneg (φ (x + y) - φ x)]
  · refine (hp3 _ _ (hd2 _ _) (hd2 _ _)).trans ?_
    rw [show (φ (x + y₁) - φ x) - (φ (x + y₂) - φ x) = φ (x + y₁) - φ (x + y₂) by ring]
    have hl := hlip (x + y₁) (x + y₂)
    rw [show (x + y₁) - (x + y₂) = y₁ - y₂ by abel] at hl; linarith
  · refine (hp3 _ _ (hd2 _ _) (hd2 _ _)).trans ?_
    rw [show (φ (x₁ + y) - φ x₁) - (φ (x₂ + y) - φ x₂) =
        (φ (x₁ + y) - φ (x₂ + y)) - (φ x₁ - φ x₂) by ring]
    have hl1 := hlip (x₁ + y) (x₂ + y)
    rw [show (x₁ + y) - (x₂ + y) = x₁ - x₂ by abel] at hl1
    linarith [(abs_sub (φ (x₁ + y) - φ (x₂ + y)) (φ x₁ - φ x₂)).trans (add_le_add hl1 (hlip x₁ x₂))]

private lemma integrableOn_inv_norm_five_halves {ρ : ℝ} (hρ : 0 < ρ) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹)
      (Metric.closedBall 0 ρ)ᶜ volume := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; norm_num)
  have h1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ‖y‖ ^ (-((1 : ℝ) + (1 / 2) * 3))) (Metric.closedBall 0 ρ)ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (mu := volume) hρ).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num)
  exact h1.congr_fun (fun y _ ↦ Real.rpow_neg (norm_nonneg y) _)
    isClosed_closedBall.measurableSet.compl

private lemma isBoundedHolderData_fixedRadForcing : IsBoundedHolderData 1 fixedRadForcing := by
  obtain ⟨hnn, hle1, _, _, hcd⟩ := fixedRadInit_bounds
  obtain ⟨L₀, hL₀_pos, hlip₀, _⟩ := exists_lipschitz_fixedRadInit
  obtain ⟨hJ_bd, _, hJ_lip_x⟩ := pLaplaceVec_three_diff_le
    (fun x ↦ by rw [abs_of_nonneg (hnn x)]; exact hle1 x)
    (fun x z ↦ by simpa [Real.dist_eq, dist_eq_norm] using hlip₀.dist_le_mul x z)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)
  let c_in : ℝ := (3 + (1 : ℝ)) / (3 * (1 - 1 / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) + (1 / 2) * 3))
  have hc_in_nn : 0 ≤ c_in := by dsimp [c_in]; positivity
  have hB_fin : (volume : Measure (EuclideanSpace ℝ (Fin 1))) B ≠ ⊤ := measure_ball_lt_top.ne
  have hrpow_compl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹) Bᶜ volume :=
    (integrableOn_inv_norm_five_halves (by norm_num : (0 : ℝ) < 1 / 8)).mono_set fun y hy ↦ by
      simp only [B, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le]
        at hy ⊢; linarith
  have hint_in (x : EuclideanSpace ℝ (Fin 1)) :
      IntegrableOn (fun y ↦ pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x)) B volume :=
    (((continuous_pLaplaceVec (by norm_num)).comp
      ((hcd.continuous.comp (continuous_const.add continuous_id)).sub
        continuous_const)).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hint_out (x : EuclideanSpace ℝ (Fin 1)) :
      IntegrableOn (fun y ↦ pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) Bᶜ volume := by
    refine (hrpow_compl.const_mul 4).mono'
      ((((continuous_pLaplaceVec (by norm_num)).comp
        ((hcd.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const)).measurable.div
          (measurable_norm.pow_const _)).aestronglyMeasurable.restrict)
      (ae_of_all _ fun y ↦ ?_)
    rw [div_eq_mul_inv, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
    exact mul_le_mul_of_nonneg_right (hJ_bd x y)
      (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
  let I_out := ∫ y in Bᶜ, (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹
  have hI_out_nn : 0 ≤ I_out := setIntegral_nonneg isOpen_ball.measurableSet.compl fun y _ ↦
    inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)
  let M_f := c_in * (4 * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B) + 4 * I_out
  let K_f := c_in * (8 * (L₀ : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B) +
    8 * (L₀ : ℝ) * I_out
  have hKf_nn : 0 ≤ K_f := by dsimp [K_f]; positivity
  have hbdd : BddAbove ((fun x ↦ |fixedRadForcing x|) '' Set.univ) := by
    refine ⟨M_f, ?_⟩; rintro _ ⟨x, _, rfl⟩; change |fixedRadForcing x| ≤ M_f
    dsimp only [fixedRadForcing]
    rw [abs_neg, asympExpFracPLap_def, finrank_euclideanSpace_fin, Nat.cast_one]
    change |c_in * (∫ y in B, pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x)) +
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)| ≤ M_f
    have h1 : |∫ y in B, pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x)| ≤
        4 * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B := by
      refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      rw [show (4 : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B =
        ∫ _ in B, (4 : ℝ) by rw [setIntegral_const, smul_eq_mul, mul_comm]]
      exact setIntegral_mono_on (hint_in x).norm (integrableOn_const hB_fin)
        isOpen_ball.measurableSet fun y _ ↦ hJ_bd x y
    have h2 : |∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x) /
          ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)| ≤ 4 * I_out := by
      refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      dsimp [I_out]; rw [← integral_const_mul]
      refine setIntegral_mono_on (hint_out x).norm (hrpow_compl.const_mul 4)
        isOpen_ball.measurableSet.compl fun y _ ↦ ?_
      rw [div_eq_mul_inv, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
      exact mul_le_mul_of_nonneg_right (hJ_bd x y)
        (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
    exact (abs_add_le _ _).trans (add_le_add
      (by rw [abs_mul, abs_of_nonneg hc_in_nn]; exact mul_le_mul_of_nonneg_left h1 hc_in_nn) h2)
  refine isBoundedHolderData_iff.mpr ⟨hbdd, K_f.toNNReal, ?_⟩
  rw [Real.toNNReal_one, holderWith_one, lipschitzWith_iff_dist_le_mul,
    Real.coe_toNNReal K_f hKf_nn]
  intro x₁ x₂; rw [Real.dist_eq, dist_eq_norm]; dsimp only [fixedRadForcing]
  rw [neg_sub_neg, abs_sub_comm, asympExpFracPLap_def, asympExpFracPLap_def,
    finrank_euclideanSpace_fin, Nat.cast_one]
  change |(c_in * (∫ y in B, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁)) +
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) -
    (c_in * (∫ y in B, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂)) +
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))| ≤ K_f * ‖x₁ - x₂‖
  rw [show (c_in * (∫ y in B, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁)) +
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) -
    (c_in * (∫ y in B, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂)) +
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) =
    c_in * ((∫ y in B, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁)) -
      ∫ y in B, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂)) +
    ((∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) -
      ∫ y in Bᶜ, pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂) /
        ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3)) by ring,
    ← integral_sub (hint_in x₁) (hint_in x₂), ← integral_sub (hint_out x₁) (hint_out x₂)]
  have h1 : |∫ y in B, (pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁) -
        pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂))| ≤
      8 * (L₀ : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B * ‖x₁ - x₂‖ := by
    refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    rw [show 8 * (L₀ : ℝ) * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B * ‖x₁ - x₂‖ =
      ∫ _ in B, (8 * (L₀ : ℝ) * ‖x₁ - x₂‖) by rw [setIntegral_const, smul_eq_mul]; ring]
    exact setIntegral_mono_on ((hint_in x₁).sub (hint_in x₂)).norm (integrableOn_const hB_fin)
      isOpen_ball.measurableSet fun y _ ↦ hJ_lip_x x₁ x₂ y
  have h2 : |∫ y in Bᶜ, (pLaplaceVec 3 (fixedRadInit (x₁ + y) - fixedRadInit x₁) /
          ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3) -
        pLaplaceVec 3 (fixedRadInit (x₂ + y) - fixedRadInit x₂) /
          ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))| ≤ 8 * (L₀ : ℝ) * I_out * ‖x₁ - x₂‖ := by
    refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans ?_
    dsimp [I_out]
    rw [show 8 * (L₀ : ℝ) * (∫ y in Bᶜ, (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹) * ‖x₁ - x₂‖ =
      ∫ y in Bᶜ, (8 * (L₀ : ℝ) * ‖x₁ - x₂‖) * (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹ by
      rw [integral_const_mul]; ring]
    refine setIntegral_mono_on ((hint_out x₁).sub (hint_out x₂)).norm
      (hrpow_compl.const_mul (8 * (L₀ : ℝ) * ‖x₁ - x₂‖))
      isOpen_ball.measurableSet.compl fun y _ ↦ ?_
    rw [← sub_div, div_eq_mul_inv, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
    exact mul_le_mul_of_nonneg_right (hJ_lip_x x₁ x₂ y)
      (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hc_in_nn]
  have hm := mul_le_mul_of_nonneg_left h1 hc_in_nn
  dsimp [K_f]; linarith

private def fixedRadIndex (h : ℝ) (y : EuclideanSpace ℝ (Fin 1)) : Fin 1 → ℤ :=
  fun i ↦ ⌊y i / h + 1 / 2⌋

private lemma mem_gridCube_fixedRadIndex {h : ℝ} (hh : 0 < h) (y : EuclideanSpace ℝ (Fin 1)) :
    y ∈ gridCube h (fixedRadIndex h y) := mem_gridCube_iff.mpr fun i ↦ by
  dsimp only [fixedRadIndex]
  have hm1 := mul_le_mul_of_nonneg_left (Int.floor_le (y i / h + 1 / 2)) hh.le
  have hm2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (y i / h + 1 / 2)) hh
  have heq : h * (y i / h + 1 / 2) = y i + h / 2 := by field_simp [hh.ne']
  constructor <;> linarith

private lemma fixedRadIndex_eq_of_mem_gridCube {h : ℝ} (hh : 0 < h) {α : Fin 1 → ℤ}
    {y : EuclideanSpace ℝ (Fin 1)} (hy : y ∈ gridCube h α) : fixedRadIndex h y = α :=
  (pairwise_disjoint_gridCube hh).eq
    (Set.not_disjoint_iff.mpr ⟨y, mem_gridCube_fixedRadIndex hh y, hy⟩)

private lemma exists_fixed_radius_quadrature_bound :
    ∃ C_quad > (0 : ℝ), ∀ h ∈ Set.Ioo (0 : ℝ) (1 / 16), ∀ x : EuclideanSpace ℝ (Fin 1),
      |discreteNonlocalOp (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h fixedRadInit x +
        fixedRadForcing x| ≤ C_quad * h := by
  classical
  obtain ⟨hnn, hle1, _, _, hcd⟩ := fixedRadInit_bounds
  obtain ⟨L₀, hL₀_pos, hlip₀, _⟩ := exists_lipschitz_fixedRadInit
  obtain ⟨hJ_bd, hJ_lip_y, _⟩ := pLaplaceVec_three_diff_le
    (fun x ↦ by rw [abs_of_nonneg (hnn x)]; exact hle1 x)
    (fun x z ↦ by simpa [Real.dist_eq, dist_eq_norm] using hlip₀.dist_le_mul x z)
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)
  let c_in : ℝ := (3 + (1 : ℝ)) / (3 * (1 - 1 / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) + (1 / 2) * 3))
  have hc_in_pos : 0 < c_in := by dsimp [c_in]; positivity
  let K_ker : ℝ := c_in + (1 / 8 : ℝ) ^ (-((1 : ℝ) + (1 / 2) * 3))
  have hK_ker_pos : 0 < K_ker := by dsimp [K_ker]; positivity
  have hrpow_compl := integrableOn_inv_norm_five_halves (by norm_num : (0 : ℝ) < 1 / 16)
  let I_tail := ∫ y in (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / 16))ᶜ,
    (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹
  have hI_tail_nn : 0 ≤ I_tail := setIntegral_nonneg isClosed_closedBall.measurableSet.compl
    fun y _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)
  let V₁ : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1)
  have hV₁_nn : 0 ≤ V₁ := measureReal_nonneg
  let C_quad : ℝ := 2 * (L₀ : ℝ) * (K_ker * V₁ + I_tail) + 16 * K_ker * V₁ + 1
  refine ⟨C_quad, by dsimp [C_quad]; positivity, fun h hh x ↦ ?_⟩
  let g (y : EuclideanSpace ℝ (Fin 1)) := pLaplaceVec 3 (fixedRadInit (x + y) - fixedRadInit x)
  have hg0 : g 0 = 0 := by dsimp [g]; rw [add_zero, sub_self, pLaplaceVec_zero]
  let W_cont (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    if y ∈ B then c_in else (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹
  let W_disc (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    if ‖gridPoint h (fixedRadIndex h y)‖ < 1 / 4 then c_in else (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹
  let F_disc (y : EuclideanSpace ℝ (Fin 1)) : ℝ := g (gridPoint h (fixedRadIndex h y)) * W_disc y
  have hy_half (y : EuclideanSpace ℝ (Fin 1)) : ‖y - gridPoint h (fixedRadIndex h y)‖ ≤ h / 2 := by
    have h1 := norm_sub_gridPoint_le_of_mem_gridCube (mem_gridCube_fixedRadIndex hh.1 y)
    rw [Nat.cast_one, Real.sqrt_one] at h1; linarith
  have hg_cont : Continuous g :=
    (continuous_pLaplaceVec (by norm_num)).comp
      ((hcd.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hint_gB : IntegrableOn g B volume :=
    (hg_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hrpow_Bcompl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹) Bᶜ volume :=
    hrpow_compl.mono_set fun y hy ↦ by
      simp only [B, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le]
        at hy ⊢; linarith
  have hint_gW : Integrable (fun y ↦ g y * W_cont y) volume := by
    have hin : IntegrableOn (fun y ↦ g y * W_cont y) B volume :=
      IntegrableOn.congr_fun (hint_gB.mul_const c_in)
        (fun y hy ↦ by dsimp [W_cont]; rw [ite_eq_left_iff.mpr fun h_not ↦ absurd hy h_not])
        isOpen_ball.measurableSet
    have hout : IntegrableOn (fun y ↦ g y * W_cont y) Bᶜ volume := by
      refine (hrpow_Bcompl.const_mul 4).mono'
        ((hg_cont.measurable.mul
          (measurable_norm.pow_const
            ((1 : ℝ) + (1 / 2) * 3)).inv).aestronglyMeasurable.restrict.congr
          (ae_restrict_of_forall_mem isOpen_ball.measurableSet.compl fun y hy ↦ by
            dsimp [W_cont]; rw [ite_eq_right_iff.mpr fun h_in ↦ absurd h_in hy]))
        (ae_restrict_of_forall_mem isOpen_ball.measurableSet.compl fun y hy ↦ ?_)
      have hW : W_cont y = (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹ := by
        dsimp [W_cont]; exact ite_eq_right_iff.mpr fun h_in ↦ absurd h_in hy
      rw [hW, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
      exact mul_le_mul_of_nonneg_right (hJ_bd x y)
        (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
    exact (((integrable_indicator_iff isOpen_ball.measurableSet).mpr hin).add
      ((integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr hout)).congr
      (ae_of_all _ fun y ↦ congrFun (Set.indicator_self_add_compl B (fun z ↦ g z * W_cont z)) y)
  have hf_eq : -fixedRadForcing x = ∫ y, g y * W_cont y := by
    dsimp [fixedRadForcing]; rw [neg_neg, asympExpFracPLap_def, finrank_euclideanSpace_fin,
      Nat.cast_one, ← integral_add_compl (isOpen_ball.measurableSet : MeasurableSet B) hint_gW]
    congr 1
    · rw [← integral_const_mul]
      exact setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦ by
        dsimp [W_cont, g, c_in]; rw [ite_eq_left_iff.mpr fun h_not ↦ absurd hy h_not, mul_comm]
    · exact setIntegral_congr_fun isOpen_ball.measurableSet.compl fun y hy ↦ by
        dsimp [W_cont, g]; rw [ite_eq_right_iff.mpr fun h_in ↦ absurd h_in hy, div_eq_mul_inv]
  have hF_meas : Measurable F_disc := by
    intro U hU
    let br (α : Fin 1 → ℤ) : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦
      g (gridPoint h α) *
        (if ‖gridPoint h α‖ < 1 / 4 then c_in else (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹)
    have hbr_meas (α : Fin 1 → ℤ) : Measurable (br α) := by
      dsimp [br]; split_ifs
      · exact measurable_const
      · exact measurable_const.mul (measurable_norm.pow_const _).inv
    have hpre : F_disc ⁻¹' U = ⋃ α : Fin 1 → ℤ, gridCube h α ∩ br α ⁻¹' U := by
      ext y; simp only [mem_preimage, mem_iUnion, mem_inter_iff]
      refine ⟨fun hy ↦ ⟨fixedRadIndex h y, mem_gridCube_fixedRadIndex hh.1 y, hy⟩, ?_⟩
      rintro ⟨α, hyα, hyU⟩; dsimp [F_disc, W_disc]; rwa [fixedRadIndex_eq_of_mem_gridCube hh.1 hyα]
    rw [hpre]
    exact MeasurableSet.iUnion fun α ↦ (measurableSet_gridCube h α).inter (hbr_meas α hU)
  let dom_maj (y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
    if y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 then K_ker
    else (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹
  have hint_maj : Integrable dom_maj volume := by
    have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 1) ↦ K_ker)
        (Metric.ball 0 1) volume :=
      integrableOn_const measure_ball_lt_top.ne
    have hin : IntegrableOn dom_maj (Metric.ball 0 1) volume :=
      IntegrableOn.congr_fun hconst
        (fun y hy ↦ by dsimp [dom_maj]; rw [ite_eq_left_iff.mpr fun h_not ↦ absurd hy h_not])
        isOpen_ball.measurableSet
    have hout : IntegrableOn dom_maj (Metric.ball 0 1)ᶜ volume :=
      IntegrableOn.congr_fun (hrpow_compl.mono_set fun y hy ↦ by
        simp only [mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le]
          at hy ⊢; linarith)
        (fun y hy ↦ by dsimp [dom_maj]; rw [ite_eq_right_iff.mpr fun h_in ↦ absurd h_in hy])
        isOpen_ball.measurableSet.compl
    exact (((integrable_indicator_iff isOpen_ball.measurableSet).mpr hin).add
      ((integrable_indicator_iff isOpen_ball.measurableSet.compl).mpr hout)).congr
      (ae_of_all _ fun y ↦ congrFun
        (Set.indicator_self_add_compl (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) dom_maj) y)
  have hW_disc_nn (y : EuclideanSpace ℝ (Fin 1)) : 0 ≤ W_disc y := by
    dsimp [W_disc]; split_ifs
    · exact hc_in_pos.le
    · exact inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)
  have hW_disc_le_K (y : EuclideanSpace ℝ (Fin 1)) : W_disc y ≤ K_ker := by
    dsimp [W_disc]; split_ifs with hlt
    · dsimp [K_ker]
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 8) (-((1 : ℝ) + (1 / 2) * 3))]
    · have hy_ge : 1 / 8 ≤ ‖y‖ := by
        have htri : ‖gridPoint h (fixedRadIndex h y)‖ ≤
            ‖y‖ + ‖y - gridPoint h (fixedRadIndex h y)‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le y (y - gridPoint h (fixedRadIndex h y))
        linarith [not_lt.mp hlt, hy_half y, hh.2]
      dsimp [K_ker]; rw [← Real.rpow_neg (norm_nonneg y)]
      have hrp := Real.rpow_le_rpow_of_nonpos (z := -((1 : ℝ) + (1 / 2) * 3))
        (by norm_num : (0 : ℝ) < 1 / 8) hy_ge (by norm_num)
      linarith [hc_in_pos]
  have hW_dom (y : EuclideanSpace ℝ (Fin 1)) : W_disc y ≤ dom_maj y := by
    dsimp [dom_maj]; split_ifs with hball
    · exact hW_disc_le_K y
    · have hnot_lt : ¬ ‖gridPoint h (fixedRadIndex h y)‖ < 1 / 4 := fun hlt ↦
        hball (mem_ball_zero_iff.mpr (by
          have htri : ‖y‖ ≤ ‖gridPoint h (fixedRadIndex h y)‖ +
              ‖y - gridPoint h (fixedRadIndex h y)‖ := by
            simpa only [add_sub_cancel] using
              norm_add_le (gridPoint h (fixedRadIndex h y)) (y - gridPoint h (fixedRadIndex h y))
          linarith [hy_half y, hh.2]))
      dsimp [W_disc]; rw [ite_eq_right_iff.mpr fun h_lt ↦ absurd h_lt hnot_lt]
  have hint_F : Integrable F_disc volume := by
    refine (hint_maj.const_mul 4).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW_disc_nn y)]
    exact mul_le_mul (hJ_bd x _) (hW_dom y) (hW_disc_nn y) (by norm_num)
  have hdisc_eq : discreteNonlocalOp (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h fixedRadInit x =
      ∫ y, F_disc y := by
    let ω := schemeWeightInt (d := 1) (1 / 2) 3 h (1 / 4)
    have hcube (α : Fin 1 → ℤ) : ∫ y in gridCube h α, F_disc y = g (gridPoint h α) * ω α := by
      by_cases hα0 : α = 0
      · subst hα0
        have hcongr : Set.EqOn F_disc (fun _ ↦ (0 : ℝ)) (gridCube h 0) := fun y hy ↦ by
          dsimp [F_disc]; rw [fixedRadIndex_eq_of_mem_gridCube hh.1 hy, gridPoint_zero, hg0,
            zero_mul]
        rw [setIntegral_congr_fun (measurableSet_gridCube h 0) hcongr, integral_zero,
          gridPoint_zero, hg0, zero_mul]
      · have hcongr : Set.EqOn F_disc (fun y ↦ g (gridPoint h α) *
            (if ‖gridPoint h α‖ < 1 / 4 then c_in else (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹))
            (gridCube h α) := fun y hy ↦ by
          dsimp [F_disc, W_disc]; rw [fixedRadIndex_eq_of_mem_gridCube hh.1 hy]
        rw [setIntegral_congr_fun (measurableSet_gridCube h α) hcongr, integral_const_mul]
        congr 1; dsimp [ω]; rw [schemeWeightInt_def, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hα0,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
        split_ifs with hlt
        · rw [setIntegral_const, smul_eq_mul, volume_real_gridCube hh.1.le α]; dsimp [c_in]; ring
        · rw [tailWeightInt_def]; norm_num
    have hu := MeasureTheory.integral_iUnion (measurableSet_gridCube h)
      (pairwise_disjoint_gridCube hh.1) (by rw [iUnion_gridCube hh.1]; exact hint_F.integrableOn)
    rw [iUnion_gridCube hh.1, setIntegral_univ] at hu; rw [hu]; simp_rw [hcube]
    rw [discreteNonlocalOp_def]
    refine Subtype.val_injective.tsum_eq (f := fun α : Fin 1 → ℤ ↦ g (gridPoint h α) * ω α) ?_
    intro α hsupp; rw [Function.mem_support] at hsupp
    exact ⟨⟨α, fun h0 ↦ hsupp (by rw [h0, gridPoint_zero, hg0, zero_mul])⟩, rfl⟩
  rw [show discreteNonlocalOp (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h fixedRadInit x +
      fixedRadForcing x =
      discreteNonlocalOp (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h fixedRadInit x -
        (-fixedRadForcing x) by ring,
    hdisc_eq, hf_eq, ← integral_sub hint_F hint_gW]
  refine (Real.norm_eq_abs _ ▸ MeasureTheory.norm_integral_le_integral_norm _).trans ?_
  let p_pos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 / 4 : ℝ))
  let p_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(1 / 4 : ℝ))
  let S_shell := Metric.ball p_pos (2 * h) ∪ Metric.ball p_neg (2 * h)
  have hS_meas : MeasurableSet S_shell := isOpen_ball.measurableSet.union isOpen_ball.measurableSet
  have hS_fin : (volume : Measure (EuclideanSpace ℝ (Fin 1))) S_shell ≠ ⊤ :=
    ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.mpr
      ⟨measure_ball_lt_top, measure_ball_lt_top⟩)).ne
  have hS_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real S_shell ≤ 4 * V₁ * h := by
    have hb1 := (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_ball_of_pos p_pos
      (by linarith [hh.1] : 0 < 2 * h)
    have hb2 := (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_ball_of_pos p_neg
      (by linarith [hh.1] : 0 < 2 * h)
    rw [finrank_euclideanSpace_fin, pow_one] at hb1 hb2
    refine (measureReal_union_le _ _).trans ?_; dsimp [V₁] at *; linarith
  let lip_maj : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (2 * (L₀ : ℝ) * h) * dom_maj y
  let shell_maj : EuclideanSpace ℝ (Fin 1) → ℝ := S_shell.indicator (fun _ ↦ 4 * K_ker)
  have hint_lip : Integrable lip_maj volume := hint_maj.const_mul (2 * (L₀ : ℝ) * h)
  have hint_shell : Integrable shell_maj volume :=
    (integrable_indicator_iff hS_meas).mpr (integrableOn_const hS_fin)
  have hpt : (fun y ↦ ‖F_disc y - g y * W_cont y‖) ≤ᵐ[volume] fun y ↦ lip_maj y + shell_maj y := by
    refine ae_of_all _ fun y ↦ ?_
    let α := fixedRadIndex h y
    have hg_diff : |g (gridPoint h α) - g y| ≤ 2 * (L₀ : ℝ) * h := by
      refine (hJ_lip_y x (gridPoint h α) y).trans ?_
      rw [norm_sub_rev]; nlinarith [hL₀_pos, hy_half y]
    have h1 : |(g (gridPoint h α) - g y) * W_disc y| ≤ lip_maj y := by
      rw [abs_mul, abs_of_nonneg (hW_disc_nn y)]
      exact mul_le_mul hg_diff (hW_dom y) (hW_disc_nn y)
        (mul_nonneg (mul_nonneg zero_le_two hL₀_pos.le) hh.1.le)
    have h2 : |g y * (W_disc y - W_cont y)| ≤ shell_maj y := by
      by_cases heq_cond : (‖gridPoint h α‖ < 1 / 4) ↔ (y ∈ B)
      · have hsub0 : W_disc y - W_cont y = 0 := by
          dsimp [W_disc, W_cont]
          by_cases hA : ‖gridPoint h α‖ < 1 / 4
          · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hA h',
              ite_eq_left_iff.mpr fun h' ↦ absurd (heq_cond.mp hA) h', sub_self]
          · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hA,
              ite_eq_right_iff.mpr fun h' ↦ absurd (heq_cond.mpr h') hA, sub_self]
        rw [hsub0, mul_zero, abs_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
      · have hy_shell : 1 / 4 - h < ‖y‖ ∧ ‖y‖ < 1 / 4 + h := by
          have htri1 : ‖y‖ ≤ ‖gridPoint h α‖ + ‖y - gridPoint h α‖ := by
            simpa only [add_sub_cancel] using norm_add_le (gridPoint h α) (y - gridPoint h α)
          have htri2 : ‖gridPoint h α‖ ≤ ‖y‖ + ‖y - gridPoint h α‖ := by
            simpa only [sub_sub_cancel] using norm_sub_le y (y - gridPoint h α)
          by_cases hA : ‖gridPoint h α‖ < 1 / 4
          · have hB_nmem : y ∉ B := fun hm ↦ heq_cond ⟨fun _ ↦ hm, fun _ ↦ hA⟩
            rw [mem_ball_zero_iff, not_lt] at hB_nmem
            exact ⟨by linarith [hh.1], by linarith [hy_half y]⟩
          · have hB_mem : y ∈ B := by
              by_contra hB_nmem
              exact heq_cond ⟨fun hlt ↦ absurd hlt hA, fun hm ↦ absurd hm hB_nmem⟩
            rw [mem_ball_zero_iff] at hB_mem; rw [not_lt] at hA
            exact ⟨by linarith [hy_half y], by linarith [hh.1]⟩
        have hy_S : y ∈ S_shell := by
          rw [norm_fin1_eq_abs] at hy_shell
          rcases le_or_gt 0 (y 0) with hy0 | hy0
          · rw [abs_of_nonneg hy0] at hy_shell
            refine Or.inl (mem_ball_iff_norm.mpr ?_)
            rw [norm_fin1_eq_abs, PiLp.sub_apply, abs_lt]
            change -(2 * h) < y 0 - 1 / 4 ∧ y 0 - 1 / 4 < 2 * h
            constructor <;> linarith [hh.1]
          · rw [abs_of_neg hy0] at hy_shell
            refine Or.inr (mem_ball_iff_norm.mpr ?_)
            rw [norm_fin1_eq_abs, PiLp.sub_apply, abs_lt]
            change -(2 * h) < y 0 - -(1 / 4) ∧ y 0 - -(1 / 4) < 2 * h
            constructor <;> linarith [hh.1]
        have hy_ge8 : 1 / 8 ≤ ‖y‖ := by linarith [hy_shell.1, hh.2]
        have hinv_le : (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹ ≤
            (1 / 8 : ℝ) ^ (-((1 : ℝ) + (1 / 2) * 3)) := by
          rw [← Real.rpow_neg (norm_nonneg y)]
          exact Real.rpow_le_rpow_of_nonpos (z := -((1 : ℝ) + (1 / 2) * 3))
            (by norm_num : (0 : ℝ) < 1 / 8) hy_ge8 (by norm_num)
        have hdiff_K : |W_disc y - W_cont y| ≤ K_ker := by
          have hnn_inv : 0 ≤ (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹ :=
            inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)
          dsimp [W_disc, W_cont]; split_ifs
          · rw [sub_self, abs_zero]; exact hK_ker_pos.le
          · refine (abs_sub _ _).trans ?_
            rw [abs_of_pos hc_in_pos, abs_of_nonneg hnn_inv]; dsimp [K_ker]; linarith
          · refine (abs_sub _ _).trans ?_
            rw [abs_of_nonneg hnn_inv, abs_of_pos hc_in_pos]; dsimp [K_ker]; linarith
          · rw [sub_self, abs_zero]; exact hK_ker_pos.le
        dsimp [shell_maj]; rw [Set.indicator_of_mem hy_S, abs_mul]
        exact mul_le_mul (hJ_bd x y) hdiff_K (abs_nonneg _) (by norm_num)
    change ‖F_disc y - g y * W_cont y‖ ≤ lip_maj y + shell_maj y
    rw [Real.norm_eq_abs, show F_disc y - g y * W_cont y =
      (g (gridPoint h α) - g y) * W_disc y + g y * (W_disc y - W_cont y) by dsimp [F_disc]; ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine (integral_mono_ae (hint_F.sub hint_gW).norm (hint_lip.add hint_shell) hpt).trans ?_
  rw [show ∫ y, (lip_maj + shell_maj) y = ∫ y, lip_maj y + shell_maj y from rfl,
    integral_add hint_lip hint_shell]
  have hdom_int_le : ∫ y, dom_maj y ≤ K_ker * V₁ + I_tail := by
    rw [← integral_add_compl
      (isOpen_ball.measurableSet : MeasurableSet (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1))
      hint_maj]
    have hin_eq : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1, dom_maj y = K_ker * V₁ := by
      have hcongr : Set.EqOn dom_maj (fun _ ↦ K_ker) (Metric.ball 0 1) := fun y hy ↦ by
        dsimp [dom_maj]; exact ite_eq_left_iff.mpr fun h_not ↦ absurd hy h_not
      rw [setIntegral_congr_fun isOpen_ball.measurableSet hcongr, setIntegral_const,
        smul_eq_mul, mul_comm]
    have hout_le : ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)ᶜ, dom_maj y ≤ I_tail := by
      have hcongr : Set.EqOn dom_maj (fun y ↦ (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹)
          (Metric.ball 0 1)ᶜ := fun y hy ↦ by
        dsimp [dom_maj]; exact ite_eq_right_iff.mpr fun h_in ↦ absurd h_in hy
      rw [setIntegral_congr_fun isOpen_ball.measurableSet.compl hcongr]
      refine setIntegral_mono_set hrpow_compl
        (ae_of_all _ fun y ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
        (Eventually.of_forall fun y hy ↦ ?_)
      simp only [mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le] at hy ⊢
      linarith
    linarith
  have hlip_int_le : ∫ y, lip_maj y ≤ (2 * (L₀ : ℝ) * h) * (K_ker * V₁ + I_tail) := by
    dsimp [lip_maj]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hdom_int_le
      (mul_nonneg (mul_nonneg zero_le_two hL₀_pos.le) hh.1.le)
  have hshell_int_le : ∫ y, shell_maj y ≤ 16 * K_ker * V₁ * h := by
    dsimp [shell_maj]; rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul]
    nlinarith [hS_vol, hK_ker_pos]
  dsimp [C_quad]; nlinarith [hh.1]

private lemma fixedRad_interp_error_le {C_quad : ℝ} (hC_pos : 0 < C_quad)
    (hquad : ∀ h ∈ Set.Ioo (0 : ℝ) (1 / 16), ∀ x : EuclideanSpace ℝ (Fin 1),
      |discreteNonlocalOp (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h fixedRadInit x +
        fixedRadForcing x| ≤ C_quad * h)
    (hu₀ : IsBoundedHolderData 1 fixedRadInit) (hf : IsBoundedHolderData 1 fixedRadForcing)
    {h τ : ℝ} {N : ℕ} (hh : h ∈ Set.Ioo (0 : ℝ) (1 / 16)) (hN : 1 ≤ N)
    (hTN : timeGridPoint τ N = 1)
    (hcfl : IsCFLAdmissible (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing h (1 / 4) τ)
    (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |interpSchemeSol (schemeWeightInt (1 / 2) 3 h (1 / 4)) 3 h τ N fixedRadInit fixedRadForcing
      x t - fixedRadInit x| ≤ C_quad * h := by
  let ω := schemeWeightInt (d := 1) (1 / 2) 3 h (1 / 4)
  have hω : IsSchemeWeightFamily (1 / 2) 3 h (1 / 4) ω :=
    isSchemeWeightFamily_int (1 / 2) 3 h (1 / 4)
  have hcfl₂ : IsCFLAdmissible (1 / 2) 3 1 1 1 fixedRadInit 0 h (1 / 4) τ :=
    hcfl.mono_data (by norm_num) zero_le_one le_rfl
      (by rw [dataConst_zero_eq]; exact dataConst_nonneg 1 fixedRadForcing)
  have hu₀_bd : ∀ y, |fixedRadInit y| ≤
      dataConst 1 fixedRadInit + 1 * dataConst 1 (0 : EuclideanSpace ℝ (Fin 1) → ℝ) := by
    intro y; rw [dataConst_zero_eq, mul_zero, add_zero]
    exact (abs_le_supNorm (isBoundedHolderData_iff.mp hu₀).1 y).trans
      (by rw [dataConst_def]; exact le_max_right _ _)
  have hu₀_hold : ∀ y z, |fixedRadInit y - fixedRadInit z| ≤
      (dataConst 1 fixedRadInit + 1 * dataConst 1 (0 : EuclideanSpace ℝ (Fin 1) → ℝ)) *
        ‖y - z‖ ^ (1 : ℝ) := by
    intro y z; rw [dataConst_zero_eq, mul_zero, add_zero, ← holderModulus_def]
    exact hu₀.abs_sub_le_holderModulus zero_le_one y z
  have hstep : ∀ (j : Fin (N + 1)) (y : EuclideanSpace ℝ (Fin 1)),
      |spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j y - fixedRadInit y| ≤
        timeGridPoint τ j * (C_quad * h) := by
    intro j; induction j using Fin.induction with
    | zero =>
      intro y
      rw [spaceSchemeSol_zero, sub_self, abs_zero, Fin.val_zero, timeGridPoint_zero, zero_mul]
    | succ j ih =>
      intro y
      have hbh := spaceSchemeSol_dataConst_bounds zero_le_one hTN.le hcfl.tau_pos.le
        (spaceSchemeSol_bounded_and_holder (le_refl 1) (by norm_num) (by norm_num) (by norm_num)
          ⟨zero_lt_one, le_rfl⟩ zero_le_one hTN.le hω hu₀ hf hcfl j.castSucc)
      have hcontr := discreteNonlocalOp_sub_contraction (le_refl 1) (by norm_num) (by norm_num)
        (by norm_num) ⟨zero_lt_one, le_rfl⟩ zero_le_one hω hcfl hcfl₂ hbh.1 hbh.2 hu₀_bd hu₀_hold
        ih y
      rw [spaceSchemeSol_succ, show (spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing
          j.castSucc y + τ * (discreteNonlocalOp ω 3 h
            (spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j.castSucc) y +
            fixedRadForcing y)) - fixedRadInit y =
          ((spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j.castSucc y - fixedRadInit y) +
            τ * (discreteNonlocalOp ω 3 h
              (spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j.castSucc) y -
              discreteNonlocalOp ω 3 h fixedRadInit y)) +
          τ * (discreteNonlocalOp ω 3 h fixedRadInit y + fixedRadForcing y) by ring]
      refine (abs_add_le _ _).trans ?_
      have hq : |τ * (discreteNonlocalOp ω 3 h fixedRadInit y + fixedRadForcing y)| ≤
          τ * (C_quad * h) := by
        rw [abs_mul, abs_of_pos hcfl.tau_pos]
        exact mul_le_mul_of_nonneg_left (hquad h hh y) hcfl.tau_pos.le
      rw [Fin.val_succ, timeGridPoint_succ τ j.1, add_mul]; exact add_le_add hcontr hq
  have hstep_le (j : Fin (N + 1)) :
      |spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j x - fixedRadInit x| ≤
        C_quad * h := by
    have htj_le : timeGridPoint τ j ≤ 1 := hTN.le.trans' (by
      rw [timeGridPoint_def, timeGridPoint_def]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) hcfl.tau_pos.le)
    exact (hstep j x).trans (mul_le_of_le_one_left (mul_nonneg hC_pos.le hh.1.le) htj_le)
  let m := interpTimeIndex τ N t
  let j_fin : Fin N := ⟨m, interpTimeIndex_lt hN t⟩
  have htm_le : timeGridPoint τ m ≤ t := timeGridPoint_interpTimeIndex_le hcfl.tau_pos N ht.1
  have ht_le_succ : t ≤ timeGridPoint τ (m + 1) :=
    le_timeGridPoint_interpTimeIndex_succ hcfl.tau_pos hN (ht.2.trans_eq hTN.symm)
  have hlin := interpSchemeSol_eq_linear ω 3 h hcfl.tau_pos fixedRadInit fixedRadForcing x j_fin
    ⟨htm_le, ht_le_succ⟩
  let a_wt := (timeGridPoint τ (j_fin.1 + 1) - t) / τ
  let b_wt := (t - timeGridPoint τ j_fin.1) / τ
  have ha_nn : 0 ≤ a_wt := div_nonneg (sub_nonneg.mpr ht_le_succ) hcfl.tau_pos.le
  have hb_nn : 0 ≤ b_wt := div_nonneg (sub_nonneg.mpr htm_le) hcfl.tau_pos.le
  have hab : a_wt + b_wt = 1 := by
    dsimp [a_wt, b_wt]; rw [← add_div, timeGridPoint_succ]; field_simp [hcfl.tau_pos.ne']; ring
  have hsplit : a_wt * spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.castSucc x +
      b_wt * spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.succ x - fixedRadInit x =
      a_wt * (spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.castSucc x -
        fixedRadInit x) +
      b_wt * (spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.succ x -
        fixedRadInit x) := by linear_combination (fixedRadInit x) * hab
  rw [hlin, hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha_nn, abs_of_nonneg hb_nn]
  calc a_wt * |spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.castSucc x -
          fixedRadInit x| +
        b_wt * |spaceSchemeSol ω 3 h τ N fixedRadInit fixedRadForcing j_fin.succ x -
          fixedRadInit x|
      ≤ a_wt * (C_quad * h) + b_wt * (C_quad * h) :=
        add_le_add (mul_le_mul_of_nonneg_left (hstep_le j_fin.castSucc) ha_nn)
          (mul_le_mul_of_nonneg_left (hstep_le j_fin.succ) hb_nn)
    _ = C_quad * h := by rw [← add_mul, hab, one_mul]

private lemma volume_real_unit_ball_fin1 :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1) = 2 := by
  have hv := volume_gridCube (d := 1) (h := 2) (by norm_num) 0
  have hsub1 : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1 ⊆ gridCube 2 0 := fun y hy ↦
    mem_gridCube_iff.mpr fun i ↦ by
      fin_cases i
      have hn : |y 0| < 1 := by simpa [norm_fin1_eq_abs] using mem_ball_zero_iff.mp hy
      rw [abs_lt] at hn
      change (2 : ℝ) * ((0 : Fin 1 → ℤ) 0 : ℝ) - 2 / 2 ≤ y 0 ∧
        y 0 < 2 * ((0 : Fin 1 → ℤ) 0 : ℝ) + 2 / 2
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero]; constructor <;> linarith
  have hsub2 : gridCube 2 (0 : Fin 1 → ℤ) ⊆ Metric.closedBall 0 1 := fun y hy ↦ by
    have hi := mem_gridCube_iff.mp hy 0
    simp only [Pi.zero_apply, Int.cast_zero, mul_zero] at hi
    rw [mem_closedBall_zero_iff, norm_fin1_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hle1 : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1) ≤ 2 := by
    refine (measureReal_mono hsub1 (by rw [hv]; exact ENNReal.ofReal_ne_top)).trans_eq ?_
    simpa using volume_real_gridCube (d := 1) (h := 2) (by norm_num) 0
  have hle2 : 2 ≤ (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (Metric.ball 0 1) := by
    rw [← (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_closedBall_eq_addHaar_real_ball
      0 1]
    have heq : (2 : ℝ) = (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (gridCube 2 0) := by
      simpa using (volume_real_gridCube (d := 1) (h := 2) (by norm_num) 0).symm
    exact heq.trans_le (measureReal_mono hsub2 measure_closedBall_lt_top.ne)
  exact le_antisymm hle1 hle2

private lemma fixedRad_visc_gap_at_origin :
    fixedRadForcing 0 < posFracPLaplacianPV (1 / 2) 3 fixedRadInit 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; norm_num)
  obtain ⟨hnn, hle1, h0_eq, hzero, hcd⟩ := fixedRadInit_bounds
  have hcd2 : IsBoundedContDiffOn 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) fixedRadInit :=
    fixedRadInit_isBoundedContDiffOn Metric.isBounded_ball
  let B := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)
  have hr : (0 : ℝ) < 1 / 4 := by norm_num
  have hJ_cont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦
      pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) :=
    (continuous_pLaplaceVec (by norm_num)).comp
      ((hcd.continuous.comp (continuous_const.add continuous_id)).sub continuous_const)
  have hint_J : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0)) B volume :=
    (hJ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (1 / 4))).mono_set Metric.ball_subset_closedBall
  have hint_compl : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) + (1 / 2) * 3)) Bᶜ volume := by
    have hrpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (‖y‖ ^ ((1 : ℝ) + (1 / 2) * 3))⁻¹) Bᶜ volume :=
      (integrableOn_inv_norm_five_halves (by norm_num : (0 : ℝ) < 1 / 8)).mono_set fun y hy ↦ by
        simp only [B, mem_compl_iff, mem_ball_zero_iff, mem_closedBall_zero_iff, not_lt, not_le]
          at hy ⊢; linarith
    refine (hrpow.const_mul 4).mono'
      (hJ_cont.measurable.div (measurable_norm.pow_const _)).aestronglyMeasurable.restrict
      (ae_of_all _ fun y ↦ ?_)
    rw [finrank_euclideanSpace_fin, Nat.cast_one, div_eq_mul_inv, norm_mul,
      norm_pLaplaceVec (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _)),
      show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    have hd2 : |fixedRadInit (0 + y) - fixedRadInit 0| ≤ 2 :=
      (abs_sub _ _).trans (by
        rw [abs_of_nonneg (hnn _), abs_of_nonneg (hnn _)]; linarith [hle1 (0 + y), hle1 0])
    have hsq : |fixedRadInit (0 + y) - fixedRadInit 0| ^ 2 ≤ 4 := by
      nlinarith [abs_nonneg (fixedRadInit (0 + y) - fixedRadInit 0)]
    exact mul_le_mul_of_nonneg_right hsq (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
  have hint_symm : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      symmSecondDiffPLap 3 fixedRadInit 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3)) B volume := by
    let M1 := iteratedFDerivSupNorm 1 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) fixedRadInit
    let M2 := iteratedFDerivSupNorm 2 (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) fixedRadInit
    let C_s := (3 - 1) * M1 ^ ((3 : ℝ) - 2) * M2
    have hrpow_in : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ (1 / 2 : ℝ)) B volume :=
      (TauCeti.integrableOn_norm_rpow_ball_iff (mu := volume) hr).mpr
        (by rw [finrank_euclideanSpace_fin]; norm_num)
    have hJ2_cont : Continuous fun y : EuclideanSpace ℝ (Fin 1) ↦
        pLaplaceVec 3 (fixedRadInit (0 - y) - fixedRadInit 0) :=
      (continuous_pLaplaceVec (by norm_num)).comp
        ((hcd.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const)
    have hs_meas : Measurable fun y : EuclideanSpace ℝ (Fin 1) ↦
        symmSecondDiffPLap 3 fixedRadInit 0 y /
          ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ symmSecondDiffPLap 3 fixedRadInit 0 y /
            ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3)) =
          fun y ↦ ((pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) +
            pLaplaceVec 3 (fixedRadInit (0 - y) - fixedRadInit 0)) / ‖y‖ ^ (3 : ℝ)) /
            ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3)
        from funext fun y ↦ by rw [symmSecondDiffPLap_def]]
      exact (((hJ_cont.add hJ2_cont).measurable.div (measurable_norm.pow_const _)).div
        (measurable_norm.pow_const _))
    refine (hrpow_in.const_mul C_s).mono' hs_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr
        (measure_singleton (0 : EuclideanSpace ℝ (Fin 1))))] with y hyB hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_lt : ‖y‖ < (1 : ℝ) / 2 := (mem_ball_zero_iff.mp hyB).trans (by norm_num)
    have hmvt (v : EuclideanSpace ℝ (Fin 1)) (hv : ‖v‖ < 1 / 2) :
        |fixedRadInit (0 + v) - fixedRadInit 0| ≤ M1 * ‖v‖ := by
      have hseg := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fixedRadInit)
        (s := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
        (fun z hz ↦ (hcd2.contDiffOn.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt
          (by norm_num))
        (fun z hz ↦ by
          rw [← norm_iteratedFDeriv_one]
          exact norm_iteratedFDeriv_le_iteratedFDerivSupNorm hcd2 (by norm_num) hz)
        (convex_ball 0 1) (mem_ball_self zero_lt_one)
        (mem_ball_zero_iff.mpr (by simpa [zero_add] using hv.trans (by norm_num)))
      simpa [Real.norm_eq_abs, abs_sub_comm] using hseg
    have hsum_diff : |(fixedRadInit (0 + y) - fixedRadInit 0) -
          (fixedRadInit 0 - fixedRadInit (0 - y))| ≤ M2 * ‖y‖ ^ 2 := by
      have ht1 := abs_sub_firstOrderTaylor_le hcd2
        (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) hy_lt
      have ht2 := abs_sub_firstOrderTaylor_le hcd2
        (mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)) (by rwa [norm_neg] : ‖-y‖ < 1 / 2)
      rw [inner_neg_right, norm_neg] at ht2
      have htri := (abs_add_le
        (fixedRadInit (0 + y) - fixedRadInit 0 - ⟪∇ fixedRadInit 0, y⟫)
        (fixedRadInit (0 + -y) - fixedRadInit 0 - -⟪∇ fixedRadInit 0, y⟫)).trans
        (add_le_add ht1 ht2)
      rw [show (fixedRadInit (0 + y) - fixedRadInit 0 - ⟪∇ fixedRadInit 0, y⟫) +
          (fixedRadInit (0 + -y) - fixedRadInit 0 - -⟪∇ fixedRadInit 0, y⟫) =
          (fixedRadInit (0 + y) - fixedRadInit 0) - (fixedRadInit 0 - fixedRadInit (0 - y)) by
          rw [sub_eq_add_neg (0 : EuclideanSpace ℝ (Fin 1)) y]; ring] at htri
      linarith
    have hseg : |pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) +
          pLaplaceVec 3 (fixedRadInit (0 - y) - fixedRadInit 0)| ≤ C_s * ‖y‖ ^ (3 : ℝ) := by
      have hpl := abs_pLaplaceVec_sub_le_of_two_le (by norm_num : (2 : ℝ) ≤ 3)
        (fixedRadInit (0 + y) - fixedRadInit 0) (fixedRadInit 0 - fixedRadInit (0 - y))
      rw [← neg_sub (fixedRadInit (0 - y)) (fixedRadInit 0), pLaplaceVec_neg, sub_neg_eq_add,
        abs_neg] at hpl
      have hmax : max |fixedRadInit (0 + y) - fixedRadInit 0|
          |fixedRadInit (0 - y) - fixedRadInit 0| ≤ M1 * ‖y‖ :=
        max_le (hmvt y hy_lt) (by
          simpa [sub_eq_add_neg, norm_neg] using hmvt (-y) (by rwa [norm_neg]))
      have hmax_pow : (max |fixedRadInit (0 + y) - fixedRadInit 0|
            |fixedRadInit (0 - y) - fixedRadInit 0|) ^ ((3 : ℝ) - 2) ≤
          M1 ^ ((3 : ℝ) - 2) * ‖y‖ := by
        rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one, Real.rpow_one]; exact hmax
      refine hpl.trans ?_
      have hsum_diff' : |(fixedRadInit (0 + y) - fixedRadInit 0) -
          -(fixedRadInit (0 - y) - fixedRadInit 0)| ≤ M2 * ‖y‖ ^ 2 := by
        simpa [sub_neg_eq_add, show -(fixedRadInit 0 - fixedRadInit (0 - y)) =
          fixedRadInit (0 - y) - fixedRadInit 0 by ring] using hsum_diff
      have hm := mul_le_mul_of_nonneg_left (mul_le_mul hmax_pow hsum_diff' (abs_nonneg _)
        (mul_nonneg (Real.rpow_nonneg (iteratedFDerivSupNorm_nonneg 1 _ _) _) (norm_nonneg y)))
        (by norm_num : (0 : ℝ) ≤ 3 - 1)
      rw [mul_assoc]
      refine hm.trans_eq ?_
      dsimp [C_s]
      rw [show (3 : ℝ) = 1 + (2 : ℕ) by norm_num, Real.rpow_add hyn, Real.rpow_one,
        Real.rpow_natCast]
      ring
    rw [finrank_euclideanSpace_fin, Nat.cast_one, symmSecondDiffPLap_def, div_div,
      ← Real.rpow_add hyn, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hyn _)]
    refine (div_le_div_of_nonneg_right hseg (Real.rpow_pos_of_pos hyn _).le).trans_eq ?_
    rw [mul_div_assoc, ← Real.rpow_sub hyn,
      show (3 : ℝ) - (3 + (1 - (1 - 1 / 2) * 3)) = 1 / 2 by norm_num]
  have hcancel : posFracPLaplacianPV (1 / 2) 3 fixedRadInit 0 - fixedRadForcing 0 =
      -((1 / 2) * (∫ y in B, symmSecondDiffPLap 3 fixedRadInit 0 y /
          ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3)) -
        ((3 + (1 : ℝ)) / (3 * (1 - 1 / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) + (1 / 2) * 3))) *
          ∫ y in B, pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0)) := by
    rw [posFracPLaplacianPV_def]; dsimp [fixedRadForcing]
    rw [neg_sub_neg, negFracPLaplacianPV_eq_half_symm_add_compl hr 0 hint_compl hint_symm hint_J,
      asympExpFracPLap_def]
    simp only [finrank_euclideanSpace_fin, Nat.cast_one]
    ring
  have hB_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real B = 1 / 2 := by
    have hb := (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_ball_of_pos 0 hr
    rw [finrank_euclideanSpace_fin, pow_one, volume_real_unit_ball_fin1] at hb; linarith
  have hc_val : (3 + (1 : ℝ)) / (3 * (1 - 1 / 2) * (1 / 4 : ℝ) ^ ((1 : ℝ) + (1 / 2) * 3)) =
      256 / 3 := by
    have hpow : (1 / 4 : ℝ) ^ ((1 : ℝ) + (1 / 2) * 3) = 1 / 32 := by
      rw [show (1 / 4 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) by norm_num,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        show (2 : ℝ) * ((1 : ℝ) + (1 / 2) * 3) = (5 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [hpow]; norm_num
  have hint_J_ge :
      -(1 / 2 : ℝ) ≤ ∫ y in B, pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) := by
    rw [show -(1 / 2 : ℝ) = ∫ _ in B, (-1 : ℝ) by
      rw [setIntegral_const, smul_eq_mul, hB_vol]; norm_num]
    refine setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint_J
      isOpen_ball.measurableSet fun y _ ↦ ?_
    rw [h0_eq]
    have hle0 : fixedRadInit (0 + y) - 1 ≤ 0 := by linarith [hle1 (0 + y)]
    rw [pLaplaceVec_real_of_nonpos (by norm_num) hle0, show (3 : ℝ) - 1 = (2 : ℕ) by norm_num,
      Real.rpow_natCast]
    nlinarith [hle0, hnn (0 + y)]
  let q_pos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (3 / 64 : ℝ))
  let q_neg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ -(3 / 64 : ℝ))
  let A_sub := Metric.ball q_pos (1 / 64) ∪ Metric.ball q_neg (1 / 64)
  have hA_meas : MeasurableSet A_sub := isOpen_ball.measurableSet.union isOpen_ball.measurableSet
  have hA_disj : Disjoint (Metric.ball q_pos (1 / 64)) (Metric.ball q_neg (1 / 64)) := by
    rw [Set.disjoint_left]; intro y hy1 hy2
    have h1 : |y 0 - 3 / 64| < 1 / 64 := by
      simpa [norm_fin1_eq_abs, PiLp.sub_apply] using mem_ball_iff_norm.mp hy1
    have h2 : |y 0 - (-(3 / 64))| < 1 / 64 := by
      simpa [q_neg, norm_fin1_eq_abs, PiLp.sub_apply, sub_neg_eq_add] using mem_ball_iff_norm.mp hy2
    rw [abs_lt] at h1 h2; linarith
  have hA_bounds : ∀ y ∈ A_sub, 1 / 32 < ‖y‖ ∧ ‖y‖ < 1 / 16 := by
    intro y hy; rw [norm_fin1_eq_abs]
    rcases hy with hy1 | hy2
    · have h1 : |y 0 - 3 / 64| < 1 / 64 := by
        simpa [norm_fin1_eq_abs, PiLp.sub_apply] using mem_ball_iff_norm.mp hy1
      rw [abs_lt] at h1; rw [abs_of_pos (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have h2 : |y 0 - (-(3 / 64))| < 1 / 64 := by
        simpa [q_neg, norm_fin1_eq_abs, PiLp.sub_apply, sub_neg_eq_add] using
          mem_ball_iff_norm.mp hy2
      rw [abs_lt] at h2; rw [abs_of_neg (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hA_sub_B : A_sub ⊆ B := fun y hy ↦
    mem_ball_zero_iff.mpr ((hA_bounds y hy).2.trans (by norm_num))
  have hA_vol : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_sub = 1 / 16 := by
    rw [measureReal_union hA_disj isOpen_ball.measurableSet]
    have hb1 := (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_ball_of_pos q_pos
      (by norm_num : (0 : ℝ) < 1 / 64)
    have hb2 := (volume : Measure (EuclideanSpace ℝ (Fin 1))).addHaar_real_ball_of_pos q_neg
      (by norm_num : (0 : ℝ) < 1 / 64)
    rw [finrank_euclideanSpace_fin, pow_one, volume_real_unit_ball_fin1] at hb1 hb2; linarith
  have hsymm_nonpos (y : EuclideanSpace ℝ (Fin 1)) :
      symmSecondDiffPLap 3 fixedRadInit 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3) ≤ 0 := by
    have h1 : pLaplaceVec 3 (fixedRadInit (0 + y) - fixedRadInit 0) ≤ 0 := by
      rw [h0_eq, pLaplaceVec_real_of_nonpos (by norm_num) (by linarith [hle1 (0 + y)])]
      exact neg_nonpos.mpr (Real.rpow_nonneg (by linarith [hle1 (0 + y)]) _)
    have h2 : pLaplaceVec 3 (fixedRadInit (0 - y) - fixedRadInit 0) ≤ 0 := by
      rw [h0_eq, pLaplaceVec_real_of_nonpos (by norm_num) (by linarith [hle1 (0 - y)])]
      exact neg_nonpos.mpr (Real.rpow_nonneg (by linarith [hle1 (0 - y)]) _)
    rw [symmSecondDiffPLap_def]
    exact div_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (add_nonpos h1 h2) (Real.rpow_nonneg (norm_nonneg y) _))
      (Real.rpow_nonneg (norm_nonneg y) _)
  have hsymm_A_le : ∀ y ∈ A_sub,
      symmSecondDiffPLap 3 fixedRadInit 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3) ≤ -2048 := by
    intro y hy; obtain ⟨hy_lo, hy_hi⟩ := hA_bounds y hy
    have hyn : 0 < ‖y‖ := (by norm_num : (0 : ℝ) < 1 / 32).trans hy_lo
    have hz1 : fixedRadInit (0 + y) = 0 := hzero _ (by rw [zero_add]; exact hy_lo.le)
    have hz2 : fixedRadInit (0 - y) = 0 := hzero _ (by rw [zero_sub, norm_neg]; exact hy_lo.le)
    have hp1_neg : pLaplaceVec 3 (-1 : ℝ) = -1 := by
      rw [pLaplaceVec_real_of_nonpos (by norm_num) (by norm_num : (-1 : ℝ) ≤ 0)]; norm_num
    rw [finrank_euclideanSpace_fin, Nat.cast_one, symmSecondDiffPLap_def, hz1, hz2, h0_eq,
      zero_sub, hp1_neg, div_div, ← Real.rpow_add hyn,
      show (3 : ℝ) + (1 - (1 - 1 / 2) * 3) = 5 / 2 by norm_num]
    have hpow_le : ‖y‖ ^ (5 / 2 : ℝ) ≤ 1 / 1024 := by
      have h16 : (1 / 16 : ℝ) ^ (5 / 2 : ℝ) = 1 / 1024 := by
        rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 4),
          show (2 : ℝ) * (5 / 2) = (5 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
      exact (Real.rpow_le_rpow hyn.le hy_hi.le (by norm_num)).trans_eq h16
    rw [show (-1 + -1 : ℝ) / ‖y‖ ^ (5 / 2 : ℝ) = -2 * (‖y‖ ^ (5 / 2 : ℝ))⁻¹ by ring,
      show (-2048 : ℝ) = -2 * (1 / 1024 : ℝ)⁻¹ by norm_num]
    linarith [inv_anti₀ (Real.rpow_pos_of_pos hyn (5 / 2 : ℝ)) hpow_le]
  have hint_symm_le : ∫ y in B, symmSecondDiffPLap 3 fixedRadInit 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3) ≤ -128 := by
    have hneg := setIntegral_mono_set hint_symm.neg (ae_of_all _ fun y ↦ neg_nonneg.mpr
      (hsymm_nonpos y)) (Eventually.of_forall hA_sub_B)
    simp only [Pi.neg_apply, integral_neg] at hneg
    have hA_fin : (volume : Measure (EuclideanSpace ℝ (Fin 1))) A_sub ≠ ⊤ :=
      ((measure_mono hA_sub_B).trans_lt measure_ball_lt_top).ne
    have hbound : ∫ y in A_sub, symmSecondDiffPLap 3 fixedRadInit 0 y /
        ‖y‖ ^ ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) : ℝ) - (1 - 1 / 2) * 3) ≤ -128 :=
      (setIntegral_mono_on (hint_symm.mono_set hA_sub_B) (integrableOn_const hA_fin)
        hA_meas hsymm_A_le).trans_eq (by rw [setIntegral_const, smul_eq_mul, hA_vol]; norm_num)
    linarith
  have hdiff_pos : 0 < posFracPLaplacianPV (1 / 2) 3 fixedRadInit 0 - fixedRadForcing 0 := by
    rw [hcancel, hc_val]; linarith
  linarith

/-- **Fixed-radius counterexample**: with `r = 1 / 4` held fixed in `d = 1`, `s = 1 / 2`,
`p = 3`, `a = 1`, `T = 1`, there exist bounded `1`-Hölder data `(u₀, f)` and CFL-admissible mesh
sequences `h_k → 0⁺`, `τ_k = 1 / N_k → 0⁺` such that NO subsequence limit `u` of `interpSchemeSol`
is a viscosity solution of `\partial_t u + (-\Delta)_p^s u = f`. -/
theorem not_parabolic_convergence_fixed_radius :
    ∃ (u₀ f : EuclideanSpace ℝ (Fin 1) → ℝ) (h τ : ℕ → ℝ) (N : ℕ → ℕ)
      (ω : ℕ → (Fin 1 → ℤ) → ℝ),
      IsBoundedHolderData 1 u₀ ∧ IsBoundedHolderData 1 f ∧
      Tendsto h atTop (𝓝 0) ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ k, 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = 1 ∧
        IsSchemeWeightFamily (1 / 2) 3 (h k) (1 / 4) (ω k) ∧
        IsCFLAdmissible (1 / 2) 3 1 1 1 u₀ f (h k) (1 / 4) (τ k)) ∧
      ¬ (∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ u : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ,
          (∀ K : Set (EuclideanSpace ℝ (Fin 1) × ℝ), IsCompact K →
            K ⊆ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 →
            TendstoUniformlyOn
              (fun k q ↦ interpSchemeSol (ω (σ k)) 3 (h (σ k)) (τ (σ k)) (N (σ k)) u₀ f q.1 q.2)
              u atTop K) ∧
          IsParabolicFracPLapViscSol (1 / 2) 3 1 u₀ f u) := by
  obtain ⟨_, _, _, hu₀⟩ := exists_lipschitz_fixedRadInit
  have hf : IsBoundedHolderData 1 fixedRadForcing := isBoundedHolderData_fixedRadForcing
  obtain ⟨C_quad, hC_pos, hquad⟩ := exists_fixed_radius_quadrature_bound
  have hr_mem : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) (Real.exp (-1)) := by
    refine ⟨by norm_num, ?_⟩
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans (by norm_num))
  have hcfl_pos : 0 < cflBound (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing (1 / 4) :=
    cflBound_pos (by norm_num) 1 1 zero_le_one fixedRadInit fixedRadForcing hr_mem
  let M_base : ℕ := max 1 ⌈1 / cflBound (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing (1 / 4)⌉₊
  let h (k : ℕ) : ℝ := 1 / (32 * ((k : ℝ) + 1))
  let N (k : ℕ) : ℕ := (k + 1) * M_base
  let τ (k : ℕ) : ℝ := 1 / (N k : ℝ)
  let ω (k : ℕ) : (Fin 1 → ℤ) → ℝ := schemeWeightInt (1 / 2) 3 (h k) (1 / 4)
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 / 32 : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1 / 32 : ℝ)
    exact h1.congr fun k ↦ by dsimp [h]; rw [one_div_mul_one_div]
  have hM1 : 1 ≤ M_base := le_max_left _ _
  have hτ_zero : Tendsto τ atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ by dsimp [τ]; positivity) (fun k ↦ ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    dsimp [τ, N]; rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact one_div_le_one_div_of_le (by positivity)
      (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hM1))
  have hh_Ioo (k : ℕ) : h k ∈ Set.Ioo (0 : ℝ) (1 / 16) := by
    dsimp [h]; have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 32)
      (by linarith)).trans_lt (by norm_num)⟩
  have hadm (k : ℕ) : 1 ≤ N k ∧ timeGridPoint (τ k) (N k) = 1 ∧
      IsSchemeWeightFamily (1 / 2) 3 (h k) (1 / 4) (ω k) ∧
      IsCFLAdmissible (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing (h k) (1 / 4) (τ k) := by
    have hN1 : 1 ≤ N k := Nat.mul_le_mul (Nat.succ_pos k) hM1
    have hN_pos : (0 : ℝ) < (N k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hTN : timeGridPoint (τ k) (N k) = 1 := by
      rw [timeGridPoint_def]; dsimp [τ]; exact one_div_mul_cancel hN_pos.ne'
    have hh_mem : h k ∈ Set.Ioo (0 : ℝ) 1 := ⟨(hh_Ioo k).1, (hh_Ioo k).2.trans (by norm_num)⟩
    have hhr : h k ≤ (Real.sqrt (1 : ℕ) / 2) * (1 / 4) := by
      rw [Nat.cast_one, Real.sqrt_one]; linarith [(hh_Ioo k).2]
    have hτ_le : τ k ≤ cflBound (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing (1 / 4) := by
      dsimp [τ]; rw [div_le_iff₀ hN_pos]
      have hceil : 1 / cflBound (1 / 2) 3 1 1 1 fixedRadInit fixedRadForcing (1 / 4) ≤
          (N k : ℝ) := by
        refine ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))).trans ?_
        dsimp [N]; rw [Nat.cast_mul]
        exact le_mul_of_one_le_left (Nat.cast_nonneg _)
          (by rw [Nat.cast_add, Nat.cast_one]; linarith [Nat.cast_nonneg (α := ℝ) k])
      exact (div_le_iff₀' hcfl_pos).mp hceil
    exact ⟨hN1, hTN, isSchemeWeightFamily_int (1 / 2) 3 (h k) (1 / 4),
      isCFLAdmissible_iff.mpr ⟨hh_mem, hr_mem, hhr, div_pos zero_lt_one hN_pos, hτ_le⟩⟩
  refine ⟨fixedRadInit, fixedRadForcing, h, τ, N, ω, hu₀, hf, hh_zero, hτ_zero, hadm, ?_⟩
  rintro ⟨σ, hσ, u, hunif, hvisc⟩
  have hsub := (isParabolicFracPLapViscSol_iff.mp hvisc).2
  have hu_eq (x : EuclideanSpace ℝ (Fin 1)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      u (x, t) = fixedRadInit x := by
    have hpt := (hunif {(x, t)} isCompact_singleton
      (Set.singleton_subset_iff.mpr ⟨mem_univ x, ht⟩)).tendsto_at (mem_singleton (x, t))
    have hlim0 : Tendsto (fun k ↦ interpSchemeSol (ω (σ k)) 3 (h (σ k)) (τ (σ k)) (N (σ k))
        fixedRadInit fixedRadForcing x t) atTop (𝓝 (fixedRadInit x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (by simpa using (hh_zero.comp hσ.tendsto_atTop).const_mul C_quad)
      rw [Real.norm_eq_abs]
      exact fixedRad_interp_error_le hC_pos hquad hu₀ hf (hh_Ioo (σ k)) (hadm (σ k)).1
        (hadm (σ k)).2.1 (hadm (σ k)).2.2.2 x ht
    exact tendsto_nhds_unique hpt hlim0
  obtain ⟨hnn, hle1, _, _, hcd⟩ := fixedRadInit_bounds
  let φ : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun q ↦ fixedRadInit q.1
  have hφ_cd : IsBoundedContDiffOn 4
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4) ×ˢ Set.Ioo (1 / 2 - 1 / 4)
        (1 / 2 + 1 / 4)) φ :=
    ContDiff.isBoundedContDiffOn_of_isBounded
      (ContDiff.of_le (hcd.comp contDiff_fst) (by simp : (4 : WithTop ℕ∞) ≤ (⊤ : ℕ∞)))
      (Metric.isBounded_ball.prod (Metric.isBounded_Ioo (1 / 2 - 1 / 4 : ℝ) (1 / 2 + 1 / 4)))
  have hφ_cont : ContinuousOn φ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) :=
    (hcd.continuous.comp continuous_fst).continuousOn
  have hφ_bdd : BddAbove ((fun q ↦ |φ q|) '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 1)) :=
    ⟨1, by rintro _ ⟨q, _, rfl⟩; change |fixedRadInit q.1| ≤ 1
           rw [abs_of_nonneg (hnn q.1)]; exact hle1 q.1⟩
  have htouch_eq : φ (0, 1 / 2) = u (0, 1 / 2) := (hu_eq 0 ⟨by norm_num, by norm_num⟩).symm
  have htouch_le : ∀ x, ∀ t ∈ Set.Ioo (max (0 : ℝ) (1 / 2 - 1 / 4)) (1 / 2),
      u (x, t) ≤ φ (x, t) := fun x t ht ↦
    (hu_eq x ⟨(le_max_left 0 _).trans ht.1.le, ht.2.le.trans (by norm_num)⟩).le
  rw [isParabolicFracPLapViscSubsol_iff] at hsub
  have hineq := hsub.2.2.2 0 (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 4) (by norm_num) φ
    hφ_cd hφ_cont hφ_bdd htouch_eq htouch_le
  have hderiv0 : deriv (fun t : ℝ ↦ φ (0, t)) (1 / 2) = 0 := deriv_const (1 / 2) (fixedRadInit 0)
  rw [hderiv0, zero_add] at hineq
  exact not_lt_of_ge hineq fixedRad_visc_gap_at_origin

end FixedRadiusCounterexample


end Papers.arxiv_2303_02502
end
end
