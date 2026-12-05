module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import Papers.arxiv_2303_02502.DiscretizationTailOscillation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Exterior Tail Quadrature Oscillatory Counterexample

Explicit one-dimensional counterexample `not_estT1_without_global_lipschitz` demonstrating under
standard Lean axioms that at `d = 1`, `p = 4`, `s = 1 / 2` (in the supercritical range `p ≥ 2` and
`p ≥ 2 / (1 - s)`), there exists a globally `C^∞` and globally bounded oscillatory-bump profile
`φ ∈ C_b^4(B_{1/2}(0)) ∩ C^∞(ℝ) ∩ L^∞(ℝ)` violating the `O(h)` exterior quadrature rate
`|\tilde{T}_r^s(0) - \tilde{T}_{r,i}^{s,h}(0)| ≤ C h` for both `i = 1` (`discreteTailSumInt`) and
`i = 2` (`discreteTailSumMid`) when global Lipschitz regularity is omitted.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  `\label{estT1}` (lines 1214–1257) and `\label{estT2}` (lines 1259–1294).

## Formalization notes

* `\label{estT1}` and `\label{estT2}` require global Lipschitz regularity on `φ` (in addition to
  `φ ∈ C_b^4(B_R(x_0)) ∩ L^∞(ℝ^d)`) for the `O(h)` exterior quadrature rate when `p ≥ 2 / (1 - s)`.
-/

public section

noncomputable section

open Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ENNReal Gradient NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: Oscillatory Tail Lower Bound and Exterior Grid Sums -/

private lemma sin_sq_ge_half_of_mem_quarter {M : ℝ} (hM : 0 < M) (m : ℕ) {t : ℝ}
    (ht : (m : ℝ) / M + 1 / (4 * M) ≤ t ∧ t < (m : ℝ) / M + 3 / (4 * M)) :
    (1 / 2 : ℝ) ≤ Real.sin (Real.pi * M * t) ^ 2 := by
  let u : ℝ := Real.pi * M * t - (m : ℝ) * Real.pi
  have hu_lo : Real.pi / 4 ≤ u := by
    have h1 := mul_le_mul_of_nonneg_left ht.1 (mul_pos Real.pi_pos hM).le
    have : Real.pi * M * ((m : ℝ) / M + 1 / (4 * M)) = (m : ℝ) * Real.pi + Real.pi / 4 := by
      field_simp [hM.ne']
    linarith
  have hu_hi : u ≤ 3 * Real.pi / 4 := by
    have h1 := mul_le_mul_of_nonneg_left ht.2.le (mul_pos Real.pi_pos hM).le
    have : Real.pi * M * ((m : ℝ) / M + 3 / (4 * M)) = (m : ℝ) * Real.pi + 3 * Real.pi / 4 := by
      field_simp [hM.ne']
    linarith
  have hcos_np : Real.cos (2 * u) ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcos_eq : Real.cos (2 * (Real.pi * M * t)) = Real.cos (2 * u) := by
    rw [show 2 * (Real.pi * M * t) = 2 * u + ((m : ℤ) : ℝ) * (2 * Real.pi) by
      dsimp [u]; push_cast; ring]
    exact Real.cos_add_int_mul_two_pi (2 * u) m
  have hsq : Real.sin (Real.pi * M * t) ^ 2 = (1 - Real.cos (2 * (Real.pi * M * t))) / 2 := by
    rw [Real.cos_two_mul, Real.sin_sq]; ring
  rw [hsq, hcos_eq]; linarith

private lemma tilingTailIntegral_oscTail_lower (k : ℕ) (hk : 1 ≤ k) :
    let h := (oscFreq k)⁻¹
    (1 / 256 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) ≤
      tilingTailIntegral (1 / 2) 4 (oscTail k) h (1 / 8) 0 := by
  intro h
  have hh_pos : 0 < h := by dsimp [h]; rw [oscFreq_def]; positivity
  have hr_pos : (0 : ℝ) < 1 / 8 := by norm_num
  let E₁ := EuclideanSpace ℝ (Fin 1)
  obtain ⟨htail_cont, htail_bdd, htail0⟩ := oscTail_cont_bdd_zero k
  let f : E₁ → ℝ := fun y ↦
    pLaplaceVec 4 (oscTail k y - oscTail k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4)
  have hf_half : IntegrableOn f (Metric.ball (0 : E₁) ((1 / 8) / 2))ᶜ volume := by
    simpa [f, E₁, finrank_euclideanSpace_fin, zero_add] using
      integrableOn_compl_ball_pLaplaceVec_div_norm_of_bddAbove (E := E₁) (s := 1 / 2) (p := 4)
        (by simp [E₁]) (by norm_num) (by norm_num) (half_pos hr_pos) (0 : E₁)
        htail_cont.aestronglyMeasurable htail_bdd
  have hf_til : IntegrableOn f (tilingBall (d := 1) h (1 / 8))ᶜ volume :=
    hf_half.mono_set fun y hy ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact half_radius_le_norm_of_notMem_tilingBall hh_pos hy
  have htil_int : tilingTailIntegral (1 / 2) 4 (oscTail k) h (1 / 8) 0 =
      ∫ y in (tilingBall (d := 1) h (1 / 8))ᶜ, f y :=
    tilingTailIntegral_eq_integral_fin1 (by norm_num) (by norm_num) hh_pos hr_pos
      htail_cont.aestronglyMeasurable htail_bdd
  have hf_nn : ∀ y : E₁, 0 ≤ f y := fun y ↦ by
    have hnn := oscTail_nonneg k y
    dsimp [f]; rw [htail0, sub_zero, pLaplaceVec_real_of_nonneg (by norm_num) hnn]
    exact div_nonneg (Real.rpow_nonneg hnn _) (Real.rpow_nonneg (norm_nonneg y) _)
  let M_nat : ℕ := 2 ^ (6 * (k + 1) ^ 2)
  let q : ℕ := M_nat / 4
  have hM_eq : M_nat = 4 * q := by
    have hdvd : 4 ∣ M_nat := by
      have hex : 2 ≤ 6 * (k + 1) ^ 2 := by nlinarith
      rw [show M_nat = 2 ^ (2 + (6 * (k + 1) ^ 2 - 2)) by dsimp [M_nat]; congr 1; omega, pow_add]
      exact ⟨2 ^ (6 * (k + 1) ^ 2 - 2), by norm_num⟩
    dsimp [q]; omega
  let c_nat : ℕ := 4 ^ (k + 1)
  let S_idx : Finset ℕ := Finset.Ico (4 * q * c_nat + q) (4 * q * c_nat + 3 * q)
  let I_m (m : ℕ) : Set E₁ := {y : E₁ | (m : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ)) ≤ y 0 ∧
      y 0 < (m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ))}
  have hM_real : (M_nat : ℝ) = oscFreq k := by dsimp [M_nat]; rw [oscFreq_def]; norm_cast
  have hM_pos : (0 : ℝ) < M_nat := by positivity
  have hM4q : (M_nat : ℝ) = 4 * (q : ℝ) := by exact_mod_cast hM_eq
  have hq_pos : (0 : ℝ) < q := by linarith [hM_pos, hM4q]
  have hc_real : (c_nat : ℝ) = oscCenter k := by dsimp [c_nat]; rw [oscCenter_def]; norm_cast
  have hI_meas : ∀ m, MeasurableSet (I_m m) := fun m ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable measurableSet_Ico
  have hI_disj : Set.Pairwise (S_idx : Set ℕ) (Disjoint on I_m) := by
    intro m hm n hn hmn
    rcases lt_trichotomy m n with hlt | rfl | hlt
    · rw [Function.onFun, Set.disjoint_left]; intro y hym hyn
      have hmn_real : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hlt
      have hdiff : ((n : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ))) -
          ((m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ))) =
          ((n : ℝ) - m - 1 / 2) / M_nat := by field_simp [hM_pos.ne']; ring
      linarith [hym.2, hyn.1, div_nonneg (by linarith : 0 ≤ (n : ℝ) - m - 1 / 2) hM_pos.le]
    · exact False.elim (hmn rfl)
    · rw [Function.onFun, Set.disjoint_left]; intro y hym hyn
      have hnm_real : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      have hdiff : ((m : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ))) -
          ((n : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ))) =
          ((m : ℝ) - n - 1 / 2) / M_nat := by field_simp [hM_pos.ne']; ring
      linarith [hyn.2, hym.1, div_nonneg (by linarith : 0 ≤ (m : ℝ) - n - 1 / 2) hM_pos.le]
  have hI_sub : ∀ m ∈ S_idx, I_m m ⊆ (tilingBall (d := 1) h (1 / 8))ᶜ := fun m hm y hy ↦ by
    have hm_lo : (4 * q * c_nat + q : ℝ) ≤ m := by
      exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hy0_gt : 4 ≤ y 0 := by
      have hc4 : (4 : ℝ) ≤ oscCenter k := by
        rw [oscCenter_def]; exact le_self_pow₀ (by norm_num) (by omega)
      have hqm : (4 * q * c_nat : ℝ) / M_nat = oscCenter k := by
        rw [← hc_real, hM4q]; field_simp [hq_pos.ne']
      have h1 : (4 * q * c_nat : ℝ) / M_nat ≤ (m : ℝ) / M_nat :=
        div_le_div_of_nonneg_right (by linarith [hq_pos]) hM_pos.le
      linarith [hy.1, (by positivity : 0 ≤ 1 / (4 * (M_nat : ℝ)))]
    intro hmem
    have hnorm := mem_ball_zero_iff.mp (tilingBall_subset_ball hh_pos (1 / 8) hmem)
    rw [Nat.cast_one, Real.sqrt_one, one_div] at hnorm
    have hh1 : h ≤ 1 := by
      dsimp [h]; rw [oscFreq_def]; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hy0_le : y 0 ≤ ‖y‖ := by rw [norm_fin1_eq_abs_tc]; exact le_abs_self (y 0)
    linarith
  have hI_lo : ∀ m ∈ S_idx, ∀ y ∈ I_m m,
      (1 / 64 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) ≤ f y := fun m hm y hy ↦ by
    have hm_bounds := Finset.mem_Ico.mp hm
    have hm_lo : (4 * q * c_nat + q : ℝ) ≤ m := by exact_mod_cast hm_bounds.1
    have hm_hi : (m : ℝ) + 1 ≤ 4 * q * c_nat + 3 * q := by exact_mod_cast hm_bounds.2
    have hy_lo : oscCenter k + 1 / 4 ≤ y 0 := by
      have h1 : oscCenter k + 1 / 4 ≤ (m : ℝ) / M_nat := by
        rw [← hc_real, hM4q, le_div_iff₀ (by positivity)]; nlinarith
      linarith [hy.1, (by positivity : 0 ≤ 1 / (4 * (M_nat : ℝ)))]
    have hy_hi : y 0 < oscCenter k + 3 / 4 := by
      have h1 : (m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ)) < ((m : ℝ) + 1) / M_nat := by
        rw [← sub_pos]
        have heq : ((m : ℝ) + 1) / M_nat - ((m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ))) =
            1 / (4 * (M_nat : ℝ)) := by field_simp [hM_pos.ne']; ring
        rw [heq]; positivity
      have h2 : ((m : ℝ) + 1) / M_nat ≤ oscCenter k + 3 / 4 := by
        rw [← hc_real, hM4q, div_le_iff₀ (by positivity)]; nlinarith
      linarith [hy.2]
    have hterm_eq : oscTail k y = oscTerm k (y 0) := by
      have hy_in : y 0 ∈ Set.Ioo (oscCenter k) (oscCenter k + 1) := ⟨by linarith, by linarith⟩
      rw [oscTail_def]
      refine (tsum_eq_single k fun j hj ↦ ?_).trans (ite_eq_left le_rfl)
      split_ifs with hkj
      · exact oscTerm_zero_of_notMem fun h ↦
          Set.disjoint_left.mp (oscIntervals_disjoint hj) h hy_in
      · rfl
    have hbump : unitBump01 (y 0 - oscCenter k) = 1 :=
      unitBump01_one_of_mem ⟨by linarith, by linarith⟩
    have hsin : (1 / 2 : ℝ) ≤ Real.sin (Real.pi * oscFreq k * y 0) ^ 2 := by
      rw [← hM_real]; exact sin_sq_ge_half_of_mem_quarter hM_pos m hy
    have hval : (1 / 2 : ℝ) ≤ oscTail k y := by
      rw [hterm_eq, oscTerm_def, hbump, one_mul]; exact hsin
    have hy_pos : 0 < y 0 := by
      have : (0 : ℝ) < oscCenter k := by rw [oscCenter_def]; positivity
      linarith
    have hy_le_2c : y 0 ≤ 2 * oscCenter k := by
      have : (1 : ℝ) ≤ oscCenter k := by rw [oscCenter_def]; exact one_le_pow₀ (by norm_num)
      linarith
    have hnorm_y : ‖y‖ ≤ 2 * oscCenter k := by
      rw [norm_fin1_eq_abs_tc, abs_of_pos hy_pos]; exact hy_le_2c
    have hnum : (1 / 8 : ℝ) ≤ pLaplaceVec 4 (oscTail k y - oscTail k 0) := by
      rw [htail0, sub_zero, pLaplaceVec_real_of_nonneg (by norm_num) (by linarith),
        show (4 : ℝ) - 1 = 3 by norm_num]
      exact (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ)).trans_le
        (Real.rpow_le_rpow (by norm_num) hval (by norm_num))
    have hden_pos : 0 < ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4) :=
      Real.rpow_pos_of_pos (by rw [norm_fin1_eq_abs_tc, abs_of_pos hy_pos]; exact hy_pos) _
    have hden_le : ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4) ≤ (2 * oscCenter k) ^ (3 : ℕ) := by
      rw [show (1 : ℝ) + (1 / 2) * 4 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_le_pow_left₀ (norm_nonneg y) hnorm_y 3
    have hdiv := div_le_div₀ (by linarith) hnum hden_pos hden_le
    refine hdiv.trans' ?_
    have hc_pow : oscCenter k ^ (-3 : ℝ) = (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) := by
      rw [oscCenter_def, ← Real.rpow_natCast (4 : ℝ) (k + 1), ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    have hc_nn : (0 : ℝ) < oscCenter k := by rw [oscCenter_def]; positivity
    conv_rhs =>
      rw [div_eq_mul_inv, show (2 * oscCenter k) ^ (3 : ℕ) = 8 * oscCenter k ^ (3 : ℕ) by ring,
        mul_inv]
    rw [← mul_assoc, show (1 / 8 : ℝ) * 8⁻¹ = 1 / 64 by norm_num,
      ← Real.rpow_natCast (oscCenter k) 3, ← Real.rpow_neg hc_nn.le,
      show -((3 : ℕ) : ℝ) = -3 by norm_num, hc_pow]
  have hbi_sub : (⋃ m ∈ S_idx, I_m m) ⊆ (tilingBall (d := 1) h (1 / 8))ᶜ :=
    Set.iUnion₂_subset hI_sub
  rw [htil_int]
  refine le_trans ?_ (setIntegral_mono_set hf_til (ae_of_all _ hf_nn) (ae_of_all _ hbi_sub))
  rw [integral_biUnion_finset S_idx (fun m _ ↦ hI_meas m) hI_disj
    (fun m hm ↦ hf_til.mono_set (hI_sub m hm))]
  have hterm_ge (m : ℕ) (hm : m ∈ S_idx) :
      ((1 / 64 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ))) * (1 / (2 * (M_nat : ℝ))) ≤
        ∫ y in I_m m, f y := by
    have hvol : (volume : Measure E₁).real (I_m m) = 1 / (2 * (M_nat : ℝ)) := by
      have hsub : (m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ)) -
          ((m : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ))) = 1 / (2 * (M_nat : ℝ)) := by
        field_simp [hM_pos.ne']; ring
      have hle : (m : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ)) ≤
          (m : ℝ) / M_nat + 3 / (4 * (M_nat : ℝ)) := by
        rw [add_le_add_iff_left]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      rw [← hsub]
      exact measureReal_Ico_fin1_tc _ _ hle
    have hI_closed : I_m m ⊆ Metric.closedBall (0 : E₁) ((m : ℝ) / M_nat + 1) := by
      intro y hy
      rw [mem_closedBall_zero_iff, norm_fin1_eq_abs_tc]
      have hy0_nn : 0 ≤ y 0 :=
        (by positivity : 0 ≤ (m : ℝ) / M_nat + 1 / (4 * (M_nat : ℝ))).trans hy.1
      rw [abs_of_nonneg hy0_nn]
      have h34 : 3 / (4 * (M_nat : ℝ)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hM1 : (1 : ℝ) ≤ M_nat := by
          exact_mod_cast (by dsimp [M_nat]; exact Nat.one_le_pow _ 2 (by norm_num))
        linarith
      linarith [hy.2]
    have hfin : (volume : Measure E₁) (I_m m) < ⊤ :=
      (measure_mono hI_closed).trans_lt measure_closedBall_lt_top
    have h1 := setIntegral_mono_on (integrableOn_const hfin.ne)
      (hf_til.mono_set (hI_sub m hm)) (hI_meas m) (hI_lo m hm)
    rwa [setIntegral_const, smul_eq_mul, hvol, mul_comm (1 / (2 * (M_nat : ℝ)))] at h1
  have hsum_le := Finset.sum_le_sum hterm_ge
  rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
  have hcard : S_idx.card = 2 * q := by dsimp [S_idx]; rw [Nat.card_Ico]; omega
  have hprod : (S_idx.card : ℝ) * (((1 / 64 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ))) *
      (1 / (2 * (M_nat : ℝ)))) = (1 / 256 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) := by
    rw [hcard, hM4q]; push_cast; field_simp [hq_pos.ne']; ring
  exact hprod ▸ hsum_le

private lemma summable_and_tsum_gridCube_inv_norm_rpow_le {q h r : ℝ}
    (hq : 1 < q) (hh : 0 < h) (hr : 0 < r) :
    Summable (fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦
        ∫ y in gridCube h α.1, (‖y‖ ^ q)⁻¹) ∧
      (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r},
          ∫ y in gridCube h α.1, (‖y‖ ^ q)⁻¹) ≤
        ∫ y in (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (r / 2))ᶜ, (‖y‖ ^ q)⁻¹ := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  let emb : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r} → {α : Fin 1 → ℤ // α ≠ 0} :=
    fun α ↦ ⟨α.1, fun h0 ↦ α.2 (by simp [h0, hr])⟩
  have hemb : Function.Injective emb := fun _ _ heq ↦
    Subtype.ext (congrArg (fun x : {α : Fin 1 → ℤ // α ≠ 0} ↦ x.1) heq)
  have hsum0 : Summable fun α : {α : Fin 1 → ℤ // α ≠ 0} ↦
      ∫ y in gridCube h α.1, (‖y‖ ^ q)⁻¹ := by
    simpa [tailWeightInt_def, show (1 : ℝ) + ((q - 1) / 4) * 4 = q by ring] using
      summable_tailWeightInt (d := 1) le_rfl (s := (q - 1) / 4) (p := 4) (by linarith) hh
  have hsum := hsum0.comp_injective hemb
  have hclosed_ae : ((Metric.closedBall (0 : E₁) (r / 2))ᶜ : Set E₁) =ᵐ[volume]
      (Metric.ball (0 : E₁) (r / 2))ᶜ :=
    (Measure.addHaar_closedBall_ae_eq_ball volume (0 : E₁) (r / 2)).compl
  have hint_ball : IntegrableOn (fun y : E₁ ↦ (‖y‖ ^ q)⁻¹) (Metric.ball (0 : E₁) (r / 2))ᶜ
      volume := by
    have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [E₁])
    have h1 : IntegrableOn (fun y : E₁ ↦ ‖y‖ ^ (-q)) (Metric.closedBall (0 : E₁) (r / 2))ᶜ
        volume := by
      rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (half_pos hr),
        finrank_euclideanSpace_fin]
      push_cast; linarith
    exact (h1.congr_set_ae hclosed_ae.symm).congr_fun
      (fun y _ ↦ Real.rpow_neg (norm_nonneg y) q) isOpen_ball.measurableSet.compl
  have hle_sum : ∀ u : Finset {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r},
      (∑ α ∈ u, ∫ y in gridCube h α.1, (‖y‖ ^ q)⁻¹) ≤
        ∫ y in (Metric.ball (0 : E₁) (r / 2))ᶜ, (‖y‖ ^ q)⁻¹ := fun u ↦ by
    have hsub : ∀ α ∈ u, gridCube h α.1 ⊆ (Metric.ball (0 : E₁) (r / 2))ᶜ := fun α _ y hy ↦ by
      have hge : r ≤ ‖gridPoint h α.1‖ := by simpa [mem_ball_zero_iff] using α.2
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      exact (div_le_div_of_nonneg_right hge zero_le_two).trans
        (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh.le hy)
    have hdisj : Set.Pairwise (↑u) (Disjoint on fun α :
        {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 r} ↦ gridCube h α.1) :=
      fun _ _ _ _ hne ↦ pairwise_disjoint_gridCube hh fun h ↦ hne (Subtype.ext h)
    rw [← integral_biUnion_finset u (fun α _ ↦ measurableSet_gridCube h α.1) hdisj
      fun α hα ↦ hint_ball.mono_set (hsub α hα)]
    exact setIntegral_mono_set hint_ball
      (ae_of_all _ fun y ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) q))
      (ae_of_all _ (Set.iUnion₂_subset hsub))
  exact ⟨hsum, Real.tsum_le_of_sum_le (fun α ↦ setIntegral_nonneg (measurableSet_gridCube h α.1)
    fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) q)) hle_sum⟩

/-! ### Section 2: Truncation Quadrature Estimates and Main Disproof -/

private lemma abs_inv_cube_sub_inv_cube_le {a b c : ℝ} (hc : 0 < c) (hca : c ≤ a) (hcb : c ≤ b) :
    |(a ^ (3 : ℝ))⁻¹ - (b ^ (3 : ℝ))⁻¹| ≤ 3 * (c ^ (4 : ℝ))⁻¹ * |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hcb hca (le_of_not_ge hab)
  have hderiv : ∀ t ∈ Set.Icc a b, HasDerivWithinAt (fun s : ℝ ↦ s ^ (-3 : ℝ))
      ((-3 : ℝ) * t ^ (-4 : ℝ)) (Set.Icc a b) t := fun t ht ↦ by
    have ht_pos : 0 < t := hc.trans_le (hca.trans ht.1)
    exact (((hasDerivAt_id t).rpow_const (p := -3) (Or.inl ht_pos.ne')).congr_deriv
      (by simp only [id_eq, one_mul, show (-3 : ℝ) - 1 = -4 by ring])).hasDerivWithinAt
  have hbd : ∀ t ∈ Set.Ico a b, ‖(-3 : ℝ) * t ^ (-4 : ℝ)‖ ≤ 3 * (c ^ (4 : ℝ))⁻¹ := fun t ht ↦ by
    have ht_pos : 0 < t := hc.trans_le (hca.trans ht.1)
    have hc_le_t : c ≤ t := hca.trans ht.1
    rw [Real.norm_eq_abs, abs_mul, show |(-3 : ℝ)| = 3 by norm_num,
      abs_of_nonneg (Real.rpow_nonneg ht_pos.le _), ← Real.rpow_neg hc.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hc hc_le_t (by norm_num : (-4 : ℝ) ≤ 0)) (by norm_num)
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbd b (Set.right_mem_Icc.mpr hab)
  have ha_pos : 0 < a := hc.trans_le hca
  have hb_pos : 0 < b := hc.trans_le hcb
  rw [Real.norm_eq_abs, Real.rpow_neg hb_pos.le, Real.rpow_neg ha_pos.le] at hmvt
  rw [abs_sub_comm ((a ^ (3 : ℝ))⁻¹), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  exact hmvt

private lemma oscTrunc_j_le_one (k : ℕ) (z : EuclideanSpace ℝ (Fin 1)) :
    |pLaplaceVec 4 (oscTrunc k z - oscTrunc k 0)| ≤ 1 := by
  have hz := oscTrunc_bounds k z
  rw [(oscTrunc_cont_bdd_zero k).2.2, sub_zero,
    pLaplaceVec_real_of_nonneg (by norm_num) hz.1, show (4 : ℝ) - 1 = 3 by norm_num,
    abs_of_nonneg (Real.rpow_nonneg hz.1 _),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact pow_le_one₀ hz.1 hz.2

private lemma oscTrunc_tail_int_term_le {k : ℕ} {L_k h : ℝ} (hh_pos : 0 < h)
    (hlip : LipschitzWith (Real.toNNReal L_k) (oscTrunc k)) (hL_nn : 0 ≤ L_k)
    (α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)}) :
    |(∫ y in gridCube h α.1,
        pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4)) -
      pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
        tailWeightInt (1 / 2) 4 h α.1| ≤
      3 * L_k * h * ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹ := by
  obtain ⟨ht_cont, _, ht0⟩ := oscTrunc_cont_bdd_zero k
  have hα_ne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0])
  have hq_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ (3 : ℝ))⁻¹)
      (gridCube h α.1) volume :=
    integrableOn_inv_norm_rpow_gridCube hh_pos hα_ne 3
  have hint_f : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦
      pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) * (‖y‖ ^ (3 : ℝ))⁻¹)
      (gridCube h α.1) volume := by
    refine hq_int.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (((continuous_pLaplaceVec (by norm_num)).comp
        (ht_cont.sub continuous_const)).measurable.mul
        ((continuous_norm.measurable.pow_const _).inv)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
        (oscTrunc_j_le_one k y)
  let cα : ℝ := pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0)
  have hA_eq : (∫ y in gridCube h α.1,
        pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4)) =
      ∫ y in gridCube h α.1, pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) * (‖y‖ ^ (3 : ℝ))⁻¹ :=
    setIntegral_congr_fun (measurableSet_gridCube h α.1) fun y _ ↦ by
      rw [show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num, div_eq_mul_inv]
  have hB_eq : pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
        tailWeightInt (1 / 2) 4 h α.1 =
      ∫ y in gridCube h α.1, cα * (‖y‖ ^ (3 : ℝ))⁻¹ := by
    rw [tailWeightInt_def, Nat.cast_one, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num,
      ← integral_const_mul]
  rw [hA_eq, hB_eq, ← integral_sub hint_f (hq_int.const_mul cα)]
  have hpt : ∀ y ∈ gridCube h α.1,
      ‖pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) * (‖y‖ ^ (3 : ℝ))⁻¹ -
        cα * (‖y‖ ^ (3 : ℝ))⁻¹‖ ≤ (3 * L_k * h) * (‖y‖ ^ (3 : ℝ))⁻¹ := fun y hy ↦ by
    rw [← sub_mul]
    have ha_bd := oscTrunc_bounds k y
    have hb_bd := oscTrunc_bounds k (gridPoint h α.1)
    have hfy_eq : pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) = oscTrunc k y ^ 3 := by
      rw [ht0, sub_zero, pLaplaceVec_real_of_nonneg (by norm_num) ha_bd.1,
        show (4 : ℝ) - 1 = 3 by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hcα_eq : cα = oscTrunc k (gridPoint h α.1) ^ 3 := by
      dsimp [cα]; rw [zero_add, ht0, sub_zero,
        pLaplaceVec_real_of_nonneg (by norm_num) hb_bd.1,
        show (4 : ℝ) - 1 = 3 by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hcube : |oscTrunc k y ^ 3 - oscTrunc k (gridPoint h α.1) ^ 3| ≤
        3 * |oscTrunc k y - oscTrunc k (gridPoint h α.1)| := by
      rw [show oscTrunc k y ^ 3 - oscTrunc k (gridPoint h α.1) ^ 3 =
          (oscTrunc k y - oscTrunc k (gridPoint h α.1)) *
            (oscTrunc k y ^ 2 + oscTrunc k y * oscTrunc k (gridPoint h α.1) +
              oscTrunc k (gridPoint h α.1) ^ 2) by ring, abs_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have hquad_nn : 0 ≤ oscTrunc k y ^ 2 + oscTrunc k y * oscTrunc k (gridPoint h α.1) +
          oscTrunc k (gridPoint h α.1) ^ 2 := by
        nlinarith [ha_bd.1, hb_bd.1]
      rw [abs_of_nonneg hquad_nn]
      nlinarith [ha_bd.1, ha_bd.2, hb_bd.1, hb_bd.2]
    have hdiff_lip : |oscTrunc k y - oscTrunc k (gridPoint h α.1)| ≤ L_k * h := by
      have h1 := hlip.dist_le_mul y (gridPoint h α.1)
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hL_nn] at h1
      have h2 : ‖y - gridPoint h α.1‖ ≤ h := by
        have hsub := norm_sub_gridPoint_le_of_mem_gridCube hy
        rw [Nat.cast_one, Real.sqrt_one] at hsub
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL_nn)
    rw [Real.norm_eq_abs, abs_mul, hfy_eq, hcα_eq,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
    exact mul_le_mul_of_nonneg_right (hcube.trans (by linarith))
      (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (hint_f.sub (hq_int.const_mul cα)).norm
      (hq_int.const_mul (3 * L_k * h)) (measurableSet_gridCube h α.1)
      (fun y hy ↦ hpt y hy)).trans_eq ?_)
  rw [integral_const_mul]

private lemma oscTrunc_tail_mid_term_le {h : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 8)
    (α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)}) :
    |tailWeightInt (1 / 2) 4 h α.1 - tailWeightMid (1 / 2) 4 h α.1| ≤
      (243 / 2 : ℝ) * h * ∫ y in gridCube h α.1, (‖y‖ ^ (4 : ℝ))⁻¹ := by
  have hα_ne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0])
  have hq4_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ (4 : ℝ))⁻¹)
      (gridCube h α.1) volume := integrableOn_inv_norm_rpow_gridCube hh_pos hα_ne 4
  have hq3_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 1) ↦ (‖y‖ ^ (3 : ℝ))⁻¹)
      (gridCube h α.1) volume := integrableOn_inv_norm_rpow_gridCube hh_pos hα_ne 3
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 1))) (gridCube h α.1) ≠ ⊤ := by
    rw [volume_gridCube hh_pos.le]; exact ENNReal.ofReal_ne_top
  have htw_int_eq : tailWeightInt (1 / 2) 4 h α.1 =
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹ := by
    rw [tailWeightInt_def, Nat.cast_one, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num]
  have htw_mid_eq : tailWeightMid (1 / 2) 4 h α.1 =
      ∫ _ in gridCube h α.1, (‖gridPoint h α.1‖ ^ (3 : ℝ))⁻¹ := by
    rw [tailWeightMid_def, Nat.cast_one, setIntegral_const, smul_eq_mul,
      volume_real_gridCube hh_pos.le α.1, pow_one, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num,
      div_eq_mul_inv, mul_comm]
  rw [htw_int_eq, htw_mid_eq, ← integral_sub hq3_int (integrableOn_const hfin)]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (hq3_int.sub (integrableOn_const hfin)).norm (hq4_int.const_mul ((243 / 2 : ℝ) * h))
    (measurableSet_gridCube h α.1) fun y hy ↦ ?_).trans_eq (integral_const_mul _ _))
  have hyα_ge : (1 / 8 : ℝ) ≤ ‖gridPoint h α.1‖ := by simpa [mem_ball_zero_iff] using α.2
  have hy_dist : ‖y - gridPoint h α.1‖ ≤ h / 2 := by
    have h1 := norm_sub_gridPoint_le_of_mem_gridCube hy
    rw [Nat.cast_one, Real.sqrt_one] at h1; linarith
  have hy_lo : (1 / 16 : ℝ) ≤ ‖y‖ :=
    (by linarith [hyα_ge] : (1 / 16 : ℝ) ≤ ‖gridPoint h α.1‖ / 2).trans
      (norm_gridPoint_div_two_le_norm_of_mem_gridCube hh_pos.le hy)
  have hc_pos : 0 < ‖y‖ / 3 := by linarith
  have hy_le_3y : ‖y‖ / 3 ≤ ‖gridPoint h α.1‖ := by
    calc ‖y‖ / 3 = (‖gridPoint h α.1 + (y - gridPoint h α.1)‖) / 3 := by congr 2; abel
      _ ≤ (‖gridPoint h α.1‖ + ‖y - gridPoint h α.1‖) / 3 :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
      _ ≤ (‖gridPoint h α.1‖ + (1 / 2) * (1 / 8 : ℝ)) / 3 := by linarith [hh_le]
      _ ≤ ‖gridPoint h α.1‖ := by linarith [hyα_ge]
  have hmvt := abs_inv_cube_sub_inv_cube_le hc_pos (by linarith : ‖y‖ / 3 ≤ ‖y‖) hy_le_3y
  have hdiv4 : ((‖y‖ / 3) ^ (4 : ℝ))⁻¹ = 81 * (‖y‖ ^ (4 : ℝ))⁻¹ := by
    rw [div_eq_mul_inv, Real.mul_rpow (norm_nonneg y) (by norm_num), mul_inv,
      show ((3 : ℝ)⁻¹ ^ (4 : ℝ))⁻¹ = 81 by norm_num, mul_comm]
  have hnorm_diff : |‖y‖ - ‖gridPoint h α.1‖| ≤ h / 2 :=
    (abs_norm_sub_norm_le y (gridPoint h α.1)).trans hy_dist
  rw [Real.norm_eq_abs]
  rw [hdiv4] at hmvt
  calc |(‖y‖ ^ (3 : ℝ))⁻¹ - (‖gridPoint h α.1‖ ^ (3 : ℝ))⁻¹|
      ≤ 3 * (81 * (‖y‖ ^ (4 : ℝ))⁻¹) * |‖y‖ - ‖gridPoint h α.1‖| := hmvt
    _ ≤ 3 * (81 * (‖y‖ ^ (4 : ℝ))⁻¹) * (h / 2) :=
        mul_le_mul_of_nonneg_left hnorm_diff (by positivity)
    _ = (243 / 2 : ℝ) * h * (‖y‖ ^ (4 : ℝ))⁻¹ := by ring

private lemma summable_oscTrunc_tail_pieces (k : ℕ) {h : ℝ} (hh_pos : 0 < h)
    (hsum3 : Summable fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹) :
    Summable (fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      ∫ y in gridCube h α.1,
        pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4)) ∧
    Summable (fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
        tailWeightInt (1 / 2) 4 h α.1) ∧
    Summable (fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
        tailWeightMid (1 / 2) 4 h α.1) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  obtain ⟨ht_cont, _, _⟩ := oscTrunc_cont_bdd_zero k
  refine ⟨?_, ?_, ?_⟩
  · refine Summable.of_norm_bounded hsum3 fun α ↦ ?_
    have hα_ne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0])
    have hq_int : IntegrableOn (fun y : E₁ ↦ (‖y‖ ^ (3 : ℝ))⁻¹) (gridCube h α.1) volume :=
      integrableOn_inv_norm_rpow_gridCube hh_pos hα_ne 3
    have hint_f : IntegrableOn (fun y : E₁ ↦
        pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4))
        (gridCube h α.1) volume := by
      refine hq_int.mono' ?_ (ae_of_all _ fun y ↦ ?_)
      · exact (((continuous_pLaplaceVec (by norm_num)).comp
          (ht_cont.sub continuous_const)).measurable.div
          (continuous_norm.measurable.pow_const _)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num, div_eq_mul_inv, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
        exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
          (oscTrunc_j_le_one k y)
    refine (norm_integral_le_integral_norm _).trans (integral_mono hint_f.norm hq_int fun y ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num, div_eq_mul_inv, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))]
    exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg y) _))
      (oscTrunc_j_le_one k y)
  · refine Summable.of_norm_bounded hsum3 fun α ↦ ?_
    rw [tailWeightInt_def, Nat.cast_one, show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (setIntegral_nonneg (measurableSet_gridCube h α.1)
        fun _ _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _))]
    exact mul_le_of_le_one_left (setIntegral_nonneg (measurableSet_gridCube h α.1) fun _ _ ↦
      inv_nonneg.mpr (Real.rpow_nonneg (norm_nonneg _) _)) (oscTrunc_j_le_one k _)
  · refine Summable.of_norm_bounded
      (hsum3.mul_left ((1 + Real.sqrt (1 : ℕ) / 2) ^ ((1 : ℝ) + (1 / 2) * 4))) fun α ↦ ?_
    have hα_ne : α.1 ≠ 0 := fun h0 ↦ α.2 (by simp [h0])
    have htw_le : tailWeightMid (1 / 2) 4 h α.1 ≤
        (1 + Real.sqrt (1 : ℕ) / 2) ^ ((1 : ℝ) + (1 / 2) * 4) *
          ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹ := by
      have h1 := tailWeightMid_le_mul_tailWeightInt (d := 1) (s := 1 / 2) (p := 4)
        hh_pos (by norm_num) hα_ne
      simpa only [tailWeightInt_def, Nat.cast_one,
        show (1 : ℝ) + (1 / 2) * 4 = 3 by norm_num] using h1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tailWeightMid_nonneg hh_pos.le _ _ _)]
    exact (mul_le_of_le_one_left (tailWeightMid_nonneg hh_pos.le _ _ _)
      (oscTrunc_j_le_one k _)).trans htw_le

private lemma abs_tilingTailIntegral_sub_discreteTailSumInt_oscTrunc_bound
    (k : ℕ) {h L_k C_v3 : ℝ} (hh_pos : 0 < h)
    (hlip : LipschitzWith (Real.toNNReal L_k) (oscTrunc k)) (hL_nn : 0 ≤ L_k)
    (hsum3 : Summable fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹)
    (htsum3 : (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)},
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹) ≤ C_v3) :
    |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤ 3 * C_v3 * (L_k * h) := by
  obtain ⟨ht_cont, ht_bdd, _⟩ := oscTrunc_cont_bdd_zero k
  have htil_eq := tilingTailIntegral_eq_tsum_gridCube_fin1 (s := 1 / 2) (p := 4) (by norm_num)
    (by norm_num) hh_pos (by norm_num : (0 : ℝ) < 1 / 8) ht_cont.aestronglyMeasurable ht_bdd
  obtain ⟨hsum_A, hsum_B, _⟩ := summable_oscTrunc_tail_pieces k hh_pos hsum3
  let A : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} → ℝ := fun α ↦
    ∫ y in gridCube h α.1,
      pLaplaceVec 4 (oscTrunc k y - oscTrunc k 0) / ‖y‖ ^ ((1 : ℝ) + (1 / 2) * 4)
  let B : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} → ℝ := fun α ↦
    pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
      tailWeightInt (1 / 2) 4 h α.1
  have hsub_eq : tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 = ∑' α, (A α - B α) := by
    rw [htil_eq, discreteTailSumInt_def]; exact (hsum_A.tsum_sub hsum_B).symm
  have hterm_bd : ∀ α, ‖A α - B α‖ ≤ 3 * L_k * h * ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹ :=
    fun α ↦ by rw [Real.norm_eq_abs]; exact oscTrunc_tail_int_term_le hh_pos hlip hL_nn α
  have hnorm_sum : Summable (fun α ↦ ‖A α - B α‖) := (hsum_A.sub hsum_B).norm
  have htsum_bd := Summable.tsum_le_tsum hterm_bd hnorm_sum (hsum3.mul_left _)
  rw [tsum_mul_left] at htsum_bd
  rw [hsub_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (htsum_bd.trans ((mul_le_mul_of_nonneg_left htsum3 (by positivity)).trans_eq (by ring)))

private lemma abs_discreteTailSumInt_sub_discreteTailSumMid_oscTrunc_bound
    (k : ℕ) {h C_v4 : ℝ} (hh_pos : 0 < h) (hh_le : h ≤ 1 / 8)
    (hsum3 : Summable fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹)
    (hsum4 : Summable fun α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} ↦
      ∫ y in gridCube h α.1, (‖y‖ ^ (4 : ℝ))⁻¹)
    (htsum4 : (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)},
      ∫ y in gridCube h α.1, (‖y‖ ^ (4 : ℝ))⁻¹) ≤ C_v4) :
    |discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumMid (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤ (243 / 2 : ℝ) * C_v4 * h := by
  obtain ⟨_, hsum_B, hsum_M⟩ := summable_oscTrunc_tail_pieces k hh_pos hsum3
  let B : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} → ℝ := fun α ↦
    pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
      tailWeightInt (1 / 2) 4 h α.1
  let M : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)} → ℝ := fun α ↦
    pLaplaceVec 4 (oscTrunc k (0 + gridPoint h α.1) - oscTrunc k 0) *
      tailWeightMid (1 / 2) 4 h α.1
  have hsub_eq : discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumMid (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 = ∑' α, (B α - M α) := by
    rw [discreteTailSumInt_def, discreteTailSumMid_def]; exact (hsum_B.tsum_sub hsum_M).symm
  have hterm_bd : ∀ α, ‖B α - M α‖ ≤
      (243 / 2 : ℝ) * h * ∫ y in gridCube h α.1, (‖y‖ ^ (4 : ℝ))⁻¹ := fun α ↦ by
    rw [Real.norm_eq_abs]; dsimp only [B, M]; rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (oscTrunc_j_le_one k _)).trans
      (oscTrunc_tail_mid_term_le hh_pos hh_le α)
  have hnorm_sum : Summable (fun α ↦ ‖B α - M α‖) := (hsum_B.sub hsum_M).norm
  have htsum_bd := Summable.tsum_le_tsum hterm_bd hnorm_sum (hsum4.mul_left _)
  rw [tsum_mul_left] at htsum_bd
  rw [hsub_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    (htsum_bd.trans ((mul_le_mul_of_nonneg_left htsum4 (by positivity)).trans_eq (by ring)))

private lemma abs_tilingTailIntegral_sub_discreteTailSum_oscTrunc_le :
    ∃ K_err > 0, ∀ k : ℕ, 1 ≤ k →
      let h := (oscFreq k)⁻¹
      |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
        discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤
          K_err * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) ∧
      |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
        discreteTailSumMid (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤
          K_err * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
  let E₁ := EuclideanSpace ℝ (Fin 1)
  obtain ⟨C_lip_nn, hClip_pos, hlip_all⟩ := exists_lipschitz_oscTrunc
  let C_lip : ℝ := (C_lip_nn : ℝ)
  have hClip_real : 0 < C_lip := NNReal.coe_pos.mpr hClip_pos
  let C_v3 : ℝ := ((volume : Measure E₁).real (Metric.ball 0 1) / 2) * (1 / 16 : ℝ) ^ (-2 : ℝ)
  let C_v4 : ℝ := ((volume : Measure E₁).real (Metric.ball 0 1) / 3) * (1 / 16 : ℝ) ^ (-3 : ℝ)
  let K_err : ℝ := 3 * C_lip * C_v3 + (243 / 2 : ℝ) * C_v4 + 1
  have hcv3 : 0 ≤ C_v3 := by
    have := measureReal_nonneg (μ := (volume : Measure E₁)) (s := Metric.ball 0 1); positivity
  have hcv4 : 0 ≤ C_v4 := by
    have := measureReal_nonneg (μ := (volume : Measure E₁)) (s := Metric.ball 0 1); positivity
  refine ⟨K_err, by dsimp [K_err]; positivity, fun k hk ↦ ?_⟩
  let h : ℝ := (oscFreq k)⁻¹
  have hh_pos : 0 < h := by dsimp [h]; rw [oscFreq_def]; positivity
  have hh_le_eighth : h ≤ 1 / 8 := by
    have hp : (8 : ℝ) ≤ oscFreq k := by
      rw [oscFreq_def]
      exact (by norm_num : (8 : ℝ) ≤ 2 ^ 3).trans (pow_le_pow_right₀ (by norm_num) (by nlinarith))
    rw [one_div]; exact inv_anti₀ (by norm_num) hp
  obtain ⟨hsum3, htsum3⟩ := summable_and_tsum_gridCube_inv_norm_rpow_le (q := 3) (by norm_num)
    hh_pos (by norm_num : (0 : ℝ) < 1 / 8)
  obtain ⟨hsum4, htsum4⟩ := summable_and_tsum_gridCube_inv_norm_rpow_le (q := 4) (by norm_num)
    hh_pos (by norm_num : (0 : ℝ) < 1 / 8)
  have htsum3_cv : (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)},
      ∫ y in gridCube h α.1, (‖y‖ ^ (3 : ℝ))⁻¹) ≤ C_v3 := by
    have hint3 := integral_inv_norm_rpow_compl_ball_fin1 (q := 2) (R := 1 / 16)
      (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 2 = 3 by norm_num] at hint3
    rw [show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] at htsum3
    exact htsum3.trans_eq hint3
  have htsum4_cv : (∑' α : {α : Fin 1 → ℤ // gridPoint h α ∉ Metric.ball 0 (1 / 8)},
      ∫ y in gridCube h α.1, (‖y‖ ^ (4 : ℝ))⁻¹) ≤ C_v4 := by
    have hint4 := integral_inv_norm_rpow_compl_ball_fin1 (q := 3) (R := 1 / 16)
      (by norm_num) (by norm_num)
    rw [show (1 : ℝ) + 3 = 4 by norm_num] at hint4
    rw [show (1 / 8 : ℝ) / 2 = 1 / 16 by norm_num] at htsum4
    exact htsum4.trans_eq hint4
  let L_k : ℝ := C_lip * (k : ℝ) * (2 : ℝ) ^ (6 * k ^ 2)
  have hL_nn : 0 ≤ L_k := by dsimp [L_k]; positivity
  have hlip_k : LipschitzWith (Real.toNNReal L_k) (oscTrunc k) := by
    have h1 := hlip_all k hk
    have heq : C_lip_nn * (k : ℝ≥0) * (2 : ℝ≥0) ^ (6 * k ^ 2) = Real.toNNReal L_k := by
      rw [← NNReal.coe_inj, Real.coe_toNNReal _ hL_nn]; push_cast; rfl
    rwa [heq] at h1
  have hAB_sum := abs_tilingTailIntegral_sub_discreteTailSumInt_oscTrunc_bound
    k hh_pos hlip_k hL_nn hsum3 htsum3_cv
  have hBM_sum := abs_discreteTailSumInt_sub_discreteTailSumMid_oscTrunc_bound
    k hh_pos hh_le_eighth hsum3 hsum4 htsum4_cv
  have hL_prod : L_k * h ≤ C_lip * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
    have hpow : (2 : ℝ) ^ (6 * k ^ 2) * h = (2 : ℝ) ^ (-12 * (k : ℝ) - 6) := by
      dsimp [h]; rw [oscFreq_def]
      rw [← Real.rpow_natCast (2 : ℝ) (6 * k ^ 2), ← Real.rpow_natCast (2 : ℝ) (6 * (k + 1) ^ 2),
        ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; push_cast; ring
    have hle := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -12 * (k : ℝ) - 6 ≤ -12 * (k : ℝ))
    calc L_k * h = C_lip * (k : ℝ) * ((2 : ℝ) ^ (6 * k ^ 2) * h) := by dsimp [L_k]; ring
      _ ≤ C_lip * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (hpow ▸ hle) (by positivity)
  have hh_pow : h ≤ (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hpow_le : h ≤ (2 : ℝ) ^ (-12 * (k : ℝ)) := by
      dsimp [h]; rw [oscFreq_def]
      rw [← Real.rpow_natCast (2 : ℝ) (6 * (k + 1) ^ 2), ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hk_sq : 12 * k ≤ 6 * (k + 1) ^ 2 := by nlinarith
      have hcast : (12 : ℝ) * (k : ℝ) ≤ ((6 * (k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk_sq
      linarith
    exact hpow_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) hk_ge1)
  have hInt_bd : |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤
      K_err * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
    refine hAB_sum.trans ((mul_le_mul_of_nonneg_left hL_prod (by positivity)).trans ?_)
    rw [show 3 * C_v3 * (C_lip * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ))) =
        (3 * C_lip * C_v3) * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [K_err]; linarith) (Nat.cast_nonneg k))
      (Real.rpow_nonneg (by norm_num) _)
  have hMid_bd : |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h (1 / 8) 0 -
      discreteTailSumMid (1 / 2) 4 (oscTrunc k) h (1 / 8) 0| ≤
      K_err * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
    refine (abs_sub_le _ (discreteTailSumInt (1 / 2) 4 (oscTrunc k) h (1 / 8) 0) _).trans ?_
    refine (add_le_add (hAB_sum.trans (mul_le_mul_of_nonneg_left hL_prod (by positivity)))
      (hBM_sum.trans (mul_le_mul_of_nonneg_left hh_pow (by positivity)))).trans ?_
    rw [show 3 * C_v3 * (C_lip * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ))) +
        (243 / 2 : ℝ) * C_v4 * ((k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ))) =
        (3 * C_lip * C_v3 + (243 / 2 : ℝ) * C_v4) * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by dsimp [K_err]; linarith) (Nat.cast_nonneg k))
      (Real.rpow_nonneg (by norm_num) _)
  exact ⟨hInt_bd, hMid_bd⟩

private lemma oscProfile_tail_no_O_h
    (D : (EuclideanSpace ℝ (Fin 1) → ℝ) → ℝ → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ)
    (hD_eq : ∀ k : ℕ,
      D oscProfile (oscFreq k)⁻¹ (1 / 8) 0 = D (oscTrunc k) (oscFreq k)⁻¹ (1 / 8) 0)
    (K_err : ℝ)
    (hK_err : ∀ k : ℕ, 1 ≤ k →
      |tilingTailIntegral (1 / 2) 4 (oscTrunc k) (oscFreq k)⁻¹ (1 / 8) 0 -
        D (oscTrunc k) (oscFreq k)⁻¹ (1 / 8) 0| ≤
        K_err * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)))
    {h_max : ℝ} (hh_max : (1 / 32 : ℝ) ≤ h_max) :
    ¬ ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ h_max →
      |tilingTailIntegral (1 / 2) 4 oscProfile h (1 / 8) 0 - D oscProfile h (1 / 8) 0| ≤
        C * h := by
  rintro ⟨C, hC_pos, hbd⟩
  let k : ℕ := ⌈16384 * (|K_err| + C)⌉₊ + 1
  have hk1 : 1 ≤ k := by omega
  have hk_gt : 16384 * (|K_err| + C) < (k : ℝ) := by
    have hceil := Nat.le_ceil (16384 * (|K_err| + C))
    have : (⌈16384 * (|K_err| + C)⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    linarith
  have hk_pow : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hKC_lt : (|K_err| + C) * ((2 : ℝ) ^ k)⁻¹ < 1 / 16384 := by
    have h1 : 16384 * (|K_err| + C) < (2 : ℝ) ^ k := hk_gt.trans hk_pow
    rw [lt_div_iff₀ (by norm_num)]
    calc (|K_err| + C) * ((2 : ℝ) ^ k)⁻¹ * 16384 = (16384 * (|K_err| + C)) * ((2 : ℝ) ^ k)⁻¹ := by
          ring
      _ < (2 : ℝ) ^ k * ((2 : ℝ) ^ k)⁻¹ := mul_lt_mul_of_pos_right h1 (inv_pos.mpr h2k_pos)
      _ = 1 := mul_inv_cancel₀ h2k_pos.ne'
  let h₀ : ℝ := (oscFreq k)⁻¹
  have hh₀_pos : 0 < h₀ := by dsimp [h₀]; rw [oscFreq_def]; positivity
  have hh₀_le : h₀ ≤ h_max := by
    have hp : (32 : ℝ) ≤ oscFreq k := by
      rw [oscFreq_def]
      exact (by norm_num : (32 : ℝ) ≤ 2 ^ 5).trans
        (pow_le_pow_right₀ (by norm_num) (by nlinarith))
    calc h₀ = (oscFreq k)⁻¹ := rfl
      _ ≤ (32 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp
      _ = 1 / 32 := by norm_num
      _ ≤ h_max := hh_max
  have hspec := hbd hh₀_pos hh₀_le
  have htail_lo := tilingTailIntegral_oscTail_lower k hk1
  have htail_rewrite : (1 / 256 : ℝ) * (4 : ℝ) ^ (-3 * ((k + 1 : ℕ) : ℝ)) =
      (1 / 16384 : ℝ) * (2 : ℝ) ^ (-6 * (k : ℝ)) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
      show (2 : ℝ) * (-3 * ((k + 1 : ℕ) : ℝ)) = -6 + -6 * (k : ℝ) by push_cast; ring,
      Real.rpow_add (by norm_num), show (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 by norm_num]
    ring
  rw [htail_rewrite] at htail_lo
  have hh_pow : h₀ ≤ (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hpow_le : h₀ ≤ (2 : ℝ) ^ (-12 * (k : ℝ)) := by
      dsimp [h₀]; rw [oscFreq_def]
      rw [← Real.rpow_natCast (2 : ℝ) (6 * (k + 1) ^ 2), ← Real.rpow_neg (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hk_sq : 12 * k ≤ 6 * (k + 1) ^ 2 := by nlinarith
      have hcast : (12 : ℝ) * (k : ℝ) ≤ ((6 * (k + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hk_sq
      linarith
    exact hpow_le.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) hk_ge1)
  have hk_exp : (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) ≤
      ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-6 * (k : ℝ)) := by
    have h1 : (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) ≤
        (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by norm_num) _)
      simpa [Real.rpow_natCast] using hk_pow.le
    rw [← Real.rpow_add (by norm_num)] at h1
    have h2 : (2 : ℝ) ^ ((k : ℝ) + -12 * (k : ℝ)) ≤ (2 : ℝ) ^ (-(k : ℝ) + -6 * (k : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by linarith [show (1 : ℝ) ≤ k by exact_mod_cast hk1])
    refine h1.trans (h2.trans_eq ?_)
    rw [Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
  have hsplit_eq := tilingTailIntegral_oscProfile_eq_add k
  have hrem : |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h₀ (1 / 8) 0 -
      D (oscTrunc k) h₀ (1 / 8) 0| ≤ |K_err| * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) :=
    (hK_err k hk1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K_err) (Nat.cast_nonneg k))
      (Real.rpow_nonneg (by norm_num) _))
  have htri : tilingTailIntegral (1 / 2) 4 (oscTail k) h₀ (1 / 8) 0 ≤
      |tilingTailIntegral (1 / 2) 4 oscProfile h₀ (1 / 8) 0 - D oscProfile h₀ (1 / 8) 0| +
        |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h₀ (1 / 8) 0 -
          D (oscTrunc k) h₀ (1 / 8) 0| := by
    rw [hsplit_eq, hD_eq k]
    refine (le_abs_self _).trans ?_
    conv_lhs =>
      rw [show tilingTailIntegral (1 / 2) 4 (oscTail k) h₀ (1 / 8) 0 =
        (tilingTailIntegral (1 / 2) 4 (oscTrunc k) h₀ (1 / 8) 0 +
          tilingTailIntegral (1 / 2) 4 (oscTail k) h₀ (1 / 8) 0 -
          D (oscTrunc k) h₀ (1 / 8) 0) -
        (tilingTailIntegral (1 / 2) 4 (oscTrunc k) h₀ (1 / 8) 0 -
          D (oscTrunc k) h₀ (1 / 8) 0) by ring]
    exact abs_sub _ _
  have hupper :
      |tilingTailIntegral (1 / 2) 4 oscProfile h₀ (1 / 8) 0 - D oscProfile h₀ (1 / 8) 0| +
        |tilingTailIntegral (1 / 2) 4 (oscTrunc k) h₀ (1 / 8) 0 -
          D (oscTrunc k) h₀ (1 / 8) 0| ≤
      (|K_err| + C) * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-6 * (k : ℝ)) := by
    calc _ ≤ C * h₀ + |K_err| * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) := add_le_add hspec hrem
      _ ≤ C * ((k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ))) +
            |K_err| * (k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hh_pow hC_pos.le) le_rfl
      _ = (|K_err| + C) * ((k : ℝ) * (2 : ℝ) ^ (-12 * (k : ℝ))) := by ring
      _ ≤ (|K_err| + C) * (((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-6 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hk_exp (by positivity)
      _ = (|K_err| + C) * ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ (-6 * (k : ℝ)) := by ring
  have hcontra : (1 / 16384 : ℝ) * (2 : ℝ) ^ (-6 * (k : ℝ)) <
      (1 / 16384 : ℝ) * (2 : ℝ) ^ (-6 * (k : ℝ)) :=
    (htail_lo.trans htri).trans_lt (hupper.trans_lt
      (mul_lt_mul_of_pos_right hKC_lt (Real.rpow_pos_of_pos (by norm_num) _)))
  exact lt_irrefl _ hcontra

/-- Counterexample in dimension `d = 1` at `p = 4`, `s = 1 / 2` (in the supercritical range
`p ≥ 2` and `p ≥ 2 / (1 - s)`): there exists a globally `C^∞` and globally bounded profile
`φ ∈ C_b^4(B_{1/2}(0)) ∩ C^∞(ℝ) ∩ L^∞(ℝ)` for which `|tilingTailIntegral - discreteTailSum|` fails
`O(h)` as `h → 0⁺` for both `discreteTailSumInt` and `discreteTailSumMid` when global Lipschitz
regularity is omitted. -/
theorem not_estT1_without_global_lipschitz :
    let E₁ := EuclideanSpace ℝ (Fin 1)
    ∃ φ : E₁ → ℝ,
      IsBoundedContDiffOn 4 (Metric.ball (0 : E₁) (1 / 2)) φ ∧
        ContDiff ℝ (⊤ : ℕ∞) φ ∧
        BddAbove ((fun z : E₁ ↦ |φ z|) '' Set.univ) ∧
        (¬ ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ (1 / 8 : ℝ) / 4 →
          |tilingTailIntegral (1 / 2) 4 φ h (1 / 8) 0 -
            discreteTailSumInt (1 / 2) 4 φ h (1 / 8) 0| ≤ C * h) ∧
        (¬ ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ (1 / 8 : ℝ) / (4 * Real.sqrt (1 : ℕ)) →
          |tilingTailIntegral (1 / 2) 4 φ h (1 / 8) 0 -
            discreteTailSumMid (1 / 2) 4 φ h (1 / 8) 0| ≤ C * h) := by
  intro E₁
  have hbdd : BddAbove ((fun z : E₁ ↦ |oscProfile z|) '' Set.univ) :=
    ⟨1, by rintro _ ⟨z, _, rfl⟩; dsimp only
           rw [abs_of_nonneg (oscProfile_bounds z).1]; exact (oscProfile_bounds z).2⟩
  obtain ⟨K_err, _, hK⟩ := abs_tilingTailIntegral_sub_discreteTailSum_oscTrunc_le
  refine ⟨oscProfile, isBoundedContDiffOn_of_contDiff_of_isBounded Metric.isBounded_ball
      (oscProfile_contDiff.of_le (by simp)), oscProfile_contDiff, hbdd, ?_, ?_⟩
  · exact oscProfile_tail_no_O_h (discreteTailSumInt (1 / 2) 4)
      (fun k ↦ (discreteTailSum_oscProfile_eq_oscTrunc k (1 / 8)).1)
      K_err (fun k hk ↦ (hK k hk).1) (by norm_num)
  · exact oscProfile_tail_no_O_h (discreteTailSumMid (1 / 2) 4)
      (fun k ↦ (discreteTailSum_oscProfile_eq_oscTrunc k (1 / 8)).2)
      K_err (fun k hk ↦ (hK k hk).2) (by rw [Nat.cast_one, Real.sqrt_one]; norm_num)

end Papers.arxiv_2303_02502

end
