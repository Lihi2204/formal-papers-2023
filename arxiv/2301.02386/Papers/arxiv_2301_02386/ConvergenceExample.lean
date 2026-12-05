/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Bui, Zichao Di, "A Stochastic ADMM
   Algorithm for Large-Scale Ptychography with Weighted Difference of Anisotropic and Isotropic
   Total Variation", arXiv:2301.02386 (v1), https://arxiv.org/abs/2301.02386, DOI:
   https://doi.org/10.1088/1361-6420/ad2cfa. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02386.Convergence

import Mathlib.Analysis.PSeries

/-!
# Joint Non-Vacuity Witness for KKT Subsequential Convergence

Concrete intended-domain instantiation verifying joint satisfiability of all hypotheses of
`kkt_subsequential_convergence` simultaneously across both `.agm` and `.ipm` fidelity metrics on a
4-scan `2 × 2` ptychographic grid (`m = 1, n = 2, N = 4, b = 2`) with positive measurements
`d j k = 1`, `α = 1 / 2`, harmonic step sizes `δ t = 1 / (20 * (t + 1))`, and unbiased SGD
estimators `(4 • omegaSGDEstimator, 2 • zSGDEstimator)` (`arXiv:2301.02386v1`,
`main.tex`, Section 3).

## Main declarations

- `exists_nonempty_kkt_convergence_witness`
- `kkt_subsequential_convergence_on_grid`
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

section ConvergenceExample

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private lemma fin11_eq_zero (k : Fin (1 * 1)) : k = 0 := Fin.ext (by omega)

private def witnessS : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ :=
  fun j ↦ Matrix.of fun _ q ↦ if q.val = j.val then 1 else 0

private def witnessD : Fin 4 → Fin (1 * 1) → ℝ := fun _ _ ↦ 1

private noncomputable def witnessDelta : ℕ → ℝ := fun t ↦ 1 / (20 * ((t : ℝ) + 1))

private noncomputable def witnessGOmega : ℕ → OmegaEstimator 1 2 4 :=
  fun _ B u ω _ z Λ _ ↦ (4 : ℝ) • omegaSGDEstimator 1 2 4 witnessS 1 2 B u ω z Λ

private noncomputable def witnessGZ : ℕ → ZEstimator 1 2 4 :=
  fun _ B u ω v z Λ y ↦ (2 : ℝ) • zSGDEstimator 1 2 4 witnessS 1 1 B u ω v z Λ y

private def witnessBatch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4) := fun t ω₀ ↦ ω₀ t

private def witnessOmega0 : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ 1

private def witnessZ0 : EuclideanSpace ℂ (Fin (2 * 2)) := WithLp.toLp 2 fun _ ↦ 1

private noncomputable def witnessW0 : EuclideanSpace ℂ (Fin (1 * 1)) :=
  dftEquiv 1 (probeMaskMul (witnessS 0) witnessOmega0 witnessZ0)

private noncomputable def witnessPt0 : ADMMPoint 1 2 4 :=
  ⟨WithLp.toLp 2 fun _ ↦ witnessW0, witnessOmega0, grad2D 2 witnessZ0,
    witnessZ0, 0, grad2D 2 witnessZ0⟩

private lemma witnessS_mask (j : Fin 4) : IsBinarySubwindowMask (witnessS j) := by
  refine ⟨fun _ _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · dsimp [witnessS]; split_ifs <;> simp
  · dsimp [witnessS]
    rw [Finset.sum_eq_single ⟨j.val, j.isLt⟩
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim)
      (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
    simp
  · dsimp [witnessS]; rw [Fintype.sum_unique]; split_ifs <;> norm_num

private lemma witnessS_cov : FullScanCoverage witnessS := fun i ↦
  ⟨⟨i.val, i.isLt⟩, by dsimp [witnessS]; rw [Fintype.sum_unique]; simp⟩

private lemma witness_pm_const (j : Fin 4) :
    probeMaskMul (witnessS j) witnessOmega0 witnessZ0 =
      probeMaskMul (witnessS 0) witnessOmega0 witnessZ0 := by
  have hsum : ∀ a : Fin 4,
      (∑ q : Fin (2 * 2), ((if q.val = a.val then (1 : ℝ) else 0 : ℝ) : ℂ)) = 1 := fun a ↦ by
    rw [← Complex.ofReal_sum, Finset.sum_eq_single ⟨a.val, a.isLt⟩
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim) (by simp)]
    simp
  ext p
  simp only [probeMaskMul_apply, maskMul_apply, witnessOmega0, witnessZ0, witnessS,
    Matrix.of_apply, mul_one]
  rw [hsum j, hsum 0]

private lemma witnessW0_norm : ‖witnessW0‖ = 1 := by
  have hpm0 : ‖probeMaskMul (witnessS 0) witnessOmega0 witnessZ0 0‖ = 1 := by
    simp only [probeMaskMul_apply, maskMul_apply, witnessOmega0, witnessZ0, witnessS,
      Matrix.of_apply, mul_one]
    rw [← Complex.ofReal_sum, Finset.sum_eq_single (0 : Fin (2 * 2))
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim) (by simp)]
    simp
  have hpm_sq : ‖probeMaskMul (witnessS 0) witnessOmega0 witnessZ0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
      (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp), hpm0, one_pow]
  have hpm : ‖probeMaskMul (witnessS 0) witnessOmega0 witnessZ0‖ = 1 :=
    le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [hpm_sq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hpm_sq, one_pow]))
  change ‖dftEquiv 1 (probeMaskMul (witnessS 0) witnessOmega0 witnessZ0)‖ = 1
  rw [(dftEquiv 1).norm_map, hpm]

private lemma witnessW0_0_norm : ‖witnessW0 0‖ = 1 := by
  have hsq : ‖witnessW0‖ ^ 2 = ‖witnessW0 0‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
      (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp)]
  nlinarith [norm_nonneg (witnessW0 0), witnessW0_norm]

private lemma witnessW0_ne_zero (k : Fin (1 * 1)) : witnessW0 k ≠ 0 := by
  have hk := fin11_eq_zero k
  subst hk
  exact norm_pos_iff.mp (by linarith [witnessW0_0_norm])

private lemma witnessZ0_grad : grad2D 2 witnessZ0 = 0 := by
  ext c i
  fin_cases c
  · change grad2DX 2 witnessZ0 i = 0
    rw [grad2DX_apply_formula]
    dsimp only
    split_ifs <;> simp [witnessZ0]
  · change grad2DY 2 witnessZ0 i = 0
    rw [grad2DY_apply_formula]
    dsimp only
    split_ifs <;> simp [witnessZ0]

private lemma witness_uUpdate (metric : FidelityMetric) (j : Fin 4) :
    uUpdateVec (1 : ℂ) metric 1 (witnessD j) (witnessW0 - (1 : ℝ)⁻¹ • 0) = witnessW0 := by
  have hrad : uUpdateRadius metric 1 1 1 = 1 := by
    cases metric with
    | agm => rw [uUpdateRadius_def]; norm_num
    | ipm =>
      rw [uUpdateRadius_def, show (1 * 1 : ℝ) ^ 2 + 4 * (1 + 1) * 1 = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
  ext k
  have hk := fin11_eq_zero k
  subst hk
  rw [uUpdateVec_apply, uUpdateScalar_def]
  simp only [smul_zero, sub_zero, witnessD, witnessW0_0_norm, hrad, Complex.ofReal_one, one_mul,
    sgnWith_of_ne_zero (1 : ℂ) (witnessW0_ne_zero 0), div_one]

private lemma witness_vUpdate : vUpdate 1 (1 / 2) 1 witnessZ0 witnessPt0.y = 0 := by
  ext c i
  have hgrad_i : gradEntry (vUpdate 1 (1 / 2) 1 witnessZ0 witnessPt0.y) i = 0 := by
    rw [gradEntry_vUpdate]
    have hw0 : grad2D 2 witnessZ0 - (1 : ℝ)⁻¹ • witnessPt0.y = 0 := by
      dsimp only [witnessPt0]
      rw [witnessZ0_grad, inv_one, one_smul, sub_self]
    have hw : gradEntry (grad2D 2 witnessZ0 - (1 : ℝ)⁻¹ • witnessPt0.y) i = 0 := by
      rw [hw0]
      ext k; fin_cases k <;> rfl
    rw [hw, l1L2Prox_def, linfNorm_zero]
    have h1 : ¬ ((1 : ℝ) / 1 < 0) := by norm_num
    have h2 : ¬ ((1 - (1 / 2 : ℝ)) * (1 / 1) < 0) := by norm_num
    simp only [h1, ↓reduceIte, h2]
  have hci : gradEntry (vUpdate 1 (1 / 2) 1 witnessZ0 witnessPt0.y) i c = 0 := by
    rw [hgrad_i]; simp
  fin_cases c
  · exact hci
  · exact hci

private lemma witnessPt0_u_eq (j : Fin 4) :
    witnessPt0.u j = dftEquiv 1 (probeMaskMul (witnessS j) witnessPt0.ω witnessPt0.z) := by
  dsimp only [witnessPt0]
  rw [witness_pm_const j]
  rfl

private lemma witness_gOmega_zero (t : ℕ) (B : Finset (Fin 4)) :
    witnessGOmega t B witnessPt0.u witnessPt0.ω witnessPt0.v witnessPt0.z
      witnessPt0.Λ witnessPt0.y = 0 := by
  dsimp only [witnessGOmega]
  rw [omegaSGDEstimator_def]
  have hterm : ∀ j : Fin 4, gradOmegaScanTerm (witnessS j) 1
      (witnessPt0.u j) witnessPt0.ω witnessPt0.z (witnessPt0.Λ j) = 0 := fun j ↦ by
    rw [gradOmegaScanTerm_def, witnessPt0_u_eq j]
    have hΛ0 : witnessPt0.Λ j = 0 := rfl
    rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self,
      vecMul_zero, smul_zero, neg_zero]
  simp only [hterm, Finset.sum_const_zero, smul_zero]

private lemma witness_gZ_zero (t : ℕ) (B : Finset (Fin 4)) :
    witnessGZ t B witnessPt0.u witnessPt0.ω witnessPt0.v witnessPt0.z
      witnessPt0.Λ witnessPt0.y = 0 := by
  dsimp only [witnessGZ]
  ext i
  rw [PiLp.smul_apply, zSGDEstimator_apply]
  split_ifs
  · simp
  · have hA : ∀ j : Fin 4, zScanTermA (witnessS j) 1
        (witnessPt0.u j) witnessPt0.ω witnessPt0.z (witnessPt0.Λ j) = 0 := fun j ↦ by
      rw [zScanTermA_def, witnessPt0_u_eq j]
      have hΛ0 : witnessPt0.Λ j = 0 := rfl
      rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self,
        probeMaskAdjMul_def, vecMul_zero, map_zero, smul_zero, neg_zero]
    have hB : zRegTermB 1 witnessPt0.v witnessPt0.z witnessPt0.y = 0 := by
      rw [zRegTermB_def]
      have hv0 : witnessPt0.v = 0 := witnessZ0_grad
      have hy0 : witnessPt0.y = 0 := witnessZ0_grad
      have hlap0 : laplacian2D 2 witnessPt0.z = 0 := by
        rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D]
        dsimp only [witnessPt0]
        rw [witnessZ0_grad, map_zero, neg_zero]
      rw [hv0, hy0, hlap0]
      simp
    simp [hA, hB]

private lemma witness_run_const (metric : FidelityMetric) (t : ℕ) (ω' : ℕ → Finset (Fin 4)) :
    admmRun 1 2 4 true (1 : ℂ) metric witnessS witnessD 1 (1 / 2) 1 1
      witnessDelta witnessDelta witnessGOmega witnessGZ witnessBatch witnessPt0 t ω' =
      witnessPt0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [admmRun_succ, ih]
    let B := witnessBatch t ω'
    let step := admmStep 1 2 4 true (1 : ℂ) metric witnessS witnessD 1 (1 / 2) 1 1
      (witnessDelta t) (witnessDelta t) (witnessGOmega t) (witnessGZ t) B witnessPt0
    change step = witnessPt0
    have hu_next : step.u = witnessPt0.u := by
      ext j k
      dsimp only [step]
      rw [admmStep_u_apply]
      split_ifs
      · dsimp only [witnessPt0]
        rw [witness_pm_const j, PiLp.zero_apply]
        change (uUpdateVec (1 : ℂ) metric 1 (witnessD j) (witnessW0 - (1 : ℝ)⁻¹ • 0)).ofLp k =
          witnessW0.ofLp k
        rw [witness_uUpdate metric j]
      · rfl
    have hω_next : step.ω = witnessPt0.ω := by
      dsimp only [step]
      rw [admmStep_ω]
      simp only [↓reduceIte]
      change witnessPt0.ω - witnessDelta t • witnessGOmega t B step.u
        witnessPt0.ω witnessPt0.v witnessPt0.z witnessPt0.Λ witnessPt0.y = witnessPt0.ω
      rw [hu_next, witness_gOmega_zero, smul_zero, sub_zero]
    have hv_next : step.v = witnessPt0.v := by
      dsimp only [step]
      rw [admmStep_v]
      change vUpdate 1 (1 / 2) 1 witnessZ0 witnessPt0.y = grad2D 2 witnessZ0
      rw [witness_vUpdate]
      exact witnessZ0_grad.symm
    have hz_next : step.z = witnessPt0.z := by
      dsimp only [step]
      rw [admmStep_z]
      change witnessPt0.z - witnessDelta t • witnessGZ t B step.u step.ω step.v
        witnessPt0.z witnessPt0.Λ witnessPt0.y = witnessPt0.z
      rw [hu_next, hω_next, hv_next, witness_gZ_zero, smul_zero, sub_zero]
    have hΛ_next : step.Λ = witnessPt0.Λ := by
      ext j k
      dsimp only [step]
      rw [admmStep_Λ_apply]
      dsimp only
      rw [hu_next, hω_next, hz_next]
      split_ifs
      · rw [witnessPt0_u_eq j, sub_self, smul_zero, add_zero]
      · rfl
    have hy_next : step.y = witnessPt0.y := by
      dsimp only [step]
      rw [admmStep_y]
      dsimp only
      rw [hv_next, hz_next]
      dsimp only [witnessPt0]
      rw [witnessZ0_grad, sub_self, smul_zero, add_zero]
    ext j k <;> simp [hu_next, hω_next, hv_next, hz_next, hΛ_next, hy_next]

private lemma witness_continuous_gOmega (t : ℕ) (B : Finset (Fin 4)) :
    Continuous (fun pt : ADMMPoint 1 2 4 ↦
      witnessGOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
  dsimp only [witnessGOmega]
  have hfn : (fun pt : ADMMPoint 1 2 4 ↦
      (4 : ℝ) • omegaSGDEstimator 1 2 4 witnessS 1 2 B pt.u pt.ω pt.z pt.Λ) =
      fun pt ↦ ((4 : ℝ) * (2 : ℝ)⁻¹) • ∑ j ∈ B,
        gradOmegaScanTerm (witnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j) := by
    ext pt k; simp [omegaSGDEstimator_def, smul_smul]
  rw [hfn]
  have hterm : ∀ j : Fin 4, Continuous (fun pt : ADMMPoint 1 2 4 ↦
      gradOmegaScanTerm (witnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j)) := fun j ↦ by
    simp_rw [gradOmegaScanTerm_def]
    have hu := (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_u (m := 1) (n := 2) (N := 4))
    have hΛ := (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_Λ (m := 1) (n := 2) (N := 4))
    have hω := continuous_admmPoint_ω (m := 1) (n := 2) (N := 4)
    have hz := continuous_admmPoint_z (m := 1) (n := 2) (N := 4)
    have hmask := (maskMul (witnessS j)).continuous.comp hz
    have hconj : Continuous (fun pt : ADMMPoint 1 2 4 ↦ vecConj (maskMul (witnessS j) pt.z)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        continuous_star.comp ((PiLp.continuous_apply 2 _ k).comp hmask))
    have hpm : Continuous (fun pt : ADMMPoint 1 2 4 ↦
        probeMaskMul (witnessS j) pt.ω pt.z) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        ((PiLp.continuous_apply 2 _ k).comp hω).mul
          ((PiLp.continuous_apply 2 _ k).comp hmask))
    have hc1inv : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)⁻¹) := continuous_const
    have hdft := (dftEquiv 1).symm.continuous.comp (hu.add (hc1inv.smul hΛ))
    have hdiff := hdft.sub hpm
    have hmul : Continuous (fun pt : ADMMPoint 1 2 4 ↦
        vecMul (vecConj (maskMul (witnessS j) pt.z))
          ((dftEquiv 1).symm (pt.u j + (1 : ℝ)⁻¹ • pt.Λ j) -
            probeMaskMul (witnessS j) pt.ω pt.z)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        ((PiLp.continuous_apply 2 _ k).comp hconj).mul
          ((PiLp.continuous_apply 2 _ k).comp hdiff))
    have hc1 : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)) := continuous_const
    exact (hc1.smul hmul).neg
  have hsc : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (4 : ℝ) * (2 : ℝ)⁻¹) := continuous_const
  exact hsc.smul (continuous_finsetSum B fun j _ ↦ hterm j)

private lemma witness_continuous_gZ (t : ℕ) (B : Finset (Fin 4)) :
    Continuous (fun pt : ADMMPoint 1 2 4 ↦
      witnessGZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
  dsimp only [witnessGZ]
  have hω := continuous_admmPoint_ω (m := 1) (n := 2) (N := 4)
  have hv := continuous_admmPoint_v (m := 1) (n := 2) (N := 4)
  have hz := continuous_admmPoint_z (m := 1) (n := 2) (N := 4)
  have hy := continuous_admmPoint_y (m := 1) (n := 2) (N := 4)
  have hc1 : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)) := continuous_const
  have hc1inv : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)⁻¹) := continuous_const
  have hB_cont : Continuous (fun pt : ADMMPoint 1 2 4 ↦ zRegTermB 1 pt.v pt.z pt.y) := by
    simp_rw [zRegTermB_def]
    exact (hc1.smul (((grad2DTranspose 2).continuous.comp (hv.add (hc1inv.smul hy))).add
      ((laplacian2D 2).continuous.comp hz))).neg
  have hA_cont : ∀ j : Fin 4, Continuous (fun pt : ADMMPoint 1 2 4 ↦
      zScanTermA (witnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j)) := fun j ↦ by
    simp_rw [zScanTermA_def, probeMaskAdjMul_def]
    have hu := (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_u (m := 1) (n := 2) (N := 4))
    have hΛ := (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_Λ (m := 1) (n := 2) (N := 4))
    have hmask := (maskMul (witnessS j)).continuous.comp hz
    have hpm : Continuous (fun pt : ADMMPoint 1 2 4 ↦
        probeMaskMul (witnessS j) pt.ω pt.z) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        ((PiLp.continuous_apply 2 _ k).comp hω).mul
          ((PiLp.continuous_apply 2 _ k).comp hmask))
    have hconj : Continuous (fun pt : ADMMPoint 1 2 4 ↦ vecConj pt.ω) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        continuous_star.comp ((PiLp.continuous_apply 2 _ k).comp hω))
    have hdft := (dftEquiv 1).symm.continuous.comp (hu.add (hc1inv.smul hΛ))
    have hdiff := hdft.sub hpm
    have hmul : Continuous (fun pt : ADMMPoint 1 2 4 ↦
        vecMul (vecConj pt.ω)
          ((dftEquiv 1).symm (pt.u j + (1 : ℝ)⁻¹ • pt.Λ j) -
            probeMaskMul (witnessS j) pt.ω pt.z)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
        ((PiLp.continuous_apply 2 _ k).comp hconj).mul
          ((PiLp.continuous_apply 2 _ k).comp hdiff))
    exact (hc1.smul ((maskTransposeMul (witnessS j)).continuous.comp hmul)).neg
  have hcoord : ∀ i : Fin (2 * 2), Continuous (fun pt : ADMMPoint 1 2 4 ↦
      zSGDEstimator 1 2 4 witnessS 1 1 B pt.u pt.ω pt.v pt.z pt.Λ pt.y i) := fun i ↦ by
    simp_rw [zSGDEstimator_apply]
    by_cases hc : (batchScanIndicesAtPixel witnessS B i).card = 0
    · simp only [hc, ↓reduceIte]; exact continuous_const
    · simp only [hc, ↓reduceIte]
      have hcf : Continuous (fun _ : ADMMPoint 1 2 4 ↦
          (((batchScanIndicesAtPixel witnessS B i).card : ℝ)⁻¹ : ℂ)) := continuous_const
      have hcf2 : Continuous (fun _ : ADMMPoint 1 2 4 ↦
          (((scanIndicesAtPixel witnessS i).card : ℝ)⁻¹ : ℂ)) := continuous_const
      exact hcf.mul (continuous_finsetSum (batchScanIndicesAtPixel witnessS B i) fun j _ ↦
        ((PiLp.continuous_apply 2 _ i).comp (hA_cont j)).add
          (hcf2.mul ((PiLp.continuous_apply 2 _ i).comp hB_cont)))
  have hfn : (fun pt : ADMMPoint 1 2 4 ↦
      (2 : ℝ) • zSGDEstimator 1 2 4 witnessS 1 1 B pt.u pt.ω pt.v pt.z pt.Λ pt.y) =
      fun pt ↦ (2 : ℝ) • WithLp.toLp 2 (fun i ↦
        zSGDEstimator 1 2 4 witnessS 1 1 B pt.u pt.ω pt.v pt.z pt.Λ pt.y i) := by
    ext pt i; rfl
  rw [hfn]
  have hc2 : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (2 : ℝ)) := continuous_const
  exact hc2.smul ((PiLp.continuous_toLp 2 _).comp (continuous_pi hcoord))

private lemma witness_gradOmega_zero :
    gradOmegaAugLagrangian 1 2 4 witnessS 1 witnessPt0.u witnessPt0.ω witnessPt0.z witnessPt0.Λ =
      0 := by
  rw [gradOmegaAugLagrangian_def]
  have hterm : ∀ j : Fin 4,
      vecMul (vecConj (maskMul (witnessS j) witnessPt0.z))
        ((dftEquiv 1).symm (witnessPt0.u j + (1 : ℝ)⁻¹ • witnessPt0.Λ j) -
          probeMaskMul (witnessS j) witnessPt0.ω witnessPt0.z) = 0 := fun j ↦ by
    rw [witnessPt0_u_eq j]
    have hΛ0 : witnessPt0.Λ j = 0 := rfl
    rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self, vecMul_zero]
  simp only [hterm, smul_zero, Finset.sum_const_zero, neg_zero]

private lemma witness_gradZ_zero :
    gradZAugLagrangian 1 2 4 witnessS 1 1 witnessPt0.u witnessPt0.ω witnessPt0.v witnessPt0.z
      witnessPt0.Λ witnessPt0.y = 0 := by
  rw [gradZAugLagrangian_def]
  have hterm : ∀ j : Fin 4,
      probeMaskAdjMul (witnessS j) witnessPt0.ω
        ((dftEquiv 1).symm (witnessPt0.u j + (1 : ℝ)⁻¹ • witnessPt0.Λ j) -
          probeMaskMul (witnessS j) witnessPt0.ω witnessPt0.z) = 0 := fun j ↦ by
    rw [witnessPt0_u_eq j]
    have hΛ0 : witnessPt0.Λ j = 0 := rfl
    rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self,
      probeMaskAdjMul_def, vecMul_zero, map_zero]
  have hv0 : witnessPt0.v = 0 := witnessZ0_grad
  have hy0 : witnessPt0.y = 0 := witnessZ0_grad
  have hlap0 : laplacian2D 2 witnessPt0.z = 0 := by
    rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D]
    dsimp only [witnessPt0]
    rw [witnessZ0_grad, map_zero, neg_zero]
  simp only [hterm, hv0, hy0, hlap0, smul_zero, Finset.sum_const_zero, neg_zero, add_zero,
    map_zero, sub_self]

private lemma witness_augLagrangian_nonneg (metric : FidelityMetric) :
    0 ≤ augLagrangian 1 2 4 metric witnessS witnessD 1 (1 / 2) 1 1
      witnessPt0.u witnessPt0.ω witnessPt0.v witnessPt0.z witnessPt0.Λ witnessPt0.y := by
  have hguard : metric = .ipm → ∀ j k, 0 < witnessD j k → witnessPt0.u j k ≠ 0 :=
    fun _ j k _ ↦ by dsimp only [witnessPt0]; exact witnessW0_ne_zero k
  have hlow := augLagrangian_ge_lowerBound 1 2 4 metric witnessS (d := witnessD)
    (fun _ _ ↦ zero_le_one) (lam := 1) (α := 1 / 2) (β₁ := 1) (β₂ := 1)
    zero_le_one (by norm_num) zero_lt_one zero_lt_one
    witnessPt0.u witnessPt0.ω witnessPt0.v witnessPt0.z witnessPt0.Λ witnessPt0.y hguard
  have hΛ0 : witnessPt0.Λ = 0 := rfl
  have hy0 : witnessPt0.y = 0 := witnessZ0_grad
  have hfid_nn : ∀ j : Fin 4, 0 ≤ fidelityLowerBound metric (witnessD j) := fun j ↦ by
    cases metric with
    | agm => rw [fidelityLowerBound_def]
    | ipm =>
      rw [fidelityLowerBound_def]
      refine Finset.sum_nonneg fun k _ ↦ ?_
      simp [witnessD]
  have hlow_eq :
      (∑ j : Fin 4, (fidelityLowerBound metric (witnessD j) - 1 / (2 * 1) * ‖witnessPt0.Λ j‖ ^ 2)) -
        1 / (2 * 1) * ‖witnessPt0.y‖ ^ 2 =
      ∑ j : Fin 4, fidelityLowerBound metric (witnessD j) := by
    rw [hΛ0, hy0]
    simp
  rw [hlow_eq] at hlow
  exact (Finset.sum_nonneg fun j _ ↦ hfid_nn j).trans hlow

private lemma witnessDelta_not_summable : ¬ Summable witnessDelta := by
  intro hsum
  have hshift : Summable (fun t : ℕ ↦ (20 : ℝ) * witnessDelta (t + 1)) :=
    (summable_nat_add_iff 1).mpr (hsum.const_smul (20 : ℝ))
  have heq : (fun t : ℕ ↦ (20 : ℝ) * witnessDelta (t + 1)) =
      fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2) := by
    ext t; dsimp only [witnessDelta]; push_cast; field_simp; ring
  have hsum_tail : Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) := by rwa [heq] at hshift
  have hharm : Summable (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ)) :=
    (summable_nat_add_iff 2).mp (by simpa [Nat.cast_add] using hsum_tail)
  exact Real.not_summable_one_div_natCast hharm

private lemma witnessDelta_sq_summable : Summable (fun t ↦ witnessDelta t ^ 2) := by
  have hinv : Summable (fun t : ℕ ↦ (1 : ℝ) / (t : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hbase : Summable (fun t : ℕ ↦ (1 / 400 : ℝ) * (1 / (t : ℝ) ^ 2)) :=
    hinv.const_smul (1 / 400 : ℝ)
  have hshift := (summable_nat_add_iff 1).mpr hbase
  refine hshift.congr fun t ↦ ?_
  dsimp only [witnessDelta]
  have ht : (t : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Joint-satisfiability witness for `kkt_subsequential_convergence` simultaneously across both
`.agm` and `.ipm` fidelity metrics on a 4-scan `2 × 2` grid (`m = 1, n = 2, N = 4, b = 2`) with
positive data `d j k = 1`, `α = 1 / 2`, harmonic step sizes `δ t = 1 / (20 * (t + 1))`, and
unbiased SGD estimators `(4 • omegaSGDEstimator, 2 • zSGDEstimator)`. -/
theorem exists_nonempty_kkt_convergence_witness (metric : FidelityMetric) :
    ∃ (S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ)
      (d : Fin 4 → Fin (1 * 1) → ℝ)
      (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator 1 2 4) (gZ : ℕ → ZEstimator 1 2 4)
      (batch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4)) (pt₀ : ADMMPoint 1 2 4),
      let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
      (∀ j, IsBinarySubwindowMask (S j)) ∧ FullScanCoverage S ∧
      (∀ j k, 0 < d j k) ∧
      ∃ h_iid : IsIIDSample batch (uniformBatchMeasure 4 2) μ,
        (metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0) ∧
        StochasticGradAssumption μ 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz
          gOmega gZ batch h_iid.measurable pt₀ 1 1 1 ∧
        (∀ t ω₀,
          ‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
              batch pt₀ t ω₀).ω‖ ≤ 2 ∧
          ‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
              batch pt₀ t ω₀).z‖ ≤ 2) ∧
        (∀ ω₀,
          Summable (fun t ↦
            ‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).Λ -
              (admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).Λ‖ ^ 2 +
            ‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).y -
              (admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).y‖ ^ 2) ∧
          (∑' t,
            (‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).Λ -
              (admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).Λ‖ ^ 2 +
            ‖(admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).y -
              (admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).y‖ ^ 2)) ≤ 0) ∧
        (∀ t, 0 ≤ δω t) ∧ (∀ t, δω t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2)) ∧
        ¬ Summable δω ∧ Summable (fun t ↦ δω t ^ 2) ∧
        (∀ t, 0 ≤ δz t) ∧
        (∀ t, δz t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖)) ∧
        ¬ Summable δz ∧ Summable (fun t ↦ δz t ^ 2) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
  have h_iid : IsIIDSample witnessBatch (uniformBatchMeasure 4 2) μ :=
    isIIDSample_eval_infinitePi_uniformBatchMeasure (show (2 : ℕ) ≤ 4 by omega)
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  have hω₀_norm : ‖witnessOmega0‖ = 1 := by
    have hsq : ‖witnessOmega0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
        (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp)]
      simp [witnessOmega0]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [hsq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hsq, one_pow]))
  have hz₀_norm : ‖witnessZ0‖ = 2 := by
    have hsq : ‖witnessZ0‖ ^ 2 = 4 := by
      rw [norm_sq_eq_sum_norm_sq]; simp [witnessZ0]
    exact le_antisymm
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le_two (by rw [hsq]; norm_num))
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hsq]; norm_num))
  have hassume : StochasticGradAssumption μ 1 2 4 true (1 : ℂ) metric witnessS witnessD
      1 (1 / 2) 1 1 witnessDelta witnessDelta witnessGOmega witnessGZ witnessBatch
      h_iid.measurable witnessPt0 1 1 1 :=
    { hA₁ := one_pos
      hA₂ := one_pos
      hA₃ := one_pos
      measurable_gOmega := fun t B ↦ (witness_continuous_gOmega t B).measurable
      measurable_gZ := fun t B ↦ (witness_continuous_gZ t B).measurable
      integrable_sq_gOmega := fun t ↦ by
        simp_rw [witness_run_const, witness_gOmega_zero, norm_zero, zero_pow two_ne_zero]
        exact integrable_const 0
      integrable_sq_gZ := fun t ↦ by
        simp_rw [witness_run_const, witness_gZ_zero, norm_zero, zero_pow two_ne_zero]
        exact integrable_const 0
      unbiased_omega := fun t ↦ by
        simp_rw [witness_run_const, witness_gOmega_zero, witness_gradOmega_zero]
        exact EventuallyEq.of_eq condExp_zero
      unbiased_z := fun t ↦ by
        simp_rw [witness_run_const, witness_gZ_zero, witness_gradZ_zero]
        exact EventuallyEq.of_eq condExp_zero
      smooth_omega := fun t ↦ by
        simp_rw [witness_run_const, witness_gOmega_zero, witness_gradOmega_zero,
          norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
        rw [show (fun _ : ℕ → Finset (Fin 4) ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
        exact ae_of_all _ fun _ ↦ add_nonneg (witness_augLagrangian_nonneg metric) zero_le_one
      smooth_z := fun t ↦ by
        simp_rw [witness_run_const, witness_gZ_zero, witness_gradZ_zero,
          norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
        rw [show (fun _ : ℕ → Finset (Fin 4) ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
        exact ae_of_all _ fun _ ↦ add_nonneg (witness_augLagrangian_nonneg metric) zero_le_one }
  have hδ_nn : ∀ t, 0 ≤ witnessDelta t := fun t ↦ by dsimp only [witnessDelta]; positivity
  have hδ_lt_ω : ∀ t, witnessDelta t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2) := fun t ↦ by
    dsimp only [witnessDelta]
    have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hle : 1 / (20 * ((t : ℝ) + 1)) ≤ 1 / 20 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
    linarith
  have hδ_lt_z : ∀ t,
      witnessDelta t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖) :=
    fun t ↦ by
      dsimp only [witnessDelta]
      have hlap := opNorm_laplacian2D_le_eight 2
      have hden_le : (1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖ ≤ 24 := by
        linarith
      have hpos_den : 0 < (1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖ := by
        have := norm_nonneg (laplacian2D 2); linarith
      have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hle : 1 / (20 * ((t : ℝ) + 1)) ≤ 1 / 20 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hlt24 : (2 : ℝ) / 24 ≤
          2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖) :=
        div_le_div_of_nonneg_left zero_le_two hpos_den hden_le
      linarith
  refine ⟨witnessS, witnessD, witnessDelta, witnessDelta, witnessGOmega, witnessGZ,
    witnessBatch, witnessPt0, witnessS_mask, witnessS_cov, fun _ _ ↦ zero_lt_one,
    h_iid, fun _ _ k _ ↦ by dsimp only [witnessPt0]; exact witnessW0_ne_zero k, hassume,
    ?_, ?_, hδ_nn, hδ_lt_ω, witnessDelta_not_summable, witnessDelta_sq_summable,
    hδ_nn, hδ_lt_z, witnessDelta_not_summable, witnessDelta_sq_summable⟩
  · intro t ω'
    rw [witness_run_const]
    exact ⟨by dsimp only [witnessPt0]; linarith [hω₀_norm],
      by dsimp only [witnessPt0]; linarith [hz₀_norm]⟩
  · intro ω'
    simp_rw [witness_run_const, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    exact ⟨summable_zero, by simp⟩

/-- Applying `kkt_subsequential_convergence` directly to the concrete 4-scan `2 × 2` ptychographic
witness confirms end-to-end joint satisfiability and typeclass inference for `.agm` and `.ipm`. -/
theorem kkt_subsequential_convergence_on_grid (metric : FidelityMetric) :
    ∃ (S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ)
      (d : Fin 4 → Fin (1 * 1) → ℝ)
      (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator 1 2 4) (gZ : ℕ → ZEstimator 1 2 4)
      (batch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4)) (pt₀ : ADMMPoint 1 2 4),
      let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
      ∀ᵐ ω₀ ∂μ, ∃ (φ : ℕ → ℕ) (ptStar : ADMMPoint 1 2 4),
        StrictMono φ ∧
        Tendsto (fun k ↦
          admmRun 1 2 4 true (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ batch pt₀ (φ k) ω₀)
          atTop (𝓝 ptStar) ∧
        IsKKTPoint 1 2 4 metric S d 1 (1 / 2) 1 1
          ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  obtain ⟨S, d, δω, δz, gOmega, gZ, batch, pt₀, hS, _, hd, h_iid, hinit, hassume, hbdd,
    hdual, hδω_nn, hδω_lt, hδω_nsum, hδω_sq, hδz_nn, hδz_lt, hδz_nsum, hδz_sq⟩ :=
    exists_nonempty_kkt_convergence_witness metric
  refine ⟨S, d, δω, δz, gOmega, gZ, batch, pt₀, ?_⟩
  exact kkt_subsequential_convergence 1 2 4 2 (by norm_num) (by norm_num) (norm_one) metric
    S hS (fun j k ↦ (hd j k).le) zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one
    δω δz gOmega gZ batch h_iid pt₀ hinit hassume (by norm_num : (0 : ℝ) < 2) le_rfl
    hbdd hdual hδω_nn hδω_lt hδω_nsum hδω_sq hδz_nn hδz_lt hδz_nsum hδz_sq

end ConvergenceExample

end Papers.arxiv_2301_02386
