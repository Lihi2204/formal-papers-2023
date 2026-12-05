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

public import Papers.arxiv_2301_02386.NonblindConvergence

import Mathlib.Analysis.PSeries

/-!
# Joint Non-Vacuity Witness for Non-Blind Stochastic ADMM Convergence

Concrete joint-satisfiability witness for `kkt_subsequential_convergence_nonblind` on a 4-scan
`2 × 2` ptychographic grid (`m = 1, n = 2, N = 4, b = 2`, `blind = false`) simultaneously across
both `.agm` and `.ipm` fidelity metrics (`arXiv:2301.02386v1`,
`main.tex`, Sections 2–3):

- `exists_nonempty_nonblind_kkt_convergence_witness`: constructs valid binary subwindow masks with
  full scan coverage, positive measurements `d j k = 1`, harmonic `z` step sizes
  `δz t = 1 / (20 * (t + 1))`, unrestricted `δω = 1`, unbiased SGD estimators
  `(4 • omegaSGDEstimator, 2 • zSGDEstimator)`, and an i.i.d. uniform mini-batch product measure
  satisfying `StochasticGradAssumption`, uniform primal boundedness, and square-summable dual
  increments.
- `kkt_subsequential_convergence_nonblind_on_grid`: end-to-end instantiation of
  `kkt_subsequential_convergence_nonblind` on this grid across `.agm` and `.ipm`.
-/

public section

open Filter Set Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators InnerProductSpace Real Topology

namespace Papers.arxiv_2301_02386

section NonblindConvergenceExample

private lemma secondCountable_complex : SecondCountableTopology ℂ :=
  Complex.equivRealProdCLM.toHomeomorph.secondCountableTopology

private lemma fin11_eq_zero (k : Fin (1 * 1)) : k = 0 := Fin.ext (by omega)

private def nbWitnessS : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ :=
  fun j ↦ Matrix.of fun _ q ↦ if q.val = j.val then 1 else 0

private def nbWitnessD : Fin 4 → Fin (1 * 1) → ℝ := fun _ _ ↦ 1
private noncomputable def nbWitnessDeltaZ : ℕ → ℝ := fun t ↦ 1 / (20 * ((t : ℝ) + 1))
private noncomputable def nbWitnessGOmega : ℕ → OmegaEstimator 1 2 4 :=
  fun _ B u ω _ z Λ _ ↦ (4 : ℝ) • omegaSGDEstimator 1 2 4 nbWitnessS 1 2 B u ω z Λ
private noncomputable def nbWitnessGZ : ℕ → ZEstimator 1 2 4 :=
  fun _ B u ω v z Λ y ↦ (2 : ℝ) • zSGDEstimator 1 2 4 nbWitnessS 1 1 B u ω v z Λ y
private def nbWitnessBatch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4) := fun t ω₀ ↦ ω₀ t
private def nbWitnessOmega0 : EuclideanSpace ℂ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ 1
private def nbWitnessZ0 : EuclideanSpace ℂ (Fin (2 * 2)) := WithLp.toLp 2 fun _ ↦ 1
private noncomputable def nbWitnessW0 : EuclideanSpace ℂ (Fin (1 * 1)) :=
  dftEquiv 1 (probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0)
private noncomputable def nbWitnessPt0 : ADMMPoint 1 2 4 :=
  ⟨WithLp.toLp 2 fun _ ↦ nbWitnessW0, nbWitnessOmega0, grad2D 2 nbWitnessZ0,
    nbWitnessZ0, 0, grad2D 2 nbWitnessZ0⟩

private lemma nbWitness_pm_const (j : Fin 4) :
    probeMaskMul (nbWitnessS j) nbWitnessOmega0 nbWitnessZ0 =
      probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0 := by
  have hsum : ∀ a : Fin 4,
      (∑ q : Fin (2 * 2), ((if q.val = a.val then (1 : ℝ) else 0 : ℝ) : ℂ)) = 1 := fun a ↦ by
    rw [← Complex.ofReal_sum, Finset.sum_eq_single ⟨a.val, a.isLt⟩
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim) (by simp)]
    simp
  ext p; simp only [probeMaskMul_apply, maskMul_apply, nbWitnessOmega0, nbWitnessZ0, nbWitnessS,
    Matrix.of_apply, mul_one]; rw [hsum j, hsum 0]

private lemma nbWitnessW0_0_norm : ‖nbWitnessW0 0‖ = 1 := by
  have hpm0 : ‖probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0 0‖ = 1 := by
    simp only [probeMaskMul_apply, maskMul_apply, nbWitnessOmega0, nbWitnessZ0, nbWitnessS,
      Matrix.of_apply, mul_one]
    rw [← Complex.ofReal_sum, Finset.sum_eq_single (0 : Fin (2 * 2))
      (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim) (by simp)]
    simp
  have hpm_sq : ‖probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0‖ ^ 2 = 1 := by
    rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
      (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp), hpm0, one_pow]
  have hpm : ‖probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0‖ = 1 :=
    le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le_one (by rw [hpm_sq, one_pow]))
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by rw [hpm_sq, one_pow]))
  have hw : ‖nbWitnessW0‖ = 1 := by
    change ‖dftEquiv 1 (probeMaskMul (nbWitnessS 0) nbWitnessOmega0 nbWitnessZ0)‖ = 1
    rw [(dftEquiv 1).norm_map, hpm]
  have hsq : ‖nbWitnessW0‖ ^ 2 = ‖nbWitnessW0 0‖ ^ 2 := by
    rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
      (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp)]
  nlinarith [norm_nonneg (nbWitnessW0 0), hw]

private lemma nbWitnessZ0_grad : grad2D 2 nbWitnessZ0 = 0 := by
  ext c i; fin_cases c
  · change grad2DX 2 nbWitnessZ0 i = 0
    rw [grad2DX_apply_formula]; dsimp only; split_ifs <;> simp [nbWitnessZ0]
  · change grad2DY 2 nbWitnessZ0 i = 0
    rw [grad2DY_apply_formula]; dsimp only; split_ifs <;> simp [nbWitnessZ0]

private lemma nbWitnessPt0_u_eq (j : Fin 4) :
    nbWitnessPt0.u j = dftEquiv 1 (probeMaskMul (nbWitnessS j) nbWitnessPt0.ω nbWitnessPt0.z) := by
  dsimp only [nbWitnessPt0]; rw [nbWitness_pm_const j]; rfl

private lemma nbWitness_gOmega_zero (t : ℕ) (B : Finset (Fin 4)) :
    nbWitnessGOmega t B nbWitnessPt0.u nbWitnessPt0.ω nbWitnessPt0.v nbWitnessPt0.z
      nbWitnessPt0.Λ nbWitnessPt0.y = 0 := by
  dsimp only [nbWitnessGOmega]; rw [omegaSGDEstimator_def]
  have hterm : ∀ j : Fin 4, gradOmegaScanTerm (nbWitnessS j) 1
      (nbWitnessPt0.u j) nbWitnessPt0.ω nbWitnessPt0.z (nbWitnessPt0.Λ j) = 0 := fun j ↦ by
    rw [gradOmegaScanTerm_def, nbWitnessPt0_u_eq j]
    have hΛ0 : nbWitnessPt0.Λ j = 0 := rfl
    rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self,
      vecMul_zero, smul_zero, neg_zero]
  simp only [hterm, Finset.sum_const_zero, smul_zero]

private lemma nbWitness_gZ_zero (t : ℕ) (B : Finset (Fin 4)) :
    nbWitnessGZ t B nbWitnessPt0.u nbWitnessPt0.ω nbWitnessPt0.v nbWitnessPt0.z
      nbWitnessPt0.Λ nbWitnessPt0.y = 0 := by
  dsimp only [nbWitnessGZ]; ext i; rw [PiLp.smul_apply, zSGDEstimator_apply]
  split_ifs
  · simp
  · have hA : ∀ j : Fin 4, zScanTermA (nbWitnessS j) 1
        (nbWitnessPt0.u j) nbWitnessPt0.ω nbWitnessPt0.z (nbWitnessPt0.Λ j) = 0 := fun j ↦ by
      rw [zScanTermA_def, nbWitnessPt0_u_eq j]
      have hΛ0 : nbWitnessPt0.Λ j = 0 := rfl
      rw [hΛ0, smul_zero, add_zero, LinearIsometryEquiv.symm_apply_apply, sub_self,
        probeMaskAdjMul_def, vecMul_zero, map_zero, smul_zero, neg_zero]
    have hB : zRegTermB 1 nbWitnessPt0.v nbWitnessPt0.z nbWitnessPt0.y = 0 := by
      rw [zRegTermB_def]; have hv0 : nbWitnessPt0.v = 0 := nbWitnessZ0_grad
      have hy0 : nbWitnessPt0.y = 0 := nbWitnessZ0_grad
      have hlap0 : laplacian2D 2 nbWitnessPt0.z = 0 := by
        rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D]; dsimp only [nbWitnessPt0]
        rw [nbWitnessZ0_grad, map_zero, neg_zero]
      rw [hv0, hy0, hlap0]; simp
    simp [hA, hB]

private lemma nbWitness_run_const (metric : FidelityMetric) (t : ℕ) (ω' : ℕ → Finset (Fin 4)) :
    admmRun 1 2 4 false (1 : ℂ) metric nbWitnessS nbWitnessD 1 (1 / 2) 1 1
      (fun _ ↦ 1) nbWitnessDeltaZ nbWitnessGOmega nbWitnessGZ nbWitnessBatch nbWitnessPt0 t ω' =
      nbWitnessPt0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [admmRun_succ, ih]
    let B := nbWitnessBatch t ω'
    let step := admmStep 1 2 4 false (1 : ℂ) metric nbWitnessS nbWitnessD 1 (1 / 2) 1 1
      1 (nbWitnessDeltaZ t) (nbWitnessGOmega t) (nbWitnessGZ t) B nbWitnessPt0
    change step = nbWitnessPt0
    have hrad : uUpdateRadius metric 1 1 1 = 1 := by
      cases metric with
      | agm => rw [uUpdateRadius_def]; norm_num
      | ipm =>
        rw [uUpdateRadius_def, show (1 * 1 : ℝ) ^ 2 + 4 * (1 + 1) * 1 = 3 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
        norm_num
    have hu_next : step.u = nbWitnessPt0.u := by
      ext j k; dsimp only [step]; rw [admmStep_u_apply]
      split_ifs
      · dsimp only [nbWitnessPt0]; rw [nbWitness_pm_const j, PiLp.zero_apply]
        have hk := fin11_eq_zero k; subst hk
        change (uUpdateVec (1 : ℂ) metric 1 (nbWitnessD j)
          (nbWitnessW0 - (1 : ℝ)⁻¹ • 0)).ofLp 0 = nbWitnessW0.ofLp 0
        have hw0_ne : nbWitnessW0 0 ≠ 0 := norm_pos_iff.mp (by linarith [nbWitnessW0_0_norm])
        rw [uUpdateVec_apply, uUpdateScalar_def]
        simp only [smul_zero, sub_zero, nbWitnessD, nbWitnessW0_0_norm, hrad, Complex.ofReal_one,
          one_mul, sgnWith_of_ne_zero (1 : ℂ) hw0_ne, div_one]
      · rfl
    have hω_next : step.ω = nbWitnessPt0.ω := rfl
    have hv_next : step.v = nbWitnessPt0.v := by
      dsimp only [step]; rw [admmStep_v]
      have hv_eq : vUpdate 1 (1 / 2) 1 nbWitnessZ0 nbWitnessPt0.y = 0 := by
        ext c i
        have hgrad_i : gradEntry (vUpdate 1 (1 / 2) 1 nbWitnessZ0 nbWitnessPt0.y) i = 0 := by
          rw [gradEntry_vUpdate]
          have hw0 : grad2D 2 nbWitnessZ0 - (1 : ℝ)⁻¹ • nbWitnessPt0.y = 0 := by
            dsimp only [nbWitnessPt0]; rw [nbWitnessZ0_grad, inv_one, one_smul, sub_self]
          have hw : gradEntry (grad2D 2 nbWitnessZ0 - (1 : ℝ)⁻¹ • nbWitnessPt0.y) i = 0 := by
            rw [hw0]; ext k; fin_cases k <;> rfl
          rw [hw, l1L2Prox_def, linfNorm_zero]
          simp only [show ¬ ((1 : ℝ) / 1 < 0) by norm_num, ↓reduceIte,
            show ¬ ((1 - (1 / 2 : ℝ)) * (1 / 1) < 0) by norm_num]
        have hci : gradEntry (vUpdate 1 (1 / 2) 1 nbWitnessZ0 nbWitnessPt0.y) i c = 0 := by
          rw [hgrad_i]; simp
        fin_cases c <;> exact hci
      change vUpdate 1 (1 / 2) 1 nbWitnessZ0 nbWitnessPt0.y = grad2D 2 nbWitnessZ0
      rw [hv_eq, nbWitnessZ0_grad]
    have hz_next : step.z = nbWitnessPt0.z := by
      dsimp only [step]; rw [admmStep_z]
      change nbWitnessPt0.z - nbWitnessDeltaZ t • nbWitnessGZ t B step.u step.ω step.v
        nbWitnessPt0.z nbWitnessPt0.Λ nbWitnessPt0.y = nbWitnessPt0.z
      rw [hu_next, hω_next, hv_next, nbWitness_gZ_zero, smul_zero, sub_zero]
    have hΛ_next : step.Λ = nbWitnessPt0.Λ := by
      ext j k; dsimp only [step]; rw [admmStep_Λ_apply]; dsimp only
      rw [hu_next, hω_next, hz_next]
      split_ifs
      · rw [nbWitnessPt0_u_eq j, sub_self, smul_zero, add_zero]
      · rfl
    have hy_next : step.y = nbWitnessPt0.y := by
      dsimp only [step]; rw [admmStep_y]; dsimp only; rw [hv_next, hz_next]
      dsimp only [nbWitnessPt0]; rw [nbWitnessZ0_grad, sub_self, smul_zero, add_zero]
    ext j k <;> simp [hu_next, hω_next, hv_next, hz_next, hΛ_next, hy_next]

private lemma nbWitness_measurable_estimators (t : ℕ) (B : Finset (Fin 4)) :
    Measurable (fun pt : ADMMPoint 1 2 4 ↦ nbWitnessGOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) ∧
      Measurable (fun pt : ADMMPoint 1 2 4 ↦ nbWitnessGZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
  have hu : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦ pt.u j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_u (m := 1) (n := 2) (N := 4))
  have hΛ : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦ pt.Λ j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 4 ↦ EuclideanSpace ℂ (Fin 1)) j).comp
      (continuous_admmPoint_Λ (m := 1) (n := 2) (N := 4))
  have hω := continuous_admmPoint_ω (m := 1) (n := 2) (N := 4)
  have hv := continuous_admmPoint_v (m := 1) (n := 2) (N := 4)
  have hz := continuous_admmPoint_z (m := 1) (n := 2) (N := 4)
  have hy := continuous_admmPoint_y (m := 1) (n := 2) (N := 4)
  have hpm : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦ probeMaskMul (nbWitnessS j) pt.ω pt.z) :=
    fun j ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      ((PiLp.continuous_apply 2 _ k).comp hω).mul
        ((PiLp.continuous_apply 2 _ k).comp ((maskMul (nbWitnessS j)).continuous.comp hz)))
  have hdiff : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦
      (dftEquiv 1).symm (pt.u j + (1 : ℝ)⁻¹ • pt.Λ j) - probeMaskMul (nbWitnessS j) pt.ω pt.z) :=
    fun j ↦ ((dftEquiv 1).symm.continuous.comp
      ((hu j).add ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)⁻¹)).smul
        (hΛ j)))).sub (hpm j)
  have hmul_c : ∀ {f g : ADMMPoint 1 2 4 → EuclideanSpace ℂ (Fin 1)},
      Continuous f → Continuous g → Continuous (fun pt ↦ vecMul (f pt) (g pt)) := fun hf hg ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      ((PiLp.continuous_apply 2 _ k).comp hf).mul ((PiLp.continuous_apply 2 _ k).comp hg))
  have hconj_c : ∀ {f : ADMMPoint 1 2 4 → EuclideanSpace ℂ (Fin 1)},
      Continuous f → Continuous (fun pt ↦ vecConj (f pt)) := fun hf ↦
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k ↦
      continuous_star.comp ((PiLp.continuous_apply 2 _ k).comp hf))
  have hterm_ω : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦
      gradOmegaScanTerm (nbWitnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j)) := fun j ↦ by
    simp_rw [gradOmegaScanTerm_def]
    exact ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ))).smul
      (hmul_c (hconj_c ((maskMul (nbWitnessS j)).continuous.comp hz)) (hdiff j))).neg
  have hgω : Continuous (fun pt : ADMMPoint 1 2 4 ↦
      nbWitnessGOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
    have hfn : (fun pt : ADMMPoint 1 2 4 ↦
        nbWitnessGOmega t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) =
        fun pt ↦ ((4 : ℝ) * (2 : ℝ)⁻¹) • ∑ j ∈ B,
          gradOmegaScanTerm (nbWitnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j) := by
      ext pt k; simp [nbWitnessGOmega, omegaSGDEstimator_def, smul_smul]
    rw [hfn]
    exact (continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (4 : ℝ) * (2 : ℝ)⁻¹)).smul
      (continuous_finsetSum B fun j _ ↦ hterm_ω j)
  have hB_cont : Continuous (fun pt : ADMMPoint 1 2 4 ↦ zRegTermB 1 pt.v pt.z pt.y) := by
    simp_rw [zRegTermB_def]
    exact ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ))).smul
      (((grad2DTranspose 2).continuous.comp
        (hv.add ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ)⁻¹)).smul
          hy))).add ((laplacian2D 2).continuous.comp hz))).neg
  have hA_cont : ∀ j, Continuous (fun pt : ADMMPoint 1 2 4 ↦
      zScanTermA (nbWitnessS j) 1 (pt.u j) pt.ω pt.z (pt.Λ j)) := fun j ↦ by
    simp_rw [zScanTermA_def, probeMaskAdjMul_def]
    exact ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (1 : ℝ))).smul
      ((maskTransposeMul (nbWitnessS j)).continuous.comp (hmul_c (hconj_c hω) (hdiff j)))).neg
  have hgZ : Continuous (fun pt : ADMMPoint 1 2 4 ↦
      nbWitnessGZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) := by
    have hfn : (fun pt : ADMMPoint 1 2 4 ↦ nbWitnessGZ t B pt.u pt.ω pt.v pt.z pt.Λ pt.y) =
        fun pt ↦ (2 : ℝ) • WithLp.toLp 2 (fun i ↦
          zSGDEstimator 1 2 4 nbWitnessS 1 1 B pt.u pt.ω pt.v pt.z pt.Λ pt.y i) := by
      ext pt i; rfl
    rw [hfn]
    refine (continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦ (2 : ℝ))).smul
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
    simp_rw [zSGDEstimator_apply]
    by_cases hc : (batchScanIndicesAtPixel nbWitnessS B i).card = 0
    · simp only [hc, ↓reduceIte]; exact continuous_const
    · simp only [hc, ↓reduceIte]
      exact (continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦
          (((batchScanIndicesAtPixel nbWitnessS B i).card : ℝ)⁻¹ : ℂ))).mul
        (continuous_finsetSum (batchScanIndicesAtPixel nbWitnessS B i) fun j _ ↦
          ((PiLp.continuous_apply 2 _ i).comp (hA_cont j)).add
            ((continuous_const : Continuous (fun _ : ADMMPoint 1 2 4 ↦
              (((scanIndicesAtPixel nbWitnessS i).card : ℝ)⁻¹ : ℂ))).mul
              ((PiLp.continuous_apply 2 _ i).comp hB_cont)))
  exact ⟨hgω.measurable, hgZ.measurable⟩

/-- Joint-satisfiability witness for `kkt_subsequential_convergence_nonblind` simultaneously
across `.agm` and `.ipm` on a 4-scan `2 × 2` grid (`m = 1, n = 2, N = 4, b = 2`, `blind = false`,
constant `δω = 1`, harmonic `δz t = 1 / (20 * (t + 1))`). -/
theorem exists_nonempty_nonblind_kkt_convergence_witness (metric : FidelityMetric) :
    ∃ (S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ)
      (d : Fin 4 → Fin (1 * 1) → ℝ)
      (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator 1 2 4) (gZ : ℕ → ZEstimator 1 2 4)
      (batch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4)) (pt₀ : ADMMPoint 1 2 4),
      let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
      (∀ j, IsBinarySubwindowMask (S j)) ∧ FullScanCoverage S ∧
      (∀ j k, 0 < d j k) ∧
      ∃ h_iid : IsIIDSample batch (uniformBatchMeasure 4 2) μ,
        (metric = .ipm → ∀ j k, 0 < d j k → pt₀.u j k ≠ 0) ∧
        StochasticGradAssumption μ 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz
          gOmega gZ batch h_iid.measurable pt₀ 1 1 1 ∧
        (∀ t ω₀,
          ‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
              batch pt₀ t ω₀).ω‖ ≤ 2 ∧
          ‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
              batch pt₀ t ω₀).z‖ ≤ 2) ∧
        (∀ ω₀,
          Summable (fun t ↦
            ‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).Λ -
              (admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).Λ‖ ^ 2 +
            ‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).y -
              (admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).y‖ ^ 2) ∧
          (∑' t,
            (‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).Λ -
              (admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).Λ‖ ^ 2 +
            ‖(admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ (t + 1) ω₀).y -
              (admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ
                batch pt₀ t ω₀).y‖ ^ 2)) ≤ 0) ∧
        (∀ t, 0 ≤ δz t) ∧
        (∀ t, δz t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖)) ∧
        ¬ Summable δz ∧ Summable (fun t ↦ δz t ^ 2) := by
  have : SecondCountableTopology ℂ := secondCountable_complex
  let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
  have h_iid : IsIIDSample nbWitnessBatch (uniformBatchMeasure 4 2) μ :=
    isIIDSample_eval_infinitePi_uniformBatchMeasure (show (2 : ℕ) ≤ 4 by omega)
  have : IsProbabilityMeasure μ := h_iid.isProbabilityMeasure_left
  have hS_mask : ∀ j : Fin 4, IsBinarySubwindowMask (nbWitnessS j) := fun j ↦
    ⟨fun _ _ ↦ by dsimp [nbWitnessS]; split_ifs <;> simp,
     fun _ ↦ by
       dsimp [nbWitnessS]
       rw [Finset.sum_eq_single ⟨j.val, j.isLt⟩
         (fun q _ hne ↦ ite_eq_right_iff.mpr fun hv ↦ (hne (Fin.ext hv)).elim)
         (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)]
       simp,
     fun _ ↦ by dsimp [nbWitnessS]; rw [Fintype.sum_unique]; split_ifs <;> norm_num⟩
  have hgrad_ω0 : gradOmegaAugLagrangian 1 2 4 nbWitnessS 1 nbWitnessPt0.u nbWitnessPt0.ω
      nbWitnessPt0.z nbWitnessPt0.Λ = 0 := by
    rw [gradOmegaAugLagrangian_def]
    have hterm : ∀ j : Fin 4, vecMul (vecConj (maskMul (nbWitnessS j) nbWitnessPt0.z))
        ((dftEquiv 1).symm (nbWitnessPt0.u j + (1 : ℝ)⁻¹ • nbWitnessPt0.Λ j) -
          probeMaskMul (nbWitnessS j) nbWitnessPt0.ω nbWitnessPt0.z) = 0 := fun j ↦ by
      rw [nbWitnessPt0_u_eq j, show nbWitnessPt0.Λ j = 0 from rfl, smul_zero, add_zero,
        LinearIsometryEquiv.symm_apply_apply, sub_self, vecMul_zero]
    simp only [hterm, smul_zero, Finset.sum_const_zero, neg_zero]
  have hgrad_z0 : gradZAugLagrangian 1 2 4 nbWitnessS 1 1 nbWitnessPt0.u nbWitnessPt0.ω
      nbWitnessPt0.v nbWitnessPt0.z nbWitnessPt0.Λ nbWitnessPt0.y = 0 := by
    rw [gradZAugLagrangian_def]
    have hterm : ∀ j : Fin 4, probeMaskAdjMul (nbWitnessS j) nbWitnessPt0.ω
        ((dftEquiv 1).symm (nbWitnessPt0.u j + (1 : ℝ)⁻¹ • nbWitnessPt0.Λ j) -
          probeMaskMul (nbWitnessS j) nbWitnessPt0.ω nbWitnessPt0.z) = 0 := fun j ↦ by
      rw [nbWitnessPt0_u_eq j, show nbWitnessPt0.Λ j = 0 from rfl, smul_zero, add_zero,
        LinearIsometryEquiv.symm_apply_apply, sub_self, probeMaskAdjMul_def, vecMul_zero, map_zero]
    have hv0 : nbWitnessPt0.v = 0 := nbWitnessZ0_grad
    have hy0 : nbWitnessPt0.y = 0 := nbWitnessZ0_grad
    have hlap0 : laplacian2D 2 nbWitnessPt0.z = 0 := by
      rw [laplacian2D_eq_neg_gradTranspose_comp_grad2D]; dsimp only [nbWitnessPt0]
      rw [nbWitnessZ0_grad, map_zero, neg_zero]
    simp only [hterm, hv0, hy0, hlap0, smul_zero, Finset.sum_const_zero, neg_zero, add_zero,
      map_zero, sub_self]
  have hL_nn : 0 ≤ augLagrangian 1 2 4 metric nbWitnessS nbWitnessD 1 (1 / 2) 1 1
      nbWitnessPt0.u nbWitnessPt0.ω nbWitnessPt0.v nbWitnessPt0.z nbWitnessPt0.Λ
      nbWitnessPt0.y := by
    have hlow := augLagrangian_ge_lowerBound 1 2 4 metric nbWitnessS (d := nbWitnessD)
      (fun _ _ ↦ zero_le_one) (lam := 1) (α := 1 / 2) (β₁ := 1) (β₂ := 1)
      zero_le_one (by norm_num) zero_lt_one zero_lt_one
      nbWitnessPt0.u nbWitnessPt0.ω nbWitnessPt0.v nbWitnessPt0.z nbWitnessPt0.Λ nbWitnessPt0.y
      fun _ j k _ ↦ by
        dsimp only [nbWitnessPt0]; have hk := fin11_eq_zero k; subst hk
        exact norm_pos_iff.mp (by linarith [nbWitnessW0_0_norm])
    have hfid_nn : ∀ j : Fin 4, 0 ≤ fidelityLowerBound metric (nbWitnessD j) := fun j ↦ by
      cases metric with
      | agm => rw [fidelityLowerBound_def]
      | ipm => rw [fidelityLowerBound_def]; exact Finset.sum_nonneg fun k _ ↦ by simp [nbWitnessD]
    have hy0 : nbWitnessPt0.y = 0 := nbWitnessZ0_grad
    have hlow_eq : (∑ j : Fin 4,
          (fidelityLowerBound metric (nbWitnessD j) - 1 / (2 * 1) * ‖nbWitnessPt0.Λ j‖ ^ 2)) -
          1 / (2 * 1) * ‖nbWitnessPt0.y‖ ^ 2 =
        ∑ j : Fin 4, fidelityLowerBound metric (nbWitnessD j) := by
      rw [show nbWitnessPt0.Λ = 0 from rfl, hy0]; simp
    rw [hlow_eq] at hlow; exact (Finset.sum_nonneg fun j _ ↦ hfid_nn j).trans hlow
  have hassume : StochasticGradAssumption μ 1 2 4 false (1 : ℂ) metric nbWitnessS nbWitnessD
      1 (1 / 2) 1 1 (fun _ ↦ 1) nbWitnessDeltaZ nbWitnessGOmega nbWitnessGZ nbWitnessBatch
      h_iid.measurable nbWitnessPt0 1 1 1 :=
    { hA₁ := one_pos
      hA₂ := one_pos
      hA₃ := one_pos
      measurable_gOmega := fun t B ↦ (nbWitness_measurable_estimators t B).1
      measurable_gZ := fun t B ↦ (nbWitness_measurable_estimators t B).2
      integrable_sq_gOmega := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gOmega_zero, norm_zero, zero_pow two_ne_zero]
        exact integrable_const 0
      integrable_sq_gZ := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gZ_zero, norm_zero, zero_pow two_ne_zero]
        exact integrable_const 0
      unbiased_omega := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gOmega_zero, hgrad_ω0]
        exact EventuallyEq.of_eq condExp_zero
      unbiased_z := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gZ_zero, hgrad_z0]
        exact EventuallyEq.of_eq condExp_zero
      smooth_omega := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gOmega_zero, hgrad_ω0,
          norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
        rw [show (fun _ : ℕ → Finset (Fin 4) ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
        exact ae_of_all _ fun _ ↦ add_nonneg hL_nn zero_le_one
      smooth_z := fun t ↦ by
        simp_rw [nbWitness_run_const, nbWitness_gZ_zero, hgrad_z0,
          norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, one_mul]
        rw [show (fun _ : ℕ → Finset (Fin 4) ↦ (0 : ℝ)) = 0 from rfl, condExp_zero]
        exact ae_of_all _ fun _ ↦ add_nonneg hL_nn zero_le_one }
  have hδz_lt : ∀ t,
      nbWitnessDeltaZ t < 2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖) :=
    fun t ↦ by
      dsimp only [nbWitnessDeltaZ]; have hlap := opNorm_laplacian2D_le_eight 2
      have hpos_den : 0 < (1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖ := by
        have := norm_nonneg (laplacian2D 2); linarith
      have ht1 : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) t]
      have hle : 1 / (20 * ((t : ℝ) + 1)) ≤ 1 / 20 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)
      have hlt24 : (2 : ℝ) / 24 ≤
          2 / ((1 : ℝ) * (4 : ℝ) * (2 : ℝ) ^ 2 + (1 : ℝ) * ‖laplacian2D 2‖) :=
        div_le_div_of_nonneg_left zero_le_two hpos_den (by linarith)
      linarith
  have hδz_nsum : ¬ Summable nbWitnessDeltaZ := fun hsum ↦ by
    have hshift := (summable_nat_add_iff 1).mpr (hsum.mul_left (20 : ℝ))
    have heq : (fun t : ℕ ↦ (20 : ℝ) * nbWitnessDeltaZ (t + 1)) =
        fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2) := by
      ext t; dsimp only [nbWitnessDeltaZ]; push_cast; field_simp; ring
    have hsum_tail : Summable (fun t : ℕ ↦ (1 : ℝ) / ((t : ℝ) + 2)) := by rwa [heq] at hshift
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 2).mp (by simpa [Nat.cast_add] using hsum_tail))
  have hδz_sq : Summable (fun t ↦ nbWitnessDeltaZ t ^ 2) := by
    refine ((summable_nat_add_iff 1).mpr
      ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (1 / 400 : ℝ))).congr fun t ↦ ?_
    dsimp only [nbWitnessDeltaZ]; have ht : (t : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp [ht]; ring
  refine ⟨nbWitnessS, nbWitnessD, fun _ ↦ 1, nbWitnessDeltaZ, nbWitnessGOmega, nbWitnessGZ,
    nbWitnessBatch, nbWitnessPt0, hS_mask,
    fun i ↦ ⟨⟨i.val, i.isLt⟩, by dsimp [nbWitnessS]; rw [Fintype.sum_unique]; simp⟩,
    fun _ _ ↦ zero_lt_one, h_iid,
    fun _ _ k _ ↦ by
      dsimp only [nbWitnessPt0]; have hk := fin11_eq_zero k; subst hk
      exact norm_pos_iff.mp (by linarith [nbWitnessW0_0_norm]),
    hassume, ?_, ?_, fun t ↦ by dsimp only [nbWitnessDeltaZ]; positivity, hδz_lt, hδz_nsum, hδz_sq⟩
  · intro t ω'; rw [nbWitness_run_const]
    have hω_sq : ‖nbWitnessOmega0‖ ^ 2 = 1 := by
      rw [norm_sq_eq_sum_norm_sq, Finset.sum_eq_single 0
        (fun i _ hi ↦ (hi (fin11_eq_zero i)).elim) (by simp)]; simp [nbWitnessOmega0]
    have hz_sq : ‖nbWitnessZ0‖ ^ 2 = 4 := by
      rw [norm_sq_eq_sum_norm_sq]; simp [nbWitnessZ0]
    exact ⟨by dsimp only [nbWitnessPt0]; nlinarith [norm_nonneg nbWitnessOmega0],
      by dsimp only [nbWitnessPt0]; nlinarith [norm_nonneg nbWitnessZ0]⟩
  · intro ω'
    simp_rw [nbWitness_run_const, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
    exact ⟨summable_zero, by simp⟩

/-- Applying `kkt_subsequential_convergence_nonblind` directly to the concrete 4-scan `2 × 2`
ptychographic grid confirms end-to-end joint satisfiability and typeclass inference for both
`.agm` and `.ipm` with `blind = false` and unrestricted `δω`. -/
theorem kkt_subsequential_convergence_nonblind_on_grid (metric : FidelityMetric) :
    ∃ (S : Fin 4 → Matrix (Fin (1 * 1)) (Fin (2 * 2)) ℝ)
      (d : Fin 4 → Fin (1 * 1) → ℝ)
      (δω δz : ℕ → ℝ) (gOmega : ℕ → OmegaEstimator 1 2 4) (gZ : ℕ → ZEstimator 1 2 4)
      (batch : ℕ → (ℕ → Finset (Fin 4)) → Finset (Fin 4)) (pt₀ : ADMMPoint 1 2 4),
      let μ := Measure.infinitePi (Function.const ℕ (uniformBatchMeasure 4 2))
      ∀ᵐ ω₀ ∂μ, ∃ (φ : ℕ → ℕ) (ptStar : ADMMPoint 1 2 4),
        StrictMono φ ∧
        Tendsto (fun k ↦
          admmRun 1 2 4 false (1 : ℂ) metric S d 1 (1 / 2) 1 1 δω δz gOmega gZ batch pt₀ (φ k) ω₀)
          atTop (𝓝 ptStar) ∧
        ptStar.ω = pt₀.ω ∧
        IsNonblindKKTPoint 1 2 4 metric S d 1 (1 / 2) 1 1
          ptStar.u ptStar.ω ptStar.v ptStar.z ptStar.Λ ptStar.y := by
  obtain ⟨S, d, δω, δz, gOmega, gZ, batch, pt₀, hS, _, hd, h_iid, hinit, hassume, hbdd,
    hdual, hδz_nn, hδz_lt, hδz_nsum, hδz_sq⟩ :=
    exists_nonempty_nonblind_kkt_convergence_witness metric
  refine ⟨S, d, δω, δz, gOmega, gZ, batch, pt₀, ?_⟩
  exact kkt_subsequential_convergence_nonblind 1 2 4 2 (by norm_num) (by norm_num) (norm_one) metric
    S hS (fun j k ↦ (hd j k).le) zero_lt_one (by norm_num) (by norm_num) zero_lt_one zero_lt_one
    δω δz gOmega gZ batch h_iid pt₀ hinit hassume (by norm_num : (0 : ℝ) < 2) le_rfl
    hbdd hdual hδz_nn hδz_lt hδz_nsum hδz_sq

end NonblindConvergenceExample

end Papers.arxiv_2301_02386
