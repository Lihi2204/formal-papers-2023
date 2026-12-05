module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12925.LowerBoundMoments

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Concentration and Channel-Family Constructions for the Lower Bound

This module establishes the random-channel constructions and concentration bounds of Section 2
(`main.tex:271-578`) of Oufkir (2023):

1. **Lemma 2.5 (`lem:mean_x-meanU`, `main.tex:410-420`)**: `haar_chiSq_empirical_concentration` —
   Hoeffding concentration (via `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`) of the
   empirical chi-square average over `M` i.i.d. Haar-random channels with probability `≥ 9/10`
   and exact deviation `16 N ε² √(log 10 / M)`.
2. **Lemma 2.2 (`lem:construction`, `main.tex:271-274`)**: `exists_separated_channel_family` —
   existence of an exponentially large (`M = ⌊exp(D² / 15000)⌋`) family of `> 2 ε`-separated
   quantum channels in diamond distance for `din * dout ≥ 256` and `dout ≥ 4`.
3. **Universal clamped-GUE family (`D ≥ 900`)**: `exists_universal_clampedGUE_family` — combines
   the pairwise Gaussian separation bound with a Frobenius-Markov covariance concentration bound
   so ONE deterministic channel family simultaneously satisfies `> 2 ε` diamond separation AND
   the `O(ε² / D)` empirical second-moment bound uniformly over ALL ancilla dimensions `d_anc`,
   input states `ρ`, measurement vectors `φ`, and random seeds `ω`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory Filter Topology ProbabilityTheory Cslib.Quantum
open scoped BigOperators ENNReal NNReal Real Kronecker ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

private local instance instIsProbUnitaryHaarLBF (d : ℕ) : IsProbabilityMeasure (unitaryHaar d) :=
  isProbabilityMeasure_unitaryHaar d

private local instance instIsProbGaussPiLBF (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (gaussPi ι) :=
  isProbabilityMeasure_gaussPi ι

section Lemma25Concentration

/-- Hoeffding upper tail for `M` i.i.d. `[0, B]`-valued random variables on a product probability
space `Measure.pi`: with probability at least `9 / 10`, the empirical average exceeds the mean by
at most `B * √(log 10 / M)`. -/
private theorem pi_iid_Icc_tail {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {M : ℕ} (hM : 0 < M) {g : α → ℝ} {B : ℝ} (hB_nn : 0 ≤ B)
    (hg_meas : Measurable g) (hg_mem : ∀ u, g u ∈ Set.Icc 0 B) :
    let P := Measure.pi (fun _ : Fin M ↦ μ)
    (9 / 10 : ℝ) ≤ P.real
      {Us | (M : ℝ)⁻¹ * ∑ x : Fin M, g (Us x) ≤
        (∫ u, g u ∂μ) + B * Real.sqrt (Real.log 10 / (M : ℝ))} := by
  intro P
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  by_cases hB0 : B = 0
  · have hgood : ∀ Us : Fin M → α,
        (M : ℝ)⁻¹ * ∑ x : Fin M, g (Us x) ≤ (∫ u, g u ∂μ) + B * Real.sqrt (Real.log 10 / M) := by
      intro Us
      have hg0 : ∀ u, g u = 0 := fun u ↦ le_antisymm (hB0 ▸ (hg_mem u).2) (hg_mem u).1
      simp only [hg0, Finset.sum_const_zero, mul_zero, integral_zero, hB0, zero_mul, add_zero,
        le_refl]
    have huniv : {Us : Fin M → α |
        (M : ℝ)⁻¹ * ∑ x : Fin M, g (Us x) ≤
          (∫ u, g u ∂μ) + B * Real.sqrt (Real.log 10 / (M : ℝ))} = Set.univ :=
      Set.eq_univ_iff_forall.mpr hgood
    rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one]; norm_num
  have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
  let X : Fin M → (Fin M → α) → ℝ := fun x Us ↦ g (Us x) - ∫ u, g u ∂μ
  have hindep : iIndepFun X P :=
    iIndepFun_pi fun x ↦ (hg_meas.sub measurable_const).aemeasurable
  let c : Fin M → ℝ≥0 := fun _ ↦ (‖B - (0 : ℝ)‖₊ / 2) ^ 2
  have hsubG : ∀ x ∈ (Finset.univ : Finset (Fin M)), HasSubgaussianMGF (X x) (c x) P := by
    intro x _
    have hmp : MeasurePreserving (Function.eval x) P μ := measurePreserving_eval _ x
    have hmean : ∫ Us, g (Us x) ∂P = ∫ u, g u ∂μ := by
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg_meas.aestronglyMeasurable]
    have hrewX : X x = fun Us ↦ g (Us x) - P[fun Us ↦ g (Us x)] := by
      funext Us; simp only [X, hmean]
    rw [hrewX]
    exact hasSubgaussianMGF_of_mem_Icc
      (hg_meas.comp (measurable_pi_apply x)).aemeasurable
      (Filter.Eventually.of_forall fun Us ↦ hg_mem (Us x))
  let δ : ℝ := B * Real.sqrt ((M : ℝ) * Real.log 10)
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hδ_nn : 0 ≤ δ := mul_nonneg hB_nn (Real.sqrt_nonneg _)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hindep hsubG hδ_nn
  have hsum_c : ((∑ x : Fin M, c x : ℝ≥0) : ℝ) = (M : ℝ) * (B ^ 2 / 4) := by
    simp only [c, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
      coe_nnNorm, Real.norm_eq_abs, abs_of_pos hB_pos]
    ring
  have hexp_eval : -δ ^ 2 / (2 * (∑ x : Fin M, c x : ℝ≥0)) = -(2 * Real.log 10) := by
    rw [hsum_c]
    dsimp only [δ]
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hMpos.le hlog10_pos.le)]
    field_simp [hMpos.ne', hB_pos.ne']
    ring
  have htail_num : P.real {Us | δ ≤ ∑ x : Fin M, X x Us} ≤ 1 / 10 := by
    refine htail.trans ?_
    rw [hexp_eval, Real.exp_neg, show 2 * Real.log 10 = Real.log (10 ^ 2) by
        rw [Real.log_pow]; ring,
      Real.exp_log (by norm_num)]
    norm_num
  let good : Set (Fin M → α) :=
    {Us | (M : ℝ)⁻¹ * ∑ x : Fin M, g (Us x) ≤
      (∫ u, g u ∂μ) + B * Real.sqrt (Real.log 10 / (M : ℝ))}
  let bad : Set (Fin M → α) := {Us | δ ≤ ∑ x : Fin M, X x Us}
  have hcompl_sub : badᶜ ⊆ good := by
    intro Us hUs
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, bad] at hUs
    simp only [Set.mem_ofPred_eq, good]
    have hsumX : ∑ x : Fin M, X x Us =
        (∑ x : Fin M, g (Us x)) - (M : ℝ) * ∫ u, g u ∂μ := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsumX] at hUs
    have hsqrt : δ / (M : ℝ) = B * Real.sqrt (Real.log 10 / (M : ℝ)) := by
      dsimp only [δ]
      rw [Real.sqrt_mul hMpos.le, Real.sqrt_div hlog10_pos.le]
      have hsq : Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ) = (M : ℝ) := Real.mul_self_sqrt hMpos.le
      have hne : Real.sqrt (M : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hMpos).ne'
      field_simp [hMpos.ne', hne]
      linarith only [hsq]
    have hdiv := div_le_div_of_nonneg_right hUs.le hMpos.le
    rw [sub_div, mul_div_cancel_left₀ _ hMpos.ne', hsqrt, div_eq_inv_mul] at hdiv
    linarith only [hdiv]
  have hbad_meas : MeasurableSet bad := by
    have hmeas_sum : Measurable (fun Us : Fin M → α ↦ ∑ x : Fin M, X x Us) := by
      refine Finset.measurable_sum univ fun x _ ↦ ?_
      exact (hg_meas.comp (measurable_pi_apply x)).sub measurable_const
    exact measurableSet_le measurable_const hmeas_sum
  have hcompl_eq : P.real badᶜ = 1 - P.real bad := by
    rw [Measure.real_def, measure_compl hbad_meas (measure_ne_top P bad), measure_univ,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
      Measure.real_def]
  have hmono_good : P.real badᶜ ≤ P.real good := by
    rw [Measure.real_def, Measure.real_def]
    exact ENNReal.toReal_mono (measure_ne_top P good) (measure_mono hcompl_sub)
  linarith only [htail_num, hcompl_eq, hmono_good]

/-- **Lemma 2.5 (`lem:mean_x-meanU`, `main.tex:410-420`)**: for `M` i.i.d. Haar-distributed
unitaries `U : Fin M → U(din * dout)` and any non-adaptive ancilla-assisted algorithm `alg`,
with probability at least `9 / 10` the empirical average of the rank-1 chi-square quantities
exceeds the Haar expectation by at most `16 N ε² √(log 10 / M)`. -/
theorem haar_chiSq_empirical_concentration {din dout M : ℕ}
    (hdin : 0 < din) (hdout : 0 < dout) (hM : 0 < M)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4)
    (alg : NonAdaptiveAncillaAlg din dout) :
    let D := din * dout
    let dep := depolarizingChannel din dout hdout
    let μ := unitaryHaar D
    let P := Measure.pi (fun _ : Fin M ↦ μ)
    let lam : (t : Fin alg.numMeasurements) →
        (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout) → ℝ := fun t p ↦
      (alg.step t).refineRankOne.povm.densityProb
        (tensorIdMap (Fin (alg.step t).ancillaDim) dep.toLinearMap (alg.step t).inputState) p
    let Phi : Matrix.unitaryGroup (Fin D) ℂ → (t : Fin alg.numMeasurements) →
        (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout) → ℝ := fun U t p ↦
      let step := alg.step t
      let φ := ((step.povm.posSemidef p.1).isHermitian.eigenvectorBasis p.2).ofLp
      (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
          ((haarChannel hdin hdout U hε0 hε1).toLinearMap - dep.toLinearMap)
          step.inputState).mulVec φ).re /
      (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
          step.inputState).mulVec φ).re
    (9 / 10 : ℝ) ≤ P.real
      {Us : Fin M → Matrix.unitaryGroup (Fin D) ℂ |
        (M : ℝ)⁻¹ * ∑ x : Fin M, ∑ t : Fin alg.numMeasurements,
            ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
              lam t p * (Phi (Us x) t p) ^ 2 ≤
          (∑ t : Fin alg.numMeasurements,
            ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
              lam t p * ∫ U, (Phi U t p) ^ 2 ∂μ) +
          16 * (alg.numMeasurements : ℝ) * ε ^ 2 * Real.sqrt (Real.log 10 / (M : ℝ))} := by
  intro D dep μ P lam Phi
  have hD : 0 < D := Nat.mul_pos hdin hdout
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  -- Single-sample bounded continuous functional `g(U)`
  let g : Matrix.unitaryGroup (Fin D) ℂ → ℝ := fun U ↦
    ∑ t : Fin alg.numMeasurements,
      ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
        lam t p * (Phi U t p) ^ 2
  have hPhi_bdd : ∀ (U : Matrix.unitaryGroup (Fin D) ℂ) (t : Fin alg.numMeasurements)
      (p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout)),
      |Phi U t p| ≤ 4 * ε := fun U t ⟨o, k⟩ ↦ by
    let step := alg.step t
    let φ := ((step.povm.posSemidef o).isHermitian.eigenvectorBasis k).ofLp
    have hd_nn : 0 ≤ (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
        step.inputState).mulVec φ).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (dep.isDensityMatrix_tensorIdMap step.isDensityMatrix_input).posSemidef).2 φ)).1
    dsimp only [Phi]
    rcases eq_or_lt_of_le hd_nn with hd0 | hd_pos
    · rw [← hd0, div_zero, abs_zero]; linarith only [hε0]
    · rw [abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos]
      exact haarChannel_perturbation_bound hdin hdout U hε0 hε1
        step.isDensityMatrix_input.posSemidef φ
  have hlam_nn : ∀ t p, 0 ≤ lam t p := fun t p ↦
    POVM.densityProb_nonneg _
      (dep.isDensityMatrix_tensorIdMap (alg.step t).isDensityMatrix_input).posSemidef p
  have hlam_sum : ∀ t : Fin alg.numMeasurements,
      ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout), lam t p = 1 :=
    fun t ↦
      (POVM.sum_densityProb (alg.step t).refineRankOne.povm
        (tensorIdMap (Fin (alg.step t).refineRankOne.ancillaDim) dep.toLinearMap
          (alg.step t).refineRankOne.inputState)).trans
        (by rw [(dep.isDensityMatrix_tensorIdMap
          (alg.step t).refineRankOne.isDensityMatrix_input).trace_eq_one, Complex.one_re])
  have hg_mem : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
      g U ∈ Set.Icc (0 : ℝ) (16 * (alg.numMeasurements : ℝ) * ε ^ 2) := fun U ↦ by
    refine ⟨Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun p _ ↦
        mul_nonneg (hlam_nn t p) (sq_nonneg _), ?_⟩
    calc g U
        ≤ ∑ t : Fin alg.numMeasurements,
            ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
              lam t p * (16 * ε ^ 2) := by
          refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun p _ ↦
            mul_le_mul_of_nonneg_left ?_ (hlam_nn t p)
          have hb := hPhi_bdd U t p
          have hsq : |Phi U t p| ^ 2 ≤ (4 * ε) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hb 2
          rw [sq_abs] at hsq
          linarith only [hsq]
      _ = ∑ _t : Fin alg.numMeasurements, (16 * ε ^ 2) := by
          refine Finset.sum_congr rfl fun t _ ↦ by
            rw [← Finset.sum_mul, hlam_sum t, one_mul]
      _ = 16 * (alg.numMeasurements : ℝ) * ε ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- Continuity of `Phi U t p` in `U` (and hence of `g`)
  have hcont_Phi : ∀ (t : Fin alg.numMeasurements)
      (p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout)),
      Continuous (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ Phi U t p) := fun t ⟨o, k⟩ ↦ by
    let step := alg.step t
    let φ := ((step.povm.posSemidef o).isHermitian.eigenvectorBasis k).ofLp
    let S := probeChoiMat step.inputState φ
    let H₁ := unreindexMat S
    let H₂ := unreindexMat (partialTraceRight S ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
    let H := H₁ - H₂
    have hH : H.IsHermitian :=
      (probeChoiMat_diff_trace_sq_le hdout (probeChoiMat_posSemidef
        step.isDensityMatrix_input.posSemidef φ)).1
    have hnum : ∀ U : Matrix.unitaryGroup (Fin D) ℂ,
        (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim)
          ((haarChannel hdin hdout U hε0 hε1).toLinearMap - dep.toLinearMap)
          step.inputState).mulVec φ).re = (2 * ε / (D : ℝ)) * (U.1 * H).trace.re := fun U ↦ by
      rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin, choiState_haarChannel]
      have hsub := haarChoiState_sub_depolarizing hdout U ε
      dsimp only at hsub
      rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr : ((reindexMat (U.1 + U.1ᴴ) -
          partialTraceRight (reindexMat (U.1 + U.1ᴴ)) ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) * S).trace =
          ((U.1 + U.1ᴴ) * H).trace := by
        rw [Matrix.sub_mul, Matrix.trace_sub, trace_partialTraceRight_kronecker_mul]
        have h1 : (reindexMat (U.1 + U.1ᴴ) * S).trace = ((U.1 + U.1ᴴ) * H₁).trace := by
          rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
        have h2 : (reindexMat (U.1 + U.1ᴴ) * (partialTraceRight S ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).trace =
            ((U.1 + U.1ᴴ) * H₂).trace := by
          rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
        rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]
      have hsym : ((U.1 + U.1ᴴ) * H).trace.re = 2 * (U.1 * H).trace.re := by
        rw [Matrix.add_mul, Matrix.trace_add, Complex.add_re]
        have hc : (U.1ᴴ * H).trace = star (U.1 * H).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, Matrix.trace_mul_comm]
        rw [hc, Complex.star_def, Complex.conj_re]; ring
      rw [htr, hsym]; ring
    have hsumC : ∀ {α : Type} [DecidableEq α] (s : Finset α)
        (f : α → Matrix.unitaryGroup (Fin D) ℂ → ℂ),
        (∀ i ∈ s, Continuous (f i)) → Continuous (fun U ↦ ∑ i ∈ s, f i U) := by
      intro α _ s f hf
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | @insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    have hcont_tr : Continuous (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ (U.1 * H).trace) := by
      have hrew : (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ (U.1 * H).trace) =
          fun U ↦ ∑ a : Fin D, ∑ b : Fin D, U.1 a b * H b a := by
        funext U; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [hrew]
      exact hsumC univ (fun a U ↦ ∑ b : Fin D, U.1 a b * H b a) fun a _ ↦
        hsumC univ (fun b U ↦ U.1 a b * H b a) fun b _ ↦
          (continuous_unitary_entry a b).mul continuous_const
    have hrew_Phi : (fun U : Matrix.unitaryGroup (Fin D) ℂ ↦ Phi U t (o, k)) =
        fun U ↦ ((2 * ε / (D : ℝ)) * (U.1 * H).trace.re) /
          (star φ ⬝ᵥ (tensorIdMap (Fin step.ancillaDim) dep.toLinearMap
            step.inputState).mulVec φ).re :=
      funext fun U ↦ by dsimp only [Phi]; rw [hnum U]
    rw [hrew_Phi]
    exact (continuous_const.mul (Complex.continuous_re.comp hcont_tr)).div_const _
  have hsumR : ∀ {α : Type} [DecidableEq α] (s : Finset α)
      (f : α → Matrix.unitaryGroup (Fin D) ℂ → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun U ↦ ∑ i ∈ s, f i U) := by
    intro α _ s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hcont_g : Continuous g := by
    classical
    exact hsumR univ
      (fun t U ↦ ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
        lam t p * (Phi U t p) ^ 2)
      fun t _ ↦ hsumR univ (fun p U ↦ lam t p * (Phi U t p) ^ 2) fun p _ ↦
        continuous_const.mul ((hcont_Phi t p).pow 2)
  have hEg_eq : (∫ U, g U ∂μ) =
      ∑ t : Fin alg.numMeasurements,
        ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
          lam t p * ∫ U, (Phi U t p) ^ 2 ∂μ := by
    have hint_tp : ∀ t p, Integrable (fun U ↦ lam t p * (Phi U t p) ^ 2) μ := fun t p ↦
      integrable_of_continuous_unitaryHaar (continuous_const.mul ((hcont_Phi t p).pow 2))
    rw [integral_finsetSum univ fun t _ ↦ integrable_finsetSum univ fun p _ ↦ hint_tp t p]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_finsetSum univ fun p _ ↦ hint_tp t p]
    exact Finset.sum_congr rfl fun p _ ↦ integral_const_mul _ _
  -- Apply generic i.i.d. Hoeffding bound on `[0, 16 * N * ε²]`
  let B : ℝ := 16 * (alg.numMeasurements : ℝ) * ε ^ 2
  have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
  have htail := pi_iid_Icc_tail (μ := μ) hM hB_nn hcont_g.measurable hg_mem
  have hset_eq : {Us : Fin M → Matrix.unitaryGroup (Fin D) ℂ |
      (M : ℝ)⁻¹ * ∑ x : Fin M, ∑ t : Fin alg.numMeasurements,
          ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
            lam t p * (Phi (Us x) t p) ^ 2 ≤
        (∑ t : Fin alg.numMeasurements,
          ∑ p : (alg.step t).Outcome × (Fin (alg.step t).ancillaDim × Fin dout),
            lam t p * ∫ U, (Phi U t p) ^ 2 ∂μ) +
        16 * (alg.numMeasurements : ℝ) * ε ^ 2 * Real.sqrt (Real.log 10 / (M : ℝ))} =
      {Us : Fin M → Matrix.unitaryGroup (Fin D) ℂ |
        (M : ℝ)⁻¹ * ∑ x : Fin M, g (Us x) ≤
          (∫ U, g U ∂μ) + B * Real.sqrt (Real.log 10 / (M : ℝ))} := by
    ext Us; simp only [Set.mem_ofPred_eq, g, hEg_eq, B]
  change (9 / 10 : ℝ) ≤ P.real _
  rw [hset_eq]
  exact htail

end Lemma25Concentration

section UniversalClampedGUEFamily

/-- Elementary exponential growth lower bound: for `D ≥ 900` and `M = ⌊exp(D² / 15000)⌋`,
we have `160 * D⁴ ≤ M` and `1 ≤ M`. -/
private theorem card_clampedGUE_lower_bound {D : ℕ} (hD900 : 900 ≤ D) :
    let M : ℕ := Nat.floor (Real.exp ((D : ℝ) ^ 2 / 15000))
    160 * (D : ℝ) ^ 4 ≤ (M : ℝ) ∧ 1 ≤ M := by
  intro M
  have hD_r : (900 : ℝ) ≤ D := by exact_mod_cast hD900
  let u : ℝ := (D : ℝ) ^ 2 / 15000
  have hu54 : (54 : ℝ) ≤ u := by dsimp only [u]; nlinarith only [hD_r]
  have hx1 : (1 : ℝ) ≤ u / 50 := by linarith only [hu54]
  have hexp_ge : (1 + u / 50) ^ 50 ≤ Real.exp u := by
    have h1 : 1 + u / 50 ≤ Real.exp (u / 50) := by linarith only [Real.add_one_le_exp (u / 50)]
    have hpow : (1 + u / 50) ^ 50 ≤ (Real.exp (u / 50)) ^ 50 :=
      pow_le_pow_left₀ (by linarith only [hx1]) h1 50
    have heq : (Real.exp (u / 50)) ^ 50 = Real.exp u := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [heq] at hpow
  have hpoly : (2 : ℝ) ^ 48 * ((u / 50) ^ 2 + 1) ≤ (1 + u / 50) ^ 50 := by
    have h48 : (2 : ℝ) ^ 48 ≤ (1 + u / 50) ^ 48 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hx1]) 48
    have h2 : (u / 50) ^ 2 + 1 ≤ (1 + u / 50) ^ 2 := by nlinarith only [hx1]
    calc (2 : ℝ) ^ 48 * ((u / 50) ^ 2 + 1)
        ≤ (1 + u / 50) ^ 48 * (1 + u / 50) ^ 2 :=
          mul_le_mul h48 h2 (by positivity) (by positivity)
      _ = (1 + u / 50) ^ 50 := by ring
  have hbig : 160 * (D : ℝ) ^ 4 + 1 ≤ Real.exp u := by
    have hDu : 160 * (D : ℝ) ^ 4 = 36000000000 * u ^ 2 := by dsimp only [u]; ring
    have hcoef : (36000000000 : ℝ) * 2500 ≤ (2 : ℝ) ^ 48 := by norm_num
    have h1 : 160 * (D : ℝ) ^ 4 + 1 ≤ (2 : ℝ) ^ 48 * ((u / 50) ^ 2 + 1) := by
      rw [hDu]
      have hu2_nn : 0 ≤ u ^ 2 := sq_nonneg u
      have hterm1 : (36000000000 : ℝ) * u ^ 2 ≤ (2 : ℝ) ^ 48 * (u / 50) ^ 2 := by
        have : (2 : ℝ) ^ 48 * (u / 50) ^ 2 = ((2 : ℝ) ^ 48 / 2500) * u ^ 2 := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith only [hcoef]) hu2_nn
      have hterm2 : (1 : ℝ) ≤ (2 : ℝ) ^ 48 := by norm_num
      linarith only [hterm1, hterm2]
    exact h1.trans (hpoly.trans hexp_ge)
  have hfl : Real.exp u - 1 < (M : ℝ) := Nat.sub_one_lt_floor (Real.exp u)
  have hM_ge : 160 * (D : ℝ) ^ 4 ≤ (M : ℝ) := by linarith only [hbig, hfl]
  have hM1 : 1 ≤ M := by
    have hD2 : (1 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith only [hD_r]
    have hD4 : (1 : ℝ) ≤ (D : ℝ) ^ 4 := by nlinarith only [hD2]
    have h1 : (1 : ℝ) ≤ (M : ℝ) := by linarith only [hM_ge, hD4]
    exact_mod_cast h1
  exact ⟨hM_ge, hM1⟩

/-- Pairwise union bound: for `1 ≤ din`, `4 ≤ dout`, `256 ≤ din * dout`, `0 < ε ≤ 1/16`,
`M = ⌊exp(D² / 15000)⌋`, and `M` i.i.d. clamped-GUE draws under `Measure.pi`, the probability
that some distinct pair `(a, b)` fails to be strictly `> 2 ε`-separated in diamond distance is
at most `1 / 16`. -/
private theorem clampedGUE_pairwise_union_bound {din dout : ℕ}
    (hdin : 1 ≤ din) (hdout : 4 ≤ dout) (hD256 : 256 ≤ din * dout)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let D := din * dout
    let M : ℕ := Nat.floor (Real.exp ((D : ℝ) ^ 2 / 15000))
    let μ := gaussPi (Fin D × Fin D)
    let P := Measure.pi (fun _ : Fin M ↦ μ)
    let β := 3 * ε
    have hβ0 : 0 ≤ β := by linarith only [hε0]
    have hβ1 : β ≤ 1 / 4 := by linarith only [hε1]
    P.real {x : Fin M → (Fin D × Fin D → ℝ) |
      ∃ a b : Fin M, a ≠ b ∧
        diamondDist (clampedGUEChannel (by omega) (by omega) hβ0 hβ1 (x a))
          (clampedGUEChannel (by omega) (by omega) hβ0 hβ1 (x b)) ≤ 2 * ε} ≤ 1 / 16 := by
  intro D M μ P β hβ0 hβ1
  have hdin_pos : 0 < din := by omega
  have hdout_pos : 0 < dout := by omega
  have hD256_r : (256 : ℝ) ≤ D := by exact_mod_cast hD256
  let badPair : Fin M → Fin M → Set (Fin M → (Fin D × Fin D → ℝ)) := fun a b ↦
    {x | (clampedGUEChoiState din dout β (x a) -
      clampedGUEChoiState din dout β (x b)).traceNorm ≤ 2 * ε}
  let badAll : Set (Fin M → (Fin D × Fin D → ℝ)) :=
    {x | ∃ a b : Fin M, a ≠ b ∧
      diamondDist (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x a))
        (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x b)) ≤ 2 * ε}
  have hsub : badAll ⊆ ⋃ a : Fin M, ⋃ b : Fin M, ⋃ (_ : a ≠ b), badPair a b := by
    intro x ⟨a, b, hab, hle⟩
    refine Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr ⟨b, Set.mem_iUnion.mpr ⟨hab, ?_⟩⟩⟩
    have htr_le := choiState_traceNorm_le_diamondDist hdin_pos
      (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x a))
      (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x b))
    rw [choiState_clampedGUEChannel, choiState_clampedGUEChannel] at htr_le
    exact htr_le.trans hle
  have hpair_tail : ∀ a b : Fin M, a ≠ b →
      P.real (badPair a b) ≤ Real.exp (-((D : ℝ) ^ 2) / 4800) := fun a b hab ↦ by
    have hmp : MeasurePreserving (fun x : Fin M → (Fin D × Fin D → ℝ) ↦ (x a, x b)) P (μ.prod μ) :=
      TauCeti.measurePreserving_eval_pair (fun _ : Fin M ↦ μ) hab
    let E : Set ((Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ)) :=
      {p | (clampedGUEChoiState din dout β p.1 -
        clampedGUEChoiState din dout β p.2).traceNorm ≤ 2 * ε}
    have hE_meas : MeasurableSet E := by
      have hlip := clampedGUEChoiState_pairwise_lipschitz hdin_pos hdout_pos hβ0
      have hK_nn : 0 ≤ 4 * Real.sqrt 2 * β / (D : ℝ) := by positivity
      have hcont_sum : Continuous (fun q : (Fin D × Fin D) ⊕ (Fin D × Fin D) → ℝ ↦
          (clampedGUEChoiState din dout β (fun i ↦ q (Sum.inl i)) -
            clampedGUEChoiState din dout β (fun i ↦ q (Sum.inr i))).traceNorm) :=
        continuous_of_eucLipschitz hK_nn hlip
      have hcont_inv : Continuous (sumGaussEquiv (Fin D × Fin D)).symm := by
        refine continuous_pi fun k ↦ ?_
        have hrew : (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
            (sumGaussEquiv (Fin D × Fin D)).symm p k) = fun p ↦ Sum.elim p.1 p.2 k :=
          funext fun p ↦ congrFun (sumGaussEquiv_symm_apply _ p) k
        rw [hrew]
        cases k with
        | inl i => exact (continuous_apply i).comp continuous_fst
        | inr i => exact (continuous_apply i).comp continuous_snd
      have hcont_E : Continuous (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
          (clampedGUEChoiState din dout β p.1 -
            clampedGUEChoiState din dout β p.2).traceNorm) := by
        have heq : (fun p : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦
            (clampedGUEChoiState din dout β p.1 -
              clampedGUEChoiState din dout β p.2).traceNorm) =
            (fun q : (Fin D × Fin D) ⊕ (Fin D × Fin D) → ℝ ↦
              (clampedGUEChoiState din dout β (fun i ↦ q (Sum.inl i)) -
                clampedGUEChoiState din dout β (fun i ↦ q (Sum.inr i))).traceNorm) ∘
              (sumGaussEquiv (Fin D × Fin D)).symm := funext fun p ↦ by
          simp only [Function.comp_apply]
          have h1 : (fun i ↦ (sumGaussEquiv (Fin D × Fin D)).symm p (Sum.inl i)) = p.1 :=
            funext fun i ↦ by rw [sumGaussEquiv_symm_apply]; rfl
          have h2 : (fun i ↦ (sumGaussEquiv (Fin D × Fin D)).symm p (Sum.inr i)) = p.2 :=
            funext fun i ↦ by rw [sumGaussEquiv_symm_apply]; rfl
          rw [h1, h2]
        rw [heq]; exact hcont_sum.comp hcont_inv
      exact measurableSet_le hcont_E.measurable measurable_const
    have hpre : badPair a b = (fun x : Fin M → (Fin D × Fin D → ℝ) ↦ (x a, x b)) ⁻¹' E := rfl
    rw [hpre, Measure.real_def, ← Measure.map_apply hmp.measurable hE_meas, hmp.map_eq,
      ← Measure.real_def]
    exact clampedGUEChoiState_pairwise_tail hdin hdout hD256 hε0 hε1
  have hunion : P.real badAll ≤ ∑ a : Fin M, ∑ b : Fin M,
      if a ≠ b then P.real (badPair a b) else 0 := by
    calc P.real badAll
        ≤ P.real (⋃ a ∈ (Finset.univ : Finset (Fin M)),
            ⋃ b ∈ (Finset.univ : Finset (Fin M)),
              if a ≠ b then badPair a b else ∅) := by
          rw [Measure.real_def, Measure.real_def]
          refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun x hx ↦ ?_)
          rcases Set.mem_iUnion.mp (hsub hx) with ⟨a, ha⟩
          rcases Set.mem_iUnion.mp ha with ⟨b, hb⟩
          rcases Set.mem_iUnion.mp hb with ⟨hab, hmem⟩
          exact Set.mem_biUnion (Finset.mem_univ a) <|
            Set.mem_biUnion (Finset.mem_univ b) <| by simpa [hab] using hmem
      _ ≤ ∑ a : Fin M, P.real (⋃ b ∈ (Finset.univ : Finset (Fin M)),
            if a ≠ b then badPair a b else ∅) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ a : Fin M, ∑ b : Fin M, P.real (if a ≠ b then badPair a b else ∅) :=
          Finset.sum_le_sum fun a _ ↦ measureReal_biUnion_finset_le _ _
      _ = ∑ a : Fin M, ∑ b : Fin M, if a ≠ b then P.real (badPair a b) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          by_cases hab : a ≠ b <;> simp [hab]
  have hsum_le : ∑ a : Fin M, ∑ b : Fin M,
      (if a ≠ b then P.real (badPair a b) else 0) ≤
      (M : ℝ) ^ 2 * Real.exp (-((D : ℝ) ^ 2) / 4800) := by
    calc ∑ a : Fin M, ∑ b : Fin M, (if a ≠ b then P.real (badPair a b) else 0)
        ≤ ∑ _a : Fin M, ∑ _b : Fin M, Real.exp (-((D : ℝ) ^ 2) / 4800) := by
          refine Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs with hab
          · exact hpair_tail a b hab
          · positivity
      _ = (M : ℝ) ^ 2 * Real.exp (-((D : ℝ) ^ 2) / 4800) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hM_le : (M : ℝ) ≤ Real.exp ((D : ℝ) ^ 2 / 15000) :=
    Nat.floor_le (Real.exp_pos _).le
  have hnum : (M : ℝ) ^ 2 * Real.exp (-((D : ℝ) ^ 2) / 4800) ≤ 1 / 16 := by
    calc (M : ℝ) ^ 2 * Real.exp (-((D : ℝ) ^ 2) / 4800)
        ≤ (Real.exp ((D : ℝ) ^ 2 / 15000)) ^ 2 * Real.exp (-((D : ℝ) ^ 2) / 4800) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Nat.cast_nonneg M) hM_le 2) (Real.exp_pos _).le
      _ = Real.exp (-(3 * (D : ℝ) ^ 2 / 40000)) := by
          rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-4) := by
          refine Real.exp_le_exp.mpr ?_
          nlinarith only [hD256_r]
      _ ≤ 1 / 16 := by
          rw [Real.exp_neg, show (4 : ℝ) = (4 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h16 : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
            calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
              _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
          rw [one_div]
          exact inv_anti₀ (by norm_num) h16
  exact hunion.trans (hsum_le.trans hnum)

/-- **Lemma 2.2 (`lem:construction`, `main.tex:271-274`)**: for `1 ≤ din`, `4 ≤ dout`,
`256 ≤ din * dout`, and `0 < ε ≤ 1/16`, there exists a family of `M = ⌊exp((din * dout)² / 15000)⌋`
quantum channels whose pairwise diamond distances are strictly greater than `2 ε` (hence in
particular `> ε / 2`). -/
theorem exists_separated_channel_family {din dout : ℕ}
    (hdin : 1 ≤ din) (hdout : 4 ≤ dout) (hD256 : 256 ≤ din * dout)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let D := din * dout
    let M : ℕ := Nat.floor (Real.exp ((D : ℝ) ^ 2 / 15000))
    1 ≤ M ∧ ∃ ch : Fin M → QuantumChannel din dout,
      ∀ a b : Fin M, a ≠ b → 2 * ε < diamondDist (ch a) (ch b) := by
  intro D M
  have hD256_r : (256 : ℝ) ≤ D := by exact_mod_cast hD256
  have hM1 : 1 ≤ M := by
    have h1 : (1 : ℝ) ≤ Real.exp ((D : ℝ) ^ 2 / 15000) :=
      Real.one_le_exp (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr h1).ne'
  refine ⟨hM1, ?_⟩
  let β := 3 * ε
  have hβ0 : 0 ≤ β := by linarith only [hε0]
  have hβ1 : β ≤ 1 / 4 := by linarith only [hε1]
  have hbad := clampedGUE_pairwise_union_bound hdin hdout hD256 hε0 hε1
  by_contra hnone
  push Not at hnone
  have huniv : {x : Fin M → (Fin D × Fin D → ℝ) |
      ∃ a b : Fin M, a ≠ b ∧
        diamondDist (clampedGUEChannel (by omega) (by omega) hβ0 hβ1 (x a))
          (clampedGUEChannel (by omega) (by omega) hβ0 hβ1 (x b)) ≤ 2 * ε} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦
      hnone (fun j ↦ clampedGUEChannel (by omega) (by omega) hβ0 hβ1 (x j))
  dsimp only at hbad
  rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one] at hbad
  norm_num at hbad

/-- Frobenius-Markov covariance concentration for the traceless clamped-GUE ensemble:
for `M` i.i.d. draws `x : Fin M → (Fin D × Fin D → ℝ)` (`0 < M`, `0 < D`), the empirical
fourth-order entry tensor `Â(x)` stays within squared Frobenius distance `10 D² / M` of its
expectation `Ā` with probability at least `9 / 10` (failure probability `≤ 1 / 10`). -/
private theorem clampedGUE₀_covariance_frob_markov {D M : ℕ} (hD : 0 < D) (hM : 0 < M) :
    let μ := gaussPi (Fin D × Fin D)
    let P := Measure.pi (fun _ : Fin M ↦ μ)
    let A : (Fin D × Fin D → ℝ) → (Fin D × Fin D) → (Fin D × Fin D) → ℂ := fun z p q ↦
      clampedGUE₀ D z p.1 p.2 * clampedGUE₀ D z q.1 q.2
    let Abar : (Fin D × Fin D) → (Fin D × Fin D) → ℂ := fun p q ↦ ∫ z, A z p q ∂μ
    let Ahat : (Fin M → (Fin D × Fin D → ℝ)) → (Fin D × Fin D) → (Fin D × Fin D) → ℂ :=
      fun x p q ↦ (M : ℂ)⁻¹ * ∑ j : Fin M, A (x j) p q
    P.real {x | 10 * (D : ℝ) ^ 2 / (M : ℝ) ≤
      ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2} ≤ 1 / 10 := by
  intro μ P A Abar Ahat
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hcont_X0 : ∀ a b : Fin D, Continuous (fun z : Fin D × Fin D → ℝ ↦ clampedGUE₀ D z a b) :=
    fun a b ↦ (continuous_apply b).comp ((continuous_apply a).comp (continuous_clampedGUE₀ hD))
  have hbdd_X0 : ∀ z a b, ‖clampedGUE₀ D z a b‖ ≤ 2 := fun z a b ↦
    (norm_entry_le_opNorm _ a b).trans (clampedGUE₀_opNorm_le_two hD z)
  have hcont_A : ∀ p q : Fin D × Fin D, Continuous (fun z ↦ A z p q) := fun p q ↦
    (hcont_X0 p.1 p.2).mul (hcont_X0 q.1 q.2)
  have hbdd_A : ∀ z p q, ‖A z p q‖ ≤ 4 := fun z p q ↦ by
    rw [norm_mul]
    have h1 := hbdd_X0 z p.1 p.2
    have h2 := hbdd_X0 z q.1 q.2
    nlinarith only [h1, h2, norm_nonneg (clampedGUE₀ D z p.1 p.2),
      norm_nonneg (clampedGUE₀ D z q.1 q.2)]
  have hint_A : ∀ p q, Integrable (fun z ↦ A z p q) μ := fun p q ↦
    Integrable.of_bound (hcont_A p q).aestronglyMeasurable 4
      (Filter.Eventually.of_forall fun z ↦ hbdd_A z p q)
  -- Per-entry variance identity `∫ x, ‖Ahat x p q - Abar p q‖² ∂P ≤ (1/M) ∫ z, ‖A z p q‖² ∂μ`
  have hvar_pq : ∀ p q : Fin D × Fin D,
      Integrable (fun x ↦ ‖Ahat x p q - Abar p q‖ ^ 2) P ∧
      (∫ x, ‖Ahat x p q - Abar p q‖ ^ 2 ∂P) ≤ (M : ℝ)⁻¹ * ∫ z, ‖A z p q‖ ^ 2 ∂μ := fun p q ↦ by
    let Y : (Fin D × Fin D → ℝ) → ℂ := fun z ↦ A z p q - Abar p q
    have hY_cont : Continuous Y := (hcont_A p q).sub continuous_const
    have hY_bdd : ∀ z, ‖Y z‖ ≤ 8 := fun z ↦ by
      have hbar : ‖Abar p q‖ ≤ 4 := by
        calc ‖∫ z, A z p q ∂μ‖ ≤ ∫ z, ‖A z p q‖ ∂μ := norm_integral_le_integral_norm _
          _ ≤ ∫ _z, (4 : ℝ) ∂μ :=
              integral_mono (hint_A p q).norm (integrable_const 4) (fun z ↦ hbdd_A z p q)
          _ = 4 := by simp
      exact (norm_sub_le _ _).trans (by linarith only [hbdd_A z p q, hbar])
    have hY_int : Integrable Y μ :=
      Integrable.of_bound hY_cont.aestronglyMeasurable 8 (Filter.Eventually.of_forall hY_bdd)
    have hY_mean : ∫ z, Y z ∂μ = 0 := by
      rw [integral_sub (hint_A p q) (integrable_const _)]
      simp [Abar]
    have hrew : ∀ x : Fin M → (Fin D × Fin D → ℝ),
        ‖Ahat x p q - Abar p q‖ ^ 2 =
        ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, (Y (x j) * star (Y (x k))).re := fun x ↦ by
      have hdiff : Ahat x p q - Abar p q = (M : ℂ)⁻¹ * ∑ j : Fin M, Y (x j) := by
        simp only [Ahat, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_sub]
        rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
      rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      have hsq_sum : ‖∑ j : Fin M, Y (x j)‖ ^ 2 =
          ∑ j : Fin M, ∑ k : Fin M, (Y (x j) * star (Y (x k))).re := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
          ← Complex.mul_conj, ← Complex.star_def, star_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Complex.re_sum _ _
      rw [hsq_sum]
    have hint_jk : ∀ j k : Fin M,
        Integrable (fun x : Fin M → (Fin D × Fin D → ℝ) ↦ (Y (x j) * star (Y (x k))).re) P :=
      fun j k ↦ by
        have hcont : Continuous (fun x : Fin M → (Fin D × Fin D → ℝ) ↦
            (Y (x j) * star (Y (x k))).re) :=
          Complex.continuous_re.comp <|
            (hY_cont.comp (continuous_apply j)).mul
              (continuous_star.comp (hY_cont.comp (continuous_apply k)))
        exact Integrable.of_bound hcont.aestronglyMeasurable 64 <| Filter.Eventually.of_forall
          fun x ↦ by
            rw [Real.norm_eq_abs]
            calc |(Y (x j) * star (Y (x k))).re|
                ≤ ‖Y (x j) * star (Y (x k))‖ := Complex.abs_re_le_norm _
              _ = ‖Y (x j)‖ * ‖Y (x k)‖ := by rw [norm_mul, norm_star]
              _ ≤ 8 * 8 := mul_le_mul (hY_bdd _) (hY_bdd _) (norm_nonneg _) (by norm_num)
              _ = 64 := by norm_num
    have hint_sq : Integrable (fun x ↦ ‖Ahat x p q - Abar p q‖ ^ 2) P := by
      have hfn : (fun x ↦ ‖Ahat x p q - Abar p q‖ ^ 2) =
          fun x ↦ ((M : ℝ) ^ 2)⁻¹ * ∑ j : Fin M, ∑ k : Fin M, (Y (x j) * star (Y (x k))).re :=
        funext hrew
      rw [hfn]
      exact (integrable_finsetSum univ fun j _ ↦
        integrable_finsetSum univ fun k _ ↦ hint_jk j k).const_mul _
    refine ⟨hint_sq, ?_⟩
    simp_rw [hrew]
    rw [integral_const_mul, integral_finsetSum univ fun j _ ↦
      integrable_finsetSum univ fun k _ ↦ hint_jk j k]
    have hdiag : ∀ j : Fin M,
        (∫ x, ∑ k : Fin M, (Y (x j) * star (Y (x k))).re ∂P) = ∫ z, ‖Y z‖ ^ 2 ∂μ := fun j ↦ by
      rw [integral_finsetSum univ fun k _ ↦ hint_jk j k]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (by simp)]
      · have hmp : MeasurePreserving (Function.eval j) P μ := measurePreserving_eval _ j
        have h1 : ∫ x, (Y (x j) * star (Y (x j))).re ∂P =
            ∫ x, ‖Y (Function.eval j x)‖ ^ 2 ∂P :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            simp only [Function.eval, Complex.star_def, Complex.mul_conj, Complex.ofReal_re,
              Complex.normSq_eq_norm_sq])
        have hmeas_sq : AEStronglyMeasurable (fun z : Fin D × Fin D → ℝ ↦ ‖Y z‖ ^ 2)
            (Measure.map (Function.eval j) P) :=
          (hY_cont.norm.pow 2).aestronglyMeasurable
        rw [h1, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_sq]
      · have hmp := TauCeti.measurePreserving_eval_pair (fun _ : Fin M ↦ μ) (Ne.symm hkj)
        have hcont_prod : Continuous
            (fun w : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦ Y w.1 * star (Y w.2)) :=
          (hY_cont.comp continuous_fst).mul (continuous_star.comp (hY_cont.comp continuous_snd))
        have hmeas_re : AEStronglyMeasurable
            (fun w : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦ (Y w.1 * star (Y w.2)).re)
            (Measure.map (fun x : Fin M → (Fin D × Fin D → ℝ) ↦ (x j, x k)) P) :=
          (Complex.continuous_re.comp hcont_prod).aestronglyMeasurable
        have hpair : ∫ x, (Y (x j) * star (Y (x k))).re ∂P =
            ∫ w, (Y w.1 * star (Y w.2)).re ∂(μ.prod μ) := by
          rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hmeas_re]
        rw [hpair]
        have hint_prod : Integrable
            (fun w : (Fin D × Fin D → ℝ) × (Fin D × Fin D → ℝ) ↦ Y w.1 * star (Y w.2))
            (μ.prod μ) :=
          Integrable.of_bound hcont_prod.aestronglyMeasurable 64 <|
            Filter.Eventually.of_forall fun w ↦ by
              rw [norm_mul, norm_star]
              exact (mul_le_mul (hY_bdd _) (hY_bdd _) (norm_nonneg _) (by norm_num)).trans
                (by norm_num)
        change ∫ w, Complex.reCLM (Y w.1 * star (Y w.2)) ∂(μ.prod μ) = 0
        rw [Complex.reCLM.integral_comp_comm hint_prod,
          integral_prod_mul (f := Y) (g := fun z ↦ star (Y z)), hY_mean, zero_mul, map_zero]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hY_le : (∫ z, ‖Y z‖ ^ 2 ∂μ) ≤ ∫ z, ‖A z p q‖ ^ 2 ∂μ := by
      have hexp : ∀ z, ‖Y z‖ ^ 2 =
          ‖A z p q‖ ^ 2 - 2 * (A z p q * star (Abar p q)).re + ‖Abar p q‖ ^ 2 := fun z ↦ by
        have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        rw [hsq (Y z), hsq (A z p q), hsq (Abar p q)]
        dsimp only [Y]
        rw [star_sub]
        have h1 : (A z p q - Abar p q) * (star (A z p q) - star (Abar p q)) =
            A z p q * star (A z p q) - A z p q * star (Abar p q) -
              Abar p q * star (A z p q) + Abar p q * star (Abar p q) := by ring
        rw [h1, Complex.add_re, Complex.sub_re, Complex.sub_re]
        have hconj : (Abar p q * star (A z p q)).re = (A z p q * star (Abar p q)).re := by
          have := Complex.conj_re (A z p q * star (Abar p q))
          rw [← Complex.star_def, star_mul', star_star, mul_comm] at this
          exact this
        linarith only [hconj]
      have hint_nA : Integrable (fun z ↦ ‖A z p q‖ ^ 2) μ :=
        Integrable.of_bound ((hcont_A p q).norm.pow 2).aestronglyMeasurable 16 <|
          Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have := hbdd_A z p q; nlinarith only [this, norm_nonneg (A z p q)]
      have hint_cross : Integrable (fun z ↦ 2 * (A z p q * star (Abar p q)).re) μ :=
        (Complex.reCLM.integrable_comp ((hint_A p q).mul_const _)).const_mul 2
      have hint_diff : Integrable (fun z ↦ ‖A z p q‖ ^ 2 - 2 * (A z p q * star (Abar p q)).re) μ :=
        hint_nA.sub hint_cross
      simp_rw [hexp]
      rw [integral_add hint_diff (integrable_const _),
        integral_sub hint_nA hint_cross, integral_const_mul]
      have hre_int : (∫ z, (A z p q * star (Abar p q)).re ∂μ) =
          (Abar p q * star (Abar p q)).re := by
        change ∫ z, Complex.reCLM (A z p q * star (Abar p q)) ∂μ = _
        rw [Complex.reCLM.integral_comp_comm ((hint_A p q).mul_const _), integral_mul_const]
        rfl
      have hbar_sq : (Abar p q * star (Abar p q)).re = ‖Abar p q‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre_int, hbar_sq, integral_const, smul_eq_mul]
      simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
      nlinarith only [sq_nonneg ‖Abar p q‖]
    have hcoeff : ((M : ℝ) ^ 2)⁻¹ * (M : ℝ) = (M : ℝ)⁻¹ := by
      field_simp [hMpos.ne']
    rw [← mul_assoc, hcoeff]
    exact mul_le_mul_of_nonneg_left hY_le (inv_nonneg.mpr hMpos.le)
  -- Sum over all `(p, q)` and apply Markov's inequality
  let F : (Fin M → (Fin D × Fin D → ℝ)) → ℝ := fun x ↦
    ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2
  have hF_int : Integrable F P :=
    integrable_finsetSum univ fun p _ ↦ integrable_finsetSum univ fun q _ ↦ (hvar_pq p q).1
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦ sq_nonneg _
  have hint_nA : ∀ p q, Integrable (fun z ↦ ‖A z p q‖ ^ 2) μ := fun p q ↦
    Integrable.of_bound ((hcont_A p q).norm.pow 2).aestronglyMeasurable 16 <|
      Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := hbdd_A z p q; nlinarith only [this, norm_nonneg (A z p q)]
  have hE_F : (∫ x, F x ∂P) ≤ (D : ℝ) ^ 2 / (M : ℝ) := by
    rw [integral_finsetSum univ fun p _ ↦ integrable_finsetSum univ fun q _ ↦ (hvar_pq p q).1]
    calc ∑ p : Fin D × Fin D, ∫ x, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2 ∂P
        = ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ∫ x, ‖Ahat x p q - Abar p q‖ ^ 2 ∂P :=
          Finset.sum_congr rfl fun p _ ↦ integral_finsetSum univ fun q _ ↦ (hvar_pq p q).1
      _ ≤ ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, (M : ℝ)⁻¹ * ∫ z, ‖A z p q‖ ^ 2 ∂μ :=
          Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ (hvar_pq p q).2
      _ = (M : ℝ)⁻¹ * ∫ z, (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖A z p q‖ ^ 2) ∂μ := by
          simp_rw [← Finset.mul_sum]
          congr 1
          rw [integral_finsetSum univ fun p _ ↦ integrable_finsetSum univ fun q _ ↦ hint_nA p q]
          exact Finset.sum_congr rfl fun p _ ↦
            (integral_finsetSum univ fun q _ ↦ hint_nA p q).symm
      _ ≤ (M : ℝ)⁻¹ * ∫ _z, (D : ℝ) ^ 2 ∂μ := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono (integrable_finsetSum univ fun p _ ↦
                integrable_finsetSum univ fun q _ ↦ hint_nA p q)
              (integrable_const _) fun z ↦ ?_)
            (inv_nonneg.mpr hMpos.le)
          have hfac : ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖A z p q‖ ^ 2 =
              (frobNorm (clampedGUE₀ D z) ^ 2) ^ 2 := by
            have hsq : ∀ p q : Fin D × Fin D,
                ‖A z p q‖ ^ 2 = ‖clampedGUE₀ D z p.1 p.2‖ ^ 2 * ‖clampedGUE₀ D z q.1 q.2‖ ^ 2 :=
              fun p q ↦ by simp only [A, norm_mul, mul_pow]
            simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
            rw [frobNorm_sq, re_trace_conjTranspose_mul_self, Fintype.sum_prod_type]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              (Complex.normSq_eq_norm_sq _).symm
          rw [hfac]
          have htr : frobNorm (clampedGUE₀ D z) ^ 2 ≤ (D : ℝ) := by
            rw [← isHermitian_trace_mul_self_eq_frobNorm_sq (clampedGUE₀_isHermitian D z)]
            exact (trace_clampedGUE₀_sq_le hD z).trans (trace_clampedGUE_sq_le z)
          exact pow_le_pow_left₀ (sq_nonneg _) htr 2
      _ = (D : ℝ) ^ 2 / (M : ℝ) := by
          rw [integral_const, smul_eq_mul]
          simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul, div_eq_inv_mul]
  let ε₀ : ℝ := 10 * (D : ℝ) ^ 2 / (M : ℝ)
  have hε₀_pos : 0 < ε₀ := by dsimp only [ε₀]; positivity
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF_nn) hF_int ε₀
  have hdiv := div_le_div_of_nonneg_right (hmarkov.trans hE_F) hε₀_pos.le
  rw [mul_div_cancel_left₀ _ hε₀_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  dsimp only [ε₀]
  field_simp [hDpos.ne', hMpos.ne']

/-- **Universal clamped-GUE channel family** (`D = din * dout ≥ 900`, `1 ≤ din`, `4 ≤ dout`,
`0 < ε ≤ 1/16`): exhibits ONE fixed family of `M = ⌊exp(D² / 15000)⌋` channels satisfying:
1. `160 * D⁴ ≤ M` and `1 ≤ M`;
2. strict `> 2 ε` diamond separation for all `a ≠ b`;
3. pointwise perturbation bound `|⟨φ | (id ⊗ (ch j - D))(ρ) | φ⟩| ≤ (3/4) ⟨φ | (id ⊗ D)(ρ) | φ⟩`;
4. universal empirical second-moment bound `≤ (162 ε² / D) ⟨φ | (id ⊗ D)(ρ) | φ⟩²` uniformly
   across ALL ancilla dimensions `d_anc : ℕ`, PSD states `ρ`, and vectors `φ`. -/
theorem exists_universal_clampedGUE_family {din dout : ℕ}
    (hdin : 1 ≤ din) (hdout : 4 ≤ dout) (hD900 : 900 ≤ din * dout)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) :
    let D := din * dout
    let M : ℕ := Nat.floor (Real.exp ((D : ℝ) ^ 2 / 15000))
    let dep := depolarizingChannel din dout (by omega)
    160 * (D : ℝ) ^ 4 ≤ (M : ℝ) ∧ 1 ≤ M ∧
    ∃ ch : Fin M → QuantumChannel din dout,
      (∀ a b : Fin M, a ≠ b → 2 * ε < diamondDist (ch a) (ch b)) ∧
      (∀ {d : ℕ} {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ}, ρ.PosSemidef →
        ∀ (j : Fin M) (φ : Fin d × Fin dout → ℂ),
          |(star φ ⬝ᵥ (tensorIdMap (Fin d) ((ch j).toLinearMap - dep.toLinearMap) ρ).mulVec φ).re| ≤
            (3 / 4 : ℝ) *
              (star φ ⬝ᵥ (tensorIdMap (Fin d) dep.toLinearMap ρ).mulVec φ).re) ∧
      (∀ {d : ℕ} {ρ : Matrix (Fin d × Fin din) (Fin d × Fin din) ℂ}, ρ.PosSemidef →
        ∀ (φ : Fin d × Fin dout → ℂ),
          (M : ℝ)⁻¹ * ∑ j : Fin M,
              ((star φ ⬝ᵥ (tensorIdMap (Fin d)
                ((ch j).toLinearMap - dep.toLinearMap) ρ).mulVec φ).re) ^ 2 ≤
            (162 * ε ^ 2 / (D : ℝ)) *
              ((star φ ⬝ᵥ (tensorIdMap (Fin d) dep.toLinearMap ρ).mulVec φ).re) ^ 2) := by
  intro D M dep
  have hdin_pos : 0 < din := by omega
  have hdout_pos : 0 < dout := by omega
  have hD256 : 256 ≤ D := by omega
  have hD : 0 < D := by omega
  have hD2 : 2 ≤ D := by omega
  have hDpos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  obtain ⟨hM_ge, hM1⟩ := card_clampedGUE_lower_bound hD900
  have hM : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one hM1
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine ⟨hM_ge, hM1, ?_⟩
  let μ := gaussPi (Fin D × Fin D)
  let P := Measure.pi (fun _ : Fin M ↦ μ)
  let β := 3 * ε
  have hβ0 : 0 ≤ β := by linarith only [hε0]
  have hβ1 : β ≤ 1 / 4 := by linarith only [hε1]
  let A : (Fin D × Fin D → ℝ) → (Fin D × Fin D) → (Fin D × Fin D) → ℂ := fun z p q ↦
    clampedGUE₀ D z p.1 p.2 * clampedGUE₀ D z q.1 q.2
  let Abar : (Fin D × Fin D) → (Fin D × Fin D) → ℂ := fun p q ↦ ∫ z, A z p q ∂μ
  let Ahat : (Fin M → (Fin D × Fin D → ℝ)) → (Fin D × Fin D) → (Fin D × Fin D) → ℂ :=
    fun x p q ↦ (M : ℂ)⁻¹ * ∑ j : Fin M, A (x j) p q
  let B₁ : Set (Fin M → (Fin D × Fin D → ℝ)) :=
    {x | ∃ a b : Fin M, a ≠ b ∧
      diamondDist (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x a))
        (clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x b)) ≤ 2 * ε}
  let B₂ : Set (Fin M → (Fin D × Fin D → ℝ)) :=
    {x | 10 * (D : ℝ) ^ 2 / (M : ℝ) ≤
      ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2}
  have hB1 : P.real B₁ ≤ 1 / 16 :=
    clampedGUE_pairwise_union_bound hdin hdout hD256 hε0 hε1
  have hB2 : P.real B₂ ≤ 1 / 10 :=
    clampedGUE₀_covariance_frob_markov hD hM
  have hex : ∃ x : Fin M → (Fin D × Fin D → ℝ), x ∉ B₁ ∧ x ∉ B₂ := by
    by_contra hnone
    push Not at hnone
    have huniv : B₁ ∪ B₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
      by_cases h1 : x ∈ B₁
      · exact Or.inl h1
      · exact Or.inr (hnone x h1)
    have h1 : (1 : ℝ) ≤ P.real B₁ + P.real B₂ := by
      have hu := measureReal_union_le (μ := P) B₁ B₂
      rw [huniv, Measure.real_def, measure_univ, ENNReal.toReal_one] at hu
      exact hu
    linarith only [h1, hB1, hB2]
  rcases hex with ⟨x, hx1, hx2⟩
  let ch : Fin M → QuantumChannel din dout :=
    fun j ↦ clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 (x j)
  refine ⟨ch, ?_, ?_, ?_⟩
  · intro a b hab
    by_contra hle
    exact hx1 ⟨a, b, hab, not_lt.mp hle⟩
  · intro d ρ hρ j φ
    have hpt := clampedGUEChannel_perturbation_bound hdin_pos hdout_pos hβ0 hβ1 (x j) hρ φ
    have hd_nn : 0 ≤ (star φ ⬝ᵥ (tensorIdMap (Fin d) dep.toLinearMap ρ).mulVec φ).re :=
      (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
        (dep.isCP d ρ hρ)).2 φ)).1
    have h4β : 4 * β ≤ 3 / 4 := by dsimp only [β]; linarith only [hε1]
    exact hpt.trans (mul_le_mul_of_nonneg_right h4β hd_nn)
  · intro d ρ hρ φ
    -- Express `(id ⊗ (ch j - D))(ρ)` quadratic form via `clampedGUE₀ D (x j)` and `H`
    let S := probeChoiMat ρ φ
    have hS : S.PosSemidef := probeChoiMat_posSemidef hρ φ
    let H₁ := unreindexMat S
    let H₂ := unreindexMat (partialTraceRight S ⊗ₖ
      (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))
    let H := H₁ - H₂
    have hH_props := probeChoiMat_diff_trace_sq_le hdout_pos hS
    have hH : H.IsHermitian := hH_props.1
    have hH_sq : (H * H).trace.re ≤ 2 * (S.trace.re) ^ 2 := hH_props.2
    have hpt_z : ∀ z : Fin D × Fin D → ℝ,
        (star φ ⬝ᵥ (tensorIdMap (Fin d)
          ((clampedGUEChannel hdin_pos hdout_pos hβ0 hβ1 z).toLinearMap - dep.toLinearMap)
          ρ).mulVec φ).re =
        (2 * β / (D : ℝ)) * (clampedGUE₀ D z * H).trace.re := fun z ↦ by
      rw [quadForm_channel_sub_eq_trace_probeChoiMat hdin_pos, choiState_clampedGUEChannel]
      have hsub := clampedGUEChoiState_sub_depolarizing (din := din) hdout_pos β z
      dsimp only at hsub
      rw [hsub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have htr_adj : ((reindexMat (clampedGUE₀ D z) -
          partialTraceRight (reindexMat (clampedGUE₀ D z)) ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ))) * S).trace =
          (clampedGUE₀ D z * H).trace := by
        rw [Matrix.sub_mul, Matrix.trace_sub, trace_partialTraceRight_kronecker_mul]
        have h1 : (reindexMat (clampedGUE₀ D z) * S).trace = (clampedGUE₀ D z * H₁).trace := by
          rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
        have h2 : (reindexMat (clampedGUE₀ D z) * (partialTraceRight S ⊗ₖ
            (((dout : ℂ)⁻¹) • (1 : Matrix (Fin dout) (Fin dout) ℂ)))).trace =
            (clampedGUE₀ D z * H₂).trace := by
          rw [← unreindexMat_trace, unreindexMat_mul, unreindexMat_reindexMat]
        rw [Matrix.mul_sub, Matrix.trace_sub, h1, h2]
      rw [htr_adj]
    -- Expand `((X₀(z) * H).trace.re)² = (∑ p q, A z p q * (H p.2 p.1 * H q.2 q.1)).re`
    have hsq_exp : ∀ z : Fin D × Fin D → ℝ,
        ((clampedGUE₀ D z * H).trace.re) ^ 2 =
        (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
          A z p q * (H p.2 p.1 * H q.2 q.1)).re := fun z ↦ by
      have him : (clampedGUE₀ D z * H).trace.im = 0 := by
        have hstar : star (clampedGUE₀ D z * H).trace = (clampedGUE₀ D z * H).trace := by
          rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
            (clampedGUE₀_isHermitian D z).eq, hH.eq, Matrix.trace_mul_comm]
        have := congrArg Complex.im hstar
        simp only [Complex.star_def, Complex.conj_im] at this
        linarith only [this]
      have hre_sq : ((clampedGUE₀ D z * H).trace.re) ^ 2 =
          ((clampedGUE₀ D z * H).trace * (clampedGUE₀ D z * H).trace).re := by
        rw [Complex.mul_re, him, mul_zero, sub_zero, sq]
      rw [hre_sq]
      congr 1
      have htr_sum : (clampedGUE₀ D z * H).trace =
          ∑ p : Fin D × Fin D, clampedGUE₀ D z p.1 p.2 * H p.2 p.1 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact (Fintype.sum_prod_type
          (fun p : Fin D × Fin D ↦ clampedGUE₀ D z p.1 p.2 * H p.2 p.1)).symm
      rw [htr_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by dsimp only [A]; ring
    -- Cauchy–Schwarz difference between empirical average and expectation
    have hint_A : ∀ p q, Integrable (fun z ↦ A z p q) μ := fun p q ↦ by
      have hcont_X0 : ∀ a b : Fin D, Continuous (fun z ↦ clampedGUE₀ D z a b) := fun a b ↦
        (continuous_apply b).comp ((continuous_apply a).comp (continuous_clampedGUE₀ hD))
      refine Integrable.of_bound
        ((hcont_X0 p.1 p.2).mul (hcont_X0 q.1 q.2)).aestronglyMeasurable 4
        (Filter.Eventually.of_forall fun z ↦ ?_)
      rw [norm_mul]
      have h1 := (norm_entry_le_opNorm _ p.1 p.2).trans (clampedGUE₀_opNorm_le_two hD z)
      have h2 := (norm_entry_le_opNorm _ q.1 q.2).trans (clampedGUE₀_opNorm_le_two hD z)
      nlinarith only [h1, h2, norm_nonneg (clampedGUE₀ D z p.1 p.2),
        norm_nonneg (clampedGUE₀ D z q.1 q.2)]
    have hdiff_eq : (M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2 -
        (∫ z, ((clampedGUE₀ D z * H).trace.re) ^ 2 ∂μ) =
        (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
          (Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)).re := by
      have hL : (M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2 =
          (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            Ahat x p q * (H p.2 p.1 * H q.2 q.1)).re := by
        simp_rw [hsq_exp, ← Complex.re_sum]
        have hre_inv : ∀ w : ℂ, (M : ℝ)⁻¹ * w.re = ((M : ℂ)⁻¹ * w).re := fun w ↦ by
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, sub_zero]
        rw [hre_inv]
        congr 1
        simp_rw [Ahat, mul_assoc, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ ↦ (Finset.sum_mul _ _ _).symm
      have hR : (∫ z, ((clampedGUE₀ D z * H).trace.re) ^ 2 ∂μ) =
          (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            Abar p q * (H p.2 p.1 * H q.2 q.1)).re := by
        simp_rw [hsq_exp]
        have hint_sum := integrable_finsetSum univ fun p _ ↦
          integrable_finsetSum univ fun q _ ↦ (hint_A p q).mul_const (H p.2 p.1 * H q.2 q.1)
        change ∫ z, Complex.reCLM
            (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, A z p q * (H p.2 p.1 * H q.2 q.1)) ∂μ = _
        rw [Complex.reCLM.integral_comp_comm hint_sum,
          integral_finsetSum univ fun p _ ↦
            integrable_finsetSum univ fun q _ ↦ (hint_A p q).mul_const _]
        change (∑ p : Fin D × Fin D,
            ∫ z, ∑ q : Fin D × Fin D, A z p q * (H p.2 p.1 * H q.2 q.1) ∂μ).re = _
        congr 1
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [integral_finsetSum univ fun q _ ↦ (hint_A p q).mul_const _]
        exact Finset.sum_congr rfl fun q _ ↦ integral_mul_const _ _
      rw [hL, hR, ← Complex.sub_re]
      congr 1
      simp only [sub_mul, Finset.sum_sub_distrib]
    have hfrob_lt : ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2 <
        10 * (D : ℝ) ^ 2 / (M : ℝ) := not_le.mp hx2
    have hfrob_le : ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2 ≤
        (1 / (4 * (D : ℝ))) ^ 2 := by
      calc ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2
          ≤ 10 * (D : ℝ) ^ 2 / (M : ℝ) := hfrob_lt.le
        _ ≤ 10 * (D : ℝ) ^ 2 / (160 * (D : ℝ) ^ 4) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hM_ge
        _ = (1 / (4 * (D : ℝ))) ^ 2 := by field_simp [hDpos.ne']; ring
    have hH_frob : ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
        ‖H p.2 p.1 * H q.2 q.1‖ ^ 2 = ((H * H).trace.re) ^ 2 := by
      have hsq : ∀ p q : Fin D × Fin D,
          ‖H p.2 p.1 * H q.2 q.1‖ ^ 2 = ‖H p.2 p.1‖ ^ 2 * ‖H q.2 q.1‖ ^ 2 := fun p q ↦ by
        rw [norm_mul, mul_pow]
      simp_rw [hsq, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [← sq]
      congr 1
      rw [isHermitian_trace_mul_self_eq_frobNorm_sq hH, frobNorm_sq,
        re_trace_conjTranspose_mul_self, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
        (Complex.normSq_eq_norm_sq _).symm
    have hdiff_le : |(M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2 -
        (∫ z, ((clampedGUE₀ D z * H).trace.re) ^ 2 ∂μ)| ≤
        (1 / (4 * (D : ℝ))) * (H * H).trace.re := by
      rw [hdiff_eq]
      have htri : |(∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            (Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)).re| ≤
          ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖ := by
        calc |(∑ p, ∑ q, (Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)).re|
            ≤ ‖∑ p, ∑ q, (Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ∑ p, ‖∑ q, (Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ p, ∑ q, ‖(Ahat x p q - Abar p q) * (H p.2 p.1 * H q.2 q.1)‖ :=
              Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
          _ = ∑ p, ∑ q, ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖ := by
              refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ norm_mul _ _
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ((Fin D × Fin D) ×
          (Fin D × Fin D)))
        (fun pq ↦ ‖Ahat x pq.1 pq.2 - Abar pq.1 pq.2‖)
        (fun pq ↦ ‖H pq.1.2 pq.1.1 * H pq.2.2 pq.2.1‖)
      have hcs1 : (∑ pq : (Fin D × Fin D) × (Fin D × Fin D),
            ‖Ahat x pq.1 pq.2 - Abar pq.1 pq.2‖ * ‖H pq.1.2 pq.1.1 * H pq.2.2 pq.2.1‖) =
          ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖ :=
        Fintype.sum_prod_type _
      have hcs2 : (∑ pq : (Fin D × Fin D) × (Fin D × Fin D),
            ‖Ahat x pq.1 pq.2 - Abar pq.1 pq.2‖ ^ 2) =
          ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖Ahat x p q - Abar p q‖ ^ 2 :=
        Fintype.sum_prod_type _
      have hcs3 : (∑ pq : (Fin D × Fin D) × (Fin D × Fin D),
            ‖H pq.1.2 pq.1.1 * H pq.2.2 pq.2.1‖ ^ 2) =
          ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D, ‖H p.2 p.1 * H q.2 q.1‖ ^ 2 :=
        Fintype.sum_prod_type _
      rw [hcs1, hcs2, hcs3, hH_frob] at hcs0
      have hH_nn : 0 ≤ (H * H).trace.re := by
        rw [isHermitian_trace_mul_self_eq_frobNorm_sq hH]; exact sq_nonneg _
      have hsq_le : (∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
            ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖) ^ 2 ≤
          ((1 / (4 * (D : ℝ))) * (H * H).trace.re) ^ 2 := by
        rw [mul_pow]
        exact hcs0.trans (mul_le_mul_of_nonneg_right hfrob_le (sq_nonneg _))
      have hL_nn : 0 ≤ ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
          ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖ :=
        Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
          mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hR_nn : 0 ≤ (1 / (4 * (D : ℝ))) * (H * H).trace.re := by positivity
      have hle' : ∑ p : Fin D × Fin D, ∑ q : Fin D × Fin D,
          ‖Ahat x p q - Abar p q‖ * ‖H p.2 p.1 * H q.2 q.1‖ ≤
          (1 / (4 * (D : ℝ))) * (H * H).trace.re := by
        nlinarith only [hsq_le, hL_nn, hR_nn]
      exact htri.trans hle'
    -- Combine empirical deviation with exact expectation bound `≤ 16 β² / D`
    have havg_X0 : (M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2 ≤
        (9 / (2 * (D : ℝ))) * (S.trace.re) ^ 2 := by
      have hcov := integral_sq_re_trace_clampedGUE₀_mul_le hD2 hH
      have hdev := (abs_le.mp hdiff_le).2
      have h1 : (M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2 ≤
          (9 / (4 * (D : ℝ))) * (H * H).trace.re := by
        have : (2 / (D : ℝ)) * (H * H).trace.re + (1 / (4 * (D : ℝ))) * (H * H).trace.re =
            (9 / (4 * (D : ℝ))) * (H * H).trace.re := by ring
        linarith only [hcov, hdev, this]
      calc (M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2
          ≤ (9 / (4 * (D : ℝ))) * (H * H).trace.re := h1
        _ ≤ (9 / (4 * (D : ℝ))) * (2 * (S.trace.re) ^ 2) :=
            mul_le_mul_of_nonneg_left hH_sq (by positivity)
        _ = (9 / (2 * (D : ℝ))) * (S.trace.re) ^ 2 := by ring
    dsimp only [ch]
    simp_rw [hpt_z, mul_pow, ← Finset.mul_sum]
    rw [quadForm_depolarizing_eq_trace_probeChoiMat hdin_pos hdout_pos]
    have hreD : ((((D : ℂ)⁻¹) * S.trace)).re = (D : ℝ)⁻¹ * S.trace.re := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    change (M : ℝ)⁻¹ * ((2 * β / (D : ℝ)) ^ 2 * _) ≤
      (162 * ε ^ 2 / (D : ℝ)) * ((((D : ℂ)⁻¹) * S.trace).re) ^ 2
    rw [hreD]
    have hrearr : (M : ℝ)⁻¹ * ((2 * β / (D : ℝ)) ^ 2 *
        ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2) =
        (2 * β / (D : ℝ)) ^ 2 *
          ((M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2) := by ring
    rw [hrearr]
    calc (2 * β / (D : ℝ)) ^ 2 *
          ((M : ℝ)⁻¹ * ∑ j : Fin M, ((clampedGUE₀ D (x j) * H).trace.re) ^ 2)
        ≤ (2 * β / (D : ℝ)) ^ 2 * ((9 / (2 * (D : ℝ))) * (S.trace.re) ^ 2) :=
          mul_le_mul_of_nonneg_left havg_X0 (sq_nonneg _)
      _ = (162 * ε ^ 2 / (D : ℝ)) * ((D : ℝ)⁻¹ * S.trace.re) ^ 2 := by
          dsimp only [β]; field_simp [hDpos.ne']; ring

end UniversalClampedGUEFamily

end Papers.arxiv_2301_12925
