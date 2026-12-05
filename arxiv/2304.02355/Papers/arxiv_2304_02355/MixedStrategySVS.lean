module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Maryam Kamgarpour,
   "Convergence Rate of Learning a Strongly Variationally Stable Equilibrium", arXiv:2304.02355
   (v2), https://arxiv.org/abs/2304.02355. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   Papers/arxiv_2304_02355/README.md.
-/

public import Papers.arxiv_2304_02355.MixedStrategy

/-!
# Almost Strong Variational Stability in Mixed Strategies and Assumption 5 Sharpness

Formalization of the uniform `O(N d σ^2)` perturbation bound between the smoothed mixed-strategy
pseudo-gradient `mixedPseudoGrad J σ μ` and the exact pseudo-gradient `costPseudoGradient J μ`,
Proposition 1 under both `HasLocallyLipschitzGradPseudoGrad` and
`HasC2PseudoGrad`, and formal counterexamples demonstrating why literal Assumption 5
(`HasTwiceDiffPseudoGrad`) in Section IV of Tatarenko and Kamgarpour (`arXiv:2304.02355v2`)
neither implies global/local Lipschitz continuity of the pseudo-gradient Jacobian nor suffices for
the uniform `O(σ^2)` smoothing bias bound.

## Main declarations

- `Papers.arxiv_2304_02355.exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient`,
  `Papers.arxiv_2304_02355.exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient_of_c2`:
  uniform `O(N d σ^2)` perturbation bound
  `‖mixedPseudoGrad J σ μ - costPseudoGradient J μ‖ ≤ C * N * d * σ^2` over
  `μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]`.
- `Papers.arxiv_2304_02355.mixedPseudoGrad_almost_svs`,
  `Papers.arxiv_2304_02355.mixedPseudoGrad_almost_svs_of_c2`: Proposition 1, establishing
  `⟪mixedPseudoGrad J σ μ, μ - aStar⟫ ≥ -O(N d σ^2) + ν ‖μ - aStar‖^2` uniformly over
  `μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]`.

## Source correspondence

Anchored to `ECC2024_Arxiv.tex` (`arXiv:2304.02355v2`),
Section IV:

- Assumption 5 (`\label{assum:Lipschitz}`, L455–458) and Proposition 1 (`\label{prop:strMon}`,
  L506–544): `mixedPseudoGrad_almost_svs`, `mixedPseudoGrad_almost_svs_of_c2` (with Assumption 5
  counterexamples in `Assumption5Counterexample.lean`).

## Formalization notes

- Assumption 5 (`ECC2024_Arxiv.tex:455-458`) assumes only twice differentiability of
  `M : ℝ^{Nd} → ℝ^{Nd}` and asserts at line 458 that twice differentiability implies Lipschitz
  continuity of the Jacobian `∇M`, while the proof of Proposition 1 (lines 532–536) applies Lemma 3
  (`\label{lem:aux}`, requiring continuity of `‖∇^2 M^{i,k}‖`) to bound the quadratic Taylor
  remainder. Formal counterexamples in `Assumption5Counterexample.lean` show that (i) even a
  polynomial `C^2` convex SVS game fails global Lipschitz continuity of `∇M`
  (`exists_c2_game_not_lipschitz_fderiv_pseudoGrad`), and (ii) a twice-differentiable convex SVS
  game with discontinuous `∇^2 M` at `0` fails both `HasLocallyLipschitzGradPseudoGrad` and the
  uniform `O(σ^2)` perturbation bound
  (`exists_twiceDiff_game_not_locallyLipschitz_and_not_uniform_sq_bound`). Replacing mere twice
  differentiability by `HasLocallyLipschitzGradPseudoGrad` (or `HasC2PseudoGrad`) repairs
  Proposition 1 and all downstream convergence rates; see `Papers/arxiv_2304_02355/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

open Bornology Filter MeasureTheory Metric ProbabilityTheory Set GameTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_02355

/-! ### Almost Strong Variational Stability in Mixed Strategies (Proposition 1) -/

section MixedStrategySVS

/-- Uniform `O(N d σ^2)` perturbation bound between the mixed-strategy pseudo-gradient
`mixedPseudoGrad J σ μ` and the exact pseudo-gradient `costPseudoGradient J μ` over
`μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]`. -/
theorem exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      ‖mixedPseudoGrad J σ μ - costPseudoGradient J μ‖ ≤ C * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
  obtain ⟨R_A, _, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  obtain ⟨L_tay, hL_tay_nn, hTay⟩ := hlip.taylor_remainder_le (R_A + 1)
  obtain ⟨α, hα0, hα2, C_pg, hC_pg, hC_pg_bound⟩ :=
    hgame.isConvexGame.exists_norm_costPseudoGradient_le_const_mul_exp hgrowth
  obtain ⟨M_tail, _, hTail⟩ :=
    (exists_bound_integral_exp_tail_stdGaussian (E := JointAction N d)
      zero_le_one hα0 hα2 hσ_max 0).2
  let C_tail : ℝ := C_pg + C_pg * Real.exp (R_A ^ α)
  let C : ℝ := L_tay + 8 * C_tail * M_tail + 1
  refine ⟨C, by positivity, fun μ hμ σ hσ ↦ ?_⟩
  have hμ_norm : ‖μ‖ ≤ R_A := hR_A μ hμ
  have hμ_ball : μ ∈ Metric.closedBall (0 : JointAction N d) (R_A + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  let B : Set (JointAction N d) := {z | ‖σ • z‖ ≤ 1}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  have hint_diff : Integrable (fun z : JointAction N d ↦
      costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
      (stdGaussian (JointAction N d)) :=
    (integrable_costPseudoGradient_add_smul_stdGaussian hgame.isConvexGame hgrowth σ μ).sub
      (integrable_const _)
  have h_repr : mixedPseudoGrad J σ μ - costPseudoGradient J μ =
      ∫ z : JointAction N d, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
        ∂(stdGaussian (JointAction N d)) := by
    rw [mixedPseudoGrad_eq_integral_stdGaussian hgame.isConvexGame hgrowth hσ.1 μ,
      integral_sub (integrable_costPseudoGradient_add_smul_stdGaussian
        hgame.isConvexGame hgrowth σ μ) (integrable_const _),
      integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  rw [h_repr, ← integral_add_compl hB hint_diff]
  have hint_id : Integrable (fun z : JointAction N d ↦ z) (stdGaussian (JointAction N d)) := by
    have h0 := integrable_norm_pow_mul_exp_subGaussian_stdGaussian
      (E := JointAction N d) le_rfl zero_le_one one_lt_two 1
    refine h0.mono' continuous_id.aestronglyMeasurable (ae_of_all _ fun z ↦ by simp)
  have h_lin_zero : ∫ z in B, (fderiv ℝ (costPseudoGradient J) μ) (σ • z)
      ∂(stdGaussian (JointAction N d)) = 0 := by
    refine PiLp.ext fun i ↦ PiLp.ext fun k ↦ ?_
    let eval_ik : JointAction N d →L[ℝ] ℝ :=
      (EuclideanSpace.proj k).comp (PiLp.proj 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) i)
    let L_ik : JointAction N d →ₗ[ℝ] ℝ :=
      (eval_ik.comp ((fderiv ℝ (costPseudoGradient J) μ).comp
        (σ • ContinuousLinearMap.id ℝ (JointAction N d)))).toLinearMap
    have hint_lin : Integrable (fun z : JointAction N d ↦
        (fderiv ℝ (costPseudoGradient J) μ) (σ • z)) (stdGaussian (JointAction N d)) :=
      ((fderiv ℝ (costPseudoGradient J) μ).comp
        (σ • ContinuousLinearMap.id ℝ (JointAction N d))).integrable_comp hint_id
    change eval_ik (∫ z in B, (fderiv ℝ (costPseudoGradient J) μ) (σ • z)
      ∂(stdGaussian (JointAction N d))) = eval_ik 0
    rw [← eval_ik.integral_comp_comm hint_lin.integrableOn]
    have hL_eq : (fun z : JointAction N d ↦ eval_ik ((fderiv ℝ (costPseudoGradient J) μ) (σ • z))) =
        fun z ↦ L_ik z := funext fun z ↦ by
      simp [L_ik, eval_ik, ContinuousLinearMap.comp_apply]
    rw [hL_eq]
    have hB_eq : B = {z : JointAction N d | ‖z‖ ≤ 1 / σ} := by
      ext z; simp only [B, mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hσ.1]
      rw [le_div_iff₀' hσ.1]
    rw [hB_eq, integral_indicator_norm_le_linear_eq_zero L_ik (1 / σ), map_zero]
  have h_in :
      ‖∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
        ∂(stdGaussian (JointAction N d))‖ ≤ L_tay * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
    have hsub_lin :
        (∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
          ∂(stdGaussian (JointAction N d))) =
          ∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ -
            (fderiv ℝ (costPseudoGradient J) μ) (σ • z))
            ∂(stdGaussian (JointAction N d)) := by
      have hint_lin : Integrable (fun z : JointAction N d ↦
          (fderiv ℝ (costPseudoGradient J) μ) (σ • z)) (stdGaussian (JointAction N d)) :=
        ((fderiv ℝ (costPseudoGradient J) μ).comp
          (σ • ContinuousLinearMap.id ℝ (JointAction N d))).integrable_comp hint_id
      rw [integral_sub hint_diff.integrableOn hint_lin.integrableOn, h_lin_zero, sub_zero]
    rw [hsub_lin]
    have hdom_sq : Integrable (fun z : JointAction N d ↦ (L_tay * σ ^ 2) * ‖z‖ ^ 2)
        (stdGaussian (JointAction N d)) := by
      have h0 := (integrable_norm_pow_mul_exp_subGaussian_stdGaussian
        (E := JointAction N d) le_rfl zero_le_one one_lt_two 2).const_mul (L_tay * σ ^ 2)
      refine h0.congr (ae_of_all _ fun z ↦ by simp)
    calc ‖∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ -
            (fderiv ℝ (costPseudoGradient J) μ) (σ • z))
            ∂(stdGaussian (JointAction N d))‖
        ≤ ∫ z in B, ‖costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ -
            (fderiv ℝ (costPseudoGradient J) μ) (σ • z)‖
            ∂(stdGaussian (JointAction N d)) := norm_integral_le_integral_norm _
      _ ≤ ∫ z in B, (L_tay * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian (JointAction N d)) := by
          refine setIntegral_mono_on ?_ hdom_sq.integrableOn hB fun z hz ↦ ?_
          · have hint_lin : Integrable (fun z : JointAction N d ↦
                (fderiv ℝ (costPseudoGradient J) μ) (σ • z)) (stdGaussian (JointAction N d)) :=
              ((fderiv ℝ (costPseudoGradient J) μ).comp
                (σ • ContinuousLinearMap.id ℝ (JointAction N d))).integrable_comp hint_id
            exact (hint_diff.sub hint_lin).norm.integrableOn
          · simp only [B, mem_ofPred_eq] at hz
            have hμz_ball : μ + σ • z ∈ Metric.closedBall (0 : JointAction N d) (R_A + 1) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              exact (norm_add_le μ (σ • z)).trans (by linarith)
            have ht := hTay μ hμ_ball (μ + σ • z) hμz_ball
            rw [add_sub_cancel_left] at ht
            calc ‖costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ -
                    (fderiv ℝ (costPseudoGradient J) μ) (σ • z)‖
                ≤ L_tay * ‖σ • z‖ ^ 2 := ht
              _ = (L_tay * σ ^ 2) * ‖z‖ ^ 2 := by
                  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
      _ ≤ ∫ z, (L_tay * σ ^ 2) * ‖z‖ ^ 2 ∂(stdGaussian (JointAction N d)) :=
          setIntegral_le_integral hdom_sq (ae_of_all _ fun _ ↦ by positivity)
      _ = (L_tay * σ ^ 2) * ∫ z, ‖z‖ ^ 2 ∂(stdGaussian (JointAction N d)) :=
          integral_const_mul _ _
      _ = (L_tay * σ ^ 2) * ((N : ℝ) * (d : ℝ)) := by
          rw [integral_norm_sq_stdGaussian, finrank_jointAction, Nat.cast_mul]
      _ = L_tay * (N : ℝ) * (d : ℝ) * σ ^ 2 := by ring
  have h_out :
      ‖∫ z in Bᶜ, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
        ∂(stdGaussian (JointAction N d))‖ ≤ (8 * C_tail * M_tail) * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
    by_cases hNd : N = 0 ∨ d = 0
    · have hBc_empty : Bᶜ = ∅ := by
        ext z
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_le, mem_empty_iff_false, iff_false, not_lt]
        have hz0 : z = 0 := by
          ext i k
          rcases hNd with rfl | rfl
          · exact Fin.elim0 i
          · exact Fin.elim0 k
        subst hz0; simp
      rw [hBc_empty, setIntegral_empty, norm_zero]
      positivity
    · push Not at hNd
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNd.1)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hNd.2)
      let S : Set (JointAction N d) := {z : JointAction N d | 1 ≤ ‖σ • z‖}
      have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
      have hBc_sub : Bᶜ ⊆ S := by
        intro z hz
        simp only [B, mem_compl_iff, mem_ofPred_eq, not_le] at hz
        exact hz.le
      have hdom_exp : Integrable (fun z : JointAction N d ↦
          C_tail * Real.exp (1 * ‖μ + σ • z‖ ^ α)) (stdGaussian (JointAction N d)) := by
        have h0 := (integrable_norm_pow_mul_exp_shift_stdGaussian (N := N) (d := d)
          zero_le_one hα0 hα2 (norm_nonneg μ) σ 0).const_mul C_tail
        refine h0.mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_zero, one_mul, one_mul, one_mul]
        gcongr
        exact (norm_add_le μ (σ • z)).trans (by rw [norm_smul, Real.norm_eq_abs])
      have hexp_inv : Real.exp (-(1 / (8 * σ ^ 2))) ≤ 8 * σ ^ 2 := by
        have hpos_u : 0 < 1 / (8 * σ ^ 2) := by positivity [hσ.1]
        have h1u : 1 / (8 * σ ^ 2) ≤ Real.exp (1 / (8 * σ ^ 2)) := by
          linarith [Real.add_one_le_exp (1 / (8 * σ ^ 2))]
        rw [Real.exp_neg]
        calc (Real.exp (1 / (8 * σ ^ 2)))⁻¹
            ≤ (1 / (8 * σ ^ 2))⁻¹ := inv_anti₀ hpos_u h1u
          _ = 8 * σ ^ 2 := by field_simp
      calc ‖∫ z in Bᶜ, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
              ∂(stdGaussian (JointAction N d))‖
          ≤ ∫ z in Bᶜ, ‖costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ‖
              ∂(stdGaussian (JointAction N d)) := norm_integral_le_integral_norm _
        _ ≤ ∫ z in Bᶜ, C_tail * Real.exp (1 * ‖μ + σ • z‖ ^ α)
              ∂(stdGaussian (JointAction N d)) := by
            refine setIntegral_mono_on hint_diff.norm.integrableOn hdom_exp.integrableOn hB.compl
              fun z _ ↦ ?_
            have hμ_rpow : ‖μ‖ ^ α ≤ R_A ^ α := Real.rpow_le_rpow (norm_nonneg μ) hμ_norm hα0
            have h1_le_exp : (1 : ℝ) ≤ Real.exp (1 * ‖μ + σ • z‖ ^ α) :=
              Real.one_le_exp (by positivity)
            calc ‖costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ‖
                ≤ ‖costPseudoGradient J (μ + σ • z)‖ + ‖costPseudoGradient J μ‖ :=
                  norm_sub_le _ _
              _ ≤ C_pg * Real.exp (‖μ + σ • z‖ ^ α) + C_pg * Real.exp (‖μ‖ ^ α) :=
                  add_le_add (hC_pg_bound _) (hC_pg_bound _)
              _ ≤ C_pg * Real.exp (1 * ‖μ + σ • z‖ ^ α) +
                    (C_pg * Real.exp (R_A ^ α)) * Real.exp (1 * ‖μ + σ • z‖ ^ α) := by
                  rw [one_mul]
                  have h1 : C_pg * Real.exp (‖μ‖ ^ α) ≤ C_pg * Real.exp (R_A ^ α) :=
                    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hμ_rpow) hC_pg.le
                  have h2 : C_pg * Real.exp (R_A ^ α) ≤
                      (C_pg * Real.exp (R_A ^ α)) * Real.exp (1 * ‖μ + σ • z‖ ^ α) :=
                    le_mul_of_one_le_right (by positivity) (by simpa using h1_le_exp)
                  rw [one_mul] at h2
                  linarith
              _ = C_tail * Real.exp (1 * ‖μ + σ • z‖ ^ α) := by dsimp [C_tail]; ring
        _ ≤ ∫ z in S, C_tail * Real.exp (1 * ‖μ + σ • z‖ ^ α)
              ∂(stdGaussian (JointAction N d)) :=
            setIntegral_mono_set hdom_exp.integrableOn
              (ae_of_all _ fun _ ↦ by positivity) (Eventually.of_forall hBc_sub)
        _ = C_tail * ∫ z in S, ‖z‖ ^ 0 * Real.exp (1 * ‖μ + σ • z‖ ^ α)
              ∂(stdGaussian (JointAction N d)) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun hS fun z _ ↦ by simp
        _ ≤ C_tail * (M_tail * Real.exp (-(1 / (8 * σ ^ 2)))) :=
            mul_le_mul_of_nonneg_left (hTail μ hμ_norm σ hσ) (by positivity)
        _ ≤ C_tail * (M_tail * (8 * σ ^ 2)) := by gcongr
        _ ≤ (8 * C_tail * M_tail) * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
            have hcoeff : 0 ≤ 8 * C_tail * M_tail * σ ^ 2 := by positivity
            have hNd_ge : (1 : ℝ) ≤ (N : ℝ) * (d : ℝ) := by nlinarith
            calc C_tail * (M_tail * (8 * σ ^ 2))
                = (8 * C_tail * M_tail * σ ^ 2) * 1 := by ring
              _ ≤ (8 * C_tail * M_tail * σ ^ 2) * ((N : ℝ) * (d : ℝ)) :=
                  mul_le_mul_of_nonneg_left hNd_ge hcoeff
              _ = (8 * C_tail * M_tail) * (N : ℝ) * (d : ℝ) * σ ^ 2 := by ring
  calc ‖(∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
            ∂(stdGaussian (JointAction N d))) +
          (∫ z in Bᶜ, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
            ∂(stdGaussian (JointAction N d)))‖
      ≤ ‖∫ z in B, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
            ∂(stdGaussian (JointAction N d))‖ +
        ‖∫ z in Bᶜ, (costPseudoGradient J (μ + σ • z) - costPseudoGradient J μ)
            ∂(stdGaussian (JointAction N d))‖ := norm_add_le _ _
    _ ≤ L_tay * (N : ℝ) * (d : ℝ) * σ ^ 2 +
          (8 * C_tail * M_tail) * (N : ℝ) * (d : ℝ) * σ ^ 2 := add_le_add h_in h_out
    _ ≤ C * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
        dsimp [C]
        have hNdσ : 0 ≤ (N : ℝ) * (d : ℝ) * σ ^ 2 := by positivity
        nlinarith

/-- **Proposition 1**: Under compactness of action sets, strong variational
stability at `aStar` with constant `ν > 0`, sub-quadratic exponential cost growth, and locally
Lipschitz pseudo-gradient Jacobian, `aStar` remains almost strongly variationally stable with
respect to the smoothed mixed-strategy pseudo-gradient `mixedPseudoGrad J σ`:
`⟪mixedPseudoGrad J σ μ, μ - aStar⟫ ≥ -O(N d σ^2) + ν ‖μ - aStar‖^2` uniformly over
`μ ∈ piLpStrategySet A` and `σ ∈ (0, σ_max]`. -/
theorem mixedPseudoGrad_almost_svs {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hlip : HasLocallyLipschitzGradPseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      -C * (N : ℝ) * (d : ℝ) * σ ^ 2 + ν * ‖μ - aStar‖ ^ 2 ≤
        inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) := by
  obtain ⟨R_A, hR_A_pos, hR_A⟩ :=
    (isCompact_piLpStrategySet hgame.isCompact).isBounded.exists_pos_norm_le
  obtain ⟨C₀, hC₀, hdiff_bound⟩ :=
    exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient hgame hgrowth hlip hσ_max
  let C : ℝ := C₀ * (2 * R_A) + 1
  refine ⟨C, by positivity, fun μ hμ σ hσ ↦ ?_⟩
  have hdist_le : ‖μ - aStar‖ ≤ 2 * R_A := by
    calc ‖μ - aStar‖
        ≤ ‖μ‖ + ‖aStar‖ := norm_sub_le μ aStar
      _ ≤ R_A + R_A := add_le_add (hR_A μ hμ) (hR_A aStar hsvs.mem)
      _ = 2 * R_A := by ring
  have hpert :
      |inner ℝ (mixedPseudoGrad J σ μ - costPseudoGradient J μ) (μ - aStar)| ≤
        C * (N : ℝ) * (d : ℝ) * σ ^ 2 := by
    have hNdσ : 0 ≤ (N : ℝ) * (d : ℝ) * σ ^ 2 := by positivity
    calc |inner ℝ (mixedPseudoGrad J σ μ - costPseudoGradient J μ) (μ - aStar)|
        ≤ ‖mixedPseudoGrad J σ μ - costPseudoGradient J μ‖ * ‖μ - aStar‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (C₀ * (N : ℝ) * (d : ℝ) * σ ^ 2) * (2 * R_A) :=
          mul_le_mul (hdiff_bound μ hμ σ hσ) hdist_le (norm_nonneg _) (by positivity)
      _ = (C₀ * (2 * R_A)) * ((N : ℝ) * (d : ℝ) * σ ^ 2) := by ring
      _ ≤ C * ((N : ℝ) * (d : ℝ) * σ ^ 2) := by
          dsimp [C]; nlinarith
      _ = C * (N : ℝ) * (d : ℝ) * σ ^ 2 := by ring
  have hsplit : inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) =
      inner ℝ (costPseudoGradient J μ) (μ - aStar) +
        inner ℝ (mixedPseudoGrad J σ μ - costPseudoGradient J μ) (μ - aStar) := by
    rw [← inner_add_left, add_sub_cancel]
  have hneg_pert : -(C * (N : ℝ) * (d : ℝ) * σ ^ 2) ≤
      inner ℝ (mixedPseudoGrad J σ μ - costPseudoGradient J μ) (μ - aStar) :=
    (abs_le.mp hpert).1
  have hsvs_ineq := hsvs.mul_norm_sq_le_inner hμ
  linarith

/-- Uniform `O(N d σ^2)` perturbation bound under `C²` pseudo-gradient regularity
(`HasC2PseudoGrad J`). -/
theorem exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient_of_c2 {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    (hgame : IsCompactConvexGame A J)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hc2 : HasC2PseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      ‖mixedPseudoGrad J σ μ - costPseudoGradient J μ‖ ≤ C * (N : ℝ) * (d : ℝ) * σ ^ 2 :=
  exists_bound_norm_mixedPseudoGrad_sub_costPseudoGradient hgame hgrowth
    hc2.hasLocallyLipschitzGradPseudoGrad hσ_max

/-- **Proposition 1 under `C²` pseudo-gradient regularity**: direct
specialization of `mixedPseudoGrad_almost_svs` from `HasC2PseudoGrad J` via
`HasC2PseudoGrad.hasLocallyLipschitzGradPseudoGrad`. -/
theorem mixedPseudoGrad_almost_svs_of_c2 {N d : ℕ}
    {A : Fin N → Set (EuclideanSpace ℝ (Fin d))}
    {J : Fin N → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {ν : ℝ} {aStar : JointAction N d}
    (hgame : IsCompactConvexGame A J)
    (hsvs : IsStronglyVariationallyStableOn A J ν aStar)
    (hgrowth : ∀ j, HasSubGaussianExpGrowth (fun x : JointAction N d ↦ J j (WithLp.ofLp x)))
    (hc2 : HasC2PseudoGrad J)
    {σ_max : ℝ} (hσ_max : 0 < σ_max) :
    ∃ C > 0, ∀ μ ∈ piLpStrategySet A, ∀ σ ∈ Set.Ioc 0 σ_max,
      -C * (N : ℝ) * (d : ℝ) * σ ^ 2 + ν * ‖μ - aStar‖ ^ 2 ≤
        inner ℝ (mixedPseudoGrad J σ μ) (μ - aStar) :=
  mixedPseudoGrad_almost_svs hgame hsvs hgrowth hc2.hasLocallyLipschitzGradPseudoGrad hσ_max

end MixedStrategySVS

end Papers.arxiv_2304_02355
