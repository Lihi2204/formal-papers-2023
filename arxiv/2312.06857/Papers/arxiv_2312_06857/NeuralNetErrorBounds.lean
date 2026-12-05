module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitrii Lukashevich, Ivan Tyukin, Nikolay
   Brilliantov, "Knowledge-Informed Neuro-Integrators for Aggregation Kinetics",
   arXiv:2312.06857 (v1), https://arxiv.org/abs/2312.06857. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2312_06857.ExtrapolationBounds
public import Papers.arxiv_2312_06857.KnowledgeInformedNet
public import Papers.arxiv_2312_06857.LogisticODELipschitz

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Neural-Network Extrapolation Error Bounds and End-to-End Neuro-Integrator Cascade

Formalizes Corollary 1 (`\label{cor:neural_net_error}`, `\eqref{eq:accuracy:neural_net}`) in
Appendix B of `arXiv:2312.06857v1`, alternating-derivative physics-prior satisfaction for two-layer
sigmoid predictive networks, and an end-to-end multi-cluster Smoluchowski neuro-integrator cascade
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_06857.logisticEuclidSysTraj`,
  `Papers.arxiv_2312_06857.isLipschitzParamODE_logisticEuclid_sharp`,
  `Papers.arxiv_2312_06857.isLipschitzParamODE_logisticEuclid`
* `Papers.arxiv_2312_06857.coupledNNParamInit`, `Papers.arxiv_2312_06857.nnExactParamClass`,
  `Papers.arxiv_2312_06857.nnIndistinguishableSet`,
  `Papers.arxiv_2312_06857.neural_net_extrapolation_error_bound`,
  `Papers.arxiv_2312_06857.neural_net_extrapolation_error_bound_uncoupled_sharp`,
  `Papers.arxiv_2312_06857.neural_net_extrapolation_error_bound_uncoupled`
* `Papers.arxiv_2312_06857.hasAlternatingThreeDerivsOn_logisticODEReadout`,
  `Papers.arxiv_2312_06857.derivPenaltyLoss_logisticODEReadout_eq_zero`
* `Papers.arxiv_2312_06857.dimerUnitTruncSol`,
  `Papers.arxiv_2312_06857.isTruncSmoluchowskiSolOn_unit_dimer`,
  `Papers.arxiv_2312_06857.cascadeScaling`,
  `Papers.arxiv_2312_06857.exists_smoluchowski_neuro_integrator_cascade`

## Source correspondence

* Appendix B, `\eqref{eq:accuracy:neural_net}` (`main.tex:890-940`):
  `logisticEuclidSysTraj`, `isLipschitzParamODE_logisticEuclid_sharp`,
  `isLipschitzParamODE_logisticEuclid`, `coupledNNParamInit`, `nnExactParamClass`,
  `nonempty_bestParamSet_nnExactParamClass`, `nnIndistinguishableSet`,
  `neural_net_extrapolation_error_bound`, `neural_net_extrapolation_error_bound_uncoupled_sharp`,
  `neural_net_extrapolation_error_bound_uncoupled`.
* Section II.D--II.F & Appendix B.3 (`main.tex:215-330, 967-994`):
  `hasAlternatingThreeDerivsOn_logisticODEReadout`, `derivPenaltyLoss_logisticODEReadout_eq_zero`,
  `dimerUnitTruncSol`, `isTruncSmoluchowskiSolOn_unit_dimer`, `cascadeScaling`,
  `exists_smoluchowski_neuro_integrator_cascade`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06857

open NeuralNetwork

/-! ### 1. Logistic ODE Instantiations of `IsLipschitzParamODE` -/

/-- Uncurried trajectory wrapper `(x₀, θ, t) ↦ logisticEuclidTraj N₁ (WithLp.toLp 2 (x₀, θ)) t`. -/
noncomputable def logisticEuclidSysTraj (N₁ : ℕ) (x₀ : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (t : ℝ) : EuclideanSpace ℝ (Fin N₁) :=
  logisticEuclidTraj N₁ (WithLp.toLp 2 (x₀, θ)) t

@[simp, grind =]
lemma logisticEuclidSysTraj_apply (N₁ : ℕ) (x₀ : EuclideanSpace ℝ (Fin N₁))
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (t : ℝ) :
    logisticEuclidSysTraj N₁ x₀ θ t = logisticEuclidTraj N₁ (WithLp.toLp 2 (x₀, θ)) t := by rfl

/-- Sharp `IsLipschitzParamODE` instantiation with `(L_x, L_θ) = (a₂, 1 / 4)` for all `N₁ : ℕ`. -/
theorem isLipschitzParamODE_logisticEuclid_sharp (N₁ : ℕ) {a₁ a₂ a₃ a₄ T : ℝ} (hT : 0 < T)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsLipschitzParamODE (nnInitBox N₁ a₄) (unitCubeEuclid N₁) (nnParamBox N₁ a₁ a₂ a₃ a₄) T
      (logisticEuclidField N₁) (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) a₂ (1 / 4)
      (a₁ * Real.sqrt N₁) (Real.sqrt (N₁ + 1)) := by
  rw [isLipschitzParamODE_def]; refine ⟨isClosed_nnInitBox N₁ a₄, isBounded_nnInitBox N₁ a₄,
    isClosed_nnParamBox N₁ a₁ a₂ a₃ a₄, isBounded_nnParamBox N₁ a₁ a₂ a₃ a₄, hT,
    isClosed_unitCubeEuclid N₁, fun x₀ hx₀ θ _ ↦
      ⟨logisticEuclidTraj_zero (Θ := WithLp.toLp 2 (x₀, θ)) hx₀,
        fun t _ ↦ logisticEuclidTraj_mem_unitCubeEuclid N₁ _ t,
        fun t _ ↦ (hasDerivAt_logisticEuclidTraj N₁ (WithLp.toLp 2 (x₀, θ)) t).hasDerivWithinAt⟩,
    ha₂, by norm_num, mul_nonneg ha₁ (Real.sqrt_nonneg N₁), Real.sqrt_nonneg (N₁ + 1),
    fun _ hx₁ _ hx₂ _ hθ ↦ norm_logisticEuclidField_sub_left_le ha₂ hx₁ hx₂ hθ,
    fun _ hx θ₁ _ θ₂ _ ↦ norm_logisticEuclidField_sub_right_le hx θ₁ θ₂,
    fun x₁ _ x₂ _ _ hθ ↦ norm_logisticEuclidReadout_sub_left_le ha₁ x₁ x₂ hθ,
    fun _ hx θ₁ _ θ₂ _ ↦ norm_logisticEuclidReadout_sub_right_le hx θ₁ θ₂⟩

/-- `IsLipschitzParamODE` instantiation with Corollary 1's constants `(a₂ √N₁, (1/4) √N₁, …)`. -/
theorem isLipschitzParamODE_logisticEuclid {N₁ : ℕ} (hN₁ : 1 ≤ N₁) {a₁ a₂ a₃ a₄ T : ℝ}
    (hT : 0 < T) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) :
    IsLipschitzParamODE (nnInitBox N₁ a₄) (unitCubeEuclid N₁) (nnParamBox N₁ a₁ a₂ a₃ a₄) T
      (logisticEuclidField N₁) (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁)
      (a₂ * Real.sqrt N₁) ((1 / 4) * Real.sqrt N₁) (a₁ * Real.sqrt N₁) (Real.sqrt (N₁ + 1)) := by
  rw [isLipschitzParamODE_def]; refine ⟨isClosed_nnInitBox N₁ a₄, isBounded_nnInitBox N₁ a₄,
    isClosed_nnParamBox N₁ a₁ a₂ a₃ a₄, isBounded_nnParamBox N₁ a₁ a₂ a₃ a₄, hT,
    isClosed_unitCubeEuclid N₁, fun x₀ hx₀ θ _ ↦
      ⟨logisticEuclidTraj_zero (Θ := WithLp.toLp 2 (x₀, θ)) hx₀,
        fun t _ ↦ logisticEuclidTraj_mem_unitCubeEuclid N₁ _ t,
        fun t _ ↦ (hasDerivAt_logisticEuclidTraj N₁ (WithLp.toLp 2 (x₀, θ)) t).hasDerivWithinAt⟩,
    mul_nonneg ha₂ (Real.sqrt_nonneg N₁), by positivity, mul_nonneg ha₁ (Real.sqrt_nonneg N₁),
    Real.sqrt_nonneg (N₁ + 1),
    fun _ hx₁ _ hx₂ _ hθ ↦ norm_logisticEuclidField_sub_left_le_sqrt hN₁ ha₂ hx₁ hx₂ hθ,
    fun _ hx θ₁ _ θ₂ _ ↦ norm_logisticEuclidField_sub_right_le_sqrt hN₁ hx θ₁ θ₂,
    fun x₁ _ x₂ _ _ hθ ↦ norm_logisticEuclidReadout_sub_left_le ha₁ x₁ x₂ hθ,
    fun _ hx θ₁ _ θ₂ _ ↦ norm_logisticEuclidReadout_sub_right_le hx θ₁ θ₂⟩

/-! ### 2. Coupled and Uncoupled Neural-Network Extrapolation Bounds (Corollary 1) -/

/-- One-dimensional Euclidean wrapper `r ↦ (fun _ : Fin 1 ↦ r)` for scalar network outputs. -/
noncomputable def euclidScalarVec (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ r

@[simp, grind =]
lemma euclidScalarVec_apply (r : ℝ) (i : Fin 1) : euclidScalarVec r i = r := by rfl

@[simp]
lemma norm_euclidScalarVec (r : ℝ) : ‖euclidScalarVec r‖ = |r| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs, euclidScalarVec]

lemma norm_euclidScalarVec_sub (r₁ r₂ : ℝ) :
    ‖euclidScalarVec r₁ - euclidScalarVec r₂‖ = |r₁ - r₂| := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply]
  simp [Real.sqrt_sq_eq_abs, euclidScalarVec]

/-- Scalar network readout `y(t, θ)` unpacked from `θ : EuclideanSpace ℝ (NNParamIdx N₁)`. -/
noncomputable abbrev nnReadout {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (t : ℝ) : ℝ :=
  logisticODEReadout (nnParamW₂ θ) (nnParamW₁ θ) (nnParamb₂ θ) (nnParamb₁ θ) t

/-- Coupled initial-state and parameter embedding `θ ↦ (nnInitOfBias (nnParamb₁ θ), θ)`. -/
noncomputable def coupledNNParamInit {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ParamInitEuclid (Fin N₁) (NNParamIdx N₁) :=
  WithLp.toLp 2 (nnInitOfBias (nnParamb₁ θ), θ)

/-- Parameters `θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄` map into `paramInitSet 2 (nnInitBox N₁ a₄) …`. -/
theorem coupledNNParamInit_mem_paramInitSet {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ}
    {θ : EuclideanSpace ℝ (NNParamIdx N₁)} (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄) :
    coupledNNParamInit θ ∈ paramInitSet 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄) :=
  mem_paramInitSet_iff.mpr ⟨nnInitOfBias_mem_nnInitBox (mem_nnParamBox_iff.mp hθ).2.2.2, hθ⟩

/-- Along `coupledNNParamInit θ`, `paramODEReadout` equals `euclidScalarVec (nnReadout θ t)`. -/
theorem paramODEReadout_coupledNNParamInit {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁))
    (t : ℝ) :
    paramODEReadout 2 (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) (coupledNNParamInit θ)
      t = euclidScalarVec (nnReadout θ t) := by
  ext i; rw [Fin.eq_zero i, paramODEReadout_apply, logisticEuclidSysTraj_apply,
    euclidScalarVec_apply]
  exact logisticEuclidReadout_traj_eq_logisticODEReadout (Θ := coupledNNParamInit θ) rfl t

/-- Coordinate-projection lower bound
`‖θ - θ'‖ ≤ ‖coupledNNParamInit θ - coupledNNParamInit θ'‖`. -/
theorem norm_sub_le_norm_coupledNNParamInit_sub {N₁ : ℕ}
    (θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)) :
    ‖θ - θ'‖ ≤ ‖coupledNNParamInit θ - coupledNNParamInit θ'‖ :=
  norm_snd_le_paramInitLp (p := 2) (by norm_num) (coupledNNParamInit θ - coupledNNParamInit θ')

private lemma continuous_euclidScalarVec_nnReadout {N₁ : ℕ} (θ : EuclideanSpace ℝ (NNParamIdx N₁)) :
    Continuous (fun t ↦ euclidScalarVec (nnReadout θ t)) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_logisticODEReadout _ _ _ _)

/-- Exact coupled neural-network parametrization class on `[0, τ]` over `nnParamBox`. -/
def nnExactParamClass (N₁ : ℕ) (a₁ a₂ a₃ a₄ τ : ℝ) : Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
  { q | ContinuousOn q (Set.Icc 0 τ) ∧
      ∃ θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄, ∀ t ∈ Set.Icc 0 τ, q t = euclidScalarVec (nnReadout θ t) }

@[simp, grind =]
lemma mem_nnExactParamClass_iff {N₁ : ℕ} {a₁ a₂ a₃ a₄ τ : ℝ} {q : ℝ → EuclideanSpace ℝ (Fin 1)} :
    q ∈ nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ ↔ ContinuousOn q (Set.Icc 0 τ) ∧
      ∃ θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄, ∀ t ∈ Set.Icc 0 τ, q t = euclidScalarVec (nnReadout θ t) :=
  by rfl

/-- Uncoupled exact parametrization class `exactParamClass 2 (nnInitBox N₁ a₄) (nnParamBox …) …`. -/
noncomputable abbrev nnUncoupledExactClass (N₁ : ℕ) (a₁ a₂ a₃ a₄ τ : ℝ) :
    Set (ℝ → EuclideanSpace ℝ (Fin 1)) :=
  exactParamClass 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄) (logisticEuclidReadout N₁)
    (logisticEuclidSysTraj N₁) τ

/-- `nnExactParamClass` embeds into `nnUncoupledExactClass` via `coupledNNParamInit`. -/
theorem nnExactParamClass_subset_exactParamClass (N₁ : ℕ) (a₁ a₂ a₃ a₄ τ : ℝ) :
    nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ ⊆ nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ τ := fun _ hq ↦ by
  obtain ⟨hq_cont, θ, hθ, hq_eq⟩ := mem_nnExactParamClass_iff.mp hq
  exact mem_exactParamClass_iff.mpr ⟨hq_cont, coupledNNParamInit θ,
    coupledNNParamInit_mem_paramInitSet hθ,
    fun t ht ↦ (hq_eq t ht).trans (paramODEReadout_coupledNNParamInit θ t).symm⟩

/-- Compactness of `nnParamBox` yields a minimizer `θ_star ∈ nnParamBox` and nonemptiness of
`bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat`. -/
theorem nonempty_bestParamSet_nnExactParamClass {N₁ N : ℕ} (hN₁ : 1 ≤ N₁) (hN : 1 ≤ N)
    {a₁ a₂ a₃ a₄ τ L_p : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (ha₃ : 0 ≤ a₃) (ha₄ : 0 ≤ a₄)
    (hτ0 : 0 ≤ τ) {F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ} (hF : IsUniformClusterLipschitz F L_p)
    {cHat : ℝ → ℕ → ℝ}
    (hcHat : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 τ)) :
    (∃ θ_star ∈ nnParamBox N₁ a₁ a₂ a₃ a₄, ∀ θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄,
      maxClusterSupErr N τ F cHat (fun t ↦ euclidScalarVec (nnReadout θ_star t)) ≤
        maxClusterSupErr N τ F cHat (fun t ↦ euclidScalarVec (nnReadout θ t))) ∧
    (bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat).Nonempty := by
  obtain ⟨hLp_nn, hF_lip⟩ := isUniformClusterLipschitz_iff.mp hF
  let yVec (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (t : ℝ) := euclidScalarVec (nnReadout θ t)
  let φ (θ : EuclideanSpace ℝ (NNParamIdx N₁)) := maxClusterSupErr N τ F cHat (yVec θ)
  let C_θ : ℝ := a₁ * Real.sqrt N₁ *
    (max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * τ) - 1) + 1) + Real.sqrt (N₁ + 1)
  have hle : ∀ θa ∈ nnParamBox N₁ a₁ a₂ a₃ a₄, ∀ θb ∈ nnParamBox N₁ a₁ a₂ a₃ a₄,
      φ θa - φ θb ≤ (L_p * C_θ) * ‖θa - θb‖ := fun θa hθa θb _ ↦ by
    rw [sub_le_iff_le_add, maxClusterSupErr_le_iff hN]; intro k hk
    have hca : ContinuousOn (fun t ↦ F k (yVec θa t) - cHat t k) (Set.Icc 0 τ) :=
      (hF.continuousOn_comp k (continuous_euclidScalarVec_nnReadout θa).continuousOn).sub
        (hcHat k hk)
    have hcb : ContinuousOn (fun t ↦ F k (yVec θb t) - cHat t k) (Set.Icc 0 τ) :=
      (hF.continuousOn_comp k (continuous_euclidScalarVec_nnReadout θb).continuousOn).sub
        (hcHat k hk)
    refine (supNormIcc_le_iff hτ0 hca).mpr fun t ht ↦ ?_
    have hsens : ‖yVec θa t - yVec θb t‖ ≤ C_θ * ‖θa - θb‖ := by
      rw [norm_euclidScalarVec_sub]; exact abs_logisticODEReadout_sub_le hN₁ ha₂ hθa θb ht
    have hF_step := (hF_lip k _ _).trans (mul_le_mul_of_nonneg_left hsens hLp_nn)
    have hb_le : |F k (yVec θb t) - cHat t k| ≤ φ θb :=
      le_trans (by simpa [Real.norm_eq_abs] using norm_le_supNormIcc hcb ht)
        (supNormIcc_le_maxClusterSupErr hk τ F cHat _)
    rw [Real.norm_eq_abs]; linarith [abs_sub_le (F k (yVec θa t)) (F k (yVec θb t)) (cHat t k)]
  have hM : 0 < L_p * C_θ + 1 := by
    have hexp := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ a₂ * Real.sqrt N₁ * τ))
    dsimp [C_θ]; positivity
  have hφ_cont : ContinuousOn φ (nnParamBox N₁ a₁ a₂ a₃ a₄) :=
    Metric.continuousOn_iff.mpr fun θ₁ hθ₁ ε hε ↦ ⟨ε / (L_p * C_θ + 1), div_pos hε hM,
      fun θ₂ hθ₂ hd ↦ by
        rw [Real.dist_eq]; rw [dist_eq_norm] at hd
        have hLip := abs_sub_le_iff.mpr
          ⟨hle θ₂ hθ₂ θ₁ hθ₁, by simpa [norm_sub_rev] using hle θ₁ hθ₁ θ₂ hθ₂⟩
        calc
          |φ θ₂ - φ θ₁| ≤ (L_p * C_θ + 1) * ‖θ₂ - θ₁‖ := by nlinarith [norm_nonneg (θ₂ - θ₁)]
          _ < (L_p * C_θ + 1) * (ε / (L_p * C_θ + 1)) := mul_lt_mul_of_pos_left hd hM
          _ = ε := mul_div_cancel₀ ε hM.ne'⟩
  obtain ⟨θ_min, hθ_min, hmin⟩ := (isCompact_nnParamBox N₁ a₁ a₂ a₃ a₄).exists_isMinOn
    (nonempty_nnParamBox ha₁ ha₂.le ha₃ ha₄) hφ_cont
  refine ⟨⟨θ_min, hθ_min, fun θ hθ ↦ isMinOn_iff.mp hmin θ hθ⟩, yVec θ_min,
    mem_bestParamSet_iff.mpr ⟨mem_nnExactParamClass_iff.mpr
      ⟨(continuous_euclidScalarVec_nnReadout θ_min).continuousOn, θ_min, hθ_min, fun _ _ ↦ rfl⟩,
      fun v hv ↦ ?_⟩⟩
  obtain ⟨_, θ, hθ, hv_eq⟩ := mem_nnExactParamClass_iff.mp hv
  have heq : maxClusterSupErr N τ F cHat v = φ θ := by
    dsimp only [φ]; rw [maxClusterSupErr_def, maxClusterSupErr_def]
    exact congrArg sSup (Set.image_congr fun k _ ↦ supNormIcc_congr fun t ht ↦ by rw [hv_eq t ht])
  rw [heq]; exact isMinOn_iff.mp hmin θ hθ

/-- Parameter-box indistinguishability set on `[0, τ]` inside `nnParamBox N₁ a₁ a₂ a₃ a₄`. -/
def nnIndistinguishableSet (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ)
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (τ : ℝ) : Set (EuclideanSpace ℝ (NNParamIdx N₁)) :=
  { θ' ∈ nnParamBox N₁ a₁ a₂ a₃ a₄ | ∀ t ∈ Set.Icc 0 τ, nnReadout θ t = nnReadout θ' t }

@[simp, grind =]
lemma mem_nnIndistinguishableSet_iff {N₁ : ℕ} {a₁ a₂ a₃ a₄ τ : ℝ}
    {θ θ' : EuclideanSpace ℝ (NNParamIdx N₁)} :
    θ' ∈ nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ ↔
      θ' ∈ nnParamBox N₁ a₁ a₂ a₃ a₄ ∧ ∀ t ∈ Set.Icc 0 τ, nnReadout θ t = nnReadout θ' t := by rfl

/-- Reflexivity `θ ∈ nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ` for `θ ∈ nnParamBox`. -/
theorem self_mem_nnIndistinguishableSet {N₁ : ℕ} {a₁ a₂ a₃ a₄ : ℝ}
    {θ : EuclideanSpace ℝ (NNParamIdx N₁)} (hθ : θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄) (τ : ℝ) :
    θ ∈ nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ :=
  mem_nnIndistinguishableSet_iff.mpr ⟨hθ, fun _ _ ↦ rfl⟩

private lemma continuous_nnReadout_left {N₁ : ℕ} (t : ℝ) :
    Continuous (fun θ : EuclideanSpace ℝ (NNParamIdx N₁) ↦ nnReadout θ t) := by
  have h1lip : ∀ f : EuclideanSpace ℝ (NNParamIdx N₁) → ℝ,
      (∀ θ₁ θ₂, (f θ₁ - f θ₂) ^ 2 ≤ ‖θ₁ - θ₂‖ ^ 2) → Continuous f := fun f hf ↦
    (LipschitzWith.of_dist_le_mul (K := 1) fun θ₁ θ₂ ↦ by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
        (by rw [sq_abs]; exact hf θ₁ θ₂)).continuous
  have hW₂ : ∀ j : Fin N₁, Continuous (fun θ ↦ nnParamW₂ θ j) := fun j ↦ h1lip _ fun θ₁ θ₂ ↦ by
    rw [norm_sub_nnParam_sq]
    have hj := Finset.single_le_sum (fun i _ ↦ sq_nonneg (nnParamW₂ θ₁ i - nnParamW₂ θ₂ i))
      (Finset.mem_univ j)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (nnParamW₁ θ₁ i - nnParamW₁ θ₂ i), sq_nonneg (nnParamb₂ θ₁ - nnParamb₂ θ₂),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (nnParamb₁ θ₁ i - nnParamb₁ θ₂ i)]
  have hW₁ : ∀ j : Fin N₁, Continuous (fun θ ↦ nnParamW₁ θ j) := fun j ↦ h1lip _ fun θ₁ θ₂ ↦ by
    rw [norm_sub_nnParam_sq]
    have hj := Finset.single_le_sum (fun i _ ↦ sq_nonneg (nnParamW₁ θ₁ i - nnParamW₁ θ₂ i))
      (Finset.mem_univ j)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (nnParamW₂ θ₁ i - nnParamW₂ θ₂ i), sq_nonneg (nnParamb₂ θ₁ - nnParamb₂ θ₂),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (nnParamb₁ θ₁ i - nnParamb₁ θ₂ i)]
  have hb₂ : Continuous (nnParamb₂ (N₁ := N₁)) := h1lip _ fun θ₁ θ₂ ↦ by
    rw [norm_sub_nnParam_sq]
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (nnParamW₂ θ₁ i - nnParamW₂ θ₂ i),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (nnParamW₁ θ₁ i - nnParamW₁ θ₂ i),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (nnParamb₁ θ₁ i - nnParamb₁ θ₂ i)]
  have hb₁ : ∀ j : Fin N₁, Continuous (fun θ ↦ nnParamb₁ θ j) := fun j ↦ h1lip _ fun θ₁ θ₂ ↦ by
    rw [norm_sub_nnParam_sq]
    have hj := Finset.single_le_sum (fun i _ ↦ sq_nonneg (nnParamb₁ θ₁ i - nnParamb₁ θ₂ i))
      (Finset.mem_univ j)
    linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
      sq_nonneg (nnParamW₂ θ₁ i - nnParamW₂ θ₂ i),
      Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (nnParamW₁ θ₁ i - nnParamW₁ θ₂ i),
      sq_nonneg (nnParamb₂ θ₁ - nnParamb₂ θ₂)]
  have hfun : (fun θ : EuclideanSpace ℝ (NNParamIdx N₁) ↦ nnReadout θ t) =
      fun θ ↦ ∑ j : Fin N₁, nnParamW₂ θ j * Real.sigmoid (nnParamW₁ θ j * t + nnParamb₁ θ j) +
        nnParamb₂ θ := funext fun θ ↦ logisticODEReadout_def _ _ _ _ t
  rw [hfun]
  have hsum : ∀ s : Finset (Fin N₁), Continuous (fun θ : EuclideanSpace ℝ (NNParamIdx N₁) ↦
      ∑ j ∈ s, nnParamW₂ θ j * Real.sigmoid (nnParamW₁ θ j * t + nnParamb₁ θ j)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      convert ((hW₂ a).mul ((contDiff_sigmoid' (k := 1)).continuous.comp
        (((hW₁ a).mul (continuous_const (y := t))).add (hb₁ a)))).add ih using 1
      ext θ; simp [Finset.sum_insert ha]
  convert (hsum Finset.univ).add hb₂ using 1

/-- `nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ` is compact in `EuclideanSpace ℝ (NNParamIdx N₁)`. -/
theorem isCompact_nnIndistinguishableSet (N₁ : ℕ) (a₁ a₂ a₃ a₄ : ℝ)
    (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (τ : ℝ) :
    IsCompact (nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ) := by
  refine (isCompact_nnParamBox N₁ a₁ a₂ a₃ a₄).of_isClosed_subset ?_
    fun _ h ↦ (mem_nnIndistinguishableSet_iff.mp h).1
  have heq : nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ τ = nnParamBox N₁ a₁ a₂ a₃ a₄ ∩
      ⋂ t ∈ Set.Icc 0 τ, { θ' | nnReadout θ t = nnReadout θ' t } := by
    ext θ'; simp [mem_nnIndistinguishableSet_iff]
  rw [heq]; exact (isClosed_nnParamBox N₁ a₁ a₂ a₃ a₄).inter
    (isClosed_biInter fun t _ ↦ isClosed_eq continuous_const (continuous_nnReadout_left t))

/-- Corollary 1 (`\label{cor:neural_net_error}`, `\eqref{eq:accuracy:neural_net}`): `[0, T]`
extrapolation error bound for two-layer sigmoid networks on `nnParamBox N₁ a₁ a₂ a₃ a₄` with
coupled initial conditions `x_j(0) = sigmoid(b¹_j)`, valid for all `1 ≤ N₁`. -/
theorem neural_net_extrapolation_error_bound {N₁ N k : ℕ} (hN₁ : 1 ≤ N₁)
    {a₁ a₂ a₃ a₄ τ T L_p Δ_τ γ_τ ε_opt ε_τ : ℝ} (hτ0 : 0 ≤ τ) (hτT : τ ≤ T) (ha₂ : 0 < a₂)
    {F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ} {cHat : ℝ → ℕ → ℝ} {β : ℝ → ℝ}
    {θ_star θ_hat : EuclideanSpace ℝ (NNParamIdx N₁)}
    (hθ_star : θ_star ∈ nnParamBox N₁ a₁ a₂ a₃ a₄)
    (hθ_min : ∀ θ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄,
      maxClusterSupErr N τ F cHat (fun t ↦ euclidScalarVec (nnReadout θ_star t)) ≤
        maxClusterSupErr N τ F cHat (fun t ↦ euclidScalarVec (nnReadout θ t)))
    (hθ_hat : θ_hat ∈ nnParamBox N₁ a₁ a₂ a₃ a₄)
    (hfit : supNormIcc 0 τ (fun t ↦ nnReadout θ_star t - nnReadout θ_hat t) ≤ ε_τ)
    (hβ_mono : StrictMonoOn β (Set.Ici 0))
    (hβ_inf : ∀ θ' ∈ nnParamBox N₁ a₁ a₂ a₃ a₄,
      β (Metric.infDist θ_hat (nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ' τ)) ≤
        supNormIcc 0 τ (fun t ↦ nnReadout θ_hat t - nnReadout θ' t))
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat)
      (bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat) τ Δ_τ)
    (hγ : ∀ θ₁ ∈ nnParamBox N₁ a₁ a₂ a₃ a₄, ∀ θ₂ ∈ nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ₁ τ,
      supNormIcc 0 T (fun t ↦ nnReadout θ₁ t - nnReadout θ₂ t) ≤ γ_τ)
    (hO : IsOptimalClusterError (bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat)
      N T F cHat ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 T))
    (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (euclidScalarVec (logisticODEReadout (nnParamW₂ θ_hat)
        (nnParamW₁ θ_hat) (nnParamb₂ θ_hat) (nnParamb₁ θ_hat) t)) - cHat t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (a₁ * Real.sqrt N₁ *
        (max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) + 1) +
        Real.sqrt (N₁ + 1)) + L_p * γ_τ + ε_opt := by
  let yVec (θ : EuclideanSpace ℝ (NNParamIdx N₁)) (t : ℝ) := euclidScalarVec (nnReadout θ t)
  have hT0 : 0 ≤ T := hτ0.trans hτT
  have ha₁ : 0 ≤ a₁ := by
    have h0 := (mem_nnParamBox_iff.mp hθ_hat).1 ⟨0, hN₁⟩
    linarith [h0.1, h0.2]
  obtain ⟨q_T, hq_T⟩ := (isOptimalClusterError_iff.mp hO).1
  obtain ⟨hq_T_cont, θ_T, hθ_T, hq_T_eq⟩ :=
    mem_nnExactParamClass_iff.mp (mem_bestParamSet_iff.mp hq_T).1
  have hq_τ_mem : yVec θ_star ∈ bestParamSet (nnExactParamClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat := by
    refine mem_bestParamSet_iff.mpr ⟨mem_nnExactParamClass_iff.mpr
      ⟨(continuous_euclidScalarVec_nnReadout θ_star).continuousOn, θ_star, hθ_star, fun _ _ ↦ rfl⟩,
      fun v hv ↦ ?_⟩
    obtain ⟨_, θ, hθ, hv_eq⟩ := mem_nnExactParamClass_iff.mp hv
    have heq : maxClusterSupErr N τ F cHat v = maxClusterSupErr N τ F cHat (yVec θ) := by
      rw [maxClusterSupErr_def, maxClusterSupErr_def]
      exact congrArg sSup (Set.image_congr fun j _ ↦ supNormIcc_congr fun t ht ↦ by rw [hv_eq t ht])
    rw [heq]; exact hθ_min θ hθ
  have hΔ_raw := (isExtrapolationDelta_iff.mp hΔ).2 (yVec θ_star) hq_τ_mem q_T hq_T
  have hΔ_y : supNormIcc 0 τ (fun t ↦ nnReadout θ_star t - nnReadout θ_T t) ≤ Δ_τ := by
    have hcy : ContinuousOn (fun t ↦ nnReadout θ_star t - nnReadout θ_T t) (Set.Icc 0 τ) :=
      ((continuous_logisticODEReadout _ _ _ _).sub
        (continuous_logisticODEReadout _ _ _ _)).continuousOn
    have hcq : ContinuousOn (fun t ↦ yVec θ_star t - q_T t) (Set.Icc 0 τ) :=
      (continuous_euclidScalarVec_nnReadout θ_star).continuousOn.sub
        (hq_T_cont.mono (Set.Icc_subset_Icc_right hτT))
    refine (supNormIcc_le_iff hτ0 hcy).mpr fun t ht ↦ ?_
    have hnorm : ‖nnReadout θ_star t - nnReadout θ_T t‖ = ‖yVec θ_star t - q_T t‖ := by
      rw [hq_T_eq t ⟨ht.1, ht.2.trans hτT⟩, norm_euclidScalarVec_sub, Real.norm_eq_abs]
    rw [hnorm]; exact (norm_le_supNormIcc hcq ht).trans hΔ_raw
  have hfit' : supNormIcc 0 τ (fun t ↦ nnReadout θ_hat t - nnReadout θ_star t) ≤ ε_τ := by
    rwa [supNormIcc_sub_comm]
  have htri_τ := supNormIcc_sub_le hτ0
    (ψ₁ := nnReadout θ_hat) (ψ₂ := nnReadout θ_star) (ψ₃ := nnReadout θ_T)
    (continuous_logisticODEReadout _ _ _ _).continuousOn
    (continuous_logisticODEReadout _ _ _ _).continuousOn
    (continuous_logisticODEReadout _ _ _ _).continuousOn
  have hdist : Metric.infDist θ_hat (nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ_T τ) ≤
      pseudoInv β (ε_τ + Δ_τ) :=
    le_pseudoInv_of_strictMonoOn hβ_mono Metric.infDist_nonneg
      ((hβ_inf θ_T hθ_T).trans (by linarith)) hrange
  obtain ⟨θs, hθs, hed⟩ :=
    (isCompact_nnIndistinguishableSet N₁ a₁ a₂ a₃ a₄ θ_T τ).exists_infEDist_eq_edist
      ⟨θ_T, self_mem_nnIndistinguishableSet hθ_T τ⟩ θ_hat
  have hθs_dist : ‖θ_hat - θs‖ ≤ pseudoInv β (ε_τ + Δ_τ) :=
    (by rw [← dist_eq_norm, Metric.infDist, hed, dist_edist] :
      ‖θ_hat - θs‖ = Metric.infDist θ_hat _).trans_le hdist
  let C_NN : ℝ := a₁ * Real.sqrt N₁ *
    (max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) + 1) + Real.sqrt (N₁ + 1)
  have hC_nn : 0 ≤ C_NN := by
    have hexp := sub_nonneg.mpr (Real.one_le_exp (by positivity : 0 ≤ a₂ * Real.sqrt N₁ * T))
    dsimp [C_NN]; positivity
  obtain ⟨hLp_nn, hF_lip⟩ := isUniformClusterLipschitz_iff.mp hF
  have hF_hat_c : ContinuousOn (fun t ↦ F k (yVec θ_hat t) - cHat t k) (Set.Icc 0 T) :=
    (hF.continuousOn_comp k (continuous_euclidScalarVec_nnReadout θ_hat).continuousOn).sub (hc k hk)
  have hF_qT_c : ContinuousOn (fun t ↦ F k (q_T t) - cHat t k) (Set.Icc 0 T) :=
    (hF.continuousOn_comp k hq_T_cont).sub (hc k hk)
  refine (supNormIcc_le_iff hT0 hF_hat_c).mpr fun t ht ↦ ?_
  have h₁ := (abs_logisticODEReadout_sub_le hN₁ ha₂ hθ_hat θs ht).trans
    (mul_le_mul_of_nonneg_left hθs_dist hC_nn)
  have hcsT : ContinuousOn (fun s ↦ nnReadout θ_T s - nnReadout θs s) (Set.Icc 0 T) :=
    ((continuous_logisticODEReadout _ _ _ _).sub
      (continuous_logisticODEReadout _ _ _ _)).continuousOn
  have h₂ : |nnReadout θs t - nnReadout θ_T t| ≤ γ_τ := by
    rw [abs_sub_comm]; simpa only [Real.norm_eq_abs] using
      (norm_le_supNormIcc hcsT ht).trans (hγ θ_T hθ_T θs hθs)
  have hy_qT : ‖yVec θ_hat t - q_T t‖ ≤ C_NN * pseudoInv β (ε_τ + Δ_τ) + γ_τ := by
    rw [hq_T_eq t ht, norm_euclidScalarVec_sub]
    linarith [abs_sub_le (nnReadout θ_hat t) (nnReadout θs t) (nnReadout θ_T t)]
  have hqT_err : |F k (q_T t) - cHat t k| ≤ ε_opt := by
    simpa only [Real.norm_eq_abs] using (norm_le_supNormIcc hF_qT_c ht).trans
      ((supNormIcc_le_maxClusterSupErr hk T F cHat q_T).trans
        ((isOptimalClusterError_iff.mp hO).2 q_T hq_T).le)
  rw [Real.norm_eq_abs]; linarith [(hF_lip k _ _).trans (mul_le_mul_of_nonneg_left hy_qT hLp_nn),
    abs_sub_le (F k (yVec θ_hat t)) (F k (q_T t)) (cHat t k)]

/-- Sharp uncoupled specialization on `ParamInitEuclid (Fin N₁) (NNParamIdx N₁)` (`0 < τ ≤ T`). -/
theorem neural_net_extrapolation_error_bound_uncoupled_sharp {N₁ N k : ℕ}
    {a₁ a₂ a₃ a₄ τ T L_p Δ_τ γ_τ ε_opt ε_τ : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ T) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 < a₂) {F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ} {cHat : ℝ → ℕ → ℝ} {β : ℝ → ℝ}
    {Θ_hat : ParamInitEuclid (Fin N₁) (NNParamIdx N₁)} {q_τ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hinf : IsParamInferableAt 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄)
      (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) τ Θ_hat β)
    (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat)
      (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat) τ Δ_τ)
    (hγ : IsIndistinguishableGamma 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄)
      (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) τ T γ_τ)
    (hO : IsOptimalClusterError (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat)
      N T F cHat ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 T))
    (hΘ_hat : Θ_hat ∈ paramInitSet 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄))
    (hq_τ : q_τ ∈ bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 (logisticEuclidReadout N₁)
      (logisticEuclidSysTraj N₁) Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 (logisticEuclidReadout N₁)
        (logisticEuclidSysTraj N₁) Θ_hat t) - cHat t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (a₁ * Real.sqrt N₁ *
        ((Real.sqrt (a₂ ^ 2 + (1 / 4 : ℝ) ^ 2) / a₂) * (Real.exp (a₂ * T) - 1) + 1) +
        Real.sqrt (N₁ + 1)) + L_p * γ_τ + ε_opt :=
  extrapolation_error_bound_exact_euclid hτ0.le hτT ha₂
    (isLipschitzParamODE_logisticEuclid_sharp N₁ (hτ0.trans_le hτT) ha₁ ha₂.le)
    hinf hF hΔ hγ hO hc hΘ_hat hq_τ hfit hrange hk

private lemma mul_exp_sub_one_le {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) :
    c * (Real.exp u - 1) ≤ Real.exp (c * u) - 1 := by
  let g (s : ℝ) : ℝ := Real.exp (c * s) - 1 - c * (Real.exp s - 1)
  have hgd : ∀ s : ℝ, HasDerivAt g (c * Real.exp (c * s) - c * Real.exp s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ c * r) c s := by simpa using (hasDerivAt_id s).const_mul c
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (c * r)) (c * Real.exp (c * s)) s :=
      ((Real.hasDerivAt_exp (c * s)).comp s hlin).congr_deriv (mul_comm _ _)
    exact (h1.sub_const 1).sub (((Real.hasDerivAt_exp s).sub_const 1).const_mul c)
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ ↦ (hgd s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hgd s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hgd s).deriv, ← mul_sub]; have hs0 : 0 ≤ s := interior_subset hs
      exact mul_nonneg (by linarith)
        (sub_nonneg.mpr (Real.exp_le_exp.mpr (le_mul_of_one_le_left hs0 hc)))
  have h0 : g 0 ≤ g u := hmono le_rfl hu hu
  simp only [g, mul_zero, Real.exp_zero, sub_self] at h0; linarith

/-- Uncoupled specialization on `ParamInitEuclid` recovering Eq. `\eqref{eq:accuracy:neural_net}`
for all `2 ≤ N₁` directly from `extrapolation_error_bound_exact_euclid`. -/
theorem neural_net_extrapolation_error_bound_uncoupled {N₁ N k : ℕ} (hN₁ : 2 ≤ N₁)
    {a₁ a₂ a₃ a₄ τ T L_p Δ_τ γ_τ ε_opt ε_τ : ℝ} (hτ0 : 0 < τ) (hτT : τ ≤ T) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 < a₂) {F : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ} {cHat : ℝ → ℕ → ℝ} {β : ℝ → ℝ}
    {Θ_hat : ParamInitEuclid (Fin N₁) (NNParamIdx N₁)} {q_τ : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hinf : IsParamInferableAt 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄)
      (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) τ Θ_hat β)
    (hF : IsUniformClusterLipschitz F L_p)
    (hΔ : IsExtrapolationDelta (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat)
      (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat) τ Δ_τ)
    (hγ : IsIndistinguishableGamma 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄)
      (logisticEuclidReadout N₁) (logisticEuclidSysTraj N₁) τ T γ_τ)
    (hO : IsOptimalClusterError (bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ T) N T F cHat)
      N T F cHat ε_opt)
    (hc : ∀ k ∈ Finset.Icc 1 N, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 T))
    (hΘ_hat : Θ_hat ∈ paramInitSet 2 (nnInitBox N₁ a₄) (nnParamBox N₁ a₁ a₂ a₃ a₄))
    (hq_τ : q_τ ∈ bestParamSet (nnUncoupledExactClass N₁ a₁ a₂ a₃ a₄ τ) N τ F cHat)
    (hfit : supNormIcc 0 τ (fun t ↦ q_τ t - paramODEReadout 2 (logisticEuclidReadout N₁)
      (logisticEuclidSysTraj N₁) Θ_hat t) ≤ ε_τ)
    (hrange : ∃ r ≥ 0, ε_τ + Δ_τ ≤ β r) (hk : k ∈ Finset.Icc 1 N) :
    supNormIcc 0 T (fun t ↦ F k (paramODEReadout 2 (logisticEuclidReadout N₁)
        (logisticEuclidSysTraj N₁) Θ_hat t) - cHat t k) ≤
      L_p * pseudoInv β (ε_τ + Δ_τ) * (a₁ * Real.sqrt N₁ *
        (max a₂ (1 / 4) / a₂ * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) + 1) +
        Real.sqrt (N₁ + 1)) + L_p * γ_τ + ε_opt := by
  refine (neural_net_extrapolation_error_bound_uncoupled_sharp hτ0 hτT ha₁ ha₂ hinf hF hΔ hγ hO hc
    hΘ_hat hq_τ hfit hrange hk).trans ?_
  have hm0 : 0 ≤ max a₂ (1 / 4) := le_max_of_le_left ha₂.le
  have ha₂_sq : a₂ ^ 2 ≤ max a₂ (1 / 4) ^ 2 := (sq_le_sq₀ ha₂.le hm0).mpr (le_max_left _ _)
  have hq_sq : (1 / 4 : ℝ) ^ 2 ≤ max a₂ (1 / 4) ^ 2 :=
    (sq_le_sq₀ (by norm_num) hm0).mpr (le_max_right _ _)
  have hN2 : (2 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hsqrt_le : Real.sqrt (a₂ ^ 2 + (1 / 4 : ℝ) ^ 2) ≤ Real.sqrt N₁ * max a₂ (1 / 4) := by
    rw [← Real.sqrt_sq hm0, ← Real.sqrt_mul (Nat.cast_nonneg N₁)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT0 : 0 ≤ T := hτ0.le.trans hτT
  have hexp0 : 0 ≤ Real.exp (a₂ * T) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha₂.le hT0))
  have hinner : (Real.sqrt (a₂ ^ 2 + (1 / 4 : ℝ) ^ 2) / a₂) * (Real.exp (a₂ * T) - 1) ≤
      (max a₂ (1 / 4) / a₂) * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) := calc
    (Real.sqrt (a₂ ^ 2 + (1 / 4 : ℝ) ^ 2) / a₂) * (Real.exp (a₂ * T) - 1)
      ≤ ((Real.sqrt N₁ * max a₂ (1 / 4)) / a₂) * (Real.exp (a₂ * T) - 1) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsqrt_le ha₂.le) hexp0
    _ = (max a₂ (1 / 4) / a₂) * (Real.sqrt N₁ * (Real.exp (a₂ * T) - 1)) := by ring
    _ ≤ (max a₂ (1 / 4) / a₂) * (Real.exp (a₂ * Real.sqrt N₁ * T) - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hm0 ha₂.le)
        simpa [mul_left_comm (Real.sqrt N₁) a₂ T, mul_assoc] using
          mul_exp_sub_one_le (c := Real.sqrt N₁) (Real.one_le_sqrt.mpr (by linarith))
            (mul_nonneg ha₂.le hT0)
  have hcoeff_nn : 0 ≤ L_p * pseudoInv β (ε_τ + Δ_τ) * (a₁ * Real.sqrt N₁) :=
    mul_nonneg (mul_nonneg (isUniformClusterLipschitz_iff.mp hF).1 (pseudoInv_nonneg β _))
      (mul_nonneg ha₁ (Real.sqrt_nonneg N₁))
  nlinarith

/-! ### 3. Sigmoid Predictive Network Physics-Prior Satisfaction -/

private lemma hasDerivAt_deriv_sigmoid (z : ℝ) :
    HasDerivAt (deriv Real.sigmoid) (iteratedDeriv 2 Real.sigmoid z) z := by
  have hfun : deriv Real.sigmoid = fun u ↦ Real.sigmoid u * (1 - Real.sigmoid u) :=
    funext Real.deriv_sigmoid_apply
  rw [hfun, Real.iteratedDeriv_two_sigmoid_eq]
  convert (Real.hasDerivAt_sigmoid z).mul ((Real.hasDerivAt_sigmoid z).const_sub 1) using 1; ring

private lemma hasDerivAt_iteratedDeriv_two_sigmoid (z : ℝ) :
    HasDerivAt (iteratedDeriv 2 Real.sigmoid) (iteratedDeriv 3 Real.sigmoid z) z := by
  have hfun : iteratedDeriv 2 Real.sigmoid = fun u ↦
      (Real.sigmoid u * (1 - Real.sigmoid u)) * (1 - 2 * Real.sigmoid u) :=
    funext Real.iteratedDeriv_two_sigmoid_eq
  rw [hfun, Real.iteratedDeriv_three_sigmoid_eq]
  have hd1 := (Real.hasDerivAt_sigmoid z).mul ((Real.hasDerivAt_sigmoid z).const_sub 1)
  have hd2 := ((Real.hasDerivAt_sigmoid z).const_mul 2).const_sub 1
  convert hd1.mul hd2 using 1; dsimp only [Pi.mul_apply]; ring

private lemma sigmoid_ge_eight_ninths_of_ge_three {z : ℝ} (hz : 3 ≤ z) :
    8 / 9 ≤ Real.sigmoid z := by
  have he3 : (8 : ℝ) ≤ Real.exp 3 := by
    have hp := pow_le_pow_left₀ (by norm_num)
      (by linarith [Real.add_one_le_exp 1] : (2 : ℝ) ≤ Real.exp 1) 3
    rw [← Real.exp_nat_mul] at hp; norm_num at hp; exact hp
  have hez : (8 : ℝ) ≤ Real.exp z := he3.trans (Real.exp_le_exp.mpr hz)
  have hprod : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hneg : Real.exp (-z) ≤ 1 / 8 := by nlinarith [Real.exp_pos (-z)]
  rw [Real.sigmoid_def, le_inv_comm₀ (by norm_num) (by positivity)]; linarith

/-- Any width-`N₁` sigmoid predictive network `logisticODEReadout W₂ W₁ b₂ b₁` with `W₂, W₁ ≥ 0`,
`∃ j₀, 0 < W₂ j₀ ∧ 0 < W₁ j₀`, and `b₁ j ≥ 3` satisfies `HasAlternatingThreeDerivsOn` on
`[0, ∞)`. -/
theorem hasAlternatingThreeDerivsOn_logisticODEReadout_Ici {N₁ : ℕ} {W₂ W₁ : Fin N₁ → ℝ}
    {b₂ : ℝ} {b₁ : Fin N₁ → ℝ} (hpos : ∃ j₀ : Fin N₁, 0 < W₂ j₀ ∧ 0 < W₁ j₀)
    (hW₂ : ∀ j, 0 ≤ W₂ j) (hW₁ : ∀ j, 0 ≤ W₁ j) (hb₁ : ∀ j, 3 ≤ b₁ j) :
    HasAlternatingThreeDerivsOn (logisticODEReadout W₂ W₁ b₂ b₁) (Set.Ici 0) := by
  let y := logisticODEReadout W₂ W₁ b₂ b₁
  have hlin : ∀ (j : Fin N₁) (t : ℝ), HasDerivAt (fun s ↦ W₁ j * s + b₁ j) (W₁ j) t := fun j t ↦ by
    simpa using ((hasDerivAt_id t).const_mul (W₁ j)).add_const (b₁ j)
  have hd1 : ∀ t : ℝ, HasDerivAt y
      (∑ j : Fin N₁, W₂ j * (W₁ j * deriv Real.sigmoid (W₁ j * t + b₁ j))) t := fun t ↦ by
    rw [show y = fun s ↦ ∑ j : Fin N₁, W₂ j * Real.sigmoid (W₁ j * s + b₁ j) + b₂ from
      funext (logisticODEReadout_def W₂ W₁ b₂ b₁)]
    have hds : ∀ j : Fin N₁, HasDerivAt (fun s ↦ Real.sigmoid (W₁ j * s + b₁ j))
        (W₁ j * deriv Real.sigmoid (W₁ j * t + b₁ j)) t := fun j ↦ by
      have hs : HasDerivAt Real.sigmoid (deriv Real.sigmoid (W₁ j * t + b₁ j))
          (W₁ j * t + b₁ j) := by
        rw [Real.deriv_sigmoid_apply]; exact Real.hasDerivAt_sigmoid _
      exact (hs.comp t (hlin j t)).congr_deriv (mul_comm _ _)
    simpa using (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hds j).const_mul (W₂ j)).add_const b₂
  have hd1_eq : deriv y = fun t ↦
      ∑ j : Fin N₁, W₂ j * (W₁ j * deriv Real.sigmoid (W₁ j * t + b₁ j)) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv y)
      (∑ j : Fin N₁, W₂ j * (W₁ j ^ 2 * iteratedDeriv 2 Real.sigmoid (W₁ j * t + b₁ j))) t :=
    fun t ↦ by
      rw [hd1_eq]; refine HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ?_
      have hc := (hasDerivAt_deriv_sigmoid (W₁ j * t + b₁ j)).comp t (hlin j t)
      exact ((hc.const_mul (W₁ j)).const_mul (W₂ j)).congr_deriv (by ring)
  have hd2_eq : iteratedDeriv 2 y = fun t ↦
      ∑ j : Fin N₁, W₂ j * (W₁ j ^ 2 * iteratedDeriv 2 Real.sigmoid (W₁ j * t + b₁ j)) := by
    ext t; rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2 t).deriv]
  have hd3 : ∀ t : ℝ, HasDerivAt (iteratedDeriv 2 y)
      (∑ j : Fin N₁, W₂ j * (W₁ j ^ 3 * iteratedDeriv 3 Real.sigmoid (W₁ j * t + b₁ j))) t :=
    fun t ↦ by
      rw [hd2_eq]; refine HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ ?_
      have hc := (hasDerivAt_iteratedDeriv_two_sigmoid (W₁ j * t + b₁ j)).comp t (hlin j t)
      exact ((hc.const_mul (W₁ j ^ 2)).const_mul (W₂ j)).congr_deriv (by ring)
  obtain ⟨j₀, hW₂₀, hW₁₀⟩ := hpos
  refine hasAlternatingThreeDerivsOn_iff.mpr fun t (ht : 0 ≤ t) ↦ ?_
  have hs_signs : ∀ j, 0 < deriv Real.sigmoid (W₁ j * t + b₁ j) ∧
      iteratedDeriv 2 Real.sigmoid (W₁ j * t + b₁ j) < 0 ∧
      0 < iteratedDeriv 3 Real.sigmoid (W₁ j * t + b₁ j) := fun j ↦ by
    let z := W₁ j * t + b₁ j; let s := Real.sigmoid z
    have hs89 : 8 / 9 ≤ s := sigmoid_ge_eight_ninths_of_ge_three
      (by linarith [mul_nonneg (hW₁ j) ht, hb₁ j])
    have hs_prod : 0 < s * (1 - s) :=
      mul_pos (Real.sigmoid_pos z) (sub_pos.mpr (Real.sigmoid_lt_one z))
    refine ⟨Real.deriv_sigmoid_pos z, ?_, ?_⟩
    · rw [Real.iteratedDeriv_two_sigmoid_eq]; exact mul_neg_of_pos_of_neg hs_prod (by linarith)
    · rw [Real.iteratedDeriv_three_sigmoid_eq]
      exact mul_pos hs_prod (by nlinarith [sq_nonneg (s - 1 / 2)])
  have hd3t : iteratedDeriv 3 y t =
      ∑ j : Fin N₁, W₂ j * (W₁ j ^ 3 * iteratedDeriv 3 Real.sigmoid (W₁ j * t + b₁ j)) := by
    rw [iteratedDeriv_succ, (hd3 t).deriv]
  have hd2t : iteratedDeriv 2 y t =
      ∑ j : Fin N₁, W₂ j * (W₁ j ^ 2 * iteratedDeriv 2 Real.sigmoid (W₁ j * t + b₁ j)) :=
    congrFun hd2_eq t
  change 0 < deriv y t ∧ iteratedDeriv 2 y t < 0 ∧ 0 < iteratedDeriv 3 y t
  rw [(hd1 t).deriv, hd2t, hd3t]
  refine ⟨Finset.sum_pos' (fun j _ ↦ mul_nonneg (hW₂ j)
      (mul_nonneg (hW₁ j) (hs_signs j).1.le)) ⟨j₀, Finset.mem_univ j₀,
      mul_pos hW₂₀ (mul_pos hW₁₀ (hs_signs j₀).1)⟩, ?_,
    Finset.sum_pos' (fun j _ ↦ mul_nonneg (hW₂ j)
      (mul_nonneg (pow_nonneg (hW₁ j) 3) (hs_signs j).2.2.le)) ⟨j₀, Finset.mem_univ j₀,
      mul_pos hW₂₀ (mul_pos (pow_pos hW₁₀ 3) (hs_signs j₀).2.2)⟩⟩
  have hpos_neg : 0 < ∑ j : Fin N₁, -(W₂ j * (W₁ j ^ 2 *
      iteratedDeriv 2 Real.sigmoid (W₁ j * t + b₁ j))) :=
    Finset.sum_pos' (fun j _ ↦ neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hW₂ j)
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hs_signs j).2.1.le)))
      ⟨j₀, Finset.mem_univ j₀, neg_pos.mpr (mul_neg_of_pos_of_neg hW₂₀
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hW₁₀) (hs_signs j₀).2.1))⟩
  rw [Finset.sum_neg_distrib] at hpos_neg; linarith

/-- Restriction of `hasAlternatingThreeDerivsOn_logisticODEReadout_Ici` to `Set.Icc 0 T`. -/
theorem hasAlternatingThreeDerivsOn_logisticODEReadout {N₁ : ℕ} {W₂ W₁ : Fin N₁ → ℝ}
    {b₂ T : ℝ} {b₁ : Fin N₁ → ℝ} (hpos : ∃ j₀ : Fin N₁, 0 < W₂ j₀ ∧ 0 < W₁ j₀)
    (hW₂ : ∀ j, 0 ≤ W₂ j) (hW₁ : ∀ j, 0 ≤ W₁ j) (hb₁ : ∀ j, 3 ≤ b₁ j) :
    HasAlternatingThreeDerivsOn (logisticODEReadout W₂ W₁ b₂ b₁) (Set.Icc 0 T) :=
  (hasAlternatingThreeDerivsOn_logisticODEReadout_Ici hpos hW₂ hW₁ hb₁).mono Set.Icc_subset_Ici_self

/-- Sigmoid predictive networks with `W₂, W₁ ≥ 0`, active `j₀`, and `b₁ ≥ 3` achieve
`derivPenaltyLoss C₁ C₂ C₃ T … = 0` on `[0, T]` (`0 ≤ T`). -/
theorem derivPenaltyLoss_logisticODEReadout_eq_zero (C₁ C₂ C₃ : ℝ) {N₁ : ℕ} {W₂ W₁ : Fin N₁ → ℝ}
    {b₂ T : ℝ} {b₁ : Fin N₁ → ℝ} (hT : 0 ≤ T) (hpos : ∃ j₀ : Fin N₁, 0 < W₂ j₀ ∧ 0 < W₁ j₀)
    (hW₂ : ∀ j, 0 ≤ W₂ j) (hW₁ : ∀ j, 0 ≤ W₁ j) (hb₁ : ∀ j, 3 ≤ b₁ j) :
    derivPenaltyLoss C₁ C₂ C₃ T (logisticODEReadout W₂ W₁ b₂ b₁) = 0 :=
  derivPenaltyLoss_eq_zero_of_hasAlternatingThreeDerivsOn C₁ C₂ C₃ hT
    (hasAlternatingThreeDerivsOn_logisticODEReadout hpos hW₂ hW₁ hb₁)

/-! ### 4. End-to-End Multi-Cluster Smoluchowski and Width-5 Neuro-Integrator Cascade -/

/-- Exact non-constant `N = 2` dimer trajectory `c₁(t) = 0`, `c₂(t) = (1 + t)⁻¹` for the truncated
unit-kernel Smoluchowski system. -/
noncomputable def dimerUnitTruncSol (t : ℝ) (k : ℕ) : ℝ :=
  if k = 2 then (1 + t)⁻¹ else 0

/-- `dimerUnitTruncSol` solves `IsTruncSmoluchowskiSolOn unitDiscreteKernel 2` on `[0, T]` with
positive initial mass `2` and non-constant evolution. -/
theorem isTruncSmoluchowskiSolOn_unit_dimer (T : ℝ) :
    truncTotalMass 2 (dimerUnitTruncSol 0) = 2 ∧
      dimerUnitTruncSol 0 2 ≠ dimerUnitTruncSol 1 2 ∧
      IsTruncSmoluchowskiSolOn unitDiscreteKernel 2 dimerUnitTruncSol T := by
  refine ⟨?_, by simp [dimerUnitTruncSol], isTruncSmoluchowskiSolOn_iff.mpr fun k hk t ht ↦ ?_⟩
  · rw [truncTotalMass_def, show Finset.Icc 1 2 = {1, 2} by decide]; simp [dimerUnitTruncSol]
  · have hk12 : k = 1 ∨ k = 2 := by obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk; omega
    rcases hk12 with rfl | rfl
    · have hfun : (fun s ↦ dimerUnitTruncSol s 1) = fun _ ↦ 0 := by ext s; simp [dimerUnitTruncSol]
      rw [hfun, truncSmoluchowskiOp_def, discreteGainOp_one, truncLossOp_def]
      simpa [dimerUnitTruncSol] using hasDerivWithinAt_const t (Set.Icc 0 T) (0 : ℝ)
    · have hfun : (fun s ↦ dimerUnitTruncSol s 2) = fun s ↦ (1 + s)⁻¹ := by
        ext s; simp [dimerUnitTruncSol]
      have hgain : discreteGainOp unitDiscreteKernel (dimerUnitTruncSol t) 2 = 0 := by
        rw [discreteGainOp_def]; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun p hp ↦ ?_)
        obtain ⟨hp_anti, hp1, hp2⟩ := Finset.mem_filter.mp hp
        have hp_eq : p.1 = 1 := by have := Finset.mem_antidiagonal.mp hp_anti; omega
        simp [dimerUnitTruncSol, hp_eq]
      have hloss : truncLossOp unitDiscreteKernel 2 (dimerUnitTruncSol t) 2 = ((1 + t)⁻¹) ^ 2 := by
        rw [truncLossOp_def, show Finset.Icc 1 2 = {1, 2} by decide]; simp [dimerUnitTruncSol, sq]
      rw [hfun, truncSmoluchowskiOp_def, hgain, hloss, zero_sub]
      have h1t : 0 < 1 + t := by linarith [ht.1]
      refine (((hasDerivAt_id t).const_add 1).inv h1t.ne').hasDerivWithinAt.congr_deriv ?_
      dsimp only [id]; field_simp [h1t.ne']

/-- End-to-end neuro-integrator scaling map `F(k, q)` reconstructing cluster density `k` via
`restoreB B₀ (min (q 0) M_u)`, `reluParamNet1 W₀ · (Real.log ε)`, and `expCutoffInverse ε`. -/
noncomputable def cascadeScaling (ε W₀ B₀ M_u : ℝ) (k : ℕ) (q : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  expCutoffInverse ε ((reluParamNet1 W₀ (restoreB B₀ (min (q 0) M_u)) (Real.log ε)).realize
    relu (fun _ ↦ (k : ℝ)) 0)

/-- `cascadeScaling` is strictly positive and globally `IsUniformClusterLipschitz` across all
`k`. -/
theorem isUniformClusterLipschitz_cascadeScaling {ε W₀ B₀ M_u : ℝ} (hε : 0 < ε) (hW₀ : 0 ≤ W₀)
    (hB₀ : 0 < B₀) :
    (∀ (k : ℕ) (q : EuclideanSpace ℝ (Fin 1)), 0 < cascadeScaling ε W₀ B₀ M_u k q) ∧
      IsUniformClusterLipschitz (cascadeScaling ε W₀ B₀ M_u)
        (Real.exp (W₀ * (B₀ * Real.exp M_u) + Real.log ε) * (W₀ * (B₀ * Real.exp M_u))) := by
  refine ⟨fun _ _ ↦ expCutoffInverse_pos hε _, isUniformClusterLipschitz_iff.mpr ⟨by positivity,
    fun k q₁ q₂ ↦ ?_⟩⟩
  let B (q : EuclideanSpace ℝ (Fin 1)) := restoreB B₀ (min (q 0) M_u)
  let z (q : EuclideanSpace ℝ (Fin 1)) := W₀ * relu (-(k : ℝ) + B q) + Real.log ε
  have hz_le : ∀ q, z q ≤ W₀ * (B₀ * Real.exp M_u) + Real.log ε := fun q ↦ by
    have hB_le : B q ≤ B₀ * Real.exp M_u := by
      dsimp [B]; rw [restoreB_def]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (min_le_right _ _)) hB₀.le
    have hr_le : relu (-(k : ℝ) + B q) ≤ B₀ * Real.exp M_u := by
      rw [relu_def]; exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    dsimp [z]; exact add_le_add_left (mul_le_mul_of_nonneg_left hr_le hW₀) _
  have hB_lip : |B q₁ - B q₂| ≤ (B₀ * Real.exp M_u) * ‖q₁ - q₂‖ := by
    have hexp : ∀ u₁ u₂, u₁ ≤ M_u → u₂ ≤ M_u → |Real.exp u₁ - Real.exp u₂| ≤
        Real.exp M_u * |u₁ - u₂| := fun u₁ u₂ hu₁ hu₂ ↦ by
      simpa [Real.norm_eq_abs] using (convex_Iic M_u).norm_image_sub_le_of_norm_deriv_le
        (fun _ _ ↦ Real.differentiableAt_exp)
        (fun x hx ↦ by
          rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
          exact Real.exp_le_exp.mpr hx) hu₂ hu₁
    have hmin_lip : |min (q₁ 0) M_u - min (q₂ 0) M_u| ≤ ‖q₁ - q₂‖ := by
      have hstep : |min (q₁ 0) M_u - min (q₂ 0) M_u| ≤ |q₁ 0 - q₂ 0| := by
        have habs := abs_nonneg (q₁ 0 - q₂ 0)
        rcases le_total (q₁ 0) M_u with h1 | h1 <;> rcases le_total (q₂ 0) M_u with h2 | h2
        · rw [min_eq_left h1, min_eq_left h2]
        · rw [min_eq_left h1, min_eq_right h2, abs_le]
          exact ⟨by linarith [neg_le_abs (q₁ 0 - q₂ 0)], by linarith [le_abs_self (q₁ 0 - q₂ 0)]⟩
        · rw [min_eq_right h1, min_eq_left h2, abs_le]
          exact ⟨by linarith [neg_le_abs (q₁ 0 - q₂ 0)], by linarith [le_abs_self (q₁ 0 - q₂ 0)]⟩
        · rw [min_eq_right h1, min_eq_right h2, sub_self, abs_zero]; exact habs
      refine hstep.trans_eq ?_
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
        Real.sqrt_sq_eq_abs, abs_abs]
    dsimp [B]; rw [restoreB_def, restoreB_def, ← mul_sub, abs_mul, abs_of_pos hB₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hexp _ _ (min_le_right _ _) (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left hmin_lip (Real.exp_nonneg M_u))) hB₀.le
  have hz_lip : |z q₁ - z q₂| ≤ (W₀ * (B₀ * Real.exp M_u)) * ‖q₁ - q₂‖ := by
    have hr_lip : |relu (-(k : ℝ) + B q₁) - relu (-(k : ℝ) + B q₂)| ≤ |B q₁ - B q₂| := by
      rw [relu_def, relu_def]
      simpa using abs_max_sub_max_le_abs (-(k : ℝ) + B q₁) (-(k : ℝ) + B q₂) 0
    dsimp [z]; rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_nonneg hW₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hr_lip.trans hB_lip) hW₀
  change |expCutoffInverse ε _ - expCutoffInverse ε _| ≤ _
  rw [realize_reluParamNet1, realize_reluParamNet1]
  exact (abs_expCutoffInverse_sub_le hε (hz_le q₁) (hz_le q₂)).trans
    ((mul_le_mul_of_nonneg_left hz_lip (Real.exp_nonneg _)).trans_eq (mul_assoc _ _ _).symm)

private lemma sum_sq_le_sq_sum_fin5 {g : Fin 5 → ℝ} (hg : ∀ j, 0 ≤ g j) :
    ∑ j : Fin 5, g j ^ 2 ≤ (∑ j : Fin 5, g j) ^ 2 := by
  have hs : ∀ s : Finset (Fin 5), ∑ j ∈ s, g j ^ 2 ≤ (∑ j ∈ s, g j) ^ 2 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hs0 : 0 ≤ ∑ j ∈ s, g j := Finset.sum_nonneg fun j _ ↦ hg j
      rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith [hg a, ih]
  exact hs Finset.univ

private lemma deriv_sigmoid_four_mul_norm_le {θ' : EuclideanSpace ℝ (NNParamIdx 5)}
    (hθ' : θ' ∈ nnParamBox 5 1 1 1 3) :
    let θ_hat := packNNParam (fun _ : Fin 5 ↦ 1) (fun _ ↦ 1) 1 (fun _ ↦ 3)
    deriv Real.sigmoid 4 * ‖θ_hat - θ'‖ ≤ nnReadout θ_hat 1 - nnReadout θ' 1 := by
  intro θ_hat; let c₀ := deriv Real.sigmoid 4
  obtain ⟨hW₂, hW₁, hb₂, hb₁⟩ := mem_nnParamBox_iff.mp hθ'
  have hc₀_pos : 0 < c₀ := Real.deriv_sigmoid_pos 4
  have hc₀_le1 : c₀ ≤ 1 := (Real.deriv_sigmoid_le_quarter 4).trans (by norm_num)
  have hc₀_le_s4 : c₀ ≤ Real.sigmoid (-4) := by
    have hexp : Real.exp 4 * Real.exp (-4) = 1 := by rw [← Real.exp_add]; norm_num
    have h1sub : 1 - Real.sigmoid 4 = Real.sigmoid (-4) := by
      rw [Real.sigmoid_def, Real.sigmoid_def, neg_neg]
      have h1 : 0 < 1 + Real.exp (-4) := by positivity
      have h2 : 0 < 1 + Real.exp 4 := by positivity
      field_simp; linarith
    dsimp [c₀]; rw [Real.deriv_sigmoid_apply, h1sub]
    nlinarith [Real.sigmoid_lt_one 4, Real.sigmoid_pos (-4)]
  have hmvt : ∀ z ∈ Set.Icc (-4 : ℝ) 4, c₀ * (4 - z) ≤ Real.sigmoid 4 - Real.sigmoid z := by
    let g (x : ℝ) := Real.sigmoid x - c₀ * x
    have hgd : ∀ x : ℝ, HasDerivAt g (deriv Real.sigmoid x - c₀) x := fun x ↦ by
      have hs : HasDerivAt Real.sigmoid (deriv Real.sigmoid x) x := by
        rw [Real.deriv_sigmoid_apply]; exact Real.hasDerivAt_sigmoid x
      exact hs.sub (by simpa using (hasDerivAt_id x).const_mul c₀)
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (-4) 4)
      (fun x _ ↦ (hgd x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hgd x).differentiableAt.differentiableWithinAt) fun x hx ↦ by
        rw [(hgd x).deriv, sub_nonneg]; have hxIcc := interior_subset hx
        have hanti := Real.deriv_sigmoid_strictAntiOn_Ici.antitoneOn (abs_nonneg x)
          (by norm_num : (0 : ℝ) ≤ 4) (abs_le.mpr hxIcc)
        rcases le_total 0 x with h0 | h0
        · rwa [abs_of_nonneg h0] at hanti
        · rwa [abs_of_nonpos h0, Real.deriv_sigmoid_even] at hanti
    intro z hz; have hle := hmono hz ⟨by norm_num, le_rfl⟩ hz.2; dsimp [g] at hle; linarith
  have hterm : ∀ j : Fin 5, c₀ * (|1 - nnParamW₂ θ' j| + |1 - nnParamW₁ θ' j| +
      |3 - nnParamb₁ θ' j|) ≤ Real.sigmoid 4 -
        nnParamW₂ θ' j * Real.sigmoid (nnParamW₁ θ' j * 1 + nnParamb₁ θ' j) := fun j ↦ by
    let z := nnParamW₁ θ' j * 1 + nnParamb₁ θ' j
    have hz : z ∈ Set.Icc (-4 : ℝ) 4 :=
      ⟨by dsimp [z]; linarith [(hW₁ j).1, (hb₁ j).1], by dsimp [z]; linarith [(hW₁ j).2, (hb₁ j).2]⟩
    have hs_lo : c₀ ≤ Real.sigmoid z := hc₀_le_s4.trans (Real.sigmoid_le hz.1)
    have hW₂_nn : 0 ≤ 1 - nnParamW₂ θ' j := by linarith [(hW₂ j).2]
    have hW₁_nn : 0 ≤ 1 - nnParamW₁ θ' j := by linarith [(hW₁ j).2]
    have hb₁_nn : 0 ≤ 3 - nnParamb₁ θ' j := by linarith [(hb₁ j).2]
    rw [abs_of_nonneg hW₂_nn, abs_of_nonneg hW₁_nn, abs_of_nonneg hb₁_nn]
    have hp1 : c₀ * (1 - nnParamW₂ θ' j) ≤ (1 - nnParamW₂ θ' j) * Real.sigmoid z := by nlinarith
    have hp2 : c₀ * ((1 - nnParamW₁ θ' j) + (3 - nnParamb₁ θ' j)) ≤
        Real.sigmoid 4 - Real.sigmoid z := by
      rw [show (1 - nnParamW₁ θ' j) + (3 - nnParamb₁ θ' j) = 4 - z by dsimp [z]; ring]
      exact hmvt z hz
    linarith
  have hb₂_nn : 0 ≤ 1 - nnParamb₂ θ' := by linarith [hb₂.2]
  have hb₂_le : c₀ * |1 - nnParamb₂ θ'| ≤ 1 - nnParamb₂ θ' := by
    rw [abs_of_nonneg hb₂_nn]; nlinarith
  have hnorm_l1 : ‖θ_hat - θ'‖ ≤ |1 - nnParamb₂ θ'| + ∑ j : Fin 5,
      (|1 - nnParamW₂ θ' j| + |1 - nnParamW₁ θ' j| + |3 - nnParamb₁ θ' j|) := by
    let sW₂ := ∑ j : Fin 5, |1 - nnParamW₂ θ' j|; let sW₁ := ∑ j : Fin 5, |1 - nnParamW₁ θ' j|
    let sb₁ := ∑ j : Fin 5, |3 - nnParamb₁ θ' j|; let sb₂ := |1 - nnParamb₂ θ'|
    have hsW₂ : 0 ≤ sW₂ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsW₁ : 0 ≤ sW₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsb₁ : 0 ≤ sb₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hsb₂ : 0 ≤ sb₂ := abs_nonneg _
    have h1 := sum_sq_le_sq_sum_fin5 (g := fun j ↦ |1 - nnParamW₂ θ' j|) (fun _ ↦ abs_nonneg _)
    have h2 := sum_sq_le_sq_sum_fin5 (g := fun j ↦ |1 - nnParamW₁ θ' j|) (fun _ ↦ abs_nonneg _)
    have h3 := sum_sq_le_sq_sum_fin5 (g := fun j ↦ |3 - nnParamb₁ θ' j|) (fun _ ↦ abs_nonneg _)
    simp only [sq_abs] at h1 h2 h3
    have hsq : ‖θ_hat - θ'‖ ^ 2 ≤ (sb₂ + (sW₂ + sW₁ + sb₁)) ^ 2 := by
      rw [norm_sub_nnParam_sq]
      simp only [θ_hat, nnParamW₂_packNNParam, nnParamW₁_packNNParam, nnParamb₂_packNNParam,
        nnParamb₁_packNNParam]
      have hb₂_sq : (1 - nnParamb₂ θ') ^ 2 = sb₂ ^ 2 := (sq_abs _).symm
      nlinarith
    have hle := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    simpa [sW₂, sW₁, sb₁, sb₂, Finset.sum_add_distrib] using hle
  have hsum_le := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hterm j
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at hsum_le
  have hy_diff : nnReadout θ_hat 1 - nnReadout θ' 1 = (1 - nnParamb₂ θ') +
      (∑ _j : Fin 5, Real.sigmoid 4 -
        ∑ j : Fin 5, nnParamW₂ θ' j * Real.sigmoid (nnParamW₁ θ' j * 1 + nnParamb₁ θ' j)) := by
    simp only [nnReadout, logisticODEReadout_def, θ_hat, nnParamW₂_packNNParam,
      nnParamW₁_packNNParam, nnParamb₂_packNNParam, nnParamb₁_packNNParam, one_mul]
    norm_num; ring
  rw [hy_diff]; nlinarith

/-- End-to-end cascade theorem coupling the non-constant `N = 2` Smoluchowski solution
`dimerUnitTruncSol`, `cascadeScaling` (`restoreB` + `reluParamNet1` + `expCutoffInverse`), and a
width-5 (`N₁ = 5`) sigmoid predictive network jointly inhabiting `HasAlternatingThreeDerivsOn`
(`derivPenaltyLoss = 0`) and all hypotheses of Corollary 1
(`neural_net_extrapolation_error_bound`). -/
theorem exists_smoluchowski_neuro_integrator_cascade :
    let cHat := dimerUnitTruncSol
    let F := cascadeScaling (1 / 10) 1 1 6
    ∃ (θ_star θ_hat : EuclideanSpace ℝ (NNParamIdx 5)) (β : ℝ → ℝ) (L_p ε_opt ε_τ : ℝ),
      truncTotalMass 2 (cHat 0) = 2 ∧ cHat 0 2 ≠ cHat 1 2 ∧
      IsTruncSmoluchowskiSolOn unitDiscreteKernel 2 cHat 2 ∧
      (∀ θ ∈ nnParamBox 5 1 1 1 3, ∀ (t : ℝ) (k : ℕ),
        F k (euclidScalarVec (nnReadout θ t)) = expCutoffInverse (1 / 10)
          ((reluParamNet1 1 (restoreB 1 (nnReadout θ t)) (Real.log (1 / 10))).realize
            relu (fun _ ↦ (k : ℝ)) 0)) ∧
      HasAlternatingThreeDerivsOn (nnReadout θ_hat) (Set.Icc 0 2) ∧
      (∀ C₁ C₂ C₃ : ℝ, derivPenaltyLoss C₁ C₂ C₃ 2 (nnReadout θ_hat) = 0) ∧
      θ_star ∈ nnParamBox 5 1 1 1 3 ∧
      (∀ θ ∈ nnParamBox 5 1 1 1 3,
        maxClusterSupErr 2 1 F cHat (fun t ↦ euclidScalarVec (nnReadout θ_star t)) ≤
          maxClusterSupErr 2 1 F cHat (fun t ↦ euclidScalarVec (nnReadout θ t))) ∧
      θ_hat ∈ nnParamBox 5 1 1 1 3 ∧
      ε_τ = supNormIcc 0 1 (fun t ↦ nnReadout θ_star t - nnReadout θ_hat t) ∧
      (∀ r ≥ 0, 0 ≤ β r) ∧ StrictMonoOn β (Set.Ici 0) ∧
      (∀ θ' ∈ nnParamBox 5 1 1 1 3,
        β (Metric.infDist θ_hat (nnIndistinguishableSet 5 1 1 1 3 θ' 1)) ≤
          supNormIcc 0 1 (fun t ↦ nnReadout θ_hat t - nnReadout θ' t)) ∧
      (∃ r ≥ 0, ε_τ + 12 ≤ β r) ∧ IsUniformClusterLipschitz F L_p ∧
      IsExtrapolationDelta (bestParamSet (nnExactParamClass 5 1 1 1 3 1) 2 1 F cHat)
        (bestParamSet (nnExactParamClass 5 1 1 1 3 2) 2 2 F cHat) 1 12 ∧
      (∀ θ₁ ∈ nnParamBox 5 1 1 1 3, ∀ θ₂ ∈ nnIndistinguishableSet 5 1 1 1 3 θ₁ 1,
        supNormIcc 0 2 (fun t ↦ nnReadout θ₁ t - nnReadout θ₂ t) ≤ 12) ∧
      IsOptimalClusterError (bestParamSet (nnExactParamClass 5 1 1 1 3 2) 2 2 F cHat)
        2 2 F cHat ε_opt ∧
      ∀ k ∈ Finset.Icc 1 2,
        supNormIcc 0 2 (fun t ↦ F k (euclidScalarVec (nnReadout θ_hat t)) - cHat t k) ≤
          L_p * pseudoInv β (ε_τ + 12) * ((1 : ℝ) * Real.sqrt (5 : ℕ) *
            (max (1 : ℝ) (1 / 4) / 1 * (Real.exp (1 * Real.sqrt (5 : ℕ) * 2) - 1) + 1) +
            Real.sqrt ((5 : ℕ) + 1)) + L_p * 12 + ε_opt := by
  intro cHat F; have hdimer := isTruncSmoluchowskiSolOn_unit_dimer 2
  have hF_prop := isUniformClusterLipschitz_cascadeScaling (ε := 1 / 10) (W₀ := 1) (B₀ := 1)
    (M_u := 6) (by norm_num) zero_le_one zero_lt_one
  let L_p := Real.exp (1 * (1 * Real.exp 6) + Real.log (1 / 10)) * (1 * (1 * Real.exp 6))
  have hcHat_cont : ∀ k ∈ Finset.Icc 1 2, ContinuousOn (fun t ↦ cHat t k) (Set.Icc 0 2) := by
    intro k _; dsimp [cHat, dimerUnitTruncSol]; split_ifs
    · exact (continuousOn_const.add continuousOn_id).inv₀ fun t ht ↦ by dsimp; linarith [ht.1]
    · exact continuousOn_const
  obtain ⟨⟨θ_star, hθ_star, hθ_min⟩, _⟩ := nonempty_bestParamSet_nnExactParamClass
    (N₁ := 5) (N := 2) (by decide) (by decide) (a₁ := 1) (a₂ := 1) (a₃ := 1) (a₄ := 3) (τ := 1)
    zero_le_one zero_lt_one zero_le_one (by norm_num) zero_le_one hF_prop.2
    (fun k hk ↦ (hcHat_cont k hk).mono (Set.Icc_subset_Icc_right (by norm_num)))
  obtain ⟨_, q_T, hq_T⟩ := nonempty_bestParamSet_nnExactParamClass
    (N₁ := 5) (N := 2) (by decide) (by decide) (a₁ := 1) (a₂ := 1) (a₃ := 1) (a₄ := 3) (τ := 2)
    zero_le_one zero_lt_one zero_le_one (by norm_num) (by norm_num) hF_prop.2 hcHat_cont
  let θ_hat := packNNParam (fun _ : Fin 5 ↦ 1) (fun _ ↦ 1) 1 (fun _ ↦ 3)
  have hθ_hat : θ_hat ∈ nnParamBox 5 1 1 1 3 := by
    rw [mem_nnParamBox_iff]; simp only [θ_hat, nnParamW₂_packNNParam, nnParamW₁_packNNParam,
      nnParamb₂_packNNParam, nnParamb₁_packNNParam]
    exact ⟨fun _ ↦ ⟨by norm_num, le_rfl⟩, fun _ ↦ ⟨by norm_num, le_rfl⟩,
      ⟨by norm_num, le_rfl⟩, fun _ ↦ ⟨by norm_num, le_rfl⟩⟩
  let β (r : ℝ) := deriv Real.sigmoid 4 * r
  let ε_opt := maxClusterSupErr 2 2 F cHat q_T
  let ε_τ := supNormIcc 0 1 fun t ↦ nnReadout θ_star t - nnReadout θ_hat t
  have hy_bdd : ∀ θ ∈ nnParamBox 5 1 1 1 3, ∀ t : ℝ, |nnReadout θ t| ≤ 6 := fun θ hθ t ↦ by
    obtain ⟨hW₂, _, hb₂, _⟩ := mem_nnParamBox_iff.mp hθ
    rw [nnReadout, logisticODEReadout_def]
    have hsum : |∑ j : Fin 5, nnParamW₂ θ j * Real.sigmoid (nnParamW₁ θ j * t + nnParamb₁ θ j)| ≤
        ∑ _j : Fin 5, (1 : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_of_pos (Real.sigmoid_pos _)]
        exact (mul_le_mul (abs_le.mpr (hW₂ j)) (Real.sigmoid_le_one _) (Real.sigmoid_pos _).le
          zero_le_one).trans_eq (one_mul 1))
    have h5 : (∑ _j : Fin 5, (1 : ℝ)) = 5 := by norm_num
    linarith [abs_le.mpr hb₂, abs_add_le (∑ j : Fin 5, nnParamW₂ θ j *
      Real.sigmoid (nnParamW₁ θ j * t + nnParamb₁ θ j)) (nnParamb₂ θ)]
  have hβ_mono : StrictMonoOn β (Set.Ici 0) := fun _ _ _ _ hlt ↦
    mul_lt_mul_of_pos_left hlt (Real.deriv_sigmoid_pos 4)
  have hβ_inf : ∀ θ' ∈ nnParamBox 5 1 1 1 3,
      β (Metric.infDist θ_hat (nnIndistinguishableSet 5 1 1 1 3 θ' 1)) ≤
        supNormIcc 0 1 (fun t ↦ nnReadout θ_hat t - nnReadout θ' t) := fun θ' hθ' ↦ by
    have hd_le : Metric.infDist θ_hat (nnIndistinguishableSet 5 1 1 1 3 θ' 1) ≤ ‖θ_hat - θ'‖ := by
      simpa [dist_eq_norm] using
        Metric.infDist_le_dist_of_mem (self_mem_nnIndistinguishableSet hθ' 1)
    have h1 := (mul_le_mul_of_nonneg_left hd_le (Real.deriv_sigmoid_pos 4).le).trans
      (deriv_sigmoid_four_mul_norm_le hθ')
    have hcy : ContinuousOn (fun t ↦ nnReadout θ_hat t - nnReadout θ' t) (Set.Icc 0 1) :=
      ((continuous_logisticODEReadout _ _ _ _).sub
        (continuous_logisticODEReadout _ _ _ _)).continuousOn
    exact h1.trans ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using norm_le_supNormIcc hcy ⟨zero_le_one, le_rfl⟩))
  have hΔ : IsExtrapolationDelta (bestParamSet (nnExactParamClass 5 1 1 1 3 1) 2 1 F cHat)
      (bestParamSet (nnExactParamClass 5 1 1 1 3 2) 2 2 F cHat) 1 12 := by
    refine isExtrapolationDelta_iff.mpr ⟨by norm_num, fun q₁ hq₁ q₂ hq₂ ↦ ?_⟩
    obtain ⟨hq₁c, θ₁, hθ₁, hq₁_eq⟩ := mem_nnExactParamClass_iff.mp (mem_bestParamSet_iff.mp hq₁).1
    obtain ⟨hq₂c, θ₂, hθ₂, hq₂_eq⟩ := mem_nnExactParamClass_iff.mp (mem_bestParamSet_iff.mp hq₂).1
    have hcq : ContinuousOn (fun t ↦ q₁ t - q₂ t) (Set.Icc 0 1) :=
      hq₁c.sub (hq₂c.mono (Set.Icc_subset_Icc_right (by norm_num)))
    refine (supNormIcc_le_iff zero_le_one hcq).mpr fun t ht ↦ ?_
    rw [hq₁_eq t ht, hq₂_eq t ⟨ht.1, ht.2.trans (by norm_num)⟩, norm_euclidScalarVec_sub]
    linarith [abs_sub (nnReadout θ₁ t) (nnReadout θ₂ t), hy_bdd θ₁ hθ₁ t, hy_bdd θ₂ hθ₂ t]
  have hγ : ∀ θ₁ ∈ nnParamBox 5 1 1 1 3, ∀ θ₂ ∈ nnIndistinguishableSet 5 1 1 1 3 θ₁ 1,
      supNormIcc 0 2 (fun t ↦ nnReadout θ₁ t - nnReadout θ₂ t) ≤ 12 := fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
    have hcy : ContinuousOn (fun t ↦ nnReadout θ₁ t - nnReadout θ₂ t) (Set.Icc 0 2) :=
      ((continuous_logisticODEReadout _ _ _ _).sub
        (continuous_logisticODEReadout _ _ _ _)).continuousOn
    refine (supNormIcc_le_iff (by norm_num) hcy).mpr fun t _ ↦ ?_
    rw [Real.norm_eq_abs]
    linarith [abs_sub (nnReadout θ₁ t) (nnReadout θ₂ t), hy_bdd θ₁ hθ₁ t,
      hy_bdd θ₂ (mem_nnIndistinguishableSet_iff.mp hθ₂).1 t]
  have hO : IsOptimalClusterError (bestParamSet (nnExactParamClass 5 1 1 1 3 2) 2 2 F cHat)
      2 2 F cHat ε_opt := isOptimalClusterError_iff.mpr
    ⟨⟨q_T, hq_T⟩, fun q hq ↦ maxClusterSupErr_eq_of_mem_bestParamSet hq hq_T⟩
  have hrange : ∃ r ≥ 0, ε_τ + 12 ≤ β r := by
    let r := max 0 ((ε_τ + 12) / deriv Real.sigmoid 4)
    refine ⟨r, le_max_left _ _, ?_⟩
    have hm := mul_le_mul_of_nonneg_left (le_max_right 0 ((ε_τ + 12) / deriv Real.sigmoid 4))
      (Real.deriv_sigmoid_pos 4).le
    rwa [mul_div_cancel₀ _ (Real.deriv_sigmoid_pos 4).ne'] at hm
  have hpos_hat : ∃ j₀ : Fin 5, 0 < nnParamW₂ θ_hat j₀ ∧ 0 < nnParamW₁ θ_hat j₀ :=
    ⟨0, by simp [θ_hat], by simp [θ_hat]⟩
  have halt := hasAlternatingThreeDerivsOn_logisticODEReadout (b₂ := nnParamb₂ θ_hat)
    (b₁ := nnParamb₁ θ_hat) (T := 2) hpos_hat
    (fun j ↦ by simp [θ_hat]) (fun j ↦ by simp [θ_hat])
    (fun j ↦ by simp only [θ_hat, nnParamb₁_packNNParam, le_rfl])
  refine ⟨θ_star, θ_hat, β, L_p, ε_opt, ε_τ, hdimer.1, hdimer.2.1, hdimer.2.2,
    fun θ hθ t k ↦ ?_, halt, fun C₁ C₂ C₃ ↦ derivPenaltyLoss_eq_zero_of_hasAlternatingThreeDerivsOn
      C₁ C₂ C₃ (by norm_num) halt,
    hθ_star, hθ_min, hθ_hat, rfl, fun _ hr ↦ mul_nonneg (Real.deriv_sigmoid_pos 4).le hr,
    hβ_mono, hβ_inf, hrange, hF_prop.2, hΔ, hγ, hO, fun k hk ↦
      neural_net_extrapolation_error_bound (by decide) zero_le_one (by norm_num) zero_lt_one
        hθ_star hθ_min hθ_hat le_rfl hβ_mono hβ_inf hrange hF_prop.2 hΔ hγ hO hcHat_cont hk⟩
  dsimp [F, cascadeScaling]
  rw [realize_reluParamNet1, realize_reluParamNet1, euclidScalarVec_apply,
    min_eq_left (abs_le.mp (hy_bdd θ hθ t)).2]

end Papers.arxiv_2312_06857
