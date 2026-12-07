module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_08431.RolloutTail

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2303_08431.SphericalStokes
import Papers.arxiv_2303_08431.VectorConcentration

/-!
# Zeroth-Order Policy Gradient Estimation Guarantee (Lemma 6.12)

This module proves the high-probability zeroth-order policy gradient estimation guarantee
(Lemma 6.12) from Section 6.7 of `arXiv:2303.08431v5`, combining the localized spherical Stokes
bias bound `e₁`, the empirical sphere-average concentration `e₂`, the conditional rollout
concentration `e₄`, and the finite-horizon truncation bias `e₅`.

## Main declarations

* `Papers.arxiv_2303_08431.zoGradEst_error_bound`: high-probability estimation guarantee
  `‖zoGradEst - gradC K‖_F ≤ e_grad` with probability at least `1 - ν`.

## Source correspondence

* `arxiv.tex`, Section 6.7, Lemma 6.12
  (`\label{lemma: estimation C(K)}`, lines 1241--1314), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_08431

/-! ### 4b. High-Probability Zeroth-Order Gradient Estimation Bound (Lemma 6.12) -/

section Lemma612

/-- **Lemma 6.12 (`\label{lemma: estimation C(K)}`, `arxiv.tex:1243-1313`)**:
High-probability zeroth-order policy gradient estimation guarantee for Algorithm 1.
Given local `h`-smoothness and trajectory decay on `Lambda (linK A B C Q R) δ` (`δ ≤ 1`), a
policy `K ∈ Lambda (linK A B C Q R) (2 * δ / 3)`, smoothing radius
`0 < r ≤ min (δ / 3) (e_grad / (3 * h))`, horizon
`T ≥ (1 - ρ₁)⁻¹ * log (6 * policyDim p n d * C_max / (e_grad * r))`, and `J` mutually independent
rollout sample pairs `(U j, x₀ j) ∼ (policySphereMeasure p n d r).prod μ₀` with
`J ≥ (policyDim p n d)^2 / (e_grad^2 * r^2) * log (4 * policyDim p n d / ν) *
  max (36 * (costFun Kstar + 2 * h * δ^2)^2) (144 * C_max^2)`,
the zeroth-order estimator `zoGradEst` satisfies `‖zoGradEst - gradC K‖_F ≤ e_grad` with
probability at least `1 - ν`. -/
theorem zoGradEst_error_bound {n p d J : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' c₁ ρ₁ D₀ σ_x δ h e_grad ν r : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hD : 1 ≤ policyDim p n d) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1) (hh_pos : 0 < h)
    (he : 0 < e_grad) (hν : ν ∈ Ioo (0 : ℝ) 1)
    {K Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hK : K ∈ Lambda (linK A B C Q R) (2 * δ / 3))
    (hKstar : Kstar ∈ Lambda (linK A B C Q R) (δ / 3))
    (hgrad_star : gradC Kstar = 0)
    (hC_cont : ContinuousOn (costFun μ₀ A B C Q R φ) (Lambda (linK A B C Q R) δ))
    (hC_deriv : ∀ K' ∈ interior (Lambda (linK A B C Q R) δ),
      HasFDerivAt (costFun μ₀ A B C Q R φ) (policyInnerCLM (gradC K')) K')
    (hgrad_lip : ∀ K₁ ∈ Lambda (linK A B C Q R) δ, ∀ K₂ ∈ Lambda (linK A B C Q R) δ,
      ‖gradC K₁ - gradC K₂‖ ≤ h * ‖K₁ - K₂‖)
    (htraj : ∀ K' ∈ Lambda (linK A B C Q R) δ, ∀ x₀, ‖x₀‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖)
    (hr_pos : 0 < r) (hr_le : r ≤ min (δ / 3) (e_grad / (3 * h)))
    {T : ℕ}
    (hT : (1 / (1 - ρ₁)) * Real.log (6 * (policyDim p n d : ℝ) *
      C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) ≤ (T : ℝ))
    (hJ_ge : ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim p n d : ℝ) / ν) *
        max (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2) ^ 2)
          (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ))
    {U : Fin J → Ω → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {x₀ : Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (h_ind : iIndepFun (fun j ω ↦ (U j ω, x₀ j ω)) P)
    (h_law : ∀ j, HasLaw (fun ω ↦ (U j ω, x₀ j ω))
      ((policySphereMeasure p n d r).prod μ₀) P) :
    1 - ν ≤ P.real {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) -
      gradC K‖ ≤ e_grad} := by
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hInit).1
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hae_x₀ : ∀ᵐ x ∂μ₀, ‖x‖ ≤ D₀ := (initDistrAssump_iff.mp hInit).2.2.2.1
  let E := PolicyEuclid p n d
  have hE_fin : Module.finrank ℝ E = policyDim p n d := finrank_policyEuclid p n d
  have hD_E : 1 ≤ Module.finrank ℝ E := by rw [hE_fin]; exact hD
  have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  let μE : Measure E := sphereMeasure E r
  have : IsProbabilityMeasure μE := isProbabilityMeasure_sphereMeasure E r
  have : IsProbabilityMeasure (policySphereMeasure p n d r) :=
    isProbabilityMeasure_policySphereMeasure hD r
  let toMat := euclidToPolicyMatCLM p n d
  let toEuc : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → E := policyMatToEuclid
  let toEucCLM : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ →L[ℝ] E :=
    LinearMap.toContinuousLinearMap
      ({ toFun := toEuc
         map_add' := policyMatToEuclid_add
         map_smul' := policyMatToEuclid_smul } :
        Matrix (Fin p) (Fin n ⊕ Fin d) ℝ →ₗ[ℝ] E)
  have htoMat_toEuc : ∀ M, toMat (toEuc M) = M := fun M ↦ by
    simp only [toMat, toEuc, euclidToPolicyMatCLM_apply, euclidToPolicyMat_policyMatToEuclid]
  have htoEuc_toMat : ∀ x : E, toEuc (toMat x) = x := fun x ↦ by
    simp only [toMat, toEuc, euclidToPolicyMatCLM_apply, policyMatToEuclid_euclidToPolicyMat]
  have hnorm_toEuc : ∀ M, ‖toEuc M‖ = ‖M‖ := norm_policyMatToEuclid
  have hnorm_toMat : ∀ x : E, ‖toMat x‖ = ‖x‖ := fun x ↦ by
    simp only [toMat, euclidToPolicyMatCLM_apply, norm_euclidToPolicyMat]
  let Cmax : ℝ := C_max c₁ ρ₁ (Gamma A B C Q R) D₀
  have hΓ1 : 1 ≤ Gamma A B C Q R := one_le_gamma A B C Q R
  have hCmax_pos : 0 < Cmax := by
    rw [show Cmax = C_max c₁ ρ₁ (Gamma A B C Q R) D₀ from rfl, C_max_def]
    have : 0 < 1 - ρ₁ := sub_pos.2 hρ₁.2
    positivity
  have hD_pos : (0 : ℝ) < policyDim p n d := Nat.cast_pos.2 (by omega)
  have hr_δ : r ≤ δ / 3 := hr_le.trans (min_le_left _ _)
  have hr_e : r ≤ e_grad / (3 * h) := hr_le.trans (min_le_right _ _)
  have hlog_pos : 0 < Real.log (4 * (policyDim p n d : ℝ) / ν) := by
    refine Real.log_pos ?_
    rw [one_lt_div hν.1]
    have hD1 : (1 : ℝ) ≤ policyDim p n d := Nat.one_le_cast.2 hD
    nlinarith [hν.2]
  have hJ_36_e2 : 36 * ((((policyDim p n d : ℝ) / r) *
      (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2)) / e_grad) ^ 2 *
      Real.log (4 * (policyDim p n d : ℝ) / ν) ≤ (J : ℝ) := by
    have hmax := le_max_left (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2) ^ 2)
      (144 * Cmax ^ 2)
    have hle := (mul_le_mul_of_nonneg_left hmax (by positivity :
      (0 : ℝ) ≤ ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
        Real.log (4 * (policyDim p n d : ℝ) / ν))).trans hJ_ge
    have heq : 36 * ((((policyDim p n d : ℝ) / r) *
        (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2)) / e_grad) ^ 2 *
        Real.log (4 * (policyDim p n d : ℝ) / ν) =
        ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
          Real.log (4 * (policyDim p n d : ℝ) / ν) *
          (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2) ^ 2) := by
      ring
    rw [heq]; exact hle
  have hJ_144 : 144 * (((policyDim p n d : ℝ) / r * Cmax) / e_grad) ^ 2 *
      Real.log (4 * (policyDim p n d : ℝ) / ν) ≤ (J : ℝ) := by
    have hmax := le_max_right (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2) ^ 2)
      (144 * Cmax ^ 2)
    have hle := (mul_le_mul_of_nonneg_left hmax (by positivity :
      (0 : ℝ) ≤ ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
        Real.log (4 * (policyDim p n d : ℝ) / ν))).trans hJ_ge
    have heq : 144 * (((policyDim p n d : ℝ) / r * Cmax) / e_grad) ^ 2 *
        Real.log (4 * (policyDim p n d : ℝ) / ν) =
        ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
          Real.log (4 * (policyDim p n d : ℝ) / ν) * (144 * Cmax ^ 2) := by ring
    rw [heq]; exact hle
  have hJ_pos : 0 < J := by
    have hpos_real : (0 : ℝ) < J := (by positivity :
      (0 : ℝ) < 144 * (((policyDim p n d : ℝ) / r * Cmax) / e_grad) ^ 2 *
        Real.log (4 * (policyDim p n d : ℝ) / ν)).trans_le hJ_144
    exact Nat.cast_pos.1 hpos_real
  -- Euclidean representations `K_E`, `Kstar_E`, `fE`, `gE`
  let K_E : E := toEuc K
  let Kstar_E : E := toEuc Kstar
  let fE : E → ℝ := fun x ↦ costFun μ₀ A B C Q R φ (toMat x)
  let gE : E → E := fun x ↦ toEuc (gradC (toMat x))
  have hcb_sub_mat : closedBall K r ⊆ Lambda (linK A B C Q R) δ := fun K' hK' ↦ by
    rw [mem_lambda_iff]
    rw [mem_closedBall, dist_eq_norm] at hK'
    have hKn := mem_lambda_iff.1 hK
    calc ‖K' - linK A B C Q R‖ = ‖(K' - K) + (K - linK A B C Q R)‖ := by abel_nf
      _ ≤ ‖K' - K‖ + ‖K - linK A B C Q R‖ := norm_add_le _ _
      _ ≤ r + 2 * δ / 3 := add_le_add hK' hKn
      _ ≤ δ := by linarith
  have hcb_sub : ∀ x ∈ closedBall K_E r, toMat x ∈ Lambda (linK A B C Q R) δ := fun x hx ↦ by
    refine hcb_sub_mat ?_
    rw [mem_closedBall, dist_eq_norm] at hx ⊢
    rw [← htoMat_toEuc K, ← map_sub toMat, hnorm_toMat]
    exact hx
  have hb_sub : ∀ x ∈ ball K_E r, toMat x ∈ interior (Lambda (linK A B C Q R) δ) := fun x hx ↦ by
    have hsub : ball K r ⊆ interior (Lambda (linK A B C Q R) δ) :=
      interior_maximal (ball_subset_closedBall.trans hcb_sub_mat) isOpen_ball
    refine hsub ?_
    rw [mem_ball, dist_eq_norm] at hx ⊢
    rw [← htoMat_toEuc K, ← map_sub toMat, hnorm_toMat]
    exact hx
  have hfE_cont : ContinuousOn fE (closedBall K_E r) :=
    hC_cont.comp toMat.continuous.continuousOn hcb_sub
  have hgE_cont : ContinuousOn gE (closedBall K_E r) := by
    refine Metric.continuousOn_iff.2 fun x₁ hx₁ ε hε ↦
      ⟨ε / h, div_pos hε hh_pos, fun x₂ hx₂ hd ↦ ?_⟩
    rw [dist_eq_norm] at hd ⊢
    have hdiff : gE x₂ - gE x₁ = toEuc (gradC (toMat x₂) - gradC (toMat x₁)) :=
      (policyMatToEuclid_sub _ _).symm
    rw [hdiff, hnorm_toEuc]
    calc ‖gradC (toMat x₂) - gradC (toMat x₁)‖
        ≤ h * ‖toMat x₂ - toMat x₁‖ := hgrad_lip _ (hcb_sub x₂ hx₂) _ (hcb_sub x₁ hx₁)
      _ = h * ‖x₂ - x₁‖ := by rw [← map_sub toMat, hnorm_toMat]
      _ < h * (ε / h) := mul_lt_mul_of_pos_left hd hh_pos
      _ = ε := mul_div_cancel₀ _ hh_pos.ne'
  have hfE_deriv : ∀ x ∈ ball K_E r, HasFDerivAt fE (innerSL ℝ (gE x)) x := fun x hx ↦ by
    have hcomp := (hC_deriv (toMat x) (hb_sub x hx)).comp x toMat.hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext w
    change (policyInnerCLM (gradC (toMat x)) ∘L toMat) w = ⟪gE x, w⟫_ℝ
    rw [ContinuousLinearMap.comp_apply, policyInnerCLM_apply]
    have htrace : ((gradC (toMat x))ᵀ * toMat w).trace =
        ∑ i : Fin p, ∑ j : Fin n ⊕ Fin d, gradC (toMat x) i j * w (i, j) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        toMat, euclidToPolicyMatCLM_apply, euclidToPolicyMat_apply]
      exact Finset.sum_comm
    have hinner : ⟪gE x, w⟫_ℝ =
        ∑ i : Fin p, ∑ j : Fin n ⊕ Fin d, gradC (toMat x) i j * w (i, j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [gE, toEuc, policyMatToEuclid_apply]
      rw [mul_comm]
    rw [htrace, hinner]
  have hgE_lip : ∀ y ∈ closedBall K_E r, ‖gE y - gE K_E‖ ≤ h * ‖y - K_E‖ := fun y hy ↦ by
    have hdiff : gE y - gE K_E = toEuc (gradC (toMat y) - gradC (toMat K_E)) :=
      (policyMatToEuclid_sub _ _).symm
    rw [hdiff, hnorm_toEuc]
    calc ‖gradC (toMat y) - gradC (toMat K_E)‖
        ≤ h * ‖toMat y - toMat K_E‖ := hgrad_lip _ (hcb_sub y hy) _ (hcb_sub K_E
            (mem_closedBall_self hr_pos.le))
      _ = h * ‖y - K_E‖ := by rw [← map_sub toMat, hnorm_toMat]
  -- Term e₁: localized spherical Stokes bias `‖g_rE - gE K_E‖ ≤ h * r ≤ e_grad / 3`
  let g_rE : E := ∫ u, (((policyDim p n d : ℝ) / r ^ 2) * fE (K_E + u)) • u ∂μE
  have he1_le : ‖g_rE - gE K_E‖ ≤ e_grad / 3 := by
    have hstokes := integral_sphereMeasure_eq_uniformBallMeasure (E := E) hr_pos hfE_cont hgE_cont
      hfE_deriv
    have hbias := localized_spherical_stokes_bias_le (E := E) hr_pos hfE_cont hgE_cont hfE_deriv
      hgE_lip
    have hstokes' := localized_spherical_stokes (E := E) hr_pos hfE_cont hgE_cont hfE_deriv
    have hgr_eq : g_rE = ∫ s : sphere (0 : E) 1,
        (((Module.finrank ℝ E : ℝ) / r) * fE (K_E + r • (s : E))) • (s : E)
        ∂TauCeti.Probability.uniformSphereMeasure E := by
      simp only [g_rE, μE]
      rw [← hE_fin, hstokes, ← hstokes']
    rw [hgr_eq]
    calc ‖(∫ s : sphere (0 : E) 1,
            (((Module.finrank ℝ E : ℝ) / r) * fE (K_E + r • (s : E))) • (s : E)
            ∂TauCeti.Probability.uniformSphereMeasure E) - gE K_E‖
        ≤ h * r := hbias
      _ ≤ h * (e_grad / (3 * h)) := mul_le_mul_of_nonneg_left hr_e hh_pos.le
      _ = e_grad / 3 := by have hh_ne : h ≠ 0 := hh_pos.ne'; field_simp
  -- Pull back sample pairs `U j` to EuclideanSpace `UE j := toEuc ∘ U j`
  let UE : Fin J → Ω → E := fun j ω ↦ toEuc (U j ω)
  have hU_law_mat : ∀ j, HasLaw (U j) (policySphereMeasure p n d r) P := fun j ↦ by
    have hfst : HasLaw (Prod.fst : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ ×
        EuclideanSpace ℝ (Fin n) → _) (policySphereMeasure p n d r)
        ((policySphereMeasure p n d r).prod μ₀) :=
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
    exact hfst.comp (h_law j)
  have htoEuc_meas : Measurable toEuc := toEucCLM.continuous.measurable
  have htoMat_meas : Measurable toMat := toMat.continuous.measurable
  have hUE_law : ∀ j, HasLaw (UE j) μE P := fun j ↦ by
    refine ⟨htoEuc_meas.comp_aemeasurable (hU_law_mat j).aemeasurable, ?_⟩
    have hmap := (hU_law_mat j).map_eq
    change (P.map (toEuc ∘ U j)) = μE
    rw [← AEMeasurable.map_map_of_aemeasurable htoEuc_meas.aemeasurable
        (hU_law_mat j).aemeasurable, hmap, policySphereMeasure_def,
      ← euclidToPolicyMatCLM_def p n d, Measure.map_map htoEuc_meas htoMat_meas]
    have hcomp : (toEuc ∘ toMat) = id := funext htoEuc_toMat
    rw [hcomp, Measure.map_id]
  have hUXE_law : ∀ j, HasLaw (fun ω ↦ (UE j ω, x₀ j ω)) (μE.prod μ₀) P := fun j ↦ by
    have hpair_meas : Measurable (Prod.map toEuc (id : EuclideanSpace ℝ (Fin n) → _)) :=
      htoEuc_meas.prodMap measurable_id
    refine ⟨hpair_meas.comp_aemeasurable (h_law j).aemeasurable, ?_⟩
    have hmap := (h_law j).map_eq
    change P.map ((Prod.map toEuc id) ∘ fun ω ↦ (U j ω, x₀ j ω)) = μE.prod μ₀
    rw [← AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable (h_law j).aemeasurable,
      hmap, policySphereMeasure_def, ← euclidToPolicyMatCLM_def p n d]
    change Measure.map (Prod.map toEuc id) ((μE.map toMat).prod μ₀) = μE.prod μ₀
    rw [← Measure.map_prod_map (μE.map toMat) μ₀ htoEuc_meas measurable_id,
      Measure.map_map htoEuc_meas htoMat_meas, Measure.map_id]
    have hcomp : (toEuc ∘ toMat) = id := funext htoEuc_toMat
    rw [hcomp, Measure.map_id]
  have hUXE_ind : iIndepFun (fun j ω ↦ (UE j ω, x₀ j ω)) P :=
    h_ind.comp (fun _ p ↦ (toEuc p.1, p.2))
      (fun _ ↦ (htoEuc_meas.comp measurable_fst).prodMk measurable_snd)
  -- Term e₂: concentration of `(1/J) ∑ (D̂/r^2) fE(K_E + UE j) UE j` around `g_rE`
  let Ψ : E → E := fun u ↦ (((policyDim p n d : ℝ) / r ^ 2) * fE (K_E + u)) • u
  have hU_ae : ∀ᵐ u ∂μE, ‖u‖ = r := ae_norm_eq_of_sphereMeasure (E := E) hr_pos.le
  have hΨ_cont_cb : ContinuousOn Ψ (closedBall (0 : E) r) :=
    (continuousOn_const.mul (hfE_cont.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ by
      change K_E + u ∈ closedBall K_E r
      rw [mem_closedBall, dist_self_add_left]
      exact mem_closedBall_zero_iff.1 hu)).smul continuousOn_id
  let Ψ0 : E → E :=
    let _ : DecidablePred (· ∈ closedBall (0 : E) r) := Classical.decPred _
    (closedBall (0 : E) r).piecewise Ψ 0
  have hΨ0_meas : Measurable Ψ0 := by
    classical
    intro t ht
    let s : Set E := closedBall (0 : E) r
    have hs_closed : IsClosed s := isClosed_closedBall
    have hpre : Ψ0 ⁻¹' t =
        ((↑) '' ((s.domRestrict Ψ) ⁻¹' t)) ∪ (if (0 : E) ∈ t then sᶜ else ∅) := by
      ext u
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists,
        Set.domRestrict_apply, exists_and_right, exists_eq_right]
      by_cases hu : u ∈ closedBall (0 : E) r
      · have hpw : Ψ0 u = Ψ u := Set.piecewise_eq_of_mem _ _ _ hu
        by_cases h0 : (0 : E) ∈ t <;> simp [s, hu, h0, hpw]
      · have hpw : Ψ0 u = 0 := Set.piecewise_eq_of_notMem _ _ _ hu
        by_cases h0 : (0 : E) ∈ t <;> simp [s, hu, h0, hpw]
    rw [hpre]
    refine MeasurableSet.union ?_ ?_
    · have hmt : MeasurableSet ((s.domRestrict Ψ) ⁻¹' t) := hΨ_cont_cb.domRestrict.measurable ht
      exact hs_closed.isClosedEmbedding_subtypeVal.measurableEmbedding.measurableSet_image.mpr hmt
    · split_ifs
      · exact hs_closed.measurableSet.compl
      · exact MeasurableSet.empty
  have hUE_ind : iIndepFun UE P := hUXE_ind.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  let Y : Fin J → Ω → E := fun j ω ↦ Ψ (UE j ω)
  let Y0 : Fin J → Ω → E := fun j ω ↦ Ψ0 (UE j ω)
  have hY0_ind : iIndepFun Y0 P := hUE_ind.comp (fun _ ↦ Ψ0) (fun _ ↦ hΨ0_meas)
  have hY0_meas : ∀ j, AEMeasurable (Y0 j) P := fun j ↦
    hΨ0_meas.comp_aemeasurable (hUE_law j).aemeasurable
  have hUE_ae_mem : ∀ j, ∀ᵐ ω ∂P, UE j ω ∈ closedBall (0 : E) r := fun j ↦ by
    have hae_ball : ∀ᵐ u ∂μE, u ∈ closedBall (0 : E) r :=
      hU_ae.mono fun u hu ↦ by rw [mem_closedBall_zero_iff, hu]
    have hset : MeasurableSet (closedBall (0 : E) r) := measurableSet_closedBall
    rw [← (hUE_law j).map_eq, ae_iff] at hae_ball
    rw [ae_iff]
    change P (UE j ⁻¹' (closedBall (0 : E) r)ᶜ) = 0
    rw [← Measure.map_apply_of_aemeasurable (hUE_law j).aemeasurable hset.compl]
    exact hae_ball
  have hY_eq_ae : ∀ j, Y j =ᵐ[P] Y0 j := fun j ↦
    (hUE_ae_mem j).mono fun ω hω ↦ by simp [Y, Y0, Ψ0, hω]
  have hΨ_eq_ae : Ψ =ᵐ[μE] Ψ0 :=
    hU_ae.mono fun u hu ↦ by
      have hm : u ∈ closedBall (0 : E) r := by rw [mem_closedBall_zero_iff, hu]
      simp [Ψ0, hm]
  -- Bound on `costFun K' ≤ costFun Kstar + 2 * h * δ^2` for `K' ∈ Lambda Klin δ` via FTC on `E`
  have hC_bound : ∀ K' ∈ Lambda (linK A B C Q R) δ,
      costFun μ₀ A B C Q R φ K' ≤ costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2 := by
    intro K' hK'
    have hKKstar_norm : ‖K' - Kstar‖ ≤ 2 * δ := by
      have h1 := mem_lambda_iff.1 hK'
      have h2 := (mem_lambda_iff.1 hKstar).trans (by linarith : δ / 3 ≤ δ)
      calc ‖K' - Kstar‖ = ‖(K' - linK A B C Q R) - (Kstar - linK A B C Q R)‖ := by abel_nf
        _ ≤ ‖K' - linK A B C Q R‖ + ‖Kstar - linK A B C Q R‖ := norm_sub_le _ _
        _ ≤ δ + δ := add_le_add h1 h2
        _ = 2 * δ := by ring
    let γ : ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ := fun t ↦ Kstar + t • (K' - Kstar)
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Lambda (linK A B C Q R) δ := fun t ht ↦ by
      rw [mem_lambda_iff]
      have h1 := (mem_lambda_iff.1 hKstar).trans (by linarith : δ / 3 ≤ δ)
      have h2 := mem_lambda_iff.1 hK'
      have heq : γ t - linK A B C Q R =
          (1 - t) • (Kstar - linK A B C Q R) + t • (K' - linK A B C Q R) := by
        dsimp [γ]; module
      rw [heq]
      calc ‖(1 - t) • (Kstar - linK A B C Q R) + t • (K' - linK A B C Q R)‖
          ≤ (1 - t) * ‖Kstar - linK A B C Q R‖ + t * ‖K' - linK A B C Q R‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2),
              Real.norm_of_nonneg ht.1]
        _ ≤ (1 - t) * δ + t * δ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2))
              (mul_le_mul_of_nonneg_left h2 ht.1)
        _ = δ := by ring
    have hγ_int : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∈ interior (Lambda (linK A B C Q R) δ) := fun t ht ↦ by
      have h1 := mem_lambda_iff.1 hKstar
      have h2 := mem_lambda_iff.1 hK'
      have heq : γ t - linK A B C Q R =
          (1 - t) • (Kstar - linK A B C Q R) + t • (K' - linK A B C Q R) := by
        dsimp [γ]; module
      have hstrict : ‖γ t - linK A B C Q R‖ < δ := by
        rw [heq]
        calc ‖(1 - t) • (Kstar - linK A B C Q R) + t • (K' - linK A B C Q R)‖
            ≤ (1 - t) * ‖Kstar - linK A B C Q R‖ + t * ‖K' - linK A B C Q R‖ := by
              refine (norm_add_le _ _).trans ?_
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2.le),
                Real.norm_of_nonneg ht.1.le]
          _ ≤ (1 - t) * (δ / 3) + t * δ :=
              add_le_add (mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 ht.2.le))
                (mul_le_mul_of_nonneg_left h2 ht.1.le)
          _ < (1 - t) * δ + t * δ :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith) (sub_pos.2 ht.2)) le_rfl
          _ = δ := by ring
      rw [lambda_def]
      exact ball_subset_interior_closedBall (by simpa [mem_ball, dist_eq_norm] using hstrict)
    let g : ℝ → ℝ := fun t ↦ costFun μ₀ A B C Q R φ (γ t)
    have hg_cont : ContinuousOn g (Icc 0 1) :=
      hC_cont.comp (continuousOn_const.add (continuousOn_id.smul continuousOn_const)) hγ_mem
    have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
        HasDerivAt g ⟪toEuc (gradC (γ t)), toEuc (K' - Kstar)⟫_ℝ t := fun t ht ↦ by
      have hγ_d : HasDerivAt γ (K' - Kstar) t := by
        have h1 := ((hasDerivAt_id t).smul_const (K' - Kstar)).const_add Kstar
        rwa [one_smul] at h1
      have hd := (hC_deriv (γ t) (hγ_int t ht)).comp_hasDerivAt t hγ_d
      refine hd.congr_deriv ?_
      change policyInnerCLM (gradC (γ t)) (K' - Kstar) = ⟪toEuc (gradC (γ t)), toEuc (K' - Kstar)⟫_ℝ
      rw [policyInnerCLM_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [toEuc, policyMatToEuclid_apply]
      rw [mul_comm]
    have hKstar_mem : Kstar ∈ Lambda (linK A B C Q R) δ :=
      mem_lambda_iff.2 ((mem_lambda_iff.1 hKstar).trans (by linarith))
    have hgrad_cont_all : ContinuousOn (fun M ↦ toEuc (gradC M)) (Lambda (linK A B C Q R) δ) := by
      refine Metric.continuousOn_iff.2 fun K₁ hK₁ ε hε ↦
        ⟨ε / h, div_pos hε hh_pos, fun K₂ hK₂ hdist ↦ ?_⟩
      rw [dist_eq_norm] at hdist ⊢
      have hdiff : toEuc (gradC K₂) - toEuc (gradC K₁) = toEuc (gradC K₂ - gradC K₁) :=
        (policyMatToEuclid_sub _ _).symm
      rw [hdiff, hnorm_toEuc]
      calc ‖gradC K₂ - gradC K₁‖ ≤ h * ‖K₂ - K₁‖ := hgrad_lip K₂ hK₂ K₁ hK₁
        _ < h * (ε / h) := mul_lt_mul_of_pos_left hdist hh_pos
        _ = ε := mul_div_cancel₀ _ hh_pos.ne'
    let gp : ℝ → ℝ := fun t ↦ ⟪toEuc (gradC (γ t)), toEuc (K' - Kstar)⟫_ℝ
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hgp_cont : ContinuousOn gp (Icc 0 1) :=
      (hgrad_cont_all.comp hγ_cont.continuousOn hγ_mem).inner continuousOn_const
    have hgp_int : IntervalIntegrable gp volume 0 1 :=
      hgp_cont.intervalIntegrable_of_Icc (by norm_num)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
      hg_cont hg_deriv hgp_int
    have hgp_le : ∀ t ∈ Icc (0 : ℝ) 1, gp t ≤ (4 * h * δ ^ 2) * t := fun t ht ↦ by
      have h1 := hgrad_lip (γ t) (hγ_mem t ht) Kstar hKstar_mem
      rw [hgrad_star, sub_zero] at h1
      have hgrad_bd : ‖toEuc (gradC (γ t))‖ ≤ h * (t * ‖K' - Kstar‖) := by
        rw [hnorm_toEuc]
        calc ‖gradC (γ t)‖ ≤ h * ‖γ t - Kstar‖ := h1
          _ = h * (t * ‖K' - Kstar‖) := by
              simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc gp t = ⟪toEuc (gradC (γ t)), toEuc (K' - Kstar)⟫_ℝ := rfl
        _ ≤ ‖toEuc (gradC (γ t))‖ * ‖toEuc (K' - Kstar)‖ := real_inner_le_norm _ _
        _ = ‖toEuc (gradC (γ t))‖ * ‖K' - Kstar‖ := by rw [hnorm_toEuc, hnorm_toEuc]
        _ ≤ (h * (t * ‖K' - Kstar‖)) * ‖K' - Kstar‖ :=
            mul_le_mul_of_nonneg_right hgrad_bd (norm_nonneg _)
        _ = h * ‖K' - Kstar‖ ^ 2 * t := by ring
        _ ≤ h * (2 * δ) ^ 2 * t :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hKKstar_norm 2)
                hh_pos.le) ht.1
        _ = (4 * h * δ ^ 2) * t := by ring
    have hrhs_int : IntervalIntegrable (fun t : ℝ ↦ (4 * h * δ ^ 2) * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hgp_int hrhs_int
      hgp_le
    have hid : ∫ t : ℝ in (0 : ℝ)..1, (4 * h * δ ^ 2) * t = 2 * h * δ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hg1 : g 1 = costFun μ₀ A B C Q R φ K' := by simp [g, γ]
    have hg0 : g 0 = costFun μ₀ A B C Q R φ Kstar := by simp [g, γ]
    linarith [hftc, hmono, hid, hg1, hg0]
  -- Now bound `e₂` via `measureReal_norm_avg_sub_mean_gt_le`
  have hQpsd : Q.PosSemidef := (costAssump_iff.mp hCost).2.1.posSemidef
  have hRpsd : R.PosSemidef := (costAssump_iff.mp hCost).2.2.1.posSemidef
  let M_e2 : ℝ := ((policyDim p n d : ℝ) / r) *
    (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2)
  have hM_e2_nn : 0 ≤ M_e2 := by
    have hcs : 0 ≤ costFun μ₀ A B C Q R φ Kstar := costFun_nonneg μ₀ A B C hQpsd hRpsd φ Kstar
    positivity
  have hY0_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Y0 j ω‖ ≤ M_e2 := fun j ↦
    (hUE_ae_mem j).mono fun ω hω ↦ by
      have hu_norm : ‖UE j ω‖ ≤ r := mem_closedBall_zero_iff.1 hω
      have hKu_mem : K + toMat (UE j ω) ∈ Lambda (linK A B C Q R) δ := by
        rw [← htoMat_toEuc K, ← map_add toMat]
        exact hcb_sub (K_E + UE j ω) (by rw [mem_closedBall, dist_self_add_left]; exact hu_norm)
      have hC_nn : 0 ≤ costFun μ₀ A B C Q R φ (K + toMat (UE j ω)) :=
        costFun_nonneg μ₀ A B C hQpsd hRpsd φ (K + toMat (UE j ω))
      have hC_ub := hC_bound (K + toMat (UE j ω)) hKu_mem
      have hcoeff : ((policyDim p n d : ℝ) / r ^ 2) *
          costFun μ₀ A B C Q R φ (K + toMat (UE j ω)) ≥ 0 := by positivity
      have hY0_eq : Y0 j ω = (((policyDim p n d : ℝ) / r ^ 2) *
          costFun μ₀ A B C Q R φ (K + toMat (UE j ω))) • UE j ω := by
        classical
        dsimp only [Y0, Ψ0]
        rw [Set.piecewise_eq_of_mem _ _ _ hω]
        simp only [Ψ, fE, K_E, map_add, htoMat_toEuc]
      rw [hY0_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcoeff]
      calc (((policyDim p n d : ℝ) / r ^ 2) *
              costFun μ₀ A B C Q R φ (K + toMat (UE j ω))) * ‖UE j ω‖
          ≤ (((policyDim p n d : ℝ) / r ^ 2) *
              (costFun μ₀ A B C Q R φ Kstar + 2 * h * δ ^ 2)) * r :=
            mul_le_mul (mul_le_mul_of_nonneg_left hC_ub (by positivity)) hu_norm (norm_nonneg _)
              (mul_nonneg (by positivity)
                (add_nonneg (costFun_nonneg μ₀ A B C hQpsd hRpsd φ Kstar) (by positivity)))
        _ = M_e2 := by dsimp [M_e2]; have hr_ne : r ≠ 0 := hr_pos.ne'; field_simp
  have hY0_mean_eq : ∀ j, ∫ ω', Y0 j ω' ∂P = g_rE := fun j ↦ by
    have hlaw_int : ∫ ω', Y0 j ω' ∂P = ∫ u, Ψ0 u ∂μE := by
      change ∫ ω', (Ψ0 ∘ UE j) ω' ∂P = ∫ u, Ψ0 u ∂μE
      exact (hUE_law j).integral_comp hΨ0_meas.aestronglyMeasurable
    rw [hlaw_int, ← integral_congr_ae hΨ_eq_ae]
  have hY0_same : ∀ j₁ j₂, ∫ ω', Y0 j₁ ω' ∂P = ∫ ω', Y0 j₂ ω' ∂P := fun j₁ j₂ ↦ by
    rw [hY0_mean_eq j₁, hY0_mean_eq j₂]
  have hJ_36_E :
      36 * (M_e2 / e_grad) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) ≤ (J : ℝ) := by
    rw [hE_fin]; exact hJ_36_e2
  have he2_prob : P.real {ω | e_grad / 3 <
      ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y0 j ω -
        (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y0 j ω' ∂P‖} ≤ ν / 2 :=
    measureReal_norm_avg_sub_mean_gt_le hY0_ind hY0_meas hM_e2_nn he hν hD_E hY0_bdd hY0_same
      hJ_36_E hJ_pos
  -- Term e₄: conditional rollout concentration via `measureReal_norm_rollout_centered_gt_le`
  let F_tr : E → EuclideanSpace ℝ (Fin n) → ℝ := fun u x ↦
    truncRolloutCost A B C Q R φ (K + toMat u) x T
  have hF_tr_cont : Continuous (Function.uncurry F_tr) := by
    change Continuous fun q : E × EuclideanSpace ℝ (Fin n) ↦
      truncRolloutCost A B C Q R φ (K + toMat q.1) q.2 T
    exact (continuous_truncRolloutCost_pair A B C Q R hFeat.continuous K T).comp
      ((toMat.continuous.comp continuous_fst).prodMk continuous_snd)
  have hF_tr_meas : Measurable (Function.uncurry F_tr) := hF_tr_cont.measurable
  have hU_bdd_ae : ∀ᵐ u ∂μE, ‖u‖ ≤ r := hU_ae.mono fun u hu ↦ hu.le
  have hF_tr_bdd : ∀ᵐ q ∂(μE.prod μ₀), 0 ≤ F_tr q.1 q.2 ∧ F_tr q.1 q.2 ≤ Cmax := by
    have hm1 : MeasurableSet {q : E × EuclideanSpace ℝ (Fin n) | ‖q.1‖ ≤ r} :=
      measurableSet_le (continuous_norm.measurable.comp measurable_fst) measurable_const
    have hU_prod : ∀ᵐ q ∂(μE.prod μ₀), ‖q.1‖ ≤ r :=
      (Measure.ae_prod_iff_ae_ae hm1).2 (hU_bdd_ae.mono fun u hu ↦ ae_of_all _ fun _ ↦ hu)
    have hm2 : MeasurableSet {q : E × EuclideanSpace ℝ (Fin n) | ‖q.2‖ ≤ D₀} :=
      measurableSet_le (continuous_norm.measurable.comp measurable_snd) measurable_const
    have hx_prod : ∀ᵐ q ∂(μE.prod μ₀), ‖q.2‖ ≤ D₀ :=
      (Measure.ae_prod_iff_ae_ae hm2).2 (Filter.Eventually.of_forall fun _ ↦ hae_x₀)
    refine (hU_prod.and hx_prod).mono fun q ⟨hu, hx⟩ ↦ ?_
    have hKu_mem : K + toMat q.1 ∈ Lambda (linK A B C Q R) δ := by
      rw [← htoMat_toEuc K, ← map_add toMat]
      exact hcb_sub (K_E + q.1) (by rw [mem_closedBall, dist_self_add_left]; exact hu)
    have hKu_ball : ‖(K + toMat q.1) - linK A B C Q R‖ ≤ 1 :=
      (mem_lambda_iff.1 hKu_mem).trans hδ1
    have hbd := truncRolloutCost_le_valFun_le_C_max A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hKu_ball
      hx (htraj (K + toMat q.1) hKu_mem q.2 hx) T
    exact ⟨hbd.1, hbd.2.1.trans hbd.2.2⟩
  have he4_prob : P.real {ω | e_grad / 6 < ‖(J : ℝ)⁻¹ • ∑ j : Fin J,
      (((policyDim p n d : ℝ) / r ^ 2) *
        (F_tr (UE j ω) (x₀ j ω) - ∫ x, F_tr (UE j ω) x ∂μ₀)) • UE j ω‖} ≤ ν / 2 :=
    measureReal_norm_rollout_centered_gt_le hUXE_ind hUXE_law hF_tr_meas hCmax_pos.le hr_pos he
      hν hD hU_bdd_ae hF_tr_bdd hJ_144 hJ_pos
  -- Combine e₁, e₂, e₄, e₅ on the good a.s. event `∀ j, UE j ω ∈ closedBall 0 r`
  let A_ball : Set Ω := {ω | ∀ j, UE j ω ∈ closedBall (0 : E) r}
  let E_2 : Set Ω := {ω | e_grad / 3 <
    ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y0 j ω - (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y0 j ω' ∂P‖}
  let E_4 : Set Ω := {ω | e_grad / 6 < ‖(J : ℝ)⁻¹ • ∑ j : Fin J,
    (((policyDim p n d : ℝ) / r ^ 2) *
      (F_tr (UE j ω) (x₀ j ω) - ∫ x, F_tr (UE j ω) x ∂μ₀)) • UE j ω‖}
  have hA_ae : ∀ᵐ ω ∂P, ω ∈ A_ball := by
    change ∀ᵐ ω ∂P, ∀ j, UE j ω ∈ closedBall (0 : E) r
    rw [Filter.eventually_all]
    exact hUE_ae_mem
  have hA_compl_zero : P.real A_ballᶜ = 0 := by
    have hnull : P A_ballᶜ = 0 := ae_iff.1 hA_ae
    rw [measureReal_def, hnull, ENNReal.toReal_zero]
  have hbad_le : P.real (A_ballᶜ ∪ (E_2 ∪ E_4)) ≤ ν := by
    have h1 := measureReal_union_le A_ballᶜ (E_2 ∪ E_4) (μ := P)
    have h2 := measureReal_union_le E_2 E_4 (μ := P)
    linarith [hA_compl_zero, he2_prob, he4_prob]
  have hsub_compl :
      {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) -
        gradC K‖ ≤ e_grad}ᶜ ⊆ A_ballᶜ ∪ (E_2 ∪ E_4) := by
    intro ω hω
    by_cases hAω : ω ∈ A_ball
    · by_cases hE2ω : ω ∈ E_2
      · exact Or.inr (Or.inl hE2ω)
      · by_cases hE4ω : ω ∈ E_4
        · exact Or.inr (Or.inr hE4ω)
        · exfalso
          apply hω
          change ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) - gradC K‖ ≤
            e_grad
          have hUE_norm : ∀ j, ‖UE j ω‖ ≤ r := fun j ↦ mem_closedBall_zero_iff.1 (hAω j)
          have hU_norm : ∀ j, ‖U j ω‖ ≤ r := fun j ↦ by
            rw [← hnorm_toEuc]; exact hUE_norm j
          have hKu_mem : ∀ j, K + U j ω ∈ Lambda (linK A B C Q R) δ := fun j ↦ hcb_sub_mat (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hU_norm j)
          have hKu_ball : ∀ j, ‖(K + U j ω) - linK A B C Q R‖ ≤ 1 := fun j ↦
            (mem_lambda_iff.1 (hKu_mem j)).trans hδ1
          have he5_le := truncation_tail_norm_le A B C Q R hCost hFeat hℓ1 hInit hc₁ hρ₁ hD
            hr_pos he hJ_pos hU_norm hKu_ball (fun j x hx t ↦ htraj (K + U j ω) (hKu_mem j) x hx t)
            hT
          have he2_le : ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - g_rE‖ ≤ e_grad / 3 := by
            have hnot : ¬ (e_grad / 3 <
                ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y0 j ω -
                  (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y0 j ω' ∂P‖) := hE2ω
            have hY_eq : (J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω =
                (J : ℝ)⁻¹ • ∑ j : Fin J, Y0 j ω := by
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [Y, Y0, Ψ0, hAω j]
            have hmean_eq : (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y0 j ω' ∂P = g_rE := by
              have hJ_ne : (J : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hJ_pos.ne'
              simp only [hY0_mean_eq, Finset.sum_const, Finset.card_fin,
                ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hJ_ne, one_smul]
            rw [hY_eq, ← hmean_eq]
            exact not_lt.1 hnot
          have he4_le : ‖(J : ℝ)⁻¹ • ∑ j : Fin J,
              (((policyDim p n d : ℝ) / r ^ 2) *
                (F_tr (UE j ω) (x₀ j ω) - ∫ x, F_tr (UE j ω) x ∂μ₀)) • UE j ω‖ ≤ e_grad / 6 :=
            not_lt.1 hE4ω
          -- Map everything back from matrices via `toEuc`: `‖M‖ = ‖toEuc M‖`
          let est := zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω)
          let est_exp := (J : ℝ)⁻¹ • ∑ j : Fin J,
            (((policyDim p n d : ℝ) / r ^ 2) *
              truncExpectedCost μ₀ A B C Q R φ (K + U j ω) T) • U j ω
          let est_true := (J : ℝ)⁻¹ • ∑ j : Fin J,
            (((policyDim p n d : ℝ) / r ^ 2) *
              costFun μ₀ A B C Q R φ (K + U j ω)) • U j ω
          have h_est_diff_norm : ‖est - est_exp‖ ≤ e_grad / 6 := by
            have htoEuc_diff : toEuc (est - est_exp) = (J : ℝ)⁻¹ • ∑ j : Fin J,
                (((policyDim p n d : ℝ) / r ^ 2) *
                  (F_tr (UE j ω) (x₀ j ω) - ∫ x, F_tr (UE j ω) x ∂μ₀)) • UE j ω := by
              rw [show est - est_exp = (J : ℝ)⁻¹ • ∑ j : Fin J,
                  (((policyDim p n d : ℝ) / r ^ 2) *
                    (F_tr (UE j ω) (x₀ j ω) - ∫ x, F_tr (UE j ω) x ∂μ₀)) • U j ω by
                dsimp only [est, est_exp]
                rw [zoGradEst_def, ← smul_sub, ← Finset.sum_sub_distrib]
                congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [← sub_smul, ← mul_sub]
                simp only [F_tr, truncExpectedCost_def, UE, htoMat_toEuc]]
              change toEucCLM _ = _
              simp only [map_smul, map_sum]
              rfl
            rw [← hnorm_toEuc, htoEuc_diff]; exact he4_le
          have h_true_diff_norm : ‖est_true - gradC K‖ ≤ (2 / 3 : ℝ) * e_grad := by
            have htoEuc_true : toEuc est_true = (J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω := by
              change toEucCLM est_true = _
              simp only [est_true, map_smul, map_sum]
              congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [Y, Ψ, fE, K_E, UE, map_add, htoMat_toEuc]
              rfl
            have htoEuc_sub : toEuc (est_true - gradC K) =
                ((J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - g_rE) + (g_rE - gE K_E) := by
              have : toEuc (est_true - gradC K) = toEuc est_true - gE K_E := by
                have hgE_K : gE K_E = toEuc (gradC K) := by
                  simp only [gE, K_E, htoMat_toEuc]
                rw [hgE_K]
                change toEucCLM (est_true - gradC K) = toEucCLM est_true - toEucCLM (gradC K)
                exact map_sub toEucCLM est_true (gradC K)
              rw [this, htoEuc_true]; abel
            rw [← hnorm_toEuc, htoEuc_sub]
            calc ‖((J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - g_rE) + (g_rE - gE K_E)‖
                ≤ ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - g_rE‖ + ‖g_rE - gE K_E‖ := norm_add_le _ _
              _ ≤ e_grad / 3 + e_grad / 3 := add_le_add he2_le he1_le
              _ = (2 / 3 : ℝ) * e_grad := by ring
          have htri : est - gradC K =
              (est - est_exp) + (est_exp - est_true) + (est_true - gradC K) := by
            abel
          calc ‖est - gradC K‖
              = ‖(est - est_exp) + (est_exp - est_true) + (est_true - gradC K)‖ := by rw [htri]
            _ ≤ ‖(est - est_exp) + (est_exp - est_true)‖ + ‖est_true - gradC K‖ := norm_add_le _ _
            _ ≤ ‖est - est_exp‖ + ‖est_exp - est_true‖ + ‖est_true - gradC K‖ :=
                add_le_add (norm_add_le _ _) le_rfl
            _ ≤ e_grad / 6 + e_grad / 6 + (2 / 3 : ℝ) * e_grad :=
                add_le_add (add_le_add h_est_diff_norm he5_le) h_true_diff_norm
            _ = e_grad := by ring
    · exact Or.inl hAω
  have hcompl_le : P.real
      {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) - gradC K‖ ≤ e_grad}ᶜ ≤
      ν :=
    (measureReal_mono hsub_compl).trans hbad_le
  have huniv_le : (1 : ℝ) ≤ P.real
      {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) - gradC K‖ ≤ e_grad} +
      P.real
      {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) -
        gradC K‖ ≤ e_grad}ᶜ := by
    let S : Set Ω := {ω | ‖zoGradEst A B C Q R φ K r T (fun j ↦ U j ω) (fun j ↦ x₀ j ω) -
      gradC K‖ ≤ e_grad}
    have hu : (Set.univ : Set Ω) ⊆ S ∪ Sᶜ := fun ω _ ↦ em (ω ∈ S)
    calc (1 : ℝ) = P.real Set.univ := probReal_univ.symm
      _ ≤ P.real (S ∪ Sᶜ) := measureReal_mono hu
      _ ≤ P.real S + P.real Sᶜ := measureReal_union_le S Sᶜ
  linarith

end Lemma612

end Papers.arxiv_2303_08431

end
end
