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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2303_08431.ValueFunction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Policy Cost Difference and State-Feature Moment Matrix Bounds

This module proves the advantage telescoping identity, quadratic-plus-residual advantage
expansion, integrability of `valFun`, expected policy cost difference lemma, and Loewner lower
and spectral norm upper bounds on the state-feature moment matrix `SigmaPsiPsi` for the nearly
linear-quadratic regulator under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.summable_advantage_traj`,
  `valFun_sub_valFun_eq_tsum_advantage`, `advantage_K_policyAct_eq`, `integrable_valFun`:
  advantage telescoping, quadratic-plus-residual advantage formula, and rollout value
  integrability.
* `Papers.arxiv_2303_08431.costFun_sub_costFun_general`, `costFun_sub_costFun`: expected policy
  cost difference identity.
* `Papers.arxiv_2303_08431.posSemidef_SigmaPsiPsi_sub_popPsiSecondMoment`,
  `posSemidef_SigmaPsiPsi_sub_smul_one`, `posDef_SigmaPsiPsi`, `spectralNorm_SigmaPsiPsi_le`,
  `spectralNorm_SigmaPsiPsi_le_of_div`: Loewner lower bounds, positive definiteness, and spectral
  norm upper bound on `SigmaPsiPsi`.

## Source correspondence

* `arxiv.tex`, Lemma 6.5 and
  Lemma 6.11, `arXiv:2303.08431v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ c₁' ρ₁' c₂' D₀ σ_x : ℝ}

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def toEuclideanApplyCLM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (z : EuclideanSpace ℝ κ) : Matrix ι κ ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toEuclideanLin z
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private def traceMulCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : Matrix κ ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (M * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }

end

/-! ### 1. Advantage Identity and Cost Difference Lemma (Lemma 6.5) -/

private theorem abs_G_K_le_quad (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x : EuclideanSpace ℝ (Fin n)) :
    |G_K A B C Q R φ K x| ≤ ((Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
      2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) *
      (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * ‖x‖ ^ 2 := by
  have := hφ.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
  have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
  rw [G_K_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    simpa only [Real.norm_eq_abs] using abs_gStage_le A B C Q R hφ K _) (by positivity)).2

private theorem abs_valFun_le_quad (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x : EuclideanSpace ℝ (Fin n)) :
    |valFun A B C Q R φ K x| ≤ ((Matrix.spectralNorm Q +
      (1 + ℓ ^ 2) * Matrix.spectralNorm R * Matrix.spectralNorm K ^ 2) *
      (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * ‖x‖ ^ 2 := by
  have := Matrix.spectralNorm_nonneg Q; have := Matrix.spectralNorm_nonneg R
  rw [valFun_def, ← Real.norm_eq_abs]
  exact (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    simpa only [Real.norm_eq_abs] using abs_stageCost_policyAct_le hφ K _) (by positivity)).2

private theorem next_state_policyAct_eq (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    A.toEuclideanLin x + C.toEuclideanLin (φ x) + B.toEuclideanLin (policyAct φ K' x) =
      (Hmat A C - B * K').toEuclideanLin (psi φ x) := by
  rw [policyAct_eq_neg_k1_sub_k2, Hmat_sub_mul_toEuclideanLin_psi, map_neg, map_add, map_sub,
    map_sub, LinearMap.sub_apply, LinearMap.sub_apply, toEuclideanLin_mul_apply,
    toEuclideanLin_mul_apply]; abel

/-- Summability of policy advantages along a stabilizing rollout of `K'`. -/
theorem summable_advantage_traj (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hc₁' : 1 ≤ c₁') (hρ₁' : ρ₁' ∈ Set.Ioo (0 : ℝ) 1)
    (hK' : K' ∈ Omega A B C c₁' ρ₁' c₂') (hℓ' : c₁' * c₂' * ℓ ≤ (1 - ρ₁') / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦ advantage_K A B C Q R φ K (traj A B C φ K' x₀ t)
      (policyAct φ K' (traj A B C φ K' x₀ t))) := by
  have hsc := summable_stageCost_traj Q R hφ hc₁' hρ₁' hK' hℓ' x₀
  have hv : Summable (fun t : ℕ ↦ valFun A B C Q R φ K (traj A B C φ K' x₀ t)) :=
    Summable.of_norm_bounded ((summable_norm_traj_sq hφ hc₁' hρ₁' hK' hℓ' x₀).mul_left _)
      fun t ↦ by simpa only [Real.norm_eq_abs] using abs_valFun_le_quad Q R hφ hc₁ hρ₁ hK hℓ _
  have hv1 : Summable (fun t : ℕ ↦ valFun A B C Q R φ K (traj A B C φ K' x₀ (t + 1))) :=
    hv.comp_injective Nat.succ_injective
  refine (hsc.add (hv1.sub hv)).congr fun t ↦ ?_
  rw [advantage_K_def, Q_K_def, next_state_policyAct_eq, ← traj_succ_Hmat]; ring

/-- Performance-difference telescoping identity along the rollout of policy `K'`. -/
theorem valFun_sub_valFun_eq_tsum_advantage (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ')
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hc₁' : 1 ≤ c₁') (hρ₁' : ρ₁' ∈ Set.Ioo (0 : ℝ) 1)
    (hK' : K' ∈ Omega A B C c₁' ρ₁' c₂') (hℓ' : c₁' * c₂' * ℓ ≤ (1 - ρ₁') / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    valFun A B C Q R φ K' x₀ - valFun A B C Q R φ K x₀ =
      ∑' t : ℕ, advantage_K A B C Q R φ K (traj A B C φ K' x₀ t)
        (policyAct φ K' (traj A B C φ K' x₀ t)) := by
  have hsc := summable_stageCost_traj Q R hφ hc₁' hρ₁' hK' hℓ' x₀
  have hv : Summable (fun t : ℕ ↦ valFun A B C Q R φ K (traj A B C φ K' x₀ t)) :=
    Summable.of_norm_bounded ((summable_norm_traj_sq hφ hc₁' hρ₁' hK' hℓ' x₀).mul_left _)
      fun t ↦ by simpa only [Real.norm_eq_abs] using abs_valFun_le_quad Q R hφ hc₁ hρ₁ hK hℓ _
  have hv1 : Summable (fun t : ℕ ↦ valFun A B C Q R φ K (traj A B C φ K' x₀ (t + 1))) :=
    hv.comp_injective Nat.succ_injective
  have hcongr : (∑' t : ℕ, advantage_K A B C Q R φ K (traj A B C φ K' x₀ t)
        (policyAct φ K' (traj A B C φ K' x₀ t))) =
      ∑' t : ℕ, (stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t)) +
        (valFun A B C Q R φ K (traj A B C φ K' x₀ (t + 1)) -
          valFun A B C Q R φ K (traj A B C φ K' x₀ t))) :=
    tsum_congr fun t ↦ by
      rw [advantage_K_def, Q_K_def, next_state_policyAct_eq, ← traj_succ_Hmat]; ring
  rw [hcongr, hsc.tsum_add (hv1.sub hv), hv1.tsum_sub hv, tsum_eq_zero_add_succ hv,
    traj_zero, ← valFun_def]; ring

/-- Quadratic-plus-residual expansion of `advantage_K` at `policyAct φ K' x`. -/
theorem advantage_K_policyAct_eq (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    advantage_K A B C Q R φ K x (policyAct φ K' x) =
      ⟪psi φ x, ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K)).toEuclideanLin
        (psi φ x)⟫_ℝ +
      2 * ⟪psi φ x, ((K' - K)ᵀ * E_K A B C Q R K).toEuclideanLin (psi φ x)⟫_ℝ +
      (G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ x)) -
        G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin (psi φ x))) := by
  let ψ := psi φ x; let Δ := K' - K; let P := P_K1 A B Q R (k1 K)
  have hP : P.IsSymm := isSymm_P_K1 hQ hR hρ₁ hK
  have hx1 : traj A B C φ K x 1 = (Hmat A C - B * K).toEuclideanLin ψ := by
    simpa only [traj_zero] using traj_succ_Hmat A B C φ K x 0
  rw [advantage_K_def, Q_K_def, next_state_policyAct_eq,
    valFun_eq_stageCost_add_valFun_succ Q R hφ hc₁ hρ₁ hK hℓ x, hx1,
    valFun_eq_quad_add_G_K hQ hR hφ hc₁ hρ₁ hK hℓ ((Hmat A C - B * K').toEuclideanLin ψ),
    valFun_eq_quad_add_G_K hQ hR hφ hc₁ hρ₁ hK hℓ ((Hmat A C - B * K).toEuclideanLin ψ)]
  have hK' : K'.toEuclideanLin ψ = Δ.toEuclideanLin ψ + K.toEuclideanLin ψ := by
    dsimp [Δ]; rw [← LinearMap.add_apply, ← map_add, sub_add_cancel]
  have hH' : (Hmat A C - B * K').toEuclideanLin ψ =
      (-(B * Δ)).toEuclideanLin ψ + (Hmat A C - B * K).toEuclideanLin ψ := by
    rw [show Hmat A C - B * K' = -(B * Δ) + (Hmat A C - B * K) by
      dsimp [Δ]; rw [Matrix.mul_sub]; abel, map_add, LinearMap.add_apply]
  have hsc_diff : stageCost Q R x (policyAct φ K' x) - stageCost Q R x (policyAct φ K x) =
      ⟪ψ, (Δᵀ * R * Δ).toEuclideanLin ψ⟫_ℝ + 2 * ⟪ψ, (Δᵀ * R * K).toEuclideanLin ψ⟫_ℝ := by
    rw [stageCost_def, stageCost_def, policyAct_def, policyAct_def, map_neg, map_neg,
      inner_neg_left, inner_neg_right, neg_neg, inner_neg_left, inner_neg_right, neg_neg,
      hK', inner_symm_add_apply hR, inner_toEuclideanLin_conj, inner_toEuclideanLin_conj,
      inner_toEuclideanLin_conj]
    simp only [Matrix.mul_assoc]; linarith
  have hP_diff : ⟪(Hmat A C - B * K').toEuclideanLin ψ,
        P.toEuclideanLin ((Hmat A C - B * K').toEuclideanLin ψ)⟫_ℝ -
      ⟪(Hmat A C - B * K).toEuclideanLin ψ,
        P.toEuclideanLin ((Hmat A C - B * K).toEuclideanLin ψ)⟫_ℝ =
      ⟪ψ, (Δᵀ * (Bᵀ * P * B) * Δ).toEuclideanLin ψ⟫_ℝ -
        2 * ⟪ψ, (Δᵀ * (Bᵀ * P * (Hmat A C - B * K))).toEuclideanLin ψ⟫_ℝ := by
    rw [hH', inner_symm_add_apply hP, map_neg, LinearMap.neg_apply, map_neg, inner_neg_left,
      inner_neg_right, neg_neg, inner_neg_left, inner_toEuclideanLin_conj,
      inner_toEuclideanLin_conj, inner_toEuclideanLin_conj, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]; linarith
  have hcomb1 : ⟪ψ, (Δᵀ * (R + Bᵀ * P * B) * Δ).toEuclideanLin ψ⟫_ℝ =
      ⟪ψ, (Δᵀ * R * Δ).toEuclideanLin ψ⟫_ℝ + ⟪ψ, (Δᵀ * (Bᵀ * P * B) * Δ).toEuclideanLin ψ⟫_ℝ := by
    rw [Matrix.mul_add, Matrix.add_mul, map_add, LinearMap.add_apply, inner_add_right]
  have hcomb2 : ⟪ψ, (Δᵀ * E_K A B C Q R K).toEuclideanLin ψ⟫_ℝ =
      ⟪ψ, (Δᵀ * R * K).toEuclideanLin ψ⟫_ℝ -
        ⟪ψ, (Δᵀ * (Bᵀ * P * (Hmat A C - B * K))).toEuclideanLin ψ⟫_ℝ := by
    rw [E_K_def, Matrix.mul_sub, map_sub, LinearMap.sub_apply, inner_sub_right]
    simp only [Matrix.mul_assoc]; rfl
  linarith [hsc_diff, hP_diff, hcomb1, hcomb2]

private theorem stronglyMeasurable_tsum {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] {f : ℕ → α → β}
    (hf : ∀ t, StronglyMeasurable (f t)) (hsum : ∀ x, Summable (fun t ↦ f t x)) :
    StronglyMeasurable (fun x ↦ ∑' t : ℕ, f t x) :=
  stronglyMeasurable_of_tendsto (f := fun N x ↦ ∑ t ∈ Finset.range N, f t x) atTop
    (fun N ↦ by
      induction N with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact stronglyMeasurable_const
      | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (hf N))
    (tendsto_pi_nhds.mpr fun x ↦ (hsum x).hasSum.tendsto_sum_nat)

private theorem integrable_of_quad_bound {E : Type*} [NormedAddCommGroup E]
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) {f : EuclideanSpace ℝ (Fin n) → E}
    (hf_sm : StronglyMeasurable f) {M : ℝ} (hbd : ∀ x, ‖f x‖ ≤ M * ‖x‖ ^ 2) (hM : 0 ≤ M) :
    Integrable f μ₀ := by
  obtain ⟨_, _, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  refine Integrable.of_bound hf_sm.aestronglyMeasurable (M * D₀ ^ 2) ?_
  filter_upwards [hae] with x hx
  exact (hbd x).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hx 2) hM)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private theorem continuous_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ] :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ ↦
      Matrix.vecMulVec p.1.ofLp p.2.ofLp) :=
  continuous_matrix fun i j ↦
    ((PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp continuous_fst).mul
      ((PiLp.continuous_apply 2 (fun _ : κ ↦ ℝ) j).comp continuous_snd)

private theorem SigmaPsiPsi_eq_integral (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    SigmaPsiPsi μ₀ A B C φ K = ∫ x₀, (∑' t : ℕ,
      Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
        (psi φ (traj A B C φ K x₀ t)).ofLp) ∂μ₀ :=
  SigmaPsiPsi_def μ₀ A B C φ K

private theorem summable_psi_vecMulVec (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦ Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp) :=
  (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K x₀ t)) 2
    nlinarith) (by positivity : 0 ≤ 1 + ℓ ^ 2)).1

private theorem integrable_tsum_psi_vecMulVec (hφ : FeatureAssump φ ℓ ℓ')
    (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    Integrable (fun x₀ ↦ ∑' t : ℕ, Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp) μ₀ := by
  have hsm := stronglyMeasurable_tsum (fun t ↦ by
    have hc := (continuous_psi hφ.continuous).comp
      (differentiable_traj_init A B C hφ K t).continuous
    exact (continuous_vecMulVec.comp (hc.prodMk hc)).stronglyMeasurable)
    (summable_psi_vecMulVec hφ hc₁ hρ₁ hK hℓ)
  have h1m : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  exact integrable_of_quad_bound hμ₀ hsm (fun x₀ ↦
    (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
      rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
      have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K x₀ t)) 2
      nlinarith) (by positivity : 0 ≤ 1 + ℓ ^ 2)).2) (by positivity)

end

/-- Integrability of `valFun` under an initial distribution satisfying `InitDistrAssump`. -/
theorem integrable_valFun (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    Integrable (valFun A B C Q R φ K) μ₀ := by
  have hsm : StronglyMeasurable (valFun A B C Q R φ K) := by
    rw [show valFun A B C Q R φ K = fun x₀ ↦
      ∑' t : ℕ, stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)) from
      funext (valFun_def A B C Q R φ K)]
    refine stronglyMeasurable_tsum (fun t ↦ ?_) (summable_stageCost_traj Q R hφ hc₁ hρ₁ hK hℓ)
    simp_rw [stageCost_def, policyAct_def]
    have hxt := (differentiable_traj_init A B C hφ K t).continuous
    have hut := ((LinearMap.toContinuousLinearMap K.toEuclideanLin).continuous.comp
      ((continuous_psi hφ.continuous).comp hxt)).neg
    have hQ_c := (LinearMap.toContinuousLinearMap Q.toEuclideanLin).continuous
    have hR_c := (LinearMap.toContinuousLinearMap R.toEuclideanLin).continuous
    exact ((hxt.inner (hQ_c.comp hxt)).add (hut.inner (hR_c.comp hut))).stronglyMeasurable
  have h1m : 0 < 1 - ((ρ₁ + 1) / 2) ^ 2 := by nlinarith [hρ₁.1, hρ₁.2]
  have := Matrix.spectralNorm_nonneg Q; have := Matrix.spectralNorm_nonneg R
  exact integrable_of_quad_bound hμ₀ hsm (fun x₀ ↦ by
    simpa only [Real.norm_eq_abs] using abs_valFun_le_quad Q R hφ hc₁ hρ₁ hK hℓ x₀) (by positivity)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- Expected policy Cost Difference Lemma between stabilizing policies `K` and `K'`. -/
theorem costFun_sub_costFun_general (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (hc₁' : 1 ≤ c₁') (hρ₁' : ρ₁' ∈ Set.Ioo (0 : ℝ) 1)
    (hK' : K' ∈ Omega A B C c₁' ρ₁' c₂') (hℓ' : c₁' * c₂' * ℓ ≤ (1 - ρ₁') / 4) :
    costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K =
      ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
        SigmaPsiPsi μ₀ A B C φ K').trace +
      2 * ((K' - K)ᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K').trace +
      ∫ x₀, (∑' t : ℕ,
        (G_K A B C Q R φ K
            ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
          G_K A B C Q R φ K
            ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))))) ∂μ₀ := by
  let M₁ := (K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K)
  let M₂ := (K' - K)ᵀ * E_K A B C Q R K
  let ψMat : EuclideanSpace ℝ (Fin n) → ℕ → Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
    fun x₀ t ↦ Matrix.vecMulVec (psi φ (traj A B C φ K' x₀ t)).ofLp
      (psi φ (traj A B C φ K' x₀ t)).ofLp
  let S : EuclideanSpace ℝ (Fin n) → Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
    fun x₀ ↦ ∑' t : ℕ, ψMat x₀ t
  let gDiff : EuclideanSpace ℝ (Fin n) → ℕ → ℝ := fun x₀ t ↦
    G_K A B C Q R φ K ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
      G_K A B C Q R φ K ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))
  let C_G := (Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
    2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)
  have hCG_nn : 0 ≤ C_G := by
    dsimp [C_G]; have : ((ρ₁ + 1) / 2) ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2]
    have := hφ.pos_lip.le; have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
    have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K); positivity
  let C_H := C_G * (Matrix.spectralNorm (Hmat A C - B * K') ^ 2 +
    Matrix.spectralNorm (Hmat A C - B * K) ^ 2) * (1 + ℓ ^ 2)
  have hCH_nn : 0 ≤ C_H := by positivity
  have hgDiff_le : ∀ x₀ t, |gDiff x₀ t| ≤ C_H * ‖traj A B C φ K' x₀ t‖ ^ 2 := fun x₀ t ↦ by
    have hb : ∀ M : Matrix (Fin n) (Fin n ⊕ Fin d) ℝ,
        |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))| ≤
          C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := fun M ↦ by
      have hψ_sq : ‖psi φ (traj A B C φ K' x₀ t)‖ ^ 2 ≤
          (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by
        rw [norm_psi_sq]
        have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K' x₀ t)) 2; nlinarith
      calc |G_K A B C Q R φ K (M.toEuclideanLin (psi φ (traj A B C φ K' x₀ t)))|
          ≤ C_G * (Matrix.spectralNorm M * ‖psi φ (traj A B C φ K' x₀ t)‖) ^ 2 :=
            (abs_G_K_le_quad Q R hφ hc₁ hρ₁ hK hℓ _).trans <| mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _)
                (Matrix.norm_toEuclideanLin_le_spectralNorm M _) 2) hCG_nn
        _ ≤ C_G * (Matrix.spectralNorm M ^ 2 * ((1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2)) := by
            rw [mul_pow]; exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hψ_sq (sq_nonneg _)) hCG_nn
        _ = C_G * Matrix.spectralNorm M ^ 2 * (1 + ℓ ^ 2) * ‖traj A B C φ K' x₀ t‖ ^ 2 := by ring
    exact (abs_sub _ _).trans (by
      dsimp [C_H]; linarith [hb (Hmat A C - B * K'), hb (Hmat A C - B * K)])
  have hsum_g : ∀ x₀, Summable (gDiff x₀) := fun x₀ ↦
    (norm_tsum_le_of_traj_sq hφ hc₁' hρ₁' hK' hℓ' (fun t ↦ by
      simpa only [Real.norm_eq_abs] using hgDiff_le x₀ t) hCH_nn).1
  have hpt : ∀ x₀, valFun A B C Q R φ K' x₀ - valFun A B C Q R φ K x₀ =
      traceMulCLM M₁ (S x₀) + 2 * traceMulCLM M₂ (S x₀) + ∑' t : ℕ, gDiff x₀ t := fun x₀ ↦ by
    have hsum_S : Summable (ψMat x₀) := summable_psi_vecMulVec hφ hc₁' hρ₁' hK' hℓ' x₀
    have hs1 : Summable (fun t ↦ traceMulCLM M₁ (ψMat x₀ t)) :=
      hsum_S.map (traceMulCLM M₁) (traceMulCLM M₁).continuous
    have hs2 : Summable (fun t ↦ 2 * traceMulCLM M₂ (ψMat x₀ t)) :=
      (hsum_S.map (traceMulCLM M₂) (traceMulCLM M₂).continuous).mul_left 2
    rw [valFun_sub_valFun_eq_tsum_advantage Q R hφ hc₁ hρ₁ hK hℓ hc₁' hρ₁' hK' hℓ' x₀]
    have hcongr : (∑' t : ℕ, advantage_K A B C Q R φ K (traj A B C φ K' x₀ t)
          (policyAct φ K' (traj A B C φ K' x₀ t))) =
        ∑' t : ℕ, ((traceMulCLM M₁ (ψMat x₀ t) + 2 * traceMulCLM M₂ (ψMat x₀ t)) + gDiff x₀ t) :=
      tsum_congr fun t ↦ by
        rw [advantage_K_policyAct_eq hQ hR hφ hc₁ hρ₁ hK hℓ K',
          inner_toEuclideanLin_eq_trace_vecMulVec, inner_toEuclideanLin_eq_trace_vecMulVec]; rfl
    rw [hcongr, (hs1.add hs2).tsum_add (hsum_g x₀), hs1.tsum_add hs2, tsum_mul_left,
      ← (traceMulCLM M₁).map_tsum hsum_S, ← (traceMulCLM M₂).map_tsum hsum_S]
  have hGK_sm : StronglyMeasurable (G_K A B C Q R φ K) := by
    rw [show G_K A B C Q R φ K = fun x₀ ↦
      ∑' t : ℕ, gStage A B C Q R φ K (traj A B C φ K x₀ t) from funext (G_K_def A B C Q R φ K)]
    refine stronglyMeasurable_tsum (fun t ↦ ?_) (summable_gStage_traj Q R hφ hc₁ hρ₁ hK hℓ)
    simp_rw [gStage_def]
    have hxt := (differentiable_traj_init A B C hφ K t).continuous
    have hφt := hφ.continuous.comp hxt
    exact ((hφt.inner ((LinearMap.toContinuousLinearMap
      (F22_K A B C Q R K).toEuclideanLin).continuous.comp hφt)).add
      (continuous_const.mul (hxt.inner ((LinearMap.toContinuousLinearMap
        (F12_K A B C Q R K).toEuclideanLin).continuous.comp hφt)))).stronglyMeasurable
  have hint_g : Integrable (fun x₀ ↦ ∑' t : ℕ, gDiff x₀ t) μ₀ := by
    have hsm_g := stronglyMeasurable_tsum (fun t ↦ by
      have hψc := (continuous_psi hφ.continuous).comp
        (differentiable_traj_init A B C hφ K' t).continuous
      exact (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
        (Hmat A C - B * K').toEuclideanLin).continuous.comp hψc).measurable)).sub
        (hGK_sm.comp_measurable (((LinearMap.toContinuousLinearMap
          (Hmat A C - B * K).toEuclideanLin).continuous.comp hψc).measurable))) hsum_g
    have h1m : 0 < 1 - ((ρ₁' + 1) / 2) ^ 2 := by nlinarith [hρ₁'.1, hρ₁'.2]
    exact integrable_of_quad_bound hμ₀ hsm_g (fun x₀ ↦
      (norm_tsum_le_of_traj_sq hφ hc₁' hρ₁' hK' hℓ' (fun t ↦ by
        simpa only [Real.norm_eq_abs] using hgDiff_le x₀ t) hCH_nn).2) (by positivity)
  have hint_S : Integrable S μ₀ := integrable_tsum_psi_vecMulVec hφ hμ₀ hc₁' hρ₁' hK' hℓ'
  have hint_1 : Integrable (fun x₀ ↦ traceMulCLM M₁ (S x₀)) μ₀ :=
    (traceMulCLM M₁).integrable_comp hint_S
  have hint_2 : Integrable (fun x₀ ↦ 2 * traceMulCLM M₂ (S x₀)) μ₀ :=
    ((traceMulCLM M₂).integrable_comp hint_S).const_mul 2
  have hint_12 : Integrable (fun x₀ ↦ traceMulCLM M₁ (S x₀) + 2 * traceMulCLM M₂ (S x₀)) μ₀ :=
    hint_1.add hint_2
  rw [costFun_def, costFun_def,
    ← integral_sub (integrable_valFun Q R hφ hμ₀ hc₁' hρ₁' hK' hℓ')
      (integrable_valFun Q R hφ hμ₀ hc₁ hρ₁ hK hℓ)]
  simp_rw [hpt]
  rw [integral_add hint_12 hint_g, integral_add hint_1 hint_2, integral_const_mul,
    (traceMulCLM M₁).integral_comp_comm hint_S, (traceMulCLM M₂).integral_comp_comm hint_S,
    ← SigmaPsiPsi_eq_integral]; rfl

end

/-- Expected policy Cost Difference Lemma when both `K` and `K'` lie in `Omega A B C c₁ ρ₁ c₂`. -/
theorem costFun_sub_costFun (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hK' : K' ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    costFun μ₀ A B C Q R φ K' - costFun μ₀ A B C Q R φ K =
      ((K' - K)ᵀ * (R + Bᵀ * P_K1 A B Q R (k1 K) * B) * (K' - K) *
        SigmaPsiPsi μ₀ A B C φ K').trace +
      2 * ((K' - K)ᵀ * E_K A B C Q R K * SigmaPsiPsi μ₀ A B C φ K').trace +
      ∫ x₀, (∑' t : ℕ,
        (G_K A B C Q R φ K
            ((Hmat A C - B * K').toEuclideanLin (psi φ (traj A B C φ K' x₀ t))) -
          G_K A B C Q R φ K
            ((Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K' x₀ t))))) ∂μ₀ :=
  costFun_sub_costFun_general hQ hR hφ hμ₀ hc₁ hρ₁ hK hℓ hc₁ hρ₁ hK' hℓ

/-! ### 2. State-Feature Correlation Matrix `SigmaPsiPsi` Bounds (Lemma 6.11) -/

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def quadFormCLM {ι : Type*} [Fintype ι] (z : ι → ℝ) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ star z ⬝ᵥ (X *ᵥ z)
      map_add' := fun X Y ↦ by rw [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r X ↦ by rw [Matrix.smul_mulVec, dotProduct_smul]; rfl }

private def entryCLM {ι : Type*} [Fintype ι] (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem posSemidef_tsum {ι : Type*} [Fintype ι] {f : ℕ → Matrix ι ι ℝ}
    (hsum : Summable f) (hpsd : ∀ t, (f t).PosSemidef) : (∑' t : ℕ, f t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j
    have hi : (∑' t : ℕ, f t) j i = ∑' t : ℕ, f t j i := (entryCLM j i).map_tsum hsum
    have hj : (∑' t : ℕ, f t) i j = ∑' t : ℕ, f t i j := (entryCLM i j).map_tsum hsum
    rw [Matrix.transpose_apply, hi, hj]; refine tsum_congr fun t ↦ ?_
    have hsym := (hpsd t).1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
    exact congr_fun (congr_fun hsym i) j
  · have hz : star z ⬝ᵥ ((∑' t : ℕ, f t) *ᵥ z) = ∑' t : ℕ, star z ⬝ᵥ (f t *ᵥ z) :=
      (quadFormCLM z).map_tsum hsum
    rw [hz]; exact tsum_nonneg fun t ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd t)).2 z

private theorem posSemidef_integral {ι : Type*} [Fintype ι]
    {M : EuclideanSpace ℝ (Fin n) → Matrix ι ι ℝ}
    (hint : Integrable M μ₀) (hpsd : ∀ x, (M x).PosSemidef) : (∫ x, M x ∂μ₀).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun z ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; ext i j
    have hi : (∫ x, M x ∂μ₀) j i = ∫ x, M x j i ∂μ₀ := ((entryCLM j i).integral_comp_comm hint).symm
    have hj : (∫ x, M x ∂μ₀) i j = ∫ x, M x i j ∂μ₀ := ((entryCLM i j).integral_comp_comm hint).symm
    rw [Matrix.transpose_apply, hi, hj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hsym := (hpsd x).1
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hsym
    exact congr_fun (congr_fun hsym i) j
  · have hz : star z ⬝ᵥ ((∫ x, M x ∂μ₀) *ᵥ z) = ∫ x, star z ⬝ᵥ (M x *ᵥ z) ∂μ₀ :=
      ((quadFormCLM z).integral_comp_comm hint).symm
    rw [hz]; exact integral_nonneg fun x ↦ (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd x)).2 z

/-- Loewner lower bound `(SigmaPsiPsi μ₀ A B C φ K - popPsiSecondMoment μ₀ φ).PosSemidef`. -/
theorem posSemidef_SigmaPsiPsi_sub_popPsiSecondMoment
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (SigmaPsiPsi μ₀ A B C φ K - popPsiSecondMoment μ₀ φ).PosSemidef := by
  have hint_all := integrable_tsum_psi_vecMulVec hφ hμ₀ hc₁ hρ₁ hK hℓ
  have hint_0 : Integrable (fun x₀ ↦ Matrix.vecMulVec (psi φ x₀).ofLp (psi φ x₀).ofLp) μ₀ := by
    have hc := continuous_psi hφ.continuous
    refine integrable_of_quad_bound hμ₀
      (continuous_vecMulVec.comp (hc.prodMk hc)).stronglyMeasurable (fun x₀ ↦ ?_)
      (by positivity : 0 ≤ 1 + ℓ ^ 2)
    rw [frobenius_norm_vecMulVec, ← sq, norm_psi_sq]
    have := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le x₀) 2; nlinarith
  rw [SigmaPsiPsi_eq_integral, popPsiSecondMoment_def, ← integral_sub hint_all hint_0]
  refine posSemidef_integral (hint_all.sub hint_0) fun x₀ ↦ ?_
  have hsum := summable_psi_vecMulVec hφ hc₁ hρ₁ hK hℓ x₀
  rw [tsum_eq_zero_add_succ hsum, traj_zero, add_sub_cancel_left]
  exact posSemidef_tsum (hsum.comp_injective Nat.succ_injective) fun t ↦ by
    simpa only [star_trivial] using
      Matrix.posSemidef_vecMulVec_self_star (psi φ (traj A B C φ K x₀ (t + 1))).ofLp

end

/-- Loewner lower bound `(SigmaPsiPsi μ₀ A B C φ K - σ_x • 1).PosSemidef`. -/
theorem posSemidef_SigmaPsiPsi_sub_smul_one
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (SigmaPsiPsi μ₀ A B C φ K -
      σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)).PosSemidef := by
  rw [show SigmaPsiPsi μ₀ A B C φ K - σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ) =
    (SigmaPsiPsi μ₀ A B C φ K - popPsiSecondMoment μ₀ φ) +
      (popPsiSecondMoment μ₀ φ - σ_x • 1) by abel]
  exact (posSemidef_SigmaPsiPsi_sub_popPsiSecondMoment hφ hμ₀ hc₁ hρ₁ hK hℓ).add
    (initDistrAssump_iff.mp hμ₀).2.2.2.2

/-- Positive definiteness of the state-feature moment matrix `SigmaPsiPsi`. -/
theorem posDef_SigmaPsiPsi
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) :
    (SigmaPsiPsi μ₀ A B C φ K).PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub
    (Matrix.PosDef.one.smul (initDistrAssump_iff.mp hμ₀).2.2.1)
    (posSemidef_SigmaPsiPsi_sub_smul_one hφ hμ₀ hc₁ hρ₁ hK hℓ)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

/-- Spectral norm upper bound on the state-feature correlation matrix `SigmaPsiPsi`. -/
theorem spectralNorm_SigmaPsiPsi_le
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1) :
    Matrix.spectralNorm (SigmaPsiPsi μ₀ A B C φ K) ≤
      2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) := by
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  have hc_eq : 2 * c₁ = c := rfl
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  obtain ⟨hprob, hD₀, _, hae, _⟩ := initDistrAssump_iff.mp hμ₀
  have h1mρ : 0 < 1 - ρ := by linarith [hρ₁.2, hρ_eq]
  have h1mρ_sq : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  refine (Matrix.spectralNorm_le_iff (by positivity)).mpr fun z ↦ ?_
  let ψMat : EuclideanSpace ℝ (Fin n) → ℕ → Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
    fun x₀ t ↦ Matrix.vecMulVec (psi φ (traj A B C φ K x₀ t)).ofLp
      (psi φ (traj A B C φ K x₀ t)).ofLp
  have hint_S : Integrable (fun x₀ ↦ ∑' t : ℕ, ψMat x₀ t) μ₀ :=
    integrable_tsum_psi_vecMulVec hφ hμ₀ hc₁ hρ₁ hK hℓ
  have hint_z := (toEuclideanApplyCLM z).integrable_comp hint_S
  have heq_int : (SigmaPsiPsi μ₀ A B C φ K).toEuclideanLin z =
      ∫ x₀, toEuclideanApplyCLM z (∑' t : ℕ, ψMat x₀ t) ∂μ₀ := by
    rw [SigmaPsiPsi_def]; exact ((toEuclideanApplyCLM z).integral_comp_comm hint_S).symm
  have hvec_le : ∀ w : EuclideanSpace ℝ (Fin n ⊕ Fin d),
      ‖(Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z‖ ≤ ‖w‖ ^ 2 * ‖z‖ := fun w ↦ by
    have hsmul : (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin z = ⟪w, z⟫_ℝ • w := by
      ext s
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsmul, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm w z) (norm_nonneg w)).trans_eq
      (by ring)
  let Bnd := 2 * c ^ 2 * D₀ ^ 2 / (1 - ρ) * ‖z‖
  have hae_bd : ∀ᵐ x₀ ∂μ₀, ‖toEuclideanApplyCLM z (∑' t : ℕ, ψMat x₀ t)‖ ≤ Bnd := by
    filter_upwards [hae] with x₀ hx₀
    have hsum_S : Summable (ψMat x₀) := summable_psi_vecMulVec hφ hc₁ hρ₁ hK hℓ x₀
    have hℓ_sq : 1 + ℓ ^ 2 ≤ 2 := by nlinarith [hφ.pos_lip.le, hℓ1]
    rw [(toEuclideanApplyCLM z).map_tsum hsum_S]
    have hbd := (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (x₀ := x₀) (fun t ↦ by
        refine (hvec_le (psi φ (traj A B C φ K x₀ t))).trans ?_
        rw [norm_psi_sq]
        have hφt := pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le (traj A B C φ K x₀ t)) 2
        have hψ2 : ‖traj A B C φ K x₀ t‖ ^ 2 + ‖φ (traj A B C φ K x₀ t)‖ ^ 2 ≤
            2 * ‖traj A B C φ K x₀ t‖ ^ 2 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hψ2 (norm_nonneg z)).trans_eq (by ring))
      (by positivity : 0 ≤ 2 * ‖z‖)).2
    rw [hc_eq, hρ_eq] at hbd
    calc ‖∑' t : ℕ, toEuclideanApplyCLM z (ψMat x₀ t)‖
        ≤ (2 * ‖z‖ * c ^ 2 / (1 - ρ ^ 2)) * ‖x₀‖ ^ 2 := hbd
      _ ≤ (2 * ‖z‖ * c ^ 2 / (1 - ρ)) * D₀ ^ 2 :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) h1mρ h1mρ_sq)
            (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2) (sq_nonneg _) (by positivity)
      _ = Bnd := by dsimp [Bnd]; ring
  rw [heq_int]
  calc ‖∫ x₀, toEuclideanApplyCLM z (∑' t : ℕ, ψMat x₀ t) ∂μ₀‖
      ≤ ∫ x₀, ‖toEuclideanApplyCLM z (∑' t : ℕ, ψMat x₀ t)‖ ∂μ₀ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : EuclideanSpace ℝ (Fin n), Bnd ∂μ₀ :=
        integral_mono_ae hint_z.norm (integrable_const Bnd) hae_bd
    _ = Bnd := by simp

end

/-- Spectral norm upper bound on `SigmaPsiPsi` under `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)`. -/
theorem spectralNorm_SigmaPsiPsi_le_of_div
    (hφ : FeatureAssump φ ℓ ℓ') (hμ₀ : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) (hℓ1 : ℓ ≤ 1) :
    Matrix.spectralNorm (SigmaPsiPsi μ₀ A B C φ K) ≤
      2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) :=
  spectralNorm_SigmaPsiPsi_le hφ hμ₀ hc₁ hρ₁ hK (mul_lip_le_of_div_le hφ hc₁ hK hℓ) hℓ1

end Papers.arxiv_2303_08431

end
end
