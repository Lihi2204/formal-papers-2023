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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2303_08431.ZerothOrder

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Rollout Upper Bound `C_max`, Truncation Tail `e₅`, and Policy Sphere Measure

This module proves rollout cost continuity and uniform bounds (`C_max`), the deterministic
truncation-horizon bias bound `e₅`, and defines the Frobenius policy-sphere measure and its
canonical Euclidean isomorphism from Section 6.7 of `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.continuous_truncRolloutCost_pair`: joint continuity of the
  truncated rollout cost in `(u, x₀)`.
* `Papers.arxiv_2303_08431.truncRolloutCost_le_valFun_le_C_max`, `costFun_le_C_max`:
  upper bound `C_max` on truncated rollout, value, and expected cost.
* `Papers.arxiv_2303_08431.costFun_sub_truncExpectedCost_le`,
  `Papers.arxiv_2303_08431.truncation_tail_norm_le`: truncation tail error `e₅ ≤ e_grad / 6`.
* `Papers.arxiv_2303_08431.policyInnerCLM`, `PolicyEuclid`, `euclidToPolicyMat`,
  `policyMatToEuclid`, `euclidToPolicyMatCLM`, `policySphereMeasure`: trace inner product,
  Euclidean isometry on policy matrices, and Frobenius sphere measure.

## Source correspondence

* `arxiv.tex`, Section 6.7 (`\label{eq:C_max}`, `arxiv.tex:1291--1312`), `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_08431

/-! ### 4a. Rollout Upper Bound `C_max`, Truncation Tail `e₅`, and Policy Sphere Measure -/

section RolloutAndPolicySphere

/-- Continuity of the closed-loop trajectory `traj A B C φ K x₀ t` in `(K, x₀)` when `φ` is
continuous. -/
private lemma continuous_traj_pair {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ) (t : ℕ) :
    Continuous fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      traj A B C φ q.1 q.2 t := by
  induction t with
  | zero => simpa [traj_zero] using continuous_snd
  | succ t ih =>
    have hsucc : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
        traj A B C φ q.1 q.2 (t + 1)) =
        fun q ↦ (Hmat A C - B * q.1).toEuclideanLin (psi φ (traj A B C φ q.1 q.2 t)) := by
      ext q i
      rw [traj_succ, Hmat_sub_mul_toEuclideanLin_psi]
    rw [hsucc]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    have hent : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((Hmat A C - B * q.1).toEuclideanLin (psi φ (traj A B C φ q.1 q.2 t))) i) =
        fun q ↦ ∑ j : Fin n ⊕ Fin d,
          (Hmat A C i j - ∑ k : Fin p, B i k * q.1 k j) *
            psi φ (traj A B C φ q.1 q.2 t) j := by
      ext q
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.sub_apply, Matrix.mul_apply]
    change Continuous (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((Hmat A C - B * q.1).toEuclideanLin (psi φ (traj A B C φ q.1 q.2 t))) i)
    rw [hent]
    refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
    · refine continuous_const.sub (continuous_finsetSum Finset.univ fun k _ ↦
        continuous_const.mul ?_)
      exact ((continuous_apply j).comp ((continuous_apply k).comp continuous_fst))
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_psi hφ).comp ih)

/-- Continuity of `truncRolloutCost A B C Q R φ (K + u) x₀ T` jointly in `(u, x₀)`. -/
theorem continuous_truncRolloutCost_pair {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (T : ℕ) :
    Continuous fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      truncRolloutCost A B C Q R φ (K + q.1) q.2 T := by
  have hdef : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      truncRolloutCost A B C Q R φ (K + q.1) q.2 T) =
      fun q ↦ ∑ t ∈ Finset.range (T + 1),
        stageCost Q R (traj A B C φ (K + q.1) q.2 t)
          (policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t)) := by
    ext q; exact truncRolloutCost_def A B C Q R φ (K + q.1) q.2 T
  rw [hdef]
  refine continuous_finsetSum (Finset.range (T + 1)) fun t _ ↦ ?_
  have htr : Continuous fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      traj A B C φ (K + q.1) q.2 t :=
    (continuous_traj_pair A B C hφ t).comp ((continuous_const.add continuous_fst).prodMk
      continuous_snd)
  have hact : Continuous fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t) := by
    have hact_eq : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
        policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t)) =
        fun q ↦ -((K + q.1).toEuclideanLin (psi φ (traj A B C φ (K + q.1) q.2 t))) := by
      ext q i; rw [policyAct_def]
    rw [hact_eq]
    refine Continuous.neg ((PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp
      (continuous_pi fun i ↦ ?_))
    change Continuous fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      ((K + q.1).toEuclideanLin (psi φ (traj A B C φ (K + q.1) q.2 t))) i
    have hent : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
        ((K + q.1).toEuclideanLin (psi φ (traj A B C φ (K + q.1) q.2 t))) i) =
        fun q ↦ ∑ j : Fin n ⊕ Fin d,
          (K i j + q.1 i j) * psi φ (traj A B C φ (K + q.1) q.2 t) j := by
      ext q
      simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct,
        Matrix.add_apply]
    rw [hent]
    refine continuous_finsetSum Finset.univ fun j _ ↦ Continuous.mul ?_ ?_
    · exact continuous_const.add ((continuous_apply j).comp ((continuous_apply i).comp
        continuous_fst))
    · exact (PiLp.continuous_apply 2 _ j).comp ((continuous_psi hφ).comp htr)
  have hsc : (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n) ↦
      stageCost Q R (traj A B C φ (K + q.1) q.2 t)
        (policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t))) =
      fun q ↦ ⟪traj A B C φ (K + q.1) q.2 t, Q.toEuclideanLin (traj A B C φ (K + q.1) q.2 t)⟫_ℝ +
        ⟪policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t),
          R.toEuclideanLin (policyAct φ (K + q.1) (traj A B C φ (K + q.1) q.2 t))⟫_ℝ := by
    ext q; exact stageCost_def Q R _ _
  rw [hsc]
  exact (htr.inner (Q.toEuclideanLin.continuous_of_finiteDimensional.comp htr)).add
    (hact.inner (R.toEuclideanLin.continuous_of_finiteDimensional.comp hact))

/-- Per-step stage-cost quadratic upper bound under `CostAssump`, `FeatureAssump` with `ℓ ≤ 1`,
and `‖K' - linK‖_F ≤ 1` (`arxiv.tex:1293-1298`). -/
private lemma stageCost_le_three_mul_sq {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    {K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK' : ‖K' - linK A B C Q R‖ ≤ 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    stageCost Q R x (policyAct φ K' x) ≤ 3 * (1 + Gamma A B C Q R) ^ 2 * ‖x‖ ^ 2 := by
  have hQ1 : Matrix.spectralNorm Q ≤ 1 := (costAssump_iff.mp hCost).2.2.2.1
  have hR1 : Matrix.spectralNorm R ≤ 1 := (costAssump_iff.mp hCost).2.2.2.2.1
  have hΓ1 : 1 ≤ Gamma A B C Q R := one_le_gamma A B C Q R
  have hK'norm : ‖K'‖ ≤ 1 + Gamma A B C Q R := by
    calc ‖K'‖ = ‖(K' - linK A B C Q R) + linK A B C Q R‖ := by abel_nf
      _ ≤ ‖K' - linK A B C Q R‖ + ‖linK A B C Q R‖ := norm_add_le _ _
      _ ≤ 1 + Gamma A B C Q R := add_le_add hK' (norm_linK_le_gamma A B C Q R)
  have hpsi_sq : ‖psi φ x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
    rw [norm_psi_sq]
    have hφx : ‖φ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖φ x‖ ≤ 1 * ‖x‖ :=
        (hFeat.norm_le x).trans (mul_le_mul_of_nonneg_right hℓ1 (norm_nonneg _))
      rw [one_mul] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    linarith
  have hu_sq : ‖policyAct φ K' x‖ ^ 2 ≤ 2 * (1 + Gamma A B C Q R) ^ 2 * ‖x‖ ^ 2 := by
    rw [policyAct_def, norm_neg]
    have hu1 : ‖K'.toEuclideanLin (psi φ x)‖ ≤ (1 + Gamma A B C Q R) * ‖psi φ x‖ :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm K' (psi φ x)).trans
        (mul_le_mul_of_nonneg_right ((Matrix.spectralNorm_le_frobenius_norm K').trans hK'norm)
          (norm_nonneg _))
    have hu2 :
        ‖K'.toEuclideanLin (psi φ x)‖ ^ 2 ≤ (1 + Gamma A B C Q R) ^ 2 * ‖psi φ x‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hu1 2
    calc ‖K'.toEuclideanLin (psi φ x)‖ ^ 2
        ≤ (1 + Gamma A B C Q R) ^ 2 * ‖psi φ x‖ ^ 2 := hu2
      _ ≤ (1 + Gamma A B C Q R) ^ 2 * (2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hpsi_sq (sq_nonneg _)
      _ = 2 * (1 + Gamma A B C Q R) ^ 2 * ‖x‖ ^ 2 := by ring
  rw [stageCost_def]
  have hQx : ⟪x, Q.toEuclideanLin x⟫_ℝ ≤ ‖x‖ ^ 2 := by
    calc ⟪x, Q.toEuclideanLin x⟫_ℝ
        ≤ ‖x‖ * ‖Q.toEuclideanLin x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (Matrix.spectralNorm Q * ‖x‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm Q x) (norm_nonneg _)
      _ ≤ ‖x‖ * (1 * ‖x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ1 (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖x‖ ^ 2 := by ring
  have hRu : ⟪policyAct φ K' x, R.toEuclideanLin (policyAct φ K' x)⟫_ℝ ≤
      ‖policyAct φ K' x‖ ^ 2 := by
    calc ⟪policyAct φ K' x, R.toEuclideanLin (policyAct φ K' x)⟫_ℝ
        ≤ ‖policyAct φ K' x‖ * ‖R.toEuclideanLin (policyAct φ K' x)‖ := real_inner_le_norm _ _
      _ ≤ ‖policyAct φ K' x‖ * (Matrix.spectralNorm R * ‖policyAct φ K' x‖) :=
          mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm R _)
            (norm_nonneg _)
      _ ≤ ‖policyAct φ K' x‖ * (1 * ‖policyAct φ K' x‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hR1 (norm_nonneg _))
            (norm_nonneg _)
      _ = ‖policyAct φ K' x‖ ^ 2 := by ring
  have hxsq_le : ‖x‖ ^ 2 ≤ (1 + Gamma A B C Q R) ^ 2 * ‖x‖ ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  linarith [hQx, hRu, hu_sq, hxsq_le]

private lemma stageCost_traj_le_M {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' c₁ ρ₁ D₀ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (_hD₀ : 0 < D₀)
    {K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK' : ‖K' - linK A B C Q R‖ ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀)
    (htraj : ∀ t : ℕ, ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖) (t : ℕ) :
    stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t)) ≤
      3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2) *
        (((ρ₁ + 1) / 2) ^ 2) ^ t := by
  have hc₁_nn : 0 ≤ c₁ := zero_le_one.trans hc₁
  have hρ_nn : 0 ≤ (ρ₁ + 1) / 2 := by linarith [hρ₁.1]
  have hΓ1 : 1 ≤ Gamma A B C Q R := one_le_gamma A B C Q R
  have h1 := stageCost_le_three_mul_sq A B C Q R hCost hFeat hℓ1 hK' (traj A B C φ K' x₀ t)
  have hxt : ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * D₀ :=
    (htraj t).trans (mul_le_mul_of_nonneg_left hx₀ (by positivity))
  have hxt_sq : ‖traj A B C φ K' x₀ t‖ ^ 2 ≤
      ((2 * c₁) ^ 2 * D₀ ^ 2) * (((ρ₁ + 1) / 2) ^ 2) ^ t := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hxt 2
    have hrw : ((2 * c₁) * ((ρ₁ + 1) / 2) ^ t * D₀) ^ 2 =
        ((2 * c₁) ^ 2 * D₀ ^ 2) * (((ρ₁ + 1) / 2) ^ 2) ^ t := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm t 2]; ring
    linarith
  calc stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t))
      ≤ 3 * (1 + Gamma A B C Q R) ^ 2 * ‖traj A B C φ K' x₀ t‖ ^ 2 := h1
    _ ≤ 3 * (1 + Gamma A B C Q R) ^ 2 *
          (((2 * c₁) ^ 2 * D₀ ^ 2) * (((ρ₁ + 1) / 2) ^ 2) ^ t) :=
        mul_le_mul_of_nonneg_left hxt_sq (by positivity)
    _ = 3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2) *
          (((ρ₁ + 1) / 2) ^ 2) ^ t := by ring

/-- **Rollout and value-function bound `≤ C_max` (`\label{eq:C_max}`, `arxiv.tex:1291-1299`)**:
whenever trajectories under `K'` decay as `‖x_t‖ ≤ (2 c₁) ((ρ₁ + 1)/2)^t ‖x₀‖` with `‖x₀‖ ≤ D₀`
and `‖K' - linK‖_F ≤ 1`, both the truncated rollout cost `truncRolloutCost` and the full value
function `valFun` lie in `[0, C_max c₁ ρ₁ (Gamma A B C Q R) D₀]`. -/
theorem truncRolloutCost_le_valFun_le_C_max {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' c₁ ρ₁ D₀ : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1) (hD₀ : 0 < D₀)
    {K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK' : ‖K' - linK A B C Q R‖ ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀)
    (htraj : ∀ t : ℕ, ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖) (T : ℕ) :
    0 ≤ truncRolloutCost A B C Q R φ K' x₀ T ∧
      truncRolloutCost A B C Q R φ K' x₀ T ≤ valFun A B C Q R φ K' x₀ ∧
      valFun A B C Q R φ K' x₀ ≤ C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
  have hQpsd : Q.PosSemidef := (costAssump_iff.mp hCost).2.1.posSemidef
  have hRpsd : R.PosSemidef := (costAssump_iff.mp hCost).2.2.1.posSemidef
  set ρ : ℝ := (ρ₁ + 1) / 2
  have hρ_def : ρ = (ρ₁ + 1) / 2 := rfl
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by rw [hρ_def]; linarith [hρ₁.2]
  have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg _
  let a : ℕ → ℝ := fun t ↦
    stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t))
  let M : ℝ := 3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2)
  have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ stageCost_nonneg hQpsd hRpsd _ _
  have ha_le : ∀ t, a t ≤ M * (ρ ^ 2) ^ t := fun t ↦
    stageCost_traj_le_M A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀ htraj t
  have hgeom_sum : Summable (fun t : ℕ ↦ M * (ρ ^ 2) ^ t) :=
    (summable_geometric_of_lt_one hρ2_nn hρ2_lt1).mul_left M
  have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn ha_le hgeom_sum
  have h0_le : 0 ≤ truncRolloutCost A B C Q R φ K' x₀ T := by
    rw [truncRolloutCost_def]
    exact Finset.sum_nonneg fun t _ ↦ ha_nn t
  have htr_le : truncRolloutCost A B C Q R φ K' x₀ T ≤ valFun A B C Q R φ K' x₀ := by
    rw [truncRolloutCost_def, valFun_def]
    exact ha_sum.sum_le_tsum (Finset.range (T + 1)) (fun t _ ↦ ha_nn t)
  have hval_le : valFun A B C Q R φ K' x₀ ≤ C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
    rw [valFun_def]
    calc ∑' t : ℕ, a t
        ≤ ∑' t : ℕ, M * (ρ ^ 2) ^ t := ha_sum.tsum_le_tsum ha_le hgeom_sum
      _ = M * (1 - ρ ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ2_nn hρ2_lt1]
      _ ≤ M * (1 - ρ)⁻¹ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact inv_anti₀ (by linarith) (by nlinarith)
      _ = C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
          rw [C_max_def]
          have h1ρ : 1 - ρ₁ ≠ 0 := by linarith [hρ₁.2]
          have h1ρ_half : 1 - ρ = (1 - ρ₁) / 2 := by simp only [ρ]; ring
          rw [h1ρ_half]
          simp only [M]
          field_simp [h1ρ]
          ring
  exact ⟨h0_le, htr_le, hval_le⟩

/-- **Expected rollout cost bound `0 ≤ costFun ≤ C_max`** on any policy `K'` with decaying
trajectories on `closedBall 0 D₀`. -/
theorem costFun_le_C_max {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' c₁ ρ₁ D₀ σ_x : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    {K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK' : ‖K' - linK A B C Q R‖ ≤ 1)
    (htraj : ∀ x₀, ‖x₀‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖) :
    0 ≤ costFun μ₀ A B C Q R φ K' ∧
      costFun μ₀ A B C Q R φ K' ≤ C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hInit).1
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hae_x₀ : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hInit).2.2.2.1
  have hQpsd : Q.PosSemidef := (costAssump_iff.mp hCost).2.1.posSemidef
  have hRpsd : R.PosSemidef := (costAssump_iff.mp hCost).2.2.1.posSemidef
  refine ⟨costFun_nonneg μ₀ A B C hQpsd hRpsd φ K', ?_⟩
  have h_meas_tr : ∀ T : ℕ, Measurable fun x₀ ↦ truncRolloutCost A B C Q R φ K' x₀ T := fun T ↦ by
    have hcont : Continuous fun x₀ ↦ truncRolloutCost A B C Q R φ (K' + 0) x₀ T :=
      (continuous_truncRolloutCost_pair A B C Q R hFeat.continuous K' T).comp
        (continuous_const.prodMk continuous_id)
    simpa only [add_zero] using hcont.measurable
  have hval_tendsto : ∀ᵐ x₀ ∂μ₀,
      Tendsto (fun T : ℕ ↦ truncRolloutCost A B C Q R φ K' x₀ T) atTop
        (𝓝 (valFun A B C Q R φ K' x₀)) := by
    refine hae_x₀.mono fun x₀ hx₀ ↦ ?_
    set ρ : ℝ := (ρ₁ + 1) / 2
    have hρ_def : ρ = (ρ₁ + 1) / 2 := rfl
    have hρ2_lt1 : ρ ^ 2 < 1 := by
      have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith [hρ₁.1]
      have hρ_lt1 : ρ < 1 := by rw [hρ_def]; linarith [hρ₁.2]
      nlinarith
    let a : ℕ → ℝ := fun t ↦
      stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t))
    let M : ℝ := 3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2)
    have ha_sum : Summable a :=
      Summable.of_nonneg_of_le (fun t ↦ stageCost_nonneg hQpsd hRpsd _ _)
        (fun t ↦ stageCost_traj_le_M A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀
          (htraj x₀ hx₀) t)
        ((summable_geometric_of_lt_one (sq_nonneg _) hρ2_lt1).mul_left M)
    have hshift := (ha_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, truncRolloutCost_def, valFun_def] using hshift
  have hval_aem : AEStronglyMeasurable (fun x₀ ↦ valFun A B C Q R φ K' x₀) μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun T ↦ (h_meas_tr T).aestronglyMeasurable) hval_tendsto
  have hval_int : Integrable (fun x₀ ↦ valFun A B C Q R φ K' x₀) μ₀ :=
    Integrable.of_bound hval_aem (C_max c₁ ρ₁ (Gamma A B C Q R) D₀)
      (hae_x₀.mono fun x₀ hx₀ ↦ by
        have hbd := truncRolloutCost_le_valFun_le_C_max A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK'
          hx₀ (htraj x₀ hx₀) 0
        rw [Real.norm_of_nonneg (valFun_nonneg A B C hQpsd hRpsd φ K' x₀)]
        exact hbd.2.2)
  rw [costFun_def]
  calc ∫ x₀, valFun A B C Q R φ K' x₀ ∂μ₀
      ≤ ∫ _ : EuclideanSpace ℝ (Fin n), C_max c₁ ρ₁ (Gamma A B C Q R) D₀ ∂μ₀ :=
        integral_mono_ae hval_int (integrable_const _) (hae_x₀.mono fun x₀ hx₀ ↦
          (truncRolloutCost_le_valFun_le_C_max A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀
            (htraj x₀ hx₀) 0).2.2)
    _ = C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by rw [integral_const, probReal_univ, one_smul]

/-- **Truncation tail bound for expected cost (`arxiv.tex:1305-1308`)**:
`0 ≤ costFun K' - truncExpectedCost K' T ≤ C_max c₁ ρ₁ Γ D₀ * ((ρ₁ + 1) / 2)^(2(T + 1))`. -/
theorem costFun_sub_truncExpectedCost_le {n p d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' c₁ ρ₁ D₀ σ_x : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    {K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} (hK' : ‖K' - linK A B C Q R‖ ≤ 1)
    (htraj : ∀ x₀, ‖x₀‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖) (T : ℕ) :
    0 ≤ costFun μ₀ A B C Q R φ K' - truncExpectedCost μ₀ A B C Q R φ K' T ∧
      costFun μ₀ A B C Q R φ K' - truncExpectedCost μ₀ A B C Q R φ K' T ≤
        C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ((ρ₁ + 1) / 2) ^ (2 * (T + 1)) := by
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hInit).1
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hae_x₀ : ∀ᵐ x₀ ∂μ₀, ‖x₀‖ ≤ D₀ := (initDistrAssump_iff.mp hInit).2.2.2.1
  have hQpsd : Q.PosSemidef := (costAssump_iff.mp hCost).2.1.posSemidef
  have hRpsd : R.PosSemidef := (costAssump_iff.mp hCost).2.2.1.posSemidef
  set ρ : ℝ := (ρ₁ + 1) / 2
  have hρ_def : ρ = (ρ₁ + 1) / 2 := rfl
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith [hρ₁.1]
  have hρ_lt1 : ρ < 1 := by rw [hρ_def]; linarith [hρ₁.2]
  have hρ2_lt1 : ρ ^ 2 < 1 := by nlinarith
  have hρ2_nn : 0 ≤ ρ ^ 2 := sq_nonneg _
  have h_meas_tr : ∀ N : ℕ, Measurable fun x₀ ↦ truncRolloutCost A B C Q R φ K' x₀ N := fun N ↦ by
    have hcont : Continuous fun x₀ ↦ truncRolloutCost A B C Q R φ (K' + 0) x₀ N :=
      (continuous_truncRolloutCost_pair A B C Q R hFeat.continuous K' N).comp
        (continuous_const.prodMk continuous_id)
    simpa only [add_zero] using hcont.measurable
  have htr_int : Integrable (fun x₀ ↦ truncRolloutCost A B C Q R φ K' x₀ T) μ₀ :=
    Integrable.of_bound (h_meas_tr T).aestronglyMeasurable (C_max c₁ ρ₁ (Gamma A B C Q R) D₀)
      (hae_x₀.mono fun x₀ hx₀ ↦ by
        have hbd := truncRolloutCost_le_valFun_le_C_max A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK'
          hx₀ (htraj x₀ hx₀) T
        rw [Real.norm_of_nonneg hbd.1]
        exact hbd.2.1.trans hbd.2.2)
  have hpt : ∀ x₀, ‖x₀‖ ≤ D₀ →
      0 ≤ valFun A B C Q R φ K' x₀ - truncRolloutCost A B C Q R φ K' x₀ T ∧
        valFun A B C Q R φ K' x₀ - truncRolloutCost A B C Q R φ K' x₀ T ≤
          C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ρ ^ (2 * (T + 1)) := by
    intro x₀ hx₀
    let a : ℕ → ℝ := fun t ↦
      stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t))
    let M : ℝ := 3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2)
    have ha_nn : ∀ t, 0 ≤ a t := fun t ↦ stageCost_nonneg hQpsd hRpsd _ _
    have ha_le : ∀ t, a t ≤ M * (ρ ^ 2) ^ t := fun t ↦
      stageCost_traj_le_M A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀ (htraj x₀ hx₀) t
    have hgeom_sum : Summable (fun t : ℕ ↦ M * (ρ ^ 2) ^ t) :=
      (summable_geometric_of_lt_one hρ2_nn hρ2_lt1).mul_left M
    have ha_sum : Summable a := Summable.of_nonneg_of_le ha_nn ha_le hgeom_sum
    have hsplit : valFun A B C Q R φ K' x₀ - truncRolloutCost A B C Q R φ K' x₀ T =
        ∑' k : ℕ, a (k + (T + 1)) := by
      rw [valFun_def, truncRolloutCost_def]
      have hadd := ha_sum.sum_add_tsum_nat_add (T + 1)
      linarith
    rw [hsplit]
    refine ⟨tsum_nonneg fun _ ↦ ha_nn _, ?_⟩
    have ha_shift_sum : Summable (fun k : ℕ ↦ a (k + (T + 1))) :=
      (summable_nat_add_iff (T + 1)).2 ha_sum
    have hgeom_shift : Summable (fun k : ℕ ↦ (M * (ρ ^ 2) ^ (T + 1)) * (ρ ^ 2) ^ k) :=
      (summable_geometric_of_lt_one hρ2_nn hρ2_lt1).mul_left _
    have hle_shift :
        ∀ k : ℕ, a (k + (T + 1)) ≤ (M * (ρ ^ 2) ^ (T + 1)) * (ρ ^ 2) ^ k := fun k ↦ by
      calc a (k + (T + 1)) ≤ M * (ρ ^ 2) ^ (k + (T + 1)) := ha_le (k + (T + 1))
        _ = (M * (ρ ^ 2) ^ (T + 1)) * (ρ ^ 2) ^ k := by rw [pow_add]; ring
    calc ∑' k : ℕ, a (k + (T + 1))
        ≤ ∑' k : ℕ, (M * (ρ ^ 2) ^ (T + 1)) * (ρ ^ 2) ^ k :=
          ha_shift_sum.tsum_le_tsum hle_shift hgeom_shift
      _ = (M * (1 - ρ ^ 2)⁻¹) * (ρ ^ 2) ^ (T + 1) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hρ2_nn hρ2_lt1]; ring
      _ ≤ (M * (1 - ρ)⁻¹) * (ρ ^ 2) ^ (T + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hρ2_nn _)
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (by nlinarith)) (by positivity)
      _ = C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ρ ^ (2 * (T + 1)) := by
          rw [C_max_def, ← pow_mul]
          have h1ρ : 1 - ρ₁ ≠ 0 := by linarith [hρ₁.2]
          have h1ρ_half : 1 - ρ = (1 - ρ₁) / 2 := by simp only [ρ]; ring
          rw [h1ρ_half]
          simp only [M]
          field_simp [h1ρ]
          ring
  have hval_tendsto : ∀ᵐ x₀ ∂μ₀,
      Tendsto (fun N : ℕ ↦ truncRolloutCost A B C Q R φ K' x₀ N) atTop
        (𝓝 (valFun A B C Q R φ K' x₀)) := by
    refine hae_x₀.mono fun x₀ hx₀ ↦ ?_
    let a : ℕ → ℝ := fun t ↦
      stageCost Q R (traj A B C φ K' x₀ t) (policyAct φ K' (traj A B C φ K' x₀ t))
    let M : ℝ := 3 * (1 + Gamma A B C Q R) ^ 2 * ((2 * c₁) ^ 2 * D₀ ^ 2)
    have ha_sum : Summable a :=
      Summable.of_nonneg_of_le (fun t ↦ stageCost_nonneg hQpsd hRpsd _ _)
        (fun t ↦ stageCost_traj_le_M A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀
          (htraj x₀ hx₀) t)
        ((summable_geometric_of_lt_one hρ2_nn hρ2_lt1).mul_left M)
    simpa [Function.comp_def, truncRolloutCost_def, valFun_def] using
      (ha_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hval_int : Integrable (fun x₀ ↦ valFun A B C Q R φ K' x₀) μ₀ :=
    Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ (h_meas_tr N).aestronglyMeasurable)
        hval_tendsto)
      (C_max c₁ ρ₁ (Gamma A B C Q R) D₀)
      (hae_x₀.mono fun x₀ hx₀ ↦ by
        rw [Real.norm_of_nonneg (valFun_nonneg A B C hQpsd hRpsd φ K' x₀)]
        exact (truncRolloutCost_le_valFun_le_C_max A B C Q R hCost hFeat hℓ1 hc₁ hρ₁ hD₀ hK' hx₀
          (htraj x₀ hx₀) 0).2.2)
  rw [costFun_def, truncExpectedCost_def, ← integral_sub hval_int htr_int]
  refine ⟨integral_nonneg_of_ae (hae_x₀.mono fun x₀ hx₀ ↦ (hpt x₀ hx₀).1), ?_⟩
  calc ∫ x₀, (valFun A B C Q R φ K' x₀ - truncRolloutCost A B C Q R φ K' x₀ T) ∂μ₀
      ≤ ∫ _ : EuclideanSpace ℝ (Fin n),
          C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ρ ^ (2 * (T + 1)) ∂μ₀ :=
        integral_mono_ae (hval_int.sub htr_int) (integrable_const _)
          (hae_x₀.mono fun x₀ hx₀ ↦ (hpt x₀ hx₀).2)
    _ = C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ρ ^ (2 * (T + 1)) := by
        rw [integral_const, probReal_univ, one_smul]

/-- **Truncation-horizon bias bound `e₅ ≤ e_grad / 6` (`\label{eq:e_5}`, `arxiv.tex:1309-1312`)**:
for any realization `U : Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ` with `‖U j‖ ≤ r`, if every
perturbed policy `K + U j` obeys the trajectory decay bound and
`T ≥ (1 - ρ₁)⁻¹ * log (6 * policyDim p n d * C_max / (e_grad * r))`, then the deterministic
truncation bias satisfies `e₅ ≤ e_grad / 6`. -/
theorem truncation_tail_norm_le {n p d J : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {σ ℓ ℓ' c₁ ρ₁ D₀ σ_x r e_grad : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hD : 1 ≤ policyDim p n d) (hr : 0 < r) (he : 0 < e_grad) (hJ_pos : 0 < J)
    {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {U : Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hU_norm : ∀ j, ‖U j‖ ≤ r) (hKU_ball : ∀ j, ‖(K + U j) - linK A B C Q R‖ ≤ 1)
    (htraj : ∀ j x₀, ‖x₀‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ (K + U j) x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖)
    {T : ℕ}
    (hT : (1 / (1 - ρ₁)) * Real.log (6 * (policyDim p n d : ℝ) *
      C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) ≤ (T : ℝ)) :
    ‖(J : ℝ)⁻¹ • ∑ j : Fin J,
        (((policyDim p n d : ℝ) / r ^ 2) *
          truncExpectedCost μ₀ A B C Q R φ (K + U j) T) • U j -
      (J : ℝ)⁻¹ • ∑ j : Fin J,
        (((policyDim p n d : ℝ) / r ^ 2) *
          costFun μ₀ A B C Q R φ (K + U j)) • U j‖ ≤ e_grad / 6 := by
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hΓ1 : 1 ≤ Gamma A B C Q R := one_le_gamma A B C Q R
  have h1ρ_pos : 0 < 1 - ρ₁ := sub_pos.2 hρ₁.2
  have hCmax_pos : 0 < C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
    rw [C_max_def]; positivity
  have hD_pos : (0 : ℝ) < policyDim p n d := Nat.cast_pos.2 (by omega)
  have hJ_real : (0 : ℝ) < J := Nat.cast_pos.2 hJ_pos
  set ρ : ℝ := (ρ₁ + 1) / 2
  have hρ_def : ρ = (ρ₁ + 1) / 2 := rfl
  have hρ_pos : 0 < ρ := by rw [hρ_def]; linarith [hρ₁.1]
  have hρ_pow : ρ ^ (2 * (T + 1)) ≤
      e_grad * r / (6 * (policyDim p n d : ℝ) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀) := by
    have hlog_ρ : Real.log ρ ≤ -(1 - ρ₁) / 2 := by
      have h1 := Real.log_le_sub_one_of_pos hρ_pos
      linarith [show ρ = (ρ₁ + 1) / 2 from rfl]
    have hT_mul : Real.log (6 * (policyDim p n d : ℝ) *
        C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) ≤ (1 - ρ₁) * (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hT h1ρ_pos.le
      have hsimp : (1 - ρ₁) * (1 / (1 - ρ₁) * Real.log (6 * (policyDim p n d : ℝ) *
          C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r))) =
          Real.log (6 * (policyDim p n d : ℝ) *
            C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) := by
        have hne : 1 - ρ₁ ≠ 0 := h1ρ_pos.ne'; field_simp
      linarith
    have hlog_lhs : Real.log (ρ ^ (2 * (T + 1))) ≤
        Real.log (e_grad * r /
          (6 * (policyDim p n d : ℝ) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀)) := by
      rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      have hrec : Real.log (e_grad * r /
          (6 * (policyDim p n d : ℝ) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀)) =
          -Real.log (6 * (policyDim p n d : ℝ) *
            C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) := by
        rw [← Real.log_inv, inv_div]
      rw [hrec]
      have h2 : 2 * ((T : ℝ) + 1) * Real.log ρ ≤ -((T : ℝ) + 1) * (1 - ρ₁) := by
        nlinarith [hlog_ρ, (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
      nlinarith [h1ρ_pos]
    exact (Real.log_le_log_iff (pow_pos hρ_pos _) (by positivity)).1 hlog_lhs
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)]
  calc (J : ℝ)⁻¹ * ‖∑ j : Fin J,
        ((((policyDim p n d : ℝ) / r ^ 2) *
            truncExpectedCost μ₀ A B C Q R φ (K + U j) T) • U j -
          (((policyDim p n d : ℝ) / r ^ 2) * costFun μ₀ A B C Q R φ (K + U j)) • U j)‖
      ≤ (J : ℝ)⁻¹ * ∑ j : Fin J,
          ‖(((policyDim p n d : ℝ) / r ^ 2) *
              truncExpectedCost μ₀ A B C Q R φ (K + U j) T) • U j -
            (((policyDim p n d : ℝ) / r ^ 2) * costFun μ₀ A B C Q R φ (K + U j)) • U j‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hJ_real.le)
    _ ≤ (J : ℝ)⁻¹ * ∑ _j : Fin J, (e_grad / 6) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
          (inv_nonneg.2 hJ_real.le)
        rw [← sub_smul, norm_smul, Real.norm_eq_abs]
        have hdiff := costFun_sub_truncExpectedCost_le A B C Q R hCost hFeat hℓ1 hInit hc₁ hρ₁
          (hKU_ball j) (htraj j) T
        have habs : |((policyDim p n d : ℝ) / r ^ 2) *
              truncExpectedCost μ₀ A B C Q R φ (K + U j) T -
            ((policyDim p n d : ℝ) / r ^ 2) * costFun μ₀ A B C Q R φ (K + U j)| =
            ((policyDim p n d : ℝ) / r ^ 2) *
              (costFun μ₀ A B C Q R φ (K + U j) -
                truncExpectedCost μ₀ A B C Q R φ (K + U j) T) := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity :
            (0 : ℝ) ≤ (policyDim p n d : ℝ) / r ^ 2), abs_sub_comm, abs_of_nonneg hdiff.1]
        rw [habs]
        calc ((policyDim p n d : ℝ) / r ^ 2 *
              (costFun μ₀ A B C Q R φ (K + U j) -
                truncExpectedCost μ₀ A B C Q R φ (K + U j) T)) * ‖U j‖
            ≤ ((policyDim p n d : ℝ) / r ^ 2 *
                (C_max c₁ ρ₁ (Gamma A B C Q R) D₀ * ρ ^ (2 * (T + 1)))) * r :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff.2 (by positivity)) (hU_norm j)
                (norm_nonneg _) (by positivity)
          _ = ((policyDim p n d : ℝ) / r) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀ *
                ρ ^ (2 * (T + 1)) := by
              have hr_ne : r ≠ 0 := hr.ne'; field_simp
          _ ≤ ((policyDim p n d : ℝ) / r) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀ *
                (e_grad * r /
                  (6 * (policyDim p n d : ℝ) * C_max c₁ ρ₁ (Gamma A B C Q R) D₀)) :=
              mul_le_mul_of_nonneg_left hρ_pow (by positivity)
          _ = e_grad / 6 := by
              have hr_ne : r ≠ 0 := hr.ne'
              have hD_ne : (policyDim p n d : ℝ) ≠ 0 := hD_pos.ne'
              have hC_ne : C_max c₁ ρ₁ (Gamma A B C Q R) D₀ ≠ 0 := hCmax_pos.ne'
              field_simp
    _ = e_grad / 6 := by simp [hJ_real.ne']

/-- Trace inner-product continuous linear functional `Δ ↦ Tr(Gᵀ Δ)` on policy matrices,
using `Matrix.module` (so it agrees definitionally with `HasFDerivAt` on `Matrix`). -/
def policyInnerCLM {p n d : ℕ} (G : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix (Fin p) (Fin n ⊕ Fin d) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun Δ ↦ (Gᵀ * Δ).trace
       map_add' := fun A B ↦ by simp only [Matrix.mul_add, Matrix.trace_add]
       map_smul' := fun c A ↦ by simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
         RingHom.id_apply] } : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ →ₗ[ℝ] ℝ)

@[simp]
theorem policyInnerCLM_apply {p n d : ℕ} (G Δ : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    policyInnerCLM G Δ = (Gᵀ * Δ).trace := by
  rfl

/-- Canonical Euclidean surrogate `ℝ^{p × (n + d)}` isometric to policy matrices under Frobenius
norm. -/
abbrev PolicyEuclid (p n d : ℕ) :=
  EuclideanSpace ℝ (Fin p × (Fin n ⊕ Fin d))

/-- Conversion from the Euclidean surrogate `PolicyEuclid p n d` to a policy matrix. -/
def euclidToPolicyMat {p n d : ℕ} (x : PolicyEuclid p n d) :
    Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  Matrix.of fun i j ↦ x.ofLp (i, j)

theorem euclidToPolicyMat_def {p n d : ℕ} (x : PolicyEuclid p n d) :
    euclidToPolicyMat x = Matrix.of fun i j ↦ x.ofLp (i, j) := by
  rfl

@[simp]
theorem euclidToPolicyMat_apply {p n d : ℕ} (x : PolicyEuclid p n d) (i : Fin p)
    (j : Fin n ⊕ Fin d) :
    euclidToPolicyMat x i j = x (i, j) := by
  rfl

/-- Conversion from a policy matrix to the Euclidean surrogate `PolicyEuclid p n d`. -/
def policyMatToEuclid {p n d : ℕ} (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    PolicyEuclid p n d :=
  WithLp.toLp 2 fun ij ↦ M ij.1 ij.2

theorem policyMatToEuclid_def {p n d : ℕ} (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    policyMatToEuclid M = WithLp.toLp 2 fun ij ↦ M ij.1 ij.2 := by
  rfl

@[simp]
theorem policyMatToEuclid_apply {p n d : ℕ} (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (ij : Fin p × (Fin n ⊕ Fin d)) :
    policyMatToEuclid M ij = M ij.1 ij.2 := by
  rfl

/-- Continuous linear equivalence map `PolicyEuclid p n d →L[ℝ] Matrix (Fin p) (Fin n ⊕ Fin d) ℝ`.
-/
def euclidToPolicyMatCLM (p n d : ℕ) :
    PolicyEuclid p n d →L[ℝ] Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := euclidToPolicyMat
       map_add' := fun x y ↦ by ext i j; rfl
       map_smul' := fun c x ↦ by ext i j; rfl } :
      PolicyEuclid p n d →ₗ[ℝ] Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)

theorem euclidToPolicyMatCLM_def (p n d : ℕ) :
    (euclidToPolicyMatCLM p n d : PolicyEuclid p n d → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) =
      euclidToPolicyMat := by
  rfl

@[simp]
theorem euclidToPolicyMatCLM_apply {p n d : ℕ} (x : PolicyEuclid p n d) :
    euclidToPolicyMatCLM p n d x = euclidToPolicyMat x := by
  rfl

/-- Left inverse identity `euclidToPolicyMat (policyMatToEuclid M) = M`. -/
@[simp]
theorem euclidToPolicyMat_policyMatToEuclid {p n d : ℕ} (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    euclidToPolicyMat (policyMatToEuclid M) = M := by
  ext i j; rfl

/-- Right inverse identity `policyMatToEuclid (euclidToPolicyMat x) = x`. -/
@[simp]
theorem policyMatToEuclid_euclidToPolicyMat {p n d : ℕ} (x : PolicyEuclid p n d) :
    policyMatToEuclid (euclidToPolicyMat x) = x := by
  ext ⟨i, j⟩; rfl

/-- Additivity of `policyMatToEuclid`. -/
theorem policyMatToEuclid_add {p n d : ℕ} (M N : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    policyMatToEuclid (M + N) = policyMatToEuclid M + policyMatToEuclid N := by
  ext ⟨i, j⟩; rfl

/-- Subtraction compatibility of `policyMatToEuclid`. -/
theorem policyMatToEuclid_sub {p n d : ℕ} (M N : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    policyMatToEuclid (M - N) = policyMatToEuclid M - policyMatToEuclid N := by
  ext ⟨i, j⟩; rfl

/-- Scalar-multiplication compatibility of `policyMatToEuclid`. -/
theorem policyMatToEuclid_smul {p n d : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    policyMatToEuclid (c • M) = c • policyMatToEuclid M := by
  ext ⟨i, j⟩; rfl

/-- `policyMatToEuclid` preserves the Frobenius / Euclidean norm. -/
theorem norm_policyMatToEuclid {p n d : ℕ} (M : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖policyMatToEuclid M‖ = ‖M‖ := by
  rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [policyMatToEuclid]

/-- `euclidToPolicyMat` preserves the Euclidean / Frobenius norm. -/
theorem norm_euclidToPolicyMat {p n d : ℕ} (x : PolicyEuclid p n d) :
    ‖euclidToPolicyMat x‖ = ‖x‖ := by
  rw [← norm_policyMatToEuclid, policyMatToEuclid_euclidToPolicyMat]

/-- Dimension of the Euclidean policy surrogate `PolicyEuclid p n d`. -/
theorem finrank_policyEuclid (p n d : ℕ) :
    Module.finrank ℝ (PolicyEuclid p n d) = policyDim p n d := by
  rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin, policyDim_def]

/-- Uniform probability measure `Sphere(r)` on the Frobenius sphere of radius `r` in
`Matrix (Fin p) (Fin n ⊕ Fin d) ℝ`, obtained by pushing forward `sphereMeasure` from
`EuclideanSpace ℝ (Fin p × (Fin n ⊕ Fin d))`. -/
def policySphereMeasure (p n d : ℕ) (r : ℝ) : Measure (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :=
  (sphereMeasure (PolicyEuclid p n d) r).map euclidToPolicyMat

theorem policySphereMeasure_def (p n d : ℕ) (r : ℝ) :
    policySphereMeasure p n d r =
      (sphereMeasure (PolicyEuclid p n d) r).map euclidToPolicyMat := by
  rfl

theorem isProbabilityMeasure_policySphereMeasure {p n d : ℕ} (hD : 1 ≤ policyDim p n d)
    (r : ℝ) : IsProbabilityMeasure (policySphereMeasure p n d r) := by
  have hpos : 0 < Module.finrank ℝ (PolicyEuclid p n d) := by
    rw [finrank_policyEuclid]; omega
  have : Nontrivial (PolicyEuclid p n d) := (Module.finrank_pos_iff (R := ℝ)).mp hpos
  have : IsProbabilityMeasure (sphereMeasure (PolicyEuclid p n d) r) :=
    isProbabilityMeasure_sphereMeasure _ r
  have hm : Measurable (euclidToPolicyMat (p := p) (n := n) (d := d)) :=
    (euclidToPolicyMatCLM p n d).continuous.measurable
  exact ⟨by
    rw [policySphereMeasure_def, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
      measure_univ]⟩

end RolloutAndPolicySphere

end Papers.arxiv_2303_08431

end
end
