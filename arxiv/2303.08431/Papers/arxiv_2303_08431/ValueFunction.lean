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

public import Papers.arxiv_2303_08431.TrajectoryStability

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Value Function Decomposition, Trace Form, and Rollout Bound

This module proves summability of squared closed-loop trajectory norms and stage costs, the
infinite-horizon Bellman equations for `valFun` and `G_K`, the quadratic-plus-residual
decomposition `V_K(x) = xᵀ P_{K₁} x + G_K(x)`, the matrix-trace series representation of `G_K`,
and the uniform rollout upper bound `C_max` for the nearly linear-quadratic regulator under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_08431.summable_norm_traj_sq`, `tsum_norm_traj_sq_le`,
  `summable_stageCost_traj`, `summable_gStage_traj`: summability and geometric series bounds along
  stabilizing rollouts.
* `Papers.arxiv_2303_08431.valFun_eq_stageCost_add_valFun_succ`,
  `G_K_eq_gStage_add_G_K_succ`: Bellman recursions for `valFun` and `G_K`.
* `Papers.arxiv_2303_08431.valFun_eq_quad_add_G_K`, `G_K_eq_trace`, `valFun_le_C_max`:
  quadratic-plus-residual decomposition, matrix-trace form of `G_K`, and uniform upper bound
  `C_max`.

## Source correspondence

* `arxiv.tex`, Lemma 6.3 and
  Equation `\label{eq:C_max}`, `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ D₀ σ δ : ℝ}

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def traceMulCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) : Matrix κ ι ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ (M * X).trace
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r X ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl }

end

/-! ### Value Function Decomposition, Trace Form, and Rollout Bound (Lemma 6.3) -/

/-- Split a summable `ℕ`-indexed series into its `t = 0` term and shifted tail. -/
theorem tsum_eq_zero_add_succ {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ → E} (hf : Summable f) : (∑' t : ℕ, f t) = f 0 + ∑' t : ℕ, f (t + 1) := by
  have hshift : Summable (fun t : ℕ ↦ f (t + 1)) := hf.comp_injective Nat.succ_injective
  have h1 : Tendsto (fun N ↦ ∑ t ∈ Finset.range (N + 1), f t) atTop (𝓝 (∑' t : ℕ, f t)) :=
    hf.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N ↦ f 0 + ∑ t ∈ Finset.range N, f (t + 1)) atTop
      (𝓝 (f 0 + ∑' t : ℕ, f (t + 1))) := tendsto_const_nhds.add hshift.hasSum.tendsto_sum_nat
  rw [show (fun N ↦ ∑ t ∈ Finset.range (N + 1), f t) =
    fun N ↦ f 0 + ∑ t ∈ Finset.range N, f (t + 1) from
    funext fun N ↦ by rw [Finset.sum_range_succ', add_comm]] at h1
  exact tendsto_nhds_unique h1 h2

/-- Inner product with `M.toEuclideanLin v` expressed as a matrix-vector dot product. -/
theorem inner_toEuclideanLin_eq_dotProduct {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
    WithLp.ofLp_toLp, dotProduct_comm]

/-- Trace identity `⟪u, M.toEuclideanLin v⟫_ℝ = (M * Matrix.vecMulVec v.ofLp u.ofLp).trace`. -/
theorem inner_toEuclideanLin_eq_trace_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = (M * Matrix.vecMulVec v.ofLp u.ofLp).trace := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Adjoint identity `⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ`. -/
theorem inner_toEuclideanLin_transpose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin u, v⟫_ℝ = ⟪u, Mᵀ.toEuclideanLin v⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Matrix.transpose_apply]; ring

/-- Bilinear conjugation identity for `Mᵀ * R * N` under `Matrix.toEuclideanLin`. -/
theorem inner_toEuclideanLin_conj {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (M : Matrix κ ι ℝ) (R : Matrix κ κ ℝ) (N : Matrix κ μ ℝ)
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ μ) :
    ⟪M.toEuclideanLin u, R.toEuclideanLin (N.toEuclideanLin v)⟫_ℝ =
      ⟪u, (Mᵀ * R * N).toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_transpose, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply,
    Matrix.mul_assoc]

/-- Expansion of a symmetric quadratic form `⟪u + w, M.toEuclideanLin (u + w)⟫_ℝ`. -/
theorem inner_symm_add_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsSymm) (u w : EuclideanSpace ℝ ι) :
    ⟪u + w, M.toEuclideanLin (u + w)⟫_ℝ =
      ⟪u, M.toEuclideanLin u⟫_ℝ + ⟪w, M.toEuclideanLin w⟫_ℝ +
        2 * ⟪u, M.toEuclideanLin w⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right]
  have hcomm : ⟪w, M.toEuclideanLin u⟫_ℝ = ⟪u, M.toEuclideanLin w⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_transpose, hM.eq]
  linarith

/-- Spectral-norm bound `|⟪u, M.toEuclideanLin v⟫_ℝ| ≤ spectralNorm M * ‖u‖ * ‖v‖`. -/
theorem abs_inner_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι κ ℝ) (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    |⟪u, M.toEuclideanLin v⟫_ℝ| ≤ Matrix.spectralNorm M * ‖u‖ * ‖v‖ :=
  (abs_real_inner_le_norm u _).trans <|
    (mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le_spectralNorm M v)
      (norm_nonneg u)).trans_eq (by ring)

/-- Frobenius norm of a rank-one outer product `Matrix.vecMulVec u.ofLp v.ofLp`. -/
theorem frobenius_norm_vecMulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : EuclideanSpace ℝ ι) (v : EuclideanSpace ℝ κ) :
    ‖Matrix.vecMulVec u.ofLp v.ofLp‖ = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Matrix.vecMulVec_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Summability of squared trajectory state norms along a stabilizing rollout. -/
theorem summable_norm_traj_sq (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦ ‖traj A B C φ K x₀ t‖ ^ 2) := by
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    ((summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left ((2 * c₁) ^ 2 * ‖x₀‖ ^ 2))
  have ht := traj_norm_le hφ hc₁ hρ₁ hK hℓ x₀ t; rw [hρ_eq] at ht
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)

/-- Explicit geometric bound on `∑' t, ‖traj A B C φ K x₀ t‖ ^ 2`. -/
theorem tsum_norm_traj_sq_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) :
    (∑' t : ℕ, ‖traj A B C φ K x₀ t‖ ^ 2) ≤
      (2 * c₁) ^ 2 * ‖x₀‖ ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2) := by
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
    ((2 * c₁) ^ 2 * ‖x₀‖ ^ 2)
  have hle : ∀ t : ℕ, ‖traj A B C φ K x₀ t‖ ^ 2 ≤ ((2 * c₁) ^ 2 * ‖x₀‖ ^ 2) * (ρ ^ 2) ^ t :=
    fun t ↦ by
      have ht := traj_norm_le hφ hc₁ hρ₁ hK hℓ x₀ t; rw [hρ_eq] at ht
      exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (by ring)
  calc (∑' t : ℕ, ‖traj A B C φ K x₀ t‖ ^ 2)
      ≤ ∑' t : ℕ, ((2 * c₁) ^ 2 * ‖x₀‖ ^ 2) * (ρ ^ 2) ^ t :=
        (summable_norm_traj_sq hφ hc₁ hρ₁ hK hℓ x₀).tsum_le_tsum hle hgeom
    _ = (2 * c₁) ^ 2 * ‖x₀‖ ^ 2 / (1 - ρ ^ 2) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring

/-- Summability and `‖∑' t, f t‖` bound for terms bounded by `M * ‖traj ... t‖ ^ 2`. -/
theorem norm_tsum_le_of_traj_sq {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    {M : ℝ} {f : ℕ → E} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hbd : ∀ t, ‖f t‖ ≤ M * ‖traj A B C φ K x₀ t‖ ^ 2) (hM : 0 ≤ M) :
    Summable f ∧
      ‖∑' t : ℕ, f t‖ ≤ (M * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * ‖x₀‖ ^ 2 := by
  have hsq := (summable_norm_traj_sq hφ hc₁ hρ₁ hK hℓ x₀).mul_left M
  have hfn : Summable (fun t ↦ ‖f t‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hsq
  refine ⟨hfn.of_norm, ?_⟩
  calc ‖∑' t : ℕ, f t‖ ≤ ∑' t : ℕ, M * ‖traj A B C φ K x₀ t‖ ^ 2 :=
        (norm_tsum_le_tsum_norm hfn).trans (hfn.tsum_le_tsum hbd hsq)
    _ ≤ M * ((2 * c₁) ^ 2 * ‖x₀‖ ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) := by
        rw [tsum_mul_left]
        exact mul_le_mul_of_nonneg_left (tsum_norm_traj_sq_le hφ hc₁ hρ₁ hK hℓ x₀) hM
    _ = (M * (2 * c₁) ^ 2 / (1 - ((ρ₁ + 1) / 2) ^ 2)) * ‖x₀‖ ^ 2 := by ring

/-- Quadratic norm bound on the instantaneous stage cost under `policyAct φ K x`. -/
theorem abs_stageCost_policyAct_le (hφ : FeatureAssump φ ℓ ℓ')
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |stageCost Q R x (policyAct φ K x)| ≤
      (Matrix.spectralNorm Q +
        (1 + ℓ ^ 2) * Matrix.spectralNorm R * Matrix.spectralNorm K ^ 2) * ‖x‖ ^ 2 := by
  rw [stageCost_def, policyAct_def, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  have h1 : |⟪x, Q.toEuclideanLin x⟫_ℝ| ≤ Matrix.spectralNorm Q * ‖x‖ ^ 2 := by
    simpa [sq, mul_assoc] using abs_inner_toEuclideanLin_le Q x x
  have hKψ : ‖K.toEuclideanLin (psi φ x)‖ ≤
      Matrix.spectralNorm K * Real.sqrt (1 + ℓ ^ 2) * ‖x‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm K _).trans <|
      (mul_le_mul_of_nonneg_left (norm_psi_le hφ x) (Matrix.spectralNorm_nonneg K)).trans_eq
        (by ring)
  have h2 : |⟪K.toEuclideanLin (psi φ x), R.toEuclideanLin (K.toEuclideanLin (psi φ x))⟫_ℝ| ≤
      (1 + ℓ ^ 2) * Matrix.spectralNorm R * Matrix.spectralNorm K ^ 2 * ‖x‖ ^ 2 := by
    calc |⟪K.toEuclideanLin (psi φ x), R.toEuclideanLin (K.toEuclideanLin (psi φ x))⟫_ℝ|
        ≤ Matrix.spectralNorm R * ‖K.toEuclideanLin (psi φ x)‖ ^ 2 := by
          simpa [sq, mul_assoc] using abs_inner_toEuclideanLin_le R _ _
      _ ≤ Matrix.spectralNorm R * (Matrix.spectralNorm K * Real.sqrt (1 + ℓ ^ 2) * ‖x‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hKψ 2)
            (Matrix.spectralNorm_nonneg R)
      _ = (1 + ℓ ^ 2) * Matrix.spectralNorm R * Matrix.spectralNorm K ^ 2 * ‖x‖ ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact (abs_add_le _ _).trans (by linarith)

/-- Quadratic norm bound on the nonlinear residual stage cost `gStage`. -/
theorem abs_gStage_le (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    |gStage A B C Q R φ K x| ≤
      (Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 +
        2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ) * ‖x‖ ^ 2 := by
  rw [gStage_def]
  have hφx : ‖φ x‖ ≤ ℓ * ‖x‖ := hφ.norm_le x
  have h1 : |⟪φ x, (F22_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ| ≤
      Matrix.spectralNorm (F22_K A B C Q R K) * ℓ ^ 2 * ‖x‖ ^ 2 :=
    (by simpa [sq, mul_assoc] using abs_inner_toEuclideanLin_le (F22_K A B C Q R K) (φ x) (φ x) :
      _ ≤ Matrix.spectralNorm (F22_K A B C Q R K) * ‖φ x‖ ^ 2).trans <|
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hφx 2)
        (Matrix.spectralNorm_nonneg _)).trans_eq (by ring)
  have h2 : |2 * ⟪x, (F12_K A B C Q R K).toEuclideanLin (φ x)⟫_ℝ| ≤
      2 * Matrix.spectralNorm (F12_K A B C Q R K) * ℓ * ‖x‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left (abs_inner_toEuclideanLin_le _ _ _) (by norm_num)).trans <|
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφx
        (mul_nonneg (Matrix.spectralNorm_nonneg _) (norm_nonneg _))) (by norm_num)).trans_eq
        (by ring)
  exact (abs_add_le _ _).trans (by linarith)

/-- Summability of instantaneous stage costs along a stabilizing trajectory. -/
theorem summable_stageCost_traj (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦
      stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t))) := by
  have := Matrix.spectralNorm_nonneg Q; have := Matrix.spectralNorm_nonneg R
  exact (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    simpa only [Real.norm_eq_abs] using abs_stageCost_policyAct_le hφ K _) (by positivity)).1

/-- Summability of residual stage costs `gStage` along a stabilizing trajectory. -/
theorem summable_gStage_traj (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Summable (fun t : ℕ ↦ gStage A B C Q R φ K (traj A B C φ K x₀ t)) := by
  have := hφ.pos_lip.le
  have := Matrix.spectralNorm_nonneg (F22_K A B C Q R K)
  have := Matrix.spectralNorm_nonneg (F12_K A B C Q R K)
  exact (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (fun t ↦ by
    simpa only [Real.norm_eq_abs] using abs_gStage_le A B C Q R hφ K _) (by positivity)).1

/-- Bellman recursion for the infinite-horizon value function `valFun`. -/
theorem valFun_eq_stageCost_add_valFun_succ (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) :
    valFun A B C Q R φ K x₀ =
      stageCost Q R x₀ (policyAct φ K x₀) +
        valFun A B C Q R φ K (traj A B C φ K x₀ 1) := by
  have hs := summable_stageCost_traj Q R hφ hc₁ hρ₁ hK hℓ x₀
  rw [valFun_def, valFun_def, tsum_eq_zero_add_succ hs, traj_zero]
  congr 1; exact tsum_congr fun t ↦ by rw [traj_add A B C φ K x₀ t 1]

/-- Bellman recursion for the residual value function `G_K`. -/
theorem G_K_eq_gStage_add_G_K_succ (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) :
    G_K A B C Q R φ K x₀ =
      gStage A B C Q R φ K x₀ + G_K A B C Q R φ K (traj A B C φ K x₀ 1) := by
  have hs := summable_gStage_traj Q R hφ hc₁ hρ₁ hK hℓ x₀
  rw [G_K_def, G_K_def, tsum_eq_zero_add_succ hs, traj_zero]
  congr 1; exact tsum_congr fun t ↦ by rw [traj_add A B C φ K x₀ t 1]

/-- Quadratic-plus-residual decomposition `V_K(x) = xᵀ P_{K₁} x + G_K(x)`. -/
theorem valFun_eq_quad_add_G_K (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    valFun A B C Q R φ K x₀ =
      ⟪x₀, (P_K1 A B Q R (k1 K)).toEuclideanLin x₀⟫_ℝ + G_K A B C Q R φ K x₀ := by
  let P := P_K1 A B Q R (k1 K)
  have hP : P.IsSymm := isSymm_P_K1 hQ hR hρ₁ hK
  have hlyap := lyapunov_eq_P_K1 Q R hρ₁ hK
  have hstep : ∀ x : EuclideanSpace ℝ (Fin n),
      stageCost Q R x (policyAct φ K x) = ⟪x, P.toEuclideanLin x⟫_ℝ -
        ⟪traj A B C φ K x 1, P.toEuclideanLin (traj A B C φ K x 1)⟫_ℝ +
        gStage A B C Q R φ K x := fun x ↦ by
    have hx1 : traj A B C φ K x 1 =
        (A - B * k1 K).toEuclideanLin x + (C - B * k2 K).toEuclideanLin (φ x) := by
      simpa only [traj_zero] using traj_succ A B C φ K x 0
    rw [stageCost_def, policyAct_eq_neg_k1_sub_k2, map_neg, inner_neg_left, inner_neg_right,
      neg_neg, inner_symm_add_apply hR, hx1, inner_symm_add_apply hP, gStage_def, F22_K_def,
      F12_K_def]
    simp only [map_add, LinearMap.add_apply, inner_add_right, inner_toEuclideanLin_conj]
    have hexp : ⟪x, ((A - B * k1 K)ᵀ * P * (A - B * k1 K) - P + Q +
          (k1 K)ᵀ * R * k1 K).toEuclideanLin x⟫_ℝ = 0 := by rw [hlyap]; simp
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, inner_add_right,
      inner_sub_right] at hexp
    linarith
  have htel : ∀ N : ℕ, ∑ t ∈ Finset.range N,
        stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)) =
      ⟪x₀, P.toEuclideanLin x₀⟫_ℝ -
        ⟪traj A B C φ K x₀ N, P.toEuclideanLin (traj A B C φ K x₀ N)⟫_ℝ +
        ∑ t ∈ Finset.range N, gStage A B C Q R φ K (traj A B C φ K x₀ t) := by
    intro N; induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hstep (traj A B C φ K x₀ N),
        ← traj_add A B C φ K x₀ 1 N, Nat.one_add, Finset.sum_range_succ]; ring
  have hlim_V : Tendsto (fun N ↦ ∑ t ∈ Finset.range N,
      stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)))
      atTop (𝓝 (valFun A B C Q R φ K x₀)) := by
    rw [valFun_def]; exact (summable_stageCost_traj Q R hφ hc₁ hρ₁ hK hℓ x₀).hasSum.tendsto_sum_nat
  have hlim_G : Tendsto (fun N ↦ ∑ t ∈ Finset.range N,
      gStage A B C Q R φ K (traj A B C φ K x₀ t)) atTop (𝓝 (G_K A B C Q R φ K x₀)) := by
    rw [G_K_def]; exact (summable_gStage_traj Q R hφ hc₁ hρ₁ hK hℓ x₀).hasSum.tendsto_sum_nat
  let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hρ_sq_lt : ρ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  have hρ_pos : 0 < ρ := by linarith [hρ₁.1, hρ₁.2, hρ_eq]
  have htail_bd : ∀ N : ℕ,
      ‖⟪traj A B C φ K x₀ N, P.toEuclideanLin (traj A B C φ K x₀ N)⟫_ℝ‖ ≤
        Matrix.spectralNorm P * (2 * c₁ * ‖x₀‖) ^ 2 * (ρ ^ 2) ^ N := fun N ↦ by
    rw [Real.norm_eq_abs]
    have hN := traj_norm_le hφ hc₁ hρ₁ hK hℓ x₀ N; rw [hρ_eq] at hN
    have hP_nn := Matrix.spectralNorm_nonneg P
    calc |⟪traj A B C φ K x₀ N, P.toEuclideanLin (traj A B C φ K x₀ N)⟫_ℝ|
        ≤ Matrix.spectralNorm P * ‖traj A B C φ K x₀ N‖ * ‖traj A B C φ K x₀ N‖ :=
          abs_inner_toEuclideanLin_le P _ _
      _ ≤ Matrix.spectralNorm P * (2 * c₁ * ρ ^ N * ‖x₀‖) * (2 * c₁ * ρ ^ N * ‖x₀‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN hP_nn) hN (norm_nonneg _) (by positivity)
      _ = Matrix.spectralNorm P * (2 * c₁ * ‖x₀‖) ^ 2 * (ρ ^ 2) ^ N := by ring
  have hlim_tail : Tendsto (fun N ↦
      ⟪traj A B C φ K x₀ N, P.toEuclideanLin (traj A B C φ K x₀ N)⟫_ℝ) atTop (𝓝 0) :=
    squeeze_zero_norm htail_bd (by
      simpa only [mul_zero] using Tendsto.const_mul (Matrix.spectralNorm P * (2 * c₁ * ‖x₀‖) ^ 2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hρ_sq_lt))
  rw [funext htel] at hlim_V
  exact tendsto_nhds_unique hlim_V
    (by simpa only [sub_zero] using (tendsto_const_nhds.sub hlim_tail).add hlim_G)

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private theorem G_K_eq_trace_aux (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    G_K A B C Q R φ K x₀ =
      (F22_K A B C Q R K * ∑' t : ℕ,
        Matrix.vecMulVec (φ (traj A B C φ K x₀ t)).ofLp (φ (traj A B C φ K x₀ t)).ofLp).trace +
      2 * (F12_K A B C Q R K * ∑' t : ℕ,
        Matrix.vecMulVec (φ (traj A B C φ K x₀ t)).ofLp (traj A B C φ K x₀ t).ofLp).trace := by
  let x := fun t ↦ traj A B C φ K x₀ t
  have hsq := summable_norm_traj_sq hφ hc₁ hρ₁ hK hℓ x₀
  have hsum_φφ : Summable (fun t ↦ Matrix.vecMulVec (φ (x t)).ofLp (φ (x t)).ofLp) :=
    Summable.of_norm_bounded (hsq.mul_left (ℓ ^ 2)) fun t ↦ by
      rw [frobenius_norm_vecMulVec, ← sq]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hφ.norm_le _) 2).trans_eq (by ring)
  have hsum_φx : Summable (fun t ↦ Matrix.vecMulVec (φ (x t)).ofLp (x t).ofLp) :=
    Summable.of_norm_bounded (hsq.mul_left ℓ) fun t ↦ by
      rw [frobenius_norm_vecMulVec]
      exact (mul_le_mul_of_nonneg_right (hφ.norm_le _) (norm_nonneg _)).trans_eq (by ring)
  have h1 : (F22_K A B C Q R K * ∑' t, Matrix.vecMulVec (φ (x t)).ofLp (φ (x t)).ofLp).trace =
      ∑' t, (F22_K A B C Q R K * Matrix.vecMulVec (φ (x t)).ofLp (φ (x t)).ofLp).trace :=
    (traceMulCLM (F22_K A B C Q R K)).map_tsum hsum_φφ
  have h2 : (F12_K A B C Q R K * ∑' t, Matrix.vecMulVec (φ (x t)).ofLp (x t).ofLp).trace =
      ∑' t, (F12_K A B C Q R K * Matrix.vecMulVec (φ (x t)).ofLp (x t).ofLp).trace :=
    (traceMulCLM (F12_K A B C Q R K)).map_tsum hsum_φx
  have hs1 : Summable (fun t ↦
      (F22_K A B C Q R K * Matrix.vecMulVec (φ (x t)).ofLp (φ (x t)).ofLp).trace) :=
    hsum_φφ.map (traceMulCLM (F22_K A B C Q R K)) (traceMulCLM (F22_K A B C Q R K)).continuous
  have hs2 : Summable (fun t ↦
      2 * (F12_K A B C Q R K * Matrix.vecMulVec (φ (x t)).ofLp (x t).ofLp).trace) :=
    (hsum_φx.map (traceMulCLM (F12_K A B C Q R K))
      (traceMulCLM (F12_K A B C Q R K)).continuous).mul_left 2
  rw [h1, h2, ← tsum_mul_left, ← hs1.tsum_add hs2, G_K_def]
  exact tsum_congr fun t ↦ by
    rw [gStage_def, inner_toEuclideanLin_eq_trace_vecMulVec,
      inner_toEuclideanLin_eq_trace_vecMulVec]

end

/-- Matrix-trace series representation of the residual value function `G_K`. -/
theorem G_K_eq_trace (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    G_K A B C Q R φ K x₀ =
      (F22_K A B C Q R K * ∑' t : ℕ,
        Matrix.vecMulVec (φ (traj A B C φ K x₀ t)).ofLp (φ (traj A B C φ K x₀ t)).ofLp).trace +
      2 * (F12_K A B C Q R K * ∑' t : ℕ,
        Matrix.vecMulVec (φ (traj A B C φ K x₀ t)).ofLp (traj A B C φ K x₀ t).ofLp).trace :=
  G_K_eq_trace_aux Q R hφ hc₁ hρ₁ hK hℓ x₀

/-- Uniform upper bound `valFun A B C Q R φ K x₀ ≤ C_max c₁ ρ₁ (Gamma A B C Q R) D₀`
when `K ∈ Omega ∩ Lambda (linK ...) δ`, `δ ≤ 1`, `ℓ ≤ 1`, and `‖x₀‖ ≤ D₀`. -/
theorem valFun_le_C_max (hφ : FeatureAssump φ ℓ ℓ') (hcost : CostAssump B Q R σ)
    (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hℓ1 : ℓ ≤ 1)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : ‖x₀‖ ≤ D₀) :
    valFun A B C Q R φ K x₀ ≤ C_max c₁ ρ₁ (Gamma A B C Q R) D₀ := by
  let Γ := Gamma A B C Q R; let ρ := (ρ₁ + 1) / 2
  have hρ_eq : (ρ₁ + 1) / 2 = ρ := rfl
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  have hD₀_nn : 0 ≤ D₀ := (norm_nonneg x₀).trans hx₀
  obtain ⟨_, _, _, hQ_sn, hR_sn, _⟩ := costAssump_iff.mp hcost
  have hK_sn : Matrix.spectralNorm K ≤ 1 + Γ :=
    (Matrix.spectralNorm_le_frobenius_norm K).trans (norm_le_one_add_gamma_of_mem_lambda hK_lam hδ)
  have hcoeff : Matrix.spectralNorm Q +
      (1 + ℓ ^ 2) * Matrix.spectralNorm R * Matrix.spectralNorm K ^ 2 ≤ 3 * (1 + Γ) ^ 2 := by
    have hℓ_sq : 1 + ℓ ^ 2 ≤ 2 := by nlinarith [hφ.pos_lip.le, hℓ1]
    have hRK := (mul_le_mul (mul_le_mul hℓ_sq hR_sn (Matrix.spectralNorm_nonneg R) (by norm_num))
      (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg K) hK_sn 2) (sq_nonneg _)
      (by norm_num)).trans_eq (by ring : 2 * 1 * (1 + Γ) ^ 2 = 2 * (1 + Γ) ^ 2)
    nlinarith [hQ_sn, hRK, hΓ]
  have hbd := (norm_tsum_le_of_traj_sq hφ hc₁ hρ₁ hK hℓ (x₀ := x₀) (fun t ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_stageCost_policyAct_le hφ K _).trans
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))) (by positivity)).2
  have h1mρ₁ : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have h1mρ_pos : 0 < 1 - ρ := by linarith [hρ₁.2, hρ_eq]
  have h1mρ : 1 - ρ ≤ 1 - ρ ^ 2 := by nlinarith [hρ₁.1, hρ₁.2, hρ_eq]
  rw [valFun_def, C_max_def]
  calc (∑' t : ℕ, stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)))
      ≤ (3 * (1 + Γ) ^ 2 * (2 * c₁) ^ 2 / (1 - ρ ^ 2)) * ‖x₀‖ ^ 2 :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbd)
    _ ≤ (3 * (1 + Γ) ^ 2 * (2 * c₁) ^ 2 / (1 - ρ)) * D₀ ^ 2 :=
        mul_le_mul (div_le_div_of_nonneg_left (by positivity) h1mρ_pos h1mρ)
          (pow_le_pow_left₀ (norm_nonneg _) hx₀ 2) (sq_nonneg _) (by positivity)
    _ = 24 * (1 + Γ) ^ 2 * c₁ ^ 2 * D₀ ^ 2 / (1 - ρ₁) := by
        rw [show 1 - ρ = (1 - ρ₁) / 2 by linarith [hρ_eq]]; field_simp [h1mρ₁.ne']; ring

end Papers.arxiv_2303_08431

end
end
