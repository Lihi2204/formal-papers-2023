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

public import Papers.arxiv_2303_08431.BellmanDefs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Trajectory Stability and Closed-Loop Lyapunov Bounds

This module proves the trajectory stability and Jacobian regularity bounds and the discrete
Lyapunov matrix bounds on `P_K1` for the nearly linear-quadratic regulator under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2303_08431.traj_eq_variation_of_constants`, `traj_add`, `traj_norm_le`,
  `traj_sub_norm_le`, `differentiable_traj_init`, `opNorm_fderiv_traj_init_le`,
  `fderiv_traj_init_sub_norm_le`: closed-loop variation of constants, semigroup property,
  exponential decay, Lipschitz continuity, Fréchet differentiability, and Jacobian Lipschitz
  stability with respect to initial state.
* `Papers.arxiv_2303_08431.steinLinearMap_P_K1`, `lyapunov_eq_P_K1`, `isSymm_P_K1`,
  `posSemidef_P_K1`, `posSemidef_P_K1_sub_Q`, `posDef_P_K1`, `norm_le_one_add_gamma_of_mem_lambda`,
  `spectralNorm_P_K1_le_stein`, `spectralNorm_P_K1_lt_C_P`, `spectralNorm_P_K1_le_C_P`:
  discrete Lyapunov properties and spectral norm bound on `P_K1`.

## Source correspondence

* `arxiv.tex`, Lemma 6.6 and
  Lemma 6.7, `arXiv:2303.08431v5`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

variable {n p d : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
  {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
  {R : Matrix (Fin p) (Fin p) ℝ}
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
  {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
  {ℓ ℓ' c₁ ρ₁ c₂ σ δ : ℝ}

/-! ### 1. Trajectory Stability and Initial-State Derivatives (Lemma 6.6) -/

/-- Application of `(1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin` is the identity. -/
theorem toEuclideanLin_one_apply (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by ext i; simp

/-- Compatibility of `Matrix.toEuclideanLin` with matrix multiplication. -/
theorem toEuclideanLin_mul_apply {ι κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (M : Matrix ι κ ℝ) (N : Matrix κ μ ℝ)
    (x : EuclideanSpace ℝ μ) :
    M.toEuclideanLin (N.toEuclideanLin x) = (M * N).toEuclideanLin x := by
  ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem toCLM_toEuclideanLin_one :
    LinearMap.toContinuousLinearMap (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by ext x i; simp

private theorem toCLM_toEuclideanLin_mul {m k : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (N : Matrix (Fin m) (Fin k) ℝ) :
    (LinearMap.toContinuousLinearMap M.toEuclideanLin).comp
        (LinearMap.toContinuousLinearMap N.toEuclideanLin) =
      LinearMap.toContinuousLinearMap (M * N).toEuclideanLin := by
  ext x i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private theorem sum_pow_convolution_le {ρ₁ ρ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hlt : ρ₁ < ρ) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), ρ₁ ^ (t - k) * ρ ^ k ≤ ρ ^ (t + 1) / (ρ - ρ₁) := by
  have hsub : 0 < ρ - ρ₁ := sub_pos.mpr hlt
  induction t with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, pow_zero, pow_zero, mul_one,
      zero_add, pow_one, le_div_iff₀ hsub]; linarith
  | succ t ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hsplit : ∑ x ∈ Finset.range (t + 1), ρ₁ ^ (t + 1 - x) * ρ ^ x =
        ρ₁ * ∑ x ∈ Finset.range (t + 1), ρ₁ ^ (t - x) * ρ ^ x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [show t + 1 - k = (t - k) + 1 by have := Finset.mem_range.mp hk; omega, pow_succ']; ring
    rw [hsplit]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hρ₁) _).trans_eq
      (by rw [pow_succ]; field_simp [hsub.ne']; ring)

private theorem sum_geom_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), ρ ^ k ≤ 1 / (1 - ρ) := by
  have hsub : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction t with
  | zero => rw [Finset.range_one, Finset.sum_singleton, pow_zero, le_div_iff₀ hsub]; linarith
  | succ t ih =>
    rw [Finset.sum_range_succ', pow_zero, show ∑ k ∈ Finset.range (t + 1), ρ ^ (k + 1) =
      ρ * ∑ k ∈ Finset.range (t + 1), ρ ^ k by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' ρ k]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left ih hρ0) 1).trans_eq
      (by field_simp [hsub.ne']; ring)

/-- Conversion from division-form feature-Lipschitz bound `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)` to
product form `c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4` when `K ∈ Omega A B C c₁ ρ₁ c₂`. -/
theorem mul_lip_le_of_div_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) :
    c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4 := by
  have hc₂_nn : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
  have hc₂_pos : 0 < c₂ := hc₂_nn.eq_or_lt.resolve_left fun h ↦ by
    subst h; simp only [mul_zero, div_zero] at hℓ; linarith [hφ.pos_lip]
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  linarith [(le_div_iff₀ (by positivity : 0 < 4 * c₁ * c₂)).mp hℓ]

/-- Variation-of-constants representation of the closed-loop trajectory `traj`. -/
theorem traj_eq_variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    traj A B C φ K x₀ t = ((A - B * k1 K) ^ t).toEuclideanLin x₀ +
      ∑ k ∈ Finset.range t, ((A - B * k1 K) ^ (t - 1 - k)).toEuclideanLin
        ((C - B * k2 K).toEuclideanLin (φ (traj A B C φ K x₀ k))) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [traj_succ]; nth_rw 1 [ih]
    rw [map_add, map_sum, toEuclideanLin_mul_apply, ← pow_succ', Finset.sum_range_succ,
      Nat.add_sub_cancel, Nat.sub_self, pow_zero, toEuclideanLin_one_apply, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [toEuclideanLin_mul_apply, ← pow_succ',
      show (t - 1 - k) + 1 = t - k by have := Finset.mem_range.mp hk; omega]

/-- Time-shift semigroup property of the autonomous closed-loop trajectory `traj`. -/
theorem traj_add (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t s : ℕ) :
    traj A B C φ K x₀ (t + s) = traj A B C φ K (traj A B C φ K x₀ s) t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_add, traj_succ_Hmat, traj_succ_Hmat, ih]

/-- Exponential Lipschitz stability of closed-loop trajectories with respect to initial state. -/
theorem traj_sub_norm_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K x₀ t - traj A B C φ K x₀' t‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t * ‖x₀ - x₀'‖ := by
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  have hc₂_nn : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1; have hℓ_pos : 0 < ℓ := hφ.pos_lip
  have hρ_gt : ρ₁ < ρ := by dsimp [ρ]; linarith [hρ₁.2]
  have hρ_pos : 0 < ρ := hρ₁_pos.trans hρ_gt
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · simp only [traj_zero, pow_zero, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
    · let A_cl := A - B * k1 K; let C_cl := C - B * k2 K
      have hdiff : traj A B C φ K x₀ (t + 1) - traj A B C φ K x₀' (t + 1) =
          (A_cl ^ (t + 1)).toEuclideanLin (x₀ - x₀') + ∑ k ∈ Finset.range (t + 1),
            (A_cl ^ (t - k)).toEuclideanLin (C_cl.toEuclideanLin
              (φ (traj A B C φ K x₀ k) - φ (traj A B C φ K x₀' k))) := by
        rw [traj_eq_variation_of_constants A B C φ K x₀ (t + 1),
          traj_eq_variation_of_constants A B C φ K x₀' (t + 1), Nat.add_sub_cancel,
          add_sub_add_comm, ← map_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [← map_sub, ← map_sub]
      rw [hdiff]
      have hterm1 : ‖(A_cl ^ (t + 1)).toEuclideanLin (x₀ - x₀')‖ ≤
          c₁ * ρ ^ (t + 1) * ‖x₀ - x₀'‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans <|
          (mul_le_mul_of_nonneg_right (spectralNorm_pow_le_of_mem_omega hc₁ hK (t + 1))
            (norm_nonneg _)).trans <| mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₁_pos.le hρ_gt.le _) hc₁_pos.le)
              (norm_nonneg _)
      have hsum : ‖∑ k ∈ Finset.range (t + 1), (A_cl ^ (t - k)).toEuclideanLin
            (C_cl.toEuclideanLin (φ (traj A B C φ K x₀ k) - φ (traj A B C φ K x₀' k)))‖ ≤
          c₁ * ρ ^ (t + 1) * ‖x₀ - x₀'‖ := by
        calc ‖∑ k ∈ Finset.range (t + 1), (A_cl ^ (t - k)).toEuclideanLin
              (C_cl.toEuclideanLin (φ (traj A B C φ K x₀ k) - φ (traj A B C φ K x₀' k)))‖
            ≤ ∑ k ∈ Finset.range (t + 1),
                c₁ * c₂ * ℓ * c * ‖x₀ - x₀'‖ * (ρ₁ ^ (t - k) * ρ ^ k) := by
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
              have hA := spectralNorm_pow_le_of_mem_omega hc₁ hK (t - k)
              have hC := (mem_omega_iff.mp hK).2; have hih := ih k (Finset.mem_range.mp hk)
              exact ((Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
                (mul_le_mul hA (Matrix.norm_toEuclideanLin_le_spectralNorm _ _)
                  (norm_nonneg _) (by positivity))).trans <|
                (mul_le_mul_of_nonneg_left (mul_le_mul hC
                  ((hφ.lip _ _).trans (mul_le_mul_of_nonneg_left hih hℓ_pos.le))
                  (norm_nonneg _) hc₂_nn) (by positivity)).trans_eq (by ring)
          _ ≤ c₁ * c₂ * ℓ * c * ‖x₀ - x₀'‖ * (ρ ^ (t + 1) / (ρ - ρ₁)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (sum_pow_convolution_le hρ₁_pos.le hρ_gt t)
                (by positivity)
          _ ≤ c₁ * ρ ^ (t + 1) * ‖x₀ - x₀'‖ := by
              have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
              have hratio : c₁ * c₂ * ℓ / (ρ - ρ₁) ≤ 1 / 2 := by
                rw [show ρ - ρ₁ = (1 - ρ₁) / 2 by dsimp [ρ]; ring,
                  div_le_iff₀ (by positivity)]; linarith
              calc c₁ * c₂ * ℓ * c * ‖x₀ - x₀'‖ * (ρ ^ (t + 1) / (ρ - ρ₁))
                  = (c₁ * c₂ * ℓ / (ρ - ρ₁)) * (c * ρ ^ (t + 1) * ‖x₀ - x₀'‖) := by ring
                _ ≤ (1 / 2) * (c * ρ ^ (t + 1) * ‖x₀ - x₀'‖) :=
                    mul_le_mul_of_nonneg_right hratio (by positivity)
                _ = c₁ * ρ ^ (t + 1) * ‖x₀ - x₀'‖ := by dsimp [c]; ring
      exact (norm_add_le _ _).trans (by linarith)

/-- Exponential norm decay of the closed-loop state trajectory `traj` for `K ∈ Omega`. -/
theorem traj_norm_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K x₀ t‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ := by
  simpa only [traj_zero_init A B C hφ.map_zero K t, sub_zero] using
    traj_sub_norm_le hφ hc₁ hρ₁ hK hℓ x₀ 0 t

/-- Exponential norm decay of `traj` under `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)`. -/
theorem traj_norm_le_of_div (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K x₀ t‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖ :=
  traj_norm_le hφ hc₁ hρ₁ hK (mul_lip_le_of_div_le hφ hc₁ hK hℓ) x₀ t

/-- Trajectory Lipschitz stability under `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)`. -/
theorem traj_sub_norm_le_of_div (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖traj A B C φ K x₀ t - traj A B C φ K x₀' t‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t * ‖x₀ - x₀'‖ :=
  traj_sub_norm_le hφ hc₁ hρ₁ hK (mul_lip_le_of_div_le hφ hc₁ hK hℓ) x₀ x₀' t

/-- Fréchet differentiability of the state map `x₀ ↦ traj A B C φ K x₀ t`. -/
theorem differentiable_traj_init (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (hφ : FeatureAssump φ ℓ ℓ')
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (t : ℕ) :
    Differentiable ℝ (fun x₀ ↦ traj A B C φ K x₀ t) := by
  induction t with
  | zero =>
    rw [show (fun x₀ ↦ traj A B C φ K x₀ 0) = fun x₀ ↦ x₀ from funext (traj_zero A B C φ K)]
    exact differentiable_fun_id
  | succ t ih =>
    rw [show (fun x₀ ↦ traj A B C φ K x₀ (t + 1)) = fun x₀ ↦
      LinearMap.toContinuousLinearMap (A - B * k1 K).toEuclideanLin (traj A B C φ K x₀ t) +
      LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin (φ (traj A B C φ K x₀ t))
      from funext fun x₀ ↦ traj_succ A B C φ K x₀ t]
    exact ((LinearMap.toContinuousLinearMap (A - B * k1 K).toEuclideanLin).differentiable.comp
      ih).add ((LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin).differentiable.comp
        (hφ.differentiable.comp ih))

/-- Initial-state Jacobian of `traj` at `t = 0` is the identity map. -/
theorem fderiv_traj_init_zero (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ traj A B C φ K z 0) x₀ =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [show (fun z ↦ traj A B C φ K z 0) = fun z ↦ z from funext (traj_zero A B C φ K)]
  exact fderiv_fun_id

/-- Chain-rule recursion for the initial-state Jacobian `fderiv ℝ (traj · (t + 1)) x₀`. -/
theorem fderiv_traj_init_succ (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (hφ : FeatureAssump φ ℓ ℓ')
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    fderiv ℝ (fun z ↦ traj A B C φ K z (t + 1)) x₀ =
      (LinearMap.toContinuousLinearMap (A - B * k1 K).toEuclideanLin).comp
        (fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀) +
      (LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin).comp
        ((fderiv ℝ φ (traj A B C φ K x₀ t)).comp (fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀)) := by
  let L₁ := LinearMap.toContinuousLinearMap (A - B * k1 K).toEuclideanLin
  let L₂ := LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin
  have hdt := ((differentiable_traj_init A B C hφ K t) x₀).hasFDerivAt
  have hdφ := (hφ.differentiable (traj A B C φ K x₀ t)).hasFDerivAt
  rw [show (fun z ↦ traj A B C φ K z (t + 1)) =
    fun z ↦ L₁ (traj A B C φ K z t) + L₂ (φ (traj A B C φ K z t)) from
    funext fun z ↦ traj_succ A B C φ K z t]
  exact ((L₁.hasFDerivAt.comp x₀ hdt).add (L₂.hasFDerivAt.comp x₀ (hdφ.comp x₀ hdt))).fderiv

/-- Variation-of-constants formula for the initial-state Jacobian `fderiv ℝ (traj · t) x₀`. -/
theorem fderiv_traj_init_eq_variation_of_constants (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (hφ : FeatureAssump φ ℓ ℓ') (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀ =
      LinearMap.toContinuousLinearMap ((A - B * k1 K) ^ t).toEuclideanLin +
      ∑ k ∈ Finset.range t,
        (LinearMap.toContinuousLinearMap ((A - B * k1 K) ^ (t - 1 - k)).toEuclideanLin).comp
          ((LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin).comp
            ((fderiv ℝ φ (traj A B C φ K x₀ k)).comp
              (fderiv ℝ (fun z ↦ traj A B C φ K z k) x₀))) := by
  induction t with
  | zero =>
    rw [fderiv_traj_init_zero, pow_zero, toCLM_toEuclideanLin_one, Finset.range_zero,
      Finset.sum_empty, add_zero]
  | succ t ih =>
    rw [fderiv_traj_init_succ A B C hφ K x₀ t]; nth_rw 1 [ih]
    rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_finsetSum,
      toCLM_toEuclideanLin_mul, ← pow_succ', Finset.sum_range_succ, Nat.add_sub_cancel,
      Nat.sub_self, pow_zero, toCLM_toEuclideanLin_one, ContinuousLinearMap.id_comp, add_assoc]
    congr 2; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc,
      toCLM_toEuclideanLin_mul, ← pow_succ',
      show (t - 1 - k) + 1 = t - k by have := Finset.mem_range.mp hk; omega,
      ContinuousLinearMap.comp_assoc]

/-- Operator-norm exponential decay bound on `fderiv ℝ (traj · t) x₀`. -/
theorem opNorm_fderiv_traj_init_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t := by
  have hc_pos : 0 ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t := by have := hρ₁.1; positivity
  exact norm_fderiv_le_of_lipschitz ℝ
    (lipschitzWith_iff_norm_sub_le.mpr fun a b ↦ traj_sub_norm_le hφ hc₁ hρ₁ hK hℓ a b t :
      LipschitzWith ⟨2 * c₁ * ((ρ₁ + 1) / 2) ^ t, hc_pos⟩ (fun z ↦ traj A B C φ K z t))

/-- Operator-norm decay of `fderiv ℝ (traj · t) x₀` under `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)`. -/
theorem opNorm_fderiv_traj_init_le_of_div (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀‖ ≤ 2 * c₁ * ((ρ₁ + 1) / 2) ^ t :=
  opNorm_fderiv_traj_init_le hφ hc₁ hρ₁ hK (mul_lip_le_of_div_le hφ hc₁ hK hℓ) x₀ t

/-- Lipschitz stability of the initial-state Jacobian `fderiv ℝ (traj · t)` with exponential decay
rate `((ρ₁ + 1) / 2) ^ (t - 1)`. -/
theorem fderiv_traj_init_sub_norm_le (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀ - fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀'‖ ≤
      c₂ * ℓ' * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) * ((ρ₁ + 1) / 2) ^ (t - 1) * ‖x₀ - x₀'‖ := by
  let c := 2 * c₁; let ρ := (ρ₁ + 1) / 2; let M := c₂ * ℓ' * c ^ 3 / (1 - ρ)
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans_le hc₁
  have hc₂_nn : 0 ≤ c₂ := (Matrix.spectralNorm_nonneg _).trans (mem_omega_iff.mp hK).2
  have hρ₁_pos : 0 < ρ₁ := hρ₁.1; have hℓ_pos : 0 < ℓ := hφ.pos_lip
  have hℓ'_pos : 0 < ℓ' := hφ.pos_gradLip
  have hρ_gt : ρ₁ < ρ := by dsimp [ρ]; linarith [hρ₁.2]
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith [hρ₁.2]
  have hρ_pos : 0 < ρ := hρ₁_pos.trans hρ_gt; have h1mρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt1
  have hM_nn : 0 ≤ M := by dsimp [M, c]; positivity
  let LA := fun m : ℕ ↦ LinearMap.toContinuousLinearMap ((A - B * k1 K) ^ m).toEuclideanLin
  let LC := LinearMap.toContinuousLinearMap (C - B * k2 K).toEuclideanLin
  let J := fun x k ↦ fderiv ℝ (fun z ↦ traj A B C φ K z k) x
  let G := fun x k ↦ fderiv ℝ φ (traj A B C φ K x k)
  let D : ℕ → ℝ := fun k ↦ ‖J x₀ k - J x₀' k‖
  have hD0 : D 0 = 0 := by simp [D, J]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | t
    · simp only [fderiv_traj_init_zero, sub_self, norm_zero]; positivity
    · rw [Nat.add_sub_cancel]
      have hdiff : J x₀ (t + 1) - J x₀' (t + 1) = ∑ k ∈ Finset.range (t + 1),
          (LA (t - k)).comp (LC.comp ((G x₀ k).comp (J x₀ k) - (G x₀' k).comp (J x₀' k))) := by
        dsimp [J, G, LA, LC]
        rw [fderiv_traj_init_eq_variation_of_constants A B C hφ K x₀ (t + 1),
          fderiv_traj_init_eq_variation_of_constants A B C hφ K x₀' (t + 1),
          Nat.add_sub_cancel, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_sub]
      change ‖J x₀ (t + 1) - J x₀' (t + 1)‖ ≤ _; rw [hdiff]
      have hstep : ‖∑ k ∈ Finset.range (t + 1),
            (LA (t - k)).comp (LC.comp ((G x₀ k).comp (J x₀ k) - (G x₀' k).comp (J x₀' k)))‖ ≤
          (∑ k ∈ Finset.range (t + 1), c₁ * c₂ * ℓ * ρ₁ ^ (t - k) * D k) +
            ∑ k ∈ Finset.range (t + 1),
              c₁ * c₂ * ℓ' * c ^ 2 * ‖x₀ - x₀'‖ * (ρ₁ ^ (t - k) * ρ ^ (2 * k)) := by
        rw [← Finset.sum_add_distrib]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        have hA_op : ‖LA (t - k)‖ ≤ c₁ * ρ₁ ^ (t - k) := by
          dsimp [LA]; rw [← Matrix.spectralNorm_def]
          exact spectralNorm_pow_le_of_mem_omega hc₁ hK (t - k)
        have hC_op : ‖LC‖ ≤ c₂ := by
          dsimp [LC]; rw [← Matrix.spectralNorm_def]; exact (mem_omega_iff.mp hK).2
        have hinner : ‖(G x₀ k).comp (J x₀ k) - (G x₀' k).comp (J x₀' k)‖ ≤
            ℓ * D k + ℓ' * c ^ 2 * ρ ^ (2 * k) * ‖x₀ - x₀'‖ := by
          rw [show (G x₀ k).comp (J x₀ k) - (G x₀' k).comp (J x₀' k) =
            (G x₀ k).comp (J x₀ k - J x₀' k) + (G x₀ k - G x₀' k).comp (J x₀' k) by
            ext v; simp [ContinuousLinearMap.comp_apply, sub_eq_add_neg, add_assoc]]
          have h1 : ‖(G x₀ k).comp (J x₀ k - J x₀' k)‖ ≤ ℓ * D k :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (hφ.opNorm_fderiv_le _) (norm_nonneg _))
          have h2 : ‖(G x₀ k - G x₀' k).comp (J x₀' k)‖ ≤
              ℓ' * c ^ 2 * ρ ^ (2 * k) * ‖x₀ - x₀'‖ :=
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul ((hφ.gradLip _ _).trans (mul_le_mul_of_nonneg_left
                (traj_sub_norm_le hφ hc₁ hρ₁ hK hℓ x₀ x₀' k) hℓ'_pos.le))
                (opNorm_fderiv_traj_init_le hφ hc₁ hρ₁ hK hℓ x₀' k) (norm_nonneg _)
                (by positivity))).trans_eq (by
                  dsimp [c, ρ]
                  rw [two_mul k, pow_add]; ring)
          exact (norm_add_le _ _).trans (add_le_add h1 h2)
        exact (((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
            (norm_nonneg _))).trans
          (mul_le_mul hA_op (mul_le_mul hC_op hinner (norm_nonneg _) hc₂_nn)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))).trans_eq (by ring)
      have hhom : ∑ k ∈ Finset.range (t + 1), c₁ * c₂ * ℓ * ρ₁ ^ (t - k) * D k ≤
          (1 / 2) * M * ρ ^ t * ‖x₀ - x₀'‖ := by
        rw [Finset.sum_range_succ', hD0, mul_zero, add_zero]
        rcases t with _ | s
        · simp only [Finset.range_zero, Finset.sum_empty]; positivity
        · calc ∑ j ∈ Finset.range (s + 1), c₁ * c₂ * ℓ * ρ₁ ^ (s + 1 - (j + 1)) * D (j + 1)
              ≤ ∑ j ∈ Finset.range (s + 1),
                  c₁ * c₂ * ℓ * M * ‖x₀ - x₀'‖ * (ρ₁ ^ (s - j) * ρ ^ j) := by
                refine Finset.sum_le_sum fun j hj ↦ ?_
                have hih := ih (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj))
                simp only [Nat.add_sub_cancel] at hih; rw [Nat.succ_sub_succ]
                exact (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq (by ring)
            _ ≤ c₁ * c₂ * ℓ * M * ‖x₀ - x₀'‖ * (ρ ^ (s + 1) / (ρ - ρ₁)) := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (sum_pow_convolution_le hρ₁_pos.le hρ_gt s)
                  (by positivity)
            _ ≤ (1 / 2) * M * ρ ^ (s + 1) * ‖x₀ - x₀'‖ := by
                have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
                have hratio : c₁ * c₂ * ℓ / (ρ - ρ₁) ≤ 1 / 2 := by
                  rw [show ρ - ρ₁ = (1 - ρ₁) / 2 by dsimp [ρ]; ring,
                    div_le_iff₀ (by positivity)]; linarith
                calc c₁ * c₂ * ℓ * M * ‖x₀ - x₀'‖ * (ρ ^ (s + 1) / (ρ - ρ₁))
                    = (c₁ * c₂ * ℓ / (ρ - ρ₁)) * (M * ρ ^ (s + 1) * ‖x₀ - x₀'‖) := by ring
                  _ ≤ (1 / 2) * (M * ρ ^ (s + 1) * ‖x₀ - x₀'‖) :=
                      mul_le_mul_of_nonneg_right hratio (by positivity)
                  _ = (1 / 2) * M * ρ ^ (s + 1) * ‖x₀ - x₀'‖ := by ring
      have hinhom : ∑ k ∈ Finset.range (t + 1),
            c₁ * c₂ * ℓ' * c ^ 2 * ‖x₀ - x₀'‖ * (ρ₁ ^ (t - k) * ρ ^ (2 * k)) ≤
          (1 / 2) * M * ρ ^ t * ‖x₀ - x₀'‖ := by
        have hsum_sq : ∑ k ∈ Finset.range (t + 1), ρ₁ ^ (t - k) * ρ ^ (2 * k) ≤
            ρ ^ t * (1 / (1 - ρ)) := by
          calc ∑ k ∈ Finset.range (t + 1), ρ₁ ^ (t - k) * ρ ^ (2 * k)
              ≤ ∑ k ∈ Finset.range (t + 1), ρ ^ t * ρ ^ k := by
                refine Finset.sum_le_sum fun k hk ↦ ?_
                have hle : k ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
                exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ₁_pos.le hρ_gt.le _)
                  (by positivity)).trans_eq (by rw [← pow_add, show t - k + 2 * k = t + k by omega,
                    pow_add])
            _ = ρ ^ t * ∑ k ∈ Finset.range (t + 1), ρ ^ k := by rw [Finset.mul_sum]
            _ ≤ ρ ^ t * (1 / (1 - ρ)) :=
                mul_le_mul_of_nonneg_left (sum_geom_le_inv_one_sub hρ_pos.le hρ_lt1 t)
                  (by positivity)
        rw [← Finset.mul_sum]
        exact (mul_le_mul_of_nonneg_left hsum_sq (by positivity)).trans_eq
          (by dsimp [M, c]; field_simp [h1mρ.ne'])
      linarith [hstep, hhom, hinhom]

/-- Lipschitz stability of the initial-state Jacobian under `ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)`. -/
theorem fderiv_traj_init_sub_norm_le_of_div (hφ : FeatureAssump φ ℓ ℓ') (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hℓ : ℓ ≤ (1 - ρ₁) / (4 * c₁ * c₂)) (x₀ x₀' : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    ‖fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀ - fderiv ℝ (fun z ↦ traj A B C φ K z t) x₀'‖ ≤
      c₂ * ℓ' * (2 * c₁) ^ 3 / (1 - (ρ₁ + 1) / 2) * ((ρ₁ + 1) / 2) ^ (t - 1) * ‖x₀ - x₀'‖ :=
  fderiv_traj_init_sub_norm_le hφ hc₁ hρ₁ hK (mul_lip_le_of_div_le hφ hc₁ hK hℓ) x₀ x₀' t

/-! ### 2. Closed-Loop Lyapunov Matrix `P_K1` Bounds (Lemma 6.7) -/

section
attribute [local instance low] instTopologicalSpaceMatrix Matrix.instUniformSpace

private def toEuclideanApplyCLM {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (z : EuclideanSpace ℝ κ) : Matrix ι κ ℝ →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X ↦ X.toEuclideanLin z
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

end

/-- Action of the discrete Stein operator on `P_K1` for a stabilizing policy `K ∈ Omega`. -/
theorem steinLinearMap_P_K1 (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    Matrix.steinLinearMap (A - B * k1 K) (P_K1 A B Q R (k1 K)) = Q + (k1 K)ᵀ * R * k1 K := by
  rw [P_K1_def]; exact (isSchurStable_of_mem_omega hρ₁ hK).steinLinearMap_steinSeries _

/-- Closed-loop discrete Lyapunov equation satisfied by `P_K1` for `K ∈ Omega`. -/
theorem lyapunov_eq_P_K1 (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (A - B * k1 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K) - P_K1 A B Q R (k1 K) +
      Q + (k1 K)ᵀ * R * k1 K = 0 := by
  have hstein := steinLinearMap_P_K1 Q R hρ₁ hK
  rw [Matrix.steinLinearMap_apply] at hstein
  calc (A - B * k1 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K) - P_K1 A B Q R (k1 K) +
        Q + (k1 K)ᵀ * R * k1 K
      = -(P_K1 A B Q R (k1 K) - (A - B * k1 K)ᵀ * P_K1 A B Q R (k1 K) * (A - B * k1 K)) +
          (Q + (k1 K)ᵀ * R * k1 K) := by abel
    _ = 0 := by rw [hstein, neg_add_cancel]

/-- Symmetry of `P_K1` when `Q` and `R` are symmetric and `K ∈ Omega`. -/
theorem isSymm_P_K1 (hQ : Q.IsSymm) (hR : R.IsSymm)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (P_K1 A B Q R (k1 K)).IsSymm := by
  rw [P_K1_def]
  refine (isSchurStable_of_mem_omega hρ₁ hK).isSymm_steinSeries (hQ.add ?_)
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hR.eq, Matrix.mul_assoc]

private theorem posSemidef_transpose_mul_mul_same {m k : ℕ}
    {R : Matrix (Fin k) (Fin k) ℝ} (hR : R.PosSemidef) (M : Matrix (Fin k) (Fin m) ℝ) :
    (Mᵀ * R * M).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hR.conjTranspose_mul_mul_same M

/-- Positive semidefiniteness of `P_K1` when `Q` and `R` are positive semidefinite. -/
theorem posSemidef_P_K1 (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (P_K1 A B Q R (k1 K)).PosSemidef := by
  rw [P_K1_def]
  exact (isSchurStable_of_mem_omega hρ₁ hK).posSemidef_steinSeries
    (hQ.add (posSemidef_transpose_mul_mul_same hR (k1 K)))

/-- Loewner lower bound `(P_K1 A B Q R (k1 K) - Q).PosSemidef` for `K ∈ Omega`. -/
theorem posSemidef_P_K1_sub_Q (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (P_K1 A B Q R (k1 K) - Q).PosSemidef := by
  have hKRK := posSemidef_transpose_mul_mul_same hR (k1 K)
  have hsub : (P_K1 A B Q R (k1 K) - (Q + (k1 K)ᵀ * R * k1 K)).PosSemidef := by
    rw [P_K1_def]
    exact (isSchurStable_of_mem_omega hρ₁ hK).posSemidef_steinSeries_sub_self (hQ.add hKRK)
  rw [show P_K1 A B Q R (k1 K) - Q =
    (P_K1 A B Q R (k1 K) - (Q + (k1 K)ᵀ * R * k1 K)) + (k1 K)ᵀ * R * k1 K by abel]
  exact hsub.add hKRK

/-- Positive definiteness of `P_K1` when `Q` is positive definite and `R` is positive
semidefinite. -/
theorem posDef_P_K1 (hQ : Q.PosDef) (hR : R.PosSemidef)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (P_K1 A B Q R (k1 K)).PosDef :=
  Matrix.posDef_of_posDef_of_posSemidef_sub hQ (posSemidef_P_K1_sub_Q hQ.posSemidef hR hρ₁ hK)

/-- Frobenius norm bound `‖K‖_F ≤ 1 + Γ` for `K ∈ Lambda (linK A B C Q R) δ` with `δ ≤ 1`. -/
theorem norm_le_one_add_gamma_of_mem_lambda
    (hK : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    ‖K‖ ≤ 1 + Gamma A B C Q R := by
  have hsub : ‖K - linK A B C Q R‖ ≤ δ := mem_lambda_iff.mp hK
  have hlin : ‖linK A B C Q R‖ ≤ Gamma A B C Q R := norm_linK_le_gamma A B C Q R
  calc ‖K‖ = ‖(K - linK A B C Q R) + linK A B C Q R‖ := by rw [sub_add_cancel]
    _ ≤ ‖K - linK A B C Q R‖ + ‖linK A B C Q R‖ := norm_add_le _ _
    _ ≤ 1 + Gamma A B C Q R := by linarith

/-- Spectral norm bound on `P_K1` in terms of `Q + K₁ᵀ R K₁` for `K ∈ Omega`. -/
theorem spectralNorm_P_K1_le_stein (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1)
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    Matrix.spectralNorm (P_K1 A B Q R (k1 K)) ≤
      c₁ ^ 2 / (1 - ρ₁ ^ 2) * Matrix.spectralNorm (Q + (k1 K)ᵀ * R * k1 K) := by
  let A_cl := A - B * k1 K
  let W := Q + (k1 K)ᵀ * R * k1 K
  have hρ_sq_lt : ρ₁ ^ 2 < 1 := by nlinarith [hρ₁.1, hρ₁.2]
  have h1m : 0 < 1 - ρ₁ ^ 2 := sub_pos.mpr hρ_sq_lt
  refine (Matrix.spectralNorm_le_iff
    (mul_nonneg (by positivity) (Matrix.spectralNorm_nonneg W))).mpr fun x ↦ ?_
  have hhasSum : HasSum (fun k : ℕ ↦ (A_clᵀ ^ k) * W * (A_cl ^ k)) (P_K1 A B Q R (k1 K)) := by
    rw [P_K1_def]; exact (isSchurStable_of_mem_omega hρ₁ hK).hasSum_steinSeries W
  have hhasSum_x := hhasSum.map (toEuclideanApplyCLM x) (toEuclideanApplyCLM x).continuous
  have hterm_le : ∀ k : ℕ, ‖((A_clᵀ ^ k) * W * (A_cl ^ k)).toEuclideanLin x‖ ≤
      (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖) * (ρ₁ ^ 2) ^ k := fun k ↦ by
    have hpow := spectralNorm_pow_le_of_mem_omega hc₁ hK k
    have hsn : Matrix.spectralNorm ((A_clᵀ ^ k) * W * (A_cl ^ k)) ≤
        c₁ ^ 2 * Matrix.spectralNorm W * (ρ₁ ^ 2) ^ k := by
      calc Matrix.spectralNorm ((A_clᵀ ^ k) * W * (A_cl ^ k))
          ≤ (Matrix.spectralNorm (A_clᵀ ^ k) * Matrix.spectralNorm W) *
              Matrix.spectralNorm (A_cl ^ k) :=
            (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
              (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
        _ = (Matrix.spectralNorm (A_cl ^ k)) ^ 2 * Matrix.spectralNorm W := by
            rw [← Matrix.transpose_pow, Matrix.spectralNorm_transpose]; ring
        _ ≤ (c₁ * ρ₁ ^ k) ^ 2 * Matrix.spectralNorm W :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hpow 2)
              (Matrix.spectralNorm_nonneg _)
        _ = c₁ ^ 2 * Matrix.spectralNorm W * (ρ₁ ^ 2) ^ k := by ring
    exact (Matrix.norm_toEuclideanLin_le_spectralNorm _ x).trans
      (by simpa [mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right hsn (norm_nonneg x))
  have hgeom := (summable_geometric_of_lt_one (by positivity) hρ_sq_lt).mul_left
    (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖)
  have hnsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  calc ‖(P_K1 A B Q R (k1 K)).toEuclideanLin x‖
      = ‖∑' k : ℕ, ((A_clᵀ ^ k) * W * (A_cl ^ k)).toEuclideanLin x‖ :=
        congrArg norm hhasSum_x.tsum_eq.symm
    _ ≤ ∑' k : ℕ, (c₁ ^ 2 * Matrix.spectralNorm W * ‖x‖) * (ρ₁ ^ 2) ^ k :=
        (norm_tsum_le_tsum_norm hnsum).trans (hnsum.tsum_le_tsum hterm_le hgeom)
    _ = c₁ ^ 2 / (1 - ρ₁ ^ 2) * Matrix.spectralNorm W * ‖x‖ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hρ_sq_lt]; ring

/-- Strict spectral norm bound
`spectralNorm (P_K1 A B Q R (k1 K)) < C_P c₁ ρ₁ (Gamma A B C Q R)`. -/
theorem spectralNorm_P_K1_lt_C_P (hcost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (P_K1 A B Q R (k1 K)) < C_P c₁ ρ₁ (Gamma A B C Q R) := by
  let Γ := Gamma A B C Q R
  have hΓ : 1 ≤ Γ := one_le_gamma A B C Q R
  obtain ⟨_, _, _, hQ_sn, hR_sn, _⟩ := costAssump_iff.mp hcost
  have hK_norm : Matrix.spectralNorm (k1 K) ≤ 1 + Γ :=
    (spectralNorm_k1_le K).trans <| (Matrix.spectralNorm_le_frobenius_norm K).trans <|
      norm_le_one_add_gamma_of_mem_lambda hK_lam hδ
  have hKRK_sn : Matrix.spectralNorm ((k1 K)ᵀ * R * k1 K) ≤ (1 + Γ) ^ 2 := by
    calc Matrix.spectralNorm ((k1 K)ᵀ * R * k1 K)
        ≤ (Matrix.spectralNorm (k1 K)ᵀ * Matrix.spectralNorm R) * Matrix.spectralNorm (k1 K) :=
          (Matrix.spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_nonneg _))
      _ = Matrix.spectralNorm R * Matrix.spectralNorm (k1 K) ^ 2 := by
          rw [Matrix.spectralNorm_transpose]; ring
      _ ≤ 1 * (1 + Γ) ^ 2 :=
          mul_le_mul hR_sn (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg _) hK_norm 2)
            (sq_nonneg _) zero_le_one
      _ = (1 + Γ) ^ 2 := one_mul _
  have hW_sn := (Matrix.spectralNorm_add_le Q _).trans (add_le_add hQ_sn hKRK_sn)
  have h1m : 0 < 1 - ρ₁ := sub_pos.mpr hρ₁.2
  have hdiv_le : c₁ ^ 2 / (1 - ρ₁ ^ 2) ≤ c₁ ^ 2 / (1 - ρ₁) :=
    div_le_div_of_nonneg_left (by positivity) h1m (by nlinarith [hρ₁.1, hρ₁.2])
  calc Matrix.spectralNorm (P_K1 A B Q R (k1 K))
      ≤ (c₁ ^ 2 / (1 - ρ₁)) * (1 + (1 + Γ) ^ 2) :=
        (spectralNorm_P_K1_le_stein Q R hc₁ hρ₁ hK).trans
          (mul_le_mul hdiv_le hW_sn (Matrix.spectralNorm_nonneg _) (by positivity))
    _ < (c₁ ^ 2 / (1 - ρ₁)) * (2 * (1 + Γ) ^ 2) :=
        mul_lt_mul_of_pos_left (by nlinarith) (div_pos (by positivity) h1m)
    _ = C_P c₁ ρ₁ Γ := by rw [C_P_def]; ring

/-- Spectral norm upper bound
`spectralNorm (P_K1 A B Q R (k1 K)) ≤ C_P c₁ ρ₁ (Gamma A B C Q R)`. -/
theorem spectralNorm_P_K1_le_C_P (hcost : CostAssump B Q R σ) (hc₁ : 1 ≤ c₁)
    (hρ₁ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) (hK : K ∈ Omega A B C c₁ ρ₁ c₂)
    (hK_lam : K ∈ Lambda (linK A B C Q R) δ) (hδ : δ ≤ 1) :
    Matrix.spectralNorm (P_K1 A B Q R (k1 K)) ≤ C_P c₁ ρ₁ (Gamma A B C Q R) :=
  (spectralNorm_P_K1_lt_C_P hcost hc₁ hρ₁ hK hK_lam hδ).le

end Papers.arxiv_2303_08431

end
end
