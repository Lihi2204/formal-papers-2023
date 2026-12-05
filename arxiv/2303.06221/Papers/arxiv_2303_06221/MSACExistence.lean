module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sunbochen Tang, Anuradha M. Annaswamy,
   "Indirect Adaptive Optimal Control in the Presence of Input Saturation", arXiv:2303.06221,
   https://arxiv.org/abs/2303.06221. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06221.MSACExistenceFlow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Order.Floor
import Papers.arxiv_2303_06221.ParameterConvergence

/-!
# Global Closed-Loop Existence for MSAC with High-Order Tuner Adaptation

Formalization in Lean with standard axioms of global closed-loop well-posedness on `[t₀, ∞)` for
MSAC with High-Order Tuner of Sunbochen Tang and Anuradha M. Annaswamy,
*Indirect Adaptive Optimal Control in the Presence of Input Saturation*, `arXiv:2303.06221`,
combining `Papers.arxiv_2303_06221.MSACExistenceFlow` with `R`-independent Grönwall and
Lyapunov sublevel bounds on `[t₀, t₀ + N]` (`N : ℕ`).

## Main declarations

- `Papers.arxiv_2303_06221.exists_isMSACHOTClosedLoopSol`
- `Papers.arxiv_2303_06221.exists_isMSACHOTClosedLoopSol_of_gains`
- `Papers.arxiv_2303_06221.exists_isMSACHOTClosedLoopSol_fin1_witness`

## Source correspondence

Anchored to `main.tex` (lines 244–388).

## Formalization notes

Uses the active parameter support mask (`augParamMask`) for `\label{equ:HT_adap}` and the
repaired High-Order Tuner normalization threshold (`hμ`) for `\label{equ:HT_2}`, as documented
in `MSACStability.lean` and `README.md`.
-/

public section

namespace Papers.arxiv_2303_06221

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder NNReal

section PrivateHelpers

private theorem hasDerivAt_fst' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).1) f'.1 t :=
  (ContinuousLinearMap.fst ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private theorem hasDerivAt_snd' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E × F} {f' : E × F} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ (f s).2) f'.2 t :=
  (ContinuousLinearMap.snd ℝ E F).hasFDerivAt.comp_hasDerivAt t hf

private noncomputable def unclampedMSACField {n_x n_u : ℕ}
    (A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ) (B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (lam : Fin n_u → ℝ) (u_max γ β μ : ℝ)
    (r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)) (t : ℝ) (z : MSACState n_x n_u) :
    MSACState n_x n_u :=
  let x_p := z.1; let x_m := z.2.1; let e_Δ := z.2.2.1; let Ξ := z.2.2.2.1; let Θ := z.2.2.2.2
  let rt := r_ext t; let u_hat := msacControl (extractKx Θ) (extractKr Θ) x_p rt
  let du := satDiscrepancy u_max u_hat; let e_u := (x_p - x_m) - e_Δ
  let phi_a := augRegressor x_p rt du
  (plantRHS A_p B_p lam u_max x_p u_hat, refSystemRHS A_m B_m x_m rt,
    auxErrorRHS A_m B_p (extractLam Θ) e_Δ du,
    (fun i j ↦ if augParamMask i j then -γ * ((B_pᵀ * P).toEuclideanLin e_u i) * phi_a j else 0),
    (fun i j ↦ if augParamMask i j then -β * hotNormFactor μ phi_a * (Θ i j - Ξ i j) else 0))

private theorem hasDerivAt_const_weightedNormSq {n_x : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {dx : EuclideanSpace ℝ (Fin n_x)}
    {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ Optimization.weightedNormSq P (x s))
      (2 * ⟪P.toEuclideanLin (x t), dx⟫_ℝ) t := by
  refine (hx.inner ℝ ((matCLM P).hasFDerivAt.comp_hasDerivAt t hx)).congr_deriv ?_
  dsimp only [Function.comp_apply, matCLM_apply]
  rw [real_inner_comm (P.toEuclideanLin dx) (x t),
    Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq,
    real_inner_comm (P.toEuclideanLin (x t)) dx, ← two_mul]

private theorem two_inner_P_A_eq_neg_Q {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) (hLyap : A_mᵀ * P + P * A_m = -Q) (v : EuclideanSpace ℝ (Fin n_x)) :
    2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ = -Optimization.weightedNormSq Q v := by
  have h1 : ⟪v, (A_mᵀ * P).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [← Optimization.isAdjointPair_toEuclideanLin_transpose, real_inner_comm]
  have h2 : ⟪v, (P * A_m).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    rw [Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq]
  have hsum : Optimization.weightedNormSq (A_mᵀ * P + P * A_m) v =
      2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [Optimization.weightedNormSq_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]; linarith
  rw [hLyap, Optimization.weightedNormSq_def, map_neg Matrix.toEuclideanLin,
    LinearMap.neg_apply, inner_neg_right] at hsum; exact hsum.symm

private theorem inner_P_Bp_eq {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    (P : Matrix (Fin n_x) (Fin n_x) ℝ) (u : EuclideanSpace ℝ (Fin n_x))
    (v : EuclideanSpace ℝ (Fin n_u)) :
    ⟪P.toEuclideanLin u, B_p.toEuclideanLin v⟫_ℝ = ⟪(B_pᵀ * P).toEuclideanLin u, v⟫_ℝ := by
  rw [real_inner_comm, Optimization.isAdjointPair_toEuclideanLin_transpose, real_inner_comm]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem hasDerivAt_msacLyapunov_at {n_x n_u : ℕ} {A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {γ β μ t : ℝ} (hLyap : IsHurwitzLyapunov A_m P Q)
    (hγ : γ ≠ 0) {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)} {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ} {lam_hat : ℝ → Fin n_u → ℝ}
    {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ} {u_max : ℝ}
    (he_u : HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) + B_p.toEuclideanLin
        ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
          (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
          (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
            (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hXi : ∀ i j, augParamMask i j = true →
      HasDerivAt (fun s ↦ Ξ_a s i j)
        (-γ * ((B_pᵀ * P).toEuclideanLin ((x_p t - x_m t) - e_Δ t) i) *
          augRegressor (x_p t) (r t)
            (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) j) t)
    (hTh : ∀ i j, augParamMask i j = true →
      HasDerivAt (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) i j)
        (-β * hotNormFactor μ (augRegressor (x_p t) (r t)
            (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) *
          (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j)) t)
    (hmask : ∀ i j, augParamMask i j = false → ∀ s : ℝ, Ξ_a s i j = 0) :
    HasDerivAt
      (fun s ↦ msacLyapunov P γ lam ((x_p s - x_m s) - e_Δ s) (Ξ_a s)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
      (-Optimization.weightedNormSq Q ((x_p t - x_m t) - e_Δ t) +
        4 * ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
          augBlockWeight lam i j *
            (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j) *
            ((B_pᵀ * P).toEuclideanLin ((x_p t - x_m t) - e_Δ t) i) *
            augRegressor (x_p t) (r t)
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) j -
        (2 * β / γ) * hotNormFactor μ (augRegressor (x_p t) (r t)
            (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) *
          ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u), augBlockWeight lam i j *
            (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j - Ξ_a t i j) ^ 2) t := by
  let e_u : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (x_p s - x_m s) - e_Δ s
  let du : ℝ → EuclideanSpace ℝ (Fin n_u) :=
    fun s ↦ satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))
  let phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u)) :=
    fun s ↦ augRegressor (x_p s) (r s) (du s)
  let Θ_a := augParamTrue K_x K_r lam
  let Θ_hat_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ :=
    fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)
  let errVec : EuclideanSpace ℝ (Fin n_u) :=
    (Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
      (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
      (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin (du t)
  let bp : Fin n_u → ℝ := fun i ↦ (B_pᵀ * P).toEuclideanLin (e_u t) i
  let w := augBlockWeight (n_x := n_x) lam
  have hV_quad : HasDerivAt (fun s ↦ Optimization.weightedNormSq P (e_u s))
      (-Optimization.weightedNormSq Q (e_u t) +
        2 * ⟪(B_pᵀ * P).toEuclideanLin (e_u t), errVec⟫_ℝ) t := by
    refine (hasDerivAt_const_weightedNormSq hLyap.1 he_u).congr_deriv ?_
    rw [inner_add_right, mul_add, two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 (e_u t),
      inner_P_Bp_eq]
  have hS1 : HasDerivAt (fun s ↦ (1 / γ) * ∑ i, ∑ j, w i j * (Ξ_a s i j - Θ_a i j) ^ 2)
      ((1 / γ) * ∑ i, ∑ j, w i j * (2 * (Ξ_a t i j - Θ_a i j) * (-γ * bp i * phi_a t j))) t := by
    refine HasDerivAt.const_mul (1 / γ)
      (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_)
    cases hm : augParamMask i j with
    | true =>
      exact HasDerivAt.const_mul (w i j) ((((hXi i j hm).sub_const (Θ_a i j)).pow 2).congr_deriv
        (by dsimp [bp, e_u, phi_a, du]; ring))
    | false =>
      have hΘ0 : Θ_a i j = 0 := augParamTrue_eq_zero_of_mask_false K_x K_r lam hm
      rw [show (fun s ↦ w i j * (Ξ_a s i j - Θ_a i j) ^ 2) = fun _ ↦ 0 from
        funext fun s ↦ by simp [hmask i j hm s, hΘ0]]
      simpa [hmask i j hm t, hΘ0] using hasDerivAt_const t (0 : ℝ)
  have hS2 : HasDerivAt (fun s ↦ (1 / γ) * ∑ i, ∑ j, w i j * (Θ_hat_a s i j - Ξ_a s i j) ^ 2)
      ((1 / γ) * ∑ i, ∑ j, w i j * (2 * (Θ_hat_a t i j - Ξ_a t i j) *
        (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j) -
          (-γ * bp i * phi_a t j)))) t := by
    refine HasDerivAt.const_mul (1 / γ)
      (HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.const_mul (w i j) ?_)
    cases hm : augParamMask i j with
    | true =>
      refine (((hTh i j hm).sub (hXi i j hm)).pow 2).congr_deriv ?_
      dsimp only [Pi.sub_apply, bp, e_u, phi_a, du, Θ_hat_a]
      simp only [Nat.add_one_sub_one, pow_one]; ring
    | false =>
      have hΘ0 : ∀ s : ℝ, Θ_hat_a s i j = 0 :=
        fun s ↦ augParamEst_eq_zero_of_mask_false (K_x_hat s) (K_r_hat s) (lam_hat s) hm
      rw [show (fun s ↦ (Θ_hat_a s i j - Ξ_a s i j) ^ 2) = fun _ ↦ 0 from
        funext fun s ↦ by simp [hmask i j hm s, hΘ0 s]]
      simpa [hmask i j hm t, hΘ0 t] using hasDerivAt_const t (0 : ℝ)
  refine ((hV_quad.add hS1).add hS2).congr_deriv ?_
  have hinner_eq : ⟪(B_pᵀ * P).toEuclideanLin (e_u t), errVec⟫_ℝ =
      ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Θ_a i j) * bp i * phi_a t j := by
    rw [← inner_P_Bp_eq, ← effInputMatrix_augParamErr_eq B_p lam (lam_hat t) K_x (K_x_hat t)
      K_r (K_r_hat t) (x_p t) (r t) (du t), inner_P_Bp_eq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, show ((augBlockMul lam (Θ_hat_a t - Θ_a)).toEuclideanLin
        (phi_a t)) i = ∑ j, w i j * (Θ_hat_a t i j - Θ_a i j) * phi_a t j by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        augBlockMul_apply, Matrix.sub_apply]; rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [w, bp]; ring
  rw [hinner_eq]
  have h_tot := congr_arg (-Optimization.weightedNormSq Q (e_u t) + ·) (show ∑ i, ∑ j,
      (2 * (w i j * (Θ_hat_a t i j - Θ_a i j) * bp i * phi_a t j) +
        (1 / γ) * (w i j * (2 * (Ξ_a t i j - Θ_a i j) * (-γ * bp i * phi_a t j))) +
        (1 / γ) * (w i j * (2 * (Θ_hat_a t i j - Ξ_a t i j) *
          (-β * hotNormFactor μ (phi_a t) * (Θ_hat_a t i j - Ξ_a t i j) -
            (-γ * bp i * phi_a t j))))) =
      4 * ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Ξ_a t i j) * bp i * phi_a t j -
      (2 * β / γ) * hotNormFactor μ (phi_a t) * ∑ i, ∑ j, w i j * (Θ_hat_a t i j - Ξ_a t i j) ^ 2 by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp [hγ]; ring)
  dsimp only [e_u, Θ_a, Θ_hat_a, phi_a, du, bp, w] at h_tot ⊢
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_assoc] at h_tot ⊢; linarith

private theorem norm_le_of_hasDerivAt_linear_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x dx : ℝ → E} {t₀ T K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hx : ∀ s ∈ Icc t₀ (t₀ + T), HasDerivAt x (dx s) s)
    (hbound : ∀ s ∈ Icc t₀ (t₀ + T), ‖dx s‖ ≤ K * ‖x s‖ + C)
    {s : ℝ} (hs : s ∈ Icc t₀ (t₀ + T)) :
    ‖x s‖ ≤ (‖x t₀‖ ^ 2 + 1) * Real.exp ((2 * K + C) * T) := by
  let r := 2 * K + C; have hr_nn : 0 ≤ r := by positivity
  let V : ℝ → ℝ := fun τ ↦ ‖x τ‖ ^ 2 + 1; let V' : ℝ → ℝ := fun τ ↦ 2 * ⟪x τ, dx τ⟫_ℝ
  have hV_deriv : ∀ τ ∈ Icc t₀ (t₀ + T), HasDerivAt V (V' τ) τ := fun τ hτ ↦ by
    have hi := ((hx τ hτ).inner ℝ (hx τ hτ)).add_const 1
    simp only [real_inner_self_eq_norm_sq] at hi
    exact hi.congr_deriv (by dsimp only [V']; rw [real_inner_comm (dx τ) (x τ), ← two_mul])
  let g : ℝ → ℝ := fun τ ↦ V τ * Real.exp (-r * (τ - t₀))
  have hg_deriv : ∀ τ ∈ Icc t₀ (t₀ + T),
      HasDerivAt g ((V' τ - r * V τ) * Real.exp (-r * (τ - t₀))) τ := fun τ hτ ↦
    ((hV_deriv τ hτ).mul (((hasDerivAt_id' τ).sub_const t₀).const_mul (-r)).exp).congr_deriv
      (by ring)
  have hg_anti : AntitoneOn g (Icc t₀ (t₀ + T)) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun τ hτ ↦ (hg_deriv τ hτ).continuousAt.continuousWithinAt)
    (fun τ hτ ↦ (hg_deriv τ (Ioo_subset_Icc_self
      (interior_Icc (a := t₀) (b := t₀ + T) ▸ hτ))).differentiableAt.differentiableWithinAt)
    fun τ hτ ↦ by
      rw [interior_Icc] at hτ; rw [(hg_deriv τ (Ioo_subset_Icc_self hτ)).deriv]
      have h1 : V' τ ≤ 2 * ‖x τ‖ * ‖dx τ‖ := by
        simpa [V', mul_assoc] using
          mul_le_mul_of_nonneg_left (real_inner_le_norm (x τ) (dx τ)) zero_le_two
      have h2 := mul_le_mul_of_nonneg_left (hbound τ (Ioo_subset_Icc_self hτ))
        (by positivity : 0 ≤ 2 * ‖x τ‖)
      have h3 : 2 * ‖x τ‖ ≤ ‖x τ‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x τ‖ - 1)]
      exact mul_nonpos_of_nonpos_of_nonneg (by dsimp only [V, r]; nlinarith [norm_nonneg (x τ)])
        (Real.exp_pos _).le
  have h1 : V s * Real.exp (-r * (s - t₀)) ≤ V t₀ := by
    simpa [g] using hg_anti ⟨le_rfl, hs.1.trans hs.2⟩ hs hs.1
  have hVs : V s ≤ V t₀ * Real.exp (r * T) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (r * (s - t₀))).le
    rw [mul_assoc, ← Real.exp_add, show -r * (s - t₀) + r * (s - t₀) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hr_nn)) (by dsimp only [V]; positivity))
  exact (by dsimp only [V]; nlinarith [sq_nonneg (‖x s‖ - 1)] : ‖x s‖ ≤ V s).trans hVs

private theorem augBlockWeight_nonneg {n_x n_u : ℕ} {lam : Fin n_u → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (i : Fin n_u) (j : Fin (n_x + 2 * n_u)) :
    0 ≤ augBlockWeight (n_x := n_x) lam i j := by
  rw [augBlockWeight_def]
  cases splitAugCol j with | inl _ => exact hlam i | inr _ => exact zero_le_one

private theorem abs_le_norm_add_sqrt_of_sub_sq_le {m n : ℕ} (M Θ : Fin m → Fin n → ℝ)
    {S : ℝ} (hS : 0 ≤ S) (hsq : ∀ i j, (M i j - Θ i j) ^ 2 ≤ S) : ‖M‖ ≤ ‖Θ‖ + Real.sqrt S := by
  have hM_nn : 0 ≤ ‖Θ‖ + Real.sqrt S := by positivity
  refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg hM_nn).mpr fun j ↦ ?_
  rw [Real.norm_eq_abs]; have h1 := hsq i j; rw [← sq_abs, ← Real.sq_sqrt hS] at h1
  have habs : |M i j - Θ i j| ≤ Real.sqrt S := by
    nlinarith [abs_nonneg (M i j - Θ i j), Real.sqrt_nonneg S]
  have htri := abs_add_le (Θ i j) (M i j - Θ i j); rw [add_sub_cancel] at htri
  exact htri.trans (add_le_add
    ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm (Θ i) j).trans (norm_le_pi_norm Θ i)))
    habs)

private theorem entry_abs_le_of_msacLyapunov_xi {n_x n_u : ℕ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {γ lam_min V₀ : ℝ}
    (hP : P.PosSemidef) (hγ : 0 < γ) (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i)
    (hV₀ : 0 ≤ V₀) (eu : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ)
    (hV : msacLyapunov P γ lam eu Ξ_a Θ_a Θ_hat_a ≤ V₀) :
    ‖(fun i j ↦ Ξ_a i j : Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ ≤
      ‖(fun i j ↦ Θ_a i j : Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ +
        Real.sqrt (2 * γ * V₀ / min lam_min 1) := by
  set w_min := min lam_min 1; have hw_min : 0 < w_min := lt_min hlam_min zero_lt_one
  refine abs_le_norm_add_sqrt_of_sub_sq_le _ _ (by positivity) fun i j ↦ ?_
  have hw1 : w_min ≤ augBlockWeight (n_x := n_x) lam i j := by
    rw [augBlockWeight_def]; cases splitAugCol j with
    | inl _ => exact (min_le_left _ _).trans (hlam i) | inr _ => exact min_le_right _ _
  have hlam0 : ∀ k, 0 ≤ lam k := fun k ↦ hlam_min.le.trans (hlam k)
  have hterm_nn : ∀ i' j', 0 ≤ augBlockWeight (n_x :=
    n_x) lam i' j' * (Ξ_a i' j' - Θ_a i' j') ^ 2 :=
    fun i' j' ↦ mul_nonneg (augBlockWeight_nonneg hlam0 i' j') (sq_nonneg _)
  have hsum : w_min * (Ξ_a i j - Θ_a i j) ^ 2 ≤
      ∑ i', ∑ j', augBlockWeight (n_x := n_x) lam i' j' * (Ξ_a i' j' - Θ_a i' j') ^ 2 :=
    (mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)).trans <|
      (Finset.single_le_sum (f := fun j' ↦ augBlockWeight (n_x := n_x) lam i j' *
          (Ξ_a i j' - Θ_a i j') ^ 2) (fun j' _ ↦ hterm_nn i j') (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i' ↦ ∑ j', augBlockWeight (n_x := n_x) lam i' j' *
          (Ξ_a i' j' - Θ_a i' j') ^ 2)
        (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hterm_nn i' j') (Finset.mem_univ i)
  have hterm : (1 / γ) * (w_min * (Ξ_a i j - Θ_a i j) ^ 2) ≤ V₀ := by
    have hq := Optimization.weightedNormSq_nonneg hP eu
    have hs2 : 0 ≤ (1 / γ) * ∑ i', ∑ j', augBlockWeight (n_x := n_x) lam i' j' *
        (Θ_hat_a i' j' - Ξ_a i' j') ^ 2 := mul_nonneg (by positivity) (Finset.sum_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ mul_nonneg (augBlockWeight_nonneg hlam0 i' j') (sq_nonneg _))
    rw [msacLyapunov_def] at hV
    linarith [mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / γ)]
  rw [le_div_iff₀ hw_min]; have h2 := mul_le_mul_of_nonneg_left hterm hγ.le
  rw [show γ * ((1 / γ) * (w_min * (Ξ_a i j - Θ_a i j) ^ 2)) =
    (Ξ_a i j - Θ_a i j) ^ 2 * w_min by field_simp [hγ.ne']] at h2
  exact h2.trans (by nlinarith [mul_nonneg hγ.le hV₀])

private theorem entry_abs_le_of_msacLyapunov_theta {n_x n_u : ℕ}
    {P : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ} {γ lam_min V₀ : ℝ}
    (hP : P.PosSemidef) (hγ : 0 < γ) (hlam_min : 0 < lam_min) (hlam : ∀ i, lam_min ≤ lam i)
    (hV₀ : 0 ≤ V₀) (eu : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a Θ_a Θ_hat_a : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ)
    (hV : msacLyapunov P γ lam eu Ξ_a Θ_a Θ_hat_a ≤ V₀) :
    ‖(fun i j ↦ Θ_hat_a i j : Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ ≤
      ‖(fun i j ↦ Θ_a i j : Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ +
        Real.sqrt (2 * γ * V₀ / min lam_min 1) := by
  set w_min := min lam_min 1; have hw_min : 0 < w_min := lt_min hlam_min zero_lt_one
  refine abs_le_norm_add_sqrt_of_sub_sq_le _ _ (by positivity) fun i j ↦ ?_
  have hsum_le := (norm_augParamErr_le_of_lyapunov hP hγ hlam_min hlam eu Ξ_a Θ_a Θ_hat_a).trans
    (mul_le_mul_of_nonneg_left hV (by positivity))
  exact ((Finset.single_le_sum (f := fun j' ↦ (Θ_hat_a i j' - Θ_a i j') ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i' ↦ ∑ j', (Θ_hat_a i' j' - Θ_a i' j') ^ 2)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))).trans
    (hsum_le.trans_eq (by dsimp only [w_min]; ring))

private structure MSACSpec (n_x n_u : ℕ) where
  A_p : Matrix (Fin n_x) (Fin n_x) ℝ
  A_m : Matrix (Fin n_x) (Fin n_x) ℝ
  P : Matrix (Fin n_x) (Fin n_x) ℝ
  Q : Matrix (Fin n_x) (Fin n_x) ℝ
  B_p : Matrix (Fin n_x) (Fin n_u) ℝ
  B_m : Matrix (Fin n_x) (Fin n_u) ℝ
  lam : Fin n_u → ℝ
  K_x : Matrix (Fin n_u) (Fin n_x) ℝ
  K_r : Matrix (Fin n_u) (Fin n_u) ℝ
  u_max : ℝ
  r_max : ℝ
  γ : ℝ
  β : ℝ
  μ : ℝ
  p_min : ℝ
  q_min : ℝ
  lam_min : ℝ
  lam_max : ℝ
  t₀ : ℝ
  r : ℝ → EuclideanSpace ℝ (Fin n_u)
  r_ext : ℝ → EuclideanSpace ℝ (Fin n_u)
  hLyap : IsHurwitzLyapunov A_m P Q
  hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r
  hp_min : 0 < p_min
  hq_min : 0 < q_min
  hlam_min : 0 < lam_min
  hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max
  hγ : 0 < γ
  hβ : 0 < β
  hu_max : 0 ≤ u_max
  hrmax : 0 ≤ r_max
  hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ
  hP_lower : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v
  hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v
  hr_eq : ∀ s ≥ t₀, r_ext s = r s
  hr_bound : ∀ s ≥ t₀, ‖r s‖ ≤ r_max

private noncomputable def msacRadiusBound {n_x n_u : ℕ} (sp : MSACSpec n_x n_u)
    (z₀ : MSACState n_x n_u) (T : ℝ) : ℝ :=
  let V₀ := msacLyapunov sp.P sp.γ sp.lam ((z₀.1 - z₀.2.1) - z₀.2.2.1)
    (Matrix.of z₀.2.2.2.1) (augParamTrue sp.K_x sp.K_r sp.lam) (Matrix.of z₀.2.2.2.2)
  let M_eu := Real.sqrt (V₀ / sp.p_min)
  let M_mat := ‖(fun i j ↦ augParamTrue sp.K_x sp.K_r sp.lam i j :
    Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ + Real.sqrt (2 * sp.γ * V₀ / min sp.lam_min 1)
  let M_xm := (‖z₀.2.1‖ ^ 2 + 1) *
    Real.exp ((2 * ‖matCLM sp.A_m‖ + ‖matCLM sp.B_m‖ * sp.r_max) * T)
  let M_xp := (‖z₀.1‖ ^ 2 + 1) *
    Real.exp ((2 * ‖matCLM sp.A_p‖ + ‖matCLM (effInputMatrix sp.B_p sp.lam)‖ * sp.u_max) * T)
  max (‖z₀‖ + 1) (max M_xp (max M_xm (max (M_xp + M_xm + M_eu) M_mat))) + 1

private theorem msacRadiusBound_mono {n_x n_u : ℕ} (sp : MSACSpec n_x n_u)
    (z₀ : MSACState n_x n_u) : Monotone (msacRadiusBound sp z₀) := fun _ _ _ ↦ by
  have := sp.hrmax; have := sp.hu_max; dsimp only [msacRadiusBound]; gcongr

private theorem msacRadiusBound_nonneg {n_x n_u : ℕ} (sp : MSACSpec n_x n_u)
    (z₀ : MSACState n_x n_u) (T : ℝ) : 0 ≤ msacRadiusBound sp z₀ T :=
  le_trans (by positivity) (le_add_of_le_of_nonneg (le_max_left _ _) zero_le_one)

private theorem clampedMSAC_sol_apriori_bound {n_x n_u : ℕ} (sp : MSACSpec n_x n_u)
    (z₀ : MSACState n_x n_u)
    (hmask0 : ∀ i j, augParamMask i j = false → z₀.2.2.2.1 i j = 0 ∧ z₀.2.2.2.2 i j = 0)
    {R T : ℝ} (z : ℝ → MSACState n_x n_u) (hz_cont : Continuous z) (hz_t0 : z sp.t₀ = z₀)
    (hz_deriv : ∀ s : ℝ, HasDerivAt z
      (clampedMSACField sp.A_p sp.A_m sp.B_p sp.B_m sp.P sp.lam sp.u_max sp.γ sp.β sp.μ
        sp.r_ext R s (z s)) s)
    (hR_gt : msacRadiusBound sp z₀ T - 1 < R) :
    ∀ t ∈ Icc sp.t₀ (sp.t₀ + T), ‖z t‖ < R := by
  set t₀ := sp.t₀
  set V₀ := msacLyapunov sp.P sp.γ sp.lam ((z₀.1 - z₀.2.1) - z₀.2.2.1) (Matrix.of z₀.2.2.2.1)
    (augParamTrue sp.K_x sp.K_r sp.lam) (Matrix.of z₀.2.2.2.2)
  set M_eu := Real.sqrt (V₀ / sp.p_min)
  set M_mat := ‖(fun i j ↦ augParamTrue sp.K_x sp.K_r sp.lam i j :
    Fin n_u → Fin (n_x + 2 * n_u) → ℝ)‖ + Real.sqrt (2 * sp.γ * V₀ / min sp.lam_min 1)
  set M_xm := (‖z₀.2.1‖ ^ 2 + 1) *
    Real.exp ((2 * ‖matCLM sp.A_m‖ + ‖matCLM sp.B_m‖ * sp.r_max) * T)
  set M_xp := (‖z₀.1‖ ^ 2 + 1) *
    Real.exp ((2 * ‖matCLM sp.A_p‖ + ‖matCLM (effInputMatrix sp.B_p sp.lam)‖ * sp.u_max) * T)
  set M_eΔ := M_xp + M_xm + M_eu
  have hR' : max (‖z₀‖ + 1) (max M_xp (max M_xm (max M_eΔ M_mat))) < R := by
    simpa [msacRadiusBound] using hR_gt
  have hV₀_nn : 0 ≤ V₀ := msacLyapunov_nonneg sp.hLyap.2.1.posSemidef sp.hγ
    (fun i ↦ sp.hlam_min.le.trans (sp.hlam_bounds i).1) _ _ _ _
  have hz0_lt : ‖z₀‖ < R := by
    linarith [le_max_left (‖z₀‖ + 1) (max M_xp (max M_xm (max M_eΔ M_mat)))]
  have hmask_all := clampedMSAC_sol_mask_false_zero hz_deriv fun i j hm ↦ by
    rw [hz_t0]; exact hmask0 i j hm
  by_contra hnot; push Not at hnot; obtain ⟨t_bad, ht_bad_mem, ht_bad_ge⟩ := hnot
  let S : Set ℝ := {s ∈ Icc t₀ (t₀ + T) | R ≤ ‖z s‖}
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hz_cont.norm)
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let t_star := sInf S
  have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem ⟨t_bad, ht_bad_mem, ht_bad_ge⟩ hS_bdd
  have ht_star_gt : t₀ < t_star := lt_of_le_of_ne ht_star_mem.1.1 fun heq ↦ by
    have hge := ht_star_mem.2; rw [← heq, hz_t0] at hge; linarith
  have hnorm_lt_Ico : ∀ s ∈ Ico t₀ t_star, ‖z s‖ < R := fun s hs ↦ by
    by_contra hge; push Not at hge
    exact (not_le_of_gt hs.2) (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht_star_mem.1.2⟩, hge⟩)
  have hnorm_le_Icc : ∀ s ∈ Icc t₀ t_star, ‖z s‖ ≤ R := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · have hne : (𝓝[Ico t₀ t_star] t_star).NeBot := by
        rw [nhdsWithin_Ico_eq_nhdsLT ht_star_gt]; infer_instance
      exact le_of_tendsto hz_cont.norm.continuousAt.continuousWithinAt
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ (hnorm_lt_Ico τ hτ).le)
    · exact (hnorm_lt_Ico s ⟨hs.1, hlt⟩).le
  let x_p : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z s).1
  let x_m : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z s).2.1
  let e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z s).2.2.1
  let Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := fun s ↦ Matrix.of (z s).2.2.2.1
  let K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ := fun s ↦ extractKx (z s).2.2.2.2
  let K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ := fun s ↦ extractKr (z s).2.2.2.2
  let lam_hat : ℝ → Fin n_u → ℝ := fun s ↦ extractLam (z s).2.2.2.2
  have hTheta_eq : ∀ s : ℝ,
      augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) = Matrix.of (z s).2.2.2.2 :=
    fun s ↦ augParamEst_extract_eq (z s).2.2.2.2 fun i j hm ↦ (hmask_all i j hm s).2
  have hz_unclamped : ∀ s ∈ Icc t₀ t_star, HasDerivAt z
      (unclampedMSACField sp.A_p sp.A_m sp.B_p sp.B_m sp.P sp.lam sp.u_max sp.γ sp.β sp.μ
        sp.r_ext s (z s)) s := fun s hs ↦ by
    have hd := hz_deriv s; rwa [clampedMSACField_of_norm_le (hnorm_le_Icc s hs)] at hd
  have hxp_on : ∀ s ∈ Icc t₀ t_star, HasDerivAt x_p
      (plantRHS sp.A_p sp.B_p sp.lam sp.u_max (x_p s)
        (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (sp.r s))) s := fun s hs ↦ by
    simpa [x_p, unclampedMSACField, sp.hr_eq s hs.1, K_x_hat, K_r_hat] using
      hasDerivAt_fst' (hz_unclamped s hs)
  have hxm_on : ∀ s ∈ Icc t₀ t_star,
      HasDerivAt x_m (refSystemRHS sp.A_m sp.B_m (x_m s) (sp.r s)) s := fun s hs ↦ by
    simpa [x_m, unclampedMSACField, sp.hr_eq s hs.1] using
      hasDerivAt_fst' (hasDerivAt_snd' (hz_unclamped s hs))
  have heΔ_on : ∀ s ∈ Icc t₀ t_star, HasDerivAt e_Δ
      (auxErrorRHS sp.A_m sp.B_p (lam_hat s) (e_Δ s)
        (satDiscrepancy sp.u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (sp.r s)))) s :=
    fun s hs ↦ by
      simpa [e_Δ, x_p, unclampedMSACField, sp.hr_eq s hs.1, K_x_hat, K_r_hat, lam_hat] using
        hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hz_unclamped s hs)))
  let V : ℝ → ℝ := fun s ↦ msacLyapunov sp.P sp.γ sp.lam ((x_p s - x_m s) - e_Δ s) (Ξ_a s)
    (augParamTrue sp.K_x sp.K_r sp.lam) (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))
  have hV_deriv : ∀ s ∈ Icc t₀ t_star, ∃ dV : ℝ, HasDerivAt V dV s ∧ dV ≤ 0 := fun s hs ↦ by
    have heu_d := hasDerivAt_augError sp.hMatch (hxp_on s hs) (hxm_on s hs) (heΔ_on s hs)
    have hXi_d : ∀ i j, augParamMask i j = true →
        HasDerivAt (fun τ ↦ Ξ_a τ i j)
          (-sp.γ * ((sp.B_pᵀ * sp.P).toEuclideanLin ((x_p s - x_m s) - e_Δ s) i) *
            augRegressor (x_p s) (sp.r s)
              (satDiscrepancy sp.u_max
                (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (sp.r s))) j) s :=
      fun i j hm ↦ by
        have h1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_fst'
          (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hz_unclamped s hs))))) i) j
        simpa [Ξ_a, x_p, x_m, e_Δ, K_x_hat, K_r_hat, unclampedMSACField, sp.hr_eq s hs.1, hm]
          using h1
    have hTh_d : ∀ i j, augParamMask i j = true →
        HasDerivAt (fun τ ↦ augParamEst (K_x_hat τ) (K_r_hat τ) (lam_hat τ) i j)
          (-sp.β * hotNormFactor sp.μ (augRegressor (x_p s) (sp.r s)
              (satDiscrepancy sp.u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (sp.r s)))) *
            (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) i j - Ξ_a s i j)) s :=
      fun i j hm ↦ by
        have h1 := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_snd'
          (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hz_unclamped s hs))))) i) j
        simp only [hTheta_eq, Matrix.of_apply]
        simpa [Ξ_a, x_p, K_x_hat, K_r_hat, unclampedMSACField, sp.hr_eq s hs.1, hm] using h1
    refine ⟨_, hasDerivAt_msacLyapunov_at sp.hLyap sp.hγ.ne' heu_d hXi_d hTh_d
      (fun i j hm τ ↦ (hmask_all i j hm τ).1), ?_⟩
    have hle := deriv_msacLyapunov_le_zero sp.hq_min sp.hlam_min sp.hlam_bounds sp.hγ sp.hβ sp.hμ
      sp.hQ_lower ((x_p s - x_m s) - e_Δ s) (augRegressor (x_p s) (sp.r s)
        (satDiscrepancy sp.u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (sp.r s))))
      (Ξ_a s) (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))
    have h1 : 0 ≤ (sp.q_min / 2) * ‖(x_p s - x_m s) - e_Δ s‖ ^ 2 :=
      mul_nonneg (div_nonneg sp.hq_min.le zero_le_two) (sq_nonneg _)
    have h2 : 0 ≤ (2 * sp.β * min sp.lam_min 1 / sp.γ) * ∑ i : Fin n_u,
        ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) i j - Ξ_a s i j) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two sp.hβ.le)
        (le_min sp.hlam_min.le zero_le_one)) sp.hγ.le)
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hV_anti : AntitoneOn V (Icc t₀ t_star) := antitoneOn_of_deriv_nonpos (convex_Icc t₀ t_star)
    (fun s hs ↦ (hV_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt)
    (fun s hs ↦ (hV_deriv s (Ioo_subset_Icc_self (interior_Icc (a := t₀) (b := t_star) ▸ hs)))
      |>.choose_spec.1.differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hV_deriv s (Ioo_subset_Icc_self hs)).choose_spec.1.deriv]
      exact (hV_deriv s (Ioo_subset_Icc_self hs)).choose_spec.2
  have hVt_le : V t_star ≤ V₀ := by
    simpa only [V, hz_t0, x_p, x_m, e_Δ, Ξ_a, hTheta_eq] using
      hV_anti ⟨le_rfl, ht_star_gt.le⟩ ⟨ht_star_gt.le, le_rfl⟩ ht_star_gt.le
  have heu_star : ‖(x_p t_star - x_m t_star) - e_Δ t_star‖ ≤ M_eu := by
    have hsq := (norm_augError_sq_le_of_lyapunov sp.hp_min sp.hγ
      (fun i ↦ sp.hlam_min.le.trans (sp.hlam_bounds i).1) sp.hP_lower
      ((x_p t_star - x_m t_star) - e_Δ t_star) (Ξ_a t_star) (augParamTrue sp.K_x sp.K_r sp.lam)
      (augParamEst (K_x_hat t_star) (K_r_hat t_star) (lam_hat t_star))).trans
      (div_le_div_of_nonneg_right hVt_le sp.hp_min.le)
    rw [← Real.sq_sqrt (div_nonneg hV₀_nn sp.hp_min.le)] at hsq
    nlinarith [norm_nonneg ((x_p t_star - x_m t_star) - e_Δ t_star),
      Real.sqrt_nonneg (V₀ / sp.p_min)]
  have hxi_star : ‖(z t_star).2.2.2.1‖ ≤ M_mat :=
    entry_abs_le_of_msacLyapunov_xi sp.hLyap.2.1.posSemidef sp.hγ sp.hlam_min
      (fun i ↦ (sp.hlam_bounds i).1) hV₀_nn ((x_p t_star - x_m t_star) - e_Δ t_star) (Ξ_a t_star)
      (augParamTrue sp.K_x sp.K_r sp.lam)
      (augParamEst (K_x_hat t_star) (K_r_hat t_star) (lam_hat t_star)) hVt_le
  have hth_star : ‖(z t_star).2.2.2.2‖ ≤ M_mat := by
    simpa only [hTheta_eq t_star, Matrix.of_apply] using entry_abs_le_of_msacLyapunov_theta
      sp.hLyap.2.1.posSemidef sp.hγ sp.hlam_min (fun i ↦ (sp.hlam_bounds i).1) hV₀_nn
      ((x_p t_star - x_m t_star) - e_Δ t_star) (Ξ_a t_star) (augParamTrue sp.K_x sp.K_r sp.lam)
      (augParamEst (K_x_hat t_star) (K_r_hat t_star) (lam_hat t_star)) hVt_le
  have hTstar_le : t_star - t₀ ≤ T := by linarith [ht_star_mem.1.2]
  have hxm_star : ‖(z t_star).2.1‖ ≤ M_xm := (norm_le_of_hasDerivAt_linear_bound
    (T := t_star - t₀) (K := ‖matCLM sp.A_m‖) (C := ‖matCLM sp.B_m‖ * sp.r_max) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) sp.hrmax) (fun s hs ↦ hxm_on s ⟨hs.1, by linarith [hs.2]⟩)
    (fun s hs ↦ by
      rw [refSystemRHS_def]
      exact (norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le sp.A_m (x_m s))
        ((norm_toEuclideanLin_le sp.B_m (sp.r s)).trans
          (mul_le_mul_of_nonneg_left (sp.hr_bound s hs.1) (norm_nonneg _)))))
    ⟨ht_star_gt.le, by linarith⟩).trans (by
      rw [show x_m t₀ = z₀.2.1 from congr_arg (fun w ↦ w.2.1) hz_t0]
      have := sp.hrmax
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hTstar_le (by positivity))) (by positivity))
  have hxp_star : ‖(z t_star).1‖ ≤ M_xp := (norm_le_of_hasDerivAt_linear_bound
    (T := t_star - t₀) (K := ‖matCLM sp.A_p‖)
    (C := ‖matCLM (effInputMatrix sp.B_p sp.lam)‖ * sp.u_max) (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) sp.hu_max) (fun s hs ↦ hxp_on s ⟨hs.1, by linarith [hs.2]⟩)
    (fun s _ ↦ by
      rw [plantRHS_def]
      exact (norm_add_le _ _).trans (add_le_add (norm_toEuclideanLin_le sp.A_p (x_p s))
        ((norm_toEuclideanLin_le (effInputMatrix sp.B_p sp.lam) _).trans
          (mul_le_mul_of_nonneg_left (norm_ballSat_le sp.hu_max _) (norm_nonneg _)))))
    ⟨ht_star_gt.le, by linarith⟩).trans (by
      rw [show x_p t₀ = z₀.1 from congr_arg (fun w ↦ w.1) hz_t0]
      have := sp.hu_max
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hTstar_le (by positivity))) (by positivity))
  have heΔ_star : ‖(z t_star).2.2.1‖ ≤ M_eΔ := by
    have h1 := (norm_sub_le (x_p t_star - x_m t_star)
      ((x_p t_star - x_m t_star) - e_Δ t_star)).trans
        (add_le_add (norm_sub_le (x_p t_star) (x_m t_star)) le_rfl)
    rw [show (x_p t_star - x_m t_star) - ((x_p t_star - x_m t_star) - e_Δ t_star) =
      (z t_star).2.2.1 by dsimp only [x_p, x_m, e_Δ]; abel] at h1
    change ‖x_p t_star‖ ≤ M_xp at hxp_star; change ‖x_m t_star‖ ≤ M_xm at hxm_star
    linarith [hxp_star, hxm_star, heu_star, h1]
  have hz_star_le : ‖z t_star‖ ≤ max M_xp (max M_xm (max M_eΔ M_mat)) := by
    simp only [Prod.norm_def]
    exact max_le_max hxp_star (max_le_max hxm_star (max_le_max heΔ_star (max_le hxi_star hth_star)))
  exact not_le_of_gt (hz_star_le.trans_lt
    ((le_max_right (‖z₀‖ + 1) (max M_xp (max M_xm (max M_eΔ M_mat)))).trans_lt hR')) ht_star_mem.2

end PrivateHelpers

/-- **Global closed-loop well-posedness on `[t₀, ∞)` for the MSAC + High-Order Tuner system**:
for any Hurwitz reference model `(A_m, P, Q)`, matched plant `(A_p, B_p, lam, K_x, K_r)` with
`0 < lam_min ≤ lam i ≤ lam_max`, High-Order Tuner gains `γ > 0`, `β > 0`, normalization `μ`
satisfying the Lyapunov threshold, saturation level `u_max ≥ 0`, continuous bounded reference
input `r` on `[t₀, ∞)`, and initial data `(x_p0, x_m0, e_Δ0, Ξ_a0, Θ_hat0)` vanishing on
off-diagonal entries of the `diag(λ)` block, there exists a global continuously differentiable
closed-loop trajectory `(x_p, x_m, e_Δ, K̂_x, K̂_r, λ̂, Ξ_a)` on `[t₀, ∞)` matching the initial
data and satisfying all plant, reference, auxiliary-error, and High-Order Tuner differential
equations of `msac_stability` and `IsMSACHOTSol`. -/
theorem exists_isMSACHOTClosedLoopSol {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ u_max r_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hu_max : 0 ≤ u_max)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)} (hr_cont : ContinuousOn r (Ici t₀))
    (hr_bound : ∀ t ≥ t₀, ‖r t‖ ≤ r_max)
    (x_p0 x_m0 e_Δ0 : EuclideanSpace ℝ (Fin n_x))
    (Ξ_a0 Θ_hat0 : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ)
    (hmask0 : ∀ i j, augParamMask i j = false → Ξ_a0 i j = 0 ∧ Θ_hat0 i j = 0) :
    ∃ (x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x))
      (K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ)
      (K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ)
      (lam_hat : ℝ → Fin n_u → ℝ)
      (Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ),
      x_p t₀ = x_p0 ∧ x_m t₀ = x_m0 ∧ e_Δ t₀ = e_Δ0 ∧ Ξ_a t₀ = Ξ_a0 ∧
      augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀) = Θ_hat0 ∧
      (∀ t ≥ t₀, HasDerivAt x_p
        (plantRHS A_p B_p lam u_max (x_p t)
          (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t) ∧
      (∀ t ≥ t₀, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t) ∧
      (∀ t ≥ t₀, HasDerivAt e_Δ
        (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
          (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t) ∧
      IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ augRegressor (x_p s) (r s)
          (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
        Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) := by
  classical
  obtain ⟨p_min, hp_min, _, _, hP_bounds⟩ := exists_pos_weightedNormSq_bounds hLyap.2.1
  have hP_lower : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v := fun v ↦ (hP_bounds v).1
  have hrmax : 0 ≤ r_max := (norm_nonneg (r t₀)).trans (hr_bound t₀ le_rfl)
  let r_ext : ℝ → EuclideanSpace ℝ (Fin n_u) := fun t ↦ r (max t t₀)
  have hr_ext_cont : Continuous r_ext :=
    hr_cont.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t t₀
  have hr_ext_eq : ∀ s ≥ t₀, r_ext s = r s := fun s hs ↦ by simp [r_ext, max_eq_left hs]
  have hr_ext_bound : ∀ t : ℝ, ‖r_ext t‖ ≤ r_max := fun t ↦ hr_bound _ (le_max_right t t₀)
  let sp : MSACSpec n_x n_u :=
    { A_p, A_m, B_p, B_m, P, Q, lam, K_x, K_r, u_max, r_max, γ, β, μ, p_min, q_min, lam_min,
      lam_max, t₀, r, r_ext, hLyap, hMatch, hp_min, hq_min, hlam_min, hlam_bounds, hγ, hβ, hu_max,
      hrmax, hμ, hP_lower, hQ_lower, hr_eq := hr_ext_eq, hr_bound }
  let z₀ : MSACState n_x n_u := (x_p0, x_m0, e_Δ0, (fun i j ↦ Ξ_a0 i j), (fun i j ↦ Θ_hat0 i j))
  let R_bound := msacRadiusBound sp z₀
  have hex_nat : ∀ N : ℕ, ∃ z : ℝ → MSACState n_x n_u, Continuous z ∧ z t₀ = z₀ ∧
      ∀ t : ℝ, HasDerivAt z (clampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext
        (R_bound (N : ℝ)) t (z t)) t := fun N ↦ exists_global_clampedMSAC_sol A_p A_m B_p B_m P
    lam u_max γ β μ r_ext (msacRadiusBound_nonneg sp z₀ (N : ℝ)) hu_max hr_ext_cont hr_ext_bound
    t₀ z₀
  choose zN hzN_cont hzN_t0 hzN_deriv using hex_nat
  have hzN_bound : ∀ (N : ℕ), ∀ t ∈ Icc t₀ (t₀ + (N : ℝ)), ‖zN N t‖ < R_bound (N : ℝ) :=
    fun N t ht ↦ clampedMSAC_sol_apriori_bound sp z₀ (fun i j hm ↦ hmask0 i j hm)
      (zN N) (hzN_cont N) (hzN_t0 N) (hzN_deriv N) (by simp [R_bound]) t ht
  have hzN_agree : ∀ {M N : ℕ}, M ≤ N → EqOn (zN M) (zN N) (Icc t₀ (t₀ + (M : ℝ))) :=
    fun {M N} hMN ↦ by
      refine clampedMSAC_sol_eqOn (msacRadiusBound_nonneg sp z₀ (N : ℝ)) hu_max hr_ext_bound
        (hzN_cont M).continuousOn (hzN_cont N).continuousOn (fun s hs ↦ ?_)
        (fun s _ ↦ hzN_deriv N s) ((hzN_t0 M).trans (hzN_t0 N).symm)
      have hltM := hzN_bound M s (Ico_subset_Icc_self hs)
      have hltN : ‖zN M s‖ ≤ R_bound (N : ℝ) :=
        hltM.le.trans (msacRadiusBound_mono sp z₀ (Nat.cast_le.mpr hMN))
      have hd := hzN_deriv M s
      rwa [clampedMSACField_of_norm_le hltM.le, ← clampedMSACField_of_norm_le hltN] at hd
  let z_glued : ℝ → MSACState n_x n_u :=
    fun t ↦ if t₀ ≤ t then zN (Nat.ceil (t - t₀) + 1) t else zN 1 t
  have hz_eq_of_Icc : ∀ (N : ℕ) {t : ℝ}, t ∈ Icc t₀ (t₀ + (N : ℝ)) →
      Nat.ceil (t - t₀) + 1 ≤ N → z_glued t = zN N t := fun N t ht hMN ↦ by
    rw [show z_glued t = zN (Nat.ceil (t - t₀) + 1) t from ite_eq_left ht.1]
    have hc := Nat.le_ceil (t - t₀); exact hzN_agree hMN ⟨ht.1, by push_cast; linarith⟩
  have hglued_t0 : z_glued t₀ = z₀ := by
    simp only [z_glued, le_refl, ↓reduceIte, sub_self, Nat.ceil_zero, zero_add]; exact hzN_t0 1
  have hglued_near_t0 : EqOn z_glued (zN 1) (Iio (t₀ + 1)) := fun s hs ↦ by
    rcases lt_or_ge s t₀ with hlt | hge
    · exact ite_eq_right (not_le.mpr hlt)
    · have hs_lt := mem_Iio.mp hs
      have hc : Nat.ceil (s - t₀) ≤ 1 := Nat.ceil_le.mpr (by norm_num; linarith)
      exact (hz_eq_of_Icc 2 ⟨hge, by norm_num; linarith⟩ (by omega)).trans
        (hzN_agree (M := 1) (N := 2) (by omega) ⟨hge, by norm_num; linarith⟩).symm
  have hglued_near_gt : ∀ {t : ℝ}, t₀ < t →
      EqOn z_glued (zN (Nat.ceil (t - t₀) + 2)) (Ioo t₀ (t₀ + ((Nat.ceil (t - t₀) + 1 : ℕ) : ℝ))) :=
    fun {t} _ s hs ↦ by
      have hc : Nat.ceil (s - t₀) ≤ Nat.ceil (t - t₀) + 1 := Nat.ceil_le.mpr (by linarith [hs.2])
      have hcast : ((Nat.ceil (t - t₀) + 1 : ℕ) : ℝ) ≤ ((Nat.ceil (t - t₀) + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (t - t₀) + 1 ≤ Nat.ceil (t - t₀) + 2)
      exact hz_eq_of_Icc (Nat.ceil (t - t₀) + 2) ⟨hs.1.le, by linarith [hs.2]⟩ (by omega)
  have hglued_deriv : ∀ t ≥ t₀, HasDerivAt z_glued
      (unclampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext t (z_glued t)) t := by
    intro t ht; rcases eq_or_lt_of_le ht with rfl | hgt
    · have hlt : ‖zN 1 t₀‖ < R_bound ((1 : ℕ) : ℝ) := hzN_bound 1 t₀ ⟨le_rfl, by norm_num⟩
      have hd : HasDerivAt (zN 1)
          (unclampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext t₀ (zN 1 t₀)) t₀ := by
        have h := hzN_deriv 1 t₀
        rwa [Nat.cast_one, clampedMSACField_of_norm_le (by simpa using hlt.le)] at h
      have hcongr := hd.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Iio_mem_nhds (lt_add_one t₀)) fun _ hs ↦ hglued_near_t0 hs)
      rwa [← hglued_near_t0 (mem_Iio.mpr (lt_add_one t₀))] at hcongr
    · let N := Nat.ceil (t - t₀) + 2; have hc := Nat.le_ceil (t - t₀)
      have ht_mem : t ∈ Ioo t₀ (t₀ + ((Nat.ceil (t - t₀) + 1 : ℕ) : ℝ)) :=
        ⟨hgt, by push_cast; linarith⟩
      have hlt : ‖zN N t‖ < R_bound (N : ℝ) :=
        hzN_bound N t ⟨ht, by dsimp only [N]; push_cast; linarith⟩
      have hd : HasDerivAt (zN N)
          (unclampedMSACField A_p A_m B_p B_m P lam u_max γ β μ r_ext t (zN N t)) t := by
        have h := hzN_deriv N t; rwa [clampedMSACField_of_norm_le hlt.le] at h
      have hcongr := hd.congr_of_eventuallyEq (Filter.eventually_of_mem
        (Ioo_mem_nhds ht_mem.1 ht_mem.2) fun _ hs ↦ hglued_near_gt hgt hs)
      rwa [← hglued_near_gt hgt ht_mem] at hcongr
  have hzN_mask : ∀ (N : ℕ), ∀ i j, augParamMask i j = false →
      ∀ s : ℝ, (zN N s).2.2.2.1 i j = 0 ∧ (zN N s).2.2.2.2 i j = 0 := fun N ↦
    clampedMSAC_sol_mask_false_zero (hzN_deriv N) fun i j hm ↦ by rw [hzN_t0 N]; exact hmask0 i j hm
  have hglued_mask : ∀ i j, augParamMask i j = false →
      ∀ s : ℝ, (z_glued s).2.2.2.1 i j = 0 ∧ (z_glued s).2.2.2.2 i j = 0 := fun i j hm s ↦ by
    dsimp only [z_glued]; split_ifs; exacts [hzN_mask _ i j hm s, hzN_mask 1 i j hm s]
  let x_p : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z_glued s).1
  let x_m : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z_glued s).2.1
  let e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x) := fun s ↦ (z_glued s).2.2.1
  let Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ := fun s ↦ Matrix.of (z_glued s).2.2.2.1
  let K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ := fun s ↦ extractKx (z_glued s).2.2.2.2
  let K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ := fun s ↦ extractKr (z_glued s).2.2.2.2
  let lam_hat : ℝ → Fin n_u → ℝ := fun s ↦ extractLam (z_glued s).2.2.2.2
  have hTheta_eq : ∀ s : ℝ, augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) =
      Matrix.of (z_glued s).2.2.2.2 :=
    fun s ↦ augParamEst_extract_eq (z_glued s).2.2.2.2 fun i j hm ↦ (hglued_mask i j hm s).2
  refine ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a,
    congr_arg (fun w ↦ w.1) hglued_t0, congr_arg (fun w ↦ w.2.1) hglued_t0,
    congr_arg (fun w ↦ w.2.2.1) hglued_t0,
    by ext i j; exact congr_arg (fun w ↦ w.2.2.2.1 i j) hglued_t0,
    by rw [hTheta_eq t₀]; ext i j; exact congr_arg (fun w ↦ w.2.2.2.2 i j) hglued_t0,
    fun t ht ↦ by simpa [x_p, unclampedMSACField, hr_ext_eq t ht, K_x_hat, K_r_hat] using
      hasDerivAt_fst' (hglued_deriv t ht),
    fun t ht ↦ by simpa [x_m, unclampedMSACField, hr_ext_eq t ht] using
      hasDerivAt_fst' (hasDerivAt_snd' (hglued_deriv t ht)),
    fun t ht ↦ by simpa [e_Δ, x_p, unclampedMSACField, hr_ext_eq t ht, K_x_hat, K_r_hat,
      lam_hat] using hasDerivAt_fst' (hasDerivAt_snd' (hasDerivAt_snd' (hglued_deriv t ht))),
    ⟨fun t ht i j hm ↦ ⟨by
        have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_fst'
          (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hglued_deriv t ht))))) i) j
        simpa [Ξ_a, x_p, x_m, e_Δ, K_x_hat, K_r_hat, unclampedMSACField, hr_ext_eq t ht, hm]
          using hd, by
        have hd := hasDerivAt_pi.mp (hasDerivAt_pi.mp (hasDerivAt_snd'
          (hasDerivAt_snd' (hasDerivAt_snd' (hasDerivAt_snd' (hglued_deriv t ht))))) i) j
        have heq : (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s) i j) =
            fun s ↦ (z_glued s).2.2.2.2 i j := funext fun s ↦ by rw [hTheta_eq s, Matrix.of_apply]
        dsimp only; rw [heq, hTheta_eq t, Matrix.of_apply]
        simpa [Ξ_a, x_p, K_x_hat, K_r_hat, unclampedMSACField, hr_ext_eq t ht, hm] using hd⟩,
      fun i j hm s ↦ ⟨(hglued_mask i j hm s).1,
        augParamEst_eq_zero_of_mask_false (K_x_hat s) (K_r_hat s) (lam_hat s) hm⟩⟩⟩

/-- Gain-parameterized initial-data corollary of `exists_isMSACHOTClosedLoopSol` matching the
initial gain tuple `(K_x0, K_r0, lam0, Ξ_a0)` directly. -/
theorem exists_isMSACHOTClosedLoopSol_of_gains {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ u_max r_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hu_max : 0 ≤ u_max)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {r : ℝ → EuclideanSpace ℝ (Fin n_u)} (hr_cont : ContinuousOn r (Ici t₀))
    (hr_bound : ∀ t ≥ t₀, ‖r t‖ ≤ r_max)
    (x_p0 x_m0 e_Δ0 : EuclideanSpace ℝ (Fin n_x))
    (K_x0 : Matrix (Fin n_u) (Fin n_x) ℝ) (K_r0 : Matrix (Fin n_u) (Fin n_u) ℝ)
    (lam0 : Fin n_u → ℝ) (Ξ_a0 : Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ)
    (hΞ0 : ∀ i j, augParamMask i j = false → Ξ_a0 i j = 0) :
    ∃ (x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x))
      (K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ)
      (K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ)
      (lam_hat : ℝ → Fin n_u → ℝ)
      (Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ),
      x_p t₀ = x_p0 ∧ x_m t₀ = x_m0 ∧ e_Δ t₀ = e_Δ0 ∧ Ξ_a t₀ = Ξ_a0 ∧
      K_x_hat t₀ = K_x0 ∧ K_r_hat t₀ = K_r0 ∧ lam_hat t₀ = lam0 ∧
      (∀ t ≥ t₀, HasDerivAt x_p
        (plantRHS A_p B_p lam u_max (x_p t)
          (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t) ∧
      (∀ t ≥ t₀, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t) ∧
      (∀ t ≥ t₀, HasDerivAt e_Δ
        (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
          (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t) ∧
      IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ augRegressor (x_p s) (r s)
          (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
        Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) := by
  obtain ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a, hxp0, hxm0, heΔ0, hxi0, hth0,
      hxp, hxm, heΔ, hHOT⟩ :=
    exists_isMSACHOTClosedLoopSol hLyap hMatch hq_min hlam_min hlam_bounds hγ hβ hu_max hμ
      hQ_lower hr_cont hr_bound x_p0 x_m0 e_Δ0 Ξ_a0 (augParamEst K_x0 K_r0 lam0)
      fun i j hm ↦ ⟨hΞ0 i j hm, augParamEst_eq_zero_of_mask_false K_x0 K_r0 lam0 hm⟩
  refine ⟨x_p, x_m, e_Δ, K_x_hat, K_r_hat, lam_hat, Ξ_a, hxp0, hxm0, heΔ0, hxi0,
    by ext i ix; simpa using congr_arg (fun M ↦ M i (augColKx ix)) hth0,
    by ext i ir; simpa using congr_arg (fun M ↦ M i (augColKr ir)) hth0,
    by ext i; simpa using congr_arg (fun M ↦ M i (augColLam i)) hth0,
    hxp, hxm, heΔ, hHOT⟩

/-- Joint satisfiability witness on `Fin 1 × Fin 1` for `exists_isMSACHOTClosedLoopSol` on an
open-loop unstable plant `A_p = !![1]` with nonzero initial state `x_p0 = !₂[1]`. -/
theorem exists_isMSACHOTClosedLoopSol_fin1_witness :
    let A_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let A_m : Matrix (Fin 1) (Fin 1) ℝ := -1
    let B_p : Matrix (Fin 1) (Fin 1) ℝ := 1
    let B_m : Matrix (Fin 1) (Fin 1) ℝ := 1
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let lam : Fin 1 → ℝ := fun _ ↦ 2
    ∃ (x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin 1))
      (K_x_hat K_r_hat : ℝ → Matrix (Fin 1) (Fin 1) ℝ) (lam_hat : ℝ → Fin 1 → ℝ)
      (Ξ_a : ℝ → Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ),
      x_p 0 = !₂[(1 : ℝ)] ∧ x_m 0 = 0 ∧ e_Δ 0 = 0 ∧ Ξ_a 0 = 0 ∧
      augParamEst (K_x_hat 0) (K_r_hat 0) (lam_hat 0) = 0 ∧
      (∀ t ≥ 0, HasDerivAt x_p
        (plantRHS A_p B_p lam 1 (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) 0)) t) ∧
      (∀ t ≥ 0, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) 0) t) ∧
      (∀ t ≥ 0, HasDerivAt e_Δ
        (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
          (satDiscrepancy 1 (msacControl (K_x_hat t) (K_r_hat t) (x_p t) 0))) t) ∧
      IsMSACHOTSol B_p P 1 1 8 0 (fun s ↦ (x_p s - x_m s) - e_Δ s)
        (fun s ↦ augRegressor (x_p s) 0
          (satDiscrepancy 1 (msacControl (K_x_hat s) (K_r_hat s) (x_p s) 0)))
        Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)) := by
  intro A_p A_m B_p B_m P lam
  let Q : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let K_x : Matrix (Fin 1) (Fin 1) ℝ := -1
  let K_r : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  have hPB_le : ‖matCLM (B_pᵀ * P)‖ ≤ 1 := by
    rw [show B_pᵀ * P = (1 : Matrix (Fin 1) (Fin 1) ℝ) by simp [B_p, P]]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [matCLM_apply]
  have hμ : 4 * (1 : ℝ) * max (2 : ℝ) 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (1 * 2) ≤ 8 := by
    rw [show max (2 : ℝ) 1 = 2 by norm_num]; nlinarith [norm_nonneg (matCLM (B_pᵀ * P)), hPB_le]
  rw [← show WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) = !₂[(1 : ℝ)] by
    apply WithLp.ofLp_injective; ext i; fin_cases i; rfl]
  exact exists_isMSACHOTClosedLoopSol (Q := Q) (K_x := K_x) (K_r := K_r) (q_min := 2)
    (lam_min := 2) (lam_max := 2) (γ := 1) (β := 1) (μ := 8) (u_max := 1) (r_max := 0) (t₀ := 0)
    ⟨by simp [Matrix.IsSymm], Matrix.PosDef.one, by simp [Q, Matrix.IsSymm],
      Matrix.PosDef.one.smul (by norm_num),
      by ext i j; fin_cases i; fin_cases j; simp [A_m, Q]; ring⟩
    ⟨by ext i j; fin_cases i; fin_cases j; simp [A_p, A_m, B_p, K_x, effInputMatrix_def]; ring,
     by ext i j; fin_cases i; fin_cases j; simp [B_p, B_m, K_r, effInputMatrix_def]⟩
    (by norm_num) (by norm_num) (fun _ ↦ ⟨le_rfl, le_rfl⟩) zero_lt_one zero_lt_one zero_le_one
    hμ (fun v ↦ by simp [Q, Optimization.weightedNormSq_smul_matrix,
      Optimization.weightedNormSq_one])
    (r := fun _ ↦ 0) continuousOn_const (fun _ _ ↦ by simp)
    (WithLp.toLp 2 (fun _ ↦ (1 : ℝ))) 0 0 0 0 (fun _ _ _ ↦ ⟨rfl, rfl⟩)

end Papers.arxiv_2303_06221
