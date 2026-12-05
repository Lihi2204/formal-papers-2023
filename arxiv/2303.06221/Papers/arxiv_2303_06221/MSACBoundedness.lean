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

public import Papers.arxiv_2303_06221.MSACStability

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# MSAC Closed-Loop Boundedness and Saturation-Order Tracking Bounds

Formalization in Lean with standard axioms of the closed-loop boundedness constants and main
stability theorem in Section IV.A.2 of Sunbochen Tang and
Anuradha M. Annaswamy, *Indirect Adaptive Optimal Control in the Presence of Input Saturation*,
`arXiv:2303.06221`:

1. **Stability margin constants**: `msacRho`, `msacPB`, `msacBeta`,
   `msacA0`, `msacXMin`, `msacXMax`, `msacKBarMax`, and the radius equivalence
   `msacXMin_lt_msacXMax_div_rho_iff`.
2. **Uniform parameter-error bounds from initial Lyapunov sublevel set**:
   `norm_gainErr_le_of_initial_lyapunov`, and the printed initial Lyapunov condition discrepancy
   witness `printedTheorem2LyapCond_insufficient`.
3. **Closed-loop state invariance and saturation-order tracking error**:
   `norm_state_lt_xMax`, `norm_trackingError_le_sup_satDiscrepancy`,
   `norm_trackingError_le_exp_add_sup_satDiscrepancy`, `msac_stability`, and
   `msac_stability_with_barbalat`.

## Source correspondence

Anchored to `main.tex` (lines 353–388): `\label{thm: stability}`.

## Formalization notes

1. Condition (2) of `\label{thm: stability}` (line 377) prints
   `√(V(t₀)) < \bar{K}_{max} √(λ_min / γ_max)`, omitting the `diag(λ)` block weight `1` in
   `min(λ_min, 1)` and the triangle-inequality factor `2` in
   `V(t₀) ≤ (min(λ_min, 1) / (2γ)) K_max²` (`printedTheorem2LyapCond_insufficient`).
2. In `\label{equ:HT_2}` (line 295), the printed threshold `μ ≥ (2γ / β) ‖P B_p‖_F²` omits
   `max(λ_max, 1)` and `q_min`; `norm_gainErr_le_of_initial_lyapunov` and `msac_stability` use
   the sharp factor `2 * γ * max(λ_max, 1) * ‖matCLM (B_pᵀ * P)‖² / (β * q_min) ≤ μ`, while
   `msac_stability_with_barbalat` retains factor `4` for Barbalat `e_u → 0` convergence.
-/

@[expose] public section

open Filter MeasureTheory Matrix Set Topology
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_2303_06221

section PrivateHelpers

private theorem toEuclideanLin_mul_apply {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ)
    (B : Matrix (Fin m) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

private theorem two_inner_P_A_eq_neg_Q {n_x : ℕ} {A_m P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) (hLyap : A_mᵀ * P + P * A_m = -Q) (v : EuclideanSpace ℝ (Fin n_x)) :
    2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ = -Optimization.weightedNormSq Q v := by
  have h1 : ⟪v, (A_mᵀ * P).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, ← Optimization.isAdjointPair_toEuclideanLin_transpose,
      real_inner_comm]
  have h2 : ⟪v, (P * A_m).toEuclideanLin v⟫_ℝ = ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [toEuclideanLin_mul_apply, Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq]
  have hsum : Optimization.weightedNormSq (A_mᵀ * P + P * A_m) v =
      2 * ⟪P.toEuclideanLin v, A_m.toEuclideanLin v⟫_ℝ := by
    rw [Optimization.weightedNormSq_def, map_add Matrix.toEuclideanLin, LinearMap.add_apply,
      inner_add_right]; linarith
  rw [hLyap, Optimization.weightedNormSq_def, map_neg Matrix.toEuclideanLin,
    LinearMap.neg_apply, inner_neg_right] at hsum; exact hsum.symm

private theorem hasDerivAt_const_weightedNormSq {n_x : ℕ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    (hSym : P.IsSymm) {x : ℝ → EuclideanSpace ℝ (Fin n_x)} {dx : EuclideanSpace ℝ (Fin n_x)}
    {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ Optimization.weightedNormSq P (x s))
      (2 * ⟪P.toEuclideanLin (x t), dx⟫_ℝ) t := by
  refine (hx.inner ℝ ((matCLM P).hasFDerivAt.comp_hasDerivAt t hx)).congr_deriv ?_
  dsimp only [Function.comp_apply, matCLM_apply]
  rw [show ⟪x t, P.toEuclideanLin dx⟫_ℝ = ⟪P.toEuclideanLin (x t), dx⟫_ℝ by
      rw [real_inner_comm, Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq,
        real_inner_comm],
    real_inner_comm dx (P.toEuclideanLin (x t))]; ring

private theorem weightedInner_sq_le_weightedNormSq {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hSym : P.IsSymm) (hPSD : P.PosSemidef) (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪P.toEuclideanLin v, w⟫_ℝ ^ 2 ≤
      Optimization.weightedNormSq P v * Optimization.weightedNormSq P w := by
  let a := Optimization.weightedNormSq P v; let b := ⟪P.toEuclideanLin v, w⟫_ℝ
  let c := Optimization.weightedNormSq P w
  have hquad : ∀ t : ℝ, 0 ≤ a + 2 * t * b + t ^ 2 * c := fun t ↦ by
    have hnn := Optimization.weightedNormSq_nonneg hPSD (v + t • w)
    have hc1 : ⟪v, P.toEuclideanLin w⟫_ℝ = b := by
      dsimp [b]; rw [Optimization.isAdjointPair_toEuclideanLin_transpose, hSym.eq]
    have hc2 : ⟪w, P.toEuclideanLin v⟫_ℝ = b := real_inner_comm _ _
    simp only [Optimization.weightedNormSq_def, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real] at hnn
    change 0 ≤ a + t * ⟪w, P.toEuclideanLin v⟫_ℝ + t * (⟪v, P.toEuclideanLin w⟫_ℝ + t * c) at hnn
    rw [hc1, hc2] at hnn; linarith
  by_cases hw : c = 0
  · change ⟪P.toEuclideanLin v, w⟫_ℝ ^ 2 ≤ Optimization.weightedNormSq P v * c
    rw [hw, mul_zero]; by_contra hpos; push Not at hpos
    have hne : b ≠ 0 := fun h0 ↦ by dsimp [b] at h0; rw [h0] at hpos; norm_num at hpos
    have ht := hquad (-(a + 1) / (2 * b)); rw [hw, mul_zero, add_zero] at ht
    have hcancel : 2 * (-(a + 1) / (2 * b)) * b = -(a + 1) := by field_simp [hne]
    linarith
  · have hc_pos : 0 < c := lt_of_le_of_ne (Optimization.weightedNormSq_nonneg hPSD w) (Ne.symm hw)
    have hmul := mul_nonneg hc_pos.le (hquad (-b / c))
    have hsimp : c * (a + 2 * (-b / c) * b + (-b / c) ^ 2 * c) = a * c - b ^ 2 := by
      field_simp [hw]; ring
    linarith

private theorem inner_P_le_sqrt_mul {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {p_max : ℝ}
    (hSym : P.IsSymm) (hPSD : P.PosSemidef) (hp_max : 0 ≤ p_max)
    (hP_upper : ∀ w, Optimization.weightedNormSq P w ≤ p_max * ‖w‖ ^ 2)
    (v w : EuclideanSpace ℝ (Fin n)) :
    ⟪P.toEuclideanLin v, w⟫_ℝ ≤
      Real.sqrt (Optimization.weightedNormSq P v) * Real.sqrt p_max * ‖w‖ := by
  have hv_nn := Optimization.weightedNormSq_nonneg hPSD v
  have hrhs_eq : Optimization.weightedNormSq P v * (p_max * ‖w‖ ^ 2) =
      (Real.sqrt (Optimization.weightedNormSq P v) * Real.sqrt p_max * ‖w‖) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hv_nn, Real.sq_sqrt hp_max]; ring
  have hrhs_nn : 0 ≤ Real.sqrt (Optimization.weightedNormSq P v) * Real.sqrt p_max * ‖w‖ := by
    positivity
  nlinarith [weightedInner_sq_le_weightedNormSq hSym hPSD v w,
    mul_le_mul_of_nonneg_left (hP_upper w) hv_nn]

private theorem exp_affine_bound_Icc {V dV : ℝ → ℝ} {t₀ t α B0 : ℝ}
    (ht : t₀ ≤ t) (hα : 0 < α) (hV0 : 0 ≤ V t₀) (hB0 : 0 ≤ B0)
    (hV : ∀ s ∈ Icc t₀ t, HasDerivAt V (dV s) s)
    (hdiss : ∀ s ∈ Ioo t₀ t, dV s ≤ -α * V s + α * B0) : V t ≤ V t₀ + B0 := by
  let g : ℝ → ℝ := fun s ↦ (V s - B0) * Real.exp (α * (s - t₀))
  have hg_ant : AntitoneOn g (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
      (fun s hs ↦ (((hV s hs).sub_const B0).mul
        (((hasDerivAt_id s).sub_const t₀ |>.const_mul α).exp)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (((hV s (Ioo_subset_Icc_self
        (interior_Icc (a := t₀) (b := t) ▸ hs))).sub_const B0).mul
        (((hasDerivAt_id s).sub_const t₀ |>.const_mul
          α).exp)).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
    rw [interior_Icc] at hs
    have hgd := (((hV s (Ioo_subset_Icc_self hs)).sub_const B0).mul
      ((hasDerivAt_id s).sub_const t₀ |>.const_mul α).exp).congr_deriv (by dsimp only [id])
    rw [show deriv g s = _ from hgd.deriv]
    have h1 : dV s + α * (V s - B0) ≤ 0 := by linarith [hdiss s hs]
    calc dV s * Real.exp (α * (s - t₀)) + (V s - B0) * (Real.exp (α * (s - t₀)) * (α * 1))
        = (dV s + α * (V s - B0)) * Real.exp (α * (s - t₀)) := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_nonneg _)
  have hg_le := hg_ant ⟨le_refl t₀, ht⟩ ⟨ht, le_refl t⟩ ht
  dsimp [g] at hg_le; simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hg_le
  have hexp_ge : 1 ≤ Real.exp (α * (t - t₀)) := Real.one_le_exp (by positivity)
  by_cases hle : V t ≤ B0
  · linarith
  · push Not at hle; nlinarith

private theorem barrier_lt_of_deriv_neg {V dV : ℝ → ℝ} {t₀ B : ℝ}
    (hV_cont : ContinuousOn V (Ici t₀)) (hV0 : V t₀ < B)
    (hdV : ∀ s ≥ t₀, HasDerivAt V (dV s) s)
    (hneg_at : ∀ s ≥ t₀, V s = B → dV s < 0) : ∀ t ≥ t₀, V t < B := by
  intro t ht; by_contra hnot; push Not at hnot
  let S : Set ℝ := Ici t₀ ∩ V ⁻¹' Ici B
  have hS_closed : IsClosed S := hV_cont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hS_ne : S.Nonempty := ⟨t, ht, hnot⟩; have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1⟩
  let t_star := sInf S; have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_star_gt : t₀ < t_star := lt_of_le_of_ne ht_star_mem.1 fun heq ↦ by
    rw [← heq] at ht_star_mem; have : B ≤ V t₀ := ht_star_mem.2; linarith
  have hV_star_eq : V t_star = B := by
    refine le_antisymm ?_ ht_star_mem.2; by_contra hgt; push Not at hgt
    obtain ⟨s, hs_iv, hs_eq⟩ := intermediate_value_Icc ht_star_gt.le
      (hV_cont.mono Icc_subset_Ici_self) (⟨hV0.le, hgt.le⟩ : B ∈ Icc (V t₀) (V t_star))
    rw [le_antisymm hs_iv.2 (csInf_le hS_bdd ⟨hs_iv.1, hs_eq.ge⟩)] at hs_eq; linarith
  have hd_neg : dV t_star < 0 := hneg_at t_star ht_star_mem.1 hV_star_eq
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope.mp (hdV t_star ht_star_mem.1))
      (-dV t_star / 2) (by linarith)))
  let s := max ((t₀ + t_star) / 2) (t_star - δ / 2)
  have hs_lt_star : s < t_star := max_lt (by linarith) (by linarith)
  have hs_dist : dist s t_star < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt_star)]
    linarith [le_max_right ((t₀ + t_star) / 2) (t_star - δ / 2)]
  have hslope_lt : (V s - V t_star) / (s - t_star) < 0 := by
    have hclose := hδ hs_dist hs_lt_star.ne
    rw [Real.dist_eq, slope_def_field] at hclose; linarith [(abs_lt.mp hclose).2]
  have hVs_gt : B < V s := by
    by_contra hle; push Not at hle
    have hdiv := div_nonneg_of_nonpos (show V s - V t_star ≤ 0 by linarith)
      (sub_neg.mpr hs_lt_star).le
    linarith
  exact not_lt.mpr
    (csInf_le hS_bdd ⟨(lt_of_lt_of_le (by linarith) (le_max_left _ _)).le, hVs_gt.le⟩)
    hs_lt_star

private theorem norm_matCLM_sq_le_sum_sq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖matCLM M‖ ^ 2 ≤ ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  let F : ℝ := ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2
  have hF_nn : 0 ≤ F := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hop : ‖matCLM M‖ ≤ Real.sqrt F := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg F) fun v ↦ ?_
    have hsq : ‖matCLM M v‖ ^ 2 ≤ (Real.sqrt F * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hF_nn, EuclideanSpace.norm_sq_eq]
      simp only [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
        dotProduct, Real.norm_eq_abs, sq_abs]
      have hrow : ∀ i : Fin m,
          (∑ j : Fin n, M i j * v j) ^ 2 ≤ (∑ j : Fin n, (M i j) ^ 2) * ‖v‖ ^ 2 := fun i ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
        exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M i j) (fun j ↦ v j)
      exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by rw [← Finset.sum_mul])
    nlinarith [norm_nonneg (matCLM M v), mul_nonneg (Real.sqrt_nonneg F) (norm_nonneg v)]
  nlinarith [norm_nonneg (matCLM M), Real.sq_sqrt hF_nn]

private theorem frob_kx_le_augParamErr {n_x n_u : ℕ}
    (K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam lam_hat : Fin n_u → ℝ) :
    ∑ i : Fin n_u, ∑ ix : Fin n_x, ((K_x_hat - K_x) i ix) ^ 2 ≤
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinj : ∑ ix : Fin n_x, ((K_x_hat - K_x) i ix) ^ 2 =
      ∑ j ∈ Finset.univ.image (augColKx (n_u := n_u)),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ augColKx_injective h)]
    refine Finset.sum_congr rfl fun ix _ ↦ ?_
    simp only [augParamEst_augColKx, augParamTrue_augColKx, Matrix.sub_apply]
  rw [hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private theorem frob_kr_le_augParamErr {n_x n_u : ℕ}
    (K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam lam_hat : Fin n_u → ℝ) :
    ∑ i : Fin n_u, ∑ ir : Fin n_u, ((K_r_hat - K_r) i ir) ^ 2 ≤
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinj : ∑ ir : Fin n_u, ((K_r_hat - K_r) i ir) ^ 2 =
      ∑ j ∈ Finset.univ.image (augColKr (n_x := n_x)),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ augColKr_injective h)]
    refine Finset.sum_congr rfl fun ir _ ↦ ?_
    simp only [augParamEst_augColKr, augParamTrue_augColKr, Matrix.sub_apply]
  rw [hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private theorem frob_lam_le_augParamErr {n_x n_u : ℕ}
    (K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ)
    (K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ) (lam lam_hat : Fin n_u → ℝ) :
    ∑ i : Fin n_u, ∑ iu : Fin n_u, (Matrix.diagonal (lam_hat - lam) i iu) ^ 2 ≤
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hinj : ∑ iu : Fin n_u, (Matrix.diagonal (lam_hat - lam) i iu) ^ 2 =
      ∑ j ∈ Finset.univ.image (augColLam (n_x := n_x)),
        (augParamEst K_x_hat K_r_hat lam_hat i j - augParamTrue K_x K_r lam i j) ^ 2 := by
    rw [Finset.sum_image (fun a _ b _ h ↦ augColLam_injective h)]
    refine Finset.sum_congr rfl fun iu _ ↦ ?_
    simp only [augParamEst_augColLam, augParamTrue_augColLam, Matrix.diagonal, Pi.sub_apply]
    by_cases h : i = iu <;> simp [h]
  rw [hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _

private theorem norm_matCLM_diagonal_le {n_u : ℕ} {lam : Fin n_u → ℝ} {lam_max : ℝ}
    (hlam_max : 0 ≤ lam_max) (hlam : ∀ i, |lam i| ≤ lam_max) :
    ‖matCLM (Matrix.diagonal lam)‖ ≤ lam_max := by
  refine ContinuousLinearMap.opNorm_le_bound _ hlam_max fun v ↦ ?_
  have hsq : ‖matCLM (Matrix.diagonal lam) v‖ ^ 2 ≤ (lam_max * ‖v‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [matCLM_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_pow, ← sq_abs (lam i)]
    exact mul_le_mul_of_nonneg_right
      (sq_le_sq' (by linarith [abs_nonneg (lam i), hlam i]) (hlam i)) (sq_nonneg _)
  nlinarith [norm_nonneg (matCLM (Matrix.diagonal lam) v), mul_nonneg hlam_max (norm_nonneg v)]

private theorem exp_sqrt_bound_Icc {V dV : ℝ → ℝ} {t₀ t r K : ℝ}
    (ht : t₀ ≤ t) (hr : 0 < r) (hK : 0 ≤ K)
    (hV_nn : ∀ s ∈ Icc t₀ t, 0 ≤ V s)
    (hV : ∀ s ∈ Icc t₀ t, HasDerivAt V (dV s) s)
    (hdiss : ∀ s ∈ Ioo t₀ t, dV s ≤ -2 * r * V s + 2 * r * K * Real.sqrt (V s)) :
    Real.sqrt (V t) ≤ Real.sqrt (V t₀) * Real.exp (-r * (t - t₀)) + K := by
  have hε : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (V t) ≤ Real.sqrt (V t₀) * Real.exp (-r * (t - t₀)) + K + 2 * ε := by
    intro ε hε_pos
    let W : ℝ → ℝ := fun s ↦ Real.sqrt (V s + ε ^ 2)
    have hW_pos : ∀ s ∈ Icc t₀ t, 0 < W s := fun s hs ↦
      Real.sqrt_pos.mpr (by linarith [hV_nn s hs, sq_pos_of_pos hε_pos])
    have hW_deriv : ∀ s ∈ Icc t₀ t, HasDerivAt W (dV s / (2 * W s)) s := fun s hs ↦
      ((hV s hs).add_const (ε ^ 2)).sqrt
        (by linarith [hV_nn s hs, sq_pos_of_pos hε_pos] : V s + ε ^ 2 ≠ 0)
    let g : ℝ → ℝ := fun s ↦ (W s - (K + ε)) * Real.exp (r * (s - t₀))
    have hg_ant : AntitoneOn g (Icc t₀ t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t)
        (fun s hs ↦ (((hW_deriv s hs).sub_const (K + ε)).mul
          (((hasDerivAt_id s).sub_const t₀ |>.const_mul r).exp)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (((hW_deriv s (Ioo_subset_Icc_self
          (interior_Icc (a := t₀) (b := t) ▸ hs))).sub_const (K + ε)).mul
          (((hasDerivAt_id s).sub_const t₀ |>.const_mul
            r).exp)).differentiableAt.differentiableWithinAt) (fun s hs ↦ ?_)
      rw [interior_Icc] at hs
      have hs_icc := Ioo_subset_Icc_self hs
      have hgd := (((hW_deriv s hs_icc).sub_const (K + ε)).mul
        ((hasDerivAt_id s).sub_const t₀ |>.const_mul r).exp).congr_deriv (by dsimp only [id])
      rw [show deriv g s = _ from hgd.deriv]
      have hWs_pos : 0 < W s := hW_pos s hs_icc
      have hW_sq : W s ^ 2 = V s + ε ^ 2 :=
        Real.sq_sqrt (by linarith [hV_nn s hs_icc, sq_pos_of_pos hε_pos])
      have hsqrt_le : Real.sqrt (V s) ≤ W s :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hε_le : ε ≤ W s := by
        have h1 : Real.sqrt (ε ^ 2) ≤ W s :=
          Real.sqrt_le_sqrt (by linarith [hV_nn s hs_icc])
        rwa [Real.sqrt_sq hε_pos.le] at h1
      have hlin : dV s + 2 * r * W s * (W s - (K + ε)) ≤ 0 := by
        have h1 : 2 * r * K * (Real.sqrt (V s) - W s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hsqrt_le)
        have h2 : 2 * r * ε * (ε - W s) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hε_le)
        have hd := hdiss s hs
        nlinarith [hW_sq]
      have hdiv : dV s / (2 * W s) + r * (W s - (K + ε)) ≤ 0 := by
        rw [div_add' _ _ _ (by positivity : 2 * W s ≠ 0),
          div_le_iff₀ (by positivity : 0 < 2 * W s), zero_mul]
        linarith
      calc (dV s / (2 * W s)) * Real.exp (r * (s - t₀)) +
            (W s - (K + ε)) * (Real.exp (r * (s - t₀)) * (r * 1))
          = (dV s / (2 * W s) + r * (W s - (K + ε))) * Real.exp (r * (s - t₀)) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hdiv (Real.exp_nonneg _)
    have hg_le := hg_ant ⟨le_refl t₀, ht⟩ ⟨ht, le_refl t⟩ ht
    dsimp [g] at hg_le; simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at hg_le
    have hmul := mul_le_mul_of_nonneg_right hg_le (Real.exp_nonneg (-r * (t - t₀)))
    have hexp_cancel :
        ((W t - (K + ε)) * Real.exp (r * (t - t₀))) * Real.exp (-r * (t - t₀)) =
          W t - (K + ε) := by
      rw [mul_assoc, ← Real.exp_add, show r * (t - t₀) + -r * (t - t₀) = 0 by ring,
        Real.exp_zero, mul_one]
    rw [hexp_cancel] at hmul
    have hWt_ge : Real.sqrt (V t) ≤ W t := Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hWt0_le : W t₀ ≤ Real.sqrt (V t₀) + ε := by
      have hsq : W t₀ ^ 2 ≤ (Real.sqrt (V t₀) + ε) ^ 2 := by
        rw [Real.sq_sqrt (by linarith [hV_nn t₀ ⟨le_refl t₀, ht⟩, sq_pos_of_pos hε_pos]), add_sq,
          Real.sq_sqrt (hV_nn t₀ ⟨le_refl t₀, ht⟩)]
        nlinarith [Real.sqrt_nonneg (V t₀), hε_pos]
      nlinarith [hW_pos t₀ ⟨le_refl t₀, ht⟩, Real.sqrt_nonneg (V t₀), hε_pos]
    have hexp_le_one : Real.exp (-r * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr ht])
    have hexp_nn : 0 ≤ Real.exp (-r * (t - t₀)) := Real.exp_nonneg _
    linarith [hmul, hWt_ge, mul_le_mul_of_nonneg_right hWt0_le hexp_nn,
      mul_le_mul_of_nonneg_left hexp_le_one hε_pos.le,
      mul_nonneg (show 0 ≤ K + ε by positivity) hexp_nn]
  by_contra hnot; push Not at hnot
  set Δ := Real.sqrt (V t) - (Real.sqrt (V t₀) * Real.exp (-r * (t - t₀)) + K)
  have hΔ : 0 < Δ := sub_pos.mpr hnot
  linarith [hε (Δ / 3) (by positivity)]

private theorem continuousOn_msac_augRegressor {n_x n_u : ℕ} {u_max t₀ : ℝ}
    (hu_max : 0 ≤ u_max) {x_p : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {r u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    (hxp_cont : ContinuousOn x_p (Ici t₀)) (hr_cont : ContinuousOn r (Ici t₀))
    (hu_cont : ContinuousOn u (Ici t₀)) :
    ContinuousOn (fun s ↦ augRegressor (x_p s) (r s) (satDiscrepancy u_max (u s))) (Ici t₀) := by
  have hball_cont : Continuous (ballSat (n_u := n_u) u_max) := Metric.continuous_iff.mpr
    fun v ε hε ↦ ⟨ε, hε, fun w hw ↦ (norm_ballSat_sub_ballSat_le hu_max w v).trans_lt hw⟩
  have hdu_cont : ContinuousOn (fun s ↦ satDiscrepancy u_max (u s)) (Ici t₀) :=
    (hball_cont.comp_continuousOn hu_cont).sub hu_cont
  have hcoord : ContinuousOn (fun s (j : Fin (n_x + 2 * n_u)) ↦
      match splitAugCol j with
      | Sum.inl (Sum.inl ix) => x_p s ix
      | Sum.inl (Sum.inr ir) => r s ir
      | Sum.inr iu => -(satDiscrepancy u_max (u s) iu)) (Ici t₀) := by
    refine continuousOn_pi.mpr fun j ↦ ?_
    cases splitAugCol j with
    | inl s1 =>
      cases s1 with
      | inl ix => exact (EuclideanSpace.proj ix).continuous.comp_continuousOn hxp_cont
      | inr ir => exact (EuclideanSpace.proj ir).continuous.comp_continuousOn hr_cont
    | inr iu => exact ((EuclideanSpace.proj iu).continuous.comp_continuousOn hdu_cont).neg
  rw [show (fun s ↦ augRegressor (x_p s) (r s) (satDiscrepancy u_max (u s))) =
      fun s ↦ WithLp.toLp 2 fun j ↦
        match splitAugCol j with
        | Sum.inl (Sum.inl ix) => x_p s ix
        | Sum.inl (Sum.inr ir) => r s ir
        | Sum.inr iu => -(satDiscrepancy u_max (u s) iu) from rfl]
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn hcoord

private theorem msac_augRegressor_bound {n_x n_u : ℕ} {u_max x_max r_max K_max : ℝ}
    (hu_max : 0 ≤ u_max) (hx_max : 0 ≤ x_max) (hr_max : 0 ≤ r_max) (hK_max : 0 ≤ K_max)
    {K_x K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ}
    {x_p : EuclideanSpace ℝ (Fin n_x)} {r : EuclideanSpace ℝ (Fin n_u)}
    (hKx : ‖matCLM (K_x_hat - K_x)‖ ≤ K_max) (hKr : ‖matCLM (K_r_hat - K_r)‖ ≤ K_max)
    (hx : ‖x_p‖ ≤ x_max) (hr : ‖r‖ ≤ r_max) :
    ‖augRegressor x_p r (satDiscrepancy u_max (msacControl K_x_hat K_r_hat x_p r))‖ ≤
      x_max + r_max +
        (u_max + ((‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max)) := by
  have hmat_add : ∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ),
      matCLM (A + B) = matCLM A + matCLM B := fun A B ↦ by
    ext v i; simp [matCLM_apply, Matrix.toLpLin_apply]
  have hKx_hat : ‖matCLM K_x_hat‖ ≤ ‖matCLM K_x‖ + K_max := by
    have hsplit : K_x_hat = K_x + (K_x_hat - K_x) := (add_sub_cancel K_x K_x_hat).symm
    have htri := norm_add_le (matCLM K_x) (matCLM (K_x_hat - K_x))
    rw [← hmat_add, ← hsplit] at htri; linarith
  have hKr_hat : ‖matCLM K_r_hat‖ ≤ ‖matCLM K_r‖ + K_max := by
    have hsplit : K_r_hat = K_r + (K_r_hat - K_r) := (add_sub_cancel K_r K_r_hat).symm
    have htri := norm_add_le (matCLM K_r) (matCLM (K_r_hat - K_r))
    rw [← hmat_add, ← hsplit] at htri; linarith
  have hu_le : ‖msacControl K_x_hat K_r_hat x_p r‖ ≤
      (‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max := by
    rw [msacControl_def]
    have h1 := (norm_toEuclideanLin_le K_x_hat x_p).trans
      (mul_le_mul hKx_hat hx (norm_nonneg _) (add_nonneg (norm_nonneg _) hK_max))
    have h2 := (norm_toEuclideanLin_le K_r_hat r).trans
      (mul_le_mul hKr_hat hr (norm_nonneg _) (add_nonneg (norm_nonneg _) hK_max))
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hdu_le : ‖satDiscrepancy u_max (msacControl K_x_hat K_r_hat x_p r)‖ ≤
      u_max + ((‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max) := by
    rw [satDiscrepancy_def]
    exact (norm_sub_le _ _).trans (add_le_add (norm_ballSat_le hu_max _) hu_le)
  have hsq : ‖augRegressor x_p r (satDiscrepancy u_max (msacControl K_x_hat K_r_hat x_p r))‖ ^ 2 ≤
      (x_max + r_max +
        (u_max + ((‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max))) ^ 2 := by
    rw [norm_sq_augRegressor]
    nlinarith [norm_nonneg x_p, norm_nonneg r,
      norm_nonneg (satDiscrepancy u_max (msacControl K_x_hat K_r_hat x_p r))]
  have hM_nn : 0 ≤ x_max + r_max +
      (u_max + ((‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max)) := by
    have := norm_nonneg (matCLM K_x); have := norm_nonneg (matCLM K_r); positivity
  nlinarith [norm_nonneg
    (augRegressor x_p r (satDiscrepancy u_max (msacControl K_x_hat K_r_hat x_p r)))]

private theorem matCLM_B_mul_nonneg {n_x n_u : ℕ} (B_p : Matrix (Fin n_x) (Fin n_u) ℝ)
    {lam : Fin n_u → ℝ} {lam_min lam_max K_max : ℝ} (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hK_max : 0 ≤ K_max) :
    0 ≤ ‖matCLM B_p‖ * (lam_max + K_max) := by
  rcases Nat.eq_zero_or_pos n_u with rfl | hnu
  · have hBp : ‖matCLM B_p‖ = 0 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by
        have hv : v = 0 := Subsingleton.elim _ _; simp [hv]) (norm_nonneg _)
    simp [hBp]
  · have hlam_max_nn : 0 ≤ lam_max :=
      le_trans hlam_min.le ((hlam_bounds ⟨0, hnu⟩).1.trans (hlam_bounds ⟨0, hnu⟩).2)
    exact mul_nonneg (norm_nonneg _) (add_nonneg hlam_max_nn hK_max)

private theorem continuousOn_msacControl_of_HOT {n_x n_u : ℕ}
    {B_p : Matrix (Fin n_x) (Fin n_u) ℝ} {P : Matrix (Fin n_x) (Fin n_x) ℝ}
    {γ β μ t₀ : ℝ} {e_u : ℝ → EuclideanSpace ℝ (Fin n_x)}
    {phi_a : ℝ → EuclideanSpace ℝ (Fin (n_x + 2 * n_u))}
    {x_p : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hxp_cont : ContinuousOn x_p (Ici t₀)) (hr_cont : ContinuousOn r (Ici t₀))
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ e_u phi_a Ξ_a
      (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s))) :
    ContinuousOn (fun τ ↦ msacControl (K_x_hat τ) (K_r_hat τ) (x_p τ) (r τ)) (Ici t₀) := by
  have hKx_cont : ContinuousOn K_x_hat (Ici t₀) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun ix s hs ↦ by
      have hd := (hHOT.1 s hs i (augColKx ix)
        (by simp [augParamMask_def, splitAugCol_augColKx])).2
      have heq : (fun τ ↦ augParamEst (K_x_hat τ) (K_r_hat τ) (lam_hat τ) i (augColKx ix)) =
          fun τ ↦ K_x_hat τ i ix :=
        funext fun τ ↦ augParamEst_augColKx (K_x_hat τ) (K_r_hat τ) (lam_hat τ) i ix
      rw [heq] at hd; exact hd.continuousAt.continuousWithinAt
  have hKr_cont : ContinuousOn K_r_hat (Ici t₀) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun ir s hs ↦ by
      have hd := (hHOT.1 s hs i (augColKr ir)
        (by simp [augParamMask_def, splitAugCol_augColKr])).2
      have heq : (fun τ ↦ augParamEst (K_x_hat τ) (K_r_hat τ) (lam_hat τ) i (augColKr ir)) =
          fun τ ↦ K_r_hat τ i ir :=
        funext fun τ ↦ augParamEst_augColKr (K_x_hat τ) (K_r_hat τ) (lam_hat τ) i ir
      rw [heq] at hd; exact hd.continuousAt.continuousWithinAt
  exact ((continuous_matCLM.comp_continuousOn hKx_cont).clm_apply hxp_cont).add
    ((continuous_matCLM.comp_continuousOn hKr_cont).clm_apply hr_cont)

end PrivateHelpers

/-! ### Stability Constants and Radius Equivalence -/

/-- Condition-number ratio `ρ = √(p_max / p_min)`. -/
noncomputable def msacRho (p_min p_max : ℝ) : ℝ := Real.sqrt (p_max / p_min)
/-- Definitional unfolding of `msacRho`. -/
theorem msacRho_def (p_min p_max : ℝ) : msacRho p_min p_max = Real.sqrt (p_max / p_min) := rfl
/-- Induced Euclidean operator norm `P_B = ‖P B_p Λ‖`. -/
noncomputable def msacPB {n_x n_u : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) : ℝ :=
  ‖matCLM (P * effInputMatrix B_p lam)‖
/-- Definitional unfolding of `msacPB`. -/
theorem msacPB_def {n_x n_u : ℕ} (P : Matrix (Fin n_x) (Fin n_x) ℝ)
    (B_p : Matrix (Fin n_x) (Fin n_u) ℝ) (lam : Fin n_u → ℝ) :
    msacPB P B_p lam = ‖matCLM (P * effInputMatrix B_p lam)‖ := rfl
/-- Auxiliary gain constant `β = P_B K_max / (‖K_x*‖ + K_max)`. -/
noncomputable def msacBeta (P_B K_x_norm K_max : ℝ) : ℝ := P_B * K_max / (K_x_norm + K_max)
/-- Definitional unfolding of `msacBeta`. -/
theorem msacBeta_def (P_B K_x_norm K_max : ℝ) :
    msacBeta P_B K_x_norm K_max = P_B * K_max / (K_x_norm + K_max) := rfl
/-- Auxiliary saturation constant `a₀ = u_min K_max / (‖K_x*‖ + K_max)`. -/
noncomputable def msacA0 (u_min K_x_norm K_max : ℝ) : ℝ := u_min * K_max / (K_x_norm + K_max)
/-- Definitional unfolding of `msacA0`. -/
theorem msacA0_def (u_min K_x_norm K_max : ℝ) :
    msacA0 u_min K_x_norm K_max = u_min * K_max / (K_x_norm + K_max) := rfl
/-- Lower state-ball radius `x_min` in `\label{thm: stability}`. -/
noncomputable def msacXMin (q_min P_B K_r_norm K_max r_max u_max : ℝ) : ℝ :=
  (3 * P_B * K_max * (r_max + 1) + 3 * P_B * K_r_norm * r_max + 2 * P_B * u_max) /
    (q_min - 3 * P_B * K_max)
/-- Definitional unfolding of `msacXMin`. -/
theorem msacXMin_def (q_min P_B K_r_norm K_max r_max u_max : ℝ) :
    msacXMin q_min P_B K_r_norm K_max r_max u_max =
      (3 * P_B * K_max * (r_max + 1) + 3 * P_B * K_r_norm * r_max + 2 * P_B * u_max) /
        (q_min - 3 * P_B * K_max) := rfl
/-- Upper state-ball radius `x_max = P_B a₀ / |q_min - 2 P_B ‖K_x*‖|`. -/
noncomputable def msacXMax (q_min P_B K_x_norm a_0 : ℝ) : ℝ :=
  P_B * a_0 / |q_min - 2 * P_B * K_x_norm|
/-- Definitional unfolding of `msacXMax`. -/
theorem msacXMax_def (q_min P_B K_x_norm a_0 : ℝ) :
    msacXMax q_min P_B K_x_norm a_0 = P_B * a_0 / |q_min - 2 * P_B * K_x_norm| := rfl
/-- Allowable parameter-error bound `\bar{K}_{max}` in `\label{thm: stability}`. -/
noncomputable def msacKBarMax (q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max : ℝ) : ℝ :=
  (q_min - (rho / a_0) * (3 * K_r_norm * r_max + 2 * u_max) * |q_min - 2 * P_B * K_x_norm|) /
    (3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm|)
/-- Definitional unfolding of `msacKBarMax`. -/
theorem msacKBarMax_def (q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max : ℝ) :
    msacKBarMax q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max =
      (q_min - (rho / a_0) * (3 * K_r_norm * r_max + 2 * u_max) * |q_min - 2 * P_B * K_x_norm|) /
        (3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm|) := rfl

/-- Exact equivalence between the invariant-annulus radius gap `x_min < x_max / ρ` and the
parameter-error threshold `K_max < \bar{K}_{max}`, valid for both
`2 * P_B * K_x_norm < q_min` and `q_min < 2 * P_B * K_x_norm`. -/
theorem msacXMin_lt_msacXMax_div_rho_iff {q_min P_B K_x_norm K_r_norm K_max rho a_0 r_max u_max : ℝ}
    (hPB : 0 < P_B) (ha0 : 0 < a_0) (hrho : 0 < rho)
    (hrmax : 0 ≤ r_max) (hq_kmax : 3 * P_B * K_max < q_min) (hq_kx : 2 * P_B * K_x_norm ≠ q_min) :
    msacXMin q_min P_B K_r_norm K_max r_max u_max < msacXMax q_min P_B K_x_norm a_0 / rho ↔
      K_max < msacKBarMax q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max := by
  have hD1 : 0 < q_min - 3 * P_B * K_max := sub_pos.mpr hq_kmax
  have hD2 : 0 < |q_min - 2 * P_B * K_x_norm| := abs_pos.mpr (sub_ne_zero.mpr hq_kx.symm)
  have hD3 : 0 < 3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm| := by
    positivity
  rw [msacXMin_def, msacXMax_def, msacKBarMax_def, div_div,
    div_lt_div_iff₀ hD1 (mul_pos hD2 hrho), lt_div_iff₀ hD3]
  have hscale :
      ((3 * P_B * K_max * (r_max + 1) + 3 * P_B * K_r_norm * r_max + 2 * P_B * u_max) *
        (|q_min - 2 * P_B * K_x_norm| * rho) <
        P_B * a_0 * (q_min - 3 * P_B * K_max)) ↔
      (P_B * a_0) *
        (K_max * (3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm|)) <
      (P_B * a_0) *
        (q_min - (rho / a_0) * (3 * K_r_norm * r_max + 2 * u_max) *
          |q_min - 2 * P_B * K_x_norm|) := by
    have hpoly :
        (P_B * a_0) *
          (q_min - (rho / a_0) * (3 * K_r_norm * r_max + 2 * u_max) *
            |q_min - 2 * P_B * K_x_norm|) -
        (P_B * a_0) *
          (K_max * (3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm|)) =
        P_B * a_0 * (q_min - 3 * P_B * K_max) -
          (3 * P_B * K_max * (r_max + 1) + 3 * P_B * K_r_norm * r_max + 2 * P_B * u_max) *
            (|q_min - 2 * P_B * K_x_norm| * rho) := by
      field_simp [ha0.ne']; ring
    constructor <;> intro h <;> linarith [hpoly]
  exact hscale.trans (mul_lt_mul_iff_of_pos_left (mul_pos hPB ha0))

private theorem msacKBarMax_lt_div {q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max : ℝ}
    (hq_min : 0 < q_min) (hPB : 0 < P_B) (ha0 : 0 < a_0) (hrho : 0 < rho)
    (hKr : 0 ≤ K_r_norm) (hrmax : 0 ≤ r_max) (humax : 0 ≤ u_max)
    (hq_kx_ne : 2 * P_B * K_x_norm ≠ q_min) :
    msacKBarMax q_min P_B K_x_norm K_r_norm rho a_0 r_max u_max < q_min / (3 * P_B) := by
  have habs : 0 < |q_min - 2 * P_B * K_x_norm| := abs_pos.mpr (sub_ne_zero.mpr hq_kx_ne.symm)
  have hD : 0 < 3 * P_B + (3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm| := by
    positivity
  rw [msacKBarMax_def, div_lt_div_iff₀ hD (by positivity)]
  have h1 :
      0 ≤ (rho / a_0) * (3 * K_r_norm * r_max + 2 * u_max) *
        |q_min - 2 * P_B * K_x_norm| * (3 * P_B) := by positivity
  have h2 :
      0 < q_min * ((3 * rho / a_0) * (r_max + 1) * |q_min - 2 * P_B * K_x_norm|) := by
    positivity
  linarith

/-! ### Gain-Error Bounds from Initial Lyapunov Sublevel Set -/

/-- Uniform operator-norm bounds on `K̂_x(t) - K_x`, `K̂_r(t) - K_r`, and `B_p diag(λ̂(t))` along
any MSAC High-Order Tuner trajectory starting in `V(t₀) ≤ (min(λ_min, 1) / (2γ)) K_max²`. -/
theorem norm_gainErr_le_of_initial_lyapunov {n_x n_u : ℕ}
    {A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {q_min lam_min lam_max γ β μ K_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hK_max : 0 ≤ K_max)
    (hμ : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ} {u_max : ℝ}
    (he_u : ∀ t ≥ t₀, HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    (hV0 : msacLyapunov P γ lam ((x_p t₀ - x_m t₀) - e_Δ t₀) (Ξ_a t₀)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀)) ≤
      (min lam_min 1 / (2 * γ)) * K_max ^ 2)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖matCLM (K_x_hat t - K_x)‖ ≤ K_max ∧ ‖matCLM (K_r_hat t - K_r)‖ ≤ K_max ∧
      ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ ‖matCLM B_p‖ * (lam_max + K_max) := by
  let w_min := min lam_min 1
  have hw_min_pos : 0 < w_min := lt_min hlam_min zero_lt_one
  have hVt_le := msacLyapunov_le_initial hLyap hq_min hlam_min hlam_bounds hγ hβ hμ hQ_lower
    he_u hHOT ht
  have hfrob_le :
      ∑ i : Fin n_u, ∑ j : Fin (n_x + 2 * n_u),
        (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) i j -
          augParamTrue K_x K_r lam i j) ^ 2 ≤ K_max ^ 2 := by
    have h1 := (norm_augParamErr_le_of_lyapunov hLyap.2.1.posSemidef hγ hlam_min
      (fun k ↦ (hlam_bounds k).1) ((x_p t - x_m t) - e_Δ t) (Ξ_a t)
      (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t))).trans
      (mul_le_mul_of_nonneg_left (hVt_le.trans hV0) (by positivity))
    have hcancel : (2 * γ / w_min) * ((w_min / (2 * γ)) * K_max ^ 2) = K_max ^ 2 := by
      field_simp [hγ.ne', hw_min_pos.ne']
    exact h1.trans_eq hcancel
  have hKx : ‖matCLM (K_x_hat t - K_x)‖ ≤ K_max := by
    have hsq := (norm_matCLM_sq_le_sum_sq (K_x_hat t - K_x)).trans
      ((frob_kx_le_augParamErr K_x (K_x_hat t) K_r (K_r_hat t) lam (lam_hat t)).trans hfrob_le)
    nlinarith [norm_nonneg (matCLM (K_x_hat t - K_x))]
  have hKr : ‖matCLM (K_r_hat t - K_r)‖ ≤ K_max := by
    have hsq := (norm_matCLM_sq_le_sum_sq (K_r_hat t - K_r)).trans
      ((frob_kr_le_augParamErr K_x (K_x_hat t) K_r (K_r_hat t) lam (lam_hat t)).trans hfrob_le)
    nlinarith [norm_nonneg (matCLM (K_r_hat t - K_r))]
  have hdlam : ‖matCLM (Matrix.diagonal (lam_hat t - lam))‖ ≤ K_max := by
    have hsq := (norm_matCLM_sq_le_sum_sq (Matrix.diagonal (lam_hat t - lam))).trans
      ((frob_lam_le_augParamErr K_x (K_x_hat t) K_r (K_r_hat t) lam (lam_hat t)).trans hfrob_le)
    nlinarith [norm_nonneg (matCLM (Matrix.diagonal (lam_hat t - lam)))]
  have heff : ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ ‖matCLM B_p‖ * (lam_max + K_max) := by
    rcases Nat.eq_zero_or_pos n_u with rfl | hnu
    · have hBp : ‖matCLM B_p‖ = 0 := le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by
          have hv : v = 0 := Subsingleton.elim _ _; simp [hv]) (norm_nonneg _)
      have heff0 : ‖matCLM (effInputMatrix B_p (lam_hat t))‖ = 0 := le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v ↦ by
          have hv : v = 0 := Subsingleton.elim _ _; simp [hv]) (norm_nonneg _)
      simp [hBp, heff0]
    · have hlam_max_nn : 0 ≤ lam_max :=
        le_trans hlam_min.le ((hlam_bounds ⟨0, hnu⟩).1.trans (hlam_bounds ⟨0, hnu⟩).2)
      have hlam_norm : ‖matCLM (Matrix.diagonal lam)‖ ≤ lam_max :=
        norm_matCLM_diagonal_le hlam_max_nn fun i ↦ by
          rw [abs_of_pos (lt_of_lt_of_le hlam_min (hlam_bounds i).1)]; exact (hlam_bounds i).2
      have hdiag_split : Matrix.diagonal (lam_hat t) =
          Matrix.diagonal lam + Matrix.diagonal (lam_hat t - lam) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
      have hdiag_norm : ‖matCLM (Matrix.diagonal (lam_hat t))‖ ≤ lam_max + K_max := by
        refine ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hlam_max_nn hK_max) fun v ↦ ?_
        rw [hdiag_split, matCLM_apply, map_add Matrix.toEuclideanLin, LinearMap.add_apply]
        have h1 := (norm_toEuclideanLin_le (Matrix.diagonal lam) v).trans
          (mul_le_mul_of_nonneg_right hlam_norm (norm_nonneg v))
        have h2 := (norm_toEuclideanLin_le (Matrix.diagonal (lam_hat t - lam)) v).trans
          (mul_le_mul_of_nonneg_right hdlam (norm_nonneg v))
        linarith [norm_add_le ((Matrix.diagonal lam).toEuclideanLin v)
          ((Matrix.diagonal (lam_hat t - lam)).toEuclideanLin v)]
      rw [effInputMatrix_def]
      exact (norm_matCLM_mul_le B_p _).trans
        (mul_le_mul_of_nonneg_left hdiag_norm (norm_nonneg _))
  exact ⟨hKx, hKr, heff⟩

/-- Statement-discrepancy witness (`\label{thm: stability}`, condition (2)): on `Fin 1 × Fin 1`
with `λ = ![4]` (`λ_min = 4 > 1`), `γ = 1`, `P = 1`, `e_u = 0`, `K_max = 1`, and
`Ξ_a = (Θ̂_a + Θ_a) / 2` differing on the `diag(λ)` block (`augBlockWeight = 1 < 4`), the
printed condition `√(V) < K_max * √(λ_min / γ)` holds (`√2 < 2`), yet the resulting parameter
estimation error `‖Θ̂_a - Θ_a‖_F = 2 > K_max`. -/
theorem printedTheorem2LyapCond_insufficient :
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let γ : ℝ := 1
    let lam_min : ℝ := 4
    let lam : Fin 1 → ℝ := ![lam_min]
    let K_bar_max : ℝ := 1
    let e_u : EuclideanSpace ℝ (Fin 1) := 0
    let K_x : Matrix (Fin 1) (Fin 1) ℝ := 0
    let K_r : Matrix (Fin 1) (Fin 1) ℝ := 0
    let lam_hat : Fin 1 → ℝ := ![lam_min + 2]
    let Θ_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := augParamTrue K_x K_r lam
    let Θ_hat_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := augParamEst K_x K_r lam_hat
    let Ξ_a : Matrix (Fin 1) (Fin (1 + 2 * 1)) ℝ := (1 / 2 : ℝ) • (Θ_hat_a + Θ_a)
    Real.sqrt (msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a) <
        K_bar_max * Real.sqrt (lam_min / γ) ∧
      K_bar_max < Real.sqrt (∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1), (Θ_hat_a i j - Θ_a i j) ^ 2) :=
  by
  intro P γ lam_min lam K_bar_max e_u K_x K_r lam_hat Θ_a Θ_hat_a Ξ_a
  have hcol0 : splitAugCol (n_x := 1) (n_u := 1) 0 = Sum.inl (Sum.inl 0) :=
    splitAugCol_augColKx 0
  have hcol1 : splitAugCol (n_x := 1) (n_u := 1) 1 = Sum.inl (Sum.inr 0) :=
    splitAugCol_augColKr 0
  have hcol2 : splitAugCol (n_x := 1) (n_u := 1) 2 = Sum.inr 0 := splitAugCol_augColLam 0
  have hdiff0 : Θ_hat_a 0 0 - Θ_a 0 0 = 0 := by
    simp [Θ_hat_a, Θ_a, augParamEst_def, augParamTrue_def, hcol0]
  have hdiff1 : Θ_hat_a 0 1 - Θ_a 0 1 = 0 := by
    simp [Θ_hat_a, Θ_a, augParamEst_def, augParamTrue_def, hcol1]
  have hdiff2 : Θ_hat_a 0 2 - Θ_a 0 2 = 2 := by
    simp only [Θ_hat_a, Θ_a, augParamEst_def, augParamTrue_def, Matrix.of_apply, hcol2,
      Matrix.diagonal_apply_eq]
    dsimp only [lam_hat, lam, lam_min]
    norm_num
  have hhalf : ∀ j : Fin (1 + 2 * 1),
      Ξ_a 0 j - Θ_a 0 j = (Θ_hat_a 0 j - Θ_a 0 j) / 2 ∧
      Θ_hat_a 0 j - Ξ_a 0 j = (Θ_hat_a 0 j - Θ_a 0 j) / 2 := fun j ↦ by
    simp only [Ξ_a, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    constructor <;> ring
  have hw0 : augBlockWeight (n_x := 1) lam 0 0 = 4 := by
    simp [augBlockWeight_def, hcol0, lam, lam_min]
  have hw1 : augBlockWeight (n_x := 1) lam 0 1 = 4 := by
    simp [augBlockWeight_def, hcol1, lam, lam_min]
  have hw2 : augBlockWeight (n_x := 1) lam 0 2 = 1 := by
    simp [augBlockWeight_def, hcol2]
  have hfrob : ∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1), (Θ_hat_a i j - Θ_a i j) ^ 2 = 4 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_three, hdiff0, hdiff1, hdiff2]
    norm_num
  have hlyap : msacLyapunov P γ lam e_u Ξ_a Θ_a Θ_hat_a = 2 := by
    rw [msacLyapunov_def]
    have heu0 : Optimization.weightedNormSq P e_u = 0 := by
      simp [Optimization.weightedNormSq_def, e_u]
    have hs1 : ∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1),
        augBlockWeight lam i j * (Ξ_a i j - Θ_a i j) ^ 2 = 1 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_three, (hhalf 0).1, (hhalf 1).1, (hhalf 2).1,
        hw0, hw1, hw2, hdiff0, hdiff1, hdiff2]
      norm_num
    have hs2 : ∑ i : Fin 1, ∑ j : Fin (1 + 2 * 1),
        augBlockWeight lam i j * (Θ_hat_a i j - Ξ_a i j) ^ 2 = 1 := by
      rw [Fin.sum_univ_one, Fin.sum_univ_three, (hhalf 0).2, (hhalf 1).2, (hhalf 2).2,
        hw0, hw1, hw2, hdiff0, hdiff1, hdiff2]
      norm_num
    rw [heu0, hs1, hs2]
    dsimp only [γ]
    norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨?_, ?_⟩
  · rw [hlyap, show lam_min / γ = 4 by dsimp only [lam_min, γ]; norm_num, hsqrt4]
    dsimp only [K_bar_max]; linarith
  · rw [hfrob, hsqrt4]
    dsimp only [K_bar_max]; norm_num

/-! ### Closed-Loop Boundedness and Saturation-Order Error Bound -/

private theorem state_lyapunov_deriv_neg {n_x n_u : ℕ} {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ}
    {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ} {P Q : Matrix (Fin n_x) (Fin n_x) ℝ}
    {lam : Fin n_u → ℝ} {K_x : Matrix (Fin n_u) (Fin n_x) ℝ}
    {K_r : Matrix (Fin n_u) (Fin n_u) ℝ} {q_min u_max r_max K_max x_max rho : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hq_min : 0 < q_min) (hPB : 0 < msacPB P B_p lam) (hu_max : 0 < u_max)
    (hr_max : 0 ≤ r_max) (hK_max : 0 < K_max) (hrho : 0 < rho)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (hq_kmax : 3 * msacPB P B_p lam * K_max < q_min)
    (hq_kx_ne : 2 * msacPB P B_p lam * ‖matCLM K_x‖ ≠ q_min)
    (hx_max_eq : x_max = msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max))
    (hxmin_lt : msacXMin q_min (msacPB P B_p lam) ‖matCLM K_r‖ K_max r_max u_max <
      x_max / rho)
    {x : EuclideanSpace ℝ (Fin n_x)} {r : EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : Matrix (Fin n_u) (Fin n_u) ℝ}
    (hx_low : x_max / rho ≤ ‖x‖) (hx_le : ‖x‖ ≤ x_max) (hr : ‖r‖ ≤ r_max)
    (hKx_hat : ‖matCLM (K_x_hat - K_x)‖ ≤ K_max) (hKr_hat : ‖matCLM (K_r_hat - K_r)‖ ≤ K_max) :
    2 * ⟪P.toEuclideanLin x,
      plantRHS A_p B_p lam u_max x (msacControl K_x_hat K_r_hat x r)⟫_ℝ < 0 := by
  let P_B := msacPB P B_p lam; let PB := P * effInputMatrix B_p lam
  let a_0 := msacA0 u_max ‖matCLM K_x‖ K_max
  have ha0_pos : 0 < a_0 := by
    rw [show a_0 = msacA0 u_max ‖matCLM K_x‖ K_max from rfl, msacA0_def]
    have hkx_nn : 0 ≤ ‖matCLM K_x‖ := norm_nonneg _
    positivity
  have hxmax_pos : 0 < x_max := by
    rw [hx_max_eq, msacXMax_def]
    have hden : 0 < |q_min - 2 * P_B * ‖matCLM K_x‖| :=
      abs_pos.mpr (sub_ne_zero.mpr hq_kx_ne.symm)
    exact div_pos (mul_pos hPB ha0_pos) hden
  have hlb_pos : 0 < x_max / rho := div_pos hxmax_pos hrho
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hlb_pos hx_low
  have hAm_x : A_m.toEuclideanLin x =
      A_p.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin (K_x.toEuclideanLin x) := by
    rw [← hMatch.1, map_add Matrix.toEuclideanLin, LinearMap.add_apply, toEuclideanLin_mul_apply]
  have hcomm : ∀ w, ⟪P.toEuclideanLin x, (effInputMatrix B_p lam).toEuclideanLin w⟫_ℝ =
      ⟪x, PB.toEuclideanLin w⟫_ℝ := fun w ↦ by
    rw [Optimization.isAdjointPair_toEuclideanLin_transpose, hLyap.1.eq, toEuclideanLin_mul_apply]
  have hq_neg_lt : -q_min < 0 := neg_neg_of_pos hq_min
  have hQ_neg : -Optimization.weightedNormSq Q x ≤ -q_min * ‖x‖ ^ 2 := by linarith [hQ_lower x]
  have hxmin_mul : 3 * P_B * K_max * (r_max + 1) + 3 * P_B * ‖matCLM K_r‖ * r_max +
      2 * P_B * u_max < (q_min - 3 * P_B * K_max) * ‖x‖ := by
    change 3 * msacPB P B_p lam * K_max * (r_max + 1) +
      3 * msacPB P B_p lam * ‖matCLM K_r‖ * r_max +
      2 * msacPB P B_p lam * u_max < (q_min - 3 * msacPB P B_p lam * K_max) * ‖x‖
    exact (div_lt_iff₀' (sub_pos.mpr hq_kmax)).mp (lt_of_lt_of_le hxmin_lt hx_low)
  let u := msacControl K_x_hat K_r_hat x r
  let w :=
    (K_x_hat - K_x).toEuclideanLin x + (K_r_hat - K_r).toEuclideanLin r + K_r.toEuclideanLin r
  have hw_eq : u = K_x.toEuclideanLin x + w := by
    dsimp [u, w]; rw [msacControl_def, (add_sub_cancel K_x K_x_hat).symm,
      (add_sub_cancel K_r K_r_hat).symm]; simp only [map_add, LinearMap.add_apply]; abel_nf
  have hw_norm : ‖w‖ ≤ K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max := by
    have hn1 := (norm_toEuclideanLin_le (K_x_hat - K_x) x).trans
      (mul_le_mul_of_nonneg_right hKx_hat (norm_nonneg _))
    have hn2 := (norm_toEuclideanLin_le (K_r_hat - K_r) r).trans
      (mul_le_mul hKr_hat hr (norm_nonneg _) hK_max.le)
    have hn3 := (norm_toEuclideanLin_le K_r r).trans
      (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    have htri1 := norm_add_le
      ((K_x_hat - K_x).toEuclideanLin x + (K_r_hat - K_r).toEuclideanLin r) (K_r.toEuclideanLin r)
    have htri2 := norm_add_le
      ((K_x_hat - K_x).toEuclideanLin x) ((K_r_hat - K_r).toEuclideanLin r)
    dsimp [w]; linarith [show K_max * ‖x‖ + K_max * r_max + ‖matCLM K_r‖ * r_max =
      K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max by ring]
  have hinner_w : ⟪x, PB.toEuclideanLin w⟫_ℝ ≤
      P_B * (K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max) * ‖x‖ := by
    have hn := (norm_toEuclideanLin_le PB w).trans (mul_le_mul_of_nonneg_left hw_norm hPB.le)
    change ‖PB.toEuclideanLin w‖ ≤ P_B * (K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max) at hn
    exact (real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg x])
  have hinner_Kx : -⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ ≤
      P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 := by
    have hn1 : ‖PB.toEuclideanLin (K_x.toEuclideanLin x)‖ ≤ P_B * (‖matCLM K_x‖ * ‖x‖) :=
      (norm_toEuclideanLin_le PB _).trans
        (mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le K_x x) hPB.le)
    linarith [neg_le_abs (⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ),
      abs_real_inner_le_norm x (PB.toEuclideanLin (K_x.toEuclideanLin x)),
      mul_le_mul_of_nonneg_left hn1 (norm_nonneg x),
      show ‖x‖ * (P_B * (‖matCLM K_x‖ * ‖x‖)) = P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 by ring]
  by_cases hsat : ‖u‖ ≤ u_max
  · have hRHS : plantRHS A_p B_p lam u_max x u =
        A_m.toEuclideanLin x + (effInputMatrix B_p lam).toEuclideanLin w := by
      rw [plantRHS_def, ballSat_of_norm_le hsat, hw_eq, hAm_x, map_add]; abel
    rw [show msacControl K_x_hat K_r_hat x r = u from rfl, hRHS, inner_add_right, mul_add,
      two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 x, hcomm]
    have hlin_lt : 2 * P_B * (‖matCLM K_r‖ + K_max) * r_max < (q_min - 2 * P_B * K_max) * ‖x‖ := by
      have hexp :
          (q_min - 2 * P_B * K_max) * ‖x‖ - 2 * P_B * (‖matCLM K_r‖ + K_max) * r_max =
            ((q_min - 3 * P_B * K_max) * ‖x‖ -
              (3 * P_B * K_max * (r_max + 1) + 3 * P_B * ‖matCLM K_r‖ * r_max +
                2 * P_B * u_max)) +
            (P_B * K_max * ‖x‖ + P_B * K_max * (r_max + 3) +
              P_B * ‖matCLM K_r‖ * r_max + 2 * P_B * u_max) := by ring
      have hpad :
          0 ≤ P_B * K_max * ‖x‖ + P_B * K_max * (r_max + 3) +
            P_B * ‖matCLM K_r‖ * r_max + 2 * P_B * u_max := by positivity
      linarith
    have hquad_neg :
        (-q_min + 2 * P_B * K_max) * ‖x‖ ^ 2 +
          2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ < 0 := by
      have hmul := mul_lt_mul_of_pos_right hlin_lt hx_pos
      linarith [show (-q_min + 2 * P_B * K_max) * ‖x‖ ^ 2 +
          2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ =
          (2 * P_B * (‖matCLM K_r‖ + K_max) * r_max - (q_min - 2 * P_B * K_max) * ‖x‖) *
            ‖x‖ by ring]
    linarith
  · have hu_gt : u_max < ‖u‖ := not_le.mp hsat
    have hu_pos : 0 < ‖u‖ := hu_max.trans hu_gt
    let β_u := u_max / ‖u‖
    have hβu_pos : 0 < β_u := div_pos hu_max hu_pos
    have hβu_lt : β_u < 1 := (div_lt_one hu_pos).mpr hu_gt
    have hRHS : plantRHS A_p B_p lam u_max x u =
        A_m.toEuclideanLin x - (1 - β_u) • (effInputMatrix B_p lam).toEuclideanLin
          (K_x.toEuclideanLin x) +
          β_u • (effInputMatrix B_p lam).toEuclideanLin w := by
      rw [plantRHS_def, ballSat_of_lt_norm hu_gt, show u_max / ‖u‖ = β_u from rfl, hw_eq,
        map_smul, map_add, smul_add, hAm_x]
      rw [sub_smul, one_smul]; abel
    have hderiv_eq : 2 * ⟪P.toEuclideanLin x, plantRHS A_p B_p lam u_max x u⟫_ℝ =
        -Optimization.weightedNormSq Q x -
          2 * (1 - β_u) * ⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ +
          2 * β_u * ⟪x, PB.toEuclideanLin w⟫_ℝ := by
      rw [hRHS, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        mul_add, mul_sub, two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 x, hcomm, hcomm]; ring
    have hscaled : ‖u‖ * (2 * ⟪P.toEuclideanLin x, plantRHS A_p B_p lam u_max x u⟫_ℝ) ≤
        (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 +
          u_max * (-2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
            2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := by
      have h1m_eq : ‖u‖ * (1 - β_u) = ‖u‖ - u_max := by
        dsimp [β_u]; field_simp [hu_pos.ne']
      have hβu_eq : ‖u‖ * β_u = u_max := by dsimp [β_u]; field_simp [hu_pos.ne']
      have h1m_nn : 0 ≤ ‖u‖ - u_max := sub_nonneg.mpr hu_gt.le
      rw [hderiv_eq]
      calc ‖u‖ * (-Optimization.weightedNormSq Q x -
              2 * (1 - β_u) * ⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ +
              2 * β_u * ⟪x, PB.toEuclideanLin w⟫_ℝ)
          = ‖u‖ * (-Optimization.weightedNormSq Q x) +
              2 * (‖u‖ - u_max) * (-⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ) +
              2 * u_max * ⟪x, PB.toEuclideanLin w⟫_ℝ := by
            calc ‖u‖ * (-Optimization.weightedNormSq Q x -
                    2 * (1 - β_u) * ⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ +
                    2 * β_u * ⟪x, PB.toEuclideanLin w⟫_ℝ)
                = ‖u‖ * (-Optimization.weightedNormSq Q x) +
                    2 * (‖u‖ * (1 - β_u)) * (-⟪x, PB.toEuclideanLin (K_x.toEuclideanLin x)⟫_ℝ) +
                    2 * (‖u‖ * β_u) * ⟪x, PB.toEuclideanLin w⟫_ℝ := by ring
              _ = _ := by rw [h1m_eq, hβu_eq]
        _ ≤ ‖u‖ * (-q_min * ‖x‖ ^ 2) +
              2 * (‖u‖ - u_max) * (P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2) +
              2 * u_max * (P_B * (K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max) * ‖x‖) := by
            gcongr
        _ = (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 +
              u_max * (-2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
                2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := by ring
    have hprod_neg : ‖u‖ * (2 * ⟪P.toEuclideanLin x, plantRHS A_p B_p lam u_max x u⟫_ℝ) < 0 := by
      rcases lt_or_ge (2 * P_B * ‖matCLM K_x‖) q_min with hstable | hunstable
      · have hneg_c : -q_min + 2 * P_B * ‖matCLM K_x‖ < 0 := by linarith
        have hstep : (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 ≤
            (-q_min + 2 * P_B * ‖matCLM K_x‖) * u_max * ‖x‖ ^ 2 := by
          have := mul_le_mul_of_nonpos_left hu_gt.le hneg_c.le
          exact mul_le_mul_of_nonneg_right this (sq_nonneg ‖x‖)
        have hlin_lt : 2 * P_B * (‖matCLM K_r‖ + K_max) * r_max <
            (q_min - 2 * P_B * K_max) * ‖x‖ := by
          have hexp :
              (q_min - 2 * P_B * K_max) * ‖x‖ - 2 * P_B * (‖matCLM K_r‖ + K_max) * r_max =
                ((q_min - 3 * P_B * K_max) * ‖x‖ -
                  (3 * P_B * K_max * (r_max + 1) + 3 * P_B * ‖matCLM K_r‖ * r_max +
                    2 * P_B * u_max)) +
                (P_B * K_max * ‖x‖ + P_B * K_max * (r_max + 3) +
                  P_B * ‖matCLM K_r‖ * r_max + 2 * P_B * u_max) := by ring
          have hpad :
              0 ≤ P_B * K_max * ‖x‖ + P_B * K_max * (r_max + 3) +
                P_B * ‖matCLM K_r‖ * r_max + 2 * P_B * u_max := by positivity
          linarith
        have hbr_neg : (-q_min + 2 * P_B * K_max) * ‖x‖ ^ 2 +
            2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ < 0 := by
          have hmul := mul_lt_mul_of_pos_right hlin_lt hx_pos
          linarith [show (-q_min + 2 * P_B * K_max) * ‖x‖ ^ 2 +
              2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ =
              (2 * P_B * (‖matCLM K_r‖ + K_max) * r_max -
                (q_min - 2 * P_B * K_max) * ‖x‖) * ‖x‖ by ring]
        calc ‖u‖ * (2 * ⟪P.toEuclideanLin x, plantRHS A_p B_p lam u_max x u⟫_ℝ)
            ≤ (-q_min + 2 * P_B * ‖matCLM K_x‖) * u_max * ‖x‖ ^ 2 +
                u_max * (-2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
                  2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := by linarith [hscaled, hstep]
          _ = u_max * ((-q_min + 2 * P_B * K_max) * ‖x‖ ^ 2 +
                2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := by ring
          _ < 0 := mul_neg_of_pos_of_neg hu_max hbr_neg
      · have hkx_nn : 0 ≤ ‖matCLM K_x‖ := norm_nonneg _
        have hden_pos : 0 < ‖matCLM K_x‖ + K_max := by positivity
        have hu_bound : ‖u‖ ≤ (‖matCLM K_x‖ + K_max) * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max := by
          have hnKx := norm_toEuclideanLin_le K_x x
          rw [hw_eq]
          have htri := (norm_add_le _ _).trans (add_le_add hnKx hw_norm)
          linarith [show ‖matCLM K_x‖ * ‖x‖ + (K_max * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max) =
            (‖matCLM K_x‖ + K_max) * ‖x‖ + (‖matCLM K_r‖ + K_max) * r_max by ring]
        have hdiff_nn : 0 ≤ 2 * P_B * ‖matCLM K_x‖ - q_min := sub_nonneg.mpr hunstable
        have habs_eq : |q_min - 2 * P_B * ‖matCLM K_x‖| = 2 * P_B * ‖matCLM K_x‖ - q_min := by
          rw [abs_of_nonpos (sub_nonpos.mpr hunstable)]; ring
        have hx_prod_le : (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖x‖ ≤ P_B * a_0 := by
          have hx_mul := mul_le_mul_of_nonneg_left hx_le hdiff_nn
          have hxmax_mul : |q_min - 2 * P_B * ‖matCLM K_x‖| * x_max = P_B * a_0 := by
            rw [hx_max_eq, msacXMax_def]
            dsimp only [P_B, a_0]
            have hne : |q_min - 2 * msacPB P B_p lam * ‖matCLM K_x‖| ≠ 0 := by
              change |q_min - 2 * P_B * ‖matCLM K_x‖| ≠ 0
              exact abs_ne_zero.mpr (sub_ne_zero.mpr hq_kx_ne.symm)
            field_simp [hne]
          rw [← habs_eq] at hx_mul
          have hres := hx_mul.trans_eq hxmax_mul
          rwa [habs_eq] at hres
        have hpa0_eq : P_B * a_0 = P_B * u_max * K_max / (‖matCLM K_x‖ + K_max) := by
          rw [show a_0 = msacA0 u_max ‖matCLM K_x‖ K_max from rfl, msacA0_def]; ring
        have hcoef_le : (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖x‖ * (‖matCLM K_x‖ + K_max) ≤
            P_B * u_max * K_max := by
          have h1 := mul_le_mul_of_nonneg_right hx_prod_le hden_pos.le
          rwa [hpa0_eq, div_mul_cancel₀ _ hden_pos.ne'] at h1
        have hterm1 : (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_x‖ + K_max) * ‖x‖) *
            ‖x‖ ^ 2 ≤ P_B * u_max * K_max * ‖x‖ ^ 2 := by
          have h2 := mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg ‖x‖)
          rwa [show (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖x‖ * (‖matCLM K_x‖ + K_max) * ‖x‖ ^ 2 =
            (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_x‖ + K_max) * ‖x‖) *
              ‖x‖ ^ 2 by ring] at h2
        have hx_prod_le_u : (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖x‖ ≤ P_B * u_max := by
          have hkmax_le : K_max / (‖matCLM K_x‖ + K_max) ≤ 1 :=
            (div_le_one hden_pos).mpr (by linarith)
          have h2 : P_B * u_max * (K_max / (‖matCLM K_x‖ + K_max)) ≤ P_B * u_max * 1 :=
            mul_le_mul_of_nonneg_left hkmax_le (by positivity)
          linarith [hx_prod_le, show P_B * a_0 = P_B * u_max * (K_max / (‖matCLM K_x‖ + K_max)) by
            rw [hpa0_eq]; ring]
        have hterm2 : (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_r‖ + K_max) * r_max) *
            ‖x‖ ^ 2 ≤ P_B * u_max * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ := by
          have hkr_nn : 0 ≤ (‖matCLM K_r‖ + K_max) * r_max := by positivity
          have h1 := mul_le_mul_of_nonneg_right hx_prod_le_u (mul_nonneg hkr_nn hx_pos.le)
          rwa [show (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖x‖ * ((‖matCLM K_r‖ + K_max) * r_max *
              ‖x‖) = (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_r‖ + K_max) * r_max) *
              ‖x‖ ^ 2 by ring,
            show P_B * u_max * ((‖matCLM K_r‖ + K_max) * r_max * ‖x‖) =
              P_B * u_max * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ by ring] at h1
        have hmain1 : (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 ≤
            P_B * u_max * K_max * ‖x‖ ^ 2 +
              P_B * u_max * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖ := by
          have hlin := mul_le_mul_of_nonneg_left hu_bound hdiff_nn
          have hlin2 := mul_le_mul_of_nonneg_right hlin (sq_nonneg ‖x‖)
          rw [show (2 * P_B * ‖matCLM K_x‖ - q_min) * ‖u‖ * ‖x‖ ^ 2 =
              (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 by ring,
            show (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_x‖ + K_max) * ‖x‖ +
              (‖matCLM K_r‖ + K_max) * r_max) * ‖x‖ ^ 2 =
              (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_x‖ + K_max) * ‖x‖) * ‖x‖ ^ 2 +
              (2 * P_B * ‖matCLM K_x‖ - q_min) * ((‖matCLM K_r‖ + K_max) * r_max) *
                ‖x‖ ^ 2 by ring] at hlin2
          linarith
        have hkx_q : -2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 ≤ -q_min * ‖x‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right (show -2 * P_B * ‖matCLM K_x‖ ≤ -q_min by linarith)
            (sq_nonneg ‖x‖)
          rwa [show (-2 * P_B * ‖matCLM K_x‖) * ‖x‖ ^ 2 =
            -2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 by ring] at h1
        have hlin_lt : 3 * P_B * (‖matCLM K_r‖ + K_max) * r_max <
            (q_min - 3 * P_B * K_max) * ‖x‖ := by
          have hpad : 0 ≤ 3 * P_B * K_max + 2 * P_B * u_max := by positivity
          linarith [show 3 * P_B * (‖matCLM K_r‖ + K_max) * r_max =
            3 * P_B * K_max * (r_max + 1) + 3 * P_B * ‖matCLM K_r‖ * r_max + 2 * P_B * u_max -
              (3 * P_B * K_max + 2 * P_B * u_max) by ring]
        have hinner_neg : -(q_min - 3 * P_B * K_max) * ‖x‖ +
            3 * P_B * (‖matCLM K_r‖ + K_max) * r_max < 0 := by linarith
        have h2 : u_max * (-2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
            2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) ≤
            u_max * (-q_min * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
              2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := by
          gcongr
        calc ‖u‖ * (2 * ⟪P.toEuclideanLin x, plantRHS A_p B_p lam u_max x u⟫_ℝ)
            ≤ (-q_min + 2 * P_B * ‖matCLM K_x‖) * ‖u‖ * ‖x‖ ^ 2 +
                u_max * (-2 * P_B * ‖matCLM K_x‖ * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
                  2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := hscaled
          _ ≤ (P_B * u_max * K_max * ‖x‖ ^ 2 +
                P_B * u_max * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) +
                u_max * (-q_min * ‖x‖ ^ 2 + 2 * P_B * K_max * ‖x‖ ^ 2 +
                  2 * P_B * (‖matCLM K_r‖ + K_max) * r_max * ‖x‖) := add_le_add hmain1 h2
          _ = u_max * ‖x‖ * (-(q_min - 3 * P_B * K_max) * ‖x‖ +
                3 * P_B * (‖matCLM K_r‖ + K_max) * r_max) := by ring
          _ < 0 := mul_neg_of_pos_of_neg (mul_pos hu_max hx_pos) hinner_neg
    exact neg_of_mul_neg_right hprod_neg hu_pos.le

/-- Positive invariance of the open Euclidean ball `‖x_p t‖ < x_max`,
valid for both stable (`2 P_B ‖K_x‖ < q_min`) and unstable (`q_min < 2 P_B ‖K_x‖`) plants. -/
theorem norm_state_lt_xMax {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {p_min p_max q_min u_max r_max K_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max) (hq_min : 0 < q_min)
    (hu_max : 0 ≤ u_max) (hr_max : 0 ≤ r_max) (hK_max : 0 < K_max)
    (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (hKmax_lt : K_max < msacKBarMax q_min (msacPB P B_p lam) ‖matCLM K_x‖ ‖matCLM K_r‖
      (msacRho p_min p_max) (msacA0 u_max ‖matCLM K_x‖ K_max) r_max u_max)
    {x_p : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    (hx0 : ‖x_p t₀‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max) / msacRho p_min p_max)
    (hxp : ∀ t ≥ t₀, HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hr : ∀ t ≥ t₀, ‖r t‖ ≤ r_max)
    (hKx_hat : ∀ t ≥ t₀, ‖matCLM (K_x_hat t - K_x)‖ ≤ K_max)
    (hKr_hat : ∀ t ≥ t₀, ‖matCLM (K_r_hat t - K_r)‖ ≤ K_max)
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖x_p t‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max) := by
  let P_B := msacPB P B_p lam
  let rho := msacRho p_min p_max
  let a_0 := msacA0 u_max ‖matCLM K_x‖ K_max
  let x_max := msacXMax q_min P_B ‖matCLM K_x‖ a_0
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min hp_max
  have hrho_pos : 0 < rho := Real.sqrt_pos.mpr (div_pos hp_max_pos hp_min)
  have hrho_sq : rho ^ 2 = p_max / p_min := Real.sq_sqrt (div_nonneg hp_max_pos.le hp_min.le)
  have hxmax_div_pos : 0 < x_max / rho := lt_of_le_of_lt (norm_nonneg _) hx0
  have hxmax_pos : 0 < x_max := (div_pos_iff_of_pos_right hrho_pos).mp hxmax_div_pos
  have hPB_pos : 0 < P_B := by
    by_contra hle; push Not at hle
    have hPB0 : P_B = 0 := le_antisymm hle (norm_nonneg _)
    have hxm0 : x_max = 0 := by dsimp [x_max]; rw [msacXMax_def, hPB0]; simp
    linarith
  have ha0_pos : 0 < a_0 := by
    by_contra hle; push Not at hle
    have ha0_0 : a_0 = 0 := by
      refine le_antisymm hle ?_
      dsimp [a_0]; rw [msacA0_def]; have := norm_nonneg (matCLM K_x); positivity
    have hxm0 : x_max = 0 := by dsimp [x_max]; rw [msacXMax_def, ha0_0]; simp
    linarith
  have humax_pos : 0 < u_max := by
    by_contra hle; push Not at hle
    have hu0 : u_max = 0 := le_antisymm hle hu_max
    have ha0_0 : a_0 = 0 := by dsimp [a_0]; rw [msacA0_def, hu0]; simp
    linarith
  have hq_kx_ne : 2 * P_B * ‖matCLM K_x‖ ≠ q_min := by
    intro heq
    have hden0 : |q_min - 2 * P_B * ‖matCLM K_x‖| = 0 := by rw [heq, sub_self, abs_zero]
    have hxm0 : x_max = 0 := by dsimp [x_max]; rw [msacXMax_def, hden0, div_zero]
    linarith
  have hq_kmax : 3 * P_B * K_max < q_min := by
    have hkbar_lt := msacKBarMax_lt_div (K_x_norm := ‖matCLM K_x‖) hq_min hPB_pos ha0_pos hrho_pos
      (norm_nonneg (matCLM K_r)) hr_max hu_max hq_kx_ne
    exact (lt_div_iff₀' (by positivity : 0 < 3 * P_B)).mp (hKmax_lt.trans hkbar_lt)
  have hxmin_lt : msacXMin q_min P_B ‖matCLM K_r‖ K_max r_max u_max < x_max / rho :=
    (msacXMin_lt_msacXMax_div_rho_iff hPB_pos ha0_pos hrho_pos hr_max hq_kmax
      hq_kx_ne).mpr hKmax_lt
  let V : ℝ → ℝ := fun s ↦ Optimization.weightedNormSq P (x_p s); let B := p_min * x_max ^ 2
  have hV_cont : ContinuousOn V (Ici t₀) := by
    have hxp_cont : ContinuousOn x_p (Ici t₀) :=
      fun s hs ↦ (hxp s hs).continuousAt.continuousWithinAt
    exact hxp_cont.inner
      ((continuous_matCLM.comp_continuousOn continuousOn_const).clm_apply hxp_cont)
  have hcancel : p_max * (x_max / rho) ^ 2 = B := by
    rw [div_pow, hrho_sq]; dsimp [B]; field_simp [hp_min.ne', hp_max_pos.ne']
  have hV0 : V t₀ < B := by
    have hsq0 := mul_lt_mul_of_pos_left
      (sq_lt_sq' (by linarith [norm_nonneg (x_p t₀), hxmax_div_pos]) hx0) hp_max_pos
    linarith [(hP_bounds (x_p t₀)).2, hcancel]
  have hVt_lt : V t < B := barrier_lt_of_deriv_neg hV_cont hV0
    (fun s hs ↦ hasDerivAt_const_weightedNormSq hLyap.1 (hxp s hs))
    (fun s hs hVs ↦ by
      have hx_low : x_max / rho ≤ ‖x_p s‖ := by
        have hsq : (x_max / rho) ^ 2 ≤ ‖x_p s‖ ^ 2 := (mul_le_mul_iff_of_pos_left hp_max_pos).mp
          (hcancel.symm ▸ hVs ▸ (hP_bounds (x_p s)).2)
        nlinarith [norm_nonneg (x_p s), hxmax_div_pos]
      have hx_le : ‖x_p s‖ ≤ x_max := by
        have hsq : ‖x_p s‖ ^ 2 ≤ x_max ^ 2 :=
          (mul_le_mul_iff_of_pos_left hp_min).mp (by linarith [(hP_bounds (x_p s)).1, hVs])
        nlinarith [norm_nonneg (x_p s), hxmax_pos]
      exact state_lyapunov_deriv_neg hLyap hMatch hq_min hPB_pos humax_pos hr_max hK_max hrho_pos
        hQ_lower hq_kmax hq_kx_ne rfl hxmin_lt hx_low hx_le (hr s hs) (hKx_hat s hs)
        (hKr_hat s hs)) t ht
  have hsq_t : ‖x_p t‖ ^ 2 < x_max ^ 2 :=
    (mul_lt_mul_iff_of_pos_left hp_min).mp (lt_of_le_of_lt (hP_bounds (x_p t)).1 hVt_lt)
  nlinarith [norm_nonneg (x_p t), hxmax_pos]

/-- Saturation-order tracking error bound: for all `t ≥ t₀`,
`‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ + ρ * ‖e_Δ t₀‖` plus
`(2 * ρ * p_max * C_B / q_min) * sup_{τ ∈ [t₀, t]} ‖Δu(τ)‖`, showing
`‖e(t)‖ = O(sup_{τ ≤ t} ‖Δu(τ)‖)`. -/
theorem norm_trackingError_le_sup_satDiscrepancy {n_x n_u : ℕ}
    {A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {p_min p_max q_min C_B u_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max)
    (hq_min : 0 < q_min) (hC_B : 0 ≤ C_B) (hu_max : 0 ≤ u_max)
    (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {lam_hat : ℝ → Fin n_u → ℝ}
    (heΔ : ∀ t ≥ t₀, HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t) (satDiscrepancy u_max (u t))) t)
    (hlam_hat : ∀ t ≥ t₀, ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ C_B)
    {t : ℝ} (ht : t₀ ≤ t) (hu_cont : ContinuousOn u (Icc t₀ t)) :
    ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +
      msacRho p_min p_max * ‖e_Δ t₀‖ +
      (2 * msacRho p_min p_max * p_max * C_B / q_min) *
        sSup ((fun τ ↦ ‖satDiscrepancy u_max (u τ)‖) '' Icc t₀ t) := by
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min hp_max; let rho := msacRho p_min p_max
  let du : ℝ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ satDiscrepancy u_max (u s)
  have hdu_cont : ContinuousOn (fun s ↦ ‖du s‖) (Icc t₀ t) := by
    have hball_cont : Continuous (ballSat (n_u := n_u) u_max) := Metric.continuous_iff.mpr
      fun v ε hε ↦ ⟨ε, hε, fun w hw ↦ (norm_ballSat_sub_ballSat_le hu_max w v).trans_lt hw⟩
    exact ((hball_cont.comp_continuousOn hu_cont).sub hu_cont).norm
  let S_du := (fun τ ↦ ‖du τ‖) '' Icc t₀ t; let M_du := sSup S_du
  have hS_bdd : BddAbove S_du := (isCompact_Icc.image_of_continuousOn hdu_cont).bddAbove
  have hM_du_ge : ∀ s ∈ Icc t₀ t, ‖du s‖ ≤ M_du := fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩
  have hM_du_nn : 0 ≤ M_du := (norm_nonneg (du t₀)).trans (hM_du_ge t₀ ⟨le_refl t₀, ht⟩)
  let V : ℝ → ℝ := fun s ↦ Optimization.weightedNormSq P (e_Δ s)
  let α := q_min / (2 * p_max); let B0 := 4 * p_max ^ 3 * C_B ^ 2 * M_du ^ 2 / q_min ^ 2
  have hVt_le : V t ≤ p_max * ‖e_Δ t₀‖ ^ 2 + B0 := by
    have hexp := exp_affine_bound_Icc ht (by positivity : 0 < α)
      (Optimization.weightedNormSq_nonneg hLyap.2.1.posSemidef (e_Δ t₀)) (by positivity : 0 ≤ B0)
      (fun s hs ↦ (hasDerivAt_const_weightedNormSq hLyap.1 (heΔ s hs.1)).congr_deriv (by
        rw [auxErrorRHS_def, inner_add_right, mul_add,
          two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 (e_Δ s)]))
      (fun s hs ↦ by
        have hVs_nn := Optimization.weightedNormSq_nonneg hLyap.2.1.posSemidef (e_Δ s)
        have h1 := inner_P_le_sqrt_mul hLyap.1 hLyap.2.1.posSemidef hp_max_pos.le
          (fun w ↦ (hP_bounds w).2) (e_Δ s)
          ((effInputMatrix B_p (lam_hat s)).toEuclideanLin (du s))
        have h2 := (norm_toEuclideanLin_le (effInputMatrix B_p (lam_hat s)) (du s)).trans
          (mul_le_mul (hlam_hat s hs.1.le) (hM_du_ge s (Ioo_subset_Icc_self hs))
            (norm_nonneg _) hC_B)
        have hinner := mul_le_mul_of_nonneg_left h2
          (by positivity : 0 ≤ Real.sqrt (V s) * Real.sqrt p_max)
        have hsq : 0 ≤ α * (Real.sqrt (V s) - Real.sqrt p_max * (C_B * M_du) / α) ^ 2 := by
          positivity
        have hB0_eq : α * (Real.sqrt p_max * (C_B * M_du) / α) ^ 2 = α * B0 := by
          rw [div_pow, mul_pow, Real.sq_sqrt hp_max_pos.le]
          dsimp [α, B0]; field_simp [hq_min.ne', hp_max_pos.ne']; ring
        have hv_sq : α * Real.sqrt (V s) ^ 2 = α * V s := by rw [Real.sq_sqrt hVs_nn]
        have hmid : α * (2 * Real.sqrt (V s) * (Real.sqrt p_max * (C_B * M_du) / α)) =
            2 * (Real.sqrt (V s) * Real.sqrt p_max * (C_B * M_du)) := by
          field_simp [(by positivity : α ≠ 0)]
        have hQ1 := hQ_lower (e_Δ s); have hQ2 := (hP_bounds (e_Δ s)).2
        have hQ3 : 2 * α * V s ≤ q_min * ‖e_Δ s‖ ^ 2 := by
          dsimp [α]; have : 2 * (q_min / (2 * p_max)) * V s = q_min * V s / p_max := by ring
          rw [this, div_le_iff₀ hp_max_pos]; nlinarith
        nlinarith)
    linarith [(hP_bounds (e_Δ t₀)).2]
  let T1 := rho * ‖e_Δ t₀‖; let T2 := (2 * rho * p_max * C_B / q_min) * M_du
  have hT1_nn : 0 ≤ T1 := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hT2_nn : 0 ≤ T2 := by dsimp [T2, rho, msacRho]; positivity
  have heΔ_bound : ‖e_Δ t‖ ≤ T1 + T2 := by
    have hdiv := (le_div_iff₀' hp_min).mpr ((hP_bounds (e_Δ t)).1.trans hVt_le)
    have hrho_sq : rho ^ 2 = p_max / p_min := Real.sq_sqrt (div_nonneg hp_max_pos.le hp_min.le)
    have hsum_sq : (p_max * ‖e_Δ t₀‖ ^ 2 + B0) / p_min = T1 ^ 2 + T2 ^ 2 := by
      dsimp [T1, T2, B0]; rw [mul_pow, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, hrho_sq]
      field_simp [hp_min.ne', hq_min.ne']; ring
    nlinarith [norm_nonneg (e_Δ t), mul_nonneg hT1_nn hT2_nn]
  have htri : ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ + ‖e_Δ t‖ := by
    simpa [sub_add_cancel] using norm_add_le ((x_p t - x_m t) - e_Δ t) (e_Δ t)
  linarith [htri, heΔ_bound]

/-- Saturation-order tracking error bound preserving exponential decay of the initial auxiliary
error: for all `t ≥ t₀`,
`‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +`
`ρ * ‖e_Δ t₀‖ * exp (-(q_min / (2 * p_max)) * (t - t₀))` plus
`(2 * ρ * p_max * C_B / q_min) * sup_{τ ∈ [t₀, t]} ‖Δu(τ)‖`. -/
theorem norm_trackingError_le_exp_add_sup_satDiscrepancy {n_x n_u : ℕ}
    {A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {p_min p_max q_min C_B u_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max)
    (hq_min : 0 < q_min) (hC_B : 0 ≤ C_B) (hu_max : 0 ≤ u_max)
    (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {u : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {lam_hat : ℝ → Fin n_u → ℝ}
    (heΔ : ∀ t ≥ t₀, HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t) (satDiscrepancy u_max (u t))) t)
    (hlam_hat : ∀ t ≥ t₀, ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ C_B)
    {t : ℝ} (ht : t₀ ≤ t) (hu_cont : ContinuousOn u (Icc t₀ t)) :
    ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +
      msacRho p_min p_max * ‖e_Δ t₀‖ * Real.exp (-(q_min / (2 * p_max)) * (t - t₀)) +
      (2 * msacRho p_min p_max * p_max * C_B / q_min) *
        sSup ((fun τ ↦ ‖satDiscrepancy u_max (u τ)‖) '' Icc t₀ t) := by
  have hp_max_pos : 0 < p_max := lt_of_lt_of_le hp_min hp_max; let rho := msacRho p_min p_max
  let du : ℝ → EuclideanSpace ℝ (Fin n_u) := fun s ↦ satDiscrepancy u_max (u s)
  have hdu_cont : ContinuousOn (fun s ↦ ‖du s‖) (Icc t₀ t) := by
    have hball_cont : Continuous (ballSat (n_u := n_u) u_max) := Metric.continuous_iff.mpr
      fun v ε hε ↦ ⟨ε, hε, fun w hw ↦ (norm_ballSat_sub_ballSat_le hu_max w v).trans_lt hw⟩
    exact ((hball_cont.comp_continuousOn hu_cont).sub hu_cont).norm
  let S_du := (fun τ ↦ ‖du τ‖) '' Icc t₀ t; let M_du := sSup S_du
  have hS_bdd : BddAbove S_du := (isCompact_Icc.image_of_continuousOn hdu_cont).bddAbove
  have hM_du_ge : ∀ s ∈ Icc t₀ t, ‖du s‖ ≤ M_du := fun s hs ↦ le_csSup hS_bdd ⟨s, hs, rfl⟩
  have hM_du_nn : 0 ≤ M_du := (norm_nonneg (du t₀)).trans (hM_du_ge t₀ ⟨le_refl t₀, ht⟩)
  let V : ℝ → ℝ := fun s ↦ Optimization.weightedNormSq P (e_Δ s)
  let r := q_min / (2 * p_max); let K := 2 * p_max * Real.sqrt p_max * C_B * M_du / q_min
  have hV_sqrt := exp_sqrt_bound_Icc ht (by positivity : 0 < r) (by positivity : 0 ≤ K)
    (fun s _ ↦ Optimization.weightedNormSq_nonneg hLyap.2.1.posSemidef (e_Δ s))
    (fun s hs ↦ (hasDerivAt_const_weightedNormSq hLyap.1 (heΔ s hs.1)).congr_deriv (by
      rw [auxErrorRHS_def, inner_add_right, mul_add,
        two_inner_P_A_eq_neg_Q hLyap.1 hLyap.2.2.2.2 (e_Δ s)]))
    (fun s hs ↦ by
      have h1 := inner_P_le_sqrt_mul hLyap.1 hLyap.2.1.posSemidef hp_max_pos.le
        (fun w ↦ (hP_bounds w).2) (e_Δ s)
        ((effInputMatrix B_p (lam_hat s)).toEuclideanLin (du s))
      have h2 := (norm_toEuclideanLin_le (effInputMatrix B_p (lam_hat s)) (du s)).trans
        (mul_le_mul (hlam_hat s hs.1.le) (hM_du_ge s (Ioo_subset_Icc_self hs))
          (norm_nonneg _) hC_B)
      have hinner := mul_le_mul_of_nonneg_left h2
        (by positivity : 0 ≤ Real.sqrt (V s) * Real.sqrt p_max)
      have hQ1 := hQ_lower (e_Δ s); have hQ2 := (hP_bounds (e_Δ s)).2
      have hQ3 : 2 * r * V s ≤ q_min * ‖e_Δ s‖ ^ 2 := by
        dsimp [r]
        have : 2 * (q_min / (2 * p_max)) * V s = q_min * V s / p_max := by ring
        rw [this, div_le_iff₀ hp_max_pos]; nlinarith
      have hK_eq : 2 * r * K * Real.sqrt (V s) =
          2 * (Real.sqrt (V s) * Real.sqrt p_max * (C_B * M_du)) := by
        dsimp [r, K]; field_simp [hq_min.ne', hp_max_pos.ne']
      linarith)
  have hsq_pmin : 0 < Real.sqrt p_min := Real.sqrt_pos.mpr hp_min
  have he_t : Real.sqrt p_min * ‖e_Δ t‖ ≤ Real.sqrt (V t) := by
    have hsq : (Real.sqrt p_min * ‖e_Δ t‖) ^ 2 ≤ V t := by
      rw [mul_pow, Real.sq_sqrt hp_min.le]; exact (hP_bounds (e_Δ t)).1
    nlinarith [Real.sqrt_nonneg (V t), hsq_pmin, norm_nonneg (e_Δ t),
      Real.sq_sqrt (Optimization.weightedNormSq_nonneg hLyap.2.1.posSemidef (e_Δ t))]
  have he_t0 : Real.sqrt (V t₀) ≤ Real.sqrt p_max * ‖e_Δ t₀‖ := by
    have hsq : V t₀ ≤ (Real.sqrt p_max * ‖e_Δ t₀‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hp_max_pos.le]; exact (hP_bounds (e_Δ t₀)).2
    exact Real.sqrt_le_iff.mpr ⟨mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _), hsq⟩
  have hcomb : Real.sqrt p_min * ‖e_Δ t‖ ≤
      Real.sqrt p_max * ‖e_Δ t₀‖ * Real.exp (-r * (t - t₀)) + K := by
    have hmul := mul_le_mul_of_nonneg_right he_t0 (Real.exp_nonneg (-r * (t - t₀)))
    linarith [he_t, hV_sqrt]
  have heΔ_bound : ‖e_Δ t‖ ≤
      rho * ‖e_Δ t₀‖ * Real.exp (-(q_min / (2 * p_max)) * (t - t₀)) +
        (2 * rho * p_max * C_B / q_min) * M_du := by
    have hdiv := (le_div_iff₀' hsq_pmin).mpr hcomb
    have hrho_eq : Real.sqrt p_max / Real.sqrt p_min = rho := by
      rw [show rho = Real.sqrt (p_max / p_min) from rfl, Real.sqrt_div hp_max_pos.le]
    have hK_div : K / Real.sqrt p_min = (2 * rho * p_max * C_B / q_min) * M_du := by
      dsimp [K]
      rw [show (2 * p_max * Real.sqrt p_max * C_B * M_du / q_min) / Real.sqrt p_min =
          (2 * (Real.sqrt p_max / Real.sqrt p_min) * p_max * C_B / q_min) * M_du by ring,
        hrho_eq]
    have hrhs_eq :
        (Real.sqrt p_max * ‖e_Δ t₀‖ * Real.exp (-r * (t - t₀)) + K) / Real.sqrt p_min =
          rho * ‖e_Δ t₀‖ * Real.exp (-(q_min / (2 * p_max)) * (t - t₀)) +
            (2 * rho * p_max * C_B / q_min) * M_du := by
      rw [add_div, ← hK_div, show Real.sqrt p_max * ‖e_Δ t₀‖ * Real.exp (-r * (t - t₀)) /
        Real.sqrt p_min = (Real.sqrt p_max / Real.sqrt p_min) * ‖e_Δ t₀‖ *
        Real.exp (-r * (t - t₀)) by ring, hrho_eq]
    exact hdiv.trans_eq hrhs_eq
  have htri : ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ + ‖e_Δ t‖ := by
    simpa [sub_add_cancel] using norm_add_le ((x_p t - x_m t) - e_Δ t) (e_Δ t)
  linarith [htri, heΔ_bound]

/-- Unified MSAC closed-loop stability theorem: if
`‖x_p t₀‖ < x_max / ρ`, `V(t₀) ≤ (min(λ_min, 1) / (2γ)) K_max²`, and `K_max < \bar{K}_{max}`,
then for every `t ≥ t₀`, `‖x_p t‖ < x_max` and the tracking error `‖x_p t - x_m t‖` is bounded on
the order of `sup_{τ ∈ [t₀, t]} ‖Δu(τ)‖`, for both stable (`2 P_B ‖K_x‖ < q_min`) and unstable
(`q_min < 2 P_B ‖K_x‖`) plants. -/
theorem msac_stability {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {p_min p_max q_min lam_min lam_max γ β μ u_max r_max K_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hu_max : 0 ≤ u_max) (hr_max : 0 ≤ r_max) (hK_max : 0 < K_max)
    (hμ : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (hKmax_lt : K_max < msacKBarMax q_min (msacPB P B_p lam) ‖matCLM K_x‖ ‖matCLM K_r‖
      (msacRho p_min p_max) (msacA0 u_max ‖matCLM K_x‖ K_max) r_max u_max)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hx0 : ‖x_p t₀‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max) / msacRho p_min p_max)
    (hV0 : msacLyapunov P γ lam ((x_p t₀ - x_m t₀) - e_Δ t₀) (Ξ_a t₀)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀)) ≤
      (min lam_min 1 / (2 * γ)) * K_max ^ 2)
    (hxp : ∀ t ≥ t₀, HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hxm : ∀ t ≥ t₀, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t)
    (heΔ : ∀ t ≥ t₀, HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
        (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    (hr : ∀ t ≥ t₀, ‖r t‖ ≤ r_max) (hr_cont : ContinuousOn r (Ici t₀)) :
    (∀ t ≥ t₀, ‖x_p t‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
        (msacA0 u_max ‖matCLM K_x‖ K_max)) ∧
      ∀ t ≥ t₀, ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +
        msacRho p_min p_max * ‖e_Δ t₀‖ +
        (2 * msacRho p_min p_max * p_max * (‖matCLM B_p‖ * (lam_max + K_max)) / q_min) *
          sSup ((fun τ ↦ ‖satDiscrepancy u_max
            (msacControl (K_x_hat τ) (K_r_hat τ) (x_p τ) (r τ))‖) '' Icc t₀ t) := by
  have he_u : ∀ t ≥ t₀, HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t :=
    fun t ht ↦ hasDerivAt_augError hMatch (hxp t ht) (hxm t ht) (heΔ t ht)
  have hgain : ∀ t ≥ t₀, ‖matCLM (K_x_hat t - K_x)‖ ≤ K_max ∧ ‖matCLM (K_r_hat t - K_r)‖ ≤ K_max ∧
      ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ ‖matCLM B_p‖ * (lam_max + K_max) :=
    fun t ht ↦ norm_gainErr_le_of_initial_lyapunov hLyap hq_min hlam_min hlam_bounds hγ hβ
      hK_max.le hμ hQ_lower he_u hHOT hV0 ht
  have hCB_nn := matCLM_B_mul_nonneg B_p hlam_min hlam_bounds hK_max.le
  have hxp_cont : ContinuousOn x_p (Ici t₀) :=
    fun s hs ↦ (hxp s hs).continuousAt.continuousWithinAt
  have hu_cont := continuousOn_msacControl_of_HOT hxp_cont hr_cont hHOT
  refine ⟨fun t ht ↦ norm_state_lt_xMax hLyap hMatch hp_min hp_max hq_min hu_max hr_max hK_max
      hP_bounds hQ_lower hKmax_lt hx0 hxp hr (fun s hs ↦ (hgain s hs).1)
      (fun s hs ↦ (hgain s hs).2.1) ht,
    fun t ht ↦ norm_trackingError_le_sup_satDiscrepancy hLyap hp_min hp_max hq_min hCB_nn hu_max
      hP_bounds hQ_lower heΔ (fun s hs ↦ (hgain s hs).2.2) ht (hu_cont.mono Icc_subset_Ici_self)⟩

/-- Combined Theorem 2 stability and Barbalat asymptotic convergence:
under the hypotheses of `msac_stability`, the closed-loop trajectory satisfies uniform state
boundedness `‖x_p t‖ < x_max`, the exponential-decay saturation-order tracking bound of
`norm_trackingError_le_exp_add_sup_satDiscrepancy`, and Barbalat convergence `‖e_u t‖ → 0` and
`frobNormSq (Θ̂_a t - Ξ_a t) → 0` as `t → +∞` (since `x_p`, `r`, `K̂_x`, `K̂_r`, and hence the
saturated control discrepancy `Δu` and augmented regressor `Φ_a` are automatically continuous and
uniformly bounded on `[t₀, ∞)`). -/
theorem msac_stability_with_barbalat {n_x n_u : ℕ}
    {A_p A_m : Matrix (Fin n_x) (Fin n_x) ℝ} {B_p B_m : Matrix (Fin n_x) (Fin n_u) ℝ}
    {P Q : Matrix (Fin n_x) (Fin n_x) ℝ} {lam : Fin n_u → ℝ}
    {K_x : Matrix (Fin n_u) (Fin n_x) ℝ} {K_r : Matrix (Fin n_u) (Fin n_u) ℝ}
    {p_min p_max q_min lam_min lam_max γ β μ u_max r_max K_max t₀ : ℝ}
    (hLyap : IsHurwitzLyapunov A_m P Q) (hMatch : IsPlantMatched A_p B_p lam A_m B_m K_x K_r)
    (hp_min : 0 < p_min) (hp_max : p_min ≤ p_max) (hq_min : 0 < q_min) (hlam_min : 0 < lam_min)
    (hlam_bounds : ∀ i, lam_min ≤ lam i ∧ lam i ≤ lam_max) (hγ : 0 < γ) (hβ : 0 < β)
    (hu_max : 0 ≤ u_max) (hr_max : 0 ≤ r_max) (hK_max : 0 < K_max)
    (hμ : 4 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ)
    (hP_bounds : ∀ v, p_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq P v ∧
      Optimization.weightedNormSq P v ≤ p_max * ‖v‖ ^ 2)
    (hQ_lower : ∀ v, q_min * ‖v‖ ^ 2 ≤ Optimization.weightedNormSq Q v)
    (hKmax_lt : K_max < msacKBarMax q_min (msacPB P B_p lam) ‖matCLM K_x‖ ‖matCLM K_r‖
      (msacRho p_min p_max) (msacA0 u_max ‖matCLM K_x‖ K_max) r_max u_max)
    {x_p x_m e_Δ : ℝ → EuclideanSpace ℝ (Fin n_x)} {r : ℝ → EuclideanSpace ℝ (Fin n_u)}
    {K_x_hat : ℝ → Matrix (Fin n_u) (Fin n_x) ℝ} {K_r_hat : ℝ → Matrix (Fin n_u) (Fin n_u) ℝ}
    {lam_hat : ℝ → Fin n_u → ℝ} {Ξ_a : ℝ → Matrix (Fin n_u) (Fin (n_x + 2 * n_u)) ℝ}
    (hx0 : ‖x_p t₀‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
      (msacA0 u_max ‖matCLM K_x‖ K_max) / msacRho p_min p_max)
    (hV0 : msacLyapunov P γ lam ((x_p t₀ - x_m t₀) - e_Δ t₀) (Ξ_a t₀)
        (augParamTrue K_x K_r lam) (augParamEst (K_x_hat t₀) (K_r_hat t₀) (lam_hat t₀)) ≤
      (min lam_min 1 / (2 * γ)) * K_max ^ 2)
    (hxp : ∀ t ≥ t₀, HasDerivAt x_p
      (plantRHS A_p B_p lam u_max (x_p t) (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))) t)
    (hxm : ∀ t ≥ t₀, HasDerivAt x_m (refSystemRHS A_m B_m (x_m t) (r t)) t)
    (heΔ : ∀ t ≥ t₀, HasDerivAt e_Δ
      (auxErrorRHS A_m B_p (lam_hat t) (e_Δ t)
        (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))) t)
    (hHOT : IsMSACHOTSol B_p P γ β μ t₀ (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (fun s ↦ augRegressor (x_p s) (r s)
        (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s))))
      Ξ_a (fun s ↦ augParamEst (K_x_hat s) (K_r_hat s) (lam_hat s)))
    (hr : ∀ t ≥ t₀, ‖r t‖ ≤ r_max) (hr_cont : ContinuousOn r (Ici t₀)) :
    (∀ t ≥ t₀, ‖x_p t‖ < msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
        (msacA0 u_max ‖matCLM K_x‖ K_max)) ∧
      (∀ t ≥ t₀, ‖x_p t - x_m t‖ ≤ ‖(x_p t - x_m t) - e_Δ t‖ +
        msacRho p_min p_max * ‖e_Δ t₀‖ * Real.exp (-(q_min / (2 * p_max)) * (t - t₀)) +
        (2 * msacRho p_min p_max * p_max * (‖matCLM B_p‖ * (lam_max + K_max)) / q_min) *
          sSup ((fun τ ↦ ‖satDiscrepancy u_max
            (msacControl (K_x_hat τ) (K_r_hat τ) (x_p τ) (r τ))‖) '' Icc t₀ t)) ∧
      Tendsto (fun t ↦ ‖(x_p t - x_m t) - e_Δ t‖) atTop (𝓝 0) ∧
      Tendsto (fun t ↦
        frobNormSq (augParamEst (K_x_hat t) (K_r_hat t) (lam_hat t) - Ξ_a t)) atTop (𝓝 0) := by
  have hμ2 : 2 * γ * max lam_max 1 * ‖matCLM (B_pᵀ * P)‖ ^ 2 / (β * q_min) ≤ μ := by
    have hw_max_nn : 0 ≤ max lam_max 1 := zero_le_one.trans (le_max_right _ _)
    exact le_trans (by gcongr; norm_num) hμ
  have he_u : ∀ t ≥ t₀, HasDerivAt (fun s ↦ (x_p s - x_m s) - e_Δ s)
      (A_m.toEuclideanLin ((x_p t - x_m t) - e_Δ t) +
        B_p.toEuclideanLin
          ((Matrix.diagonal lam * (K_x_hat t - K_x)).toEuclideanLin (x_p t) +
            (Matrix.diagonal lam * (K_r_hat t - K_r)).toEuclideanLin (r t) -
            (Matrix.diagonal (lam_hat t - lam)).toEuclideanLin
              (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t))))) t :=
    fun t ht ↦ hasDerivAt_augError hMatch (hxp t ht) (hxm t ht) (heΔ t ht)
  have hgain : ∀ t ≥ t₀, ‖matCLM (K_x_hat t - K_x)‖ ≤ K_max ∧ ‖matCLM (K_r_hat t - K_r)‖ ≤ K_max ∧
      ‖matCLM (effInputMatrix B_p (lam_hat t))‖ ≤ ‖matCLM B_p‖ * (lam_max + K_max) :=
    fun t ht ↦ norm_gainErr_le_of_initial_lyapunov hLyap hq_min hlam_min hlam_bounds hγ hβ
      hK_max.le hμ2 hQ_lower he_u hHOT hV0 ht
  have hCB_nn := matCLM_B_mul_nonneg B_p hlam_min hlam_bounds hK_max.le
  have hxp_cont : ContinuousOn x_p (Ici t₀) :=
    fun s hs ↦ (hxp s hs).continuousAt.continuousWithinAt
  have hu_cont := continuousOn_msacControl_of_HOT hxp_cont hr_cont hHOT
  let x_max := msacXMax q_min (msacPB P B_p lam) ‖matCLM K_x‖
    (msacA0 u_max ‖matCLM K_x‖ K_max)
  have hstate : ∀ t ≥ t₀, ‖x_p t‖ < x_max := fun t ht ↦
    norm_state_lt_xMax hLyap hMatch hp_min hp_max hq_min hu_max hr_max hK_max
      hP_bounds hQ_lower hKmax_lt hx0 hxp hr (fun s hs ↦ (hgain s hs).1)
      (fun s hs ↦ (hgain s hs).2.1) ht
  have hx_max_nn : 0 ≤ x_max := ((norm_nonneg (x_p t₀)).trans_lt (hstate t₀ le_rfl)).le
  let M_u : ℝ := (‖matCLM K_x‖ + K_max) * x_max + (‖matCLM K_r‖ + K_max) * r_max
  let M_φ : ℝ := x_max + r_max + (u_max + M_u)
  have hM_φ_nn : 0 ≤ M_φ := by
    have hkx : 0 ≤ ‖matCLM K_x‖ := norm_nonneg _
    have hkr : 0 ≤ ‖matCLM K_r‖ := norm_nonneg _
    positivity
  have hPhi_cont : ContinuousOn (fun s ↦ augRegressor (x_p s) (r s)
      (satDiscrepancy u_max (msacControl (K_x_hat s) (K_r_hat s) (x_p s) (r s)))) (Ici t₀) :=
    continuousOn_msac_augRegressor hu_max hxp_cont hr_cont hu_cont
  have hPhi_bound : ∀ t ≥ t₀, ‖augRegressor (x_p t) (r t)
      (satDiscrepancy u_max (msacControl (K_x_hat t) (K_r_hat t) (x_p t) (r t)))‖ ≤ M_φ :=
    fun t ht ↦ msac_augRegressor_bound hu_max hx_max_nn hr_max hK_max.le
      (hgain t ht).1 (hgain t ht).2.1 (hstate t ht).le (hr t ht)
  obtain ⟨hlim_eu, hlim_diff⟩ := tendsto_augError_and_hotDiff_zero hLyap hp_min hq_min hlam_min
    hlam_bounds hγ hβ hM_φ_nn hμ (fun v ↦ (hP_bounds v).1) hQ_lower he_u hHOT hPhi_cont hPhi_bound
  refine ⟨hstate,
    fun t ht ↦ norm_trackingError_le_exp_add_sup_satDiscrepancy hLyap hp_min hp_max hq_min hCB_nn
      hu_max hP_bounds hQ_lower heΔ (fun s hs ↦ (hgain s hs).2.2) ht
      (hu_cont.mono Icc_subset_Ici_self),
    hlim_eu, ?_⟩
  exact hlim_diff.congr fun t ↦ (frobNormSq_def _).symm

end Papers.arxiv_2303_06221
