module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Wu, "Simple blow-up solutions of
   singular Liouville equations", arXiv:2305.07264v1, https://arxiv.org/abs/2305.07264v1, DOI:
   https://doi.org/10.1090/proc/16639. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2305_07264.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convolution
import Papers.arxiv_2305_07264.BubbleModeZeroODE
import Papers.arxiv_2305_07264.ModeLBounds
import Papers.arxiv_2305_07264.NonQuantizedApprox
import Papers.arxiv_2305_07264.NonQuantizedFixedPoint
import Papers.arxiv_2305_07264.NonQuantizedHolder
import Papers.arxiv_2305_07264.PlanarPoissonRegularity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Non-Quantized Simple Blow-Up Solutions and Theorem 1.1

Asymptotic construction of simple blow-up solutions $u_k$ in the non-quantized regime $\alpha > -1$,
$\alpha \notin \mathbb{N}$ via the rescaled system `\eqref{euq-v-k}`, compact convergence
$v_k \to U_\alpha$ in $C^0_{\mathrm{loc}}(\mathbb{C})$ and $C^\beta_{\mathrm{loc}}(\mathbb{C})$
for every $\beta \in (0, 1)$, boundary oscillation control for the harmonic eliminator $\psi_k$,
and `theorem_1_1` (`\label{main-thm}`), proved under standard Lean axioms.

## Main declarations

* `exists_nonQuantized_blowUp_with_convergence`: full non-quantized construction including the
  rescaled system `\eqref{euq-v-k}`, uniform boundary oscillation decay, compact convergence in
  $C^\beta_{\mathrm{loc}}(\mathbb{C})$ for every $\beta \in (0, 1)$, and non-vanishing gradient and
  Laplacian estimates `\eqref{h-assum-2}`.
* `theorem_1_1`: Theorem 1.1 (`\label{main-thm}`) of `arXiv:2305.07264`.

## Source correspondence

`main.tex` (`arXiv:2305.07264`) §§1–2: Theorem 1.1
(`\label{main-thm}`), `\label{h-assum-2}`, `\label{euq-v-k}`, and the non-quantized construction.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07264

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology TopologicalSpace
open scoped ContDiff Convolution Distributions Gradient NNReal Topology

/-! ### Part 1: Non-Quantized Rescaled Sequence and Convergence -/

private lemma eventually_holderOnWith_rescaled {α K_c C_d B_unif γ_unif : ℝ}
    {ε : ℕ → ℝ} {d v : ℕ → ℂ → ℝ} (hα : -1 < α) (hKc : 0 ≤ K_c) (hCd : 0 ≤ C_d)
    (hBunif : 0 ≤ B_unif) (hγunif0 : 0 < γ_unif)
    (hε_pos : ∀ k : ℕ, 0 < ε k) (hε_half : ∀ k : ℕ, ε k ≤ 1 / 2)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (h_clin : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹, |nqCorr α (ε k) y| ≤ K_c * ε k * ‖y‖)
    (hd_bd : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹, |d k y| ≤ C_d * (ε k) ^ 3 * solWeight α ‖y‖)
    (hv_eq : ∀ k : ℕ, ∀ y : ℂ, v k y = standardBubble α y + nqCorr α (ε k) y + d k y)
    (hv_cont : ∀ k : ℕ, ContinuousOn (v k) (closedBall 0 (ε k)⁻¹))
    (hv_int : ∀ k : ℕ, IntegrableOn
      (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y))
      (ball 0 (ε k)⁻¹))
    (hv_dist : ∀ k : ℕ, ∀ φ : 𝓓(openBall (0 : ℂ) (ε k)⁻¹, ℝ),
      (∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v k y) +
        (∫ y : ℂ, ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y) *
          (φ : ℂ → ℝ) y) = 0)
    (hv_unif_bd : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹,
      |v k y - standardBubble α y| ≤ B_unif * (ε k) ^ γ_unif)
    (hv_le1 : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ 1)
    {β : ℝ≥0} (hβ0 : 0 < β) (hβ1 : β < 1) {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, HolderOnWith δ.toNNReal β (fun y ↦ v k y - standardBubble α y) K := by
  obtain ⟨R_k, hKR⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R_k 1; have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let s : ℝ := min 0 (2 * α + 1)
  have hs1 : -1 < s := lt_min (by norm_num) (by linarith)
  have hs0 : s ≤ 0 := min_le_left _ _
  obtain ⟨C_sup, hCsup, C_hol, hChol, hpot⟩ :=
    planarNewtonianKernel_convolution_holder_of_rpow_bound (r := 4 * R) (R := 3 * R)
      (by positivity) (by positivity) hs1 hs0 hβ0 hβ1
  obtain ⟨χ, hχ_smooth, hχ_range, hχ_one, _, hχ_tsupp⟩ :=
    (isCompact_closedBall (0 : ℂ) (3 * R)).exists_contDiff_cutoff
      (isOpen_ball : IsOpen (ball (0 : ℂ) (4 * R))) (closedBall_subset_ball (by linarith))
  have hχ_one_on : ∀ y ∈ closedBall (0 : ℂ) (3 * R), χ y = 1 := fun y hy ↦
    interior_subset (hχ_one hy)
  have hχ_supp : Function.support χ ⊆ closedBall (0 : ℂ) (4 * R) := fun y hy ↦
    ball_subset_closedBall (hχ_tsupp (subset_tsupport _ hy))
  have hχ_bd : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y ↦ hχ_range (mem_range_self y)
  let e_s : ℝ := max 0 (1 - 2 * α)
  let S_w : ℝ := (1 + 4 * R) ^ e_s * (Real.log (2 + 4 * R)) ^ 2
  have hSw_nn : 0 ≤ S_w :=
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (sq_nonneg _)
  let C_w : ℝ := K_c + C_d * S_w
  have hCw_nn : 0 ≤ C_w := add_nonneg hKc (mul_nonneg hCd hSw_nn)
  let C_h : ℝ := (1 + α) ^ 2 * (1 + 4 * R)
  have hCh_nn : 0 ≤ C_h := mul_nonneg (sq_nonneg _) (by linarith)
  let C_F0 : ℝ := 16 * (1 + α) ^ 2 * C_w + 3 * C_h
  have hCF0_nn : 0 ≤ C_F0 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCw_nn)
      (mul_nonneg (by norm_num) hCh_nn)
  let C_F : ℝ := C_F0 * max 1 ((4 * R) ^ (2 * α + 1))
  have hCF_nn : 0 ≤ C_F := mul_nonneg hCF0_nn (le_trans zero_le_one (le_max_left _ _))
  let w : ℕ → ℂ → ℝ := fun k y ↦ v k y - standardBubble α y
  let F : ℕ → ℂ → ℝ := fun k y ↦ ‖y‖ ^ (2 * α) *
    (8 * (1 + α) ^ 2 * Real.exp (standardBubble α y) -
      nonQuantizedCoeff α (ε k • y) * Real.exp (v k y))
  let g : ℕ → ℂ → ℝ := fun k y ↦ χ y * F k y
  let P : ℕ → ℂ → ℝ := fun k ↦ TauCeti.planarNewtonianKernel ⋆ (g k)
  let H : ℕ → ℂ → ℝ := fun k y ↦ w k y + P k y
  let C_w_hol : ℝ := (2 / R + 2) * B_unif
  let C_e_hol : ℝ := ((2 / R + 2) * C_sup + C_hol) * C_F
  have hε_big : ∀ᶠ k in atTop, 4 * R < (ε k)⁻¹ ∧
      C_w_hol * (ε k) ^ γ_unif + C_e_hol * ε k < δ := by
    have h1 : ∀ᶠ k in atTop, ε k < (4 * R)⁻¹ :=
      hε_lim.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos (by norm_num) hR)))
    have hpow_unif : Tendsto (fun k ↦ (ε k) ^ γ_unif) atTop (𝓝 0) :=
      ((Real.continuous_rpow_const hγunif0.le).tendsto 0).comp hε_lim |>.trans_eq
        (by simp [Real.zero_rpow hγunif0.ne'])
    have hlim_tot : Tendsto (fun k ↦ C_w_hol * (ε k) ^ γ_unif + C_e_hol * ε k) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hpow_unif).add (tendsto_const_nhds.mul hε_lim)
    filter_upwards [h1, hlim_tot.eventually (gt_mem_nhds hδ)] with k hk1 hk2
    exact ⟨(lt_inv_comm₀ (hε_pos k) (mul_pos (by norm_num) hR)).mp hk1, hk2⟩
  filter_upwards [hε_big] with k ⟨hk_R, hk_δ⟩
  have hcb_sub : closedBall (0 : ℂ) (4 * R) ⊆ closedBall (0 : ℂ) (ε k)⁻¹ :=
    closedBall_subset_closedBall hk_R.le
  have hw_bd_cb : ∀ y ∈ closedBall (0 : ℂ) (4 * R), |w k y| ≤ C_w * ε k * ‖y‖ := fun y hy ↦ by
    have hy_eb : y ∈ closedBall (0 : ℂ) (ε k)⁻¹ := hcb_sub hy
    have hc := h_clin k y hy_eb
    have hsol_le : solWeight α ‖y‖ ≤ S_w * ‖y‖ := by
      rw [solWeight_def]
      have h1r_ge : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
      have hny : ‖y‖ ≤ 4 * R := mem_closedBall_zero_iff.mp hy
      have hpow_le : (1 + ‖y‖) ^ (e_s - 1) ≤ (1 + 4 * R) ^ e_s := by
        rw [sub_eq_add_neg, Real.rpow_add (by linarith)]
        exact (mul_le_of_le_one_right (Real.rpow_nonneg (by linarith) _)
          (Real.rpow_le_one_of_one_le_of_nonpos h1r_ge (by norm_num))).trans
          (Real.rpow_le_rpow (by linarith) (by linarith) (le_max_left _ _))
      have hlog_le : (Real.log (2 + ‖y‖)) ^ 2 ≤ (Real.log (2 + 4 * R)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith [norm_nonneg y]))
          (Real.log_le_log (by linarith [norm_nonneg y]) (by linarith)) 2
      have h1 := mul_le_mul hpow_le hlog_le (sq_nonneg _) (by positivity)
      calc ‖y‖ * (1 + ‖y‖) ^ (max 0 (1 - 2 * α) - 1) * (Real.log (2 + ‖y‖)) ^ 2
          = ‖y‖ * ((1 + ‖y‖) ^ (e_s - 1) * (Real.log (2 + ‖y‖)) ^ 2) := by
              dsimp only [e_s]; ring
        _ ≤ ‖y‖ * S_w := mul_le_mul_of_nonneg_left h1 (norm_nonneg y)
        _ = S_w * ‖y‖ := by ring
    have hd_le : |d k y| ≤ C_d * S_w * ε k * ‖y‖ := by
      have hε3_le : (ε k) ^ 3 ≤ ε k := by
        have hk1 : ε k ≤ 1 := (hε_half k).trans (by norm_num)
        nlinarith [sq_nonneg (ε k), hε_pos k]
      calc |d k y| ≤ C_d * (ε k) ^ 3 * solWeight α ‖y‖ := hd_bd k y hy_eb
        _ ≤ C_d * ε k * (S_w * ‖y‖) := mul_le_mul (mul_le_mul_of_nonneg_left hε3_le hCd)
            hsol_le (solWeight_nonneg (norm_nonneg y)) (mul_nonneg hCd (hε_pos k).le)
        _ = C_d * S_w * ε k * ‖y‖ := by ring
    have hw_eq : w k y = nqCorr α (ε k) y + d k y := by dsimp only [w]; rw [hv_eq k y]; ring
    rw [hw_eq]; exact (abs_add_le _ _).trans (by dsimp [C_w]; linarith)
  have hg_bd : ∀ y ∈ closedBall (0 : ℂ) (4 * R) \ {0},
      |g k y| ≤ (C_F * ε k) * ‖y‖ ^ s := fun y ⟨hy, hy0⟩ ↦ by
    have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_eb : y ∈ closedBall (0 : ℂ) (ε k)⁻¹ := hcb_sub hy
    have hw1 : |w k y| ≤ 1 := hv_le1 k y hy_eb
    have hexp_w : Real.exp (w k y) ≤ 3 := by
      linarith [(abs_le.mp (Real.abs_exp_sub_one_le hw1)).2, hw1]
    have hexp_1 : |1 - Real.exp (w k y)| ≤ 2 * |w k y| := by
      rw [abs_sub_comm]; exact Real.abs_exp_sub_one_le hw1
    have hh_diff : |nonQuantizedCoeff α (ε k • y) - 8 * (1 + α) ^ 2| ≤ C_h * ε k * ‖y‖ := by
      rw [nonQuantizedCoeff_smul, show (1 + α) ^ 2 * (8 + ε k * y.re + (ε k) ^ 2 * ‖y‖ ^ 2) -
        8 * (1 + α) ^ 2 = (1 + α) ^ 2 * (ε k * (y.re + ε k * ‖y‖ ^ 2)) by ring,
        abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (1 + α)), abs_of_pos (hε_pos k)]
      have hre : |y.re + ε k * ‖y‖ ^ 2| ≤ (1 + 4 * R) * ‖y‖ := by
        have h1 : ε k * ‖y‖ ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hy_eb) (hε_pos k).le
          rwa [mul_inv_cancel₀ (hε_pos k).ne'] at this
        have h2 : |ε k * ‖y‖ ^ 2| ≤ 4 * R * ‖y‖ := by
          rw [abs_of_nonneg (mul_nonneg (hε_pos k).le (sq_nonneg ‖y‖))]
          calc ε k * ‖y‖ ^ 2 = (ε k * ‖y‖) * ‖y‖ := by ring
            _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right h1 hny.le
            _ ≤ 4 * R * ‖y‖ := mul_le_mul_of_nonneg_right (by linarith [le_max_right R_k 1]) hny.le
        exact (abs_add_le _ _).trans (by linarith [Complex.abs_re_le_norm y])
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre (hε_pos k).le)
        (sq_nonneg (1 + α))).trans_eq (by dsimp [C_h]; ring)
    have hbr_eq : 8 * (1 + α) ^ 2 * Real.exp (standardBubble α y) -
        nonQuantizedCoeff α (ε k • y) * Real.exp (v k y) =
        Real.exp (standardBubble α y) * (8 * (1 + α) ^ 2 * (1 - Real.exp (w k y)) -
          (nonQuantizedCoeff α (ε k • y) - 8 * (1 + α) ^ 2) * Real.exp (w k y)) := by
      rw [show v k y = standardBubble α y + w k y by dsimp [w]; ring, Real.exp_add]; ring
    have hbr_le : |8 * (1 + α) ^ 2 * Real.exp (standardBubble α y) -
        nonQuantizedCoeff α (ε k • y) * Real.exp (v k y)| ≤ C_F0 * ε k * ‖y‖ := by
      rw [hbr_eq, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hU1 : Real.exp (standardBubble α y) ≤ 1 :=
        Real.exp_le_one_iff.mpr (standardBubble_nonpos α y)
      have h1 : |8 * (1 + α) ^ 2 * (1 - Real.exp (w k y))| ≤
          16 * (1 + α) ^ 2 * C_w * ε k * ‖y‖ := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))]
        refine (mul_le_mul_of_nonneg_left (hexp_1.trans (mul_le_mul_of_nonneg_left
          (hw_bd_cb y hy) two_pos.le)) (mul_nonneg (by norm_num) (sq_nonneg _))).trans_eq ?_
        ring
      have h2 : |(nonQuantizedCoeff α (ε k • y) - 8 * (1 + α) ^ 2) * Real.exp (w k y)| ≤
          3 * C_h * ε k * ‖y‖ := by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul hh_diff hexp_w (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg hCh_nn (hε_pos k).le) hny.le)).trans_eq (by ring)
      calc Real.exp (standardBubble α y) * |_|
          ≤ 1 * (16 * (1 + α) ^ 2 * C_w * ε k * ‖y‖ + 3 * C_h * ε k * ‖y‖) :=
            mul_le_mul hU1 (abs_sub _ _ |>.trans (add_le_add h1 h2)) (abs_nonneg _) zero_le_one
        _ = C_F0 * ε k * ‖y‖ := by dsimp [C_F0]; ring
    have hrpow_le : ‖y‖ ^ (2 * α + 1) ≤ max 1 ((4 * R) ^ (2 * α + 1)) * ‖y‖ ^ s := by
      by_cases h2α : 0 ≤ 2 * α + 1
      · have hs_eq : s = 0 := min_eq_left h2α
        rw [hs_eq, Real.rpow_zero, mul_one]
        exact (Real.rpow_le_rpow hny.le (mem_closedBall_zero_iff.mp hy) h2α).trans
          (le_max_right _ _)
      · have hs_eq : s = 2 * α + 1 := min_eq_right (not_le.mp h2α).le
        rw [hs_eq]
        exact le_mul_of_one_le_left (Real.rpow_nonneg hny.le _) (le_max_left _ _)
    have hχ_le : |χ y| ≤ 1 := by rw [abs_of_nonneg (hχ_bd y).1]; exact (hχ_bd y).2
    dsimp only [g, F]
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hny.le (2 * α))]
    calc |χ y| * (‖y‖ ^ (2 * α) * |8 * (1 + α) ^ 2 * Real.exp (standardBubble α y) -
            nonQuantizedCoeff α (ε k • y) * Real.exp (v k y)|)
        ≤ 1 * (‖y‖ ^ (2 * α) * (C_F0 * ε k * ‖y‖)) :=
          mul_le_mul hχ_le (mul_le_mul_of_nonneg_left hbr_le (Real.rpow_nonneg hny.le _))
            (mul_nonneg (Real.rpow_nonneg hny.le _) (abs_nonneg _)) zero_le_one
      _ = C_F0 * ε k * ‖y‖ ^ (2 * α + 1) := by
          rw [show (2 * α + 1 : ℝ) = 2 * α + 1 by ring, Real.rpow_add hny, Real.rpow_one]; ring
      _ ≤ C_F0 * ε k * (max 1 ((4 * R) ^ (2 * α + 1)) * ‖y‖ ^ s) :=
          mul_le_mul_of_nonneg_left hrpow_le (mul_nonneg hCF0_nn (hε_pos k).le)
      _ = (C_F * ε k) * ‖y‖ ^ s := by dsimp [C_F]; ring
  have hg_meas : AEStronglyMeasurable (g k) volume := by
    let S : Set ℂ := closedBall 0 (4 * R) \ {0}
    have hS_meas : MeasurableSet S :=
      measurableSet_closedBall.diff (measurableSet_singleton (0 : ℂ))
    have hS_cont : ContinuousOn (g k) S := by
      have hχ_c : ContinuousOn χ S := hχ_smooth.continuous.continuousOn
      have hrp_c : ContinuousOn (fun y : ℂ ↦ ‖y‖ ^ (2 * α)) S := fun y hy ↦
        (continuous_norm.continuousAt.rpow_const
          (Or.inl (norm_ne_zero_iff.mpr hy.2))).continuousWithinAt
      have hU_c : ContinuousOn (fun y : ℂ ↦ Real.exp (standardBubble α y)) S :=
        Real.continuous_exp.comp_continuousOn (continuous_standardBubble hα).continuousOn
      have hh_c : ContinuousOn (fun y : ℂ ↦ nonQuantizedCoeff α (ε k • y)) S :=
        ((contDiff_nonQuantizedCoeff α).continuous.comp (continuous_const_smul (ε k))).continuousOn
      have hv_c : ContinuousOn (fun y : ℂ ↦ Real.exp (v k y)) S :=
        Real.continuous_exp.comp_continuousOn ((hv_cont k).mono (sdiff_subset.trans hcb_sub))
      exact hχ_c.mul (hrp_c.mul ((continuousOn_const.mul hU_c).sub (hh_c.mul hv_c)))
    have hae_eq : S.indicator (g k) =ᵐ[volume] g k := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with y hy0
      by_cases hy : y ∈ closedBall (0 : ℂ) (4 * R)
      · rw [Set.indicator_of_mem (show y ∈ S from ⟨hy, hy0⟩)]
      · rw [Set.indicator_of_notMem (show y ∉ S from fun h ↦ hy h.1),
          show g k y = 0 from Function.notMem_support.mp
            (fun (h : g k y ≠ 0) ↦ hy (hχ_supp (left_ne_zero_of_mul h)))]
    exact ((aestronglyMeasurable_indicator_iff hS_meas).mpr
      (hS_cont.aestronglyMeasurable hS_meas)).congr hae_eq
  have hg_supp : Function.support (g k) ⊆ closedBall (0 : ℂ) (4 * R) := fun y hy ↦
    hχ_supp (left_ne_zero_of_mul hy)
  obtain ⟨_, hP_sup, hP_hol, hP_dist⟩ :=
    hpot (M := C_F * ε k) (mul_nonneg hCF_nn (hε_pos k).le) hg_meas hg_supp hg_bd
  have hP_cont : ContinuousOn (P k) (ball 0 (3 * R)) :=
    (hP_hol.continuousOn hβ0).mono ball_subset_closedBall
  have hH_harm : HarmonicOnNhd (H k) (ball 0 (3 * R)) := by
    let U3 : Opens ℂ := openBall (0 : ℂ) (3 * R)
    have hcb_3 : (U3 : Set ℂ) ⊆ closedBall (0 : ℂ) (ε k)⁻¹ :=
      ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hcb_sub)
    have hH_cont : ContinuousOn (H k) U3 := by
      change ContinuousOn (fun y ↦ (v k y - standardBubble α y) + P k y) U3
      exact (((hv_cont k).mono hcb_3).sub
        (continuous_standardBubble hα).continuousOn).add hP_cont
    rw [← coe_openBall, TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) hH_cont,
      TauCeti.weaklyHarmonicOn_iff]
    refine ⟨hH_cont.locallyIntegrableOn isOpen_ball.measurableSet, fun φ ↦ ?_⟩
    let φ_eb : 𝓓(openBall (0 : ℂ) (ε k)⁻¹, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (ball_subset_ball (by linarith))⟩
    let φ_4 : 𝓓(openBall (0 : ℂ) (4 * R), ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (ball_subset_ball (by linarith))⟩
    have hv_eq_dist := hv_dist k φ_eb
    have hU_eq := distributional_pde_standardBubble (R := (ε k)⁻¹) hα φ_eb
    have hP_eq := hP_dist φ_4
    have hpts : ∀ y, (φ : ℂ → ℝ) y * g k y = (φ : ℂ → ℝ) y * F k y := fun y ↦ by
      by_cases hy : y ∈ closedBall (0 : ℂ) (3 * R)
      · dsimp only [g]; rw [hχ_one_on y hy, one_mul]
      · simp [φ.zero_on_compl fun h ↦ hy (ball_subset_closedBall h)]
    have hP_eq' : ∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z * P k z =
        -∫ y : ℂ, (φ : ℂ → ℝ) y * F k y :=
      hP_eq.trans (congrArg Neg.neg (integral_congr_ae (ae_of_all _ hpts)))
    have hi_v : Integrable (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y * v k y) volume := by
      have hsupp : Function.support (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y * v k y) ⊆
          tsupport (φ : ℂ → ℝ) := fun y hy ↦
        TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hy))
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (((φ.contDiff.of_le (by simp)).continuous_laplacian.continuousOn.mul
          ((hv_cont k).mono (φ.tsupport_subset.trans ((ball_subset_ball (by linarith)).trans
            ball_subset_closedBall)))).integrableOn_compact φ.hasCompactSupport)
    have hi_U : Integrable (fun y : ℂ ↦
        Laplacian.laplacian (φ : ℂ → ℝ) y * standardBubble α y) volume := by
      have hsupp : Function.support
          (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y * standardBubble α y) ⊆
          tsupport (φ : ℂ → ℝ) := fun y hy ↦
        TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hy))
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (((φ.contDiff.of_le (by simp)).continuous_laplacian.continuousOn.mul
          (continuous_standardBubble hα).continuousOn).integrableOn_compact φ.hasCompactSupport)
    have hi_P : Integrable (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y * P k y) volume := by
      have hsupp : Function.support (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y * P k y) ⊆
          tsupport (φ : ℂ → ℝ) := fun y hy ↦
        TauCeti.tsupport_laplacian_subset _ (subset_tsupport _ (left_ne_zero_of_mul hy))
      exact (integrableOn_iff_integrable_of_support_subset hsupp).mp
        (((φ.contDiff.of_le (by simp)).continuous_laplacian.continuousOn.mul
          (hP_cont.mono φ.tsupport_subset)).integrableOn_compact φ.hasCompactSupport)
    have hi_vU : Integrable (fun y : ℂ ↦
        Laplacian.laplacian (φ : ℂ → ℝ) y * v k y -
        Laplacian.laplacian (φ : ℂ → ℝ) y * standardBubble α y) volume := hi_v.sub hi_U
    have hsplit : (fun y : ℂ ↦ Laplacian.laplacian (φ : ℂ → ℝ) y • H k y) =
        fun y : ℂ ↦ (Laplacian.laplacian (φ : ℂ → ℝ) y * v k y -
          Laplacian.laplacian (φ : ℂ → ℝ) y * standardBubble α y) +
          Laplacian.laplacian (φ : ℂ → ℝ) y * P k y := funext fun y ↦ by
      dsimp only [H, w]; simp only [smul_eq_mul]; ring
    rw [hsplit, integral_add hi_vU hi_P, integral_sub hi_v hi_U]
    change (∫ y : ℂ, Laplacian.laplacian (φ_eb : ℂ → ℝ) y * v k y) -
      (∫ y : ℂ, Laplacian.laplacian (φ_eb : ℂ → ℝ) y * standardBubble α y) +
      (∫ z : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) z * P k z) = 0
    have hsumF : (∫ y : ℂ, (φ : ℂ → ℝ) y * F k y) =
        (∫ y : ℂ, ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y) *
          (φ_eb : ℂ → ℝ) y) * (-1) +
        (∫ y : ℂ, (φ_eb : ℂ → ℝ) y *
          (-(8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)))) * (-1) := by
      have hi1 : Integrable (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) *
          Real.exp (v k y) * (φ_eb : ℂ → ℝ) y) volume := by
        simpa [mul_comm, mul_assoc] using φ_eb.integrable_smul (hv_int k).locallyIntegrableOn
      have hi2 : Integrable (fun y : ℂ ↦ (φ_eb : ℂ → ℝ) y *
          (-(8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)))) volume := by
        have hF_int : IntegrableOn (fun y : ℂ ↦
            -(8 * (1 + α) ^ 2 * ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)))
            (ball 0 (ε k)⁻¹) :=
          IntegrableOn.congr_fun
            ((integrableOn_singular_liouville_rhs (R := (ε k)⁻¹) (g := fun _ ↦ (1 : ℝ))
              (w := standardBubble α) hα continuousOn_const
              (continuous_standardBubble hα).continuousOn).const_mul (-8 * (1 + α) ^ 2))
            (fun y _ ↦ by simp only [mul_one]; ring) isOpen_ball.measurableSet
        simpa [mul_comm, smul_eq_mul] using φ_eb.integrable_smul hF_int.locallyIntegrableOn
      have hadd := integral_add hi1.neg hi2.neg
      simp only [Pi.neg_apply] at hadd
      rw [mul_neg_one, mul_neg_one, ← integral_neg, ← integral_neg, ← hadd]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp [F, φ_eb]; ring)
    linarith [hv_eq_dist, hU_eq, hP_eq', hsumF]
  let M_H : ℝ := B_unif * (ε k) ^ γ_unif + C_sup * (C_F * ε k)
  have hMH_nn : 0 ≤ M_H :=
    add_nonneg (mul_nonneg hBunif (Real.rpow_nonneg (hε_pos k).le _))
      (mul_nonneg hCsup.le (mul_nonneg hCF_nn (hε_pos k).le))
  have hH_bd : ∀ y ∈ ball (0 : ℂ) (3 * R), |H k y| ≤ M_H := fun y hy ↦ by
    have hy_eb : y ∈ closedBall (0 : ℂ) (ε k)⁻¹ :=
      hcb_sub (ball_subset_closedBall (ball_subset_ball (by linarith) hy))
    have hy_3 : y ∈ closedBall (0 : ℂ) (3 * R) := ball_subset_closedBall hy
    have hw_y := hv_unif_bd k y hy_eb
    have hP_y := hP_sup y hy_3
    dsimp only [H, w, M_H]
    exact (abs_add_le _ _).trans (add_le_add hw_y hP_y)
  have hH_lip := lipschitzOnWith_of_harmonicOnNhd hR hMH_nn hH_harm hH_bd
  have hH_hol := hH_lip.holderOnWith_of_norm_le (M := M_H.toNNReal)
    (fun y hy ↦ by
      rw [Real.norm_eq_abs]
      exact (hH_bd y (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt
        (by linarith)))).trans (Real.le_coe_toNNReal _))
    hβ1.le
  have hw_eq : w k = H k - P k := funext fun y ↦ by dsimp [H]; ring
  have hw_hol := (hH_hol.sub (hP_hol.mono (closedBall_subset_closedBall (by linarith)))).mono
    (fun y hy ↦ mem_closedBall_zero_iff.mpr ((mem_closedBall_zero_iff.mp (hKR hy)).trans
      (le_max_left _ _)))
  rw [← hw_eq] at hw_hol
  intro x hx y hy
  refine (hw_hol x hx y hy).trans
    (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp ?_)) bot_le)
  push_cast
  rw [Real.coe_toNNReal _ (mul_nonneg (div_nonneg zero_le_two hR.le) hMH_nn),
    Real.coe_toNNReal _ hMH_nn,
    Real.coe_toNNReal _ (mul_nonneg hChol.le (mul_nonneg hCF_nn (hε_pos k).le)),
    Real.coe_toNNReal _ hδ.le]
  have heq : 2 / R * M_H + 2 * M_H + C_hol * (C_F * ε k) =
      C_w_hol * (ε k) ^ γ_unif + C_e_hol * ε k := by
    dsimp [M_H, C_w_hol, C_e_hol]; ring
  linarith

private lemma exists_nonQuantized_rescaled_sequence {α : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ (ε₀ : ℝ) (v : ℕ → ℂ → ℝ), 0 < ε₀ ∧
      let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 2)
      (∀ k : ℕ, 0 < ε k ∧ ε k < ε₀ ∧ ε k ≤ 1 / 2) ∧
      Tendsto ε atTop (𝓝 0) ∧
      (∀ k : ℕ, ContinuousOn (v k) (closedBall 0 (ε k)⁻¹)) ∧
      (∀ k : ℕ, ContDiffOn ℝ 2 (v k) (ball 0 (ε k)⁻¹ \ {0})) ∧
      (0 ≤ α → ∀ k : ℕ, ContDiffOn ℝ 2 (v k) (ball 0 (ε k)⁻¹)) ∧
      (∀ k : ℕ, v k 0 = 0) ∧
      (∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹ \ {0},
        Laplacian.laplacian (v k) y +
          ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y) = 0) ∧
      (∀ k : ℕ, IntegrableOn
        (fun y : ℂ ↦ ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y))
        (ball 0 (ε k)⁻¹)) ∧
      (∀ k : ℕ, ∀ φ : 𝓓(openBall (0 : ℂ) (ε k)⁻¹, ℝ),
        (∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v k y) +
          (∫ y : ℂ, ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v k y) *
            (φ : ℂ → ℝ) y) = 0) ∧
      (∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ 1) ∧
      (∀ k : ℕ, ∀ y₁ ∈ sphere (0 : ℂ) (ε k)⁻¹, ∀ y₂ ∈ sphere (0 : ℂ) (ε k)⁻¹,
        |v k y₁ - v k y₂| ≤ 1 / 64) ∧
      (∀ {K : Set ℂ}, IsCompact K → TendstoUniformlyOn v (standardBubble α) atTop K) ∧
      (∀ {β : ℝ≥0}, 0 < β → β < 1 → ∀ {K : Set ℂ}, IsCompact K → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ k in atTop, HolderOnWith δ.toNNReal β (fun y ↦ v k y - standardBubble α y) K) := by
  have hα0 : α ≠ 0 := by simpa using hα_nat 0
  have hα1 : α ≠ 1 := by simpa using hα_nat 1
  obtain ⟨K_c, hKc, h_clin⟩ := exists_nqCorr_linear_bound hα hα0 hα1
  obtain ⟨C_dec, hCdec, γ_dec, hγdec, h_cdec⟩ := exists_nqCorr_uniform_decay hα hα0 hα1
  obtain ⟨ε₀_abs, hε₀_abs, h_cabs⟩ := exists_nqCorr_abs_le_one hα hα0 hα1
  obtain ⟨C_osc, hCosc, h_cosc⟩ := exists_nqCorr_sphere_osc_bound hα hα0 hα1
  obtain ⟨ε₀_res, hε₀_res, C_E, hCE, h_res⟩ := exists_nqResidual_bound hα hα0 hα1
  obtain ⟨ε₀_h, hε₀_h, K₁, hK₁, K₂, hK₂, h_hbd⟩ :=
    exists_nonQuantizedCoeff_exp_nqCorr_bounds hα hα0 hα1
  obtain ⟨ε₀_fp, hε₀_fp, C_d, hCd, h_fp⟩ :=
    exists_nonQuantizedRescaledSol hα hα_nat hCE hK₁ hK₂
  obtain ⟨C_sol, hCsol, h_soldec⟩ := exists_eps_cube_mul_solWeight_decay hα
  let θ_s : ℝ := min 1 (2 + 2 * α) / 2
  have hθs0 : 0 < θ_s := by dsimp [θ_s]; exact half_pos (lt_min zero_lt_one (by linarith))
  let δ₀ : ℝ := min 2 (2 + 2 * α)
  have hδ₀0 : 0 < δ₀ := lt_min two_pos (by linarith)
  let B_osc : ℝ := C_osc * (2 / δ₀ * (3 : ℝ) ^ (δ₀ / 2)) + 2 * C_d * C_sol
  have hBosc : 0 < B_osc := by dsimp [B_osc]; positivity
  let γ_osc : ℝ := min (δ₀ / 2) θ_s
  have hγosc0 : 0 < γ_osc := lt_min (half_pos hδ₀0) hθs0
  let B_unif : ℝ := C_dec + C_d * C_sol
  have hBunif : 0 < B_unif := by dsimp [B_unif]; positivity
  let γ_unif : ℝ := min γ_dec θ_s
  have hγunif0 : 0 < γ_unif := lt_min hγdec hθs0
  let ε₁ : ℝ := min (1 / 2) (min ε₀_abs (min ε₀_res (min ε₀_h ε₀_fp)))
  have hε₁0 : 0 < ε₁ := by positivity
  let ε₀ : ℝ := min ε₁ (min ((1 / (64 * B_osc)) ^ γ_osc⁻¹) ((1 / (2 * B_unif)) ^ γ_unif⁻¹))
  have hε₀0 : 0 < ε₀ := by positivity
  let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ div_pos hε₀0 (by positivity)
  have hε_lt_ε₀ : ∀ k : ℕ, ε k < ε₀ := fun k ↦
    div_lt_self hε₀0 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_lt_ε₁ : ∀ k : ℕ, ε k < ε₁ := fun k ↦ (hε_lt_ε₀ k).trans_le (min_le_left _ _)
  have hε_half : ∀ k : ℕ, ε k ≤ 1 / 2 := fun k ↦
    (hε_lt_ε₁ k).le.trans (min_le_left _ _)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hε_fp_all : ∀ k : ℕ, ε k < ε₀_fp := fun k ↦
    (hε_lt_ε₁ k).trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have h_exists_d : ∀ k : ℕ, ∃ d : ℂ → ℝ,
      (∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹, |d y| ≤ C_d * (ε k) ^ 3 * solWeight α ‖y‖) ∧
      let v : ℂ → ℝ := fun y ↦ standardBubble α y + nqCorr α (ε k) y + d y
      ContinuousOn v (closedBall 0 (ε k)⁻¹) ∧ ContDiffOn ℝ 2 v (ball 0 (ε k)⁻¹ \ {0}) ∧
      (0 ≤ α → ContDiffOn ℝ 2 v (ball 0 (ε k)⁻¹)) ∧ v 0 = 0 ∧
      (∀ y ∈ ball (0 : ℂ) (ε k)⁻¹ \ {0},
        Laplacian.laplacian v y +
          ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v y) = 0) ∧
      IntegrableOn (fun y : ℂ ↦
        ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v y)) (ball 0 (ε k)⁻¹) ∧
      ∀ φ : 𝓓(openBall (0 : ℂ) (ε k)⁻¹, ℝ),
        (∫ y : ℂ, Laplacian.laplacian (φ : ℂ → ℝ) y * v y) +
          (∫ y : ℂ, ‖y‖ ^ (2 * α) * nonQuantizedCoeff α (ε k • y) * Real.exp (v y) *
            (φ : ℂ → ℝ) y) = 0 := fun k ↦ by
    have hk_res : ε k ∈ Ioo 0 ε₀_res := ⟨hε_pos k, (hε_lt_ε₁ k).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))⟩
    have hk_h : ε k ∈ Ioo 0 ε₀_h := ⟨hε_pos k, (hε_lt_ε₁ k).trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))⟩
    let hε_fn : ℂ → ℝ := fun y ↦ nonQuantizedCoeff α (ε k • y)
    have hhε_cd : ContDiff ℝ ⊤ hε_fn :=
      (contDiff_nonQuantizedCoeff α).comp ((contDiff_const (c := ε k)).smul contDiff_id)
    have hu0_c2 : ContDiffOn ℝ 2 (fun y ↦ standardBubble α y + nqCorr α (ε k) y)
        (ball 0 (ε k)⁻¹ \ {0}) :=
      ContDiffOn.add
        (fun y (hy : y ∈ ball (0 : ℂ) (ε k)⁻¹ \ {0}) ↦
          (standardBubble_pde_ne_zero (α := α) hy.2).1.contDiffWithinAt)
        (nqCorr_contDiffOn hα hα1)
    exact h_fp (hε_pos k) (hε_fp_all k) hhε_cd.continuous.continuousOn
      (fun _ ↦ hhε_cd.contDiffOn.of_le le_top)
      (continuousOn_nqCorr hα hα1 (hε_pos k)) (nqCorr_zero α (ε k))
      (continuousOn_nqResidual hα hα0 hα1 (hε_pos k)) (hhε_cd.contDiffOn.of_le le_top)
      ((nqCorr_contDiffOn hα hα1).of_le one_le_two) (nqResidual_contDiffOn_one hα hα1)
      hu0_c2 (fun _ hy ↦ nqCorr_pde hα hα0 hα1 hy) (h_res hk_res)
      (fun y hy ↦ (h_hbd hk_h y hy).1) (fun y hy ↦ (h_hbd hk_h y hy).2)
  choose d hd_bd hv_cont hv_c2 hv_c2_nonneg hv0 hv_pde hv_int hv_dist using h_exists_d
  let v : ℕ → ℂ → ℝ := fun k y ↦ standardBubble α y + nqCorr α (ε k) y + d k y
  have hv_unif_bd : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹,
      |v k y - standardBubble α y| ≤ B_unif * (ε k) ^ γ_unif := fun k y hy ↦ by
    have hk1 : ε k ≤ 1 := (hε_half k).trans (by norm_num)
    have hsub : v k y - standardBubble α y = nqCorr α (ε k) y + d k y := by dsimp [v]; ring
    have hc : |nqCorr α (ε k) y| ≤ C_dec * (ε k) ^ γ_unif :=
      (h_cdec (hε_pos k) hk1 y hy).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (hε_pos k) hk1 (min_le_left γ_dec θ_s)) hCdec.le)
    have hd : |d k y| ≤ C_d * C_sol * (ε k) ^ γ_unif := by
      have hsol1 : (ε k) ^ 3 * solWeight α ‖y‖ ≤ C_sol * (ε k) ^ γ_unif :=
        (h_soldec (hε_pos k) hk1 ⟨norm_nonneg y, mem_closedBall_zero_iff.mp hy⟩).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge (hε_pos k) hk1 (min_le_right γ_dec θ_s)) hCsol.le)
      calc |d k y| ≤ C_d * ((ε k) ^ 3 * solWeight α ‖y‖) := by
            rw [← mul_assoc]; exact hd_bd k y hy
        _ ≤ C_d * (C_sol * (ε k) ^ γ_unif) := mul_le_mul_of_nonneg_left hsol1 hCd.le
        _ = C_d * C_sol * (ε k) ^ γ_unif := by ring
    rw [hsub]; exact (abs_add_le _ _).trans (by dsimp [B_unif]; linarith)
  have hv_le1 : ∀ k : ℕ, ∀ y ∈ closedBall (0 : ℂ) (ε k)⁻¹,
      |v k y - standardBubble α y| ≤ 1 := fun k y hy ↦ by
    have h1 : (ε k) ^ γ_unif ≤ 1 / (2 * B_unif) :=
      (Real.rpow_le_rpow (hε_pos k).le ((hε_lt_ε₀ k).le.trans ((min_le_right _ _).trans
        (min_le_right _ _))) hγunif0.le).trans_eq (by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγunif0.ne', Real.rpow_one])
    exact (hv_unif_bd k y hy).trans ((mul_le_mul_of_nonneg_left h1 hBunif.le).trans (by
      rw [mul_one_div, div_le_one (by positivity)]; linarith))
  have hv_osc : ∀ k : ℕ, ∀ y₁ ∈ sphere (0 : ℂ) (ε k)⁻¹, ∀ y₂ ∈ sphere (0 : ℂ) (ε k)⁻¹,
      |v k y₁ - v k y₂| ≤ 1 / 64 := fun k y₁ hy₁ y₂ hy₂ ↦ by
    have hk1 : ε k ≤ 1 := (hε_half k).trans (by norm_num)
    have hn1 : ‖y₁‖ = (ε k)⁻¹ := mem_sphere_zero_iff_norm.mp hy₁
    have hn2 : ‖y₂‖ = (ε k)⁻¹ := mem_sphere_zero_iff_norm.mp hy₂
    have hU : standardBubble α y₁ = standardBubble α y₂ :=
      standardBubble_eq_of_norm_eq α (hn1.trans hn2.symm)
    have hdiff : v k y₁ - v k y₂ =
        (nqCorr α (ε k) y₁ - nqCorr α (ε k) y₂) + (d k y₁ - d k y₂) := by
      dsimp [v]; rw [hU]; ring
    have h_log :
        Real.log (2 + (ε k)⁻¹) ≤ (2 / δ₀) * (3 : ℝ) ^ (δ₀ / 2) * (ε k) ^ (-(δ₀ / 2)) := by
      have h1 : Real.log (2 + (ε k)⁻¹) ≤ (δ₀ / 2)⁻¹ * (2 + (ε k)⁻¹) ^ (δ₀ / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos
          (by positivity : 0 < 2 + (ε k)⁻¹) (δ₀ / 2))
        rw [Real.log_rpow (by positivity)] at h
        have h2 := mul_le_mul_of_nonneg_left (by linarith : (δ₀ / 2) * Real.log (2 + (ε k)⁻¹) ≤
          (2 + (ε k)⁻¹) ^ (δ₀ / 2)) (inv_nonneg.mpr (half_pos hδ₀0).le)
        rwa [← mul_assoc, inv_mul_cancel₀ (half_pos hδ₀0).ne', one_mul] at h2
      have h2 : (2 + (ε k)⁻¹) ^ (δ₀ / 2) ≤ (3 : ℝ) ^ (δ₀ / 2) * (ε k) ^ (-(δ₀ / 2)) := by
        have hle : 2 + (ε k)⁻¹ ≤ 3 * (ε k)⁻¹ := by linarith [(one_le_inv₀ (hε_pos k)).mpr hk1]
        exact ((Real.rpow_le_rpow (by positivity) hle (half_pos hδ₀0).le).trans_eq
          (Real.mul_rpow zero_le_three (inv_nonneg.mpr (hε_pos k).le))).trans_eq
          (by rw [Real.inv_rpow (hε_pos k).le, Real.rpow_neg (hε_pos k).le])
      exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans_eq
        (by rw [inv_div]; ring)
    have hc_osc : |nqCorr α (ε k) y₁ - nqCorr α (ε k) y₂| ≤
        C_osc * (2 / δ₀ * (3 : ℝ) ^ (δ₀ / 2)) * (ε k) ^ γ_osc := by
      have h := (h_cosc (hε_pos k) hk1 y₁ hy₁ y₂ hy₂).trans (mul_le_mul_of_nonneg_left h_log
        (by positivity))
      calc |nqCorr α (ε k) y₁ - nqCorr α (ε k) y₂|
          ≤ C_osc * (2 / δ₀ * (3 : ℝ) ^ (δ₀ / 2)) *
              ((ε k) ^ δ₀ * (ε k) ^ (-(δ₀ / 2))) := h.trans_eq (by ring)
        _ = C_osc * (2 / δ₀ * (3 : ℝ) ^ (δ₀ / 2)) * (ε k) ^ (δ₀ / 2) := by
            rw [← Real.rpow_add (hε_pos k), show δ₀ + -(δ₀ / 2) = δ₀ / 2 by ring]
        _ ≤ C_osc * (2 / δ₀ * (3 : ℝ) ^ (δ₀ / 2)) * (ε k) ^ γ_osc :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge (hε_pos k) hk1
              (min_le_left _ _)) (by positivity)
    have hd_s : ∀ y ∈ sphere (0 : ℂ) (ε k)⁻¹, |d k y| ≤ C_d * C_sol * (ε k) ^ γ_osc :=
      fun y hy ↦ by
        have hsol1 : (ε k) ^ 3 * solWeight α ‖y‖ ≤ C_sol * (ε k) ^ γ_osc :=
          (h_soldec (hε_pos k) hk1
            ⟨norm_nonneg y, mem_closedBall_zero_iff.mp (sphere_subset_closedBall hy)⟩).trans
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge (hε_pos k) hk1 (min_le_right (δ₀ / 2) θ_s))
              hCsol.le)
        calc |d k y| ≤ C_d * ((ε k) ^ 3 * solWeight α ‖y‖) := by
              rw [← mul_assoc]; exact hd_bd k y (sphere_subset_closedBall hy)
          _ ≤ C_d * (C_sol * (ε k) ^ γ_osc) := mul_le_mul_of_nonneg_left hsol1 hCd.le
          _ = C_d * C_sol * (ε k) ^ γ_osc := by ring
    have hpow_le : (ε k) ^ γ_osc ≤ 1 / (64 * B_osc) :=
      (Real.rpow_le_rpow (hε_pos k).le ((hε_lt_ε₀ k).le.trans ((min_le_right _ _).trans
        (min_le_left _ _))) hγosc0.le).trans_eq (by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγosc0.ne', Real.rpow_one])
    rw [hdiff]
    calc |nqCorr α (ε k) y₁ - nqCorr α (ε k) y₂ + (d k y₁ - d k y₂)|
        ≤ |nqCorr α (ε k) y₁ - nqCorr α (ε k) y₂| + (|d k y₁| + |d k y₂|) :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
      _ ≤ B_osc * (ε k) ^ γ_osc := by dsimp [B_osc]; linarith [hd_s y₁ hy₁, hd_s y₂ hy₂]
      _ ≤ B_osc * (1 / (64 * B_osc)) := mul_le_mul_of_nonneg_left hpow_le hBosc.le
      _ = 1 / 64 := by field_simp [hBosc.ne']
  have hv_unif_compact : ∀ {K : Set ℂ}, IsCompact K →
      TendstoUniformlyOn v (standardBubble α) atTop K := fun {K} hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
    let R' : ℝ := max R 1; have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    filter_upwards [hε_lim.eventually (gt_mem_nhds
      (by positivity : 0 < min R'⁻¹ ((δ / (2 * B_unif)) ^ γ_unif⁻¹)))] with k hk y hyK
    have hkR' : ε k < R'⁻¹ := hk.trans_le (min_le_left _ _)
    have hy_cb : y ∈ closedBall (0 : ℂ) (ε k)⁻¹ := mem_closedBall_zero_iff.mpr
      (((mem_closedBall_zero_iff.mp (hKR hyK)).trans (le_max_left _ _)).trans
        (by have h := inv_anti₀ (hε_pos k) hkR'.le; rwa [inv_inv] at h))
    have hpow : (ε k) ^ γ_unif < δ / (2 * B_unif) :=
      (Real.rpow_lt_rpow (hε_pos k).le (hk.trans_le (min_le_right _ _)) hγunif0).trans_eq (by
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hγunif0.ne', Real.rpow_one])
    rw [dist_comm, Real.dist_eq]
    exact (hv_unif_bd k y hy_cb).trans_lt ((mul_lt_mul_of_pos_left hpow hBunif).trans (by
      field_simp [hBunif.ne']; linarith))
  refine ⟨ε₀, v, hε₀0, fun k ↦ ⟨hε_pos k, hε_lt_ε₀ k, hε_half k⟩, hε_lim, hv_cont, hv_c2,
    fun hα0 k ↦ hv_c2_nonneg k hα0, hv0, hv_pde, hv_int, hv_dist, hv_le1, hv_osc, hv_unif_compact,
    fun {β} hβ0 hβ1 {K} hK δ hδ ↦
      eventually_holderOnWith_rescaled hα hKc.le hCd.le hBunif.le hγunif0
        hε_pos hε_half hε_lim (fun k y hy ↦ h_clin (hε_pos k) y hy) hd_bd (fun _ _ ↦ rfl)
        hv_cont hv_int hv_dist hv_unif_bd hv_le1 hβ0 hβ1 hK hδ⟩

/-! ### Part 2: Non-Quantized Blow-Up Construction and Theorem 1.1 -/

/-- Full non-quantized simple blow-up construction (`\eqref{euq-v-k}` and Theorem 1.1):
for any `α > -1` with `α ∉ ℕ`, there exist smooth positive coefficients `h`, solutions `u` of
`\eqref{main-2}` on `B_1`, harmonic boundary oscillation eliminators `ψ` (`\eqref{psi-eq}`),
and uniform constants `c₁, C, c₂ > 0` satisfying isolated origin blow-up, boundary oscillation
`\eqref{BOF}`, uniform energy `\eqref{unif-en}`, spherical Harnack, non-vanishing gradient and
Laplacian bounds `\eqref{h-assum-2}`, and $C^0_{\mathrm{loc}} \cap C^\beta_{\mathrm{loc}}$
convergence of the rescaled system `\eqref{euq-v-k}` (`0 < β < 1`). -/
theorem exists_nonQuantized_blowUp_with_convergence {α : ℝ} (hα : -1 < α)
    (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ (h u ψ : ℕ → ℂ → ℝ) (c₁ C c₂ : ℝ),
      isC3CoeffBound h c₁ ∧
      (∀ k : ℕ, isSingularLiouvilleSol α (h k) (u k)) ∧
      isOnlyOriginBlowUp u ∧
      hasBoundedBoundaryOscillation u C ∧
      hasUniformEnergyBound α h u C ∧
      satisfiesSphericalHarnack u C ∧
      isSimpleBlowUp α u C ∧
      isHarmonicOscillationEliminator u ψ ∧
      hasNonVanishingCoeffAndEliminator h ψ c₂ ∧
      (∀ k : ℕ, rescaledSol α (u k) (blowUpScale α (u k 0)) 0 = 0) ∧
      (∀ k : ℕ, ∀ y₁ ∈ sphere (0 : ℂ) (blowUpScale α (u k 0))⁻¹,
        ∀ y₂ ∈ sphere (0 : ℂ) (blowUpScale α (u k 0))⁻¹,
          |rescaledSol α (u k) (blowUpScale α (u k 0)) y₁ -
            rescaledSol α (u k) (blowUpScale α (u k 0)) y₂| ≤ C) ∧
      (∀ {K : Set ℂ}, IsCompact K → TendstoUniformlyOn
        (fun k y ↦ rescaledSol α (u k) (blowUpScale α (u k 0)) y) (standardBubble α) atTop K) ∧
      (∀ {β : ℝ≥0}, 0 < β → β < 1 → ∀ {K : Set ℂ}, IsCompact K → ∀ δ : ℝ, 0 < δ →
        ∀ᶠ k in atTop, HolderOnWith δ.toNNReal β
          (fun y ↦ rescaledSol α (u k) (blowUpScale α (u k 0)) y - standardBubble α y) K) := by
  obtain ⟨c₁, hc₁⟩ := exists_isC3CoeffBound_nonQuantizedCoeff hα
  obtain ⟨ε₀, v, hε₀, hε_bds, hε_lim, hv_cont, hv_c2, hv_c2_nonneg, hv0, hv_pde, hv_int,
    hv_dist, hv_le1, hv_osc, hv_unif, hv_hol⟩ :=
    exists_nonQuantized_rescaled_sequence hα hα_nat
  let ε : ℕ → ℝ := fun k ↦ ε₀ / ((k : ℝ) + 2)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k ↦ (hε_bds k).1
  let h : ℕ → ℂ → ℝ := fun _ ↦ nonQuantizedCoeff α
  let u : ℕ → ℂ → ℝ := fun k x ↦ v k ((ε k)⁻¹ • x) - 2 * (1 + α) * Real.log (ε k)
  let ψ : ℕ → ℂ → ℝ := fun k ↦ unitDiscHarmonicEliminator (u k)
  have hsol : ∀ k : ℕ, isSingularLiouvilleSol α (h k) (u k) := fun k ↦
    isSingularLiouvilleSol_of_rescaled hα (hε_pos k) (hv_cont k) (hv_c2 k) (hv_c2_nonneg · k)
      (hv_pde k) (hv_int k) (hv_dist k)
  have hsol_cont : ∀ k : ℕ, ContinuousOn (u k) (closedBall 0 1) := fun k ↦
    ((isClassicalSingularLiouvilleSol_iff _ _ _).mp
      ((isSingularLiouvilleSol_iff _ _ _).mp (hsol k)).1).1
  have hv_close : ∀ k : ℕ, ∀ y ∈ ball (0 : ℂ) (ε k)⁻¹, |v k y - standardBubble α y| ≤ 1 :=
    fun k y hy ↦ hv_le1 k y (ball_subset_closedBall hy)
  let C : ℝ := max (2 * max (1 : ℝ) 0 + 1)
    (c₁ * Real.exp 1 * (∫ y : ℂ, ‖y‖ ^ (2 * α) * Real.exp (standardBubble α y)) + 1)
  have hu0 : ∀ k : ℕ, u k 0 = -2 * (1 + α) * Real.log (ε k) := fun k ↦ by
    dsimp only [u]; rw [smul_zero, hv0 k]; ring
  have hscale : ∀ k : ℕ, blowUpScale α (u k 0) = ε k := fun k ↦ by
    rw [hu0 k, blowUpScale_neg_two_mul_log hα (hε_pos k)]
  have hresc : ∀ k : ℕ, ∀ y : ℂ, rescaledSol α (u k) (blowUpScale α (u k 0)) y = v k y :=
    fun k y ↦ by rw [hscale k]; exact rescaledSol_sub_two_mul_log (hε_pos k) y
  have hosc_u : ∀ k : ℕ, ∀ x₁ ∈ sphere (0 : ℂ) 1, ∀ x₂ ∈ sphere (0 : ℂ) 1,
      |u k x₁ - u k x₂| ≤ 1 / 64 := fun k x₁ hx₁ x₂ hx₂ ↦ by
    have hmap : ∀ z ∈ sphere (0 : ℂ) 1, (ε k)⁻¹ • z ∈ sphere (0 : ℂ) (ε k)⁻¹ := fun z hz ↦ by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hε_pos k).le),
        mem_sphere_zero_iff_norm.mp hz, mul_one]
    have hdiff : u k x₁ - u k x₂ = v k ((ε k)⁻¹ • x₁) - v k ((ε k)⁻¹ • x₂) := by
      dsimp only [u]; ring
    rw [hdiff]; exact hv_osc k _ (hmap x₁ hx₁) _ (hmap x₂ hx₂)
  have hgrad_ψ : ∀ k : ℕ, ‖gradient (ψ k) 0‖ ≤ 1 / 32 := fun k ↦ by
    have hbd : ∀ z ∈ sphere (0 : ℂ) 1, |u k z - circleAverage (u k)| ≤ 1 / 64 := fun z hz ↦
      abs_sub_circleAverage_le ((hsol_cont k).mono sphere_subset_closedBall) (hosc_u k) hz
    exact (norm_gradient_unitDiscHarmonicEliminator_zero_le (hsol_cont k) (by norm_num) hbd).trans
      (by norm_num)
  have hnonvan : hasNonVanishingCoeffAndEliminator h ψ (3 / 32) := by
    rw [hasNonVanishingCoeffAndEliminator_iff]
    refine ⟨by norm_num, fun k ↦ ⟨?_, ?_⟩⟩
    · have htri := norm_sub_norm_le (gradient (fun x ↦ Real.log (h k x)) 0) (-gradient (ψ k) 0)
      rw [sub_neg_eq_add, norm_neg, norm_gradient_log_nonQuantizedCoeff_zero hα] at htri
      linarith [hgrad_ψ k]
    · rw [laplacian_log_nonQuantizedCoeff_zero hα]; norm_num
  have hC_ge : 1 / 64 ≤ C := by
    have h1 : (1 / 64 : ℝ) ≤ 2 * max (1 : ℝ) 0 + 1 := by norm_num
    exact h1.trans (le_max_left _ _)
  refine ⟨h, u, ψ, c₁, C, 3 / 32, hc₁, hsol,
    isOnlyOriginBlowUp_of_rescaled_close hα hε_pos hε_lim hv0 hv_close,
    (hasBoundedBoundaryOscillation_of_rescaled_close hα hε_pos hv_cont hv_close).mono
      (le_max_left _ _),
    (hasUniformEnergyBound_of_rescaled_close hα hc₁ hε_pos
      (fun k ↦ (hv_cont k).mono ball_subset_closedBall) hv_close).mono (le_max_right _ _),
    (satisfiesSphericalHarnack_of_rescaled_close hα hε_pos hv_cont hv_close).mono
      (le_max_left _ _),
    (isSimpleBlowUp_of_rescaled_close hα hε_pos hv0 hv_cont hv_close).mono (le_max_left _ _),
    isHarmonicOscillationEliminator_unitDisc u hsol_cont,
    hnonvan,
    fun k ↦ by rw [hresc k 0, hv0 k],
    fun k y₁ hy₁ y₂ hy₂ ↦ by
      rw [hscale k] at hy₁ hy₂; rw [hresc k y₁, hresc k y₂]
      exact (hv_osc k y₁ hy₁ y₂ hy₂).trans hC_ge,
    fun {K} hK ↦ (hv_unif hK).congr (Eventually.of_forall fun k y _ ↦ (hresc k y).symm),
    fun {β} hβ0 hβ1 {K} hK δ hδ ↦ ?_⟩
  filter_upwards [hv_hol hβ0 hβ1 hK δ hδ] with k hk x hx y hy
  simpa only [hresc k x, hresc k y] using hk x hx y hy

/-- **Theorem 1.1** (`\label{main-thm}` of `arXiv:2305.07264`): for every non-integer singular
exponent `α > -1` (`∀ n : ℕ, α ≠ n`), there exist smooth uniformly bounded positive coefficients
`h_k` and simple blow-up solutions `u_k` of `\eqref{main-2}` on `B_1` having `0` as the unique
blow-up point, satisfying bounded boundary oscillation `\eqref{BOF}`, uniform energy bound
`\eqref{unif-en}`, spherical Harnack inequality, and non-vanishing gradient and Laplacian
`\eqref{h-assum-2}` (`|∇ log h_k(0) + ∇ ψ_k(0)| ≥ c₂` and `|Δ log h_k(0)| ≥ c₂`). -/
theorem theorem_1_1 {α : ℝ} (hα : -1 < α) (hα_nat : ∀ n : ℕ, α ≠ (n : ℝ)) :
    ∃ (h u ψ : ℕ → ℂ → ℝ) (c₁ C c₂ : ℝ),
      isC3CoeffBound h c₁ ∧
      (∀ k : ℕ, isSingularLiouvilleSol α (h k) (u k)) ∧
      isOnlyOriginBlowUp u ∧
      hasBoundedBoundaryOscillation u C ∧
      hasUniformEnergyBound α h u C ∧
      satisfiesSphericalHarnack u C ∧
      isSimpleBlowUp α u C ∧
      isHarmonicOscillationEliminator u ψ ∧
      hasNonVanishingCoeffAndEliminator h ψ c₂ := by
  obtain ⟨h, u, ψ, c₁, C, c₂, hc₁, hsol, horig, hosc, hen, hhar, hsim, helim, hnv, -⟩ :=
    exists_nonQuantized_blowUp_with_convergence hα hα_nat
  exact ⟨h, u, ψ, c₁, C, c₂, hc₁, hsol, horig, hosc, hen, hhar, hsim, helim, hnv⟩

end Papers.arxiv_2305_07264
