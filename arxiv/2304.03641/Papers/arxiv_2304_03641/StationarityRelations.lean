module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "A Block Coordinate Descent
   Method for Nonsmooth Composite Optimization under Orthogonality Constraints",
   arXiv:2304.03641v4, https://arxiv.org/abs/2304.03641. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03641.Optimality

import PaperLib.Optimization.VariationalAnalysis.Coderivative
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order

/-!
# Stationarity Relations Between $\mathrm{BS}_k$, Necessary Conditions, and Critical Points

This module completes the formalization of Theorem 3.8 (`\label{theorem:relation}`, `L712–755`,
and Appendix `\label{app:theorem:relation}`, `L2791–2806`, `\label{eq:necessary}`, `L2793`) from
Ganzhao Yuan, *"A Block Coordinate Descent Method for Nonsmooth Composite Optimization under
Orthogonality Constraints"* (`arXiv:2304.03641v4`,
`iclr2026_conference.tex`, Section 3 and Appendix F.3):

* **Exact-to-necessary stationarity ($\mathrm{BS}_k \subseteq \text{eq:necessary}$)**: under
  local Lipschitz qualification on $h'$, every $\mathrm{BS}_k$-point satisfies the block-$k$
  necessary condition `IsBlockNecessaryPoint` (`\label{eq:necessary}`, `L2793`).
* **Theorem 3.8(a) ($\mathrm{BS}_k$ / `eq:necessary` vs Stiefel critical points) and sharpness**:
  every critical point satisfies `IsCoupledABSkPoint` and `IsBlockNecessaryPoint`; coupled,
  full-block ($k = n$), and single-valued `IsBlockNecessaryPoint` imply criticality for
  $2 \le k \le n$, while uncoupled $\mathrm{BS}_2$ / `IsBlockNecessaryPoint` fails criticality on a
  rational $\ell_1$-SPCA instance on $\mathrm{St}(3, 2)$ and $k = 1$ fails even for smooth $h = 0$.

## Main declarations

* `isBlockNecessaryPoint_of_isBSkPoint_of_locallyLipschitz`,
  `isBlockNecessaryPoint_l1RowPenalty_of_isBSkPoint`: $\mathrm{BS}_k$-points satisfy
  `IsBlockNecessaryPoint` (`\label{eq:necessary}`) under local Lipschitz qualification.
* `isCoupledABSkPoint_of_isCriticalPoint`, `isBlockNecessaryPoint_of_isCriticalPoint`:
  critical points imply coupled and block-$k$ necessary stationarity.
* `isCriticalPoint_of_isCoupledABSkPoint`, `isCoupledABSkPoint_iff_isCriticalPoint`,
  `isBlockNecessaryPoint_self_iff_isCriticalPoint`,
  `isCriticalPoint_of_isBlockNecessaryPoint_of_subsingleton`,
  `isBlockNecessaryPoint_zero_iff_isCriticalPoint`: coupled, full-block, and smooth Theorem 3.8(a)
  equivalences.
* `counterexample_theorem_relation_c_k_eq_one`, `counterexample_theorem_relation_c_l1_spca`:
  sharpness at $k = 1$ on $\mathrm{St}(2, 1)$ and rational $\ell_1$-SPCA counterexample on
  $\mathrm{St}(3, 2)$ refuting active Theorem 3.8(a) (`L733`) under strict Assumption
  ($\mathbb{A}$sm-ii) $\ell_1$ penalty (`L268`).

## Source correspondence

Corresponds to `iclr2026_conference.tex` (`arXiv:2304.03641v4`),
Section 3 (`\label{theorem:relation}`, `L733`) and Appendix F.3 (`\label{app:theorem:relation}`,
`L2791–2806`, `\label{eq:necessary}`, `L2793`).

## Source notes

* In Appendix `\label{app:theorem:relation}` (`L2791–2793`), passing from
  $I_k \in \arg\min_{V \in \mathrm{St}(k,k)} \mathcal{K}(V; X, \mathcal{B})$ to `(14)`
  (`\label{eq:necessary}`, `L2793`) invokes a subdifferential chain rule; we prove this step
  under local Lipschitz qualification on `hReal`
  (`isBlockNecessaryPoint_of_isBSkPoint_of_locallyLipschitz`).
* In active Theorem 3.8(a) (`\label{theorem:relation}`, `L733`) and Appendix
  `\label{app:theorem:relation}` (`L2791–2806`, applying `\label{eq:WWW}` to
  `\label{eq:necessary}`, `L2793`), the argument treats the subgradient
  $G_{\mathcal{B}} \in \partial F(X)$ as independent of $\mathcal{B}$. When $2 \le k < n$ and
  $\partial F(X)$ is multi-valued, an explicit rational $\ell_1$-SPCA instance on
  $\mathrm{St}(3, 2)$ satisfying strict Assumption ($\mathbb{A}$sm-ii) (`L268`) is an exact
  $\mathrm{BS}_2$-point and satisfies `IsBlockNecessaryPoint`, yet neither `IsCoupledABSkPoint`
  nor `IsCriticalPoint` holds (`counterexample_theorem_relation_c_l1_spca`). Equivalence holds
  for coupled subgradients (`isCoupledABSkPoint_iff_isCriticalPoint`), when $k = n$
  (`isBlockNecessaryPoint_self_iff_isCriticalPoint`), or when $\partial F(X)$ is single-valued
  (`isCriticalPoint_of_isBlockNecessaryPoint_of_subsingleton`,
  `isBlockNecessaryPoint_zero_iff_isCriticalPoint`).
-/

public section

open Filter Set
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Topology Kronecker NNReal Pointwise

namespace Papers.arxiv_2304_03641

attribute [local instance] Matrix.frobeniusInnerProductSpace

/-! ### 1. Exact-to-Necessary Stationarity ($\mathrm{BS}_k \subseteq \text{eq:necessary}$) -/

section ExactToNecessary

private lemma real_inner_eq_trace_transpose_mul {m p : ℕ} (A B : Matrix (Fin m) (Fin p) ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (g : ι → ℝ) :
    ((∑ i ∈ s, g i : ℝ) : EReal) = ∑ i ∈ s, (g i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

private lemma innerLimitingSubdiff_const_mul_infDist_subset_normalCone {k : ℕ} {C : ℝ}
    (hC : 0 ≤ C) :
    VariationalAnalysis.innerLimitingSubdiff
      (fun V : Matrix (Fin k) (Fin k) ℝ ↦
        ((C * Metric.infDist V (Matrix.stiefelMatrixSet (Fin k) (Fin k)) : ℝ) : EReal)) 1 ⊆
      VariationalAnalysis.innerLimitingNormalCone
        (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1 := by
  let e := euclMatLIE k k
  set Ω := Matrix.stiefelMatrixSet (Fin k) (Fin k)
  set S : Set (EuclideanSpace ℝ (Fin k × Fin k)) := e ⁻¹' Ω
  have hS_closed : IsClosed S :=
    (Matrix.isClosed_stiefelMatrixSet (Fin k) (Fin k)).preimage e.continuous
  have h1S : e.symm 1 ∈ S := by
    change e (e.symm 1) ∈ Ω; rw [e.apply_symm_apply]; exact Matrix.isOrthonormalCols_one
  intro G₂ hG₂
  rw [innerLimitingSubdiff_comp_euclMatLIE_iff] at hG₂
  rw [innerLimitingNormalCone_comp_euclMatLIE_iff]
  have him : e '' S = Ω := e.toEquiv.image_preimage Ω
  have hcomp : ((fun V : Matrix (Fin k) (Fin k) ℝ ↦ ((C * Metric.infDist V Ω : ℝ) : EReal)) ∘
      e) = fun u ↦ ((C * Metric.infDist u S : ℝ) : EReal) := by
    funext u; dsimp only [Function.comp_apply]; rw [← him, Metric.infDist_image e.isometry]
  rw [hcomp, VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hG₂
  rcases hG₂ with ⟨_, _, Vseq, dseq, hd_fre, hV_tend, _, hd_tend⟩
  choose Useq hU_mem hVU_dist hVU_norm using fun m : ℕ ↦
    VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hS_closed ⟨e.symm 1, h1S⟩
      (Vseq m)
  have hU_tend : Tendsto Useq atTop (𝓝 (e.symm 1)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hV_tend ⊢
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ ?_) (by simpa using hV_tend.const_mul 2)
    have hinf : Metric.infDist (Vseq m) S ≤ dist (Vseq m) (e.symm 1) :=
      Metric.infDist_le_dist_of_mem h1S
    have htri := dist_triangle (Useq m) (Vseq m) (e.symm 1)
    rw [dist_comm (Useq m) (Vseq m), dist_eq_norm (Vseq m) (Useq m), hVU_dist m] at htri
    linarith
  have hd_norm : ∀ m : ℕ, dseq m ∈ VariationalAnalysis.innerFrechetNormalCone S (Useq m) := by
    intro m
    by_cases hEq : Vseq m = Useq m
    · rw [VariationalAnalysis.mem_innerFrechetNormalCone_iff_exists_pos]
      refine ⟨hU_mem m, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, hball⟩ :=
        (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp (hd_fre m)).2.2 ε hε
      refine ⟨δ, hδ, fun Y hY hYU ↦ ?_⟩
      have hstep := hball Y (hEq.symm ▸ hYU)
      rw [hEq, Metric.infDist_zero_of_mem (hU_mem m), Metric.infDist_zero_of_mem hY, mul_zero,
        EReal.toReal_coe, EReal.coe_le_coe_iff] at hstep
      linarith
    · set w := Vseq m - Useq m
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hEq)
      let g₀ : EuclideanSpace ℝ (Fin k × Fin k) := (C / ‖w‖) • w
      have hd_eq : dseq m = g₀ := by
        by_contra hne
        set v := dseq m - g₀
        have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
        obtain ⟨δ, hδ, hball⟩ := (VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos.mp
          (hd_fre m)).2.2 (‖v‖ / 4) (by positivity)
        set t : ℝ := min (min (δ / (2 * ‖v‖)) (‖w‖ / (2 * ‖v‖))) (‖w‖ / (4 * (C + 1)))
        have ht_pos : 0 < t := by positivity
        let Δ := t • v
        have hΔ_norm : ‖Δ‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have hΔ_δ : ‖(Vseq m + Δ) - Vseq m‖ < δ := by
          have ht_δ : t * (2 * ‖v‖) ≤ δ :=
            (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_left _ _))
          rw [add_sub_cancel_left, hΔ_norm]
          linarith [ht_δ, mul_pos ht_pos hv_pos]
        have hlow := hball (Vseq m + Δ) hΔ_δ
        rw [add_sub_cancel_left, ← hVU_dist m, EReal.toReal_coe, EReal.coe_le_coe_iff] at hlow
        have hΔ_w : ‖Δ‖ ≤ ‖w‖ / 2 := by
          have ht_w : t * (2 * ‖v‖) ≤ ‖w‖ :=
            (le_div_iff₀ (by positivity)).mp ((min_le_left _ _).trans (min_le_right _ _))
          linarith
        have hupper_w : ‖w + Δ‖ ≤ ‖w‖ + ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖) := by
          set b := ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖)
          have hb_ge : -‖Δ‖ ≤ ⟪w, Δ⟫_ℝ / ‖w‖ := by
            rw [le_div_iff₀ hw_pos]; linarith [(abs_le.mp (abs_real_inner_le_norm w Δ)).1]
          have hpos_rhs : 0 ≤ ‖w‖ + b := by
            dsimp [b]; linarith [show 0 ≤ ‖Δ‖ ^ 2 / (2 * ‖w‖) by positivity]
          have hle_b : ‖w + Δ‖ ≤ ‖w‖ + b := (sq_le_sq₀ (norm_nonneg _) hpos_rhs).mp <| by
            have hid : (‖w‖ + b) ^ 2 = ‖w + Δ‖ ^ 2 + b ^ 2 := by
              rw [norm_add_sq_real]; dsimp [b]; field_simp [hw_pos.ne']; ring
            linarith [sq_nonneg b]
          dsimp only [b] at hle_b; linarith
        have hinf_up : C * Metric.infDist (Vseq m + Δ) S ≤
            C * ‖w‖ + ⟪g₀, Δ⟫_ℝ + (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 := by
          have h1 : Metric.infDist (Vseq m + Δ) S ≤ ‖w + Δ‖ := by
            have hd := Metric.infDist_le_dist_of_mem (hU_mem m) (x := Vseq m + Δ)
            rwa [dist_eq_norm, show Vseq m + Δ - Useq m = w + Δ by dsimp [w]; abel] at hd
          have h2 := mul_le_mul_of_nonneg_left (h1.trans hupper_w) hC
          have hg₀Δ : ⟪g₀, Δ⟫_ℝ = C * (⟪w, Δ⟫_ℝ / ‖w‖) := by
            dsimp [g₀]; rw [real_inner_smul_left]; ring
          linarith [show C * (‖w‖ + ⟪w, Δ⟫_ℝ / ‖w‖ + ‖Δ‖ ^ 2 / (2 * ‖w‖)) =
            C * ‖w‖ + C * (⟪w, Δ⟫_ℝ / ‖w‖) + (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 by ring]
        have hdiff_in : ⟪dseq m, Δ⟫_ℝ - ⟪g₀, Δ⟫_ℝ = t * ‖v‖ ^ 2 := by
          rw [← inner_sub_left]; change ⟪v, t • v⟫_ℝ = t * ‖v‖ ^ 2
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        have ht_small : (C / (2 * ‖w‖)) * t ≤ 1 / 4 := by
          have h1 : t * (4 * (C + 1)) ≤ ‖w‖ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
        have hquad_small : (C / (2 * ‖w‖)) * ‖Δ‖ ^ 2 ≤ (1 / 4 : ℝ) * (t * ‖v‖ ^ 2) := by
          rw [hΔ_norm, show (C / (2 * ‖w‖)) * (t * ‖v‖) ^ 2 =
            ((C / (2 * ‖w‖)) * t) * (t * ‖v‖ ^ 2) by ring]
          exact mul_le_mul_of_nonneg_right ht_small (by positivity)
        have hlin_err : (‖v‖ / 4) * ‖Δ‖ = (1 / 4 : ℝ) * (t * ‖v‖ ^ 2) := by rw [hΔ_norm]; ring
        have hpos_tv : 0 < t * ‖v‖ ^ 2 := by positivity
        linarith
      rw [hd_eq]
      exact VariationalAnalysis.smul_mem_innerFrechetNormalCone (div_nonneg hC hw_pos.le)
        (hVU_norm m)
  exact VariationalAnalysis.mem_innerLimitingNormalCone_iff_exists_seq.mpr
    ⟨Useq, dseq, hU_mem, hU_tend, hd_tend, hd_norm⟩

private lemma isCriticalPoint_of_isMinOn_locallyLipschitz {k : ℕ}
    {Jreal : Matrix (Fin k) (Fin k) ℝ → ℝ} (hLip : LocallyLipschitz Jreal)
    (hmin : IsMinOn (fun V ↦ (Jreal V : EReal)) (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1) :
    IsCriticalPoint (fun V ↦ (Jreal V : EReal)) 1 := by
  let e := euclMatLIE k k
  set Ω := Matrix.stiefelMatrixSet (Fin k) (Fin k)
  set S : Set (EuclideanSpace ℝ (Fin k × Fin k)) := e ⁻¹' Ω
  have h1_mem : (1 : Matrix (Fin k) (Fin k) ℝ) ∈ Ω := Matrix.isOrthonormalCols_one
  have h1S : e.symm 1 ∈ S := by
    change e (e.symm 1) ∈ Ω; rw [e.apply_symm_apply]; exact h1_mem
  have hS_closed : IsClosed S :=
    (Matrix.isClosed_stiefelMatrixSet (Fin k) (Fin k)).preimage e.continuous
  have hLipE : LocallyLipschitz (Jreal ∘ e) := hLip.comp e.lipschitzWith.locallyLipschitz
  obtain ⟨Kf, r₀, hr₀, hLipBall⟩ :=
    (hLipE.locallyLipschitzAt (e.symm 1)).exists_ball_lipschitzOnWith
  let dΩ : Matrix (Fin k) (Fin k) ℝ → ℝ := fun V ↦ (Kf : ℝ) * Metric.infDist V Ω
  have hloc_min : IsLocalMin (fun u ↦ ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)) (e.symm 1) := by
    filter_upwards [Metric.ball_mem_nhds (e.symm 1) (show 0 < r₀ / 3 by positivity)] with u hu
    obtain ⟨uU, huU_mem, hVU, _⟩ :=
      VariationalAnalysis.exists_mem_innerFrechetNormalCone_of_isClosed hS_closed ⟨e.symm 1, h1S⟩ u
    have hu_norm : ‖u - e.symm 1‖ < r₀ / 3 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hu
    have hVU_le : ‖u - uU‖ ≤ ‖u - e.symm 1‖ := by
      rw [hVU]; simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem h1S (x := u)
    have huU_ball : uU ∈ Metric.ball (e.symm 1) r₀ := by
      have htri : ‖uU - e.symm 1‖ ≤ ‖u - uU‖ + ‖u - e.symm 1‖ := by
        simpa [norm_sub_rev uU u] using norm_sub_le_norm_sub_add_norm_sub uU u (e.symm 1)
      exact Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hu_ball : u ∈ Metric.ball (e.symm 1) r₀ :=
      Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
    have hlip_UV := hLipBall.dist_le_mul uU huU_ball u hu_ball
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev uU u, hVU] at hlip_UV
    dsimp only [Function.comp_apply] at hlip_UV
    have hmin_U : Jreal 1 ≤ Jreal (e uU) :=
      EReal.coe_le_coe_iff.mp (isMinOn_iff.mp hmin (e uU) huU_mem)
    have him : e '' S = Ω := e.toEquiv.image_preimage Ω
    have hinf_eq : Metric.infDist (e u) Ω = Metric.infDist u S := by
      rw [← him, Metric.infDist_image e.isometry]
    change ((Jreal (e (e.symm 1)) + dΩ (e (e.symm 1)) : ℝ) : EReal) ≤
      ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)
    rw [e.apply_symm_apply, EReal.coe_le_coe_iff]
    simp only [dΩ, Metric.infDist_zero_of_mem h1_mem, mul_zero, add_zero, hinf_eq]
    linarith [(abs_le.mp hlip_UV).2]
  have h0_lim : (0 : EuclideanSpace ℝ (Fin k × Fin k)) ∈
      VariationalAnalysis.innerLimitingSubdiff
        (fun u ↦ ((Jreal (e u) + dΩ (e u) : ℝ) : EReal)) (e.symm 1) := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff, map_zero]
    exact VariationalAnalysis.zero_mem_limitingSubdiff_of_isLocalMin
      (EReal.coe_ne_bot _) (EReal.coe_ne_top _) hloc_min
  have hLipJ_at : VariationalAnalysis.IsLocallyLipschitzAt (Jreal ∘ e) (e.symm 1) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp (hLipE.locallyLipschitzAt _)
  have hLipD : LocallyLipschitz dΩ := by
    refine (LipschitzWith.of_dist_le_mul (K := Kf) fun A B ↦ ?_).locallyLipschitz
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg Kf.coe_nonneg]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.dist_eq] using (Metric.lipschitz_infDist_pt Ω).dist_le_mul A B)
      Kf.coe_nonneg
  have hLipD_at : VariationalAnalysis.IsLocallyLipschitzAt (dΩ ∘ e) (e.symm 1) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
      ((hLipD.comp e.lipschitzWith.locallyLipschitz).locallyLipschitzAt _)
  obtain ⟨u₁, hu₁, u₂, hu₂, hsum0⟩ := Set.mem_add.mp
    (VariationalAnalysis.innerLimitingSubdiff_add_subset_of_isLocallyLipschitzAt
      hLipJ_at hLipD_at h0_lim)
  have hG₁ : e u₁ ∈ VariationalAnalysis.innerLimitingSubdiff (fun V ↦ (Jreal V : EReal)) 1 :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff (fun V ↦ (Jreal V : EReal)) 1 (e u₁)).mpr
      (by rwa [e.symm_apply_apply])
  have hG₂ : e u₂ ∈ VariationalAnalysis.innerLimitingSubdiff (fun V ↦ (dΩ V : EReal)) 1 :=
    (innerLimitingSubdiff_comp_euclMatLIE_iff (fun V ↦ (dΩ V : EReal)) 1 (e u₂)).mpr
      (by rwa [e.symm_apply_apply])
  have hG₂_norm := innerLimitingSubdiff_const_mul_infDist_subset_normalCone Kf.coe_nonneg hG₂
  have hsum : e u₁ + e u₂ = 0 := by rw [← map_add, hsum0, map_zero]
  exact (isCriticalPoint_iff_mem_innerLimitingSubdiff_add_normal _ h1_mem).mpr
    ⟨e u₁, hG₁, e u₂, hG₂_norm, hsum⟩

private lemma locallyLipschitz_rowSepReal {m r : ℕ} {hReal : (Fin r → ℝ) → ℝ}
    (hLip : LocallyLipschitz hReal) :
    LocallyLipschitz (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ ∑ i : Fin m, hReal (Z i)) := by
  have hrow : ∀ i : Fin m, LocallyLipschitz (fun Z : Matrix (Fin m) (Fin r) ℝ ↦ hReal (Z i)) := by
    intro i
    refine hLip.comp (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ ?_).locallyLipschitz
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp_rw [← sq]
    have h1 : ((A - B) i j) ^ 2 ≤ ∑ l : Fin r, ((A - B) i l) ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ sq_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun l _ ↦ sq_nonneg _)
      (Finset.mem_univ i))
  classical
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using (LocallyLipschitz.const (0 : ℝ))
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hrow a).add ih

private lemma mem_innerLimitingSubdiff_obcdExact_one_iff {n r k : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    (Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ) (θ : ℝ)
    (Gsub : Matrix (Fin k) (Fin k) ℝ) :
    Gsub ∈ VariationalAnalysis.innerLimitingSubdiff
        (obcdExactERealObj gradfX hRow X B Q θ) 1 ↔
      (euclMatLIE k k).symm (Gsub - (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B) ∈
        VariationalAnalysis.innerLimitingSubdiff
          (fun u ↦ rowSepPenalty hRow (euclMatLIE k k u * ((blockIndMat B)ᵀ * X)))
          ((euclMatLIE k k).symm 1) := by
  let e := euclMatLIE k k
  let M : Matrix (Fin k) (Fin k) ℝ := (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B
  let g₁ : EuclideanSpace ℝ (Fin k × Fin k) → ℝ := fun u ↦
    (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) (e u - 1) + ⟪e u - 1, M⟫_ℝ
  obtain ⟨hcd_q₁, hfd_q₁⟩ := contDiff_and_hasFDerivAt_weightedNormSq_sub_one (Q + θ • 1)
  obtain ⟨hcd_lin, hfd_lin⟩ := contDiff_and_hasFDerivAt_inner_sub_one M
  have hcd_g₁ : ContDiff ℝ 1 g₁ := (contDiff_const.mul hcd_q₁).add hcd_lin
  have hfd_g₁ : HasFDerivAt g₁ (innerSL ℝ (e.symm M)) (e.symm 1) :=
    ((hfd_q₁.const_mul (1 / 2 : ℝ)).add hfd_lin).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by dsimp only [e]; simp)
  have heq₁ : (obcdExactERealObj gradfX hRow X B Q θ) ∘ e =
      fun u ↦ rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X)) + (g₁ u : EReal) :=
    funext fun u ↦ obcdExactERealObj_def _ _ _ _ _ _ (e u)
  rw [innerLimitingSubdiff_comp_euclMatLIE_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    heq₁, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun u ↦ rowSepPenalty hRow (e u * ((blockIndMat B)ᵀ * X))) hcd_g₁.contDiffAt,
    hfd_g₁.fderiv]
  dsimp only [e, M]
  rw [← map_sub, ← LinearIsometryEquiv.map_sub, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff]

/-- Exact-to-necessary block stationarity for Theorem 3.8(a) (`\label{theorem:relation}`, `L733`,
and Appendix `\label{app:theorem:relation}`, `L2791–2793`, `\label{eq:necessary}`, in
`iclr2026_conference.tex`, `arXiv:2304.03641v4`) under local
Lipschitz qualification on `hReal`: every $\mathrm{BS}_k$-point satisfies
`IsBlockNecessaryPoint`. -/
theorem isBlockNecessaryPoint_of_isBSkPoint_of_locallyLipschitz {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf)
    {hReal : (Fin r → ℝ) → ℝ} (hLip : LocallyLipschitz hReal)
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ}
    (hBS : IsBSkPoint k (gradf X) (fun z ↦ (hReal z : EReal)) Q θ X) :
    IsBlockNecessaryPoint k f (fun z ↦ (hReal z : EReal)) X := by
  let e := euclMatLIE k k
  let eNR := euclMatLIE n r
  set hRow : (Fin r → ℝ) → EReal := fun z ↦ (hReal z : EReal)
  rcases isBSkPoint_iff.mp hBS with ⟨hX, hmin⟩
  refine isBlockNecessaryPoint_iff.mpr ⟨hX, fun B hB ↦ ?_⟩
  let B₀ := B.toEmbedding
  let Jreal : Matrix (Fin k) (Fin k) ℝ → ℝ := fun V ↦
    (∑ i : Fin k, hReal ((V * ((blockIndMat B₀)ᵀ * X)) i)) +
      ((1 / 2 : ℝ) * weightedNormSq (Q B + θ • 1) (V - 1) +
        ⟪V - 1, (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀⟫_ℝ)
  have hJ_eq : obcdExactERealObj (gradf X) hRow X B₀ (Q B) θ =
      fun V ↦ (Jreal V : EReal) := by
    ext V; rw [obcdExactERealObj_def, rowSepPenalty_def, ← coe_finset_sum_ereal, ← EReal.coe_add]
  have hmul_lip : LocallyLipschitz
      (fun V : Matrix (Fin k) (Fin k) ℝ ↦ V * ((blockIndMat B₀)ᵀ * X)) := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨‖(blockIndMat B₀)ᵀ * X‖,
      norm_nonneg _⟩) fun V₁ V₂ ↦ ?_).locallyLipschitz
    rw [dist_eq_norm, dist_eq_norm, ← Matrix.sub_mul, mul_comm]
    exact Matrix.frobenius_norm_mul (V₁ - V₂) _
  obtain ⟨hcd_q, _⟩ := contDiff_and_hasFDerivAt_weightedNormSq_sub_one (Q B + θ • 1)
  obtain ⟨hcd_lin, _⟩ := contDiff_and_hasFDerivAt_inner_sub_one
    ((blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀)
  have hquad_lip : LocallyLipschitz (fun V : Matrix (Fin k) (Fin k) ℝ ↦
      (1 / 2 : ℝ) * weightedNormSq (Q B + θ • 1) (V - 1) +
        ⟪V - 1, (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀⟫_ℝ) := by
    have hcd : ContDiff ℝ 1 (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
        (1 / 2 : ℝ) * weightedNormSq (Q B + θ • 1) (euclMatLIE k k u - 1) +
          ⟪euclMatLIE k k u - 1,
            (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀⟫_ℝ) :=
      (contDiff_const.mul hcd_q).add hcd_lin
    have heq : (fun V : Matrix (Fin k) (Fin k) ℝ ↦
        (1 / 2 : ℝ) * weightedNormSq (Q B + θ • 1) (V - 1) +
          ⟪V - 1, (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀⟫_ℝ) =
        (fun u ↦ (1 / 2 : ℝ) * weightedNormSq (Q B + θ • 1) (euclMatLIE k k u - 1) +
          ⟪euclMatLIE k k u - 1,
            (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀⟫_ℝ) ∘
          (euclMatLIE k k).symm := funext fun V ↦ by simp
    rw [heq]
    exact hcd.locallyLipschitz.comp (euclMatLIE k k).symm.lipschitzWith.locallyLipschitz
  have hLipJ : LocallyLipschitz Jreal :=
    ((locallyLipschitz_rowSepReal hLip).comp hmul_lip).add hquad_lip
  have hc : IsCriticalPoint (obcdExactERealObj (gradf X) hRow X B₀ (Q B) θ) 1 := by
    rw [hJ_eq]
    exact isCriticalPoint_of_isMinOn_locallyLipschitz hLipJ (hJ_eq ▸ hmin B hB)
  rcases mem_riemSubdiff_iff.mp (isCriticalPoint_iff.mp hc).2 with ⟨Gsub, hGsub, h0⟩
  rw [Matrix.one_mul, Matrix.mul_one] at h0
  rw [mem_innerLimitingSubdiff_obcdExact_one_iff] at hGsub
  let M : Matrix (Fin k) (Fin k) ℝ := (blockIndMat B₀)ᵀ * (gradf X * Xᵀ) * blockIndMat B₀
  let rowFull : Matrix (Fin n) (Fin r) ℝ → ℝ := fun Y ↦ ∑ a : Fin n, hReal (Y a)
  have hpen_full : rowSepPenalty hRow = fun Y ↦ (rowFull Y : EReal) := by
    ext Y; rw [rowSepPenalty_def, ← coe_finset_sum_ereal]
  set cCompl : ℝ := ∑ a : Fin n with a ∉ Set.range B₀, hReal (X a)
  have hblock_comp : (fun u : EuclideanSpace ℝ (Fin k × Fin k) ↦
      rowSepPenalty hRow (e u * ((blockIndMat B₀)ᵀ * X))) =
      fun u ↦ (((rowFull ∘ eNR) (eNR.symm (blockUpdate X B₀ (e u))) : EReal) +
        ((-cCompl : ℝ) : EReal)) := by
    ext u
    dsimp only [Function.comp_apply]
    rw [eNR.apply_symm_apply]
    have hsp := rowSepPenalty_blockUpdate hRow X B₀ (e u)
    have hc_eq : complRowPenalty hRow X B₀ = (cCompl : EReal) := by
      rw [complRowPenalty_def, ← coe_finset_sum_ereal]
    have hreal : (rowSepPenalty hRow (e u * ((blockIndMat B₀)ᵀ * X))) =
        ((∑ i : Fin k, hReal ((e u * ((blockIndMat B₀)ᵀ * X)) i) : ℝ) : EReal) := by
      rw [rowSepPenalty_def, ← coe_finset_sum_ereal]
    rw [hpen_full, hc_eq, hreal, ← EReal.coe_add] at hsp
    rw [hreal, ← EReal.coe_add]; congr 1; linarith [EReal.coe_injective hsp]
  rw [hblock_comp, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
      (φ := fun u ↦ ((rowFull ∘ eNR) (eNR.symm (blockUpdate X B₀ (e u))) : EReal))
      contDiffAt_const,
    fderiv_const_apply, sub_zero, ← VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hGsub
  have hLipFull : VariationalAnalysis.IsLocallyLipschitzAt (rowFull ∘ euclMatLIE n r)
      ((euclMatLIE n r).symm (blockUpdate X B₀ (euclMatLIE k k ((euclMatLIE k k).symm 1)))) :=
    VariationalAnalysis.locallyLipschitzAt_iff_isLocallyLipschitzAt.mp
      (((locallyLipschitz_rowSepReal hLip).comp
        eNR.lipschitzWith.locallyLipschitz).locallyLipschitzAt _)
  change (euclMatLIE k k).symm (Gsub - M) ∈
    VariationalAnalysis.innerLimitingSubdiff
      (fun u ↦ ((rowFull ∘ euclMatLIE n r)
        ((euclMatLIE n r).symm (blockUpdate X B₀ ((euclMatLIE k k) u))) : EReal))
      ((euclMatLIE k k).symm 1) at hGsub
  obtain ⟨uH, huH, hAdj⟩ :=
    VariationalAnalysis.innerLimitingSubdiff_comp_subset_of_hasStrictFDerivAt
      (f := rowFull ∘ euclMatLIE n r)
      (G := fun u ↦ (euclMatLIE n r).symm (blockUpdate X B₀ (euclMatLIE k k u)))
      hLipFull (hasStrictFDerivAt_blockUpdate_eucl X B₀) hGsub
  have hHmat : eNR uH ∈ VariationalAnalysis.innerLimitingSubdiff (rowSepPenalty hRow) X := by
    apply (innerLimitingSubdiff_comp_euclMatLIE_iff (rowSepPenalty hRow) X (eNR uH)).mpr
    rw [eNR.symm_apply_apply]
    have hcomp_eq : rowSepPenalty hRow ∘ eNR = fun w ↦ ((rowFull ∘ eNR) w : EReal) := by
      ext w; rw [Function.comp_apply, Function.comp_apply, hpen_full]
    rw [hcomp_eq]
    dsimp only [e, eNR] at huH ⊢
    rw [LinearIsometryEquiv.apply_symm_apply, blockUpdate_one] at huH
    exact huH
  let G := gradf X + eNR uH
  have hG_mem : G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X := by
    rw [mem_innerLimitingSubdiff_compositeObj_iff hf]
    simpa only [G, add_sub_cancel_left] using hHmat
  have hAdj_mat := congrArg (euclMatLIE k k) hAdj
  rw [(euclMatLIE k k).apply_symm_apply] at hAdj_mat
  have hAdj_eval : (blockIndMat B₀)ᵀ * (eNR uH * Xᵀ) * blockIndMat B₀ = Gsub - M := by
    have h1 := adjoint_blockUpdateLin X B₀ (eNR uH)
    rw [eNR.symm_apply_apply] at h1; rw [← h1, hAdj_mat]
  have hGsub_eq : Gsub = (blockIndMat B₀)ᵀ * (G * Xᵀ) * blockIndMat B₀ := by
    rw [show Gsub = M + (Gsub - M) by abel, ← hAdj_eval]; dsimp only [M, G]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  refine ⟨G, hG_mem, ?_⟩
  rw [hGsub_eq] at h0
  have htr : ((blockIndMat B₀)ᵀ * (G * Xᵀ) * blockIndMat B₀)ᵀ =
      (blockIndMat B₀)ᵀ * (X * Gᵀ) * blockIndMat B₀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [htr] at h0; simpa only [B₀, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using h0

private lemma locallyLipschitz_l1Real {r : ℕ} (lam : ℝ) :
    LocallyLipschitz (fun z : Fin r → ℝ ↦ lam * ∑ j : Fin r, |z j|) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|lam| * r, by positivity⟩)
    fun z₁ z₂ ↦ ?_).locallyLipschitz
  simp only [Real.dist_eq]
  rw [← mul_sub, abs_mul, ← Finset.sum_sub_distrib]
  calc |lam| * |∑ j : Fin r, (|z₁ j| - |z₂ j|)|
      ≤ |lam| * ∑ j : Fin r, |(|z₁ j| - |z₂ j|)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
    _ ≤ |lam| * ∑ _j : Fin r, dist z₁ z₂ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg _)
        exact (abs_abs_sub_abs_le_abs_sub (z₁ j) (z₂ j)).trans (dist_le_pi_dist z₁ z₂ j)
    _ = (|lam| * r) * dist z₁ z₂ := by simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Specialization of `isBlockNecessaryPoint_of_isBSkPoint_of_locallyLipschitz` to the
$\ell_1$-SPCA row penalty `l1RowPenalty lam`: every $\mathrm{BS}_k$-point satisfies
`IsBlockNecessaryPoint`. -/
theorem isBlockNecessaryPoint_l1RowPenalty_of_isBSkPoint {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf) (lam : ℝ)
    {Q : Fin k ↪o Fin n → Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} {θ : ℝ}
    {X : Matrix (Fin n) (Fin r) ℝ}
    (hBS : IsBSkPoint k (gradf X) (l1RowPenalty lam) Q θ X) :
    IsBlockNecessaryPoint k f (l1RowPenalty lam) X := by
  have hl1 : l1RowPenalty lam = fun z : Fin r → ℝ ↦ ((lam * ∑ j : Fin r, |z j| : ℝ) : EReal) :=
    funext (l1RowPenalty_def lam)
  rw [hl1] at hBS ⊢
  exact isBlockNecessaryPoint_of_isBSkPoint_of_locallyLipschitz hf (locallyLipschitz_l1Real lam) hBS

end ExactToNecessary

/-! ### 2. Block-$k$ Necessary Conditions vs Critical Points (Theorem 3.8(a)) and Sharpness -/

section CriticalRelations

/-- Every Stiefel critical point of `compositeObj f hRow` satisfies coupled-subgradient
block-$k$ stationarity (`IsCoupledABSkPoint`), corresponding to the critical-point implication
in Theorem 3.8(a) (`\label{theorem:relation}`, `L733`) and Appendix `\label{app:theorem:relation}`
(`L2791–2806`, `\label{eq:necessary}`, `L2793`) in
`iclr2026_conference.tex` (`arXiv:2304.03641v4`). -/
theorem isCoupledABSkPoint_of_isCriticalPoint {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ} {hRow : (Fin r → ℝ) → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ}
    (hcrit : IsCriticalPoint (compositeObj f hRow) X) :
    IsCoupledABSkPoint k f hRow X := by
  rcases isCriticalPoint_iff.mp hcrit with ⟨hX, h0⟩
  rcases mem_riemSubdiff_iff.mp h0 with ⟨G, hG, hG0⟩
  have hXtX : Xᵀ * X = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  have hG_eq : G = X * Gᵀ * X := sub_eq_zero.mp hG0
  have hGt_eq : Gᵀ = Xᵀ * G * Xᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose hG_eq
  have hsym : Xᵀ * G = Gᵀ * X := by
    calc Xᵀ * G = Xᵀ * (X * Gᵀ * X) := by nth_rw 1 [hG_eq]
      _ = Gᵀ * X := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hXtX, Matrix.one_mul]
  have hskew : G * Xᵀ - X * Gᵀ = 0 := by
    rw [show G * Xᵀ = X * (Gᵀ * X) * Xᵀ by nth_rw 1 [hG_eq]; simp only [Matrix.mul_assoc],
      show X * Gᵀ = X * (Xᵀ * G) * Xᵀ by nth_rw 1 [hGt_eq]; simp only [Matrix.mul_assoc],
      hsym, sub_self]
  refine isCoupledABSkPoint_iff.mpr ⟨hX, G, hG, fun B _ ↦ ?_⟩
  rw [hskew, Matrix.mul_zero, Matrix.zero_mul]

/-- Every Stiefel critical point of `compositeObj f hRow` satisfies the block-$k$ necessary
condition `IsBlockNecessaryPoint` (`\label{eq:necessary}`, `L2793`, Theorem 3.8(a) `L733`,
Appendix `\label{app:theorem:relation}` `L2791–2806` in
`iclr2026_conference.tex`, `arXiv:2304.03641v4`). -/
theorem isBlockNecessaryPoint_of_isCriticalPoint {n r k : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ} {hRow : (Fin r → ℝ) → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ}
    (hcrit : IsCriticalPoint (compositeObj f hRow) X) :
    IsBlockNecessaryPoint k f hRow X :=
  (isCoupledABSkPoint_of_isCriticalPoint hcrit).isBlockNecessaryPoint

private lemma isCriticalPoint_of_skew_zero {n r : ℕ} {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X G : Matrix (Fin n) (Fin r) ℝ}
    (hX : X ∈ Matrix.stiefelMatrixSet (Fin n) (Fin r))
    (hG : G ∈ VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X)
    (hskew : G * Xᵀ - X * Gᵀ = 0) : IsCriticalPoint (compositeObj f hRow) X := by
  have hXtX : Xᵀ * X = 1 :=
    Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hX)
  have h0 : G - X * Gᵀ * X = 0 := by
    calc G - X * Gᵀ * X = G * (Xᵀ * X) - X * Gᵀ * X := by rw [hXtX, Matrix.mul_one]
      _ = (G * Xᵀ - X * Gᵀ) * X := by simp only [Matrix.sub_mul, Matrix.mul_assoc]
      _ = 0 := by rw [hskew, Matrix.zero_mul]
  exact isCriticalPoint_iff.mpr ⟨hX, mem_riemSubdiff_iff.mpr ⟨G, hG, h0⟩⟩

/-- Coupled-subgradient block-$k$ stationarity `IsCoupledABSkPoint` implies `IsCriticalPoint` for
`2 ≤ k ≤ n` (Theorem 3.8(a), `\label{theorem:relation}`, `L733`, and Appendix
`\label{app:theorem:relation}`, `L2791–2806`, `\label{eq:necessary}`, `L2793`, in
`iclr2026_conference.tex`, `arXiv:2304.03641v4`). -/
theorem isCriticalPoint_of_isCoupledABSkPoint {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ} {hRow : (Fin r → ℝ) → EReal}
    {X : Matrix (Fin n) (Fin r) ℝ}
    (hC : IsCoupledABSkPoint k f hRow X) :
    IsCriticalPoint (compositeObj f hRow) X := by
  rcases isCoupledABSkPoint_iff.mp hC with ⟨hX, G, hG, hall⟩
  exact isCriticalPoint_of_skew_zero hX hG (eq_zero_of_forall_blockIndMat_mul_eq_zero hk hkn hall)

/-- Exact equivalence (Theorem 3.8(a), `\label{theorem:relation}`, `L733`, and Appendix
`\label{app:theorem:relation}`, `L2791–2806`, `\label{eq:necessary}`, `L2793`) between
`IsCoupledABSkPoint` and `IsCriticalPoint` for `2 ≤ k ≤ n`. -/
theorem isCoupledABSkPoint_iff_isCriticalPoint {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    IsCoupledABSkPoint k f hRow X ↔ IsCriticalPoint (compositeObj f hRow) X :=
  ⟨isCriticalPoint_of_isCoupledABSkPoint hk hkn, isCoupledABSkPoint_of_isCriticalPoint⟩

/-- Full-block specialization (`k = n`): `IsBlockNecessaryPoint` is unconditionally equivalent to
`IsCriticalPoint (compositeObj f hRow) X`. -/
theorem isBlockNecessaryPoint_self_iff_isCriticalPoint {n r : ℕ}
    (f : Matrix (Fin n) (Fin r) ℝ → ℝ) (hRow : (Fin r → ℝ) → EReal)
    (X : Matrix (Fin n) (Fin r) ℝ) :
    IsBlockNecessaryPoint n f hRow X ↔ IsCriticalPoint (compositeObj f hRow) X := by
  refine ⟨fun hBN ↦ ?_, isBlockNecessaryPoint_of_isCriticalPoint⟩
  rcases isBlockNecessaryPoint_iff.mp hBN with ⟨hX, hnec⟩
  let B : Fin n ↪o Fin n := (OrderIso.refl (Fin n)).toOrderEmbedding
  rcases hnec B (mem_allKBlocks n n B) with ⟨G, hG, hskew⟩
  have hUB : blockIndMat B.toEmbedding = 1 := by
    ext i j; simp [B, blockIndMat_apply, Matrix.one_apply, eq_comm]
  rw [hUB, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at hskew
  exact isCriticalPoint_of_skew_zero hX hG hskew

/-- When `2 ≤ k ≤ n` and `∂F(X)` is a subsingleton, `IsBlockNecessaryPoint` implies
`IsCriticalPoint`. -/
theorem isCriticalPoint_of_isBlockNecessaryPoint_of_subsingleton {n r k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {hRow : (Fin r → ℝ) → EReal} {X : Matrix (Fin n) (Fin r) ℝ}
    (hsub : (VariationalAnalysis.innerLimitingSubdiff (compositeObj f hRow) X).Subsingleton)
    (hBN : IsBlockNecessaryPoint k f hRow X) :
    IsCriticalPoint (compositeObj f hRow) X := by
  rcases isBlockNecessaryPoint_iff.mp hBN with ⟨hX, hnec⟩
  obtain ⟨B₀, hB₀⟩ := allKBlocks_nonempty hkn
  rcases hnec B₀ hB₀ with ⟨G₀, hG₀, _⟩
  refine isCriticalPoint_of_isCoupledABSkPoint hk hkn
    (isCoupledABSkPoint_iff.mpr ⟨hX, G₀, hG₀, fun B hB ↦ ?_⟩)
  rcases hnec B hB with ⟨G, hG, hskew⟩
  rwa [hsub hG hG₀] at hskew

private lemma mem_innerLimitingSubdiff_zeroPenalty_iff {n r : ℕ}
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf) (X G : Matrix (Fin n) (Fin r) ℝ) :
    G ∈ VariationalAnalysis.innerLimitingSubdiff
        (compositeObj f (fun _ : Fin r → ℝ ↦ (0 : EReal))) X ↔ G = gradf X := by
  have hpen : rowSepPenalty (fun _ : Fin r → ℝ ↦ (0 : EReal)) =
      fun _ : Matrix (Fin n) (Fin r) ℝ ↦ ((0 : ℝ) : EReal) := by ext Y; simp [rowSepPenalty_def]
  rw [mem_innerLimitingSubdiff_compositeObj_iff hf, hpen,
    innerLimitingSubdiff_comp_euclMatLIE_iff, VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show ((fun _ : Matrix (Fin n) (Fin r) ℝ ↦ ((0 : ℝ) : EReal)) ∘ euclMatLIE n r) =
      fun _ ↦ ((0 : ℝ) : EReal) from rfl,
    VariationalAnalysis.limitingSubdiff_coe_eq_singleton_of_contDiffAt contDiffAt_const,
    Set.mem_singleton_iff, fderiv_const_apply]
  constructor
  · intro h
    have h0 : (euclMatLIE n r).symm (G - gradf X) = 0 := ext_inner_right ℝ fun v ↦ by
      have hv := congrArg (fun L : EuclideanSpace ℝ (Fin n × Fin r) →L[ℝ] ℝ ↦ L v) h
      change ⟪(euclMatLIE n r).symm (G - gradf X), v⟫_ℝ = 0 at hv; rw [hv, inner_zero_left]
    exact sub_eq_zero.mp ((euclMatLIE n r).symm.injective (by rwa [map_zero]))
  · intro h; subst h; simp

/-- Smooth specialization (`hRow = 0`): for `2 ≤ k ≤ n` under Assumption (A-i),
`IsBlockNecessaryPoint` is equivalent to `IsCriticalPoint`. -/
theorem isBlockNecessaryPoint_zero_iff_isCriticalPoint {n r k : ℕ} (hk : 2 ≤ k) (hkn : k ≤ n)
    {f : Matrix (Fin n) (Fin r) ℝ → ℝ}
    {gradf : Matrix (Fin n) (Fin r) ℝ → Matrix (Fin n) (Fin r) ℝ}
    {H : Matrix (Fin r × Fin n) (Fin r × Fin n) ℝ} {Lf : ℝ}
    (hf : SmoothBlockMajorization f gradf H Lf) (X : Matrix (Fin n) (Fin r) ℝ) :
    IsBlockNecessaryPoint k f (fun _ ↦ 0) X ↔ IsCriticalPoint (compositeObj f (fun _ ↦ 0)) X := by
  refine ⟨fun hBN ↦ ?_, isBlockNecessaryPoint_of_isCriticalPoint⟩
  have hsub : (VariationalAnalysis.innerLimitingSubdiff
      (compositeObj f (fun _ ↦ (0 : EReal))) X).Subsingleton := fun G₁ hG₁ G₂ hG₂ ↦ by
    rw [(mem_innerLimitingSubdiff_zeroPenalty_iff hf X G₁).mp hG₁,
      (mem_innerLimitingSubdiff_zeroPenalty_iff hf X G₂).mp hG₂]
  exact isCriticalPoint_of_isBlockNecessaryPoint_of_subsingleton hk hkn hsub hBN

/-- Sharpness of `2 ≤ k` (`iclr2026_conference.tex`,
`arXiv:2304.03641v4`, Theorem 3.8(a) `\label{theorem:relation}`, `L733`, and Appendix
`\label{app:theorem:relation}`, `L2791–2806`, `\label{eq:necessary}`, `L2793`): when `k = 1`,
on $\mathrm{St}(2, 1)$ with smooth PSD objective `quadTraceSmoothObj C D` and $h = 0$,
$X = [1; 0]$ satisfies `IsBSkPoint`, `IsBlockNecessaryPoint`, and `IsCoupledABSkPoint` yet fails
`IsCriticalPoint`. -/
theorem counterexample_theorem_relation_c_k_eq_one :
    let C : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 1]]
    let D : Matrix (Fin 1) (Fin 1) ℝ := 1
    let X : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
    C.PosSemidef ∧ D.PosSemidef ∧
    IsBSkPoint 1 (C * X * D) (fun _ ↦ 0) (fun _ ↦ 0) 1 X ∧
    IsBlockNecessaryPoint 1 (quadTraceSmoothObj C D) (fun _ ↦ 0) X ∧
    IsCoupledABSkPoint 1 (quadTraceSmoothObj C D) (fun _ ↦ 0) X ∧
    ¬ IsCriticalPoint (compositeObj (quadTraceSmoothObj C D) (fun _ ↦ 0)) X := by
  intro C D X
  have hC : C.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
     fun v ↦ by
       simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, C]; norm_num
       nlinarith [sq_nonneg (v 0 + v 1)]⟩
  have hD : D.PosSemidef := Matrix.PosSemidef.one
  have hX : X ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, X]
  have hf := smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef hC hD
  have hBS : IsBSkPoint 1 (C * X * D) (fun _ ↦ 0) (fun _ ↦ 0) 1 X := by
    refine isBSkPoint_iff.mpr ⟨hX, fun B _ ↦ isMinOn_iff.mpr fun V hV ↦ ?_⟩
    have hV_cases : V 0 0 = 1 ∨ V 0 0 = -1 := sq_eq_one_iff.mp <| by
      have hVtV := congr_fun (congr_fun
        (Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hV)) 0) 0
      simpa [Matrix.mul_apply, sq] using hVtV
    rw [obcdExactERealObj_one, obcdExactERealObj_def, rowSepPenalty_def, rowSepPenalty_def]
    simp only [Finset.sum_const_zero, zero_add, EReal.coe_nonneg]
    have hquad : weightedNormSq ((1 : ℝ) • 1) (V - 1) = (V 0 0 - 1) ^ 2 := by
      rw [one_smul, weightedNormSq_one, ← real_inner_self_eq_norm_sq,
        Matrix.frobenius_real_inner_eq_sum_mul]; simp [sq]
    have hlin : ⟪V - 1, (blockIndMat B.toEmbedding)ᵀ * (C * X * D * Xᵀ) *
        blockIndMat B.toEmbedding⟫_ℝ = (V 0 0 - 1) * (C * X * D * Xᵀ) (B 0) (B 0) := by
      rw [real_inner_eq_trace_transpose_mul, Matrix.trace_fin_one]
      simp [Matrix.mul_apply, blockIndMat_apply]
    have hCX : (C * X * D * Xᵀ) (B 0) (B 0) = if B 0 = 0 then 1 else 0 := by
      generalize B 0 = b0
      fin_cases b0 <;> (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.sum_univ_one]; norm_num [C, D, X])
    rw [hquad, hlin, hCX]
    generalize B 0 = b0
    rcases hV_cases with hV0 | hV0 <;> fin_cases b0 <;> simp [hV0] <;> norm_num
  have hsub_mem : C * X * D ∈ VariationalAnalysis.innerLimitingSubdiff
      (compositeObj (quadTraceSmoothObj C D) (fun _ ↦ 0)) X :=
    (mem_innerLimitingSubdiff_zeroPenalty_iff hf X (C * X * D)).mpr rfl
  have hCoup : IsCoupledABSkPoint 1 (quadTraceSmoothObj C D) (fun _ ↦ 0) X := by
    refine isCoupledABSkPoint_iff.mpr ⟨hX, C * X * D, hsub_mem, fun B _ ↦ ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Matrix.transpose_apply]; ring
  have hBN : IsBlockNecessaryPoint 1 (quadTraceSmoothObj C D) (fun _ ↦ 0) X :=
    hCoup.isBlockNecessaryPoint
  have hnot_crit : ¬ IsCriticalPoint (compositeObj (quadTraceSmoothObj C D) (fun _ ↦ 0)) X := by
    intro hcrit
    rcases mem_riemSubdiff_iff.mp (isCriticalPoint_iff.mp hcrit).2 with ⟨G, hG, hG0⟩
    rw [(mem_innerLimitingSubdiff_zeroPenalty_iff hf X G).mp hG] at hG0
    have h10 := congr_fun (congr_fun hG0 1) 0
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.zero_apply] at h10
    norm_num [C, D, X] at h10
  exact ⟨hC, hD, hBS, hBN, hCoup, hnot_crit⟩

private lemma blockIndMat_conj_apply {n k : ℕ} (B : Fin k ↪ Fin n)
    (W : Matrix (Fin n) (Fin n) ℝ) (i j : Fin k) :
    ((blockIndMat B)ᵀ * W * blockIndMat B) i j = W (B i) (B j) := by
  have h1 : (blockIndMat B)ᵀ * W * blockIndMat B =
      (blockIndMat B)ᵀ * ((blockIndMat B)ᵀ * Wᵀ)ᵀ := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [h1, blockIndMat_transpose_mul_apply, Matrix.transpose_apply,
    blockIndMat_transpose_mul_apply, Matrix.transpose_apply]

private lemma dualCertGrad_apply {n r k : ℕ} (B : Fin k ↪ Fin n)
    (X : Matrix (Fin n) (Fin r) ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (H_B : Matrix (Fin k) (Fin r) ℝ) (i j : Fin k) :
    (H_B * ((blockIndMat B)ᵀ * X)ᵀ + (blockIndMat B)ᵀ * M * blockIndMat B) i j =
      (∑ l : Fin r, H_B i l * X (B j) l) + M (B i) (B j) := by
  rw [Matrix.add_apply, Matrix.mul_apply, blockIndMat_conj_apply]
  congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, blockIndMat_transpose_mul_apply]

private lemma isMinOn_obcdExact_l1_of_dual_cert {n r k : ℕ}
    (gradfX : Matrix (Fin n) (Fin r) ℝ) (X : Matrix (Fin n) (Fin r) ℝ) (B : Fin k ↪ Fin n)
    {Q : Matrix (Fin k × Fin k) (Fin k × Fin k) ℝ} (hQ : Q.PosSemidef) {θ : ℝ}
    (H_B : Matrix (Fin k) (Fin r) ℝ)
    (hH_eq : ∀ i j, H_B i j * ((blockIndMat B)ᵀ * X) i j = |((blockIndMat B)ᵀ * X) i j|)
    (hH_abs : ∀ i j, |H_B i j| ≤ 1)
    (hG_symm : (H_B * ((blockIndMat B)ᵀ * X)ᵀ +
      (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B).IsSymm)
    (hθ : ‖H_B * ((blockIndMat B)ᵀ * X)ᵀ + (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B‖ ≤ θ) :
    IsMinOn (obcdExactERealObj gradfX (l1RowPenalty 1) X B Q θ)
      (Matrix.stiefelMatrixSet (Fin k) (Fin k)) 1 := by
  let Z : Matrix (Fin k) (Fin r) ℝ := (blockIndMat B)ᵀ * X
  let M : Matrix (Fin k) (Fin k) ℝ := (blockIndMat B)ᵀ * (gradfX * Xᵀ) * blockIndMat B
  let G_B : Matrix (Fin k) (Fin k) ℝ := H_B * Zᵀ + M
  refine isMinOn_iff.mpr fun V hV ↦ ?_
  rw [obcdExactERealObj_one, obcdExactERealObj_def, rowSepPenalty_l1RowPenalty_eq,
    rowSepPenalty_l1RowPenalty_eq, ← EReal.coe_add, EReal.coe_le_coe_iff, one_mul, one_mul]
  have hZ_eq : (∑ i : Fin k, ∑ j : Fin r, |Z i j|) = ⟪H_B, Z⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (hH_eq i j).symm
  have hVZ_ge : ⟪H_B, V * Z⟫_ℝ ≤ ∑ i : Fin k, ∑ j : Fin r, |(V * Z) i j| := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc H_B i j * (V * Z) i j ≤ |H_B i j * (V * Z) i j| := le_abs_self _
      _ = |H_B i j| * |(V * Z) i j| := abs_mul _ _
      _ ≤ 1 * |(V * Z) i j| := mul_le_mul_of_nonneg_right (hH_abs i j) (abs_nonneg _)
      _ = |(V * Z) i j| := one_mul _
  have hdiff_l1 : (∑ i : Fin k, ∑ j : Fin r, |Z i j|) + ⟪V - 1, H_B * Zᵀ⟫_ℝ ≤
      ∑ i : Fin k, ∑ j : Fin r, |(V * Z) i j| := by
    have hin : ⟪H_B, (V - 1) * Z⟫_ℝ = ⟪V - 1, H_B * Zᵀ⟫_ℝ := by
      rw [real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul,
        ← Matrix.mul_assoc, Matrix.trace_mul_comm (H_Bᵀ * (V - 1)) Z,
        ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.mul_assoc]
    have hsplit : ⟪H_B, V * Z⟫_ℝ - ⟪H_B, Z⟫_ℝ = ⟪H_B, (V - 1) * Z⟫_ℝ := by
      rw [← inner_sub_right, Matrix.sub_mul, Matrix.one_mul]
    linarith [hZ_eq, hVZ_ge]
  let Δ := V - 1
  have hVtV : Vᵀ * V = 1 := Matrix.isOrthonormalCols_iff.mp (Matrix.mem_stiefelMatrixSet_iff.mp hV)
  have hΔ_id : Δ + Δᵀ = -(Δᵀ * Δ) := eq_neg_of_add_eq_zero_left <| by
    dsimp only [Δ]; rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul,
      Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hVtV]; abel
  have hsym_in : ⟪Δ, G_B⟫_ℝ = ⟪Δᵀ, G_B⟫_ℝ := by
    rw [real_inner_eq_trace_transpose_mul, real_inner_eq_trace_transpose_mul,
      Matrix.transpose_transpose, ← Matrix.trace_transpose (Δᵀ * G_B), Matrix.transpose_mul,
      Matrix.transpose_transpose, hG_symm.eq, Matrix.trace_mul_comm]
  have htwo_in : 2 * ⟪Δ, G_B⟫_ℝ = -⟪Δᵀ * Δ, G_B⟫_ℝ := by
    rw [← inner_neg_left, ← hΔ_id, inner_add_left, ← hsym_in]; ring
  have hcs : |-⟪Δᵀ * Δ, G_B⟫_ℝ| ≤ θ * ‖Δ‖ ^ 2 := by
    rw [abs_neg]
    calc |⟪Δᵀ * Δ, G_B⟫_ℝ| ≤ ‖Δᵀ * Δ‖ * ‖G_B‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Δᵀ‖ * ‖Δ‖) * ‖G_B‖ :=
          mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ ‖Δ‖ ^ 2 * θ := by
          rw [Matrix.frobenius_norm_transpose, ← sq]
          exact mul_le_mul_of_nonneg_left hθ (sq_nonneg _)
      _ = θ * ‖Δ‖ ^ 2 := mul_comm _ _
  have hG_lb : 0 ≤ (θ / 2 : ℝ) * ‖Δ‖ ^ 2 + ⟪Δ, G_B⟫_ℝ := by
    linarith [neg_le_abs (-⟪Δᵀ * Δ, G_B⟫_ℝ), htwo_in]
  have hQ_nn : 0 ≤ weightedNormSq Q Δ := by
    simpa only [weightedNormSq_def, star_trivial] using hQ.dotProduct_mulVec_nonneg Δ.vec
  have hw_lb : (θ / 2 : ℝ) * ‖Δ‖ ^ 2 ≤ (1 / 2 : ℝ) * weightedNormSq (Q + θ • 1) Δ := by
    rw [weightedNormSq_add, weightedNormSq_smul, weightedNormSq_one]; linarith
  have hlin_split : ⟪Δ, G_B⟫_ℝ = ⟪V - 1, H_B * Zᵀ⟫_ℝ + ⟪V - 1, M⟫_ℝ := inner_add_right _ _ _
  linarith

private lemma abs_le_of_mem_rowInnerFrechetSubdiff_l1 {r : ℕ} {z g : Fin r → ℝ}
    (hg : g ∈ rowInnerFrechetSubdiff (l1RowPenalty 1) z) {j : Fin r} (hzj : z j = 0) :
    |g j| ≤ 1 := by
  rw [mem_rowInnerFrechetSubdiff_iff, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
    at hg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hball⟩ := hg.2.2 ε hε
  have htest : ∀ s : ℝ, |s| < δ → g j * s - ε * |s| ≤ |s| := fun s hs ↦ by
    let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 z + PiLp.single 2 j s
    have hy_norm : ‖y - WithLp.toLp 2 z‖ = |s| := by simp [y, PiLp.norm_single]
    have hstep := hball y (hy_norm.symm ▸ hs)
    have hin : ⟪WithLp.toLp 2 g, y - WithLp.toLp 2 z⟫_ℝ = g j * s := by
      simp only [y, add_sub_cancel_left, PiLp.inner_apply, PiLp.single_apply]
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by simp [hlj])
        (fun hm ↦ (hm (Finset.mem_univ _)).elim)]
      simp [mul_comm]
    have hy_l1 : l1RowPenalty 1 y.ofLp = ((∑ l : Fin r, |z l| + |s| : ℝ) : EReal) := by
      rw [l1RowPenalty_def, one_mul, EReal.coe_eq_coe_iff,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase Finset.univ (fun l ↦ |z l|) (Finset.mem_univ j)]
      have hrest : ∑ l ∈ Finset.univ.erase j, |y.ofLp l| = ∑ l ∈ Finset.univ.erase j, |z l| :=
        Finset.sum_congr rfl fun l hl ↦ by simp [y, (Finset.mem_erase.mp hl).1]
      rw [show y.ofLp j = s by simp [y, hzj], hzj, abs_zero, zero_add, hrest, add_comm]
    rw [l1RowPenalty_def, one_mul, EReal.toReal_coe, hin, hy_norm, hy_l1,
      EReal.coe_le_coe_iff] at hstep
    linarith
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlt : |δ / 2| < δ := by rw [abs_of_pos hδ2]; linarith
  have h1 := htest (δ / 2) hlt
  have h2 := htest (-(δ / 2)) (by rwa [abs_neg])
  rw [abs_of_pos hδ2] at h1; rw [abs_neg, abs_of_pos hδ2] at h2
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Rational $\ell_1$-SPCA counterexample refuting active Theorem 3.8(a)
(`\label{theorem:relation}`, `L733`) and Appendix `\label{app:theorem:relation}`
(`L2791–2806`, `\label{eq:necessary}`, `L2793`) in
`iclr2026_conference.tex` (`arXiv:2304.03641v4`): under the strict
Assumption ($\mathbb{A}$sm-ii) (`L268`) coordinate-wise separable penalty $h'(z) = \|z\|_1$ on
$\mathrm{St}(3, 2)$ with $k = 2$ and $f(X) = \frac{1}{2}\mathrm{tr}(X^\top C X)$, the matrix $X$
is an exact `IsBSkPoint` and satisfies `IsBlockNecessaryPoint`, yet neither `IsCoupledABSkPoint`
nor `IsCriticalPoint` holds because different working sets $\mathcal{B}$ require incompatible
subgradients from $\partial h(X)$. -/
theorem counterexample_theorem_relation_c_l1_spca :
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      ![![3, 4 / 3, -1], ![4 / 3, 5 / 3, 0], ![-1, 0, 25 / 12]]
    let D : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 3) (Fin 2) ℝ := ![![1, 0], ![0, 3 / 5], ![0, 4 / 5]]
    let Q : Fin 2 ↪o Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      fun B ↦ reducedHessian (D ⊗ₖ C) X B.toEmbedding
    C.PosSemidef ∧ D.PosSemidef ∧
    X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
    IsBSkPoint 2 (C * X * D) (l1RowPenalty 1) Q 6 X ∧
    IsBlockNecessaryPoint 2 (quadTraceSmoothObj C D) (l1RowPenalty 1) X ∧
    ¬ IsCoupledABSkPoint 2 (quadTraceSmoothObj C D) (l1RowPenalty 1) X ∧
    ¬ IsCriticalPoint (compositeObj (quadTraceSmoothObj C D) (l1RowPenalty 1)) X := by
  intro C D X Q
  have hC : C.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        ext i j; fin_cases i <;> fin_cases j <;> rfl,
     fun v ↦ by
       simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, C]; norm_num
       linarith [sq_nonneg (v 1 + 4 / 5 * v 0), sq_nonneg (v 2 - 12 / 25 * v 0),
         sq_nonneg (v 0)]⟩
  have hD : D.PosSemidef := Matrix.PosSemidef.one
  have hX : X ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
         Matrix.one_apply]; norm_num [X])
  have hf := smoothBlockMajorization_quadTraceSmoothObj_of_posSemidef hC hD
  have hQ_psd : ∀ B : Fin 2 ↪o Fin 3, (Q B).PosSemidef := fun B ↦
    reducedHessian_posSemidef (Matrix.PosSemidef.kronecker hD hC) X B.toEmbedding
  have hCXD_def : C * X * D = !![3, 0; 4 / 3, 1; -1, 5 / 3] := by
    rw [show D = 1 from rfl, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three]; norm_num [C, X])
  have hCXXt_def : C * X * D * Xᵀ = !![3, 0, 0; 4 / 3, 3 / 5, 4 / 5; -1, 1, 4 / 3] := by
    rw [hCXD_def]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
         Fin.sum_univ_two]; norm_num [X])
  have hBS : IsBSkPoint 2 (C * X * D) (l1RowPenalty 1) Q 6 X := by
    refine isBSkPoint_iff.mpr ⟨hX, fun B _ ↦ ?_⟩
    have hBe : ∀ i, B.toEmbedding i = B i := fun _ ↦ rfl
    let H_B : Matrix (Fin 2) (Fin 2) ℝ :=
      if B 0 = 0 then (if B 1 = 1 then !![1, 1; -11 / 15, 1] else !![1, -1; 1 / 5, 1])
      else !![0, 1; 0, 1]
    have hHB_cases : (B 0 = 0 ∧ B 1 = 1 ∧ H_B = !![1, 1; -11 / 15, 1]) ∨
        (B 0 = 0 ∧ B 1 = 2 ∧ H_B = !![1, -1; 1 / 5, 1]) ∨
        (B 0 = 1 ∧ B 1 = 2 ∧ H_B = !![0, 1; 0, 1]) := by
      have h01 : (B 0 : ℕ) < (B 1 : ℕ) := B.strictMono (by decide)
      have h0 : (B 0 : ℕ) < 3 := (B 0).isLt; have h1 : (B 1 : ℕ) < 3 := (B 1).isLt
      have hnat : ((B 0 : ℕ) = 0 ∧ (B 1 : ℕ) = 1) ∨ ((B 0 : ℕ) = 0 ∧ (B 1 : ℕ) = 2) ∨
          ((B 0 : ℕ) = 1 ∧ (B 1 : ℕ) = 2) := by omega
      rcases hnat with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have hB0 : B 0 = 0 := Fin.ext h0; have hB1 : B 1 = 1 := Fin.ext h1
        exact Or.inl ⟨hB0, hB1, by
          dsimp only [H_B]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hB0 h, ite_eq_left_iff.mpr fun h ↦ absurd hB1 h]⟩
      · have hB0 : B 0 = 0 := Fin.ext h0; have hB1 : B 1 = 2 := Fin.ext h1
        exact Or.inr (Or.inl ⟨hB0, hB1, by
          dsimp only [H_B]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hB0 h,
            ite_eq_right_iff.mpr fun h ↦ absurd (hB1.symm.trans h) (by decide)]⟩)
      · have hB0 : B 0 = 1 := Fin.ext h0; have hB1 : B 1 = 2 := Fin.ext h1
        exact Or.inr (Or.inr ⟨hB0, hB1, by
          dsimp only [H_B]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (hB0.symm.trans h) (by decide)]⟩)
    refine isMinOn_obcdExact_l1_of_dual_cert (C * X * D) X B.toEmbedding (hQ_psd B) H_B
      ?_ ?_ ?_ ?_
    · rcases hHB_cases with ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ <;>
        (rw [hHB]; simp only [Fin.forall_fin_two, blockIndMat_transpose_mul_apply, hBe, hB0, hB1]
         norm_num [Matrix.of_apply, X])
    · rcases hHB_cases with ⟨_, _, hHB⟩ | ⟨_, _, hHB⟩ | ⟨_, _, hHB⟩ <;>
        (rw [hHB]; simp only [Fin.forall_fin_two]; norm_num [Matrix.of_apply])
    · rcases hHB_cases with ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ <;>
        (rw [hHB, Matrix.IsSymm]; ext i j; revert i j
         simp only [Fin.forall_fin_two, Matrix.transpose_apply, dualCertGrad_apply, hBe,
           hCXXt_def, hB0, hB1, Fin.sum_univ_two]
         norm_num [Matrix.of_apply, X])
    · rcases hHB_cases with ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ | ⟨hB0, hB1, hHB⟩ <;>
        (rw [hHB, ← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← real_inner_self_eq_norm_sq,
           Matrix.frobenius_real_inner_eq_sum_mul]
         simp only [Fin.sum_univ_two, dualCertGrad_apply, hBe, hCXXt_def, hB0, hB1]
         norm_num [Matrix.of_apply, X])
  have hBN := isBlockNecessaryPoint_l1RowPenalty_of_isBSkPoint hf 1 hBS
  have hnot_crit : ¬ IsCriticalPoint
      (compositeObj (quadTraceSmoothObj C D) (l1RowPenalty 1)) X := by
    intro hcrit
    rcases isCoupledABSkPoint_iff.mp (isCoupledABSkPoint_of_isCriticalPoint (k := 2) hcrit) with
      ⟨_, G, hG, hall⟩
    have hskew : G * Xᵀ - X * Gᵀ = 0 :=
      eq_zero_of_forall_blockIndMat_mul_eq_zero (by decide) (by decide) hall
    let Hmat := G - C * X * D
    have hH_fre :
        Hmat ∈ VariationalAnalysis.innerFrechetSubdiff (rowSepPenalty (l1RowPenalty 1)) X := by
      rw [← innerLimitingSubdiff_rowSepPenalty_eq_frechet (lowerSemicontinuous_l1RowPenalty 1)
          (l1RowPenalty_ne_bot 1) (rowInnerLimitingSubdiff_l1RowPenalty_subset_frechet zero_le_one),
        ← mem_innerLimitingSubdiff_compositeObj_iff hf]; exact hG
    have hH_row := (mem_innerFrechetSubdiff_rowSepPenalty_iff (l1RowPenalty_ne_bot 1)).mp hH_fre
    have h10_bd : |Hmat 1 0| ≤ 1 :=
      abs_le_of_mem_rowInnerFrechetSubdiff_l1 (hH_row 1) (by simp [X])
    have h20_bd : |Hmat 2 0| ≤ 1 :=
      abs_le_of_mem_rowInnerFrechetSubdiff_l1 (hH_row 2) (by simp [X])
    have hw01 := congr_fun (congr_fun hskew 0) 1
    have hw02 := congr_fun (congr_fun hskew 0) 2
    have hG_eq : G = !![3, 0; 4 / 3, 1; -1, 5 / 3] + Hmat := by rw [← hCXD_def]; simp [Hmat]
    rw [hG_eq] at hw01 hw02
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply,
      Matrix.of_apply, Fin.sum_univ_two, Matrix.zero_apply] at hw01 hw02
    norm_num [X] at hw01 hw02
    linarith [(abs_le.mp h10_bd).1, (abs_le.mp h10_bd).2, (abs_le.mp h20_bd).1,
      (abs_le.mp h20_bd).2]
  have hnot_coup : ¬ IsCoupledABSkPoint 2 (quadTraceSmoothObj C D) (l1RowPenalty 1) X :=
    fun hCoup ↦ hnot_crit (isCriticalPoint_of_isCoupledABSkPoint (by decide) (by decide) hCoup)
  exact ⟨hC, hD, hX, hBS, hBN, hnot_coup, hnot_crit⟩

end CriticalRelations

end Papers.arxiv_2304_03641
