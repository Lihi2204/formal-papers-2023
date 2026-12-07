module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaozhou Li, "Efficient Time Discretization
   for Exploring Spatial Superconvergence of Discontinuous Galerkin Methods", arXiv:2312.09592
   (v2), https://arxiv.org/abs/2312.09592. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09592.TimeDiscretization.StageAnalysis

import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Global Convergence of ExSDG and ExSDC on Euclidean Spaces

This module proves the global $\min\{2p + 1, K + 1\}$-order convergence theorems on
$\mathbb{R}^{n_s}$ for `ExSDG` (`exSDGTrajectory`) and repaired `ExSDC` (`exSDCTrajectory`) without
global Lipschitz hypotheses on the ODE vector field (using smooth compactly supported cutoffs on
a tubular neighborhood of the exact trajectory), together with the $O(\Delta t^{2p+1})$
corollaries at $K = 2p$ and a concrete nonlinear witness. All results are proved in Lean with
standard axioms.

## Main declarations

All declarations below are in `namespace Papers.«arxiv-2312.09592»`:

* Tubular cutoff & sweep invariance: `exists_smooth_cutoff_on_tube`,
  `genSweep_iterate_eq_of_tube`.
* Global convergence theorems on `EuclideanSpace ℝ (Fin ns)`:
  `exSDG_global_error_le`, `exSDC_global_error_le`.
* Optimal-order corollaries at `K = 2 * p`:
  `exSDG_two_mul_global_error_le`, `exSDC_two_mul_global_error_le`.
* Nonlinear non-vacuity witness: `exists_nonlinear_witness_exSDG_exSDC`.

## Source correspondence

* `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 4):
  - Theorem 4.1 (`thm:SDG`, lines 444–449): `exSDG_global_error_le`.
  - Theorem 4.2 (`thm:SDC`, lines 492–497): `exSDC_global_error_le`.
  - Section 4.3 (`K = 2p`, line 506): `exSDG_two_mul_global_error_le`,
    `exSDC_two_mul_global_error_le`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff

namespace Papers.arxiv_2312_09592

/-! ### 2. Smooth Compactly Supported Cutoff and Global Convergence on `EuclideanSpace` -/

section GlobalConvergence

private lemma coe_le_infty (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by norm_cast; exact le_top

private lemma contDiffOn_of_hasDerivAt_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {y : ℝ → E} {a b : ℝ} (hab : a < b) {N : ℕ}
    (hf : ContDiff ℝ N (Function.uncurry f))
    (hode : ∀ t ∈ Set.Icc a b, HasDerivAt y (f t (y t)) t) :
    ContDiffOn ℝ (N + 1) y (Set.Icc a b) := by
  let I := Set.Icc a b
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc hab
  have hdiff : DifferentiableOn ℝ y I := fun t ht ↦
    (hode t ht).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (derivWithin y I) (fun t ↦ Function.uncurry f (t, y t)) I :=
    fun t ht ↦ (hode t ht).hasDerivWithinAt.derivWithin (hu t ht)
  suffices hall : ∀ k ≤ N + 1, ContDiffOn ℝ k y I from hall (N + 1) le_rfl
  intro k; induction k with
  | zero => exact fun _ ↦ contDiffOn_zero.mpr hdiff.continuousOn
  | succ m ih =>
    intro hm
    have hf_m : ContDiff ℝ m (Function.uncurry f) :=
      hf.of_le (by exact_mod_cast Nat.le_of_lt_succ hm)
    exact (contDiffOn_succ_iff_derivWithin hu).mpr ⟨hdiff, by simp,
      (hf_m.comp_contDiffOn (contDiffOn_id.prodMk (ih (Nat.le_of_succ_le hm)))).congr hderiv_eq⟩

lemma exists_smooth_cutoff_on_tube {ns : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin ns) →
    EuclideanSpace ℝ (Fin ns)} {y : ℝ → EuclideanSpace ℝ (Fin ns)} {T : ℝ} (hT : 0 < T)
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hy : ContinuousOn y (Set.Icc 0 T)) (M : ℕ) :
    ∃ (f_cut : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns))
      (L Bf : ℝ), 0 ≤ L ∧ 0 ≤ Bf ∧
      ContDiff ℝ ∞ (Function.uncurry f_cut) ∧
      (∀ t u v, ‖f_cut t u - f_cut t v‖ ≤ L * ‖u - v‖) ∧
      (∀ k ≤ M, ∀ q : ℝ × EuclideanSpace ℝ (Fin ns),
        ‖iteratedFDeriv ℝ k (Function.uncurry f_cut) q‖ ≤ Bf) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ z, ‖z - y t‖ ≤ 1 → f_cut t z = f t z) := by
  have hy_comp : IsCompact (y '' Set.Icc 0 T) := (isCompact_Icc).image_of_continuousOn hy
  obtain ⟨R0, hR0⟩ := hy_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin ns))
  let R : ℝ := max R0 0 + 1
  have hR_pos : 0 < R := by dsimp only [R]; linarith [le_max_right R0 0]
  have hy_ball : ∀ t ∈ Set.Icc 0 T, ∀ z : EuclideanSpace ℝ (Fin ns),
      ‖z - y t‖ ≤ 1 → z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ns)) R := by
    intro t ht z hz
    have hy0 : dist (y t) 0 ≤ R0 := hR0 ⟨t, ht, rfl⟩
    rw [dist_zero_right] at hy0
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖z‖ = ‖(z - y t) + y t‖ := by abel_nf
      _ ≤ ‖z - y t‖ + ‖y t‖ := norm_add_le _ _
      _ ≤ 1 + R0 := add_le_add hz hy0
      _ ≤ max R0 0 + 1 := by linarith [le_max_left R0 0]
  let χ_t : ContDiffBump (0 : ℝ) := ⟨T + 1, T + 2, by linarith, by linarith⟩
  let χ_x : ContDiffBump (0 : EuclideanSpace ℝ (Fin ns)) :=
    ⟨R, R + 1, hR_pos, by linarith⟩
  let f_cut : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns) :=
    fun t z ↦ (χ_t t * χ_x z) • f t z
  have hcut_smooth : ContDiff ℝ ∞ (Function.uncurry f_cut) := by
    have hχt : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin ns) ↦ χ_t p.1) :=
      χ_t.contDiff.comp contDiff_fst
    have hχx : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin ns) ↦ χ_x p.2) :=
      χ_x.contDiff.comp contDiff_snd
    exact (hχt.mul hχx).smul hf
  have hsupp_t : Function.support (χ_t : ℝ → ℝ) ⊆ Metric.closedBall (0 : ℝ) (T + 2) := by
    rw [χ_t.support_eq]; exact Metric.ball_subset_closedBall
  have hsupp_x : Function.support (χ_x : EuclideanSpace ℝ (Fin ns) → ℝ) ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin ns)) (R + 1) := by
    rw [χ_x.support_eq]; exact Metric.ball_subset_closedBall
  have hsupp_cut : Function.support (Function.uncurry f_cut) ⊆
      Metric.closedBall (0 : ℝ) (T + 2) ×ˢ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin ns)) (R + 1) := by
    intro p hp
    rw [Function.mem_support] at hp
    change (χ_t p.1 * χ_x p.2) • f p.1 p.2 ≠ 0 at hp
    have hnz : χ_t p.1 * χ_x p.2 ≠ 0 := fun h ↦ hp (by simp [h])
    exact ⟨hsupp_t (mul_ne_zero_iff.mp hnz).1, hsupp_x (mul_ne_zero_iff.mp hnz).2⟩
  have hcomp_prod : IsCompact (Metric.closedBall (0 : ℝ) (T + 2) ×ˢ
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin ns)) (R + 1)) :=
    (isCompact_closedBall 0 (T + 2)).prod (isCompact_closedBall 0 (R + 1))
  have hcs_cut : HasCompactSupport (Function.uncurry f_cut) :=
    HasCompactSupport.of_support_subset_isCompact hcomp_prod hsupp_cut
  obtain ⟨L, hL0, hL_bd⟩ := hcs_cut.exists_bound_iteratedFDeriv hcut_smooth 1
  obtain ⟨Bf, hBf0, hBf_bd⟩ := hcs_cut.exists_bound_iteratedFDeriv hcut_smooth M
  refine ⟨f_cut, L, Bf, hL0, hBf0, hcut_smooth, ?_, hBf_bd, ?_⟩
  · intro t u v
    have hdiff : ∀ z : EuclideanSpace ℝ (Fin ns),
        DifferentiableAt ℝ (f_cut t) z := fun z ↦
      ((hcut_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero (t, z)).comp z
        ((differentiableAt_const t).prodMk differentiableAt_id)
    have hbd_fderiv : ∀ z : EuclideanSpace ℝ (Fin ns), ‖fderiv ℝ (f_cut t) z‖ ≤ L := fun z ↦ by
      have hcomp_fderiv : fderiv ℝ (f_cut t) z =
          (fderiv ℝ (Function.uncurry f_cut) (t, z)).comp
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin ns))) := by
        have h1 : f_cut t = Function.uncurry f_cut ∘ fun w ↦ (t, w) := rfl
        rw [h1]
        have hf_diff : DifferentiableAt ℝ (Function.uncurry f_cut) (t, z) :=
          (hcut_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).differentiable one_ne_zero _
        have hg_has : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin ns) ↦ (t, w))
            (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin ns))) z := by
          exact (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
        exact (hf_diff.hasFDerivAt.comp z hg_has).fderiv
      rw [hcomp_fderiv]
      have hinr : ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin ns))‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
        simp [Prod.norm_def]
      calc ‖(fderiv ℝ (Function.uncurry f_cut) (t, z)).comp
              (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin ns)))‖
          ≤ ‖fderiv ℝ (Function.uncurry f_cut) (t, z)‖ *
              ‖ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin ns))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖iteratedFDeriv ℝ 1 (Function.uncurry f_cut) (t, z)‖ * 1 := by
            gcongr; rw [norm_iteratedFDeriv_one]
        _ ≤ L * 1 := by gcongr; exact hL_bd 1 le_rfl (t, z)
        _ = L := mul_one L
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hdiff z)
      (fun z _ ↦ hbd_fderiv z) convex_univ (Set.mem_univ u) (Set.mem_univ v)
  · intro t ht z hz
    have ht_ball : t ∈ Metric.closedBall (0 : ℝ) (T + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg ht.1]
      linarith [ht.2]
    have hz_ball : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin ns)) R := hy_ball t ht z hz
    simp only [f_cut, χ_t.one_of_mem_closedBall ht_ball, χ_x.one_of_mem_closedBall hz_ball,
      one_mul, one_smul]

/-- If `‖u_n - y t_n‖ ≤ 1`, `‖exSDGInit ... f_cut ... u_n - y_nodes‖ ≤ 1`,
and `‖(genSweep ... f_cut ... u_n)^[k] - y_nodes‖ ≤ 1` for all `k ≤ K`, then every evaluation
of `f_cut` in `exSDGInit` and `genSweep` up to `K` lies inside the unit tube around `y`,
so `genSweep` on `f_cut` coincides with `genSweep` on `f`. -/
lemma genSweep_iterate_eq_of_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (σ : Fin p → ℝ) {f f_cut : ℝ → E → E} {y : ℝ → E}
    {t_n dt : ℝ} (hdt : 0 < dt)
    (hcut_eq : ∀ t ∈ Set.Icc t_n (t_n + dt), ∀ z, ‖z - y t‖ ≤ 1 → f_cut t z = f t z)
    (K : ℕ) {u_n : E}
    (hu_dist : ‖u_n - y t_n‖ ≤ 1)
    (hinit_dist : ∀ m : Fin (p + 1),
      ‖exSDGInit p f_cut t_n dt u_n m - y (radauNode t_n dt p m)‖ ≤ 1)
    (hsweep_dist : ∀ k ≤ K, ∀ m : Fin (p + 1),
      ‖(genSweep p σ f_cut t_n dt u_n)^[k] (exSDGInit p f_cut t_n dt u_n) m -
        y (radauNode t_n dt p m)‖ ≤ 1) :
    (genSweep p σ f_cut t_n dt u_n)^[K] (exSDGInit p f_cut t_n dt u_n) =
      (genSweep p σ f t_n dt u_n)^[K] (exSDGInit p f t_n dt u_n) := by
  have htn_mem : t_n ∈ Set.Icc t_n (t_n + dt) := Set.left_mem_Icc.mpr (by linarith)
  have hnode_mem : ∀ j : Fin (p + 1), radauNode t_n dt p j ∈ Set.Icc t_n (t_n + dt) := fun j ↦
    Set.Ioc_subset_Icc_self (radauNode_mem_Ioc (t_n := t_n) hdt p j)
  have hinit_eq : exSDGInit p f_cut t_n dt u_n = exSDGInit p f t_n dt u_n := by
    ext m
    refine Fin.induction ?_ (fun k ih ↦ ?_) m
    · rw [exSDGInit_zero, exSDGInit_zero, hcut_eq t_n htn_mem u_n hu_dist]
    · rw [exSDGInit_succ, exSDGInit_succ, ih]
      have hk_bd : ‖exSDGInit p f t_n dt u_n k.castSucc - y (radauNode t_n dt p k.castSucc)‖ ≤ 1 :=
        ih ▸ hinit_dist k.castSucc
      rw [← ih, hcut_eq _ (hnode_mem k.castSucc) _ (ih ▸ hk_bd)]
  have hsweep_eq : ∀ k ≤ K,
      (genSweep p σ f_cut t_n dt u_n)^[k] (exSDGInit p f_cut t_n dt u_n) =
        (genSweep p σ f t_n dt u_n)^[k] (exSDGInit p f t_n dt u_n) := by
    intro k hk
    induction k with
    | zero => exact hinit_eq
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hk
      have ih_m := ih hm_le
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih_m]
      set U := (genSweep p σ f t_n dt u_n)^[m] (exSDGInit p f t_n dt u_n)
      have hU_bd : ∀ j : Fin (p + 1), ‖U j - y (radauNode t_n dt p j)‖ ≤ 1 := fun j ↦
        ih_m ▸ hsweep_dist m hm_le j
      ext i
      refine Fin.induction ?_ (fun j ihj ↦ ?_) i
      · rw [genSweep_zero, genSweep_zero]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [hcut_eq _ (hnode_mem r) (U r) (hU_bd r)]
      · rw [genSweep_succ, genSweep_succ, ihj]
        have hj_bd : ‖genSweep p σ f t_n dt u_n U j.castSucc -
            y (radauNode t_n dt p j.castSucc)‖ ≤ 1 := by
          have := hsweep_dist (m + 1) hk j.castSucc
          rw [Function.iterate_succ_apply', ih_m] at this
          simpa [U, ihj] using this
        have hcut_curr : f_cut (radauNode t_n dt p j.castSucc)
              (genSweep p σ f t_n dt u_n U j.castSucc) =
            f (radauNode t_n dt p j.castSucc)
              (genSweep p σ f t_n dt u_n U j.castSucc) :=
          hcut_eq _ (hnode_mem j.castSucc) _ hj_bd
        have hcut_prev : f_cut (radauNode t_n dt p j.castSucc) (U j.castSucc) =
            f (radauNode t_n dt p j.castSucc) (U j.castSucc) :=
          hcut_eq _ (hnode_mem j.castSucc) (U j.castSucc) (hU_bd j.castSucc)
        have hsum_eq : ∑ r : Fin (p + 1), (sdgMatrixLWave p j.succ r * radauRefWeight p r) •
              f_cut (radauNode t_n dt p r) (U r) =
            ∑ r : Fin (p + 1), (sdgMatrixLWave p j.succ r * radauRefWeight p r) •
              f (radauNode t_n dt p r) (U r) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [hcut_eq _ (hnode_mem r) (U r) (hU_bd r)]
        rw [hcut_curr, hcut_prev, hsum_eq]
  exact hsweep_eq K le_rfl

/-- Helper bound on `‖(genSweep)^[s] (exSDGInit ...) - Y‖` inside the unit tube. -/
private lemma norm_genSweep_iterate_sub_collocation_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℕ) (σ : Fin p → ℝ) {f_cut : ℝ → E → E} {y : ℝ → E}
    {t_k dt L B2 B_coll C C_init C_sweep : ℝ} (hdt_pos : 0 < dt) (hdt1 : dt ≤ 1)
    (hL0 : 0 ≤ L) (hB2_nn : 0 ≤ B2) (hBc_nn : 0 ≤ B_coll) (hC_nn : 0 ≤ C)
    (hC_init : C_init = (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
      2 * (B_coll / ((p + 1).factorial : ℝ)))
    (hC_sweep : C_sweep = L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p)))
    (hσ : ∀ m : Fin p, |σ m| ≤ dt)
    (hcut_lip : ∀ t u v, ‖f_cut t u - f_cut t v‖ ≤ L * ‖u - v‖)
    (hode : ∀ t ∈ Set.Icc t_k (t_k + dt), HasDerivAt y (f_cut t (y t)) t)
    (hy_cd2 : ContDiffOn ℝ 2 y (Set.Icc t_k (t_k + dt)))
    (hy_b2 : ∀ t ∈ Set.Icc t_k (t_k + dt),
      ‖iteratedDerivWithin 2 y (Set.Icc t_k (t_k + dt)) t‖ ≤ B2)
    (u_k : E) (huk_bd : ‖u_k - y t_k‖ ≤ C * dt)
    (Y : Fin (p + 1) → E)
    (hY : (radauCollocationTableau p).IsStageSolutionNonauto f_cut t_k dt (y t_k) Y)
    (hY_stage_bd : ‖Y - (fun j ↦ y (radauNode t_k dt p j))‖ ≤
      2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2)) :
    ∀ s : ℕ,
      ‖(genSweep p σ f_cut t_k dt u_k)^[s] (exSDGInit p f_cut t_k dt u_k) - Y‖ ≤
        ((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ s * dt := by
  let M_0 : ℝ := (1 + L) ^ (p + 1) * C + C_init
  have hCi_nn : 0 ≤ C_init := by rw [hC_init]; positivity
  have hCs_nn : 0 ≤ C_sweep := by rw [hC_sweep]; have := sdgQuadBound_nonneg p; positivity
  have hM0_nn : 0 ≤ M_0 := by dsimp only [M_0]; positivity
  intro s
  induction s with
  | zero =>
    have hinit_tri : ‖exSDGInit p f_cut t_k dt u_k - Y‖ ≤
        ‖exSDGInit p f_cut t_k dt u_k - exSDGInit p f_cut t_k dt (y t_k)‖ +
        ‖exSDGInit p f_cut t_k dt (y t_k) - (fun j ↦ y (radauNode t_k dt p j))‖ +
        ‖Y - (fun j ↦ y (radauNode t_k dt p j))‖ := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub
        (exSDGInit p f_cut t_k dt u_k) (exSDGInit p f_cut t_k dt (y t_k)) Y
      have h2 : ‖exSDGInit p f_cut t_k dt (y t_k) - Y‖ ≤
          ‖exSDGInit p f_cut t_k dt (y t_k) - (fun j ↦ y (radauNode t_k dt p j))‖ +
          ‖Y - (fun j ↦ y (radauNode t_k dt p j))‖ := by
        rw [norm_sub_rev (exSDGInit p f_cut t_k dt (y t_k)) Y]
        exact (norm_sub_le_norm_sub_add_norm_sub Y (fun j ↦ y (radauNode t_k dt p j))
          (exSDGInit p f_cut t_k dt (y t_k))).trans_eq (by
            rw [norm_sub_rev (fun j ↦ y (radauNode t_k dt p j)) _, add_comm])
      linarith
    have h0_1 : ‖exSDGInit p f_cut t_k dt u_k - exSDGInit p f_cut t_k dt (y t_k)‖ ≤
        (1 + L) ^ (p + 1) * C * dt := by
      have hb := norm_exSDGInit_sub_le p (t_n := t_k) hdt_pos hL0 hcut_lip u_k (y t_k)
      have hpow : (1 + dt * L) ^ (p + 1) ≤ (1 + L) ^ (p + 1) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) _
      exact hb.trans ((mul_le_mul hpow huk_bd (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have h0_2 : ‖exSDGInit p f_cut t_k dt (y t_k) - (fun j ↦ y (radauNode t_k dt p j))‖ ≤
        (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
      have hb := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hB2_nn hcut_lip hode hy_cd2 hy_b2 m
      have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
      have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
      have hdt2 : dt ^ 2 ≤ dt := by nlinarith
      exact hb.trans (by gcongr)
    have h0_3 : ‖Y - (fun j ↦ y (radauNode t_k dt p j))‖ ≤
        2 * (B_coll / ((p + 1).factorial : ℝ)) * dt := by
      have hpow : dt ^ (p + 2) ≤ dt := by
        have h := pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ p + 2)
        rwa [pow_one] at h
      exact hY_stage_bd.trans (by gcongr)
    exact (hinit_tri.trans (add_le_add (add_le_add h0_1 h0_2) h0_3)).trans_eq
      (by rw [hC_init]; ring)
  | succ m ih_m =>
    rw [Function.iterate_succ_apply']
    have hfix : genSweep p σ f_cut t_k dt (y t_k) Y = Y :=
      genSweep_eq_self_of_radauCollocation p σ f_cut t_k dt (y t_k) hY
    conv_lhs => rw [← hfix]
    have hsw := norm_genSweep_sub_le p σ (t_n := t_k) hdt_pos hL0 hσ hcut_lip u_k (y t_k)
      ((genSweep p σ f_cut t_k dt u_k)^[m] (exSDGInit p f_cut t_k dt u_k)) Y
    have hpow_p : (1 + dt * L) ^ p ≤ (1 + L) ^ (p + 1) :=
      (pow_le_pow_left₀ (by positivity) (by nlinarith) p).trans
        (pow_le_pow_right₀ (by linarith) (Nat.le_succ p))
    have hpow_p' : (1 + dt * L) ^ p ≤ (1 + L) ^ p :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) p
    have hsw1 : (1 + dt * L) ^ p * ‖u_k - y t_k‖ ≤ (1 + L) ^ (p + 1) * C * dt :=
      (mul_le_mul hpow_p huk_bd (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hQ0 : 0 ≤ 1 + sdgQuadBound p := by linarith [sdgQuadBound_nonneg p]
    have hsw2 : dt * (L * ((p + 1 : ℝ) * (1 + dt * L) ^ p * (1 + sdgQuadBound p))) *
        ‖(genSweep p σ f_cut t_k dt u_k)^[m] (exSDGInit p f_cut t_k dt u_k) - Y‖ ≤
        dt * C_sweep * (M_0 * (C_sweep + 1) ^ m * dt) := by
      have hC_sw : L * ((p + 1 : ℝ) * (1 + dt * L) ^ p * (1 + sdgQuadBound p)) ≤ C_sweep := by
        rw [hC_sweep]; gcongr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hC_sw hdt_pos.le) ih_m
        (norm_nonneg _) (by positivity)
    have hdt2 : dt * C_sweep * (M_0 * (C_sweep + 1) ^ m * dt) ≤
        C_sweep * M_0 * (C_sweep + 1) ^ m * dt := by
      have hdt2' : dt * dt ≤ dt := by nlinarith
      have hc : 0 ≤ C_sweep * M_0 * (C_sweep + 1) ^ m := by positivity
      calc dt * C_sweep * (M_0 * (C_sweep + 1) ^ m * dt)
          = (dt * dt) * (C_sweep * M_0 * (C_sweep + 1) ^ m) := by ring
        _ ≤ dt * (C_sweep * M_0 * (C_sweep + 1) ^ m) := mul_le_mul_of_nonneg_right hdt2' hc
        _ = C_sweep * M_0 * (C_sweep + 1) ^ m * dt := by ring
    have hM0_le : (1 + L) ^ (p + 1) * C ≤ M_0 := by
      dsimp only [M_0]; exact le_add_of_nonneg_right hCi_nn
    have hpow_ge1 : 1 ≤ (C_sweep + 1) ^ m := one_le_pow₀ (by linarith)
    have h1_le : (1 + L) ^ (p + 1) * C * dt ≤ M_0 * (C_sweep + 1) ^ m * dt := by
      have h0 : M_0 ≤ M_0 * (C_sweep + 1) ^ m := le_mul_of_one_le_right hM0_nn hpow_ge1
      exact mul_le_mul_of_nonneg_right (hM0_le.trans h0) hdt_pos.le
    calc ‖genSweep p σ f_cut t_k dt u_k
            ((genSweep p σ f_cut t_k dt u_k)^[m] (exSDGInit p f_cut t_k dt u_k)) -
            genSweep p σ f_cut t_k dt (y t_k) Y‖
        ≤ (1 + L) ^ (p + 1) * C * dt + dt * C_sweep * (M_0 * (C_sweep + 1) ^ m * dt) :=
          hsw.trans (add_le_add hsw1 hsw2)
      _ ≤ M_0 * (C_sweep + 1) ^ m * dt + C_sweep * M_0 * (C_sweep + 1) ^ m * dt :=
          add_le_add h1_le hdt2
      _ = M_0 * (C_sweep + 1) ^ (m + 1) * dt := by rw [pow_succ']; ring

/-- Local tube coincidence for a single time step from `u_k` with `‖u_k - y t_k‖ ≤ C * dt`. -/
private lemma genSweep_step_eq_of_tube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (p K : ℕ) (σ : Fin p → ℝ) {f f_cut : ℝ → E → E} {y : ℝ → E}
    {t_k dt L B2 B_coll C : ℝ} (hdt_pos : 0 < dt) (hdt1 : dt ≤ 1)
    (hL0 : 0 ≤ L) (hB2_nn : 0 ≤ B2) (hBc_nn : 0 ≤ B_coll) (hC_nn : 0 ≤ C)
    (hσ : ∀ m : Fin p, |σ m| ≤ dt)
    (hcut_lip : ∀ t u v, ‖f_cut t u - f_cut t v‖ ≤ L * ‖u - v‖)
    (hstep_coll : dt * (radauCollocationTableau p).rowSumNorm * L ≤ 1 / 2)
    (hcut_eq : ∀ t ∈ Set.Icc t_k (t_k + dt), ∀ z, ‖z - y t‖ ≤ 1 → f_cut t z = f t z)
    (hode : ∀ t ∈ Set.Icc t_k (t_k + dt), HasDerivAt y (f_cut t (y t)) t)
    (hy_cd : ContDiffOn ℝ (2 * p + 2) y (Set.Icc t_k (t_k + dt)))
    (hy_b2 : ∀ t ∈ Set.Icc t_k (t_k + dt),
      ‖iteratedDerivWithin 2 y (Set.Icc t_k (t_k + dt)) t‖ ≤ B2)
    (hy_bp : ∀ t ∈ Set.Icc t_k (t_k + dt),
      ‖iteratedDerivWithin (p + 2) y (Set.Icc t_k (t_k + dt)) t‖ ≤ B_coll)
    (u_k : E) (huk_bd : ‖u_k - y t_k‖ ≤ C * dt) (huk_1 : ‖u_k - y t_k‖ ≤ 1)
    (hdt_init : dt * ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) ≤ 1)
    (hdt_sweep :
      let C_init := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
        2 * (B_coll / ((p + 1).factorial : ℝ))
      let C_sweep := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
      dt * (((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K + C_init) ≤ 1) :
    ((genSweep p σ f t_k dt u_k)^[K] (exSDGInit p f t_k dt u_k)) (Fin.last p) =
      ((genSweep p σ f_cut t_k dt u_k)^[K] (exSDGInit p f_cut t_k dt u_k)) (Fin.last p) := by
  let C_init : ℝ := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
    2 * (B_coll / ((p + 1).factorial : ℝ))
  let C_sweep : ℝ := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
  have hCi_nn : 0 ≤ C_init := by positivity
  have hCs_nn : 0 ≤ C_sweep := by dsimp only [C_sweep]; have := sdgQuadBound_nonneg p; positivity
  have hinit_dist : ∀ j : Fin (p + 1),
      ‖exSDGInit p f_cut t_k dt u_k j - y (radauNode t_k dt p j)‖ ≤ 1 := fun j ↦ by
    have h1 := norm_le_pi_norm (exSDGInit p f_cut t_k dt u_k - exSDGInit p f_cut t_k dt (y t_k)) j
    have h1' : ‖exSDGInit p f_cut t_k dt u_k j - exSDGInit p f_cut t_k dt (y t_k) j‖ ≤
        (1 + dt * L) ^ (p + 1) * ‖u_k - y t_k‖ :=
      h1.trans (norm_exSDGInit_sub_le p hdt_pos hL0 hcut_lip u_k (y t_k))
    have hpow_1L : (1 + dt * L) ^ (p + 1) ≤ (1 + L) ^ (p + 1) :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) _
    have h2 := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hB2_nn hcut_lip hode
      (hy_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2))) hy_b2 j
    have h2' : ‖exSDGInit p f_cut t_k dt (y t_k) j - y (radauNode t_k dt p j)‖ ≤
        (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
      have hpow1 : (1 + dt * L) ^ (j : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity) (by nlinarith) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp j.isLt))
      have hj1 : (j : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp j.isLt)
      exact h2.trans (by gcongr)
    have hdt2 : dt ^ 2 ≤ dt := by nlinarith
    have htri : ‖exSDGInit p f_cut t_k dt u_k j - y (radauNode t_k dt p j)‖ ≤
        ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) * dt := by
      calc ‖exSDGInit p f_cut t_k dt u_k j - y (radauNode t_k dt p j)‖
          ≤ ‖exSDGInit p f_cut t_k dt u_k j - exSDGInit p f_cut t_k dt (y t_k) j‖ +
              ‖exSDGInit p f_cut t_k dt (y t_k) j - y (radauNode t_k dt p j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (1 + L) ^ (p + 1) * (C * dt) +
              (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt := by
            refine add_le_add ?_ (h2'.trans (by gcongr))
            exact h1'.trans (mul_le_mul hpow_1L huk_bd (norm_nonneg _) (by positivity))
        _ = ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) * dt := by ring
    exact htri.trans (by linarith)
  set T_col := radauCollocationTableau p
  obtain ⟨Y, hY, _⟩ := T_col.existsUnique_isStageSolutionNonauto (θ := 1 / 2)
    (fun _ a b ↦ hcut_lip _ a b) hL0 ⟨by norm_num, by norm_num⟩
    ((abs_of_pos hdt_pos).symm ▸ hstep_coll) (y t_k)
  have hY_stage_bd : ‖Y - (fun j ↦ y (radauNode t_k dt p j))‖ ≤
      2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2) := by
    have hst := ButcherTableau.norm_collocation_stage_sub_exact_le
      (injective_radauUnitNode p) (fun j ↦ Set.Ioc_subset_Icc_self (radauUnitNode_mem_Ioc p j))
      (θ := 1 / 2) hdt_pos
      (hy_cd.of_le (by exact_mod_cast (by omega : p + 2 ≤ 2 * p + 2)))
      hode hy_bp (fun _ a b ↦ hcut_lip _ a b) hL0 (by norm_num) hstep_coll hY
    have hnorm_half : ((1 - (1 / 2 : ℝ))⁻¹) = 2 := by norm_num
    rw [hnorm_half] at hst
    simpa [T_col, radauCollocationTableau_def, radauNode_apply, mul_assoc] using hst
  have hdiff_r := norm_genSweep_iterate_sub_collocation_le p σ hdt_pos hdt1 hL0 hB2_nn hBc_nn
    hC_nn (rfl : C_init = _) (rfl : C_sweep = _) hσ hcut_lip hode
    (hy_cd.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2))) hy_b2 u_k huk_bd Y hY
    hY_stage_bd
  have hsweep_dist : ∀ r ≤ K, ∀ j : Fin (p + 1),
      ‖(genSweep p σ f_cut t_k dt u_k)^[r] (exSDGInit p f_cut t_k dt u_k) j -
        y (radauNode t_k dt p j)‖ ≤ 1 := by
    intro r hr j
    have hj_Y : ‖Y j - y (radauNode t_k dt p j)‖ ≤ C_init * dt := by
      have h1 := (norm_le_pi_norm (Y - fun i ↦ y (radauNode t_k dt p i)) j).trans hY_stage_bd
      have hpow : dt ^ (p + 2) ≤ dt := by
        have h := pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ p + 2)
        rwa [pow_one] at h
      have h2 : 2 * (B_coll / ((p + 1).factorial : ℝ)) ≤ C_init := by
        have hpos : 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by positivity
        exact le_add_of_nonneg_left hpos
      calc ‖Y j - y (radauNode t_k dt p j)‖
          ≤ 2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2) := h1
        _ ≤ C_init * dt := mul_le_mul h2 hpow (by positivity) hCi_nn
    have hr_pow : (C_sweep + 1) ^ r ≤ (C_sweep + 1) ^ K :=
      pow_le_pow_right₀ (by linarith [hCs_nn]) hr
    have hM0_nn : 0 ≤ (1 + L) ^ (p + 1) * C + C_init := by positivity
    have hdiff_K : ‖(genSweep p σ f_cut t_k dt u_k)^[r] (exSDGInit p f_cut t_k dt u_k) j -
        Y j‖ ≤ ((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K * dt := by
      have h1 := (norm_le_pi_norm _ j).trans (hdiff_r r)
      have h2 : ((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ r * dt ≤
          ((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K * dt :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_pow hM0_nn) hdt_pos.le
      exact h1.trans h2
    have htot : ‖(genSweep p σ f_cut t_k dt u_k)^[r] (exSDGInit p f_cut t_k dt u_k) j -
        y (radauNode t_k dt p j)‖ ≤
        dt * (((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K + C_init) := by
      have htri : ‖(genSweep p σ f_cut t_k dt u_k)^[r] (exSDGInit p f_cut t_k dt u_k) j -
            y (radauNode t_k dt p j)‖ ≤
          ‖(genSweep p σ f_cut t_k dt u_k)^[r] (exSDGInit p f_cut t_k dt u_k) j - Y j‖ +
            ‖Y j - y (radauNode t_k dt p j)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ (Y j) _
      exact htri.trans ((add_le_add hdiff_K hj_Y).trans_eq (by ring))
    exact htot.trans hdt_sweep
  have htube := genSweep_iterate_eq_of_tube p σ hdt_pos hcut_eq K huk_1 hinit_dist hsweep_dist
  exact congrArg (fun V ↦ V (Fin.last p)) htube.symm

/-- Master global convergence engine on `EuclideanSpace ℝ (Fin ns)` for any parameterized sweep
`genSweep p (σ dt)` with `|σ dt m| ≤ dt`. -/
private lemma genSweep_trajectory_global_error_le {ns : ℕ}
    (p K : ℕ) (σ : ℝ → Fin p → ℝ)
    (hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |σ dt m| ≤ dt)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (N : ℕ), 1 ≤ N →
        let dt := T / (N : ℝ)
        dt ≤ h₀ →
        ∀ n ≤ N,
          let traj : ℕ → EuclideanSpace ℝ (Fin ns) := Nat.rec u₀ fun k v ↦
            ((genSweep p (σ dt) f (0 + (k : ℝ) * dt) dt v)^[K]
              (exSDGInit p f (0 + (k : ℝ) * dt) dt v)) (Fin.last p)
          ‖traj n - u ((n : ℝ) * dt)‖ ≤ C * dt ^ (min (2 * p + 1) (K + 1)) := by
  have hT : 0 < T := hu_sol.1
  have hu_smooth : ContDiffOn ℝ (2 * p + 2) u (Set.Icc 0 T) := by
    exact_mod_cast contDiffOn_of_hasDerivAt_ode hT (hf.of_le (coe_le_infty (2 * p + 1))) hu_sol.2.2
  have hy_cont : ContinuousOn u (Set.Icc 0 T) := hu_smooth.continuousOn
  obtain ⟨f_cut, L, Bf, hL0, hBf0, hcut_smooth, hcut_lip, hcut_bd, hcut_eq⟩ :=
    exists_smooth_cutoff_on_tube hT hf hy_cont (2 * p + 2)
  have hu_ode_cut : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (f_cut t (u t)) t := fun t ht ↦ by
    have h1 := hu_sol.2.2 t ht
    rwa [← hcut_eq t ht (u t) (by simp)] at h1
  have huI : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hb_ex : ∀ k ≤ 2 * p + 2, ∃ B_k : ℝ, 0 ≤ B_k ∧ ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin k u (Set.Icc 0 T) t‖ ≤ B_k := fun k hk ↦ by
    have hcont_k : ContinuousOn (fun t ↦ ‖iteratedDerivWithin k u (Set.Icc 0 T) t‖)
        (Set.Icc 0 T) :=
      ((hu_smooth.continuousOn_iteratedDerivWithin (by exact_mod_cast hk) huI)).norm
    have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, Set.left_mem_Icc.mpr hT.le⟩
    obtain ⟨t_max, _, ht_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_isMaxOn hne hcont_k
    exact ⟨‖iteratedDerivWithin k u (Set.Icc 0 T) t_max‖, norm_nonneg _,
      fun t ht ↦ ht_max ht⟩
  choose B_fn hB_nn hB_bd using fun k : Fin (2 * p + 3) ↦ hb_ex k.1 (Nat.lt_succ_iff.mp k.isLt)
  let B_coll : ℝ := ∑ k : Fin (2 * p + 3), B_fn k
  have hBc_nn : 0 ≤ B_coll := Finset.sum_nonneg fun k _ ↦ hB_nn k
  have hB_all : ∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin k u (Set.Icc 0 T) t‖ ≤ B_coll := fun k hk t ht ↦
    (hB_bd ⟨k, Nat.lt_succ_of_le hk⟩ t ht).trans
      (Finset.single_le_sum (fun j _ ↦ hB_nn j)
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 * p + 3))))
  let B2 : ℝ := B_coll
  have hB2_nn : 0 ≤ B2 := hBc_nn
  obtain ⟨h_sc, hh_sc, C_coll, hCcoll_nn, hsuper⟩ :=
    norm_radauCollocation_last_superconvergence_le p
      (hcut_smooth.of_le (coe_le_infty (2 * p + 2))) hcut_lip hcut_bd (By := B_coll)
  let C_init : ℝ := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
    2 * (B_coll / ((p + 1).factorial : ℝ))
  let C_sweep : ℝ := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
  let C_loc : ℝ := C_coll + C_sweep ^ K * C_init
  let Λ : ℝ :=
    ((((p + 1 : ℝ) * (1 + L) ^ (p + 1) * L +
      L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p)) + 1) ^ K) *
      ((p + 1 : ℝ) * (1 + L) ^ (p + 1) * L +
        L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))))
  have hQ_nn : 0 ≤ sdgQuadBound p := sdgQuadBound_nonneg p
  have hCloc_nn : 0 ≤ C_loc := by
    dsimp only [C_loc, C_init, C_sweep]; positivity
  have hΛ_nn : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let envT : ℝ := gronwallEnvelope Λ T
  have henv_nn : 0 ≤ envT := gronwallEnvelope_nonneg hΛ_nn hT.le
  let C : ℝ := C_loc * envT
  have hC_nn : 0 ≤ C := mul_nonneg hCloc_nn henv_nn
  let q : ℕ := min (2 * p + 1) (K + 1)
  have hq_pos : 1 ≤ q := by dsimp only [q]; omega
  let denom_tube : ℝ :=
    max 1 (max (2 * (radauCollocationTableau p).rowSumNorm * L)
      (max (4 * C)
      (max (4 * ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)))
        (4 * (((1 + L) ^ (p + 1) * C + C_init) *
          (C_sweep + 1) ^ K + C_init)))))
  let h₀ : ℝ := min (min 1 h_sc) (1 / denom_tube)
  have hdenom_ge1 : 1 ≤ denom_tube := le_max_left _ _
  have hh0_pos : 0 < h₀ := lt_min (lt_min zero_lt_one hh_sc) (by positivity)
  refine ⟨C, h₀, hC_nn, hh0_pos, fun N hN hdt_h0 n hnN ↦ ?_⟩
  have hdt_pos : 0 < (T / (N : ℝ)) := by positivity
  set dt : ℝ := T / (N : ℝ)
  have hdt1 : dt ≤ 1 := hdt_h0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdt_sc : dt ≤ h_sc := hdt_h0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdt_denom : dt * denom_tube ≤ 1 := by
    have hdt_le : dt ≤ 1 / denom_tube := hdt_h0.trans (min_le_right _ _)
    have hdp : 0 < denom_tube := by linarith
    exact (le_div_iff₀ hdp).mp hdt_le
  have hstep_coll : dt * (radauCollocationTableau p).rowSumNorm * L ≤ 1 / 2 := by
    have hr_nn : 0 ≤ (radauCollocationTableau p).rowSumNorm :=
      (radauCollocationTableau p).rowSumNorm_nonneg
    have hle : 2 * (radauCollocationTableau p).rowSumNorm * L ≤ denom_tube :=
      (le_max_left _ _).trans (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  let traj_cut : ℕ → EuclideanSpace ℝ (Fin ns) := Nat.rec u₀ fun k v ↦
    ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt v)^[K]
      (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt v)) (Fin.last p)
  have hcut_step_err : ∀ m < N,
      ‖((genSweep p (σ dt) f_cut (0 + (m : ℝ) * dt) dt (u ((m : ℝ) * dt)))^[K]
          (exSDGInit p f_cut (0 + (m : ℝ) * dt) dt (u ((m : ℝ) * dt)))) (Fin.last p) -
        u (((m : ℝ) + 1) * dt)‖ ≤
      C_loc * dt ^ (q + 1) := by
    intro m hm
    let t_m : ℝ := (m : ℝ) * dt
    have hm1_le : (m : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hm
    have htm_nn : 0 ≤ t_m := mul_nonneg (Nat.cast_nonneg m) hdt_pos.le
    have htm_dt_le : t_m + dt ≤ T := by
      have h1 : t_m + dt = ((m : ℝ) + 1) * dt := by dsimp only [t_m]; ring
      rw [h1]
      have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      calc ((m : ℝ) + 1) * dt ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right hm1_le hdt_pos.le
        _ = T := by dsimp only [dt]; field_simp [hN_pos.ne']
    have hsub_I : Set.Icc t_m (t_m + dt) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc htm_nn htm_dt_le
    have hderiv_sub : ∀ k ≤ 2 * p + 2, ∀ s ∈ Set.Icc t_m (t_m + dt),
        iteratedDerivWithin k u (Set.Icc t_m (t_m + dt)) s =
          iteratedDerivWithin k u (Set.Icc 0 T) s := fun k hk s hs ↦
      congrArg (fun M ↦ M fun _ ↦ 1) (iteratedFDerivWithin_subset hsub_I
        (uniqueDiffOn_Icc (by linarith : t_m < t_m + dt)) huI
        (hu_smooth.of_le (by exact_mod_cast hk)) hs)
    have hres := norm_genSweep_iterate_last_sub_exact_le p K (σ dt)
      (f := f_cut) (y := u) (t_n := t_m) (dt := dt) (L := L) (B2 := B2)
      (B_coll := B_coll) (C_coll := C_coll) hdt_pos hdt1 hL0 hB2_nn hBc_nn hCcoll_nn
      (hσ dt hdt_pos) hcut_lip hstep_coll
      (fun s hs ↦ hu_ode_cut s (hsub_I hs))
      (hu_smooth.mono hsub_I)
      (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
      (fun k hk s hs ↦ by rw [hderiv_sub k hk s hs]; exact hB_all k hk s (hsub_I hs))
      (fun Y hY ↦ hsuper t_m dt u Y ⟨hdt_pos, hdt_sc⟩
        (fun s hs ↦ hu_ode_cut s (hsub_I hs))
        (fun k hk s hs ↦ by rw [hderiv_sub k hk s hs]; exact hB_all k hk s (hsub_I hs))
        hY)
    simpa [t_m, zero_add, add_mul, one_mul, C_loc, C_sweep, C_init, q] using hres
  have hcut_geom : ∀ m ≤ N, ‖traj_cut m - u ((m : ℝ) * dt)‖ ≤
      C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j := by
    intro m hm
    induction m with
    | zero => simp [traj_cut, hu_sol.2.1]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hm
      have ih_k := ih hk_lt.le
      change ‖((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
          (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p) -
        u (((k + 1 : ℕ) : ℝ) * dt)‖ ≤
        C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range (k + 1), (1 + dt * Λ) ^ j
      have hsplit : ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p) -
          u (((k + 1 : ℕ) : ℝ) * dt) =
          (((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p) -
          ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))) (Fin.last p)) +
          (((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))) (Fin.last p) -
          u (((k : ℝ) + 1) * dt)) := by
        push_cast; abel
      have hstab : ‖((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p) -
          ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))^[K]
            (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))) (Fin.last p)‖ ≤
          (1 + dt * Λ) * ‖traj_cut k - u ((k : ℝ) * dt)‖ :=
        (norm_le_pi_norm _ (Fin.last p)).trans (norm_genSweep_iterate_sub_le p (σ dt) hdt_pos hdt1
          hL0 (hσ dt hdt_pos) hcut_lip K (traj_cut k) (u ((k : ℝ) * dt)))
      have h1_le : (1 + dt * Λ) * ‖traj_cut k - u ((k : ℝ) * dt)‖ ≤
          (1 + dt * Λ) * (C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j) :=
        mul_le_mul_of_nonneg_left ih_k (by positivity)
      rw [hsplit]
      calc ‖(((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
              (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p) -
            ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))^[K]
              (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))) (Fin.last p)) +
            (((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))^[K]
              (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (u ((k : ℝ) * dt)))) (Fin.last p) -
            u (((k : ℝ) + 1) * dt))‖
          ≤ (1 + dt * Λ) * ‖traj_cut k - u ((k : ℝ) * dt)‖ + C_loc * dt ^ (q + 1) :=
            (norm_add_le _ _).trans (add_le_add hstab (hcut_step_err k hk_lt))
        _ ≤ (1 + dt * Λ) * (C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range k, (1 + dt * Λ) ^ j) +
              C_loc * dt ^ (q + 1) :=
            add_le_add h1_le le_rfl
        _ = C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range (k + 1), (1 + dt * Λ) ^ j := by
            rw [Finset.sum_range_succ']
            simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]
            ring
  have hcut_global : ∀ m ≤ N, ‖traj_cut m - u ((m : ℝ) * dt)‖ ≤ C * dt ^ q := by
    intro m hm
    have hgeom := hcut_geom m hm
    have hdt_env : dt * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j ≤ envT := by
      have hgron : dt * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j ≤
          gronwallEnvelope Λ ((m : ℝ) * dt) := by
        rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛ_pos
        · simp [← hΛ0, mul_comm]
        · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', geom_sum_eq (ne_of_gt (by nlinarith))]
          have hpow : (1 + dt * Λ) ^ m ≤ Real.exp (Λ * ((m : ℝ) * dt)) := calc
            (1 + dt * Λ) ^ m ≤ (Real.exp (dt * Λ)) ^ m :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (dt * Λ)]) m
            _ = Real.exp (Λ * ((m : ℝ) * dt)) := by rw [← Real.exp_nat_mul]; ring_nf
          have hident : dt * (((1 + dt * Λ) ^ m - 1) / (1 + dt * Λ - 1)) =
              ((1 + dt * Λ) ^ m - 1) / Λ := by
            have := hdt_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
          rw [hident]
          exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le
      have hmon : gronwallEnvelope Λ ((m : ℝ) * dt) ≤ envT := by
        have hmT : (m : ℝ) * dt ≤ T := by
          have hmN : (m : ℝ) ≤ N := by exact_mod_cast hm
          have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
          calc (m : ℝ) * dt ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right hmN hdt_pos.le
            _ = T := by dsimp only [dt]; field_simp [hN_pos.ne']
        dsimp only [envT]
        rcases eq_or_lt_of_le hΛ_nn with hΛ0 | hΛ_pos
        · simpa [← hΛ0] using hmT
        · rw [gronwallEnvelope_of_ne_zero hΛ_pos.ne', gronwallEnvelope_of_ne_zero hΛ_pos.ne']
          refine div_le_div_of_nonneg_right ?_ hΛ_pos.le
          have := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmT hΛ_pos.le)
          linarith
      exact hgron.trans hmon
    calc ‖traj_cut m - u ((m : ℝ) * dt)‖
        ≤ C_loc * dt ^ (q + 1) * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j := hgeom
      _ = C_loc * dt ^ q * (dt * ∑ j ∈ Finset.range m, (1 + dt * Λ) ^ j) := by
          rw [pow_succ]; ring
      _ ≤ C_loc * dt ^ q * envT := by gcongr
      _ = C * dt ^ q := by dsimp only [C]; ring
  let traj : ℕ → EuclideanSpace ℝ (Fin ns) := Nat.rec u₀ fun k v ↦
    ((genSweep p (σ dt) f (0 + (k : ℝ) * dt) dt v)^[K]
      (exSDGInit p f (0 + (k : ℝ) * dt) dt v)) (Fin.last p)
  have htraj_eq : ∀ m ≤ N, traj m = traj_cut m := by
    intro m hm
    induction m with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hm
      have ih_k : traj k = traj_cut k := ih hk_lt.le
      change ((genSweep p (σ dt) f (0 + (k : ℝ) * dt) dt (traj k))^[K]
          (exSDGInit p f (0 + (k : ℝ) * dt) dt (traj k))) (Fin.last p) =
        ((genSweep p (σ dt) f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))^[K]
          (exSDGInit p f_cut (0 + (k : ℝ) * dt) dt (traj_cut k))) (Fin.last p)
      rw [ih_k]
      let t_k : ℝ := (k : ℝ) * dt
      have hk1_le : (k : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk_lt
      have htk_nn : 0 ≤ t_k := mul_nonneg (Nat.cast_nonneg k) hdt_pos.le
      have htk_dt_le : t_k + dt ≤ T := by
        have h1 : t_k + dt = ((k : ℝ) + 1) * dt := by dsimp only [t_k]; ring
        rw [h1]
        have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        calc ((k : ℝ) + 1) * dt ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right hk1_le hdt_pos.le
          _ = T := by dsimp only [dt]; field_simp [hN_pos.ne']
      have hsub_I : Set.Icc t_k (t_k + dt) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc htk_nn htk_dt_le
      have hcut_eq_k : ∀ t ∈ Set.Icc t_k (t_k + dt), ∀ z, ‖z - u t‖ ≤ 1 → f_cut t z = f t z :=
        fun t ht z hz ↦ hcut_eq t (hsub_I ht) z hz
      have hdt_q : dt ^ q ≤ dt := by
        simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 hq_pos
      have huk_bd : ‖traj_cut k - u t_k‖ ≤ C * dt :=
        (hcut_global k hk_lt.le).trans (mul_le_mul_of_nonneg_left hdt_q hC_nn)
      have huk_1 : ‖traj_cut k - u t_k‖ ≤ 1 := by
        have hle : 4 * C ≤ denom_tube :=
          (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
        have h14 : C * dt ≤ 1 / 4 := by
          have := mul_le_mul_of_nonneg_left hle hdt_pos.le
          linarith
        exact huk_bd.trans (by linarith)
      have hderiv_sub : ∀ r ≤ 2 * p + 2, ∀ s ∈ Set.Icc t_k (t_k + dt),
          iteratedDerivWithin r u (Set.Icc t_k (t_k + dt)) s =
            iteratedDerivWithin r u (Set.Icc 0 T) s := fun r hr s hs ↦
        congrArg (fun M ↦ M fun _ ↦ 1) (iteratedFDerivWithin_subset hsub_I
          (uniqueDiffOn_Icc (by linarith : t_k < t_k + dt)) huI
          (hu_smooth.of_le (by exact_mod_cast hr)) hs)
      have hdt_init :
          dt * ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) ≤ 1 := by
        have hle : 4 * ((1 + L) ^ (p + 1) * C + (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) ≤
            denom_tube :=
          (le_max_left _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have := mul_le_mul_of_nonneg_left hle hdt_pos.le
        linarith
      have hdt_sweep :
          dt * (((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K + C_init) ≤ 1 := by
        have hle : 4 * (((1 + L) ^ (p + 1) * C + C_init) * (C_sweep + 1) ^ K + C_init) ≤
            denom_tube :=
          (le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        have := mul_le_mul_of_nonneg_left hle hdt_pos.le
        linarith
      simpa [t_k, zero_add] using genSweep_step_eq_of_tube p K (σ dt) hdt_pos hdt1 hL0 hB2_nn
        hBc_nn hC_nn (hσ dt hdt_pos) hcut_lip hstep_coll hcut_eq_k
        (fun s hs ↦ hu_ode_cut s (hsub_I hs))
        (hu_smooth.mono hsub_I)
        (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
        (fun s hs ↦ by
          rw [hderiv_sub (p + 2) (by omega) s hs]
          exact hB_all (p + 2) (by omega) s (hsub_I hs))
        (traj_cut k) huk_bd huk_1 hdt_init hdt_sweep
  change ‖traj n - u ((n : ℝ) * dt)‖ ≤ C * dt ^ q
  rw [htraj_eq n hnN]
  exact hcut_global n hnN

/-! ### 3. Public Convergence Theorems for `ExSDG` and `ExSDC`, `K = 2p`, and Adaptive Stopping -/

/-- **Global convergence of `ExSDG_p^K` on $\mathbb{R}^{n_s}$**:
if `f` is $C^\infty$ on $\mathbb{R} \times \mathbb{R}^{n_s}$ and `u` is a solution of
$u' = f(t, u)$ on $[0, T]$, then there exist $C \ge 0$ and $h_0 > 0$ such that for all uniform
step counts $N \ge 1$ with $\Delta t = T / N \le h_0$ and all $n \le N$,
$$\|u_n - u(n\Delta t)\| \le C \, \Delta t^{\min\{2p + 1, K + 1\}}.$$ -/
theorem exSDG_global_error_le {ns : ℕ} (p K : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (N : ℕ), 1 ≤ N →
        let dt := T / (N : ℝ)
        dt ≤ h₀ →
        ∀ n ≤ N,
          ‖exSDGTrajectory p K f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤
            C * dt ^ (min (2 * p + 1) (K + 1)) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |(dt / 2) * radauRefWeight p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_pos (mul_pos (half_pos hdt) (radauRefWeight_pos p m.castSucc))]
    have hle : radauRefWeight p m.castSucc ≤ 2 := by
      rw [← sum_radauRefWeight p]
      exact Finset.single_le_sum (fun k _ ↦ (radauRefWeight_pos p k).le) (Finset.mem_univ _)
    nlinarith
  obtain ⟨C, h₀, hC, hh0, hmain⟩ :=
    genSweep_trajectory_global_error_le p K (fun dt m ↦ (dt / 2) * radauRefWeight p m.castSucc)
      hσ hf hu_sol
  refine ⟨C, h₀, hC, hh0, fun N hN hdt_h0 n hnN ↦ ?_⟩
  have htraj_eq : ∀ m : ℕ, exSDGTrajectory p K f 0 (T / (N : ℝ)) u₀ m =
      Nat.rec u₀ (fun k v ↦ ((genSweep p (fun m ↦ ((T / (N : ℝ)) / 2) * radauRefWeight p m.castSucc)
        f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) v)^[K]
        (exSDGInit p f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) v)) (Fin.last p)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [exSDGTrajectory_succ, ih]
      rfl
  rw [htraj_eq n]
  exact hmain N hN hdt_h0 n hnN

/-- **Global convergence of repaired `ExSDC_p^K` on $\mathbb{R}^{n_s}$**:
under the repaired right Gauss–Radau SDC sweep (restoring the initial subinterval quadrature
term `(dt / 2) ∑_j S_{0,j} f(t_{n,j}, u_{n,j}^k)` at `t_{n,0}`), for $C^\infty$ vector fields
`f` and solutions `u` on $[0, T]$, there exist $C \ge 0$ and $h_0 > 0$ such that
$$\|u_n - u(n\Delta t)\| \le C \, \Delta t^{\min\{2p + 1, K + 1\}}$$
for all $\Delta t = T / N \le h_0$ and all $n \le N$. -/
theorem exSDC_global_error_le {ns : ℕ} (p K : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (N : ℕ), 1 ≤ N →
        let dt := T / (N : ℝ)
        dt ≤ h₀ →
        ∀ n ≤ N,
          ‖exSDCTrajectory p K f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤
            C * dt ^ (min (2 * p + 1) (K + 1)) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p,
      |radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_nonneg (radauNode_sub_nonneg hdt m)]
    exact radauNode_sub_le_dt hdt m
  obtain ⟨C, h₀, hC, hh0, hmain⟩ :=
    genSweep_trajectory_global_error_le p K
      (fun dt m ↦ radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc)
      hσ hf hu_sol
  refine ⟨C, h₀, hC, hh0, fun N hN hdt_h0 n hnN ↦ ?_⟩
  have hstep_indep : ∀ t_n (m : Fin p),
      radauNode t_n (T / (N : ℝ)) p m.succ - radauNode t_n (T / (N : ℝ)) p m.castSucc =
        radauNode 0 (T / (N : ℝ)) p m.succ - radauNode 0 (T / (N : ℝ)) p m.castSucc := by
    intro t_n m; simp only [radauNode_apply]; ring
  have htraj_eq : ∀ m : ℕ, exSDCTrajectory p K f 0 (T / (N : ℝ)) u₀ m =
      Nat.rec u₀ (fun k v ↦ ((genSweep p
        (fun i ↦ radauNode 0 (T / (N : ℝ)) p i.succ - radauNode 0 (T / (N : ℝ)) p i.castSucc)
        f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) v)^[K]
        (exSDGInit p f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) v)) (Fin.last p)) m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [exSDCTrajectory_succ, exSDCStep_apply, exSDCIterate_def, ih]
      have hsw_fun : exSDCSweep p f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) =
          genSweep p
            (fun i ↦ radauNode 0 (T / (N : ℝ)) p i.succ - radauNode 0 (T / (N : ℝ)) p i.castSucc)
            f (0 + (k : ℝ) * (T / (N : ℝ))) (T / (N : ℝ)) := by
        funext v U
        rw [exSDCSweep_eq_genSweep]
        simp only [hstep_indep]
      rw [hsw_fun]
  rw [htraj_eq n]
  exact hmain N hN hdt_h0 n hnN

/-- Optimal `(2p + 1)`-order global convergence of `ExSDG_p^{2p}` (`K = 2 * p`). -/
theorem exSDG_two_mul_global_error_le {ns : ℕ} (p : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (N : ℕ), 1 ≤ N →
        let dt := T / (N : ℝ)
        dt ≤ h₀ →
        ∀ n ≤ N,
          ‖exSDGTrajectory p (2 * p) f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤ C * dt ^ (2 * p + 1) := by
  simpa [Nat.min_self] using exSDG_global_error_le p (2 * p) hf hu_sol

/-- Optimal `(2p + 1)`-order global convergence of repaired `ExSDC_p^{2p}` (`K = 2 * p`). -/
theorem exSDC_two_mul_global_error_le {ns : ℕ} (p : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (N : ℕ), 1 ≤ N →
        let dt := T / (N : ℝ)
        dt ≤ h₀ →
        ∀ n ≤ N,
          ‖exSDCTrajectory p (2 * p) f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤ C * dt ^ (2 * p + 1) := by
  simpa [Nat.min_self] using exSDC_global_error_le p (2 * p) hf hu_sol


/-- **Non-vacuity nonlinear witness** for `exSDG_global_error_le`, `exSDC_global_error_le`, and
the adaptive residual indicator: for every `p, K : ℕ`, the autonomous non-globally-Lipschitz
Riccati-type ODE `u'(t) = -u(t)^2` on `[0, 1]` with `u(0) = 1` and exact solution
`u(t) = (1 + t)⁻¹` satisfies all hypotheses and global error bounds. -/
theorem exists_nonlinear_witness_exSDG_exSDC (p K : ℕ) :
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ y ↦ EuclideanSpace.single 0 (-(y 0) ^ 2)
    let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let u : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ EuclideanSpace.single 0 ((1 + t)⁻¹)
    ContDiff ℝ ∞ (Function.uncurry f) ∧
    IsODESolution f 1 u₀ u ∧
    ContDiffOn ℝ (2 * p + 2) u (Set.Icc 0 1) ∧
    (∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ (N : ℕ), 1 ≤ N →
      let dt := (1 : ℝ) / (N : ℝ)
      dt ≤ h₀ → ∀ n ≤ N,
        ‖exSDGTrajectory p K f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤
          C * dt ^ (min (2 * p + 1) (K + 1)) ∧
        ‖exSDCTrajectory p K f 0 dt u₀ n - u ((n : ℝ) * dt)‖ ≤
          C * dt ^ (min (2 * p + 1) (K + 1))) := by
  intro f u₀ u
  have hf_smooth : ContDiff ℝ ∞ (Function.uncurry f) := by
    have hcoord : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦ -((q.2 0) ^ 2)) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.comp contDiff_snd).pow 2).neg
    have hmap : Function.uncurry f = fun q : ℝ × EuclideanSpace ℝ (Fin 1) ↦
        (-((q.2 0) ^ 2)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ) := by
      ext q i; fin_cases i
      change (EuclideanSpace.single 0 (-(q.2 0) ^ 2)) 0 =
        ((-((q.2 0) ^ 2)) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ)) 0
      simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, ite_true,
        mul_one]
    rw [hmap]
    exact hcoord.smul contDiff_const
  have h1t_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + t ≠ 0 := fun _ ht ↦ by linarith [ht.1]
  have hu_sol : IsODESolution f 1 u₀ u := by
    refine ⟨one_pos, ?_, fun t ht ↦ ?_⟩
    · ext i; fin_cases i; simp [u, u₀]
    · have hsc : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-((1 + t)⁻¹) ^ 2) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) (1 : ℝ) t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hinv : HasDerivAt (fun s : ℝ ↦ (1 + s)⁻¹) (-1 / (1 + t) ^ 2) t :=
          HasDerivAt.inv h1 (h1t_ne t ht)
        have hderiv_eq : -1 / (1 + t) ^ 2 = -((1 + t)⁻¹) ^ 2 := by
          field_simp [h1t_ne t ht]
        rwa [hderiv_eq] at hinv
      have hvec : HasDerivAt u
          ((-(u t 0) ^ 2) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1) t := by
        have hu_eq : u = fun s : ℝ ↦ (1 + s)⁻¹ • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1 := by
          ext s i; fin_cases i; simp [u]
        rw [hu_eq]
        simpa [u] using hsc.smul_const (EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) (1 : ℝ))
      have hf_eq : f t (u t) =
          (-(u t 0) ^ 2) • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1 := by
        ext i; fin_cases i; simp [f]
      rwa [hf_eq]
  have hu_smooth : ContDiffOn ℝ (2 * p + 2) u (Set.Icc 0 1) := by
    have hinv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ (1 + t)⁻¹) (Set.Icc 0 1) :=
      (contDiff_const.add contDiff_id).contDiffOn.inv fun t ht ↦ h1t_ne t ht
    have hu_eq : u = fun s : ℝ ↦ (1 + s)⁻¹ • EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 1) 1 := by
      ext s i; fin_cases i; simp [u]
    rw [hu_eq]
    exact (hinv.of_le (coe_le_infty (2 * p + 2))).smul contDiffOn_const
  obtain ⟨C1, h1, hC1, hh1, hSDG⟩ := exSDG_global_error_le p K hf_smooth hu_sol
  obtain ⟨C2, h2, hC2, hh2, hSDC⟩ := exSDC_global_error_le p K hf_smooth hu_sol
  refine ⟨hf_smooth, hu_sol, hu_smooth, max C1 C2, min h1 h2, le_max_of_le_left hC1,
    lt_min hh1 hh2, fun N hN hdt n hn ↦ ⟨?_, ?_⟩⟩
  · exact (hSDG N hN (hdt.trans (min_le_left _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by positivity) _))
  · exact (hSDC N hN (hdt.trans (min_le_right _ _)) n hn).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by positivity) _))

end GlobalConvergence

end Papers.arxiv_2312_09592
