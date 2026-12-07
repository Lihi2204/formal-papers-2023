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

public import Papers.arxiv_2312_09592.TimeDiscretization.Convergence

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

/-!
# Adaptive Stopping Indicators for ExSDG and ExSDC

This module formalizes both the collocation stage-residual operator `radauStageResidual` with
stopping predicate `satisfiesAdaptiveIndicator` and the consecutive-iterate right-endpoint error
indicator `adaptiveIterateError` with stopping criterion `satisfiesAdaptiveStopping` (`eq:adapt`),
proving that on any smooth ODE trajectory:
1. the physical nodal polynomial `radauNodalFun` at the right endpoint $t_n + \Delta t$ evaluates
   to the final stage $U_p$, so $\|u_h^K(t_{n+1}^-) - u_h^{K-1}(t_{n+1}^-)\| =
   \|u_{n,p}^K - u_{n,p}^{K-1}\|$;
2. for every $K \ge 1$, consecutive iterates satisfy
   `adaptiveIterateError ≤ C * dt ^ (K + 1)` and hence meet any tolerance $\varepsilon > 0$ for
   sufficiently small $\Delta t > 0$; and
3. after $K = 2p$ sweeps, both `ExSDG` and repaired `ExSDC` achieve an $O(\Delta t^{2p+2})$ stage
   residual.

All results are proved under standard Lean axioms.

## Main declarations

All declarations below are in `namespace Papers.«arxiv-2312.09592»`:

* `radauStageResidual`, `radauStageResidual_def`, `radauStageResidual_zero`,
  `radauStageResidual_succ`, `radauStageResidual_eq_zero_iff`.
* `satisfiesAdaptiveIndicator`, `satisfiesAdaptiveIndicator_def`,
  `exists_satisfiesAdaptiveIndicator_exSDG`, `exists_satisfiesAdaptiveIndicator_exSDC`.
* `radauNodalFun_add_dt`, `norm_radauNodalFun_add_dt_sub_eq`,
  `norm_radauNodalFun_exSDGIterate_sub_eq`, `norm_radauNodalFun_exSDCIterate_sub_eq`.
* `adaptiveIterateError`, `adaptiveIterateError_def`, `adaptiveIterateError_apply`,
  `satisfiesAdaptiveStopping`, `satisfiesAdaptiveStopping_def`, `satisfiesAdaptiveStopping_iff`.
* `exists_adaptiveIterateError_exSDG_le`, `exists_adaptiveIterateError_exSDC_le`,
  `exists_dt_satisfiesAdaptiveStopping_exSDG`, `exists_dt_satisfiesAdaptiveStopping_exSDC`.

## Source correspondence

* `TimeDG_PP2023.tex` (`arXiv:2312.09592v2`, Section 4.3,
  lines 503–514, `\label{eq:adapt}`): `radauNodalFun_add_dt`, `norm_radauNodalFun_add_dt_sub_eq`,
  `adaptiveIterateError`, `satisfiesAdaptiveStopping`, `exists_adaptiveIterateError_exSDG_le`,
  `exists_adaptiveIterateError_exSDC_le`, `exists_dt_satisfiesAdaptiveStopping_exSDG`,
  `exists_dt_satisfiesAdaptiveStopping_exSDC`, `radauStageResidual`,
  `satisfiesAdaptiveIndicator`, `exists_satisfiesAdaptiveIndicator_exSDG`,
  `exists_satisfiesAdaptiveIndicator_exSDC`.

## Formalization notes

None (proved for `exSDGIterate` and repaired `exSDCIterate`).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Polynomial Matrix Topology ContDiff

namespace Papers.arxiv_2312_09592

section AdaptiveStopping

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

/-- Adaptive collocation stage-residual operator:
`radauStageResidual p f t_n dt u_n U 0 =`
`U 0 - (u_n + (dt / 2) ∑_j LWave_{0,j} ω_j f(t_{n,j}, U_j))`
and `radauStageResidual p f t_n dt u_n U (m+1) =`
`U (m+1) - (U m + (dt / 2) ∑_j LWave_{m+1,j} ω_j f(t_{n,j}, U_j))`. -/
def radauStageResidual {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) : Fin (p + 1) → E :=
  Fin.cases
    (U 0 - (u_n + (dt / 2) • ∑ j : Fin (p + 1),
      (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j)))
    (fun m ↦ U m.succ - (U m.castSucc + (dt / 2) • ∑ j : Fin (p + 1),
      (sdgMatrixLWave p m.succ j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j)))

theorem radauStageResidual_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    radauStageResidual p f t_n dt u_n U =
      Fin.cases
        (U 0 - (u_n + (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j)))
        (fun m ↦ U m.succ - (U m.castSucc + (dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p m.succ j * radauRefWeight p j) •
            f (radauNode t_n dt p j) (U j))) := rfl

@[simp, grind =]
theorem radauStageResidual_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    radauStageResidual p f t_n dt u_n U 0 =
      U 0 - (u_n + (dt / 2) • ∑ j : Fin (p + 1),
        (sdgMatrixLWave p 0 j * radauRefWeight p j) • f (radauNode t_n dt p j) (U j)) :=
  Fin.cases_zero

@[simp, grind =]
theorem radauStageResidual_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) (m : Fin p) :
    radauStageResidual p f t_n dt u_n U m.succ =
      U m.succ - (U m.castSucc + (dt / 2) • ∑ j : Fin (p + 1),
        (sdgMatrixLWave p m.succ j * radauRefWeight p j) •
          f (radauNode t_n dt p j) (U j)) :=
  Fin.cases_succ m

/-- The collocation stage residual vanishes if and only if `U` solves the implicit right
Gauss–Radau collocation system. -/
theorem radauStageResidual_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    radauStageResidual p f t_n dt u_n U = 0 ↔
      (radauCollocationTableau p).IsStageSolutionNonauto f t_n dt u_n U := by
  rw [radauCollocationTableau_isStageSolutionNonauto_iff_sdgMatrixLWave]
  constructor
  · intro h
    refine ⟨sub_eq_zero.mp ?_, fun m ↦ sub_eq_zero.mp ?_⟩
    · simpa [radauStageResidual_zero] using congr_fun h 0
    · simpa [radauStageResidual_succ] using congr_fun h m.succ
  · rintro ⟨h0, hm⟩
    ext m
    refine Fin.cases ?_ (fun k ↦ ?_) m
    · rw [Pi.zero_apply, radauStageResidual_zero, h0, sub_self]
    · rw [Pi.zero_apply, radauStageResidual_succ, hm k, sub_self]

/-- Adaptive residual stopping predicate: `‖R(U)‖ ≤ c * Δt^(2p + 2)`. -/
def satisfiesAdaptiveIndicator {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt c : ℝ) (u_n : E) (U : Fin (p + 1) → E) : Prop :=
  ‖radauStageResidual p f t_n dt u_n U‖ ≤ c * dt ^ (2 * p + 2)

theorem satisfiesAdaptiveIndicator_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (p : ℕ) (f : ℝ → E → E) (t_n dt c : ℝ) (u_n : E) (U : Fin (p + 1) → E) :
    satisfiesAdaptiveIndicator p f t_n dt c u_n U ↔
      ‖radauStageResidual p f t_n dt u_n U‖ ≤ c * dt ^ (2 * p + 2) := Iff.rfl

private lemma exists_satisfiesAdaptiveIndicator_genSweep {ns : ℕ} (p : ℕ) (σ : ℝ → Fin p → ℝ)
    (hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |σ dt m| ≤ dt)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (c h₀ : ℝ), 0 ≤ c ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        satisfiesAdaptiveIndicator p f t_n dt c (u t_n)
          ((genSweep p (σ dt) f t_n dt (u t_n))^[2 * p] (exSDGInit p f t_n dt (u t_n))) := by
  have hT : 0 < T := hu_sol.1
  have hu_smooth : ContDiffOn ℝ (2 * p + 2) u (Set.Icc 0 T) := by
    exact_mod_cast contDiffOn_of_hasDerivAt_ode hT (hf.of_le (coe_le_infty (2 * p + 1))) hu_sol.2.2
  have hy_cont : ContinuousOn u (Set.Icc 0 T) := hu_smooth.continuousOn
  obtain ⟨f_cut, L, _, hL0, _, _, hcut_lip, _, hcut_eq⟩ :=
    exists_smooth_cutoff_on_tube hT hf hy_cont 1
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
    exact ⟨‖iteratedDerivWithin k u (Set.Icc 0 T) t_max‖, norm_nonneg _, fun t ht ↦ ht_max ht⟩
  choose B_fn hB_nn hB_bd using fun k : Fin (2 * p + 3) ↦ hb_ex k.1 (Nat.lt_succ_iff.mp k.isLt)
  let B_coll : ℝ := ∑ k : Fin (2 * p + 3), B_fn k
  have hBc_nn : 0 ≤ B_coll := Finset.sum_nonneg fun k _ ↦ hB_nn k
  have hB_all : ∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin k u (Set.Icc 0 T) t‖ ≤ B_coll := fun k hk t ht ↦
    (hB_bd ⟨k, Nat.lt_succ_of_le hk⟩ t ht).trans
      (Finset.single_le_sum (fun j _ ↦ hB_nn j)
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 * p + 3))))
  let B2 : ℝ := B_coll
  let C_init : ℝ := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
    2 * (B_coll / ((p + 1).factorial : ℝ))
  let C_sweep : ℝ := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
  let Q := sdgQuadBound p
  have hQ : 0 ≤ Q := sdgQuadBound_nonneg p
  let c : ℝ := (2 + L * Q) * (C_sweep ^ (2 * p) * C_init)
  have hc_nn : 0 ≤ c := by dsimp only [c, C_sweep, C_init]; positivity
  let denom : ℝ := max 1 (max (2 * (radauCollocationTableau p).rowSumNorm * L)
    (4 * (C_init * (C_sweep + 1) ^ (2 * p) + C_init +
      (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2))))
  let h₀ : ℝ := min 1 (1 / denom)
  have hdenom_ge1 : 1 ≤ denom := le_max_left _ _
  have hh0_pos : 0 < h₀ := lt_min zero_lt_one (by positivity)
  refine ⟨c, h₀, hc_nn, hh0_pos, fun t_n dt hdt_pos hdt_h0 htn_nn htn_dt ↦ ?_⟩
  have hdt1 : dt ≤ 1 := hdt_h0.trans (min_le_left _ _)
  have hdt_denom : dt * denom ≤ 1 := by
    have hdt_le : dt ≤ 1 / denom := hdt_h0.trans (min_le_right _ _)
    exact (le_div_iff₀ (by linarith)).mp hdt_le
  have hstep_coll : dt * (radauCollocationTableau p).rowSumNorm * L ≤ 1 / 2 := by
    have hr_nn : 0 ≤ (radauCollocationTableau p).rowSumNorm :=
      (radauCollocationTableau p).rowSumNorm_nonneg
    have hle : 2 * (radauCollocationTableau p).rowSumNorm * L ≤ denom :=
      (le_max_left _ _).trans (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  have hsub_I : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc htn_nn htn_dt
  have hderiv_sub : ∀ k ≤ 2 * p + 2, ∀ s ∈ Set.Icc t_n (t_n + dt),
      iteratedDerivWithin k u (Set.Icc t_n (t_n + dt)) s =
        iteratedDerivWithin k u (Set.Icc 0 T) s := fun k hk s hs ↦
    congrArg (fun M ↦ M fun _ ↦ 1) (iteratedFDerivWithin_subset hsub_I
      (uniqueDiffOn_Icc (by linarith : t_n < t_n + dt)) huI
      (hu_smooth.of_le (by exact_mod_cast hk)) hs)
  set T_col := radauCollocationTableau p
  obtain ⟨Y, hY, _⟩ := T_col.existsUnique_isStageSolutionNonauto (θ := 1 / 2)
    (fun _ a b ↦ hcut_lip _ a b) hL0 ⟨by norm_num, by norm_num⟩
    ((abs_of_pos hdt_pos).symm ▸ hstep_coll) (u t_n)
  have hY_stage_bd : ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
      2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2) := by
    have hst := ButcherTableau.norm_collocation_stage_sub_exact_le
      (injective_radauUnitNode p) (fun j ↦ Set.Ioc_subset_Icc_self (radauUnitNode_mem_Ioc p j))
      (θ := 1 / 2) hdt_pos
      ((hu_smooth.of_le (by exact_mod_cast (by omega : p + 2 ≤ 2 * p + 2))).mono hsub_I)
      (fun s hs ↦ hu_ode_cut s (hsub_I hs))
      (fun s hs ↦ by
        rw [hderiv_sub (p + 2) (by omega) s hs]
        exact hB_all (p + 2) (by omega) s (hsub_I hs))
      (fun _ a b ↦ hcut_lip _ a b) hL0 (by norm_num) hstep_coll hY
    have hnorm_half : ((1 - (1 / 2 : ℝ))⁻¹) = 2 := by norm_num
    rw [hnorm_half] at hst
    simpa [T_col, radauCollocationTableau_def, radauNode_apply, mul_assoc] using hst
  have h0_diff : ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖ ≤ C_init * dt ^ 2 := by
    have htri : ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖ ≤
        ‖exSDGInit p f_cut t_n dt (u t_n) - (fun j ↦ u (radauNode t_n dt p j))‖ +
        ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
        (exSDGInit p f_cut t_n dt (u t_n)) (fun j ↦ u (radauNode t_n dt p j)) Y
    have hinit_pi : ‖exSDGInit p f_cut t_n dt (u t_n) - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
        (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
      have hb := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hBc_nn hcut_lip
        (fun s hs ↦ hu_ode_cut s (hsub_I hs))
        (hu_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2)) |>.mono hsub_I)
        (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
        m
      have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
      have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
      exact hb.trans (by gcongr)
    have hY_dt2 : ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
        2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 := by
      have hpow : dt ^ (p + 2) ≤ dt ^ 2 := pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega)
      exact hY_stage_bd.trans (by gcongr)
    calc ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖
        ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 +
            2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 :=
          htri.trans (add_le_add hinit_pi hY_dt2)
      _ = C_init * dt ^ 2 := by dsimp only [C_init]; ring
  have hk_diff : ∀ k : ℕ,
      ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[k]
          (exSDGInit p f_cut t_n dt (u t_n)) - Y‖ ≤
        C_sweep ^ k * C_init * dt ^ (k + 2) := by
    intro k
    induction k with
    | zero => simpa using h0_diff
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hfix : genSweep p (σ dt) f_cut t_n dt (u t_n) Y = Y :=
        genSweep_eq_self_of_radauCollocation p (σ dt) f_cut t_n dt (u t_n) hY
      conv_lhs => rw [← hfix]
      have hsw := norm_genSweep_sub_le p (σ dt) (t_n := t_n) hdt_pos hL0 (hσ dt hdt_pos) hcut_lip
        (u t_n) (u t_n)
        ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m] (exSDGInit p f_cut t_n dt (u t_n))) Y
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hsw
      have hpow_le : (1 + dt * L) ^ p ≤ (1 + L) ^ p :=
        pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) p
      have hQ0 : 0 ≤ 1 + sdgQuadBound p := by linarith [sdgQuadBound_nonneg p]
      have hsw' : ‖genSweep p (σ dt) f_cut t_n dt (u t_n)
            ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
              (exSDGInit p f_cut t_n dt (u t_n))) -
            genSweep p (σ dt) f_cut t_n dt (u t_n) Y‖ ≤
          dt * C_sweep *
            ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
              (exSDGInit p f_cut t_n dt (u t_n)) - Y‖ :=
        hsw.trans (by dsimp only [C_sweep]; gcongr)
      calc ‖genSweep p (σ dt) f_cut t_n dt (u t_n)
              ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
                (exSDGInit p f_cut t_n dt (u t_n))) -
              genSweep p (σ dt) f_cut t_n dt (u t_n) Y‖
          ≤ dt * C_sweep * (C_sweep ^ m * C_init * dt ^ (m + 2)) :=
            hsw'.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = C_sweep ^ (m + 1) * C_init * dt ^ (m + 1 + 2) := by
            rw [pow_succ', pow_succ']; ring
  have hCi_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  have hCs_nn : 0 ≤ C_sweep := by dsimp only [C_sweep]; positivity
  have htube : (genSweep p (σ dt) f_cut t_n dt (u t_n))^[2 * p]
        (exSDGInit p f_cut t_n dt (u t_n)) =
      (genSweep p (σ dt) f t_n dt (u t_n))^[2 * p] (exSDGInit p f t_n dt (u t_n)) := by
    have hinit_dist : ∀ m : Fin (p + 1),
        ‖exSDGInit p f_cut t_n dt (u t_n) m - u (radauNode t_n dt p m)‖ ≤ 1 := fun m ↦ by
      have hb := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hBc_nn hcut_lip
        (fun s hs ↦ hu_ode_cut s (hsub_I hs))
        (hu_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2)) |>.mono hsub_I)
        (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
        m
      have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
      have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
      have hdt2 : dt ^ 2 ≤ dt := by nlinarith [hdt_pos.le, hdt1]
      have h1 : ‖exSDGInit p f_cut t_n dt (u t_n) m - u (radauNode t_n dt p m)‖ ≤
          ((1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) * dt := hb.trans (by gcongr)
      have hle : 4 * ((1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) ≤ denom := by
        have : (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) ≤
            C_init * (C_sweep + 1) ^ (2 * p) + C_init +
              (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by
          linarith [mul_nonneg hCi_nn (pow_nonneg (by linarith : 0 ≤ C_sweep + 1) (2 * p))]
        exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left hle hdt_pos.le
      linarith
    have hsweep_dist : ∀ r ≤ 2 * p, ∀ m : Fin (p + 1),
        ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
            (exSDGInit p f_cut t_n dt (u t_n)) m -
          u (radauNode t_n dt p m)‖ ≤ 1 := fun r hr m ↦ by
      have h1 := (norm_le_pi_norm _ m).trans (hk_diff r)
      have h2 := (norm_le_pi_norm (Y - fun j ↦ u (radauNode t_n dt p j)) m).trans hY_stage_bd
      have hpow_r : dt ^ (r + 2) ≤ dt := by
        simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ r + 2)
      have hpow_p : dt ^ (p + 2) ≤ dt := by
        simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ p + 2)
      have hC_sw : C_sweep ^ r ≤ (C_sweep + 1) ^ (2 * p) :=
        (pow_le_pow_left₀ hCs_nn (by linarith) r).trans
          (pow_le_pow_right₀ (by linarith) hr)
      have hC_i : 2 * (B_coll / ((p + 1).factorial : ℝ)) ≤ C_init := by
        dsimp only [C_init]
        linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
      have htri : ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
            (exSDGInit p f_cut t_n dt (u t_n)) m - u (radauNode t_n dt p m)‖ ≤
          (C_init * (C_sweep + 1) ^ (2 * p) + C_init) * dt := by
        calc ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
                (exSDGInit p f_cut t_n dt (u t_n)) m - u (radauNode t_n dt p m)‖
            ≤ ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
                  (exSDGInit p f_cut t_n dt (u t_n)) m - Y m‖ +
                ‖Y m - u (radauNode t_n dt p m)‖ :=
              norm_sub_le_norm_sub_add_norm_sub _ (Y m) _
          _ ≤ (C_sweep + 1) ^ (2 * p) * C_init * dt + C_init * dt := by
              refine add_le_add ?_ (h2.trans (mul_le_mul hC_i hpow_p (by positivity) hCi_nn))
              exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_sw hCi_nn)
                hpow_r (by positivity) (by positivity))
          _ = (C_init * (C_sweep + 1) ^ (2 * p) + C_init) * dt := by ring
      have hle : 4 * (C_init * (C_sweep + 1) ^ (2 * p) + C_init) ≤ denom := by
        have : C_init * (C_sweep + 1) ^ (2 * p) + C_init ≤
            C_init * (C_sweep + 1) ^ (2 * p) + C_init +
              (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by
          linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
        exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      have := mul_le_mul_of_nonneg_left hle hdt_pos.le
      linarith
    have hsub_eq : ∀ t ∈ Set.Icc t_n (t_n + dt), ∀ z, ‖z - u t‖ ≤ 1 → f_cut t z = f t z :=
      fun t ht z hz ↦ hcut_eq t (hsub_I ht) z hz
    exact genSweep_iterate_eq_of_tube p (σ dt) hdt_pos hsub_eq (2 * p) (by simp)
      hinit_dist hsweep_dist
  let U := (genSweep p (σ dt) f t_n dt (u t_n))^[2 * p] (exSDGInit p f t_n dt (u t_n))
  have hU_tube : ∀ j : Fin (p + 1), ‖U j - u (radauNode t_n dt p j)‖ ≤ 1 := fun j ↦ by
    have h1 := (norm_le_pi_norm _ j).trans (hk_diff (2 * p))
    have h2 := (norm_le_pi_norm (Y - fun i ↦ u (radauNode t_n dt p i)) j).trans hY_stage_bd
    have hpow_r : dt ^ (2 * p + 2) ≤ dt := by
      simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ 2 * p + 2)
    have hpow_p : dt ^ (p + 2) ≤ dt := by
      simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ p + 2)
    have hC_sw : C_sweep ^ (2 * p) ≤ (C_sweep + 1) ^ (2 * p) :=
      pow_le_pow_left₀ hCs_nn (by linarith) (2 * p)
    have hC_i : 2 * (B_coll / ((p + 1).factorial : ℝ)) ≤ C_init := by
      dsimp only [C_init]; linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
    have htri : ‖U j - u (radauNode t_n dt p j)‖ ≤
        (C_init * (C_sweep + 1) ^ (2 * p) + C_init) * dt := by
      rw [show U = (genSweep p (σ dt) f_cut t_n dt (u t_n))^[2 * p]
        (exSDGInit p f_cut t_n dt (u t_n)) from htube.symm]
      calc ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[2 * p]
              (exSDGInit p f_cut t_n dt (u t_n)) j - u (radauNode t_n dt p j)‖
          ≤ ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[2 * p]
                (exSDGInit p f_cut t_n dt (u t_n)) j - Y j‖ +
              ‖Y j - u (radauNode t_n dt p j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ (Y j) _
        _ ≤ (C_sweep + 1) ^ (2 * p) * C_init * dt + C_init * dt := by
            refine add_le_add ?_ (h2.trans (mul_le_mul hC_i hpow_p (by positivity) hCi_nn))
            exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_sw hCi_nn)
              hpow_r (by positivity) (by positivity))
        _ = (C_init * (C_sweep + 1) ^ (2 * p) + C_init) * dt := by ring
    have hle : 4 * (C_init * (C_sweep + 1) ^ (2 * p) + C_init) ≤ denom := by
      have : C_init * (C_sweep + 1) ^ (2 * p) + C_init ≤
          C_init * (C_sweep + 1) ^ (2 * p) + C_init +
            (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by
        linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
      exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  have hsum_f_eq : ∀ i : Fin (p + 1),
      (∑ j : Fin (p + 1), (sdgMatrixLWave p i j * radauRefWeight p j) •
        f (radauNode t_n dt p j) (U j)) =
      ∑ j : Fin (p + 1), (sdgMatrixLWave p i j * radauRefWeight p j) •
        f_cut (radauNode t_n dt p j) (U j) := fun i ↦
    Finset.sum_congr rfl fun j _ ↦ by
      have hj_mem : radauNode t_n dt p j ∈ Set.Icc 0 T :=
        hsub_I (Set.Ioc_subset_Icc_self (radauNode_mem_Ioc (t_n := t_n) hdt_pos p j))
      rw [hcut_eq _ hj_mem (U j) (hU_tube j)]
  have hres_eq : radauStageResidual p f t_n dt (u t_n) U =
      radauStageResidual p f_cut t_n dt (u t_n) U := by
    ext m
    refine Fin.cases ?_ (fun k ↦ ?_) m
    · simp only [radauStageResidual_zero, hsum_f_eq 0]
    · simp only [radauStageResidual_succ, hsum_f_eq k.succ]
  have hY_res : radauStageResidual p f_cut t_n dt (u t_n) Y = 0 :=
    (radauStageResidual_eq_zero_iff p f_cut t_n dt (u t_n) Y).mpr hY
  rw [satisfiesAdaptiveIndicator_def, hres_eq]
  have hres_lip : ‖radauStageResidual p f_cut t_n dt (u t_n) U‖ ≤
      (2 + dt * L * Q) * ‖U - Y‖ := by
    have hsub : radauStageResidual p f_cut t_n dt (u t_n) U =
        radauStageResidual p f_cut t_n dt (u t_n) U -
        radauStageResidual p f_cut t_n dt (u t_n) Y := by rw [hY_res, sub_zero]
    rw [hsub]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
    have hq_bd : ∀ i : Fin (p + 1),
        ‖(dt / 2) • ∑ j : Fin (p + 1),
          (sdgMatrixLWave p i j * radauRefWeight p j) •
            (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖ ≤
          dt * L * Q * ‖U - Y‖ := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hdt_pos)]
      calc (dt / 2) * ‖∑ j : Fin (p + 1), (sdgMatrixLWave p i j * radauRefWeight p j) •
              (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖
          ≤ (dt / 2) * ∑ j : Fin (p + 1), |sdgMatrixLWave p i j * radauRefWeight p j| *
              ‖f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j)‖ := by
            refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
              (Finset.sum_le_sum fun j _ ↦ ?_)) (half_pos hdt_pos).le
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ (dt / 2) * ∑ j : Fin (p + 1),
              (2 * sSup ((fun s : ℝ ↦ |(radauLagrange p j).eval s|) '' Set.Icc (-1) 1)) *
                (L * ‖U - Y‖) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (half_pos hdt_pos).le
            exact mul_le_mul (abs_sdgMatrixLWave_mul_radauRefWeight_le i j)
              ((hcut_lip _ _ _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U - Y) j) hL0))
              (norm_nonneg _)
              (mul_nonneg (by norm_num) ((abs_nonneg _).trans
                (((radauLagrange p j).continuous.abs).continuousOn.le_sSup_image_Icc
                  (Set.left_mem_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)))))
        _ = dt * L * Q * ‖U - Y‖ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; simp only [Q, sdgQuadBound_def]; ring
    refine Fin.cases ?_ (fun k ↦ ?_) m
    · have hcomp0 : radauStageResidual p f_cut t_n dt (u t_n) U 0 -
          radauStageResidual p f_cut t_n dt (u t_n) Y 0 =
          (U 0 - Y 0) - (dt / 2) • ∑ j : Fin (p + 1),
            (sdgMatrixLWave p 0 j * radauRefWeight p j) •
              (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j)) := by
        simp only [radauStageResidual_zero, Finset.sum_sub_distrib, smul_sub]; abel
      rw [Pi.sub_apply, hcomp0]
      calc ‖(U 0 - Y 0) - (dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p 0 j * radauRefWeight p j) •
                (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖
          ≤ ‖U 0 - Y 0‖ + ‖(dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p 0 j * radauRefWeight p j) •
                (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖ :=
            norm_sub_le _ _
        _ ≤ ‖U - Y‖ + dt * L * Q * ‖U - Y‖ := add_le_add (norm_le_pi_norm (U - Y) 0) (hq_bd 0)
        _ ≤ (2 + dt * L * Q) * ‖U - Y‖ := by
            nlinarith [norm_nonneg (U - Y)]
    · have hcompk : radauStageResidual p f_cut t_n dt (u t_n) U k.succ -
          radauStageResidual p f_cut t_n dt (u t_n) Y k.succ =
          (U k.succ - Y k.succ) - (U k.castSucc - Y k.castSucc) -
            (dt / 2) • ∑ j : Fin (p + 1),
              (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
                (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j)) := by
        simp only [radauStageResidual_succ, Finset.sum_sub_distrib, smul_sub]; abel
      rw [Pi.sub_apply, hcompk]
      have htri_k : ‖(U k.succ - Y k.succ) - (U k.castSucc - Y k.castSucc)‖ ≤
          ‖U - Y‖ + ‖U - Y‖ :=
        (norm_sub_le _ _).trans (add_le_add
          (norm_le_pi_norm (U - Y) k.succ) (norm_le_pi_norm (U - Y) k.castSucc))
      calc ‖(U k.succ - Y k.succ) - (U k.castSucc - Y k.castSucc) -
              (dt / 2) • ∑ j : Fin (p + 1),
                (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
                  (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖
          ≤ ‖(U k.succ - Y k.succ) - (U k.castSucc - Y k.castSucc)‖ +
              ‖(dt / 2) • ∑ j : Fin (p + 1),
                (sdgMatrixLWave p k.succ j * radauRefWeight p j) •
                  (f_cut (radauNode t_n dt p j) (U j) - f_cut (radauNode t_n dt p j) (Y j))‖ :=
            norm_sub_le _ _
        _ ≤ (‖U - Y‖ + ‖U - Y‖) + dt * L * Q * ‖U - Y‖ := add_le_add htri_k (hq_bd k.succ)
        _ = (2 + dt * L * Q) * ‖U - Y‖ := by ring
  have h1LQ : 2 + dt * L * Q ≤ 2 + L * Q := by
    have : dt * (L * Q) ≤ 1 * (L * Q) := mul_le_mul_of_nonneg_right hdt1 (mul_nonneg hL0 hQ)
    linarith
  have hUY_bd : ‖U - Y‖ ≤ C_sweep ^ (2 * p) * C_init * dt ^ (2 * p + 2) := by
    rw [show U = (genSweep p (σ dt) f_cut t_n dt (u t_n))^[2 * p]
      (exSDGInit p f_cut t_n dt (u t_n)) from htube.symm]
    exact hk_diff (2 * p)
  exact hres_lip.trans ((mul_le_mul h1LQ hUY_bd (norm_nonneg _) (by positivity)).trans_eq
    (by dsimp only [c]; ring))

/-- Adaptive stopping realization for `ExSDG_p`: for sufficiently small `dt`, iterating `K = 2p`
explicit SDG sweeps satisfies `satisfiesAdaptiveIndicator` with `O(dt^(2p+2))` residual. -/
theorem exists_satisfiesAdaptiveIndicator_exSDG {ns : ℕ} (p : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (c h₀ : ℝ), 0 ≤ c ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        satisfiesAdaptiveIndicator p f t_n dt c (u t_n)
          (exSDGIterate p (2 * p) f t_n dt (u t_n)) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |(dt / 2) * radauRefWeight p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_pos (mul_pos (half_pos hdt) (radauRefWeight_pos p m.castSucc))]
    have hle : radauRefWeight p m.castSucc ≤ 2 := by
      rw [← sum_radauRefWeight p]
      exact Finset.single_le_sum (fun k _ ↦ (radauRefWeight_pos p k).le) (Finset.mem_univ _)
    nlinarith
  obtain ⟨c, h₀, hc, hh0, hmain⟩ :=
    exists_satisfiesAdaptiveIndicator_genSweep p
      (fun dt m ↦ (dt / 2) * radauRefWeight p m.castSucc) hσ hf hu_sol
  refine ⟨c, h₀, hc, hh0, fun t_n dt hdt hdt0 htn htn_dt ↦ ?_⟩
  have hfun : exSDGSweep p f t_n dt (u t_n) =
      genSweep p (fun m ↦ (dt / 2) * radauRefWeight p m.castSucc) f t_n dt (u t_n) := by
    funext V; exact exSDGSweep_eq_genSweep p f t_n dt (u t_n) V
  rw [exSDGIterate_def, hfun]
  exact hmain t_n dt hdt hdt0 htn htn_dt

/-- Adaptive stopping realization for repaired `ExSDC_p`. -/
theorem exists_satisfiesAdaptiveIndicator_exSDC {ns : ℕ} (p : ℕ)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (c h₀ : ℝ), 0 ≤ c ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        satisfiesAdaptiveIndicator p f t_n dt c (u t_n)
          (exSDCIterate p (2 * p) f t_n dt (u t_n)) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p,
      |radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_nonneg (radauNode_sub_nonneg hdt m)]
    exact radauNode_sub_le_dt hdt m
  obtain ⟨c, h₀, hc, hh0, hmain⟩ :=
    exists_satisfiesAdaptiveIndicator_genSweep p
      (fun dt m ↦ radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc) hσ hf hu_sol
  refine ⟨c, h₀, hc, hh0, fun t_n dt hdt hdt0 htn htn_dt ↦ ?_⟩
  have hstep_indep : ∀ m : Fin p,
      radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc =
        radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc := fun m ↦ by
    simp only [radauNode_apply]; ring
  have hfun : exSDCSweep p f t_n dt (u t_n) =
      genSweep p (fun m ↦ radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc)
        f t_n dt (u t_n) := by
    funext V
    rw [exSDCSweep_eq_genSweep]
    simp only [hstep_indep]
  rw [exSDCIterate_def, hfun]
  exact hmain t_n dt hdt hdt0 htn htn_dt
/-! ### Consecutive-Iterate Right-Endpoint Error Indicator and Stopping Criterion -/

/-- At the right subinterval endpoint $t_n + \Delta t$ (`dt ≠ 0`), the physical-interval right
Gauss–Radau nodal polynomial `radauNodalFun` evaluates to the final stage entry `U (Fin.last p)`. -/
theorem radauNodalFun_add_dt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) (U : Fin (p + 1) → E) :
    radauNodalFun t_n dt p U (t_n + dt) = U (Fin.last p) := by
  have h1 : t_n + dt = t_n + (dt / 2) * ((1 : ℝ) + 1) := by ring
  rw [h1, radauNodalFun_affine hdt, ← radauRefNode_last p,
    Finset.sum_eq_single (Fin.last p)]
  · rw [radauLagrange_def,
      Lagrange.eval_basis_self (injective_radauRefNode p).injOn (Finset.mem_univ _), one_smul]
  · intro m _ hm
    rw [radauLagrange_def, Lagrange.eval_basis_of_ne hm (Finset.mem_univ _), zero_smul]
  · intro hl; exact absurd (Finset.mem_univ _) hl

/-- Norm identity at the right subinterval endpoint $t_n + \Delta t$ (`dt ≠ 0`): the difference
between two right Gauss–Radau nodal polynomials at $t_n + \Delta t$ has norm equal to the norm of
their final stage difference `‖U (Fin.last p) - V (Fin.last p)‖`. -/
theorem norm_radauNodalFun_add_dt_sub_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p : ℕ) (U V : Fin (p + 1) → E) :
    ‖radauNodalFun t_n dt p U (t_n + dt) - radauNodalFun t_n dt p V (t_n + dt)‖ =
      ‖U (Fin.last p) - V (Fin.last p)‖ := by
  rw [radauNodalFun_add_dt hdt, radauNodalFun_add_dt hdt]

/-- Consecutive-iterate adaptive error indicator measuring the norm of the difference at the final
right Gauss–Radau stage `Fin.last p`: `‖U_curr (Fin.last p) - U_prev (Fin.last p)‖`. -/
def adaptiveIterateError {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (U_curr U_prev : Fin (p + 1) → E) : ℝ :=
  ‖U_curr (Fin.last p) - U_prev (Fin.last p)‖

/-- Definitional unfolding of `adaptiveIterateError`. -/
theorem adaptiveIterateError_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (U_curr U_prev : Fin (p + 1) → E) :
    adaptiveIterateError U_curr U_prev = ‖U_curr (Fin.last p) - U_prev (Fin.last p)‖ := rfl

/-- Evaluation of `adaptiveIterateError` on nodal stage vectors `U_curr` and `U_prev`. -/
@[simp, grind =]
theorem adaptiveIterateError_apply {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (U_curr U_prev : Fin (p + 1) → E) :
    adaptiveIterateError U_curr U_prev = ‖U_curr (Fin.last p) - U_prev (Fin.last p)‖ := rfl

/-- Consecutive-iterate adaptive stopping criterion requiring `adaptiveIterateError` to fall
strictly below a prescribed positive tolerance `ε`. -/
def satisfiesAdaptiveStopping {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (ε : ℝ) (U_curr U_prev : Fin (p + 1) → E) : Prop :=
  adaptiveIterateError U_curr U_prev < ε

/-- Definitional unfolding of `satisfiesAdaptiveStopping`. -/
theorem satisfiesAdaptiveStopping_def {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    (ε : ℝ) (U_curr U_prev : Fin (p + 1) → E) :
    satisfiesAdaptiveStopping ε U_curr U_prev = (adaptiveIterateError U_curr U_prev < ε) := rfl

/-- Characterization of `satisfiesAdaptiveStopping` in terms of `adaptiveIterateError`. -/
@[simp, grind =]
theorem satisfiesAdaptiveStopping_iff {E : Type*} [NormedAddCommGroup E] {p : ℕ}
    {ε : ℝ} {U_curr U_prev : Fin (p + 1) → E} :
    satisfiesAdaptiveStopping ε U_curr U_prev ↔
      adaptiveIterateError U_curr U_prev < ε := Iff.rfl

/-- Right-endpoint nodal polynomial difference for consecutive `exSDGIterate` sweeps (`K` and
`K - 1`) equals `adaptiveIterateError` and `‖u_{n,p}^K - u_{n,p}^{K-1}‖` whenever `dt ≠ 0`. -/
theorem norm_radauNodalFun_exSDGIterate_sub_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p K : ℕ) (f : ℝ → E → E) (u_n : E) :
    ‖radauNodalFun t_n dt p (exSDGIterate p K f t_n dt u_n) (t_n + dt) -
        radauNodalFun t_n dt p (exSDGIterate p (K - 1) f t_n dt u_n) (t_n + dt)‖ =
      adaptiveIterateError (exSDGIterate p K f t_n dt u_n)
        (exSDGIterate p (K - 1) f t_n dt u_n) :=
  norm_radauNodalFun_add_dt_sub_eq hdt p _ _

/-- Right-endpoint nodal polynomial difference for consecutive `exSDCIterate` sweeps (`K` and
`K - 1`) equals `adaptiveIterateError` and `‖u_{n,p}^K - u_{n,p}^{K-1}‖` whenever `dt ≠ 0`. -/
theorem norm_radauNodalFun_exSDCIterate_sub_eq {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    {t_n dt : ℝ} (hdt : dt ≠ 0) (p K : ℕ) (f : ℝ → E → E) (u_n : E) :
    ‖radauNodalFun t_n dt p (exSDCIterate p K f t_n dt u_n) (t_n + dt) -
        radauNodalFun t_n dt p (exSDCIterate p (K - 1) f t_n dt u_n) (t_n + dt)‖ =
      adaptiveIterateError (exSDCIterate p K f t_n dt u_n)
        (exSDCIterate p (K - 1) f t_n dt u_n) :=
  norm_radauNodalFun_add_dt_sub_eq hdt p _ _

private lemma exists_adaptiveIterateError_genSweep_le {ns : ℕ} (p : ℕ) {K : ℕ} (hK : 1 ≤ K)
    (σ : ℝ → Fin p → ℝ) (hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |σ dt m| ≤ dt)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        adaptiveIterateError
          ((genSweep p (σ dt) f t_n dt (u t_n))^[K] (exSDGInit p f t_n dt (u t_n)))
          ((genSweep p (σ dt) f t_n dt (u t_n))^[K - 1] (exSDGInit p f t_n dt (u t_n))) ≤
          C * dt ^ (K + 1) := by
  have hT : 0 < T := hu_sol.1
  have hu_smooth : ContDiffOn ℝ (2 * p + 2) u (Set.Icc 0 T) := by
    exact_mod_cast contDiffOn_of_hasDerivAt_ode hT (hf.of_le (coe_le_infty (2 * p + 1))) hu_sol.2.2
  have hy_cont : ContinuousOn u (Set.Icc 0 T) := hu_smooth.continuousOn
  obtain ⟨f_cut, L, _, hL0, _, _, hcut_lip, _, hcut_eq⟩ :=
    exists_smooth_cutoff_on_tube hT hf hy_cont 1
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
    exact ⟨‖iteratedDerivWithin k u (Set.Icc 0 T) t_max‖, norm_nonneg _, fun t ht ↦ ht_max ht⟩
  choose B_fn hB_nn hB_bd using fun k : Fin (2 * p + 3) ↦ hb_ex k.1 (Nat.lt_succ_iff.mp k.isLt)
  let B_coll : ℝ := ∑ k : Fin (2 * p + 3), B_fn k
  have hBc_nn : 0 ≤ B_coll := Finset.sum_nonneg fun k _ ↦ hB_nn k
  have hB_all : ∀ k ≤ 2 * p + 2, ∀ t ∈ Set.Icc 0 T,
      ‖iteratedDerivWithin k u (Set.Icc 0 T) t‖ ≤ B_coll := fun k hk t ht ↦
    (hB_bd ⟨k, Nat.lt_succ_of_le hk⟩ t ht).trans
      (Finset.single_le_sum (fun j _ ↦ hB_nn j)
        (Finset.mem_univ (⟨k, Nat.lt_succ_of_le hk⟩ : Fin (2 * p + 3))))
  let B2 : ℝ := B_coll
  let C_init : ℝ := (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) +
    2 * (B_coll / ((p + 1).factorial : ℝ))
  let C_sweep : ℝ := L * ((p + 1 : ℝ) * (1 + L) ^ p * (1 + sdgQuadBound p))
  have hQ : 0 ≤ sdgQuadBound p := sdgQuadBound_nonneg p
  have hCi_nn : 0 ≤ C_init := by dsimp only [C_init]; positivity
  have hCs_nn : 0 ≤ C_sweep := by dsimp only [C_sweep]; positivity
  let C : ℝ := C_sweep ^ K * C_init + C_sweep ^ (K - 1) * C_init
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  let denom : ℝ := max 1 (max (2 * (radauCollocationTableau p).rowSumNorm * L)
    (4 * (C_init * (C_sweep + 1) ^ K + C_init +
      (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2))))
  let h₀ : ℝ := min 1 (1 / denom)
  have hdenom_ge1 : 1 ≤ denom := le_max_left _ _
  have hh0_pos : 0 < h₀ := lt_min zero_lt_one (by positivity)
  refine ⟨C, h₀, hC_nn, hh0_pos, fun t_n dt hdt_pos hdt_h0 htn_nn htn_dt ↦ ?_⟩
  have hdt1 : dt ≤ 1 := hdt_h0.trans (min_le_left _ _)
  have hdt_denom : dt * denom ≤ 1 := by
    have hdt_le : dt ≤ 1 / denom := hdt_h0.trans (min_le_right _ _)
    exact (le_div_iff₀ (by linarith)).mp hdt_le
  have hstep_coll : dt * (radauCollocationTableau p).rowSumNorm * L ≤ 1 / 2 := by
    have hr_nn : 0 ≤ (radauCollocationTableau p).rowSumNorm :=
      (radauCollocationTableau p).rowSumNorm_nonneg
    have hle : 2 * (radauCollocationTableau p).rowSumNorm * L ≤ denom :=
      (le_max_left _ _).trans (le_max_right _ _)
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  have hsub_I : Set.Icc t_n (t_n + dt) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc htn_nn htn_dt
  have hderiv_sub : ∀ k ≤ 2 * p + 2, ∀ s ∈ Set.Icc t_n (t_n + dt),
      iteratedDerivWithin k u (Set.Icc t_n (t_n + dt)) s =
        iteratedDerivWithin k u (Set.Icc 0 T) s := fun k hk s hs ↦
    congrArg (fun M ↦ M fun _ ↦ 1) (iteratedFDerivWithin_subset hsub_I
      (uniqueDiffOn_Icc (by linarith : t_n < t_n + dt)) huI
      (hu_smooth.of_le (by exact_mod_cast hk)) hs)
  set T_col := radauCollocationTableau p
  obtain ⟨Y, hY, _⟩ := T_col.existsUnique_isStageSolutionNonauto (θ := 1 / 2)
    (fun _ a b ↦ hcut_lip _ a b) hL0 ⟨by norm_num, by norm_num⟩
    ((abs_of_pos hdt_pos).symm ▸ hstep_coll) (u t_n)
  have hY_stage_bd : ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
      2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ (p + 2) := by
    have hst := ButcherTableau.norm_collocation_stage_sub_exact_le
      (injective_radauUnitNode p) (fun j ↦ Set.Ioc_subset_Icc_self (radauUnitNode_mem_Ioc p j))
      (θ := 1 / 2) hdt_pos
      ((hu_smooth.of_le (by exact_mod_cast (by omega : p + 2 ≤ 2 * p + 2))).mono hsub_I)
      (fun s hs ↦ hu_ode_cut s (hsub_I hs))
      (fun s hs ↦ by
        rw [hderiv_sub (p + 2) (by omega) s hs]
        exact hB_all (p + 2) (by omega) s (hsub_I hs))
      (fun _ a b ↦ hcut_lip _ a b) hL0 (by norm_num) hstep_coll hY
    have hnorm_half : ((1 - (1 / 2 : ℝ))⁻¹) = 2 := by norm_num
    rw [hnorm_half] at hst
    simpa [T_col, radauCollocationTableau_def, radauNode_apply, mul_assoc] using hst
  have h0_diff : ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖ ≤ C_init * dt ^ 2 := by
    have htri : ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖ ≤
        ‖exSDGInit p f_cut t_n dt (u t_n) - (fun j ↦ u (radauNode t_n dt p j))‖ +
        ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ := by
      simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub
        (exSDGInit p f_cut t_n dt (u t_n)) (fun j ↦ u (radauNode t_n dt p j)) Y
    have hinit_pi : ‖exSDGInit p f_cut t_n dt (u t_n) - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
        (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
      have hb := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hBc_nn hcut_lip
        (fun s hs ↦ hu_ode_cut s (hsub_I hs))
        (hu_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2)) |>.mono hsub_I)
        (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
        m
      have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
        (pow_le_pow_left₀ (by positivity)
          (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) _).trans
          (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
      have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
      exact hb.trans (by gcongr)
    have hY_dt2 : ‖Y - (fun j ↦ u (radauNode t_n dt p j))‖ ≤
        2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 := by
      have hpow : dt ^ (p + 2) ≤ dt ^ 2 := pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega)
      exact hY_stage_bd.trans (by gcongr)
    calc ‖exSDGInit p f_cut t_n dt (u t_n) - Y‖
        ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) * dt ^ 2 +
            2 * (B_coll / ((p + 1).factorial : ℝ)) * dt ^ 2 :=
          htri.trans (add_le_add hinit_pi hY_dt2)
      _ = C_init * dt ^ 2 := by dsimp only [C_init]; ring
  have hk_diff : ∀ k : ℕ,
      ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[k]
          (exSDGInit p f_cut t_n dt (u t_n)) - Y‖ ≤
        C_sweep ^ k * C_init * dt ^ (k + 2) := by
    intro k
    induction k with
    | zero => simpa using h0_diff
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hfix : genSweep p (σ dt) f_cut t_n dt (u t_n) Y = Y :=
        genSweep_eq_self_of_radauCollocation p (σ dt) f_cut t_n dt (u t_n) hY
      conv_lhs => rw [← hfix]
      have hsw := norm_genSweep_sub_le p (σ dt) (t_n := t_n) hdt_pos hL0 (hσ dt hdt_pos) hcut_lip
        (u t_n) (u t_n)
        ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m] (exSDGInit p f_cut t_n dt (u t_n))) Y
      simp only [sub_self, norm_zero, mul_zero, zero_add] at hsw
      have hpow_le : (1 + dt * L) ^ p ≤ (1 + L) ^ p :=
        pow_le_pow_left₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) p
      have hQ0 : 0 ≤ 1 + sdgQuadBound p := by linarith [hQ]
      have hsw' : ‖genSweep p (σ dt) f_cut t_n dt (u t_n)
            ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
              (exSDGInit p f_cut t_n dt (u t_n))) -
            genSweep p (σ dt) f_cut t_n dt (u t_n) Y‖ ≤
          dt * C_sweep *
            ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
              (exSDGInit p f_cut t_n dt (u t_n)) - Y‖ :=
        hsw.trans (by dsimp only [C_sweep]; gcongr)
      calc ‖genSweep p (σ dt) f_cut t_n dt (u t_n)
              ((genSweep p (σ dt) f_cut t_n dt (u t_n))^[m]
                (exSDGInit p f_cut t_n dt (u t_n))) -
              genSweep p (σ dt) f_cut t_n dt (u t_n) Y‖
          ≤ dt * C_sweep * (C_sweep ^ m * C_init * dt ^ (m + 2)) :=
            hsw'.trans (mul_le_mul_of_nonneg_left ih (by positivity))
        _ = C_sweep ^ (m + 1) * C_init * dt ^ (m + 1 + 2) := by
            rw [pow_succ', pow_succ']; ring
  have hinit_dist : ∀ m : Fin (p + 1),
      ‖exSDGInit p f_cut t_n dt (u t_n) m - u (radauNode t_n dt p m)‖ ≤ 1 := fun m ↦ by
    have hb := norm_exSDGInit_sub_exact_le p hdt_pos hL0 hBc_nn hcut_lip
      (fun s hs ↦ hu_ode_cut s (hsub_I hs))
      (hu_smooth.of_le (by exact_mod_cast (by omega : 2 ≤ 2 * p + 2)) |>.mono hsub_I)
      (fun s hs ↦ by rw [hderiv_sub 2 (by omega) s hs]; exact hB_all 2 (by omega) s (hsub_I hs))
      m
    have hpow1 : (1 + dt * L) ^ (m : ℕ) ≤ (1 + L) ^ p :=
      (pow_le_pow_left₀ (by positivity)
        (by linarith [mul_le_mul_of_nonneg_right hdt1 hL0]) _).trans
        (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp m.isLt))
    have hm1 : (m : ℝ) + 1 ≤ (p : ℝ) + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.lt_succ_iff.mp m.isLt)
    have hdt2 : dt ^ 2 ≤ dt := by nlinarith [hdt_pos.le, hdt1]
    have h1 : ‖exSDGInit p f_cut t_n dt (u t_n) m - u (radauNode t_n dt p m)‖ ≤
        ((1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) * dt := hb.trans (by gcongr)
    have hle : 4 * ((1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2)) ≤ denom := by
      have : (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) ≤
          C_init * (C_sweep + 1) ^ K + C_init +
            (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by
        linarith [mul_nonneg hCi_nn (pow_nonneg (by linarith : 0 ≤ C_sweep + 1) K)]
      exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  have hsweep_dist : ∀ r ≤ K, ∀ m : Fin (p + 1),
      ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
          (exSDGInit p f_cut t_n dt (u t_n)) m -
        u (radauNode t_n dt p m)‖ ≤ 1 := fun r hr m ↦ by
    have h1 := (norm_le_pi_norm _ m).trans (hk_diff r)
    have h2 := (norm_le_pi_norm (Y - fun j ↦ u (radauNode t_n dt p j)) m).trans hY_stage_bd
    have hpow_r : dt ^ (r + 2) ≤ dt := by
      simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ r + 2)
    have hpow_p : dt ^ (p + 2) ≤ dt := by
      simpa using pow_le_pow_of_le_one hdt_pos.le hdt1 (by omega : 1 ≤ p + 2)
    have hC_sw : C_sweep ^ r ≤ (C_sweep + 1) ^ K :=
      (pow_le_pow_left₀ hCs_nn (by linarith) r).trans
        (pow_le_pow_right₀ (by linarith) hr)
    have hC_i : 2 * (B_coll / ((p + 1).factorial : ℝ)) ≤ C_init := by
      dsimp only [C_init]
      linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
    have htri : ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
          (exSDGInit p f_cut t_n dt (u t_n)) m - u (radauNode t_n dt p m)‖ ≤
        (C_init * (C_sweep + 1) ^ K + C_init) * dt := by
      calc ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
              (exSDGInit p f_cut t_n dt (u t_n)) m - u (radauNode t_n dt p m)‖
          ≤ ‖(genSweep p (σ dt) f_cut t_n dt (u t_n))^[r]
                (exSDGInit p f_cut t_n dt (u t_n)) m - Y m‖ +
              ‖Y m - u (radauNode t_n dt p m)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ (Y m) _
        _ ≤ (C_sweep + 1) ^ K * C_init * dt + C_init * dt := by
            refine add_le_add ?_ (h2.trans (mul_le_mul hC_i hpow_p (by positivity) hCi_nn))
            exact h1.trans (mul_le_mul (mul_le_mul_of_nonneg_right hC_sw hCi_nn)
              hpow_r (by positivity) (by positivity))
        _ = (C_init * (C_sweep + 1) ^ K + C_init) * dt := by ring
    have hle : 4 * (C_init * (C_sweep + 1) ^ K + C_init) ≤ denom := by
      have : C_init * (C_sweep + 1) ^ K + C_init ≤
          C_init * (C_sweep + 1) ^ K + C_init +
            (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) := by
        linarith [show 0 ≤ (1 + L) ^ p * ((p : ℝ) + 1) * (B2 / 2) by positivity]
      exact (mul_le_mul_of_nonneg_left this (by norm_num)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
    have := mul_le_mul_of_nonneg_left hle hdt_pos.le
    linarith
  have hsub_eq : ∀ t ∈ Set.Icc t_n (t_n + dt), ∀ z, ‖z - u t‖ ≤ 1 → f_cut t z = f t z :=
    fun t ht z hz ↦ hcut_eq t (hsub_I ht) z hz
  have htube_K : (genSweep p (σ dt) f_cut t_n dt (u t_n))^[K]
        (exSDGInit p f_cut t_n dt (u t_n)) =
      (genSweep p (σ dt) f t_n dt (u t_n))^[K] (exSDGInit p f t_n dt (u t_n)) :=
    genSweep_iterate_eq_of_tube p (σ dt) hdt_pos hsub_eq K (by simp) hinit_dist hsweep_dist
  have htube_prev : (genSweep p (σ dt) f_cut t_n dt (u t_n))^[K - 1]
        (exSDGInit p f_cut t_n dt (u t_n)) =
      (genSweep p (σ dt) f t_n dt (u t_n))^[K - 1] (exSDGInit p f t_n dt (u t_n)) :=
    genSweep_iterate_eq_of_tube p (σ dt) hdt_pos hsub_eq (K - 1) (by simp) hinit_dist
      fun r hr ↦ hsweep_dist r (hr.trans (Nat.sub_le K 1))
  rw [adaptiveIterateError_apply, ← htube_K, ← htube_prev]
  let U_K := (genSweep p (σ dt) f_cut t_n dt (u t_n))^[K] (exSDGInit p f_cut t_n dt (u t_n))
  let U_prev := (genSweep p (σ dt) f_cut t_n dt (u t_n))^[K - 1]
    (exSDGInit p f_cut t_n dt (u t_n))
  have hpow_K : dt ^ (K + 2) ≤ dt ^ (K + 1) :=
    pow_le_pow_of_le_one hdt_pos.le hdt1 (Nat.le_succ (K + 1))
  have hpow_prev : K - 1 + 2 = K + 1 := by omega
  calc ‖U_K (Fin.last p) - U_prev (Fin.last p)‖
      ≤ ‖U_K - U_prev‖ := norm_le_pi_norm (U_K - U_prev) (Fin.last p)
    _ ≤ ‖U_K - Y‖ + ‖U_prev - Y‖ := by
        simpa [norm_sub_rev] using norm_sub_le_norm_sub_add_norm_sub U_K Y U_prev
    _ ≤ C_sweep ^ K * C_init * dt ^ (K + 2) +
          C_sweep ^ (K - 1) * C_init * dt ^ (K - 1 + 2) :=
        add_le_add (hk_diff K) (hk_diff (K - 1))
    _ ≤ C_sweep ^ K * C_init * dt ^ (K + 1) +
          C_sweep ^ (K - 1) * C_init * dt ^ (K + 1) := by
        rw [hpow_prev]
        exact add_le_add (mul_le_mul_of_nonneg_left hpow_K (by positivity)) le_rfl
    _ = C * dt ^ (K + 1) := by dsimp only [C]; ring

/-- Order-`(K + 1)` decay of the consecutive-iterate adaptive error indicator `adaptiveIterateError`
for `ExSDG_p^K` (`1 ≤ K`) along any solution of a smooth ODE system on `[0, T]`. -/
theorem exists_adaptiveIterateError_exSDG_le {ns : ℕ} (p : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        adaptiveIterateError (exSDGIterate p K f t_n dt (u t_n))
          (exSDGIterate p (K - 1) f t_n dt (u t_n)) ≤ C * dt ^ (K + 1) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p, |(dt / 2) * radauRefWeight p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_pos (mul_pos (half_pos hdt) (radauRefWeight_pos p m.castSucc))]
    have hle : radauRefWeight p m.castSucc ≤ 2 := by
      rw [← sum_radauRefWeight p]
      exact Finset.single_le_sum (fun k _ ↦ (radauRefWeight_pos p k).le) (Finset.mem_univ _)
    nlinarith
  obtain ⟨C, h₀, hC, hh0, hmain⟩ :=
    exists_adaptiveIterateError_genSweep_le p hK
      (fun dt m ↦ (dt / 2) * radauRefWeight p m.castSucc) hσ hf hu_sol
  refine ⟨C, h₀, hC, hh0, fun t_n dt hdt hdt0 htn htn_dt ↦ ?_⟩
  have hfun : exSDGSweep p f t_n dt (u t_n) =
      genSweep p (fun m ↦ (dt / 2) * radauRefWeight p m.castSucc) f t_n dt (u t_n) := by
    funext V; exact exSDGSweep_eq_genSweep p f t_n dt (u t_n) V
  rw [exSDGIterate_def, exSDGIterate_def, hfun]
  exact hmain t_n dt hdt hdt0 htn htn_dt

/-- Order-`(K + 1)` decay of the consecutive-iterate adaptive error indicator `adaptiveIterateError`
for repaired `ExSDC_p^K` (`1 ≤ K`) along any solution of a smooth ODE system on
`[0, T]`. -/
theorem exists_adaptiveIterateError_exSDC_le {ns : ℕ} (p : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u) :
    ∃ (C h₀ : ℝ), 0 ≤ C ∧ 0 < h₀ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ h₀ → 0 ≤ t_n → t_n + dt ≤ T →
        adaptiveIterateError (exSDCIterate p K f t_n dt (u t_n))
          (exSDCIterate p (K - 1) f t_n dt (u t_n)) ≤ C * dt ^ (K + 1) := by
  have hσ : ∀ dt, 0 < dt → ∀ m : Fin p,
      |radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc| ≤ dt := by
    intro dt hdt m
    rw [abs_of_nonneg (radauNode_sub_nonneg hdt m)]
    exact radauNode_sub_le_dt hdt m
  obtain ⟨C, h₀, hC, hh0, hmain⟩ :=
    exists_adaptiveIterateError_genSweep_le p hK
      (fun dt m ↦ radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc) hσ hf hu_sol
  refine ⟨C, h₀, hC, hh0, fun t_n dt hdt hdt0 htn htn_dt ↦ ?_⟩
  have hstep_indep : ∀ m : Fin p,
      radauNode t_n dt p m.succ - radauNode t_n dt p m.castSucc =
        radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc := fun m ↦ by
    simp only [radauNode_apply]; ring
  have hfun : exSDCSweep p f t_n dt (u t_n) =
      genSweep p (fun m ↦ radauNode 0 dt p m.succ - radauNode 0 dt p m.castSucc)
        f t_n dt (u t_n) := by
    funext V
    rw [exSDCSweep_eq_genSweep]
    simp only [hstep_indep]
  rw [exSDCIterate_def, exSDCIterate_def, hfun]
  exact hmain t_n dt hdt hdt0 htn htn_dt

/-- Realization of the consecutive-iterate stopping criterion `satisfiesAdaptiveStopping` for
`ExSDG_p^K` (`1 ≤ K`): for every positive tolerance `ε > 0`, there exists `δ > 0` such that all
time steps `0 < dt ≤ δ` with `[t_n, t_n + dt] ⊆ [0, T]` satisfy
`satisfiesAdaptiveStopping ε (exSDGIterate p K ...) (exSDGIterate p (K - 1) ...)`. -/
theorem exists_dt_satisfiesAdaptiveStopping_exSDG {ns : ℕ} (p : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ δ → 0 ≤ t_n → t_n + dt ≤ T →
        satisfiesAdaptiveStopping ε (exSDGIterate p K f t_n dt (u t_n))
          (exSDGIterate p (K - 1) f t_n dt (u t_n)) := by
  obtain ⟨C, h₀, hC, hh0, hbd⟩ :=
    exists_adaptiveIterateError_exSDG_le p hK hf hu_sol
  have hC1 : 0 < C + 1 := by linarith
  let δ : ℝ := min (min h₀ 1) (ε / (C + 1))
  refine ⟨δ, lt_min (lt_min hh0 zero_lt_one) (div_pos hε hC1),
    fun t_n dt hdt hdt_δ htn htn_dt ↦ ?_⟩
  have hdt_h0 : dt ≤ h₀ := hdt_δ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdt1 : dt ≤ 1 := hdt_δ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdt_ε : dt ≤ ε / (C + 1) := hdt_δ.trans (min_le_right _ _)
  have hpow : dt ^ (K + 1) ≤ dt := by
    simpa using pow_le_pow_of_le_one hdt.le hdt1 (by omega : 1 ≤ K + 1)
  rw [satisfiesAdaptiveStopping_iff]
  calc adaptiveIterateError (exSDGIterate p K f t_n dt (u t_n))
          (exSDGIterate p (K - 1) f t_n dt (u t_n))
      ≤ C * dt ^ (K + 1) := hbd t_n dt hdt hdt_h0 htn htn_dt
    _ ≤ C * dt := mul_le_mul_of_nonneg_left hpow hC
    _ < (C + 1) * dt := by linarith
    _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdt_ε hC1.le
    _ = ε := mul_div_cancel₀ ε hC1.ne'

/-- Realization of the consecutive-iterate stopping criterion `satisfiesAdaptiveStopping` for
repaired `ExSDC_p^K` (`1 ≤ K`): for every positive tolerance `ε > 0`, there exists `δ > 0` such
that all time steps `0 < dt ≤ δ` with `[t_n, t_n + dt] ⊆ [0, T]` satisfy
`satisfiesAdaptiveStopping ε (exSDCIterate p K ...) (exSDCIterate p (K - 1) ...)`. -/
theorem exists_dt_satisfiesAdaptiveStopping_exSDC {ns : ℕ} (p : ℕ) {K : ℕ} (hK : 1 ≤ K)
    {f : ℝ → EuclideanSpace ℝ (Fin ns) → EuclideanSpace ℝ (Fin ns)}
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin ns)} {u : ℝ → EuclideanSpace ℝ (Fin ns)}
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hu_sol : IsODESolution f T u₀ u)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (t_n dt : ℝ), 0 < dt → dt ≤ δ → 0 ≤ t_n → t_n + dt ≤ T →
        satisfiesAdaptiveStopping ε (exSDCIterate p K f t_n dt (u t_n))
          (exSDCIterate p (K - 1) f t_n dt (u t_n)) := by
  obtain ⟨C, h₀, hC, hh0, hbd⟩ :=
    exists_adaptiveIterateError_exSDC_le p hK hf hu_sol
  have hC1 : 0 < C + 1 := by linarith
  let δ : ℝ := min (min h₀ 1) (ε / (C + 1))
  refine ⟨δ, lt_min (lt_min hh0 zero_lt_one) (div_pos hε hC1),
    fun t_n dt hdt hdt_δ htn htn_dt ↦ ?_⟩
  have hdt_h0 : dt ≤ h₀ := hdt_δ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hdt1 : dt ≤ 1 := hdt_δ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdt_ε : dt ≤ ε / (C + 1) := hdt_δ.trans (min_le_right _ _)
  have hpow : dt ^ (K + 1) ≤ dt := by
    simpa using pow_le_pow_of_le_one hdt.le hdt1 (by omega : 1 ≤ K + 1)
  rw [satisfiesAdaptiveStopping_iff]
  calc adaptiveIterateError (exSDCIterate p K f t_n dt (u t_n))
          (exSDCIterate p (K - 1) f t_n dt (u t_n))
      ≤ C * dt ^ (K + 1) := hbd t_n dt hdt hdt_h0 htn htn_dt
    _ ≤ C * dt := mul_le_mul_of_nonneg_left hpow hC
    _ < (C + 1) * dt := by linarith
    _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hdt_ε hC1.le
    _ = ε := mul_div_cancel₀ ε hC1.ne'

end AdaptiveStopping

end Papers.arxiv_2312_09592

