module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Shasha Xu, "Monotonicity of
   positive solutions for an indefinite logarithmic Laplacian equation", arXiv:2310.10440,
   https://arxiv.org/abs/2310.10440. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10440.BoundaryEstimate
public import Papers.arxiv_2310_10440.Nonexistence

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Sequences

/-!
# Monotonicity and Nonexistence of Positive Bounded Solutions (Theorems 1.1 and 1.2)

This module completes the direct method of moving planes for the indefinite logarithmic Laplacian
Dirichlet problem $L_\Delta u(x) = a(x_n) f(u(x))$ in $\Omega_\varphi \subset \mathbb{R}^n$
($n \ge 1$), $u = 0$ outside $\Omega_\varphi$, and establishes Theorems 1.1 and 1.2 of
`arXiv:2310.10440v1`: small-height nonnegativity of $w_\lambda$ (`reflectedDiff_nonneg_of_lt_add`),
continuation of $w_\lambda > 0$ to all $\lambda > l$ (`reflectedDiff_pos_of_gt`), strict and
weak monotonicity of $u$ in $x_n$ (`strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`,
`monoOn_lastCoord_of_isIndefLogLaplacianSol`), and nonexistence under coercivity condition (iv)
(`no_pos_bounded_indefLogLaplacianSol`).

## Main declarations

- `Papers.arxiv_2310_10440.reflectedDiff_nonneg_of_lt_add`: small-height nonnegativity of
  $w_\lambda$ on $H_\lambda$ for $\lambda \in (l, l + \delta)$.
- `Papers.arxiv_2310_10440.reflectedDiff_pos_of_gt`: strict positivity of $w_\lambda$ on
  $H_\lambda$ for all $\lambda > l$.
- `Papers.arxiv_2310_10440.strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`,
  `Papers.arxiv_2310_10440.monoOn_lastCoord_of_isIndefLogLaplacianSol`: Theorem 1.1
  monotonicity of positive bounded solutions in $x_n$.
- `Papers.arxiv_2310_10440.no_pos_bounded_indefLogLaplacianSol`: Theorem 1.2 nonexistence of
  positive bounded solutions under conditions (i)–(iv).

## Source correspondence

- Source preprint: `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`):
  - Theorem 1.1, Step 1 (Equations (26)–(28)):
    `Papers.arxiv_2310_10440.reflectedDiff_nonneg_of_lt_add`.
  - Theorem 1.1, Step 2 (Equations (29)–(35)):
    `Papers.arxiv_2310_10440.reflectedDiff_pos_of_gt`,
    `Papers.arxiv_2310_10440.strictMonoOn_lastCoord_of_isIndefLogLaplacianSol`,
    `Papers.arxiv_2310_10440.monoOn_lastCoord_of_isIndefLogLaplacianSol`.
  - Theorem 1.2:
    `Papers.arxiv_2310_10440.no_pos_bounded_indefLogLaplacianSol`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10440

open Filter MeasureTheory Metric Set Topology PaperLib.PDE
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-! ### Boundary nonnegativity and interior minimizers on sublevel slices -/

section SliceMinHelpers

variable {n : ℕ}

/-- Nonnegativity of $w_\lambda$ on the topological boundary $\partial H_\lambda$. -/
private lemma reflectedDiff_nonneg_of_mem_frontier_epigraphSlice (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) (lam : ℝ) {x : ℝ^[n]}
    (hx : x ∈ frontier (epigraphSlice hn φ lam)) :
    0 ≤ reflectedDiff hn u lam x := by
  rw [(isOpen_epigraphSlice hn hφ lam).frontier_eq, Set.mem_sdiff] at hx
  have hx_cl_ep : x ∈ closure (epigraphSet hn φ) :=
    closure_mono (fun y hy ↦
      (mem_epigraphSet_iff hn φ y).mpr ((mem_epigraphSlice_iff hn φ lam y).mp hy).1) hx.1
  have hx_cl_sig : x ∈ closure (lowerHalfSpace hn lam) :=
    closure_mono (epigraphSlice_subset_lowerHalfSpace hn φ lam) hx.1
  rw [closure_epigraphSet_of_continuous hn hφ.continuous, mem_ofPred_eq] at hx_cl_ep
  rw [closure_lowerHalfSpace hn lam, mem_ofPred_eq] at hx_cl_sig
  by_cases hlam : lastCoord hn x = lam
  · have href : hyperplaneReflect hn lam x = x :=
      (hyperplaneReflect_eq_self_iff hn lam x).mpr hlam
    simp [reflectedDiff_apply, reflectedFn_apply, href]
  · have hlt_lam : lastCoord hn x < lam := lt_of_le_of_ne hx_cl_sig hlam
    have hnot_ep : x ∉ epigraphSet hn φ := by
      rw [mem_epigraphSet_iff]
      intro hlt_φ
      exact hx.2 ((mem_epigraphSlice_iff hn φ lam x).mpr ⟨hlt_φ, hlt_lam⟩)
    rw [reflectedDiff_apply, reflectedFn_apply, hu.eq_zero_of_notMem hnot_ep, sub_zero]
    exact hu.u_nonneg _

/-- If $w_\lambda$ takes a strictly negative value in $H_\lambda$, then $w_\lambda$ attains a
strictly negative minimum at an interior point of $H_\lambda$. -/
private lemma exists_isMinOn_neg_epigraphSlice (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) (lam : ℝ)
    (hneg : ∃ y ∈ epigraphSlice hn φ lam, reflectedDiff hn u lam y < 0) :
    ∃ x₀ ∈ epigraphSlice hn φ lam,
      IsMinOn (reflectedDiff hn u lam) (epigraphSlice hn φ lam) x₀ ∧
        reflectedDiff hn u lam x₀ < 0 := by
  obtain ⟨y, hy_mem, hy_neg⟩ := hneg
  have hcomp : IsCompact (closure (epigraphSlice hn φ lam)) :=
    isCompact_closure_epigraphSlice hn hφ lam
  have hcont : ContinuousOn (reflectedDiff hn u lam) (closure (epigraphSlice hn φ lam)) :=
    continuousOn_reflectedDiff_closure_epigraphSlice hu.continuousOn_closure lam
  obtain ⟨x₀, hx₀_cl, hx₀_min⟩ := hcomp.exists_isMinOn ⟨y, subset_closure hy_mem⟩ hcont
  have hx₀_neg : reflectedDiff hn u lam x₀ < 0 :=
    lt_of_le_of_lt (hx₀_min (subset_closure hy_mem)) hy_neg
  have hx₀_mem : x₀ ∈ epigraphSlice hn φ lam := by
    by_contra hx₀_not
    have hx₀_fr : x₀ ∈ frontier (epigraphSlice hn φ lam) := by
      rw [(isOpen_epigraphSlice hn hφ lam).frontier_eq]
      exact ⟨hx₀_cl, hx₀_not⟩
    linarith [reflectedDiff_nonneg_of_mem_frontier_epigraphSlice hn hφ hu lam hx₀_fr]
  exact ⟨x₀, hx₀_mem, hx₀_min.of_subset subset_closure, hx₀_neg⟩

/-- Vertical derivative of $u$ along $t \mapsto (x', t)$ at any point where $u$ is Fréchet
differentiable. -/
private lemma hasDerivAt_u_snocCoord (hn : 1 ≤ n) {u : ℝ^[n] → ℝ} {x' : ℝ^[n - 1]} {t : ℝ}
    (hu : DifferentiableAt ℝ u (snocCoord hn x' t)) :
    HasDerivAt (fun s : ℝ ↦ u (snocCoord hn x' s))
      (fderiv ℝ u (snocCoord hn x' t) (lastUnitVec hn)) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ snocCoord hn x' s) (lastUnitVec hn) t := by
    have heq : (fun s : ℝ ↦ snocCoord hn x' s) =
        fun s : ℝ ↦ snocCoord hn x' 0 + s • lastUnitVec hn := by
      funext s
      rw [← snocCoord_zero_left hn s, snocCoord_add, add_zero, zero_add]
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (lastUnitVec hn)).const_add (snocCoord hn x' 0)
  exact hu.hasFDerivAt.comp_hasDerivAt t hline

end SliceMinHelpers

/-! ### Step 1: Small-height starting step (`\label{result:min}`, Step 1) -/

section SmallHeightStart

variable {n : ℕ}

/-- **Moving-planes starting step (`\label{result:min}`, Step 1)**: under hypotheses (i)–(iii)
and local Lipschitz continuity of $f$ on $[0, +\infty)$, there exists $\delta > 0$ such that
$w_\lambda(x) \ge 0$ for all $\lambda \in (l, l + \delta)$ and all $x \in H_\lambda$. -/
theorem reflectedDiff_nonneg_of_lt_add (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_sublog : HasSublogBoundaryCoeff (epigraphInf φ) a)
    (hf : HasPosMonotoneNonlin f)
    (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u) :
    ∃ δ > 0, ∀ lam ∈ Set.Ioo (epigraphInf φ) (epigraphInf φ + δ),
      ∀ x ∈ epigraphSlice hn φ lam, 0 ≤ reflectedDiff hn u lam x := by
  let l : ℝ := epigraphInf φ
  obtain ⟨C, hC0, hC⟩ := exists_bound_nonlinDiffQuot hf hf0 hu
  obtain ⟨c, hc0, hc_ker⟩ := exists_const_reflected_kernel_log_bound hn
  let V₁ : ℝ := volume.real (epigraphSlice hn φ (l + 1))
  have hV₁_nonneg : 0 ≤ V₁ := MeasureTheory.measureReal_nonneg
  have hCn_pos : 0 < logLaplacianConst n := logLaplacianConst_pos hn
  let m₁ : ℝ := (1 / 4 : ℝ) * Real.exp (-2 * V₁ / c)
  let m₂ : ℝ := (1 / 4 : ℝ) * Real.exp (-4 * |logLaplacianShift n| / (logLaplacianConst n * c))
  let m_bound : ℝ := min (1 / 16 : ℝ) (min m₁ m₂)
  have hm_bound_pos : 0 < m_bound := by
    dsimp only [m_bound, m₁, m₂]
    positivity
  have hε_pos : 0 < (logLaplacianConst n * c) / (8 * (C + 1)) := by positivity
  have hev_m : ∀ᶠ m in 𝓝[>] (0 : ℝ),
      m ∈ Set.Ioo (0 : ℝ) m_bound ∧
        a (l + m) / (-Real.log m) < (logLaplacianConst n * c) / (8 * (C + 1)) :=
    Filter.Eventually.and (Ioo_mem_nhdsGT hm_bound_pos) (ha_sublog.eventually_div_lt hε_pos)
  obtain ⟨m, ⟨hm_pos, hm_lt⟩, ha_div⟩ := hev_m.exists
  have hm_16 : m < 1 / 16 := lt_of_lt_of_le hm_lt (min_le_left _ _)
  have hm_m₁ : m < m₁ := lt_of_lt_of_le hm_lt ((min_le_right _ _).trans (min_le_left _ _))
  have hm_m₂ : m < m₂ := lt_of_lt_of_le hm_lt ((min_le_right _ _).trans (min_le_right _ _))
  have h4m_pos : 0 < 4 * m := by positivity
  have h4m_lt1 : 4 * m < 1 := by linarith
  let L_m : ℝ := Real.log (1 / 4) - Real.log m
  have hlog_4m : Real.log (1 / (4 * m)) = L_m := by
    have hdiv : (1 : ℝ) / (4 * m) = (1 / 4) / m := by ring
    rw [hdiv, Real.log_div (by norm_num) hm_pos.ne']
  have hneg_log_m_pos : 0 < -Real.log m :=
    neg_pos.mpr (Real.log_neg hm_pos (by linarith))
  have hLm_half : (1 / 2 : ℝ) * (-Real.log m) ≤ L_m := by
    have hsq : Real.log m ≤ 2 * Real.log (1 / 4) := by
      calc Real.log m ≤ Real.log ((1 / 4 : ℝ) ^ 2) :=
            Real.log_le_log hm_pos (by norm_num at hm_16 ⊢; linarith)
        _ = 2 * Real.log (1 / 4) := by rw [Real.log_pow]; norm_num
    dsimp only [L_m]
    linarith
  have hLm_pos : 0 < L_m := lt_of_lt_of_le (by positivity) hLm_half
  have hexp_bound : ∀ {A B : ℝ}, 0 < B → 4 * m ≤ Real.exp (-A / B) → A / B ≤ L_m := by
    intro A B _ h1
    have h2 : Real.exp (A / B) ≤ 1 / (4 * m) := by
      have hinv := inv_anti₀ h4m_pos h1
      rw [← Real.exp_neg, ← one_div] at hinv
      convert hinv using 2
      ring
    rw [← hlog_4m]
    exact (Real.log_le_log (Real.exp_pos _) h2).trans_eq' (Real.log_exp _)
  have hV₁_le : V₁ ≤ (c / 2) * L_m := by
    have hlog :=
      hexp_bound (A := 2 * V₁) hc0 (by dsimp only [m₁] at hm_m₁; ring_nf at hm_m₁ ⊢; linarith)
    linarith [(div_le_iff₀ hc0).mp hlog]
  have hshift_le : |logLaplacianShift n| ≤ logLaplacianConst n * ((c / 4) * L_m) := by
    have hlog :=
      hexp_bound (A := 4 * |logLaplacianShift n|) (mul_pos hCn_pos hc0)
        (by dsimp only [m₂] at hm_m₂; ring_nf at hm_m₂ ⊢; linarith)
    linarith [(div_le_iff₀ (mul_pos hCn_pos hc0)).mp hlog]
  have ha_C_lt : max (a (l + m)) 0 * C < logLaplacianConst n * ((c / 4) * L_m) := by
    have ha_mul : a (l + m) * (C + 1) < ((logLaplacianConst n * c) / 8) * (-Real.log m) := by
      have h1 := (div_lt_iff₀ hneg_log_m_pos).mp ha_div
      have h2 : ((logLaplacianConst n * c) / (8 * (C + 1))) * (-Real.log m) * (C + 1) =
          ((logLaplacianConst n * c) / 8) * (-Real.log m) := by
        field_simp [(by positivity : C + 1 ≠ 0)]
      nlinarith
    have hmax_lt :
        max (a (l + m)) 0 * (C + 1) < ((logLaplacianConst n * c) / 8) * (-Real.log m) := by
      rw [max_mul_of_nonneg _ _ (by positivity : 0 ≤ C + 1), zero_mul]
      exact max_lt ha_mul (by positivity)
    have hC_le : max (a (l + m)) 0 * C ≤ max (a (l + m)) 0 * (C + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_max_right _ _)
    have hhalf_mul : ((logLaplacianConst n * c) / 8) * (-Real.log m) ≤
        logLaplacianConst n * ((c / 4) * L_m) := by
      nlinarith [mul_pos hCn_pos hc0]
    linarith
  refine ⟨m / 2, half_pos hm_pos, fun lam hlam ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨x₀, hx₀_mem, hx₀_min, hx₀_neg⟩ := exists_isMinOn_neg_epigraphSlice hn hφ hu lam hnot
  have hx₀_sl := (mem_epigraphSlice_iff hn φ lam x₀).mp hx₀_mem
  have hx₀_ep : x₀ ∈ epigraphSet hn φ := (mem_epigraphSet_iff hn φ x₀).mpr hx₀_sl.1
  have hl_lt_x₀ : l < lastCoord hn x₀ := epigraphInf_lt_lastCoord_of_mem hn hφ hx₀_ep
  have hker_lb : c * L_m ≤
      ∫ y in lowerHalfSpace hn lam ∩ ball x₀ 1,
        1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n := by
    have h1 := hc_ker lam x₀ (2 * m) (by positivity) (by linarith) hx₀_sl.2 (by linarith [hlam.2])
    have h2 : 1 / (2 * (2 * m)) = 1 / (4 * m) := by ring
    rwa [h2, hlog_4m] at h1
  have hvol_le : volume.real (epigraphSlice hn φ lam) ≤ V₁ := by
    refine measureReal_mono (fun y hy ↦ ?_)
      (isBounded_epigraphSlice hn hφ (l + 1)).measure_lt_top.ne
    have hy' := (mem_epigraphSlice_iff hn φ lam y).mp hy
    exact (mem_epigraphSlice_iff hn φ (l + 1) y).mpr ⟨hy'.1, by linarith [hlam.2]⟩
  have hpv_le := logLaplacianPV_le_of_isMinOn_antisymmetric_small_height hn hφ
    (inLogTailSpace_reflectedDiff hn hu.inLogTailSpace lam)
    (isC11LocOn_reflectedDiff hφ hu.isC11LocOn lam)
    (reflectedDiff_hyperplaneReflect hn u lam)
    (fun y hy ↦ (reflectedDiff_pos_of_mem_reflectedGapSet hu hy).le)
    (fun y hy ↦ reflectedDiff_eq_zero_of_mem_exteriorHalfSet hu hy)
    hx₀_mem hx₀_min hx₀_neg
  have hdiff_ge : (c / 2) * L_m ≤
      (∫ y in lowerHalfSpace hn lam ∩ ball x₀ 1,
        1 / ‖x₀ - hyperplaneReflect hn lam y‖ ^ n) -
        volume.real (epigraphSlice hn φ lam) := by
    linarith
  have hpv_le' : logLaplacianPV (reflectedDiff hn u lam) x₀ ≤
      logLaplacianConst n * reflectedDiff hn u lam x₀ * ((c / 2) * L_m) :=
    hpv_le.trans (mul_le_mul_of_nonpos_left hdiff_ge
      (mul_nonpos_of_nonneg_of_nonpos hCn_pos.le hx₀_neg.le))
  have hL_le : logLaplacian (reflectedDiff hn u lam) x₀ ≤
      (logLaplacianConst n * ((c / 4) * L_m)) * reflectedDiff hn u lam x₀ := by
    rw [logLaplacian_def]
    have hshift_ge : -(logLaplacianConst n * ((c / 4) * L_m)) ≤ logLaplacianShift n :=
      (abs_le.mp hshift_le).1
    have h1 : logLaplacianShift n * reflectedDiff hn u lam x₀ ≤
        -(logLaplacianConst n * ((c / 4) * L_m)) * reflectedDiff hn u lam x₀ :=
      mul_le_mul_of_nonpos_right hshift_ge hx₀_neg.le
    linarith
  have hpde := le_logLaplacian_reflectedDiff hφ ha_mono hf hu hx₀_mem
  have hcomb : a (lastCoord hn x₀) * nonlinDiffQuot hn f u lam x₀ * reflectedDiff hn u lam x₀ ≤
      (logLaplacianConst n * ((c / 4) * L_m)) * reflectedDiff hn u lam x₀ :=
    hpde.trans hL_le
  have hquot_ge : logLaplacianConst n * ((c / 4) * L_m) ≤
      a (lastCoord hn x₀) * nonlinDiffQuot hn f u lam x₀ := by
    nlinarith
  have ha_le : a (lastCoord hn x₀) ≤ a (l + m) :=
    ha_mono.monotoneOn hl_lt_x₀ (by linarith : l < l + m) (by linarith [hx₀_sl.2, hlam.2])
  obtain ⟨hM_nonneg, hM_le⟩ := hC lam hlam.1 x₀ hx₀_mem
  have haM_le : a (lastCoord hn x₀) * nonlinDiffQuot hn f u lam x₀ ≤ max (a (l + m)) 0 * C :=
    mul_le_mul (ha_le.trans (le_max_left _ _)) hM_le hM_nonneg (le_max_right _ _)
  linarith

end SmallHeightStart

/-! ### Step 2: Moving the hyperplane to infinity (`\label{result:min}`, Step 2) -/

section MovingPlanesContinuation

variable {n : ℕ}

/-- **Moving-planes continuation to $+\infty$ (`\label{result:min}`, Step 2)**: for every
$\lambda > l$, the antisymmetric difference $w_\lambda(x) = u_\lambda(x) - u(x)$ is strictly
positive on $H_\lambda$. -/
theorem reflectedDiff_pos_of_gt (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_sublog : HasSublogBoundaryCoeff (epigraphInf φ) a)
    (hf : HasPosMonotoneNonlin f)
    (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    (hu_bdry_diff : ∀ x ∈ frontier (epigraphSet hn φ), DifferentiableAt ℝ u x)
    (hu_fderiv_cont : ContinuousOn (fderiv ℝ u) (closure (epigraphSet hn φ))) :
    ∀ lam > epigraphInf φ, ∀ x ∈ epigraphSlice hn φ lam, 0 < reflectedDiff hn u lam x := by
  let l : ℝ := epigraphInf φ
  let Λ : Set ℝ := {lam : ℝ | l < lam ∧
    ∀ μ ∈ Set.Ioo l lam, ∀ x ∈ epigraphSlice hn φ μ, 0 ≤ reflectedDiff hn u μ x}
  obtain ⟨δ₀, hδ₀, hstart⟩ := reflectedDiff_nonneg_of_lt_add hn hφ ha_mono ha_sublog hf hf0 hu
  have hΛ_ne : Λ.Nonempty := ⟨l + δ₀, by linarith, hstart⟩
  have hnot_bdd : ¬ BddAbove Λ := by
    intro hbdd
    let lam₀ : ℝ := sSup Λ
    have hlam₀_gt : l < lam₀ :=
      lt_of_lt_of_le (by linarith) (le_csSup hbdd ⟨by linarith, hstart⟩)
    have hw₀_nonneg : ∀ x ∈ epigraphSlice hn φ lam₀, 0 ≤ reflectedDiff hn u lam₀ x := by
      intro x hx
      have hx' := (mem_epigraphSlice_iff hn φ lam₀ x).mp hx
      let b : ℝ := max l (lastCoord hn x)
      have hb_lt : b < lam₀ := max_lt hlam₀_gt hx'.2
      let t : ℕ → ℝ := fun m ↦ lam₀ - (lam₀ - b) / ((m : ℝ) + 2)
      have ht_tendsto : Tendsto t atTop (𝓝 lam₀) := by
        have hdiv : Tendsto (fun m : ℕ ↦ (lam₀ - b) / ((m : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [t] using tendsto_const_nhds.sub hdiv
      have ht_nonneg : ∀ m : ℕ, 0 ≤ reflectedDiff hn u (t m) x := by
        intro m
        have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
        have hm_gt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
        have hstep_pos : 0 < (lam₀ - b) / ((m : ℝ) + 2) := div_pos (sub_pos.mpr hb_lt) hm_pos
        have hstep_lt : (lam₀ - b) / ((m : ℝ) + 2) < lam₀ - b :=
          div_lt_self (sub_pos.mpr hb_lt) hm_gt1
        have htm_gt_b : b < t m := by dsimp only [t]; linarith
        have htm_lt : t m < lam₀ := by dsimp only [t]; linarith
        obtain ⟨lam₁, hlam₁_mem, htm_lt_lam₁⟩ := exists_lt_of_lt_csSup hΛ_ne htm_lt
        have htm_Ioo : t m ∈ Set.Ioo l lam₁ :=
          ⟨lt_of_le_of_lt (le_max_left _ _) htm_gt_b, htm_lt_lam₁⟩
        have hx_tm : x ∈ epigraphSlice hn φ (t m) :=
          (mem_epigraphSlice_iff hn φ (t m) x).mpr
            ⟨hx'.1, lt_of_le_of_lt (le_max_right _ _) htm_gt_b⟩
        exact hlam₁_mem.2 (t m) htm_Ioo x hx_tm
      have hcont_t : Tendsto (fun m : ℕ ↦ reflectedDiff hn u (t m) x) atTop
          (𝓝 (reflectedDiff hn u lam₀ x)) := by
        have href_tendsto : Tendsto (fun m : ℕ ↦ hyperplaneReflect hn (t m) x) atTop
            (𝓝 (hyperplaneReflect hn lam₀ x)) := by
          have heq : (fun m : ℕ ↦ hyperplaneReflect hn (t m) x) =
              fun m : ℕ ↦ snocCoord hn (initCoords hn x) (2 * t m - lastCoord hn x) :=
            funext fun m ↦ hyperplaneReflect_apply hn (t m) x
          rw [heq, hyperplaneReflect_apply]
          have hp := (tendsto_const_nhds (x := initCoords hn x)).prodMk
            (((tendsto_const_nhds (x := (2 : ℝ))).mul ht_tendsto).sub
              (tendsto_const_nhds (x := lastCoord hn x)))
          rw [← nhds_prod_eq] at hp
          exact ((continuous_snocCoord hn).tendsto _).comp hp
        have href0_mem : hyperplaneReflect hn lam₀ x ∈ closure (epigraphSet hn φ) := by
          refine subset_closure ?_
          rw [mem_epigraphSet_iff, hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
          linarith [hx'.1, hx'.2]
        have hu_ref_tendsto : Tendsto (fun m : ℕ ↦ u (hyperplaneReflect hn (t m) x)) atTop
            (𝓝 (u (hyperplaneReflect hn lam₀ x))) := by
          refine (hu.continuousOn_closure.continuousWithinAt href0_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ href_tendsto
              (Eventually.of_forall fun m ↦ subset_closure ?_))
          rw [mem_epigraphSet_iff, hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
          have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
          have hm_gt1 : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
          have hstep_lt : (lam₀ - b) / ((m : ℝ) + 2) < lam₀ - b :=
            div_lt_self (sub_pos.mpr hb_lt) hm_gt1
          have htm_gt_b : b < t m := by dsimp only [t]; linarith
          have hxn_lt_tm : lastCoord hn x < t m := lt_of_le_of_lt (le_max_right _ _) htm_gt_b
          linarith [hx'.1]
        simpa [reflectedDiff_apply, reflectedFn_apply] using
          hu_ref_tendsto.sub (tendsto_const_nhds (x := u x))
      exact ge_of_tendsto' hcont_t ht_nonneg
    have hw₀_pos : ∀ x ∈ epigraphSlice hn φ lam₀, 0 < reflectedDiff hn u lam₀ x :=
      strong_max_principle_antisymmetric hn hφ hlam₀_gt
        (inLogTailSpace_reflectedDiff hn hu.inLogTailSpace lam₀)
        (isC11LocOn_reflectedDiff hφ hu.isC11LocOn lam₀)
        a (nonlinDiffQuot hn f u)
        (fun x hx ↦ le_logLaplacian_reflectedDiff hφ ha_mono hf hu hx)
        (reflectedDiff_hyperplaneReflect hn u lam₀)
        (fun x hx ↦ reflectedDiff_pos_of_mem_reflectedGapSet hu hx)
        (fun x hx ↦ reflectedDiff_eq_zero_of_mem_exteriorHalfSet hu hx)
        hw₀_nonneg
    have hex_step : ∀ k : ℕ, ∃ μ ∈ Set.Ioo lam₀ (lam₀ + 1 / ((k : ℝ) + 1)),
        ∃ x ∈ epigraphSlice hn φ μ,
          IsMinOn (reflectedDiff hn u μ) (epigraphSlice hn φ μ) x ∧
            reflectedDiff hn u μ x < 0 := by
      intro k
      have hex_neg : ∃ μ ∈ Set.Ioo lam₀ (lam₀ + 1 / ((k : ℝ) + 1)),
          ∃ y ∈ epigraphSlice hn φ μ, reflectedDiff hn u μ y < 0 := by
        by_contra hnone
        push Not at hnone
        have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := one_div_pos.mpr (by positivity)
        have hmem_Λ : lam₀ + 1 / ((k : ℝ) + 1) ∈ Λ := by
          refine ⟨by linarith, fun μ hμ x hx ↦ ?_⟩
          rcases lt_trichotomy μ lam₀ with hlt | rfl | hgt
          · obtain ⟨lam₁, hlam₁_mem, hμ_lt⟩ := exists_lt_of_lt_csSup hΛ_ne hlt
            exact hlam₁_mem.2 μ ⟨hμ.1, hμ_lt⟩ x hx
          · exact hw₀_nonneg x hx
          · exact hnone μ ⟨hgt, hμ.2⟩ x hx
        have hle_sup := le_csSup hbdd hmem_Λ
        linarith
      obtain ⟨μ, hμ, hy⟩ := hex_neg
      exact ⟨μ, hμ, exists_isMinOn_neg_epigraphSlice hn hφ hu μ hy⟩
    choose lam_raw hlam_raw_mem x_raw hx_raw_mem hx_raw_min hx_raw_neg using hex_step
    have hlam_raw_tendsto : Tendsto lam_raw atTop (𝓝 lam₀) := by
      have hup : Tendsto (fun k : ℕ ↦ lam₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 lam₀) := by
        have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa using tendsto_const_nhds.add h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun k ↦ (hlam_raw_mem k).1.le) (fun k ↦ (hlam_raw_mem k).2.le)
    have hx_raw_cl1 : ∀ k : ℕ, x_raw k ∈ closure (epigraphSlice hn φ (lam₀ + 1)) := by
      intro k
      refine subset_closure ?_
      have hx' := (mem_epigraphSlice_iff hn φ (lam_raw k) (x_raw k)).mp (hx_raw_mem k)
      have hk1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
      exact (mem_epigraphSlice_iff hn φ (lam₀ + 1) (x_raw k)).mpr
        ⟨hx'.1, by linarith [(hlam_raw_mem k).2]⟩
    obtain ⟨x₀, _, φ_sub, hφ_mono, hx_tendsto⟩ :=
      (isCompact_closure_epigraphSlice hn hφ (lam₀ + 1)).tendsto_subseq hx_raw_cl1
    let lam : ℕ → ℝ := lam_raw ∘ φ_sub
    let x : ℕ → ℝ^[n] := x_raw ∘ φ_sub
    have hlam_gt : ∀ k, lam₀ < lam k := fun k ↦ (hlam_raw_mem (φ_sub k)).1
    have hlam_tendsto : Tendsto lam atTop (𝓝 lam₀) :=
      hlam_raw_tendsto.comp hφ_mono.tendsto_atTop
    have hx_mem : ∀ k, x k ∈ epigraphSlice hn φ (lam k) := fun k ↦ hx_raw_mem (φ_sub k)
    have hx_min : ∀ k, IsMinOn (reflectedDiff hn u (lam k)) (epigraphSlice hn φ (lam k)) (x k) :=
      fun k ↦ hx_raw_min (φ_sub k)
    have hx_neg : ∀ k, reflectedDiff hn u (lam k) (x k) < 0 := fun k ↦ hx_raw_neg (φ_sub k)
    have hx₀_φ_le : φ (initCoords hn x₀) ≤ lastCoord hn x₀ :=
      le_of_tendsto_of_tendsto
        ((hφ.continuous.tendsto _).comp ((continuous_initCoords hn).tendsto x₀ |>.comp hx_tendsto))
        (((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto)
        (Eventually.of_forall fun k ↦
          ((mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)).1.le)
    have hx₀_le_lam₀ : lastCoord hn x₀ ≤ lam₀ :=
      le_of_tendsto_of_tendsto
        (((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto)
        hlam_tendsto
        (Eventually.of_forall fun k ↦
          ((mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)).2.le)
    have hx₀_cl : x₀ ∈ closure (epigraphSet hn φ) := by
      rw [closure_epigraphSet_of_continuous hn hφ.continuous]
      exact hx₀_φ_le
    have hx_ep : ∀ k, x k ∈ epigraphSet hn φ := fun k ↦
      (mem_epigraphSet_iff hn φ (x k)).mpr
        ((mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)).1
    have href_ep : ∀ k, hyperplaneReflect hn (lam k) (x k) ∈ epigraphSet hn φ := fun k ↦
      (mem_reflectedEpigraph_iff hn φ (lam k) (x k)).mp
        (epigraphSlice_subset_reflectedEpigraph hn φ (lam k) (hx_mem k))
    have href_tendsto : Tendsto (fun k ↦ hyperplaneReflect hn (lam k) (x k)) atTop
        (𝓝 (hyperplaneReflect hn lam₀ x₀)) := by
      have heq : (fun k ↦ hyperplaneReflect hn (lam k) (x k)) =
          fun k ↦ snocCoord hn (initCoords hn (x k)) (2 * lam k - lastCoord hn (x k)) :=
        funext fun k ↦ hyperplaneReflect_apply hn (lam k) (x k)
      rw [heq, hyperplaneReflect_apply]
      have hp := ((continuous_initCoords hn).tendsto x₀ |>.comp hx_tendsto).prodMk
        (((tendsto_const_nhds (x := (2 : ℝ))).mul hlam_tendsto).sub
          (((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto))
      rw [← nhds_prod_eq] at hp
      exact ((continuous_snocCoord hn).tendsto _).comp hp
    have href₀_cl : hyperplaneReflect hn lam₀ x₀ ∈ closure (epigraphSet hn φ) :=
      isClosed_closure.mem_of_tendsto href_tendsto
        (Eventually.of_forall fun k ↦ subset_closure (href_ep k))
    have hw_tendsto : Tendsto (fun k ↦ reflectedDiff hn u (lam k) (x k)) atTop
        (𝓝 (reflectedDiff hn u lam₀ x₀)) := by
      have h1 : Tendsto (fun k ↦ u (hyperplaneReflect hn (lam k) (x k))) atTop
          (𝓝 (u (hyperplaneReflect hn lam₀ x₀))) :=
        (hu.continuousOn_closure.continuousWithinAt href₀_cl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ href_tendsto
            (Eventually.of_forall fun k ↦ subset_closure (href_ep k)))
      have h2 : Tendsto (fun k ↦ u (x k)) atTop (𝓝 (u x₀)) :=
        (hu.continuousOn_closure.continuousWithinAt hx₀_cl).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_tendsto
            (Eventually.of_forall fun k ↦ subset_closure (hx_ep k)))
      simpa [reflectedDiff_apply, reflectedFn_apply] using h1.sub h2
    have hw₀_le : reflectedDiff hn u lam₀ x₀ ≤ 0 :=
      le_of_tendsto' hw_tendsto fun k ↦ (hx_neg k).le
    have hx₀_bdry : lastCoord hn x₀ = lam₀ := by
      by_contra hne
      have hlt_lam₀ : lastCoord hn x₀ < lam₀ := lt_of_le_of_ne hx₀_le_lam₀ hne
      by_cases hφ_lt : φ (initCoords hn x₀) < lastCoord hn x₀
      · have hx₀_sl : x₀ ∈ epigraphSlice hn φ lam₀ :=
          (mem_epigraphSlice_iff hn φ lam₀ x₀).mpr ⟨hφ_lt, hlt_lam₀⟩
        linarith [hw₀_pos x₀ hx₀_sl]
      · have hnot_ep : x₀ ∉ epigraphSet hn φ := by
          rw [mem_epigraphSet_iff]
          exact hφ_lt
        have href₀_ep : hyperplaneReflect hn lam₀ x₀ ∈ epigraphSet hn φ := by
          rw [mem_epigraphSet_iff, hyperplaneReflect_initCoords, hyperplaneReflect_lastCoord]
          linarith
        have hpos : 0 < reflectedDiff hn u lam₀ x₀ := by
          rw [reflectedDiff_apply, reflectedFn_apply, hu.eq_zero_of_notMem hnot_ep, sub_zero]
          exact hu.pos_of_mem href₀_ep
        linarith
    have hu_open : IsOpen (epigraphSet hn φ) := isOpen_epigraphSet_of_continuous hn hφ.continuous
    have hu_diff_on : DifferentiableOn ℝ u (epigraphSet hn φ) :=
      (isC11LocOn_iff.mp hu.isC11LocOn).1
    have hu_diff_x₀ : DifferentiableAt ℝ u x₀ := by
      have hx₀_union : x₀ ∈ epigraphSet hn φ ∪ frontier (epigraphSet hn φ) := by
        rwa [← closure_eq_self_union_frontier]
      rcases hx₀_union with hx₀_in | hx₀_fr
      · exact hu_diff_on.differentiableAt (hu_open.mem_nhds hx₀_in)
      · exact hu_bdry_diff x₀ hx₀_fr
    have hdu_x₀ : fderiv ℝ u x₀ (lastUnitVec hn) = 0 := by
      have hcrit : ∀ k : ℕ,
          fderiv ℝ u (hyperplaneReflect hn (lam k) (x k)) (lastUnitVec hn) +
            fderiv ℝ u (x k) (lastUnitVec hn) = 0 := by
        intro k
        let x' : ℝ^[n - 1] := initCoords hn (x k)
        let t₁ : ℝ := lastCoord hn (x k)
        have heq1 : snocCoord hn x' (2 * lam k - t₁) = hyperplaneReflect hn (lam k) (x k) :=
          (hyperplaneReflect_apply hn (lam k) (x k)).symm
        have heq2 : snocCoord hn x' t₁ = x k := snocCoord_initCoords_lastCoord hn (x k)
        let gk : ℝ → ℝ := fun t ↦
          u (snocCoord hn x' (2 * lam k - t)) - u (snocCoord hn x' t)
        have hloc : IsLocalMin gk t₁ := by
          have hmem_sl : snocCoord hn x' t₁ ∈ epigraphSlice hn φ (lam k) := by
            rw [heq2]; exact hx_mem k
          have hnhds : {t : ℝ | snocCoord hn x' t ∈ epigraphSlice hn φ (lam k)} ∈ 𝓝 t₁ :=
            ((isOpen_epigraphSlice hn hφ (lam k)).preimage
              ((continuous_snocCoord hn).comp (continuous_const.prodMk continuous_id))).mem_nhds
              hmem_sl
          refine Filter.Eventually.mono hnhds fun t ht ↦ ?_
          have hmin_t : reflectedDiff hn u (lam k) (x k) ≤
              reflectedDiff hn u (lam k) (snocCoord hn x' t) := hx_min k ht
          have heq_t : ∀ s : ℝ, reflectedDiff hn u (lam k) (snocCoord hn x' s) = gk s := fun s ↦ by
            simp [reflectedDiff_apply, reflectedFn_apply, hyperplaneReflect_apply, gk]
          rw [← heq2, heq_t t₁, heq_t t] at hmin_t
          exact hmin_t
        have hdiff1 : DifferentiableAt ℝ u (snocCoord hn x' (2 * lam k - t₁)) := by
          rw [heq1]; exact hu_diff_on.differentiableAt (hu_open.mem_nhds (href_ep k))
        have hdiff2 : DifferentiableAt ℝ u (snocCoord hn x' t₁) := by
          rw [heq2]; exact hu_diff_on.differentiableAt (hu_open.mem_nhds (hx_ep k))
        have hderiv1 : HasDerivAt (fun t : ℝ ↦ u (snocCoord hn x' (2 * lam k - t)))
            (-fderiv ℝ u (snocCoord hn x' (2 * lam k - t₁)) (lastUnitVec hn)) t₁ := by
          have hlin : HasDerivAt (fun t : ℝ ↦ 2 * lam k - t) (-1) t₁ := by
            simpa using (hasDerivAt_id t₁).const_sub (2 * lam k)
          exact ((hasDerivAt_u_snocCoord hn hdiff1).comp t₁ hlin).congr_deriv (by ring)
        have hzero := hloc.hasDerivAt_eq_zero (hderiv1.sub (hasDerivAt_u_snocCoord hn hdiff2))
        rw [heq1, heq2] at hzero
        linarith
      have hderiv_lim_of : ∀ {z : ℕ → ℝ^[n]} {z₀ : ℝ^[n]},
          (∀ k, z k ∈ epigraphSet hn φ) → Tendsto z atTop (𝓝 z₀) →
          z₀ ∈ closure (epigraphSet hn φ) →
          Tendsto (fun k ↦ fderiv ℝ u (z k) (lastUnitVec hn)) atTop
            (𝓝 (fderiv ℝ u z₀ (lastUnitVec hn))) := by
        intro z z₀ hz_ep hz_lim hz₀_mem
        exact ((ContinuousLinearMap.apply ℝ ℝ (lastUnitVec hn)).continuous.tendsto _).comp
          ((hu_fderiv_cont.continuousWithinAt hz₀_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz_lim
              (Eventually.of_forall fun k ↦ subset_closure (hz_ep k))))
      have hlim1 := hderiv_lim_of href_ep href_tendsto href₀_cl
      have hlim2 := hderiv_lim_of hx_ep hx_tendsto hx₀_cl
      have href₀_eq : hyperplaneReflect hn lam₀ x₀ = x₀ :=
        (hyperplaneReflect_eq_self_iff hn lam₀ x₀).mpr hx₀_bdry
      rw [href₀_eq] at hlim1
      have hsum_lim := tendsto_nhds_unique (hlim1.add hlim2)
        (tendsto_const_nhds (x := (0 : ℝ)) |>.congr fun k ↦ (hcrit k).symm)
      linarith
    have hmvt : ∀ k : ℕ, ∃ θ : ℝ,
        lastCoord hn (x k) < θ ∧ θ < 2 * lam k - lastCoord hn (x k) ∧
          reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k)) =
            2 * fderiv ℝ u (snocCoord hn (initCoords hn (x k)) θ) (lastUnitVec hn) := by
      intro k
      let x' : ℝ^[n - 1] := initCoords hn (x k)
      let t₁ : ℝ := lastCoord hn (x k)
      let t₂ : ℝ := 2 * lam k - t₁
      have hx' := (mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)
      have ht12 : t₁ < t₂ := by dsimp only [t₁, t₂]; linarith [hx'.2]
      let g : ℝ → ℝ := fun t ↦ u (snocCoord hn x' t)
      have hseg_ep : ∀ t ∈ Set.Icc t₁ t₂, snocCoord hn x' t ∈ epigraphSet hn φ := by
        intro t ht
        rw [mem_epigraphSet_iff, initCoords_snocCoord, lastCoord_snocCoord]
        linarith [hx'.1, ht.1]
      have hg_cont : ContinuousOn g (Set.Icc t₁ t₂) :=
        hu.continuousOn_closure.comp
          ((continuous_snocCoord hn).comp (continuous_const.prodMk continuous_id)).continuousOn
          (fun t ht ↦ subset_closure (hseg_ep t ht))
      have hg_deriv : ∀ t ∈ Set.Ioo t₁ t₂,
          HasDerivAt g (fderiv ℝ u (snocCoord hn x' t) (lastUnitVec hn)) t := by
        intro t ht
        exact hasDerivAt_u_snocCoord hn
          (hu_diff_on.differentiableAt (hu_open.mem_nhds (hseg_ep t (Ioo_subset_Icc_self ht))))
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := exists_hasDerivAt_eq_slope g _ ht12 hg_cont hg_deriv
      refine ⟨θ, hθ_mem.1, hθ_mem.2, ?_⟩
      have hgt₂ : g t₂ = reflectedFn hn u (lam k) (x k) := by
        dsimp only [g, t₂, x', t₁]
        rw [reflectedFn_apply, hyperplaneReflect_apply]
      have hgt₁ : g t₁ = u (x k) := by
        dsimp only [g, x', t₁]
        rw [snocCoord_initCoords_lastCoord]
      have hden_ne : lam k - t₁ ≠ 0 := sub_ne_zero.mpr hx'.2.ne'
      have ht_sub : t₂ - t₁ = 2 * (lam k - t₁) := by dsimp only [t₂]; ring
      rw [hgt₂, hgt₁, ht_sub, ← reflectedDiff_apply] at hθ_eq
      calc reflectedDiff hn u (lam k) (x k) / (lam k - t₁)
        _ = 2 * ((reflectedDiff hn u (lam k) (x k)) / (2 * (lam k - t₁))) := by
            field_simp [hden_ne]
        _ = 2 * fderiv ℝ u (snocCoord hn x' θ) (lastUnitVec hn) := by rw [← hθ_eq]
    choose θ hθ_gt hθ_lt hθ_quot using hmvt
    have hθ_tendsto : Tendsto θ atTop (𝓝 lam₀) := by
      have ht₁_tendsto : Tendsto (fun k ↦ lastCoord hn (x k)) atTop (𝓝 lam₀) :=
        hx₀_bdry ▸ (((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto)
      have ht₂_tendsto : Tendsto (fun k ↦ 2 * lam k - lastCoord hn (x k)) atTop (𝓝 lam₀) := by
        have h2lam : Tendsto (fun k ↦ 2 * lam k) atTop (𝓝 (2 * lam₀)) :=
          tendsto_const_nhds.mul hlam_tendsto
        have hsub := h2lam.sub ht₁_tendsto
        rwa [show 2 * lam₀ - lam₀ = lam₀ by ring] at hsub
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht₁_tendsto ht₂_tendsto
        (fun k ↦ (hθ_gt k).le) (fun k ↦ (hθ_lt k).le)
    have hmid_ep : ∀ k : ℕ, snocCoord hn (initCoords hn (x k)) (θ k) ∈ epigraphSet hn φ := by
      intro k
      have hx' := (mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)
      rw [mem_epigraphSet_iff, initCoords_snocCoord, lastCoord_snocCoord]
      linarith [hx'.1, hθ_gt k]
    have hmid_tendsto :
        Tendsto (fun k ↦ snocCoord hn (initCoords hn (x k)) (θ k)) atTop (𝓝 x₀) := by
      have heq : snocCoord hn (initCoords hn x₀) lam₀ = x₀ := by
        rw [← hx₀_bdry, snocCoord_initCoords_lastCoord]
      rw [← heq]
      have hp := ((continuous_initCoords hn).tendsto x₀ |>.comp hx_tendsto).prodMk hθ_tendsto
      rw [← nhds_prod_eq] at hp
      exact ((continuous_snocCoord hn).tendsto _).comp hp
    have hdw_tendsto : Tendsto
        (fun k ↦ reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k))) atTop (𝓝 0) := by
      have hderiv_lim :
          Tendsto (fun k ↦ fderiv ℝ u (snocCoord hn (initCoords hn (x k)) (θ k)) (lastUnitVec hn))
            atTop (𝓝 (fderiv ℝ u x₀ (lastUnitVec hn))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (lastUnitVec hn)).continuous.tendsto _).comp
          ((hu_fderiv_cont.continuousWithinAt hx₀_cl).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmid_tendsto
              (Eventually.of_forall fun k ↦ subset_closure (hmid_ep k))))
      have h2_lim : Tendsto
          (fun k ↦ 2 * fderiv ℝ u (snocCoord hn (initCoords hn (x k)) (θ k)) (lastUnitVec hn))
          atTop (𝓝 0) := by
        simpa [hdu_x₀] using hderiv_lim.const_mul (2 : ℝ)
      exact h2_lim.congr fun k ↦ (hθ_quot k).symm
    obtain ⟨c_bdry, hc_bdry_neg, hev_ub⟩ := eventually_le_neg_logLaplacian_div hn hφ
      hu.inLogTailSpace hu.isC11LocOn hu.continuousOn_closure
      (fun y hy ↦ hu.pos_of_mem hy) (fun y hy ↦ hu.eq_zero_of_notMem hy)
      hlam₀_gt hw₀_pos hlam_gt hlam_tendsto hx_mem hx_min hx_neg hx_tendsto hx₀_bdry hdw_tendsto
    obtain ⟨C, hC0, hC⟩ := exists_bound_nonlinDiffQuot hf hf0 hu
    have ha_tendsto : Tendsto (fun k ↦ a (lastCoord hn (x k))) atTop (𝓝 (a lam₀)) :=
      (ha_mono.continuousOn.continuousAt (Ioi_mem_nhds hlam₀_gt)).tendsto.comp
        (hx₀_bdry ▸ (((continuous_lastCoord hn).tendsto x₀).comp hx_tendsto))
    have hrem_tendsto : Tendsto
        (fun k ↦ a (lastCoord hn (x k)) * nonlinDiffQuot hn f u (lam k) (x k) *
          (reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k)))) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbound_tendsto : Tendsto
          (fun k ↦ (|a (lastCoord hn (x k))| * C) *
            ‖reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k))‖) atTop (𝓝 0) := by
        simpa using (ha_tendsto.abs.mul tendsto_const_nhds).mul hdw_tendsto.norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tendsto
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      obtain ⟨hM_nonneg, hM_le⟩ := hC (lam k) (lt_trans hlam₀_gt (hlam_gt k)) (x k) (hx_mem k)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hM_nonneg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)) (abs_nonneg _)
    have hev_lb : ∀ᶠ k in atTop,
        c_bdry / 2 ≤ a (lastCoord hn (x k)) * nonlinDiffQuot hn f u (lam k) (x k) *
          (reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k))) :=
      (hrem_tendsto.eventually (lt_mem_nhds (show c_bdry / 2 < 0 by linarith))).mono
        fun _ h ↦ h.le
    have hcontra : ∀ᶠ _k : ℕ in atTop, c_bdry / 2 ≤ c_bdry := by
      filter_upwards [hev_ub, hev_lb] with k hub hlb
      have hδ_pos : 0 < lam k - lastCoord hn (x k) :=
        sub_pos.mpr ((mem_epigraphSlice_iff hn φ (lam k) (x k)).mp (hx_mem k)).2
      have hpde := le_logLaplacian_reflectedDiff hφ ha_mono hf hu (hx_mem k)
      have hpde_div :
          a (lastCoord hn (x k)) * nonlinDiffQuot hn f u (lam k) (x k) *
            (reflectedDiff hn u (lam k) (x k) / (lam k - lastCoord hn (x k))) ≤
          logLaplacian (reflectedDiff hn u (lam k)) (x k) / (lam k - lastCoord hn (x k)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hpde hδ_pos.le
      linarith
    obtain ⟨k, hk⟩ := hcontra.exists
    linarith
  intro lam hlam x hx
  obtain ⟨lam₁, hlam₁_mem, hlam_lt⟩ := not_bddAbove_iff.mp hnot_bdd lam
  have hw_nonneg : ∀ y ∈ epigraphSlice hn φ lam, 0 ≤ reflectedDiff hn u lam y :=
    hlam₁_mem.2 lam ⟨hlam, hlam_lt⟩
  exact strong_max_principle_antisymmetric hn hφ hlam
    (inLogTailSpace_reflectedDiff hn hu.inLogTailSpace lam)
    (isC11LocOn_reflectedDiff hφ hu.isC11LocOn lam)
    a (nonlinDiffQuot hn f u)
    (fun y hy ↦ le_logLaplacian_reflectedDiff hφ ha_mono hf hu hy)
    (reflectedDiff_hyperplaneReflect hn u lam)
    (fun y hy ↦ reflectedDiff_pos_of_mem_reflectedGapSet hu hy)
    (fun y hy ↦ reflectedDiff_eq_zero_of_mem_exteriorHalfSet hu hy)
    hw_nonneg x hx

end MovingPlanesContinuation

/-! ### Main theorems: Monotonicity (Theorem 1.1) and Nonexistence (Theorem 1.2) -/

section MainTheorems

variable {n : ℕ}

/-- **Theorem 1.1 (`\label{result:min}`, strict monotonicity in $x_n$)**: under hypotheses
(i)–(iii), local Lipschitz continuity of $f$ on $[0, +\infty)$, and $C^1$ regularity of $u$ up to
$\partial \Omega_\varphi$, every positive bounded solution $u$ of
$L_\Delta u(x) = a(x_n) f(u(x))$ in $\Omega_\varphi$ ($n \ge 1$) is strictly increasing in the
$x_n$-direction. -/
theorem strictMonoOn_lastCoord_of_isIndefLogLaplacianSol (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_sublog : HasSublogBoundaryCoeff (epigraphInf φ) a)
    (hf : HasPosMonotoneNonlin f)
    (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    (hu_bdry_diff : ∀ x ∈ frontier (epigraphSet hn φ), DifferentiableAt ℝ u x)
    (hu_fderiv_cont : ContinuousOn (fderiv ℝ u) (closure (epigraphSet hn φ)))
    {x y : ℝ^[n]} (hx : x ∈ epigraphSet hn φ)
    (hinit : initCoords hn x = initCoords hn y) (hlast : lastCoord hn x < lastCoord hn y) :
    u x < u y := by
  let lam : ℝ := (lastCoord hn x + lastCoord hn y) / 2
  have hl_lt_x : epigraphInf φ < lastCoord hn x := epigraphInf_lt_lastCoord_of_mem hn hφ hx
  have hx_lt_lam : lastCoord hn x < lam := by dsimp only [lam]; linarith
  have hlam_gt : epigraphInf φ < lam := lt_trans hl_lt_x hx_lt_lam
  have hx_sl : x ∈ epigraphSlice hn φ lam :=
    (mem_epigraphSlice_iff hn φ lam x).mpr ⟨(mem_epigraphSet_iff hn φ x).mp hx, hx_lt_lam⟩
  have href_eq : hyperplaneReflect hn lam x = y :=
    (eq_iff_initCoords_and_lastCoord hn).mpr
      ⟨by rw [hyperplaneReflect_initCoords, hinit],
       by rw [hyperplaneReflect_lastCoord]; dsimp only [lam]; ring⟩
  have hpos := reflectedDiff_pos_of_gt hn hφ ha_mono ha_sublog hf hf0 hu
    hu_bdry_diff hu_fderiv_cont lam hlam_gt x hx_sl
  rw [reflectedDiff_apply, reflectedFn_apply, href_eq] at hpos
  linarith

/-- **Theorem 1.1 (`\label{result:min}`, weak monotonicity in $x_n$)**: under hypotheses (i)–(iii),
local Lipschitz continuity of $f$ on $[0, +\infty)$, and $C^1$ regularity of $u$ up to
$\partial \Omega_\varphi$, every positive bounded solution $u$ of
$L_\Delta u(x) = a(x_n) f(u(x))$ in $\Omega_\varphi$ ($n \ge 1$) is nondecreasing in the
$x_n$-direction. -/
theorem monoOn_lastCoord_of_isIndefLogLaplacianSol (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_sublog : HasSublogBoundaryCoeff (epigraphInf φ) a)
    (hf : HasPosMonotoneNonlin f)
    (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    (hu_bdry_diff : ∀ x ∈ frontier (epigraphSet hn φ), DifferentiableAt ℝ u x)
    (hu_fderiv_cont : ContinuousOn (fderiv ℝ u) (closure (epigraphSet hn φ)))
    {x y : ℝ^[n]} (hx : x ∈ epigraphSet hn φ)
    (hinit : initCoords hn x = initCoords hn y) (hlast : lastCoord hn x ≤ lastCoord hn y) :
    u x ≤ u y := by
  rcases eq_or_lt_of_le hlast with heq | hlt
  · rw [(eq_iff_initCoords_and_lastCoord hn).mpr ⟨hinit, heq⟩]
  · exact (strictMonoOn_lastCoord_of_isIndefLogLaplacianSol hn hφ ha_mono ha_sublog hf hf0 hu
      hu_bdry_diff hu_fderiv_cont hx hinit hlt).le

/-- **Theorem 1.2 (`\label{result:sum}`, nonexistence of positive bounded solutions)**: under
hypotheses (i)–(iv), local Lipschitz continuity of $f$ on $[0, +\infty)$, and $C^1$ regularity of
$u$ up to $\partial \Omega_\varphi$, the Dirichlet problem $L_\Delta u(x) = a(x_n) f(u(x))$ in
$\Omega_\varphi$ ($n \ge 1$), $u = 0$ outside $\Omega_\varphi$, possesses no positive bounded
solution. -/
theorem no_pos_bounded_indefLogLaplacianSol (hn : 1 ≤ n) {φ : ℝ^[n - 1] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ) {a f : ℝ → ℝ}
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_sublog : HasSublogBoundaryCoeff (epigraphInf φ) a)
    (ha_coerc : HasCoerciveCoeff a)
    (hf : HasPosMonotoneNonlin f)
    (hf0 : LocallyLipschitzOn (Set.Ici (0 : ℝ)) f)
    {u : ℝ^[n] → ℝ} (hu : IsIndefLogLaplacianSol hn φ a f u)
    (hu_bdry_diff : ∀ x ∈ frontier (epigraphSet hn φ), DifferentiableAt ℝ u x)
    (hu_fderiv_cont : ContinuousOn (fderiv ℝ u) (closure (epigraphSet hn φ))) :
    False :=
  no_pos_bounded_indefLogLaplacianSol_of_mono hn hφ ha_mono ha_coerc hf hu
    (fun _ _ hx _ hinit hlast ↦
      monoOn_lastCoord_of_isIndefLogLaplacianSol hn hφ ha_mono ha_sublog hf hf0 hu
        hu_bdry_diff hu_fderiv_cont hx hinit hlast)

end MainTheorems

end Papers.arxiv_2310_10440
