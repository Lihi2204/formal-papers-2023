module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Shaohua Pan, Xiaoqi Yang, "An
   Inexact Projected Regularized Newton Method for Fused Zero-norms Regularization Problems",
   arXiv:2312.15718v1, https://arxiv.org/abs/2312.15718. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15718.ActiveSetIdentification
public import Papers.arxiv_2312_15718.SubspaceReduction
public import PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff

import PaperLib.Analysis.GradientFlow.KurdykaLojasiewicz.Basic
import PaperLib.Optimization.VariationalAnalysis.NormalCone
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Global KL Convergence and Relaxed-Switch Convergence for PGiPN

Formalizes the global convergence analysis of Section 5 and the relaxed-switch extension of
Section 6.1.2 in Wu–Pan–Yang (`arXiv:2312.15718v1`), under standard Lean
axioms:

- **Subproblem KL objective** (`subproblemPhi`, `\eqref{def-psi}`):
  `φ(x) = f(x) + δ_{Π_*}(x)` together with exact limiting-subdifferential identification
  `gradMap f x + Optimization.normalCone PiStar x` via `mem_innerLimitingSubdiff_subproblemPhi_iff`
  and `gradMap_add_mem_limitingSubdiff_subproblemPhi_iff`.
- **Angle-ratio assumption** (`AngleRatioAssm`, Assumption `\ref{ass-ratio}`):
  existence of normal vectors `ξ_k ∈ N_{Π_*}(x^k)` with positive `liminf` cosine angle against
  `-d^k`, together with automatic verification in dimension `n = 1` (`angleRatioAssm_of_n_eq_one`).
- **Global convergence** (`gconverge`, Theorem `\ref{gconverge}`): under `HessianLipAssm`
  (Assumption `\ref{ass-Lip}`), `NonDegenerateClusterAssm` (Assumption `\ref{ass-ri}`),
  `AngleRatioAssm` (Assumption `\ref{ass-ratio}`), and the subdifferential Kurdyka–Łojasiewicz
  property `IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))`, the iterates satisfy
  `∑ ‖x^{k+1} - x^k‖ < ∞`, form a Cauchy sequence, and converge to a stationary and
  `L`-stationary point of `\eqref{model}`. Specializations for `G_k^1, G_k^2, G_k^3` are provided
  in `gconverge_hessApprox1`, `gconverge_hessApprox2`, and `gconverge_hessApprox3`.
- **Section 6.1.2 relaxed switch convergence** (`IsRelaxedPGiPNSeq`,
  `exists_k0_isPGiPNSeq_of_isRelaxedPGiPNSeq`, `gconverge_relaxedSwitch`): sequences governed by
  `RelaxedSwitchCond η₁ η₂ k` (`\eqref{relax-condition}`, `η₁, η₂ ≥ 0`) agree with `IsPGiPNSeq`
  on a shifted tail `k ↦ x (K₀ + k)` and satisfy the same finite-length and stationarity
  convergence conclusions.

## Source correspondence

Formalizes `\eqref{def-psi}`, Assumption `\ref{ass-ratio}`, Theorem `\ref{gconverge}`
(`main.tex:887-938`), and the asymptotic convergence claim for `\eqref{relax-condition}` in
compiled Section 6.1.2 (`\label{sec7.1.3}`, `main.tex:1019`).

## Formalization Notes

In `main.tex:924`, the display for `\Delta_k - \Delta_{k+1}` writes
`\Delta_k - \Delta_{k+1} = \phi(x^k) - \phi(x^{k+1})`, omitting the desingularizing map
`\varphi(...)`; the inequality
`\Delta_k - \Delta_{k+1} \ge \varphi'(\phi(x^k) - \phi(x^*))(\phi(x^k) - \phi(x^{k+1}))` holds
literally via concavity (`TauCeti.IsDesingularizingOn.mul_sub_le_sub`), as proved in `gconverge`.
See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2312_15718

/-! ### Subproblem Objective `φ` and Limiting Subdifferential Bridge -/

section SubproblemPhiAndSubdiff

/-- Subproblem objective `φ(x) = f(x) + δ_{Π_*}(x)` associated with a fixed support-stabilized
constraint set `PiStar`. -/
noncomputable def subproblemPhi {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (f x : EReal) + VariationalAnalysis.charIndicator PiStar x

/-- Definitional unfolding of `subproblemPhi`. -/
theorem subproblemPhi_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    subproblemPhi f PiStar x = (f x : EReal) + VariationalAnalysis.charIndicator PiStar x := by
  rfl

/-- Evaluation of `subproblemPhi` on `PiStar`. -/
@[simp]
theorem subproblemPhi_of_mem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ PiStar) :
    subproblemPhi f PiStar x = (f x : EReal) := by
  simp [subproblemPhi_def, hx]

/-- Outside `PiStar`, `subproblemPhi` equals `⊤`. -/
@[simp]
theorem subproblemPhi_of_notMem {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ PiStar) :
    subproblemPhi f PiStar x = ⊤ := by
  rw [subproblemPhi_def, VariationalAnalysis.charIndicator_of_notMem hx, EReal.coe_add_top]

private theorem mem_innerLimitingNormalCone_iff_mem_normalCone_of_closed_convex {n : ℕ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} (hclosed : IsClosed PiStar)
    (hconv : Convex ℝ PiStar) (x v : EuclideanSpace ℝ (Fin n)) :
    v ∈ VariationalAnalysis.innerLimitingNormalCone PiStar x ↔
      v ∈ Optimization.normalCone PiStar x := by
  by_cases hx : x ∈ PiStar
  · rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex hconv hx,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hconv hx,
      Optimization.mem_normalCone_iff]
    exact ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  · rw [Optimization.normalCone_of_notMem hx]
    refine ⟨fun h ↦ False.elim (hx ?_), fun h ↦ False.elim (Set.notMem_empty v h)⟩
    exact VariationalAnalysis.mem_of_isClosed_of_nonempty_limitingNormalCone
      hclosed ⟨innerSL ℝ v, h⟩

/-- Primal limiting subdifferential characterization of `subproblemPhi f PiStar`: for a `C¹`
smooth loss `f` and a closed convex set `PiStar`, `v ∈ ∂φ(x)` if and only if
`v - ∇f(x) ∈ N_{PiStar}(x)`. -/
theorem mem_innerLimitingSubdiff_subproblemPhi_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {PiStar : Set (EuclideanSpace ℝ (Fin n))}
    {x v : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x)
    (hclosed : IsClosed PiStar) (hconv : Convex ℝ PiStar) :
    v ∈ VariationalAnalysis.innerLimitingSubdiff (subproblemPhi f PiStar) x ↔
      v - gradMap f x ∈ Optimization.normalCone PiStar x := by
  have hfd : fderiv ℝ f x = innerSL ℝ (gradMap f x) :=
    (hasFDerivAt_gradMap (hf.differentiableAt one_ne_zero)).fderiv
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    show subproblemPhi f PiStar = fun y ↦ VariationalAnalysis.charIndicator PiStar y + (f y : EReal)
      from funext fun y ↦ by rw [subproblemPhi_def, add_comm],
    VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hf, hfd, ← map_sub,
    VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone_of_isClosed
      hclosed,
    ← VariationalAnalysis.mem_innerLimitingNormalCone_iff,
    mem_innerLimitingNormalCone_iff_mem_normalCone_of_closed_convex hclosed hconv]

/-- Dual limiting subdifferential characterization for `subproblemPhi f PiStar`: for `C¹` `f` and
closed convex `PiStar`, `innerSL ℝ (gradMap f x + ξ) ∈ limitingSubdiff (subproblemPhi f PiStar) x`
if and only if `ξ ∈ Optimization.normalCone PiStar x`. -/
theorem gradMap_add_mem_limitingSubdiff_subproblemPhi_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {PiStar : Set (EuclideanSpace ℝ (Fin n))}
    {x ξ : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 1 f x)
    (hclosed : IsClosed PiStar) (hconv : Convex ℝ PiStar) :
    innerSL ℝ (gradMap f x + ξ) ∈
        VariationalAnalysis.limitingSubdiff (subproblemPhi f PiStar) x ↔
      ξ ∈ Optimization.normalCone PiStar x := by
  rw [← VariationalAnalysis.mem_innerLimitingSubdiff_iff,
    mem_innerLimitingSubdiff_subproblemPhi_iff hf hclosed hconv, add_sub_cancel_left]

end SubproblemPhiAndSubdiff

/-! ### Angle-Ratio Assumption and One-Dimensional Verification -/

section AngleRatioAssumption

/-- Angle-ratio condition along `(x, d)` relative to `PiStar`: there exists an eventually normal
sequence `ξ k ∈ N_{PiStar}(x^k)` such that the cosine ratio
`-⟪∇f(x^k) + ξ_k, d^k⟫ / (‖∇f(x^k) + ξ_k‖ ‖d^k‖)` has strictly positive `liminf`. -/
noncomputable def AngleRatioAssm {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n)))
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ξ : ℕ → EuclideanSpace ℝ (Fin n),
    (∀ᶠ k in atTop, ξ k ∈ Optimization.normalCone PiStar (x k)) ∧
    0 < Filter.liminf
      (fun k ↦ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ / (‖gradMap f (x k) + ξ k‖ * ‖d k‖))
      atTop

/-- Definitional unfolding of `AngleRatioAssm`. -/
theorem angleRatioAssm_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (PiStar : Set (EuclideanSpace ℝ (Fin n))) (x d : ℕ → EuclideanSpace ℝ (Fin n)) :
    AngleRatioAssm f PiStar x d =
      (∃ ξ : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ᶠ k in atTop, ξ k ∈ Optimization.normalCone PiStar (x k)) ∧
        0 < Filter.liminf
          (fun k ↦ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ / (‖gradMap f (x k) + ξ k‖ * ‖d k‖))
          atTop) := by rfl

/-- Characterization of `AngleRatioAssm`. -/
@[simp]
theorem angleRatioAssm_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {PiStar : Set (EuclideanSpace ℝ (Fin n))} {x d : ℕ → EuclideanSpace ℝ (Fin n)} :
    AngleRatioAssm f PiStar x d ↔
      ∃ ξ : ℕ → EuclideanSpace ℝ (Fin n),
        (∀ᶠ k in atTop, ξ k ∈ Optimization.normalCone PiStar (x k)) ∧
        0 < Filter.liminf
          (fun k ↦ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ / (‖gradMap f (x k) + ξ k‖ * ‖d k‖))
          atTop := by rw [angleRatioAssm_def]

private theorem angle_ratio_bounds {n : ℕ} (a b : EuclideanSpace ℝ (Fin n)) :
    -1 ≤ -⟪a, b⟫_ℝ / (‖a‖ * ‖b‖) ∧ -⟪a, b⟫_ℝ / (‖a‖ * ‖b‖) ≤ 1 := by
  by_cases h0 : ‖a‖ * ‖b‖ = 0
  · rw [h0, div_zero]; norm_num
  · have hpos : 0 < ‖a‖ * ‖b‖ := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hcs := abs_real_inner_le_norm a b
    rw [← abs_neg] at hcs
    have h := abs_le.mp hcs
    rw [le_div_iff₀ hpos, div_le_iff₀ hpos]
    exact ⟨by linarith, by linarith⟩

private theorem angle_ratio_eq_one_of_n_eq_one {g d : EuclideanSpace ℝ (Fin 1)}
    (hneg : ⟪g, d⟫_ℝ < 0) :
    -⟪g, d⟫_ℝ / (‖g‖ * ‖d‖) = 1 := by
  have hin : ⟪g, d⟫_ℝ = g 0 * d 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hng : ‖g‖ = |g 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  have hnd : ‖d‖ = |d 0| := by
    rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
  rw [hin] at hneg
  have hmul : ‖g‖ * ‖d‖ = -(g 0 * d 0) := by
    rw [hng, hnd, ← abs_mul, abs_of_neg hneg]
  rw [hin, hmul, div_self (by linarith)]

/-- In ambient dimension `n = 1`, `AngleRatioAssm` holds automatically along any `IsPGiPNSeq`
whenever `SwitchCond B (x k) (xBar k)` and `PiMap B l u (x k) = PiStar` hold eventually
(witnessed by `ξ k = 0`, where the cosine ratio equals `1`). -/
theorem angleRatioAssm_of_n_eq_one {p : ℕ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (B : Matrix (Fin p) (Fin 1) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 ≤ lam1) (hlam2 : 0 ≤ lam2)
    {l u : EuclideanSpace ℝ (Fin 1)} {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin 1)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin 1) (Fin 1) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hsw : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k))
    {PiStar : Set (EuclideanSpace ℝ (Fin 1))}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = PiStar) :
    AngleRatioAssm f PiStar x d := by
  have hbox := hseq.mem_boxSet hlam1 hlam2
  rw [isPGiPNSeq_def] at hseq
  rcases hseq with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, hμMin, _, hτ, _, hb₁, _⟩
  refine ⟨fun _ ↦ 0, hPi.mono fun k hk ↦ Optimization.zero_mem_normalCone
    (hk ▸ self_mem_PiMap (hbox k)), ?_⟩
  let uSeq : ℕ → ℝ := fun k ↦
    -⟪gradMap f (x k) + 0, d k⟫_ℝ / (‖gradMap f (x k) + 0‖ * ‖d k‖)
  have hbdd_le : atTop.IsBoundedUnder (· ≤ ·) uSeq :=
    ⟨1, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ (angle_ratio_bounds _ _).2)⟩
  have hev_one : ∀ᶠ k in atTop, (1 : ℝ) ≤ uSeq k := by
    refine hsw.mono fun k hk_sw ↦ ?_
    obtain ⟨hls, hμBar_eq, hne, hsw_imp, _⟩ := hstep k
    obtain ⟨hnewt, hnt, _⟩ := hsw_imp hk_sw
    have hμBar_pos : 0 < μBar k := by
      rw [hμBar_eq]
      exact mul_pos (lt_of_lt_of_le hμMin ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp
        hls).1.1) (pow_pos (by linarith) _)
    have hxBark_prox := hμBar_eq ▸
      ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.1
    obtain ⟨hgrad_le, hneg, _⟩ := remark_hybrid_ii B hlam1 hlam2 hb₁ hμBar_pos (hbox k) hne
      hk_sw hxBark_prox hnewt
    have hdk_eq : d k = y k - x k := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt).1
    have hgrad_neg : ⟪gradMap f (x k), d k⟫_ℝ < 0 := by
      rw [hdk_eq]; exact hgrad_le.trans_lt hneg
    dsimp only [uSeq]; rw [add_zero, angle_ratio_eq_one_of_n_eq_one hgrad_neg]
  exact lt_of_lt_of_le zero_lt_one (Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge hev_one)

end AngleRatioAssumption

/-! ### Global KL Convergence Theorem and Hessian Specializations -/

section GlobalConvergenceTheorem

private theorem telescoping_sum_sub (Δ : ℕ → ℝ) (K N : ℕ) :
    ∑ j ∈ Finset.range N, (Δ (K + j) - Δ (K + (j + 1))) = Δ K - Δ (K + N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

/-- Global convergence of PGiPN under the Kurdyka–Łojasiewicz property: given `ContDiff ℝ 2 f`,
`0 < lam1, 0 < lam2`, `l ≤ 0 ≤ u`, uniform spectral-norm bound on `G k`, eventual `G k ⪰ ∇²f(x^k)`
on Newton steps, `HessianLipAssm f x`, stabilized support polyhedron `stablePi B l u T S`,
non-degeneracy on `clusterSet x`, `AngleRatioAssm`, and `IsSubdiffKLFun (subproblemPhi f ...)`,
the sequence satisfies `∑ ‖x^{k+1} - x^k‖ < ∞`, is Cauchy, and converges to a box-feasible
`L`-stationary and limiting-stationary point. -/
theorem gconverge {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ), ∀ k : ℕ, SwitchCond B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop, SwitchCond B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S))
    (hRatio : AngleRatioAssm f (stablePi B l u T S) x d)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      CauchySeq x ∧
      ∃ xStar ∈ boxSet l u,
        Tendsto x atTop (𝓝 xStar) ∧
        IsLStationary f (regFun B lam1 lam2 l u) xStar ∧
        IsStationary (objFun f B lam1 lam2 l u) xStar := by
  have hbox := hseq.mem_boxSet hlam1.le hlam2.le
  obtain ⟨T₀, S₀, kBar, hstab, hclust⟩ := prop_supp hf B hlam1 hlam2 hl hu hseq hcBar
  let PiStar : Set (EuclideanSpace ℝ (Fin n)) := stablePi B l u T S
  have hPiStar_eq : PiStar = stablePi B l u T₀ S₀ := by
    obtain ⟨k₀, hk₀_Pi, hk₀_gt⟩ := (hPi.and (eventually_gt_atTop kBar)).exists
    exact hk₀_Pi.symm.trans (hstab k₀ hk₀_gt).2.2.2.2.2
  have hPiStar_cl : IsClosed PiStar := isClosed_stablePi B l u T S
  have hPiStar_conv : Convex ℝ PiStar := convex_stablePi B l u T S
  obtain ⟨_, hF_anti, FStar, hFlim⟩ := xk_prop_i hf B hlam1.le hlam2.le hseq
  obtain ⟨hne_cl, hcomp_cl, hsub_cl, hLstat_cl⟩ :=
    lemma_Fxk_iii hf B hlam1.le hlam2.le hseq hcBar
  let C : ℝ := lam1 * (T₀.card : ℝ) + lam2 * (S₀.card : ℝ)
  let fStar : ℝ := FStar - C
  have hf_eq_obj : ∀ k > kBar, f (x k) = objReal f B lam1 lam2 (x k) - C := fun k hk ↦ by
    have hB_card : EuclideanSpace.l0Norm (matMulLin B (x k)) = T₀.card := by
      rw [← card_suppFinset, (hstab k hk).1]
    have hx_card : EuclideanSpace.l0Norm (x k) = S₀.card := by
      rw [← card_suppFinset, (hstab k hk).2.2.1]
    rw [objReal_def, hB_card, hx_card]; dsimp [C]; ring
  have hf_lim : Tendsto (fun k ↦ f (x k)) atTop (𝓝 fStar) :=
    (hFlim.sub_const C).congr'
      ((eventually_gt_atTop kBar).mono fun k hk ↦ (hf_eq_obj k hk).symm)
  have hF_gt : ∀ k : ℕ, FStar < objReal f B lam1 lam2 (x k) := fun k ↦
    lt_of_le_of_lt
      (le_of_tendsto hFlim (eventually_atTop.mpr ⟨k + 1, fun m hm ↦ hF_anti.antitone hm⟩))
      (hF_anti (Nat.lt_succ_self k))
  have hf_gt_star : ∀ k > kBar, fStar < f (x k) := fun k hk ↦ by
    rw [hf_eq_obj k hk]; linarith [hF_gt k]
  have hf_succ_lt : ∀ k > kBar, f (x (k + 1)) < f (x k) := fun k hk ↦ by
    rw [hf_eq_obj k hk, hf_eq_obj (k + 1) (by omega)]
    linarith [hF_anti (Nat.lt_succ_self k)]
  let φ : EuclideanSpace ℝ (Fin n) → EReal := subproblemPhi f PiStar
  have hcl_const : ∀ z ∈ Optimization.clusterSet x, φ z = (fStar : EReal) := fun z hz ↦ by
    have hz_Pi : z ∈ PiStar := by
      rw [hPiStar_eq, ← (hclust z hz).2.2.1]
      exact self_mem_PiMap (hsub_cl hz)
    obtain ⟨ψ, hψ_mono, hψ_lim⟩ := (Optimization.mem_clusterSet_iff.mp hz).tendsto_subseq
    have hf_z : f z = fStar := tendsto_nhds_unique
      (hf.continuous.continuousAt.tendsto.comp hψ_lim)
      (hf_lim.comp hψ_mono.tendsto_atTop)
    rw [← hf_z]
    exact subproblemPhi_of_mem f hz_Pi
  have hcl_kl : ∀ z ∈ Optimization.clusterSet x, VariationalAnalysis.HasLocalSubdiffKLAt φ z :=
    fun z hz ↦ by
    have hnc : -gradMap f z ∈ Optimization.normalCone PiStar z := by
      rw [hPiStar_eq]; exact (hclust z hz).2.2.2
    have hmem : (0 : EuclideanSpace ℝ (Fin n)) ∈
        VariationalAnalysis.innerLimitingSubdiff φ z := by
      rw [mem_innerLimitingSubdiff_subproblemPhi_iff (hf.of_le (by decide)).contDiffAt
        hPiStar_cl hPiStar_conv, zero_sub]
      exact hnc
    exact (VariationalAnalysis.isSubdiffKLFun_iff.mp hKL) z ⟨innerSL ℝ 0, hmem⟩
  obtain ⟨ε, hε, η, ψ, hdes, hkl⟩ := VariationalAnalysis.exists_uniform_subdiffKL_of_isCompact
    hcomp_cl hne_cl hcl_const hcl_kl
  rcases hRatio with ⟨ξ, hξ_nc, hliminf⟩
  let uSeq : ℕ → ℝ := fun k ↦
    -⟪gradMap f (x k) + ξ k, d k⟫_ℝ / (‖gradMap f (x k) + ξ k‖ * ‖d k‖)
  have hbdd_ge : atTop.IsBoundedUnder (· ≥ ·) uSeq :=
    ⟨-1, Filter.eventually_map.mpr (Eventually.of_forall fun k ↦ (angle_ratio_bounds _ _).1)⟩
  let c : ℝ := Filter.liminf uSeq atTop / 2
  have hc_pos : 0 < c := half_pos hliminf
  have hev_ratio : ∀ᶠ k in atTop,
      c * (‖gradMap f (x k) + ξ k‖ * ‖d k‖) ≤ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ := by
    refine (Filter.eventually_lt_of_lt_liminf (half_lt_self hliminf)
      hbdd_ge).mono fun k hk ↦ ?_
    have hk_pos : 0 < uSeq k := hc_pos.trans hk
    have hden_pos : 0 < ‖gradMap f (x k) + ξ k‖ * ‖d k‖ := by
      by_contra hle; push Not at hle
      have hden0 : ‖gradMap f (x k) + ξ k‖ * ‖d k‖ = 0 :=
        le_antisymm hle (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      dsimp only [uSeq] at hk_pos
      rw [hden0, div_zero] at hk_pos
      exact lt_irrefl 0 hk_pos
    exact ((le_div_iff₀ hden_pos).mp hk.le)
  have hunit := unit_step hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm
  obtain ⟨_, NStar, _, _, _, hact_ev⟩ :=
    actset_stable hf B hlam1 hlam2 hl hu hseq hcBar hG_hess hLipAssm hPi hND
  have hinf_lim : Tendsto (fun k ↦ Metric.infDist (x k) (Optimization.clusterSet x))
      atTop (𝓝 0) :=
    Optimization.tendsto_infDist_clusterSet_zero_of_isCompact (isCompact_boxSet l u)
      (Eventually.of_forall hbox)
  have hseq' := hseq
  rw [isPGiPNSeq_def] at hseq'
  rcases hseq' with ⟨hparam, _, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, _, _, _, _, _, _, hϱ0, _⟩
  let Δ : ℕ → ℝ := fun k ↦ ψ (f (x k) - fStar)
  have hev_all : ∀ᶠ k in atTop,
      kBar < k ∧
      αSeq k = 1 ∧ t k = 0 ∧ x (k + 1) = y k ∧
      Optimization.normalCone PiStar (x k) = NStar ∧
      Optimization.normalCone PiStar (x (k + 1)) = NStar ∧
      ξ k ∈ Optimization.normalCone PiStar (x k) ∧
      c * (‖gradMap f (x k) + ξ k‖ * ‖d k‖) ≤ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ ∧
      Metric.infDist (x k) (Optimization.clusterSet x) < ε ∧
      f (x k) < fStar + η := by
    have hact1 := (tendsto_add_atTop_nat 1).eventually hact_ev
    have hf_lt_eta : ∀ᶠ k in atTop, f (x k) < fStar + η :=
      hf_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right fStar hdes.eta_pos))
    filter_upwards [eventually_gt_atTop kBar, hunit, hact_ev, hact1, hξ_nc, hev_ratio,
      hinf_lim.eventually (Iio_mem_nhds hε), hf_lt_eta] with
      k hk_gt ⟨hα1, ht0, hxy⟩ ⟨_, hNk⟩ ⟨_, hNk1⟩ hξk hrat hinf hf_eta
    exact ⟨hk_gt, hα1, ht0, hxy, hNk, hNk1, hξk, hrat, hinf, hf_eta⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hev_all
  have htele_step : ∀ k ≥ K,
      ϱ * c * ‖x (k + 1) - x k‖ ≤ Δ k - Δ (k + 1) ∧ 0 ≤ Δ k := fun k hk ↦ by
    obtain ⟨hk_gt, hα1, ht0, _, hNk, hNk1, hξk, hrat, hinf, hf_eta⟩ := hK k hk
    have hsw : SwitchCond B (x k) (xBar k) := (hstab k hk_gt).2.2.2.2.1
    obtain ⟨_, hnt, _, hx_next⟩ := (hstep k).2.2.2.1 hsw
    have hnt_d := (isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt
    have hx_diff : x (k + 1) - x k = d k := by rw [hx_next, hα1, one_smul]; abel
    have hxk_Pi : x k ∈ PiStar := by
      rw [hPiStar_eq, ← (hstab k hk_gt).2.2.2.2.2]; exact self_mem_PiMap (hbox k)
    have hxk1_Pi : x (k + 1) ∈ PiStar := by
      rw [hPiStar_eq, ← (hstab (k + 1) (by omega)).2.2.2.2.2]; exact self_mem_PiMap (hbox (k + 1))
    have hξk_next : ξ k ∈ Optimization.normalCone PiStar (x (k + 1)) := by
      rw [hNk1, ← hNk]; exact hξk
    have hξ_inner : 0 ≤ ⟪ξ k, d k⟫_ℝ := by
      have hle := (Optimization.mem_normalCone_iff.mp hξk_next).2 (x k) hxk_Pi
      rw [show x k - x (k + 1) = -d k by rw [← hx_diff]; abel, inner_neg_right] at hle
      linarith
    have harm : f (x (k + 1)) ≤ f (x k) + ϱ * ⟪gradMap f (x k), d k⟫_ℝ := by
      have h1 := hnt_d.2.1
      rw [ht0, pow_zero, one_smul, mul_one] at h1
      simpa only [show x k + d k = x (k + 1) by rw [← hx_diff]; abel] using h1
    have hdesc : ϱ * c * (‖gradMap f (x k) + ξ k‖ * ‖d k‖) ≤ f (x k) - f (x (k + 1)) := by
      have h1 : ϱ * (c * (‖gradMap f (x k) + ξ k‖ * ‖d k‖)) ≤
          ϱ * (-⟪gradMap f (x k) + ξ k, d k⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hrat hϱ0.le
      have h2 : -⟪gradMap f (x k) + ξ k, d k⟫_ℝ ≤ -⟪gradMap f (x k), d k⟫_ℝ := by
        rw [inner_add_left]; linarith
      have h3 : ϱ * (-⟪gradMap f (x k) + ξ k, d k⟫_ℝ) ≤ ϱ * (-⟪gradMap f (x k), d k⟫_ℝ) :=
        mul_le_mul_of_nonneg_left h2 hϱ0.le
      linarith
    have hφk : φ (x k) = (f (x k) : EReal) := subproblemPhi_of_mem f hxk_Pi
    have hmem_Ioo : f (x k) - fStar ∈ Set.Ioo 0 η :=
      ⟨sub_pos.mpr (hf_gt_star k hk_gt), by linarith⟩
    have hsubdiff_mem : innerSL ℝ (gradMap f (x k) + ξ k) ∈
        VariationalAnalysis.limitingSubdiff φ (x k) :=
      (gradMap_add_mem_limitingSubdiff_subproblemPhi_iff
        (hf.of_le (by decide)).contDiffAt hPiStar_cl hPiStar_conv).mpr hξk
    have hkl_k : 1 ≤ deriv ψ (f (x k) - fStar) * ‖gradMap f (x k) + ξ k‖ := by
      have h1 := hkl (x k) hinf (by rw [hφk]; exact EReal.coe_ne_bot _)
        (by rw [hφk]; exact EReal.coe_ne_top _)
        (by rw [hφk, EReal.toReal_coe]; exact ⟨hf_gt_star k hk_gt, hf_eta⟩)
        (innerSL ℝ (gradMap f (x k) + ξ k)) hsubdiff_mem
      rwa [hφk, EReal.toReal_coe, innerSL_apply_norm] at h1
    have hderiv_pos : 0 < deriv ψ (f (x k) - fStar) := hdes.deriv_pos hmem_Ioo
    have hconc := hdes.mul_sub_le_sub (sub_nonneg.mpr (hf_gt_star (k + 1) (by omega)).le)
      (sub_le_sub_right (hf_succ_lt k hk_gt).le fStar) (by linarith)
      (sub_pos.mpr (hf_gt_star k hk_gt))
    have hsub_eq : (f (x k) - fStar) - (f (x (k + 1)) - fStar) = f (x k) - f (x (k + 1)) := by ring
    rw [hsub_eq] at hconc
    have hstep_le : ϱ * c * ‖x (k + 1) - x k‖ ≤ Δ k - Δ (k + 1) := calc
      ϱ * c * ‖x (k + 1) - x k‖ = 1 * (ϱ * c * ‖d k‖) := by rw [one_mul, hx_diff]
      _ ≤ (deriv ψ (f (x k) - fStar) * ‖gradMap f (x k) + ξ k‖) * (ϱ * c * ‖d k‖) :=
          mul_le_mul_of_nonneg_right hkl_k (by positivity)
      _ = deriv ψ (f (x k) - fStar) * (ϱ * c * (‖gradMap f (x k) + ξ k‖ * ‖d k‖)) := by ring
      _ ≤ deriv ψ (f (x k) - fStar) * (f (x k) - f (x (k + 1))) :=
          mul_le_mul_of_nonneg_left hdesc hderiv_pos.le
      _ ≤ Δ k - Δ (k + 1) := hconc
    exact ⟨hstep_le, hdes.nonneg ⟨hmem_Ioo.1.le, hmem_Ioo.2⟩⟩
  have hϱc_pos : 0 < ϱ * c := mul_pos hϱ0 hc_pos
  have hsum_tail : Summable (fun j ↦ ‖x (K + j + 1) - x (K + j)‖) := by
    refine summable_of_sum_range_le (c := Δ K / (ϱ * c)) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
    have hsum_mul : ϱ * c * ∑ j ∈ Finset.range N, ‖x (K + j + 1) - x (K + j)‖ ≤
        Δ K - Δ (K + N) := by
      rw [Finset.mul_sum, ← telescoping_sum_sub Δ K N]
      exact Finset.sum_le_sum fun j _ ↦ by
        simpa [Nat.add_assoc] using (htele_step (K + j) (Nat.le_add_right K j)).1
    have hΔN : 0 ≤ Δ (K + N) := (htele_step (K + N) (Nat.le_add_right K N)).2
    rw [le_div_iff₀ hϱc_pos]
    linarith [mul_comm (ϱ * c) (∑ j ∈ Finset.range N, ‖x (K + j + 1) - x (K + j)‖)]
  have hsummable : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    (summable_nat_add_iff K).mp (by
      simpa only [Nat.add_comm _ K, Nat.add_assoc] using hsum_tail)
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa only [dist_eq_norm, norm_sub_rev] using hsummable)
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxStar_cl : xStar ∈ Optimization.clusterSet x :=
    Optimization.mem_clusterSet_iff.mpr hx_lim.mapClusterPt
  have hxStar_box : xStar ∈ boxSet l u := hsub_cl hxStar_cl
  have hxStar_L : IsLStationary f (regFun B lam1 lam2 l u) xStar := hLstat_cl xStar hxStar_cl
  have hxStar_stat : IsStationary (objFun f B lam1 lam2 l u) xStar :=
    (isStationary_objFun_iff_isLStationary B hlam1 hlam2 ⟨x 0, hbox 0⟩
      (hf.of_le (by decide)).contDiffAt).mpr hxStar_L
  exact ⟨hsummable, hcauchy, xStar, hxStar_box, hx_lim, hxStar_L, hxStar_stat⟩

/-- Global convergence of PGiPN specialized to `G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k)
(xBar k)`. -/
theorem gconverge_hessApprox1 {m p n : ℕ} [NeZero m]
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox1 h A b f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S))
    (hRatio : AngleRatioAssm f (stablePi B l u T S) x d)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      CauchySeq x ∧
      ∃ xStar ∈ boxSet l u,
        Tendsto x atTop (𝓝 xStar) ∧
        IsLStationary f (regFun B lam1 lam2 l u) xStar ∧
        IsStationary (objFun f B lam1 lam2 l u) xStar := by
  have hcBar := exists_hessApprox1_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact gconverge hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox1_cond A b hf_eq hh hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND hRatio hKL

/-- Global convergence of PGiPN specialized to `G k = hessApprox2 h A b b₁ σ (μBar k) (x k)
(xBar k)`. -/
theorem gconverge_hessApprox2 {m p n : ℕ}
    {h : EuclideanSpace ℝ (Fin m) → ℝ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_eq : f = fun x ↦ h (matMulLin A x - b)) (hf : ContDiff ℝ 2 f) (hh : ContDiff ℝ 2 h)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox2 h A b b₁ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S))
    (hRatio : AngleRatioAssm f (stablePi B l u T S) x d)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      CauchySeq x ∧
      ∃ xStar ∈ boxSet l u,
        Tendsto x atTop (𝓝 xStar) ∧
        IsLStationary f (regFun B lam1 lam2 l u) xStar ∧
        IsStationary (objFun f B lam1 lam2 l u) xStar := by
  have hcBar := exists_hessApprox2_norm_bound_of_seq A b hf_eq hf hh B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, _⟩
  exact gconverge hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox2_cond A b hf_eq hh hb₁.le σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND hRatio hKL

/-- Global convergence of PGiPN specialized to `G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k)
(xBar k)`. -/
theorem gconverge_hessApprox3 {p n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 2 f)
    (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ} (hlam1 : 0 < lam1) (hlam2 : 0 < lam2)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i)
    {μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ} {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)}
    {μ μBar αSeq : ℕ → ℝ} {mSeq t : ℕ → ℕ} {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq mSeq t G)
    (hG : ∀ k, G k = hessApprox3 f b₁ b₂ σ (μBar k) (x k) (xBar k))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S))
    (hRatio : AngleRatioAssm f (stablePi B l u T S) x d)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      CauchySeq x ∧
      ∃ xStar ∈ boxSet l u,
        Tendsto x atTop (𝓝 xStar) ∧
        IsLStationary f (regFun B lam1 lam2 l u) xStar ∧
        IsStationary (objFun f B lam1 lam2 l u) xStar := by
  have hcBar := exists_hessApprox3_norm_bound_of_seq hf B hlam1.le hlam2.le hseq hG
  have hseq' := hseq; rw [isPGiPNSeq_def] at hseq'
  rcases PGiPNParam_iff.mp hseq'.1 with ⟨_, _, _, _, _, hb₁, hb₂, _⟩
  exact gconverge hf B hlam1 hlam2 hl hu hseq
    ⟨hcBar.choose, hcBar.choose_spec.1, fun k _ ↦ hcBar.choose_spec.2 k⟩
    (Eventually.of_forall fun k _ ↦ by
      rw [hG k]; exact (hessApprox3_cond hf hb₁.le hb₂ σ (μBar k) (x k) (xBar k)).2)
    hLipAssm hPi hND hRatio hKL

end GlobalConvergenceTheorem

/-! ### Relaxed Switch Condition Global Convergence (Section 6.1.2) -/

section RelaxedSwitchGlobalConvergence

/-- Non-terminating relaxed PGiPN iteration sequence replacing `SwitchCond B (x k) (xBar k)`
with `RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k)` for nonnegative parameters `η₁, η₂ ≥ 0`. -/
def IsRelaxedPGiPNSeq {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ)
    (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n))
    (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ η₁ ∧ 0 ≤ η₂ ∧
    PGiPNParam 0 μMin μMax τ α b₁ b₂ ϱ σ ς β ∧
    x 0 ∈ boxSet l u ∧
    ∀ k : ℕ,
      IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α (μ k) (m k) (x k) (xBar k) ∧
      μBar k = μ k * τ ^ m k ∧
      x k ≠ xBar k ∧
      (RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) →
        IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
        IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
        αSeq k = β ^ t k ∧
        x (k + 1) = x k + αSeq k • d k) ∧
      (¬ RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) → x (k + 1) = xBar k)

/-- Definitional unfolding of `IsRelaxedPGiPNSeq`. -/
theorem isRelaxedPGiPNSeq_def {p n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (B : Matrix (Fin p) (Fin n) ℝ) (lam1 lam2 : ℝ) (l u : EuclideanSpace ℝ (Fin n))
    (η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ)
    (x xBar y d : ℕ → EuclideanSpace ℝ (Fin n))
    (μ μBar αSeq : ℕ → ℝ) (m t : ℕ → ℕ) (G : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsRelaxedPGiPNSeq f B lam1 lam2 l u η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β
        x xBar y d μ μBar αSeq m t G =
      (0 ≤ η₁ ∧ 0 ≤ η₂ ∧
        PGiPNParam 0 μMin μMax τ α b₁ b₂ ϱ σ ς β ∧
        x 0 ∈ boxSet l u ∧
        ∀ k : ℕ,
          IsPGLineSearchStep f B lam1 lam2 l u μMin μMax τ α (μ k) (m k) (x k) (xBar k) ∧
          μBar k = μ k * τ ^ m k ∧
          x k ≠ xBar k ∧
          (RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) →
            IsInexactNewtonCond f B l u b₁ σ ς (μBar k) (x k) (xBar k) (y k) (G k) ∧
            IsNewtonLineSearchStep f ϱ β (t k) (x k) (y k) (d k) ∧
            αSeq k = β ^ t k ∧
            x (k + 1) = x k + αSeq k • d k) ∧
          (¬ RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) → x (k + 1) = xBar k)) := by rfl

/-- Every iterate `x k` of an `IsRelaxedPGiPNSeq` remains inside `boxSet l u`. -/
theorem IsRelaxedPGiPNSeq.mem_boxSet {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {lam1 lam2 : ℝ}
    {l u : EuclideanSpace ℝ (Fin n)} {η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsRelaxedPGiPNSeq f B lam1 lam2 l u η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∀ k : ℕ, x k ∈ boxSet l u := by
  rw [isRelaxedPGiPNSeq_def] at hseq
  rcases hseq with ⟨_, _, hparam, hx0, hstep⟩
  rcases PGiPNParam_iff.mp hparam with ⟨_, _, _, _, hα, _, _, _, _, _, _, _, _, hβ0, hβ1⟩
  intro k
  induction k with
  | zero => exact hx0
  | succ k ih =>
    obtain ⟨hls, _, _, hrsw_imp, hnrsw_imp⟩ := hstep k
    have hxBar_box : xBar k ∈ boxSet l u := by
      by_contra hnot
      have hdec := ((isPGLineSearchStep_def _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp hls).2.2.1
      rw [objFun_of_notMem f B lam1 lam2 hnot, objFun_of_mem f B lam1 lam2 ih,
        ← EReal.coe_sub, top_le_iff] at hdec
      exact EReal.coe_ne_top _ hdec
    by_cases hrsw : RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k)
    · obtain ⟨hnewt, hnt, hα_eq, hx_next⟩ := hrsw_imp hrsw
      have hy_Pi : y k ∈ PiMap B l u (x k) := by
        rw [isInexactNewtonCond_def] at hnewt
        rcases hnewt with ⟨_, _, ζ, hζ, _⟩
        by_contra hnot
        rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff] at hζ
        exact hζ.2.1 (thetaFun_of_notMem f (x k) (G k) hnot)
      have hIcc : αSeq k ∈ Set.Icc (0 : ℝ) 1 :=
        hα_eq ▸ ⟨(pow_pos hβ0 _).le, pow_le_one₀ hβ0.le hβ1.le⟩
      have hdk : d k = y k - x k := ((isNewtonLineSearchStep_def _ _ _ _ _ _ _).mp hnt).1
      have hseg : x k + αSeq k • (y k - x k) ∈ PiMap B l u (x k) := by
        simpa only [add_sub_cancel] using
          (convex_PiMap B l u (x k)).add_smul_sub_mem (self_mem_PiMap ih) hy_Pi hIcc
      rw [hx_next, hdk]
      exact (mem_PiMap_iff.mp hseg).1
    · rw [hnrsw_imp hrsw]; exact hxBar_box

private theorem map_add_left_atTop (K₀ : ℕ) :
    Filter.map (fun k : ℕ ↦ K₀ + k) atTop = atTop := by
  refine le_antisymm (tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩) ?_
  intro s hs
  rw [Filter.mem_map] at hs
  rw [Filter.mem_atTop_sets] at hs ⊢
  rcases hs with ⟨N, hN⟩
  exact ⟨K₀ + N, fun m hm ↦ by
    simpa [Nat.add_sub_cancel' (by omega : K₀ ≤ m)] using hN (m - K₀) (by omega)⟩

/-- Shifting a sequence by `K₀` preserves its topological cluster set. -/
theorem clusterSet_add_left {α : Type*} [TopologicalSpace α] (x : ℕ → α) (K₀ : ℕ) :
    Optimization.clusterSet (fun k ↦ x (K₀ + k)) = Optimization.clusterSet x := by
  ext z
  rw [Optimization.mem_clusterSet_iff, Optimization.mem_clusterSet_iff, MapClusterPt, MapClusterPt]
  change ClusterPt z (Filter.map (x ∘ (fun k ↦ K₀ + k)) atTop) ↔ ClusterPt z (Filter.map x atTop)
  rw [← Filter.map_map, map_add_left_atTop K₀]

/-- Tail reduction for the relaxed switch condition: every `IsRelaxedPGiPNSeq` admits an index
`K₀` such that for all `K ≥ K₀`, `RelaxedSwitchCond η₁ η₂ k` coincides with `SwitchCond` for all
`k ≥ K` and the shifted tail `k ↦ · (K + k)` satisfies `IsPGiPNSeq`. -/
theorem exists_k0_isPGiPNSeq_of_isRelaxedPGiPNSeq {p n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (B : Matrix (Fin p) (Fin n) ℝ)
    {lam1 lam2 : ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsRelaxedPGiPNSeq f B lam1 lam2 l u η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G) :
    ∃ K₀ : ℕ,
      (∀ k ≥ K₀, RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) ↔ SwitchCond B (x k) (xBar k)) ∧
      ∀ K ≥ K₀,
        IsPGiPNSeq f B lam1 lam2 l u μMin μMax τ α b₁ b₂ ϱ σ ς β
          (fun k ↦ x (K + k)) (fun k ↦ xBar (K + k)) (fun k ↦ y (K + k))
          (fun k ↦ d (K + k)) (fun k ↦ μ (K + k)) (fun k ↦ μBar (K + k))
          (fun k ↦ αSeq (K + k)) (fun k ↦ m (K + k)) (fun k ↦ t (K + k))
          (fun k ↦ G (K + k)) := by
  have hbox := hseq.mem_boxSet
  rw [isRelaxedPGiPNSeq_def] at hseq
  rcases hseq with ⟨hη₁, hη₂, hparam, _, hstep⟩
  obtain ⟨K_nat, hK_nat⟩ := exists_nat_gt (max (η₁ * (n : ℝ)) (η₂ * (n : ℝ)))
  refine ⟨max K_nat 1, fun k hk ↦ ?_, fun K hK ↦ ?_⟩
  · have hk1 : 1 ≤ k := le_trans (le_max_right K_nat 1) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hK_le : (K_nat : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left K_nat 1) hk
    exact relaxedSwitchCond_iff_switchCond_of_lt hη₁ hη₂ hk1
      ((div_lt_one hk_pos).mpr (lt_of_le_of_lt (le_max_left _ _) (hK_nat.trans_le hK_le)))
      ((div_lt_one hk_pos).mpr (lt_of_le_of_lt (le_max_right _ _) (hK_nat.trans_le hK_le)))
      B (x k) (xBar k)
  · rw [isPGiPNSeq_def]
    refine ⟨hparam, hbox (K + 0), fun k ↦ ?_⟩
    have hKk : max K_nat 1 ≤ K + k := le_trans hK (Nat.le_add_right K k)
    have hKk1 : 1 ≤ K + k := le_trans (le_max_right K_nat 1) hKk
    have hKk_pos : (0 : ℝ) < ((K + k : ℕ) : ℝ) := by exact_mod_cast hKk1
    have hK_le : (K_nat : ℝ) ≤ ((K + k : ℕ) : ℝ) :=
      by exact_mod_cast le_trans (le_max_left K_nat 1) hKk
    have heqv := relaxedSwitchCond_iff_switchCond_of_lt hη₁ hη₂ hKk1
      ((div_lt_one hKk_pos).mpr (lt_of_le_of_lt (le_max_left _ _) (hK_nat.trans_le hK_le)))
      ((div_lt_one hKk_pos).mpr (lt_of_le_of_lt (le_max_right _ _) (hK_nat.trans_le hK_le)))
      B (x (K + k)) (xBar (K + k))
    obtain ⟨hls, hμB, hne, hsw_imp, hnsw_imp⟩ := hstep (K + k)
    refine ⟨hls, hμB, hne, fun hsw ↦ ?_, fun hnsw ↦ ?_⟩
    · simpa only [Nat.add_assoc] using hsw_imp (heqv.mpr hsw)
    · simpa only [Nat.add_assoc] using hnsw_imp (mt heqv.mp hnsw)

/-- Global convergence under the relaxed switch condition (`η₁, η₂ ≥ 0`): transferring all
asymptotic hypotheses to the shifted tail `k ↦ x (K₀ + k)` where `RelaxedSwitchCond` coincides with
`SwitchCond` yields finite trajectory length `∑ ‖x^{k+1} - x^k‖ < ∞`, Cauchyness, and
convergence to a box-feasible `L`-stationary and limiting-stationary point. -/
theorem gconverge_relaxedSwitch {p n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (B : Matrix (Fin p) (Fin n) ℝ) {lam1 lam2 : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 < lam2) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i, l i ≤ 0) (hu : ∀ i, 0 ≤ u i) {η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β : ℝ}
    {x xBar y d : ℕ → EuclideanSpace ℝ (Fin n)} {μ μBar αSeq : ℕ → ℝ} {m t : ℕ → ℕ}
    {G : ℕ → Matrix (Fin n) (Fin n) ℝ}
    (hseq : IsRelaxedPGiPNSeq f B lam1 lam2 l u η₁ η₂ μMin μMax τ α b₁ b₂ ϱ σ ς β
      x xBar y d μ μBar αSeq m t G)
    (hcBar : ∃ cBar > (0 : ℝ),
      ∀ k : ℕ, RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) → ‖G k‖ ≤ cBar)
    (hG_hess : ∀ᶠ k in atTop,
      RelaxedSwitchCond η₁ η₂ k B (x k) (xBar k) → MatrixGe (G k) (hessMat f (x k)))
    (hLipAssm : HessianLipAssm f x) {T : Finset (Fin p)} {S : Finset (Fin n)}
    (hPi : ∀ᶠ k in atTop, PiMap B l u (x k) = stablePi B l u T S)
    (hND : NonDegenerateClusterAssm f B l u x (stablePi B l u T S))
    (hRatio : AngleRatioAssm f (stablePi B l u T S) x d)
    (hKL : VariationalAnalysis.IsSubdiffKLFun (subproblemPhi f (stablePi B l u T S))) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖) ∧
      CauchySeq x ∧
      ∃ xStar ∈ boxSet l u,
        Tendsto x atTop (𝓝 xStar) ∧
        IsLStationary f (regFun B lam1 lam2 l u) xStar ∧
        IsStationary (objFun f B lam1 lam2 l u) xStar := by
  obtain ⟨K₀, heqv_k, htail⟩ := exists_k0_isPGiPNSeq_of_isRelaxedPGiPNSeq B hseq
  have htail_seq := htail K₀ le_rfl
  obtain ⟨cBar, hcBar_pos, hG_bd⟩ := hcBar
  have hcBar_tail : ∃ cBar' > (0 : ℝ), ∀ k : ℕ,
      SwitchCond B (x (K₀ + k)) (xBar (K₀ + k)) → ‖G (K₀ + k)‖ ≤ cBar' :=
    ⟨cBar, hcBar_pos, fun k hk ↦ hG_bd (K₀ + k) ((heqv_k (K₀ + k) (Nat.le_add_right K₀ k)).mpr hk)⟩
  have hshift : Tendsto (fun k : ℕ ↦ K₀ + k) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ by omega⟩
  have hG_hess_tail : ∀ᶠ k in atTop,
      SwitchCond B (x (K₀ + k)) (xBar (K₀ + k)) → MatrixGe (G (K₀ + k)) (hessMat f (x (K₀ + k))) :=
    (hshift.eventually hG_hess).mono fun k hk hsw ↦
      hk ((heqv_k (K₀ + k) (Nat.le_add_right K₀ k)).mpr hsw)
  have hcl_eq : Optimization.clusterSet (fun k ↦ x (K₀ + k)) = Optimization.clusterSet x :=
    clusterSet_add_left x K₀
  have hLip_tail : HessianLipAssm f (fun k ↦ x (K₀ + k)) := by
    rwa [hessianLipAssm_iff, hcl_eq, ← hessianLipAssm_iff]
  have hPi_tail : ∀ᶠ k in atTop, PiMap B l u (x (K₀ + k)) = stablePi B l u T S :=
    hshift.eventually hPi
  have hND_tail : NonDegenerateClusterAssm f B l u (fun k ↦ x (K₀ + k)) (stablePi B l u T S) := by
    rwa [nonDegenerateClusterAssm_iff, hcl_eq, ← nonDegenerateClusterAssm_iff]
  have hRatio_tail : AngleRatioAssm f (stablePi B l u T S)
      (fun k ↦ x (K₀ + k)) (fun k ↦ d (K₀ + k)) := by
    rcases hRatio with ⟨ξ, hξ_nc, hlim⟩
    refine ⟨fun k ↦ ξ (K₀ + k), hshift.eventually hξ_nc, ?_⟩
    have hlim_eq :
        Filter.liminf (fun k ↦ -⟪gradMap f (x (K₀ + k)) + ξ (K₀ + k), d (K₀ + k)⟫_ℝ /
          (‖gradMap f (x (K₀ + k)) + ξ (K₀ + k)‖ * ‖d (K₀ + k)‖)) atTop =
        Filter.liminf (fun k ↦ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ /
          (‖gradMap f (x k) + ξ k‖ * ‖d k‖)) atTop := by
      have hset :
          {a : ℝ | ∀ᶠ k in atTop,
            a ≤ -⟪gradMap f (x (K₀ + k)) + ξ (K₀ + k), d (K₀ + k)⟫_ℝ /
              (‖gradMap f (x (K₀ + k)) + ξ (K₀ + k)‖ * ‖d (K₀ + k)‖)} =
          {a : ℝ | ∀ᶠ k in atTop,
            a ≤ -⟪gradMap f (x k) + ξ k, d k⟫_ℝ /
              (‖gradMap f (x k) + ξ k‖ * ‖d k‖)} := by
        ext a
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, Filter.eventually_atTop, Filter.eventually_atTop]
        refine ⟨fun ⟨N, hN⟩ ↦ ⟨K₀ + N, fun m hm ↦ ?_⟩,
          fun ⟨N, hN⟩ ↦ ⟨N, fun k hk ↦ hN _ (by omega)⟩⟩
        simpa only [Nat.add_sub_cancel' (by omega : K₀ ≤ m)] using hN (m - K₀) (by omega)
      rw [Filter.liminf_eq, Filter.liminf_eq, hset]
    rwa [hlim_eq]
  obtain ⟨hsum_tail, _, xStar, hxStar_box, hx_tail_lim, hxStar_L, hxStar_stat⟩ :=
    gconverge hf B hlam1 hlam2 hl hu htail_seq hcBar_tail hG_hess_tail hLip_tail hPi_tail
      hND_tail hRatio_tail hKL
  have hsum : Summable (fun k ↦ ‖x (k + 1) - x k‖) :=
    (summable_nat_add_iff K₀).mp (by
      simpa only [Nat.add_comm _ K₀, Nat.add_assoc] using hsum_tail)
  have hcauchy : CauchySeq x := cauchySeq_of_summable_dist (by
    simpa only [dist_eq_norm, norm_sub_rev] using hsum)
  have hx_lim : Tendsto x atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat K₀).mp (by simpa only [Nat.add_comm _ K₀] using hx_tail_lim)
  exact ⟨hsum, hcauchy, xStar, hxStar_box, hx_lim, hxStar_L, hxStar_stat⟩

end RelaxedSwitchGlobalConvergence

end Papers.arxiv_2312_15718
