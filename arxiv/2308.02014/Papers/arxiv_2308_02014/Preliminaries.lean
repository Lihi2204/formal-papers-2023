/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valdines Leite de Sousa Junior, Lucas Vidal
   de Meireles, Samara Costa Lima, Gilson do Nascimento Silva, "Local convergence of an inexact
   proximal algorithm for weakly convex functions", arXiv:2308.02014,
   https://arxiv.org/abs/2308.02014v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonsmoothOptimization.ExtendedWeakConvexity
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Preliminaries for Local Convergence of an Inexact Proximal Algorithm

Formalizes the variational analysis definitions, subdifferential coincidences, weak convexity
characterizations, natural DC decomposition, and Moreau envelope properties for weakly convex
functions on finite-dimensional Euclidean spaces, stated on canonical `TauCeti` and
`NonsmoothOptimization` carriers.

## Main declarations

- `Papers.arxiv_2308_02014.effectiveDomain`, `Papers.arxiv_2308_02014.IsStationary`.
- `Papers.arxiv_2308_02014.moreauEnvelope_eq_sInf`,
  `Papers.arxiv_2308_02014.proximalMap_mem_argmin`.
- `Papers.arxiv_2308_02014.subdifferential_convex_coincidence`,
  `Papers.arxiv_2308_02014.subdifferential_contDiff_one_coincidence`.
- `Papers.arxiv_2308_02014.isWeaklyConvex_three_way_equiv`,
  `Papers.arxiv_2308_02014.dc_decomposition`.
- `Papers.arxiv_2308_02014.proposition_2_1_global`,
  `Papers.arxiv_2308_02014.proposition_2_1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2308.02014v1`):
- Basic variational notation (`dom f`, `e_λ f`, `P_λ f`, convex/Fréchet/limiting subdifferentials,
  and stationarity `0 ∈ ∂f(x̄)`): `effectiveDomain`, `moreauEnvelope_eq_sInf`,
  `proximalMap_mem_argmin`, `subdifferential_convex_coincidence`,
  `subdifferential_contDiff_one_coincidence`, `IsStationary`.
- Weak convexity (`\label{section2}`, Definition 2.1): canonical
  `NonsmoothOptimization.IsErealWeaklyConvexOn` / `NonsmoothOptimization.IsErealWeaklyConvex`
  (with `NonsmoothOptimization.isErealWeaklyConvexOn_iff_Icc`).
- Three-way equivalence: `isWeaklyConvex_three_way_equiv`.
- Natural DC decomposition (`f(x) = ξ(x) - (ρ / 2) ‖x‖²`): `dc_decomposition`.
- Moreau envelope of a $\rho$-weakly convex function:
  `proposition_2_1_global`, `proposition_2_1`.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2308_02014

/-! ### Effective Domain, Moreau Envelope, Subdifferentials, and Stationarity -/

section VariationalNotation

/-- The effective domain `dom f = {x | f x < +∞}` of an extended-real functional. -/
def effectiveDomain {E : Type*} (f : E → EReal) : Set E :=
  {x | f x < ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def {E : Type*} (f : E → EReal) :
    effectiveDomain f = {x | f x < ⊤} := rfl

/-- Membership characterization for `effectiveDomain`. -/
@[simp, grind =]
theorem mem_effectiveDomain_iff {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x < ⊤ := Iff.rfl

/-- Alternative characterization of `effectiveDomain` via `f x ≠ ⊤`. -/
theorem mem_effectiveDomain_iff_ne_top {E : Type*} {f : E → EReal} {x : E} :
    x ∈ effectiveDomain f ↔ f x ≠ ⊤ := by
  rw [mem_effectiveDomain_iff, lt_top_iff_ne_top]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A point `x` is stationary for `f : H → EReal` if `0 ∈ ∂f(x)` in the limiting subdifferential.
-/
def IsStationary (f : H → EReal) (x : H) : Prop :=
  (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x

/-- Definitional unfolding of `IsStationary`. -/
theorem isStationary_def (f : H → EReal) (x : H) :
    IsStationary f x = ((0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x) := rfl

/-- Logical characterization of `IsStationary`. -/
@[simp, grind =]
theorem isStationary_iff {f : H → EReal} {x : H} :
    IsStationary f x ↔ (0 : H) ∈ VariationalAnalysis.innerLimitingSubdiff f x := Iff.rfl

/-- Inclusion of the Fréchet subdifferential into the limiting subdifferential. -/
theorem innerFrechetSubdiff_subset_innerLimitingSubdiff (f : H → EReal) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff f x ⊆ VariationalAnalysis.innerLimitingSubdiff f x :=
  VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff f x

section HilbertProperties

variable [CompleteSpace H]

/-- Infimum representation of `TauCeti.moreauEnvelope` for proper lower semicontinuous
`ρ`-weakly convex functionals when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem moreauEnvelope_eq_sInf {ρ : ℝ} {f : H → EReal} (hprop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    ((TauCeti.moreauEnvelope f γ x : ℝ) : EReal) =
      sInf {y : EReal | ∃ z : H, y = f z + ((‖x - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal)} := by
  rw [NonsmoothOptimization.coe_moreauEnvelope_eq_moreauYosida_of_isErealWeaklyConvex
    hprop hlsc hwc hγ hργ x, TauCeti.moreauYosida_eq_iInf]
  refine congrArg sInf (Set.ext fun y ↦ ?_)
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine exists_congr fun z ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm, eq_comm]

/-- Global minimizer (`argmin`) characterization of `TauCeti.proximalMap` for proper lower
semicontinuous `ρ`-weakly convex functionals when `0 < γ` and `0 < 1 - ρ * γ`. -/
theorem proximalMap_mem_argmin {ρ : ℝ} {f : H → EReal} (hprop : TauCeti.IsProper f)
    (hlsc : LowerSemicontinuous f) (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f)
    {γ : ℝ≥0} (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : H) :
    IsMinOn (fun z : H ↦ f z + ((‖x - z‖ ^ 2 / (2 * (γ : ℝ)) : ℝ) : EReal)) Set.univ
      (TauCeti.proximalMap f γ x) := by
  have hmem := TauCeti.mem_moreauYosidaResolvent_iff_isMinOn.1
    (NonsmoothOptimization.proximalMap_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
      hprop hlsc hwc hγ hργ x)
  convert hmem using 2 with z
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hγ, dist_eq_norm]

/-- For a proper convex extended-real functional, the Fréchet subdifferential, the limiting
subdifferential, and the convex subdifferential coincide everywhere. -/
theorem subdifferential_convex_coincidence {f : H → EReal} (hprop : TauCeti.IsProper f)
    (hconv : Convex ℝ {p : H × ℝ | f p.1 ≤ (p.2 : EReal)}) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff f x = TauCeti.subdifferential (innerₗ H) f x ∧
      VariationalAnalysis.innerLimitingSubdiff f x = TauCeti.subdifferential (innerₗ H) f x := by
  have hwc0 : NonsmoothOptimization.IsErealWeaklyConvex 0 f := by
    rw [NonsmoothOptimization.isErealWeaklyConvex_def,
      ← NonsmoothOptimization.convex_epigraph_add_half_norm_sq_iff (ρ := 0) convex_univ
        (fun z _ ↦ hprop.ne_bot z)]
    convert hconv using 1
    ext ⟨z, r⟩
    simp
  have hfl :=
    NonsmoothOptimization.innerFrechetSubdiff_eq_innerLimitingSubdiff_of_isErealWeaklyConvex
      hprop.ne_bot hwc0 x
  have hlc : VariationalAnalysis.innerLimitingSubdiff f x =
      TauCeti.subdifferential (innerₗ H) f x := by
    ext v
    rw [NonsmoothOptimization.mem_innerLimitingSubdiff_iff_mem_subdifferential_add_half_norm_sq
      hprop.ne_bot hwc0]
    simp
  exact ⟨hfl.trans hlc, hlc⟩

private lemma gradient_mem_innerFrechetSubdiff_coe {g : H → ℝ} (hg : ContDiff ℝ 1 g) (x : H) :
    ∇ g x ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hfderiv : HasFDerivAt g (InnerProductSpace.toDual ℝ H (∇ g x)) x :=
    (hg.differentiable one_ne_zero x).hasFDerivAt.hasGradientAt.hasFDerivAt
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hfderiv.isLittleO.bound hε)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hbound := hball (by simpa [dist_eq_norm] using hy)
  simp only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply] at hbound
  rw [EReal.toReal_coe, EReal.coe_le_coe_iff]
  linarith [(abs_le.1 hbound).1]

private lemma eq_gradient_of_mem_innerFrechetSubdiff_coe {g : H → ℝ} (hg : ContDiff ℝ 1 g)
    {x v : H} (hv : v ∈ VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x) :
    v = ∇ g x := by
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos] at hv
  rcases hv with ⟨_, _, hfd⟩
  have hfderiv : HasFDerivAt g (InnerProductSpace.toDual ℝ H (∇ g x)) x :=
    (hg.differentiable one_ne_zero x).hasFDerivAt.hasGradientAt.hasFDerivAt
  suffices hinner : ∀ d : H, ⟪v - ∇ g x, d⟫ ≤ 0 by
    have h0 := hinner (v - ∇ g x)
    rw [real_inner_self_eq_norm_sq] at h0
    exact sub_eq_zero.1 (norm_eq_zero.1 ((sq_nonpos_iff _).1 h0))
  intro d
  rw [inner_sub_left, sub_nonpos]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set ε' : ℝ := ε / (2 * (‖d‖ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ₁, hδ₁, hball₁⟩ := hfd ε' hε'
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hfderiv.isLittleO.bound hε')
  set t : ℝ := min (δ₁ / (2 * (‖d‖ + 1))) (δ₂ / (2 * (‖d‖ + 1)))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  have ht_norm₁ : ‖(x + t • d) - x‖ < δ₁ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ₁ / (2 * (‖d‖ + 1)) := min_le_left _ _
    calc t * ‖d‖ ≤ (δ₁ / (2 * (‖d‖ + 1))) * (‖d‖ + 1) := by
          gcongr
          linarith
      _ = δ₁ / 2 := by field_simp
      _ < δ₁ := half_lt_self hδ₁
  have ht_norm₂ : dist (x + t • d) x < δ₂ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_le : t ≤ δ₂ / (2 * (‖d‖ + 1)) := min_le_right _ _
    calc t * ‖d‖ ≤ (δ₂ / (2 * (‖d‖ + 1))) * (‖d‖ + 1) := by
          gcongr
          linarith
      _ = δ₂ / 2 := by field_simp
      _ < δ₂ := half_lt_self hδ₂
  have hb₁ := hball₁ (x + t • d) ht_norm₁
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
    EReal.toReal_coe, EReal.coe_le_coe_iff] at hb₁
  have hb₂ := hball₂ ht_norm₂
  simp only [add_sub_cancel_left, Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hb₂
  have hb₂_upper : g (x + t • d) - g x ≤ t * ⟪∇ g x, d⟫ + ε' * (t * ‖d‖) := by
    linarith [(abs_le.1 hb₂).2]
  have hmul : t * ⟪v, d⟫ ≤ t * (⟪∇ g x, d⟫ + 2 * ε' * ‖d‖) := by linarith
  have hdiv : ⟪v, d⟫ ≤ ⟪∇ g x, d⟫ + 2 * ε' * ‖d‖ := le_of_mul_le_mul_left hmul ht_pos
  have hbound : 2 * ε' * ‖d‖ ≤ ε := by
    simp only [ε']
    rw [show 2 * (ε / (2 * (‖d‖ + 1))) * ‖d‖ = ε * (‖d‖ / (‖d‖ + 1)) by field_simp]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))
  linarith

/-- For a $C^1$-smooth real function `g : H → ℝ`, both the Fréchet subdifferential and the
limiting subdifferential of `z ↦ (g z : EReal)` at `x` coincide with `{∇ g x}`. -/
theorem subdifferential_contDiff_one_coincidence {g : H → ℝ} (hg : ContDiff ℝ 1 g) (x : H) :
    VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x = {∇ g x} ∧
      VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (g z : EReal)) x = {∇ g x} := by
  have hfre : VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (g z : EReal)) x = {∇ g x} := by
    ext v
    exact ⟨eq_gradient_of_mem_innerFrechetSubdiff_coe hg,
      fun hv ↦ hv ▸ gradient_mem_innerFrechetSubdiff_coe hg x⟩
  refine ⟨hfre, ?_⟩
  ext v
  refine ⟨fun hv ↦ ?_, fun hv ↦
    hv ▸ VariationalAnalysis.innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
      (gradient_mem_innerFrechetSubdiff_coe hg x)⟩
  rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨_, _, u, d, hmem, hu, _, hd⟩
  have hd_grad : ∀ k, d k = ∇ g (u k) :=
    fun k ↦ eq_gradient_of_mem_innerFrechetSubdiff_coe hg (hmem k)
  have hcont_grad : Continuous (∇ g) := by
    have hfd_eq : ∇ g = fun z ↦ (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ g z) := rfl
    rw [hfd_eq]
    exact (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hg.continuous_fderiv one_ne_zero)
  have hgrad_lim : Tendsto (fun k ↦ ∇ g (u k)) atTop (𝓝 (∇ g x)) :=
    (hcont_grad.tendsto x).comp hu
  rw [show d = fun k ↦ ∇ g (u k) from funext hd_grad] at hd
  exact tendsto_nhds_unique hd hgrad_lim

end HilbertProperties

end VariationalNotation

/-! ### Weak Convexity, Three-Way Characterization, DC Decomposition, and Moreau Calculus -/

section WeakConvexityTheory

/-- Three-way characterization of global `ρ`-weak convexity for locally Lipschitz functions on
`ℝ^n`: (1) weak convexity on `ℝ^n`, (2) convexity of `x ↦ f x + (ρ / 2) * ‖x‖ ^ 2` on `ℝ^n`,
and (3) quadratic lower support by `innerLimitingSubdiff`. -/
theorem isWeaklyConvex_three_way_equiv {n : ℕ} {ρ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hlip : ∀ x, VariationalAnalysis.IsLocallyLipschitzAt f x) :
    List.TFAE [
      NonsmoothOptimization.IsErealWeaklyConvex ρ (fun z ↦ (f z : EReal)),
      ConvexOn ℝ Set.univ (fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2),
      ∀ x y : EuclideanSpace ℝ (Fin n),
        ∀ v ∈ VariationalAnalysis.innerLimitingSubdiff (fun z ↦ (f z : EReal)) x,
          f x + ⟪v, y - x⟫ - (ρ / 2) * ‖y - x‖ ^ 2 ≤ f y
    ] :=
  NonsmoothOptimization.isErealWeaklyConvex_coe_tfae hlip

/-- Natural difference-of-convex (DC) decomposition of a proper lower semicontinuous `ρ`-weakly
convex functional `f : H → EReal` (`0 ≤ ρ`): setting `ξ x := f x + (ρ / 2) * ‖x‖ ^ 2`, `ξ` is
convex (in `Γ₀(H)`) and `f x = ξ x - (ρ / 2) * ‖x‖ ^ 2` everywhere. -/
theorem dc_decomposition {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ : ℝ} {f : H → EReal} (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) :
    let ξ : H → EReal := fun z ↦ f z + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal)
    VariationalAnalysis.InGamma0 ξ ∧
      ∀ z : H, f z = ξ z - (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
  intro ξ
  refine ⟨NonsmoothOptimization.inGamma0_add_half_norm_sq hprop hlsc hwc, fun z ↦ ?_⟩
  simp only [ξ]
  cases hfz : f z with
  | bot => simp
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe]
  | coe r =>
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    ring

/-- Global Moreau envelope and proximal operator properties for proper lower semicontinuous
`ρ`-weakly convex functionals on `ℝ^n` when `0 < λ < 1 / ρ`: single-valuedness,
`(1 - λ * ρ)⁻¹`-Lipschitz continuity and resolvent formula for `P_λ f`, $C^1$-smoothness and
gradient formula for `e_λ f`, and stationarity coincidence. -/
theorem proposition_2_1_global {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hprop : TauCeti.IsProper f) (hlsc : LowerSemicontinuous f)
    {ρ : ℝ} (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) (hρ : 0 < ρ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / ρ) :
    (∀ x, ∃! p, p ∈ TauCeti.moreauYosidaResolvent f lam x) ∧
      LipschitzOnWith (Real.toNNReal (1 / (1 - (lam : ℝ) * ρ)))
        (TauCeti.proximalMap f lam) Set.univ ∧
      (∀ x p, p = TauCeti.proximalMap f lam x ↔
        (lam : ℝ)⁻¹ • (x - p) ∈ VariationalAnalysis.innerLimitingSubdiff f p) ∧
      ContDiff ℝ 1 (TauCeti.moreauEnvelope f lam) ∧
      (∀ x, ∇ (TauCeti.moreauEnvelope f lam) x =
        (lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f lam x)) ∧
      (∀ x, ∇ (TauCeti.moreauEnvelope f lam) x = 0 ↔ IsStationary f x) := by
  have hρl : 0 < 1 - ρ * (lam : ℝ) := by
    have hmul : (lam : ℝ) * ρ < 1 := (lt_div_iff₀ hρ).1 hlam_lt
    linarith
  refine ⟨fun x ↦
      NonsmoothOptimization.existsUnique_mem_moreauYosidaResolvent_of_isErealWeaklyConvex
        hprop hlsc hwc hlam_pos hρl x,
    ?_,
    fun x p ↦
      NonsmoothOptimization.eq_proximalMap_iff_mem_innerLimitingSubdiff_of_isErealWeaklyConvex
        hprop hlsc hwc hlam_pos hρl,
    NonsmoothOptimization.contDiff_one_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl,
    fun x ↦ NonsmoothOptimization.gradient_moreauEnvelope_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl x,
    fun x ↦ ?_⟩
  · have hlip := NonsmoothOptimization.lipschitzWith_proximalMap_of_isErealWeaklyConvex
      hprop hlsc hwc hlam_pos hρl
    rw [show (1 - ρ * (lam : ℝ))⁻¹ = 1 / (1 - (lam : ℝ) * ρ) by ring] at hlip
    exact hlip.lipschitzOnWith
  · rw [isStationary_iff]
    exact NonsmoothOptimization.gradient_moreauEnvelope_eq_zero_iff_zero_mem_innerLimitingSubdiff
      hprop hlsc hwc hlam_pos hρl x

/-- Local neighborhood Moreau envelope and proximal calculus around a stationary point `x̄ ∈ dom f`
of a lower semicontinuous `ρ`-weakly convex function `f : ℝ^n → EReal` (`ρ > 0`): for
`λ ∈ (0, 1 / ρ)` there exists `α > 0` such that on `B[x̄, α]`, `P_λ f` is single-valued,
`(1 - λ * ρ)⁻¹`-Lipschitz continuous, and equal to `(I + λ ∂f)⁻¹`, `e_λ f` is $C^1$-smooth with
`∇ e_λ f(x) = λ⁻¹ (x - P_λ f(x))`, and stationary points of `e_λ f` and `f` coincide. -/
theorem proposition_2_1 {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EReal}
    (hbot : ∀ x, f x ≠ ⊥) (hlsc : LowerSemicontinuous f)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar_dom : xbar ∈ effectiveDomain f)
    (hxbar_stat : IsStationary f xbar)
    {ρ : ℝ} (hwc : NonsmoothOptimization.IsErealWeaklyConvex ρ f) (hρ : 0 < ρ)
    {lam : ℝ≥0} (hlam_pos : 0 < lam) (hlam_lt : (lam : ℝ) < 1 / ρ) :
    ∃ α : ℝ, 0 < α ∧
      (∀ x ∈ Metric.closedBall xbar α, ∃! p, p ∈ TauCeti.moreauYosidaResolvent f lam x) ∧
      LipschitzOnWith (Real.toNNReal (1 / (1 - (lam : ℝ) * ρ)))
        (TauCeti.proximalMap f lam) (Metric.closedBall xbar α) ∧
      (∀ x ∈ Metric.closedBall xbar α, ∀ p,
        p = TauCeti.proximalMap f lam x ↔
          (lam : ℝ)⁻¹ • (x - p) ∈ VariationalAnalysis.innerLimitingSubdiff f p) ∧
      ContDiff ℝ 1 (TauCeti.moreauEnvelope f lam) ∧
      (∀ x ∈ Metric.closedBall xbar α,
        ∇ (TauCeti.moreauEnvelope f lam) x =
          (lam : ℝ)⁻¹ • (x - TauCeti.proximalMap f lam x)) ∧
      (∀ x ∈ Metric.closedBall xbar α,
        ∇ (TauCeti.moreauEnvelope f lam) x = 0 ↔ IsStationary f x) ∧
      ∇ (TauCeti.moreauEnvelope f lam) xbar = 0 := by
  have hprop : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨hbot, ⟨xbar, mem_effectiveDomain_iff_ne_top.1 hxbar_dom⟩⟩
  obtain ⟨huniq, hlip, hres, hc1, hgrad, hstat⟩ :=
    proposition_2_1_global hprop hlsc hwc hρ hlam_pos hlam_lt
  exact ⟨1, zero_lt_one, fun x _ ↦ huniq x, hlip.mono (Set.subset_univ _),
    fun x _ p ↦ hres x p, hc1, fun x _ ↦ hgrad x, fun x _ ↦ hstat x,
    (hstat xbar).2 hxbar_stat⟩

end WeakConvexityTheory

end Papers.arxiv_2308_02014
