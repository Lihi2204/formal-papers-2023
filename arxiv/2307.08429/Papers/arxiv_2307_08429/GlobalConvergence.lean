/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. F. Prudente, D. R. Souza, "Global
   convergence of a BFGS-type algorithm for nonconvex multiobjective optimization problems",
   arXiv:2307.08429, https://arxiv.org/abs/2307.08429, DOI:
   https://doi.org/10.1007/s10589-024-00571-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08429.BFGSPotential
public import Papers.arxiv_2307_08429.Preliminaries

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Well-Definedness and Global Convergence of the Modified Multiobjective BFGS Method

This module formalizes under standard Lean axioms the multiobjective Wolfe step-size existence
theory, single-step and full-algorithm well-definedness, the multiobjective Zoutendijk condition,
the Byrd–Nocedal good-angle fraction specialization, the regularized curvature and secant bounds,
and the global convergence theorems (both without convexity and under strict convexity) from
Section 3 of L. F. Prudente and D. R. Souza, *Global convergence of a BFGS-type algorithm for
nonconvex multiobjective optimization problems* (`arXiv:2307.08429v2`).

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_08429`:

- **Multiobjective Wolfe line-search existence and algorithm well-definedness**:
  `exists_open_interval_isMultiobjectiveWolfeStep`, `exists_isMultiobjectiveWolfeStep`,
  `mbfgs_step_wellDefined`, `mbfgs_algorithm_wellDefined`.
- **Multiobjective Zoutendijk summability condition**:
  `summable_maxDirDeriv_sq_div_norm_sq`.
- **Byrd–Nocedal good-angle fraction along MBFGS sequences**:
  `bfgsCosAngle_step_eq_dir`, `exists_good_bfgsCosAngle_fraction_of_isMBFGSSequence`.
- **Safeguarded curvature and secant-ratio bounds**:
  `exists_mbfgs_curvature_and_secant_bounds`.
- **Global convergence without convexity and full convergence under strict convexity**:
  `isBoundedUnder_le_norm_steepestDescentDirAt`, `isBoundedUnder_ge_norm_steepestDescentDirAt`,
  `liminf_norm_steepestDescentDirAt_eq_zero`, `exists_subseq_tendsto_isParetoCritical`,
  `exists_clusterPt_isParetoCritical`, `global_convergence_isMBFGSSequence`,
  `exists_isEfficient_and_tendsto_of_strictConvexOn`.

## Source correspondence

Anchored to `BFGS-Global.tex` (`arXiv:2307.08429v2`):

- `\label{assumption1}`,
  `\label{teo:well}`: `exists_open_interval_isMultiobjectiveWolfeStep`,
  `exists_isMultiobjectiveWolfeStep`, `mbfgs_step_wellDefined`,
  `mbfgs_algorithm_wellDefined`.
- `\label{prop:zout}`, `\label{Zout}`: `summable_maxDirDeriv_sq_div_norm_sq`.
- `\label{l:poa}`: `bfgsCosAngle_step_eq_dir`,
  `exists_good_bfgsCosAngle_fraction_of_isMBFGSSequence`.
- `\label{l:goiania}`: `exists_mbfgs_curvature_and_secant_bounds`.
- `\label{bh}`, `\label{floripa}`:
  `isBoundedUnder_le_norm_steepestDescentDirAt`,
  `isBoundedUnder_ge_norm_steepestDescentDirAt`,
  `liminf_norm_steepestDescentDirAt_eq_zero`,
  `exists_subseq_tendsto_isParetoCritical`,
  `exists_clusterPt_isParetoCritical`,
  `global_convergence_isMBFGSSequence`.
- Unlabelled strict-convexity convergence theorem (lines 506–517):
  `exists_isEfficient_and_tendsto_of_strictConvexOn`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_08429

open Multiobjective Filter Matrix Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

/-! ### Smoothness and sublevel-set compactness helpers -/

section Helpers

private lemma inner_eq_ofLp_dotProduct {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma norm_sq_eq_ofLp_dotProduct {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    ‖u‖ ^ 2 = u.ofLp ⬝ᵥ u.ofLp := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_ofLp_dotProduct]

private lemma contDiff_coord {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin m) :
    ContDiff ℝ 1 (fun y ↦ F y j) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).contDiff).comp hF

private lemma differentiable_coord {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin m) :
    Differentiable ℝ (fun y ↦ F y j) :=
  (contDiff_coord hF j).differentiable one_ne_zero

private lemma continuous_coord {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin m) :
    Continuous (fun y ↦ F y j) :=
  (contDiff_coord hF j).continuous

private lemma continuous_gradient_coord {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (j : Fin m) :
    Continuous (gradient (fun y ↦ F y j)) := by
  have hfd : Continuous (fderiv ℝ (fun y ↦ F y j)) :=
    (contDiff_coord hF j).continuous_fderiv one_ne_zero
  have heq : gradient (fun y ↦ F y j) =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm ∘
        fderiv ℝ (fun y ↦ F y j) := by
    ext y
    simp [← toDual_gradient]
  rw [heq]
  exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd

private lemma continuous_maxDirDeriv_left {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} (hF : ContDiff ℝ 1 F)
    (d : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun y ↦ maxDirDeriv F y d) := by
  have hfun : (fun y ↦ maxDirDeriv F y d) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun j y ↦ ⟪gradient (fun z ↦ F z j) y, d⟫_ℝ) := by
    ext y
    rw [maxDirDeriv_apply, Finset.sup'_apply]
  rw [hfun]
  exact Continuous.finset_sup' _ fun j _ ↦
    (continuous_gradient_coord hF j).inner (𝕜 := ℝ) continuous_const

private lemma hasDerivAt_ray_coord {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (x d : EuclideanSpace ℝ (Fin n)) (j : Fin m) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ F (x + t • d) j)
      ⟪gradient (fun y ↦ F y j) (x + α • d), d⟫_ℝ α := by
  have hpath : HasDerivAt (fun t : ℝ ↦ x + t • d) d α := by
    simpa using ((hasDerivAt_id α).smul_const d).const_add x
  have hf : HasFDerivAt (fun y ↦ F y j)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient (fun y ↦ F y j) (x + α • d))) (x + α • d) :=
    hasGradientAt_iff_hasFDerivAt.mp
      ((differentiable_coord hF j (x + α • d)).hasGradientAt)
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    hf.comp_hasDerivAt α hpath

private lemma mem_levelSet_self {n m : ℕ} (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    x₀ ∈ levelSet F x₀ :=
  mem_levelSet_iff.mpr le_rfl

private lemma isClosed_levelSet {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    (hF : ContDiff ℝ 1 F) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsClosed (levelSet F x₀) := by
  have heq : levelSet F x₀ = ⋂ j : Fin m, {x | F x j ≤ F x₀ j} := by
    ext x
    simp only [mem_levelSet_iff, Pi.le_def, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun j ↦ isClosed_le (continuous_coord hF j) continuous_const

private lemma isCompact_levelSet {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀)) :
    IsCompact (levelSet F x₀) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_levelSet hF x₀) hL_bdd

private lemma exists_bddBelow_on_levelSet {n m : ℕ} {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀)) (j : Fin m) :
    ∃ M : ℝ, ∀ y ∈ levelSet F x₀, M ≤ F y j := by
  obtain ⟨yMin, _, hyMin⟩ := (isCompact_levelSet hF hL_bdd).exists_isMinOn
    ⟨x₀, mem_levelSet_self F x₀⟩ (continuous_coord hF j).continuousOn
  exact ⟨F yMin j, fun y hy ↦ hyMin hy⟩

end Helpers

/-! ### Multiobjective Wolfe step existence and well-definedness of Algorithm 1 -/

section WolfeAndWellDefinedness

/-- If `F` is continuously differentiable, the initial sublevel set `levelSet F x₀` is bounded,
`x ∈ levelSet F x₀`, `maxDirDeriv F x d < 0`, `0 < ρ < 1 / 2`, and `ρ < σ < 1`, then there exists
a nonempty open interval `(a, b) ⊆ (0, ∞)` of step sizes satisfying `IsMultiobjectiveWolfeStep`. -/
theorem exists_open_interval_isMultiobjectiveWolfeStep {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x d : EuclideanSpace ℝ (Fin n)} {ρ σ : ℝ}
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀))
    (hx : x ∈ levelSet F x₀)
    (hd : maxDirDeriv F x d < 0)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo ρ 1) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧
      ∀ α ∈ Set.Ioo a b, IsMultiobjectiveWolfeStep F ρ σ x d α := by
  have hd_ne : d ≠ 0 := by
    rintro rfl
    rw [maxDirDeriv_zero_right] at hd
    exact lt_irrefl 0 hd
  have hd_norm_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  have hρ_pos : 0 < ρ := hρ.1
  have hρ_lt_one : ρ < 1 := hρ.2.trans (by norm_num)
  let D₀ : ℝ := maxDirDeriv F x d
  let φ : Fin m → ℝ → ℝ := fun j α ↦ F (x + α • d) j - F x j - ρ * α * D₀
  let Φ : ℝ → ℝ := fun α ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ φ j α
  have hφ_deriv : ∀ j α,
      HasDerivAt (φ j) (⟪gradient (fun y ↦ F y j) (x + α • d), d⟫_ℝ - ρ * D₀) α := fun j α ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ ρ * t * D₀) (ρ * D₀) α := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (ρ * D₀) * t) (ρ * D₀) α := by
        simpa using (hasDerivAt_id α).const_mul (ρ * D₀)
      exact (funext fun t ↦ by ring : (fun t : ℝ ↦ ρ * t * D₀) = fun t ↦ (ρ * D₀) * t) ▸ h1
    exact ((hasDerivAt_ray_coord hF x d j α).sub_const (F x j)).sub hlin
  have hφ_cont : ∀ j, Continuous (φ j) := fun j ↦
    continuous_iff_continuousAt.mpr fun α ↦ (hφ_deriv j α).continuousAt
  have hΦ_cont : Continuous Φ := by
    have hΦ_eq : Φ = Finset.univ.sup' Finset.univ_nonempty φ := by
      ext α
      exact (Finset.sup'_apply Finset.univ_nonempty φ α).symm
    rw [hΦ_eq]
    exact Continuous.finset_sup' _ fun j _ ↦ hφ_cont j
  have hφ_zero : ∀ j, φ j 0 = 0 := fun j ↦ by simp [φ]
  have hev_neg : ∀ j : Fin m, ∀ᶠ α : ℝ in 𝓝[>] 0, φ j α < 0 := fun j ↦ by
    have hd_j : ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ - ρ * D₀ < 0 := by
      have hle : ⟪gradient (fun y ↦ F y j) x, d⟫_ℝ ≤ D₀ := inner_gradient_le_maxDirDeriv F x d j
      have h1mr : 0 < 1 - ρ := sub_pos.mpr hρ_lt_one
      have hprod : (1 - ρ) * D₀ < 0 := mul_neg_of_pos_of_neg h1mr hd
      linarith
    have h0 : HasDerivAt (φ j) (⟪gradient (fun y ↦ F y j) x, d⟫_ℝ - ρ * D₀) 0 := by
      simpa only [zero_smul, add_zero] using hφ_deriv j 0
    have hslope : ∀ᶠ α : ℝ in 𝓝[>] 0, α⁻¹ * φ j α < 0 := by
      simpa [hφ_zero j, smul_eq_mul] using
        h0.tendsto_slope_zero_right.eventually (Iio_mem_nhds hd_j)
    filter_upwards [hslope, self_mem_nhdsWithin] with α hα hα_pos
    simp only [Set.mem_Ioi] at hα_pos
    nlinarith [inv_pos.mpr hα_pos, mul_inv_cancel₀ hα_pos.ne']
  obtain ⟨δ₀, hδ₀_pos, hIoo_neg⟩ :=
    (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (Filter.eventually_all.mpr hev_neg)
  let ε₀ : ℝ := δ₀ / 2
  have hε₀_pos : 0 < ε₀ := half_pos hδ₀_pos
  have hΦ_neg_Ioc : ∀ α ∈ Set.Ioc (0 : ℝ) ε₀, Φ α < 0 := fun α hα ↦
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun j _ ↦
      hIoo_neg ⟨hα.1, hα.2.trans_lt (half_lt_self hδ₀_pos)⟩ j
  have hex_cross : ∃ α₁ ≥ ε₀, 0 ≤ Φ α₁ := by
    by_contra hno
    push Not at hno
    have hall_neg : ∀ α > (0 : ℝ), Φ α < 0 := fun α hα ↦ by
      by_cases hle : α ≤ ε₀
      · exact hΦ_neg_Ioc α ⟨hα, hle⟩
      · exact hno α (le_of_not_ge hle)
    have hray_mem : ∀ α > (0 : ℝ), x + α • d ∈ levelSet F x₀ := fun α hα ↦ by
      rw [mem_levelSet_iff]
      intro j
      have hφ_lt : φ j α < 0 :=
        (Finset.le_sup' (fun i ↦ φ i α) (Finset.mem_univ j)).trans_lt (hall_neg α hα)
      have hdec : ρ * α * D₀ < 0 := mul_neg_of_pos_of_neg (mul_pos hρ_pos hα) hd
      have hx_le : F x j ≤ F x₀ j := mem_levelSet_iff.mp hx j
      dsimp only [φ] at hφ_lt
      linarith
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hL_bdd
    let αBig : ℝ := (max C 0 + ‖x‖ + 1) / ‖d‖
    have hαBig_pos : 0 < αBig := div_pos (by positivity) hd_norm_pos
    have hnorm_le : ‖x + αBig • d‖ ≤ C := hC (x + αBig • d) (hray_mem αBig hαBig_pos)
    have htri : αBig * ‖d‖ ≤ ‖x + αBig • d‖ + ‖x‖ := by
      calc αBig * ‖d‖ = ‖αBig • d‖ := by rw [norm_smul, Real.norm_of_nonneg hαBig_pos.le]
        _ = ‖(x + αBig • d) - x‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖x + αBig • d‖ + ‖x‖ := norm_sub_le _ _
    have hprod_eq : αBig * ‖d‖ = max C 0 + ‖x‖ + 1 := div_mul_cancel₀ _ hd_norm_pos.ne'
    linarith [le_max_left C 0]
  obtain ⟨α₁, hε₀_le_α₁, hΦ_α₁_nonneg⟩ := hex_cross
  let S : Set ℝ := Set.Icc ε₀ α₁ ∩ Φ ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨α₁, ⟨hε₀_le_α₁, le_rfl⟩, hΦ_α₁_nonneg⟩
  have hS_bdd : BddBelow S := ⟨ε₀, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S := isClosed_Icc.inter (isClosed_Ici.preimage hΦ_cont)
  let αStar : ℝ := sInf S
  have hαStar_mem : αStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hαStar_pos : 0 < αStar := hε₀_pos.trans_le hαStar_mem.1.1
  have hαStar_le_α₁ : αStar ≤ α₁ := hαStar_mem.1.2
  have hΦ_neg_Ioo : ∀ α ∈ Set.Ioo 0 αStar, Φ α < 0 := fun α hα ↦ by
    by_cases hle : α ≤ ε₀
    · exact hΦ_neg_Ioc α ⟨hα.1, hle⟩
    · push Not at hle
      by_contra hge
      push Not at hge
      exact hα.2.not_ge (csInf_le hS_bdd ⟨⟨hle.le, hα.2.le.trans hαStar_le_α₁⟩, hge⟩)
  have hΦ_αStar_nonpos : Φ αStar ≤ 0 := by
    have htend : Tendsto Φ (𝓝[Set.Ioo 0 αStar] αStar) (𝓝 (Φ αStar)) :=
      hΦ_cont.continuousAt.mono_left nhdsWithin_le_nhds
    have hne : (𝓝[Set.Ioo 0 αStar] αStar).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hαStar_pos.ne]
      exact ⟨hαStar_pos.le, le_rfl⟩
    exact le_of_tendsto htend (eventually_nhdsWithin_of_forall fun α hα ↦ (hΦ_neg_Ioo α hα).le)
  have hΦ_αStar_zero : Φ αStar = 0 := le_antisymm hΦ_αStar_nonpos hαStar_mem.2
  obtain ⟨jStar, -, hjStar_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin m ↦ φ j αStar)
  have hφ_jStar_αStar : φ jStar αStar = 0 := hjStar_eq.symm.trans hΦ_αStar_zero
  obtain ⟨αBar, hαBar_mem, hαBar_deriv⟩ := exists_hasDerivAt_eq_zero hαStar_pos
    (hφ_cont jStar).continuousOn (by rw [hφ_zero jStar, hφ_jStar_αStar])
    (fun t _ ↦ hφ_deriv jStar t)
  have hcurv_strict_αBar : σ * D₀ < maxDirDeriv F (x + αBar • d) d := by
    have hgrad_eq : ⟪gradient (fun y ↦ F y jStar) (x + αBar • d), d⟫_ℝ = ρ * D₀ := by
      linarith [hαBar_deriv]
    have hσ_lt_ρ : σ * D₀ < ρ * D₀ := mul_lt_mul_of_neg_right hσ.1 hd
    exact hσ_lt_ρ.trans_le
      (hgrad_eq ▸ inner_gradient_le_maxDirDeriv F (x + αBar • d) d jStar)
  have harm_strict_αBar : Φ αBar < 0 := hΦ_neg_Ioo αBar hαBar_mem
  have hD_ray_cont : Continuous (fun α : ℝ ↦ maxDirDeriv F (x + α • d) d) :=
    (continuous_maxDirDeriv_left hF d).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  let U : Set ℝ := {α : ℝ | 0 < α ∧ Φ α < 0 ∧ σ * D₀ < maxDirDeriv F (x + α • d) d}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt hΦ_cont continuous_const).inter
        (isOpen_lt continuous_const hD_ray_cont))
  have hαBar_in_U : αBar ∈ U := ⟨hαBar_mem.1, harm_strict_αBar, hcurv_strict_αBar⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU_open αBar hαBar_in_U
  let r' : ℝ := min r (αBar / 2)
  have hr'_pos : 0 < r' := lt_min hr_pos (half_pos hαBar_mem.1)
  have hr'_le_half : r' ≤ αBar / 2 := min_le_right _ _
  have hr'_le_r : r' ≤ r := min_le_left _ _
  refine ⟨αBar - r', αBar + r', by linarith, by linarith, fun α hα ↦ ?_⟩
  have hα_ball : α ∈ Metric.ball αBar r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hα.1], by linarith [hα.2]⟩
  obtain ⟨hα_pos, hΦ_lt, hcurv_lt⟩ := hr_sub hα_ball
  rw [isMultiobjectiveWolfeStep_iff]
  refine ⟨hα_pos, fun j ↦ ?_, hcurv_lt.le⟩
  have hφ_le : φ j α ≤ 0 :=
    (Finset.le_sup' (fun i ↦ φ i α) (Finset.mem_univ j)).trans hΦ_lt.le
  dsimp only [φ, D₀] at hφ_le
  linarith

/-- Existence of a strictly positive multiobjective Wolfe step size along any direction `d` with
`maxDirDeriv F x d < 0` at `x ∈ levelSet F x₀` when `F` is continuously differentiable and
`levelSet F x₀` is bounded. -/
theorem exists_isMultiobjectiveWolfeStep {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x d : EuclideanSpace ℝ (Fin n)} {ρ σ : ℝ}
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀))
    (hx : x ∈ levelSet F x₀)
    (hd : maxDirDeriv F x d < 0)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo ρ 1) :
    ∃ α > 0, IsMultiobjectiveWolfeStep F ρ σ x d α := by
  obtain ⟨a, b, ha, hab, hIoo⟩ :=
    exists_open_interval_isMultiobjectiveWolfeStep hF hL_bdd hx hd hρ hσ
  exact ⟨(a + b) / 2, by linarith, hIoo ((a + b) / 2) ⟨by linarith, by linarith⟩⟩

/-- Single-step well-definedness of the modified multiobjective BFGS iteration at any non-critical
point `x ∈ levelSet F x₀` with positive definite matrices `B j`: there exists a Wolfe step `α > 0`
(preferring the unit step `α = 1` whenever admissible) keeping `x + α • d(x)` inside
`levelSet F x₀`, ensuring strictly positive safeguarded curvature for every objective, and
preserving positive definiteness of all updated BFGS matrices. -/
theorem mbfgs_step_wellDefined {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {ρ σ ϑMin ϑMax ϑ : ℝ} {μ : Fin m → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀))
    (hx : x ∈ levelSet F x₀)
    (hnot : ¬ IsParetoCritical F x)
    (hB : ∀ j, (B j).PosDef)
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo ρ 1)
    (hϑMin : 0 < ϑMin)
    (hϑ : ϑ ∈ Set.Icc ϑMin ϑMax)
    (hμ : μ ∈ stdSimplexSet m) :
    ∃ α > 0,
      IsMultiobjectiveWolfeStep F ρ σ x (quasiNewtonDir F B x) α ∧
      (IsMultiobjectiveWolfeStep F ρ σ x (quasiNewtonDir F B x) 1 → α = 1) ∧
      x + α • quasiNewtonDir F B x ∈ levelSet F x₀ ∧
      (∀ j, 0 < ⟪mbfgsGamma F x (x + α • quasiNewtonDir F B x) μ ϑ j,
        (x + α • quasiNewtonDir F B x) - x⟫_ℝ) ∧
      (∀ j, (Optimization.bfgsUpdate (B j) ((x + α • quasiNewtonDir F B x) - x).ofLp
        (mbfgsGamma F x (x + α • quasiNewtonDir F B x) μ ϑ j).ofLp).PosDef) := by
  classical
  set d := quasiNewtonDir F B x
  obtain ⟨hd_ne, hd_lt_val, hval_lt_zero⟩ := not_isParetoCritical_quasiNewton_bounds hB hnot
  have hd_neg : maxDirDeriv F x d < 0 := hd_lt_val.trans hval_lt_zero
  obtain ⟨α₀, -, hα₀_wolfe⟩ := exists_isMultiobjectiveWolfeStep hF hL_bdd hx hd_neg hρ hσ
  let α : ℝ := if IsMultiobjectiveWolfeStep F ρ σ x d 1 then 1 else α₀
  have hwolfe : IsMultiobjectiveWolfeStep F ρ σ x d α := by
    by_cases h1 : IsMultiobjectiveWolfeStep F ρ σ x d 1
    · simp only [α, h1, ↓reduceIte]
    · simpa only [α, h1, ↓reduceIte] using hα₀_wolfe
  have hα_pos : 0 < α := (isMultiobjectiveWolfeStep_iff.mp hwolfe).1
  have hunit : IsMultiobjectiveWolfeStep F ρ σ x d 1 → α = 1 := fun h1 ↦ by
    simp only [α, h1, ↓reduceIte]
  have hx_next : x + α • d ∈ levelSet F x₀ := by
    rw [mem_levelSet_iff]
    intro j
    have harm := (isMultiobjectiveWolfeStep_iff.mp hwolfe).2.1 j
    have hdec : ρ * α * maxDirDeriv F x d < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hρ.1 hα_pos) hd_neg
    have hx_le : F x j ≤ F x₀ j := mem_levelSet_iff.mp hx j
    linarith
  have hs_ne : (x + α • d) - x ≠ 0 := by
    rw [add_sub_cancel_left]
    exact smul_ne_zero hα_pos.ne' hd_ne
  have hcurv : ∀ j, 0 < ⟪mbfgsGamma F x (x + α • d) μ ϑ j, (x + α • d) - x⟫_ℝ := fun j ↦
    inner_mbfgsGamma_pos hnot (sub_ne_zero.mp hs_ne) hμ hϑMin hϑ.1 j
  have hposDef : ∀ j, (Optimization.bfgsUpdate (B j) ((x + α • d) - x).ofLp
      (mbfgsGamma F x (x + α • d) μ ϑ j).ofLp).PosDef := fun j ↦ by
    have hs_ofLp : ((x + α • d) - x).ofLp ≠ 0 := fun h0 ↦ hs_ne (WithLp.ofLp_injective 2 h0)
    have hdot : 0 < (mbfgsGamma F x (x + α • d) μ ϑ j).ofLp ⬝ᵥ ((x + α • d) - x).ofLp := by
      rw [← inner_eq_ofLp_dotProduct]
      exact hcurv j
    exact Optimization.posDef_bfgsUpdate (hB j) hs_ofLp hdot
  exact ⟨α, hα_pos, hwolfe, hunit, hx_next, hcurv, hposDef⟩

private noncomputable def mbfgsNextTriple {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {ρ σ ϑMin ϑMax : ℝ}
    (hF : ContDiff ℝ 1 F) (hL_bdd : Bornology.IsBounded (levelSet F x₀))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2)) (hσ : σ ∈ Set.Ioo ρ 1)
    (hϑMin : 0 < ϑMin) {μ : Fin m → ℝ} (hμ : μ ∈ stdSimplexSet m)
    {ϑ : ℝ} (hϑ : ϑ ∈ Set.Icc ϑMin ϑMax)
    (x : EuclideanSpace ℝ (Fin n)) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) :
    ℝ × EuclideanSpace ℝ (Fin n) × (Fin m → Matrix (Fin n) (Fin n) ℝ) := by
  classical
  exact if h : x ∈ levelSet F x₀ ∧ ¬ IsParetoCritical F x ∧ (∀ j, (B j).PosDef) then
    let α := Classical.choose
      (mbfgs_step_wellDefined hF hL_bdd h.1 h.2.1 h.2.2 hρ hσ hϑMin hϑ hμ)
    let xNext := x + α • quasiNewtonDir F B x
    let BNext : Fin m → Matrix (Fin n) (Fin n) ℝ := fun j ↦
      Optimization.bfgsUpdate (B j) (xNext - x).ofLp (mbfgsGamma F x xNext μ ϑ j).ofLp
    (α, xNext, BNext)
  else
    (1, x, B)

/-- Well-definedness of the modified multiobjective BFGS algorithm: from any starting point `x₀`
with bounded sublevel set `levelSet F x₀`, positive definite initial matrices `B₀ j`, Wolfe
parameters `0 < ρ < 1 / 2` and `ρ < σ < 1`, simplex weights `μ k ∈ stdSimplexSet m`, and
regularization scalars `ϑ k ∈ [ϑMin, ϑMax]` with `0 < ϑMin ≤ ϑMax`, there exist iterate, matrix,
and step-size sequences `(x, B, α)` starting at `(x₀, B₀)` that either terminate at some finite
iteration `K` where `x K` is Pareto critical (satisfying all modified BFGS step relations for
`k < K`) or form an infinite execution `IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ`. -/
theorem mbfgs_algorithm_wellDefined {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    {B₀ : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {ρ σ ϑMin ϑMax : ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F x₀))
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hσ : σ ∈ Set.Ioo ρ 1)
    (hϑMin : 0 < ϑMin)
    (hϑMax : ϑMin ≤ ϑMax)
    (hB₀ : ∀ j, (B₀ j).PosDef)
    (hμ : ∀ k, μ k ∈ stdSimplexSet m)
    (hϑ : ∀ k, ϑ k ∈ Set.Icc ϑMin ϑMax) :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin n))
      (B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ)
      (α : ℕ → ℝ),
      x 0 = x₀ ∧ B 0 = B₀ ∧
      ((∃ K : ℕ, IsParetoCritical F (x K) ∧
          (∀ k < K, ¬ IsParetoCritical F (x k)) ∧
          (∀ k < K,
            IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k)) ∧
          (∀ k < K,
            IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
          (∀ k < K, x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k)) ∧
          (∀ k < K, ∀ j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
            (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp)) ∨
        IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) := by
  classical
  let st : ℕ → EuclideanSpace ℝ (Fin n) × (Fin m → Matrix (Fin n) (Fin n) ℝ) :=
    fun k ↦ Nat.rec (x₀, B₀)
      (fun i cur ↦ (mbfgsNextTriple hF hL_bdd hρ hσ hϑMin (hμ i) (hϑ i) cur.1 cur.2).2) k
  let x : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ (st k).1
  let B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ := fun k ↦ (st k).2
  let α : ℕ → ℝ := fun k ↦ (mbfgsNextTriple hF hL_bdd hρ hσ hϑMin (hμ k) (hϑ k) (x k) (B k)).1
  have hstep_active : ∀ k : ℕ,
      (hcond : x k ∈ levelSet F x₀ ∧ ¬ IsParetoCritical F (x k) ∧ ∀ j, (B k j).PosDef) →
      α k = Classical.choose
          (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
            hρ hσ hϑMin (hϑ k) (hμ k)) ∧
        x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k) ∧
        B (k + 1) = fun j ↦ Optimization.bfgsUpdate (B k j)
          ((x k + α k • quasiNewtonDir F (B k) (x k)) - x k).ofLp
          (mbfgsGamma F (x k) (x k + α k • quasiNewtonDir F (B k) (x k)) (μ k) (ϑ k) j).ofLp := by
    intro k hcond
    have hm : mbfgsNextTriple hF hL_bdd hρ hσ hϑMin (hμ k) (hϑ k) (x k) (B k) =
        (Classical.choose
          (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
            hρ hσ hϑMin (hϑ k) (hμ k)),
          x k + Classical.choose
            (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
              hρ hσ hϑMin (hϑ k) (hμ k)) • quasiNewtonDir F (B k) (x k),
          fun j ↦ Optimization.bfgsUpdate (B k j)
            ((x k + Classical.choose
              (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
                hρ hσ hϑMin (hϑ k) (hμ k)) • quasiNewtonDir F (B k) (x k)) - x k).ofLp
            (mbfgsGamma F (x k)
              (x k + Classical.choose
                (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
                  hρ hσ hϑMin (hϑ k) (hμ k)) • quasiNewtonDir F (B k) (x k))
              (μ k) (ϑ k) j).ofLp) := by
      dsimp only [mbfgsNextTriple]
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    have hα_eq : α k = Classical.choose
        (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2
          hρ hσ hϑMin (hϑ k) (hμ k)) :=
      congrArg Prod.fst hm
    have hnext : st (k + 1) =
        (x k + α k • quasiNewtonDir F (B k) (x k),
          fun j ↦ Optimization.bfgsUpdate (B k j)
            ((x k + α k • quasiNewtonDir F (B k) (x k)) - x k).ofLp
            (mbfgsGamma F (x k) (x k + α k • quasiNewtonDir F (B k) (x k))
              (μ k) (ϑ k) j).ofLp) := by
      change (mbfgsNextTriple hF hL_bdd hρ hσ hϑMin (hμ k) (hϑ k) (x k) (B k)).2 = _
      rw [hm, ← hα_eq]
    exact ⟨hα_eq, congrArg Prod.fst hnext, congrArg Prod.snd hnext⟩
  have hinv : ∀ K : ℕ, (∀ k < K, ¬ IsParetoCritical F (x k)) →
      x K ∈ levelSet F x₀ ∧ (∀ j, (B K j).PosDef) := by
    intro K
    induction K with
    | zero =>
      intro _
      exact ⟨mem_levelSet_self F x₀, hB₀⟩
    | succ k ih =>
      intro hnot_lt
      obtain ⟨hx_k, hB_k⟩ := ih fun i hi ↦ hnot_lt i (Nat.lt_succ_of_lt hi)
      have hcond : x k ∈ levelSet F x₀ ∧ ¬ IsParetoCritical F (x k) ∧ ∀ j, (B k j).PosDef :=
        ⟨hx_k, hnot_lt k (Nat.lt_succ_self k), hB_k⟩
      obtain ⟨hα_eq, hx_succ, hB_succ⟩ := hstep_active k hcond
      have hspec := Classical.choose_spec
        (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2 hρ hσ hϑMin (hϑ k) (hμ k))
      rw [hx_succ, hB_succ, hα_eq]
      exact ⟨hspec.2.2.2.1, hspec.2.2.2.2.2⟩
  have hstep_props : ∀ k : ℕ, (∀ i ≤ k, ¬ IsParetoCritical F (x i)) →
      IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k) ∧
      (IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
      x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k) ∧
      (∀ j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
        (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp) := by
    intro k hnot_le
    obtain ⟨hx_k, hB_k⟩ := hinv k fun i hi ↦ hnot_le i hi.le
    have hcond : x k ∈ levelSet F x₀ ∧ ¬ IsParetoCritical F (x k) ∧ ∀ j, (B k j).PosDef :=
      ⟨hx_k, hnot_le k le_rfl, hB_k⟩
    obtain ⟨hα_eq, hx_succ, hB_succ_fun⟩ := hstep_active k hcond
    have hspec := Classical.choose_spec
      (mbfgs_step_wellDefined hF hL_bdd hcond.1 hcond.2.1 hcond.2.2 hρ hσ hϑMin (hϑ k) (hμ k))
    refine ⟨hα_eq ▸ hspec.2.1, hα_eq ▸ hspec.2.2.1, hx_succ, fun j ↦ ?_⟩
    have hj := congrFun hB_succ_fun j
    simpa only [← hx_succ] using hj
  refine ⟨x, B, α, rfl, rfl, ?_⟩
  by_cases hterm : ∃ K : ℕ, IsParetoCritical F (x K)
  · left
    let K := Nat.find hterm
    have hK_crit : IsParetoCritical F (x K) := Nat.find_spec hterm
    have hK_min : ∀ k < K, ¬ IsParetoCritical F (x k) := fun k hk ↦ Nat.find_min hterm hk
    have hlt_props : ∀ k < K,
        IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) (α k) ∧
        (IsMultiobjectiveWolfeStep F ρ σ (x k) (quasiNewtonDir F (B k) (x k)) 1 → α k = 1) ∧
        x (k + 1) = x k + α k • quasiNewtonDir F (B k) (x k) ∧
        (∀ j, B (k + 1) j = Optimization.bfgsUpdate (B k j) (x (k + 1) - x k).ofLp
          (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp) :=
      fun k hk ↦ hstep_props k fun i hi ↦ hK_min i (lt_of_le_of_lt hi hk)
    exact ⟨K, hK_crit, hK_min, fun k hk ↦ (hlt_props k hk).1,
      fun k hk ↦ (hlt_props k hk).2.1, fun k hk ↦ (hlt_props k hk).2.2.1,
      fun k hk ↦ (hlt_props k hk).2.2.2⟩
  · right
    push Not at hterm
    have hall := fun k ↦ hstep_props k fun i _ ↦ hterm i
    rw [isMBFGSSequence_iff]
    exact ⟨hρ, hσ, hϑMin, hϑMax, hB₀, hterm, fun k ↦ (hall k).1,
      fun k ↦ (hall k).2.1, fun k ↦ (hall k).2.2.1, hμ, hϑ, fun k ↦ (hall k).2.2.2⟩

end WolfeAndWellDefinedness

/-! ### Multiobjective Zoutendijk condition -/

section Zoutendijk

/-- Multiobjective Zoutendijk summability condition along an infinite modified BFGS sequence:
if `F` is continuously differentiable, `levelSet F (x 0)` is bounded, and all coordinate gradients
of `F` are Lipschitz continuous on an open neighborhood `N` containing `levelSet F (x 0)`, then
`∑' k, maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) ^ 2 / ‖quasiNewtonDir F (B k) (x k)‖ ^ 2`
is summable. -/
theorem summable_maxDirDeriv_sq_div_norm_sq {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    Summable fun k ↦
      maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) ^ 2 /
        ‖quasiNewtonDir F (B k) (x k)‖ ^ 2 := by
  obtain ⟨N, -, hLN, L, -, hLipN⟩ := hLip
  let j₀ : Fin m := ⟨0, NeZero.pos m⟩
  obtain ⟨M, hM⟩ := exists_bddBelow_on_levelSet hF hL_bdd j₀
  have h1mσ : 0 < 1 - σ := sub_pos.mpr hseq.σ_mem.2
  have hρ_pos : 0 < ρ := hseq.ρ_mem.1
  have hcurv_bound : ∀ k : ℕ,
      (1 - σ) * (-maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k))) ≤
        L * α k * ‖quasiNewtonDir F (B k) (x k)‖ ^ 2 := fun k ↦ by
    set d := quasiNewtonDir F (B k) (x k)
    have hα_pos : 0 < α k := (isMultiobjectiveWolfeStep_iff.mp (hseq.wolfeStep k)).1
    have hcurv : σ * maxDirDeriv F (x k) d ≤ maxDirDeriv F (x (k + 1)) d := by
      have h := (isMultiobjectiveWolfeStep_iff.mp (hseq.wolfeStep k)).2.2
      rwa [← hseq.x_succ k] at h
    obtain ⟨jk, -, hjk_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin m ↦ ⟪gradient (fun y ↦ F y j) (x (k + 1)), d⟫_ℝ)
    rw [maxDirDeriv_apply F (x (k + 1)) d, hjk_eq] at hcurv
    have hxk_le : ⟪gradient (fun y ↦ F y jk) (x k), d⟫_ℝ ≤ maxDirDeriv F (x k) d :=
      inner_gradient_le_maxDirDeriv F (x k) d jk
    have hdiff_inner :
        (1 - σ) * (-maxDirDeriv F (x k) d) ≤
          ⟪gradient (fun y ↦ F y jk) (x (k + 1)) - gradient (fun y ↦ F y jk) (x k), d⟫_ℝ := by
      rw [inner_sub_left]
      linarith
    have hcs :
        ⟪gradient (fun y ↦ F y jk) (x (k + 1)) - gradient (fun y ↦ F y jk) (x k), d⟫_ℝ ≤
          ‖gradient (fun y ↦ F y jk) (x (k + 1)) - gradient (fun y ↦ F y jk) (x k)‖ * ‖d‖ :=
      real_inner_le_norm _ _
    have hlip_step :
        ‖gradient (fun y ↦ F y jk) (x (k + 1)) - gradient (fun y ↦ F y jk) (x k)‖ ≤
          L * (α k * ‖d‖) := by
      have h1 := hLipN jk (x (k + 1)) (hLN (hseq.mem_levelSet (k + 1)))
        (x k) (hLN (hseq.mem_levelSet k))
      rw [hseq.step_eq k, norm_smul, Real.norm_of_nonneg hα_pos.le] at h1
      exact h1
    have hmul := mul_le_mul_of_nonneg_right hlip_step (norm_nonneg d)
    have hring : L * (α k * ‖d‖) * ‖d‖ = L * α k * ‖d‖ ^ 2 := by ring
    exact hdiff_inner.trans (hcs.trans (hring ▸ hmul))
  have hL_pos : 0 < L := by
    have h0 := hcurv_bound 0
    have hD0_neg : maxDirDeriv F (x 0) (quasiNewtonDir F (B 0) (x 0)) < 0 :=
      hseq.maxDirDeriv_lt_zero 0
    have hlhs_pos : 0 < (1 - σ) * (-maxDirDeriv F (x 0) (quasiNewtonDir F (B 0) (x 0))) :=
      mul_pos h1mσ (neg_pos.mpr hD0_neg)
    have hα0_pos : 0 < α 0 := (isMultiobjectiveWolfeStep_iff.mp (hseq.wolfeStep 0)).1
    have hd0_pos : 0 < ‖quasiNewtonDir F (B 0) (x 0)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (hseq.dir_ne_zero 0))
    have hrhs_pos : 0 < L * (α 0 * ‖quasiNewtonDir F (B 0) (x 0)‖ ^ 2) := by
      linarith
    exact pos_of_mul_pos_left hrhs_pos (mul_pos hα0_pos hd0_pos).le
  let c : ℝ := ρ * (1 - σ) / L
  have hc_pos : 0 < c := div_pos (mul_pos hρ_pos h1mσ) hL_pos
  have hstep_dec : ∀ k : ℕ,
      c * (maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) ^ 2 /
        ‖quasiNewtonDir F (B k) (x k)‖ ^ 2) ≤
        F (x k) j₀ - F (x (k + 1)) j₀ := fun k ↦ by
    set d := quasiNewtonDir F (B k) (x k)
    set D := maxDirDeriv F (x k) d
    have hD_neg : D < 0 := hseq.maxDirDeriv_lt_zero k
    have hd_sq_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hseq.dir_ne_zero k))
    have harm := (isMultiobjectiveWolfeStep_iff.mp (hseq.wolfeStep k)).2.1 j₀
    rw [← hseq.x_succ k] at harm
    have hcb := hcurv_bound k
    have hα_ge : (1 - σ) * (-D) / (L * ‖d‖ ^ 2) ≤ α k := by
      rw [div_le_iff₀ (mul_pos hL_pos hd_sq_pos)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hα_ge (mul_pos hρ_pos (neg_pos.mpr hD_neg)).le
    have hlhs_eq : ρ * (-D) * ((1 - σ) * (-D) / (L * ‖d‖ ^ 2)) = c * (D ^ 2 / ‖d‖ ^ 2) := by
      dsimp only [c]
      field_simp [hL_pos.ne', hd_sq_pos.ne']
    rw [hlhs_eq] at hmul
    linarith
  refine summable_of_sum_range_le (c := (F (x 0) j₀ - M) / c)
    (fun k ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun K ↦ ?_
  rw [le_div_iff₀' hc_pos, Finset.mul_sum]
  calc ∑ k ∈ Finset.range K,
      c * (maxDirDeriv F (x k) (quasiNewtonDir F (B k) (x k)) ^ 2 /
        ‖quasiNewtonDir F (B k) (x k)‖ ^ 2)
      ≤ ∑ k ∈ Finset.range K, (F (x k) j₀ - F (x (k + 1)) j₀) :=
        Finset.sum_le_sum fun k _ ↦ hstep_dec k
    _ = F (x 0) j₀ - F (x K) j₀ := Finset.sum_range_sub' (fun k ↦ F (x k) j₀) K
    _ ≤ F (x 0) j₀ - M := by linarith [hM (x K) (hseq.mem_levelSet K)]

end Zoutendijk

/-! ### Byrd–Nocedal good-angle fraction along MBFGS sequences -/

section GoodAngleFraction

/-- Along an MBFGS sequence, the cosine of the angle between `s^k = x (k + 1) - x k` and
`B k j *ᵥ s^k` coincides with the cosine of the angle between `d^k = quasiNewtonDir F (B k) (x k)`
and `B k j *ᵥ d^k`. -/
theorem bfgsCosAngle_step_eq_dir {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ) (k : ℕ) (j : Fin m) :
    bfgsCosAngle (B k j) (x (k + 1) - x k).ofLp =
      bfgsCosAngle (B k j) (quasiNewtonDir F (B k) (x k)).ofLp := by
  have hstep : (x (k + 1) - x k).ofLp = α k • (quasiNewtonDir F (B k) (x k)).ofLp := by
    rw [hseq.step_eq k, WithLp.ofLp_smul]
  rw [hstep, bfgsCosAngle_smul_pos (isMultiobjectiveWolfeStep_iff.mp (hseq.wolfeStep k)).1]

/-- Simultaneous Byrd–Nocedal good-angle fraction bound for an MBFGS sequence: under uniform
positive lower curvature `C₁ > 0` and upper secant ratio `C₂ > 0` across all objectives `j` and
iterations `k`, for every `p ∈ (0, 1)` there exists `δ > 0` such that for every `k ≥ 1`, at least
`⌈p (k + 1)⌉` indices `ℓ ∈ {0, ..., k}` satisfy `δ ≤ bfgsCosAngle (B ℓ j) (x (ℓ + 1) - x ℓ).ofLp`
simultaneously for all `j : Fin m`. -/
theorem exists_good_bfgsCosAngle_fraction_of_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ} {C₁ C₂ p : ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂)
    (hCurv : ∀ j k,
      C₁ ≤ ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ /
        ‖x (k + 1) - x k‖ ^ 2)
    (hSec : ∀ j k,
      ‖mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j‖ ^ 2 /
        ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ ≤ C₂)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ δ > 0, ∀ k : ℕ, 1 ≤ k →
      Nat.ceil (p * ((k : ℝ) + 1)) ≤
        ((Finset.range (k + 1)).filter fun ℓ ↦
          ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (x (ℓ + 1) - x ℓ).ofLp).card := by
  have hs : ∀ k, (x (k + 1) - x k).ofLp ≠ 0 := fun k h0 ↦
    hseq.step_ne_zero k (WithLp.ofLp_injective 2 h0)
  have hCurv' : ∀ j k,
      C₁ ≤ ((mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp) /
        ((x (k + 1) - x k).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp) := fun j k ↦ by
    rw [← inner_eq_ofLp_dotProduct, ← norm_sq_eq_ofLp_dotProduct]
    exact hCurv j k
  have hSec' : ∀ j k,
      ((mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp ⬝ᵥ
        (mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp) /
        ((mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j).ofLp ⬝ᵥ (x (k + 1) - x k).ofLp) ≤ C₂ :=
    fun j k ↦ by
      rw [← norm_sq_eq_ofLp_dotProduct, ← inner_eq_ofLp_dotProduct]
      exact hSec j k
  obtain ⟨δ, hδ_pos, hδ_card⟩ :=
    exists_good_bfgsCosAngle_fraction hseq.posDef_B_zero hs hseq.B_succ hC₁ hC₂ hCurv' hSec' hp
  exact ⟨δ, hδ_pos, fun k _ ↦ hδ_card k⟩

end GoodAngleFraction

/-! ### Safeguarded curvature and secant-ratio bounds -/

section CurvatureAndSecantBounds

/-- Along an MBFGS sequence under continuous differentiability of `F`, boundedness of
`levelSet F (x 0)`, and Lipschitz continuity of the coordinate gradients on an open neighborhood of
`levelSet F (x 0)`, there exist constants `c₁ > 0` and `c₂ > 0` bounding the normalized curvature
from below by `c₁ * ‖steepestDescentDirAt F (x k)‖` and the secant ratio from above by
`c₂ / ‖steepestDescentDirAt F (x k)‖` for all `j` and `k`. -/
theorem exists_mbfgs_curvature_and_secant_bounds {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ j k,
      c₁ * ‖steepestDescentDirAt F (x k)‖ ≤
        ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ /
          ‖x (k + 1) - x k‖ ^ 2 ∧
      ‖mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j‖ ^ 2 /
        ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ ≤
          c₂ / ‖steepestDescentDirAt F (x k)‖ := by
  obtain ⟨N, -, hLN, L, hL_nn, hLipN⟩ := hLip
  have hK_compact : IsCompact (levelSet F (x 0)) := isCompact_levelSet hF hL_bdd
  have hex_grad_bdd : ∀ i : Fin m,
      ∃ Ci : ℝ, ∀ y ∈ levelSet F (x 0), ‖gradient (fun z ↦ F z i) y‖ ≤ Ci := fun i ↦
    hK_compact.exists_bound_of_continuousOn (continuous_gradient_coord hF i).continuousOn
  choose Ci hCi using hex_grad_bdd
  let cBar : ℝ := max (Finset.univ.sup' Finset.univ_nonempty Ci) 0 + 1
  have hcBar_pos : 0 < cBar := by positivity
  have hgrad_le_cBar : ∀ i : Fin m, ∀ y ∈ levelSet F (x 0),
      ‖gradient (fun z ↦ F z i) y‖ ≤ cBar := fun i y hy ↦ by
    have h1 : Ci i ≤ Finset.univ.sup' Finset.univ_nonempty Ci :=
      Finset.le_sup' Ci (Finset.mem_univ i)
    have h2 : Finset.univ.sup' Finset.univ_nonempty Ci ≤
        max (Finset.univ.sup' Finset.univ_nonempty Ci) 0 :=
      le_max_left _ _
    dsimp only [cBar]
    linarith [hCi i y hy]
  have hϑMax_pos : 0 < ϑMax := hseq.ϑMin_pos.trans_le hseq.ϑMin_le_ϑMax
  let Mγ : ℝ := 2 * L + ϑMax * cBar
  have hMγ_pos : 0 < Mγ := add_pos_of_nonneg_of_pos (mul_nonneg zero_le_two hL_nn)
    (mul_pos hϑMax_pos hcBar_pos)
  let c₁ : ℝ := ϑMin
  let c₂ : ℝ := Mγ ^ 2 / c₁
  refine ⟨c₁, hseq.ϑMin_pos, c₂, div_pos (sq_pos_of_pos hMγ_pos) hseq.ϑMin_pos, fun j k ↦ ?_⟩
  set s := x (k + 1) - x k
  set γ := mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr (hseq.step_ne_zero k)
  have hs_sq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hs_pos
  have hcurv_raw : c₁ * ‖steepestDescentDirAt F (x k)‖ * ‖s‖ ^ 2 ≤ ⟪γ, s⟫_ℝ :=
    hseq.inner_mbfgsGamma_ge k j
  have hpart1 : c₁ * ‖steepestDescentDirAt F (x k)‖ ≤ ⟪γ, s⟫_ℝ / ‖s‖ ^ 2 :=
    (le_div_iff₀ hs_sq_pos).mpr hcurv_raw
  refine ⟨hpart1, ?_⟩
  set yjk := gradient (fun z ↦ F z j) (x (k + 1)) - gradient (fun z ↦ F z j) (x k)
  have hy_le : ‖yjk‖ ≤ L * ‖s‖ :=
    hLipN j (x (k + 1)) (hLN (hseq.mem_levelSet (k + 1))) (x k) (hLN (hseq.mem_levelSet k))
  have heta_abs : |mbfgsEta F (x k) (x (k + 1)) j| ≤ L := by
    rw [mbfgsEta_apply, abs_div, abs_of_pos hs_sq_pos, div_le_iff₀ hs_sq_pos]
    calc |⟪yjk, s⟫_ℝ| ≤ ‖yjk‖ * ‖s‖ := abs_real_inner_le_norm yjk s
      _ ≤ (L * ‖s‖) * ‖s‖ := mul_le_mul_of_nonneg_right hy_le hs_pos.le
      _ = L * ‖s‖ ^ 2 := by ring
  have hmax_eta : max (-mbfgsEta F (x k) (x (k + 1)) j) 0 ≤ L :=
    max_le ((neg_le_abs _).trans heta_abs) hL_nn
  obtain ⟨hμ_nn, hμ_sum⟩ := mem_stdSimplexSet_iff.mp (hseq.μ_mem k)
  have hconv_grad : ‖∑ i, μ k i • gradient (fun z ↦ F z i) (x k)‖ ≤ cBar := by
    calc ‖∑ i, μ k i • gradient (fun z ↦ F z i) (x k)‖
        ≤ ∑ i, ‖μ k i • gradient (fun z ↦ F z i) (x k)‖ := norm_sum_le _ _
      _ = ∑ i, μ k i * ‖gradient (fun z ↦ F z i) (x k)‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hμ_nn i)]
      _ ≤ ∑ i, μ k i * cBar := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hgrad_le_cBar i (x k) (hseq.mem_levelSet k)) (hμ_nn i)
      _ = (∑ i, μ k i) * cBar := (Finset.sum_mul ..).symm
      _ = cBar := by rw [hμ_sum, one_mul]
  have hϑ_nn : 0 ≤ ϑ k := hseq.ϑMin_pos.le.trans (hseq.ϑ_mem k).1
  have hr_nn : 0 ≤ mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j := by
    rw [mbfgsRegParam_apply]
    exact add_nonneg (le_max_right _ _) (mul_nonneg hϑ_nn (norm_nonneg _))
  have hr_le : mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j ≤ L + ϑMax * cBar := by
    rw [mbfgsRegParam_apply]
    exact add_le_add hmax_eta
      (mul_le_mul (hseq.ϑ_mem k).2 hconv_grad (norm_nonneg _) hϑMax_pos.le)
  have hγ_norm : ‖γ‖ ≤ Mγ * ‖s‖ := by
    rw [show γ = yjk + mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j • s from
      mbfgsGamma_apply F (x k) (x (k + 1)) (μ k) (ϑ k) j]
    calc ‖yjk + mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j • s‖
        ≤ ‖yjk‖ + ‖mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j • s‖ := norm_add_le _ _
      _ = ‖yjk‖ + mbfgsRegParam F (x k) (x (k + 1)) (μ k) (ϑ k) j * ‖s‖ := by
          rw [norm_smul, Real.norm_of_nonneg hr_nn]
      _ ≤ L * ‖s‖ + (L + ϑMax * cBar) * ‖s‖ :=
          add_le_add hy_le (mul_le_mul_of_nonneg_right hr_le hs_pos.le)
      _ = Mγ * ‖s‖ := by dsimp only [Mγ]; ring
  have hγ_sq : ‖γ‖ ^ 2 ≤ Mγ ^ 2 * ‖s‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg γ) hγ_norm 2
    rwa [mul_pow] at hsq
  have hdsd_pos : 0 < ‖steepestDescentDirAt F (x k)‖ :=
    norm_pos_iff.mpr (not_isParetoCritical_steepestDescentDirAt_bounds
      (hseq.not_isParetoCritical k)).1
  have hinner_pos : 0 < ⟪γ, s⟫_ℝ := hseq.inner_mbfgsGamma_pos k j
  rw [div_le_div_iff₀ hinner_pos hdsd_pos]
  calc ‖γ‖ ^ 2 * ‖steepestDescentDirAt F (x k)‖
      ≤ (Mγ ^ 2 * ‖s‖ ^ 2) * ‖steepestDescentDirAt F (x k)‖ :=
        mul_le_mul_of_nonneg_right hγ_sq hdsd_pos.le
    _ = c₂ * (c₁ * ‖steepestDescentDirAt F (x k)‖ * ‖s‖ ^ 2) := by
        dsimp only [c₁, c₂]
        field_simp [hseq.ϑMin_pos.ne']
    _ ≤ c₂ * ⟪γ, s⟫_ℝ :=
        mul_le_mul_of_nonneg_left hcurv_raw (div_pos (sq_pos_of_pos hMγ_pos) hseq.ϑMin_pos).le

end CurvatureAndSecantBounds

/-! ### Global convergence without convexity and full convergence under strict convexity -/

section GlobalConvergence

/-- Along an MBFGS sequence with continuously differentiable `F` and bounded initial sublevel set
`levelSet F (x 0)`, the steepest-descent residual norms `k ↦ ‖steepestDescentDirAt F (x k)‖` are
bounded above along `Filter.atTop`. -/
theorem isBoundedUnder_le_norm_steepestDescentDirAt {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0))) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun k : ℕ ↦ ‖steepestDescentDirAt F (x k)‖) := by
  obtain ⟨C, hC⟩ := (isCompact_levelSet hF hL_bdd).exists_bound_of_continuousOn
    (continuous_steepestDescentDirAt hF).continuousOn
  exact ⟨C, Filter.eventually_map.mpr
    (Filter.Eventually.of_forall fun k ↦ hC (x k) (hseq.mem_levelSet k))⟩

/-- For any objective `F` and sequence `x`, the steepest-descent residual norms
`k ↦ ‖steepestDescentDirAt F (x k)‖` are bounded below (by `0`) along `Filter.atTop`. -/
theorem isBoundedUnder_ge_norm_steepestDescentDirAt {n m : ℕ} [NeZero m]
    (F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun k : ℕ ↦ ‖steepestDescentDirAt F (x k)‖) :=
  ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)⟩

private lemma per_step_rayleigh_descent_lower_bound {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) {ℓ : ℕ}
    (hε_le : ε ≤ ‖steepestDescentDirAt F (x ℓ)‖)
    (hcos : ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (x (ℓ + 1) - x ℓ).ofLp) :
    (δ * ε / 2) ^ 2 ≤
      maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ)) ^ 2 /
        ‖quasiNewtonDir F (B ℓ) (x ℓ)‖ ^ 2 := by
  set d := quasiNewtonDir F (B ℓ) (x ℓ)
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (hseq.dir_ne_zero ℓ)
  obtain ⟨lam, hKKT⟩ := exists_isQuasiNewtonKKTMultiplier F (x ℓ) (hseq.posDef_B ℓ)
  obtain ⟨hlam_mem, hstat, -⟩ := isQuasiNewtonKKTMultiplier_iff.mp hKKT
  obtain ⟨hlam_nn, -⟩ := mem_stdSimplexSet_iff.mp hlam_mem
  have hcos_d : ∀ j,
      δ * (‖d‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖) ≤ d.ofLp ⬝ᵥ (B ℓ j *ᵥ d.ofLp) := fun j ↦ by
    have hc := hcos j
    rw [bfgsCosAngle_step_eq_dir hseq ℓ j, bfgsCosAngle_eq_euclidean, WithLp.toLp_ofLp] at hc
    by_cases hBd : WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp) = 0
    · have h0 : B ℓ j *ᵥ d.ofLp = 0 := (WithLp.toLp_eq_zero 2).mp hBd
      simp [h0]
    · have hden_pos : 0 < ‖d‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ :=
        mul_pos hd_pos (norm_pos_iff.mpr hBd)
      have hmul := (le_div_iff₀ hden_pos).mp hc
      rwa [inner_eq_ofLp_dotProduct, WithLp.ofLp_toLp] at hmul
  have hquad_sum :
      d.ofLp ⬝ᵥ ((∑ j, lam j • B ℓ j) *ᵥ d.ofLp) =
        ∑ j, lam j * (d.ofLp ⬝ᵥ (B ℓ j *ᵥ d.ofLp)) := by
    rw [sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hval_ge :
      (δ / 2) * ‖d‖ * (∑ j, lam j * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖) ≤
        -quasiNewtonVal F (B ℓ) (x ℓ) := by
    rw [quasiNewtonVal_eq_neg_half_quad hKKT, hquad_sum]
    have hsum_le :
        ∑ j, lam j * (δ * (‖d‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖)) ≤
          ∑ j, lam j * (d.ofLp ⬝ᵥ (B ℓ j *ᵥ d.ofLp)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hcos_d j) (hlam_nn j)
    have hpull :
        ∑ j, lam j * (δ * (‖d‖ * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖)) =
          δ * ‖d‖ * ∑ j, lam j * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  have hstat_lp :
      ∑ j, lam j • WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp) =
        -(∑ j, lam j • gradient (fun y ↦ F y j) (x ℓ)) := by
    apply WithLp.ofLp_injective 2
    have hlhs : (∑ j, lam j • WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)).ofLp =
        (∑ j, lam j • B ℓ j) *ᵥ d.ofLp := by
      rw [sum_mulVec, WithLp.ofLp_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    have hrhs : (-(∑ j, lam j • gradient (fun y ↦ F y j) (x ℓ))).ofLp =
        -(∑ j, lam j • (gradient (fun y ↦ F y j) (x ℓ)).ofLp) := by
      rw [WithLp.ofLp_neg, WithLp.ofLp_sum]
      rfl
    rw [hlhs, hrhs]
    exact hstat
  have hsum_norm_ge : ε ≤ ∑ j, lam j * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ := by
    calc ε ≤ ‖steepestDescentDirAt F (x ℓ)‖ := hε_le
      _ ≤ ‖∑ j, lam j • gradient (fun y ↦ F y j) (x ℓ)‖ :=
          norm_steepestDescentDirAt_le_norm_sum_smul F (x ℓ) hlam_mem
      _ = ‖-(∑ j, lam j • gradient (fun y ↦ F y j) (x ℓ))‖ := (norm_neg _).symm
      _ = ‖∑ j, lam j • WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ := by rw [hstat_lp]
      _ ≤ ∑ j, ‖lam j • WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ := norm_sum_le _ _
      _ = ∑ j, lam j * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [norm_smul, Real.norm_of_nonneg (hlam_nn j)]
  have hD_lt_val := (not_isParetoCritical_quasiNewton_bounds
    (hseq.posDef_B ℓ) (hseq.not_isParetoCritical ℓ)).2.1
  have hnegD_ge : (δ * ε / 2) * ‖d‖ ≤ -maxDirDeriv F (x ℓ) d := by
    have h1 : (δ / 2) * ‖d‖ * ε ≤
        (δ / 2) * ‖d‖ * (∑ j, lam j * ‖WithLp.toLp 2 (B ℓ j *ᵥ d.ofLp)‖) :=
      mul_le_mul_of_nonneg_left hsum_norm_ge (by positivity)
    linarith
  have hquot_ge : δ * ε / 2 ≤ (-maxDirDeriv F (x ℓ) d) / ‖d‖ :=
    (le_div_iff₀ hd_pos).mpr hnegD_ge
  calc (δ * ε / 2) ^ 2 ≤ ((-maxDirDeriv F (x ℓ) d) / ‖d‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hquot_ge 2
    _ = maxDirDeriv F (x ℓ) d ^ 2 / ‖d‖ ^ 2 := by rw [div_pow, neg_sq]

/-- Global `liminf` convergence of the modified multiobjective BFGS algorithm without convexity:
if `F` is continuously differentiable, `levelSet F (x 0)` is bounded, and all coordinate gradients
of `F` are Lipschitz continuous on an open neighborhood of `levelSet F (x 0)`, then
`Filter.liminf (fun k ↦ ‖steepestDescentDirAt F (x k)‖) Filter.atTop = 0`. -/
theorem liminf_norm_steepestDescentDirAt_eq_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    Filter.liminf (fun k ↦ ‖steepestDescentDirAt F (x k)‖) Filter.atTop = 0 := by
  let u : ℕ → ℝ := fun k ↦ ‖steepestDescentDirAt F (x k)‖
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u :=
    isBoundedUnder_le_norm_steepestDescentDirAt hseq hF hL_bdd
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop u :=
    isBoundedUnder_ge_norm_steepestDescentDirAt F x
  have hliminf_nonneg : 0 ≤ Filter.liminf u Filter.atTop :=
    le_liminf_of_le hbdd_le.isCoboundedUnder_ge
      (Filter.Eventually.of_forall fun k ↦ norm_nonneg _)
  by_contra hne
  have hliminf_pos : 0 < Filter.liminf u Filter.atTop :=
    lt_of_le_of_ne hliminf_nonneg (Ne.symm hne)
  let ε₀ : ℝ := Filter.liminf u Filter.atTop / 2
  have hε₀_pos : 0 < ε₀ := half_pos hliminf_pos
  have hev : ∀ᶠ k in Filter.atTop, ε₀ < u k :=
    eventually_lt_of_lt_liminf (half_lt_self hliminf_pos) hbdd_ge
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
  have hu_pos : ∀ k, 0 < u k := fun k ↦
    norm_pos_iff.mpr (not_isParetoCritical_steepestDescentDirAt_bounds
      (hseq.not_isParetoCritical k)).1
  have hex_unif : ∃ ε > 0, ∀ k, ε ≤ u k := by
    rcases Nat.eq_zero_or_pos K₀ with rfl | hK₀_pos
    · exact ⟨ε₀, hε₀_pos, fun k ↦ (hK₀ k (Nat.zero_le k)).le⟩
    · have hne_range : (Finset.range K₀).Nonempty := Finset.nonempty_range_iff.mpr hK₀_pos.ne'
      let εMin := min ε₀ ((Finset.range K₀).inf' hne_range u)
      have hεMin_pos : 0 < εMin := lt_min hε₀_pos
        ((Finset.lt_inf'_iff hne_range).mpr fun k _ ↦ hu_pos k)
      refine ⟨εMin, hεMin_pos, fun k ↦ ?_⟩
      by_cases hk : k < K₀
      · exact (min_le_right _ _).trans (Finset.inf'_le u (Finset.mem_range.mpr hk))
      · exact (min_le_left _ _).trans (hK₀ k (le_of_not_gt hk)).le
  obtain ⟨ε, hε_pos, hε_le⟩ := hex_unif
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hc_bounds⟩ :=
    exists_mbfgs_curvature_and_secant_bounds hseq hF hL_bdd hLip
  have hCurv : ∀ j k,
      c₁ * ε ≤ ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ /
        ‖x (k + 1) - x k‖ ^ 2 := fun j k ↦
    (mul_le_mul_of_nonneg_left (hε_le k) hc₁_pos.le).trans (hc_bounds j k).1
  have hSec : ∀ j k,
      ‖mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j‖ ^ 2 /
        ⟪mbfgsGamma F (x k) (x (k + 1)) (μ k) (ϑ k) j, x (k + 1) - x k⟫_ℝ ≤ c₂ / ε :=
    fun j k ↦ (hc_bounds j k).2.trans (div_le_div_of_nonneg_left hc₂_pos.le hε_pos (hε_le k))
  obtain ⟨δ, hδ_pos, hgood⟩ := exists_good_bfgsCosAngle_fraction_of_isMBFGSSequence hseq
    (mul_pos hc₁_pos hε_pos) (div_pos hc₂_pos hε_pos) hCurv hSec
    (p := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hZout := summable_maxDirDeriv_sq_div_norm_sq hseq hF hL_bdd hLip
  let q : ℕ → ℝ := fun ℓ ↦
    maxDirDeriv F (x ℓ) (quasiNewtonDir F (B ℓ) (x ℓ)) ^ 2 /
      ‖quasiNewtonDir F (B ℓ) (x ℓ)‖ ^ 2
  have hq_nn : ∀ ℓ, 0 ≤ q ℓ := fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
  let S : ℝ := ∑' ℓ, q ℓ
  let c₀ : ℝ := (δ * ε / 2) ^ 2
  have hc₀_pos : 0 < c₀ := sq_pos_of_pos (by positivity)
  have hlin_bdd : ∀ k : ℕ, 1 ≤ k → ((k : ℝ) + 1) / 2 * c₀ ≤ S := fun k hk ↦ by
    let G := (Finset.range (k + 1)).filter fun ℓ ↦
      ∀ j, δ ≤ bfgsCosAngle (B ℓ j) (x (ℓ + 1) - x ℓ).ofLp
    have hcard_ge : ((k : ℝ) + 1) / 2 ≤ (G.card : ℝ) := by
      have hceil : (Nat.ceil ((1 / 2 : ℝ) * ((k : ℝ) + 1)) : ℝ) ≤ (G.card : ℝ) := by
        exact_mod_cast hgood k hk
      linarith [Nat.le_ceil ((1 / 2 : ℝ) * ((k : ℝ) + 1))]
    calc ((k : ℝ) + 1) / 2 * c₀
        ≤ (G.card : ℝ) * c₀ := mul_le_mul_of_nonneg_right hcard_ge hc₀_pos.le
      _ = ∑ _ℓ ∈ G, c₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ ℓ ∈ G, q ℓ := Finset.sum_le_sum fun ℓ hℓ ↦
          per_step_rayleigh_descent_lower_bound hseq hδ_pos hε_pos (hε_le ℓ)
            (Finset.mem_filter.mp hℓ).2
      _ ≤ ∑ ℓ ∈ Finset.range (k + 1), q ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun ℓ _ _ ↦ hq_nn ℓ)
      _ ≤ S := hZout.sum_le_tsum (Finset.range (k + 1)) fun ℓ _ ↦ hq_nn ℓ
  let kBig : ℕ := max 1 (Nat.ceil (2 * max S 0 / c₀) + 1)
  have hkBig_ge1 : 1 ≤ kBig := le_max_left _ _
  have hkBig_gt : 2 * max S 0 / c₀ < (kBig : ℝ) := by
    have h1 : Nat.ceil (2 * max S 0 / c₀) + 1 ≤ kBig := le_max_right _ _
    have h2 : (Nat.ceil (2 * max S 0 / c₀) : ℝ) + 1 ≤ (kBig : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * max S 0 / c₀)]
  have hgt_S : max S 0 < ((kBig : ℝ) + 1) / 2 * c₀ := by
    have hmul := (div_lt_iff₀ hc₀_pos).mp hkBig_gt
    linarith [hc₀_pos]
  linarith [hlin_bdd kBig hkBig_ge1, le_max_left S 0]

private lemma exists_strictMono_tendsto_zero_of_liminf_eq_zero {u : ℕ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k)
    (hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u)
    (hliminf : Filter.liminf u Filter.atTop = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (u ∘ φ) Filter.atTop (nhds 0) := by
  classical
  have hex : ∀ m N : ℕ, ∃ k ≥ N, u k < 1 / ((m : ℝ) + 1) := fun m N ↦ by
    have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hfreq := frequently_lt_of_liminf_lt hcobdd (hliminf ▸ hpos)
    exact Filter.frequently_atTop.mp hfreq N
  let φ : ℕ → ℕ := fun m ↦ Nat.recOn m (Classical.choose (hex 0 0))
    fun m' prev ↦ Classical.choose (hex (m' + 1) (prev + 1))
  have hφ_succ : ∀ m, φ m < φ (m + 1) := fun m ↦
    Classical.choose_spec (hex (m + 1) (φ m + 1)) |>.1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_succ
  have hφ_ub : ∀ m, u (φ m) ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hex 0 0)).2.le
    | succ m' => exact (Classical.choose_spec (hex (m' + 1) (φ m' + 1))).2.le
  have htend : Filter.Tendsto (u ∘ φ) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun m ↦ hu_nn (φ m)) hφ_ub
  exact ⟨φ, hφ_mono, htend⟩

/-- Subsequential global convergence of the modified multiobjective BFGS algorithm without
convexity: under continuous differentiability of `F`, boundedness of `levelSet F (x 0)`, and
Lipschitz continuity of the coordinate gradients on an open neighborhood of `levelSet F (x 0)`,
there exist `xStar ∈ levelSet F (x 0)` and a strictly increasing index map `φ : ℕ → ℕ` such that
`x ∘ φ` converges to `xStar` and `xStar` is Pareto critical for `F`. -/
theorem exists_subseq_tendsto_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    ∃ xStar ∈ levelSet F (x 0), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds xStar) ∧
        IsParetoCritical F xStar := by
  have hliminf := liminf_norm_steepestDescentDirAt_eq_zero hseq hF hL_bdd hLip
  have hbdd_le := isBoundedUnder_le_norm_steepestDescentDirAt hseq hF hL_bdd
  obtain ⟨φ₁, hφ₁_mono, hφ₁_zero⟩ := exists_strictMono_tendsto_zero_of_liminf_eq_zero
    (fun _ ↦ norm_nonneg _) hbdd_le.isCoboundedUnder_ge hliminf
  obtain ⟨xStar, hxStar_mem, φ₂, hφ₂_mono, hx_lim⟩ :=
    (isCompact_levelSet hF hL_bdd).tendsto_subseq (x := x ∘ φ₁) fun m ↦ hseq.mem_levelSet (φ₁ m)
  let φ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hu_lim_zero :
      Filter.Tendsto (fun k ↦ ‖steepestDescentDirAt F (x (φ k))‖) Filter.atTop (nhds 0) :=
    hφ₁_zero.comp hφ₂_mono.tendsto_atTop
  have hu_lim_star :
      Filter.Tendsto (fun k ↦ ‖steepestDescentDirAt F (x (φ k))‖) Filter.atTop
        (nhds ‖steepestDescentDirAt F xStar‖) :=
    ((continuous_steepestDescentDirAt hF).norm.tendsto xStar).comp hx_lim
  have hnorm_zero : ‖steepestDescentDirAt F xStar‖ = 0 :=
    tendsto_nhds_unique hu_lim_star hu_lim_zero
  exact ⟨xStar, hxStar_mem, φ, hφ_mono, hx_lim,
    isParetoCritical_iff_steepestDescentDirAt_eq_zero.mpr (norm_eq_zero.mp hnorm_zero)⟩

/-- Cluster-point global convergence of the modified multiobjective BFGS algorithm without
convexity: under continuous differentiability of `F`, boundedness of `levelSet F (x 0)`, and
Lipschitz continuity of the coordinate gradients on an open neighborhood of `levelSet F (x 0)`,
`x` admits a cluster point `xStar ∈ levelSet F (x 0)` that is Pareto critical for `F`. -/
theorem exists_clusterPt_isParetoCritical {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    ∃ xStar ∈ levelSet F (x 0), MapClusterPt xStar Filter.atTop x ∧ IsParetoCritical F xStar := by
  obtain ⟨xStar, hxStar_mem, φ, hφ_mono, hx_lim, hcrit⟩ :=
    exists_subseq_tendsto_isParetoCritical hseq hF hL_bdd hLip
  exact ⟨xStar, hxStar_mem, hx_lim.mapClusterPt.of_comp hφ_mono.tendsto_atTop, hcrit⟩

/-- Combined nonconvex global convergence theorem for the modified multiobjective BFGS algorithm:
`Filter.liminf (fun k ↦ ‖steepestDescentDirAt F (x k)‖) Filter.atTop = 0` and the iterate sequence
`x` possesses a Pareto critical cluster point in `levelSet F (x 0)`. -/
theorem global_convergence_isMBFGSSequence {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖) :
    Filter.liminf (fun k ↦ ‖steepestDescentDirAt F (x k)‖) Filter.atTop = 0 ∧
      (∃ xStar ∈ levelSet F (x 0),
        MapClusterPt xStar Filter.atTop x ∧ IsParetoCritical F xStar) :=
  ⟨liminf_norm_steepestDescentDirAt_eq_zero hseq hF hL_bdd hLip,
    exists_clusterPt_isParetoCritical hseq hF hL_bdd hLip⟩

/-- Full-sequence convergence of the modified multiobjective BFGS algorithm under componentwise
strict convexity: if `F` is continuously differentiable, `levelSet F (x 0)` is bounded, all
coordinate gradients of `F` are Lipschitz continuous on an open neighborhood of `levelSet F (x 0)`,
and every component `y ↦ F y j` is strictly convex on `Set.univ`, then the entire iterate sequence
`x` converges to a globally Pareto-efficient point `xStar`. -/
theorem exists_isEfficient_and_tendsto_of_strictConvexOn {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {ρ σ ϑMin ϑMax : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {B : ℕ → Fin m → Matrix (Fin n) (Fin n) ℝ}
    {α : ℕ → ℝ} {μ : ℕ → Fin m → ℝ} {ϑ : ℕ → ℝ}
    (hseq : IsMBFGSSequence F ρ σ ϑMin ϑMax x B α μ ϑ)
    (hF : ContDiff ℝ 1 F)
    (hL_bdd : Bornology.IsBounded (levelSet F (x 0)))
    (hLip : ∃ N, IsOpen N ∧ levelSet F (x 0) ⊆ N ∧
      ∃ L ≥ 0, ∀ j, ∀ u ∈ N, ∀ v ∈ N,
        ‖gradient (fun y ↦ F y j) u - gradient (fun y ↦ F y j) v‖ ≤ L * ‖u - v‖)
    (hStrict : ∀ j, StrictConvexOn ℝ Set.univ (fun y ↦ F y j)) :
    ∃ xStar, IsEfficient Set.univ F xStar ∧ Filter.Tendsto x Filter.atTop (nhds xStar) := by
  classical
  obtain ⟨xStar, -, φ, hφ_mono, hφ_lim, hcrit⟩ :=
    exists_subseq_tendsto_isParetoCritical hseq hF hL_bdd hLip
  have heff : IsEfficient Set.univ F xStar :=
    isEfficient_univ_of_strictConvex_of_isParetoCritical
      (fun j ↦ differentiable_coord hF j xStar) hStrict hcrit
  refine ⟨xStar, heff, ?_⟩
  by_contra hnot_tend
  rw [Metric.tendsto_atTop] at hnot_tend
  push Not at hnot_tend
  obtain ⟨ε, hε_pos, hex_far⟩ := hnot_tend
  let ψ₀ : ℕ → ℕ := fun m ↦ Nat.recOn m (Classical.choose (hex_far 0))
    fun _ prev ↦ Classical.choose (hex_far (prev + 1))
  have hψ₀_mono : StrictMono ψ₀ := strictMono_nat_of_lt_succ fun m ↦
    (Classical.choose_spec (hex_far (ψ₀ m + 1))).1
  have hψ₀_far : ∀ m, ε ≤ dist (x (ψ₀ m)) xStar := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hex_far 0)).2
    | succ m' => exact (Classical.choose_spec (hex_far (ψ₀ m' + 1))).2
  obtain ⟨xBar, -, ψ₁, hψ₁_mono, hxBar_lim⟩ :=
    (isCompact_levelSet hF hL_bdd).tendsto_subseq (x := x ∘ ψ₀) fun m ↦ hseq.mem_levelSet (ψ₀ m)
  let ψ := ψ₀ ∘ ψ₁
  have hψ_mono : StrictMono ψ := hψ₀_mono.comp hψ₁_mono
  have hdist_lim : Filter.Tendsto (fun m ↦ dist (x (ψ m)) xStar) Filter.atTop
      (nhds (dist xBar xStar)) :=
    (hxBar_lim.dist tendsto_const_nhds)
  have hdist_ge : ε ≤ dist xBar xStar :=
    ge_of_tendsto' hdist_lim fun m ↦ hψ₀_far (ψ₁ m)
  have hxBar_ne : xBar ≠ xStar := fun h ↦ by
    rw [h, dist_self] at hdist_ge
    linarith
  have hF_ne : F xBar ≠ F xStar := by
    intro hFeq
    let mid : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • xStar + (1 / 2 : ℝ) • xBar
    have hdom : StronglyDominates (F mid) (F xStar) := by
      rw [stronglyDominates_iff]
      intro j
      have hsc := (hStrict j).2 (Set.mem_univ xStar) (Set.mem_univ xBar) hxBar_ne.symm
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
      have hj_eq : F xBar j = F xStar j := congrFun hFeq j
      dsimp only [mid]
      dsimp only [smul_eq_mul] at hsc
      linarith
    exact heff.not_lt (Set.mem_univ mid) hdom.lt
  have hex_jStar : ∃ jStar : Fin m, F xStar jStar < F xBar jStar := by
    by_contra hall
    push Not at hall
    exact heff.not_lt (Set.mem_univ xBar) (lt_of_le_of_ne hall hF_ne)
  obtain ⟨jStar, hjStar_lt⟩ := hex_jStar
  let gap : ℝ := (F xBar jStar - F xStar jStar) / 2
  have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hjStar_lt)
  have hF_cont : Continuous (fun y ↦ F y jStar) := continuous_coord hF jStar
  have hev_φ : ∀ᶠ m in Filter.atTop, F (x (φ m)) jStar < F xStar jStar + gap :=
    (hF_cont.tendsto xStar |>.comp hφ_lim).eventually
      (Iio_mem_nhds (by linarith : F xStar jStar < F xStar jStar + gap))
  have hev_ψ : ∀ᶠ m in Filter.atTop, F xBar jStar - gap < F (x (ψ m)) jStar :=
    (hF_cont.tendsto xBar |>.comp hxBar_lim).eventually
      (Ioi_mem_nhds (by linarith : F xBar jStar - gap < F xBar jStar))
  obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp hev_φ
  obtain ⟨M₂, hM₂⟩ := Filter.eventually_atTop.mp hev_ψ
  let m₂ : ℕ := max M₂ (φ M₁ + 1)
  have hk_lt : φ M₁ < ψ m₂ :=
    lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_right _ _)) (hψ_mono.id_le m₂)
  have h1 : F (x (φ M₁)) jStar < F xStar jStar + gap := hM₁ M₁ le_rfl
  have h2 : F xBar jStar - gap < F (x (ψ m₂)) jStar := hM₂ m₂ (le_max_left _ _)
  have hanti : F (x (ψ m₂)) jStar < F (x (φ M₁)) jStar :=
    hseq.obj_strictAnti jStar hk_lt
  dsimp only [gap] at h1 h2
  linarith

end GlobalConvergence

end Papers.arxiv_2307_08429
