/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andersen Ang, Hans De Sterck, Stephen
   Vavasis, "MGProx: A Nonsmooth Multigrid Proximal Gradient Method with Adaptive Restriction
   for Strongly Convex Optimization", arXiv:2302.04077, https://arxiv.org/abs/2302.04077, DOI:
   https://doi.org/10.1137/23m1552140. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04077.CoarseDescent

import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Strong

/-!
# Sublinear $\mathcal{O}(1 / k)$ Convergence of Two-Level MGProx

Global $\mathcal{O}(1 / k)$ functional suboptimality convergence theory and executable two-level
iteration of `MGProx` from Ang, De Sterck, and Vavasis (`arXiv:2302.04077`, Section 2.5.5 and
Appendix A) in full Hilbert-space generality. We establish iterate domain invariance and objective
monotonicity, the three-point sufficient descent inequality, the quadratic underestimator bound,
Hahn–Banach sublevel-set boundedness and division-free residual error bounds, the Karimi–Vavasis
quadratic-decrease sequence rate, the global $\mathcal{O}(1 / (k + 1))$ sublinear convergence rate,
and the executable two-level `MGProx` iteration with fixed-point preservation and a `Fin 2 → Fin 1`
nonsmooth $\ell_1$ witness.

## Main declarations

* `IsMGProxIterSeq.psi_x_ne_top`, `IsMGProxIterSeq.psi_y_ne_top`,
  `IsMGProxIterSeq.compositeObj_antitone`,
  `IsMGProxIterSeq.compositeObj_x_le_init`,
  `IsMGProxIterSeq.compositeObj_y_le_init`,
  `IsMGProxIterSeq.compositeObj_succ_sub_le_half_mul_norm_sq_sub`,
  `IsMGProxIterSeq.norm_y_sub_le_norm_x_sub`,
  `IsMGProxIterSeq.quadOverestimator_le_compositeObj_sub_succ`,
  `IsMGProxIterSeq.half_mul_norm_sub_sq_le_compositeObj_sub_succ`.
* `mgproxSublevelSet`, `mgproxSublevelDiam`,
  `isBounded_mgproxSublevelSet`,
  `IsMGProxIterSeq.norm_x_sub_le_mgproxSublevelDiam`,
  `IsMGProxIterSeq.norm_y_sub_le_mgproxSublevelDiam`,
  `IsMGProxIterSeq.compositeObj_succ_sub_le_diam_mul_norm_sub`,
  `IsMGProxIterSeq.compositeObj_succ_eq_of_x_eq_y`.
* `mgproxSeq_sub_le_four_mul_div_succ`, `mgproxSeq_sub_le_four_mul_div`,
  `IsMGProxIterSeq.compositeObj_sub_le_max_div_succ`,
  `IsMGProxIterSeq.compositeObj_sub_le_max_div`,
  `IsMGProxIterSeq.add_sub_le_max_div_succ`.
* `mgproxTwoLevelCoarseStep`, `mgproxTwoLevelStepExec`,
  `mgproxTwoLevelIter`, `isMGProxIterSeq_mgproxTwoLevelIter`,
  `mgproxTwoLevelStepExec_eq_self_of_isMinOn`,
  `mgproxTwoLevelIter_eq_self_of_isMinOn`,
  `compositeObj_mgproxTwoLevelIter_sub_le_max_div_succ`,
  `mgproxTwoLevelIter_fin2_to_fin1_sublinear_witness`.

## Source correspondence

Read against `arXiv:2302.04077`:

* `2mgprox.tex` (`\label{lemma:mgprox_suff_descent}`,
  lines 828–1061) and `appendix_MGProx.tex` (lines 1–233):
  `IsMGProxIterSeq.compositeObj_succ_sub_le_half_mul_norm_sq_sub`,
  `IsMGProxIterSeq.norm_y_sub_le_norm_x_sub`,
  `IsMGProxIterSeq.quadOverestimator_le_compositeObj_sub_succ`,
  `IsMGProxIterSeq.half_mul_norm_sub_sq_le_compositeObj_sub_succ`.
* `2mgprox.tex` (`\label{lemma:diamSubLvSet}`, lines 342–375, 731–744, 778–813,
  1069–1183): `mgproxSublevelSet`, `mgproxSublevelDiam`,
  `isBounded_mgproxSublevelSet`, `mgproxSeq_sub_le_four_mul_div_succ`,
  `mgproxSeq_sub_le_four_mul_div`,
  `IsMGProxIterSeq.compositeObj_sub_le_max_div_succ`,
  `IsMGProxIterSeq.compositeObj_sub_le_max_div`,
  `IsMGProxIterSeq.add_sub_le_max_div_succ`, `mgproxTwoLevelStepExec`,
  `mgproxTwoLevelIter`,
  `compositeObj_mgproxTwoLevelIter_sub_le_max_div_succ`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2302_04077

/-! ### 1. Trajectory domain invariance, monotonicity, and three-point descent -/

section TrajectoryAndDescent
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {L₀ : ℝ} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}

private lemma compositeObj_x_succ_le_y (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (k : ℕ) : TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤ TauCeti.compositeObj f₀ ψ₀ (y₀ k) := by
  have hpost : TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) ≤
      TauCeti.compositeObj f₀ ψ₀ (z₀ k) - L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 :=
    hseq.x_succ_eq_proxGradStep k ▸ compositeObj_proxGradStep_le_sub_norm_sub_sq hψ₀ hlsc hconv
      hf₀_lip hL₀ hγ₀ (hseq.psi_z_ne_top k)
  have hnonneg : 0 ≤ L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 := by positivity
  linarith [hseq.compositeObj_z_le_y k]

namespace IsMGProxIterSeq

/-- Every fine iterate `x₀ k` stays in `{x | ψ₀ x ≠ ⊤}` when `ψ₀ (x₀ 0) ≠ ⊤` and `0 < γ₀`. -/
theorem psi_x_ne_top (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hγ₀ : 0 < γ₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (k : ℕ) :
    ψ₀ (x₀ k) ≠ ⊤ := by
  cases k with
  | zero => exact hx0
  | succ n =>
    exact hseq.x_succ_eq_proxGradStep n ▸
      TauCeti.apply_proxGradStep_ne_top grad_f₀ hψ₀ hlsc hconv hγ₀ (z₀ n)

/-- Every pre-smoothed iterate `y₀ k` lies in `{x | ψ₀ x ≠ ⊤}` whenever `0 < γ₀`. -/
theorem psi_y_ne_top (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hγ₀ : 0 < γ₀) (k : ℕ) : ψ₀ (y₀ k) ≠ ⊤ :=
  hseq.y_eq_proxGradStep k ▸ TauCeti.apply_proxGradStep_ne_top grad_f₀ hψ₀ hlsc hconv hγ₀ (x₀ k)

/-- Under `L₀`-smoothness of `f₀` (`0 < L₀`) with `(γ₀ : ℝ) = 1 / L₀` and `ψ₀ (x₀ 0) ≠ ⊤`,
`fun k ↦ TauCeti.compositeObj f₀ ψ₀ (x₀ k)` is antitone. -/
theorem compositeObj_antitone (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) :
    Antitone (fun k ↦ TauCeti.compositeObj f₀ ψ₀ (x₀ k)) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hchain := hseq.compositeObj_chain_and_descent hψ₀ hlsc hconv hf₀ hL₀ hγ₀
    (hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 k)
  have hnonneg : 0 ≤ L₀ / 2 * (‖y₀ k - x₀ k‖ ^ 2 + ‖x₀ (k + 1) - z₀ k‖ ^ 2) := by positivity
  linarith [hchain.2.2.2.2]

/-- Every fine iterate `x₀ k` satisfies `F₀(x₀ k) ≤ F₀(x₀ 0)`. -/
theorem compositeObj_x_le_init (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (x₀ 0) :=
  hseq.compositeObj_antitone hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hx0 (Nat.zero_le k)

/-- Every pre-smoothed iterate `y₀ k` satisfies `F₀(y₀ k) ≤ F₀(x₀ 0)`. -/
theorem compositeObj_y_le_init (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hf₀ : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (y₀ k) ≤ TauCeti.compositeObj f₀ ψ₀ (x₀ 0) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hpre := (hseq.compositeObj_chain_and_descent hψ₀ hlsc hconv hf₀ hL₀ hγ₀
    (hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 k)).2.2.2.1
  have hnonneg : 0 ≤ L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 := by positivity
  linarith [hseq.compositeObj_x_le_init hψ₀ hlsc hconv hf₀ hL₀ hγ₀ hx0 k]

/-- Three-point sufficient descent for a full two-level `MGProx` iteration against `ξ`
(`ψ₀ ξ ≠ ⊤`): `F₀(x₀ (k + 1)) - F₀(ξ) ≤ L₀ / 2 * (‖x₀ k - ξ‖ ^ 2 - ‖y₀ k - ξ‖ ^ 2)`. -/
theorem compositeObj_succ_sub_le_half_mul_norm_sq_sub
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) {ξ : H₀} (hξ : ψ₀ ξ ≠ ⊤) (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) - TauCeti.compositeObj f₀ ψ₀ ξ ≤
      L₀ / 2 * (‖x₀ k - ξ‖ ^ 2 - ‖y₀ k - ξ‖ ^ 2) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hsmooth := TauCeti.apply_le_add_inner_add_div_norm_sq hf₀_lip.hasFDerivAt hf₀_lip.lipschitz
  have hlin : ∀ u v : H₀, f₀ u + ⟪grad_f₀ u, v - u⟫_ℝ ≤ f₀ v := fun u v ↦ by
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
      (strongConvexOn_zero.2 hf₀_conv).add_add_le_of_hasFDerivWithinAt
        (mem_univ u) (mem_univ v) (hf₀_lip.hasFDerivAt u).hasFDerivWithinAt
  have hγL : (γ₀ : ℝ) * L₀ ≤ 1 := by rw [hγ₀, one_div_mul_cancel hL₀.ne']
  have hthree := TauCeti.two_mul_compositeObj_proxGradStep_sub_le hψ₀ hlsc hconv hγ₀_pos
    hsmooth hlin hγL (x₀ k) hξ
  rw [← hseq.y_eq_proxGradStep k, hγ₀] at hthree
  have hmul := mul_le_mul_of_nonneg_left hthree (by positivity : 0 ≤ L₀ / 2)
  have hlhs : L₀ / 2 * (2 * (1 / L₀) *
      (TauCeti.compositeObj f₀ ψ₀ (y₀ k) - TauCeti.compositeObj f₀ ψ₀ ξ)) =
      TauCeti.compositeObj f₀ ψ₀ (y₀ k) - TauCeti.compositeObj f₀ ψ₀ ξ := by
    have : L₀ ≠ 0 := hL₀.ne'; field_simp
  rw [hlhs] at hmul; linarith [compositeObj_x_succ_le_y hseq hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀ k]

/-- Nonexpansiveness of pre-smoothing toward any global minimizer `xStar` on `{z | ψ₀ z ≠ ⊤}`:
`‖y₀ k - xStar‖ ≤ ‖x₀ k - xStar‖`. -/
theorem norm_y_sub_le_norm_x_sub (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {xStar : H₀} (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) : ‖y₀ k - xStar‖ ≤ ‖x₀ k - xStar‖ := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hx_succ_dom : ψ₀ (x₀ (k + 1)) ≠ ⊤ := by
    rw [hseq.x_succ_eq_proxGradStep k]
    exact TauCeti.apply_proxGradStep_ne_top grad_f₀ hψ₀ hlsc hconv hγ₀_pos (z₀ k)
  have hdesc := hseq.compositeObj_succ_sub_le_half_mul_norm_sq_sub hψ₀ hlsc hconv hf₀_conv
    hf₀_lip hL₀ hγ₀ hxStar_dom k
  have hmin := hxStar_min (x₀ (k + 1)) hx_succ_dom
  have hdiff : 0 ≤ ‖x₀ k - xStar‖ ^ 2 - ‖y₀ k - xStar‖ ^ 2 :=
    nonneg_of_mul_nonneg_right (by linarith) (half_pos hL₀)
  nlinarith [norm_nonneg (x₀ k - xStar), norm_nonneg (y₀ k - xStar)]

/-- Quadratic underestimator inequality against any feasible `x` (`ψ₀ x ≠ ⊤`):
`L₀ * ⟪x₀ k - y₀ k, x - x₀ k⟫_ℝ + L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 ≤ F₀(x) - F₀(x₀ (k + 1))`. -/
theorem quadOverestimator_le_compositeObj_sub_succ
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_conv : ConvexOn ℝ univ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) {x : H₀} (hx : ψ₀ x ≠ ⊤) (k : ℕ) :
    L₀ * ⟪x₀ k - y₀ k, x - x₀ k⟫_ℝ + L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 ≤
      TauCeti.compositeObj f₀ ψ₀ x - TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hsm := TauCeti.apply_le_add_inner_add_div_norm_sq hf₀_lip.hasFDerivAt
    hf₀_lip.lipschitz (x₀ k) (y₀ k)
  have hcv : f₀ (x₀ k) + ⟪grad_f₀ (x₀ k), x - x₀ k⟫_ℝ ≤ f₀ x := by
    simpa only [innerSL_apply_apply, zero_div, zero_mul, add_zero] using
      (strongConvexOn_zero.2 hf₀_conv).add_add_le_of_hasFDerivWithinAt
        (mem_univ (x₀ k)) (mem_univ x) (hf₀_lip.hasFDerivAt (x₀ k)).hasFDerivWithinAt
  have hsub_mem := TauCeti.gradMapping_sub_mem_subdifferential grad_f₀ hψ₀ hlsc hconv
    hγ₀_pos (x₀ k)
  rw [TauCeti.gradMapping_of_pos grad_f₀ ψ₀ hγ₀_pos (x₀ k), ← hseq.y_eq_proxGradStep k,
    hγ₀, one_div, inv_inv] at hsub_mem
  have hψ_le := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₀) hsub_mem hx
  rw [innerₗ_apply_apply, inner_sub_right, real_inner_smul_right,
    real_inner_comm (x₀ k - y₀ k) (x - y₀ k), real_inner_comm (grad_f₀ (x₀ k)) (x - y₀ k)] at hψ_le
  have hg_cancel : ⟪grad_f₀ (x₀ k), x - x₀ k⟫_ℝ - ⟪grad_f₀ (x₀ k), y₀ k - x₀ k⟫_ℝ -
      ⟪grad_f₀ (x₀ k), x - y₀ k⟫_ℝ = 0 := by
    rw [← inner_sub_right, ← inner_sub_right,
      show (x - x₀ k) - (y₀ k - x₀ k) - (x - y₀ k) = (0 : H₀) by abel, inner_zero_right]
  have hdecomp : ⟪x₀ k - y₀ k, x - y₀ k⟫_ℝ = ⟪x₀ k - y₀ k, x - x₀ k⟫_ℝ + ‖y₀ k - x₀ k‖ ^ 2 := by
    rw [show x - y₀ k = (x - x₀ k) + (x₀ k - y₀ k) by abel, inner_add_right,
      real_inner_self_eq_norm_sq, norm_sub_rev (x₀ k) (y₀ k)]
  have hy_succ := compositeObj_x_succ_le_y hseq hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀ k
  rw [hdecomp, mul_add] at hψ_le
  rw [TauCeti.compositeObj_def f₀ ψ₀ x, TauCeti.compositeObj_def f₀ ψ₀ (y₀ k)] at *; linarith

/-- One-step quadratic residual lower bound on objective decrease:
`L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 ≤ F₀(x₀ k) - F₀(x₀ (k + 1))`. -/
theorem half_mul_norm_sub_sq_le_compositeObj_sub_succ
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀) (hψ₀ : TauCeti.IsProper ψ₀)
    (hlsc : LowerSemicontinuous ψ₀) (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2})
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    (hx0 : ψ₀ (x₀ 0) ≠ ⊤) (k : ℕ) :
    L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 ≤
      TauCeti.compositeObj f₀ ψ₀ (x₀ k) - TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hchain := hseq.compositeObj_chain_and_descent hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀
    (hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 k)
  have hnonneg : 0 ≤ L₀ / 2 * ‖x₀ (k + 1) - z₀ k‖ ^ 2 := by positivity
  linarith [hchain.2.2.2.2]
end IsMGProxIterSeq
end TrajectoryAndDescent

/-! ### 2. Initial sublevel set boundedness, diameter bounds, and error bound -/

section SublevelSetAndDiameter

section SublevelDefs
variable {H₀ : Type*}

/-- Feasible initial sublevel set `{x | ψ₀ x ≠ ⊤ ∧ F₀(x) ≤ F₀(x_init)}` at `x_init`. -/
def mgproxSublevelSet (f₀ : H₀ → ℝ) (ψ₀ : H₀ → EReal) (x_init : H₀) : Set H₀ :=
  {x | ψ₀ x ≠ ⊤ ∧ TauCeti.compositeObj f₀ ψ₀ x ≤ TauCeti.compositeObj f₀ ψ₀ x_init}

/-- Defining formula for `mgproxSublevelSet`. -/
theorem mgproxSublevelSet_def (f₀ : H₀ → ℝ) (ψ₀ : H₀ → EReal) (x_init : H₀) :
    mgproxSublevelSet f₀ ψ₀ x_init =
      {x | ψ₀ x ≠ ⊤ ∧ TauCeti.compositeObj f₀ ψ₀ x ≤ TauCeti.compositeObj f₀ ψ₀ x_init} := rfl

@[simp, grind =] theorem mem_mgproxSublevelSet_iff {f₀ : H₀ → ℝ} {ψ₀ : H₀ → EReal} {x_init x : H₀} :
    x ∈ mgproxSublevelSet f₀ ψ₀ x_init ↔
      ψ₀ x ≠ ⊤ ∧ TauCeti.compositeObj f₀ ψ₀ x ≤ TauCeti.compositeObj f₀ ψ₀ x_init := Iff.rfl

@[simp] theorem mgproxSublevelSet_coe (f₀ g₀ : H₀ → ℝ) (x_init : H₀) :
    mgproxSublevelSet f₀ (fun y ↦ (g₀ y : EReal)) x_init =
      {x | f₀ x + g₀ x ≤ f₀ x_init + g₀ x_init} := by
  ext x; simp [mem_mgproxSublevelSet_iff, EReal.coe_ne_top]

/-- Any feasible initial point `x_init` (`ψ₀ x_init ≠ ⊤`) belongs to its own sublevel set. -/
theorem mgproxSublevelSet_self_mem {f₀ : H₀ → ℝ} {ψ₀ : H₀ → EReal} {x_init : H₀}
    (hx_init : ψ₀ x_init ≠ ⊤) : x_init ∈ mgproxSublevelSet f₀ ψ₀ x_init := ⟨hx_init, le_rfl⟩
end SublevelDefs

section SublevelDiamDefs
variable {H₀ : Type*} [PseudoMetricSpace H₀]

/-- Metric diameter of `mgproxSublevelSet f₀ ψ₀ x_init`. -/
def mgproxSublevelDiam (f₀ : H₀ → ℝ) (ψ₀ : H₀ → EReal) (x_init : H₀) : ℝ :=
  Metric.diam (mgproxSublevelSet f₀ ψ₀ x_init)

/-- Defining formula for `mgproxSublevelDiam`. -/
theorem mgproxSublevelDiam_def (f₀ : H₀ → ℝ) (ψ₀ : H₀ → EReal) (x_init : H₀) :
    mgproxSublevelDiam f₀ ψ₀ x_init = Metric.diam (mgproxSublevelSet f₀ ψ₀ x_init) := rfl

/-- Nonnegativity of `mgproxSublevelDiam`. -/
theorem mgproxSublevelDiam_nonneg (f₀ : H₀ → ℝ) (ψ₀ : H₀ → EReal) (x_init : H₀) :
    0 ≤ mgproxSublevelDiam f₀ ψ₀ x_init := Metric.diam_nonneg

@[simp] theorem mgproxSublevelDiam_coe (f₀ g₀ : H₀ → ℝ) (x_init : H₀) :
    mgproxSublevelDiam f₀ (fun y ↦ (g₀ y : EReal)) x_init =
      Metric.diam {x | f₀ x + g₀ x ≤ f₀ x_init + g₀ x_init} := by
  rw [mgproxSublevelDiam_def, mgproxSublevelSet_coe]
end SublevelDiamDefs

section SublevelBoundedness
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]

private lemma convexOn_of_strongConvexOn {μ : ℝ} {f : H₀ → ℝ} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) : ConvexOn ℝ univ f := hf.convexOn fun _ ↦ by positivity

private lemma lowerSemicontinuous_of_hasLipschitzGrad {L₀ : ℝ} {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀) : LowerSemicontinuous f₀ :=
  (continuous_iff_continuousAt.2 fun x ↦ (hf₀_lip.hasFDerivAt x).continuousAt).lowerSemicontinuous

/-- Boundedness of `mgproxSublevelSet` under `μ₀`-strong convexity (`0 < μ₀`). -/
theorem isBounded_mgproxSublevelSet {μ₀ : ℝ} {f₀ : H₀ → ℝ} {ψ₀ : H₀ → EReal}
    (hμ₀ : 0 < μ₀) (hf₀ : StrongConvexOn univ μ₀ f₀) (hf₀_lsc : LowerSemicontinuous f₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (x_init : H₀) :
    Bornology.IsBounded (mgproxSublevelSet f₀ ψ₀ x_init) := by
  let h : H₀ → ℝ := fun x ↦ f₀ x - μ₀ / 2 * ‖x‖ ^ 2
  have hh_epi : Convex ℝ {p : H₀ × ℝ | (h p.1 : EReal) ≤ p.2} := by
    simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (strongConvexOn_iff_convex.1 hf₀)
  have hh_real_lsc : LowerSemicontinuous h := by
    simpa only [h, sub_eq_add_neg, Pi.neg_apply, Pi.pow_apply] using
      hf₀_lsc.add (((continuous_norm.pow 2).const_mul (μ₀ / 2)).neg).lowerSemicontinuous
  have hh_lsc : LowerSemicontinuous (fun x : H₀ ↦ (h x : EReal)) :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hh_real_lsc EReal.coe_strictMono.monotone
  obtain ⟨ℓ₁, c₁, hle₁, -⟩ := TauCeti.exists_affine_le_of_lt hh_epi hh_lsc
    (fun x ↦ EReal.coe_ne_bot (h x)) (x₀ := 0) (t := h 0 - 1)
    (EReal.coe_lt_coe_iff.2 (sub_one_lt (h 0)))
  obtain ⟨z₀, hz₀⟩ := hψ₀.exists_ne_top
  have ht₂ : (((ψ₀ z₀).toReal - 1 : ℝ) : EReal) < ψ₀ z₀ :=
    (EReal.coe_lt_coe_iff.2 (sub_one_lt _)).trans_eq (EReal.coe_toReal hz₀ (hψ₀.ne_bot z₀))
  obtain ⟨ℓ₂, c₂, hle₂, -⟩ := TauCeti.exists_affine_le_of_lt hconv hlsc hψ₀.ne_bot ht₂
  let M := TauCeti.compositeObj f₀ ψ₀ x_init; let K := ‖ℓ₁ + ℓ₂‖
  let a := K / μ₀; let B := M - c₁ - c₂ + K ^ 2 / (2 * μ₀)
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨a + (B + μ₀ / 8) / (μ₀ / 2), fun x hx ↦ ?_⟩
  rw [mem_mgproxSublevelSet_iff] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hf_min : ℓ₁ x + c₁ ≤ f₀ x - μ₀ / 2 * ‖x‖ ^ 2 := EReal.coe_le_coe_iff.1 (hle₁ x)
  have hψ_min : ℓ₂ x + c₂ ≤ (ψ₀ x).toReal := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal (hle₂ x) (EReal.coe_ne_bot _) hx.1
  have hlin_bound : -(K * ‖x‖) ≤ ℓ₁ x + ℓ₂ x := by
    have hop : |ℓ₁ x + ℓ₂ x| ≤ K * ‖x‖ := by
      simpa only [add_apply, Real.norm_eq_abs, K] using (ℓ₁ + ℓ₂).le_opNorm x
    linarith [neg_le_abs (ℓ₁ x + ℓ₂ x)]
  have hquad_le : μ₀ / 2 * ‖x‖ ^ 2 - K * ‖x‖ + (c₁ + c₂) ≤ M := by
    have : f₀ x + (ψ₀ x).toReal ≤ M := hx.2; linarith
  have hcomp_sq : μ₀ / 2 * (‖x‖ - a) ^ 2 = μ₀ / 2 * ‖x‖ ^ 2 - K * ‖x‖ + K ^ 2 / (2 * μ₀) := by
    dsimp only [a]; have : μ₀ ≠ 0 := hμ₀.ne'; field_simp; ring
  have hsq_le_B : μ₀ / 2 * (‖x‖ - a) ^ 2 ≤ B := by dsimp only [B]; linarith
  have hlin_le : μ₀ / 2 * (‖x‖ - a) ≤ B + μ₀ / 8 := by
    nlinarith [sq_nonneg (‖x‖ - a - 1 / 2), hsq_le_B]
  linarith [(le_div_iff₀ (half_pos hμ₀)).2 (by linarith : (‖x‖ - a) * (μ₀ / 2) ≤ B + μ₀ / 8)]
end SublevelBoundedness

section SublevelIterateBounds
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal} {μ₀ L₀ : ℝ} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}

namespace IsMGProxIterSeq

/-- Every fine iterate `x₀ k` satisfies `‖x₀ k - xStar‖ ≤ mgproxSublevelDiam f₀ ψ₀ (x₀ 0)`. -/
theorem norm_x_sub_le_mgproxSublevelDiam (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) : ‖x₀ k - xStar‖ ≤ mgproxSublevelDiam f₀ ψ₀ (x₀ 0) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hbdd := isBounded_mgproxSublevelSet hμ₀ hf₀_sc
    (lowerSemicontinuous_of_hasLipschitzGrad hf₀_lip) hψ₀ hlsc hconv (x₀ 0)
  rw [← dist_eq_norm, mgproxSublevelDiam_def]
  exact Metric.dist_le_diam_of_mem hbdd ⟨hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 k,
    hseq.compositeObj_x_le_init hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀ hx0 k⟩
    ⟨hxStar_dom, hxStar_min (x₀ 0) hx0⟩

/-- Pre-smoothed iterates `y₀ k` satisfy `‖y₀ k - xStar‖ ≤ mgproxSublevelDiam f₀ ψ₀ (x₀ 0)`. -/
theorem norm_y_sub_le_mgproxSublevelDiam (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) : ‖y₀ k - xStar‖ ≤ mgproxSublevelDiam f₀ ψ₀ (x₀ 0) := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hbdd := isBounded_mgproxSublevelSet hμ₀ hf₀_sc
    (lowerSemicontinuous_of_hasLipschitzGrad hf₀_lip) hψ₀ hlsc hconv (x₀ 0)
  rw [← dist_eq_norm, mgproxSublevelDiam_def]
  exact Metric.dist_le_diam_of_mem hbdd ⟨hseq.psi_y_ne_top hψ₀ hlsc hconv hγ₀_pos k,
    hseq.compositeObj_y_le_init hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀ hx0 k⟩
    ⟨hxStar_dom, hxStar_min (x₀ 0) hx0⟩

/-- Division-free suboptimality bound in terms of the proximal-gradient residual `‖x₀ k - y₀ k‖`:
`F₀(x₀ (k + 1)) - F₀(xStar) ≤ mgproxSublevelDiam f₀ ψ₀ (x₀ 0) * L₀ * ‖x₀ k - y₀ k‖`. -/
theorem compositeObj_succ_sub_le_diam_mul_norm_sub
    (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
      mgproxSublevelDiam f₀ ψ₀ (x₀ 0) * L₀ * ‖x₀ k - y₀ k‖ := by
  have hqi := hseq.quadOverestimator_le_compositeObj_sub_succ hψ₀ hlsc hconv
    (convexOn_of_strongConvexOn hμ₀.le hf₀_sc) hf₀_lip hL₀ hγ₀ hxStar_dom k
  have hneg : -⟪x₀ k - y₀ k, xStar - x₀ k⟫_ℝ = ⟪x₀ k - y₀ k, x₀ k - xStar⟫_ℝ := by
    rw [← inner_neg_right, neg_sub]
  have hcs := real_inner_le_norm (x₀ k - y₀ k) (x₀ k - xStar)
  have hdiam := hseq.norm_x_sub_le_mgproxSublevelDiam hψ₀ hlsc hconv hμ₀ hf₀_sc hf₀_lip hL₀ hγ₀
    hx0 hxStar_dom hxStar_min k
  have hsq_nonneg : 0 ≤ L₀ / 2 * ‖y₀ k - x₀ k‖ ^ 2 := by positivity
  calc
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) - TauCeti.compositeObj f₀ ψ₀ xStar
        ≤ L₀ * (-⟪x₀ k - y₀ k, xStar - x₀ k⟫_ℝ) := by linarith
    _ = L₀ * ⟪x₀ k - y₀ k, x₀ k - xStar⟫_ℝ := by rw [hneg]
    _ ≤ L₀ * (‖x₀ k - y₀ k‖ * ‖x₀ k - xStar‖) := mul_le_mul_of_nonneg_left hcs hL₀.le
    _ ≤ L₀ * (‖x₀ k - y₀ k‖ * mgproxSublevelDiam f₀ ψ₀ (x₀ 0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiam (norm_nonneg _)) hL₀.le
    _ = mgproxSublevelDiam f₀ ψ₀ (x₀ 0) * L₀ * ‖x₀ k - y₀ k‖ := by ring

/-- Stationarity of pre-smoothing (`x₀ k = y₀ k`) implies `F₀(x₀ (k + 1)) = F₀(xStar)`. -/
theorem compositeObj_succ_eq_of_x_eq_y (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    {k : ℕ} (heq : x₀ k = y₀ k) :
    TauCeti.compositeObj f₀ ψ₀ (x₀ (k + 1)) = TauCeti.compositeObj f₀ ψ₀ xStar := by
  have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
  have hhi := hseq.compositeObj_succ_sub_le_diam_mul_norm_sub hψ₀ hlsc hconv hμ₀ hf₀_sc hf₀_lip
    hL₀ hγ₀ hx0 hxStar_dom hxStar_min k
  rw [heq, sub_self, norm_zero, mul_zero] at hhi
  linarith [hxStar_min (x₀ (k + 1)) (hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 (k + 1))]
end IsMGProxIterSeq
end SublevelIterateBounds
end SublevelSetAndDiameter

/-! ### 3. Karimi–Vavasis quadratic-decrease sequence convergence rate -/

section MonotoneSequenceRate

/-- Zero-indexed quadratic-decrease sequence bound: if `0 < μ`, `ω 0 - ωStar ≤ 4 * μ`, and
`(ω (k + 1) - ωStar) ^ 2 / μ ≤ ω k - ω (k + 1)` for all `k`, `ω k - ωStar ≤ 4 * μ / (k + 1)`. -/
theorem mgproxSeq_sub_le_four_mul_div_succ {ω : ℕ → ℝ} {ωStar μ : ℝ}
    (hμ : 0 < μ) (hinit : ω 0 - ωStar ≤ 4 * μ)
    (hrec : ∀ k : ℕ, (ω (k + 1) - ωStar) ^ 2 / μ ≤ ω k - ω (k + 1)) (k : ℕ) :
    ω k - ωStar ≤ 4 * μ / (k + 1 : ℝ) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_add, div_one] using hinit
  | succ k ih =>
    by_contra! hgt
    let d1 : ℝ := (k : ℝ) + 1; let d2 : ℝ := (k : ℝ) + 2
    have hd1 : 0 < d1 := by positivity
    have hd2 : 0 < d2 := by positivity
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = d2 by dsimp only [d2]; push_cast; ring] at hgt
    let c : ℝ := 4 * μ / d2
    have hc_pos : 0 < c := div_pos (by positivity) hd2
    have hdiv_lt : c ^ 2 / μ < (ω (k + 1) - ωStar) ^ 2 / μ :=
      div_lt_div_of_pos_right (by nlinarith) hμ
    have hgap_pos : 0 < 4 * μ * (3 * (k : ℝ) + 2) / (d2 ^ 2 * d1) := by positivity
    have hid : c + c ^ 2 / μ - 4 * μ / d1 = 4 * μ * (3 * (k : ℝ) + 2) / (d2 ^ 2 * d1) := by
      dsimp only [c, d1, d2]
      have : μ ≠ 0 := hμ.ne'; have : (k : ℝ) + 1 ≠ 0 := hd1.ne'
      have : (k : ℝ) + 2 ≠ 0 := hd2.ne'; field_simp; ring
    change ω k - ωStar ≤ 4 * μ / d1 at ih; linarith [hrec k]

/-- One-indexed quadratic-decrease sequence bound for `1 ≤ k`: `ω k - ωStar ≤ 4 * μ / k`. -/
theorem mgproxSeq_sub_le_four_mul_div {ω : ℕ → ℝ} {ωStar μ : ℝ}
    (hμ : 0 < μ) (hinit : ω 1 - ωStar ≤ 4 * μ)
    (hrec : ∀ k : ℕ, 1 ≤ k → (ω (k + 1) - ωStar) ^ 2 / μ ≤ ω k - ω (k + 1))
    {k : ℕ} (hk : 1 ≤ k) : ω k - ωStar ≤ 4 * μ / (k : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.cast_add, Nat.cast_one] using
    mgproxSeq_sub_le_four_mul_div_succ (ω := fun n ↦ ω (n + 1)) hμ hinit
      (fun n ↦ hrec (n + 1) (Nat.le_add_left 1 n)) m
end MonotoneSequenceRate

/-! ### 4. Global $\mathcal{O}(1 / k)$ sublinear convergence of `MGProx` trajectories -/

section SublinearRateTheorem
variable {H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]

namespace IsMGProxIterSeq

section ERealRate
variable {f₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀} {ψ₀ : H₀ → EReal}
  {μ₀ L₀ : ℝ} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}

/-- Global $\mathcal{O}(1 / (k + 1))$ functional suboptimality rate for any `IsMGProxIterSeq`
trajectory under `μ₀`-strong convexity (`0 < μ₀`) and `L₀`-smoothness (`0 < L₀`,
`(γ₀ : ℝ) = 1 / L₀`), valid for all `k : ℕ`. -/
theorem compositeObj_sub_le_max_div_succ (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    (k : ℕ) : TauCeti.compositeObj f₀ ψ₀ (x₀ k) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
      max (8 * mgproxSublevelDiam f₀ ψ₀ (x₀ 0) ^ 2 * L₀)
        (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar) / (k + 1 : ℝ) := by
  let δ : ℝ := mgproxSublevelDiam f₀ ψ₀ (x₀ 0)
  let F₀ : H₀ → ℝ := TauCeti.compositeObj f₀ ψ₀
  let C : ℝ := max (8 * δ ^ 2 * L₀) (F₀ (x₀ 0) - F₀ xStar)
  have hδ_nonneg : 0 ≤ δ := mgproxSublevelDiam_nonneg f₀ ψ₀ (x₀ 0)
  by_cases hδ0 : δ = 0
  · have hnorm_le := hseq.norm_x_sub_le_mgproxSublevelDiam hψ₀ hlsc hconv hμ₀ hf₀_sc hf₀_lip
      hL₀ hγ₀ hx0 hxStar_dom hxStar_min k
    change ‖x₀ k - xStar‖ ≤ δ at hnorm_le; rw [hδ0] at hnorm_le
    have hxk_eq : x₀ k = xStar :=
      sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hnorm_le (norm_nonneg _)))
    have hC_nonneg : 0 ≤ C := (by positivity : 0 ≤ 8 * δ ^ 2 * L₀).trans (le_max_left _ _)
    change F₀ (x₀ k) - F₀ xStar ≤ C / (k + 1 : ℝ)
    rw [hxk_eq, sub_self]; exact div_nonneg hC_nonneg (by positivity)
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg (Ne.symm hδ0)
    have hγ₀_pos : 0 < γ₀ := NNReal.coe_pos.1 (hγ₀ ▸ one_div_pos.2 hL₀)
    let μ : ℝ := C / 4
    have h8_pos : 0 < 8 * δ ^ 2 * L₀ := by positivity
    have hμ_pos : 0 < μ := div_pos (h8_pos.trans_le (le_max_left _ _)) (by norm_num)
    have hμ_ge : 2 * δ ^ 2 * L₀ ≤ μ := by
      have : 8 * δ ^ 2 * L₀ ≤ C := le_max_left _ _; dsimp only [μ]; linarith
    have hinit : F₀ (x₀ 0) - F₀ xStar ≤ 4 * μ := by
      have : F₀ (x₀ 0) - F₀ xStar ≤ C := le_max_right _ _; dsimp only [μ]; linarith
    have hrec : ∀ n : ℕ, (F₀ (x₀ (n + 1)) - F₀ xStar) ^ 2 / μ ≤ F₀ (x₀ n) - F₀ (x₀ (n + 1)) :=
      fun n ↦ by
        have hgap : 0 ≤ F₀ (x₀ (n + 1)) - F₀ xStar :=
          sub_nonneg.2 (hxStar_min (x₀ (n + 1))
            (hseq.psi_x_ne_top hψ₀ hlsc hconv hγ₀_pos hx0 (n + 1)))
        have herr := hseq.compositeObj_succ_sub_le_diam_mul_norm_sub hψ₀ hlsc hconv hμ₀ hf₀_sc
          hf₀_lip hL₀ hγ₀ hx0 hxStar_dom hxStar_min n
        rw [norm_sub_rev (x₀ n) (y₀ n)] at herr
        have hdiv1 : (F₀ (x₀ (n + 1)) - F₀ xStar) ^ 2 / μ ≤
            (F₀ (x₀ (n + 1)) - F₀ xStar) ^ 2 / (2 * δ ^ 2 * L₀) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hμ_ge
        have hdiv2 : (F₀ (x₀ (n + 1)) - F₀ xStar) ^ 2 / (2 * δ ^ 2 * L₀) ≤
            L₀ / 2 * ‖y₀ n - x₀ n‖ ^ 2 := by
          have hstep := div_le_div_of_nonneg_right (pow_le_pow_left₀ hgap herr 2)
            (by positivity : 0 ≤ 2 * δ ^ 2 * L₀)
          have hsimp : (δ * L₀ * ‖y₀ n - x₀ n‖) ^ 2 / (2 * δ ^ 2 * L₀) =
              L₀ / 2 * ‖y₀ n - x₀ n‖ ^ 2 := by
            have : δ ≠ 0 := hδ_pos.ne'; have : L₀ ≠ 0 := hL₀.ne'; field_simp
          rwa [hsimp] at hstep
        exact hdiv1.trans (hdiv2.trans (hseq.half_mul_norm_sub_sq_le_compositeObj_sub_succ
          hψ₀ hlsc hconv hf₀_lip hL₀ hγ₀ hx0 n))
    have hbound := mgproxSeq_sub_le_four_mul_div_succ (ω := fun n ↦ F₀ (x₀ n)) hμ_pos hinit hrec k
    have h4μ : 4 * μ = C := by dsimp only [μ]; ring
    rwa [h4μ] at hbound

/-- Global $\mathcal{O}(1 / k)$ functional suboptimality rate for `1 ≤ k`:
`F₀(x₀ k) - F₀(xStar) ≤ max (8 * δ ^ 2 * L₀) (F₀(x₀ 0) - F₀(xStar)) / k`. -/
theorem compositeObj_sub_le_max_div (hseq : IsMGProxIterSeq f₀ grad_f₀ ψ₀ γ₀ x₀ y₀ z₀)
    (hψ₀ : TauCeti.IsProper ψ₀) (hlsc : LowerSemicontinuous ψ₀)
    (hconv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2}) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀) (hx0 : ψ₀ (x₀ 0) ≠ ⊤) {xStar : H₀}
    (hxStar_dom : ψ₀ xStar ≠ ⊤)
    (hxStar_min : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z)
    {k : ℕ} (hk : 1 ≤ k) : TauCeti.compositeObj f₀ ψ₀ (x₀ k) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
      max (8 * mgproxSublevelDiam f₀ ψ₀ (x₀ 0) ^ 2 * L₀)
        (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar) / (k : ℝ) := by
  have hsucc := hseq.compositeObj_sub_le_max_div_succ hψ₀ hlsc hconv hμ₀ hf₀_sc hf₀_lip hL₀ hγ₀
    hx0 hxStar_dom hxStar_min k
  have hC_nonneg : 0 ≤ max (8 * mgproxSublevelDiam f₀ ψ₀ (x₀ 0) ^ 2 * L₀)
      (TauCeti.compositeObj f₀ ψ₀ (x₀ 0) - TauCeti.compositeObj f₀ ψ₀ xStar) :=
    (by positivity : 0 ≤ 8 * mgproxSublevelDiam f₀ ψ₀ (x₀ 0) ^ 2 * L₀).trans (le_max_left _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) :=
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk))
  exact hsucc.trans (div_le_div_of_nonneg_left hC_nonneg hk_pos (by linarith))
end ERealRate

/-- Real-valued regularizer specialization (`g₀ : H₀ → ℝ`) of the global $\mathcal{O}(1 / (k + 1))$
functional suboptimality rate for `IsMGProxIterSeq`. -/
theorem add_sub_le_max_div_succ {f₀ g₀ : H₀ → ℝ} {grad_f₀ : H₀ → H₀}
    {μ₀ L₀ : ℝ} {γ₀ : ℝ≥0} {x₀ y₀ z₀ : ℕ → H₀}
    (hseq : IsMGProxIterSeq f₀ grad_f₀ (fun y ↦ (g₀ y : EReal)) γ₀ x₀ y₀ z₀) (hμ₀ : 0 < μ₀)
    (hf₀_sc : StrongConvexOn univ μ₀ f₀) (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ConvexOn ℝ univ g₀) (hg₀_lsc : LowerSemicontinuous g₀) (hL₀ : 0 < L₀)
    (hγ₀ : (γ₀ : ℝ) = 1 / L₀) {xStar : H₀} (hxStar_min : IsMinOn (fun x ↦ f₀ x + g₀ x) univ xStar)
    (k : ℕ) : (f₀ (x₀ k) + g₀ (x₀ k)) - (f₀ xStar + g₀ xStar) ≤
      max (8 * mgproxSublevelDiam f₀ (fun y ↦ (g₀ y : EReal)) (x₀ 0) ^ 2 * L₀)
        ((f₀ (x₀ 0) + g₀ (x₀ 0)) - (f₀ xStar + g₀ xStar)) / (k + 1 : ℝ) := by
  let ψ₀ : H₀ → EReal := fun y ↦ (g₀ y : EReal)
  have hψ₀_lsc : LowerSemicontinuous ψ₀ :=
    continuous_coe_real_ereal.comp_lowerSemicontinuous hg₀_lsc EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : H₀ × ℝ | ψ₀ p.1 ≤ p.2} := by
    simpa only [ψ₀, mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₀_conv
  have hmin_dom : ∀ z, ψ₀ z ≠ ⊤ → TauCeti.compositeObj f₀ ψ₀ xStar ≤ TauCeti.compositeObj f₀ ψ₀ z :=
    fun z _ ↦ by simpa only [ψ₀, TauCeti.compositeObj_coe] using isMinOn_univ_iff.1 hxStar_min z
  simpa only [ψ₀, TauCeti.compositeObj_coe] using
    hseq.compositeObj_sub_le_max_div_succ (TauCeti.isProper_coe g₀) hψ₀_lsc hψ₀_conv hμ₀ hf₀_sc
      hf₀_lip hL₀ hγ₀ (EReal.coe_ne_top _) (EReal.coe_ne_top _) hmin_dom k
end IsMGProxIterSeq
end SublinearRateTheorem

/-! ### 5. Executable two-level `MGProx` iteration and `Fin 2 → Fin 1` witness -/

section ExecutableTwoLevelMGProx
section TwoLevelExecDefs
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁]

/-- Safeguarded coarse-correction map `y₀ ↦ z₀` of two-level `MGProx`. -/
def mgproxTwoLevelCoarseStep (f₀ : EuclideanSpace ℝ ι → ℝ) (g₀_coord : ι → ℝ → ℝ) (c : ℝ)
    (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (F₁ : H₁ → ℝ) (N : ℕ) (y₀ : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  let g₀_ext : ι → ℝ → EReal := fun i s ↦ (g₀_coord i s : EReal)
  let ψ₀ : EuclideanSpace ℝ ι → EReal := separableERealObj g₀_ext
  let R := adaptiveRestriction Rbar g₀_ext y₀
  let τ := Classical.epsilon (fun t : H₁ ↦
    t ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ ψ₀) (fun ξ ↦ (F₁ ξ : EReal)) y₀ (R y₀))
  let x₁_next := Classical.epsilon (fun u : H₁ ↦ IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ u)
  mgproxBacktrackStep (TauCeti.compositeObj f₀ ψ₀) y₀
    (mgproxCoarseDir (mgproxProlongation c R) (R y₀) x₁_next) N

/-- Defining formula for `mgproxTwoLevelCoarseStep`. -/
theorem mgproxTwoLevelCoarseStep_def (f₀ : EuclideanSpace ℝ ι → ℝ) (g₀_coord : ι → ℝ → ℝ) (c : ℝ)
    (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (F₁ : H₁ → ℝ) (N : ℕ) (y₀ : EuclideanSpace ℝ ι) :
    mgproxTwoLevelCoarseStep f₀ g₀_coord c Rbar F₁ N y₀ =
      let g₀_ext : ι → ℝ → EReal := fun i s ↦ (g₀_coord i s : EReal)
      let ψ₀ := separableERealObj g₀_ext; let R := adaptiveRestriction Rbar g₀_ext y₀
      let τ := Classical.epsilon (fun t : H₁ ↦
        t ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ ψ₀) (fun ξ ↦ (F₁ ξ : EReal)) y₀ (R y₀))
      let x₁_next := Classical.epsilon (fun u : H₁ ↦ IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ u)
      mgproxBacktrackStep (TauCeti.compositeObj f₀ ψ₀) y₀
        (mgproxCoarseDir (mgproxProlongation c R) (R y₀) x₁_next) N := rfl

variable (f₀ : EuclideanSpace ℝ ι → ℝ) (grad_f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
  (g₀_coord : ι → ℝ → ℝ) (γ₀ : ℝ≥0) (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁) (F₁ : H₁ → ℝ)
  (N : ℕ)

/-- Single executable step of two-level `MGProx` on `EuclideanSpace ℝ ι` and coarse space `H₁`. -/
def mgproxTwoLevelStepExec (x₀ : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let ψ₀ : EuclideanSpace ℝ ι → EReal := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
  TauCeti.proxGradStep grad_f₀ ψ₀ γ₀
    (mgproxTwoLevelCoarseStep f₀ g₀_coord c Rbar F₁ N (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀))

/-- Defining formula for `mgproxTwoLevelStepExec`. -/
theorem mgproxTwoLevelStepExec_def (x₀ : EuclideanSpace ℝ ι) :
    mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x₀ =
      let ψ₀ : EuclideanSpace ℝ ι → EReal := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
      TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (mgproxTwoLevelCoarseStep f₀ g₀_coord c Rbar F₁ N
        (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ x₀)) := rfl

/-- Executable two-level `MGProx` iterate sequence starting from `x_init : EuclideanSpace ℝ ι`. -/
def mgproxTwoLevelIter (x_init : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x_init
  | k + 1 => mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N (mgproxTwoLevelIter x_init k)

@[simp, grind =] theorem mgproxTwoLevelIter_zero (x_init : EuclideanSpace ℝ ι) :
    mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init 0 = x_init := rfl

@[simp, grind =] theorem mgproxTwoLevelIter_succ (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init (k + 1) =
      mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N
        (mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init k) := rfl

/-- Defining recursion formula for `mgproxTwoLevelIter`. -/
theorem mgproxTwoLevelIter_def (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init k =
      Nat.casesOn k x_init (fun m ↦ mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N
        (mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init m)) := by cases k <;> rfl

/-- Every `mgproxTwoLevelIter` sequence satisfies `IsMGProxIterSeq`. -/
theorem isMGProxIterSeq_mgproxTwoLevelIter (x_init : EuclideanSpace ℝ ι) :
    ∃ y₀ z₀ : ℕ → EuclideanSpace ℝ ι,
      IsMGProxIterSeq f₀ grad_f₀ (separableERealObj (fun i s ↦ (g₀_coord i s : EReal))) γ₀
        (mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init) y₀ z₀ := by
  let ψ₀ : EuclideanSpace ℝ ι → EReal := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
  let xSeq := mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init
  let ySeq : ℕ → EuclideanSpace ℝ ι := fun k ↦ TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (xSeq k)
  refine ⟨ySeq, fun k ↦ mgproxTwoLevelCoarseStep f₀ g₀_coord c Rbar F₁ N (ySeq k),
    fun k ↦ ⟨rfl, ?_, apply_mgproxBacktrackStep_le _ (ySeq k) _ N, rfl⟩⟩
  rw [separableERealObj_coe]; exact EReal.coe_ne_top _
end TwoLevelExecDefs

section TwoLevelExecTheorems
variable {ι H₁ : Type*} [Fintype ι] [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁]

private lemma convexOn_separableObj {g₀_coord : ι → ℝ → ℝ}
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) : ConvexOn ℝ univ (separableObj g₀_coord) :=
  ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [separableObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        (hg₀_conv i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab⟩

private lemma continuous_separableObj_of_convexOn {g₀_coord : ι → ℝ → ℝ}
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) : Continuous (separableObj g₀_coord) :=
  PaperLib.Optimization.continuous_of_isWeaklyConvexOn_finiteDimensional (ρ := 0) <|
    PaperLib.Optimization.isWeaklyConvexOn_iff.2
      ⟨le_rfl, by simpa only [zero_div, zero_mul, add_zero] using convexOn_separableObj hg₀_conv⟩

section ExecProps
variable {f₀ : EuclideanSpace ℝ ι → ℝ} {grad_f₀ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
  {g₀_coord : ι → ℝ → ℝ} {γ₀ : ℝ≥0} (c : ℝ) (Rbar : EuclideanSpace ℝ ι →L[ℝ] H₁)

/-- Fixed-point preservation of `mgproxTwoLevelStepExec` at any global minimizer
`xStar` of `f₀ + separableObj g₀_coord`. -/
theorem mgproxTwoLevelStepExec_eq_self_of_isMinOn {μ₁ : ℝ} {F₁ : H₁ → ℝ} (N : ℕ)
    {xStar : EuclideanSpace ℝ ι} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ xStar)) xStar)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hγ₀ : 0 < γ₀)
    (hμ₁ : 0 < μ₁) (hF₁_sc : StrongConvexOn univ μ₁ F₁) (hF₁_cont : Continuous F₁)
    (hmin : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar) :
    mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N xStar = xStar := by
  let g₀ : EuclideanSpace ℝ ι → ℝ := separableObj g₀_coord
  let g₀_ext : ι → ℝ → EReal := fun i s ↦ (g₀_coord i s : EReal)
  let ψ₀ : EuclideanSpace ℝ ι → EReal := separableERealObj g₀_ext
  have hψ₀_eq : ψ₀ = fun y ↦ (g₀ y : EReal) := funext (separableERealObj_coe g₀_coord)
  have hg₀_sep_conv : ConvexOn ℝ univ g₀ := convexOn_separableObj hg₀_conv
  have hg₀_cont : Continuous g₀ := continuous_separableObj_of_convexOn hg₀_conv
  have hy₀ : TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ xStar = xStar :=
    hψ₀_eq ▸ proxGradStep_eq_self_of_isMinOn_composite hf₀_conv hf₀_deriv hg₀_sep_conv hγ₀ hmin
  let R : EuclideanSpace ℝ ι →L[ℝ] H₁ := adaptiveRestriction Rbar g₀_ext xStar
  have hψ₀_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | ψ₀ p.1 ≤ p.2} := by
    rw [hψ₀_eq]
    simpa only [mem_univ, ↓reduceIte] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg₀_sep_conv
  have hR_sing : IsSubdiffSingletonUnder R
      (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal))) xStar := by
    rw [← hψ₀_eq]
    exact isSubdiffSingletonUnder_erealCompositeObj hf₀_conv hf₀_deriv hψ₀_conv
      (isSubdiffSingletonUnder_adaptiveRestriction Rbar
        (fun _ ↦ EReal.coe_ne_top _) (fun _ _ ↦ EReal.coe_ne_bot _))
  have hτ_ne : (mgproxTauSet R (TauCeti.erealCompositeObj f₀ ψ₀)
      (fun ξ ↦ (F₁ ξ : EReal)) xStar (R xStar)).Nonempty := by
    rw [hψ₀_eq]
    exact nonempty_mgproxTauSet_composite R hf₀_conv hf₀_deriv hg₀_sep_conv hg₀_cont.continuousAt
      (convexOn_of_strongConvexOn hμ₁.le hF₁_sc) hF₁_cont.continuousAt
  let τ : H₁ := Classical.epsilon (fun t : H₁ ↦ t ∈ mgproxTauSet R
    (TauCeti.erealCompositeObj f₀ ψ₀) (fun ξ ↦ (F₁ ξ : EReal)) xStar (R xStar))
  have hτ_mem : τ ∈ mgproxTauSet R (TauCeti.erealCompositeObj f₀ (fun y ↦ (g₀ y : EReal)))
      (fun ξ ↦ (F₁ ξ : EReal)) xStar (R xStar) := hψ₀_eq ▸ Classical.epsilon_spec hτ_ne
  let x₁_next : H₁ := Classical.epsilon (fun u : H₁ ↦ IsMinOn (mgproxTiltedCoarseObj F₁ τ) univ u)
  have hx₁_eq : x₁_next = R xStar :=
    (isMinOn_univ_mgproxTiltedCoarseObj_iff_eq hmin hR_sing hμ₁ hF₁_sc hτ_mem).1
      (Classical.epsilon_spec
        (existsUnique_isMinOn_mgproxTiltedCoarseObj τ hμ₁ hF₁_sc hF₁_cont).exists)
  rw [mgproxTwoLevelStepExec_def]
  change TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (mgproxTwoLevelCoarseStep f₀ g₀_coord c Rbar F₁ N
    (TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ xStar)) = xStar
  rw [hy₀, mgproxTwoLevelCoarseStep_def]
  change TauCeti.proxGradStep grad_f₀ ψ₀ γ₀ (mgproxBacktrackStep (TauCeti.compositeObj f₀ ψ₀) xStar
    (mgproxCoarseDir (mgproxProlongation c R) (R xStar) x₁_next) N) = xStar
  rw [hx₁_eq, mgproxCoarseDir_self, mgproxBacktrackStep_zero_dir, hy₀]

/-- Initializing `mgproxTwoLevelIter` at `xStar` yields the constant sequence. -/
theorem mgproxTwoLevelIter_eq_self_of_isMinOn {μ₁ : ℝ} {F₁ : H₁ → ℝ} (N : ℕ)
    {xStar : EuclideanSpace ℝ ι} (hf₀_conv : ConvexOn ℝ univ f₀)
    (hf₀_deriv : HasFDerivAt f₀ (innerSL ℝ (grad_f₀ xStar)) xStar)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hγ₀ : 0 < γ₀)
    (hμ₁ : 0 < μ₁) (hF₁_sc : StrongConvexOn univ μ₁ F₁) (hF₁_cont : Continuous F₁)
    (hmin : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar) (k : ℕ) :
    mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N xStar k = xStar := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [mgproxTwoLevelIter_succ, ih]
    exact mgproxTwoLevelStepExec_eq_self_of_isMinOn c Rbar N hf₀_conv hf₀_deriv hg₀_conv hγ₀
      hμ₁ hF₁_sc hF₁_cont hmin

/-- End-to-end global $\mathcal{O}(1 / (k + 1))$ functional suboptimality convergence directly on
`mgproxTwoLevelIter` (with zero abstract trajectory binders). -/
theorem compositeObj_mgproxTwoLevelIter_sub_le_max_div_succ {μ₀ L₀ : ℝ} (F₁ : H₁ → ℝ) (N : ℕ)
    (hμ₀ : 0 < μ₀) (hf₀_sc : StrongConvexOn univ μ₀ f₀)
    (hf₀_lip : TauCeti.HasLipschitzGrad L₀ f₀ grad_f₀)
    (hg₀_conv : ∀ i : ι, ConvexOn ℝ univ (g₀_coord i)) (hL₀ : 0 < L₀) (hγ₀ : (γ₀ : ℝ) = 1 / L₀)
    {xStar : EuclideanSpace ℝ ι}
    (hxStar_min : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar)
    (x_init : EuclideanSpace ℝ ι) (k : ℕ) :
    let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
    TauCeti.compositeObj f₀ ψ₀
        (mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init k) -
      TauCeti.compositeObj f₀ ψ₀ xStar ≤
      max (8 * mgproxSublevelDiam f₀ ψ₀ x_init ^ 2 * L₀)
        (TauCeti.compositeObj f₀ ψ₀ x_init - TauCeti.compositeObj f₀ ψ₀ xStar) / (k + 1 : ℝ) := by
  dsimp only
  obtain ⟨y₀, z₀, hseq⟩ :=
    isMGProxIterSeq_mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ c Rbar F₁ N x_init
  let g₀ : EuclideanSpace ℝ ι → ℝ := separableObj g₀_coord
  have hψ₀_eq : separableERealObj (fun i s ↦ (g₀_coord i s : EReal)) = fun y ↦ (g₀ y : EReal) :=
    funext (separableERealObj_coe g₀_coord)
  rw [hψ₀_eq] at hseq ⊢
  simpa only [mgproxTwoLevelIter_zero, TauCeti.compositeObj_coe] using
    hseq.add_sub_le_max_div_succ hμ₀ hf₀_sc hf₀_lip (convexOn_separableObj hg₀_conv)
      (continuous_separableObj_of_convexOn hg₀_conv).lowerSemicontinuous hL₀ hγ₀ hxStar_min k
end ExecProps
end TwoLevelExecTheorems

section TwoLevelWitness

/-- Concrete nontrivial `Fin 2 → Fin 1` witness for `mgproxTwoLevelIter` on
`min_{x ∈ ℝ²} 1/2 * ‖x‖ ^ 2 + (|x 0| + |x 1|)`: starting from `x_init = (2, 0)` produces a moving
trajectory (`x_0 ≠ x_1`), `mgproxTwoLevelStepExec` fixes `xStar = 0`, and `mgproxTwoLevelIter`
satisfies the explicit $\mathcal{O}(1 / (k + 1))$ bound for all `k : ℕ`. -/
theorem mgproxTwoLevelIter_fin2_to_fin1_sublinear_witness :
    ∃ (f₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g₀_coord : Fin 2 → ℝ → ℝ) (γ₀ : ℝ≥0)
      (Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (F₁ : EuclideanSpace ℝ (Fin 1) → ℝ) (x_init xStar : EuclideanSpace ℝ (Fin 2)),
      let ψ₀ := separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
      let xSeq := mgproxTwoLevelIter f₀ grad_f₀ g₀_coord γ₀ 1 Rbar F₁ 50 x_init
      0 < γ₀ ∧ xSeq 0 ≠ xSeq 1 ∧ IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ xStar ∧
      mgproxTwoLevelStepExec f₀ grad_f₀ g₀_coord γ₀ 1 Rbar F₁ 50 xStar = xStar ∧
      ∀ k : ℕ, TauCeti.compositeObj f₀ ψ₀ (xSeq k) - TauCeti.compositeObj f₀ ψ₀ xStar ≤
        max (8 * mgproxSublevelDiam f₀ ψ₀ x_init ^ 2 * 1)
          (TauCeti.compositeObj f₀ ψ₀ x_init - TauCeti.compositeObj f₀ ψ₀ xStar) / (k + 1 : ℝ) := by
  let f₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let grad_f₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
  let g₀_coord : Fin 2 → ℝ → ℝ := fun _ s ↦ |s|
  let Rbar : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    LinearMap.toContinuousLinearMap ⟨⟨fun x ↦ WithLp.toLp 2 ![x 0 + x 1],
      fun x y ↦ by ext i; fin_cases i; simp; ring⟩,
      fun r x ↦ by ext i; fin_cases i; simp; ring⟩
  let F₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + |u 0|
  let x_init : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hconv_abs : ConvexOn ℝ univ (abs : ℝ → ℝ) := ⟨convex_univ, fun _ _ _ _ a c ha hc _ ↦
    (abs_add_le _ _).trans
      (by simp only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc]; exact le_rfl)⟩
  have hf₀_sc : StrongConvexOn univ 1 f₀ := by
    rw [strongConvexOn_iff_convex]
    simpa only [f₀, one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
  have hf₀_lip : TauCeti.HasLipschitzGrad 1 f₀ grad_f₀ := by
    refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [grad_f₀]⟩
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
    ext v; simp only [grad_f₀, id_eq, smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
    ring
  have hF₁_sc : StrongConvexOn univ 1 F₁ := by
    refine strongConvexOn_add_of_convexOn ?_ ⟨convex_univ, fun u _ v _ a c ha hc hac ↦ ?_⟩
    · rw [strongConvexOn_iff_convex]
      simpa only [one_div, sub_self] using convexOn_const (0 : ℝ) convex_univ
    · simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
        hconv_abs.2 (mem_univ (u 0)) (mem_univ (v 0)) ha hc hac
  have hF₁_cont : Continuous F₁ := ((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).add
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0))
  have hg_nonneg : ∀ z : EuclideanSpace ℝ (Fin 2), 0 ≤ separableObj g₀_coord z := fun z ↦ by
    rw [separableObj_apply]; exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i)
  have hxStar_zero : f₀ 0 + separableObj g₀_coord 0 = 0 := by
    simp [f₀, g₀_coord, separableObj_apply]
  have hxStar_min : IsMinOn (fun x ↦ f₀ x + separableObj g₀_coord x) univ 0 := by
    rw [isMinOn_univ_iff]; intro x; rw [hxStar_zero]; exact add_nonneg (by positivity) (hg_nonneg x)
  let ψ₀ : EuclideanSpace ℝ (Fin 2) → EReal :=
    separableERealObj (fun i s ↦ (g₀_coord i s : EReal))
  have hψ₀_eq : ψ₀ = fun y ↦ (separableObj g₀_coord y : EReal) :=
    funext (separableERealObj_coe g₀_coord)
  have hψ₀_prop : TauCeti.IsProper ψ₀ := hψ₀_eq ▸ TauCeti.isProper_coe _
  have hψ₀_lsc : LowerSemicontinuous ψ₀ := by
    rw [hψ₀_eq]
    exact continuous_coe_real_ereal.comp_lowerSemicontinuous
      (continuous_separableObj_of_convexOn fun _ ↦ hconv_abs).lowerSemicontinuous
      EReal.coe_strictMono.monotone
  have hψ₀_conv : Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | ψ₀ p.1 ≤ p.2} := by
    rw [hψ₀_eq]
    simpa only [mem_univ, ↓reduceIte] using
      TauCeti.convexOn_iff_convex_epigraph_ite.1 (convexOn_separableObj fun _ ↦ hconv_abs)
  have hf₀_conv : ConvexOn ℝ univ f₀ := convexOn_of_strongConvexOn zero_le_one hf₀_sc
  have hx_init_ne : x_init ≠ 0 := fun h0 ↦ by
    have : x_init 0 = 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    change (2 : ℝ) = 0 at this; norm_num at this
  have hy_ne_init : TauCeti.proxGradStep grad_f₀ ψ₀ 1 x_init ≠ x_init := fun hfp ↦ by
    have hmin_init := (TauCeti.proxGradStep_eq_self_iff_forall_erealCompositeObj_le hψ₀_prop
      hψ₀_lsc hψ₀_conv one_pos hf₀_conv hf₀_lip.hasFDerivAt x_init).1 hfp 0
    rw [hψ₀_eq, TauCeti.erealCompositeObj_coe, TauCeti.erealCompositeObj_coe,
      EReal.coe_le_coe_iff, hxStar_zero] at hmin_init
    have hf_pos : 0 < f₀ x_init := mul_pos (by norm_num) (pow_pos (norm_pos_iff.2 hx_init_ne) 2)
    linarith [hg_nonneg x_init]
  have hx0_ne_x1 : mgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 Rbar F₁ 50 x_init 0 ≠
      mgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 Rbar F₁ 50 x_init 1 := by
    obtain ⟨ySeq, zSeq, hseq⟩ :=
      isMGProxIterSeq_mgproxTwoLevelIter f₀ grad_f₀ g₀_coord 1 1 Rbar F₁ 50 x_init
    have hlt_y : TauCeti.compositeObj f₀ ψ₀ (ySeq 0) < TauCeti.compositeObj f₀ ψ₀ x_init := by
      rw [hseq.y_eq_proxGradStep 0]
      exact compositeObj_proxGradStep_lt_of_ne hψ₀_prop hψ₀_lsc hψ₀_conv hf₀_lip zero_lt_one
        (by norm_num) (by rw [hψ₀_eq]; exact EReal.coe_ne_top _) hy_ne_init
    have hx1_le_y := compositeObj_x_succ_le_y hseq hψ₀_prop hψ₀_lsc hψ₀_conv hf₀_lip zero_lt_one
      (by norm_num) 0
    intro heq; rw [mgproxTwoLevelIter_zero] at heq; rw [← heq] at hx1_le_y; linarith
  refine ⟨f₀, grad_f₀, g₀_coord, 1, Rbar, F₁, x_init, 0, one_pos, hx0_ne_x1, hxStar_min,
    mgproxTwoLevelStepExec_eq_self_of_isMinOn 1 Rbar 50 hf₀_conv (hf₀_lip.hasFDerivAt 0)
      (fun _ ↦ hconv_abs) one_pos zero_lt_one hF₁_sc hF₁_cont hxStar_min,
    fun k ↦ compositeObj_mgproxTwoLevelIter_sub_le_max_div_succ 1 Rbar F₁ 50 zero_lt_one
      hf₀_sc hf₀_lip (fun _ ↦ hconv_abs) zero_lt_one (by norm_num) hxStar_min x_init k⟩
end TwoLevelWitness
end ExecutableTwoLevelMGProx
end Papers.arxiv_2302_04077
end
end
