module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Oshin, Hassan Almubarak, Evangelos A.
   Theodorou, "Differentiable Robust Model Predictive Control", arXiv:2308.08426v3,
   https://arxiv.org/abs/2308.08426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08426.TubeMPC
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Relaxed Inverse Barrier Function and Differentiable Tube-Based MPC (DT-MPC)

Formalization of the quadratic Taylor-relaxed inverse barrier function $B_\alpha(\zeta)$ from
Section 2 and the Differentiable Tube-based Model Predictive Control (DT-MPC) architecture from
Section 4 of Oshin, Almubarak, and Theodorou, *Differentiable Robust Model Predictive Control*
(`arXiv:2308.08426v3`), verified under standard Lean axioms:

1. **Relaxed Inverse Barrier Function $B_\alpha(\zeta)$**: quadratic Taylor relaxation
   `relaxedInvBarrier α ζ`, explicit first and second derivatives (`relaxedInvBarrierDeriv`,
   `relaxedInvBarrierDeriv2`), strict positivity on `ℝ`, global $C^2$ (hence $C^1$) regularity,
   strict antitonicity, global convexity (`ConvexOn ℝ Set.univ`), and pointwise convergence to
   `1 / ζ` as `α → 0` (and `α → 0⁺`) for `0 < ζ`.
2. **Differentiable Tube-based MPC (DT-MPC)**: DBaS-partitioned cost `dbasPartitionedCost` (with
   safety-embedded trajectory cost identities
   `mpcTrajectoryCost_safetyEmbedded_eq_dbasPartitionedCost` and
   `ancillaryMpcCost_safetyEmbedded_eq_dbasPartitionedCost`), parameterized nominal and ancillary
   MPC optimality predicates (`IsDiffNominalMpcSolution`, `IsDiffAncillaryMpcSolution`), DT-MPC
   tracking-plus-barrier loss `dtMpcLoss`, explicit Fréchet derivative and Hilbert-space gradient
   on `DtMpcLossSpace`, parameterized bilevel DT-MPC loss `dtMpcParamLoss` with adjoint chain-rule
   gradients (`hasGradientAt_dtMpcParamLoss_ancillary`, `hasGradientAt_dtMpcParamLoss_coupled`),
   and closed-loop online Hilbert-gradient parameter adaptation rollout (`dtMpcStep`, `dtMpcIter`)
   on `(X × X) × (ΘBar × Θ)`.
3. **Concrete non-vacuity witnesses**: 1D and 2D Euclidean instantiations (`x_{k+1} = x_k + u_k`,
   `h(x) = 1 - ‖x‖^2`, `α = 1/10`, `γ = 1/2`, plus quadratic DT-MPC witnesses
   `exists_diffNominalMpcSolution_witness` and `exists_diffAncillaryMpcSolution_witness`) jointly
   certifying `relaxedInvBarrier`, geometric DBaS error decay, closed-ball tube invariance,
   differentiable nominal and ancillary MPC optimality, `dtMpcLoss` Hilbert gradients, and
   closed-loop `dtMpcIter` execution.

## Main declarations

- `Papers.arxiv_2308_08426.relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.relaxedInvBarrierDeriv`,
  `Papers.arxiv_2308_08426.relaxedInvBarrierDeriv2`,
  `Papers.arxiv_2308_08426.relaxedInvBarrier_pos`,
  `Papers.arxiv_2308_08426.hasDerivAt_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.hasDerivAt_relaxedInvBarrierDeriv`,
  `Papers.arxiv_2308_08426.continuous_relaxedInvBarrierDeriv2`,
  `Papers.arxiv_2308_08426.contDiff_two_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.contDiff_one_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.strictAnti_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.convexOn_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.tendsto_relaxedInvBarrier_nhds_zero`,
  `Papers.arxiv_2308_08426.tendsto_relaxedInvBarrier_nhdsWithin_zero`.
- `Papers.arxiv_2308_08426.dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.mpcTrajectoryCost_safetyEmbedded_eq_dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost_safetyEmbedded_eq_dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.IsDiffNominalMpcSolution`,
  `Papers.arxiv_2308_08426.IsDiffAncillaryMpcSolution`,
  `Papers.arxiv_2308_08426.dtMpcLoss`, `Papers.arxiv_2308_08426.DtMpcLossSpace`,
  `Papers.arxiv_2308_08426.dtMpcLossUncurried`, `Papers.arxiv_2308_08426.dtMpcLossGrad`,
  `Papers.arxiv_2308_08426.hasFDerivAt_dtMpcLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcLoss`,
  `Papers.arxiv_2308_08426.dtMpcParamLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcParamLoss_ancillary`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcParamLoss_coupled`,
  `Papers.arxiv_2308_08426.dtMpcStep`, `Papers.arxiv_2308_08426.dtMpcIter`.
- `Papers.arxiv_2308_08426.exists_diffNominalMpcSolution_witness`,
  `Papers.arxiv_2308_08426.exists_diffAncillaryMpcSolution_witness`,
  `Papers.arxiv_2308_08426.exists_barrier_tube_mpc_1d_witness`,
  `Papers.arxiv_2308_08426.exists_barrier_tube_mpc_2d_witness`.

## Source correspondence

In `sections/2_tube_mpc.tex` and `sections/4_dt_mpc.tex`:
- : `Papers.arxiv_2308_08426.relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.relaxedInvBarrier_pos`,
  `Papers.arxiv_2308_08426.contDiff_two_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.contDiff_one_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.strictAnti_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.convexOn_relaxedInvBarrier`,
  `Papers.arxiv_2308_08426.tendsto_relaxedInvBarrier_nhds_zero`,
  `Papers.arxiv_2308_08426.tendsto_relaxedInvBarrier_nhdsWithin_zero`.
- , :
  `Papers.arxiv_2308_08426.dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.mpcTrajectoryCost_safetyEmbedded_eq_dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.ancillaryMpcCost_safetyEmbedded_eq_dbasPartitionedCost`,
  `Papers.arxiv_2308_08426.IsDiffNominalMpcSolution`,
  `Papers.arxiv_2308_08426.IsDiffAncillaryMpcSolution`,
  `Papers.arxiv_2308_08426.exists_diffNominalMpcSolution_witness`,
  `Papers.arxiv_2308_08426.exists_diffAncillaryMpcSolution_witness`.
- : `Papers.arxiv_2308_08426.dtMpcLoss`,
  `Papers.arxiv_2308_08426.DtMpcLossSpace`, `Papers.arxiv_2308_08426.dtMpcLossUncurried`,
  `Papers.arxiv_2308_08426.dtMpcLossGrad`, `Papers.arxiv_2308_08426.hasFDerivAt_dtMpcLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcLoss`,
  `Papers.arxiv_2308_08426.dtMpcParamLoss`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcParamLoss_ancillary`,
  `Papers.arxiv_2308_08426.hasGradientAt_dtMpcParamLoss_coupled`.
- : `Papers.arxiv_2308_08426.dtMpcStep`,
  `Papers.arxiv_2308_08426.dtMpcIter`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_08426

open PaperLib
open scoped Gradient RealInnerProductSpace Topology

/-! ## Part 1: Relaxed Inverse Barrier Function -/

section RelaxedInverseBarrier

/-- Relaxed inverse barrier function $B_\alpha(\zeta)$, equal to $1/\zeta$ for $\zeta \ge \alpha$
and to its second-order Taylor polynomial around $\alpha$ for $\zeta < \alpha$. -/
noncomputable def relaxedInvBarrier (α ζ : ℝ) : ℝ :=
  if α ≤ ζ then 1 / ζ else 1 / α - (ζ - α) / α ^ 2 + (ζ - α) ^ 2 / α ^ 3

theorem relaxedInvBarrier_def (α ζ : ℝ) :
    relaxedInvBarrier α ζ =
      if α ≤ ζ then 1 / ζ else 1 / α - (ζ - α) / α ^ 2 + (ζ - α) ^ 2 / α ^ 3 := rfl
@[simp, grind =] lemma relaxedInvBarrier_of_le {α ζ : ℝ} (h : α ≤ ζ) :
    relaxedInvBarrier α ζ = 1 / ζ := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
@[simp, grind =] lemma relaxedInvBarrier_of_lt {α ζ : ℝ} (h : ζ < α) :
    relaxedInvBarrier α ζ = 1 / α - (ζ - α) / α ^ 2 + (ζ - α) ^ 2 / α ^ 3 :=
  ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt h h').elim

/-- First derivative formula for `relaxedInvBarrier α`. -/
noncomputable def relaxedInvBarrierDeriv (α ζ : ℝ) : ℝ :=
  if α ≤ ζ then -1 / ζ ^ 2 else -1 / α ^ 2 + 2 * (ζ - α) / α ^ 3

theorem relaxedInvBarrierDeriv_def (α ζ : ℝ) :
    relaxedInvBarrierDeriv α ζ =
      if α ≤ ζ then -1 / ζ ^ 2 else -1 / α ^ 2 + 2 * (ζ - α) / α ^ 3 := rfl
@[simp, grind =] lemma relaxedInvBarrierDeriv_of_le {α ζ : ℝ} (h : α ≤ ζ) :
    relaxedInvBarrierDeriv α ζ = -1 / ζ ^ 2 := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
@[simp, grind =] lemma relaxedInvBarrierDeriv_of_lt {α ζ : ℝ} (h : ζ < α) :
    relaxedInvBarrierDeriv α ζ = -1 / α ^ 2 + 2 * (ζ - α) / α ^ 3 :=
  ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt h h').elim

/-- Second derivative formula for `relaxedInvBarrier α`. -/
noncomputable def relaxedInvBarrierDeriv2 (α ζ : ℝ) : ℝ :=
  if α ≤ ζ then 2 / ζ ^ 3 else 2 / α ^ 3

theorem relaxedInvBarrierDeriv2_def (α ζ : ℝ) :
    relaxedInvBarrierDeriv2 α ζ = if α ≤ ζ then 2 / ζ ^ 3 else 2 / α ^ 3 := rfl
@[simp, grind =] lemma relaxedInvBarrierDeriv2_of_le {α ζ : ℝ} (h : α ≤ ζ) :
    relaxedInvBarrierDeriv2 α ζ = 2 / ζ ^ 3 := ite_eq_left_iff.mpr fun h' ↦ (h' h).elim
@[simp, grind =] lemma relaxedInvBarrierDeriv2_of_lt {α ζ : ℝ} (h : ζ < α) :
    relaxedInvBarrierDeriv2 α ζ = 2 / α ^ 3 :=
  ite_eq_right_iff.mpr fun h' ↦ (not_le_of_gt h h').elim

/-- Positivity of the relaxed inverse barrier for every `ζ : ℝ` whenever `0 < α`. -/
theorem relaxedInvBarrier_pos {α : ℝ} (hα : 0 < α) (ζ : ℝ) : 0 < relaxedInvBarrier α ζ := by
  by_cases h : α ≤ ζ
  · rw [relaxedInvBarrier_of_le h]; exact one_div_pos.mpr (lt_of_lt_of_le hα h)
  · rw [relaxedInvBarrier_of_lt (lt_of_not_ge h), show 1 / α - (ζ - α) / α ^ 2 +
        (ζ - α) ^ 2 / α ^ 3 = ((ζ - 3 / 2 * α) ^ 2 + 3 / 4 * α ^ 2) / α ^ 3 by
      field_simp [hα.ne']; ring]
    exact div_pos (by nlinarith [sq_nonneg (ζ - 3 / 2 * α), sq_pos_of_pos hα]) (pow_pos hα 3)

private lemma hasDerivAt_relaxedQuad (α ζ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / α - (t - α) / α ^ 2 + (t - α) ^ 2 / α ^ 3)
      (-1 / α ^ 2 + 2 * (ζ - α) / α ^ 3) ζ := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - α) / α ^ 2) (1 / α ^ 2) ζ := by
    simpa using ((hasDerivAt_id ζ).sub_const α).div_const (α ^ 2)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t - α) ^ 2 / α ^ 3) (2 * (ζ - α) / α ^ 3) ζ := by
    simpa [mul_one, pow_one] using (((hasDerivAt_id ζ).sub_const α).pow 2).div_const (α ^ 3)
  exact (((hasDerivAt_const ζ (1 / α)).sub h1).add h2).congr_deriv (by ring)

private lemma hasDerivAt_relaxedLin (α ζ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -1 / α ^ 2 + 2 * (t - α) / α ^ 3) (2 / α ^ 3) ζ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (t - α) / α ^ 3) (2 / α ^ 3) ζ := by
    simpa using (((hasDerivAt_id ζ).sub_const α).const_mul 2).div_const (α ^ 3)
  exact ((hasDerivAt_const ζ (-1 / α ^ 2)).add hlin).congr_deriv (by ring)

private lemma hasDerivAt_relaxedInvBarrier_ge {α ζ : ℝ} (hα : 0 < α) (hζ : α < ζ) :
    HasDerivAt (relaxedInvBarrier α) (relaxedInvBarrierDeriv α ζ) ζ := by
  have heq : relaxedInvBarrier α =ᶠ[𝓝 ζ] fun t ↦ t⁻¹ := by
    filter_upwards [eventually_gt_nhds hζ] with t ht; rw [relaxedInvBarrier_of_le ht.le, one_div]
  refine ((hasDerivAt_inv (hα.trans hζ).ne').congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [relaxedInvBarrierDeriv, hζ.le, ↓reduceIte]; ring

private lemma hasDerivAt_relaxedInvBarrier_lt {α ζ : ℝ} (hζ : ζ < α) :
    HasDerivAt (relaxedInvBarrier α) (relaxedInvBarrierDeriv α ζ) ζ := by
  have heq : relaxedInvBarrier α =ᶠ[𝓝 ζ]
      fun t ↦ 1 / α - (t - α) / α ^ 2 + (t - α) ^ 2 / α ^ 3 := by
    filter_upwards [eventually_lt_nhds hζ] with t ht; exact relaxedInvBarrier_of_lt ht
  exact ((hasDerivAt_relaxedQuad α ζ).congr_of_eventuallyEq heq).congr_deriv
    (by simp [relaxedInvBarrierDeriv, not_le.mpr hζ])

private lemma hasDerivAt_relaxedInvBarrier_eq {α : ℝ} (hα : 0 < α) :
    HasDerivAt (relaxedInvBarrier α) (relaxedInvBarrierDeriv α α) α := by
  have hr : HasDerivWithinAt (relaxedInvBarrier α) (-1 / α ^ 2) (Set.Ici α) α := by
    refine ((hasDerivAt_inv hα.ne').hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_).congr_deriv (by ring)
    · rw [relaxedInvBarrier_of_le ht, one_div]
    · rw [relaxedInvBarrier_of_le le_rfl, one_div]
  have hl : HasDerivWithinAt (relaxedInvBarrier α) (-1 / α ^ 2) (Set.Iic α) α := by
    refine ((hasDerivAt_relaxedQuad α α).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_).congr_deriv
      (by ring)
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [relaxedInvBarrier_of_le le_rfl]; ring
      · exact relaxedInvBarrier_of_lt hlt
    · rw [relaxedInvBarrier_of_le le_rfl]; ring
  have hunion := hl.union hr
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hunion.congr_deriv (by simp [relaxedInvBarrierDeriv])

/-- Explicit first derivative of `relaxedInvBarrier α` at every `ζ : ℝ` for `0 < α`. -/
theorem hasDerivAt_relaxedInvBarrier {α : ℝ} (hα : 0 < α) (ζ : ℝ) :
    HasDerivAt (relaxedInvBarrier α) (relaxedInvBarrierDeriv α ζ) ζ := by
  rcases lt_trichotomy ζ α with hlt | rfl | hgt
  · exact hasDerivAt_relaxedInvBarrier_lt hlt
  · exact hasDerivAt_relaxedInvBarrier_eq hα
  · exact hasDerivAt_relaxedInvBarrier_ge hα hgt

private lemma hasDerivAt_relaxedInvBarrierDeriv_ge {α ζ : ℝ} (hα : 0 < α) (hζ : α < ζ) :
    HasDerivAt (relaxedInvBarrierDeriv α) (relaxedInvBarrierDeriv2 α ζ) ζ := by
  have hζ_pos : 0 < ζ := hα.trans hζ
  have heq : relaxedInvBarrierDeriv α =ᶠ[𝓝 ζ] fun t ↦ -(t ^ 2)⁻¹ := by
    filter_upwards [eventually_gt_nhds hζ] with t ht
    simp only [relaxedInvBarrierDeriv, ht.le, ↓reduceIte]; ring
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * ζ) ζ := by simpa [pow_one] using hasDerivAt_pow 2 ζ
  refine (((hsq.inv (pow_ne_zero 2 hζ_pos.ne')).neg).congr_of_eventuallyEq heq).congr_deriv ?_
  simp only [relaxedInvBarrierDeriv2, hζ.le, ↓reduceIte]; field_simp [hζ_pos.ne']

private lemma hasDerivAt_relaxedInvBarrierDeriv_lt {α ζ : ℝ} (hζ : ζ < α) :
    HasDerivAt (relaxedInvBarrierDeriv α) (relaxedInvBarrierDeriv2 α ζ) ζ := by
  have heq : relaxedInvBarrierDeriv α =ᶠ[𝓝 ζ] fun t ↦ -1 / α ^ 2 + 2 * (t - α) / α ^ 3 := by
    filter_upwards [eventually_lt_nhds hζ] with t ht
    simp only [relaxedInvBarrierDeriv, not_le.mpr ht, ↓reduceIte]
  exact ((hasDerivAt_relaxedLin α ζ).congr_of_eventuallyEq heq).congr_deriv
    (by simp [relaxedInvBarrierDeriv2, not_le.mpr hζ])

private lemma hasDerivAt_relaxedInvBarrierDeriv_eq {α : ℝ} (hα : 0 < α) :
    HasDerivAt (relaxedInvBarrierDeriv α) (relaxedInvBarrierDeriv2 α α) α := by
  have hr : HasDerivWithinAt (relaxedInvBarrierDeriv α) (2 / α ^ 3) (Set.Ici α) α := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * α) α := by
      simpa [pow_one] using hasDerivAt_pow 2 α
    have hd := (hsq.inv (pow_ne_zero 2 hα.ne')).neg.hasDerivWithinAt (s := Set.Ici α)
    refine (hd.congr (fun t ht ↦ ?_) ?_).congr_deriv (by field_simp [hα.ne'])
    · have hle : α ≤ t := ht
      simp only [relaxedInvBarrierDeriv, hle, ↓reduceIte, Pi.neg_apply, Pi.inv_apply]; ring
    · simp only [relaxedInvBarrierDeriv, le_rfl, ↓reduceIte, Pi.neg_apply, Pi.inv_apply]; ring
  have hl : HasDerivWithinAt (relaxedInvBarrierDeriv α) (2 / α ^ 3) (Set.Iic α) α := by
    refine (hasDerivAt_relaxedLin α α).hasDerivWithinAt.congr (fun t ht ↦ ?_) ?_
    · rcases eq_or_lt_of_le ht with rfl | hlt
      · simp only [relaxedInvBarrierDeriv, le_rfl, ↓reduceIte]; ring
      · simp only [relaxedInvBarrierDeriv, not_le.mpr hlt, ↓reduceIte]
    · simp only [relaxedInvBarrierDeriv, le_rfl, ↓reduceIte]; ring
  have hunion := hl.union hr
  rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hunion.congr_deriv (by simp [relaxedInvBarrierDeriv2])

/-- Explicit second derivative of `relaxedInvBarrier α` at every `ζ : ℝ` for `0 < α`. -/
theorem hasDerivAt_relaxedInvBarrierDeriv {α : ℝ} (hα : 0 < α) (ζ : ℝ) :
    HasDerivAt (relaxedInvBarrierDeriv α) (relaxedInvBarrierDeriv2 α ζ) ζ := by
  rcases lt_trichotomy ζ α with hlt | rfl | hgt
  · exact hasDerivAt_relaxedInvBarrierDeriv_lt hlt
  · exact hasDerivAt_relaxedInvBarrierDeriv_eq hα
  · exact hasDerivAt_relaxedInvBarrierDeriv_ge hα hgt

/-- Continuity of the second derivative `relaxedInvBarrierDeriv2 α` for `0 < α`. -/
theorem continuous_relaxedInvBarrierDeriv2 {α : ℝ} (hα : 0 < α) :
    Continuous (relaxedInvBarrierDeriv2 α) := by
  have hc1 : ContinuousOn (fun t : ℝ ↦ 2 / t ^ 3) {t | α ≤ t} := fun t ht ↦
    (continuousAt_const.div (continuous_pow 3).continuousAt
      (pow_ne_zero 3 (lt_of_lt_of_le hα ht).ne')).continuousWithinAt
  exact continuous_if_le continuous_const continuous_id hc1 continuous_const.continuousOn
    (fun t ht ↦ by rw [ht])

/-- `relaxedInvBarrier α` is $C^2$ on `ℝ` whenever `0 < α`. -/
theorem contDiff_two_relaxedInvBarrier {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 2 (relaxedInvBarrier α) := by
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun ζ ↦ (hasDerivAt_relaxedInvBarrier hα ζ).differentiableAt, by simp, ?_⟩
  rw [funext fun ζ ↦ (hasDerivAt_relaxedInvBarrier hα ζ).deriv,
    show ((1 : ℕ∞) : WithTop ℕ∞) = 1 from rfl, contDiff_one_iff_deriv]
  refine ⟨fun ζ ↦ (hasDerivAt_relaxedInvBarrierDeriv hα ζ).differentiableAt, ?_⟩
  rw [funext fun ζ ↦ (hasDerivAt_relaxedInvBarrierDeriv hα ζ).deriv]
  exact continuous_relaxedInvBarrierDeriv2 hα

/-- `relaxedInvBarrier α` is $C^1$ on `ℝ` whenever `0 < α`. -/
theorem contDiff_one_relaxedInvBarrier {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (relaxedInvBarrier α) :=
  (contDiff_two_relaxedInvBarrier hα).of_le (by decide)

/-- Strict antitonicity of `relaxedInvBarrier α` on `ℝ` whenever `0 < α`. -/
theorem strictAnti_relaxedInvBarrier {α : ℝ} (hα : 0 < α) :
    StrictAnti (relaxedInvBarrier α) := by
  refine strictAnti_of_deriv_neg fun ζ ↦ ?_
  rw [(hasDerivAt_relaxedInvBarrier hα ζ).deriv, relaxedInvBarrierDeriv]
  split_ifs with h
  · exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (lt_of_lt_of_le hα h))
  · have hlt : ζ < α := lt_of_not_ge h
    linarith [div_neg_of_neg_of_pos (show (-1 : ℝ) < 0 by norm_num) (sq_pos_of_pos hα),
      div_neg_of_neg_of_pos (show 2 * (ζ - α) < 0 by linarith) (pow_pos hα 3)]

/-- Global convexity of `relaxedInvBarrier α` on `ℝ` whenever `0 < α`. -/
theorem convexOn_relaxedInvBarrier {α : ℝ} (hα : 0 < α) :
    ConvexOn ℝ Set.univ (relaxedInvBarrier α) := by
  have hd1 : deriv (relaxedInvBarrier α) = relaxedInvBarrierDeriv α :=
    funext fun ζ ↦ (hasDerivAt_relaxedInvBarrier hα ζ).deriv
  refine convexOn_univ_of_deriv2_nonneg
    (fun ζ ↦ (hasDerivAt_relaxedInvBarrier hα ζ).differentiableAt)
    (by rw [hd1]; exact fun ζ ↦ (hasDerivAt_relaxedInvBarrierDeriv hα ζ).differentiableAt)
    fun ζ ↦ ?_
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd1,
    (hasDerivAt_relaxedInvBarrierDeriv hα ζ).deriv, relaxedInvBarrierDeriv2]
  split_ifs with h
  · exact div_nonneg (by norm_num) (pow_nonneg (lt_of_lt_of_le hα h).le 3)
  · exact div_nonneg (by norm_num) (pow_nonneg hα.le 3)

/-- Two-sided pointwise convergence of the relaxed inverse barrier to `1 / ζ` as `α → 0`
whenever `0 < ζ`. -/
theorem tendsto_relaxedInvBarrier_nhds_zero {ζ : ℝ} (hζ : 0 < ζ) :
    Filter.Tendsto (fun α ↦ relaxedInvBarrier α ζ) (𝓝 0) (𝓝 (1 / ζ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_nhds hζ] with α hα
  exact (relaxedInvBarrier_of_le hα.le).symm

/-- Right-hand pointwise convergence of the relaxed inverse barrier to `1 / ζ` as `α → 0⁺`
whenever `0 < ζ`. -/
theorem tendsto_relaxedInvBarrier_nhdsWithin_zero {ζ : ℝ} (hζ : 0 < ζ) :
    Filter.Tendsto (fun α ↦ relaxedInvBarrier α ζ) (𝓝[>] 0) (𝓝 (1 / ζ)) :=
  tendsto_nhdsWithin_of_tendsto_nhds (tendsto_relaxedInvBarrier_nhds_zero hζ)

end RelaxedInverseBarrier

/-! ## Part 2: Differentiable Tube-Based MPC (DT-MPC) -/

section DiffTubeMpc

section
variable {X U Θ : Type*}

/-- DBaS-partitioned cost $\hat{J} = J + q_b \sum_{k=0}^{N} b_k^2$. -/
def dbasPartitionedCost {N : ℕ} (J : ℝ) (qb : ℝ) (b : Fin (N + 1) → ℝ) : ℝ :=
  J + qb * ∑ k : Fin (N + 1), (b k) ^ 2

theorem dbasPartitionedCost_def {N : ℕ} (J : ℝ) (qb : ℝ) (b : Fin (N + 1) → ℝ) :
    dbasPartitionedCost J qb b = J + qb * ∑ k : Fin (N + 1), (b k) ^ 2 := rfl
@[simp, grind =] lemma dbasPartitionedCost_apply {N : ℕ} (J : ℝ) (qb : ℝ) (b : Fin (N + 1) → ℝ) :
    dbasPartitionedCost J qb b = J + qb * ∑ k : Fin (N + 1), (b k) ^ 2 := rfl

/-- Differentiable nominal MPC optimality predicate parameterized by `θBar : Θ`. -/
def IsDiffNominalMpcSolution (ℓBar : X → U → Θ → ℝ) (φBar : X → Θ → ℝ) (f : X → U → Θ → X)
    (𝕏Bar : Θ → Set X) (𝕌 : Set U) (N : ℕ) (θBar : Θ) (xBar₀ : X) (uBar : ℕ → U) : Prop :=
  IsNominalMpcSolution (fun x u ↦ ℓBar x u θBar) (fun x ↦ φBar x θBar)
    (fun x u ↦ f x u θBar) (𝕏Bar θBar) 𝕌 N xBar₀ uBar

theorem isDiffNominalMpcSolution_def (ℓBar : X → U → Θ → ℝ) (φBar : X → Θ → ℝ)
    (f : X → U → Θ → X) (𝕏Bar : Θ → Set X) (𝕌 : Set U) (N : ℕ)
    (θBar : Θ) (xBar₀ : X) (uBar : ℕ → U) :
    IsDiffNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 N θBar xBar₀ uBar =
      IsNominalMpcSolution (fun x u ↦ ℓBar x u θBar) (fun x ↦ φBar x θBar)
        (fun x u ↦ f x u θBar) (𝕏Bar θBar) 𝕌 N xBar₀ uBar := rfl
@[simp, grind =]
lemma isDiffNominalMpcSolution_iff {ℓBar : X → U → Θ → ℝ} {φBar : X → Θ → ℝ}
    {f : X → U → Θ → X} {𝕏Bar : Θ → Set X} {𝕌 : Set U} {N : ℕ}
    {θBar : Θ} {xBar₀ : X} {uBar : ℕ → U} :
    IsDiffNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 N θBar xBar₀ uBar ↔
      IsNominalMpcSolution (fun x u ↦ ℓBar x u θBar) (fun x ↦ φBar x θBar)
        (fun x u ↦ f x u θBar) (𝕏Bar θBar) 𝕌 N xBar₀ uBar := Iff.rfl

/-- Differentiable ancillary MPC optimality predicate parameterized by `θ : Θ` on the
safety-embedded state space (without explicit state constraints). -/
def IsDiffAncillaryMpcSolution (ℓ : X → U → X → U → Θ → ℝ) (φ : X → X → Θ → ℝ)
    (f : X → U → Θ → X) (𝕌 : Set U) (N : ℕ) (θ : Θ)
    (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (uStar : ℕ → U) : Prop :=
  IsAncillaryMpcSolution (fun x u xb ub ↦ ℓ x u xb ub θ) (fun x xb ↦ φ x xb θ)
    (fun x u ↦ f x u θ) Set.univ 𝕌 N xBar uBar x₀ uStar

theorem isDiffAncillaryMpcSolution_def (ℓ : X → U → X → U → Θ → ℝ) (φ : X → X → Θ → ℝ)
    (f : X → U → Θ → X) (𝕌 : Set U) (N : ℕ) (θ : Θ)
    (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (uStar : ℕ → U) :
    IsDiffAncillaryMpcSolution ℓ φ f 𝕌 N θ xBar uBar x₀ uStar =
      IsAncillaryMpcSolution (fun x u xb ub ↦ ℓ x u xb ub θ) (fun x xb ↦ φ x xb θ)
        (fun x u ↦ f x u θ) Set.univ 𝕌 N xBar uBar x₀ uStar := rfl
@[simp, grind =]
lemma isDiffAncillaryMpcSolution_iff {ℓ : X → U → X → U → Θ → ℝ} {φ : X → X → Θ → ℝ}
    {f : X → U → Θ → X} {𝕌 : Set U} {N : ℕ} {θ : Θ}
    {xBar : ℕ → X} {uBar : ℕ → U} {x₀ : X} {uStar : ℕ → U} :
    IsDiffAncillaryMpcSolution ℓ φ f 𝕌 N θ xBar uBar x₀ uStar ↔
      IsAncillaryMpcSolution (fun x u xb ub ↦ ℓ x u xb ub θ) (fun x xb ↦ φ x xb θ)
        (fun x u ↦ f x u θ) Set.univ 𝕌 N xBar uBar x₀ uStar := Iff.rfl

end

/-- Nominal MPC cost on the safety-embedded dynamics `safetyEmbeddedStep` with quadratic DBaS
penalty $q_b b_k^2$ equals `dbasPartitionedCost` applied to the base trajectory cost. -/
theorem mpcTrajectoryCost_safetyEmbedded_eq_dbasPartitionedCost {X U : Type*}
    (ℓ : X → U → ℝ) (φ : X → ℝ) (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ)
    (γ qb : ℝ) (N : ℕ) (x₀ : X) (b₀ : ℝ) (u : ℕ → U) :
    let r := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u
    mpcTrajectoryCost (fun xb u' ↦ ℓ xb.1 u' + qb * xb.2 ^ 2)
      (fun xb ↦ φ xb.1 + qb * xb.2 ^ 2) (safetyEmbeddedStep f h B γ) N (x₀, b₀) u =
      dbasPartitionedCost (mpcTrajectoryCost ℓ φ f N x₀ u) qb
        (fun k : Fin (N + 1) ↦ (r k.1).2) := by
  intro r
  have hsum : (∑ k : Fin (N + 1), (r k.1).2 ^ 2) =
      (∑ k ∈ Finset.range N, (r k).2 ^ 2) + (r N).2 ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (r k).2 ^ 2) (N + 1), Finset.sum_range_succ]
  rw [mpcTrajectoryCost_def, mpcTrajectoryCost_def, dbasPartitionedCost_def, hsum]
  dsimp only [r]
  simp only [safetyEmbedded_rollout_fst, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Ancillary MPC cost on the safety-embedded dynamics `safetyEmbeddedStep` tracking
`(xBar k, 0)` with quadratic DBaS penalty $q_b b_k^2$ equals `dbasPartitionedCost` applied to the
base ancillary tracking cost. -/
theorem ancillaryMpcCost_safetyEmbedded_eq_dbasPartitionedCost {X U : Type*}
    (ℓ : X → U → X → U → ℝ) (φ : X → X → ℝ) (f : X → U → X) (h : X → ℝ) (B : ℝ → ℝ)
    (γ qb : ℝ) (N : ℕ) (xBar : ℕ → X) (uBar : ℕ → U) (x₀ : X) (b₀ : ℝ) (u : ℕ → U) :
    let r := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u
    ancillaryMpcCost (fun xb u' xB uB ↦ ℓ xb.1 u' xB.1 uB + qb * xb.2 ^ 2)
      (fun xb xB ↦ φ xb.1 xB.1 + qb * xb.2 ^ 2) (safetyEmbeddedStep f h B γ) N
      (fun k ↦ (xBar k, 0)) uBar (x₀, b₀) u =
      dbasPartitionedCost (ancillaryMpcCost ℓ φ f N xBar uBar x₀ u) qb
        (fun k : Fin (N + 1) ↦ (r k.1).2) := by
  intro r
  have hsum : (∑ k : Fin (N + 1), (r k.1).2 ^ 2) =
      (∑ k ∈ Finset.range N, (r k).2 ^ 2) + (r N).2 ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (r k).2 ^ 2) (N + 1), Finset.sum_range_succ]
  rw [ancillaryMpcCost_def, ancillaryMpcCost_def, dbasPartitionedCost_def, hsum]
  dsimp only [r]
  simp only [safetyEmbedded_rollout_fst, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private lemma norm_sq_add_weighted_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : ℝ) (hc : 0 < 1 + c) (v w : E) :
    ‖v‖ ^ 2 + c * ‖v - w‖ ^ 2 =
      (1 + c) * ‖v - (c / (1 + c)) • w‖ ^ 2 + (c / (1 + c)) * ‖w‖ ^ 2 := by
  have hne : (1 + c) ≠ 0 := hc.ne'
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs]
  field_simp [hne]
  ring

private lemma two_step_tracking_cost_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (w u0 u1 : E) :
    (‖-w‖ ^ 2 + ‖u0‖ ^ 2) + (‖u0 - w‖ ^ 2 + ‖u1‖ ^ 2) + ‖u0 + u1 - w‖ ^ 2 =
      (8 / 5 : ℝ) * ‖w‖ ^ 2 + (5 / 2 : ℝ) * ‖u0 - (3 / 5 : ℝ) • w‖ ^ 2 +
        2 * ‖u1 - (1 / 2 : ℝ) • (w - u0)‖ ^ 2 := by
  have h1 : ‖u1‖ ^ 2 + (1 : ℝ) * ‖u1 - (w - u0)‖ ^ 2 =
      2 * ‖u1 - (1 / 2 : ℝ) • (w - u0)‖ ^ 2 + (1 / 2 : ℝ) * ‖w - u0‖ ^ 2 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
      norm_sq_add_weighted_norm_sub_sq 1 (by norm_num) u1 (w - u0)
  have h2 : ‖u0‖ ^ 2 + (3 / 2 : ℝ) * ‖u0 - w‖ ^ 2 =
      (5 / 2 : ℝ) * ‖u0 - (3 / 5 : ℝ) • w‖ ^ 2 + (3 / 5 : ℝ) * ‖w‖ ^ 2 := by
    simpa [show (1 : ℝ) + 3 / 2 = 5 / 2 by norm_num,
      show (3 / 2 : ℝ) / (5 / 2) = 3 / 5 by norm_num] using
      norm_sq_add_weighted_norm_sub_sq (3 / 2) (by norm_num) u0 w
  have hrev : u0 + u1 - w = u1 - (w - u0) := by module
  rw [norm_neg, hrev]
  calc ‖w‖ ^ 2 + ‖u0‖ ^ 2 + (‖u0 - w‖ ^ 2 + ‖u1‖ ^ 2) + ‖u1 - (w - u0)‖ ^ 2
      = ‖w‖ ^ 2 + ‖u0‖ ^ 2 + ‖u0 - w‖ ^ 2 +
          (‖u1‖ ^ 2 + (1 : ℝ) * ‖u1 - (w - u0)‖ ^ 2) := by ring
    _ = ‖w‖ ^ 2 + (‖u0‖ ^ 2 + (3 / 2 : ℝ) * ‖u0 - w‖ ^ 2) +
          2 * ‖u1 - (1 / 2 : ℝ) • (w - u0)‖ ^ 2 := by
        rw [h1, norm_sub_rev w u0]; ring
    _ = (8 / 5 : ℝ) * ‖w‖ ^ 2 + (5 / 2 : ℝ) * ‖u0 - (3 / 5 : ℝ) • w‖ ^ 2 +
          2 * ‖u1 - (1 / 2 : ℝ) • (w - u0)‖ ^ 2 := by
        rw [h2]; ring

/-- Concrete 2D Euclidean non-vacuity producer for `IsDiffNominalMpcSolution`: tracking the
non-zero target `xTarget = (1, 0)` at `θBar = 1` from `xBar₀ = (1/2, 0)` under
`x_{k+1} = x_k + θBar • u_k`, parameterized quadratic cost
`ℓBar x u θBar = θBar * (‖x - xTarget‖^2 + ‖u‖^2)`, `φBar x θBar = θBar * ‖x - xTarget‖^2`,
tightened closed-ball state constraints `Metric.closedBall xTarget θBar`, bounded control set
`Metric.closedBall 0 1`, and horizon `N = 2` yields `xBar₀ ≠ 0`, `θBar ≠ 0`,
`IsDiffNominalMpcSolution`, and optimal cost `2 / 5`. -/
theorem exists_diffNominalMpcSolution_witness :
    let xTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θBar : ℝ := 1
    let xBar₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • xTarget
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then (3 / 10 : ℝ) • xTarget else if k = 1 then (1 / 10 : ℝ) • xTarget else 0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 2) := fun x u tb ↦ x + tb • u
    let ℓBar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x u tb ↦ tb * (‖x - xTarget‖ ^ 2 + ‖u‖ ^ 2)
    let φBar : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x tb ↦ tb * ‖x - xTarget‖ ^ 2
    let 𝕏Bar : ℝ → Set (EuclideanSpace ℝ (Fin 2)) := fun tb ↦ Metric.closedBall xTarget tb
    let 𝕌 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    xBar₀ ≠ 0 ∧ θBar ≠ 0 ∧
      IsDiffNominalMpcSolution ℓBar φBar f 𝕏Bar 𝕌 2 θBar xBar₀ uBar ∧
      mpcTrajectoryCost (fun x u ↦ ℓBar x u θBar) (fun x ↦ φBar x θBar)
        (fun x u ↦ f x u θBar) 2 xBar₀ uBar = 2 / 5 := by
  intro xTarget θBar xBar₀ uBar f ℓBar φBar 𝕏Bar 𝕌
  have hxBar₀ : xBar₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [xBar₀, xTarget] at hcoord
  have hθBar : θBar ≠ 0 := by norm_num [θBar]
  have hxTarget_sq : ‖xTarget‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xTarget, Fin.sum_univ_two]
  have hxTarget_norm : ‖xTarget‖ = 1 := by nlinarith [norm_nonneg xTarget]
  set w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • xTarget
  have hw_sq : ‖w‖ ^ 2 = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hxTarget_norm]; norm_num
  have hcost_formula : ∀ u : ℕ → EuclideanSpace ℝ (Fin 2),
      mpcTrajectoryCost (fun x u' ↦ ℓBar x u' θBar) (fun x ↦ φBar x θBar)
        (fun x u' ↦ f x u' θBar) 2 xBar₀ u =
        2 / 5 + (5 / 2 : ℝ) * ‖u 0 - (3 / 5 : ℝ) • w‖ ^ 2 +
          2 * ‖u 1 - (1 / 2 : ℝ) • (w - u 0)‖ ^ 2 := by
    intro u
    rw [mpcTrajectoryCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, f, ℓBar, φBar, θBar,
      one_smul, one_mul]
    have h0 : xBar₀ - xTarget = -w := by dsimp only [xBar₀, w]; module
    have h1 : xBar₀ + u 0 - xTarget = u 0 - w := by dsimp only [xBar₀, w]; module
    have h2 : xBar₀ + u 0 + u 1 - xTarget = u 0 + u 1 - w := by dsimp only [xBar₀, w]; module
    rw [h0, h1, h2, two_step_tracking_cost_eq, hw_sq]
    norm_num
  have huBar0 : uBar 0 = (3 / 5 : ℝ) • w := by
    dsimp only [uBar, w]; simp only [↓reduceIte]; module
  have huBar1 : uBar 1 = (1 / 2 : ℝ) • (w - uBar 0) := by
    rw [huBar0]; dsimp only [uBar, w]; simp only [one_ne_zero, ↓reduceIte]; module
  have hcost_opt : mpcTrajectoryCost (fun x u' ↦ ℓBar x u' θBar) (fun x ↦ φBar x θBar)
      (fun x u' ↦ f x u' θBar) 2 xBar₀ uBar = 2 / 5 := by
    rw [hcost_formula, huBar1, huBar0, sub_self, sub_self, norm_zero]
    norm_num
  have hadm : uBar ∈ admissibleControls (fun x u' ↦ f x u' θBar) (𝕏Bar θBar) 𝕌 2 xBar₀ := by
    rw [mem_admissibleControls_iff]
    refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rcases k with _ | _ | k
      · rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [uBar]
        rw [ite_eq_left_iff.mpr (by decide), norm_smul, Real.norm_eq_abs,
          abs_of_pos (by norm_num), hxTarget_norm]
        norm_num
      · rw [Metric.mem_closedBall, dist_zero_right]
        dsimp only [uBar]
        rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide), norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num), hxTarget_norm]
        norm_num
      · omega
    · rcases k with _ | _ | _ | k
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hd : Dynamics.stateRollout (fun _ x u' ↦ f x u' θBar) xBar₀ uBar 0 - xTarget =
            -(1 / 2 : ℝ) • xTarget := by
          simp only [Dynamics.stateRollout_zero, xBar₀]; module
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hxTarget_norm]
        norm_num
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hd : Dynamics.stateRollout (fun _ x u' ↦ f x u' θBar) xBar₀ uBar 1 - xTarget =
            -(1 / 5 : ℝ) • xTarget := by
          simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, f, θBar, one_smul,
            xBar₀, uBar, ↓reduceIte]
          module
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hxTarget_norm]
        norm_num
      · rw [Metric.mem_closedBall, dist_eq_norm]
        have hd : Dynamics.stateRollout (fun _ x u' ↦ f x u' θBar) xBar₀ uBar 2 - xTarget =
            -(1 / 10 : ℝ) • xTarget := by
          simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, f, θBar, one_smul,
            xBar₀, uBar, ↓reduceIte, one_ne_zero]
          module
        rw [hd, norm_smul, Real.norm_eq_abs, abs_of_neg (by norm_num), hxTarget_norm]
        norm_num
      · omega
  have hmin : ∀ u ∈ admissibleControls (fun x u' ↦ f x u' θBar) (𝕏Bar θBar) 𝕌 2 xBar₀,
      mpcTrajectoryCost (fun x u' ↦ ℓBar x u' θBar) (fun x ↦ φBar x θBar)
        (fun x u' ↦ f x u' θBar) 2 xBar₀ uBar ≤
        mpcTrajectoryCost (fun x u' ↦ ℓBar x u' θBar) (fun x ↦ φBar x θBar)
          (fun x u' ↦ f x u' θBar) 2 xBar₀ u := by
    intro u _
    rw [hcost_opt, hcost_formula]
    have hnn1 : 0 ≤ (5 / 2 : ℝ) * ‖u 0 - (3 / 5 : ℝ) • w‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ 2 * ‖u 1 - (1 / 2 : ℝ) • (w - u 0)‖ ^ 2 := by positivity
    linarith
  exact ⟨hxBar₀, hθBar, isDiffNominalMpcSolution_iff.mpr ⟨hadm, hmin⟩, hcost_opt⟩

/-- Concrete 2D Euclidean non-vacuity producer for `IsDiffAncillaryMpcSolution`: tracking the
non-zero nominal reference `xBar _ = xTarget = (1, 0)`, `uBar = 0` at `θ = 1` from perturbed
initial state `x₀ = (1/2, 0)` under `x_{k+1} = x_k + θ • u_k`, parameterized quadratic tracking
cost `ℓ x u xb ub θ = θ * (‖x - xb‖^2 + ‖u - ub‖^2)`, `φ x xb θ = θ * ‖x - xb‖^2`, bounded
control set `Metric.closedBall 0 1`, and horizon `N = 2` yields `x₀ ≠ 0`, `θ ≠ 0`,
`IsDiffAncillaryMpcSolution`, and optimal cost `2 / 5`. -/
theorem exists_diffAncillaryMpcSolution_witness :
    let xTarget : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let θ : ℝ := 1
    let xBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xTarget
    let uBar : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • xTarget
    let uStar : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
      if k = 0 then (3 / 10 : ℝ) • xTarget else if k = 1 then (1 / 10 : ℝ) • xTarget else 0
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ →
        EuclideanSpace ℝ (Fin 2) := fun x u t ↦ x + t • u
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x u xb ub t ↦ t * (‖x - xb‖ ^ 2 + ‖u - ub‖ ^ 2)
    let φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
      fun x xb t ↦ t * ‖x - xb‖ ^ 2
    let 𝕌 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    x₀ ≠ 0 ∧ θ ≠ 0 ∧
      IsDiffAncillaryMpcSolution ℓ φ f 𝕌 2 θ xBar uBar x₀ uStar ∧
      ancillaryMpcCost (fun x u xb ub ↦ ℓ x u xb ub θ) (fun x xb ↦ φ x xb θ)
        (fun x u ↦ f x u θ) 2 xBar uBar x₀ uStar = 2 / 5 := by
  intro xTarget θ xBar uBar x₀ uStar f ℓ φ 𝕌
  have hx₀ : x₀ ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [x₀, xTarget] at hcoord
  have hθ : θ ≠ 0 := by norm_num [θ]
  have hxTarget_sq : ‖xTarget‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [xTarget, Fin.sum_univ_two]
  have hxTarget_norm : ‖xTarget‖ = 1 := by nlinarith [norm_nonneg xTarget]
  set w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • xTarget
  have hw_sq : ‖w‖ ^ 2 = 1 / 4 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hxTarget_norm]; norm_num
  have hcost_formula : ∀ u : ℕ → EuclideanSpace ℝ (Fin 2),
      ancillaryMpcCost (fun x u' xb ub ↦ ℓ x u' xb ub θ) (fun x xb ↦ φ x xb θ)
        (fun x u' ↦ f x u' θ) 2 xBar uBar x₀ u =
        2 / 5 + (5 / 2 : ℝ) * ‖u 0 - (3 / 5 : ℝ) • w‖ ^ 2 +
          2 * ‖u 1 - (1 / 2 : ℝ) • (w - u 0)‖ ^ 2 := by
    intro u
    rw [ancillaryMpcCost_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, f, ℓ, φ, θ, xBar, uBar,
      one_smul, one_mul, sub_zero]
    have h0 : x₀ - xTarget = -w := by dsimp only [x₀, w]; module
    have h1 : x₀ + u 0 - xTarget = u 0 - w := by dsimp only [x₀, w]; module
    have h2 : x₀ + u 0 + u 1 - xTarget = u 0 + u 1 - w := by dsimp only [x₀, w]; module
    rw [h0, h1, h2, two_step_tracking_cost_eq, hw_sq]
    norm_num
  have huStar0 : uStar 0 = (3 / 5 : ℝ) • w := by
    dsimp only [uStar, w]; simp only [↓reduceIte]; module
  have huStar1 : uStar 1 = (1 / 2 : ℝ) • (w - uStar 0) := by
    rw [huStar0]; dsimp only [uStar, w]; simp only [one_ne_zero, ↓reduceIte]; module
  have hcost_opt : ancillaryMpcCost (fun x u' xb ub ↦ ℓ x u' xb ub θ) (fun x xb ↦ φ x xb θ)
      (fun x u' ↦ f x u' θ) 2 xBar uBar x₀ uStar = 2 / 5 := by
    rw [hcost_formula, huStar1, huStar0, sub_self, sub_self, norm_zero]
    norm_num
  have hadm : uStar ∈ admissibleControls (fun x u' ↦ f x u' θ) Set.univ 𝕌 2 x₀ := by
    rw [mem_admissibleControls_iff]
    refine ⟨fun k hk ↦ ?_, fun _ _ ↦ Set.mem_univ _⟩
    rcases k with _ | _ | k
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [uStar]
      rw [ite_eq_left_iff.mpr (by decide), norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num), hxTarget_norm]
      norm_num
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [uStar]
      rw [ite_eq_right_iff.mpr (by decide), ite_eq_left_iff.mpr (by decide), norm_smul,
        Real.norm_eq_abs, abs_of_pos (by norm_num), hxTarget_norm]
      norm_num
    · omega
  have hmin : ∀ u ∈ admissibleControls (fun x u' ↦ f x u' θ) Set.univ 𝕌 2 x₀,
      ancillaryMpcCost (fun x u' xb ub ↦ ℓ x u' xb ub θ) (fun x xb ↦ φ x xb θ)
        (fun x u' ↦ f x u' θ) 2 xBar uBar x₀ uStar ≤
        ancillaryMpcCost (fun x u' xb ub ↦ ℓ x u' xb ub θ) (fun x xb ↦ φ x xb θ)
          (fun x u' ↦ f x u' θ) 2 xBar uBar x₀ u := by
    intro u _
    rw [hcost_opt, hcost_formula]
    have hnn1 : 0 ≤ (5 / 2 : ℝ) * ‖u 0 - (3 / 5 : ℝ) • w‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ 2 * ‖u 1 - (1 / 2 : ℝ) • (w - u 0)‖ ^ 2 := by positivity
    linarith
  exact ⟨hx₀, hθ, isDiffAncillaryMpcSolution_iff.mpr ⟨hadm, hmin⟩, hcost_opt⟩

end DiffTubeMpc

section DtMpcLoss

/-- Uncurried `L²`-Hilbert-space domain for `dtMpcLoss`, combining the true trajectory `x`,
nominal trajectory `xBar`, and barrier trajectory `b` with the standard `L²` inner product. -/
abbrev DtMpcLossSpace (X : Type*) (N : ℕ) :=
  WithLp 2 (WithLp 2 (PiLp 2 (fun _ : Fin (N + 1) ↦ X) × PiLp 2 (fun _ : Fin (N + 1) ↦ X)) ×
    EuclideanSpace ℝ (Fin (N + 1)))

section Seminormed
variable {X : Type*} [SeminormedAddCommGroup X] {N : ℕ}

/-- DT-MPC tracking-plus-barrier loss
$L(\mathbf{x}, \bar{\mathbf{x}}, \mathbf{b}) = \sum_{k=0}^{N} \|x_k - \bar{x}_k\|^2 +
\sum_{k=0}^{N} b_k^2$. -/
def dtMpcLoss (x xBar : Fin (N + 1) → X) (b : Fin (N + 1) → ℝ) : ℝ :=
  (∑ k : Fin (N + 1), ‖x k - xBar k‖ ^ 2) + ∑ k : Fin (N + 1), (b k) ^ 2

theorem dtMpcLoss_def (x xBar : Fin (N + 1) → X) (b : Fin (N + 1) → ℝ) :
    dtMpcLoss x xBar b = (∑ k : Fin (N + 1), ‖x k - xBar k‖ ^ 2) + ∑ k : Fin (N + 1), (b k) ^ 2 :=
  rfl
@[simp, grind =] lemma dtMpcLoss_apply (x xBar : Fin (N + 1) → X) (b : Fin (N + 1) → ℝ) :
    dtMpcLoss x xBar b = (∑ k : Fin (N + 1), ‖x k - xBar k‖ ^ 2) + ∑ k : Fin (N + 1), (b k) ^ 2 :=
  rfl

/-- Nonnegativity of `dtMpcLoss`. -/
theorem dtMpcLoss_nonneg (x xBar : Fin (N + 1) → X) (b : Fin (N + 1) → ℝ) :
    0 ≤ dtMpcLoss x xBar b :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uncurried form of `dtMpcLoss` on the Hilbert product `DtMpcLossSpace X N`. -/
def dtMpcLossUncurried (z : DtMpcLossSpace X N) : ℝ :=
  dtMpcLoss (fun k ↦ (WithLp.ofLp (WithLp.ofLp z).1).1 k)
    (fun k ↦ (WithLp.ofLp (WithLp.ofLp z).1).2 k) (fun k ↦ (WithLp.ofLp z).2 k)

theorem dtMpcLossUncurried_def (z : DtMpcLossSpace X N) :
    dtMpcLossUncurried z =
      dtMpcLoss (fun k ↦ (WithLp.ofLp (WithLp.ofLp z).1).1 k)
        (fun k ↦ (WithLp.ofLp (WithLp.ofLp z).1).2 k) (fun k ↦ (WithLp.ofLp z).2 k) := rfl
@[simp, grind =]
lemma dtMpcLossUncurried_apply (x xBar : PiLp 2 (fun _ : Fin (N + 1) ↦ X))
    (b : EuclideanSpace ℝ (Fin (N + 1))) :
    dtMpcLossUncurried (WithLp.toLp 2 (WithLp.toLp 2 (x, xBar), b)) =
      dtMpcLoss (fun k ↦ x k) (fun k ↦ xBar k) (fun k ↦ b k) := rfl

end Seminormed

/-- Explicit gradient vector of `dtMpcLossUncurried` at `z = ((x, xBar), b)`:
`(2 (x - xBar), -2 (x - xBar), 2 b)`. -/
def dtMpcLossGrad {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}
    (z : DtMpcLossSpace X N) : DtMpcLossSpace X N :=
  WithLp.toLp 2
    (WithLp.toLp 2
      ((2 : ℝ) • ((WithLp.ofLp (WithLp.ofLp z).1).1 - (WithLp.ofLp (WithLp.ofLp z).1).2),
       (-2 : ℝ) • ((WithLp.ofLp (WithLp.ofLp z).1).1 - (WithLp.ofLp (WithLp.ofLp z).1).2)),
     (2 : ℝ) • (WithLp.ofLp z).2)

theorem dtMpcLossGrad_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}
    (z : DtMpcLossSpace X N) :
    dtMpcLossGrad z =
      WithLp.toLp 2
        (WithLp.toLp 2
          ((2 : ℝ) • ((WithLp.ofLp (WithLp.ofLp z).1).1 - (WithLp.ofLp (WithLp.ofLp z).1).2),
           (-2 : ℝ) • ((WithLp.ofLp (WithLp.ofLp z).1).1 - (WithLp.ofLp (WithLp.ofLp z).1).2)),
         (2 : ℝ) • (WithLp.ofLp z).2) := rfl
@[simp, grind =]
lemma dtMpcLossGrad_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {N : ℕ}
    (x xBar : PiLp 2 (fun _ : Fin (N + 1) ↦ X)) (b : EuclideanSpace ℝ (Fin (N + 1))) :
    dtMpcLossGrad (WithLp.toLp 2 (WithLp.toLp 2 (x, xBar), b)) =
      WithLp.toLp 2
        (WithLp.toLp 2 ((2 : ℝ) • (x - xBar), (-2 : ℝ) • (x - xBar)), (2 : ℝ) • b) := rfl

/-- Explicit Fréchet derivative of `dtMpcLossUncurried` on a real inner product space `X`:
$D L(z)(v) = \langle \nabla L(z), v \rangle_{L^2}$. -/
theorem hasFDerivAt_dtMpcLoss {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {N : ℕ} (z : DtMpcLossSpace X N) :
    HasFDerivAt (dtMpcLossUncurried (X := X) (N := N)) (innerSL ℝ (dtMpcLossGrad z)) z := by
  let p₁ : DtMpcLossSpace X N →L[ℝ]
      WithLp 2 (PiLp 2 (fun _ : Fin (N + 1) ↦ X) × PiLp 2 (fun _ : Fin (N + 1) ↦ X)) :=
    (ContinuousLinearMap.fst ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  let p₂ : DtMpcLossSpace X N →L[ℝ] EuclideanSpace ℝ (Fin (N + 1)) :=
    (ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap
  let q₁ : DtMpcLossSpace X N →L[ℝ] PiLp 2 (fun _ : Fin (N + 1) ↦ X) :=
    ((ContinuousLinearMap.fst ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap).comp p₁
  let q₂ : DtMpcLossSpace X N →L[ℝ] PiLp 2 (fun _ : Fin (N + 1) ↦ X) :=
    ((ContinuousLinearMap.snd ℝ _ _).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).toContinuousLinearMap).comp p₁
  let diffMap : DtMpcLossSpace X N →L[ℝ] PiLp 2 (fun _ : Fin (N + 1) ↦ X) := q₁ - q₂
  have hsum : HasFDerivAt (fun w : DtMpcLossSpace X N ↦ ‖diffMap w‖ ^ 2 + ‖p₂ w‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (diffMap z)).comp diffMap +
        (2 : ℕ) • (innerSL ℝ (p₂ z)).comp p₂) z :=
    diffMap.hasFDerivAt.norm_sq.add p₂.hasFDerivAt.norm_sq
  have hfun : (fun w : DtMpcLossSpace X N ↦ ‖diffMap w‖ ^ 2 + ‖p₂ w‖ ^ 2) =
      dtMpcLossUncurried := by
    funext w
    rw [dtMpcLossUncurried_def, dtMpcLoss_apply, PiLp.norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq]; rfl
  rw [hfun] at hsum
  refine hsum.congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, dtMpcLossGrad_def, PiLp.inner_apply, nsmul_eq_mul, Nat.cast_ofNat]
  have hdiff : ∀ w : DtMpcLossSpace X N, ∀ k : Fin (N + 1),
      (diffMap w) k = (WithLp.ofLp (WithLp.ofLp w).1).1 k -
        (WithLp.ofLp (WithLp.ofLp w).1).2 k := fun _ _ ↦ rfl
  have hp2 : ∀ w : DtMpcLossSpace X N, ∀ k : Fin (N + 1),
      (p₂ w) k = (WithLp.ofLp w).2 k := fun _ _ ↦ rfl
  simp only [hdiff, hp2, PiLp.smul_apply, PiLp.sub_apply, real_inner_smul_left, inner_sub_right,
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- Explicit Hilbert-space gradient of `dtMpcLossUncurried` when `X` is complete. -/
theorem hasGradientAt_dtMpcLoss {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {N : ℕ} (z : DtMpcLossSpace X N) :
    HasGradientAt (dtMpcLossUncurried (X := X) (N := N)) (dtMpcLossGrad z) z :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_dtMpcLoss z)

/-- Parameterized bilevel DT-MPC loss composing a trajectory-bundle map `zMap : Θ → DtMpcLossSpace`
with `dtMpcLossUncurried`. -/
def dtMpcParamLoss {X Θ : Type*} [SeminormedAddCommGroup X] {N : ℕ}
    (zMap : Θ → DtMpcLossSpace X N) (θ : Θ) : ℝ :=
  dtMpcLossUncurried (zMap θ)

theorem dtMpcParamLoss_def {X Θ : Type*} [SeminormedAddCommGroup X] {N : ℕ}
    (zMap : Θ → DtMpcLossSpace X N) (θ : Θ) :
    dtMpcParamLoss zMap θ = dtMpcLossUncurried (zMap θ) := rfl
@[simp, grind =] lemma dtMpcParamLoss_apply {X Θ : Type*} [SeminormedAddCommGroup X] {N : ℕ}
    (zMap : Θ → DtMpcLossSpace X N) (θ : Θ) :
    dtMpcParamLoss zMap θ = dtMpcLossUncurried (zMap θ) := rfl

/-- Adjoint chain-rule gradient of `dtMpcParamLoss` with respect to a Hilbert-space parameter `θ`:
$\nabla_\theta (L \circ z)(\theta) = (D z(\theta))^\dagger (\nabla L(z(\theta)))$. -/
theorem hasGradientAt_dtMpcParamLoss_ancillary {X Θ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}
    {zMap : Θ → DtMpcLossSpace X N} {J_θ : Θ →L[ℝ] DtMpcLossSpace X N} {θ : Θ}
    (hz : HasFDerivAt zMap J_θ θ) :
    HasGradientAt (dtMpcParamLoss zMap) (J_θ.adjoint (dtMpcLossGrad (zMap θ))) θ := by
  have hL := hasFDerivAt_dtMpcLoss (zMap θ)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hL.comp θ hz).congr_fderiv ?_
  ext dθ
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Coupled adjoint chain-rule gradients of `(θBar, θ) ↦ dtMpcLossUncurried (zMap θBar θ)` with
respect to both the nominal parameter `θBar` and ancillary parameter `θ`:
$\nabla_{\bar{\theta}} L = (D_{\bar{\theta}} z)^\dagger (\nabla L(z))$ and
$\nabla_{\theta} L = (D_{\theta} z)^\dagger (\nabla L(z))$. -/
theorem hasGradientAt_dtMpcParamLoss_coupled {X ΘBar Θ : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup ΘBar] [InnerProductSpace ℝ ΘBar] [CompleteSpace ΘBar]
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] {N : ℕ}
    {zMap : ΘBar → Θ → DtMpcLossSpace X N} {θBar : ΘBar} {θ : Θ}
    {J_θBar : ΘBar →L[ℝ] DtMpcLossSpace X N} {J_θ : Θ →L[ℝ] DtMpcLossSpace X N}
    (hzBar : HasFDerivAt (fun tb ↦ zMap tb θ) J_θBar θBar)
    (hz : HasFDerivAt (fun t ↦ zMap θBar t) J_θ θ) :
    HasGradientAt (fun tb ↦ dtMpcLossUncurried (zMap tb θ))
      (J_θBar.adjoint (dtMpcLossGrad (zMap θBar θ))) θBar ∧
      HasGradientAt (fun t ↦ dtMpcLossUncurried (zMap θBar t))
        (J_θ.adjoint (dtMpcLossGrad (zMap θBar θ))) θ :=
  ⟨hasGradientAt_dtMpcParamLoss_ancillary hzBar, hasGradientAt_dtMpcParamLoss_ancillary hz⟩

end DtMpcLoss

section DtMpcAlgorithm

variable {X U ΘBar Θ : Type*} [Add X]
  [NormedAddCommGroup ΘBar] [InnerProductSpace ℝ ΘBar] [CompleteSpace ΘBar]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
  (f : X → U → X) (solveNom : X → ΘBar → U) (solveAnc : X → X → ΘBar → Θ → U)
  (loss : X → X → ΘBar → Θ → ℝ) (η : ℝ)

/-- Single closed-loop iteration of differentiable tube-based MPC on `(X × X) × (ΘBar × Θ)`:
updates nominal and ancillary parameters via Hilbert-space gradient descent (`∇`) on `loss` with
learning rate `η`, advances the true state `s.1.1` under additive disturbance `w`, and propagates
the nominal state `s.1.2` deterministically. -/
noncomputable def dtMpcStep (s : (X × X) × (ΘBar × Θ)) (w : X) : (X × X) × (ΘBar × Θ) :=
  ((uncertainStep f s.1.1 (solveAnc s.1.1 s.1.2 s.2.1 s.2.2) w, f s.1.2 (solveNom s.1.2 s.2.1)),
   (s.2.1 - η • ∇ (fun θBar' ↦ loss s.1.1 s.1.2 θBar' s.2.2) s.2.1,
    s.2.2 - η • ∇ (fun θ' ↦ loss s.1.1 s.1.2 s.2.1 θ') s.2.2))

theorem dtMpcStep_def (s : (X × X) × (ΘBar × Θ)) (w : X) :
    dtMpcStep f solveNom solveAnc loss η s w =
      ((uncertainStep f s.1.1 (solveAnc s.1.1 s.1.2 s.2.1 s.2.2) w,
        f s.1.2 (solveNom s.1.2 s.2.1)),
       (s.2.1 - η • ∇ (fun θBar' ↦ loss s.1.1 s.1.2 θBar' s.2.2) s.2.1,
        s.2.2 - η • ∇ (fun θ' ↦ loss s.1.1 s.1.2 s.2.1 θ') s.2.2)) := rfl
@[simp, grind =] lemma dtMpcStep_fst_fst (s : (X × X) × (ΘBar × Θ)) (w : X) :
    (dtMpcStep f solveNom solveAnc loss η s w).1.1 =
      uncertainStep f s.1.1 (solveAnc s.1.1 s.1.2 s.2.1 s.2.2) w := rfl
@[simp, grind =] lemma dtMpcStep_fst_snd (s : (X × X) × (ΘBar × Θ)) (w : X) :
    (dtMpcStep f solveNom solveAnc loss η s w).1.2 = f s.1.2 (solveNom s.1.2 s.2.1) := rfl
@[simp, grind =] lemma dtMpcStep_snd_fst (s : (X × X) × (ΘBar × Θ)) (w : X) :
    (dtMpcStep f solveNom solveAnc loss η s w).2.1 =
      s.2.1 - η • ∇ (fun θBar' ↦ loss s.1.1 s.1.2 θBar' s.2.2) s.2.1 := rfl
@[simp, grind =] lemma dtMpcStep_snd_snd (s : (X × X) × (ΘBar × Θ)) (w : X) :
    (dtMpcStep f solveNom solveAnc loss η s w).2.2 =
      s.2.2 - η • ∇ (fun θ' ↦ loss s.1.1 s.1.2 s.2.1 θ') s.2.2 := rfl

/-- Multi-step closed-loop DT-MPC rollout initialized at `xBar₀ = x₀` via
`Dynamics.stateRollout`. -/
noncomputable def dtMpcIter (x₀ : X) (θBar₀ : ΘBar) (θ₀ : Θ) (w : ℕ → X) :
    ℕ → (X × X) × (ΘBar × Θ) :=
  Dynamics.stateRollout (fun _ ↦ dtMpcStep f solveNom solveAnc loss η)
    ((x₀, x₀), (θBar₀, θ₀)) w

theorem dtMpcIter_def (x₀ : X) (θBar₀ : ΘBar) (θ₀ : Θ) (w : ℕ → X) :
    dtMpcIter f solveNom solveAnc loss η x₀ θBar₀ θ₀ w =
      Dynamics.stateRollout (fun _ ↦ dtMpcStep f solveNom solveAnc loss η)
        ((x₀, x₀), (θBar₀, θ₀)) w := rfl
@[simp, grind =] lemma dtMpcIter_zero (x₀ : X) (θBar₀ : ΘBar) (θ₀ : Θ) (w : ℕ → X) :
    dtMpcIter f solveNom solveAnc loss η x₀ θBar₀ θ₀ w 0 = ((x₀, x₀), (θBar₀, θ₀)) := rfl
@[simp, grind =] lemma dtMpcIter_succ (x₀ : X) (θBar₀ : ΘBar) (θ₀ : Θ) (w : ℕ → X) (k : ℕ) :
    dtMpcIter f solveNom solveAnc loss η x₀ θBar₀ θ₀ w (k + 1) =
      dtMpcStep f solveNom solveAnc loss η
        (dtMpcIter f solveNom solveAnc loss η x₀ θBar₀ θ₀ w k) (w k) := rfl

end DtMpcAlgorithm

/-! ## Part 3: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete 1D non-vacuity witness on `ℝ` with `x_{k+1} = x_k + u_k`, `h(x) = 1 - ‖x‖^2`,
`α = 1/10`, and `γ = 1/2`, verifying positivity, monotonicity, $C^2$ smoothness, convexity of
`relaxedInvBarrier`, exact geometric DBaS error decay along `Dynamics.stateRollout`, and the
explicit `dtMpcLoss` gradient. -/
theorem exists_barrier_tube_mpc_1d_witness :
    let f : ℝ → ℝ → ℝ := fun x u ↦ x + u
    let h : ℝ → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let α : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let B : ℝ → ℝ := relaxedInvBarrier α
    let u : ℕ → ℝ := fun _ ↦ 0
    let x₀ : ℝ := 1 / 2
    let b₀ : ℝ := 2
    let rollout := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u
    0 < B (h x₀) ∧ B (h x₀) = 4 / 3 ∧ StrictAnti B ∧ ContDiff ℝ 2 B ∧ ConvexOn ℝ Set.univ B ∧
      (∀ k, (rollout k).2 - B (h (rollout k).1) = (1 / 2 : ℝ) ^ k * (2 / 3)) ∧
      HasGradientAt (dtMpcLossUncurried (X := ℝ) (N := 1))
        (dtMpcLossGrad (WithLp.toLp 2
          (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₀], WithLp.toLp 2 ![0, 0]),
           WithLp.toLp 2 ![b₀, B (h x₀)])))
        (WithLp.toLp 2
          (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₀], WithLp.toLp 2 ![0, 0]),
           WithLp.toLp 2 ![b₀, B (h x₀)])) := by
  intro f h α γ B u x₀ b₀ rollout
  have hα : (0 : ℝ) < α := by norm_num [α]
  have hhx₀ : h x₀ = 3 / 4 := by simp only [h, x₀, Real.norm_eq_abs]; norm_num
  have hBx₀ : B (h x₀) = 4 / 3 := by
    rw [hhx₀]; dsimp only [B]; rw [relaxedInvBarrier_of_le (by norm_num [α])]; norm_num
  refine ⟨relaxedInvBarrier_pos hα _, hBx₀, strictAnti_relaxedInvBarrier hα,
    contDiff_two_relaxedInvBarrier hα, convexOn_relaxedInvBarrier hα, fun k ↦ ?_,
    hasGradientAt_dtMpcLoss _⟩
  have herr := safetyEmbedded_rollout_error_eq f h B γ x₀ b₀ u k
  rw [hBx₀] at herr
  simpa [rollout, γ, b₀, show (2 : ℝ) - 4 / 3 = 2 / 3 by norm_num] using herr

/-- Concrete 2D Euclidean non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with
`x_{k+1} = x_k + u_k`, `h(x) = 1 - ‖x‖^2`, `α = 1/10`, and `γ = 1/2`, verifying safe-set
membership, `relaxedInvBarrier` evaluation inside and below `α`, geometric DBaS error decay,
tube-tightening invariance, `dtMpcLoss` Hilbert gradient, and closed-loop `dtMpcIter` update. -/
theorem exists_barrier_tube_mpc_2d_witness :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ x + u
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
    let α : ℝ := 1 / 10
    let γ : ℝ := 1 / 2
    let B : ℝ → ℝ := relaxedInvBarrier α
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
    let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let b₀ : ℝ := 2
    let rollout := Dynamics.stateRollout (fun _ ↦ safetyEmbeddedStep f h B γ) (x₀, b₀) u
    let solveNom : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun xBar θBar ↦ -θBar • xBar
    let solveAnc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ →
        EuclideanSpace ℝ (Fin 2) :=
      fun x xBar θBar θ ↦ -θBar • xBar - θ • (x - xBar)
    let loss : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → ℝ :=
      fun x xBar θBar θ ↦ dtMpcLoss ![x, f x (solveAnc x xBar θBar θ)]
        ![xBar, f xBar (solveNom xBar θBar)] ![0, θ]
    let cl := dtMpcIter f solveNom solveAnc loss (1 / 10) x₀ (1 / 2) (1 / 2) (fun _ ↦ 0)
    x₀ ∈ safeSet h ∧ B (h x₀) = 4 / 3 ∧ B 0 = 30 ∧
      (∀ k, (rollout k).2 - B (h (rollout k).1) = (1 / 2 : ℝ) ^ k * (2 / 3)) ∧
      Dynamics.IsRobustPositiveInvariantSet
        (fun x w ↦ uncertainStep f x (-(1 / 2 : ℝ) • x) w)
        (safeSet h) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4))
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (1 / 2)) ∧
      HasGradientAt (dtMpcLossUncurried (X := EuclideanSpace ℝ (Fin 2)) (N := 1))
        (dtMpcLossGrad (WithLp.toLp 2
          (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₀], WithLp.toLp 2 ![0, 0]),
           WithLp.toLp 2 ![b₀, B (h x₀)])))
        (WithLp.toLp 2
          (WithLp.toLp 2 (WithLp.toLp 2 ![x₀, x₀], WithLp.toLp 2 ![0, 0]),
           WithLp.toLp 2 ![b₀, B (h x₀)])) ∧
      (cl 1).1.1 ∈ safeSet h ∧ (cl 1).2.2 = 2 / 5 := by
  intro f h α γ B x₀ u b₀ rollout solveNom solveAnc loss cl
  have hnorm : ‖x₀‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [x₀, Fin.sum_univ_two]; norm_num
  have hhx₀ : h x₀ = 3 / 4 := by simp only [h, hnorm]; norm_num
  have hBx₀ : B (h x₀) = 4 / 3 := by
    rw [hhx₀]; dsimp only [B]; rw [relaxedInvBarrier_of_le (by norm_num [α])]; norm_num
  have hB0 : B 0 = 30 := by
    dsimp only [B]; rw [relaxedInvBarrier_of_lt (by norm_num [α])]; norm_num [α]
  refine ⟨by rw [mem_safeSet_iff, hhx₀]; norm_num, hBx₀, hB0, fun k ↦ ?_, ?_,
    hasGradientAt_dtMpcLoss _, ?_, ?_⟩
  · have herr := safetyEmbedded_rollout_error_eq f h B γ x₀ b₀ u k
    rw [hBx₀] at herr
    simpa [rollout, γ, b₀, show (2 : ℝ) - 4 / 3 = 2 / 3 by norm_num] using herr
  · refine isRobustPositiveInvariantSet_closedBall_tube f (fun x ↦ -(1 / 2 : ℝ) • x)
      (safeSet h) (Metric.closedBall 0 (1 / 4)) 0 (r := 1 / 2) (c := 1 / 4) (d := 1 / 4)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun w hw ↦ ?_) (by norm_num)
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [mem_safeSet_iff]; dsimp only [h]
      linarith [sq_le_sq' (by linarith [norm_nonneg x]) hx]
    · rw [Metric.mem_closedBall, dist_zero_right] at hx
      rw [dist_zero_right, show f x (-(1 / 2 : ℝ) • x) = (1 / 2 : ℝ) • x by
        dsimp only [f]; rw [neg_smul, ← sub_eq_add_neg]; module,
        norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith
    · rwa [Metric.mem_closedBall, dist_zero_right] at hw
  · have hcl1 : (cl 1).1.1 = (1 / 2 : ℝ) • x₀ := by
      simp only [cl, dtMpcIter_succ, dtMpcIter_zero, dtMpcStep_fst_fst, uncertainStep_apply,
        add_zero, solveAnc, sub_self, smul_zero, sub_zero, f]
      rw [neg_smul, ← sub_eq_add_neg]; module
    rw [hcl1, mem_safeSet_iff]
    dsimp only [h]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow, hnorm]
    norm_num
  · have hloss_θ : (fun θ' : ℝ ↦ loss x₀ x₀ (1 / 2) θ') = fun θ' ↦ θ' ^ 2 := by
      funext θ'
      simp [loss, dtMpcLoss, Fin.sum_univ_two, solveAnc, solveNom, f]
    have hgrad_θ : ∇ (fun θ' : ℝ ↦ loss x₀ x₀ (1 / 2) θ') (1 / 2) = 1 := by
      rw [hloss_θ]
      exact ((hasDerivAt_pow 2 (1 / 2 : ℝ)).congr_deriv (by norm_num)).hasGradientAt'.gradient
    simp only [cl, dtMpcIter_succ, dtMpcIter_zero, dtMpcStep_snd_snd, hgrad_θ, smul_eq_mul]
    norm_num

end ConcreteWitnesses

end Papers.arxiv_2308_08426
