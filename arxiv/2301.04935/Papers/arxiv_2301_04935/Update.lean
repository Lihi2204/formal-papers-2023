module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Schaipp, Robert M. Gower, Michael
   Ulbrich, "A Stochastic Proximal Polyak Step Size", arXiv:2301.04935 (v2),
   https://arxiv.org/abs/2301.04935v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_04935.Defs

import Mathlib.Topology.Order.IntermediateValue

/-!
# Closed-Form and General Proximal Update Formulas for `ProxSPS`

Closed-form and piecewise proximal update characterizations for stochastic proximal Polyak
methods on real Hilbert spaces:

* Quadratic regularization `(lam / 2) * ‖·‖ ^ 2`: regularity (`isPhiAssum_half_mul_norm_sq`),
  closed-form proximal operator (`proximalOp_half_mul_norm_sq_eq`), closed-form `ProxSPS` update
  (`proxSPSNext_l2_eq`, `proxSPSNext_l2_eq_proximalOp`), step parameter monotonicity
  (`proxSPSL2Tau_le_proxSPSL2TauPlus`), and exact composite model evaluation
  (`toReal_psiModel_proxSPSL2Step_eq`, `toReal_psiModel_proxSPSNext_l2_eq`).
* Unregularized specialization (`φ = 0`): recovery of `spsUnregStep` (`proxSPSNext_unreg_eq`) and
  exact model value formulas (`fModel_spsUnregStep_eq_max`, `fModel_spsUnregStep_eq_sub`).
* General proximal hinge minimization `hingeProxObj`: antitonicity and continuity along the
  proximal ray, three-regime piecewise solution (`proximalOp_hingeProxObj_cases`), and reduction
  of `proxSPSNext` (`proxSPSNext_eq_proximalOp_hingeProxObj`, `proxSPSNext_cases`).
* Equivalence between naive and proximal stochastic gradient steps under quadratic regularization
  (`sgdProxStep_eq_proximalOp_linear`, `sgdProxStep_eq_sgdNaiveStep`,
  `sgdNaiveStep_eq_sgdProxStep`).

## Main declarations

* `Papers.arxiv_2301_04935.isPhiAssum_half_mul_norm_sq`,
  `Papers.arxiv_2301_04935.proximalOp_half_mul_norm_sq_eq`
* `Papers.arxiv_2301_04935.proxSPSNext_l2_eq`,
  `Papers.arxiv_2301_04935.proxSPSNext_l2_eq_proximalOp`,
  `Papers.arxiv_2301_04935.toReal_psiModel_proxSPSL2Step_eq`,
  `Papers.arxiv_2301_04935.toReal_psiModel_proxSPSNext_l2_eq`
* `Papers.arxiv_2301_04935.proxSPSNext_unreg_eq`,
  `Papers.arxiv_2301_04935.fModel_spsUnregStep_eq_max`,
  `Papers.arxiv_2301_04935.fModel_spsUnregStep_eq_sub`
* `Papers.arxiv_2301_04935.hingeProxObj`,
  `Papers.arxiv_2301_04935.proximalOp_hingeProxObj_cases`,
  `Papers.arxiv_2301_04935.proxSPSNext_eq_proximalOp_hingeProxObj`,
  `Papers.arxiv_2301_04935.proxSPSNext_cases`
* `Papers.arxiv_2301_04935.sgdProxStep_eq_proximalOp_linear`,
  `Papers.arxiv_2301_04935.sgdProxStep_eq_sgdNaiveStep`,
  `Papers.arxiv_2301_04935.sgdNaiveStep_eq_sgdProxStep`

## Source correspondence

Fabian Schaipp, Robert M. Gower, and Michael Ulbrich, *"A Stochastic Proximal Polyak Step Size"*,
`arXiv:2301.04935v2`: Section 4.1 (`lem:prox-sps-update`, `eqn:prox-sps-update-l2`), Appendix A.1
(`lem:prox-sps-update-long`, `eqn:compact_update`, `eqn:f-val-reg-2`, `lem:sps-update-unreg`,
`eqn:f-val-unreg`), Appendix B (`lem:update-prob-general`, `eqn:update-prob-general`,
`eqn:update-formula-general`), and Appendix C (`sec:sgd-equiv`, `eqn:sgd-naive`, `eqn:sgd-prox`).

## Formalization Notes

None.

## Axioms

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_04935

noncomputable section

/-! ### Quadratic-regularizer `ProxSPS` update and model evaluation -/

section L2Helpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma proxSPSL2Tau_zero (lam α fx c : ℝ) (x : E) :
    proxSPSL2Tau lam α fx c 0 x = 0 := by
  classical
  change (if (0 : E) = 0 then (0 : ℝ) else _) = 0
  simp

private lemma proxSPSL2Tau_of_ne_zero (lam α fx c : ℝ) {g : E} (x : E) (hg : g ≠ 0) :
    proxSPSL2Tau lam α fx c g x =
      min α (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2) := by
  classical
  change (if g = 0 then (0 : ℝ) else _) = _
  simp [hg]

private lemma proxSPSL2TauPlus_zero (lam α fx c : ℝ) (x : E) :
    proxSPSL2TauPlus lam α fx c 0 x = 0 := by
  classical
  change (if (0 : E) = 0 then (0 : ℝ) else _) = 0
  simp

private lemma proxSPSL2TauPlus_of_ne_zero (lam α fx c : ℝ) {g : E} (x : E) (hg : g ≠ 0) :
    proxSPSL2TauPlus lam α fx c g x =
      min α (max (((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2) 0) := by
  classical
  change (if g = 0 then (0 : ℝ) else _) = _
  simp [hg]

private lemma proxSPSL2Step_eq (lam α fx c : ℝ) (g x : E) :
    proxSPSL2Step lam α fx c g x =
      (1 + α * lam)⁻¹ • (x - proxSPSL2TauPlus lam α fx c g x • g) := rfl

/-- The quadratic regularizer `y ↦ (lam / 2) * ‖y‖ ^ 2` satisfies `IsPhiAssum lam` for
`0 ≤ lam`. -/
theorem isPhiAssum_half_mul_norm_sq {lam : ℝ} (hlam : 0 ≤ lam) :
    IsPhiAssum lam (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) := by
  refine ⟨hlam, ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, ?_,
    VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq lam⟩
  exact (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous

/-- Closed-form proximal operator of `y ↦ (lam / 2) * ‖y‖ ^ 2` for `0 ≤ lam` and `0 < α`. -/
theorem proximalOp_half_mul_norm_sq_eq {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (z : E) :
    VariationalAnalysis.proximalOp (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal α) z =
      (1 + α * lam)⁻¹ • z := by
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.2 hα
  have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · have hres :
        TauCeti.moreauYosidaResolvent (fun y : E ↦ ((((0 : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) τ z =
          {z} := by
      ext p
      rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, Set.mem_singleton_iff]
      have hterm : ∀ w : E,
          (((((0 : ℝ) / 2) * ‖w‖ ^ 2 : ℝ) : EReal) +
              (edist z w ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞)) =
            ((‖z - w‖ ^ 2 / (2 * α) : ℝ) : EReal) := fun w ↦ by
        rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, hτ_coe]
        simp [EReal.coe_zero]
      simp_rw [hterm, EReal.coe_le_coe_iff]
      refine ⟨fun h ↦ ?_, fun h y ↦ ?_⟩
      · have hz := h z
        rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div] at hz
        have hsq : ‖z - p‖ ^ 2 ≤ 0 := by
          have hmul := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 * α by positivity)
          rwa [div_mul_cancel₀ _ (by positivity : (2 : ℝ) * α ≠ 0), zero_mul] at hmul
        exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (z - p)]))).symm
      · subst h
        rw [sub_self, norm_zero, zero_pow two_ne_zero, zero_div]
        positivity
    rw [VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hres]
    simp
  · set τ' : ℝ≥0 := Real.toNNReal (α * lam)
    have hτ' : 0 < τ' := Real.toNNReal_pos.2 (mul_pos hα hlam_pos)
    have hτ'_coe : (τ' : ℝ) = α * lam := Real.coe_toNNReal _ (mul_pos hα hlam_pos).le
    have hres :
        TauCeti.moreauYosidaResolvent (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) τ z =
          TauCeti.moreauYosidaResolvent
            (fun y : E ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) τ' z := by
      ext p
      rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn,
        TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff, isMinOn_univ_iff]
      refine forall_congr' fun y ↦ ?_
      simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ,
        TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ', dist_eq_norm, hτ_coe,
        hτ'_coe, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hscale : ∀ w : E,
          (lam / 2) * ‖w‖ ^ 2 + ‖z - w‖ ^ 2 / (2 * α) =
            lam * ((1 / 2 : ℝ) * ‖w‖ ^ 2 + ‖z - w‖ ^ 2 / (2 * (α * lam))) := fun w ↦ by
        field_simp [hlam_pos.ne', hα.ne']
      rw [hscale p, hscale y]
      exact mul_le_mul_iff_right₀ hlam_pos
    have hprox_eq :
        VariationalAnalysis.proximalOp (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) τ z =
          VariationalAnalysis.proximalOp
            (fun y : E ↦ (((1 / 2 : ℝ) * ‖y‖ ^ 2 : ℝ) : EReal)) τ' z := by
      classical
      simp only [VariationalAnalysis.proximalOp_def, hres]
    rw [hprox_eq, VariationalAnalysis.proximalOp_half_mul_norm_sq hτ' z, hτ'_coe]

/-- Monotonicity `proxSPSL2Tau ≤ proxSPSL2TauPlus` between the signed and nonnegative
quadratic-regularizer step parameters. -/
theorem proxSPSL2Tau_le_proxSPSL2TauPlus (lam α fx c : ℝ) (g x : E) :
    proxSPSL2Tau lam α fx c g x ≤ proxSPSL2TauPlus lam α fx c g x := by
  by_cases hg : g = 0
  · subst hg
    rw [proxSPSL2Tau_zero, proxSPSL2TauPlus_zero]
  · rw [proxSPSL2Tau_of_ne_zero lam α fx c x hg, proxSPSL2TauPlus_of_ne_zero lam α fx c x hg]
    exact min_le_min_left α (le_max_left _ 0)

private lemma inner_proxSPSL2Step_sub_eq {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α)
    (fx c : ℝ) {g : E} (x : E) (hg : g ≠ 0) (t : ℝ) :
    let y : E := (1 + α * lam)⁻¹ • (x - t • g)
    let μ : ℝ := ((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2
    (1 + α * lam) * (fx + ⟪g, y - x⟫ - c) = (μ - t) * ‖g‖ ^ 2 := by
  intro y μ
  have hd : 0 < 1 + α * lam := by positivity
  have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
  have hy_sub : (1 + α * lam) • (y - x) = -((α * lam) • x + t • g) := by
    have h1 : (1 + α * lam) • y = x - t • g := by
      dsimp only [y]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    calc (1 + α * lam) • (y - x)
        = (1 + α * lam) • y - (1 + α * lam) • x := smul_sub _ _ _
      _ = (x - t • g) - (1 + α * lam) • x := by rw [h1]
      _ = -((α * lam) • x + t • g) := by module
  calc (1 + α * lam) * (fx + ⟪g, y - x⟫ - c)
      = (1 + α * lam) * (fx - c) + ⟪g, (1 + α * lam) • (y - x)⟫ := by
        rw [real_inner_smul_right]; ring
    _ = (1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫ - t * ‖g‖ ^ 2 := by
        rw [hy_sub, inner_neg_right, inner_add_right, real_inner_smul_right,
          real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
    _ = (μ - t) * ‖g‖ ^ 2 := by
        dsimp only [μ]
        field_simp [hg2]

/-- Exact real-valued composite model evaluation at `proxSPSL2Step` for quadratic regularization
`(lam / 2) * ‖·‖ ^ 2`. -/
theorem toReal_psiModel_proxSPSL2Step_eq {𝒮 : Type*} {lam α : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (hlam : 0 ≤ lam) (hα : 0 < α) (x : E) (s : 𝒮)
    (hC : C s ≤ fLoss x s) :
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s)
        (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) x
        (proxSPSL2Step lam α (fLoss x s) (C s) (gSel x s) x)).toReal =
      fLoss x s - (α * lam / (1 + α * lam)) * ⟪gSel x s, x⟫ -
        (proxSPSL2Tau lam α (fLoss x s) (C s) (gSel x s) x / (1 + α * lam)) * ‖gSel x s‖ ^ 2 +
        (lam / 2) * ‖proxSPSL2Step lam α (fLoss x s) (C s) (gSel x s) x‖ ^ 2 := by
  set g := gSel x s
  set fx := fLoss x s
  set c := C s
  set xNext := proxSPSL2Step lam α fx c g x
  have hd : 0 < 1 + α * lam := by positivity
  rw [psiModel_def, fModel_def, ← EReal.coe_add, EReal.toReal_coe]
  suffices hval :
      max (fx + ⟪g, xNext - x⟫) c =
        fx - (α * lam / (1 + α * lam)) * ⟪g, x⟫ -
          (proxSPSL2Tau lam α fx c g x / (1 + α * lam)) * ‖g‖ ^ 2 by
    rw [hval]
  by_cases hg : g = 0
  · simp only [hg, inner_zero_left, add_zero, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero,
      max_eq_left hC]
  · set μ : ℝ := ((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2
    have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
    have hμ_id :
        fx - (α * lam / (1 + α * lam)) * ⟪g, x⟫ - (μ / (1 + α * lam)) * ‖g‖ ^ 2 = c := by
      dsimp only [μ]
      field_simp [hd.ne', hg2.ne']
      ring
    have hlin : ∀ t : ℝ,
        fx + ⟪g, (1 + α * lam)⁻¹ • (x - t • g) - x⟫ =
          fx - (α * lam / (1 + α * lam)) * ⟪g, x⟫ - (t / (1 + α * lam)) * ‖g‖ ^ 2 := fun t ↦ by
      have hid := inner_proxSPSL2Step_sub_eq hlam hα fx c x hg t
      dsimp only at hid
      have hdiv := congrArg (· / (1 + α * lam)) hid
      rw [mul_div_cancel_left₀ _ hd.ne'] at hdiv
      have hμ' : (μ - t) * ‖g‖ ^ 2 / (1 + α * lam) =
          (μ / (1 + α * lam)) * ‖g‖ ^ 2 - (t / (1 + α * lam)) * ‖g‖ ^ 2 := by ring
      linarith [hdiv, hμ', hμ_id]
    rcases lt_or_ge μ 0 with hμ_neg | hμ_nonneg
    · have hτp : proxSPSL2TauPlus lam α fx c g x = 0 := by
        rw [proxSPSL2TauPlus_of_ne_zero lam α fx c x hg, max_eq_right hμ_neg.le, min_eq_right hα.le]
      have hτ : proxSPSL2Tau lam α fx c g x = μ := by
        rw [proxSPSL2Tau_of_ne_zero lam α fx c x hg, min_eq_right (hμ_neg.le.trans hα.le)]
      have hxNext : xNext = (1 + α * lam)⁻¹ • (x - (0 : ℝ) • g) := by
        rw [← hτp]; rfl
      have hlt : fx + ⟪g, xNext - x⟫ ≤ c := by
        rw [hxNext, hlin 0, zero_div, zero_mul, sub_zero]
        have hdiff : (μ / (1 + α * lam)) * ‖g‖ ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hμ_neg.le hd.le) hg2.le
        linarith [hμ_id]
      rw [max_eq_right hlt, hτ, hμ_id]
    · have hτp : proxSPSL2TauPlus lam α fx c g x = min α μ := by
        rw [proxSPSL2TauPlus_of_ne_zero lam α fx c x hg, max_eq_left hμ_nonneg]
      have hτ : proxSPSL2Tau lam α fx c g x = min α μ :=
        proxSPSL2Tau_of_ne_zero lam α fx c x hg
      have hxNext : xNext = (1 + α * lam)⁻¹ • (x - min α μ • g) := by
        rw [← hτp]; rfl
      have hge : c ≤ fx + ⟪g, xNext - x⟫ := by
        rw [hxNext, hlin (min α μ)]
        have hm : 0 ≤ ((μ - min α μ) / (1 + α * lam)) * ‖g‖ ^ 2 :=
          mul_nonneg (div_nonneg (sub_nonneg.2 (min_le_right α μ)) hd.le) hg2.le
        have hsplit : ((μ - min α μ) / (1 + α * lam)) * ‖g‖ ^ 2 =
            (μ / (1 + α * lam)) * ‖g‖ ^ 2 - (min α μ / (1 + α * lam)) * ‖g‖ ^ 2 := by ring
        linarith [hμ_id, hm, hsplit]
      rw [max_eq_left hge, hxNext, hlin (min α μ), hτ]

/-- Representation of `proxSPSL2Step` as the proximal operator of `y ↦ (lam / 2) * ‖y‖ ^ 2`
evaluated at `x - proxSPSL2TauPlus lam α fx c g x • g`. -/
theorem proxSPSL2Step_eq_proximalOp {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α)
    (fx c : ℝ) (g x : E) :
    proxSPSL2Step lam α fx c g x =
      VariationalAnalysis.proximalOp (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal α) (x - proxSPSL2TauPlus lam α fx c g x • g) := by
  rw [proximalOp_half_mul_norm_sq_eq hlam hα, proxSPSL2Step_eq]

end L2Helpers

section L2Prox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed-form identity `proxSPSNext = proxSPSL2Step` for the quadratic regularizer
`φ(y) = (lam / 2) * ‖y‖ ^ 2` when `0 ≤ lam` and `0 < α`. -/
theorem proxSPSNext_l2_eq {𝒮 : Type*} {lam α : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (hlam : 0 ≤ lam) (hα : 0 < α) (x : E) (s : 𝒮) :
    proxSPSNext fLoss gSel C (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) α x s =
      proxSPSL2Step lam α (fLoss x s) (C s) (gSel x s) x := by
  set φ : E → EReal := fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
  have hφ : IsPhiAssum lam φ := isPhiAssum_half_mul_norm_sq hlam
  set g := gSel x s
  set fx := fLoss x s
  set c := C s
  set τPlus := proxSPSL2TauPlus lam α fx c g x
  set p := proxSPSL2Step lam α fx c g x
  have hτ : 0 < Real.toNNReal α := Real.toNNReal_pos.2 hα
  have hτ_coe : (Real.toNNReal α : ℝ) = α := Real.coe_toNNReal α hα.le
  have hd : 0 < 1 + α * lam := by positivity
  rw [proxSPSNext_def]
  symm
  refine (VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le
    (isProperPotential_psiModel hφ.isProper x) (isStronglyConvexWith_psiModel hφ x)
    hlam (lowerSemicontinuous_psiModel hφ x) hτ).2 ⟨?_, fun y _ ↦ ?_⟩
  · rw [psiModel_def]
    exact EReal.add_ne_top (EReal.coe_ne_top _) (EReal.coe_ne_top _)
  · rw [hτ_coe]
    have hpsi_eq : ∀ w : E,
        (psiModel (fun z ↦ fLoss z s) g c φ x w).toReal =
          max (fx + ⟪g, w - x⟫) c + (lam / 2) * ‖w‖ ^ 2 := fun w ↦ by
      rw [psiModel_def, fModel_def, ← EReal.coe_add, EReal.toReal_coe]
    rw [hpsi_eq p, hpsi_eq y]
    have hp_id : (1 + α * lam) • p = x - τPlus • g := by
      dsimp only [p]
      rw [proxSPSL2Step_eq, smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have hxp : α⁻¹ • (x - p) = lam • p + (τPlus / α) • g := by
      have hx : x - p = α • (lam • p) + τPlus • g := by
        calc x - p = ((1 + α * lam) • p + τPlus • g) - p := by rw [hp_id, sub_add_cancel]
          _ = (α * lam) • p + τPlus • g := by module
          _ = α • (lam • p) + τPlus • g := by rw [smul_smul]
      rw [hx, smul_add, smul_smul, inv_mul_cancel₀ hα.ne', one_smul, smul_smul, inv_mul_eq_div]
    have hinner : α⁻¹ * ⟪x - p, y - p⟫ = lam * ⟪p, y - p⟫ + (τPlus / α) * ⟪g, y - p⟫ := by
      rw [← real_inner_smul_left, hxp, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hquad : (lam / 2) * ‖p‖ ^ 2 + lam * ⟪p, y - p⟫ + (lam / 2) * ‖y - p‖ ^ 2 =
        (lam / 2) * ‖y‖ ^ 2 := by
      have hy_eq : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫ + ‖y - p‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real p (y - p)
      rw [hy_eq]
      ring
    suffices hcore :
        max (fx + ⟪g, p - x⟫) c + (τPlus / α) * ⟪g, y - p⟫ ≤ max (fx + ⟪g, y - x⟫) c by
      linarith
    by_cases hg : g = 0
    · have hτ0 : τPlus = 0 := by rw [← proxSPSL2TauPlus_zero lam α fx c x, ← hg]
      simp [hg, hτ0]
    · set μ : ℝ := ((1 + α * lam) * (fx - c) - α * lam * ⟪g, x⟫) / ‖g‖ ^ 2
      have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
      have hlin : (1 + α * lam) * (fx + ⟪g, p - x⟫ - c) = (μ - τPlus) * ‖g‖ ^ 2 := by
        simpa [p, proxSPSL2Step_eq, τPlus, μ] using
          inner_proxSPSL2Step_sub_eq hlam hα fx c x hg τPlus
      rcases lt_or_ge μ 0 with hμ_neg | hμ_nonneg
      · -- Regime (P1): `μ < 0`, so `τPlus = 0` and `fx + ⟪g, p - x⟫ ≤ c`
        have hτp : τPlus = 0 := by
          change proxSPSL2TauPlus lam α fx c g x = 0
          rw [proxSPSL2TauPlus_of_ne_zero lam α fx c x hg, max_eq_right hμ_neg.le,
            min_eq_right hα.le]
        have hle : fx + ⟪g, p - x⟫ ≤ c := by
          have hmul_le : (1 + α * lam) * (fx + ⟪g, p - x⟫ - c) ≤ 0 := by
            rw [hlin, hτp, sub_zero]
            exact mul_nonpos_of_nonpos_of_nonneg hμ_neg.le hg2.le
          linarith [nonpos_of_mul_nonpos_right hmul_le hd]
        rw [max_eq_right hle, hτp, zero_div, zero_mul, add_zero]
        exact le_max_right _ _
      · rcases lt_or_ge α μ with hμ_gt | hμ_le
        · -- Regime (P2): `α < μ`, so `τPlus = α` and `c ≤ fx + ⟪g, p - x⟫`
          have hτp : τPlus = α := by
            change proxSPSL2TauPlus lam α fx c g x = α
            rw [proxSPSL2TauPlus_of_ne_zero lam α fx c x hg, max_eq_left hμ_nonneg,
              min_eq_left hμ_gt.le]
          have hge : c ≤ fx + ⟪g, p - x⟫ := by
            have hmul_ge : 0 ≤ (1 + α * lam) * (fx + ⟪g, p - x⟫ - c) := by
              rw [hlin, hτp]
              exact mul_nonneg (sub_nonneg.2 hμ_gt.le) hg2.le
            linarith [nonneg_of_mul_nonneg_right hmul_ge hd]
          rw [max_eq_left hge, hτp, div_self hα.ne', one_mul]
          have hsum : fx + ⟪g, p - x⟫ + ⟪g, y - p⟫ = fx + ⟪g, y - x⟫ := by
            have hp_y : (p - x) + (y - p) = y - x := by abel
            rw [add_assoc, ← inner_add_right, hp_y]
          rw [hsum]
          exact le_max_left _ _
        · -- Regime (P3): `0 ≤ μ ≤ α`, so `τPlus = μ` and `fx + ⟪g, p - x⟫ = c`
          have hτp : τPlus = μ := by
            change proxSPSL2TauPlus lam α fx c g x = μ
            rw [proxSPSL2TauPlus_of_ne_zero lam α fx c x hg, max_eq_left hμ_nonneg,
              min_eq_right hμ_le]
          have heq : fx + ⟪g, p - x⟫ = c := by
            have hmul_eq : (1 + α * lam) * (fx + ⟪g, p - x⟫ - c) = 0 := by
              rw [hlin, hτp, sub_self, zero_mul]
            linarith [(mul_eq_zero.1 hmul_eq).resolve_left hd.ne']
          rw [max_eq_left heq.ge, heq, hτp]
          set t : ℝ := μ / α
          have ht0 : 0 ≤ t := div_nonneg hμ_nonneg hα.le
          have ht1 : t ≤ 1 := (div_le_one hα).2 hμ_le
          have hsum : fx + ⟪g, p - x⟫ + ⟪g, y - p⟫ = fx + ⟪g, y - x⟫ := by
            have hp_y : (p - x) + (y - p) = y - x := by abel
            rw [add_assoc, ← inner_add_right, hp_y]
          have hg_inner : ⟪g, y - p⟫ = (fx + ⟪g, y - x⟫) - c := by linarith [hsum, heq]
          have hconv : c + t * ⟪g, y - p⟫ = (1 - t) * c + t * (fx + ⟪g, y - x⟫) := by
            rw [hg_inner]
            ring
          rw [hconv]
          have hm1 : c ≤ max (fx + ⟪g, y - x⟫) c := le_max_right _ _
          have hm2 : fx + ⟪g, y - x⟫ ≤ max (fx + ⟪g, y - x⟫) c := le_max_left _ _
          linarith [mul_le_mul_of_nonneg_left hm1 (sub_nonneg.2 ht1),
            mul_le_mul_of_nonneg_left hm2 ht0]

/-- Proximal-step factorization of `proxSPSNext` for the quadratic regularizer
`φ(y) = (lam / 2) * ‖y‖ ^ 2`. -/
theorem proxSPSNext_l2_eq_proximalOp {𝒮 : Type*} {lam α : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (hlam : 0 ≤ lam) (hα : 0 < α) (x : E) (s : 𝒮) :
    proxSPSNext fLoss gSel C (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) α x s =
      VariationalAnalysis.proximalOp (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal α)
        (x - proxSPSL2TauPlus lam α (fLoss x s) (C s) (gSel x s) x • gSel x s) :=
  (proxSPSNext_l2_eq fLoss gSel C hlam hα x s).trans
    (proxSPSL2Step_eq_proximalOp hlam hα (fLoss x s) (C s) (gSel x s) x)

/-- Exact real-valued composite model evaluation at `proxSPSNext` for the quadratic regularizer
`φ(y) = (lam / 2) * ‖y‖ ^ 2`. -/
theorem toReal_psiModel_proxSPSNext_l2_eq {𝒮 : Type*} {lam α : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (hlam : 0 ≤ lam) (hα : 0 < α) (x : E) (s : 𝒮)
    (hC : C s ≤ fLoss x s) :
    let xNext := proxSPSNext fLoss gSel C
      (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) α x s
    (psiModel (fun z ↦ fLoss z s) (gSel x s) (C s)
        (fun y : E ↦ (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)) x xNext).toReal =
      fLoss x s - (α * lam / (1 + α * lam)) * ⟪gSel x s, x⟫ -
        (proxSPSL2Tau lam α (fLoss x s) (C s) (gSel x s) x / (1 + α * lam)) * ‖gSel x s‖ ^ 2 +
        (lam / 2) * ‖xNext‖ ^ 2 := by
  dsimp only
  rw [proxSPSNext_l2_eq fLoss gSel C hlam hα x s]
  exact toReal_psiModel_proxSPSL2Step_eq fLoss gSel C hlam hα x s hC

end L2Prox

/-! ### Unregularized specialization (`φ = 0`) -/

section UnregUpdate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma spsUnregStep_eq {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (C : 𝒮 → ℝ) (α : ℝ)
    (x g : E) (s : 𝒮) :
    spsUnregStep fLoss C α x g s = x - spsUnregStepsize fLoss C α x g s • g :=
  TauCeti.spsStep_def 1 α (C s) (fun z ↦ fLoss z s) g x

private lemma spsUnregStepsize_eq_proxSPSL2TauPlus_zero {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ)
    (C : 𝒮 → ℝ) (α : ℝ) (x g : E) (s : 𝒮) (hC : C s ≤ fLoss x s) :
    spsUnregStepsize fLoss C α x g s = proxSPSL2TauPlus 0 α (fLoss x s) (C s) g x := by
  classical
  by_cases hg : g = 0
  · subst hg
    rw [spsUnregStepsize_eq, proxSPSL2TauPlus_zero]
    simp
  · rw [spsUnregStepsize_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hg),
      proxSPSL2TauPlus_of_ne_zero 0 α (fLoss x s) (C s) x hg]
    have hnn : 0 ≤ (fLoss x s - C s) / ‖g‖ ^ 2 := div_nonneg (sub_nonneg.2 hC) (sq_nonneg _)
    simp [max_eq_left hnn, min_comm]

/-- Unregularized specialization (`φ = 0`): for `0 < α` and `C s ≤ fLoss x s`, `proxSPSNext`
coincides with `spsUnregStep`. -/
theorem proxSPSNext_unreg_eq [CompleteSpace E] {𝒮 : Type*} {α : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) (hα : 0 < α) (x : E) (s : 𝒮) (hC : C s ≤ fLoss x s) :
    proxSPSNext fLoss gSel C (fun _ ↦ (0 : EReal)) α x s =
      spsUnregStep fLoss C α x (gSel x s) s := by
  have hφ0 : (fun _ : E ↦ (0 : EReal)) =
      fun y : E ↦ ((((0 : ℝ) / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    ext y; simp
  rw [hφ0, proxSPSNext_l2_eq fLoss gSel C le_rfl hα x s, proxSPSL2Step_eq,
    ← spsUnregStepsize_eq_proxSPSL2TauPlus_zero fLoss C α x (gSel x s) s hC, spsUnregStep_eq]
  simp

/-- Evaluation of `fModel` at `spsUnregStep`: equals
`max (C s) (fLoss x s - α * ‖gSel x s‖ ^ 2)`. -/
theorem fModel_spsUnregStep_eq_max {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E)
    (C : 𝒮 → ℝ) (α : ℝ) (x : E) (s : 𝒮) :
    fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x (spsUnregStep fLoss C α x (gSel x s) s) =
      max (C s) (fLoss x s - α * ‖gSel x s‖ ^ 2) := by
  classical
  set g := gSel x s
  rw [fModel_def, spsUnregStep_eq]
  by_cases hg : g = 0
  · simp [hg, max_comm]
  · rw [spsUnregStepsize_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
    have hsub : (x - min ((fLoss x s - C s) / ‖g‖ ^ 2) α • g) - x =
        -(min ((fLoss x s - C s) / ‖g‖ ^ 2) α • g) := by abel
    rw [hsub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hmul : min ((fLoss x s - C s) / ‖g‖ ^ 2) α * ‖g‖ ^ 2 =
        min (fLoss x s - C s) (α * ‖g‖ ^ 2) := by
      rw [min_mul_of_nonneg _ _ hg2.le, div_mul_cancel₀ _ hg2.ne']
    rw [← sub_eq_add_neg, hmul]
    rcases le_total (fLoss x s - C s) (α * ‖g‖ ^ 2) with h | h
    · rw [min_eq_left h, sub_sub_cancel, max_self, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_comm]

/-- Evaluation of `fModel` at `spsUnregStep` in step-size form: equals
`fLoss x s - spsUnregStepsize fLoss C α x (gSel x s) s * ‖gSel x s‖ ^ 2` when
`C s ≤ fLoss x s`. -/
theorem fModel_spsUnregStep_eq_sub {𝒮 : Type*} (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E)
    (C : 𝒮 → ℝ) (α : ℝ) (x : E) (s : 𝒮) (hC : C s ≤ fLoss x s) :
    fModel (fun z ↦ fLoss z s) (gSel x s) (C s) x (spsUnregStep fLoss C α x (gSel x s) s) =
      fLoss x s - spsUnregStepsize fLoss C α x (gSel x s) s * ‖gSel x s‖ ^ 2 := by
  classical
  rw [fModel_spsUnregStep_eq_max]
  set g := gSel x s
  by_cases hg : g = 0
  · simp [hg, spsUnregStepsize_eq, max_eq_right hC]
  · rw [spsUnregStepsize_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hg)]
    have hg2 : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg)
    have hmul : min ((fLoss x s - C s) / ‖g‖ ^ 2) α * ‖g‖ ^ 2 =
        min (fLoss x s - C s) (α * ‖g‖ ^ 2) := by
      rw [min_mul_of_nonneg _ _ hg2.le, div_mul_cancel₀ _ hg2.ne']
    rw [hmul]
    rcases le_total (fLoss x s - C s) (α * ‖g‖ ^ 2) with h | h
    · rw [min_eq_left h, max_eq_left (by linarith)]; ring
    · rw [min_eq_right h, max_eq_right (by linarith)]

end UnregUpdate

/-! ### General proximal hinge minimization -/

section HingeProxObj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real hinge-plus-regularizer objective `y ↦ max (c + ⟪a, y⟫) 0 + φ y`. -/
def hingeProxObj (c : ℝ) (a : E) (φ : E → EReal) (y : E) : EReal :=
  ((max (c + ⟪a, y⟫) 0 : ℝ) : EReal) + φ y

/-- Defining formula for `hingeProxObj`. -/
theorem hingeProxObj_def (c : ℝ) (a : E) (φ : E → EReal) (y : E) :
    hingeProxObj c a φ y = ((max (c + ⟪a, y⟫) 0 : ℝ) : EReal) + φ y := rfl

private lemma isProperPotential_hingeProxObj (c : ℝ) (a : E) {φ : E → EReal}
    (hφ : VariationalAnalysis.IsProperPotential φ) :
    VariationalAnalysis.IsProperPotential (hingeProxObj c a φ) :=
  ⟨fun z ↦ EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hφ.ne_bot z⟩,
   let ⟨z₀, hz₀⟩ := hφ.exists_ne_top
   ⟨z₀, EReal.add_ne_top (EReal.coe_ne_top _) hz₀⟩⟩

private lemma lowerSemicontinuous_hingeProxObj {lam : ℝ} (c : ℝ) (a : E) {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) : LowerSemicontinuous (hingeProxObj c a φ) :=
  lowerSemicontinuous_coe_add (by fun_prop) hφ.lsc hφ.isProper.ne_bot

private lemma convexOn_hinge (c : ℝ) (a : E) :
    ConvexOn ℝ Set.univ (fun y : E ↦ max (c + ⟪a, y⟫) 0) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ r s hr hs hrs ↦ ?_⟩
  simp only [smul_eq_mul, max_le_iff]
  have hlin : c + ⟪a, r • y₁ + s • y₂⟫ = r * (c + ⟪a, y₁⟫) + s * (c + ⟪a, y₂⟫) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination -c * hrs
  have hm₁ : c + ⟪a, y₁⟫ ≤ max (c + ⟪a, y₁⟫) 0 := le_max_left _ _
  have hm₂ : c + ⟪a, y₂⟫ ≤ max (c + ⟪a, y₂⟫) 0 := le_max_left _ _
  have hz₁ : (0 : ℝ) ≤ max (c + ⟪a, y₁⟫) 0 := le_max_right _ _
  have hz₂ : (0 : ℝ) ≤ max (c + ⟪a, y₂⟫) 0 := le_max_right _ _
  exact ⟨by rw [hlin]; gcongr, by positivity⟩

private lemma isStronglyConvexWith_hingeProxObj {lam : ℝ} (c : ℝ) (a : E) {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) :
    VariationalAnalysis.IsStronglyConvexWith lam (hingeProxObj c a φ) :=
  isStronglyConvexWith_coe_add (convexOn_hinge c a) hφ.isStronglyConvex hφ.isProper.ne_bot

end HingeProxObj

section GeneralUpdate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Along the proximal ray `u ↦ x₀ - (u * β) • a`, the scalar function
`u ↦ c + ⟪a, prox_{β φ}(x₀ - (u * β) • a)⟫` is antitone. -/
theorem antitone_add_inner_proximalOp {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E) :
    Antitone (fun u : ℝ ↦
      c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫) := by
  have hτ : 0 < Real.toNNReal β := Real.toNNReal_pos.2 hβ
  have hmono := (VariationalAnalysis.isFirmlyNonexpansive_proximalOp
    hφ.isProper hφ.convex_epigraph hφ.lsc hτ).isMonotoneOperator
  intro u₁ u₂ hu
  rcases hu.eq_or_lt with rfl | hlt
  · exact le_rfl
  · set p : ℝ → E := fun u ↦
      VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)
    have hineq := hmono (x₀ - (u₁ * β) • a) (x₀ - (u₂ * β) • a)
    have hdiff : (x₀ - (u₁ * β) • a) - (x₀ - (u₂ * β) • a) = ((u₂ - u₁) * β) • a := by
      module
    rw [hdiff, real_inner_smul_right, real_inner_comm] at hineq
    have hpos : 0 < (u₂ - u₁) * β := mul_pos (sub_pos.2 hlt) hβ
    have hinner := nonneg_of_mul_nonneg_right hineq hpos
    rw [inner_sub_right] at hinner
    linarith

/-- Continuity of `u ↦ c + ⟪a, prox_{β φ}(x₀ - (u * β) • a)⟫`. -/
theorem continuous_add_inner_proximalOp {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E) :
    Continuous (fun u : ℝ ↦
      c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫) := by
  have hτ : 0 < Real.toNNReal β := Real.toNNReal_pos.2 hβ
  have hprox_cont : Continuous (VariationalAnalysis.proximalOp φ (Real.toNNReal β)) :=
    (VariationalAnalysis.lipschitzWith_one_proximalOp
      hφ.isProper hφ.convex_epigraph hφ.lsc hτ).continuous
  have hray_cont : Continuous (fun u : ℝ ↦ x₀ - (u * β) • a) := by fun_prop
  exact continuous_const.add (continuous_const.inner (hprox_cont.comp hray_cont))

/-- Mutual exclusivity of the strict positive and strict negative boundary regimes along the
proximal ray. -/
theorem not_hinge_pos_and_neg {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E) :
    ¬ (0 < c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • a)⟫ ∧
      c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀⟫ < 0) := by
  have hanti := antitone_add_inner_proximalOp hφ hβ c a x₀ (zero_le_one)
  simp only [zero_mul, zero_smul, sub_zero, one_mul] at hanti
  rintro ⟨h1, h0⟩
  linarith

private lemma proximalOp_hingeProxObj_eq_of_max_eq {lam β : ℝ} {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) (hβ : 0 < β) (c : ℝ) (a x₀ : E) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (hmax : max (c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β)
      (x₀ - (u * β) • a)⟫) 0 =
        u * (c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫)) :
    VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀ =
      VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a) := by
  set τ : ℝ≥0 := Real.toNNReal β
  have hτ : 0 < τ := Real.toNNReal_pos.2 hβ
  have hτ_coe : (τ : ℝ) = β := Real.coe_toNNReal β hβ.le
  set pu : E := VariationalAnalysis.proximalOp φ τ (x₀ - (u * β) • a)
  symm
  refine (VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le
    (isProperPotential_hingeProxObj c a hφ.isProper) (isStronglyConvexWith_hingeProxObj c a hφ)
    hφ.nonneg (lowerSemicontinuous_hingeProxObj c a hφ) hτ).2 ⟨?_, fun y hy ↦ ?_⟩
  · have hpu_top := VariationalAnalysis.apply_proximalOp_ne_top
      hφ.isProper hφ.convex_epigraph hφ.lsc hτ (x₀ - (u * β) • a)
    rw [hingeProxObj_def]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hpu_top
  · have hyφ : φ y ≠ ⊤ := by
      intro hyt
      apply hy
      rw [hingeProxObj_def, hyt, EReal.coe_add_top]
    have hpu_top := VariationalAnalysis.apply_proximalOp_ne_top
      hφ.isProper hφ.convex_epigraph hφ.lsc hτ (x₀ - (u * β) • a)
    have htoReal : ∀ z : E, φ z ≠ ⊤ →
        (hingeProxObj c a φ z).toReal = max (c + ⟪a, z⟫) 0 + (φ z).toReal := fun z hz ↦ by
      rw [hingeProxObj_def, ← EReal.coe_toReal hz (hφ.isProper.ne_bot z), ← EReal.coe_add]
      simp only [EReal.toReal_coe]
    rw [htoReal pu hpu_top, htoReal y hyφ, hτ_coe]
    have hprox := VariationalAnalysis.toReal_proximalOp_add_le_toReal
      hφ.isProper hφ.isStronglyConvex hφ.nonneg hφ.lsc hτ (x₀ - (u * β) • a) hyφ
    change (φ pu).toReal + (τ : ℝ)⁻¹ * ⟪(x₀ - (u * β) • a) - pu, y - pu⟫ +
        (lam / 2) * ‖y - pu‖ ^ 2 ≤ (φ y).toReal at hprox
    rw [hτ_coe] at hprox
    have hinner : β⁻¹ * ⟪(x₀ - (u * β) • a) - pu, y - pu⟫ =
        β⁻¹ * ⟪x₀ - pu, y - pu⟫ - u * ⟪a, y - pu⟫ := by
      rw [sub_right_comm, inner_sub_left, real_inner_smul_left, mul_sub]
      congr 1
      field_simp [hβ.ne']
    have hbound : u * (c + ⟪a, y⟫) ≤ max (c + ⟪a, y⟫) 0 := by
      rcases le_total (c + ⟪a, y⟫) 0 with hr | hr
      · exact (mul_nonpos_of_nonneg_of_nonpos hu.1 hr).trans (le_max_right _ _)
      · exact ((mul_le_mul_of_nonneg_right hu.2 hr).trans_eq (one_mul _)).trans (le_max_left _ _)
    have ha_diff : ⟪a, y - pu⟫ = (c + ⟪a, y⟫) - (c + ⟪a, pu⟫) := by
      rw [inner_sub_right]; ring
    have hu_diff : u * ⟪a, y - pu⟫ = u * (c + ⟪a, y⟫) - u * (c + ⟪a, pu⟫) := by
      rw [ha_diff]; ring
    linarith [hprox, hinner, hmax, hbound, hu_diff]

/-- Positive boundary regime for `hingeProxObj`: when
`0 < c + ⟪a, proximalOp φ (Real.toNNReal β) (x₀ - β • a)⟫`, the proximal point coincides with
`proximalOp φ (Real.toNNReal β) (x₀ - β • a)`. -/
theorem proximalOp_hingeProxObj_of_pos {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E)
    (hpos : 0 < c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • a)⟫) :
    VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀ =
      VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • a) := by
  simpa using proximalOp_hingeProxObj_eq_of_max_eq hφ hβ c a x₀ (right_mem_Icc.2 zero_le_one)
    (by simp [one_mul, max_eq_left hpos.le])

/-- Negative boundary regime for `hingeProxObj`: when
`c + ⟪a, proximalOp φ (Real.toNNReal β) x₀⟫ < 0`, the proximal point coincides with
`proximalOp φ (Real.toNNReal β) x₀`. -/
theorem proximalOp_hingeProxObj_of_neg {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E)
    (hneg : c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀⟫ < 0) :
    VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀ =
      VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀ := by
  simpa using proximalOp_hingeProxObj_eq_of_max_eq hφ hβ c a x₀ (left_mem_Icc.2 zero_le_one)
    (by simp [zero_mul, max_eq_right hneg.le])

/-- Root regime for `hingeProxObj`: any `u ∈ [0, 1]` satisfying
`c + ⟪a, proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫ = 0` yields the proximal point of
`hingeProxObj`. -/
theorem proximalOp_hingeProxObj_of_eq {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1)
    (heq : c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫ = 0) :
    VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀ =
      VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a) :=
  proximalOp_hingeProxObj_eq_of_max_eq hφ hβ c a x₀ hu (by simp [heq])

/-- Existence and optimality of a root `u ∈ [0, 1]` via the intermediate value theorem whenever
neither strict boundary condition holds. -/
theorem exists_root_proximalOp_hingeProxObj {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E)
    (h1 : c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • a)⟫ ≤ 0)
    (h0 : 0 ≤ c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀⟫) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1,
      c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫ = 0 ∧
      VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀ =
        VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a) := by
  set g : ℝ → ℝ := fun u ↦
    c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (continuous_add_inner_proximalOp hφ hβ c a x₀).continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (g 1) (g 0) := by
    refine ⟨?_, ?_⟩
    · simpa [g] using h1
    · simpa [g] using h0
  obtain ⟨u, hu, hu_eq⟩ := intermediate_value_Icc' zero_le_one hg_cont hmem
  exact ⟨u, hu, hu_eq, proximalOp_hingeProxObj_of_eq hφ hβ c a x₀ hu hu_eq⟩

/-- Three-regime piecewise characterization of `proximalOp (hingeProxObj c a φ) (Real.toNNReal β)`
under `IsPhiAssum lam φ` and `0 < β`. -/
theorem proximalOp_hingeProxObj_cases {lam β : ℝ} {φ : E → EReal} (hφ : IsPhiAssum lam φ)
    (hβ : 0 < β) (c : ℝ) (a x₀ : E) :
    let yPlus := VariationalAnalysis.proximalOp (hingeProxObj c a φ) (Real.toNNReal β) x₀
    let p₁ := VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • a)
    let p₀ := VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀
    (0 < c + ⟪a, p₁⟫ ∧ yPlus = p₁) ∨
    (c + ⟪a, p₀⟫ < 0 ∧ yPlus = p₀) ∨
    (c + ⟪a, p₁⟫ ≤ 0 ∧ 0 ≤ c + ⟪a, p₀⟫ ∧ ∃ u ∈ Set.Icc (0 : ℝ) 1,
      c + ⟪a, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)⟫ = 0 ∧
      yPlus = VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • a)) := by
  intro yPlus p₁ p₀
  by_cases h1 : 0 < c + ⟪a, p₁⟫
  · exact Or.inl ⟨h1, proximalOp_hingeProxObj_of_pos hφ hβ c a x₀ h1⟩
  · by_cases h0 : c + ⟪a, p₀⟫ < 0
    · exact Or.inr (Or.inl ⟨h0, proximalOp_hingeProxObj_of_neg hφ hβ c a x₀ h0⟩)
    · have h1' : c + ⟪a, p₁⟫ ≤ 0 := le_of_not_gt h1
      have h0' : 0 ≤ c + ⟪a, p₀⟫ := le_of_not_gt h0
      exact Or.inr (Or.inr ⟨h1', h0',
        exists_root_proximalOp_hingeProxObj hφ hβ c a x₀ h1' h0'⟩)

/-- Reduction of the general `ProxSPS` step `proxSPSNext` to `hingeProxObj` with
`c = fLoss x₀ s - ⟪gSel x₀ s, x₀⟫ - C s` and `a = gSel x₀ s`. -/
theorem proxSPSNext_eq_proximalOp_hingeProxObj {𝒮 : Type*} {lam β : ℝ}
    (fLoss : E → 𝒮 → ℝ) (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal}
    (hφ : IsPhiAssum lam φ) (hβ : 0 < β) (x₀ : E) (s : 𝒮) :
    proxSPSNext fLoss gSel C φ β x₀ s =
      VariationalAnalysis.proximalOp
        (hingeProxObj (fLoss x₀ s - ⟪gSel x₀ s, x₀⟫ - C s) (gSel x₀ s) φ)
        (Real.toNNReal β) x₀ := by
  set a : E := gSel x₀ s
  set c : ℝ := fLoss x₀ s - ⟪a, x₀⟫ - C s
  set τ : ℝ≥0 := Real.toNNReal β
  have hτ : 0 < τ := Real.toNNReal_pos.2 hβ
  have hτ_coe : (τ : ℝ) = β := Real.coe_toNNReal β hβ.le
  set yPlus : E := VariationalAnalysis.proximalOp (hingeProxObj c a φ) τ x₀
  have hf_eq : ∀ y : E,
      fModel (fun z ↦ fLoss z s) a (C s) x₀ y = C s + max (c + ⟪a, y⟫) 0 := fun y ↦ by
    rw [fModel_def]
    have hlin : fLoss x₀ s + ⟪a, y - x₀⟫ = C s + (c + ⟪a, y⟫) := by
      rw [inner_sub_right]
      dsimp only [c]
      ring
    rw [hlin, add_max, add_zero]
  have hyPlus_top : hingeProxObj c a φ yPlus ≠ ⊤ := VariationalAnalysis.apply_proximalOp_ne_top
    (isProperPotential_hingeProxObj c a hφ.isProper)
    ((isStronglyConvexWith_hingeProxObj c a hφ).convex_epigraph hφ.nonneg)
    (lowerSemicontinuous_hingeProxObj c a hφ) hτ x₀
  have hphi_top : φ yPlus ≠ ⊤ := fun ht ↦ by
    apply hyPlus_top
    rw [hingeProxObj_def, ht, EReal.coe_add_top]
  rw [proxSPSNext_def]
  symm
  refine (VariationalAnalysis.eq_proximalOp_iff_forall_toReal_add_le
    (isProperPotential_psiModel hφ.isProper x₀) (isStronglyConvexWith_psiModel hφ x₀)
    hφ.nonneg (lowerSemicontinuous_psiModel hφ x₀) hτ).2 ⟨?_, fun y hy ↦ ?_⟩
  · rw [psiModel_def]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hphi_top
  · have hyφ : φ y ≠ ⊤ := fun ht ↦ by
      apply hy
      rw [psiModel_def, ht, EReal.coe_add_top]
    have htoReal : ∀ z : E, φ z ≠ ⊤ →
        (psiModel (fun w ↦ fLoss w s) a (C s) φ x₀ z).toReal =
          C s + (hingeProxObj c a φ z).toReal := fun z hz ↦ by
      rw [psiModel_def, hingeProxObj_def, hf_eq z,
        ← EReal.coe_toReal hz (hφ.isProper.ne_bot z), ← EReal.coe_add, ← EReal.coe_add,
        EReal.toReal_coe, EReal.toReal_coe]
      ring
    rw [htoReal yPlus hphi_top, htoReal y hyφ, hτ_coe]
    have hy_hinge : hingeProxObj c a φ y ≠ ⊤ := by
      rw [hingeProxObj_def]
      exact EReal.add_ne_top (EReal.coe_ne_top _) hyφ
    have hineq := VariationalAnalysis.toReal_proximalOp_add_le_toReal
      (isProperPotential_hingeProxObj c a hφ.isProper) (isStronglyConvexWith_hingeProxObj c a hφ)
      hφ.nonneg (lowerSemicontinuous_hingeProxObj c a hφ) hτ x₀ hy_hinge
    rw [hτ_coe] at hineq
    linarith

/-- Three-regime piecewise characterization of the general single-step update `proxSPSNext` under
`IsPhiAssum lam φ` and `0 < β`. -/
theorem proxSPSNext_cases {𝒮 : Type*} {lam β : ℝ} (fLoss : E → 𝒮 → ℝ)
    (gSel : E → 𝒮 → E) (C : 𝒮 → ℝ) {φ : E → EReal} (hφ : IsPhiAssum lam φ) (hβ : 0 < β)
    (x₀ : E) (s : 𝒮) :
    let g := gSel x₀ s
    let xNext := proxSPSNext fLoss gSel C φ β x₀ s
    let p₁ := VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - β • g)
    let p₀ := VariationalAnalysis.proximalOp φ (Real.toNNReal β) x₀
    (C s < fLoss x₀ s + ⟪g, p₁ - x₀⟫ ∧ xNext = p₁) ∨
    (fLoss x₀ s + ⟪g, p₀ - x₀⟫ < C s ∧ xNext = p₀) ∨
    (fLoss x₀ s + ⟪g, p₁ - x₀⟫ ≤ C s ∧ C s ≤ fLoss x₀ s + ⟪g, p₀ - x₀⟫ ∧
      ∃ u ∈ Set.Icc (0 : ℝ) 1,
        fLoss x₀ s +
          ⟪g, VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • g) - x₀⟫ =
            C s ∧
        xNext = VariationalAnalysis.proximalOp φ (Real.toNNReal β) (x₀ - (u * β) • g)) := by
  intro g xNext p₁ p₀
  have hrew : ∀ w : E,
      (fLoss x₀ s - ⟪g, x₀⟫ - C s) + ⟪g, w⟫ = fLoss x₀ s + ⟪g, w - x₀⟫ - C s := fun w ↦ by
    rw [inner_sub_right]; ring
  have hcases := proximalOp_hingeProxObj_cases hφ hβ (fLoss x₀ s - ⟪g, x₀⟫ - C s) g x₀
  dsimp only at hcases
  rw [← proxSPSNext_eq_proximalOp_hingeProxObj fLoss gSel C hφ hβ x₀ s] at hcases
  rcases hcases with ⟨h1, hx⟩ | ⟨h0, hx⟩ | ⟨h1, h0, u, hu, heq, hx⟩
  · rw [hrew p₁] at h1
    exact Or.inl ⟨sub_pos.1 h1, hx⟩
  · rw [hrew p₀] at h0
    exact Or.inr (Or.inl ⟨sub_neg.1 h0, hx⟩)
  · rw [hrew p₁] at h1
    rw [hrew p₀] at h0
    rw [hrew _] at heq
    exact Or.inr (Or.inr ⟨sub_nonpos.1 h1, sub_nonneg.1 h0, u, hu, sub_eq_zero.1 heq, hx⟩)

end GeneralUpdate

/-! ### Equivalence of naive and proximal stochastic gradient steps -/

section SGDEquiv

/-- Linearized proximal-model characterization of `sgdProxStep` for quadratic regularization
`(lam / 2) * ‖·‖ ^ 2`. -/
theorem sgdProxStep_eq_proximalOp_linear {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (fx : ℝ) (g x : E) :
    VariationalAnalysis.proximalOp
        (fun y : E ↦ ((fx + ⟪g, y - x⟫ + (lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal))
        (Real.toNNReal α) x =
      sgdProxStep lam α g x := by
  set ψ : E → EReal := fun y ↦ ((fx + ⟪g, y - x⟫ + (lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
  set τ : ℝ≥0 := Real.toNNReal α
  have hτ : 0 < τ := Real.toNNReal_pos.2 hα
  have hτ_coe : (τ : ℝ) = α := Real.coe_toNNReal α hα.le
  set p : E := sgdProxStep lam α g x
  have hd : 0 < 1 + α * lam := by positivity
  have haff : ConvexOn ℝ Set.univ (fun y : E ↦ fx + ⟪g, y - x⟫) := by
    refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hlin : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
      calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
        _ = a • (y₁ - x) + b • (y₂ - x) := by module
    rw [hlin, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linarith [show a * fx + b * fx = fx by linear_combination fx * hab]
  have hψ_eq : ψ = fun y ↦
      ((fx + ⟪g, y - x⟫ : ℝ) : EReal) + (((lam / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    ext y; rw [← EReal.coe_add]
  have hconv : Convex ℝ {q : E × ℝ | ψ q.1 ≤ q.2} := by
    rw [hψ_eq]
    exact (isStronglyConvexWith_coe_add haff
      (VariationalAnalysis.isStronglyConvexWith_half_mul_norm_sq lam)
      (fun _ ↦ EReal.coe_ne_bot _)).convex_epigraph hlam
  have hgrad : (τ : ℝ)⁻¹ • (x - p) = g + lam • p := by
    have hp_id : (1 + α * lam) • p = x - α • g := by
      change (1 + α * lam) • ((1 + α * lam)⁻¹ • (x - α • g)) = x - α • g
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have hx_sub : x - p = α • (g + lam • p) := by
      calc x - p = ((1 + α * lam) • p + α • g) - p := by rw [hp_id, sub_add_cancel]
        _ = α • (g + lam • p) := by module
    rw [hτ_coe, hx_sub, smul_smul, inv_mul_cancel₀ hα.ne', one_smul]
  have hsub : (τ : ℝ)⁻¹ • (x - p) ∈ TauCeti.subdifferential (innerₗ E) ψ p := by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ E)]
    intro y
    rw [innerₗ_apply_apply, hgrad, inner_add_right, real_inner_smul_right]
    have hid : (lam / 2) * ‖y‖ ^ 2 - (lam / 2) * ‖p‖ ^ 2 - lam * ⟪y - p, p⟫ =
        (lam / 2) * ‖y - p‖ ^ 2 := by
      have hnorm : ‖y‖ ^ 2 = ‖p‖ ^ 2 + 2 * ⟪p, y - p⟫ + ‖y - p‖ ^ 2 := by
        simpa only [add_sub_cancel] using norm_add_sq_real p (y - p)
      rw [hnorm, real_inner_comm p (y - p)]
      ring
    have hinner : ⟪g, p - x⟫ + ⟪y - p, g⟫ = ⟪g, y - x⟫ := by
      have hp_y : (p - x) + (y - p) = y - x := by abel
      nth_rw 2 [real_inner_comm]
      rw [← inner_add_right, hp_y]
    linarith [show 0 ≤ (lam / 2) * ‖y - p‖ ^ 2 by positivity]
  have hmem := VariationalAnalysis.mem_moreauYosidaResolvent_of_mem_subdifferential
    (φ := ψ) hτ hsub
  have hsubsing := VariationalAnalysis.subsingleton_moreauYosidaResolvent
    (φ := ψ) hτ (fun _ ↦ EReal.coe_ne_bot _) hconv ⟨0, EReal.coe_ne_top _⟩ x
  refine VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton ?_
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy ↦ hsubsing hy hmem, fun h ↦ h ▸ hmem⟩

/-- Equivalence of `sgdProxStep lam α g x` with `sgdNaiveStep lam (α / (1 + α * lam)) g x` for
`0 ≤ lam` and `0 < α`. -/
theorem sgdProxStep_eq_sgdNaiveStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam α : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) (g x : E) :
    sgdProxStep lam α g x = sgdNaiveStep lam (α / (1 + α * lam)) g x := by
  have hd : 0 < 1 + α * lam := by positivity
  change (1 + α * lam)⁻¹ • (x - α • g) = x - (α / (1 + α * lam)) • (g + lam • x)
  have hc1 : (1 + α * lam)⁻¹ = 1 - (α / (1 + α * lam)) * lam := by
    field_simp [hd.ne']
    ring
  have hc2 : (1 + α * lam)⁻¹ * α = α / (1 + α * lam) := by ring
  rw [smul_sub, smul_add, smul_smul, smul_smul, hc2, hc1, sub_smul, one_smul]
  abel

/-- Converse equivalence of `sgdNaiveStep lam β g x` with `sgdProxStep lam α g x` for `0 ≤ lam`,
`0 < β`, and `β * lam < 1`, setting `α = β / (1 - β * lam)`. -/
theorem sgdNaiveStep_eq_sgdProxStep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam β : ℝ} (hlam : 0 ≤ lam) (hβ : 0 < β) (hbl : β * lam < 1) (g x : E) :
    let α := β / (1 - β * lam)
    0 < α ∧ α / (1 + α * lam) = β ∧ sgdNaiveStep lam β g x = sgdProxStep lam α g x := by
  intro α
  have h1 : 0 < 1 - β * lam := sub_pos.2 hbl
  have hα : 0 < α := div_pos hβ h1
  have heq : α / (1 + α * lam) = β := by
    dsimp only [α]
    field_simp [h1.ne']
    ring
  exact ⟨hα, heq, by rw [sgdProxStep_eq_sgdNaiveStep hlam hα g x, heq]⟩

end SGDEquiv

end

end Papers.arxiv_2301_04935

end
