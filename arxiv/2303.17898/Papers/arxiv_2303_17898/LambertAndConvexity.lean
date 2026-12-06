module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Rottenberg, "Information-Theoretic Study of Time-Domain Energy-Saving Techniques in
Radio Access", arXiv:2303.17898 (v1), https://arxiv.org/abs/2303.17898v1. Original paper
copyright (c) 2023 François Rottenberg, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_17898.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Appendix Lemmas: Two-Slot Uniformity and Convexity of Rate-Normalized Power Cost

Formalization of Appendix A (`lemma:uniform_should_be`), Appendix B (`lemma:convexity`), and
bounded two-slot optimality for François Rottenberg, *Information-Theoretic Study of Time-Domain
Energy-Saving Techniques in Radio Access* (`arXiv:2303.17898v1`).

## Main declarations

- **Two-slot subproblem & Appendix A (`lemma:uniform_should_be`)**: `twoSlotPartner`,
  `twoSlotObj`, `twoSlotObj_box_min`, `twoSlotObj_unconstrained_min`, and
  `uniform_active_of_optimal`.
- **Appendix B convexity (`lemma:convexity`)**: `rateCostFn`, `expRateAux`,
  `strictConvexOn_expRateAux`, `rateCostFn_strictConvexOn`, and `rateCostFn_convexOn`.

## Source correspondence

- `Section/Appendix.tex` (`lemma:uniform_should_be`): `twoSlotPartner`, `twoSlotObj`,
  `twoSlotObj_box_min`, `twoSlotObj_unconstrained_min`, and `uniform_active_of_optimal`.
- `Section/Appendix.tex` (`lemma:convexity`): `rateCostFn`, `expRateAux`,
  `strictConvexOn_expRateAux`, `rateCostFn_strictConvexOn`, and `rateCostFn_convexOn`.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2303_17898

/-! ### Two-Slot Subproblem and Appendix A (`lemma:uniform_should_be`) -/

/-- Paired normalized SNR `ρ₁(ρ₀) = (M - ρ₀) / (1 + ρ₀)` preserving `(1 + ρ₀)(1 + ρ₁) = 1 + M`
(`eq:relationship_rho_1_rho_0`). -/
@[nolint defsWithUnderscore]
def twoSlotPartner (M x : ℝ) : ℝ :=
  (M - x) / (1 + x)

/-- Definitional unfolding of `twoSlotPartner`. -/
theorem twoSlotPartner_def (M x : ℝ) :
    twoSlotPartner M x = (M - x) / (1 + x) := by
  rfl

/-- Symmetric fixed point `x_* = √(M + 1) - 1` of `twoSlotPartner M`. -/
theorem twoSlotPartner_self {M : ℝ} (hM : -1 < M) :
    let xStar : ℝ := Real.sqrt (M + 1) - 1
    twoSlotPartner M xStar = xStar := by
  intro xStar
  have hM1 : 0 < M + 1 := by linarith
  have hsq : Real.sqrt (M + 1) * Real.sqrt (M + 1) = M + 1 :=
    Real.mul_self_sqrt hM1.le
  have hs_pos : 0 < Real.sqrt (M + 1) := Real.sqrt_pos.mpr hM1
  rw [twoSlotPartner_def]
  dsimp [xStar]
  have hid : 1 + (Real.sqrt (M + 1) - 1) = Real.sqrt (M + 1) := by ring
  rw [hid, div_eq_iff hs_pos.ne']
  linarith

/-- Involution law `ρ₁(ρ₁(x)) = x` for `1 + x ≠ 0` and `-1 < M`. -/
theorem twoSlotPartner_invol {M x : ℝ} (hM : -1 < M) (hx : -1 < x) :
    twoSlotPartner M (twoSlotPartner M x) = x := by
  have hx1 : (1 + x : ℝ) ≠ 0 := by linarith
  have h1M : (1 + M : ℝ) ≠ 0 := by linarith
  rw [twoSlotPartner_def, twoSlotPartner_def]
  field_simp [hx1, h1M]
  ring

/-- Log-sum conservation `log(1 + x) + log(1 + ρ₁(x)) = log(1 + M)` for `-1 < x` and `-1 < M`. -/
theorem log_one_add_twoSlotPartner {M x : ℝ} (hM : -1 < M) (hx : -1 < x) :
    Real.log (1 + x) + Real.log (1 + twoSlotPartner M x) = Real.log (1 + M) := by
  have hx1 : 0 < 1 + x := by linarith
  have hM1 : 0 < 1 + M := by linarith
  rw [twoSlotPartner_def]
  have hid : 1 + (M - x) / (1 + x) = (1 + M) / (1 + x) := by
    field_simp [hx1.ne']
    ring
  rw [hid, Real.log_div hM1.ne' hx1.ne']
  ring

/-- `twoSlotPartner M` is strictly decreasing on `(-1, ∞)` when `-1 < M`. -/
theorem twoSlotPartner_strictAntiOn {M : ℝ} (hM : -1 < M) :
    StrictAntiOn (twoSlotPartner M) (Set.Ioi (-1)) := by
  intro x hx y hy hxy
  have hx1 : 0 < 1 + x := by linarith [Set.mem_Ioi.mp hx]
  have hy1 : 0 < 1 + y := by linarith [Set.mem_Ioi.mp hy]
  rw [twoSlotPartner_def, twoSlotPartner_def, div_lt_div_iff₀ hy1 hx1]
  nlinarith [show 0 < M + 1 by linarith]

/-- Two-slot reduced power objective `f̃(x) = x^α + ρ₁(x)^α`. -/
@[nolint defsWithUnderscore]
def twoSlotObj (M alpha x : ℝ) : ℝ :=
  x ^ alpha + (twoSlotPartner M x) ^ alpha

/-- Definitional unfolding of `twoSlotObj`. -/
theorem twoSlotObj_def (M alpha x : ℝ) :
    twoSlotObj M alpha x = x ^ alpha + (twoSlotPartner M x) ^ alpha := by
  rfl

/-- Symmetry `f̃(ρ₁(x)) = f̃(x)` for `-1 < M` and `-1 < x`. -/
theorem twoSlotObj_symm {M alpha x : ℝ} (hM : -1 < M) (hx : -1 < x) :
    twoSlotObj M alpha (twoSlotPartner M x) = twoSlotObj M alpha x := by
  rw [twoSlotObj_def, twoSlotObj_def, twoSlotPartner_invol hM hx, add_comm]

private lemma twoSlot_xStar_mem_Ioo {M : ℝ} (hM : 0 < M) :
    Real.sqrt (M + 1) - 1 ∈ Set.Ioo 0 M := by
  have hM1 : 1 < M + 1 := by linarith
  have hs_gt : 1 < Real.sqrt (M + 1) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hM1
  have hx_pos : 0 < Real.sqrt (M + 1) - 1 := by linarith
  have hsq : Real.sqrt (M + 1) * Real.sqrt (M + 1) = M + 1 :=
    Real.mul_self_sqrt (by linarith)
  have hx_lt : Real.sqrt (M + 1) - 1 < M := by nlinarith
  exact ⟨hx_pos, hx_lt⟩

private lemma twoSlotPartner_pos_of_mem_Ioo {M x : ℝ} (hx : x ∈ Set.Ioo 0 M) :
    0 < twoSlotPartner M x := by
  rw [twoSlotPartner_def]
  exact div_pos (by linarith [hx.2]) (by linarith [hx.1])

private lemma hasDerivAt_twoSlotPartner {M x : ℝ} (hx : -1 < x) :
    HasDerivAt (twoSlotPartner M) (-(M + 1) / (1 + x) ^ 2) x := by
  have hx1 : (1 + x : ℝ) ≠ 0 := by linarith
  have hnum := (hasDerivAt_const x M).fun_sub (hasDerivAt_id' x)
  have hden := (hasDerivAt_const x 1).fun_add (hasDerivAt_id' x)
  have hdiv := hnum.fun_div hden hx1
  have hfn : (fun i : ℝ ↦ (M - i) / (1 + i)) = twoSlotPartner M := rfl
  rw [hfn] at hdiv
  convert hdiv using 1
  ring

private lemma deriv_twoSlotObj {M alpha x : ℝ} (hx : x ∈ Set.Ioo 0 M) :
    deriv (twoSlotObj M alpha) x =
      alpha / (x ^ (1 - alpha) * (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha)) *
        ((M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) - (M + 1) * x ^ (1 - alpha)) := by
  have hx0 : 0 < x := hx.1
  have hMx : 0 < M - x := by linarith [hx.2]
  have h1x : 0 < 1 + x := by linarith
  have hr1 : 0 < twoSlotPartner M x := twoSlotPartner_pos_of_mem_Ioo hx
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ alpha) (1 * alpha * x ^ (alpha - 1)) x :=
    (hasDerivAt_id' x).rpow_const (Or.inl hx0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (twoSlotPartner M t) ^ alpha)
      ((-(M + 1) / (1 + x) ^ 2) * alpha * (twoSlotPartner M x) ^ (alpha - 1)) x :=
    (hasDerivAt_twoSlotPartner (by linarith)).rpow_const (Or.inl hr1.ne')
  have hsum : HasDerivAt (twoSlotObj M alpha)
      (1 * alpha * x ^ (alpha - 1) +
        (-(M + 1) / (1 + x) ^ 2) * alpha * (twoSlotPartner M x) ^ (alpha - 1)) x :=
    hd1.fun_add hd2
  rw [hsum.deriv, twoSlotPartner_def]
  have hpow_x : x ^ (alpha - 1) = (x ^ (1 - alpha))⁻¹ := by
    rw [← Real.rpow_neg hx0.le]
    congr 1; ring
  have hpow_r : ((M - x) / (1 + x)) ^ (alpha - 1) =
      (1 + x) ^ (1 - alpha) / (M - x) ^ (1 - alpha) := by
    rw [Real.div_rpow hMx.le h1x.le]
    have h1 : (M - x) ^ (alpha - 1) = ((M - x) ^ (1 - alpha))⁻¹ := by
      rw [← Real.rpow_neg hMx.le]
      congr 1; ring
    have h2 : (1 + x) ^ (alpha - 1) = ((1 + x) ^ (1 - alpha))⁻¹ := by
      rw [← Real.rpow_neg h1x.le]
      congr 1; ring
    rw [h1, h2, div_eq_mul_inv, inv_inv, mul_comm]
    rfl
  have hpow_1x' : (1 + x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) = (1 + x) ^ 2 := by
    rw [← Real.rpow_add h1x]
    have h2 : (1 - alpha) + (1 + alpha) = (2 : ℝ) := by ring
    rw [h2, Real.rpow_two]
  rw [hpow_x, hpow_r]
  have hx_ne : x ^ (1 - alpha) ≠ 0 := (Real.rpow_pos_of_pos hx0 _).ne'
  have hMx_ne : (M - x) ^ (1 - alpha) ≠ 0 := (Real.rpow_pos_of_pos hMx _).ne'
  have h1x_ne : (1 + x) ^ (1 + alpha) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  field_simp [hx_ne, hMx_ne, h1x_ne, h1x.ne']
  calc alpha * ((1 + x) ^ 2 * (M - x) ^ (1 - alpha) +
          -(x ^ (1 - alpha) * (M + 1) * (1 + x) ^ (1 - alpha))) * (1 + x) ^ (1 + alpha)
      = alpha * (1 + x) ^ 2 * (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) -
          alpha * x ^ (1 - alpha) * (M + 1) *
            ((1 + x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha)) := by ring
    _ = alpha * (1 + x) ^ 2 * (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) -
          alpha * x ^ (1 - alpha) * (M + 1) * (1 + x) ^ 2 := by rw [hpow_1x']
    _ = alpha * (1 + x) ^ 2 *
          ((M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) - x ^ (1 - alpha) * (M + 1)) := by ring

private def twoSlotPhi (M alpha x : ℝ) : ℝ :=
  (1 - alpha) * Real.log (M - x) + (1 + alpha) * Real.log (1 + x) -
    (1 - alpha) * Real.log x

private lemma continuousOn_twoSlotPhi (M alpha : ℝ) :
    ContinuousOn (twoSlotPhi M alpha) (Set.Ioo 0 M) := by
  refine ((continuousOn_const.fun_mul
    ((continuous_const.sub (continuous_id' (X := ℝ))).continuousOn.log
      fun x hx ↦ ne_of_gt (by dsimp; linarith [hx.2]))).fun_add
    (continuousOn_const.fun_mul
      ((continuous_const.add (continuous_id' (X := ℝ))).continuousOn.log
        fun x hx ↦ ne_of_gt (by dsimp; linarith [hx.1])))).fun_sub
    (continuousOn_const.fun_mul
      ((continuous_id' (X := ℝ)).continuousOn.log fun x hx ↦ ne_of_gt hx.1))

private lemma twoSlotPhi_xStar {M : ℝ} (hM : 0 < M) (alpha : ℝ) :
    twoSlotPhi M alpha (Real.sqrt (M + 1) - 1) = Real.log (M + 1) := by
  set xStar : ℝ := Real.sqrt (M + 1) - 1
  have hx : xStar ∈ Set.Ioo 0 M := twoSlot_xStar_mem_Ioo hM
  have hx0 : 0 < xStar := hx.1
  have h1x : 0 < 1 + xStar := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hself : (M - xStar) / (1 + xStar) = xStar := twoSlotPartner_self (by linarith)
  have hMx : M - xStar = xStar * (1 + xStar) := (div_eq_iff h1x.ne').mp hself
  have hsq : (1 + xStar) * (1 + xStar) = M + 1 := by
    dsimp [xStar]
    have h := Real.mul_self_sqrt hM1.le
    linarith
  rw [twoSlotPhi, hMx, Real.log_mul hx0.ne' h1x.ne']
  have hlog_sq : Real.log (M + 1) = 2 * Real.log (1 + xStar) := by
    rw [← hsq, Real.log_mul h1x.ne' h1x.ne']
    ring
  rw [hlog_sq]
  ring

private lemma deriv_twoSlotObj_pos_of_phi_gt {M alpha x : ℝ} (hα0 : 0 < alpha)
    (hx : x ∈ Set.Ioo 0 M) (hphi : Real.log (M + 1) < twoSlotPhi M alpha x) :
    0 < deriv (twoSlotObj M alpha) x := by
  rw [deriv_twoSlotObj hx]
  have hx0 : 0 < x := hx.1
  have hMx : 0 < M - x := by linarith [hx.2]
  have h1x : 0 < 1 + x := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hpref : 0 < alpha / (x ^ (1 - alpha) * (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha)) := by
    positivity
  have hexp_lt :
      Real.exp (Real.log (M + 1) + (1 - alpha) * Real.log x) <
        Real.exp ((1 - alpha) * Real.log (M - x) + (1 + alpha) * Real.log (1 + x)) := by
    rw [Real.exp_lt_exp]
    rw [twoSlotPhi] at hphi
    linarith
  have hlhs : Real.exp (Real.log (M + 1) + (1 - alpha) * Real.log x) =
      (M + 1) * x ^ (1 - alpha) := by
    rw [Real.exp_add, Real.exp_log hM1, mul_comm (1 - alpha), Real.exp_mul, Real.exp_log hx0]
  have hrhs : Real.exp ((1 - alpha) * Real.log (M - x) + (1 + alpha) * Real.log (1 + x)) =
      (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) := by
    rw [Real.exp_add, mul_comm (1 - alpha), Real.exp_mul, Real.exp_log hMx,
      mul_comm (1 + alpha), Real.exp_mul, Real.exp_log h1x]
  rw [hlhs, hrhs] at hexp_lt
  exact mul_pos hpref (sub_pos.mpr hexp_lt)

private lemma deriv_twoSlotObj_neg_of_phi_lt {M alpha x : ℝ} (hα0 : 0 < alpha)
    (hx : x ∈ Set.Ioo 0 M) (hphi : twoSlotPhi M alpha x < Real.log (M + 1)) :
    deriv (twoSlotObj M alpha) x < 0 := by
  rw [deriv_twoSlotObj hx]
  have hx0 : 0 < x := hx.1
  have hMx : 0 < M - x := by linarith [hx.2]
  have h1x : 0 < 1 + x := by linarith
  have hM1 : 0 < M + 1 := by linarith
  have hpref : 0 < alpha / (x ^ (1 - alpha) * (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha)) := by
    positivity
  have hexp_lt :
      Real.exp ((1 - alpha) * Real.log (M - x) + (1 + alpha) * Real.log (1 + x)) <
        Real.exp (Real.log (M + 1) + (1 - alpha) * Real.log x) := by
    rw [Real.exp_lt_exp]
    rw [twoSlotPhi] at hphi
    linarith
  have hrhs : Real.exp (Real.log (M + 1) + (1 - alpha) * Real.log x) =
      (M + 1) * x ^ (1 - alpha) := by
    rw [Real.exp_add, Real.exp_log hM1, mul_comm (1 - alpha), Real.exp_mul, Real.exp_log hx0]
  have hlhs : Real.exp ((1 - alpha) * Real.log (M - x) + (1 + alpha) * Real.log (1 + x)) =
      (M - x) ^ (1 - alpha) * (1 + x) ^ (1 + alpha) := by
    rw [Real.exp_add, mul_comm (1 - alpha), Real.exp_mul, Real.exp_log hMx,
      mul_comm (1 + alpha), Real.exp_mul, Real.exp_log h1x]
  rw [hlhs, hrhs] at hexp_lt
  exact mul_neg_of_pos_of_neg hpref (sub_neg.mpr hexp_lt)

private def twoSlotQuad (M alpha x : ℝ) : ℝ :=
  -(1 + alpha) * x ^ 2 + 2 * alpha * M * x - (1 - alpha) * M

private lemma deriv_twoSlotPhi {M alpha x : ℝ} (hx : x ∈ Set.Ioo 0 M) :
    deriv (twoSlotPhi M alpha) x = twoSlotQuad M alpha x / (x * (1 + x) * (M - x)) := by
  have hx0 : 0 < x := hx.1
  have hMx : 0 < M - x := by linarith [hx.2]
  have h1x : 0 < 1 + x := by linarith
  have h1 := (hasDerivAt_const x (1 - alpha)).fun_mul
    (((hasDerivAt_const x M).fun_sub (hasDerivAt_id' x)).log hMx.ne')
  have h2 := (hasDerivAt_const x (1 + alpha)).fun_mul
    (((hasDerivAt_const x 1).fun_add (hasDerivAt_id' x)).log h1x.ne')
  have h3 := (hasDerivAt_const x (1 - alpha)).fun_mul ((hasDerivAt_id' x).log hx0.ne')
  have htot := (h1.fun_add h2).fun_sub h3
  have hfn :
      (fun i : ℝ ↦
        (1 - alpha) * Real.log (M - i) + (1 + alpha) * Real.log (1 + i) -
          (1 - alpha) * Real.log i) =
      twoSlotPhi M alpha := rfl
  rw [hfn] at htot
  rw [htot.deriv, twoSlotQuad]
  field_simp [hx0.ne', h1x.ne', hMx.ne']
  ring

private lemma twoSlotObj_Icc_xStar {M alpha : ℝ} (hM : 0 < M)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) :
    let xStar : ℝ := Real.sqrt (M + 1) - 1
    ∀ a y b : ℝ, a ∈ Set.Icc 0 xStar → y ∈ Set.Icc 0 xStar → b ∈ Set.Icc 0 xStar →
      a ≤ y → y ≤ b →
      min (twoSlotObj M alpha a) (twoSlotObj M alpha b) ≤ twoSlotObj M alpha y ∧
        (a < y → y < b →
          min (twoSlotObj M alpha a) (twoSlotObj M alpha b) < twoSlotObj M alpha y) := by
  intro xStar a y b ha hy hb hay hyb
  have hxStar : xStar ∈ Set.Ioo 0 M := twoSlot_xStar_mem_Ioo hM
  have hcont_obj : ContinuousOn (twoSlotObj M alpha) (Set.Icc 0 M) := by
    refine ((continuous_id' (X := ℝ)).continuousOn.rpow_const
      (fun _ _ ↦ Or.inr hα0.le)).fun_add ?_
    refine ContinuousOn.rpow_const ?_ (fun _ _ ↦ Or.inr hα0.le)
    exact ContinuousOn.div
      (continuous_const.sub (continuous_id' (X := ℝ))).continuousOn
      (continuous_const.add (continuous_id' (X := ℝ))).continuousOn
      (fun x hx ↦ by dsimp; linarith [hx.1])
  by_cases hdisc : alpha ^ 2 * (M + 1) ≤ 1
  · have hanti_phi : StrictAntiOn (twoSlotPhi M alpha) (Set.Ioc 0 xStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 xStar)
        ((continuousOn_twoSlotPhi M alpha).mono (fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 hxStar.2⟩))
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨hx.1, lt_trans hx.2 hxStar.2⟩
      rw [deriv_twoSlotPhi hxM]
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < M - x := by linarith [hxM.2]
      have hden : 0 < x * (1 + x) * (M - x) := mul_pos (mul_pos hx.1 h1) h2
      refine div_neg_of_neg_of_pos ?_ hden
      have hid : -(1 + alpha) * twoSlotQuad M alpha x =
          ((1 + alpha) * x - alpha * M) ^ 2 + M * (1 - alpha ^ 2 * (M + 1)) := by
        rw [twoSlotQuad]
        ring
      have hpos_neg : 0 < -(1 + alpha) * twoSlotQuad M alpha x := by
        rw [hid]
        rcases eq_or_lt_of_le hdisc with heq | hlt
        · have hM1 : 0 < M + 1 := by linarith
          have h1x : 0 < 1 + xStar := by linarith [hxStar.1]
          have hsq_x : (1 + xStar) * (1 + xStar) = M + 1 := by
            dsimp [xStar]
            have h := Real.mul_self_sqrt hM1.le
            linarith
          have hsq_eq : (alpha * (1 + xStar)) ^ 2 = 1 ^ 2 := by
            calc (alpha * (1 + xStar)) ^ 2 = alpha ^ 2 * ((1 + xStar) * (1 + xStar)) := by ring
              _ = alpha ^ 2 * (M + 1) := by rw [hsq_x]
              _ = 1 ^ 2 := by rw [heq]; norm_num
          have hax : alpha * (1 + xStar) = 1 :=
            (sq_eq_sq₀ (by positivity) zero_le_one).mp hsq_eq
          have hMx : M = xStar * (2 + xStar) := by linarith
          have hlin : (1 + alpha) * x - alpha * M = (1 + alpha) * (x - xStar) := by
            rw [hMx]
            calc (1 + alpha) * x - alpha * (xStar * (2 + xStar))
                = (1 + alpha) * (x - xStar) + xStar * (1 - alpha * (1 + xStar)) := by ring
              _ = (1 + alpha) * (x - xStar) := by rw [hax]; ring
          rw [hlin]
          have hne : (1 + alpha) * (x - xStar) ≠ 0 :=
            mul_ne_zero (by linarith) (sub_ne_zero.mpr hx.2.ne)
          have hsq_pos : 0 < ((1 + alpha) * (x - xStar)) ^ 2 := sq_pos_of_ne_zero hne
          have hrest : M * (1 - alpha ^ 2 * (M + 1)) = 0 := by rw [heq]; ring
          linarith
        · have hsq_nonneg : 0 ≤ ((1 + alpha) * x - alpha * M) ^ 2 := sq_nonneg _
          have hrest_pos : 0 < M * (1 - alpha ^ 2 * (M + 1)) := mul_pos hM (by linarith)
          linarith
      nlinarith
    have hmono_obj : StrictMonoOn (twoSlotObj M alpha) (Set.Icc 0 xStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 xStar)
        (hcont_obj.mono (Set.Icc_subset_Icc_right hxStar.2.le)) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨hx.1, lt_trans hx.2 hxStar.2⟩
      have hphi : Real.log (M + 1) < twoSlotPhi M alpha x := by
        rw [← twoSlotPhi_xStar hM alpha]
        exact hanti_phi ⟨hx.1, hx.2.le⟩ ⟨hxStar.1, le_rfl⟩ hx.2
      exact deriv_twoSlotObj_pos_of_phi_gt hα0 hxM hphi
    refine ⟨le_trans (min_le_left _ _) (hmono_obj.monotoneOn ha hy hay), fun h1 _ ↦ ?_⟩
    exact lt_of_le_of_lt (min_le_left _ _) (hmono_obj ha hy h1)
  · push Not at hdisc
    have hM1 : 0 < M + 1 := by linarith
    have hD_pos : 0 < M * (alpha ^ 2 * (M + 1) - 1) := mul_pos hM (by linarith)
    set sD : ℝ := Real.sqrt (M * (alpha ^ 2 * (M + 1) - 1))
    have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hD_pos
    have hsD_sq : sD * sD = M * (alpha ^ 2 * (M + 1) - 1) := Real.mul_self_sqrt hD_pos.le
    set r1 : ℝ := (alpha * M - sD) / (1 + alpha)
    set r2 : ℝ := (alpha * M + sD) / (1 + alpha)
    have h1α_pos : 0 < 1 + alpha := by linarith
    have hquad_fact : ∀ x : ℝ,
        twoSlotQuad M alpha x = -(1 + alpha) * (x - r1) * (x - r2) := by
      intro x
      dsimp [r1, r2]
      have hid : -(1 + alpha) * (x - (alpha * M - sD) / (1 + alpha)) *
          (x - (alpha * M + sD) / (1 + alpha)) =
          -(1 + alpha) * x ^ 2 + 2 * alpha * M * x -
            (alpha ^ 2 * M ^ 2 - sD * sD) / (1 + alpha) := by
        field_simp [h1α_pos.ne']
        ring
      rw [hid, hsD_sq, twoSlotQuad]
      have hnum : alpha ^ 2 * M ^ 2 - M * (alpha ^ 2 * (M + 1) - 1) =
          (1 + alpha) * ((1 - alpha) * M) := by ring
      rw [hnum, mul_div_cancel_left₀ _ h1α_pos.ne']
    have hr1_pos : 0 < r1 := by
      dsimp [r1]
      refine div_pos ?_ h1α_pos
      have hsq_lt : sD * sD < (alpha * M) * (alpha * M) := by
        rw [hsD_sq]
        have hdiff : (alpha * M) * (alpha * M) - M * (alpha ^ 2 * (M + 1) - 1) =
            M * (1 - alpha) * (1 + alpha) := by ring
        have h1m : 0 < 1 - alpha := by linarith
        have hpos : 0 < M * (1 - alpha) * (1 + alpha) := mul_pos (mul_pos hM h1m) h1α_pos
        linarith
      have hsD_lt : sD < alpha * M :=
        (mul_self_lt_mul_self_iff hsD_pos.le (mul_nonneg hα0.le hM.le)).mpr hsq_lt
      linarith
    have hr1_lt_r2 : r1 < r2 := by
      dsimp [r1, r2]
      exact div_lt_div_of_pos_right (by linarith) h1α_pos
    have hxStar_pos_quad : 0 < twoSlotQuad M alpha xStar := by
      have h1x : 0 < 1 + xStar := by linarith [hxStar.1]
      have hsq_x : (1 + xStar) * (1 + xStar) = M + 1 := by
        dsimp [xStar]
        have h := Real.mul_self_sqrt hM1.le
        linarith
      have hax : 1 < alpha * (1 + xStar) := by
        have h1 : (1 : ℝ) ^ 2 < (alpha * (1 + xStar)) ^ 2 := by
          calc (1 : ℝ) ^ 2 = 1 := one_pow 2
            _ < alpha ^ 2 * (M + 1) := hdisc
            _ = alpha ^ 2 * ((1 + xStar) * (1 + xStar)) := by rw [hsq_x]
            _ = (alpha * (1 + xStar)) ^ 2 := by ring
        have hax_nn : 0 ≤ alpha * (1 + xStar) := mul_nonneg hα0.le h1x.le
        exact (sq_lt_sq₀ zero_le_one hax_nn).mp h1
      have hMx : M = xStar * (2 + xStar) := by linarith
      have hq : twoSlotQuad M alpha xStar =
          2 * xStar * (1 + xStar) * (alpha * (1 + xStar) - 1) := by
        rw [twoSlotQuad, hMx]
        ring
      rw [hq]
      exact mul_pos (mul_pos (mul_pos two_pos hxStar.1) h1x) (by linarith)
    have hr1_lt_xStar : r1 < xStar := by
      rw [hquad_fact] at hxStar_pos_quad
      by_contra hnot
      push Not at hnot
      have hnp : 0 ≤ (xStar - r1) * (xStar - r2) :=
        mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hnot)
          (sub_neg.mpr (lt_of_le_of_lt hnot hr1_lt_r2)).le
      have hnonpos : -(1 + alpha) * ((xStar - r1) * (xStar - r2)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) hnp
      rw [mul_assoc] at hxStar_pos_quad
      exact hxStar_pos_quad.not_ge hnonpos
    have hanti_phi_left : StrictAntiOn (twoSlotPhi M alpha) (Set.Ioc 0 r1) := by
      refine strictAntiOn_of_deriv_neg (convex_Ioc 0 r1)
        ((continuousOn_twoSlotPhi M alpha).mono
          (fun x hx ↦ ⟨hx.1, lt_of_le_of_lt hx.2 (lt_trans hr1_lt_xStar hxStar.2)⟩))
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨hx.1, lt_trans hx.2 (lt_trans hr1_lt_xStar hxStar.2)⟩
      rw [deriv_twoSlotPhi hxM, hquad_fact]
      have h1 : 0 < 1 + x := by linarith [hx.1]
      have h2 : 0 < M - x := by linarith [hxM.2]
      have hden : 0 < x * (1 + x) * (M - x) := mul_pos (mul_pos hx.1 h1) h2
      have hprod : 0 < (x - r1) * (x - r2) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hx.2) (sub_neg.mpr (lt_trans hx.2 hr1_lt_r2))
      have hnum : -(1 + alpha) * (x - r1) * (x - r2) < 0 := by
        rw [mul_assoc]
        exact mul_neg_of_neg_of_pos (by linarith) hprod
      exact div_neg_of_neg_of_pos hnum hden
    have hmono_phi_mid : StrictMonoOn (twoSlotPhi M alpha) (Set.Icc r1 xStar) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc r1 xStar)
        ((continuousOn_twoSlotPhi M alpha).mono
          (fun x hx ↦ ⟨lt_of_lt_of_le hr1_pos hx.1, lt_of_le_of_lt hx.2 hxStar.2⟩))
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨lt_trans hr1_pos hx.1, lt_trans hx.2 hxStar.2⟩
      rw [deriv_twoSlotPhi hxM, hquad_fact]
      have h1 : 0 < 1 + x := by linarith [hxM.1]
      have h2 : 0 < M - x := by linarith [hxM.2]
      have hden : 0 < x * (1 + x) * (M - x) := mul_pos (mul_pos hxM.1 h1) h2
      have hr2_gt : xStar < r2 := by
        rw [hquad_fact] at hxStar_pos_quad
        by_contra hnot
        push Not at hnot
        have hnp : 0 ≤ (xStar - r1) * (xStar - r2) :=
          mul_nonneg (sub_pos.mpr hr1_lt_xStar).le (sub_nonneg.mpr hnot)
        have hnonpos : -(1 + alpha) * ((xStar - r1) * (xStar - r2)) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) hnp
        rw [mul_assoc] at hxStar_pos_quad
        exact hxStar_pos_quad.not_ge hnonpos
      have hprod : (x - r1) * (x - r2) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hx.1) (sub_neg.mpr (lt_trans hx.2 hr2_gt))
      have hnum : 0 < -(1 + alpha) * (x - r1) * (x - r2) := by
        rw [mul_assoc]
        exact mul_pos_of_neg_of_neg (by linarith) hprod
      exact div_pos hnum hden
    have hphi_r1_lt : twoSlotPhi M alpha r1 < Real.log (M + 1) := by
      rw [← twoSlotPhi_xStar hM alpha]
      exact hmono_phi_mid ⟨le_rfl, hr1_lt_xStar.le⟩ ⟨hr1_lt_xStar.le, le_rfl⟩ hr1_lt_xStar
    set B : ℝ := (M + 1) ^ (1 / (1 - alpha))
    have hB_gt1 : 1 < B := Real.one_lt_rpow (by linarith : 1 < M + 1) (by positivity)
    set c : ℝ := min (r1 / 2) (M / (4 * B))
    have hc_pos : 0 < c := lt_min (by linarith) (by positivity)
    have hc_lt_r1 : c < r1 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hc_le_halfM : c ≤ M / 2 := by
      calc c ≤ M / (4 * B) := min_le_right _ _
        _ ≤ M / 2 := div_le_div_of_nonneg_left hM.le zero_lt_two (by linarith)
    have hphi_c_gt : Real.log (M + 1) < twoSlotPhi M alpha c := by
      have hMc : M / 2 ≤ M - c := by linarith
      have h1c : 1 < 1 + c := by linarith
      have hlog1 : Real.log (M / 2) ≤ Real.log (M - c) := Real.log_le_log (by positivity) hMc
      have hlog2 : 0 < Real.log (1 + c) := Real.log_pos h1c
      have hlog_div : Real.log (M / 2) - Real.log c = Real.log (M / (2 * c)) := by
        rw [← Real.log_div (by positivity) hc_pos.ne']
        congr 1; field_simp [hc_pos.ne']
      have hB_lt_ratio : B < M / (2 * c) := by
        have hc_le : c ≤ M / (4 * B) := min_le_right _ _
        rw [lt_div_iff₀ (by positivity)]
        have hid_B : B * (2 * (M / (4 * B))) = M / 2 := by
          field_simp [hB_gt1.ne']
          ring
        calc B * (2 * c) ≤ B * (2 * (M / (4 * B))) := by gcongr
          _ = M / 2 := hid_B
          _ < M := by linarith
      have hlog_B : Real.log (M + 1) = (1 - alpha) * Real.log B := by
        dsimp [B]
        rw [Real.log_rpow hM1]
        have h1α_ne : (1 - alpha : ℝ) ≠ 0 := sub_ne_zero.mpr hα1.ne'
        field_simp [h1α_ne]
      have hlog_lt : Real.log B < Real.log (M / (2 * c)) :=
        Real.log_lt_log (by positivity) hB_lt_ratio
      rw [twoSlotPhi]
      nlinarith
    have hcont_c_r1 : ContinuousOn (twoSlotPhi M alpha) (Set.Icc c r1) :=
      (continuousOn_twoSlotPhi M alpha).mono fun x hx ↦
        ⟨lt_of_lt_of_le hc_pos hx.1, lt_of_le_of_lt hx.2 (lt_trans hr1_lt_xStar hxStar.2)⟩
    obtain ⟨x1, hx1_Icc, hx1_eq⟩ := intermediate_value_Icc' hc_lt_r1.le hcont_c_r1
      ⟨hphi_r1_lt.le, hphi_c_gt.le⟩
    have hx1_pos : 0 < x1 := lt_of_lt_of_le hc_pos hx1_Icc.1
    have hx1_lt_r1 : x1 < r1 := by
      rcases eq_or_lt_of_le hx1_Icc.2 with rfl | hlt
      · exact False.elim (hphi_r1_lt.ne hx1_eq)
      · exact hlt
    have hx1_lt_xStar : x1 < xStar := lt_trans hx1_lt_r1 hr1_lt_xStar
    have hmono_obj_1 : StrictMonoOn (twoSlotObj M alpha) (Set.Icc 0 x1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 x1)
        (hcont_obj.mono (Set.Icc_subset_Icc_right (lt_trans hx1_lt_xStar hxStar.2).le))
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨hx.1, lt_trans hx.2 (lt_trans hx1_lt_xStar hxStar.2)⟩
      have hphi : Real.log (M + 1) < twoSlotPhi M alpha x := by
        rw [← hx1_eq]
        exact hanti_phi_left ⟨hx.1, (lt_trans hx.2 hx1_lt_r1).le⟩ ⟨hx1_pos, hx1_lt_r1.le⟩ hx.2
      exact deriv_twoSlotObj_pos_of_phi_gt hα0 hxM hphi
    have hanti_obj_2 : StrictAntiOn (twoSlotObj M alpha) (Set.Icc x1 xStar) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc x1 xStar)
        (hcont_obj.mono (Set.Icc_subset_Icc (hx1_pos.le) hxStar.2.le))
        fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hxM : x ∈ Set.Ioo 0 M := ⟨lt_trans hx1_pos hx.1, lt_trans hx.2 hxStar.2⟩
      have hphi : twoSlotPhi M alpha x < Real.log (M + 1) := by
        rcases le_total x r1 with hxr1 | hr1x
        · rw [← hx1_eq]
          exact hanti_phi_left ⟨hx1_pos, hx1_lt_r1.le⟩ ⟨lt_trans hx1_pos hx.1, hxr1⟩ hx.1
        · rw [← twoSlotPhi_xStar hM alpha]
          exact hmono_phi_mid ⟨hr1x, hx.2.le⟩ ⟨hr1_lt_xStar.le, le_rfl⟩ hx.2
      exact deriv_twoSlotObj_neg_of_phi_lt hα0 hxM hphi
    rcases le_total y x1 with hyx1 | hx1y
    · refine ⟨le_trans (min_le_left _ _) (hmono_obj_1.monotoneOn
        ⟨ha.1, le_trans hay hyx1⟩ ⟨hy.1, hyx1⟩ hay), fun h1 _ ↦ ?_⟩
      exact lt_of_le_of_lt (min_le_left _ _)
        (hmono_obj_1 ⟨ha.1, le_trans hay hyx1⟩ ⟨hy.1, hyx1⟩ h1)
    · refine ⟨le_trans (min_le_right _ _) (hanti_obj_2.antitoneOn
        ⟨hx1y, hy.2⟩ ⟨le_trans hx1y hyb, hb.2⟩ hyb), fun _ h2 ↦ ?_⟩
      exact lt_of_le_of_lt (min_le_right _ _)
        (hanti_obj_2 ⟨hx1y, hy.2⟩ ⟨le_trans hx1y hyb, hb.2⟩ h2)

private lemma twoSlotObj_xStar_Icc_M {M alpha : ℝ} (hM : 0 < M)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) :
    let xStar : ℝ := Real.sqrt (M + 1) - 1
    ∀ a y b : ℝ, a ∈ Set.Icc xStar M → y ∈ Set.Icc xStar M → b ∈ Set.Icc xStar M →
      a ≤ y → y ≤ b →
      min (twoSlotObj M alpha a) (twoSlotObj M alpha b) ≤ twoSlotObj M alpha y ∧
        (a < y → y < b →
          min (twoSlotObj M alpha a) (twoSlotObj M alpha b) < twoSlotObj M alpha y) := by
  intro xStar a y b ha hy hb hay hyb
  have hxStar : xStar ∈ Set.Ioo 0 M := twoSlot_xStar_mem_Ioo hM
  have hanti_r : StrictAntiOn (twoSlotPartner M) (Set.Ici 0) :=
    (twoSlotPartner_strictAntiOn (by linarith)).mono fun z (hz : 0 ≤ z) ↦ (by linarith : -1 < z)
  have hr_self : twoSlotPartner M xStar = xStar := twoSlotPartner_self (by linarith)
  have hr_M : twoSlotPartner M M = 0 := by rw [twoSlotPartner_def, sub_self, zero_div]
  have hz_mem0 : ∀ {z : ℝ}, z ∈ Set.Icc xStar M → z ∈ Set.Ici (0 : ℝ) :=
    fun hz ↦ le_trans hxStar.1.le hz.1
  have hz_pos : ∀ {z : ℝ}, z ∈ Set.Icc xStar M → -1 < z := fun hz ↦ by linarith [hxStar.1, hz.1]
  have hmem : ∀ z : ℝ, z ∈ Set.Icc xStar M → twoSlotPartner M z ∈ Set.Icc 0 xStar := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rw [← hr_M]
      exact hanti_r.antitoneOn (hz_mem0 hz) hM.le hz.2
    · rw [← hr_self]
      exact hanti_r.antitoneOn hxStar.1.le (hz_mem0 hz) hz.1
  have hba' : twoSlotPartner M b ≤ twoSlotPartner M y :=
    hanti_r.antitoneOn (hz_mem0 hy) (hz_mem0 hb) hyb
  have hya' : twoSlotPartner M y ≤ twoSlotPartner M a :=
    hanti_r.antitoneOn (hz_mem0 ha) (hz_mem0 hy) hay
  have hres := twoSlotObj_Icc_xStar hM hα0 hα1 (twoSlotPartner M b) (twoSlotPartner M y)
    (twoSlotPartner M a) (hmem b hb) (hmem y hy) (hmem a ha) hba' hya'
  rw [twoSlotObj_symm (by linarith) (hz_pos hb),
    twoSlotObj_symm (by linarith) (hz_pos hy),
    twoSlotObj_symm (by linarith) (hz_pos ha), min_comm] at hres
  refine ⟨hres.1, fun h1 h2 ↦ hres.2 ?_ ?_⟩
  · exact hanti_r (hz_mem0 hy) (hz_mem0 hb) h2
  · exact hanti_r (hz_mem0 ha) (hz_mem0 hy) h1

/-- Bounded two-slot optimality on any subbox `[u, v] ⊆ [0, M]` for `M > 0` and `α ∈ (0, 1)`:
any point in `(u, v) \ {√(M + 1) - 1}` is strictly beaten by an endpoint `u`, `v`, or the
symmetric point `x_* = √(M + 1) - 1` (whenever `x_* ∈ [u, v]`). -/
theorem twoSlotObj_box_min {M alpha u v y : ℝ} (hM : 0 < M)
    (hα0 : 0 < alpha) (hα1 : alpha < 1)
    (hu0 : 0 ≤ u) (hvM : v ≤ M) (hyu : u ≤ y) (hyv : y ≤ v) :
    let xStar : ℝ := Real.sqrt (M + 1) - 1
    (∃ z ∈ Set.Icc u v, twoSlotObj M alpha z ≤ twoSlotObj M alpha y ∧
      (z = u ∨ z = v ∨ (z = xStar ∧ xStar ∈ Set.Icc u v))) ∧
    ((u < y ∧ y < v ∧ y ≠ xStar) →
      ∃ z ∈ Set.Icc u v, twoSlotObj M alpha z < twoSlotObj M alpha y ∧
        (z = u ∨ z = v ∨ (z = xStar ∧ xStar ∈ Set.Icc u v))) := by
  intro xStar
  have hxStar : xStar ∈ Set.Ioo 0 M := twoSlot_xStar_mem_Ioo hM
  have huv : u ≤ v := le_trans hyu hyv
  rcases le_total xStar u with hux | hxu
  · have hres := twoSlotObj_xStar_Icc_M hM hα0 hα1 u y v
      ⟨hux, le_trans huv hvM⟩ ⟨le_trans hux hyu, le_trans hyv hvM⟩
      ⟨le_trans hux huv, hvM⟩ hyu hyv
    refine ⟨?_, fun ⟨h1, h2, _⟩ ↦ ?_⟩
    · rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha v) with hle | hle
      · refine ⟨u, ⟨le_rfl, huv⟩, ?_, Or.inl rfl⟩
        exact le_trans (le_min le_rfl hle) hres.1
      · refine ⟨v, ⟨huv, le_rfl⟩, ?_, Or.inr (Or.inl rfl)⟩
        exact le_trans (le_min hle le_rfl) hres.1
    · have hlt := hres.2 h1 h2
      rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha v) with hle | hle
      · exact ⟨u, ⟨le_rfl, huv⟩, lt_of_le_of_lt (le_min le_rfl hle) hlt, Or.inl rfl⟩
      · exact ⟨v, ⟨huv, le_rfl⟩, lt_of_le_of_lt (le_min hle le_rfl) hlt, Or.inr (Or.inl rfl)⟩
  · rcases le_total v xStar with hvx | hxv
    · have hres := twoSlotObj_Icc_xStar hM hα0 hα1 u y v
        ⟨hu0, le_trans huv hvx⟩ ⟨le_trans hu0 hyu, le_trans hyv hvx⟩
        ⟨le_trans hu0 huv, hvx⟩ hyu hyv
      refine ⟨?_, fun ⟨h1, h2, _⟩ ↦ ?_⟩
      · rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha v) with hle | hle
        · refine ⟨u, ⟨le_rfl, huv⟩, ?_, Or.inl rfl⟩
          exact le_trans (le_min le_rfl hle) hres.1
        · refine ⟨v, ⟨huv, le_rfl⟩, ?_, Or.inr (Or.inl rfl)⟩
          exact le_trans (le_min hle le_rfl) hres.1
      · have hlt := hres.2 h1 h2
        rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha v) with hle | hle
        · exact ⟨u, ⟨le_rfl, huv⟩, lt_of_le_of_lt (le_min le_rfl hle) hlt, Or.inl rfl⟩
        · exact ⟨v, ⟨huv, le_rfl⟩, lt_of_le_of_lt (le_min hle le_rfl) hlt, Or.inr (Or.inl rfl)⟩
    · have hx_mem : xStar ∈ Set.Icc u v := ⟨hxu, hxv⟩
      rcases le_total y xStar with hyx | hxy
      · have hres := twoSlotObj_Icc_xStar hM hα0 hα1 u y xStar
          ⟨hu0, hxu⟩ ⟨le_trans hu0 hyu, hyx⟩ ⟨hxStar.1.le, le_rfl⟩ hyu hyx
        refine ⟨?_, fun ⟨h1, _, hne⟩ ↦ ?_⟩
        · rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha xStar) with hle | hle
          · refine ⟨u, ⟨le_rfl, huv⟩, ?_, Or.inl rfl⟩
            exact le_trans (le_min le_rfl hle) hres.1
          · refine ⟨xStar, hx_mem, ?_, Or.inr (Or.inr ⟨rfl, hx_mem⟩)⟩
            exact le_trans (le_min hle le_rfl) hres.1
        · have hy_lt : y < xStar := lt_of_le_of_ne hyx hne
          have hlt := hres.2 h1 hy_lt
          rcases le_total (twoSlotObj M alpha u) (twoSlotObj M alpha xStar) with hle | hle
          · exact ⟨u, ⟨le_rfl, huv⟩, lt_of_le_of_lt (le_min le_rfl hle) hlt, Or.inl rfl⟩
          · exact ⟨xStar, hx_mem, lt_of_le_of_lt (le_min hle le_rfl) hlt,
              Or.inr (Or.inr ⟨rfl, hx_mem⟩)⟩
      · have hres := twoSlotObj_xStar_Icc_M hM hα0 hα1 xStar y v
          ⟨le_rfl, hxStar.2.le⟩ ⟨hxy, le_trans hyv hvM⟩ ⟨hxv, hvM⟩ hxy hyv
        refine ⟨?_, fun ⟨_, h2, hne⟩ ↦ ?_⟩
        · rcases le_total (twoSlotObj M alpha xStar) (twoSlotObj M alpha v) with hle | hle
          · refine ⟨xStar, hx_mem, ?_, Or.inr (Or.inr ⟨rfl, hx_mem⟩)⟩
            exact le_trans (le_min le_rfl hle) hres.1
          · refine ⟨v, ⟨huv, le_rfl⟩, ?_, Or.inr (Or.inl rfl)⟩
            exact le_trans (le_min hle le_rfl) hres.1
        · have hx_lt : xStar < y := lt_of_le_of_ne hxy hne.symm
          have hlt := hres.2 hx_lt h2
          rcases le_total (twoSlotObj M alpha xStar) (twoSlotObj M alpha v) with hle | hle
          · exact ⟨xStar, hx_mem, lt_of_le_of_lt (le_min le_rfl hle) hlt,
              Or.inr (Or.inr ⟨rfl, hx_mem⟩)⟩
          · exact ⟨v, ⟨huv, le_rfl⟩, lt_of_le_of_lt (le_min hle le_rfl) hlt, Or.inr (Or.inl rfl)⟩

/-- Unconstrained two-slot optimality (`[u, v] = [0, M]`, Appendix A): for `M > 0` and
`α ∈ (0, 1)`, any `y ∈ (0, M)` with `y ≠ √(M + 1) - 1` satisfies
`min (M^α) (f̃(√(M + 1) - 1)) < f̃(y)`. -/
theorem twoSlotObj_unconstrained_min {M alpha y : ℝ} (hM : 0 < M)
    (hα0 : 0 < alpha) (hα1 : alpha < 1) (hy : y ∈ Set.Ioo 0 M)
    (hne : y ≠ Real.sqrt (M + 1) - 1) :
    min (M ^ alpha) (twoSlotObj M alpha (Real.sqrt (M + 1) - 1)) < twoSlotObj M alpha y := by
  have hres := (twoSlotObj_box_min hM hα0 hα1 le_rfl le_rfl hy.1.le hy.2.le).2 ⟨hy.1, hy.2, hne⟩
  obtain ⟨z, _, hz_lt, hz_case⟩ := hres
  have hzero : twoSlotObj M alpha 0 = M ^ alpha := by
    rw [twoSlotObj_def, twoSlotPartner_def, sub_zero, add_zero, div_one,
      Real.zero_rpow hα0.ne', zero_add]
  have hM_eq : twoSlotObj M alpha M = M ^ alpha := by
    rw [twoSlotObj_def, twoSlotPartner_def, sub_self, zero_div, Real.zero_rpow hα0.ne', add_zero]
  rcases hz_case with rfl | rfl | ⟨hz_eq, _⟩
  · rw [hzero] at hz_lt
    exact lt_of_le_of_lt (min_le_left _ _) hz_lt
  · rw [hM_eq] at hz_lt
    exact lt_of_le_of_lt (min_le_left _ _) hz_lt
  · rw [hz_eq] at hz_lt
    exact lt_of_le_of_lt (min_le_right _ _) hz_lt

private lemma update_two_slots_sum {N : ℕ} (f : ℝ → ℝ) (p : Fin N → ℝ)
    {i j : Fin N} (hij : i ≠ j) (a b : ℝ) :
    let q : Fin N → ℝ := fun n ↦ if n = i then a else if n = j then b else p n
    ∑ n : Fin N, f (q n) = (∑ n : Fin N, f (p n)) - f (p i) - f (p j) + f a + f b := by
  intro q
  have hi_mem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  have hj_mem : j ∈ (Finset.univ : Finset (Fin N)).erase i :=
    Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  have hsplit_q :
      ∑ n : Fin N, f (q n) =
        f a + f b + ∑ n ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, f (p n) := by
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem]
    have hqi : q i = a := ite_eq_left rfl
    have hqj : q j = b := by
      dsimp [q]
      rw [ite_eq_right hij.symm, ite_eq_left rfl]
    rw [hqi, hqj, add_assoc]
    congr 1
    congr 1
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnj : n ≠ j := (Finset.mem_erase.mp hn).1
    have hni : n ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hn).2).1
    change f (if n = i then a else if n = j then b else p n) = f (p n)
    rw [ite_eq_right hni, ite_eq_right hnj]
  have hsplit_p :
      ∑ n : Fin N, f (p n) =
        f (p i) + f (p j) + ∑ n ∈ ((Finset.univ : Finset (Fin N)).erase i).erase j, f (p n) := by
    rw [← Finset.add_sum_erase _ _ hi_mem, ← Finset.add_sum_erase _ _ hj_mem, add_assoc]
  linarith

private lemma strictConcaveOn_slotRate {σSq : ℝ} (hσ : 0 < σSq) :
    StrictConcaveOn ℝ (Set.Ici 0) (slotRate σSq) := by
  refine ⟨convex_Ici 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, slotRate_def, Real.logb]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx' : 1 + x / σSq ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + x / σSq
    have : 0 ≤ x / σSq := div_nonneg hx hσ.le
    linarith
  have hy' : 1 + y / σSq ∈ Set.Ioi (0 : ℝ) := by
    change 0 < 1 + y / σSq
    have : 0 ≤ y / σSq := div_nonneg hy hσ.le
    linarith
  have hne : 1 + x / σSq ≠ 1 + y / σSq := by
    intro h
    have h1 : x / σSq = y / σSq := by linarith
    exact hxy ((div_left_inj₀ hσ.ne').mp h1)
  have hconc := strictConcaveOn_log_Ioi.2 hx' hy' hne ha hb hab
  simp only [smul_eq_mul] at hconc
  have hid : a * (1 + x / σSq) + b * (1 + y / σSq) = 1 + (a * x + b * y) / σSq := by
    calc a * (1 + x / σSq) + b * (1 + y / σSq)
        = (a + b) + (a * x + b * y) / σSq := by ring
      _ = 1 + (a * x + b * y) / σSq := by rw [hab]
  rw [hid] at hconc
  calc a * (Real.log (1 + x / σSq) / Real.log 2) + b * (Real.log (1 + y / σSq) / Real.log 2)
      = (a * Real.log (1 + x / σSq) + b * Real.log (1 + y / σSq)) / Real.log 2 := by ring
    _ < Real.log (1 + (a * x + b * y) / σSq) / Real.log 2 :=
        div_lt_div_of_pos_right hconc hlog2

/-- **Appendix A** (`lemma:uniform_should_be`): Any allocation `p ≥ 0` achieving rate `R` that
minimizes `loadDepPower N γ α p` (with `γ > 0`, `σ² > 0`, `0 < α ≤ 1`) must allocate uniform power
across all active time slots (`0 < p i → 0 < p j → p i = p j`, and all slots when `α = 1`). -/
theorem uniform_active_of_optimal {N : ℕ} (hN : 0 < N) {σSq γ alpha R : ℝ}
    (hσ : 0 < σSq) (hγ : 0 < γ) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1)
    {p : Fin N → ℝ} (hp : ∀ n, 0 ≤ p n) (hRate : avgRate N σSq p = R)
    (hmin : ∀ q : Fin N → ℝ, (∀ n, 0 ≤ q n) → avgRate N σSq q = R →
      loadDepPower N γ alpha p ≤ loadDepPower N γ alpha q) :
    (∀ i j : Fin N, 0 < p i → 0 < p j → p i = p j) ∧
      (alpha = 1 → ∀ i j : Fin N, p i = p j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases eq_or_lt_of_le hα1 with rfl | hα_lt
  · have hall : ∀ i j : Fin N, p i = p j := by
      intro i j
      by_contra hij_val
      have hij : i ≠ j := fun h ↦ hij_val (by subst h; rfl)
      set m : ℝ := (p i + p j) / 2
      have hm_nonneg : 0 ≤ m := by dsimp [m]; linarith [hp i, hp j]
      let q0 : Fin N → ℝ := fun n ↦ if n = i then m else if n = j then m else p n
      have hq0_nonneg : ∀ n, 0 ≤ q0 n := by
        intro n
        dsimp [q0]
        split_ifs
        · exact hm_nonneg
        · exact hm_nonneg
        · exact hp n
      have hrate_inc : avgRate N σSq p < avgRate N σSq q0 := by
        rw [avgRate_def, avgRate_def]
        refine div_lt_div_of_pos_right ?_ hNpos
        have hsum_p := update_two_slots_sum (slotRate σSq) p hij m m
        change ∑ n : Fin N, slotRate σSq (p n) < ∑ n : Fin N, slotRate σSq (q0 n)
        rw [hsum_p]
        have hconc := (strictConcaveOn_slotRate hσ).2 (hp i) (hp j) hij_val
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
        simp only [smul_eq_mul] at hconc
        have hm_eq : (1 / 2 : ℝ) * p i + (1 / 2 : ℝ) * p j = m := by dsimp [m]; ring
        rw [hm_eq] at hconc
        linarith
      have hR_nonneg : 0 ≤ R := hRate ▸ avgRate_nonneg hσ hp
      have hrate_inc_R : R < avgRate N σSq q0 := hRate ▸ hrate_inc
      have hrate_q0_pos : 0 < avgRate N σSq q0 := lt_of_le_of_lt hR_nonneg hrate_inc_R
      have hsum_q0_pos : 0 < ∑ n : Fin N, q0 n := by
        by_contra hnot
        push Not at hnot
        have hzero : ∀ n, q0 n = 0 := fun n ↦
          le_antisymm
            (le_trans (Finset.single_le_sum (fun k _ ↦ hq0_nonneg k) (Finset.mem_univ n)) hnot)
            (hq0_nonneg n)
        have hr0 : avgRate N σSq q0 = 0 := by simp [avgRate_def, hzero]
        linarith
      let φ : ℝ → ℝ := fun c ↦ (∑ n : Fin N, Real.log (1 + (c * q0 n) / σSq) / Real.log 2) / N
      have hφ_eq : ∀ c : ℝ, φ c = avgRate N σSq (fun n ↦ c * q0 n) := fun c ↦ by
        simp [φ, avgRate_def, slotRate_def, Real.logb]
      have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
        refine (continuousOn_finsetSum Finset.univ fun n _ ↦ ?_).div_const (N : ℝ)
        refine ContinuousOn.div_const (ContinuousOn.log ?_ fun c hc ↦ ?_) (Real.log 2)
        · exact (continuous_const.add
            (((continuous_id' (X := ℝ)).mul continuous_const).div_const σSq)).continuousOn
        · have : 0 ≤ c * q0 n / σSq := div_nonneg (mul_nonneg hc.1 (hq0_nonneg n)) hσ.le
          exact ne_of_gt (by linarith)
      have hφ0 : φ 0 = 0 := by simp [φ]
      have hφ1 : φ 1 = avgRate N σSq q0 := by simpa using hφ_eq 1
      obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont
        ⟨hφ0 ▸ hR_nonneg, hφ1 ▸ hrate_inc_R.le⟩
      have hc_lt1 : c < 1 := by
        rcases eq_or_lt_of_le hc_mem.2 with rfl | hlt
        · linarith
        · exact hlt
      let q : Fin N → ℝ := fun n ↦ c * q0 n
      have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ mul_nonneg hc_mem.1 (hq0_nonneg n)
      have hq_rate : avgRate N σSq q = R := by rw [← hφ_eq c, hc_eq]
      have hsum_eq : ∑ n : Fin N, q0 n = ∑ n : Fin N, p n := by
        have hsum := update_two_slots_sum (fun x : ℝ ↦ x) p hij m m
        change ∑ n : Fin N, q0 n = ∑ n : Fin N, p n
        rw [hsum]
        dsimp [m]
        ring
      have hq_ld : loadDepPower N γ 1 q < loadDepPower N γ 1 p := by
        rw [loadDepPower_def, loadDepPower_def]
        refine mul_lt_mul_of_pos_left ?_ (div_pos hγ hNpos)
        simp only [Real.rpow_one, q, ← Finset.mul_sum, hsum_eq]
        nlinarith [hsum_eq ▸ hsum_q0_pos]
      linarith [hmin q hq_nonneg hq_rate]
    exact ⟨fun i j _ _ ↦ hall i j, fun _ ↦ hall⟩
  · refine ⟨?_, fun h ↦ False.elim (hα_lt.ne h)⟩
    intro i j hpi hpj
    by_contra hij_val
    have hij : i ≠ j := fun h ↦ hij_val (by subst h; rfl)
    set x₀ : ℝ := p i / σSq
    set x₁ : ℝ := p j / σSq
    have hx₀_pos : 0 < x₀ := div_pos hpi hσ
    have hx₁_pos : 0 < x₁ := div_pos hpj hσ
    set M : ℝ := (1 + x₀) * (1 + x₁) - 1
    have hM_pos : 0 < M := by dsimp [M]; nlinarith
    have hx₁_eq : x₁ = twoSlotPartner M x₀ := by
      rw [twoSlotPartner_def]
      dsimp [M]
      have h1 : 0 < 1 + x₀ := by linarith
      field_simp [h1.ne']
      ring
    have hx₀_lt_M : x₀ < M := by
      have h1 : 0 < twoSlotPartner M x₀ := hx₁_eq ▸ hx₁_pos
      rw [twoSlotPartner_def, div_pos_iff] at h1
      rcases h1 with ⟨ha, _⟩ | ⟨_, hb⟩
      · linarith
      · linarith
    have hx₀_ne : x₀ ≠ Real.sqrt (M + 1) - 1 := by
      intro heq
      have hself : twoSlotPartner M x₀ = x₀ := by
        rw [heq]
        exact twoSlotPartner_self (by linarith)
      rw [← hx₁_eq] at hself
      exact hij_val ((div_left_inj₀ hσ.ne').mp hself.symm)
    have hlt := twoSlotObj_unconstrained_min hM_pos hα0 hα_lt ⟨hx₀_pos, hx₀_lt_M⟩ hx₀_ne
    set xStar : ℝ := Real.sqrt (M + 1) - 1
    have hxStar_mem := twoSlot_xStar_mem_Ioo hM_pos
    rcases le_total (M ^ alpha) (twoSlotObj M alpha xStar) with hle | hle
    · have hlt_M : M ^ alpha < twoSlotObj M alpha x₀ := lt_of_le_of_lt (le_min le_rfl hle) hlt
      let q : Fin N → ℝ := fun n ↦ if n = i then 0 else if n = j then M * σSq else p n
      have hq_nonneg : ∀ n, 0 ≤ q n := by
        intro n
        dsimp [q]
        split_ifs
        · exact le_rfl
        · exact mul_nonneg hM_pos.le hσ.le
        · exact hp n
      have hq_rate : avgRate N σSq q = R := by
        rw [← hRate, avgRate_def, avgRate_def]
        congr 1
        have hsum := update_two_slots_sum (slotRate σSq) p hij 0 (M * σSq)
        change ∑ n : Fin N, slotRate σSq (q n) = ∑ n : Fin N, slotRate σSq (p n)
        rw [hsum, slotRate_zero]
        have hsr_i : slotRate σSq (p i) = Real.log (1 + x₀) / Real.log 2 := by
          rw [slotRate_def, Real.logb]
        have hsr_j : slotRate σSq (p j) = Real.log (1 + x₁) / Real.log 2 := by
          rw [slotRate_def, Real.logb]
        have hsr_M : slotRate σSq (M * σSq) = Real.log (1 + M) / Real.log 2 := by
          rw [slotRate_def, Real.logb, mul_div_cancel_right₀ _ hσ.ne']
        have hlog_M : Real.log (1 + M) = Real.log (1 + x₀) + Real.log (1 + x₁) := by
          have hid : 1 + M = (1 + x₀) * (1 + x₁) := by dsimp [M]; ring
          rw [hid, Real.log_mul (by linarith) (by linarith)]
        rw [hsr_i, hsr_j, hsr_M]
        calc ∑ n : Fin N, slotRate σSq (p n) - Real.log (1 + x₀) / Real.log 2 -
              Real.log (1 + x₁) / Real.log 2 + 0 + Real.log (1 + M) / Real.log 2
            = ∑ n : Fin N, slotRate σSq (p n) +
                (Real.log (1 + M) - (Real.log (1 + x₀) + Real.log (1 + x₁))) / Real.log 2 := by ring
          _ = ∑ n : Fin N, slotRate σSq (p n) := by rw [hlog_M, sub_self, zero_div, add_zero]
      have hq_ld : loadDepPower N γ alpha q < loadDepPower N γ alpha p := by
        rw [loadDepPower_def, loadDepPower_def]
        refine mul_lt_mul_of_pos_left ?_ (div_pos hγ hNpos)
        have hsum := update_two_slots_sum (fun t : ℝ ↦ t ^ alpha) p hij 0 (M * σSq)
        change ∑ n : Fin N, (q n) ^ alpha < ∑ n : Fin N, (p n) ^ alpha
        rw [hsum, Real.zero_rpow hα0.ne']
        have hpi_eq : p i = x₀ * σSq := (div_eq_iff hσ.ne').mp rfl
        have hpj_eq : p j = x₁ * σSq := (div_eq_iff hσ.ne').mp rfl
        rw [hpi_eq, hpj_eq, Real.mul_rpow hx₀_pos.le hσ.le, Real.mul_rpow hx₁_pos.le hσ.le,
          Real.mul_rpow hM_pos.le hσ.le]
        have hσ_pos : 0 < σSq ^ alpha := Real.rpow_pos_of_pos hσ alpha
        rw [twoSlotObj_def, ← hx₁_eq] at hlt_M
        nlinarith
      linarith [hmin q hq_nonneg hq_rate]
    · have hlt_S : twoSlotObj M alpha xStar < twoSlotObj M alpha x₀ :=
        lt_of_le_of_lt (le_min hle le_rfl) hlt
      let q : Fin N → ℝ :=
        fun n ↦ if n = i then xStar * σSq else if n = j then xStar * σSq else p n
      have hq_nonneg : ∀ n, 0 ≤ q n := by
        intro n
        dsimp [q]
        split_ifs
        · exact mul_nonneg hxStar_mem.1.le hσ.le
        · exact mul_nonneg hxStar_mem.1.le hσ.le
        · exact hp n
      have hq_rate : avgRate N σSq q = R := by
        rw [← hRate, avgRate_def, avgRate_def]
        congr 1
        have hsum := update_two_slots_sum (slotRate σSq) p hij (xStar * σSq) (xStar * σSq)
        change ∑ n : Fin N, slotRate σSq (q n) = ∑ n : Fin N, slotRate σSq (p n)
        rw [hsum]
        have hsr_i : slotRate σSq (p i) = Real.log (1 + x₀) / Real.log 2 := by
          rw [slotRate_def, Real.logb]
        have hsr_j : slotRate σSq (p j) = Real.log (1 + x₁) / Real.log 2 := by
          rw [slotRate_def, Real.logb]
        have hsr_S : slotRate σSq (xStar * σSq) = Real.log (1 + xStar) / Real.log 2 := by
          rw [slotRate_def, Real.logb, mul_div_cancel_right₀ _ hσ.ne']
        have hlog_eq : Real.log (1 + xStar) + Real.log (1 + xStar) =
            Real.log (1 + x₀) + Real.log (1 + x₁) := by
          have hid1 : (1 + xStar) * (1 + xStar) = M + 1 := by
            dsimp [xStar]
            have h := Real.mul_self_sqrt (by linarith : 0 ≤ M + 1)
            linarith
          have hid2 : (1 + x₀) * (1 + x₁) = M + 1 := by dsimp [M]; ring
          rw [← Real.log_mul (by linarith [hxStar_mem.1]) (by linarith [hxStar_mem.1]),
            ← Real.log_mul (by linarith) (by linarith), hid1, hid2]
        rw [hsr_i, hsr_j, hsr_S]
        calc ∑ n : Fin N, slotRate σSq (p n) - Real.log (1 + x₀) / Real.log 2 -
              Real.log (1 + x₁) / Real.log 2 + Real.log (1 + xStar) / Real.log 2 +
              Real.log (1 + xStar) / Real.log 2
            = ∑ n : Fin N, slotRate σSq (p n) +
                (Real.log (1 + xStar) + Real.log (1 + xStar) -
                  (Real.log (1 + x₀) + Real.log (1 + x₁))) / Real.log 2 := by ring
          _ = ∑ n : Fin N, slotRate σSq (p n) := by rw [hlog_eq, sub_self, zero_div, add_zero]
      have hq_ld : loadDepPower N γ alpha q < loadDepPower N γ alpha p := by
        rw [loadDepPower_def, loadDepPower_def]
        refine mul_lt_mul_of_pos_left ?_ (div_pos hγ hNpos)
        have hsum := update_two_slots_sum (fun t : ℝ ↦ t ^ alpha) p hij
          (xStar * σSq) (xStar * σSq)
        change ∑ n : Fin N, (q n) ^ alpha < ∑ n : Fin N, (p n) ^ alpha
        rw [hsum]
        have hpi_eq : p i = x₀ * σSq := (div_eq_iff hσ.ne').mp rfl
        have hpj_eq : p j = x₁ * σSq := (div_eq_iff hσ.ne').mp rfl
        rw [hpi_eq, hpj_eq, Real.mul_rpow hx₀_pos.le hσ.le, Real.mul_rpow hx₁_pos.le hσ.le,
          Real.mul_rpow hxStar_mem.1.le hσ.le]
        have hσ_pos : 0 < σSq ^ alpha := Real.rpow_pos_of_pos hσ alpha
        rw [twoSlotObj_def, twoSlotObj_def, ← hx₁_eq, twoSlotPartner_self (by linarith)] at hlt_S
        nlinarith
      linarith [hmin q hq_nonneg hq_rate]

/-! ### Appendix B Convexity of the Rate-Normalized Power Cost (`lemma:convexity`) -/

/-- Rate-normalized incremental power cost `(P_0 - P_sleep + γ σ^{2α} (2^x - 1)^α) / x` for
active rate per active time slot `x > 0`. -/
@[nolint defsWithUnderscore]
def rateCostFn (p0 pSleep γ σSq alpha x : ℝ) : ℝ :=
  (p0 - pSleep + γ * σSq ^ alpha * (2 ^ x - 1) ^ alpha) / x

/-- Definitional unfolding of `rateCostFn`. -/
theorem rateCostFn_def (p0 pSleep γ σSq alpha x : ℝ) :
    rateCostFn p0 pSleep γ σSq alpha x =
      (p0 - pSleep + γ * σSq ^ alpha * (2 ^ x - 1) ^ alpha) / x := by
  rfl

/-- Dimensionless rate-cost profile `g(y) = (e^y - 1)^α / y` (`Appendix.tex` proof of
`lemma:convexity`). -/
@[nolint defsWithUnderscore]
def expRateAux (alpha y : ℝ) : ℝ :=
  (Real.exp y - 1) ^ alpha / y

/-- Definitional unfolding of `expRateAux`. -/
theorem expRateAux_def (alpha y : ℝ) :
    expRateAux alpha y = (Real.exp y - 1) ^ alpha / y := by
  rfl

private lemma deriv2_eq_of_hasDerivAt {s : Set ℝ} (hs : IsOpen s) {f f' f'' : ℝ → ℝ}
    (hf' : ∀ x ∈ s, HasDerivAt f (f' x) x) (hf'' : ∀ x ∈ s, HasDerivAt f' (f'' x) x) :
    ∀ x ∈ s, deriv^[2] f x = f'' x := by
  intro x hx
  change deriv (deriv f) x = f'' x
  have hev : deriv f =ᶠ[nhds x] f' :=
    Filter.eventuallyEq_of_mem (hs.mem_nhds hx) fun t ht ↦ (hf' t ht).deriv
  rw [hev.deriv_eq, (hf'' x hx).deriv]

private lemma pos_on_Ioi_of_deriv_pos {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hf' : ∀ y : ℝ, HasDerivAt f (f' y) y) (hpos : ∀ y ∈ Set.Ioi (0 : ℝ), 0 < f' y) :
    ∀ y ∈ Set.Ioi (0 : ℝ), 0 < f y := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦ (hf' y).continuousAt
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn fun y hy ↦ ?_
    rw [interior_Ici] at hy
    rw [(hf' y).deriv]
    exact hpos y hy
  intro y hy
  exact lt_of_le_of_lt h0 (hmono self_mem_Ici hy.le hy)

private def expRateAuxDeriv (alpha y : ℝ) : ℝ :=
  (Real.exp y - 1) ^ (alpha - 1) * ((alpha * y - 1) * Real.exp y + 1) / y ^ 2

private lemma hasDerivAt_expRateAux (alpha : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expRateAux alpha) (expRateAuxDeriv alpha y) y := by
  have hexp : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hd_num := ((Real.hasDerivAt_exp y).fun_sub (hasDerivAt_const y 1)).rpow_const
    (p := alpha) (Or.inl hexp.ne')
  have hd_div := hd_num.fun_div (hasDerivAt_id' y) hy.ne'
  have hrpow : (Real.exp y - 1) ^ alpha = (Real.exp y - 1) ^ (alpha - 1) * (Real.exp y - 1) := by
    calc (Real.exp y - 1) ^ alpha
        = (Real.exp y - 1) ^ ((alpha - 1) + 1) := by congr 1; ring
      _ = (Real.exp y - 1) ^ (alpha - 1) * (Real.exp y - 1) ^ (1 : ℝ) :=
          Real.rpow_add hexp (alpha - 1) 1
      _ = (Real.exp y - 1) ^ (alpha - 1) * (Real.exp y - 1) := by rw [Real.rpow_one]
  have hfn : (fun t : ℝ ↦ (Real.exp t - 1) ^ alpha / t) = expRateAux alpha := rfl
  rw [hfn] at hd_div
  convert hd_div using 1
  rw [expRateAuxDeriv, hrpow]
  ring

private def convexAuxH (alpha y : ℝ) : ℝ :=
  Real.exp (2 * y) * (alpha ^ 2 * y ^ 2 - 2 * alpha * y + 2) -
    Real.exp y * (alpha * y ^ 2 - 2 * alpha * y + 4) + 2

private def convexAuxH1 (alpha y : ℝ) : ℝ :=
  Real.exp (2 * y) * (2 * alpha ^ 2 * y ^ 2 + 2 * alpha * (alpha - 2) * y + 2 * (2 - alpha)) -
    Real.exp y * (alpha * y ^ 2 + 2 * (2 - alpha))

private def convexAuxH2 (alpha y : ℝ) : ℝ :=
  Real.exp (2 * y) *
      (4 * alpha ^ 2 * y ^ 2 + 8 * alpha * (alpha - 1) * y + 2 * (alpha ^ 2 - 4 * alpha + 4)) -
    Real.exp y * (alpha * y ^ 2 + 2 * alpha * y + 4 - 2 * alpha)

private def convexAuxH3 (alpha y : ℝ) : ℝ :=
  Real.exp y *
    (Real.exp y *
        (8 * alpha ^ 2 * y ^ 2 + (24 * alpha ^ 2 - 16 * alpha) * y +
          (12 * alpha ^ 2 - 24 * alpha + 16)) -
      (alpha * y ^ 2 + 4 * alpha * y + 4))

private lemma hasDerivAt_exp2_quad {a b c d e f : ℝ} (y : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ Real.exp (2 * t) * (a * t ^ 2 + b * t + c) -
        Real.exp t * (d * t ^ 2 + e * t + f))
      (Real.exp (2 * y) * (2 * a * y ^ 2 + (2 * a + 2 * b) * y + (2 * c + b)) -
        Real.exp y * (d * y ^ 2 + (2 * d + e) * y + (f + e))) y := by
  have hdE2 := ((hasDerivAt_const y 2).fun_mul (hasDerivAt_id' y)).exp
  have hdP := (((hasDerivAt_const y a).fun_mul (hasDerivAt_pow 2 y)).fun_add
    ((hasDerivAt_const y b).fun_mul (hasDerivAt_id' y))).fun_add (hasDerivAt_const y c)
  have hdQ := (((hasDerivAt_const y d).fun_mul (hasDerivAt_pow 2 y)).fun_add
    ((hasDerivAt_const y e).fun_mul (hasDerivAt_id' y))).fun_add (hasDerivAt_const y f)
  convert (hdE2.fun_mul hdP).fun_sub ((Real.hasDerivAt_exp y).fun_mul hdQ) using 1
  ring

private lemma hasDerivAt_convexAuxH (alpha y : ℝ) :
    HasDerivAt (convexAuxH alpha) (convexAuxH1 alpha y) y := by
  have h := (hasDerivAt_exp2_quad (a := alpha ^ 2) (b := -2 * alpha) (c := 2)
    (d := alpha) (e := -2 * alpha) (f := 4) y).fun_add (hasDerivAt_const y 2)
  have hfn :
      (fun t : ℝ ↦
        Real.exp (2 * t) * (alpha ^ 2 * t ^ 2 + -2 * alpha * t + 2) -
          Real.exp t * (alpha * t ^ 2 + -2 * alpha * t + 4) + 2) =
      convexAuxH alpha := by
    ext t; rw [convexAuxH]; ring
  rw [hfn] at h
  convert h using 1
  rw [convexAuxH1]
  ring

private lemma hasDerivAt_convexAuxH1 (alpha y : ℝ) :
    HasDerivAt (convexAuxH1 alpha) (convexAuxH2 alpha y) y := by
  have h := hasDerivAt_exp2_quad (a := 2 * alpha ^ 2) (b := 2 * alpha * (alpha - 2))
    (c := 2 * (2 - alpha)) (d := alpha) (e := 0) (f := 2 * (2 - alpha)) y
  have hfn :
      (fun t : ℝ ↦
        Real.exp (2 * t) *
            (2 * alpha ^ 2 * t ^ 2 + 2 * alpha * (alpha - 2) * t + 2 * (2 - alpha)) -
          Real.exp t * (alpha * t ^ 2 + 0 * t + 2 * (2 - alpha))) =
      convexAuxH1 alpha := by
    ext t; rw [convexAuxH1]; ring
  rw [hfn] at h
  convert h using 1
  rw [convexAuxH2]
  ring

private lemma hasDerivAt_convexAuxH2 (alpha y : ℝ) :
    HasDerivAt (convexAuxH2 alpha) (convexAuxH3 alpha y) y := by
  have h := hasDerivAt_exp2_quad (a := 4 * alpha ^ 2) (b := 8 * alpha * (alpha - 1))
    (c := 2 * (alpha ^ 2 - 4 * alpha + 4)) (d := alpha) (e := 2 * alpha) (f := 4 - 2 * alpha) y
  have hfn :
      (fun t : ℝ ↦
        Real.exp (2 * t) *
            (4 * alpha ^ 2 * t ^ 2 + 8 * alpha * (alpha - 1) * t +
              2 * (alpha ^ 2 - 4 * alpha + 4)) -
          Real.exp t * (alpha * t ^ 2 + 2 * alpha * t + (4 - 2 * alpha))) =
      convexAuxH2 alpha := by
    ext t; rw [convexAuxH2]; ring
  rw [hfn] at h
  convert h using 1
  rw [convexAuxH3, two_mul, Real.exp_add]
  ring

private lemma convexAuxH3_pos {alpha y : ℝ} (hα0 : 0 ≤ alpha) (hα1 : alpha ≤ 1) (hy : 0 < y) :
    0 < convexAuxH3 alpha y := by
  set P : ℝ :=
    8 * alpha ^ 2 * y ^ 2 + (24 * alpha ^ 2 - 16 * alpha) * y + (12 * alpha ^ 2 - 24 * alpha + 16)
  set Q : ℝ := alpha * y ^ 2 + 4 * alpha * y + 4
  have hP_pos : 0 < P := by
    have h8P : 8 * P = (8 * alpha * y + 12 * alpha - 8) ^ 2 + (64 - 48 * alpha ^ 2) := by
      dsimp [P]; ring
    have hsq1 : 0 ≤ (8 * alpha * y + 12 * alpha - 8) ^ 2 := sq_nonneg _
    have hα_sq : alpha ^ 2 ≤ 1 := by nlinarith
    linarith
  have hlin_pos : Q < (1 + y) * P := by
    have hid :
        (1 + y) * P - Q =
          (y / 32) * ((16 * alpha * y + 32 * alpha - 17) ^ 2 + 128 * (alpha - 5 / 4) ^ 2 + 23) +
            12 * (alpha - 1) ^ 2 := by
      dsimp [P, Q]; ring
    have hsq1 : 0 ≤ (16 * alpha * y + 32 * alpha - 17) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (alpha - 5 / 4) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ (alpha - 1) ^ 2 := sq_nonneg _
    have hpoly : 0 < (16 * alpha * y + 32 * alpha - 17) ^ 2 + 128 * (alpha - 5 / 4) ^ 2 + 23 := by
      linarith
    have hterm :
        0 < (y / 32) *
          ((16 * alpha * y + 32 * alpha - 17) ^ 2 + 128 * (alpha - 5 / 4) ^ 2 + 23) :=
      mul_pos (by linarith) hpoly
    linarith
  have hexp_ge : (1 + y) * P ≤ Real.exp y * P := by
    nlinarith [Real.add_one_le_exp y, hP_pos]
  rw [convexAuxH3]
  exact mul_pos (Real.exp_pos y) (by linarith)

private lemma convexAuxH_pos {alpha y : ℝ} (hα0 : 0 ≤ alpha) (hα1 : alpha ≤ 1) (hy : 0 < y) :
    0 < convexAuxH alpha y := by
  have h2_0 : 0 ≤ convexAuxH2 alpha 0 := by
    rw [convexAuxH2]
    have hid :
        Real.exp (2 * 0) * (4 * alpha ^ 2 * 0 ^ 2 + 8 * alpha * (alpha - 1) * 0 +
          2 * (alpha ^ 2 - 4 * alpha + 4)) -
          Real.exp 0 * (alpha * 0 ^ 2 + 2 * alpha * 0 + 4 - 2 * alpha) =
        2 * (1 - alpha) * (2 - alpha) := by
      norm_num; ring
    rw [hid]
    exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hα1)) (by linarith)
  have h2_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < convexAuxH2 alpha t :=
    pos_on_Ioi_of_deriv_pos h2_0 (hasDerivAt_convexAuxH2 alpha)
      fun t ht ↦ convexAuxH3_pos hα0 hα1 ht
  have h1_0 : 0 ≤ convexAuxH1 alpha 0 := by
    rw [convexAuxH1]
    norm_num
  have h1_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < convexAuxH1 alpha t :=
    pos_on_Ioi_of_deriv_pos h1_0 (hasDerivAt_convexAuxH1 alpha) h2_pos
  have h0_0 : 0 ≤ convexAuxH alpha 0 := by
    rw [convexAuxH]
    norm_num
  exact pos_on_Ioi_of_deriv_pos h0_0 (hasDerivAt_convexAuxH alpha) h1_pos y hy

private lemma hasDerivAt_expRateAuxDeriv (alpha : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (expRateAuxDeriv alpha)
      (((Real.exp y - 1) ^ (alpha - 2) / y ^ 3) * convexAuxH alpha y) y := by
  have hexp : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
  have hdA := ((Real.hasDerivAt_exp y).fun_sub (hasDerivAt_const y 1)).rpow_const
    (p := alpha - 1) (Or.inl hexp.ne')
  have hdB1 := ((hasDerivAt_const y alpha).fun_mul (hasDerivAt_id' y)).fun_sub
    (hasDerivAt_const y 1)
  have hdB := (hdB1.fun_mul (Real.hasDerivAt_exp y)).fun_add (hasDerivAt_const y 1)
  have hdC := hasDerivAt_pow 2 y
  have hd_tot := (hdA.fun_mul hdB).fun_div hdC (pow_ne_zero 2 hy.ne')
  have hfn :
      (fun t : ℝ ↦
        (Real.exp t - 1) ^ (alpha - 1) * ((alpha * t - 1) * Real.exp t + 1) / t ^ 2) =
      expRateAuxDeriv alpha := rfl
  rw [hfn] at hd_tot
  convert hd_tot using 1
  have hexp_sub : alpha - 1 - 1 = alpha - 2 := by ring
  have hrpow : (Real.exp y - 1) ^ (alpha - 1) =
      (Real.exp y - 1) ^ (alpha - 2) * (Real.exp y - 1) := by
    calc (Real.exp y - 1) ^ (alpha - 1)
        = (Real.exp y - 1) ^ ((alpha - 2) + 1) := by congr 1; ring
      _ = (Real.exp y - 1) ^ (alpha - 2) * (Real.exp y - 1) ^ (1 : ℝ) :=
          Real.rpow_add hexp (alpha - 2) 1
      _ = (Real.exp y - 1) ^ (alpha - 2) * (Real.exp y - 1) := by rw [Real.rpow_one]
  have hexp2 : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [two_mul, Real.exp_add]
  rw [hexp_sub, hrpow, convexAuxH, hexp2]
  field_simp [hy.ne']
  ring

/-- Strict convexity of `y ↦ (e^y - 1)^α / y` on `(0, ∞)` for `0 < α ≤ 1` (`Appendix.tex`
proof of `lemma:convexity`). -/
theorem strictConvexOn_expRateAux {alpha : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (expRateAux alpha) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.div ?_ (continuous_id' (X := ℝ)).continuousOn fun y hy ↦ hy.ne'
    exact (Real.continuous_exp.sub continuous_const).continuousOn.rpow_const
      fun y hy ↦ Or.inl (sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)).ne'
  · intro y hy
    rw [deriv2_eq_of_hasDerivAt isOpen_Ioi
      (fun t ht ↦ hasDerivAt_expRateAux alpha ht)
      (fun t ht ↦ hasDerivAt_expRateAuxDeriv alpha ht) y hy]
    have hexp : 0 < Real.exp y - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hy)
    have hpre : 0 < (Real.exp y - 1) ^ (alpha - 2) / y ^ 3 :=
      div_pos (Real.rpow_pos_of_pos hexp _) (pow_pos hy 3)
    exact mul_pos hpre (convexAuxH_pos hα0.le hα1 hy)

private lemma strictConvexOn_inv_Ioi : StrictConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ x⁻¹) := by
  refine strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (continuousOn_inv₀.mono fun x hx ↦ hx.ne') ?_
  intro x hx
  have hd1 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ u⁻¹) (-1 / t ^ 2) t := by
    intro t ht
    have h := (hasDerivAt_const t 1).fun_div (hasDerivAt_id' t) ht.ne'
    have hfn : (fun u : ℝ ↦ (1 : ℝ) / u) = (fun u : ℝ ↦ u⁻¹) := by ext u; rw [one_div]
    rw [hfn] at h
    convert h using 1
    ring
  have hd2 : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun u : ℝ ↦ -1 / u ^ 2) (2 / t ^ 3) t := by
    intro t ht
    have h := (hasDerivAt_const t (-1)).fun_div (hasDerivAt_pow 2 t) (pow_ne_zero 2 ht.ne')
    convert h using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, zero_mul, zero_sub, neg_mul,
      neg_neg]
    field_simp [ht.ne']
  rw [deriv2_eq_of_hasDerivAt isOpen_Ioi hd1 hd2 x hx]
  exact div_pos two_pos (pow_pos hx 3)

private lemma strictConvexOn_expRateAux_log2 {alpha : ℝ} (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ expRateAux alpha (x * Real.log 2)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hne : x * Real.log 2 ≠ y * Real.log 2 := fun h ↦ hxy (mul_right_cancel₀ hlog2.ne' h)
  have hsc := (strictConvexOn_expRateAux hα0 hα1).2 (mul_pos hx hlog2) (mul_pos hy hlog2)
    hne ha hb hab
  simp only [smul_eq_mul] at hsc ⊢
  have hid : (a * x + b * y) * Real.log 2 = a * (x * Real.log 2) + b * (y * Real.log 2) := by ring
  rw [hid]
  exact hsc

private lemma rateCostFn_eq_decomp (p0 pSleep γ σSq alpha : ℝ) {x : ℝ} (hx : 0 < x) :
    rateCostFn p0 pSleep γ σSq alpha x =
      (p0 - pSleep) * x⁻¹ + (γ * σSq ^ alpha * Real.log 2) * expRateAux alpha (x * Real.log 2) := by
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [rateCostFn_def, expRateAux_def, Real.rpow_def_of_pos zero_lt_two x, mul_comm (Real.log 2) x]
  field_simp [hlog2, hx.ne']

/-- **Appendix B (Strict form)**: Under `(As1)`–`(As4)` with `P_sleep ≤ P_0`, `γ > 0`, `σ² > 0`,
and `0 < α ≤ 1`, `rateCostFn p0 pSleep γ σSq alpha` is strictly convex on `(0, ∞)`. -/
theorem rateCostFn_strictConvexOn {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 < γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    StrictConvexOn ℝ (Set.Ioi 0) (rateCostFn p0 pSleep γ σSq alpha) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc1 : 0 ≤ p0 - pSleep := sub_nonneg.mpr hpSleep
  have hc2 : 0 < γ * σSq ^ alpha * Real.log 2 :=
    mul_pos (mul_pos hγ (Real.rpow_pos_of_pos hσ alpha)) hlog2
  have h1 : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (p0 - pSleep) * x⁻¹) :=
    strictConvexOn_inv_Ioi.convexOn.smul hc1
  have h2 : StrictConvexOn ℝ (Set.Ioi 0)
      (fun x : ℝ ↦ (γ * σSq ^ alpha * Real.log 2) * expRateAux alpha (x * Real.log 2)) := by
    have hg := strictConvexOn_expRateAux_log2 hα0 hα1
    refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlt := mul_lt_mul_of_pos_left (hg.2 hx hy hxy ha hb hab) hc2
    simp only [smul_eq_mul] at hlt ⊢
    linarith
  have hsum := h1.add_strictConvexOn h2
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  rw [rateCostFn_eq_decomp p0 pSleep γ σSq alpha hx,
    rateCostFn_eq_decomp p0 pSleep γ σSq alpha hy,
    rateCostFn_eq_decomp p0 pSleep γ σSq alpha (convex_Ioi 0 hx hy ha.le hb.le hab)]
  exact hsum.2 hx hy hxy ha hb hab

/-- **Appendix B** (`lemma:convexity`): Under `(As1)`–`(As4)` (`P_sleep ≤ P_0`, `γ ≥ 0`,
`σ² > 0`, `0 < α ≤ 1`), the rate-normalized cost `x ↦ (P_0 - P_sleep + γ σ^{2α} (2^x - 1)^α) / x`
is convex on `(0, ∞)`. -/
theorem rateCostFn_convexOn {p0 pSleep γ σSq alpha : ℝ} (hpSleep : pSleep ≤ p0)
    (hγ : 0 ≤ γ) (hσ : 0 < σSq) (hα0 : 0 < alpha) (hα1 : alpha ≤ 1) :
    ConvexOn ℝ (Set.Ioi 0) (rateCostFn p0 pSleep γ σSq alpha) := by
  rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · have h1 : ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ (p0 - pSleep) * x⁻¹) :=
      strictConvexOn_inv_Ioi.convexOn.smul (sub_nonneg.mpr hpSleep)
    refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hfx : ∀ z : ℝ, rateCostFn p0 pSleep 0 σSq alpha z = (p0 - pSleep) * z⁻¹ := fun z ↦ by
      rw [rateCostFn_def, zero_mul, zero_mul, add_zero, div_eq_mul_inv]
    rw [hfx x, hfx y, hfx (a • x + b • y)]
    exact h1.2 hx hy ha hb hab
  · exact (rateCostFn_strictConvexOn hpSleep hγ_pos hσ hα0 hα1).convexOn

end Papers.arxiv_2303_17898

end
