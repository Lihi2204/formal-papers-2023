module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_00426.Defs
public import Papers.arxiv_2312_00426.HypergeometricIdentities

import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Integral Representations of the Lommel Function `s_{μ,ν}` (`arXiv:2312.00426`)

Regularity, differential equation (eqf), boundary conditions (bou), derivative
recurrence (deriv1), unit-interval integral (333), sine integral representation
(prop1, intr), Ferrers representation (news), and cosine integral representation
(prop1, intrcos) for Federico Zullo's *Integral representations and zeros of the Lommel
function and the hypergeometric $_1F_2$ function* (`arXiv:2312.00426`).

## Main declarations

* `Papers.arxiv_2312_00426.continuousOn_lommelKernel`,
  `Papers.arxiv_2312_00426.intervalIntegrable_lommelKernel`: regularity and integrability of
  `lommelKernel μ ν`.
* `Papers.arxiv_2312_00426.hasDerivAt_lommelKernel_eq_add_one`,
  `Papers.arxiv_2312_00426.deriv_lommelKernel_eq`,
  `Papers.arxiv_2312_00426.deriv_lommelKernel_add_a_mul`: kernel derivatives
  (`Lommel.tex:321`, `325`).
* `Papers.arxiv_2312_00426.lommelKernel_ode`,
  `Papers.arxiv_2312_00426.tendsto_one_sub_mul_lommelKernel`,
  `Papers.arxiv_2312_00426.tendsto_boundary_deriv_lommelKernel`,
  `Papers.arxiv_2312_00426.tendsto_lommelKernel_one_left_zero`: kernel ODE and boundary limits
  (`Lommel.tex:274`, `278`).
* `Papers.arxiv_2312_00426.integral_lommelKernel_eq_inv_a`,
  `Papers.arxiv_2312_00426.integral_lommelKernel_eq_gamma`: normalization integral
  (`Lommel.tex:333`).
* `Papers.arxiv_2312_00426.lommelSReduced_mul_eq_integral_sin`,
  `Papers.arxiv_2312_00426.lommelS_eq_integral_sin`,
  `Papers.arxiv_2312_00426.lommelS_eq_integral_sin_of_ne_zero`: sine integral representation
  (`Lommel.tex:297-302`).
* `Papers.arxiv_2312_00426.lommelKernel_eq_ferrersP_div`,
  `Papers.arxiv_2312_00426.lommelS_eq_integral_ferrersP`: Ferrers representation
  (`Lommel.tex:309`).
* `Papers.arxiv_2312_00426.lommelC`, `Papers.arxiv_2312_00426.lommelS_eq_ibp_cos`,
  `Papers.arxiv_2312_00426.lommelC_eq_mul_lommelS`,
  `Papers.arxiv_2312_00426.lommelSReduced_eq_integral_cos`,
  `Papers.arxiv_2312_00426.lommelS_eq_integral_cos`: auxiliary function `c_{μ,ν}` and cosine
  integral representation (`Lommel.tex:432-454`).

## Source correspondence

* `Lommel.tex:274-302`:
  `lommelKernel_ode`, `tendsto_one_sub_mul_lommelKernel`,
  `tendsto_boundary_deriv_lommelKernel`, `lommelS_eq_integral_sin`.
* `Lommel.tex:309`: `lommelKernel_eq_ferrersP_div`, `lommelS_eq_integral_ferrersP`.
* `Lommel.tex:321-334`: `deriv_lommelKernel_eq`,
  `deriv_lommelKernel_add_a_mul`, `integral_lommelKernel_eq_inv_a`,
  `integral_lommelKernel_eq_gamma`.
* `Lommel.tex:432-454`: `lommelC`,
  `lommelS_eq_ibp_cos`, `lommelC_eq_mul_lommelS`, `lommelS_eq_integral_cos`,
  `lommelS_eq_inv_a_integral_cos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory PaperLib Set
open scoped BigOperators Nat Real Topology

namespace Papers.arxiv_2312_00426

/-! ### 1. Kernel Continuity, Integrability, Derivatives, ODE, and Boundary Behavior -/

private lemma half_sub_norm_lt_one_of_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    ‖(1 - t) / 2‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (by linarith [ht.2])]
  linarith [ht.1]

private lemma half_sub_norm_lt_one_of_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖(1 - t) / 2‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.2])]
  linarith [ht.1]

private lemma two_rpow_mul_half_sub_rpow {p t : ℝ} (ht : t < 1) :
    (2 : ℝ) ^ p * ((1 - t) / 2) ^ p = (1 - t) ^ p := by
  rw [← Real.mul_rpow (by positivity) (by linarith)]
  ring_nf

private lemma two_rpow_mul_half_sub_rpow_sub_one {p t : ℝ} (ht : t < 1) :
    (2 : ℝ) ^ p * ((1 - t) / 2) ^ (p - 1) = 2 * (1 - t) ^ (p - 1) := by
  have h2 : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
    calc (2 : ℝ) ^ p = (2 : ℝ) ^ (1 + (p - 1)) := by ring_nf
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (p - 1) := Real.rpow_add two_pos 1 (p - 1)
      _ = 2 * (2 : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
  rw [h2, mul_assoc, two_rpow_mul_half_sub_rpow ht]

/-- Continuity of `lommelKernel μ ν` on `(-1, 1)`. -/
theorem continuousOn_lommelKernel_Ioo (μ ν : ℝ) :
    ContinuousOn (lommelKernel μ ν) (Set.Ioo (-1 : ℝ) 1) := by
  rw [funext (lommelKernel_def μ ν)]
  have hp : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (μ - 1 / 2)) (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (by dsimp; linarith [ht.2])
  have hw : ContinuousOn (fun t : ℝ ↦ (1 - t) / 2) (Set.Ioo (-1 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).div_const 2
  have hhg : ContinuousOn
      (fun t : ℝ ↦ ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2))
      (Set.Ioo (-1 : ℝ) 1) :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν)
      (μ + 1 / 2)).continuousOn.comp hw fun t ht ↦ by
        rw [Metric.mem_ball, dist_zero_right]
        exact half_sub_norm_lt_one_of_Ioo ht
  exact (hp.mul hhg).div_const _

/-- Continuity of `lommelKernel μ ν` on `[0, 1)`. -/
theorem continuousOn_lommelKernel (μ ν : ℝ) :
    ContinuousOn (lommelKernel μ ν) (Set.Ico (0 : ℝ) 1) :=
  (continuousOn_lommelKernel_Ioo μ ν).mono fun _ ht ↦ ⟨by linarith [ht.1], ht.2⟩

/-- Interval integrability of `lommelKernel μ ν` on `[0, 1]` whenever `-1 / 2 < μ`. -/
theorem intervalIntegrable_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    IntervalIntegrable (lommelKernel μ ν) volume 0 1 := by
  have hrpow : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (μ - 1 / 2)) volume 0 1 := by
    have h0 := TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1) (b := μ + 1 / 2)
      zero_lt_one (by linarith) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    refine h0.congr fun t _ ↦ ?_
    simp [Real.rpow_zero]
    congr 1; ring
  have hw : ContinuousOn (fun t : ℝ ↦ (1 - t) / 2) (Set.uIcc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).div_const 2
  have hg : ContinuousOn
      (fun t : ℝ ↦ ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2))
      (Set.uIcc (0 : ℝ) 1) := by
    refine ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν)
      (μ + 1 / 2)).continuousOn.comp hw fun t ht ↦ ?_).div_const _
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Metric.mem_ball, dist_zero_right]
    exact half_sub_norm_lt_one_of_Icc ht
  refine (hrpow.mul_continuousOn hg).congr fun t _ ↦ ?_
  rw [lommelKernel_def, mul_div_assoc]

/-- Exact derivative of `lommelKernel μ ν` on `(-1, 1)` valid for all `-1 / 2 < μ` (including
`μ = 1 / 2`). -/
theorem hasDerivAt_lommelKernel_eq_add_one {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (lommelKernel μ ν)
      ((-(μ - 1 / 2) * (1 - t) ^ (μ - 3 / 2) *
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) -
        (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 - t) ^ (μ - 1 / 2) *
          ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - t) / 2)) /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2)) t := by
  have hc : ∀ n : ℕ, (μ + 1 / 2) + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hx0 : 0 < (1 - t) / 2 := by linarith [ht.2]
  have hx1 : (1 - t) / 2 < 1 := by linarith [ht.1]
  have hraw := hasDerivAt_rpow_mul_ordinaryHypergeometric_add_one (1 / 2 + ν) (1 / 2 - ν) hc hx0 hx1
  have hw : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2 : ℝ)) t := by
    refine (((hasDerivAt_id t).const_sub 1).div_const 2).congr_deriv ?_
    simp; ring
  have hcomp := ((hraw.comp t hw).const_mul
    ((2 : ℝ) ^ (μ - 1 / 2) /
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)))
  have hev :
      lommelKernel μ ν =ᶠ[𝓝 t] fun s : ℝ ↦ (2 : ℝ) ^ (μ - 1 / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) *
          (((1 - s) / 2) ^ (μ + 1 / 2 - 1) *
            ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - s) / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [lommelKernel_def, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring,
      div_mul_eq_mul_div, ← mul_assoc, two_rpow_mul_half_sub_rpow hs.2]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow1 : (2 : ℝ) ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ - 3 / 2) = 2 * (1 - t) ^ (μ - 3 / 2) := by
    rw [show μ - 3 / 2 = (μ - 1 / 2) - 1 by ring]
    exact two_rpow_mul_half_sub_rpow_sub_one ht.2
  have hpow2 : (2 : ℝ) ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ - 1 / 2) = (1 - t) ^ (μ - 1 / 2) :=
    two_rpow_mul_half_sub_rpow ht.2
  rw [show 1 / 2 + ν + 1 = 3 / 2 + ν by ring, show 1 / 2 - ν + 1 = 3 / 2 - ν by ring,
    show μ + 1 / 2 + 1 = μ + 3 / 2 by ring, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring,
    show μ + 1 / 2 - 2 = μ - 3 / 2 by ring,
    show (1 / 2 + ν) * (1 / 2 - ν) = 1 / 4 - ν ^ 2 by ring]
  have hμ0 : μ + 1 / 2 ≠ 0 := by linarith
  calc (2 : ℝ) ^ (μ - 1 / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2) *
        (((μ - 1 / 2) * ((1 - t) / 2) ^ (μ - 3 / 2) *
            ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) +
          (1 / 4 - ν ^ 2) / (μ + 1 / 2) * ((1 - t) / 2) ^ (μ - 1 / 2) *
            ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - t) / 2)) *
          -(1 / 2))
      = (-(μ - 1 / 2) / 2 * ((2 : ℝ) ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ - 3 / 2)) *
            ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) -
          (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) *
            ((2 : ℝ) ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ - 1 / 2)) *
            ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - t) / 2)) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2) := by
        rw [div_mul_eq_mul_div]; congr 1; field_simp [hμ0]; ring
    _ = _ := by rw [hpow1, hpow2]; congr 1; ring

private lemma differentiableOn_deriv_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    DifferentiableOn ℝ (deriv (lommelKernel μ ν)) (Set.Ioo (-1 : ℝ) 1) := by
  let D : ℝ := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)
  let expr : ℝ → ℝ := fun s ↦
    (-(μ - 1 / 2) * (1 - s) ^ (μ - 3 / 2) *
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - s) / 2) -
      (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 - s) ^ (μ - 1 / 2) *
        ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - s) / 2)) / D
  have hdiff : DifferentiableOn ℝ expr (Set.Ioo (-1 : ℝ) 1) := by
    intro s hs
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hx_ball : ‖(1 - s) / 2‖ < 1 := half_sub_norm_lt_one_of_Ioo hs
    have hmem : (1 - s) / 2 ∈ Metric.ball (0 : ℝ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]; exact hx_ball
    have hd_sub : DifferentiableAt ℝ (fun u : ℝ ↦ (1 - u) / 2) s :=
      ((differentiableAt_const (1 : ℝ)).sub differentiableAt_id).div_const 2
    have hd1 : DifferentiableAt ℝ (fun u : ℝ ↦ (1 - u) ^ (μ - 3 / 2)) s :=
      (((hasDerivAt_id s).const_sub (1 : ℝ)).rpow_const (Or.inl h1s)
        (p := μ - 3 / 2)).differentiableAt
    have hd2 : DifferentiableAt ℝ (fun u : ℝ ↦ (1 - u) ^ (μ - 1 / 2)) s :=
      (((hasDerivAt_id s).const_sub (1 : ℝ)).rpow_const (Or.inl h1s)
        (p := μ - 1 / 2)).differentiableAt
    have hF0 : DifferentiableAt ℝ
        (fun u : ℝ ↦ ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - u) / 2))
        s :=
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
        ((1 - s) / 2) hmem).differentiableAt).comp s hd_sub
    have hF1 : DifferentiableAt ℝ
        (fun u : ℝ ↦ ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - u) / 2))
        s :=
      ((TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2)
        ((1 - s) / 2) hmem).differentiableAt).comp s hd_sub
    exact (((((hd1.const_mul _).mul hF0).sub
      ((hd2.const_mul _).mul hF1)).div_const _)).differentiableWithinAt
  exact hdiff.congr fun s hs ↦ (hasDerivAt_lommelKernel_eq_add_one hμ ν hs).deriv

/-- Derivative formula (`Lommel.tex:321`) for `lommelKernel μ ν` when `μ - 1 / 2 ∉ -ℕ`. -/
theorem hasDerivAt_lommelKernel {μ : ℝ} (hμ_reg : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0) (ν : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (lommelKernel μ ν)
      ((1 - 2 * μ) / (2 * (1 - t) ^ (3 / 2 - μ)) *
        (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2))) t := by
  have hc1 : ∀ n : ℕ, (μ + 1 / 2 - 1) + n ≠ 0 := fun n hn ↦ hμ_reg n (by linarith)
  have hx0 : 0 < (1 - t) / 2 := by linarith [ht.2]
  have hx1 : (1 - t) / 2 < 1 := by linarith [ht.1]
  have hraw := hasDerivAt_rpow_mul_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc1 hx0 hx1
  have hw : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2 : ℝ)) t := by
    refine (((hasDerivAt_id t).const_sub 1).div_const 2).congr_deriv ?_
    simp; ring
  have hcomp := ((hraw.comp t hw).const_mul
    ((2 : ℝ) ^ (μ - 1 / 2) /
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)))
  have hev :
      lommelKernel μ ν =ᶠ[𝓝 t] fun s : ℝ ↦ (2 : ℝ) ^ (μ - 1 / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) *
          (((1 - s) / 2) ^ (μ + 1 / 2 - 1) *
            ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - s) / 2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [lommelKernel_def, show μ + 1 / 2 - 1 = μ - 1 / 2 by ring,
      div_mul_eq_mul_div, ← mul_assoc, two_rpow_mul_half_sub_rpow hs.2]
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hpow : (2 : ℝ) ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ + 1 / 2 - 2) =
      2 * (1 - t) ^ (μ - 3 / 2) := by
    rw [show μ + 1 / 2 - 2 = (μ - 1 / 2) - 1 by ring,
      two_rpow_mul_half_sub_rpow_sub_one ht.2, show μ - 1 / 2 - 1 = μ - 3 / 2 by ring]
  have hneg : (1 - t) ^ (μ - 3 / 2) = ((1 - t) ^ (3 / 2 - μ))⁻¹ := by
    rw [← Real.rpow_neg (by linarith [ht.2])]
    ring_nf
  rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring]
  have hstep :
      (2 : ℝ) ^ (μ - 1 / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2) *
        ((μ - 1 / 2) * ((1 - t) / 2) ^ (μ + 1 / 2 - 2) *
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2) * -(1 / 2)) =
      (1 - 2 * μ) / 4 * (2 ^ (μ - 1 / 2) * ((1 - t) / 2) ^ (μ + 1 / 2 - 2)) *
        (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2)) := by
    ring
  rw [hstep, hpow, hneg]
  ring

/-- Derivative formula (`Lommel.tex:321`) for `lommelKernel μ ν`. -/
theorem deriv_lommelKernel_eq {μ : ℝ} (hμ_reg : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0) (ν : ℝ)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (lommelKernel μ ν) t =
      (1 - 2 * μ) / (2 * (1 - t) ^ (3 / 2 - μ)) *
        (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2)) :=
  (hasDerivAt_lommelKernel hμ_reg ν ht).deriv

/-- Derivative recurrence (`Lommel.tex:325`):
`HasDerivAt (lommelKernel μ ν) (-lommelAConst μ ν * lommelKernel (μ - 1) ν t) t` on `(-1, 1)`. -/
theorem hasDerivAt_lommelKernel_eq_neg_a_mul {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (lommelKernel μ ν) (-lommelAConst μ ν * lommelKernel (μ - 1) ν t) t := by
  have hμ_reg : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hμ_pos : ∀ n : ℕ, μ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hd := hasDerivAt_lommelKernel hμ_reg ν ht
  refine hd.congr_deriv ?_
  have hF0 := ordinaryHypergeometric_half_add_nu μ ν hμ_pos
  have hF1 := ordinaryHypergeometric_half_add_nu (μ - 1) ν fun n hn ↦ hμ_reg n (by linarith)
  rw [show μ - 1 + 1 / 2 = μ - 1 / 2 by ring, show μ - 1 + ν + 1 = μ + ν by ring,
    show μ - 1 - ν + 1 = μ - ν by ring, show 1 / 2 - (μ - 1) = 3 / 2 - μ by ring] at hF1
  have hD0_ne : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
    (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible (by linarith) ν).mpr hadm
  have hD1_ne : ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 : ℝ) / 2) ≠ 0 := by
    have h := (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible
      (μ := μ - 1) (by linarith) ν).mpr hadm1
    rwa [show μ - 1 + 1 / 2 = μ - 1 / 2 by ring] at h
  have hG_rec : Real.Gamma (μ + 1 / 2) = (μ - 1 / 2) * Real.Gamma (μ - 1 / 2) := by
    rw [show μ + 1 / 2 = μ - 1 / 2 + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have h2_pow : (2 : ℝ) ^ (3 / 2 - μ) = 2 * (2 : ℝ) ^ (1 / 2 - μ) := by
    calc (2 : ℝ) ^ (3 / 2 - μ) = (2 : ℝ) ^ (1 + (1 / 2 - μ)) := by ring_nf
      _ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 / 2 - μ) := Real.rpow_add two_pos 1 (1 / 2 - μ)
      _ = 2 * (2 : ℝ) ^ (1 / 2 - μ) := by rw [Real.rpow_one]
  rw [lommelAdmissible_iff] at hadm hadm1
  have hG_1 : Real.Gamma ((μ + ν + 1) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm.1 n (by push_cast; linarith)
  have hG_2 : Real.Gamma ((μ - ν + 1) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm.2 n (by push_cast; linarith)
  have hG_3 : Real.Gamma ((μ + ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm1.1 n (by push_cast; linarith)
  have hG_4 : Real.Gamma ((μ - ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm1.2 n (by push_cast; linarith)
  have hG_m : Real.Gamma (μ - 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2_ne : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrpow_t : (1 - t) ^ (μ - 1 - 1 / 2) = ((1 - t) ^ (3 / 2 - μ))⁻¹ := by
    rw [← Real.rpow_neg (by linarith [ht.2])]; ring_nf
  have ht_ne : (1 - t) ^ (3 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos (by linarith [ht.2]) _).ne'
  have hratio : (1 - 2 * μ) / 2 /
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) =
      -lommelAConst μ ν /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 : ℝ) / 2) := by
    rw [div_eq_div_iff hD0_ne hD1_ne, hF0, hF1, hG_rec, h2_pow, lommelAConst_def,
      show μ + 1 + ν = μ + ν + 1 by ring, show μ + 1 - ν = μ - ν + 1 by ring,
      show (1 - 2 * μ) / 2 = -(μ - 1 / 2) by ring]
    set m := μ - 1 / 2
    have hm : m ≠ 0 := by dsimp [m]; linarith
    field_simp [hG_1, hG_2, hG_3, hG_4, hG_m, h2_ne, hpi_ne, hm]
  rw [lommelKernel_def, show μ - 1 + 1 / 2 = μ - 1 / 2 by ring, hrpow_t]
  calc (1 - 2 * μ) / (2 * (1 - t) ^ (3 / 2 - μ)) *
        (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2) /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) (1 / 2))
      = ((1 - 2 * μ) / 2 /
          ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)) *
          (((1 - t) ^ (3 / 2 - μ))⁻¹ *
            ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) ((1 - t) / 2)) := by
        ring
    _ = _ := by rw [hratio]; ring

/-- Derivative recurrence (`Lommel.tex:325`):
`deriv (lommelKernel μ ν) t + lommelAConst μ ν * lommelKernel (μ - 1) ν t = 0` on `(-1, 1)`. -/
theorem deriv_lommelKernel_add_a_mul {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (lommelKernel μ ν) t + lommelAConst μ ν * lommelKernel (μ - 1) ν t = 0 := by
  rw [(hasDerivAt_lommelKernel_eq_neg_a_mul hμ hadm hadm1 ht).deriv]
  ring

private lemma rpow_mul_hypergeometric_ode (μ ν : ℝ) (hμ : -1 / 2 < μ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := μ + 1 / 2
    let g : ℝ → ℝ := fun s ↦
      s ^ (c - 1) * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) c s
    x * (1 - x) * deriv (deriv g) x - (c - 2) * (1 - 2 * x) * deriv g x +
      (ν ^ 2 - (c - 3 / 2) ^ 2) * g x = 0 := by
  intro c g
  set a : ℝ := 1 / 2 + ν
  set b : ℝ := 1 / 2 - ν
  set F : ℝ → ℝ := ordinaryHypergeometric a b c
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [c]; linarith
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hx_ball : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ‖s‖ < 1 := fun s hs ↦ by
    rw [Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
  have hg_d1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((c - 1) * s ^ (c - 2) * F s + s ^ (c - 1) * deriv F s) s := by
    intro s hs
    have hp : HasDerivAt (fun u : ℝ ↦ u ^ (c - 1)) ((c - 1) * s ^ (c - 2)) s := by
      simpa [show c - 1 - 1 = c - 2 by ring] using
        Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := c - 1)
    have hF := hasDerivAt_ordinaryHypergeometric a b hc (hx_ball s hs)
    rw [← deriv_ordinaryHypergeometric a b hc (hx_ball s hs)] at hF
    exact (hp.mul hF).congr_deriv (by ring)
  have hev1 : deriv g =ᶠ[𝓝 x]
      fun s ↦ (c - 1) * s ^ (c - 2) * F s + s ^ (c - 1) * deriv F s := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    exact (hg_d1 s hs).deriv
  have hF_d1 : HasDerivAt F (deriv F x) x := by
    have hF := hasDerivAt_ordinaryHypergeometric a b hc (hx_ball x hx)
    rwa [← deriv_ordinaryHypergeometric a b hc (hx_ball x hx)] at hF
  have hF_d2 : HasDerivAt (deriv F) (deriv (deriv F) x) x := by
    have hnhd : deriv F =ᶠ[𝓝 x]
        fun w ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w := by
      have hmem : x ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact hx_ball x hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact deriv_ordinaryHypergeometric a b hc hw
    have hdF := ((hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
      (hx_ball x hx)).const_mul (a * b / c)).congr_of_eventuallyEq hnhd
    rwa [← hdF.deriv] at hdF
  have hp1 : HasDerivAt (fun s : ℝ ↦ (c - 1) * s ^ (c - 2))
      ((c - 1) * (c - 2) * x ^ (c - 3)) x := by
    have h := (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 2)).const_mul (c - 1)
    exact h.congr_deriv (by rw [show c - 2 - 1 = c - 3 by ring]; ring)
  have hp2 : HasDerivAt (fun s : ℝ ↦ s ^ (c - 1)) ((c - 1) * x ^ (c - 2)) x := by
    simpa [show c - 1 - 1 = c - 2 by ring] using
      Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 1)
  have hg_d2 : HasDerivAt (deriv g)
      ((c - 1) * (c - 2) * x ^ (c - 3) * F x + 2 * (c - 1) * x ^ (c - 2) * deriv F x +
        x ^ (c - 1) * deriv (deriv F) x) x := by
    refine (((hp1.mul hF_d1).add (hp2.mul hF_d2)).congr_of_eventuallyEq hev1).congr_deriv ?_
    ring
  have hxp1 : x * x ^ (c - 3) = x ^ (c - 2) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx.1]; ring_nf
  have hxp2 : x * x ^ (c - 2) = x ^ (c - 1) := by
    nth_rw 1 [← Real.rpow_one x]; rw [← Real.rpow_add hx.1]; ring_nf
  have hode := ordinaryHypergeometric_ode a b hc (hx_ball x hx)
  rw [show a + b + 1 = 2 by dsimp [a, b]; ring,
    show a * b = 1 / 4 - ν ^ 2 by dsimp [a, b]; ring] at hode
  rw [hg_d2.deriv, (hg_d1 x hx).deriv]
  dsimp only [g]
  have halg :
      x * (1 - x) * ((c - 1) * (c - 2) * x ^ (c - 3) * F x +
            2 * (c - 1) * x ^ (c - 2) * deriv F x + x ^ (c - 1) * deriv (deriv F) x) -
          (c - 2) * (1 - 2 * x) * ((c - 1) * x ^ (c - 2) * F x + x ^ (c - 1) * deriv F x) +
          (ν ^ 2 - (c - 3 / 2) ^ 2) * (x ^ (c - 1) * F x) =
        x ^ (c - 1) * (x * (1 - x) * deriv (deriv F) x + (c - 2 * x) * deriv F x -
          (1 / 4 - ν ^ 2) * F x) := by
    linear_combination (1 - x) * (c - 1) * (c - 2) * F x * hxp1 +
      ((c - 1) * (c - 2) * F x + 2 * (1 - x) * (c - 1) * deriv F x) * hxp2
  rw [halg, hode, mul_zero]

/-- Differential equation (`Lommel.tex:274`) for `lommelKernel μ ν` on `(-1, 1)` when
`-1 / 2 < μ`. -/
theorem lommelKernel_ode {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    (1 - t ^ 2) * deriv (deriv (lommelKernel μ ν)) t +
      (2 * μ - 3) * t * deriv (lommelKernel μ ν) t +
      (ν ^ 2 - (μ - 1) ^ 2) * lommelKernel μ ν t = 0 := by
  set c : ℝ := μ + 1 / 2
  set K : ℝ := (2 : ℝ) ^ (μ - 1 / 2) /
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) c ((1 : ℝ) / 2)
  let F : ℝ → ℝ := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) c
  let g : ℝ → ℝ := fun s ↦ s ^ (c - 1) * F s
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    dsimp [c]; linarith
  have hw : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ (1 - u) / 2) (-(1 / 2 : ℝ)) s := fun s ↦ by
    refine (((hasDerivAt_id s).const_sub 1).div_const 2).congr_deriv ?_
    simp; ring
  have hg_d1 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((c - 1) * x ^ (c - 2) * F x + x ^ (c - 1) * deriv F x) x := fun x hx ↦ by
    have hx_ball : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
    have h1 := Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 1)
    have h2 := hasDerivAt_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc hx_ball
    rw [← deriv_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc hx_ball] at h2
    exact (h1.mul h2).congr_deriv (by rw [show c - 1 - 1 = c - 2 by ring])
  have hg'_diff : DifferentiableAt ℝ (deriv g) ((1 - t) / 2) := by
    have hdiff : DifferentiableOn ℝ (deriv g) (Set.Ioo (0 : ℝ) 1) := by
      have hdiff_expr : DifferentiableOn ℝ
          (fun x : ℝ ↦ (c - 1) * x ^ (c - 2) * F x +
            x ^ (c - 1) * ((1 / 2 + ν) * (1 / 2 - ν) / c *
              ordinaryHypergeometric (1 / 2 + ν + 1) (1 / 2 - ν + 1) (c + 1) x))
          (Set.Ioo (0 : ℝ) 1) := by
        intro x hx
        have hmem : x ∈ Metric.ball (0 : ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
        have h1 : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (c - 2)) x :=
          (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 2)).differentiableAt
        have h2 : DifferentiableAt ℝ (fun u : ℝ ↦ u ^ (c - 1)) x :=
          (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne') (p := c - 1)).differentiableAt
        have hF0 : DifferentiableAt ℝ F x :=
          (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν) c x
            hmem).differentiableAt
        have hF1 : DifferentiableAt ℝ
            (ordinaryHypergeometric (1 / 2 + ν + 1) (1 / 2 - ν + 1) (c + 1)) x :=
          (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν + 1) (1 / 2 - ν + 1)
            (c + 1) x hmem).differentiableAt
        exact (((h1.const_mul _).mul hF0).add
          (h2.mul (hF1.const_mul _))).differentiableWithinAt
      refine hdiff_expr.congr fun x hx ↦ ?_
      have hx_ball : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
      rw [(hg_d1 x hx).deriv, deriv_ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) hc hx_ball]
    exact hdiff.differentiableAt (isOpen_Ioo.mem_nhds ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hf_eq : ∀ s ∈ Set.Ioo (-1 : ℝ) 1, lommelKernel μ ν s = K * g ((1 - s) / 2) := by
    intro s hs
    rw [lommelKernel_def]
    dsimp [K, g, F, c]
    rw [show μ + 1 / 2 - 1 = μ - 1 / 2 by ring, div_mul_eq_mul_div, ← mul_assoc,
      two_rpow_mul_half_sub_rpow hs.2]
  have hf_d1 : ∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (lommelKernel μ ν) (-(K / 2) * deriv g ((1 - s) / 2)) s := by
    intro s hs
    have hs01 : (1 - s) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hcomp := (((hg_d1 _ hs01).differentiableAt.hasDerivAt.comp s (hw s)).const_mul K)
    have hev : lommelKernel μ ν =ᶠ[𝓝 s] fun u ↦ K * g ((1 - u) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact hf_eq u hu
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hf_d2 : HasDerivAt (deriv (lommelKernel μ ν))
      (K / 4 * deriv (deriv g) ((1 - t) / 2)) t := by
    have hev : deriv (lommelKernel μ ν) =ᶠ[𝓝 t]
        fun s ↦ -(K / 2) * deriv g ((1 - s) / 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (hf_d1 s hs).deriv
    have hcomp := ((hg'_diff.hasDerivAt.comp t (hw t)).const_mul (-(K / 2)))
    refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hx01 : (1 - t) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hode_g := rpow_mul_hypergeometric_ode μ ν hμ hx01
  dsimp only [c, g, F] at hode_g ⊢
  rw [hf_d2.deriv, (hf_d1 t ht).deriv, hf_eq t ht]
  have hrel :
      (1 - t ^ 2) * (K / 4 * deriv (deriv g) ((1 - t) / 2)) +
          (2 * μ - 3) * t * (-(K / 2) * deriv g ((1 - t) / 2)) +
          (ν ^ 2 - (μ - 1) ^ 2) * (K * g ((1 - t) / 2)) =
        K * ((1 - t) / 2 * (1 - (1 - t) / 2) * deriv (deriv g) ((1 - t) / 2) -
          (c - 2) * (1 - 2 * ((1 - t) / 2)) * deriv g ((1 - t) / 2) +
          (ν ^ 2 - (c - 3 / 2) ^ 2) * g ((1 - t) / 2)) := by
    dsimp [c]; ring
  dsimp only [c, g, F] at hrel
  rw [hrel, hode_g, mul_zero]

private lemma tendsto_one_sub_rpow_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun t : ℝ ↦ (1 - t) ^ p) (𝓝[<] 1) (𝓝 0) := by
  have hc : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 := Real.continuousAt_rpow_const 0 p (Or.inr hp.le)
  have hlim : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 (1 - 1 : ℝ)) :=
    (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
  rw [sub_self] at hlim
  simpa [Function.comp_def, Real.zero_rpow hp.ne'] using hc.tendsto.comp hlim

private lemma tendsto_hypergeometric_half_sub_one_left (a b c : ℝ) :
    Tendsto (fun t : ℝ ↦ ordinaryHypergeometric a b c ((1 - t) / 2)) (𝓝[<] 1) (𝓝 1) := by
  have hcont : ContinuousAt (ordinaryHypergeometric a b c : ℝ → ℝ) 0 :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a b c (0 : ℝ) (by simp)).continuousAt
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) / 2) (𝓝[<] 1) (𝓝 ((1 - 1 : ℝ) / 2)) :=
    ((tendsto_const_nhds.sub tendsto_id).div_const 2).mono_left nhdsWithin_le_nhds
  rw [sub_self, zero_div] at hlim
  simpa [Function.comp_def] using hcont.tendsto.comp hlim

/-- First boundary limit (`Lommel.tex:278`):
`(1 - t) * f_{μ,ν}(t) → 0` as `t → 1⁻` for all `-1 / 2 < μ`. -/
theorem tendsto_one_sub_mul_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - t) * lommelKernel μ ν t) (𝓝[<] 1) (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ ↦ (1 - t) ^ (μ + 1 / 2)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_one_sub_rpow_zero (by linarith)
  have hhg := tendsto_hypergeometric_half_sub_one_left (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
  have hprod := (hp.mul hhg).div_const
    (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))
  rw [zero_mul, zero_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  have hpow : (1 - t) * (1 - t) ^ (μ - 1 / 2) = (1 - t) ^ (μ + 1 / 2) := by
    calc (1 - t) * (1 - t) ^ (μ - 1 / 2)
        = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (μ - 1 / 2) := by rw [Real.rpow_one]
      _ = (1 - t) ^ (1 + (μ - 1 / 2)) := (Real.rpow_add (by linarith [ht.2]) 1 (μ - 1 / 2)).symm
      _ = (1 - t) ^ (μ + 1 / 2) := by ring_nf
  rw [lommelKernel_def, ← hpow]
  ring

/-- Left boundary limit `f_{μ,ν}(t) → 0` as `t → 1⁻` whenever `1 / 2 < μ` (`Lommel.tex:391`). -/
theorem tendsto_lommelKernel_one_left_zero {μ : ℝ} (hμ : 1 / 2 < μ) (ν : ℝ) :
    Tendsto (lommelKernel μ ν) (𝓝[<] 1) (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ ↦ (1 - t) ^ (μ - 1 / 2)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_one_sub_rpow_zero (by linarith)
  have hhg := tendsto_hypergeometric_half_sub_one_left (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
  have hprod := (hp.mul hhg).div_const
    (ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))
  rw [zero_mul, zero_div] at hprod
  exact hprod.congr fun t ↦ (lommelKernel_def μ ν t).symm

/-- Second boundary limit (`Lommel.tex:278`):
`(1 - t^2) * f'_{μ,ν}(t) + (2μ - 1) * t * f_{μ,ν}(t) → 0` as `t → 1⁻` for all `-1 / 2 < μ`. -/
theorem tendsto_boundary_deriv_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - t ^ 2) * deriv (lommelKernel μ ν) t +
        (2 * μ - 1) * t * lommelKernel μ ν t)
      (𝓝[<] 1) (𝓝 0) := by
  have hp : Tendsto (fun t : ℝ ↦ (1 - t) ^ (μ + 1 / 2)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_one_sub_rpow_zero (by linarith)
  have hhg0 := tendsto_hypergeometric_half_sub_one_left (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
  have hhg1 := tendsto_hypergeometric_half_sub_one_left (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2)
  have h1t : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
    have h : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) + 1)) :=
      tendsto_const_nhds.add tendsto_id
    rw [one_add_one_eq_two] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hfactor : Tendsto (fun t : ℝ ↦
      (-(μ - 1 / 2) * ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2) -
        (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 + t) *
          ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - t) / 2)) /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))
      (𝓝[<] 1)
      (𝓝 ((-(μ - 1 / 2) * 1 - (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * 2 * 1) /
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2))) :=
    (((tendsto_const_nhds.mul hhg0).sub
      ((tendsto_const_nhds.mul h1t).mul hhg1)).div_const _)
  have hprod := hp.mul hfactor
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)] with t ht
  rw [(hasDerivAt_lommelKernel_eq_add_one hμ ν ht).deriv, lommelKernel_def]
  set F0 := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - t) / 2)
  set F1 := ordinaryHypergeometric (3 / 2 + ν) (3 / 2 - ν) (μ + 3 / 2) ((1 - t) / 2)
  set D := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2)
  have hpow1 : (1 - t) * (1 - t) ^ (μ - 3 / 2) = (1 - t) ^ (μ - 1 / 2) := by
    calc (1 - t) * (1 - t) ^ (μ - 3 / 2)
        = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (μ - 3 / 2) := by rw [Real.rpow_one]
      _ = (1 - t) ^ (1 + (μ - 3 / 2)) := (Real.rpow_add (by linarith [ht.2]) 1 (μ - 3 / 2)).symm
      _ = (1 - t) ^ (μ - 1 / 2) := by ring_nf
  have hpow2 : (1 - t) * (1 - t) ^ (μ - 1 / 2) = (1 - t) ^ (μ + 1 / 2) := by
    calc (1 - t) * (1 - t) ^ (μ - 1 / 2)
        = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (μ - 1 / 2) := by rw [Real.rpow_one]
      _ = (1 - t) ^ (1 + (μ - 1 / 2)) := (Real.rpow_add (by linarith [ht.2]) 1 (μ - 1 / 2)).symm
      _ = (1 - t) ^ (μ + 1 / 2) := by ring_nf
  have hstep1 :
      (1 - t ^ 2) * ((-(μ - 1 / 2) * (1 - t) ^ (μ - 3 / 2) * F0 -
          (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 - t) ^ (μ - 1 / 2) * F1) / D) =
        (-(μ - 1 / 2) * (1 + t) * (1 - t) ^ (μ - 1 / 2) * F0 -
          (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 + t) * (1 - t) ^ (μ + 1 / 2) * F1) / D := by
    calc (1 - t ^ 2) * ((-(μ - 1 / 2) * (1 - t) ^ (μ - 3 / 2) * F0 -
            (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 - t) ^ (μ - 1 / 2) * F1) / D)
        = (-(μ - 1 / 2) * (1 + t) * ((1 - t) * (1 - t) ^ (μ - 3 / 2)) * F0 -
            (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 + t) *
              ((1 - t) * (1 - t) ^ (μ - 1 / 2)) * F1) / D := by ring
      _ = _ := by rw [hpow1, hpow2]
  rw [hstep1]
  calc (1 - t) ^ (μ + 1 / 2) *
        ((-(μ - 1 / 2) * F0 - (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 + t) * F1) / D)
      = (-(μ - 1 / 2) * ((1 - t) * (1 - t) ^ (μ - 1 / 2)) * F0 -
          (1 / 4 - ν ^ 2) / (2 * (μ + 1 / 2)) * (1 + t) * (1 - t) ^ (μ + 1 / 2) * F1) / D := by
          rw [hpow2]; ring
    _ = _ := by ring

/-! ### 2. Unit-Interval Integral `(333)` (`Lommel.tex:333`) -/

private lemma lommelAConst_add_one_ne_zero {μ ν : ℝ} (hadm : LommelAdmissible μ ν)
    (hadm1 : LommelAdmissible (μ + 1) ν) : lommelAConst (μ + 1) ν ≠ 0 := by
  rw [lommelAConst_def]
  rw [lommelAdmissible_iff] at hadm hadm1
  have hg1 : Real.Gamma ((μ + 1 + 1 + ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm1.1 n (by push_cast; linarith)
  have hg2 : Real.Gamma ((μ + 1 + 1 - ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm1.2 n (by push_cast; linarith)
  have hg3 : Real.Gamma ((μ + 1 + ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm.1 n (by push_cast; linarith)
  have hg4 : Real.Gamma ((μ + 1 - ν) / 2) ≠ 0 :=
    Real.Gamma_ne_zero fun n hn ↦ hadm.2 n (by push_cast; linarith)
  exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hg1 hg2)) (mul_ne_zero hg3 hg4)

/-- Normalization integral `(333)` (`Lommel.tex:333`):
`∫ t in 0..1, lommelKernel μ ν t = (lommelAConst (μ + 1) ν)⁻¹` for `-1 / 2 < μ`. -/
theorem integral_lommelKernel_eq_inv_a {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) :
    ∫ t in (0 : ℝ)..1, lommelKernel μ ν t = (lommelAConst (μ + 1) ν)⁻¹ := by
  have hμ1 : 1 / 2 < μ + 1 := by linarith
  have hadm' : LommelAdmissible (μ + 1 - 1) ν := by simpa [add_sub_cancel_right] using hadm
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (lommelKernel (μ + 1) ν) (-lommelAConst (μ + 1) ν * lommelKernel μ ν t) t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    simpa [add_sub_cancel_right] using
      hasDerivAt_lommelKernel_eq_neg_a_mul hμ1 hadm1 hadm' ht'
  have hint : IntervalIntegrable (fun t : ℝ ↦ -lommelAConst (μ + 1) ν * lommelKernel μ ν t)
      volume 0 1 :=
    (intervalIntegrable_lommelKernel hμ ν).const_mul _
  have h0_cont : ContinuousAt (lommelKernel (μ + 1) ν) 0 :=
    (continuousOn_lommelKernel_Ioo (μ + 1) ν).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, zero_lt_one⟩)
  have h0_den :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
    (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible (by linarith) ν).mpr hadm1
  have ha : Tendsto (lommelKernel (μ + 1) ν) (𝓝[>] 0) (𝓝 1) := by
    simpa only [lommelKernel_zero h0_den] using
      h0_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hb : Tendsto (lommelKernel (μ + 1) ν) (𝓝[<] 1) (𝓝 0) :=
    tendsto_lommelKernel_one_left_zero hμ1 ν
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv hint ha hb
  rw [intervalIntegral.integral_const_mul, zero_sub] at hftc
  have ha_ne : lommelAConst (μ + 1) ν ≠ 0 := lommelAConst_add_one_ne_zero hadm hadm1
  apply mul_left_cancel₀ ha_ne
  rw [mul_inv_cancel₀ ha_ne]
  linear_combination -hftc

/-- Explicit Gamma form of `(333)` (`Lommel.tex:333`):
`∫ t in 0..1, lommelKernel μ ν t = Γ((μ+1+ν)/2)*Γ((μ+1-ν)/2) / (2*Γ((μ+ν)/2+1)*Γ((μ-ν)/2+1))`. -/
theorem integral_lommelKernel_eq_gamma {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) :
    ∫ t in (0 : ℝ)..1, lommelKernel μ ν t =
      Real.Gamma ((μ + 1 + ν) / 2) * Real.Gamma ((μ + 1 - ν) / 2) /
        (2 * Real.Gamma ((μ + ν) / 2 + 1) * Real.Gamma ((μ - ν) / 2 + 1)) := by
  rw [integral_lommelKernel_eq_inv_a hμ hadm hadm1, lommelAConst_def, inv_div]
  rw [show (μ + 1 + 1 + ν) / 2 = (μ + ν) / 2 + 1 by ring,
    show (μ + 1 + 1 - ν) / 2 = (μ - ν) / 2 + 1 by ring]
  ring

/-! ### 3. Sine Integral Representation (`Lommel.tex:297-302`) -/

private lemma lommelKernel_moment_step {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (k : ℕ) :
    ((μ + (k : ℝ) + 1) ^ 2 - ν ^ 2) * ∫ t in (0 : ℝ)..1, t ^ (k + 1) * lommelKernel μ ν t =
      if k = 0 then 1
      else (k : ℝ) * (k + 1) * ∫ t in (0 : ℝ)..1, t ^ (k - 1) * lommelKernel μ ν t := by
  let f : ℝ → ℝ := lommelKernel μ ν
  let B : ℝ → ℝ := fun t ↦
    t ^ (k + 1) * ((1 - t ^ 2) * deriv f t + (2 * μ - 1) * t * f t) -
      ((k : ℝ) + 1) * t ^ k * (1 - t ^ 2) * f t
  have hderiv_diff := differentiableOn_deriv_lommelKernel hμ ν
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt B
        (((μ + (k : ℝ) + 1) ^ 2 - ν ^ 2) * (t ^ (k + 1) * f t) -
          (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * f t)) t := by
    intro t ht
    have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have hf_d := hasDerivAt_lommelKernel_eq_add_one hμ ν ht'
    have hf_d' : HasDerivAt f (deriv f t) t := by rwa [← hf_d.deriv] at hf_d
    have hf''_d : HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      (hderiv_diff.differentiableAt (isOpen_Ioo.mem_nhds ht')).hasDerivAt
    have h1t2_d : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
    have hlin_d : HasDerivAt (fun s : ℝ ↦ (2 * μ - 1) * s * f s)
        ((2 * μ - 1) * f t + (2 * μ - 1) * t * deriv f t) t := by
      have h' := ((hasDerivAt_id t).const_mul (2 * μ - 1)).mul hf_d'
      exact h'.congr_deriv (by simp)
    have hW_d : HasDerivAt (fun s : ℝ ↦ (1 - s ^ 2) * deriv f s + (2 * μ - 1) * s * f s)
        (-2 * t * deriv f t + (1 - t ^ 2) * deriv (deriv f) t +
          (2 * μ - 1) * f t + (2 * μ - 1) * t * deriv f t) t :=
      ((h1t2_d.mul hf''_d).add hlin_d).congr_deriv (by ring)
    have hpow_d : HasDerivAt (fun s : ℝ ↦ s ^ (k + 1)) (((k : ℝ) + 1) * t ^ k) t := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (k + 1) t
    have hA_d := hpow_d.mul hW_d
    have hC_d : HasDerivAt (fun s : ℝ ↦ ((k : ℝ) + 1) * s ^ k * (1 - s ^ 2) * f s)
        (((k : ℝ) + 1) * ((k : ℝ) * t ^ (k - 1) * (1 - t ^ 2) * f t +
          t ^ k * (-2 * t) * f t + t ^ k * (1 - t ^ 2) * deriv f t)) t := by
      have h1 := ((hasDerivAt_pow k t).const_mul ((k : ℝ) + 1)).mul h1t2_d
      refine (h1.mul hf_d').congr_deriv ?_
      simp only [Pi.mul_apply]; ring
    have hode : (1 - t ^ 2) * deriv (deriv f) t + (2 * μ - 3) * t * deriv f t +
        (ν ^ 2 - (μ - 1) ^ 2) * f t = 0 := lommelKernel_ode hμ ν ht'
    have hode' : (1 - t ^ 2) * deriv (deriv f) t + (2 * μ - 3) * t * deriv f t =
        -((ν ^ 2 - (μ - 1) ^ 2) * f t) := by
      linear_combination hode
    refine (hA_d.sub hC_d).congr_deriv ?_
    have hpow_k : t ^ (k + 1) = t ^ k * t := pow_succ t k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, zero_mul, sub_zero, pow_one]
      linear_combination t * hode
    · have hp2 : t ^ (k - 1) * t ^ 2 = t ^ (k + 1) := by
        rw [← pow_add, show k - 1 + 2 = k + 1 by omega]
      calc ((k : ℝ) + 1) * t ^ k * ((1 - t ^ 2) * deriv f t + (2 * μ - 1) * t * f t) +
            t ^ (k + 1) * (-2 * t * deriv f t + (1 - t ^ 2) * deriv (deriv f) t +
              (2 * μ - 1) * f t + (2 * μ - 1) * t * deriv f t) -
            ((k : ℝ) + 1) * ((k : ℝ) * t ^ (k - 1) * (1 - t ^ 2) * f t +
              t ^ k * (-2 * t) * f t + t ^ k * (1 - t ^ 2) * deriv f t)
          = ((k : ℝ) + 1) * (2 * μ - 1) * (t ^ k * t) * f t +
              t ^ (k + 1) * ((1 - t ^ 2) * deriv (deriv f) t + (2 * μ - 3) * t * deriv f t +
                (2 * μ - 1) * f t) -
              (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * f t) +
              (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * t ^ 2) * f t +
              2 * ((k : ℝ) + 1) * (t ^ k * t) * f t := by ring
        _ = ((k : ℝ) + 1) * (2 * μ - 1) * t ^ (k + 1) * f t +
              t ^ (k + 1) * (-((ν ^ 2 - (μ - 1) ^ 2) * f t) + (2 * μ - 1) * f t) -
              (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * f t) +
              (k : ℝ) * ((k : ℝ) + 1) * t ^ (k + 1) * f t +
              2 * ((k : ℝ) + 1) * t ^ (k + 1) * f t := by
                rw [← hpow_k, hp2, hode']
        _ = ((μ + (k : ℝ) + 1) ^ 2 - ν ^ 2) * (t ^ (k + 1) * f t) -
              (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * f t) := by ring
  have hi1 : IntervalIntegrable (fun t : ℝ ↦
      ((μ + (k : ℝ) + 1) ^ 2 - ν ^ 2) * (t ^ (k + 1) * f t)) volume 0 1 :=
    ((intervalIntegrable_lommelKernel hμ ν).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))).const_mul _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦
      (k : ℝ) * ((k : ℝ) + 1) * (t ^ (k - 1) * f t)) volume 0 1 :=
    ((intervalIntegrable_lommelKernel hμ ν).continuousOn_mul
      (Continuous.continuousOn (by fun_prop))).const_mul _
  have hB0 : Tendsto B (𝓝[>] 0) (𝓝 (if k = 0 then (-1 : ℝ) else 0)) := by
    have h0_mem : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
    have hf_cont0 : ContinuousAt f 0 :=
      (continuousOn_lommelKernel_Ioo μ ν).continuousAt (isOpen_Ioo.mem_nhds h0_mem)
    have hf'_cont0 : ContinuousAt (deriv f) 0 :=
      (hderiv_diff.differentiableAt (isOpen_Ioo.mem_nhds h0_mem)).continuousAt
    have hB_cont0 : ContinuousAt B 0 :=
      ((continuousAt_id.pow (k + 1)).mul
        (((continuousAt_const.sub (continuousAt_id.pow 2)).mul hf'_cont0).add
          ((continuousAt_const.mul continuousAt_id).mul hf_cont0))).sub
        (((continuousAt_const.mul (continuousAt_id.pow k)).mul
          (continuousAt_const.sub (continuousAt_id.pow 2))).mul hf_cont0)
    have hden :
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
      (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible hμ ν).mpr hadm
    have hf0 : f 0 = 1 := lommelKernel_zero hden
    have hB0_val : B 0 = if k = 0 then (-1 : ℝ) else 0 := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [B, hf0]
      · simp [B, hk0, zero_pow hk0]
    rw [← hB0_val]
    exact hB_cont0.tendsto.mono_left nhdsWithin_le_nhds
  have hB1 : Tendsto B (𝓝[<] 1) (𝓝 0) := by
    have hp1 : Tendsto (fun t : ℝ ↦ t ^ (k + 1)) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
      simpa using ((continuous_pow (k + 1)).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
    have hT1 : Tendsto
        (fun t : ℝ ↦ t ^ (k + 1) * ((1 - t ^ 2) * deriv f t + (2 * μ - 1) * t * f t))
        (𝓝[<] 1) (𝓝 0) := by
      simpa using hp1.mul (tendsto_boundary_deriv_lommelKernel hμ ν)
    have hp2 : Tendsto (fun t : ℝ ↦ ((k : ℝ) + 1) * t ^ k * (1 + t)) (𝓝[<] 1)
        (𝓝 (((k : ℝ) + 1) * 1 * 2)) := by
      have ht1 : Tendsto (fun t : ℝ ↦ t ^ k) (𝓝[<] (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using ((continuous_pow k).tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      have ht2 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝[<] (1 : ℝ)) (𝓝 (2 : ℝ)) := by
        simpa [one_add_one_eq_two] using
          (tendsto_const_nhds.add tendsto_id : Tendsto (fun t : ℝ ↦ (1 : ℝ) + t) (𝓝 1) _).mono_left
            nhdsWithin_le_nhds
      exact (tendsto_const_nhds.mul ht1).mul ht2
    have hT2 : Tendsto (fun t : ℝ ↦ ((k : ℝ) + 1) * t ^ k * (1 - t ^ 2) * f t) (𝓝[<] 1) (𝓝 0) := by
      have hmul := hp2.mul (tendsto_one_sub_mul_lommelKernel hμ ν)
      rw [mul_zero] at hmul
      exact hmul.congr fun t ↦ by ring
    simpa [B] using hT1.sub hT2
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      zero_lt_one hderiv (hi1.sub hi2) hB0 hB1
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero] at hftc ⊢
    linarith
  · simp only [hk0, ↓reduceIte, sub_zero] at hftc ⊢
    linarith

private lemma lommelSSeriesTerm_eq_integral_odd_moment {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (n : ℕ) :
    lommelSSeriesTerm μ ν n =
      (-1 : ℂ) ^ n / (((2 * n + 1)! : ℕ) : ℂ) *
        ((∫ t in (0 : ℝ)..1, t ^ (2 * n + 1) * lommelKernel μ ν t : ℝ) : ℂ) := by
  have hsq : ∀ k : ℕ, (μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2 ≠ 0 :=
    hadm.add_odd_sq_sub_sq_ne_zero
  have hreal :
      (-1 : ℝ) ^ n / ∏ k ∈ Finset.range (n + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2) =
        (-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ) *
          (∫ t in (0 : ℝ)..1, t ^ (2 * n + 1) * lommelKernel μ ν t) := by
    induction n with
    | zero =>
      simp only [pow_zero, zero_add, Finset.range_one, Finset.prod_singleton, mul_zero,
        Nat.cast_one, Nat.factorial_one, div_one, one_mul]
      have h0 := lommelKernel_moment_step hμ hadm 0
      simp only [Nat.cast_zero, add_zero, ↓reduceIte] at h0
      rw [div_eq_iff hadm.one_add_sq_sub_sq_ne_zero]
      linarith
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ (-1 : ℝ) m]
      have hstep := lommelKernel_moment_step hμ hadm (2 * m + 2)
      have hsucc : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
      have hpred : 2 * m + 2 - 1 = 2 * m + 1 := by omega
      simp only [show 2 * m + 2 ≠ 0 by omega, ↓reduceIte, hpred] at hstep
      have hden : (μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2 ≠ 0 := hsq (m + 1)
      have hden' : (μ + ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2 ≠ 0 := by
        convert hden using 3; push_cast; ring
      have hI :
          ∫ t in (0 : ℝ)..1, t ^ (2 * m + 2 + 1) * lommelKernel μ ν t =
            ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) + 1) /
              ((μ + ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) *
              ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * lommelKernel μ ν t := by
        rw [div_mul_eq_mul_div, eq_div_iff hden']
        push_cast at hstep ⊢
        linarith
      have hfac : ((2 * m + 2 + 1)! : ℝ) =
          ((2 * m + 2 : ℕ) + 1) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hprod_ne : ∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsq k
      have hm1_ne : (((2 * m + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hm2_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm_fac : ((2 * m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m + 1).factorial_ne_zero
      rw [hsucc, hI, hfac]
      calc (-1 : ℝ) ^ m * (-1) /
            ((∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2)) *
              ((μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2))
          = ((-1 : ℝ) ^ m / ∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2)) *
              ((-1 : ℝ) / ((μ + ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2)) := by
            have heq : ((μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2) =
                ((μ + ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) := by push_cast; ring
            rw [heq]; field_simp [hprod_ne, hden']
        _ = ((-1 : ℝ) ^ m / ((2 * m + 1)! : ℝ) *
              (∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * lommelKernel μ ν t)) *
              ((-1 : ℝ) / ((μ + ((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2)) := by rw [ih]
        _ = _ := by field_simp [hden', hm1_ne, hm2_ne, hm_fac]
  have hcast := congrArg Complex.ofReal hreal
  rw [lommelSSeriesTerm_def]
  simpa [Complex.ofReal_prod] using hcast

private lemma intervalIntegrable_ofReal_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) volume 0 1 :=
  ⟨Complex.ofRealCLM.integrable_comp (intervalIntegrable_lommelKernel hμ ν).1,
   Complex.ofRealCLM.integrable_comp (intervalIntegrable_lommelKernel hμ ν).2⟩

private lemma intervalIntegrable_complex_mul_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ)
    {k : ℝ → ℂ} (hk : Continuous k) :
    IntervalIntegrable (fun t : ℝ ↦ k t * (lommelKernel μ ν t : ℂ)) volume 0 1 :=
  (intervalIntegrable_ofReal_lommelKernel hμ ν).continuousOn_mul hk.continuousOn

private lemma hasSum_integral_mul_lommelKernel {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ)
    {psi : ℕ → ℝ → ℂ} {h : ℝ → ℂ} {a : ℕ → ℝ}
    (hpsi_cont : ∀ n, Continuous (psi n))
    (hsum : ∀ t : ℝ, HasSum (fun n ↦ psi n t) (h t))
    (hle : ∀ n, ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖psi n t‖ ≤ a n)
    (ha : Summable a) :
    HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, psi n t * (lommelKernel μ ν t : ℂ))
      (∫ t in (0 : ℝ)..1, h t * (lommelKernel μ ν t : ℂ)) := by
  have hint_kern := intervalIntegrable_lommelKernel hμ ν
  have hF_int : ∀ n : ℕ,
      IntegrableOn (fun t : ℝ ↦ psi n t * (lommelKernel μ ν t : ℂ)) (Set.Ioc 0 1) volume :=
    fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegrable_complex_mul_lommelKernel hμ ν (hpsi_cont n))
  let M : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, ‖lommelKernel μ ν t‖
  have hM_int : IntegrableOn (fun t : ℝ ↦ ‖lommelKernel μ ν t‖) (Set.Ioc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_kern).norm
  have hF_norm_sum : Summable (fun n : ℕ ↦
      ∫ t in Set.Ioc (0 : ℝ) 1, ‖psi n t * (lommelKernel μ ν t : ℂ)‖) := by
    refine Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (ha.mul_right M)
    have hbound := setIntegral_mono_on (hF_int n).norm (hM_int.const_mul (a n)) measurableSet_Ioc
      fun t ht ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hle n t ht) (norm_nonneg _)
    simpa [integral_const_mul, M] using hbound
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htsum_eq :
      (fun t : ℝ ↦ ∑' n : ℕ, psi n t * (lommelKernel μ ν t : ℂ)) =
        fun t : ℝ ↦ h t * (lommelKernel μ ν t : ℂ) := by
    ext t; exact ((hsum t).mul_right (lommelKernel μ ν t : ℂ)).tsum_eq
  rw [htsum_eq] at hsum_int
  simpa only [← intervalIntegral.integral_of_le zero_le_one] using hsum_int

/-- Reduced sine integral identity (`Lommel.tex:300`) valid for all `z : ℂ`:
`z * lommelSReduced μ ν z = ∫ t in 0..1, Complex.sin (z * t) * lommelKernel μ ν t`. -/
theorem lommelSReduced_mul_eq_integral_sin {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (z : ℂ) :
    z * lommelSReduced μ ν z =
      ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) := by
  let psi : ℕ → ℝ → ℂ := fun n t ↦
    (-1 : ℂ) ^ n * (z * (t : ℂ)) ^ (2 * n + 1) / (((2 * n + 1)! : ℕ) : ℂ)
  have hsum_int := hasSum_integral_mul_lommelKernel hμ ν (psi := psi)
    (h := fun t ↦ Complex.sin (z * (t : ℂ)))
    (a := fun n ↦ ‖z‖ ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))
    (fun _ ↦ by fun_prop)
    (fun t ↦ Complex.hasSum_sin (z * (t : ℂ)))
    (fun n t ht ↦ by
      dsimp [psi]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have ht_le : |t| ^ (2 * n + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (by rw [abs_of_pos ht.1]; exact ht.2)
      rw [mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) ht_le) (by positivity))
    ((Real.summable_pow_div_factorial ‖z‖).comp_injective fun _ _ h ↦ by omega)
  have hS : HasSum (fun n : ℕ ↦ lommelSSeriesTerm μ ν n * z ^ (2 * n + 1))
      (z * lommelSReduced μ ν z) :=
    ((hasSum_lommelSReduced hadm z).mul_left z).congr_fun fun n ↦ by rw [pow_succ]; ring
  refine hS.unique (hsum_int.congr_fun fun n ↦ ?_)
  have hcongr :
      (fun t : ℝ ↦ psi n t * (lommelKernel μ ν t : ℂ)) =
        fun t : ℝ ↦ (((-1 : ℂ) ^ n / (((2 * n + 1)! : ℕ) : ℂ) * z ^ (2 * n + 1)) *
          ((t ^ (2 * n + 1) * lommelKernel μ ν t : ℝ) : ℂ)) := by
    ext t; dsimp [psi]; rw [mul_pow]; push_cast; ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    lommelSSeriesTerm_eq_integral_odd_moment hμ hadm n]
  ring

/-- Proposition 1 / Eq. (intr) (`Lommel.tex:297-302`) for all `z ≠ 0`:
`s_{μ,ν}(z) = z ^ μ * ∫ t in 0..1, sin (z * t) * f_{μ,ν}(t) dt` when `-1 / 2 < μ`. -/
theorem lommelS_eq_integral_sin_of_ne_zero {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) {z : ℂ} (hz : z ≠ 0) :
    lommelS μ ν z =
      z ^ (μ : ℂ) * ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) := by
  rw [lommelS_eq_cpow_mul μ ν hz, lommelSReduced_mul_eq_integral_sin hμ hadm z]

/-- Proposition 1 / Eq. (intr) (`Lommel.tex:297-302`) on `Complex.slitPlane`:
`s_{μ,ν}(z) = z ^ μ * ∫ t in 0..1, sin (z * t) * f_{μ,ν}(t) dt`. -/
theorem lommelS_eq_integral_sin {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    lommelS μ ν z =
      z ^ (μ : ℂ) * ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) :=
  lommelS_eq_integral_sin_of_ne_zero hμ hadm (Complex.slitPlane_ne_zero hz)

/-! ### 4. Ferrers Function Integral Representation (`Lommel.tex:309`) -/

private lemma real_ferrersP_eq_of_mem_Ioo {μ : ℝ} (hμ : -1 / 2 < μ) (ν : ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    Real.ferrersP (ν - 1 / 2) (-μ + 1 / 2) x =
      ((1 + x) / (1 - x)) ^ (1 / 4 - μ / 2) *
        ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - x) / 2) /
        Real.Gamma (μ + 1 / 2) := by
  rw [Real.ferrersP_def, Complex.ferrersP_def]
  have hq_pos : 0 < (1 + x) / (1 - x) := div_pos (by linarith [hx.1]) (by linarith [hx.2])
  have hcpow :
      ((1 + (x : ℂ)) / (1 - (x : ℂ))) ^ ((((-μ + 1 / 2 : ℝ) : ℂ)) / 2) =
        ((((((1 + x) / (1 - x)) ^ (1 / 4 - μ / 2) : ℝ) : ℂ))) := by
    have hq_cast : (1 + (x : ℂ)) / (1 - (x : ℂ)) = (((1 + x) / (1 - x) : ℝ) : ℂ) := by
      push_cast; rfl
    have hp_cast : ((((-μ + 1 / 2 : ℝ) : ℂ)) / 2) = ((1 / 4 - μ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hq_cast, hp_cast, Complex.ofReal_cpow hq_pos.le]
  have hc_ne : ∀ k : ℕ, ((μ + 1 / 2 : ℝ) : ℂ) ≠ -(k : ℂ) := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    linarith
  have hnorm : ‖((1 - (x : ℂ)) / 2)‖ < 1 := by
    have heq : (1 - (x : ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [heq, Complex.norm_real]
    exact half_sub_norm_lt_one_of_Ioo hx
  have hreg :
      Complex.regularizedGaussHGFunCut (((ν - 1 / 2 : ℝ) : ℂ) + 1)
          (-((ν - 1 / 2 : ℝ) : ℂ)) (1 - ((-μ + 1 / 2 : ℝ) : ℂ)) ((1 - (x : ℂ)) / 2) =
        ((ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 - x) / 2) /
          Real.Gamma (μ + 1 / 2) : ℝ) : ℂ) := by
    have ha : ((ν - 1 / 2 : ℝ) : ℂ) + 1 = ((1 / 2 + ν : ℝ) : ℂ) := by push_cast; ring
    have hb : -((ν - 1 / 2 : ℝ) : ℂ) = ((1 / 2 - ν : ℝ) : ℂ) := by push_cast; ring
    have hc : 1 - ((-μ + 1 / 2 : ℝ) : ℂ) = ((μ + 1 / 2 : ℝ) : ℂ) := by push_cast; ring
    have hw : (1 - (x : ℂ)) / 2 = (((1 - x) / 2 : ℝ) : ℂ) := by push_cast; rfl
    have h_abs : |(1 - x) / 2| < 1 := by
      simpa only [Real.norm_eq_abs] using half_sub_norm_lt_one_of_Ioo hx
    rw [ha, hb, hc, ← Complex.ordinaryHypergeometricCut_div_Gamma_eq _ _ hc_ne,
      Complex.ordinaryHypergeometricCut_eq_ordinaryHypergeometric _ _ hc_ne hnorm, hw,
      ← ordinaryHypergeometric_ofReal (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) h_abs,
      Complex.Gamma_ofReal, Complex.ofReal_div]
  rw [hcpow, hreg, ← Complex.ofReal_mul, Complex.ofReal_re, mul_div_assoc]

/-- Relation between `lommelKernel μ ν t` and the Ferrers function ratio
`Real.ferrersP (ν - 1/2) (-μ + 1/2) t / Real.ferrersP (ν - 1/2) (-μ + 1/2) 0` on `(-1, 1)`
(`Lommel.tex:309`). -/
theorem lommelKernel_eq_ferrersP_div {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    lommelKernel μ ν t =
      (1 / (1 - t ^ 2) ^ (1 / 4 - μ / 2)) *
        (Real.ferrersP (ν - 1 / 2) (-μ + 1 / 2) t /
          Real.ferrersP (ν - 1 / 2) (-μ + 1 / 2) 0) := by
  have hPt := real_ferrersP_eq_of_mem_Ioo hμ ν ht
  have hP0 := real_ferrersP_eq_of_mem_Ioo hμ ν (x := 0) ⟨by norm_num, zero_lt_one⟩
  simp only [add_zero, sub_zero, div_one, Real.one_rpow, one_mul] at hP0
  have hG_ne : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hD_ne :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
    (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible hμ ν).mpr hadm
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1mt : 0 < 1 - t := by linarith [ht.2]
  have h1t2 : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
  have hpow_simp :
      (1 / (1 - t ^ 2) ^ (1 / 4 - μ / 2)) * ((1 + t) / (1 - t)) ^ (1 / 4 - μ / 2) =
        (1 - t) ^ (μ - 1 / 2) := by
    rw [h1t2, Real.mul_rpow h1pt.le h1mt.le, Real.div_rpow h1pt.le h1mt.le]
    have hpow_pt : (1 + t) ^ (1 / 4 - μ / 2) ≠ 0 := (Real.rpow_pos_of_pos h1pt _).ne'
    have hpow_mt : (1 - t) ^ (1 / 4 - μ / 2) ≠ 0 := (Real.rpow_pos_of_pos h1mt _).ne'
    have hadd : (1 - t) ^ (1 / 4 - μ / 2) * (1 - t) ^ (1 / 4 - μ / 2) =
        (1 - t) ^ (1 / 2 - μ) := by
      rw [← Real.rpow_add h1mt]; ring_nf
    have hneg : ((1 - t) ^ (1 / 2 - μ))⁻¹ = (1 - t) ^ (μ - 1 / 2) := by
      rw [← Real.rpow_neg h1mt.le]; ring_nf
    calc (1 / ((1 + t) ^ (1 / 4 - μ / 2) * (1 - t) ^ (1 / 4 - μ / 2))) *
          ((1 + t) ^ (1 / 4 - μ / 2) / (1 - t) ^ (1 / 4 - μ / 2))
        = ((1 - t) ^ (1 / 4 - μ / 2) * (1 - t) ^ (1 / 4 - μ / 2))⁻¹ := by
          field_simp [hpow_pt, hpow_mt]
      _ = (1 - t) ^ (μ - 1 / 2) := by rw [hadd, hneg]
  set G := Real.Gamma (μ + 1 / 2)
  have hdiv : ∀ x y : ℝ, (x / G) / (y / G) = x / y := fun x y ↦ by field_simp [hG_ne]
  rw [lommelKernel_def, hPt, hP0, hdiv, ← mul_div_assoc, ← mul_assoc, hpow_simp, mul_div_assoc]

/-- Ferrers integral representation (`Lommel.tex:309`) on `Complex.slitPlane`:
`s_{μ,ν}(z) = z ^ μ * ∫ t in 0..1, sin(zt) / (1 - t^2)^(1/4 - μ/2) * P(...) / P(...)`. -/
theorem lommelS_eq_integral_ferrersP {μ : ℝ} (hμ : -1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    lommelS μ ν z =
      z ^ (μ : ℂ) * ∫ t in (0 : ℝ)..1,
        (Complex.sin (z * (t : ℂ)) / (((1 - t ^ 2) ^ (1 / 4 - μ / 2) : ℝ) : ℂ)) *
          ((Real.ferrersP (ν - 1 / 2) (-μ + 1 / 2) t /
            Real.ferrersP (ν - 1 / 2) (-μ + 1 / 2) 0 : ℝ) : ℂ) := by
  rw [lommelS_eq_integral_sin hμ hadm hz]
  congr 1
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
  rw [lommelKernel_eq_ferrersP_div hμ hadm ht']
  push_cast
  ring

/-! ### 5. Auxiliary Function `c_{μ,ν}` and Cosine Integral Representation (`Lommel.tex:432-454`) -/

/-- Auxiliary cosine integral function `c_{μ,ν}(z)` (`Lommel.tex:437`):
`z ^ (μ + 1) * a_{μ+1,ν} * ∫ t in 0..1, cos (z * t) * f_{μ,ν}(t) dt`. -/
def lommelC (μ ν : ℝ) (z : ℂ) : ℂ :=
  z ^ ((μ : ℂ) + 1) * (lommelAConst (μ + 1) ν : ℂ) *
    ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ)

/-- Definitional unfolding of `lommelC`. -/
theorem lommelC_def (μ ν : ℝ) (z : ℂ) :
    lommelC μ ν z =
      z ^ ((μ : ℂ) + 1) * (lommelAConst (μ + 1) ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) := by
  rfl

private lemma hasDerivAt_const_mul_ofReal (z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t :=
  ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z).congr_deriv (by simp)

private lemma hasDerivAt_ofReal_lommelKernel_neg_a_mul {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ (lommelKernel μ ν s : ℂ))
      ((-lommelAConst μ ν * lommelKernel (μ - 1) ν t : ℝ) : ℂ) t :=
  (hasDerivAt_lommelKernel_eq_neg_a_mul hμ hadm hadm1 ⟨by linarith [ht.1], ht.2⟩).ofReal_comp

private lemma lommelSReduced_mul_sq_eq_sub_cos {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν) (z : ℂ) :
    z ^ 2 * lommelSReduced μ ν z =
      1 - (lommelAConst μ ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) := by
  have hμ_gt : -1 / 2 < μ := by linarith
  have hμ1_gt : -1 / 2 < μ - 1 := by linarith
  let G : ℝ → ℂ := fun t ↦ -Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt G
        (z * Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) +
          (lommelAConst μ ν : ℂ) * Complex.cos (z * (t : ℂ)) *
            (lommelKernel (μ - 1) ν t : ℂ)) t := by
    intro t ht
    have hc : HasDerivAt (fun s : ℝ ↦ -Complex.cos (z * (s : ℂ)))
        (z * Complex.sin (z * (t : ℂ))) t := by
      have h := ((Complex.hasDerivAt_cos (z * (t : ℂ))).scomp t
        (hasDerivAt_const_mul_ofReal z t)).neg
      exact h.congr_deriv (by simp [smul_eq_mul])
    refine (hc.mul (hasDerivAt_ofReal_lommelKernel_neg_a_mul hμ hadm hadm1 ht)).congr_deriv ?_
    push_cast; ring
  have hint_sin := intervalIntegrable_complex_mul_lommelKernel hμ_gt ν
    (k := fun t : ℝ ↦ z * Complex.sin (z * (t : ℂ))) (by fun_prop)
  have hint_cos := intervalIntegrable_complex_mul_lommelKernel hμ1_gt ν
    (k := fun t : ℝ ↦ (lommelAConst μ ν : ℂ) * Complex.cos (z * (t : ℂ))) (by fun_prop)
  have h0_cont : ContinuousAt (lommelKernel μ ν) 0 :=
    (continuousOn_lommelKernel_Ioo μ ν).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, zero_lt_one⟩)
  have h0_den :
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 :=
    (ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible hμ_gt ν).mpr hadm
  have ha : Tendsto G (𝓝[>] 0) (𝓝 (-1)) := by
    have h1 : Tendsto (fun t : ℝ ↦ -Complex.cos (z * (t : ℂ))) (𝓝[>] 0) (𝓝 (-1)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -Complex.cos (z * (t : ℂ))) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) (𝓝[>] 0) (𝓝 1) := by
      have h' := (Complex.continuous_ofReal.continuousAt.comp h0_cont).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [Function.comp_def, lommelKernel_zero h0_den] using h'
    simpa [G] using h1.mul h2
  have hb : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -Complex.cos (z * (t : ℂ))) (𝓝[<] 1)
        (𝓝 (-Complex.cos z)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ -Complex.cos (z * (t : ℂ))) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_lommelKernel_one_left_zero hμ ν)
    simpa [G] using h1.mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (hint_sin.add hint_cos) ha hb
  have hi1 : ∫ t in (0 : ℝ)..1, z * Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) =
      z * (z * lommelSReduced μ ν z) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul,
      ← lommelSReduced_mul_eq_integral_sin hμ_gt hadm z]
  have hi2 : ∫ t in (0 : ℝ)..1,
      (lommelAConst μ ν : ℂ) * Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) =
      (lommelAConst μ ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_add hint_sin hint_cos, hi1, hi2] at hftc
  linear_combination hftc

/-- Integration-by-parts cosine identity (`Lommel.tex:433`) for `1 / 2 < μ` on
`Complex.slitPlane`:
`s_{μ,ν}(z) = z ^ μ * (1 / z - a_{μ,ν} / z * ∫ t in 0..1, cos (z * t) * f_{μ-1,ν}(t) dt)`. -/
theorem lommelS_eq_ibp_cos {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    lommelS μ ν z =
      z ^ (μ : ℂ) * (1 / z - (lommelAConst μ ν : ℂ) / z *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ)) := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hsq := lommelSReduced_mul_sq_eq_sub_cos hμ hadm hadm1 z
  rw [lommelS_eq_cpow_mul μ ν hz_ne]
  congr 1
  apply mul_left_cancel₀ hz_ne
  calc z * (z * lommelSReduced μ ν z) = z ^ 2 * lommelSReduced μ ν z := by ring
    _ = 1 - (lommelAConst μ ν : ℂ) *
          ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) := hsq
    _ = z * (1 / z - (lommelAConst μ ν : ℂ) / z *
          ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ)) := by
        field_simp [hz_ne]

/-- Relation (`Lommel.tex:441`) for `1 / 2 < μ`:
`c_{μ,ν}(z) = (μ ^ 2 - ν ^ 2) * z * s_{μ-1,ν}(z)` on `Complex.slitPlane`. -/
theorem lommelC_eq_mul_lommelS {μ : ℝ} (hμ : 1 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ - 1) ν)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    lommelC μ ν z = ((μ : ℂ) ^ 2 - (ν : ℂ) ^ 2) * z * lommelS (μ - 1) ν z := by
  have hz_ne : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hμ_gt : -1 / 2 < μ := by linarith
  have hμ1_gt : -1 / 2 < μ - 1 := by linarith
  let H : ℝ → ℂ := fun t ↦ Complex.sin (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ)
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt H
        (z * Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) -
          (lommelAConst μ ν : ℂ) * Complex.sin (z * (t : ℂ)) *
            (lommelKernel (μ - 1) ν t : ℂ)) t := by
    intro t ht
    have hs : HasDerivAt (fun s : ℝ ↦ Complex.sin (z * (s : ℂ)))
        (z * Complex.cos (z * (t : ℂ))) t := by
      have h := (Complex.hasDerivAt_sin (z * (t : ℂ))).scomp t (hasDerivAt_const_mul_ofReal z t)
      exact h.congr_deriv (by simp [smul_eq_mul])
    refine (hs.mul (hasDerivAt_ofReal_lommelKernel_neg_a_mul hμ hadm hadm1 ht)).congr_deriv ?_
    push_cast; ring
  have hint_cos := intervalIntegrable_complex_mul_lommelKernel hμ_gt ν
    (k := fun t : ℝ ↦ z * Complex.cos (z * (t : ℂ))) (by fun_prop)
  have hint_sin := intervalIntegrable_complex_mul_lommelKernel hμ1_gt ν
    (k := fun t : ℝ ↦ (lommelAConst μ ν : ℂ) * Complex.sin (z * (t : ℂ))) (by fun_prop)
  have h0_cont : ContinuousAt (lommelKernel μ ν) 0 :=
    (continuousOn_lommelKernel_Ioo μ ν).continuousAt
      (isOpen_Ioo.mem_nhds ⟨by norm_num, zero_lt_one⟩)
  have ha : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Complex.sin (z * (t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Complex.sin (z * (t : ℂ))) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) (𝓝[>] 0)
        (𝓝 (lommelKernel μ ν 0 : ℂ)) :=
      (Complex.continuous_ofReal.continuousAt.comp h0_cont).tendsto.mono_left nhdsWithin_le_nhds
    simpa [H] using h1.mul h2
  have hb : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Complex.sin (z * (t : ℂ))) (𝓝[<] 1) (𝓝 (Complex.sin z)) := by
      have hc : ContinuousAt (fun t : ℝ ↦ Complex.sin (z * (t : ℂ))) 1 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ ↦ (lommelKernel μ ν t : ℂ)) (𝓝[<] 1) (𝓝 0) := by
      simpa [Function.comp_def] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (tendsto_lommelKernel_one_left_zero hμ ν)
    simpa [H] using h1.mul h2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (hint_cos.sub hint_sin) ha hb
  have hi1 : ∫ t in (0 : ℝ)..1, z * Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) =
      z * ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  have hi2 : ∫ t in (0 : ℝ)..1,
      (lommelAConst μ ν : ℂ) * Complex.sin (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) =
      (lommelAConst μ ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) := by
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_sub hint_cos hint_sin, hi1, hi2, sub_self] at hftc
  have hibp : z * ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ) =
      (lommelAConst μ ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) :=
    sub_eq_zero.mp hftc
  have hadm_rw := hadm
  have hadm1_rw := hadm1
  rw [lommelAdmissible_iff] at hadm_rw hadm1_rw
  have h1 : ∀ n : ℕ, μ + ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm1_rw.1 n (by push_cast at hn ⊢; linarith)
  have h2 : ∀ n : ℕ, μ - ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm1_rw.2 n (by push_cast at hn ⊢; linarith)
  have h3 : ∀ n : ℕ, μ + 1 + ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm_rw.1 n (by push_cast at hn ⊢; linarith)
  have h4 : ∀ n : ℕ, μ + 1 - ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm_rw.2 n (by push_cast at hn ⊢; linarith)
  have hprod_c : (lommelAConst (μ + 1) ν : ℂ) * (lommelAConst μ ν : ℂ) =
      (μ : ℂ) ^ 2 - (ν : ℂ) ^ 2 := by
    exact_mod_cast (mul_comm (lommelAConst (μ + 1) ν) (lommelAConst μ ν)).trans
      (lommelAConst_mul_add_one h1 h2 h3 h4)
  have hcpow : z ^ ((μ : ℂ) + 1) = z ^ (μ : ℂ) * z := by
    rw [Complex.cpow_add _ _ hz_ne, Complex.cpow_one]
  have hcpow1 : z ^ (μ : ℂ) = z * z ^ (((μ - 1 : ℝ) : ℂ)) := by
    have heq : (μ : ℂ) = 1 + ((μ - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq, Complex.cpow_add _ _ hz_ne, Complex.cpow_one]
  rw [lommelC_def, hcpow, lommelS_eq_integral_sin hμ1_gt hadm1 hz]
  calc z ^ (μ : ℂ) * z * (lommelAConst (μ + 1) ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ)
      = z ^ (μ : ℂ) * (lommelAConst (μ + 1) ν : ℂ) *
          (z * ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel μ ν t : ℂ)) := by ring
    _ = z ^ (μ : ℂ) * (lommelAConst (μ + 1) ν : ℂ) * ((lommelAConst μ ν : ℂ) *
          ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ)) := by
        rw [hibp]
    _ = ((lommelAConst (μ + 1) ν : ℂ) * (lommelAConst μ ν : ℂ)) * z * z ^ (((μ - 1 : ℝ) : ℂ)) *
          ∫ t in (0 : ℝ)..1, Complex.sin (z * (t : ℂ)) * (lommelKernel (μ - 1) ν t : ℂ) := by
        rw [hcpow1]; ring
    _ = _ := by rw [hprod_c]; ring

private lemma lommelAConst_add_one_mul_add_two {μ ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) :
    lommelAConst (μ + 1) ν * lommelAConst (μ + 2) ν = (μ + 1) ^ 2 - ν ^ 2 := by
  rw [lommelAdmissible_iff] at hadm hadm1
  have h1 : ∀ n : ℕ, (μ + 1) + ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm.1 n (by push_cast at hn ⊢; linarith)
  have h2 : ∀ n : ℕ, (μ + 1) - ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm.2 n (by push_cast at hn ⊢; linarith)
  have h3 : ∀ n : ℕ, (μ + 1) + 1 + ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm1.1 n (by push_cast at hn ⊢; linarith)
  have h4 : ∀ n : ℕ, (μ + 1) + 1 - ν ≠ -((2 * n : ℕ) : ℝ) := fun n hn ↦
    hadm1.2 n (by push_cast at hn ⊢; linarith)
  simpa [show μ + 1 + 1 = μ + 2 by ring] using lommelAConst_mul_add_one h1 h2 h3 h4

private lemma lommelSSeriesTerm_eq_integral_even_moment {μ : ℝ} (hμ : -3 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) (n : ℕ) :
    lommelSSeriesTerm μ ν n =
      ((lommelAConst (μ + 1) ν)⁻¹ : ℂ) * ((-1 : ℂ) ^ n / (((2 * n)! : ℕ) : ℂ) *
        ((∫ t in (0 : ℝ)..1, t ^ (2 * n) * lommelKernel (μ + 1) ν t : ℝ) : ℂ)) := by
  have hμ1 : -1 / 2 < μ + 1 := by linarith
  have hadm2 : LommelAdmissible (μ + 2) ν := hadm.add_two
  have hsq : ∀ k : ℕ, (μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2 ≠ 0 :=
    hadm.add_odd_sq_sub_sq_ne_zero
  have ha1_ne : lommelAConst (μ + 1) ν ≠ 0 := lommelAConst_add_one_ne_zero hadm hadm1
  have hreal :
      (-1 : ℝ) ^ n / ∏ k ∈ Finset.range (n + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2) =
        (lommelAConst (μ + 1) ν)⁻¹ * ((-1 : ℝ) ^ n / ((2 * n)! : ℝ) *
          (∫ t in (0 : ℝ)..1, t ^ (2 * n) * lommelKernel (μ + 1) ν t)) := by
    induction n with
    | zero =>
      simp only [pow_zero, zero_add, Finset.range_one, Finset.prod_singleton, mul_zero,
        Nat.cast_one, Nat.factorial_zero, div_one, one_mul]
      have hint := integral_lommelKernel_eq_inv_a hμ1 hadm1
        (by simpa [show μ + 1 + 1 = μ + 2 by ring] using hadm2)
      rw [show μ + 1 + 1 = μ + 2 by ring] at hint
      have hmul := lommelAConst_add_one_mul_add_two hadm hadm1
      rw [hint, ← mul_inv, hmul, one_div]
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ (-1 : ℝ) m]
      have hstep := lommelKernel_moment_step hμ1 hadm1 (2 * m + 1)
      have hsucc : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      have hpred : 2 * m + 1 - 1 = 2 * m := by omega
      simp only [show 2 * m + 1 ≠ 0 by omega, ↓reduceIte, hpred] at hstep
      have hden : (μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2 ≠ 0 := hsq (m + 1)
      have hden' : (μ + 1 + ((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2 ≠ 0 := by
        convert hden using 3; push_cast; ring
      have hI :
          ∫ t in (0 : ℝ)..1, t ^ (2 * (m + 1)) * lommelKernel (μ + 1) ν t =
            ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) + 1) /
              ((μ + 1 + ((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) *
              ∫ t in (0 : ℝ)..1, t ^ (2 * m) * lommelKernel (μ + 1) ν t := by
        rw [hsucc, div_mul_eq_mul_div, eq_div_iff hden']
        push_cast at hstep ⊢
        linarith
      have hfac : ((2 * (m + 1))! : ℝ) =
          ((2 * m + 1 : ℕ) + 1) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m)! : ℝ) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      have hprod_ne : ∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsq k
      have hm1_ne : (((2 * m + 1 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hm2_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm_fac : ((2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
      rw [hI, hfac]
      calc (-1 : ℝ) ^ m * (-1) /
            ((∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2)) *
              ((μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2))
          = ((-1 : ℝ) ^ m / ∏ k ∈ Finset.range (m + 1), ((μ + (2 * k + 1 : ℕ)) ^ 2 - ν ^ 2)) *
              ((-1 : ℝ) / ((μ + 1 + ((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2)) := by
            have heq : ((μ + (2 * (m + 1) + 1 : ℕ)) ^ 2 - ν ^ 2) =
                ((μ + 1 + ((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2) := by push_cast; ring
            rw [heq]; field_simp [hprod_ne, hden']
        _ = ((lommelAConst (μ + 1) ν)⁻¹ * ((-1 : ℝ) ^ m / ((2 * m)! : ℝ) *
              (∫ t in (0 : ℝ)..1, t ^ (2 * m) * lommelKernel (μ + 1) ν t))) *
              ((-1 : ℝ) / ((μ + 1 + ((2 * m + 1 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2)) := by rw [ih]
        _ = _ := by field_simp [ha1_ne, hden', hm1_ne, hm2_ne, hm_fac]
  have hcast := congrArg Complex.ofReal hreal
  rw [lommelSSeriesTerm_def]
  simpa [Complex.ofReal_prod] using hcast

/-- Reduced cosine integral representation (`Lommel.tex:451`) for all `z : ℂ` and `-3 / 2 < μ`:
`lommelSReduced μ ν z = (lommelAConst (μ + 1) ν)⁻¹ * ∫ t in 0..1, cos (z * t) * f_{μ+1,ν}(t)`. -/
theorem lommelSReduced_eq_inv_a_integral_cos {μ : ℝ} (hμ : -3 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) (z : ℂ) :
    lommelSReduced μ ν z =
      ((lommelAConst (μ + 1) ν)⁻¹ : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ) := by
  have hμ1 : -1 / 2 < μ + 1 := by linarith
  let psi : ℕ → ℝ → ℂ := fun n t ↦
    (-1 : ℂ) ^ n * (z * (t : ℂ)) ^ (2 * n) / (((2 * n)! : ℕ) : ℂ)
  have hsum_int := hasSum_integral_mul_lommelKernel hμ1 ν (psi := psi)
    (h := fun t ↦ Complex.cos (z * (t : ℂ)))
    (a := fun n ↦ ‖z‖ ^ (2 * n) / ((2 * n)! : ℝ))
    (fun _ ↦ by fun_prop)
    (fun t ↦ Complex.hasSum_cos (z * (t : ℂ)))
    (fun n t ht ↦ by
      dsimp [psi]
      rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have ht_le : |t| ^ (2 * n) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (by rw [abs_of_pos ht.1]; exact ht.2)
      rw [mul_pow]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) ht_le) (by positivity))
    ((Real.summable_pow_div_factorial ‖z‖).comp_injective fun _ _ h ↦ by omega)
  have hmul := hsum_int.mul_left ((lommelAConst (μ + 1) ν)⁻¹ : ℂ)
  refine (hasSum_lommelSReduced hadm z).unique (hmul.congr_fun fun n ↦ ?_)
  have hcongr :
      (fun t : ℝ ↦ psi n t * (lommelKernel (μ + 1) ν t : ℂ)) =
        fun t : ℝ ↦ (((-1 : ℂ) ^ n / (((2 * n)! : ℕ) : ℂ) * z ^ (2 * n)) *
          ((t ^ (2 * n) * lommelKernel (μ + 1) ν t : ℝ) : ℂ)) := by
    ext t; dsimp [psi]; rw [mul_pow]; push_cast; ring
  rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    lommelSSeriesTerm_eq_integral_even_moment hμ hadm hadm1 n]
  ring

/-- Reduced cosine integral representation (`Lommel.tex:451`) in terms of `a_{μ+2,ν}` for all
`z : ℂ` and `-3 / 2 < μ`. -/
theorem lommelSReduced_eq_integral_cos {μ : ℝ} (hμ : -3 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) (z : ℂ) :
    lommelSReduced μ ν z =
      ((lommelAConst (μ + 2) ν / ((μ + 1) ^ 2 - ν ^ 2) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ) := by
  rw [lommelSReduced_eq_inv_a_integral_cos hμ hadm hadm1 z]
  congr 1
  have ha1_ne : lommelAConst (μ + 1) ν ≠ 0 := lommelAConst_add_one_ne_zero hadm hadm1
  have hmul := lommelAConst_add_one_mul_add_two hadm hadm1
  have heq : (lommelAConst (μ + 1) ν)⁻¹ = lommelAConst (μ + 2) ν / ((μ + 1) ^ 2 - ν ^ 2) := by
    rw [eq_div_iff hadm.one_add_sq_sub_sq_ne_zero, ← hmul, inv_mul_cancel_left₀ ha1_ne]
  exact_mod_cast heq

/-- Proposition 1 / Eq. (intrcos) (`Lommel.tex:448-454`) in `1 / a_{μ+1,ν}` form for
`-3 / 2 < μ`:
`s_{μ,ν}(z) = z ^ (μ + 1) / a_{μ+1,ν} * ∫ t in 0..1, cos (z * t) * f_{μ+1,ν}(t) dt`. -/
theorem lommelS_eq_inv_a_integral_cos {μ : ℝ} (hμ : -3 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) (z : ℂ) :
    lommelS μ ν z =
      z ^ ((μ : ℂ) + 1) / (lommelAConst (μ + 1) ν : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ) := by
  rw [lommelS_def, lommelSReduced_eq_inv_a_integral_cos hμ hadm hadm1 z, div_eq_mul_inv, mul_assoc]

/-- Proposition 1 / Eq. (intrcos) (`Lommel.tex:448-454`) in `a_{μ+2,ν}` form for
`-3 / 2 < μ`:
`s_{μ,ν}(z) = z ^ (μ + 1) * (a_{μ+2,ν} / ((μ+1)^2 - ν^2)) * ∫ t in 0..1, cos(zt) * f_{μ+1,ν}(t)`. -/
theorem lommelS_eq_integral_cos {μ : ℝ} (hμ : -3 / 2 < μ) {ν : ℝ}
    (hadm : LommelAdmissible μ ν) (hadm1 : LommelAdmissible (μ + 1) ν) (z : ℂ) :
    lommelS μ ν z =
      z ^ ((μ : ℂ) + 1) * ((lommelAConst (μ + 2) ν / ((μ + 1) ^ 2 - ν ^ 2) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1, Complex.cos (z * (t : ℂ)) * (lommelKernel (μ + 1) ν t : ℂ) := by
  rw [lommelS_def, lommelSReduced_eq_integral_cos hμ hadm hadm1 z, mul_assoc]

end Papers.arxiv_2312_00426

end
