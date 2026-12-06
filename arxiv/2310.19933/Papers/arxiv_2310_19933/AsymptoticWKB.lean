/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lorenzi, Fiona R. Macfarlane, Kevin
   J. Painter, "Derivation and travelling wave analysis of phenotype-structured haptotaxis
   models of cancer invasion", arXiv:2310.19933, https://arxiv.org/abs/2310.19933, DOI:
   https://doi.org/10.1017/S0956792524000056. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Papers.arxiv_2310_19933.ModelAssumptions

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Real-Phase WKB Asymptotic Analysis and Dominant-Phenotype Transport Equation

Formalizes the real-phase WKB asymptotic reduction as `ε → 0⁺` of the rescaled phenotype-structured
haptotaxis PIDE–ODE system from T. Lorenzi, F. R. Macfarlane, and K. J. Painter, *Derivation and
travelling wave analysis of phenotype-structured haptotaxis models of cancer invasion*
(`arXiv:2310.19933v2`), under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2310_19933`)

* Real-phase WKB ansatz & Hamilton–Jacobi PDEs: `wkbAnsatz`,
  `deriv_wkbAnsatz_time`, `deriv_wkbAnsatz_space`, `deriv2_wkbAnsatz_pheno`, `IsViscousWkbHJAt`,
  `rescaledPide_wkbAnsatz_iff_isViscousWkbHJAt`, `IsLeadingOrderHJSolution`,
  `tendsto_viscousWkbHJ_to_leadingOrderHJ`.
* Maximum constraint & first-order optimality:
  `wkb_max_eq_zero_of_tendsto_pos`, `strict_neg_off_max_of_strictConcaveOn`,
  `hasDerivAt_pheno_zero_at_yBar`, `deriv_pheno_eq_zero_at_yBar`, `deriv_space_eq_zero_at_yBar`,
  `deriv_time_eq_zero_at_yBar`.
* Density–phenotype relation & bijection: `growthRate_eq_zero_at_yBar`,
  `density_eq_rhoMax_mul_shape_at_yBar`, `bijOn_rhoMax_mul_shape`, `bijOn_rhoMax_mul_shape_Ico`.
* Weak Dirac concentration & leading-order MDE/ECM: `wkbFiniteMeasure`,
  `tendsto_wkb_intervalIntegral`, `tendsto_wkb_finiteMeasure_dirac`,
  `exists_wkb_dirac_concentration_witness`, `leadingOrderMde`, `leadingOrderEcm`,
  `support_leadingOrderMde`, `tendsto_rescaledMde_to_leadingOrderMde`,
  `rescaledEcm_eq_exp_integral`, `tendsto_integral_div_eps_zero_of_exp_bound`,
  `tendsto_rescaledEcm_to_leadingOrderEcm`, `exists_pos_offSupport_rescaledEcm_witness`.
* Dominant-phenotype transport & errata counterexamples: `leadingOrderHJ_y_deriv_at_yBar`,
  `mixed_deriv_time_pheno_at_yBar`,
  `mixed_deriv_space_pheno_at_yBar`, `dominantPhenotype_transport_eq`,
  `isPhenotypeGrowthShape_one_sub`, `leadingOrderHJ_y_deriv_unscaled_counterexample`,
  `dominantPhenotype_transport_unscaled_counterexample`, `strictConcaveOn_deriv2_eq_zero_example`.

## Formalization Notes

In `arXiv:2310.19933v2` (Section 4.2, lines 392 and 405), differentiating
`R(y, ρ) = α (r(y) - ρ / ρ_max)` in Eq. (4.9) and Eq. (4.10) omits the
proliferation factor `α` when `α ≠ 1`; see `leadingOrderHJ_y_deriv_unscaled_counterexample`,
`dominantPhenotype_transport_unscaled_counterexample`, and `strictConcaveOn_deriv2_eq_zero_example`.
-/

public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Topology
open scoped ENNReal Interval NNReal

namespace Papers.arxiv_2310_19933

/-! ### 1. Real-Phase WKB Ansatz and Viscous Hamilton–Jacobi Equivalence -/

/-- Real-phase WKB exponential ansatz `n_ε(t, x, y) = exp(u(t, x, y) / ε)`. -/
def wkbAnsatz (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  Real.exp (u t x y / ε)

/-- Definitional unfolding of `wkbAnsatz`. -/
theorem wkbAnsatz_def (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) :
    wkbAnsatz ε u = fun t x y ↦ Real.exp (u t x y / ε) := by rfl

/-- Pointwise evaluation formula for `wkbAnsatz`. -/
@[simp, grind =]
theorem wkbAnsatz_apply (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    wkbAnsatz ε u t x y = Real.exp (u t x y / ε) := by rfl

/-- Strict positivity of the real-phase WKB ansatz everywhere. -/
theorem wkbAnsatz_pos (ε : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    0 < wkbAnsatz ε u t x y := by
  rw [wkbAnsatz_apply]; exact Real.exp_pos _

/-- Time derivative identity for the real-phase WKB ansatz. -/
theorem deriv_wkbAnsatz_time {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hu : DifferentiableAt ℝ (fun s ↦ u s x y) t) :
    deriv (fun s ↦ wkbAnsatz ε u s x y) t =
      (deriv (fun s ↦ u s x y) t / ε) * wkbAnsatz ε u t x y := by
  rw [wkbAnsatz_def, ((hu.hasDerivAt.div_const ε).exp).deriv, mul_comm]

/-- Spatial derivative identity for the real-phase WKB ansatz. -/
theorem deriv_wkbAnsatz_space {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hu : DifferentiableAt ℝ (fun z ↦ u t z y) x) :
    deriv (fun z ↦ wkbAnsatz ε u t z y) x =
      (deriv (fun z ↦ u t z y) x / ε) * wkbAnsatz ε u t x y := by
  rw [wkbAnsatz_def, ((hu.hasDerivAt.div_const ε).exp).deriv, mul_comm]

private theorem contDiffAt_two_deriv_props {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z) ∧ DifferentiableAt ℝ (deriv f) x := by
  have hnhds : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq : deriv f =ᶠ[𝓝 x] fun z ↦ fderiv ℝ f z 1 :=
    hnhds.mono fun _ hz ↦ hz.hasFDerivAt.hasDerivAt.deriv
  exact ⟨hnhds, ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x
    hdf).congr_of_eventuallyEq heq⟩

/-- Second phenotype derivative identity for the real-phase WKB ansatz. -/
theorem deriv2_wkbAnsatz_pheno {ε : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ}
    (hu : ContDiffAt ℝ 2 (u t x) y) :
    deriv (deriv (wkbAnsatz ε u t x)) y =
      ((1 / ε ^ 2) * deriv (u t x) y ^ 2 + (1 / ε) * deriv (deriv (u t x)) y) *
        wkbAnsatz ε u t x y := by
  obtain ⟨hu_nhds, huyy⟩ := contDiffAt_two_deriv_props hu
  have heq : deriv (wkbAnsatz ε u t x) =ᶠ[𝓝 y]
      fun v ↦ (deriv (u t x) v / ε) * Real.exp (u t x v / ε) := by
    filter_upwards [hu_nhds] with v hv
    rw [wkbAnsatz_def, ((hv.hasDerivAt.div_const ε).exp).deriv, mul_comm]
  rw [Filter.EventuallyEq.deriv_eq heq, wkbAnsatz_apply]
  have hd : HasDerivAt (fun v ↦ (deriv (u t x) v / ε) * Real.exp (u t x v / ε)) _ y :=
    (huyy.hasDerivAt.div_const ε).mul ((hu_nhds.self_of_nhds.hasDerivAt.div_const ε).exp)
  rw [hd.deriv]; ring

/-- Pointwise `ε`-viscous Hamilton–Jacobi PDE satisfied by the WKB phase `uε` at `(t, x, y)`. -/
def IsViscousWkbHJAt (ε : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρε Eε : ℝ → ℝ → ℝ)
    (uε : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) : Prop :=
  DifferentiableAt ℝ (fun s ↦ uε s x y) t ∧ DifferentiableAt ℝ (Eε t) x ∧
    DifferentiableAt ℝ (deriv (Eε t)) x ∧ DifferentiableAt ℝ (fun z ↦ uε t z y) x ∧
    DifferentiableAt ℝ (deriv (fun z ↦ uε t z y)) x ∧ DifferentiableAt ℝ (uε t x) y ∧
    DifferentiableAt ℝ (deriv (uε t x)) y ∧
    deriv (fun s ↦ uε s x y) t + μ y * deriv (Eε t) x * deriv (fun z ↦ uε t z y) x =
      R y (ρε t x) + deriv (fun z ↦ uε t z y) x ^ 2 + deriv (uε t x) y ^ 2 +
        ε * (deriv (deriv (fun z ↦ uε t z y)) x - μ y * deriv (deriv (Eε t)) x +
          deriv (deriv (uε t x)) y)

/-- Definitional unfolding of `IsViscousWkbHJAt`. -/
theorem isViscousWkbHJAt_def (ε : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρε Eε : ℝ → ℝ → ℝ)
    (uε : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    IsViscousWkbHJAt ε μ R ρε Eε uε t x y ↔
      DifferentiableAt ℝ (fun s ↦ uε s x y) t ∧ DifferentiableAt ℝ (Eε t) x ∧
        DifferentiableAt ℝ (deriv (Eε t)) x ∧ DifferentiableAt ℝ (fun z ↦ uε t z y) x ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uε t z y)) x ∧ DifferentiableAt ℝ (uε t x) y ∧
        DifferentiableAt ℝ (deriv (uε t x)) y ∧
        deriv (fun s ↦ uε s x y) t + μ y * deriv (Eε t) x * deriv (fun z ↦ uε t z y) x =
          R y (ρε t x) + deriv (fun z ↦ uε t z y) x ^ 2 + deriv (uε t x) y ^ 2 +
            ε * (deriv (deriv (fun z ↦ uε t z y)) x - μ y * deriv (deriv (Eε t)) x +
              deriv (deriv (uε t x)) y) := by rfl

/-- Characterization of `IsViscousWkbHJAt` for simplification and grinding. -/
@[simp, grind =]
theorem isViscousWkbHJAt_iff (ε : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρε Eε : ℝ → ℝ → ℝ)
    (uε : ℝ → ℝ → ℝ → ℝ) (t x y : ℝ) :
    IsViscousWkbHJAt ε μ R ρε Eε uε t x y ↔
      DifferentiableAt ℝ (fun s ↦ uε s x y) t ∧ DifferentiableAt ℝ (Eε t) x ∧
        DifferentiableAt ℝ (deriv (Eε t)) x ∧ DifferentiableAt ℝ (fun z ↦ uε t z y) x ∧
        DifferentiableAt ℝ (deriv (fun z ↦ uε t z y)) x ∧ DifferentiableAt ℝ (uε t x) y ∧
        DifferentiableAt ℝ (deriv (uε t x)) y ∧
        deriv (fun s ↦ uε s x y) t + μ y * deriv (Eε t) x * deriv (fun z ↦ uε t z y) x =
          R y (ρε t x) + deriv (fun z ↦ uε t z y) x ^ 2 + deriv (uε t x) y ^ 2 +
            ε * (deriv (deriv (fun z ↦ uε t z y)) x - μ y * deriv (deriv (Eε t)) x +
              deriv (deriv (uε t x)) y) := by rfl

/-- Exact equivalence between the rescaled cell-density PIDE evaluated on `nε = wkbAnsatz ε uε`
and the viscous Hamilton–Jacobi equation `IsViscousWkbHJAt` for `0 < ε`. -/
theorem rescaledPide_wkbAnsatz_iff_isViscousWkbHJAt {ε : ℝ} {μ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {ρε Eε : ℝ → ℝ → ℝ} {uε : ℝ → ℝ → ℝ → ℝ} {t x y : ℝ} (hε : 0 < ε)
    (hut : DifferentiableAt ℝ (fun s ↦ uε s x y) t)
    (hux : ContDiffAt ℝ 2 (fun z ↦ uε t z y) x)
    (huy : ContDiffAt ℝ 2 (uε t x) y)
    (hEx : ContDiffAt ℝ 2 (Eε t) x) :
    let nε := wkbAnsatz ε uε
    (ε * deriv (fun s ↦ nε s x y) t -
        ε * deriv (fun z ↦
          ε * deriv (fun w ↦ nε t w y) z - nε t z y * μ y * deriv (Eε t) z) x =
      R y (ρε t x) * nε t x y + ε ^ 2 * deriv (deriv (nε t x)) y) ↔
      IsViscousWkbHJAt ε μ R ρε Eε uε t x y := by
  obtain ⟨hux_nhds, huxx⟩ := contDiffAt_two_deriv_props hux
  obtain ⟨huy_nhds, huyy⟩ := contDiffAt_two_deriv_props huy
  obtain ⟨hEx_nhds, hExx⟩ := contDiffAt_two_deriv_props hEx
  have hux₁ := hux_nhds.self_of_nhds
  have huy₁ := huy_nhds.self_of_nhds
  have hEx₁ := hEx_nhds.self_of_nhds
  have hε0 : ε ≠ 0 := hε.ne'
  have hflux_eq : (fun z ↦ ε * deriv (fun w ↦ wkbAnsatz ε uε t w y) z -
      wkbAnsatz ε uε t z y * μ y * deriv (Eε t) z) =ᶠ[𝓝 x]
      fun z ↦ (deriv (fun w ↦ uε t w y) z - μ y * deriv (Eε t) z) * Real.exp (uε t z y / ε) := by
    filter_upwards [hux_nhds] with z hz
    rw [deriv_wkbAnsatz_space hz, wkbAnsatz_apply]; field_simp [hε0]
  have hflux_deriv : deriv (fun z ↦ ε * deriv (fun w ↦ wkbAnsatz ε uε t w y) z -
      wkbAnsatz ε uε t z y * μ y * deriv (Eε t) z) x =
      ((deriv (deriv (fun w ↦ uε t w y)) x - μ y * deriv (deriv (Eε t)) x) +
        (deriv (fun w ↦ uε t w y) x - μ y * deriv (Eε t) x) *
          (deriv (fun w ↦ uε t w y) x / ε)) * wkbAnsatz ε uε t x y := by
    rw [Filter.EventuallyEq.deriv_eq hflux_eq, wkbAnsatz_apply]
    have hd : HasDerivAt (fun z ↦ (deriv (fun w ↦ uε t w y) z - μ y * deriv (Eε t) z) *
        Real.exp (uε t z y / ε)) _ x :=
      (huxx.hasDerivAt.sub (hExx.hasDerivAt.const_mul (μ y))).mul
        (hux₁.hasDerivAt.div_const ε).exp
    rw [hd.deriv]; dsimp only [Pi.sub_apply]; ring
  simp only [isViscousWkbHJAt_iff, hut, hEx₁, hExx, hux₁, huxx, huy₁, huyy, true_and]
  rw [deriv_wkbAnsatz_time hut, hflux_deriv, deriv2_wkbAnsatz_pheno huy]
  have hn_ne : wkbAnsatz ε uε t x y ≠ 0 := (wkbAnsatz_pos ε uε t x y).ne'
  constructor <;> intro h
  · have h' : (deriv (fun s ↦ uε s x y) t + μ y * deriv (Eε t) x * deriv (fun z ↦ uε t z y) x -
        (R y (ρε t x) + deriv (fun z ↦ uε t z y) x ^ 2 + deriv (uε t x) y ^ 2 +
          ε * (deriv (deriv (fun z ↦ uε t z y)) x - μ y * deriv (deriv (Eε t)) x +
            deriv (deriv (uε t x)) y))) * wkbAnsatz ε uε t x y = 0 := by
      convert sub_eq_zero.mpr h using 1; field_simp [hε0]; ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hn_ne)
  · apply sub_eq_zero.mp
    have hmul : (deriv (fun s ↦ uε s x y) t + μ y * deriv (Eε t) x * deriv (fun z ↦ uε t z y) x -
        (R y (ρε t x) + deriv (fun z ↦ uε t z y) x ^ 2 + deriv (uε t x) y ^ 2 +
          ε * (deriv (deriv (fun z ↦ uε t z y)) x - μ y * deriv (deriv (Eε t)) x +
            deriv (deriv (uε t x)) y))) * wkbAnsatz ε uε t x y = 0 := by
      rw [sub_eq_zero.mpr h, zero_mul]
    convert hmul using 1; field_simp [hε0]; ring

/-- Classical solution predicate for the leading-order WKB Hamilton–Jacobi PDE on
`(0, ∞) × Supp(ρ(t, ·)) × (0, Y)`. -/
def IsLeadingOrderHJSolution (Y : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  0 < Y ∧ ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
    DifferentiableAt ℝ (fun s ↦ u s x y) t ∧ DifferentiableAt ℝ (E t) x ∧
    DifferentiableAt ℝ (fun z ↦ u t z y) x ∧ DifferentiableAt ℝ (u t x) y ∧
    deriv (fun s ↦ u s x y) t + μ y * deriv (E t) x * deriv (fun z ↦ u t z y) x =
      R y (ρ t x) + deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2

/-- Definitional unfolding of `IsLeadingOrderHJSolution`. -/
theorem isLeadingOrderHJSolution_def (Y : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) :
    IsLeadingOrderHJSolution Y μ R ρ E u ↔
      0 < Y ∧ ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
        DifferentiableAt ℝ (fun s ↦ u s x y) t ∧ DifferentiableAt ℝ (E t) x ∧
        DifferentiableAt ℝ (fun z ↦ u t z y) x ∧ DifferentiableAt ℝ (u t x) y ∧
        deriv (fun s ↦ u s x y) t + μ y * deriv (E t) x * deriv (fun z ↦ u t z y) x =
          R y (ρ t x) + deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2 := by rfl

/-- Characterization of `IsLeadingOrderHJSolution` for simplification and grinding. -/
@[simp, grind =]
theorem isLeadingOrderHJSolution_iff (Y : ℝ) (μ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ)
    (u : ℝ → ℝ → ℝ → ℝ) :
    IsLeadingOrderHJSolution Y μ R ρ E u ↔
      0 < Y ∧ ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
        DifferentiableAt ℝ (fun s ↦ u s x y) t ∧ DifferentiableAt ℝ (E t) x ∧
        DifferentiableAt ℝ (fun z ↦ u t z y) x ∧ DifferentiableAt ℝ (u t x) y ∧
        deriv (fun s ↦ u s x y) t + μ y * deriv (E t) x * deriv (fun z ↦ u t z y) x =
          R y (ρ t x) + deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2 := by rfl

private theorem tendsto_mul_const_zero_Ioi (c : ℝ) :
    Tendsto (fun ε : ℝ ↦ ε * c) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ ↦ ε * c) := continuous_id.mul continuous_const
  simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds

private theorem tendsto_zero_mul_bdd_nhdsWithin_Ioi {g : ℝ → ℝ} {C : ℝ}
    (hg : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), |g ε| ≤ C) :
    Tendsto (fun ε ↦ ε * g ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_const_zero_Ioi (max C 0)) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, hg] with ε (hε : 0 < ε) hle
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (hle.trans (le_max_left C 0)) hε.le

/-- Vanishing-viscosity limit from `IsViscousWkbHJAt` to `IsLeadingOrderHJSolution` as `ε → 0⁺`
when first partial derivatives and densities converge and second partial derivatives stay bounded.
-/
theorem tendsto_viscousWkbHJ_to_leadingOrderHJ {Y : ℝ} {μ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {ρε Eε : ℝ → ℝ → ℝ → ℝ} {uε : ℝ → ℝ → ℝ → ℝ → ℝ} {ρ E : ℝ → ℝ → ℝ}
    {u : ℝ → ℝ → ℝ → ℝ} (hY : 0 < Y)
    (hvisc : ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), IsViscousWkbHJAt ε μ R (ρε ε) (Eε ε) (uε ε) t x y)
    (hR_cont : ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
      ContinuousAt (R y) (ρ t x))
    (hreg : ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
      DifferentiableAt ℝ (fun s ↦ u s x y) t ∧ DifferentiableAt ℝ (E t) x ∧
      DifferentiableAt ℝ (fun z ↦ u t z y) x ∧ DifferentiableAt ℝ (u t x) y)
    (hconv : ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
      Tendsto (fun ε ↦ ρε ε t x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (ρ t x)) ∧
      Tendsto (fun ε ↦ deriv (fun s ↦ uε ε s x y) t)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (fun s ↦ u s x y) t)) ∧
      Tendsto (fun ε ↦ deriv (Eε ε t) x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (E t) x)) ∧
      Tendsto (fun ε ↦ deriv (fun z ↦ uε ε t z y) x)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (fun z ↦ u t z y) x)) ∧
      Tendsto (fun ε ↦ deriv (uε ε t x) y) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (deriv (u t x) y)))
    (hbdd : ∀ t > 0, ∀ x ∈ Function.support (ρ t), ∀ y ∈ Set.Ioo 0 Y,
      ∃ C : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        |deriv (deriv (fun z ↦ uε ε t z y)) x| ≤ C ∧
        |deriv (deriv (Eε ε t)) x| ≤ C ∧ |deriv (deriv (uε ε t x)) y| ≤ C) :
    IsLeadingOrderHJSolution Y μ R ρ E u := by
  refine ⟨hY, fun t ht x hx y hy ↦ ?_⟩
  obtain ⟨hut, hEx, hux, huy⟩ := hreg t ht x hx y hy
  refine ⟨hut, hEx, hux, huy, ?_⟩
  obtain ⟨hρ_lim, hut_lim, hEx_lim, hux_lim, huy_lim⟩ := hconv t ht x hx y hy
  obtain ⟨C, hC⟩ := hbdd t ht x hx y hy
  have hlhs := hut_lim.add ((hEx_lim.const_mul (μ y)).mul hux_lim)
  have hrem : Tendsto (fun ε ↦ ε * (deriv (deriv (fun z ↦ uε ε t z y)) x -
      μ y * deriv (deriv (Eε ε t)) x + deriv (deriv (uε ε t x)) y))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    refine tendsto_zero_mul_bdd_nhdsWithin_Ioi (C := C + |μ y| * C + C)
      (hC.mono fun ε ⟨h1, h2, h3⟩ ↦ ?_)
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) h3)
    rw [abs_mul]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  have hrhs : Tendsto
      (fun ε ↦ R y (ρε ε t x) + deriv (fun z ↦ uε ε t z y) x ^ 2 + deriv (uε ε t x) y ^ 2 +
        ε * (deriv (deriv (fun z ↦ uε ε t z y)) x - μ y * deriv (deriv (Eε ε t)) x +
          deriv (deriv (uε ε t x)) y))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (R y (ρ t x) + deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2)) := by
    simpa using (((((hR_cont t ht x hx y hy).tendsto.comp hρ_lim).add (hux_lim.pow 2)).add
      (huy_lim.pow 2)).add hrem)
  have heq := (hvisc t ht x hx y hy).mono fun ε hε ↦
    (isViscousWkbHJAt_iff _ _ _ _ _ _ _ _ _).mp hε |>.2.2.2.2.2.2.2
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  exact tendsto_nhds_unique (hlhs.congr' heq) hrhs

/-! ### 2. Maximum Constraint and First-Order Optimality at `yBar` -/

private theorem exp_neg_div_le_div {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    Real.exp (-c / ε) ≤ ε / c := by
  have h1 : c / ε ≤ Real.exp (c / ε) := by linarith [Real.add_one_le_exp (c / ε)]
  simpa [neg_div, Real.exp_neg, inv_div] using inv_anti₀ (div_pos hc hε) h1

/-- Maximum-value constraint on the leading-order WKB phase `u`: if `uε → u` uniformly on `[0, Y]`
and `∫_0^Y exp(uε / ε) dy → ρVal > 0`, then `u yBar = 0` and `u ≤ 0` on `[0, Y]`. -/
theorem wkb_max_eq_zero_of_tendsto_pos {Y yBar ρVal : ℝ} {u : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hY : 0 < Y) (hu_cont : ContinuousOn u (Set.Icc 0 Y)) (hyBar : yBar ∈ Set.Icc 0 Y)
    (hmax : IsMaxOn u (Set.Icc 0 Y) yBar)
    (huε_cont : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ContinuousOn (uε ε) (Set.Icc 0 Y))
    (hunif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Set.Icc 0 Y, |uε ε y - u y| ≤ δ)
    (hρ : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ρVal)) (hρ_pos : 0 < ρVal) :
    u yBar = 0 ∧ ∀ y ∈ Set.Icc 0 Y, u y ≤ 0 := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hzero : u yBar = 0 := by
    rcases lt_trichotomy (u yBar) 0 with hlt | heq | hgt
    · exfalso
      set c := -u yBar / 2
      have hc : 0 < c := by dsimp [c]; linarith
      have hbound : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
          0 ≤ (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) ∧
          (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) ≤ ε * (Y / c) := by
        filter_upwards [self_mem_nhdsWithin, huε_cont, hunif c hc] with ε (hε0 : 0 < ε) hcont hδ
        have hint := (Real.continuous_exp.comp_continuousOn
          (hcont.div_const ε)).intervalIntegrable_of_Icc (μ := volume) hY.le
        refine ⟨intervalIntegral.integral_nonneg hY.le fun _ _ ↦ (Real.exp_pos _).le, ?_⟩
        have hle : ∀ y ∈ Set.Icc 0 Y, Real.exp (uε ε y / ε) ≤ ε / c := fun y hy ↦ by
          have huε_le : uε ε y ≤ -c := by
            have := (abs_le.mp (hδ y hy)).2; have := hmax hy; dsimp [c] at *; linarith
          exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right huε_le hε0.le)).trans
            (exp_neg_div_le_div hc hε0)
        calc (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε))
          _ ≤ ∫ _ in (0 : ℝ)..Y, (ε / c) :=
            intervalIntegral.integral_mono_on hY.le hint intervalIntegrable_const hle
          _ = ε * (Y / c) := by simp; ring
      have hρ0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_mul_const_zero_Ioi (Y / c)) (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2)
      linarith [tendsto_nhds_unique hρ hρ0]
    · exact heq
    · exfalso
      set c := u yBar / 3
      have hc : 0 < c := by dsimp [c]; linarith
      obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hu_cont yBar hyBar) c hc
      set a := max 0 (yBar - r / 2); set b := min Y (yBar + r / 2)
      have ha0 : 0 ≤ a := le_max_left 0 _; have hbY : b ≤ Y := min_le_left Y _
      have hab : a < b := by
        dsimp [a, b]; rcases eq_or_lt_of_le hyBar.1 with rfl | hy0
        · rw [zero_sub, zero_add, max_eq_left (by linarith)]; exact lt_min hY (by linarith)
        · exact (max_lt hy0 (by linarith)).trans_le (le_min hyBar.2 (by linarith))
      have hupper := hρ.eventually (gt_mem_nhds (by linarith : ρVal < ρVal + 1))
      have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε < (b - a) * c / (ρVal + 1) :=
        nhdsWithin_le_nhds (gt_mem_nhds (div_pos (mul_pos (sub_pos.mpr hab) hc) (by linarith)))
      have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < ε ∧ ContinuousOn (uε ε) (Set.Icc 0 Y) ∧
          (∀ y ∈ Set.Icc 0 Y, |uε ε y - u y| ≤ c) ∧
          (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) < ρVal + 1 ∧
          ε < (b - a) * c / (ρVal + 1) := by
        filter_upwards [self_mem_nhdsWithin, huε_cont, hunif c hc, hupper, hsmall] with
          ε h1 h2 h3 h4 h5
        exact ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨ε, hε0, hcont, hδ, hlt_int, hε_lt⟩ := hev.exists
      have hf_cont : ContinuousOn (fun y ↦ Real.exp (uε ε y / ε)) (Set.Icc 0 Y) :=
        Real.continuous_exp.comp_continuousOn (hcont.div_const ε)
      have h0a := (hf_cont.mono
        (Set.Icc_subset_Icc_right (hab.le.trans hbY))).intervalIntegrable_of_Icc (μ := volume) ha0
      have hab_i := (hf_cont.mono
        (Set.Icc_subset_Icc ha0 hbY)).intervalIntegrable_of_Icc (μ := volume) hab.le
      have hbY_i := (hf_cont.mono
        (Set.Icc_subset_Icc_left (ha0.trans hab.le))).intervalIntegrable_of_Icc (μ := volume) hbY
      have hsplit : (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) =
          (∫ y in (0 : ℝ)..a, Real.exp (uε ε y / ε)) + (∫ y in a..b, Real.exp (uε ε y / ε)) +
          (∫ y in b..Y, Real.exp (uε ε y / ε)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_i) hbY_i,
          ← intervalIntegral.integral_add_adjacent_intervals h0a hab_i]
      have h0a_nn := intervalIntegral.integral_nonneg (μ := volume) ha0
        fun y _ ↦ (Real.exp_pos (uε ε y / ε)).le
      have hbY_nn := intervalIntegral.integral_nonneg (μ := volume) hbY
        fun y _ ↦ (Real.exp_pos (uε ε y / ε)).le
      have hab_ge : (b - a) * c / ε ≤ ∫ y in a..b, Real.exp (uε ε y / ε) := by
        have hpt : ∀ y ∈ Set.Icc a b, c / ε ≤ Real.exp (uε ε y / ε) := fun y hy ↦ by
          have hyIcc : y ∈ Set.Icc 0 Y := ⟨ha0.trans hy.1, hy.2.trans hbY⟩
          have hdist : dist y yBar < r := by
            rw [Real.dist_eq, abs_lt]
            exact ⟨by linarith [(le_max_right 0 (yBar - r / 2)).trans hy.1],
              by linarith [hy.2.trans (min_le_right Y (yBar + r / 2))]⟩
          have hu_near := abs_lt.mp (by simpa [Real.dist_eq] using hball hyIcc hdist)
          have huε_ge : c ≤ uε ε y := by
            have := (abs_le.mp (hδ y hyIcc)).1; dsimp [c] at *; linarith
          exact (by linarith [Real.add_one_le_exp (c / ε)] : c / ε ≤ Real.exp (c / ε)).trans
            (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right huε_ge hε0.le))
        simpa [mul_div_assoc] using
          intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hab_i hpt
      have h1 : ε * (ρVal + 1) < (b - a) * c := (lt_div_iff₀ (by linarith)).mp hε_lt
      have h2 : ρVal + 1 < (b - a) * c / ε :=
        (lt_div_iff₀ hε0).mpr (by linarith)
      linarith
  exact ⟨hzero, fun y hy ↦ (hmax hy).trans_eq hzero⟩

/-- Strict concavity of `u` on `[0, Y]` with maximum value `u yBar = 0` forces `u y < 0` for
every `y ≠ yBar` in `[0, Y]`. -/
theorem strict_neg_off_max_of_strictConcaveOn {Y yBar : ℝ} {u : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 Y) u) (hyBar : yBar ∈ Set.Icc 0 Y)
    (hmax : IsMaxOn u (Set.Icc 0 Y) yBar) (hzero : u yBar = 0)
    {y : ℝ} (hy : y ∈ Set.Icc 0 Y) (hne : y ≠ yBar) : u y < 0 :=
  lt_of_le_of_ne ((hmax hy).trans_eq hzero) fun heq ↦
    hne (hconc.eq_of_isMaxOn (fun z hz ↦ by rw [heq, ← hzero]; exact hmax hz) hmax hy hyBar)

/-- Fréchet-backed first-order phenotype optimality `HasDerivAt (u t x) 0 (yBar t x)` at an
interior dominant phenotype `yBar(t, x) ∈ (0, Y)`. -/
theorem hasDerivAt_pheno_zero_at_yBar {Y : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hyBar : yBar t x ∈ Set.Ioo 0 Y) (hmax : IsMaxOn (u t x) (Set.Icc 0 Y) (yBar t x))
    (hu : DifferentiableAt ℝ (u t x) (yBar t x)) :
    HasDerivAt (u t x) 0 (yBar t x) := by
  simpa [(hmax.isLocalMax (Icc_mem_nhds hyBar.1 hyBar.2)).deriv_eq_zero] using hu.hasDerivAt

/-- First-order phenotype optimality at an interior dominant phenotype `yBar(t, x) ∈ (0, Y)`. -/
theorem deriv_pheno_eq_zero_at_yBar {Y : ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hyBar : yBar t x ∈ Set.Ioo 0 Y) (hmax : IsMaxOn (u t x) (Set.Icc 0 Y) (yBar t x))
    (hu : DifferentiableAt ℝ (u t x) (yBar t x)) :
    deriv (u t x) (yBar t x) = 0 :=
  (hasDerivAt_pheno_zero_at_yBar hyBar hmax hu).deriv

private theorem partial_fst_eq_zero_of_comp_zero {F : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hF : DifferentiableAt ℝ F (a, g a)) (hg : DifferentiableAt ℝ g a)
    (hsnd : deriv (fun y ↦ F (a, y)) (g a) = 0) (hzero : ∀ᶠ z in 𝓝 a, F (z, g z) = 0) :
    deriv (fun z ↦ F (z, g a)) a = 0 := by
  set L := fderiv ℝ F (a, g a)
  have hd_fst : HasDerivAt (fun z ↦ F (z, g a)) (L (1, 0)) a :=
    hF.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (g a)))
  have hd_snd : HasDerivAt (fun y ↦ F (a, y)) (L (0, 1)) (g a) :=
    hF.hasFDerivAt.comp_hasDerivAt (g a) ((hasDerivAt_const (g a) a).prodMk (hasDerivAt_id (g a)))
  have hd_diag : HasDerivAt (fun z ↦ F (z, g z)) (L (1, deriv g a)) a :=
    hF.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk hg.hasDerivAt)
  have hL01 : L (0, 1) = 0 := by rw [← hd_snd.deriv, hsnd]
  have hL_diag : L (1, deriv g a) = 0 := by
    rw [← hd_diag.deriv, Filter.EventuallyEq.deriv_eq hzero, deriv_const]
  have hdecomp : ((1 : ℝ), deriv g a) = (1, 0) + deriv g a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, hL01, smul_zero, add_zero] at hL_diag
  rw [hd_fst.deriv, hL_diag]

/-- Vanishing of `∂_x u(t, x, yBar(t, x)) = 0` along `z ↦ u(t, z, yBar(t, z)) = 0`. -/
theorem deriv_space_eq_zero_at_yBar {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry (u t)) (x, yBar t x))
    (hyBar : DifferentiableAt ℝ (yBar t) x) (huy : deriv (u t x) (yBar t x) = 0)
    (hzero : ∀ᶠ z in 𝓝 x, u t z (yBar t z) = 0) :
    deriv (fun z ↦ u t z (yBar t x)) x = 0 :=
  partial_fst_eq_zero_of_comp_zero hu hyBar huy hzero

/-- Vanishing of `∂_t u(t, x, yBar(t, x)) = 0` along `s ↦ u(s, x, yBar(s, x)) = 0`. -/
theorem deriv_time_eq_zero_at_yBar {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ u p.1 x p.2) (t, yBar t x))
    (hyBar : DifferentiableAt ℝ (fun s ↦ yBar s x) t) (huy : deriv (u t x) (yBar t x) = 0)
    (hzero : ∀ᶠ s in 𝓝 t, u s x (yBar s x) = 0) :
    deriv (fun s ↦ u s x (yBar t x)) t = 0 :=
  partial_fst_eq_zero_of_comp_zero hu hyBar huy hzero

/-! ### 3. Algebraic Density–Phenotype Relation and Monotone Bijection -/

/-- Evaluating `IsLeadingOrderHJSolution` at `y = yBar(t, x)` yields `R(yBar(t, x), ρ(t, x)) = 0`.
-/
theorem growthRate_eq_zero_at_yBar {Y : ℝ} {μ : ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    {ρ E : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hHJ : IsLeadingOrderHJSolution Y μ R ρ E u) (ht : 0 < t)
    (hx : x ∈ Function.support (ρ t)) (hyBar : yBar t x ∈ Set.Ioo 0 Y)
    (hut : deriv (fun s ↦ u s x (yBar t x)) t = 0)
    (hux : deriv (fun z ↦ u t z (yBar t x)) x = 0)
    (huy : deriv (u t x) (yBar t x) = 0) :
    R (yBar t x) (ρ t x) = 0 := by
  have heq := ((isLeadingOrderHJSolution_iff Y μ R ρ E u).mp hHJ).2 t ht x hx (yBar t x) hyBar
    |>.2.2.2.2
  rw [hut, hux, huy] at heq; linarith

/-- Algebraic relation `ρ(t, x) = ρMax * r(yBar(t, x))` for `R = phenotypeGrowthRate α ρMax r`. -/
theorem density_eq_rhoMax_mul_shape_at_yBar {Y α ρMax : ℝ} {μ r : ℝ → ℝ}
    {ρ E : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hα : 0 < α) (hρMax : 0 < ρMax)
    (hHJ : IsLeadingOrderHJSolution Y μ (phenotypeGrowthRate α ρMax r) ρ E u)
    (ht : 0 < t) (hx : x ∈ Function.support (ρ t)) (hyBar : yBar t x ∈ Set.Ioo 0 Y)
    (hut : deriv (fun s ↦ u s x (yBar t x)) t = 0)
    (hux : deriv (fun z ↦ u t z (yBar t x)) x = 0)
    (huy : deriv (u t x) (yBar t x) = 0) :
    ρ t x = ρMax * r (yBar t x) := by
  have hR0 := growthRate_eq_zero_at_yBar hHJ ht hx hyBar hut hux huy
  rw [phenotypeGrowthRate_apply] at hR0
  have hdiv : ρ t x / ρMax = r (yBar t x) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hR0).resolve_left hα.ne')).symm
  rw [div_eq_iff hρMax.ne'] at hdiv; linarith

/-- Bijection between `[0, Y]` and `[0, ρMax]` induced by `y ↦ ρMax * r y`. -/
theorem bijOn_rhoMax_mul_shape {Y ρMax : ℝ} {r : ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hρMax : 0 < ρMax) :
    Set.BijOn (fun y ↦ ρMax * r y) (Set.Icc 0 Y) (Set.Icc 0 ρMax) := by
  refine ⟨fun y hy ↦ ⟨mul_nonneg hρMax.le (hr.nonneg_of_mem_Icc hy), ?_⟩,
    fun y₁ hy₁ y₂ hy₂ heq ↦ hr.injOn hy₁ hy₂ (mul_left_cancel₀ hρMax.ne' heq), fun z hz ↦ ?_⟩
  · simpa using mul_le_mul_of_nonneg_left (hr.le_one_of_mem_Icc hy) hρMax.le
  · have hcont : ContinuousOn (fun y ↦ ρMax * r y) (Set.Icc 0 Y) :=
      continuousOn_const.mul hr.continuousOn
    have hivt := intermediate_value_Icc' hr.pos_Y.le hcont
    rw [hr.at_end, mul_zero, hr.at_zero, mul_one] at hivt; exact hivt hz

/-- Bijection between `[0, Y)` and `(0, ρMax]` induced by `y ↦ ρMax * r y` on positive densities.
-/
theorem bijOn_rhoMax_mul_shape_Ico {Y ρMax : ℝ} {r : ℝ → ℝ}
    (hr : IsPhenotypeGrowthShape Y r) (hρMax : 0 < ρMax) :
    Set.BijOn (fun y ↦ ρMax * r y) (Set.Ico 0 Y) (Set.Ioc 0 ρMax) := by
  have hbij := bijOn_rhoMax_mul_shape hr hρMax
  refine ⟨fun y hy ↦ ⟨mul_pos hρMax (hr.pos_of_mem_Ico hy), (hbij.mapsTo ⟨hy.1, hy.2.le⟩).2⟩,
    hbij.injOn.mono Set.Ico_subset_Icc_self, fun z hz ↦ ?_⟩
  obtain ⟨y, hy, rfl⟩ := hbij.surjOn ⟨hz.1.le, hz.2⟩
  refine ⟨y, ⟨hy.1, lt_of_le_of_ne hy.2 ?_⟩, rfl⟩
  rintro rfl; have h0 : 0 < ρMax * r y := hz.1
  rw [hr.at_end, mul_zero] at h0; exact lt_irrefl 0 h0

/-! ### 4. Weak Dirac Concentration and Leading-Order MDE/ECM Profiles -/

private theorem isFiniteMeasure_wkbAux (Y ε : ℝ) (v : ℝ → ℝ) :
    let μ := (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
      ENNReal.ofReal (Real.exp (v y / ε))
    IsFiniteMeasure (((μ Set.univ + 1)⁻¹ * (μ Set.univ + 1)) • μ) := by
  intro μ; constructor
  rcases eq_or_ne (μ Set.univ) ⊤ with htop | hne
  · simp [htop]
  · rw [smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩), one_mul]
    exact hne.lt_top

/-- Finite Borel measure on `ℝ` associated with the WKB phenotype density `exp(v y / ε)` on
`[0, Y]` (with total fallback `0` if the weighted measure has infinite total mass). -/
def wkbFiniteMeasure (Y ε : ℝ) (v : ℝ → ℝ) : MeasureTheory.FiniteMeasure ℝ :=
  let μ := (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
    ENNReal.ofReal (Real.exp (v y / ε))
  ⟨((μ Set.univ + 1)⁻¹ * (μ Set.univ + 1)) • μ, isFiniteMeasure_wkbAux Y ε v⟩

/-- Definitional unfolding of `wkbFiniteMeasure` as an underlying `Measure ℝ`. -/
theorem wkbFiniteMeasure_def (Y ε : ℝ) (v : ℝ → ℝ) :
    ((wkbFiniteMeasure Y ε v : MeasureTheory.FiniteMeasure ℝ) : Measure ℝ) =
      let μ := (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (v y / ε))
      ((μ Set.univ + 1)⁻¹ * (μ Set.univ + 1)) • μ := by rfl

/-- Coercion of `wkbFiniteMeasure` to `Measure ℝ` for simplification and grinding. -/
@[simp, grind =]
theorem toMeasure_wkbFiniteMeasure (Y ε : ℝ) (v : ℝ → ℝ) :
    ((wkbFiniteMeasure Y ε v : MeasureTheory.FiniteMeasure ℝ) : Measure ℝ) =
      let μ := (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (v y / ε))
      ((μ Set.univ + 1)⁻¹ * (μ Set.univ + 1)) • μ := by rfl

/-- Evaluation formula for `wkbFiniteMeasure` on a set `s : Set ℝ`. -/
@[grind =]
theorem wkbFiniteMeasure_apply (Y ε : ℝ) (v : ℝ → ℝ) (s : Set ℝ) :
    wkbFiniteMeasure Y ε v s =
      let μ := (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (v y / ε))
      (((μ Set.univ + 1)⁻¹ * (μ Set.univ + 1)) * μ s).toNNReal := by
  rw [FiniteMeasure.coeFn_def, wkbFiniteMeasure_def]; rfl

/-- Underlying measure of `wkbFiniteMeasure Y ε v` when `v` is continuous on `[0, Y]`. -/
theorem wkbFiniteMeasure_toMeasure_of_continuousOn {Y ε : ℝ} {v : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 Y)) :
    ((wkbFiniteMeasure Y ε v : MeasureTheory.FiniteMeasure ℝ) : Measure ℝ) =
      (volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
        ENNReal.ofReal (Real.exp (v y / ε)) := by
  have hint : IntegrableOn (fun y ↦ Real.exp (v y / ε)) (Set.Icc 0 Y) volume :=
    (Real.continuous_exp.comp_continuousOn (hv.div_const ε)).integrableOn_Icc
  have hfin : IsFiniteMeasure ((volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
      ENNReal.ofReal (Real.exp (v y / ε))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have hne : ((volume.restrict (Set.Icc 0 Y)).withDensity fun y ↦
      ENNReal.ofReal (Real.exp (v y / ε))) Set.univ ≠ ⊤ := measure_ne_top _ _
  rw [wkbFiniteMeasure_def]
  dsimp only
  rw [ENNReal.inv_mul_cancel (by simp) (ENNReal.add_ne_top.mpr ⟨hne, ENNReal.one_ne_top⟩),
    one_smul]

private theorem integral_wkbFiniteMeasure_eq_intervalIntegral {Y ε : ℝ} {v : ℝ → ℝ}
    (hY : 0 ≤ Y) (hv : ContinuousOn v (Set.Icc 0 Y)) (f : ℝ →ᵇ ℝ) :
    ∫ y, f y ∂(wkbFiniteMeasure Y ε v : Measure ℝ) =
      ∫ y in (0 : ℝ)..Y, f y * Real.exp (v y / ε) := by
  rw [wkbFiniteMeasure_toMeasure_of_continuousOn hv]
  have hae : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (v y / ε)))
      (volume.restrict (Set.Icc 0 Y)) :=
    ((Real.continuous_exp.comp_continuousOn (hv.div_const ε)).aemeasurable
      measurableSet_Icc).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hae (Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top)]
  have hcongr : ∀ y, (ENNReal.ofReal (Real.exp (v y / ε))).toReal • f y =
      f y * Real.exp (v y / ε) := fun y ↦ by
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  simp_rw [hcongr]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hY]

/-- Laplace–WKB concentration of interval integrals against continuous test functions `φ` on
`[0, Y]`. -/
theorem tendsto_wkb_intervalIntegral {Y yBar ρVal : ℝ} {u : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hY : 0 < Y) (hu_cont : ContinuousOn u (Set.Icc 0 Y)) (hyBar : yBar ∈ Set.Icc 0 Y)
    (hneg : ∀ y ∈ Set.Icc 0 Y, y ≠ yBar → u y < 0)
    (hunif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Set.Icc 0 Y, |uε ε y - u y| ≤ δ)
    (huε_cont : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ContinuousOn (uε ε) (Set.Icc 0 Y))
    (hρ : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ρVal))
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 Y)) :
    Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, φ y * Real.exp (uε ε y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (φ yBar * ρVal)) := by
  suffices hdiff : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, (φ y - φ yBar) * Real.exp (uε ε y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) by
    have hsum := hdiff.add (hρ.const_mul (φ yBar))
    rw [zero_add] at hsum
    refine hsum.congr' (huε_cont.mono fun ε hcont ↦ ?_)
    have hexp := Real.continuous_exp.comp_continuousOn (hcont.div_const ε)
    have h1 : IntervalIntegrable (fun y ↦ (φ y - φ yBar) * Real.exp (uε ε y / ε)) volume 0 Y :=
      ((hφ.sub continuousOn_const).mul hexp).intervalIntegrable_of_Icc hY.le
    have h2 : IntervalIntegrable (fun y ↦ φ yBar * Real.exp (uε ε y / ε)) volume 0 Y :=
      (continuousOn_const.mul hexp).intervalIntegrable_of_Icc hY.le
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [Metric.tendsto_nhds]; intro η hη
  have hden_pos : 0 < 2 * (|ρVal| + 1) := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hφ yBar hyBar)
    (η / (2 * (|ρVal| + 1))) (div_pos hη hden_pos)
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image
    ((hφ.sub continuousOn_const).norm : ContinuousOn (fun y ↦ ‖φ y - φ yBar‖) (Set.Icc 0 Y))
  set M := max M₀ 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right M₀ 1)
  have hM_bound : ∀ y ∈ Set.Icc 0 Y, |φ y - φ yBar| ≤ M := fun y hy ↦
    (hM₀ ⟨y, hy, rfl⟩).trans (le_max_left M₀ 1)
  set K : Set ℝ := Set.Icc 0 Y ∩ {y | r ≤ |y - yBar|}
  have hK_compact : IsCompact K := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  have hc_exists : ∃ c > 0, ∀ y ∈ K, u y ≤ -2 * c := by
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, hy₀K, hy₀_max⟩ :=
        hK_compact.exists_isMaxOn hKne (hu_cont.mono Set.inter_subset_left)
      have hy₀_ne : y₀ ≠ yBar := fun h ↦ by
        have hrle : r ≤ |y₀ - yBar| := hy₀K.2; rw [h, sub_self, abs_zero] at hrle; linarith
      have hu0 : u y₀ < 0 := hneg y₀ hy₀K.1 hy₀_ne
      refine ⟨-u y₀ / 2, by linarith, fun y hy ↦ ?_⟩
      have hle : u y ≤ u y₀ := hy₀_max hy; linarith
    · exact ⟨1, one_pos, fun y hy ↦ (hKne ⟨y, hy⟩).elim⟩
  obtain ⟨c, hc, hK_le⟩ := hc_exists
  have hρ_bdd : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)| < |ρVal| + 1 :=
    (hρ.eventually (Metric.ball_mem_nhds ρVal one_pos)).mono fun ε hε ↦ by
      rw [Real.dist_eq] at hε
      linarith [abs_sub_abs_le_abs_sub (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) ρVal]
  have hε_small : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε * (Y * M / c) < η / 2 :=
    (tendsto_mul_const_zero_Ioi (Y * M / c)).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [self_mem_nhdsWithin, huε_cont, hunif c hc, hρ_bdd, hε_small] with
    ε (hε0 : 0 < ε) hcont hδ hρ_lt htail_lt
  rw [Real.dist_eq, sub_zero]
  set A := η / (2 * (|ρVal| + 1))
  have hexp := Real.continuous_exp.comp_continuousOn (hcont.div_const ε)
  have hint_abs :
      IntervalIntegrable (fun y ↦ |(φ y - φ yBar) * Real.exp (uε ε y / ε)|) volume 0 Y :=
    (((hφ.sub continuousOn_const).mul hexp).abs).intervalIntegrable_of_Icc hY.le
  have hint_A : IntervalIntegrable (fun y ↦ A * Real.exp (uε ε y / ε)) volume 0 Y :=
    (continuousOn_const.mul hexp).intervalIntegrable_of_Icc hY.le
  have hint_rhs : IntervalIntegrable (fun y ↦ A * Real.exp (uε ε y / ε) + M * (ε / c)) volume 0 Y :=
    hint_A.add intervalIntegrable_const
  have hpt : ∀ y ∈ Set.Icc 0 Y,
      |(φ y - φ yBar) * Real.exp (uε ε y / ε)| ≤ A * Real.exp (uε ε y / ε) + M * (ε / c) := by
    intro y hy
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hnn1 : 0 ≤ A * Real.exp (uε ε y / ε) :=
      mul_nonneg (div_nonneg hη.le hden_pos.le) (Real.exp_pos _).le
    have hnn2 : 0 ≤ M * (ε / c) := mul_nonneg hM_pos.le (div_nonneg hε0.le hc.le)
    by_cases hyr : |y - yBar| < r
    · have h1 : |φ y - φ yBar| ≤ A := by
        simpa [Real.dist_eq] using (hball hy (by simpa [Real.dist_eq] using hyr)).le
      linarith [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (uε ε y / ε)).le]
    · push Not at hyr
      have huε_le : uε ε y ≤ -c := by linarith [(abs_le.mp (hδ y hy)).2, hK_le y ⟨hy, hyr⟩]
      have hexp_le : Real.exp (uε ε y / ε) ≤ ε / c :=
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right huε_le hε0.le)).trans
          (exp_neg_div_le_div hc hε0)
      linarith [mul_le_mul (hM_bound y hy) hexp_le (Real.exp_pos _).le hM_pos.le]
  have hint_main := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := fun y ↦
    (φ y - φ yBar) * Real.exp (uε ε y / ε)) hY.le
  have hint_mono := intervalIntegral.integral_mono_on hY.le hint_abs hint_rhs hpt
  have hint_eval : (∫ y in (0 : ℝ)..Y, (A * Real.exp (uε ε y / ε) + M * (ε / c))) =
      A * (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) + ε * (Y * M / c) := by
    rw [intervalIntegral.integral_add hint_A intervalIntegrable_const,
      intervalIntegral.integral_const_mul]; simp; ring
  have hint_nn := intervalIntegral.integral_nonneg (μ := volume) hY.le
    fun y _ ↦ (Real.exp_pos (uε ε y / ε)).le
  have hlt' : (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) < |ρVal| + 1 := by
    rwa [abs_of_nonneg hint_nn] at hρ_lt
  have h1_lt : A * (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε)) < η / 2 := by
    calc A * (∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε))
      _ < A * (|ρVal| + 1) := mul_lt_mul_of_pos_left hlt' (div_pos hη hden_pos)
      _ = η / 2 := by dsimp [A]; field_simp [show |ρVal| + 1 ≠ 0 by positivity]
  linarith

/-- Weak convergence in `MeasureTheory.FiniteMeasure ℝ` of `wkbFiniteMeasure Y ε (uε ε)` as
`ε → 0⁺` to `Real.toNNReal ρVal • (diracProba yBar).toFiniteMeasure` for a strictly concave
leading-order phase `u` with maximum value `u yBar = 0`. -/
theorem tendsto_wkb_finiteMeasure_dirac {Y yBar ρVal : ℝ} {u : ℝ → ℝ} {uε : ℝ → ℝ → ℝ}
    (hY : 0 < Y) (hu_cont : ContinuousOn u (Set.Icc 0 Y))
    (hconc : StrictConcaveOn ℝ (Set.Icc 0 Y) u) (hyBar : yBar ∈ Set.Icc 0 Y)
    (hmax : IsMaxOn u (Set.Icc 0 Y) yBar) (hzero : u yBar = 0)
    (hunif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Set.Icc 0 Y, |uε ε y - u y| ≤ δ)
    (huε_cont : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ContinuousOn (uε ε) (Set.Icc 0 Y))
    (hρ : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, Real.exp (uε ε y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 ρVal)) :
    Tendsto (fun ε ↦ wkbFiniteMeasure Y ε (uε ε)) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (Real.toNNReal ρVal • (MeasureTheory.diracProba yBar).toFiniteMeasure)) := by
  have : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hρ_nn : 0 ≤ ρVal := ge_of_tendsto hρ (huε_cont.mono fun ε _ ↦
    intervalIntegral.integral_nonneg hY.le fun _ _ ↦ (Real.exp_pos _).le)
  have hneg : ∀ y ∈ Set.Icc 0 Y, y ≠ yBar → u y < 0 := fun y hy hne ↦
    strict_neg_off_max_of_strictConcaveOn hconc hyBar hmax hzero hy hne
  rw [MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hlim := tendsto_wkb_intervalIntegral hY hu_cont hyBar hneg hunif huε_cont hρ
    f.continuous.continuousOn
  have hrhs : ∫ y, f y ∂((Real.toNNReal ρVal •
      (MeasureTheory.diracProba yBar).toFiniteMeasure : MeasureTheory.FiniteMeasure ℝ) :
        Measure ℝ) = f yBar * ρVal := by
    change ∫ y, f y ∂(Real.toNNReal ρVal • Measure.dirac yBar) = f yBar * ρVal
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal ρVal hρ_nn, mul_comm]
  rw [hrhs]
  exact hlim.congr' (huε_cont.mono fun ε hcont ↦
    (integral_wkbFiniteMeasure_eq_intervalIntegral hY.le hcont f).symm)

/-- Concrete Gaussian-like WKB family on `[0, 1]` centred at `yBar = 1 / 2` with unit mass
simultaneously satisfying strict concavity, uniform phase convergence, and weak convergence in
`MeasureTheory.FiniteMeasure ℝ` to `(diracProba (1 / 2)).toFiniteMeasure`. -/
theorem exists_wkb_dirac_concentration_witness :
    ∃ (u : ℝ → ℝ) (uε : ℝ → ℝ → ℝ),
      StrictConcaveOn ℝ (Set.Icc 0 1) u ∧ ContinuousOn u (Set.Icc 0 1) ∧
      IsMaxOn u (Set.Icc 0 1) (1 / 2) ∧ u (1 / 2) = 0 ∧
      (∀ y ∈ Set.Icc 0 1, y ≠ 1 / 2 → u y < 0) ∧
      (∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Set.Icc 0 1, |uε ε y - u y| ≤ δ) ∧
      (∀ ε > 0, ContinuousOn (uε ε) (Set.Icc 0 1)) ∧
      (∀ ε > 0, (∫ y in (0 : ℝ)..1, Real.exp (uε ε y / ε)) = 1) ∧
      Tendsto (fun ε ↦ wkbFiniteMeasure 1 ε (uε ε)) (nhdsWithin 0 (Set.Ioi 0))
        (𝓝 (Real.toNNReal 1 • (MeasureTheory.diracProba (1 / 2 : ℝ)).toFiniteMeasure)) := by
  let u : ℝ → ℝ := fun y ↦ -(y - 1 / 2) ^ 2
  let Z : ℝ → ℝ := fun ε ↦ ∫ z in (0 : ℝ)..1, Real.exp (-(z - 1 / 2) ^ 2 / ε)
  let uε : ℝ → ℝ → ℝ := fun ε y ↦ u y - ε * Real.log (Z ε)
  have hu_cont : ContinuousOn u (Set.Icc 0 1) :=
    ((continuous_id.sub continuous_const).pow 2).neg.continuousOn
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) u := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) hu_cont fun y _ ↦ ?_
    have hd1 : deriv u = fun z : ℝ ↦ -2 * (z - 1 / 2) := funext fun z ↦ by
      have hd : HasDerivAt u _ z := (((hasDerivAt_id' z).sub_const (1 / 2 : ℝ)).pow 2).neg
      rw [hd.deriv]; ring
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hd1,
      (((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).const_mul (-2)).deriv]
    norm_num
  have hmax : IsMaxOn u (Set.Icc 0 1) (1 / 2) := fun y _ ↦ by
    dsimp [u]; nlinarith [sq_nonneg (y - 1 / 2)]
  have hu0 : u (1 / 2) = 0 := by dsimp [u]; norm_num
  have hneg : ∀ y ∈ Set.Icc 0 1, y ≠ 1 / 2 → u y < 0 := fun y hy hne ↦
    strict_neg_off_max_of_strictConcaveOn hconc (by norm_num) hmax hu0 hy hne
  have hZ_bounds : ∀ ε, 0 < ε → ε ≤ 1 / 2 → 2 * ε * Real.exp (-1) ≤ Z ε ∧ Z ε ≤ 1 := by
    intro ε hε hε_half
    have hf_cont : ContinuousOn (fun z ↦ Real.exp (-(z - 1 / 2) ^ 2 / ε)) (Set.Icc (0 : ℝ) 1) :=
      Real.continuous_exp.comp_continuousOn
        ((((continuous_id.sub continuous_const).pow 2).neg).div_const ε).continuousOn
    have hint := hf_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
    refine ⟨?_, ?_⟩
    · set a : ℝ := 1 / 2 - ε; set b : ℝ := 1 / 2 + ε
      have ha0 : (0 : ℝ) ≤ a := by dsimp [a]; linarith
      have hab : a ≤ b := by dsimp [a, b]; linarith
      have hb1 : b ≤ (1 : ℝ) := by dsimp [b]; linarith
      have h0a := (hf_cont.mono
        (Set.Icc_subset_Icc_right (hab.trans hb1))).intervalIntegrable_of_Icc (μ := volume) ha0
      have hab_i := (hf_cont.mono
        (Set.Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc (μ := volume) hab
      have hb1_i := (hf_cont.mono
        (Set.Icc_subset_Icc_left (ha0.trans hab))).intervalIntegrable_of_Icc (μ := volume) hb1
      have hsplit : Z ε = (∫ z in (0 : ℝ)..a, Real.exp (-(z - 1 / 2) ^ 2 / ε)) +
          (∫ z in a..b, Real.exp (-(z - 1 / 2) ^ 2 / ε)) +
          (∫ z in b..(1 : ℝ), Real.exp (-(z - 1 / 2) ^ 2 / ε)) := by
        dsimp [Z]
        rw [← intervalIntegral.integral_add_adjacent_intervals (h0a.trans hab_i) hb1_i,
          ← intervalIntegral.integral_add_adjacent_intervals h0a hab_i]
      have hnn1 := intervalIntegral.integral_nonneg (μ := volume) ha0 fun z _ ↦
        (Real.exp_pos (-(z - 1 / 2) ^ 2 / ε)).le
      have hnn2 := intervalIntegral.integral_nonneg (μ := volume) hb1 fun z _ ↦
        (Real.exp_pos (-(z - 1 / 2) ^ 2 / ε)).le
      have hpt : ∀ z ∈ Set.Icc a b, Real.exp (-1) ≤ Real.exp (-(z - 1 / 2) ^ 2 / ε) := fun z hz ↦ by
        apply Real.exp_le_exp.mpr
        have habs : |z - 1 / 2| ≤ ε := abs_le.mpr ⟨by dsimp [a] at hz; linarith [hz.1],
          by dsimp [b] at hz; linarith [hz.2]⟩
        have hsq : (z - 1 / 2) ^ 2 ≤ ε := by
          calc (z - 1 / 2) ^ 2 = |z - 1 / 2| * |z - 1 / 2| := by rw [← sq_abs, sq]
            _ ≤ ε * 1 := mul_le_mul habs (habs.trans (by linarith)) (abs_nonneg _) hε.le
            _ = ε := mul_one ε
        rw [le_div_iff₀ hε]; linarith
      have hmid : 2 * ε * Real.exp (-1) ≤ ∫ z in a..b, Real.exp (-(z - 1 / 2) ^ 2 / ε) := by
        calc 2 * ε * Real.exp (-1) = ∫ _ in a..b, Real.exp (-1) := by simp [a, b]; ring
          _ ≤ ∫ z in a..b, Real.exp (-(z - 1 / 2) ^ 2 / ε) :=
            intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_i hpt
      linarith
    · calc Z ε ≤ ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const fun z _ ↦ by
            rw [← Real.exp_zero]
            exact Real.exp_le_exp.mpr
              (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hε.le)
        _ = 1 := by simp
  have hZ_pos : ∀ ε > 0, 0 < Z ε := fun ε hε ↦
    intervalIntegral.integral_pos zero_lt_one
      (Real.continuous_exp.comp_continuousOn
        ((((continuous_id.sub continuous_const).pow 2).neg).div_const ε).continuousOn)
      (fun _ _ ↦ (Real.exp_pos _).le) ⟨1 / 2, by norm_num, Real.exp_pos _⟩
  have hunif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ Set.Icc 0 1, |uε ε y - u y| ≤ δ := by
    intro δ hδ
    have hs : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).const_mul 2).mono_left nhdsWithin_le_nhds
    have hlim : Tendsto (fun ε : ℝ ↦ 2 * Real.sqrt ε + ε * |Real.log (2 * Real.exp (-1))|)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using hs.add (tendsto_mul_const_zero_Ioi |Real.log (2 * Real.exp (-1))|)
    have hsmall : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ≤ (1 / 2 : ℝ) :=
      nhdsWithin_le_nhds (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [self_mem_nhdsWithin, hsmall, hlim.eventually (gt_mem_nhds hδ)] with
      ε (hε0 : 0 < ε) hε_half hlt y _
    obtain ⟨hZ_lo, hZ_hi⟩ := hZ_bounds ε hε0 hε_half
    have hZ0 : 0 < Z ε := lt_of_lt_of_le (by positivity) hZ_lo
    have hlog_ge : Real.log (2 * Real.exp (-1)) + Real.log ε ≤ Real.log (Z ε) := by
      rw [← Real.log_mul (by positivity) hε0.ne', show (2 * Real.exp (-1)) * ε =
        2 * ε * Real.exp (-1) by ring]
      exact Real.log_le_log (by positivity) hZ_lo
    have hlog_eps : -ε * Real.log ε ≤ 2 * Real.sqrt ε := by
      have hsq : (Real.sqrt ε)⁻¹ ^ 2 = ε⁻¹ := by rw [inv_pow, Real.sq_sqrt hε0.le]
      have hlog_inv : -Real.log ε = 2 * Real.log (Real.sqrt ε)⁻¹ := by
        rw [← Real.log_inv, ← hsq, Real.log_pow]; ring
      have hle_inv : Real.log (Real.sqrt ε)⁻¹ ≤ (Real.sqrt ε)⁻¹ :=
        (Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hε0))).trans (by linarith)
      calc -ε * Real.log ε = ε * (-Real.log ε) := by ring
        _ = 2 * ε * Real.log (Real.sqrt ε)⁻¹ := by rw [hlog_inv]; ring
        _ ≤ 2 * ε * (Real.sqrt ε)⁻¹ := mul_le_mul_of_nonneg_left hle_inv (by positivity)
        _ = 2 * Real.sqrt ε := by rw [mul_assoc, ← div_eq_mul_inv, Real.div_sqrt]
    have habs : |uε ε y - u y| = -ε * Real.log (Z ε) := by
      rw [show uε ε y - u y = -(ε * Real.log (Z ε)) by dsimp [uε]; ring, abs_neg,
        abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hε0.le (Real.log_nonpos hZ0.le hZ_hi))]
      ring
    rw [habs]
    have h1 : -ε * Real.log (Z ε) ≤ -ε * Real.log (2 * Real.exp (-1)) + (-ε * Real.log ε) := by
      nlinarith
    have h2 : -ε * Real.log (2 * Real.exp (-1)) ≤ ε * |Real.log (2 * Real.exp (-1))| := by
      nlinarith [neg_le_abs (Real.log (2 * Real.exp (-1)))]
    linarith
  have huε_cont : ∀ ε > 0, ContinuousOn (uε ε) (Set.Icc 0 1) := fun _ _ ↦
    hu_cont.sub continuousOn_const
  have hmass : ∀ ε > 0, (∫ y in (0 : ℝ)..1, Real.exp (uε ε y / ε)) = 1 := fun ε hε ↦ by
    have hZ0 := hZ_pos ε hε
    have hcongr : ∀ y, Real.exp (uε ε y / ε) = (Z ε)⁻¹ * Real.exp (-(y - 1 / 2) ^ 2 / ε) := by
      intro y
      rw [show uε ε y / ε = -(y - 1 / 2) ^ 2 / ε + (-Real.log (Z ε)) by
        dsimp [uε, u]; field_simp [hε.ne']; ring, Real.exp_add, Real.exp_neg,
        Real.exp_log hZ0, mul_comm]
    simp_rw [hcongr]; rw [intervalIntegral.integral_const_mul]; exact inv_mul_cancel₀ hZ0.ne'
  refine ⟨u, uε, hconc, hu_cont, hmax, hu0, hneg, hunif, huε_cont, hmass, ?_⟩
  exact tendsto_wkb_finiteMeasure_dirac one_pos hu_cont hconc (by norm_num) hmax hu0 hunif
    (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ huε_cont ε hε)
    (tendsto_const_nhds.congr'
      (Filter.Eventually.mono self_mem_nhdsWithin fun ε hε ↦ (hmass ε hε).symm))

/-- Leading-order MDE concentration `M(t, x) = (p(yBar(t, x)) / κ_M) ρ(t, x)`. -/
def leadingOrderMde (κ_M : ℝ) (p : ℝ → ℝ) (yBar ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (p (yBar t x) / κ_M) * ρ t x

/-- Definitional unfolding of `leadingOrderMde`. -/
theorem leadingOrderMde_def (κ_M : ℝ) (p : ℝ → ℝ) (yBar ρ : ℝ → ℝ → ℝ) :
    leadingOrderMde κ_M p yBar ρ = fun t x ↦ (p (yBar t x) / κ_M) * ρ t x := by rfl

/-- Pointwise evaluation formula for `leadingOrderMde`. -/
@[simp, grind =]
theorem leadingOrderMde_apply (κ_M : ℝ) (p : ℝ → ℝ) (yBar ρ : ℝ → ℝ → ℝ) (t x : ℝ) :
    leadingOrderMde κ_M p yBar ρ t x = (p (yBar t x) / κ_M) * ρ t x := by rfl

/-- Leading-order ECM density `E(t, x) = EMax * (1 - 1_{Supp(M(t, ·))}(x))`. -/
def leadingOrderEcm (EMax : ℝ) (M : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  EMax * (1 - (Function.support (M t)).indicator 1 x)

/-- Definitional unfolding of `leadingOrderEcm`. -/
theorem leadingOrderEcm_def (EMax : ℝ) (M : ℝ → ℝ → ℝ) :
    leadingOrderEcm EMax M = fun t x ↦ EMax * (1 - (Function.support (M t)).indicator 1 x) := by rfl

/-- Pointwise evaluation formula for `leadingOrderEcm`. -/
@[simp, grind =]
theorem leadingOrderEcm_apply (EMax : ℝ) (M : ℝ → ℝ → ℝ) (t x : ℝ) :
    leadingOrderEcm EMax M t x = EMax * (1 - (Function.support (M t)).indicator 1 x) := by rfl

/-- Coincidence of spatial supports `Supp(M(t, ·)) = Supp(ρ(t, ·))` under `IsMdeSecretionRate`. -/
theorem support_leadingOrderMde {Y pMin κ_M : ℝ} {p : ℝ → ℝ} {yBar ρ : ℝ → ℝ → ℝ} {t : ℝ}
    (hp : IsMdeSecretionRate Y pMin p) (hκ : 0 < κ_M) (hyBar : ∀ x, yBar t x ∈ Set.Icc 0 Y) :
    Function.support (leadingOrderMde κ_M p yBar ρ t) = Function.support (ρ t) := by
  ext x
  have hpos : 0 < p (yBar t x) / κ_M := div_pos (hp.pos_of_mem_Icc (hyBar x)) hκ
  simp [Function.mem_support, leadingOrderMde_apply, hpos.ne']

/-- Asymptotic convergence `Mε ε t x → leadingOrderMde κ_M p yBar ρ t x` as `ε → 0⁺`. -/
theorem tendsto_rescaledMde_to_leadingOrderMde {Y κ_M : ℝ} {p : ℝ → ℝ}
    {Mε : ℝ → ℝ → ℝ → ℝ} {uε : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ}
    {yBar ρ : ℝ → ℝ → ℝ} {t x : ℝ} (hY : 0 < Y) (hκ : 0 < κ_M)
    (hp_cont : ContinuousOn p (Set.Icc 0 Y)) (hu_cont : ContinuousOn (u t x) (Set.Icc 0 Y))
    (hyBar : yBar t x ∈ Set.Icc 0 Y) (hneg : ∀ y ∈ Set.Icc 0 Y, y ≠ yBar t x → u t x y < 0)
    (hunif : ∀ δ > 0, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ∀ y ∈ Set.Icc 0 Y, |uε ε t x y - u t x y| ≤ δ)
    (huε_cont : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ContinuousOn (uε ε t x) (Set.Icc 0 Y))
    (hρ : Tendsto (fun ε ↦ ∫ y in (0 : ℝ)..Y, Real.exp (uε ε t x y / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (ρ t x)))
    (hM_eq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ε * deriv (fun s ↦ Mε ε s x) t - ε * deriv (deriv (Mε ε t)) x =
        (∫ y in (0 : ℝ)..Y, p y * wkbAnsatz ε (uε ε) t x y) - κ_M * Mε ε t x)
    (hbdd : ∃ C : ℝ, ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      |deriv (fun s ↦ Mε ε s x) t| ≤ C ∧ |deriv (deriv (Mε ε t)) x| ≤ C) :
    Tendsto (fun ε ↦ Mε ε t x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (leadingOrderMde κ_M p yBar ρ t x)) := by
  obtain ⟨C, hC⟩ := hbdd
  have hsrc := tendsto_wkb_intervalIntegral hY hu_cont hyBar hneg hunif huε_cont hρ hp_cont
  have hrem : Tendsto (fun ε ↦ ε * (deriv (fun s ↦ Mε ε s x) t - deriv (deriv (Mε ε t)) x))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_zero_mul_bdd_nhdsWithin_Ioi (C := C + C)
      (hC.mono fun _ ⟨h1, h2⟩ ↦ (abs_sub _ _).trans (add_le_add h1 h2))
  have hlim := (hsrc.sub hrem).div_const κ_M
  rw [show (p (yBar t x) * ρ t x - 0) / κ_M = leadingOrderMde κ_M p yBar ρ t x by
    rw [leadingOrderMde_apply]; ring] at hlim
  refine hlim.congr' (hM_eq.mono fun ε hε ↦ ?_)
  simp only [wkbAnsatz_apply] at hε
  have hκM : κ_M * Mε ε t x = (∫ y in (0 : ℝ)..Y, p y * Real.exp (uε ε t x y / ε)) -
      ε * (deriv (fun s ↦ Mε ε s x) t - deriv (deriv (Mε ε t)) x) := by linarith
  rw [← hκM, mul_div_cancel_left₀ _ hκ.ne']

/-- Exact integration of the rescaled ECM degradation ODE `ε ∂_t Eε = -κ_E Eε Mε` with initial
value `Eε(0, x) = EMax`. -/
theorem rescaledEcm_eq_exp_integral {ε κ_E EMax t x : ℝ} {Mε Eε : ℝ → ℝ → ℝ}
    (hε : 0 < ε) (ht : 0 ≤ t) (hM_cont : ContinuousOn (fun τ ↦ Mε τ x) (Set.Icc 0 t))
    (hE_diff : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (fun τ ↦ Eε τ x) s) (hE0 : Eε 0 x = EMax)
    (hode : ∀ s ∈ Set.Icc 0 t, ε * deriv (fun τ ↦ Eε τ x) s = -κ_E * Eε s x * Mε s x) :
    Eε t x = EMax * Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε τ x) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hE0]
  · let m : ℝ → ℝ := fun τ ↦ Mε (max 0 (min t τ)) x
    have hm_cont : Continuous m := hM_cont.comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) fun τ ↦
        ⟨le_max_left 0 _, max_le ht (min_le_left t τ)⟩
    have hm_eq : ∀ τ ∈ Set.Icc 0 t, m τ = Mε τ x := fun τ hτ ↦ by
      dsimp [m]; rw [min_eq_right hτ.2, max_eq_right hτ.1]
    set g : ℝ → ℝ := fun s ↦ Eε s x * Real.exp ((κ_E / ε) * ∫ τ in (0 : ℝ)..s, m τ)
    have hg_deriv : ∀ s ∈ Set.Icc 0 t, HasDerivAt g 0 s := fun s hs ↦ by
      have hd_int := intervalIntegral.integral_hasDerivAt_right (hm_cont.intervalIntegrable 0 s)
        (hm_cont.stronglyMeasurableAtFilter volume (𝓝 s)) hm_cont.continuousAt
      have hd_prod := (hE_diff s hs).hasDerivAt.mul ((hd_int.const_mul (κ_E / ε)).exp)
      refine hd_prod.congr_deriv ?_
      have hode_s : deriv (fun τ ↦ Eε τ x) s = -(κ_E / ε) * Eε s x * Mε s x := by
        have := hode s hs; field_simp [hε.ne'] at this ⊢; linarith
      rw [hode_s, hm_eq s hs]; ring
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g ht_pos
      (fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
    have hgt : g t = EMax := by
      have h0 : deriv g c = 0 := (hg_deriv c ⟨hc.1.le, hc.2.le⟩).deriv
      rw [h0, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      have hg0 : g 0 = EMax := by simp [g, hE0]
      linarith
    have hint_eq : (∫ τ in (0 : ℝ)..t, m τ) = ∫ τ in (0 : ℝ)..t, Mε τ x :=
      intervalIntegral.integral_congr fun τ hτ ↦ hm_eq τ (by simpa [Set.uIcc_of_le ht] using hτ)
    calc Eε t x = g t * Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, m τ) := by
          dsimp [g]; rw [mul_assoc, ← Real.exp_add]; simp
      _ = EMax * Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε τ x) := by rw [hgt, hint_eq]

/-- Exponentially small MDE tails `0 ≤ Mε ε τ x ≤ C * exp(-c₀ / ε)` (`c₀ > 0`) ahead of an
invading WKB front satisfy `(∫_0^t Mε ε τ x dτ) / ε → 0` as `ε → 0⁺`. -/
theorem tendsto_integral_div_eps_zero_of_exp_bound {t x c₀ C : ℝ} {Mε : ℝ → ℝ → ℝ → ℝ}
    (ht : 0 ≤ t) (hc₀ : 0 < c₀) (hC : 0 ≤ C)
    (hbdd : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ContinuousOn (fun τ ↦ Mε ε τ x) (Set.Icc 0 t) ∧
      ∀ τ ∈ Set.Icc 0 t, 0 ≤ Mε ε τ x ∧ Mε ε τ x ≤ C * Real.exp (-c₀ / ε)) :
    Tendsto (fun ε ↦ (∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  set c₁ := c₀ / 2
  have hc₁ : 0 < c₁ := half_pos hc₀
  have hle : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      0 ≤ (∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε ∧
      (∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε ≤ ε * (t * C / c₁ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hbdd] with ε (hε0 : 0 < ε) ⟨hcont, hpt⟩
    have hint := hcont.intervalIntegrable_of_Icc (μ := volume) ht
    have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun τ hτ ↦ (hpt τ hτ).1
    refine ⟨div_nonneg hnn hε0.le, ?_⟩
    have hexp1 : Real.exp (-c₁ / ε) ≤ ε / c₁ := exp_neg_div_le_div hc₁ hε0
    have hexp2 : Real.exp (-c₀ / ε) ≤ ε ^ 2 / c₁ ^ 2 := by
      have hsplit : -c₀ / ε = -c₁ / ε + -c₁ / ε := by dsimp [c₁]; ring
      rw [hsplit, Real.exp_add]
      calc Real.exp (-c₁ / ε) * Real.exp (-c₁ / ε)
        _ ≤ (ε / c₁) * (ε / c₁) :=
          mul_le_mul hexp1 hexp1 (Real.exp_pos _).le (div_nonneg hε0.le hc₁.le)
        _ = ε ^ 2 / c₁ ^ 2 := by ring
    have hint_le : (∫ τ in (0 : ℝ)..t, Mε ε τ x) ≤ t * (C * (ε ^ 2 / c₁ ^ 2)) := by
      have hmono := intervalIntegral.integral_mono_on ht hint intervalIntegrable_const
        fun τ hτ ↦ (hpt τ hτ).2.trans (mul_le_mul_of_nonneg_left hexp2 hC)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      exact hmono
    exact (div_le_iff₀ hε0).mpr (hint_le.trans_eq (by ring))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_mul_const_zero_Ioi (t * C / c₁ ^ 2))
    (hle.mono fun _ h ↦ h.1) (hle.mono fun _ h ↦ h.2)

/-- Asymptotic convergence `Eε ε t x → leadingOrderEcm EMax M t x` as `ε → 0⁺` for solutions of
the rescaled ECM degradation ODE `ε ∂_t Eε = -κ_E Eε Mε` with pre-invasion initial value
`Eε(0, x) = EMax`, allowing strictly positive `o(ε)` MDE tails off `Supp(M(t, ·))`. -/
theorem tendsto_rescaledEcm_to_leadingOrderEcm {κ_E EMax t x : ℝ}
    {Mε Eε : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ} (ht : 0 ≤ t) (hκ : 0 < κ_E)
    (hode : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      ContinuousOn (fun τ ↦ Mε ε τ x) (Set.Icc 0 t) ∧
      (∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ (fun τ ↦ Eε ε τ x) s) ∧
      Eε ε 0 x = EMax ∧
      ∀ s ∈ Set.Icc 0 t, ε * deriv (fun τ ↦ Eε ε τ x) s = -κ_E * Eε ε s x * Mε ε s x)
    (hcase : (x ∈ Function.support (M t) ∧ 0 < (∫ τ in (0 : ℝ)..t, M τ x) ∧
        Tendsto (fun ε ↦ ∫ τ in (0 : ℝ)..t, Mε ε τ x)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∫ τ in (0 : ℝ)..t, M τ x))) ∨
      (x ∉ Function.support (M t) ∧
        Tendsto (fun ε ↦ (∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0))) :
    Tendsto (fun ε ↦ Eε ε t x) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (leadingOrderEcm EMax M t x)) := by
  have hE_eq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      Eε ε t x = EMax * Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε ε τ x) := by
    filter_upwards [self_mem_nhdsWithin, hode] with ε hε ⟨hMc, hEd, hE0, hEq⟩
    exact rescaledEcm_eq_exp_integral hε ht hMc hEd hE0 hEq
  rcases hcase with ⟨hx, hI_pos, hI_lim⟩ | ⟨hx, hI_div⟩
  · rw [leadingOrderEcm_apply, Set.indicator_of_mem hx, Pi.one_apply, sub_self, mul_zero]
    set c := κ_E * (∫ τ in (0 : ℝ)..t, M τ x) / 2
    have hc : 0 < c := by dsimp [c]; positivity
    have hbdd : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        0 ≤ Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε ε τ x) ∧
        Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε ε τ x) ≤ ε * c⁻¹ := by
      filter_upwards [self_mem_nhdsWithin,
        hI_lim.eventually (lt_mem_nhds (half_lt_self hI_pos))] with ε (hε0 : 0 < ε) hgt
      refine ⟨(Real.exp_pos _).le, ?_⟩
      have hmul : κ_E * ((∫ τ in (0 : ℝ)..t, M τ x) / 2) < κ_E * (∫ τ in (0 : ℝ)..t, Mε ε τ x) :=
        mul_lt_mul_of_pos_left hgt hκ
      have hdiv := div_le_div_of_nonneg_right hmul.le hε0.le
      have hle : -(κ_E / ε) * (∫ τ in (0 : ℝ)..t, Mε ε τ x) ≤ -c / ε := by
        dsimp [c]; linarith [show -(κ_E / ε) * (∫ τ in (0 : ℝ)..t, Mε ε τ x) =
          -(κ_E * (∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε) by ring,
          show -(κ_E * (∫ τ in (0 : ℝ)..t, M τ x) / 2) / ε =
          -(κ_E * ((∫ τ in (0 : ℝ)..t, M τ x) / 2) / ε) by ring]
      simpa [div_eq_mul_inv] using (Real.exp_le_exp.mpr hle).trans (exp_neg_div_le_div hc hε0)
    have hexp0 := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_mul_const_zero_Ioi c⁻¹) (hbdd.mono fun _ h ↦ h.1) (hbdd.mono fun _ h ↦ h.2)
    exact (by simpa using hexp0.const_mul EMax :
      Tendsto (fun ε ↦ EMax * Real.exp (-(κ_E / ε) * ∫ τ in (0 : ℝ)..t, Mε ε τ x)) _ (𝓝 0)).congr'
      (hE_eq.mono fun _ h ↦ h.symm)
  · rw [leadingOrderEcm_apply, Set.indicator_of_notMem hx, sub_zero, mul_one]
    have harg : Tendsto (fun ε ↦ -κ_E * ((∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using hI_div.const_mul (-κ_E)
    have hexp1 : Tendsto
        (fun ε ↦ EMax * Real.exp (-κ_E * ((∫ τ in (0 : ℝ)..t, Mε ε τ x) / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 EMax) := by
      simpa using ((Real.continuous_exp.tendsto 0).comp harg).const_mul EMax
    refine hexp1.congr' (hE_eq.mono fun ε h1 ↦ ?_)
    dsimp only; rw [h1]; congr 2; ring

/-- Strictly positive exponentially small off-support WKB witness (`Mε = exp(-1 / ε) > 0` ahead of
the front) satisfying the rescaled ECM ODE and converging to `EMax` via
`tendsto_rescaledEcm_to_leadingOrderEcm`. -/
theorem exists_pos_offSupport_rescaledEcm_witness {κ_E EMax : ℝ}
    (hκ : 0 < κ_E) (hEMax : 0 < EMax) :
    ∃ (Mε Eε : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ),
      (0 : ℝ) ∉ Function.support (M 1) ∧
      (∀ ε > 0, ∀ τ, 0 < Mε ε τ 0 ∧ 0 < Eε ε τ 0) ∧
      (∀ ε > 0, 0 < ∫ τ in (0 : ℝ)..1, Mε ε τ 0) ∧
      (∀ ε > 0, Eε ε 0 0 = EMax ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1,
          ε * deriv (fun τ ↦ Eε ε τ 0) s = -κ_E * Eε ε s 0 * Mε ε s 0) ∧
      Tendsto (fun ε ↦ (∫ τ in (0 : ℝ)..1, Mε ε τ 0) / ε)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      Tendsto (fun ε ↦ Eε ε 1 0) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 EMax) := by
  let M : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let Mε : ℝ → ℝ → ℝ → ℝ := fun ε _ _ ↦ Real.exp (-1 / ε)
  let Eε : ℝ → ℝ → ℝ → ℝ :=
    fun ε τ _ ↦ EMax * Real.exp (-(κ_E / ε) * (τ * Real.exp (-1 / ε)))
  have hode_all : ∀ ε > 0, ContinuousOn (fun τ ↦ Mε ε τ 0) (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun τ ↦ Eε ε τ 0) s) ∧
      Eε ε 0 0 = EMax ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ε * deriv (fun τ ↦ Eε ε τ 0) s = -κ_E * Eε ε s 0 * Mε ε s 0 := by
    intro ε hε
    have hd : ∀ s : ℝ, HasDerivAt (fun τ ↦ Eε ε τ 0)
        (EMax * (Real.exp (-(κ_E / ε) * (s * Real.exp (-1 / ε))) *
          (-(κ_E / ε) * (1 * Real.exp (-1 / ε))))) s := fun s ↦
      ((((hasDerivAt_id s).mul_const (Real.exp (-1 / ε))).const_mul
        (-(κ_E / ε))).exp).const_mul EMax
    refine ⟨continuousOn_const, fun s _ ↦ (hd s).differentiableAt, by simp [Eε], fun s _ ↦ ?_⟩
    rw [(hd s).deriv]; dsimp [Eε, Mε]; field_simp [hε.ne']
  have hdiv : Tendsto (fun ε ↦ (∫ τ in (0 : ℝ)..1, Mε ε τ 0) / ε)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    tendsto_integral_div_eps_zero_of_exp_bound zero_le_one one_pos zero_le_one
      (Eventually.of_forall fun ε ↦ ⟨continuousOn_const,
        fun _ _ ↦ ⟨(Real.exp_pos _).le, by dsimp [Mε]; linarith⟩⟩)
  have hlim := tendsto_rescaledEcm_to_leadingOrderEcm (M := M) zero_le_one hκ
    (Filter.Eventually.mono self_mem_nhdsWithin hode_all)
    (Or.inr ⟨by simp [M], hdiv⟩)
  have hlead : leadingOrderEcm EMax M 1 0 = EMax := by simp [leadingOrderEcm_apply, M]
  rw [hlead] at hlim
  exact ⟨Mε, Eε, M, by simp [M], fun _ _ _ ↦ ⟨Real.exp_pos _, mul_pos hEMax (Real.exp_pos _)⟩,
    fun ε _ ↦ by simp [Mε, Real.exp_pos],
    fun ε hε ↦ ⟨(hode_all ε hε).2.2.1, (hode_all ε hε).2.2.2⟩, hdiv, hlim⟩

/-! ### 5. Dominant-Phenotype Transport Equation and Source-Errata Counterexamples -/

private theorem snd_deriv_props_of_contDiffAt_two {F : ℝ × ℝ → ℝ} {a b : ℝ}
    (hF : ContDiffAt ℝ 2 F (a, b)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) (a, b) ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ F (s, y)) a) b ∧
    DifferentiableAt ℝ (deriv (fun y ↦ F (a, y))) b ∧
    deriv (fun y ↦ deriv (fun s ↦ F (s, y)) a) b =
      deriv (fun s ↦ deriv (fun y ↦ F (s, y)) b) a := by
  have hF_nhds : ∀ᶠ p in 𝓝 (a, b), DifferentiableAt ℝ F p :=
    (hF.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (a, b) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have heq_snd : (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) =ᶠ[𝓝 (a, b)]
      fun p ↦ fderiv ℝ F p (0, 1) := hF_nhds.mono fun p hp ↦ by
    have hd : HasDerivAt (fun y ↦ F (p.1, y)) (fderiv ℝ F p (0, 1)) p.2 :=
      hp.hasFDerivAt.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    exact hd.deriv
  have hdiff_snd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (fun y ↦ F (p.1, y)) p.2) (a, b) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).differentiableAt.comp (a, b)
      hfderiv_diff)).congr_of_eventuallyEq heq_snd
  have heq_yt : (fun y ↦ deriv (fun s ↦ F (s, y)) a) =ᶠ[𝓝 b] fun y ↦ fderiv ℝ F (a, y) (1, 0) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hF_nhds).mono fun y hy ↦ by
      have hd : HasDerivAt (fun s ↦ F (s, y)) (fderiv ℝ F (a, y) (1, 0)) a :=
        hy.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a y))
      exact hd.deriv
  have hd_yt : HasDerivAt (fun y ↦ fderiv ℝ F (a, y) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (a, b) (0, 1) (1, 0)) b :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt b
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt b
        ((hasDerivAt_const b a).prodMk (hasDerivAt_id b)))
  have hd_ty : HasDerivAt (fun s ↦ fderiv ℝ F (s, b) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (a, b) (1, 0) (0, 1)) a :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt a
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt a
        ((hasDerivAt_id a).prodMk (hasDerivAt_const a b)))
  have heq_ty : (fun s ↦ deriv (fun y ↦ F (s, y)) b) =ᶠ[𝓝 a] fun s ↦ fderiv ℝ F (s, b) (0, 1) :=
    (continuousAt_id.prodMk continuousAt_const).eventually heq_snd
  have hd_yy : DifferentiableAt ℝ (deriv (fun y ↦ F (a, y))) b :=
    hdiff_snd.comp b (differentiableAt_const a |>.prodMk differentiableAt_id)
  refine ⟨hdiff_snd, hd_yt.differentiableAt.congr_of_eventuallyEq heq_yt, hd_yy, ?_⟩
  rw [Filter.EventuallyEq.deriv_eq heq_yt, hd_yt.deriv, Filter.EventuallyEq.deriv_eq heq_ty,
    hd_ty.deriv, (hF.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)]

/-- Repaired phenotype-differentiated Hamilton–Jacobi identity at `y = yBar(t, x)` (including the
proliferation scale factor `α`). -/
theorem leadingOrderHJ_y_deriv_at_yBar {Y α ρMax : ℝ} {μ r : ℝ → ℝ}
    {ρ E : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hHJ : IsLeadingOrderHJSolution Y μ (phenotypeGrowthRate α ρMax r) ρ E u)
    (ht : 0 < t) (hx : x ∈ Function.support (ρ t)) (hyBar : yBar t x ∈ Set.Ioo 0 Y)
    (hμ : DifferentiableAt ℝ μ (yBar t x)) (hr : DifferentiableAt ℝ r (yBar t x))
    (hut_y : DifferentiableAt ℝ (fun y ↦ deriv (fun s ↦ u s x y) t) (yBar t x))
    (hux_y : DifferentiableAt ℝ (fun y ↦ deriv (fun z ↦ u t z y) x) (yBar t x))
    (huy_y : DifferentiableAt ℝ (deriv (u t x)) (yBar t x))
    (hux : deriv (fun z ↦ u t z (yBar t x)) x = 0)
    (huy : deriv (u t x) (yBar t x) = 0) :
    deriv (fun y ↦ deriv (fun s ↦ u s x y) t) (yBar t x) +
        μ (yBar t x) * deriv (E t) x *
          deriv (fun y ↦ deriv (fun z ↦ u t z y) x) (yBar t x) =
      α * deriv r (yBar t x) := by
  have heq : (fun y ↦ deriv (fun s ↦ u s x y) t +
        μ y * deriv (E t) x * deriv (fun z ↦ u t z y) x) =ᶠ[𝓝 (yBar t x)]
      fun y ↦ phenotypeGrowthRate α ρMax r y (ρ t x) +
        deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2 :=
    Filter.Eventually.mono (Ioo_mem_nhds hyBar.1 hyBar.2) fun y hy ↦
      ((isLeadingOrderHJSolution_iff _ _ _ _ _ _).mp hHJ).2 t ht x hx y hy |>.2.2.2.2
  have hd_lhs : HasDerivAt (fun y ↦ deriv (fun s ↦ u s x y) t +
      μ y * deriv (E t) x * deriv (fun z ↦ u t z y) x) _ (yBar t x) :=
    hut_y.hasDerivAt.add ((hμ.hasDerivAt.mul_const (deriv (E t) x)).mul hux_y.hasDerivAt)
  have hd_rhs : HasDerivAt (fun y ↦ phenotypeGrowthRate α ρMax r y (ρ t x) +
      deriv (fun z ↦ u t z y) x ^ 2 + deriv (u t x) y ^ 2) _ (yBar t x) :=
    ((hasDerivAt_phenotypeGrowthRate_fst α ρMax (ρ t x) hr.hasDerivAt).add
      (hux_y.hasDerivAt.pow 2)).add (huy_y.hasDerivAt.pow 2)
  have hd_eq := Filter.EventuallyEq.deriv_eq heq
  rw [hd_lhs.deriv, hd_rhs.deriv, hux, huy] at hd_eq
  simp only [Nat.reduceSub, pow_one, mul_zero, zero_mul, add_zero] at hd_eq; linarith

private theorem mixed_deriv_at_curve {G : ℝ × ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hG : DifferentiableAt ℝ G (a, g a)) (hg : DifferentiableAt ℝ g a)
    (hzero : ∀ᶠ s in 𝓝 a, G (s, g s) = 0) :
    deriv (fun s ↦ G (s, g a)) a = -deriv (fun y ↦ G (a, y)) (g a) * deriv g a := by
  set L := fderiv ℝ G (a, g a)
  have hd_fst : HasDerivAt (fun s ↦ G (s, g a)) (L (1, 0)) a :=
    hG.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk (hasDerivAt_const a (g a)))
  have hd_snd : HasDerivAt (fun y ↦ G (a, y)) (L (0, 1)) (g a) :=
    hG.hasFDerivAt.comp_hasDerivAt (g a) ((hasDerivAt_const (g a) a).prodMk (hasDerivAt_id (g a)))
  have hd_diag : HasDerivAt (fun s ↦ G (s, g s)) (L (1, deriv g a)) a :=
    hG.hasFDerivAt.comp_hasDerivAt a ((hasDerivAt_id a).prodMk hg.hasDerivAt)
  have hdiag0 : L (1, deriv g a) = 0 := by
    rw [← hd_diag.deriv, Filter.EventuallyEq.deriv_eq hzero, deriv_const]
  have hdecomp : ((1 : ℝ), deriv g a) = (1, 0) + deriv g a • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hdecomp, map_add, map_smul, smul_eq_mul] at hdiag0
  rw [hd_fst.deriv, hd_snd.deriv]; linarith

/-- Mixed time–phenotype derivative relation along `s ↦ ∂_y u(s, x, yBar(s, x)) = 0`. -/
theorem mixed_deriv_time_pheno_at_yBar {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (u p.1 x) p.2) (t, yBar t x))
    (hyBar : DifferentiableAt ℝ (fun s ↦ yBar s x) t)
    (huy_zero : ∀ᶠ s in 𝓝 t, deriv (u s x) (yBar s x) = 0) :
    deriv (fun s ↦ deriv (u s x) (yBar t x)) t =
      -deriv (deriv (u t x)) (yBar t x) * deriv (fun s ↦ yBar s x) t :=
  mixed_deriv_at_curve hu hyBar huy_zero

/-- Mixed space–phenotype derivative relation along `z ↦ ∂_y u(t, z, yBar(t, z)) = 0`. -/
theorem mixed_deriv_space_pheno_at_yBar {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hu : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ deriv (u t p.1) p.2) (x, yBar t x))
    (hyBar : DifferentiableAt ℝ (yBar t) x)
    (huy_zero : ∀ᶠ z in 𝓝 x, deriv (u t z) (yBar t z) = 0) :
    deriv (fun z ↦ deriv (u t z) (yBar t x)) x =
      -deriv (deriv (u t x)) (yBar t x) * deriv (yBar t) x :=
  mixed_deriv_at_curve hu hyBar huy_zero

/-- Repaired transport PDE for the dominant phenotype `yBar(t, x)` with proliferation factor `α`
and explicit non-degenerate strict concavity `∂^2_{yy} u(t, x, yBar(t, x)) < 0`. -/
theorem dominantPhenotype_transport_eq {Y α ρMax : ℝ} {μ r : ℝ → ℝ}
    {ρ E : ℝ → ℝ → ℝ} {u : ℝ → ℝ → ℝ → ℝ} {yBar : ℝ → ℝ → ℝ} {t x : ℝ}
    (hHJ : IsLeadingOrderHJSolution Y μ (phenotypeGrowthRate α ρMax r) ρ E u)
    (ht : 0 < t) (hx : x ∈ Function.support (ρ t)) (hyBar : yBar t x ∈ Set.Ioo 0 Y)
    (hμ : DifferentiableAt ℝ μ (yBar t x)) (hr : DifferentiableAt ℝ r (yBar t x))
    (hu_ty : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ u p.1 x p.2) (t, yBar t x))
    (hu_xy : ContDiffAt ℝ 2 (Function.uncurry (u t)) (x, yBar t x))
    (hyBar_t : DifferentiableAt ℝ (fun s ↦ yBar s x) t)
    (hyBar_x : DifferentiableAt ℝ (yBar t) x)
    (hu_zero_x : ∀ᶠ z in 𝓝 x, u t z (yBar t z) = 0)
    (huy_zero_t : ∀ᶠ s in 𝓝 t, deriv (u s x) (yBar s x) = 0)
    (huy_zero_x : ∀ᶠ z in 𝓝 x, deriv (u t z) (yBar t z) = 0)
    (hconc : deriv (deriv (u t x)) (yBar t x) < 0) :
    deriv (fun s ↦ yBar s x) t + μ (yBar t x) * deriv (E t) x * deriv (yBar t) x =
      α * deriv r (yBar t x) / (-deriv (deriv (u t x)) (yBar t x)) := by
  obtain ⟨hdiff_ty, hut_y, huy_y, hsymm_t⟩ := snd_deriv_props_of_contDiffAt_two hu_ty
  obtain ⟨hdiff_xy, hux_y, _, hsymm_x⟩ := snd_deriv_props_of_contDiffAt_two hu_xy
  dsimp only [Function.uncurry] at hdiff_xy hux_y hsymm_x
  have huy : deriv (u t x) (yBar t x) = 0 := huy_zero_x.self_of_nhds
  have hux : deriv (fun z ↦ u t z (yBar t x)) x = 0 :=
    deriv_space_eq_zero_at_yBar (hu_xy.differentiableAt (by norm_num)) hyBar_x huy hu_zero_x
  have hhj_y := leadingOrderHJ_y_deriv_at_yBar hHJ ht hx hyBar hμ hr hut_y hux_y huy_y hux huy
  rw [hsymm_t, mixed_deriv_time_pheno_at_yBar hdiff_ty hyBar_t huy_zero_t,
    hsymm_x, mixed_deriv_space_pheno_at_yBar hdiff_xy hyBar_x huy_zero_x] at hhj_y
  rw [eq_div_iff (neg_pos.mpr hconc).ne']; linarith

/-- Linear phenotype growth-shape witness `r(y) = 1 - y` on `[0, 1]`. -/
theorem isPhenotypeGrowthShape_one_sub : IsPhenotypeGrowthShape 1 (fun y : ℝ ↦ 1 - y) := by
  rw [isPhenotypeGrowthShape_iff]
  refine ⟨one_pos, (continuous_const.sub continuous_id).continuousOn,
    by norm_num, by norm_num, fun y _ ↦ ?_⟩
  have hd : HasDerivAt (fun z : ℝ ↦ 1 - z) (0 - 1) y :=
    (hasDerivAt_const y (1 : ℝ)).sub (hasDerivAt_id' y)
  exact ⟨hd.differentiableAt, by rw [hd.deriv]; norm_num⟩

private theorem counterexample_setup :
    ∃ (r μ : ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (yBar : ℝ → ℝ → ℝ),
      IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧
      IsLeadingOrderHJSolution 1 μ (phenotypeGrowthRate (1 / 10) 1 r) ρ E u ∧
      yBar (1 / 4) 0 ∈ Set.Ioo 0 1 ∧ (0 : ℝ) ∈ Function.support (ρ (1 / 4)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) (u (1 / 4) 0) ∧
      IsMaxOn (u (1 / 4) 0) (Set.Icc 0 1) (yBar (1 / 4) 0) ∧
      u (1 / 4) 0 (yBar (1 / 4) 0) = 0 ∧ deriv (u (1 / 4) 0) (yBar (1 / 4) 0) = 0 ∧
      deriv (fun z ↦ u (1 / 4) z (yBar (1 / 4) 0)) 0 = 0 ∧
      ρ (1 / 4) 0 = 1 * r (yBar (1 / 4) 0) ∧ deriv (deriv (u (1 / 4) 0)) (yBar (1 / 4) 0) < 0 ∧
      deriv (fun y ↦ deriv (fun s ↦ u s 0 y) (1 / 4)) (yBar (1 / 4) 0) +
        μ (yBar (1 / 4) 0) * deriv (E (1 / 4)) 0 *
          deriv (fun y ↦ deriv (fun z ↦ u (1 / 4) z y) 0) (yBar (1 / 4) 0) = -1 / 10 ∧
      deriv r (yBar (1 / 4) 0) = -1 ∧
      deriv (fun s ↦ yBar s 0) (1 / 4) +
        μ (yBar (1 / 4) 0) * deriv (E (1 / 4)) 0 * deriv (yBar (1 / 4)) 0 = -3 / 20 ∧
      deriv r (yBar (1 / 4) 0) / (-deriv (deriv (u (1 / 4) 0)) (yBar (1 / 4) 0)) = -3 / 2 := by
  let r : ℝ → ℝ := fun y ↦ 1 - y
  let μ : ℝ → ℝ := fun y ↦ y ^ 2
  let E : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let yBar : ℝ → ℝ → ℝ := fun t _ ↦ 1 / 2 - (1 / 10) * (t + t ^ 2)
  let ρ : ℝ → ℝ → ℝ := fun t x ↦ 1 - yBar t x
  let u : ℝ → ℝ → ℝ → ℝ := fun t x y ↦ -(1 / (2 * (1 + 2 * t))) * (y - yBar t x) ^ 2
  have hyBar_t : ∀ t x, HasDerivAt (fun s ↦ yBar s x) (-(1 / 10) * (1 + 2 * t)) t := fun t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ 1 / 2 - (1 / 10) * (s + s ^ 2)) _ t :=
      (hasDerivAt_const t (1 / 2 : ℝ)).sub
        (((hasDerivAt_id' t).add (hasDerivAt_pow 2 t)).const_mul (1 / 10 : ℝ))
    exact hd.congr_deriv (by ring)
  have hu_t : ∀ {t : ℝ}, 0 < 1 + 2 * t → ∀ x y, HasDerivAt (fun s ↦ u s x y)
      ((1 / (1 + 2 * t) ^ 2) * (y - yBar t x) ^ 2 - (1 / 10) * (y - yBar t x)) t := by
    intro t htpos x y
    have hden_ne : 2 * (1 + 2 * t) ≠ 0 := by positivity
    have hd_den : HasDerivAt (fun s : ℝ ↦ 2 * (1 + 2 * s)) 4 t := by
      have hd0 : HasDerivAt (fun s : ℝ ↦ 2 * (1 + 2 * s)) _ t :=
        ((hasDerivAt_const t (1 : ℝ)).add ((hasDerivAt_id' t).const_mul 2)).const_mul 2
      exact hd0.congr_deriv (by ring)
    have hd_coef : HasDerivAt (fun s : ℝ ↦ -(1 / (2 * (1 + 2 * s))))
        (4 / (2 * (1 + 2 * t)) ^ 2) t := by
      have hd1 : HasDerivAt (fun s : ℝ ↦ -((2 * (1 + 2 * s))⁻¹)) _ t := (hd_den.inv hden_ne).neg
      simpa [one_div] using hd1.congr_deriv (by ring)
    have hd_sq : HasDerivAt (fun s : ℝ ↦ (y - yBar s x) ^ 2) _ t :=
      ((hasDerivAt_const t y).sub (hyBar_t t x)).pow 2
    have hd_prod : HasDerivAt (fun s ↦ u s x y) _ t := hd_coef.mul hd_sq
    refine hd_prod.congr_deriv ?_
    dsimp only [Pi.sub_apply]; field_simp [htpos.ne']; ring
  have hu_y : ∀ t x y, HasDerivAt (u t x) (-(1 / (1 + 2 * t)) * (y - yBar t x)) y := fun t x y ↦ by
    have hd : HasDerivAt (u t x) _ y :=
      (((hasDerivAt_id' y).sub_const (yBar t x)).pow 2).const_mul (-(1 / (2 * (1 + 2 * t))))
    refine hd.congr_deriv ?_
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    field_simp [h2]; ring
  have hu_yy : ∀ t x y, deriv (deriv (u t x)) y = -(1 / (1 + 2 * t)) := fun t x y ↦ by
    have heq : deriv (u t x) = fun v ↦ -(1 / (1 + 2 * t)) * (v - yBar t x) :=
      funext fun v ↦ (hu_y t x v).deriv
    rw [heq, (((hasDerivAt_id' y).sub_const (yBar t x)).const_mul (-(1 / (1 + 2 * t)))).deriv]
    ring
  have hHJ : IsLeadingOrderHJSolution 1 μ (phenotypeGrowthRate (1 / 10) 1 r) ρ E u := by
    refine ⟨one_pos, fun t ht x _ y _ ↦ ?_⟩
    have htpos : 0 < 1 + 2 * t := by linarith
    have hdt := hu_t htpos x y; have hdy := hu_y t x y
    have hdE : HasDerivAt (E t) 0 x := hasDerivAt_const x 0
    have hdx : HasDerivAt (fun z ↦ u t z y) 0 x := by
      dsimp [u, yBar]; exact hasDerivAt_const x _
    refine ⟨hdt.differentiableAt, hdE.differentiableAt, hdx.differentiableAt,
      hdy.differentiableAt, ?_⟩
    rw [hdt.deriv, hdE.deriv, hdx.deriv, hdy.deriv, phenotypeGrowthRate_apply]
    dsimp [r, ρ]; field_simp [htpos.ne']; ring
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) (u (1 / 4) 0) := by
    refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1)
      (continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).continuousOn fun y _ ↦ ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, hu_yy (1 / 4) 0 y]
    norm_num
  have hdr : deriv r (yBar (1 / 4) 0) = -1 := by
    have hd : HasDerivAt r (0 - 1) (yBar (1 / 4) 0) :=
      (hasDerivAt_const _ (1 : ℝ)).sub (hasDerivAt_id' _)
    rw [hd.deriv]; norm_num
  have hlhs_hj : deriv (fun y ↦ deriv (fun s ↦ u s 0 y) (1 / 4)) (yBar (1 / 4) 0) +
      μ (yBar (1 / 4) 0) * deriv (E (1 / 4)) 0 *
        deriv (fun y ↦ deriv (fun z ↦ u (1 / 4) z y) 0) (yBar (1 / 4) 0) = -1 / 10 := by
    have hut_eq : (fun y ↦ deriv (fun s ↦ u s 0 y) (1 / 4)) =
        fun y ↦ (1 / (1 + 2 * (1 / 4 : ℝ)) ^ 2) * (y - yBar (1 / 4) 0) ^ 2 -
          (1 / 10) * (y - yBar (1 / 4) 0) := funext fun y ↦ (hu_t (by norm_num) 0 y).deriv
    have hux_eq : (fun y ↦ deriv (fun z ↦ u (1 / 4) z y) 0) = fun _ ↦ 0 := funext fun y ↦ by
      dsimp [u, yBar]; exact deriv_const (0 : ℝ) _
    rw [hut_eq, hux_eq, deriv_const]
    have hd : HasDerivAt (fun y : ℝ ↦ (1 / (1 + 2 * (1 / 4 : ℝ)) ^ 2) *
        (y - yBar (1 / 4) 0) ^ 2 - (1 / 10) * (y - yBar (1 / 4) 0)) _ (yBar (1 / 4) 0) :=
      ((((hasDerivAt_id' (yBar (1 / 4) 0)).sub_const (yBar (1 / 4) 0)).pow 2).const_mul
        (1 / (1 + 2 * (1 / 4 : ℝ)) ^ 2)).sub
        (((hasDerivAt_id' (yBar (1 / 4) 0)).sub_const (yBar (1 / 4) 0)).const_mul (1 / 10 : ℝ))
    rw [hd.deriv]; norm_num
  refine ⟨r, μ, ρ, E, u, yBar, isPhenotypeGrowthShape_one_sub, isHaptotacticSensitivity_sq_witness,
    hHJ, by dsimp [yBar]; norm_num, by rw [Function.mem_support]; dsimp [ρ, yBar]; norm_num,
    hconc, fun y _ ↦ by dsimp [u]; nlinarith [sq_nonneg (y - yBar (1 / 4) 0)],
    by dsimp [u]; ring, by rw [(hu_y (1 / 4) 0 _).deriv]; ring,
    by dsimp [u, yBar]; exact deriv_const (0 : ℝ) _, by dsimp [ρ, r]; ring,
    by rw [hu_yy (1 / 4) 0 (yBar (1 / 4) 0)]; norm_num, hlhs_hj, hdr, ?_, ?_⟩
  · rw [(hyBar_t (1 / 4) 0).deriv, show deriv (yBar (1 / 4)) 0 = 0 by
      dsimp [yBar]; exact deriv_const (0 : ℝ) _]; norm_num
  · rw [hdr, hu_yy (1 / 4) 0 (yBar (1 / 4) 0)]; norm_num

/-- Counterexample showing that for `α = 1 / 10 ≠ 1`, an exact strictly concave solution of
`IsLeadingOrderHJSolution` violates the unscaled phenotype-differentiated identity (`-1 / 10 ≠ -1`).
-/
theorem leadingOrderHJ_y_deriv_unscaled_counterexample :
    ∃ (r μ : ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (yBar : ℝ → ℝ → ℝ),
      IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧
      IsLeadingOrderHJSolution 1 μ (phenotypeGrowthRate (1 / 10) 1 r) ρ E u ∧
      yBar (1 / 4) 0 ∈ Set.Ioo 0 1 ∧ (0 : ℝ) ∈ Function.support (ρ (1 / 4)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) (u (1 / 4) 0) ∧
      IsMaxOn (u (1 / 4) 0) (Set.Icc 0 1) (yBar (1 / 4) 0) ∧
      u (1 / 4) 0 (yBar (1 / 4) 0) = 0 ∧ deriv (u (1 / 4) 0) (yBar (1 / 4) 0) = 0 ∧
      deriv (fun z ↦ u (1 / 4) z (yBar (1 / 4) 0)) 0 = 0 ∧
      ρ (1 / 4) 0 = 1 * r (yBar (1 / 4) 0) ∧
      deriv (fun y ↦ deriv (fun s ↦ u s 0 y) (1 / 4)) (yBar (1 / 4) 0) +
          μ (yBar (1 / 4) 0) * deriv (E (1 / 4)) 0 *
            deriv (fun y ↦ deriv (fun z ↦ u (1 / 4) z y) 0) (yBar (1 / 4) 0) ≠
        deriv r (yBar (1 / 4) 0) := by
  obtain ⟨r, μ, ρ, E, u, yBar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, hlhs, hdr, _, _⟩ :=
    counterexample_setup
  exact ⟨r, μ, ρ, E, u, yBar, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by
    rw [hlhs, hdr]; norm_num⟩

/-- Counterexample showing that for `α = 1 / 10 ≠ 1`, the same exact strictly concave solution of
`IsLeadingOrderHJSolution` violates the unscaled dominant-phenotype transport equation
(`-3 / 20 ≠ -3 / 2`). -/
theorem dominantPhenotype_transport_unscaled_counterexample :
    ∃ (r μ : ℝ → ℝ) (ρ E : ℝ → ℝ → ℝ) (u : ℝ → ℝ → ℝ → ℝ) (yBar : ℝ → ℝ → ℝ),
      IsPhenotypeGrowthShape 1 r ∧ IsHaptotacticSensitivity 1 μ ∧
      IsLeadingOrderHJSolution 1 μ (phenotypeGrowthRate (1 / 10) 1 r) ρ E u ∧
      yBar (1 / 4) 0 ∈ Set.Ioo 0 1 ∧ (0 : ℝ) ∈ Function.support (ρ (1 / 4)) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) (u (1 / 4) 0) ∧
      IsMaxOn (u (1 / 4) 0) (Set.Icc 0 1) (yBar (1 / 4) 0) ∧
      u (1 / 4) 0 (yBar (1 / 4) 0) = 0 ∧ deriv (deriv (u (1 / 4) 0)) (yBar (1 / 4) 0) < 0 ∧
      deriv (fun s ↦ yBar s 0) (1 / 4) +
          μ (yBar (1 / 4) 0) * deriv (E (1 / 4)) 0 * deriv (yBar (1 / 4)) 0 ≠
        deriv r (yBar (1 / 4) 0) / (-deriv (deriv (u (1 / 4) 0)) (yBar (1 / 4) 0)) := by
  obtain ⟨r, μ, ρ, E, u, yBar, h1, h2, h3, h4, h5, h6, h7, h8, _, _, _, h12, _, _, hlhs, hrhs⟩ :=
    counterexample_setup
  exact ⟨r, μ, ρ, E, u, yBar, h1, h2, h3, h4, h5, h6, h7, h8, h12, by rw [hlhs, hrhs]; norm_num⟩

/-- Smooth strictly concave profile `f(y) = -(y - 1 / 2)^4` on `[0, 1]` whose unique global
maximizer `yBar = 1 / 2` has `f''(1 / 2) = 0`, motivating the explicit non-degeneracy hypothesis
`∂^2_{yy} u(t, x, yBar(t, x)) < 0` in `dominantPhenotype_transport_eq`. -/
theorem strictConcaveOn_deriv2_eq_zero_example :
    let f : ℝ → ℝ := fun y ↦ -(y - 1 / 2) ^ 4
    StrictConcaveOn ℝ (Set.Icc 0 1) f ∧ IsMaxOn f (Set.Icc 0 1) (1 / 2) ∧
      (∀ y ∈ Set.Icc 0 1, y ≠ 1 / 2 → f y < 0) ∧ deriv (deriv f) (1 / 2) = 0 := by
  intro f
  have hf_deriv : deriv f = fun y : ℝ ↦ -4 * (y - 1 / 2) ^ 3 := funext fun y ↦ by
    have hd : HasDerivAt f _ y := (((hasDerivAt_id' y).sub_const (1 / 2 : ℝ)).pow 4).neg
    rw [hd.deriv]; ring
  have hanti : StrictAntiOn (deriv f) (interior (Set.Icc (0 : ℝ) 1)) := fun y₁ _ y₂ _ hlt ↦ by
    rw [hf_deriv]
    linarith [(Odd.strictMono_pow (by decide : Odd 3)) (by linarith : y₁ - 1 / 2 < y₂ - 1 / 2)]
  have hconc : StrictConcaveOn ℝ (Set.Icc 0 1) f := hanti.strictConcaveOn_of_deriv (convex_Icc 0 1)
    (((continuous_id.sub continuous_const).pow 4).neg).continuousOn
  have hmax : IsMaxOn f (Set.Icc 0 1) (1 / 2) := fun y _ ↦ by
    dsimp [f]; linarith [show (0 : ℝ) ≤ (y - 1 / 2) ^ 4 by positivity]
  have hf0 : f (1 / 2) = 0 := by dsimp [f]; norm_num
  refine ⟨hconc, hmax, fun y hy hne ↦
    strict_neg_off_max_of_strictConcaveOn hconc (by norm_num) hmax hf0 hy hne, ?_⟩
  have hd2 : HasDerivAt (fun y : ℝ ↦ -4 * (y - 1 / 2) ^ 3) _ (1 / 2) :=
    (((hasDerivAt_id' (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)).pow 3).const_mul (-4)
  rw [hf_deriv, hd2.deriv]; norm_num

end Papers.arxiv_2310_19933
