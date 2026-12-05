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

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2310_19933.IndividualBased

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Continuum Limit Derivation of the Phenotype-Structured Haptotaxis System

Formalizes the lattice-to-continuum scaling regime and proves the continuum limit of the
9-point cell population master equation, the MDE reaction-diffusion difference equation, and the
ECM degradation difference equation under standard Lean axioms, following T. Lorenzi, F. R.
Macfarlane, and K. J. Painter, *Derivation and travelling wave analysis of phenotype-structured
haptotaxis models of cancer invasion* (`arXiv:2310.19933v2`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2310_19933`:
* Scaling regime: `IsContinuumScalingRegime` and `exists_continuumScalingRegime`.
* Master-equation stencils and algebraic Taylor identities: `contSpatialStencil`,
  `contMasterRHS`, `posPart_sub_posPart_neg`, `abs_posPart_sub_posPart_le`,
  `contMasterRHS_factor_eq`, `contMasterJet_dy_coeff_eq_zero`, `contMasterJet_eval_eq`, and
  `der5_spurious_dy_term_limit_counterexample`.
* Rigorous continuum limit for the cell PIDE and support inclusion:
  `tendsto_contMasterDiffQuot`, `der14_eq_der15_flux_form`, `tendsto_contMasterResidual_zero`,
  and `support_cellPopDensity_subset_support_cellDensity`.
* Continuum limit for the cell-density sum and the MDE and ECM equations:
  `tendsto_phenotype_riemann_sum`, `tendsto_phenotype_riemann_sum_succ`,
  `tendsto_ibCellDensity_continuum`, `contMdeRHS`, `contMdeRHS_latticeSpace_eq_ibMdeStep`,
  `tendsto_mde_diffQuot`, and `tendsto_ecm_diffQuot`.

## Source correspondence

* `Arxiv_Final.tex` (`arXiv:2310.19933v2`):
  * Section 3: `IsContinuumScalingRegime`,
    `exists_continuumScalingRegime`.
  * Appendix A.1.1 (`\label{Der2}`–`\label{Der15}`, Remark 2): `contMasterRHS`,
    `contMasterRHS_factor_eq`, `contMasterJet_dy_coeff_eq_zero`, `contMasterJet_eval_eq`,
    `der5_spurious_dy_term_limit_counterexample`, `tendsto_contMasterDiffQuot`,
    `der14_eq_der15_flux_form`, `tendsto_contMasterResidual_zero`,
    `support_cellPopDensity_subset_support_cellDensity`.
  * Appendix A.1.2: `tendsto_phenotype_riemann_sum`,
    `tendsto_phenotype_riemann_sum_succ`, `tendsto_ibCellDensity_continuum`, `contMdeRHS`,
    `contMdeRHS_latticeSpace_eq_ibMdeStep`, `tendsto_mde_diffQuot`, `tendsto_ecm_diffQuot`.

## Formalization Notes

In Appendix A.1.1 (`arXiv:2310.19933v2`), when passing from `\eqref{Der4}` (lines 706–714) to
`\eqref{Der5}` (line 741), the six `Δ_y ∂_y n` terms cancel identically in pairs (`β / 2 - β / 2
= 0`), as verified in `contMasterJet_dy_coeff_eq_zero`, whereas `\eqref{Der5}`–`\eqref{Der12}`
retain a sign-flipped term whose difference-quotient scaling limit is generically nonzero
(`der5_spurious_dy_term_limit_counterexample`). The rigorous limit `tendsto_contMasterDiffQuot`
directly recovers `\eqref{Der14}` and `\eqref{Der15}` without that intermediate term.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_19933

open Filter MeasureTheory Topology
open scoped Interval

/-! ### 1. Asymptotic Lattice-to-Continuum Parameter Scaling -/

section ScalingRegime

/-- Asymptotic parabolic scaling regime sending `(τ, Δx, Δy) → (0, 0, 0)` along `F` so that the
scaled motility, haptotaxis, and mutation ratios converge to `D > 0`, `ν > 0`, and `lam > 0`. -/
def IsContinuumScalingRegime {ι : Type*} (F : Filter ι) (τ Δx Δy θ η β : ι → ℝ)
    (EMax D ν lam : ℝ) : Prop :=
  0 < EMax ∧ 0 < D ∧ 0 < ν ∧ 0 < lam ∧
    (∀ᶠ l in F, 0 < τ l ∧ 0 < Δx l ∧ 0 < Δy l ∧
      0 ≤ θ l ∧ θ l ≤ 1 ∧ 0 ≤ β l ∧ β l ≤ 1 ∧ 0 ≤ η l) ∧
    Tendsto τ F (𝓝 0) ∧ Tendsto Δx F (𝓝 0) ∧ Tendsto Δy F (𝓝 0) ∧
    (∃ C : ℝ, ∀ᶠ l in F, η l ≤ C) ∧
    Tendsto (fun l ↦ (Δx l) ^ 2 * θ l / (2 * τ l)) F (𝓝 D) ∧
    Tendsto (fun l ↦ (Δx l) ^ 2 * η l / (2 * EMax * τ l)) F (𝓝 ν) ∧
    Tendsto (fun l ↦ (Δy l) ^ 2 * β l / (2 * τ l)) F (𝓝 lam)

/-- Definitional unfolding of `IsContinuumScalingRegime`. -/
theorem isContinuumScalingRegime_def {ι : Type*} (F : Filter ι) (τ Δx Δy θ η β : ι → ℝ)
    (EMax D ν lam : ℝ) :
    IsContinuumScalingRegime F τ Δx Δy θ η β EMax D ν lam ↔
      0 < EMax ∧ 0 < D ∧ 0 < ν ∧ 0 < lam ∧
        (∀ᶠ l in F, 0 < τ l ∧ 0 < Δx l ∧ 0 < Δy l ∧
          0 ≤ θ l ∧ θ l ≤ 1 ∧ 0 ≤ β l ∧ β l ≤ 1 ∧ 0 ≤ η l) ∧
        Tendsto τ F (𝓝 0) ∧ Tendsto Δx F (𝓝 0) ∧ Tendsto Δy F (𝓝 0) ∧
        (∃ C : ℝ, ∀ᶠ l in F, η l ≤ C) ∧
        Tendsto (fun l ↦ (Δx l) ^ 2 * θ l / (2 * τ l)) F (𝓝 D) ∧
        Tendsto (fun l ↦ (Δx l) ^ 2 * η l / (2 * EMax * τ l)) F (𝓝 ν) ∧
        Tendsto (fun l ↦ (Δy l) ^ 2 * β l / (2 * τ l)) F (𝓝 lam) := Iff.rfl

/-- Characterization of `IsContinuumScalingRegime` for simplification and grinding. -/
@[simp, grind =]
theorem isContinuumScalingRegime_iff {ι : Type*} (F : Filter ι) (τ Δx Δy θ η β : ι → ℝ)
    (EMax D ν lam : ℝ) :
    IsContinuumScalingRegime F τ Δx Δy θ η β EMax D ν lam ↔
      0 < EMax ∧ 0 < D ∧ 0 < ν ∧ 0 < lam ∧
        (∀ᶠ l in F, 0 < τ l ∧ 0 < Δx l ∧ 0 < Δy l ∧
          0 ≤ θ l ∧ θ l ≤ 1 ∧ 0 ≤ β l ∧ β l ≤ 1 ∧ 0 ≤ η l) ∧
        Tendsto τ F (𝓝 0) ∧ Tendsto Δx F (𝓝 0) ∧ Tendsto Δy F (𝓝 0) ∧
        (∃ C : ℝ, ∀ᶠ l in F, η l ≤ C) ∧
        Tendsto (fun l ↦ (Δx l) ^ 2 * θ l / (2 * τ l)) F (𝓝 D) ∧
        Tendsto (fun l ↦ (Δx l) ^ 2 * η l / (2 * EMax * τ l)) F (𝓝 ν) ∧
        Tendsto (fun l ↦ (Δy l) ^ 2 * β l / (2 * τ l)) F (𝓝 lam) := Iff.rfl

/-- Existence of a sequential lattice-to-continuum scaling regime along `atTop` (satisfying
`θ k + η k ≤ 1`) for arbitrary positive macroscopic parameters `EMax`, `D`, `ν`, and `lam`. -/
theorem exists_continuumScalingRegime {EMax D ν lam : ℝ}
    (hEMax : 0 < EMax) (hD : 0 < D) (hν : 0 < ν) (hlam : 0 < lam) :
    ∃ τ Δx Δy θ η β : ℕ → ℝ,
      IsContinuumScalingRegime atTop τ Δx Δy θ η β EMax D ν lam ∧ ∀ k : ℕ, θ k + η k ≤ 1 := by
  let M : ℝ := max (D + ν * EMax) lam
  have hsumM : D + ν * EMax ≤ M := le_max_left _ _
  have hDM : D ≤ M := (lt_add_of_pos_right D (mul_pos hν hEMax)).le.trans hsumM
  have hlamM : lam ≤ M := le_max_right _ _
  have hM : 0 < M := hD.trans_le hDM
  let h : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let τ : ℕ → ℝ := fun k ↦ (h k) ^ 2 / (2 * M)
  have hh_pos : ∀ k : ℕ, 0 < h k := fun _ ↦ by positivity
  have hh_lim : Tendsto h atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by simpa [τ] using (hh_lim.pow 2).div_const (2 * M)
  refine ⟨τ, h, h, fun _ ↦ D / M, fun _ ↦ ν * EMax / M, fun _ ↦ lam / M, ?_,
    fun _ ↦ by rw [← add_div]; exact (div_le_one hM).mpr hsumM⟩
  rw [isContinuumScalingRegime_iff]
  refine ⟨hEMax, hD, hν, hlam, ?_, hτ_lim, hh_lim, hh_lim,
    ⟨ν * EMax / M, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun k ↦ ⟨by have := hh_pos k; positivity,
      hh_pos k, hh_pos k, by positivity, (div_le_one hM).mpr hDM, by positivity,
      (div_le_one hM).mpr hlamM, by positivity⟩
  · exact tendsto_const_nhds.congr fun k ↦ by
      have := (hh_pos k).ne'; have := hM.ne'; dsimp only [τ]; field_simp
  · exact tendsto_const_nhds.congr fun k ↦ by
      have := (hh_pos k).ne'; have := hM.ne'; have := hEMax.ne'; dsimp only [τ]; field_simp
  · exact tendsto_const_nhds.congr fun k ↦ by
      have := (hh_pos k).ne'; have := hM.ne'; dsimp only [τ]; field_simp

end ScalingRegime

/-! ### 2. Continuum-Evaluated 9-Point Master Operator and Taylor Jet Identities -/

section MasterOperator

/-- Fundamental positive-part decomposition `max 0 a - max 0 (-a) = a` on `ℝ`. -/
theorem posPart_sub_posPart_neg (a : ℝ) : max 0 a - max 0 (-a) = a := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_right ha, max_eq_left (neg_nonpos.mpr ha), sub_zero]
  · rw [max_eq_left ha, max_eq_right (neg_nonneg.mpr ha), zero_sub, neg_neg]

/-- Non-expansiveness (1-Lipschitz bound) of the positive-part map `a ↦ max 0 a` on `ℝ`. -/
theorem abs_posPart_sub_posPart_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, sub_zero, abs_of_nonneg ha]
    exact le_trans (by linarith) (le_abs_self (a - b))
  · rw [max_eq_left ha, max_eq_right hb, zero_sub, abs_neg, abs_of_nonneg hb]
    exact le_trans (by linarith) (neg_le_abs (a - b))
  · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg (a - b)

/-- Three-point spatial motility and haptotaxis stencil at position `x`. -/
def contSpatialStencil (Δx θ η EMax μy : ℝ) (Et f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (x + Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x + Δx))) +
    f (x - Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x - Δx))) +
    f x * (1 - θ - η * μy / (2 * EMax) *
      (max 0 (Et (x + Δx) - Et x) + max 0 (Et (x - Δx) - Et x)))

/-- Definitional unfolding of `contSpatialStencil`. -/
theorem contSpatialStencil_def (Δx θ η EMax μy : ℝ) (Et f : ℝ → ℝ) :
    contSpatialStencil Δx θ η EMax μy Et f = fun x ↦
      f (x + Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x + Δx))) +
        f (x - Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x - Δx))) +
        f x * (1 - θ - η * μy / (2 * EMax) *
          (max 0 (Et (x + Δx) - Et x) + max 0 (Et (x - Δx) - Et x))) := by rfl

/-- Pointwise evaluation formula for `contSpatialStencil`. -/
@[simp, grind =]
theorem contSpatialStencil_apply (Δx θ η EMax μy : ℝ) (Et f : ℝ → ℝ) (x : ℝ) :
    contSpatialStencil Δx θ η EMax μy Et f x =
      f (x + Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x + Δx))) +
        f (x - Δx) * (θ / 2 + η * μy / (2 * EMax) * max 0 (Et x - Et (x - Δx))) +
        f x * (1 - θ - η * μy / (2 * EMax) *
          (max 0 (Et (x + Δx) - Et x) + max 0 (Et (x - Δx) - Et x))) := by rfl

/-- Continuum-evaluated 9-point right-hand side of the cell population master equation at
`(t, x, y)` for step sizes `(τ, Δx, Δy)` and transition weights `(θ, η, β)`. -/
def contMasterRHS (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ) : ℝ :=
  n t (x + Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
    n t (x - Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
    n t (x + Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
    n t (x - Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
    n t x (y + Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
      (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
    n t x (y - Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
      (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
    n t (x + Δx) y * ((1 - β) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
    n t (x - Δx) y * ((1 - β) * (1 + τ * Rval) *
      (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
    n t x y * ((1 - β) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
      (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x))))

/-- Definitional unfolding of `contMasterRHS`. -/
theorem contMasterRHS_def (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) :
    contMasterRHS τ Δx Δy θ η β EMax μ Rval n E = fun t x y ↦
      n t (x + Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t (x + Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t x (y + Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
        n t x (y - Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
        n t (x + Δx) y * ((1 - β) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) y * ((1 - β) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t x y * ((1 - β) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) := by rfl

/-- Pointwise evaluation formula for `contMasterRHS`. -/
@[simp, grind =]
theorem contMasterRHS_apply (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ) :
    contMasterRHS τ Δx Δy θ η β EMax μ Rval n E t x y =
      n t (x + Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) (y + Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t (x + Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) (y - Δy) * ((β / 2) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t x (y + Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
        n t x (y - Δy) * ((β / 2) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) +
        n t (x + Δx) y * ((1 - β) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x + Δx)))) +
        n t (x - Δx) y * ((1 - β) * (1 + τ * Rval) *
          (θ / 2 + η * μ y / (2 * EMax) * max 0 (E t x - E t (x - Δx)))) +
        n t x y * ((1 - β) * (1 + τ * Rval) * (1 - θ - η * μ y / (2 * EMax) *
          (max 0 (E t (x + Δx) - E t x) + max 0 (E t (x - Δx) - E t x)))) := by rfl

/-- Exact tensor-product factorization of `contMasterRHS` into `(1 + τ * Rval)` times the
3-point `y`-mutation stencil applied to the 3-point `x`-motility/haptotaxis stencil. -/
theorem contMasterRHS_factor_eq (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ) :
    contMasterRHS τ Δx Δy θ η β EMax μ Rval n E t x y =
      (1 + τ * Rval) *
        ((β / 2) * contSpatialStencil Δx θ η EMax (μ y) (E t) (fun x' ↦ n t x' (y + Δy)) x +
          (β / 2) * contSpatialStencil Δx θ η EMax (μ y) (E t) (fun x' ↦ n t x' (y - Δy)) x +
          (1 - β) * contSpatialStencil Δx θ η EMax (μ y) (E t) (fun x' ↦ n t x' y) x) := by
  simp only [contMasterRHS_apply, contSpatialStencil_apply]; ring

/-- Exact algebraic decomposition of `contSpatialStencil` into central second differences and
symmetric first differences via `max 0 a - max 0 (-a) = a`. -/
private theorem contSpatialStencil_sub_self_eq (Δx θ η EMax μy : ℝ) (Et f : ℝ → ℝ) (x : ℝ) :
    contSpatialStencil Δx θ η EMax μy Et f x - f x =
      (θ / 2) * (f (x + Δx) + f (x - Δx) - 2 * f x) -
        (η * μy / (2 * EMax)) * f x * (Et (x + Δx) + Et (x - Δx) - 2 * Et x) +
        (η * μy / (2 * EMax)) * ((f (x + Δx) - f (x - Δx)) / 2) *
          (max 0 (Et x - Et (x + Δx)) - max 0 (Et x - Et (x - Δx))) +
        (η * μy / (4 * EMax)) * (f (x + Δx) + f (x - Δx) - 2 * f x) *
          (max 0 (Et x - Et (x + Δx)) + max 0 (Et x - Et (x - Δx))) := by
  have hp : max 0 (Et (x + Δx) - Et x) = max 0 (Et x - Et (x + Δx)) - (Et x - Et (x + Δx)) := by
    have h := posPart_sub_posPart_neg (Et x - Et (x + Δx))
    rw [show -(Et x - Et (x + Δx)) = Et (x + Δx) - Et x by ring] at h; linarith
  have hm : max 0 (Et (x - Δx) - Et x) = max 0 (Et x - Et (x - Δx)) - (Et x - Et (x - Δx)) := by
    have h := posPart_sub_posPart_neg (Et x - Et (x - Δx))
    rw [show -(Et x - Et (x - Δx)) = Et (x - Δx) - Et x by ring] at h; linarith
  rw [contSpatialStencil_apply, hp, hm]; ring

/-- Identical cancellation of both the first-order phenotype derivative coefficient `ny` and the
mixed second-order coefficient `nxy` when `contMasterRHS` is evaluated on a second-order bivariate
Taylor polynomial centered at `(x, y)`. -/
theorem contMasterJet_dy_coeff_eq_zero (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (E : ℝ → ℝ → ℝ) (t x y n₀ nx ny nxx nyy nxy : ℝ) :
    contMasterRHS τ Δx Δy θ η β EMax μ Rval
        (fun _ x' y' ↦ n₀ + (x' - x) * nx + (y' - y) * ny +
          (x' - x) ^ 2 / 2 * nxx + (y' - y) ^ 2 / 2 * nyy + (x' - x) * (y' - y) * nxy) E t x y =
      contMasterRHS τ Δx Δy θ η β EMax μ Rval
        (fun _ x' y' ↦ n₀ + (x' - x) * nx +
          (x' - x) ^ 2 / 2 * nxx + (y' - y) ^ 2 / 2 * nyy) E t x y := by
  rw [contMasterRHS_factor_eq, contMasterRHS_factor_eq]
  simp only [contSpatialStencil_apply]; ring

/-- Exact closed-form algebraic evaluation of `contMasterRHS` on a second-order bivariate Taylor
polynomial centered at `(x, y)` after applying `max 0 a - max 0 (-a) = a`. -/
theorem contMasterJet_eval_eq (τ Δx Δy θ η β EMax : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (E : ℝ → ℝ → ℝ) (t x y n₀ nx ny nxx nyy nxy : ℝ) :
    contMasterRHS τ Δx Δy θ η β EMax μ Rval
        (fun _ x' y' ↦ n₀ + (x' - x) * nx + (y' - y) * ny +
          (x' - x) ^ 2 / 2 * nxx + (y' - y) ^ 2 / 2 * nyy + (x' - x) * (y' - y) * nxy) E t x y =
      (1 + τ * Rval) *
        (n₀ * (1 - η * μ y / (2 * EMax) * (E t (x + Δx) + E t (x - Δx) - 2 * E t x)) +
          Δx * nx * (η * μ y / (2 * EMax) *
            (max 0 (E t x - E t (x + Δx)) - max 0 (E t x - E t (x - Δx)))) +
          Δx ^ 2 / 2 * nxx * (θ + η * μ y / (2 * EMax) *
            (max 0 (E t x - E t (x + Δx)) + max 0 (E t x - E t (x - Δx)))) +
          Δy ^ 2 / 2 * nyy * β *
            (1 - η * μ y / (2 * EMax) * (E t (x + Δx) + E t (x - Δx) - 2 * E t x))) := by
  rw [contMasterJet_dy_coeff_eq_zero, contMasterRHS_factor_eq]
  have h1 := eq_add_of_sub_eq (contSpatialStencil_sub_self_eq Δx θ η EMax (μ y) (E t)
    (fun x' ↦ n₀ + (x' - x) * nx + (x' - x) ^ 2 / 2 * nxx + (y + Δy - y) ^ 2 / 2 * nyy) x)
  have h2 := eq_add_of_sub_eq (contSpatialStencil_sub_self_eq Δx θ η EMax (μ y) (E t)
    (fun x' ↦ n₀ + (x' - x) * nx + (x' - x) ^ 2 / 2 * nxx + (y - Δy - y) ^ 2 / 2 * nyy) x)
  have h3 := eq_add_of_sub_eq (contSpatialStencil_sub_self_eq Δx θ η EMax (μ y) (E t)
    (fun x' ↦ n₀ + (x' - x) * nx + (x' - x) ^ 2 / 2 * nxx + (y - y) ^ 2 / 2 * nyy) x)
  rw [h1, h2, h3]; ring

/-- Concrete witness satisfying `IsContinuumScalingRegime`, `IsHaptotacticSensitivity`,
`IsContinuumZeroFluxBC`, and `IsContinuumInitialBounds` on which the uncancelled `∂_y n` drift
term converges to `-haptotaxisSensitivityCoeff ν μ y * deriv (E t) x * deriv (n t x) y ≠ 0`. -/
theorem der5_spurious_dy_term_limit_counterexample :
    ∃ (τ Δx Δy θ η β : ℕ → ℝ) (EMax D ν lam : ℝ) (μ : ℝ → ℝ)
      (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ),
      IsContinuumScalingRegime atTop τ Δx Δy θ η β EMax D ν lam ∧
        (∀ k : ℕ, θ k + η k ≤ 1) ∧ IsHaptotacticSensitivity 1 μ ∧
        IsContinuumZeroFluxBC 1 n ∧ IsContinuumInitialBounds 1 1 EMax n E ∧
        y ∈ Set.Ioo (0 : ℝ) 1 ∧ ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) ∧
        ContDiff ℝ 2 (E t) ∧
        Tendsto
          (fun k ↦ -(β k * Δy k * Δx k / τ k) * (η k * μ y / (2 * EMax)) *
            deriv (E t) x * deriv (n t x) y)
          atTop
          (𝓝 (-haptotaxisSensitivityCoeff ν μ y * deriv (E t) x * deriv (n t x) y)) ∧
        -haptotaxisSensitivityCoeff ν μ y * deriv (E t) x * deriv (n t x) y ≠ 0 := by
  let Δx : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  let τ : ℕ → ℝ := fun k ↦ (Δx k) ^ 2 / 4
  let μ : ℝ → ℝ := fun y ↦ y ^ 2
  let n : ℝ → ℝ → ℝ → ℝ := fun _ x y ↦ Real.exp (-(x ^ 2)) * (3 * y ^ 2 - 2 * y ^ 3)
  let E : ℝ → ℝ → ℝ := fun _ x ↦ (Real.sin x + 1) / 2
  have hΔx_pos : ∀ k : ℕ, 0 < Δx k := fun _ ↦ by positivity
  have hΔx_lim : Tendsto Δx atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      dsimp only [Δx, Function.comp_apply]; push_cast; ring
  have hτ_lim : Tendsto τ atTop (𝓝 0) := by simpa [τ] using (hΔx_lim.pow 2).div_const (4 : ℝ)
  have hscale : IsContinuumScalingRegime atTop τ Δx Δx (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 2)
      (fun _ ↦ 1) 1 1 1 2 := by
    rw [isContinuumScalingRegime_iff]
    refine ⟨one_pos, one_pos, one_pos, two_pos, ?_, hτ_lim, hΔx_lim, hΔx_lim,
      ⟨1 / 2, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩, ?_, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun k ↦ by
        have hk := hΔx_pos k
        exact ⟨by positivity, hk, hk, by norm_num, by norm_num, zero_le_one, le_rfl, by norm_num⟩
    · exact tendsto_const_nhds.congr fun k ↦ by
        have hk := (hΔx_pos k).ne'; dsimp only [τ]; field_simp; ring
    · exact tendsto_const_nhds.congr fun k ↦ by
        have hk := (hΔx_pos k).ne'; dsimp only [τ]; field_simp; ring
    · exact tendsto_const_nhds.congr fun k ↦ by
        have hk := (hΔx_pos k).ne'; dsimp only [τ]; field_simp; ring
  have hbc : IsContinuumZeroFluxBC 1 n := by
    rw [isContinuumZeroFluxBC_iff]; refine ⟨one_pos, fun t _ x ↦ ?_⟩
    have hd : ∀ y₀ : ℝ, HasDerivAt (fun y ↦ n t x y)
        (Real.exp (-(x ^ 2)) * (3 * (2 * y₀ ^ 1) - 2 * (3 * y₀ ^ 2))) y₀ := fun y₀ ↦
      (((hasDerivAt_pow 2 y₀).const_mul 3).fun_sub
        ((hasDerivAt_pow 3 y₀).const_mul 2)).const_mul (Real.exp (-(x ^ 2)))
    exact ⟨by convert (hd 0).hasDerivWithinAt (s := Set.Icc 0 1) using 1; ring,
      by convert (hd 1).hasDerivWithinAt (s := Set.Icc 0 1) using 1; ring⟩
  have hib : IsContinuumInitialBounds 1 1 1 n E := by
    rw [isContinuumInitialBounds_iff]
    refine ⟨one_pos, one_pos, one_pos, fun x ↦ ?_,
      fun x ↦ by dsimp only [E]; linarith [Real.sin_le_one x]⟩
    have hcont : Continuous (fun y : ℝ ↦ n 0 x y) := by dsimp only [n]; fun_prop
    refine ⟨hcont.intervalIntegrable 0 1, ?_⟩
    have hle : ∀ y ∈ Set.Icc (0 : ℝ) 1, n 0 x y ≤ 1 := fun y hy ↦ by
      dsimp only [n]
      have hexp : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hpoly : 3 * y ^ 2 - 2 * y ^ 3 ≤ 1 := by
        have : 1 - (3 * y ^ 2 - 2 * y ^ 3) = (1 - y) ^ 2 * (1 + 2 * y) := by ring
        nlinarith [sq_nonneg (1 - y), hy.1]
      nlinarith [Real.exp_pos (-(x ^ 2)), hy.1, hy.2]
    exact (intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      intervalIntegrable_const hle).trans_eq (by simp)
  have hdE : deriv (E 0) 0 = 1 / 2 := by
    have h : HasDerivAt (E 0) ((Real.cos 0 + 0) / 2) 0 :=
      ((Real.hasDerivAt_sin 0).add (hasDerivAt_const 0 (1 : ℝ))).div_const 2
    rw [h.deriv, Real.cos_zero]; ring
  have hdn : deriv (n 0 0) (1 / 2) = 3 / 2 := by
    have h : HasDerivAt (n 0 0)
        (Real.exp (-(0 ^ 2)) * (3 * (2 * (1 / 2 : ℝ) ^ 1) - 2 * (3 * (1 / 2 : ℝ) ^ 2)))
        (1 / 2) :=
      (((hasDerivAt_pow 2 (1 / 2 : ℝ)).const_mul 3).fun_sub
        ((hasDerivAt_pow 3 (1 / 2 : ℝ)).const_mul 2)).const_mul (Real.exp (-(0 ^ 2)))
    rw [h.deriv]; norm_num
  refine ⟨τ, Δx, Δx, fun _ ↦ 1 / 2, fun _ ↦ 1 / 2, fun _ ↦ 1, 1, 1, 1, 2, μ, n, E, 0, 0, 1 / 2,
    hscale, fun _ ↦ by norm_num, isHaptotacticSensitivity_sq_witness, hbc, hib, by norm_num,
    by dsimp only [n]; fun_prop, by dsimp only [E]; fun_prop, ?_, ?_⟩
  · exact tendsto_const_nhds.congr fun k ↦ by
      have hk := (hΔx_pos k).ne'; rw [haptotaxisSensitivityCoeff_apply]; dsimp only [τ, μ]
      field_simp; ring
  · rw [haptotaxisSensitivityCoeff_apply, hdE, hdn]; dsimp only [μ]; norm_num

end MasterOperator

/-! ### 3. Continuum Limit Theorem for the Cell Population PIDE -/

section CellPideLimit

/-- Parametric regularity: if `F : ℝ × ℝ → ℝ` is `C²` at `(x, y)`, then both its first and second
partial derivatives in the first coordinate are continuous at `(x, y)`. -/
private theorem continuousAt_partials_fst_of_contDiffAt_two {F : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : ContDiffAt ℝ 2 F (x, y)) :
    ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun w ↦ F (w, q.2)) q.1) (x, y) ∧
      ContinuousAt (fun q : ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun w ↦ F (w, q.2)) z) q.1) (x, y) := by
  have hswap : ContDiff ℝ 2 (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hG : ContDiffAt ℝ 2 (fun r : ℝ × ℝ ↦ F (r.2, r.1)) (y, x) :=
    hF.comp (y, x) hswap.contDiffAt
  have hG₁ : ContDiffAt ℝ 1 (fun r : ℝ × ℝ ↦ deriv (fun w ↦ F (w, r.1)) r.2) (y, x) := by
    simpa only [fderiv_apply_one_eq_deriv] using
      hG.fderiv_snd_apply (m := 1) (by norm_num) (1 : ℝ)
  have hG₂ : ContDiffAt ℝ 0
      (fun r : ℝ × ℝ ↦ deriv (fun z ↦ deriv (fun w ↦ F (w, r.1)) z) r.2) (y, x) := by
    simpa only [fderiv_apply_one_eq_deriv] using
      hG₁.fderiv_snd_apply (m := 0) (by norm_num) (1 : ℝ)
  exact ⟨hG₁.continuousAt.comp_of_eq continuous_swap.continuousAt rfl,
    hG₂.continuousAt.comp_of_eq continuous_swap.continuousAt rfl⟩

/-- Local horizontal `C²` slice regularity on `[x - h, x + h]` from `ContDiffAt ℝ 2 F (x, y)`. -/
private theorem exists_radius_slice_contDiffAt_two {F : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : ContDiffAt ℝ 2 F (x, y)) :
    ∃ r > 0, ∀ {h y' : ℝ}, 0 < h → h < r → |y' - y| < r →
      ∀ u ∈ Set.Icc (x - h) (x + h), ContDiffAt ℝ 2 (fun w ↦ F (w, y')) u := by
  obtain ⟨r, hr, hrF⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by simp))
  refine ⟨r, hr, fun {h y'} _ hh hy' u hu ↦ ?_⟩
  have hud : |u - x| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hq : dist (u, y') (x, y) < r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (lt_of_le_of_lt hud hh) hy'
  exact (hrF hq).comp u (contDiffAt_id.prodMk contDiffAt_const)

/-- Parametric symmetric first-difference limit in the first variable for `C²` `F : ℝ × ℝ → ℝ`. -/
private theorem tendsto_param_symm_diff_fst {ι : Type*} {l : Filter ι} {F : ℝ × ℝ → ℝ} {x y : ℝ}
    (hF : ContDiffAt ℝ 2 F (x, y)) {h ySeq : ι → ℝ}
    (hh_pos : ∀ᶠ i in l, 0 < h i) (hh_lim : Tendsto h l (𝓝 0)) (hy_lim : Tendsto ySeq l (𝓝 y)) :
    Tendsto (fun i ↦ (F (x + h i, ySeq i) - F (x - h i, ySeq i)) / (2 * h i)) l
      (𝓝 (deriv (fun w ↦ F (w, y)) x)) := by
  obtain ⟨r, hr, hslice⟩ := exists_radius_slice_contDiffAt_two hF
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδFx⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_partials_fst_of_contDiffAt_two hF).1 ε hε
  let δ : ℝ := min r δ₀
  have hδ : 0 < δ := lt_min hr hδ₀
  filter_upwards [hh_pos, Metric.tendsto_nhds.mp hh_lim δ hδ,
    Metric.tendsto_nhds.mp hy_lim δ hδ] with i hhi hhd hyd
  have hhi_lt : h i < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hhi] at hhd
  have hyd_lt : |ySeq i - y| < δ := by rwa [Real.dist_eq] at hyd
  have hφ := hslice hhi (hhi_lt.trans_le (min_le_left r δ₀)) (hyd_lt.trans_le (min_le_left r δ₀))
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope (fun w ↦ F (w, ySeq i)) (by linarith)
    (fun u hu ↦ (hφ u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hφ u ⟨hu.1.le, hu.2.le⟩).differentiableAt (by norm_num)).differentiableWithinAt)
  rw [show x + h i - (x - h i) = 2 * h i by ring] at hslope; rw [← hslope]
  have hξd : |ξ - x| < δ :=
    (abs_sub_lt_iff.mpr ⟨by linarith [hξ.2], by linarith [hξ.1]⟩).trans hhi_lt
  have hdist : dist (ξ, ySeq i) (x, y) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hξd.trans_le (min_le_right r δ₀)) (hyd_lt.trans_le (min_le_right r δ₀))
  exact hδFx hdist

/-- Parametric second central-difference limit in the first variable for `C²` `F : ℝ × ℝ → ℝ`,
proved via Cauchy's and Lagrange's Mean Value Theorems. -/
private theorem tendsto_param_second_diff_fst {ι : Type*} {l : Filter ι} {F : ℝ × ℝ → ℝ}
    {x y : ℝ} (hF : ContDiffAt ℝ 2 F (x, y)) {h ySeq : ι → ℝ}
    (hh_pos : ∀ᶠ i in l, 0 < h i) (hh_lim : Tendsto h l (𝓝 0)) (hy_lim : Tendsto ySeq l (𝓝 y)) :
    Tendsto (fun i ↦ (F (x + h i, ySeq i) + F (x - h i, ySeq i) - 2 * F (x, ySeq i)) / (h i) ^ 2)
      l (𝓝 (deriv (fun z ↦ deriv (fun w ↦ F (w, y)) z) x)) := by
  obtain ⟨r, hr, hslice⟩ := exists_radius_slice_contDiffAt_two hF
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ₀, hδ₀, hδFxx⟩ :=
    Metric.continuousAt_iff.mp (continuousAt_partials_fst_of_contDiffAt_two hF).2 ε hε
  let δ : ℝ := min r δ₀
  have hδ : 0 < δ := lt_min hr hδ₀
  filter_upwards [hh_pos, Metric.tendsto_nhds.mp hh_lim δ hδ,
    Metric.tendsto_nhds.mp hy_lim δ hδ] with i hhi hhd hyd
  have hhi_lt : h i < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hhi] at hhd
  have hyd_lt : |ySeq i - y| < δ := by rwa [Real.dist_eq] at hyd
  let φ : ℝ → ℝ := fun w ↦ F (w, ySeq i)
  have hφ : ∀ u ∈ Set.Icc (x - h i) (x + h i), ContDiffAt ℝ 2 φ u :=
    hslice hhi (hhi_lt.trans_le (min_le_left r δ₀)) (hyd_lt.trans_le (min_le_left r δ₀))
  have hφ_diff : ∀ u ∈ Set.Icc (x - h i) (x + h i), DifferentiableAt ℝ φ u :=
    fun u hu ↦ (hφ u hu).differentiableAt (by norm_num)
  have hφ'_c1 : ∀ u ∈ Set.Icc (x - h i) (x + h i), ContDiffAt ℝ 1 (deriv φ) u :=
    fun u hu ↦ (hφ u hu).derivWithin (m := 1) (by norm_num)
  have hψ_cont : ContinuousOn (fun s ↦ φ (x + s) + φ (x - s)) (Set.Icc 0 (h i)) := fun s hs ↦
    ((hφ (x + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.comp
      (continuous_const.add continuous_id).continuousAt).continuousWithinAt.add
    ((hφ (x - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).continuousAt.comp
      (continuous_const.sub continuous_id).continuousAt).continuousWithinAt
  have hψ_der : ∀ s ∈ Set.Ioo 0 (h i), HasDerivAt (fun t ↦ φ (x + t) + φ (x - t))
      (deriv φ (x + s) - deriv φ (x - s)) s := fun s hs ↦ by
    have hp : HasDerivAt (fun t ↦ φ (x + t)) (deriv φ (x + s) * 1) s :=
      (hφ_diff (x + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt.comp s
        ((hasDerivAt_id s).const_add x)
    have hm : HasDerivAt (fun t ↦ φ (x - t)) (deriv φ (x - s) * (0 - 1)) s :=
      (hφ_diff (x - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivAt.comp s
        ((hasDerivAt_const s x).sub (hasDerivAt_id s))
    convert hp.fun_add hm using 1; ring
  obtain ⟨s, hs, hcauchy⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ φ (x + t) + φ (x - t)) (fun t ↦ deriv φ (x + t) - deriv φ (x - t)) hhi hψ_cont
    hψ_der (fun t ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
    fun t _ ↦ by simpa using hasDerivAt_pow 2 t
  obtain ⟨ξ, hξ, hlag⟩ := exists_deriv_eq_slope (deriv φ) (a := x - s) (b := x + s)
    (by linarith [hs.1])
    (fun u hu ↦ (hφ'_c1 u
      ⟨by linarith [hu.1, hs.2], by linarith [hu.2, hs.2]⟩).continuousAt.continuousWithinAt)
    (fun u hu ↦ ((hφ'_c1 u ⟨by linarith [hu.1, hs.2], by linarith [hu.2, hs.2]⟩).differentiableAt
      one_ne_zero).differentiableWithinAt)
  have hquot : (φ (x + h i) + φ (x - h i) - 2 * φ x) / (h i) ^ 2 = deriv (deriv φ) ξ := by
    have hs_ne : 2 * s ≠ 0 := by linarith [hs.1]
    have hh_ne : (h i) ^ 2 ≠ 0 := pow_ne_zero 2 hhi.ne'
    rw [show x + s - (x - s) = 2 * s by ring] at hlag
    have hds : deriv φ (x + s) - deriv φ (x - s) = deriv (deriv φ) ξ * (2 * s) := by
      rw [hlag]; exact (div_mul_cancel₀ _ hs_ne).symm
    simp only [add_zero, sub_zero, sq] at hcauchy
    apply (div_eq_iff hh_ne).mpr
    have hc : (h i * h i) * (deriv (deriv φ) ξ * (2 * s)) =
        (φ (x + h i) + φ (x - h i) - 2 * φ x) * (2 * s) := by
      rw [← hds]; linarith
    exact mul_right_cancel₀ hs_ne (by linarith)
  dsimp only [φ] at hquot ⊢; rw [hquot]
  have hξd : |ξ - x| < δ :=
    (abs_sub_lt_iff.mpr ⟨by linarith [hξ.2, hs.2], by linarith [hξ.1, hs.2]⟩).trans hhi_lt
  have hdist : dist (ξ, ySeq i) (x, y) < δ₀ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (hξd.trans_le (min_le_right r δ₀)) (hyd_lt.trans_le (min_le_right r δ₀))
  exact hδFxx hdist

/-- One-dimensional second central-difference limit for a `C²` function `g : ℝ → ℝ`. -/
private theorem tendsto_second_diff_1d {ι : Type*} {l : Filter ι} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) {h : ι → ℝ} (hh_pos : ∀ᶠ i in l, 0 < h i)
    (hh_lim : Tendsto h l (𝓝 0)) :
    Tendsto (fun i ↦ (g (x + h i) + g (x - h i) - 2 * g x) / (h i) ^ 2) l
      (𝓝 (deriv (deriv g) x)) :=
  tendsto_param_second_diff_fst (F := fun q : ℝ × ℝ ↦ g q.1) (y := 0)
    (hg.comp (x, 0) contDiffAt_fst) hh_pos hh_lim tendsto_const_nhds

/-- Positive-part difference quotient `(max 0 (g x - g (x + h)) - max 0 (g x - g (x - h))) / h`
converges to `-deriv g x` whenever `g` is differentiable at `x` and `h → 0⁺`. -/
private theorem tendsto_posPart_diffQuot {ι : Type*} {l : Filter ι} {g : ℝ → ℝ} {x : ℝ}
    (hg : DifferentiableAt ℝ g x) {h : ι → ℝ} (hh_pos : ∀ᶠ i in l, 0 < h i)
    (hh_lim : Tendsto h l (𝓝 0)) :
    Tendsto (fun i ↦ (max 0 (g x - g (x + h i)) - max 0 (g x - g (x - h i))) / h i) l
      (𝓝 (-deriv g x)) := by
  have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hg.hasDerivAt
  have h1 : Tendsto (fun i ↦ (g (x + h i) - g x - h i * deriv g x) / h i) l (𝓝 0) := by
    have hc := (hsl.comp (tendsto_nhdsWithin_iff.mpr ⟨hh_lim, hh_pos.mono fun _ hi ↦ hi.ne'⟩)).sub
      (tendsto_const_nhds (x := deriv g x))
    rw [sub_self] at hc
    refine hc.congr' (hh_pos.mono fun i hi ↦ ?_)
    simp only [Function.comp_apply, smul_eq_mul]; field_simp [hi.ne']
  have h2 : Tendsto (fun i ↦ (g (x - h i) - g x - (-h i) * deriv g x) / h i) l (𝓝 0) := by
    have hc := (hsl.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using hh_lim.neg,
      hh_pos.mono fun _ hi ↦ neg_ne_zero.mpr hi.ne'⟩)).sub (tendsto_const_nhds (x := deriv g x))
    rw [sub_self] at hc
    refine (hc.neg.congr' (hh_pos.mono fun i hi ↦ ?_)).trans_eq (by simp)
    have hnh : -h i ≠ 0 := neg_ne_zero.mpr hi.ne'
    simp only [Function.comp_apply, smul_eq_mul, sub_eq_add_neg]; field_simp [hi.ne', hnh]; ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using h1.norm.add h2.norm)
  filter_upwards [hh_pos] with i hi
  have hm1 : max 0 (-h i * deriv g x) = h i * max 0 (-deriv g x) := by
    rw [show -h i * deriv g x = h i * (-deriv g x) by ring,
      mul_max_of_nonneg 0 (-deriv g x) hi.le, mul_zero]
  have hm2 : max 0 (h i * deriv g x) = h i * max 0 (deriv g x) := by
    rw [mul_max_of_nonneg 0 (deriv g x) hi.le, mul_zero]
  have hlin : (max 0 (-h i * deriv g x) - max 0 (h i * deriv g x)) / h i = -deriv g x := by
    rw [hm1, hm2, ← mul_sub, show max 0 (-deriv g x) - max 0 (deriv g x) = -deriv g x from
      by simpa using posPart_sub_posPart_neg (-deriv g x)]
    exact mul_div_cancel_left₀ (-deriv g x) hi.ne'
  simp only [Real.norm_eq_abs]
  rw [← hlin, ← sub_div, abs_div, abs_of_pos hi, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hi.le
  rw [show (max 0 (g x - g (x + h i)) - max 0 (g x - g (x - h i))) -
      (max 0 (-h i * deriv g x) - max 0 (h i * deriv g x)) =
    (max 0 (g x - g (x + h i)) - max 0 (-h i * deriv g x)) -
      (max 0 (g x - g (x - h i)) - max 0 (h i * deriv g x)) by ring]
  refine (abs_sub _ _).trans ((add_le_add (abs_posPart_sub_posPart_le _ _)
    (abs_posPart_sub_posPart_le _ _)).trans_eq ?_)
  rw [← abs_neg ((g x - g (x + h i)) - (-h i * deriv g x)),
    ← abs_neg ((g x - g (x - h i)) - (h i * deriv g x))]; ring_nf

/-- Parametric spatial stencil difference-quotient limit along any phenotype path `ySeq → y`. -/
private theorem tendsto_contSpatialStencil_diffQuot {ι : Type*} {F : Filter ι}
    {τ Δx Δy θ η β : ι → ℝ} {EMax D ν lam : ℝ}
    (hscale : IsContinuumScalingRegime F τ Δx Δy θ η β EMax D ν lam)
    (μ : ℝ → ℝ) (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ)
    (hn : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) (x, y)) (hE : ContDiffAt ℝ 2 (E t) x)
    {ySeq : ι → ℝ} (hy_lim : Tendsto ySeq F (𝓝 y)) :
    Tendsto
      (fun l ↦ (contSpatialStencil (Δx l) (θ l) (η l) EMax (μ y) (E t)
        (fun x' ↦ n t x' (ySeq l)) x - n t x (ySeq l)) / τ l) F
      (𝓝 (D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
        haptotaxisSensitivityCoeff ν μ y *
          (n t x y * deriv (fun z ↦ deriv (fun w ↦ E t w) z) x +
            deriv (fun z ↦ n t z y) x * deriv (E t) x))) := by
  rw [isContinuumScalingRegime_iff] at hscale
  rcases hscale with ⟨hEMax, _, _, _, hstep, _, hΔx, _, _, hD_lim, hν_lim, _⟩
  have hτ_pos : ∀ᶠ l in F, 0 < τ l := hstep.mono fun _ h ↦ h.1
  have hΔx_pos : ∀ᶠ l in F, 0 < Δx l := hstep.mono fun _ h ↦ h.2.1
  have hn_xx := tendsto_param_second_diff_fst hn hΔx_pos hΔx hy_lim
  have hn_x := tendsto_param_symm_diff_fst hn hΔx_pos hΔx hy_lim
  have hn_0 : Tendsto (fun l ↦ n t x (ySeq l)) F (𝓝 (n t x y)) :=
    hn.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hy_lim)
  have hp_sum : Tendsto (fun l ↦ max 0 (E t x - E t (x + Δx l)) +
      max 0 (E t x - E t (x - Δx l))) F (𝓝 0) := by
    have he_p : Tendsto (fun l ↦ E t (x + Δx l)) F (𝓝 (E t x)) :=
      hE.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := x)).add hΔx)
    have he_m : Tendsto (fun l ↦ E t (x - Δx l)) F (𝓝 (E t x)) :=
      hE.continuousAt.tendsto.comp (by simpa using (tendsto_const_nhds (x := x)).sub hΔx)
    simpa using
      ((tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := E t x)).sub he_p)).add
      ((tendsto_const_nhds (x := (0 : ℝ))).max ((tendsto_const_nhds (x := E t x)).sub he_m))
  have hcomb := (((hD_lim.mul hn_xx).sub (((hν_lim.mul_const (μ y)).mul hn_0).mul
      (tendsto_second_diff_1d hE hΔx_pos hΔx))).add
      (((hν_lim.mul_const (μ y)).mul hn_x).mul
        (tendsto_posPart_diffQuot (hE.differentiableAt (by norm_num)) hΔx_pos hΔx))).add
    (show Tendsto (fun l ↦ (1 / 2 : ℝ) * ((Δx l) ^ 2 * η l / (2 * EMax * τ l)) * μ y *
      ((n t (x + Δx l) (ySeq l) + n t (x - Δx l) (ySeq l) - 2 * n t x (ySeq l)) / (Δx l) ^ 2) *
      (max 0 (E t x - E t (x + Δx l)) + max 0 (E t x - E t (x - Δx l)))) F (𝓝 0) from
      by simpa using ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hν_lim).mul_const
        (μ y)).mul hn_xx).mul hp_sum)
  rw [show D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
      ν * μ y * n t x y * deriv (deriv (E t)) x +
      ν * μ y * deriv (fun z ↦ n t z y) x * (-deriv (E t) x) + 0 =
      D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
        haptotaxisSensitivityCoeff ν μ y *
          (n t x y * deriv (fun z ↦ deriv (fun w ↦ E t w) z) x +
            deriv (fun z ↦ n t z y) x * deriv (E t) x) by
    rw [haptotaxisSensitivityCoeff_apply]; ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [hτ_pos, hΔx_pos] with l hτl hΔxl
  rw [contSpatialStencil_sub_self_eq]
  have := hτl.ne'; have := hΔxl.ne'; have := hEMax.ne'
  field_simp; ring

/-- Rigorous continuum limit for the 9-point cell population master operator: under
`IsContinuumScalingRegime`, if `(x', y') ↦ n t x' y'` is `C²` at `(x, y)` and `E t` is `C²` at
`x`, then `(contMasterRHS ... - n t x y) / τ l` converges to the expanded PIDE operator. -/
theorem tendsto_contMasterDiffQuot {ι : Type*} {F : Filter ι}
    {τ Δx Δy θ η β : ι → ℝ} {EMax D ν lam : ℝ}
    (hscale : IsContinuumScalingRegime F τ Δx Δy θ η β EMax D ν lam)
    (μ : ℝ → ℝ) (Rval : ℝ) (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ)
    (hn : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) (x, y)) (hE : ContDiffAt ℝ 2 (E t) x) :
    Tendsto
      (fun l ↦ (contMasterRHS (τ l) (Δx l) (Δy l) (θ l) (η l) (β l)
        EMax μ Rval n E t x y - n t x y) / τ l) F
      (𝓝 (D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
        haptotaxisSensitivityCoeff ν μ y *
          (n t x y * deriv (fun z ↦ deriv (fun w ↦ E t w) z) x +
            deriv (fun z ↦ n t z y) x * deriv (E t) x) +
        Rval * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y)) := by
  rcases (isContinuumScalingRegime_iff F τ Δx Δy θ η β EMax D ν lam).mp hscale with
    ⟨_, _, _, _, hstep, hτ, _, hΔy, _, _, _, hlam_lim⟩
  have hτ_pos : ∀ᶠ l in F, 0 < τ l := hstep.mono fun _ h ↦ h.1
  have hΔy_pos : ∀ᶠ l in F, 0 < Δy l := hstep.mono fun _ h ↦ h.2.2.1
  have hβ_bdd : ∀ᶠ l in F, 0 ≤ β l ∧ β l ≤ 1 :=
    hstep.mono fun _ h ↦ ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩
  let S : ι → ℝ → ℝ := fun l y' ↦
    contSpatialStencil (Δx l) (θ l) (η l) EMax (μ y) (E t) (fun x' ↦ n t x' y') x
  let K : ι → ℝ → ℝ := fun l y' ↦ S l y' - n t x y'
  let P : ι → ℝ := fun l ↦
    (β l / 2) * S l (y + Δy l) + (β l / 2) * S l (y - Δy l) + (1 - β l) * S l y
  let Lx : ℝ := D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
    haptotaxisSensitivityCoeff ν μ y *
      (n t x y * deriv (fun z ↦ deriv (fun w ↦ E t w) z) x +
        deriv (fun z ↦ n t z y) x * deriv (E t) x)
  have hK₀ : Tendsto (fun l ↦ K l y / τ l) F (𝓝 Lx) :=
    tendsto_contSpatialStencil_diffQuot hscale μ n E t x y hn hE tendsto_const_nhds
  have hK_p : Tendsto (fun l ↦ K l (y + Δy l) / τ l) F (𝓝 Lx) :=
    tendsto_contSpatialStencil_diffQuot hscale μ n E t x y hn hE
      (by simpa using (tendsto_const_nhds (x := y)).add hΔy)
  have hK_m : Tendsto (fun l ↦ K l (y - Δy l) / τ l) F (𝓝 Lx) :=
    tendsto_contSpatialStencil_diffQuot hscale μ n E t x y hn hE
      (by simpa using (tendsto_const_nhds (x := y)).sub hΔy)
  have hcross : Tendsto
      (fun l ↦ (β l / 2) * (K l (y + Δy l) / τ l + K l (y - Δy l) / τ l - 2 * (K l y / τ l)))
      F (𝓝 0) := by
    have hd : Tendsto
        (fun l ↦ K l (y + Δy l) / τ l + K l (y - Δy l) / τ l - 2 * (K l y / τ l)) F (𝓝 0) := by
      simpa [sub_eq_zero, two_mul] using (hK_p.add hK_m).sub (hK₀.const_mul 2)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using hd.norm)
    filter_upwards [hβ_bdd] with l hβl
    simp only [sub_zero, Real.norm_eq_abs]; rw [abs_mul, abs_of_nonneg (by linarith [hβl.1])]
    have habs := abs_nonneg (K l (y + Δy l) / τ l + K l (y - Δy l) / τ l - 2 * (K l y / τ l))
    nlinarith [hβl.2]
  have hny_c2 : ContDiffAt ℝ 2 (fun u ↦ n t x u) y :=
    hn.comp y (contDiffAt_const.prodMk contDiffAt_id)
  have hy_diff : Tendsto
      (fun l ↦ ((Δy l) ^ 2 * β l / (2 * τ l)) *
        ((n t x (y + Δy l) + n t x (y - Δy l) - 2 * n t x y) / (Δy l) ^ 2))
      F (𝓝 (lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y)) :=
    hlam_lim.mul (tendsto_second_diff_1d hny_c2 hΔy_pos hΔy)
  have hP_quot : Tendsto (fun l ↦ (P l - n t x y) / τ l) F
      (𝓝 (Lx + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y)) := by
    have hs := (hK₀.add hcross).add hy_diff; rw [add_zero] at hs
    refine hs.congr' ?_
    filter_upwards [hτ_pos, hΔy_pos] with l hτl hΔyl
    have := hτl.ne'; have := hΔyl.ne'; dsimp only [P, K]; field_simp; ring
  have hP_val : Tendsto P F (𝓝 (n t x y)) := by
    have hs := (hτ.mul hP_quot).add (tendsto_const_nhds (x := n t x y))
    rw [zero_mul, zero_add] at hs
    exact hs.congr' (hτ_pos.mono fun l hτl ↦ by have := hτl.ne'; field_simp; ring)
  have hfull := hP_quot.add (hP_val.const_mul Rval)
  rw [show (Lx + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) + Rval * n t x y =
    Lx + Rval * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y by ring] at hfull
  refine hfull.congr' (hτ_pos.mono fun l hτl ↦ ?_)
  dsimp only; rw [contMasterRHS_factor_eq]
  change (P l - n t x y) / τ l + Rval * P l = ((1 + τ l * Rval) * P l - n t x y) / τ l
  have := hτl.ne'; field_simp; ring

/-- Equivalence between the expanded product-rule form and the conservative divergence/flux form
of the spatial diffusion–haptotaxis operator in the cell population PIDE. -/
theorem der14_eq_der15_flux_form (D ν lam : ℝ) (μ : ℝ → ℝ) (Rval : ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (E : ℝ → ℝ → ℝ) (t x y : ℝ)
    (hn₁ : DifferentiableAt ℝ (fun z ↦ n t z y) x)
    (hn₂ : DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ n t w y) z) x)
    (hE₂ : DifferentiableAt ℝ (deriv (E t)) x) :
    D * deriv (fun z ↦ deriv (fun w ↦ n t w y) z) x -
        haptotaxisSensitivityCoeff ν μ y *
          (n t x y * deriv (fun z ↦ deriv (fun w ↦ E t w) z) x +
            deriv (fun z ↦ n t z y) x * deriv (E t) x) +
        Rval * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y =
      deriv (fun z ↦ D * deriv (fun w ↦ n t w y) z -
          n t z y * haptotaxisSensitivityCoeff ν μ y * deriv (E t) z) x +
        Rval * n t x y + lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y := by
  let χy : ℝ := haptotaxisSensitivityCoeff ν μ y
  have hflux := ((hn₂.hasDerivAt.const_mul D).fun_sub
    ((hn₁.hasDerivAt.mul_const χy).fun_mul hE₂.hasDerivAt)).deriv
  dsimp only [χy] at hflux; rw [hflux]; ring

/-- Consistency of the 9-point master equation with classical solutions of the macroscopic
continuum haptotaxis PIDE: the full space-time residual divided by `τ l` converges to `0`. -/
theorem tendsto_contMasterResidual_zero {ι : Type*} {F : Filter ι}
    {τ Δx Δy θ η β : ι → ℝ} {EMax Y D ν lam D_M κ_M κ_E : ℝ}
    {μ p : ℝ → ℝ} {R : ℝ → ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ} {ρ M E : ℝ → ℝ → ℝ}
    (hscale : IsContinuumScalingRegime F τ Δx Δy θ η β EMax D ν lam)
    (hsol : IsContinuumHaptotaxisSolution Y D lam D_M κ_M κ_E
      (haptotaxisSensitivityCoeff ν μ) p R n ρ M E)
    {t x y : ℝ} (ht : 0 < t) (hy : y ∈ Set.Ioo 0 Y)
    (hn : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ n t q.1 q.2) (x, y)) (hE : ContDiffAt ℝ 2 (E t) x) :
    Tendsto
      (fun l ↦ (n (t + τ l) x y -
        contMasterRHS (τ l) (Δx l) (Δy l) (θ l) (η l) (β l)
          EMax μ (R y (ρ t x)) n E t x y) / τ l) F (𝓝 0) := by
  have hscale_iff := (isContinuumScalingRegime_iff F τ Δx Δy θ η β EMax D ν lam).mp hscale
  have hτ_pos : ∀ᶠ l in F, 0 < τ l := hscale_iff.2.2.2.2.1.mono fun _ h ↦ h.1
  rcases ((isContinuumHaptotaxisSolution_iff Y D lam D_M κ_M κ_E
    (haptotaxisSensitivityCoeff ν μ) p R n ρ M E).mp hsol).2.2 t ht x y hy with
    ⟨hnt, hnx₁, _, _, _, hpde_eq⟩
  have htime : Tendsto (fun l ↦ (n (t + τ l) x y - n t x y) / τ l) F
      (𝓝 (deriv (fun s ↦ n s x y) t)) :=
    ((hasDerivAt_iff_tendsto_slope_zero.mp hnt.hasDerivAt).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hscale_iff.2.2.2.2.2.1, hτ_pos.mono fun _ h ↦ h.ne'⟩)).congr
      fun _ ↦ by simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  have hspace := tendsto_contMasterDiffQuot hscale μ (R y (ρ t x)) n E t x y hn hE
  have hnx_c2 : ContDiffAt ℝ 2 (fun w ↦ n t w y) x :=
    hn.comp x (contDiffAt_id.prodMk contDiffAt_const)
  have hnx₂ : DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ n t w y) z) x :=
    (hnx_c2.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hEx₂ : DifferentiableAt ℝ (deriv (E t)) x :=
    (hE.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [der14_eq_der15_flux_form D ν lam μ (R y (ρ t x)) n E t x y hnx₁ hnx₂ hEx₂] at hspace
  have hdiff := htime.sub hspace
  rw [show deriv (fun s ↦ n s x y) t -
      (deriv (fun z ↦ D * deriv (fun w ↦ n t w y) z -
          n t z y * haptotaxisSensitivityCoeff ν μ y * deriv (E t) z) x +
        R y (ρ t x) * n t x y +
        lam * deriv (fun v ↦ deriv (fun u ↦ n t x u) v) y) = 0 by linarith [hpde_eq] ] at hdiff
  exact hdiff.congr fun _ ↦ by ring

/-- Phenotype-slice support inclusion: if `0 < Y` and for each spatial point `x`, `n t x` is
continuous and nonnegative on `[0, Y]` with total cell density `ρ t x = ∫ y in 0..Y, n t x y`,
then `Function.support (fun x ↦ n t x y) ⊆ Function.support (ρ t)` for all `y ∈ [0, Y]`. -/
theorem support_cellPopDensity_subset_support_cellDensity {Y : ℝ} (hY : 0 < Y)
    {n : ℝ → ℝ → ℝ → ℝ} {ρ : ℝ → ℝ → ℝ} {t y : ℝ}
    (hcont : ∀ x : ℝ, ContinuousOn (n t x) (Set.Icc 0 Y))
    (hnn : ∀ x : ℝ, ∀ y' ∈ Set.Icc 0 Y, 0 ≤ n t x y')
    (hρ : ∀ x : ℝ, ρ t x = ∫ y' in (0 : ℝ)..Y, n t x y') (hy : y ∈ Set.Icc 0 Y) :
    Function.support (fun x ↦ n t x y) ⊆ Function.support (ρ t) := by
  intro x hx; rw [Function.mem_support] at hx ⊢; rw [hρ x]
  exact (intervalIntegral.integral_pos hY (hcont x) (fun y' hy' ↦ hnn x y' ⟨hy'.1.le, hy'.2⟩)
    ⟨y, hy, lt_of_le_of_ne (hnn x y hy) (Ne.symm hx)⟩).ne'

end CellPideLimit

/-! ### 4. Continuum Limit for the MDE and ECM Equations -/

section MdeEcmLimits

/-- Left-endpoint Riemann-sum convergence on `[0, Y]` as the phenotype grid resolution `J → ∞`:
`(Y / J) * ∑_{j < J} g (j * (Y / J)) → ∫ y in 0..Y, g y` for any `g` continuous on `[0, Y]`. -/
theorem tendsto_phenotype_riemann_sum {Y : ℝ} (hY : 0 < Y) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 Y)) :
    Tendsto (fun J : ℕ ↦ (Y / (J : ℝ)) * ∑ j ∈ Finset.range J, g ((j : ℝ) * (Y / (J : ℝ))))
      atTop (𝓝 (∫ y in (0 : ℝ)..Y, g y)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) (ε / (2 * Y)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Y / δ)
  refine ⟨max 1 N₀, fun J hJ ↦ ?_⟩
  have hJ_pos : (0 : ℝ) < J := by exact_mod_cast Nat.succ_le_iff.mp ((le_max_left 1 N₀).trans hJ)
  have hJ_ne : (J : ℝ) ≠ 0 := hJ_pos.ne'
  have hstep_pos : 0 < Y / (J : ℝ) := div_pos hY hJ_pos
  have hstep_lt : Y / (J : ℝ) < δ := by
    have hNJ : (N₀ : ℝ) ≤ J := by exact_mod_cast ((le_max_right 1 N₀).trans hJ)
    exact (div_lt_iff₀ hJ_pos).mpr
      (by simpa [mul_comm] using (div_lt_iff₀ hδ).mp (hN₀.trans_le hNJ))
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * (Y / (J : ℝ))
  have ha0 : a 0 = 0 := by simp [a]
  have haJ : a J = Y := mul_div_cancel₀ Y hJ_ne
  have ha_le : ∀ j : ℕ, a j ≤ a (j + 1) := fun _ ↦ by dsimp only [a]; push_cast; nlinarith
  have ha_sub : ∀ j < J, Set.Icc (a j) (a (j + 1)) ⊆ Set.Icc 0 Y := fun j hj u hu ↦ by
    have hj1 : (j + 1 : ℝ) ≤ J := by exact_mod_cast Nat.succ_le_of_lt hj
    refine ⟨le_trans (by positivity) hu.1, hu.2.trans ?_⟩
    exact (by dsimp only [a]; push_cast; exact mul_le_mul_of_nonneg_right hj1 hstep_pos.le :
      a (j + 1) ≤ (J : ℝ) * (Y / (J : ℝ))).trans_eq haJ
  have hint : ∀ j < J, IntervalIntegrable g volume (a j) (a (j + 1)) := fun j hj ↦
    (hg.mono (by rw [Set.uIcc_of_le (ha_le j)]; exact ha_sub j hj)).intervalIntegrable
  have hsum_int :
      (∑ j ∈ Finset.range J, ∫ y in a j..a (j + 1), g y) = ∫ y in (0 : ℝ)..Y, g y := by
    have h := intervalIntegral.sum_integral_adjacent_intervals hint; rwa [ha0, haJ] at h
  have hdiff_eq : (Y / (J : ℝ)) * (∑ j ∈ Finset.range J, g (a j)) - ∫ y in (0 : ℝ)..Y, g y =
      ∑ j ∈ Finset.range J, ∫ y in a j..a (j + 1), (g (a j) - g y) := by
    rw [← hsum_int, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [show (Y / (J : ℝ)) * g (a j) = ∫ _ in a j..a (j + 1), g (a j) by
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show a (j + 1) - a j = Y / (J : ℝ) by dsimp only [a]; push_cast; ring],
      ← intervalIntegral.integral_sub intervalIntegrable_const (hint j (Finset.mem_range.mp hj))]
  rw [Real.dist_eq, hdiff_eq]
  have hsum_le : |∑ j ∈ Finset.range J, ∫ y in a j..a (j + 1), (g (a j) - g y)| ≤
      ∑ _ ∈ Finset.range J, (ε / (2 * Y)) * (Y / (J : ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj' := Finset.mem_range.mp hj
    have hstep_j : a (j + 1) - a j = Y / (J : ℝ) := by dsimp only [a]; push_cast; ring
    have hbd : ∀ y ∈ Set.Ioc (a j) (a (j + 1)), ‖g (a j) - g y‖ ≤ ε / (2 * Y) := fun y hy ↦ by
      have hd : dist (a j) y < δ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.1]), neg_sub]
        exact (by linarith [hy.2] : y - a j ≤ Y / (J : ℝ)).trans_lt hstep_lt
      exact le_of_lt (by simpa [Real.dist_eq] using
        (hδg (a j) (ha_sub j hj' ⟨le_rfl, ha_le j⟩) y (ha_sub j hj' ⟨hy.1.le, hy.2⟩) hd))
    have hn_le := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun y ↦ g (a j) - g y) (a := a j) (b := a (j + 1)) (C := ε / (2 * Y)) fun y hy ↦
        hbd y (by rwa [Set.uIoc_of_le (ha_le j)] at hy)
    simpa [Real.norm_eq_abs, hstep_j, abs_of_pos hstep_pos] using hn_le
  have htot : (∑ _ ∈ Finset.range J, (ε / (2 * Y)) * (Y / (J : ℝ))) = ε / 2 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hY.ne', hJ_ne]
  linarith

/-- Inclusive `{0, ..., J}` phenotype-grid Riemann-sum convergence on `[0, Y]` matching
`ibCellDensity` and `ibMdeStep` (`Finset.range (J + 1)` with `Δy = Y / J`):
`(Y / J) * ∑_{j ≤ J} g (j * (Y / J)) → ∫ y in 0..Y, g y` as `J → ∞`. -/
theorem tendsto_phenotype_riemann_sum_succ {Y : ℝ} (hY : 0 < Y) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 Y)) :
    Tendsto
      (fun J : ℕ ↦ (Y / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1), g ((j : ℝ) * (Y / (J : ℝ))))
      atTop (𝓝 (∫ y in (0 : ℝ)..Y, g y)) := by
  have htail : Tendsto (fun J : ℕ ↦ (Y / (J : ℝ)) * g Y) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun J : ℕ ↦ Y / (J : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using hdiv.mul_const (g Y)
  have hsum := (tendsto_phenotype_riemann_sum hY hg).add htail
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with J hJ
  have hJ_ne : (J : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hJ)
  rw [Finset.sum_range_succ, mul_add, mul_div_cancel₀ Y hJ_ne]

/-- Continuum limit of the discrete cell density `ibCellDensity (Y / J) J` evaluated on a
continuous phenotype profile `n(t, x, ·)` as `J → ∞`. -/
theorem tendsto_ibCellDensity_continuum {Y : ℝ} (hY : 0 < Y)
    {n : ℝ → ℝ → ℝ → ℝ} {t x : ℝ} (hn : ContinuousOn (n t x) (Set.Icc 0 Y)) (i : ℤ) :
    Tendsto
      (fun J : ℕ ↦ ibCellDensity (Y / (J : ℝ)) J
        (fun _ j ↦ n t x (latticePhenotype (Y / (J : ℝ)) j)) i)
      atTop (𝓝 (∫ y in (0 : ℝ)..Y, n t x y)) := by
  simpa [ibCellDensity_apply, latticePhenotype_apply] using
    tendsto_phenotype_riemann_sum_succ hY hn

/-- Continuum-evaluated right-hand side of the discrete MDE reaction-diffusion balance equation at
`(t, x)` on the inclusive phenotype lattice `{0, ..., J}` (`Finset.range (J + 1)`). -/
def contMdeRHS (Y τ Δx D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  M t x + τ * (D_M * ((M t (x + Δx) + M t (x - Δx) - 2 * M t x) / Δx ^ 2) - κ_M * M t x +
    (Y / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
      p ((j : ℝ) * (Y / (J : ℝ))) * n t x ((j : ℝ) * (Y / (J : ℝ))))

/-- Definitional unfolding of `contMdeRHS`. -/
theorem contMdeRHS_def (Y τ Δx D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) :
    contMdeRHS Y τ Δx D_M κ_M J p n M = fun t x ↦
      M t x + τ * (D_M * ((M t (x + Δx) + M t (x - Δx) - 2 * M t x) / Δx ^ 2) - κ_M * M t x +
        (Y / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
          p ((j : ℝ) * (Y / (J : ℝ))) * n t x ((j : ℝ) * (Y / (J : ℝ)))) := by rfl

/-- Pointwise evaluation formula for `contMdeRHS`. -/
@[simp, grind =]
theorem contMdeRHS_apply (Y τ Δx D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) (t x : ℝ) :
    contMdeRHS Y τ Δx D_M κ_M J p n M t x =
      M t x + τ * (D_M * ((M t (x + Δx) + M t (x - Δx) - 2 * M t x) / Δx ^ 2) - κ_M * M t x +
        (Y / (J : ℝ)) * ∑ j ∈ Finset.range (J + 1),
          p ((j : ℝ) * (Y / (J : ℝ))) * n t x ((j : ℝ) * (Y / (J : ℝ)))) := by rfl

/-- Exact lattice-evaluation bridge identifying `contMdeRHS` at `x = latticeSpace Δx i` with the
individual-based MDE difference step `ibMdeStep` at phenotype mesh `Δy = Y / J`. -/
theorem contMdeRHS_latticeSpace_eq_ibMdeStep (Y τ Δx D_M κ_M : ℝ) (J : ℕ) (p : ℝ → ℝ)
    (n : ℝ → ℝ → ℝ → ℝ) (M : ℝ → ℝ → ℝ) (t : ℝ) (i : ℤ) :
    contMdeRHS Y τ Δx D_M κ_M J p n M t (latticeSpace Δx i) =
      ibMdeStep τ Δx (Y / (J : ℝ)) D_M κ_M J p
        (fun m j ↦ n t (latticeSpace Δx m) (latticePhenotype (Y / (J : ℝ)) j))
        (fun m ↦ M t (latticeSpace Δx m)) i := by
  rw [contMdeRHS_apply, ibMdeStep_apply, discreteLaplacian1D_apply,
    latticeSpace_add_one, latticeSpace_sub_one]
  simp [latticePhenotype_apply]

/-- Continuum limit of the discrete MDE difference quotient: as `Δx → 0⁺` and `J → ∞`,
`(contMdeRHS ... - M t x) / τ l` converges to `D_M * ∂_{xx} M - κ_M * M + ∫_0^Y p(y) n(t, x, y)
dy`. -/
theorem tendsto_mde_diffQuot {ι : Type*} {F : Filter ι} {Y D_M κ_M : ℝ} (hY : 0 < Y)
    {τ Δx : ι → ℝ} {J : ι → ℕ} (hτ_pos : ∀ᶠ l in F, 0 < τ l)
    (hΔx_pos : ∀ᶠ l in F, 0 < Δx l) (hΔx_lim : Tendsto Δx F (𝓝 0)) (hJ_lim : Tendsto J F atTop)
    {p : ℝ → ℝ} {n : ℝ → ℝ → ℝ → ℝ} {M : ℝ → ℝ → ℝ} {t x : ℝ} (hM : ContDiffAt ℝ 2 (M t) x)
    (hp : ContinuousOn p (Set.Icc 0 Y)) (hn : ContinuousOn (n t x) (Set.Icc 0 Y)) :
    Tendsto
      (fun l ↦ (contMdeRHS Y (τ l) (Δx l) D_M κ_M (J l) p n M t x - M t x) / τ l) F
      (𝓝 (D_M * deriv (fun z ↦ deriv (fun w ↦ M t w) z) x - κ_M * M t x +
        ∫ y in (0 : ℝ)..Y, p y * n t x y)) := by
  have hlap := ((tendsto_second_diff_1d hM hΔx_pos hΔx_lim).const_mul D_M).sub
    (tendsto_const_nhds (x := κ_M * M t x))
  have hriem := (tendsto_phenotype_riemann_sum_succ hY (hp.mul hn)).comp hJ_lim
  refine (hlap.add hriem).congr' ?_
  filter_upwards [hτ_pos] with l hτl
  dsimp only [Function.comp_apply, Pi.mul_apply]; rw [contMdeRHS_apply]
  have := hτl.ne'; field_simp; ring

/-- Continuum limit characterization for the discrete ECM difference equation: for a nontrivial
filter `F` with `τ l ≠ 0` eventually and `τ l → 0`, if `s ↦ E s x` is differentiable at `t`,
then `(E (t + τ l) x - E t x) / τ l + κ_E * M t x * E t x → 0` if and only if
`deriv (fun s ↦ E s x) t = -κ_E * E t x * M t x`. -/
theorem tendsto_ecm_diffQuot {ι : Type*} {F : Filter ι} [F.NeBot]
    {τ : ι → ℝ} (hτ_ne : ∀ᶠ l in F, τ l ≠ 0) (hτ_lim : Tendsto τ F (𝓝 0))
    (κ_E : ℝ) (M E : ℝ → ℝ → ℝ) (t x : ℝ)
    (hE : DifferentiableAt ℝ (fun s ↦ E s x) t) :
    Tendsto (fun l ↦ (E (t + τ l) x - E t x) / τ l + κ_E * M t x * E t x) F (𝓝 0) ↔
      deriv (fun s ↦ E s x) t = -κ_E * E t x * M t x := by
  have hquot : Tendsto (fun l ↦ (E (t + τ l) x - E t x) / τ l + κ_E * M t x * E t x) F
      (𝓝 (deriv (fun s ↦ E s x) t + κ_E * M t x * E t x)) :=
    (((hasDerivAt_iff_tendsto_slope_zero.mp hE.hasDerivAt).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hτ_lim, hτ_ne⟩)).add
      (tendsto_const_nhds (x := κ_E * M t x * E t x))).congr
      fun _ ↦ by simp [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  exact ⟨fun h0 ↦ by linarith [tendsto_nhds_unique hquot h0],
    fun hd ↦ by rwa [show deriv (fun s ↦ E s x) t + κ_E * M t x * E t x = 0 by linarith] at hquot⟩

end MdeEcmLimits

end Papers.arxiv_2310_19933
