module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.PiecewiseSmoothFit
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf
public import TauCeti.Probability.Distributions.Gamma.PDF

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Shared Gamma Density, Cumulative Distribution, and Quantile Primitives

This module defines the canonical gamma density `g(x)`, cumulative distribution function `G(x)`,
and quantile inverse `G^{-1}(u)` with shape `\bar{\eta}(\delta + \gamma) + 1` and rate
`\gamma \bar{\eta}` shared by both the low-margin non-cheap reinsurance regime (Subsection 3.1.2)
and the low-`\gamma` cheap reinsurance regime (Subsection 3.2) of Kelbert and Moreno-Franco,
*An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company*
(`arXiv:2312.17131v2`), under standard Lean axioms.

## Main declarations

* `reinsuranceGammaShape`, `reinsuranceGammaRate`: shape `\bar{\eta}(\delta + \gamma) + 1` and
  rate `\gamma \bar{\eta}` of the auxiliary gamma distribution.
* `reinsuranceGammaPdf`, `reinsuranceGammaCdf`, `reinsuranceGammaCdf_eq_cdf_gammaMeasure`,
  `reinsuranceGammaCdfInv`: gamma density `g(x)`, cumulative distribution function `G(x)` via
  `TauCeti.regularizedGamma` (proved equal to `ProbabilityTheory.cdf` of
  `ProbabilityTheory.gammaMeasure`), and inverse `G^{-1}(u)` on `[0, 1)`.
* `hasDerivAt_reinsuranceGammaPdf`, `deriv_mul_reinsuranceGammaPdf`,
  `hasDerivAt_reinsuranceGammaCdf`, `strictMonoOn_reinsuranceGammaCdf`,
  `reinsuranceGammaCdfInv_spec`, `reinsuranceGammaCdfInv_comp`,
  `hasDerivAt_reinsuranceGammaCdfInv`, `strictMonoOn_mul_reinsuranceGammaPdf`: smoothness,
  differential identity `x g'(x) + g(x) = g(x)(\bar{\eta}(\delta + \gamma) - \bar{\eta}\gamma x
  + 1)`, strict monotonicity, and inverse-function derivatives.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): equation `\eqref{g1}` and Subsection 3.2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

/-- Gamma shape parameter `\bar{\eta}(\delta + \gamma) + 1` for the low-`\gamma` ODE integrating
factor. -/
def reinsuranceGammaShape (δ σ μ γ : ℝ) : ℝ := etaBar σ μ * (δ + γ) + 1

/-- Definitional unfolding lemma for `reinsuranceGammaShape`. -/
theorem reinsuranceGammaShape_def :
    reinsuranceGammaShape = fun δ σ μ γ ↦ etaBar σ μ * (δ + γ) + 1 := by rfl

@[simp, grind =]
theorem reinsuranceGammaShape_apply (δ σ μ γ : ℝ) :
    reinsuranceGammaShape δ σ μ γ = etaBar σ μ * (δ + γ) + 1 := by rfl

/-- Gamma rate parameter `\gamma \bar{\eta}` for the low-`\gamma` ODE integrating factor. -/
def reinsuranceGammaRate (σ μ γ : ℝ) : ℝ := γ * etaBar σ μ

/-- Definitional unfolding lemma for `reinsuranceGammaRate`. -/
theorem reinsuranceGammaRate_def :
    reinsuranceGammaRate = fun σ μ γ ↦ γ * etaBar σ μ := by rfl

@[simp, grind =]
theorem reinsuranceGammaRate_apply (σ μ γ : ℝ) :
    reinsuranceGammaRate σ μ γ = γ * etaBar σ μ := by rfl

/-- Gamma probability density function `g(x)` with shape `reinsuranceGammaShape` and rate
`reinsuranceGammaRate`. -/
def reinsuranceGammaPdf (δ σ μ γ x : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal (reinsuranceGammaShape δ σ μ γ) (reinsuranceGammaRate σ μ γ) x

/-- Definitional unfolding lemma for `reinsuranceGammaPdf`. -/
theorem reinsuranceGammaPdf_def :
    reinsuranceGammaPdf = fun δ σ μ γ x ↦
      ProbabilityTheory.gammaPDFReal (reinsuranceGammaShape δ σ μ γ)
        (reinsuranceGammaRate σ μ γ) x := by rfl

@[simp, grind =]
theorem reinsuranceGammaPdf_apply (δ σ μ γ x : ℝ) :
    reinsuranceGammaPdf δ σ μ γ x =
      ProbabilityTheory.gammaPDFReal (reinsuranceGammaShape δ σ μ γ)
        (reinsuranceGammaRate σ μ γ) x := by rfl

/-- Explicit power-exponential formula for `reinsuranceGammaPdf` on `(0, \infty)`. -/
theorem reinsuranceGammaPdf_eq_of_pos {δ σ μ γ x : ℝ} (hx : 0 < x) :
    reinsuranceGammaPdf δ σ μ γ x =
      (reinsuranceGammaRate σ μ γ) ^ (reinsuranceGammaShape δ σ μ γ) /
        Real.Gamma (reinsuranceGammaShape δ σ μ γ) *
        x ^ (etaBar σ μ * (δ + γ)) * Real.exp (-(γ * etaBar σ μ * x)) := by
  rw [reinsuranceGammaPdf_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  have hs : reinsuranceGammaShape δ σ μ γ - 1 = etaBar σ μ * (δ + γ) := by
    simp [reinsuranceGammaShape_apply]
  rw [hs, reinsuranceGammaRate_apply]

/-- Gamma cumulative distribution function `G(x)` with shape `reinsuranceGammaShape` and rate
`reinsuranceGammaRate`. -/
def reinsuranceGammaCdf (δ σ μ γ x : ℝ) : ℝ :=
  TauCeti.regularizedGamma (reinsuranceGammaShape δ σ μ γ) (reinsuranceGammaRate σ μ γ * x)

/-- Definitional unfolding lemma for `reinsuranceGammaCdf`. -/
theorem reinsuranceGammaCdf_def :
    reinsuranceGammaCdf = fun δ σ μ γ x ↦
      TauCeti.regularizedGamma (reinsuranceGammaShape δ σ μ γ)
        (reinsuranceGammaRate σ μ γ * x) := by rfl

@[simp, grind =]
theorem reinsuranceGammaCdf_apply (δ σ μ γ x : ℝ) :
    reinsuranceGammaCdf δ σ μ γ x =
      TauCeti.regularizedGamma (reinsuranceGammaShape δ σ μ γ)
        (reinsuranceGammaRate σ μ γ * x) := by rfl

/-- Equivalence between `reinsuranceGammaCdf` and the cumulative distribution function of
`ProbabilityTheory.gammaMeasure`. -/
theorem reinsuranceGammaCdf_eq_cdf_gammaMeasure {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (x : ℝ) :
    reinsuranceGammaCdf δ σ μ γ x =
      ProbabilityTheory.cdf
        (ProbabilityTheory.gammaMeasure (reinsuranceGammaShape δ σ μ γ)
          (reinsuranceGammaRate σ μ γ)) x := by
  have hη := etaBar_pos hσ hμ
  have hs : 0 < reinsuranceGammaShape δ σ μ γ := by rw [reinsuranceGammaShape_apply]; positivity
  have hr : 0 < reinsuranceGammaRate σ μ γ := by rw [reinsuranceGammaRate_apply]; positivity
  exact (TauCeti.Probability.cdf_gammaMeasure_eq hs hr x).symm

/-- Inverse cumulative distribution function `G^{-1}(u)` on `[0, 1)`. -/
def reinsuranceGammaCdfInv (δ σ μ γ u : ℝ) : ℝ := by
  classical
  exact if h : ∃ y ≥ 0, reinsuranceGammaCdf δ σ μ γ y = u then Classical.choose h else 0

/-- Strict lower bound `1 < reinsuranceGammaShape` for positive parameters. -/
theorem one_lt_reinsuranceGammaShape {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) : 1 < reinsuranceGammaShape δ σ μ γ := by
  have hη := etaBar_pos hσ hμ
  rw [reinsuranceGammaShape_apply]
  linarith [show 0 < etaBar σ μ * (δ + γ) by positivity]

/-- Positivity of `reinsuranceGammaRate` for positive parameters. -/
theorem reinsuranceGammaRate_pos {σ μ γ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ) :
    0 < reinsuranceGammaRate σ μ γ := by
  have hη := etaBar_pos hσ hμ
  rw [reinsuranceGammaRate_apply]
  positivity

/-- Positivity of `reinsuranceGammaPdf` on `(0, \infty)`. -/
theorem reinsuranceGammaPdf_pos {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ : 0 < γ) (hy : 0 < y) : 0 < reinsuranceGammaPdf δ σ μ γ y :=
  ProbabilityTheory.gammaPDFReal_pos
    (zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ))
    (reinsuranceGammaRate_pos hσ hμ hγ) hy

/-- Continuity of `reinsuranceGammaPdf` on `(0, \infty)`. -/
theorem continuousOn_reinsuranceGammaPdf (δ σ μ γ : ℝ) :
    ContinuousOn (reinsuranceGammaPdf δ σ μ γ) (Set.Ioi 0) :=
  TauCeti.Probability.continuousOn_gammaPDFReal _ _

/-- Continuity of `reinsuranceGammaCdf` on `\mathbb{R}`. -/
theorem continuous_reinsuranceGammaCdf (δ σ μ γ : ℝ) :
    Continuous (reinsuranceGammaCdf δ σ μ γ) :=
  (TauCeti.continuous_regularizedGamma _).comp (continuous_const.mul continuous_id)

/-- Derivative of `reinsuranceGammaPdf` on `(0, \infty)`. -/
theorem hasDerivAt_reinsuranceGammaPdf (δ σ μ γ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (reinsuranceGammaPdf δ σ μ γ)
      (reinsuranceGammaPdf δ σ μ γ y * (etaBar σ μ * (δ + γ) / y - γ * etaBar σ μ)) y := by
  set s := reinsuranceGammaShape δ σ μ γ
  set r := reinsuranceGammaRate σ μ γ
  set C := r ^ s / Real.Gamma s
  have hfn : ∀ t ∈ Set.Ioi 0,
      reinsuranceGammaPdf δ σ μ γ t = C * (t ^ (s - 1) * Real.exp (-(r * t))) :=
    fun t ht ↦ by
      rw [reinsuranceGammaPdf_apply, TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
      dsimp only [C, s, r]
      ring
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (s - 1)) ((s - 1) * y ^ (s - 2)) y :=
    (Real.hasDerivAt_rpow_const (x := y) (p := s - 1) (Or.inl hy.ne')).congr_deriv
      (by congr 2; ring)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(r * t))) (Real.exp (-(r * y)) * (-r)) y := by
    convert (((hasDerivAt_id' y).const_mul r).neg.exp) using 1; simp [mul_comm]
  have hprod : HasDerivAt (fun t : ℝ ↦ C * (t ^ (s - 1) * Real.exp (-(r * t))))
      (C * (((s - 1) * y ^ (s - 2)) * Real.exp (-(r * y)) +
        y ^ (s - 1) * (Real.exp (-(r * y)) * (-r)))) y :=
    (h1.mul h2).const_mul C
  have hderiv_eq : C * (((s - 1) * y ^ (s - 2)) * Real.exp (-(r * y)) +
      y ^ (s - 1) * (Real.exp (-(r * y)) * (-r))) =
      reinsuranceGammaPdf δ σ μ γ y * (etaBar σ μ * (δ + γ) / y - γ * etaBar σ μ) := by
    rw [hfn y hy]
    have hpow : y ^ (s - 2) = y ^ (s - 1) / y := by
      rw [eq_div_iff hy.ne', ← Real.rpow_add_one hy.ne']
      congr 1
      ring
    have hs1 : s - 1 = etaBar σ μ * (δ + γ) := by simp [s]
    have hr1 : r = γ * etaBar σ μ := by simp [r]
    rw [hpow, hs1, hr1]
    field_simp [hy.ne']
    ring
  rw [hderiv_eq] at hprod
  exact hprod.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hy) fun t ht ↦ hfn t ht)

/-- Product-derivative identity `(y g(y))' = g(y)(\bar{\eta}(\delta + \gamma) - \bar{\eta}\gamma y
+ 1)` on `(0, \infty)`. -/
theorem deriv_mul_reinsuranceGammaPdf (δ σ μ γ : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t * reinsuranceGammaPdf δ σ μ γ t)
      (reinsuranceGammaPdf δ σ μ γ y *
        (etaBar σ μ * (δ + γ) - etaBar σ μ * γ * y + 1)) y := by
  have hd := (hasDerivAt_id' y).mul (hasDerivAt_reinsuranceGammaPdf δ σ μ γ hy)
  refine hd.congr_deriv ?_
  field_simp [hy.ne']
  ring

/-- Derivative of `reinsuranceGammaCdf` on `(0, \infty)` equals `reinsuranceGammaPdf`. -/
theorem hasDerivAt_reinsuranceGammaCdf {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hy : 0 < y) :
    HasDerivAt (reinsuranceGammaCdf δ σ μ γ) (reinsuranceGammaPdf δ σ μ γ y) y := by
  set s := reinsuranceGammaShape δ σ μ γ
  set r := reinsuranceGammaRate σ μ γ
  have hs : 0 < s := zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ)
  have hr : 0 < r := reinsuranceGammaRate_pos hσ hμ hγ
  have hcomp : HasDerivAt (fun t : ℝ ↦ TauCeti.regularizedGamma s (r * t))
      (((r * y) ^ (s - 1) * Real.exp (-(r * y)) / Real.Gamma s) * r) y :=
    ((TauCeti.hasDerivAt_regularizedGamma hs (mul_pos hr hy)).scomp y
      ((hasDerivAt_id' y).const_mul r)).congr_deriv (by simp [smul_eq_mul]; ring)
  have hpdf : ((r * y) ^ (s - 1) * Real.exp (-(r * y)) / Real.Gamma s) * r =
      reinsuranceGammaPdf δ σ μ γ y := by
    rw [reinsuranceGammaPdf_apply, TauCeti.Probability.gammaPDFReal_of_nonneg hy.le,
      Real.mul_rpow hr.le hy.le]
    have hrpow : r ^ (s - 1) * r = r ^ s := by
      rw [← Real.rpow_add_one hr.ne']
      congr 1
      ring
    dsimp only [s, r] at hrpow ⊢
    rw [← hrpow]
    ring
  rwa [hpdf] at hcomp

/-- Strict monotonicity of `reinsuranceGammaCdf` on `[0, \infty)`. -/
theorem strictMonoOn_reinsuranceGammaCdf {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) :
    StrictMonoOn (reinsuranceGammaCdf δ σ μ γ) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hs : 0 < reinsuranceGammaShape δ σ μ γ :=
    zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ)
  have hr : 0 < reinsuranceGammaRate σ μ γ := reinsuranceGammaRate_pos hσ hμ hγ
  exact TauCeti.strictMonoOn_regularizedGamma hs (mul_nonneg hr.le hx) (mul_nonneg hr.le hy)
    (mul_lt_mul_of_pos_left hxy hr)

/-- Right-inverse specification of `reinsuranceGammaCdfInv` on `[0, 1)`. -/
theorem reinsuranceGammaCdfInv_spec {δ σ μ γ u : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hu : u ∈ Set.Ico 0 1) :
    0 ≤ reinsuranceGammaCdfInv δ σ μ γ u ∧
      reinsuranceGammaCdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ u) = u := by
  classical
  have hs : 0 < reinsuranceGammaShape δ σ μ γ :=
    zero_lt_one.trans (one_lt_reinsuranceGammaShape hδ hσ hμ hγ)
  have hr : 0 < reinsuranceGammaRate σ μ γ := reinsuranceGammaRate_pos hσ hμ hγ
  have hcont : Continuous (reinsuranceGammaCdf δ σ μ γ) := continuous_reinsuranceGammaCdf δ σ μ γ
  have hlim : Tendsto (reinsuranceGammaCdf δ σ μ γ) atTop (𝓝 1) :=
    (TauCeti.tendsto_regularizedGamma_atTop hs).comp (Tendsto.const_mul_atTop hr tendsto_id)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((tendsto_order.1 hlim).1 u hu.2)
  set B := max M 1
  have hB_pos : 0 ≤ B := le_trans zero_le_one (le_max_right M 1)
  have h0 : reinsuranceGammaCdf δ σ μ γ 0 = 0 := by
    rw [reinsuranceGammaCdf_apply, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl]
  have h0_le : reinsuranceGammaCdf δ σ μ γ 0 ≤ u := by rw [h0]; exact hu.1
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc hB_pos hcont.continuousOn
    ⟨h0_le, (hM B (le_max_left M 1)).le⟩
  have hex : ∃ y ≥ 0, reinsuranceGammaCdf δ σ μ γ y = u := ⟨y, hy_mem.1, hy_eq⟩
  simp only [reinsuranceGammaCdfInv, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Strict positivity of `reinsuranceGammaCdfInv` on `(0, 1)`. -/
theorem reinsuranceGammaCdfInv_pos {δ σ μ γ u : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hu : u ∈ Set.Ioo 0 1) :
    0 < reinsuranceGammaCdfInv δ σ μ γ u := by
  obtain ⟨hnonneg, heq⟩ := reinsuranceGammaCdfInv_spec hδ hσ hμ hγ ⟨hu.1.le, hu.2⟩
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0, reinsuranceGammaCdf_apply, mul_zero,
      TauCeti.regularizedGamma_eq_zero_of_nonpos_right _ le_rfl] at heq
    linarith [hu.1]
  · exact hpos

/-- Left-inverse identity `G^{-1}(G(y)) = y` for `y \ge 0`. -/
theorem reinsuranceGammaCdfInv_comp {δ σ μ γ y : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hy : 0 ≤ y) :
    reinsuranceGammaCdfInv δ σ μ γ (reinsuranceGammaCdf δ σ μ γ y) = y := by
  have hu : reinsuranceGammaCdf δ σ μ γ y ∈ Set.Ico 0 1 :=
    ⟨TauCeti.regularizedGamma_nonneg _ _, TauCeti.regularizedGamma_lt_one _ _⟩
  obtain ⟨hnonneg, heq⟩ := reinsuranceGammaCdfInv_spec hδ hσ hμ hγ hu
  exact (strictMonoOn_reinsuranceGammaCdf hδ hσ hμ hγ).injOn hnonneg hy heq

/-- Derivative of `reinsuranceGammaCdfInv` on `(0, 1)`. -/
theorem hasDerivAt_reinsuranceGammaCdfInv {δ σ μ γ u : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) (hu : u ∈ Set.Ioo 0 1) :
    HasDerivAt (reinsuranceGammaCdfInv δ σ μ γ)
      (1 / reinsuranceGammaPdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ u)) u := by
  have hy_pos : 0 < reinsuranceGammaCdfInv δ σ μ γ u :=
    reinsuranceGammaCdfInv_pos hδ hσ hμ hγ hu
  have hev : ∀ᶠ v in 𝓝 u,
      reinsuranceGammaCdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ v) = v ∧
        0 ≤ reinsuranceGammaCdfInv δ σ μ γ v := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with v hv
    have hs := reinsuranceGammaCdfInv_spec hδ hσ hμ hγ ⟨hv.1.le, hv.2⟩
    exact ⟨hs.2, hs.1⟩
  have hcont : ContinuousAt (reinsuranceGammaCdfInv δ σ μ γ) u :=
    continuousAt_inv_of_strictMonoOn (strictMonoOn_reinsuranceGammaCdf hδ hσ hμ hγ) hy_pos hev
  have hf : HasDerivAt (reinsuranceGammaCdf δ σ μ γ)
      (reinsuranceGammaPdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ u))
      (reinsuranceGammaCdfInv δ σ μ γ u) :=
    hasDerivAt_reinsuranceGammaCdf hδ hσ hμ hγ hy_pos
  have hf_ne : reinsuranceGammaPdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ u) ≠ 0 :=
    (reinsuranceGammaPdf_pos hδ hσ hμ hγ hy_pos).ne'
  have hfg : ∀ᶠ v in 𝓝 u, reinsuranceGammaCdf δ σ μ γ (reinsuranceGammaCdfInv δ σ μ γ v) = v :=
    hev.mono fun _ h ↦ h.1
  simpa only [one_div] using HasDerivAt.of_local_left_inverse hcont hf hf_ne hfg

/-- Strict monotonicity of `z \mapsto z g(z)` on `(0, (\bar{\eta}(\delta + \gamma) + 1) /
(\gamma \bar{\eta})]`. -/
theorem strictMonoOn_mul_reinsuranceGammaPdf {δ σ μ γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hμ : 0 < μ) (hγ : 0 < γ) :
    StrictMonoOn (fun z : ℝ ↦ z * reinsuranceGammaPdf δ σ μ γ z)
      (Set.Ioc 0 ((etaBar σ μ * (δ + γ) + 1) / (γ * etaBar σ μ))) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (continuousOn_id.mul ((continuousOn_reinsuranceGammaPdf δ σ μ γ).mono Set.Ioc_subset_Ioi_self))
    fun z hz ↦ ?_
  rw [interior_Ioc] at hz
  rw [(deriv_mul_reinsuranceGammaPdf δ σ μ γ hz.1).deriv]
  have hpdf_pos := reinsuranceGammaPdf_pos hδ hσ hμ hγ hz.1
  have hr_pos : 0 < γ * etaBar σ μ := mul_pos hγ (etaBar_pos hσ hμ)
  have hlt : γ * etaBar σ μ * z < etaBar σ μ * (δ + γ) + 1 := (lt_div_iff₀' hr_pos).mp hz.2
  exact mul_pos hpdf_pos (by linarith)

end Papers.arxiv_2312_17131

end
