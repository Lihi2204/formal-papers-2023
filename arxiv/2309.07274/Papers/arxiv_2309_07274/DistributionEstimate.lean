module

/-
Source paper attribution (adapted work):
- Author: Sullivan Francis MacDonald
- Title: "Regularity of Singular Solutions to p-Poisson Equations"
- Source: arXiv:2309.07274 (v1), https://arxiv.org/abs/2309.07274
- Copyright © 2023 Sullivan Francis MacDonald. Licensed under Creative Commons Attribution 4.0
  International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: the source work is licensed without warranties (CC BY 4.0, Section 5).
- Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
  preprint; no endorsement by the original author or licensor is implied.
-/

public import Papers.arxiv_2309_07274.Preliminaries

import PaperLib.Analysis.Sobolev.Stampacchia.Lattice
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Distribution Estimates for Singular Solutions to `p`-Poisson Equations

This module formalizes Section 3 (Distribution Estimates) of Sullivan Francis MacDonald,
*Regularity of Singular Solutions to `p`-Poisson Equations* (`arXiv:2309.07274v1`).

Given a weak solution `u ∈ W^{1,p}_0(Ω)` (`1 < p < n`) of the homogeneous Dirichlet `p`-Poisson
equation `-div(|∇u|^{p-2} ∇u) = f` on a bounded open set `Ω` with source `f ∈ L^q(Ω)`
(`1 < q ≤ ∞`), we construct the slab truncation test function
`φ = (u - α)_+ - (u - β)_+ ∈ W^{1,p}_0(Ω)` for `0 ≤ α ≤ β`, establish its almost-everywhere
pointwise bounds, weak gradient `1_{α < u < β} ∇u`, and `p`-Laplace energy identity
`‖∇φ‖_{L^p(Ω)}^p = A_p(u, φ)`, prove the Chebyshev–Sobolev lower bound (Eq. (5)) and the
Sobolev–Hölder upper bound (Eq. (6)), and combine the resulting superlevel estimate on `u` and
`-u` to obtain the recursive distribution-function bound (Lemma 2).

## Main declarations

* `Papers.«arxiv-2309.07274».slabTruncW1p0`, `Papers.«arxiv-2309.07274».slabTruncW1p0_def`,
  `Papers.«arxiv-2309.07274».coe_slabTruncW1p0`, `Papers.«arxiv-2309.07274».slabTruncW1p0_self`,
  `Papers.«arxiv-2309.07274».slabTruncW1p0_zero`,
  `Papers.«arxiv-2309.07274».value_slabTruncW1p0_ae`,
  `Papers.«arxiv-2309.07274».value_slabTruncW1p0_nonneg_ae`,
  `Papers.«arxiv-2309.07274».value_slabTruncW1p0_le_sub_ae`,
  `Papers.«arxiv-2309.07274».value_slabTruncW1p0_eq_zero_of_le_ae`,
  `Papers.«arxiv-2309.07274».value_slabTruncW1p0_eq_sub_of_le_ae`,
  `Papers.«arxiv-2309.07274».gradient_slabTruncW1p0_ae`,
  `Papers.«arxiv-2309.07274».norm_gradient_slabTruncW1p0_rpow_eq_pLaplacePairing`: slab truncation
  test function `φ = (u - α)_+ - (u - β)_+ ∈ W^{1,p}_0(Ω)`, pointwise bounds, weak-gradient
  indicator formula, and `p`-Laplace energy identity.
* `Papers.«arxiv-2309.07274».sub_mul_measureReal_superlevel_rpow_le_slabTrunc`: Chebyshev–Sobolev
  lower bound `(β - α) m({u > β})^{(n - p) / (p n)} ≤ ‖φ‖_{L^{p*}(Ω)}`.
* `Papers.«arxiv-2309.07274».toReal_eLpNorm_slabTrunc_rpow_le`: Sobolev, weak-testing, and Hölder
  upper bound `‖φ‖_{L^{p*}(Ω)}^p ≤ C_S^p (β - α) ‖f‖_{L^q(Ω)} λ_u(α)^{1 - 1 / q}` for `1 < q ≤ ∞`.
* `Papers.«arxiv-2309.07274».measureReal_superlevel_le`: one-sided superlevel measure estimate for
  `u`.
* `Papers.«arxiv-2309.07274».distBoundConst`, `Papers.«arxiv-2309.07274».distBoundConst_def`,
  `Papers.«arxiv-2309.07274».distBoundConst_pos`, `Papers.«arxiv-2309.07274».one_le_distBoundConst`,
  `Papers.«arxiv-2309.07274».absDistFun_le_distBoundConst_ennreal`,
  `Papers.«arxiv-2309.07274».absDistFun_le_distBoundConst`,
  `Papers.«arxiv-2309.07274».exists_absDistFun_le_finrank_ennreal`,
  `Papers.«arxiv-2309.07274».exists_absDistFun_le_finrank`,
  `Papers.«arxiv-2309.07274».exists_absDistFun_le_ennreal`,
  `Papers.«arxiv-2309.07274».exists_absDistFun_le`,
  `Papers.«arxiv-2309.07274».not_exists_absDistFun_le_of_nonneg_omitted`: explicit, existential,
  and counterexample forms of the recursive distribution-function estimate for `1 < q ≤ ∞` and
  real `1 < q`.

## Source correspondence

* `arXiv.tex`, Section 3 (`arXiv:2309.07274v1`):
  * Lines 126–130 (slab truncation `φ = (u - α)_+ - (u - β)_+ ∈ W^{1,p}_0(Ω)` and its weak
    gradient): `Papers.«arxiv-2309.07274».slabTruncW1p0`,
    `Papers.«arxiv-2309.07274».value_slabTruncW1p0_nonneg_ae`,
    `Papers.«arxiv-2309.07274».value_slabTruncW1p0_le_sub_ae`,
    `Papers.«arxiv-2309.07274».gradient_slabTruncW1p0_ae`.
  * Eq. (5) (lines 133–135):
    `Papers.«arxiv-2309.07274».sub_mul_measureReal_superlevel_rpow_le_slabTrunc`.
  * Line 138 (`‖∇φ‖_p^p = ∫_Ω f φ dx`):
    `Papers.«arxiv-2309.07274».norm_gradient_slabTruncW1p0_rpow_eq_pLaplacePairing`.
  * Eq. (6) (lines 141–143):
    `Papers.«arxiv-2309.07274».toReal_eLpNorm_slabTrunc_rpow_le`.
  * Lemma 2 (lines 109–114, 144–149):
    `Papers.«arxiv-2309.07274».distBoundConst`,
    `Papers.«arxiv-2309.07274».absDistFun_le_distBoundConst_ennreal`,
    `Papers.«arxiv-2309.07274».absDistFun_le_distBoundConst`,
    `Papers.«arxiv-2309.07274».exists_absDistFun_le_ennreal`,
    `Papers.«arxiv-2309.07274».exists_absDistFun_le`,
    `Papers.«arxiv-2309.07274».not_exists_absDistFun_le_of_nonneg_omitted`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module PaperLib.MeasureTheory Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_07274

/-! ### 1. Slab truncation test function in `W^{1,p}_0(Ω)` -/

section SlabTruncation

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The slab truncation test function `φ = (u - α)_+ - (u - β)_+ ∈ W^{1,p}_0(Ω)` for `p ≠ ∞` and
nonnegative thresholds `0 ≤ α`, `0 ≤ β`. -/
@[nolint defsWithUnderscore]
def slabTruncW1p0 (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : W1p0 volume Ω p) : W1p0 volume Ω p :=
  ⟨W1p.posPartAbove hp hα (u : W1p volume Ω p) - W1p.posPartAbove hp hβ (u : W1p volume Ω p),
    (w1p0Submodule volume Ω p).sub_mem
      (W1p.posPartAbove_mem_w1p0Submodule hp hα u.2)
      (W1p.posPartAbove_mem_w1p0Submodule hp hβ u.2)⟩

/-- Definitional formula for `slabTruncW1p0 hp hα hβ u`. -/
theorem slabTruncW1p0_def (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : W1p0 volume Ω p) :
    slabTruncW1p0 hp hα hβ u =
      ⟨W1p.posPartAbove hp hα (u : W1p volume Ω p) -
          W1p.posPartAbove hp hβ (u : W1p volume Ω p),
        (w1p0Submodule volume Ω p).sub_mem
          (W1p.posPartAbove_mem_w1p0Submodule hp hα u.2)
          (W1p.posPartAbove_mem_w1p0Submodule hp hβ u.2)⟩ := by rfl

/-- Underlying `W^{1,p}(Ω)` element of `slabTruncW1p0 hp hα hβ u`. -/
theorem coe_slabTruncW1p0 (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : W1p0 volume Ω p) :
    (slabTruncW1p0 hp hα hβ u : W1p volume Ω p) =
      W1p.posPartAbove hp hα (u : W1p volume Ω p) -
        W1p.posPartAbove hp hβ (u : W1p volume Ω p) := by rfl

/-- At equal thresholds `α = β`, the slab truncation vanishes identically. -/
@[simp, grind =] theorem slabTruncW1p0_self (hp : p ≠ ∞) {α : ℝ} (hα : 0 ≤ α)
    (u : W1p0 volume Ω p) :
    slabTruncW1p0 hp hα hα u = 0 := by
  ext1
  simp [coe_slabTruncW1p0]

/-- Applied to `0 ∈ W^{1,p}_0(Ω)`, `slabTruncW1p0` evaluates to `0`. -/
@[simp, grind =] theorem slabTruncW1p0_zero (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    slabTruncW1p0 hp hα hβ (0 : W1p0 volume Ω p) = 0 := by
  ext1
  simp [coe_slabTruncW1p0]

/-- Almost-everywhere value of `slabTruncW1p0 hp hα hβ u` on `Ω`:
`max (u x - α) 0 - max (u x - β) 0`. -/
theorem value_slabTruncW1p0_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (u : W1p0 volume Ω p) :
    ⇑(W1p.value (slabTruncW1p0 hp hα hβ u : W1p volume Ω p)) =ᵐ[volume.restrict Ω]
      fun x ↦ max (W1p.value (u : W1p volume Ω p) x - α) 0 -
        max (W1p.value (u : W1p volume Ω p) x - β) 0 := by
  rw [coe_slabTruncW1p0]
  filter_upwards [W1p.value_sub_ae (W1p.posPartAbove hp hα (u : W1p volume Ω p))
      (W1p.posPartAbove hp hβ (u : W1p volume Ω p)),
    W1p.value_posPartAbove_ae hp hα (u : W1p volume Ω p),
    W1p.value_posPartAbove_ae hp hβ (u : W1p volume Ω p)] with x hsub h1 h2
  rw [hsub, Pi.sub_apply, h1, h2]

/-- For `0 ≤ α ≤ β`, `slabTruncW1p0` is nonnegative a.e. on `Ω`. -/
theorem value_slabTruncW1p0_nonneg_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict Ω,
      0 ≤ W1p.value (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p) x := by
  filter_upwards [value_slabTruncW1p0_ae hp hα (hα.trans hαβ) u] with x hx
  rw [hx, sub_nonneg]
  exact max_le_max (sub_le_sub_left hαβ _) le_rfl

/-- For `0 ≤ α ≤ β`, `slabTruncW1p0` is bounded above by `β - α` a.e. on `Ω`. -/
theorem value_slabTruncW1p0_le_sub_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict Ω,
      W1p.value (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p) x ≤ β - α := by
  filter_upwards [value_slabTruncW1p0_ae hp hα (hα.trans hαβ) u] with x hx
  rw [hx, sub_le_iff_le_add']
  exact max_le (by linarith [le_max_left (W1p.value (u : W1p volume Ω p) x - β) 0])
    (add_nonneg (le_max_right _ _) (sub_nonneg.mpr hαβ))

/-- For `0 ≤ α ≤ β`, `slabTruncW1p0` vanishes a.e. where `u x ≤ α`. -/
theorem value_slabTruncW1p0_eq_zero_of_le_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict Ω, W1p.value (u : W1p volume Ω p) x ≤ α →
      W1p.value (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p) x = 0 := by
  filter_upwards [value_slabTruncW1p0_ae hp hα (hα.trans hαβ) u] with x hx hle
  rw [hx, max_eq_right (sub_nonpos.mpr hle), max_eq_right (sub_nonpos.mpr (hle.trans hαβ)),
    sub_zero]

/-- For `0 ≤ α ≤ β`, `slabTruncW1p0` equals `β - α` a.e. where `β ≤ u x`. -/
theorem value_slabTruncW1p0_eq_sub_of_le_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : W1p0 volume Ω p) :
    ∀ᵐ x ∂volume.restrict Ω, β ≤ W1p.value (u : W1p volume Ω p) x →
      W1p.value (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p) x = β - α := by
  filter_upwards [value_slabTruncW1p0_ae hp hα (hα.trans hαβ) u] with x hx hge
  rw [hx, max_eq_left (sub_nonneg.mpr (hαβ.trans hge)), max_eq_left (sub_nonneg.mpr hge)]
  ring

/-- For `0 ≤ α ≤ β`, the weak gradient of `slabTruncW1p0` equals the slab-indicator gradient
`{x | α < u x ∧ u x < β}.indicator (∇u)` almost everywhere on `Ω`. -/
theorem gradient_slabTruncW1p0_ae (hp : p ≠ ∞) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    (u : W1p0 volume Ω p) :
    ⇑(W1p.gradient (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p)) =ᵐ[volume.restrict Ω]
      {x | α < W1p.value (u : W1p volume Ω p) x ∧ W1p.value (u : W1p volume Ω p) x < β}.indicator
        ⇑(W1p.gradient (u : W1p volume Ω p)) := by
  rw [coe_slabTruncW1p0, W1p.gradient_sub]
  set u1 := (u : W1p volume Ω p)
  filter_upwards [Lp.coeFn_sub (W1p.gradient (W1p.posPartAbove hp hα u1))
      (W1p.gradient (W1p.posPartAbove hp (hα.trans hαβ) u1)),
    W1p.gradient_posPartAbove_ae hp hα u1,
    W1p.gradient_posPartAbove_ae hp (hα.trans hαβ) u1,
    W1p.gradient_ae_eq_zero_on_level_set hp u1 β] with x hsub hgα hgβ hlev
  rw [hsub, Pi.sub_apply, hgα, hgβ]
  simp only [indicator_apply, mem_ofPred_eq]
  rcases le_or_gt (W1p.value u1 x) α with hleα | hgtα
  · simp [not_lt.mpr hleα, not_lt.mpr (hleα.trans hαβ)]
  · rcases lt_trichotomy (W1p.value u1 x) β with hltβ | heqβ | hgtβ
    · simp [hgtα, hltβ, not_lt.mpr hltβ.le]
    · simp [hlev heqβ]
    · simp [hgtα, hgtβ, not_lt.mpr hgtβ.le]

/-- **Slab-truncation weak-gradient energy identity.** For `1 < p < ∞` and `0 ≤ α ≤ β`,
`‖∇φ‖_{L^p(Ω)}^p = A_p(u, φ)` for `φ = slabTruncW1p0 hp hα (hα.trans hαβ) u`. -/
theorem norm_gradient_slabTruncW1p0_rpow_eq_pLaplacePairing (hp1 : 1 < p) (hp : p ≠ ∞)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (u : W1p0 volume Ω p) :
    ‖W1p.gradient (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p)‖ ^ p.toReal =
      pLaplacePairing (u : W1p volume Ω p)
        (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_gt
  set φ := (slabTruncW1p0 hp hα (hα.trans hαβ) u : W1p volume Ω p)
  rw [← Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (W1p.gradient φ), pLaplacePairing_def]
  refine integral_congr_ae ?_
  filter_upwards [gradient_slabTruncW1p0_ae hp hα hαβ u] with x hgx
  rw [hgx]
  by_cases hx : α < W1p.value (u : W1p volume Ω p) x ∧ W1p.value (u : W1p volume Ω p) x < β
  · rw [indicator_of_mem hx, inner_pLaplaceVec_self hp_gt]
  · rw [indicator_of_notMem hx, norm_zero, Real.zero_rpow hp_pos.ne', inner_zero_right]

end SlabTruncation

/-! ### 2. Chebyshev–Sobolev lower bound and Sobolev–Hölder upper bound -/

section SlabBounds

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- **Chebyshev–Sobolev lower bound.** For `1 ≤ p < dim E`, a domain `Ω` of finite volume, and
`0 ≤ α < β`, `(β - α) m({x ∈ Ω : u(x) > β})^{(n - p) / (p n)} ≤ ‖φ‖_{L^{p*}(Ω)}` where
`φ = (u - α)_+ - (u - β)_+`. -/
theorem sub_mul_measureReal_superlevel_rpow_le_slabTrunc {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hpn : p < (finrank ℝ E : ℝ)) (hΩ : volume (Ω : Set E) ≠ ∞)
    (u : W1p0 volume Ω (ENNReal.ofReal p)) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    (β - α) *
        ((volume.restrict Ω).real
          {x | β < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x}) ^
            (((finrank ℝ E : ℝ) - p) / (p * (finrank ℝ E : ℝ))) ≤
      (eLpNorm (W1p.value (slabTruncW1p0 ENNReal.ofReal_ne_top hα (hα.trans hαβ.le) u :
          W1p volume Ω (ENNReal.ofReal p)))
        (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) (volume.restrict Ω)).toReal := by
  have hp1 : 1 ≤ p := ENNReal.one_le_ofReal.mp Fact.out
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hn0 : (0 : ℝ) < (finrank ℝ E : ℝ) := hp0.trans hpn
  set pstar := sobolevConjugateExp (finrank ℝ E) p
  have hpstar_pos : 0 < pstar := sobolevConjugateExp_pos hp0 hpn
  set qstar := ENNReal.ofReal pstar
  have hq0 : qstar ≠ 0 := (ENNReal.ofReal_pos.mpr hpstar_pos).ne'
  have hq_top : qstar ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : qstar.toReal = pstar := ENNReal.toReal_ofReal hpstar_pos.le
  set μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ
  set u1 := (u : W1p volume Ω (ENNReal.ofReal p))
  set φ := slabTruncW1p0 ENNReal.ofReal_ne_top hα (hα.trans hαβ.le) u
  set S : Set E := {x | β < W1p.value u1 x}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value u1)).measurable
  have hmem : MemLp (W1p.value (φ : W1p volume Ω (ENNReal.ofReal p))) qstar μ :=
    memLp_value_sobolevConjugateExp_ofReal hpn φ
  have hint_φ : Integrable (fun x ↦ ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar)
      μ := by
    simpa only [hq_toReal] using hmem.integrable_norm_rpow hq0 hq_top
  have hint_const : IntegrableOn (fun _ : E ↦ (β - α) ^ pstar) S μ :=
    integrableOn_const (measure_ne_top μ S)
  have hsub_pos : 0 < β - α := sub_pos.mpr hαβ
  have hpt_on : ∀ᵐ x ∂μ.restrict S,
      (β - α) ^ pstar ≤ ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar := by
    filter_upwards [ae_restrict_mem hS_meas,
      ae_restrict_of_ae (value_slabTruncW1p0_eq_sub_of_le_ae ENNReal.ofReal_ne_top hα hαβ.le u)]
      with x hxS hφ_eq
    rw [hφ_eq hxS.le, Real.norm_of_nonneg hsub_pos.le]
  have hset_le : μ.real S * (β - α) ^ pstar ≤
      ∫ x, ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar ∂μ := by
    calc μ.real S * (β - α) ^ pstar
        = ∫ _ in S, (β - α) ^ pstar ∂μ := by
            rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in S, ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar ∂μ :=
            integral_mono_ae hint_const hint_φ.integrableOn hpt_on
      _ ≤ ∫ x, ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar ∂μ :=
            setIntegral_le_integral hint_φ
              (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hrhs_eq : (∫ x, ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar ∂μ) ^
      pstar⁻¹ = (eLpNorm (W1p.value (φ : W1p volume Ω (ENNReal.ofReal p))) qstar μ).toReal := by
    have hI_nn : 0 ≤ ∫ x, ‖W1p.value (φ : W1p volume Ω (ENNReal.ofReal p)) x‖ ^ pstar ∂μ :=
      integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _
    rw [hmem.eLpNorm_eq_integral_rpow_norm hq0 hq_top, hq_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hI_nn _)]
  have hexp_eq : pstar⁻¹ = ((finrank ℝ E : ℝ) - p) / (p * (finrank ℝ E : ℝ)) := by
    rw [show pstar = sobolevConjugateExp (finrank ℝ E) p from rfl, sobolevConjugateExp_def,
      inv_div, mul_comm (finrank ℝ E : ℝ) p]
  have hlhs_eq : (μ.real S * (β - α) ^ pstar) ^ pstar⁻¹ =
      (β - α) * μ.real S ^ (((finrank ℝ E : ℝ) - p) / (p * (finrank ℝ E : ℝ))) := by
    rw [mul_comm (μ.real S), Real.mul_rpow (Real.rpow_nonneg hsub_pos.le _) measureReal_nonneg,
      ← Real.rpow_mul hsub_pos.le, mul_inv_cancel₀ hpstar_pos.ne', Real.rpow_one, hexp_eq]
  rw [← hlhs_eq, ← hrhs_eq]
  exact Real.rpow_le_rpow (mul_nonneg measureReal_nonneg (Real.rpow_nonneg hsub_pos.le _))
    hset_le (inv_nonneg.mpr hpstar_pos.le)

/-- **Sobolev, weak-testing, and Hölder upper bound.** For `1 < p < dim E`, bounded `Ω`,
`1 < q ≤ ∞` (`q : ℝ≥0∞`), `f ∈ L^q(Ω)`, a weak `p`-Poisson solution `u` for `f`, and `0 ≤ α < β`,
`‖φ‖_{L^{p*}(Ω)}^p ≤ C_S^p (β - α) ‖f‖_{L^q(Ω)} λ_u(α)^{1 - 1 / q}` where
`φ = (u - α)_+ - (u - β)_+`. -/
theorem toReal_eLpNorm_slabTrunc_rpow_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {q : ℝ≥0∞} (hq1 : 1 < q) {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    {u : W1p0 volume Ω (ENNReal.ofReal p)} (hu : IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    (eLpNorm (W1p.value (slabTruncW1p0 ENNReal.ofReal_ne_top hα (hα.trans hαβ.le) u :
        W1p volume Ω (ENNReal.ofReal p)))
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) (volume.restrict Ω)).toReal ^ p ≤
      (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ) ^ p * (β - α) *
        (eLpNorm f q (volume.restrict Ω)).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^
          (1 - (q⁻¹).toReal) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hp_enn : 1 < ENNReal.ofReal p := ENNReal.one_lt_ofReal.mpr hp1
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hΩ_fin : volume (Ω : Set E) ≠ ∞ := hΩ.measure_lt_top.ne
  set μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ_fin
  set u1 := (u : W1p volume Ω (ENNReal.ofReal p))
  set φ := slabTruncW1p0 ENNReal.ofReal_ne_top hα (hα.trans hαβ.le) u
  set φ1 := (φ : W1p volume Ω (ENNReal.ofReal p))
  set CS : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ)
  have hCS_nn : 0 ≤ CS := NNReal.coe_nonneg _
  have hsub_pos : 0 < β - α := sub_pos.mpr hαβ
  have hsob := toReal_eLpNorm_value_ofReal_le_mul_norm_gradient hpn φ
  have hsob_pow : (eLpNorm (W1p.value φ1)
        (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) μ).toReal ^ p ≤
      CS ^ p * ‖W1p.gradient φ1‖ ^ p :=
    (Real.rpow_le_rpow ENNReal.toReal_nonneg hsob hp0.le).trans_eq
      (Real.mul_rpow hCS_nn (norm_nonneg _))
  have hφ_abs : ∀ᵐ x ∂μ, |W1p.value φ1 x| ≤ β - α := by
    filter_upwards [value_slabTruncW1p0_nonneg_ae ENNReal.ofReal_ne_top hα hαβ.le u,
      value_slabTruncW1p0_le_sub_ae ENNReal.ofReal_ne_top hα hαβ.le u] with x hnn hle
    rwa [abs_of_nonneg hnn]
  obtain ⟨hint_fφ, hpair_eq⟩ :=
    hu.pLaplacePairing_eq_of_memLp_of_ae_abs_le hp_enn ENNReal.ofReal_ne_top hΩ hf hq1.le hφ_abs
  have henergy : ‖W1p.gradient φ1‖ ^ p = ∫ x, f x * W1p.value φ1 x ∂μ := by
    have h := norm_gradient_slabTruncW1p0_rpow_eq_pLaplacePairing hp_enn ENNReal.ofReal_ne_top
      hα hαβ.le u
    rwa [hp_toReal, hpair_eq] at h
  set S : Set E := {x | α < W1p.value u1 x}
  have hS_meas : MeasurableSet S :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable (W1p.value u1)).measurable
  have hf_int : Integrable f μ := hf.integrable hq1.le
  have hint_ind : Integrable (fun x ↦ (β - α) * S.indicator (fun y ↦ ‖f y‖) x) μ :=
    (hf_int.norm.indicator hS_meas).const_mul (β - α)
  have hpt_fφ : ∀ᵐ x ∂μ,
      f x * W1p.value φ1 x ≤ (β - α) * S.indicator (fun y ↦ ‖f y‖) x := by
    filter_upwards [value_slabTruncW1p0_nonneg_ae ENNReal.ofReal_ne_top hα hαβ.le u,
      value_slabTruncW1p0_le_sub_ae ENNReal.ofReal_ne_top hα hαβ.le u,
      value_slabTruncW1p0_eq_zero_of_le_ae ENNReal.ofReal_ne_top hα hαβ.le u]
      with x hnn hle hzero
    by_cases hxS : x ∈ S
    · rw [indicator_of_mem hxS, Real.norm_eq_abs]
      calc f x * W1p.value φ1 x
          ≤ |f x| * W1p.value φ1 x := mul_le_mul_of_nonneg_right (le_abs_self _) hnn
        _ ≤ |f x| * (β - α) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
        _ = (β - α) * |f x| := mul_comm _ _
    · rw [indicator_of_notMem hxS, mul_zero, hzero (not_lt.mp hxS), mul_zero]
  have hint_bound1 : ∫ x, f x * W1p.value φ1 x ∂μ ≤ (β - α) * ∫ x in S, ‖f x‖ ∂μ :=
    (integral_mono_ae hint_fφ hint_ind hpt_fφ).trans_eq
      ((integral_const_mul (β - α) _).trans (by rw [integral_indicator hS_meas]))
  have hholder := (hf.restrict S).integral_norm_le_mul_eLpNorm hq1.le
  have hexp_q : 1 - 1 / q.toReal = 1 - (q⁻¹).toReal := by
    rw [one_div, ENNReal.toReal_inv]
  have hexp_nn : 0 ≤ 1 - (q⁻¹).toReal := by
    rw [sub_nonneg, ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (ENNReal.inv_le_one.mpr hq1.le)
  have hμS_le : μ.real S ≤ absDistFun Ω (W1p.value u1) α := by
    rw [absDistFun_def]
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono fun x (hx : α < W1p.value u1 x) ↦ hx.trans_le (le_abs_self _))
  have hS_univ : ((μ.restrict S) univ ^ (1 - 1 / q.toReal)).toReal =
      μ.real S ^ (1 - (q⁻¹).toReal) := by
    rw [hexp_q, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, measureReal_def]
  have hnorm_S_le : (eLpNorm f q (μ.restrict S)).toReal ≤ (eLpNorm f q μ).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_lt_top.ne (eLpNorm_mono_measure f Measure.restrict_le_self)
  have hint_S_le : ∫ x in S, ‖f x‖ ∂μ ≤
      (eLpNorm f q μ).toReal * absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal) := by
    calc ∫ x in S, ‖f x‖ ∂μ
        ≤ ((μ.restrict S) univ ^ (1 - 1 / q.toReal)).toReal *
            (eLpNorm f q (μ.restrict S)).toReal := hholder
      _ = (eLpNorm f q (μ.restrict S)).toReal * μ.real S ^ (1 - (q⁻¹).toReal) := by
            rw [hS_univ, mul_comm]
      _ ≤ (eLpNorm f q μ).toReal *
            absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal) :=
            mul_le_mul hnorm_S_le (Real.rpow_le_rpow measureReal_nonneg hμS_le hexp_nn)
              (Real.rpow_nonneg measureReal_nonneg _) ENNReal.toReal_nonneg
  calc (eLpNorm (W1p.value φ1)
          (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) μ).toReal ^ p
      ≤ CS ^ p * (∫ x, f x * W1p.value φ1 x ∂μ) := by rw [← henergy]; exact hsob_pow
    _ ≤ CS ^ p * ((β - α) * ∫ x in S, ‖f x‖ ∂μ) :=
          mul_le_mul_of_nonneg_left hint_bound1 (Real.rpow_nonneg hCS_nn _)
    _ ≤ CS ^ p * ((β - α) *
          ((eLpNorm f q μ).toReal * absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_S_le hsub_pos.le)
            (Real.rpow_nonneg hCS_nn _)
    _ = CS ^ p * (β - α) * (eLpNorm f q μ).toReal *
          absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal) := by ring

end SlabBounds

/-! ### 3. Recursive distribution-function estimate -/

section DistributionBound

/-- Explicit positive constant in the `p`-Poisson recursive distribution-function estimate on a
finite-dimensional real inner product space `E`, defined in terms of Mathlib's critical Sobolev
constant `SNormLESNormFDerivOfEqConst`. -/
@[nolint defsWithUnderscore]
def distBoundConst (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (p : ℝ) : ℝ :=
  max (2 * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ) ^ p) 1

/-- Definitional formula for `distBoundConst E p`. -/
theorem distBoundConst_def (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (p : ℝ) :
    distBoundConst E p =
      max (2 * (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ) ^ p) 1 := by rfl

/-- Lower bound `1 ≤ distBoundConst E p`. -/
theorem one_le_distBoundConst (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (p : ℝ) :
    1 ≤ distBoundConst E p :=
  le_max_right _ _

/-- Strict positivity of `distBoundConst E p`. -/
theorem distBoundConst_pos (E : Type*) [MeasurableSpace E] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] (p : ℝ) :
    0 < distBoundConst E p :=
  zero_lt_one.trans_le (one_le_distBoundConst E p)

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- **One-sided superlevel measure estimate.** For `1 < p < dim E`, bounded `Ω`, `1 < q ≤ ∞`,
`f ∈ L^q(Ω)`, a weak `p`-Poisson solution `u`, and `0 ≤ α < β`,
`m({x ∈ Ω : u(x) > β}) ≤ (C_S^p ‖f‖_{L^q(Ω)} λ_u(α)^{1 - 1 / q} / (β - α)^{p - 1})^{n / (n - p)}`.
-/
theorem measureReal_superlevel_le {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {q : ℝ≥0∞} (hq1 : 1 < q) {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    {u : W1p0 volume Ω (ENNReal.ofReal p)} (hu : IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    (volume.restrict Ω).real {x | β < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x} ≤
      ((SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ) ^ p *
        (eLpNorm f q (volume.restrict Ω)).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) /
        (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (finrank ℝ E : ℝ) := hp0.trans hpn
  have hnp_pos : 0 < (finrank ℝ E : ℝ) - p := sub_pos.mpr hpn
  have hsub_pos : 0 < β - α := sub_pos.mpr hαβ
  set nR : ℝ := (finrank ℝ E : ℝ)
  set μ := volume.restrict (Ω : Set E)
  set M := μ.real {x | β < W1p.value (u : W1p volume Ω (ENNReal.ofReal p)) x}
  have hM_nn : 0 ≤ M := measureReal_nonneg
  set CS : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ)
  have hlo := sub_mul_measureReal_superlevel_rpow_le_slabTrunc hpn hΩ.measure_lt_top.ne u hα hαβ
  have hhi := toReal_eLpNorm_slabTrunc_rpow_le hp1 hpn hΩ hq1 hf hu hα hαβ
  have hlo_pow : ((β - α) * M ^ ((nR - p) / (p * nR))) ^ p ≤
      CS ^ p * (β - α) * (eLpNorm f q μ).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) :=
    (Real.rpow_le_rpow (mul_nonneg hsub_pos.le (Real.rpow_nonneg hM_nn _)) hlo hp0.le).trans hhi
  have hlhs_simp : ((β - α) * M ^ ((nR - p) / (p * nR))) ^ p =
      (β - α) ^ p * M ^ ((nR - p) / nR) := by
    rw [Real.mul_rpow hsub_pos.le (Real.rpow_nonneg hM_nn _), ← Real.rpow_mul hM_nn]
    congr 2
    field_simp [hp0.ne', hn0.ne']
  rw [hlhs_simp] at hlo_pow
  have hdiv : M ^ ((nR - p) / nR) ≤
      CS ^ p * (eLpNorm f q μ).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) /
        (β - α) ^ (p - 1) := by
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hsub_pos _)]
    have hpow_split : (β - α) ^ (p - 1) * (β - α) = (β - α) ^ p := by
      rw [← Real.rpow_add_one hsub_pos.ne' (p - 1)]
      congr 1
      ring
    have hrhs_eq : CS ^ p * (eLpNorm f q μ).toReal *
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) *
          (β - α) ^ (p - 1) * (β - α) =
        CS ^ p * (β - α) * (eLpNorm f q μ).toReal *
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) *
          (β - α) ^ (p - 1) := by ring
    have hlhs_eq : M ^ ((nR - p) / nR) * (β - α) ^ (p - 1) * (β - α) =
        (β - α) ^ p * M ^ ((nR - p) / nR) := by
      calc M ^ ((nR - p) / nR) * (β - α) ^ (p - 1) * (β - α)
          = M ^ ((nR - p) / nR) * ((β - α) ^ (p - 1) * (β - α)) := by ring
        _ = (β - α) ^ p * M ^ ((nR - p) / nR) := by rw [hpow_split, mul_comm]
    exact le_of_mul_le_mul_right (by linarith) hsub_pos
  have hexp_pos : 0 < nR / (nR - p) := div_pos hn0 hnp_pos
  have hexp_cancel : (nR - p) / nR * (nR / (nR - p)) = 1 := by
    field_simp [hn0.ne', hnp_pos.ne']
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hM_nn _) hdiv hexp_pos.le
  rwa [← Real.rpow_mul hM_nn, hexp_cancel, Real.rpow_one] at hrpow

/-- **Explicit recursive distribution-function bound (`1 < q ≤ ∞`).** For `1 < p < dim E`, bounded
`Ω`, `1 < q` (`q : ℝ≥0∞`), `f ∈ L^q(Ω)`, a weak `p`-Poisson solution `u`, and `0 ≤ α < β`,
`λ_u(β) ≤ (distBoundConst E p * ‖f‖_{L^q(Ω)} * λ_u(α)^{1 - 1 / q} / (β - α)^{p - 1})^{n / (n - p)}`.
-/
theorem absDistFun_le_distBoundConst_ennreal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {q : ℝ≥0∞} (hq1 : 1 < q) {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    {u : W1p0 volume Ω (ENNReal.ofReal p)} (hu : IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
      (distBoundConst E p * (eLpNorm f q (volume.restrict Ω)).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ (1 - (q⁻¹).toReal) /
        (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hnp_pos : 0 < (finrank ℝ E : ℝ) - p := sub_pos.mpr hpn
  have hn0 : (0 : ℝ) < (finrank ℝ E : ℝ) := hp0.trans hpn
  have hsub_pos : 0 < β - α := sub_pos.mpr hαβ
  set μ := volume.restrict (Ω : Set E)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  set u1 := (u : W1p volume Ω (ENNReal.ofReal p))
  set uneg1 := ((-u : W1p0 volume Ω (ENNReal.ofReal p)) : W1p volume Ω (ENNReal.ofReal p))
  have hpos := measureReal_superlevel_le hp1 hpn hΩ hq1 hf hu hα hαβ
  have hneg := measureReal_superlevel_le hp1 hpn hΩ hq1 hf.neg hu.neg hα hαβ
  have hval_neg : ⇑(W1p.value uneg1) =ᵐ[μ] -⇑(W1p.value u1) := by
    simpa only [uneg1, Submodule.coe_neg] using W1p.value_neg_ae u1
  have hdist_neg : absDistFun Ω (W1p.value uneg1) α = absDistFun Ω (W1p.value u1) α :=
    (absDistFun_congr_ae hval_neg α).trans (absDistFun_neg Ω (W1p.value u1) α)
  have hmeas_neg : μ.real {x | β < -W1p.value u1 x} = μ.real {x | β < W1p.value uneg1 x} := by
    have hset : ({x | β < -W1p.value u1 x} : Set E) =ᵐ[μ] {x | β < W1p.value uneg1 x} :=
      hval_neg.mono fun x hx ↦ by simp [hx]
    rw [measureReal_def, measureReal_def, measure_congr hset]
  rw [eLpNorm_neg, hdist_neg, ← hmeas_neg] at hneg
  have hunion : ({x | β < |W1p.value u1 x|} : Set E) =
      {x | β < W1p.value u1 x} ∪ {x | β < -W1p.value u1 x} := by
    ext x
    simp [lt_abs]
  have hsubadd : absDistFun Ω (W1p.value u1) β ≤
      μ.real {x | β < W1p.value u1 x} + μ.real {x | β < -W1p.value u1 x} := by
    rw [absDistFun_def, hunion]
    exact measureReal_union_le _ _
  set CS : ℝ := (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p : ℝ)
  set A : ℝ := (eLpNorm f q μ).toReal *
    absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal) / (β - α) ^ (p - 1)
  have hA_nn : 0 ≤ A := div_nonneg
    (mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (absDistFun_nonneg _ _ _) _))
    (Real.rpow_nonneg hsub_pos.le _)
  have hCS_nn : 0 ≤ CS ^ p := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  set γ : ℝ := (finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)
  have hγ_gt1 : 1 < γ := (one_lt_div hnp_pos).mpr (by linarith)
  have h2_le : (2 : ℝ) ≤ (2 : ℝ) ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le one_le_two hγ_gt1.le
  have h2CS_le : 2 * CS ^ p ≤ distBoundConst E p := le_max_left _ _
  have hsum : absDistFun Ω (W1p.value u1) β ≤ 2 * (CS ^ p * A) ^ γ := by
    have hpos' : μ.real {x | β < W1p.value u1 x} ≤ (CS ^ p * A) ^ γ := by
      simpa only [A, γ, mul_div_assoc, mul_assoc] using hpos
    have hneg' : μ.real {x | β < -W1p.value u1 x} ≤ (CS ^ p * A) ^ γ := by
      simpa only [A, γ, mul_div_assoc, mul_assoc] using hneg
    linarith
  calc absDistFun Ω (W1p.value u1) β
      ≤ 2 * (CS ^ p * A) ^ γ := hsum
    _ ≤ (2 : ℝ) ^ γ * (CS ^ p * A) ^ γ :=
        mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg (mul_nonneg hCS_nn hA_nn) _)
    _ = (2 * CS ^ p * A) ^ γ := by
        rw [← Real.mul_rpow zero_le_two (mul_nonneg hCS_nn hA_nn), mul_assoc]
    _ ≤ (distBoundConst E p * A) ^ γ :=
        Real.rpow_le_rpow (mul_nonneg (mul_nonneg zero_le_two hCS_nn) hA_nn)
          (mul_le_mul_of_nonneg_right h2CS_le hA_nn) (zero_lt_one.trans hγ_gt1).le
    _ = (distBoundConst E p * (eLpNorm f q μ).toReal *
          absDistFun Ω (W1p.value u1) α ^ (1 - (q⁻¹).toReal) /
          (β - α) ^ (p - 1)) ^ γ := by
        dsimp only [A]
        rw [mul_div_assoc', mul_assoc]

/-- **Explicit recursive distribution-function bound (real `1 < q < ∞`).** For `1 < p < dim E`,
bounded `Ω`, `1 < q` (`q : ℝ`), `f ∈ L^q(Ω)`, a weak `p`-Poisson solution `u`, and `0 ≤ α < β`,
`λ_u(β)` is bounded by
`(distBoundConst E p * ‖f‖_{L^q(Ω)} * λ_u(α)^{(q - 1) / q} / (β - α)^{p - 1})^{n / (n - p)}`. -/
theorem absDistFun_le_distBoundConst {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {q : ℝ} (hq1 : 1 < q) {f : E → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω))
    {u : W1p0 volume Ω (ENNReal.ofReal p)} (hu : IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α < β) :
    absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
      (distBoundConst E p * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
        (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have hq_enn : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.mpr hq1
  have hexp : 1 - ((ENNReal.ofReal q)⁻¹).toReal = (q - 1) / q := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hq0.le]
    field_simp [hq0.ne']
  simpa only [hexp] using
    absDistFun_le_distBoundConst_ennreal hp1 hpn hΩ hq_enn hf hu hα hαβ

/-- **Coordinate-free recursive distribution-function bound (`1 < q ≤ ∞`).** On any bounded open
subset `Ω` of a finite-dimensional real inner product space `E` with `1 < p < dim E`, there exists
`C > 0` depending only on `(E, p)` such that every weak `p`-Poisson solution `u` for `f ∈ L^q(Ω)`
(`1 < q ≤ ∞`) satisfies the recursive distribution estimate for all `0 ≤ α < β`. -/
theorem exists_absDistFun_le_finrank_ennreal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C > 0, ∀ {q : ℝ≥0∞}, 1 < q →
      ∀ {f : E → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
        MemLp f q (volume.restrict Ω) →
        IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
        ∀ {α β : ℝ}, 0 ≤ α → α < β →
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
            (C * (eLpNorm f q (volume.restrict Ω)).toReal *
              absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^
                (1 - (q⁻¹).toReal) /
              (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
  refine ⟨distBoundConst E p, distBoundConst_pos E p, ?_⟩
  intro q hq1 f u hf hu α β hα hαβ
  exact absDistFun_le_distBoundConst_ennreal hp1 hpn hΩ hq1 hf hu hα hαβ

/-- **Coordinate-free recursive distribution-function bound (real `1 < q < ∞`).** -/
theorem exists_absDistFun_le_finrank {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < p) (hpn : p < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E)) :
    ∃ C > 0, ∀ {q : ℝ}, 1 < q →
      ∀ {f : E → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
        MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
        IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
        ∀ {α β : ℝ}, 0 ≤ α → α < β →
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
            (C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
              absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
              (β - α) ^ (p - 1)) ^ ((finrank ℝ E : ℝ) / ((finrank ℝ E : ℝ) - p)) := by
  refine ⟨distBoundConst E p, distBoundConst_pos E p, ?_⟩
  intro q hq1 f u hf hu α β hα hαβ
  exact absDistFun_le_distBoundConst hp1 hpn hΩ hq1 hf hu hα hαβ

/-- **Recursive distribution-function bound on `ℝ^n` (`1 < q ≤ ∞`).** For `1 < p < n` and bounded
open `Ω ⊆ ℝ^n`, there exists `C > 0` such that for every `1 < q ≤ ∞`, `f ∈ L^q(Ω)`, weak
`p`-Poisson solution `u`, and `0 ≤ α < β`,
`λ_u(β) ≤ (C ‖f‖_{L^q(Ω)} λ_u(α)^{1 - 1 / q} / (β - α)^{p - 1})^{n / (n - p)}`. -/
theorem exists_absDistFun_le_ennreal {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ {q : ℝ≥0∞}, 1 < q →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
        MemLp f q (volume.restrict Ω) →
        IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
        ∀ {α β : ℝ}, 0 ≤ α → α < β →
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
            (C * (eLpNorm f q (volume.restrict Ω)).toReal *
              absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^
                (1 - (q⁻¹).toReal) /
              (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpn' : p < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by rwa [hfin]
  simpa only [hfin] using exists_absDistFun_le_finrank_ennreal hp1 hpn' hΩ

/-- **Recursive distribution-function bound on `ℝ^n` (real `1 < q < ∞`).** For `1 < p < n` and
bounded open `Ω ⊆ ℝ^n`, there exists `C > 0` such that for every real `1 < q`, `f ∈ L^q(Ω)`, weak
`p`-Poisson solution `u`, and `0 ≤ α < β`,
`λ_u(β) ≤ (C ‖f‖_{L^q(Ω)} λ_u(α)^{(q - 1) / q} / (β - α)^{p - 1})^{n / (n - p)}`. -/
theorem exists_absDistFun_le {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ {q : ℝ}, 1 < q →
      ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
        MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
        IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
        ∀ {α β : ℝ}, 0 ≤ α → α < β →
          absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
            (C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
              absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
              (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)) := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  have hpn' : p < (finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) := by rwa [hfin]
  simpa only [hfin] using exists_absDistFun_le_finrank hp1 hpn' hΩ

/-- **Necessity of `0 ≤ α` in Lemma 2 (line 110).** Omitting `0 ≤ α` makes the
recursive distribution estimate false for every `C : ℝ` on any nonempty bounded open domain
`Ω ⊆ ℝ^n` with `1 < p < n` and `1 < q`: taking `f = 0`, `u = 0`, `α = -2`, and `β = -1` gives
`λ_u(-1) = m(Ω) > 0` while the right-hand side evaluates to `0`. -/
theorem not_exists_absDistFun_le_of_nonneg_omitted {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {p q : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < p) (hpn : p < (n : ℝ))
    (hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩ_bd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) (hq1 : 1 < q) :
    ¬ ∃ C : ℝ, ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : W1p0 volume Ω (ENNReal.ofReal p)},
      MemLp f (ENNReal.ofReal q) (volume.restrict Ω) →
      IsWeakPPoissonSol Ω (ENNReal.ofReal p) f u →
      ∀ {α β : ℝ}, α < β →
        absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) β ≤
          (C * (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal *
            absDistFun Ω (W1p.value (u : W1p volume Ω (ENNReal.ofReal p))) α ^ ((q - 1) / q) /
            (β - α) ^ (p - 1)) ^ ((n : ℝ) / ((n : ℝ) - p)) := by
  rintro ⟨C, hC⟩
  have hq_gt1 : 1 < q := hq1
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (n : ℝ) := hp0.trans hpn
  have hnp_pos : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hexp_ne : (n : ℝ) / ((n : ℝ) - p) ≠ 0 := (div_pos hn0 hnp_pos).ne'
  have hzero_val :
      ⇑(W1p.value ((0 : W1p0 volume Ω (ENNReal.ofReal p)) :
          W1p volume Ω (ENNReal.ofReal p))) =ᵐ[volume.restrict (Ω : Set _)]
        (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
    have hv : W1p.value ((0 : W1p0 volume Ω (ENNReal.ofReal p)) :
        W1p volume Ω (ENNReal.ofReal p)) = 0 := by
      rw [Submodule.coe_zero, ← W1p.valueL_apply, map_zero]
    rw [hv]
    exact Lp.coeFn_zero _ _ _
  have hbound := hC (f := (0 : EuclideanSpace ℝ (Fin n) → ℝ))
    (u := (0 : W1p0 volume Ω (ENNReal.ofReal p))) MemLp.zero
    (IsWeakPPoissonSol.zero Ω (ENNReal.ofReal p)) (by norm_num : (-2 : ℝ) < -1)
  have heLp0 : eLpNorm (0 : EuclideanSpace ℝ (Fin n) → ℝ) (ENNReal.ofReal q)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) = 0 := eLpNorm_zero
  rw [absDistFun_congr_ae hzero_val (-1), absDistFun_of_neg _ _ (by norm_num),
    heLp0, ENNReal.toReal_zero, mul_zero, zero_mul, zero_div,
    Real.zero_rpow hexp_ne] at hbound
  have hvol_pos : 0 < volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bd.measure_lt_top.ne
  exact hvol_pos.not_ge hbound

end DistributionBound

end Papers.arxiv_2309_07274

end
