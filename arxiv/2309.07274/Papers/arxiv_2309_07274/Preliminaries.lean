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

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.WeakSolution
public import PaperLib.MeasureTheory.Function.SobolevConjugate
public import TauCeti.Analysis.Sobolev.Embedding

import PaperLib.Analysis.Sobolev.Stampacchia.Clamp
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving

/-!
# Preliminaries for Singular Solutions to `p`-Poisson Equations

This module formalizes Section 2 (Preliminaries) of Sullivan Francis MacDonald,
*Regularity of Singular Solutions to `p`-Poisson Equations* (`arXiv:2309.07274v1`).

We define the distribution function `λ_f(α) = m({x ∈ Ω : |f(x)| > α})` on a measurable domain,
establish the layer-cake representation `∫_Ω |f|^q dx = ∫_0^∞ q α^{q-1} λ_f(α) dα` together with
its `L^q` membership and norm-bound consequences, record the Sobolev conjugate exponent
`n p / (n - p)`, its Hölder dual `n p / (n p - n + p)`, and the critical `p`-Poisson regularity
exponent `(p - 1) q n / (n - p q)`, specialize the Gagliardo–Nirenberg–Sobolev inequality on
`W^{1,p}_0(Ω)`, and formalize weak solutions of the homogeneous Dirichlet `p`-Poisson problem
`-div(|∇u|^{p-2} ∇u) = f` together with bounded-test-function density (`f ∈ L^1(Ω)`), full
`W^{1,p}_0(Ω)` test-function equivalence (`f ∈ L^q(Ω)` for `q ≥ n p / (n p - n + p)`), and
zero-source uniqueness on bounded domains.

## Main declarations

* `Papers.«arxiv-2309.07274».absDistFun`, `Papers.«arxiv-2309.07274».absDistFun_nonneg`,
  `Papers.«arxiv-2309.07274».absDistFun_le_measureReal`,
  `Papers.«arxiv-2309.07274».ofReal_absDistFun`,
  `Papers.«arxiv-2309.07274».antitone_absDistFun`, `Papers.«arxiv-2309.07274».absDistFun_congr_ae`,
  `Papers.«arxiv-2309.07274».absDistFun_const_smul`,
  `Papers.«arxiv-2309.07274».measurable_absDistFun`: distribution function of `|f|` on `Ω` and its
  basic properties.
* `Papers.«arxiv-2309.07274».lintegral_rpow_abs_eq_dist`,
  `Papers.«arxiv-2309.07274».memLp_iff_integrableOn_absDistFun`,
  `Papers.«arxiv-2309.07274».integral_abs_rpow_eq_integral_absDistFun`,
  `Papers.«arxiv-2309.07274».toReal_eLpNorm_rpow_eq_integral_absDistFun`,
  `Papers.«arxiv-2309.07274».toReal_eLpNorm_le_of_integral_absDistFun_le`: Cavalieri / layer-cake
  identities and `L^r` norm bounds from distribution-function integrals.
* `Papers.«arxiv-2309.07274».sobolevDualExponent`,
  `Papers.«arxiv-2309.07274».one_lt_sobolevDualExponent`,
  `Papers.«arxiv-2309.07274».sobolevDualExponent_lt_div`,
  `Papers.«arxiv-2309.07274».holderConjugate_sobolevConjugateExp_sobolevDualExponent`,
  `Papers.«arxiv-2309.07274».pPoissonCritExponent`,
  `Papers.«arxiv-2309.07274».pPoissonCritExponent_pos`,
  `Papers.«arxiv-2309.07274».sobolevConjugateExp_le_pPoissonCritExponent_iff`,
  `Papers.«arxiv-2309.07274».sobolevConjugateExp_lt_pPoissonCritExponent_iff`,
  `Papers.«arxiv-2309.07274».memLp_value_sobolevConjugateExp`,
  `Papers.«arxiv-2309.07274».toReal_eLpNorm_value_le_mul_norm_gradient`,
  `Papers.«arxiv-2309.07274».memLp_value_sobolevConjugateExp_ofReal`,
  `Papers.«arxiv-2309.07274».toReal_eLpNorm_value_ofReal_le_mul_norm_gradient`: Sobolev conjugate,
  dual, and critical `p`-Poisson exponents and the Sobolev inequality on `W^{1,p}_0(Ω)`.
* `Papers.«arxiv-2309.07274».IsWeakPPoissonSol`,
  `Papers.«arxiv-2309.07274».isWeakPPoissonSol_iff_pLaplacePairing`,
  `Papers.«arxiv-2309.07274».isWeakPPoissonSol_two_iff`,
  `Papers.«arxiv-2309.07274».IsWeakPPoissonSol.smul_of_pos`,
  `Papers.«arxiv-2309.07274».IsWeakPPoissonSol.pLaplacePairing_eq_of_ae_abs_le`,
  `Papers.«arxiv-2309.07274».IsWeakPPoissonSol.pLaplacePairing_eq_of_memLp_of_ae_abs_le`,
  `Papers.«arxiv-2309.07274».integrable_mul_value_w1p0`,
  `Papers.«arxiv-2309.07274».sourceFunctionalL`,
  `Papers.«arxiv-2309.07274».isWeakPPoissonSol_iff_forall_w1p0`,
  `Papers.«arxiv-2309.07274».isWeakPPoissonSol_iff_isWeakPLaplaceDirichletSol`,
  `Papers.«arxiv-2309.07274».IsWeakPPoissonSol.eq_zero_of_ae_zero`: weak `p`-Poisson solutions,
  density of `C_c^∞(Ω)` against bounded and general `W^{1,p}_0(Ω)` test functions, and uniqueness
  for zero source on bounded domains.

## Source correspondence

* `arXiv.tex`, Section 2 (`arXiv:2309.07274v1`):
  * Line 81 (distribution function `λ_f`): `Papers.«arxiv-2309.07274».absDistFun`.
  * Eq. (3) (lines 82–85): `Papers.«arxiv-2309.07274».lintegral_rpow_abs_eq_dist`,
    `Papers.«arxiv-2309.07274».memLp_iff_integrableOn_absDistFun`,
    `Papers.«arxiv-2309.07274».integral_abs_rpow_eq_integral_absDistFun`,
    `Papers.«arxiv-2309.07274».toReal_eLpNorm_rpow_eq_integral_absDistFun`,
    `Papers.«arxiv-2309.07274».toReal_eLpNorm_le_of_integral_absDistFun_le`.
  * Line 64, line 88, line 98 (Sobolev inequality and exponents):
    `Papers.«arxiv-2309.07274».sobolevDualExponent`,
    `Papers.«arxiv-2309.07274».pPoissonCritExponent`,
    `Papers.«arxiv-2309.07274».memLp_value_sobolevConjugateExp_ofReal`,
    `Papers.«arxiv-2309.07274».toReal_eLpNorm_value_ofReal_le_mul_norm_gradient`.
  * Eqs. (1) and (4) (lines 48–53, 91–99):
    `Papers.«arxiv-2309.07274».IsWeakPPoissonSol`,
    `Papers.«arxiv-2309.07274».IsWeakPPoissonSol.pLaplacePairing_eq_of_ae_abs_le`,
    `Papers.«arxiv-2309.07274».integrable_mul_value_w1p0`,
    `Papers.«arxiv-2309.07274».sourceFunctionalL`,
    `Papers.«arxiv-2309.07274».isWeakPPoissonSol_iff_forall_w1p0`,
    `Papers.«arxiv-2309.07274».isWeakPPoissonSol_iff_isWeakPLaplaceDirichletSol`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module PaperLib.MeasureTheory Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2309_07274

/-! ### 1. Distribution function of `|f|` on a domain -/

section DistributionFunction

variable {E : Type*} [MeasureSpace E]

/-- The distribution function `λ_f(α) = m({x ∈ Ω : |f(x)| > α})` of a real-valued function `f` on
`Ω` with respect to ambient volume. -/
@[nolint defsWithUnderscore]
def absDistFun (Ω : Set E) (f : E → ℝ) (α : ℝ) : ℝ :=
  (volume.restrict Ω).real {x | α < |f x|}

/-- Definitional formula for `absDistFun Ω f α`. -/
theorem absDistFun_def (Ω : Set E) (f : E → ℝ) (α : ℝ) :
    absDistFun Ω f α = (volume.restrict Ω).real {x | α < |f x|} := by rfl

/-- Nonnegativity of the distribution function `absDistFun Ω f α`. -/
theorem absDistFun_nonneg (Ω : Set E) (f : E → ℝ) (α : ℝ) : 0 ≤ absDistFun Ω f α :=
  measureReal_nonneg

/-- On a domain `Ω` of finite volume, `absDistFun Ω f α` is bounded above by `volume.real Ω`. -/
theorem absDistFun_le_measureReal {Ω : Set E} (hΩ : volume Ω ≠ ∞) (f : E → ℝ) (α : ℝ) :
    absDistFun Ω f α ≤ volume.real Ω := by
  have hlt : (volume.restrict Ω) {x | α < |f x|} ≤ volume Ω :=
    (measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω)
  exact ENNReal.toReal_mono hΩ hlt

/-- On a domain `Ω` of finite volume, `ENNReal.ofReal (absDistFun Ω f α)` recovers the restricted
measure `(volume.restrict Ω) {x | α < |f x|}`. -/
theorem ofReal_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞) (f : E → ℝ) (α : ℝ) :
    ENNReal.ofReal (absDistFun Ω f α) = (volume.restrict Ω) {x | α < |f x|} := by
  have hfin : (volume.restrict Ω) {x | α < |f x|} ≠ ∞ :=
    ne_top_of_le_ne_top hΩ
      ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω))
  exact ENNReal.ofReal_toReal hfin

/-- On a domain `Ω` of finite volume, `α ↦ absDistFun Ω f α` is antitone. -/
theorem antitone_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞) (f : E → ℝ) :
    Antitone (absDistFun Ω f) := fun α₁ α₂ h12 ↦ by
  have hfin : (volume.restrict Ω) {x | α₁ < |f x|} ≠ ∞ :=
    ne_top_of_le_ne_top hΩ
      ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ Ω))
  exact ENNReal.toReal_mono hfin (measure_mono fun _ hx ↦ h12.trans_lt hx)

/-- Almost-everywhere congruence on `Ω` preserves `absDistFun`. -/
theorem absDistFun_congr_ae {Ω : Set E} {f g : E → ℝ} (hfg : f =ᵐ[volume.restrict Ω] g) (α : ℝ) :
    absDistFun Ω f α = absDistFun Ω g α := by
  have hset : ({x | α < |f x|} : Set E) =ᵐ[volume.restrict Ω] {x | α < |g x|} :=
    hfg.mono fun _ hx ↦ by simp [hx]
  simp only [absDistFun, measureReal_def, measure_congr hset]

/-- Evenness under negation of the function: `absDistFun Ω (-f) α = absDistFun Ω f α`. -/
@[simp, grind =] theorem absDistFun_neg (Ω : Set E) (f : E → ℝ) (α : ℝ) :
    absDistFun Ω (-f) α = absDistFun Ω f α := by
  simp [absDistFun]

/-- Invariance under pointwise absolute value: `absDistFun Ω |f| α = absDistFun Ω f α`. -/
@[simp, grind =] theorem absDistFun_abs (Ω : Set E) (f : E → ℝ) (α : ℝ) :
    absDistFun Ω |f| α = absDistFun Ω f α := by
  simp [absDistFun]

/-- For `0 ≤ α`, the distribution function of the zero function vanishes at `α`. -/
@[simp, grind =] theorem absDistFun_zero_fun (Ω : Set E) {α : ℝ} (hα : 0 ≤ α) :
    absDistFun Ω 0 α = 0 := by
  have hempty : ({x : E | α < |(0 : E → ℝ) x|} : Set E) = ∅ := by
    ext x; simp [not_lt.mpr hα]
  rw [absDistFun, hempty]
  simp

/-- At any negative threshold `α < 0`, `absDistFun Ω f α` equals `volume.real Ω`. -/
theorem absDistFun_of_neg (Ω : Set E) (f : E → ℝ) {α : ℝ} (hα : α < 0) :
    absDistFun Ω f α = volume.real Ω := by
  have huniv : ({x : E | α < |f x|} : Set E) = univ :=
    eq_univ_of_forall fun x ↦ hα.trans_le (abs_nonneg (f x))
  rw [absDistFun, huniv, measureReal_def, Measure.restrict_apply_univ, measureReal_def]

/-- Scaling law `λ_{c f}(α) = λ_f(α / |c|)` for every nonzero scalar `c ≠ 0`. -/
theorem absDistFun_const_smul {c : ℝ} (hc : c ≠ 0) (Ω : Set E) (f : E → ℝ) (α : ℝ) :
    absDistFun Ω (c • f) α = absDistFun Ω f (α / |c|) := by
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  have hset : ({x : E | α < |(c • f) x|} : Set E) = {x : E | α / |c| < |f x|} := by
    ext x
    simp only [mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, abs_mul, div_lt_iff₀' hc_pos]
  rw [absDistFun, absDistFun, hset]

/-- Borel measurability of `α ↦ absDistFun Ω f α` on `ℝ`. -/
theorem measurable_absDistFun (Ω : Set E) (f : E → ℝ) : Measurable (absDistFun Ω f) := by
  have hanti : Antitone (fun α : ℝ ↦ (volume.restrict Ω) {x | α < |f x|}) :=
    fun _ _ h12 ↦ measure_mono fun _ hx ↦ h12.trans_lt hx
  exact ENNReal.measurable_toReal.comp hanti.measurable

/-! ### 2. Layer-cake representation and `L^q` norm estimates -/

/-- Unconditional `ℝ≥0∞` layer-cake identity
`∫⁻ x in Ω, |f x|^q = ∫⁻ α in (0, ∞), q α^{q - 1} (volume.restrict Ω) {x | α < |f x|}`
for `0 < q` and `(volume.restrict Ω)`-a.e. measurable `f`. -/
theorem lintegral_rpow_abs_eq_dist {Ω : Set E} {f : E → ℝ} {q : ℝ} (hq : 0 < q)
    (hf : AEMeasurable f (volume.restrict Ω)) :
    ∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ q) =
      ∫⁻ α in Ioi (0 : ℝ),
        ENNReal.ofReal (q * α ^ (q - 1)) * (volume.restrict Ω) {x | α < |f x|} := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict Ω)
    (Eventually.of_forall fun x ↦ abs_nonneg (f x)) hf.norm hq]
  have hmeas : Measurable (fun α : ℝ ↦
      (volume.restrict Ω) {x | α < |f x|} * ENNReal.ofReal (α ^ (q - 1))) := by
    have hanti : Antitone (fun α : ℝ ↦ (volume.restrict Ω) {x | α < |f x|}) :=
      fun _ _ h12 ↦ measure_mono fun _ hx ↦ h12.trans_lt hx
    exact hanti.measurable.mul ((measurable_id.pow_const (q - 1)).ennreal_ofReal)
  rw [← lintegral_const_mul'' (ENNReal.ofReal q) hmeas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
  have hα_pos : 0 < α := mem_Ioi.mp hα
  rw [ENNReal.ofReal_mul hq.le, mul_assoc, mul_comm ((volume.restrict Ω) _)]

private lemma lintegral_enorm_rpow_eq_lintegral_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞)
    {f : E → ℝ} {q : ℝ} (hq : 0 < q) (hf : AEMeasurable f (volume.restrict Ω)) :
    ∫⁻ x in Ω, ‖f x‖ₑ ^ q =
      ∫⁻ α in Ioi (0 : ℝ), ENNReal.ofReal (q * α ^ (q - 1) * absDistFun Ω f α) := by
  have hlhs : (∫⁻ x in Ω, ‖f x‖ₑ ^ q) = ∫⁻ x in Ω, ENNReal.ofReal (|f x| ^ q) := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hlhs, lintegral_rpow_abs_eq_dist hq hf]
  refine setLIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
  have hα_pos : 0 < α := mem_Ioi.mp hα
  have hcoef : 0 ≤ q * α ^ (q - 1) := mul_nonneg hq.le (Real.rpow_nonneg hα_pos.le _)
  rw [← ofReal_absDistFun hΩ f α, ← ENNReal.ofReal_mul hcoef]

/-- Characterization of `L^q(Ω)` membership (`0 < q`, `volume Ω ≠ ∞`) via integrability of
`α ↦ q * α ^ (q - 1) * absDistFun Ω f α` on `(0, ∞)`. -/
theorem memLp_iff_integrableOn_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞) {f : E → ℝ} {q : ℝ}
    (hq : 0 < q) (hf : AEStronglyMeasurable f (volume.restrict Ω)) :
    MemLp f (ENNReal.ofReal q) (volume.restrict Ω) ↔
      IntegrableOn (fun α ↦ q * α ^ (q - 1) * absDistFun Ω f α) (Ioi 0) volume := by
  set g : ℝ → ℝ := fun α ↦ q * α ^ (q - 1) * absDistFun Ω f α
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hg_meas : Measurable g :=
    ((measurable_const.mul (measurable_id.pow_const (q - 1))).mul (measurable_absDistFun Ω f))
  have hl : (∫⁻ x in Ω, ‖f x‖ₑ ^ q) = ∫⁻ α in Ioi (0 : ℝ), ‖g α‖ₑ := by
    rw [lintegral_enorm_rpow_eq_lintegral_absDistFun hΩ hq hf.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun α hα ↦ ?_
    have hnn : 0 ≤ g α := mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg (mem_Ioi.mp hα).le _))
      (absDistFun_nonneg Ω f α)
    rw [Real.eNorm_eq_ofReal hnn]
  have hg_aesm : AEStronglyMeasurable g (volume.restrict (Ioi 0)) := hg_meas.aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hf, hq_toReal,
    ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq), hl, ← hasFiniteIntegral_iff_eNorm]
  exact ⟨fun h ↦ ⟨hg_aesm, h⟩, fun h ↦ h.hasFiniteIntegral⟩

/-- **Layer-cake identity (Eq. (3)).** For `0 < q`, `volume Ω ≠ ∞`, and
`f ∈ L^q(Ω)`, `∫ x in Ω, |f x| ^ q = ∫ α in Ioi 0, q * α ^ (q - 1) * absDistFun Ω f α`. -/
theorem integral_abs_rpow_eq_integral_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞) {f : E → ℝ}
    {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω)) :
    ∫ x in Ω, |f x| ^ q = ∫ α in Ioi (0 : ℝ), q * α ^ (q - 1) * absDistFun Ω f α := by
  have hf_meas : AEMeasurable (fun x ↦ |f x| ^ q) (volume.restrict Ω) :=
    hf.aestronglyMeasurable.aemeasurable.norm.pow_const q
  have hg_meas : Measurable (fun α : ℝ ↦ q * α ^ (q - 1) * absDistFun Ω f α) :=
    (measurable_const.mul (measurable_id.pow_const (q - 1))).mul (measurable_absDistFun Ω f)
  have hg_nn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun α ↦ q * α ^ (q - 1) * absDistFun Ω f α := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with α hα
    exact mul_nonneg (mul_nonneg hq.le (Real.rpow_nonneg (mem_Ioi.mp hα).le _))
      (absDistFun_nonneg Ω f α)
  rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg (f x)) q)
      hf_meas.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae hg_nn hg_meas.aestronglyMeasurable]
  congr 1
  rw [← lintegral_enorm_rpow_eq_lintegral_absDistFun hΩ hq hf.aestronglyMeasurable.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

/-- Layer-cake representation of `(eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ q`
for `0 < q`, `volume Ω ≠ ∞`, and `f ∈ L^q(Ω)`. -/
theorem toReal_eLpNorm_rpow_eq_integral_absDistFun {Ω : Set E} (hΩ : volume Ω ≠ ∞) {f : E → ℝ}
    {q : ℝ} (hq : 0 < q) (hf : MemLp f (ENNReal.ofReal q) (volume.restrict Ω)) :
    (eLpNorm f (ENNReal.ofReal q) (volume.restrict Ω)).toReal ^ q =
      ∫ α in Ioi (0 : ℝ), q * α ^ (q - 1) * absDistFun Ω f α := by
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq).ne'
  have hq_top : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hI_nn : 0 ≤ ∫ x in Ω, ‖f x‖ ^ q :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) q
  rw [hf.eLpNorm_eq_integral_rpow_norm hq0 hq_top, hq_toReal,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hI_nn _), Real.rpow_inv_rpow hI_nn hq.ne']
  simp_rw [Real.norm_eq_abs]
  exact integral_abs_rpow_eq_integral_absDistFun hΩ hq hf

/-- Quantitative `L^r(Ω)` membership and norm bound from an upper bound `B ^ r` on the layer-cake
distribution integral `∫_0^∞ r α^{r-1} λ_f(α) dα`. -/
theorem toReal_eLpNorm_le_of_integral_absDistFun_le {Ω : Set E} (hΩ : volume Ω ≠ ∞) {f : E → ℝ}
    {r B : ℝ} (hf : AEStronglyMeasurable f (volume.restrict Ω)) (hr : 0 < r) (hB : 0 ≤ B)
    (hint : IntegrableOn (fun α ↦ r * α ^ (r - 1) * absDistFun Ω f α) (Ioi 0) volume)
    (hle : ∫ α in Ioi (0 : ℝ), r * α ^ (r - 1) * absDistFun Ω f α ≤ B ^ r) :
    MemLp f (ENNReal.ofReal r) (volume.restrict Ω) ∧
      (eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤ B := by
  have hmem : MemLp f (ENNReal.ofReal r) (volume.restrict Ω) :=
    (memLp_iff_integrableOn_absDistFun hΩ hr hf).mpr hint
  refine ⟨hmem, ?_⟩
  have hrpow : (eLpNorm f (ENNReal.ofReal r) (volume.restrict Ω)).toReal ^ r ≤ B ^ r :=
    (toReal_eLpNorm_rpow_eq_integral_absDistFun hΩ hr hmem).trans_le hle
  exact (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg hB hr).mp hrpow

end DistributionFunction

/-! ### 3. Sobolev conjugate, dual exponent, critical `p`-Poisson exponent, and Sobolev bound -/

section SobolevExponents

/-- The Hölder conjugate `(p*)' = n * p / (n * p - n + p)` of the Sobolev conjugate exponent
`p* = n * p / (n - p)` in dimension `n`. -/
@[nolint defsWithUnderscore]
def sobolevDualExponent (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * p / ((n : ℝ) * p - (n : ℝ) + p)

/-- Definitional formula for `sobolevDualExponent n p`. -/
theorem sobolevDualExponent_def (n : ℕ) (p : ℝ) :
    sobolevDualExponent n p = (n : ℝ) * p / ((n : ℝ) * p - (n : ℝ) + p) := by rfl

private lemma sobolevDualExponent_denom_pos {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    0 < (n : ℝ) * p - (n : ℝ) + p := by
  have hn0 : (0 : ℝ) < (n : ℝ) := (zero_lt_one.trans_le hp1).trans hpn
  have h : (n : ℝ) * p - (n : ℝ) + p = (n : ℝ) * (p - 1) + p := by ring
  rw [h]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hn0.le (sub_nonneg.mpr hp1))
    (zero_lt_one.trans_le hp1)

/-- For `1 ≤ p < n`, the Sobolev dual exponent `n * p / (n * p - n + p)` strictly exceeds `1`. -/
theorem one_lt_sobolevDualExponent {n : ℕ} {p : ℝ} (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    1 < sobolevDualExponent n p := by
  rw [sobolevDualExponent_def, one_lt_div (sobolevDualExponent_denom_pos hp1 hpn)]
  linarith

/-- For `1 < p < n`, the Sobolev dual exponent satisfies `sobolevDualExponent n p < n / p`. -/
theorem sobolevDualExponent_lt_div {n : ℕ} {p : ℝ} (hp1 : 1 < p) (hpn : p < (n : ℝ)) :
    sobolevDualExponent n p < (n : ℝ) / p := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hn0 : (0 : ℝ) < (n : ℝ) := hp0.trans hpn
  rw [sobolevDualExponent_def, div_lt_div_iff₀ (sobolevDualExponent_denom_pos hp1.le hpn) hp0]
  have hprod : 0 < (n : ℝ) * ((n : ℝ) - p) * (p - 1) :=
    mul_pos (mul_pos hn0 (sub_pos.mpr hpn)) (sub_pos.mpr hp1)
  nlinarith

/-- Reciprocal formula `(sobolevDualExponent n p)⁻¹ = 1 - p⁻¹ + (n : ℝ)⁻¹` for `0 < p` and
`0 < n`. -/
theorem inv_sobolevDualExponent_eq {n : ℕ} {p : ℝ} (hp : 0 < p) (hn : 0 < n) :
    (sobolevDualExponent n p)⁻¹ = 1 - p⁻¹ + (n : ℝ)⁻¹ := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [sobolevDualExponent_def, inv_div]
  field_simp [hp.ne', hn_ne]

/-- For `1 ≤ p < n`, `sobolevConjugateExp n p` and `sobolevDualExponent n p` are Hölder conjugate
real exponents. -/
theorem holderConjugate_sobolevConjugateExp_sobolevDualExponent {n : ℕ} {p : ℝ}
    (hp1 : 1 ≤ p) (hpn : p < (n : ℝ)) :
    Real.HolderConjugate (sobolevConjugateExp n p) (sobolevDualExponent n p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hn0 : 0 < n := Nat.cast_pos.mp (hp0.trans hpn)
  rw [Real.holderConjugate_iff]
  refine ⟨one_lt_sobolevConjugateExp hp1 hpn, ?_⟩
  rw [inv_sobolevConjugateExp_eq hp0 hpn, inv_sobolevDualExponent_eq hp0 hn0]
  ring

/-- The critical `p`-Poisson Lebesgue exponent `(p - 1) * q * n / (n - p * q)` in dimension `n`. -/
@[nolint defsWithUnderscore]
def pPoissonCritExponent (n : ℕ) (p q : ℝ) : ℝ :=
  (p - 1) * q * (n : ℝ) / ((n : ℝ) - p * q)

/-- Definitional formula for `pPoissonCritExponent n p q`. -/
theorem pPoissonCritExponent_def (n : ℕ) (p q : ℝ) :
    pPoissonCritExponent n p q = (p - 1) * q * (n : ℝ) / ((n : ℝ) - p * q) := by rfl

/-- Positivity of `pPoissonCritExponent n p q` in the subcritical source range `1 < p`, `0 < q`,
and `q < n / p`. -/
theorem pPoissonCritExponent_pos {n : ℕ} {p q : ℝ} (hp1 : 1 < p) (hq0 : 0 < q)
    (hqn : q < (n : ℝ) / p) : 0 < pPoissonCritExponent n p q := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p * q < (n : ℝ) := by linarith [(lt_div_iff₀ hp0).mp hqn]
  have hn0 : (0 : ℝ) < (n : ℝ) := (mul_pos hp0 hq0).trans hpq
  exact div_pos (mul_pos (mul_pos (sub_pos.mpr hp1) hq0) hn0) (sub_pos.mpr hpq)

private lemma pPoissonCritExponent_sub_sobolevConjugateExp {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hqn : q < (n : ℝ) / p) :
    pPoissonCritExponent n p q - sobolevConjugateExp n p =
      (n : ℝ) * ((n : ℝ) * p - (n : ℝ) + p) / (((n : ℝ) - p) * ((n : ℝ) - p * q)) *
        (q - sobolevDualExponent n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p * q < (n : ℝ) := by linarith [(lt_div_iff₀ hp0).mp hqn]
  have hden1 : ((n : ℝ) - p) ≠ 0 := (sub_pos.mpr hpn).ne'
  have hden2 : ((n : ℝ) - p * q) ≠ 0 := (sub_pos.mpr hpq).ne'
  have hden_dual : ((n : ℝ) * p - (n : ℝ) + p) ≠ 0 :=
    (sobolevDualExponent_denom_pos hp1.le hpn).ne'
  rw [sobolevConjugateExp_def, pPoissonCritExponent_def, sobolevDualExponent_def]
  field_simp [hden1, hden2, hden_dual]
  ring

private lemma pPoissonCritExponent_sub_factor_pos {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hqn : q < (n : ℝ) / p) :
    0 < (n : ℝ) * ((n : ℝ) * p - (n : ℝ) + p) / (((n : ℝ) - p) * ((n : ℝ) - p * q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hpq : p * q < (n : ℝ) := by linarith [(lt_div_iff₀ hp0).mp hqn]
  exact div_pos (mul_pos (hp0.trans hpn) (sobolevDualExponent_denom_pos hp1.le hpn))
    (mul_pos (sub_pos.mpr hpn) (sub_pos.mpr hpq))

/-- In the subcritical range `1 < p < n` and `q < n / p`, the critical `p`-Poisson exponent at
least equals the Sobolev conjugate `n * p / (n - p)` if and only if
`sobolevDualExponent n p ≤ q`. -/
theorem sobolevConjugateExp_le_pPoissonCritExponent_iff {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hqn : q < (n : ℝ) / p) :
    sobolevConjugateExp n p ≤ pPoissonCritExponent n p q ↔ sobolevDualExponent n p ≤ q := by
  rw [← sub_nonneg, pPoissonCritExponent_sub_sobolevConjugateExp hp1 hpn hqn,
    mul_nonneg_iff_of_pos_left (pPoissonCritExponent_sub_factor_pos hp1 hpn hqn), sub_nonneg]

/-- Strict counterpart: for `1 < p < n` and `q < n / p`,
`sobolevConjugateExp n p < pPoissonCritExponent n p q ↔ sobolevDualExponent n p < q`. -/
theorem sobolevConjugateExp_lt_pPoissonCritExponent_iff {n : ℕ} {p q : ℝ}
    (hp1 : 1 < p) (hpn : p < (n : ℝ)) (hqn : q < (n : ℝ) / p) :
    sobolevConjugateExp n p < pPoissonCritExponent n p q ↔ sobolevDualExponent n p < q := by
  rw [← sub_pos, pPoissonCritExponent_sub_sobolevConjugateExp hp1 hpn hqn,
    mul_pos_iff_of_pos_left (pPoissonCritExponent_sub_factor_pos hp1 hpn hqn), sub_pos]

private lemma inv_ofReal_sobolevConjugateExp_add_inv_nat {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpn : p.toReal < (n : ℝ)) :
    (ENNReal.ofReal (sobolevConjugateExp n p.toReal))⁻¹ + (n : ℝ≥0∞)⁻¹ = p⁻¹ := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp0 : 0 < p.toReal := zero_lt_one.trans_le hp1
  have hn0 : (0 : ℝ) < (n : ℝ) := hp0.trans hpn
  have hpstar0 : 0 < sobolevConjugateExp n p.toReal := sobolevConjugateExp_pos hp0 hpn
  have hreal : (sobolevConjugateExp n p.toReal)⁻¹ + (n : ℝ)⁻¹ = p.toReal⁻¹ := by
    linarith [inv_sobolevConjugateExp_eq hp0 hpn]
  have hp_eq : p = ENNReal.ofReal p.toReal := (ENNReal.ofReal_toReal hp_top).symm
  have hcast : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_natCast _).symm
  conv_rhs => rw [hp_eq]
  rw [hcast, ← ENNReal.ofReal_inv_of_pos hpstar0, ← ENNReal.ofReal_inv_of_pos hn0,
    ← ENNReal.ofReal_inv_of_pos hp0,
    ← ENNReal.ofReal_add (inv_nonneg.mpr hpstar0.le) (inv_nonneg.mpr hn0.le), hreal]

private lemma holderConjugate_ennreal_dual_conjugate {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpn : p.toReal < (n : ℝ)) :
    (ENNReal.ofReal (sobolevDualExponent n p.toReal)).HolderConjugate
      (ENNReal.ofReal (sobolevConjugateExp n p.toReal)) := by
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hconj := (holderConjugate_sobolevConjugateExp_sobolevDualExponent hp1 hpn).symm
  exact ENNReal.holderConjugate_iff.mpr hconj.inv_add_inv_ennreal

end SobolevExponents

section SobolevInequality

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {Ω : Opens E}

/-- Every `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < ∞`, `p.toReal < dim E`) belongs to
`L^{n p / (n - p)}(Ω)`. -/
theorem memLp_value_sobolevConjugateExp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hpn : p.toReal < (finrank ℝ E : ℝ)) (u : W1p0 volume Ω p) :
    MemLp (W1p.value (u : W1p volume Ω p))
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p.toReal)) (volume.restrict Ω) :=
  W1p0.memLp_value ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExp_add_inv_nat hp_top hpn) u

/-- Real-valued Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}_0(Ω)` for `1 ≤ p < ∞` with
`p.toReal < dim E`: `‖u‖_{L^{p*}(Ω)} ≤ C(E, p) ‖∇u‖_{L^p(Ω)}`. -/
theorem toReal_eLpNorm_value_le_mul_norm_gradient {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (hpn : p.toReal < (finrank ℝ E : ℝ)) (u : W1p0 volume Ω p) :
    (eLpNorm (W1p.value (u : W1p volume Ω p))
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p.toReal)) (volume.restrict Ω)).toReal ≤
        SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p.toReal *
          ‖W1p.gradient (u : W1p volume Ω p)‖ := by
  have h := W1p.eLpNorm_value_le_mul_enorm_gradient ENNReal.ofReal_ne_top
    (inv_ofReal_sobolevConjugateExp_add_inv_nat hp_top hpn) u.2
  have hfin : (SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p.toReal : ℝ≥0∞) *
      ‖W1p.gradient (u : W1p volume Ω p)‖ₑ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top eNorm_ne_top
  simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono hfin h

/-- Real-exponent `L^{p*}(Ω)` membership for `u ∈ W^{1,p}_0(Ω)` (`1 ≤ p < dim E`). -/
theorem memLp_value_sobolevConjugateExp_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hpn : p < (finrank ℝ E : ℝ)) (u : W1p0 volume Ω (ENNReal.ofReal p)) :
    MemLp (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) (volume.restrict Ω) := by
  have hp0 : 0 ≤ p := zero_le_one.trans (ENNReal.one_le_ofReal.mp Fact.out)
  have hpn' : (ENNReal.ofReal p).toReal < (finrank ℝ E : ℝ) := by
    rwa [ENNReal.toReal_ofReal hp0]
  simpa [ENNReal.toReal_ofReal hp0] using
    memLp_value_sobolevConjugateExp ENNReal.ofReal_ne_top hpn' u

/-- Real-exponent Gagliardo–Nirenberg–Sobolev inequality on `W^{1,p}_0(Ω)` for `1 ≤ p < dim E`:
`(eLpNorm u p* (volume.restrict Ω)).toReal ≤ SNormLESNormFDerivOfEqConst ℝ volume p * ‖∇u‖`. -/
theorem toReal_eLpNorm_value_ofReal_le_mul_norm_gradient {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hpn : p < (finrank ℝ E : ℝ)) (u : W1p0 volume Ω (ENNReal.ofReal p)) :
    (eLpNorm (W1p.value (u : W1p volume Ω (ENNReal.ofReal p)))
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p)) (volume.restrict Ω)).toReal ≤
        SNormLESNormFDerivOfEqConst ℝ (volume : Measure E) p *
          ‖W1p.gradient (u : W1p volume Ω (ENNReal.ofReal p))‖ := by
  have hp0 : 0 ≤ p := zero_le_one.trans (ENNReal.one_le_ofReal.mp Fact.out)
  have hpn' : (ENNReal.ofReal p).toReal < (finrank ℝ E : ℝ) := by
    rwa [ENNReal.toReal_ofReal hp0]
  simpa [ENNReal.toReal_ofReal hp0] using
    toReal_eLpNorm_value_le_mul_norm_gradient ENNReal.ofReal_ne_top hpn' u

end SobolevInequality

/-! ### 4. Weak solutions of the Dirichlet `p`-Poisson problem -/

section WeakPPoisson

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- A function `u ∈ W^{1,p}_0(Ω)` is a weak solution of the homogeneous Dirichlet `p`-Poisson
problem `-div(|∇u|^{p-2} ∇u) = f` in `Ω` (Eqs. (1), (4)) if
`∫_Ω ⟪|∇u|^{p-2} ∇u, ∇φ⟫ dx = ∫_Ω f φ dx` holds for every smooth compactly supported test function
`φ ∈ 𝓓(Ω, ℝ)`. -/
@[nolint defsWithUnderscore]
def IsWeakPPoissonSol (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → ℝ)
    (u : W1p0 volume Ω p) : Prop :=
  ∀ φ : 𝓓(Ω, ℝ),
    ∫ x in Ω, ⟪pLaplaceVec p.toReal (W1p.gradient (u : W1p volume Ω p) x),
      ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in Ω, f x * φ x

/-- Definitional characterization of `IsWeakPPoissonSol Ω p f u`. -/
theorem isWeakPPoissonSol_def (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : E → ℝ)
    (u : W1p0 volume Ω p) :
    IsWeakPPoissonSol Ω p f u ↔ ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪pLaplaceVec p.toReal (W1p.gradient (u : W1p volume Ω p) x),
        ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in Ω, f x * φ x := Iff.rfl

/-- Equivalence characterizing `IsWeakPPoissonSol Ω p f u` via `𝓓(Ω, ℝ)` test functions. -/
@[simp, grind =] theorem isWeakPPoissonSol_iff {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : E → ℝ} {u : W1p0 volume Ω p} :
    IsWeakPPoissonSol Ω p f u ↔ ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪pLaplaceVec p.toReal (W1p.gradient (u : W1p volume Ω p) x),
        ∇ (φ : E → ℝ) x⟫_ℝ = ∫ x in Ω, f x * φ x := Iff.rfl

/-- Reformulation of `IsWeakPPoissonSol Ω p f u` in terms of `pLaplacePairing` against embedded
test-function Sobolev jets `W1p.ofTestFunctionₗ volume Ω p φ`. -/
theorem isWeakPPoissonSol_iff_pLaplacePairing {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : E → ℝ} {u : W1p0 volume Ω p} :
    IsWeakPPoissonSol Ω p f u ↔ ∀ φ : 𝓓(Ω, ℝ),
      pLaplacePairing (u : W1p volume Ω p) (W1p.ofTestFunctionₗ volume Ω p φ) =
        ∫ x in Ω, f x * φ x := by
  rw [isWeakPPoissonSol_def]
  refine forall_congr' fun φ ↦ ?_
  have hpair : pLaplacePairing (u : W1p volume Ω p) (W1p.ofTestFunctionₗ volume Ω p φ) =
      ∫ x in Ω, ⟪pLaplaceVec p.toReal (W1p.gradient (u : W1p volume Ω p) x),
        ∇ (φ : E → ℝ) x⟫_ℝ := by
    rw [pLaplacePairing_def, W1p.gradient_ofTestFunctionₗ]
    exact integral_congr_ae ((gradientTestFunctionLp_apply_ae (mu := volume) p φ).mono
      fun x hx ↦ by dsimp only; rw [hx])
  rw [hpair]

/-- At `p = 2`, `IsWeakPPoissonSol Ω 2 f u` reduces to the linear Poisson weak identity
`∫_Ω ⟪∇u, ∇φ⟫ dx = ∫_Ω f φ dx` for all `φ ∈ 𝓓(Ω, ℝ)`. -/
theorem isWeakPPoissonSol_two_iff {Ω : Opens E} {f : E → ℝ} {u : W1p0 volume Ω 2} :
    IsWeakPPoissonSol Ω 2 f u ↔ ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in Ω, ⟪W1p.gradient (u : W1p volume Ω 2) x, ∇ (φ : E → ℝ) x⟫_ℝ =
        ∫ x in Ω, f x * φ x := by
  simp [isWeakPPoissonSol_def]

/-- The zero function `0 ∈ W^{1,p}_0(Ω)` solves the `p`-Poisson problem with zero source `0`. -/
theorem IsWeakPPoissonSol.zero (Ω : Opens E) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsWeakPPoissonSol Ω p 0 0 := by
  rw [isWeakPPoissonSol_iff_pLaplacePairing]
  intro φ
  simp

/-- Replacing `f₁` by an a.e.-equal source `f₂` on `Ω` preserves `IsWeakPPoissonSol`. -/
theorem IsWeakPPoissonSol.congr_ae {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f₁ f₂ : E → ℝ}
    {u : W1p0 volume Ω p} (hu : IsWeakPPoissonSol Ω p f₁ u) (hf : f₁ =ᵐ[volume.restrict Ω] f₂) :
    IsWeakPPoissonSol Ω p f₂ u := fun φ ↦
  (hu φ).trans (integral_congr_ae (hf.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Oddness of the `p`-Poisson equation: if `u` solves for `f`, then `-u` solves for `-f`. -/
theorem IsWeakPPoissonSol.neg {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : E → ℝ}
    {u : W1p0 volume Ω p} (hu : IsWeakPPoissonSol Ω p f u) :
    IsWeakPPoissonSol Ω p (-f) (-u) := by
  rw [isWeakPPoissonSol_iff_pLaplacePairing] at hu ⊢
  intro φ
  simp only [Submodule.coe_neg, pLaplacePairing_neg_left, hu φ, Pi.neg_apply, neg_mul,
    integral_neg]

/-- Nonnegative homogeneity of degree `p - 1`: for `1 < p < ∞` and `0 ≤ c`, if `u` solves for `f`,
then `c • u` solves for `(c ^ (p.toReal - 1)) • f`. -/
theorem IsWeakPPoissonSol.smul_of_nonneg {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {c : ℝ} (hc : 0 ≤ c) {f : E → ℝ} {u : W1p0 volume Ω p}
    (hu : IsWeakPPoissonSol Ω p f u) :
    IsWeakPPoissonSol Ω p ((c ^ (p.toReal - 1)) • f) (c • u) := by
  have hp_gt : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hp_top hp1
  intro φ
  have hgrad : W1p.gradient ((c • u : W1p0 volume Ω p) : W1p volume Ω p) =
      c • W1p.gradient (u : W1p volume Ω p) := by
    rw [Submodule.coe_smul, ← W1p.gradientL_apply, map_smul, W1p.gradientL_apply]
  have hlhs : (∫ x in Ω, ⟪pLaplaceVec p.toReal
        (W1p.gradient ((c • u : W1p0 volume Ω p) : W1p volume Ω p) x), ∇ (φ : E → ℝ) x⟫_ℝ) =
      c ^ (p.toReal - 1) * ∫ x in Ω, ⟪pLaplaceVec p.toReal
        (W1p.gradient (u : W1p volume Ω p) x), ∇ (φ : E → ℝ) x⟫_ℝ := by
    rw [hgrad, ← integral_const_mul]
    refine integral_congr_ae ((Lp.coeFn_smul c (W1p.gradient (u : W1p volume Ω p))).mono
      fun x hx ↦ ?_)
    dsimp only
    rw [hx, Pi.smul_apply, pLaplaceVec_smul_of_nonneg hp_gt hc, real_inner_smul_left]
  rw [hlhs, hu φ, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Positive homogeneity of degree `p - 1`: for `1 < p < ∞` and `0 < c`, if `u` solves for `f`,
then `c • u` solves for `(c ^ (p.toReal - 1)) • f`. -/
theorem IsWeakPPoissonSol.smul_of_pos {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {c : ℝ} (hc : 0 < c) {f : E → ℝ} {u : W1p0 volume Ω p}
    (hu : IsWeakPPoissonSol Ω p f u) :
    IsWeakPPoissonSol Ω p ((c ^ (p.toReal - 1)) • f) (c • u) :=
  hu.smul_of_nonneg hp1 hp_top hc.le

/-! #### Smooth clamping helper for bounded `W^{1,p}_0(Ω)` test functions -/

private def smoothClampDeriv (K s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - (K + 1)) - Real.smoothTransition (-s - (K + 1))

private def smoothClamp (K t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, smoothClampDeriv K s

private lemma contDiff_smoothClampDeriv (K : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (smoothClampDeriv K) :=
  (contDiff_const.sub ((Real.smoothTransition.contDiff (n := n)).comp
    (contDiff_id.sub contDiff_const))).sub
    ((Real.smoothTransition.contDiff (n := n)).comp (contDiff_id.neg.sub contDiff_const))

private lemma smoothClampDeriv_bounds {K : ℝ} (hK : 0 ≤ K) (s : ℝ) :
    0 ≤ smoothClampDeriv K s ∧ smoothClampDeriv K s ≤ 1 := by
  unfold smoothClampDeriv
  rcases le_or_gt 0 s with hs | hs
  · have hneg : Real.smoothTransition (-s - (K + 1)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hneg, sub_zero]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self 1 (Real.smoothTransition.nonneg _)⟩
  · have hpos : Real.smoothTransition (s - (K + 1)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    rw [hpos, sub_zero]
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self 1 (Real.smoothTransition.nonneg _)⟩

private lemma smoothClampDeriv_eq_one {K s : ℝ} (hs : |s| ≤ K + 1) :
    smoothClampDeriv K s = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.mp hs
  unfold smoothClampDeriv
  rw [Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero, sub_zero]

private lemma smoothClampDeriv_eq_zero_of_ge {K s : ℝ} (hK : 0 ≤ K) (hs : K + 2 ≤ s) :
    smoothClampDeriv K s = 0 := by
  unfold smoothClampDeriv
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

private lemma smoothClampDeriv_neg (K s : ℝ) :
    smoothClampDeriv K (-s) = smoothClampDeriv K s := by
  unfold smoothClampDeriv
  rw [neg_neg]
  ring

private lemma smoothClamp_neg (K t : ℝ) : smoothClamp K (-t) = -smoothClamp K t := by
  have h := intervalIntegral.integral_comp_neg (f := smoothClampDeriv K) (a := (0 : ℝ)) (b := -t)
  simp only [neg_zero, neg_neg, smoothClampDeriv_neg] at h
  rw [smoothClamp, smoothClamp, h, intervalIntegral.integral_symm]

private lemma hasDerivAt_smoothClamp (K t : ℝ) :
    HasDerivAt (smoothClamp K) (smoothClampDeriv K t) t := by
  have hcont : Continuous (smoothClampDeriv K) := (contDiff_smoothClampDeriv K (n := 0)).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma deriv_smoothClamp (K : ℝ) : deriv (smoothClamp K) = smoothClampDeriv K :=
  funext fun t ↦ (hasDerivAt_smoothClamp K t).deriv

private lemma contDiff_smoothClamp (K : ℝ) {n : ℕ∞} : ContDiff ℝ n (smoothClamp K) := by
  have htop : ContDiff ℝ (⊤ : ℕ∞) (smoothClamp K) := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun t ↦ (hasDerivAt_smoothClamp K t).differentiableAt,
      deriv_smoothClamp K ▸ contDiff_smoothClampDeriv K⟩
  exact htop.of_le (WithTop.coe_le_coe.mpr le_top)

private lemma smoothClamp_zero (K : ℝ) : smoothClamp K 0 = 0 := by simp [smoothClamp]

private lemma nnnorm_deriv_smoothClamp_le_one {K : ℝ} (hK : 0 ≤ K) (t : ℝ) :
    ‖deriv (smoothClamp K) t‖₊ ≤ (1 : ℝ≥0) := by
  obtain ⟨h0, h1⟩ := smoothClampDeriv_bounds hK t
  rwa [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one, deriv_smoothClamp, Real.norm_of_nonneg h0]

private lemma smoothClamp_eq_self {K t : ℝ} (hK : 0 ≤ K) (ht : |t| ≤ K) :
    smoothClamp K t = t := by
  have hpos : ∀ {u : ℝ}, 0 ≤ u → u ≤ K → smoothClamp K u = u := fun {u} hu0 huK ↦ by
    have hc : ∫ s in (0 : ℝ)..u, smoothClampDeriv K s = ∫ _ in (0 : ℝ)..u, (1 : ℝ) :=
      intervalIntegral.integral_congr fun s hs ↦ smoothClampDeriv_eq_one (by
        rw [uIcc_of_le hu0] at hs; exact abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    rw [smoothClamp, hc]; simp
  rcases le_total 0 t with ht0 | ht0
  · exact hpos ht0 (abs_of_nonneg ht0 ▸ ht)
  · linarith [smoothClamp_neg K t, hpos (neg_nonneg.mpr ht0) (by rwa [← abs_of_nonpos ht0])]

private lemma abs_smoothClamp_le_of_nonneg {K t : ℝ} (hK : 0 ≤ K) (ht0 : 0 ≤ t) :
    |smoothClamp K t| ≤ K + 2 := by
  have hlip : LipschitzWith 1 (smoothClamp K) :=
    lipschitzWith_of_nnNorm_deriv_le (fun s ↦ (hasDerivAt_smoothClamp K s).differentiableAt)
      (nnnorm_deriv_smoothClamp_le_one hK)
  have hbd_short : ∀ s : ℝ, |s| ≤ K + 2 → |smoothClamp K s| ≤ K + 2 := fun s hs ↦ by
    have hd := hlip.dist_le_mul s 0
    rw [smoothClamp_zero, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, NNReal.coe_one,
      one_mul] at hd
    exact hd.trans hs
  rcases lt_or_ge (K + 2) t with ht_gt | ht_le
  · have htail : ∫ s in (K + 2)..t, smoothClampDeriv K s = 0 := by
      have hcongr : ∫ s in (K + 2)..t, smoothClampDeriv K s = ∫ _ in (K + 2)..t, (0 : ℝ) :=
        intervalIntegral.integral_congr fun s hs ↦
          smoothClampDeriv_eq_zero_of_ge hK (by rw [uIcc_of_le ht_gt.le] at hs; exact hs.1)
      rw [hcongr, intervalIntegral.integral_zero]
    have hcont : Continuous (smoothClampDeriv K) :=
      (contDiff_smoothClampDeriv K (n := 0)).continuous
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (μ := volume) 0 (K + 2))
      (hcont.intervalIntegrable (μ := volume) (K + 2) t)
    rw [smoothClamp, ← hsplit, htail, add_zero]
    exact hbd_short (K + 2) (by rw [abs_of_nonneg (by positivity)])
  · exact hbd_short t (by rw [abs_of_nonneg ht0]; exact ht_le)

private lemma abs_smoothClamp_le {K t : ℝ} (hK : 0 ≤ K) : |smoothClamp K t| ≤ K + 2 := by
  rcases le_total 0 t with ht0 | ht0
  · exact abs_smoothClamp_le_of_nonneg hK ht0
  · rw [← abs_neg, ← smoothClamp_neg]
    exact abs_smoothClamp_le_of_nonneg hK (neg_nonneg.mpr ht0)

private def clampTestFunction {Ω : Opens E} (K : ℝ) (ψ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  ⟨fun x ↦ smoothClamp K (ψ x), (contDiff_smoothClamp K).comp ψ.contDiff,
    ψ.hasCompactSupport.comp_left (smoothClamp_zero K),
    (closure_mono (Function.support_comp_subset (smoothClamp_zero K) ψ)).trans ψ.tsupport_subset⟩

/-- **Density Theorem Part A (bounded `W^{1,p}_0(Ω)` test functions for `f ∈ L^1(Ω)`).**
If `1 < p < ∞`, `f` is integrable on `Ω`, `u` is a weak `p`-Poisson solution for `f`, and
`φ ∈ W^{1,p}_0(Ω)` is a.e. bounded in modulus by `M` on `Ω`, then `f * φ` is integrable on `Ω` and
`pLaplacePairing u φ = ∫ x in Ω, f x * W1p.value φ x`. -/
theorem IsWeakPPoissonSol.pLaplacePairing_eq_of_ae_abs_le {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) {f : E → ℝ} (hf : IntegrableOn f Ω volume)
    {u : W1p0 volume Ω p} (hu : IsWeakPPoissonSol Ω p f u) {φ : W1p0 volume Ω p} {M : ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict Ω, |W1p.value (φ : W1p volume Ω p) x| ≤ M) :
    Integrable (fun x ↦ f x * W1p.value (φ : W1p volume Ω p) x) (volume.restrict Ω) ∧
      pLaplacePairing (u : W1p volume Ω p) (φ : W1p volume Ω p) =
        ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω p) x := by
  set K : ℝ := max M 0
  have hK : 0 ≤ K := le_max_right M 0
  have hφK : ∀ᵐ x ∂volume.restrict Ω, |W1p.value (φ : W1p volume Ω p) x| ≤ K :=
    hφ.mono fun x hx ↦ hx.trans (le_max_left M 0)
  have hint_prod : Integrable (fun x ↦ f x * W1p.value (φ : W1p volume Ω p) x)
      (volume.restrict Ω) := by
    refine (hf.norm.const_mul K).mono'
      (hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (W1p.value (φ : W1p volume Ω p)))) ?_
    filter_upwards [hφK] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm K]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  refine ⟨hint_prod, ?_⟩
  have hH1 : ContDiff ℝ 1 (smoothClamp K) := contDiff_smoothClamp K (n := 1)
  have hHd : ∀ t, ‖deriv (smoothClamp K) t‖₊ ≤ (1 : ℝ≥0) := nnnorm_deriv_smoothClamp_le_one hK
  have hH0 : smoothClamp K 0 = 0 := smoothClamp_zero K
  have hmem_cl : (φ : W1p volume Ω p) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω p)) := by
    rw [← coe_w1p0Submodule]
    exact φ.2
  obtain ⟨wseq, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose ψ hψ using hw_mem
  have hφ_fix : W1p.contDiffComp hp_top hH1 hHd hH0 (φ : W1p volume Ω p) =
      (φ : W1p volume Ω p) := by
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_contDiffComp_ae hp_top hH1 hHd hH0 (φ : W1p volume Ω p), hφK]
      with x hv hx
    rw [hv, smoothClamp_eq_self hK hx]
  have hψ_clamp_eq : ∀ k : ℕ, W1p.ofTestFunctionₗ volume Ω p (clampTestFunction K (ψ k)) =
      W1p.contDiffComp hp_top hH1 hHd hH0 (wseq k) := fun k ↦ by
    rw [← hψ k]
    refine W1p.ext_value (Lp.ext ?_)
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p)
        (clampTestFunction K (ψ k)),
      W1p.value_contDiffComp_ae hp_top hH1 hHd hH0 (W1p.ofTestFunctionₗ volume Ω p (ψ k)),
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) (ψ k)] with x h1 h2 h3
    rw [h1, h2, h3]
    rfl
  have hclamp_lim : Tendsto (fun k ↦ W1p.ofTestFunctionₗ volume Ω p (clampTestFunction K (ψ k)))
      atTop (𝓝 (φ : W1p volume Ω p)) := by
    simp_rw [hψ_clamp_eq]
    rw [← hφ_fix]
    exact ((W1p.continuous_contDiffComp hp_top hH1 hHd hH0).tendsto _).comp hw_lim
  have hval_lim : Tendsto (fun k ↦ W1p.value
      (W1p.ofTestFunctionₗ volume Ω p (clampTestFunction K (ψ k))))
      atTop (𝓝 (W1p.value (φ : W1p volume Ω p))) := by
    simpa only [Function.comp_def, W1p.valueL_apply] using
      ((W1p.valueL (mu := volume) (Omega := Ω) (p := p)).continuous.tendsto _).comp hclamp_lim
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval_lim).exists_seq_tendsto_ae
  have hlhs_lim : Tendsto (fun i ↦ pLaplacePairing (u : W1p volume Ω p)
      (W1p.ofTestFunctionₗ volume Ω p (clampTestFunction K (ψ (ns i)))))
      atTop (𝓝 (pLaplacePairing (u : W1p volume Ω p) (φ : W1p volume Ω p))) := by
    simpa only [Function.comp_def, pLaplacePairingL_apply hp1 hp_top] using
      (((pLaplacePairingL hp1 hp_top (u : W1p volume Ω p)).continuous.tendsto _).comp
        (hclamp_lim.comp hns.tendsto_atTop))
  have hrhs_lim : Tendsto (fun i ↦ ∫ x in Ω, f x * (clampTestFunction K (ψ (ns i)) : E → ℝ) x)
      atTop (𝓝 (∫ x in Ω, f x * W1p.value (φ : W1p volume Ω p) x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (K + 2) * ‖f x‖)
      (fun i ↦ hf.aestronglyMeasurable.mul
        (clampTestFunction K (ψ (ns i))).continuous.aestronglyMeasurable)
      (hf.norm.const_mul (K + 2)) (fun i ↦ Eventually.of_forall fun x ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm (K + 2)]
      exact mul_le_mul_of_nonneg_left (abs_smoothClamp_le hK) (abs_nonneg _)
    · filter_upwards [hns_ae, ae_all_iff.mpr fun i ↦
          W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) (clampTestFunction K (ψ (ns i)))]
        with x hx hval_i
      have hx' : Tendsto (fun i ↦ (clampTestFunction K (ψ (ns i)) : E → ℝ) x) atTop
          (𝓝 (W1p.value (φ : W1p volume Ω p) x)) :=
        hx.congr' (Eventually.of_forall fun i ↦ hval_i i)
      exact tendsto_const_nhds.mul hx'
  have heq_seq : ∀ i : ℕ, pLaplacePairing (u : W1p volume Ω p)
      (W1p.ofTestFunctionₗ volume Ω p (clampTestFunction K (ψ (ns i)))) =
        ∫ x in Ω, f x * (clampTestFunction K (ψ (ns i)) : E → ℝ) x :=
    fun i ↦ isWeakPPoissonSol_iff_pLaplacePairing.mp hu (clampTestFunction K (ψ (ns i)))
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun i ↦ (heq_seq i).symm)

/-- Bounded-domain `L^q` convenience wrapper for
`IsWeakPPoissonSol.pLaplacePairing_eq_of_ae_abs_le` whenever `Ω` is bounded and `f ∈ L^q(Ω)` for
any `1 ≤ q ≤ ∞`. -/
theorem IsWeakPPoissonSol.pLaplacePairing_eq_of_memLp_of_ae_abs_le {Ω : Opens E} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω)) (hq1 : 1 ≤ q) {u : W1p0 volume Ω p}
    (hu : IsWeakPPoissonSol Ω p f u) {φ : W1p0 volume Ω p} {M : ℝ}
    (hφ : ∀ᵐ x ∂volume.restrict Ω, |W1p.value (φ : W1p volume Ω p) x| ≤ M) :
    Integrable (fun x ↦ f x * W1p.value (φ : W1p volume Ω p) x) (volume.restrict Ω) ∧
      pLaplacePairing (u : W1p volume Ω p) (φ : W1p volume Ω p) =
        ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω p) x := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  exact hu.pLaplacePairing_eq_of_ae_abs_le hp1 hp_top (hf.integrable hq1) hφ

/-! #### Density Theorem Part B: Full `W^{1,p}_0(Ω)` test-function equivalence -/

/-- On a bounded domain `Ω`, if `1 ≤ p < ∞`, `p.toReal < dim E`, and `f ∈ L^q(Ω)` with
`q ≥ sobolevDualExponent (dim E) p.toReal`, then `f * φ` is integrable on `Ω` for every
`φ ∈ W^{1,p}_0(Ω)`. -/
theorem integrable_mul_value_w1p0 {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpn : p.toReal < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    (hq : ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal) ≤ q)
    (φ : W1p0 volume Ω p) :
    Integrable (fun x ↦ f x * W1p.value (φ : W1p volume Ω p) x) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have : (ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal)).HolderConjugate
      (ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p.toReal)) :=
    holderConjugate_ennreal_dual_conjugate hp_top hpn
  exact (hf.mono_exponent hq).integrable_mul (memLp_value_sobolevConjugateExp hp_top hpn φ)

/-- Bundled continuous linear source functional `φ ↦ ∫_Ω f(x) φ(x) dx` on `W^{1,p}_0(Ω)` when `Ω`
is bounded, `1 ≤ p < ∞`, `p.toReal < dim E`, and `f ∈ L^q(Ω)` with
`q ≥ sobolevDualExponent (dim E) p.toReal`. -/
@[nolint defsWithUnderscore]
def sourceFunctionalL {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpn : p.toReal < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    (hq : ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal) ≤ q) :
    W1p0 volume Ω p →L[ℝ] ℝ :=
  let pstar := ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p.toReal)
  let pdual := ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal)
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let _ : pdual.HolderConjugate pstar := holderConjugate_ennreal_dual_conjugate hp_top hpn
  let _ : Fact (1 ≤ pdual) := ⟨ENNReal.HolderConjugate.one_le pdual pstar⟩
  let _ : Fact (1 ≤ pstar) := ⟨ENNReal.HolderConjugate.one_le pstar pdual⟩
  (((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict Ω) pdual pstar
    ((hf.mono_exponent hq).toLp f)).comp
    (W1p0.sobolevEmbeddingL ENNReal.ofReal_ne_top
      (inv_ofReal_sobolevConjugateExp_add_inv_nat hp_top hpn)))

/-- Evaluation of `sourceFunctionalL` at `φ ∈ W^{1,p}_0(Ω)` equals `∫_Ω f(x) φ(x) dx`. -/
@[simp, grind =] theorem sourceFunctionalL_apply {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (hpn : p.toReal < (finrank ℝ E : ℝ)) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    (hq : ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal) ≤ q)
    (φ : W1p0 volume Ω p) :
    sourceFunctionalL hp_top hpn hΩ hf hq φ =
      ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω p) x := by
  let pstar := ENNReal.ofReal (sobolevConjugateExp (finrank ℝ E) p.toReal)
  let pdual := ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal)
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let _ : pdual.HolderConjugate pstar := holderConjugate_ennreal_dual_conjugate hp_top hpn
  let _ : Fact (1 ≤ pdual) := ⟨ENNReal.HolderConjugate.one_le pdual pstar⟩
  let _ : Fact (1 ≤ pstar) := ⟨ENNReal.HolderConjugate.one_le pstar pdual⟩
  simp only [sourceFunctionalL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
  refine integral_congr_ae ?_
  filter_upwards [(hf.mono_exponent hq).coeFn_toLp,
    W1p0.coeFn_sobolevEmbeddingL ENNReal.ofReal_ne_top
      (inv_ofReal_sobolevConjugateExp_add_inv_nat hp_top hpn) φ] with x hfx hφx
  rw [hfx, hφx]

/-- **Density Theorem Part B (`W^{1,p}_0(Ω)` test-function characterization of Eq. (4)).**
For `1 < p < ∞` with `p.toReal < dim E`, bounded `Ω`, and `f ∈ L^q(Ω)` with
`q ≥ sobolevDualExponent (dim E) p.toReal`, `u ∈ W^{1,p}_0(Ω)` is a weak `p`-Poisson solution if
and only if `pLaplacePairing u φ = ∫_Ω f(x) φ(x) dx` holds for all `φ ∈ W^{1,p}_0(Ω)`. -/
theorem isWeakPPoissonSol_iff_forall_w1p0 {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpn : p.toReal < (finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    (hq : ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal) ≤ q)
    {u : W1p0 volume Ω p} :
    IsWeakPPoissonSol Ω p f u ↔ ∀ φ : W1p0 volume Ω p,
      pLaplacePairing (u : W1p volume Ω p) (φ : W1p volume Ω p) =
        ∫ x in Ω, f x * W1p.value (φ : W1p volume Ω p) x := by
  rw [isWeakPPoissonSol_iff_pLaplacePairing]
  let L₁ : W1p0 volume Ω p →L[ℝ] ℝ :=
    (pLaplacePairingL hp1 hp_top (u : W1p volume Ω p)).comp
      (w1p0Submodule volume Ω p).toSubmodule.subtypeL
  let L₂ : W1p0 volume Ω p →L[ℝ] ℝ := sourceFunctionalL hp_top hpn hΩ hf hq
  have htest_rhs : ∀ ψ : 𝓓(Ω, ℝ),
      L₂ ⟨W1p.ofTestFunctionₗ volume Ω p ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩ =
        ∫ x in Ω, f x * ψ x := fun ψ ↦ by
    rw [sourceFunctionalL_apply]
    exact integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (p := p) ψ).mono
      fun x hx ↦ by dsimp only; rw [hx])
  constructor
  · intro hu φ
    have hmem_cl : (φ : W1p volume Ω p) ∈ closure (Set.range (W1p.ofTestFunctionₗ volume Ω p)) := by
      rw [← coe_w1p0Submodule]
      exact φ.2
    obtain ⟨wseq, hw_mem, hw_lim⟩ := mem_closure_iff_seq_limit.mp hmem_cl
    choose ψ hψ using hw_mem
    let φseq : ℕ → W1p0 volume Ω p :=
      fun k ↦ ⟨W1p.ofTestFunctionₗ volume Ω p (ψ k), W1p.ofTestFunctionₗ_mem_w1p0Submodule (ψ k)⟩
    have hφ_lim : Tendsto φseq atTop (𝓝 φ) :=
      tendsto_subtype_rng.mpr (hw_lim.congr fun k ↦ (hψ k).symm)
    have hL1 : Tendsto (fun k ↦ L₁ (φseq k)) atTop (𝓝 (L₁ φ)) :=
      (L₁.continuous.tendsto φ).comp hφ_lim
    have hL2 : Tendsto (fun k ↦ L₂ (φseq k)) atTop (𝓝 (L₂ φ)) :=
      (L₂.continuous.tendsto φ).comp hφ_lim
    have heq_k : ∀ k : ℕ, L₁ (φseq k) = L₂ (φseq k) := fun k ↦ by
      simpa only [L₁, φseq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        pLaplacePairingL_apply hp1 hp_top, htest_rhs (ψ k)] using hu (ψ k)
    have hlim_eq : L₁ φ = L₂ φ := tendsto_nhds_unique hL1 (hL2.congr fun k ↦ (heq_k k).symm)
    simpa only [L₁, L₂, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
      pLaplacePairingL_apply hp1 hp_top, sourceFunctionalL_apply] using hlim_eq
  · intro hforall ψ
    let φψ : W1p0 volume Ω p :=
      ⟨W1p.ofTestFunctionₗ volume Ω p ψ, W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ⟩
    have hψ : pLaplacePairing (u : W1p volume Ω p) (W1p.ofTestFunctionₗ volume Ω p ψ) = L₂ φψ := by
      simpa only [L₂, φψ, sourceFunctionalL_apply] using hforall φψ
    exact hψ.trans (htest_rhs ψ)

/-- Equivalence between `IsWeakPPoissonSol Ω p f u` and the abstract Dirichlet `p`-Laplace weak
solution predicate `IsWeakPLaplaceDirichletSol 0 (sourceFunctionalL ...) u` on bounded domains for
`1 < p < ∞`, `p.toReal < dim E`, and `f ∈ L^q(Ω)` (`q ≥ sobolevDualExponent (dim E) p.toReal`). -/
theorem isWeakPPoissonSol_iff_isWeakPLaplaceDirichletSol {Ω : Opens E} {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) (hpn : p.toReal < (finrank ℝ E : ℝ))
    (hΩ : Bornology.IsBounded (Ω : Set E)) {f : E → ℝ} (hf : MemLp f q (volume.restrict Ω))
    (hq : ENNReal.ofReal (sobolevDualExponent (finrank ℝ E) p.toReal) ≤ q)
    {u : W1p0 volume Ω p} :
    IsWeakPPoissonSol Ω p f u ↔
      IsWeakPLaplaceDirichletSol 0 (sourceFunctionalL hp_top hpn hΩ hf hq)
        (u : W1p volume Ω p) := by
  have hu_mem : (u : W1p volume Ω p) ∈ w1p0Submodule volume Ω p :=
    (ClosedSubmodule.mem_toSubmodule_iff _ _).mp u.2
  rw [isWeakPPoissonSol_iff_forall_w1p0 hp1 hp_top hpn hΩ hf hq, isWeakPLaplaceDirichletSol_iff,
    sub_zero, and_iff_right hu_mem]
  simp_rw [sourceFunctionalL_apply]

/-! #### Zero-source uniqueness on bounded domains -/

/-- Coordinate-free Poincaré inequality on `W^{1,p}_0(Ω)` for any finite-dimensional real inner
product space `E` of positive dimension (`1 ≤ finrank ℝ E`) when `Ω ⊆ ball c R`:
`‖u‖_{L^p(Ω)} ≤ 2 * R * ‖∇u‖_{L^p(Ω)}`. -/
theorem norm_value_le_mul_norm_gradient_of_subset_ball_finrank (hd : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)] {c : E} {R : ℝ} (hΩ : (Ω : Set E) ⊆ ball c R)
    (u : W1p0 volume Ω p) :
    ‖W1p.value (u : W1p volume Ω p)‖ ≤ 2 * R * ‖W1p.gradient (u : W1p volume Ω p)‖ := by
  set n : ℕ := finrank ℝ E - 1
  have hn : n + 1 = finrank ℝ E := Nat.sub_add_cancel hd
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] E :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hn.symm)).repr.symm
  let U : Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨e ⁻¹' (Ω : Set E), Ω.isOpen.preimage e.continuous⟩
  have hU_eq : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      e.toAffineIsometryEquiv ⁻¹' (Ω : Set E) := rfl
  have hU_ball : (U : Set (EuclideanSpace ℝ (Fin (n + 1)))) ⊆ ball (e.symm c) R := fun y hy ↦ by
    have hey : e y ∈ ball c R := hΩ hy
    rw [mem_ball, dist_eq_norm, ← e.norm_map, map_sub, e.apply_symm_apply]
    rwa [mem_ball, dist_eq_norm] at hey
  let w : W1p volume U p :=
    W1p.compAffineIsometryEquivL e.toAffineIsometryEquiv hU_eq (u : W1p volume Ω p)
  have hw0 : w ∈ w1p0Submodule volume U p :=
    W1p.compAffineIsometryEquivL_mem_w1p0Submodule e.toAffineIsometryEquiv hU_eq u.2
  have hpoin := W1p.norm_value_le_mul_norm_gradient_of_subset_ball hU_ball hw0
  have hmp : MeasurePreserving e (volume.restrict U) (volume.restrict Ω) :=
    e.measurePreserving.restrict_preimage Ω.isOpen.measurableSet
  have hval_norm : ‖W1p.value (u : W1p volume Ω p)‖ = ‖W1p.value w‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae (W1p.value_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hU_eq _),
      ← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.value (u : W1p volume Ω p)))
        hmp]
    rfl
  have hgrad_norm : ‖W1p.gradient w‖ = ‖W1p.gradient (u : W1p volume Ω p)‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    have hnorm_ae : (fun y ↦ ‖W1p.gradient w y‖) =ᵐ[volume.restrict U]
        fun y ↦ ‖(⇑(W1p.gradient (u : W1p volume Ω p)) ∘ e) y‖ := by
      filter_upwards [W1p.gradient_compAffineIsometryEquivL_ae e.toAffineIsometryEquiv hU_eq
        (u : W1p volume Ω p)] with y hy
      rw [hy]
      exact e.symm.norm_map _
    exact (eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable (W1p.gradient w))
      ((Lp.aestronglyMeasurable (W1p.gradient (u : W1p volume Ω p))).comp_measurePreserving hmp)
      hnorm_ae).trans
      (eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable (W1p.gradient (u : W1p volume Ω p)))
        hmp)
  rwa [hval_norm, ← hgrad_norm]

/-- **Zero-source uniqueness on bounded domains.** For `1 < p < ∞`, `1 ≤ finrank ℝ E`, and bounded
`Ω`, if `f = 0` a.e. on `Ω` and `u ∈ W^{1,p}_0(Ω)` is a weak `p`-Poisson solution for `f`, then
`u = 0`. -/
theorem IsWeakPPoissonSol.eq_zero_of_ae_zero (hd : 1 ≤ finrank ℝ E) {Ω : Opens E} {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (hΩ : Bornology.IsBounded (Ω : Set E))
    {f : E → ℝ} (hf : f =ᵐ[volume.restrict Ω] 0) {u : W1p0 volume Ω p}
    (hu : IsWeakPPoissonSol Ω p f u) : u = 0 := by
  have hu0 : IsWeakPPoissonSol Ω p 0 u := hu.congr_ae hf
  have hclosed : IsClosed {v : W1p volume Ω p |
      pLaplacePairingL hp1 hp_top (u : W1p volume Ω p) v = 0} :=
    isClosed_eq (pLaplacePairingL hp1 hp_top (u : W1p volume Ω p)).continuous continuous_const
  have hpair_zero : pLaplacePairing (u : W1p volume Ω p) (u : W1p volume Ω p) = 0 := by
    have hmem := w1p0Submodule_subset_of_isClosed hclosed (fun ψ ↦ ?_) u.2
    · simpa only [mem_ofPred_eq, pLaplacePairingL_apply hp1 hp_top] using hmem
    · simpa [mem_ofPred_eq, pLaplacePairingL_apply hp1 hp_top] using
        isWeakPPoissonSol_iff_pLaplacePairing.mp hu0 ψ
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hgrad_rpow : ‖W1p.gradient (u : W1p volume Ω p)‖ ^ p.toReal = 0 := by
    rw [← pLaplacePairing_self hp1 hp_top (u : W1p volume Ω p), hpair_zero]
  have hgrad_norm : ‖W1p.gradient (u : W1p volume Ω p)‖ = 0 :=
    (Real.rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hgrad_rpow
  obtain ⟨R, hR⟩ := hΩ.subset_ball (0 : E)
  have hval_le := norm_value_le_mul_norm_gradient_of_subset_ball_finrank hd hR u
  rw [hgrad_norm, mul_zero] at hval_le
  have hval_zero : W1p.value (u : W1p volume Ω p) = 0 :=
    norm_eq_zero.mp (le_antisymm hval_le (norm_nonneg _))
  have hzero_val : W1p.value (0 : W1p volume Ω p) = 0 := by
    rw [← W1p.valueL_apply, map_zero]
  exact Subtype.ext (W1p.ext_value (hval_zero.trans hzero_val.symm))

end WeakPPoisson

end Papers.arxiv_2309_07274

end
