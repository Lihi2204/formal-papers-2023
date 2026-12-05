module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Brown, "An estimate arising in
   scattering theory", arXiv:2303.17501, https://arxiv.org/abs/2303.17501v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Beurling.Basic
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.MeasureTheory.Integral.RieszPotential
public import Mathlib.MeasureTheory.Measure.Hausdorff
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Complex.Euclidean.Plane
import TauCeti.Analysis.Complex.Wirtinger.Beurling.Cauchy
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.MeasureTheory.Function.Lp.Complete
import TauCeti.MeasureTheory.Integral.DivergenceTheorem
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.OffDiagonal
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Compactness.Lindelof

/-!
# Planar First-Order Riesz Potential and Principal-Value Singular Integral

This module formalizes the planar first-order Riesz potential `R` and the principal-value
Calderón–Zygmund singular integral `S` recalled in the preliminaries of R. M. Brown,
*An estimate arising in scattering theory* (`arXiv:2303.17501v1`), together with the
Hardy–Littlewood–Sobolev `L^{\tilde p}(ℂ) → L^p(ℂ)` inequality for `R`, the `L^p(ℂ)` boundedness
of `S` via the Beurling transform `-π B`, and genuine principal-value convergence on smooth
compactly supported and piecewise-smooth `L^p(ℂ)` functions, proved in Lean with standard Lean
axioms.

Adams's trace theorem, the linear ball-growth bound for planar Lipschitz domain boundaries, the
sharp `L^s(μ) → L^{2s}(ℂ)` estimate for `R*`, the unit-circle counterexample to `L^{s/2}(ℂ)`
mapping, and the composite bound `\eqref{DRA}` are developed in the companion module
`Papers.arxiv_2303_17501.AdamsTraceAndLipschitz`.

## Main declarations

* `Papers.arxiv_2303_17501.rieszPotentialOp`: the planar first-order Riesz potential
  `R f (x) = ∫ y : ℂ, f y / ‖x - y‖`.
* `Papers.arxiv_2303_17501.rieszPotential_one_eLpNorm_le`,
  `Papers.arxiv_2303_17501.rieszPotentialOp_eLpNorm_le`, and
  `Papers.arxiv_2303_17501.rieszPotentialOp_memLp_and_norm_le`: the Hardy–Littlewood–Sobolev
  inequality `L^{\tilde p}(ℂ) → L^p(ℂ)` for `1 < \tilde p < 2` and `1 / p = 1 / \tilde p - 1 / 2`.
* `Papers.arxiv_2303_17501.pvSingularIntegral` and
  `Papers.arxiv_2303_17501.calderonZygmundLp`: the principal-value Calderón–Zygmund singular
  integral `S f (z) = \mathrm{p.v.} ∫ ζ, f ζ / (z - ζ)^2` and its `L^p(ℂ)` realization `-π B`.
* `Papers.arxiv_2303_17501.exists_norm_calderonZygmundLp_le`: `L^p(ℂ)` boundedness of
  `calderonZygmundLp` for `1 < p < ∞`.
* `Papers.arxiv_2303_17501.tendsto_pvSingularIntegral_contDiff_hasCompactSupport`: pointwise
  convergence of `pvSingularIntegral` on `C_c^∞(ℂ)` to `-π ∂_z (cauchyTransform ϕ)`.
* `Papers.arxiv_2303_17501.calderonZygmundLp_ae_eq_pvSingularIntegral_on_isOpen` and
  `Papers.arxiv_2303_17501.exists_pvSingularIntegral_eLpNorm_le_of_contDiffOn`: almost-everywhere
  identification and `L^p(ℂ)` boundedness of the genuine principal-value operator
  `pvSingularIntegral` on functions smooth on an open full-measure set.

## Source correspondence

* `\label{Riesz}` — `rieszPotential_one_eLpNorm_le`, `rieszPotentialOp_eLpNorm_le`,
  `rieszPotentialOp_memLp_and_norm_le`.
* `\label{CZ}` — `exists_norm_calderonZygmundLp_le`,
  `tendsto_pvSingularIntegral_contDiff_hasCompactSupport`,
  `calderonZygmundLp_ae_eq_pvSingularIntegral_on_isOpen`,
  `exists_pvSingularIntegral_eLpNorm_le_of_contDiffOn`.

## Formalization Notes

None in this module (see `Papers.arxiv_2303_17501.AdamsTraceAndLipschitz` and
`README.md#formalization-notes` for the
adjoint target-exponent note preceding `\eqref{DRA}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_17501

open MeasureTheory Metric Set Filter Complex ComplexConjugate
open scoped ENNReal NNReal Real Topology ContDiff SchwartzMap

/-! ### Section 1: Planar first-order Riesz potential -/

/-- The planar first-order Riesz potential `R f (x) = ∫ y : ℂ, f y / ‖x - y‖` integrated with
respect to planar Lebesgue measure. -/
def rieszPotentialOp (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  ∫ y : ℂ, f y / (‖x - y‖ : ℂ)

/-- Defining equation for `rieszPotentialOp`. -/
theorem rieszPotentialOp_def (f : ℂ → ℂ) :
    rieszPotentialOp f = fun x ↦ ∫ y : ℂ, f y / (‖x - y‖ : ℂ) :=
  (rfl)

@[simp, grind =]
theorem rieszPotentialOp_apply (f : ℂ → ℂ) (x : ℂ) :
    rieszPotentialOp f x = ∫ y : ℂ, f y / (‖x - y‖ : ℂ) :=
  (rfl)

@[simp]
theorem rieszPotentialOp_zero : rieszPotentialOp 0 = 0 := by
  ext x
  simp [rieszPotentialOp]

/-- Writing the planar Riesz potential in real-scalar smul form `∫ y, ‖x - y‖⁻¹ • f y`. -/
theorem rieszPotentialOp_eq_smul (f : ℂ → ℂ) (x : ℂ) :
    rieszPotentialOp f x = ∫ y : ℂ, ‖x - y‖⁻¹ • f y := by
  rw [rieszPotentialOp_apply]
  congr 1 with y
  rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]

/-- Pointwise domination of `rieszPotentialOp` by the nonnegative `ℝ≥0∞`-valued Riesz potential
`TauCeti.rieszPotential volume 1`. -/
theorem enorm_rieszPotentialOp_le_rieszPotential (f : ℂ → ℂ) (x : ℂ) :
    ‖rieszPotentialOp f x‖ₑ ≤ TauCeti.rieszPotential volume 1 f x := by
  have h := TauCeti.enorm_integral_norm_sub_rpow_smul_le_rieszPotential (μ := volume) 1 f x
  rw [Complex.finrank_real_complex] at h
  have heq : (∫ y : ℂ, ‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) • f y) = rieszPotentialOp f x := by
    rw [rieszPotentialOp_eq_smul]
    congr 1 with y
    norm_num [Real.rpow_neg_one]
  rwa [heq] at h

/-- Almost-everywhere equal inputs produce literally equal functions under `rieszPotentialOp`. -/
theorem rieszPotentialOp_congr_ae {f g : ℂ → ℂ} (hfg : f =ᵐ[volume] g) :
    rieszPotentialOp f = rieszPotentialOp g := by
  funext x
  rw [rieszPotentialOp_apply, rieszPotentialOp_apply]
  exact integral_congr_ae (hfg.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Borel strong measurability of `rieszPotentialOp f`, hence `AEStronglyMeasurable` with respect
to any measure `ν` on `ℂ` whenever `f` is `AEStronglyMeasurable` for planar Lebesgue measure. -/
theorem aestronglyMeasurable_rieszPotentialOp {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) (ν : Measure ℂ) :
    AEStronglyMeasurable (rieszPotentialOp f) ν := by
  rw [rieszPotentialOp_congr_ae hf.ae_eq_mk]
  have hk : StronglyMeasurable (fun p : ℂ × ℂ ↦ (hf.mk f p.2) / (‖p.1 - p.2‖ : ℂ)) := by
    refine (hf.stronglyMeasurable_mk.comp_measurable measurable_snd).div ?_
    exact (Complex.continuous_ofReal.comp
      (continuous_fst.sub continuous_snd).norm).stronglyMeasurable
  exact hk.integral_prod_right'.aestronglyMeasurable

/-- Borel measurability of `TauCeti.rieszPotential volume 1 f`, hence `AEMeasurable` with respect
to any measure `ν` on `ℂ` whenever `‖f ·‖ₑ` is `AEMeasurable` for planar Lebesgue measure. -/
theorem aemeasurable_rieszPotential_one {f : ℂ → ℂ}
    (hf : AEMeasurable (fun y ↦ ‖f y‖ₑ) volume) (ν : Measure ℂ) :
    AEMeasurable (TauCeti.rieszPotential volume 1 f) ν := by
  have heq : TauCeti.rieszPotential volume 1 f =
      fun x ↦ ∫⁻ y : ℂ, ‖x - y‖ₑ ^ ((1 : ℝ) - Module.finrank ℝ ℂ) * hf.mk (fun y ↦ ‖f y‖ₑ) y := by
    funext x
    rw [TauCeti.rieszPotential_def]
    exact lintegral_congr_ae (hf.ae_eq_mk.mono fun y hy ↦ by dsimp only at hy ⊢; rw [hy])
  rw [heq]
  have hk : Measurable (fun p : ℂ × ℂ ↦
      ‖p.1 - p.2‖ₑ ^ ((1 : ℝ) - Module.finrank ℝ ℂ) * hf.mk (fun y ↦ ‖f y‖ₑ) p.2) :=
    ((by fun_prop : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ₑ ^ ((1 : ℝ) - Module.finrank ℝ ℂ))).mul
      (hf.measurable_mk.comp measurable_snd)
  exact hk.lintegral_prod_right'.aemeasurable

/-- Hardy–Littlewood–Sobolev `L^{\tilde p}(ℂ) → L^p(ℂ)` inequality for the nonnegative planar
Riesz potential `TauCeti.rieszPotential volume 1`. -/
theorem rieszPotential_one_eLpNorm_le {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
  have hp_tilde_pos : 0 < p_tilde := by linarith
  have hp_inv_pos : 0 < 1 / p := by
    rw [hpq, sub_pos]
    exact one_div_lt_one_div_of_lt hp_tilde_pos hp2
  have hp_pos : 0 < p := one_div_pos.mp hp_inv_pos
  let pt : ℝ≥0 := Real.toNNReal p_tilde
  let pq : ℝ≥0 := Real.toNNReal p
  have hpt_coe : (pt : ℝ) = p_tilde := Real.coe_toNNReal p_tilde hp_tilde_pos.le
  have hpq_coe : (pq : ℝ) = p := Real.coe_toNNReal p hp_pos.le
  have hpt1 : 1 < pt := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one, hpt_coe]
    exact hp1
  have hpq' : (pq : ℝ)⁻¹ = (pt : ℝ)⁻¹ - (1 : ℝ) / Module.finrank ℝ ℂ := by
    rw [Complex.finrank_real_complex, hpq_coe, hpt_coe]
    simpa [one_div] using hpq
  obtain ⟨C₀, hC₀⟩ := TauCeti.exists_eLpNorm_rieszPotential_le (F := ℂ) (volume : Measure ℂ)
    one_pos hpt1 hpq'
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun f ↦ ?_⟩
  have hcoe_p : (pq : ℝ≥0∞) = ENNReal.ofReal p := rfl
  have hcoe_pt : (pt : ℝ≥0∞) = ENNReal.ofReal p_tilde := rfl
  rw [← hcoe_p, ← hcoe_pt]
  calc eLpNorm (TauCeti.rieszPotential volume 1 f) pq volume
      ≤ (C₀ : ℝ≥0∞) * eLpNorm f pt volume := hC₀ f
    _ ≤ ENNReal.ofReal ((C₀ : ℝ) + 1) * eLpNorm f pt volume := by
        gcongr
        rw [ENNReal.ofReal_add C₀.coe_nonneg zero_le_one, ENNReal.ofReal_coe_nnreal]
        exact le_self_add

/-- Hardy–Littlewood–Sobolev `L^{\tilde p}(ℂ) → L^p(ℂ)` inequality for the complex-valued planar
Riesz potential `rieszPotentialOp`. -/
theorem rieszPotentialOp_eLpNorm_le {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℂ → ℂ,
      eLpNorm (rieszPotentialOp f) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := by
  obtain ⟨C, hCpos, hC⟩ := rieszPotential_one_eLpNorm_le hp1 hp2 hpq
  refine ⟨C, hCpos, fun f ↦ ?_⟩
  by_cases hf : AEStronglyMeasurable f volume
  · calc eLpNorm (rieszPotentialOp f) (ENNReal.ofReal p) volume
        ≤ eLpNorm (TauCeti.rieszPotential volume 1 f) (ENNReal.ofReal p) volume := by
          refine eLpNorm_mono_eNorm (aestronglyMeasurable_rieszPotentialOp hf volume) fun x ↦ ?_
          simpa using enorm_rieszPotentialOp_le_rieszPotential f x
      _ ≤ ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume := hC f
  · rw [eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
    exact le_top

/-- Real-norm `MemLp` consequence of the planar Hardy–Littlewood–Sobolev inequality for
`rieszPotentialOp`. -/
theorem rieszPotentialOp_memLp_and_norm_le {p_tilde p : ℝ} (hp1 : 1 < p_tilde) (hp2 : p_tilde < 2)
    (hpq : 1 / p = 1 / p_tilde - 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ}, MemLp f (ENNReal.ofReal p_tilde) volume →
      MemLp (rieszPotentialOp f) (ENNReal.ofReal p) volume ∧
        (eLpNorm (rieszPotentialOp f) (ENNReal.ofReal p) volume).toReal ≤
          C * (eLpNorm f (ENNReal.ofReal p_tilde) volume).toReal := by
  obtain ⟨C, hCpos, hC⟩ := rieszPotentialOp_eLpNorm_le hp1 hp2 hpq
  refine ⟨C, hCpos, fun {f} hf ↦ ?_⟩
  have hbound := hC f
  have hlt : eLpNorm (rieszPotentialOp f) (ENNReal.ofReal p) volume < (∞ : ℝ≥0∞) :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)
  refine ⟨hlt, ?_⟩
  have hfin : ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p_tilde) volume ≠ (∞ : ℝ≥0∞) :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top).ne
  exact (ENNReal.toReal_mono hfin hbound).trans_eq
    (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCpos.le])

/-! ### Section 2: Principal-value Calderón–Zygmund singular integral -/

/-- The principal-value Calderón–Zygmund singular integral
`S f (z) = \lim_{ε → 0^+} ∫_{‖z - ζ‖ ≥ ε} f(ζ) / (z - ζ)^2 dm(ζ)`. -/
def pvSingularIntegral (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2)

/-- Defining equation for `pvSingularIntegral`. -/
theorem pvSingularIntegral_def (f : ℂ → ℂ) :
    pvSingularIntegral f = fun z ↦
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2) :=
  (rfl)

@[simp, grind =]
theorem pvSingularIntegral_apply (f : ℂ → ℂ) (z : ℂ) :
    pvSingularIntegral f z =
      limUnder (𝓝[>] (0 : ℝ)) (fun ε ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2) :=
  (rfl)

@[simp]
theorem pvSingularIntegral_zero : pvSingularIntegral 0 = 0 := by
  ext z
  rw [pvSingularIntegral_apply]
  have : (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, (0 : ℂ → ℂ) ζ / (z - ζ) ^ 2) = fun _ ↦ 0 := by
    ext ε; simp
  rw [this]
  exact tendsto_const_nhds.limUnder_eq

/-- The bounded `L^p(ℂ)` realization `-(π : ℂ) • B` of the principal-value singular integral `S`,
built from the Beurling transform `TauCeti.beurlingLp`. -/
def calderonZygmundLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    Lp ℂ p (volume : Measure ℂ) →L[ℂ] Lp ℂ p (volume : Measure ℂ) :=
  -(Real.pi : ℂ) • TauCeti.beurlingLp p hp hp_top

/-- Defining equation for `calderonZygmundLp`. -/
theorem calderonZygmundLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    calderonZygmundLp p hp hp_top = -(Real.pi : ℂ) • TauCeti.beurlingLp p hp hp_top :=
  (rfl)

/-- Calderón–Zygmund `L^p(ℂ)` boundedness of `calderonZygmundLp` for `1 < p < ∞`. -/
theorem exists_norm_calderonZygmundLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ p (volume : Measure ℂ), ‖calderonZygmundLp p hp hp_top f‖ ≤ C * ‖f‖ := by
  refine ⟨‖calderonZygmundLp p hp hp_top‖ + 1, by positivity, fun f ↦ ?_⟩
  calc ‖calderonZygmundLp p hp hp_top f‖
      ≤ ‖calderonZygmundLp p hp hp_top‖ * ‖f‖ := (calderonZygmundLp p hp hp_top).le_opNorm f
    _ ≤ (‖calderonZygmundLp p hp hp_top‖ + 1) * ‖f‖ := by gcongr; linarith

private lemma integral_exp_neg_two_mul_I :
    (∫ θ in -π..π, Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) = 0 := by
  have hderiv : ∀ θ ∈ uIcc (-π) π,
      HasDerivAt (fun t : ℝ ↦ ((-2 * I : ℂ)⁻¹) * Complex.exp ((-2 : ℂ) * (t : ℂ) * I))
        (Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (-2 : ℂ) * (t : ℂ) * I) (-2 * I) θ := by
      simpa [mul_assoc] using (((hasDerivAt_id θ).ofReal_comp.const_mul (-2 : ℂ)).mul_const I)
    have h2 := (h1.cexp).const_mul ((-2 * I : ℂ)⁻¹)
    have hne : (-2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
    refine h2.congr_deriv ?_
    calc (-2 * I : ℂ)⁻¹ * (Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) * (-2 * I))
        = ((-2 * I : ℂ)⁻¹ * (-2 * I)) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) := by ring
      _ = Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) := by rw [inv_mul_cancel₀ hne, one_mul]
  have hcont : Continuous (fun θ : ℝ ↦ Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hexp : Complex.exp ((-2 : ℂ) * (π : ℂ) * I) =
      Complex.exp ((-2 : ℂ) * ((-π : ℝ) : ℂ) * I) := by
    have h1 : (-2 : ℂ) * (π : ℂ) * I = (-1 : ℤ) * (2 * π * I) := by push_cast; ring
    have h2 : (-2 : ℂ) * ((-π : ℝ) : ℂ) * I = (1 : ℤ) * (2 * π * I) := by push_cast; ring
    rw [h1, h2, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
  rw [hexp, sub_self]

private lemma wirtinger_green_integrand_inv_sq (ϕ : ℂ → ℂ) {z ζ : ℂ} (hne : z - ζ ≠ 0)
    (hd : DifferentiableAt ℝ ϕ ζ) :
    (2 : ℂ)⁻¹ *
        (fderiv ℝ (fun w ↦ ϕ w / (z - w)) ζ 1 - I * fderiv ℝ (fun w ↦ ϕ w / (z - w)) ζ I) =
      ϕ ζ / (z - ζ) ^ 2 + TauCeti.wirtingerDeriv ϕ ζ 1 / (z - ζ) := by
  have hd_sub : HasFDerivAt (fun w : ℂ ↦ z - w) (-ContinuousLinearMap.id ℝ ℂ) ζ :=
    (hasFDerivAt_id ζ).const_sub z
  have hd_inv : HasFDerivAt (fun w : ℂ ↦ (z - w)⁻¹)
      (((z - ζ) ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h := ((hasFDerivAt_inv hne).restrictScalars ℝ).comp ζ hd_sub
    refine h.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    ring
  have hd_quot : HasFDerivAt (fun w : ℂ ↦ ϕ w / (z - w))
      ((z - ζ)⁻¹ • fderiv ℝ ϕ ζ + (ϕ ζ / (z - ζ) ^ 2) • ContinuousLinearMap.id ℝ ℂ) ζ := by
    have h := (hd.hasFDerivAt.mul hd_inv).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ (div_eq_mul_inv (ϕ w) (z - w)).symm)
    refine h.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [div_eq_mul_inv]
    ring
  rw [hd_quot.fderiv, TauCeti.wirtingerDeriv_apply]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  field_simp [hne]
  ring_nf
  simp only [I_sq]
  ring

/-- Pointwise convergence of the principal-value singular integral on smooth compactly supported
functions: for `ϕ ∈ C_c^∞(ℂ)`, `S ϕ (z) = -π ∂_z (cauchyTransform ϕ)(z)`. -/
theorem tendsto_pvSingularIntegral_contDiff_hasCompactSupport {ϕ : ℂ → ℂ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) (z : ℂ) :
    Tendsto (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, ϕ ζ / (z - ζ) ^ 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(Real.pi : ℂ) * TauCeti.wirtingerDeriv (TauCeti.cauchyTransform ϕ) z 1)) := by
  obtain ⟨R₀, hR₀⟩ := hc.isCompact.isBounded.subset_closedBall z
  let R : ℝ := max R₀ 1 + 1
  have hR_pos : 1 < R := by
    have : 1 ≤ max R₀ 1 := le_max_right _ _
    linarith
  have hsupp : Function.support ϕ ⊆ ball z R := by
    intro ζ hζ
    have h1 : ζ ∈ closedBall z R₀ := hR₀ (subset_tsupport ϕ hζ)
    rw [mem_closedBall, dist_comm] at h1
    rw [mem_ball, dist_comm]
    have : R₀ ≤ max R₀ 1 := le_max_left _ _
    linarith
  let wϕ : ℂ → ℂ := fun ζ ↦ TauCeti.wirtingerDeriv ϕ ζ 1
  have hwϕ_cont : Continuous wϕ := by
    have hd : Continuous (fderiv ℝ ϕ) := hϕ.continuous_fderiv (by simp)
    dsimp [wϕ]
    simp only [TauCeti.wirtingerDeriv_apply]
    fun_prop
  have hsupp_w : Function.support wϕ ⊆ closedBall z R := by
    intro ζ hζ
    have hζ' : ζ ∈ tsupport ϕ := by
      by_contra hnot
      have h0 : ϕ =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [Function.mem_support] at hζ
      dsimp [wϕ] at hζ
      rw [h0.wirtingerDeriv_eq, TauCeti.wirtingerDeriv_apply] at hζ
      exact hζ (by simp)
    have h1 : ζ ∈ closedBall z R₀ := hR₀ hζ'
    exact closedBall_subset_closedBall (by have := le_max_left R₀ 1; linarith) h1
  have hwϕ_cpt : HasCompactSupport wϕ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z R) hsupp_w
  -- Identify `-π ∂_z (cauchyTransform ϕ)(z)` with `-∫ ζ, wϕ ζ / (z - ζ)`.
  have htarget : -(Real.pi : ℂ) * TauCeti.wirtingerDeriv (TauCeti.cauchyTransform ϕ) z 1 =
      -∫ ζ : ℂ, wϕ ζ / (z - ζ) := by
    have hf1 : fderiv ℝ (TauCeti.cauchyTransform ϕ) z 1 =
        TauCeti.cauchyTransform (fun ζ ↦ fderiv ℝ ϕ ζ 1) z :=
      hc.fderiv_cauchyTransform_apply (hϕ.of_le (by simp)) z 1
    have hfI : fderiv ℝ (TauCeti.cauchyTransform ϕ) z I =
        TauCeti.cauchyTransform (fun ζ ↦ fderiv ℝ ϕ ζ I) z :=
      hc.fderiv_cauchyTransform_apply (hϕ.of_le (by simp)) z I
    have hintL : Integrable (fun ζ ↦ (z - ζ)⁻¹ • fderiv ℝ ϕ ζ) :=
      (Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport
        (hϕ.continuous_fderiv (by simp)) (hc.fderiv ℝ)
    have hint1 : Integrable (fun ζ ↦ (z - ζ)⁻¹ • fderiv ℝ ϕ ζ 1) := by
      simpa only [smul_apply] using hintL.apply_continuousLinearMap 1
    have hintI : Integrable (fun ζ ↦ (z - ζ)⁻¹ • fderiv ℝ ϕ ζ I) := by
      simpa only [smul_apply] using hintL.apply_continuousLinearMap I
    rw [TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, hf1, hfI, TauCeti.cauchyTransform_apply]
    set I1 : ℂ := ∫ ζ : ℂ, (z - ζ)⁻¹ * fderiv ℝ ϕ ζ 1
    set II : ℂ := ∫ ζ : ℂ, (z - ζ)⁻¹ * fderiv ℝ ϕ ζ I
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcalc : -(Real.pi : ℂ) *
        ((2 : ℂ)⁻¹ * ((Real.pi : ℂ)⁻¹ * I1 - I * ((Real.pi : ℂ)⁻¹ * II))) =
        -(2 : ℂ)⁻¹ * (I1 - I * II) := by
      field_simp [hpi]
    rw [hcalc]
    have hint1' : Integrable (fun ζ ↦ (z - ζ)⁻¹ * fderiv ℝ ϕ ζ 1) := hint1
    have hintI' : Integrable (fun ζ ↦ (z - ζ)⁻¹ * fderiv ℝ ϕ ζ I) := hintI
    have hsub_int : I1 - I * II =
        ∫ ζ : ℂ, ((z - ζ)⁻¹ * fderiv ℝ ϕ ζ 1 - I * ((z - ζ)⁻¹ * fderiv ℝ ϕ ζ I)) := by
      dsimp [I1, II]
      rw [← integral_const_mul, ← integral_sub hint1' (hintI'.const_mul I)]
    rw [hsub_int, neg_mul, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
    dsimp [wϕ]
    rw [TauCeti.wirtingerDeriv_apply]
    simp only [smul_eq_mul, mul_one, div_eq_mul_inv]
    ring
  rw [htarget]
  -- Apply Green's formula on the annulus to `B'(v, w) = v.1 * w.2` and `u(ζ) = (Q(ζ), conj ζ)`.
  let B' : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℂ :=
    (((ContinuousLinearMap.mul ℝ ℂ).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)).flip.comp
        (ContinuousLinearMap.snd ℝ ℂ ℂ)).flip
  let Q : ℂ → ℂ := fun ζ ↦ ϕ ζ / (z - ζ)
  let u : ℂ → ℂ × ℂ := fun ζ ↦ (Q ζ, conj ζ)
  have hQ_smooth : ContDiffOn ℝ ∞ Q {z}ᶜ := by
    intro ζ hζ
    have hne : z - ζ ≠ 0 := sub_ne_zero.mpr (Ne.symm (mem_compl_singleton_iff.mp hζ))
    have hinv_c : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (z - w)⁻¹) ζ :=
      ((contDiffAt_inv ℝ hne).comp ζ (contDiffAt_const.sub contDiffAt_id))
    exact ((hϕ.contDiffAt.mul hinv_c).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ div_eq_mul_inv (ϕ w) (z - w))).contDiffWithinAt
  have hu_smooth : ∀ ζ : ℂ, ζ ≠ z → ContDiffAt ℝ 2 u ζ := fun ζ hζ ↦
    ((hQ_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hζ)).of_le (by simp)).prodMk
      Complex.conjCLE.contDiff.contDiffAt
  have hannulus : ∀ ε : ℝ, 0 < ε → ε < R →
      (∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, ϕ ζ / (z - ζ) ^ 2) =
        (2 : ℂ)⁻¹ *
            (∫ θ in -π..π, (ϕ (circleMap z ε θ) - ϕ z) *
              Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) -
          ∫ ζ in {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R}, wϕ ζ / (z - ζ) := by
    intro ε hε hεR
    let A : Set ℂ := {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R}
    have hA_meas : MeasurableSet A := by
      have hn : Continuous (fun ζ : ℂ ↦ ‖ζ - z‖) := by fun_prop
      exact (isClosed_le continuous_const hn).measurableSet.inter
        (isClosed_le hn continuous_const).measurableSet
    have hA_cpt : IsCompact A := by
      refine (isCompact_closedBall z R).of_isClosed_subset ?_ fun ζ hζ ↦ ?_
      · have hn : Continuous (fun ζ : ℂ ↦ ‖ζ - z‖) := by fun_prop
        exact (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
      · exact mem_closedBall.mpr (by rw [dist_eq_norm]; exact hζ.2)
    have hA_eq : (∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, ϕ ζ / (z - ζ) ^ 2) =
        ∫ ζ in A, ϕ ζ / (z - ζ) ^ 2 := by
      have hbig_meas : MeasurableSet {ζ : ℂ | ε ≤ ‖z - ζ‖} :=
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
      rw [← integral_indicator hbig_meas, ← integral_indicator hA_meas]
      congr 1 with ζ
      by_cases hζA : ζ ∈ A
      · have hζbig : ζ ∈ {w : ℂ | ε ≤ ‖z - w‖} := by
          rw [mem_ofPred_eq, norm_sub_rev]
          exact hζA.1
        rw [Set.indicator_of_mem hζA, Set.indicator_of_mem hζbig]
      · rw [Set.indicator_of_notMem hζA]
        by_cases hζbig : ζ ∈ {w : ℂ | ε ≤ ‖z - w‖}
        · rw [Set.indicator_of_mem hζbig]
          have hnot : ζ ∉ Function.support ϕ := fun hs ↦ by
            have hlt : ‖ζ - z‖ < R := by simpa [mem_ball, dist_eq_norm] using hsupp hs
            have h1 : ε ≤ ‖ζ - z‖ := by rw [norm_sub_rev]; exact hζbig
            exact hζA ⟨h1, hlt.le⟩
          simp [Function.notMem_support.mp hnot]
        · rw [Set.indicator_of_notMem hζbig]
    rw [hA_eq]
    have hne_of_mem : ∀ {ζ : ℂ}, ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R → ζ ≠ z := by
      intro ζ hζ h
      rw [h, sub_self, norm_zero] at hζ
      linarith [hζ.1]
    have hgreen := ContinuousLinearMap.integral_bilinear_fderiv_sub_annulus B' z hε.le hεR.le
      fun ζ hζ ↦ hu_smooth ζ (hne_of_mem hζ)
    have hint_A : ∀ ζ ∈ A,
        (2 : ℂ)⁻¹ * I * (B' (fderiv ℝ u ζ 1) (fderiv ℝ u ζ I) -
            B' (fderiv ℝ u ζ I) (fderiv ℝ u ζ 1)) =
          ϕ ζ / (z - ζ) ^ 2 + wϕ ζ / (z - ζ) := by
      intro ζ hζ
      have hζ_ne : ζ ≠ z := hne_of_mem hζ
      have hdQ : DifferentiableAt ℝ Q ζ :=
        (hQ_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hζ_ne)).differentiableAt (by simp)
      have hdu : fderiv ℝ u ζ = (fderiv ℝ Q ζ).prod Complex.conjCLE.toContinuousLinearMap :=
        (hdQ.hasFDerivAt.prodMk Complex.conjCLE.hasFDerivAt).fderiv
      rw [hdu]
      have hBval : (2 : ℂ)⁻¹ * I *
            (B' ((fderiv ℝ Q ζ).prod Complex.conjCLE.toContinuousLinearMap 1)
              ((fderiv ℝ Q ζ).prod Complex.conjCLE.toContinuousLinearMap I) -
            B' ((fderiv ℝ Q ζ).prod Complex.conjCLE.toContinuousLinearMap I)
              ((fderiv ℝ Q ζ).prod Complex.conjCLE.toContinuousLinearMap 1)) =
          (2 : ℂ)⁻¹ * (fderiv ℝ Q ζ 1 - I * fderiv ℝ Q ζ I) := by
        simp only [B', ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
        ring_nf
        simp only [I_sq]
        ring
      rw [hBval]
      exact wirtinger_green_integrand_inv_sq ϕ (sub_ne_zero.mpr hζ_ne.symm)
        (hϕ.differentiable (by simp) ζ)
    have hint_sq : IntegrableOn (fun ζ ↦ ϕ ζ / (z - ζ) ^ 2) A := by
      refine (ContinuousOn.integrableOn_compact hA_cpt ?_)
      refine hϕ.continuous.continuousOn.div
        ((continuous_const.sub continuous_id).pow 2).continuousOn fun ζ hζ h0 ↦ ?_
      have hzζ : z - ζ = 0 := sq_eq_zero_iff.mp h0
      have : ‖ζ - z‖ = 0 := by rw [norm_sub_rev, hzζ, norm_zero]
      linarith [hζ.1]
    have hint_w : IntegrableOn (fun ζ ↦ wϕ ζ / (z - ζ)) A := by
      refine (ContinuousOn.integrableOn_compact hA_cpt ?_)
      refine hwϕ_cont.continuousOn.div (continuous_const.sub continuous_id).continuousOn
        fun ζ hζ h0 ↦ ?_
      have : ‖ζ - z‖ = 0 := by rw [norm_sub_rev, h0, norm_zero]
      linarith [hζ.1]
    have hlhs : (∫ ζ in A, ϕ ζ / (z - ζ) ^ 2) + ∫ ζ in A, wϕ ζ / (z - ζ) =
        ((2 : ℂ)⁻¹ * I) * ∫ ζ in A,
          (B' (fderiv ℝ u ζ 1) (fderiv ℝ u ζ I) - B' (fderiv ℝ u ζ I) (fderiv ℝ u ζ 1)) := by
      rw [← integral_add hint_sq hint_w, ← integral_const_mul]
      exact setIntegral_congr_fun hA_meas fun ζ hζ ↦ (hint_A ζ hζ).symm
    have hout_zero : (∫ θ in -π..π,
        B' (u (circleMap z R θ)) (fderiv ℝ u (circleMap z R θ) (circleMap 0 R θ * I))) = 0 := by
      have hzero_fn : (fun θ : ℝ ↦
          B' (u (circleMap z R θ)) (fderiv ℝ u (circleMap z R θ) (circleMap 0 R θ * I))) =
          fun _ ↦ 0 := by
        ext θ
        have hnot : circleMap z R θ ∉ Function.support ϕ := fun hs ↦ by
          have hlt : ‖circleMap z R θ - z‖ < R := by simpa [mem_ball, dist_eq_norm] using hsupp hs
          rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)] at hlt
          exact lt_irrefl _ hlt
        simp [B', u, Q, Function.notMem_support.mp hnot]
      rw [hzero_fn, intervalIntegral.integral_zero]
    have hin_eq : (∫ θ in -π..π,
        B' (u (circleMap z ε θ)) (fderiv ℝ u (circleMap z ε θ) (circleMap 0 ε θ * I))) =
        I * ∫ θ in -π..π, (ϕ (circleMap z ε θ) - ϕ z) *
          Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) := by
      have hcongr : ∀ θ : ℝ,
          B' (u (circleMap z ε θ)) (fderiv ℝ u (circleMap z ε θ) (circleMap 0 ε θ * I)) =
            I * ((ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) +
              (I * ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) := fun θ ↦ by
        have hne : circleMap z ε θ ≠ z := circleMap_ne_center hε.ne'
        have hdQ : DifferentiableAt ℝ Q (circleMap z ε θ) :=
          (hQ_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hne)).differentiableAt (by simp)
        have hdu : fderiv ℝ u (circleMap z ε θ) =
            (fderiv ℝ Q (circleMap z ε θ)).prod Complex.conjCLE.toContinuousLinearMap :=
          (hdQ.hasFDerivAt.prodMk Complex.conjCLE.hasFDerivAt).fderiv
        rw [hdu]
        simp only [B', u, Q, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.mul_apply',
          ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply]
        have hsub : z - circleMap z ε θ = -(ε : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          simp only [circleMap]
          ring
        have hc0 : circleMap 0 ε θ = (ε : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          simp [circleMap]
        have hconj : conj ((ε : ℂ) * Complex.exp ((θ : ℂ) * I) * I) =
            -((ε : ℂ) * Complex.exp (-((θ : ℂ) * I)) * I) := by
          have hexp_c : conj (Complex.exp ((θ : ℂ) * I)) = Complex.exp (-((θ : ℂ) * I)) := by
            rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
          rw [map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, hexp_c]
          ring
        have hexp2 : Complex.exp (-((θ : ℂ) * I)) =
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hsub, hc0, hconj, hexp2]
        have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
        have he_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
        field_simp [hε_ne, he_ne]
        ring
      simp_rw [hcongr]
      have hcm_cont : Continuous (circleMap z ε) := by
        change Continuous (fun θ : ℝ ↦ z + (ε : ℂ) * Complex.exp ((θ : ℂ) * I))
        fun_prop
      have hi_diff : IntervalIntegrable
          (fun θ : ℝ ↦ I * ((ϕ (circleMap z ε θ) - ϕ z) *
            Complex.exp ((-2 : ℂ) * (θ : ℂ) * I))) volume (-π) π :=
        (continuous_const.mul (((hϕ.continuous.comp hcm_cont).sub continuous_const).mul
          (by fun_prop))).intervalIntegrable _ _
      have hi_const : IntervalIntegrable
          (fun θ : ℝ ↦ (I * ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)) volume (-π) π :=
        (continuous_const.mul (by fun_prop)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_diff hi_const,
        intervalIntegral.integral_const_mul (I * ϕ z), integral_exp_neg_two_mul_I,
        mul_zero, add_zero, intervalIntegral.integral_const_mul]
    rw [hgreen, hout_zero, zero_sub, hin_eq] at hlhs
    set J := ∫ θ in -π..π, (ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)
    have hcoeff : ((2 : ℂ)⁻¹ * I) * (-(I * J)) = (2 : ℂ)⁻¹ * J := by
      linear_combination -(2 : ℂ)⁻¹ * J * Complex.I_sq
    rw [hcoeff] at hlhs
    linear_combination hlhs
  -- Take the limit as `ε → 0^+`: the inner circle difference vanishes by continuity of `ϕ` at `z`,
  -- and the `wϕ / (z - ζ)` integral converges to `∫ wϕ / (z - ζ)` by dominated convergence.
  have hlim_inner : Tendsto
      (fun ε : ℝ ↦ (2 : ℂ)⁻¹ *
        (∫ θ in -π..π, (ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    suffices h0 : Tendsto
        (fun ε : ℝ ↦ ∫ θ in -π..π,
          (ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 0) by
      simpa using h0.const_mul ((2 : ℂ)⁻¹)
    rw [Metric.tendsto_nhds]
    intro η hη
    have hη' : 0 < η / (2 * π + 1) := div_pos hη (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hϕ.continuous.continuousAt _ hη'
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    rw [dist_zero_right]
    have hnorm_le : ∀ θ ∈ uIoc (-π) π,
        ‖(ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)‖ ≤
          η / (2 * π + 1) := fun θ _ ↦ by
      have hexp_norm : ‖Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)‖ = 1 := by
        simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (-2 * θ)
      rw [norm_mul, hexp_norm, mul_one, ← dist_eq_norm]
      refine (hδ ?_).le
      rw [dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hε.1]
      exact hε.2
    calc ‖∫ θ in -π..π, (ϕ (circleMap z ε θ) - ϕ z) * Complex.exp ((-2 : ℂ) * (θ : ℂ) * I)‖
        ≤ (η / (2 * π + 1)) * |π - (-π)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hnorm_le
      _ = (η / (2 * π + 1)) * (2 * π) := by
          rw [show π - (-π) = 2 * π by ring, abs_of_pos (by positivity)]
      _ < (η / (2 * π + 1)) * (2 * π + 1) := by gcongr; linarith
      _ = η := div_mul_cancel₀ η (by positivity)
  have hlim_w : Tendsto
      (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R}, wϕ ζ / (z - ζ))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ ζ : ℂ, wϕ ζ / (z - ζ))) := by
    have hint_all : Integrable (fun ζ : ℂ ↦ wϕ ζ / (z - ζ)) := by
      have h := (Complex.locallyIntegrable_sub_inv z).integrable_smul_right_of_hasCompactSupport
        hwϕ_cont hwϕ_cpt
      exact h.congr (ae_of_all _ fun ζ ↦ by simp [smul_eq_mul, div_eq_mul_inv, mul_comm])
    let F : ℝ → ℂ → ℂ := fun ε ζ ↦
      {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R}.indicator (fun ζ ↦ wϕ ζ / (z - ζ)) ζ
    have hF_eq : ∀ ε : ℝ,
        (∫ ζ in {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R}, wϕ ζ / (z - ζ)) = ∫ ζ, F ε ζ := by
      intro ε
      have hmeas : MeasurableSet {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R} := by
        have hn : Continuous (fun ζ : ℂ ↦ ‖ζ - z‖) := by fun_prop
        exact (isClosed_le continuous_const hn).measurableSet.inter
          (isClosed_le hn continuous_const).measurableSet
      exact (integral_indicator hmeas).symm
    simp_rw [hF_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun ζ ↦ ‖wϕ ζ / (z - ζ)‖) ?_ ?_
      hint_all.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hmeas : MeasurableSet {ζ : ℂ | ε ≤ ‖ζ - z‖ ∧ ‖ζ - z‖ ≤ R} := by
        have hn : Continuous (fun ζ : ℂ ↦ ‖ζ - z‖) := by fun_prop
        exact (isClosed_le continuous_const hn).measurableSet.inter
          (isClosed_le hn continuous_const).measurableSet
      exact hint_all.aestronglyMeasurable.indicator hmeas
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact ae_of_all _ fun ζ ↦ norm_indicator_le_norm_self _ _
    · have hz_null : ∀ᵐ ζ : ℂ ∂volume, ζ ≠ z := by
        rw [ae_iff]
        simp
      filter_upwards [hz_null] with ζ hζ
      by_cases hζR : ‖ζ - z‖ ≤ R
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (norm_sub_pos_iff.mpr hζ)] with ε hε
        have hmem : ζ ∈ {w : ℂ | ε ≤ ‖w - z‖ ∧ ‖w - z‖ ≤ R} := ⟨hε.2.le, hζR⟩
        dsimp [F]
        rw [Set.indicator_of_mem hmem]
      · have hnot : wϕ ζ = 0 := by
          by_contra hs
          have hle : dist ζ z ≤ R := mem_closedBall.mp (hsupp_w hs)
          rw [dist_eq_norm] at hle
          exact hζR hle
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε _
        dsimp [F]
        rw [Set.indicator_apply_eq_zero.mpr fun _ ↦ by simp [hnot], hnot, zero_div]
  have hlim_diff := hlim_inner.sub hlim_w
  rw [zero_sub] at hlim_diff
  refine hlim_diff.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < R)] with ε hε
  exact (hannulus ε hε.1 hε.2).symm

/-- Pointwise evaluation of `pvSingularIntegral ϕ` for `ϕ ∈ C_c^∞(ℂ)`. -/
theorem pvSingularIntegral_eq_of_contDiff_hasCompactSupport {ϕ : ℂ → ℂ}
    (hϕ : ContDiff ℝ ∞ ϕ) (hc : HasCompactSupport ϕ) (z : ℂ) :
    pvSingularIntegral ϕ z =
      -(Real.pi : ℂ) * TauCeti.wirtingerDeriv (TauCeti.cauchyTransform ϕ) z 1 :=
  (tendsto_pvSingularIntegral_contDiff_hasCompactSupport hϕ hc z).limUnder_eq

/-- On smooth compactly supported functions, `calderonZygmundLp` agrees almost everywhere with the
pointwise principal-value singular integral `pvSingularIntegral`. -/
theorem calderonZygmundLp_coeFn_ae_eq_pvSingularIntegral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {ϕ : ℂ → ℂ} (hϕ : ContDiff ℝ ∞ ϕ)
    (hc : HasCompactSupport ϕ) :
    ∀ᵐ z : ℂ ∂volume,
      calderonZygmundLp p hp hp_top
        ((hϕ.continuous.memLp_of_hasCompactSupport hc).toLp ϕ) z = pvSingularIntegral ϕ z := by
  have hmem : MemLp ϕ p (volume : Measure ℂ) := hϕ.continuous.memLp_of_hasCompactSupport hc
  have hsmul_ae := Lp.coeFn_smul (-(Real.pi : ℂ)) (TauCeti.beurlingLp p hp hp_top (hmem.toLp ϕ))
  have hb_ae := (hc.wirtingerDeriv_cauchyTransform_ae_eq_beurlingLp hϕ hp hp_top).symm
  filter_upwards [hsmul_ae, hb_ae] with z hz1 hz2
  rw [calderonZygmundLp_def, smul_apply, hz1, Pi.smul_apply, smul_eq_mul, hz2,
    pvSingularIntegral_eq_of_contDiff_hasCompactSupport hϕ hc z]

/-- If `f ∈ L^p(ℂ)` (`1 < p < ∞`) is smooth on an open set `U`, then the principal-value limit
defining `pvSingularIntegral f z` exists at every `z ∈ U` and agrees almost everywhere on `U` with
`calderonZygmundLp p hp hp_top`. -/
theorem calderonZygmundLp_ae_eq_pvSingularIntegral_on_isOpen {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) {f : ℂ → ℂ}
    (hf : MemLp f p (volume : Measure ℂ)) {U : Set ℂ} (hU : IsOpen U)
    (hsmooth : ContDiffOn ℝ ∞ f U) :
    (∀ z ∈ U, ∃ w : ℂ,
      Tendsto (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 w)) ∧
      ∀ᵐ z : ℂ ∂volume.restrict U,
        calderonZygmundLp p hp hp_top (hf.toLp f) z = pvSingularIntegral f z := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp).ne' hp_top
  have hp1_real : 1 < p.toReal := by
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp
  let q_real : ℝ := p.toReal / (p.toReal - 1)
  have hq_pos : 0 < q_real := div_pos hp_pos (sub_pos.mpr hp1_real)
  have hq1_real : 1 < q_real := by
    dsimp [q_real]
    rw [one_lt_div (sub_pos.mpr hp1_real)]
    linarith
  let q : ℝ≥0∞ := ENNReal.ofReal q_real
  have hpq_triple : ENNReal.HolderTriple p q 1 := ⟨by
    rw [← ENNReal.ofReal_toReal hp_top, ← ENNReal.ofReal_inv_of_pos hp_pos,
      ← ENNReal.ofReal_inv_of_pos hq_pos, ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le)
        (inv_nonneg.mpr hq_pos.le), inv_one]
    have hsum : p.toReal⁻¹ + q_real⁻¹ = 1 := by
      dsimp [q_real]
      have hne : p.toReal ≠ 0 := hp_pos.ne'
      have hne1 : p.toReal - 1 ≠ 0 := (sub_pos.mpr hp1_real).ne'
      field_simp [hne, hne1]
      ring
    rw [hsum, ENNReal.ofReal_one]⟩
  -- Helper: far-field kernel `{ζ | δ ≤ ‖z - ζ‖}.indicator (‖(z - ζ)^2‖⁻¹)` lies in `L^q(ℂ)`
  -- with norm uniform in `z`.
  have hkernel_memLp : ∀ {δ : ℝ} (hδ : 0 < δ) (z : ℂ),
      MemLp (({ζ : ℂ | δ ≤ ‖z - ζ‖}).indicator fun ζ ↦ ‖(z - ζ) ^ 2‖⁻¹)
        q (volume : Measure ℂ) ∧
      eLpNorm (({ζ : ℂ | δ ≤ ‖z - ζ‖}).indicator fun ζ ↦ ‖(z - ζ) ^ 2‖⁻¹)
        q (volume : Measure ℂ) =
      eLpNorm (({ζ : ℂ | δ ≤ ‖(0 : ℂ) - ζ‖}).indicator fun ζ ↦ ‖((0 : ℂ) - ζ) ^ 2‖⁻¹)
        q (volume : Measure ℂ) := by
    intro δ hδ z
    let k_z : ℂ → ℝ := ({ζ : ℂ | δ ≤ ‖z - ζ‖}).indicator fun ζ ↦ ‖(z - ζ) ^ 2‖⁻¹
    let k_0 : ℂ → ℝ := ({ζ : ℂ | δ ≤ ‖(0 : ℂ) - ζ‖}).indicator fun ζ ↦ ‖((0 : ℂ) - ζ) ^ 2‖⁻¹
    have hk_eq : k_z = fun ζ ↦ k_0 (ζ - z) := by
      ext ζ
      have hn : ‖(0 : ℂ) - (ζ - z)‖ = ‖z - ζ‖ := by
        rw [zero_sub, norm_neg, norm_sub_rev]
      have hsq : ‖((0 : ℂ) - (ζ - z)) ^ 2‖ = ‖(z - ζ) ^ 2‖ := by
        rw [norm_pow, norm_pow, hn]
      by_cases h : δ ≤ ‖z - ζ‖
      · have hm1 : ζ ∈ {w : ℂ | δ ≤ ‖z - w‖} := h
        have hm2 : ζ - z ∈ {w : ℂ | δ ≤ ‖(0 : ℂ) - w‖} := by rw [mem_ofPred_eq, hn]; exact h
        dsimp [k_z, k_0]
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, hsq]
      · have hm1 : ζ ∉ {w : ℂ | δ ≤ ‖z - w‖} := h
        have hm2 : ζ - z ∉ {w : ℂ | δ ≤ ‖(0 : ℂ) - w‖} := by rw [mem_ofPred_eq, hn]; exact h
        dsimp [k_z, k_0]
        rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    have hk0_meas : Measurable k_0 := by
      refine Measurable.indicator (by fun_prop) ?_
      exact (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
    have hkz_meas : Measurable k_z := by
      rw [hk_eq]
      exact hk0_meas.comp (measurable_id.sub_const z)
    have heq_norm : eLpNorm k_z q (volume : Measure ℂ) = eLpNorm k_0 q (volume : Measure ℂ) := by
      rw [hk_eq]
      have hmp : MeasurePreserving (fun ζ : ℂ ↦ ζ - z) volume volume := by
        simpa [sub_eq_add_neg] using MeasureTheory.measurePreserving_add_right volume (-z)
      exact eLpNorm_comp_measurePreserving hk0_meas.aestronglyMeasurable hmp
    have hk0_lt : eLpNorm k_0 q (volume : Measure ℂ) < (∞ : ℝ≥0∞) := by
      rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal hq_pos.le]
      · have hpow_eq : ∀ ζ : ℂ, ‖k_0 ζ‖ₑ ^ q_real =
            ({ζ : ℂ | δ ≤ ‖(0 : ℂ) - ζ‖}).indicator
              (fun ζ ↦ ENNReal.ofReal (‖ζ‖ ^ (-2 * q_real))) ζ := by
          intro ζ
          by_cases hζ : δ ≤ ‖(0 : ℂ) - ζ‖
          · have hm : ζ ∈ {w : ℂ | δ ≤ ‖(0 : ℂ) - w‖} := hζ
            have hn_pos : 0 < ‖ζ‖ := by rw [zero_sub, norm_neg] at hζ; linarith
            dsimp [k_0]
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, norm_pow, zero_sub, norm_neg,
              Real.eNorm_eq_ofReal (by positivity)]
            have hpow_r : (ENNReal.ofReal ((‖ζ‖ ^ 2)⁻¹)) ^ q_real =
                ENNReal.ofReal (((‖ζ‖ ^ 2)⁻¹) ^ q_real) :=
              ENNReal.ofReal_rpow_of_nonneg (by positivity) hq_pos.le
            rw [hpow_r]
            congr 1
            rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
              ← Real.rpow_neg hn_pos.le]
            congr 1
            norm_num
          · have hm : ζ ∉ {w : ℂ | δ ≤ ‖(0 : ℂ) - w‖} := hζ
            dsimp [k_0]
            rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, eNorm_zero,
              ENNReal.zero_rpow_of_pos hq_pos]
        simp_rw [hpow_eq]
        have hm_set : MeasurableSet {ζ : ℂ | δ ≤ ‖(0 : ℂ) - ζ‖} :=
          (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
        rw [lintegral_indicator hm_set]
        have hsub_compl : {ζ : ℂ | δ ≤ ‖(0 : ℂ) - ζ‖} ⊆ (closedBall (0 : ℂ) (δ / 2))ᶜ :=
          fun ζ hζ hball ↦ by
            rw [mem_closedBall, dist_zero_right] at hball
            have h1 : δ ≤ ‖ζ‖ := by simpa [zero_sub, norm_neg] using mem_ofPred_eq.mp hζ
            linarith
        refine lt_of_le_of_lt (lintegral_mono_set hsub_compl) ?_
        have hint_tail : IntegrableOn (fun ζ : ℂ ↦ ‖ζ‖ ^ (-2 * q_real))
            (closedBall (0 : ℂ) (δ / 2))ᶜ := by
          rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (by positivity),
            Complex.finrank_real_complex]
          push_cast
          linarith
        have hlt := hint_tail.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_eNorm] at hlt
        refine lt_of_le_of_lt (lintegral_mono fun ζ ↦ ?_) hlt
        rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (norm_nonneg ζ) _)]
      · exact hk0_meas.aestronglyMeasurable
    exact ⟨heq_norm.trans_lt hk0_lt, heq_norm⟩
  -- Localize around each `z₀ ∈ U`.
  have hlocal : ∀ z₀ ∈ U, ∃ r > 0, ball z₀ r ⊆ U ∧
      (∀ z ∈ ball z₀ r, ∃ w : ℂ,
        Tendsto (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 w)) ∧
      ∀ᵐ z : ℂ ∂volume.restrict (ball z₀ r),
        calderonZygmundLp p hp hp_top (hf.toLp f) z = pvSingularIntegral f z := by
    intro z₀ hz₀
    obtain ⟨R, hR_pos, hRU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
    let r : ℝ := R / 4
    have hr_pos : 0 < r := by positivity
    have hball_sub : ball z₀ r ⊆ U := (ball_subset_ball (by dsimp [r]; linarith)).trans hRU
    have hK_sub : closedBall z₀ (3 * r) ⊆ U := by
      refine (closedBall_subset_ball ?_).trans hRU
      dsimp [r]; linarith
    obtain ⟨ψ, hψ_smooth, -, hψ_one, hψ_cpt, hψ_tsupp⟩ :=
      (isCompact_closedBall z₀ (3 * r)).exists_contDiff_cutoff hU hK_sub
    let ϕ : ℂ → ℂ := fun ζ ↦ (ψ ζ : ℂ) * f ζ
    have hϕ_smooth : ContDiff ℝ ∞ ϕ := by
      simpa only [ϕ, Complex.real_smul] using
        hsmooth.contDiff_smul_of_tsupport_subset hU hψ_smooth.contDiffOn hψ_tsupp
    have hϕ_cpt : HasCompactSupport ϕ := by
      refine HasCompactSupport.of_support_subset_isCompact hψ_cpt.isCompact fun ζ hζ ↦ ?_
      rw [Function.mem_support] at hζ
      have hψζ : ψ ζ ≠ 0 := fun h0 ↦ hζ (by simp [ϕ, h0])
      exact subset_tsupport ψ hψζ
    let g : ℂ → ℂ := f - ϕ
    have hϕ_mem : MemLp ϕ p (volume : Measure ℂ) :=
      hϕ_smooth.continuous.memLp_of_hasCompactSupport hϕ_cpt
    have hg_mem : MemLp g p (volume : Measure ℂ) := hf.sub hϕ_mem
    have hg_zero_ball : ∀ ζ ∈ closedBall z₀ (3 * r), g ζ = 0 := by
      intro ζ hζ
      have h1 : ψ ζ = 1 := interior_subset (hψ_one hζ)
      simp [g, ϕ, h1]
    let K_norm : ℝ≥0∞ :=
      eLpNorm (({ζ : ℂ | r ≤ ‖(0 : ℂ) - ζ‖}).indicator fun ζ ↦ ‖((0 : ℂ) - ζ) ^ 2‖⁻¹)
        q (volume : Measure ℂ)
    have hK_lt : K_norm < (∞ : ℝ≥0∞) := (hkernel_memLp hr_pos 0).1.eLpNorm_lt_top
    have hfar_int_and_bound : ∀ {h : ℂ → ℂ}, MemLp h p (volume : Measure ℂ) →
        (∀ ζ ∈ closedBall z₀ (2 * r), h ζ = 0) →
        ∀ z ∈ ball z₀ r, Integrable (fun ζ : ℂ ↦ h ζ / (z - ζ) ^ 2) ∧
          ‖∫ ζ : ℂ, h ζ / (z - ζ) ^ 2‖ ≤ (eLpNorm h p volume * K_norm).toReal := by
      intro h hh hh_zero z hz
      let k_z : ℂ → ℝ := ({ζ : ℂ | r ≤ ‖z - ζ‖}).indicator fun ζ ↦ ‖(z - ζ) ^ 2‖⁻¹
      obtain ⟨hk_mem, hk_eq⟩ := hkernel_memLp hr_pos z
      have hprod_mem : MemLp (fun ζ ↦ ‖h ζ‖ * k_z ζ) 1 (volume : Measure ℂ) :=
        MemLp.fun_mul hh.norm hk_mem (hpqr := hpq_triple)
      have hprod : Integrable (fun ζ ↦ ‖h ζ‖ * k_z ζ) := memLp_one_iff_integrable.mp hprod_mem
      have haesm : AEStronglyMeasurable (fun ζ : ℂ ↦ h ζ / (z - ζ) ^ 2) volume := by
        have hm : AEStronglyMeasurable (fun ζ : ℂ ↦ h ζ * ((z - ζ) ^ 2)⁻¹) volume :=
          hh.aestronglyMeasurable.mul
            (((continuous_const.sub continuous_id).pow 2).measurable.inv).aestronglyMeasurable
        exact hm.congr (ae_of_all _ fun ζ ↦ (div_eq_mul_inv _ _).symm)
      have hpt : ∀ ζ : ℂ, ‖h ζ / (z - ζ) ^ 2‖ ≤ ‖h ζ‖ * k_z ζ := fun ζ ↦ by
        by_cases hζr : r ≤ ‖z - ζ‖
        · have hm : ζ ∈ {w : ℂ | r ≤ ‖z - w‖} := hζr
          dsimp [k_z]
          rw [Set.indicator_of_mem hm, norm_div, div_eq_mul_inv]
        · push Not at hζr
          have hζ_cb : ζ ∈ closedBall z₀ (2 * r) := by
            rw [mem_closedBall, dist_eq_norm]
            have hz_lt : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
            have htri : ‖ζ - z₀‖ ≤ ‖z - z₀‖ + ‖z - ζ‖ := by
              calc ‖ζ - z₀‖ = ‖(z - z₀) - (z - ζ)‖ := by congr 1; ring
                _ ≤ ‖z - z₀‖ + ‖z - ζ‖ := norm_sub_le _ _
            linarith
          rw [hh_zero ζ hζ_cb, zero_div, norm_zero, zero_mul]
      refine ⟨Integrable.mono' hprod haesm (ae_of_all _ hpt), ?_⟩
      calc ‖∫ ζ : ℂ, h ζ / (z - ζ) ^ 2‖
          ≤ ∫ ζ : ℂ, ‖h ζ / (z - ζ) ^ 2‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ ζ : ℂ, ‖h ζ‖ * k_z ζ :=
            integral_mono (Integrable.mono' hprod haesm (ae_of_all _ hpt)).norm hprod hpt
        _ ≤ (eLpNorm h p volume * K_norm).toReal := by
            have hhold : eLpNorm (fun ζ ↦ ‖h ζ‖ • k_z ζ) 1 volume ≤
                eLpNorm (fun ζ ↦ ‖h ζ‖) p volume * eLpNorm k_z q volume :=
              eLpNorm_smul_le_mul_eLpNorm hh.norm.aestronglyMeasurable hk_mem.aestronglyMeasurable
                (hpqr := hpq_triple)
            have h1_eq : eLpNorm (fun ζ ↦ ‖h ζ‖ • k_z ζ) 1 volume =
                ∫⁻ ζ, ‖‖h ζ‖ * k_z ζ‖ₑ := by
              simpa only [smul_eq_mul] using
                (eLpNorm_one_eq_lintegral_eNorm hprod.aestronglyMeasurable)
            rw [eLpNorm_norm _ hh.aestronglyMeasurable, hk_eq, h1_eq] at hhold
            have hfin : eLpNorm h p volume * K_norm ≠ (∞ : ℝ≥0∞) :=
              (ENNReal.mul_lt_top hh.eLpNorm_lt_top hK_lt).ne
            have hnonneg_pt : ∀ ζ : ℂ, 0 ≤ ‖h ζ‖ * k_z ζ := fun ζ ↦
              mul_nonneg (norm_nonneg _) (Set.indicator_apply_nonneg fun _ ↦ by positivity)
            rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnonneg_pt)
              hprod.aestronglyMeasurable]
            refine ENNReal.toReal_mono hfin ((lintegral_mono fun ζ ↦ ?_).trans hhold)
            rw [Real.eNorm_eq_ofReal (hnonneg_pt ζ)]
    have hg_zero_2r : ∀ ζ ∈ closedBall z₀ (2 * r), g ζ = 0 := fun ζ hζ ↦
      hg_zero_ball ζ (closedBall_subset_closedBall (by linarith) hζ)
    -- Pointwise convergence of `pvSingularIntegral f` on `ball z₀ r`.
    have hconv_ball : ∀ z ∈ ball z₀ r,
        Tendsto (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2)
          (𝓝[>] (0 : ℝ))
          (𝓝 (pvSingularIntegral ϕ z + ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2)) := by
      intro z hz
      have hϕ_tend := tendsto_pvSingularIntegral_contDiff_hasCompactSupport hϕ_smooth hϕ_cpt z
      rw [← pvSingularIntegral_eq_of_contDiff_hasCompactSupport hϕ_smooth hϕ_cpt z] at hϕ_tend
      have hsum := hϕ_tend.add (tendsto_const_nhds (x := ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2))
      refine hsum.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
      have hm_set : MeasurableSet {ζ : ℂ | ε ≤ ‖z - ζ‖} :=
        (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
      have hg_tr : (∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, g ζ / (z - ζ) ^ 2) =
          ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2 := by
        rw [← integral_indicator hm_set]
        refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
        by_cases hζε : ε ≤ ‖z - ζ‖
        · exact Set.indicator_of_mem hζε _
        · push Not at hζε
          have hζ_cb : ζ ∈ closedBall z₀ (2 * r) := by
            rw [mem_closedBall, dist_eq_norm]
            have hz_lt : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
            have htri : ‖ζ - z₀‖ ≤ ‖z - z₀‖ + ‖z - ζ‖ := by
              calc ‖ζ - z₀‖ = ‖(z - z₀) - (z - ζ)‖ := by congr 1; ring
                _ ≤ ‖z - z₀‖ + ‖z - ζ‖ := norm_sub_le _ _
            linarith [hε.2]
          rw [Set.indicator_of_notMem (not_le.mpr hζε)]
          dsimp only
          rw [hg_zero_2r ζ hζ_cb, zero_div]
      rw [← hg_tr]
      have hint_ϕ_ε : IntegrableOn (fun ζ ↦ ϕ ζ / (z - ζ) ^ 2) {ζ : ℂ | ε ≤ ‖z - ζ‖} := by
        obtain ⟨R₁, hR₁⟩ := hϕ_cpt.isCompact.isBounded.subset_closedBall z
        let A₁ : Set ℂ := {ζ : ℂ | ε ≤ ‖z - ζ‖} ∩ closedBall z R₁
        have hA₁_cpt : IsCompact A₁ :=
          (isCompact_closedBall z R₁).inter_left
            (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
        have hcontA₁ : ContinuousOn (fun ζ ↦ ϕ ζ / (z - ζ) ^ 2) A₁ := by
          refine hϕ_smooth.continuous.continuousOn.div
            ((continuous_const.sub continuous_id).pow 2).continuousOn fun ζ hζ h0 ↦ ?_
          have hzζ : z - ζ = 0 := sq_eq_zero_iff.mp h0
          have hn0 : ‖z - ζ‖ = 0 := by rw [hzζ, norm_zero]
          have hle : ε ≤ ‖z - ζ‖ := hζ.1
          linarith [hε.1]
        have hintA₁ : Integrable (A₁.indicator fun ζ ↦ ϕ ζ / (z - ζ) ^ 2) :=
          (integrable_indicator_iff (hm_set.inter measurableSet_closedBall)).mpr
            (hcontA₁.integrableOn_compact hA₁_cpt)
        rw [← integrable_indicator_iff hm_set]
        refine hintA₁.congr (ae_of_all _ fun ζ ↦ ?_)
        by_cases hζA₁ : ζ ∈ A₁
        · rw [Set.indicator_of_mem hζA₁, Set.indicator_of_mem hζA₁.1]
        · rw [Set.indicator_of_notMem hζA₁]
          by_cases hζε : ζ ∈ {w : ℂ | ε ≤ ‖z - w‖}
          · rw [Set.indicator_of_mem hζε]
            have hnot : ζ ∉ Function.support ϕ := fun hs ↦
              hζA₁ ⟨hζε, hR₁ (subset_tsupport ϕ hs)⟩
            simp [Function.notMem_support.mp hnot]
          · rw [Set.indicator_of_notMem hζε]
      have hint_g_ε : IntegrableOn (fun ζ ↦ g ζ / (z - ζ) ^ 2) {ζ : ℂ | ε ≤ ‖z - ζ‖} :=
        (hfar_int_and_bound hg_mem hg_zero_2r z hz).1.integrableOn
      rw [← integral_add hint_ϕ_ε hint_g_ε]
      refine setIntegral_congr_fun hm_set fun ζ _ ↦ ?_
      dsimp [g]
      ring
    -- Smooth compactly supported approximation of `g` vanishing on `closedBall z₀ (2 * r)`.
    obtain ⟨η, hη_smooth, hη_range, hη_one, -, hη_tsupp⟩ :=
      (isCompact_closedBall z₀ (2 * r)).exists_contDiff_cutoff (U := ball z₀ (3 * r)) isOpen_ball
        (closedBall_subset_ball (by linarith))
    have h1_sub_η_bound : ∀ ζ : ℂ, ‖(1 - η ζ : ℝ)‖ ≤ 1 := fun ζ ↦ by
      obtain ⟨h0, h1⟩ := hη_range ⟨ζ, rfl⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      linarith
    have h1_sub_η_g : ∀ ζ : ℂ, (1 - (η ζ : ℂ)) * g ζ = g ζ := fun ζ ↦ by
      by_cases hζ : ζ ∈ ball z₀ (3 * r)
      · rw [hg_zero_ball ζ (ball_subset_closedBall hζ), mul_zero]
      · have hnot : ζ ∉ tsupport η := fun hs ↦ hζ (hη_tsupp hs)
        have h0 : η ζ = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [h0]
    have hg_ae_eq : ∀ᵐ z : ℂ ∂volume.restrict (ball z₀ r),
        calderonZygmundLp p hp hp_top (hg_mem.toLp g) z = ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2 := by
      have hex_seq : ∀ n : ℕ, ∃ u : ℂ → ℂ, HasCompactSupport u ∧ ContDiff ℝ ∞ u ∧
          (∀ ζ ∈ closedBall z₀ (2 * r), u ζ = 0) ∧
          eLpNorm (g - u) p volume ≤ ENNReal.ofReal ((n + 1 : ℝ)⁻¹) := by
        intro n
        obtain ⟨v, hv_cpt, hv_smooth, hv_le⟩ :=
          MemLp.exist_eLpNorm_sub_le hp_top (Fact.out : 1 ≤ p) hg_mem
            (by positivity : (0 : ℝ) < (n + 1 : ℝ)⁻¹)
        let u : ℂ → ℂ := fun ζ ↦ (1 - (η ζ : ℂ)) * v ζ
        have hu_cpt : HasCompactSupport u := by
          refine HasCompactSupport.of_support_subset_isCompact hv_cpt.isCompact fun ζ hζ ↦ ?_
          rw [Function.mem_support] at hζ
          have hvζ : v ζ ≠ 0 := fun h0 ↦ hζ (by simp [u, h0])
          exact subset_tsupport v hvζ
        have hu_smooth : ContDiff ℝ ∞ u :=
          (contDiff_const.sub (Complex.ofRealCLM.contDiff.comp hη_smooth)).mul hv_smooth
        have hu_zero : ∀ ζ ∈ closedBall z₀ (2 * r), u ζ = 0 := fun ζ hζ ↦ by
          have h1 : η ζ = 1 := interior_subset (hη_one hζ)
          simp [u, h1]
        have hdiff_le : eLpNorm (g - u) p volume ≤ eLpNorm (g - v) p volume := by
          have hgu_meas := (hg_mem.sub
            (hu_smooth.continuous.memLp_of_hasCompactSupport hu_cpt)).aestronglyMeasurable
          refine eLpNorm_mono_eNorm hgu_meas fun ζ ↦ ?_
          have hpt : g ζ - u ζ = ((1 - η ζ : ℝ) : ℂ) * (g ζ - v ζ) := by
            dsimp [u]
            calc g ζ - (1 - (η ζ : ℂ)) * v ζ
                = (1 - (η ζ : ℂ)) * g ζ - (1 - (η ζ : ℂ)) * v ζ := by rw [h1_sub_η_g ζ]
              _ = ((1 - η ζ : ℝ) : ℂ) * (g ζ - v ζ) := by push_cast; ring
          change ‖g ζ - u ζ‖ₑ ≤ ‖g ζ - v ζ‖ₑ
          rw [hpt, eNorm_mul]
          calc ‖((1 - η ζ : ℝ) : ℂ)‖ₑ * ‖g ζ - v ζ‖ₑ
              ≤ 1 * ‖g ζ - v ζ‖ₑ := by
                gcongr
                rw [← ofReal_norm, Complex.norm_real]
                simpa using ENNReal.ofReal_le_ofReal (h1_sub_η_bound ζ)
            _ = ‖g ζ - v ζ‖ₑ := one_mul _
        exact ⟨u, hu_cpt, hu_smooth, hu_zero, hdiff_le.trans hv_le⟩
      choose u hu_cpt hu_smooth hu_zero hu_dist using hex_seq
      have hu_mem : ∀ n : ℕ, MemLp (u n) p (volume : Measure ℂ) := fun n ↦
        (hu_smooth n).continuous.memLp_of_hasCompactSupport (hu_cpt n)
      have hu_pv : ∀ n : ℕ, ∀ z ∈ ball z₀ r,
          pvSingularIntegral (u n) z = ∫ ζ : ℂ, u n ζ / (z - ζ) ^ 2 := by
        intro n z hz
        have htend := tendsto_pvSingularIntegral_contDiff_hasCompactSupport
          (hu_smooth n) (hu_cpt n) z
        rw [← pvSingularIntegral_eq_of_contDiff_hasCompactSupport (hu_smooth n) (hu_cpt n) z]
          at htend
        have heq_ev : (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, u n ζ / (z - ζ) ^ 2) =ᶠ[𝓝[>] 0]
            fun _ ↦ ∫ ζ : ℂ, u n ζ / (z - ζ) ^ 2 := by
          filter_upwards [Ioo_mem_nhdsGT hr_pos] with ε hε
          have hm_set : MeasurableSet {ζ : ℂ | ε ≤ ‖z - ζ‖} :=
            (isClosed_le continuous_const (continuous_const.sub continuous_id).norm).measurableSet
          rw [← integral_indicator hm_set]
          refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
          by_cases hζε : ε ≤ ‖z - ζ‖
          · exact Set.indicator_of_mem hζε _
          · push Not at hζε
            have hζ_cb : ζ ∈ closedBall z₀ (2 * r) := by
              rw [mem_closedBall, dist_eq_norm]
              have hz_lt : ‖z - z₀‖ < r := by simpa [mem_ball, dist_eq_norm] using hz
              have htri : ‖ζ - z₀‖ ≤ ‖z - z₀‖ + ‖z - ζ‖ := by
                calc ‖ζ - z₀‖ = ‖(z - z₀) - (z - ζ)‖ := by congr 1; ring
                  _ ≤ ‖z - z₀‖ + ‖z - ζ‖ := norm_sub_le _ _
              linarith [hε.2]
            rw [Set.indicator_of_notMem (not_le.mpr hζε)]
            dsimp only
            rw [hu_zero n ζ hζ_cb, zero_div]
        exact tendsto_nhds_unique htend (tendsto_const_nhds.congr' heq_ev.symm)
      let T := calderonZygmundLp p hp hp_top
      let G_int : ℂ → ℂ := fun z ↦ ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2
      have hG_int_meas : AEStronglyMeasurable G_int (volume.restrict (ball z₀ r)) := by
        have hk_meas : AEStronglyMeasurable
            (fun q : ℂ × ℂ ↦ (hg_mem.aestronglyMeasurable.mk g q.2) * ((q.1 - q.2) ^ 2)⁻¹)
            ((volume.restrict (ball z₀ r)).prod volume) :=
          (hg_mem.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable
            measurable_snd).aestronglyMeasurable.mul
            (((continuous_fst.sub continuous_snd).pow 2).measurable.inv).aestronglyMeasurable
        have hmk := hk_meas.integral_prod_right'
        refine hmk.congr (ae_of_all _ fun z ↦ ?_)
        exact integral_congr_ae (hg_mem.aestronglyMeasurable.ae_eq_mk.mono fun ζ hζ ↦ by
          dsimp only [G_int]
          rw [hζ, div_eq_mul_inv])
      have hpointwise_lim : ∀ z ∈ ball z₀ r,
          Tendsto (fun n : ℕ ↦ pvSingularIntegral (u n) z) atTop (𝓝 (G_int z)) := by
        intro z hz
        simp_rw [hu_pv _ z hz]
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (g := fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * K_norm.toReal)
          (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
        · have hsub_int : (∫ ζ : ℂ, u n ζ / (z - ζ) ^ 2) - ∫ ζ : ℂ, g ζ / (z - ζ) ^ 2 =
              -∫ ζ : ℂ, (g - u n) ζ / (z - ζ) ^ 2 := by
            have hi_u := (hfar_int_and_bound (hu_mem n) (hu_zero n) z hz).1
            have hi_g := (hfar_int_and_bound hg_mem hg_zero_2r z hz).1
            rw [← integral_sub hi_u hi_g, ← integral_neg]
            refine integral_congr_ae (ae_of_all _ fun ζ ↦ ?_)
            simp only [Pi.sub_apply]
            ring
          rw [hsub_int, norm_neg]
          have hbnd := (hfar_int_and_bound (hg_mem.sub (hu_mem n))
            (fun ζ hζ ↦ by simp [hg_zero_2r ζ hζ, hu_zero n ζ hζ]) z hz).2
          refine hbnd.trans ?_
          have hfin : ENNReal.ofReal ((n + 1 : ℝ)⁻¹) * K_norm ≠ (∞ : ℝ≥0∞) :=
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_lt).ne
          exact (ENNReal.toReal_mono hfin (by gcongr; exact hu_dist n)).trans_eq
            (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)])
        · have hinv : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹ * K_norm.toReal) atTop
              (𝓝 (0 * K_norm.toReal)) :=
            (tendsto_inv_atTop_zero.comp
              (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).mul_const _
          simpa using hinv
      have hT_un_ae : ∀ n : ℕ, ∀ᵐ z : ℂ ∂volume.restrict (ball z₀ r),
          T ((hu_mem n).toLp (u n)) z = pvSingularIntegral (u n) z :=
        fun n ↦ ae_restrict_of_ae (calderonZygmundLp_coeFn_ae_eq_pvSingularIntegral hp hp_top
          (hu_smooth n) (hu_cpt n))
      have hlim_ae : ∀ᵐ z : ℂ ∂volume.restrict (ball z₀ r),
          Tendsto (fun n : ℕ ↦ T (hg_mem.toLp g) z - T ((hu_mem n).toLp (u n)) z)
            atTop (𝓝 (T (hg_mem.toLp g) z - G_int z)) := by
        filter_upwards [ae_all_iff.mpr hT_un_ae, ae_restrict_mem measurableSet_ball]
          with z hz_eq hz_mem
        have ht := (tendsto_const_nhds (x := T (hg_mem.toLp g) z)).sub (hpointwise_lim z hz_mem)
        exact ht.congr (fun n ↦ by rw [hz_eq n])
      let c_seq : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal ‖T‖ * ENNReal.ofReal ((n + 1 : ℝ)⁻¹)
      have hc_tend : Tendsto c_seq atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((n + 1 : ℝ)⁻¹)) atTop
            (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.tendsto_ofReal (tendsto_inv_atTop_zero.comp
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        rw [ENNReal.ofReal_zero] at h0
        have hm := ENNReal.Tendsto.const_mul h0
          (Or.inr (@ENNReal.ofReal_ne_top ‖T‖) : (0 : ℝ≥0∞) ≠ 0 ∨ ENNReal.ofReal ‖T‖ ≠ (∞ : ℝ≥0∞))
        rwa [mul_zero] at hm
      have heLp_le : ∀ n : ℕ,
          eLpNorm (fun z ↦ T (hg_mem.toLp g) z - T ((hu_mem n).toLp (u n)) z)
            p (volume.restrict (ball z₀ r)) ≤ c_seq n := by
        intro n
        refine (eLpNorm_restrict_le _ _ _ _).trans ?_
        have hsub_ae : (fun z ↦ T (hg_mem.toLp g) z - T ((hu_mem n).toLp (u n)) z) =ᵐ[volume]
            T (hg_mem.toLp g - (hu_mem n).toLp (u n)) := by
          rw [map_sub]
          exact (Lp.coeFn_sub _ _).symm
        rw [eLpNorm_congr_ae hsub_ae]
        have hnorm_T := T.le_opNorm (hg_mem.toLp g - (hu_mem n).toLp (u n))
        rw [Lp.norm_def, Lp.norm_def] at hnorm_T
        have hsub_in : ⇑(hg_mem.toLp g - (hu_mem n).toLp (u n)) =ᵐ[volume] g - u n := by
          filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) ((hu_mem n).toLp (u n)),
            hg_mem.coeFn_toLp, (hu_mem n).coeFn_toLp] with ζ h1 h2 h3
          rw [h1, Pi.sub_apply, Pi.sub_apply, h2, h3]
        rw [eLpNorm_congr_ae hsub_in] at hnorm_T
        have hfin_lhs :
            eLpNorm (T (hg_mem.toLp g - (hu_mem n).toLp (u n))) p volume ≠ (∞ : ℝ≥0∞) :=
          (Lp.memLp _).eLpNorm_ne_top
        rw [← ENNReal.ofReal_toReal hfin_lhs]
        refine (ENNReal.ofReal_le_ofReal hnorm_T).trans ?_
        rw [ENNReal.ofReal_mul (norm_nonneg T)]
        dsimp [c_seq]
        exact mul_le_mul_of_nonneg_left
          ((ENNReal.ofReal_toReal (hg_mem.sub (hu_mem n)).eLpNorm_ne_top).trans_le (hu_dist n))
          (by positivity)
      have hzero := TauCeti.ae_eq_zero_of_tendsto_of_eLpNorm_le (zero_lt_one.trans hp).ne'
        (fun n ↦ ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _)).restrict)
        ((Lp.aestronglyMeasurable _).restrict.sub hG_int_meas) hlim_ae heLp_le hc_tend
      filter_upwards [hzero] with z hz
      exact sub_eq_zero.mp hz
    refine ⟨r, hr_pos, hball_sub, fun z hz ↦ ⟨_, hconv_ball z hz⟩, ?_⟩
    have hf_split : hf.toLp f = hϕ_mem.toLp ϕ + hg_mem.toLp g := by
      apply Lp.ext
      filter_upwards [hf.coeFn_toLp, Lp.coeFn_add (hϕ_mem.toLp ϕ) (hg_mem.toLp g),
        hϕ_mem.coeFn_toLp, hg_mem.coeFn_toLp] with ζ h1 h2 h3 h4
      rw [h1, h2, Pi.add_apply, h3, h4]
      dsimp [g]
      ring
    have hT_add := Lp.coeFn_add (calderonZygmundLp p hp hp_top (hϕ_mem.toLp ϕ))
      (calderonZygmundLp p hp hp_top (hg_mem.toLp g))
    have hϕ_ae := ae_restrict_of_ae (s := ball z₀ r)
      (calderonZygmundLp_coeFn_ae_eq_pvSingularIntegral hp hp_top hϕ_smooth hϕ_cpt)
    filter_upwards [ae_restrict_of_ae hT_add, hϕ_ae, hg_ae_eq,
      ae_restrict_mem measurableSet_ball] with z hadd hϕ_z hg_z hz_ball
    rw [hf_split, map_add, hadd, Pi.add_apply, hϕ_z, hg_z, pvSingularIntegral_apply f z,
      (hconv_ball z hz_ball).limUnder_eq]
  -- Globalize from balls to `U` using Lindelöf countable subcover!
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · obtain ⟨r, hr, _, hconv_r, -⟩ := hlocal z hz
    exact hconv_r z (mem_ball_self hr)
  · choose rad hrad_pos hrad_sub _ hrad_ae using fun x : U ↦ hlocal x.1 x.2
    have hcov : U ⊆ ⋃ x : U, ball x.1 (rad x) := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hz⟩, mem_ball_self (hrad_pos ⟨z, hz⟩)⟩
    have hU_eq : U = ⋃ x : U, ball x.1 (rad x) :=
      Subset.antisymm hcov (iUnion_subset fun x ↦ hrad_sub x)
    obtain ⟨t, ht_cnt, ht_eq⟩ := eq_open_union_countable (fun x : U ↦ ball x.1 (rad x))
      (fun _ ↦ isOpen_ball)
    have hU_biUnion : U = ⋃ x ∈ t, ball x.1 (rad x) := hU_eq.trans ht_eq.symm
    rw [hU_biUnion]
    exact (ae_restrict_biUnion_iff (fun x : U ↦ ball x.1 (rad x)) ht_cnt _).mpr
      fun x _ ↦ hrad_ae x

/-- Calderón–Zygmund `L^p(ℂ)` inequality for the genuine principal-value singular integral
`pvSingularIntegral` on functions `f ∈ L^p(ℂ)` that are piecewise smooth off a Lebesgue-null closed
set (such as `χ_Ω w` for `w` smooth on an open neighborhood of `closure Ω` when
`volume (frontier Ω) = 0`). -/
theorem exists_pvSingularIntegral_eLpNorm_le_of_contDiffOn {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : ℂ → ℂ} {U : Set ℂ},
      MemLp f p (volume : Measure ℂ) → IsOpen U → volume Uᶜ = 0 → ContDiffOn ℝ ∞ f U →
      (∀ z ∈ U, ∃ w : ℂ,
        Tendsto (fun ε : ℝ ↦ ∫ ζ in {ζ : ℂ | ε ≤ ‖z - ζ‖}, f ζ / (z - ζ) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 w)) ∧
      MemLp (pvSingularIntegral f) p (volume : Measure ℂ) ∧
      eLpNorm (pvSingularIntegral f) p (volume : Measure ℂ) ≤
        ENNReal.ofReal C * eLpNorm f p (volume : Measure ℂ) := by
  obtain ⟨C, hCpos, hC⟩ := exists_norm_calderonZygmundLp_le hp hp_top
  refine ⟨C, hCpos, fun {f U} hf hU hU_compl hsmooth ↦ ?_⟩
  obtain ⟨hconv, hae_U⟩ := calderonZygmundLp_ae_eq_pvSingularIntegral_on_isOpen hp hp_top
    hf hU hsmooth
  have hae_global :
      ⇑(calderonZygmundLp p hp hp_top (hf.toLp f)) =ᵐ[volume] pvSingularIntegral f := by
    rw [EventuallyEq, ae_iff]
    let E_bad : Set ℂ :=
      {z : ℂ | calderonZygmundLp p hp hp_top (hf.toLp f) z ≠ pvSingularIntegral f z}
    have hsub : E_bad ⊆ (E_bad ∩ U) ∪ Uᶜ := fun z hz ↦ by
      by_cases hzU : z ∈ U
      · exact Or.inl ⟨hz, hzU⟩
      · exact Or.inr hzU
    have hnull_U : volume (E_bad ∩ U) = 0 := by
      rw [← Measure.restrict_apply' hU.measurableSet]
      exact ae_iff.mp hae_U
    exact measure_mono_null hsub (measure_union_null hnull_U hU_compl)
  have hmem_pv : MemLp (pvSingularIntegral f) p (volume : Measure ℂ) :=
    (Lp.memLp _).ae_eq hae_global
  refine ⟨hconv, hmem_pv, ?_⟩
  rw [← eLpNorm_congr_ae hae_global]
  have hnorm := hC (hf.toLp f)
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp] at hnorm
  have hfin_lhs : eLpNorm (calderonZygmundLp p hp hp_top (hf.toLp f)) p volume ≠ (∞ : ℝ≥0∞) :=
    (Lp.memLp _).eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin_lhs]
  refine (ENNReal.ofReal_le_ofReal hnorm).trans ?_
  rw [ENNReal.ofReal_mul hCpos.le, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

end Papers.arxiv_2303_17501
