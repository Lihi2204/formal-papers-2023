module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiang Li, Zunwei Fu, Zhongci Hang, "Sharp
   constants for a class of linear integral operators on higher-dimensional product spaces",
   arXiv:2305.09461, https://arxiv.org/abs/2305.09461. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2305_09461.LocallyCompactHaar
public import TauCeti.Analysis.Convolution.Young
public import TauCeti.MeasureTheory.Integral.RieszThorin

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Riesz–Thorin interpolation and sharp convolution norms

This module formalizes the Riesz–Thorin interpolation theorem, symmetric `(1, 1)`–`(∞, ∞)`
interpolation, Schur's test, and the sharp `L^p → L^p` operator norms of additive convolution on
`ℝⁿ` and multiplicative convolution on `(0, ∞)^n` from Section 2 of Li–Fu–Hang (*Sharp constants
for a class of linear integral operators on higher-dimensional product spaces*, `arXiv:2305.09461`).

## Main declarations

* `rieszThorin_simpleFunc`, `rieszThorin_simpleFunc_of_ne_top`: complex Riesz–Thorin interpolation
  on simple functions (`lem:8`, eq. `(main_7)`).
* `rieszThorin_exists_unique_clm`: unique bounded linear extension to `Lp ℂ p μ →L[ℂ] Lp ℂ q ν`
  for `p < ∞`.
* `rieszThorin_positive_real`, `rieszThorin_real_two`: real-scalar Riesz–Thorin interpolation via
  complexification (with sharp constant `1` for positive operators and factor `2` in general).
* `interpolation_one_infty_complex`, `interpolation_one_infty_positive_real`,
  `schur_test_nnreal_kernel`, and `schur_test_eLpNorm_le`: symmetric `(1, 1)`–`(∞, ∞)`
  interpolation (`lem:main_13`) and Schur's test for nonnegative measurable kernels.
* `addConvOp`, `eLpNorm_addConvOp_le`, `addConvOp_sharp_norm`, `addConvOp_sharp_norm_nonneg`:
  additive convolution on `ℝⁿ` (`Fin n → ℝ`) and its sharp `L^p → L^p` norm `‖K‖_{L^1}` (`lem:9`).
* `piExpMulEquiv`, `measurePreserving_piExpMulEquiv`, `mulConvOp`, `eLpNorm_mulConvOp_le`,
  `mulConvOp_sharp_norm`, `mulConvOp_sharp_norm_nonneg`: multiplicative convolution on
  `(0, ∞)^n` (`Fin n → PosReal`) with respect to `multHaarPi n` and its sharp `L^p → L^p` norm
  `‖H‖_{L^1}` (`cor:main_19`).
-/

@[expose] public section

open Filter Function MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped Convolution ENNReal NNReal Topology

namespace Papers.arxiv_2305_09461

section RieszThorinInterpolation

/-- **Complex Riesz–Thorin interpolation on simple functions**: if `T` maps simple functions on
`(α, μ)` to almost-everywhere equivalence classes on a `σ`-finite measure space `(β, ν)` with
`L^{p₀} → L^{q₀}` bound `M₀` and `L^{p₁} → L^{q₁}` bound `M₁` (`1 ≤ q₀, q₁ ≤ ∞`), then for
`0 < θ < 1` and intermediate exponents `1 / p = (1 - θ) / p₀ + θ / p₁`,
`1 / q = (1 - θ) / q₀ + θ / q₁`, `T` satisfies `‖T f‖_q ≤ M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`. -/
theorem rieszThorin_simpleFunc {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℂ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm hq₀ hq₁ hθ hp hq h₀ h₁ f

/-- **Complex Riesz–Thorin interpolation on simple functions** for a finite intermediate target
exponent `q < ∞`, without assuming `σ`-finiteness of `ν`. -/
theorem rieszThorin_simpleFunc_of_ne_top {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hqtop : q ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℂ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ :=
  TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top hq₀ hq₁ hθ hp hq hqtop h₀ h₁ f

/-- Convex interpolation of reciprocals between exponents `≥ 1` produces an exponent `≥ 1`. -/
theorem one_le_of_inv_eq_convex {r₀ r₁ r : ℝ≥0∞} (hr₀ : 1 ≤ r₀) (hr₁ : 1 ≤ r₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hr : r⁻¹ = ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹) :
    1 ≤ r := by
  rw [← ENNReal.inv_le_one, hr]
  calc ENNReal.ofReal (1 - θ) * r₀⁻¹ + ENNReal.ofReal θ * r₁⁻¹
      ≤ ENNReal.ofReal (1 - θ) * 1 + ENNReal.ofReal θ * 1 := by
        gcongr
        · exact ENNReal.inv_le_one.mpr hr₀
        · exact ENNReal.inv_le_one.mpr hr₁
    _ = ENNReal.ofReal ((1 - θ) + θ) := by
        simp [← ENNReal.ofReal_add (sub_nonneg.mpr hθ.2.le) hθ.1.le]
    _ = 1 := by simp

attribute [local instance] Lp.simpleFunc.module
  Lp.simpleFunc.normedSpace in
/-- **Unique bounded linear extension in Riesz–Thorin interpolation**: when `p < ∞`
(`hp_top : p ≠ ∞`) and `1 ≤ p₀, p₁, q₀, q₁ ≤ ∞`, by density of simple functions in `Lp ℂ p μ`,
`T` extends uniquely to a continuous linear operator `Tbar : Lp ℂ p μ →L[ℂ] Lp ℂ q ν` agreeing with
`T` on simple functions and satisfying `‖Tbar‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem rieszThorin_exists_unique_clm {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hp₀ : 1 ≤ p₀) (hp₁ : 1 ≤ p₁) (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    (hp_top : p ≠ ∞) {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ) :
    have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq_convex hp₀ hp₁ hθ hp⟩
    have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq_convex hq₀ hq₁ hθ hq⟩
    ∃! Tbar : Lp ℂ p μ →L[ℂ] Lp ℂ q ν,
      (∀ (f : SimpleFunc α ℂ) (hf : MemLp f p μ), (Tbar (hf.toLp f) : β →ₘ[ν] ℂ) = T f) ∧
        ‖Tbar‖ ≤ (M₀ ^ (1 - θ) * M₁ ^ θ : ℝ) := by
  have : Fact (1 ≤ p) := ⟨one_le_of_inv_eq_convex hp₀ hp₁ hθ hp⟩
  have : Fact (1 ≤ q) := ⟨one_le_of_inv_eq_convex hq₀ hq₁ hθ hq⟩
  set C : ℝ≥0 := M₀ ^ (1 - θ) * M₁ ^ θ
  have hT_memLp : ∀ (f : SimpleFunc α ℂ), MemLp f p μ → MemLp (T f) q ν := fun f hf =>
    lt_top_iff_ne_top.mpr
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hf.eLpNorm_lt_top.ne)
        (rieszThorin_simpleFunc hq₀ hq₁ hθ hp hq h₀ h₁ f))
  have hT_congr : ∀ (f₁ f₂ : SimpleFunc α ℂ),
      AEEqFun.mk f₁ (f₁.aestronglyMeasurable (μ := μ)) =
        AEEqFun.mk f₂ (f₂.aestronglyMeasurable (μ := μ)) →
      T f₁ = T f₂ := by
    intro f₁ f₂ h12
    have hae : (f₁ - f₂ : SimpleFunc α ℂ) =ᵐ[μ] 0 := by
      have hae' : (f₁ : α → ℂ) =ᵐ[μ] f₂ := AEEqFun.mk_eq_mk.mp h12
      filter_upwards [hae'] with x hx
      simp [hx]
    have hp0_zero : eLpNorm ((f₁ - f₂ : SimpleFunc α ℂ) : α → ℂ) p₀ μ = 0 := by
      rw [eLpNorm_congr_ae hae, eLpNorm_zero]
    have hq0_zero : eLpNorm (T (f₁ - f₂)) q₀ ν = 0 := by
      refine le_antisymm ?_ bot_le
      calc eLpNorm (T (f₁ - f₂)) q₀ ν
          ≤ M₀ * eLpNorm (f₁ - f₂) p₀ μ := h₀ (f₁ - f₂)
        _ = 0 := by
            have h0' : eLpNorm (⇑f₁ - ⇑f₂) p₀ μ = 0 := by
              simpa [FunLike.coe_sub] using hp0_zero
            simp [h0']
    have hsub : T (f₁ - f₂) = 0 := by
      ext1
      exact ((eLpNorm_eq_zero_iff (zero_lt_one.trans_le hq₀).ne').mp hq0_zero).trans
        (AEEqFun.coeFn_zero (α := β) (β := ℂ) (μ := ν)).symm
    rw [map_sub, sub_eq_zero] at hsub
    exact hsub
  let T₀ : Lp.simpleFunc ℂ p μ →ₗ[ℂ] Lp ℂ q ν :=
    { toFun := fun s =>
        (hT_memLp (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)).toLp
          (T (Lp.simpleFunc.toSimpleFunc s))
      map_add' := fun s₁ s₂ => by
        apply Lp.ext_iff.mpr
        have hs :
            AEEqFun.mk (Lp.simpleFunc.toSimpleFunc (s₁ + s₂))
              ((Lp.simpleFunc.toSimpleFunc (s₁ + s₂)).aestronglyMeasurable (μ := μ)) =
            AEEqFun.mk (Lp.simpleFunc.toSimpleFunc s₁ + Lp.simpleFunc.toSimpleFunc s₂ :
              SimpleFunc α ℂ)
              ((Lp.simpleFunc.toSimpleFunc s₁ + Lp.simpleFunc.toSimpleFunc s₂ :
                SimpleFunc α ℂ).aestronglyMeasurable (μ := μ)) :=
          AEEqFun.mk_eq_mk.mpr (Lp.simpleFunc.add_toSimpleFunc s₁ s₂)
        have h_eq := (hT_congr _ _ hs).trans (map_add T _ _)
        filter_upwards [MemLp.coeFn_toLp (hT_memLp _ (Lp.simpleFunc.memLp (s₁ + s₂))),
          AEEqFun.ext_iff.mp h_eq,
          AEEqFun.coeFn_add (T (Lp.simpleFunc.toSimpleFunc s₁))
            (T (Lp.simpleFunc.toSimpleFunc s₂)),
          Lp.coeFn_add
            ((hT_memLp (Lp.simpleFunc.toSimpleFunc s₁) (Lp.simpleFunc.memLp s₁)).toLp
              (T (Lp.simpleFunc.toSimpleFunc s₁)))
            ((hT_memLp (Lp.simpleFunc.toSimpleFunc s₂) (Lp.simpleFunc.memLp s₂)).toLp
              (T (Lp.simpleFunc.toSimpleFunc s₂))),
          MemLp.coeFn_toLp (hT_memLp _ (Lp.simpleFunc.memLp s₁)),
          MemLp.coeFn_toLp (hT_memLp _ (Lp.simpleFunc.memLp s₂))] with y h1 h2 h3 h4 h5 h6
        rw [h1, h2, h3, Pi.add_apply, ← h5, ← h6]
        exact h4.symm
      map_smul' := fun c s => by
        apply Lp.ext_iff.mpr
        have hs :
            AEEqFun.mk (Lp.simpleFunc.toSimpleFunc (c • s))
              ((Lp.simpleFunc.toSimpleFunc (c • s)).aestronglyMeasurable (μ := μ)) =
            AEEqFun.mk (c • Lp.simpleFunc.toSimpleFunc s : SimpleFunc α ℂ)
              ((c • Lp.simpleFunc.toSimpleFunc s : SimpleFunc α ℂ).aestronglyMeasurable
                (μ := μ)) :=
          AEEqFun.mk_eq_mk.mpr (Lp.simpleFunc.smul_toSimpleFunc c s)
        have h_eq := (hT_congr _ _ hs).trans (map_smul T c _)
        filter_upwards [MemLp.coeFn_toLp (hT_memLp _ (Lp.simpleFunc.memLp (c • s))),
          AEEqFun.ext_iff.mp h_eq,
          AEEqFun.coeFn_smul c (T (Lp.simpleFunc.toSimpleFunc s)),
          Lp.coeFn_smul c
            ((hT_memLp (Lp.simpleFunc.toSimpleFunc s) (Lp.simpleFunc.memLp s)).toLp
              (T (Lp.simpleFunc.toSimpleFunc s))),
          MemLp.coeFn_toLp (hT_memLp _ (Lp.simpleFunc.memLp s))] with y h1 h2 h3 h4 h5
        simp [h1, h2, h3, h4, h5] }
  let emb : Lp.simpleFunc ℂ p μ →ₗ[ℂ] Lp ℂ p μ :=
    (Lp.simpleFunc.coeToLp (𝕜 := ℂ) (E := ℂ) (p := p) (μ := μ)).toLinearMap
  have hdense : DenseRange emb := Lp.simpleFunc.denseRange hp_top
  have hbound : ∀ s : Lp.simpleFunc ℂ p μ, ‖T₀ s‖ ≤ (C : ℝ) * ‖emb s‖ := by
    intro s
    let fs := Lp.simpleFunc.toSimpleFunc s
    have hnorm_lhs : ‖T₀ s‖ = (eLpNorm (T fs) q ν).toReal := by
      dsimp [T₀, fs]
      rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
    have hnorm_rhs : ‖emb s‖ = (eLpNorm fs p μ).toReal := Lp.simpleFunc.norm_toSimpleFunc s
    rw [hnorm_lhs, hnorm_rhs, ← ENNReal.coe_toReal, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono ?_ (rieszThorin_simpleFunc hq₀ hq₁ hθ hp hq h₀ h₁ fs)
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.simpleFunc.memLp s).eLpNorm_lt_top.ne
  let Tbar : Lp ℂ p μ →L[ℂ] Lp ℂ q ν := T₀.extendOfNorm emb
  have hTbar_simple : ∀ (f : SimpleFunc α ℂ) (hf : MemLp f p μ),
      (Tbar (hf.toLp f) : β →ₘ[ν] ℂ) = T f := by
    intro f hf
    have heq_emb : emb (SimpleFunc.toLp f hf) = hf.toLp f := rfl
    rw [← heq_emb, LinearMap.extendOfNorm_eq hdense ⟨(C : ℝ), hbound⟩]
    apply AEEqFun.ext_iff.mpr
    dsimp [T₀]
    refine (MemLp.coeFn_toLp _).trans ?_
    exact AEEqFun.ext_iff.mp
      (hT_congr _ _ (AEEqFun.mk_eq_mk.mpr (Lp.simpleFunc.toSimpleFunc_toLp f hf)))
  refine ⟨Tbar, ⟨hTbar_simple, LinearMap.opNorm_extendOfNorm_le hdense C.2 hbound⟩, ?_⟩
  rintro S ⟨hS_simple, _⟩
  symm
  refine LinearMap.extendOfNorm_unique hdense (C : ℝ) hbound S ?_
  ext1 s
  have hs_eq : emb s = (Lp.simpleFunc.memLp s).toLp (Lp.simpleFunc.toSimpleFunc s) := by
    rw [← Lp.simpleFunc.toLp_eq_toLp, Lp.simpleFunc.toLp_toSimpleFunc]
    rfl
  apply Lp.ext_iff.mpr
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hs_eq, hS_simple]
  dsimp [T₀]
  exact (MemLp.coeFn_toLp _).symm

private noncomputable def ofRealAEEqFun {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}
    (u : β →ₘ[ν] ℝ) : β →ₘ[ν] ℂ :=
  AEEqFun.mk (fun y => (u y : ℂ))
    (Complex.continuous_ofReal.comp_aestronglyMeasurable u.aestronglyMeasurable)

private theorem ofRealAEEqFun_coeFn {β : Type*} {mβ : MeasurableSpace β} {ν : Measure β}
    (u : β →ₘ[ν] ℝ) :
    ∀ᵐ y ∂ν, (ofRealAEEqFun u : β → ℂ) y = (u y : ℂ) :=
  AEEqFun.coeFn_mk _ _

private noncomputable def complexifySimpleOp {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {ν : Measure β}
    (T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)) :
    SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) where
  toFun f :=
    ofRealAEEqFun (T (f.map Complex.re)) +
      Complex.I • ofRealAEEqFun (T (f.map Complex.im))
  map_add' f g := by
    have hre : (f + g).map Complex.re = f.map Complex.re + g.map Complex.re := by
      ext x; exact Complex.add_re (f x) (g x)
    have him : (f + g).map Complex.im = f.map Complex.im + g.map Complex.im := by
      ext x; exact Complex.add_im (f x) (g x)
    rw [hre, him, map_add T, map_add T]
    ext1
    filter_upwards [ofRealAEEqFun_coeFn (T (f.map Complex.re) + T (g.map Complex.re)),
      ofRealAEEqFun_coeFn (T (f.map Complex.im) + T (g.map Complex.im)),
      ofRealAEEqFun_coeFn (T (f.map Complex.re)),
      ofRealAEEqFun_coeFn (T (g.map Complex.re)),
      ofRealAEEqFun_coeFn (T (f.map Complex.im)),
      ofRealAEEqFun_coeFn (T (g.map Complex.im)),
      AEEqFun.coeFn_add (T (f.map Complex.re)) (T (g.map Complex.re)),
      AEEqFun.coeFn_add (T (f.map Complex.im)) (T (g.map Complex.im)),
      AEEqFun.coeFn_add (ofRealAEEqFun (T (f.map Complex.re) + T (g.map Complex.re)))
        (Complex.I • ofRealAEEqFun (T (f.map Complex.im) + T (g.map Complex.im))),
      AEEqFun.coeFn_add (ofRealAEEqFun (T (f.map Complex.re)) +
        Complex.I • ofRealAEEqFun (T (f.map Complex.im)))
        (ofRealAEEqFun (T (g.map Complex.re)) +
        Complex.I • ofRealAEEqFun (T (g.map Complex.im))),
      AEEqFun.coeFn_add (ofRealAEEqFun (T (f.map Complex.re)))
        (Complex.I • ofRealAEEqFun (T (f.map Complex.im))),
      AEEqFun.coeFn_add (ofRealAEEqFun (T (g.map Complex.re)))
        (Complex.I • ofRealAEEqFun (T (g.map Complex.im))),
      AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (T (f.map Complex.im) + T (g.map Complex.im))),
      AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (T (f.map Complex.im))),
      AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (T (g.map Complex.im)))] with
      y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [h9, h10, h11, h12, h13, h14, h15, h1, h2, h3, h4, h5, h6, h7, h8,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add]
    ring
  map_smul' c f := by
    have hre : (c • f).map Complex.re =
        c.re • f.map Complex.re - c.im • f.map Complex.im := by
      ext x; exact Complex.mul_re c (f x)
    have him : (c • f).map Complex.im =
        c.re • f.map Complex.im + c.im • f.map Complex.re := by
      ext x; exact Complex.mul_im c (f x)
    rw [hre, him, map_sub T, map_add T, map_smul T, map_smul T, map_smul T, map_smul T]
    ext1
    filter_upwards [
      ofRealAEEqFun_coeFn (c.re • T (f.map Complex.re) - c.im • T (f.map Complex.im)),
      ofRealAEEqFun_coeFn (c.re • T (f.map Complex.im) + c.im • T (f.map Complex.re)),
      ofRealAEEqFun_coeFn (T (f.map Complex.re)),
      ofRealAEEqFun_coeFn (T (f.map Complex.im)),
      AEEqFun.coeFn_sub (c.re • T (f.map Complex.re)) (c.im • T (f.map Complex.im)),
      AEEqFun.coeFn_add (c.re • T (f.map Complex.im)) (c.im • T (f.map Complex.re)),
      AEEqFun.coeFn_smul c.re (T (f.map Complex.re)),
      AEEqFun.coeFn_smul c.im (T (f.map Complex.im)),
      AEEqFun.coeFn_smul c.re (T (f.map Complex.im)),
      AEEqFun.coeFn_smul c.im (T (f.map Complex.re)),
      AEEqFun.coeFn_add (ofRealAEEqFun (c.re • T (f.map Complex.re) -
        c.im • T (f.map Complex.im)))
        (Complex.I • ofRealAEEqFun (c.re • T (f.map Complex.im) +
        c.im • T (f.map Complex.re))),
      AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (c.re • T (f.map Complex.im) +
        c.im • T (f.map Complex.re))),
      AEEqFun.coeFn_smul c (ofRealAEEqFun (T (f.map Complex.re)) +
        Complex.I • ofRealAEEqFun (T (f.map Complex.im))),
      AEEqFun.coeFn_add (ofRealAEEqFun (T (f.map Complex.re)))
        (Complex.I • ofRealAEEqFun (T (f.map Complex.im))),
      AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (T (f.map Complex.im)))] with
      y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    simp only [RingHom.id_apply, h11, h12, h13, h14, h15, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    apply Complex.ext <;> simp

private theorem complexifySimpleOp_ae_eq {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {ν : Measure β}
    (T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)) (f : SimpleFunc α ℂ) :
    ∀ᵐ y ∂ν, (complexifySimpleOp T f : β → ℂ) y =
      (T (f.map Complex.re) y : ℂ) + Complex.I * (T (f.map Complex.im) y : ℂ) := by
  dsimp [complexifySimpleOp]
  filter_upwards [AEEqFun.coeFn_add
      (ofRealAEEqFun (T (f.map Complex.re)))
      (Complex.I • ofRealAEEqFun (T (f.map Complex.im))),
    AEEqFun.coeFn_smul Complex.I (ofRealAEEqFun (T (f.map Complex.im))),
    ofRealAEEqFun_coeFn (T (f.map Complex.re)),
    ofRealAEEqFun_coeFn (T (f.map Complex.im))] with y h1 h2 h3 h4
  simp [h1, h2, h3, h4]

private theorem complexifySimpleOp_ofReal_eLpNorm {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {ν : Measure β}
    (T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)) (g : SimpleFunc α ℝ) (r : ℝ≥0∞) :
    eLpNorm (complexifySimpleOp T (g.map Complex.ofReal)) r ν = eLpNorm (T g) r ν := by
  have hre : (g.map Complex.ofReal).map Complex.re = g := by
    ext x; simp
  have him : (g.map Complex.ofReal).map Complex.im = 0 := by
    ext x; simp
  refine eLpNorm_congr_norm_ae (complexifySimpleOp T (g.map Complex.ofReal)).aestronglyMeasurable
    (T g).aestronglyMeasurable ?_
  filter_upwards [complexifySimpleOp_ae_eq T (g.map Complex.ofReal),
    AEEqFun.coeFn_zero (α := β) (β := ℝ) (μ := ν)] with y hy hzero
  simp [hy, hre, him, hzero]

private theorem complex_norm_le_of_forall_rat_trig {z : ℂ} {R : ℝ}
    (hR : ∀ q : ℚ, z.re * Real.cos q + z.im * Real.sin q ≤ R) :
    ‖z‖ ≤ R := by
  by_cases hz : z = 0
  · subst hz
    have h0 := hR 0
    simpa using h0
  · set φ : ℝ := Complex.arg z
    have htrig : ∀ t : ℝ, z.re * Real.cos t + z.im * Real.sin t = ‖z‖ * Real.cos (t - φ) := by
      intro t
      have hre : z.re = ‖z‖ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
      have him : z.im = ‖z‖ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
      rw [hre, him, Real.cos_sub]
      ring
    have hmem : φ ∈ closure (Set.range (Rat.cast : ℚ → ℝ)) := by
      simp [Rat.denseRange_cast.closure_range]
    obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hmem
    choose q hq using hu_mem
    have hlim : Tendsto (fun k : ℕ => z.re * Real.cos (q k) + z.im * Real.sin (q k))
        atTop (𝓝 ‖z‖) := by
      have hcont : Continuous (fun t : ℝ => ‖z‖ * Real.cos (t - φ)) := by fun_prop
      have hlim' : Tendsto ((fun t : ℝ => ‖z‖ * Real.cos (t - φ)) ∘ u) atTop
          (𝓝 (‖z‖ * Real.cos (φ - φ))) := (hcont.tendsto φ).comp hu_lim
      rw [sub_self, Real.cos_zero, mul_one] at hlim'
      refine hlim'.congr fun k => ?_
      dsimp only [Function.comp_apply]
      rw [hq k, htrig]
    exact le_of_tendsto' hlim fun k => hR (q k)

/-- **Positive real-scalar Riesz–Thorin interpolation**: if `T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)`
is a positive linear operator (`0 ≤ᵐ[μ] f → 0 ≤ᵐ[ν] T f`), its complexification satisfies
`‖T_ℂ f‖ ≤ T(|f|)` almost everywhere, yielding real Riesz–Thorin interpolation with the exact
constant `M₀ ^ (1 - θ) * M₁ ^ θ` (without a factor of `2`). -/
theorem rieszThorin_positive_real {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)}
    (hpos : ∀ f : SimpleFunc α ℝ, 0 ≤ᵐ[μ] f → 0 ≤ᵐ[ν] T f)
    {p₀ p₁ p q₀ q₁ q : ℝ≥0∞} (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℝ) :
    eLpNorm (T f) q ν ≤ ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hmono : ∀ g₁ g₂ : SimpleFunc α ℝ, g₁ ≤ᵐ[μ] g₂ → T g₁ ≤ᵐ[ν] T g₂ := by
    intro g₁ g₂ hg
    have hdiff : 0 ≤ᵐ[μ] (g₂ - g₁ : SimpleFunc α ℝ) := hg.mono fun x hx => sub_nonneg.mpr hx
    have hTdiff := hpos (g₂ - g₁) hdiff
    filter_upwards [hTdiff, AEEqFun.coeFn_sub (T g₂) (T g₁)] with y hy hsub
    have hmap : T (g₂ - g₁) y = (T g₂ - T g₁) y := by rw [map_sub]
    rw [hmap, hsub, Pi.sub_apply] at hy
    exact sub_nonneg.mp hy
  have hbound_complex : ∀ (r p_r : ℝ≥0∞) (M : ℝ≥0),
      (∀ g, eLpNorm (T g) r ν ≤ M * eLpNorm g p_r μ) →
      ∀ g : SimpleFunc α ℂ, eLpNorm (complexifySimpleOp T g) r ν ≤ M * eLpNorm g p_r μ := by
    intro r p_r M hM g
    let u : SimpleFunc α ℝ := g.map Complex.re
    let v : SimpleFunc α ℝ := g.map Complex.im
    let abs_g : SimpleFunc α ℝ := g.map norm
    have hq_le : ∀ q : ℚ, ∀ᵐ y ∂ν,
        (T u y) * Real.cos q + (T v y) * Real.sin q ≤ T abs_g y := by
      intro q
      let gq : SimpleFunc α ℝ := Real.cos q • u + Real.sin q • v
      have hgq_le : gq ≤ᵐ[μ] abs_g := by
        refine ae_of_all _ fun x => ?_
        have hcs : ((g x).re * Real.cos q + (g x).im * Real.sin q) ^ 2 ≤ ‖g x‖ ^ 2 := by
          have hid : ((g x).re * Real.cos q + (g x).im * Real.sin q) ^ 2 +
              ((g x).re * Real.sin q - (g x).im * Real.cos q) ^ 2 =
              ((g x).re * (g x).re + (g x).im * (g x).im) *
                (Real.cos q ^ 2 + Real.sin q ^ 2) := by ring
          rw [Real.cos_sq_add_sin_sq, mul_one, ← Complex.normSq_apply,
            Complex.normSq_eq_norm_sq] at hid
          nlinarith [sq_nonneg ((g x).re * Real.sin q - (g x).im * Real.cos q)]
        have habs : |(g x).re * Real.cos q + (g x).im * Real.sin q| ≤ ‖g x‖ :=
          abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (norm_nonneg _))
        have hle := (le_abs_self _).trans habs
        simpa [gq, u, v, abs_g, mul_comm] using hle
      filter_upwards [hmono gq abs_g hgq_le,
        AEEqFun.coeFn_add (Real.cos q • T u) (Real.sin q • T v),
        AEEqFun.coeFn_smul (Real.cos q) (T u),
        AEEqFun.coeFn_smul (Real.sin q) (T v)] with y hy hadd hsm1 hsm2
      have hTlin : T gq y = (Real.cos q • T u + Real.sin q • T v) y := by
        simp [gq, map_add, map_smul]
      rw [hTlin, hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, mul_comm (Real.cos q), mul_comm (Real.sin q)] at hy
      exact hy
    have h_all_q : ∀ᵐ y ∂ν, ∀ q : ℚ,
        (T u y) * Real.cos q + (T v y) * Real.sin q ≤ T abs_g y :=
      ae_all_iff.mpr hq_le
    have habs_nonneg : 0 ≤ᵐ[ν] T abs_g := hpos abs_g (ae_of_all _ fun x => norm_nonneg (g x))
    have hpoint : ∀ᵐ y ∂ν, ‖(complexifySimpleOp T g : β → ℂ) y‖ ≤ ‖T abs_g y‖ := by
      filter_upwards [complexifySimpleOp_ae_eq T g, h_all_q, habs_nonneg] with y hy hq _
      have hz_re : ((complexifySimpleOp T g : β → ℂ) y).re = T u y := by simp [hy, u]
      have hz_im : ((complexifySimpleOp T g : β → ℂ) y).im = T v y := by simp [hy, v]
      have hle_R : ‖(complexifySimpleOp T g : β → ℂ) y‖ ≤ T abs_g y :=
        complex_norm_le_of_forall_rat_trig fun q => by simpa [hz_re, hz_im] using hq q
      exact hle_R.trans (Real.le_norm_self _)
    have heLp_abs : eLpNorm (abs_g : α → ℝ) p_r μ = eLpNorm (g : α → ℂ) p_r μ :=
      eLpNorm_congr_norm_ae abs_g.aestronglyMeasurable g.aestronglyMeasurable
        (ae_of_all _ fun x => by simp [abs_g])
    calc eLpNorm (complexifySimpleOp T g) r ν
        ≤ eLpNorm (T abs_g) r ν :=
          eLpNorm_mono_ae (complexifySimpleOp T g).aestronglyMeasurable hpoint
      _ ≤ M * eLpNorm abs_g p_r μ := hM abs_g
      _ = M * eLpNorm g p_r μ := by rw [heLp_abs]
  have hmain := rieszThorin_simpleFunc hq₀ hq₁ hθ hp hq
    (hbound_complex q₀ p₀ M₀ h₀) (hbound_complex q₁ p₁ M₁ h₁) (f.map Complex.ofReal)
  rw [complexifySimpleOp_ofReal_eLpNorm] at hmain
  have hf_norm : eLpNorm (f.map Complex.ofReal) p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae (f.map Complex.ofReal).aestronglyMeasurable f.aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  rwa [hf_norm] at hmain

/-- **Real-scalar Riesz–Thorin interpolation** (without positivity): for any `ℝ`-linear operator
`T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)`, complexification yields
`‖T f‖_q ≤ 2 * M₀ ^ (1 - θ) M₁ ^ θ ‖f‖_p`. -/
theorem rieszThorin_real_two {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)} {p₀ p₁ p q₀ q₁ q : ℝ≥0∞}
    (hq₀ : 1 ≤ q₀) (hq₁ : 1 ≤ q₁) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (hq : q⁻¹ = ENNReal.ofReal (1 - θ) * q₀⁻¹ + ENNReal.ofReal θ * q₁⁻¹)
    {M₀ M₁ : ℝ≥0}
    (h₀ : ∀ f, eLpNorm (T f) q₀ ν ≤ M₀ * eLpNorm f p₀ μ)
    (h₁ : ∀ f, eLpNorm (T f) q₁ ν ≤ M₁ * eLpNorm f p₁ μ)
    (f : SimpleFunc α ℝ) :
    eLpNorm (T f) q ν ≤ 2 * ↑(M₀ ^ (1 - θ) * M₁ ^ θ) * eLpNorm f p μ := by
  have hbound_complex : ∀ (r p_r : ℝ≥0∞) (hr : 1 ≤ r) (M : ℝ≥0),
      (∀ g, eLpNorm (T g) r ν ≤ M * eLpNorm g p_r μ) →
      ∀ g : SimpleFunc α ℂ,
        eLpNorm (complexifySimpleOp T g) r ν ≤ ↑(2 * M) * eLpNorm g p_r μ := by
    intro r p_r hr M hM g
    let u : SimpleFunc α ℝ := g.map Complex.re
    let v : SimpleFunc α ℝ := g.map Complex.im
    have hre_le : eLpNorm (u : α → ℝ) p_r μ ≤ eLpNorm (g : α → ℂ) p_r μ :=
      eLpNorm_mono_ae u.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [u, Real.norm_eq_abs] using Complex.abs_re_le_norm (g x))
    have him_le : eLpNorm (v : α → ℝ) p_r μ ≤ eLpNorm (g : α → ℂ) p_r μ :=
      eLpNorm_mono_ae v.aestronglyMeasurable (ae_of_all _ fun x => by
        simpa [v, Real.norm_eq_abs] using Complex.abs_im_le_norm (g x))
    have hpt : ∀ᵐ y ∂ν, ‖(complexifySimpleOp T g : β → ℂ) y‖ ≤
        ‖((fun y => ‖(T u : β → ℝ) y‖) + (fun y => ‖(T v : β → ℝ) y‖)) y‖ := by
      filter_upwards [complexifySimpleOp_ae_eq T g] with y hy
      simp only [Pi.add_apply]
      rw [hy, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      calc ‖(T u y : ℂ) + Complex.I * (T v y : ℂ)‖
          ≤ ‖(T u y : ℂ)‖ + ‖Complex.I * (T v y : ℂ)‖ := norm_add_le _ _
        _ = ‖T u y‖ + ‖T v y‖ := by simp
    have hsum : eLpNorm ((fun y => ‖(T u : β → ℝ) y‖) + (fun y => ‖(T v : β → ℝ) y‖)) r ν ≤
        eLpNorm (fun y => ‖(T u : β → ℝ) y‖) r ν +
          eLpNorm (fun y => ‖(T v : β → ℝ) y‖) r ν :=
      eLpNorm_add_le hr
    calc eLpNorm (complexifySimpleOp T g) r ν
        ≤ eLpNorm ((fun y => ‖(T u : β → ℝ) y‖) + (fun y => ‖(T v : β → ℝ) y‖)) r ν :=
          eLpNorm_mono_ae (complexifySimpleOp T g).aestronglyMeasurable hpt
      _ ≤ eLpNorm (fun y => ‖(T u : β → ℝ) y‖) r ν +
            eLpNorm (fun y => ‖(T v : β → ℝ) y‖) r ν := hsum
      _ = eLpNorm (T u) r ν + eLpNorm (T v) r ν := by
          rw [eLpNorm_norm, eLpNorm_norm] <;> exact (T _).aestronglyMeasurable
      _ ≤ M * eLpNorm u p_r μ + M * eLpNorm v p_r μ := add_le_add (hM u) (hM v)
      _ ≤ M * eLpNorm g p_r μ + M * eLpNorm g p_r μ := by gcongr
      _ = ↑(2 * M) * eLpNorm g p_r μ := by push_cast; ring
  have hmain := rieszThorin_simpleFunc hq₀ hq₁ hθ hp hq
    (hbound_complex q₀ p₀ hq₀ M₀ h₀) (hbound_complex q₁ p₁ hq₁ M₁ h₁) (f.map Complex.ofReal)
  rw [complexifySimpleOp_ofReal_eLpNorm] at hmain
  have hf_norm : eLpNorm (f.map Complex.ofReal) p μ = eLpNorm f p μ :=
    eLpNorm_congr_norm_ae (f.map Complex.ofReal).aestronglyMeasurable f.aestronglyMeasurable
      (ae_of_all _ fun x => by simp)
  have hconst : ((2 * M₀) ^ (1 - θ) * (2 * M₁) ^ θ : ℝ≥0) =
      2 * (M₀ ^ (1 - θ) * M₁ ^ θ) := by
    apply NNReal.eq
    push_cast
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [Real.mul_rpow (x := 2) (y := (M₀ : ℝ)) h2 M₀.2,
      Real.mul_rpow (x := 2) (y := (M₁ : ℝ)) h2 M₁.2]
    calc (2 : ℝ) ^ (1 - θ) * (M₀ : ℝ) ^ (1 - θ) * ((2 : ℝ) ^ θ * (M₁ : ℝ) ^ θ)
        = ((2 : ℝ) ^ (1 - θ) * (2 : ℝ) ^ θ) * ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) := by ring
      _ = (2 : ℝ) ^ ((1 - θ) + θ) * ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) := by
          rw [← Real.rpow_add h2pos]
      _ = 2 * ((M₀ : ℝ) ^ (1 - θ) * (M₁ : ℝ) ^ θ) := by simp
  rw [hf_norm, hconst, ENNReal.coe_mul, ENNReal.coe_ofNat] at hmain
  exact hmain

end RieszThorinInterpolation

section SymmetricInterpolationAndSchur

private lemma convex_interpolation_diag_param {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p < ∞) :
    let θ : ℝ := 1 - p.toReal⁻¹
    θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      p⁻¹ = ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
  intro θ
  have hp_real : 1 < p.toReal := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real
  have hinv_pos : 0 < p.toReal⁻¹ := inv_pos.mpr hp_pos
  have hinv_lt_one : p.toReal⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_real
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have hsub : 1 - θ = p.toReal⁻¹ := by dsimp [θ]; ring
  rw [hsub, ENNReal.inv_top, mul_zero, add_zero, inv_one, mul_one,
    ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_toReal hptop.ne]

private lemma nnreal_rpow_one_sub_mul_rpow_self (C : ℝ≥0) {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    C ^ (1 - θ) * C ^ θ = C := by
  apply NNReal.eq
  push_cast
  by_cases hC : (C : ℝ) = 0
  · simp [hC, Real.zero_rpow (sub_ne_zero.mpr hθ.2.ne')]
  · have hCpos : 0 < (C : ℝ) := lt_of_le_of_ne C.2 (Ne.symm hC)
    rw [← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one]

/-- **Symmetric `(1, 1)`–`(∞, ∞)` interpolation for complex linear operators** (`lem:main_13`): if
`‖T f‖₁ ≤ C ‖f‖₁` and `‖T f‖_∞ ≤ C ‖f‖_∞` on simple functions, then `‖T f‖_p ≤ C ‖f‖_p` for all
`1 ≤ p ≤ ∞`. -/
theorem interpolation_one_infty_complex {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ)} {C : ℝ≥0}
    (h1 : ∀ f, eLpNorm (T f) 1 ν ≤ C * eLpNorm f 1 μ)
    (htop : ∀ f, eLpNorm (T f) ∞ ν ≤ C * eLpNorm f ∞ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : SimpleFunc α ℂ) :
    eLpNorm (T f) p ν ≤ C * eLpNorm f p μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · exact h1 f
  · rcases eq_or_lt_of_le (le_top (a := p)) with rfl | hptop
    · exact htop f
    · obtain ⟨hθ, hexp⟩ := convex_interpolation_diag_param hp1 hptop
      have h := rieszThorin_simpleFunc le_rfl le_top hθ hexp hexp h1 htop f
      rwa [nnreal_rpow_one_sub_mul_rpow_self C hθ] at h

/-- **Symmetric `(1, 1)`–`(∞, ∞)` interpolation for positive real linear operators**: if
`T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)` is positive and satisfies `‖T f‖₁ ≤ C ‖f‖₁` and
`‖T f‖_∞ ≤ C ‖f‖_∞`, then `‖T f‖_p ≤ C ‖f‖_p` for all `1 ≤ p ≤ ∞`. -/
theorem interpolation_one_infty_positive_real {α β : Type*} {mα : MeasurableSpace α}
    {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β} [SigmaFinite ν]
    {T : SimpleFunc α ℝ →ₗ[ℝ] (β →ₘ[ν] ℝ)}
    (hpos : ∀ f : SimpleFunc α ℝ, 0 ≤ᵐ[μ] f → 0 ≤ᵐ[ν] T f)
    {C : ℝ≥0}
    (h1 : ∀ f, eLpNorm (T f) 1 ν ≤ C * eLpNorm f 1 μ)
    (htop : ∀ f, eLpNorm (T f) ∞ ν ≤ C * eLpNorm f ∞ μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (f : SimpleFunc α ℝ) :
    eLpNorm (T f) p ν ≤ C * eLpNorm f p μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · exact h1 f
  · rcases eq_or_lt_of_le (le_top (a := p)) with rfl | hptop
    · exact htop f
    · obtain ⟨hθ, hexp⟩ := convex_interpolation_diag_param hp1 hptop
      have h := rieszThorin_positive_real hpos le_rfl le_top hθ hexp hexp h1 htop f
      rwa [nnreal_rpow_one_sub_mul_rpow_self C hθ] at h

/-- Extended nonnegative `L^p` seminorm of an `ℝ≥0∞`-valued function, equal to `essSup g μ` for
`p = ∞` and `(∫⁻ x, g x ^ p.toReal ∂μ) ^ (1 / p.toReal)` for `p < ∞`. -/
noncomputable def lpNormENNReal {γ : Type*} {mγ : MeasurableSpace γ}
    (g : γ → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure γ) : ℝ≥0∞ :=
  if p = ∞ then essSup g μ else (∫⁻ x, g x ^ p.toReal ∂μ) ^ (1 / p.toReal)

/-- Unfolding lemma for `lpNormENNReal`. -/
theorem lpNormENNReal_def {γ : Type*} {mγ : MeasurableSpace γ}
    (g : γ → ℝ≥0∞) (p : ℝ≥0∞) (μ : Measure γ) :
    lpNormENNReal g p μ =
      if p = ∞ then essSup g μ else (∫⁻ x, g x ^ p.toReal ∂μ) ^ (1 / p.toReal) :=
  rfl

/-- Evaluation of `lpNormENNReal` for finite exponents `p ≠ ∞`. -/
@[simp]
theorem lpNormENNReal_of_ne_top {γ : Type*} {mγ : MeasurableSpace γ}
    (g : γ → ℝ≥0∞) {p : ℝ≥0∞} (hp : p ≠ ∞) (μ : Measure γ) :
    lpNormENNReal g p μ = (∫⁻ x, g x ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  simp [lpNormENNReal, hp]

/-- **Schur's test for nonnegative measurable kernels**: if `K : β → α → ℝ≥0∞` is jointly
measurable with row and column integrals bounded by `C : ℝ≥0∞`, then the integral operator
`(T_K f) x = ∫⁻ y, K x y * f y ∂μ` satisfies `‖T_K f‖_{L^p(ν)} ≤ C * ‖f‖_{L^p(μ)}` for all
`1 ≤ p ≤ ∞` and all measurable `f : α → ℝ≥0∞`. -/
theorem schur_test_nnreal_kernel {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {K : β → α → ℝ≥0∞} (hK : Measurable (Function.uncurry K)) {C : ℝ≥0∞}
    (hK_x : ∀ x, ∫⁻ y, K x y ∂μ ≤ C) (hK_y : ∀ y, ∫⁻ x, K x y ∂ν ≤ C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → ℝ≥0∞} (hf : Measurable f) :
    lpNormENNReal (fun x => ∫⁻ y, K x y * f y ∂μ) p ν ≤ C * lpNormENNReal f p μ := by
  rcases eq_or_lt_of_le hp with rfl | hp1
  · simp only [lpNormENNReal, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one, ENNReal.rpow_one,
      div_one]
    have hmeas : Measurable (Function.uncurry fun x y => K x y * f y) :=
      hK.mul (hf.comp measurable_snd)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ y, ∫⁻ x, K x y * f y ∂ν ∂μ
        = ∫⁻ y, (∫⁻ x, K x y ∂ν) * f y ∂μ := by
          refine lintegral_congr fun y => ?_
          exact lintegral_mul_const _ (hK.comp (measurable_id.prodMk measurable_const))
      _ ≤ ∫⁻ y, C * f y ∂μ := lintegral_mono fun y => mul_le_mul_left (hK_y y) (f y)
      _ = C * ∫⁻ y, f y ∂μ := lintegral_const_mul _ hf
  · rcases eq_or_lt_of_le (le_top (a := p)) with rfl | hptop
    · simp only [lpNormENNReal, ↓reduceIte]
      refine essSup_le_of_ae_le _ (ae_of_all _ fun x => ?_)
      have hKx_meas : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
      calc ∫⁻ y, K x y * f y ∂μ
          ≤ ∫⁻ y, K x y * essSup f μ ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_le_essSup (f := f)] with y hy
            exact mul_le_mul_right hy (K x y)
        _ = (∫⁻ y, K x y ∂μ) * essSup f μ := lintegral_mul_const _ hKx_meas
        _ ≤ C * essSup f μ := mul_le_mul_left (hK_x x) _
    · simp only [lpNormENNReal, hptop.ne, ↓reduceIte]
      set r : ℝ := p.toReal
      have hr : 1 < r := by
        rw [← ENNReal.toReal_one]
        exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop.ne).mpr hp1
      have hr_pos : 0 < r := zero_lt_one.trans hr
      have hr_sub_pos : 0 < r - 1 := sub_pos.mpr hr
      set r' : ℝ := r / (r - 1)
      have hr'_pos : 0 < r' := div_pos hr_pos hr_sub_pos
      have hconj : r.HolderConjugate r' := by
        refine Real.holderConjugate_iff.mpr ⟨hr, ?_⟩
        dsimp [r']
        field_simp
        ring
      have hpoint : ∀ x : β, (∫⁻ y, K x y * f y ∂μ) ^ r ≤
          C ^ (r / r') * ∫⁻ y, K x y * f y ^ r ∂μ := by
        intro x
        have hKx : Measurable (K x) := hK.comp (measurable_const.prodMk measurable_id)
        have h1 : AEMeasurable (fun y => K x y ^ (1 / r')) μ := (hKx.pow_const _).aemeasurable
        have h2 : AEMeasurable (fun y => K x y ^ (1 / r) * f y) μ :=
          ((hKx.pow_const _).mul hf).aemeasurable
        have hfac : ∀ y, K x y * f y = (K x y ^ (1 / r')) * (K x y ^ (1 / r) * f y) := by
          intro y
          rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
            one_div, one_div, add_comm, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
        have hholder : ∫⁻ y, K x y * f y ∂μ ≤
            (∫⁻ y, (K x y ^ (1 / r')) ^ r' ∂μ) ^ (1 / r') *
              (∫⁻ y, (K x y ^ (1 / r) * f y) ^ r ∂μ) ^ (1 / r) := by
          have h0 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj.symm h1 h2
          have hcongr : ∫⁻ y, K x y * f y ∂μ =
              ∫⁻ y, (K x y ^ (1 / r')) * (K x y ^ (1 / r) * f y) ∂μ :=
            lintegral_congr hfac
          rwa [hcongr]
        have hleft_int : ∫⁻ y, (K x y ^ (1 / r')) ^ r' ∂μ = ∫⁻ y, K x y ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hr'_pos.ne', ENNReal.rpow_one]
        have hright_int : ∫⁻ y, (K x y ^ (1 / r) * f y) ^ r ∂μ = ∫⁻ y, K x y * f y ^ r ∂μ := by
          refine lintegral_congr fun y => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
            one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
        rw [hleft_int, hright_int] at hholder
        have hstep : ∫⁻ y, K x y * f y ∂μ ≤
            C ^ (1 / r') * (∫⁻ y, K x y * f y ^ r ∂μ) ^ (1 / r) :=
          hholder.trans (mul_le_mul_left
            (ENNReal.rpow_le_rpow (hK_x x) (by positivity)) _)
        calc (∫⁻ y, K x y * f y ∂μ) ^ r
            ≤ (C ^ (1 / r') * (∫⁻ y, K x y * f y ^ r ∂μ) ^ (1 / r)) ^ r :=
              ENNReal.rpow_le_rpow hstep hr_pos.le
          _ = C ^ (r / r') * ∫⁻ y, K x y * f y ^ r ∂μ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one,
                one_div_mul_eq_div]
      have hmeas_prod : Measurable (Function.uncurry fun x y => K x y * f y ^ r) :=
        hK.mul ((hf.pow_const r).comp measurable_snd)
      have hint_x : ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ r ∂ν ≤ C ^ r * ∫⁻ y, f y ^ r ∂μ := by
        have hC_pow : C ^ (r / r') * C = C ^ r := by
          have hexp : r / r' + 1 = r := by
            have hmul : (r⁻¹ + r'⁻¹) * r = 1 * r := congrArg (· * r) hconj.inv_add_inv_eq_one
            have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr_pos.ne'
            have h2 : r'⁻¹ * r = r / r' := inv_mul_eq_div r' r
            linarith
          conv_lhs => rhs; rw [← ENNReal.rpow_one C]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one, hexp]
        calc ∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ r ∂ν
            ≤ ∫⁻ x, C ^ (r / r') * ∫⁻ y, K x y * f y ^ r ∂μ ∂ν := lintegral_mono hpoint
          _ = C ^ (r / r') * ∫⁻ x, ∫⁻ y, K x y * f y ^ r ∂μ ∂ν :=
              lintegral_const_mul _ hmeas_prod.lintegral_prod_right'
          _ = C ^ (r / r') * ∫⁻ y, ∫⁻ x, K x y * f y ^ r ∂ν ∂μ := by
              rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
          _ = C ^ (r / r') * ∫⁻ y, (∫⁻ x, K x y ∂ν) * f y ^ r ∂μ := by
              congr 1
              refine lintegral_congr fun y => ?_
              exact lintegral_mul_const _ (hK.comp (measurable_id.prodMk measurable_const))
          _ ≤ C ^ (r / r') * ∫⁻ y, C * f y ^ r ∂μ := by
              gcongr with y
              exact hK_y y
          _ = (C ^ (r / r') * C) * ∫⁻ y, f y ^ r ∂μ := by
              rw [lintegral_const_mul _ (hf.pow_const r), mul_assoc]
          _ = C ^ r * ∫⁻ y, f y ^ r ∂μ := by rw [hC_pow]
      calc (∫⁻ x, (∫⁻ y, K x y * f y ∂μ) ^ r ∂ν) ^ (1 / r)
          ≤ (C ^ r * ∫⁻ y, f y ^ r ∂μ) ^ (1 / r) :=
            ENNReal.rpow_le_rpow hint_x (by positivity)
        _ = C * (∫⁻ y, f y ^ r ∂μ) ^ (1 / r) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
              mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]

/-- **Schur's test in `eLpNorm` form** for real-valued measurable kernels `K : β → α → ℝ`: if row
and column `L¹` norms of `K` are bounded by `C : ℝ≥0`, then `(T_K f) x = ∫ y, K x y * f y ∂μ`
satisfies `eLpNorm (T_K f) p ν ≤ C * eLpNorm f p μ` for all `1 ≤ p ≤ ∞`. -/
theorem schur_test_eLpNorm_le {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {K : β → α → ℝ} (hK : Measurable (Function.uncurry K)) {C : ℝ≥0}
    (hK_x : ∀ x, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ C) (hK_y : ∀ y, ∫⁻ x, ‖K x y‖ₑ ∂ν ≤ C)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : α → ℝ} (hf : Measurable f) :
    eLpNorm (fun x => ∫ y, K x y * f y ∂μ) p ν ≤ C * eLpNorm f p μ := by
  have hTf_meas : AEStronglyMeasurable (fun x => ∫ y, K x y * f y ∂μ) ν :=
    ((hK.mul (hf.comp measurable_snd)).aestronglyMeasurable).integral_prod_right'
  have hpoint : ∀ x : β, ‖∫ y, K x y * f y ∂μ‖ₑ ≤ ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ := by
    intro x
    refine (eNorm_integral_le_lintegral_eNorm _).trans_eq ?_
    refine lintegral_congr fun y => ?_
    simp [eNorm_mul]
  have hschur := schur_test_nnreal_kernel hK.eNorm hK_x hK_y hp hf.eNorm
  have hleft : eLpNorm (fun x => ∫ y, K x y * f y ∂μ) p ν ≤
      lpNormENNReal (fun x => ∫⁻ y, ‖K x y‖ₑ * ‖f y‖ₑ ∂μ) p ν := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · rw [eLpNorm_one_eq_lintegral_eNorm hTf_meas]
      simp only [lpNormENNReal, ENNReal.one_ne_top, ↓reduceIte, ENNReal.toReal_one,
        ENNReal.rpow_one, div_one]
      exact lintegral_mono hpoint
    · rcases eq_or_lt_of_le (le_top (a := p)) with rfl | hptop
      · rw [eLpNorm_exponent_top hTf_meas]
        simp only [lpNormENNReal, ↓reduceIte]
        exact essSup_mono_ae (ae_of_all _ hpoint)
      · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop.ne hTf_meas]
        simp only [lpNormENNReal, hptop.ne, ↓reduceIte]
        gcongr with x
        exact hpoint x
  have hright : lpNormENNReal (fun y => ‖f y‖ₑ) p μ = eLpNorm f p μ := by
    rcases eq_or_lt_of_le hp with rfl | hp1
    · rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
      simp [lpNormENNReal]
    · rcases eq_or_lt_of_le (le_top (a := p)) with rfl | hptop
      · rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
        simp [lpNormENNReal, eLpNormEssSup]
      · have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop.ne hf.aestronglyMeasurable]
        simp [lpNormENNReal, hptop.ne]
  exact hleft.trans (hschur.trans_eq (by rw [hright]))

end SymmetricInterpolationAndSchur

section AdditiveConvolution

/-- Additive integral convolution operator on `ℝⁿ` (`Fin n → ℝ`),
`(addConvOp K f) x = ∫ y, K (y - x) * f y`. -/
noncomputable def addConvOp {n : ℕ} (K : (Fin n → ℝ) → ℝ) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∫ y, K (y - x) * f y

/-- Unfolding lemma for `addConvOp`. -/
theorem addConvOp_def {n : ℕ} (K f : (Fin n → ℝ) → ℝ) :
    addConvOp K f = fun x => ∫ y, K (y - x) * f y :=
  rfl

/-- Pointwise evaluation of `addConvOp`. -/
@[simp]
theorem addConvOp_apply {n : ℕ} (K f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    addConvOp K f x = ∫ y, K (y - x) * f y :=
  rfl

private lemma aestronglyMeasurable_addConvOp {n : ℕ} {K f : (Fin n → ℝ) → ℝ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume) :
    AEStronglyMeasurable (addConvOp K f) volume := by
  have hsub : AEStronglyMeasurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => K (p.2 - p.1))
      (volume.prod volume) := by
    have h0 := (hK.comp_measurePreserving
      (Measure.measurePreserving_neg volume)).comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    refine h0.congr (ae_of_all _ fun p => ?_)
    simp [neg_sub]
  exact (hsub.mul hf.comp_snd).integral_prod_right'

/-- **Upper bound for additive convolution (`lem:9`, upper bound)**: for `1 ≤ p ≤ ∞` and
measurable `K, f : (Fin n → ℝ) → ℝ`, `‖addConvOp K f‖_p ≤ ‖K‖₁ ‖f‖_p`. -/
theorem eLpNorm_addConvOp_le {n : ℕ} {K f : (Fin n → ℝ) → ℝ}
    (hK : AEStronglyMeasurable K volume) (hf : AEStronglyMeasurable f volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (addConvOp K f) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  let K_neg : (Fin n → ℝ) → ℝ := fun z => K (-z)
  have hK_neg_meas : AEStronglyMeasurable K_neg volume :=
    hK.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hconv_eq : addConvOp K f = (K_neg ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) := by
    ext x
    simp only [addConvOp_apply, convolution_def, ContinuousLinearMap.mul_apply', K_neg]
    rw [← (Measure.measurePreserving_sub_left (volume : Measure (Fin n → ℝ)) x).integral_comp
      (MeasurableEquiv.subLeft x).measurableEmbedding (fun y => K (y - x) * f y)]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    change K ((x - t) - x) * f (x - t) = K (-t) * f (x - t)
    rw [sub_sub_cancel_left]
  have hK_neg_norm : eLpNorm K_neg 1 volume = eLpNorm K 1 volume :=
    eLpNorm_comp_measurePreserving hK (Measure.measurePreserving_neg volume)
  have hL : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
    rw [← eNorm_one (G := ℝ), eNorm_le_iff_norm_le, norm_one]
    exact ContinuousLinearMap.opNorm_mul_le (𝕜 := ℝ) (R := ℝ)
  rw [hconv_eq]
  calc eLpNorm (K_neg ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f) p volume
      ≤ ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ * eLpNorm K_neg 1 volume * eLpNorm f p volume :=
        MeasureTheory.eLpNorm_convolution_le (ContinuousLinearMap.mul ℝ ℝ) hK_neg_meas hf hp
    _ ≤ 1 * eLpNorm K 1 volume * eLpNorm f p volume := by
        rw [hK_neg_norm]
        exact mul_le_mul_left (mul_le_mul_left hL _) _
    _ = eLpNorm K 1 volume * eLpNorm f p volume := by rw [one_mul]

private def symmCube (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) :=
  Set.pi univ fun _ : Fin n => Icc (-R) R

private lemma measurableSet_symmCube (n : ℕ) (R : ℝ) : MeasurableSet (symmCube n R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private lemma volume_symmCube (n : ℕ) (R : ℝ) :
    volume (symmCube n R) = (ENNReal.ofReal (2 * R)) ^ n := by
  rw [symmCube, MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, sub_neg_eq_add, two_mul]

private lemma volume_symmCube_pos {n : ℕ} {R : ℝ} (hR : 0 < R) :
    0 < volume (symmCube n R) := by
  rw [volume_symmCube]
  exact ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by linarith)) n

private lemma volume_symmCube_ne_top (n : ℕ) (R : ℝ) :
    volume (symmCube n R) ≠ ∞ := by
  rw [volume_symmCube]
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

private lemma add_mem_symmCube {n : ℕ} {r R : ℝ} {x z : Fin n → ℝ}
    (hx : x ∈ symmCube n r) (hz : z ∈ symmCube n (R - r)) :
    x + z ∈ symmCube n R := by
  intro i _
  have hxi := hx i (mem_univ i)
  have hzi := hz i (mem_univ i)
  simp only [mem_Icc, Pi.add_apply] at hxi hzi ⊢
  exact ⟨by linarith, by linarith⟩

/-- **Sharp `L^p → L^p` norm of additive convolution over nonnegative functions (`lem:9`)**: for a
nonnegative integrable kernel `K : (Fin n → ℝ) → ℝ` and `1 ≤ p ≤ ∞`, the supremum of
`‖addConvOp K f‖_p / ‖f‖_p` over nontrivial nonnegative `f ∈ L^p(ℝⁿ)` equals `‖K‖₁`. -/
theorem addConvOp_sharp_norm_nonneg {n : ℕ} {K : (Fin n → ℝ) → ℝ}
    (hK_nonneg : ∀ x, 0 ≤ K x) (hK_int : Integrable K volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (⨆ (f : (Fin n → ℝ) → ℝ) (_ : AEStronglyMeasurable f volume)
      (_ : ∀ x, 0 ≤ f x) (_ : eLpNorm f p volume ≠ 0) (_ : eLpNorm f p volume ≠ ∞),
      eLpNorm (addConvOp K f) p volume / eLpNorm f p volume) = eLpNorm K 1 volume := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun _ =>
      iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    rw [ENNReal.div_le_iff hf_ne0 hf_top]
    exact eLpNorm_addConvOp_le hK_int.aestronglyMeasurable hf_meas hp
  · have hK_norm_eq : eLpNorm K 1 volume = ENNReal.ofReal (∫ y, K y) := by
      rw [eLpNorm_one_eq_lintegral_eNorm hK_int.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hK_nonneg) hK_int.aestronglyMeasurable,
        ENNReal.ofReal_toReal]
      · refine lintegral_congr fun y => ?_
        rw [Real.eNorm_eq_ofReal (hK_nonneg y)]
      · have hfin := hK_int.hasFiniteIntegral
        rw [hasFiniteIntegral_iff_eNorm] at hfin
        refine ne_of_lt (lt_of_le_of_lt ?_ hfin)
        refine lintegral_mono fun y => ?_
        rw [Real.eNorm_eq_ofReal (hK_nonneg y)]
    rcases eq_or_ne p ∞ with rfl | hp_top
    · -- Case `p = ∞`: test on the constant function `f = 1`.
      let f : (Fin n → ℝ) → ℝ := fun _ => 1
      have hf_meas : AEStronglyMeasurable f volume := aestronglyMeasurable_const
      have hf_nn : ∀ x, 0 ≤ f x := fun _ => zero_le_one
      have hvol_ne0 : (volume : Measure (Fin n → ℝ)) ≠ 0 := by
        intro h
        have h1 : (volume : Measure (Fin n → ℝ)) univ = 0 := by rw [h]; rfl
        have huniv : (univ : Set (Fin n → ℝ)) =
            Set.pi univ (fun _ : Fin n => (univ : Set ℝ)) := by
          ext; simp
        rw [MeasureTheory.volume_pi, huniv, Measure.pi_pi] at h1
        simp at h1
      have hf_norm : eLpNorm f ∞ volume = 1 := by
        rw [eLpNorm_const (1 : ℝ) ENNReal.top_ne_zero hvol_ne0]
        simp
      have hf_ne0 : eLpNorm f ∞ volume ≠ 0 := by
        rw [hf_norm]
        exact one_ne_zero
      have hf_top : eLpNorm f ∞ volume ≠ ∞ := by
        rw [hf_norm]
        exact ENNReal.one_ne_top
      have hconv_f : addConvOp K f = fun _ => ∫ y, K y := by
        ext x
        simp only [addConvOp_apply, f, mul_one]
        exact integral_sub_right_eq_self K x
      have hTf_norm : eLpNorm (addConvOp K f) ∞ volume = eLpNorm K 1 volume := by
        rw [hconv_f, eLpNorm_const (∫ y, K y) ENNReal.top_ne_zero hvol_ne0, hK_norm_eq,
          Real.eNorm_eq_ofReal (integral_nonneg hK_nonneg)]
        simp
      calc eLpNorm K 1 volume
          = eLpNorm (addConvOp K f) ∞ volume / eLpNorm f ∞ volume := by
            rw [hTf_norm, hf_norm, div_one]
        _ ≤ _ := le_iSup_of_le f (le_iSup_of_le hf_meas (le_iSup_of_le hf_nn
            (le_iSup_of_le hf_ne0 (le_iSup (fun _ => _) hf_top))))
    · -- Case `1 ≤ p < ∞`: test on cubes `Q_{R_k}` with `R_k = (k + 2)^2`, `r_k = R_k - (k + 2)`.
      have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
      have hp_real_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
      set S : ℝ≥0∞ := ⨆ (f : (Fin n → ℝ) → ℝ) (_ : AEStronglyMeasurable f volume)
        (_ : ∀ x, 0 ≤ f x) (_ : eLpNorm f p volume ≠ 0) (_ : eLpNorm f p volume ≠ ∞),
        eLpNorm (addConvOp K f) p volume / eLpNorm f p volume
      let R : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ) ^ 2
      let r : ℕ → ℝ := fun k => ((k + 2 : ℕ) : ℝ) ^ 2 - ((k + 2 : ℕ) : ℝ)
      have hR_pos : ∀ k, 0 < R k := fun k => by dsimp [R]; positivity
      have hr_pos : ∀ k, 0 < r k := fun k => by
        dsimp [r]
        have hk : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 k
        nlinarith
      have hRr_eq : ∀ k, R k - r k = ((k + 2 : ℕ) : ℝ) := fun k => by dsimp [R, r]; ring
      have hratio_le : ∀ k : ℕ,
          ENNReal.ofReal (∫ z in symmCube n (((k + 2 : ℕ) : ℝ)), K z) *
            (ENNReal.ofReal (r k / R k)) ^ ((n : ℝ) / p.toReal) ≤ S := by
        intro k
        let Q_R := symmCube n (R k)
        let Q_r := symmCube n (r k)
        let Q_diff := symmCube n (((k + 2 : ℕ) : ℝ))
        let f_k : (Fin n → ℝ) → ℝ := Q_R.indicator fun _ => 1
        have hf_meas : AEStronglyMeasurable f_k volume :=
          (measurable_const.indicator (measurableSet_symmCube n (R k))).aestronglyMeasurable
        have hf_nn : ∀ x, 0 ≤ f_k x := fun x =>
          indicator_nonneg (fun _ _ => zero_le_one) x
        have hf_norm : eLpNorm f_k p volume = (volume Q_R) ^ (1 / p.toReal) := by
          rw [eLpNorm_indicator_const (measurableSet_symmCube n (R k)).nullMeasurableSet hp0 hp_top]
          simp [Q_R]
        have hf_ne0 : eLpNorm f_k p volume ≠ 0 := by
          rw [hf_norm]
          exact (ENNReal.rpow_pos (volume_symmCube_pos (hR_pos k))
            (volume_symmCube_ne_top n (R k))).ne'
        have hf_top : eLpNorm f_k p volume ≠ ∞ := by
          rw [hf_norm]
          exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (volume_symmCube_ne_top n (R k))
        set c_k : ℝ := ∫ z in Q_diff, K z
        have hc_nn : 0 ≤ c_k := setIntegral_nonneg (measurableSet_symmCube n _)
          fun z _ => hK_nonneg z
        have hconv_lower : ∀ x ∈ Q_r, c_k ≤ addConvOp K f_k x := by
          intro x hx
          have hsub_eq : addConvOp K f_k x = ∫ z, K z * f_k (x + z) := by
            rw [addConvOp_apply, ← integral_add_right_eq_self (fun y => K (y - x) * f_k y) x]
            refine integral_congr_ae (ae_of_all _ fun z => ?_)
            dsimp only
            rw [add_sub_cancel_right, add_comm]
          have hint_dom : Integrable (fun z => K z * f_k (x + z)) volume := by
            refine hK_int.mono' ((hK_int.aestronglyMeasurable.mul
              (hf_meas.comp_measurePreserving (measurePreserving_add_left volume x)))) ?_
            refine ae_of_all _ fun z => ?_
            have hf_le1 : f_k (x + z) ≤ 1 :=
              indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
            rw [Real.norm_of_nonneg (mul_nonneg (hK_nonneg z) (hf_nn _))]
            exact mul_le_of_le_one_right (hK_nonneg z) hf_le1
          rw [hsub_eq]
          calc c_k
              = ∫ z in Q_diff, K z * f_k (x + z) := by
                refine setIntegral_congr_fun (measurableSet_symmCube n _) fun z hz => ?_
                have hmem : x + z ∈ Q_R := add_mem_symmCube hx (by rwa [hRr_eq k])
                simp [f_k, Q_R, indicator_of_mem hmem]
            _ ≤ ∫ z, K z * f_k (x + z) :=
                setIntegral_le_integral hint_dom (ae_of_all _ fun z =>
                  mul_nonneg (hK_nonneg z) (hf_nn _))
        have hTf_lower : ENNReal.ofReal c_k * (volume Q_r) ^ (1 / p.toReal) ≤
            eLpNorm (addConvOp K f_k) p volume := by
          have hvol_r_ne0 : (volume.restrict Q_r) ≠ 0 := by
            intro h
            have h1 : (volume.restrict Q_r) univ = 0 := by rw [h]; rfl
            rw [Measure.restrict_apply_univ] at h1
            exact (volume_symmCube_pos (hr_pos k)).ne' h1
          have hconst_r : eLpNorm (fun _ : Fin n → ℝ => c_k) p (volume.restrict Q_r) =
              ENNReal.ofReal c_k * (volume Q_r) ^ (1 / p.toReal) := by
            rw [eLpNorm_const c_k hp0 hvol_r_ne0, Measure.restrict_apply_univ,
              Real.eNorm_eq_ofReal hc_nn]
          calc ENNReal.ofReal c_k * (volume Q_r) ^ (1 / p.toReal)
              = eLpNorm (fun _ : Fin n → ℝ => c_k) p (volume.restrict Q_r) := hconst_r.symm
            _ ≤ eLpNorm (addConvOp K f_k) p (volume.restrict Q_r) := by
                refine eLpNorm_mono_ae aestronglyMeasurable_const ?_
                filter_upwards [ae_restrict_mem (measurableSet_symmCube n (r k))] with x hx
                rw [Real.norm_of_nonneg hc_nn,
                  Real.norm_of_nonneg (hc_nn.trans (hconv_lower x hx))]
                exact hconv_lower x hx
            _ ≤ eLpNorm (addConvOp K f_k) p volume := eLpNorm_restrict_le _ _ _ _
        have hvol_ratio : (volume Q_r / volume Q_R) ^ (1 / p.toReal) =
            (ENNReal.ofReal (r k / R k)) ^ ((n : ℝ) / p.toReal) := by
          rw [volume_symmCube, volume_symmCube,
            ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast,
            ← ENNReal.div_rpow_of_nonneg _ _ (Nat.cast_nonneg n),
            ← ENNReal.ofReal_div_of_pos (by linarith [hR_pos k]),
            mul_div_mul_left _ _ two_ne_zero, ← ENNReal.rpow_mul, mul_one_div]
        have hdiv_ge : ENNReal.ofReal c_k * (ENNReal.ofReal (r k / R k)) ^ ((n : ℝ) / p.toReal) ≤
            eLpNorm (addConvOp K f_k) p volume / eLpNorm f_k p volume := by
          refine (ENNReal.le_div_iff_mul_le (Or.inl hf_ne0) (Or.inl hf_top)).mpr ?_
          rw [← hvol_ratio, ENNReal.div_rpow_of_nonneg _ _ (by positivity), hf_norm]
          rw [hf_norm] at hf_ne0 hf_top
          calc ENNReal.ofReal c_k * ((volume Q_r) ^ (1 / p.toReal) /
                (volume Q_R) ^ (1 / p.toReal)) * (volume Q_R) ^ (1 / p.toReal)
              = ENNReal.ofReal c_k * ((volume Q_r) ^ (1 / p.toReal) /
                (volume Q_R) ^ (1 / p.toReal) * (volume Q_R) ^ (1 / p.toReal)) := by
                  simp only [mul_assoc]
            _ = ENNReal.ofReal c_k * (volume Q_r) ^ (1 / p.toReal) := by
                  rw [ENNReal.div_mul_cancel hf_ne0 hf_top]
            _ ≤ eLpNorm (addConvOp K f_k) p volume := hTf_lower
        exact hdiv_ge.trans (le_iSup_of_le f_k (le_iSup_of_le hf_meas (le_iSup_of_le hf_nn
          (le_iSup_of_le hf_ne0 (le_iSup (fun _ => _) hf_top)))))
      -- Pass to the limit `k → ∞`.
      have hlim_int : Tendsto (fun k : ℕ => ∫ z in symmCube n (((k + 2 : ℕ) : ℝ)), K z)
          atTop (𝓝 (∫ z, K z)) := by
        have h_ae : ∀ᵐ z ∂volume, Tendsto
            (fun k : ℕ => (symmCube n (((k + 2 : ℕ) : ℝ))).indicator K z) atTop (𝓝 (K z)) := by
          refine ae_of_all _ fun z => ?_
          have hmem_ev : ∀ᶠ k : ℕ in atTop, z ∈ symmCube n (((k + 2 : ℕ) : ℝ)) := by
            let M : ℝ := ((Finset.univ.sup fun i : Fin n => ‖z i‖₊ : ℝ≥0) : ℝ)
            obtain ⟨N, hN⟩ := exists_nat_gt (M + 1)
            filter_upwards [eventually_ge_atTop N] with k hk i _
            have hle_M : |z i| ≤ M := by
              have hnn : ‖z i‖₊ ≤ Finset.univ.sup fun j : Fin n => ‖z j‖₊ :=
                Finset.le_sup (f := fun j : Fin n => ‖z j‖₊) (Finset.mem_univ i)
              exact_mod_cast hnn
            have hk' : (N : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast hk.trans (by omega)
            exact abs_le.mp (by linarith)
          exact tendsto_const_nhds.congr' (hmem_ev.mono fun k hk => (indicator_of_mem hk K).symm)
        have hdom := tendsto_integral_filter_of_dominated_convergence (fun z => ‖K z‖)
          (Eventually.of_forall fun k =>
            hK_int.aestronglyMeasurable.indicator (measurableSet_symmCube n _))
          (Eventually.of_forall fun k => ae_of_all _ fun z => norm_indicator_le_norm_self K z)
          hK_int.norm h_ae
        refine hdom.congr fun k => ?_
        rw [integral_indicator (measurableSet_symmCube n _)]
      have hlim_ratio : Tendsto (fun k : ℕ => r k / R k) atTop (𝓝 1) := by
        have hrew : (fun k : ℕ => r k / R k) = fun k : ℕ => 1 - (((k + 2 : ℕ) : ℝ))⁻¹ := by
          ext k
          dsimp [r, R]
          have hk : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hrew]
        have hinv : Tendsto (fun k : ℕ => (((k + 2 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))
        simpa using tendsto_const_nhds.sub hinv
      have hlim_pow : Tendsto
          (fun k : ℕ => (ENNReal.ofReal (r k / R k)) ^ ((n : ℝ) / p.toReal)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (r k / R k)) atTop (𝓝 1) := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_ratio
        rw [← ENNReal.one_rpow ((n : ℝ) / p.toReal)]
        exact (ENNReal.continuous_rpow_const (y := (n : ℝ) / p.toReal)).continuousAt.tendsto.comp h1
      have hlim_prod : Tendsto (fun k : ℕ =>
          ENNReal.ofReal (∫ z in symmCube n (((k + 2 : ℕ) : ℝ)), K z) *
            (ENNReal.ofReal (r k / R k)) ^ ((n : ℝ) / p.toReal))
          atTop (𝓝 (eLpNorm K 1 volume)) := by
        have h1 : Tendsto (fun k : ℕ =>
            ENNReal.ofReal (∫ z in symmCube n (((k + 2 : ℕ) : ℝ)), K z))
            atTop (𝓝 (eLpNorm K 1 volume)) := by
          rw [hK_norm_eq]
          exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_int
        simpa [mul_one] using ENNReal.Tendsto.mul h1 (Or.inr ENNReal.one_ne_top) hlim_pow
          (Or.inl one_ne_zero)
      exact le_of_tendsto' hlim_prod hratio_le

/-- **Sharp `L^p → L^p` norm of additive convolution (`lem:9`)**: for a nonnegative integrable
kernel `K : (Fin n → ℝ) → ℝ` and `1 ≤ p ≤ ∞`, the operator norm of `addConvOp K` on `L^p(ℝⁿ)`
equals `‖K‖₁`. -/
theorem addConvOp_sharp_norm {n : ℕ} {K : (Fin n → ℝ) → ℝ}
    (hK_nonneg : ∀ x, 0 ≤ K x) (hK_int : Integrable K volume)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (⨆ (f : (Fin n → ℝ) → ℝ) (_ : AEStronglyMeasurable f volume)
      (_ : eLpNorm f p volume ≠ 0) (_ : eLpNorm f p volume ≠ ∞),
      eLpNorm (addConvOp K f) p volume / eLpNorm f p volume) = eLpNorm K 1 volume := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    rw [ENNReal.div_le_iff hf_ne0 hf_top]
    exact eLpNorm_addConvOp_le hK_int.aestronglyMeasurable hf_meas hp
  · rw [← addConvOp_sharp_norm_nonneg hK_nonneg hK_int hp]
    refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun _ =>
      iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    exact le_iSup_of_le f (le_iSup_of_le hf_meas
      (le_iSup_of_le hf_ne0 (le_iSup (fun _ => _) hf_top)))

end AdditiveConvolution

section MultiplicativeConvolution

/-- Multiplicative integral convolution operator on `(0, ∞)^n` (`Fin n → PosReal`) with respect
to the product Haar measure `multHaarPi n`,
`(mulConvOp n H f) x = ∫ y, H (y * x⁻¹) * f y ∂multHaarPi n`. -/
noncomputable def mulConvOp (n : ℕ) (H : (Fin n → PosReal) → ℝ) (f : (Fin n → PosReal) → ℝ)
    (x : Fin n → PosReal) : ℝ :=
  ∫ y, H (y * x⁻¹) * f y ∂multHaarPi n

/-- Unfolding lemma for `mulConvOp`. -/
theorem mulConvOp_def (n : ℕ) (H f : (Fin n → PosReal) → ℝ) :
    mulConvOp n H f = fun x => ∫ y, H (y * x⁻¹) * f y ∂multHaarPi n :=
  rfl

/-- Pointwise evaluation of `mulConvOp`. -/
@[simp]
theorem mulConvOp_apply (n : ℕ) (H f : (Fin n → PosReal) → ℝ) (x : Fin n → PosReal) :
    mulConvOp n H f x = ∫ y, H (y * x⁻¹) * f y ∂multHaarPi n :=
  rfl

/-- Coordinatewise exponential measurable isomorphism `(Fin n → ℝ) ≃ᵐ (Fin n → PosReal)` mapping
`(u₁, …, uₙ)` to `(exp u₁, …, exp uₙ)`. -/
noncomputable def piExpMulEquiv (n : ℕ) : (Fin n → ℝ) ≃ᵐ (Fin n → PosReal) where
  toFun u i := ⟨Real.exp (u i), Real.exp_pos (u i)⟩
  invFun x i := Real.log (x i).1
  left_inv u := by
    ext i
    exact Real.log_exp (u i)
  right_inv x := by
    ext i
    exact Real.exp_log (x i).2
  measurable_toFun := measurable_pi_iff.mpr fun i =>
    Measurable.subtype_mk (Real.measurable_exp.comp (measurable_pi_apply i))
  measurable_invFun := measurable_pi_iff.mpr fun i =>
    Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))

@[simp]
theorem piExpMulEquiv_apply (n : ℕ) (u : Fin n → ℝ) :
    piExpMulEquiv n u = fun i => ⟨Real.exp (u i), Real.exp_pos (u i)⟩ :=
  rfl

@[simp]
theorem piExpMulEquiv_symm_apply (n : ℕ) (x : Fin n → PosReal) :
    (piExpMulEquiv n).symm x = fun i => Real.log (x i).1 :=
  rfl

/-- `piExpMulEquiv n` converts vector subtraction in `ℝⁿ` into division `v * u⁻¹` in `(0, ∞)^n`. -/
theorem piExpMulEquiv_sub (n : ℕ) (v u : Fin n → ℝ) :
    piExpMulEquiv n (v - u) = piExpMulEquiv n v * (piExpMulEquiv n u)⁻¹ := by
  ext i
  exact Real.exp_sub (v i) (u i)

/-- `(piExpMulEquiv n).symm` converts `y * x⁻¹` in `(0, ∞)^n` into subtraction in `ℝⁿ`. -/
theorem piExpMulEquiv_symm_mul_inv (n : ℕ) (y x : Fin n → PosReal) :
    (piExpMulEquiv n).symm (y * x⁻¹) = (piExpMulEquiv n).symm y - (piExpMulEquiv n).symm x := by
  apply (piExpMulEquiv n).injective
  rw [piExpMulEquiv_sub, (piExpMulEquiv n).apply_symm_apply, (piExpMulEquiv n).apply_symm_apply,
    (piExpMulEquiv n).apply_symm_apply]

/-- `piExpMulEquiv n` is measure-preserving from Lebesgue measure `volume` on `Fin n → ℝ` to the
product Haar measure `multHaarPi n` on `Fin n → PosReal`. -/
theorem measurePreserving_piExpMulEquiv (n : ℕ) :
    MeasurePreserving (piExpMulEquiv n) volume (multHaarPi n) := by
  refine ⟨(piExpMulEquiv n).measurable, ?_⟩
  let _ : SigmaFinite ((volume : Measure ℝ).map
      fun t : ℝ => (⟨Real.exp t, Real.exp_pos t⟩ : PosReal)) := by
    rw [map_exp_volume_eq_multHaarPos]
    infer_instance
  rw [MeasureTheory.volume_pi, multHaarPi_def]
  have hmeas : ∀ _ : Fin n, AEMeasurable (fun t : ℝ => (⟨Real.exp t, Real.exp_pos t⟩ : PosReal))
      volume := fun _ => (Real.continuous_exp.subtype_mk _).measurable.aemeasurable
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure ℝ)) hmeas
  simp_rw [map_exp_volume_eq_multHaarPos] at hpi
  exact hpi

/-- `(piExpMulEquiv n).symm` is measure-preserving from `multHaarPi n` to `volume`. -/
theorem measurePreserving_piExpMulEquiv_symm (n : ℕ) :
    MeasurePreserving (piExpMulEquiv n).symm (multHaarPi n) volume :=
  (measurePreserving_piExpMulEquiv n).symm

/-- Conjugation identity: pulling `mulConvOp n H f` back along `piExpMulEquiv n` yields
`addConvOp (H ∘ piExpMulEquiv n) (f ∘ piExpMulEquiv n)`. -/
theorem mulConvOp_comp_piExpMulEquiv (n : ℕ) (H f : (Fin n → PosReal) → ℝ) :
    mulConvOp n H f ∘ piExpMulEquiv n =
      addConvOp (H ∘ piExpMulEquiv n) (f ∘ piExpMulEquiv n) := by
  ext u
  simp only [Function.comp_apply, mulConvOp_apply, addConvOp_apply]
  rw [← (measurePreserving_piExpMulEquiv n).integral_comp'
    (fun y => H (y * (piExpMulEquiv n u)⁻¹) * f y)]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [piExpMulEquiv_sub]

/-- Dual conjugation identity: `mulConvOp n H f` equals
`addConvOp (H ∘ piExpMulEquiv n) (f ∘ piExpMulEquiv n) ∘ (piExpMulEquiv n).symm`. -/
theorem mulConvOp_eq_comp_symm (n : ℕ) (H f : (Fin n → PosReal) → ℝ) :
    mulConvOp n H f =
      addConvOp (H ∘ piExpMulEquiv n) (f ∘ piExpMulEquiv n) ∘ (piExpMulEquiv n).symm := by
  ext x
  have hx := congr_fun (mulConvOp_comp_piExpMulEquiv n H f) ((piExpMulEquiv n).symm x)
  rw [Function.comp_apply, (piExpMulEquiv n).apply_symm_apply] at hx
  exact hx

/-- **Upper bound for multiplicative convolution (`cor:main_19`, upper bound)**: for `1 ≤ p ≤ ∞`
and measurable `H, f : (Fin n → PosReal) → ℝ`,
`‖mulConvOp n H f‖_{L^p(multHaarPi n)} ≤ ‖H‖_{L^1(multHaarPi n)} ‖f‖_{L^p(multHaarPi n)}`. -/
theorem eLpNorm_mulConvOp_le {n : ℕ} {H f : (Fin n → PosReal) → ℝ}
    (hH : AEStronglyMeasurable H (multHaarPi n)) (hf : AEStronglyMeasurable f (multHaarPi n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (mulConvOp n H f) p (multHaarPi n) ≤
      eLpNorm H 1 (multHaarPi n) * eLpNorm f p (multHaarPi n) := by
  have hmp := measurePreserving_piExpMulEquiv n
  have hH' : AEStronglyMeasurable (H ∘ piExpMulEquiv n) volume := hH.comp_measurePreserving hmp
  have hf' : AEStronglyMeasurable (f ∘ piExpMulEquiv n) volume := hf.comp_measurePreserving hmp
  have hTf : AEStronglyMeasurable (mulConvOp n H f) (multHaarPi n) := by
    rw [mulConvOp_eq_comp_symm]
    exact (aestronglyMeasurable_addConvOp hH' hf').comp_measurePreserving
      (measurePreserving_piExpMulEquiv_symm n)
  rw [← eLpNorm_comp_measurePreserving hTf hmp,
    ← eLpNorm_comp_measurePreserving hH hmp,
    ← eLpNorm_comp_measurePreserving hf hmp, mulConvOp_comp_piExpMulEquiv]
  exact eLpNorm_addConvOp_le hH' hf' hp

/-- **Sharp `L^p → L^p` norm of multiplicative convolution over nonnegative functions
(`cor:main_19`)**: for a nonnegative `multHaarPi n`-integrable kernel `H : (Fin n → PosReal) → ℝ`
and `1 ≤ p ≤ ∞`, the supremum of `‖mulConvOp n H f‖_p / ‖f‖_p` over nontrivial nonnegative
`f ∈ L^p((0, ∞)^n, multHaarPi n)` equals `‖H‖_{L^1(multHaarPi n)}`. -/
theorem mulConvOp_sharp_norm_nonneg {n : ℕ} {H : (Fin n → PosReal) → ℝ}
    (hH_nonneg : ∀ x, 0 ≤ H x) (hH_int : Integrable H (multHaarPi n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (⨆ (f : (Fin n → PosReal) → ℝ) (_ : AEStronglyMeasurable f (multHaarPi n))
      (_ : ∀ x, 0 ≤ f x) (_ : eLpNorm f p (multHaarPi n) ≠ 0)
      (_ : eLpNorm f p (multHaarPi n) ≠ ∞),
      eLpNorm (mulConvOp n H f) p (multHaarPi n) / eLpNorm f p (multHaarPi n)) =
    eLpNorm H 1 (multHaarPi n) := by
  have hmp := measurePreserving_piExpMulEquiv n
  have hmp_symm := measurePreserving_piExpMulEquiv_symm n
  have hemb := (piExpMulEquiv n).measurableEmbedding
  let K : (Fin n → ℝ) → ℝ := H ∘ piExpMulEquiv n
  have hK_nonneg : ∀ u, 0 ≤ K u := fun u => hH_nonneg _
  have hK_int : Integrable K volume := (hmp.integrable_comp_emb hemb).mpr hH_int
  have hK_norm : eLpNorm K 1 volume = eLpNorm H 1 (multHaarPi n) :=
    eLpNorm_comp_measurePreserving hH_int.aestronglyMeasurable hmp
  rw [← hK_norm, ← addConvOp_sharp_norm_nonneg hK_nonneg hK_int hp]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun hf_nn =>
      iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    let g : (Fin n → ℝ) → ℝ := f ∘ piExpMulEquiv n
    have hg_meas : AEStronglyMeasurable g volume := hf_meas.comp_measurePreserving hmp
    have hg_nn : ∀ u, 0 ≤ g u := fun u => hf_nn _
    have hg_norm : eLpNorm g p volume = eLpNorm f p (multHaarPi n) :=
      eLpNorm_comp_measurePreserving hf_meas hmp
    have hTf_meas : AEStronglyMeasurable (mulConvOp n H f) (multHaarPi n) := by
      rw [mulConvOp_eq_comp_symm]
      exact (aestronglyMeasurable_addConvOp hK_int.aestronglyMeasurable
        hg_meas).comp_measurePreserving hmp_symm
    have hTg_norm : eLpNorm (addConvOp K g) p volume =
        eLpNorm (mulConvOp n H f) p (multHaarPi n) := by
      rw [← eLpNorm_comp_measurePreserving hTf_meas hmp, mulConvOp_comp_piExpMulEquiv]
    rw [← hTg_norm, ← hg_norm]
    exact le_iSup_of_le g (le_iSup_of_le hg_meas (le_iSup_of_le hg_nn
      (le_iSup_of_le (hg_norm ▸ hf_ne0) (le_iSup (fun _ => _) (hg_norm ▸ hf_top)))))
  · refine iSup_le fun g => iSup_le fun hg_meas => iSup_le fun hg_nn =>
      iSup_le fun hg_ne0 => iSup_le fun hg_top => ?_
    let f : (Fin n → PosReal) → ℝ := g ∘ (piExpMulEquiv n).symm
    have hf_meas : AEStronglyMeasurable f (multHaarPi n) :=
      hg_meas.comp_measurePreserving hmp_symm
    have hf_nn : ∀ x, 0 ≤ f x := fun x => hg_nn _
    have hf_norm : eLpNorm f p (multHaarPi n) = eLpNorm g p volume :=
      eLpNorm_comp_measurePreserving hg_meas hmp_symm
    have hf_comp : f ∘ piExpMulEquiv n = g := by
      ext u; simp [f]
    have hTf_meas : AEStronglyMeasurable (mulConvOp n H f) (multHaarPi n) := by
      rw [mulConvOp_eq_comp_symm, hf_comp]
      exact (aestronglyMeasurable_addConvOp hK_int.aestronglyMeasurable
        hg_meas).comp_measurePreserving hmp_symm
    have hTf_norm : eLpNorm (mulConvOp n H f) p (multHaarPi n) =
        eLpNorm (addConvOp K g) p volume := by
      rw [← eLpNorm_comp_measurePreserving hTf_meas hmp, mulConvOp_comp_piExpMulEquiv, hf_comp]
    rw [← hTf_norm, ← hf_norm]
    exact le_iSup_of_le f (le_iSup_of_le hf_meas (le_iSup_of_le hf_nn
      (le_iSup_of_le (hf_norm ▸ hg_ne0) (le_iSup (fun _ => _) (hf_norm ▸ hg_top)))))

/-- **Sharp `L^p → L^p` norm of multiplicative convolution (`cor:main_19`)**: for a nonnegative
`multHaarPi n`-integrable kernel `H : (Fin n → PosReal) → ℝ` and `1 ≤ p ≤ ∞`, the operator norm
of `mulConvOp n H` on `L^p((0, ∞)^n, multHaarPi n)` equals `‖H‖_{L^1(multHaarPi n)}`. -/
theorem mulConvOp_sharp_norm {n : ℕ} {H : (Fin n → PosReal) → ℝ}
    (hH_nonneg : ∀ x, 0 ≤ H x) (hH_int : Integrable H (multHaarPi n))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (⨆ (f : (Fin n → PosReal) → ℝ) (_ : AEStronglyMeasurable f (multHaarPi n))
      (_ : eLpNorm f p (multHaarPi n) ≠ 0) (_ : eLpNorm f p (multHaarPi n) ≠ ∞),
      eLpNorm (mulConvOp n H f) p (multHaarPi n) / eLpNorm f p (multHaarPi n)) =
    eLpNorm H 1 (multHaarPi n) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    rw [ENNReal.div_le_iff hf_ne0 hf_top]
    exact eLpNorm_mulConvOp_le hH_int.aestronglyMeasurable hf_meas hp
  · rw [← mulConvOp_sharp_norm_nonneg hH_nonneg hH_int hp]
    refine iSup_le fun f => iSup_le fun hf_meas => iSup_le fun _ =>
      iSup_le fun hf_ne0 => iSup_le fun hf_top => ?_
    exact le_iSup_of_le f (le_iSup_of_le hf_meas
      (le_iSup_of_le hf_ne0 (le_iSup (fun _ => _) hf_top)))

end MultiplicativeConvolution

end Papers.arxiv_2305_09461
