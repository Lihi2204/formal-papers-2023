module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamila Dębowska, Irina L. Nizhnik,
   "Spectral analysis of self-adjoint first order differential operators with nonlocal
   potentials", arXiv:2312.15775, https://arxiv.org/abs/2312.15775, DOI:
   https://doi.org/10.1007/s11253-025-02542-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15775.IntervalResolvent

import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Characteristic Function and Spectral Theorem on a Finite Interval

Formalizes Section 6 (`paper_DN_en_05.tex` L1283–1358) of `arXiv:2312.15775v1`: `\tilde v`,
`\hat v`, ODE family `(3.3)`, `2 × 2` system `(3.8)`–`(3.9)`, `χ(λ)` (`(3.10)`), main spectral
theorem (L1348–1357), and Erratum E7 counterexamples.
-/

public section

namespace Papers.arxiv_2312_15775

noncomputable section

open Complex Filter MeasureTheory Set intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval LinearPMap Matrix Topology

/-! ### Auxiliary integral and Sobolev helpers -/

private def unitInd (v : L2Unit) : ℝ → ℂ := (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ)

private lemma unitInd_ae (v : L2Unit) : unitInd v =ᵐ[unitMeasure] (v : ℝ → ℂ) :=
  (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun _ hy ↦ indicator_of_mem hy _)

private lemma integrable_exp_mul_unitInd (v : L2Unit) (lam : ℝ) :
    Integrable (fun y : ℝ ↦ Complex.exp (I * (lam : ℂ) * (y : ℂ)) * unitInd v y) volume := by
  have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  have hv : Integrable (unitInd v) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 ((Lp.memLp v).integrable one_le_two)
  refine hv.norm.mono' ((by fun_prop : Continuous fun y : ℝ ↦
    Complex.exp (I * (lam : ℂ) * (y : ℂ))).aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, show I * (lam : ℂ) * (y : ℂ) = (((lam * y : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma exp_sub_mul_eq (lam x y : ℝ) :
    Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) =
      Complex.exp (-I * (lam : ℂ) * (x : ℂ)) * Complex.exp (I * (lam : ℂ) * (y : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; ring

private lemma star_exp_I_real (r : ℝ) :
    star (Complex.exp (I * (r : ℂ))) = Complex.exp (-I * r) := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]

private lemma intervalIntegral_unitInd_eq (v : L2Unit) (lam : ℝ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    ∫ y in (0 : ℝ)..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * unitInd v y =
      ∫ y in (0 : ℝ)..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * (v : ℝ → ℂ) y := by
  rw [intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
    rw [unitInd, indicator_of_mem (⟨hy.1, hy.2.trans_le hx.2⟩ : y ∈ Ioo (0 : ℝ) 1)]

/-! ### Integral transforms `\tilde v` (`(tildev)`) and `\hat v` (`(3.7)`) -/

/-- Exponential Fourier moment `\tilde v(λ) = ∫₀¹ e^{i λ y} v(y) dy` (`(tildev)`, L1312). -/
def unitCharTilde (v : L2Unit) (lam : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * (v : ℝ → ℂ) y

/-- Definitional unfolding of `unitCharTilde`. -/
theorem unitCharTilde_def (v : L2Unit) (lam : ℝ) : unitCharTilde v lam =
    ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * (v : ℝ → ℂ) y := by rfl

@[simp, grind =] theorem unitCharTilde_zero (lam : ℝ) : unitCharTilde 0 lam = 0 := by
  rw [unitCharTilde_def, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, MeasureTheory.integral_congr_ae (g := fun _ ↦ 0)
      (by filter_upwards [Lp.coeFn_zero ℂ 2 unitMeasure] with y hy
          rw [hy, Pi.zero_apply, mul_zero]), MeasureTheory.integral_zero]

/-- Congruence for `unitCharTilde` when `v` agrees a.e. on `(0, 1)` with `f`. -/
theorem unitCharTilde_eq_of_ae {v : L2Unit} {f : ℝ → ℂ} (hvf : (v : ℝ → ℂ) =ᵐ[unitMeasure] f)
    (lam : ℝ) :
    unitCharTilde v lam = ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * f y := by
  rw [unitCharTilde_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact MeasureTheory.integral_congr_ae (hvf.mono fun y hy ↦ by dsimp only; rw [hy])

/-- Nested Volterra quadratic transform `\hat v(λ)` (`(3.7)`, line 1322). -/
def unitCharHat (v : L2Unit) (lam : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..x,
    Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * (v : ℝ → ℂ) y) * star ((v : ℝ → ℂ) x)

/-- Definitional unfolding of `unitCharHat`. -/
theorem unitCharHat_def (v : L2Unit) (lam : ℝ) : unitCharHat v lam = ∫ x in (0 : ℝ)..1,
    (∫ y in (0 : ℝ)..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * (v : ℝ → ℂ) y) *
      star ((v : ℝ → ℂ) x) := by rfl

@[simp, grind =] theorem unitCharHat_zero (lam : ℝ) : unitCharHat 0 lam = 0 := by
  rw [unitCharHat_def, intervalIntegral.integral_of_le zero_le_one,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc, MeasureTheory.integral_congr_ae (g := fun _ ↦ 0)
      (by filter_upwards [Lp.coeFn_zero ℂ 2 unitMeasure] with x hx
          rw [hx, Pi.zero_apply, star_zero, mul_zero]), MeasureTheory.integral_zero]

/-- Congruence for `unitCharHat` when `v` agrees a.e. on `(0, 1)` with `f`. -/
theorem unitCharHat_eq_of_ae {v : L2Unit} {f : ℝ → ℂ} (hvf : (v : ℝ → ℂ) =ᵐ[unitMeasure] f)
    (lam : ℝ) :
    unitCharHat v lam = ∫ x in (0 : ℝ)..1, (∫ y in (0 : ℝ)..x,
      Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * f y) * star (f x) := by
  rw [unitCharHat_def, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine MeasureTheory.integral_congr_ae (hvf.mp ((ae_restrict_mem measurableSet_Ioo).mono
    fun x hxI hfx ↦ ?_))
  dsimp only; rw [hfx]; congr 1
  rw [intervalIntegral.integral_of_le hxI.1.le, intervalIntegral.integral_of_le hxI.1.le,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact MeasureTheory.integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo_right hxI.2.le) hvf).mono fun y hy ↦ by dsimp only; rw [hy])

/-! ### Explicit ODE solution family `(3.3)` and identities `(3.5)`–`(3.6)` -/

/-- Pointwise continuous variation-of-constants solution `(3.3)` (`paper_DN_en_05.tex` L1295). -/
def unitCharSolFun (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) (x : ℝ) : ℂ :=
  C₁ * Complex.exp (-I * (lam : ℂ) * (x : ℂ)) - C₂ * I * ∫ y in (0 : ℝ)..x,
    Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * unitInd v y

/-- Definitional unfolding of `unitCharSolFun`. -/
theorem unitCharSolFun_def (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) (x : ℝ) :
    unitCharSolFun v lam C₁ C₂ x = C₁ * Complex.exp (-I * (lam : ℂ) * (x : ℂ)) -
      C₂ * I * ∫ y in (0 : ℝ)..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) *
        (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ) y := by rfl

/-- Factored form separating `e^{-i λ x}` from the `x`-dependent integral in `unitCharSolFun`. -/
theorem unitCharSolFun_eq_factor (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) (x : ℝ) :
    unitCharSolFun v lam C₁ C₂ x = Complex.exp (-I * (lam : ℂ) * (x : ℂ)) *
      (C₁ - C₂ * I * ∫ y in (0 : ℝ)..x, Complex.exp (I * (lam : ℂ) * (y : ℂ)) *
        (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ) y) := by
  have hconst : ∫ y in (0 : ℝ)..x, Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) *
        unitInd v y = Complex.exp (-I * (lam : ℂ) * (x : ℂ)) * ∫ y in (0 : ℝ)..x,
          Complex.exp (I * (lam : ℂ) * (y : ℂ)) * unitInd v y := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [exp_sub_mul_eq, mul_assoc]
  rw [unitCharSolFun_def]; change _ = _
  rw [show (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ) = unitInd v from rfl, hconst]; ring

/-- `unitCharSolFun v lam C₁ C₂` is globally continuous on `ℝ`. -/
theorem continuous_unitCharSolFun (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    Continuous (unitCharSolFun v lam C₁ C₂) :=
  ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-I * (lam : ℂ) * (x : ℂ))).mul
    (continuous_const.sub (continuous_const.mul (intervalIntegral.continuous_primitive
      (fun _ _ ↦ (integrable_exp_mul_unitInd v lam).intervalIntegrable) 0)))).congr
    fun x ↦ (unitCharSolFun_eq_factor v lam C₁ C₂ x).symm

@[simp, grind =] theorem unitCharSolFun_zero (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitCharSolFun v lam C₁ C₂ 0 = C₁ := by rw [unitCharSolFun_eq_factor]; simp

@[simp, grind =] theorem unitCharSolFun_one (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitCharSolFun v lam C₁ C₂ 1 = C₁ * Complex.exp (-I * (lam : ℂ)) -
      C₂ * I * Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam := by
  have hint : ∫ y in (0 : ℝ)..1, Complex.exp (I * (lam : ℂ) * (y : ℂ)) * unitInd v y =
      unitCharTilde v lam := by
    rw [unitCharTilde_def, intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact MeasureTheory.integral_congr_ae ((unitInd_ae v).mono fun y hy ↦ by dsimp only; rw [hy])
  rw [unitCharSolFun_eq_factor, Complex.ofReal_one, mul_one,
    show (Ioo (0 : ℝ) 1).indicator (v : ℝ → ℂ) = unitInd v from rfl, hint]; ring

/-- On `[0, 1]`, `unitCharSolFun` coincides with the un-indicatored integral `(3.3)`. -/
theorem unitCharSolFun_eq_on_Icc (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    unitCharSolFun v lam C₁ C₂ x = C₁ * Complex.exp (-I * (lam : ℂ) * (x : ℂ)) -
      C₂ * I * ∫ y in (0 : ℝ)..x,
        Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * (v : ℝ → ℂ) y := by
  rw [unitCharSolFun_def]; congr 2; exact intervalIntegral_unitInd_eq v lam hx

/-- Explicit ODE solution `(3.3)` lifted to `L²((0, 1); ℂ)`. -/
def unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) : L2Unit :=
  (unitMemLp_of_continuousOn (continuous_unitCharSolFun v lam C₁ C₂).continuousOn).toLp
    (unitCharSolFun v lam C₁ C₂)

/-- Almost-everywhere agreement of `unitCharSol v lam C₁ C₂` with `unitCharSolFun v lam C₁ C₂`. -/
theorem coeFn_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    (unitCharSol v lam C₁ C₂ : ℝ → ℂ) =ᵐ[unitMeasure] unitCharSolFun v lam C₁ C₂ :=
  (unitMemLp_of_continuousOn (continuous_unitCharSolFun v lam C₁ C₂).continuousOn).coeFn_toLp

@[simp, grind =] theorem unitCharSol_zero (v : L2Unit) (lam : ℝ) : unitCharSol v lam 0 0 = 0 :=
  Lp.ext (by
    filter_upwards [coeFn_unitCharSol v lam 0 0, Lp.coeFn_zero ℂ 2 unitMeasure] with x hx hz
    rw [hx, hz, Pi.zero_apply, unitCharSolFun_eq_factor]; simp)

/-- Additivity of `unitCharSol` in the coefficient pair `(C₁, C₂)`. -/
theorem unitCharSol_add (v : L2Unit) (lam : ℝ) (C₁ C₂ D₁ D₂ : ℂ) :
    unitCharSol v lam (C₁ + D₁) (C₂ + D₂) =
      unitCharSol v lam C₁ C₂ + unitCharSol v lam D₁ D₂ :=
  Lp.ext (by
    filter_upwards [coeFn_unitCharSol v lam (C₁ + D₁) (C₂ + D₂),
      Lp.coeFn_add (unitCharSol v lam C₁ C₂) (unitCharSol v lam D₁ D₂),
      coeFn_unitCharSol v lam C₁ C₂, coeFn_unitCharSol v lam D₁ D₂] with x h1 hadd h2 h3
    rw [h1, hadd, Pi.add_apply, h2, h3]; simp only [unitCharSolFun_eq_factor]; ring)

/-- Homogeneity of `unitCharSol` in the coefficient pair `(C₁, C₂)`. -/
theorem unitCharSol_smul (v : L2Unit) (lam : ℝ) (c C₁ C₂ : ℂ) :
    unitCharSol v lam (c * C₁) (c * C₂) = c • unitCharSol v lam C₁ C₂ :=
  Lp.ext (by
    filter_upwards [coeFn_unitCharSol v lam (c * C₁) (c * C₂),
      Lp.coeFn_smul c (unitCharSol v lam C₁ C₂), coeFn_unitCharSol v lam C₁ C₂] with x h1 hsm h2
    rw [h1, hsm, Pi.smul_apply, smul_eq_mul, h2]; simp only [unitCharSolFun_eq_factor]; ring)

private lemma hasWeakLineDerivOn_unitCharSolFun (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (unitCharSolFun v lam C₁ C₂)
      (fun x ↦ -I * ((lam : ℂ) * unitCharSolFun v lam C₁ C₂ x + C₂ * unitInd v x)) 1 := by
  let g : ℝ → ℂ := fun y ↦ Complex.exp (I * (lam : ℂ) * (y : ℂ)) * unitInd v y
  let H : ℝ → ℂ := fun x ↦ C₁ - C₂ * I * ∫ y in (0 : ℝ)..x, g y
  have hH : TauCeti.HasWeakLineDerivOn volume unitOpens H (fun x ↦ -(C₂ * I * g x)) 1 :=
    ((TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := unitOpens) (v := (1 : ℝ)) C₁).sub
      ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left (a := 0) (b := 1)
        (integrable_exp_mul_unitInd v lam).integrableOn).clm_comp
        ((ContinuousLinearMap.mul ℝ ℂ) (C₂ * I)))).congr_ae_deriv
      (Eventually.of_forall fun x ↦ by change (0 : ℂ) - C₂ * I * g x = _; ring)
  let c : ℝ → ℝ := fun x ↦ Real.cos (lam * x)
  let s : ℝ → ℝ := fun x ↦ -Real.sin (lam * x)
  have hc : ContDiff ℝ ∞ c := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ ∞ s := (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).neg
  have hexp (x : ℝ) : Complex.exp (-I * (lam : ℂ) * (x : ℂ)) = (c x : ℂ) + (s x : ℂ) * I := by
    rw [show -I * (lam : ℂ) * (x : ℂ) = (-((lam * x : ℝ) : ℂ)) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; simp [c, s, mul_comm]
  refine (((hH.contDiff_smul hc).add ((hH.clm_comp
      ((ContinuousLinearMap.mul ℝ ℂ) I)).contDiff_smul hs)).congr_ae
      (Eventually.of_forall fun x ↦ ?_)).congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
  · dsimp only [Pi.add_apply]; rw [unitCharSolFun_eq_factor, hexp]
    change (c x : ℂ) * H x + (s x : ℂ) * (I * H x) = ((c x : ℂ) + (s x : ℂ) * I) * H x; ring
  · have hc_hd : HasDerivAt c (-Real.sin (lam * x) * lam) x := by
      simpa using ((hasDerivAt_id' x).const_mul lam).cos
    have hs_hd : HasDerivAt s (-(Real.cos (lam * x) * lam)) x := by
      simpa using ((hasDerivAt_id' x).const_mul lam).sin.fun_neg
    dsimp only [Pi.add_apply]; rw [hc_hd.hasFDerivAt.fderiv, hs_hd.hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, Complex.real_smul,
      ContinuousLinearMap.mul_apply']
    have hsc : Complex.exp (I * (lam : ℂ) * (x : ℂ)) * ((c x : ℂ) + (s x : ℂ) * I) = 1 := by
      rw [← hexp, ← Complex.exp_add]; ring_nf; simp
    rw [show unitCharSolFun v lam C₁ C₂ x = ((c x : ℂ) + (s x : ℂ) * I) * H x by
      rw [unitCharSolFun_eq_factor, hexp]; rfl]
    dsimp only [c, s] at hsc; simp only [Complex.ofReal_neg] at hsc
    dsimp only [g, c, s]; simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination -(C₂ * I * unitInd v x) * hsc -
      (lam : ℂ) * (Real.sin (lam * x) : ℂ) * H x * Complex.I_mul_I

private lemma hasWeakLineDerivOn_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) unitOpens (⇑(unitCharSol v lam C₁ C₂))
      (⇑(-I • ((lam : ℂ) • unitCharSol v lam C₁ C₂ + C₂ • v))) 1 := by
  refine ((hasWeakLineDerivOn_unitCharSolFun v lam C₁ C₂).congr_ae
    (coeFn_unitCharSol v lam C₁ C₂).symm).congr_ae_deriv ?_
  filter_upwards [Lp.coeFn_smul (-I) ((lam : ℂ) • unitCharSol v lam C₁ C₂ + C₂ • v),
    Lp.coeFn_add ((lam : ℂ) • unitCharSol v lam C₁ C₂) (C₂ • v),
    Lp.coeFn_smul (lam : ℂ) (unitCharSol v lam C₁ C₂), Lp.coeFn_smul C₂ v,
    coeFn_unitCharSol v lam C₁ C₂, unitInd_ae v] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, h5, h6]

/-- Every `unitCharSol v lam C₁ C₂` belongs to `H¹(0, 1)`. -/
theorem unitCharSol_mem_h1Unit (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitCharSol v lam C₁ C₂ ∈ h1UnitSubmodule :=
  mem_h1UnitSubmodule_iff.2 (isInH1Unit_iff.2 ⟨_, hasWeakLineDerivOn_unitCharSol v lam C₁ C₂⟩)

/-- Differential equation `(3.1)` for `unitCharSol`: `i ψ' = λ ψ + C₂ v`. -/
theorem unitWeakDeriv_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    I • unitWeakDeriv ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ =
      (lam : ℂ) • unitCharSol v lam C₁ C₂ + C₂ • v := by
  rw [unitWeakDeriv_eq_of_hasWeakLineDerivOn (hasWeakLineDerivOn_unitCharSol v lam C₁ C₂),
    smul_smul, show I * (-I) = 1 by simp, one_smul]

/-- Left endpoint trace of `unitCharSol v lam C₁ C₂`: `ψ(0) = C₁`. -/
theorem unitTrace0_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitTrace0 ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ = C₁ := by
  rw [unitTrace0_eq_of_continuousOn_ae_eq _ (continuous_unitCharSolFun v lam C₁ C₂).continuousOn
    (coeFn_unitCharSol v lam C₁ C₂), unitCharSolFun_zero]

/-- Right endpoint trace of `unitCharSol`: `ψ(1) = C₁ e^{-i λ} - i C₂ e^{-i λ} \tilde v(λ)`. -/
theorem unitTrace1_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitTrace1 ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ =
      C₁ * Complex.exp (-I * (lam : ℂ)) -
        C₂ * I * Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam := by
  rw [unitTrace1_eq_of_continuousOn_ae_eq _ (continuous_unitCharSolFun v lam C₁ C₂).continuousOn
    (coeFn_unitCharSol v lam C₁ C₂), unitCharSolFun_one]

/-- **Equation `(3.5)`** (`paper_DN_en_05.tex` L1308): domain condition `(3.2)` for `(3.3)`. -/
theorem unitCharSol_boundary_iff (v : L2Unit) (α : ℝ) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitCharSol v lam C₁ C₂ ∈ (unitNonlocalOp v 0 α).domain ↔
      C₁ * (Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ))) -
          C₂ * I * Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam =
        -I * Complex.exp (I * (α : ℂ)) * ⟪v, unitCharSol v lam C₁ C₂⟫_ℂ := by
  rw [mem_unitNonlocalOp_domain_iff]
  refine ⟨fun ⟨h1, hbc⟩ ↦ ?_, fun heq ↦ ⟨unitCharSol_mem_h1Unit v lam C₁ C₂, ?_⟩⟩
  · rw [show (⟨unitCharSol v lam C₁ C₂, h1⟩ : h1UnitSubmodule) =
        ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ from rfl,
      unitTrace0_unitCharSol, unitTrace1_unitCharSol, inner_zero_left] at hbc
    linear_combination hbc
  · rw [unitTrace0_unitCharSol, unitTrace1_unitCharSol, inner_zero_left]; linear_combination heq

/-- **Equation `(3.6)`** (`paper_DN_en_05.tex` L1318): `⟨ψ, v⟩ = C₁ \tilde v^* - i C₂ \hat v`. -/
theorem inner_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    ⟪v, unitCharSol v lam C₁ C₂⟫_ℂ =
      C₁ * star (unitCharTilde v lam) - C₂ * I * unitCharHat v lam := by
  rw [← unitIntegral_mul_star_eq_inner]
  let G : ℝ → ℂ := fun x ↦ ∫ y in (0 : ℝ)..x,
    Complex.exp (-I * (lam : ℂ) * ((x : ℂ) - (y : ℂ))) * unitInd v y
  have hG_cont : Continuous G := (continuous_unitCharSolFun v lam 0 I).congr fun x ↦ by
    rw [unitCharSolFun_def]
    exact show (0 : ℂ) * _ - I * I * G x = G x by linear_combination -G x * Complex.I_sq
  have hint_mul {h : ℝ → ℂ} (hh : Continuous h) (c : ℂ) :
      IntervalIntegrable (fun x : ℝ ↦ c * (h x * star ((v : ℝ → ℂ) x))) volume 0 1 :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((unitMemLp_of_continuousOn hh.continuousOn).integrable_mul (Lp.memLp v).star)).const_mul c
  rw [show ∫ x in (0 : ℝ)..1, (unitCharSol v lam C₁ C₂ : ℝ → ℂ) x * star ((v : ℝ → ℂ) x) =
      ∫ x in (0 : ℝ)..1, (C₁ * (Complex.exp (-I * (lam : ℂ) * (x : ℂ)) * star ((v : ℝ → ℂ) x)) -
        (C₂ * I) * (G x * star ((v : ℝ → ℂ) x))) by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_unitCharSol v lam C₁ C₂] with x hx
    rw [hx, unitCharSolFun_def]; dsimp only [G, unitInd]; ring,
    intervalIntegral.integral_sub (hint_mul (by fun_prop) C₁) (hint_mul hG_cont _),
    show ∫ x in (0 : ℝ)..1, C₁ * (Complex.exp (-I * (lam : ℂ) * (x : ℂ)) *
        star ((v : ℝ → ℂ) x)) = C₁ * star (unitCharTilde v lam) by
      rw [intervalIntegral.integral_const_mul, unitCharTilde_def,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        Complex.star_def, ← integral_conj]
      refine congrArg (C₁ * ·) (MeasureTheory.integral_congr_ae (Eventually.of_forall fun x ↦ ?_))
      dsimp only; rw [← Complex.star_def, star_mul,
        show I * (lam : ℂ) * (x : ℂ) = I * ((lam * x : ℝ) : ℂ) by push_cast; ring,
        star_exp_I_real, mul_comm (star ((v : ℝ → ℂ) x))]; push_cast; rw [← mul_assoc],
    show ∫ x in (0 : ℝ)..1, (C₂ * I) * (G x * star ((v : ℝ → ℂ) x)) =
        C₂ * I * unitCharHat v lam by
      rw [intervalIntegral.integral_const_mul, unitCharHat_def,
        intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact congrArg (C₂ * I * ·) (setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
        dsimp only [G]; rw [intervalIntegral_unitInd_eq v lam (Ioo_subset_Icc_self hx)])]

/-- Action of `unitMaxOp v 0` on `unitCharSol v lam C₁ C₂`. -/
theorem unitMaxOp_unitCharSol (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitMaxOp v 0 ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ =
      (lam : ℂ) • unitCharSol v lam C₁ C₂ +
        (C₂ + unitPsi1 v ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩) • v := by
  rw [unitMaxOp_eq_unitPsi, unitPsi2_zero, smul_zero, add_zero, unitWeakDeriv_unitCharSol]; module

/-! ### General ODE uniqueness `(3.1)` ↔ `(3.3)` + `(3.4)` -/

/-- General ODE characterization on `(0, 1)` (`(3.1)` ↔ `(3.3)` + `(3.4)`):
`ψ ∈ H¹(0, 1)` satisfies `A(v, 0) ψ = λ ψ` iff `ψ = unitCharSol v lam (ψ(0)) (-unitPsi1 v ψ)`. -/
theorem unitMaxOp_eq_smul_iff (v : L2Unit) (lam : ℝ) (ψ : h1UnitSubmodule) :
    unitMaxOp v 0 ψ = (lam : ℂ) • (ψ : L2Unit) ↔
      (ψ : L2Unit) = unitCharSol v lam (unitTrace0 ψ) (-unitPsi1 v ψ) := by
  let C₂ : ℂ := -unitPsi1 v ψ
  let φ : h1UnitSubmodule :=
    ⟨unitCharSol v lam (unitTrace0 ψ) C₂, unitCharSol_mem_h1Unit v lam (unitTrace0 ψ) C₂⟩
  refine ⟨fun hmax ↦ ?_, fun hψeq ↦ ?_⟩
  · have hψ_wd : I • unitWeakDeriv ψ = (lam : ℂ) • (ψ : L2Unit) + C₂ • v := by
      rw [unitMaxOp_eq_unitPsi, unitPsi2_zero, smul_zero, add_zero] at hmax
      dsimp only [C₂]; linear_combination (norm := module) hmax
    let w : h1UnitSubmodule := ψ - φ
    have hw_wd : I • unitWeakDeriv w = (lam : ℂ) • (w : L2Unit) := by
      dsimp only [w]; rw [map_sub, smul_sub, hψ_wd, unitWeakDeriv_unitCharSol, Submodule.coe_sub,
        smul_sub]; module
    refine sub_eq_zero.1 (Lp.ext ?_)
    change (⇑(w : L2Unit) : ℝ → ℂ) =ᵐ[unitMeasure] (⇑(0 : L2Unit) : ℝ → ℂ)
    filter_upwards [unitRep_ae_eq w, Lp.coeFn_zero ℂ 2 unitMeasure,
      ae_restrict_mem measurableSet_Ioo] with t ht hz hIoo
    rw [← ht, unitRep_eq_mul_exp_of_weakDeriv_eq hw_wd hIoo.1.le hIoo.2.le,
      show unitTrace0 w = 0 by dsimp only [w]; rw [map_sub, unitTrace0_unitCharSol, sub_self],
      zero_mul, hz, Pi.zero_apply]
  · have hsub : ψ = φ := Subtype.ext hψeq
    rw [hsub, unitMaxOp_unitCharSol, congrArg (unitPsi1 v) hsub.symm]
    dsimp only [C₂]; rw [neg_add_cancel, zero_smul, add_zero]

/-! ### Characteristic matrix `(3.8)`–`(3.9)` and characteristic function `χ(λ)` (`(3.10)`) -/

/-- Repaired `2 × 2` homogeneous matrix for `(3.8)`–`(3.9)` (`2 - \hat v` in row 1). -/
def unitCharMatrix (v : L2Unit) (α : ℝ) (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
        I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam),
      -I * (Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam +
        I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam);
     2 * I + star (unitCharTilde v lam), I * (2 - unitCharHat v lam)]

/-- Definitional unfolding of `unitCharMatrix`. -/
theorem unitCharMatrix_def (v : L2Unit) (α : ℝ) (lam : ℝ) : unitCharMatrix v α lam =
    !![Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
          I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam),
        -I * (Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam +
          I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam);
       2 * I + star (unitCharTilde v lam), I * (2 - unitCharHat v lam)] := by rfl

/-- Repaired characteristic function `χ(λ)` (`(3.10)`, line 1345). -/
def unitCharFun (v : L2Unit) (α : ℝ) (lam : ℝ) : ℂ :=
  I * (2 * I + star (unitCharTilde v lam)) * (Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam +
      I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam) +
    I * (2 - unitCharHat v lam) * (Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
      I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam))

/-- Definitional unfolding of `unitCharFun`. -/
theorem unitCharFun_def (v : L2Unit) (α : ℝ) (lam : ℝ) : unitCharFun v α lam =
    I * (2 * I + star (unitCharTilde v lam)) *
        (Complex.exp (-I * (lam : ℂ)) * unitCharTilde v lam +
          I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam) +
      I * (2 - unitCharHat v lam) * (Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
        I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam)) := by rfl

/-- The determinant of `unitCharMatrix v α lam` equals `unitCharFun v α lam`. -/
theorem det_unitCharMatrix_eq_unitCharFun (v : L2Unit) (α : ℝ) (lam : ℝ) :
    (unitCharMatrix v α lam).det = unitCharFun v α lam := by
  rw [unitCharMatrix_def, unitCharFun_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Boundary condition `(3.2)` for `unitCharSol v lam C₁ C₂` is equivalent to row 0 (`(3.8)`). -/
theorem unitCharSol_row0_iff (v : L2Unit) (α : ℝ) (lam : ℝ) (C₁ C₂ : ℂ) :
    unitCharSol v lam C₁ C₂ ∈ (unitNonlocalOp v 0 α).domain ↔
      (unitCharMatrix v α lam *ᵥ ![C₁, C₂]) 0 = 0 := by
  rw [unitCharSol_boundary_iff, inner_unitCharSol, ← sub_eq_zero]
  convert Iff.rfl using 2; rw [unitCharMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring

/-- Relation `(3.4)` (`C₂ = -unitPsi1 v ψ`) is equivalent to repaired row 1 (`(3.9)`). -/
theorem unitCharSol_row1_iff (v : L2Unit) (α : ℝ) (lam : ℝ) (C₁ C₂ : ℂ) :
    C₂ = -unitPsi1 v ⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ ↔
      (unitCharMatrix v α lam *ᵥ ![C₁, C₂]) 1 = 0 := by
  rw [unitPsi1_def, unitTrace0_unitCharSol, inner_unitCharSol, eq_neg_iff_add_eq_zero,
    ← mul_eq_zero_iff_left (mul_ne_zero two_ne_zero I_ne_zero)]
  convert Iff.rfl using 2; rw [unitCharMatrix_def]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  field_simp; ring_nf; rw [hI3, hI2]; ring

/-- Under `(3.9)`, `unitCharSol v lam C₁ C₂ = 0 ↔ C₁ = 0 ∧ C₂ = 0` (even when `v = 0`). -/
theorem unitCharSol_eq_zero_iff_of_row1 (v : L2Unit) (α : ℝ) (lam : ℝ) {C₁ C₂ : ℂ}
    (hrow1 : (unitCharMatrix v α lam *ᵥ ![C₁, C₂]) 1 = 0) :
    unitCharSol v lam C₁ C₂ = 0 ↔ C₁ = 0 ∧ C₂ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ by rw [h1, h2, unitCharSol_zero]⟩
  have hsub : (⟨unitCharSol v lam C₁ C₂, unitCharSol_mem_h1Unit v lam C₁ C₂⟩ :
      h1UnitSubmodule) = 0 := Subtype.ext h0
  exact ⟨by rw [← unitTrace0_unitCharSol v lam C₁ C₂, hsub, map_zero],
    by rw [(unitCharSol_row1_iff v α lam C₁ C₂).2 hrow1, hsub, map_zero, neg_zero]⟩

/-! ### Main spectral theorem, eigenfunctions, and multiplicity (lines 1348–1357) -/

private lemma fin_two_vec_eq (c : Fin 2 → ℂ) : ![c 0, c 1] = c := by ext i; fin_cases i <;> rfl

/-- Linear isomorphism between `{c | unitCharMatrix v α lam *ᵥ c = 0}` and the `λ`-eigenspace
`ker ((unitNonlocalOp v 0 α).smulSub lam)` via `c ↦ unitCharSol v lam (c 0) (c 1)`. -/
def unitCharKernelEquiv (v : L2Unit) (α : ℝ) (lam : ℝ) :
    LinearMap.ker (unitCharMatrix v α lam).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker ((unitNonlocalOp v 0 α).smulSub (lam : ℂ)) := by
  have hmul (c : LinearMap.ker (unitCharMatrix v α lam).mulVecLin) :
      unitCharMatrix v α lam *ᵥ ![c.1 0, c.1 1] = 0 := by
    rw [fin_two_vec_eq, ← Matrix.mulVecLin_apply]; exact LinearMap.mem_ker.1 c.2
  have hdom (c : LinearMap.ker (unitCharMatrix v α lam).mulVecLin) :
      unitCharSol v lam (c.1 0) (c.1 1) ∈ (unitNonlocalOp v 0 α).domain :=
    (unitCharSol_row0_iff v α lam (c.1 0) (c.1 1)).2 (congrFun (hmul c) 0)
  have hker (c : LinearMap.ker (unitCharMatrix v α lam).mulVecLin) :
      ⟨unitCharSol v lam (c.1 0) (c.1 1), hdom c⟩ ∈
        LinearMap.ker ((unitNonlocalOp v 0 α).smulSub (lam : ℂ)) := by
    have hpsi := (unitCharSol_row1_iff v α lam (c.1 0) (c.1 1)).2 (congrFun (hmul c) 1)
    rw [LinearMap.mem_ker, LinearPMap.smulSub_apply, sub_eq_zero,
      unitNonlocalOp_apply _ (unitCharSol_mem_h1Unit v lam (c.1 0) (c.1 1)),
      unitMaxOp_unitCharSol, show c.1 1 + unitPsi1 v ⟨unitCharSol v lam (c.1 0) (c.1 1), _⟩ = 0
        by linear_combination hpsi, zero_smul, add_zero]
  refine LinearEquiv.ofBijective {
      toFun := fun c ↦ ⟨⟨unitCharSol v lam (c.1 0) (c.1 1), hdom c⟩, hker c⟩
      map_add' := fun _ _ ↦ Subtype.ext (Subtype.ext (unitCharSol_add _ _ _ _ _ _))
      map_smul' := fun _ _ ↦ Subtype.ext (Subtype.ext (unitCharSol_smul _ _ _ _ _)) }
    ⟨(injective_iff_map_eq_zero _).2 fun c hc0 ↦ ?_, fun ψ ↦ ?_⟩
  · obtain ⟨h0, h1⟩ := (unitCharSol_eq_zero_iff_of_row1 v α lam (congrFun (hmul c) 1)).1
      (congrArg (fun x ↦ (x.1 : L2Unit)) hc0)
    exact Subtype.ext (funext fun i ↦ by fin_cases i <;> [exact h0; exact h1])
  · have h1 := unitNonlocalOp_domain_le_h1 v 0 α ψ.1.2
    let ψH : h1UnitSubmodule := ⟨(ψ.1 : L2Unit), h1⟩
    let c : Fin 2 → ℂ := ![unitTrace0 ψH, -unitPsi1 v ψH]
    have hψ_eq : (ψ.1 : L2Unit) = unitCharSol v lam (c 0) (c 1) :=
      (unitMaxOp_eq_smul_iff v lam ψH).1 (by
        have hk := LinearMap.mem_ker.1 ψ.2
        rw [LinearPMap.smulSub_apply, sub_eq_zero] at hk; rw [← unitNonlocalOp_apply ψ.1 h1, hk])
    refine ⟨⟨c, ?_⟩, Subtype.ext (Subtype.ext hψ_eq.symm)⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← fin_two_vec_eq c]
    ext i; fin_cases i <;> dsimp
    · rw [← unitCharSol_row0_iff, ← hψ_eq]; exact ψ.1.2
    · rw [← unitCharSol_row1_iff, show (⟨unitCharSol v lam (c 0) (c 1),
        unitCharSol_mem_h1Unit v lam (c 0) (c 1)⟩ : h1UnitSubmodule) = ψH from
        Subtype.ext hψ_eq.symm]; rfl

@[simp, grind =] theorem unitCharKernelEquiv_apply (v : L2Unit) (α : ℝ) (lam : ℝ)
    (c : LinearMap.ker (unitCharMatrix v α lam).mulVecLin) :
    ((unitCharKernelEquiv v α lam c : (unitNonlocalOp v 0 α).domain) : L2Unit) =
      unitCharSol v lam (c.1 0) (c.1 1) := by rfl

/-- Geometric multiplicity of `lam` equals the nullity of `unitCharMatrix v α lam`. -/
theorem finrank_ker_smulSub_unitNonlocalOp_zero (v : L2Unit) (α : ℝ) (lam : ℝ) :
    Module.finrank ℂ (LinearMap.ker ((unitNonlocalOp v 0 α).smulSub (lam : ℂ))) =
      Module.finrank ℂ (LinearMap.ker (unitCharMatrix v α lam).mulVecLin) :=
  (unitCharKernelEquiv v α lam).symm.finrank_eq

/-- **Main Theorem (lines 1348–1357, eigenfunctions)**: `ψ` is a `λ`-eigenfunction of
`A(v, 0, α)` iff `ψ = unitCharSol v lam C₁ C₂` for a nontrivial solution of `(3.8)`–`(3.9)`. -/
theorem eigenfun_unitNonlocalOp_zero_iff (v : L2Unit) (α : ℝ) (lam : ℝ) (ψ : L2Unit) :
    (∃ hdom : ψ ∈ (unitNonlocalOp v 0 α).domain,
        ψ ≠ 0 ∧ unitNonlocalOp v 0 α ⟨ψ, hdom⟩ = (lam : ℂ) • ψ) ↔
      ∃ C₁ C₂ : ℂ, (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧ unitCharMatrix v α lam *ᵥ ![C₁, C₂] = 0 ∧
        ψ = unitCharSol v lam C₁ C₂ := by
  constructor
  · rintro ⟨hdom, hne, heig⟩
    obtain ⟨c, hc⟩ := (unitCharKernelEquiv v α lam).surjective ⟨⟨ψ, hdom⟩,
      LinearMap.mem_ker.2 (by rw [LinearPMap.smulSub_apply, sub_eq_zero, heig])⟩
    have hc_val : unitCharSol v lam (c.1 0) (c.1 1) = ψ := congrArg (fun x ↦ (x.1 : L2Unit)) hc
    refine ⟨c.1 0, c.1 1, ?_, by
      rw [fin_two_vec_eq, ← Matrix.mulVecLin_apply]; exact LinearMap.mem_ker.1 c.2, hc_val.symm⟩
    by_contra h0; rw [not_or, not_ne_iff, not_ne_iff] at h0
    exact hne (by rw [← hc_val, h0.1, h0.2, unitCharSol_zero])
  · rintro ⟨C₁, C₂, hne, hmul, rfl⟩
    let x := unitCharKernelEquiv v α lam
      ⟨![C₁, C₂], LinearMap.mem_ker.2 (by rw [Matrix.mulVecLin_apply]; exact hmul)⟩
    refine ⟨x.1.2, fun h0 ↦ ?_, by
      have hk := LinearMap.mem_ker.1 x.2; rw [LinearPMap.smulSub_apply, sub_eq_zero] at hk
      exact hk.symm⟩
    have h00 := (unitCharSol_eq_zero_iff_of_row1 v α lam (congrFun hmul 1)).1 h0
    exact hne.elim (fun h ↦ h h00.1) (fun h ↦ h h00.2)

/-- **Main Theorem (lines 1348–1357, eigenvalues)**: `λ ∈ ℝ` is an eigenvalue iff `χ(λ) = 0`. -/
theorem mem_pointSpectrum_unitNonlocalOp_zero_iff (v : L2Unit) (α : ℝ) (lam : ℝ) :
    (lam : ℂ) ∈ (unitNonlocalOp v 0 α).pointSpectrum ↔ unitCharFun v α lam = 0 := by
  rw [LinearPMap.mem_pointSpectrum_iff, ← det_unitCharMatrix_eq_unitCharFun,
    ← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨⟨ψ, hdom⟩, hne, heig⟩
    obtain ⟨C₁, C₂, hcn, hmul, _⟩ :=
      (eigenfun_unitNonlocalOp_zero_iff v α lam ψ).1 ⟨hdom, hne, heig⟩
    exact ⟨![C₁, C₂],
      fun h0 ↦ hcn.elim (fun h ↦ h (congrFun h0 0)) (fun h ↦ h (congrFun h0 1)), hmul⟩
  · rintro ⟨c, hc_ne, hmul⟩
    have hcn : c 0 ≠ 0 ∨ c 1 ≠ 0 := by
      by_contra h0; rw [not_or, not_ne_iff, not_ne_iff] at h0
      exact hc_ne (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
    rw [← fin_two_vec_eq c] at hmul
    obtain ⟨hdom, hne, heig⟩ := (eigenfun_unitNonlocalOp_zero_iff v α lam _).2
      ⟨c 0, c 1, hcn, hmul, rfl⟩
    exact ⟨⟨_, hdom⟩, hne, heig⟩

/-- Every spectral value of `A(v, 0, α)` is an eigenvalue: `σ_p(A(v, 0, α)) = σ(A(v, 0, α))`. -/
theorem pointSpectrum_unitNonlocalOp_zero_eq_spectrum (v : L2Unit) (α : ℝ) :
    (unitNonlocalOp v 0 α).pointSpectrum = (unitNonlocalOp v 0 α).spectrum := by
  refine Subset.antisymm (LinearPMap.pointSpectrum_subset_spectrum _) ?_
  rw [← (LinearPMap.discreteSpectrum_union_nonDiscreteSpectrum (unitNonlocalOp v 0 α)),
    nonDiscreteSpectrum_unitNonlocalOp_eq_empty, Set.union_empty]
  exact LinearPMap.discreteSpectrum_subset_pointSpectrum _

/-- **Main Theorem (full spectrum)**: `σ(A(v, 0, α)) = {λ : ℝ | χ(λ) = 0}`. -/
theorem spectrum_unitNonlocalOp_zero_eq (v : L2Unit) (α : ℝ) :
    (unitNonlocalOp v 0 α).spectrum =
      {z : ℂ | ∃ lam : ℝ, z = (lam : ℂ) ∧ unitCharFun v α lam = 0} := by
  ext z; rw [← pointSpectrum_unitNonlocalOp_zero_eq_spectrum]
  refine ⟨fun hz ↦ ?_,
    fun ⟨lam, hz, hχ⟩ ↦ hz ▸ (mem_pointSpectrum_unitNonlocalOp_zero_iff _ _ _).2 hχ⟩
  have him : z.im = 0 := by
    simpa using (isSelfAdjoint_unitNonlocalOp v 0 α).spectrum_subset_im_eq_zero
      (LinearPMap.pointSpectrum_subset_spectrum _ hz)
  have hz_re : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
  exact ⟨z.re, hz_re, (mem_pointSpectrum_unitNonlocalOp_zero_iff v α z.re).1 (hz_re ▸ hz)⟩

/-- **Main Theorem (point spectrum)**: `σ_p(A(v, 0, α)) = {λ : ℝ | χ(λ) = 0}`. -/
theorem pointSpectrum_unitNonlocalOp_zero_eq (v : L2Unit) (α : ℝ) :
    (unitNonlocalOp v 0 α).pointSpectrum =
      {z : ℂ | ∃ lam : ℝ, z = (lam : ℂ) ∧ unitCharFun v α lam = 0} := by
  rw [pointSpectrum_unitNonlocalOp_zero_eq_spectrum, spectrum_unitNonlocalOp_zero_eq]

/-- Real spectral membership criterion for `A(v, 0, α)`. -/
theorem mem_spectrum_unitNonlocalOp_zero_iff (v : L2Unit) (α : ℝ) (lam : ℝ) :
    (lam : ℂ) ∈ (unitNonlocalOp v 0 α).spectrum ↔ unitCharFun v α lam = 0 := by
  rw [← pointSpectrum_unitNonlocalOp_zero_eq_spectrum, mem_pointSpectrum_unitNonlocalOp_zero_iff]

/-- Single-potential alias for `unitSingleOp v α` point-spectrum membership. -/
theorem mem_pointSpectrum_unitSingleOp_iff (v : L2Unit) (α : ℝ) (lam : ℝ) :
    (lam : ℂ) ∈ (unitSingleOp v α).pointSpectrum ↔ unitCharFun v α lam = 0 := by
  rw [unitSingleOp_eq_unitNonlocalOp_zero, mem_pointSpectrum_unitNonlocalOp_zero_iff]

/-- Single-potential alias of `spectrum_unitNonlocalOp_zero_eq` for `unitSingleOp v α`. -/
theorem spectrum_unitSingleOp_eq (v : L2Unit) (α : ℝ) :
    (unitSingleOp v α).spectrum = {z : ℂ | ∃ lam : ℝ, z = (lam : ℂ) ∧ unitCharFun v α lam = 0} :=
  by rw [unitSingleOp_eq_unitNonlocalOp_zero, spectrum_unitNonlocalOp_zero_eq]

/-- Single-potential alias of `pointSpectrum_unitNonlocalOp_zero_eq` for `unitSingleOp v α`. -/
theorem pointSpectrum_unitSingleOp_eq (v : L2Unit) (α : ℝ) :
    (unitSingleOp v α).pointSpectrum =
      {z : ℂ | ∃ lam : ℝ, z = (lam : ℂ) ∧ unitCharFun v α lam = 0} := by
  rw [unitSingleOp_eq_unitNonlocalOp_zero, pointSpectrum_unitNonlocalOp_zero_eq]

/-! ### Erratum E7: printed `(3.9)` and `(3.10)` and concrete counterexamples -/

/-- Printed LHS of `(3.9)` (`paper_DN_en_05.tex` L1332): `\tilde v` instead of `\hat v`. -/
def printedUnitCharRow1 (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) : ℂ :=
  C₁ * (2 * I + star (unitCharTilde v lam)) + I * C₂ * (2 - unitCharTilde v lam)

/-- Definitional unfolding of `printedUnitCharRow1`. -/
theorem printedUnitCharRow1_def (v : L2Unit) (lam : ℝ) (C₁ C₂ : ℂ) :
    printedUnitCharRow1 v lam C₁ C₂ =
      C₁ * (2 * I + star (unitCharTilde v lam)) + I * C₂ * (2 - unitCharTilde v lam) := by rfl

/-- Literal printed characteristic function `(3.10)` (L1345), omitting `\tilde v` in term 1. -/
def printedUnitCharFun (v : L2Unit) (α : ℝ) (lam : ℝ) : ℂ :=
  I * (2 * I + star (unitCharTilde v lam)) * (Complex.exp (-I * (lam : ℂ)) +
      I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam) +
    I * (2 - unitCharHat v lam) * (Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
      I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam))

/-- Definitional unfolding of `printedUnitCharFun`. -/
theorem printedUnitCharFun_def (v : L2Unit) (α : ℝ) (lam : ℝ) : printedUnitCharFun v α lam =
    I * (2 * I + star (unitCharTilde v lam)) * (Complex.exp (-I * (lam : ℂ)) +
        I * Complex.exp (I * (α : ℂ)) * unitCharHat v lam) +
      I * (2 - unitCharHat v lam) * (Complex.exp (-I * (lam : ℂ)) - Complex.exp (I * (α : ℂ)) +
        I * Complex.exp (I * (α : ℂ)) * star (unitCharTilde v lam)) := by rfl

/-- **Erratum E7 counterexample for `(3.9)`**: at `v ≡ 2i`, `α = π`, `λ = 0`, `(-1/2, 1/2)` gives
a nonzero eigenfunction satisfying `(3.4)`, yet printed `(3.9)` equals `1 + i ≠ 0`. -/
theorem printedUnitCharRow1_counterexample :
    let _ : IsFiniteMeasure unitMeasure := ⟨by simp⟩
    let v : L2Unit := Lp.const 2 unitMeasure (2 * I)
    let ψ : L2Unit := unitCharSol v 0 (-1 / 2) (1 / 2)
    ψ ≠ 0 ∧ (∃ hdom : ψ ∈ (unitNonlocalOp v 0 Real.pi).domain,
        unitNonlocalOp v 0 Real.pi ⟨ψ, hdom⟩ = (0 : ℂ) • ψ) ∧
      (1 / 2 : ℂ) = -unitPsi1 v ⟨ψ, unitCharSol_mem_h1Unit v 0 (-1 / 2) (1 / 2)⟩ ∧
      printedUnitCharRow1 v 0 (-1 / 2) (1 / 2) ≠ 0 := by
  have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  let v : L2Unit := Lp.const 2 unitMeasure (2 * I)
  have ht : unitCharTilde v 0 = 2 * I := by
    rw [unitCharTilde_eq_of_ae (Lp.coeFn_const 2 unitMeasure (2 * I)) 0]; simp
  have hh : unitCharHat v 0 = 2 := by
    rw [unitCharHat_eq_of_ae (Lp.coeFn_const 2 unitMeasure (2 * I)) 0]
    have hstep (x : ℝ) : (∫ y in (0 : ℝ)..x, Complex.exp (-I * ((0 : ℝ) : ℂ) *
          ((x : ℂ) - (y : ℂ))) * (2 * I : ℂ)) * star (2 * I : ℂ) = 4 * (x : ℂ) := by
      simp [Complex.real_smul, Complex.conj_I]; linear_combination -4 * (x : ℂ) * Complex.I_sq
    simp_rw [Function.const_apply, hstep]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, integral_id]
    norm_num
  have hmat : unitCharMatrix v Real.pi 0 = 0 := by
    rw [unitCharMatrix_def, ht, hh, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Complex.conj_I]
    · linear_combination 2 * Complex.I_sq
    · ring
  have hmul : unitCharMatrix v Real.pi 0 *ᵥ ![-1 / 2, 1 / 2] = 0 := hmat ▸ Matrix.zero_mulVec _
  obtain ⟨hdom, hne, heig⟩ := (eigenfun_unitNonlocalOp_zero_iff v Real.pi 0
    (unitCharSol v 0 (-1 / 2) (1 / 2))).2 ⟨-1 / 2, 1 / 2, Or.inr (by norm_num), hmul, rfl⟩
  have hpr : printedUnitCharRow1 v 0 (-1 / 2) (1 / 2) = 1 + I := by
    rw [printedUnitCharRow1_def, ht]; simp [Complex.conj_I]; linear_combination -Complex.I_sq
  refine ⟨hne, ⟨hdom, heig⟩, (unitCharSol_row1_iff v Real.pi 0 (-1 / 2) (1 / 2)).2
    (congrFun hmul 1), fun h0 ↦ ?_⟩
  have hre := congrArg Complex.re h0; rw [hpr] at hre; simp at hre

/-- **Erratum E7 counterexample for `(3.10)`**: at `v ≡ 4i`, `α = π`, `λ = π` is an eigenvalue
(`unitCharFun v π π = 0`), yet printed `(3.10)` has real part `2 + 16 / π > 0`. -/
theorem printedUnitCharFun_counterexample :
    let _ : IsFiniteMeasure unitMeasure := ⟨by simp⟩
    let v : L2Unit := Lp.const 2 unitMeasure (4 * I)
    (Real.pi : ℂ) ∈ (unitNonlocalOp v 0 Real.pi).pointSpectrum ∧
      unitCharFun v Real.pi Real.pi = 0 ∧ printedUnitCharFun v Real.pi Real.pi ≠ 0 := by
  have : IsFiniteMeasure unitMeasure := ⟨by simp⟩
  let v : L2Unit := Lp.const 2 unitMeasure (4 * I)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have he_pi : Complex.exp (-I * (Real.pi : ℂ)) = -1 := by
    rw [show -I * (Real.pi : ℂ) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hint_pos (x : ℝ) : ∫ y in (0 : ℝ)..x, Complex.exp (I * (Real.pi : ℂ) * (y : ℂ)) *
      (4 * I : ℂ) = (4 / (Real.pi : ℂ)) * (Complex.exp (I * (Real.pi : ℂ) * (x : ℂ)) - 1) := by
    rw [intervalIntegral.integral_mul_const, integral_exp_mul_complex (mul_ne_zero I_ne_zero hpi),
      Complex.ofReal_zero, mul_zero, Complex.exp_zero]; field_simp [hpi]
  have ht : unitCharTilde v Real.pi = -8 / (Real.pi : ℂ) := by
    rw [unitCharTilde_eq_of_ae (Lp.coeFn_const 2 unitMeasure (4 * I)) Real.pi]
    change ∫ y in (0 : ℝ)..1, Complex.exp (I * (Real.pi : ℂ) * (y : ℂ)) * (4 * I : ℂ) = _
    rw [hint_pos 1, Complex.ofReal_one, mul_one, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
    ring
  have hh : unitCharHat v Real.pi = 32 / (Real.pi : ℂ) ^ 2 - 16 * I / (Real.pi : ℂ) := by
    rw [unitCharHat_eq_of_ae (Lp.coeFn_const 2 unitMeasure (4 * I)) Real.pi]
    have hinner (x : ℝ) : ∫ y in (0 : ℝ)..x, Complex.exp (-I * (Real.pi : ℂ) *
          ((x : ℂ) - (y : ℂ))) * (4 * I : ℂ) =
        (4 / (Real.pi : ℂ)) * (1 - Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ))) := by
      rw [show ∫ y in (0 : ℝ)..x, Complex.exp (-I * (Real.pi : ℂ) * ((x : ℂ) - (y : ℂ))) *
            (4 * I : ℂ) = Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ)) * ∫ y in (0 : ℝ)..x,
              Complex.exp (I * (Real.pi : ℂ) * (y : ℂ)) * (4 * I : ℂ) by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun y _ ↦ by rw [exp_sub_mul_eq, mul_assoc],
        hint_pos x]
      have hexp1 : Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ)) *
          Complex.exp (I * (Real.pi : ℂ) * (x : ℂ)) = 1 := by rw [← Complex.exp_add]; ring_nf; simp
      linear_combination (4 / (Real.pi : ℂ)) * hexp1
    simp_rw [Function.const_apply]; rw [intervalIntegral.integral_mul_const]; simp_rw [hinner]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      intervalIntegrable_const ((by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ))).intervalIntegrable 0 1),
      intervalIntegral.integral_const, sub_zero, one_smul, show ∫ x in (0 : ℝ)..1,
        Complex.exp (-I * (Real.pi : ℂ) * (x : ℂ)) = -2 * I / (Real.pi : ℂ) by
      rw [integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.2 I_ne_zero) hpi),
        Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, he_pi]
      field_simp [hpi]; linear_combination (2 : ℂ) * Complex.I_sq]
    simp only [star_mul, Complex.star_def, Complex.conj_I, star_ofNat]
    field_simp [hpi]; linear_combination (-32 : ℂ) * Complex.I_sq
  have hI2 : (I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hI3 : (I : ℂ) ^ 3 = -I := by rw [pow_succ, hI2]; ring
  have hI4 : (I : ℂ) ^ 4 = 1 := by rw [pow_succ, hI3]; linear_combination -hI2
  have hχ : unitCharFun v Real.pi Real.pi = 0 := by
    rw [unitCharFun_def, ht, hh, mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I, he_pi]
    simp only [star_div₀, star_neg, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    field_simp [hpi]; ring_nf; rw [hI4, hI3, hI2]; ring
  refine ⟨(mem_pointSpectrum_unitNonlocalOp_zero_iff v Real.pi Real.pi).2 hχ, hχ, fun h0 ↦ ?_⟩
  have hpr : printedUnitCharFun v Real.pi Real.pi =
      ((2 + 16 / Real.pi : ℝ) : ℂ) + I * ((8 / Real.pi + 64 / Real.pi ^ 2 : ℝ) : ℂ) := by
    rw [show printedUnitCharFun v Real.pi Real.pi =
        printedUnitCharFun v Real.pi Real.pi - unitCharFun v Real.pi Real.pi by rw [hχ, sub_zero],
      printedUnitCharFun_def, unitCharFun_def, ht, he_pi]
    simp only [star_div₀, star_neg, star_ofNat, Complex.star_def, Complex.conj_ofReal]
    push_cast; field_simp [hpi]; ring_nf; rw [hI2]; ring
  have hre := congrArg Complex.re h0
  rw [hpr, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
  linarith [div_pos (by norm_num : (0 : ℝ) < 16) Real.pi_pos]

end

end Papers.arxiv_2312_15775
