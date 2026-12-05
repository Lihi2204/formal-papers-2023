module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.RotationSymmetry

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Oscillatory Phase `λ_d` and `C`-Fiber Disintegration (`arxiv-2304.02345`)

Formalization of the unit-modulus angular phase factor `λ_d(θ', θ)`, the normalized `C`-fiber
pushforward `fiberPushforwardC`, planar polar reduction `integral_E2_eq_pi_mul_radial`, angular
equivariance `triplePushforward_homogMode_rot2D_pair`, and the `C`-fiber disintegration identity
for `f ∈ X_d` supporting Lemma 5 of Lars Becker, *Sharp Fourier extension
for functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- **Oscillatory phase `λ_d` and `C`-fiber pushforward**:
  `phaseLambda`, `norm_phaseLambda`, `phaseLambda_zero`, `phaseLambda_eq_mul_conj`,
  `phaseLambda_mul_conj_eval`, `measurable_phaseLambda_zero`, `fiberPushforwardC`,
  `measurable_triplePushforward`, `measurable_fiberPushforwardC`,
  `fiberPushforwardC_one_eq_rhoFormula`, `fiberPushforwardC_one_ae_eq_rhoFormula`.
- **Polar and `C`-fiber disintegration**:
  `integral_E2_eq_pi_mul_radial`, `triplePushforward_homogMode_rot2D`,
  `triplePushforward_homogMode_rot2D_pair`, `triplePushforward_phaseLambda_axis`,
  `integral_fiberPushforwardC_phaseLambda`, `integral_fiberPushforwardC_phaseLambda_shift`,
  `integral_fiberPushforwardC_phaseLambda_hausdorff`.

## Source correspondence

In `main.tex`:
- Section 3.2, Lemma `\label{lem dimred}` (lines 233–267): `phaseLambda`, `fiberPushforwardC`,
  `triplePushforward_homogMode_rot2D_pair`, `integral_fiberPushforwardC_phaseLambda`,
  `integral_fiberPushforwardC_phaseLambda_hausdorff`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Real InnerProductSpace ENNReal
open MeasureTheory Set Filter

namespace Papers.arxiv_2304_02345

/-! ### 1. Oscillatory Phase `λ_d` and Normalized `C`-Fiber Pushforward -/

/-- Unit-modulus angular phase factor
`λ_d(θ, θ') = exp(i d (arg(sumThree θ) - arg(sumThree θ')))` from Lemma 5
of `arXiv:2304.02345`. -/
noncomputable def phaseLambda (d : ℤ) (θ θ' : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  Complex.exp (Complex.I * d * (argE2 (sumThree θ) - argE2 (sumThree θ')))

theorem phaseLambda_def (d : ℤ) (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    phaseLambda d θ θ' =
      Complex.exp (Complex.I * d * (argE2 (sumThree θ) - argE2 (sumThree θ'))) := rfl

/-- `phaseLambda d θ θ'` takes values on the unit circle `S¹`. -/
theorem norm_phaseLambda (d : ℤ) (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    ‖phaseLambda d θ θ'‖ = 1 := by
  rw [phaseLambda_def,
    show Complex.I * (d : ℂ) * ((argE2 (sumThree θ) : ℂ) - (argE2 (sumThree θ') : ℂ)) =
      (((d : ℝ) * (argE2 (sumThree θ) - argE2 (sumThree θ')) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- For `d = 0`, the oscillatory phase `phaseLambda 0 θ θ'` equals `1`. -/
@[simp]
theorem phaseLambda_zero (θ θ' : EuclideanSpace ℝ (Fin 3)) : phaseLambda 0 θ θ' = 1 := by
  simp [phaseLambda_def]

private lemma sumThree_zero_eq : sumThree (0 : Fin 3 → ℝ) = WithLp.toLp 2 ![3, 0] := by
  ext i; fin_cases i
  · simp [sumThree_def, circlePoint_apply_zero]; norm_num
  · simp [sumThree_def, circlePoint_apply_one]

private lemma argE2_sumThree_zero :
    argE2 (sumThree (0 : EuclideanSpace ℝ (Fin 3)).ofLp) = 0 := by
  change argE2 (sumThree (0 : Fin 3 → ℝ)) = 0
  rw [argE2_def, sumThree_zero_eq]
  change Complex.arg (3 : ℂ) = 0
  exact Complex.arg_ofReal_of_nonneg (by norm_num)

/-- Multiplicative separation `λ_d(θ', θ) = λ_d(0, θ) * \overline{λ_d(0, θ')}`. -/
theorem phaseLambda_eq_mul_conj (d : ℤ) (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    phaseLambda d θ' θ = phaseLambda d 0 θ * starRingEnd ℂ (phaseLambda d 0 θ') := by
  rw [phaseLambda_def, phaseLambda_def, phaseLambda_def, argE2_sumThree_zero]
  simp only [Complex.ofReal_zero, zero_sub, mul_neg]
  rw [← Complex.exp_conj]
  have hconj : starRingEnd ℂ (-(Complex.I * (d : ℂ) * (argE2 (sumThree θ') : ℂ))) =
      Complex.I * (d : ℂ) * (argE2 (sumThree θ') : ℂ) := by
    simp [Complex.conj_I, Complex.conj_ofReal]
  rw [hconj, ← Complex.exp_add]
  congr 1; ring

/-- Pairing factorization for `λ_d(θ', θ) f(θ) \overline{f(θ')}` in terms of
`λ_d(0, ·) f(·)`. -/
theorem phaseLambda_mul_conj_eval (d : ℤ) (f : (Fin 3 → ℝ) → ℂ)
    (θ θ' : EuclideanSpace ℝ (Fin 3)) :
    phaseLambda d θ' θ * f θ.ofLp * starRingEnd ℂ (f θ'.ofLp) =
      (phaseLambda d 0 θ * f θ.ofLp) * starRingEnd ℂ (phaseLambda d 0 θ' * f θ'.ofLp) := by
  rw [phaseLambda_eq_mul_conj, map_mul]
  ring

/-- Normalized radial `C`-fiber pushforward `(T w)(√v, 0) / (2 √3)` corresponding to
`∫_C δ(v - a(θ)) w(θ) dℋ²_C(θ)`. -/
noncomputable def fiberPushforwardC (w : (Fin 3 → ℝ) → ℂ) (v : ℝ) : ℂ :=
  triplePushforward w (WithLp.toLp 2 ![Real.sqrt v, 0]) / (2 * Real.sqrt 3)

theorem fiberPushforwardC_def (w : (Fin 3 → ℝ) → ℂ) (v : ℝ) :
    fiberPushforwardC w v =
      triplePushforward w (WithLp.toLp 2 ![Real.sqrt v, 0]) / (2 * Real.sqrt 3) := rfl

private lemma measurable_sumThree3 : Measurable sumThree := by
  have heq : sumThree = fun θ ↦ circlePoint (θ 0) + circlePoint (θ 1) + circlePoint (θ 2) :=
    funext sumThree_def
  rw [heq]
  exact (((continuous_circlePoint.comp (continuous_apply 0)).add
    (continuous_circlePoint.comp (continuous_apply 1))).add
    (continuous_circlePoint.comp (continuous_apply 2))).measurable

private lemma sumThree_update_two_pi (θ : Fin 3 → ℝ) (i : Fin 3) :
    sumThree (Function.update θ i (θ i + 2 * Real.pi)) = sumThree θ := by
  fin_cases i <;> simp [sumThree_def]

private lemma measurable_vec3_fn {α : Type*} [MeasurableSpace α]
    {f g h : α → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable fun x ↦ ![f x, g x, h x] := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact hf
  · exact hg
  · exact hh

/-- Measurability of the complex three-fold pushforward `triplePushforward w` for any measurable
function `w : (Fin 3 → ℝ) → ℂ`. -/
@[fun_prop]
theorem measurable_triplePushforward {w : (Fin 3 → ℝ) → ℂ} (hw : Measurable w) :
    Measurable (triplePushforward w) := by
  let K : EuclideanSpace ℝ (Fin 2) × ℝ → ℂ := fun p ↦
    if ‖p.1 - circlePoint p.2‖ < 2 then
      let y := p.1 - circlePoint p.2
      ((w ![twoCircleAngleMinus y, twoCircleAnglePlus y, p.2] +
        w ![twoCircleAnglePlus y, twoCircleAngleMinus y, p.2]) *
        ((twoCircleJacobian y)⁻¹ : ℝ))
    else 0
  have hy : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 - circlePoint p.2 :=
    measurable_fst.sub (measurable_circlePoint.comp measurable_snd)
  have hK : Measurable K := by
    refine Measurable.ite (measurableSet_lt hy.norm measurable_const) ?_ measurable_const
    have hsum : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        w ![twoCircleAngleMinus (p.1 - circlePoint p.2),
            twoCircleAnglePlus (p.1 - circlePoint p.2), p.2] +
          w ![twoCircleAnglePlus (p.1 - circlePoint p.2),
            twoCircleAngleMinus (p.1 - circlePoint p.2), p.2] :=
      (hw.comp (measurable_vec3_fn (measurable_twoCircleAngleMinus.comp hy)
        (measurable_twoCircleAnglePlus.comp hy) measurable_snd)).add
        (hw.comp (measurable_vec3_fn (measurable_twoCircleAnglePlus.comp hy)
          (measurable_twoCircleAngleMinus.comp hy) measurable_snd))
    exact hsum.mul (Complex.measurable_ofReal.comp (measurable_twoCircleJacobian.comp hy).inv)
  have heq : triplePushforward w =
      fun x ↦ ∫ t in Ioo (0 : ℝ) (2 * Real.pi), K (x, t) := by
    ext x; rw [triplePushforward_def]
  rw [heq]
  exact hK.stronglyMeasurable.integral_prod_right'.measurable

/-- Measurability of `fiberPushforwardC w` for any measurable `w : (Fin 3 → ℝ) → ℂ`. -/
@[fun_prop]
theorem measurable_fiberPushforwardC {w : (Fin 3 → ℝ) → ℂ} (hw : Measurable w) :
    Measurable (fiberPushforwardC w) := by
  have hpt : Measurable fun v : ℝ ↦
      (WithLp.toLp 2 ![Real.sqrt v, 0] : EuclideanSpace ℝ (Fin 2)) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_sqrt.measurable
    · exact measurable_const
  exact ((measurable_triplePushforward hw).comp hpt).div_const _

/-- Exact formula `fiberPushforwardC 1 v = rhoFormula (√v) / (2 √3)` for `v > 0` with
`v ≠ 1, 9`. -/
theorem fiberPushforwardC_one_eq_rhoFormula {v : ℝ} (hv0 : 0 < v) (hv1 : v ≠ 1) (hv9 : v ≠ 9) :
    fiberPushforwardC (fun _ ↦ 1) v =
      ((rhoFormula (Real.sqrt v) / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt v, 0]
  have hxnorm : ‖x₀‖ = Real.sqrt v := by
    have hsq : ‖x₀‖ ^ 2 = Real.sqrt v ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x₀]
    nlinarith [norm_nonneg x₀, Real.sqrt_nonneg v]
  have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv0
  have hsqrt_ne1 : Real.sqrt v ≠ 1 := fun h ↦ hv1 (by
    have hsq := congr_arg (· ^ 2) h
    simpa [Real.sq_sqrt hv0.le] using hsq)
  have hsqrt_ne3 : Real.sqrt v ≠ 3 := fun h ↦ hv9 (by
    have hsq := congr_arg (· ^ 2) h
    simpa [Real.sq_sqrt hv0.le] using hsq.trans (by norm_num))
  have henn : triplePushforwardENNReal (fun _ ↦ 1) x₀ =
      ENNReal.ofReal (rhoFormula (Real.sqrt v)) := by
    rcases lt_or_gt_of_ne hsqrt_ne3 with hlt | hgt
    · have h1 := triplePushforwardENNReal_one_eq_rhoFormula
        (x := x₀) (hxnorm.symm ▸ hsqrt_pos) (hxnorm.symm ▸ hlt) (hxnorm.symm ▸ hsqrt_ne1)
      rwa [hxnorm] at h1
    · rw [triplePushforwardENNReal_one_eq_zero_of_three_lt (hxnorm.symm ▸ hgt), rhoFormula_def]
      simp [not_lt.mpr hgt.le]
  let g : ℝ → ℝ := fun t ↦
    if ‖x₀ - circlePoint t‖ < 2 then 2 * (twoCircleJacobian (x₀ - circlePoint t))⁻¹ else 0
  have hg_m : Measurable g := by
    have hy : Measurable fun t : ℝ ↦ x₀ - circlePoint t :=
      (continuous_const.sub continuous_circlePoint).measurable
    refine Measurable.ite (measurableSet_lt hy.norm measurable_const) ?_ measurable_const
    exact measurable_const.mul (measurable_twoCircleJacobian.comp hy).inv
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ by
    dsimp only [g]; split_ifs
    · have hj : 0 ≤ twoCircleJacobian (x₀ - circlePoint t) := by
        rw [twoCircleJacobian_def]
        exact mul_nonneg (div_nonneg (norm_nonneg _) zero_le_two) (Real.sqrt_nonneg _)
      exact mul_nonneg zero_le_two (inv_nonneg.mpr hj)
    · exact le_rfl
  have hg_enn : ∀ t, ENNReal.ofReal (g t) =
      if ‖x₀ - circlePoint t‖ < 2 then
        ((1 : ℝ≥0∞) + 1) * ENNReal.ofReal (twoCircleJacobian (x₀ - circlePoint t))⁻¹
      else 0 := fun t ↦ by
    dsimp only [g]; split_ifs
    · rw [ENNReal.ofReal_mul zero_le_two, one_add_one_eq_two, ENNReal.ofReal_ofNat]
    · simp
  have hg_lint : ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) =
      ENNReal.ofReal (rhoFormula (Real.sqrt v)) := by
    rw [← henn, triplePushforwardENNReal_def]
    exact setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hg_enn t
  have hg_int : IntegrableOn g (Ioo (0 : ℝ) (2 * Real.pi)) := by
    refine ⟨hg_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hcongr : ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ‖g t‖ₑ =
        ∫⁻ t in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (g t) :=
      setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hg_nn t)]
    rw [hcongr, hg_lint]
    exact ENNReal.ofReal_lt_top
  have hof : triplePushforward (fun _ ↦ 1) x₀ =
      ((∫ t in Ioo 0 (2 * Real.pi), g t : ℝ) : ℂ) := by
    rw [triplePushforward_def]
    have hcongr : (∫ t in Ioo (0 : ℝ) (2 * Real.pi),
        if ‖x₀ - circlePoint t‖ < 2 then
          (((1 : ℂ) + 1) * ((twoCircleJacobian (x₀ - circlePoint t))⁻¹ : ℝ))
        else 0) = ∫ t in Ioo (0 : ℝ) (2 * Real.pi), Complex.ofRealCLM (g t) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      dsimp only [g]; split_ifs
      · simp only [Complex.ofRealCLM_apply]; push_cast; ring
      · simp
    rw [hcongr, Complex.ofRealCLM.integral_comp_comm hg_int]; rfl
  have hreal : ∫ t in Ioo (0 : ℝ) (2 * Real.pi), g t = rhoFormula (Real.sqrt v) := by
    have h2 := ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn)
    rw [hg_lint] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nn) (rhoFormula_nonneg _)).mp h2
  rw [fiberPushforwardC_def, hof, hreal]
  push_cast; ring

/-- Almost-everywhere evaluation `fiberPushforwardC 1 v = rhoFormula (√v) / (2 √3)` on
`Ioi (0 : ℝ)`. -/
theorem fiberPushforwardC_one_ae_eq_rhoFormula :
    fiberPushforwardC (fun _ ↦ 1) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun v : ℝ ↦ ((rhoFormula (Real.sqrt v) / (2 * Real.sqrt 3) : ℝ) : ℂ) := by
  have hnull : volume ({(1 : ℝ), (9 : ℝ)} : Set ℝ) = 0 :=
    (Set.toFinite _).measure_zero volume
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull)] with v hv hnot
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
  exact fiberPushforwardC_one_eq_rhoFormula hv hnot.1 hnot.2

/-! ### 2. Polar Integration on `ℝ²` and Null Locus of `sumThree` -/

/-- Polar radial integration identity on `ℝ²`: if `F : ℝ² → ℂ` is integrable and satisfies
`F(r cos φ, r sin φ) = h(r²)` for all `r > 0` and `φ : ℝ`, then `h` is integrable on `(0, ∞)`
and `∫ x, F x = π • ∫ v in Ioi 0, h v`. -/
theorem integral_E2_eq_pi_mul_radial {F : EuclideanSpace ℝ (Fin 2) → ℂ} {h : ℝ → ℂ}
    (hF_int : Integrable F volume) (hh_m : Measurable h)
    (hF_rad : ∀ (r : ℝ), 0 < r → ∀ (φ : ℝ),
      F (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ]) = h (r ^ 2)) :
    IntegrableOn h (Ioi (0 : ℝ)) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), F x = Real.pi • ∫ v in Ioi (0 : ℝ), h v := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
      (volume_preserving_finTwoArrow ℝ)
  have he_symm : ∀ x y : ℝ, e.symm (x, y) = WithLp.toLp 2 ![x, y] := fun x y ↦ by
    ext i; fin_cases i <;> rfl
  let F_prod : ℝ × ℝ → ℂ := fun q ↦ F (e.symm q)
  have hF_prod_int : Integrable F_prod volume :=
    (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
  have hint_eq : ∫ x : EuclideanSpace ℝ (Fin 2), F x = ∫ q : ℝ × ℝ, F_prod q :=
    (hmp.symm.integral_comp' F).symm
  let H_pol : ℝ × ℝ → ℂ := fun p ↦ p.1 • h (p.1 ^ 2)
  have hH_match : ∀ p ∈ polarCoord.target,
      p.1 • F_prod (polarCoord.symm p) = H_pol p := by
    rintro ⟨r, φ⟩ ⟨hr, _⟩
    dsimp only [F_prod, H_pol]
    rw [polarCoord_symm_apply, he_symm, hF_rad r hr φ]
  have hH_int : IntegrableOn H_pol (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
      (volume.prod volume) := by
    refine ⟨((continuous_fst.measurable).smul
      (hh_m.comp (continuous_fst.pow 2).measurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, ← Measure.volume_eq_prod, ← polarCoord_target]
    have hcongr : ∫⁻ p in polarCoord.target, ‖H_pol p‖ₑ =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • ‖F_prod (polarCoord.symm p)‖ₑ := by
      refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp ↦ ?_
      rw [← hH_match p hp, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos hp.1]
      rfl
    rw [hcongr, lintegral_comp_polarCoord_symm fun q ↦ ‖F_prod q‖ₑ]
    have hfin := hF_prod_int.hasFiniteIntegral
    rwa [hasFiniteIntegral_iff_eNorm] at hfin
  have hprod_eq : ∫ q : ℝ × ℝ, F_prod q =
      (2 * Real.pi) • ∫ r in Ioi (0 : ℝ), r • h (r ^ 2) := by
    rw [← integral_comp_polarCoord_symm F_prod,
      setIntegral_congr_fun polarCoord.open_target.measurableSet hH_match,
      polarCoord_target, Measure.volume_eq_prod, setIntegral_prod _ hH_int]
    have hconst_phi : ∀ r : ℝ,
        (∫ y in Ioo (-Real.pi) Real.pi, H_pol (r, y)) =
          (2 * Real.pi) • (r • h (r ^ 2)) := by
      intro r; dsimp only [H_pol]
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    simp_rw [hconst_phi]
    exact integral_smul (2 * Real.pi) (fun r ↦ r • h (r ^ 2))
  have hrad_int : IntegrableOn (fun r : ℝ ↦ r • h (r ^ 2)) (Ioi (0 : ℝ)) volume := by
    rw [IntegrableOn, ← Measure.prod_restrict] at hH_int
    have hleft := hH_int.integral_prod_left
    have hfun : (fun r : ℝ ↦ ∫ y in Ioo (-Real.pi) Real.pi, H_pol (r, y)) =
        fun r : ℝ ↦ (2 * Real.pi) • (r • h (r ^ 2)) := by
      ext r; dsimp only [H_pol]
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofReal Real.two_pi_pos.le]
    change Integrable (fun r : ℝ ↦ ∫ y in Ioo (-Real.pi) Real.pi, H_pol (r, y))
      (volume.restrict (Ioi (0 : ℝ))) at hleft
    have hleft' : Integrable (fun r : ℝ ↦ (2 * Real.pi) • (r • h (r ^ 2)))
        (volume.restrict (Ioi (0 : ℝ))) := by
      simpa only [hfun] using hleft
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    refine (hleft'.const_mul (2 * Real.pi : ℂ)⁻¹).congr (Filter.Eventually.of_forall fun r ↦ ?_)
    dsimp only
    rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc,
      inv_mul_cancel₀ hpi_ne, one_mul]
  have himg : Real.sqrt '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r; simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨v, hv, hvr⟩ ↦ hvr ▸ Real.sqrt_pos.mpr hv,
      fun hr ↦ ⟨r ^ 2, sq_pos_of_pos hr, Real.sqrt_sq hr.le⟩⟩
  have hinj : InjOn Real.sqrt (Ioi (0 : ℝ)) := fun v₁ hv₁ v₂ hv₂ hEq ↦
    (Real.sqrt_inj hv₁.le hv₂.le).mp hEq
  have hderiv : ∀ v ∈ Ioi (0 : ℝ),
      HasDerivWithinAt Real.sqrt ((2 * Real.sqrt v)⁻¹) (Ioi (0 : ℝ)) v := by
    intro v (hv : 0 < v)
    simpa only [id_eq, one_div] using ((hasDerivAt_id v).sqrt hv.ne').hasDerivWithinAt
  have hsub_int : IntegrableOn (fun v : ℝ ↦ (1 / 2 : ℝ) • h v) (Ioi (0 : ℝ)) volume := by
    rw [← himg] at hrad_int
    have h_abs := (integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hderiv hinj (fun r : ℝ ↦ r • h (r ^ 2))).mp hrad_int
    refine h_abs.congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    dsimp only
    have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    rw [smul_smul, abs_of_pos (inv_pos.mpr (by positivity)), Real.sq_sqrt hv.le,
      show (2 * Real.sqrt v)⁻¹ * Real.sqrt v = 1 / 2 by field_simp]
  have hh_int : IntegrableOn h (Ioi (0 : ℝ)) volume := by
    refine (hsub_int.const_mul (2 : ℂ)).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only; rw [Complex.real_smul]; push_cast; ring
  have hsub_eq : ∫ r in Ioi (0 : ℝ), r • h (r ^ 2) = (1 / 2 : ℝ) • ∫ v in Ioi (0 : ℝ), h v := by
    conv_lhs =>
      rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
        (fun r : ℝ ↦ r • h (r ^ 2))]
    rw [← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦ ?_
    have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    rw [smul_smul, abs_of_pos (inv_pos.mpr (by positivity)), Real.sq_sqrt hv.le,
      show (2 * Real.sqrt v)⁻¹ * Real.sqrt v = 1 / 2 by field_simp]
  refine ⟨hh_int, ?_⟩
  rw [hint_eq, hprod_eq, hsub_eq, smul_smul]
  congr 1; ring

private lemma lintegral_cube2Pi3_ind_sumThree_zero :
    ∫⁻ θ in cube2Pi3,
      ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ≥0∞)) (sumThree θ) = 0 := by
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ 1)
  have hφ₀_m : Measurable φ₀ := measurable_const.indicator (measurableSet_singleton 0)
  have htot := lintegral_triplePushforwardENNReal_mul hφ₀_m (f := fun _ ↦ (1 : ℝ≥0∞))
    measurable_const (fun _ _ ↦ rfl)
  simp only [mul_one] at htot
  have heq_iter := lintegral_cube2Pi3_eq_iterated (G := fun θ ↦ φ₀ (sumThree θ))
    (hφ₀_m.comp measurable_sumThree3)
  rw [heq_iter, ← htot]
  refine (lintegral_eq_zero_iff' ((hφ₀_m.mul (measurable_triplePushforwardENNReal
    measurable_const)).aemeasurable)).mpr ?_
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2)))] with x hx
  simp only [mem_compl_iff] at hx
  dsimp only [Pi.mul_apply, Pi.zero_apply]
  rw [mul_eq_zero]; left; dsimp only [φ₀]
  exact indicator_of_notMem hx _

private lemma ae_sumThree_hyperplaneMap_ne_zero_aux {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hzero : ENNReal.ofReal (2 * Real.pi * Real.sqrt 3) *
      ∫⁻ u in S, ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (sumThree (hyperplaneMap u)) = 0) :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict S),
      sumThree (hyperplaneMap u) ≠ 0 := by
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ 1)
  have hφ₀_m : Measurable φ₀ := measurable_const.indicator (measurableSet_singleton 0)
  rcases mul_eq_zero.mp hzero with hpi | hint
  · exact absurd hpi (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  · have hae := (lintegral_eq_zero_iff' ((hφ₀_m.comp (measurable_sumThree3.comp
        ((PiLp.continuous_ofLp 2 _).measurable.comp measurable_hyperplaneMap))).aemeasurable)).mp
        hint
    filter_upwards [hae] with u hu
    intro h0; simp [φ₀, h0] at hu

private lemma ae_sumThree_hyperplaneMap_ne_zero_domainC2 :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict domainC2),
      sumThree (hyperplaneMap u) ≠ 0 := by
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ 1)
  have hper : ∀ θ (i : Fin 3),
      φ₀ (sumThree (Function.update θ i (θ i + 2 * Real.pi))) = φ₀ (sumThree θ) := fun θ i ↦ by
    rw [sumThree_update_two_pi θ i]
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hG_m : Measurable fun θ : EuclideanSpace ℝ (Fin 3) ↦ φ₀ (sumThree θ.ofLp) :=
    (measurable_const.indicator (measurableSet_singleton 0)).comp
      (measurable_sumThree3.comp (PiLp.continuous_ofLp 2 _).measurable)
  have h1 := lintegral_cube2Pi3_ind_sumThree_zero
  rw [setLIntegral_congr hcube_ico,
    lintegral_cube_eq_lintegral_prismP (F := fun θ ↦ φ₀ (sumThree θ)) hper,
    lintegral_prismP_eq hG_m] at h1
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), φ₀ (sumThree (hyperplaneMap u + t • diagVec3).ofLp) =
        ENNReal.ofReal (2 * Real.pi) * φ₀ (sumThree (hyperplaneMap u)) := by
    intro u
    have hcongr : ∀ t : ℝ,
        φ₀ (sumThree (hyperplaneMap u + t • diagVec3).ofLp) = φ₀ (sumThree (hyperplaneMap u)) := by
      intro t
      have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
          fun i ↦ (hyperplaneMap u).ofLp i + t := by
        ext i; simp [diagVec3_apply]
      rw [hvec, ← rot2D_sumThree t (hyperplaneMap u)]
      by_cases h0 : sumThree (hyperplaneMap u) = 0
      · simp [h0]
      · have hrot0 : rot2D t (sumThree (hyperplaneMap u)) ≠ 0 := fun hr ↦
          h0 (by simpa using congr_arg (rot2D (-t)) hr)
        simp [φ₀, h0, hrot0]
    simp_rw [hcongr]
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
  simp_rw [hinner] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt 3), mul_comm (Real.sqrt 3)] at h1
  exact ae_sumThree_hyperplaneMap_ne_zero_aux h1

private lemma ae_sumThree_hyperplaneMap_ne_zero_domainCShift2 :
    ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict domainCShift2),
      sumThree (hyperplaneMap u) ≠ 0 := by
  let φ₀ : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    ({0} : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun _ ↦ 1)
  have hper : ∀ θ (i : Fin 3),
      φ₀ (sumThree (Function.update θ i (θ i + 2 * Real.pi))) = φ₀ (sumThree θ) := fun θ i ↦ by
    rw [sumThree_update_two_pi θ i]
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hG_m : Measurable fun θ : EuclideanSpace ℝ (Fin 3) ↦ φ₀ (sumThree θ.ofLp) :=
    (measurable_const.indicator (measurableSet_singleton 0)).comp
      (measurable_sumThree3.comp (PiLp.continuous_ofLp 2 _).measurable)
  have h1 := lintegral_cube2Pi3_ind_sumThree_zero
  rw [setLIntegral_congr hcube_ico,
    lintegral_cube_eq_lintegral_prismP (F := fun θ ↦ φ₀ (sumThree θ)) hper,
    lintegral_prismP_eq_lintegral_prismPShift (F := fun θ ↦ φ₀ (sumThree θ)) hper,
    lintegral_prismPShift_eq hG_m] at h1
  have hinner : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫⁻ t in Ico (0 : ℝ) (2 * Real.pi), φ₀ (sumThree (hyperplaneMap u + t • diagVec3).ofLp) =
        ENNReal.ofReal (2 * Real.pi) * φ₀ (sumThree (hyperplaneMap u)) := by
    intro u
    have hcongr : ∀ t : ℝ,
        φ₀ (sumThree (hyperplaneMap u + t • diagVec3).ofLp) = φ₀ (sumThree (hyperplaneMap u)) := by
      intro t
      have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
          fun i ↦ (hyperplaneMap u).ofLp i + t := by
        ext i; simp [diagVec3_apply]
      rw [hvec, ← rot2D_sumThree t (hyperplaneMap u)]
      by_cases h0 : sumThree (hyperplaneMap u) = 0
      · simp [h0]
      · have hrot0 : rot2D t (sumThree (hyperplaneMap u)) ≠ 0 := fun hr ↦
          h0 (by simpa using congr_arg (rot2D (-t)) hr)
        simp [φ₀, h0, hrot0]
    simp_rw [hcongr]
    rw [setLIntegral_const, Real.volume_Ico, sub_zero, mul_comm]
  simp_rw [hinner] at h1
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ Real.sqrt 3), mul_comm (Real.sqrt 3)] at h1
  exact ae_sumThree_hyperplaneMap_ne_zero_aux h1

/-! ### 3. `C`-Fiber Disintegration for Homogeneous Modes `X_d` -/

private noncomputable def rotPhase (d : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-(Complex.I * d * argE2 x))

private lemma measurable_rotPhase (d : ℤ) : Measurable (rotPhase d) :=
  Complex.continuous_exp.measurable.comp
    (measurable_const.mul (Complex.measurable_ofReal.comp measurable_argE2)).neg

private lemma rotPhase_sumThree_eq_phaseLambda (d : ℤ) (θ : Fin 3 → ℝ) :
    rotPhase d (sumThree θ) = phaseLambda d 0 (WithLp.toLp 2 θ) := by
  rw [phaseLambda_def, argE2_sumThree_zero, rotPhase]
  simp

/-- Measurability of `θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ)` on `Fin 3 → ℝ`. -/
@[fun_prop]
theorem measurable_phaseLambda_zero (d : ℤ) :
    Measurable (fun θ : Fin 3 → ℝ ↦ phaseLambda d 0 (WithLp.toLp 2 θ)) := by
  have heq : (fun θ : Fin 3 → ℝ ↦ phaseLambda d 0 (WithLp.toLp 2 θ)) =
      fun θ ↦ rotPhase d (sumThree θ) :=
    funext fun θ ↦ (rotPhase_sumThree_eq_phaseLambda d θ).symm
  rw [heq]
  exact (measurable_rotPhase d).comp measurable_sumThree3

private lemma rotPhase_axis_nonneg (d : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    rotPhase d (WithLp.toLp 2 ![r, 0]) = 1 := by
  have harg : argE2 (WithLp.toLp 2 ![r, 0]) = 0 := by
    rw [argE2_def]
    change Complex.arg (r : ℂ) = 0
    exact Complex.arg_ofReal_of_nonneg hr
  simp [rotPhase, harg]

private lemma rotPhase_rot2D_axis (d : ℤ) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    rotPhase d (rot2D φ (WithLp.toLp 2 ![r, 0])) = Complex.exp (-(Complex.I * d * φ)) := by
  have hx_ne : (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
    intro h0
    have h := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp at h; linarith
  have harg_x : argE2 (WithLp.toLp 2 ![r, 0]) = 0 := by
    rw [argE2_def]
    change Complex.arg (r : ℂ) = 0
    exact Complex.arg_ofReal_of_nonneg hr.le
  obtain ⟨k, hk⟩ := argE2_rot2D_sub_eq_int_two_pi φ hx_ne
  rw [harg_x, zero_add] at hk
  rw [rotPhase, hk]
  have harg_eq : -(Complex.I * (d : ℂ) * ((φ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) =
      -(Complex.I * (d : ℂ) * (φ : ℂ)) + ((-d * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg_eq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- On the nonnegative horizontal ray `(r, 0)`, multiplying `f` by `phaseLambda d 0` leaves
`triplePushforward` unchanged. -/
theorem triplePushforward_phaseLambda_axis (d : ℤ) (f : (Fin 3 → ℝ) → ℂ) {r : ℝ} (hr : 0 ≤ r) :
    triplePushforward (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ)
        (WithLp.toLp 2 ![r, 0]) =
      triplePushforward f (WithLp.toLp 2 ![r, 0]) := by
  have hw_eq : (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) =
      fun θ ↦ rotPhase d (sumThree θ) * f θ :=
    funext fun θ ↦ by simp only [rotPhase_sumThree_eq_phaseLambda]
  rw [hw_eq, triplePushforward_radial_mul (rotPhase d) f (WithLp.toLp 2 ![r, 0]),
    rotPhase_axis_nonneg d hr, one_mul]

private lemma phaseLambda_zero_diagShift (d : ℤ) {θ : EuclideanSpace ℝ (Fin 3)}
    (hsum : sumThree θ ≠ 0) (t : ℝ) :
    phaseLambda d 0 (θ + t • diagVec3) =
      Complex.exp (-(Complex.I * d * t)) * phaseLambda d 0 θ := by
  have hvec : (θ + t • diagVec3).ofLp = fun i ↦ θ.ofLp i + t := by
    ext i; simp [diagVec3_apply]
  have hsum_rot : sumThree (θ + t • diagVec3).ofLp = rot2D t (sumThree θ.ofLp) := by
    rw [hvec, rot2D_sumThree]
  obtain ⟨k, hk⟩ := argE2_rot2D_sub_eq_int_two_pi t hsum
  rw [phaseLambda_def, phaseLambda_def, argE2_sumThree_zero]
  change Complex.exp (Complex.I * d * (0 - argE2 (sumThree (θ + t • diagVec3).ofLp))) =
    Complex.exp (-(Complex.I * d * t)) * Complex.exp (Complex.I * d * (0 - argE2 (sumThree θ)))
  rw [hsum_rot, hk, ← Complex.exp_add]
  have harg : Complex.I * (d : ℂ) * (0 - ((argE2 (sumThree θ) + t + (k : ℝ) * (2 * Real.pi) : ℝ) :
      ℂ)) = (-(Complex.I * (d : ℂ) * (t : ℂ)) + Complex.I * (d : ℂ) * (0 - argE2 (sumThree θ))) +
      ((-d * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Planar rotation equivariance of `triplePushforward` on `X_d`:
`(T f)(rot2D γ z) = exp(i d γ) (T f)(z)`. -/
theorem triplePushforward_homogMode_rot2D {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_per : IsTwoPiPeriodic3 f) (hf_hom : IsHomogMode d f) (γ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward f (rot2D γ z) = Complex.exp (Complex.I * d * γ) * triplePushforward f z := by
  rw [← triplePushforward_diagShift hf_per γ z]
  have hsm : diagShift γ f = Complex.exp (Complex.I * d * γ) • f := by
    ext θ; rw [hf_hom γ θ, Pi.smul_apply, smul_eq_mul]; congr 2; ring
  rw [hsm, triplePushforward_smul]

/-- Angular equivariance of the pushforward pairing on `X_d` (`IsHomogMode d f`):
rotating `x₀` by `α` and `y₀` by `β` multiplies `(T f)(rot2D α x₀) \overline{(T f)(-rot2D β y₀)}`
by `exp(i d (α - β))`, corresponding to the phase factor `λ_d(θ', θ)` in Lemma 5. -/
theorem triplePushforward_homogMode_rot2D_pair {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_per : IsTwoPiPeriodic3 f) (hf_hom : IsHomogMode d f)
    (α β : ℝ) (x₀ y₀ : EuclideanSpace ℝ (Fin 2)) :
    triplePushforward f (rot2D α x₀) * starRingEnd ℂ (triplePushforward f (-(rot2D β y₀))) =
      Complex.exp (Complex.I * d * (α - β)) *
        (triplePushforward f x₀ * starRingEnd ℂ (triplePushforward f (-y₀))) := by
  have h1 := triplePushforward_homogMode_rot2D hf_per hf_hom α x₀
  have h2 := triplePushforward_homogMode_rot2D hf_per hf_hom β (-y₀)
  rw [map_neg] at h2
  rw [h1, h2, map_mul, ← Complex.exp_conj]
  have hconj : starRingEnd ℂ (Complex.I * (d : ℂ) * (β : ℂ)) =
      -(Complex.I * (d : ℂ) * (β : ℂ)) := by
    simp [Complex.conj_ofReal, Complex.conj_I]
  rw [hconj]
  calc
    (Complex.exp (Complex.I * (d : ℂ) * (α : ℂ)) * triplePushforward f x₀) *
        (Complex.exp (-(Complex.I * (d : ℂ) * (β : ℂ))) *
          starRingEnd ℂ (triplePushforward f (-y₀)))
      = (Complex.exp (Complex.I * (d : ℂ) * (α : ℂ)) *
          Complex.exp (-(Complex.I * (d : ℂ) * (β : ℂ)))) *
          (triplePushforward f x₀ * starRingEnd ℂ (triplePushforward f (-y₀))) := by ring
    _ = Complex.exp (Complex.I * (d : ℂ) * (α : ℂ) + -(Complex.I * (d : ℂ) * (β : ℂ))) *
          (triplePushforward f x₀ * starRingEnd ℂ (triplePushforward f (-y₀))) := by
          rw [← Complex.exp_add]
    _ = _ := by congr 2; ring

private lemma integrableOn_G_prism {G : (Fin 3 → ℝ) → ℂ} (hG_m : Measurable G)
    {C : ℝ} {f : (Fin 3 → ℝ) → ℂ} (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hbound : ∀ θ, ‖G θ‖ ≤ C * ‖f θ‖) :
    IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) prismP volume ∧
      IntegrableOn (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) prismPShift volume := by
  have hm : AEStronglyMeasurable (fun θ : EuclideanSpace ℝ (Fin 3) ↦ G θ.ofLp) volume :=
    (hG_m.comp (PiLp.continuous_ofLp 2 _).measurable).aestronglyMeasurable
  let D : (Fin 3 → ℝ) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (max C 0) * ‖f θ‖ₑ
  have hdom : ∀ θ : Fin 3 → ℝ, ‖G θ‖ₑ ≤ D θ := fun θ ↦ by
    have h1 : ‖G θ‖ ≤ max C 0 * ‖f θ‖ :=
      (hbound θ).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg _))
    calc
      ‖G θ‖ₑ = ENNReal.ofReal ‖G θ‖ := by rw [ofReal_norm]
      _ ≤ ENNReal.ofReal (max C 0 * ‖f θ‖) := ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (max C 0) * ‖f θ‖ₑ := by
          rw [ENNReal.ofReal_mul (le_max_right C 0), ofReal_norm]
  have hD_per : ∀ θ (i : Fin 3), D (Function.update θ i (θ i + 2 * Real.pi)) = D θ :=
    fun θ i ↦ by dsimp only [D]; rw [hf_per θ i]
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hf_int : ∫⁻ θ in cube2Pi3, ‖f θ‖ₑ < ⊤ := by
    have hfin : Fact (volume cube2Pi3 < ⊤) := ⟨by
      rw [cube2Pi3_def, volume_pi_pi]
      exact ENNReal.prod_lt_top fun _ _ ↦ by
        rw [Real.volume_Ioc, sub_zero]; exact ENNReal.ofReal_lt_top⟩
    have hL1 := (hf_L2.mono_exponent one_le_two).eLpNorm_lt_top
    rwa [eLpNorm_one_eq_lintegral_eNorm hf_m.aestronglyMeasurable] at hL1
  have hD_cube : ∫⁻ θ in cube2Pi3, D θ < ⊤ := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_int
  have hD_P : ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismP, D θ.ofLp < ⊤ := by
    rw [← lintegral_cube_eq_lintegral_prismP hD_per, ← setLIntegral_congr hcube_ico]
    exact hD_cube
  have hD_P' : ∫⁻ θ : EuclideanSpace ℝ (Fin 3) in prismPShift, D θ.ofLp < ⊤ := by
    rw [← lintegral_prismP_eq_lintegral_prismPShift hD_per]
    exact hD_P
  refine ⟨⟨hm.restrict, (setLIntegral_mono' measurableSet_prismP fun θ _ ↦ hdom θ).trans_lt hD_P⟩,
    ⟨hm.restrict, (setLIntegral_mono' measurableSet_prismPShift fun θ _ ↦ hdom θ).trans_lt hD_P'⟩⟩

private lemma integral_prism_phaseLambda_inner {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_hom : IsHomogMode d f) (φ : ℝ → ℂ)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hae : ∀ᵐ u : EuclideanSpace ℝ (Fin 2) ∂(volume.restrict S),
      sumThree (hyperplaneMap u) ≠ 0) :
    (∫ u in S, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
        φ (‖sumThree (hyperplaneMap u + t • diagVec3).ofLp‖ ^ 2) *
          (phaseLambda d 0 (WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp) *
            f (hyperplaneMap u + t • diagVec3).ofLp)) =
      ((2 * Real.pi : ℝ) : ℂ) * ∫ u in S,
        φ (weightA (hyperplaneMap u)) *
          (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
  rw [← integral_const_mul]
  rw [ae_restrict_iff' hS] at hae
  refine setIntegral_congr_ae hS ?_
  filter_upwards [hae] with u hu huS
  have hu' := hu huS
  have hconst : ∀ t : ℝ,
      φ (‖sumThree (hyperplaneMap u + t • diagVec3).ofLp‖ ^ 2) *
        (phaseLambda d 0 (WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp) *
          f (hyperplaneMap u + t • diagVec3).ofLp) =
      φ (weightA (hyperplaneMap u)) *
        (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
    intro t
    have hvec : (hyperplaneMap u + t • diagVec3).ofLp =
        fun i ↦ (hyperplaneMap u).ofLp i + t := by
      ext i; simp [diagVec3_apply]
    have hweight : weightA (hyperplaneMap u + t • diagVec3).ofLp =
        weightA (hyperplaneMap u) := by
      rw [hvec, weightA_shift_diag]
    have hf_t : f (hyperplaneMap u + t • diagVec3).ofLp =
        Complex.exp (Complex.I * d * t) * f (hyperplaneMap u).ofLp := by
      rw [hvec]
      have h0 := hf_hom t (hyperplaneMap u).ofLp
      rw [diagShift_apply] at h0
      rw [h0]
      congr 2; ring
    have hlam_t := phaseLambda_zero_diagShift d hu' t
    rw [← weightA_def, hweight,
      show WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp =
        hyperplaneMap u + t • diagVec3 from rfl, hlam_t, hf_t]
    calc
      φ (weightA (hyperplaneMap u)) *
          (Complex.exp (-(Complex.I * d * t)) * phaseLambda d 0 (hyperplaneMap u) *
            (Complex.exp (Complex.I * d * t) * f (hyperplaneMap u).ofLp))
        = φ (weightA (hyperplaneMap u)) *
            ((Complex.exp (-(Complex.I * d * t)) * Complex.exp (Complex.I * d * t)) *
              (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp)) := by ring
      _ = φ (weightA (hyperplaneMap u)) *
            (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  simp_rw [hconst]
  rw [setIntegral_const, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal Real.two_pi_pos.le, Complex.real_smul]

/-- **`C`-fiber disintegration identity for `X_d`**: for any `f ∈ X_d` and bounded measurable test
function `φ : ℝ → ℂ`, integrating `φ(v) (T(λ_d(0, ·) f))(√v, 0) / (2 √3)` over `v ∈ (0, ∞)` equals
integrating `φ(a(θ)) λ_d(0, θ) f(θ)` over `domainC2`. -/
theorem integral_fiberPushforwardC_phaseLambda {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f)
    {φ : ℝ → ℂ} (hφ_m : Measurable φ) {Cφ : ℝ} (hφ_bdd : ∀ v, ‖φ v‖ ≤ Cφ) :
    ∫ v in Ioi (0 : ℝ),
        φ v * fiberPushforwardC (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v =
      ∫ u in domainC2,
        φ (weightA (hyperplaneMap u)) *
          (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
  let w : (Fin 3 → ℝ) → ℂ := fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ
  have hw_eq : w = fun θ ↦ rotPhase d (sumThree θ) * f θ :=
    funext fun θ ↦ by simp only [w, rotPhase_sumThree_eq_phaseLambda]
  have hw_m : Measurable w := by
    rw [hw_eq]; exact ((measurable_rotPhase d).comp measurable_sumThree3).mul hf_m
  have hw_per : IsTwoPiPeriodic3 w := fun θ i ↦ by
    rw [hw_eq]; dsimp only; rw [sumThree_update_two_pi θ i, hf_per θ i]
  have hw_L2 : MemLp w 2 (volume.restrict cube2Pi3) := by
    refine hf_L2.of_le_mul (c := 1) hw_m.aestronglyMeasurable ?_
    filter_upwards with θ
    dsimp only [w]
    rw [norm_mul, norm_phaseLambda, one_mul]
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ φ (‖x‖ ^ 2)
  have hΦ_m : Measurable Φ := hφ_m.comp (continuous_norm.pow 2).measurable
  have hrad := integral_radial_mul_triplePushforward hΦ_m (C := Cφ)
    (fun x ↦ hφ_bdd (‖x‖ ^ 2)) hw_m hw_per hw_L2
  let uProd : (Fin 3 → ℝ) → ℂ := fun θ ↦ Φ (sumThree θ) * w θ
  have hu_m : Measurable uProd := (hΦ_m.comp measurable_sumThree3).mul hw_m
  have hu_per : IsTwoPiPeriodic3 uProd := fun θ i ↦ by
    dsimp only [uProd]; rw [sumThree_update_two_pi θ i, hw_per θ i]
  have hu_L2 : MemLp uProd 2 (volume.restrict cube2Pi3) := by
    refine hf_L2.of_le_mul (c := max Cφ 0) hu_m.aestronglyMeasurable ?_
    filter_upwards with θ
    dsimp only [uProd, w]
    rw [norm_mul, norm_mul, norm_phaseLambda, one_mul]
    exact mul_le_mul_of_nonneg_right ((hφ_bdd _).trans (le_max_left Cφ 0)) (norm_nonneg _)
  have hint_E2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ Φ x * triplePushforward w x)
      volume := by
    have hcongr : (fun x ↦ Φ x * triplePushforward w x) = triplePushforward uProd := by
      ext x; exact (triplePushforward_radial_mul Φ w x).symm
    rw [hcongr]
    exact (integrable_triplePushforward_of_memLp2 hu_m hu_per hu_L2).2.1
  have hrad_pt : ∀ (r : ℝ), 0 < r → ∀ (φ_a : ℝ),
      (Φ (WithLp.toLp 2 ![r * Real.cos φ_a, r * Real.sin φ_a]) *
        triplePushforward w (WithLp.toLp 2 ![r * Real.cos φ_a, r * Real.sin φ_a])) =
      φ (r ^ 2) * (((2 * Real.sqrt 3 : ℝ) : ℂ) * fiberPushforwardC w (r ^ 2)) := by
    intro r hr φ_a
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![r, 0]
    have hx_rot : WithLp.toLp 2 ![r * Real.cos φ_a, r * Real.sin φ_a] = rot2D φ_a x₀ := by
      ext i; fin_cases i
      · simp [x₀, rot2D_apply_zero]; ring
      · simp [x₀, rot2D_apply_one]; ring
    have hx_norm : ‖rot2D φ_a x₀‖ ^ 2 = r ^ 2 := by
      rw [(rot2D φ_a).norm_map, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    rw [hx_rot]
    have hΦ_eq : Φ (rot2D φ_a x₀) = φ (r ^ 2) := by
      dsimp only [Φ]; rw [hx_norm]
    have hTw_eq : triplePushforward w (rot2D φ_a x₀) =
        ((2 * Real.sqrt 3 : ℝ) : ℂ) * fiberPushforwardC w (r ^ 2) := by
      conv_lhs =>
        rw [hw_eq, triplePushforward_radial_mul (rotPhase d) f (rot2D φ_a x₀),
          rotPhase_rot2D_axis d hr φ_a, triplePushforward_homogMode_rot2D hf_per hf_hom φ_a x₀,
          ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
      have hf_eq_w : triplePushforward f x₀ = triplePushforward w x₀ := by
        rw [hw_eq, triplePushforward_radial_mul (rotPhase d) f x₀,
          rotPhase_axis_nonneg d hr.le, one_mul]
      have hx₀_sqrt : x₀ = WithLp.toLp 2 ![Real.sqrt (r ^ 2), 0] := by
        simp [x₀, Real.sqrt_sq hr.le]
      have hne : (2 * (Real.sqrt 3 : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      rw [hf_eq_w, fiberPushforwardC_def, ← hx₀_sqrt, Complex.ofReal_mul, Complex.ofReal_ofNat,
        mul_div_cancel₀ _ hne]
    rw [hΦ_eq, hTw_eq]
  have h_rad_m : Measurable fun v : ℝ ↦
      φ v * (((2 * Real.sqrt 3 : ℝ) : ℂ) * fiberPushforwardC w v) :=
    hφ_m.mul (measurable_const.mul (measurable_fiberPushforwardC hw_m))
  have hLHS_polar := integral_E2_eq_pi_mul_radial hint_E2 h_rad_m hrad_pt
  have hLHS_eq : ∫ x : EuclideanSpace ℝ (Fin 2), Φ x * triplePushforward w x =
      ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), φ v * fiberPushforwardC w v := by
    rw [hLHS_polar.2, Complex.real_smul]
    have hpull : (∫ v in Ioi (0 : ℝ), φ v * (((2 * Real.sqrt 3 : ℝ) : ℂ) * fiberPushforwardC w v)) =
        ((2 * Real.sqrt 3 : ℝ) : ℂ) * ∫ v in Ioi (0 : ℝ), φ v * fiberPushforwardC w v := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ by ring
    rw [hpull, ← mul_assoc]
    congr 1
    push_cast; ring
  have hcube_ico : cube2Pi3 =ᵐ[volume] pi univ (fun _ : Fin 3 ↦ Ico (0 : ℝ) (2 * Real.pi)) :=
    Measure.ae_eq_set_pi fun _ _ ↦ Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico
  have hint_prism := (integrableOn_G_prism hu_m (C := Cφ) hf_m hf_per hf_L2 fun θ ↦ by
    dsimp only [uProd, w]
    rw [norm_mul, norm_mul, norm_phaseLambda, one_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bdd _) (norm_nonneg _)).1
  have hRHS_eq : ∫ θ in cube2Pi3, Φ (sumThree θ) * w θ =
      ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) *
        ∫ u in domainC2, φ (weightA (hyperplaneMap u)) *
          (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
    change ∫ θ in cube2Pi3, uProd θ = _
    rw [setIntegral_congr_set hcube_ico, integral_cube_eq_integral_prismP hu_per,
      integral_prismP_eq hint_prism]
    have hcongr_in := integral_prism_phaseLambda_inner hf_hom φ measurableSet_domainC2
      ae_sumThree_hyperplaneMap_ne_zero_domainC2
    change Real.sqrt 3 • (∫ u in domainC2, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
        φ (‖sumThree (hyperplaneMap u + t • diagVec3).ofLp‖ ^ 2) *
          (phaseLambda d 0 (WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp) *
            f (hyperplaneMap u + t • diagVec3).ofLp)) = _
    rw [hcongr_in, Complex.real_smul, ← mul_assoc]
    congr 1; push_cast; ring
  rw [hrad, hRHS_eq] at hLHS_eq
  have h2pi3_ne : ((2 * Real.pi * Real.sqrt 3 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 2 * Real.pi * Real.sqrt 3).ne'
  exact (mul_left_cancel₀ h2pi3_ne hLHS_eq).symm

/-- Shifted-domain `domainCShift2` version of `integral_fiberPushforwardC_phaseLambda`. -/
theorem integral_fiberPushforwardC_phaseLambda_shift {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f)
    {φ : ℝ → ℂ} (hφ_m : Measurable φ) {Cφ : ℝ} (hφ_bdd : ∀ v, ‖φ v‖ ≤ Cφ) :
    ∫ v in Ioi (0 : ℝ),
        φ v * fiberPushforwardC (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v =
      ∫ u in domainCShift2,
        φ (weightA (hyperplaneMap u)) *
          (phaseLambda d 0 (hyperplaneMap u) * f (hyperplaneMap u).ofLp) := by
  let w : (Fin 3 → ℝ) → ℂ := fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ
  have hw_eq : w = fun θ ↦ rotPhase d (sumThree θ) * f θ :=
    funext fun θ ↦ by simp only [w, rotPhase_sumThree_eq_phaseLambda]
  have hw_m : Measurable w := by
    rw [hw_eq]; exact ((measurable_rotPhase d).comp measurable_sumThree3).mul hf_m
  have hw_per : IsTwoPiPeriodic3 w := fun θ i ↦ by
    rw [hw_eq]; dsimp only; rw [sumThree_update_two_pi θ i, hf_per θ i]
  let Φ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ φ (‖x‖ ^ 2)
  have hΦ_m : Measurable Φ := hφ_m.comp (continuous_norm.pow 2).measurable
  let uProd : (Fin 3 → ℝ) → ℂ := fun θ ↦ Φ (sumThree θ) * w θ
  have hu_m : Measurable uProd := (hΦ_m.comp measurable_sumThree3).mul hw_m
  have hu_per : IsTwoPiPeriodic3 uProd := fun θ i ↦ by
    dsimp only [uProd]; rw [sumThree_update_two_pi θ i, hw_per θ i]
  have hint_prism := integrableOn_G_prism hu_m (C := Cφ) hf_m hf_per hf_L2 fun θ ↦ by
    dsimp only [uProd, w]
    rw [norm_mul, norm_mul, norm_phaseLambda, one_mul]
    exact mul_le_mul_of_nonneg_right (hφ_bdd _) (norm_nonneg _)
  have hP_eq : ∫ θ in prismP, uProd θ.ofLp = ∫ θ in prismPShift, uProd θ.ofLp :=
    integral_prismP_eq_integral_prismPShift hu_per
  rw [integral_prismP_eq hint_prism.1, integral_prismPShift_eq hint_prism.2] at hP_eq
  have hcongr_C := integral_prism_phaseLambda_inner hf_hom φ measurableSet_domainC2
    ae_sumThree_hyperplaneMap_ne_zero_domainC2
  have hcongr_S := integral_prism_phaseLambda_inner hf_hom φ measurableSet_domainCShift2
    ae_sumThree_hyperplaneMap_ne_zero_domainCShift2
  change Real.sqrt 3 • (∫ u in domainC2, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
      φ (‖sumThree (hyperplaneMap u + t • diagVec3).ofLp‖ ^ 2) *
        (phaseLambda d 0 (WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp) *
          f (hyperplaneMap u + t • diagVec3).ofLp)) =
    Real.sqrt 3 • (∫ u in domainCShift2, ∫ t in Ico (0 : ℝ) (2 * Real.pi),
      φ (‖sumThree (hyperplaneMap u + t • diagVec3).ofLp‖ ^ 2) *
        (phaseLambda d 0 (WithLp.toLp 2 (hyperplaneMap u + t • diagVec3).ofLp) *
          f (hyperplaneMap u + t • diagVec3).ofLp)) at hP_eq
  rw [hcongr_C, hcongr_S, Complex.real_smul, Complex.real_smul,
    ← mul_assoc ((Real.sqrt 3 : ℝ) : ℂ), ← mul_assoc ((Real.sqrt 3 : ℝ) : ℂ)] at hP_eq
  have hne_c : (((Real.sqrt 3 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  have heq_C_S := mul_left_cancel₀ hne_c hP_eq
  exact (integral_fiberPushforwardC_phaseLambda hf_m hf_per hf_L2 hf_hom hφ_m hφ_bdd).trans heq_C_S

/-- Hausdorff-measure (`μHE[2]`) form of `integral_fiberPushforwardC_phaseLambda` on
`domainCHalfOpen`. -/
theorem integral_fiberPushforwardC_phaseLambda_hausdorff {d : ℤ} {f : (Fin 3 → ℝ) → ℂ}
    (hf_m : Measurable f) (hf_per : IsTwoPiPeriodic3 f)
    (hf_L2 : MemLp f 2 (volume.restrict cube2Pi3)) (hf_hom : IsHomogMode d f)
    {φ : ℝ → ℂ} (hφ_m : Measurable φ) {Cφ : ℝ} (hφ_bdd : ∀ v, ‖φ v‖ ≤ Cφ) :
    ∫ v in Ioi (0 : ℝ),
        φ v * fiberPushforwardC (fun θ ↦ phaseLambda d 0 (WithLp.toLp 2 θ) * f θ) v =
      ∫ θ in domainCHalfOpen,
        φ (weightA θ) * (phaseLambda d 0 θ * f θ.ofLp) ∂μHE[2] := by
  rw [integral_fiberPushforwardC_phaseLambda hf_m hf_per hf_L2 hf_hom hφ_m hφ_bdd,
    setIntegral_hyperplaneMap_eq_hausdorff measurableSet_domainC2
      (fun θ ↦ φ (weightA θ) * (phaseLambda d 0 θ * f θ.ofLp)),
    image_hyperplaneMap_domainC2]

end Papers.arxiv_2304_02345
