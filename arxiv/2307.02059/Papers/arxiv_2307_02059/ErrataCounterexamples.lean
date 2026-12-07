module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v4),
   https://arxiv.org/abs/2307.02059v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.FidelityAndErrata

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Compiling Genuine-Carrier Errata Counterexamples for `arXiv:2307.02059v4`

Formal refutations under all standing assumptions of `arXiv:2307.02059v4` for the nine mathematical
statement discrepancies recorded in `README.md#formalization-notes`, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `erratum_eq145_displace_wigner_sign`: Sec. 2.3 (`main.tex:145`, Eq. `(14)`) writes
  `W_{𝒟(α')[ρ]}(α) = W_ρ(α + α')` instead of `W_ρ(α - α')`.
* `erratum_eq153_squeeze_wigner_sign`: Sec. 2.3 (`main.tex:153`, Eq. `(16)`) writes
  `W_{𝒮(γ)[ρ]}(x, p) = W_ρ(e^{-γ}x, e^γ p)` instead of `W_ρ(e^γ x, e^{-γ} p)`.
* `erratum_eq160_bogoliubov_ccr_and_gen`: Sec. 2.3 (`main.tex:158–161`, Eq. `(17)`) assumes
  `t + r = 1` with `t, r > 0`, violating `[ĉ, ĉ†] = 1` and producing an uncancelled cross term
  `2i sin(2θ) √(tr) (ââ† + â†â)`.
* `erratum_eq308_eq356_norm_factor`: Sec. 3.3 (`main.tex:356`, Eq. `(48)`) includes `(2π)⁻¹` in
  `f_n`, conflicting with `main.tex:327` Eq. `(42)` and undernormalizing `(2π)⁻¹ (f_n ∗ W_ρ)` in
  `main.tex:308` Eq. `(38)`.
* `erratum_eq404_eq411_disp_boundary`: Sec. 3.4 (`main.tex:404`, Eq. `(54)`) swaps `even`/`odd` in
  `𝒜_n`, and `main.tex:411` Eq. `(55)` sets every `𝒜_k = Π·Π`, leaving an uncompensated `Π` on
  even `n` for non-parity-symmetric states.
* `erratum_eq464_eq573_rot_conj_sign`: Sec. 4.1 (`main.tex:464`) and Sec. 4.3
  (`main.tex:570–574`) write the conjugation sign `e^{+iω} â` rather than `e^{-iω} â`.
* `erratum_eq481_squeeze_boundary`: Sec. 4.1 (`main.tex:481`, Eq. `(66)`) conditions `𝒜_k` on `n`
  instead of `k` and applies `ℛ_{π/2}` at all `k` when `n` is even, failing to decouple
  non-rotationally-symmetric states.
* `erratum_eq516_no_additive_conv_kernel`: Sec. 4.1 (`main.tex:516`, Eq. `(71)`) claims an additive
  phase-space convolution kernel `(2π)⁻¹ (f_n ∗ W_ρ)` for dilation `𝒮(Γ)`, which is impossible
  for any `Γ ≠ 0` and any kernel `f`.
* `erratum_eq614_avg_trace`: Sec. 5.1 (`main.tex:614`, Eq. `(84)`) omits `1/M` in
  `∑_{ζ=1}^M ρ_ζ(ℓ)`, giving trace `M ≠ 1`.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory ContinuousLinearMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real SchwartzMap

section ErrataCounterexamples

/-- Counterexample for Sec. 2.3 (`main.tex:145`, Eq. `(14)`):
`W_{𝒟(1)[ρ_vac]}(1) ≠ W_{ρ_vac}(1 + 1)`. -/
theorem erratum_eq145_displace_wigner_sign :
    wignerOpℂ (displaceChannel 1 vacuumState) 1 ≠ wignerOpℂ vacuumState (1 + 1) := by
  rw [wignerOpℂ_displaceChannel, sub_self, wignerOpℂ_def, wignerOpℂ_def, vacuumState_def,
    vacuumVec_def, wignerOp_hermiteZeroState, wignerOp_hermiteZeroState]
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro h
  have h1 := mul_left_cancel₀ hpi h
  have hre := congrArg Complex.re h1
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re,
    Complex.zero_re, Complex.zero_im, Complex.add_re, Complex.one_re,
    Complex.add_im, Complex.one_im] at hre
  rw [show (Real.sqrt 2 * 0) ^ 2 + (Real.sqrt 2 * 0) ^ 2 = 0 by norm_num, neg_zero,
    Real.exp_zero,
    show (Real.sqrt 2 * (1 + 1)) ^ 2 + (Real.sqrt 2 * (0 + 0)) ^ 2 = 8 by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num] at hre
  have hlt : Real.exp (-8) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Counterexample for Sec. 2.3 (`main.tex:153`, Eq. `(16)`):
`W_{𝒮(1)[ρ_vac]}(1, 0) ≠ W_{ρ_vac}(e⁻¹ · 1, e¹ · 0)`. -/
theorem erratum_eq153_squeeze_wigner_sign :
    wignerOp (realSqueezeChannel 1 vacuumState) 1 0 ≠
      wignerOp vacuumState (Real.exp (-1) * 1) (Real.exp 1 * 0) := by
  rw [wignerOp_realSqueezeChannel, vacuumState_def, vacuumVec_def, wignerOp_hermiteZeroState,
    wignerOp_hermiteZeroState]
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  intro h
  have h1 := mul_left_cancel₀ hpi h
  have hre := congrArg Complex.re h1
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re,
    mul_one, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hre
  have hlt : (Real.exp (-1)) ^ 2 < (Real.exp 1) ^ 2 := by
    have hexp : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    nlinarith [Real.exp_pos (-1), Real.exp_pos 1]
  have hlt_exp : Real.exp (-(Real.exp 1) ^ 2) < Real.exp (-(Real.exp (-1)) ^ 2) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  linarith

/-- Counterexample for Sec. 2.3 (`main.tex:158–161`, Eq. `(17)`): `t = 2/3, r = 1/3, θ = π/4`
satisfies `t, r > 0` and `t + r = 1`, yet `[ĉ, ĉ†] ≠ 1`, the `(â â† + â† â)` cross term on
`|0⟩` is nonzero, and `(1/2)(ĉ² - (ĉ†)²) |0⟩` cannot equal `(1/2)(z* â² - z (â†)²) |0⟩` for
any `z : ℂ`. -/
theorem erratum_eq160_bogoliubov_ccr_and_gen :
    let t : ℝ := 2 / 3
    let r : ℝ := 1 / 3
    let θ : ℝ := Real.pi / 4
    (0 < t ∧ 0 < r ∧ t + r = 1) ∧
      ((bogoliubovMode t r θ).comp (bogoliubovAdjointMode t r θ) -
          (bogoliubovAdjointMode t r θ).comp (bogoliubovMode t r θ) ≠
        ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) ∧
      ((2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) •
        (annihilateOp.comp createOp + createOp.comp annihilateOp) (hermiteSchwartzℂ 0) ≠ 0) ∧
      (∀ z : ℂ,
        (2⁻¹ : ℂ) • ((bogoliubovMode t r θ).comp (bogoliubovMode t r θ) -
          (bogoliubovAdjointMode t r θ).comp (bogoliubovAdjointMode t r θ)) (hermiteSchwartzℂ 0) ≠
          (2⁻¹ : ℂ) • (star z • annihilateOp.comp annihilateOp -
            z • createOp.comp createOp) (hermiteSchwartzℂ 0)) := by
  intro t r θ
  have ht : 0 < t := by norm_num [t]
  have hr : 0 < r := by norm_num [r]
  have hsum : t + r = 1 := by norm_num [t, r]
  have hsin : Real.sin (2 * θ) ≠ 0 := by
    rw [show 2 * θ = Real.pi / 2 by ring, Real.sin_pi_div_two]
    exact one_ne_zero
  refine ⟨⟨ht, hr, hsum⟩, bogoliubov_commutator_ne_id_of_add_eq_one ht.le hr hsum θ,
    bogoliubov_cross_term_vacuum_ne_zero ht hr hsin, fun z hz ↦ ?_⟩
  have ha0 : annihilateOp (annihilateOp (hermiteSchwartzℂ 0)) = 0 := by
    rw [annihilateOp_hermiteSchwartzℂ_zero, map_zero]
  have hc0 :
      createOp (createOp (hermiteSchwartzℂ 0)) = (Real.sqrt 2 : ℂ) • hermiteSchwartzℂ 2 := by
    rw [createOp_hermiteSchwartzℂ, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one,
      one_smul, createOp_hermiteSchwartzℂ]
    norm_num
  have hx0 : (annihilateOp.comp createOp + createOp.comp annihilateOp) (hermiteSchwartzℂ 0) =
      hermiteSchwartzℂ 0 := by
    rw [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      annihilateOp_hermiteSchwartzℂ_zero, map_zero, add_zero, createOp_hermiteSchwartzℂ,
      Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_smul,
      annihilateOp_hermiteSchwartzℂ, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul,
      Nat.sub_self]
  have hL : ((bogoliubovMode t r θ).comp (bogoliubovMode t r θ) -
      (bogoliubovAdjointMode t r θ).comp (bogoliubovAdjointMode t r θ)) (hermiteSchwartzℂ 0) =
      (((r : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ)) -
          (t : ℂ) * Complex.exp (-2 * Complex.I * (θ : ℂ))) * (Real.sqrt 2 : ℂ)) •
          hermiteSchwartzℂ 2 +
        (2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) •
          hermiteSchwartzℂ 0 := by
    rw [bogoliubov_sq_diff_eq ht.le hr.le θ, add_apply, add_apply, smul_apply, smul_apply,
      smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ha0, smul_zero, zero_add, hc0, smul_smul, hx0]
  have hR : (star z • annihilateOp.comp annihilateOp -
      z • createOp.comp createOp) (hermiteSchwartzℂ 0) =
      (-(z * (Real.sqrt 2 : ℂ))) • hermiteSchwartzℂ 2 := by
    rw [sub_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ha0, smul_zero, zero_sub, hc0, smul_smul, neg_smul]
  have hlp := congrArg
    (fun φ : 𝓢(ℝ, ℂ) ↦ ⟪TauCeti.hermiteFunctionLp ℂ 0, φ.toLp 2 (volume : Measure ℝ)⟫_ℂ) hz
  have hto_smul : ∀ (a : ℂ) (φ : 𝓢(ℝ, ℂ)),
      (a • φ).toLp 2 (volume : Measure ℝ) = a • φ.toLp 2 (volume : Measure ℝ) := fun a φ ↦ by
    apply Lp.ext
    filter_upwards [(a • φ).coeFn_toLp 2 (volume : Measure ℝ),
      Lp.coeFn_smul a (φ.toLp 2 (volume : Measure ℝ)),
      φ.coeFn_toLp 2 (volume : Measure ℝ)] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul, smul_apply] at h1 h2
    rw [h1, h2, h3]
  have hto_add : ∀ (φ₁ φ₂ : 𝓢(ℝ, ℂ)),
      (φ₁ + φ₂).toLp 2 (volume : Measure ℝ) =
        φ₁.toLp 2 (volume : Measure ℝ) + φ₂.toLp 2 (volume : Measure ℝ) := fun φ₁ φ₂ ↦
    (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ)).map_add φ₁ φ₂
  have hcoe := TauCeti.coe_hermiteHilbertBasis (𝕜 := ℂ)
  have h02 : ⟪TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 2⟫_ℂ = 0 := by
    rw [← congr_fun hcoe 0, ← congr_fun hcoe 2]
    exact (TauCeti.hermiteHilbertBasis ℂ).orthonormal.2 (by decide)
  have h00 : ⟪TauCeti.hermiteFunctionLp ℂ 0, TauCeti.hermiteFunctionLp ℂ 0⟫_ℂ = 1 := by
    rw [← congr_fun hcoe 0, inner_self_eq_norm_sq_to_K,
      (TauCeti.hermiteHilbertBasis ℂ).orthonormal.1 0]
    norm_num
  rw [hL, hR] at hlp
  simp only [hto_smul, hto_add, toLp_hermiteSchwartzℂ, inner_smul_right,
    inner_add_right, h02, h00, mul_zero, zero_add, mul_one] at hlp
  have hnz : (2⁻¹ : ℂ) * (2 * Complex.I * (Real.sin (2 * θ) : ℂ) * (Real.sqrt (t * r) : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr hsin))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos ht hr)).ne'))
  exact hnz hlp

/-- Counterexample for Sec. 3.3 (`main.tex:308` Eq. `(38)` and `main.tex:356` Eq. `(48)`): with
unit-variance Gaussian density `κ` (`S = I₂`), the true displaced vacuum Wigner value at `(0, 0)`
is `(3π)⁻¹`, whereas inserting the normalized `κ` directly as `f_n` into `(2π)⁻¹ (f_n ∗ W_{ρ_vac})`
under-scales by `(2π)⁻¹`, and `phaseFourierInv [exp(-‖q‖²/2)](0, 0) = 1 ≠ (2π)⁻¹`. -/
theorem erratum_eq308_eq356_norm_factor :
    let κ : ℝ × ℝ → ℝ := fun q ↦ (2 * Real.pi)⁻¹ * Real.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2))
    let μ : Measure (ℝ × ℝ) := volume.withDensity (fun q ↦ ENNReal.ofReal (κ q))
    IsProbabilityMeasure μ ∧
      wignerOp (randomUnitaryChannel μ (fun q ↦ displaceOp (phaseCoord q.1 q.2)) vacuumState)
          0 0 = (3 * Real.pi : ℂ)⁻¹ ∧
      ((2 * Real.pi : ℂ)⁻¹) *
          phaseConv (fun q ↦ (κ q : ℂ)) (fun q ↦ wignerOp vacuumState q.1 q.2) 0 0 ≠
        wignerOp (randomUnitaryChannel μ (fun q ↦ displaceOp (phaseCoord q.1 q.2)) vacuumState)
          0 0 ∧
      phaseFourierInv (fun q ↦ Complex.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2 : ℝ))) 0 0 ≠
        (2 * Real.pi : ℂ)⁻¹ * Complex.exp 0 := by
  intro κ μ
  have hκ_nn : ∀ q : ℝ × ℝ, 0 ≤ κ q := fun q ↦ by dsimp [κ]; positivity
  have hκ_split : κ =
      fun q : ℝ × ℝ ↦ ((2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * q.1 ^ 2)) *
        Real.exp (-2⁻¹ * q.2 ^ 2) := by
    funext q
    dsimp only [κ]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hκ_int : Integrable κ volume := by
    rw [hκ_split, Measure.volume_eq_prod ℝ ℝ]
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹)).const_mul _).mul_prod
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2⁻¹))
  have hκ_tot : ∫ q : ℝ × ℝ, κ q = 1 := by
    have hpm := integral_prod_mul
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x : ℝ ↦ (2 * Real.pi)⁻¹ * Real.exp (-2⁻¹ * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-2⁻¹ * y ^ 2))
    rw [hκ_split, Measure.volume_eq_prod ℝ ℝ, hpm, integral_const_mul, integral_gaussian,
      mul_assoc, ← Real.sqrt_mul (div_pos Real.pi_pos (by norm_num)).le]
    have hdiv : Real.pi / (2⁻¹ : ℝ) = 2 * Real.pi := by ring
    rw [hdiv, ← sq, Real.sqrt_sq (mul_pos two_pos Real.pi_pos).le]
    field_simp [Real.pi_ne_zero]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hκ_int (ae_of_all volume hκ_nn), hκ_tot,
      ENNReal.ofReal_one]
  have hval : wignerOp (randomUnitaryChannel μ (fun q ↦ displaceOp (phaseCoord q.1 q.2))
      vacuumState) 0 0 = (3 * Real.pi : ℂ)⁻¹ := by
    rw [wignerOp_randomUnitaryChannel_withDensity hκ_nn hκ_int vacuumState 0 0,
      phaseConv_filter_eq_integral _ (fun q ↦ (κ q : ℂ)) (fun _ ↦ rfl) vacuumState 0 0]
    let g : ℝ × ℝ → ℝ := fun q ↦
      (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(3 / 2 : ℝ) * q.1 ^ 2) *
        Real.exp (-(3 / 2 : ℝ) * q.2 ^ 2)
    have heq : (fun q : ℝ × ℝ ↦ (κ q : ℂ) * wignerOp vacuumState (0 - q.1) (0 - q.2)) =
        fun q : ℝ × ℝ ↦ ((g q : ℝ) : ℂ) := by
      funext q
      rw [vacuumState_def, vacuumVec_def, wignerOp_hermiteZeroState]
      simp only [κ, zero_sub, neg_sq]
      rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      dsimp only [g]
      rw [mul_mul_mul_comm, ← Real.exp_add, mul_assoc ((2 * Real.pi ^ 2)⁻¹), ← Real.exp_add]
      congr 1
      · ring
      · congr 1
        ring
    have hof : ∫ q : ℝ × ℝ, ((g q : ℝ) : ℂ) = ((∫ q : ℝ × ℝ, g q : ℝ) : ℂ) := integral_ofReal
    have hpm := integral_prod_mul
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
      (fun x : ℝ ↦ (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(3 / 2 : ℝ) * x ^ 2))
      (fun y : ℝ ↦ Real.exp (-(3 / 2 : ℝ) * y ^ 2))
    rw [heq, hof, show (∫ q : ℝ × ℝ, g q) =
        (∫ x : ℝ, (2 * Real.pi ^ 2)⁻¹ * Real.exp (-(3 / 2 : ℝ) * x ^ 2)) *
          ∫ y : ℝ, Real.exp (-(3 / 2 : ℝ) * y ^ 2) by
        simpa only [g, Measure.volume_eq_prod ℝ ℝ] using hpm,
      integral_const_mul, integral_gaussian, mul_assoc,
      ← Real.sqrt_mul (div_pos Real.pi_pos (by norm_num)).le]
    have hdiv : Real.pi / (3 / 2 : ℝ) = 2 * Real.pi / 3 := by ring
    rw [hdiv, ← sq, Real.sqrt_sq (by positivity)]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hconv : ((2 * Real.pi : ℂ)⁻¹) *
      phaseConv (fun q ↦ (κ q : ℂ)) (fun q ↦ wignerOp vacuumState q.1 q.2) 0 0 =
      ((2 * Real.pi : ℂ)⁻¹) * (3 * Real.pi : ℂ)⁻¹ := by
    have h1 := wignerOp_randomUnitaryChannel_withDensity hκ_nn hκ_int vacuumState 0 0
    rw [hval, phaseConv_filter_eq_integral _ (fun q ↦ (κ q : ℂ)) (fun _ ↦ rfl)] at h1
    rw [phaseConv_def, h1]
  have hne1 : ((2 * Real.pi : ℂ)⁻¹) *
      phaseConv (fun q ↦ (κ q : ℂ)) (fun q ↦ wignerOp vacuumState q.1 q.2) 0 0 ≠
      wignerOp (randomUnitaryChannel μ (fun q ↦ displaceOp (phaseCoord q.1 q.2)) vacuumState)
        0 0 := by
    rw [hconv, hval]
    intro heq
    have h3pi : (3 * Real.pi : ℂ)⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have h2pi := mul_right_cancel₀ h3pi (heq.trans (one_mul _).symm)
    have hre := congrArg Complex.re (inv_eq_one.mp h2pi)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, sub_zero, Complex.one_re] at hre
    linarith [Real.two_le_pi]
  have hpf : phaseFourierInv (fun q ↦ Complex.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2 : ℝ))) 0 0 = 1 := by
    have h := phaseFourierInv_gaussianMatrix_iso one_pos 0 0
    simpa using h
  have hne2 : phaseFourierInv (fun q ↦ Complex.exp (-((q.1 ^ 2 + q.2 ^ 2) / 2 : ℝ))) 0 0 ≠
      (2 * Real.pi : ℂ)⁻¹ * Complex.exp 0 := by
    rw [hpf, Complex.exp_zero, mul_one]
    intro heq
    have hre := congrArg Complex.re (inv_eq_one.mp heq.symm)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat, mul_zero, sub_zero, Complex.one_re] at hre
    linarith [Real.two_le_pi]
  exact ⟨hprob, hval, hne1, hne2⟩

private lemma parityChannel_gaussianSpread_one_ne :
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    parityChannel ρ ≠ ρ := by
  intro ρ h
  have hw := congrArg (fun σ ↦ wignerOp σ 1 0) h
  rw [wignerOp_parityChannel, wignerOp_gaussianSpreadState, wignerOp_gaussianSpreadState] at hw
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hre := congrArg Complex.re (mul_left_cancel₀ hpi hw)
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  have hlt : Real.exp (-(((-1 - 1) ^ 2 / (2 * 1 ^ 2) + 2 * 1 ^ 2 * (-0 - 0) ^ 2 : ℝ))) <
      Real.exp (-(((1 - 1) ^ 2 / (2 * 1 ^ 2) + 2 * 1 ^ 2 * (0 - 0) ^ 2 : ℝ))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Counterexample for Sec. 3.4 (`main.tex:404` Eq. `(54)` and `main.tex:411` Eq. `(55)`): on the
non-parity-symmetric Gaussian state `gaussianSpreadState (phaseCoord 1 0) one_pos`, both the
swapped `n = 1` boundary formula in Eq. `(54)` (`𝒜₀ = Π`, `𝒜₁ = id`) and the all-parity `n = 2`
prescription in Eq. `(55)` fail to cancel zero-displacement noise (`α = 0`). -/
theorem erratum_eq404_eq411_disp_boundary :
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    let A_swapped : Fin 2 → (TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert) :=
      fun k ↦ if k.val = 0 then parityChannel else ContinuousLinearMap.id ℂ _
    IsDensityState ρ ∧
      seqInterleaved A_swapped (fun _ : Fin 1 ↦ displaceChannel 0) ρ ≠ displaceChannel 0 ρ ∧
      seqInterleaved (fun _ : Fin 3 ↦ parityChannel) (fun _ : Fin 2 ↦ displaceChannel 0) ρ ≠
        displaceChannel 0 ρ := by
  intro ρ A_swapped
  refine ⟨isDensityState_gaussianSpreadState (phaseCoord 1 0) one_pos, ?_, ?_⟩
  · have h1 : seqInterleaved A_swapped (fun _ : Fin 1 ↦ displaceChannel 0) ρ =
        parityChannel ρ := by
      rw [seqInterleaved_succ, seqInterleaved_zero]
      simp [A_swapped]
    rw [h1, displaceChannel_zero, ContinuousLinearMap.id_apply]
    exact parityChannel_gaussianSpread_one_ne
  · rw [seqInterleaved_allParity_even_eq (by decide : Even 2) (fun _ : Fin 2 ↦ 0)]
    simp only [mul_zero, Finset.sum_const_zero, displaceChannel_zero,
      ContinuousLinearMap.comp_id, ContinuousLinearMap.id_apply, ne_eq]
    exact parityChannel_gaussianSpread_one_ne

/-- Counterexample for Sec. 4.1 (`main.tex:464`) and Sec. 4.3 (`main.tex:570`): phase rotation
conjugation gives `e^{-i ω} â` rather than `e^{+i ω} â`, demonstrated at `ω = π / 2` on `|1⟩`.
-/
theorem erratum_eq464_eq573_rot_conj_sign :
    (phaseRotationOp (Real.pi / 2)).symm
        ((annihilateOp (Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ) * 2) •
          hermiteSchwartzℂ 1)).toLp 2) ≠
      Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) •
        ((annihilateOp (hermiteSchwartzℂ 1)).toLp 2) := by
  have h := phaseRotationOp_conj_annihilateOp_pow_hermite (Real.pi / 2) 1 1
  simp only [Function.iterate_one, Nat.cast_one, one_add_one_eq_two, mul_one] at h
  rw [h]
  intro heq
  have hlp := congrArg (fun ψ : CVHilbert ↦ ⟪vacuumVec, ψ⟫_ℂ) heq
  have h1 : (annihilateOp (hermiteSchwartzℂ 1)).toLp 2 = vacuumVec := by
    simp [vacuumVec_def, toLp_hermiteSchwartzℂ]
  rw [h1, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_vacuumVec] at hlp
  have he1 : Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        -((Real.pi : ℂ) / 2 * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have he2 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring,
      Complex.exp_pi_div_two_mul_I]
  rw [he1, he2] at hlp
  have hI : -Complex.I = Complex.I := by simpa using hlp
  have hI0 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI
  exact (mul_ne_zero two_ne_zero Complex.I_ne_zero) hI0

/-- Counterexample for Sec. 4.1 (`main.tex:481`, Eq. `(66)`): applying `ℛ_{π/2}` at all
`k = 0, 1, 2` for `n = 2` fails to decouple even zero squeezing noise on the
non-rotationally-symmetric state `gaussianSpreadState (phaseCoord 1 0) one_pos`. -/
theorem erratum_eq481_squeeze_boundary :
    let ρ : TraceClassEnd CVHilbert := gaussianSpreadState (phaseCoord 1 0) one_pos
    IsDensityState ρ ∧
      seqInterleaved (fun _ : Fin 3 ↦ rotChannel (Real.pi / 2))
          (fun _ : Fin 2 ↦ realSqueezeChannel 0) ρ ≠
        realSqueezeChannel 0 ρ := by
  intro ρ
  refine ⟨isDensityState_gaussianSpreadState (phaseCoord 1 0) one_pos, ?_⟩
  have hseq : seqInterleaved (fun _ : Fin 3 ↦ rotChannel (Real.pi / 2))
      (fun _ : Fin 2 ↦ realSqueezeChannel 0) ρ = rotChannel (-(Real.pi / 2)) ρ := by
    rw [seqInterleaved_succ, seqInterleaved_succ, seqInterleaved_zero, realSqueezeChannel_zero,
      ContinuousLinearMap.comp_id, rotChannel_add, rotChannel_add]
    have h2pi : Real.pi / 2 + (Real.pi / 2 + Real.pi / 2) = 2 * Real.pi + -(Real.pi / 2) := by
      ring
    rw [h2pi, ← rotChannel_add, rotChannel_two_pi, ContinuousLinearMap.id_comp]
  rw [hseq, realSqueezeChannel_zero, ContinuousLinearMap.id_apply]
  intro h
  have hw := congrArg (fun σ ↦ wignerOp σ 1 0) h
  rw [wignerOp_rotNegHalf_eq, wignerOp_gaussianSpreadState, wignerOp_gaussianSpreadState] at hw
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hre := congrArg Complex.re (mul_left_cancel₀ hpi hw)
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  have hlt : Real.exp (-((0 - 1) ^ 2 / (2 * 1 ^ 2) + 2 * 1 ^ 2 * (-1 - 0) ^ 2 : ℝ)) <
      Real.exp (-(((1 - 1) ^ 2 / (2 * 1 ^ 2) + 2 * 1 ^ 2 * (0 - 0) ^ 2 : ℝ))) :=
    Real.exp_lt_exp.mpr (by norm_num)
  linarith

/-- Counterexample for Sec. 4.1 (`main.tex:516`, Eq. `(71)`): for every nonzero squeezing
parameter `Γ ≠ 0`, no additive phase-space convolution kernel `f : ℝ × ℝ → ℂ` can satisfy
`W_{𝒮(Γ)[ρ]}(x₀, p₀) = (2π)⁻¹ (f ∗ W_ρ)(x₀, p₀)` identically in `ρ, x₀, p₀`. -/
theorem erratum_eq516_no_additive_conv_kernel {Γ : ℝ} (hΓ : Γ ≠ 0) (f : ℝ × ℝ → ℂ) :
    ¬ (∀ ρ x₀ p₀, wignerOp (realSqueezeChannel Γ ρ) x₀ p₀ =
      ((2 * Real.pi : ℂ)⁻¹) * phaseConv f (fun q ↦ wignerOp ρ q.1 q.2) x₀ p₀) := by
  intro h
  let ρ₀ : TraceClassEnd CVHilbert := vacuumState
  let ρ₁ : TraceClassEnd CVHilbert := displaceChannel (phaseCoord 1 0) vacuumState
  have hshift : ∀ x p : ℝ, wignerOp ρ₁ x p = wignerOp ρ₀ (x - 1) p := fun x p ↦ by
    simpa only [sub_zero] using wignerOp_displaceChannel 1 0 ρ₀ x p
  have hconv : phaseConv f (fun q ↦ wignerOp ρ₁ q.1 q.2) 0 0 =
      phaseConv f (fun q ↦ wignerOp ρ₀ q.1 q.2) (-1) 0 := by
    rw [phaseConv_def, phaseConv_def]
    refine integral_congr_ae (ae_of_all volume fun q ↦ ?_)
    dsimp only
    rw [hshift (0 - q.1) (0 - q.2), show (0 : ℝ) - q.1 - 1 = -1 - q.1 by ring]
  have hL := h ρ₁ 0 0
  have hR := h ρ₀ (-1) 0
  rw [hconv, ← hR] at hL
  rw [wignerOp_realSqueezeChannel, wignerOp_realSqueezeChannel] at hL
  simp only [mul_zero] at hL
  rw [hshift 0 0, zero_sub] at hL
  simp only [ρ₀, vacuumState_def, vacuumVec_def, wignerOp_hermiteZeroState] at hL
  have hpi : (Real.pi : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have h1 := mul_left_cancel₀ hpi hL
  have hre := congrArg Complex.re h1
  simp only [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, neg_sq, one_pow,
    zero_pow (by decide : 2 ≠ 0), add_zero, mul_neg, mul_one] at hre
  have heq_exp : -1 = -(Real.exp Γ) ^ 2 := Real.exp_injective hre
  have hsq : (Real.exp Γ) ^ 2 = 1 := by linarith
  have h2g : Real.exp (Γ + Γ) = 1 := by
    rw [Real.exp_add, ← sq]
    exact hsq
  have h2g0 : Γ + Γ = 0 := Real.exp_injective (h2g.trans Real.exp_zero.symm)
  exact hΓ (by linarith)

/-- Counterexample for Sec. 5.1 (`main.tex:614`, Eq. `(84)`): summing `M = 2` copies of
`vacuumState` without dividing by `M` yields trace `2 ≠ 1`, whereas `empiricalAvgState 2` is a
density state of trace `1`. -/
theorem erratum_eq614_avg_trace :
    let ρs : Fin 2 → TraceClassEnd CVHilbert := fun _ ↦ vacuumState
    (∀ i, IsDensityState (ρs i)) ∧
      traceClassTraceCLM ℂ CVHilbert (∑ i : Fin 2, ρs i) = 2 ∧
      traceClassTraceCLM ℂ CVHilbert (∑ i : Fin 2, ρs i) ≠ 1 ∧
      IsDensityState (empiricalAvgState 2 ρs) ∧
      traceClassTraceCLM ℂ CVHilbert (empiricalAvgState 2 ρs) = 1 := by
  intro ρs
  have hds : ∀ i : Fin 2, IsDensityState (ρs i) := fun _ ↦ isDensityState_vacuumState
  have hsum : traceClassTraceCLM ℂ CVHilbert (∑ i : Fin 2, ρs i) = 2 := by
    rw [map_sum]
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      (TauCeti.isDensityState_iff.mp (hds _)).2, mul_one]
    norm_num
  have havg := isDensityState_empiricalAvgState (by decide : 0 < 2) hds
  refine ⟨hds, hsum, ?_, havg, (TauCeti.isDensityState_iff.mp havg).2⟩
  rw [hsum]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2307_02059
