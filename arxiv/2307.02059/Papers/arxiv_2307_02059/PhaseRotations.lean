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

public import Papers.arxiv_2307_02059.LadderOperators
public import PaperLib.Analysis.Gabor.FractionalFourier
public import PaperLib.Analysis.Gabor.GaussianWindow

import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Fourier.HilbertBasis

/-!
# Spatial Parity, Fock-Diagonal Phase Rotations, and Ladder Conjugation

Spatial parity and phase-space rotation unitaries on `CVHilbert := L²(ℝ; ℂ)` for
`arXiv:2307.02059v4`:

* Parity unitary `parityOp` (`x ↦ -x`), Schwartz parity `paritySchwartz`, parity inversion of
  `posOp`, `momOp`, `annihilateOp`, `createOp`, vanishing parity-group averages `(I + Π · Π)/2`,
  and parity conjugation superoperator `parityChannel`.
* Fock-diagonal phase rotations `numberRotationOp θ` (`e^{-iθ â† â}`) and `phaseRotationOp θ`
  (`R_θ = e^{-iθ â â†}`), with `numberRotationOp (π / 2)` identified with the scaled unitary
  Fourier transform, `numberRotationOp π = parityOp`, `2π`-periodicity, and `rotChannel θ`.
* Exact phase-rotation conjugation of `â^p` and `(â†)^p` on Hermite basis states (`|n⟩`).

## Main declarations

* `Papers.arxiv_2307_02059.parityOp`, `paritySchwartz`, `parityChannel`
* `Papers.arxiv_2307_02059.hermiteScaleEquiv`
* `Papers.arxiv_2307_02059.numberRotationOp`, `phaseRotationOp`, `rotChannel`

## Source correspondence

* `sec:DD-picture-for-D`: `parityOp`, `paritySchwartz`,
  `parity_posOp_average`, `parity_momOp_average`, `parityChannel`.
* `sec:squeezing-noise-real`: `phaseRotationOp`, `rotChannel`.
* `sec:protocol-mix-noise`:
  `phaseRotationOp_two_pi`, `phaseRotationOp_conj_annihilateOp_pow_hermite`,
  `phaseRotationOp_conj_createOp_pow_hermite`.

## Formalization Notes

* Sec. 4.1 (`main.tex:464`) writes `e^{iω â â†} â e^{-iω â â†} = e^{iω} â`, and Sec. 4.3
  (`main.tex:570`) writes `g₁† â g₁ = e^{iπ/m} â` for `g₁ = e^{-iπ â â† / m}`; the faithful
  identity proved in `phaseRotationOp_conj_annihilateOp_pow_hermite` gives the factor `e^{-i p ω}`
  (for `p = 1`, `e^{-iω}`).
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap SchwartzMap TauCeti
open Compat
open scoped ENNReal FourierTransform InnerProductSpace Real

/-! ### Parity operator `Π̂` and phase-space reflections -/

/-- Parity unitary `Π̂ : L²(ℝ; ℂ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)` defined by `(Π̂ ψ)(x) = ψ(-x)`
(Sec. 3.4, `main.tex:374`). -/
def parityOp : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  Gabor.reflectLp

theorem parityOp_def : parityOp = Gabor.reflectLp :=
  parityOp.eq_1

@[simp]
theorem parityOp_symm : parityOp.symm = parityOp := by
  rw [parityOp_def]
  exact Gabor.reflectLp_symm

@[simp]
theorem parityOp_parityOp (ψ : CVHilbert) : parityOp (parityOp ψ) = ψ := by
  rw [parityOp_def]
  exact Gabor.reflectLp_reflectLp ψ

theorem coeFn_parityOp (ψ : CVHilbert) :
    (⇑(parityOp ψ) : ℝ → ℂ) =ᵐ[volume] fun x ↦ ψ (-x) := by
  rw [parityOp_def]
  filter_upwards [Gabor.coeFn_reflectLp ψ] with x hx
  rw [hx, Gabor.reflectFun_apply]

/-- Parity acts on Hermite basis states by `Π̂ |n⟩ = (-1)ⁿ |n⟩`. -/
@[simp]
theorem parityOp_hermiteFunctionLp (n : ℕ) :
    parityOp (TauCeti.hermiteFunctionLp ℂ n) =
      ((-1 : ℂ) ^ n) • TauCeti.hermiteFunctionLp ℂ n := by
  apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [coeFn_parityOp (TauCeti.hermiteFunctionLp ℂ n),
    hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n),
    Lp.coeFn_smul ((-1 : ℂ) ^ n) (TauCeti.hermiteFunctionLp ℂ n),
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2 h3 h4
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul,
    RCLike.algebraMap_eq_ofReal] at h1 h2 h3 h4
  rw [h1, h2, h3, h4, TauCeti.hermiteFunction_neg]
  push_cast
  ring

private def negRealCLE : ℝ ≃L[ℝ] ℝ where
  toFun := Neg.neg
  invFun := Neg.neg
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' c x := by simp

/-- Parity operator on Schwartz functions `𝓢(ℝ, ℂ)`. -/
def paritySchwartz : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ, ℂ) where
  toLinearEquiv :=
    { toFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE
      left_inv := fun ψ ↦ by ext x; simp [negRealCLE]
      right_inv := fun ψ ↦ by ext x; simp [negRealCLE]
      map_add' := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE).map_add
      map_smul' := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE).map_smul }
  continuous_toFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE).continuous
  continuous_invFun := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ negRealCLE).continuous

@[simp]
theorem paritySchwartz_apply (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) : paritySchwartz ψ x = ψ (-x) := by
  rw [paritySchwartz]
  rfl

@[simp]
theorem paritySchwartz_paritySchwartz (ψ : 𝓢(ℝ, ℂ)) :
    paritySchwartz (paritySchwartz ψ) = ψ := by
  ext x; simp

theorem toLp_paritySchwartz (ψ : 𝓢(ℝ, ℂ)) :
    (paritySchwartz ψ).toLp 2 = parityOp (ψ.toLp 2) := by
  apply Lp.ext
  have hqmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving
  filter_upwards [(paritySchwartz ψ).coeFn_toLp 2 volume,
    coeFn_parityOp (ψ.toLp 2), hqmp.ae_eq_comp (ψ.coeFn_toLp 2 volume)] with x h1 h2 h3
  simp only [Function.comp_apply] at h3
  rw [h1, h2, h3, paritySchwartz_apply]

/-- Parity conjugates position to `-x̂`: `Π̂ x̂ Π̂ = -x̂` on `𝓢(ℝ, ℂ)`. -/
theorem paritySchwartz_posOp_paritySchwartz :
    paritySchwartz.toContinuousLinearMap.comp (posOp.comp paritySchwartz.toContinuousLinearMap) =
      -posOp := by
  ext ψ x
  simp [posOp_apply]

private lemma deriv_paritySchwartz (ψ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    deriv (fun y : ℝ ↦ paritySchwartz ψ y) (-x) = -deriv (ψ : ℝ → ℂ) x := by
  have hfun : (fun y : ℝ ↦ paritySchwartz ψ y) = fun y : ℝ ↦ (ψ : ℝ → ℂ) (-y) := by
    funext y; exact paritySchwartz_apply ψ y
  have hd : HasDerivAt (fun y : ℝ ↦ (ψ : ℝ → ℂ) (-y))
      ((-1 : ℝ) • deriv (ψ : ℝ → ℂ) (-(-x))) (-x) :=
    (ψ.differentiableAt (x := -(-x))).hasDerivAt.scomp (-x) (hasDerivAt_neg (-x))
  rw [hfun, hd.deriv, neg_neg, neg_smul, one_smul]

/-- Parity conjugates momentum to `-p̂`: `Π̂ p̂ Π̂ = -p̂` on `𝓢(ℝ, ℂ)`. -/
theorem paritySchwartz_momOp_paritySchwartz :
    paritySchwartz.toContinuousLinearMap.comp (momOp.comp paritySchwartz.toContinuousLinearMap) =
      -momOp := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    neg_apply, paritySchwartz_apply, momOp_apply]
  change -Complex.I * deriv (fun y : ℝ ↦ paritySchwartz ψ y) (-x) =
      -(-Complex.I * deriv (ψ : ℝ → ℂ) x)
  rw [deriv_paritySchwartz]
  ring

/-- Parity conjugates annihilation to `-â`: `Π̂ â Π̂ = -â` on `𝓢(ℝ, ℂ)`. -/
theorem paritySchwartz_annihilateOp_paritySchwartz :
    paritySchwartz.toContinuousLinearMap.comp
        (annihilateOp.comp paritySchwartz.toContinuousLinearMap) =
      -annihilateOp := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    neg_apply, paritySchwartz_apply, annihilateOp_apply]
  change (Real.sqrt 2 : ℂ)⁻¹ *
      (((-x : ℝ) : ℂ) * paritySchwartz ψ (-x) +
        deriv (fun y : ℝ ↦ paritySchwartz ψ y) (-x)) =
      -((Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * ψ x + deriv (ψ : ℝ → ℂ) x))
  rw [paritySchwartz_apply, neg_neg, deriv_paritySchwartz]
  push_cast
  ring

/-- Parity conjugates creation to `-â†`: `Π̂ â† Π̂ = -â†` on `𝓢(ℝ, ℂ)`. -/
theorem paritySchwartz_createOp_paritySchwartz :
    paritySchwartz.toContinuousLinearMap.comp
        (createOp.comp paritySchwartz.toContinuousLinearMap) =
      -createOp := by
  ext ψ x
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    neg_apply, paritySchwartz_apply, createOp_apply]
  change (Real.sqrt 2 : ℂ)⁻¹ *
      (((-x : ℝ) : ℂ) * paritySchwartz ψ (-x) -
        deriv (fun y : ℝ ↦ paritySchwartz ψ y) (-x)) =
      -((Real.sqrt 2 : ℂ)⁻¹ * ((x : ℂ) * ψ x - deriv (ψ : ℝ → ℂ) x))
  rw [paritySchwartz_apply, neg_neg, deriv_paritySchwartz]
  push_cast
  ring

/-- Parity-group average of `x̂` vanishes: `(1/2)(I x̂ I + Π̂ x̂ Π̂) = 0`
(Sec. 3.4, `main.tex:382`, Eq. `(51)`). -/
theorem parity_posOp_average :
    (2 : ℂ)⁻¹ •
      (posOp +
        paritySchwartz.toContinuousLinearMap.comp
          (posOp.comp paritySchwartz.toContinuousLinearMap)) = 0 := by
  rw [paritySchwartz_posOp_paritySchwartz, add_neg_cancel, smul_zero]

/-- Parity-group average of `p̂` vanishes: `(1/2)(I p̂ I + Π̂ p̂ Π̂) = 0`
(Sec. 3.4, `main.tex:382`, Eq. `(51)`). -/
theorem parity_momOp_average :
    (2 : ℂ)⁻¹ •
      (momOp +
        paritySchwartz.toContinuousLinearMap.comp
          (momOp.comp paritySchwartz.toContinuousLinearMap)) = 0 := by
  rw [paritySchwartz_momOp_paritySchwartz, add_neg_cancel, smul_zero]

/-- Parity conjugation superoperator `ρ ↦ Π̂ ρ Π̂` on `TraceClassEnd CVHilbert`. -/
def parityChannel : TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  unitaryConjOfEquiv parityOp

theorem parityChannel_def : parityChannel = unitaryConjOfEquiv parityOp :=
  parityChannel.eq_1

theorem isTraceClassCPTP_parityChannel : IsTraceClassCPTP parityChannel := by
  rw [parityChannel_def]
  exact isTraceClassCPTP_unitaryConjOfEquiv parityOp

@[simp]
theorem parityChannel_comp_parityChannel :
    parityChannel.comp parityChannel = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [parityChannel_def]
  simpa only [parityOp_symm] using unitaryConjOfEquiv_comp_symm parityOp

/-! ### Phase rotations `e^{-i θ â† â}` and `R_θ = e^{-i θ â â†}` -/

/-- Unitary dilation `L²(ℝ; ℂ) ≃ₗᵢ[ℂ] L²(ℝ; ℂ)` by `√(2π)` relating standard physics Hermite
functions to Gabor `2π`-scaled Hermite functions. -/
def hermiteScaleEquiv : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  Gabor.dilateLp (Real.sqrt (2 * Real.pi)) (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos))

theorem hermiteScaleEquiv_def :
    hermiteScaleEquiv =
      Gabor.dilateLp (Real.sqrt (2 * Real.pi)) (Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)) :=
  hermiteScaleEquiv.eq_1

private lemma hermiteScale_pos : 0 < Real.sqrt (2 * Real.pi) :=
  Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)

private lemma hermiteScaleEquiv_symm_hermiteFunctionLp (n : ℕ) :
    hermiteScaleEquiv.symm (TauCeti.hermiteFunctionLp ℂ n) =
      TauCeti.twoPiHermiteFunctionLp ℂ n := by
  apply Lp.ext
  have hinv_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := inv_pos.mpr hermiteScale_pos
  have hqmp := Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hermiteScale_pos.ne'
  have hcoe :
      (⇑(hermiteScaleEquiv.symm (TauCeti.hermiteFunctionLp ℂ n)) : ℝ → ℂ) =ᵐ[volume]
        Gabor.dilateFun (Real.sqrt (2 * Real.pi))⁻¹
          (TauCeti.hermiteFunctionLp ℂ n) := by
    rw [hermiteScaleEquiv_def, Gabor.dilateLp_symm]
    exact Gabor.coeFn_dilateLp hinv_pos _
  filter_upwards [hcoe, hqmp.ae_eq_comp (TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n),
    TauCeti.coeFn_twoPiHermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2 hx3
  simp only [Function.comp_apply, Gabor.dilateFun_apply, div_inv_eq_mul,
    RCLike.algebraMap_eq_ofReal] at hx1 hx2 hx3
  have hcomp :
      (TauCeti.hermiteFunctionLp ℂ n : ℝ → ℂ) (x * Real.sqrt (2 * Real.pi)) =
        (TauCeti.hermiteFunction n (Real.sqrt (2 * Real.pi) * x) : ℂ) := by
    simpa [mul_comm] using hx2
  rw [hx1, hx3, hcomp, TauCeti.twoPiHermiteFunction_def, Real.sqrt_inv, Complex.ofReal_inv,
    inv_inv]
  push_cast
  rfl

private lemma hermiteScaleEquiv_twoPiHermiteFunctionLp (n : ℕ) :
    hermiteScaleEquiv (TauCeti.twoPiHermiteFunctionLp ℂ n) = TauCeti.hermiteFunctionLp ℂ n := by
  rw [← hermiteScaleEquiv_symm_hermiteFunctionLp n, LinearIsometryEquiv.apply_symm_apply]

/-- Number-operator phase rotation `e^{-i θ â† â} : CVHilbert ≃ₗᵢ[ℂ] CVHilbert` acting on
Hermite basis states by `|n⟩ ↦ e^{-i θ n} |n⟩`. -/
def numberRotationOp (θ : ℝ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  hermiteScaleEquiv.symm.trans ((Gabor.fractionalFourier θ).trans hermiteScaleEquiv)

theorem numberRotationOp_def (θ : ℝ) :
    numberRotationOp θ =
      hermiteScaleEquiv.symm.trans ((Gabor.fractionalFourier θ).trans hermiteScaleEquiv) :=
  numberRotationOp.eq_1 θ

@[simp]
theorem numberRotationOp_hermiteFunctionLp (θ : ℝ) (n : ℕ) :
    numberRotationOp θ (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ)) • TauCeti.hermiteFunctionLp ℂ n := by
  rw [numberRotationOp_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    hermiteScaleEquiv_symm_hermiteFunctionLp, Gabor.fractionalFourier_twoPiHermiteFunctionLp,
    map_smul, hermiteScaleEquiv_twoPiHermiteFunctionLp]

@[simp]
theorem numberRotationOp_zero :
    numberRotationOp 0 = LinearIsometryEquiv.refl ℂ CVHilbert := by
  ext ψ
  simp [numberRotationOp_def]

theorem numberRotationOp_add (θ₁ θ₂ : ℝ) (ψ : CVHilbert) :
    numberRotationOp (θ₁ + θ₂) ψ = numberRotationOp θ₁ (numberRotationOp θ₂ ψ) := by
  simp [numberRotationOp_def, Gabor.fractionalFourier_add]

@[simp]
theorem numberRotationOp_symm (θ : ℝ) : (numberRotationOp θ).symm = numberRotationOp (-θ) := by
  ext ψ
  simp [numberRotationOp_def, Gabor.fractionalFourier_symm]

/-- At angle `π / 2`, `numberRotationOp (π / 2)` is the unitary Fourier transform conjugated by
`hermiteScaleEquiv`. -/
theorem numberRotationOp_pi_div_two :
    numberRotationOp (Real.pi / 2) =
      hermiteScaleEquiv.symm.trans
        ((Lp.fourierTransformₗᵢ ℝ ℂ).trans hermiteScaleEquiv) := by
  rw [numberRotationOp_def, Gabor.fractionalFourier_pi_div_two]

/-- At angle `π`, `numberRotationOp π` equals spatial parity `parityOp`. -/
theorem numberRotationOp_pi : numberRotationOp Real.pi = parityOp := by
  refine LinearIsometryEquiv.ext fun ψ ↦ (TauCeti.hermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  have hL : ⟪TauCeti.hermiteFunctionLp ℂ n, numberRotationOp Real.pi ψ⟫_ℂ =
      ⟪(numberRotationOp Real.pi).symm (TauCeti.hermiteFunctionLp ℂ n), ψ⟫_ℂ := by
    have h := (numberRotationOp Real.pi).inner_map_map
      ((numberRotationOp Real.pi).symm (TauCeti.hermiteFunctionLp ℂ n)) ψ
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  have hR : ⟪TauCeti.hermiteFunctionLp ℂ n, parityOp ψ⟫_ℂ =
      ⟪parityOp (TauCeti.hermiteFunctionLp ℂ n), ψ⟫_ℂ := by
    have h := parityOp.inner_map_map (parityOp (TauCeti.hermiteFunctionLp ℂ n)) ψ
    rwa [parityOp_parityOp] at h
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    TauCeti.coe_hermiteHilbertBasis, hL, hR, numberRotationOp_symm,
    numberRotationOp_hermiteFunctionLp, parityOp_hermiteFunctionLp]
  have hexp : Complex.exp (-Complex.I * ((-Real.pi : ℝ) : ℂ) * (n : ℂ)) = (-1 : ℂ) ^ n := by
    rw [show -Complex.I * ((-Real.pi : ℝ) : ℂ) * (n : ℂ) =
      (n : ℂ) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_pi_mul_I]
  rw [hexp]

/-- Strong continuity `θ ↦ numberRotationOp θ ψ` on `CVHilbert`. -/
theorem continuous_numberRotationOp (ψ : CVHilbert) :
    Continuous (fun θ : ℝ ↦ numberRotationOp θ ψ) := by
  have hhas := (TauCeti.hermiteHilbertBasis ℂ).hasSum_repr ψ
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hhas.tendsto_sum_nat) (ε / 3) (by positivity)
  let σ : CVHilbert :=
    ∑ n ∈ Finset.range N, (TauCeti.hermiteHilbertBasis ℂ).repr ψ n •
      TauCeti.hermiteFunctionLp ℂ n
  have hσ_dist : ‖ψ - σ‖ < ε / 3 := by
    simpa [σ, TauCeti.coe_hermiteHilbertBasis, dist_eq_norm, norm_sub_rev] using hN N le_rfl
  have hcont_σ : Continuous (fun θ : ℝ ↦ numberRotationOp θ σ) := by
    have heq : (fun θ : ℝ ↦ numberRotationOp θ σ) =
        fun θ : ℝ ↦ ∑ n ∈ Finset.range N,
          ((TauCeti.hermiteHilbertBasis ℂ).repr ψ n *
            Complex.exp (-Complex.I * (θ : ℂ) * (n : ℂ))) •
              TauCeti.hermiteFunctionLp ℂ n := by
      funext θ
      simp only [σ, map_sum, map_smul, numberRotationOp_hermiteFunctionLp, smul_smul]
    rw [heq]
    induction Finset.range N using Finset.induction with
    | empty => simpa using continuous_const
    | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      have hterm : Continuous (fun θ : ℝ ↦
          ((TauCeti.hermiteHilbertBasis ℂ).repr ψ k *
            Complex.exp (-Complex.I * (θ : ℂ) * (k : ℂ))) •
              TauCeti.hermiteFunctionLp ℂ k) := by
        fun_prop
      exact hterm.add ih
  have hσ_ev := Metric.tendsto_nhds.mp (hcont_σ.continuousAt.tendsto (x := θ₀)) (ε / 3)
    (by positivity)
  filter_upwards [hσ_ev] with θ hθ
  have h1 : ‖numberRotationOp θ ψ - numberRotationOp θ σ‖ = ‖ψ - σ‖ := by
    rw [← map_sub, (numberRotationOp θ).norm_map]
  have h2 : ‖numberRotationOp θ₀ σ - numberRotationOp θ₀ ψ‖ = ‖ψ - σ‖ := by
    rw [← map_sub, norm_sub_rev, (numberRotationOp θ₀).norm_map]
  have h3 : ‖numberRotationOp θ σ - numberRotationOp θ₀ σ‖ < ε / 3 := by
    simpa [dist_eq_norm] using hθ
  rw [dist_eq_norm]
  calc
    ‖numberRotationOp θ ψ - numberRotationOp θ₀ ψ‖
        = ‖(numberRotationOp θ ψ - numberRotationOp θ σ) +
            ((numberRotationOp θ σ - numberRotationOp θ₀ σ) +
              (numberRotationOp θ₀ σ - numberRotationOp θ₀ ψ))‖ := by
          congr 1; abel
    _ ≤ ‖numberRotationOp θ ψ - numberRotationOp θ σ‖ +
          (‖numberRotationOp θ σ - numberRotationOp θ₀ σ‖ +
            ‖numberRotationOp θ₀ σ - numberRotationOp θ₀ ψ‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

private lemma norm_exp_neg_I_mul (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private def unitScalarEquiv (u : ℂ) (hu : ‖u‖ = 1) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert where
  toFun ψ := u • ψ
  invFun ψ := u⁻¹ • ψ
  map_add' _ _ := smul_add _ _ _
  map_smul' c ψ := smul_comm u c ψ
  left_inv ψ := by
    have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hu0, one_smul]
  right_inv ψ := by
    have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hu0, one_smul]
  norm_map' ψ := by change ‖u • ψ‖ = ‖ψ‖; rw [norm_smul, hu, one_mul]

/-- Anti-normal-ordered phase rotation `R_θ = e^{-i θ â â†} = e^{-iθ} e^{-i θ â† â}` on
`CVHilbert` (Sec. 4.1 `main.tex:457` Eq. `(61)` and Sec. 4.3 `main.tex:566` Eq. `(79)`). -/
def phaseRotationOp (θ : ℝ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  (numberRotationOp θ).trans
    (unitScalarEquiv (Complex.exp (-Complex.I * (θ : ℂ))) (norm_exp_neg_I_mul θ))

theorem phaseRotationOp_def (θ : ℝ) (ψ : CVHilbert) :
    phaseRotationOp θ ψ = Complex.exp (-Complex.I * (θ : ℂ)) • numberRotationOp θ ψ := by
  rw [phaseRotationOp]
  rfl

@[simp]
theorem phaseRotationOp_hermiteFunctionLp (θ : ℝ) (n : ℕ) :
    phaseRotationOp θ (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (-Complex.I * (θ : ℂ) * ((n : ℂ) + 1)) • TauCeti.hermiteFunctionLp ℂ n := by
  rw [phaseRotationOp_def, numberRotationOp_hermiteFunctionLp, smul_smul, ← Complex.exp_add]
  congr 2
  ring

@[simp]
theorem phaseRotationOp_zero :
    phaseRotationOp 0 = LinearIsometryEquiv.refl ℂ CVHilbert := by
  ext ψ
  simp [phaseRotationOp_def]

theorem phaseRotationOp_add (θ₁ θ₂ : ℝ) (ψ : CVHilbert) :
    phaseRotationOp (θ₁ + θ₂) ψ = phaseRotationOp θ₁ (phaseRotationOp θ₂ ψ) := by
  simp only [phaseRotationOp_def, numberRotationOp_add, map_smul, smul_smul, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp]
theorem phaseRotationOp_symm (θ : ℝ) : (phaseRotationOp θ).symm = phaseRotationOp (-θ) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  apply (phaseRotationOp θ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← phaseRotationOp_add, add_neg_cancel,
    phaseRotationOp_zero]
  rfl

/-- Periodicity `R_{2π} = 1` on `CVHilbert`. -/
@[simp]
theorem phaseRotationOp_two_pi :
    phaseRotationOp (2 * Real.pi) = LinearIsometryEquiv.refl ℂ CVHilbert := by
  refine LinearIsometryEquiv.ext fun ψ ↦ (TauCeti.hermiteHilbertBasis ℂ).repr.injective ?_
  ext n
  have hL : ⟪TauCeti.hermiteFunctionLp ℂ n, phaseRotationOp (2 * Real.pi) ψ⟫_ℂ =
      ⟪(phaseRotationOp (2 * Real.pi)).symm (TauCeti.hermiteFunctionLp ℂ n), ψ⟫_ℂ := by
    have h := (phaseRotationOp (2 * Real.pi)).inner_map_map
      ((phaseRotationOp (2 * Real.pi)).symm (TauCeti.hermiteFunctionLp ℂ n)) ψ
    rwa [LinearIsometryEquiv.apply_symm_apply] at h
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    TauCeti.coe_hermiteHilbertBasis, hL, phaseRotationOp_symm, phaseRotationOp_hermiteFunctionLp]
  have hexp : Complex.exp (-Complex.I * (-(2 * Real.pi) : ℝ) * ((n : ℂ) + 1)) = 1 := by
    rw [show -Complex.I * (-(2 * Real.pi) : ℝ) * ((n : ℂ) + 1) =
        ((n + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  rw [hexp, one_smul]
  rfl

theorem continuous_phaseRotationOp (ψ : CVHilbert) :
    Continuous (fun θ : ℝ ↦ phaseRotationOp θ ψ) := by
  have heq : (fun θ : ℝ ↦ phaseRotationOp θ ψ) =
      fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ)) • numberRotationOp θ ψ :=
    funext fun θ ↦ phaseRotationOp_def θ ψ
  rw [heq]
  exact (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).smul (continuous_numberRotationOp ψ)

/-- Phase-rotation conjugation channel `ℛ_θ[ρ] = R_θ ρ R_θ†` on `TraceClassEnd CVHilbert`. -/
def rotChannel (θ : ℝ) : TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  unitaryConjOfEquiv (phaseRotationOp θ)

theorem rotChannel_def (θ : ℝ) : rotChannel θ = unitaryConjOfEquiv (phaseRotationOp θ) :=
  rotChannel.eq_1 θ

theorem rotChannel_eq_numberRotationOp (θ : ℝ) :
    rotChannel θ = unitaryConjOfEquiv (numberRotationOp θ) := by
  apply ContinuousLinearMap.ext
  intro ρ
  apply OperatorGauge.Carrier.ext
  rw [rotChannel_def, unitaryConjOfEquiv_def, unitaryConjOfEquiv_def,
    TauCeti.toContinuousLinearMap_unitaryConjCLM, TauCeti.toContinuousLinearMap_unitaryConjCLM]
  ext ψ
  have h2 : ContinuousLinearMap.adjoint (equivToCLM (phaseRotationOp θ)) ψ =
      Complex.exp (Complex.I * (θ : ℂ)) • (numberRotationOp θ).symm ψ := by
    rw [adjoint_equivToCLM, phaseRotationOp_symm, equivToCLM_apply, phaseRotationOp_def]
    simp
  simp only [ContinuousLinearMap.comp_apply, h2]
  rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul]
  have h1' : equivToCLM (phaseRotationOp θ)
      (ρ.toContinuousLinearMap ((numberRotationOp θ).symm ψ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) •
        equivToCLM (numberRotationOp θ)
          (ρ.toContinuousLinearMap ((numberRotationOp θ).symm ψ)) := by
    simpa [equivToCLM_apply] using
      phaseRotationOp_def θ (ρ.toContinuousLinearMap ((numberRotationOp θ).symm ψ))
  have hexp : Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  rw [h1', smul_smul, mul_comm (Complex.exp (Complex.I * (θ : ℂ))), hexp, one_smul]
  simp [adjoint_equivToCLM]

theorem isTraceClassCPTP_rotChannel (θ : ℝ) : IsTraceClassCPTP (rotChannel θ) := by
  rw [rotChannel_def]
  exact isTraceClassCPTP_unitaryConjOfEquiv (phaseRotationOp θ)

@[simp]
theorem rotChannel_zero :
    rotChannel 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [rotChannel_def, phaseRotationOp_zero, unitaryConjOfEquiv_refl]

theorem rotChannel_add (θ₁ θ₂ : ℝ) :
    (rotChannel θ₁).comp (rotChannel θ₂) = rotChannel (θ₁ + θ₂) := by
  rw [rotChannel_def, rotChannel_def, rotChannel_def, unitaryConjOfEquiv_comp]
  congr 1
  ext ψ
  simp [phaseRotationOp_add]

@[simp]
theorem rotChannel_pi : rotChannel Real.pi = parityChannel := by
  rw [rotChannel_eq_numberRotationOp, numberRotationOp_pi, parityChannel_def]

@[simp]
theorem rotChannel_two_pi :
    rotChannel (2 * Real.pi) = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [rotChannel_def, phaseRotationOp_two_pi, unitaryConjOfEquiv_refl]

/-! ### Phase-rotation conjugation on Fock states -/

private lemma toLp_smul_hermite (a : ℂ) (φ : 𝓢(ℝ, ℂ)) :
    (a • φ).toLp 2 volume = a • φ.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(a • φ).coeFn_toLp 2 volume, Lp.coeFn_smul a (φ.toLp 2 volume),
    φ.coeFn_toLp 2 volume] with x h1 h2 h3
  simp only [Pi.smul_apply, smul_eq_mul, smul_apply] at h1 h2
  rw [h1, h2, h3]

/-- Exact phase-rotation conjugation of `â^p` on Fock states (repaired Sec. 4.1 `main.tex:464`,
Sec. 4.3 `main.tex:570–574`): `e^{i ω â â†} â^p e^{-i ω â â†} |n⟩ = e^{-i p ω} â^p |n⟩`. -/
theorem phaseRotationOp_conj_annihilateOp_pow_hermite (ω : ℝ) (p n : ℕ) :
    let eig : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * ((n : ℂ) + 1))
    (phaseRotationOp ω).symm (((annihilateOp^[p]) (eig • hermiteSchwartzℂ n)).toLp 2) =
      Complex.exp (-Complex.I * (p : ℂ) * (ω : ℂ)) •
        ((annihilateOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := by
  intro eig
  obtain ⟨c, _, hlt, hpow⟩ := annihilateOp_pow_hermiteSchwartzℂ p n
  have heq : (annihilateOp^[p]) (eig • hermiteSchwartzℂ n) =
      (eig * (c : ℂ)) • hermiteSchwartzℂ (n - p) := by
    rw [iterate_clm_smul, hpow, smul_smul]
  rw [heq, hpow, toLp_smul_hermite, toLp_smul_hermite, map_smul]
  by_cases hnp : n < p
  · have hc0 : c = 0 := hlt hnp
    simp [hc0]
  · have hle : p ≤ n := Nat.le_of_not_lt hnp
    rw [toLp_hermiteSchwartzℂ, phaseRotationOp_symm, phaseRotationOp_hermiteFunctionLp,
      smul_smul, smul_smul]
    congr 1
    have hcast : ((n - p : ℕ) : ℂ) = (n : ℂ) - (p : ℂ) := by
      exact_mod_cast (Int.ofNat_sub hle).symm
    rw [hcast, mul_right_comm eig (c : ℂ)]
    simp only [eig]
    rw [← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Exact phase-rotation conjugation of `(â†)^p` on Fock states:
`e^{i ω â â†} (â†)^p e^{-i ω â â†} |n⟩ = e^{+i p ω} (â†)^p |n⟩`. -/
theorem phaseRotationOp_conj_createOp_pow_hermite (ω : ℝ) (p n : ℕ) :
    let eig : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * ((n : ℂ) + 1))
    (phaseRotationOp ω).symm (((createOp^[p]) (eig • hermiteSchwartzℂ n)).toLp 2) =
      Complex.exp (Complex.I * (p : ℂ) * (ω : ℂ)) •
        ((createOp^[p]) (hermiteSchwartzℂ n)).toLp 2 := by
  intro eig
  obtain ⟨c, _, hpow⟩ := createOp_pow_hermiteSchwartzℂ p n
  have heq : (createOp^[p]) (eig • hermiteSchwartzℂ n) =
      (eig * (c : ℂ)) • hermiteSchwartzℂ (n + p) := by
    rw [iterate_clm_smul, hpow, smul_smul]
  rw [heq, hpow, toLp_smul_hermite, toLp_smul_hermite, map_smul]
  rw [toLp_hermiteSchwartzℂ, phaseRotationOp_symm, phaseRotationOp_hermiteFunctionLp,
    smul_smul, smul_smul]
  congr 1
  rw [mul_right_comm eig (c : ℂ)]
  simp only [eig]
  rw [← Complex.exp_add]
  congr 2
  push_cast
  ring

end Papers.arxiv_2307_02059
