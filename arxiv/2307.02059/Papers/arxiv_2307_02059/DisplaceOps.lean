module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.PhaseRotations
public import PaperLib.Analysis.Metaplectic.TimeFrequencyShift

/-!
# Weyl Displacement Operators and Displacement Channels

Weyl displacement unitaries `D̂(α) = exp(α â† - α* â)` and displacement CPTP channels
`𝒟(α)[ρ] = D̂(α) ρ D̂(α)†` on `CVHilbert := L²(ℝ; ℂ)` and `TraceClassEnd CVHilbert` for
`arXiv:2307.02059v1`:

* Realization of `displaceOp α` via `Metaplectic.symmTFShiftLp`, explicit `L²` formula
  `coeFn_displaceOp`, Weyl composition law `displaceOp_add`, and parity inversion
  `parityOp_displaceOp_parityOp`.
* Superoperator channel `displaceChannel α`, exact superoperator additivity `displaceChannel_add`,
  parity inversion `parityChannel_comp_displaceChannel_comp_parityChannel`, phase-rotation
  covariance `rotChannel_conj_displaceChannel`, and strong/trace-norm continuity.

## Main declarations

* `Papers.arxiv_2307_02059.displaceOp`
* `Papers.arxiv_2307_02059.displaceChannel`
* `Papers.arxiv_2307_02059.displaceChannel_add`
* `Papers.arxiv_2307_02059.parityChannel_comp_displaceChannel_comp_parityChannel`
* `Papers.arxiv_2307_02059.continuous_displaceChannel_apply`

## Source correspondence

* `sec:setup` (`\label{sec:setup}`, `main.tex:82`, Eq. `(3)`): `displaceOp`, `displaceChannel`.
* `sec:DD-picture-for-D`: `parityOp_displaceOp_parityOp`,
  `parityChannel_comp_displaceChannel_comp_parityChannel`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap TauCeti
open Compat
open scoped ENNReal InnerProductSpace Real

/-- Shared continuity lemma for two-parameter compositions of strongly continuous isometric
families. -/
theorem continuous_isometric_pair {X Y H : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : X → (H ≃ₗᵢ[ℂ] H)) (V : Y → (H ≃ₗᵢ[ℂ] H))
    (hU : ∀ ψ, Continuous (fun x ↦ U x ψ)) (hV : ∀ ψ, Continuous (fun y ↦ V y ψ)) (ψ : H) :
    Continuous (fun p : X × Y ↦ V p.2 (U p.1 ψ)) := by
  rw [continuous_iff_continuousAt]
  intro ⟨x₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hx := Metric.tendsto_nhds.mp ((hU ψ).continuousAt.tendsto (x := x₀)) (ε / 2) (by positivity)
  have hy := Metric.tendsto_nhds.mp ((hV (U x₀ ψ)).continuousAt.tendsto (x := y₀)) (ε / 2)
    (by positivity)
  filter_upwards [continuous_fst.tendsto (x₀, y₀) hx,
    continuous_snd.tendsto (x₀, y₀) hy] with ⟨x, y⟩ hxp hyp
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, dist_eq_norm] at hxp hyp ⊢
  calc
    ‖V y (U x ψ) - V y₀ (U x₀ ψ)‖
        = ‖(V y (U x ψ) - V y (U x₀ ψ)) + (V y (U x₀ ψ) - V y₀ (U x₀ ψ))‖ := by congr 1; abel
    _ ≤ ‖V y (U x ψ) - V y (U x₀ ψ)‖ + ‖V y (U x₀ ψ) - V y₀ (U x₀ ψ)‖ := norm_add_le _ _
    _ = ‖U x ψ - U x₀ ψ‖ + ‖V y (U x₀ ψ) - V y₀ (U x₀ ψ)‖ := by
          rw [← map_sub, (V y).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hxp hyp
    _ = ε := add_halves ε

/-- Weyl displacement unitary `D̂(α) = exp(α â† - α* â)` on `L²(ℝ; ℂ)` (Sec. 2.2,
`main.tex:82`, Eq. `(3)`), realized canonically via `Metaplectic.symmTFShiftLp`. -/
def displaceOp (α : ℂ) : CVHilbert ≃ₗᵢ[ℂ] CVHilbert :=
  Metaplectic.symmTFShiftLp (2 : ℝ≥0∞)
    (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im)

theorem displaceOp_def (α : ℂ) :
    displaceOp α =
      Metaplectic.symmTFShiftLp (2 : ℝ≥0∞)
        (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im) :=
  displaceOp.eq_1 α

theorem coeFn_displaceOp (α : ℂ) (ψ : CVHilbert) :
    (⇑(displaceOp α ψ) : ℝ → ℂ) =ᵐ[volume] fun x ↦
      Complex.exp (-Complex.I * (α.re * α.im : ℝ)) *
        Complex.exp (Complex.I * (Real.sqrt 2 * α.im * x : ℝ)) *
        ψ (x - Real.sqrt 2 * α.re) := by
  filter_upwards [Metaplectic.coeFn_symmTFShiftLp (2 : ℝ≥0∞)
    (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im) ψ] with x hx
  rw [displaceOp_def, hx]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h1 : -Real.pi * Complex.I *
      ((⟪Real.sqrt 2 / (2 * Real.pi) * α.im, Real.sqrt 2 * α.re⟫_ℝ : ℝ) : ℂ) =
      -Complex.I * ((α.re * α.im : ℝ) : ℂ) := by
    rw [RCLike.inner_apply, conj_trivial]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
    have hr : Real.pi * (Real.sqrt 2 / (2 * Real.pi) * α.im * (Real.sqrt 2 * α.re)) =
        α.re * α.im := by
      calc
        Real.pi * (Real.sqrt 2 / (2 * Real.pi) * α.im * (Real.sqrt 2 * α.re))
          = (Real.pi / (2 * Real.pi)) * (Real.sqrt 2 * Real.sqrt 2) * (α.re * α.im) := by ring
        _ = (1 / 2) * 2 * (α.re * α.im) := by rw [hsq]; field_simp [Real.pi_ne_zero]
        _ = α.re * α.im := by ring
    have hrC : (Real.pi : ℂ) *
        ((Real.sqrt 2 : ℂ) / (2 * Real.pi) * α.im * ((Real.sqrt 2 : ℂ) * α.re)) =
        (α.re : ℂ) * (α.im : ℂ) := by
      exact_mod_cast hr
    push_cast
    calc
      -↑Real.pi * Complex.I * (↑√2 * ↑α.re * (↑√2 / (2 * ↑Real.pi) * ↑α.im))
        = -Complex.I * (↑Real.pi * (↑√2 / (2 * ↑Real.pi) * ↑α.im * (↑√2 * ↑α.re))) := by ring
      _ = -Complex.I * (↑α.re * ↑α.im) := by rw [hrC]
  have h2 : Metaplectic.modulateChar (Real.sqrt 2 / (2 * Real.pi) * α.im) x =
      Complex.exp (Complex.I * ((Real.sqrt 2 * α.im * x : ℝ) : ℂ)) := by
    rw [Metaplectic.modulateChar_def, RCLike.inner_apply, conj_trivial]
    congr 1
    push_cast
    field_simp [hpi]
  rw [h1, h2]

@[simp]
theorem displaceOp_zero : displaceOp 0 = LinearIsometryEquiv.refl ℂ CVHilbert := by
  ext ψ
  simp [displaceOp_def]

@[simp]
theorem displaceOp_symm (α : ℂ) : (displaceOp α).symm = displaceOp (-α) := by
  ext ψ
  simp [displaceOp_def]

/-- Weyl composition law `D̂(α₁ + α₂) = exp (i (Re α₁ Im α₂ - Im α₁ Re α₂)) D̂(α₁) D̂(α₂)`. -/
theorem displaceOp_add (α₁ α₂ : ℂ) (ψ : CVHilbert) :
    displaceOp (α₁ + α₂) ψ =
      Complex.exp (Complex.I * ((α₁.re * α₂.im - α₁.im * α₂.re : ℝ) : ℂ)) •
        displaceOp α₁ (displaceOp α₂ ψ) := by
  simp only [displaceOp_def]
  have hre : Real.sqrt 2 * (α₁ + α₂).re = Real.sqrt 2 * α₁.re + Real.sqrt 2 * α₂.re := by
    simp [mul_add]
  have him : Real.sqrt 2 / (2 * Real.pi) * (α₁ + α₂).im =
      Real.sqrt 2 / (2 * Real.pi) * α₁.im + Real.sqrt 2 / (2 * Real.pi) * α₂.im := by
    simp [mul_add]
  rw [hre, him, Metaplectic.symmTFShiftLp_add]
  congr 2
  simp only [RCLike.inner_apply, conj_trivial]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hcalc : Real.pi *
      (Real.sqrt 2 / (2 * Real.pi) * α₂.im * (Real.sqrt 2 * α₁.re) -
        Real.sqrt 2 / (2 * Real.pi) * α₁.im * (Real.sqrt 2 * α₂.re)) =
      α₁.re * α₂.im - α₁.im * α₂.re := by
    have hp := Real.pi_ne_zero
    calc
      Real.pi *
          (Real.sqrt 2 / (2 * Real.pi) * α₂.im * (Real.sqrt 2 * α₁.re) -
            Real.sqrt 2 / (2 * Real.pi) * α₁.im * (Real.sqrt 2 * α₂.re))
        = (Real.pi / (2 * Real.pi)) * (Real.sqrt 2 * Real.sqrt 2) *
            (α₁.re * α₂.im - α₁.im * α₂.re) := by ring
      _ = (1 / 2) * 2 * (α₁.re * α₂.im - α₁.im * α₂.re) := by
            rw [hsq]; field_simp [hp]
      _ = α₁.re * α₂.im - α₁.im * α₂.re := by ring
  have hcalcC : (Real.pi : ℂ) *
      ((Real.sqrt 2 : ℂ) / (2 * Real.pi) * α₂.im * ((Real.sqrt 2 : ℂ) * α₁.re) -
        (Real.sqrt 2 : ℂ) / (2 * Real.pi) * α₁.im * ((Real.sqrt 2 : ℂ) * α₂.re)) =
      (α₁.re : ℂ) * α₂.im - (α₁.im : ℂ) * α₂.re := by
    exact_mod_cast hcalc
  push_cast
  calc
    ↑Real.pi * Complex.I *
        (↑√2 / (2 * ↑Real.pi) * ↑α₂.im * (↑√2 * ↑α₁.re) -
          ↑√2 * ↑α₂.re * (↑√2 / (2 * ↑Real.pi) * ↑α₁.im))
      = Complex.I * (↑Real.pi *
          (↑√2 / (2 * ↑Real.pi) * ↑α₂.im * (↑√2 * ↑α₁.re) -
            ↑√2 / (2 * ↑Real.pi) * ↑α₁.im * (↑√2 * ↑α₂.re))) := by ring
    _ = Complex.I * (↑α₁.re * ↑α₂.im - ↑α₁.im * ↑α₂.re) := by rw [hcalcC]

/-- Relation between Weyl `displaceOp` and Gabor `timeFreqShiftLp`. -/
theorem displaceOp_eq_smul_gaborTimeFreqShiftLp (α : ℂ) (ψ : CVHilbert) :
    displaceOp α ψ =
      Complex.exp (-Complex.I * ((α.re * α.im : ℝ) : ℂ)) •
        Gabor.timeFreqShiftLp (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im) ψ := by
  apply Lp.ext
  filter_upwards [coeFn_displaceOp α ψ,
    Lp.coeFn_smul (Complex.exp (-Complex.I * ((α.re * α.im : ℝ) : ℂ)))
      (Gabor.timeFreqShiftLp (Real.sqrt 2 * α.re) (Real.sqrt 2 / (2 * Real.pi) * α.im) ψ),
    Gabor.coeFn_timeFreqShiftLp (Real.sqrt 2 * α.re)
      (Real.sqrt 2 / (2 * Real.pi) * α.im) ψ] with x hx1 hx2 hx3
  simp only [Pi.smul_apply, smul_eq_mul, Gabor.timeFreqShiftFun_apply] at hx2 hx3
  rw [hx1, hx2, hx3]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfreq : 2 * (Real.pi : ℂ) * Complex.I *
      ((Real.sqrt 2 / (2 * Real.pi) * α.im : ℝ) : ℂ) * (x : ℂ) =
      Complex.I * ((Real.sqrt 2 * α.im * x : ℝ) : ℂ) := by
    push_cast; field_simp [hpi]
  rw [hfreq, mul_assoc]

/-- Parity inversion of displacement: `Π̂ D̂(α) Π̂ = D̂(-α)` (Sec. 3.4, `main.tex:376`,
Eq. `(50)`). -/
theorem parityOp_displaceOp_parityOp (α : ℂ) (ψ : CVHilbert) :
    parityOp (displaceOp α (parityOp ψ)) = displaceOp (-α) ψ := by
  rw [displaceOp_eq_smul_gaborTimeFreqShiftLp, displaceOp_eq_smul_gaborTimeFreqShiftLp,
    parityOp_def, map_smul, Gabor.timeFreqShiftLp_reflectLp, Gabor.reflectLp_reflectLp]
  simp [mul_neg, neg_mul]

/-- Weyl displacement channel `𝒟(α)[ρ] = D̂(α) ρ D̂(α)†` on `TraceClassEnd CVHilbert`. -/
def displaceChannel (α : ℂ) : TraceClassEnd CVHilbert →L[ℂ] TraceClassEnd CVHilbert :=
  unitaryConjOfEquiv (displaceOp α)

theorem displaceChannel_def (α : ℂ) : displaceChannel α = unitaryConjOfEquiv (displaceOp α) :=
  displaceChannel.eq_1 α

theorem isTraceClassCPTP_displaceChannel (α : ℂ) : IsTraceClassCPTP (displaceChannel α) := by
  rw [displaceChannel_def]
  exact isTraceClassCPTP_unitaryConjOfEquiv (displaceOp α)

@[simp]
theorem displaceChannel_zero :
    displaceChannel 0 = ContinuousLinearMap.id ℂ (TraceClassEnd CVHilbert) := by
  rw [displaceChannel_def, displaceOp_zero, unitaryConjOfEquiv_refl]

/-- Strict superoperator additivity `𝒟(α₁) ∘ 𝒟(α₂) = 𝒟(α₁ + α₂)`. -/
theorem displaceChannel_add (α₁ α₂ : ℂ) :
    (displaceChannel α₁).comp (displaceChannel α₂) = displaceChannel (α₁ + α₂) := by
  apply ContinuousLinearMap.ext
  intro ρ
  apply OperatorGauge.Carrier.ext
  rw [ContinuousLinearMap.comp_apply, displaceChannel_def, displaceChannel_def,
    displaceChannel_def, unitaryConjOfEquiv_def, unitaryConjOfEquiv_def, unitaryConjOfEquiv_def,
    TauCeti.toContinuousLinearMap_unitaryConjCLM, TauCeti.toContinuousLinearMap_unitaryConjCLM,
    TauCeti.toContinuousLinearMap_unitaryConjCLM]
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  let phase : ℂ := Complex.exp (Complex.I * ((α₁.re * α₂.im - α₁.im * α₂.re : ℝ) : ℂ))
  simp only [ContinuousLinearMap.comp_apply, equivToCLM_apply]
  rw [adjoint_equivToCLM, adjoint_equivToCLM, adjoint_equivToCLM,
    displaceOp_symm, displaceOp_symm, displaceOp_symm]
  simp only [equivToCLM_apply]
  have hneg : displaceOp (-(α₁ + α₂)) ψ = phase⁻¹ • displaceOp (-α₂) (displaceOp (-α₁) ψ) := by
    rw [show -(α₁ + α₂) = -α₂ + -α₁ by ring, displaceOp_add]
    congr 2
    rw [← Complex.exp_neg]
    congr 1
    simp only [Complex.neg_re, Complex.neg_im]
    push_cast
    ring
  rw [hneg, ContinuousLinearMap.map_smul, displaceOp_add]
  simp only [map_smul, smul_smul]
  have hmul : Complex.exp (Complex.I * ((α₁.re * α₂.im - α₁.im * α₂.re : ℝ) : ℂ)) * phase⁻¹ = 1 :=
    mul_inv_cancel₀ (Complex.exp_ne_zero _)
  change _ = (Complex.exp (Complex.I * ((α₁.re * α₂.im - α₁.im * α₂.re : ℝ) : ℂ)) *
      phase⁻¹) • displaceOp α₁ (displaceOp α₂ (ρ.toContinuousLinearMap
        (displaceOp (-α₂) (displaceOp (-α₁) ψ))))
  rw [hmul, one_smul]

/-- Parity superoperator inverts displacement channels: `Π ∘ 𝒟(α) ∘ Π = 𝒟(-α)`
(Sec. 3.4, `main.tex:376`, Eq. `(50)`). -/
theorem parityChannel_comp_displaceChannel_comp_parityChannel (α : ℂ) :
    (parityChannel.comp (displaceChannel α)).comp parityChannel = displaceChannel (-α) := by
  apply ContinuousLinearMap.ext
  intro ρ
  apply OperatorGauge.Carrier.ext
  simp only [ContinuousLinearMap.comp_apply, parityChannel_def, displaceChannel_def,
    unitaryConjOfEquiv_def, TauCeti.toContinuousLinearMap_unitaryConjCLM,
    adjoint_equivToCLM, parityOp_symm, displaceOp_symm]
  ext ψ
  simp only [ContinuousLinearMap.comp_apply, equivToCLM_apply]
  rw [parityOp_displaceOp_parityOp, parityOp_displaceOp_parityOp]

private lemma complex_mul_exp_re_im (θ : ℝ) (α : ℂ) :
    ((Complex.exp (Complex.I * (θ : ℂ)) * α).re,
      (Complex.exp (Complex.I * (θ : ℂ)) * α).im) =
      Gabor.rotPlane θ (α.re, α.im) := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
  ext <;>
    · simp [Gabor.rotPlane_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, Complex.sin_ofReal_im]
      ring

/-- Number-rotation conjugation of displacement:
`e^{iθ â†â} D̂(α) e^{-iθ â†â} = D̂(e^{iθ} α)`. -/
theorem numberRotationOp_conj_displaceOp (θ : ℝ) (α : ℂ) (ψ : CVHilbert) :
    (numberRotationOp θ).symm (displaceOp α (numberRotationOp θ ψ)) =
      displaceOp (Complex.exp (Complex.I * (θ : ℂ)) * α) ψ := by
  rw [displaceOp_eq_smul_gaborTimeFreqShiftLp, displaceOp_eq_smul_gaborTimeFreqShiftLp,
    numberRotationOp_symm]
  simp only [numberRotationOp_def, LinearIsometryEquiv.trans_apply, map_smul]
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos two_pos Real.pi_pos)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hsd : s = Real.sqrt 2 * Real.sqrt Real.pi := Real.sqrt_mul zero_le_two Real.pi
  have ha : (Real.sqrt 2 * α.re) / s = α.re / Real.sqrt Real.pi := by
    rw [hsd]; field_simp [(Real.sqrt_pos.2 zero_lt_two).ne', (Real.sqrt_pos.2 Real.pi_pos).ne']
  have hb : s * (Real.sqrt 2 / (2 * Real.pi) * α.im) = α.im / Real.sqrt Real.pi := by
    rw [hsd]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.sqrt 2 * Real.sqrt Real.pi * (Real.sqrt 2 / (2 * Real.pi) * α.im)
        = ((Real.sqrt 2 * Real.sqrt 2) / 2) * (Real.sqrt Real.pi / Real.pi) * α.im := by ring
      _ = (2 / 2) * (Real.sqrt Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) * α.im := by
            rw [hs2, hsqpi]
      _ = α.im / Real.sqrt Real.pi := by
            field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
  have hdil1 :
      hermiteScaleEquiv.symm (Gabor.timeFreqShiftLp (Real.sqrt 2 * α.re)
          (Real.sqrt 2 / (2 * Real.pi) * α.im) (hermiteScaleEquiv
            (Gabor.fractionalFourier θ (hermiteScaleEquiv.symm ψ)))) =
        Gabor.timeFreqShiftLp (α.re / Real.sqrt Real.pi) (α.im / Real.sqrt Real.pi)
          (Gabor.fractionalFourier θ (hermiteScaleEquiv.symm ψ)) := by
    apply hermiteScaleEquiv.injective
    rw [LinearIsometryEquiv.apply_symm_apply, hermiteScaleEquiv_def, Gabor.dilateLp_def,
      Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero hs.ne')]
    have hha : (α.re / Real.sqrt Real.pi) / s⁻¹ = Real.sqrt 2 * α.re := by
      rw [div_inv_eq_mul, ← ha, div_mul_cancel₀ _ hs.ne']
    have hhb : s⁻¹ * (α.im / Real.sqrt Real.pi) = Real.sqrt 2 / (2 * Real.pi) * α.im := by
      rw [← hb, inv_mul_cancel_left₀ hs.ne']
    rw [hha, hhb, ← Gabor.dilateLp_def s hs, ← hermiteScaleEquiv_def]
  rw [hdil1]
  let α' : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * α
  let x : ℝ := α'.re / Real.sqrt Real.pi
  let y : ℝ := α'.im / Real.sqrt Real.pi
  have hrot : Gabor.rotPlane (-θ) (x, y) =
      (α.re / Real.sqrt Real.pi, α.im / Real.sqrt Real.pi) := by
    have hmul := congrArg (Gabor.rotPlane (-θ)) (complex_mul_exp_re_im θ α)
    rw [← Gabor.rotPlane_add, neg_add_cancel, Gabor.rotPlane_zero] at hmul
    have h1 := congrArg Prod.fst hmul
    have h2 := congrArg Prod.snd hmul
    simp only [Gabor.rotPlane_apply] at h1 h2 ⊢
    ext
    · change α'.re / Real.sqrt Real.pi * Real.cos (-θ) -
          α'.im / Real.sqrt Real.pi * Real.sin (-θ) = α.re / Real.sqrt Real.pi
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, h1]
    · change α'.re / Real.sqrt Real.pi * Real.sin (-θ) +
          α'.im / Real.sqrt Real.pi * Real.cos (-θ) = α.im / Real.sqrt Real.pi
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, h2]
  have hff :
      Gabor.fractionalFourier (-θ)
          (Gabor.timeFreqShiftLp (α.re / Real.sqrt Real.pi) (α.im / Real.sqrt Real.pi)
            (Gabor.fractionalFourier θ (hermiteScaleEquiv.symm ψ))) =
        Complex.exp (Real.pi * Complex.I *
            (((α.re / Real.sqrt Real.pi : ℝ) : ℂ) * ((α.im / Real.sqrt Real.pi : ℝ) : ℂ) -
              (x : ℂ) * (y : ℂ))) •
          Gabor.timeFreqShiftLp x y (hermiteScaleEquiv.symm ψ) := by
    have h := Gabor.fractionalFourier_timeFreqShiftLp_rot (-θ) x y
      (Gabor.fractionalFourier θ (hermiteScaleEquiv.symm ψ))
    rw [hrot] at h
    dsimp only at h
    rw [h, ← Gabor.fractionalFourier_add, neg_add_cancel, Gabor.fractionalFourier_zero_apply]
  rw [hff, map_smul]
  have hdil2 :
      hermiteScaleEquiv (Gabor.timeFreqShiftLp x y (hermiteScaleEquiv.symm ψ)) =
        Gabor.timeFreqShiftLp (Real.sqrt 2 * α'.re)
          (Real.sqrt 2 / (2 * Real.pi) * α'.im) ψ := by
    have h := Gabor.dilateLinearIsometryEquiv_timeFreqShiftLp (inv_ne_zero hs.ne') x y
      (hermiteScaleEquiv.symm ψ)
    rw [← Gabor.dilateLp_def s hs, ← hermiteScaleEquiv_def] at h
    rw [h, hermiteScaleEquiv.apply_symm_apply]
    have hx' : x / s⁻¹ = Real.sqrt 2 * α'.re := by
      rw [div_inv_eq_mul]; simp only [x, s, hsd]
      field_simp [(Real.sqrt_pos.2 Real.pi_pos).ne']
    have hy' : s⁻¹ * y = Real.sqrt 2 / (2 * Real.pi) * α'.im := by
      simp only [y, s, hsd]
      have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_pos.le
      calc
        (Real.sqrt 2 * Real.sqrt Real.pi)⁻¹ * (α'.im / Real.sqrt Real.pi)
          = (Real.sqrt 2)⁻¹ * (Real.sqrt Real.pi * Real.sqrt Real.pi)⁻¹ * α'.im := by ring
        _ = (Real.sqrt 2 / 2) * Real.pi⁻¹ * α'.im := by
              rw [hsqpi, show (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 by
                field_simp [(Real.sqrt_pos.2 zero_lt_two).ne']; rw [sq, hs2]]
        _ = Real.sqrt 2 / (2 * Real.pi) * α'.im := by ring
    rw [hx', hy']
  rw [hdil2, smul_smul, ← Complex.exp_add]
  congr 2
  have hpi1 : Real.pi * ((α.re / Real.sqrt Real.pi) * (α.im / Real.sqrt Real.pi)) =
      α.re * α.im := by
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.pi * ((α.re / Real.sqrt Real.pi) * (α.im / Real.sqrt Real.pi))
        = (Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) * (α.re * α.im) := by ring
      _ = α.re * α.im := by rw [hsqpi, div_self hpi, one_mul]
  have hpi2 : Real.pi * (x * y) = α'.re * α'.im := by
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc
      Real.pi * (x * y) = (Real.pi / (Real.sqrt Real.pi * Real.sqrt Real.pi)) *
          (α'.re * α'.im) := by simp only [x, y]; ring
      _ = α'.re * α'.im := by rw [hsqpi, div_self hpi, one_mul]
  have hpi1C : (Real.pi : ℂ) *
      (((α.re / Real.sqrt Real.pi : ℝ) : ℂ) * ((α.im / Real.sqrt Real.pi : ℝ) : ℂ)) =
      (α.re : ℂ) * (α.im : ℂ) := by exact_mod_cast hpi1
  have hpi2C : (Real.pi : ℂ) * ((x : ℂ) * (y : ℂ)) = (α'.re : ℂ) * (α'.im : ℂ) := by
    exact_mod_cast hpi2
  push_cast
  calc
    -Complex.I * (↑α.re * ↑α.im) +
        ↑Real.pi * Complex.I * (↑α.re / ↑√Real.pi * (↑α.im / ↑√Real.pi) - ↑x * ↑y)
      = -Complex.I * (↑α.re * ↑α.im) +
          Complex.I * (↑Real.pi * ((↑α.re / ↑√Real.pi) * (↑α.im / ↑√Real.pi)) -
            ↑Real.pi * (↑x * ↑y)) := by ring
    _ = -Complex.I * (↑α.re * ↑α.im) + Complex.I * (↑α.re * ↑α.im - ↑α'.re * ↑α'.im) := by
          push_cast at hpi1C hpi2C; rw [hpi1C, hpi2C]
    _ = -Complex.I * (↑α'.re * ↑α'.im) := by ring

/-- Phase rotation conjugates displacement: `R_θ† D̂(α) R_θ = D̂(e^{iθ} α)`. -/
theorem phaseRotationOp_conj_displaceOp (θ : ℝ) (α : ℂ) (ψ : CVHilbert) :
    (phaseRotationOp θ).symm (displaceOp α (phaseRotationOp θ ψ)) =
      displaceOp (Complex.exp (Complex.I * (θ : ℂ)) * α) ψ := by
  simp only [phaseRotationOp_symm, phaseRotationOp_def, map_smul, smul_smul, Complex.ofReal_neg,
    mul_neg]
  rw [← Complex.exp_add]
  have hexp : -Complex.I * (θ : ℂ) + -(-Complex.I * (θ : ℂ)) = 0 := by ring
  rw [hexp, Complex.exp_zero, one_smul]
  simpa only [numberRotationOp_symm] using numberRotationOp_conj_displaceOp θ α ψ

theorem rotChannel_conj_displaceChannel (θ : ℝ) (α : ℂ) :
    ((rotChannel (-θ)).comp (displaceChannel α)).comp (rotChannel θ) =
      displaceChannel (Complex.exp (Complex.I * (θ : ℂ)) * α) := by
  rw [rotChannel_def, rotChannel_def, displaceChannel_def, displaceChannel_def,
    unitaryConjOfEquiv_comp, unitaryConjOfEquiv_comp]
  congr 1
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  simp only [LinearIsometryEquiv.trans_apply]
  rw [← phaseRotationOp_symm]
  exact phaseRotationOp_conj_displaceOp θ α ψ

private lemma continuous_gabor_modulateLp (ψ : CVHilbert) :
    Continuous (fun b : ℝ ↦ Gabor.modulateLp b ψ) := by
  have heq : (fun b : ℝ ↦ Gabor.modulateLp b ψ) =
      fun b : ℝ ↦ (Lp.fourierTransformₗᵢ ℝ ℂ).symm
        (Gabor.translateLp b (Lp.fourierTransformₗᵢ ℝ ℂ ψ)) := by
    funext b
    rw [← Gabor.fourierTransform_modulateLp, LinearIsometryEquiv.symm_apply_apply]
  rw [heq]
  exact (Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous.comp
    (Gabor.continuous_translateLp (Lp.fourierTransformₗᵢ ℝ ℂ ψ))

/-- Strong continuity `α ↦ D̂(α) ψ` on `CVHilbert`. -/
theorem continuous_displaceOp (ψ : CVHilbert) :
    Continuous (fun α : ℂ ↦ displaceOp α ψ) := by
  have heq : (fun α : ℂ ↦ displaceOp α ψ) =
      fun α : ℂ ↦ Complex.exp (-Complex.I * ((α.re * α.im : ℝ) : ℂ)) •
        Gabor.modulateLp (Real.sqrt 2 / (2 * Real.pi) * α.im)
          (Gabor.translateLp (Real.sqrt 2 * α.re) ψ) := by
    funext α
    rw [displaceOp_eq_smul_gaborTimeFreqShiftLp, Gabor.timeFreqShiftLp_apply]
  rw [heq]
  have hphase : Continuous (fun α : ℂ ↦ Complex.exp (-Complex.I * ((α.re * α.im : ℝ) : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (Complex.continuous_re.mul Complex.continuous_im)))
  have hcomp : Continuous (fun α : ℂ ↦
      Gabor.modulateLp (Real.sqrt 2 / (2 * Real.pi) * α.im)
        (Gabor.translateLp (Real.sqrt 2 * α.re) ψ)) :=
    (continuous_isometric_pair Gabor.translateLp Gabor.modulateLp
      Gabor.continuous_translateLp continuous_gabor_modulateLp ψ).comp
        ((continuous_const.mul Complex.continuous_re).prodMk
          (continuous_const.mul Complex.continuous_im))
  exact hphase.smul hcomp

/-- Trace-norm continuity `α ↦ 𝒟(α)[ρ]` for every trace-class operator `ρ`. -/
theorem continuous_displaceChannel_apply (ρ : TraceClassEnd CVHilbert) :
    Continuous (fun α : ℂ ↦ displaceChannel α ρ) :=
  continuous_unitaryConjOfEquiv displaceOp continuous_displaceOp ρ

end Papers.arxiv_2307_02059
