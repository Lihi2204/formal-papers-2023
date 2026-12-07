module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Yang, "Theory of Compression Channels
   for Postselected Quantum Metrology", arXiv:2311.06679 (v3), https://arxiv.org/abs/2311.06679,
   DOI: https://doi.org/10.1103/PhysRevLett.132.250802. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06679.WeakValueState

/-!
# Weak-Value Amplification and Compression Channels on `ℂ² ⊗ L²(ℝ)`

Formalizes the standard lossy WVA spin postselection channel and the exact spin-side and
meter-side lossless compression channels (LCCs) on
`HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 volume)`, together with their loss, capacity,
gain formulas, and Theorem 2 gauge decompositions.

## Main declarations

- Standard WVA spin channel (`L408-L416`, sharp repair of `L423`): `wvaSpinPOVM`,
  `isOperatorPOVM_wvaSpinPOVM`, `compressionLoss_wvaSpinPOVM`,
  `compressionLoss_wvaSpinPOVM_pi_div_two`, `compressionCapacity_wvaSpinPOVM_pi_div_two`,
  `compressionGain_wvaSpinPOVM_pi_div_two`.
- Spin-side exact LCCs (`L418-L427`, `L827-L849`): `spinLCC_POVM`, `spinLCC_gauge`,
  `isMinRetainedEfficientLCC_spinLCC`, `spinPiHalfLCC_POVM`, `spinPiHalfLCC_gauge`,
  `isMinRetainedEfficientLCC_spinPiHalfLCC`.
- Meter-side exact LCC (`L428-L432`, `L850-L858`, sharp repair of `L429`): `meterLCC_POVM`,
  `meterLCC_gauge`, `compressionGain_meterLCC`, `compressionGain_meterLCC_sq`,
  `isMinRetainedEfficientLCC_meterLCC`.

## Source correspondence

Formalizes `LCC-main-v3.tex` (`L408-L432`, `L827-L858`).

## Formalization notes

Includes sharp repairs for the rank-1 WVA gain at `θ = π / 2` (`(cos ε / sin ε) ^ 2` instead of
`(sin ε ^ 2)⁻¹`) and the meter-side LCC scaling (`ε⁻¹` for `Π_{φ₁} + ε Π_{φ₀}`, and `(ε ^ 2)⁻¹`
when using weight `ε ^ 2`); see `Papers/arxiv-2311.06679/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_06679

open Complex InnerProductSpace MeasureTheory
open scoped ComplexOrder NNReal ENNReal

section WVAAndLCCChannels

private lemma one_nonneg_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    (0 : H →L[ℂ] H) ≤ 1 := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have h : ⟪(1 : H →L[ℂ] H) x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [h]; exact ⟨rfl, sq_nonneg _⟩

private lemma smul_ofReal_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {c : ℝ} (hc : 0 ≤ c) {T : H →L[ℂ] H} (hT : 0 ≤ T) : 0 ≤ (c : ℂ) • T := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  have hpos := (ContinuousLinearMap.isPositive_iff_complex T).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mp hT)
  intro x
  obtain ⟨hre, hnonneg⟩ := hpos x
  have hre' : ((⟪T x, x⟫_ℂ).re : ℂ) = ⟪T x, x⟫_ℂ := hre
  have hnonneg' : 0 ≤ (⟪T x, x⟫_ℂ).re := hnonneg
  have hval : ⟪((c : ℂ) • T) x, x⟫_ℂ = ((c * (⟪T x, x⟫_ℂ).re : ℝ) : ℂ) := by
    rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
    exact congrArg ((c : ℂ) * ·) hre'.symm
  rw [hval]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨trivial, mul_nonneg hc hnonneg'⟩

private lemma sqrt_adjoint_clm {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (U : G →L[ℂ] G) : (CFC.sqrt U).adjoint = CFC.sqrt U := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp
    (CFC.sqrt_nonneg U)).isSelfAdjoint.star_eq

/-- Tensor product of positive operators on complete Hilbert spaces is positive. -/
theorem mapL_nonneg {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {S : E →L[ℂ] E} {T : F →L[ℂ] F} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    0 ≤ HilbertTensor.mapL S T := by
  have hfac : HilbertTensor.mapL S T =
      (HilbertTensor.mapL (CFC.sqrt S) (CFC.sqrt T)).adjoint *
        HilbertTensor.mapL (CFC.sqrt S) (CFC.sqrt T) := by
    rw [HilbertTensor.adjoint_mapL, sqrt_adjoint_clm S, sqrt_adjoint_clm T,
      ← HilbertTensor.mapL_mul, CFC.sqrt_mul_sqrt_self S hS, CFC.sqrt_mul_sqrt_self T hT]
  rw [hfac, ContinuousLinearMap.nonneg_iff_isPositive]
  exact ContinuousLinearMap.isPositive_adjoint_comp_self _

/-- For orthonormal vectors `u, v` and `ε ≤ 1`, `1 - |u⟩⟨u| - ε |v⟩⟨v| ≥ 0`. -/
theorem one_sub_pureDensity_sub_smul_pureDensity_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u v : H} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫_ℂ = 0) {ε : ℝ} (hε : ε ≤ 1) :
    0 ≤ (1 : H →L[ℂ] H) - pureDensity u - (ε : ℂ) • pureDensity v := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro x
  set a : ℂ := ⟪u, x⟫_ℂ
  set b : ℂ := ⟪v, x⟫_ℂ
  have hvu : ⟪v, u⟫_ℂ = 0 := by rw [← inner_conj_symm, huv, map_zero]
  have hinner_eval :
      ⟪((1 : H →L[ℂ] H) - pureDensity u - (ε : ℂ) • pureDensity v) x, x⟫_ℂ =
        ((‖x‖ ^ 2 - ‖a‖ ^ 2 - ε * ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [sub_apply, one_apply_eq_self, smul_apply, pureDensity_apply, inner_sub_left,
      inner_smul_left, Complex.conj_ofReal]
    have hxx : ⟪x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have ha : (starRingEnd ℂ) ⟪u, x⟫_ℂ * ⟪u, x⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb : (starRingEnd ℂ) ⟪v, x⟫_ℂ * ⟪v, x⟫_ℂ = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hxx, ha, hb]; simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  have hbessel : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    let w : H := x - a • u - b • v
    have huw : ⟪u, w⟫_ℂ = 0 := by
      dsimp only [w]
      simp only [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu, huv]; simp [a]
    have hvw : ⟪v, w⟫_ℂ = 0 := by
      dsimp only [w]
      simp only [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv, hvu]; simp [b]
    have horth1 : ⟪a • u + b • v, w⟫_ℂ = 0 := by
      simp only [inner_add_left, inner_smul_left, huw, hvw, mul_zero, add_zero]
    have hsum : x = (a • u + b • v) + w := by dsimp only [w]; abel
    have hp1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth1
    have horth2 : ⟪a • u, b • v⟫_ℂ = 0 := by
      simp only [inner_smul_left, inner_smul_right, huv, mul_zero]
    have hp2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth2
    rw [← hsum] at hp1; rw [← sq, ← sq, ← sq] at hp1 hp2
    rw [norm_smul, hu, mul_one, norm_smul, hv, mul_one] at hp2
    nlinarith [sq_nonneg ‖w‖]
  have hεb : ε * ‖b‖ ^ 2 ≤ ‖b‖ ^ 2 := by nlinarith [sq_nonneg ‖b‖]
  rw [hinner_eval]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  exact ⟨trivial, by linarith⟩

private lemma inner_spinKet_spinProj (α β γ : ℝ) :
    ⟪spinKet α, spinProj β (spinKet γ)⟫_ℂ =
      ((Real.cos ((β - α) / 2) * Real.cos ((β - γ) / 2) : ℝ) : ℂ) := by
  have hcos : Real.cos ((α - β) / 2) = Real.cos ((β - α) / 2) := by
    rw [← Real.cos_neg]; congr 1; ring
  rw [spinProj_apply, inner_smul_right, inner_spinKet β γ, inner_spinKet α β, hcos,
    Complex.ofReal_mul, mul_comm]

private lemma inner_spinKet_spinProj_self (α β : ℝ) :
    ⟪spinKet α, spinProj β (spinKet α)⟫_ℂ = ((Real.cos ((β - α) / 2) ^ 2 : ℝ) : ℂ) := by
  rw [inner_spinKet_spinProj, ← pow_two]

private lemma inner_meterHermite_self {σ : ℝ} (hσ : 0 < σ) (n : ℕ) :
    ⟪meterHermite σ n, meterHermite σ n⟫_ℂ = 1 := by
  rw [inner_meterHermite hσ]
  simp

private lemma inner_meterHermite_zero_one {σ : ℝ} (hσ : 0 < σ) :
    ⟪meterHermite σ 0, meterHermite σ 1⟫_ℂ = 0 := by
  rw [inner_meterHermite hσ]
  simp

private lemma inner_meterHermite_one_zero {σ : ℝ} (hσ : 0 < σ) :
    ⟪meterHermite σ 1, meterHermite σ 0⟫_ℂ = 0 := by
  rw [inner_meterHermite hσ]
  simp

private lemma meter_one_orth_zero {σ : ℝ} (hσ : 0 < σ) :
    ⟪meterHermite σ 1,
      (1 : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))
        (meterHermite σ 0)⟫_ℂ = 0 := by
  rw [one_apply_eq_self, inner_meterHermite_one_zero hσ]

section EvalHelpers

variable {E : Bool →
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ))}
  {A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)}
  {B : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}

private lemma outcomeProb_wvaState_zero_mapL (σ θ : ℝ) (hE : E true = HilbertTensor.mapL A B) :
    outcomeProb (wvaState σ θ 0) E true =
      (⟪spinKet θ, A (spinKet θ)⟫_ℂ * ⟪meterHermite σ 0, B (meterHermite σ 0)⟫_ℂ).re := by
  rw [outcomeProb_def, hE, wvaState_zero, HilbertTensor.mapL_tmul, HilbertTensor.inner_tmul]

private lemma inner_wvaStateDeriv_zero_mapL_wvaState_zero (σ θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B) :
    ⟪wvaStateDeriv σ θ 0, E true (wvaState σ θ 0)⟫_ℂ =
      ((2 * σ : ℂ)⁻¹) * ⟪spinKet (-θ), A (spinKet θ)⟫_ℂ *
        ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ := by
  have hc : ((2 * σ : ℂ)⁻¹) = (((2 * σ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hE, wvaState_zero, wvaStateDeriv_zero, HilbertTensor.mapL_tmul, inner_smul_left,
    HilbertTensor.inner_tmul, hc, Complex.conj_ofReal, ← hc, mul_assoc]

private lemma outcomeProbDeriv_wvaState_zero_mapL_eq_zero (σ θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B)
    (hB : ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ = 0) :
    outcomeProbDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true = 0 := by
  rw [outcomeProbDeriv_def, inner_wvaStateDeriv_zero_mapL_wvaState_zero σ θ hE, hB, mul_zero,
    Complex.zero_re, mul_zero]

private lemma clOutcomeQFI_wvaState_zero_mapL_eq_zero (σ θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B)
    (hB : ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ = 0) :
    clOutcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true = 0 := by
  rw [clOutcomeQFI_def, clOutcomeFI_def, outcomeProbDeriv_wvaState_zero_mapL_eq_zero σ θ hE hB,
    zero_pow two_ne_zero, zero_div]

private lemma outcomeQFI_wvaState_zero_mapL {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B) :
    outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true =
      σ⁻¹ ^ 2 *
        (⟪spinKet (-θ), A (spinKet (-θ))⟫_ℂ * ⟪meterHermite σ 1, B (meterHermite σ 1)⟫_ℂ).re := by
  have hc : ((2 * σ : ℂ)⁻¹) = (((2 * σ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have hsc : (starRingEnd ℂ) ((2 * σ : ℂ)⁻¹) * ((2 * σ : ℂ)⁻¹) =
      (((2 * σ)⁻¹ ^ 2 : ℝ) : ℂ) := by rw [hc, Complex.conj_ofReal, ← Complex.ofReal_mul, pow_two]
  rw [outcomeQFI_def, orthDeriv_wvaState hσ, hE, wvaStateDeriv_zero, map_smul,
    HilbertTensor.mapL_tmul, inner_smul_left, inner_smul_right, HilbertTensor.inner_tmul,
    ← mul_assoc, hsc, Complex.re_ofReal_mul]
  ring

private lemma postStateQFI_wvaState_zero_mapL_eq_div {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B)
    (hB : ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ = 0) :
    postStateQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true =
      outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true /
        outcomeProb (wvaState σ θ 0) E true := by
  rw [postStateQFI_def, ← outcomeQFI_def, orthDeriv_wvaState hσ,
    inner_wvaStateDeriv_zero_mapL_wvaState_zero σ θ hE, hB, mul_zero, norm_zero,
    zero_pow two_ne_zero, mul_zero, zero_div, sub_zero]

private lemma compressionLoss_wvaState_zero_mapL {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B) (hB : ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ = 0)
    {p q : ℝ} (hp : outcomeProb (wvaState σ θ 0) E true = p) (hp0 : p ≠ 0)
    (hq : outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true = σ⁻¹ ^ 2 * q) :
    compressionLoss (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E {true} = 1 - q := by
  have hσ2 : σ⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hσ.ne')
  rw [compressionLoss_def, Finset.sum_singleton, postStateQFI_wvaState_zero_mapL_eq_div hσ θ hE hB,
    hp, hq, pureQFI_wvaState hσ, mul_div_cancel₀ _ hp0, mul_div_cancel_left₀ _ hσ2]

private lemma compressionGain_wvaState_zero_mapL {σ : ℝ} (hσ : 0 < σ) (θ : ℝ)
    (hE : E true = HilbertTensor.mapL A B) (hB : ⟪meterHermite σ 1, B (meterHermite σ 0)⟫_ℂ = 0)
    {p q : ℝ} (hp : outcomeProb (wvaState σ θ 0) E true = p) (hp0 : p ≠ 0)
    (hq : outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E true = σ⁻¹ ^ 2 * q) :
    compressionGain (wvaState σ θ 0) (wvaStateDeriv σ θ 0) E {true} = q / p := by
  rw [compressionGain_def, Finset.sum_singleton, postStateQFI_wvaState_zero_mapL_eq_div hσ θ hE hB,
    hp, hq, pureQFI_wvaState hσ]; field_simp

end EvalHelpers

private lemma isMinRetainedEfficientLCC_singleton_true
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ψ ψ' : H} {E : Bool → (H →L[ℂ] H)} (hPOVM : IsOperatorPOVM E) (hqfi : 0 < pureQFI ψ ψ')
    (hprob : 0 < outcomeProb ψ E true) (hloss : compressionLoss ψ ψ' E {true} = 0)
    (hcap : 1 < compressionCapacity ψ E {true}) (hoqfi : 0 < outcomeQFI ψ ψ' E true) :
    IsMinRetainedEfficientLCC ψ ψ' E {true} := by
  rw [isMinRetainedEfficientLCC_iff, isEfficientLCC_iff]
  refine ⟨⟨hPOVM, hqfi, fun ω hω ↦ ?_, hloss, hcap⟩, fun ω hω ↦ ?_⟩
  · rw [Finset.mem_singleton] at hω; subst hω; exact hprob
  · rw [Finset.mem_singleton] at hω; subst hω
    exact (outcomeQFI_pos_iff ψ ψ' true (hPOVM.nonneg true)).mp hoqfi

/-- Standard WVA spin postselection binary POVM
`true ↦ Π_{θ - π + 2ε} ⊗ 1`, `false ↦ Π_{θ + 2ε} ⊗ 1`. -/
def wvaSpinPOVM (θ ε : ℝ) (b : Bool) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  if b then HilbertTensor.mapL (spinProj (θ - Real.pi + 2 * ε)) 1
  else HilbertTensor.mapL (spinProj (θ + 2 * ε)) 1

/-- Definitional expansion of `wvaSpinPOVM`. -/
theorem wvaSpinPOVM_def (θ ε : ℝ) (b : Bool) :
    wvaSpinPOVM θ ε b =
      if b then HilbertTensor.mapL (spinProj (θ - Real.pi + 2 * ε)) 1
      else HilbertTensor.mapL (spinProj (θ + 2 * ε)) 1 := by rfl

@[simp] theorem wvaSpinPOVM_true (θ ε : ℝ) :
    wvaSpinPOVM θ ε true = HilbertTensor.mapL (spinProj (θ - Real.pi + 2 * ε)) 1 := by rfl

@[simp] theorem wvaSpinPOVM_false (θ ε : ℝ) :
    wvaSpinPOVM θ ε false = HilbertTensor.mapL (spinProj (θ + 2 * ε)) 1 := by rfl

theorem isOperatorPOVM_wvaSpinPOVM (θ ε : ℝ) : IsOperatorPOVM (wvaSpinPOVM θ ε) := by
  rw [isOperatorPOVM_iff]
  refine ⟨fun b ↦ by cases b <;> exact mapL_nonneg (spinProj_nonneg _) one_nonneg_clm, ?_⟩
  rw [Fintype.sum_bool, wvaSpinPOVM_true, wvaSpinPOVM_false, ← HilbertTensor.mapL_add_left]
  have harg : θ - Real.pi + 2 * ε = (θ + 2 * ε) - Real.pi := by ring
  rw [harg, add_comm, spinProj_add_orthogonal, HilbertTensor.mapL_one_one]

theorem outcomeProb_wvaSpinPOVM_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    outcomeProb (wvaState σ θ 0) (wvaSpinPOVM θ ε) true = Real.sin ε ^ 2 := by
  have harg : (θ - Real.pi + 2 * ε - θ) / 2 = ε - Real.pi / 2 := by ring
  rw [outcomeProb_wvaState_zero_mapL σ θ (wvaSpinPOVM_true θ ε), one_apply_eq_self,
    inner_meterHermite_self hσ 0, mul_one, inner_spinKet_spinProj_self, harg,
    Real.cos_sub_pi_div_two, Complex.ofReal_re]

theorem outcomeProbDeriv_wvaSpinPOVM_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    outcomeProbDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (wvaSpinPOVM θ ε) true = 0 :=
  outcomeProbDeriv_wvaState_zero_mapL_eq_zero σ θ (wvaSpinPOVM_true θ ε) (meter_one_orth_zero hσ)

theorem clOutcomeQFI_wvaSpinPOVM_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    clOutcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (wvaSpinPOVM θ ε) true = 0 :=
  clOutcomeQFI_wvaState_zero_mapL_eq_zero σ θ (wvaSpinPOVM_true θ ε) (meter_one_orth_zero hσ)

theorem outcomeQFI_wvaSpinPOVM_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (wvaSpinPOVM θ ε) true =
      σ⁻¹ ^ 2 * Real.sin (θ + ε) ^ 2 := by
  have harg : (θ - Real.pi + 2 * ε - -θ) / 2 = (θ + ε) - Real.pi / 2 := by ring
  rw [outcomeQFI_wvaState_zero_mapL hσ θ (wvaSpinPOVM_true θ ε), one_apply_eq_self,
    inner_meterHermite_self hσ 1, mul_one, inner_spinKet_spinProj_self, harg,
    Real.cos_sub_pi_div_two, Complex.ofReal_re]

theorem compressionLoss_wvaSpinPOVM {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ}
    (hε : Real.sin ε ≠ 0) :
    compressionLoss (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (wvaSpinPOVM θ ε) {true} =
      Real.cos (θ + ε) ^ 2 := by
  rw [compressionLoss_wvaState_zero_mapL hσ θ (wvaSpinPOVM_true θ ε) (meter_one_orth_zero hσ)
    (outcomeProb_wvaSpinPOVM_true hσ θ ε) (pow_ne_zero 2 hε) (outcomeQFI_wvaSpinPOVM_true hσ θ ε)]
  have hid := Real.cos_sq_add_sin_sq (θ + ε); linarith

theorem compressionLoss_wvaSpinPOVM_pi_div_two {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε : Real.sin ε ≠ 0) :
    compressionLoss (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) ε) {true} = Real.sin ε ^ 2 := by
  rw [compressionLoss_wvaSpinPOVM hσ (Real.pi / 2) hε, Real.cos_add, Real.cos_pi_div_two,
    Real.sin_pi_div_two]; ring

theorem compressionCapacity_wvaSpinPOVM_pi_div_two {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    compressionCapacity (wvaState σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) ε) {true} = (Real.sin ε ^ 2)⁻¹ := by
  rw [compressionCapacity_def, Finset.sum_singleton, outcomeProb_wvaSpinPOVM_true hσ]

/-- Sharp repair of `L423`: the rank-1 WVA channel at `θ = π / 2` has QFI gain
`cot² ε = (cos ε / sin ε)²`, strictly smaller than its capacity `(sin² ε)⁻¹` by `1`. -/
theorem compressionGain_wvaSpinPOVM_pi_div_two {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε : Real.sin ε ≠ 0) :
    compressionGain (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (wvaSpinPOVM (Real.pi / 2) ε) {true} = (Real.cos ε / Real.sin ε) ^ 2 := by
  rw [compressionGain_wvaState_zero_mapL hσ (Real.pi / 2) (wvaSpinPOVM_true (Real.pi / 2) ε)
    (meter_one_orth_zero hσ) (outcomeProb_wvaSpinPOVM_true hσ (Real.pi / 2) ε)
    (pow_ne_zero 2 hε) (outcomeQFI_wvaSpinPOVM_true hσ (Real.pi / 2) ε),
    Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring

/-- Spin-side exact LCC binary POVM for `θ ≠ π / 2`: `true ↦ Π_{-θ} ⊗ 1`,
`false ↦ Π_{-θ - π} ⊗ 1`. -/
def spinLCC_POVM (θ : ℝ) (b : Bool) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  if b then HilbertTensor.mapL (spinProj (-θ)) 1
  else HilbertTensor.mapL (spinProj (-θ - Real.pi)) 1

/-- Definitional expansion of `spinLCC_POVM`. -/
theorem spinLCC_POVM_def (θ : ℝ) (b : Bool) :
    spinLCC_POVM θ b =
      if b then HilbertTensor.mapL (spinProj (-θ)) 1
      else HilbertTensor.mapL (spinProj (-θ - Real.pi)) 1 := by rfl

@[simp] theorem spinLCC_POVM_true (θ : ℝ) :
    spinLCC_POVM θ true = HilbertTensor.mapL (spinProj (-θ)) 1 := by rfl

@[simp] theorem spinLCC_POVM_false (θ : ℝ) :
    spinLCC_POVM θ false = HilbertTensor.mapL (spinProj (-θ - Real.pi)) 1 := by rfl

/-- Theorem 2 gauge operator `Λ = Π_{-θ} ⊗ (1 - Π_{φ₁})` for the spin-side LCC. -/
def spinLCC_gauge (σ θ : ℝ) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertTensor.mapL (spinProj (-θ)) (1 - pureDensity (meterHermite σ 1))

/-- Definitional expansion of `spinLCC_gauge`. -/
theorem spinLCC_gauge_def (σ θ : ℝ) :
    spinLCC_gauge σ θ =
      HilbertTensor.mapL (spinProj (-θ)) (1 - pureDensity (meterHermite σ 1)) := by rfl

theorem isOperatorPOVM_spinLCC (θ : ℝ) : IsOperatorPOVM (spinLCC_POVM θ) := by
  rw [isOperatorPOVM_iff]
  refine ⟨fun b ↦ by cases b <;> exact mapL_nonneg (spinProj_nonneg _) one_nonneg_clm, ?_⟩
  rw [Fintype.sum_bool, spinLCC_POVM_true, spinLCC_POVM_false, ← HilbertTensor.mapL_add_left,
    spinProj_add_orthogonal, HilbertTensor.mapL_one_one]

theorem outcomeProb_spinLCC_true {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    outcomeProb (wvaState σ θ 0) (spinLCC_POVM θ) true = Real.cos θ ^ 2 := by
  have harg : (-θ - θ) / 2 = -θ := by ring
  rw [outcomeProb_wvaState_zero_mapL σ θ (spinLCC_POVM_true θ), one_apply_eq_self,
    inner_meterHermite_self hσ 0, mul_one, inner_spinKet_spinProj_self, harg, Real.cos_neg,
    Complex.ofReal_re]

theorem clOutcomeQFI_spinLCC_true {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    clOutcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (spinLCC_POVM θ) true = 0 :=
  clOutcomeQFI_wvaState_zero_mapL_eq_zero σ θ (spinLCC_POVM_true θ) (meter_one_orth_zero hσ)

theorem outcomeQFI_spinLCC_true {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (spinLCC_POVM θ) true = σ⁻¹ ^ 2 := by
  rw [outcomeQFI_wvaState_zero_mapL hσ θ (spinLCC_POVM_true θ), one_apply_eq_self,
    inner_meterHermite_self hσ 1, mul_one, spinProj_apply, inner_self_eq_norm_sq_to_K,
    norm_spinKet]
  simp

theorem compressionLoss_spinLCC {σ : ℝ} (hσ : 0 < σ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    compressionLoss (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (spinLCC_POVM θ) {true} = 0 := by
  rw [compressionLoss_wvaState_zero_mapL hσ θ (spinLCC_POVM_true θ) (meter_one_orth_zero hσ)
    (outcomeProb_spinLCC_true hσ θ) (pow_ne_zero 2 hcos)
    (by rw [outcomeQFI_spinLCC_true hσ, mul_one]), sub_self]

theorem compressionCapacity_spinLCC {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    compressionCapacity (wvaState σ θ 0) (spinLCC_POVM θ) {true} = (Real.cos θ ^ 2)⁻¹ := by
  rw [compressionCapacity_def, Finset.sum_singleton, outcomeProb_spinLCC_true hσ]

theorem compressionGain_spinLCC {σ : ℝ} (hσ : 0 < σ) {θ : ℝ} (hcos : Real.cos θ ≠ 0) :
    compressionGain (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (spinLCC_POVM θ) {true} =
      (Real.cos θ ^ 2)⁻¹ := by
  rw [compressionGain_wvaState_zero_mapL hσ θ (spinLCC_POVM_true θ) (meter_one_orth_zero hσ)
    (outcomeProb_spinLCC_true hσ θ) (pow_ne_zero 2 hcos)
    (by rw [outcomeQFI_spinLCC_true hσ, mul_one]), one_div]

theorem isMinRetainedEfficientLCC_spinLCC {σ : ℝ} (hσ : 0 < σ) {θ : ℝ}
    (hcos : Real.cos θ ≠ 0) (hsin : Real.sin θ ≠ 0) :
    IsMinRetainedEfficientLCC (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (spinLCC_POVM θ) {true} := by
  refine isMinRetainedEfficientLCC_singleton_true (isOperatorPOVM_spinLCC θ)
    (pureQFI_wvaState_pos hσ θ 0) ?_ (compressionLoss_spinLCC hσ hcos) ?_ ?_
  · rw [outcomeProb_spinLCC_true hσ]; exact sq_pos_iff.mpr hcos
  · rw [compressionCapacity_spinLCC hσ, one_lt_inv₀ (sq_pos_iff.mpr hcos)]
    have hsin2 : 0 < Real.sin θ ^ 2 := sq_pos_iff.mpr hsin
    have hid := Real.cos_sq_add_sin_sq θ; linarith
  · rw [outcomeQFI_spinLCC_true hσ]; positivity

theorem spinLCC_POVM_true_eq_orthProj_add_gauge {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    spinLCC_POVM θ true = orthProj (wvaState σ θ 0) (wvaStateDeriv σ θ 0) + spinLCC_gauge σ θ := by
  rw [spinLCC_POVM_true, orthProj_wvaState_zero hσ, spinLCC_gauge_def,
    ← HilbertTensor.mapL_add_right, add_sub_cancel]

theorem inner_normOrthDeriv_spinLCC_gauge {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ⟪normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0),
      spinLCC_gauge σ θ (normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0))⟫_ℂ = 0 := by
  rw [spinLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, HilbertTensor.mapL_tmul, sub_apply,
    one_apply_eq_self, pureDensity_apply, inner_self_eq_norm_sq_to_K, norm_meterHermite hσ 1]
  simp

theorem inner_normOrthDeriv_spinLCC_gauge_state {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ⟪normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0),
      spinLCC_gauge σ θ (wvaState σ θ 0)⟫_ℂ = 0 := by
  rw [spinLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, wvaState_zero,
    HilbertTensor.mapL_tmul, sub_apply, one_apply_eq_self, pureDensity_apply,
    inner_meterHermite_one_zero hσ, zero_smul, sub_zero, HilbertTensor.inner_tmul,
    inner_meterHermite_one_zero hσ, mul_zero]

theorem inner_state_spinLCC_gauge {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) :
    ⟪wvaState σ θ 0, spinLCC_gauge σ θ (wvaState σ θ 0)⟫_ℂ = ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
  have harg : (-θ - θ) / 2 = -θ := by ring
  rw [spinLCC_gauge_def, wvaState_zero, HilbertTensor.mapL_tmul, sub_apply, one_apply_eq_self,
    pureDensity_apply, inner_meterHermite_one_zero hσ, zero_smul, sub_zero,
    HilbertTensor.inner_tmul, inner_meterHermite_self hσ 0, mul_one, inner_spinKet_spinProj_self,
    harg, Real.cos_neg]

/-- Spin-side exact LCC binary POVM at `θ = π / 2`:
`true ↦ (Π_{-π/2} + ε Π_{π/2}) ⊗ 1`, `false ↦ ((1 - ε) Π_{π/2}) ⊗ 1`. -/
def spinPiHalfLCC_POVM (ε : ℝ) (b : Bool) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  if b then HilbertTensor.mapL (spinProj (-Real.pi / 2) + (ε : ℂ) • spinProj (Real.pi / 2)) 1
  else HilbertTensor.mapL (((1 - ε : ℝ) : ℂ) • spinProj (Real.pi / 2)) 1

/-- Definitional expansion of `spinPiHalfLCC_POVM`. -/
theorem spinPiHalfLCC_POVM_def (ε : ℝ) (b : Bool) :
    spinPiHalfLCC_POVM ε b =
      if b then HilbertTensor.mapL (spinProj (-Real.pi / 2) + (ε : ℂ) • spinProj (Real.pi / 2)) 1
      else HilbertTensor.mapL (((1 - ε : ℝ) : ℂ) • spinProj (Real.pi / 2)) 1 := by rfl

@[simp] theorem spinPiHalfLCC_POVM_true (ε : ℝ) :
    spinPiHalfLCC_POVM ε true =
      HilbertTensor.mapL (spinProj (-Real.pi / 2) + (ε : ℂ) • spinProj (Real.pi / 2)) 1 := by rfl

@[simp] theorem spinPiHalfLCC_POVM_false (ε : ℝ) :
    spinPiHalfLCC_POVM ε false =
      HilbertTensor.mapL (((1 - ε : ℝ) : ℂ) • spinProj (Real.pi / 2)) 1 := by rfl

/-- Theorem 2 gauge operator `Λ = Π_{-π/2} ⊗ (1 - Π_{φ₁}) + ε Π_{π/2} ⊗ 1` at `θ = π / 2`. -/
def spinPiHalfLCC_gauge (σ ε : ℝ) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertTensor.mapL (spinProj (-Real.pi / 2)) (1 - pureDensity (meterHermite σ 1)) +
    HilbertTensor.mapL ((ε : ℂ) • spinProj (Real.pi / 2)) 1

/-- Definitional expansion of `spinPiHalfLCC_gauge`. -/
theorem spinPiHalfLCC_gauge_def (σ ε : ℝ) :
    spinPiHalfLCC_gauge σ ε =
      HilbertTensor.mapL (spinProj (-Real.pi / 2)) (1 - pureDensity (meterHermite σ 1)) +
        HilbertTensor.mapL ((ε : ℂ) • spinProj (Real.pi / 2)) 1 := by rfl

theorem isOperatorPOVM_spinPiHalfLCC {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsOperatorPOVM (spinPiHalfLCC_POVM ε) := by
  rw [isOperatorPOVM_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b
    · exact mapL_nonneg (smul_ofReal_nonneg (sub_nonneg.mpr hε1) (spinProj_nonneg _))
        one_nonneg_clm
    · exact mapL_nonneg (add_nonneg (spinProj_nonneg _)
        (smul_ofReal_nonneg hε0 (spinProj_nonneg _))) one_nonneg_clm
  · rw [Fintype.sum_bool, spinPiHalfLCC_POVM_true, spinPiHalfLCC_POVM_false,
      ← HilbertTensor.mapL_add_left, add_assoc, ← add_smul]
    have hcoeff : (ε : ℂ) + ((1 - ε : ℝ) : ℂ) = 1 := by push_cast; ring
    have harg : Real.pi / 2 - Real.pi = -Real.pi / 2 := by ring
    rw [hcoeff, one_smul, add_comm (spinProj (-Real.pi / 2)), ← harg, spinProj_add_orthogonal,
      HilbertTensor.mapL_one_one]

private lemma spinKet_neg_pi_div_two_orth_pos :
    ⟪spinKet (-Real.pi / 2), spinKet (Real.pi / 2)⟫_ℂ = 0 := by
  have harg : (-Real.pi / 2 - Real.pi / 2) / 2 = -(Real.pi / 2) := by ring
  rw [inner_spinKet, harg, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]

private lemma spinKet_pi_div_two_orth_neg :
    ⟪spinKet (Real.pi / 2), spinKet (-Real.pi / 2)⟫_ℂ = 0 := by
  rw [← inner_conj_symm, spinKet_neg_pi_div_two_orth_pos, map_zero]

theorem outcomeProb_spinPiHalfLCC_true {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    outcomeProb (wvaState σ (Real.pi / 2) 0) (spinPiHalfLCC_POVM ε) true = ε := by
  rw [outcomeProb_wvaState_zero_mapL σ (Real.pi / 2) (spinPiHalfLCC_POVM_true ε),
    one_apply_eq_self, inner_meterHermite_self hσ 0, mul_one, add_apply, smul_apply,
    spinProj_apply, spinProj_apply, spinKet_neg_pi_div_two_orth_pos, zero_smul, zero_add,
    inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_spinKet]
  simp

theorem clOutcomeQFI_spinPiHalfLCC_true {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    clOutcomeQFI (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (spinPiHalfLCC_POVM ε) true = 0 :=
  clOutcomeQFI_wvaState_zero_mapL_eq_zero σ (Real.pi / 2) (spinPiHalfLCC_POVM_true ε)
    (meter_one_orth_zero hσ)

theorem outcomeQFI_spinPiHalfLCC_true {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    outcomeQFI (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (spinPiHalfLCC_POVM ε) true = σ⁻¹ ^ 2 := by
  rw [outcomeQFI_wvaState_zero_mapL hσ (Real.pi / 2) (spinPiHalfLCC_POVM_true ε),
    one_apply_eq_self, inner_meterHermite_self hσ 1, mul_one, neg_div, ← neg_div, add_apply,
    smul_apply, spinProj_apply, spinProj_apply, spinKet_pi_div_two_orth_neg, zero_smul, smul_zero,
    add_zero, inner_smul_right, inner_self_eq_norm_sq_to_K, norm_spinKet]
  simp

theorem compressionLoss_spinPiHalfLCC {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : ε ≠ 0) :
    compressionLoss (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (spinPiHalfLCC_POVM ε) {true} = 0 := by
  rw [compressionLoss_wvaState_zero_mapL hσ (Real.pi / 2) (spinPiHalfLCC_POVM_true ε)
    (meter_one_orth_zero hσ) (outcomeProb_spinPiHalfLCC_true hσ ε) hε
    (by rw [outcomeQFI_spinPiHalfLCC_true hσ, mul_one]), sub_self]

theorem compressionCapacity_spinPiHalfLCC {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    compressionCapacity (wvaState σ (Real.pi / 2) 0) (spinPiHalfLCC_POVM ε) {true} = ε⁻¹ := by
  rw [compressionCapacity_def, Finset.sum_singleton, outcomeProb_spinPiHalfLCC_true hσ]

theorem compressionGain_spinPiHalfLCC {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε : ε ≠ 0) :
    compressionGain (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
        (spinPiHalfLCC_POVM ε) {true} = ε⁻¹ := by
  rw [compressionGain_wvaState_zero_mapL hσ (Real.pi / 2) (spinPiHalfLCC_POVM_true ε)
    (meter_one_orth_zero hσ) (outcomeProb_spinPiHalfLCC_true hσ ε) hε
    (by rw [outcomeQFI_spinPiHalfLCC_true hσ, mul_one]), one_div]

theorem isMinRetainedEfficientLCC_spinPiHalfLCC {σ : ℝ} (hσ : 0 < σ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsMinRetainedEfficientLCC (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0)
      (spinPiHalfLCC_POVM ε) {true} := by
  refine isMinRetainedEfficientLCC_singleton_true (isOperatorPOVM_spinPiHalfLCC hε0.le hε1.le)
    (pureQFI_wvaState_pos hσ (Real.pi / 2) 0) ?_ (compressionLoss_spinPiHalfLCC hσ hε0.ne') ?_ ?_
  · rw [outcomeProb_spinPiHalfLCC_true hσ]; exact hε0
  · rw [compressionCapacity_spinPiHalfLCC hσ, one_lt_inv₀ hε0]; exact hε1
  · rw [outcomeQFI_spinPiHalfLCC_true hσ]; positivity

theorem spinPiHalfLCC_POVM_true_eq_orthProj_add_gauge {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    spinPiHalfLCC_POVM ε true =
      orthProj (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0) +
        spinPiHalfLCC_gauge σ ε := by
  rw [spinPiHalfLCC_POVM_true, orthProj_wvaState_zero hσ, spinPiHalfLCC_gauge_def, neg_div,
    ← add_assoc, ← HilbertTensor.mapL_add_right, add_sub_cancel, ← HilbertTensor.mapL_add_left]

theorem inner_normOrthDeriv_spinPiHalfLCC_gauge {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    ⟪normOrthDeriv (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0),
      spinPiHalfLCC_gauge σ ε
        (normOrthDeriv (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0))⟫_ℂ =
      0 := by
  rw [spinPiHalfLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, add_apply,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, sub_apply, one_apply_eq_self,
    pureDensity_apply, inner_self_eq_norm_sq_to_K, norm_meterHermite hσ 1, smul_apply,
    spinProj_apply, spinProj_apply, neg_div, ← neg_div, spinKet_pi_div_two_orth_neg]
  simp

theorem inner_normOrthDeriv_spinPiHalfLCC_gauge_state {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    ⟪normOrthDeriv (wvaState σ (Real.pi / 2) 0) (wvaStateDeriv σ (Real.pi / 2) 0),
      spinPiHalfLCC_gauge σ ε (wvaState σ (Real.pi / 2) 0)⟫_ℂ = 0 := by
  rw [spinPiHalfLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, wvaState_zero, add_apply,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, spinProj_apply,
    spinKet_neg_pi_div_two_orth_pos, zero_smul, HilbertTensor.zero_tmul, zero_add, smul_apply,
    spinProj_apply, one_apply_eq_self, HilbertTensor.inner_tmul, inner_meterHermite_one_zero hσ,
    mul_zero]

theorem inner_state_spinPiHalfLCC_gauge {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    ⟪wvaState σ (Real.pi / 2) 0,
      spinPiHalfLCC_gauge σ ε (wvaState σ (Real.pi / 2) 0)⟫_ℂ = (ε : ℂ) := by
  rw [spinPiHalfLCC_gauge_def, wvaState_zero, add_apply, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul, spinProj_apply, spinKet_neg_pi_div_two_orth_pos, zero_smul,
    HilbertTensor.zero_tmul, zero_add, smul_apply, spinProj_apply, inner_self_eq_norm_sq_to_K,
    norm_spinKet, one_apply_eq_self, HilbertTensor.inner_tmul, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, norm_spinKet, inner_meterHermite_self hσ 0]
  simp

/-- Meter-side exact LCC binary POVM:
`true ↦ 1 ⊗ (Π_{φ₁} + ε Π_{φ₀})`, `false ↦ 1 ⊗ (1 - Π_{φ₁} - ε Π_{φ₀})`. -/
def meterLCC_POVM (σ ε : ℝ) (b : Bool) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  if b then
    HilbertTensor.mapL 1 (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0))
  else
    HilbertTensor.mapL 1
      (1 - pureDensity (meterHermite σ 1) - (ε : ℂ) • pureDensity (meterHermite σ 0))

/-- Definitional expansion of `meterLCC_POVM`. -/
theorem meterLCC_POVM_def (σ ε : ℝ) (b : Bool) :
    meterLCC_POVM σ ε b =
      if b then
        HilbertTensor.mapL 1
          (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0))
      else
        HilbertTensor.mapL 1
          (1 - pureDensity (meterHermite σ 1) - (ε : ℂ) • pureDensity (meterHermite σ 0)) := by
  rfl

@[simp] theorem meterLCC_POVM_true (σ ε : ℝ) :
    meterLCC_POVM σ ε true =
      HilbertTensor.mapL 1
        (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0)) := by rfl

@[simp] theorem meterLCC_POVM_false (σ ε : ℝ) :
    meterLCC_POVM σ ε false =
      HilbertTensor.mapL 1
        (1 - pureDensity (meterHermite σ 1) - (ε : ℂ) • pureDensity (meterHermite σ 0)) := by
  rfl

/-- Theorem 2 gauge operator `Λ = Π_{-θ - π} ⊗ Π_{φ₁} + ε (1 ⊗ Π_{φ₀})` for the meter LCC. -/
def meterLCC_gauge (σ θ ε : ℝ) :
    HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) →L[ℂ]
      HilbertTensor ℂ (EuclideanSpace ℂ (Fin 2)) (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertTensor.mapL (spinProj (-θ - Real.pi)) (pureDensity (meterHermite σ 1)) +
    HilbertTensor.mapL 1 ((ε : ℂ) • pureDensity (meterHermite σ 0))

/-- Definitional expansion of `meterLCC_gauge`. -/
theorem meterLCC_gauge_def (σ θ ε : ℝ) :
    meterLCC_gauge σ θ ε =
      HilbertTensor.mapL (spinProj (-θ - Real.pi)) (pureDensity (meterHermite σ 1)) +
        HilbertTensor.mapL 1 ((ε : ℂ) • pureDensity (meterHermite σ 0)) := by rfl

theorem isOperatorPOVM_meterLCC {σ : ℝ} (hσ : 0 < σ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsOperatorPOVM (meterLCC_POVM σ ε) := by
  rw [isOperatorPOVM_iff]
  refine ⟨fun b ↦ ?_, ?_⟩
  · cases b
    · exact mapL_nonneg one_nonneg_clm
        (one_sub_pureDensity_sub_smul_pureDensity_nonneg (norm_meterHermite hσ 1)
          (norm_meterHermite hσ 0) (inner_meterHermite_one_zero hσ) hε1)
    · exact mapL_nonneg one_nonneg_clm
        (add_nonneg (pureDensity_nonneg _) (smul_ofReal_nonneg hε0 (pureDensity_nonneg _)))
  · rw [Fintype.sum_bool, meterLCC_POVM_true, meterLCC_POVM_false, ← HilbertTensor.mapL_add_right]
    have hsum :
        (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0)) +
          (1 - pureDensity (meterHermite σ 1) - (ε : ℂ) • pureDensity (meterHermite σ 0)) =
          1 := by abel
    rw [hsum, HilbertTensor.mapL_one_one]

private lemma meterLCC_op_apply_zero {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0))
        (meterHermite σ 0) = (ε : ℂ) • meterHermite σ 0 := by
  rw [add_apply, smul_apply, pureDensity_apply, pureDensity_apply,
    inner_meterHermite_one_zero hσ, inner_meterHermite_self hσ 0, zero_smul, zero_add, one_smul]

private lemma meterLCC_op_apply_one {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0))
        (meterHermite σ 1) = meterHermite σ 1 := by
  rw [add_apply, smul_apply, pureDensity_apply, pureDensity_apply,
    inner_meterHermite_self hσ 1, inner_meterHermite_zero_one hσ, one_smul, zero_smul, smul_zero,
    add_zero]

private lemma meterLCC_cross_zero {σ : ℝ} (hσ : 0 < σ) (ε : ℝ) :
    ⟪meterHermite σ 1,
      (pureDensity (meterHermite σ 1) + (ε : ℂ) • pureDensity (meterHermite σ 0))
        (meterHermite σ 0)⟫_ℂ = 0 := by
  rw [meterLCC_op_apply_zero hσ, inner_smul_right, inner_meterHermite_one_zero hσ, mul_zero]

theorem outcomeProb_meterLCC_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    outcomeProb (wvaState σ θ 0) (meterLCC_POVM σ ε) true = ε := by
  rw [outcomeProb_wvaState_zero_mapL σ θ (meterLCC_POVM_true σ ε), one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, norm_spinKet, meterLCC_op_apply_zero hσ, inner_smul_right,
    inner_meterHermite_self hσ 0]
  simp

theorem clOutcomeQFI_meterLCC_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    clOutcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (meterLCC_POVM σ ε) true = 0 :=
  clOutcomeQFI_wvaState_zero_mapL_eq_zero σ θ (meterLCC_POVM_true σ ε) (meterLCC_cross_zero hσ ε)

theorem outcomeQFI_meterLCC_true {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    outcomeQFI (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (meterLCC_POVM σ ε) true = σ⁻¹ ^ 2 := by
  rw [outcomeQFI_wvaState_zero_mapL hσ θ (meterLCC_POVM_true σ ε), one_apply_eq_self,
    inner_self_eq_norm_sq_to_K, norm_spinKet, meterLCC_op_apply_one hσ,
    inner_meterHermite_self hσ 1]
  simp

theorem compressionLoss_meterLCC {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    compressionLoss (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (meterLCC_POVM σ ε) {true} = 0 := by
  rw [compressionLoss_wvaState_zero_mapL hσ θ (meterLCC_POVM_true σ ε) (meterLCC_cross_zero hσ ε)
    (outcomeProb_meterLCC_true hσ θ ε) hε
    (by rw [outcomeQFI_meterLCC_true hσ, mul_one]), sub_self]

theorem compressionCapacity_meterLCC {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    compressionCapacity (wvaState σ θ 0) (meterLCC_POVM σ ε) {true} = ε⁻¹ := by
  rw [compressionCapacity_def, Finset.sum_singleton, outcomeProb_meterLCC_true hσ]

/-- Sharp repair of `L429`: `1 ⊗ (Π_{φ₁} + ε Π_{φ₀})` achieves exact lossless compression gain
`η = c = ε⁻¹` (and `(ε ^ 2)⁻¹` when weighted by `ε ^ 2`, see `compressionGain_meterLCC_sq`). -/
theorem compressionGain_meterLCC {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    compressionGain (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (meterLCC_POVM σ ε) {true} =
      ε⁻¹ := by
  rw [compressionGain_wvaState_zero_mapL hσ θ (meterLCC_POVM_true σ ε) (meterLCC_cross_zero hσ ε)
    (outcomeProb_meterLCC_true hσ θ ε) hε
    (by rw [outcomeQFI_meterLCC_true hσ, mul_one]), one_div]

theorem isMinRetainedEfficientLCC_meterLCC {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsMinRetainedEfficientLCC (wvaState σ θ 0) (wvaStateDeriv σ θ 0)
      (meterLCC_POVM σ ε) {true} := by
  refine isMinRetainedEfficientLCC_singleton_true (isOperatorPOVM_meterLCC hσ hε0.le hε1.le)
    (pureQFI_wvaState_pos hσ θ 0) ?_ (compressionLoss_meterLCC hσ θ hε0.ne') ?_ ?_
  · rw [outcomeProb_meterLCC_true hσ]; exact hε0
  · rw [compressionCapacity_meterLCC hσ, one_lt_inv₀ hε0]; exact hε1
  · rw [outcomeQFI_meterLCC_true hσ]; positivity

theorem compressionCapacity_meterLCC_sq {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    compressionCapacity (wvaState σ θ 0) (meterLCC_POVM σ (ε ^ 2)) {true} = (ε ^ 2)⁻¹ :=
  compressionCapacity_meterLCC hσ θ (ε ^ 2)

theorem compressionGain_meterLCC_sq {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    compressionGain (wvaState σ θ 0) (wvaStateDeriv σ θ 0) (meterLCC_POVM σ (ε ^ 2)) {true} =
      (ε ^ 2)⁻¹ :=
  compressionGain_meterLCC hσ θ (pow_ne_zero 2 hε)

theorem isMinRetainedEfficientLCC_meterLCC_sq {σ : ℝ} (hσ : 0 < σ) (θ : ℝ) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsMinRetainedEfficientLCC (wvaState σ θ 0) (wvaStateDeriv σ θ 0)
      (meterLCC_POVM σ (ε ^ 2)) {true} :=
  isMinRetainedEfficientLCC_meterLCC hσ θ (sq_pos_of_pos hε0) (by nlinarith)

theorem meterLCC_POVM_true_eq_orthProj_add_gauge {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    meterLCC_POVM σ ε true =
      orthProj (wvaState σ θ 0) (wvaStateDeriv σ θ 0) + meterLCC_gauge σ θ ε := by
  rw [meterLCC_POVM_true, orthProj_wvaState_zero hσ, meterLCC_gauge_def, ← add_assoc,
    ← HilbertTensor.mapL_add_left, spinProj_add_orthogonal, HilbertTensor.mapL_add_right]

theorem inner_normOrthDeriv_meterLCC_gauge {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    ⟪normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0),
      meterLCC_gauge σ θ ε (normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0))⟫_ℂ = 0 := by
  have horth_spin : ⟪spinKet (-θ - Real.pi), spinKet (-θ)⟫_ℂ = 0 := by
    have harg : (-θ - Real.pi - -θ) / 2 = -(Real.pi / 2) := by ring
    rw [inner_spinKet, harg, Real.cos_neg, Real.cos_pi_div_two, Complex.ofReal_zero]
  rw [meterLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, add_apply, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul, spinProj_apply, horth_spin, zero_smul, HilbertTensor.zero_tmul,
    zero_add, smul_apply, pureDensity_apply, inner_meterHermite_zero_one hσ, zero_smul, smul_zero,
    HilbertTensor.tmul_zero, inner_zero_right]

theorem inner_normOrthDeriv_meterLCC_gauge_state {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    ⟪normOrthDeriv (wvaState σ θ 0) (wvaStateDeriv σ θ 0),
      meterLCC_gauge σ θ ε (wvaState σ θ 0)⟫_ℂ = 0 := by
  rw [meterLCC_gauge_def, normOrthDeriv_wvaState_zero hσ, wvaState_zero, add_apply,
    HilbertTensor.mapL_tmul, HilbertTensor.mapL_tmul, pureDensity_apply,
    inner_meterHermite_one_zero hσ, zero_smul, HilbertTensor.tmul_zero, zero_add,
    one_apply_eq_self, smul_apply, pureDensity_apply, inner_meterHermite_self hσ 0, one_smul,
    HilbertTensor.inner_tmul, inner_smul_right, inner_meterHermite_one_zero hσ, mul_zero,
    mul_zero]

theorem inner_state_meterLCC_gauge {σ : ℝ} (hσ : 0 < σ) (θ ε : ℝ) :
    ⟪wvaState σ θ 0, meterLCC_gauge σ θ ε (wvaState σ θ 0)⟫_ℂ = (ε : ℂ) := by
  rw [meterLCC_gauge_def, wvaState_zero, add_apply, HilbertTensor.mapL_tmul,
    HilbertTensor.mapL_tmul, pureDensity_apply, inner_meterHermite_one_zero hσ, zero_smul,
    HilbertTensor.tmul_zero, zero_add, one_apply_eq_self, smul_apply, pureDensity_apply,
    inner_meterHermite_self hσ 0, one_smul, HilbertTensor.inner_tmul, inner_smul_right,
    inner_self_eq_norm_sq_to_K, norm_spinKet, inner_meterHermite_self hσ 0]
  simp

end WVAAndLCCChannels

end Papers.arxiv_2311_06679
