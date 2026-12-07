module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v2),
   https://arxiv.org/abs/2301.02269v2, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02269.Ladder

import PaperLib.Analysis.Distribution.SchwartzSpace.Nuclear
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# `N`-Representation of Schwartz Space and Unitary Oscillator Phase Flow

This module establishes the Hermite `N`-representation theorem for the complex Schwartz space
`𝓢(ℝ, ℂ)` and constructs the continuous unitary harmonic-oscillator phase group
`exp(-i θ a† a)` on `𝓢(ℝ, ℂ)` under standard Lean axioms, together with its ladder-operator
conjugation identities and strong `L²(ℝ; ℂ)` differentiability.

## Main declarations

- **Rapid decay & `N`-representation**:
  - `Papers.arxiv_2301_02269.summable_nat_pow_mul_norm_inner_toL2CLM`,
    `Papers.arxiv_2301_02269.summable_nat_pow_mul_norm_sq_inner_toL2CLM`
  - `Papers.arxiv_2301_02269.hasSum_hermiteSchwartzC`,
    `Papers.arxiv_2301_02269.schwartzOfSeq`,
    `Papers.arxiv_2301_02269.summable_smul_hermiteSchwartzC_of_rapidDecay`,
    `Papers.arxiv_2301_02269.inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq`,
    `Papers.arxiv_2301_02269.existsUnique_schwartz_of_rapidDecay`
- **Oscillator phase flow `exp(-i θ a† a)`**:
  - `Papers.arxiv_2301_02269.oscillatorPhase`,
    `Papers.arxiv_2301_02269.oscillatorPhase_hermiteSchwartzC`,
    `Papers.arxiv_2301_02269.oscillatorPhase_zero`,
    `Papers.arxiv_2301_02269.oscillatorPhase_add`,
    `Papers.arxiv_2301_02269.oscillatorPhase_neg`,
    `Papers.arxiv_2301_02269.inner_toL2CLM_oscillatorPhase`
  - `Papers.arxiv_2301_02269.oscillatorPhase_annihilCLM`,
    `Papers.arxiv_2301_02269.oscillatorPhase_createCLM`,
    `Papers.arxiv_2301_02269.hasDerivAt_toL2CLM_oscillatorPhase`

## Source correspondence

Formalizes the Schwartz-space `N`-representation and oscillator phase conjugation identities used
in `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v2`):
- Appendix, `lines 389–390`: oscillator phase conjugation identities
  `e^{i θ a†a} a e^{-i θ a†a} = e^{-i θ} a` (`oscillatorPhase_annihilCLM`) and
  `e^{i θ a†a} a† e^{-i θ a†a} = e^{i θ} a†` (`oscillatorPhase_createCLM`).
- Appendix, `lines 437–441`: `N`-representation characterization of `𝓢(ℝ, ℂ)`
  (`hasSum_hermiteSchwartzC`, `existsUnique_schwartz_of_rapidDecay`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace NNReal

/-! ### 1. Polynomial Rapid Decay of Hermite Coordinates -/

private noncomputable def numberAddOneCLM : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  numberCLM + ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)

private theorem inner_hermiteFunctionLp_toL2CLM_numberAddOneCLM_pow
    (ψ : 𝓢(ℝ, ℂ)) (k n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ((numberAddOneCLM ^ k) ψ)⟫_ℂ =
      ((n : ℂ) + 1) ^ k * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (numberAddOneCLM ((numberAddOneCLM ^ k) ψ))⟫_ℂ =
      _
    have hstep : ⟪TauCeti.hermiteFunctionLp ℂ n,
        toL2CLM (numberAddOneCLM ((numberAddOneCLM ^ k) ψ))⟫_ℂ =
        ((n : ℂ) + 1) * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ((numberAddOneCLM ^ k) ψ)⟫_ℂ := by
      simp only [numberAddOneCLM, add_apply, id_apply, map_add, inner_add_right,
        inner_hermiteFunctionLp_toL2CLM_numberCLM]
      ring
    rw [hstep, ih, pow_succ']
    ring

private theorem norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_of_nonneg (by positivity)]

private theorem summable_inv_nat_add_one_sq :
    Summable fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2)⁻¹ := by
  have hp := Real.summable_nat_pow_inv.2 (show 1 < 2 by norm_num)
  rw [← summable_nat_add_iff (f := fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) 1] at hp
  exact hp.congr fun n ↦ by simp

/-- Polynomial rapid decay of Hermite inner products of `ψ ∈ 𝓢(ℝ, ℂ)` (norm form):
`∑' n, (n + 1)^m ‖⟪ψₙ, ψ⟫‖ < ∞`. -/
theorem summable_nat_pow_mul_norm_inner_toL2CLM (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Summable fun n : ℕ ↦
      ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ := by
  let φ : 𝓢(ℝ, ℂ) := (numberAddOneCLM ^ (m + 1)) ψ
  have hsq : Summable fun n : ℕ ↦
      (((n : ℝ) + 1) ^ (m + 1) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖) ^ 2 := by
    refine (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (toL2CLM φ)).congr fun n ↦ ?_
    rw [inner_hermiteFunctionLp_toL2CLM_numberAddOneCLM_pow ψ (m + 1) n, norm_mul, norm_pow,
      norm_natCast_add_one]
  refine (hsq.add summable_inv_nat_add_one_sq).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  set x : ℝ := ((n : ℝ) + 1) ^ (m + 1) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖
  set y : ℝ := ((n : ℝ) + 1)⁻¹
  have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
  have hxy : ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ = x * y := by
    dsimp only [x, y]; rw [pow_succ]; field_simp [hpos]
  have hy2 : (((n : ℝ) + 1) ^ 2)⁻¹ = y ^ 2 := by simp [y]
  rw [hxy, hy2]
  nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]

/-- Polynomial rapid decay of Hermite inner products of `ψ ∈ 𝓢(ℝ, ℂ)` (squared norm form):
`∑' n, (n + 1)^m ‖⟪ψₙ, ψ⟫‖² < ∞`. -/
theorem summable_nat_pow_mul_norm_sq_inner_toL2CLM (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    Summable fun n : ℕ ↦
      ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ^ 2 := by
  let φ : 𝓢(ℝ, ℂ) := (numberAddOneCLM ^ m) ψ
  refine (TauCeti.summable_norm_sq_inner_hermiteFunctionLp (toL2CLM φ)).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  rw [inner_hermiteFunctionLp_toL2CLM_numberAddOneCLM_pow ψ m n, norm_mul, norm_pow,
    norm_natCast_add_one, mul_pow]
  have hle : ((n : ℝ) + 1) ^ m ≤ (((n : ℝ) + 1) ^ m) ^ 2 :=
    le_self_pow₀ (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])) (by norm_num)
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-! ### 2. `N`-Representation Theorem for `𝓢(ℝ, ℂ)` & Unitary Phase Flow `exp(-i θ a†a)` -/

private noncomputable def euclidFinOneLIE : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [Real.norm_eq_abs, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rfl

private noncomputable def euclidFinOneCLE : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  euclidFinOneLIE.toContinuousLinearEquiv

private noncomputable def ofFinOneSchwartz :
    𝓢(EuclideanSpace ℝ (Fin 1), ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidFinOneCLE.symm

private noncomputable def toFinOneSchwartz :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ euclidFinOneCLE

private theorem ofFinOneSchwartz_toFinOneSchwartz (ψ : 𝓢(ℝ, ℂ)) :
    ofFinOneSchwartz (toFinOneSchwartz ψ) = ψ := by
  ext t
  rfl

private theorem ofFinOneSchwartz_hermitePiSchwartz (n : ℕ) :
    ofFinOneSchwartz (SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n)) =
      hermiteSchwartzC n := by
  ext t
  rw [ofFinOneSchwartz, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_one, hermiteSchwartzC_apply]
  rfl

private theorem hermiteCoeffCLM_toFinOneSchwartz (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    SchwartzMap.hermiteCoeffCLM 1 (fun _ : Fin 1 ↦ n) (toFinOneSchwartz ψ) =
      ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  rw [SchwartzMap.hermiteCoeffCLM_apply]
  have hmp := euclidFinOneLIE.measurePreserving
  have hcomp : (fun x : EuclideanSpace ℝ (Fin 1) ↦
      SchwartzMap.hermitePiSchwartz 1 (fun _ : Fin 1 ↦ n) x * (toFinOneSchwartz ψ) x) =
      fun x : EuclideanSpace ℝ (Fin 1) ↦
        hermiteSchwartzC n (euclidFinOneLIE x) * ψ (euclidFinOneLIE x) := by
    ext x
    rw [SchwartzMap.hermitePiSchwartz_apply, Fin.prod_univ_one, toFinOneSchwartz,
      compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hermiteSchwartzC_apply]
    rfl
  rw [hcomp, hmp.integral_comp euclidFinOneCLE.toHomeomorph.measurableEmbedding
    (fun t : ℝ ↦ hermiteSchwartzC n t * ψ t)]
  rw [← toL2CLM_hermiteSchwartzC n, toL2CLM_apply, toL2CLM_apply,
    SchwartzMap.inner_toL2_toL2_eq (hermiteSchwartzC n) ψ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Unconditional Hermite expansion in `𝓢(ℝ, ℂ)`: every complex Schwartz function equals the
unconditionally convergent series of its Hermite projections in `𝓢(ℝ, ℂ)`. -/
theorem hasSum_hermiteSchwartzC (ψ : 𝓢(ℝ, ℂ)) :
    HasSum (fun n : ℕ ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ • hermiteSchwartzC n)
      ψ := by
  have hexp := SchwartzMap.hasSum_hermite_expansion (toFinOneSchwartz ψ)
  have hmap := (ofFinOneSchwartz.hasSum hexp).congr_fun fun α ↦ by
    rw [map_smul]
  rw [ofFinOneSchwartz_toFinOneSchwartz] at hmap
  let eqv : (Fin 1 → ℕ) ≃ ℕ := Equiv.funUnique (Fin 1) ℕ
  have hreidx := (eqv.symm.hasSum_iff).2 hmap
  refine hreidx.congr_fun fun n ↦ ?_
  have hα : eqv.symm n = fun _ : Fin 1 ↦ n := rfl
  rw [Function.comp_apply, hα, hermiteCoeffCLM_toFinOneSchwartz,
    ofFinOneSchwartz_hermitePiSchwartz]

/-- Reconstructs a complex Schwartz function from a sequence of Hermite coordinates via
`∑' n : ℕ, c n • hermiteSchwartzC n`. -/
noncomputable def schwartzOfSeq (c : ℕ → ℂ) : 𝓢(ℝ, ℂ) :=
  ∑' n : ℕ, c n • hermiteSchwartzC n

/-- Definitional unfolding of `schwartzOfSeq`. -/
theorem schwartzOfSeq_def (c : ℕ → ℂ) :
    schwartzOfSeq c = ∑' n : ℕ, c n • hermiteSchwartzC n := by
  rfl

private theorem exists_seminorm_hermiteSchwartzC_le (k m : ℕ) :
    ∃ C > 0, ∃ N : ℕ, ∀ n : ℕ,
      SchwartzMap.seminorm ℂ k m (hermiteSchwartzC n) ≤ C * ((n : ℝ) + 1) ^ N := by
  obtain ⟨s, D, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin 1)) ℂ)
    ((schwartzSeminormFamily ℂ ℝ ℂ (k, m)).comp ofFinOneSchwartz.toLinearMap)
    (((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, m)).comp
      ofFinOneSchwartz.continuous)
  choose Cp hCp Np hpp using fun p : ℕ × ℕ ↦
    SchwartzMap.exists_seminorm_hermitePiSchwartz_le 1 p.1 p.2
  let N : ℕ := s.sup Np
  let C₁ : ℝ := ∑ p ∈ s, Cp p
  have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun p _ ↦ (hCp p).le
  refine ⟨(D : ℝ) * C₁ + 1, by positivity, N, fun n ↦ ?_⟩
  let α : Fin 1 → ℕ := fun _ ↦ n
  have hW : (1 : ℝ) + ∑ i : Fin 1, (α i : ℝ) = (n : ℝ) + 1 := by simp [α, add_comm]
  have hW1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin 1)) ℂ))
      (SchwartzMap.hermitePiSchwartz 1 α) ≤ C₁ * ((n : ℝ) + 1) ^ N :=
    Seminorm.finset_sup_apply_le (mul_nonneg hC₁ (by positivity)) fun p hp ↦
      ((hpp p α).trans_eq (by rw [hW])).trans <| (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hW1 (Finset.le_sup (f := Np) hp)) (hCp p).le).trans <|
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun q _ ↦ (hCp q).le) hp) (by positivity)
  have hstep := hs (SchwartzMap.hermitePiSchwartz 1 α)
  simp only [Seminorm.comp_apply, ContinuousLinearMap.coe_coe, schwartzSeminormFamily_apply,
    smul_apply, NNReal.smul_def, smul_eq_mul] at hstep
  dsimp only [α] at hstep hsup
  rw [ofFinOneSchwartz_hermitePiSchwartz] at hstep
  nlinarith [hstep.trans (mul_le_mul_of_nonneg_left hsup D.coe_nonneg),
    one_le_pow₀ hW1 (n := N)]

/-- Unconditional summability in `𝓢(ℝ, ℂ)` of a rapid-decay Hermite series. -/
theorem summable_smul_hermiteSchwartzC_of_rapidDecay {c : ℕ → ℂ}
    (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖c n‖ ≤ C) :
    Summable fun n : ℕ ↦ c n • hermiteSchwartzC n := by
  refine WithSeminorms.summable_of_summable_seminorm
    (schwartz_withSeminorms ℂ ℝ ℂ) fun ⟨k, m⟩ ↦ ?_
  obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_hermiteSchwartzC_le k m
  obtain ⟨C₂, h2⟩ := hc (N₁ + 2)
  set Q : ℝ := max C₂ 0
  refine (summable_inv_nat_add_one_sq.mul_left (C₁ * Q)).of_nonneg_of_le
    (fun _ ↦ apply_nonneg _ _) fun n ↦ ?_
  set W : ℝ := (n : ℝ) + 1
  have hWpos : 0 < W := by positivity
  have hc_le : ‖c n‖ ≤ Q * (W ^ (N₁ + 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]
    exact (h2 n).trans (le_max_left _ _)
  change SchwartzMap.seminorm ℂ k m (c n • hermiteSchwartzC n) ≤ _
  rw [map_smul_eq_mul]
  calc ‖c n‖ * SchwartzMap.seminorm ℂ k m (hermiteSchwartzC n)
      ≤ (Q * (W ^ (N₁ + 2))⁻¹) * (C₁ * W ^ N₁) :=
        mul_le_mul hc_le (h1 n) (apply_nonneg _ _) (by positivity)
    _ = (C₁ * Q) * (W ^ 2)⁻¹ := by
        rw [pow_add, mul_inv]; have hWN : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'; field_simp [hWN]

/-- `HasSum` witness for `schwartzOfSeq c` under rapid decay. -/
theorem hasSum_schwartzOfSeq {c : ℕ → ℂ}
    (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖c n‖ ≤ C) :
    HasSum (fun n : ℕ ↦ c n • hermiteSchwartzC n) (schwartzOfSeq c) :=
  (summable_smul_hermiteSchwartzC_of_rapidDecay hc).hasSum

/-- Hermite coordinates of `schwartzOfSeq c` recover `c` under rapid decay. -/
theorem inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq {c : ℕ → ℂ}
    (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖c n‖ ≤ C) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (schwartzOfSeq c)⟫_ℂ = c n := by
  have h1 := (toL2CLM.hasSum (hasSum_schwartzOfSeq hc)).congr_fun fun k ↦ by
    rw [map_smul, toL2CLM_hermiteSchwartzC]
  have h2 := (innerSL ℂ (TauCeti.hermiteFunctionLp ℂ n)).hasSum h1
  change HasSum (fun k : ℕ ↦
      ⟪TauCeti.hermiteFunctionLp ℂ n, c k • TauCeti.hermiteFunctionLp ℂ k⟫_ℂ)
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (schwartzOfSeq c)⟫_ℂ at h2
  have h3 : HasSum (fun k : ℕ ↦ if k = n then c n else 0)
      ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (schwartzOfSeq c)⟫_ℂ := by
    refine h2.congr_fun fun k ↦ ?_
    rw [inner_smul_right, TauCeti.inner_hermiteFunctionLp]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn, Ne.symm hkn]
  exact h3.unique (hasSum_ite_eq n (c n))

/-- **`N`-Representation Theorem for `𝓢(ℝ, ℂ)`**: every rapid-decay sequence `c : ℕ → ℂ`
is the Hermite coordinate sequence of a unique Schwartz function `ψ ∈ 𝓢(ℝ, ℂ)`. -/
theorem existsUnique_schwartz_of_rapidDecay (c : ℕ → ℂ)
    (hc : ∀ m : ℕ, ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ‖c n‖ ≤ C) :
    ∃! ψ : 𝓢(ℝ, ℂ), ∀ n : ℕ, ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ = c n := by
  refine ⟨schwartzOfSeq c, inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq hc, fun ψ hψ ↦ ?_⟩
  exact ((hasSum_hermiteSchwartzC ψ).congr_fun fun n ↦ by rw [hψ n]).tsum_eq.symm

private theorem norm_exp_neg_I_mul (θ : ℝ) (n : ℕ) :
    ‖Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ)))‖ = 1 := by
  rw [show -(Complex.I * (θ : ℂ) * (n : ℂ)) = Complex.I * (((-(θ * (n : ℝ)) : ℝ) : ℂ)) by
    push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal _

private theorem rapidDecay_of_schwartz (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ,
      ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ C := by
  let φ : 𝓢(ℝ, ℂ) := (numberAddOneCLM ^ m) ψ
  refine ⟨‖toL2CLM φ‖, fun n ↦ ?_⟩
  calc ((n : ℝ) + 1) ^ m * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖
      = ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM φ⟫_ℂ‖ := by
        rw [inner_hermiteFunctionLp_toL2CLM_numberAddOneCLM_pow ψ m n, norm_mul, norm_pow,
          norm_natCast_add_one]
    _ ≤ ‖TauCeti.hermiteFunctionLp ℂ n‖ * ‖toL2CLM φ‖ := norm_inner_le_norm _ _
    _ = ‖toL2CLM φ‖ := by rw [TauCeti.norm_hermiteFunctionLp, one_mul]

private theorem rapidDecay_phase (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (m : ℕ) :
    ∃ C : ℝ, ∀ n : ℕ, ((n : ℝ) + 1) ^ m *
      ‖Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤ C := by
  obtain ⟨C, hC⟩ := rapidDecay_of_schwartz ψ m
  exact ⟨C, fun n ↦ by rw [norm_mul, norm_exp_neg_I_mul, one_mul]; exact hC n⟩

/-- Unitary harmonic-oscillator phase evolution `exp(-i θ a† a)` acting continuously and
linearly on the complex Schwartz space `𝓢(ℝ, ℂ)`. -/
noncomputable def oscillatorPhase (θ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let f : 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ) := fun ψ ↦ schwartzOfSeq fun n : ℕ ↦
    Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
      ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ
  have hadd : ∀ ψ φ : 𝓢(ℝ, ℂ), f (ψ + φ) = f ψ + f φ := fun ψ φ ↦ by
    have hψ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_phase θ ψ)
    have hφ := summable_smul_hermiteSchwartzC_of_rapidDecay (rapidDecay_phase θ φ)
    simp only [f, schwartzOfSeq_def, map_add, inner_add_right]
    rw [← hψ.tsum_add hφ]
    exact tsum_congr fun n ↦ by rw [mul_add, add_smul]
  have hsmul : ∀ (a : ℂ) (ψ : 𝓢(ℝ, ℂ)), f (a • ψ) = a • f ψ := fun a ψ ↦ by
    have hψ := (hasSum_schwartzOfSeq (rapidDecay_phase θ ψ)).const_smul a
    dsimp only [f]
    rw [← hψ.tsum_eq, schwartzOfSeq_def]
    refine tsum_congr fun n ↦ ?_
    simp only [map_smul, inner_smul_right, smul_smul]; congr 1; ring
  { toFun := f
    map_add' := hadd
    map_smul' := hsmul
    cont := by
      refine WithSeminorms.continuous_of_isBounded
        (schwartz_withSeminorms ℂ ℝ ℂ) (schwartz_withSeminorms ℂ ℝ ℂ)
        ({ toFun := f, map_add' := hadd, map_smul' := hsmul } : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ))
        fun ⟨k, m⟩ ↦ ?_
      obtain ⟨C₁, hC₁, N₁, h1⟩ := exists_seminorm_hermiteSchwartzC_le k m
      let T : 𝓢(ℝ, ℂ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
        toL2CLM.comp (numberAddOneCLM ^ (N₁ + 2))
      obtain ⟨s, C₂, _, hT⟩ := Seminorm.bound_of_continuous
        (schwartz_withSeminorms ℂ ℝ ℂ)
        ((normSeminorm ℂ (Lp ℂ 2 (volume : Measure ℝ))).comp T.toLinearMap)
        (continuous_norm.comp T.continuous)
      let S₂ : ℝ := ∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹
      let K : ℝ≥0 := ⟨C₁ * (C₂ : ℝ) * S₂, by positivity⟩
      refine ⟨s, K, fun ψ ↦ ?_⟩
      set Q : ℝ := (s.sup (schwartzSeminormFamily ℂ ℝ ℂ)) ψ
      have hterm_le : ∀ n : ℕ,
          schwartzSeminormFamily ℂ ℝ ℂ (k, m)
            ((Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
              ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) • hermiteSchwartzC n) ≤
            (C₁ * (C₂ : ℝ) * Q) * (((n : ℝ) + 1) ^ 2)⁻¹ := fun n ↦ by
        change SchwartzMap.seminorm ℂ k m _ ≤ _
        rw [map_smul_eq_mul, norm_mul, norm_exp_neg_I_mul, one_mul]
        set W : ℝ := (n : ℝ) + 1
        have hWpos : 0 < W := by positivity
        have hc2 : ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ ≤
            ((C₂ : ℝ) * Q) * (W ^ (N₁ + 2))⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hWpos _), mul_comm]
          calc W ^ (N₁ + 2) * ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖
              = ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ((numberAddOneCLM ^ (N₁ + 2)) ψ)⟫_ℂ‖ := by
                rw [inner_hermiteFunctionLp_toL2CLM_numberAddOneCLM_pow ψ (N₁ + 2) n,
                  norm_mul, norm_pow, norm_natCast_add_one]
            _ ≤ ‖TauCeti.hermiteFunctionLp ℂ n‖ * ‖T ψ‖ := norm_inner_le_norm _ _
            _ = ‖T ψ‖ := by rw [TauCeti.norm_hermiteFunctionLp, one_mul]
            _ ≤ (C₂ : ℝ) * Q := hT ψ
        calc ‖⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ‖ *
              SchwartzMap.seminorm ℂ k m (hermiteSchwartzC n)
            ≤ (((C₂ : ℝ) * Q) * (W ^ (N₁ + 2))⁻¹) * (C₁ * W ^ N₁) :=
              mul_le_mul hc2 (h1 n) (apply_nonneg _ _) (by positivity)
          _ = (C₁ * (C₂ : ℝ) * Q) * (W ^ 2)⁻¹ := by
              rw [pow_add, mul_inv]
              have hWN : W ^ N₁ ≠ 0 := (pow_pos hWpos N₁).ne'
              field_simp [hWN]
      have hsum_q : Summable fun n : ℕ ↦
          schwartzSeminormFamily ℂ ℝ ℂ (k, m)
            ((Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
              ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) • hermiteSchwartzC n) :=
        (summable_inv_nat_add_one_sq.mul_left (C₁ * (C₂ : ℝ) * Q)).of_nonneg_of_le
          (fun _ ↦ apply_nonneg _ _) hterm_le
      refine (WithSeminorms.seminorm_le_tsum_of_hasSum
        ((schwartz_withSeminorms ℂ ℝ ℂ).continuous_seminorm (k, m))
        (hasSum_schwartzOfSeq (rapidDecay_phase θ ψ)) hsum_q).trans ?_
      refine (hsum_q.tsum_le_tsum hterm_le (summable_inv_nat_add_one_sq.mul_left _)).trans_eq ?_
      rw [tsum_mul_left, smul_apply, NNReal.smul_def, smul_eq_mul,
        show (∑' n : ℕ, (((n : ℝ) + 1) ^ 2)⁻¹) = S₂ from rfl,
        show (K : ℝ) = C₁ * (C₂ : ℝ) * S₂ from rfl]
      change (C₁ * (C₂ : ℝ) * Q) * S₂ = (C₁ * (C₂ : ℝ) * S₂) * Q
      ring }

/-- Series evaluation of `oscillatorPhase θ ψ`. -/
theorem oscillatorPhase_apply (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    oscillatorPhase θ ψ = ∑' n : ℕ,
      (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) • hermiteSchwartzC n := by
  rfl

/-- `HasSum` expansion of `oscillatorPhase θ ψ` in `𝓢(ℝ, ℂ)`. -/
theorem hasSum_oscillatorPhase (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    HasSum (fun n : ℕ ↦
      (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) • hermiteSchwartzC n)
      (oscillatorPhase θ ψ) := by
  exact hasSum_schwartzOfSeq (rapidDecay_phase θ ψ)

/-- Hermite coordinates of `oscillatorPhase θ ψ`:
`⟪ψₙ, oscillatorPhase θ ψ⟫ = exp(-i θ n) ⟪ψₙ, ψ⟫`. -/
theorem inner_hermiteFunctionLp_toL2CLM_oscillatorPhase (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM (oscillatorPhase θ ψ)⟫_ℂ =
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ := by
  exact inner_hermiteFunctionLp_toL2CLM_schwartzOfSeq (rapidDecay_phase θ ψ) n

/-- Action of `oscillatorPhase θ` on complex Hermite Schwartz basis vectors:
`exp(-i θ a† a) ψₙ = exp(-i θ n) ψₙ`. -/
@[simp, grind =]
theorem oscillatorPhase_hermiteSchwartzC (θ : ℝ) (n : ℕ) :
    oscillatorPhase θ (hermiteSchwartzC n) =
      Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) • hermiteSchwartzC n := by
  have h2 : HasSum (fun k : ℕ ↦
      (Complex.exp (-(Complex.I * (θ : ℂ) * (k : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ k, toL2CLM (hermiteSchwartzC n)⟫_ℂ) • hermiteSchwartzC k)
      (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) • hermiteSchwartzC n) := by
    refine (hasSum_ite_eq n
      (Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) • hermiteSchwartzC n)).congr_fun
      fun k ↦ ?_
    rw [toL2CLM_hermiteSchwartzC, TauCeti.inner_hermiteFunctionLp]
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [hkn]
  exact (hasSum_oscillatorPhase θ (hermiteSchwartzC n)).unique h2

/-- Identity property of the oscillator phase group at `θ = 0`. -/
@[simp]
theorem oscillatorPhase_zero (ψ : 𝓢(ℝ, ℂ)) : oscillatorPhase 0 ψ = ψ := by
  exact ((hasSum_oscillatorPhase 0 ψ).congr_fun fun n ↦ by simp).unique (hasSum_hermiteSchwartzC ψ)

/-- Group law `exp(-i (θ₁ + θ₂) a† a) = exp(-i θ₁ a† a) ∘ exp(-i θ₂ a† a)`. -/
theorem oscillatorPhase_add (θ₁ θ₂ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    oscillatorPhase (θ₁ + θ₂) ψ = oscillatorPhase θ₁ (oscillatorPhase θ₂ ψ) := by
  have h1 : HasSum (fun n : ℕ ↦
      (Complex.exp (-(Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) * (n : ℂ))) *
        ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) • hermiteSchwartzC n)
      (oscillatorPhase θ₁ (oscillatorPhase θ₂ ψ)) := by
    refine ((oscillatorPhase θ₁).hasSum (hasSum_oscillatorPhase θ₂ ψ)).congr_fun fun n ↦ ?_
    rw [map_smul, oscillatorPhase_hermiteSchwartzC, smul_smul]; congr 1
    have hexp :
        Complex.exp (-(Complex.I * (θ₂ : ℂ) * (n : ℂ))) *
          Complex.exp (-(Complex.I * (θ₁ : ℂ) * (n : ℂ))) =
        Complex.exp (-(Complex.I * ((θ₁ + θ₂ : ℝ) : ℂ) * (n : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hexp]; ring
  exact (hasSum_oscillatorPhase (θ₁ + θ₂) ψ).unique h1

/-- Unitarity of `oscillatorPhase θ` with respect to the `L²(ℝ; ℂ)` inner product. -/
theorem inner_toL2CLM_oscillatorPhase (θ : ℝ) (ψ φ : 𝓢(ℝ, ℂ)) :
    ⟪toL2CLM (oscillatorPhase θ ψ), toL2CLM (oscillatorPhase θ φ)⟫_ℂ =
      ⟪toL2CLM ψ, toL2CLM φ⟫_ℂ := by
  rw [← TauCeti.tsum_inner_mul_inner_hermiteFunctionLp (toL2CLM (oscillatorPhase θ ψ))
      (toL2CLM (oscillatorPhase θ φ)),
    ← TauCeti.tsum_inner_mul_inner_hermiteFunctionLp (toL2CLM ψ) (toL2CLM φ)]
  refine tsum_congr fun n ↦ ?_
  rw [← inner_conj_symm (x := toL2CLM (oscillatorPhase θ ψ))
      (y := TauCeti.hermiteFunctionLp ℂ n),
    ← inner_conj_symm (x := toL2CLM ψ) (y := TauCeti.hermiteFunctionLp ℂ n),
    inner_hermiteFunctionLp_toL2CLM_oscillatorPhase,
    inner_hermiteFunctionLp_toL2CLM_oscillatorPhase, map_mul]
  set w : ℂ := Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ)))
  have hw : starRingEnd ℂ w * w = 1 := by
    dsimp only [w]; rw [← Complex.exp_conj, ← Complex.exp_add]; simp
  calc (starRingEnd ℂ w * starRingEnd ℂ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ) *
        (w * ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM φ⟫_ℂ)
      = (starRingEnd ℂ w * w) * (starRingEnd ℂ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ *
          ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM φ⟫_ℂ) := by ring
    _ = starRingEnd ℂ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ *
          ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM φ⟫_ℂ := by rw [hw, one_mul]

/-- Inverse property of `oscillatorPhase`: `oscillatorPhase (-θ) (oscillatorPhase θ ψ) = ψ`. -/
@[simp]
theorem oscillatorPhase_neg (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    oscillatorPhase (-θ) (oscillatorPhase θ ψ) = ψ := by
  rw [← oscillatorPhase_add, neg_add_cancel, oscillatorPhase_zero]

private theorem exp_phase_annihil_conj (θ : ℝ) (m : ℕ) :
    Complex.exp (-(Complex.I * (θ : ℂ) * ((m + 1 : ℕ) : ℂ))) *
      Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ) * (m : ℂ))) =
    Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private theorem exp_phase_create_conj (θ : ℝ) (n : ℕ) :
    Complex.exp (-(Complex.I * (θ : ℂ) * (n : ℂ))) *
      Complex.exp (-(Complex.I * ((-θ : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ))) =
    Complex.exp (Complex.I * (θ : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Conjugation of the annihilation operator by the oscillator phase flow:
`exp(i θ a† a) a exp(-i θ a† a) = exp(-i θ) a`. -/
theorem oscillatorPhase_annihilCLM (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    oscillatorPhase (-θ) (annihilCLM (oscillatorPhase θ ψ)) =
      Complex.exp (-(Complex.I * (θ : ℂ))) • annihilCLM ψ := by
  have h1 := ((oscillatorPhase (-θ)).comp annihilCLM).hasSum (hasSum_oscillatorPhase θ ψ)
  have h2 := (Complex.exp (-(Complex.I * (θ : ℂ))) • annihilCLM).hasSum
    (hasSum_hermiteSchwartzC ψ)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, annihilCLM_hermiteSchwartzC,
    oscillatorPhase_hermiteSchwartzC]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel, smul_smul]; congr 1
    rw [← exp_phase_annihil_conj θ m]; ring

/-- Conjugation of the creation operator by the oscillator phase flow:
`exp(i θ a† a) a† exp(-i θ a† a) = exp(i θ) a†`. -/
theorem oscillatorPhase_createCLM (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    oscillatorPhase (-θ) (createCLM (oscillatorPhase θ ψ)) =
      Complex.exp (Complex.I * (θ : ℂ)) • createCLM ψ := by
  have h1 := ((oscillatorPhase (-θ)).comp createCLM).hasSum (hasSum_oscillatorPhase θ ψ)
  have h2 := (Complex.exp (Complex.I * (θ : ℂ)) • createCLM).hasSum (hasSum_hermiteSchwartzC ψ)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul, createCLM_hermiteSchwartzC,
    oscillatorPhase_hermiteSchwartzC, smul_smul]
  congr 1
  rw [← exp_phase_create_conj θ n]; ring

/-- Strong `L²`-differentiability of the oscillator phase group:
`d/dθ (toL2CLM (oscillatorPhase θ ψ)) = -i • toL2CLM (numberCLM (oscillatorPhase θ ψ))`. -/
theorem hasDerivAt_toL2CLM_oscillatorPhase (θ : ℝ) (ψ : 𝓢(ℝ, ℂ)) :
    HasDerivAt (fun s : ℝ ↦ toL2CLM (oscillatorPhase s ψ))
      (-(Complex.I) • toL2CLM (numberCLM (oscillatorPhase θ ψ))) θ := by
  let c : ℕ → ℂ := fun n ↦ ⟪TauCeti.hermiteFunctionLp ℂ n, toL2CLM ψ⟫_ℂ
  let g : ℕ → ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun n s ↦
    (Complex.exp (-(Complex.I * (s : ℂ) * (n : ℂ))) * c n) • TauCeti.hermiteFunctionLp ℂ n
  let g' : ℕ → ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun n s ↦
    (-(Complex.I * (n : ℂ)) * Complex.exp (-(Complex.I * (s : ℂ) * (n : ℂ))) * c n) •
      TauCeti.hermiteFunctionLp ℂ n
  let u : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) * ‖c n‖
  have hu : Summable u := by
    simpa only [u, c, pow_one] using summable_nat_pow_mul_norm_inner_toL2CLM ψ 1
  have hg : ∀ n y, HasDerivAt (g n) (g' n y) y := fun n y ↦ by
    have harg : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (s : ℂ) * (n : ℂ)))
        (-(Complex.I * (n : ℂ))) y := by
      have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) y := by
        simpa [Function.comp_def, Complex.ofRealCLM_apply] using
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id' y))
      convert ((hid.const_mul Complex.I).mul_const (n : ℂ)).neg using 1; ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (s : ℂ) * (n : ℂ))))
        (-(Complex.I * (n : ℂ)) * Complex.exp (-(Complex.I * (y : ℂ) * (n : ℂ)))) y := by
      simpa [mul_comm] using harg.cexp
    simpa [g, g', mul_assoc] using (hexp.mul_const (c n)).smul_const
      (TauCeti.hermiteFunctionLp ℂ n)
  have hg' : ∀ n y, ‖g' n y‖ ≤ u n := fun n y ↦ by
    dsimp only [g', u]
    rw [norm_smul, TauCeti.norm_hermiteFunctionLp, mul_one, norm_mul, norm_mul, norm_neg,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast, norm_exp_neg_I_mul, mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  have hg0 : Summable fun n ↦ g n 0 := by
    have h := (toL2CLM.hasSum (hasSum_hermiteSchwartzC ψ)).congr_fun fun n ↦ by
      rw [map_smul, toL2CLM_hermiteSchwartzC]
    simpa [g, c] using h.summable
  have htsum_eq : (fun z : ℝ ↦ ∑' n : ℕ, g n z) =
      fun z : ℝ ↦ toL2CLM (oscillatorPhase z ψ) := by
    funext z
    exact ((toL2CLM.hasSum (hasSum_oscillatorPhase z ψ)).congr_fun fun n ↦ by
      rw [map_smul, toL2CLM_hermiteSchwartzC]).tsum_eq
  have hderiv_eq : ∑' n : ℕ, g' n θ =
      -(Complex.I) • toL2CLM (numberCLM (oscillatorPhase θ ψ)) := by
    have hL := ((-(Complex.I) • (toL2CLM.comp numberCLM)).hasSum
      (hasSum_oscillatorPhase θ ψ)).congr_fun fun n ↦ by
        simp only [smul_apply, ContinuousLinearMap.comp_apply, map_smul,
          numberCLM_hermiteSchwartzC, toL2CLM_hermiteSchwartzC, smul_smul]
        rfl
    exact (hL.congr_fun fun n ↦ by dsimp only [g', c]; congr 1; ring).tsum_eq
  rw [← htsum_eq, ← hderiv_eq]
  exact hasDerivAt_tsum hu hg hg' hg0 θ

end Papers.arxiv_2301_02269
