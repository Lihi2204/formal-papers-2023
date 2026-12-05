module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Domingos Djinja, Sergei Silvestrov, and Alex Behakanira Tumwesigye, "Convergence of commutator of
linear integral operators with separable kernel representing monomial covariance type commutation
relations in L_p", arXiv:2305.09851 (v1), https://arxiv.org/abs/2305.09851. Original
paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2305.09851/README.md.
-/

public import Papers.arxiv_2305_09851.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Interval Trigonometric Integrals and Trigonometric Separable-Kernel Operators

Foundational trigonometric interval integrals and bounded four-term trigonometric separable-kernel
integral operators on `Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`) for Djinja, Silvestrov, and
Tumwesigye (`arXiv:2305.09851v1`):

1. Interval trigonometric integrals `trigSigma1`, `trigSigma2`, closed-form evaluations
   (`trigSigma1_eq`, `trigSigma2_eq_sub`, `trigSigma2_eq`), Pythagorean identity
   (`trigSigma1_add_trigSigma2`), nonnegativity, and orthogonality
   (`integral_sin_mul_cos_eq_zero`).
2. `L^p` membership of the trigonometric kernel factors (`memLp_trigKernelLeft`,
   `memLp_trigKernelRight`), the bounded linear operator `trigKernelCLM` on
   `Lp ℝ p (volume : Measure ℝ)` (`1 ≤ p ≤ ∞`), its almost-everywhere integral action
   (`coeFn_trigKernelCLM`), and linearity in its four coefficients (`trigKernelCLM_zero`,
   `trigKernelCLM_add`, `trigKernelCLM_smul`, `trigKernelCLM_sub`).

## Main declarations

- `Papers.«arxiv-2305.09851».trigSigma1`, `Papers.«arxiv-2305.09851».trigSigma2`,
  `Papers.«arxiv-2305.09851».trigSigma1_def`, `Papers.«arxiv-2305.09851».trigSigma2_def`,
  `Papers.«arxiv-2305.09851».trigSigma1_eq`, `Papers.«arxiv-2305.09851».trigSigma2_eq_sub`,
  `Papers.«arxiv-2305.09851».trigSigma2_eq`,
  `Papers.«arxiv-2305.09851».trigSigma1_add_trigSigma2`,
  `Papers.«arxiv-2305.09851».trigSigma1_nonneg`, `Papers.«arxiv-2305.09851».trigSigma2_nonneg`,
  `Papers.«arxiv-2305.09851».integral_sin_mul_cos_eq_zero`.
- `Papers.«arxiv-2305.09851».memLp_trigKernelLeft`,
  `Papers.«arxiv-2305.09851».memLp_trigKernelRight`, `Papers.«arxiv-2305.09851».trigKernelCLM`,
  `Papers.«arxiv-2305.09851».trigKernelCLM_def`, `Papers.«arxiv-2305.09851».coeFn_trigKernelCLM`,
  `Papers.«arxiv-2305.09851».trigKernelCLM_zero`, `Papers.«arxiv-2305.09851».trigKernelCLM_add`,
  `Papers.«arxiv-2305.09851».trigKernelCLM_smul`, `Papers.«arxiv-2305.09851».trigKernelCLM_sub`.

## Source correspondence

- `\eqref{ConstantSigma1Case2Omega}` (`main.tex:871-875`): `trigSigma1`, `trigSigma1_eq`.
- `\eqref{ConstantSigma2Case2Omega}` (`main.tex:876-881`): `trigSigma2`, `trigSigma2_eq_sub`,
  `trigSigma2_eq`, `trigSigma1_add_trigSigma2`.
- Proposition 2 (`main.tex:859-895`, `\eqref{OpAFourerSeq}`): `integral_sin_mul_cos_eq_zero`,
  `trigKernelCLM`, `coeFn_trigKernelCLM`.
-/

public section

namespace Papers.arxiv_2305_09851

open Filter MeasureTheory
open scoped ENNReal Topology

/-! ### Section 1: Interval trigonometric integrals and orthogonality -/

section TrigIntegrals

/-- Integral `∫ s in [α₁, β₁], sin(ω * s) ^ 2` with respect to Lebesgue measure on `ℝ`. -/
@[expose]
noncomputable def trigSigma1 (α₁ β₁ ω : ℝ) : ℝ :=
  ∫ s in Set.Icc α₁ β₁, (Real.sin (ω * s)) ^ 2

/-- Integral `∫ s in [α₁, β₁], cos(ω * s) ^ 2` with respect to Lebesgue measure on `ℝ`. -/
@[expose]
noncomputable def trigSigma2 (α₁ β₁ ω : ℝ) : ℝ :=
  ∫ s in Set.Icc α₁ β₁, (Real.cos (ω * s)) ^ 2

theorem trigSigma1_def (α₁ β₁ ω : ℝ) :
    trigSigma1 α₁ β₁ ω = ∫ s in Set.Icc α₁ β₁, (Real.sin (ω * s)) ^ 2 := rfl

theorem trigSigma2_def (α₁ β₁ ω : ℝ) :
    trigSigma2 α₁ β₁ ω = ∫ s in Set.Icc α₁ β₁, (Real.cos (ω * s)) ^ 2 := rfl

/-- Closed-form evaluation of `trigSigma1` on `[α₁, β₁]` for `α₁ ≤ β₁`. -/
theorem trigSigma1_eq {α₁ β₁ ω : ℝ} (h : α₁ ≤ β₁) :
    trigSigma1 α₁ β₁ ω =
      if ω = 0 then 0
      else (β₁ - α₁) / 2 -
        Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω) := by
  rw [trigSigma1_def, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  by_cases hω : ω = 0
  · subst hω
    simp
  · rw [ite_eq_right hω, intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x ^ 2) hω,
      smul_eq_mul, integral_sin_sq]
    have htrig : Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) =
        Real.sin (ω * β₁) * Real.cos (ω * β₁) - Real.sin (ω * α₁) * Real.cos (ω * α₁) := by
      rw [show ω * (α₁ + β₁) = ω * α₁ + ω * β₁ by ring,
        show ω * (β₁ - α₁) = ω * β₁ - ω * α₁ by ring,
        Real.cos_add, Real.sin_sub]
      have h1 := Real.sin_sq_add_cos_sq (ω * α₁)
      have h2 := Real.sin_sq_add_cos_sq (ω * β₁)
      linear_combination
        (Real.sin (ω * β₁) * Real.cos (ω * β₁)) * h1 -
          (Real.sin (ω * α₁) * Real.cos (ω * α₁)) * h2
    rw [htrig]
    field_simp [hω]
    ring

/-- Complementary relation `trigSigma2 α₁ β₁ ω = β₁ - α₁ - trigSigma1 α₁ β₁ ω` for `α₁ ≤ β₁`. -/
theorem trigSigma2_eq_sub {α₁ β₁ ω : ℝ} (h : α₁ ≤ β₁) :
    trigSigma2 α₁ β₁ ω = β₁ - α₁ - trigSigma1 α₁ β₁ ω := by
  rw [trigSigma2_def, trigSigma1_def]
  have hcos : (fun s ↦ Real.cos (ω * s) ^ 2) = fun s ↦ 1 - Real.sin (ω * s) ^ 2 :=
    funext fun s ↦ Real.cos_sq' (ω * s)
  have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc α₁ β₁) volume :=
    continuous_const.integrableOn_Icc
  have h2 : IntegrableOn (fun s ↦ Real.sin (ω * s) ^ 2) (Set.Icc α₁ β₁) volume :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).integrableOn_Icc
  rw [hcos, integral_sub h1 h2, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 h)]

/-- Closed-form evaluation of `trigSigma2` on `[α₁, β₁]` for `α₁ ≤ β₁`. -/
theorem trigSigma2_eq {α₁ β₁ ω : ℝ} (h : α₁ ≤ β₁) :
    trigSigma2 α₁ β₁ ω =
      if ω = 0 then β₁ - α₁
      else (β₁ - α₁) / 2 +
        Real.cos (ω * (α₁ + β₁)) * Real.sin (ω * (β₁ - α₁)) / (2 * ω) := by
  rw [trigSigma2_eq_sub h, trigSigma1_eq h]
  split_ifs <;> ring

/-- Pythagorean sum `trigSigma1 α₁ β₁ ω + trigSigma2 α₁ β₁ ω = β₁ - α₁` for `α₁ ≤ β₁`. -/
theorem trigSigma1_add_trigSigma2 {α₁ β₁ ω : ℝ} (h : α₁ ≤ β₁) :
    trigSigma1 α₁ β₁ ω + trigSigma2 α₁ β₁ ω = β₁ - α₁ := by
  rw [trigSigma2_eq_sub h]
  ring

/-- Nonnegativity of `trigSigma1`. -/
theorem trigSigma1_nonneg (α₁ β₁ ω : ℝ) : 0 ≤ trigSigma1 α₁ β₁ ω := by
  rw [trigSigma1_def]
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- Nonnegativity of `trigSigma2`. -/
theorem trigSigma2_nonneg (α₁ β₁ ω : ℝ) : 0 ≤ trigSigma2 α₁ β₁ ω := by
  rw [trigSigma2_def]
  exact setIntegral_nonneg measurableSet_Icc fun _ _ ↦ sq_nonneg _

/-- Orthogonality of `sin (ω * ·)` and `cos (ω * ·)` on `[α₁, β₁]` when `(ω / π) * (β₁ - α₁)` or
`(ω / π) * (β₁ + α₁)` is an integer. -/
theorem integral_sin_mul_cos_eq_zero {α₁ β₁ ω : ℝ} (h : α₁ ≤ β₁)
    (h_orth : (∃ k : ℤ, ω / Real.pi * (β₁ - α₁) = k) ∨
      (∃ k : ℤ, ω / Real.pi * (β₁ + α₁) = k)) :
    ∫ s in Set.Icc α₁ β₁, Real.sin (ω * s) * Real.cos (ω * s) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  by_cases hω : ω = 0
  · subst hω
    simp
  · rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.sin x * Real.cos x) hω,
      smul_eq_mul, integral_sin_mul_cos₁]
    have htrig : Real.sin (ω * β₁) ^ 2 - Real.sin (ω * α₁) ^ 2 =
        Real.sin (ω * (β₁ + α₁)) * Real.sin (ω * (β₁ - α₁)) := by
      rw [show ω * (β₁ + α₁) = ω * β₁ + ω * α₁ by ring,
        show ω * (β₁ - α₁) = ω * β₁ - ω * α₁ by ring,
        Real.sin_add, Real.sin_sub]
      have h1 := Real.sin_sq_add_cos_sq (ω * α₁)
      have h2 := Real.sin_sq_add_cos_sq (ω * β₁)
      linear_combination -(Real.sin (ω * β₁) ^ 2) * h1 + (Real.sin (ω * α₁) ^ 2) * h2
    rw [htrig]
    rcases h_orth with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk' : ω * (β₁ - α₁) = k * Real.pi := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi] at hk ⊢
        linarith
      rw [hk', Real.sin_int_mul_pi, mul_zero, zero_div, mul_zero]
    · have hk' : ω * (β₁ + α₁) = k * Real.pi := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi] at hk ⊢
        linarith
      rw [hk', Real.sin_int_mul_pi, zero_mul, zero_div, mul_zero]

end TrigIntegrals

/-! ### Section 2: Trigonometric separable-kernel operator -/

section TrigOperator

private theorem memLp_indicator_trig_left (p : ℝ≥0∞) (α β : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_bdd : ∀ t, |g t| ≤ 1) :
    MemLp (fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * g t) p volume := by
  have h1 : MemLp ((Set.Icc α β).indicator (fun _ ↦ (1 : ℝ))) p volume :=
    memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1
      (.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have hmeas : AEStronglyMeasurable
      (fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * g t) volume :=
    ((measurable_const.indicator measurableSet_Icc).mul hg.measurable).aestronglyMeasurable
  refine h1.mono' hmeas (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc α β
  · simpa [ht] using hg_bdd t
  · simp [ht]

private theorem memLp_const_mul_trig_right (q : ℝ≥0∞) (α₁ β₁ θ : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) (hg_bdd : ∀ s, |g s| ≤ 1) :
    MemLp (fun s ↦ θ * g s) q (volume.restrict (Set.Icc α₁ β₁)) := by
  have : Fact (volume (Set.Icc α₁ β₁) < ∞) :=
    ⟨by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (continuous_const.mul hg).aestronglyMeasurable |θ| (.of_forall fun s ↦ ?_)
  simpa [Real.norm_eq_abs, abs_mul] using mul_le_mul_of_nonneg_left (hg_bdd s) (abs_nonneg θ)

/-- Left-hand `L^p(ℝ)` membership for the four trigonometric kernel basis functions. -/
theorem memLp_trigKernelLeft (p : ℝ≥0∞) (α β ω : ℝ) (i : Fin 4) :
    MemLp
      (![fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.sin (ω * t),
         fun t ↦ (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t * Real.cos (ω * t)] i)
      p volume := by
  fin_cases i <;> first
    | exact memLp_indicator_trig_left p α β
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        (fun _ ↦ Real.abs_sin_le_one _)
    | exact memLp_indicator_trig_left p α β
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        (fun _ ↦ Real.abs_cos_le_one _)

/-- Right-hand `L^q([α₁, β₁])` membership for the four trigonometric coefficient functions. -/
theorem memLp_trigKernelRight (p : ℝ≥0∞) (α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ) (i : Fin 4) :
    MemLp
      (![fun s ↦ θ₁ * Real.cos (ω * s), fun s ↦ θ₂ * Real.cos (ω * s),
         fun s ↦ θ₃ * Real.sin (ω * s), fun s ↦ θ₄ * Real.sin (ω * s)] i)
      p.conjExponent (volume.restrict (Set.Icc α₁ β₁)) := by
  fin_cases i <;> first
    | exact memLp_const_mul_trig_right p.conjExponent α₁ β₁ _
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        (fun _ ↦ Real.abs_cos_le_one _)
    | exact memLp_const_mul_trig_right p.conjExponent α₁ β₁ _
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        (fun _ ↦ Real.abs_sin_le_one _)

/-- Bounded trigonometric separable-kernel integral operator on `Lp ℝ p (volume : Measure ℝ)`
(`1 ≤ p ≤ ∞`) with kernel `I_{[α, β]}(t) * (θ₁ sin(ωt) cos(ωs) + θ₂ cos(ωt) cos(ωs) +
θ₃ sin(ωt) sin(ωs) + θ₄ cos(ωt) sin(ωs))` integrated over `[α₁, β₁]`. -/
@[expose]
noncomputable def trigKernelCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω : ℝ)
    (θ₁ θ₂ θ₃ θ₄ : ℝ) : Lp ℝ p (volume : Measure ℝ) →L[ℝ] Lp ℝ p (volume : Measure ℝ) :=
  separableKernelCLM measurableSet_Icc
    (memLp_trigKernelLeft p α β ω)
    (memLp_trigKernelRight p α₁ β₁ ω θ₁ θ₂ θ₃ θ₄)

theorem trigKernelCLM_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ =
      separableKernelCLM measurableSet_Icc
        (memLp_trigKernelLeft p α β ω)
        (memLp_trigKernelRight p α₁ β₁ ω θ₁ θ₂ θ₃ θ₄) := rfl

/-- `trigKernelCLM` acts almost everywhere by integration against the trigonometric kernel over
`[α₁, β₁]`. -/
theorem coeFn_trigKernelCLM {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ : ℝ}
    (x : Lp ℝ p (volume : Measure ℝ)) :
    trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ x =ᵐ[volume] fun t ↦
      ∫ s in Set.Icc α₁ β₁, (Set.Icc α β).indicator (fun _ ↦ (1 : ℝ)) t *
        (θ₁ * Real.sin (ω * t) * Real.cos (ω * s) +
         θ₂ * Real.cos (ω * t) * Real.cos (ω * s) +
         θ₃ * Real.sin (ω * t) * Real.sin (ω * s) +
         θ₄ * Real.cos (ω * t) * Real.sin (ω * s)) * x s := by
  rw [trigKernelCLM_def]
  filter_upwards [coeFn_separableKernelCLM measurableSet_Icc
    (memLp_trigKernelLeft p α β ω) (memLp_trigKernelRight p α₁ β₁ ω θ₁ θ₂ θ₃ θ₄) x] with t ht
  rw [ht]
  congr 1
  ext s
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

@[simp]
theorem trigKernelCLM_zero {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ} :
    trigKernelCLM p α β α₁ β₁ ω 0 0 0 0 = 0 := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [zero_apply, trigKernelCLM_def, separableKernelCLM_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hc0 : ∀ s,
      (![fun s ↦ (0 : ℝ) * Real.cos (ω * s), fun s ↦ (0 : ℝ) * Real.cos (ω * s),
         fun s ↦ (0 : ℝ) * Real.sin (ω * s), fun s ↦ (0 : ℝ) * Real.sin (ω * s)] i) s = 0 := by
    intro s
    fin_cases i <;> simp
  rw [integralPairing_congr_ae (ae_of_all _ hc0) .rfl, integralPairing_zero_left, zero_smul]

/-- Additivity of `trigKernelCLM` in its four kernel coefficients. -/
theorem trigKernelCLM_add {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) (a₄ + b₄) =
      trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ + trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [add_apply, trigKernelCLM_def, trigKernelCLM_def, trigKernelCLM_def,
    separableKernelCLM_apply, separableKernelCLM_apply, separableKernelCLM_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← add_smul]
  congr 1
  have h1 := integrableOn_mul_of_memLp
    (memLp_trigKernelRight p α₁ β₁ ω a₁ a₂ a₃ a₄ i) (Lp.memLp x)
  have h2 := integrableOn_mul_of_memLp
    (memLp_trigKernelRight p α₁ β₁ ω b₁ b₂ b₃ b₄ i) (Lp.memLp x)
  rw [← integralPairing_add_left h1 h2]
  refine integralPairing_congr_ae (.of_forall fun s ↦ ?_) .rfl
  fin_cases i <;> simp [add_mul]

/-- Scalar homogeneity of `trigKernelCLM` in its four kernel coefficients. -/
theorem trigKernelCLM_smul {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (r θ₁ θ₂ θ₃ θ₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω (r * θ₁) (r * θ₂) (r * θ₃) (r * θ₄) =
      r • trigKernelCLM p α β α₁ β₁ ω θ₁ θ₂ θ₃ θ₄ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [smul_apply, trigKernelCLM_def, trigKernelCLM_def,
    separableKernelCLM_apply, separableKernelCLM_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, ← integralPairing_smul_left]
  congr 1
  refine integralPairing_congr_ae (.of_forall fun s ↦ ?_) .rfl
  fin_cases i <;> simp [mul_assoc]

/-- Subtraction linearity of `trigKernelCLM` in its four kernel coefficients. -/
theorem trigKernelCLM_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] {α β α₁ β₁ ω : ℝ}
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ) :
    trigKernelCLM p α β α₁ β₁ ω (a₁ - b₁) (a₂ - b₂) (a₃ - b₃) (a₄ - b₄) =
      trigKernelCLM p α β α₁ β₁ ω a₁ a₂ a₃ a₄ - trigKernelCLM p α β α₁ β₁ ω b₁ b₂ b₃ b₄ := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, trigKernelCLM_add,
    sub_eq_add_neg]
  congr 1
  simpa only [neg_one_mul, neg_one_smul] using trigKernelCLM_smul (p := p) (-1) b₁ b₂ b₃ b₄

end TrigOperator

end Papers.arxiv_2305_09851
