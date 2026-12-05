module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.Duality

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Basic.Real.Sign

/-!
# Main Theorems: Theorem 1 and Theorem 2 of `arXiv:2301.02017`

This module proves the two main theorems of Section 2 of `arXiv:2301.02017`:

* `theorem2_ineq` (`\eqref{Theorem2Ineq1}`) and `theorem2_ineq_sharp` (`\eqref{Theorem2IneqCase1}`):
  for `f ∈ C^ψ_β L₁` with `(ψ, β)`-derivative `φ` and `1 ≤ n`,
  `‖f - S_{n-1}(f)‖_C ≤ ((1/π) ∑_{k=n}^∞ ψ(k) + (Θ₁/n) ∑_{k=1}^∞ k ψ(k+n)) E_n(φ)_{L₁}`
  (`-1 ≤ Θ₁ ≤ 0`), and hence `‖f - S_{n-1}(f)‖_C ≤ (1/π) (∑_{k=n}^∞ ψ(k)) E_n(φ)_{L₁}`.
* `theorem2_eq` (`\eqref{Theorem2Eq}`): under the sharp tail condition
  `0 < ψ n → ∃ k, n < k ∧ 0 < ψ k`, for every `f ∈ C^ψ_β L₁` there exists `ℱ ∈ C^ψ_β L₁` with
  `E_n(ℱ^ψ_β)_{L₁} = E_n(f^ψ_β)_{L₁}` attaining
  `‖ℱ - S_{n-1}(ℱ)‖_C = ((1/π) ∑_{k=n}^∞ ψ(k) + (ξ/n) ∑_{k=1}^∞ k ψ(k+n)) E_n(f^ψ_β)_{L₁}`
  with `-2 ≤ ξ ≤ 0`.
* `theorem2`: combined statement of `theorem2_ineq` and `theorem2_eq`.
* `theorem1` (`\eqref{Theorem1Asymp}`): exact formula for the Kolmogorov–Nikolskii constant
  `ℰ_n(C^ψ_{β, 1})_C = (1/π) ∑_{k=n}^∞ ψ(k) + (Θ₂/n) ∑_{k=1}^∞ k ψ(k+n)` (`-1 ≤ Θ₂ ≤ 0`).

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, Section 2,
  , , ,
  , , ).

## Formalization Notes

See `README.md#formalization-notes` and `Errata.lean` for `\eqref{Theorem2Eq}` when
`ψ n > 0` and `∀ k > n, ψ k = 0`; `theorem2_eq` includes the sharp condition
`0 < ψ n → ∃ k : ℕ, n < k ∧ 0 < ψ k`.
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal Finset Real

public section

local instance instFactTwoPiPosMainTheorems : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### 1. Theorem 2 Upper Bounds (`\eqref{Theorem2IneqCase1}` and `\eqref{Theorem2Ineq1}`) -/

/-- Sharper Lebesgue-type upper bound `\eqref{Theorem2IneqCase1}`:
`‖f - fourierPartialSum (n - 1) f‖ ≤
  ((1/π) ∑' k, ψ(k+n) + (Θ₁/n) ∑' k, k * ψ(k+n)) * bestL1TrigError n φ` with `-1 ≤ Θ₁ ≤ 0`. -/
theorem theorem2_ineq_sharp {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ∃ Θ₁ : ℝ, (-1 ≤ Θ₁ ∧ Θ₁ ≤ 0) ∧
      ‖f - fourierPartialSum (n - 1) f‖ ≤
        ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
          (Θ₁ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) * bestL1TrigError n φ := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  have hbound := norm_sub_fourierPartialSum_le_kernelI1_mul_bestL1TrigError habs β hn hfφ
  obtain ⟨Θ₁, hΘ₁, hI1⟩ := (lemma_norm hnonneg hsum hn β).1
  refine ⟨Θ₁, hΘ₁, hbound.trans_eq ?_⟩
  rw [hI1]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

/-- Lebesgue-type upper bound `\eqref{Theorem2Ineq1}` (first part of Theorem `\ref{theorem2}`):
`‖f - fourierPartialSum (n - 1) f‖ ≤ (1 / π) * (∑' k, ψ (k + n)) * bestL1TrigError n φ`. -/
theorem theorem2_ineq {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ‖f - fourierPartialSum (n - 1) f‖ ≤
      (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) * bestL1TrigError n φ := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  have hbound := norm_sub_fourierPartialSum_le_kernelI1_mul_bestL1TrigError habs β hn hfφ
  have hI1 := kernelI1_le_tsum hnonneg hψ hn β
  have hE : 0 ≤ bestL1TrigError n φ := bestL1TrigError_nonneg n φ
  calc ‖f - fourierPartialSum (n - 1) f‖
      ≤ (1 / Real.pi) * kernelI1 ψ β n * bestL1TrigError n φ := hbound
    _ ≤ (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) * bestL1TrigError n φ := by
        gcongr

/-! ### 2. Sign-Cosine Orthogonality and Extremal Function for Theorem 2 -/

private noncomputable def cosPhaseCircle (n : ℕ) (β : ℝ) : C(AddCircle (2 * Real.pi), ℝ) where
  toFun x := (Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
    fourier (T := 2 * Real.pi) (n : ℤ) x).re
  continuous_toFun := Complex.continuous_re.comp
    (continuous_const.mul (fourier (T := 2 * Real.pi) (n : ℤ)).continuous)

private lemma cosPhaseCircle_coe (n : ℕ) (β t : ℝ) :
    cosPhaseCircle n β (t : AddCircle (2 * Real.pi)) =
      Real.cos ((n : ℝ) * t + β * Real.pi / 2) := by
  change (Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
    fourier (T := 2 * Real.pi) (n : ℤ) (t : AddCircle (2 * Real.pi))).re = _
  rw [fourier_coe_apply, ← Complex.exp_add]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have harg : (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
      2 * (Real.pi : ℂ) * Complex.I * ((n : ℤ) : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
      ((((n : ℝ) * t + β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    field_simp [hpi]
    ring
  rw [harg, Complex.exp_ofReal_mul_I_re]

private lemma fourier_add_arg_main {T : ℝ} (j : ℤ) (x y : AddCircle T) :
    fourier (T := T) j (x + y) = fourier (T := T) j x * fourier (T := T) j y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma cosPhaseCircle_add_halfPeriod {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    (x : AddCircle (2 * Real.pi)) :
    cosPhaseCircle n β (x + ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))) =
      -cosPhaseCircle n β x := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, cosPhaseCircle_coe, cosPhaseCircle_coe]
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have harg : (n : ℝ) * (t + Real.pi / (n : ℝ)) + β * Real.pi / 2 =
      ((n : ℝ) * t + β * Real.pi / 2) + Real.pi := by
    field_simp [hn_ne]
    ring
  rw [harg, Real.cos_add_pi]

private lemma measurable_real_sign : Measurable Real.sign := by
  have hdef : Real.sign = fun r : ℝ ↦ if r < 0 then -1 else if 0 < r then 1 else 0 := rfl
  rw [hdef]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

private lemma ae_cosPhaseCircle_ne_zero {n : ℕ} (hn : 1 ≤ n) (β : ℝ) :
    ∀ᵐ x : AddCircle (2 * Real.pi), cosPhaseCircle n β x ≠ 0 := by
  let Z : Set (AddCircle (2 * Real.pi)) := {x | cosPhaseCircle n β x = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_singleton.preimage (cosPhaseCircle n β).continuous).measurableSet
  have hZ_vol : volume Z = 0 := by
    rw [AddCircle.add_projection_respects_measure (2 * Real.pi) 0 hZ_meas, zero_add]
    have hpre_sub : QuotientAddGroup.mk ⁻¹' Z ∩ Set.Ioc 0 (2 * Real.pi) ⊆
        (fun k : ℤ ↦ ((2 * (k : ℝ) + 1) * Real.pi / 2 - β * Real.pi / 2) / (n : ℝ)) ''
          (Finset.Icc (⌊(β - 1) / 2⌋ - 1) (⌈(4 * (n : ℝ) + β - 1) / 2⌉ + 1) : Set ℤ) := by
      intro t ⟨htZ, ht0, ht2⟩
      have hcos0 : Real.cos ((n : ℝ) * t + β * Real.pi / 2) = 0 := by
        simpa [Z, cosPhaseCircle_coe] using htZ
      obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have ht_eq : t = ((2 * (k : ℝ) + 1) * Real.pi / 2 - β * Real.pi / 2) / (n : ℝ) := by
        field_simp [hn_pos.ne']
        linarith
      have hlo : (⌊(β - 1) / 2⌋ - 1 : ℤ) ≤ k := by
        have hk1 : (β - 1) / 2 < (k : ℝ) := by
          have h1 : 0 < (n : ℝ) * t := mul_pos hn_pos ht0
          nlinarith [Real.pi_pos]
        have h2 : (⌊(β - 1) / 2⌋ : ℝ) ≤ (β - 1) / 2 := Int.floor_le _
        have h3 : ((⌊(β - 1) / 2⌋ - 1 : ℤ) : ℝ) < (k : ℝ) := by
          push_cast; linarith
        exact (Int.cast_lt.mp h3).le
      have hhi : k ≤ ⌈(4 * (n : ℝ) + β - 1) / 2⌉ + 1 := by
        have hk2 : (k : ℝ) ≤ (4 * (n : ℝ) + β - 1) / 2 := by
          have h1 : (n : ℝ) * t ≤ (n : ℝ) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_left ht2 hn_pos.le
          nlinarith [Real.pi_pos]
        have h2 : (4 * (n : ℝ) + β - 1) / 2 ≤ (⌈(4 * (n : ℝ) + β - 1) / 2⌉ : ℝ) := Int.le_ceil _
        have h3 : (k : ℝ) < ((⌈(4 * (n : ℝ) + β - 1) / 2⌉ + 1 : ℤ) : ℝ) := by
          push_cast; linarith
        exact (Int.cast_lt.mp h3).le
      refine ⟨k, ?_, ht_eq.symm⟩
      simp only [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨hlo, hhi⟩
    have hfin : (QuotientAddGroup.mk ⁻¹' Z ∩ Set.Ioc 0 (2 * Real.pi)).Finite :=
      ((Finset.finite_toSet _).image _).subset hpre_sub
    exact measure_mono_null hpre_sub (((Finset.finite_toSet _).image _).measure_zero volume)
  exact ae_iff.mpr (by simpa [Z] using hZ_vol)

private lemma integral_trigPoly_mul_signCos_eq_zero {n : ℕ} (hn : 1 ≤ n) (β : ℝ)
    {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1)) :
    (∫ t : AddCircle (2 * Real.pi), P t * Real.sign (cosPhaseCircle n β t)) = 0 := by
  let sgn : AddCircle (2 * Real.pi) → ℝ := fun t ↦ Real.sign (cosPhaseCircle n β t)
  have hsgn_meas : Measurable sgn :=
    measurable_real_sign.comp (cosPhaseCircle n β).continuous.measurable
  have hsgn_abs : ∀ t : AddCircle (2 * Real.pi), ‖sgn t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs]
    rcases Real.sign_apply_eq (cosPhaseCircle n β t) with h | h | h <;> simp [sgn, h]
  let step : AddCircle (2 * Real.pi) := ((Real.pi / (n : ℝ) : ℝ) : AddCircle (2 * Real.pi))
  have hsgn_anti : ∀ t : AddCircle (2 * Real.pi), sgn (t + step) = -sgn t := fun t ↦ by
    dsimp only [sgn]
    rw [cosPhaseCircle_add_halfPeriod hn, Real.sign_neg]
  have hsgn_per : ∀ t : AddCircle (2 * Real.pi), sgn (t + (step + step)) = sgn t := fun t ↦ by
    rw [← add_assoc, hsgn_anti, hsgn_anti, neg_neg]
  have hmode0 : (∫ t : AddCircle (2 * Real.pi), (fourier (T := 2 * Real.pi) (0 : ℤ) t) *
      (sgn t : ℂ)) = 0 := by
    have hstep := integral_add_right_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      (fun t : AddCircle (2 * Real.pi) ↦ (sgn t : ℂ)) step
    have hneg_eq : (∫ t : AddCircle (2 * Real.pi), (sgn (t + step) : ℂ)) =
        -∫ t : AddCircle (2 * Real.pi), (sgn t : ℂ) := by
      rw [← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp [hsgn_anti t]
    have hzero : ∫ t : AddCircle (2 * Real.pi), (sgn t : ℂ) = 0 := by
      rw [hstep] at hneg_eq
      have h2 : (2 : ℂ) * ∫ t : AddCircle (2 * Real.pi), (sgn t : ℂ) = 0 := by
        rw [two_mul]
        nth_rw 2 [hneg_eq]
        exact add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simpa [fourier_zero] using hzero
  have hmodek {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
      (∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) = 0 := by
    let step2 : AddCircle (2 * Real.pi) := step + step
    have hsgn_per2 : ∀ t : AddCircle (2 * Real.pi), sgn (t + step2) = sgn t := hsgn_per
    have hstep2 := integral_add_right_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
      (fun t : AddCircle (2 * Real.pi) ↦
        fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) step2
    have hfac : (∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (k : ℤ) (t + step2) * (sgn (t + step2) : ℂ)) =
        fourier (T := 2 * Real.pi) (k : ℤ) step2 *
          ∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [fourier_add_arg_main (k : ℤ) t step2, hsgn_per2 t]
      ring
    have hne1 : fourier (T := 2 * Real.pi) (k : ℤ) step2 ≠ 1 := by
      have hstep2_coe : step2 = (((2 * Real.pi / (n : ℝ)) : ℝ) : AddCircle (2 * Real.pi)) := by
        dsimp only [step2, step]
        rw [← AddCircle.coe_add]
        congr 1
        ring
      rw [hstep2_coe, fourier_coe_apply]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) *
          (((2 * Real.pi / (n : ℝ)) : ℝ) : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        push_cast
        field_simp [hpi, hn_ne]
      rw [harg]
      intro heq
      rw [Complex.exp_eq_one_iff] at heq
      rcases heq with ⟨m, hm⟩
      have h2pii : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero hpi Complex.I_ne_zero
      have hfrac : (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) = (m : ℂ) := by
        have hm' : (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) =
            (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := by
          calc (2 * (Real.pi : ℂ) * Complex.I) * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ)
              = 2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) / (n : ℝ) : ℝ) : ℂ) := by ring
            _ = (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hm
            _ = (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) := mul_comm _ _
        exact mul_left_cancel₀ h2pii hm'
      have hreal : (k : ℝ) / (n : ℝ) = (m : ℝ) := Complex.ofReal_injective hfrac
      have h0lt : (0 : ℝ) < (k : ℝ) / (n : ℝ) :=
        div_pos (by exact_mod_cast hk1) (by exact_mod_cast hn)
      have hlt1 : (k : ℝ) / (n : ℝ) < 1 :=
        (div_lt_one (by exact_mod_cast hn)).mpr (by exact_mod_cast hkn)
      have hm_gt0 : (0 : ℤ) < m := Int.cast_pos.mp (hreal ▸ h0lt)
      have hm_lt1 : m < (1 : ℤ) := Int.cast_lt.mp (by simpa using hreal ▸ hlt1)
      omega
    have hdiff : (fourier (T := 2 * Real.pi) (k : ℤ) step2 - 1) *
        ∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ) = 0 := by
      calc (fourier (T := 2 * Real.pi) (k : ℤ) step2 - 1) *
            ∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)
          = fourier (T := 2 * Real.pi) (k : ℤ) step2 *
              (∫ t : AddCircle (2 * Real.pi),
                fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) -
              ∫ t : AddCircle (2 * Real.pi),
                fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ) := by ring
        _ = (∫ t : AddCircle (2 * Real.pi),
              fourier (T := 2 * Real.pi) (k : ℤ) (t + step2) * (sgn (t + step2) : ℂ)) -
              ∫ t : AddCircle (2 * Real.pi),
                fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ) := by rw [hfac]
        _ = 0 := sub_eq_zero.mpr hstep2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hne1)
  have hint_c (k : ℕ) : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) := by
    refine Integrable.of_bound ?_ (1 : ℝ) (Filter.Eventually.of_forall fun t ↦ ?_)
    · exact ((fourier (T := 2 * Real.pi) (k : ℤ)).continuous.measurable.mul
        (Complex.continuous_ofReal.measurable.comp hsgn_meas)).aestronglyMeasurable
    · rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
      exact hsgn_abs t
  rw [AddCircle.realTrigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
    rcases hQ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hk' : k ≤ n - 1 := hk
      have hkn : k < n := by omega
      have hz : (∫ t : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; exact hmode0
        · exact hmodek (Nat.pos_of_ne_zero hk0) hkn
      have hre := congrArg Complex.reCLM hz
      rw [← Complex.reCLM.integral_comp_comm (hint_c k), map_zero] at hre
      convert hre using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change AddCircle.realFourierCos (2 * Real.pi) k t * sgn t =
        (fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)).re
      rw [AddCircle.realFourierCos_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    · have hk' : k ≤ n - 1 := hk
      have hkn : k < n := by omega
      have hz : (∫ t : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)) = 0 := by
        by_cases hk0 : k = 0
        · subst hk0; exact hmode0
        · exact hmodek (Nat.pos_of_ne_zero hk0) hkn
      have him := congrArg Complex.imCLM hz
      rw [← Complex.imCLM.integral_comp_comm (hint_c k), map_zero] at him
      convert him using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change AddCircle.realFourierSin (2 * Real.pi) k t * sgn t =
        (fourier (T := 2 * Real.pi) (k : ℤ) t * (sgn t : ℂ)).im
      rw [AddCircle.realFourierSin_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
  | zero => simp
  | add P₁ P₂ _ _ ih₁ ih₂ =>
    have hint (Q : C(AddCircle (2 * Real.pi), ℝ)) :
        Integrable (fun t : AddCircle (2 * Real.pi) ↦ Q t * sgn t) := by
      refine Integrable.of_bound ?_ ‖Q‖ (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (Q.continuous.measurable.mul hsgn_meas).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul]
        calc |Q t| * |sgn t|
            ≤ ‖Q‖ * 1 := mul_le_mul ((Real.norm_eq_abs _).symm.trans_le (Q.norm_coe_le_norm t))
                (Real.norm_eq_abs _ ▸ hsgn_abs t) (abs_nonneg _) (norm_nonneg Q)
          _ = ‖Q‖ := mul_one _
    simp_rw [ContinuousMap.add_apply, add_mul]
    rw [integral_add (hint P₁) (hint P₂), ih₁, ih₂, add_zero]
  | smul c Q _ ih =>
    simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ih, mul_zero]

private lemma tsum_nat_mul_shift_pos_of_tail {ψ : ℕ → ℝ}
    (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k) (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k)
    {n : ℕ} (hn : 1 ≤ n) (htail : 0 < ψ n → ∃ k : ℕ, n < k ∧ 0 < ψ k)
    (hA_pos : 0 < ∑' k : ℕ, ψ (k + n)) :
    0 < ∑' k : ℕ, (k : ℝ) * ψ (k + n) := by
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  have hmul : Summable fun k : ℕ ↦ (k : ℝ) * ψ (k + n) :=
    summable_mul_shift_of_nat_mul_summable hnonneg hsum n
  have hex : ∃ j : ℕ, 1 ≤ j ∧ 0 < ψ (j + n) := by
    by_cases hψn : 0 < ψ n
    · obtain ⟨k, hnk, hpk⟩ := htail hψn
      refine ⟨k - n, by omega, ?_⟩
      simpa [Nat.sub_add_cancel hnk.le] using hpk
    · have hψn0 : ψ n = 0 := le_antisymm (not_lt.mp hψn) (hnonneg n hn)
      rw [tsum_psi_add_one hψ n, hψn0, zero_add] at hA_pos
      by_contra hall
      push Not at hall
      have hzero : (fun k : ℕ ↦ ψ (k + (n + 1))) = fun _ : ℕ ↦ 0 := by
        ext k
        refine le_antisymm ?_ (hnonneg (k + (n + 1)) (by omega))
        have hle := hall (k + 1) (by omega)
        have heq : k + 1 + n = k + (n + 1) := by omega
        rwa [heq] at hle
      rw [hzero, tsum_zero] at hA_pos
      exact lt_irrefl 0 hA_pos
  obtain ⟨j, hj1, hj_pos⟩ := hex
  have hj_term_pos : 0 < (j : ℝ) * ψ (j + n) :=
    mul_pos (by exact_mod_cast hj1) hj_pos
  have hle : (j : ℝ) * ψ (j + n) ≤ ∑' k : ℕ, (k : ℝ) * ψ (k + n) :=
    hmul.le_tsum j fun k _ ↦ by
      by_cases hk0 : k = 0
      · simp [hk0]
      · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg (k + n) (by omega))
  exact lt_of_lt_of_le hj_term_pos hle

private lemma kernelI1_pos_of_sum_pos {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    {n : ℕ} (hn : 1 ≤ n) (β : ℝ) {j : ℕ} (hj : n ≤ j) (hψj : 0 < ψ j) :
    0 < kernelI1 ψ β n := by
  have hcont := continuous_psiBetaTailKernel habs β n
  by_contra hnot
  have hI0 : kernelI1 ψ β n = 0 := le_antisymm (not_lt.mp hnot) (kernelI1_nonneg ψ β n)
  rw [kernelI1_eq_norm hcont, norm_eq_zero] at hI0
  have hker0 : (fun t : AddCircle (2 * Real.pi) ↦ (psiBetaTailKernel ψ β n t : ℂ)) =
      fun _ ↦ 0 := by
    ext t
    have ht := congrFun (congrArg DFunLike.coe hI0) t
    simp at ht
    simp [ht]
  have hfc := fourierCoeff_psiBetaTailKernel habs β hn (j : ℤ)
  have hfc0 : fourierCoeff (T := 2 * Real.pi)
      (fun _ : AddCircle (2 * Real.pi) ↦ (0 : ℂ)) (j : ℤ) = 0 := by
    simp [fourierCoeff]
  rw [hker0, hfc0] at hfc
  have hjpos : (0 : ℤ) < (j : ℤ) := by exact_mod_cast (lt_of_lt_of_le hn hj)
  have hjne : (j : ℤ) ≠ 0 := by omega
  have hnj : n ≤ (j : ℤ).natAbs := by simpa using hj
  simp only [hnj, hjne, hjpos, ↓reduceIte] at hfc
  have hmul := congrArg Complex.normSq hfc.symm
  simp only [Complex.normSq_zero, Complex.normSq_mul, Complex.normSq_ofReal] at hmul
  have hexp_ne : Complex.normSq (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)) ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
    simp
  have hdiv : (ψ (j : ℤ).natAbs / 2) * (ψ (j : ℤ).natAbs / 2) = 0 :=
    (mul_eq_zero.mp hmul).resolve_right hexp_ne
  have hhalf : ψ j / 2 = 0 := by
    simpa [Int.natAbs_natCast] using mul_self_eq_zero.mp hdiv
  linarith

private lemma zpow_neg_one_eq_or (m : ℤ) : (-1 : ℝ) ^ m = 1 ∨ (-1 : ℝ) ^ m = -1 := by
  rcases Int.even_or_odd m with hm | hm
  · exact Or.inl hm.neg_one_zpow
  · exact Or.inr hm.neg_one_zpow

private lemma neg_tailKernel_norm_eq {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ‖(⟨psiBetaTailKernel ψ (-β) n, continuous_psiBetaTailKernel habs (-β) n⟩ :
        C(AddCircle (2 * Real.pi), ℝ))‖ = kernelI1 ψ β n := by
  let Kneg : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨psiBetaTailKernel ψ (-β) n, continuous_psiBetaTailKernel habs (-β) n⟩
  change ‖Kneg‖ = kernelI1 ψ β n
  rw [ContinuousMap.norm_eq_iSup_norm, kernelI1_def]
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun t ↦ ?_
    rw [Real.norm_eq_abs]
    change |psiBetaTailKernel ψ (-β) n t| ≤ _
    rw [psiBetaTailKernel_neg_beta ψ β hn t]
    exact le_ciSup (by
      let Kpos : C(AddCircle (2 * Real.pi), ℝ) :=
        ⟨psiBetaTailKernel ψ β n, continuous_psiBetaTailKernel habs β n⟩
      refine ⟨‖Kpos‖, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact (Real.norm_eq_abs _).symm.trans_le (Kpos.norm_coe_le_norm u)) (-t)
  · refine ciSup_le fun t ↦ ?_
    have ht : psiBetaTailKernel ψ β n t = Kneg (-t) := by
      change psiBetaTailKernel ψ β n t = psiBetaTailKernel ψ (-β) n (-t)
      rw [psiBetaTailKernel_neg_beta ψ β hn (-t), neg_neg]
    rw [ht, ← Real.norm_eq_abs]
    exact le_ciSup (by
      refine ⟨‖Kneg‖, ?_⟩
      rintro _ ⟨u, rfl⟩
      exact Kneg.norm_coe_le_norm u) (-t)

private lemma exists_max_subinterval_tailKernel {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (_hM_pos : 0 < kernelI1 ψ β n) {ε : ℝ} (hε_pos : 0 < ε) (hε_M_lt : ε < kernelI1 ψ β n) :
    ∃ t_lo ξ δ σL σS : ℝ,
      t_lo < ξ ∧ 0 < δ ∧ ξ + δ < t_lo + Real.pi / (n : ℝ) ∧
      (σL = 1 ∨ σL = -1) ∧
      (∀ t ∈ Set.Icc ξ (ξ + δ),
        kernelI1 ψ β n - ε < σL * psiBetaTailKernel ψ (-β) n (t : AddCircle (2 * Real.pi))) ∧
      (σS = 1 ∨ σS = -1) ∧
      (∀ t ∈ Set.Ioc ξ (ξ + δ),
        Real.sign (cosPhaseCircle n β (t : AddCircle (2 * Real.pi))) = σS) := by
  let M : ℝ := kernelI1 ψ β n
  let Kneg : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨psiBetaTailKernel ψ (-β) n, continuous_psiBetaTailKernel habs (-β) n⟩
  have hKneg_norm : ‖Kneg‖ = M := neg_tailKernel_norm_eq habs β hn
  obtain ⟨tStar, -, htStar_max⟩ :=
    isCompact_univ.exists_isMaxOn Set.univ_nonempty (Kneg.continuous.abs).continuousOn
  have htStar_abs : |Kneg tStar| = M := by
    rw [← hKneg_norm]
    refine le_antisymm ((Real.norm_eq_abs _).symm.trans_le (Kneg.norm_coe_le_norm tStar)) ?_
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine ciSup_le fun t ↦ ?_
    rw [Real.norm_eq_abs]
    exact htStar_max (Set.mem_univ t)
  obtain ⟨sStar, hsStar⟩ := QuotientAddGroup.mk_surjective tStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let m : ℤ := ⌊((n : ℝ) * sStar + β * Real.pi / 2 - Real.pi / 2) / Real.pi⌋
  let t_lo : ℝ := ((m : ℝ) * Real.pi + Real.pi / 2 - β * Real.pi / 2) / (n : ℝ)
  let t_hi : ℝ := (((m + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 - β * Real.pi / 2) / (n : ℝ)
  have ht_lo_le : t_lo ≤ sStar := by
    have hfl := Int.floor_le (((n : ℝ) * sStar + β * Real.pi / 2 - Real.pi / 2) / Real.pi)
    have hmul : ((m : ℝ)) * Real.pi ≤ (n : ℝ) * sStar + β * Real.pi / 2 - Real.pi / 2 :=
      (le_div_iff₀ Real.pi_pos).mp hfl
    dsimp only [t_lo]
    rw [div_le_iff₀ hn_pos]
    linarith
  have hsStar_lt_hi : sStar < t_hi := by
    have hlt :=
      Int.lt_floor_add_one (((n : ℝ) * sStar + β * Real.pi / 2 - Real.pi / 2) / Real.pi)
    have hmul :
        (n : ℝ) * sStar + β * Real.pi / 2 - Real.pi / 2 < ((m + 1 : ℤ) : ℝ) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp hlt
      push_cast at this ⊢
      linarith
    dsimp only [t_hi]
    rw [lt_div_iff₀ hn_pos]
    linarith
  have ht_span : t_hi = t_lo + Real.pi / (n : ℝ) := by
    dsimp only [t_hi, t_lo]
    push_cast
    field_simp [hn_pos.ne']
    ring
  have hcont_real : ContinuousAt (fun t : ℝ ↦ Kneg (t : AddCircle (2 * Real.pi))) sStar :=
    (Kneg.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_real ε hε_pos
  let δ : ℝ := min ((t_hi - sStar) / 4) (δ₀ / 4)
  have hgap_pos : 0 < t_hi - sStar := sub_pos.mpr hsStar_lt_hi
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  let ξ : ℝ := sStar + δ
  have hξ_gt_lo : t_lo < ξ := by dsimp only [ξ]; linarith
  have hξ_hi_lt : ξ + δ < t_hi := by
    have h1 : δ ≤ (t_hi - sStar) / 4 := min_le_left _ _
    dsimp only [ξ]
    linarith
  have hKneg_near : ∀ t ∈ Set.Icc ξ (ξ + δ), M - ε < |Kneg (t : AddCircle (2 * Real.pi))| := by
    intro t ⟨ht1, ht2⟩
    have hdist : dist t sStar < δ₀ := by
      rw [Real.dist_eq]
      have h1 : 0 ≤ t - sStar := by dsimp only [ξ] at ht1; linarith
      have h2 : δ ≤ δ₀ / 4 := min_le_right _ _
      rw [abs_of_nonneg h1]
      dsimp only [ξ] at ht2
      linarith
    have hdiff := Real.dist_eq (Kneg (t : AddCircle (2 * Real.pi)))
      (Kneg (sStar : AddCircle (2 * Real.pi))) ▸ hδ₀ hdist
    have hsEq : (sStar : AddCircle (2 * Real.pi)) = tStar := hsStar
    rw [hsEq] at hdiff
    have habs_tri : |Kneg tStar| - |Kneg (t : AddCircle (2 * Real.pi))| ≤
        |Kneg (t : AddCircle (2 * Real.pi)) - Kneg tStar| := by
      have := abs_sub_abs_le_abs_sub (Kneg tStar) (Kneg (t : AddCircle (2 * Real.pi)))
      rwa [abs_sub_comm] at this
    linarith [abs_lt.mp hdiff]
  have hKneg_sign_const :
      ∃ σL : ℝ, (σL = 1 ∨ σL = -1) ∧
        ∀ t ∈ Set.Icc ξ (ξ + δ), M - ε < σL * Kneg (t : AddCircle (2 * Real.pi)) := by
    have hξ_mem : ξ ∈ Set.Icc ξ (ξ + δ) := ⟨le_rfl, (lt_add_of_pos_right ξ hδ_pos).le⟩
    have hξ_gt : M - ε < |Kneg (ξ : AddCircle (2 * Real.pi))| := hKneg_near ξ hξ_mem
    have hKξ_ne : Kneg (ξ : AddCircle (2 * Real.pi)) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hξ_gt
      linarith
    rcases hKξ_ne.lt_or_gt with hKξ_neg | hKξ_pos
    · refine ⟨-1, Or.inr rfl, fun t ht ↦ ?_⟩
      have hKt_ne : Kneg (t : AddCircle (2 * Real.pi)) ≠ 0 := by
        intro h0
        have := hKneg_near t ht
        rw [h0, abs_zero] at this
        linarith
      have hKt_neg : Kneg (t : AddCircle (2 * Real.pi)) < 0 := by
        by_contra hnot
        have hKt_pos : 0 < Kneg (t : AddCircle (2 * Real.pi)) :=
          lt_of_le_of_ne (not_lt.mp hnot) hKt_ne.symm
        have hcont_on : ContinuousOn (fun u : ℝ ↦ Kneg (u : AddCircle (2 * Real.pi)))
            (Set.Icc ξ t) :=
          (Kneg.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).continuousOn
        have h0mem : (0 : ℝ) ∈ Set.Icc (Kneg (ξ : AddCircle (2 * Real.pi)))
            (Kneg (t : AddCircle (2 * Real.pi))) := ⟨hKξ_neg.le, hKt_pos.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc ht.1 hcont_on h0mem
        have hz_gt := hKneg_near z ⟨hz_mem.1, hz_mem.2.trans ht.2⟩
        dsimp only at hz0
        rw [hz0, abs_zero] at hz_gt
        linarith
      have hgt := hKneg_near t ht
      rw [abs_of_neg hKt_neg] at hgt
      linarith
    · refine ⟨1, Or.inl rfl, fun t ht ↦ ?_⟩
      have hKt_ne : Kneg (t : AddCircle (2 * Real.pi)) ≠ 0 := by
        intro h0
        have := hKneg_near t ht
        rw [h0, abs_zero] at this
        linarith
      have hKt_pos : 0 < Kneg (t : AddCircle (2 * Real.pi)) := by
        by_contra hnot
        have hKt_neg : Kneg (t : AddCircle (2 * Real.pi)) < 0 :=
          lt_of_le_of_ne (not_lt.mp hnot) hKt_ne
        have hcont_on : ContinuousOn (fun u : ℝ ↦ Kneg (u : AddCircle (2 * Real.pi)))
            (Set.Icc ξ t) :=
          (Kneg.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))).continuousOn
        have h0mem : (0 : ℝ) ∈ Set.Icc (Kneg (t : AddCircle (2 * Real.pi)))
            (Kneg (ξ : AddCircle (2 * Real.pi))) := ⟨hKt_neg.le, hKξ_pos.le⟩
        obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' ht.1 hcont_on h0mem
        have hz_gt := hKneg_near z ⟨hz_mem.1, hz_mem.2.trans ht.2⟩
        dsimp only at hz0
        rw [hz0, abs_zero] at hz_gt
        linarith
      have hgt := hKneg_near t ht
      rw [abs_of_pos hKt_pos] at hgt
      linarith
  have hsgn_const_L :
      ∃ σS : ℝ, (σS = 1 ∨ σS = -1) ∧
        ∀ t ∈ Set.Ioc ξ (ξ + δ),
          Real.sign (cosPhaseCircle n β (t : AddCircle (2 * Real.pi))) = σS := by
    let sgn0 : ℝ := -((-1 : ℝ) ^ m)
    have hs0 : sgn0 = 1 ∨ sgn0 = -1 := by
      rcases zpow_neg_one_eq_or m with h | h
      · exact Or.inr (by simp [sgn0, h])
      · exact Or.inl (by simp [sgn0, h])
    refine ⟨sgn0, hs0, fun t ⟨ht1, ht2⟩ ↦ ?_⟩
    rw [cosPhaseCircle_coe]
    have hlo_arg : (m : ℝ) * Real.pi + Real.pi / 2 < (n : ℝ) * t + β * Real.pi / 2 := by
      have h1 : t_lo < t := hξ_gt_lo.trans ht1
      have h2 := (mul_lt_mul_iff_of_pos_left hn_pos).mpr h1
      have h3 : (n : ℝ) * t_lo = (m : ℝ) * Real.pi + Real.pi / 2 - β * Real.pi / 2 := by
        dsimp only [t_lo]; field_simp [hn_pos.ne']
      linarith
    have hhi_arg :
        (n : ℝ) * t + β * Real.pi / 2 < ((m + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 := by
      have h1 : t < t_hi := ht2.trans_lt hξ_hi_lt
      have h2 := (mul_lt_mul_iff_of_pos_left hn_pos).mpr h1
      have h3 : (n : ℝ) * t_hi = ((m + 1 : ℤ) : ℝ) * Real.pi + Real.pi / 2 - β * Real.pi / 2 := by
        dsimp only [t_hi]; field_simp [hn_pos.ne']
      linarith
    let v : ℝ := (n : ℝ) * t + β * Real.pi / 2 - (m : ℝ) * Real.pi
    have hv_gt : Real.pi / 2 < v := by dsimp only [v]; linarith
    have hv_lt : v < 3 * Real.pi / 2 := by
      dsimp only [v]; push_cast at hhi_arg; linarith
    have hcos_v_neg : Real.cos v < 0 := by
      have hsin_pos : 0 < Real.sin (v - Real.pi / 2) :=
        Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have hs := Real.sin_pi_div_two_sub v
      have hneg := Real.sin_neg (v - Real.pi / 2)
      have heq' : -(v - Real.pi / 2) = Real.pi / 2 - v := by ring
      rw [heq', hs] at hneg
      linarith
    have hcos_eq : Real.cos ((n : ℝ) * t + β * Real.pi / 2) = (-1 : ℝ) ^ m * Real.cos v := by
      have harg : (n : ℝ) * t + β * Real.pi / 2 = v + (m : ℝ) * Real.pi := by
        dsimp only [v]; ring
      rw [harg, Real.cos_add_int_mul_pi, mul_comm]
    rw [hcos_eq]
    rcases zpow_neg_one_eq_or m with hpow | hpow
    · have hneg : (-1 : ℝ) ^ m * Real.cos v < 0 := by rw [hpow, one_mul]; exact hcos_v_neg
      rw [Real.sign_of_neg hneg]
      simp [sgn0, hpow]
    · have hpos : 0 < (-1 : ℝ) ^ m * Real.cos v := by
        rw [hpow, neg_one_mul]; exact neg_pos.mpr hcos_v_neg
      rw [Real.sign_of_pos hpos]
      simp [sgn0, hpow]
  obtain ⟨σL, hσL_pm, hσL_gt⟩ := hKneg_sign_const
  obtain ⟨σS, hσS_pm, hσS_eq⟩ := hsgn_const_L
  refine ⟨t_lo, ξ, δ, σL, σS, hξ_gt_lo, hδ_pos, ht_span ▸ hξ_hi_lt, hσL_pm, ?_, hσS_pm, hσS_eq⟩
  intro t ht
  exact hσL_gt t ht

private noncomputable def extremalWeightReal (E ε ξ δ : ℝ) (t : ℝ) : ℝ :=
  if t ∈ Set.Ioc ξ (ξ + δ) then E * (1 - ε * (2 * Real.pi - δ)) / δ else E * ε

private lemma measurable_extremalWeightReal (E ε ξ δ : ℝ) :
    Measurable (extremalWeightReal E ε ξ δ) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

private noncomputable def extremalWeightCircle (E ε t_lo ξ δ : ℝ) :
    AddCircle (2 * Real.pi) → ℝ :=
  AddCircle.liftIoc (2 * Real.pi) t_lo (extremalWeightReal E ε ξ δ)

private lemma measurable_extremalWeightCircle (E ε t_lo ξ δ : ℝ) :
    Measurable (extremalWeightCircle E ε t_lo ξ δ) :=
  ((measurable_extremalWeightReal E ε ξ δ).comp measurable_subtype_coe).comp
    (AddCircle.measurableEquivIoc (2 * Real.pi) t_lo).measurable

private lemma extremalWeight_pos {E ε δ : ℝ} (hE : 0 < E) (hε : 0 < ε) (hδ : 0 < δ)
    (hδ_lt : δ < 2 * Real.pi) (hε_pi : ε ≤ 1 / (4 * Real.pi)) :
    0 < E * (1 - ε * (2 * Real.pi - δ)) / δ ∧ 0 < E * ε := by
  have h1 : ε * (2 * Real.pi) ≤ 1 / 2 := by
    calc ε * (2 * Real.pi) ≤ (1 / (4 * Real.pi)) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hε_pi (by positivity)
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]; norm_num
  have h2 : 0 ≤ 2 * Real.pi - δ := by linarith
  have hmul : ε * (2 * Real.pi - δ) < 1 := by nlinarith
  exact ⟨div_pos (mul_pos hE (by linarith)) hδ, mul_pos hE hε⟩

private lemma extremalWeightCircle_nonneg {E ε : ℝ} (hE : 0 < E) (hε : 0 < ε)
    {t_lo ξ δ : ℝ} (ht_lo : t_lo < ξ) (hδ : 0 < δ)
    (hhi : ξ + δ < t_lo + 2 * Real.pi) (hε_pi : ε ≤ 1 / (4 * Real.pi))
    (x : AddCircle (2 * Real.pi)) :
    0 ≤ extremalWeightCircle E ε t_lo ξ δ x := by
  obtain ⟨hwL, hwR⟩ := extremalWeight_pos hE hε hδ (by linarith) hε_pi
  change extremalWeightReal E ε ξ δ (AddCircle.equivIoc (2 * Real.pi) t_lo x : ℝ) ≥ 0
  dsimp only [extremalWeightReal]
  split_ifs <;> positivity

private lemma extremalWeightCircle_integral {E ε t_lo ξ δ : ℝ} (hE : 0 < E) (hε : 0 < ε)
    (ht_lo : t_lo < ξ) (hδ : 0 < δ) (hhi : ξ + δ < t_lo + 2 * Real.pi)
    (hε_pi : ε ≤ 1 / (4 * Real.pi)) :
    (∫ x : AddCircle (2 * Real.pi), extremalWeightCircle E ε t_lo ξ δ x) = E := by
  let wL : ℝ := E * (1 - ε * (2 * Real.pi - δ)) / δ
  let wR : ℝ := E * ε
  obtain ⟨hwL_pos, hwR_pos⟩ := extremalWeight_pos hE hε hδ (by linarith) hε_pi
  change ∫ x : AddCircle (2 * Real.pi),
      AddCircle.liftIoc (2 * Real.pi) t_lo (extremalWeightReal E ε ξ δ) x = E
  rw [AddCircle.integral_liftIoc_eq_intervalIntegral (2 * Real.pi)]
  have hint_wReal :
      IntervalIntegrable (extremalWeightReal E ε ξ δ) volume t_lo (t_lo + 2 * Real.pi) :=
    (intervalIntegrable_const (μ := volume) (a := t_lo) (b := t_lo + 2 * Real.pi)
      (c := max wL wR)).mono_fun'
      (measurable_extremalWeightReal E ε ξ δ).aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun t ↦ by
        dsimp only [extremalWeightReal]; rw [Real.norm_eq_abs]; split_ifs
        · exact (abs_of_nonneg hwL_pos.le).symm ▸ le_max_left _ _
        · exact (abs_of_nonneg hwR_pos.le).symm ▸ le_max_right _ _)
  have hξ_hi : ξ < t_lo + 2 * Real.pi := by linarith
  have hw1 : IntervalIntegrable (extremalWeightReal E ε ξ δ) volume t_lo ξ :=
    hint_wReal.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ht_lo.le, hξ_hi.le⟩)))
  have hw2 : IntervalIntegrable (extremalWeightReal E ε ξ δ) volume ξ (ξ + δ) :=
    hint_wReal.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ht_lo.le, hξ_hi.le⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨(ht_lo.trans (lt_add_of_pos_right ξ hδ)).le, hhi.le⟩)))
  have hw3 : IntervalIntegrable (extremalWeightReal E ε ξ δ) volume (ξ + δ) (t_lo + 2 * Real.pi) :=
    hint_wReal.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨(ht_lo.trans (lt_add_of_pos_right ξ hδ)).le, hhi.le⟩))
      Set.right_mem_uIcc)
  rw [← intervalIntegral.integral_add_adjacent_intervals hw1 (hw2.trans hw3),
    ← intervalIntegral.integral_add_adjacent_intervals hw2 hw3]
  have hi1 : (∫ t in t_lo..ξ, extremalWeightReal E ε ξ δ t) = (ξ - t_lo) * wR := by
    calc (∫ t in t_lo..ξ, extremalWeightReal E ε ξ δ t)
        = ∫ _ in t_lo..ξ, wR := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
          rw [Set.uIoc_of_le ht_lo.le] at ht
          have hnot : t ∉ Set.Ioc ξ (ξ + δ) := fun ⟨h1, _⟩ ↦ by linarith [ht.2]
          simp [extremalWeightReal, hnot, wR]
      _ = (ξ - t_lo) * wR := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hi2 : (∫ t in ξ..(ξ + δ), extremalWeightReal E ε ξ δ t) = δ * wL := by
    calc (∫ t in ξ..(ξ + δ), extremalWeightReal E ε ξ δ t)
        = ∫ _ in ξ..(ξ + δ), wL := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
          rw [Set.uIoc_of_le (lt_add_of_pos_right ξ hδ).le] at ht
          simp [extremalWeightReal, ht, wL]
      _ = δ * wL := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  have hi3 : (∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), extremalWeightReal E ε ξ δ t) =
      (t_lo + 2 * Real.pi - (ξ + δ)) * wR := by
    calc (∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), extremalWeightReal E ε ξ δ t)
        = ∫ _ in (ξ + δ)..(t_lo + 2 * Real.pi), wR := by
          refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
          rw [Set.uIoc_of_le hhi.le] at ht
          have hnot : t ∉ Set.Ioc ξ (ξ + δ) := fun ⟨_, h2⟩ ↦ by linarith [ht.1]
          simp [extremalWeightReal, hnot, wR]
      _ = (t_lo + 2 * Real.pi - (ξ + δ)) * wR := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
  rw [hi1, hi2, hi3]
  dsimp only [wL, wR]
  field_simp [hδ.ne']
  ring

private lemma exists_extremal_lp {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {E ε t_lo ξ δ σL σS : ℝ} (hE : 0 < E) (hε : 0 < ε) (hε_pi : ε ≤ 1 / (4 * Real.pi))
    (hε_M_lt : ε < kernelI1 ψ β n) (ht_lo : t_lo < ξ) (hδ : 0 < δ)
    (hhi_span : ξ + δ < t_lo + Real.pi / (n : ℝ))
    (hσL_pm : σL = 1 ∨ σL = -1)
    (hσL_gt : ∀ t ∈ Set.Icc ξ (ξ + δ),
      kernelI1 ψ β n - ε < σL * psiBetaTailKernel ψ (-β) n (t : AddCircle (2 * Real.pi)))
    (hσS_pm : σS = 1 ∨ σS = -1)
    (hσS_eq : ∀ t ∈ Set.Ioc ξ (ξ + δ),
      Real.sign (cosPhaseCircle n β (t : AddCircle (2 * Real.pi))) = σS) :
    ∃ Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))),
      bestL1TrigError n Φ = E ∧
      E * ((1 / Real.pi) * kernelI1 ψ β n - ε * (4 * kernelI1 ψ β n + 1 / Real.pi)) ≤
        (1 / Real.pi) * |∫ x : AddCircle (2 * Real.pi), Φ x * psiBetaTailKernel ψ (-β) n x| := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  have hM_pos : 0 < kernelI1 ψ β n := lt_trans hε hε_M_lt
  let M : ℝ := kernelI1 ψ β n
  let Kneg : C(AddCircle (2 * Real.pi), ℝ) :=
    ⟨psiBetaTailKernel ψ (-β) n, continuous_psiBetaTailKernel habs (-β) n⟩
  have hKneg_norm : ‖Kneg‖ = M := neg_tailKernel_norm_eq habs β hn
  have hpi_div_le : Real.pi / (n : ℝ) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by exact_mod_cast hn)
  have hhi : ξ + δ < t_lo + 2 * Real.pi := by linarith [Real.pi_pos]
  let wL : ℝ := E * (1 - ε * (2 * Real.pi - δ)) / δ
  let wR : ℝ := E * ε
  obtain ⟨hwL_pos, hwR_pos⟩ := extremalWeight_pos hE hε hδ (by linarith) hε_pi
  let wCircle := extremalWeightCircle E ε t_lo ξ δ
  have hwCircle_nonneg : ∀ x, 0 ≤ wCircle x :=
    extremalWeightCircle_nonneg hE hε ht_lo hδ hhi hε_pi
  have hwCircle_le : ∀ x : AddCircle (2 * Real.pi), wCircle x ≤ max wL wR := fun x ↦ by
    change extremalWeightReal E ε ξ δ (AddCircle.equivIoc (2 * Real.pi) t_lo x : ℝ) ≤ max wL wR
    dsimp only [extremalWeightReal]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  let sgn : AddCircle (2 * Real.pi) → ℝ := fun x ↦ Real.sign (cosPhaseCircle n β x)
  have hsgn_meas : Measurable sgn :=
    measurable_real_sign.comp (cosPhaseCircle n β).continuous.measurable
  have hsgn_abs_le : ∀ x : AddCircle (2 * Real.pi), |sgn x| ≤ 1 := fun x ↦ by
    rcases Real.sign_apply_eq (cosPhaseCircle n β x) with h | h | h <;> simp [sgn, h]
  let Φ_fun : AddCircle (2 * Real.pi) → ℝ := fun x ↦ wCircle x * sgn x
  have hΦ_meas : Measurable Φ_fun := (measurable_extremalWeightCircle E ε t_lo ξ δ).mul hsgn_meas
  have hΦ_bound : ∀ x : AddCircle (2 * Real.pi), ‖Φ_fun x‖ ≤ max wL wR := fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwCircle_nonneg x)]
    calc wCircle x * |sgn x| ≤ max wL wR * 1 :=
          mul_le_mul (hwCircle_le x) (hsgn_abs_le x) (abs_nonneg _) (le_max_of_le_left hwL_pos.le)
      _ = max wL wR := mul_one _
  have hmemLp : MemLp Φ_fun 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    MemLp.of_bound hΦ_meas.aestronglyMeasurable (max wL wR) (Filter.Eventually.of_forall hΦ_bound)
  let Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) := hmemLp.toLp Φ_fun
  have hΦ_ae : (Φ : AddCircle (2 * Real.pi) → ℝ) =ᵐ[volume] Φ_fun := hmemLp.coeFn_toLp
  have hae_sgn_sq : ∀ᵐ x : AddCircle (2 * Real.pi), sgn x * sgn x = 1 := by
    filter_upwards [ae_cosPhaseCircle_ne_zero hn β] with x hx
    rcases Real.sign_apply_eq_of_ne_zero (cosPhaseCircle n β x) hx with h | h <;> simp [sgn, h]
  have hae_sgn_abs : ∀ᵐ x : AddCircle (2 * Real.pi), |sgn x| = 1 := by
    filter_upwards [ae_cosPhaseCircle_ne_zero hn β] with x hx
    rcases Real.sign_apply_eq_of_ne_zero (cosPhaseCircle n β x) hx with h | h <;> simp [sgn, h]
  have hwCircle_int : (∫ x : AddCircle (2 * Real.pi), wCircle x) = E :=
    extremalWeightCircle_integral hE hε ht_lo hδ hhi hε_pi
  have hΦ_norm : ‖Φ‖ = E := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    have hae : (fun x : AddCircle (2 * Real.pi) ↦ ‖Φ x‖) =ᵐ[volume] wCircle := by
      filter_upwards [hΦ_ae, hae_sgn_abs] with x hx hsg
      rw [hx, Real.norm_eq_abs]
      dsimp only [Φ_fun]
      rw [abs_mul, abs_of_nonneg (hwCircle_nonneg x), hsg, mul_one]
    rw [integral_congr_ae hae, hwCircle_int]
  have hΦ_best : bestL1TrigError n Φ = E := by
    refine le_antisymm ((bestL1TrigError_le_norm n Φ).trans_eq hΦ_norm) ?_
    obtain ⟨P, hP, hP_norm⟩ := exists_bestL1TrigApprox hn Φ
    rw [← hP_norm]
    let g : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
      ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ P
    have hP_ae := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) P
    have hΦ_sgn_int : (∫ x : AddCircle (2 * Real.pi), Φ x * sgn x) = E := by
      have hae : (fun x ↦ Φ x * sgn x) =ᵐ[volume] wCircle := by
        filter_upwards [hΦ_ae, hae_sgn_sq] with x hx hsq
        rw [hx]
        dsimp only [Φ_fun]
        rw [mul_assoc, hsq, mul_one]
      rw [integral_congr_ae hae, hwCircle_int]
    have hΦ_int_prod : Integrable (fun x : AddCircle (2 * Real.pi) ↦ Φ x * sgn x) :=
      ((L1.integrable_coeFn Φ).bdd_mul hsgn_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hsgn_abs_le x)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hP_int_prod : Integrable (fun x : AddCircle (2 * Real.pi) ↦ P x * sgn x) :=
      ((P.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)).bdd_mul
        hsgn_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hsgn_abs_le x)).congr
        (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
    have hdiff_int : (∫ x : AddCircle (2 * Real.pi), (Φ x - P x) * sgn x) = E := by
      have heq : (fun x ↦ (Φ x - P x) * sgn x) = fun x ↦ Φ x * sgn x - P x * sgn x := by
        ext x; ring
      rw [heq, integral_sub hΦ_int_prod hP_int_prod, hΦ_sgn_int,
        integral_trigPoly_mul_signCos_eq_zero hn β hP, sub_zero]
    have hbound : E ≤ ∫ x : AddCircle (2 * Real.pi), ‖(Φ - g) x‖ := by
      rw [← hdiff_int]
      have hae_le : (fun x ↦ (Φ x - P x) * sgn x) ≤ᵐ[volume] fun x ↦ ‖(Φ - g) x‖ := by
        filter_upwards [Lp.coeFn_sub Φ g, hP_ae] with x hxsub hxp
        have hg_x : g x = P x := hxp
        rw [hxsub, Pi.sub_apply, hg_x, Real.norm_eq_abs]
        calc (Φ x - P x) * sgn x ≤ |(Φ x - P x) * sgn x| := le_abs_self _
          _ = |Φ x - P x| * |sgn x| := abs_mul _ _
          _ ≤ |Φ x - P x| * 1 := mul_le_mul_of_nonneg_left (hsgn_abs_le x) (abs_nonneg _)
          _ = |Φ x - P x| := mul_one _
      have hint_L : Integrable (fun x ↦ (Φ x - P x) * sgn x) :=
        hΦ_int_prod.sub hP_int_prod |>.congr
          (Filter.Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
      exact integral_mono_ae hint_L (L1.integrable_coeFn (Φ - g)).norm hae_le
    rwa [← MeasureTheory.L1.norm_eq_integral_norm] at hbound
  refine ⟨Φ, hΦ_best, ?_⟩
  have hI_eq : (∫ x : AddCircle (2 * Real.pi), Φ x * psiBetaTailKernel ψ (-β) n x) =
      ∫ t in t_lo..(t_lo + 2 * Real.pi),
        extremalWeightReal E ε ξ δ t * (sgn (t : AddCircle (2 * Real.pi)) * Kneg t) := by
    have hae : (fun x : AddCircle (2 * Real.pi) ↦ Φ x * psiBetaTailKernel ψ (-β) n x) =ᵐ[volume]
        fun x ↦ Φ_fun x * Kneg x := by
      filter_upwards [hΦ_ae] with x hx
      rw [hx]
      rfl
    rw [integral_congr_ae hae, ← AddCircle.intervalIntegral_preimage (T := 2 * Real.pi) t_lo]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    rw [Set.uIoc_of_le (by linarith [Real.two_pi_pos])] at ht
    change wCircle (t : AddCircle (2 * Real.pi)) * sgn (t : AddCircle (2 * Real.pi)) *
      Kneg (t : AddCircle (2 * Real.pi)) = _
    have hcoe : wCircle (t : AddCircle (2 * Real.pi)) = extremalWeightReal E ε ξ δ t :=
      AddCircle.liftIoc_coe_apply ht
    rw [hcoe, mul_assoc]
  rw [hI_eq]
  let F : ℝ → ℝ := fun t ↦
    extremalWeightReal E ε ξ δ t * (sgn (t : AddCircle (2 * Real.pi)) * Kneg t)
  have hF_meas : AEStronglyMeasurable F volume :=
    ((measurable_extremalWeightReal E ε ξ δ).mul ((hsgn_meas.comp AddCircle.measurable_mk').mul
      (Kneg.continuous.measurable.comp AddCircle.measurable_mk'))).aestronglyMeasurable
  have hF_bound : ∀ t : ℝ, ‖F t‖ ≤ (max wL wR) * ‖Kneg‖ := fun t ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hw_t : |extremalWeightReal E ε ξ δ t| ≤ max wL wR := by
      dsimp only [extremalWeightReal]; split_ifs
      · rw [abs_of_nonneg hwL_pos.le]; exact le_max_left _ _
      · rw [abs_of_nonneg hwR_pos.le]; exact le_max_right _ _
    have hs_t : |sgn (t : AddCircle (2 * Real.pi))| ≤ 1 := hsgn_abs_le _
    have hk_t : |Kneg (t : AddCircle (2 * Real.pi))| ≤ ‖Kneg‖ :=
      (Real.norm_eq_abs _).symm.trans_le (Kneg.norm_coe_le_norm _)
    calc |extremalWeightReal E ε ξ δ t| *
          (|sgn (t : AddCircle (2 * Real.pi))| * |Kneg (t : AddCircle (2 * Real.pi))|)
        ≤ max wL wR * (1 * ‖Kneg‖) :=
          mul_le_mul hw_t (mul_le_mul hs_t hk_t (abs_nonneg _) zero_le_one) (by positivity)
            (le_max_of_le_left hwL_pos.le)
      _ = max wL wR * ‖Kneg‖ := by ring
  have hF_int : IntervalIntegrable F volume t_lo (t_lo + 2 * Real.pi) :=
    (intervalIntegrable_const (μ := volume) (a := t_lo) (b := t_lo + 2 * Real.pi)
      (c := (max wL wR) * ‖Kneg‖)).mono_fun' hF_meas.restrict
      (Filter.Eventually.of_forall hF_bound)
  have hξ_hi : ξ < t_lo + 2 * Real.pi := by linarith
  have hF1 : IntervalIntegrable F volume t_lo ξ :=
    hF_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ht_lo.le, hξ_hi.le⟩)))
  have hF2 : IntervalIntegrable F volume ξ (ξ + δ) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨ht_lo.le, hξ_hi.le⟩))
      (Set.mem_uIcc.mpr (Or.inl ⟨(ht_lo.trans (lt_add_of_pos_right ξ hδ)).le, hhi.le⟩)))
  have hF3 : IntervalIntegrable F volume (ξ + δ) (t_lo + 2 * Real.pi) :=
    hF_int.mono_set (Set.uIcc_subset_uIcc
      (Set.mem_uIcc.mpr (Or.inl ⟨(ht_lo.trans (lt_add_of_pos_right ξ hδ)).le, hhi.le⟩))
      Set.right_mem_uIcc)
  have hsplit : (∫ t in t_lo..(t_lo + 2 * Real.pi), F t) =
      (∫ t in ξ..(ξ + δ), F t) +
        ((∫ t in t_lo..ξ, F t) + ∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hF1 (hF2.trans hF3),
      ← intervalIntegral.integral_add_adjacent_intervals hF2 hF3]
    ring
  have hIL_ge : E * (1 - ε * (2 * Real.pi - δ)) * (M - ε) ≤ |∫ t in ξ..(ξ + δ), F t| := by
    have hsq : σL * σL = 1 := by rcases hσL_pm with h | h <;> simp [h]
    have hrew : (∫ t in ξ..(ξ + δ), F t) =
        (σS * σL) * ∫ t in ξ..(ξ + δ), wL * (σL * Kneg (t : AddCircle (2 * Real.pi))) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (lt_add_of_pos_right ξ hδ).le] at ht
      have hw_t : extremalWeightReal E ε ξ δ t = wL := by simp [extremalWeightReal, ht, wL]
      have hs_t : sgn (t : AddCircle (2 * Real.pi)) = σS := hσS_eq t ht
      dsimp only [F]
      rw [hw_t, hs_t]
      calc wL * (σS * Kneg (t : AddCircle (2 * Real.pi)))
          = (σS * (σL * σL)) * (wL * Kneg (t : AddCircle (2 * Real.pi))) := by
            rw [hsq, mul_one]; ring
        _ = σS * σL * (wL * (σL * Kneg (t : AddCircle (2 * Real.pi)))) := by ring
    have habs_pm : |σS * σL| = 1 := by
      rcases hσS_pm with h1 | h1 <;> rcases hσL_pm with h2 | h2 <;> simp [h1, h2]
    have hint_low : δ * (wL * (M - ε)) ≤
        ∫ t in ξ..(ξ + δ), wL * (σL * Kneg (t : AddCircle (2 * Real.pi))) := by
      have hc : IntervalIntegrable (fun _ : ℝ ↦ wL * (M - ε)) volume ξ (ξ + δ) :=
        intervalIntegrable_const
      have hK_int : IntervalIntegrable
          (fun t : ℝ ↦ wL * (σL * Kneg (t : AddCircle (2 * Real.pi)))) volume ξ (ξ + δ) :=
        ((continuous_const.mul (continuous_const.mul
          (Kneg.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))))).intervalIntegrable
          ξ (ξ + δ))
      calc δ * (wL * (M - ε))
          = ∫ _ in ξ..(ξ + δ), wL * (M - ε) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ t in ξ..(ξ + δ), wL * (σL * Kneg (t : AddCircle (2 * Real.pi))) := by
            refine intervalIntegral.integral_mono_on (lt_add_of_pos_right ξ hδ).le hc hK_int
              fun t ht ↦ mul_le_mul_of_nonneg_left (hσL_gt t ht).le hwL_pos.le
    have hint_nonneg : 0 ≤ ∫ t in ξ..(ξ + δ), wL * (σL * Kneg (t : AddCircle (2 * Real.pi))) :=
      le_trans (mul_nonneg hδ.le (mul_nonneg hwL_pos.le (sub_nonneg.mpr hε_M_lt.le))) hint_low
    rw [hrew, abs_mul, habs_pm, one_mul, abs_of_nonneg hint_nonneg]
    have hprod : δ * (wL * (M - ε)) = E * (1 - ε * (2 * Real.pi - δ)) * (M - ε) := by
      dsimp only [wL]; field_simp [hδ.ne']
    linarith
  have hIrest_le : |∫ t in t_lo..ξ, F t| + |∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t| ≤
      E * ε * M * (2 * Real.pi - δ) := by
    have hb1 : ∀ t ∈ Set.uIoc t_lo ξ, ‖F t‖ ≤ wR * M := fun t ht ↦ by
      rw [Set.uIoc_of_le ht_lo.le] at ht
      have hnot : t ∉ Set.Ioc ξ (ξ + δ) := fun ⟨h1, _⟩ ↦ by linarith [ht.2]
      have hw_t : extremalWeightReal E ε ξ δ t = wR := by simp [extremalWeightReal, hnot, wR]
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [hw_t]
      calc |wR * (sgn (t : AddCircle (2 * Real.pi)) * Kneg (t : AddCircle (2 * Real.pi)))|
          = wR * (|sgn (t : AddCircle (2 * Real.pi))| *
              |Kneg (t : AddCircle (2 * Real.pi))|) := by
            rw [abs_mul, abs_of_pos hwR_pos, abs_mul]
        _ ≤ wR * (1 * M) := by
            have hk : |Kneg (t : AddCircle (2 * Real.pi))| ≤ M := by
              rw [← hKneg_norm, ← Real.norm_eq_abs]
              exact Kneg.norm_coe_le_norm (t : AddCircle (2 * Real.pi))
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hsgn_abs_le _) hk (abs_nonneg _) zero_le_one) hwR_pos.le
        _ = wR * M := by ring
    have hb3 : ∀ t ∈ Set.uIoc (ξ + δ) (t_lo + 2 * Real.pi), ‖F t‖ ≤ wR * M := fun t ht ↦ by
      rw [Set.uIoc_of_le hhi.le] at ht
      have hnot : t ∉ Set.Ioc ξ (ξ + δ) := fun ⟨_, h2⟩ ↦ by linarith [ht.1]
      have hw_t : extremalWeightReal E ε ξ δ t = wR := by simp [extremalWeightReal, hnot, wR]
      rw [Real.norm_eq_abs]
      dsimp only [F]
      rw [hw_t]
      calc |wR * (sgn (t : AddCircle (2 * Real.pi)) * Kneg (t : AddCircle (2 * Real.pi)))|
          = wR * (|sgn (t : AddCircle (2 * Real.pi))| *
              |Kneg (t : AddCircle (2 * Real.pi))|) := by
            rw [abs_mul, abs_of_pos hwR_pos, abs_mul]
        _ ≤ wR * (1 * M) := by
            have hk : |Kneg (t : AddCircle (2 * Real.pi))| ≤ M := by
              rw [← hKneg_norm, ← Real.norm_eq_abs]
              exact Kneg.norm_coe_le_norm (t : AddCircle (2 * Real.pi))
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (hsgn_abs_le _) hk (abs_nonneg _) zero_le_one) hwR_pos.le
        _ = wR * M := by ring
    have hi1 := intervalIntegral.norm_integral_le_of_norm_le_const hb1
    have hi3 := intervalIntegral.norm_integral_le_of_norm_le_const hb3
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht_lo.le)] at hi1
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hhi.le)] at hi3
    calc |∫ t in t_lo..ξ, F t| + |∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t|
        ≤ wR * M * (ξ - t_lo) + wR * M * (t_lo + 2 * Real.pi - (ξ + δ)) := add_le_add hi1 hi3
      _ = E * ε * M * (2 * Real.pi - δ) := by dsimp only [wR]; ring
  have hrev_tri : |∫ t in ξ..(ξ + δ), F t| -
      (|∫ t in t_lo..ξ, F t| + |∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t|) ≤
      |∫ t in t_lo..(t_lo + 2 * Real.pi), F t| := by
    rw [hsplit]
    have h1 := abs_add_le (∫ t in t_lo..ξ, F t) (∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t)
    have h2 := abs_sub_abs_le_abs_sub (∫ t in ξ..(ξ + δ), F t)
      (-((∫ t in t_lo..ξ, F t) + ∫ t in (ξ + δ)..(t_lo + 2 * Real.pi), F t))
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith
  have hdiv : (1 / Real.pi) * (E * (1 - ε * (2 * Real.pi - δ)) * (M - ε) -
      E * ε * M * (2 * Real.pi - δ)) ≤
      (1 / Real.pi) * |∫ t in t_lo..(t_lo + 2 * Real.pi), F t| :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hcore : E * ((1 / Real.pi) * M - ε * (4 * M + 1 / Real.pi)) ≤
      (1 / Real.pi) * (E * (1 - ε * (2 * Real.pi - δ)) * (M - ε) -
        E * ε * M * (2 * Real.pi - δ)) := by
    have h2pi_sub : 2 * Real.pi - δ ≤ 2 * Real.pi := by linarith
    have h_eq : (1 / Real.pi) * (E * (1 - ε * (2 * Real.pi - δ)) * (M - ε) -
        E * ε * M * (2 * Real.pi - δ)) -
        E * ((1 / Real.pi) * M - ε * (4 * M + 1 / Real.pi)) =
        E * ε * (4 * M - 2 * M * ((2 * Real.pi - δ) / Real.pi) +
          (2 * Real.pi - δ) / Real.pi * ε) := by
      field_simp [Real.pi_ne_zero]; ring
    have hbound_coeff : 0 ≤ 4 * M - 2 * M * ((2 * Real.pi - δ) / Real.pi) +
        (2 * Real.pi - δ) / Real.pi * ε := by
      have hrat : (2 * Real.pi - δ) / Real.pi ≤ 2 := by rw [div_le_iff₀ Real.pi_pos]; linarith
      have hpos_rat : 0 ≤ (2 * Real.pi - δ) / Real.pi := div_nonneg (by linarith) Real.pi_pos.le
      nlinarith [hM_pos, hε]
    have hnonneg_diff : 0 ≤ E * ε * (4 * M - 2 * M * ((2 * Real.pi - δ) / Real.pi) +
        (2 * Real.pi - δ) / Real.pi * ε) :=
      mul_nonneg (mul_nonneg hE.le hε.le) hbound_coeff
    linarith
  exact hcore.trans hdiv

/-- Extremal equality `\eqref{Theorem2Eq}` (second part of Theorem `\ref{theorem2}`), under the
sharp tail condition `0 < ψ n → ∃ k, n < k ∧ 0 < ψ k` (needed when `ψ n > 0` and
`∀ k > n, ψ k = 0`; see `README.md#formalization-notes`). -/
theorem theorem2_eq {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (htail : 0 < ψ n → ∃ k : ℕ, n < k ∧ 0 < ψ k)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ : ℝ),
      IsPsiBetaDeriv ψ β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ ∧ ξ ≤ 0) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
          (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) * bestL1TrigError n φ := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  have hψ : Summable ψ := summable_of_nat_mul_summable hnonneg hsum
  let E : ℝ := bestL1TrigError n φ
  let A : ℝ := ∑' k : ℕ, ψ (k + n)
  let S : ℝ := ∑' k : ℕ, (k : ℝ) * ψ (k + n)
  have hE_nonneg : 0 ≤ E := bestL1TrigError_nonneg n φ
  have hA_nonneg : 0 ≤ A := tsum_nonneg fun k ↦ hnonneg (k + n) (by omega)
  have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · exact mul_nonneg (Nat.cast_nonneg k) (hnonneg (k + n) (by omega))
  by_cases hE0 : E = 0
  · refine ⟨f, φ, 0, hfφ, rfl, ⟨by norm_num, le_rfl⟩, ?_⟩
    have hnorm0 : ‖f - fourierPartialSum (n - 1) f‖ ≤ 0 := by
      calc ‖f - fourierPartialSum (n - 1) f‖
          ≤ (1 / Real.pi) * A * E := theorem2_ineq hnonneg hsum β hn hfφ
        _ = 0 := by simp [hE0]
    have hzero : ‖f - fourierPartialSum (n - 1) f‖ = 0 := le_antisymm hnorm0 (norm_nonneg _)
    simp [hzero, E, hE0]
  by_cases hA0 : A = 0
  · refine ⟨f, φ, 0, hfφ, rfl, ⟨by norm_num, le_rfl⟩, ?_⟩
    have hnorm0 : ‖f - fourierPartialSum (n - 1) f‖ ≤ 0 := by
      calc ‖f - fourierPartialSum (n - 1) f‖
          ≤ (1 / Real.pi) * A * E := theorem2_ineq hnonneg hsum β hn hfφ
        _ = 0 := by simp [hA0]
    have hzero : ‖f - fourierPartialSum (n - 1) f‖ = 0 := le_antisymm hnorm0 (norm_nonneg _)
    simp [hzero, A, hA0]
  have hE_pos : 0 < E := lt_of_le_of_ne hE_nonneg (Ne.symm hE0)
  have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
  have hS_pos : 0 < S := tsum_nat_mul_shift_pos_of_tail hnonneg hsum hn htail hA_pos
  have hM_pos : 0 < kernelI1 ψ β n := by
    have hex : ∃ j : ℕ, n ≤ j ∧ 0 < ψ j := by
      by_contra hnot
      push Not at hnot
      have hzero : (fun k : ℕ ↦ ψ (k + n)) = fun _ : ℕ ↦ 0 := by
        ext k
        exact le_antisymm (hnot (k + n) (by omega)) (hnonneg (k + n) (by omega))
      dsimp only [A] at hA_pos
      rw [hzero, tsum_zero] at hA_pos
      exact lt_irrefl 0 hA_pos
    obtain ⟨j, hj, hψj⟩ := hex
    exact kernelI1_pos_of_sum_pos habs hn β hj hψj
  let M : ℝ := kernelI1 ψ β n
  have hM_le_A : M ≤ A := kernelI1_le_tsum hnonneg hψ hn β
  let ε : ℝ := min (min (1 / (4 * Real.pi)) (M / 2))
    ((Real.pi * S) / (2 * (n : ℝ) * (1 + 4 * Real.pi * A)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hε_pos : 0 < ε := by positivity
  have hε_pi : ε ≤ 1 / (4 * Real.pi) := (min_le_left _ _).trans (min_le_left _ _)
  have hε_M : ε ≤ M / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε_S : ε ≤ (Real.pi * S) / (2 * (n : ℝ) * (1 + 4 * Real.pi * A)) := min_le_right _ _
  have hε_M_lt : ε < M := hε_M.trans_lt (half_lt_self hM_pos)
  obtain ⟨t_lo, ξ, δ, σL, σS, ht_lo, hδ, hhi_span, hσL_pm, hσL_gt, hσS_pm, hσS_eq⟩ :=
    exists_max_subinterval_tailKernel habs β hn hM_pos hε_pos hε_M_lt
  obtain ⟨Φ, hΦ_best, hΦ_int_ge⟩ := exists_extremal_lp hnonneg hsum β hn hE_pos hε_pos hε_pi
    hε_M_lt ht_lo hδ hhi_span hσL_pm hσL_gt hσS_pm hσS_eq
  have hint_main : E * ((1 / Real.pi) * A - (2 / (n : ℝ)) * S) ≤
      (1 / Real.pi) * |∫ x : AddCircle (2 * Real.pi), Φ x * psiBetaTailKernel ψ (-β) n x| := by
    have hI1_lo : A - (Real.pi / (n : ℝ)) * S ≤ M :=
      (lemma_norm hnonneg hsum hn β).1.elim fun Θ₁ ⟨hΘ₁, hI1⟩ ↦ by
        change A - (Real.pi / (n : ℝ)) * S ≤ kernelI1 ψ β n
        rw [hI1]
        have h1 : -(Real.pi / (n : ℝ)) * S ≤ (Θ₁ * Real.pi / (n : ℝ)) * S := by
          have h2 : -(Real.pi / (n : ℝ)) ≤ Θ₁ * Real.pi / (n : ℝ) := by
            calc -(Real.pi / (n : ℝ)) = (-1) * Real.pi / (n : ℝ) := by ring
              _ ≤ Θ₁ * Real.pi / (n : ℝ) := by gcongr; exact hΘ₁.1
          nlinarith
        linarith
    have hε_bound : ε * (4 * M + 1 / Real.pi) ≤ (1 / 2) * (S / (n : ℝ)) := by
      have h1 : 4 * M + 1 / Real.pi ≤ 4 * A + 1 / Real.pi := by linarith
      have h2 : (4 * A + 1 / Real.pi) = (1 + 4 * Real.pi * A) / Real.pi := by
        field_simp [Real.pi_ne_zero]; ring
      have hden_pos : 0 < 1 + 4 * Real.pi * A := by positivity
      calc ε * (4 * M + 1 / Real.pi)
          ≤ ε * (4 * A + 1 / Real.pi) := mul_le_mul_of_nonneg_left h1 hε_pos.le
        _ ≤ ((Real.pi * S) / (2 * (n : ℝ) * (1 + 4 * Real.pi * A))) *
              ((1 + 4 * Real.pi * A) / Real.pi) := by
            rw [h2]; exact mul_le_mul_of_nonneg_right hε_S (by positivity)
        _ = (1 / 2) * (S / (n : ℝ)) := by
            field_simp [Real.pi_ne_zero, hn_pos.ne', hden_pos.ne']
    have hfin_low : E * ((1 / Real.pi) * A - (2 / (n : ℝ)) * S) ≤
        E * ((1 / Real.pi) * M - ε * (4 * M + 1 / Real.pi)) := by
      refine mul_le_mul_of_nonneg_left ?_ hE_pos.le
      have hpi_inv : (1 / Real.pi) * A - S / (n : ℝ) ≤ (1 / Real.pi) * M := by
        calc (1 / Real.pi) * A - S / (n : ℝ)
            = (1 / Real.pi) * (A - (Real.pi / (n : ℝ)) * S) := by
              field_simp [Real.pi_ne_zero]
          _ ≤ (1 / Real.pi) * M := mul_le_mul_of_nonneg_left hI1_lo (by positivity)
      have h2n : (2 / (n : ℝ)) * S = 2 * (S / (n : ℝ)) := by ring
      rw [h2n]
      linarith [hpi_inv, hε_bound, div_pos hS_pos hn_pos]
    exact hfin_low.trans hΦ_int_ge
  let a₀ : ℝ := (1 / Real.pi) * ∫ x : AddCircle (2 * Real.pi), Φ x
  let cLp : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ
      (ContinuousMap.const (AddCircle (2 * Real.pi)) (a₀ / 2))
  let Φ₀ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) := Φ - cLp
  have hΦ₀_mean : ∫ x : AddCircle (2 * Real.pi), Φ₀ x = 0 := by
    have hae : (fun x : AddCircle (2 * Real.pi) ↦ Φ₀ x) =ᵐ[volume]
        fun x ↦ Φ x - (a₀ / 2) := by
      have h1 := Lp.coeFn_sub Φ cLp
      have h2 := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
        (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ)
        (ContinuousMap.const (AddCircle (2 * Real.pi)) (a₀ / 2))
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
      rfl
    have hc_int :
        ∫ _x : AddCircle (2 * Real.pi), a₀ / 2 = ∫ x : AddCircle (2 * Real.pi), Φ x := by
      rw [integral_const, Measure.real, AddCircle.measure_univ,
        ENNReal.toReal_ofReal Real.two_pi_pos.le, smul_eq_mul]
      dsimp only [a₀]
      field_simp [Real.pi_ne_zero]
    rw [integral_congr_ae hae, integral_sub (L1.integrable_coeFn Φ) (integrable_const _), hc_int,
      sub_self]
  have hΦ₀_best : bestL1TrigError n Φ₀ = E := by
    rw [show Φ₀ = Φ - cLp from rfl, bestL1TrigError_sub_const hn Φ (a₀ / 2), hΦ_best]
  let ℱ : C(AddCircle (2 * Real.pi), ℝ) := psiBetaIntegralC habs β Φ₀
  have hℱ_deriv : IsPsiBetaDeriv ψ β ℱ Φ₀ := isPsiBetaDeriv_psiBetaIntegralC habs β hΦ₀_mean
  have hℱ_upper : ‖ℱ - fourierPartialSum (n - 1) ℱ‖ ≤ (1 / Real.pi) * A * E :=
    (theorem2_ineq hnonneg hsum β hn hℱ_deriv).trans_eq (by rw [hΦ₀_best])
  have hℱ_lower : E * ((1 / Real.pi) * A - (2 / (n : ℝ)) * S) ≤
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ := by
    have hpt0 : |ℱ 0 - fourierPartialSum (n - 1) ℱ 0| ≤ ‖ℱ - fourierPartialSum (n - 1) ℱ‖ :=
      (Real.norm_eq_abs _).symm.trans_le ((ℱ - fourierPartialSum (n - 1) ℱ).norm_coe_le_norm 0)
    have hrepr0 :=
      sub_fourierPartialSum_eq_integral habs β hn hℱ_deriv (0 : AddCircle (2 * Real.pi))
    have horth_c :
        (∫ x : AddCircle (2 * Real.pi), (a₀ / 2) * psiBetaTailKernel ψ β n (0 - x)) = 0 :=
      integral_trigPoly_mul_psiBetaTailKernel_eq_zero habs β hn
        (const_mem_realTrigPolySubspace (n - 1) (a₀ / 2)) 0
    have hint_eq0 : (∫ x : AddCircle (2 * Real.pi), Φ₀ x * psiBetaTailKernel ψ β n (0 - x)) =
        ∫ x : AddCircle (2 * Real.pi), Φ x * psiBetaTailKernel ψ (-β) n x := by
      let Kneg : C(AddCircle (2 * Real.pi), ℝ) :=
        ⟨psiBetaTailKernel ψ (-β) n, continuous_psiBetaTailKernel habs (-β) n⟩
      have hae : (fun x : AddCircle (2 * Real.pi) ↦
            Φ₀ x * psiBetaTailKernel ψ β n (0 - x)) =ᵐ[volume]
          fun x ↦ Φ x * Kneg x - (a₀ / 2) * psiBetaTailKernel ψ β n (0 - x) := by
        have h1 := Lp.coeFn_sub Φ cLp
        have h2 := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
          (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ)
          (ContinuousMap.const (AddCircle (2 * Real.pi)) (a₀ / 2))
        filter_upwards [h1, h2] with x hx1 hx2
        have hneg : Kneg x = psiBetaTailKernel ψ β n (0 - x) := by
          change psiBetaTailKernel ψ (-β) n x = _
          rw [psiBetaTailKernel_neg_beta ψ β hn x, zero_sub]
        have hΦ₀x : Φ₀ x = Φ x - a₀ / 2 := by
          change (Φ - cLp) x = _; rw [hx1, Pi.sub_apply, hx2]; rfl
        rw [hΦ₀x, ← hneg]
        ring
      have hint1 : Integrable (fun x : AddCircle (2 * Real.pi) ↦ Φ x * Kneg x) :=
        (integrable_continuous_mul_lp_self Kneg Φ).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hint2 : Integrable
          (fun x : AddCircle (2 * Real.pi) ↦ (a₀ / 2) * psiBetaTailKernel ψ β n (0 - x)) :=
        Continuous.integrable_of_hasCompactSupport
          (continuous_const.mul ((continuous_psiBetaTailKernel habs β n).comp
            ((continuous_const (y := (0 : AddCircle (2 * Real.pi)))).sub continuous_id)))
          (.of_compactSpace _)
      rw [integral_congr_ae hae, integral_sub hint1 hint2, horth_c, sub_zero]
      rfl
    rw [hrepr0, hint_eq0, abs_mul, abs_of_nonneg (by positivity)] at hpt0
    exact hint_main.trans hpt0
  let ξ_val : ℝ := (‖ℱ - fourierPartialSum (n - 1) ℱ‖ / E - (1 / Real.pi) * A) * ((n : ℝ) / S)
  refine ⟨ℱ, Φ₀, ξ_val, hℱ_deriv, hΦ₀_best, ⟨?_, ?_⟩, ?_⟩
  · have hdiv : (1 / Real.pi) * A - (2 / (n : ℝ)) * S ≤ ‖ℱ - fourierPartialSum (n - 1) ℱ‖ / E :=
      (le_div_iff₀ hE_pos).mpr (by linarith)
    have hneg_lo :
        -(2 / (n : ℝ)) * S ≤ ‖ℱ - fourierPartialSum (n - 1) ℱ‖ / E - (1 / Real.pi) * A := by
      linarith
    have hmul : (-(2 / (n : ℝ)) * S) * ((n : ℝ) / S) ≤ ξ_val :=
      mul_le_mul_of_nonneg_right hneg_lo (div_pos hn_pos hS_pos).le
    have hsimp : (-(2 / (n : ℝ)) * S) * ((n : ℝ) / S) = -2 := by
      field_simp [hn_pos.ne', hS_pos.ne']
    linarith
  · have hdiv : ‖ℱ - fourierPartialSum (n - 1) ℱ‖ / E ≤ (1 / Real.pi) * A :=
      (div_le_iff₀ hE_pos).mpr (by linarith)
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hdiv) (div_pos hn_pos hS_pos).le
  · calc ‖ℱ - fourierPartialSum (n - 1) ℱ‖
        = ((1 / Real.pi) * A + (ξ_val / (n : ℝ)) * S) * E := by
          dsimp only [ξ_val]
          field_simp [hE_pos.ne', hn_pos.ne', hS_pos.ne', Real.pi_ne_zero]
          ring
      _ = ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
            (ξ_val / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) * bestL1TrigError n φ := by
          rfl

/-- **Theorem 2** (, `\eqref{Theorem2Ineq1}`, `\eqref{Theorem2Eq}`): combined
Lebesgue-type inequality and extremal equality under the sharp tail condition
`0 < ψ n → ∃ k, n < k ∧ 0 < ψ k`. -/
theorem theorem2 {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (htail : 0 < ψ n → ∃ k : ℕ, n < k ∧ 0 < ψ k)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    (‖f - fourierPartialSum (n - 1) f‖ ≤
      (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) * bestL1TrigError n φ) ∧
    (∃ (ℱ : C(AddCircle (2 * Real.pi), ℝ))
      (Φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (ξ : ℝ),
      IsPsiBetaDeriv ψ β ℱ Φ ∧
      bestL1TrigError n Φ = bestL1TrigError n φ ∧
      (-2 ≤ ξ ∧ ξ ≤ 0) ∧
      ‖ℱ - fourierPartialSum (n - 1) ℱ‖ =
        ((1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
          (ξ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n))) * bestL1TrigError n φ) :=
  ⟨theorem2_ineq hnonneg hsum β hn hfφ, theorem2_eq hnonneg hsum β hn htail hfφ⟩

/-! ### 3. Theorem 1 (`\eqref{Theorem1Asymp}`) -/

private lemma kolmogorovNikolskyFourier_psiBetaUnitBall_eq_kernelI2 {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) = (1 / Real.pi) * kernelI2 ψ β n := by
  have hcont_pos : Continuous (psiBetaTailKernel ψ β n) := continuous_psiBetaTailKernel habs β n
  have hcont_neg : Continuous (psiBetaTailKernel ψ (-β) n) :=
    continuous_psiBetaTailKernel habs (-β) n
  let Kpos : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β n, hcont_pos⟩
  let Kneg : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ (-β) n, hcont_neg⟩
  have hK_inf_eq : (⨅ lam : ℝ, ‖Kneg - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖) =
      kernelI2 ψ β n := by
    rw [kernelI2_eq_iInf_norm hcont_pos]
    refine iInf_congr fun lam ↦ ?_
    rw [ContinuousMap.norm_eq_iSup_norm, ContinuousMap.norm_eq_iSup_norm]
    refine le_antisymm ?_ ?_
    · refine ciSup_le fun t ↦ ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        Real.norm_eq_abs]
      change |psiBetaTailKernel ψ (-β) n t - lam| ≤ _
      rw [psiBetaTailKernel_neg_beta ψ β hn t]
      exact le_ciSup (by
        refine ⟨‖Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖, ?_⟩
        rintro _ ⟨u, rfl⟩
        exact (Kpos - ContinuousMap.const _ lam).norm_coe_le_norm u) (-t)
    · refine ciSup_le fun t ↦ ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.const_apply,
        Real.norm_eq_abs]
      have ht : psiBetaTailKernel ψ β n t = psiBetaTailKernel ψ (-β) n (-t) := by
        rw [psiBetaTailKernel_neg_beta ψ β hn (-t), neg_neg]
      rw [ht]
      exact le_ciSup (by
        refine ⟨‖Kneg - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖, ?_⟩
        rintro _ ⟨u, rfl⟩
        exact (Kneg - ContinuousMap.const _ lam).norm_coe_le_norm u) (-t)
  rw [kolmogorovNikolskyFourier_def]
  let S : Set ℝ := (fun f : C(AddCircle (2 * Real.pi), ℝ) ↦ ‖f - fourierPartialSum (n - 1) f‖) ''
    psiBetaUnitBall ψ β
  have hS_ne : S.Nonempty := ⟨_, 0, zero_mem_psiBetaUnitBall ψ β, rfl⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le hS_ne ?_
    rintro r ⟨f, hf, rfl⟩
    obtain ⟨φ, hfφ, hφ_norm⟩ := (mem_psiBetaUnitBall_iff _ _ _).mp hf
    obtain ⟨hφ_mean, _⟩ := (isPsiBetaDeriv_iff _ _ _ _).mp hfφ
    change ‖f - fourierPartialSum (n - 1) f‖ ≤ (1 / Real.pi) * kernelI2 ψ β n
    rw [ContinuousMap.norm_eq_iSup_norm]
    refine ciSup_le fun x ↦ ?_
    rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
      sub_fourierPartialSum_eq_integral habs β hn hfφ x, abs_mul, abs_of_nonneg (by positivity)]
    have hlam (lam : ℝ) : |∫ t : AddCircle (2 * Real.pi), φ t * Kpos (x - t)| ≤
        ‖Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := by
      have hint_lam : ∫ t : AddCircle (2 * Real.pi), φ t * lam = 0 := by
        rw [integral_mul_const, hφ_mean, zero_mul]
      have hint_1 : Integrable (fun t : AddCircle (2 * Real.pi) ↦ φ t * Kpos (x - t)) :=
        (integrable_continuous_mul_lp Kpos φ x).congr
          (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
      have hint_2 : Integrable (fun t : AddCircle (2 * Real.pi) ↦ φ t * lam) :=
        (L1.integrable_coeFn φ).mul_const lam
      have hsub : (∫ t : AddCircle (2 * Real.pi), φ t * Kpos (x - t)) =
          ∫ t : AddCircle (2 * Real.pi),
            (Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam) (x - t) * φ t := by
        rw [← sub_zero (∫ t, φ t * Kpos (x - t)), ← hint_lam, ← integral_sub hint_1 hint_2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [ContinuousMap.sub_apply, ContinuousMap.const_apply]
        ring
      rw [hsub]
      calc |∫ t, (Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam) (x - t) * φ t|
          ≤ ‖Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ * ‖φ‖ :=
            norm_integral_mul_kernel_le _ φ x
        _ ≤ ‖Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ * 1 :=
            mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
        _ = ‖Kpos - ContinuousMap.const (AddCircle (2 * Real.pi)) lam‖ := mul_one _
    have hiInf : |∫ t : AddCircle (2 * Real.pi), φ t * Kpos (x - t)| ≤ kernelI2 ψ β n := by
      rw [kernelI2_eq_iInf_norm hcont_pos]
      exact le_ciInf hlam
    exact mul_le_mul_of_nonneg_left hiInf (by positivity)
  · have hS_bdd : BddAbove S := by
      refine ⟨(1 / Real.pi) * ‖Kpos‖, ?_⟩
      rintro r ⟨f, hf, rfl⟩
      obtain ⟨φ, hfφ, hφ_norm⟩ := (mem_psiBetaUnitBall_iff _ _ _).mp hf
      calc ‖f - fourierPartialSum (n - 1) f‖
          ≤ (1 / Real.pi) * kernelI1 ψ β n * bestL1TrigError n φ :=
            norm_sub_fourierPartialSum_le_kernelI1_mul_bestL1TrigError habs β hn hfφ
        _ ≤ (1 / Real.pi) * kernelI1 ψ β n * ‖φ‖ :=
            mul_le_mul_of_nonneg_left (bestL1TrigError_le_norm n φ)
              (mul_nonneg (by positivity) (kernelI1_nonneg ψ β n))
        _ ≤ (1 / Real.pi) * kernelI1 ψ β n * 1 :=
            mul_le_mul_of_nonneg_left hφ_norm (mul_nonneg (by positivity) (kernelI1_nonneg ψ β n))
        _ = (1 / Real.pi) * ‖Kpos‖ := by rw [mul_one, kernelI1_eq_norm hcont_pos]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ε' : ℝ := ε * Real.pi
    have hε' : 0 < ε' := mul_pos hε Real.pi_pos
    obtain ⟨φ, hφ_mean, hφ_norm, hge⟩ := exists_unitBall_zeroMean_integral_ge Kneg hε'
    let g : C(AddCircle (2 * Real.pi), ℝ) := psiBetaIntegralC habs β φ
    have hg_mem : g ∈ psiBetaUnitBall ψ β :=
      psiBetaIntegralC_mem_psiBetaUnitBall habs β hφ_mean hφ_norm
    have hg_deriv : IsPsiBetaDeriv ψ β g φ := isPsiBetaDeriv_psiBetaIntegralC habs β hφ_mean
    have hpt0 : (1 / Real.pi) * (kernelI2 ψ β n - ε') ≤ ‖g - fourierPartialSum (n - 1) g‖ := by
      have h1 : |g 0 - fourierPartialSum (n - 1) g 0| ≤ ‖g - fourierPartialSum (n - 1) g‖ :=
        (Real.norm_eq_abs _).symm.trans_le ((g - fourierPartialSum (n - 1) g).norm_coe_le_norm 0)
      rw [sub_fourierPartialSum_eq_integral habs β hn hg_deriv (0 : AddCircle (2 * Real.pi))] at h1
      have heq_int : (∫ t : AddCircle (2 * Real.pi), φ t * psiBetaTailKernel ψ β n (0 - t)) =
          ∫ t : AddCircle (2 * Real.pi), Kneg t * φ t := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        change φ t * psiBetaTailKernel ψ β n (0 - t) = psiBetaTailKernel ψ (-β) n t * φ t
        rw [psiBetaTailKernel_neg_beta ψ β hn t, zero_sub, mul_comm]
      rw [heq_int] at h1
      have hge' : kernelI2 ψ β n - ε' ≤ ∫ t : AddCircle (2 * Real.pi), Kneg t * φ t := by
        linarith [hK_inf_eq]
      calc (1 / Real.pi) * (kernelI2 ψ β n - ε')
          ≤ (1 / Real.pi) * |∫ t : AddCircle (2 * Real.pi), Kneg t * φ t| := by
            exact mul_le_mul_of_nonneg_left (hge'.trans (le_abs_self _)) (by positivity)
        _ = |(1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), Kneg t * φ t| := by
            conv_lhs =>
              rw [← abs_of_nonneg (show (0 : ℝ) ≤ 1 / Real.pi by positivity), ← abs_mul]
        _ ≤ ‖g - fourierPartialSum (n - 1) g‖ := h1
    have hsup_ge : ‖g - fourierPartialSum (n - 1) g‖ ≤ sSup S :=
      le_csSup hS_bdd ⟨g, hg_mem, rfl⟩
    have hcalc : (1 / Real.pi) * (kernelI2 ψ β n - ε') + ε = (1 / Real.pi) * kernelI2 ψ β n := by
      dsimp only [ε']
      field_simp [Real.pi_ne_zero]
      ring
    linarith

/-- **Theorem 1** (, `\eqref{Theorem1Asymp}`):
for `ψ(k) ≥ 0`, `∑' k, k * ψ k < ∞`, `β ∈ ℝ`, and `1 ≤ n`,
`kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
  (1 / π) * ∑' k, ψ (k + n) + (Θ₂ / n) * ∑' k, k * ψ (k + n)`
with `-1 ≤ Θ₂ ≤ 0`. -/
theorem theorem1 {ψ : ℕ → ℝ} (hnonneg : ∀ k : ℕ, 1 ≤ k → 0 ≤ ψ k)
    (hsum : Summable fun k : ℕ ↦ (k : ℝ) * ψ k) (β : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∃ Θ₂ : ℝ, (-1 ≤ Θ₂ ∧ Θ₂ ≤ 0) ∧
      kolmogorovNikolskyFourier n (psiBetaUnitBall ψ β) =
        (1 / Real.pi) * (∑' k : ℕ, ψ (k + n)) +
          (Θ₂ / (n : ℝ)) * (∑' k : ℕ, (k : ℝ) * ψ (k + n)) := by
  have habs : Summable fun k : ℕ ↦ |ψ k| := summable_abs_of_nat_mul_summable hnonneg hsum
  obtain ⟨Θ₂, hΘ₂, hI2⟩ := (lemma_norm hnonneg hsum hn β).2.1
  refine ⟨Θ₂, hΘ₂, ?_⟩
  rw [kolmogorovNikolskyFourier_psiBetaUnitBall_eq_kernelI2 habs β hn, hI2]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

end

end

end Papers.arxiv_2301_02017
