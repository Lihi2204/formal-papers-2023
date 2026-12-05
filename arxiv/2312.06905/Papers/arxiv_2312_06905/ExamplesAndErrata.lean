module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Roumaissae Eljazzar, Mohamed
   Rossafi, "Continuous biframes in Hilbert Spaces", arXiv:2312.06905,
   https://arxiv.org/abs/2312.06905. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2312_06905.OperatorCalculus

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Concrete Examples, Non-Vacuity Witnesses, and Source Discrepancy Counterexamples

This module provides intended-domain joint non-vacuity witnesses for continuous biframes,
`b`-Riesz bases, and `g`-duals on infinite-dimensional `ℓ²(ℕ; ℂ)` and on `ℂ²` over `[0, 1]` with
Lebesgue measure, formalizes Example 3.9, and constructs compiling counterexamples for the five
source discrepancies in `arXiv:2312.06905`.

## Main declarations

* `Papers.arxiv_2312_06905.exists_infDim_continuousBiframe_and_bRieszBasis`: infinite-dimensional
  `ℓ²(ℕ; ℂ)` joint witness for continuous biframes, `b`-Riesz bases, and `g`-duals.
* `Papers.arxiv_2312_06905.exists_lebesgue_continuousBiframe`: continuous non-constant Lebesgue
  biframe witness on `ℂ²` over `[0, 1]`.
* `Papers.arxiv_2312_06905.example_3_9_positive_non_selfAdjoint`: positive non-self-adjoint
  operator on `ℝ²` (`Example 3.9`).
* `Papers.arxiv_2312_06905.example_3_3_counterexample`: disproof of the biframe lower bound in
  `Example 3.3` (`main.tex:174-190`).
* `Papers.arxiv_2312_06905.example_3_6_counterexample`: disproof of the biframe lower bound on
  diagonal `2 × 2` complex matrices in `Example 3.6` (`main.tex:266-292`).
* `Papers.arxiv_2312_06905.theorem_3_10_counterexample`: zero-operator counterexample showing
  positivity and boundedness of `𝒯_{Ξ,Φ}` do not imply a continuous biframe without invertibility
  (`Theorem 3.10` / `t8`, `main.tex:346-348`).
* `Papers.arxiv_2312_06905.corollary_3_14_missing_duality_counterexample`,
  `Papers.arxiv_2312_06905.corollary_3_14_dual_not_biorthogonal_counterexample`: counterexamples
  to the missing duality hypothesis and equivalence of dual vs. biorthogonal frames in
  `Corollary 3.14` (`c13`, `main.tex:450-457`).
* `Papers.arxiv_2312_06905.example_3_26_counterexample`: disproof of the biframe claim in
  `Example 3.26` (`main.tex:681-687`).

## Source correspondence

* `main.tex` Section 3 (`Example 3.3`, `Example 3.6`, `Example 3.9`, `Theorem 3.10` / `t8`,
  `Corollary 3.14` / `c13`, `Example 3.26`).

## Formalization Notes

* `Example 3.3`: `∫_0^1 ⟪(x, y), (0, ω)⟫ ⟪(ω, 1), (x, y)⟫ dω = (1/3) x y + (1/2) y^2`, which
  vanishes at `(1, 0) ≠ 0`, so `(Ξ, Φ)` is not a continuous biframe.
* `Example 3.6`: at `M = diag(1, -2) ≠ 0`, `⟪M, Ξ(ω)⟫ = 0` for all `ω ∈ [0, 1]`, so `(Ξ, Φ)` is
  not a continuous biframe.
* `Theorem 3.10` (`t8`): for `Ξ ≡ 0, Φ ≡ 0`, `𝒯_{Ξ,Φ} = 0` is positive and bounded, yet `(Ξ, Φ)`
  is not a continuous biframe; invertibility (strict positivity) is required.
* `Corollary 3.14` (`c13`): `U ∘ S* = I` does not yield a Parseval biframe `(S Ξ, U Φ)` unless
  `(Ξ, Φ)` are dual frames, and dual frames need not be biorthogonal (`[1/√2, 1/2, 1/2]` in `ℂ`).
* `Example 3.26`: at `(0, 1)`, the biframe quadratic form evaluates to `-√3 < 0`.
-/

public section

namespace Papers.arxiv_2312_06905

open MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace NNReal

section NonVacuityWitnesses

private lemma hilbertBasis_scaled_bessel {Ω H : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis Ω ℂ H) {a : ℝ} (ha : 0 < a) :
    IsContinuousBessel ℂ (Measure.count : Measure Ω) (fun ω ↦ ((a : ℝ) : ℂ) • e ω) := by
  have he := HilbertBasis.isContinuousBessel_count e
  rw [isContinuousBessel_def, isWeaklyMeasurable_def] at he ⊢
  rcases he with ⟨_, D, hD, hbound⟩
  refine ⟨fun ξ ↦ Measurable.of_discrete, a ^ 2 * D, by positivity, fun ξ ↦ ?_⟩
  rcases hbound ξ with ⟨hint, hle⟩
  have heq : (fun ω ↦ ‖⟪ξ, ((a : ℝ) : ℂ) • e ω⟫_ℂ‖ ^ 2) =
      fun ω ↦ a ^ 2 * ‖⟪ξ, e ω⟫_ℂ‖ ^ 2 := by
    ext ω
    simp only [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
    ring
  refine ⟨?_, ?_⟩
  · rw [heq]; exact hint.const_mul (a ^ 2)
  · rw [heq, integral_const_mul]
    calc a ^ 2 * ∫ ω, ‖⟪ξ, e ω⟫_ℂ‖ ^ 2 ∂Measure.count
        ≤ a ^ 2 * (D * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left hle (sq_nonneg a)
      _ = (a ^ 2 * D) * ‖ξ‖ ^ 2 := by ring

private lemma hilbertBasis_scaled_biframe {Ω H : Type*} [MeasurableSpace Ω] [Countable Ω]
    [MeasurableSingletonClass Ω] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (e : HilbertBasis Ω ℂ H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsContinuousBiframe ℂ (Measure.count : Measure Ω)
      (fun ω ↦ ((a : ℝ) : ℂ) • e ω) (fun ω ↦ ((b : ℝ) : ℂ) • e ω) := by
  have hB₁ := hilbertBasis_scaled_bessel e ha
  have hB₂ := hilbertBasis_scaled_bessel e hb
  have hform := hasBoundedBiframeForm_of_isContinuousBessel hB₁ hB₂
  rw [hasBoundedBiframeForm_def] at hform
  rcases hform with ⟨_, _, hform_bound⟩
  rw [isContinuousBiframe_def, isWeaklyMeasurable_def, isWeaklyMeasurable_def]
  refine ⟨fun ξ ↦ Measurable.of_discrete, fun ξ ↦ Measurable.of_discrete,
    a * b, a * b, mul_pos ha hb, mul_pos ha hb, fun ξ ↦ ?_⟩
  have hint := (hform_bound ξ ξ).1
  refine ⟨hint, (a * b) * ‖ξ‖ ^ 2, ?_, le_rfl, le_rfl⟩
  rw [integral_countable hint]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have heq : (fun ω ↦ ⟪ξ, ((a : ℝ) : ℂ) • e ω⟫_ℂ * ⟪((b : ℝ) : ℂ) • e ω, ξ⟫_ℂ) =
      fun ω ↦ ((a * b : ℝ) : ℂ) * (⟪ξ, e ω⟫_ℂ * ⟪e ω, ξ⟫_ℂ) := by
    ext ω
    simp only [inner_smul_right, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [heq, tsum_mul_left, e.tsum_inner_mul_inner ξ ξ, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Intended-domain joint non-vacuity witness on the infinite-dimensional complex Hilbert space
`ℓ²(ℕ; ℂ)`: `(Ξ, Φ)` with `Ξ n = 2 • e n` and `Φ n = 3 • e n` is a continuous biframe with
respect to counting measure, both `Ξ` and `Φ` are continuous biframe-Riesz bases, and `Φ` is a
`g`-dual frame of `Ξ`. -/
theorem exists_infDim_continuousBiframe_and_bRieszBasis :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e : HilbertBasis ℕ ℂ H := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
    let Ξ : ℕ → H := fun n ↦ (2 : ℂ) • e n
    let Φ : ℕ → H := fun n ↦ (3 : ℂ) • e n
    ¬ FiniteDimensional ℂ H ∧
    IsContinuousBiframe ℂ (Measure.count : Measure ℕ) Ξ Φ ∧
    IsContinuousBiframeRieszBasis ℂ Ξ ∧
    IsContinuousBiframeRieszBasis ℂ Φ ∧
    IsGDualContinuousFrame ℂ (Measure.count : Measure ℕ) Ξ Φ := by
  intro H e Ξ Φ
  have hinf : ¬ FiniteDimensional ℂ H := fun _ ↦
    @not_finite ℕ _ e.orthonormal.linearIndependent.finite_of_isNoetherian
  have hΞ_eq : Ξ = fun n ↦ ((2 : ℝ) : ℂ) • e n := by ext n; norm_num [Ξ]
  have hΦ_eq : Φ = fun n ↦ ((3 : ℝ) : ℂ) • e n := by ext n; norm_num [Φ]
  have he_eq : (⇑e : ℕ → H) = fun n ↦ ((1 : ℝ) : ℂ) • e n := by ext n; simp
  have hbf : IsContinuousBiframe ℂ (Measure.count : Measure ℕ) Ξ Φ := by
    rw [hΞ_eq, hΦ_eq]
    exact hilbertBasis_scaled_biframe e (by norm_num) (by norm_num)
  have hbR₁ : IsContinuousBiframeRieszBasis ℂ Ξ := by
    rw [isContinuousBiframeRieszBasis_def]
    refine ⟨e, ?_⟩
    rw [mem_biframeOrthonormalOrbit_def, he_eq, hΞ_eq]
    exact hilbertBasis_scaled_biframe e zero_lt_one (by norm_num)
  have hbR₂ : IsContinuousBiframeRieszBasis ℂ Φ := by
    rw [isContinuousBiframeRieszBasis_def]
    refine ⟨e, ?_⟩
    rw [mem_biframeOrthonormalOrbit_def, he_eq, hΦ_eq]
    exact hilbertBasis_scaled_biframe e zero_lt_one (by norm_num)
  have hB₁ : IsContinuousBessel ℂ (Measure.count : Measure ℕ) Ξ := by
    rw [hΞ_eq]; exact hilbertBasis_scaled_bessel e (by norm_num)
  have hB₂ : IsContinuousBessel ℂ (Measure.count : Measure ℕ) Φ := by
    rw [hΦ_eq]; exact hilbertBasis_scaled_bessel e (by norm_num)
  have hgdual : IsGDualContinuousFrame ℂ (Measure.count : Measure ℕ) Ξ Φ := by
    rw [isGDualContinuousFrame_def]
    refine ⟨hB₁, hB₂, ((6 : ℝ)⁻¹ : ℂ) • (1 : H →L[ℂ] H), ?_, fun ξ η ↦ ?_⟩
    · refine ⟨⟨((6 : ℝ)⁻¹ : ℂ) • (1 : H →L[ℂ] H), (6 : ℂ) • (1 : H →L[ℂ] H), ?_, ?_⟩, rfl⟩
      · ext x; simp [smul_smul]
      · ext x; simp [smul_smul]
    · simp only [smul_apply, one_apply_eq_self]
      have hform := hasBoundedBiframeForm_of_isContinuousBessel hB₂ hB₁
      rw [hasBoundedBiframeForm_def] at hform
      rcases hform with ⟨_, _, hform_bound⟩
      have hint0 := (hform_bound (((6 : ℝ)⁻¹ : ℂ) • ξ) η).1
      rw [integral_countable hint0]
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      have heq : (fun n ↦ ⟪((6 : ℝ)⁻¹ : ℂ) • ξ, Φ n⟫_ℂ * ⟪Ξ n, η⟫_ℂ) =
          fun n ↦ ⟪ξ, e n⟫_ℂ * ⟪e n, η⟫_ℂ := by
        ext n
        simp only [Ξ, Φ, inner_smul_left, inner_smul_right,
          map_inv₀, Complex.conj_ofReal, map_ofNat]
        norm_num
        ring
      rw [heq, e.tsum_inner_mul_inner ξ η]
  exact ⟨hinf, hbf, hbR₁, hbR₂, hgdual⟩

private lemma intervalIntegral_quadratic_unit (a₀ a₁ a₂ : ℝ) :
    ∫ ω in (0 : ℝ)..1, (a₀ + a₁ * ω + a₂ * ω ^ 2) = a₀ + a₁ / 2 + a₂ / 3 := by
  have hi₀ : IntervalIntegrable (fun _ : ℝ ↦ a₀) volume 0 1 := intervalIntegrable_const
  have hi₁ : IntervalIntegrable (fun ω : ℝ ↦ a₁ * ω) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hi₂ : IntervalIntegrable (fun ω : ℝ ↦ a₂ * ω ^ 2) volume 0 1 :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
    intervalIntegral.integral_add hi₀ hi₁,
    intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  norm_num
  ring

/-- Non-constant continuous biframe witness on `ℂ²` (`EuclideanSpace ℂ (Fin 2)`) with respect to
Lebesgue measure restricted to `[0, 1]`. -/
theorem exists_lebesgue_continuousBiframe :
    ∃ Ξ Φ : ℝ → EuclideanSpace ℂ (Fin 2),
      Continuous Ξ ∧ Continuous Φ ∧ Ξ 0 ≠ Ξ 1 ∧
      IsContinuousBiframe ℂ (volume.restrict (Set.Icc (0 : ℝ) 1)) Ξ Φ := by
  let Ξ : ℝ → EuclideanSpace ℂ (Fin 2) := fun ω ↦ !₂[(1 : ℂ), (ω : ℂ)]
  have hcont : Continuous Ξ := by
    exact (PiLp.homeomorph 2 (fun _ : Fin 2 ↦ ℂ)).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)
  have hne : Ξ 0 ≠ Ξ 1 := by
    intro h
    have h1 : Ξ 0 1 = Ξ 1 1 := congrFun (congrArg WithLp.ofLp h) 1
    simp [Ξ] at h1
  refine ⟨Ξ, Ξ, hcont, hcont, hne, ?_⟩
  rw [isContinuousBiframe_def, isWeaklyMeasurable_def]
  refine ⟨fun v ↦ (continuous_const.inner hcont).measurable,
    fun v ↦ (continuous_const.inner hcont).measurable,
    1 / 30, 2, by norm_num, by norm_num, fun v ↦ ?_⟩
  have hprod_eq : (fun ω : ℝ ↦ ⟪v, Ξ ω⟫_ℂ * ⟪Ξ ω, v⟫_ℂ) =
      fun ω : ℝ ↦ ((‖⟪v, Ξ ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext ω
    rw [← inner_conj_symm (Ξ ω) v, RCLike.mul_conj]
    norm_cast
  have hcont_norm : Continuous (fun ω : ℝ ↦ ‖⟪v, Ξ ω⟫_ℂ‖ ^ 2) :=
    ((continuous_const.inner hcont).norm).pow 2
  have hint_real : Integrable (fun ω : ℝ ↦ ‖⟪v, Ξ ω⟫_ℂ‖ ^ 2)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    hcont_norm.integrableOn_Icc
  have hint : Integrable (fun ω : ℝ ↦ ⟪v, Ξ ω⟫_ℂ * ⟪Ξ ω, v⟫_ℂ)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [hprod_eq]
    exact Complex.ofRealCLM.integrable_comp hint_real
  let x : ℂ := v 0
  let y : ℂ := v 1
  let a₀ : ℝ := x.re ^ 2 + x.im ^ 2
  let a₁ : ℝ := 2 * (x.re * y.re + x.im * y.im)
  let a₂ : ℝ := y.re ^ 2 + y.im ^ 2
  have hquad : ∀ ω : ℝ, ‖⟪v, Ξ ω⟫_ℂ‖ ^ 2 = a₀ + a₁ * ω + a₂ * ω ^ 2 := by
    intro ω
    have hinner : ⟪v, Ξ ω⟫_ℂ = starRingEnd ℂ x + starRingEnd ℂ y * (ω : ℂ) := by
      simp [Ξ, x, y, PiLp.inner_apply, Fin.sum_univ_two]
      ring
    have hconj_norm : ‖starRingEnd ℂ x + starRingEnd ℂ y * (ω : ℂ)‖ ^ 2 =
        Complex.normSq (x + y * (ω : ℂ)) := by
      have hc : starRingEnd ℂ x + starRingEnd ℂ y * (ω : ℂ) =
          starRingEnd ℂ (x + y * (ω : ℂ)) := by
        simp [map_add, map_mul, Complex.conj_ofReal]
      rw [hc, Complex.norm_conj, Complex.normSq_eq_norm_sq]
    rw [hinner, hconj_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, a₀, a₁, a₂]
    ring
  have hint_val : ∫ ω, ‖⟪v, Ξ ω⟫_ℂ‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) =
      a₀ + a₁ / 2 + a₂ / 3 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hquad]
    exact intervalIntegral_quadratic_unit a₀ a₁ a₂
  have hv_norm : ‖v‖ ^ 2 = a₀ + a₂ := by
    have h1 : ‖v‖ ^ 2 = ∑ i : Fin 2, ‖v i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [h1, Fin.sum_univ_two]
    change ‖x‖ ^ 2 + ‖y‖ ^ 2 = a₀ + a₂
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [a₀, a₂]; ring
  refine ⟨hint, ∫ ω, ‖⟪v, Ξ ω⟫_ℂ‖ ^ 2 ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), ?_, ?_, ?_⟩
  · rw [hprod_eq, integral_complex_ofReal]
    rfl
  · rw [hint_val, hv_norm]
    have hs1 := sq_nonneg (5 * x.re + 3 * y.re)
    have hs2 := sq_nonneg (5 * x.im + 3 * y.im)
    have hs3 := sq_nonneg x.re
    have hs4 := sq_nonneg x.im
    dsimp only [a₀, a₁, a₂]
    linarith
  · rw [hint_val, hv_norm]
    have hs1 := sq_nonneg (x.re - 3 * y.re)
    have hs2 := sq_nonneg (x.im - 3 * y.im)
    have hs3 := sq_nonneg x.re
    have hs4 := sq_nonneg x.im
    have hs5 := sq_nonneg y.re
    have hs6 := sq_nonneg y.im
    dsimp only [a₀, a₁, a₂]
    linarith

end NonVacuityWitnesses

section Example39

/-- **Example 3.9** (`main.tex:334-340`): on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), the operator `N`
given by the matrix `[[2, 1], [3, 4]]` satisfies `⟪N v, v⟫_ℝ > 0` for all `v ≠ 0`, yet `N` is
not self-adjoint. -/
theorem example_3_9_positive_non_selfAdjoint :
    ∃ N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
      N !₂[1, 0] = !₂[2, 3] ∧ N !₂[0, 1] = !₂[1, 4] ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < ⟪N v, v⟫_ℝ) ∧
      ¬ IsSelfAdjoint N := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 3, 4]
  let N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) A
  have hN_apply : ∀ (v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2),
      N v i = ∑ j : Fin 2, A i j * v j := by
    intro v i
    have h1 : N v = Matrix.toEuclideanLin A v :=
      DFunLike.congr_fun (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin A) v
    rw [h1]
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
  have hcol0 : N !₂[1, 0] = !₂[2, 3] := by
    ext i; fin_cases i <;> simp [hN_apply, A, Fin.sum_univ_two]
  have hcol1 : N !₂[0, 1] = !₂[1, 4] := by
    ext i; fin_cases i <;> simp [hN_apply, A, Fin.sum_univ_two]
  refine ⟨N, hcol0, hcol1, fun v hv ↦ ?_, fun hsa ↦ ?_⟩
  · have hquad : ⟪N v, v⟫_ℝ = 2 * (v 0 + v 1) ^ 2 + 2 * v 1 ^ 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [RCLike.inner_apply, conj_trivial, hN_apply, A, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hquad]
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i; fin_cases i <;> simp [h0, hv1]
      have hsq : 0 < (v 0 + v 1) ^ 2 := by
        rw [hv1, add_zero]
        exact sq_pos_of_ne_zero hv0
      nlinarith [sq_nonneg (v 1)]
    · have hsq : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
      nlinarith [sq_nonneg (v 0 + v 1)]
  · have hadj : N.adjoint = N := hsa.adjoint_eq
    have h1 : ⟪N !₂[1, 0], !₂[0, 1]⟫_ℝ = ⟪!₂[1, 0], N !₂[0, 1]⟫_ℝ := by
      rw [← adjoint_inner_left, hadj]
    rw [hcol0, hcol1] at h1
    simp [PiLp.inner_apply, Fin.sum_univ_two] at h1

end Example39

section SourceErrata

/-- **Source Erratum 1 (`Example 3.3`, `main.tex:174-190`)**: for `Ξ ω = (0, ω)` and
`Φ ω = (ω, 1)` on `[0, 1]`, the biframe integral equals `(1/3) v₀ v₁ + (1/2) v₁²`, which vanishes
at `(1, 0) ≠ 0`, refuting the claimed lower bound `(x² + y²)/3`. -/
theorem example_3_3_counterexample :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ξ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ !₂[(0 : ℝ), ω]
    let Φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ !₂[ω, (1 : ℝ)]
    (∀ v : EuclideanSpace ℝ (Fin 2),
      ∫ ω, ⟪v, Ξ ω⟫_ℝ * ⟪Φ ω, v⟫_ℝ ∂μ = (1 / 3 : ℝ) * (v 0 * v 1) + (1 / 2 : ℝ) * v 1 ^ 2) ∧
    ¬ IsContinuousBiframe ℝ μ Ξ Φ := by
  intro μ Ξ Φ
  have hformula : ∀ v : EuclideanSpace ℝ (Fin 2),
      ∫ ω, ⟪v, Ξ ω⟫_ℝ * ⟪Φ ω, v⟫_ℝ ∂μ = (1 / 3 : ℝ) * (v 0 * v 1) + (1 / 2 : ℝ) * v 1 ^ 2 := by
    intro v
    have hpt : ∀ ω : ℝ,
        ⟪v, Ξ ω⟫_ℝ * ⟪Φ ω, v⟫_ℝ = 0 + (v 1 ^ 2) * ω + (v 0 * v 1) * ω ^ 2 := by
      intro ω
      simp only [Ξ, Φ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp_rw [hpt]
    rw [intervalIntegral_quadratic_unit]
    ring
  refine ⟨hformula, fun hbf ↦ ?_⟩
  rw [isContinuousBiframe_def] at hbf
  rcases hbf with ⟨_, _, C, _, hC, _, hbound⟩
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(1 : ℝ), 0]
  rcases hbound v₀ with ⟨_, r, hr, hlow, _⟩
  rw [hformula v₀] at hr
  have hv₀_norm : ‖v₀‖ ^ 2 = 1 := by
    have h1 : ‖v₀‖ ^ 2 = ∑ i : Fin 2, ‖v₀ i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [h1, Fin.sum_univ_two]
    simp [v₀]
  have hr0 : r = 0 := by
    dsimp only [v₀] at hr
    norm_num at hr
    exact hr
  rw [hr0, hv₀_norm] at hlow
  linarith

/-- **Source Erratum 2 (`Example 3.6`, `main.tex:266-292`)**: on `ℂ²` (isometric to diagonal
`2 × 2` complex matrices with Hilbert–Schmidt inner product), for `Ξ ω = (ω, ω / 2)` and
`Φ ω = (2 ω, ω)` over `[0, 1]`, the nonzero vector `M = (1, -2)` has `⟪M, Ξ ω⟫_ℂ = 0` for all
`ω`, refuting the claimed lower biframe bound `1 / 2`. -/
theorem example_3_6_counterexample :
    let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let Ξ : ℝ → EuclideanSpace ℂ (Fin 2) := fun ω ↦ !₂[(ω : ℂ), ((ω / 2 : ℝ) : ℂ)]
    let Φ : ℝ → EuclideanSpace ℂ (Fin 2) := fun ω ↦ !₂[((2 * ω : ℝ) : ℂ), (ω : ℂ)]
    let M : EuclideanSpace ℂ (Fin 2) := !₂[(1 : ℂ), (-2 : ℂ)]
    M ≠ 0 ∧ (∀ ω : ℝ, ⟪M, Ξ ω⟫_ℂ * ⟪Φ ω, M⟫_ℂ = 0) ∧ ¬ IsContinuousBiframe ℂ μ Ξ Φ := by
  intro μ Ξ Φ M
  have hM0 : M ≠ 0 := by
    intro h
    have h0 : M 0 = (0 : EuclideanSpace ℂ (Fin 2)) 0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [M] at h0
  have horth : ∀ ω : ℝ, ⟪M, Ξ ω⟫_ℂ * ⟪Φ ω, M⟫_ℂ = 0 := by
    intro ω
    have h1 : ⟪M, Ξ ω⟫_ℂ = 0 := by
      simp only [M, Ξ, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_neg, Complex.conj_ofNat,
        Complex.ofReal_div, Complex.ofReal_ofNat]
      ring
    rw [h1, zero_mul]
  refine ⟨hM0, horth, fun hbf ↦ ?_⟩
  rw [isContinuousBiframe_def] at hbf
  rcases hbf with ⟨_, _, C, _, hC, _, hbound⟩
  rcases hbound M with ⟨_, r, hr, hlow, _⟩
  have hint0 : ∫ ω, ⟪M, Ξ ω⟫_ℂ * ⟪Φ ω, M⟫_ℂ ∂μ = 0 := by
    simp_rw [horth]
    simp
  rw [hint0] at hr
  have hr0 : r = 0 := Complex.ofReal_eq_zero.mp hr
  have hMnorm : 0 < ‖M‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hM0)
  rw [hr0] at hlow
  nlinarith

/-- **Source Erratum 3 (`Theorem 3.10` / `t8`, `main.tex:346-348`)**: for `Ξ ≡ 0` and `Φ ≡ 0`
on `ℂ`, `biframeOperator ℂ Measure.count Ξ Φ = 0` is positive and bounded, yet `(Ξ, Φ)` is not a
continuous biframe; invertibility (`IsStrictlyPositive`) is essential. -/
theorem theorem_3_10_counterexample :
    let Ξ : Unit → ℂ := fun _ ↦ 0
    let Φ : Unit → ℂ := fun _ ↦ 0
    HasBoundedBiframeForm ℂ (Measure.count : Measure Unit) Ξ Φ ∧
    (biframeOperator ℂ (Measure.count : Measure Unit) Ξ Φ).IsPositive ∧
    ¬ IsContinuousBiframe ℂ (Measure.count : Measure Unit) Ξ Φ := by
  intro Ξ Φ
  have hop := biframeOperator_eq_of_inner_eq (μ := (Measure.count : Measure Unit))
    (Ξ := Ξ) (Φ := Φ) (0 : ℂ →L[ℂ] ℂ)
    (fun _ _ ↦ by simp [Ξ, Φ])
    (fun _ _ ↦ by simp [Ξ, Φ])
  refine ⟨hop.1, ?_, fun hbf ↦ ?_⟩
  · rw [hop.2]
    exact nonneg_iff_isPositive.mp le_rfl
  · rw [isContinuousBiframe_def] at hbf
    rcases hbf with ⟨_, _, C, _, hC, _, hbound⟩
    rcases hbound (1 : ℂ) with ⟨_, r, hr, hlow, _⟩
    have hint0 : ∫ ω, ⟪(1 : ℂ), Ξ ω⟫_ℂ * ⟪Φ ω, (1 : ℂ)⟫_ℂ ∂(Measure.count : Measure Unit) = 0 := by
      simp [Ξ, Φ]
    rw [hint0] at hr
    have hr0 : r = 0 := Complex.ofReal_eq_zero.mp hr
    have h1norm : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    rw [hr0, h1norm, mul_one] at hlow
    linarith

/-- **Source Erratum 4a (`Corollary 3.14` / `c13`, `main.tex:450-457`)**: taking `Ξ ≡ 0, Φ ≡ 0`
on `ℂ` and `S = U = 1` satisfies `U ∘L S.adjoint = 1`, yet `(S Ξ, U Φ)` is not a Parseval
continuous biframe without the missing duality hypothesis on `(Ξ, Φ)`. -/
theorem corollary_3_14_missing_duality_counterexample :
    let Ξ : Unit → ℂ := fun _ ↦ 0
    let Φ : Unit → ℂ := fun _ ↦ 0
    let S : ℂ →L[ℂ] ℂ := 1
    let U : ℂ →L[ℂ] ℂ := 1
    U ∘L S.adjoint = 1 ∧
    ¬ IsParsevalContinuousBiframe ℂ (Measure.count : Measure Unit)
      (fun ω ↦ S (Ξ ω)) (fun ω ↦ U (Φ ω)) := by
  intro Ξ Φ S U
  refine ⟨?_, fun hp ↦ ?_⟩
  · dsimp only [S, U]
    rw [ContinuousLinearMap.adjoint_one]
    exact one_mul 1
  · rw [isParsevalContinuousBiframe_def] at hp
    rcases hp with ⟨_, _, hparseval⟩
    have h1 := (hparseval (1 : ℂ)).2
    simp [Ξ, Φ, S, U] at h1

private lemma complex_inner_mul_inner_ofReal (c : ℝ) (ξ η : ℂ) :
    ⟪ξ, (c : ℂ)⟫_ℂ * ⟪(c : ℂ), η⟫_ℂ = ((c ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ξ * η) := by
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

/-- **Source Erratum 4b (`Corollary 3.14` / `c13`, `main.tex:450-457`)**: on `ℂ` with index set
`Fin 3`, the Parseval frame `Ξ = [1/√2, 1/2, 1/2]` is self-dual (`IsDualContinuousFrame`), yet
not biorthogonal (`⟪Ξ 0, Ξ 0⟫_ℂ = 1/2 ≠ 1`). -/
theorem corollary_3_14_dual_not_biorthogonal_counterexample :
    let Ξ : Fin 3 → ℂ := ![((Real.sqrt 2)⁻¹ : ℂ), (1 / 2 : ℂ), (1 / 2 : ℂ)]
    IsDualContinuousFrame ℂ (Measure.count : Measure (Fin 3)) Ξ Ξ ∧
    ¬ IsBiorthogonal ℂ Ξ Ξ := by
  intro Ξ
  have hsq_sum : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hΞ0 : Ξ 0 = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp [Ξ, Complex.ofReal_inv]
  have hΞ1 : Ξ 1 = ((1 / 2 : ℝ) : ℂ) := by
    simp [Ξ]
  have hΞ2 : Ξ 2 = ((1 / 2 : ℝ) : ℂ) := by
    simp [Ξ]
  have hB : IsContinuousBessel ℂ (Measure.count : Measure (Fin 3)) Ξ := by
    rw [isContinuousBessel_def, isWeaklyMeasurable_def]
    refine ⟨fun _ ↦ Measurable.of_discrete, 1, zero_lt_one, fun ξ ↦ ?_⟩
    have hint : Integrable (fun ω : Fin 3 ↦ ‖⟪ξ, Ξ ω⟫_ℂ‖ ^ 2) Measure.count :=
      Integrable.of_finite
    refine ⟨hint, ?_⟩
    rw [MeasureTheory.integral_fintype hint]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fin.sum_univ_three]
    have h0 : ‖⟪ξ, Ξ 0⟫_ℂ‖ ^ 2 = ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
      have hinner : ⟪ξ, Ξ 0⟫_ℂ = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ ξ := by
        rw [hΞ0, RCLike.inner_apply, mul_comm]
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Complex.norm_conj]
      ring
    have h1 : ‖⟪ξ, Ξ 1⟫_ℂ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
      have hinner : ⟪ξ, Ξ 1⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ ξ := by
        rw [hΞ1, RCLike.inner_apply, mul_comm]
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Complex.norm_conj]
      ring
    have h2 : ‖⟪ξ, Ξ 2⟫_ℂ‖ ^ 2 = (1 / 2 : ℝ) ^ 2 * ‖ξ‖ ^ 2 := by
      have hinner : ⟪ξ, Ξ 2⟫_ℂ = ((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ ξ := by
        rw [hΞ2, RCLike.inner_apply, mul_comm]
      rw [hinner, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        Complex.norm_conj]
      ring
    rw [h0, h1, h2]
    nlinarith [sq_nonneg ‖ξ‖]
  have hdual : IsDualContinuousFrame ℂ (Measure.count : Measure (Fin 3)) Ξ Ξ := by
    rw [isDualContinuousFrame_iff_biframeOperator_eq_one]
    refine ⟨hB, hB, (biframeOperator_eq_of_inner_eq (1 : ℂ →L[ℂ] ℂ)
      (fun _ _ ↦ Integrable.of_finite) fun ξ η ↦ ?_).2⟩
    rw [one_apply_eq_self, MeasureTheory.integral_fintype Integrable.of_finite]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fin.sum_univ_three]
    rw [hΞ0, hΞ1, hΞ2, complex_inner_mul_inner_ofReal, complex_inner_mul_inner_ofReal,
      RCLike.inner_apply, mul_comm η]
    have hsum_c :
        ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast hsq_sum
    symm
    calc (((Real.sqrt 2)⁻¹ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ξ * η) +
            (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ξ * η) +
            (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ ξ * η)
        = ((((Real.sqrt 2)⁻¹ : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) *
            (starRingEnd ℂ ξ * η) := by push_cast; ring
      _ = starRingEnd ℂ ξ * η := by rw [hsum_c, one_mul]
  refine ⟨hdual, fun hbio ↦ ?_⟩
  have h00 : ⟪Ξ 0, Ξ 0⟫_ℂ = if (0 : Fin 3) = 0 then 1 else 0 := (isBiorthogonal_def.mp hbio) 0 0
  simp only [↓reduceIte] at h00
  rw [hΞ0, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul] at h00
  have hreal : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 := by exact_mod_cast h00
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hreal
  norm_num at hreal

/-- **Source Erratum 5 (`Example 3.26`, `main.tex:681-687`)**: for the orthonormal basis
`e = [(1/2, √3/2), (-√3/2, 1/2)]` and Riesz basis `Ξ = [(1, -2), (-1, 0)]` of `ℝ²`, the
biframe quadratic form at `v = (0, 1)` evaluates to `-√3 < 0`, so `(e, Ξ)` is not a biframe. -/
theorem example_3_26_counterexample :
    let Ξ : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[(1 : ℝ), -2], !₂[-1, 0]]
    let e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      ![!₂[1 / 2, Real.sqrt 3 / 2], !₂[-Real.sqrt 3 / 2, 1 / 2]]
    Orthonormal ℝ e ∧
    (∫ ω, ⟪!₂[(0 : ℝ), 1], e ω⟫_ℝ * ⟪Ξ ω, !₂[(0 : ℝ), 1]⟫_ℝ
      ∂(Measure.count : Measure (Fin 2))) = -Real.sqrt 3 ∧
    ¬ IsContinuousBiframe ℝ (Measure.count : Measure (Fin 2)) e Ξ := by
  intro Ξ e
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have he00 : (e 0) 0 = 1 / 2 := rfl
  have he01 : (e 0) 1 = Real.sqrt 3 / 2 := rfl
  have he10 : (e 1) 0 = -Real.sqrt 3 / 2 := rfl
  have he11 : (e 1) 1 = 1 / 2 := rfl
  have hortho : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, PiLp.inner_apply, Fin.sum_univ_two,
        RCLike.inner_apply, conj_trivial]
    · rw [he00, he01]; simp only [↓reduceIte]; nlinarith
    · rw [he00, he01, he10, he11]; simp only [zero_ne_one, ↓reduceIte]; ring
    · rw [he00, he01, he10, he11]; simp only [one_ne_zero, ↓reduceIte]; ring
    · rw [he10, he11]; simp only [↓reduceIte]; nlinarith
  let v₀ : EuclideanSpace ℝ (Fin 2) := !₂[(0 : ℝ), 1]
  have hint_val : (∫ ω, ⟪v₀, e ω⟫_ℝ * ⟪Ξ ω, v₀⟫_ℝ ∂(Measure.count : Measure (Fin 2))) =
      -Real.sqrt 3 := by
    have hint : Integrable (fun ω : Fin 2 ↦ ⟪v₀, e ω⟫_ℝ * ⟪Ξ ω, v₀⟫_ℝ) Measure.count :=
      Integrable.of_finite
    rw [MeasureTheory.integral_fintype hint]
    simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul,
      Fin.sum_univ_two, v₀, e, Ξ, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  refine ⟨hortho, hint_val, fun hbf ↦ ?_⟩
  rw [isContinuousBiframe_def] at hbf
  rcases hbf with ⟨_, _, C, _, hC, _, hbound⟩
  rcases hbound v₀ with ⟨_, r, hr, hlow, _⟩
  rw [hint_val] at hr
  have hv₀_norm : ‖v₀‖ ^ 2 = 1 := by
    have h1 : ‖v₀‖ ^ 2 = ∑ i : Fin 2, ‖v₀ i‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rw [h1, Fin.sum_univ_two]
    simp [v₀]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  rw [hv₀_norm, mul_one] at hlow
  change r = -Real.sqrt 3 at hr
  linarith

end SourceErrata

end Papers.arxiv_2312_06905
