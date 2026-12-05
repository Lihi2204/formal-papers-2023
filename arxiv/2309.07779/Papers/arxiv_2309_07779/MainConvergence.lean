module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Peter Oswald, "Convergence
   analysis of online algorithms for vector-valued kernel regression", arXiv:2309.07779 (v5),
   https://arxiv.org/abs/2309.07779v5. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07779.StochasticStep
public import PaperLib.Analysis.Spectral.CompactPositiveScale

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import all Papers.arxiv_2309_07779.Defs

/-!
# Main Convergence Theorem, Smoothness Rates, and $L^2_\rho$ Norm Identities

This module establishes the main convergence analysis of the online kernel regression algorithm in
`arXiv:2309.07779v5` (*Convergence analysis of online algorithms for vector-valued kernel
regression*, Michael Griebel & Peter Oswald), covering Section 3, Subsection 4.1, and Subsection
4.2.

## Main declarations

1. **Elementary power-sum bound**: `sum_range_add_one_rpow_lt` and
   `sum_add_one_rpow_lt`, giving `∑_{k=0}^{m-1} (k + 1)^a < (m + 1)^{a + 1}` for `a > 0`.
2. **General polynomial rate induction** (`onlineErr_rate_general`,
   `exists_onlineErr_rate_general`): convergence rate `(m + 1)^{-min(2t - 1, (1 - t)s)}` for
   arbitrary `1/2 < t < 1` and `0 < A ≤ (2Λ)⁻¹` when `u ∈ V_{P_ρ}^s` (`0 < s ≤ 1`).
3. **Theorem 1**: `convergence_theorem1`,
   `convergence_theorem1_nontrivial`, `convergence_theorem1_rkhs` (in `FeatureRKHS R`),
   `convergence_theorem1_metric`, and `convergence_theorem1_compactMetric` (on compact metric
   spaces `Ω`) with optimal parameters `t = (1 + s) / (2 + s)` and `A = (2Λ)⁻¹`.
4. **Refined `s = 1` and finite-horizon bounds**: `convergence_theorem1_s_one`
   (line 928), `convergence_theorem1_s_one_opt`,
   `convergence_finite_horizon_s_one`, and `convergence_finite_horizon_s_one_opt`.
5. **Weighted `L^2_ρ` identities**: `L2_norm_evalFeature_eq_posSqrt`,
   `posSqrt_onlineErr_sq_eq`, `posSqrt_onlineErr_sq_le`, and `posSqrt_noiselessStepErr_sq_eq`.

## Source correspondence

Corresponds to `CA_LearningPaper_Revision_Accepted_final.tex` lines 464–483, lines 828–911
(`\label{OnlineEst2}`, and line 906), lines 914–954 (`\label{sec41}`, and
line 928), and lines 961–976.

## Formalization notes

None for the convergence estimates and algebraic identities in this module (the missing `^2` on
`‖u‖_{V_{P_ρ}^s}` in line 906 and extra `A^2` in line 945 of the preprint are notation typos in
the proof text; the theorem statement line 481 and line 949 are exact).
-/

public section

namespace Papers.arxiv_2309_07779

open Filter MeasureTheory ProbabilityTheory TopologicalSpace Topology
open scoped ENNReal RealInnerProductSpace

section ElementarySum

private lemma sum_range_sub_eq {F : ℝ → ℝ} :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, (F ((k : ℝ) + 2) - F ((k : ℝ) + 1)) = F ((m : ℝ) + 1) - F 1
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, sum_range_sub_eq m]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    ring

/-- Elementary power-sum bound: for `a > 0` and every `m : ℕ`,
`∑ k ∈ Finset.range m, (k + 1)^a < (m + 1)^(a + 1)`. -/
theorem sum_range_add_one_rpow_lt {a : ℝ} (ha : 0 < a) :
    ∀ m : ℕ, ∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ a < ((m : ℝ) + 1) ^ (a + 1)
  | 0 => by simp
  | m + 1 => by
    let F : ℝ → ℝ := fun x ↦ x ^ (a + 1) / (a + 1)
    have hstep : ∀ k : ℕ, ((k : ℝ) + 1) ^ a < F ((k : ℝ) + 2) - F ((k : ℝ) + 1) := by
      intro k
      set x₁ : ℝ := (k : ℝ) + 1
      set x₂ : ℝ := (k : ℝ) + 2
      have hx₁ : 0 < x₁ := by positivity
      have hlt : x₁ < x₂ := by dsimp [x₁, x₂]; linarith
      have hcont : ContinuousOn F (Set.Icc x₁ x₂) :=
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
          Or.inl (lt_of_lt_of_le hx₁ (Set.mem_Icc.mp hx).1).ne').div_const _
      have hderiv : ∀ x ∈ Set.Ioo x₁ x₂, HasDerivAt F (x ^ a) x := by
        intro x hx
        have hx0 : x ≠ 0 := (lt_trans hx₁ hx.1).ne'
        have hd := (Real.hasDerivAt_rpow_const (Or.inl hx0) (p := a + 1)).div_const (a + 1)
        have ha1 : a + 1 ≠ 0 := by linarith
        simpa only [F, add_sub_cancel_right, mul_div_cancel_left₀ _ ha1] using hd
      obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope F (fun x ↦ x ^ a) hlt hcont hderiv
      have hdiff : x₂ - x₁ = 1 := by dsimp [x₁, x₂]; ring
      rw [hdiff, div_one] at hsl
      have hpow : x₁ ^ a < c ^ a := Real.rpow_lt_rpow hx₁.le hc.1 ha
      linarith
    have hsum_lt :
        ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ a <
          ∑ k ∈ Finset.range (m + 1), (F ((k : ℝ) + 2) - F ((k : ℝ) + 1)) :=
      Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩
        fun k _ ↦ hstep k
    have htel := sum_range_sub_eq (F := F) (m + 1)
    have hF1 : F 1 = (a + 1)⁻¹ := by simp [F, one_div]
    have hFm : F (((m + 1 : ℕ) : ℝ) + 1) - F 1 < (((m + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by
      rw [hF1]
      dsimp only [F]
      have hdiv : (((m + 1 : ℕ) : ℝ) + 1) ^ (a + 1) / (a + 1) ≤
          (((m + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := div_le_self (by positivity) (by linarith)
      have hinv : 0 < (a + 1)⁻¹ := by positivity
      linarith
    exact hsum_lt.trans (by rw [htel]; exact hFm)

/-- Elementary power-sum bound: for `a > 0` and `m : ℕ`,
`∑ k ∈ Finset.range (m + 1), (k + 1)^a < (m + 2)^(a + 1)`. -/
theorem sum_add_one_rpow_lt {a : ℝ} (ha : 0 < a) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) ^ a < ((m : ℝ) + 2) ^ (a + 1) := by
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
    sum_range_add_one_rpow_lt ha (m + 1)

private lemma telescope_le_sum {d f : ℕ → ℝ} :
    ∀ m : ℕ, (∀ k < m, d (k + 1) ≤ d k + f k) →
      d m ≤ d 0 + ∑ k ∈ Finset.range m, f k
  | 0, _ => by simp
  | m + 1, h => by
    have ih := telescope_le_sum m fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
    have hlast := h m (Nat.lt_succ_self m)
    rw [Finset.sum_range_succ]
    linarith

end ElementarySum

section GeneralRate

private lemma stepParam_two_mul_le_one {Λ t A : ℝ} (hΛ : 0 < Λ) (ht : 0 ≤ t)
    (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (k : ℕ) :
    2 * Λ * stepParam A t k ≤ 1 := by
  have hle : stepParam A t k ≤ (2 * Λ)⁻¹ := (stepParam_le hA0.le ht k).trans hA
  have h2Λ : 0 < 2 * Λ := by positivity
  calc 2 * Λ * stepParam A t k ≤ 2 * Λ * (2 * Λ)⁻¹ :=
        mul_le_mul_of_nonneg_left hle h2Λ.le
    _ = 1 := mul_inv_cancel₀ h2Λ.ne'

private lemma le_of_add_one_le_add_one_enat {a : ℕ} {N : ℕ∞} (h : (a : ℕ∞) + 1 ≤ N + 1) :
    (a : ℕ∞) ≤ N := by
  cases N with
  | top => exact le_top
  | coe n => norm_cast at h ⊢; omega

private lemma onlineErr_rate_step {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {t A B C : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (hB : 0 < B) (hC0 : 0 ≤ C)
    (u₀ : V) {k : ℕ} (hkN : (k : ℕ∞) ≤ N)
    (hk_ih : ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
        (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P ≤
      C ^ 2 * ((k : ℝ) + 1) ^ (-min (2 * t - 1) ((1 - t) * s))) :
    ((k : ℝ) + 2) ^ 2 *
        ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
          (fun j ↦ samples j ω₀) (k + 1)‖ ^ 2 ∂P ≤
      ((k : ℝ) + 1) ^ 2 *
          ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
            (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P +
        (2 * A ^ 2 * Λ * noiseVar R μ u +
          2 * C * B ^ (s / 2) * (covOp R μ.fst hmeas hbdd).spectralScaleNorm s u +
          ‖u‖ ^ 2 +
          A⁻¹ * B ^ (-(1 - s)) *
            ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2) *
          ((k : ℝ) + 1) ^ (1 - min (2 * t - 1) ((1 - t) * s)) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set b : ℝ := 1 - t
  set r : ℝ := min (2 * t - 1) ((1 - t) * s) / 2
  set a : ℝ := 1 - min (2 * t - 1) ((1 - t) * s)
  set c₁ : ℝ := (k : ℝ) + 1
  set c₂ : ℝ := (k : ℝ) + 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_ge : 1 ≤ c₁ := by dsimp [c₁]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc₂ : 0 < c₂ := by positivity
  have hτ : 0 < B * c₁ ^ (-b) := mul_pos hB (Real.rpow_pos_of_pos hc₁ _)
  obtain ⟨v, hv_norm, hu_cut⟩ := ContinuousLinearMap.exists_posSqrt_cutoff_of_memSpectralScale
    hcomp (isPositive_covOp R μ.fst hmeas hbdd) hinj hs0.le hs1 hτ hus
  have hstep := expected_onlineErr_sq_succ_le hmeas hbdd hy2 hs_meas hs_law hs_indep hu
    regParam (stepParam A t) u₀ hkN (regParam_pos k).le (regParam_le_one k)
    (stepParam_pos hA0 t k) (stepParam_two_mul_le_one hΛ (by linarith) hA0 hA k) v
  set E_k : ℝ := ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
    (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P
  set E_next : ℝ := ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
    (fun j ↦ samples j ω₀) (k + 1)‖ ^ 2 ∂P
  have hsqrt_le : Real.sqrt E_k ≤ C * c₁ ^ (-r) := by
    refine Real.sqrt_le_iff.mpr ⟨mul_nonneg hC0 (Real.rpow_nonneg hc₁.le _), ?_⟩
    rw [mul_pow, ← Real.rpow_natCast (c₁ ^ (-r)) 2, ← Real.rpow_mul hc₁.le]
    have h2r : (-r) * (2 : ℕ) = -min (2 * t - 1) ((1 - t) * s) := by
      dsimp [r]; ring
    simpa only [h2r] using hk_ih
  have hcut_norm : ‖u - Pρ.posSqrt v‖ ≤
      B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u := by
    have hrhs_nn : 0 ≤ B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hc₁.le _))
        (Pρ.spectralScaleNorm_nonneg s u)
    refine (sq_le_sq₀ (norm_nonneg _) hrhs_nn).mp ?_
    have hτs : (B * c₁ ^ (-b)) ^ s = B ^ s * c₁ ^ (-b * s) := by
      rw [Real.mul_rpow hB.le (Real.rpow_nonneg hc₁.le _), ← Real.rpow_mul hc₁.le]
    rw [hτs] at hu_cut
    have hrhs_sq : (B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u) ^ 2 =
        B ^ s * c₁ ^ (-b * s) * (Pρ.spectralScaleNorm s u) ^ 2 := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (B ^ (s / 2)), ← Real.rpow_mul hB.le,
        ← Real.rpow_natCast (c₁ ^ (-b * s / 2)), ← Real.rpow_mul hc₁.le]
      push_cast; rw [show s / 2 * 2 = s by ring, show -b * s / 2 * 2 = -b * s by ring]
    rwa [hrhs_sq]
  have hv_sq : ‖v‖ ^ 2 ≤
      B ^ (-(1 - s)) * c₁ ^ ((1 - s) * b) * (Pρ.spectralScaleNorm s u) ^ 2 := by
    have hτ1s : (B * c₁ ^ (-b)) ^ (-(1 - s)) = B ^ (-(1 - s)) * c₁ ^ ((1 - s) * b) := by
      rw [Real.mul_rpow hB.le (Real.rpow_nonneg hc₁.le _), ← Real.rpow_mul hc₁.le]
      rw [show (-b) * (-(1 - s)) = (1 - s) * b by ring]
    rwa [hτ1s] at hv_norm
  have hα_sq : c₂ ^ 2 * (regParam k) ^ 2 = c₁ ^ 2 := by
    rw [regParam_apply]; change c₂ ^ 2 * (c₁ / c₂) ^ 2 = c₁ ^ 2; field_simp [hc₂.ne']
  have h1α_sq : c₂ ^ 2 * (1 - regParam k) ^ 2 = 1 := by
    rw [one_sub_regParam, oneSubRegParam_apply]
    change c₂ ^ 2 * (1 / c₂) ^ 2 = 1; field_simp [hc₂.ne']
  have hα_cross : c₂ ^ 2 * (2 * regParam k * (1 - regParam k)) = 2 * c₁ := by
    rw [one_sub_regParam, regParam_apply, oneSubRegParam_apply]
    change c₂ ^ 2 * (2 * (c₁ / c₂) * (1 / c₂)) = 2 * c₁; field_simp [hc₂.ne']
  have hμ_sq : c₁ ^ 2 * (stepParam A t k) ^ 2 = A ^ 2 * c₁ ^ (2 - 2 * t) := by
    rw [stepParam_apply]; change c₁ ^ 2 * (A / c₁ ^ t) ^ 2 = A ^ 2 * c₁ ^ (2 - 2 * t)
    have hpow : (c₁ ^ t) ^ 2 = c₁ ^ (2 * t) := by
      rw [← Real.rpow_natCast (c₁ ^ t), ← Real.rpow_mul hc₁.le]; push_cast; ring_nf
    rw [div_pow, hpow, Real.rpow_sub hc₁, Real.rpow_two]; ring
  have hμ_inv : (stepParam A t k)⁻¹ = A⁻¹ * c₁ ^ t := by
    rw [stepParam_apply]; change (A / c₁ ^ t)⁻¹ = A⁻¹ * c₁ ^ t
    rw [inv_div, div_eq_mul_inv, mul_comm, mul_comm A⁻¹]
  have hmin1 : min (2 * t - 1) ((1 - t) * s) ≤ 2 * t - 1 := min_le_left _ _
  have hmin2 : min (2 * t - 1) ((1 - t) * s) ≤ (1 - t) * s := min_le_right _ _
  have hp1 : c₁ ^ (2 - 2 * t) ≤ c₁ ^ a :=
    Real.rpow_le_rpow_of_exponent_le hc₁_ge (by dsimp [a]; linarith)
  have hp2 : c₁ * c₁ ^ (-b * s / 2) * c₁ ^ (-r) ≤ c₁ ^ a := by
    have h1 : c₁ ^ (1 : ℝ) * c₁ ^ (-b * s / 2) * c₁ ^ (-r) = c₁ ^ (1 - b * s / 2 - r) := by
      rw [← Real.rpow_add hc₁, ← Real.rpow_add hc₁]; ring_nf
    rw [Real.rpow_one] at h1
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hc₁_ge (by dsimp [a, b, r]; linarith)
  have hp3 : (1 : ℝ) ≤ c₁ ^ a := Real.one_le_rpow hc₁_ge (by dsimp [a]; linarith)
  have hp4 : c₁ ^ t * c₁ ^ ((1 - s) * b) ≤ c₁ ^ a := by
    rw [← Real.rpow_add hc₁, add_comm t ((1 - s) * b)]
    exact Real.rpow_le_rpow_of_exponent_le hc₁_ge (by dsimp [a, b]; linarith)
  have hnv : 0 ≤ 2 * A ^ 2 * Λ * noiseVar R μ u :=
    mul_nonneg (by positivity) (noiseVar_nonneg R μ u)
  have hterm1 : c₂ ^ 2 * ((regParam k) ^ 2 *
        (E_k + 2 * Λ * noiseVar R μ u * (stepParam A t k) ^ 2)) ≤
      c₁ ^ 2 * E_k + 2 * A ^ 2 * Λ * noiseVar R μ u * c₁ ^ a := by
    calc c₂ ^ 2 * ((regParam k) ^ 2 * (E_k + 2 * Λ * noiseVar R μ u * (stepParam A t k) ^ 2))
        = (c₂ ^ 2 * (regParam k) ^ 2) * E_k +
            2 * Λ * noiseVar R μ u * ((c₂ ^ 2 * (regParam k) ^ 2) * (stepParam A t k) ^ 2) := by
          ring
      _ = c₁ ^ 2 * E_k + 2 * A ^ 2 * Λ * noiseVar R μ u * c₁ ^ (2 - 2 * t) := by
          rw [hα_sq, hμ_sq]; ring
      _ ≤ c₁ ^ 2 * E_k + 2 * A ^ 2 * Λ * noiseVar R μ u * c₁ ^ a := by gcongr
  have hterm2 : c₂ ^ 2 * (2 * regParam k * (1 - regParam k) *
        ‖u - Pρ.posSqrt v‖ * Real.sqrt E_k) ≤
      2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u * c₁ ^ a := by
    have hB_nn : 0 ≤ B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hc₁.le _))
        (Pρ.spectralScaleNorm_nonneg s u)
    calc c₂ ^ 2 * (2 * regParam k * (1 - regParam k) * ‖u - Pρ.posSqrt v‖ * Real.sqrt E_k)
        = (c₂ ^ 2 * (2 * regParam k * (1 - regParam k))) * ‖u - Pρ.posSqrt v‖ * Real.sqrt E_k := by
          ring
      _ = 2 * c₁ * ‖u - Pρ.posSqrt v‖ * Real.sqrt E_k := by rw [hα_cross]
      _ ≤ 2 * c₁ * (B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u) *
            Real.sqrt E_k := by gcongr
      _ ≤ 2 * c₁ * (B ^ (s / 2) * c₁ ^ (-b * s / 2) * Pρ.spectralScaleNorm s u) *
            (C * c₁ ^ (-r)) := by gcongr
      _ = 2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u *
            (c₁ * c₁ ^ (-b * s / 2) * c₁ ^ (-r)) := by ring
      _ ≤ 2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u * c₁ ^ a := by
          gcongr
          exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hB.le _))
            (Pρ.spectralScaleNorm_nonneg s u)
  have hterm3 : c₂ ^ 2 * ((1 - regParam k) ^ 2 * (‖u‖ ^ 2 + (stepParam A t k)⁻¹ * ‖v‖ ^ 2)) ≤
      (‖u‖ ^ 2 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2) * c₁ ^ a := by
    calc c₂ ^ 2 * ((1 - regParam k) ^ 2 * (‖u‖ ^ 2 + (stepParam A t k)⁻¹ * ‖v‖ ^ 2))
        = (c₂ ^ 2 * (1 - regParam k) ^ 2) * (‖u‖ ^ 2 + (stepParam A t k)⁻¹ * ‖v‖ ^ 2) := by ring
      _ = ‖u‖ ^ 2 * 1 + A⁻¹ * c₁ ^ t * ‖v‖ ^ 2 := by rw [h1α_sq, one_mul, hμ_inv]; ring
      _ ≤ ‖u‖ ^ 2 * 1 + A⁻¹ * c₁ ^ t *
            (B ^ (-(1 - s)) * c₁ ^ ((1 - s) * b) * (Pρ.spectralScaleNorm s u) ^ 2) := by gcongr
      _ = ‖u‖ ^ 2 * 1 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2 *
            (c₁ ^ t * c₁ ^ ((1 - s) * b)) := by ring
      _ ≤ ‖u‖ ^ 2 * c₁ ^ a +
            A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2 * c₁ ^ a := by gcongr
      _ = (‖u‖ ^ 2 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2) * c₁ ^ a := by ring
  change c₂ ^ 2 * E_next ≤ _
  calc c₂ ^ 2 * E_next
      ≤ c₂ ^ 2 * ((regParam k) ^ 2 * (E_k + 2 * Λ * noiseVar R μ u * (stepParam A t k) ^ 2)) +
          c₂ ^ 2 * (2 * regParam k * (1 - regParam k) * ‖u - Pρ.posSqrt v‖ * Real.sqrt E_k) +
          c₂ ^ 2 * ((1 - regParam k) ^ 2 * (‖u‖ ^ 2 + (stepParam A t k)⁻¹ * ‖v‖ ^ 2)) := by
          linarith [mul_le_mul_of_nonneg_left hstep (sq_nonneg c₂)]
    _ ≤ (c₁ ^ 2 * E_k + 2 * A ^ 2 * Λ * noiseVar R μ u * c₁ ^ a) +
          2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u * c₁ ^ a +
          (‖u‖ ^ 2 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2) * c₁ ^ a := by
          gcongr
    _ = c₁ ^ 2 * E_k +
          (2 * A ^ 2 * Λ * noiseVar R μ u +
            2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u +
            ‖u‖ ^ 2 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2) * c₁ ^ a := by
          ring

/-- General polynomial convergence rate induction for `1/2 < t < 1`, `0 < A ≤ (2Λ)⁻¹`,
`0 < s ≤ 1`, and any `B > 0`, `C ≥ 0` satisfying the inductive constant bound,
yielding exponent `-min(2t - 1, (1 - t)s)` for all `m ≤ N + 1`. -/
theorem onlineErr_rate_general {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {t A B C : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (hB : 0 < B) (hC0 : 0 ≤ C) (u₀ : V)
    (hC : ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u +
      2 * C * B ^ (s / 2) * (covOp R μ.fst hmeas hbdd).spectralScaleNorm s u +
      A⁻¹ * B ^ (-(1 - s)) * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 ≤ C ^ 2)
    {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      C ^ 2 * ((m : ℝ) + 1) ^ (-min (2 * t - 1) ((1 - t) * s)) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set r2 : ℝ := min (2 * t - 1) ((1 - t) * s)
  set a : ℝ := 1 - r2
  set D : ℝ := 2 * A ^ 2 * Λ * noiseVar R μ u +
    2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u +
    ‖u‖ ^ 2 + A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2
  have ha_pos : 0 < a := by
    have hmin : r2 ≤ 2 * t - 1 := min_le_left _ _
    dsimp [a]; linarith
  have hD_nn : 0 ≤ D := by
    have h1 : 0 ≤ 2 * A ^ 2 * Λ * noiseVar R μ u :=
      mul_nonneg (by positivity) (noiseVar_nonneg R μ u)
    have h2 : 0 ≤ 2 * C * B ^ (s / 2) * Pρ.spectralScaleNorm s u :=
      mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hB.le _))
        (Pρ.spectralScaleNorm_nonneg s u)
    have h4 : 0 ≤ A⁻¹ * B ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2 :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hA0.le) (Real.rpow_nonneg hB.le _)) (sq_nonneg _)
    dsimp only [D]; linarith [sq_nonneg ‖u‖]
  have hC_u0 : ‖u - u₀‖ ^ 2 + D ≤ C ^ 2 := by dsimp only [D]; linarith
  suffices hmain : ∀ n : ℕ, (n : ℕ∞) ≤ N + 1 →
      ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u (fun k ↦ samples k ω₀) n‖ ^ 2 ∂P ≤
        C ^ 2 * ((n : ℝ) + 1) ^ (-r2) by
    simpa only [onlineErr_def] using hmain m hm
  intro n
  refine Nat.strongRecOn (motive := fun n ↦ (n : ℕ∞) ≤ N + 1 →
    ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u (fun k ↦ samples k ω₀) n‖ ^ 2 ∂P ≤
      C ^ 2 * ((n : ℝ) + 1) ^ (-r2)) n fun n ih hn ↦ ?_
  cases n with
  | zero =>
    have h0 : (fun ω₀ ↦ ‖onlineErr R regParam (stepParam A t) u₀ u
        (fun k ↦ samples k ω₀) 0‖ ^ 2) = fun _ ↦ ‖u - u₀‖ ^ 2 := by
      funext ω₀; rw [onlineErr_zero]
    rw [h0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp only [Nat.cast_zero, zero_add, Real.one_rpow, mul_one]
    linarith
  | succ n =>
    let d : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 *
      ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P
    have hstep_all : ∀ k < n + 1, d (k + 1) ≤ d k + D * ((k : ℝ) + 1) ^ a := by
      intro k hk
      have hkn : (k : ℕ∞) ≤ N := by
        have hk' : (k : ℕ∞) + 1 ≤ ((n + 1 : ℕ) : ℕ∞) := by
          simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
            ENat.natCast_le_natCast.mpr hk
        exact le_of_add_one_le_add_one_enat (hk'.trans hn)
      have hstep := onlineErr_rate_step hmeas hbdd hΛ hy2 hcomp hinj hu hs0 hs1 hus
        hs_meas hs_law hs_indep ht1 ht2 hA0 hA hB hC0 u₀ hkn
        (ih k hk (le_trans hkn (le_add_right le_rfl)))
      dsimp only [d, D, a, r2]
      rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring]
      linarith [hstep]
    have htel := telescope_le_sum (n + 1) hstep_all
    have hd0 : d 0 = ‖u - u₀‖ ^ 2 := by
      have h0 : (fun ω₀ ↦ ‖onlineErr R regParam (stepParam A t) u₀ u
          (fun k ↦ samples k ω₀) 0‖ ^ 2) = fun _ ↦ ‖u - u₀‖ ^ 2 := by
        funext ω₀; rw [onlineErr_zero]
      dsimp only [d]
      rw [h0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      simp
    have hsum_lt := sum_range_add_one_rpow_lt ha_pos (n + 1)
    have hsum_mul : ∑ k ∈ Finset.range (n + 1), D * ((k : ℝ) + 1) ^ a ≤
        D * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by
      rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum_lt.le hD_nn
    have hc2_ge : 1 ≤ (((n + 1 : ℕ) : ℝ) + 1) := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hc2_pos : 0 < (((n + 1 : ℕ) : ℝ) + 1) := by linarith
    have hone_le : 1 ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) :=
      Real.one_le_rpow hc2_ge (by linarith)
    have hd_bound : d (n + 1) ≤ C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by
      calc d (n + 1) ≤ ‖u - u₀‖ ^ 2 * 1 + D * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by
            rw [← hd0, mul_one]; linarith
        _ ≤ ‖u - u₀‖ ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) +
              D * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by gcongr
        _ = (‖u - u₀‖ ^ 2 + D) * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by ring
        _ ≤ C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) := by gcongr
    have hdiv := div_le_div_of_nonneg_right hd_bound (sq_nonneg (((n + 1 : ℕ) : ℝ) + 1))
    have hLHS : d (n + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 =
        ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u
          (fun k ↦ samples k ω₀) (n + 1)‖ ^ 2 ∂P := by
      dsimp only [d]; field_simp [hc2_pos.ne']
    have hRHS : C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (a + 1) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 =
        C ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (-r2) := by
      rw [mul_div_assoc, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) + 1) 2, ← Real.rpow_sub hc2_pos]
      congr 2; dsimp [a]; ring
    rwa [hLHS, hRHS] at hdiv

/-- Existential general polynomial convergence rate for arbitrary `1/2 < t < 1`,
`0 < A ≤ (2Λ)⁻¹`, and `0 < s ≤ 1`, producing a constant `C ≥ 0` with
`E‖u - u^{(m)}‖^2 ≤ C^2 (m + 1)^{-min(2t - 1, (1 - t)s)}` for all `m ≤ N + 1`. -/
theorem exists_onlineErr_rate_general {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {t A : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1)
    (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹) (u₀ : V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ}, (m : ℕ∞) ≤ N + 1 →
      ∫ ω₀, ‖u - onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
        C ^ 2 * ((m : ℝ) + 1) ^ (-min (2 * t - 1) ((1 - t) * s)) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set C2 : ℝ := 2 * (‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u +
    (2 + A⁻¹) * (Pρ.spectralScaleNorm s u) ^ 2)
  have hC2_nn : 0 ≤ C2 := by
    have h1 : 0 ≤ 2 * A ^ 2 * Λ * noiseVar R μ u :=
      mul_nonneg (by positivity) (noiseVar_nonneg R μ u)
    have h2 : 0 ≤ (2 + A⁻¹) * (Pρ.spectralScaleNorm s u) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    dsimp only [C2]; linarith [sq_nonneg ‖u - u₀‖, sq_nonneg ‖u‖]
  set C : ℝ := Real.sqrt C2
  have hC_sq : C ^ 2 = C2 := Real.sq_sqrt hC2_nn
  have hC_bound : ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u +
      2 * C * (1 : ℝ) ^ (s / 2) * Pρ.spectralScaleNorm s u +
      A⁻¹ * (1 : ℝ) ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2 ≤ C ^ 2 := by
    rw [Real.one_rpow, Real.one_rpow, mul_one, mul_one]
    have hsq : 0 ≤ (C - 2 * Pρ.spectralScaleNorm s u) ^ 2 := sq_nonneg _
    have ham_gm : 2 * C * Pρ.spectralScaleNorm s u ≤
        C ^ 2 / 2 + 2 * (Pρ.spectralScaleNorm s u) ^ 2 := by nlinarith
    calc ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u +
          2 * C * Pρ.spectralScaleNorm s u + A⁻¹ * (Pρ.spectralScaleNorm s u) ^ 2
        ≤ ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u +
            (C ^ 2 / 2 + 2 * (Pρ.spectralScaleNorm s u) ^ 2) +
            A⁻¹ * (Pρ.spectralScaleNorm s u) ^ 2 := by gcongr
      _ = C ^ 2 := by rw [hC_sq]; dsimp [C2]; ring
  exact ⟨C, Real.sqrt_nonneg _, fun hm ↦ onlineErr_rate_general hmeas hbdd hΛ hy2 hcomp hinj
    hu hs0 hs1 hus hs_meas hs_law hs_indep ht1 ht2 hA0 hA zero_lt_one
    (Real.sqrt_nonneg _) u₀ hC_bound hm⟩

end GeneralRate

section Theorem1

/-- Polynomial convergence rate `O((m + 1)^{-s/(2 + s)})` in mean squared feature norm for
`u ∈ V_{P_ρ}^s`, `0 < s ≤ 1`, with optimal parameters `t = (1 + s) / (2 + s)` and `A = (2Λ)⁻¹`. -/
theorem convergence_theorem1 {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀
        (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
        8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
        noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s)) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  set C2 : ℝ := 2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
    8 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 + noiseVar R μ u / Λ
  have hC2_nn : 0 ≤ C2 := by
    have h2 : 0 ≤ 8 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hΛ.le _)) (sq_nonneg _)
    have h3 : 0 ≤ noiseVar R μ u / Λ := div_nonneg (noiseVar_nonneg R μ u) hΛ.le
    dsimp only [C2]; linarith [sq_nonneg ‖u - u₀‖, sq_nonneg ‖u‖]
  set C : ℝ := Real.sqrt C2
  have hC_sq : C ^ 2 = C2 := Real.sq_sqrt hC2_nn
  have hs2 : 0 < 2 + s := by linarith
  have ht1 : 1 / 2 < (1 + s) / (2 + s) := by
    rw [div_lt_div_iff₀ (by norm_num) hs2]; linarith
  have ht2 : (1 + s) / (2 + s) < 1 := (div_lt_one hs2).mpr (by linarith)
  have hC_bound : ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * ((2 * Λ)⁻¹) ^ 2 * Λ * noiseVar R μ u +
      2 * C * Λ ^ (s / 2) * Pρ.spectralScaleNorm s u +
      ((2 * Λ)⁻¹)⁻¹ * Λ ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2 ≤ C ^ 2 := by
    have hnoise : 2 * ((2 * Λ)⁻¹) ^ 2 * Λ * noiseVar R μ u = noiseVar R μ u / (2 * Λ) := by
      field_simp [hΛ.ne']
    have hlam_s : ((2 * Λ)⁻¹)⁻¹ * Λ ^ (-(1 - s)) = 2 * Λ ^ s := by
      rw [inv_inv]
      calc 2 * Λ * Λ ^ (-(1 - s))
          = 2 * (Λ ^ (1 : ℝ) * Λ ^ (-(1 - s))) := by rw [Real.rpow_one]; ring
        _ = 2 * Λ ^ (1 + -(1 - s)) := by rw [Real.rpow_add hΛ]
        _ = 2 * Λ ^ s := by ring_nf
    have hlam_half : (Λ ^ (s / 2) * Pρ.spectralScaleNorm s u) ^ 2 =
        Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 := by
      rw [mul_pow, ← Real.rpow_natCast (Λ ^ (s / 2)), ← Real.rpow_mul hΛ.le]
      push_cast; rw [show s / 2 * 2 = s by ring]
    have ham_gm : 2 * C * Λ ^ (s / 2) * Pρ.spectralScaleNorm s u ≤
        C ^ 2 / 2 + 2 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 := by
      have hsq : 0 ≤ (C - 2 * (Λ ^ (s / 2) * Pρ.spectralScaleNorm s u)) ^ 2 := sq_nonneg _
      nlinarith [hlam_half]
    calc ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + 2 * ((2 * Λ)⁻¹) ^ 2 * Λ * noiseVar R μ u +
          2 * C * Λ ^ (s / 2) * Pρ.spectralScaleNorm s u +
          ((2 * Λ)⁻¹)⁻¹ * Λ ^ (-(1 - s)) * (Pρ.spectralScaleNorm s u) ^ 2
        = ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + noiseVar R μ u / (2 * Λ) +
            2 * C * Λ ^ (s / 2) * Pρ.spectralScaleNorm s u +
            2 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 := by rw [hnoise, hlam_s]
      _ ≤ ‖u - u₀‖ ^ 2 + ‖u‖ ^ 2 + noiseVar R μ u / (2 * Λ) +
            (C ^ 2 / 2 + 2 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2) +
            2 * Λ ^ s * (Pρ.spectralScaleNorm s u) ^ 2 := by gcongr
      _ = C ^ 2 := by rw [hC_sq]; dsimp [C2]; ring
  have hexp : -min (2 * ((1 + s) / (2 + s)) - 1) ((1 - (1 + s) / (2 + s)) * s) =
      -s / (2 + s) := by
    have h1 : 2 * ((1 + s) / (2 + s)) - 1 = s / (2 + s) := by field_simp [hs2.ne']; ring
    have h2 : (1 - (1 + s) / (2 + s)) * s = s / (2 + s) := by field_simp [hs2.ne']; ring
    rw [h1, h2, min_self]; ring
  have hgen := onlineErr_rate_general hmeas hbdd hΛ hy2 hcomp hinj hu hs0 hs1 hus
    hs_meas hs_law hs_indep ht1 ht2 (by positivity) le_rfl hΛ (Real.sqrt_nonneg _) u₀ hC_bound hm
  rwa [hC_sq, hexp] at hgen

/-- Optimal polynomial convergence rate on any nontrivial Hilbert space `V`, deducing `0 < Λ`
automatically from injectivity of `covOp R μ.fst hmeas hbdd` via `pos_bound_of_injective_covOp`. -/
theorem convergence_theorem1_nontrivial {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀
        (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
        8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
        noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s)) :=
  convergence_theorem1 hmeas hbdd (pos_bound_of_injective_covOp hinj) hy2 hcomp hinj hu
    hs0 hs1 hus hs_meas hs_law hs_indep u₀ hm

/-- Pointwise evaluation in the reproducing kernel Hilbert space `FeatureRKHS R` induced by
injectivity of `covOp R ρ hmeas hbdd`. -/
theorem featureRKHS_eval_of_injective_covOp {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {R : Ω → Y →L[ℝ] V} {ρ : Measure Ω} {Λ : ℝ}
    {hmeas : IsWeaklyMeasurableFeature R} {hbdd : IsBoundedFeature R Λ} [IsFiniteMeasure ρ]
    (hinj : Function.Injective (covOp R ρ hmeas hbdd)) (v : V) (ω : Ω) :
    have : Fact (Function.Injective (evalFeature R)) :=
      ⟨injective_evalFeature_of_injective_covOp hinj⟩
    (ofFeature R v : FeatureRKHS R) ω = (R ω).adjoint v := by
  have : Fact (Function.Injective (evalFeature R)) :=
    ⟨injective_evalFeature_of_injective_covOp hinj⟩
  change (ofFeature R v : FeatureRKHS R) ω = (R ω).adjoint v
  rw [featureRKHS_coe_apply, toFeature_ofFeature]

/-- Isometric RKHS form of the polynomial convergence bound: identification
of expected squared error in `FeatureRKHS R` and `V`, together with the `O((m + 1)^{-s/(2 + s)})`
bound. -/
theorem convergence_theorem1_rkhs {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    have : Fact (Function.Injective (evalFeature R)) :=
      ⟨injective_evalFeature_of_injective_covOp hinj⟩
    (∀ (v : V) (ω : Ω), (ofFeature R v : FeatureRKHS R) ω = (R ω).adjoint v) ∧
      (∫ ω₀, ‖ofFeature R u - ofFeature R (onlineSeq R regParam
            (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m)‖ ^ 2 ∂P =
          ∫ ω₀, ‖u - onlineSeq R regParam
            (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P) ∧
        ∫ ω₀, ‖ofFeature R u - ofFeature R (onlineSeq R regParam
            (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m)‖ ^ 2 ∂P ≤
          (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
            8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
            noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s)) := by
  have : Fact (Function.Injective (evalFeature R)) :=
    ⟨injective_evalFeature_of_injective_covOp hinj⟩
  have heq :
      ∫ ω₀, ‖ofFeature R u - ofFeature R (onlineSeq R regParam
            (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m)‖ ^ 2 ∂P =
        ∫ ω₀, ‖u - onlineSeq R regParam
          (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P := by
    refine integral_congr_ae (ae_of_all P fun ω₀ ↦ ?_)
    simp only [norm_featureRKHS, toFeature_sub, toFeature_ofFeature]
  refine ⟨fun v ω ↦ ?_, heq, ?_⟩
  · exact featureRKHS_eval_of_injective_covOp hinj v ω
  · rw [heq]
    exact convergence_theorem1 hmeas hbdd hΛ hy2 hcomp hinj hu hs0 hs1 hus
      hs_meas hs_law hs_indep u₀ hm

/-- Continuity of `ω ↦ R ω` into `Y →L[ℝ] V` implies weak Borel measurability under
`[BorelSpace Ω]`. -/
theorem isWeaklyMeasurableFeature_of_continuous {Ω Y V : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : Ω → Y →L[ℝ] V} (hcont : Continuous R) :
    IsWeaklyMeasurableFeature R := fun y v ↦
  ((hcont.clm_apply (continuous_const : Continuous fun _ : Ω ↦ y)).inner
    (continuous_const : Continuous fun _ : Ω ↦ v)).measurable

/-- Continuity of `ω ↦ R ω` on a compact space `[CompactSpace Ω]` yields uniform boundedness
`IsBoundedFeature R (max 1 (⨆ ω, ‖R ω‖ ^ 2))`. -/
theorem isBoundedFeature_of_continuous_compact {Ω Y V : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {R : Ω → Y →L[ℝ] V} (hcont : Continuous R) :
    IsBoundedFeature R (max 1 (⨆ ω : Ω, ‖R ω‖ ^ 2)) := fun ω ↦ by
  have hcb : Continuous fun x : Ω ↦ ‖R x‖ ^ 2 := hcont.norm.pow 2
  have hbdd : BddAbove (Set.range fun x : Ω ↦ ‖R x‖ ^ 2) := by
    simpa only [Set.image_univ] using (isCompact_univ.image hcb).bddAbove
  exact (le_ciSup hbdd ω).trans (le_max_right _ _)

/-- Compact-metric-space continuous-feature form of Theorem 1: continuity of `ω ↦ R ω` on a
compact space `[CompactSpace Ω] [BorelSpace Ω]`
supplies weak Borel measurability and uniform boundedness with `Λ := max 1 (⨆ ω, ‖R ω‖ ^ 2)`. -/
theorem convergence_theorem1_compactMetric {Ω Y V Ω₀ : Type*}
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} (hcont : Continuous R)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)))
    (hinj : Function.Injective (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)))
    {u : V} (hu : covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont) u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    let Λ := max 1 (⨆ ω : Ω, ‖R ω‖ ^ 2)
    let hmeas := isWeaklyMeasurableFeature_of_continuous hcont
    let hbdd := isBoundedFeature_of_continuous_compact hcont
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀
        (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
        8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
        noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s)) :=
  convergence_theorem1 (isWeaklyMeasurableFeature_of_continuous hcont)
    (isBoundedFeature_of_continuous_compact hcont)
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    hy2 hcomp hinj hu hs0 hs1 hus hs_meas hs_law hs_indep u₀ hm

/-- Compact-metric-space continuous-feature form of Theorem 1: on a compact metric space `Ω`
with Borel probability measure `μ` on
`Ω × Y` (whose product measurable space is automatically `BorelSpace (Ω × Y)`), operator-norm
continuity of `ω ↦ R ω` yields weak Borel measurability, uniform boundedness
`Λ := max 1 (⨆ ω, ‖R ω‖ ^ 2)`, and both the `V`-norm and isometric `FeatureRKHS R` bounds with
optimal parameters `t = (1 + s) / (2 + s)` and `A = (2Λ)⁻¹`. -/
theorem convergence_theorem1_metric {Ω Y V Ω₀ : Type*}
    [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} (hcont : Continuous R)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)))
    (hinj : Function.Injective (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)))
    {u : V} (hu : covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont) u = meanFeatureOutput R μ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hus : (covOp R μ.fst (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)).MemSpectralScale s u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    let Λ := max 1 (⨆ ω : Ω, ‖R ω‖ ^ 2)
    let hmeas := isWeaklyMeasurableFeature_of_continuous hcont
    let hbdd := isBoundedFeature_of_continuous_compact hcont
    BorelSpace (Ω × Y) ∧
      (∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀
          (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
        (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
          8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
          noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s))) ∧
      (have : Fact (Function.Injective (evalFeature R)) :=
        ⟨injective_evalFeature_of_injective_covOp hinj⟩
      (∀ (v : V) (ω : Ω), (ofFeature R v : FeatureRKHS R) ω = (R ω).adjoint v) ∧
        (∫ ω₀, ‖ofFeature R u - ofFeature R (onlineSeq R regParam
              (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m)‖ ^ 2 ∂P =
            ∫ ω₀, ‖u - onlineSeq R regParam
              (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P) ∧
          ∫ ω₀, ‖ofFeature R u - ofFeature R (onlineSeq R regParam
              (stepParam (2 * Λ)⁻¹ ((1 + s) / (2 + s))) u₀ (fun k ↦ samples k ω₀) m)‖ ^ 2 ∂P ≤
            (2 * ‖u - u₀‖ ^ 2 + 2 * ‖u‖ ^ 2 +
              8 * Λ ^ s * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm s u) ^ 2 +
              noiseVar R μ u / Λ) * ((m : ℝ) + 1) ^ (-s / (2 + s))) :=
  ⟨inferInstance,
    convergence_theorem1 (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      hy2 hcomp hinj hu hs0 hs1 hus hs_meas hs_law hs_indep u₀ hm,
    convergence_theorem1_rkhs (isWeaklyMeasurableFeature_of_continuous hcont)
      (isBoundedFeature_of_continuous_compact hcont)
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      hy2 hcomp hinj hu hs0 hs1 hus hs_meas hs_law hs_indep u₀ hm⟩

end Theorem1

section Section41

private lemma onlineErr_s_one_step_sum_le {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {M : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ M → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ M → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ M} ↦ samples k.1) P)
    (μ_step : ℕ → ℝ) (hμ_pos : ∀ k : ℕ, (k : ℕ∞) ≤ M → 0 < μ_step k)
    (hμΛ : ∀ k : ℕ, (k : ℕ∞) ≤ M → 2 * Λ * μ_step k ≤ 1)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ M + 1) :
    ((m : ℝ) + 1) ^ 2 *
        ∫ ω₀, ‖onlineErr R regParam μ_step u₀ u (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 + ∑ k ∈ Finset.range m,
        (2 * Λ * noiseVar R μ u * ((k : ℝ) + 1) ^ 2 * (μ_step k) ^ 2 +
          ‖u‖ ^ 2 + (μ_step k)⁻¹ * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  obtain ⟨v, hv⟩ := (ContinuousLinearMap.memSpectralScale_one_iff_mem_range_posSqrt
    hcomp (isPositive_covOp R μ.fst hmeas hbdd) hinj u).mp hus
  have hv_norm : ‖v‖ = Pρ.spectralScaleNorm 1 u := by
    rw [← hv]
    exact (ContinuousLinearMap.spectralScaleNorm_one_posSqrt
      hcomp (isPositive_covOp R μ.fst hmeas hbdd) hinj v).symm
  let d : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1) ^ 2 *
    ∫ ω₀, ‖onlineErr R regParam μ_step u₀ u (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P
  have hstep_all : ∀ k < m, d (k + 1) ≤ d k +
      (2 * Λ * noiseVar R μ u * ((k : ℝ) + 1) ^ 2 * (μ_step k) ^ 2 +
        ‖u‖ ^ 2 + (μ_step k)⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) := by
    intro k hk
    have hkM : (k : ℕ∞) ≤ M := by
      have hk' : (k : ℕ∞) + 1 ≤ (m : ℕ∞) := by
        simpa only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using
          ENat.natCast_le_natCast.mpr hk
      exact le_of_add_one_le_add_one_enat (hk'.trans hm)
    have hstep := expected_onlineErr_sq_succ_le hmeas hbdd hy2 hs_meas hs_law hs_indep hu
      regParam μ_step u₀ hkM (regParam_pos k).le (regParam_le_one k)
      (hμ_pos k hkM) (hμΛ k hkM) v
    dsimp only [Pρ] at hv
    simp only [hv, sub_self, norm_zero, mul_zero, zero_mul, add_zero, hv_norm] at hstep
    set c₁ : ℝ := (k : ℝ) + 1
    set c₂ : ℝ := (k : ℝ) + 2
    have hc₂ : c₂ ≠ 0 := by positivity
    have hα_sq : c₂ ^ 2 * (regParam k) ^ 2 = c₁ ^ 2 := by
      rw [regParam_apply]; change c₂ ^ 2 * (c₁ / c₂) ^ 2 = c₁ ^ 2; field_simp [hc₂]
    have h1α_sq : c₂ ^ 2 * (1 - regParam k) ^ 2 = 1 := by
      rw [one_sub_regParam, oneSubRegParam_apply]
      change c₂ ^ 2 * (1 / c₂) ^ 2 = 1; field_simp [hc₂]
    dsimp only [d]
    rw [show (((k + 1 : ℕ) : ℝ) + 1) ^ 2 = c₂ ^ 2 by push_cast; dsimp [c₂]; ring]
    calc c₂ ^ 2 * ∫ ω₀, ‖onlineErr R regParam μ_step u₀ u
          (fun j ↦ samples j ω₀) (k + 1)‖ ^ 2 ∂P
        ≤ (c₂ ^ 2 * (regParam k) ^ 2) * ∫ ω₀, ‖onlineErr R regParam μ_step u₀ u
            (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P +
          2 * Λ * noiseVar R μ u * (c₂ ^ 2 * (regParam k) ^ 2) * (μ_step k) ^ 2 +
          (c₂ ^ 2 * (1 - regParam k) ^ 2) *
            (‖u‖ ^ 2 + (μ_step k)⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) := by
          nlinarith [mul_le_mul_of_nonneg_left hstep (sq_nonneg c₂)]
      _ = c₁ ^ 2 * ∫ ω₀, ‖onlineErr R regParam μ_step u₀ u
            (fun j ↦ samples j ω₀) k‖ ^ 2 ∂P +
          (2 * Λ * noiseVar R μ u * c₁ ^ 2 * (μ_step k) ^ 2 +
            ‖u‖ ^ 2 + (μ_step k)⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) := by
          rw [hα_sq, h1α_sq, one_mul]; ring
  have hd0 : d 0 = ‖u - u₀‖ ^ 2 := by
    have h0 : (fun ω₀ ↦ ‖onlineErr R regParam μ_step u₀ u (fun k ↦ samples k ω₀) 0‖ ^ 2) =
        fun _ ↦ ‖u - u₀‖ ^ 2 := by funext ω₀; rw [onlineErr_zero]
    dsimp only [d]
    rw [h0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp
  simpa only [d, hd0] using telescope_le_sum m hstep_all

/-- Refined four-term convergence bound for `s = 1` (line 928): explicit error
estimate for `u ∈ V_{P_ρ}^1`, arbitrary `1/2 < t < 1`, and `0 < A ≤ (2Λ)⁻¹`. -/
theorem convergence_theorem1_s_one {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    {t A : ℝ} (ht1 : 1 / 2 < t) (ht2 : t < 1) (hA0 : 0 < A) (hA : A ≤ (2 * Λ)⁻¹)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 +
        2 * A ^ 2 * Λ * noiseVar R μ u / ((m : ℝ) + 1) ^ (2 * t - 1) +
        ‖u‖ ^ 2 / ((m : ℝ) + 1) +
        A⁻¹ * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2 /
          ((m : ℝ) + 1) ^ (1 - t) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  have hsum := onlineErr_s_one_step_sum_le hmeas hbdd hy2 hcomp hinj hu hus hs_meas hs_law
    hs_indep (stepParam A t) (fun k _ ↦ stepParam_pos hA0 t k)
    (fun k _ ↦ stepParam_two_mul_le_one hΛ (by linarith) hA0 hA k) u₀ hm
  have hsplit : ∑ k ∈ Finset.range m,
        (2 * Λ * noiseVar R μ u * ((k : ℝ) + 1) ^ 2 * (stepParam A t k) ^ 2 +
          ‖u‖ ^ 2 + (stepParam A t k)⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) =
      2 * A ^ 2 * Λ * noiseVar R μ u * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ (2 - 2 * t)) +
        (m : ℝ) * ‖u‖ ^ 2 +
        A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 * (∑ k ∈ Finset.range m, ((k : ℝ) + 1) ^ t) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hc₁ : 0 < (k : ℝ) + 1 := by positivity
      rw [stepParam_apply, div_pow, ← Real.rpow_natCast (((k : ℝ) + 1) ^ t) 2,
        ← Real.rpow_mul hc₁.le, show t * (2 : ℕ) = 2 * t by push_cast; ring,
        Real.rpow_sub hc₁, Real.rpow_two]
      ring
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [stepParam_apply, inv_div]; ring
  have hs1_lt := sum_range_add_one_rpow_lt (by linarith : 0 < 2 - 2 * t) m
  have hs2_lt := sum_range_add_one_rpow_lt (by linarith : 0 < t) m
  have hm_le : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hcm : 0 < (m : ℝ) + 1 := by positivity
  have hnv : 0 ≤ 2 * A ^ 2 * Λ * noiseVar R μ u :=
    mul_nonneg (by positivity) (noiseVar_nonneg R μ u)
  have hnorm1 : 0 ≤ A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hA0.le) (sq_nonneg _)
  rw [hsplit] at hsum
  have hdm : ((m : ℝ) + 1) ^ 2 *
      ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u * ((m : ℝ) + 1) ^ (2 - 2 * t + 1) +
        ((m : ℝ) + 1) * ‖u‖ ^ 2 +
        A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 * ((m : ℝ) + 1) ^ (t + 1) := by
    calc ((m : ℝ) + 1) ^ 2 * _ ≤ _ := hsum
      _ ≤ ‖u - u₀‖ ^ 2 + (2 * A ^ 2 * Λ * noiseVar R μ u * ((m : ℝ) + 1) ^ (2 - 2 * t + 1) +
            ((m : ℝ) + 1) * ‖u‖ ^ 2 +
            A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 * ((m : ℝ) + 1) ^ (t + 1)) := by gcongr
      _ = _ := by ring
  have hdiv := div_le_div_of_nonneg_right hdm (sq_nonneg ((m : ℝ) + 1))
  have hLHS : (((m : ℝ) + 1) ^ 2 *
      ∫ ω₀, ‖onlineErr R regParam (stepParam A t) u₀ u (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P) /
        ((m : ℝ) + 1) ^ 2 =
      ∫ ω₀, ‖u - onlineSeq R regParam (stepParam A t) u₀ (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P := by
    simp only [← onlineErr_def]; field_simp [hcm.ne']
  have hr1 : ((m : ℝ) + 1) ^ (2 - 2 * t + 1) / ((m : ℝ) + 1) ^ 2 =
      (((m : ℝ) + 1) ^ (2 * t - 1))⁻¹ := by
    rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_sub hcm, ← Real.rpow_neg hcm.le]
    congr 1; push_cast; ring
  have hr2 : ((m : ℝ) + 1) ^ (t + 1) / ((m : ℝ) + 1) ^ 2 = (((m : ℝ) + 1) ^ (1 - t))⁻¹ := by
    rw [← Real.rpow_natCast ((m : ℝ) + 1) 2, ← Real.rpow_sub hcm, ← Real.rpow_neg hcm.le]
    congr 1; push_cast; ring
  have hRHS :
      (‖u - u₀‖ ^ 2 + 2 * A ^ 2 * Λ * noiseVar R μ u * ((m : ℝ) + 1) ^ (2 - 2 * t + 1) +
          ((m : ℝ) + 1) * ‖u‖ ^ 2 +
          A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 * ((m : ℝ) + 1) ^ (t + 1)) / ((m : ℝ) + 1) ^ 2 =
        ‖u - u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 +
          2 * A ^ 2 * Λ * noiseVar R μ u / ((m : ℝ) + 1) ^ (2 * t - 1) +
          ‖u‖ ^ 2 / ((m : ℝ) + 1) +
          A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 / ((m : ℝ) + 1) ^ (1 - t) := by
    calc (‖u - u₀‖ ^ 2 +
            2 * A ^ 2 * Λ * noiseVar R μ u * ((m : ℝ) + 1) ^ (2 - 2 * t + 1) +
            ((m : ℝ) + 1) * ‖u‖ ^ 2 +
            A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 * ((m : ℝ) + 1) ^ (t + 1)) /
          ((m : ℝ) + 1) ^ 2
        = ‖u - u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 +
            2 * A ^ 2 * Λ * noiseVar R μ u *
              (((m : ℝ) + 1) ^ (2 - 2 * t + 1) / ((m : ℝ) + 1) ^ 2) +
            ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 * ‖u‖ ^ 2 +
            A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 *
              (((m : ℝ) + 1) ^ (t + 1) / ((m : ℝ) + 1) ^ 2) := by ring
      _ = ‖u - u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 +
            2 * A ^ 2 * Λ * noiseVar R μ u / ((m : ℝ) + 1) ^ (2 * t - 1) +
            ‖u‖ ^ 2 / ((m : ℝ) + 1) +
            A⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 / ((m : ℝ) + 1) ^ (1 - t) := by
          rw [hr1, hr2, show ((m : ℝ) + 1) / ((m : ℝ) + 1) ^ 2 = ((m : ℝ) + 1)⁻¹ by
            field_simp [hcm.ne']]
          simp only [div_eq_mul_inv]
          ring
  rwa [hLHS, hRHS] at hdiv

/-- Optimal `s = 1` convergence bound, specializing
`convergence_theorem1_s_one` to `t = 2 / 3` and `A = (2Λ)⁻¹`. -/
theorem convergence_theorem1_s_one_opt {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ∞} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, (k : ℕ∞) ≤ N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, (k : ℕ∞) ≤ N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : {k : ℕ // (k : ℕ∞) ≤ N} ↦ samples k.1) P)
    (u₀ : V) {m : ℕ} (hm : (m : ℕ∞) ≤ N + 1) :
    ∫ ω₀, ‖u - onlineSeq R regParam (stepParam (2 * Λ)⁻¹ (2 / 3)) u₀
        (fun k ↦ samples k ω₀) m‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 / ((m : ℝ) + 1) ^ 2 +
        ‖u‖ ^ 2 / ((m : ℝ) + 1) +
        (2 * Λ * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2 +
          (2 * Λ)⁻¹ * noiseVar R μ u) / ((m : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
  have h1 := convergence_theorem1_s_one hmeas hbdd hΛ hy2 hcomp hinj hu hus
    hs_meas hs_law hs_indep (by norm_num : (1 : ℝ) / 2 < 2 / 3) (by norm_num : (2 : ℝ) / 3 < 1)
    (by positivity : 0 < (2 * Λ)⁻¹) le_rfl u₀ hm
  have hc1 : 2 * ((2 * Λ)⁻¹) ^ 2 * Λ * noiseVar R μ u = (2 * Λ)⁻¹ * noiseVar R μ u := by
    field_simp [hΛ.ne']
  rw [show (2 : ℝ) * (2 / 3) - 1 = 1 / 3 by norm_num,
    show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num, hc1, inv_inv] at h1
  refine h1.trans_eq ?_
  rw [add_div]
  ring

/-- Finite-horizon constant-step `s = 1` bound: for a fixed horizon `N : ℕ`
and constant step size `0 < μ_step ≤ (2Λ)⁻¹`,
`E‖e^{(N)}‖^2 ≤ ‖u - u₀‖^2 / (N + 1)^2 + 2 Λ σ_H^2 μ_step^2 (N + 1) +`
`(‖u‖^2 + μ_step⁻¹ ‖u‖_{V^1}^2) / (N + 1)`. -/
theorem convergence_finite_horizon_s_one {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, k < N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, k < N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : Fin N ↦ samples k.1) P)
    {μ_step : ℝ} (hμ0 : 0 < μ_step) (hμΛ : μ_step ≤ (2 * Λ)⁻¹) (u₀ : V) :
    ∫ ω₀, ‖u - onlineSeq R regParam (fun _ ↦ μ_step) u₀ (fun k ↦ samples k ω₀) N‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 / ((N : ℝ) + 1) ^ 2 +
        2 * Λ * noiseVar R μ u * μ_step ^ 2 * ((N : ℝ) + 1) +
        (‖u‖ ^ 2 + μ_step⁻¹ * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2) /
          ((N : ℝ) + 1) := by
  set Pρ := covOp R μ.fst hmeas hbdd
  cases N with
  | zero =>
    have h0 : (fun ω₀ ↦ ‖u - onlineSeq R regParam (fun _ ↦ μ_step) u₀
        (fun k ↦ samples k ω₀) 0‖ ^ 2) = fun _ ↦ ‖u - u₀‖ ^ 2 := by
      funext ω₀; rw [onlineSeq_zero]
    rw [h0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    simp only [Nat.cast_zero, zero_add, one_pow, div_one, mul_one]
    have h1 : 0 ≤ 2 * Λ * noiseVar R μ u * μ_step ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (noiseVar_nonneg R μ u)) (sq_nonneg _)
    have h2 : 0 ≤ ‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hμ0.le) (sq_nonneg _))
    linarith
  | succ n =>
    let M : ℕ∞ := (n : ℕ∞)
    have hlt_succ : ∀ k : ℕ, (k : ℕ∞) ≤ M → k < n + 1 := fun k hk ↦
      Nat.lt_succ_of_le (ENat.natCast_le_natCast.mp hk)
    let emb : {k : ℕ // (k : ℕ∞) ≤ M} → Fin (n + 1) := fun k ↦ ⟨k.1, hlt_succ k.1 k.2⟩
    have hemb_inj : Function.Injective emb := fun _ _ hab ↦
      Subtype.ext (congrArg Fin.val hab)
    have hμΛ' : 2 * Λ * μ_step ≤ 1 := by
      calc 2 * Λ * μ_step ≤ 2 * Λ * (2 * Λ)⁻¹ := mul_le_mul_of_nonneg_left hμΛ (by linarith)
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hsum := onlineErr_s_one_step_sum_le hmeas hbdd hy2 hcomp hinj hu hus
      (fun k hk ↦ hs_meas k (hlt_succ k hk)) (fun k hk ↦ hs_law k (hlt_succ k hk))
      (hs_indep.precomp hemb_inj) (fun _ ↦ μ_step) (fun _ _ ↦ hμ0) (fun _ _ ↦ hμΛ') u₀
      (show ((n + 1 : ℕ) : ℕ∞) ≤ M + 1 by simp [M])
    have hsplit : ∑ k ∈ Finset.range (n + 1),
          (2 * Λ * noiseVar R μ u * ((k : ℝ) + 1) ^ 2 * μ_step ^ 2 +
            ‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) =
        2 * Λ * noiseVar R μ u * μ_step ^ 2 *
            (∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (2 : ℝ)) +
          ((n + 1 : ℕ) : ℝ) * (‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, Finset.mul_sum]
      have hterm : ∑ k ∈ Finset.range (n + 1),
            2 * Λ * noiseVar R μ u * μ_step ^ 2 * ((k : ℝ) + 1) ^ (2 : ℝ) =
          ∑ k ∈ Finset.range (n + 1),
            2 * Λ * noiseVar R μ u * ((k : ℝ) + 1) ^ 2 * μ_step ^ 2 :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Real.rpow_two]; ring
      rw [hterm]; ring
    have hpow2 := sum_range_add_one_rpow_lt (by norm_num : (0 : ℝ) < 2) (n + 1)
    have hnv : 0 ≤ 2 * Λ * noiseVar R μ u * μ_step ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) (noiseVar_nonneg R μ u)) (sq_nonneg _)
    have hconst_nn : 0 ≤ ‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (inv_nonneg.mpr hμ0.le) (sq_nonneg _))
    have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) + 1 := by linarith
    have hn1_pos : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    rw [hsplit] at hsum
    have hdm : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 *
        ∫ ω₀, ‖onlineErr R regParam (fun _ ↦ μ_step) u₀ u
          (fun k ↦ samples k ω₀) (n + 1)‖ ^ 2 ∂P ≤
        ‖u - u₀‖ ^ 2 +
          2 * Λ * noiseVar R μ u * μ_step ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) ^ (2 + 1 : ℝ) +
          (((n + 1 : ℕ) : ℝ) + 1) *
            (‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) := by
      calc (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * _ ≤ _ := hsum
        _ ≤ ‖u - u₀‖ ^ 2 + (2 * Λ * noiseVar R μ u * μ_step ^ 2 *
                (((n + 1 : ℕ) : ℝ) + 1) ^ (2 + 1 : ℝ) +
              (((n + 1 : ℕ) : ℝ) + 1) *
                (‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2)) := by gcongr
        _ = _ := by ring
    have hdiv := div_le_div_of_nonneg_right hdm (sq_nonneg (((n + 1 : ℕ) : ℝ) + 1))
    have hLHS : ((((n + 1 : ℕ) : ℝ) + 1) ^ 2 *
        ∫ ω₀, ‖onlineErr R regParam (fun _ ↦ μ_step) u₀ u
            (fun k ↦ samples k ω₀) (n + 1)‖ ^ 2 ∂P) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 =
        ∫ ω₀, ‖u - onlineSeq R regParam (fun _ ↦ μ_step) u₀
          (fun k ↦ samples k ω₀) (n + 1)‖ ^ 2 ∂P := by
      simp only [← onlineErr_def]; field_simp [hn1_pos.ne']
    have hr3 : (((n + 1 : ℕ) : ℝ) + 1) ^ (2 + 1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 =
        ((n + 1 : ℕ) : ℝ) + 1 := by
      rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; field_simp [hn1_pos.ne']
    have hRHS :
        (‖u - u₀‖ ^ 2 + 2 * Λ * noiseVar R μ u * μ_step ^ 2 *
              (((n + 1 : ℕ) : ℝ) + 1) ^ (2 + 1 : ℝ) +
            (((n + 1 : ℕ) : ℝ) + 1) *
              (‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2)) /
            (((n + 1 : ℕ) : ℝ) + 1) ^ 2 =
          ‖u - u₀‖ ^ 2 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 +
            2 * Λ * noiseVar R μ u * μ_step ^ 2 * (((n + 1 : ℕ) : ℝ) + 1) +
            (‖u‖ ^ 2 + μ_step⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) /
              (((n + 1 : ℕ) : ℝ) + 1) := by
      rw [add_div, add_div, mul_div_assoc, hr3]; congr 1; field_simp [hn1_pos.ne']
    rwa [hLHS, hRHS] at hdiv

/-- Optimal finite-horizon `s = 1` bound, specializing
`convergence_finite_horizon_s_one` to `μ_step = (2Λ)⁻¹ (N + 1)^{-2/3}`. -/
theorem convergence_finite_horizon_s_one_opt {Ω Y V Ω₀ : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    [MeasurableSpace V] [BorelSpace V]
    [MeasurableSpace Ω₀]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ}
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (hΛ : 0 < Λ)
    {μ : Measure (Ω × Y)} [IsProbabilityMeasure μ]
    (hy2 : Integrable (fun z : Ω × Y ↦ ‖z.2‖ ^ 2) μ)
    (hcomp : IsCompactOperator (covOp R μ.fst hmeas hbdd))
    (hinj : Function.Injective (covOp R μ.fst hmeas hbdd))
    {u : V} (hu : covOp R μ.fst hmeas hbdd u = meanFeatureOutput R μ)
    (hus : (covOp R μ.fst hmeas hbdd).MemSpectralScale 1 u)
    {P : Measure Ω₀} [IsProbabilityMeasure P]
    {N : ℕ} {samples : ℕ → Ω₀ → Ω × Y}
    (hs_meas : ∀ k : ℕ, k < N → Measurable (samples k))
    (hs_law : ∀ k : ℕ, k < N → HasLaw (samples k) μ P)
    (hs_indep : iIndepFun (fun k : Fin N ↦ samples k.1) P)
    (u₀ : V) :
    ∫ ω₀, ‖u - onlineSeq R regParam
        (fun _ ↦ (2 * Λ)⁻¹ * ((N : ℝ) + 1) ^ (-(2 : ℝ) / 3)) u₀
        (fun k ↦ samples k ω₀) N‖ ^ 2 ∂P ≤
      ‖u - u₀‖ ^ 2 / ((N : ℝ) + 1) ^ 2 +
        ‖u‖ ^ 2 / ((N : ℝ) + 1) +
        (2 * Λ * ((covOp R μ.fst hmeas hbdd).spectralScaleNorm 1 u) ^ 2 +
          (2 * Λ)⁻¹ * noiseVar R μ u) / ((N : ℝ) + 1) ^ ((1 : ℝ) / 3) := by
  set cN : ℝ := (N : ℝ) + 1
  have hcN_pos : 0 < cN := by positivity
  have hcN_ge : 1 ≤ cN := by dsimp [cN]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hμ0 : 0 < (2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hcN_pos _)
  have hμΛ : (2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3) ≤ (2 * Λ)⁻¹ := by
    rw [neg_div, Real.rpow_neg hcN_pos.le, ← div_eq_mul_inv]
    exact div_le_self (by positivity) (Real.one_le_rpow hcN_ge (by norm_num))
  have hfin := convergence_finite_horizon_s_one hmeas hbdd hΛ hy2 hcomp hinj hu hus
    hs_meas hs_law hs_indep hμ0 hμΛ u₀
  refine hfin.trans_eq ?_
  set Pρ := covOp R μ.fst hmeas hbdd
  have hterm_noise :
      2 * Λ * noiseVar R μ u * ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3)) ^ 2 * cN =
        (2 * Λ)⁻¹ * noiseVar R μ u / cN ^ ((1 : ℝ) / 3) := by
    have hpow : (cN ^ (-(2 : ℝ) / 3)) ^ 2 * cN = (cN ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [← Real.rpow_natCast (cN ^ (-(2 : ℝ) / 3)) 2, ← Real.rpow_mul hcN_pos.le]
      calc cN ^ (-(2 : ℝ) / 3 * (2 : ℕ)) * cN
          = cN ^ (-(4 : ℝ) / 3) * cN ^ (1 : ℝ) := by
            rw [Real.rpow_one]; congr 2; push_cast; ring
        _ = cN ^ (-(4 : ℝ) / 3 + 1) := (Real.rpow_add hcN_pos _ _).symm
        _ = cN ^ (-((1 : ℝ) / 3)) := by congr 1; norm_num
        _ = (cN ^ ((1 : ℝ) / 3))⁻¹ := Real.rpow_neg hcN_pos.le _
    have hlam : 2 * Λ * ((2 * Λ)⁻¹) ^ 2 = (2 * Λ)⁻¹ := by field_simp [hΛ.ne']
    calc 2 * Λ * noiseVar R μ u * ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3)) ^ 2 * cN
        = (2 * Λ * ((2 * Λ)⁻¹) ^ 2) * noiseVar R μ u *
            ((cN ^ (-(2 : ℝ) / 3)) ^ 2 * cN) := by ring
      _ = (2 * Λ)⁻¹ * noiseVar R μ u * (cN ^ ((1 : ℝ) / 3))⁻¹ := by rw [hlam, hpow]
      _ = (2 * Λ)⁻¹ * noiseVar R μ u / cN ^ ((1 : ℝ) / 3) := (div_eq_mul_inv _ _).symm
  have hterm_scale :
      (‖u‖ ^ 2 + ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3))⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) / cN =
        ‖u‖ ^ 2 / cN + 2 * Λ * (Pρ.spectralScaleNorm 1 u) ^ 2 / cN ^ ((1 : ℝ) / 3) := by
    have hpow : (cN ^ (-(2 : ℝ) / 3))⁻¹ / cN = (cN ^ ((1 : ℝ) / 3))⁻¹ := by
      rw [neg_div, Real.rpow_neg hcN_pos.le, inv_inv, div_eq_mul_inv]
      calc cN ^ ((2 : ℝ) / 3) * cN⁻¹
          = cN ^ ((2 : ℝ) / 3) * cN ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
        _ = cN ^ ((2 : ℝ) / 3 + -1) := (Real.rpow_add hcN_pos _ _).symm
        _ = cN ^ (-((1 : ℝ) / 3)) := by congr 1; norm_num
        _ = (cN ^ ((1 : ℝ) / 3))⁻¹ := Real.rpow_neg hcN_pos.le _
    calc (‖u‖ ^ 2 + ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3))⁻¹ *
            (Pρ.spectralScaleNorm 1 u) ^ 2) / cN
        = ‖u‖ ^ 2 / cN + 2 * Λ * (Pρ.spectralScaleNorm 1 u) ^ 2 *
            ((cN ^ (-(2 : ℝ) / 3))⁻¹ / cN) := by rw [mul_inv, inv_inv]; ring
      _ = ‖u‖ ^ 2 / cN + 2 * Λ * (Pρ.spectralScaleNorm 1 u) ^ 2 / cN ^ ((1 : ℝ) / 3) := by
          rw [hpow, div_eq_mul_inv]; ring
  change ‖u - u₀‖ ^ 2 / cN ^ 2 +
      2 * Λ * noiseVar R μ u * ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3)) ^ 2 * cN +
      (‖u‖ ^ 2 + ((2 * Λ)⁻¹ * cN ^ (-(2 : ℝ) / 3))⁻¹ * (Pρ.spectralScaleNorm 1 u) ^ 2) / cN =
    ‖u - u₀‖ ^ 2 / cN ^ 2 + ‖u‖ ^ 2 / cN +
      (2 * Λ * (Pρ.spectralScaleNorm 1 u) ^ 2 + (2 * Λ)⁻¹ * noiseVar R μ u) /
        cN ^ ((1 : ℝ) / 3)
  rw [hterm_noise, hterm_scale, add_div]
  ring

end Section41

section Section42

private lemma inner_posSqrt_posSqrt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] {T : V →L[ℝ] V} (hT : 0 ≤ T) (x y : V) :
    ⟪T.posSqrt x, T.posSqrt y⟫ = ⟪T x, y⟫ := by
  rw [← (ContinuousLinearMap.isPositive_posSqrt T).inner_left_eq_inner_right (T.posSqrt x) y,
    ContinuousLinearMap.posSqrt_posSqrt_apply hT x]

/-- Weighted `L^2_ρ` norm identity: `∫ ω, ‖R_ω^* v‖^2 ∂ρ = ‖P_ρ^{1/2} v‖^2`. -/
theorem L2_norm_evalFeature_eq_posSqrt {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ} (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ) (v : V) :
    ∫ ω, ‖(R ω).adjoint v‖ ^ 2 ∂ρ = ‖(covOp R ρ hmeas hbdd).posSqrt v‖ ^ 2 := by
  rw [← inner_covOp_self R ρ hmeas hbdd v]
  simpa only [RCLike.re_to_real] using
    (ContinuousLinearMap.norm_posSqrt_apply_sq (isPositive_covOp R ρ hmeas hbdd) v).symm

/-- Exact one-step `P_ρ^{1/2}`-norm identity for `e^{(m+1)}`. -/
theorem posSqrt_onlineErr_sq_eq {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ} (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    (α μ_step : ℕ → ℝ) (u₀ u : V) (samples : ℕ → Ω × Y) (m : ℕ) :
    ‖(covOp R ρ hmeas hbdd).posSqrt (onlineErr R α μ_step u₀ u samples (m + 1))‖ ^ 2 =
      ‖(covOp R ρ hmeas hbdd).posSqrt (noiselessStepErr R (α m) (μ_step m) u
          (samples m).1 (onlineErr R α μ_step u₀ u samples m))‖ ^ 2 -
        2 * α m * μ_step m *
          ⟪covOp R ρ hmeas hbdd (R (samples m).1 (regResidual R u (samples m))),
            noiselessStepErr R (α m) (μ_step m) u (samples m).1
              (onlineErr R α μ_step u₀ u samples m)⟫ +
        (α m) ^ 2 * (μ_step m) ^ 2 *
          ‖(covOp R ρ hmeas hbdd).posSqrt
            (R (samples m).1 (regResidual R u (samples m)))‖ ^ 2 := by
  set Pρ := covOp R ρ hmeas hbdd
  have hPρ := isPositive_covOp R ρ hmeas hbdd
  have hsucc : Pρ.posSqrt (onlineErr R α μ_step u₀ u samples (m + 1)) =
      Pρ.posSqrt (noiselessStepErr R (α m) (μ_step m) u (samples m).1
          (onlineErr R α μ_step u₀ u samples m)) -
        (α m * μ_step m) • Pρ.posSqrt (R (samples m).1 (regResidual R u (samples m))) := by
    rw [onlineErr_succ_eq, regResidual_apply, map_sub, map_smul]
  rw [hsucc, norm_sub_smul_sq_eq,
    inner_posSqrt_posSqrt hPρ (R (samples m).1 (regResidual R u (samples m)))]
  dsimp only [Pρ]
  ring

/-- Inequality form of `posSqrt_onlineErr_sq_eq`. -/
theorem posSqrt_onlineErr_sq_le {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ} (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    (α μ_step : ℕ → ℝ) (u₀ u : V) (samples : ℕ → Ω × Y) (m : ℕ) :
    ‖(covOp R ρ hmeas hbdd).posSqrt (onlineErr R α μ_step u₀ u samples (m + 1))‖ ^ 2 ≤
      ‖(covOp R ρ hmeas hbdd).posSqrt (noiselessStepErr R (α m) (μ_step m) u
          (samples m).1 (onlineErr R α μ_step u₀ u samples m))‖ ^ 2 -
        2 * α m * μ_step m *
          ⟪covOp R ρ hmeas hbdd (R (samples m).1 (regResidual R u (samples m))),
            noiselessStepErr R (α m) (μ_step m) u (samples m).1
              (onlineErr R α μ_step u₀ u samples m)⟫ +
        (α m) ^ 2 * (μ_step m) ^ 2 *
          ‖(covOp R ρ hmeas hbdd).posSqrt
            (R (samples m).1 (regResidual R u (samples m)))‖ ^ 2 :=
  (posSqrt_onlineErr_sq_eq ρ hmeas hbdd α μ_step u₀ u samples m).le

/-- Algebraic expansion of `‖P_ρ^{1/2} \bar{e}^{(m+1)}‖^2`. -/
theorem posSqrt_noiselessStepErr_sq_eq {Ω Y V : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] [SeparableSpace Y]
    [MeasurableSpace Y] [BorelSpace Y]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [SeparableSpace V]
    {R : Ω → Y →L[ℝ] V} {Λ : ℝ} (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (hmeas : IsWeaklyMeasurableFeature R) (hbdd : IsBoundedFeature R Λ)
    (α μ : ℝ) (u : V) (ω : Ω) (e : V) :
    ‖(covOp R ρ hmeas hbdd).posSqrt (noiselessStepErr R α μ u ω e)‖ ^ 2 =
      (1 - α) ^ 2 * ‖(covOp R ρ hmeas hbdd).posSqrt u‖ ^ 2 +
        2 * α * (1 - α) * ⟪covOp R ρ hmeas hbdd u, e - μ • pointCovOp R ω e⟫ +
        α ^ 2 * (‖(covOp R ρ hmeas hbdd).posSqrt e‖ ^ 2 -
          2 * μ * ⟪covOp R ρ hmeas hbdd e, pointCovOp R ω e⟫ +
          μ ^ 2 * ‖(covOp R ρ hmeas hbdd).posSqrt (pointCovOp R ω e)‖ ^ 2) := by
  let Pρ := covOp R ρ hmeas hbdd
  have hPρ := isPositive_covOp R ρ hmeas hbdd
  have hsplit : Pρ.posSqrt (noiselessStepErr R α μ u ω e) =
      α • Pρ.posSqrt (e - μ • pointCovOp R ω e) + (1 - α) • Pρ.posSqrt u := by
    rw [noiselessStepErr_def, map_add, map_smul, map_smul]
  have hsub : Pρ.posSqrt (e - μ • pointCovOp R ω e) =
      Pρ.posSqrt e - μ • Pρ.posSqrt (pointCovOp R ω e) := by
    rw [map_sub, map_smul]
  have hinner1 : ⟪Pρ.posSqrt (e - μ • pointCovOp R ω e), Pρ.posSqrt u⟫ =
      ⟪Pρ u, e - μ • pointCovOp R ω e⟫ := by
    rw [inner_posSqrt_posSqrt hPρ,
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hPρ).inner_left_eq_inner_right,
      real_inner_comm]
  have hinner2 : ⟪Pρ.posSqrt e, Pρ.posSqrt (pointCovOp R ω e)⟫ =
      ⟪Pρ e, pointCovOp R ω e⟫ :=
    inner_posSqrt_posSqrt hPρ e (pointCovOp R ω e)
  rw [hsplit, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    hinner1, hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, hinner2]
  dsimp only [Pρ]
  ring

end Section42

end Papers.arxiv_2309_07779
