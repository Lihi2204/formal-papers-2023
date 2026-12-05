module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuliya Mishura, Anton Yurchenko-Tytarenko,
   "Parameter estimation in rough Bessel model", arXiv:2305.15205,
   https://arxiv.org/abs/2305.15205v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.FractionalBrownian
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2305_15205.DiscreteQuadraticVariation

import PaperLib.Probability.LongRangeDependence.KaramataToeplitz
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Moments.Chebyshev

/-!
# Consistency of Scaled Discrete Quadratic Variations of Fractional Brownian Motion

This module formalizes the weak consistency of scaled first- and second-order discrete quadratic
variations of fractional Brownian motion `σ B^H` (`arXiv:2305.15205v1`, Theorem 3.2):
for `H ∈ (0, 1)`, `σ > 0`, and `T > 0`, as `n → ∞`,

* `(n / T)^{-1 + 2 H} V^n_{1,2}(σ B^H) → σ^2 T` in probability;
* `(n / T)^{-1 + 2 H} V^n_{2,2}(σ B^H) → (4 - 2^{2 H}) σ^2 T` in probability.

## Main declarations

* `Papers.arxiv_2305_15205.tendstoInMeasure_firstQuadVar_fbm`,
  `Papers.arxiv_2305_15205.tendstoInMeasure_secondQuadVar_fbm`:
  weak consistency of scaled first and second quadratic variations of `σ B^H` for `H ∈ (0, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2305.15205v1`):
  * `\label{th: k-p-variation consistency}`: `tendstoInMeasure_firstQuadVar_fbm`,
    `tendstoInMeasure_secondQuadVar_fbm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2305_15205

private lemma integral_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f : ℕ → Ω → ℝ) (n : ℕ) (hf : ∀ k < n, Integrable (f k) P) :
    (∫ ω, ∑ k ∈ Finset.range n, f k ω ∂P) = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P ∧
      Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hsum, hint⟩ := ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    have hlast := hf n (Nat.lt_succ_self n)
    simp_rw [Finset.sum_range_succ]
    exact ⟨by rw [integral_add hint hlast, hsum], hint.add hlast⟩

private lemma integral_pow_four_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Ω → ℝ} (hW : HasGaussianLaw W P) (hW0 : ∫ ω, W ω ∂P = 0) :
    ∫ ω, W ω ^ 4 ∂P = 3 * (∫ ω, W ω ^ 2 ∂P) ^ 2 := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  set v : ℝ≥0 := Var[W; P].toNNReal
  have hv_coe : (v : ℝ) = ∫ ω, W ω ^ 2 ∂P := by
    have hvar := variance_eq_sub hW.memLp_two
    simp only [Pi.pow_apply, hW0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hvar
    rw [Real.coe_toNNReal _ (variance_nonneg W P), hvar]
  have hlaw : HasLaw W (gaussianReal 0 v) P :=
    ⟨hW.aemeasurable, by rw [hW.map_eq_gaussianReal, hW0]⟩
  have hcomp := hlaw.integral_comp (f := fun z : ℝ ↦ z ^ 4) (by fun_prop)
  change (∫ ω, W ω ^ 4 ∂P) = ∫ z : ℝ, z ^ 4 ∂gaussianReal 0 v at hcomp
  have h4 := TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
  simp only [sub_zero] at h4
  rw [hcomp, h4, hv_coe]

private lemma integrable_pow_four_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Ω → ℝ} (hW : HasGaussianLaw W P) :
    Integrable (fun ω ↦ W ω ^ 4) P := by
  have h := (hW.memLp (ENNReal.natCast_ne_top 4)).integrable_norm_pow (by decide)
  refine h.congr (Eventually.of_forall fun ω ↦ ?_)
  dsimp only; rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integral_sq_mul_sq_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U V : Ω → ℝ} (hUV : HasGaussianLaw (fun ω ↦ (U ω, V ω)) P)
    (hU0 : ∫ ω, U ω ∂P = 0) (hV0 : ∫ ω, V ω ∂P = 0)
    (hU2 : ∫ ω, U ω ^ 2 ∂P = 1) (hV2 : ∫ ω, V ω ^ 2 ∂P = 1) :
    Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P ∧
      ∫ ω, U ω ^ 2 * V ω ^ 2 ∂P = 1 + 2 * (∫ ω, U ω * V ω ∂P) ^ 2 := by
  have hU := hUV.fst; have hV := hUV.snd; have hadd := hUV.add; have hsub := hUV.sub
  have hintU4 := integrable_pow_four_of_hasGaussianLaw hU
  have hintV4 := integrable_pow_four_of_hasGaussianLaw hV
  have hintAdd4 := integrable_pow_four_of_hasGaussianLaw hadd
  have hintSub4 := integrable_pow_four_of_hasGaussianLaw hsub
  have hintU2 : Integrable (fun ω ↦ U ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hU.memLp_two.integrable_norm_pow two_ne_zero
  have hintV2 : Integrable (fun ω ↦ V ω ^ 2) P := by
    simpa [Real.norm_eq_abs, sq_abs] using hV.memLp_two.integrable_norm_pow two_ne_zero
  have hintUV : Integrable (fun ω ↦ U ω * V ω) P := hU.memLp_two.integrable_mul hV.memLp_two
  have hintU2V2 : Integrable (fun ω ↦ U ω ^ 2 * V ω ^ 2) P := by
    have hpol : (fun ω ↦ U ω ^ 2 * V ω ^ 2) = fun ω ↦ ((1 / 12 : ℝ) *
        ((U ω + V ω) ^ 4 + (U ω - V ω) ^ 4 - 2 * U ω ^ 4 - 2 * V ω ^ 4)) := by ext ω; ring
    rw [hpol]
    exact (((hintAdd4.add hintSub4).sub (hintU4.const_mul 2)).sub (hintV4.const_mul 2)).const_mul _
  refine ⟨hintU2V2, ?_⟩
  set ρ : ℝ := ∫ ω, U ω * V ω ∂P
  have hadd0 : ∫ ω, (U + V) ω ∂P = 0 := by
    change ∫ ω, (U ω + V ω) ∂P = 0
    rw [integral_add hU.integrable hV.integrable, hU0, hV0, add_zero]
  have hsub0 : ∫ ω, (U - V) ω ∂P = 0 := by
    change ∫ ω, (U ω - V ω) ∂P = 0
    rw [integral_sub hU.integrable hV.integrable, hU0, hV0, sub_zero]
  have hadd2 : ∫ ω, (U + V) ω ^ 2 ∂P = 2 + 2 * ρ := by
    have hrew : (fun ω ↦ (U + V) ω ^ 2) = fun ω ↦ U ω ^ 2 + 2 * (U ω * V ω) + V ω ^ 2 := by
      ext ω; dsimp only [Pi.add_apply]; ring
    rw [hrew,
      integral_add (f := fun ω ↦ U ω ^ 2 + 2 * (U ω * V ω)) (g := fun ω ↦ V ω ^ 2)
        (hintU2.add (hintUV.const_mul 2)) hintV2,
      integral_add (f := fun ω ↦ U ω ^ 2) (g := fun ω ↦ 2 * (U ω * V ω))
        hintU2 (hintUV.const_mul 2),
      integral_const_mul, hU2, hV2]
    dsimp only [ρ]; ring
  have hsub2 : ∫ ω, (U - V) ω ^ 2 ∂P = 2 - 2 * ρ := by
    have hrew : (fun ω ↦ (U - V) ω ^ 2) = fun ω ↦ U ω ^ 2 - 2 * (U ω * V ω) + V ω ^ 2 := by
      ext ω; dsimp only [Pi.sub_apply]; ring
    rw [hrew,
      integral_add (f := fun ω ↦ U ω ^ 2 - 2 * (U ω * V ω)) (g := fun ω ↦ V ω ^ 2)
        (hintU2.sub (hintUV.const_mul 2)) hintV2,
      integral_sub (f := fun ω ↦ U ω ^ 2) (g := fun ω ↦ 2 * (U ω * V ω))
        hintU2 (hintUV.const_mul 2),
      integral_const_mul, hU2, hV2]
    dsimp only [ρ]; ring
  have hpol_int : (∫ ω, (U ω + V ω) ^ 4 ∂P) + (∫ ω, (U ω - V ω) ^ 4 ∂P) =
      2 * (∫ ω, U ω ^ 4 ∂P) + 12 * (∫ ω, U ω ^ 2 * V ω ^ 2 ∂P) + 2 * (∫ ω, V ω ^ 4 ∂P) := by
    rw [← integral_add (f := fun ω ↦ (U ω + V ω) ^ 4) (g := fun ω ↦ (U ω - V ω) ^ 4)
      hintAdd4 hintSub4]
    have hrew : (fun ω ↦ (U ω + V ω) ^ 4 + (U ω - V ω) ^ 4) =
        fun ω ↦ 2 * U ω ^ 4 + 12 * (U ω ^ 2 * V ω ^ 2) + 2 * V ω ^ 4 := by ext ω; ring
    rw [hrew,
      integral_add (f := fun ω ↦ 2 * U ω ^ 4 + 12 * (U ω ^ 2 * V ω ^ 2))
        (g := fun ω ↦ 2 * V ω ^ 4) ((hintU4.const_mul 2).add (hintU2V2.const_mul 12))
        (hintV4.const_mul 2),
      integral_add (f := fun ω ↦ 2 * U ω ^ 4) (g := fun ω ↦ 12 * (U ω ^ 2 * V ω ^ 2))
        (hintU4.const_mul 2) (hintU2V2.const_mul 12),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have h4add := integral_pow_four_of_hasGaussianLaw hadd hadd0
  have h4sub := integral_pow_four_of_hasGaussianLaw hsub hsub0
  have h4U := integral_pow_four_of_hasGaussianLaw hU hU0
  have h4V := integral_pow_four_of_hasGaussianLaw hV hV0
  change (∫ ω, (U ω + V ω) ^ 4 ∂P) = 3 * (∫ ω, (U + V) ω ^ 2 ∂P) ^ 2 at h4add
  change (∫ ω, (U ω - V ω) ^ 4 ∂P) = 3 * (∫ ω, (U - V) ω ^ 2 ∂P) ^ 2 at h4sub
  rw [hadd2] at h4add; rw [hsub2] at h4sub; rw [hU2] at h4U; rw [hV2] at h4V
  linarith

private lemma tendsto_cesaro_of_tendsto_zero {a : ℕ → ℝ} (ha_nonneg : ∀ m, 0 ≤ a m)
    (ha_lim : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, a m) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at ha_lim ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := ha_lim (ε / 2) (half_pos hε)
  set C : ℝ := ∑ m ∈ Finset.range M, a m
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun m _ ↦ ha_nonneg m
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (M + 1) N₀, fun n hn ↦ ?_⟩
  have hnM : M < n := lt_of_lt_of_le (Nat.lt_succ_self M) (le_trans (le_max_left _ _) hn)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hnM)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ ↦ ha_nonneg m))]
  have hsplit : ∑ m ∈ Finset.range n, a m = C + ∑ m ∈ Finset.Ico M n, a m := by
    rw [← Finset.sum_range_add_sum_Ico a hnM.le]
  have hIco : ∑ m ∈ Finset.Ico M n, a m ≤ (n : ℝ) * (ε / 2) := by
    calc ∑ m ∈ Finset.Ico M n, a m ≤ ∑ _ ∈ Finset.Ico M n, (ε / 2) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          have hdist := hM m (Finset.mem_Ico.mp hm).1
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (ha_nonneg m)] at hdist
          exact hdist.le
      _ = ((n - M : ℕ) : ℝ) * (ε / 2) := by simp
      _ ≤ (n : ℝ) * (ε / 2) := by gcongr; exact Nat.sub_le n M
  have hC_div : C / (n : ℝ) < ε / 2 := by
    have hn_gt : 2 * C / ε < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_right _ _) hn)
    rw [div_lt_iff₀ hn_pos]; linarith [(div_lt_iff₀ hε).mp hn_gt]
  calc (1 / (n : ℝ)) * ∑ m ∈ Finset.range n, a m
      = C / (n : ℝ) + (∑ m ∈ Finset.Ico M n, a m) / (n : ℝ) := by rw [hsplit]; ring
    _ ≤ C / (n : ℝ) + ((n : ℝ) * (ε / 2)) / (n : ℝ) := by gcongr
    _ = C / (n : ℝ) + ε / 2 := by rw [mul_div_cancel_left₀ _ hn_pos.ne']
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := add_halves ε

private lemma sum_toeplitz_sq_le (r : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 ≤
      2 * (n : ℝ) * ∑ m ∈ Finset.range n, r m ^ 2 := by
  have hrow (j : ℕ) (hj : j ∈ Finset.range n) :
      ∑ k ∈ Finset.range n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 ≤
        2 * ∑ m ∈ Finset.range n, r m ^ 2 := by
    have hj_lt := Finset.mem_range.mp hj
    have hsplit : ∑ k ∈ Finset.range n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 =
        (∑ k ∈ Finset.range (j + 1), r (Int.natAbs ((j : ℤ) - k)) ^ 2) +
          ∑ k ∈ Finset.Ico (j + 1) n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 :=
      (Finset.sum_range_add_sum_Ico _ (by omega : j + 1 ≤ n)).symm
    rw [hsplit]
    have hle1 : ∑ k ∈ Finset.range (j + 1), r (Int.natAbs ((j : ℤ) - k)) ^ 2 ≤
        ∑ m ∈ Finset.range n, r m ^ 2 := by
      have hbij : ∑ k ∈ Finset.range (j + 1), r (Int.natAbs ((j : ℤ) - k)) ^ 2 =
          ∑ m ∈ Finset.range (j + 1), r m ^ 2 :=
        Finset.sum_bij (fun k _ ↦ j - k)
          (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by
            have := Finset.mem_range.mp hk₁; have := Finset.mem_range.mp hk₂; omega)
          (fun m hm ↦ ⟨j - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
            by have := Finset.mem_range.mp hm; omega⟩)
          (fun k hk ↦ by
            have := Finset.mem_range.mp hk
            rw [show (j : ℤ) - k = ((j - k : ℕ) : ℤ) by omega, Int.natAbs_natCast])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun _ _ _ ↦ sq_nonneg _
    have hle2 : ∑ k ∈ Finset.Ico (j + 1) n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 ≤
        ∑ m ∈ Finset.range n, r m ^ 2 := by
      have hbij : ∑ k ∈ Finset.Ico (j + 1) n, r (Int.natAbs ((j : ℤ) - k)) ^ 2 =
          ∑ m ∈ Finset.Ico 1 (n - j), r m ^ 2 :=
        Finset.sum_bij (fun k _ ↦ k - j)
          (fun k hk ↦ Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hk; omega))
          (fun k₁ hk₁ k₂ hk₂ _ ↦ by
            have := Finset.mem_Ico.mp hk₁; have := Finset.mem_Ico.mp hk₂; omega)
          (fun m hm ↦
            ⟨j + m, Finset.mem_Ico.mpr (by have := Finset.mem_Ico.mp hm; omega), by omega⟩)
          (fun k hk ↦ by
            have := Finset.mem_Ico.mp hk
            rw [show (j : ℤ) - k = -((k - j : ℕ) : ℤ) by omega, Int.natAbs_neg,
              Int.natAbs_natCast])
      rw [hbij]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
        fun _ _ _ ↦ sq_nonneg _
    linarith
  calc ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, r (Int.natAbs ((j : ℤ) - k)) ^ 2
      ≤ ∑ _ ∈ Finset.range n, (2 * ∑ m ∈ Finset.range n, r m ^ 2) := Finset.sum_le_sum hrow
    _ = 2 * (n : ℝ) * ∑ m ∈ Finset.range n, r m ^ 2 := by simp; ring

private lemma tendstoInMeasure_ergodic_sq_of_gaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → ℕ → Ω → ℝ} {r : ℕ → ℝ} {m : ℕ → ℕ} (c : ℝ)
    (hgauss : ∀ n j k, HasGaussianLaw (fun ω ↦ (Y n j ω, Y n k ω)) P)
    (hmean : ∀ n k, ∫ ω, Y n k ω ∂P = 0)
    (hcov : ∀ n j k, ∫ ω, Y n j ω * Y n k ω ∂P = r (Int.natAbs ((j : ℤ) - k)))
    (hr0 : 0 < r 0) (hr_lim : Tendsto r atTop (𝓝 0))
    (hm_le : ∀ n : ℕ, m n ≤ n + 1)
    (hm_ratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1)) :
    TendstoInMeasure P
      (fun n ω ↦ c * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), Y n k ω ^ 2))
      atTop (fun _ ↦ c * r 0) := by
  let U : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ (Real.sqrt (r 0))⁻¹ * Y n k ω
  have hU_gauss (n j k : ℕ) : HasGaussianLaw (fun ω ↦ (U n j ω, U n k ω)) P := by
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((Real.sqrt (r 0))⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ))
    have heq : (fun ω ↦ (U n j ω, U n k ω)) = L ∘ (fun ω ↦ (Y n j ω, Y n k ω)) := by
      ext ω <;> simp [U, L]
    rw [heq]; exact (hgauss n j k).map L
  have hU_mean (n k : ℕ) : ∫ ω, U n k ω ∂P = 0 := by
    simp only [U, integral_const_mul, hmean n k, mul_zero]
  have hU_cov (n j k : ℕ) :
      ∫ ω, U n j ω * U n k ω ∂P = r (Int.natAbs ((j : ℤ) - k)) / r 0 := by
    have hrew : (fun ω ↦ U n j ω * U n k ω) = fun ω ↦ (r 0)⁻¹ * (Y n j ω * Y n k ω) := by
      ext ω; dsimp only [U]
      calc (Real.sqrt (r 0))⁻¹ * Y n j ω * ((Real.sqrt (r 0))⁻¹ * Y n k ω)
          = ((Real.sqrt (r 0)) ^ 2)⁻¹ * (Y n j ω * Y n k ω) := by ring
        _ = (r 0)⁻¹ * (Y n j ω * Y n k ω) := by rw [Real.sq_sqrt hr0.le]
    rw [hrew, integral_const_mul, hcov n j k, div_eq_inv_mul]
  have hU_sq (n k : ℕ) : ∫ ω, U n k ω ^ 2 ∂P = 1 := by
    have h := hU_cov n k k
    simp only [sub_self, Int.natAbs_zero, div_self hr0.ne'] at h
    simpa only [sq] using h
  have hcross (n j k : ℕ) :
      Integrable (fun ω ↦ (U n j ω ^ 2 - 1) * (U n k ω ^ 2 - 1)) P ∧
      ∫ ω, (U n j ω ^ 2 - 1) * (U n k ω ^ 2 - 1) ∂P =
        2 * (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 := by
    obtain ⟨hint4, hval4⟩ := integral_sq_mul_sq_of_hasGaussianLaw (hU_gauss n j k)
      (hU_mean n j) (hU_mean n k) (hU_sq n j) (hU_sq n k)
    have hintUj : Integrable (fun ω ↦ U n j ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hU_gauss n j k).fst.memLp_two.integrable_norm_pow two_ne_zero
    have hintUk : Integrable (fun ω ↦ U n k ω ^ 2) P := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (hU_gauss n j k).snd.memLp_two.integrable_norm_pow two_ne_zero
    have hrew : (fun ω ↦ (U n j ω ^ 2 - 1) * (U n k ω ^ 2 - 1)) =
        fun ω ↦ U n j ω ^ 2 * U n k ω ^ 2 - U n j ω ^ 2 - U n k ω ^ 2 + 1 := by ext ω; ring
    rw [hrew]
    refine ⟨((hint4.sub hintUj).sub hintUk).add (integrable_const 1), ?_⟩
    rw [integral_add (f := fun ω ↦ U n j ω ^ 2 * U n k ω ^ 2 - U n j ω ^ 2 - U n k ω ^ 2)
        (g := fun _ ↦ (1 : ℝ)) ((hint4.sub hintUj).sub hintUk) (integrable_const 1),
      integral_sub (f := fun ω ↦ U n j ω ^ 2 * U n k ω ^ 2 - U n j ω ^ 2)
        (g := fun ω ↦ U n k ω ^ 2) (hint4.sub hintUj) hintUk,
      integral_sub (f := fun ω ↦ U n j ω ^ 2 * U n k ω ^ 2)
        (g := fun ω ↦ U n j ω ^ 2) hint4 hintUj,
      hval4, hU_sq n j, hU_sq n k, hU_cov n j k]
    simp
  have hL2 : Tendsto (fun n : ℕ ↦
      ∫ ω, (c * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) - c * r 0) ^ 2 ∂P)
      atTop (𝓝 0) := by
    have hces := (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_cesaro_of_tendsto_zero (fun _ ↦ sq_nonneg _)
        (by simpa using ((hr_lim.div_const (r 0)).pow 2)))
    have hbias : Tendsto (fun n : ℕ ↦
        (c * r 0 * ((m n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1)) ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ c * r 0 * ((m n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1))
          atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := c * r 0)).mul
          (hm_ratio.sub (tendsto_const_nhds (x := (1 : ℝ))))
      simpa using h1.pow 2
    have hdom_lim : Tendsto (fun n : ℕ ↦
        2 * ((c * r 0) ^ 2 * (4 * ((1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), (r k / r 0) ^ 2))) +
        2 * (c * r 0 * ((m n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1)) ^ 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul
        (tendsto_const_nhds.mul (tendsto_const_nhds.mul hces))).add
        (tendsto_const_nhds.mul hbias))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom_lim
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun n ↦ ?_)
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    let A : Ω → ℝ := fun ω ↦
      c * r 0 * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), (U n k ω ^ 2 - 1))
    let B_err : ℝ := c * r 0 * ((m n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1)
    have hdecomp (ω : Ω) :
        c * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) - c * r 0 =
          A ω + B_err := by
      have hY_eq : ∑ k ∈ Finset.range (m n), Y n k ω ^ 2 =
          r 0 * ∑ k ∈ Finset.range (m n), U n k ω ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [U]; rw [mul_pow, inv_pow, Real.sq_sqrt hr0.le, mul_inv_cancel_left₀ hr0.ne']
      have hsum_sub : ∑ k ∈ Finset.range (m n), (U n k ω ^ 2 - 1) =
          (∑ k ∈ Finset.range (m n), U n k ω ^ 2) - (m n : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      dsimp only [A, B_err]; rw [hY_eq, hsum_sub]; field_simp [hn_pos.ne']; ring
    have hA_sq (ω : Ω) : A ω ^ 2 = (c * r 0 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
          (U n j ω ^ 2 - 1) * (U n k ω ^ 2 - 1) := by
      have h1 : A ω ^ 2 = (c * r 0 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
          (∑ k ∈ Finset.range (m n), (U n k ω ^ 2 - 1)) ^ 2 := by dsimp only [A]; ring
      rw [h1]; congr 1; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hintA2 : Integrable (fun ω ↦ A ω ^ 2) P := by
      simp_rw [hA_sq]
      refine ((integral_sum_range _ (m n) fun j _ ↦ (integral_sum_range _ (m n) fun k _ ↦
        (hcross n j k).1).2).2).const_mul _
    have hA2_val : ∫ ω, A ω ^ 2 ∂P = (c * r 0 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
        ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
          2 * (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 := by
      simp_rw [hA_sq]
      rw [integral_const_mul, (integral_sum_range _ (m n) fun j _ ↦
        (integral_sum_range _ (m n) fun k _ ↦ (hcross n j k).1).2).1]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(integral_sum_range _ (m n) fun k _ ↦ (hcross n j k).1).1]
      exact Finset.sum_congr rfl fun k _ ↦ (hcross n j k).2
    have hA2_bound : ∫ ω, A ω ^ 2 ∂P ≤
        (c * r 0) ^ 2 * (4 * ((1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (n + 1), (r k / r 0) ^ 2)) := by
      rw [hA2_val]
      have hsub_sum : ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
            2 * (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 ≤
          2 * ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
            (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 := by
        simp_rw [← Finset.mul_sum]; gcongr
        calc ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
              (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2
            ≤ ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (n + 1),
                (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 :=
              Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (hm_le n)) fun _ _ _ ↦ sq_nonneg _
          _ ≤ ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
                (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (hm_le n))
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have htoep := sum_toeplitz_sq_le (fun k ↦ r k / r 0) (n + 1)
      calc (c * r 0 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
            ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
              2 * (r (Int.natAbs ((j : ℤ) - k)) / r 0) ^ 2
          ≤ (c * r 0 / ((n + 1 : ℕ) : ℝ)) ^ 2 *
              (2 * (2 * ((n + 1 : ℕ) : ℝ) *
                ∑ k ∈ Finset.range (n + 1), (r k / r 0) ^ 2)) := by
            gcongr; linarith
        _ = (c * r 0) ^ 2 * (4 * ((1 / ((n + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.range (n + 1), (r k / r 0) ^ 2)) := by
            field_simp [hn_pos.ne']; ring
    calc ∫ ω, (c * ((1 / ((n + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) - c * r 0) ^ 2 ∂P
        ≤ ∫ ω, (2 * A ω ^ 2 + 2 * B_err ^ 2) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            ((hintA2.const_mul 2).add (integrable_const _))
            (Eventually.of_forall fun ω ↦ by
              dsimp only; rw [hdecomp ω]; nlinarith [sq_nonneg (A ω - B_err)])
      _ = 2 * (∫ ω, A ω ^ 2 ∂P) + 2 * B_err ^ 2 := by
          rw [integral_add (f := fun ω ↦ 2 * A ω ^ 2) (g := fun _ ↦ 2 * B_err ^ 2)
            (hintA2.const_mul 2) (integrable_const _), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ 2 * ((c * r 0) ^ 2 * (4 * ((1 / ((n + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range (n + 1), (r k / r 0) ^ 2))) + 2 * B_err ^ 2 := by
          linarith [hA2_bound]
  rw [tendstoInMeasure_iff_norm]; intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((ENNReal.tendsto_ofReal (hL2.div_const (ε ^ 2))).trans_eq (by simp))
    (fun _ ↦ bot_le) fun n ↦ ?_
  have hint_sq : Integrable (fun ω ↦
      ‖c * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) - c * r 0‖ ^ 2) P := by
    simp only [Real.norm_eq_abs, sq_abs]
    have hsum_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) P :=
      (integral_sum_range _ (m n) fun k _ ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          (hgauss n k k).fst.memLp_two.integrable_norm_pow two_ne_zero).2
    have hterm4 (k : ℕ) : Integrable (fun ω ↦ Y n k ω ^ 4) P :=
      integrable_pow_four_of_hasGaussianLaw (hgauss n k k).fst
    have hsum_sq : Integrable (fun ω ↦ (∑ k ∈ Finset.range (m n), Y n k ω ^ 2) ^ 2) P := by
      have hrew : (fun ω ↦ (∑ k ∈ Finset.range (m n), Y n k ω ^ 2) ^ 2) =
          fun ω ↦ ∑ j ∈ Finset.range (m n), ∑ k ∈ Finset.range (m n),
            Y n j ω ^ 2 * Y n k ω ^ 2 := by
        ext ω; rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      rw [hrew]
      refine (integral_sum_range _ (m n) fun j _ ↦
        (integral_sum_range _ (m n) fun k _ ↦ ?_).2).2
      refine ((hterm4 j).add (hterm4 k) |>.div_const 2).mono'
        (((hgauss n j k).fst.aemeasurable.pow_const 2).mul
          ((hgauss n j k).snd.aemeasurable.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Pi.add_apply, Real.norm_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (Y n j ω ^ 2 - Y n k ω ^ 2)]
    have hrew2 : (fun ω ↦
        (c * ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (m n), Y n k ω ^ 2) - c * r 0) ^ 2) =
        fun ω ↦ (c * (1 / ((n + 1 : ℕ) : ℝ))) ^ 2 * (∑ k ∈ Finset.range (m n), Y n k ω ^ 2) ^ 2 -
          2 * (c * (1 / ((n + 1 : ℕ) : ℝ))) * (c * r 0) * (∑ k ∈ Finset.range (m n), Y n k ω ^ 2) +
          (c * r 0) ^ 2 := by ext ω; ring
    rw [hrew2]; exact (((hsum_sq.const_mul _).sub (hsum_int.const_mul _)).add (integrable_const _))
  simpa only [Real.norm_eq_abs, sq_abs] using
    TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_sq hε

private lemma tendsto_fbmIncrementCorr_atTop_zero {H : ℝ} (hH₁ : H < 1) :
    Tendsto (fun m : ℕ ↦ fbmIncrementCorr H m) atTop (𝓝 0) := by
  set p : ℝ := 2 * H
  let g : ℝ → ℝ := fun u ↦ (1 + u) ^ p - 2 + (1 - u) ^ p
  let g' : ℝ → ℝ := fun u ↦ p * (1 + u) ^ (p - 1) - p * (1 - u) ^ (p - 1)
  have hg'_lim : Tendsto (fun u : ℝ ↦ g' u / (2 * u)) (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
    have h1 : HasDerivAt (fun u : ℝ ↦ (1 + u) ^ (p - 1)) (p - 1) 0 := by
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).const_add 1).rpow_const (p := p - 1) (Or.inl (by norm_num))
    have h2 : HasDerivAt (fun u : ℝ ↦ (1 - u) ^ (p - 1)) (-(p - 1)) 0 := by
      simpa using
        ((hasDerivAt_id' (0 : ℝ)).const_sub 1).rpow_const (p := p - 1) (Or.inl (by norm_num))
    have hsub : HasDerivAt g' (2 * (p * (p - 1))) 0 := by
      convert (h1.const_mul p).sub (h2.const_mul p) using 1; ring
    have hdiv := ((hasDerivAt_iff_tendsto_slope_zero.mp hsub).mono_left
      (nhdsWithin_mono 0 fun u (hu : u ∈ Ioi (0 : ℝ)) ↦ (hu : 0 < u).ne')).div_const (2 : ℝ)
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hdiv
    refine hdiv.congr' (eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ ?_)
    have hg'0 : g' 0 = 0 := by simp [g']
    simp only [smul_eq_mul, zero_add, hg'0, sub_zero]; field_simp [hu.ne']
  have hg_lim : Tendsto (fun u : ℝ ↦ g u / u ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 (p * (p - 1))) := by
    rw [Metric.tendsto_nhdsWithin_nhds] at hg'_lim ⊢
    intro ε hε; obtain ⟨δ, hδ_pos, hδ⟩ := hg'_lim ε hε
    refine ⟨min δ (1 / 2), lt_min hδ_pos (by norm_num), fun u (hu : 0 < u) hdu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hdu
    have hu_half : u < 1 / 2 := hdu.trans_le (min_le_right _ _)
    have hg_cont : ContinuousOn g (Icc 0 u) :=
      (((continuousOn_const.add continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
        Or.inl (by dsimp only [Pi.add_apply, id]; linarith [ht.1])).sub continuousOn_const).add
        ((continuousOn_const.sub continuousOn_id).rpow_const fun t (ht : t ∈ Icc 0 u) ↦
          Or.inl (by dsimp only [Pi.sub_apply, id]; linarith [ht.2, hu_half]))
    have hg_deriv : ∀ t ∈ Ioo 0 u, HasDerivAt g (g' t) t := fun t ht ↦ by
      have hd1 := ((hasDerivAt_id' t).const_add 1).rpow_const (p := p) (Or.inl (by linarith [ht.1]))
      have hd2 := ((hasDerivAt_id' t).const_sub 1).rpow_const (p := p)
        (Or.inl (by linarith [ht.2, hu_half]))
      exact (show 1 * p * (1 + t) ^ (p - 1) + -1 * p * (1 - t) ^ (p - 1) = g' t by
        dsimp only [g']; ring) ▸ (hd1.sub_const 2).add hd2
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope g g' hu hg_cont hg_deriv
      (fun t : ℝ ↦ t ^ 2) (fun t ↦ 2 * t) (continuous_pow 2).continuousOn
      (fun t _ ↦ by simpa using hasDerivAt_pow 2 t)
    have hratio_eq : g u / u ^ 2 = g' c / (2 * c) := by
      rw [show g 0 = 0 by dsimp only [g]; norm_num, sub_zero,
        zero_pow two_ne_zero, sub_zero] at hc_eq
      rw [div_eq_div_iff (pow_pos hu 2).ne' (mul_pos two_pos hc_mem.1).ne']; linarith
    rw [hratio_eq]; refine hδ hc_mem.1 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]
    exact hc_mem.2.trans (hdu.trans_le (min_le_left _ _))
  have hpow_lim : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) ^ (p - 2)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul
      ((tendsto_rpow_neg_atTop (show 0 < -(p - 2) by dsimp only [p]; linarith)).comp
        tendsto_natCast_atTop_atTop))
  have hcomp : Tendsto (fun m : ℕ ↦ g ((m : ℝ)⁻¹) / ((m : ℝ)⁻¹) ^ 2) atTop (𝓝 (p * (p - 1))) :=
    hg_lim.comp (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)
  have hprod : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) * (m : ℝ) ^ (p - 2) *
      (g ((m : ℝ)⁻¹) / ((m : ℝ)⁻¹) ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hpow_lim.mul hcomp
  refine hprod.congr' (eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hadd : (1 + (m : ℝ)⁻¹) ^ p = ((m : ℝ) + 1) ^ p / (m : ℝ) ^ p := by
    rw [show 1 + (m : ℝ)⁻¹ = ((m : ℝ) + 1) / (m : ℝ) by field_simp [hm_pos.ne'],
      Real.div_rpow (by positivity) hm_pos.le]
  have hsub : (1 - (m : ℝ)⁻¹) ^ p = |(m : ℝ) - 1| ^ p / (m : ℝ) ^ p := by
    rw [abs_of_nonneg (sub_nonneg.mpr hm_ge),
      show 1 - (m : ℝ)⁻¹ = ((m : ℝ) - 1) / (m : ℝ) by field_simp [hm_pos.ne'],
      Real.div_rpow (sub_nonneg.mpr hm_ge) hm_pos.le]
  have hpow : (m : ℝ) ^ (p - 2) = (m : ℝ) ^ p * ((m : ℝ)⁻¹) ^ 2 := by
    rw [show p - 2 = p + (-2 : ℝ) by ring, Real.rpow_add hm_pos,
      Real.rpow_neg hm_pos.le, Real.rpow_two, inv_pow]
  dsimp only; rw [fbmIncrementCorr_apply]
  dsimp only [g]; rw [hadd, hsub, hpow]; dsimp only [p]
  field_simp [(Real.rpow_pos_of_pos hm_pos (2 * H)).ne', hm_pos.ne']

private lemma fbmCov_mul_left {H : ℝ} (a s t : ℝ≥0) :
    fbmCov H (a * s) (a * t) = (a : ℝ) ^ (2 * H) * fbmCov H s t := by
  simp only [fbmCov_apply, NNReal.coe_mul]
  have habs : |(a : ℝ) * (t : ℝ) - (a : ℝ) * (s : ℝ)| ^ (2 * H) =
      (a : ℝ) ^ (2 * H) * |(t : ℝ) - (s : ℝ)| ^ (2 * H) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg a.coe_nonneg, Real.mul_rpow a.coe_nonneg (abs_nonneg _)]
  rw [Real.mul_rpow a.coe_nonneg s.coe_nonneg, Real.mul_rpow a.coe_nonneg t.coe_nonneg, habs]
  ring

private def stdFbmIncrement {Ω : Type*} (H T : ℝ) (B : ℝ≥0 → Ω → ℝ) (n k : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) / T) ^ H *
    (B (uniformPartitionPt T n (k + 1)).toNNReal ω - B (uniformPartitionPt T n k).toNNReal ω)

private lemma hasGaussianLaw_stdFbmIncrement_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (n j k : ℕ) :
    HasGaussianLaw (fun ω ↦ (stdFbmIncrement H T B n j ω, stdFbmIncrement H T B n k ω)) P := by
  classical
  let t₁ : ℝ≥0 := (uniformPartitionPt T n (j + 1)).toNNReal
  let t₀ : ℝ≥0 := (uniformPartitionPt T n j).toNNReal
  let s₁ : ℝ≥0 := (uniformPartitionPt T n (k + 1)).toNNReal
  let s₀ : ℝ≥0 := (uniformPartitionPt T n k).toNNReal
  let I : Finset ℝ≥0 := {t₁, t₀, s₁, s₀}
  let c : ℝ := ((n : ℝ) / T) ^ H
  let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ (c * (x ⟨t₁, by simp [I]⟩ - x ⟨t₀, by simp [I]⟩),
        c * (x ⟨s₁, by simp [I]⟩ - x ⟨s₀, by simp [I]⟩))
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun a x ↦ by ext <;> simp <;> ring }
  have heq : (fun ω ↦ (stdFbmIncrement H T B n j ω, stdFbmIncrement H T B n k ω)) =
      L ∘ (fun ω ↦ I.restrict (B · ω)) := by
    ext ω <;> simp [stdFbmIncrement, L, c, t₁, t₀, s₁, s₀, Finset.restrict_def]
  rw [heq]; exact (hB.isGaussianProcess.hasGaussianLaw I).map L

private lemma integral_stdFbmIncrement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (n k : ℕ) :
    ∫ ω, stdFbmIncrement H T B n k ω ∂P = 0 := by
  simp only [stdFbmIncrement, integral_const_mul,
    integral_sub (hB.integrable_eval _) (hB.integrable_eval _), hB.integral_eval, sub_self,
    mul_zero]

private lemma integral_stdFbmIncrement_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (j k : ℕ) :
    ∫ ω, stdFbmIncrement H T B n j ω * stdFbmIncrement H T B n k ω ∂P =
      fbmIncrementCorr H (Int.natAbs ((j : ℤ) - k)) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set c : ℝ := ((n : ℝ) / T) ^ H
  have hc_sq : c ^ 2 = ((n : ℝ) / T) ^ (2 * H) := by
    dsimp only [c]; rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hcov_eval (s t : ℝ≥0) : ∫ ω, B s ω * B t ω ∂P = fbmCov H s t := by
    have hcov := hB.covariance_eval s t
    rw [covariance_eq_sub (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
      (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two,
      hB.integral_eval s, hB.integral_eval t, mul_zero, sub_zero] at hcov
    exact hcov
  have hcov_scaled (i l : ℕ) :
      c ^ 2 * fbmCov H (uniformPartitionPt T n i).toNNReal (uniformPartitionPt T n l).toNNReal =
        fbmCov H (i : ℝ≥0) (l : ℝ≥0) := by
    have hpt_nonneg (m : ℕ) : 0 ≤ uniformPartitionPt T n m := by
      rw [uniformPartitionPt_def]; positivity
    have hpt_eq (m : ℕ) :
        (uniformPartitionPt T n m).toNNReal = (T / (n : ℝ)).toNNReal * (m : ℝ≥0) := by
      ext
      rw [Real.coe_toNNReal _ (hpt_nonneg m), NNReal.coe_mul,
        Real.coe_toNNReal _ (div_nonneg hT.le hn_pos.le), NNReal.coe_natCast,
        uniformPartitionPt_def]
      ring
    rw [hpt_eq i, hpt_eq l, fbmCov_mul_left ((T / (n : ℝ)).toNNReal) (i : ℝ≥0) (l : ℝ≥0),
      Real.coe_toNNReal _ (div_nonneg hT.le hn_pos.le),
      hc_sq, ← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity),
      show ((n : ℝ) / T) * (T / (n : ℝ)) = 1 by field_simp [hn_pos.ne', hT.ne'],
      Real.one_rpow, one_mul]
  let t₁ := (uniformPartitionPt T n (j + 1)).toNNReal
  let t₀ := (uniformPartitionPt T n j).toNNReal
  let s₁ := (uniformPartitionPt T n (k + 1)).toNNReal
  let s₀ := (uniformPartitionPt T n k).toNNReal
  have hint_prod (u v : ℝ≥0) : Integrable (fun ω ↦ B u ω * B v ω) P :=
    (hB.isGaussianProcess.hasGaussianLaw_eval u).memLp_two.integrable_mul
      (hB.isGaussianProcess.hasGaussianLaw_eval v).memLp_two
  have hrew : (fun ω ↦ stdFbmIncrement H T B n j ω * stdFbmIncrement H T B n k ω) =
      fun ω ↦ c ^ 2 * (B t₁ ω * B s₁ ω - B t₁ ω * B s₀ ω - B t₀ ω * B s₁ ω + B t₀ ω * B s₀ ω) := by
    ext ω; dsimp only [stdFbmIncrement, c, t₁, t₀, s₁, s₀]; ring
  rw [hrew, integral_const_mul,
    integral_add (f := fun ω ↦ B t₁ ω * B s₁ ω - B t₁ ω * B s₀ ω - B t₀ ω * B s₁ ω)
      (g := fun ω ↦ B t₀ ω * B s₀ ω)
      ((hint_prod t₁ s₁).sub (hint_prod t₁ s₀) |>.sub (hint_prod t₀ s₁)) (hint_prod t₀ s₀),
    integral_sub (f := fun ω ↦ B t₁ ω * B s₁ ω - B t₁ ω * B s₀ ω)
      (g := fun ω ↦ B t₀ ω * B s₁ ω) ((hint_prod t₁ s₁).sub (hint_prod t₁ s₀)) (hint_prod t₀ s₁),
    integral_sub (f := fun ω ↦ B t₁ ω * B s₁ ω) (g := fun ω ↦ B t₁ ω * B s₀ ω)
      (hint_prod t₁ s₁) (hint_prod t₁ s₀),
    hcov_eval, hcov_eval, hcov_eval, hcov_eval]
  have hdist : c ^ 2 * (fbmCov H t₁ s₁ - fbmCov H t₁ s₀ - fbmCov H t₀ s₁ + fbmCov H t₀ s₀) =
      c ^ 2 * fbmCov H t₁ s₁ - c ^ 2 * fbmCov H t₁ s₀ -
        c ^ 2 * fbmCov H t₀ s₁ + c ^ 2 * fbmCov H t₀ s₀ := by ring
  rw [hdist]; dsimp only [t₁, t₀, s₁, s₀]
  rw [hcov_scaled (j + 1) (k + 1), hcov_scaled (j + 1) k,
    hcov_scaled j (k + 1), hcov_scaled j k, fbmIncrementCorr_eq_fbmCov_diff]

/-- **Consistency of scaled first quadratic variation of fractional Brownian motion**:
for `0 < H < 1`, `σ : ℝ`, and `0 < T`,
`(n / T)^{-1 + 2 H} V^n_{1,2}(σ B^H) → σ^2 T` in probability as `n → ∞`. -/
theorem tendstoInMeasure_firstQuadVar_fbm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H σ T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH₁ : H < 1) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
        firstQuadVar (fun t ↦ σ * B t.toNNReal ω) T n)
      atTop (fun _ ↦ σ ^ 2 * T) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let Y' : ℕ → ℕ → Ω → ℝ := fun n k ω ↦ stdFbmIncrement H T B (n + 1) k ω
  have hcore := tendstoInMeasure_ergodic_sq_of_gaussian (Y := Y') (r := fbmIncrementCorr H)
    (m := fun n ↦ n + 1) (σ ^ 2 * T)
    (fun n j k ↦ hasGaussianLaw_stdFbmIncrement_pair hB (n + 1) j k)
    (fun n k ↦ integral_stdFbmIncrement hB (n + 1) k)
    (fun n j k ↦ integral_stdFbmIncrement_mul hB hT (Nat.succ_pos n) j k)
    (by rw [fbmIncrementCorr_zero hH₀.ne']; exact zero_lt_one)
    (tendsto_fbmIncrementCorr_atTop_zero hH₁)
    (fun _ ↦ le_rfl)
    (by
      have h1 : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) = fun _ ↦ 1 :=
        funext fun n ↦ div_self (by positivity)
      rw [h1]; exact tendsto_const_nhds)
  rw [fbmIncrementCorr_zero hH₀.ne', mul_one] at hcore
  have hcongr_succ : ∀ n : ℕ,
      (fun ω ↦ (((n + 1 : ℕ) : ℝ) / T) ^ (-1 + 2 * H) *
        firstQuadVar (fun t ↦ σ * B t.toNNReal ω) T (n + 1)) =
      fun ω ↦ σ ^ 2 * T *
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (n + 1), Y' n k ω ^ 2) := by
    intro n; ext ω
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [firstQuadVar_smul, firstQuadVar_def]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [Y', stdFbmIncrement]
    have hpow_split : (((n + 1 : ℕ) : ℝ) / T) ^ (-1 + 2 * H) =
        (T / ((n + 1 : ℕ) : ℝ)) * ((((n + 1 : ℕ) : ℝ) / T) ^ H) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        show T / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) / T) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one, inv_div],
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    rw [mul_pow, hpow_split]; field_simp [hn_pos.ne', hT.ne']
  rw [tendstoInMeasure_iff_norm] at hcore ⊢
  intro ε hε
  exact (tendsto_add_atTop_iff_nat 1).mp
    ((hcore ε hε).congr fun n ↦ by simp_rw [congr_fun (hcongr_succ n)])

/-- **Consistency of scaled second quadratic variation of fractional Brownian motion**:
for `0 < H < 1`, `σ : ℝ`, and `0 < T`,
`(n / T)^{-1 + 2 H} V^n_{2,2}(σ B^H) → (4 - 2^{2 H}) σ^2 T` in probability as `n → ∞`. -/
theorem tendstoInMeasure_secondQuadVar_fbm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H σ T : ℝ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFractionalBrownianMotion H B P) (hH₀ : 0 < H) (hH₁ : H < 1) (hT : 0 < T) :
    TendstoInMeasure P
      (fun n : ℕ ↦ fun ω ↦ ((n : ℝ) / T) ^ (-1 + 2 * H) *
        secondQuadVar (fun t ↦ σ * B t.toNNReal ω) T n)
      atTop (fun _ ↦ (4 - (2 : ℝ) ^ (2 * H)) * σ ^ 2 * T) := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  let W : ℕ → ℕ → Ω → ℝ := fun n k ω ↦
    stdFbmIncrement H T B (n + 1) (k + 1) ω - stdFbmIncrement H T B (n + 1) k ω
  let r₂ : ℕ → ℝ := fun m ↦
    2 * fbmIncrementCorr H m - fbmIncrementCorr H (m + 1) -
      fbmIncrementCorr H (Int.natAbs ((m : ℤ) - 1))
  have hr₂_0 : r₂ 0 = 4 - (2 : ℝ) ^ (2 * H) := by
    dsimp only [r₂]
    simp only [Nat.cast_zero, zero_sub, Int.natAbs_neg, Int.natAbs_one, zero_add]
    rw [fbmIncrementCorr_zero hH₀.ne', fbmIncrementCorr_apply]
    simp only [Nat.cast_one, sub_self, abs_zero, Real.zero_rpow (mul_ne_zero two_ne_zero hH₀.ne'),
      Real.one_rpow]
    norm_num; ring
  have hr₂_pos : 0 < r₂ 0 := by
    rw [hr₂_0]
    have hlt : (2 : ℝ) ^ (2 * H) < (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
    norm_num at hlt; linarith
  have hr₂_lim : Tendsto r₂ atTop (𝓝 0) := by
    have hlim0 := tendsto_fbmIncrementCorr_atTop_zero hH₁
    have hlim1 := (tendsto_add_atTop_iff_nat 1).mpr hlim0
    have hlim_sub : Tendsto (fun m : ℕ ↦ fbmIncrementCorr H (Int.natAbs ((m : ℤ) - 1)))
        atTop (𝓝 0) := by
      refine hlim0.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun m hm ↦ ?_⟩)
      have : ((m : ℤ) - 1).natAbs = m - 1 := by omega
      omega
    simpa [r₂] using ((tendsto_const_nhds.mul hlim0).sub hlim1).sub hlim_sub
  have hW_gauss (n j k : ℕ) : HasGaussianLaw (fun ω ↦ (W n j ω, W n k ω)) P := by
    classical
    let t₂ : ℝ≥0 := (uniformPartitionPt T (n + 1) (j + 2)).toNNReal
    let t₁ : ℝ≥0 := (uniformPartitionPt T (n + 1) (j + 1)).toNNReal
    let t₀ : ℝ≥0 := (uniformPartitionPt T (n + 1) j).toNNReal
    let s₂ : ℝ≥0 := (uniformPartitionPt T (n + 1) (k + 2)).toNNReal
    let s₁ : ℝ≥0 := (uniformPartitionPt T (n + 1) (k + 1)).toNNReal
    let s₀ : ℝ≥0 := (uniformPartitionPt T (n + 1) k).toNNReal
    let I : Finset ℝ≥0 := {t₂, t₁, t₀, s₂, s₁, s₀}
    let c : ℝ := (((n + 1 : ℕ) : ℝ) / T) ^ H
    let L : (I → ℝ) →L[ℝ] ℝ × ℝ :=
      { toFun := fun x ↦
          (c * (x ⟨t₂, by simp [I]⟩ - 2 * x ⟨t₁, by simp [I]⟩ + x ⟨t₀, by simp [I]⟩),
           c * (x ⟨s₂, by simp [I]⟩ - 2 * x ⟨s₁, by simp [I]⟩ + x ⟨s₀, by simp [I]⟩))
        map_add' := fun x y ↦ by ext <;> simp <;> ring
        map_smul' := fun a x ↦ by ext <;> simp <;> ring }
    have heq : (fun ω ↦ (W n j ω, W n k ω)) = L ∘ (fun ω ↦ I.restrict (B · ω)) := by
      ext ω
      · change stdFbmIncrement H T B (n + 1) (j + 1) ω - stdFbmIncrement H T B (n + 1) j ω =
          c * (B t₂ ω - 2 * B t₁ ω + B t₀ ω)
        dsimp only [stdFbmIncrement, c, t₂, t₁, t₀]; ring
      · change stdFbmIncrement H T B (n + 1) (k + 1) ω - stdFbmIncrement H T B (n + 1) k ω =
          c * (B s₂ ω - 2 * B s₁ ω + B s₀ ω)
        dsimp only [stdFbmIncrement, c, s₂, s₁, s₀]; ring
    rw [heq]; exact (hB.isGaussianProcess.hasGaussianLaw I).map L
  have hW_mean (n k : ℕ) : ∫ ω, W n k ω ∂P = 0 := by
    dsimp only [W]
    rw [integral_sub ((hasGaussianLaw_stdFbmIncrement_pair hB (n + 1) (k + 1) k).fst.integrable)
        ((hasGaussianLaw_stdFbmIncrement_pair hB (n + 1) (k + 1) k).snd.integrable),
      integral_stdFbmIncrement hB (n + 1) (k + 1),
      integral_stdFbmIncrement hB (n + 1) k, sub_zero]
  have hW_cov (n j k : ℕ) :
      ∫ ω, W n j ω * W n k ω ∂P = r₂ (Int.natAbs ((j : ℤ) - k)) := by
    have hint (a b : ℕ) : Integrable (fun ω ↦ stdFbmIncrement H T B (n + 1) a ω *
        stdFbmIncrement H T B (n + 1) b ω) P :=
      (hasGaussianLaw_stdFbmIncrement_pair hB (n + 1) a b).fst.memLp_two.integrable_mul
        (hasGaussianLaw_stdFbmIncrement_pair hB (n + 1) a b).snd.memLp_two
    have hrew : (fun ω ↦ W n j ω * W n k ω) = fun ω ↦
        stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) (k + 1) ω -
        stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) k ω -
        stdFbmIncrement H T B (n + 1) j ω * stdFbmIncrement H T B (n + 1) (k + 1) ω +
        stdFbmIncrement H T B (n + 1) j ω * stdFbmIncrement H T B (n + 1) k ω := by
      ext ω; dsimp only [W]; ring
    rw [hrew, integral_add
        (f := fun ω ↦
          stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) (k + 1) ω -
          stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) k ω -
          stdFbmIncrement H T B (n + 1) j ω * stdFbmIncrement H T B (n + 1) (k + 1) ω)
        (g := fun ω ↦ stdFbmIncrement H T B (n + 1) j ω * stdFbmIncrement H T B (n + 1) k ω)
        ((hint (j + 1) (k + 1)).sub (hint (j + 1) k) |>.sub (hint j (k + 1))) (hint j k),
      integral_sub
        (f := fun ω ↦
          stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) (k + 1) ω -
          stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) k ω)
        (g := fun ω ↦ stdFbmIncrement H T B (n + 1) j ω * stdFbmIncrement H T B (n + 1) (k + 1) ω)
        ((hint (j + 1) (k + 1)).sub (hint (j + 1) k)) (hint j (k + 1)),
      integral_sub
        (f := fun ω ↦
          stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) (k + 1) ω)
        (g := fun ω ↦ stdFbmIncrement H T B (n + 1) (j + 1) ω * stdFbmIncrement H T B (n + 1) k ω)
        (hint (j + 1) (k + 1)) (hint (j + 1) k),
      integral_stdFbmIncrement_mul hB hT (Nat.succ_pos n),
      integral_stdFbmIncrement_mul hB hT (Nat.succ_pos n),
      integral_stdFbmIncrement_mul hB hT (Nat.succ_pos n),
      integral_stdFbmIncrement_mul hB hT (Nat.succ_pos n)]
    have h1 : Int.natAbs (((j + 1 : ℕ) : ℤ) - (k + 1 : ℕ)) = Int.natAbs ((j : ℤ) - k) := by
      congr 1; push_cast; ring
    have hpair :
        (Int.natAbs (((j + 1 : ℕ) : ℤ) - k) = Int.natAbs ((j : ℤ) - k) + 1 ∧
          Int.natAbs ((j : ℤ) - (k + 1 : ℕ)) =
            Int.natAbs ((Int.natAbs ((j : ℤ) - k) : ℤ) - 1)) ∨
        (Int.natAbs (((j + 1 : ℕ) : ℤ) - k) =
            Int.natAbs ((Int.natAbs ((j : ℤ) - k) : ℤ) - 1) ∧
          Int.natAbs ((j : ℤ) - (k + 1 : ℕ)) = Int.natAbs ((j : ℤ) - k) + 1) := by
      omega
    rw [h1]; dsimp only [r₂]
    rcases hpair with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> ring
  have hcore := tendstoInMeasure_ergodic_sq_of_gaussian (Y := W) (r := r₂)
    (m := fun n ↦ n) (σ ^ 2 * T) hW_gauss hW_mean hW_cov hr₂_pos hr₂_lim
    (fun n ↦ Nat.le_succ n)
    (by
      have hlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine hlim.congr fun n ↦ ?_
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.cast_add, Nat.cast_one, one_sub_div hn1, add_sub_cancel_right])
  rw [hr₂_0] at hcore
  have hlim_eq : σ ^ 2 * T * (4 - (2 : ℝ) ^ (2 * H)) = (4 - (2 : ℝ) ^ (2 * H)) * σ ^ 2 * T := by
    ring
  rw [hlim_eq] at hcore
  have hcongr_succ : ∀ n : ℕ,
      (fun ω ↦ (((n + 1 : ℕ) : ℝ) / T) ^ (-1 + 2 * H) *
        secondQuadVar (fun t ↦ σ * B t.toNNReal ω) T (n + 1)) =
      fun ω ↦ σ ^ 2 * T *
        ((1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range n, W n k ω ^ 2) := by
    intro n; ext ω
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [secondQuadVar_smul, secondQuadVar_def, Nat.add_sub_cancel]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [W, stdFbmIncrement]
    have hpow_split : (((n + 1 : ℕ) : ℝ) / T) ^ (-1 + 2 * H) =
        (T / ((n + 1 : ℕ) : ℝ)) * ((((n + 1 : ℕ) : ℝ) / T) ^ H) ^ 2 := by
      rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
        show T / ((n + 1 : ℕ) : ℝ) = (((n + 1 : ℕ) : ℝ) / T) ^ (-1 : ℝ) by
          rw [Real.rpow_neg_one, inv_div],
        ← Real.rpow_add (by positivity)]
      congr 1; ring
    have hW_fac : ((((n + 1 : ℕ) : ℝ) / T) ^ H *
          (B (uniformPartitionPt T (n + 1) (k + 2)).toNNReal ω -
            B (uniformPartitionPt T (n + 1) (k + 1)).toNNReal ω) -
        (((n + 1 : ℕ) : ℝ) / T) ^ H *
          (B (uniformPartitionPt T (n + 1) (k + 1)).toNNReal ω -
            B (uniformPartitionPt T (n + 1) k).toNNReal ω)) ^ 2 =
        ((((n + 1 : ℕ) : ℝ) / T) ^ H) ^ 2 *
          (B (uniformPartitionPt T (n + 1) (k + 2)).toNNReal ω -
            2 * B (uniformPartitionPt T (n + 1) (k + 1)).toNNReal ω +
            B (uniformPartitionPt T (n + 1) k).toNNReal ω) ^ 2 := by ring
    rw [hW_fac, hpow_split]; field_simp [hn_pos.ne', hT.ne']
  rw [tendstoInMeasure_iff_norm] at hcore ⊢
  intro ε hε
  exact (tendsto_add_atTop_iff_nat 1).mp
    ((hcore ε hε).congr fun n ↦ by simp_rw [congr_fun (hcongr_succ n)])

end Papers.arxiv_2305_15205
