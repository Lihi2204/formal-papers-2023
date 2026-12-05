module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omer Bobrowski, Primoz Skraba,
   "Cluster-Persistence for Weighted Graphs", arXiv:2310.00350v1,
   https://arxiv.org/abs/2310.00350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00350.MaximalCycles.IsolatedMoments

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Maximal $\pi$-Value on the Flat Torus: Second-Moment Concentration and Lower Bound

Combines the isolated-subcluster bridge and factorial moment bounds from
`MaximalCycles.IsolatedMoments` with Chebyshev's inequality to establish
$\mathbb{P}(\hat{N}_k(r_n, R_n) \ge 2) \to 1$ and the lower-bound half of **Theorem 6.6**
(`main.tex` Section 6.3 and Appendix B, lines 705–714):
$\mathbb{P}(\Pi^{(k)}_{\max} \ge n^{1/(d(k-1)) - \varepsilon}) \to 1$ for all $d \ge 1$,
$k \ge 2$, and $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2310_00350.tendsto_prob_two_le_torusNumIsolatedSubclusters`:
  second-moment concentration $\mathbb{P}(\hat{N}_k(r_n, R_n) \ge 2) \to 1$.
- `Papers.arxiv_2310_00350.tendsto_torusKClusterMaxPi_lower`:
  lower-bound half of Theorem 6.6.

## Source correspondence

- `main.tex` Section 6.3 (lines 567–573) and Appendix B (lines 705–714): second-moment argument
  proving $\mathbb{P}(\Pi^{(k)}_{\max} \ge n^{1/(d(k-1)) - \varepsilon}) \to 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_00350

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section LowerBoundScaling

private lemma probReal_lt_two_le_of_factorial_moment {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : Measurable X)
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hE_lt : ∫⁻ ω, (X ω : ℝ≥0∞) ∂P < ∞)
    (hfac : ∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P ≤
      (∫⁻ ω, (X ω : ℝ≥0∞) ∂P) ^ 2 + ENNReal.ofReal M₂)
    (hm_ge : 4 ≤ (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal) :
    P.real {ω | X ω < 2} ≤
      4 * M₂ / ((∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal) ^ 2 +
        4 / (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal := by
  set m : ℝ := (∫⁻ ω, (X ω : ℝ≥0∞) ∂P).toReal
  have hm_pos : 0 < m := by linarith
  have hfac_lt : ∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P < ∞ :=
    lt_of_le_of_lt hfac
      (ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hE_lt, ENNReal.ofReal_lt_top⟩)
  have hsq_eq (ω : Ω) : ((X ω ^ 2 : ℕ) : ℝ≥0∞) =
      ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) + (X ω : ℝ≥0∞) := by
    have hnat : X ω ^ 2 = X ω * (X ω - 1) + X ω := by
      cases h : X ω with
      | zero => simp
      | succ t => simp [sq, mul_add, add_mul]
    exact_mod_cast hnat
  have hfac_meas : Measurable fun ω ↦ ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) :=
    measurable_from_top.comp (hX.mul (hX.sub measurable_const))
  have hX2_lint : ∫⁻ ω, ((X ω ^ 2 : ℕ) : ℝ≥0∞) ∂P =
      (∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P) + ∫⁻ ω, (X ω : ℝ≥0∞) ∂P := by
    simp_rw [hsq_eq]
    exact lintegral_add_left hfac_meas _
  have hX2_lt : ∫⁻ ω, ((X ω ^ 2 : ℕ) : ℝ≥0∞) ∂P < ∞ := by
    rw [hX2_lint]
    exact ENNReal.add_lt_top.mpr ⟨hfac_lt, hE_lt⟩
  have hE2_le : (∫⁻ ω, ((X ω ^ 2 : ℕ) : ℝ≥0∞) ∂P).toReal ≤ m ^ 2 + M₂ + m := by
    rw [hX2_lint, ENNReal.toReal_add hfac_lt.ne hE_lt.ne]
    have hfac_toReal : (∫⁻ ω, ((X ω * (X ω - 1) : ℕ) : ℝ≥0∞) ∂P).toReal ≤ m ^ 2 + M₂ := by
      have h1 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.pow_ne_top hE_lt.ne, ENNReal.ofReal_ne_top⟩) hfac
      rwa [ENNReal.toReal_add (ENNReal.pow_ne_top hE_lt.ne) ENNReal.ofReal_ne_top,
        ENNReal.toReal_pow, ENNReal.toReal_ofReal hM₂] at h1
    linarith
  let f : Ω → ℝ := fun ω ↦ (X ω : ℝ)
  have hf_meas : Measurable f := measurable_from_top.comp hX
  have hf_int : Integrable f P := by
    refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖f ω‖ₑ) = fun ω ↦ (X ω : ℝ≥0∞) := funext fun ω ↦ by
      simp [f]
    rwa [heq]
  have hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P := by
    refine ⟨(hf_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have heq : (fun ω ↦ ‖(f ω) ^ 2‖ₑ) = fun ω ↦ ((X ω ^ 2 : ℕ) : ℝ≥0∞) := funext fun ω ↦ by
      simp [f, Real.eNorm_eq_ofReal (sq_nonneg _)]
    rwa [heq]
  have hf_boch : ∫ ω, f ω ∂P = m := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ Nat.cast_nonneg (X ω))
      hf_meas.aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun ω ↦ by simp
  have hf2_boch : ∫ ω, (f ω) ^ 2 ∂P = (∫⁻ ω, ((X ω ^ 2 : ℕ) : ℝ≥0∞) ∂P).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (f ω))
      (hf_meas.pow_const 2).aestronglyMeasurable]
    congr 1
    exact lintegral_congr fun ω ↦ by simp [f]
  have hfsub_int : Integrable (fun ω ↦ (f ω) ^ 2 - (2 * m) * f ω) P :=
    hf2_int.sub (hf_int.const_mul (2 * m))
  have hvar_eq : ∫ ω, (f ω - m) ^ 2 ∂P = (∫ ω, (f ω) ^ 2 ∂P) - m ^ 2 := by
    have hexp : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ (f ω) ^ 2 - (2 * m) * f ω + m ^ 2 :=
      funext fun ω ↦ by ring
    rw [hexp, integral_add hfsub_int (integrable_const _),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      hf_boch, probReal_univ, smul_eq_mul, one_mul]
    ring
  have hvar_le : ∫ ω, (f ω - m) ^ 2 ∂P ≤ M₂ + m := by
    rw [hvar_eq, hf2_boch]; linarith
  let S : Set Ω := {ω | X ω < 2}
  have hSm : MeasurableSet S := measurableSet_lt hX measurable_const
  have hsq_int : Integrable (fun ω ↦ (f ω - m) ^ 2) P :=
    (hfsub_int.add (integrable_const (m ^ 2))).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [Pi.add_apply]; ring)
  have hset_le : (m / 2) ^ 2 * P.real S ≤ M₂ + m := by
    calc (m / 2) ^ 2 * P.real S
        = ∫ _ω in S, (m / 2) ^ 2 ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in S, (f ω - m) ^ 2 ∂P := by
          refine setIntegral_mono_on (integrableOn_const (by simp)) hsq_int.integrableOn hSm
            fun ω hω ↦ ?_
          have hX1 : f ω ≤ 1 := by
            have : X ω ≤ 1 := by change X ω < 2 at hω; omega
            change (X ω : ℝ) ≤ 1
            exact_mod_cast this
          have hdiff : m / 2 ≤ m - f ω := by linarith
          have hsq : (m / 2) ^ 2 ≤ (m - f ω) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiff 2
          linarith [show (f ω - m) ^ 2 = (m - f ω) ^ 2 by ring]
      _ ≤ ∫ ω, (f ω - m) ^ 2 ∂P :=
          setIntegral_le_integral hsq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      _ ≤ M₂ + m := hvar_le
  have hpos_m2 : 0 < (m / 2) ^ 2 := by positivity
  calc P.real S
      ≤ (M₂ + m) / (m / 2) ^ 2 := (le_div_iff₀' hpos_m2).mpr hset_le
    _ = 4 * M₂ / m ^ 2 + 4 / m := by field_simp [hm_pos.ne']; ring

/-- **Second-moment concentration** (`main.tex:705–709`): for `1 ≤ d`, `2 ≤ k`, and
`0 < δ ≤ 1 / (2 * (k - 1))`, with $R_n = n^{-1/d}$, $\lambda_n = n^{-1/(k-1)+\delta}$, and
$r_n = (\lambda_n / n)^{1/d}$, we have $\mathbb{P}(\hat{N}_k(r_n, R_n) \ge 2) \to 1$. -/
theorem tendsto_prob_two_le_torusNumIsolatedSubclusters {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k)
    {δ : ℝ} (hδ : 0 < δ) (hδ_le : δ ≤ 1 / (2 * ((k : ℝ) - 1))) :
    let R : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / (d : ℝ)))
    let r : ℕ → ℝ := fun n ↦
      (((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ)) / (n : ℝ)) ^ (1 / (d : ℝ))
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | 2 ≤ torusNumIsolatedSubclusters (r n) (R n) k ω}) atTop (𝓝 1) := by
  intro R r
  have hk1 : 1 ≤ k := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk1
  have hω_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  set c₁ : ℝ := Real.exp (-((2 : ℝ) ^ d * unitBallVolume d)) *
    ((unitBallVolume d / (2 : ℝ) ^ d) ^ (k - 1)) / (Nat.factorial k : ℝ)
  have hc₁_pos : 0 < c₁ := by positivity
  set C₂ : ℝ := (4 : ℝ) ^ d * unitBallVolume d *
    ((((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (2 * (k - 1))) /
      ((Nat.factorial k : ℝ) ^ 2)))
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hneg_exp : -(1 / ((k : ℝ) - 1)) + δ < 0 := by
    have h1 : 1 / (2 * ((k : ℝ) - 1)) < 1 / ((k : ℝ) - 1) := by
      rw [one_div_lt_one_div (by positivity) hkm1_pos]; linarith
    linarith
  have hlam_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp [neg_neg]
  have hR_zero : Tendsto R atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (one_div_pos.mpr hd_pos)).comp tendsto_natCast_atTop_atTop
  have hgrow : Tendsto (fun n : ℕ ↦ c₁ * (n : ℝ) ^ (((k : ℝ) - 1) * δ)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc₁_pos
      ((tendsto_rpow_atTop (mul_pos hkm1_pos hδ)).comp tendsto_natCast_atTop_atTop)
  have hbd_zero : Tendsto (fun n : ℕ ↦
      (4 * C₂ / c₁ ^ 2) * (n : ℝ)⁻¹ +
        (4 / c₁) * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (4 * C₂ / c₁ ^ 2) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (4 * C₂ / c₁ ^ 2)
      rwa [mul_zero] at h
    have h2 : Tendsto (fun n : ℕ ↦ (4 / c₁) * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (mul_pos hkm1_pos hδ)).comp
        tendsto_natCast_atTop_atTop).const_mul (4 / c₁)
      rwa [mul_zero] at h
    simpa [add_zero] using h1.add h2
  have hcompl_zero : Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumIsolatedSubclusters (r n) (R n) k ω < 2}) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hbd_zero
    filter_upwards [eventually_ge_atTop 1,
      hlam_zero.eventually (eventually_le_nhds
        (show 0 < (1 / ((k - 1 : ℕ) : ℝ)) ^ d by rw [hkm1_cast]; positivity)),
      hR_zero.eventually (eventually_lt_nhds (zero_lt_one (α := ℝ))),
      hgrow.eventually (eventually_ge_atTop (4 : ℝ))] with n hn1 hlam_le hR_lt1 hgrow4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    set lam : ℝ := (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hn_pos _
    have hR_pos : 0 < R n := Real.rpow_pos_of_pos hn_pos _
    have hr_pos : 0 < r n := Real.rpow_pos_of_pos (div_pos hlam_pos hn_pos) _
    have hRd : (R n) ^ d = (n : ℝ)⁻¹ := by
      rw [show (R n) ^ d = (R n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
      dsimp only [R]
      rw [← Real.rpow_mul hn_pos.le, neg_mul, one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
    have hrd : (r n) ^ d = lam / (n : ℝ) := by
      rw [show (r n) ^ d = (r n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
      dsimp only [r]
      rw [← Real.rpow_mul (div_pos hlam_pos hn_pos).le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
    have hnRd : (n : ℝ) * (R n) ^ d = 1 := by rw [hRd, mul_inv_cancel₀ hn_pos.ne']
    have hnrd : (n : ℝ) * (r n) ^ d = lam := by rw [hrd, mul_div_cancel₀ _ hn_pos.ne']
    have hkr : ((k - 1 : ℕ) : ℝ) * r n ≤ R n := by
      have hpow : (((k - 1 : ℕ) : ℝ) * r n) ^ d ≤ (R n) ^ d := by
        rw [mul_pow, hrd, hRd, div_eq_mul_inv, ← mul_assoc]
        have h1 : (((k - 1 : ℕ) : ℝ) ^ d) * lam ≤ 1 := by
          have hpos_km1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) ^ d := by rw [hkm1_cast]; positivity
          have := mul_le_mul_of_nonneg_left hlam_le hpos_km1.le
          rwa [one_div, inv_pow, mul_inv_cancel₀ hpos_km1.ne'] at this
        calc (((k - 1 : ℕ) : ℝ) ^ d * lam) * (n : ℝ)⁻¹
            ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hn_pos.le)
          _ = (n : ℝ)⁻¹ := one_mul _
      by_contra hgt
      push Not at hgt
      exact (pow_lt_pow_left₀ hgt hR_pos.le (by omega : d ≠ 0)).not_ge hpow
    have hrR : r n ≤ R n := by
      have h1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
      nlinarith
    have hr_half : r n / 2 < 1 / 2 := by linarith
    have hnlam_pow : (n : ℝ) * lam ^ (k - 1) = (n : ℝ) ^ (((k : ℝ) - 1) * δ) := by
      calc (n : ℝ) * lam ^ (k - 1)
          = (n : ℝ) ^ (1 : ℝ) *
              (n : ℝ) ^ ((-(1 / ((k : ℝ) - 1)) + δ) * ((k - 1 : ℕ) : ℝ)) := by
            dsimp only [lam]
            rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        _ = (n : ℝ) ^ (1 + (-(1 / ((k : ℝ) - 1)) + δ) * ((k - 1 : ℕ) : ℝ)) :=
            (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (((k : ℝ) - 1) * δ) := by
            congr 1
            rw [hkm1_cast]
            field_simp [hkm1_pos.ne']
            ring
    have hE_lt : ∫⁻ ω, (torusNumIsolatedSubclusters (r n) (R n) k ω : ℝ≥0∞)
        ∂poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d) < ∞ := by
      rw [lintegral_torusNumIsolatedSubclusters hd (r n) (R n) k (n : ℝ≥0)]
      have hint_le : ∫⁻ x : Fin k → FlatTorus d,
          {x : Fin k → FlatTorus d | (SimpleGraph.geometricGraph x (r n)).Connected}.indicator
            (fun x ↦ (ENNReal.expNeg
              ((n : ℝ≥0∞) * flatTorusHaarMeasure d (⋃ i, Metric.closedBall (x i) (R n))) : ℝ≥0∞)) x
          ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) ≤ 1 := by
        calc _ ≤ ∫⁻ _x : Fin k → FlatTorus d, (1 : ℝ≥0∞)
              ∂Measure.pi (fun _ : Fin k ↦ flatTorusHaarMeasure d) := by
                refine lintegral_mono fun x ↦ ?_
                by_cases hx : (SimpleGraph.geometricGraph x (r n)).Connected
                · rw [indicator_of_mem hx]
                  exact ENNReal.coe_le_one_iff.mpr (ENNReal.expNeg_le_one _)
                · rw [indicator_of_notMem hx]; exact zero_le
          _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
      exact lt_of_le_of_lt (mul_le_mul_right hint_le _) <| by
        rw [mul_one]
        exact ENNReal.div_lt_top (ENNReal.pow_ne_top ENNReal.coe_ne_top)
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    have hE_ge_enn :=
      lintegral_torusNumIsolatedSubclusters_ge hd hk1 hr_pos.le hrR hr_half (n : ℝ≥0)
    have hE_alg : Real.exp (-((n : ℝ) * (2 * R n) ^ d * unitBallVolume d)) *
        ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
        (((r n / 2) ^ d * unitBallVolume d) ^ (k - 1)) = c₁ * (n : ℝ) * lam ^ (k - 1) := by
      have hexp_arg : (n : ℝ) * (2 * R n) ^ d * unitBallVolume d =
          (2 : ℝ) ^ d * unitBallVolume d := by
        rw [mul_pow, show (n : ℝ) * ((2 : ℝ) ^ d * (R n) ^ d) * unitBallVolume d =
          (2 : ℝ) ^ d * unitBallVolume d * ((n : ℝ) * (R n) ^ d) by ring, hnRd, mul_one]
      have hpow_r : ((r n / 2) ^ d * unitBallVolume d) ^ (k - 1) =
          ((r n) ^ d) ^ (k - 1) * (unitBallVolume d / (2 : ℝ) ^ d) ^ (k - 1) := by
        rw [div_pow, show (r n) ^ d / (2 : ℝ) ^ d * unitBallVolume d =
          (r n) ^ d * (unitBallVolume d / (2 : ℝ) ^ d) by ring, mul_pow]
      have hn_r : (n : ℝ) ^ k * ((r n) ^ d) ^ (k - 1) = (n : ℝ) * lam ^ (k - 1) := by
        rw [← hnrd, mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk1]
      rw [hexp_arg, hpow_r]
      calc Real.exp (-((2 : ℝ) ^ d * unitBallVolume d)) *
              ((n : ℝ) ^ k / (Nat.factorial k : ℝ)) *
              (((r n) ^ d) ^ (k - 1) * (unitBallVolume d / (2 : ℝ) ^ d) ^ (k - 1))
          = (Real.exp (-((2 : ℝ) ^ d * unitBallVolume d)) *
              ((unitBallVolume d / (2 : ℝ) ^ d) ^ (k - 1)) / (Nat.factorial k : ℝ)) *
              ((n : ℝ) ^ k * ((r n) ^ d) ^ (k - 1)) := by ring
        _ = c₁ * (n : ℝ) * lam ^ (k - 1) := by rw [hn_r]; ring
    set m : ℝ := (∫⁻ ω, (torusNumIsolatedSubclusters (r n) (R n) k ω : ℝ≥0∞)
      ∂poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).toReal
    have hm_ge_c₁ : c₁ * (n : ℝ) * lam ^ (k - 1) ≤ m := by
      rw [NNReal.coe_natCast, hE_alg] at hE_ge_enn
      have h := ENNReal.toReal_mono hE_lt.ne hE_ge_enn
      rwa [ENNReal.toReal_ofReal (by positivity)] at h
    have hm_ge4 : 4 ≤ m := by
      have : c₁ * (n : ℝ) ^ (((k : ℝ) - 1) * δ) = c₁ * (n : ℝ) * lam ^ (k - 1) := by
        rw [← hnlam_pow, mul_assoc]
      linarith
    have hfac :=
      lintegral_torusNumIsolatedSubclusters_mul_pred_le hd hk1 hr_pos.le hrR hkr (n : ℝ≥0)
    set M₂ : ℝ := C₂ * (n : ℝ) * lam ^ (2 * (k - 1))
    have hM₂_alg : ((n : ℝ) ^ (2 * k) / ((Nat.factorial k : ℝ) ^ 2)) *
        ((4 * R n) ^ d * unitBallVolume d) *
        (((((k - 1 : ℕ) : ℝ) * r n) ^ d * unitBallVolume d) ^ (2 * (k - 1))) = M₂ := by
      have h1 : ((((k - 1 : ℕ) : ℝ) * r n) ^ d * unitBallVolume d) ^ (2 * (k - 1)) =
          (((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (2 * (k - 1)))) *
            ((r n) ^ d) ^ (2 * (k - 1)) := by
        simp only [mul_pow]; ring
      have h2 : (n : ℝ) ^ (2 * k) * (R n) ^ d * ((r n) ^ d) ^ (2 * (k - 1)) =
          (n : ℝ) * lam ^ (2 * (k - 1)) := by
        have hexp_n : 2 * k = 1 + 1 + 2 * (k - 1) := by omega
        rw [hexp_n, pow_add, pow_add, pow_one, ← hnrd, mul_pow]
        calc (n : ℝ) * (n : ℝ) * (n : ℝ) ^ (2 * (k - 1)) * (R n) ^ d *
              ((r n) ^ d) ^ (2 * (k - 1))
            = (n : ℝ) * ((n : ℝ) * (R n) ^ d) *
              ((n : ℝ) ^ (2 * (k - 1)) * ((r n) ^ d) ^ (2 * (k - 1))) := by ring
          _ = (n : ℝ) * ((n : ℝ) ^ (2 * (k - 1)) * ((r n) ^ d) ^ (2 * (k - 1))) := by
              rw [hnRd, mul_one]
      rw [mul_pow, h1]
      calc ((n : ℝ) ^ (2 * k) / (Nat.factorial k : ℝ) ^ 2) *
              ((4 : ℝ) ^ d * (R n) ^ d * unitBallVolume d) *
              (((((k - 1 : ℕ) : ℝ) ^ d * unitBallVolume d) ^ (2 * (k - 1))) *
                ((r n) ^ d) ^ (2 * (k - 1)))
          = C₂ * ((n : ℝ) ^ (2 * k) * (R n) ^ d * ((r n) ^ d) ^ (2 * (k - 1))) := by
              dsimp only [C₂]; ring
        _ = M₂ := by rw [h2]; dsimp only [M₂]; ring
    rw [NNReal.coe_natCast, hM₂_alg] at hfac
    have hcheb := probReal_lt_two_le_of_factorial_moment
      (measurable_torusNumIsolatedSubclusters d (r n) (R n) k)
      (by positivity : 0 ≤ M₂) hE_lt hfac hm_ge4
    have hterm1 : 4 * M₂ / m ^ 2 ≤ (4 * C₂ / c₁ ^ 2) * (n : ℝ)⁻¹ := by
      have hm2 : (c₁ * (n : ℝ) * lam ^ (k - 1)) ^ 2 ≤ m ^ 2 :=
        pow_le_pow_left₀ (by positivity) hm_ge_c₁ 2
      have hdenom_pos : 0 < (c₁ * (n : ℝ) * lam ^ (k - 1)) ^ 2 := by positivity
      calc 4 * M₂ / m ^ 2
          ≤ 4 * M₂ / (c₁ * (n : ℝ) * lam ^ (k - 1)) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) hdenom_pos hm2
        _ = (4 * C₂ / c₁ ^ 2) * (n : ℝ)⁻¹ := by
            dsimp only [M₂]
            rw [show (2 * (k - 1)) = (k - 1) * 2 by ring, pow_mul]
            field_simp [hc₁_pos.ne', hn_pos.ne', (pow_pos hlam_pos (k - 1)).ne']
    have hterm2 : 4 / m ≤ (4 / c₁) * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ)) := by
      have hdenom : 0 < c₁ * (n : ℝ) ^ (((k : ℝ) - 1) * δ) := by positivity
      have hm_ge' : c₁ * (n : ℝ) ^ (((k : ℝ) - 1) * δ) ≤ m := by
        rwa [← hnlam_pow, ← mul_assoc]
      calc 4 / m
          ≤ 4 / (c₁ * (n : ℝ) ^ (((k : ℝ) - 1) * δ)) :=
            div_le_div_of_nonneg_left (by norm_num) hdenom hm_ge'
        _ = (4 / c₁) * (n : ℝ) ^ (-(((k : ℝ) - 1) * δ)) := by
            rw [Real.rpow_neg hn_pos.le, div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]
    exact hcheb.trans (add_le_add hterm1 hterm2)
  have h1 : Tendsto (fun n : ℕ ↦ 1 -
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | torusNumIsolatedSubclusters (r n) (R n) k ω < 2}) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hcompl_zero
  rw [sub_zero] at h1
  refine h1.congr fun n ↦ ?_
  have hmeas : MeasurableSet {ω : PointConfig (FlatTorus d) |
      2 ≤ torusNumIsolatedSubclusters (r n) (R n) k ω} :=
    measurableSet_le measurable_const (measurable_torusNumIsolatedSubclusters d (r n) (R n) k)
  have hcompl_eq : {ω : PointConfig (FlatTorus d) |
      torusNumIsolatedSubclusters (r n) (R n) k ω < 2} =
      {ω : PointConfig (FlatTorus d) |
        2 ≤ torusNumIsolatedSubclusters (r n) (R n) k ω}ᶜ := by
    ext ω; simp [not_le]
  rw [hcompl_eq, probReal_compl_eq_one_sub hmeas]
  ring

/-- **Lower-bound half of Theorem 6.6** (`main.tex:711`): for all `1 ≤ d`, `2 ≤ k`, and `0 < ε`,
$\lim_{n \to \infty} \mathbb{P}(\Pi^{(k)}_{\max} \ge n^{1/(d(k-1)) - \varepsilon}) = 1$. -/
theorem tendsto_torusKClusterMaxPi_lower {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) {ε : ℝ}
    (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦
      (poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d)).real
        {ω | (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) ≤
          torusKClusterMaxPi d k ω}) atTop (𝓝 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set δ : ℝ := min ((d : ℝ) * ε / 2) (1 / (2 * ((k : ℝ) - 1)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ ≤ (d : ℝ) * ε / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (2 * ((k : ℝ) - 1)) := min_le_right _ _
  let R : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (-(1 / (d : ℝ)))
  let r : ℕ → ℝ := fun n ↦
    (((n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ)) / (n : ℝ)) ^ (1 / (d : ℝ))
  have hisol := tendsto_prob_two_le_torusNumIsolatedSubclusters hd hk hδ hδ_le2
  have hneg_exp : -(1 / ((k : ℝ) - 1)) + δ < 0 := by
    have h1 : 1 / (2 * ((k : ℝ) - 1)) < 1 / ((k : ℝ) - 1) := by
      rw [one_div_lt_one_div (by positivity) hkm1_pos]; linarith
    linarith
  have hlam_zero : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
    exact h.congr fun n ↦ by simp [neg_neg]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hisol tendsto_const_nhds ?_
    (Eventually.of_forall fun n ↦ by
      simpa [Measure.real] using ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := poissonConfigMeasure (n : ℝ≥0) (flatTorusHaarMeasure d))))
  filter_upwards [eventually_ge_atTop 1,
    hlam_zero.eventually (eventually_le_nhds (zero_lt_one (α := ℝ)))] with n hn1 hlam_le1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hR_pos : 0 < R n := Real.rpow_pos_of_pos hn_pos _
  have hr_pos : 0 < r n := Real.rpow_pos_of_pos (by positivity) _
  have hRd : (R n) ^ d = (n : ℝ)⁻¹ := by
    rw [show (R n) ^ d = (R n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
    dsimp only [R]
    rw [← Real.rpow_mul hn_pos.le, neg_mul, one_div_mul_cancel hd_pos.ne', Real.rpow_neg_one]
  have hrd : (r n) ^ d = (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ) / (n : ℝ) := by
    rw [show (r n) ^ d = (r n) ^ (d : ℝ) from (Real.rpow_natCast _ d).symm]
    dsimp only [r]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hd_pos.ne', Real.rpow_one]
  have hrR : r n ≤ R n := by
    have hpow : (r n) ^ d ≤ (R n) ^ d := by
      rw [hrd, hRd, div_eq_mul_inv]
      calc (n : ℝ) ^ (-(1 / ((k : ℝ) - 1)) + δ) * (n : ℝ)⁻¹
          ≤ 1 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hlam_le1 (inv_nonneg.mpr hn_pos.le)
        _ = (n : ℝ)⁻¹ := one_mul _
    by_contra hgt
    push Not at hgt
    exact (pow_lt_pow_left₀ hgt hR_pos.le (by omega : d ≠ 0)).not_ge hpow
  have hratio_ge : (n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) ≤ R n / r n := by
    have hpow_ge : ((n : ℝ) ^ (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε)) ^ d ≤ (R n / r n) ^ d := by
      rw [div_pow, hRd, hrd, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
        div_div_eq_mul_div, inv_mul_cancel₀ hn_pos.ne']
      conv_rhs => rw [one_div, ← Real.rpow_neg hn_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
      have hexp : (1 / ((d : ℝ) * ((k : ℝ) - 1)) - ε) * (d : ℝ) =
          1 / ((k : ℝ) - 1) - (d : ℝ) * ε := by
        field_simp [hd_pos.ne', hkm1_pos.ne']
      rw [hexp]
      linarith
    by_contra hlt
    push Not at hlt
    exact (pow_lt_pow_left₀ hlt (div_pos hR_pos hr_pos).le (by omega : d ≠ 0)).not_ge hpow_ge
  refine measureReal_mono fun ω hω ↦ ?_
  let r_nn : ℝ≥0 := ⟨r n, hr_pos.le⟩
  let R_nn : ℝ≥0 := ⟨R n, hR_pos.le⟩
  have hhr : r_nn ≤ R_nn := NNReal.coe_le_coe.mp hrR
  have hdiv := div_le_torusKClusterMaxPi_of_two_le_isolated hk hhr hω
  exact hratio_ge.trans hdiv

end LowerBoundScaling

end Papers.arxiv_2310_00350
