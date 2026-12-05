module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Borisov, Andrey Piatnitski, Elena
   Zhizhina, "Non-local convolution type operators with potential: essential and infinite
   discrete spectrum", arXiv:2311.08906v1, https://arxiv.org/abs/2311.08906v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.EssentialMinimax.Minimax
public import Papers.arxiv_2311_08906.Defs
public import Papers.arxiv_2311_08906.DiscreteSpectrumTestFun

import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Papers.arxiv_2311_08906.EssentialSpectrum
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dyadic Fourier-Shell Estimate and Upper Discrete-Spectrum Minimax Bridge

Dyadic frequency-shell lower bound `th_enforces_single_scale` for modulated rescaled test
functions `scaledTestLp`, Fourier-side Cauchy--Schwarz off-diagonal control
`norm_inner_convolutionOp_sub_le`, and the minimax/sign-flip accumulation bridge
`infinite_upper_discreteSpectrum_of_orthonormal_offDiag`.

## Main declarations

* `Papers.«arxiv-2311.08906».th_enforces_single_scale`
* `Papers.«arxiv-2311.08906».norm_inner_convolutionOp_sub_le`
* `Papers.«arxiv-2311.08906».infinite_upper_discreteSpectrum_of_orthonormal_offDiag`

## Source correspondence

* `main.tex` (`arXiv:2311.08906`):
  Section 4 (`\eqref{A_bis0}`--`\eqref{A}`, `main.tex:536-598`, `657-685`).

-/

public section

noncomputable section

open MeasureTheory Filter Set Topology ContinuousLinearMap FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate SchwartzMap

namespace Papers.arxiv_2311_08906

section DyadicShell

variable {d : ℕ}

private theorem volume_singleton_zero (hd : 0 < d) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ({0} : Set (EuclideanSpace ℝ (Fin d))) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) zero_le
  rw [zero_add]
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let C : ℝ := √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hvol (r : ℝ) (hr : 0 < r) :
      (volume : Measure (EuclideanSpace ℝ (Fin d))) {0} ≤ ENNReal.ofReal (r ^ d * C) := by
    refine (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_closedBall_self hr.le))).trans ?_
    rw [EuclideanSpace.volume_closedBall, Fintype.card_fin,
      ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (pow_nonneg hr.le d)]
  have htend : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ d * C)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ d * C)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal ((0 : ℝ) ^ d * C))) :=
      ((ENNReal.continuous_ofReal.comp ((continuous_id.pow d).mul_const C)).tendsto 0).mono_left
        nhdsWithin_le_nhds
    simpa [zero_pow hd.ne', ENNReal.ofReal_zero] using h0
  obtain ⟨r, hr_lt, hr_pos⟩ := ((htend.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  exact (hvol r hr_pos).trans hr_lt.le

private theorem abs_aMax_le (a : EuclideanSpace ℝ (Fin d) → ℂ) :
    |aMax a| ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
  have ha0 : -(∫ z, ‖a z‖) ≤ kernelFourierRe a 0 := by
    rw [kernelFourierRe_def]
    linarith [(abs_le.mp (Complex.abs_re_le_norm (kernelFourier a 0))).1,
      norm_kernelFourier_le a 0]
  have ha1 : kernelFourierRe a 0 ≤ aMax a := kernelFourierRe_le_aMax a 0
  have ha2 : aMax a ≤ ∫ z, ‖a z‖ := by
    rw [aMax_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨η, rfl⟩
    rw [kernelFourierRe_def]
    exact (abs_le.mp (Complex.abs_re_le_norm (kernelFourier a η))).2.trans
      (norm_kernelFourier_le a η)
  exact abs_le.mpr ⟨by linarith, ha2⟩

private theorem aMax_sub_kernelFourierRe_le (a : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖aMax a - kernelFourierRe a ξ‖ ≤ 2 * ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
  rw [Real.norm_eq_abs]
  have h1 : |kernelFourierRe a ξ| ≤ ∫ z : EuclideanSpace ℝ (Fin d), ‖a z‖ := by
    rw [kernelFourierRe_def]
    exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a ξ)
  exact (abs_sub _ _).trans (by linarith [abs_aMax_le a])

private theorem schwartz_sq_rpow_decay (d : ℕ) {α : ℝ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ‖f x‖ ^ 2 ≤ C * (1 + ‖x‖) ^ (-((d : ℝ) + α + 1)) := by
  let k : ℕ := ⌈((d : ℝ) + α + 1) / 2⌉₊
  have hk_ge : ((d : ℝ) + α + 1) / 2 ≤ (k : ℝ) := Nat.le_ceil _
  let S : ℝ := (Finset.Iic (k, 0)).sup (fun p ↦ SchwartzMap.seminorm ℂ p.1 p.2) f
  have hS_nonneg : 0 ≤ S := apply_nonneg _ f
  let K : ℝ := 2 ^ k * S
  have hK_nonneg : 0 ≤ K := by positivity
  refine ⟨K ^ 2 + 1, by positivity, fun x ↦ ?_⟩
  have hbound : (1 + ‖x‖) ^ k * ‖f x‖ ≤ K := by
    simpa [K, S, norm_iteratedFDeriv_zero] using
      SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (k, 0)) (k := k) (n := 0)
        le_rfl le_rfl f x
  have h1_pos : (0 : ℝ) < 1 + ‖x‖ := by linarith [norm_nonneg x]
  have h1_ge : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hsq : (1 + ‖x‖) ^ (2 * k) * ‖f x‖ ^ 2 ≤ K ^ 2 := by
    have hmul : ((1 + ‖x‖) ^ k * ‖f x‖) ^ 2 ≤ K ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbound 2
    rw [mul_pow, ← pow_mul, mul_comm k 2] at hmul
    exact hmul
  have hpow_le : ‖f x‖ ^ 2 ≤ K ^ 2 * (1 + ‖x‖) ^ (-(2 * (k : ℝ))) := by
    rw [Real.rpow_neg h1_pos.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    rw [mul_comm (‖f x‖ ^ 2), show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
    exact hsq
  have hexp_le : -(2 * (k : ℝ)) ≤ -((d : ℝ) + α + 1) := by linarith
  have hrpow_le : (1 + ‖x‖) ^ (-(2 * (k : ℝ))) ≤ (1 + ‖x‖) ^ (-((d : ℝ) + α + 1)) :=
    Real.rpow_le_rpow_of_exponent_le h1_ge hexp_le
  have hK_le : K ^ 2 * (1 + ‖x‖) ^ (-((d : ℝ) + α + 1)) ≤
      (K ^ 2 + 1) * (1 + ‖x‖) ^ (-((d : ℝ) + α + 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h1_pos.le _)
  exact (hpow_le.trans (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg K))).trans hK_le

private theorem geom_sum_inv_two_le (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m ≤ 2 := by
  have hne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  rw [geom_sum_eq hne]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  calc ((1 / 2 : ℝ) ^ N - 1) / ((1 / 2 : ℝ) - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
    _ ≤ 2 := by linarith

private theorem geom_sum_rpow_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ m ≤ (1 - q)⁻¹ := by
  rw [geom_sum_eq hq1.ne]
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  have hnn : 0 ≤ q ^ N := pow_nonneg hq0.le N
  calc (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
        rw [← neg_div_neg_eq, neg_sub, neg_sub]
    _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith) hsub.le
    _ = (1 - q)⁻¹ := one_div (1 - q)

private theorem sum_dyadic_shell_le {A p : ℝ} (hA : 0 < A) (hp : 0 < p) (N : ℕ) :
    ∑ j ∈ Finset.range N, (A * (1 / 2 : ℝ) ^ (j + 1)) ^ p *
        (1 + A * (1 / 2 : ℝ) ^ (j + 1)) ^ (-(p + 1)) ≤
      2 + (1 - (1 / 2 : ℝ) ^ p)⁻¹ := by
  let t : ℕ → ℝ := fun j ↦ A * (1 / 2 : ℝ) ^ (j + 1)
  let f : ℕ → ℝ := fun j ↦ t j ^ p * (1 + t j) ^ (-(p + 1))
  let q : ℝ := (1 / 2 : ℝ) ^ p
  have ht_pos (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) hp
  have hq_sub : 0 < 1 - q := sub_pos.mpr hq_lt
  have hf_le_rpow (j : ℕ) : f j ≤ t j ^ p := by
    have h1 : (1 + t j) ^ (-(p + 1)) ≤ 1 := by
      calc (1 + t j) ^ (-(p + 1)) ≤ (1 : ℝ) ^ (-(p + 1)) :=
            Real.rpow_le_rpow_of_nonpos one_pos (by linarith [ht_pos j]) (by linarith)
        _ = 1 := Real.one_rpow _
    exact mul_le_of_le_one_right (Real.rpow_nonneg (ht_pos j).le p) h1
  have hf_le_inv (j : ℕ) : f j ≤ (t j)⁻¹ := by
    have h1 : (1 + t j) ^ (-(p + 1)) ≤ t j ^ (-(p + 1)) :=
      Real.rpow_le_rpow_of_nonpos (ht_pos j) (by linarith) (by linarith)
    calc f j ≤ t j ^ p * t j ^ (-(p + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (ht_pos j).le p)
      _ = t j ^ (-1 : ℝ) := by rw [← Real.rpow_add (ht_pos j)]; congr 1; ring
      _ = (t j)⁻¹ := Real.rpow_neg_one (t j)
  have hf_nonneg (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  by_cases hA2 : t 0 < 1
  · have hterm (j : ℕ) : f j ≤ q ^ j := by
      have htj : t j ≤ (1 / 2 : ℝ) ^ j := by
        calc t j = t 0 * (1 / 2 : ℝ) ^ j := by
              dsimp [t]; rw [pow_one, pow_succ']; ring
          _ ≤ 1 * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_right hA2.le (by positivity)
          _ = (1 / 2 : ℝ) ^ j := one_mul _
      have hrpow : t j ^ p ≤ ((1 / 2 : ℝ) ^ j) ^ p :=
        Real.rpow_le_rpow (ht_pos j).le htj hp.le
      have hpow_eq : ((1 / 2 : ℝ) ^ j) ^ p = q ^ j := by
        dsimp [q]
        rw [← Real.rpow_natCast (1 / 2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact (hf_le_rpow j).trans (hrpow.trans_eq hpow_eq)
    calc ∑ j ∈ Finset.range N, f j
        ≤ ∑ j ∈ Finset.range N, q ^ j := Finset.sum_le_sum fun j _ ↦ hterm j
      _ ≤ (1 - q)⁻¹ := geom_sum_rpow_le hq_pos hq_lt N
      _ ≤ 2 + (1 - q)⁻¹ := by linarith
  · have h1_le_t0 : 1 ≤ t 0 := not_lt.mp hA2
    have hex : ∃ k : ℕ, t k < 1 := by
      have htend : Tendsto t atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
        simpa [t, pow_succ', mul_assoc] using (tendsto_const_nhds (x := A * (1 / 2))).mul h0
      exact (htend.eventually (Iio_mem_nhds one_pos)).exists
    classical
    let k₀ : ℕ := Nat.find hex
    have hk₀_lt : t k₀ < 1 := Nat.find_spec hex
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      linarith [hk0 ▸ hk₀_lt]
    have hge_pred : 1 ≤ t (k₀ - 1) := not_lt.mp (Nat.find_min hex (Nat.sub_lt hk₀_pos one_pos))
    have hlo_sum : ∑ j ∈ Finset.range k₀, f j ≤ 2 := by
      have hterm (j : ℕ) (hj : j ∈ Finset.range k₀) : f j ≤ (1 / 2 : ℝ) ^ (k₀ - 1 - j) := by
        rw [Finset.mem_range] at hj
        have hrel : t j = t (k₀ - 1) * (2 : ℝ) ^ (k₀ - 1 - j) := by
          dsimp [t]
          have hadd : (j + 1) + (k₀ - 1 - j) = k₀ := by omega
          have hsub : (k₀ - 1 + 1) = k₀ := by omega
          rw [hsub]
          calc A * (1 / 2 : ℝ) ^ (j + 1)
              = A * ((1 / 2 : ℝ) ^ (j + 1) * ((1 / 2 : ℝ) * 2) ^ (k₀ - 1 - j)) := by norm_num
            _ = A * (((1 / 2 : ℝ) ^ (j + 1) * (1 / 2 : ℝ) ^ (k₀ - 1 - j)) *
                  (2 : ℝ) ^ (k₀ - 1 - j)) := by rw [mul_pow]; ring
            _ = A * ((1 / 2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k₀ - 1 - j)) := by rw [← pow_add, hadd]
            _ = A * (1 / 2 : ℝ) ^ k₀ * (2 : ℝ) ^ (k₀ - 1 - j) := by ring
        have htj_ge : (2 : ℝ) ^ (k₀ - 1 - j) ≤ t j := by
          calc (2 : ℝ) ^ (k₀ - 1 - j) = 1 * (2 : ℝ) ^ (k₀ - 1 - j) := (one_mul _).symm
            _ ≤ t (k₀ - 1) * (2 : ℝ) ^ (k₀ - 1 - j) :=
                mul_le_mul_of_nonneg_right hge_pred (by positivity)
            _ = t j := hrel.symm
        have hinv : (t j)⁻¹ ≤ (1 / 2 : ℝ) ^ (k₀ - 1 - j) := by
          rw [one_div, inv_pow]
          exact inv_anti₀ (by positivity) htj_ge
        exact (hf_le_inv j).trans hinv
      calc ∑ j ∈ Finset.range k₀, f j
          ≤ ∑ j ∈ Finset.range k₀, (1 / 2 : ℝ) ^ (k₀ - 1 - j) := Finset.sum_le_sum hterm
        _ = ∑ m ∈ Finset.range k₀, (1 / 2 : ℝ) ^ m :=
            Finset.sum_range_reflect (fun m ↦ (1 / 2 : ℝ) ^ m) k₀
        _ ≤ 2 := geom_sum_inv_two_le k₀
    rcases le_total N k₀ with hNk | hkN
    · calc ∑ j ∈ Finset.range N, f j
          ≤ ∑ j ∈ Finset.range k₀, f j :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hNk) fun j _ _ ↦ hf_nonneg j
        _ ≤ 2 := hlo_sum
        _ ≤ 2 + (1 - q)⁻¹ := by linarith [inv_pos.mpr hq_sub]
    · have hhi_sum : ∑ j ∈ Finset.Ico k₀ N, f j ≤ (1 - q)⁻¹ := by
        have hterm (j : ℕ) (hj : j ∈ Finset.Ico k₀ N) : f j ≤ q ^ (j - k₀) := by
          rw [Finset.mem_Ico] at hj
          have htj : t j ≤ (1 / 2 : ℝ) ^ (j - k₀) := by
            dsimp [t]
            have hadd : k₀ + 1 + (j - k₀) = j + 1 := by omega
            calc A * (1 / 2 : ℝ) ^ (j + 1)
                = (A * (1 / 2 : ℝ) ^ (k₀ + 1)) * (1 / 2 : ℝ) ^ (j - k₀) := by
                  rw [mul_assoc, ← pow_add, hadd]
              _ ≤ 1 * (1 / 2 : ℝ) ^ (j - k₀) :=
                  mul_le_mul_of_nonneg_right hk₀_lt.le (by positivity)
              _ = (1 / 2 : ℝ) ^ (j - k₀) := one_mul _
          have hrpow : t j ^ p ≤ ((1 / 2 : ℝ) ^ (j - k₀)) ^ p :=
            Real.rpow_le_rpow (ht_pos j).le htj hp.le
          have hpow_eq : ((1 / 2 : ℝ) ^ (j - k₀)) ^ p = q ^ (j - k₀) := by
            dsimp [q]
            rw [← Real.rpow_natCast (1 / 2 : ℝ) (j - k₀), ← Real.rpow_mul (by norm_num),
              mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
          exact (hf_le_rpow j).trans (hrpow.trans_eq hpow_eq)
        calc ∑ j ∈ Finset.Ico k₀ N, f j
            ≤ ∑ j ∈ Finset.Ico k₀ N, q ^ (j - k₀) := Finset.sum_le_sum hterm
          _ = ∑ m ∈ Finset.range (N - k₀), q ^ m := by
              rw [Finset.sum_Ico_eq_sum_range]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              simp
          _ ≤ (1 - q)⁻¹ := geom_sum_rpow_le hq_pos hq_lt (N - k₀)
      rw [← Finset.sum_range_add_sum_Ico f hkN]
      exact add_le_add hlo_sum hhi_sum

private theorem setIntegral_le_sum_of_subset_iUnion {E : Type*}
    [MeasurableSpace E] {μ : Measure E} {g : E → ℝ} (hg_nonneg : ∀ x, 0 ≤ g x)
    (hg_int : Integrable g μ) {s : Set E} (hs : MeasurableSet s) {A : ℕ → Set E}
    (hA : ∀ j, MeasurableSet (A j)) (N : ℕ) (hsub : s ⊆ ⋃ j ∈ Finset.range N, A j) :
    ∫ x in s, g x ∂μ ≤ ∑ j ∈ Finset.range N, ∫ x in A j, g x ∂μ := by
  have hind : ∀ x : E, s.indicator g x ≤ ∑ j ∈ Finset.range N, (A j).indicator g x := by
    intro x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
      obtain ⟨j, hj_ran, hj_mem⟩ := Set.mem_iUnion₂.mp (hsub hx)
      exact (Set.indicator_of_mem hj_mem g).symm.trans_le
        (Finset.single_le_sum (fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x) hj_ran)
    · rw [Set.indicator_of_notMem hx]
      exact Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) x
  have hint_sum : Integrable (fun x : E ↦ ∑ j ∈ Finset.range N, (A j).indicator g x) μ :=
    integrable_finsetSum _ fun j _ ↦ hg_int.indicator (hA j)
  have hmono := integral_mono (hg_int.indicator hs) hint_sum hind
  rw [integral_indicator hs, integral_finsetSum _ fun j _ ↦ hg_int.indicator (hA j)] at hmono
  refine hmono.trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ integral_indicator (hA j)

private theorem closedBall_sdiff_closedBall_subset_dyadic {d : ℕ} {ϑ : ℝ} (N : ℕ) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) ϑ \
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (ϑ * (1 / 2 : ℝ) ^ N) ⊆
      ⋃ j ∈ Finset.range N, annulus d (ϑ * (1 / 2 : ℝ) ^ (j + 1)) := by
  intro ξ hξ
  simp only [Set.mem_sdiff, Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  rcases Nat.eq_zero_or_pos N with rfl | hN_pos
  · simp only [pow_zero, mul_one] at hξ
    exact absurd hξ.1 (not_le_of_gt hξ.2)
  · have hex : ∃ j : ℕ, j < N ∧ ϑ * (1 / 2 : ℝ) ^ (j + 1) ≤ ‖ξ‖ := by
      refine ⟨N - 1, Nat.sub_lt hN_pos one_pos, ?_⟩
      rw [show N - 1 + 1 = N by omega]
      exact hξ.2.le
    classical
    let j : ℕ := Nat.find hex
    have hj_spec : j < N ∧ ϑ * (1 / 2 : ℝ) ^ (j + 1) ≤ ‖ξ‖ := Nat.find_spec hex
    refine Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_spec.1, (mem_annulus_iff _ _ _).mpr ?_⟩
    refine ⟨hj_spec.2, ?_⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
    · rw [hj0, zero_add, pow_one]; linarith [hξ.1]
    · have hm := Nat.find_min hex (Nat.sub_lt hj_pos one_pos)
      push Not at hm
      have hlt : ‖ξ‖ < ϑ * (1 / 2 : ℝ) ^ ((j - 1) + 1) := hm (by omega)
      rw [Nat.sub_add_cancel hj_pos] at hlt
      have htwo : 2 * (ϑ * (1 / 2 : ℝ) ^ (j + 1)) = ϑ * (1 / 2 : ℝ) ^ j := by
        rw [pow_succ]; ring
      linarith

/-- Single-scale dyadic frequency-shell lower bound (`\eqref{A_bis0}`--`\eqref{A}`):
under the local Fourier-average decay condition around an arbitrary frequency `ξ₀`, the
quadratic form of `convolutionOp a - aMax a • 1` on `scaledTestLp ψ ξ₀ R` satisfies
`-(C₅ * R ^ (-α)) ≤ Re ⟪(convolutionOp a - aMax a • 1) (scaledTestLp ψ ξ₀ R), ...⟫`
for all `R ≥ 1`. -/
theorem th_enforces_single_scale (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    (ξ₀ : EuclideanSpace ℝ (Fin d))
    {α ϑ c : ℝ} (hα : 0 < α) (hϑ : 0 < ϑ) (hc : 0 < c)
    (h1 : ∀ r : ℝ, 0 < r → r ≤ ϑ →
      aMax a - c * r ^ α ≤ annulusAvg (fun ξ ↦ kernelFourierRe a (ξ₀ + ξ)) r)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∃ C₅ : ℝ, 0 < C₅ ∧ ∀ R : ℝ, 1 ≤ R →
      -(C₅ * R ^ (-α)) ≤
        (⟪(convolutionOp a - (aMax a : ℂ) • (1 :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))
          (scaledTestLp ψ ξ₀ R), scaledTestLp ψ ξ₀ R⟫_ℂ).re := by
  let E := EuclideanSpace ℝ (Fin d)
  let f : 𝓢(E, ℂ) := 𝓕 ψ
  obtain ⟨C₁, hC₁, hf_decay⟩ := schwartz_sq_rpow_decay d (α := α) f
  let A₁ : ℝ := ∫ z : E, ‖a z‖
  have hA₁_nonneg : 0 ≤ A₁ := integral_nonneg fun _ ↦ norm_nonneg _
  let q : ℝ := (1 / 2 : ℝ) ^ ((d : ℝ) + α)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt : q < 1 := Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
  let C_in : ℝ := (2 * Real.pi) ^ α *
    (C₁ * c * volume.real (annulus d 1) * (2 + (1 - q)⁻¹))
  have hC_in_nonneg : 0 ≤ C_in := by
    have hv : 0 ≤ volume.real (annulus d 1) := ENNReal.toReal_nonneg
    have hq_sub : 0 < 1 - q := sub_pos.mpr hq_lt
    dsimp [C_in]
    positivity
  let k : ℕ := ⌈α⌉₊
  have hk_ge : α ≤ (k : ℝ) := Nat.le_ceil α
  let I_out : ℝ := ∫ η : E, ‖η‖ ^ k * ‖f η‖ ^ 2
  have hI_out_nonneg : 0 ≤ I_out := integral_nonneg fun η ↦ by positivity
  let C_out : ℝ := 2 * A₁ * (ϑ / (2 * Real.pi)) ^ (-k : ℤ) * I_out
  have hC_out_nonneg : 0 ≤ C_out := by
    have : 0 < ϑ / (2 * Real.pi) := by positivity
    positivity
  refine ⟨C_in + C_out + 1, by positivity, fun R hR1 ↦ ?_⟩
  have hR : 0 < R := by linarith
  let R' : ℝ := R / (2 * Real.pi)
  have hR' : 0 < R' := by positivity
  let u := scaledTestLp ψ ξ₀ R
  have hre_sub : (⟪(convolutionOp a - (aMax a : ℂ) • (1 :
        Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E))) u, u⟫_ℂ).re =
      - (R' ^ d * ∫ ξ : E, (aMax a - kernelFourierRe a (ξ₀ + ξ)) * ‖f (R' • ξ)‖ ^ 2) := by
    have hnorm_u : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hnorm_u]
    rw [re_inner_convolutionOp_self ha hsym u, ← Lp.norm_fourier_eq u,
      ← Lp.integral_norm_sq_eq_norm_sq (𝓕 u), ← integral_const_mul]
    have hsq_int : Integrable (fun η : E ↦
        ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp (𝓕 u)).integrable_norm_rpow (by norm_num) (by norm_num)
    have h1_int : Integrable (fun η : E ↦
        kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
      refine hsq_int.bdd_mul (c := A₁)
        ((continuous_kernelFourierRe ha).comp (continuous_const_smul _)).aestronglyMeasurable
        (ae_of_all _ fun η ↦ ?_)
      rw [Real.norm_eq_abs, kernelFourierRe_def]
      exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a _)
    have h2_int : Integrable (fun η : E ↦
        aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume :=
      hsq_int.const_mul (aMax a)
    rw [← integral_sub h1_int h2_int]
    have hneg_int : (∫ η : E, (kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 -
          aMax a * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2)) =
        - ∫ η : E, (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 := by
      rw [← integral_neg]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      ring
    rw [hneg_int]
    congr 1
    have hfour_sq : (fun η : E ↦ (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) =ᵐ[volume]
        fun η ↦ (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
          (R ^ d * ‖f (R • (η - (2 * Real.pi)⁻¹ • ξ₀))‖ ^ 2) := by
      filter_upwards [fourier_scaledTestLp ψ ξ₀ hR] with η hη
      rw [hη, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hR.le _), mul_pow,
        ← Real.rpow_natCast (R ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hR.le,
        show ((d : ℝ) / 2) * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [integral_congr_ae hfour_sq]
    let s₀ : E := (2 * Real.pi)⁻¹ • ξ₀
    have hshift : ∫ η : E, (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) *
          (R ^ d * ‖f (R • (η - s₀))‖ ^ 2) =
        ∫ η : E, (aMax a - kernelFourierRe a (ξ₀ + (2 * Real.pi) • η)) *
          (R ^ d * ‖f (R • η)‖ ^ 2) := by
      rw [← integral_add_right_eq_self (μ := volume) (fun η : E ↦
        (aMax a - kernelFourierRe a ((2 * Real.pi) • η)) * (R ^ d * ‖f (R • (η - s₀))‖ ^ 2)) s₀]
      refine integral_congr_ae (.of_forall fun η ↦ ?_)
      dsimp only
      have hpi : (2 * Real.pi) • (η + s₀) = ξ₀ + (2 * Real.pi) • η := by
        dsimp [s₀]
        rw [smul_add, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, add_comm]
      rw [hpi, add_sub_cancel_right]
    rw [hshift]
    let g : E → ℝ := fun ξ ↦ (aMax a - kernelFourierRe a (ξ₀ + ξ)) * ‖f (R' • ξ)‖ ^ 2
    have hg_eq (η : E) :
        (aMax a - kernelFourierRe a (ξ₀ + (2 * Real.pi) • η)) * (R ^ d * ‖f (R • η)‖ ^ 2) =
          R ^ d * g ((2 * Real.pi) • η) := by
      dsimp [g, R']
      rw [smul_smul, show R / (2 * Real.pi) * (2 * Real.pi) = R by field_simp]
      ring
    simp_rw [hg_eq, integral_const_mul]
    rw [Measure.integral_comp_smul_of_nonneg volume g (2 * Real.pi) (hR := by positivity),
      finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
    congr 1
    dsimp [R']
    rw [div_pow, div_eq_mul_inv]
  rw [hre_sub, neg_le_neg_iff]
  let g : E → ℝ := fun ξ ↦ (aMax a - kernelFourierRe a (ξ₀ + ξ)) * ‖f (R' • ξ)‖ ^ 2
  have hg_nonneg (ξ : E) : 0 ≤ g ξ :=
    mul_nonneg (sub_nonneg.mpr (kernelFourierRe_le_aMax a _)) (sq_nonneg _)
  have hg_int : Integrable g volume := by
    have hf_sq0 : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume := by
      simpa using f.integrable_norm_pow_mul_norm_sq 0
    have hf_sq : Integrable (fun ξ : E ↦ ‖f (R' • ξ)‖ ^ 2) volume :=
      hf_sq0.comp_smul hR'.ne'
    have hcont : Continuous (fun ξ : E ↦ aMax a - kernelFourierRe a (ξ₀ + ξ)) :=
      continuous_const.sub
        ((continuous_kernelFourierRe ha).comp (continuous_const.add continuous_id))
    refine hf_sq.bdd_mul (c := 2 * A₁) hcont.aestronglyMeasurable (ae_of_all _ fun ξ ↦ ?_)
    exact aMax_sub_kernelFourierRe_le a (ξ₀ + ξ)
  let B : Set E := Metric.closedBall (0 : E) ϑ
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hsplit : ∫ ξ : E, g ξ = (∫ ξ in B, g ξ) + ∫ ξ in Bᶜ, g ξ :=
    (integral_add_compl hB_meas hg_int).symm
  have h_in_bound : R' ^ d * ∫ ξ in B, g ξ ≤ C_in * R ^ (-α) := by
    let r : ℕ → ℝ := fun j ↦ ϑ * (1 / 2 : ℝ) ^ (j + 1)
    let S : ℕ → Set E := fun N ↦ B \ Metric.closedBall (0 : E) (ϑ * (1 / 2 : ℝ) ^ N)
    have hS_meas (N : ℕ) : MeasurableSet (S N) :=
      measurableSet_closedBall.diff measurableSet_closedBall
    have hann_bd (j : ℕ) :
        R' ^ d * ∫ ξ in annulus d (r j), g ξ ≤
          C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
            ((R' * r j) ^ ((d : ℝ) + α) * (1 + R' * r j) ^ (-(((d : ℝ) + α) + 1))) := by
      have hrj_pos : 0 < r j := by dsimp [r]; positivity
      have hrj_le : r j ≤ ϑ := by
        dsimp [r]
        have hpow : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      have h1_j := h1 (r j) hrj_pos hrj_le
      have h_avg_bd : ∫ ξ in annulus d (r j), (aMax a - kernelFourierRe a (ξ₀ + ξ)) ≤
          volume.real (annulus d 1) * c * r j ^ ((d : ℝ) + α) := by
        have hcont : Continuous (fun ξ : E ↦ kernelFourierRe a (ξ₀ + ξ)) :=
          (continuous_kernelFourierRe ha).comp (continuous_const.add continuous_id)
        have hint_k : IntegrableOn (fun ξ : E ↦ kernelFourierRe a (ξ₀ + ξ))
            (annulus d (r j)) volume :=
          hcont.continuousOn.integrableOn_compact (isCompact_annulus d (r j))
        have hint_c : IntegrableOn (fun _ : E ↦ aMax a) (annulus d (r j)) volume :=
          integrableOn_const (volume_annulus_lt_top d (r j)).ne
        rw [integral_sub hint_c hint_k, setIntegral_const, smul_eq_mul]
        have havg_eq : ∫ ξ in annulus d (r j), kernelFourierRe a (ξ₀ + ξ) =
            volume.real (annulus d (r j)) *
              annulusAvg (fun ξ ↦ kernelFourierRe a (ξ₀ + ξ)) (r j) := by
          rw [annulusAvg_def, ← mul_assoc,
            mul_inv_cancel₀ (volume_real_annulus_pos hd hrj_pos).ne', one_mul]
        rw [havg_eq, ← mul_sub, volume_real_annulus_eq hd hrj_pos.le]
        have hdiff : aMax a - annulusAvg (fun ξ ↦ kernelFourierRe a (ξ₀ + ξ)) (r j) ≤
            c * r j ^ α := by linarith
        calc r j ^ d * volume.real (annulus d 1) *
              (aMax a - annulusAvg (fun ξ ↦ kernelFourierRe a (ξ₀ + ξ)) (r j))
            ≤ r j ^ d * volume.real (annulus d 1) * (c * r j ^ α) :=
              mul_le_mul_of_nonneg_left hdiff (by positivity)
          _ = volume.real (annulus d 1) * c * (r j ^ (d : ℝ) * r j ^ α) := by
              rw [Real.rpow_natCast]; ring
          _ = volume.real (annulus d 1) * c * r j ^ ((d : ℝ) + α) := by
              rw [← Real.rpow_add hrj_pos]
      have h_f_bd : ∀ ξ ∈ annulus d (r j),
          ‖f (R' • ξ)‖ ^ 2 ≤ C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1)) := by
        intro ξ hξ
        rw [mem_annulus_iff] at hξ
        have hnorm : R' * r j ≤ ‖R' • ξ‖ := by
          rw [norm_smul, Real.norm_of_nonneg hR'.le]
          exact mul_le_mul_of_nonneg_left hξ.1 hR'.le
        have hrpow : (1 + ‖R' • ξ‖) ^ (-((d : ℝ) + α + 1)) ≤
            (1 + R' * r j) ^ (-((d : ℝ) + α + 1)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        exact (hf_decay (R' • ξ)).trans (mul_le_mul_of_nonneg_left hrpow hC₁.le)
      have hint_g_ann : IntegrableOn g (annulus d (r j)) volume := hg_int.integrableOn
      have hint_bd_ann : IntegrableOn (fun ξ : E ↦
          (C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
            (aMax a - kernelFourierRe a (ξ₀ + ξ))) (annulus d (r j)) volume := by
        have hcont : Continuous (fun ξ : E ↦
            (C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
              (aMax a - kernelFourierRe a (ξ₀ + ξ))) :=
          continuous_const.mul (continuous_const.sub ((continuous_kernelFourierRe ha).comp
            (continuous_const.add continuous_id)))
        exact hcont.continuousOn.integrableOn_compact (isCompact_annulus d (r j))
      have hset_le : ∫ ξ in annulus d (r j), g ξ ≤
          (C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
            ∫ ξ in annulus d (r j), (aMax a - kernelFourierRe a (ξ₀ + ξ)) := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on hint_g_ann hint_bd_ann (measurableSet_annulus d (r j)) ?_
        intro ξ hξ
        exact (mul_le_mul_of_nonneg_left (h_f_bd ξ hξ)
          (sub_nonneg.mpr (kernelFourierRe_le_aMax a _))).trans_eq (mul_comm _ _)
      have h_alg : R' ^ d * ((C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
            (volume.real (annulus d 1) * c * r j ^ ((d : ℝ) + α))) =
          C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
            ((R' * r j) ^ ((d : ℝ) + α) * (1 + R' * r j) ^ (-(((d : ℝ) + α) + 1))) := by
        have hpow_mul : (R' * r j) ^ ((d : ℝ) + α) = R' ^ ((d : ℝ) + α) * r j ^ ((d : ℝ) + α) :=
          Real.mul_rpow hR'.le hrj_pos.le
        have hpow_R' : R' ^ (-α) * R' ^ ((d : ℝ) + α) = R' ^ d := by
          rw [← Real.rpow_add hR', show -α + ((d : ℝ) + α) = (d : ℝ) by ring, Real.rpow_natCast]
        rw [hpow_mul]
        calc R' ^ d * (C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1)) *
                (volume.real (annulus d 1) * c * r j ^ ((d : ℝ) + α)))
            = C₁ * c * volume.real (annulus d 1) *
                (R' ^ d * r j ^ ((d : ℝ) + α)) * (1 + R' * r j) ^ (-((d : ℝ) + α + 1)) := by
              ring
          _ = C₁ * c * volume.real (annulus d 1) *
                (R' ^ (-α) * R' ^ ((d : ℝ) + α) * r j ^ ((d : ℝ) + α)) *
                (1 + R' * r j) ^ (-((d : ℝ) + α + 1)) := by
              rw [hpow_R']
          _ = C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
                (R' ^ ((d : ℝ) + α) * r j ^ ((d : ℝ) + α) *
                  (1 + R' * r j) ^ (-(((d : ℝ) + α) + 1))) := by
              ring
      calc R' ^ d * ∫ ξ in annulus d (r j), g ξ
          ≤ R' ^ d * ((C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
              ∫ ξ in annulus d (r j), (aMax a - kernelFourierRe a (ξ₀ + ξ))) :=
            mul_le_mul_of_nonneg_left hset_le (by positivity)
        _ ≤ R' ^ d * ((C₁ * (1 + R' * r j) ^ (-((d : ℝ) + α + 1))) *
              (volume.real (annulus d 1) * c * r j ^ ((d : ℝ) + α))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_avg_bd (by positivity))
              (by positivity)
        _ = C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
              ((R' * r j) ^ ((d : ℝ) + α) * (1 + R' * r j) ^ (-(((d : ℝ) + α) + 1))) := h_alg
    have hSN_bd (N : ℕ) : R' ^ d * ∫ ξ in S N, g ξ ≤ C_in * R ^ (-α) := by
      have hsum_ann : ∫ ξ in S N, g ξ ≤
          ∑ j ∈ Finset.range N, ∫ ξ in annulus d (r j), g ξ :=
        setIntegral_le_sum_of_subset_iUnion hg_nonneg hg_int (hS_meas N)
          (fun j ↦ measurableSet_annulus d (r j)) N
          (closedBall_sdiff_closedBall_subset_dyadic N)
      have hsum_shell := sum_dyadic_shell_le (A := R' * ϑ) (p := (d : ℝ) + α)
        (by positivity) (by positivity) N
      have hR'_rpow : R' ^ (-α) = (2 * Real.pi) ^ α * R ^ (-α) := by
        dsimp [R']
        rw [div_eq_mul_inv, Real.mul_rpow hR.le (by positivity), Real.inv_rpow (by positivity),
          Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.rpow_neg hR.le, inv_inv]
        ring
      calc R' ^ d * ∫ ξ in S N, g ξ
          ≤ R' ^ d * ∑ j ∈ Finset.range N, ∫ ξ in annulus d (r j), g ξ :=
            mul_le_mul_of_nonneg_left hsum_ann (by positivity)
        _ = ∑ j ∈ Finset.range N, R' ^ d * ∫ ξ in annulus d (r j), g ξ := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.range N, C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
              ((R' * r j) ^ ((d : ℝ) + α) * (1 + R' * r j) ^ (-(((d : ℝ) + α) + 1))) :=
            Finset.sum_le_sum fun j _ ↦ hann_bd j
        _ = C₁ * c * volume.real (annulus d 1) * R' ^ (-α) *
              ∑ j ∈ Finset.range N, ((R' * ϑ * (1 / 2 : ℝ) ^ (j + 1)) ^ ((d : ℝ) + α) *
                (1 + R' * ϑ * (1 / 2 : ℝ) ^ (j + 1)) ^ (-(((d : ℝ) + α) + 1))) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            dsimp [r]; ring_nf
        _ ≤ C₁ * c * volume.real (annulus d 1) * R' ^ (-α) * (2 + (1 - q)⁻¹) :=
            mul_le_mul_of_nonneg_left hsum_shell (by positivity)
        _ = C_in * R ^ (-α) := by
            rw [hR'_rpow]
            dsimp [C_in]
            ring
    have hB_eq : ∫ ξ in B, g ξ = ∫ ξ in B \ ({0} : Set E), g ξ := by
      refine (setIntegral_congr_set ?_).symm
      exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right
        (volume_singleton_zero hd))
    have htend_SN : Tendsto (fun N : ℕ ↦ ∫ ξ in S N, g ξ) atTop
        (𝓝 (∫ ξ in B \ ({0} : Set E), g ξ)) := by
      simp_rw [← integral_indicator (hS_meas _)]
      rw [← integral_indicator (hB_meas.diff (measurableSet_singleton 0))]
      refine tendsto_integral_of_dominated_convergence (bound := g)
        (fun N ↦ hg_int.indicator (hS_meas N) |>.aestronglyMeasurable) hg_int
        (fun N ↦ .of_forall fun ξ ↦ ?_) (.of_forall fun ξ ↦ ?_)
      · rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ ↦ hg_nonneg y) ξ)]
        by_cases hξ' : ξ ∈ S N <;> simp [hξ', hg_nonneg ξ]
      · by_cases hξ : ξ ∈ B \ ({0} : Set E)
        · have hξ_ne : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ.2
          have htend0 : Tendsto (fun N : ℕ ↦ ϑ * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) := by
            have h0 : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
              tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
            simpa using (tendsto_const_nhds (x := ϑ)).mul h0
          have hev : ∀ᶠ N in atTop, ξ ∈ S N := by
            filter_upwards [htend0.eventually (Iio_mem_nhds hξ_ne)] with N hN
            exact ⟨hξ.1, fun hcN ↦ not_lt.mpr (by simpa [Metric.mem_closedBall, dist_zero_right]
              using hcN) hN⟩
          rw [Set.indicator_of_mem hξ]
          exact tendsto_const_nhds.congr' (hev.mono fun N hN ↦ (Set.indicator_of_mem hN g).symm)
        · have hnot (N : ℕ) : ξ ∉ S N := fun ⟨h1, h2⟩ ↦ hξ ⟨h1, fun h0 ↦ h2 (by
            rw [Set.mem_singleton_iff.mp h0, Metric.mem_closedBall, dist_zero_right, norm_zero]
            positivity)⟩
          rw [Set.indicator_of_notMem hξ]
          exact tendsto_const_nhds.congr fun N ↦ (Set.indicator_of_notMem (hnot N) g).symm
    have hlim_le : ∫ ξ in B \ ({0} : Set E), g ξ ≤ C_in * R ^ (-α) / R' ^ d := by
      refine le_of_tendsto htend_SN (Eventually.of_forall fun N ↦ ?_)
      exact (le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hSN_bd N)
    rw [hB_eq]
    exact (mul_le_mul_of_nonneg_left hlim_le (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have h_out_bound : R' ^ d * ∫ ξ in Bᶜ, g ξ ≤ C_out * R ^ (-α) := by
    let T_out : Set E := {η : E | R' * ϑ < ‖η‖}
    have hT_meas : MeasurableSet T_out :=
      (isOpen_lt continuous_const continuous_norm).measurableSet
    have h_comp : R' ^ d * ∫ ξ in Bᶜ, ‖f (R' • ξ)‖ ^ 2 = ∫ η in T_out, ‖f η‖ ^ 2 := by
      let h : E → ℝ := T_out.indicator (fun η ↦ ‖f η‖ ^ 2)
      have h_eq (ξ : E) :
          Bᶜ.indicator (fun ξ ↦ ‖f (R' • ξ)‖ ^ 2) ξ = h (R' • ξ) := by
        dsimp [h]
        by_cases hξ : ξ ∈ Bᶜ
        · have hT : R' • ξ ∈ T_out := by
            have hgt : ϑ < ‖ξ‖ := by
              simpa [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
                using hξ
            change R' * ϑ < ‖R' • ξ‖
            rw [norm_smul, Real.norm_of_nonneg hR'.le]
            exact mul_lt_mul_of_pos_left hgt hR'
          rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hT]
        · have hT : R' • ξ ∉ T_out := by
            have hle : ‖ξ‖ ≤ ϑ := by
              simpa [B, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
                using hξ
            change ¬ (R' * ϑ < ‖R' • ξ‖)
            rw [norm_smul, Real.norm_of_nonneg hR'.le]
            exact not_lt.mpr (mul_le_mul_of_nonneg_left hle hR'.le)
          rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hT]
      rw [← integral_indicator hB_meas.compl, integral_congr_ae (.of_forall h_eq),
        Measure.integral_comp_smul_of_nonneg volume h R' (hR := hR'.le),
        finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero d hR'.ne'), one_mul, integral_indicator hT_meas]
    have h_g_le_f : ∫ ξ in Bᶜ, g ξ ≤ (2 * A₁) * ∫ ξ in Bᶜ, ‖f (R' • ξ)‖ ^ 2 := by
      have hf_sq0 : Integrable (fun ξ : E ↦ ‖f ξ‖ ^ 2) volume := by
        simpa using f.integrable_norm_pow_mul_norm_sq 0
      have hf_sq : Integrable (fun ξ : E ↦ ‖f (R' • ξ)‖ ^ 2) volume :=
        hf_sq0.comp_smul hR'.ne'
      rw [← integral_const_mul]
      refine setIntegral_mono_on hg_int.integrableOn (hf_sq.const_mul (2 * A₁)).integrableOn
        hB_meas.compl fun ξ _ ↦ ?_
      have hab : aMax a - kernelFourierRe a (ξ₀ + ξ) ≤ 2 * A₁ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using aMax_sub_kernelFourierRe_le a _)
      exact mul_le_mul_of_nonneg_right hab (sq_nonneg _)
    have hT_bd : ∫ η in T_out, ‖f η‖ ^ 2 ≤
        (ϑ / (2 * Real.pi)) ^ (-k : ℤ) * I_out * R ^ (-α) := by
      have hcoeff_pos : 0 < R' * ϑ := by positivity
      have h_pow_eq : (R' * ϑ) ^ k = (ϑ / (2 * Real.pi)) ^ k * R ^ k := by
        dsimp [R']; ring
      have hmono : (R' * ϑ) ^ k * ∫ η in T_out, ‖f η‖ ^ 2 ≤ I_out := by
        have hint_T : IntegrableOn (fun η : E ↦ (R' * ϑ) ^ k * ‖f η‖ ^ 2) T_out volume :=
          (by simpa using f.integrable_norm_pow_mul_norm_sq 0 :
            Integrable (fun η : E ↦ ‖f η‖ ^ 2) volume).integrableOn.const_mul _
        have hint_k : IntegrableOn (fun η : E ↦ ‖η‖ ^ k * ‖f η‖ ^ 2) T_out volume :=
          (f.integrable_norm_pow_mul_norm_sq k).integrableOn
        rw [← integral_const_mul]
        calc ∫ η in T_out, (R' * ϑ) ^ k * ‖f η‖ ^ 2
            ≤ ∫ η in T_out, ‖η‖ ^ k * ‖f η‖ ^ 2 := by
              refine setIntegral_mono_on hint_T hint_k hT_meas fun η hη ↦ ?_
              have hlt : R' * ϑ < ‖η‖ := hη
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ hcoeff_pos.le hlt.le k) (sq_nonneg _)
          _ ≤ I_out := setIntegral_le_integral (f.integrable_norm_pow_mul_norm_sq k)
                (ae_of_all _ fun _ ↦ by positivity)
      have hR_le : R ^ (-(k : ℝ)) ≤ R ^ (-α) :=
        Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
      have hdiv : ∫ η in T_out, ‖f η‖ ^ 2 ≤
          ((ϑ / (2 * Real.pi)) ^ k)⁻¹ * I_out * R ^ (-(k : ℝ)) := by
        rw [Real.rpow_neg hR.le, Real.rpow_natCast]
        calc ∫ η in T_out, ‖f η‖ ^ 2 ≤ I_out / (R' * ϑ) ^ k :=
              (le_div_iff₀' (pow_pos hcoeff_pos k)).mpr hmono
          _ = ((ϑ / (2 * Real.pi)) ^ k)⁻¹ * I_out * (R ^ k)⁻¹ := by
              rw [h_pow_eq]; field_simp
      rw [zpow_neg, zpow_natCast]
      calc ∫ η in T_out, ‖f η‖ ^ 2
          ≤ ((ϑ / (2 * Real.pi)) ^ k)⁻¹ * I_out * R ^ (-(k : ℝ)) := hdiv
        _ ≤ ((ϑ / (2 * Real.pi)) ^ k)⁻¹ * I_out * R ^ (-α) :=
            mul_le_mul_of_nonneg_left hR_le (by positivity)
    calc R' ^ d * ∫ ξ in Bᶜ, g ξ
        ≤ R' ^ d * ((2 * A₁) * ∫ ξ in Bᶜ, ‖f (R' • ξ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h_g_le_f (by positivity)
      _ = (2 * A₁) * (R' ^ d * ∫ ξ in Bᶜ, ‖f (R' • ξ)‖ ^ 2) := by ring
      _ = (2 * A₁) * ∫ η in T_out, ‖f η‖ ^ 2 := by rw [h_comp]
      _ ≤ (2 * A₁) * ((ϑ / (2 * Real.pi)) ^ (-k : ℤ) * I_out * R ^ (-α)) :=
          mul_le_mul_of_nonneg_left hT_bd (by positivity)
      _ = C_out * R ^ (-α) := by dsimp [C_out]; ring
  calc R' ^ d * ∫ ξ : E, g ξ
      = (R' ^ d * ∫ ξ in B, g ξ) + R' ^ d * ∫ ξ in Bᶜ, g ξ := by rw [hsplit, mul_add]
    _ ≤ C_in * R ^ (-α) + C_out * R ^ (-α) := add_le_add h_in_bound h_out_bound
    _ ≤ (C_in + C_out + 1) * R ^ (-α) := by
        have : 0 ≤ R ^ (-α) := Real.rpow_nonneg hR.le _
        nlinarith

end DyadicShell

section OffDiagonalAndMinimax

variable {d : ℕ}

private theorem weighted_cauchy_schwarz {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {w h₁ h₂ : E → ℝ} (hw : ∀ x, 0 ≤ w x) (hh₁ : ∀ x, 0 ≤ h₁ x) (hh₂ : ∀ x, 0 ≤ h₂ x)
    (hint₁ : Integrable (fun x ↦ w x * h₁ x ^ 2) μ)
    (hint₂ : Integrable (fun x ↦ w x * h₂ x ^ 2) μ)
    (hint₁₂ : Integrable (fun x ↦ w x * (h₁ x * h₂ x)) μ) :
    ∫ x, w x * (h₁ x * h₂ x) ∂μ ≤
      Real.sqrt ((∫ x, w x * h₁ x ^ 2 ∂μ) * (∫ x, w x * h₂ x ^ 2 ∂μ)) := by
  let I₁ := ∫ x, w x * h₁ x ^ 2 ∂μ
  let I₂ := ∫ x, w x * h₂ x ^ 2 ∂μ
  let I₁₂ := ∫ x, w x * (h₁ x * h₂ x) ∂μ
  have hI₁ : 0 ≤ I₁ := integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
  have hI₂ : 0 ≤ I₂ := integral_nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
  have hI₁₂ : 0 ≤ I₁₂ := integral_nonneg fun x ↦ mul_nonneg (hw x) (mul_nonneg (hh₁ x) (hh₂ x))
  have hquad (t : ℝ) (ht : 0 ≤ t) : t ^ 2 * I₁ - 2 * t * I₁₂ + I₂ ≥ 0 := by
    have hpt (x : E) : 0 ≤ w x * (t * h₁ x - h₂ x) ^ 2 := mul_nonneg (hw x) (sq_nonneg _)
    have hid (x : E) : w x * (t * h₁ x - h₂ x) ^ 2 =
        t ^ 2 * (w x * h₁ x ^ 2) - 2 * t * (w x * (h₁ x * h₂ x)) + w x * h₂ x ^ 2 := by ring
    have hint : Integrable (fun x ↦
        t ^ 2 * (w x * h₁ x ^ 2) - 2 * t * (w x * (h₁ x * h₂ x)) + w x * h₂ x ^ 2) μ :=
      ((hint₁.const_mul (t ^ 2)).sub (hint₁₂.const_mul (2 * t))).add hint₂
    have hnonneg : 0 ≤ ∫ x,
        (t ^ 2 * (w x * h₁ x ^ 2) - 2 * t * (w x * (h₁ x * h₂ x)) + w x * h₂ x ^ 2) ∂μ :=
      integral_nonneg fun x ↦ by rw [← hid x]; exact hpt x
    rw [integral_add
        (f := fun x ↦ t ^ 2 * (w x * h₁ x ^ 2) - 2 * t * (w x * (h₁ x * h₂ x)))
        (g := fun x ↦ w x * h₂ x ^ 2)
        ((hint₁.const_mul (t ^ 2)).sub (hint₁₂.const_mul (2 * t))) hint₂,
      integral_sub
        (f := fun x ↦ t ^ 2 * (w x * h₁ x ^ 2))
        (g := fun x ↦ 2 * t * (w x * (h₁ x * h₂ x)))
        (hint₁.const_mul (t ^ 2)) (hint₁₂.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  rcases eq_or_lt_of_le hI₁ with h1_zero | h1_pos
  · have h_all : ∀ t : ℝ, 0 ≤ t → 0 ≤ -2 * t * I₁₂ + I₂ := fun t ht ↦ by
      have hq := hquad t ht
      rw [← h1_zero, mul_zero] at hq
      linarith
    by_contra hlt
    push Not at hlt
    change Real.sqrt (I₁ * I₂) < I₁₂ at hlt
    rw [← h1_zero, zero_mul, Real.sqrt_zero] at hlt
    have := h_all ((I₂ + 1) / (2 * I₁₂)) (by positivity)
    have hcancel : -2 * ((I₂ + 1) / (2 * I₁₂)) * I₁₂ = -(I₂ + 1) := by
      field_simp [hlt.ne']
    linarith
  · have hspec := hquad (I₁₂ / I₁) (div_nonneg hI₁₂ hI₁)
    have hsimp : (I₁₂ / I₁) ^ 2 * I₁ - 2 * (I₁₂ / I₁) * I₁₂ + I₂ =
        (I₁ * I₂ - I₁₂ ^ 2) / I₁ := by field_simp [h1_pos.ne']; ring
    rw [hsimp, ge_iff_le, le_div_iff₀ h1_pos, zero_mul] at hspec
    exact (Real.le_sqrt_of_sq_le (by linarith))

/-- Fourier-side Cauchy--Schwarz off-diagonal bound (`main.tex:657-669`): for any
`u₁ u₂ : L²(ℝᵈ; ℂ)` with `⟪u₁, u₂⟫ = 0`,
`‖⟪(convolutionOp a - aMax a • 1) u₁, u₂⟫‖ ≤ √(d₁ * d₂)` where
`dᵢ = -(⟪(convolutionOp a - aMax a • 1) uᵢ, uᵢ⟫).re`. -/
theorem norm_inner_convolutionOp_sub_le {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {u₁ u₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (horth : ⟪u₁, u₂⟫_ℂ = 0) :
    ‖⟪(convolutionOp a - (aMax a : ℂ) • (1 :
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) u₁, u₂⟫_ℂ‖ ≤
      Real.sqrt
        ((-(⟪(convolutionOp a - (aMax a : ℂ) • (1 :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) u₁, u₁⟫_ℂ).re) *
          (-(⟪(convolutionOp a - (aMax a : ℂ) • (1 :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) u₂, u₂⟫_ℂ).re)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let I : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) := 1
  have hsymm : ⟪convolutionOp a u₁, u₂⟫_ℂ = ⟪u₁, convolutionOp a u₂⟫_ℂ :=
    (isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_convolutionOp hsym)) u₁ u₂
  have hzero_amax : ∫ η : E, (aMax a : ℂ) *
      ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ = 0 := by
    rw [integral_const_mul, ← L2.inner_def, Lp.inner_fourier_eq u₁ u₂, horth, mul_zero]
  have hint_prod : Integrable (fun η : E ↦
      ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ) volume :=
    (Lp.memLp (𝓕 u₁)).integrable_inner (Lp.memLp (𝓕 u₂))
  have hint_sym : Integrable (fun η : E ↦
      (kernelFourierRe a ((2 * Real.pi) • η) : ℂ) *
        ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ) volume := by
    refine hint_prod.bdd_mul (c := ∫ z : E, ‖a z‖) ?_ (ae_of_all _ fun η ↦ ?_)
    · exact (Complex.continuous_ofReal.comp ((continuous_kernelFourierRe ha).comp
        (continuous_const_smul _))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, kernelFourierRe_def]
      exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a _)
  have hint_amax : Integrable (fun η : E ↦ (aMax a : ℂ) *
      ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ) volume :=
    hint_prod.const_mul (aMax a : ℂ)
  have hinner_diff : ⟪(convolutionOp a - (aMax a : ℂ) • I) u₁, u₂⟫_ℂ =
      ∫ η : E, ((kernelFourierRe a ((2 * Real.pi) • η) - aMax a : ℝ) : ℂ) *
        ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ := by
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, inner_smul_left,
      Complex.conj_ofReal, horth, mul_zero, sub_zero, hsymm, inner_convolutionOp_right]
    have heq1 : ∫ η : E, (kernelSymbol a : E → ℂ) η *
        ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ =
        ∫ η : E, (kernelFourierRe a ((2 * Real.pi) • η) : ℂ) *
          ⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ := by
      refine integral_congr_ae ?_
      filter_upwards [kernelSymbol_ae ha] with η hη
      rw [hη, kernelFourier_eq_ofReal_re hsym]
    rw [heq1, ← sub_zero (∫ η, _), ← hzero_amax, ← integral_sub hint_sym hint_amax]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    push_cast; ring
  let w : E → ℝ := fun η ↦ aMax a - kernelFourierRe a ((2 * Real.pi) • η)
  let h₁ : E → ℝ := fun η ↦ ‖((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η‖
  let h₂ : E → ℝ := fun η ↦ ‖((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η‖
  have hw_nn (η : E) : 0 ≤ w η := sub_nonneg.mpr (kernelFourierRe_le_aMax a _)
  have hh₁_nn (η : E) : 0 ≤ h₁ η := norm_nonneg _
  have hh₂_nn (η : E) : 0 ≤ h₂ η := norm_nonneg _
  have hnorm_le_int : ‖⟪(convolutionOp a - (aMax a : ℂ) • I) u₁, u₂⟫_ℂ‖ ≤
      ∫ η : E, w η * (h₁ η * h₂ η) := by
    rw [hinner_diff]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun η ↦ ?_))
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos
      (sub_nonpos.mpr (kernelFourierRe_le_aMax a _)), neg_sub]
    have hcc : ‖⟪((𝓕 u₁ : Lp ℂ 2 volume) : E → ℂ) η, ((𝓕 u₂ : Lp ℂ 2 volume) : E → ℂ) η⟫_ℂ‖ =
        h₁ η * h₂ η := by
      rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    rw [hcc]
  have hsq_int (u : Lp ℂ 2 (volume : Measure E)) :
      Integrable (fun η : E ↦ ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp (𝓕 u)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hw_cont : Continuous w :=
    continuous_const.sub ((continuous_kernelFourierRe ha).comp (continuous_const_smul _))
  have hw_bd (η : E) : ‖w η‖ ≤ 2 * ∫ z : E, ‖a z‖ := aMax_sub_kernelFourierRe_le a _
  have hint_w1 : Integrable (fun η : E ↦ w η * h₁ η ^ 2) volume :=
    (hsq_int u₁).bdd_mul hw_cont.aestronglyMeasurable (ae_of_all _ hw_bd)
  have hint_w2 : Integrable (fun η : E ↦ w η * h₂ η ^ 2) volume :=
    (hsq_int u₂).bdd_mul hw_cont.aestronglyMeasurable (ae_of_all _ hw_bd)
  have hint_w12 : Integrable (fun η : E ↦ w η * (h₁ η * h₂ η)) volume := by
    have hprod_real : Integrable (fun η : E ↦ h₁ η * h₂ η) volume := by
      refine hint_prod.norm.congr (.of_forall fun η ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, norm_mul, RCLike.norm_conj, mul_comm]
    exact hprod_real.bdd_mul hw_cont.aestronglyMeasurable (ae_of_all _ hw_bd)
  have hdiag (u : Lp ℂ 2 (volume : Measure E)) :
      -(⟪(convolutionOp a - (aMax a : ℂ) • I) u, u⟫_ℂ).re =
        ∫ η : E, w η * ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2 := by
    have hnorm_u : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [sub_apply, smul_apply, one_apply_eq_self, inner_sub_left, Complex.sub_re,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul, hnorm_u]
    rw [re_inner_convolutionOp_self ha hsym u, ← Lp.norm_fourier_eq u,
      ← Lp.integral_norm_sq_eq_norm_sq (𝓕 u), ← integral_const_mul]
    have hint_k : Integrable (fun η : E ↦
        kernelFourierRe a ((2 * Real.pi) • η) *
          ‖((𝓕 u : Lp ℂ 2 volume) : E → ℂ) η‖ ^ 2) volume :=
      (hsq_int u).bdd_mul (c := ∫ z : E, ‖a z‖)
        ((continuous_kernelFourierRe ha).comp
          (continuous_const_smul (2 * Real.pi))).aestronglyMeasurable
        (ae_of_all _ fun η ↦ by
          rw [Real.norm_eq_abs, kernelFourierRe_def]
          exact (Complex.abs_re_le_norm _).trans (norm_kernelFourier_le a _))
    rw [neg_sub, ← integral_sub ((hsq_int u).const_mul (aMax a)) hint_k]
    refine integral_congr_ae (.of_forall fun η ↦ ?_)
    dsimp [w]; ring
  rw [hdiag u₁, hdiag u₂]
  exact hnorm_le_int.trans (weighted_cauchy_schwarz hw_nn hh₁_nn hh₂_nn hint_w1 hint_w2 hint_w12)

private theorem mem_realDiscreteSpectrum_neg_iff' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (T : H →L[ℂ] H) (μ : ℝ) :
    μ ∈ realDiscreteSpectrum (-T) ↔ -μ ∈ realDiscreteSpectrum T := by
  rw [mem_realDiscreteSpectrum_iff, mem_realDiscreteSpectrum_iff,
    mem_discreteSpectrum_iff, mem_discreteSpectrum_iff]
  have hspec : (μ : ℂ) ∈ spectrum ℂ (-T) ↔ ((-μ : ℝ) : ℂ) ∈ spectrum ℂ T := by
    rw [spectrum.mem_iff, spectrum.mem_iff, Complex.ofReal_neg]
    refine not_congr ?_
    have heq : algebraMap ℂ (H →L[ℂ] H) (μ : ℂ) - (-T) =
        -(algebraMap ℂ (H →L[ℂ] H) (-(μ : ℂ)) - T) := by
      rw [map_neg]; abel
    rw [heq, IsUnit.neg_iff]
  have hess : (μ : ℂ) ∈ essentialSpectrum ℂ (-T) ↔ ((-μ : ℝ) : ℂ) ∈ essentialSpectrum ℂ T := by
    rw [essentialSpectrum_neg, Set.mem_image, Complex.ofReal_neg]
    exact ⟨fun ⟨z, hz, hzm⟩ ↦ by rwa [← hzm, neg_neg],
      fun hz ↦ ⟨-(μ : ℂ), hz, neg_neg _⟩⟩
  rw [hspec, hess]

/-- Spectral sign-flip minimax bridge: if an orthonormal sequence `f : ℕ → L²(ℝᵈ; ℂ)` satisfies
`aMax a < Re ⟪nonlocalOp a V (f k), f k⟫` and off-diagonal decay
`‖⟪nonlocalOp a V (f i), f k⟫‖² / (Re ⟪nonlocalOp a V (f k), f k⟫ - aMax a) → 0`, then
`nonlocalOp a V` has infinitely many discrete eigenvalues in `(muOne a V, aMax a + vMax V]`
accumulating at `muOne a V`. -/
theorem infinite_upper_discreteSpectrum_of_orthonormal_offDiag (hd : 0 < d)
    {a : EuclideanSpace ℝ (Fin d) → ℂ}
    (ha : Integrable a (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsym : ∀ x, a (-x) = starRingEnd ℂ (a x))
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : MemLp V ∞ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hV0 : VanishesAtInfty V) (hmu1 : muOne a V = aMax a)
    {f : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hf_orth : Orthonormal ℂ f)
    (hf_lt : ∀ k : ℕ, aMax a < (⟪nonlocalOp a V (f k), f k⟫_ℂ).re)
    (hf_off : ∀ i : ℕ, Tendsto (fun k : ℕ ↦
      ‖⟪nonlocalOp a V (f i), f k⟫_ℂ‖ ^ 2 /
        ((⟪nonlocalOp a V (f k), f k⟫_ℂ).re - aMax a)) atTop (𝓝 0)) :
    (realDiscreteSpectrum (nonlocalOp a V) ∩
        Set.Ioc (muOne a V) (aMax a + vMax V)).Infinite ∧
      AccPt (muOne a V)
        (𝓟 (realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let T := -nonlocalOp a V
  have hH : ¬ FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure E)) := not_finiteDimensional_L2 hd
  have hT : IsSelfAdjoint T := by
    dsimp only [T]
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y
    change ⟪(-nonlocalOp a V) x, y⟫_ℂ = ⟪x, (-nonlocalOp a V) y⟫_ℂ
    rw [neg_apply, neg_apply, inner_neg_left, inner_neg_right]
    congr 1
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (isSelfAdjoint_nonlocalOp hsym V)) x y
  have hess : essentialInf T = -muOne a V := essentialInf_neg_nonlocalOp hd ha hsym hV hV0
  have hT_lt (k : ℕ) : (⟪T (f k), f k⟫_ℂ).re < essentialInf T := by
    rw [hess, hmu1]
    dsimp only [T]
    rw [neg_apply, inner_neg_left, Complex.neg_re, neg_lt_neg_iff]
    exact hf_lt k
  have hT_off (i : ℕ) : Tendsto (fun k : ℕ ↦
      ‖⟪T (f i), f k⟫_ℂ‖ ^ 2 / (essentialInf T - (⟪T (f k), f k⟫_ℂ).re)) atTop (𝓝 0) := by
    refine (hf_off i).congr fun k ↦ ?_
    rw [hess, hmu1]
    dsimp only [T]
    rw [neg_apply, neg_apply, inner_neg_left, inner_neg_left, norm_neg, Complex.neg_re]
    ring_nf
  have hinf := infinite_discreteEigenvaluesBelow_of_orthonormal_offDiag_tendsto
    hH hT hf_orth hT_lt hT_off
  have hT1 := (theorem_T1 hd ha hsym hV hV0).2.2.2.1
  let S := realDiscreteSpectrum (nonlocalOp a V) ∩ Set.Ioc (muOne a V) (aMax a + vMax V)
  have hsub : Neg.neg '' discreteEigenvaluesBelow T ⊆ S := by
    rintro _ ⟨μ, hμ, rfl⟩
    rw [mem_discreteEigenvaluesBelow_iff, hess] at hμ
    have hdisc : -μ ∈ realDiscreteSpectrum (nonlocalOp a V) :=
      (mem_realDiscreteSpectrum_neg_iff' (nonlocalOp a V) μ).mp hμ.1
    exact ⟨hdisc, by linarith [hμ.2], (hT1 hdisc).1.2⟩
  have hS_inf : S.Infinite := (hinf.image neg_injective.injOn).mono hsub
  have hmin_lt : ∀ n : ℕ, courantMinimax T n < essentialInf T :=
    ((tfae_infinite_discreteEigenvaluesBelow hH hT).out 1 3).mp hinf
  have hseq_mem (n : ℕ) : -courantMinimax T n ∈ S :=
    hsub ⟨courantMinimax T n, courantMinimax_mem_discreteEigenvaluesBelow hH hT (hmin_lt n), rfl⟩
  have htend : Tendsto (fun n : ℕ ↦ -courantMinimax T n) atTop (𝓝 (muOne a V)) := by
    simpa [hess] using (tendsto_courantMinimax_essentialInf hH hT).neg
  have hacc : AccPt (muOne a V) (𝓟 S) := by
    rw [accPt_iff_frequently, Filter.frequently_iff]
    intro U hU
    obtain ⟨n, hn⟩ := (htend.eventually hU).exists
    exact ⟨-courantMinimax T n, hn, fun heq ↦ (hseq_mem n).2.1.ne' heq, hseq_mem n⟩
  exact ⟨hS_inf, hacc⟩

end OffDiagonalAndMinimax

end Papers.arxiv_2311_08906
