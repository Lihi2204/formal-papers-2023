module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, "An extension of the
   Cartwright-McMullen theorem in fractional calculus for the smooth Stieltjes case",
   arXiv:2309.07148, https://arxiv.org/abs/2309.07148. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07148.Operators

import PaperLib.Analysis.Convolution.Titchmarsh.InitialZero
import PaperLib.Analysis.Convolution.Titchmarsh.Phragmen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.Convolution.Holder

/-!
# Sum-of-Squares Phragmén Uniqueness on Finite Intervals

Extends Phragmén's bounded exponential moment theorem to simultaneous vanishing of sum-of-squares
causal convolutions $f * f + g * g = 0$ on $[0, 2a]$ and $L^1[a, b]$:

1. Continuous version on $[0, 2a]$: if $f * f + g * g = 0$ on $[0, 2a]$, then $f = g = 0$ on
   $[0, a]$.
2. $L^1(0, T)$ version via primitive integration and Lebesgue differentiation: if
   $f * f + g * g = 0$ a.e. on $(0, T)$, then $f = 0$ and $g = 0$ a.e. on $(0, T / 2)$.
3. Shifted $[a, a + \delta]$ version on $L^1[a, b]$.

## Main declarations

* `Papers.«arxiv-2309.07148».eqOn_zero_of_posConvolution_self_add_self_eq_zero`
* `Papers.«arxiv-2309.07148».ae_eq_zero_half_of_posConvolution_self_add_self_ae_eq_zero_Ioo`
* `Papers.«arxiv-2309.07148».intervalConvCLM_one_self_add_self_eq_zero_ae`

## Source correspondence

* `StieltjesInterpolation.tex` (`arXiv:2309.07148v1`, Section 2):
  analytic half-interval vanishing step supporting real quadratic factor elimination in
  Cartwright–McMullen's theorem.
-/

public section

namespace Papers.arxiv_2309_07148

open Filter MeasureTheory Set
open scoped Convolution ENNReal Topology

private lemma indicator_Ioo_eq_zero_nonpos (T : ℝ) (φ : ℝ → ℝ) :
    ∀ x ≤ 0, (Ioo 0 T).indicator φ x = 0 :=
  fun _ hx ↦ indicator_of_notMem (fun h : _ ∈ Ioo 0 T ↦ hx.not_gt h.1) φ

private lemma sq_integral_exp_neg_eq_add {a σ : ℝ} {φ : ℝ → ℝ} (ha : 0 < a)
    (hφ : ContinuousOn φ (Icc 0 (2 * a))) :
    let φσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * φ t
    let Φσ : ℝ → ℝ := (Ioo 0 (2 * a)).indicator φσ
    (∫ t in (0 : ℝ)..(2 * a), φσ t) ^ 2 =
      (∫ t in (0 : ℝ)..(2 * a),
        Real.exp (-(σ * t)) * posConvolution φ φ (ContinuousLinearMap.mul ℝ ℝ) volume t) +
      ∫ u in Icc (2 * a) (4 * a),
        posConvolution Φσ Φσ (ContinuousLinearMap.mul ℝ ℝ) volume u := by
  intro φσ Φσ
  have hφσ_cont : ContinuousOn φσ (Icc 0 (2 * a)) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul hφ
  have hΦσ_ioi : IntegrableOn Φσ (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((hφσ_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)).integrableOn
  have h_eval : ∫ t in Ioi (0 : ℝ), Φσ t = ∫ t in (0 : ℝ)..(2 * a), φσ t := by
    rw [← integral_indicator measurableSet_Ioi, indicator_indicator,
      inter_eq_right.mpr Ioo_subset_Ioi_self, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  let H := posConvolution Φσ Φσ (ContinuousLinearMap.mul ℝ ℝ) volume
  have h_ip : ∫ u, (Ioi (0 : ℝ)).indicator H u = (∫ t in (0 : ℝ)..(2 * a), φσ t) ^ 2 := by
    have h0 := integral_posConvolution hΦσ_ioi hΦσ_ioi (ContinuousLinearMap.mul ℝ ℝ)
    rw [ContinuousLinearMap.mul_apply', h_eval, ← sq] at h0
    rw [integral_indicator measurableSet_Ioi, ← h0]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact posConvolution_apply_of_pos Φσ Φσ (ContinuousLinearMap.mul ℝ ℝ) volume hx
  have hH_ioi : IntegrableOn H (Ioi 0) volume :=
    (integrable_posConvolution hΦσ_ioi hΦσ_ioi (ContinuousLinearMap.mul ℝ ℝ)).integrableOn
  have h_int1 : IntegrableOn (fun t ↦ Real.exp (-(σ * t)) *
      posConvolution φ φ (ContinuousLinearMap.mul ℝ ℝ) volume t) (Ioo 0 (2 * a)) volume :=
    ((Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul
      (continuousOn_posConvolution_Icc hφ hφ)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hsub_2a : Icc (2 * a) (4 * a) ⊆ Ioi (0 : ℝ) := fun _ hu ↦
    mem_Ioi.mpr (by linarith [hu.1, ha])
  have h_int2 : IntegrableOn H (Icc (2 * a) (4 * a)) volume := hH_ioi.mono_set hsub_2a
  have hae : (Ioi (0 : ℝ)).indicator H =ᵐ[volume]
      fun u ↦ (Ioo 0 (2 * a)).indicator (fun t ↦ Real.exp (-(σ * t)) *
          posConvolution φ φ (ContinuousLinearMap.mul ℝ ℝ) volume t) u +
        (Icc (2 * a) (4 * a)).indicator H u := by
    have h_ne : ∀ᵐ u ∂volume, u ≠ 2 * a := by rw [ae_iff]; simp
    filter_upwards [h_ne] with u hu2a
    rcases le_or_gt u 0 with hu0 | hu0
    · rw [indicator_of_notMem (s := Ioi 0) hu0.not_gt,
        indicator_of_notMem (s := Ioo 0 (2 * a)) (fun h ↦ hu0.not_gt h.1),
        indicator_of_notMem (s := Icc (2 * a) (4 * a)) (fun h ↦ by linarith [h.1]), zero_add]
    · rcases lt_or_gt_of_ne hu2a with hlt | hgt
      · rw [indicator_of_mem (s := Ioi 0) hu0,
          indicator_of_mem (s := Ioo 0 (2 * a)) ⟨hu0, hlt⟩,
          indicator_of_notMem (s := Icc (2 * a) (4 * a)) (fun h ↦ hlt.not_ge h.1), add_zero]
        dsimp only [H]
        rw [posConvolution_mul_eq_convolution_of_nonpos
            (indicator_Ioo_eq_zero_nonpos (2 * a) φσ)
            (indicator_Ioo_eq_zero_nonpos (2 * a) φσ),
          ← posConvolution_mul_eq_convolution_indicator_Ioo φσ φσ hu0.le hlt.le,
          posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ hu0.le,
          posConvolution_mul_eq_intervalIntegral_of_nonneg _ _ hu0.le,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hexp : Real.exp (-(σ * u)) = Real.exp (-(σ * s)) * Real.exp (-(σ * (u - s))) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only [φσ]; rw [hexp]; ring
      · rcases le_or_gt u (4 * a) with hle4 | hgt4
        · rw [indicator_of_mem (s := Ioi 0) hu0,
            indicator_of_notMem (s := Ioo 0 (2 * a)) (fun h ↦ hgt.not_gt h.2),
            indicator_of_mem (s := Icc (2 * a) (4 * a)) ⟨hgt.le, hle4⟩, zero_add]
        · rw [indicator_of_mem (s := Ioi 0) hu0,
            indicator_of_notMem (s := Ioo 0 (2 * a)) (fun h ↦ hgt.not_gt h.2),
            indicator_of_notMem (s := Icc (2 * a) (4 * a)) (fun h ↦ hgt4.not_ge h.2), zero_add]
          dsimp only [H]; rw [posConvolution_mul_apply_of_pos _ _ hu0]
          refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
          by_cases hs : s < 2 * a
          · rw [show Φσ (u - s) = 0 from indicator_of_notMem (fun h : u - s ∈ Ioo 0 (2 * a) ↦
              by linarith [h.2]) _, mul_zero]
          · rw [show Φσ s = 0 from indicator_of_notMem (fun h : s ∈ Ioo 0 (2 * a) ↦ hs h.2) _,
              zero_mul]
  rw [← h_ip, integral_congr_ae hae,
    integral_add ((integrable_indicator_iff measurableSet_Ioo).mpr h_int1)
      ((integrable_indicator_iff measurableSet_Icc).mpr h_int2),
    integral_indicator measurableSet_Ioo, integral_indicator measurableSet_Icc,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]

private lemma abs_integral_Icc_two_a_posConvolution_le {a K σ : ℝ} {φ : ℝ → ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hσ : 0 ≤ σ) (hφ : ContinuousOn φ (Icc 0 (2 * a)))
    (hφ_le : ∀ t ∈ Icc 0 (2 * a), |φ t| ≤ K) :
    let φσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * φ t
    let Φσ : ℝ → ℝ := (Ioo 0 (2 * a)).indicator φσ
    |∫ u in Icc (2 * a) (4 * a), posConvolution Φσ Φσ (ContinuousLinearMap.mul ℝ ℝ) volume u| ≤
      4 * a ^ 2 * K ^ 2 * Real.exp (-(2 * σ * a)) := by
  intro φσ Φσ
  have hφσ_cont : ContinuousOn φσ (Icc 0 (2 * a)) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul hφ
  have hΦσ_ioi : IntegrableOn Φσ (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((hφσ_cont.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self)).integrableOn
  have hΦσ_bdd : ∀ u ∈ Icc (2 * a) (4 * a),
      ‖posConvolution Φσ Φσ (ContinuousLinearMap.mul ℝ ℝ) volume u‖ ≤
        2 * a * K ^ 2 * Real.exp (-(2 * σ * a)) := fun u hu ↦ by
    rw [posConvolution_mul_eq_convolution_of_nonpos
        (indicator_Ioo_eq_zero_nonpos (2 * a) φσ)
        (indicator_Ioo_eq_zero_nonpos (2 * a) φσ), convolution_def]
    let dom : ℝ → ℝ := (Ioo 0 (2 * a)).indicator fun _ ↦ K ^ 2 * Real.exp (-(2 * σ * a))
    have hdom_int : Integrable dom volume := (integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) hdom_int (.of_forall fun s ↦ ?_)).trans_eq ?_)
    · simp only [ContinuousLinearMap.mul_apply']
      by_cases hs : s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hs, zero_mul, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hs]
      by_cases hus : u - s ∈ Ioo 0 (2 * a); swap
      · rw [indicator_of_notMem hus, mul_zero, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ by positivity) s
      rw [indicator_of_mem hus]; simp only [dom, indicator_of_mem hs, φσ, Real.norm_eq_abs]
      have hexp : |Real.exp (-(σ * s)) * φ s * (Real.exp (-(σ * (u - s))) * φ (u - s))| =
          Real.exp (-(σ * u)) * (|φ s| * |φ (u - s)|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
      rw [hexp]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hu.1, hσ] : -(σ * u) ≤ -(2 * σ * a)))
        (mul_le_mul (hφ_le s ⟨hs.1.le, hs.2.le⟩) (hφ_le (u - s) ⟨hus.1.le, hus.2.le⟩)
          (abs_nonneg _) hK)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Real.exp_pos _).le).trans_eq (by ring)
    · simp only [dom, integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a)]
      ring
  have hsub_2a : Icc (2 * a) (4 * a) ⊆ Ioi (0 : ℝ) := fun _ hu ↦
    mem_Ioi.mpr (by linarith [hu.1, ha])
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((integrable_posConvolution hΦσ_ioi hΦσ_ioi
      (ContinuousLinearMap.mul ℝ ℝ)).integrableOn.mono_set hsub_2a).norm
    (integrableOn_const (C := 2 * a * K ^ 2 * Real.exp (-(2 * σ * a)))
      (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hΦσ_bdd).trans_eq ?_)
  simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith : 0 ≤ 4 * a - 2 * a)]; ring

private lemma abs_integral_exp_mul_sub_le_of_two_mul_exp_bound {a K C σ : ℝ} {φ : ℝ → ℝ}
    (ha : 0 < a) (hσ : 0 ≤ σ) (hφ : ContinuousOn φ (Icc 0 (2 * a)))
    (hφ_le : ∀ t ∈ Icc 0 (2 * a), |φ t| ≤ K)
    (h2a : |∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) * φ t| ≤ C * Real.exp (-(σ * a))) :
    |∫ u in (0 : ℝ)..a, Real.exp (σ * u) * φ (a - u)| ≤ C + a * K := by
  let φσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * φ t
  have hφσ_cont : ContinuousOn φσ (Icc 0 (2 * a)) :=
    (Continuous.continuousOn (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul hφ
  have h_tail : |∫ t in a..(2 * a), φσ t| ≤ a * K * Real.exp (-(σ * a)) := by
    rw [intervalIntegral.integral_of_le (by linarith), ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (((hφσ_cont.mono (Icc_subset_Icc_left ha.le)).integrableOn_Icc (μ := volume)).mono_set
        Ioc_subset_Icc_self).norm
      (integrableOn_const (C := K * Real.exp (-(σ * a))) (hs := measure_Ioc_lt_top.ne))
      measurableSet_Ioc fun t ht ↦ ?_).trans_eq ?_)
    · simp only [φσ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [ht.1] : -(σ * t) ≤ -(σ * a)))
        (hφ_le t ⟨ha.le.trans ht.1.le, ht.2⟩) (abs_nonneg _) (Real.exp_pos _).le).trans_eq
        (mul_comm _ _)
    · simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 * a - a)]; ring
  have h_adj := intervalIntegral.integral_add_adjacent_intervals
    ((hφσ_cont.mono (Icc_subset_Icc_right (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) ha.le)
    ((hφσ_cont.mono (Icc_subset_Icc_left ha.le)).intervalIntegrable_of_Icc
      (μ := volume) (by linarith))
  have h_0a : |∫ t in (0 : ℝ)..a, φσ t| ≤ (C + a * K) * Real.exp (-(σ * a)) :=
    ((show ∫ t in (0 : ℝ)..a, φσ t = (∫ t in (0 : ℝ)..(2 * a), φσ t) - ∫ t in a..(2 * a), φσ t
      by linarith) ▸ abs_sub _ _).trans (by dsimp only [φσ] at *; linarith)
  have h_sub := intervalIntegral.integral_comp_sub_left
    (fun t ↦ Real.exp (σ * (a - t)) * φ t) a (a := 0) (b := a)
  simp only [sub_zero, sub_self, sub_sub_cancel] at h_sub
  have h_ch : ∫ u in (0 : ℝ)..a, Real.exp (σ * u) * φ (a - u) =
      Real.exp (σ * a) * ∫ t in (0 : ℝ)..a, φσ t := by
    rw [h_sub, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [φσ, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h_ch, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left h_0a (Real.exp_pos _).le).trans_eq
    (by rw [show Real.exp (σ * a) * ((C + a * K) * Real.exp (-(σ * a))) =
      (C + a * K) * (Real.exp (σ * a) * Real.exp (-(σ * a))) by ring,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

/-- **Sum-of-squares Phragmén theorem (continuous version)**: if `0 < a`, `f` and `g` are
continuous on `[0, 2 * a]`, and `posConvolution f f + posConvolution g g = 0` on `[0, 2 * a]`,
then both `f` and `g` vanish identically on `[0, a]`. -/
theorem eqOn_zero_of_posConvolution_self_add_self_eq_zero {a : ℝ} {f g : ℝ → ℝ}
    (ha : 0 < a) (hf : ContinuousOn f (Icc 0 (2 * a))) (hg : ContinuousOn g (Icc 0 (2 * a)))
    (hfg : ∀ t ∈ Icc 0 (2 * a),
      posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume t +
        posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume t = 0) :
    EqOn f 0 (Icc 0 a) ∧ EqOn g 0 (Icc 0 a) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set K := max (max Mf Mg) 0
  have hK : 0 ≤ K := le_max_right _ _
  have hf_le : ∀ t ∈ Icc 0 (2 * a), |f t| ≤ K := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hMf t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hg_le : ∀ t ∈ Icc 0 (2 * a), |g t| ≤ K := fun t ht ↦
    (Real.norm_eq_abs _ ▸ hMg t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hbounds (σ : ℝ) (hσ : 0 ≤ σ) :
      |∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) * f t| ≤ 4 * a * K * Real.exp (-(σ * a)) ∧
      |∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) * g t| ≤ 4 * a * K * Real.exp (-(σ * a)) := by
    let fσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * f t
    let gσ : ℝ → ℝ := fun t ↦ Real.exp (-(σ * t)) * g t
    let Fσ : ℝ → ℝ := (Ioo 0 (2 * a)).indicator fσ
    let Gσ : ℝ → ℝ := (Ioo 0 (2 * a)).indicator gσ
    have hsq_f : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 =
        (∫ t in (0 : ℝ)..(2 * a),
          Real.exp (-(σ * t)) * posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume t) +
        ∫ u in Icc (2 * a) (4 * a),
          posConvolution Fσ Fσ (ContinuousLinearMap.mul ℝ ℝ) volume u :=
      sq_integral_exp_neg_eq_add ha hf
    have hsq_g : (∫ t in (0 : ℝ)..(2 * a), gσ t) ^ 2 =
        (∫ t in (0 : ℝ)..(2 * a),
          Real.exp (-(σ * t)) * posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume t) +
        ∫ u in Icc (2 * a) (4 * a),
          posConvolution Gσ Gσ (ContinuousLinearMap.mul ℝ ℝ) volume u :=
      sq_integral_exp_neg_eq_add ha hg
    have h0 : (∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) *
        posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume t) +
        ∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) *
          posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume t = 0 := by
      have hi₁ : IntervalIntegrable (fun t ↦ Real.exp (-(σ * t)) *
          posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume t) volume 0 (2 * a) :=
        ((Continuous.continuousOn (by fun_prop :
            Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul
          (continuousOn_posConvolution_Icc hf hf)).intervalIntegrable_of_Icc (μ := volume)
          (by linarith)
      have hi₂ : IntervalIntegrable (fun t ↦ Real.exp (-(σ * t)) *
          posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume t) volume 0 (2 * a) :=
        ((Continuous.continuousOn (by fun_prop :
            Continuous fun t : ℝ ↦ Real.exp (-(σ * t)))).mul
          (continuousOn_posConvolution_Icc hg hg)).intervalIntegrable_of_Icc (μ := volume)
          (by linarith)
      rw [← intervalIntegral.integral_add hi₁ hi₂]
      exact (intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le (by linarith)] at ht
        rw [← mul_add, hfg t ht, mul_zero]).trans intervalIntegral.integral_zero
    have hsum_sq : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 +
        (∫ t in (0 : ℝ)..(2 * a), gσ t) ^ 2 ≤ (4 * a * K * Real.exp (-(σ * a))) ^ 2 := by
      have hbf : |∫ u in Icc (2 * a) (4 * a),
          posConvolution Fσ Fσ (ContinuousLinearMap.mul ℝ ℝ) volume u| ≤
          4 * a ^ 2 * K ^ 2 * Real.exp (-(2 * σ * a)) :=
        abs_integral_Icc_two_a_posConvolution_le ha hK hσ hf hf_le
      have hbg : |∫ u in Icc (2 * a) (4 * a),
          posConvolution Gσ Gσ (ContinuousLinearMap.mul ℝ ℝ) volume u| ≤
          4 * a ^ 2 * K ^ 2 * Real.exp (-(2 * σ * a)) :=
        abs_integral_Icc_two_a_posConvolution_le ha hK hσ hg hg_le
      have hexp2 : Real.exp (-(2 * σ * a)) = Real.exp (-(σ * a)) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hsum_eq : (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 + (∫ t in (0 : ℝ)..(2 * a), gσ t) ^ 2 =
          (∫ u in Icc (2 * a) (4 * a),
            posConvolution Fσ Fσ (ContinuousLinearMap.mul ℝ ℝ) volume u) +
          ∫ u in Icc (2 * a) (4 * a),
            posConvolution Gσ Gσ (ContinuousLinearMap.mul ℝ ℝ) volume u := by
        calc (∫ t in (0 : ℝ)..(2 * a), fσ t) ^ 2 + (∫ t in (0 : ℝ)..(2 * a), gσ t) ^ 2
            = ((∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) *
                  posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume t) +
                ∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) *
                  posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume t) +
              ((∫ u in Icc (2 * a) (4 * a),
                  posConvolution Fσ Fσ (ContinuousLinearMap.mul ℝ ℝ) volume u) +
                ∫ u in Icc (2 * a) (4 * a),
                  posConvolution Gσ Gσ (ContinuousLinearMap.mul ℝ ℝ) volume u) := by
              rw [hsq_f, hsq_g]; ring
          _ = _ := by rw [h0, zero_add]
      rw [hsum_eq]
      calc _ ≤ |∫ u in Icc (2 * a) (4 * a),
                posConvolution Fσ Fσ (ContinuousLinearMap.mul ℝ ℝ) volume u| +
              |∫ u in Icc (2 * a) (4 * a),
                posConvolution Gσ Gσ (ContinuousLinearMap.mul ℝ ℝ) volume u| :=
          add_le_add (le_abs_self _) (le_abs_self _)
        _ ≤ 4 * a ^ 2 * K ^ 2 * Real.exp (-(2 * σ * a)) +
            4 * a ^ 2 * K ^ 2 * Real.exp (-(2 * σ * a)) := add_le_add hbf hbg
        _ ≤ (4 * a * K * Real.exp (-(σ * a))) ^ 2 := by
          rw [hexp2]; nlinarith [sq_nonneg (a * K * Real.exp (-(σ * a)))]
    have hbd (x : ℝ) (hx : x ^ 2 ≤ (4 * a * K * Real.exp (-(σ * a))) ^ 2) :
        |x| ≤ 4 * a * K * Real.exp (-(σ * a)) := by
      simpa only [sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ 4 * a * K * Real.exp (-(σ * a)))]
        using hx
    exact ⟨hbd _ ((le_add_of_nonneg_right (sq_nonneg _)).trans hsum_sq),
      hbd _ ((le_add_of_nonneg_left (sq_nonneg _)).trans hsum_sq)⟩
  have single_zero {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 (2 * a)))
      (hφ_le : ∀ t ∈ Icc 0 (2 * a), |φ t| ≤ K)
      (hbd : ∀ σ ≥ 0,
        |∫ t in (0 : ℝ)..(2 * a), Real.exp (-(σ * t)) * φ t| ≤
          4 * a * K * Real.exp (-(σ * a))) :
      EqOn φ 0 (Icc 0 a) := by
    have hrev : ContinuousOn (fun u ↦ φ (a - u)) (Icc 0 a) :=
      hφ.comp (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ ⟨sub_nonneg.mpr hu.2, (sub_le_self a hu.1).trans (by linarith)⟩
    have hrev_zero := eqOn_zero_of_abs_integral_exp_mul_le ha hrev fun σ hσ ↦
      abs_integral_exp_mul_sub_le_of_two_mul_exp_bound ha hσ hφ hφ_le (hbd σ hσ)
    intro t ht
    simpa only [sub_sub_cancel, Pi.zero_apply] using
      hrev_zero ⟨sub_nonneg.mpr ht.2, sub_le_self a ht.1⟩
  exact ⟨single_zero hf hf_le fun σ hσ ↦ (hbounds σ hσ).1,
    single_zero hg hg_le fun σ hσ ↦ (hbounds σ hσ).2⟩

private lemma ae_eq_zero_Ioo_of_primitive_eq_zero' {T a : ℝ} {f : ℝ → ℝ}
    (ha : a ≤ T) (hf : IntegrableOn f (Ioo 0 T))
    (hF : ∀ t ∈ Ioo 0 a, ∫ s in (0 : ℝ)..t, (Ioo 0 T).indicator f s = 0) :
    f =ᵐ[volume.restrict (Ioo 0 a)] 0 := by
  have hA_loc := ((integrable_indicator_iff measurableSet_Ioo).mpr hf).locallyIntegrable
  filter_upwards [ae_restrict_of_ae (LocallyIntegrable.ae_hasDerivAt_integral hA_loc),
    ae_restrict_mem measurableSet_Ioo] with x hderiv hx
  have h_ev : (fun y ↦ ∫ s in (0 : ℝ)..y, (Ioo 0 T).indicator f s) =ᶠ[𝓝 x] 0 := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hF y hy
  have hAx : (Ioo 0 T).indicator f x = 0 :=
    (hderiv 0).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_ev)
  rw [indicator_of_mem (s := Ioo 0 T) ⟨hx.1, hx.2.trans_le ha⟩] at hAx
  simpa only [Pi.zero_apply] using hAx

private lemma primitive_eq_conv_indicator_one' {T : ℝ} {A : ℝ → ℝ}
    (hA_supp : ∀ s ∉ Ioo 0 T, A s = 0) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∫ s in (0 : ℝ)..t, A s =
      ((Ioo 0 T).indicator (fun _ ↦ 1) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) t := by
  rw [← convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul,
    convolution_def, intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
    ← integral_indicator measurableSet_Ioo]
  congr 1 with s; simp only [ContinuousLinearMap.mul_apply']
  by_cases hs : s ∈ Ioo 0 t
  · have hts : t - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, (sub_lt_self t hs.1).trans_le ht.2⟩
    rw [indicator_of_mem hs, indicator_of_mem hts, mul_one]
  · rw [indicator_of_notMem hs]; by_cases hsT : s ∈ Ioo 0 T
    · rw [indicator_of_notMem (fun hts : t - s ∈ Ioo 0 T ↦ hs ⟨hsT.1, by linarith [hts.1]⟩),
        mul_zero]
    · rw [hA_supp s hsT, zero_mul]

private lemma convolutionExistsAt_of_integrable_of_bdd {a b : ℝ → ℝ}
    (ha : Integrable a volume) (hb : AEStronglyMeasurable b volume)
    {C : ℝ} (hb_bdd : ∀ x, ‖b x‖ ≤ C) (x : ℝ) :
    ConvolutionExistsAt a b x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hb_sub : AEStronglyMeasurable (fun u ↦ b (x - u)) volume :=
    hb.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
  have hint : Integrable (fun u ↦ b (x - u) * a u) volume :=
    ha.bdd_mul hb_sub (Eventually.of_forall fun u ↦ hb_bdd (x - u))
  exact hint.congr (Eventually.of_forall fun u ↦ by
    simp only [ContinuousLinearMap.mul_apply', mul_comm])

private lemma conv_mul_assoc_of_integrable_of_bdd {f g h : ℝ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hh : AEStronglyMeasurable h volume) {C : ℝ} (hh_bdd : ∀ x, ‖h x‖ ≤ C) (t : ℝ) :
    ((f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] g) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h) t =
      (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (g ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] h)) t := by
  have hh_norm_bdd : ∀ x, ‖‖h x‖‖ ≤ C := fun x ↦ by simpa only [norm_norm] using hh_bdd x
  have hgh_cont : Continuous
      ((fun x ↦ ‖g x‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun x ↦ ‖h x‖)) :=
    continuous_convolution_mul_of_integrable_of_bdd hg.norm hh.norm hh_norm_bdd
  have hgh_bdd : ∀ x,
      ‖((fun y ↦ ‖g y‖) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (fun y ↦ ‖h y‖)) x‖ ≤
        (∫ r, ‖g r‖) * C := by
    intro x
    rw [convolution_def]
    refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
      (.of_forall fun _ ↦ norm_nonneg _) (hg.norm.mul_const C) (.of_forall fun u ↦ ?_)).trans_eq
      (integral_mul_const C _))
    simp only [ContinuousLinearMap.mul_apply', Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using hh_bdd (x - u)) (abs_nonneg _)
  exact convolution_assoc (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ) (fun x y z ↦ mul_assoc x y z)
    hf.aestronglyMeasurable hg.aestronglyMeasurable hh
    (hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg)
    (Eventually.of_forall fun x ↦
      convolutionExistsAt_of_integrable_of_bdd hg.norm hh.norm hh_norm_bdd x)
    (convolutionExistsAt_of_integrable_of_bdd hf.norm hgh_cont.aestronglyMeasurable hgh_bdd t)

/-- **Sum-of-squares Phragmén theorem ($L^1$ version)**: if `0 < T`, `f, g ∈ L¹(0, T)`, and
`posConvolution f f + posConvolution g g = 0` a.e. on `(0, T)`, then `f` and `g` vanish a.e. on
`(0, T / 2)`. -/
theorem ae_eq_zero_half_of_posConvolution_self_add_self_ae_eq_zero_Ioo {T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 T)) (hg : IntegrableOn g (Ioo 0 T))
    (hconv : posConvolution f f (ContinuousLinearMap.mul ℝ ℝ) volume +
        posConvolution g g (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume.restrict (Ioo 0 T)] 0) :
    f =ᵐ[volume.restrict (Ioo 0 (T / 2))] 0 ∧ g =ᵐ[volume.restrict (Ioo 0 (T / 2))] 0 := by
  let A := (Ioo 0 T).indicator f
  let B := (Ioo 0 T).indicator g
  let J := (Ioo 0 T).indicator (fun _ ↦ (1 : ℝ))
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, A s
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, B s
  have hA_int : Integrable A volume := (integrable_indicator_iff measurableSet_Ioo).mpr hf
  have hB_int : Integrable B volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hJ_int : Integrable J volume := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_const (hs := measure_Ioo_lt_top.ne))
  have hJ_bdd : ∀ x, ‖J x‖ ≤ 1 := fun x ↦ by by_cases hx : x ∈ Ioo 0 T <;> simp [J, hx]
  have hJA : ∀ t ∈ Icc 0 T, F t = (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) t := fun t ht ↦
    primitive_eq_conv_indicator_one' (fun s hs ↦ indicator_of_notMem hs f) ht
  have hJB : ∀ t ∈ Icc 0 T, G t = (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) t := fun t ht ↦
    primitive_eq_conv_indicator_one' (fun s hs ↦ indicator_of_notMem hs g) ht
  have hF_cont : ContinuousOn F (Icc 0 T) :=
    (continuous_convolution_mul_of_integrable_of_bdd hA_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJA t ht).trans
        (by rw [convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul])
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (continuous_convolution_mul_of_integrable_of_bdd hB_int hJ_int.aestronglyMeasurable
      hJ_bdd).continuousOn.congr fun t ht ↦ (hJB t ht).trans
        (by rw [convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul])
  have hconv_assoc (u : ℝ → ℝ) (hu_int : Integrable u volume)
      (hJU_eq : ∀ t ∈ Icc 0 T, (∫ s in (0 : ℝ)..t, u s) =
        (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) t)
      (hu_supp : ∀ x ≤ 0, u x = 0) :
      ∀ t ∈ Icc 0 T,
        posConvolution (fun s ↦ ∫ r in (0 : ℝ)..s, u r) (fun s ↦ ∫ r in (0 : ℝ)..s, u r)
          (ContinuousLinearMap.mul ℝ ℝ) volume t =
        (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
            (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u))) t := fun t ht ↦ by
    let U : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, u r
    have h_eq : posConvolution U U (ContinuousLinearMap.mul ℝ ℝ) volume t =
        ((J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u)) t := by
      rw [← posConvolution_mul_eq_convolution_of_nonpos
          (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos
            (indicator_Ioo_eq_zero_nonpos T _) hu_supp hx)
          (fun _ hx ↦ convolution_mul_eq_zero_of_nonpos
            (indicator_Ioo_eq_zero_nonpos T _) hu_supp hx)]
      rcases eq_or_lt_of_le ht.1 with rfl | hpos; · simp
      rw [posConvolution_mul_apply_of_pos _ _ hpos, posConvolution_mul_apply_of_pos _ _ hpos]
      refine intervalIntegral.integral_congr fun s hs_u ↦ ?_; rw [uIcc_of_le hpos.le] at hs_u
      dsimp only [U]
      rw [hJU_eq s ⟨hs_u.1, hs_u.2.trans ht.2⟩,
        hJU_eq (t - s) ⟨sub_nonneg.mpr hs_u.2, (sub_le_self t hs_u.1).trans ht.2⟩]
    have hJU_bdd : ∀ x, ‖(J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) x‖ ≤ (∫ r, ‖u r‖) * 1 :=
      fun x ↦ by
        rw [convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul]
        exact TauCeti.norm_integral_kernel_smul_sub_le hu_int hJ_bdd x
    have h_mul_J : u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) =
        J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) := by
      ext s
      rw [convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul
          (f := J) (f' := u),
        ← conv_mul_assoc_of_integrable_of_bdd hu_int hu_int hJ_int.aestronglyMeasurable hJ_bdd s,
        convolution_symm (ContinuousLinearMap.mul ℝ ℝ) ContinuousLinearMap.flip_mul
          (f := u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] u) (f' := J)]
    rw [h_eq, conv_mul_assoc_of_integrable_of_bdd hJ_int hu_int
      (hJ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hu_int).aestronglyMeasurable
      hJU_bdd t, h_mul_J]
  have h_sum_ioo : ∀ᵐ u ∂volume, u ∈ Ioo 0 T →
      (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) u +
        (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) u = 0 := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hconv, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
    rwa [← posConvolution_mul_eq_convolution_indicator_Ioo f f hu_mem.1.le hu_mem.2.le,
      ← posConvolution_mul_eq_convolution_indicator_Ioo g g hu_mem.1.le hu_mem.2.le]
  have hAA_int : Integrable (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) volume :=
    hA_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hA_int
  have hBB_int : Integrable (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) volume :=
    hB_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hB_int
  have h_inner_sum : ∀ s ≤ T,
      (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A)) s +
      (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
          (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B)) s = 0 := fun s hsT ↦ by
      rw [convolution_def, convolution_def]
      simp only [ContinuousLinearMap.mul_apply']
      have h_exA : Integrable
          (fun u ↦ J u * (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) (s - u)) volume := by
        simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', Function.comp_def] using
          convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
            hJ_int.aestronglyMeasurable (Eventually.of_forall hJ_bdd) hAA_int s
      have h_exB : Integrable
          (fun u ↦ J u * (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) (s - u)) volume := by
        simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', Function.comp_def] using
          convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
            hJ_int.aestronglyMeasurable (Eventually.of_forall hJ_bdd) hBB_int s
      rw [← integral_add h_exA h_exB]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [(Measure.measurePreserving_sub_left volume s).quasiMeasurePreserving.ae
        h_sum_ioo] with u hu
      simp only [Pi.zero_apply]
      by_cases hu_mem : u ∈ Ioo 0 T
      · rcases le_or_gt (s - u) 0 with hle | hgt
        · rw [convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_nonpos T f)
            (indicator_Ioo_eq_zero_nonpos T f) hle,
            convolution_mul_eq_zero_of_nonpos (indicator_Ioo_eq_zero_nonpos T g)
            (indicator_Ioo_eq_zero_nonpos T g) hle]; ring
        · have hsuT : s - u < T := by linarith [hu_mem.1]
          have hadd : J u * (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) (s - u) +
              J u * (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) (s - u) =
              J u * ((A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A) (s - u) +
                (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B) (s - u)) := by ring
          rw [hadd, hu ⟨hgt, hsuT⟩, mul_zero]
      · simp [J, indicator_of_notMem hu_mem]
  have hFG_zero : ∀ t ∈ Icc 0 T,
      posConvolution F F (ContinuousLinearMap.mul ℝ ℝ) volume t +
        posConvolution G G (ContinuousLinearMap.mul ℝ ℝ) volume t = 0 := fun t ht ↦ by
    rw [hconv_assoc A hA_int hJA (indicator_Ioo_eq_zero_nonpos T f) t ht,
      hconv_assoc B hB_int hJB (indicator_Ioo_eq_zero_nonpos T g) t ht,
      convolution_def, convolution_def]
    simp only [ContinuousLinearMap.mul_apply']
    have hJA_int : Integrable (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A)) volume :=
      hJ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hAA_int
    have hJB_int : Integrable (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B)) volume :=
      hJ_int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hBB_int
    have h_ex1 : Integrable (fun u ↦ J u * (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A)) (t - u)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', Function.comp_def] using
        convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
          hJ_int.aestronglyMeasurable (Eventually.of_forall hJ_bdd) hJA_int t
    have h_ex2 : Integrable (fun u ↦ J u * (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B)) (t - u)) volume := by
      simpa only [ConvolutionExistsAt, ContinuousLinearMap.mul_apply', Function.comp_def] using
        convolutionExists_of_ae_norm_le_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
          hJ_int.aestronglyMeasurable (Eventually.of_forall hJ_bdd) hJB_int t
    rw [← integral_add h_ex1 h_ex2]
    refine integral_eq_zero_of_ae (.of_forall fun u ↦ ?_)
    simp only [Pi.zero_apply]
    by_cases hu_mem : u ∈ Ioo 0 T
    · have htuT : t - u ≤ T := by linarith [hu_mem.1, ht.2]
      calc _ = J u * ((J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                (A ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] A)) (t - u) +
              (J ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
                (B ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] B)) (t - u)) := by ring
        _ = 0 := by rw [h_inner_sum (t - u) htuT, mul_zero]
    · simp [J, indicator_of_notMem hu_mem]
  have hT2 : 0 < T / 2 := half_pos hT
  have h2T2 : 2 * (T / 2) = T := by ring
  obtain ⟨hF0, hG0⟩ := eqOn_zero_of_posConvolution_self_add_self_eq_zero hT2
    (h2T2.symm ▸ hF_cont) (h2T2.symm ▸ hG_cont) (fun t ht ↦ hFG_zero t (h2T2 ▸ ht))
  exact ⟨ae_eq_zero_Ioo_of_primitive_eq_zero' (by linarith) hf fun t ht ↦ hF0 ⟨ht.1.le, ht.2.le⟩,
    ae_eq_zero_Ioo_of_primitive_eq_zero' (by linarith) hg fun t ht ↦ hG0 ⟨ht.1.le, ht.2.le⟩⟩

/-- $L^1[a, b]$ half-interval sum-of-squares vanishing: if $u *_a u + v *_a v = 0$ a.e. on
$[a, a + \delta]$ for some $\delta > 0$ with $a + \delta \le b$, then both $u$ and $v$ vanish a.e.
on $[a, a + \delta / 2]$. -/
theorem intervalConvCLM_one_self_add_self_eq_zero_ae {a b δ : ℝ} (hδ : 0 < δ) (hab : a + δ ≤ b)
    {u v : Lp ℝ 1 (volume.restrict (Icc a b))}
    (huv : ((intervalConvCLM 1 a b u u + intervalConvCLM 1 a b v v :
        Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ))] 0) :
    (u : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ / 2))] 0 ∧
      (v : ℝ → ℝ) =ᵐ[volume.restrict (Icc a (a + δ / 2))] 0 := by
  let u₀ : ℝ → ℝ := fun s ↦ (u : ℝ → ℝ) (s + a)
  let v₀ : ℝ → ℝ := fun s ↦ (v : ℝ → ℝ) (s + a)
  have hint (w : Lp ℝ 1 (volume.restrict (Icc a b))) :
      IntegrableOn (fun s ↦ (w : ℝ → ℝ) (s + a)) (Ioo 0 δ) volume := by
    have hsub : ((Ioo 0 δ).indicator fun s ↦ (w : ℝ → ℝ) (s + a)) =
        fun s ↦ (Ioo a (a + δ)).indicator (w : ℝ → ℝ) (s + a) := by
      ext s; by_cases hs : s ∈ Ioo 0 δ
      · rw [indicator_of_mem hs, indicator_of_mem (s := Ioo a (a + δ))
          ⟨by linarith [hs.1], by linarith [hs.2]⟩]
      · rw [indicator_of_notMem hs, indicator_of_notMem (fun h : s + a ∈ Ioo a (a + δ) ↦
          hs ⟨by linarith [h.1], by linarith [h.2]⟩)]
    rw [← integrable_indicator_iff measurableSet_Ioo, hsub]
    have hIoo_sub : Ioo a (a + δ) ⊆ Icc a b := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hab⟩
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr
      ((show IntegrableOn (w : ℝ → ℝ) (Icc a b) volume from
        (Lp.memLp w).integrable Fact.out).mono_set hIoo_sub)).comp_add_right a
  have hconv0 : posConvolution u₀ u₀ (ContinuousLinearMap.mul ℝ ℝ) volume +
      posConvolution v₀ v₀ (ContinuousLinearMap.mul ℝ ℝ) volume
        =ᵐ[volume.restrict (Ioo 0 δ)] 0 := by
    have hsub_ic : Icc a (a + δ) ⊆ Icc a b := Icc_subset_Icc_right hab
    have h_add := ae_restrict_of_ae_restrict_of_subset hsub_ic
      (Lp.coeFn_add (intervalConvCLM 1 a b u u) (intervalConvCLM 1 a b v v))
    have h_uu := ae_restrict_of_ae_restrict_of_subset hsub_ic (coeFn_intervalConvCLM u u)
    have h_vv := ae_restrict_of_ae_restrict_of_subset hsub_ic (coeFn_intervalConvCLM v v)
    have h_zero : ((intervalConvCLM 1 a b u u + intervalConvCLM 1 a b v v :
        Lp ℝ 1 (volume.restrict (Icc a b))) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a (a + δ))] 0 :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self huv
    have h_all : ∀ᵐ t ∂volume.restrict (Ioo a (a + δ)),
        intervalConv a u u t + intervalConv a v v t = 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_add,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_uu,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self h_vv, h_zero] with t ha huu hvv hz
      rw [← huu, ← hvv, ← Pi.add_apply, ← ha, hz]; rfl
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(measurePreserving_add_right volume a).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp h_all)] with s hs hs_mem
    have hsa : s + a ∈ Ioo a (a + δ) := ⟨by linarith [hs_mem.1], by linarith [hs_mem.2]⟩
    have huu := intervalConv_eq_posConvolution hsa.1.le (u : ℝ → ℝ) (u : ℝ → ℝ)
    have hvv := intervalConv_eq_posConvolution hsa.1.le (v : ℝ → ℝ) (v : ℝ → ℝ)
    rw [add_sub_cancel_right] at huu hvv
    rw [Pi.add_apply, ← huu, ← hvv]; exact hs hsa
  obtain ⟨hu0, hv0⟩ := ae_eq_zero_half_of_posConvolution_self_add_self_ae_eq_zero_Ioo hδ
    (hint u) (hint v) hconv0
  have hshift {w : ℝ → ℝ} (hw : (fun s ↦ w (s + a)) =ᵐ[volume.restrict (Ioo 0 (δ / 2))] 0) :
      w =ᵐ[volume.restrict (Icc a (a + δ / 2))] 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, EventuallyEq,
      ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [(measurePreserving_sub_right volume a).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioo).mp hw)] with t ht ht_mem
    simpa only [sub_add_cancel, Pi.zero_apply] using
      ht ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
  exact ⟨hshift hu0, hshift hv0⟩

end Papers.arxiv_2309_07148
