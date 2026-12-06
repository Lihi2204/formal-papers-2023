module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2309_11893.ErrorPerformance
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import Papers.arxiv_2309_11893.SystemModel
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Optimal Phase Shifting Diversity Order and Heterogeneous Counterexample

This module completes Section IV-C (`RISCOMMLsubmitted.tex:226-235`) of Selimis, Peppas,
Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered Communications Over
Nakagami-$m$ Fading* (`arXiv:2309.11893v1`), proving exact outage and average BER diversity order
$\sum_{n \in s} \min\{m_{h_n}, m_{g_n}\}$ for Optimal Phase Shifting (OPS) without direct link
over independent double-Nakagami fading channels, and constructing a concrete `Measure.pi`
counterexample refuting the paper's stated $\min\{\sum m_{h_n}, \sum m_{g_n}\}$ formula.

## Main declarations

- `doubleNakagami_measureReal_le_upper` & `doubleNakagami_measureReal_lower`: Single-link
  double-Nakagami lower-tail upper bound (exponent $\theta < 2 \min(m_h, m_g)$ via Markov's
  inequality and negative moments) and matching lower bound (exponent $2 \min(m_h, m_g)$).
- `opsOutageProb_noDirect_upper_bound`, `opsOutageProb_noDirect_upper_bound_atTop`, &
  `opsOutageProb_noDirect_lower_bound`: Multi-element OPS outage lower-tail bounds without direct
  link.
- `opsBER_noDirect_upper_bound` & `opsBER_noDirect_lower_bound`: Multi-element OPS average BER
  bounds for binary modulation parameters $(p, q)$ without direct link.
- `opsOutage_diversityOrder_tendsto` & `opsBER_diversityOrder_tendsto`: Exact high-SNR diversity
  order limits proving $d_{\mathrm{OPS}} = \sum_{n \in s} \min\{m_{h_n}, m_{g_n}\}$.
- `opsDiversityOrder_erratum_counterexample`: Heterogeneous two-element `Measure.pi`
  counterexample with $(m_{h_1}, m_{g_1}) = (1, 3)$ and $(m_{h_2}, m_{g_2}) = (3, 1)$, proving
  true outage and BPSK BER diversity order $2$ while the paper's formula yields $4$.
- `rpsSNR_singleton_noDirect_eq_opsSNR` & `rpsDiversityOrder_singleton_noDirect_ne_one`:
  Pointwise equality $\gamma_R = \gamma_C$ for a single-element RIS without direct link and
  `Measure.pi` witness with $m_h = m_g = 2$ showing diversity order $2 \ne 1$, establishing the
  necessity of $2 \le |s|$ in `rpsDiversityOrder_noDirect_eq_one`.

## Source correspondence

- Section IV-C (`RISCOMMLsubmitted.tex:226-235`): OPS diversity order analysis without direct link.

## Formalization Notes

- `RISCOMMLsubmitted.tex:234`: the paper states the OPS diversity order over independent double
  Nakagami-$m$ fading channels as $\min\left\{\sum_{n=1}^N m_{h_n}, \sum_{n=1}^N m_{g_n}\right\}$
  instead of $\sum_{n=1}^N \min\{m_{h_n}, m_{g_n}\}$; see
  `opsDiversityOrder_erratum_counterexample`.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped NNReal ENNReal

public section

/-! ### Single-Link Double-Nakagami Lower-Tail Bounds -/

private lemma isProbabilityMeasure_of_hasLaw_nakagami {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : Ω₀ → ℝ} {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hX : HasLaw X (TauCeti.Probability.nakagamiMeasure m Ω) P) :
    IsProbabilityMeasure P := by
  have : IsProbabilityMeasure (P.map X) := by
    rw [hX.map_eq]
    exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  exact Measure.isProbabilityMeasure_of_map hX.aemeasurable

private lemma doubleNakagamiMoment_pos {mH mG ΩH ΩG k : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hkH : -2 * mH < k) (hkG : -2 * mG < k) :
    0 < doubleNakagamiMoment mH mG ΩH ΩG k := by
  rw [doubleNakagamiMoment_def]
  have hscale := doubleNakagamiScale_pos hmH hmG hΩH hΩG
  exact div_pos
    (mul_pos (rpow_pos_of_pos hscale _)
      (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))))
    (mul_pos (Real.Gamma_pos_of_pos hmH) (Real.Gamma_pos_of_pos hmG))

/-- Single-link double-Nakagami lower-tail upper bound: for independent
$H \sim \mathrm{Nakagami}(m_h, \Omega_h)$ and $G \sim \mathrm{Nakagami}(m_g, \Omega_g)$,
$0 < \theta < 2 \min(m_h, m_g)$, and $r > 0$,
$\mathbb{P}(H G \le r) \le \mu_X(-\theta)\,r^\theta$. -/
theorem doubleNakagami_measureReal_le_upper {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG θ r : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hθ0 : 0 < θ) (hθ : θ < 2 * min mH mG) (hr : 0 < r)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    P.real {ω | H ω * G ω ≤ r} ≤ doubleNakagamiMoment mH mG ΩH ΩG (-θ) * r ^ θ := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_nakagami hmH hΩH hH
  have hkH : -2 * mH < -θ := by linarith [min_le_left mH mG]
  have hkG : -2 * mG < -θ := by linarith [min_le_right mH mG]
  have hH_pos : ∀ᵐ ω ∂P, 0 < H ω :=
    (hH.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mH ΩH)
  have hG_pos : ∀ᵐ ω ∂P, 0 < G ω :=
    (hG.ae_iff measurableSet_Ioi.mem).mpr (TauCeti.Probability.ae_pos_nakagamiMeasure mG ΩG)
  have hf_nn : 0 ≤ᵐ[P] fun ω ↦ (H ω * G ω) ^ (-θ) := by
    filter_upwards [hH_pos, hG_pos] with ω hωH hωG
    exact rpow_nonneg (mul_pos hωH hωG).le (-θ)
  have hae_mul : (fun ω ↦ (H ω * G ω) ^ (-θ)) =ᵐ[P] fun ω ↦ H ω ^ (-θ) * G ω ^ (-θ) := by
    filter_upwards [hH_pos, hG_pos] with ω hωH hωG
    exact mul_rpow hωH.le hωG.le
  have hintH : Integrable (fun ω ↦ H ω ^ (-θ)) P := by
    refine (integrable_map_measure (measurable_id.pow_const (-θ)).aestronglyMeasurable
      hH.aemeasurable).mp ?_
    rw [hH.map_eq]
    exact (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hmH hΩH (-θ)).mpr hkH
  have hintG : Integrable (fun ω ↦ G ω ^ (-θ)) P := by
    refine (integrable_map_measure (measurable_id.pow_const (-θ)).aestronglyMeasurable
      hG.aemeasurable).mp ?_
    rw [hG.map_eq]
    exact (TauCeti.Probability.integrable_rpow_nakagamiMeasure_iff hmG hΩG (-θ)).mpr hkG
  have hint_prod : Integrable (fun ω ↦ (H ω * G ω) ^ (-θ)) P :=
    ((hindep.comp (measurable_id.pow_const (-θ)) (measurable_id.pow_const (-θ))).integrable_mul
      hintH hintG).congr hae_mul.symm
  have hsub_ae : {ω | H ω * G ω ≤ r} ≤ᵐ[P] {ω | r ^ (-θ) ≤ (H ω * G ω) ^ (-θ)} := by
    filter_upwards [hH_pos, hG_pos] with ω hωH hωG hle
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hωH hωG) hle (by linarith)
  have hrpow_mul : r ^ θ * r ^ (-θ) = 1 := by rw [← rpow_add hr]; simp
  calc
    P.real {ω | H ω * G ω ≤ r}
      ≤ P.real {ω | r ^ (-θ) ≤ (H ω * G ω) ^ (-θ)} :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
    _ = r ^ θ * (r ^ (-θ) * P.real {ω | r ^ (-θ) ≤ (H ω * G ω) ^ (-θ)}) := by
        rw [← mul_assoc, hrpow_mul, one_mul]
    _ ≤ r ^ θ * ∫ ω, (H ω * G ω) ^ (-θ) ∂P := mul_le_mul_of_nonneg_left
        (MeasureTheory.mul_meas_ge_le_integral_of_nonneg hf_nn hint_prod (r ^ (-θ)))
        (rpow_pos_of_pos hr θ).le
    _ = doubleNakagamiMoment mH mG ΩH ΩG (-θ) * r ^ θ := by
        rw [integral_rpow_mul_of_hasLaw_nakagamiMeasure hmH hmG hΩH hΩG hkH hkG hH hG hindep,
          mul_comm]

private lemma nakagamiMeasure_Ioo_half_lower {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∃ c > 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      c * r ^ (2 * m) ≤ (TauCeti.Probability.nakagamiMeasure m Ω).real (Ioo (r / 2) r) := by
  let k₀ : ℝ := 2 * (m / Ω) ^ m / Real.Gamma m * Real.exp (-(m / Ω))
  let k₁ : ℝ := min ((2 : ℝ) ^ (1 - 2 * m)) 1
  have hk₀ : 0 < k₀ := mul_pos (div_pos (mul_pos two_pos (rpow_pos_of_pos (div_pos hm hΩ) m))
    (Real.Gamma_pos_of_pos hm)) (Real.exp_pos _)
  have hk₁ : 0 < k₁ := lt_min (rpow_pos_of_pos zero_lt_two _) zero_lt_one
  refine ⟨k₀ * k₁ / 2, by positivity, fun r ⟨hr0, hr1⟩ ↦ ?_⟩
  have : IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure m Ω) :=
    TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  have hpdf_lb : ∀ x ∈ Ioo (r / 2) r,
      ENNReal.ofReal (k₀ * k₁ * r ^ (2 * m - 1)) ≤ TauCeti.Probability.nakagamiPDF m Ω x := by
    intro x ⟨hx_low, hx_high⟩
    have hx0 : 0 < x := lt_trans (by positivity) hx_low
    have hx1 : x ≤ 1 := hx_high.le.trans hr1
    rw [TauCeti.Probability.nakagamiPDF_of_pos hm hΩ hx0]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow_lb : k₁ * r ^ (2 * m - 1) ≤ x ^ (2 * m - 1) := by
      rcases le_or_gt 1 (2 * m) with hm_ge | hm_lt
      · have hr_eq : (r / 2) ^ (2 * m - 1) = (2 : ℝ) ^ (1 - 2 * m) * r ^ (2 * m - 1) := by
          rw [div_eq_inv_mul, mul_rpow (by norm_num) hr0.le, ← Real.rpow_neg_one (2 : ℝ),
            ← Real.rpow_mul (by norm_num)]
          congr 2; ring
        calc
          k₁ * r ^ (2 * m - 1) ≤ (2 : ℝ) ^ (1 - 2 * m) * r ^ (2 * m - 1) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (rpow_nonneg hr0.le _)
          _ = (r / 2) ^ (2 * m - 1) := hr_eq.symm
          _ ≤ x ^ (2 * m - 1) := rpow_le_rpow (by positivity) hx_low.le (by linarith)
      · calc
          k₁ * r ^ (2 * m - 1) ≤ 1 * r ^ (2 * m - 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (rpow_nonneg hr0.le _)
          _ = r ^ (2 * m - 1) := one_mul _
          _ ≤ x ^ (2 * m - 1) := Real.rpow_le_rpow_of_nonpos hx0 hx_high.le (by linarith)
    have hexp_lb : Real.exp (-(m / Ω)) ≤ Real.exp (-(m / Ω * x ^ 2)) :=
      Real.exp_le_exp.mpr (by nlinarith [div_pos hm hΩ, show x ^ 2 ≤ 1 by nlinarith])
    have hcoeff_nn : 0 ≤ 2 * (m / Ω) ^ m / Real.Gamma m :=
      div_nonneg (mul_nonneg zero_le_two (rpow_nonneg (div_pos hm hΩ).le _))
        (Real.Gamma_pos_of_pos hm).le
    calc
      k₀ * k₁ * r ^ (2 * m - 1)
        = (2 * (m / Ω) ^ m / Real.Gamma m) * (k₁ * r ^ (2 * m - 1)) * Real.exp (-(m / Ω)) := by
            dsimp only [k₀]; ring
      _ ≤ (2 * (m / Ω) ^ m / Real.Gamma m) * x ^ (2 * m - 1) * Real.exp (-(m / Ω * x ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_lb hcoeff_nn) hexp_lb
              (Real.exp_pos _).le (by positivity)
  have hmeas_lb : ENNReal.ofReal (k₀ * k₁ / 2 * r ^ (2 * m)) ≤
      TauCeti.Probability.nakagamiMeasure m Ω (Ioo (r / 2) r) := by
    rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioo]
    have hconst : ∫⁻ _ in Ioo (r / 2) r, ENNReal.ofReal (k₀ * k₁ * r ^ (2 * m - 1)) =
        ENNReal.ofReal (k₀ * k₁ / 2 * r ^ (2 * m)) := by
      rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hr_pow : r ^ (2 * m - 1) * r = r ^ (2 * m) := by
        calc
          r ^ (2 * m - 1) * r = r ^ (2 * m - 1) * r ^ (1 : ℝ) := by rw [rpow_one]
          _ = r ^ ((2 * m - 1) + 1) := (rpow_add hr0 (2 * m - 1) 1).symm
          _ = r ^ (2 * m) := by congr 1; ring
      calc
        k₀ * k₁ * r ^ (2 * m - 1) * (r - r / 2) = k₀ * k₁ / 2 * (r ^ (2 * m - 1) * r) := by ring
        _ = k₀ * k₁ / 2 * r ^ (2 * m) := by rw [hr_pow]
    rw [← hconst]
    exact setLIntegral_mono' measurableSet_Ioo hpdf_lb
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hmeas_lb
  rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at htoReal

private lemma doubleNakagami_measureReal_lower_left {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1, C * r ^ (2 * mH) ≤ P.real {ω | H ω * G ω ≤ r} := by
  have : IsProbabilityMeasure P := isProbabilityMeasure_of_hasLaw_nakagami hmH hΩH hH
  obtain ⟨cH, hcH, hH_lb⟩ := nakagamiMeasure_Ioo_half_lower hmH hΩH
  obtain ⟨cG, hcG, hG_lb⟩ := nakagamiMeasure_Ioo_half_lower hmG hΩG
  have hcG1 : cG ≤ (TauCeti.Probability.nakagamiMeasure mG ΩG).real (Ioo (1 / 2 : ℝ) 1) := by
    simpa using hG_lb 1 ⟨zero_lt_one, le_rfl⟩
  refine ⟨cH * cG, mul_pos hcH hcG, fun r hr ↦ ?_⟩
  let A : Set Ω₀ := H ⁻¹' Ioo (r / 2) r
  let B : Set Ω₀ := G ⁻¹' Ioo (1 / 2 : ℝ) 1
  have hsub : A ∩ B ⊆ {ω | H ω * G ω ≤ r} := by
    intro ω ⟨⟨hH1, hH2⟩, ⟨hG1, hG2⟩⟩
    have hG0 : 0 < G ω := lt_trans (by norm_num) hG1
    exact (mul_le_mul hH2.le hG2.le hG0.le hr.1.le).trans_eq (mul_one r)
  have hinter : P.real (A ∩ B) = P.real A * P.real B := by
    rw [measureReal_def, hindep.meas_inter ⟨Ioo (r / 2) r, measurableSet_Ioo, rfl⟩
      ⟨Ioo (1 / 2 : ℝ) 1, measurableSet_Ioo, rfl⟩, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def]
  have hPA : P.real A = (TauCeti.Probability.nakagamiMeasure mH ΩH).real (Ioo (r / 2) r) := by
    simp only [A, measureReal_def, ← Measure.map_apply_of_aemeasurable hH.aemeasurable
      measurableSet_Ioo, hH.map_eq]
  have hPB : P.real B = (TauCeti.Probability.nakagamiMeasure mG ΩG).real (Ioo (1 / 2 : ℝ) 1) := by
    simp only [B, measureReal_def, ← Measure.map_apply_of_aemeasurable hG.aemeasurable
      measurableSet_Ioo, hG.map_eq]
  calc
    (cH * cG) * r ^ (2 * mH) = (cH * r ^ (2 * mH)) * cG := by ring
    _ ≤ P.real A * P.real B := by
        rw [hPA, hPB]
        exact mul_le_mul (hH_lb r hr) hcG1 hcG.le measureReal_nonneg
    _ = P.real (A ∩ B) := hinter.symm
    _ ≤ P.real {ω | H ω * G ω ≤ r} := measureReal_mono hsub (measure_ne_top P _)

/-- Single-link double-Nakagami lower-tail lower bound: for independent
$H \sim \mathrm{Nakagami}(m_h, \Omega_h)$ and $G \sim \mathrm{Nakagami}(m_g, \Omega_g)$,
there exists $C > 0$ such that for all $r \in (0, 1]$,
$C\,r^{2 \min(m_h, m_g)} \le \mathbb{P}(H G \le r)$. -/
theorem doubleNakagami_measureReal_lower {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) :
    ∃ C > 0, ∀ r ∈ Ioc (0 : ℝ) 1,
      C * r ^ (2 * min mH mG) ≤ P.real {ω | H ω * G ω ≤ r} := by
  rcases le_total mH mG with hle | hge
  · rw [min_eq_left hle]
    exact doubleNakagami_measureReal_lower_left hmH hmG hΩH hΩG hH hG hindep
  · rw [min_eq_right hge]
    obtain ⟨C, hC, hbound⟩ :=
      doubleNakagami_measureReal_lower_left hmG hmH hΩG hΩH hG hH hindep.symm
    exact ⟨C, hC, fun r hr ↦ by simpa only [mul_comm (G _) (H _)] using hbound r hr⟩

/-! ### Multi-Element OPS Outage and BER Tail Bounds -/

private lemma opsSNR_noDirect_aemeasurable {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (ρ : ℝ) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ}
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P) :
    AEMeasurable (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) P := by
  simp_rw [opsSNR_def, add_zero]
  have hsum_sub : ∀ t : Finset ι, t ⊆ s → AEMeasurable (fun ω ↦ ∑ n ∈ t, H n ω * G n ω) P := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp only [Finset.sum_empty]; exact aemeasurable_const
    | @insert a u ha ih =>
      intro hsub
      have has : a ∈ s := hsub (Finset.mem_insert_self a u)
      simp_rw [Finset.sum_insert ha]
      exact ((hH a has).aemeasurable.mul (hG a has).aemeasurable).add
        (ih (Finset.Subset.trans (Finset.subset_insert a u) hsub))
  exact (measurable_const_mul ρ |>.comp (measurable_id.pow_const 2)).comp_aemeasurable
    (hsum_sub s Finset.Subset.rfl)

private lemma ae_pos_links {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P) :
    ∀ᵐ ω ∂P, ∀ n ∈ s, 0 < H n ω ∧ 0 < G n ω := by
  refine (MeasureTheory.ae_ball_iff s.countable_toSet).mpr fun n hn ↦ ?_
  exact (((hH n hn).ae_iff measurableSet_Ioi.mem).mpr
      (TauCeti.Probability.ae_pos_nakagamiMeasure (mH n) (ΩH n))).and
    (((hG n hn).ae_iff measurableSet_Ioi.mem).mpr
      (TauCeti.Probability.ae_pos_nakagamiMeasure (mG n) (ΩG n)))

private lemma iIndepFun_measureReal_biInter_Iic {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {X : ι → Ω₀ → ℝ} (hX : iIndepFun X P) (s : Finset ι) (r : ℝ) :
    P.real (⋂ n ∈ s, X n ⁻¹' Iic r) = ∏ n ∈ s, P.real {ω | X n ω ≤ r} := by
  have hm : P (⋂ n ∈ s, X n ⁻¹' Iic r) = ∏ n ∈ s, P (X n ⁻¹' Iic r) :=
    hX.meas_biInter fun _ _ ↦ ⟨Iic r, measurableSet_Iic, rfl⟩
  rw [measureReal_def, hm, ENNReal.toReal_prod]
  rfl

private lemma opsOutageProb_noDirect_upper_uniform {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ d' : ℝ, opsDiversityOrder s mH mG - ε ≤ d' ∧ 0 < d' ∧
      ∀ γ_th > 0, ∀ ρ > 0,
        outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) γ_th ≤
          C * (γ_th / ρ) ^ d' := by
  have : IsProbabilityMeasure P := hindep_elem.isProbabilityMeasure
  let d : ℝ := opsDiversityOrder s mH mG
  have hd_pos : 0 < d := by
    dsimp only [d]; rw [opsDiversityOrder_def]
    exact Finset.sum_pos (fun n hn ↦ lt_min (hmH n hn) (hmG n hn)) hs
  let α : ℝ := max (1 / 2 : ℝ) (1 - ε / (2 * d))
  have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hα_lt : α < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos two_pos hd_pos)])
  let θ : ι → ℝ := fun n ↦ 2 * α * min (mH n) (mG n)
  let d' : ℝ := α * d
  have hd'_pos : 0 < d' := mul_pos hα_pos hd_pos
  have hd'_ge : d - ε ≤ d' := by
    have h1 : (1 - ε / (2 * d)) * d ≤ α * d :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hd_pos.le
    have h2 : (1 - ε / (2 * d)) * d = d - ε / 2 := by field_simp [hd_pos.ne']
    linarith
  let C : ℝ := ∏ n ∈ s, doubleNakagamiMoment (mH n) (mG n) (ΩH n) (ΩG n) (-(θ n))
  have hC_pos : 0 < C := Finset.prod_pos fun n hn ↦ by
    have hmin_pos : 0 < min (mH n) (mG n) := lt_min (hmH n hn) (hmG n hn)
    have hθ_lt : θ n < 2 * min (mH n) (mG n) := by dsimp only [θ]; nlinarith
    exact doubleNakagamiMoment_pos (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn)
      (by linarith [min_le_left (mH n) (mG n)]) (by linarith [min_le_right (mH n) (mG n)])
  refine ⟨C, hC_pos, d', hd'_ge, hd'_pos, fun γ_th hγ ρ hρ ↦ ?_⟩
  let u : ℝ := Real.sqrt (γ_th / ρ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hγ hρ)
  let X : ι → Ω₀ → ℝ := fun n ω ↦ H n ω * G n ω
  have hsub_ae :
      {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 ≤ γ_th} ≤ᵐ[P]
        ⋂ n ∈ s, X n ⁻¹' Iic u := by
    filter_upwards [ae_pos_links hH hG] with ω hω hsnr
    rw [opsSNR_def, add_zero] at hsnr
    have hsum_le : ∑ n ∈ s, X n ω ≤ u :=
      Real.le_sqrt_of_sq_le ((le_div_iff₀ hρ).mpr (by linarith))
    simp only [mem_iInter, Set.mem_preimage, Set.mem_Iic]
    intro n hn
    exact (Finset.single_le_sum (fun k hk ↦ (mul_pos (hω k hk).1 (hω k hk).2).le) hn).trans
      hsum_le
  have hreal_inter :
      P.real (⋂ n ∈ s, X n ⁻¹' Iic u) = ∏ n ∈ s, P.real {ω | X n ω ≤ u} :=
    iIndepFun_measureReal_biInter_Iic hindep_elem s u
  have hprod_le :
      ∏ n ∈ s, P.real {ω | X n ω ≤ u} ≤
        ∏ n ∈ s, (doubleNakagamiMoment (mH n) (mG n) (ΩH n) (ΩG n) (-(θ n)) * u ^ (θ n)) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun n hn ↦ ?_
    have hmin_pos : 0 < min (mH n) (mG n) := lt_min (hmH n hn) (hmG n hn)
    exact doubleNakagami_measureReal_le_upper (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn)
      (by dsimp only [θ]; positivity) (by dsimp only [θ]; nlinarith) hu_pos (hH n hn)
      (hG n hn) (hindepHG n hn)
  have hu_prod : ∏ n ∈ s, u ^ (θ n) = (γ_th / ρ) ^ d' := by
    have hr_pos : 0 < γ_th / ρ := div_pos hγ hρ
    have heach : ∀ n ∈ s, u ^ (θ n) = (γ_th / ρ) ^ (α * min (mH n) (mG n)) := fun n _ ↦ by
      dsimp only [u, θ]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hr_pos.le]; congr 1; ring
    rw [Finset.prod_congr rfl heach, ← Real.rpow_sum_of_pos hr_pos, ← Finset.mul_sum,
      ← opsDiversityOrder_def]
  rw [outageProb_def]
  calc
    P.real {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 ≤ γ_th}
      ≤ P.real (⋂ n ∈ s, X n ⁻¹' Iic u) :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)
    _ = ∏ n ∈ s, P.real {ω | X n ω ≤ u} := hreal_inter
    _ ≤ ∏ n ∈ s, (doubleNakagamiMoment (mH n) (mG n) (ΩH n) (ΩG n) (-(θ n)) * u ^ (θ n)) :=
        hprod_le
    _ = C * ∏ n ∈ s, u ^ (θ n) := Finset.prod_mul_distrib
    _ = C * (γ_th / ρ) ^ d' := by rw [hu_prod]

/-- Multi-element OPS outage probability upper bound without direct link: for any $\varepsilon > 0$
and $\gamma_{\mathrm{th}} > 0$, there exist $C > 0$ and $d' \ge d_{\mathrm{OPS}} - \varepsilon$
with $d' > 0$ such that $P_{\mathrm{out}, C}(\rho) \le C (\gamma_{\mathrm{th}} / \rho)^{d'}$
for all $\rho > 0$ (Section IV-C). -/
theorem opsOutageProb_noDirect_upper_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {γ_th ε : ℝ} (hγ : 0 < γ_th) (hε : 0 < ε) :
    ∃ C > 0, ∃ d' : ℝ, opsDiversityOrder s mH mG - ε ≤ d' ∧ 0 < d' ∧
      ∀ ρ > 0,
        outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) γ_th ≤
          C * (γ_th / ρ) ^ d' := by
  obtain ⟨C, hC, d', hd', hd'0, hbound⟩ :=
    opsOutageProb_noDirect_upper_uniform hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem hε
  exact ⟨C, hC, d', hd', hd'0, fun ρ hρ ↦ hbound γ_th hγ ρ hρ⟩

/-- High-SNR asymptotic form of `opsOutageProb_noDirect_upper_bound`: for any $\varepsilon > 0$
and $\gamma_{\mathrm{th}} > 0$, $P_{\mathrm{out}, C}(\rho) \le C \rho^{-(d_{\mathrm{OPS}} -
\varepsilon)}$ eventually as $\rho \to \infty$ (Section IV-C). -/
theorem opsOutageProb_noDirect_upper_bound_atTop {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {γ_th ε : ℝ} (hγ : 0 < γ_th) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ ρ in atTop,
      outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) γ_th ≤
        C * ρ ^ (-(opsDiversityOrder s mH mG - ε)) := by
  obtain ⟨C₀, hC₀, d', hd', _, hbound⟩ :=
    opsOutageProb_noDirect_upper_bound hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem hγ hε
  refine ⟨C₀ * γ_th ^ d', mul_pos hC₀ (rpow_pos_of_pos hγ d'), ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  have hsplit : (γ_th / ρ) ^ d' = γ_th ^ d' * ρ ^ (-d') := by
    rw [div_eq_mul_inv, mul_rpow hγ.le (inv_nonneg.mpr hρ0.le), Real.inv_rpow hρ0.le,
      Real.rpow_neg hρ0.le]
  calc
    outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) γ_th
      ≤ C₀ * (γ_th / ρ) ^ d' := hbound ρ hρ0
    _ = (C₀ * γ_th ^ d') * ρ ^ (-d') := by rw [hsplit]; ring
    _ ≤ (C₀ * γ_th ^ d') * ρ ^ (-(opsDiversityOrder s mH mG - ε)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith))
          (mul_pos hC₀ (rpow_pos_of_pos hγ d')).le

/-- Multi-element OPS outage probability lower bound without direct link: for any
$\gamma_{\mathrm{th}} > 0$, there exists $C > 0$ such that
$C \rho^{-d_{\mathrm{OPS}}} \le P_{\mathrm{out}, C}(\rho)$ eventually as $\rho \to \infty$
(Section IV-C). -/
theorem opsOutageProb_noDirect_lower_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {γ_th : ℝ} (hγ : 0 < γ_th) :
    ∃ C > 0, ∀ᶠ ρ in atTop,
      C * ρ ^ (-opsDiversityOrder s mH mG) ≤
        outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) γ_th := by
  have : IsProbabilityMeasure P := hindep_elem.isProbabilityMeasure
  have hex_c : ∀ n : ι, ∃ c > 0, n ∈ s → ∀ r ∈ Ioc (0 : ℝ) 1,
      c * r ^ (2 * min (mH n) (mG n)) ≤ P.real {ω | H n ω * G n ω ≤ r} := by
    intro n
    by_cases hn : n ∈ s
    · obtain ⟨c, hc, hbound⟩ := doubleNakagami_measureReal_lower (hmH n hn) (hmG n hn)
        (hΩH n hn) (hΩG n hn) (hH n hn) (hG n hn) (hindepHG n hn)
      exact ⟨c, hc, fun _ ↦ hbound⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hn⟩
  choose c hc_pos hc_le using hex_c
  have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let d : ℝ := opsDiversityOrder s mH mG
  let k : ℝ := Real.sqrt γ_th / (s.card : ℝ)
  have hk_pos : 0 < k := div_pos (Real.sqrt_pos.mpr hγ) hs_pos
  let C : ℝ := (∏ n ∈ s, c n) * k ^ (2 * d)
  refine ⟨C, mul_pos (Finset.prod_pos fun n _ ↦ hc_pos n) (rpow_pos_of_pos hk_pos _), ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (γ_th / (s.card : ℝ) ^ 2))] with ρ hρ_ge
  have hρ0 : 0 < ρ := zero_lt_one.trans_le (le_trans (le_max_left _ _) hρ_ge)
  have hρ_thresh : γ_th / (s.card : ℝ) ^ 2 ≤ ρ := le_trans (le_max_right _ _) hρ_ge
  let r : ℝ := Real.sqrt (γ_th / ρ) / (s.card : ℝ)
  have hr0 : 0 < r := div_pos (Real.sqrt_pos.mpr (div_pos hγ hρ0)) hs_pos
  have hr1 : r ≤ 1 := by
    rw [div_le_one hs_pos]
    exact Real.sqrt_le_iff.mpr ⟨hs_pos.le, (div_le_iff₀ hρ0).mpr (by
      have h1 : γ_th ≤ ρ * (s.card : ℝ) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hs_pos)).mp hρ_thresh
      linarith)⟩
  let X : ι → Ω₀ → ℝ := fun n ω ↦ H n ω * G n ω
  have hsub_ae :
      (⋂ n ∈ s, X n ⁻¹' Iic r) ≤ᵐ[P]
        {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 ≤ γ_th} := by
    filter_upwards [ae_pos_links hH hG] with ω hω hinter
    simp only [mem_iInter, Set.mem_preimage, Set.mem_Iic] at hinter
    rw [opsSNR_def, add_zero]
    have hsum_nn : 0 ≤ ∑ n ∈ s, X n ω :=
      Finset.sum_nonneg fun n hn ↦ (mul_pos (hω n hn).1 (hω n hn).2).le
    have hsum_le : ∑ n ∈ s, X n ω ≤ Real.sqrt (γ_th / ρ) :=
      (Finset.sum_le_sum hinter).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [r]; field_simp [hs_pos.ne'])
    have hsq : (∑ n ∈ s, X n ω) ^ 2 ≤ γ_th / ρ :=
      (sq_le_sq' (by linarith [Real.sqrt_nonneg (γ_th / ρ)]) hsum_le).trans_eq
        (Real.sq_sqrt (div_nonneg hγ.le hρ0.le))
    rw [mul_comm]
    exact (le_div_iff₀ hρ0).mp hsq
  have hprod_ge :
      ∏ n ∈ s, (c n * r ^ (2 * min (mH n) (mG n))) ≤ ∏ n ∈ s, P.real {ω | X n ω ≤ r} :=
    Finset.prod_le_prod₀ (fun n _ ↦ mul_nonneg (hc_pos n).le (rpow_nonneg hr0.le _))
      fun n hn ↦ hc_le n hn r ⟨hr0, hr1⟩
  have hr_eq : r = k * ρ ^ (-1 / 2 : ℝ) := by
    dsimp only [r, k]
    rw [Real.sqrt_div hγ.le, div_eq_mul_inv (Real.sqrt γ_th), Real.sqrt_eq_rpow ρ,
      ← Real.rpow_neg hρ0.le]
    ring_nf
  have hr_pow : r ^ (2 * d) = k ^ (2 * d) * ρ ^ (-d) := by
    rw [hr_eq, mul_rpow hk_pos.le (rpow_nonneg hρ0.le _), ← Real.rpow_mul hρ0.le]
    congr 2; ring
  have hprod_pow : ∏ n ∈ s, r ^ (2 * min (mH n) (mG n)) = r ^ (2 * d) := by
    rw [← Real.rpow_sum_of_pos hr0, ← Finset.mul_sum, ← opsDiversityOrder_def]
  rw [outageProb_def]
  calc
    C * ρ ^ (-d) = (∏ n ∈ s, c n) * (k ^ (2 * d) * ρ ^ (-d)) := by dsimp only [C]; ring
    _ = ∏ n ∈ s, (c n * r ^ (2 * min (mH n) (mG n))) := by
        rw [← hr_pow, Finset.prod_mul_distrib, hprod_pow]
    _ ≤ ∏ n ∈ s, P.real {ω | X n ω ≤ r} := hprod_ge
    _ = P.real (⋂ n ∈ s, X n ⁻¹' Iic r) :=
        (iIndepFun_measureReal_biInter_Iic hindep_elem s r).symm
    _ ≤ P.real {ω | opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 ≤ γ_th} :=
        ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae hsub_ae)

private lemma integrableOn_rpow_mul_exp_neg_mul {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    IntegrableOn (fun γ : ℝ ↦ γ ^ (s - 1) * Real.exp (-q * γ)) (Ioi 0) := by
  have hint0 : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hs)
  have hsmul : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)))
      (volume.map (fun γ : ℝ ↦ q * γ)) := by
    rw [Real.map_volume_mul_left hq.ne', abs_of_pos (inv_pos.mpr hq)]
    exact hint0.smul_measure ENNReal.ofReal_ne_top
  have h_ac : volume.map (fun γ : ℝ ↦ q * γ) ≪ volume := by
    rw [Real.map_volume_mul_left hq.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hint1 : IntegrableOn (fun γ : ℝ ↦ Real.exp (-(q * γ)) * (q * γ) ^ (s - 1)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine ((integrable_map_measure (hint0.aestronglyMeasurable.mono_ac h_ac)
      (measurable_const_mul q).aemeasurable).mp hsmul).congr (ae_of_all _ fun γ ↦ ?_)
    dsimp only [Function.comp_apply, Set.indicator, Set.mem_Ioi]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (pos_of_mul_pos_right h1 hq.le) h2
    · exact absurd (mul_pos hq h2) h1
    · rfl
  refine IntegrableOn.congr_fun (hint1.const_mul (q ^ (1 - s))) (fun γ (hγ0 : 0 < γ) ↦ ?_)
    measurableSet_Ioi
  have hq_pow : q ^ (1 - s) * q ^ (s - 1) = 1 := by rw [← rpow_add hq]; simp
  rw [mul_rpow hq.le hγ0.le]
  calc
    q ^ (1 - s) * (Real.exp (-(q * γ)) * (q ^ (s - 1) * γ ^ (s - 1)))
      = (q ^ (1 - s) * q ^ (s - 1)) * (γ ^ (s - 1) * Real.exp (-q * γ)) := by rw [neg_mul]; ring
    _ = γ ^ (s - 1) * Real.exp (-q * γ) := by rw [hq_pow, one_mul]

private lemma integrableOn_ber_cdf_integrand (μ : Measure ℝ)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun γ : ℝ ↦ γ ^ (p - 1) * Real.exp (-q * γ) * cdf μ γ) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul hp hq).mono' ?_ ?_
  · have hm1 : Measurable fun γ : ℝ ↦ γ ^ (p - 1) * Real.exp (-q * γ) :=
      (measurable_id.pow_const _).mul (measurable_const_mul (-q) |>.exp)
    exact (hm1.mul (Monotone.measurable (monotone_cdf μ))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with γ (hγ0 : 0 < γ)
    have hw : 0 ≤ γ ^ (p - 1) * Real.exp (-q * γ) :=
      mul_nonneg (rpow_nonneg hγ0.le _) (Real.exp_pos _).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_of_nonneg (cdf_nonneg μ γ)]
    exact mul_le_of_le_one_right hw (cdf_le_one μ γ)

private lemma setIntegral_Ioo_one_two_rpow_mul_exp_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    0 < ∫ γ in Ioo (1 : ℝ) 2, γ ^ (p - 1) * Real.exp (-q * γ) := by
  let m : ℝ := min (1 : ℝ) ((2 : ℝ) ^ (p - 1)) * Real.exp (-2 * q)
  have hm_pos : 0 < m :=
    mul_pos (lt_min zero_lt_one (rpow_pos_of_pos zero_lt_two _)) (Real.exp_pos _)
  have hint_const : IntegrableOn (fun _ : ℝ ↦ m) (Ioo 1 2) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_f : IntegrableOn (fun γ : ℝ ↦ γ ^ (p - 1) * Real.exp (-q * γ)) (Ioo 1 2) :=
    (integrableOn_rpow_mul_exp_neg_mul hp hq).mono_set
      (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi_iff.mpr zero_le_one))
  have hle : ∀ γ ∈ Ioo (1 : ℝ) 2, m ≤ γ ^ (p - 1) * Real.exp (-q * γ) := by
    intro γ ⟨hγ1, hγ2⟩
    have hpow : min (1 : ℝ) ((2 : ℝ) ^ (p - 1)) ≤ γ ^ (p - 1) := by
      rcases le_or_gt 0 (p - 1) with hp1 | hp1
      · exact (min_le_left _ _).trans (Real.one_le_rpow hγ1.le hp1)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hγ1) hγ2.le hp1.le)
    exact mul_le_mul hpow (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
      (rpow_nonneg (zero_lt_one.trans hγ1).le _)
  have hconst_int : ∫ _ in Ioo (1 : ℝ) 2, m = m := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo]; norm_num
  have hmono := setIntegral_mono_on hint_const hint_f measurableSet_Ioo hle
  linarith

/-- Multi-element OPS average BER upper bound without direct link: for binary modulation
parameters $p > 0, q > 0$ and any $\varepsilon > 0$, there exists $C > 0$ such that
$P_{be, C}(\rho) \le C \rho^{-(d_{\mathrm{OPS}} - \varepsilon)}$ eventually as $\rho \to \infty$
(Section IV-C). -/
theorem opsBER_noDirect_upper_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {p q ε : ℝ} (hp : 0 < p) (hq : 0 < q) (hε : 0 < ε) :
    ∃ C > 0, ∀ᶠ ρ in atTop,
      averageBERFromCDF p q
          (cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0))) ≤
        C * ρ ^ (-(opsDiversityOrder s mH mG - ε)) := by
  have : IsProbabilityMeasure P := hindep_elem.isProbabilityMeasure
  obtain ⟨C₀, hC₀, d', hd', hd'0, hbound⟩ :=
    opsOutageProb_noDirect_upper_uniform hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem hε
  let I : ℝ := ∫ γ in Ioi (0 : ℝ), γ ^ (p + d' - 1) * Real.exp (-q * γ)
  have hint_rhs0 : IntegrableOn (fun γ : ℝ ↦ γ ^ (p + d' - 1) * Real.exp (-q * γ)) (Ioi 0) :=
    integrableOn_rpow_mul_exp_neg_mul (add_pos hp hd'0) hq
  have hI_pos : 0 < I := lt_of_lt_of_le
    (setIntegral_Ioo_one_two_rpow_mul_exp_pos (add_pos hp hd'0) hq)
    (setIntegral_mono_set hint_rhs0
      (ae_restrict_of_forall_mem measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦
        mul_nonneg (rpow_nonneg hγ0.le _) (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h ↦
        (Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi_iff.mpr zero_le_one)) h))
  let pref : ℝ := q ^ p / (2 * Real.Gamma p)
  have hpref_pos : 0 < pref :=
    div_pos (rpow_pos_of_pos hq p) (mul_pos two_pos (Real.Gamma_pos_of_pos hp))
  refine ⟨pref * C₀ * I, mul_pos (mul_pos hpref_pos hC₀) hI_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ1
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ1
  let snr : Ω₀ → ℝ := fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0
  have hsnr_meas : AEMeasurable snr P := opsSNR_noDirect_aemeasurable ρ hH hG
  have hpt : ∀ γ ∈ Ioi (0 : ℝ),
      γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) γ ≤
        (C₀ * ρ ^ (-d')) * (γ ^ (p + d' - 1) * Real.exp (-q * γ)) := by
    intro γ (hγ0 : 0 < γ)
    have hcdf : cdf (P.map snr) γ ≤ C₀ * (γ / ρ) ^ d' := by
      rw [← outageProb_eq_cdf hsnr_meas γ]; exact hbound γ hγ0 ρ hρ0
    have hsplit : (γ / ρ) ^ d' = ρ ^ (-d') * γ ^ d' := by
      rw [div_eq_mul_inv, mul_rpow hγ0.le (inv_nonneg.mpr hρ0.le), Real.inv_rpow hρ0.le,
        Real.rpow_neg hρ0.le, mul_comm]
    have hpow : γ ^ (p - 1) * γ ^ d' = γ ^ (p + d' - 1) := by
      rw [← rpow_add hγ0]; congr 1; ring
    calc
      γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) γ
        ≤ γ ^ (p - 1) * Real.exp (-q * γ) * (C₀ * (γ / ρ) ^ d') :=
          mul_le_mul_of_nonneg_left hcdf (mul_nonneg (rpow_nonneg hγ0.le _) (Real.exp_pos _).le)
      _ = (C₀ * ρ ^ (-d')) * ((γ ^ (p - 1) * γ ^ d') * Real.exp (-q * γ)) := by rw [hsplit]; ring
      _ = (C₀ * ρ ^ (-d')) * (γ ^ (p + d' - 1) * Real.exp (-q * γ)) := by rw [hpow]
  have hint_mono := setIntegral_mono_on (integrableOn_ber_cdf_integrand (P.map snr) hp hq)
    (hint_rhs0.const_mul _) measurableSet_Ioi hpt
  rw [integral_const_mul] at hint_mono
  rw [averageBERFromCDF_def]
  calc
    pref * ∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) γ
      ≤ pref * (C₀ * ρ ^ (-d') * I) := mul_le_mul_of_nonneg_left hint_mono hpref_pos.le
    _ = (pref * C₀ * I) * ρ ^ (-d') := by ring
    _ ≤ (pref * C₀ * I) * ρ ^ (-(opsDiversityOrder s mH mG - ε)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hρ1 (by linarith))
          (mul_pos (mul_pos hpref_pos hC₀) hI_pos).le

/-- Multi-element OPS average BER lower bound without direct link: for binary modulation
parameters $p > 0, q > 0$, there exists $C > 0$ such that
$C \rho^{-d_{\mathrm{OPS}}} \le P_{be, C}(\rho)$ eventually as $\rho \to \infty$
(Section IV-C). -/
theorem opsBER_noDirect_lower_bound {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    ∃ C > 0, ∀ᶠ ρ in atTop,
      C * ρ ^ (-opsDiversityOrder s mH mG) ≤
        averageBERFromCDF p q
          (cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0))) := by
  have : IsProbabilityMeasure P := hindep_elem.isProbabilityMeasure
  obtain ⟨C₁, hC₁, hlow⟩ :=
    opsOutageProb_noDirect_lower_bound hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem zero_lt_one
  let I₁₂ : ℝ := ∫ γ in Ioo (1 : ℝ) 2, γ ^ (p - 1) * Real.exp (-q * γ)
  have hI₁₂_pos : 0 < I₁₂ := setIntegral_Ioo_one_two_rpow_mul_exp_pos hp hq
  let pref : ℝ := q ^ p / (2 * Real.Gamma p)
  have hpref_pos : 0 < pref :=
    div_pos (rpow_pos_of_pos hq p) (mul_pos two_pos (Real.Gamma_pos_of_pos hp))
  refine ⟨pref * I₁₂ * C₁, mul_pos (mul_pos hpref_pos hI₁₂_pos) hC₁, ?_⟩
  filter_upwards [hlow] with ρ hρ_low
  let snr : Ω₀ → ℝ := fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0
  have hsnr_meas : AEMeasurable snr P := opsSNR_noDirect_aemeasurable ρ hH hG
  have hint_Ioi := integrableOn_ber_cdf_integrand (P.map snr) hp hq
  have hsub12 : Ioo (1 : ℝ) 2 ⊆ Ioi 0 :=
    Set.Ioo_subset_Ioi_self.trans (Set.Ioi_subset_Ioi_iff.mpr zero_le_one)
  have hint_w_Ioo : IntegrableOn (fun γ : ℝ ↦ γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) 1)
      (Ioo 1 2) :=
    ((integrableOn_rpow_mul_exp_neg_mul hp hq).mono_set hsub12).mul_const _
  have h1 := setIntegral_mono_on hint_w_Ioo (hint_Ioi.mono_set hsub12) measurableSet_Ioo
    fun γ ⟨hγ1, _⟩ ↦ mul_le_mul_of_nonneg_left ((monotone_cdf (P.map snr)) hγ1.le)
      (mul_nonneg (rpow_nonneg (zero_lt_one.trans hγ1).le _) (Real.exp_pos _).le)
  rw [integral_mul_const] at h1
  have h2 := setIntegral_mono_set hint_Ioi
    (ae_restrict_of_forall_mem measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦
      mul_nonneg (mul_nonneg (rpow_nonneg hγ0.le _) (Real.exp_pos _).le) (cdf_nonneg _ _))
    (Eventually.of_forall fun _ h ↦ hsub12 h)
  have hcdf1 : C₁ * ρ ^ (-opsDiversityOrder s mH mG) ≤ cdf (P.map snr) 1 := by
    rwa [← outageProb_eq_cdf hsnr_meas 1]
  rw [averageBERFromCDF_def]
  calc
    (pref * I₁₂ * C₁) * ρ ^ (-opsDiversityOrder s mH mG)
      = pref * (I₁₂ * (C₁ * ρ ^ (-opsDiversityOrder s mH mG))) := by ring
    _ ≤ pref * (I₁₂ * cdf (P.map snr) 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcdf1 hI₁₂_pos.le) hpref_pos.le
    _ ≤ pref * ∫ γ in Ioo (1 : ℝ) 2, γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) γ :=
        mul_le_mul_of_nonneg_left h1 hpref_pos.le
    _ ≤ pref * ∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) * cdf (P.map snr) γ :=
        mul_le_mul_of_nonneg_left h2 hpref_pos.le

/-! ### Exact Diversity-Order Limits -/

private lemma tendsto_neg_log_div_log_of_bounds {f : ℝ → ℝ} {d : ℝ}
    (hlow : ∃ C > 0, ∀ᶠ ρ in atTop, C * ρ ^ (-d) ≤ f ρ)
    (hhigh : ∀ ε > 0, ∃ C > 0, ∀ᶠ ρ in atTop, f ρ ≤ C * ρ ^ (-(d - ε))) :
    Tendsto (fun ρ ↦ -Real.log (f ρ) / Real.log ρ) atTop (𝓝 d) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C₁, hC₁, hev_low⟩ := hlow
  obtain ⟨C₂, hC₂, hev_high⟩ := hhigh (ε / 2) (half_pos hε)
  have hev1 : ∀ᶠ ρ in atTop, |Real.log C₁ / Real.log ρ| < ε := by
    have hlim : Tendsto (fun ρ : ℝ ↦ Real.log C₁ / Real.log ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hlim ε hε
  have hev2 : ∀ᶠ ρ in atTop, |Real.log C₂ / Real.log ρ| < ε / 2 := by
    have hlim : Tendsto (fun ρ : ℝ ↦ Real.log C₂ / Real.log ρ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    simpa only [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_low, hev_high, hev1, hev2] with
      ρ hρ1 hlowρ hhighρ hdiv1 hdiv2
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
  have hlog_pos : 0 < Real.log ρ := Real.log_pos hρ1
  have hf_pos : 0 < f ρ := lt_of_lt_of_le (mul_pos hC₁ (rpow_pos_of_pos hρ0 _)) hlowρ
  have hlog_low : Real.log C₁ - d * Real.log ρ ≤ Real.log (f ρ) := by
    have h1 := Real.log_le_log (mul_pos hC₁ (rpow_pos_of_pos hρ0 _)) hlowρ
    rwa [Real.log_mul hC₁.ne' (rpow_pos_of_pos hρ0 _).ne', Real.log_rpow hρ0,
      neg_mul, ← sub_eq_add_neg] at h1
  have hlog_high : Real.log (f ρ) ≤ Real.log C₂ - (d - ε / 2) * Real.log ρ := by
    have h2 := Real.log_le_log hf_pos hhighρ
    rwa [Real.log_mul hC₂.ne' (rpow_pos_of_pos hρ0 _).ne', Real.log_rpow hρ0,
      neg_mul, ← sub_eq_add_neg] at h2
  have hub : -Real.log (f ρ) / Real.log ρ ≤ d - Real.log C₁ / Real.log ρ := by
    calc
      -Real.log (f ρ) / Real.log ρ
        ≤ (d * Real.log ρ - Real.log C₁) / Real.log ρ :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
      _ = d - Real.log C₁ / Real.log ρ := by field_simp [hlog_pos.ne']
  have hlb : (d - ε / 2) - Real.log C₂ / Real.log ρ ≤ -Real.log (f ρ) / Real.log ρ := by
    calc
      (d - ε / 2) - Real.log C₂ / Real.log ρ
        = ((d - ε / 2) * Real.log ρ - Real.log C₂) / Real.log ρ := by
          field_simp [hlog_pos.ne']
      _ ≤ -Real.log (f ρ) / Real.log ρ :=
          div_le_div_of_nonneg_right (by linarith) hlog_pos.le
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hdiv2).2], by linarith [(abs_lt.mp hdiv1).1]⟩

/-- Exact OPS outage diversity order without direct link: for any nonempty RIS element set `s`,
positive Nakagami parameters `mH`, `mG`, `ΩH`, `ΩG`, independent link pairs `(H n, G n)`,
mutually independent cascaded amplitudes `H n * G n`, and threshold $\gamma_{\mathrm{th}} > 0$,
$-\lim_{\rho \to \infty} \frac{\ln P_{\mathrm{out}, C}(\rho)}{\ln \rho} =
\sum_{n \in s} \min\{m_{h_n}, m_{g_n}\}$ (Section IV-C). -/
theorem opsOutage_diversityOrder_tendsto {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {γ_th : ℝ} (hγ : 0 < γ_th) :
    Tendsto
      (fun ρ ↦ -Real.log (outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω)
        (fun n ↦ G n ω) 0) γ_th) / Real.log ρ)
      atTop (𝓝 (opsDiversityOrder s mH mG)) :=
  tendsto_neg_log_div_log_of_bounds
    (opsOutageProb_noDirect_lower_bound hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem hγ)
    (fun _ hε ↦ opsOutageProb_noDirect_upper_bound_atTop hs hmH hmG hΩH hΩG hH hG hindepHG
      hindep_elem hγ hε)

/-- Exact OPS average BER diversity order without direct link: for binary modulation parameters
$p > 0, q > 0$,
$-\lim_{\rho \to \infty} \frac{\ln P_{be, C}(\rho)}{\ln \rho} =
\sum_{n \in s} \min\{m_{h_n}, m_{g_n}\}$ (Section IV-C). -/
theorem opsBER_diversityOrder_tendsto {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {s : Finset ι} (hs : s.Nonempty) {H G : ι → Ω₀ → ℝ}
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    Tendsto
      (fun ρ ↦ -Real.log (averageBERFromCDF p q
        (cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0)))) / Real.log ρ)
      atTop (𝓝 (opsDiversityOrder s mH mG)) :=
  tendsto_neg_log_div_log_of_bounds
    (opsBER_noDirect_lower_bound hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem hp hq)
    (fun _ hε ↦ opsBER_noDirect_upper_bound hs hmH hmG hΩH hΩG hH hG hindepHG hindep_elem
      hp hq hε)

/-! ### Heterogeneous Counterexample to Paper Diversity Order Formula -/

/-- Heterogeneous two-element `Measure.pi` counterexample refuting the paper's diversity order
formula $\min\left\{\sum_{n=1}^N m_{h_n}, \sum_{n=1}^N m_{g_n}\right\}$
(`RISCOMMLsubmitted.tex:234`): with $N = 2$, $(m_{h_1}, m_{g_1}) = (1, 3)$,
$(m_{h_2}, m_{g_2}) = (3, 1)$, and unit power $\Omega = 1$, the true OPS outage and BPSK
$(1/2, 1)$ average BER diversity orders both equal $\sum_{n=1}^2 \min(m_{h_n}, m_{g_n}) = 2$,
whereas `opsDiversityOrderPaper` evaluates to $\min(4, 4) = 4$. -/
theorem opsDiversityOrder_erratum_counterexample :
    let μ : Fin 2 × Bool → Measure ℝ := fun p ↦
      if p.2 then TauCeti.Probability.nakagamiMeasure (![1, 3] p.1) 1
      else TauCeti.Probability.nakagamiMeasure (![3, 1] p.1) 1
    let P : Measure (Fin 2 × Bool → ℝ) := Measure.pi μ
    let s : Finset (Fin 2) := Finset.univ
    let H : Fin 2 → (Fin 2 × Bool → ℝ) → ℝ := fun n ω ↦ ω (n, true)
    let G : Fin 2 → (Fin 2 × Bool → ℝ) → ℝ := fun n ω ↦ ω (n, false)
    IsProbabilityMeasure P ∧
      (∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (![1, 3] n) 1) P) ∧
      (∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (![3, 1] n) 1) P) ∧
      (∀ n ∈ s, IndepFun (H n) (G n) P) ∧
      iIndepFun (fun n ω ↦ H n ω * G n ω) P ∧
      opsDiversityOrder s ![1, 3] ![3, 1] = 2 ∧
      opsDiversityOrderPaper s ![1, 3] ![3, 1] = 4 ∧
      (2 : ℝ) ≠ 4 ∧
      Tendsto (fun ρ ↦ -Real.log (outageProb P
          (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) 1) / Real.log ρ)
        atTop (𝓝 2) ∧
      Tendsto (fun ρ ↦ -Real.log (averageBERFromCDF (1 / 2) 1
          (cdf (P.map (fun ω ↦ opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0)))) / Real.log ρ)
        atTop (𝓝 2) := by
  intro μ P s H G
  have hmH : ∀ n : Fin 2, 0 < (![1, 3] : Fin 2 → ℝ) n := fun n ↦ by fin_cases n <;> norm_num
  have hmG : ∀ n : Fin 2, 0 < (![3, 1] : Fin 2 → ℝ) n := fun n ↦ by fin_cases n <;> norm_num
  have : ∀ p : Fin 2 × Bool, IsProbabilityMeasure (μ p) := fun ⟨n, b⟩ ↦ by
    dsimp only [μ]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmG n) zero_lt_one
    · simp only [↓reduceIte]
      exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmH n) zero_lt_one
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (![1, 3] n) 1) P :=
    fun n _ ↦ (MeasureTheory.measurePreserving_eval μ (n, true)).hasLaw
  have hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (![3, 1] n) 1) P :=
    fun n _ ↦ (MeasureTheory.measurePreserving_eval μ (n, false)).hasLaw
  have hindep_pi : iIndepFun (fun (p : Fin 2 × Bool) (ω : Fin 2 × Bool → ℝ) ↦ ω p) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P := fun n _ ↦ hindep_pi.indepFun (by simp)
  have hindep01 : IndepFun (fun ω ↦ H 0 ω * G 0 ω) (fun ω ↦ H 1 ω * G 1 ω) P :=
    hindep_pi.indepFun_mul_mul (fun p ↦ measurable_pi_apply p)
      (0, true) (0, false) (1, true) (1, false)
      (by decide) (by decide) (by decide) (by decide)
  have hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    let X : Fin 2 → (Fin 2 × Bool → ℝ) → ℝ := fun n ω ↦ H n ω * G n ω
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]
      rw [hS, show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), X i ⁻¹' sets i) =
          X 0 ⁻¹' sets 0 ∩ X 1 ⁻¹' sets 1 by ext ω; simp, Finset.prod_pair (by decide)]
      exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hindep01)
        (sets 0) (sets 1) (hsets 0 h0) (hsets 1 h1)
    · rw [show S = {0} from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]; simp
    · rw [show S = {1} from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]; simp
    · rw [show S = ∅ from Finset.ext fun i ↦ by fin_cases i <;> simp [h0, h1]]
      simp [measure_univ]
  have hd_true : opsDiversityOrder s ![1, 3] ![3, 1] = 2 := by
    rw [opsDiversityOrder_def, Fin.sum_univ_two]; norm_num
  have hd_paper : opsDiversityOrderPaper s ![1, 3] ![3, 1] = 4 := by
    rw [opsDiversityOrderPaper_def, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hs_ne : s.Nonempty := Finset.univ_nonempty
  have hout := opsOutage_diversityOrder_tendsto hs_ne (fun n _ ↦ hmH n) (fun n _ ↦ hmG n)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) hH hG hindepHG hindep_elem zero_lt_one
  have hber := opsBER_diversityOrder_tendsto hs_ne (fun n _ ↦ hmH n) (fun n _ ↦ hmG n)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) hH hG hindepHG hindep_elem
    (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  rw [hd_true] at hout hber
  exact ⟨hP_prob, hH, hG, hindepHG, hindep_elem, hd_true, hd_paper, by norm_num, hout, hber⟩

/-! ### Necessity of $2 \le |s|$ Without Direct Link (`RISCOMMLsubmitted.tex:233, 336`) -/

/-- For a single RIS element (`s = {n₀}`) without a direct link (`|h_d| = 0`), the random phase
$\phi_{n_0}$ cancels in complex modulus, so `rpsSNR` coincides pointwise with `opsSNR`. -/
theorem rpsSNR_singleton_noDirect_eq_opsSNR {ι : Type*} (n₀ : ι) (ρ : ℝ)
    (absH absG phi : ι → ℝ) (phiD : ℝ) :
    rpsSNR {n₀} ρ absH absG phi 0 phiD = opsSNR {n₀} ρ absH absG 0 := by
  rw [rpsSNR_def, opsSNR_def]
  simp only [Finset.sum_singleton, Complex.ofReal_zero, zero_mul, add_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I (phi n₀ : ℂ),
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]

/-- Necessity witness for `hs : 2 ≤ s.card` in `rpsDiversityOrder_noDirect_eq_one`
(`RISCOMMLsubmitted.tex:233, 336`): for $N = 1$ (`s = Finset.univ : Finset (Fin 1)`) without a
direct link, independent Nakagami-$2$ amplitudes $H_0, G_0 \sim \mathrm{Nakagami}(2, 1)$ and
uniform phase $\phi_0 \sim \mathrm{Unif}(0, 2\pi)$ on `Measure.pi`, `rpsSNR` coincides pointwise
with `opsSNR`, and both the RPS outage probability and BPSK $(1/2, 1)$ average BER diversity
orders equal $\min(2, 2) = 2 \ne 1$. -/
theorem rpsDiversityOrder_singleton_noDirect_ne_one :
    let μ : Fin 3 → Measure ℝ := fun i ↦
      if i = 2 then TauCeti.Probability.uniformMeasure 0 (2 * π)
      else TauCeti.Probability.nakagamiMeasure 2 1
    let P : Measure (Fin 3 → ℝ) := Measure.pi μ
    let s : Finset (Fin 1) := Finset.univ
    let H : Fin 1 → (Fin 3 → ℝ) → ℝ := fun _ ω ↦ ω 0
    let G : Fin 1 → (Fin 3 → ℝ) → ℝ := fun _ ω ↦ ω 1
    let phi : Fin 1 → (Fin 3 → ℝ) → ℝ := fun _ ω ↦ ω 2
    let phiD : (Fin 3 → ℝ) → ℝ := fun _ ↦ 0
    IsProbabilityMeasure P ∧
      HasLaw (H 0) (TauCeti.Probability.nakagamiMeasure 2 1) P ∧
      HasLaw (G 0) (TauCeti.Probability.nakagamiMeasure 2 1) P ∧
      HasLaw (phi 0) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P ∧
      IndepFun (H 0) (G 0) P ∧
      IndepFun (fun ω ↦ H 0 ω * G 0 ω) (phi 0) P ∧
      (∀ ρ : ℝ, ∀ ω : Fin 3 → ℝ,
        rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω) =
          opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) ∧
      (2 : ℝ) ≠ 1 ∧
      Tendsto (fun ρ ↦ -Real.log (outageProb P (fun ω ↦
          rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω)) 1) /
        Real.log ρ) atTop (𝓝 2) ∧
      Tendsto (fun ρ ↦ -Real.log (averageBERFromCDF (1 / 2) 1 (cdf (P.map (fun ω ↦
          rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω))))) /
        Real.log ρ) atTop (𝓝 2) := by
  intro μ P s H G phi phiD
  have : ∀ i : Fin 3, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]
    split_ifs
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
    · exact TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (by norm_num) zero_lt_one
  have hP_prob : IsProbabilityMeasure P := inferInstance
  have hH0 : HasLaw (H 0) (TauCeti.Probability.nakagamiMeasure 2 1) P :=
    (MeasureTheory.measurePreserving_eval μ 0).hasLaw
  have hG0 : HasLaw (G 0) (TauCeti.Probability.nakagamiMeasure 2 1) P :=
    (MeasureTheory.measurePreserving_eval μ 1).hasLaw
  have hphi0 : HasLaw (phi 0) (TauCeti.Probability.uniformMeasure 0 (2 * π)) P :=
    (MeasureTheory.measurePreserving_eval μ 2).hasLaw
  have hindep_pi : iIndepFun (fun (i : Fin 3) (ω : Fin 3 → ℝ) ↦ ω i) P :=
    ProbabilityTheory.iIndepFun_pi (fun _ ↦ aemeasurable_id)
  have hindepHG0 : IndepFun (H 0) (G 0) P := hindep_pi.indepFun (by decide)
  have hindepHGphi0 : IndepFun (fun ω ↦ H 0 ω * G 0 ω) (phi 0) P :=
    hindep_pi.indepFun_mul_left (fun i ↦ measurable_pi_apply i) 0 1 2 (by decide) (by decide)
  have hs_eq : s = {0} := Finset.univ_unique
  have h_pt : ∀ ρ : ℝ, ∀ ω : Fin 3 → ℝ,
      rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω) =
        opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0 := fun ρ ω ↦ by
    rw [hs_eq]
    exact rpsSNR_singleton_noDirect_eq_opsSNR 0 ρ _ _ _ _
  have hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let X : Fin 1 → (Fin 3 → ℝ) → ℝ := fun n ω ↦ H n ω * G n ω
    by_cases h0 : (0 : Fin 1) ∈ S
    · have hS : S = {0} := Finset.ext fun i ↦ by fin_cases i; simp [h0]
      rw [hS]; simp
    · have hS : S = ∅ := Finset.ext fun i ↦ by fin_cases i; simp [h0]
      rw [hS]; simp [measure_univ]
  have hs_ne : s.Nonempty := Finset.univ_nonempty
  have hH_all : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure 2 1) P :=
    fun n _ ↦ by fin_cases n; exact hH0
  have hG_all : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure 2 1) P :=
    fun n _ ↦ by fin_cases n; exact hG0
  have hindepHG_all : ∀ n ∈ s, IndepFun (H n) (G n) P :=
    fun n _ ↦ by fin_cases n; exact hindepHG0
  have hd_val : opsDiversityOrder s (fun _ ↦ 2) (fun _ ↦ 2) = 2 := by
    rw [opsDiversityOrder_def, hs_eq, Finset.sum_singleton]; norm_num
  have hout := opsOutage_diversityOrder_tendsto hs_ne
    (fun _ _ ↦ by norm_num : ∀ n ∈ s, (0 : ℝ) < 2)
    (fun _ _ ↦ by norm_num : ∀ n ∈ s, (0 : ℝ) < 2)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    hH_all hG_all hindepHG_all hindep_elem zero_lt_one
  have hber := opsBER_diversityOrder_tendsto hs_ne
    (fun _ _ ↦ by norm_num : ∀ n ∈ s, (0 : ℝ) < 2)
    (fun _ _ ↦ by norm_num : ∀ n ∈ s, (0 : ℝ) < 2)
    (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one)
    hH_all hG_all hindepHG_all hindep_elem (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  rw [hd_val] at hout hber
  have hout_rps : Tendsto (fun ρ ↦ -Real.log (outageProb P (fun ω ↦
      rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω)) 1) /
      Real.log ρ) atTop (𝓝 2) := by
    refine hout.congr fun ρ ↦ ?_
    simp_rw [h_pt ρ]
  have hber_rps : Tendsto (fun ρ ↦ -Real.log (averageBERFromCDF (1 / 2) 1 (cdf (P.map (fun ω ↦
      rpsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) (fun n ↦ phi n ω) 0 (phiD ω))))) /
      Real.log ρ) atTop (𝓝 2) := by
    refine hber.congr fun ρ ↦ ?_
    simp_rw [h_pt ρ]
  exact ⟨hP_prob, hH0, hG0, hphi0, hindepHG0, hindepHGphi0, h_pt, by norm_num, hout_rps, hber_rps⟩

end

end Papers.arxiv_2309_11893
