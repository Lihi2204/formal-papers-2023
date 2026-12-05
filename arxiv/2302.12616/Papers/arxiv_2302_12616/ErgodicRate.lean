module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yashvanth, Chandra R. Murthy, "Does an
   IRS Degrade Out-of-Band Performance?", arXiv:2302.12616 (v1),
   https://arxiv.org/abs/2302.12616, DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12616.RayleighMoments

/-!
# Ergodic Spectral Efficiency Characterization and SNR Scaling Laws

This module formalizes the ergodic spectral efficiency characterization in Section III
(`\label{sec:OOB_perf_analysis}`, Theorem `\label{thm:rate_characterization}`, Equations (8)–(9),
and the $N^2$ vs. $N$ SNR scaling laws on lines 150–154) and its complete proof in Appendix A
(`\label{sec:app-1}`, Equations (15)–(19)) of L. Yashvanth and C. R. Murthy, *"Does an IRS Degrade
Out-of-Band Performance?"* (`arXiv:2302.12616v1`).

1. **Coherent In-Band Channel Power Gain (`\label{eq:op_X_mean_expand}`,
   `\label{eq:expectation_iid_airtel}`)**: algebraic expansion `coherentChannelGain_expand`,
   closed-form expectation `expectedInBandGain`, and
   `integral_coherentChannelGain_eq_expectedInBandGain`.
2. **Unconfigured Out-of-Band Channel Power Gain (`\label{eq:expectation_iid_jio}`)**: closed-form
   expectation `expectedOutOfBandGain` ($N\beta_{r,q} + \beta_{d,q}$) and
   `integral_unconfiguredChannelGain_eq_expectedOutOfBandGain`.
3. **Jensen Upper Bounds, Round-Robin Sum-SE Characterization, and $N^2$ vs. $N$ Scaling
   (`\label{eq:airtel_jensen}`, `\label{eq:jio_jensen}`, `\label{thm:rate_characterization}`,
   `\label{eq:rate_airtel_rr}`, `\label{eq:rate_jio_rr}`)**: Jensen's inequality for
   `spectralEfficiency`, single-user and round-robin sum-SE upper bounds (including the end-to-end
   cascaded-channel theorem `rate_characterization_with_optimalPhaseConfig`), and quadratic ($N^2$)
   in-band vs. linear ($N$) out-of-band asymptotic SNR scaling.

## Main declarations

- `Papers.«arxiv-2302.12616».coherentChannelGain_expand`,
  `Papers.«arxiv-2302.12616».expectedInBandGain`,
  `Papers.«arxiv-2302.12616».integral_coherentChannelGain_eq_expectedInBandGain`
- `Papers.«arxiv-2302.12616».expectedOutOfBandGain`,
  `Papers.«arxiv-2302.12616».integral_unconfiguredChannelGain_eq_expectedOutOfBandGain`
- `Papers.«arxiv-2302.12616».integral_spectralEfficiency_le_spectralEfficiency_integral`,
  `Papers.«arxiv-2302.12616».jensenSumSEInBand`,
  `Papers.«arxiv-2302.12616».jensenSumSEOutOfBand`,
  `Papers.«arxiv-2302.12616».ergodicSumSEInBand_le_jensenSumSEInBand`,
  `Papers.«arxiv-2302.12616».ergodicSumSEOutOfBand_le_jensenSumSEOutOfBand`,
  `Papers.«arxiv-2302.12616».rate_characterization`,
  `Papers.«arxiv-2302.12616».rate_characterization_with_optimalPhaseConfig`
- `Papers.«arxiv-2302.12616».tendsto_expectedInBandGain_div_sq`,
  `Papers.«arxiv-2302.12616».tendsto_expectedOutOfBandGain_div`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v1`):
  - Appendix A (`\label{sec:app-1}`), Equations `\label{eq:op_X_mean_expand}`,
    `\label{eq:expectation_iid_airtel}`, `\label{eq:expectation_iid_jio}`:
    `coherentChannelGain_expand`, `expectedInBandGain`,
    `integral_coherentChannelGain_eq_expectedInBandGain`, `expectedOutOfBandGain`,
    `integral_unconfiguredChannelGain_eq_expectedOutOfBandGain`.
  - Section III (`\label{sec:OOB_perf_analysis}`), Theorem `\label{thm:rate_characterization}`,
    Equations `\label{eq:rate_airtel_rr}`, `\label{eq:rate_jio_rr}`, and Appendix A Equations
    `\label{eq:airtel_jensen}`, `\label{eq:jio_jensen}`: `jensenSumSEInBand`,
    `jensenSumSEOutOfBand`, `ergodicSEInBand_le_jensen`, `ergodicSEOutOfBand_le_jensen`,
    `ergodicSumSEInBand_le_jensenSumSEInBand`, `ergodicSumSEOutOfBand_le_jensenSumSEOutOfBand`,
    `rate_characterization`, `rate_characterization_with_optimalPhaseConfig`,
    `tendsto_expectedInBandGain_div_sq`, `tendsto_expectedOutOfBandGain_div`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2302_12616

/-! ### 1. Expansion and Expectation of Coherent In-Band Channel Power Gain -/

section InBandExpectation

variable {N : ℕ}

private noncomputable abbrev channelVecPairLaw (N : ℕ) (β_f β_g : ℝ) :
    Measure ((Fin N → ℂ) × (Fin N → ℂ)) :=
  (complexGaussianVecLaw N β_f).prod (complexGaussianVecLaw N β_g)

private noncomputable abbrev channelTripleLaw (N : ℕ) (β_d β_f β_g : ℝ) :
    Measure (ℂ × ((Fin N → ℂ) × (Fin N → ℂ))) :=
  (complexGaussianLaw β_d).prod (channelVecPairLaw N β_f β_g)

/-- **Algebraic Expansion of the Coherent In-Band Channel Power Gain**:
$$\left|\sum_{n=1}^N |f_n^X g_{k,n}| + |h_{d,k}|\right|^2 = |h_{d,k}|^2 +
\sum_{n=1}^N |f_n^X|^2 |g_{k,n}|^2 + \sum_{n=1}^N \sum_{m \neq n} |f_n^X||g_{k,n}||f_m^X||g_{k,m}| +
2\sum_{n=1}^N |f_n^X||g_{k,n}||h_{d,k}|.$$ -/
theorem coherentChannelGain_expand (h_d : ℂ) (f g : Fin N → ℂ) :
    coherentChannelGain h_d f g =
      ‖h_d‖ ^ 2 + (∑ n : Fin N, ‖f n‖ ^ 2 * ‖g n‖ ^ 2) +
        (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, ‖f n‖ * ‖g n‖ * ‖f m‖ * ‖g m‖) +
        2 * ∑ n : Fin N, ‖f n‖ * ‖g n‖ * ‖h_d‖ := by
  rw [coherentChannelGain_def]
  simp_rw [norm_mul]
  have hsq : (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 =
      (∑ n : Fin N, ‖f n‖ ^ 2 * ‖g n‖ ^ 2) +
        ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, ‖f n‖ * ‖g n‖ * ‖f m‖ * ‖g m‖ := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
  have hcross : 2 * ((∑ n : Fin N, ‖f n‖ * ‖g n‖) * ‖h_d‖) =
      2 * ∑ n : Fin N, ‖f n‖ * ‖g n‖ * ‖h_d‖ := by
    rw [Finset.sum_mul]
  calc
    ((∑ n : Fin N, ‖f n‖ * ‖g n‖) + ‖h_d‖) ^ 2 =
        ‖h_d‖ ^ 2 + (∑ n : Fin N, ‖f n‖ * ‖g n‖) ^ 2 +
          2 * ((∑ n : Fin N, ‖f n‖ * ‖g n‖) * ‖h_d‖) := by ring
    _ = ‖h_d‖ ^ 2 + (∑ n : Fin N, ‖f n‖ ^ 2 * ‖g n‖ ^ 2) +
          (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, ‖f n‖ * ‖g n‖ * ‖f m‖ * ‖g m‖) +
          2 * ∑ n : Fin N, ‖f n‖ * ‖g n‖ * ‖h_d‖ := by
      rw [hsq, hcross]
      ring

/-- Closed-form expected in-band channel power gain for an $N$-element IRS optimized for UE-$k$
with direct pathloss $\beta_d = \beta_{d,k}$ and cascaded reflected pathloss
$\beta_r = \beta_{\mathbf{f}^X}\beta_{\mathbf{g},k}$:
$$N^2\left(\frac{\pi^2}{16}\beta_r\right) + N\left(\beta_r - \frac{\pi^2}{16}\beta_r +
\frac{\pi^{3/2}}{4}\sqrt{\beta_d\beta_r}\right) + \beta_d.$$ -/
noncomputable def expectedInBandGain (N : ℕ) (β_d β_r : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * (Real.pi ^ 2 / 16 * β_r) +
    (N : ℝ) * (β_r - Real.pi ^ 2 / 16 * β_r +
      Real.pi ^ (3 / 2 : ℝ) / 4 * Real.sqrt (β_d * β_r)) +
    β_d

theorem expectedInBandGain_def (N : ℕ) (β_d β_r : ℝ) :
    expectedInBandGain N β_d β_r =
      (N : ℝ) ^ 2 * (Real.pi ^ 2 / 16 * β_r) +
        (N : ℝ) * (β_r - Real.pi ^ 2 / 16 * β_r +
          Real.pi ^ (3 / 2 : ℝ) / 4 * Real.sqrt (β_d * β_r)) +
        β_d := by rfl

@[simp, grind =]
theorem expectedInBandGain_zero (β_d β_r : ℝ) :
    expectedInBandGain 0 β_d β_r = β_d := by
  simp [expectedInBandGain_def]

/-- Decomposition of `expectedInBandGain` into its four nonnegative expectation summands
corresponding directly to the four terms of `coherentChannelGain_expand`. -/
theorem expectedInBandGain_eq_four_terms (N : ℕ) (β_d β_r : ℝ) :
    expectedInBandGain N β_d β_r =
      β_d + (N : ℝ) * β_r +
        ((N * (N - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) +
        2 * ((N : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) := by
  have hN : ((N * (N - 1) : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
    rcases N with _ | m <;> simp
  rw [expectedInBandGain_def, hN]
  ring

theorem expectedInBandGain_nonneg (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_r : 0 ≤ β_r) :
    0 ≤ expectedInBandGain N β_d β_r := by
  rw [expectedInBandGain_eq_four_terms]
  positivity

theorem expectedInBandGain_pos_of_direct_pos (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    0 < expectedInBandGain N β_d β_r := by
  rw [expectedInBandGain_eq_four_terms]
  have hrest : 0 ≤ (N : ℝ) * β_r +
      ((N * (N - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) +
      2 * ((N : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) := by
    positivity
  linarith

theorem expectedInBandGain_pos_of_reflected_pos {N : ℕ} (hN : 0 < N) {β_d β_r : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_r : 0 < β_r) :
    0 < expectedInBandGain N β_d β_r := by
  rw [expectedInBandGain_eq_four_terms]
  have h1 : 0 < (N : ℝ) * β_r := mul_pos (Nat.cast_pos.2 hN) hβ_r
  have h2 : 0 ≤ ((N * (N - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) +
      2 * ((N : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) := by
    positivity
  linarith

private lemma two_mul_integral_norm_triple {β_d β_f : ℝ} (β_g : ℝ)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) :
    2 * (Real.sqrt (Real.pi / 4 * β_d) *
      (Real.sqrt (Real.pi / 4 * β_f) * Real.sqrt (Real.pi / 4 * β_g))) =
      Real.pi ^ (3 / 2 : ℝ) / 4 * Real.sqrt (β_d * (β_f * β_g)) := by
  have hpi4 : Real.sqrt (Real.pi / 4) = Real.sqrt Real.pi / 2 := by
    rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsd : Real.sqrt (Real.pi / 4 * β_d) = Real.sqrt Real.pi / 2 * Real.sqrt β_d := by
    rw [Real.sqrt_mul (by positivity), hpi4]
  have hsf : Real.sqrt (Real.pi / 4 * β_f) = Real.sqrt Real.pi / 2 * Real.sqrt β_f := by
    rw [Real.sqrt_mul (by positivity), hpi4]
  have hsg : Real.sqrt (Real.pi / 4 * β_g) = Real.sqrt Real.pi / 2 * Real.sqrt β_g := by
    rw [Real.sqrt_mul (by positivity), hpi4]
  have hpi32 : Real.pi ^ (3 / 2 : ℝ) =
      Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hsd, hsf, hsg, hpi32]
  have hmul : Real.sqrt β_d * (Real.sqrt β_f * Real.sqrt β_g) =
      Real.sqrt (β_d * (β_f * β_g)) := by
    rw [← Real.sqrt_mul hβ_f, ← Real.sqrt_mul hβ_d]
  calc
    2 * (Real.sqrt Real.pi / 2 * Real.sqrt β_d *
        (Real.sqrt Real.pi / 2 * Real.sqrt β_f *
          (Real.sqrt Real.pi / 2 * Real.sqrt β_g)))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 *
          (Real.sqrt β_d * (Real.sqrt β_f * Real.sqrt β_g)) := by ring
    _ = Real.sqrt Real.pi * Real.sqrt Real.pi * Real.sqrt Real.pi / 4 *
          Real.sqrt (β_d * (β_f * β_g)) := by rw [hmul]

private lemma integrable_coherent_term2 (N : ℕ) (β_f β_g : ℝ) (n : Fin N) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖p.1 n‖ ^ 2 * ‖p.2 n‖ ^ 2)
      (channelVecPairLaw N β_f β_g) :=
  (integrable_norm_sq_eval_complexGaussianVecLaw N β_f n).mul_prod
    (integrable_norm_sq_eval_complexGaussianVecLaw N β_g n)

private lemma integrable_coherent_term3 (N : ℕ) (β_f β_g : ℝ) (n m : Fin N) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖)
      (channelVecPairLaw N β_f β_g) := by
  have hrew : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖) =
      fun p ↦ (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) := by
    funext p; ring
  rw [hrew]
  exact (integrable_norm_mul_norm_eval_complexGaussianVecLaw N β_f n m).mul_prod
    (integrable_norm_mul_norm_eval_complexGaussianVecLaw N β_g n m)

private lemma integrable_coherent_term4 (N : ℕ) (β_d β_f β_g : ℝ) (n : Fin N) :
    Integrable (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖)
      (channelTripleLaw N β_d β_f β_g) := by
  have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖) =
      fun q ↦ ‖q.1‖ * (‖q.2.1 n‖ * ‖q.2.2 n‖) := by
    funext q; ring
  rw [hrew]
  exact (integrable_norm_complexGaussianLaw β_d).mul_prod
    ((integrable_norm_eval_complexGaussianVecLaw N β_f n).mul_prod
      (integrable_norm_eval_complexGaussianVecLaw N β_g n))

private lemma integrable_coherentChannelGain_prod (N : ℕ) (β_d β_f β_g : ℝ) :
    Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        coherentChannelGain q.1 q.2.1 q.2.2)
      (channelTripleLaw N β_d β_f β_g) := by
  simp_rw [coherentChannelGain_expand]
  have h1 := (integrable_norm_sq_complexGaussianLaw β_d).comp_fst (channelVecPairLaw N β_f β_g)
  have h2 := (integrable_finsetSum Finset.univ fun n _ ↦
    integrable_coherent_term2 N β_f β_g n).comp_snd (complexGaussianLaw β_d)
  have h3 := (integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum (Finset.univ.erase n) fun m _ ↦
      integrable_coherent_term3 N β_f β_g n m).comp_snd (complexGaussianLaw β_d)
  have h4 := (integrable_finsetSum Finset.univ fun n _ ↦
    integrable_coherent_term4 N β_d β_f β_g n).const_mul 2
  exact ((h1.add h2).add h3).add h4

private lemma integral_coherentChannelGain_prod (N : ℕ) {β_d β_f β_g : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ q, coherentChannelGain q.1 q.2.1 q.2.2 ∂channelTripleLaw N β_d β_f β_g) =
      expectedInBandGain N β_d (β_f * β_g) := by
  have h1_int : Integrable (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦ ‖q.1‖ ^ 2)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_norm_sq_complexGaussianLaw β_d).comp_fst _
  have h2_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        ∑ n : Fin N, ‖q.2.1 n‖ ^ 2 * ‖q.2.2 n‖ ^ 2)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_coherent_term2 N β_f β_g n).comp_snd _
  have h3_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.2.1 m‖ * ‖q.2.2 m‖)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum (Finset.univ.erase n) fun m _ ↦
        integrable_coherent_term3 N β_f β_g n m).comp_snd _
  have h4_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        2 * ∑ n : Fin N, ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_coherent_term4 N β_d β_f β_g n).const_mul 2
  have h12_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        ‖q.1‖ ^ 2 + ∑ n : Fin N, ‖q.2.1 n‖ ^ 2 * ‖q.2.2 n‖ ^ 2)
      (channelTripleLaw N β_d β_f β_g) := h1_int.add h2_int
  have h123_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        ‖q.1‖ ^ 2 + (∑ n : Fin N, ‖q.2.1 n‖ ^ 2 * ‖q.2.2 n‖ ^ 2) +
          ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
            ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.2.1 m‖ * ‖q.2.2 m‖)
      (channelTripleLaw N β_d β_f β_g) := h12_int.add h3_int
  have h1_val : (∫ q, ‖q.1‖ ^ 2 ∂channelTripleLaw N β_d β_f β_g) = β_d := by
    rw [integral_fun_fst (fun z : ℂ ↦ ‖z‖ ^ 2), probReal_univ, one_smul,
      integral_norm_sq_complexGaussianLaw hβ_d]
  have h2_val :
      (∫ q, (∑ n : Fin N, ‖q.2.1 n‖ ^ 2 * ‖q.2.2 n‖ ^ 2)
        ∂channelTripleLaw N β_d β_f β_g) = (N : ℝ) * (β_f * β_g) := by
    rw [integral_fun_snd
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ∑ n : Fin N, ‖p.1 n‖ ^ 2 * ‖p.2 n‖ ^ 2),
      probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun n _ ↦ integrable_coherent_term2 N β_f β_g n]
    have hterm (n : Fin N) :
        (∫ p, ‖p.1 n‖ ^ 2 * ‖p.2 n‖ ^ 2 ∂channelVecPairLaw N β_f β_g) = β_f * β_g := by
      rw [integral_prod_mul (fun u : Fin N → ℂ ↦ ‖u n‖ ^ 2) (fun v : Fin N → ℂ ↦ ‖v n‖ ^ 2),
        integral_norm_sq_eval_complexGaussianVecLaw N hβ_f n,
        integral_norm_sq_eval_complexGaussianVecLaw N hβ_g n]
    simp_rw [hterm]
    simp
  have h3_val :
      (∫ q, (∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.2.1 m‖ * ‖q.2.2 m‖)
        ∂channelTripleLaw N β_d β_f β_g) =
        ((N * (N - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * (β_f * β_g)) := by
    rw [integral_fun_snd
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖),
      probReal_univ, one_smul,
      integral_finsetSum Finset.univ fun n _ ↦
        integrable_finsetSum (Finset.univ.erase n) fun m _ ↦
          integrable_coherent_term3 N β_f β_g n m]
    have hinner (n : Fin N) :
        (∫ p, (∑ m ∈ Finset.univ.erase n,
            ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖)
          ∂channelVecPairLaw N β_f β_g) =
          ((N - 1 : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * (β_f * β_g)) := by
      rw [integral_finsetSum (Finset.univ.erase n) fun m _ ↦
        integrable_coherent_term3 N β_f β_g n m]
      have hterm : ∀ m ∈ Finset.univ.erase n,
          (∫ p, ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖ ∂channelVecPairLaw N β_f β_g) =
            Real.pi ^ 2 / 16 * (β_f * β_g) := by
        intro m hm
        have hnm : n ≠ m := (Finset.ne_of_mem_erase hm).symm
        have hrew : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
            ‖p.1 n‖ * ‖p.2 n‖ * ‖p.1 m‖ * ‖p.2 m‖) =
            fun p ↦ (‖p.1 n‖ * ‖p.1 m‖) * (‖p.2 n‖ * ‖p.2 m‖) := by
          funext p; ring
        rw [hrew,
          integral_prod_mul (fun u : Fin N → ℂ ↦ ‖u n‖ * ‖u m‖)
            (fun v : Fin N → ℂ ↦ ‖v n‖ * ‖v m‖),
          integral_norm_mul_norm_eval_complexGaussianVecLaw N hβ_f hnm,
          integral_norm_mul_norm_eval_complexGaussianVecLaw N hβ_g hnm]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      mul_assoc]
  have h4_val :
      (∫ q, (2 * ∑ n : Fin N, ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖)
        ∂channelTripleLaw N β_d β_f β_g) =
        (N : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 4 * Real.sqrt (β_d * (β_f * β_g))) := by
    rw [integral_const_mul,
      integral_finsetSum Finset.univ fun n _ ↦ integrable_coherent_term4 N β_d β_f β_g n]
    have hterm (n : Fin N) :
        (∫ q, ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖ ∂channelTripleLaw N β_d β_f β_g) =
          Real.sqrt (Real.pi / 4 * β_d) *
            (Real.sqrt (Real.pi / 4 * β_f) * Real.sqrt (Real.pi / 4 * β_g)) := by
      have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          ‖q.2.1 n‖ * ‖q.2.2 n‖ * ‖q.1‖) =
          fun q ↦ ‖q.1‖ * (‖q.2.1 n‖ * ‖q.2.2 n‖) := by
        funext q; ring
      rw [hrew,
        integral_prod_mul (fun z : ℂ ↦ ‖z‖)
          (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖p.1 n‖ * ‖p.2 n‖),
        integral_prod_mul (fun u : Fin N → ℂ ↦ ‖u n‖) (fun v : Fin N → ℂ ↦ ‖v n‖),
        integral_norm_complexGaussianLaw hβ_d,
        integral_norm_eval_complexGaussianVecLaw N hβ_f n,
        integral_norm_eval_complexGaussianVecLaw N hβ_g n]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_left_comm (2 : ℝ) (N : ℝ),
      two_mul_integral_norm_triple β_g hβ_d hβ_f]
  simp_rw [coherentChannelGain_expand]
  rw [integral_add h123_int h4_int,
    integral_add h12_int h3_int,
    integral_add h1_int h2_int,
    h1_val, h2_val, h3_val, h4_val, expectedInBandGain_eq_four_terms]
  ring

/-- Integrability of `coherentChannelGain (h_d ω) (f ω) (g ω)` under independent Rayleigh fading
channels. -/
theorem integrable_coherentChannelGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P) :
    Integrable (fun ω ↦ coherentChannelGain (h_d ω) (f ω) (g ω)) P := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  have hjoint := hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  exact hjoint.integrable_comp (integrable_coherentChannelGain_prod N β_d β_f β_g)

/-- **Expected Coherent In-Band Channel Power Gain**:
under independent Rayleigh fading $h_{d,k} \sim \mathcal{CN}(0, \beta_d)$,
$\mathbf{f}^X \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$, and
$\mathbf{g}_k \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$,
$$\mathbb{E}\left[\left|\sum_{n=1}^N |f_n^X g_{k,n}| + |h_{d,k}|\right|^2\right] =
\mathrm{expectedInBandGain}(N, \beta_d, \beta_f \beta_g).$$ -/
theorem integral_coherentChannelGain_eq_expectedInBandGain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ ω, coherentChannelGain (h_d ω) (f ω) (g ω) ∂P) =
      expectedInBandGain N β_d (β_f * β_g) := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  have hjoint := hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  have hmeas : Measurable (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      coherentChannelGain q.1 q.2.1 q.2.2) := by
    simp only [coherentChannelGain_def]
    fun_prop
  change (∫ ω, (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      coherentChannelGain q.1 q.2.1 q.2.2) (h_d ω, (f ω, g ω)) ∂P) = _
  rw [← integral_map hjoint.aemeasurable hmeas.aestronglyMeasurable, hjoint.map_eq,
    integral_coherentChannelGain_prod N hβ_d hβ_f hβ_g]

end InBandExpectation

/-! ### 2. Expectation of Unconfigured Out-of-Band Channel Power Gain -/

section OutOfBandExpectation

variable {N : ℕ}

/-- Closed-form expected out-of-band channel power gain $N\beta_r + \beta_d$ for an $N$-element
unaligned IRS at OOB UE-$q$ with direct pathloss $\beta_d = \beta_{d,q}$ and cascaded reflected
pathloss $\beta_r = \beta_{\mathbf{f}^Y}\beta_{\mathbf{g},q}$. -/
noncomputable def expectedOutOfBandGain (N : ℕ) (β_d β_r : ℝ) : ℝ :=
  (N : ℝ) * β_r + β_d

theorem expectedOutOfBandGain_def (N : ℕ) (β_d β_r : ℝ) :
    expectedOutOfBandGain N β_d β_r = (N : ℝ) * β_r + β_d := by rfl

@[simp, grind =]
theorem expectedOutOfBandGain_zero (β_d β_r : ℝ) :
    expectedOutOfBandGain 0 β_d β_r = β_d := by
  simp [expectedOutOfBandGain_def]

theorem expectedOutOfBandGain_nonneg (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_r : 0 ≤ β_r) :
    0 ≤ expectedOutOfBandGain N β_d β_r := by
  rw [expectedOutOfBandGain_def]
  positivity

theorem expectedOutOfBandGain_pos_of_direct_pos (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    0 < expectedOutOfBandGain N β_d β_r := by
  rw [expectedOutOfBandGain_def]
  have h1 : 0 ≤ (N : ℝ) * β_r := by positivity
  linarith

theorem expectedOutOfBandGain_pos_of_reflected_pos {N : ℕ} (hN : 0 < N) {β_d β_r : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_r : 0 < β_r) :
    0 < expectedOutOfBandGain N β_d β_r := by
  rw [expectedOutOfBandGain_def]
  have h1 : 0 < (N : ℝ) * β_r := mul_pos (Nat.cast_pos.2 hN) hβ_r
  linarith

/-- Algebraic expansion of `unconfiguredChannelGain h_d f g` into the reflected sum squared norm,
direct squared norm, and real/imaginary cross-terms. -/
theorem unconfiguredChannelGain_expand (h_d : ℂ) (f g : Fin N → ℂ) :
    unconfiguredChannelGain h_d f g =
      (∑ n : Fin N, ∑ m : Fin N,
          ((f n * star (f m)) * (g n * star (g m))).re) +
        ‖h_d‖ ^ 2 +
        2 * ((∑ n : Fin N, f n * g n).re * h_d.re +
          (∑ n : Fin N, f n * g n).im * h_d.im) := by
  rw [unconfiguredChannelGain_def]
  have hadd (a b : ℂ) :
      ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a.re * b.re + a.im * b.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im]
    ring
  have hsum : ‖∑ n : Fin N, f n * g n‖ ^ 2 =
      ∑ n : Fin N, ∑ m : Fin N, ((f n * star (f m)) * (g n * star (g m))).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [hadd, hsum]

private lemma integrable_mul_conj_eval_complexGaussianVecLaw (N : ℕ) (β : ℝ) (n m : Fin N) :
    Integrable (fun u : Fin N → ℂ ↦ u n * star (u m)) (complexGaussianVecLaw N β) := by
  rw [complexGaussianVecLaw_def]
  simpa using integrable_mul_conj_sub_properComplexGaussianMeasure
    (0 : Fin N → ℂ) ((β : ℂ) • 1) n m

private lemma integrable_oob_term1 (N : ℕ) (β_f β_g : ℝ) (n m : Fin N) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
      ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re)
      (channelVecPairLaw N β_f β_g) :=
  ((integrable_mul_conj_eval_complexGaussianVecLaw N β_f n m).mul_prod
    (integrable_mul_conj_eval_complexGaussianVecLaw N β_g n m)).re

private lemma integrable_sum_prod_complexGaussianVecLaw (N : ℕ) (β_f β_g : ℝ) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ∑ n : Fin N, p.1 n * p.2 n)
      (channelVecPairLaw N β_f β_g) :=
  integrable_finsetSum Finset.univ fun n _ ↦
    (integrable_eval_complexGaussianVecLaw N β_f n).mul_prod
      (integrable_eval_complexGaussianVecLaw N β_g n)

private lemma integrable_oob_cross_re (N : ℕ) (β_d β_f β_g : ℝ) :
    Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        (∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re)
      (channelTripleLaw N β_d β_f β_g) := by
  have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      (∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re) =
      fun q ↦ q.1.re * (∑ n : Fin N, q.2.1 n * q.2.2 n).re := by
    funext q; ring
  rw [hrew]
  exact (integrable_id_complexGaussianLaw β_d).re.mul_prod
    (integrable_sum_prod_complexGaussianVecLaw N β_f β_g).re

private lemma integrable_oob_cross_im (N : ℕ) (β_d β_f β_g : ℝ) :
    Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im)
      (channelTripleLaw N β_d β_f β_g) := by
  have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im) =
      fun q ↦ q.1.im * (∑ n : Fin N, q.2.1 n * q.2.2 n).im := by
    funext q; ring
  rw [hrew]
  exact (integrable_id_complexGaussianLaw β_d).im.mul_prod
    (integrable_sum_prod_complexGaussianVecLaw N β_f β_g).im

private lemma integrable_unconfiguredChannelGain_prod (N : ℕ) (β_d β_f β_g : ℝ) :
    Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        unconfiguredChannelGain q.1 q.2.1 q.2.2)
      (channelTripleLaw N β_d β_f β_g) := by
  simp_rw [unconfiguredChannelGain_expand]
  have h1 := (integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦
      integrable_oob_term1 N β_f β_g n m).comp_snd (complexGaussianLaw β_d)
  have h2 := (integrable_norm_sq_complexGaussianLaw β_d).comp_fst (channelVecPairLaw N β_f β_g)
  have h3 := ((integrable_oob_cross_re N β_d β_f β_g).add
    (integrable_oob_cross_im N β_d β_f β_g)).const_mul 2
  exact (h1.add h2).add h3

/-- Integrability of the squared norm of the reflected sum $\left|\sum_{n=1}^N f_n g_n\right|^2$
under independent $\mathbf{f} \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$ and
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$. -/
theorem integrable_norm_sq_sum_mul_prod (N : ℕ) (β_f β_g : ℝ) :
    Integrable (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2)
      ((complexGaussianVecLaw N β_f).prod (complexGaussianVecLaw N β_g)) := by
  have hsum : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2) =
      fun p ↦ ∑ n : Fin N, ∑ m : Fin N,
        ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re := by
    funext p
    have h := unconfiguredChannelGain_expand 0 p.1 p.2
    simpa [unconfiguredChannelGain_def] using h
  rw [hsum]
  exact integrable_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ integrable_oob_term1 N β_f β_g n m

/-- Exact expectation of the reflected-path squared norm $\mathbb{E}[\|\sum_{n=1}^N f_n g_n\|^2] =
N \beta_f \beta_g$. -/
theorem integral_norm_sq_sum_mul_prod (N : ℕ) {β_f β_g : ℝ}
    (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ p : (Fin N → ℂ) × (Fin N → ℂ), ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2
        ∂(complexGaussianVecLaw N β_f).prod (complexGaussianVecLaw N β_g)) =
      (N : ℝ) * (β_f * β_g) := by
  have hsum : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2) =
      fun p ↦ ∑ n : Fin N, ∑ m : Fin N,
        ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re := by
    funext p
    have h := unconfiguredChannelGain_expand 0 p.1 p.2
    simpa [unconfiguredChannelGain_def] using h
  rw [hsum, integral_finsetSum Finset.univ fun n _ ↦
    integrable_finsetSum Finset.univ fun m _ ↦ integrable_oob_term1 N β_f β_g n m]
  have hinner (n : Fin N) :
      (∫ p, (∑ m : Fin N,
          ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re)
        ∂channelVecPairLaw N β_f β_g) = β_f * β_g := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_oob_term1 N β_f β_g n m]
    have hterm (m : Fin N) :
        (∫ p, ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re
          ∂channelVecPairLaw N β_f β_g) =
          if n = m then β_f * β_g else 0 := by
      have hre := integral_re
        ((integrable_mul_conj_eval_complexGaussianVecLaw N β_f n m).mul_prod
          (integrable_mul_conj_eval_complexGaussianVecLaw N β_g n m))
      simp only [RCLike.re_eq_complex_re] at hre
      rw [hre,
        integral_prod_mul (fun u : Fin N → ℂ ↦ u n * star (u m))
          (fun v : Fin N → ℂ ↦ v n * star (v m))]
      have hCf := posSemidef_complex_smul_one (ι := Fin N) hβ_f
      have hCg := posSemidef_complex_smul_one (ι := Fin N) hβ_g
      have hval_f : (∫ u, u n * star (u m) ∂complexGaussianVecLaw N β_f) =
          (((β_f : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n m) := by
        rw [complexGaussianVecLaw_def]
        simpa using integral_mul_conj_sub_properComplexGaussianMeasure
          (0 : Fin N → ℂ) hCf n m
      have hval_g : (∫ v, v n * star (v m) ∂complexGaussianVecLaw N β_g) =
          (((β_g : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n m) := by
        rw [complexGaussianVecLaw_def]
        simpa using integral_mul_conj_sub_properComplexGaussianMeasure
          (0 : Fin N → ℂ) hCg n m
      rw [hval_f, hval_g]
      by_cases hnm : n = m <;> simp [hnm]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  simp

private lemma integral_unconfiguredChannelGain_prod (N : ℕ) {β_d β_f β_g : ℝ}
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ q, unconfiguredChannelGain q.1 q.2.1 q.2.2 ∂channelTripleLaw N β_d β_f β_g) =
      expectedOutOfBandGain N β_d (β_f * β_g) := by
  have h1_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        ∑ n : Fin N, ∑ m : Fin N,
          ((q.2.1 n * star (q.2.1 m)) * (q.2.2 n * star (q.2.2 m))).re)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum Finset.univ fun m _ ↦
        integrable_oob_term1 N β_f β_g n m).comp_snd _
  have h2_int : Integrable (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦ ‖q.1‖ ^ 2)
      (channelTripleLaw N β_d β_f β_g) :=
    (integrable_norm_sq_complexGaussianLaw β_d).comp_fst _
  have h12_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        (∑ n : Fin N, ∑ m : Fin N,
          ((q.2.1 n * star (q.2.1 m)) * (q.2.2 n * star (q.2.2 m))).re) + ‖q.1‖ ^ 2)
      (channelTripleLaw N β_d β_f β_g) := h1_int.add h2_int
  have h3_re := integrable_oob_cross_re N β_d β_f β_g
  have h3_im := integrable_oob_cross_im N β_d β_f β_g
  have h3_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        2 * ((∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re +
          (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im))
      (channelTripleLaw N β_d β_f β_g) := (h3_re.add h3_im).const_mul 2
  have h1_val :
      (∫ q, (∑ n : Fin N, ∑ m : Fin N,
          ((q.2.1 n * star (q.2.1 m)) * (q.2.2 n * star (q.2.2 m))).re)
        ∂channelTripleLaw N β_d β_f β_g) = (N : ℝ) * (β_f * β_g) := by
    rw [integral_fun_snd
      (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        ∑ n : Fin N, ∑ m : Fin N,
          ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re),
      probReal_univ, one_smul]
    have hsum : (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦
        ∑ n : Fin N, ∑ m : Fin N,
          ((p.1 n * star (p.1 m)) * (p.2 n * star (p.2 m))).re) =
        fun p ↦ ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2 := by
      funext p
      have h := unconfiguredChannelGain_expand 0 p.1 p.2
      simpa [unconfiguredChannelGain_def] using h.symm
    rw [hsum]
    exact integral_norm_sq_sum_mul_prod N hβ_f hβ_g
  have h2_val : (∫ q, ‖q.1‖ ^ 2 ∂channelTripleLaw N β_d β_f β_g) = β_d := by
    rw [integral_fun_fst (fun z : ℂ ↦ ‖z‖ ^ 2), probReal_univ, one_smul,
      integral_norm_sq_complexGaussianLaw hβ_d]
  have h3_val :
      (∫ q, 2 * ((∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re +
          (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im)
        ∂channelTripleLaw N β_d β_f β_g) = 0 := by
    rw [integral_const_mul, integral_add h3_re h3_im]
    have hre0 :
        (∫ q, (∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re
          ∂channelTripleLaw N β_d β_f β_g) = 0 := by
      have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          (∑ n : Fin N, q.2.1 n * q.2.2 n).re * q.1.re) =
          fun q ↦ q.1.re * (∑ n : Fin N, q.2.1 n * q.2.2 n).re := by
        funext q; ring
      rw [hrew,
        integral_prod_mul (fun z : ℂ ↦ z.re)
          (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ (∑ n : Fin N, p.1 n * p.2 n).re),
        integral_re_complexGaussianLaw, zero_mul]
    have him0 :
        (∫ q, (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im
          ∂channelTripleLaw N β_d β_f β_g) = 0 := by
      have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          (∑ n : Fin N, q.2.1 n * q.2.2 n).im * q.1.im) =
          fun q ↦ q.1.im * (∑ n : Fin N, q.2.1 n * q.2.2 n).im := by
        funext q; ring
      rw [hrew,
        integral_prod_mul (fun z : ℂ ↦ z.im)
          (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ (∑ n : Fin N, p.1 n * p.2 n).im),
        integral_im_complexGaussianLaw, zero_mul]
    rw [hre0, him0, add_zero, mul_zero]
  simp_rw [unconfiguredChannelGain_expand]
  rw [integral_add h12_int h3_int, integral_add h1_int h2_int,
    h1_val, h2_val, h3_val, add_zero, expectedOutOfBandGain_def]

/-- Integrability of `unconfiguredChannelGain (h_d ω) (f ω) (g ω)` under independent Rayleigh
fading channels. -/
theorem integrable_unconfiguredChannelGain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P) :
    Integrable (fun ω ↦ unconfiguredChannelGain (h_d ω) (f ω) (g ω)) P := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  have hjoint := hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  exact hjoint.integrable_comp (integrable_unconfiguredChannelGain_prod N β_d β_f β_g)

/-- **Expected Unconfigured Out-of-Band Channel Power Gain**:
under independent Rayleigh fading $h_{d,q} \sim \mathcal{CN}(0, \beta_d)$,
$\mathbf{f}^Y \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$, and
$\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$,
$$\mathbb{E}\left[\left|\sum_{n=1}^N f_n^Y g_{q,n} + h_{d,q}\right|^2\right] =
\mathrm{expectedOutOfBandGain}(N, \beta_d, \beta_f \beta_g) = N\beta_f\beta_g + \beta_d.$$ -/
theorem integral_unconfiguredChannelGain_eq_expectedOutOfBandGain
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ ω, unconfiguredChannelGain (h_d ω) (f ω) (g ω) ∂P) =
      expectedOutOfBandGain N β_d (β_f * β_g) := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  have hjoint := hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  have hmeas : Measurable (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      unconfiguredChannelGain q.1 q.2.1 q.2.2) := by
    simp only [unconfiguredChannelGain_def]
    fun_prop
  change (∫ ω, (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
      unconfiguredChannelGain q.1 q.2.1 q.2.2) (h_d ω, (f ω, g ω)) ∂P) = _
  rw [← integral_map hjoint.aemeasurable hmeas.aestronglyMeasurable, hjoint.map_eq,
    integral_unconfiguredChannelGain_prod N hβ_d hβ_f hβ_g]

end OutOfBandExpectation

/-! ### 3. Jensen Upper Bounds, Round-Robin Sum-SE Characterization, and SNR Scaling -/

section JensenAndRateCharacterization

variable {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}

/-- Pointwise supporting-line inequality for the concave function
$x \mapsto \mathrm{spectralEfficiency}(P_{\mathrm{tx}}, \sigma^2, x) =
\log_2(1 + x P_{\mathrm{tx}} / \sigma^2)$ on $[0, \infty)$:
$$\log_2\left(1 + x\frac{P_{\mathrm{tx}}}{\sigma^2}\right) \le
\log_2\left(1 + \mu\frac{P_{\mathrm{tx}}}{\sigma^2}\right) +
\frac{P_{\mathrm{tx}} / \sigma^2}{(1 + \mu P_{\mathrm{tx}} / \sigma^2)\ln 2}(x - \mu).$$ -/
theorem spectralEfficiency_le_add_deriv {P_tx σ_sq μ x : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) (hμ : 0 ≤ μ) (hx : 0 ≤ x) :
    spectralEfficiency P_tx σ_sq x ≤
      spectralEfficiency P_tx σ_sq μ +
        ((P_tx / σ_sq) / ((1 + μ * (P_tx / σ_sq)) * Real.log 2)) * (x - μ) := by
  rw [spectralEfficiency_def, spectralEfficiency_def, Real.logb, Real.logb]
  set γ := P_tx / σ_sq
  have hγ : 0 ≤ γ := div_nonneg hP hσ.le
  set a := 1 + μ * γ
  set b := 1 + x * γ
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_div : Real.log b - Real.log a ≤ (γ / a) * (x - μ) := by
    rw [← Real.log_div hb.ne' ha.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hb ha)).trans_eq ?_
    have hba : b / a - 1 = (b - a) / a := div_sub_one ha.ne'
    have hsub : b - a = γ * (x - μ) := by
      simp only [a, b]
      ring
    rw [hba, hsub, mul_div_right_comm]
  have hdiv := div_le_div_of_nonneg_right hlog_div hlog2.le
  rw [sub_div, sub_le_iff_le_add', mul_div_right_comm, div_div] at hdiv
  exact hdiv

theorem spectralEfficiency_nonneg {P_tx σ_sq x : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) (hx : 0 ≤ x) :
    0 ≤ spectralEfficiency P_tx σ_sq x := by
  have h0 : spectralEfficiency P_tx σ_sq 0 = 0 := by
    simp [spectralEfficiency_def]
  rw [← h0]
  exact spectralEfficiency_le_spectralEfficiency hP hσ le_rfl hx

/-- Any nonnegative integrable channel power gain $X : \Omega \to \mathbb{R}$ has integrable
instantaneous spectral efficiency
$\mathrm{spectralEfficiency}(P_{\mathrm{tx}}, \sigma^2, X(\omega))$
for $0 \le P_{\mathrm{tx}}$ and $0 < \sigma^2$. -/
theorem integrable_spectralEfficiency_of_nonneg {P : Measure Ω} {P_tx σ_sq : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_nonneg : ∀ ω, 0 ≤ X ω) :
    Integrable (fun ω ↦ spectralEfficiency P_tx σ_sq (X ω)) P := by
  let c := (P_tx / σ_sq) / ((1 + 0 * (P_tx / σ_sq)) * Real.log 2)
  refine (hX_int.const_mul c).mono'
    ((measurable_spectralEfficiency P_tx σ_sq).comp_aemeasurable
      hX_int.aemeasurable).aestronglyMeasurable ?_
  filter_upwards with ω
  have hnonneg := spectralEfficiency_nonneg hP hσ (hX_nonneg ω)
  have hle := spectralEfficiency_le_add_deriv hP hσ le_rfl (hX_nonneg ω)
  have h0 : spectralEfficiency P_tx σ_sq 0 = 0 := by
    simp [spectralEfficiency_def]
  rw [Real.norm_of_nonneg hnonneg]
  simpa [c, h0] using hle

/-- **Jensen's Inequality for Spectral Efficiency**:
for any probability measure $P$, $0 \le P_{\mathrm{tx}}$, $0 < \sigma^2$, and any nonnegative
integrable channel gain $X : \Omega \to \mathbb{R}$,
$$\mathbb{E}\left[\log_2\left(1 + X\frac{P_{\mathrm{tx}}}{\sigma^2}\right)\right] \le
\log_2\left(1 + \mathbb{E}[X]\frac{P_{\mathrm{tx}}}{\sigma^2}\right).$$ -/
theorem integral_spectralEfficiency_le_spectralEfficiency_integral
    {P : Measure Ω} [IsProbabilityMeasure P] {P_tx σ_sq : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) {X : Ω → ℝ}
    (hX_int : Integrable X P) (hX_nonneg : ∀ ω, 0 ≤ X ω) :
    (∫ ω, spectralEfficiency P_tx σ_sq (X ω) ∂P) ≤
      spectralEfficiency P_tx σ_sq (∫ ω, X ω ∂P) := by
  set μ := ∫ ω, X ω ∂P
  have hμ : 0 ≤ μ := integral_nonneg hX_nonneg
  let c := (P_tx / σ_sq) / ((1 + μ * (P_tx / σ_sq)) * Real.log 2)
  have hSE_int := integrable_spectralEfficiency_of_nonneg hP hσ hX_int hX_nonneg
  have hdiff_int : Integrable (fun ω ↦ X ω - μ) P := hX_int.sub (integrable_const μ)
  have hsub_int : Integrable (fun ω ↦ c * (X ω - μ)) P := hdiff_int.const_mul c
  have hlin_int : Integrable (fun ω ↦ spectralEfficiency P_tx σ_sq μ + c * (X ω - μ)) P :=
    (integrable_const _).add hsub_int
  have hle : (∫ ω, spectralEfficiency P_tx σ_sq (X ω) ∂P) ≤
      ∫ ω, (spectralEfficiency P_tx σ_sq μ + c * (X ω - μ)) ∂P :=
    integral_mono hSE_int hlin_int fun ω ↦
      spectralEfficiency_le_add_deriv hP hσ hμ (hX_nonneg ω)
  refine hle.trans_eq ?_
  rw [integral_add (integrable_const _) hsub_int,
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sub hX_int (integrable_const μ), integral_const, probReal_univ, one_smul]
  change spectralEfficiency P_tx σ_sq μ + c * (μ - μ) = spectralEfficiency P_tx σ_sq μ
  ring

/-- **Jensen Upper Bound on In-Band Ergodic Spectral Efficiency**:
$$\langle R_k^{(X)} \rangle \le \log_2\left(1 + \mathbb{E}\left[\left|\sum_{n=1}^N |f_n^X g_{k,n}| +
|h_{d,k}|\right|^2\right]\frac{P_{\mathrm{tx}}}{\sigma^2}\right).$$ -/
theorem ergodicSEInBand_le_jensen {P : Measure Ω} [IsProbabilityMeasure P]
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ}
    (hint : Integrable (fun ω ↦ coherentChannelGain (h_d ω) (f ω) (g ω)) P) :
    ergodicSEInBand P P_tx σ_sq h_d f g ≤
      spectralEfficiency P_tx σ_sq
        (∫ ω, coherentChannelGain (h_d ω) (f ω) (g ω) ∂P) := by
  rw [ergodicSEInBand_eq_integral_beamformingRate]
  have hrew : (fun ω ↦ beamformingRate P_tx σ_sq (h_d ω) (f ω) (g ω)) =
      fun ω ↦ spectralEfficiency P_tx σ_sq (coherentChannelGain (h_d ω) (f ω) (g ω)) := by
    funext ω
    rw [beamformingRate_def, spectralEfficiency_def, coherentChannelGain_def]
  rw [hrew]
  exact integral_spectralEfficiency_le_spectralEfficiency_integral hP hσ hint
    fun ω ↦ coherentChannelGain_nonneg (h_d ω) (f ω) (g ω)

/-- **Closed-Form Jensen Upper Bound on In-Band Ergodic Spectral Efficiency**:
under independent Rayleigh fading channels,
$\langle R_k^{(X)} \rangle \le \mathrm{spectralEfficiency}(P_{\mathrm{tx}}, \sigma^2,
\mathrm{expectedInBandGain}(N, \beta_d, \beta_f \beta_g))$. -/
theorem ergodicSEInBand_le_expectedInBandGain {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    ergodicSEInBand P P_tx σ_sq h_d f g ≤
      spectralEfficiency P_tx σ_sq (expectedInBandGain N β_d (β_f * β_g)) := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  rw [← integral_coherentChannelGain_eq_expectedInBandGain
    hh_d hf hg hind_fg hind_d hβ_d hβ_f hβ_g]
  exact ergodicSEInBand_le_jensen hP hσ
    (integrable_coherentChannelGain hh_d hf hg hind_fg hind_d)

/-- **Jensen Upper Bound on Out-of-Band Ergodic Spectral Efficiency**:
$$\langle R_q^{(Y)} \rangle \le \log_2\left(1 + \mathbb{E}\left[\left|\sum_{n=1}^N f_n^Y g_{q,n} +
h_{d,q}\right|^2\right]\frac{P_{\mathrm{tx}}}{\sigma^2}\right).$$ -/
theorem ergodicSEOutOfBand_le_jensen {P : Measure Ω} [IsProbabilityMeasure P]
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ}
    (hint : Integrable (fun ω ↦ unconfiguredChannelGain (h_d ω) (f ω) (g ω)) P) :
    ergodicSEOutOfBand P P_tx σ_sq h_d f g ≤
      spectralEfficiency P_tx σ_sq
        (∫ ω, unconfiguredChannelGain (h_d ω) (f ω) (g ω) ∂P) := by
  rw [ergodicSEOutOfBand_eq_integral_unconfiguredChannelGain]
  exact integral_spectralEfficiency_le_spectralEfficiency_integral hP hσ hint
    fun ω ↦ unconfiguredChannelGain_nonneg (h_d ω) (f ω) (g ω)

/-- **Closed-Form Jensen Upper Bound on Out-of-Band Ergodic Spectral Efficiency**:
under independent Rayleigh fading channels,
$\langle R_q^{(Y)} \rangle \le \mathrm{spectralEfficiency}(P_{\mathrm{tx}}, \sigma^2,
\mathrm{expectedOutOfBandGain}(N, \beta_d, \beta_f \beta_g))$. -/
theorem ergodicSEOutOfBand_le_expectedOutOfBandGain {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    ergodicSEOutOfBand P P_tx σ_sq h_d f g ≤
      spectralEfficiency P_tx σ_sq (expectedOutOfBandGain N β_d (β_f * β_g)) := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  rw [← integral_unconfiguredChannelGain_eq_expectedOutOfBandGain
    hh_d hf hg hind_fg hind_d hβ_d hβ_f hβ_g]
  exact ergodicSEOutOfBand_le_jensen hP hσ
    (integrable_unconfiguredChannelGain hh_d hf hg hind_fg hind_d)

/-- Closed-form round-robin in-band sum spectral efficiency expression for Operator X serving $K$
UEs:
$$\frac{1}{K}\sum_{k=1}^K \log_2\left(1 + \left[N^2\left(\frac{\pi^2}{16}\beta_{r,k}\right) +
N\left(\beta_{r,k} - \frac{\pi^2}{16}\beta_{r,k} +
\frac{\pi^{3/2}}{4}\sqrt{\beta_{d,k}\beta_{r,k}}\right) +
\beta_{d,k}\right]\frac{P_{\mathrm{tx}}}{\sigma^2}\right).$$ -/
noncomputable def jensenSumSEInBand {K : ℕ} (N : ℕ) (P_tx σ_sq : ℝ)
    (β_d β_r : Fin K → ℝ) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K,
    spectralEfficiency P_tx σ_sq (expectedInBandGain N (β_d k) (β_r k))

theorem jensenSumSEInBand_def {K : ℕ} (N : ℕ) (P_tx σ_sq : ℝ)
    (β_d β_r : Fin K → ℝ) :
    jensenSumSEInBand N P_tx σ_sq β_d β_r =
      (1 / (K : ℝ)) * ∑ k : Fin K,
        spectralEfficiency P_tx σ_sq (expectedInBandGain N (β_d k) (β_r k)) := by rfl

/-- Closed-form round-robin out-of-band sum spectral efficiency expression for Operator Y serving
$Q$ UEs:
$$\frac{1}{Q}\sum_{q=1}^Q \log_2\left(1 + \left[N\beta_{r,q} +
\beta_{d,q}\right]\frac{P_{\mathrm{tx}}}{\sigma^2}\right).$$ -/
noncomputable def jensenSumSEOutOfBand {Q : ℕ} (N : ℕ) (P_tx σ_sq : ℝ)
    (β_d β_r : Fin Q → ℝ) : ℝ :=
  (1 / (Q : ℝ)) * ∑ q : Fin Q,
    spectralEfficiency P_tx σ_sq (expectedOutOfBandGain N (β_d q) (β_r q))

theorem jensenSumSEOutOfBand_def {Q : ℕ} (N : ℕ) (P_tx σ_sq : ℝ)
    (β_d β_r : Fin Q → ℝ) :
    jensenSumSEOutOfBand N P_tx σ_sq β_d β_r =
      (1 / (Q : ℝ)) * ∑ q : Fin Q,
        spectralEfficiency P_tx σ_sq (expectedOutOfBandGain N (β_d q) (β_r q)) := by rfl

/-- **In-Band Round-Robin Ergodic Sum-SE Characterization**:
with round-robin scheduling and independent Rayleigh fading channels, Operator X's ergodic sum-SE
$\bar{R}^{(X)}$ is bounded above by the closed-form Jensen expression `jensenSumSEInBand` with
$\beta_{r,k} = \beta_{\mathbf{f}^X}\beta_{\mathbf{g},k}$. -/
theorem ergodicSumSEInBand_le_jensenSumSEInBand {K : ℕ} {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Fin K → Ω → ℂ} {f : Ω → Fin N → ℂ} {g : Fin K → Ω → Fin N → ℂ}
    {β_d β_g : Fin K → ℝ} {β_f : ℝ}
    (hh_d : ∀ k, HasLaw (h_d k) (complexGaussianLaw (β_d k)) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : ∀ k, HasLaw (g k) (complexGaussianVecLaw N (β_g k)) P)
    (hind_fg : ∀ k, IndepFun f (g k) P)
    (hind_d : ∀ k, IndepFun (h_d k) (fun ω ↦ (f ω, g k ω)) P)
    (hβ_d : ∀ k, 0 ≤ β_d k) (hβ_f : 0 ≤ β_f) (hβ_g : ∀ k, 0 ≤ β_g k) :
    ergodicSumSEInBand P P_tx σ_sq h_d f g ≤
      jensenSumSEInBand N P_tx σ_sq β_d (fun k ↦ β_f * β_g k) := by
  rw [ergodicSumSEInBand_def, jensenSumSEInBand_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact ergodicSEInBand_le_expectedInBandGain hP hσ
    (hh_d k) hf (hg k) (hind_fg k) (hind_d k) (hβ_d k) hβ_f (hβ_g k)

/-- **Out-of-Band Round-Robin Ergodic Sum-SE Characterization**:
with round-robin scheduling and independent Rayleigh fading channels, Operator Y's ergodic sum-SE
$\bar{R}^{(Y)}$ is bounded above by the closed-form Jensen expression `jensenSumSEOutOfBand` with
$\beta_{r,q} = \beta_{\mathbf{f}^Y}\beta_{\mathbf{g},q}$. -/
theorem ergodicSumSEOutOfBand_le_jensenSumSEOutOfBand {Q : ℕ} {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_d : Fin Q → Ω → ℂ} {f : Ω → Fin N → ℂ} {g : Fin Q → Ω → Fin N → ℂ}
    {β_d β_g : Fin Q → ℝ} {β_f : ℝ}
    (hh_d : ∀ q, HasLaw (h_d q) (complexGaussianLaw (β_d q)) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : ∀ q, HasLaw (g q) (complexGaussianVecLaw N (β_g q)) P)
    (hind_fg : ∀ q, IndepFun f (g q) P)
    (hind_d : ∀ q, IndepFun (h_d q) (fun ω ↦ (f ω, g q ω)) P)
    (hβ_d : ∀ q, 0 ≤ β_d q) (hβ_f : 0 ≤ β_f) (hβ_g : ∀ q, 0 ≤ β_g q) :
    ergodicSumSEOutOfBand P P_tx σ_sq h_d f g ≤
      jensenSumSEOutOfBand N P_tx σ_sq β_d (fun q ↦ β_f * β_g q) := by
  rw [ergodicSumSEOutOfBand_def, jensenSumSEOutOfBand_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (by positivity)
  exact ergodicSEOutOfBand_le_expectedOutOfBandGain hP hσ
    (hh_d q) hf (hg q) (hind_fg q) (hind_d q) (hβ_d q) hβ_f (hβ_g q)

/-- **Combined In-Band and Out-of-Band Ergodic Sum-SE Characterization**
(`\label{thm:rate_characterization}`, `\label{eq:rate_airtel_rr}`, `\label{eq:rate_jio_rr}`):
joint characterization of Operator X's in-band round-robin ergodic sum-SE $\bar{R}^{(X)}$ and
Operator Y's out-of-band round-robin ergodic sum-SE $\bar{R}^{(Y)}$ when the $N$-element IRS is
optimized for Operator X. -/
theorem rate_characterization {K Q : ℕ} {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_dX : Fin K → Ω → ℂ} {fX : Ω → Fin N → ℂ} {gX : Fin K → Ω → Fin N → ℂ}
    {β_dX β_gX : Fin K → ℝ} {β_fX : ℝ}
    (hh_dX : ∀ k, HasLaw (h_dX k) (complexGaussianLaw (β_dX k)) P)
    (hfX : HasLaw fX (complexGaussianVecLaw N β_fX) P)
    (hgX : ∀ k, HasLaw (gX k) (complexGaussianVecLaw N (β_gX k)) P)
    (hind_fgX : ∀ k, IndepFun fX (gX k) P)
    (hind_dX : ∀ k, IndepFun (h_dX k) (fun ω ↦ (fX ω, gX k ω)) P)
    (hβ_dX : ∀ k, 0 ≤ β_dX k) (hβ_fX : 0 ≤ β_fX) (hβ_gX : ∀ k, 0 ≤ β_gX k)
    {h_dY : Fin Q → Ω → ℂ} {fY : Ω → Fin N → ℂ} {gY : Fin Q → Ω → Fin N → ℂ}
    {β_dY β_gY : Fin Q → ℝ} {β_fY : ℝ}
    (hh_dY : ∀ q, HasLaw (h_dY q) (complexGaussianLaw (β_dY q)) P)
    (hfY : HasLaw fY (complexGaussianVecLaw N β_fY) P)
    (hgY : ∀ q, HasLaw (gY q) (complexGaussianVecLaw N (β_gY q)) P)
    (hind_fgY : ∀ q, IndepFun fY (gY q) P)
    (hind_dY : ∀ q, IndepFun (h_dY q) (fun ω ↦ (fY ω, gY q ω)) P)
    (hβ_dY : ∀ q, 0 ≤ β_dY q) (hβ_fY : 0 ≤ β_fY) (hβ_gY : ∀ q, 0 ≤ β_gY q) :
    ergodicSumSEInBand P P_tx σ_sq h_dX fX gX ≤
        jensenSumSEInBand N P_tx σ_sq β_dX (fun k ↦ β_fX * β_gX k) ∧
      ergodicSumSEOutOfBand P P_tx σ_sq h_dY fY gY ≤
        jensenSumSEOutOfBand N P_tx σ_sq β_dY (fun q ↦ β_fY * β_gY q) :=
  ⟨ergodicSumSEInBand_le_jensenSumSEInBand hP hσ hh_dX hfX hgX hind_fgX hind_dX
      hβ_dX hβ_fX hβ_gX,
    ergodicSumSEOutOfBand_le_jensenSumSEOutOfBand hP hσ hh_dY hfY hgY hind_fgY hind_dY
      hβ_dY hβ_fY hβ_gY⟩

/-- **End-to-End Cascaded-Channel Form of Theorem 1 (`\label{thm:rate_characterization}`)**:
wires Operator X's rate-optimal phase configuration $\theta_k^*(\omega)$ directly into the
effective cascaded channels `irsCascadedChannel` of both Operator X (serving UE-$k$) and
out-of-band Operator Y (serving UE-$q$ simultaneously with an arbitrary scheduled in-band user
$k(q)$), using coherent phase alignment for Operator X and random-phase circular symmetry
(`ergodicSEOutOfBand_eq_with_optimalPhaseConfig`) for Operator Y. -/
theorem rate_characterization_with_optimalPhaseConfig {K Q : ℕ} {P : Measure Ω}
    {P_tx σ_sq : ℝ} (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq)
    {h_dX : Fin K → Ω → ℂ} {fX : Ω → Fin N → ℂ} {gX : Fin K → Ω → Fin N → ℂ}
    {β_dX β_gX : Fin K → ℝ} {β_fX : ℝ}
    (hh_dX : ∀ k, HasLaw (h_dX k) (complexGaussianLaw (β_dX k)) P)
    (hfX : HasLaw fX (complexGaussianVecLaw N β_fX) P)
    (hgX : ∀ k, HasLaw (gX k) (complexGaussianVecLaw N (β_gX k)) P)
    (hind_fgX : ∀ k, IndepFun fX (gX k) P)
    (hind_dX : ∀ k, IndepFun (h_dX k) (fun ω ↦ (fX ω, gX k ω)) P)
    (hβ_dX : ∀ k, 0 ≤ β_dX k) (hβ_fX : 0 ≤ β_fX) (hβ_gX : ∀ k, 0 ≤ β_gX k)
    {h_dY : Fin Q → Ω → ℂ} {fY : Ω → Fin N → ℂ} {gY : Fin Q → Ω → Fin N → ℂ}
    {β_dY β_gY : Fin Q → ℝ} {β_fY : ℝ}
    (hh_dY : ∀ q, HasLaw (h_dY q) (complexGaussianLaw (β_dY q)) P)
    (hfY : HasLaw fY (complexGaussianVecLaw N β_fY) P)
    (hgY : ∀ q, HasLaw (gY q) (complexGaussianVecLaw N (β_gY q)) P)
    (hind_fgY : ∀ q, IndepFun fY (gY q) P)
    (hind_dY : ∀ q, IndepFun (h_dY q) (fun ω ↦ (fY ω, gY q ω)) P)
    (hβ_dY : ∀ q, 0 ≤ β_dY q) (hβ_fY : 0 ≤ β_fY) (hβ_gY : ∀ q, 0 ≤ β_gY q)
    (sched : Fin Q → Fin K)
    (hind_XY : ∀ q, IndepFun
      (fun ω ↦ ((h_dX (sched q) ω, (fX ω, gX (sched q) ω)), (h_dY q ω, fY ω))) (gY q) P) :
    ((1 / (K : ℝ)) * ∑ k : Fin K,
        ∫ ω, spectralEfficiency P_tx σ_sq
          (‖irsCascadedChannel (h_dX k ω) (gX k ω) (fX ω)
            (optimalPhaseConfig (h_dX k ω) (fX ω) (gX k ω))‖ ^ 2) ∂P) ≤
        jensenSumSEInBand N P_tx σ_sq β_dX (fun k ↦ β_fX * β_gX k) ∧
      ((1 / (Q : ℝ)) * ∑ q : Fin Q,
        ∫ ω, spectralEfficiency P_tx σ_sq
          (‖irsCascadedChannel (h_dY q ω) (gY q ω) (fY ω)
            (optimalPhaseConfig (h_dX (sched q) ω) (fX ω) (gX (sched q) ω))‖ ^ 2) ∂P) ≤
        jensenSumSEOutOfBand N P_tx σ_sq β_dY (fun q ↦ β_fY * β_gY q) := by
  have hbase := rate_characterization hP hσ hh_dX hfX hgX hind_fgX hind_dX hβ_dX hβ_fX hβ_gX
    hh_dY hfY hgY hind_fgY hind_dY hβ_dY hβ_fY hβ_gY
  constructor
  · have hX : ((1 / (K : ℝ)) * ∑ k : Fin K,
        ∫ ω, spectralEfficiency P_tx σ_sq
          (‖irsCascadedChannel (h_dX k ω) (gX k ω) (fX ω)
            (optimalPhaseConfig (h_dX k ω) (fX ω) (gX k ω))‖ ^ 2) ∂P) =
        ergodicSumSEInBand P P_tx σ_sq h_dX fX gX := by
      rw [ergodicSumSEInBand_def]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ergodicSEInBand_eq_integral_beamformingRate]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      exact spectralEfficiency_irsCascadedChannel_optimalPhaseConfig
        P_tx σ_sq (h_dX k ω) (fX ω) (gX k ω)
    rw [hX]
    exact hbase.1
  · have hY : ((1 / (Q : ℝ)) * ∑ q : Fin Q,
        ∫ ω, spectralEfficiency P_tx σ_sq
          (‖irsCascadedChannel (h_dY q ω) (gY q ω) (fY ω)
            (optimalPhaseConfig (h_dX (sched q) ω) (fX ω) (gX (sched q) ω))‖ ^ 2) ∂P) =
        ergodicSumSEOutOfBand P P_tx σ_sq h_dY fY gY := by
      rw [ergodicSumSEOutOfBand_def]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hmeas : AEMeasurable
          (fun ω ↦ ((h_dX (sched q) ω, (fX ω, gX (sched q) ω)), (h_dY q ω, fY ω))) P :=
        ((hh_dX (sched q)).aemeasurable.prodMk
          (hfX.aemeasurable.prodMk (hgX (sched q)).aemeasurable)).prodMk
          ((hh_dY q).aemeasurable.prodMk hfY.aemeasurable)
      exact ergodicSEOutOfBand_eq_with_optimalPhaseConfig P_tx σ_sq hmeas (hgY q) (hind_XY q)
    rw [hY]
    exact hbase.2

/-- **Quadratic ($N^2$) Asymptotic In-Band SNR Scaling**:
as the number of IRS elements $N \to \infty$, the expected in-band channel power gain scales
quadratically with $N^2$ with asymptotic coefficient $\frac{\pi^2}{16}\beta_r$:
$$\lim_{N \to \infty} \frac{\mathrm{expectedInBandGain}(N, \beta_d, \beta_r)}{N^2} =
\frac{\pi^2}{16}\beta_r.$$ -/
theorem tendsto_expectedInBandGain_div_sq (β_d β_r : ℝ) :
    Tendsto (fun N : ℕ ↦ expectedInBandGain N β_d β_r / (N : ℝ) ^ 2)
      atTop (nhds (Real.pi ^ 2 / 16 * β_r)) := by
  let a := Real.pi ^ 2 / 16 * β_r
  let b := β_r - Real.pi ^ 2 / 16 * β_r +
    Real.pi ^ (3 / 2 : ℝ) / 4 * Real.sqrt (β_d * β_r)
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto
      (fun N : ℕ ↦ a + b * (1 / (N : ℝ)) + β_d * (1 / (N : ℝ)) ^ 2)
      atTop (nhds (a + b * 0 + β_d * 0 ^ 2)) :=
    ((tendsto_const_nhds.add (hinv.const_mul b)).add ((hinv.pow 2).const_mul β_d))
  rw [show a + b * 0 + β_d * 0 ^ 2 = Real.pi ^ 2 / 16 * β_r by simp [a]] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [expectedInBandGain_def, a, b]
  field_simp

/-- **Linear ($N$) Asymptotic Out-of-Band SNR Scaling**:
as the number of IRS elements $N \to \infty$, the expected out-of-band channel power gain scales
linearly with $N$ with asymptotic coefficient $\beta_r$:
$$\lim_{N \to \infty} \frac{\mathrm{expectedOutOfBandGain}(N, \beta_d, \beta_r)}{N} = \beta_r.$$ -/
theorem tendsto_expectedOutOfBandGain_div (β_d β_r : ℝ) :
    Tendsto (fun N : ℕ ↦ expectedOutOfBandGain N β_d β_r / (N : ℝ))
      atTop (nhds β_r) := by
  have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlim : Tendsto (fun N : ℕ ↦ β_r + β_d * (1 / (N : ℝ)))
      atTop (nhds (β_r + β_d * 0)) :=
    tendsto_const_nhds.add (hinv.const_mul β_d)
  rw [mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [expectedOutOfBandGain_def]
  field_simp

/-- Monotonicity of `expectedInBandGain` in the number of IRS elements $N$ for $0 \le \beta_r$. -/
theorem expectedInBandGain_mono (β_d : ℝ) {β_r : ℝ} (hβ_r : 0 ≤ β_r)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    expectedInBandGain N₁ β_d β_r ≤ expectedInBandGain N₂ β_d β_r := by
  rw [expectedInBandGain_eq_four_terms, expectedInBandGain_eq_four_terms]
  have hN_cast : (N₁ : ℝ) ≤ (N₂ : ℝ) := Nat.cast_le.2 hN
  have hN_pair : ((N₁ * (N₁ - 1) : ℕ) : ℝ) ≤ ((N₂ * (N₂ - 1) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.mul_le_mul hN (Nat.sub_le_sub_right hN 1))
  have h1 : (N₁ : ℝ) * β_r ≤ (N₂ : ℝ) * β_r := mul_le_mul_of_nonneg_right hN_cast hβ_r
  have h2 : ((N₁ * (N₁ - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) ≤
      ((N₂ * (N₂ - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) :=
    mul_le_mul_of_nonneg_right hN_pair (by positivity)
  have h3 : 2 * ((N₁ : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) ≤
      2 * ((N₂ : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hN_cast (by positivity)) (by positivity)
  linarith

/-- Strict monotonicity of `expectedInBandGain` in $N$ when $0 < \beta_r$. -/
theorem expectedInBandGain_strictMono (β_d : ℝ) {β_r : ℝ} (hβ_r : 0 < β_r)
    {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    expectedInBandGain N₁ β_d β_r < expectedInBandGain N₂ β_d β_r := by
  rw [expectedInBandGain_eq_four_terms, expectedInBandGain_eq_four_terms]
  have hN_cast : (N₁ : ℝ) < (N₂ : ℝ) := Nat.cast_lt.2 hN
  have hN_pair : ((N₁ * (N₁ - 1) : ℕ) : ℝ) ≤ ((N₂ * (N₂ - 1) : ℕ) : ℝ) :=
    Nat.cast_le.2 (Nat.mul_le_mul hN.le (Nat.sub_le_sub_right hN.le 1))
  have h1 : (N₁ : ℝ) * β_r < (N₂ : ℝ) * β_r := mul_lt_mul_of_pos_right hN_cast hβ_r
  have h2 : ((N₁ * (N₁ - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) ≤
      ((N₂ * (N₂ - 1) : ℕ) : ℝ) * (Real.pi ^ 2 / 16 * β_r) :=
    mul_le_mul_of_nonneg_right hN_pair (by positivity)
  have h3 : 2 * ((N₁ : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) ≤
      2 * ((N₂ : ℝ) * (Real.pi ^ (3 / 2 : ℝ) / 8 * Real.sqrt (β_d * β_r))) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hN_cast.le (by positivity)) (by positivity)
  linarith

/-- Monotonicity of `expectedOutOfBandGain` in the number of IRS elements $N$ for $0 \le \beta_r$.
-/
theorem expectedOutOfBandGain_mono (β_d : ℝ) {β_r : ℝ} (hβ_r : 0 ≤ β_r)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    expectedOutOfBandGain N₁ β_d β_r ≤ expectedOutOfBandGain N₂ β_d β_r := by
  rw [expectedOutOfBandGain_def, expectedOutOfBandGain_def]
  linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.2 hN : (N₁ : ℝ) ≤ (N₂ : ℝ)) hβ_r]

/-- Strict monotonicity of `expectedOutOfBandGain` in $N$ when $0 < \beta_r$. -/
theorem expectedOutOfBandGain_strictMono (β_d : ℝ) {β_r : ℝ} (hβ_r : 0 < β_r)
    {N₁ N₂ : ℕ} (hN : N₁ < N₂) :
    expectedOutOfBandGain N₁ β_d β_r < expectedOutOfBandGain N₂ β_d β_r := by
  rw [expectedOutOfBandGain_def, expectedOutOfBandGain_def]
  linarith [mul_lt_mul_of_pos_right (Nat.cast_lt.2 hN : (N₁ : ℝ) < (N₂ : ℝ)) hβ_r]

/-- Monotonicity of the closed-form in-band sum-SE `jensenSumSEInBand` in the number of IRS elements
$N$. -/
theorem jensenSumSEInBand_mono {K : ℕ} {P_tx σ_sq : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) {β_d β_r : Fin K → ℝ}
    (hβ_d : ∀ k, 0 ≤ β_d k) (hβ_r : ∀ k, 0 ≤ β_r k)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    jensenSumSEInBand N₁ P_tx σ_sq β_d β_r ≤
      jensenSumSEInBand N₂ P_tx σ_sq β_d β_r := by
  rw [jensenSumSEInBand_def, jensenSumSEInBand_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact spectralEfficiency_le_spectralEfficiency hP hσ
    (expectedInBandGain_nonneg N₁ (hβ_d k) (hβ_r k))
    (expectedInBandGain_mono (β_d k) (hβ_r k) hN)

/-- Monotonicity of the closed-form out-of-band sum-SE `jensenSumSEOutOfBand` in the number of IRS
elements $N$, showing that increasing $N$ never degrades the out-of-band Jensen sum-SE. -/
theorem jensenSumSEOutOfBand_mono {Q : ℕ} {P_tx σ_sq : ℝ}
    (hP : 0 ≤ P_tx) (hσ : 0 < σ_sq) {β_d β_r : Fin Q → ℝ}
    (hβ_d : ∀ q, 0 ≤ β_d q) (hβ_r : ∀ q, 0 ≤ β_r q)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    jensenSumSEOutOfBand N₁ P_tx σ_sq β_d β_r ≤
      jensenSumSEOutOfBand N₂ P_tx σ_sq β_d β_r := by
  rw [jensenSumSEOutOfBand_def, jensenSumSEOutOfBand_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ ?_) (by positivity)
  exact spectralEfficiency_le_spectralEfficiency hP hσ
    (expectedOutOfBandGain_nonneg N₁ (hβ_d q) (hβ_r q))
    (expectedOutOfBandGain_mono (β_d q) (hβ_r q) hN)

end JensenAndRateCharacterization

end Papers.arxiv_2302_12616
