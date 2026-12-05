module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Botao Hao, Rahul Jain, Tor Lattimore,
   Benjamin Van Roy, Zheng Wen, "Leveraging Demonstrations to Improve Online Learning: Quality
   Matters", arXiv:2302.03319 (v1), https://arxiv.org/abs/2302.03319. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03319.Setting
public import Papers.arxiv_2302_03319.ContinuousMutualInfo
public import Papers.arxiv_2302_03319.PosteriorSubgaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Informed Thompson Sampling Generative Model and Weighted Gaussian Extrema

Formalizes the complete probabilistic generative model of Informed Thompson Sampling (iTS) on a
$K$-armed Gaussian linear bandit (`setting.tex`, `algorithm.tex`, `theory.tex` §4.3) of Botao Hao,
Rahul Jain, Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve
Online Learning: Quality Matters"* (`arXiv:2302.03319v1`), together with weighted Gaussian extrema
inequalities and the unnormalized iTS posterior kernel.

## Main declarations

- `Papers.«arxiv-2302.03319».mul_sqrt_two_log_div_mono`,
  `Papers.«arxiv-2302.03319».weighted_gaussian_max_le`,
  `Papers.«arxiv-2302.03319».weighted_gaussian_min_neg_le`, and
  `Papers.«arxiv-2302.03319».weighted_gaussian_range_le`: weighted Gaussian order-statistic
  inequalities $\mathbb{E}[W \max_k X_k] \le \varepsilon \sqrt{2 \log(K / \varepsilon)}$,
  $\mathbb{E}[W (-\min_k X_k)] \le \varepsilon \sqrt{2 \log(K / \varepsilon)}$, and
  $\mathbb{E}[W (\max_k X_k - \min_k X_k)] \le 2\varepsilon \sqrt{2 \log(K / \varepsilon)}$.
- `Papers.«arxiv-2302.03319».InformedTSGaussianModel`: full generative model bundling prior
  $\theta \sim \mathcal{N}(0, I_K)$, expert knowledge $\vartheta - \theta \sim
  \mathcal{N}(0, \lambda^{-2} I_K)$, conditionally i.i.d. softmax demonstrations $\bar{A}_n$,
  i.i.d. offline reward noise, and sequential Thompson Sampling actions $A_t$ (conditional
  independence + probability matching) and online reward noise.
- `Papers.«arxiv-2302.03319».itsHistoryWeight`,
  `Papers.«arxiv-2302.03319».itsPosteriorMeasure`, and
  `Papers.«arxiv-2302.03319».itsPosteriorKernel`: unnormalized iTS joint weight and normalized
  posterior Markov kernel on histories $\mathcal{D}_k$.

## Axioms

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal Real
open MeasureTheory ProbabilityTheory

section WeightedGaussianExtrema

private lemma integrable_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) : Integrable X P :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp
    (hX.map_eq ▸ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

private lemma integrable_exp_mul_of_hasLaw_gaussian {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal μ v) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
  (integrable_map_measure (measurable_const.mul measurable_id).exp.aestronglyMeasurable
    hX.aemeasurable).mp (hX.map_eq ▸ integrable_exp_mul_gaussianReal t)

private lemma integrable_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma aestronglyMeasurable_finset_sup'_local {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hcons : (s.cons a ha).Nonempty := ⟨a, Finset.mem_cons_self a s⟩
    rw [show (fun ω ↦ (s.cons a ha).sup' hcons fun i ↦ f i ω) =
        fun ω ↦ (f a ω + (s.sup' hs fun i ↦ f i ω) +
          ‖f a ω - (s.sup' hs fun i ↦ f i ω)‖) * (2 : ℝ)⁻¹ by
          ext ω; rw [Finset.sup'_cons, Real.norm_eq_abs]
          change max (f a ω) (s.sup' hs fun i ↦ f i ω) = _
          rw [max_def]; split_ifs with h
          · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
          · rw [abs_of_pos (sub_pos.mpr (not_le.mp h))]; ring]
    have ha' := hf a (Finset.mem_cons_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    exact ((ha'.add ih').add (ha'.sub ih').norm).mul_const (2 : ℝ)⁻¹

private lemma integrable_finset_sup'_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  refine Integrable.mono' (integrable_finset_sum_local s fun i hi ↦ (hf i hi).norm)
    (aestronglyMeasurable_finset_sup'_local s hs fun i hi ↦ (hf i hi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨k₀, hk₀s, hk₀⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i ω)
  rw [Real.norm_eq_abs, hk₀]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i ω)) hk₀s

/-- Monotonicity of $w \mapsto w \sqrt{2 \log(K / w)}$ on $(0, 1]$ when $K \ge 2$. -/
theorem mul_sqrt_two_log_div_mono {K : ℕ} (hK : 2 ≤ K) {w ε : ℝ}
    (hw : 0 < w) (hwε : w ≤ ε) (hε1 : ε ≤ 1) :
    w * Real.sqrt (2 * Real.log ((K : ℝ) / w)) ≤
      ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  have hε_pos : 0 < ε := hw.trans_le hwε
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
  have hKε : (2 : ℝ) ≤ (K : ℝ) / ε := by
    rw [le_div_iff₀ hε_pos]
    nlinarith
  have hKw : (2 : ℝ) ≤ (K : ℝ) / w := by
    rw [le_div_iff₀ hw]
    nlinarith [hwε.trans hε1]
  have hlogKε_nn : 0 ≤ Real.log ((K : ℝ) / ε) := Real.log_nonneg (by linarith)
  have hlogKw_nn : 0 ≤ Real.log ((K : ℝ) / w) := Real.log_nonneg (by linarith)
  have hlog2 : 1 ≤ 2 * Real.log 2 := by
    have hexp4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    have hlog_le := Real.log_le_log (Real.exp_pos 1) hexp4
    rw [Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at hlog_le
    simpa using hlog_le
  have hlog_diff :
      Real.log ((K : ℝ) / w) = Real.log ((K : ℝ) / ε) + Real.log (ε / w) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp [hε_pos.ne', hw.ne']
  have hlog_sub : Real.log (ε / w) ≤ ε / w - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hε_pos hw)
  have hw2_log : w ^ 2 * Real.log (ε / w) ≤ w * (ε - w) := by
    calc w ^ 2 * Real.log (ε / w)
        ≤ w ^ 2 * (ε / w - 1) := mul_le_mul_of_nonneg_left hlog_sub (sq_nonneg w)
      _ = w * (ε - w) := by field_simp [hw.ne']
  have hterm1 : w * (ε - w) ≤ (ε - w) * (ε + w) * Real.log ((K : ℝ) / ε) := by
    have hlog_ge : Real.log 2 ≤ Real.log ((K : ℝ) / ε) :=
      Real.log_le_log zero_lt_two hKε
    calc w * (ε - w)
        = (ε - w) * w * 1 := by ring
      _ ≤ (ε - w) * w * (2 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (by linarith) hw.le)
      _ = (ε - w) * (2 * w) * Real.log 2 := by ring
      _ ≤ (ε - w) * (ε + w) * Real.log ((K : ℝ) / ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) hlog_ge
            (Real.log_nonneg one_le_two) (mul_nonneg (by linarith) (by linarith))
  have hsq_le : w ^ 2 * (2 * Real.log ((K : ℝ) / w)) ≤
      ε ^ 2 * (2 * Real.log ((K : ℝ) / ε)) := by
    rw [hlog_diff]
    nlinarith
  have h1 : w * Real.sqrt (2 * Real.log ((K : ℝ) / w)) =
      Real.sqrt (w ^ 2 * (2 * Real.log ((K : ℝ) / w))) := by
    rw [Real.sqrt_mul (sq_nonneg w), Real.sqrt_sq hw.le]
  have h2 : ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) =
      Real.sqrt (ε ^ 2 * (2 * Real.log ((K : ℝ) / ε))) := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε_pos.le]
  rw [h1, h2]
  exact Real.sqrt_le_sqrt hsq_le

/-- Weighted Gaussian maximum inequality: for $K \ge 2$, standard Gaussian variables
$X_1, \dots, X_K$, and $0 \le W \le 1$ with $\mathbb{E}[W] \le \varepsilon \le 1$,
$$\mathbb{E}\bigl[W \max_{k \in [K]} X_k\bigr] \le \varepsilon \sqrt{2 \log(K / \varepsilon)}.$$ -/
theorem weighted_gaussian_max_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 2 ≤ K)
    (X : Fin K → Ω → ℝ) (hX : ∀ k : Fin K, HasLaw (X k) (gaussianReal 0 1) P)
    (W : Ω → ℝ) (hW_meas : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hW_le : ∫ ω, W ω ∂P ≤ ε) :
    ∫ ω, W ω * (Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
      fun k ↦ X k ω) ∂P ≤
      ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  set M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne fun k ↦ X k ω
  have hW_int : Integrable W P :=
    Integrable.of_bound hW_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (hW0 ω)]; exact hW1 ω)
  have hM_int : Integrable M P :=
    integrable_finset_sup'_local Finset.univ hne fun k _ ↦ integrable_of_hasLaw_gaussian (hX k)
  have hWM_int : Integrable (fun ω ↦ W ω * M ω) P := by
    refine Integrable.mono' hM_int.norm
      (hW_meas.aestronglyMeasurable.mul hM_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
    exact mul_le_of_le_one_left (abs_nonneg (M ω)) (hW1 ω)
  set w := ∫ ω, W ω ∂P
  have hw0 : 0 ≤ w := integral_nonneg hW0
  rcases eq_or_lt_of_le hw0 with hw_eq | hw_pos
  · have hW_ae : W =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg hW0 hW_int).mp hw_eq.symm
    have hWM_ae : (fun ω ↦ W ω * M ω) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hW_ae] with ω hω
      simp [hω]
    rw [integral_congr_ae hWM_ae, integral_zero]
    exact mul_nonneg hε0 (Real.sqrt_nonneg _)
  · have hKw : (2 : ℝ) ≤ (K : ℝ) / w := by
      rw [le_div_iff₀ hw_pos]
      have hK2 : (2 : ℝ) ≤ (K : ℝ) := Nat.ofNat_le_cast.mpr hK
      have hw1 : w ≤ 1 := hW_le.trans hε1
      nlinarith
    have hlog_pos : 0 < Real.log ((K : ℝ) / w) := Real.log_pos (by linarith)
    set t := Real.sqrt (2 * Real.log ((K : ℝ) / w))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log ((K : ℝ) / w) := Real.sq_sqrt (by positivity)
    set m := (∫ ω, W ω * M ω ∂P) / w
    have hm_mul : w * m = ∫ ω, W ω * M ω ∂P := mul_div_cancel₀ _ hw_pos.ne'
    have hexp_k_int : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (t * X k ω)) P :=
      fun k ↦ integrable_exp_mul_of_hasLaw_gaussian (hX k) t
    have hexp_sum_int : Integrable (fun ω ↦ ∑ k : Fin K, Real.exp (t * X k ω)) P :=
      integrable_finset_sum_local Finset.univ fun k _ ↦ hexp_k_int k
    have hlin_int : Integrable (fun ω ↦ W ω * (Real.exp (t * m) * (1 + t * (M ω - m)))) P := by
      have hrew : (fun ω ↦ W ω * (Real.exp (t * m) * (1 + t * (M ω - m)))) =
          fun ω ↦ (Real.exp (t * m) * (1 - t * m)) * W ω +
            (Real.exp (t * m) * t) * (W ω * M ω) := by
        ext ω; ring
      rw [hrew]
      exact (hW_int.const_mul _).add (hWM_int.const_mul _)
    have hlin_eval :
        ∫ ω, W ω * (Real.exp (t * m) * (1 + t * (M ω - m))) ∂P = w * Real.exp (t * m) := by
      have hrew : (fun ω ↦ W ω * (Real.exp (t * m) * (1 + t * (M ω - m)))) =
          fun ω ↦ (Real.exp (t * m) * (1 - t * m)) * W ω +
            (Real.exp (t * m) * t) * (W ω * M ω) := by
        ext ω; ring
      rw [hrew, integral_add (hW_int.const_mul _) (hWM_int.const_mul _),
        integral_const_mul, integral_const_mul, ← hm_mul]
      change (Real.exp (t * m) * (1 - t * m)) * w + (Real.exp (t * m) * t) * (w * m) = _
      ring
    have hpt_le : ∀ ω, W ω * (Real.exp (t * m) * (1 + t * (M ω - m))) ≤
        ∑ k : Fin K, Real.exp (t * X k ω) := fun ω ↦ by
      have htan : Real.exp (t * m) * (1 + t * (M ω - m)) ≤ Real.exp (t * M ω) := by
        calc Real.exp (t * m) * (1 + t * (M ω - m))
            ≤ Real.exp (t * m) * Real.exp (t * (M ω - m)) :=
              mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t * (M ω - m))])
                (Real.exp_pos _).le
          _ = Real.exp (t * m + t * (M ω - m)) := (Real.exp_add _ _).symm
          _ = Real.exp (t * M ω) := by ring_nf
      have h1 : W ω * (Real.exp (t * m) * (1 + t * (M ω - m))) ≤ W ω * Real.exp (t * M ω) :=
        mul_le_mul_of_nonneg_left htan (hW0 ω)
      have h2 : W ω * Real.exp (t * M ω) ≤ Real.exp (t * M ω) :=
        mul_le_of_le_one_left (Real.exp_pos _).le (hW1 ω)
      have h3 : Real.exp (t * M ω) ≤ ∑ k : Fin K, Real.exp (t * X k ω) := by
        obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ X k ω)
        dsimp only [M]; rw [hk₀]
        exact Finset.single_le_sum (f := fun k ↦ Real.exp (t * X k ω))
          (fun k _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k₀)
      exact h1.trans (h2.trans h3)
    have hsum_mgf :
        ∫ ω, (∑ k : Fin K, Real.exp (t * X k ω)) ∂P = (K : ℝ) * Real.exp (t ^ 2 / 2) := by
      rw [integral_finset_sum_local Finset.univ fun k _ ↦ hexp_k_int k]
      have hterm : ∀ k : Fin K, ∫ ω, Real.exp (t * X k ω) ∂P = Real.exp (t ^ 2 / 2) := fun k ↦ by
        have h := mgf_gaussianReal (hX k) t
        rw [mgf] at h
        simpa using h
      simp [hterm]
    have hint_le : w * Real.exp (t * m) ≤ (K : ℝ) * Real.exp (t ^ 2 / 2) := by
      rw [← hlin_eval, ← hsum_mgf]
      exact integral_mono hlin_int hexp_sum_int hpt_le
    have hexp_le : Real.exp (t * m) ≤ ((K : ℝ) / w) * Real.exp (t ^ 2 / 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hw_pos]
      linarith
    have hlog_le : t * m ≤ Real.log ((K : ℝ) / w) + t ^ 2 / 2 := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne',
        Real.log_exp] at h
    have hm_le_t : m ≤ t := by
      have hmul : t * m ≤ t * t := by nlinarith
      exact le_of_mul_le_mul_left hmul ht_pos
    have hwm_le : ∫ ω, W ω * M ω ∂P ≤ w * t := by
      rw [← hm_mul]
      exact mul_le_mul_of_nonneg_left hm_le_t hw_pos.le
    exact hwm_le.trans (mul_sqrt_two_log_div_mono hK hw_pos hW_le hε1)

/-- Weighted Gaussian negative-minimum inequality: under the same hypotheses as
`weighted_gaussian_max_le`,
$$\mathbb{E}\bigl[W (-\min_{k \in [K]} X_k)\bigr] \le
\varepsilon \sqrt{2 \log(K / \varepsilon)}.$$ -/
theorem weighted_gaussian_min_neg_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 2 ≤ K)
    (X : Fin K → Ω → ℝ) (hX : ∀ k : Fin K, HasLaw (X k) (gaussianReal 0 1) P)
    (W : Ω → ℝ) (hW_meas : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hW_le : ∫ ω, W ω ∂P ≤ ε) :
    ∫ ω, W ω * (-(Finset.univ.inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
      fun k ↦ X k ω)) ∂P ≤
      ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hneg_law : ∀ k : Fin K, HasLaw (-X k) (gaussianReal 0 1) P := fun k ↦ by
    simpa using gaussianReal_neg (hX k)
  have hmax := weighted_gaussian_max_le hK (fun k ↦ -X k) hneg_law W hW_meas hW0 hW1 hε0 hε1 hW_le
  have hinf_eq : ∀ ω, -(Finset.univ.inf' hne fun k ↦ X k ω) =
      Finset.univ.sup' hne fun k ↦ (-X k) ω := fun ω ↦ by
    apply le_antisymm
    · rw [neg_le]
      exact Finset.le_inf' hne _ fun k _ ↦
        neg_le.mp (Finset.le_sup' (fun j ↦ (-X j) ω) (Finset.mem_univ k))
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      rw [Pi.neg_apply, neg_le_neg_iff]
      exact Finset.inf'_le (fun j ↦ X j ω) (Finset.mem_univ k)
  simp_rw [hinf_eq]
  exact hmax

/-- Weighted Gaussian reward-range inequality combining `weighted_gaussian_max_le` and
`weighted_gaussian_min_neg_le`:
$$\mathbb{E}\bigl[W (\max_k X_k - \min_k X_k)\bigr] \le
2 \varepsilon \sqrt{2 \log(K / \varepsilon)}.$$ -/
theorem weighted_gaussian_range_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} (hK : 2 ≤ K)
    (X : Fin K → Ω → ℝ) (hX : ∀ k : Fin K, HasLaw (X k) (gaussianReal 0 1) P)
    (W : Ω → ℝ) (hW_meas : Measurable W) (hW0 : ∀ ω, 0 ≤ W ω) (hW1 : ∀ ω, W ω ≤ 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hW_le : ∫ ω, W ω ∂P ≤ ε) :
    ∫ ω, W ω * ((Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        fun k ↦ X k ω) -
      (Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        fun k ↦ X k ω)) ∂P ≤
      2 * ε * Real.sqrt (2 * Real.log ((K : ℝ) / ε)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hX_int : ∀ k : Fin K, Integrable (X k) P := fun k ↦ integrable_of_hasLaw_gaussian (hX k)
  have hsup_int : Integrable (fun ω ↦ Finset.univ.sup' hne fun k ↦ X k ω) P :=
    integrable_finset_sup'_local Finset.univ hne fun k _ ↦ hX_int k
  have hinf_eq : ∀ ω, -(Finset.univ.inf' hne fun k ↦ X k ω) =
      Finset.univ.sup' hne fun k ↦ (-X k) ω := fun ω ↦ by
    apply le_antisymm
    · rw [neg_le]
      exact Finset.le_inf' hne _ fun k _ ↦
        neg_le.mp (Finset.le_sup' (fun j ↦ (-X j) ω) (Finset.mem_univ k))
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      rw [Pi.neg_apply, neg_le_neg_iff]
      exact Finset.inf'_le (fun j ↦ X j ω) (Finset.mem_univ k)
  have hinf_neg_int : Integrable (fun ω ↦ -(Finset.univ.inf' hne fun k ↦ X k ω)) P :=
    (integrable_finset_sup'_local Finset.univ hne fun k _ ↦ (hX_int k).neg).congr
      (Filter.Eventually.of_forall fun ω ↦ (hinf_eq ω).symm)
  have hmul_int : ∀ (f : Ω → ℝ), Integrable f P → Integrable (fun ω ↦ W ω * f ω) P :=
    fun f hf ↦ Integrable.mono' hf.norm
      (hW_meas.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW0 ω)]
        exact mul_le_of_le_one_left (abs_nonneg (f ω)) (hW1 ω))
  have hrew : (fun ω ↦ W ω * ((Finset.univ.sup' hne fun k ↦ X k ω) -
      Finset.univ.inf' hne fun k ↦ X k ω)) =
      fun ω ↦ W ω * (Finset.univ.sup' hne fun k ↦ X k ω) +
        W ω * (-(Finset.univ.inf' hne fun k ↦ X k ω)) := by
    ext ω; ring
  rw [hrew, integral_add (hmul_int _ hsup_int) (hmul_int _ hinf_neg_int)]
  have h1 := weighted_gaussian_max_le hK X hX W hW_meas hW0 hW1 hε0 hε1 hW_le
  have h2 := weighted_gaussian_min_neg_le hK X hX W hW_meas hW0 hW1 hε0 hε1 hW_le
  linarith

end WeightedGaussianExtrema

section ModelDefinition

/-- Complete probabilistic generative model for Informed Thompson Sampling (iTS) on a $K$-armed
Gaussian bandit (`setting.tex`, `algorithm.tex`, `theory.tex` §4.3) with prior
$\theta \sim \mathcal{N}(0, I_K)$, latent expert knowledge $\vartheta - \theta \sim
\mathcal{N}(0, \lambda^{-2} I_K)$, $N$ conditionally i.i.d. softmax offline demonstrations, and
$T$ sequential Thompson Sampling rounds. -/
structure InformedTSGaussianModel (K N T : ℕ) (β lam : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] where
  hK : 1 ≤ K
  hlam : 0 < lam
  hΩ_std : StandardBorelSpace Ω := by infer_instance
  /-- True bandit parameter vector $\theta \sim \mathcal{N}(0, I_K)$. -/
  θ : Ω → EuclideanSpace ℝ (Fin K)
  hθ_meas : Measurable θ
  /-- Expert parameter vector $\vartheta = \theta + \delta$. -/
  ϑ : Ω → EuclideanSpace ℝ (Fin K)
  hϑ_meas : Measurable ϑ
  /-- Measurable optimal-arm selector $a^*(\theta) \in \arg\max_a \theta_a$. -/
  optArmFn : EuclideanSpace ℝ (Fin K) → Fin K
  hopt_meas : Measurable optArmFn
  hopt : IsOptimalArm (stdBasisArm K) θ (fun ω ↦ optArmFn (θ ω))
  /-- Offline demonstration actions $\tilde{A}_1, \dots, \tilde{A}_N$. -/
  demoActions : Fin N → Ω → Fin K
  hdemo_meas : ∀ n : Fin N, Measurable (demoActions n)
  /-- Offline demonstration rewards $\tilde{R}_1, \dots, \tilde{R}_N$. -/
  demoRewards : Fin N → Ω → ℝ
  hdemo_rew_meas : ∀ n : Fin N, Measurable (demoRewards n)
  /-- Online Thompson Sampling actions $A_0, \dots, A_{T-1}$. -/
  act : Fin T → Ω → Fin K
  hact_meas : ∀ t : Fin T, Measurable (act t)
  /-- Online observed rewards $R_0, \dots, R_{T-1}$. -/
  rew : Fin T → Ω → ℝ
  hrew_meas : ∀ t : Fin T, Measurable (rew t)
  hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P
  hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P
  hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P
  hϑ_diff_law : ∀ i : Fin K,
    HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P
  hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P
  hdemo_cond : ∀ (E : Set (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K))),
    MeasurableSet E → ∀ (a : Fin N → Fin K),
      P.real {ω | (θ ω, ϑ ω) ∈ E ∧ ∀ n : Fin N, demoActions n ω = a n} =
        ∫ ω in (fun ω ↦ (θ ω, ϑ ω)) ⁻¹' E,
          ∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (a n) ∂P
  hdemo_noise_law : HasLaw (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω))
    (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) P
  hdemo_noise_indep : IndepFun (fun ω ↦ (θ ω, ϑ ω, fun n ↦ demoActions n ω))
    (fun ω n ↦ demoRewards n ω - (θ ω).ofLp (demoActions n ω)) P
  hact_cond_indep : ∀ t : Fin T,
    have := hΩ_std
    (fun ω ↦ (θ ω, ϑ ω, optArmFn (θ ω))) ⟂ᵢ[
      historyWithOffline (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt),
      measurable_historyWithOffline
        ((Measurable.of_eval hdemo_meas).prodMk (Measurable.of_eval hdemo_rew_meas))
        (fun s ↦ (hact_meas s).prodMk (hrew_meas s)) t.val (le_of_lt t.isLt); P]
      (act t)
  hprob_match : ∀ t : Fin T,
    let _ : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    condDistrib (act t)
      (historyWithOffline (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt))
      P =ᵐ[P.map (historyWithOffline
        (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt))]
      condDistrib (fun ω ↦ optArmFn (θ ω))
        (historyWithOffline (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
          (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt))
        P
  honline_noise_law : ∀ t : Fin T,
    HasLaw (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) (gaussianReal 0 1) P
  honline_noise_indep : ∀ t : Fin T,
    IndepFun
      (fun ω ↦ (historyWithOffline
        (fun ω ↦ (fun n ↦ demoActions n ω, fun n ↦ demoRewards n ω))
        (fun s ω ↦ (act s ω, rew s ω)) t.val (le_of_lt t.isLt) ω,
        θ ω, ϑ ω, optArmFn (θ ω), act t ω))
      (fun ω ↦ rew t ω - (θ ω).ofLp (act t ω)) P

namespace InformedTSGaussianModel

variable {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Combined offline-plus-online history $H_k = (\mathcal{D}_0, (A_s, R_s)_{s < k})$ up to
round $k \le T$. -/
@[expose] def history (M : InformedTSGaussianModel K N T β lam P) (k : ℕ) (hk : k ≤ T) (ω : Ω) :
    ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) :=
  historyWithOffline (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
    (fun s ω ↦ (M.act s ω, M.rew s ω)) k hk ω

lemma history_def (M : InformedTSGaussianModel K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    M.history k hk = historyWithOffline
      (fun ω ↦ (fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω))
      (fun s ω ↦ (M.act s ω, M.rew s ω)) k hk := rfl

@[simp]
lemma history_apply (M : InformedTSGaussianModel K N T β lam P) (k : ℕ) (hk : k ≤ T) (ω : Ω) :
    M.history k hk ω =
      ((fun n ↦ M.demoActions n ω, fun n ↦ M.demoRewards n ω),
        fun j : Fin k ↦ (M.act ⟨j.val, j.isLt.trans_le hk⟩ ω,
          M.rew ⟨j.val, j.isLt.trans_le hk⟩ ω)) := by
  simp [history_def, historyWithOffline_def]

@[fun_prop]
lemma measurable_history (M : InformedTSGaussianModel K N T β lam P) (k : ℕ) (hk : k ≤ T) :
    Measurable (M.history k hk) := by
  rw [history_def]
  exact measurable_historyWithOffline
    ((Measurable.of_eval M.hdemo_meas).prodMk (Measurable.of_eval M.hdemo_rew_meas))
    (fun s ↦ (M.hact_meas s).prodMk (M.hrew_meas s)) k hk

/-- Offline demonstration reward noise $\bar{\eta}_n = \bar{R}_n - \theta_{\bar{A}_n}$. -/
@[expose] def demoNoise (M : InformedTSGaussianModel K N T β lam P) (n : Fin N) (ω : Ω) : ℝ :=
  M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω)

lemma demoNoise_def (M : InformedTSGaussianModel K N T β lam P) (n : Fin N) :
    M.demoNoise n = fun ω ↦ M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω) := rfl

@[simp]
lemma demoNoise_apply (M : InformedTSGaussianModel K N T β lam P) (n : Fin N) (ω : Ω) :
    M.demoNoise n ω = M.demoRewards n ω - (M.θ ω).ofLp (M.demoActions n ω) := rfl

/-- Online reward noise $\eta_t = R_t - \theta_{A_t}$. -/
@[expose] def onlineNoise (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) (ω : Ω) : ℝ :=
  M.rew t ω - (M.θ ω).ofLp (M.act t ω)

lemma onlineNoise_def (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) :
    M.onlineNoise t = fun ω ↦ M.rew t ω - (M.θ ω).ofLp (M.act t ω) := rfl

@[simp]
lemma onlineNoise_apply (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) (ω : Ω) :
    M.onlineNoise t ω = M.rew t ω - (M.θ ω).ofLp (M.act t ω) := rfl

lemma act_condIndepFun (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) :
    have := M.hΩ_std
    (fun ω ↦ (M.θ ω, M.ϑ ω, M.optArmFn (M.θ ω))) ⟂ᵢ[
      M.history t.val (le_of_lt t.isLt), M.measurable_history t.val (le_of_lt t.isLt); P]
      M.act t :=
  M.hact_cond_indep t

lemma prob_match_ae (M : InformedTSGaussianModel K N T β lam P) (t : Fin T) :
    let _ : Nonempty (Fin K) := ⟨⟨0, M.hK⟩⟩
    condDistrib (M.act t) (M.history t.val (le_of_lt t.isLt)) P =ᵐ[
        P.map (M.history t.val (le_of_lt t.isLt))]
      condDistrib (fun ω ↦ M.optArmFn (M.θ ω)) (M.history t.val (le_of_lt t.isLt)) P :=
  M.hprob_match t

end InformedTSGaussianModel

end ModelDefinition

section PosteriorDisintegration

/-- Coordinate projection `θ ↦ θ.ofLp k` on `EuclideanSpace ℝ (Fin K)` is measurable. -/
lemma measurable_euc_ofLp_local {K : ℕ} (k : Fin K) :
    Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦ θ.ofLp k) :=
  (PiLp.continuous_apply 2 (fun _ : Fin K ↦ ℝ) k).measurable

lemma measurable_euc_apply_action {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {θ : Ω → EuclideanSpace ℝ (Fin K)} (hθ : Measurable θ)
    {a : Ω → Fin K} (ha : Measurable a) :
    Measurable (fun ω ↦ (θ ω).ofLp (a ω)) := by
  have hrew : (fun ω ↦ (θ ω).ofLp (a ω)) =
      fun ω ↦ ∑ i : Fin K, if a ω = i then (θ ω).ofLp i else 0 := by
    ext ω; simp
  rw [hrew]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    Measurable.ite (ha (measurableSet_singleton i)) ((measurable_euc_ofLp_local i).comp hθ)
      measurable_const

private lemma measurable_prod_fintype_left {D α β : Type*} [Finite D] [MeasurableSpace D]
    [MeasurableSingletonClass D] [MeasurableSpace α] [MeasurableSpace β]
    {f : D → α → β} (hf : ∀ d : D, Measurable (f d)) :
    Measurable (fun p : D × α ↦ f p.1 p.2) := by
  classical
  intro s hs
  have hrew : (fun p : D × α ↦ f p.1 p.2) ⁻¹' s =
      ⋃ d : D, ({d} : Set D) ×ˢ ((f d) ⁻¹' s) := by
    ext ⟨d, x⟩; simp
  rw [hrew]
  exact MeasurableSet.iUnion fun d ↦
    (measurableSet_singleton d).prod ((hf d) hs)

/-- Unnormalized iTS joint weight function on `(history_k, θ)`-space. -/
@[expose] noncomputable def itsHistoryWeight {K N k : ℕ} (β lam : ℝ)
    (h : ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ))
    (θ : EuclideanSpace ℝ (Fin K)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
    itsPosteriorLikelihoodFactor β lam h.1.1 h.1.2
      (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2) θ

lemma itsHistoryWeight_def {K N k : ℕ} (β lam : ℝ)
    (h : ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ))
    (θ : EuclideanSpace ℝ (Fin K)) :
    itsHistoryWeight β lam h θ =
      ENNReal.ofReal (Real.exp (-‖θ‖ ^ 2 / 2)) *
        itsPosteriorLikelihoodFactor β lam h.1.1 h.1.2
          (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2) θ := rfl

lemma measurable_itsHistoryWeight {K N k : ℕ} (β lam : ℝ) :
    Measurable (Function.uncurry (@itsHistoryWeight K N k β lam)) := by
  have hprior : Measurable (fun p :
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal (Real.exp (-‖p.2‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((((continuous_norm.pow 2).neg).div_const 2).measurable.comp measurable_snd))
  have hker : Measurable (fun q : (EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K)) ↦
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖q.2 - q.1‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp
        ((continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const
          2).measurable)
  let margFn : (Fin N → Fin K) × EuclideanSpace ℝ (Fin K) → ℝ≥0∞ := fun p ↦
    ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
      ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - p.2‖ ^ 2 / 2)) *
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (p.1 n)) ∂volume
  have hmarg : Measurable margFn := by
    refine measurable_prod_fintype_left (D := Fin N → Fin K) (α := EuclideanSpace ℝ (Fin K))
      (f := fun dA θ ↦ ∫⁻ ϑ : EuclideanSpace ℝ (Fin K),
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖ϑ - θ‖ ^ 2 / 2)) *
          ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n)) ∂volume)
      fun dA ↦ ?_
    have hsoft : Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (∏ n : Fin N, softmaxExpertProb β (stdBasisArm K) ϑ (dA n))) := by
      refine ENNReal.continuous_ofReal.measurable.comp
        (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
      simp_rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
      refine (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_euc_ofLp_local (dA n)))).div ?_
      exact Finset.measurable_sum Finset.univ fun b _ ↦
        Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_euc_ofLp_local b))
    exact (hker.mul (hsoft.comp measurable_snd)).lintegral_prod_right'
  have hdemo_rew : Measurable (fun p :
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal
        (∏ n : Fin N, Real.exp (-(p.1.1.2 n - p.2.ofLp (p.1.1.1 n)) ^ 2 / 2))) := by
    refine ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun n _ ↦ ?_)
    have hact_n : Measurable (fun p :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
        p.1.1.1 n) :=
      (measurable_pi_apply n).comp measurable_fst.fst.fst
    have hrew_n : Measurable (fun p :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
        p.1.1.2 n) :=
      (measurable_pi_apply n).comp measurable_fst.fst.snd
    exact Real.continuous_exp.measurable.comp
      (((hrew_n.sub (measurable_euc_apply_action measurable_snd hact_n)).pow_const
        2).neg.div_const 2)
  have honl_rew : Measurable (fun p :
      (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal
        (∏ τ : Fin k, Real.exp (-((p.1.2 τ).2 - p.2.ofLp (p.1.2 τ).1) ^ 2 / 2))) := by
    refine ENNReal.continuous_ofReal.measurable.comp
      (Finset.measurable_prod Finset.univ fun τ _ ↦ ?_)
    have hact_τ : Measurable (fun p :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
        (p.1.2 τ).1) :=
      measurable_fst.comp ((measurable_pi_apply τ).comp measurable_fst.snd)
    have hrew_τ : Measurable (fun p :
        (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) × EuclideanSpace ℝ (Fin K) ↦
        (p.1.2 τ).2) :=
      measurable_snd.comp ((measurable_pi_apply τ).comp measurable_fst.snd)
    exact Real.continuous_exp.measurable.comp
      (((hrew_τ.sub (measurable_euc_apply_action measurable_snd hact_τ)).pow_const
        2).neg.div_const 2)
  have heq : Function.uncurry (@itsHistoryWeight K N k β lam) = fun p ↦
      ENNReal.ofReal (Real.exp (-‖p.2‖ ^ 2 / 2)) *
        ((margFn (p.1.1.1, p.2)) *
          ENNReal.ofReal
            (∏ n : Fin N, Real.exp (-(p.1.1.2 n - p.2.ofLp (p.1.1.1 n)) ^ 2 / 2)) *
          ENNReal.ofReal
            (∏ τ : Fin k, Real.exp (-((p.1.2 τ).2 - p.2.ofLp (p.1.2 τ).1) ^ 2 / 2))) := by
    ext p
    simp [Function.uncurry, itsHistoryWeight, itsPosteriorLikelihoodFactor_def, margFn]
  rw [heq]
  exact hprior.mul (((hmarg.comp (measurable_fst.fst.fst.prodMk measurable_snd)).mul
    hdemo_rew).mul honl_rew)

/-- Markov kernel evaluating `itsPosteriorMeasure` on a history
$h = (\mathcal{D}_0, (A_s, R_s)_{s < k})$. -/
noncomputable def itsPosteriorKernel {K N k : ℕ} (β lam : ℝ) :
    Kernel (((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ))
      (EuclideanSpace ℝ (Fin K)) where
  toFun h := itsPosteriorMeasure β lam h.1.1 h.1.2 (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2)
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    have hw := measurable_itsHistoryWeight (K := K) (N := N) (k := k) β lam
    have hZ : Measurable (fun h :
        ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) ↦
        ∫⁻ θ : EuclideanSpace ℝ (Fin K), itsHistoryWeight β lam h θ ∂volume) :=
      hw.lintegral_prod_right'
    have hnum : Measurable (fun h :
        ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) ↦
        ∫⁻ θ : EuclideanSpace ℝ (Fin K),
          (Set.univ ×ˢ s).indicator (Function.uncurry (@itsHistoryWeight K N k β lam)) (h, θ)
          ∂volume) :=
      (hw.indicator (MeasurableSet.univ.prod hs)).lintegral_prod_right'
    have hrew : (fun h :
        ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ) ↦
        itsPosteriorMeasure β lam h.1.1 h.1.2 (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2) s) =
        fun h ↦ (∫⁻ θ, itsHistoryWeight β lam h θ ∂volume)⁻¹ *
          ∫⁻ θ, (Set.univ ×ˢ s).indicator (Function.uncurry (@itsHistoryWeight K N k β lam))
            (h, θ) ∂volume := by
      ext h
      rw [itsPosteriorMeasure_def, smul_apply, smul_eq_mul, withDensity_apply _ hs]
      have hind : ∫⁻ θ in s, itsHistoryWeight β lam h θ ∂volume =
          ∫⁻ θ, (Set.univ ×ˢ s).indicator (Function.uncurry (@itsHistoryWeight K N k β lam))
            (h, θ) ∂volume := by
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun θ ↦ ?_
        by_cases hθ : θ ∈ s <;> simp [hθ, itsHistoryWeight]
      rw [← hind]
      rfl
    rw [hrew]
    exact hZ.inv.mul hnum

lemma itsPosteriorKernel_apply {K N k : ℕ} (β lam : ℝ)
    (h : ((Fin N → Fin K) × (Fin N → ℝ)) × (Fin k → Fin K × ℝ)) :
    itsPosteriorKernel β lam h =
      itsPosteriorMeasure β lam h.1.1 h.1.2 (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2) := by
  rfl

lemma isMarkovKernel_itsPosteriorKernel {K N k : ℕ} (β : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    IsMarkovKernel (itsPosteriorKernel (K := K) (N := N) (k := k) β lam) :=
  ⟨fun h ↦ isProbabilityMeasure_itsPosteriorMeasure β hlam h.1.1 h.1.2
    (fun s ↦ (h.2 s).1) (fun s ↦ (h.2 s).2)⟩

private lemma map_withDensity_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (e : α ≃ᵐ β) (he : μ.map e = ν)
    {f : α → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun b ↦ f (e.symm b)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage e.measurable),
    ← lintegral_indicator hs, ← he,
    lintegral_map (f := s.indicator fun b ↦ f (e.symm b))
      ((hf.comp e.symm.measurable).indicator hs) e.measurable]
  refine lintegral_congr fun a ↦ ?_
  by_cases ha : e a ∈ s <;> simp [ha]

private lemma prod_withDensity_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν]
    {f : α → ℝ≥0∞} {g : β → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    [SFinite (ν.withDensity g)] :
    (μ.withDensity f).prod (ν.withDensity g) =
      (μ.prod ν).withDensity (fun p ↦ f p.1 * g p.2) := by
  ext s hs
  rw [Measure.prod_apply hs, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hprod : ∫⁻ p : α × β, s.indicator (fun p ↦ f p.1 * g p.2) p ∂μ.prod ν =
      ∫⁻ x : α, ∫⁻ y : β, s.indicator (fun p ↦ f p.1 * g p.2) (x, y) ∂ν ∂μ :=
    lintegral_prod _
      (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).indicator hs).aemeasurable
  rw [hprod, lintegral_withDensity_eq_lintegral_mul μ hf (measurable_measure_prodMk_left hs)]
  refine lintegral_congr fun a ↦ ?_
  dsimp only [Pi.mul_apply]
  rw [withDensity_apply _ (measurable_prodMk_left hs),
    ← lintegral_indicator (measurable_prodMk_left hs),
    ← lintegral_const_mul _ (hg.indicator (measurable_prodMk_left hs))]
  refine lintegral_congr fun b ↦ ?_
  by_cases hab : (a, b) ∈ s <;> simp [hab]

lemma pi_withDensity_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, SigmaFinite (μ i)]
    {f : ∀ i, α i → ℝ≥0∞} (hf : ∀ i, Measurable (f i))
    [∀ i, SigmaFinite ((μ i).withDensity (f i))] :
    Measure.pi (fun i ↦ (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i)) := by
  refine Measure.pi_eq (μ := fun i ↦ (μ i).withDensity (f i))
    (μ' := (Measure.pi μ).withDensity (fun x ↦ ∏ i, f i (x i))) fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : ∀ i, α i ↦ ∏ i, f i (x i)) =
      fun x ↦ ∏ i : ι, (s i).indicator (f i) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [Set.indicator_of_mem (hx i trivial)]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (f := fun j ↦ (s j).indicator (f j) (x j))
        (Finset.mem_univ i) (Set.indicator_of_notMem hi (f i))).symm
  rw [hind, TauCeti.lintegral_fintype_prod_eq_prod μ fun i ↦ (hf i).indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

lemma compProd_eq_of_density_factor {α Ω : Type*}
    [MeasurableSpace α] [MeasurableSpace Ω]
    (ν : Measure α) (mΩ : Measure Ω) [SFinite mΩ]
    (c : α → ℝ≥0∞) (hc : Measurable c)
    (w : α → Ω → ℝ≥0∞) (hw : Measurable (Function.uncurry w))
    (hZ_pos : ∀ x, 0 < ∫⁻ θ, w x θ ∂mΩ)
    (hZ_top : ∀ x, ∫⁻ θ, w x θ ∂mΩ ≠ ⊤)
    (κ : Kernel α Ω)
    (hκ : ∀ x (s : Set Ω), MeasurableSet s →
      κ x s = (∫⁻ θ, w x θ ∂mΩ)⁻¹ * ∫⁻ θ in s, w x θ ∂mΩ)
    (hκ_markov : IsMarkovKernel κ)
    (ρ : Measure (α × Ω)) [IsFiniteMeasure ρ]
    (hρ : ∀ s : Set (α × Ω), MeasurableSet s →
      ρ s = ∫⁻ x, c x * ∫⁻ θ, (Prod.mk x ⁻¹' s).indicator (w x) θ ∂mΩ ∂ν) :
    ρ = ρ.fst ⊗ₘ κ := by
  have hZ_meas : Measurable (fun x ↦ ∫⁻ θ, w x θ ∂mΩ) := hw.lintegral_prod_right'
  have hfst : ρ.fst = ν.withDensity (fun x ↦ c x * ∫⁻ θ, w x θ ∂mΩ) := by
    ext T hT
    rw [Measure.fst_apply hT, hρ _ (hT.preimage measurable_fst), withDensity_apply _ hT,
      ← lintegral_indicator hT]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ T
    · have hpre : (Prod.mk x ⁻¹' (Prod.fst ⁻¹' T) : Set Ω) = Set.univ := by ext y; simp [hx]
      simp [Set.indicator_of_mem hx, hpre]
    · have hpre : (Prod.mk x ⁻¹' (Prod.fst ⁻¹' T) : Set Ω) = ∅ := by ext y; simp [hx]
      simp [Set.indicator_of_notMem hx, hpre]
  ext s hs
  rw [hρ s hs, Measure.compProd_apply hs, hfst]
  have hmul_int : ∫⁻ a : α, κ a (Prod.mk a ⁻¹' s) ∂(ν.withDensity (fun x ↦ c x * ∫⁻ θ, w x θ ∂mΩ)) =
      ∫⁻ x : α, (c x * ∫⁻ θ, w x θ ∂mΩ) * κ x (Prod.mk x ⁻¹' s) ∂ν := by
    have h := lintegral_withDensity_eq_lintegral_mul ν (hc.mul hZ_meas)
      (Kernel.measurable_kernel_prodMk_left (κ := κ) hs)
    exact h
  rw [hmul_int]
  refine lintegral_congr fun x ↦ ?_
  rw [hκ x (Prod.mk x ⁻¹' s) (measurable_prodMk_left hs), ← lintegral_indicator
    (measurable_prodMk_left hs)]
  calc c x * (∫⁻ θ, (Prod.mk x ⁻¹' s).indicator (w x) θ ∂mΩ)
      = c x * (1 * ∫⁻ θ, (Prod.mk x ⁻¹' s).indicator (w x) θ ∂mΩ) := by rw [one_mul]
    _ = c x * ((∫⁻ θ, w x θ ∂mΩ) * (∫⁻ θ, w x θ ∂mΩ)⁻¹ *
          ∫⁻ θ, (Prod.mk x ⁻¹' s).indicator (w x) θ ∂mΩ) := by
        rw [ENNReal.mul_inv_cancel (hZ_pos x).ne' (hZ_top x)]
    _ = c x * (∫⁻ θ, w x θ ∂mΩ) *
          ((∫⁻ θ, w x θ ∂mΩ)⁻¹ * ∫⁻ θ, (Prod.mk x ⁻¹' s).indicator (w x) θ ∂mΩ) := by ring

private lemma gaussian_pi_euclidean_density (K : ℕ) {v : ℝ≥0} (hv : v ≠ 0) :
    (Measure.pi fun _ : Fin K ↦ gaussianReal 0 v).map (WithLp.toLp 2) =
      (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun θ ↦ ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹ ^ K *
          Real.exp (-‖θ‖ ^ 2 / (2 * (v : ℝ))))) := by
  let instSF : ∀ i : Fin K, SigmaFinite ((fun _ : Fin K ↦ (volume : Measure ℝ).withDensity
      (gaussianPDF 0 v)) i) :=
    fun _ ↦ SigmaFinite.withDensity_of_ne_top' (fun _ ↦ ENNReal.coe_ne_top)
  have hpi : (Measure.pi fun _ : Fin K ↦ gaussianReal 0 v) =
      (volume : Measure (Fin K → ℝ)).withDensity
        (fun x ↦ ∏ i : Fin K, gaussianPDF 0 v (x i)) := by
    have hrew : (fun _ : Fin K ↦ gaussianReal 0 v) =
        fun _ : Fin K ↦ (volume : Measure ℝ).withDensity (gaussianPDF 0 v) := by
      ext1 _; rw [gaussianReal_of_var_ne_zero 0 hv]
    rw [hrew]
    exact @pi_withDensity_eq (Fin K) _ (fun _ ↦ ℝ) _ (fun _ ↦ volume) _
      (fun _ ↦ gaussianPDF 0 v) (fun _ ↦ measurable_gaussianPDF 0 v) instSF
  let e : (Fin K → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin K) := MeasurableEquiv.toLp 2 (Fin K → ℝ)
  have he_mp : ((volume : Measure (Fin K → ℝ)).map e) =
      (volume : Measure (EuclideanSpace ℝ (Fin K))) :=
    (PiLp.volume_preserving_toLp (Fin K)).map_eq
  have hmeas_prod : Measurable (fun x : Fin K → ℝ ↦ ∏ i : Fin K, gaussianPDF 0 v (x i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_gaussianPDF 0 v).comp (measurable_pi_apply i)
  rw [hpi]
  change ((volume : Measure (Fin K → ℝ)).withDensity
    (fun x ↦ ∏ i : Fin K, gaussianPDF 0 v (x i))).map e = _
  rw [map_withDensity_equiv e he_mp hmeas_prod]
  congr 1
  ext θ
  change ∏ i : Fin K, gaussianPDF 0 v (θ.ofLp i) = _
  simp only [gaussianPDF_def, gaussianPDFReal_def, sub_zero]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ by positivity)]
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, EuclideanSpace.norm_sq_eq]
  congr 2
  rw [← Finset.sum_div]
  simp [Real.norm_eq_abs, sq_abs, Finset.sum_neg_distrib]

lemma map_theta_eq_withDensity_of_laws {K : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (θ : Ω → EuclideanSpace ℝ (Fin K))
    (hθ_meas : Measurable θ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P) :
    P.map θ = (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * Real.exp (-‖θ‖ ^ 2 / 2))) := by
  have hpi : P.map (fun ω i ↦ (θ ω).ofLp i) = Measure.pi fun _ : Fin K ↦ gaussianReal 0 1 := by
    rw [hθ_indep.map_fun_eq_pi_map (fun i ↦ (hθ_law i).aemeasurable)]
    refine congrArg Measure.pi (funext fun i ↦ (hθ_law i).map_eq)
  have hθ_eq : θ = (fun x : Fin K → ℝ ↦ WithLp.toLp 2 x) ∘
      (fun ω (i : Fin K) ↦ (θ ω).ofLp i) := by
    ext ω i; rfl
  rw [hθ_eq, ← Measure.map_map (f := fun ω (i : Fin K) ↦ (θ ω).ofLp i)
    (g := fun x : Fin K → ℝ ↦ WithLp.toLp 2 x)
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable
    (Measurable.of_eval fun i ↦ (measurable_euc_ofLp_local i).comp hθ_meas), hpi]
  simpa using gaussian_pi_euclidean_density K (v := 1) one_ne_zero

lemma map_theta_eq_withDensity {K N T : ℕ} {β lam : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (M : InformedTSGaussianModel K N T β lam P) :
    P.map M.θ = (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
      (fun θ ↦ ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * Real.exp (-‖θ‖ ^ 2 / 2))) :=
  map_theta_eq_withDensity_of_laws M.θ M.hθ_meas M.hθ_law M.hθ_indep

lemma map_theta_diff_eq_withDensity_of_laws {K : ℕ} {lam : ℝ} (hlam : 0 < lam) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (hϑ_diff_law : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P)
    (hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P) :
    P.map (fun ω ↦ ϑ ω - θ ω) =
      (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun δ ↦ ENNReal.ofReal ((√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K *
          Real.exp (-lam ^ 2 * ‖δ‖ ^ 2 / 2))) := by
  let vLam : ℝ≥0 := ⟨1 / lam ^ 2, by positivity⟩
  have hvLam : vLam ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact ne_of_gt (div_pos one_pos (sq_pos_of_pos hlam))
  have hpi : P.map (fun ω i ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) =
      Measure.pi fun _ : Fin K ↦ gaussianReal 0 vLam := by
    rw [hϑ_diff_iIndep.map_fun_eq_pi_map (fun i ↦ (hϑ_diff_law i).aemeasurable)]
    refine congrArg Measure.pi (funext fun i ↦ (hϑ_diff_law i).map_eq)
  have hδ_eq : (fun ω ↦ ϑ ω - θ ω) = (fun x : Fin K → ℝ ↦ WithLp.toLp 2 x) ∘
      (fun ω (i : Fin K) ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) := by
    ext ω i; rfl
  rw [hδ_eq, ← Measure.map_map (f := fun ω (i : Fin K) ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
    (g := fun x : Fin K → ℝ ↦ WithLp.toLp 2 x)
    (PiLp.continuous_toLp 2 (fun _ : Fin K ↦ ℝ)).measurable
    (Measurable.of_eval fun i ↦
      ((measurable_euc_ofLp_local i).comp hϑ_meas).sub
        ((measurable_euc_ofLp_local i).comp hθ_meas)), hpi]
  have hdens := gaussian_pi_euclidean_density K (v := vLam) hvLam
  convert hdens using 4 with δ
  congr 2
  change -lam ^ 2 * ‖δ‖ ^ 2 / 2 = -‖δ‖ ^ 2 / (2 * (1 / lam ^ 2))
  field_simp [hlam.ne']

lemma map_theta_diff_eq_withDensity {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) :
    P.map (fun ω ↦ M.ϑ ω - M.θ ω) =
      (volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun δ ↦ ENNReal.ofReal ((√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K *
          Real.exp (-lam ^ 2 * ‖δ‖ ^ 2 / 2))) :=
  map_theta_diff_eq_withDensity_of_laws M.hlam M.θ M.ϑ M.hθ_meas M.hϑ_meas M.hϑ_diff_law
    M.hϑ_diff_iIndep

lemma map_theta_vartheta_eq_withDensity_of_laws {K : ℕ} {lam : ℝ} (hlam : 0 < lam) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (θ ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ) (hϑ_meas : Measurable ϑ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (hϑ_diff_indep : IndepFun θ (fun ω ↦ ϑ ω - θ ω) P)
    (hϑ_diff_law : ∀ i : Fin K, HasLaw (fun ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i)
      (gaussianReal 0 ⟨1 / lam ^ 2, by positivity⟩) P)
    (hϑ_diff_iIndep : iIndepFun (fun i ω ↦ (ϑ ω).ofLp i - (θ ω).ofLp i) P) :
    let c₀ : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * (√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K)
    P.map (fun ω ↦ (θ ω, ϑ ω)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).prod volume).withDensity
        (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) := by
  intro c₀
  have hind : P.map (fun ω ↦ (θ ω, ϑ ω - θ ω)) =
      (P.map θ).prod (P.map (fun ω ↦ ϑ ω - θ ω)) :=
    (indepFun_iff_map_prod_eq_prod_map_map hθ_meas.aemeasurable
      (hϑ_meas.sub hθ_meas).aemeasurable).mp hϑ_diff_indep
  have hf_meas : Measurable (fun θ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * Real.exp (-‖θ‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        (((continuous_norm.pow 2).neg).div_const 2).measurable))
  have hg_meas : Measurable (fun δ : EuclideanSpace ℝ (Fin K) ↦
      ENNReal.ofReal ((√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K *
        Real.exp (-lam ^ 2 * ‖δ‖ ^ 2 / 2))) :=
    ENNReal.continuous_ofReal.measurable.comp
      (measurable_const.mul (Real.continuous_exp.measurable.comp
        ((measurable_const.mul (continuous_norm.pow 2).measurable).div_const 2)))
  have hprod_meas :
      (P.map θ).prod (P.map (fun ω ↦ ϑ ω - θ ω)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).prod volume).withDensity
        (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2‖ ^ 2 / 2))) := by
    have h1 := map_theta_eq_withDensity_of_laws θ hθ_meas hθ_law hθ_indep
    have h2 := map_theta_diff_eq_withDensity_of_laws hlam θ ϑ hθ_meas hϑ_meas
      hϑ_diff_law hϑ_diff_iIndep
    have hsf : SFinite ((volume : Measure (EuclideanSpace ℝ (Fin K))).withDensity
        (fun δ ↦ ENNReal.ofReal ((√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K *
          Real.exp (-lam ^ 2 * ‖δ‖ ^ 2 / 2)))) := by
      rw [← h2]; infer_instance
    rw [h1, h2, prod_withDensity_eq volume volume hf_meas hg_meas]
    congr 1
    ext p
    dsimp only [c₀]
    rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le, ← ENNReal.ofReal_mul' (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul' (mul_nonneg (pow_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) _)
        (Real.exp_pos _).le)]
    congr 1
    ring
  let φ : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) →
      EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) :=
    fun p ↦ (p.1, p.1 + p.2)
  have hφ_meas : Measurable φ := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have hrew : (fun ω ↦ (θ ω, ϑ ω)) = φ ∘ (fun ω ↦ (θ ω, ϑ ω - θ ω)) := by
    ext ω <;> simp [φ]
  rw [hrew, ← Measure.map_map (f := fun ω ↦ (θ ω, ϑ ω - θ ω)) (g := φ)
    hφ_meas (hθ_meas.prodMk (hϑ_meas.sub hθ_meas)), hind, hprod_meas]
  ext s hs
  rw [Measure.map_apply hφ_meas hs, withDensity_apply _ (hs.preimage hφ_meas),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hφ_meas),
    ← lintegral_indicator hs]
  have hmeas_ind : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      (φ ⁻¹' s).indicator (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2‖ ^ 2 / 2))) p) := by
    refine Measurable.indicator ?_ (hs.preimage hφ_meas)
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((((continuous_norm.pow 2).neg).div_const 2).measurable.comp measurable_fst))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2‖ ^ 2 / 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          (((continuous_const.mul (continuous_norm.pow 2)).div_const 2).measurable.comp
            measurable_snd))
    exact (measurable_const.mul h1).mul h2
  have hmeas_ind2 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
      s.indicator (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) p) := by
    refine Measurable.indicator ?_ hs
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((((continuous_norm.pow 2).neg).div_const 2).measurable.comp measurable_fst))
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin K) × EuclideanSpace ℝ (Fin K) ↦
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) :=
      ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.measurable.comp
          ((continuous_const.mul ((continuous_snd.sub continuous_fst).norm.pow 2)).div_const
            2).measurable)
    exact (measurable_const.mul h1).mul h2
  rw [lintegral_prod _ hmeas_ind.aemeasurable, lintegral_prod _ hmeas_ind2.aemeasurable]
  refine lintegral_congr fun θ ↦ ?_
  have hmp : MeasurePreserving (fun δ : EuclideanSpace ℝ (Fin K) ↦ θ + δ) volume volume :=
    measurePreserving_add_left volume θ
  have hmeas_slice : Measurable (fun ϑ : EuclideanSpace ℝ (Fin K) ↦
      s.indicator (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
        ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) (θ, ϑ)) :=
    hmeas_ind2.comp measurable_prodMk_left
  rw [← hmp.lintegral_comp hmeas_slice]
  refine lintegral_congr fun δ ↦ ?_
  by_cases hmem : (θ, θ + δ) ∈ s
  · have hmem' : (θ, δ) ∈ φ ⁻¹' s := hmem
    simp [φ, hmem', hmem]
  · have hmem' : (θ, δ) ∉ φ ⁻¹' s := hmem
    simp [φ, hmem', hmem]

lemma map_theta_vartheta_eq_withDensity {K N T : ℕ} {β lam : ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (M : InformedTSGaussianModel K N T β lam P) :
    let c₀ : ℝ≥0∞ := ENNReal.ofReal ((√(2 * π))⁻¹ ^ K * (√(2 * π * (1 / lam ^ 2)))⁻¹ ^ K)
    P.map (fun ω ↦ (M.θ ω, M.ϑ ω)) =
      ((volume : Measure (EuclideanSpace ℝ (Fin K))).prod volume).withDensity
        (fun p ↦ c₀ * ENNReal.ofReal (Real.exp (-‖p.1‖ ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp (-lam ^ 2 * ‖p.2 - p.1‖ ^ 2 / 2))) :=
  map_theta_vartheta_eq_withDensity_of_laws M.hlam M.θ M.ϑ M.hθ_meas M.hϑ_meas M.hθ_law
    M.hθ_indep M.hϑ_diff_indep M.hϑ_diff_law M.hϑ_diff_iIndep

end PosteriorDisintegration

end Papers.arxiv_2302_03319
