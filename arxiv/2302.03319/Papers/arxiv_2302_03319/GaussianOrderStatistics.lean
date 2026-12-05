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
public import PaperLib.Probability.Distributions.StdNormal.Basic
public import Mathlib.Probability.Distributions.Binomial
import PaperLib.Probability.Distributions.StdNormal.TailBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian Order Statistics, Concentration, and Disintegration for Informed Thompson Sampling

Formalizes the Gaussian order-statistic, concentration, and conditional Binomial disintegration
results supporting Section 4.3 (`theory.tex`) and Appendices C and E (`appendix.tex`) of Botao Hao,
Rahul Jain, Tor Lattimore, Benjamin Van Roy, and Zheng Wen, *"Leveraging Demonstrations to Improve
Online Learning: Quality Matters"* (`arXiv:2302.03319v1`).

## Main declarations

- `Papers.«arxiv-2302.03319».expected_gaussian_max_le`: upper bound $\mathbb{E}[\max_k X_k] \le
  \sqrt{2\log K}$ for standard Gaussian random variables (`appendix.tex`, Section E).
- `Papers.«arxiv-2302.03319».expected_gaussian_reward_range_le` and
  `Papers.«arxiv-2302.03319».expected_actionRewardRange_stdBasisArm_le`: Gaussian reward range
  bound $\mathbb{E}[\max_k X_k - \min_k X_k] \le 2\sqrt{2\log K}$ (`theory.tex`, Eq.
  `eqn:reward_range`).
- `Papers.«arxiv-2302.03319».gaussian_abs_tail_le` and
  `Papers.«arxiv-2302.03319».gaussian_sup_abs_tail_le`: two-sided Gaussian tail concentration
  $\mathbb{P}(|Z| \ge t) \le \exp(-t^2/(2v))$ and $\ell_\infty$ union bound
  $\mathbb{P}(\exists i \in [K],\, |Z_i| \ge t) \le K\exp(-t^2/(2v))$.
- `Papers.«arxiv-2302.03319».binomial_upper_tail_le_of_mean_le` and
  `Papers.«arxiv-2302.03319».binomial_upper_tail_le`: upper-tail bound for
  $\mathrm{Binomial}(m, q)$ (`appendix.tex`, Eq. 66).
- `Papers.«arxiv-2302.03319».demonstratedActions`: deduplicated set $\mathcal{U}_A$ of
  demonstrated actions (`theory.tex`, Section 4.3).
- `Papers.«arxiv-2302.03319».nearOptimalSet`: $\Delta$-near-optimal action set $\mathcal{B}$
  (`appendix.tex`, Eq. `def:set_B`).
- `Papers.«arxiv-2302.03319».deliberatenessPenalty`,
  `Papers.«arxiv-2302.03319».knowledgeabilityPenalty`,
  `Papers.«arxiv-2302.03319».informativeFailureBound`, and
  `Papers.«arxiv-2302.03319».informativeCardBound`: penalty and bound expressions for Lemma 4.5
  (`theory.tex`, Section 4.3).
- `Papers.«arxiv-2302.03319».softmax_optimal_lower_bound`,
  `Papers.«arxiv-2302.03319».softmax_suboptimal_upper_bound_of_diff`,
  `Papers.«arxiv-2302.03319».softmax_suboptimal_upper_bound`, and
  `Papers.«arxiv-2302.03319».two_pow_neg_le_inv_of_log2_le`: softmax action probability bounds
  and event $\mathcal{E}_3$ tail inequality (`appendix.tex`, Section C).
- `Papers.«arxiv-2302.03319».slabConditionalProb` and
  `Papers.«arxiv-2302.03319».expected_nearOptimalSet_fn_eq_integral_binomial`: conditional normal
  slab probability and Gaussian order-statistic / conditional Binomial disintegration
  (`appendix.tex`, Section C).

## Source correspondence

- `theory.tex` (Section 4.3, Eq. `eqn:reward_range`, definitions and bound terms for Lemma 4.5
  `lemma:lemma1`).
- `appendix.tex` (Section C `sec:proof_lemma1` and Section E `sec:proof_gaussian_range`).

## Formalization notes

Several constant-factor and monotonicity discrepancies in `theory.tex` and `appendix.tex` are
tracked explicitly in `Papers/arxiv-2302.03319/README.md` (`## Formalization Notes`):
1. For distinct standard basis vectors $e_i, e_j \in \mathbb{R}^K$, $\|e_i - e_j\|_1 = 2$ rather
   than $\le 1$ (`appendix.tex`, Eqs. 55 and 76), introducing a factor of $2$ in the exponent of
   $\alpha_2$ (`knowledgeabilityPenalty` vs. `paperKnowledgeabilityPenalty`).
2. Using the sharp standard normal tail bound $\bar\Phi(x) \le \frac{1}{2} e^{-x^2/2}$
   (`gaussian_abs_tail_le`, `gaussian_sup_abs_tail_le`), the $\ell_\infty$ failure event
   $\mathcal{E}_1^c$ satisfies $\mathbb{P}(\mathcal{E}_1^c) \le 1/T$, matching the exact $3/T$
   constant in `informativeFailureBound`, and `informativeCardBound` holds with the exact
   $+ 1/T$ constant in Part 2 of Lemma 4.5 (`appendix.tex`, Eq. 77).
3. In `theory.tex` (Eq. `eqn:final_bound`), substituting $\varepsilon = f_1$ into Theorem 4.4
   retains the $+ f_1$ term inside $\sqrt{T f_2(\log f_2 + f_1 \log(K/f_1) + f_1)}$.
-/

public section

namespace Papers.arxiv_2302_03319

open scoped BigOperators ENNReal NNReal unitInterval
open MeasureTheory ProbabilityTheory

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integrable_of_nonneg_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ)
    (h0 : ∀ ω, 0 ≤ f ω) (hC : ∀ ω, f ω ≤ C) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (h0 ω)]; exact hC ω)

private lemma integral_const_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (c : ℝ) : ∫ _ω : Ω, c ∂P = c := by simp [Measure.real]

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (mul_le_of_le_one_right (h0 a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi)))).trans
      (h1 a (Finset.mem_insert_self a s))

private lemma aestronglyMeasurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ}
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

section GaussianMaxAndRange

private lemma integrable_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) :
    Integrable X P :=
  (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mp
    (hX.map_eq ▸ memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1))

private lemma integrable_exp_mul_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hX : HasLaw X (gaussianReal μ v) P) (t : ℝ) :
    Integrable (fun ω ↦ Real.exp (t * X ω)) P :=
  (integrable_map_measure (measurable_const.mul measurable_id).exp.aestronglyMeasurable
    hX.aemeasurable).mp (hX.map_eq ▸ integrable_exp_mul_gaussianReal t)

private lemma exp_mul_integral_le_integral_exp_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ} (t : ℝ)
    (hM : Integrable M P) (hexp : Integrable (fun ω ↦ Real.exp (t * M ω)) P) :
    Real.exp (t * ∫ ω, M ω ∂P) ≤ ∫ ω, Real.exp (t * M ω) ∂P := by
  set m := ∫ ω, M ω ∂P
  have hlin : Integrable (fun ω ↦ Real.exp (t * m) * (1 + t * (M ω - m))) P :=
    ((integrable_const (1 : ℝ)).add ((hM.sub (integrable_const m)).const_mul t)).const_mul _
  have hpt : ∀ ω, Real.exp (t * m) * (1 + t * (M ω - m)) ≤ Real.exp (t * M ω) := fun ω ↦ by
    calc Real.exp (t * m) * (1 + t * (M ω - m))
        ≤ Real.exp (t * m) * Real.exp (t * (M ω - m)) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t * (M ω - m))])
            (le_of_lt (Real.exp_pos _))
      _ = Real.exp (t * m + t * (M ω - m)) := (Real.exp_add _ _).symm
      _ = Real.exp (t * M ω) := by ring_nf
  have hint_eq : ∫ ω, Real.exp (t * m) * (1 + t * (M ω - m)) ∂P = Real.exp (t * m) := by
    rw [show (fun ω ↦ Real.exp (t * m) * (1 + t * (M ω - m))) =
        fun ω ↦ Real.exp (t * m) + (Real.exp (t * m) * t * M ω - Real.exp (t * m) * t * m) by
          ext ω; ring,
      integral_add (f := fun _ ↦ Real.exp (t * m))
        (g := fun ω ↦ Real.exp (t * m) * t * M ω - Real.exp (t * m) * t * m)
        (integrable_const _) ((hM.const_mul _).sub (integrable_const _)),
      integral_sub (hM.const_mul _) (integrable_const _), integral_const_mul, integral_const]
    simp [m, Measure.real_def]
  exact hint_eq ▸ integral_mono hlin hexp hpt

private lemma integrable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ s.sup' hs fun i ↦ f i ω) μ := by
  refine Integrable.mono' (integrable_finset_sum_aux s fun i hi ↦ (hf i hi).norm)
    (aestronglyMeasurable_finset_sup' s hs fun i hi ↦ (hf i hi).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  obtain ⟨k₀, hk₀s, hk₀⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ f i ω)
  rw [Real.norm_eq_abs, hk₀]; exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (f i ω)) hk₀s

/-- Expected maximum of $K \ge 1$ standard Gaussian random variables (`appendix.tex`,
Section E): $\mathbb{E}[\max_{k \in [K]} X_k] \le \sqrt{2\log K}$. -/
theorem expected_gaussian_max_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    (X : Fin K → Ω → ℝ) (hX : ∀ k : Fin K, HasLaw (X k) (gaussianReal 0 1) P) :
    ∫ ω, (Finset.univ.sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
      fun k ↦ X k ω) ∂P ≤ Real.sqrt (2 * Real.log (K : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  set M : Ω → ℝ := fun ω ↦ Finset.univ.sup' hne fun k ↦ X k ω
  rcases eq_or_lt_of_le hK with rfl | hK2
  · rw [show M = X ⟨0, Nat.zero_lt_one⟩ by ext ω; simp [M, Finset.univ_unique],
      (hX ⟨0, Nat.zero_lt_one⟩).integral_eq, integral_id_gaussianReal]; simp
  · have hlogK_pos : 0 < Real.log (K : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hK2)
    set t := Real.sqrt (2 * Real.log (K : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = 2 * Real.log (K : ℝ) := Real.sq_sqrt (by positivity)
    have hM_int : Integrable M P :=
      integrable_finset_sup' Finset.univ hne fun k _ ↦ integrable_of_hasLaw_gaussianReal (hX k)
    have hexp_k_int : ∀ k : Fin K, Integrable (fun ω ↦ Real.exp (t * X k ω)) P :=
      fun k ↦ integrable_exp_mul_of_hasLaw_gaussianReal (hX k) t
    have hexp_M_le : ∀ ω, Real.exp (t * M ω) ≤ ∑ k : Fin K, Real.exp (t * X k ω) := fun ω ↦ by
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ X k ω)
      dsimp only [M]; rw [hk₀]
      exact Finset.single_le_sum
        (fun k _ ↦ le_of_lt (Real.exp_pos (t * X k ω))) (Finset.mem_univ k₀)
    have hexp_M_int : Integrable (fun ω ↦ Real.exp (t * M ω)) P :=
      Integrable.mono' (integrable_finset_sum_aux Finset.univ fun k _ ↦ hexp_k_int k)
        (Real.continuous_exp.comp_aestronglyMeasurable (hM_int.aestronglyMeasurable.const_mul t))
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))]; exact hexp_M_le ω)
    have hsum_mgf : ∫ ω, (∑ k : Fin K, Real.exp (t * X k ω)) ∂P =
        (K : ℝ) * Real.exp (t ^ 2 / 2) := by
      rw [integral_finset_sum_aux Finset.univ fun k _ ↦ hexp_k_int k]
      have hterm : ∀ k : Fin K, ∫ ω, Real.exp (t * X k ω) ∂P = Real.exp (t ^ 2 / 2) := fun k ↦ by
        have h := mgf_gaussianReal (hX k) t; rw [mgf] at h; simpa using h
      simp [hterm]
    have hexp_bound : Real.exp (t * ∫ ω, M ω ∂P) ≤ (K : ℝ) * Real.exp (t ^ 2 / 2) :=
      (exp_mul_integral_le_integral_exp_mul t hM_int hexp_M_int).trans
        ((integral_mono hexp_M_int (integrable_finset_sum_aux Finset.univ fun k _ ↦ hexp_k_int k)
          hexp_M_le).trans (le_of_eq hsum_mgf))
    have hlog_bound : t * ∫ ω, M ω ∂P ≤ Real.log (K : ℝ) + t ^ 2 / 2 := by
      have h := Real.log_le_log (Real.exp_pos _) hexp_bound
      rwa [Real.log_exp, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
        Real.log_exp] at h
    exact le_of_mul_le_mul_left (by nlinarith) ht_pos

/-- Expected range of $K \ge 1$ standard Gaussian random variables (`theory.tex`,
Eq. `eqn:reward_range`, `appendix.tex`, Section E):
$\mathbb{E}[\max_{k \in [K]} X_k - \min_{k \in [K]} X_k] \le 2\sqrt{2\log K}$. -/
theorem expected_gaussian_reward_range_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    (X : Fin K → Ω → ℝ) (hX : ∀ k : Fin K, HasLaw (X k) (gaussianReal 0 1) P) :
    ∫ ω, ((Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        fun k ↦ X k ω) -
      (Finset.univ.inf'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega)))
        fun k ↦ X k ω)) ∂P ≤ 2 * Real.sqrt (2 * Real.log (K : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  have hmax := expected_gaussian_max_le hK X hX
  have hmin := expected_gaussian_max_le hK (fun k ↦ -X k) fun k ↦ by
    simpa using gaussianReal_neg (hX k)
  have hinf_eq : ∀ ω, -(Finset.univ.inf' hne fun k ↦ X k ω) =
      Finset.univ.sup' hne fun k ↦ (-X k) ω := fun ω ↦ by
    apply le_antisymm
    · rw [neg_le]; exact Finset.le_inf' hne _ fun k _ ↦
        neg_le.mp (Finset.le_sup' (fun j ↦ (-X j) ω) (Finset.mem_univ k))
    · refine Finset.sup'_le hne _ fun k _ ↦ ?_
      rw [Pi.neg_apply, neg_le_neg_iff]
      exact Finset.inf'_le (fun j ↦ X j ω) (Finset.mem_univ k)
  have hX_int : ∀ k : Fin K, Integrable (X k) P := fun k ↦ integrable_of_hasLaw_gaussianReal (hX k)
  have hsup_int := integrable_finset_sup' Finset.univ hne fun k _ ↦ hX_int k
  have hinf_int : Integrable (fun ω ↦ Finset.univ.inf' hne fun k ↦ X k ω) P :=
    (integrable_finset_sup' Finset.univ hne fun k _ ↦ (hX_int k).neg).neg.congr
      (Filter.Eventually.of_forall fun ω ↦ by rw [Pi.neg_apply, ← hinf_eq ω, neg_neg])
  rw [integral_sub hsup_int hinf_int, sub_eq_add_neg,
    show -(∫ ω, (Finset.univ.inf' hne fun k ↦ X k ω) ∂P) =
      ∫ ω, (Finset.univ.sup' hne fun k ↦ (-X k) ω) ∂P by
      rw [← integral_neg]; exact integral_congr_ae (Filter.Eventually.of_forall hinf_eq)]
  linarith

/-- Reward range $\max_{a \in \mathcal{A}} \langle a, \theta \rangle -
\min_{a \in \mathcal{A}} \langle a, \theta \rangle$ (`theory.tex`, Eq. `eqn:reward_range`). -/
@[expose] noncomputable def actionRewardRange {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a) -
    Finset.univ.inf' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a)

lemma actionRewardRange_def {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    actionRewardRange armVec θ =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a) -
        Finset.univ.inf' Finset.univ_nonempty (fun a ↦ actionMeanReward armVec θ a) :=
  rfl

lemma actionRewardRange_nonneg {A : Type*} [Fintype A] [Nonempty A] {d : ℕ}
    (armVec : A → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ actionRewardRange armVec θ := by
  rw [actionRewardRange_def, sub_nonneg]
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact (Finset.inf'_le _ (Finset.mem_univ a₀)).trans (Finset.le_sup' _ (Finset.mem_univ a₀))

/-- Expected reward range `actionRewardRange (stdBasisArm K) θ` under a standard Gaussian prior
$\theta \sim \mathcal{N}(0, I_K)$ (`theory.tex`, Eq. `eqn:reward_range`). -/
theorem expected_actionRewardRange_stdBasisArm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} [Nonempty (Fin K)] (hK : 1 ≤ K)
    (θ : Ω → EuclideanSpace ℝ (Fin K))
    (hθ : ∀ k : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp k) (gaussianReal 0 1) P) :
    ∫ ω, actionRewardRange (stdBasisArm K) (θ ω) ∂P ≤ 2 * Real.sqrt (2 * Real.log (K : ℝ)) := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  rw [show (fun ω ↦ actionRewardRange (stdBasisArm K) (θ ω)) =
      fun ω ↦ (Finset.univ.sup' hne fun k ↦ (θ ω).ofLp k) -
        (Finset.univ.inf' hne fun k ↦ (θ ω).ofLp k) by ext ω; simp [actionRewardRange_def]]
  exact expected_gaussian_reward_range_le hK (fun k ω ↦ (θ ω).ofLp k) hθ

end GaussianMaxAndRange

section GaussianAndBinomialConcentration

/-- Two-sided Gaussian tail concentration (`appendix.tex`, Section C): for
$Z \sim \mathcal{N}(0, v)$ with $v > 0$ and $t \ge 0$,
$\mathbb{P}(|Z| \ge t) \le \exp(-t^2 / (2v))$. -/
theorem gaussian_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0} (hv : 0 < v)
    (hZ : HasLaw Z (gaussianReal 0 v) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ |Z ω|} ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := hv
  set Z' := hZ.aemeasurable.mk Z
  have hZ'_meas : Measurable Z' := hZ.aemeasurable.measurable_mk
  have hZZ' : Z =ᵐ[P] Z' := hZ.aemeasurable.ae_eq_mk
  have hZ'_law : HasLaw Z' (gaussianReal 0 v) P :=
    ⟨hZ'_meas.aemeasurable, (Measure.map_congr hZZ').symm.trans hZ.map_eq⟩
  have hcongr : P.real {ω | t ≤ |Z ω|} = P.real {ω | t ≤ |Z' ω|} :=
    measureReal_congr (hZZ'.mono fun ω hω ↦ by simp only [Set.mem_ofPred_eq, hω])
  have hpre : {ω | t ≤ |Z' ω|} = (Z' ⁻¹' Set.Ioo (-t) t)ᶜ := by
    ext ω; rw [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Ioo, Set.mem_ofPred_eq, ← not_lt,
      abs_lt]
  have hmap : P.real {ω | t ≤ |Z ω|} = 1 - (gaussianReal 0 v).real (Set.Ioo (-t) t) := by
    rw [hcongr, hpre, measureReal_compl (hZ'_meas measurableSet_Ioo), probReal_univ,
      Measure.real, ← Measure.map_apply hZ'_meas measurableSet_Ioo, hZ'_law.map_eq, ← Measure.real]
  have hIoo : (gaussianReal 0 v).real (Set.Ioo (-t) t) =
      stdNormalCDF (t / √(v : ℝ)) - stdNormalCDF (-(t / √(v : ℝ))) := by
    rw [measureReal_gaussianReal_eq_stdNormalCDF_sub 0 hv.ne' (by linarith)
      Set.Subset.rfl Set.Ioo_subset_Icc_self]
    ring_nf
  have hprob : P.real {ω | t ≤ |Z ω|} = 2 * stdNormalTail (t / √(v : ℝ)) := by
    rw [hmap, hIoo, stdNormalCDF_neg, stdNormalTail_def]
    ring
  have htail := stdNormalTail_le_half_mul_exp_neg_sq_div_two
    (div_nonneg ht (Real.sqrt_nonneg (v : ℝ)))
  have hexp_eq : -(t / √(v : ℝ)) ^ 2 / 2 = -t ^ 2 / (2 * (v : ℝ)) := by
    rw [div_pow, Real.sq_sqrt hv_pos.le]; field_simp [hv_pos.ne']
  calc P.real {ω | t ≤ |Z ω|}
      = 2 * stdNormalTail (t / √(v : ℝ)) := hprob
    _ ≤ 2 * ((1 / 2) * Real.exp (-(t / √(v : ℝ)) ^ 2 / 2)) := by gcongr
    _ = Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by rw [hexp_eq]; ring

/-- $\ell_\infty$ union bound for $K$ centered Gaussian variables (`appendix.tex`, Eq. 57):
$\mathbb{P}(\exists i \in [K],\, |Z_i| \ge t) \le K \exp(-t^2 / (2v))$. -/
theorem gaussian_sup_abs_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (Z : Fin K → Ω → ℝ) {v : ℝ≥0} (hv : 0 < v)
    (hZ : ∀ i : Fin K, HasLaw (Z i) (gaussianReal 0 v) P) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | ∃ i : Fin K, t ≤ |Z i ω|} ≤
      (K : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by
  rw [show {ω | ∃ i : Fin K, t ≤ |Z i ω|} =
    ⋃ i ∈ (Finset.univ : Finset (Fin K)), {ω | t ≤ |Z i ω|} by ext ω; simp]
  calc P.real (⋃ i ∈ (Finset.univ : Finset (Fin K)), {ω | t ≤ |Z i ω|})
      ≤ ∑ i ∈ (Finset.univ : Finset (Fin K)), P.real {ω | t ≤ |Z i ω|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin K)), Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ gaussian_abs_tail_le hv (hZ i) ht
    _ = (K : ℝ) * Real.exp (-t ^ 2 / (2 * (v : ℝ))) := by simp

/-- Upper-tail bound for a $\mathrm{Binomial}(m, q)$ random variable whose mean
$\mu = m q$ is bounded by $\alpha \in (0, 1)$ with $T > 0$ (`appendix.tex`, Eq. 66). -/
theorem binomial_upper_tail_le_of_mean_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {m : ℕ} {q : I}
    (hX : HasLaw X (ProbabilityTheory.binomial m q) P) {α T : ℝ}
    (hα_pos : 0 < α) (hα_lt_one : α < 1) (hT_pos : 0 < T)
    (hmean : (m : ℝ) * (q : ℝ) ≤ α) :
    P.real {ω | α + Real.log T / Real.log (1 / α) ≤ (X ω : ℝ)} ≤ 1 / T := by
  by_cases hT_le : T ≤ 1
  · exact measureReal_le_one.trans (one_le_one_div hT_pos hT_le)
  · push Not at hT_le
    have hlog_inv_pos : 0 < Real.log (1 / α) := Real.log_pos (one_lt_one_div hα_pos hα_lt_one)
    have hlogT_pos : 0 < Real.log T := Real.log_pos hT_le
    set u := α + Real.log T / Real.log (1 / α)
    set k : ℕ := Nat.ceil u
    have hu_le_k : u ≤ (k : ℝ) := Nat.le_ceil u
    have hsub : {ω | u ≤ (X ω : ℝ)} ⊆ {ω | (1 : ℝ) ≤ ((X ω).choose k : ℝ)} := by
      intro ω hω
      have hk_le : k ≤ X ω := Nat.ceil_le.mpr hω
      simpa only [Set.mem_ofPred_eq, Nat.one_le_cast] using
        (Nat.choose_self k ▸ Nat.choose_le_choose k hk_le)
    have hint_choose : Integrable (fun ω ↦ ((X ω).choose k : ℝ)) P := by
      refine Integrable.of_bound
        ((Measurable.of_discrete : Measurable fun n : ℕ ↦ (n.choose k : ℝ)).comp_aemeasurable
          hX.aemeasurable).aestronglyMeasurable (m.choose k : ℝ) ?_
      filter_upwards [ae_le_of_hasLaw_binomial hX] with ω hω
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact Nat.cast_le.mpr (Nat.choose_le_choose k hω)
    have hmarkov : P.real {ω | u ≤ (X ω : ℝ)} ≤ ∫ ω, ((X ω).choose k : ℝ) ∂P := by
      calc P.real {ω | u ≤ (X ω : ℝ)}
          ≤ P.real {ω | (1 : ℝ) ≤ ((X ω).choose k : ℝ)} := measureReal_mono hsub
        _ = 1 * P.real {ω | (1 : ℝ) ≤ ((X ω).choose k : ℝ)} := (one_mul _).symm
        _ ≤ ∫ ω, ((X ω).choose k : ℝ) ∂P :=
            mul_meas_ge_le_integral_of_nonneg
              (Filter.Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hint_choose 1
    have hint_bin : ∫ ω, ((X ω).choose k : ℝ) ∂P =
        ∑ j ∈ Finset.Iic m,
          ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) := by
      have hcomp : ∫ ω, ((X ω).choose k : ℝ) ∂P =
          ∫ n : ℕ, (n.choose k : ℝ) ∂ProbabilityTheory.binomial m q :=
        hX.integral_comp
          (Measurable.of_discrete : Measurable fun n : ℕ ↦ (n.choose k : ℝ)).aestronglyMeasurable
      rw [hcomp, integral_binomial]
      simp only [smul_eq_mul]
    have hsum_eq :
        ∑ j ∈ Finset.Iic m,
          ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) ≤
        (m.choose k : ℝ) * (q : ℝ) ^ k := by
      by_cases hkm : k ≤ m
      · have hfilter :
            ∑ j ∈ Finset.Iic m,
              ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) =
            ∑ j ∈ (Finset.Iic m).filter (k ≤ ·),
              ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs with h
          · rfl
          · simp [Nat.choose_eq_zero_of_lt (not_le.mp h)]
        have hbij :
            ∑ j ∈ (Finset.Iic m).filter (k ≤ ·),
              ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) =
            ∑ r ∈ Finset.Iic (m - k),
              ((m.choose k : ℝ) * (q : ℝ) ^ k) *
                (((m - k).choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (m - k - r)) := by
          refine Finset.sum_bij (fun j _ ↦ j - k)
            (fun j hj ↦ Finset.mem_Iic.mpr
              (Nat.sub_le_sub_right (Finset.mem_Iic.mp (Finset.mem_filter.mp hj).1) k))
            (fun j₁ hj₁ j₂ hj₂ h ↦ by
              have h1 : k ≤ j₁ := (Finset.mem_filter.mp hj₁).2
              have h2 : k ≤ j₂ := (Finset.mem_filter.mp hj₂).2
              omega)
            (fun r hr ↦ ⟨k + r, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by
              have := Finset.mem_Iic.mp hr; omega), Nat.le_add_right k r⟩, by omega⟩)
            (fun j hj ↦ ?_)
          have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
          have hmul_real : (m.choose j : ℝ) * (j.choose k : ℝ) =
              (m.choose k : ℝ) * ((m - k).choose (j - k) : ℝ) := by
            exact_mod_cast Nat.choose_mul hkj
          have hq_pow : (q : ℝ) ^ j = (q : ℝ) ^ k * (q : ℝ) ^ (j - k) := by
            rw [← pow_add, Nat.add_sub_of_le hkj]
          have h1q_pow : m - j = m - k - (j - k) := by omega
          rw [hq_pow, h1q_pow]
          calc ((m.choose j : ℝ) * ((q : ℝ) ^ k * (q : ℝ) ^ (j - k)) *
                (1 - (q : ℝ)) ^ (m - k - (j - k))) * (j.choose k : ℝ)
              = ((m.choose j : ℝ) * (j.choose k : ℝ)) * (q : ℝ) ^ k * (q : ℝ) ^ (j - k) *
                (1 - (q : ℝ)) ^ (m - k - (j - k)) := by ring
            _ = ((m.choose k : ℝ) * ((m - k).choose (j - k) : ℝ)) * (q : ℝ) ^ k *
                (q : ℝ) ^ (j - k) * (1 - (q : ℝ)) ^ (m - k - (j - k)) := by rw [hmul_real]
            _ = ((m.choose k : ℝ) * (q : ℝ) ^ k) *
                (((m - k).choose (j - k) : ℝ) * (q : ℝ) ^ (j - k) *
                  (1 - (q : ℝ)) ^ (m - k - (j - k))) := by ring
        have hbin_one :
            ∑ r ∈ Finset.Iic (m - k),
              ((m - k).choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (m - k - r) = 1 := by
          have hrew : ∀ r ∈ Finset.Iic (m - k),
              ((m - k).choose r : ℝ) * (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (m - k - r) =
                (q : ℝ) ^ r * (1 - (q : ℝ)) ^ (m - k - r) * ((m - k).choose r : ℝ) :=
            fun _ _ ↦ by ring
          rw [Finset.sum_congr rfl hrew, ← Nat.range_succ_eq_Iic,
            ← add_pow (q : ℝ) (1 - (q : ℝ)) (m - k)]
          ring_nf
        rw [hfilter, hbij, ← Finset.mul_sum, hbin_one, mul_one]
      · have hzero :
            ∑ j ∈ Finset.Iic m,
              ((m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j)) * (j.choose k : ℝ) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hjk : j < k := lt_of_le_of_lt (Finset.mem_Iic.mp hj) (not_le.mp hkm)
            simp [Nat.choose_eq_zero_of_lt hjk]
        rw [hzero]
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg q.2.1 k)
    have hchoose_bound : (m.choose k : ℝ) * (q : ℝ) ^ k ≤ α ^ k := by
      have hdesc : m.choose k * k.factorial ≤ m ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m k
      have hdesc_r : (m.choose k : ℝ) * (k.factorial : ℝ) ≤ (m : ℝ) ^ k := by
        exact_mod_cast hdesc
      have hfact_ge : (1 : ℝ) ≤ (k.factorial : ℝ) :=
        Nat.one_le_cast.mpr (Nat.factorial_pos k)
      have hchoose_le : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by
        calc (m.choose k : ℝ) = (m.choose k : ℝ) * 1 := (mul_one _).symm
          _ ≤ (m.choose k : ℝ) * (k.factorial : ℝ) :=
              mul_le_mul_of_nonneg_left hfact_ge (Nat.cast_nonneg _)
          _ ≤ (m : ℝ) ^ k := hdesc_r
      calc (m.choose k : ℝ) * (q : ℝ) ^ k
          ≤ (m : ℝ) ^ k * (q : ℝ) ^ k :=
            mul_le_mul_of_nonneg_right hchoose_le (pow_nonneg q.2.1 k)
        _ = ((m : ℝ) * (q : ℝ)) ^ k := (mul_pow _ _ k).symm
        _ ≤ α ^ k := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg m) q.2.1) hmean k
    have hrpow_bound : α ^ k ≤ 1 / T := by
      have h1 : α ^ k = α ^ (k : ℝ) := (Real.rpow_natCast α k).symm
      have h2 : α ^ (k : ℝ) ≤ α ^ u :=
        Real.rpow_le_rpow_of_exponent_ge hα_pos hα_lt_one.le hu_le_k
      have h3 : α ^ u = α ^ α * α ^ (Real.log T / Real.log (1 / α)) :=
        Real.rpow_add hα_pos α (Real.log T / Real.log (1 / α))
      have hlogα_neg : Real.log α < 0 := Real.log_neg hα_pos hα_lt_one
      have hpow_tail : α ^ (Real.log T / Real.log (1 / α)) = 1 / T := by
        rw [Real.rpow_def_of_pos hα_pos, one_div, Real.log_inv]
        have harg : Real.log α * (Real.log T / -Real.log α) = -Real.log T := by
          field_simp [hlogα_neg.ne]
        rw [harg, Real.exp_neg, Real.exp_log hT_pos, one_div]
      have hpow_alpha : α ^ α ≤ 1 := Real.rpow_le_one hα_pos.le hα_lt_one.le hα_pos.le
      calc α ^ k = α ^ (k : ℝ) := h1
        _ ≤ α ^ u := h2
        _ = α ^ α * (1 / T) := by rw [h3, hpow_tail]
        _ ≤ 1 * (1 / T) := mul_le_mul_of_nonneg_right hpow_alpha (by positivity)
        _ = 1 / T := one_mul _
    exact (hmarkov.trans (hint_bin ▸ hsum_eq)).trans (hchoose_bound.trans hrpow_bound)

/-- Upper-tail bound for a $\mathrm{Binomial}(m, q)$ random variable with mean
$\mu = m q \in (0, 1)$ and $T > 0$ (`appendix.tex`, Eq. 66). -/
theorem binomial_upper_tail_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℕ} {m : ℕ} {q : I}
    (hX : HasLaw X (ProbabilityTheory.binomial m q) P) {T : ℝ} (hT_pos : 0 < T)
    (hμ_mem : (m : ℝ) * (q : ℝ) ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | (m : ℝ) * (q : ℝ) + Real.log T / Real.log (1 / ((m : ℝ) * (q : ℝ))) ≤
      (X ω : ℝ)} ≤ 1 / T :=
  binomial_upper_tail_le_of_mean_le hX hμ_mem.1 hμ_mem.2 hT_pos le_rfl

end GaussianAndBinomialConcentration

section DemonstratedActionsAndPenalties

/-- Deduplicated set $\mathcal{U}_A \subseteq [K]$ of actions appearing in the offline
demonstration dataset $\{\bar{A}_1, \dots, \bar{A}_N\}$ (`theory.tex`, Section 4.3). -/
@[expose] def demonstratedActions {N K : ℕ} (demoActions : Fin N → Fin K) : Finset (Fin K) :=
  Finset.univ.image demoActions

lemma demonstratedActions_def {N K : ℕ} (demoActions : Fin N → Fin K) :
    demonstratedActions demoActions = Finset.univ.image demoActions := rfl

@[simp]
lemma mem_demonstratedActions {N K : ℕ} (demoActions : Fin N → Fin K) (a : Fin K) :
    a ∈ demonstratedActions demoActions ↔ ∃ n : Fin N, demoActions n = a := by
  simp [demonstratedActions_def]

lemma card_demonstratedActions_pos {N K : ℕ} (hN : 1 ≤ N) (demoActions : Fin N → Fin K) :
    1 ≤ (demonstratedActions demoActions).card :=
  Finset.card_pos.mpr ⟨demoActions ⟨0, by omega⟩, by simp⟩

lemma card_demonstratedActions_le {N K : ℕ} (demoActions : Fin N → Fin K) :
    (demonstratedActions demoActions).card ≤ K := by
  simpa using (Finset.card_le_univ (demonstratedActions demoActions))

/-- $\Delta$-near-optimal action set $\mathcal{B} = \{a \in [K] : \langle a^* - a, \theta \rangle
\le \Delta\}$ (`appendix.tex`, Eq. `def:set_B`). -/
@[expose] noncomputable def nearOptimalSet {K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    (optimalArm : Fin K) (Δ : ℝ) : Finset (Fin K) :=
  Finset.univ.filter fun a ↦
    actionMeanReward (stdBasisArm K) θ optimalArm - actionMeanReward (stdBasisArm K) θ a ≤ Δ

lemma nearOptimalSet_def {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) (optimalArm : Fin K) (Δ : ℝ) :
    nearOptimalSet θ optimalArm Δ =
      Finset.univ.filter fun a ↦
        actionMeanReward (stdBasisArm K) θ optimalArm -
          actionMeanReward (stdBasisArm K) θ a ≤ Δ := rfl

@[simp]
lemma mem_nearOptimalSet {K : ℕ} (θ : EuclideanSpace ℝ (Fin K)) (optimalArm a : Fin K) (Δ : ℝ) :
    a ∈ nearOptimalSet θ optimalArm Δ ↔
      actionMeanReward (stdBasisArm K) θ optimalArm - actionMeanReward (stdBasisArm K) θ a ≤ Δ := by
  simp [nearOptimalSet_def]

lemma optimalArm_mem_nearOptimalSet {K : ℕ} (θ : EuclideanSpace ℝ (Fin K))
    (optimalArm : Fin K) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    optimalArm ∈ nearOptimalSet θ optimalArm Δ := by simp [hΔ]

/-- Deliberateness penalty $\alpha_1 = K \min\{\log(T\beta)/\beta, 1\}$ (`theory.tex`,
Section 4.3). -/
@[expose] noncomputable def deliberatenessPenalty (K T : ℕ) (β : ℝ) : ℝ :=
  (K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1

lemma deliberatenessPenalty_def (K T : ℕ) (β : ℝ) :
    deliberatenessPenalty K T β = (K : ℝ) * min (Real.log ((T : ℝ) * β) / β) 1 := rfl

lemma deliberatenessPenalty_nonneg (K T : ℕ) {β : ℝ} (hβ : 0 < β) (hTβ : 1 ≤ (T : ℝ) * β) :
    0 ≤ deliberatenessPenalty K T β :=
  mul_nonneg (Nat.cast_nonneg K)
    (le_min (div_nonneg (Real.log_nonneg hTβ) (le_of_lt hβ)) zero_le_one)

/-- Knowledgeability penalty $\alpha_2 = \exp(2\beta \sqrt{2\log(TK)} / \lambda)$ accounting for
the exact $\ell_1$ diameter $\|e_i - e_j\|_1 \le 2$ of standard basis actions (`appendix.tex`,
Eq. 55). -/
@[expose] noncomputable def knowledgeabilityPenalty (K T : ℕ) (β lam : ℝ) : ℝ :=
  Real.exp (2 * β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam)

lemma knowledgeabilityPenalty_def (K T : ℕ) (β lam : ℝ) :
    knowledgeabilityPenalty K T β lam =
      Real.exp (2 * β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam) := rfl

lemma knowledgeabilityPenalty_pos (K T : ℕ) (β lam : ℝ) :
    0 < knowledgeabilityPenalty K T β lam := Real.exp_pos _

lemma one_le_knowledgeabilityPenalty (K T : ℕ) {β lam : ℝ} (hβ : 0 ≤ β) (hlam : 0 < lam)
    (hTK : 1 ≤ (T : ℝ) * (K : ℝ)) :
    1 ≤ knowledgeabilityPenalty K T β lam := by
  rw [knowledgeabilityPenalty_def, Real.one_le_exp_iff]
  have hlog : 0 ≤ Real.log ((T : ℝ) * (K : ℝ)) := Real.log_nonneg hTK
  positivity

/-- Uncorrected knowledgeability penalty $\exp(\beta \sqrt{2\log(TK)} / \lambda)$ stated in
`theory.tex` (Section 4.3, line 103) using $\|e_i - e_j\|_1 \le 1$. -/
@[expose] noncomputable def paperKnowledgeabilityPenalty (K T : ℕ) (β lam : ℝ) : ℝ :=
  Real.exp (β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam)

lemma paperKnowledgeabilityPenalty_def (K T : ℕ) (β lam : ℝ) :
    paperKnowledgeabilityPenalty K T β lam =
      Real.exp (β * Real.sqrt (2 * Real.log ((T : ℝ) * (K : ℝ))) / lam) := rfl

lemma knowledgeabilityPenalty_eq_paperKnowledgeabilityPenalty_sq (K T : ℕ) (β lam : ℝ) :
    knowledgeabilityPenalty K T β lam = (paperKnowledgeabilityPenalty K T β lam) ^ 2 := by
  rw [knowledgeabilityPenalty_def, paperKnowledgeabilityPenalty_def, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

/-- Failure probability bound $f_1$ stated in `theory.tex` (Section 4.3, line 107). -/
@[expose] noncomputable def informativeFailureBound (K N T : ℕ) (α₁ α₂ β : ℝ) : ℝ :=
  3 / (T : ℝ) +
    (1 - 1 / (α₂ * (1 + α₁ + Real.log (T : ℝ) / Real.log (1 / α₁) +
      (K : ℝ) / ((T : ℝ) * β)))) ^ N

lemma informativeFailureBound_def (K N T : ℕ) (α₁ α₂ β : ℝ) :
    informativeFailureBound K N T α₁ α₂ β =
      3 / (T : ℝ) +
        (1 - 1 / (α₂ * (1 + α₁ + Real.log (T : ℝ) / Real.log (1 / α₁) +
          (K : ℝ) / ((T : ℝ) * β)))) ^ N := rfl

/-- Expected cardinality bound $f_2$ stated in `theory.tex` (Section 4.3, line 108). -/
@[expose] noncomputable def informativeCardBound (K N T : ℕ) (α₁ α₂ β : ℝ) : ℝ :=
  min (α₁ + 1 + α₂ * ((K : ℝ) * (N : ℝ) / ((T : ℝ) * β)) + 1 / (T : ℝ)) (K : ℝ)

lemma informativeCardBound_def (K N T : ℕ) (α₁ α₂ β : ℝ) :
    informativeCardBound K N T α₁ α₂ β =
      min (α₁ + 1 + α₂ * ((K : ℝ) * (N : ℝ) / ((T : ℝ) * β)) + 1 / (T : ℝ)) (K : ℝ) := rfl

end DemonstratedActionsAndPenalties

section GaussianBanditInformativeSet

/-- Deterministic lower bound on the softmax probability of sampling the optimal arm when
$\|\vartheta - \theta\|_\infty \le r$ (`appendix.tex`, Eqs. 55–61). -/
theorem softmax_optimal_lower_bound {K : ℕ} (θ ϑ : EuclideanSpace ℝ (Fin K))
    (optimalArm : Fin K) (hopt : ∀ b : Fin K,
      actionMeanReward (stdBasisArm K) θ b ≤ actionMeanReward (stdBasisArm K) θ optimalArm)
    {β r Δ : ℝ} (hβ : 0 ≤ β) (hr : ∀ i : Fin K, |ϑ.ofLp i - θ.ofLp i| ≤ r) :
    (Real.exp (2 * β * r) *
      (((nearOptimalSet θ optimalArm Δ).card : ℝ) + (K : ℝ) * Real.exp (-β * Δ)))⁻¹ ≤
      softmaxExpertProb β (stdBasisArm K) ϑ optimalArm := by
  classical
  have hpos_opt : 0 < Real.exp (β * ϑ.ofLp optimalArm) := Real.exp_pos _
  have hrew_prob : softmaxExpertProb β (stdBasisArm K) ϑ optimalArm =
      (∑ b : Fin K, Real.exp (β * (ϑ.ofLp b - ϑ.ofLp optimalArm)))⁻¹ := by
    rw [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
    have hdenom : ∑ b : Fin K, Real.exp (β * actionMeanReward (stdBasisArm K) ϑ b) =
        Real.exp (β * ϑ.ofLp optimalArm) *
          ∑ b : Fin K, Real.exp (β * (ϑ.ofLp b - ϑ.ofLp optimalArm)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [actionMeanReward_stdBasisArm, ← Real.exp_add]; congr 1; ring
    rw [hdenom, div_mul_eq_div_mul_one_div, div_self (ne_of_gt hpos_opt), one_mul, one_div]
  rw [hrew_prob]
  set B := nearOptimalSet θ optimalArm Δ
  have hterm : ∀ b : Fin K,
      Real.exp (β * (ϑ.ofLp b - ϑ.ofLp optimalArm)) ≤
        Real.exp (2 * β * r) * Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b)) := fun b ↦ by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hb := (abs_le.mp (hr b)).2; have ho := (abs_le.mp (hr optimalArm)).1
    have hdiff : ϑ.ofLp b - ϑ.ofLp optimalArm ≤ 2 * r - (θ.ofLp optimalArm - θ.ofLp b) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hdiff hβ; linarith
  have hB_sum : ∑ b ∈ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b)) ≤ (B.card : ℝ) := by
    calc ∑ b ∈ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b))
        ≤ ∑ _b ∈ B, (1 : ℝ) := Finset.sum_le_sum fun b _ ↦ by
          rw [Real.exp_le_one_iff]
          have hgap : 0 ≤ θ.ofLp optimalArm - θ.ofLp b := by
            simpa [actionMeanReward_stdBasisArm] using hopt b
          nlinarith
      _ = (B.card : ℝ) := by simp
  have hBc_sum : ∑ b ∈ Finset.univ \ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b)) ≤
      (K : ℝ) * Real.exp (-β * Δ) := by
    calc ∑ b ∈ Finset.univ \ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b))
        ≤ ∑ _b ∈ Finset.univ \ B, Real.exp (-β * Δ) := Finset.sum_le_sum fun b hb ↦ by
          rw [Finset.mem_sdiff, mem_nearOptimalSet, not_le, actionMeanReward_stdBasisArm,
            actionMeanReward_stdBasisArm] at hb
          exact Real.exp_le_exp.mpr (by nlinarith [hb.2])
      _ = ((Finset.univ \ B).card : ℝ) * Real.exp (-β * Δ) := by simp
      _ ≤ (K : ℝ) * Real.exp (-β * Δ) := mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (by simpa using Finset.card_le_univ (Finset.univ \ B)))
          (le_of_lt (Real.exp_pos _))
  have hsum_le : ∑ b : Fin K, Real.exp (β * (ϑ.ofLp b - ϑ.ofLp optimalArm)) ≤
      Real.exp (2 * β * r) * ((B.card : ℝ) + (K : ℝ) * Real.exp (-β * Δ)) := by
    calc ∑ b : Fin K, Real.exp (β * (ϑ.ofLp b - ϑ.ofLp optimalArm))
        ≤ Real.exp (2 * β * r) * ∑ b : Fin K, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun b _ ↦ hterm b
      _ = Real.exp (2 * β * r) *
            ((∑ b ∈ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b))) +
              ∑ b ∈ Finset.univ \ B, Real.exp (-β * (θ.ofLp optimalArm - θ.ofLp b))) := by
          rw [← Finset.sum_sdiff (Finset.subset_univ B), add_comm]
      _ ≤ Real.exp (2 * β * r) * ((B.card : ℝ) + (K : ℝ) * Real.exp (-β * Δ)) := by gcongr
  exact inv_anti₀ (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨optimalArm, Finset.mem_univ _⟩)
    hsum_le

/-- Deterministic upper bound on the softmax probability of sampling a suboptimal action
$a \notin \mathcal{B}$ under the pairwise error bound
$(\vartheta_a - \theta_a) - (\vartheta_{a^*} - \theta_{a^*}) \le 2r$ (`appendix.tex`,
Eqs. 78–80). -/
theorem softmax_suboptimal_upper_bound_of_diff {K : ℕ} (θ ϑ : EuclideanSpace ℝ (Fin K))
    (optimalArm a : Fin K) {β r Δ : ℝ} (hβ : 0 ≤ β)
    (hr : (ϑ.ofLp a - θ.ofLp a) - (ϑ.ofLp optimalArm - θ.ofLp optimalArm) ≤ 2 * r)
    (ha : a ∉ nearOptimalSet θ optimalArm Δ) :
    softmaxExpertProb β (stdBasisArm K) ϑ a ≤ Real.exp (-β * (Δ - 2 * r)) := by
  have hdenom : Real.exp (β * ϑ.ofLp optimalArm) ≤
      ∑ b : Fin K, Real.exp (β * actionMeanReward (stdBasisArm K) ϑ b) := by
    have hmem := Finset.single_le_sum
      (fun b _ ↦ le_of_lt (Real.exp_pos (β * actionMeanReward (stdBasisArm K) ϑ b)))
      (Finset.mem_univ optimalArm)
    simpa [actionMeanReward_stdBasisArm] using hmem
  have hnum_pos : 0 < Real.exp (β * actionMeanReward (stdBasisArm K) ϑ a) := Real.exp_pos _
  rw [softmaxExpertProb_def]
  calc Real.exp (β * actionMeanReward (stdBasisArm K) ϑ a) /
        ∑ b : Fin K, Real.exp (β * actionMeanReward (stdBasisArm K) ϑ b)
      ≤ Real.exp (β * ϑ.ofLp a) / Real.exp (β * ϑ.ofLp optimalArm) := by
        rw [actionMeanReward_stdBasisArm] at hnum_pos ⊢
        exact div_le_div_of_nonneg_left (le_of_lt hnum_pos) (Real.exp_pos _) hdenom
    _ = Real.exp (β * (ϑ.ofLp a - ϑ.ofLp optimalArm)) := by rw [← Real.exp_sub]; congr 1; ring
    _ ≤ Real.exp (-β * (Δ - 2 * r)) := by
        refine Real.exp_le_exp.mpr ?_
        rw [mem_nearOptimalSet, not_le, actionMeanReward_stdBasisArm,
          actionMeanReward_stdBasisArm] at ha
        have hdiff : ϑ.ofLp a - ϑ.ofLp optimalArm ≤ -(Δ - 2 * r) := by linarith
        nlinarith

/-- Deterministic upper bound on the softmax probability of sampling a suboptimal action
$a \notin \mathcal{B}$ when $\|\vartheta - \theta\|_\infty \le r$ (`appendix.tex`,
Eqs. 78–80). -/
theorem softmax_suboptimal_upper_bound {K : ℕ} (θ ϑ : EuclideanSpace ℝ (Fin K))
    (optimalArm a : Fin K) {β r Δ : ℝ} (hβ : 0 ≤ β)
    (hr : ∀ i : Fin K, |ϑ.ofLp i - θ.ofLp i| ≤ r)
    (ha : a ∉ nearOptimalSet θ optimalArm Δ) :
    softmaxExpertProb β (stdBasisArm K) ϑ a ≤ Real.exp (-β * (Δ - 2 * r)) := by
  refine softmax_suboptimal_upper_bound_of_diff θ ϑ optimalArm a hβ ?_ ha
  linarith [(abs_le.mp (hr a)).2, (abs_le.mp (hr optimalArm)).1]

/-- Event $\mathcal{E}_3$ tail bound (`appendix.tex`, Eq. 69): if $\log_2 T \le K$ and $0 < T$,
then $2^{-K} \le 1/T$. -/
theorem two_pow_neg_le_inv_of_log2_le {K T : ℕ} (hT : 0 < T)
    (hlog2 : Real.logb 2 (T : ℝ) ≤ (K : ℝ)) :
    (2 : ℝ) ^ (-(K : ℝ)) ≤ 1 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two), mul_comm (K : ℝ) (Real.log 2)] at hlog2
  have hT_le_pow : (T : ℝ) ≤ (2 : ℝ) ^ (K : ℝ) := by
    rw [Real.rpow_def_of_pos zero_lt_two]
    calc (T : ℝ) = Real.exp (Real.log (T : ℝ)) := (Real.exp_log hT_pos).symm
      _ ≤ Real.exp (Real.log 2 * (K : ℝ)) := Real.exp_le_exp.mpr hlog2
  rw [Real.rpow_neg zero_le_two, inv_eq_one_div]
  exact one_div_le_one_div_of_le hT_pos hT_le_pow

private lemma gaussianReal_singleton (x : ℝ) : (gaussianReal 0 1).real {x} = 0 := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero {x},
    Measure.restrict_eq_zero.mpr (by simp), integral_zero_measure, ENNReal.ofReal_zero,
    ENNReal.toReal_zero]

/-- Conditional normal slab probability $q_\Delta(x) = \mathbb{P}_{Z \sim \mathcal{N}(0, 1)}
(x - \Delta < Z \le x) / \Phi(x)$ (`appendix.tex`, Eq. `def:q_theta`). -/
@[expose] noncomputable def slabConditionalProb (Δ x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) / stdNormalCDF x

lemma slabConditionalProb_def (Δ x : ℝ) :
    slabConditionalProb Δ x = (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) / stdNormalCDF x := rfl

lemma slabConditionalProb_nonneg (Δ x : ℝ) : 0 ≤ slabConditionalProb Δ x :=
  div_nonneg measureReal_nonneg (le_of_lt (stdNormalCDF_pos x))

lemma slabConditionalProb_le_one (Δ x : ℝ) : slabConditionalProb Δ x ≤ 1 := by
  rw [slabConditionalProb_def, div_le_one (stdNormalCDF_pos x), stdNormalCDF_eq_measureReal_Iic]
  exact measureReal_mono Set.Ioc_subset_Iic_self

/-- Unit-interval coercion of the conditional Gaussian slab probability
`slabConditionalProb Δ x`. -/
@[expose] noncomputable def slabProbI (Δ x : ℝ) : I :=
  ⟨slabConditionalProb Δ x, slabConditionalProb_nonneg Δ x, slabConditionalProb_le_one Δ x⟩

lemma slabProbI_def (Δ x : ℝ) :
    slabProbI Δ x =
      ⟨slabConditionalProb Δ x, slabConditionalProb_nonneg Δ x, slabConditionalProb_le_one Δ x⟩ :=
  rfl

private lemma gaussianPDFReal_std_le (t : ℝ) :
    gaussianPDFReal 0 1 t ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
  rw [gaussianPDFReal_def]
  have hexp : Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0))) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * Real.exp (-(t - 0) ^ 2 / (2 * (1 : ℝ≥0)))
      ≤ (Real.sqrt (2 * Real.pi * (1 : ℝ≥0)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi))⁻¹ := by simp

lemma gaussianReal_Ioc_le_div_sqrt_two_pi {Δ : ℝ} (hΔ : 0 ≤ Δ) (x : ℝ) :
    (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) ≤ Δ / Real.sqrt (2 * Real.pi) := by
  rw [Measure.real, gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero _,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      gaussianPDFReal_nonneg 0 1 _)]
  calc ∫ t in Set.Ioc (x - Δ) x, gaussianPDFReal 0 1 t
      ≤ ∫ _t in Set.Ioc (x - Δ) x, (Real.sqrt (2 * Real.pi))⁻¹ :=
        setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
          (integrableOn_const (hs := by simp)) measurableSet_Ioc fun t _ ↦ gaussianPDFReal_std_le t
    _ = Δ / Real.sqrt (2 * Real.pi) := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith)]
        ring

lemma slabConditionalProb_le_min_of_half_le {Δ x : ℝ} (hΔ : 0 ≤ Δ)
    (hΦ : 1 / 2 ≤ stdNormalCDF x) :
    slabConditionalProb Δ x ≤ min Δ 1 := by
  refine le_min ?_ (slabConditionalProb_le_one Δ x)
  rw [slabConditionalProb_def]
  have h1 := div_le_div₀ (by positivity) (gaussianReal_Ioc_le_div_sqrt_two_pi hΔ x) (by norm_num) hΦ
  have hsqrt : (2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    have hsq : (2 : ℝ) ^ 2 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    calc (2 : ℝ) = Real.sqrt ((2 : ℝ) ^ 2) := (Real.sqrt_sq zero_le_two).symm
      _ ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_le_sqrt hsq
  have h2 : (Δ / Real.sqrt (2 * Real.pi)) / (1 / 2) ≤ Δ := by
    rw [div_div, div_le_iff₀ (by positivity)]
    have : 2 ≤ Real.sqrt (2 * Real.pi) := hsqrt
    nlinarith
  exact h1.trans h2

/-- Subtype of arm indices in `Fin K` distinct from a reference arm `a₁`. -/
abbrev OtherArms (K : ℕ) (a₁ : Fin K) := ↥(Finset.univ.erase a₁)

lemma measurable_euc_coord {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin K)) (hX : Measurable X) (i : Fin K) :
    Measurable fun ω ↦ (X ω).ofLp i :=
  (continuous_apply i).measurable.comp
    ((PiLp.continuous_ofLp 2 (fun _ : Fin K ↦ ℝ)).measurable.comp hX)

lemma measurable_euc_apply {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (X : Ω → EuclideanSpace ℝ (Fin K)) (hX : Measurable X)
    (idx : Ω → Fin K) (hidx : Measurable idx) :
    Measurable fun ω ↦ (X ω).ofLp (idx ω) := by
  rw [show (fun ω ↦ (X ω).ofLp (idx ω)) =
      fun ω ↦ ∑ b : Fin K, if idx ω = b then (X ω).ofLp b else 0 by ext ω; simp]
  exact Finset.measurable_sum _ fun b _ ↦
    Measurable.ite (hidx (measurableSet_singleton b)) (measurable_euc_coord X hX b) measurable_const

lemma prob_max_gaussian_nonpos {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K))
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P) :
    P.real {ω | ∀ i : Fin K, (θ ω).ofLp i ≤ 0} = (1 / 2 : ℝ) ^ K := by
  rw [show {ω | ∀ i : Fin K, (θ ω).ofLp i ≤ 0} =
      ⋂ i ∈ (Finset.univ : Finset (Fin K)), (fun ω ↦ (θ ω).ofLp i) ⁻¹' Set.Iic 0 by ext ω; simp,
    Measure.real, hθ_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iic),
    ENNReal.toReal_prod]
  have hterm : ∀ i : Fin K, (P ((fun ω ↦ (θ ω).ofLp i) ⁻¹' Set.Iic 0)).toReal = 1 / 2 := fun i ↦ by
    rw [Measure.map_apply_of_aemeasurable (hθ_law i).aemeasurable measurableSet_Iic |>.symm,
      (hθ_law i).map_eq, ← Measure.real, ← stdNormalCDF_eq_measureReal_Iic]
    exact stdNormalCDF_zero
  simp [hterm]

private lemma gaussian_coord_eq_measure_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K))
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P) {i j : Fin K} (hij : i ≠ j) :
    P {ω | (θ ω).ofLp i = (θ ω).ofLp j} = 0 := by
  have hprod : P.map (fun ω ↦ ((θ ω).ofLp i, (θ ω).ofLp j)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [(hθ_indep.indepFun hij).map_prod_eq_prod_map_map (hθ_law i).aemeasurable
      (hθ_law j).aemeasurable, (hθ_law i).map_eq, (hθ_law j).map_eq]
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hmap_apply : P {ω | (θ ω).ofLp i = (θ ω).ofLp j} =
      (P.map (fun ω ↦ ((θ ω).ofLp i, (θ ω).ofLp j))) {p : ℝ × ℝ | p.1 = p.2} := by
    rw [Measure.map_apply_of_aemeasurable ((hθ_law i).aemeasurable.prodMk (hθ_law j).aemeasurable)
      hdiag]; rfl
  rw [hmap_apply, hprod, Measure.prod_apply hdiag]
  have hslice : ∀ x : ℝ, (gaussianReal 0 1) {x} = 0 := fun x ↦ by
    rw [gaussianReal_apply_eq_integral 0 (v := 1) one_ne_zero {x},
      Measure.restrict_eq_zero.mpr (by simp), integral_zero_measure, ENNReal.ofReal_zero]
  simp [hslice]

lemma ae_no_gaussian_ties {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K))
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P) :
    ∀ᵐ ω ∂P, ∀ i j : Fin K, i ≠ j → (θ ω).ofLp i ≠ (θ ω).ofLp j := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Filter.Eventually.of_forall fun _ h ↦ absurd hij h
  · filter_upwards [compl_mem_ae_iff.mpr (gaussian_coord_eq_measure_zero θ hθ_law hθ_indep hij)]
      with ω hω _; exact hω

lemma measurable_slabConditionalProb (Δ : ℝ) : Measurable (slabConditionalProb Δ) := by
  have hIoc : Measurable fun x : ℝ ↦ (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) := by
    by_cases hΔ : 0 ≤ Δ
    · rw [show (fun x : ℝ ↦ (gaussianReal 0 1).real (Set.Ioc (x - Δ) x)) =
          fun x ↦ stdNormalCDF x - stdNormalCDF (x - Δ) by
            ext x; rw [stdNormalCDF_eq_measureReal_Iic, stdNormalCDF_eq_measureReal_Iic,
              ← Set.Iic_union_Ioc_eq_Iic (by linarith : x - Δ ≤ x),
              measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring]
      exact measurable_stdNormalCDF.sub
        (measurable_stdNormalCDF.comp (measurable_id.sub measurable_const))
    · have hemp : ∀ x : ℝ, Set.Ioc (x - Δ) x = ∅ := fun x ↦ Set.Ioc_eq_empty (by linarith)
      simp_rw [hemp, measureReal_empty]; exact measurable_const
  exact hIoc.div measurable_stdNormalCDF

lemma integrable_stdNormalCDF_pow (c : ℝ) (m : ℕ) :
    Integrable (fun x : ℝ ↦ c * stdNormalCDF x ^ m) (gaussianReal 0 1) :=
  Integrable.of_bound
    (measurable_const.mul (measurable_stdNormalCDF.pow_const m)).aestronglyMeasurable |c|
    (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (stdNormalCDF_nonneg x) m)]
      exact mul_le_of_le_one_right (abs_nonneg c)
        (pow_le_one₀ (stdNormalCDF_nonneg x) (stdNormalCDF_le_one x)))

private lemma measurable_softmaxExpertProb {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (β : ℝ) (ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hϑ : Measurable ϑ) (a : Fin K) :
    Measurable fun ω ↦ softmaxExpertProb β (stdBasisArm K) (ϑ ω) a := by
  simp only [softmaxExpertProb_def, actionMeanReward_stdBasisArm]
  exact ((measurable_const.mul (measurable_euc_coord ϑ hϑ a)).exp).div
    (Finset.measurable_sum _ fun b _ ↦ (measurable_const.mul (measurable_euc_coord ϑ hϑ b)).exp)

lemma integrable_softmax_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N : ℕ} [Nonempty (Fin K)] (β : ℝ)
    (ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hϑ : Measurable ϑ) (f : Fin N → Fin K) :
    Integrable (fun ω ↦ ∏ m : Fin N, softmaxExpertProb β (stdBasisArm K) (ϑ ω) (f m)) P :=
  integrable_of_nonneg_le
    (Finset.measurable_prod _ fun m _ ↦ measurable_softmaxExpertProb β ϑ hϑ (f m)) 1
    (fun _ ↦ Finset.prod_nonneg fun _m _ ↦ softmaxExpertProb_nonneg _ _ _ _)
    (fun _ ↦ finset_prod_le_one_of_nonneg (Finset.univ : Finset (Fin N))
      (fun _m _ ↦ softmaxExpertProb_nonneg _ _ _ _) (fun _m _ ↦ softmaxExpertProb_le_one _ _ _ _))

lemma integrable_one_sub_softmax_prod {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K N : ℕ} [Nonempty (Fin K)] (β : ℝ)
    (ϑ : Ω → EuclideanSpace ℝ (Fin K)) (hϑ : Measurable ϑ)
    (arm : Ω → Fin K) (harm : Measurable arm) :
    Integrable
      (fun ω ↦ ∏ _n : Fin N, (1 - softmaxExpertProb β (stdBasisArm K) (ϑ ω) (arm ω))) P := by
  have hsm_arm : Measurable fun ω ↦ softmaxExpertProb β (stdBasisArm K) (ϑ ω) (arm ω) := by
    rw [show (fun ω ↦ softmaxExpertProb β (stdBasisArm K) (ϑ ω) (arm ω)) =
        fun ω ↦ ∑ a : Fin K, if arm ω = a then
          softmaxExpertProb β (stdBasisArm K) (ϑ ω) a else 0 by ext ω; simp]
    exact Finset.measurable_sum _ fun a _ ↦ Measurable.ite
      (harm (measurableSet_singleton a)) (measurable_softmaxExpertProb β ϑ hϑ a) measurable_const
  exact integrable_of_nonneg_le
    (Finset.measurable_prod _ fun _ _ ↦ measurable_const.sub hsm_arm) 1
    (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (softmaxExpertProb_le_one _ _ _ _))
    (fun _ ↦ finset_prod_le_one_of_nonneg (Finset.univ : Finset (Fin N))
      (fun _ _ ↦ sub_nonneg.mpr (softmaxExpertProb_le_one _ _ _ _))
      (fun _ _ ↦ sub_le_self 1 (softmaxExpertProb_nonneg _ _ _ _)))

lemma measurable_card_nearOptimalSet {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ : Measurable θ) (a₁ : Fin K) (Δ : ℝ) :
    Measurable fun ω ↦ (nearOptimalSet (θ ω) a₁ Δ).card := by
  rw [show (fun ω ↦ (nearOptimalSet (θ ω) a₁ Δ).card) =
      fun ω ↦ ∑ b : Fin K, if (θ ω).ofLp a₁ - (θ ω).ofLp b ≤ Δ then 1 else 0 by
        ext ω; simp only [nearOptimalSet_def, Finset.card_filter, actionMeanReward_stdBasisArm]]
  exact Finset.measurable_sum _ fun b _ ↦ Measurable.ite
    (measurableSet_le ((measurable_euc_coord θ hθ a₁).sub (measurable_euc_coord θ hθ b))
      measurable_const) measurable_const measurable_const

lemma measurable_card_nearOptimalSet_opt {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ : Measurable θ)
    (optArm : Ω → Fin K) (hopt : Measurable optArm) (Δ : ℝ) :
    Measurable fun ω ↦ (nearOptimalSet (θ ω) (optArm ω) Δ).card := by
  rw [show (fun ω ↦ (nearOptimalSet (θ ω) (optArm ω) Δ).card) =
      fun ω ↦ ∑ a₁ : Fin K, if optArm ω = a₁ then (nearOptimalSet (θ ω) a₁ Δ).card else 0 by
        ext ω; simp]
  exact Finset.measurable_sum _ fun a₁ _ ↦ Measurable.ite
    (hopt (measurableSet_singleton a₁)) (measurable_card_nearOptimalSet θ hθ a₁ Δ) measurable_const

lemma measurable_card_demonstratedActions {Ω : Type*} [MeasurableSpace Ω] {K N : ℕ}
    (demoActions : Fin N → Ω → Fin K) (hdemo_meas : ∀ n : Fin N, Measurable (demoActions n)) :
    Measurable fun ω ↦ ((demonstratedActions (fun n ↦ demoActions n ω)).card : ℝ) := by
  refine (Measurable.of_discrete : Measurable fun n : ℕ ↦ (n : ℝ)).comp ?_
  rw [show (fun ω ↦ (demonstratedActions (fun n ↦ demoActions n ω)).card) =
      fun ω ↦ ∑ a : Fin K, if ∃ n : Fin N, demoActions n ω = a then 1 else 0 by
        ext ω; rw [← Finset.card_filter]; congr 1; ext a
        simp only [mem_demonstratedActions, Finset.mem_filter, Finset.mem_univ, true_and]]
  refine Finset.measurable_sum _ fun a _ ↦ Measurable.ite ?_ measurable_const measurable_const
  rw [show {ω | ∃ n : Fin N, demoActions n ω = a} =
    ⋃ n : Fin N, (demoActions n) ⁻¹' {a} by ext ω; simp]
  exact MeasurableSet.iUnion fun n ↦ (hdemo_meas n) (measurableSet_singleton a)

lemma gaussian_order_stat_slice_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (a₁ : Fin K) (E : Set (ℝ × (OtherArms K a₁ → ℝ))) (hE : MeasurableSet E) :
    P.real {ω | ((θ ω).ofLp a₁, fun b : OtherArms K a₁ ↦ (θ ω).ofLp b.1) ∈ E} =
      ∫ x : ℝ, (P.map (fun ω (b : OtherArms K a₁) ↦ (θ ω).ofLp b.1)).real
        (Prod.mk x ⁻¹' E) ∂gaussianReal 0 1 := by
  let Y_other : Ω → (OtherArms K a₁ → ℝ) := fun ω b ↦ (θ ω).ofLp b.1
  have hY_meas : Measurable Y_other :=
    Measurable.of_eval fun b ↦ measurable_euc_coord θ hθ_meas b.1
  have hind : IndepFun (fun ω ↦ (θ ω).ofLp a₁) Y_other P :=
    (hθ_indep.indepFun_finset₀ (f := fun i ω ↦ (θ ω).ofLp i)
      ({a₁} : Finset (Fin K)) (Finset.univ.erase a₁)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a₁ _))
      (fun i ↦ (hθ_law i).aemeasurable)).comp
      (measurable_pi_apply (⟨a₁, Finset.mem_singleton_self a₁⟩ : ↥({a₁} : Finset (Fin K))))
      measurable_id
  rw [show {ω | ((θ ω).ofLp a₁, Y_other ω) ∈ E} =
        (fun ω ↦ ((θ ω).ofLp a₁, Y_other ω)) ⁻¹' E from rfl,
      Measure.real,
      ← Measure.map_apply_of_aemeasurable ((hθ_law a₁).aemeasurable.prodMk hY_meas.aemeasurable) hE,
      hind.map_prod_eq_prod_map_map (hθ_law a₁).aemeasurable hY_meas.aemeasurable,
      (hθ_law a₁).map_eq, Measure.prod_apply hE,
      ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (Filter.Eventually.of_forall fun _ ↦ measure_lt_top _ _)]
  rfl

/-- Gaussian order-statistic / conditional Binomial disintegration (`appendix.tex`,
Eqs. `eqn:B_dis`–`eqn:B_prob`, `251`–`258`, and `339`–`351`): for $\theta \sim \mathcal{N}(0, I_K)$
and optimal arm $A^*$, the expectation of any function $g(|\mathcal{B}| - 1)$ equals
$\int_{\mathbb{R}} \mathbb{E}_{X \sim \mathrm{Bin}(K-1, q_\Delta(x))}[g(X)] \, K \Phi(x)^{K-1} \,
d\gamma(x)$. -/
theorem expected_nearOptimalSet_fn_eq_integral_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ}
    (θ : Ω → EuclideanSpace ℝ (Fin K)) (hθ_meas : Measurable θ)
    (hθ_law : ∀ i : Fin K, HasLaw (fun ω ↦ (θ ω).ofLp i) (gaussianReal 0 1) P)
    (hθ_indep : iIndepFun (fun i ω ↦ (θ ω).ofLp i) P)
    (optimalArm : Ω → Fin K) (hopt_meas : Measurable optimalArm)
    (hopt : IsOptimalArm (stdBasisArm K) θ optimalArm)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (g : ℕ → ℝ) :
    ∫ ω, g ((nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1) ∂P =
      ∫ x : ℝ, (∫ k : ℕ, g k ∂ProbabilityTheory.binomial (K - 1)
          ⟨slabConditionalProb Δ x, slabConditionalProb_nonneg Δ x,
            slabConditionalProb_le_one Δ x⟩) *
        ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 := by
  classical
  change _ = ∫ x : ℝ, (∫ k : ℕ, g k ∂ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)) *
    ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1
  have hties := ae_no_gaussian_ties θ hθ_law hθ_indep
  have harm_slice : ∀ a₁ : Fin K, ∀ k : ℕ, k ≤ K - 1 →
      P.real {ω | optimalArm ω = a₁ ∧ (nearOptimalSet (θ ω) a₁ Δ).card - 1 = k} =
      ∫ x : ℝ, ((ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) *
        (stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 := by
    intro a₁ k hk
    let T := Finset.univ.erase a₁
    have hT_card : T.card = K - 1 := by simp [T]
    have h_ae_set :
        {ω | optimalArm ω = a₁ ∧ (nearOptimalSet (θ ω) a₁ Δ).card - 1 = k} =ᵐ[P]
        {ω | (∀ b ∈ T, (θ ω).ofLp b ≤ (θ ω).ofLp a₁) ∧
          (T.filter fun b ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b).card = k} := by
      filter_upwards [hties] with ω hω
      have hcard_eq : (nearOptimalSet (θ ω) a₁ Δ).card - 1 =
          (T.filter fun b ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b).card := by
        have herase : (nearOptimalSet (θ ω) a₁ Δ).erase a₁ =
            T.filter fun b ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b := by
          ext b; simp only [T, Finset.mem_erase, mem_nearOptimalSet, Finset.mem_filter,
            Finset.mem_univ, actionMeanReward_stdBasisArm]
          exact ⟨fun ⟨hne, hle⟩ ↦ ⟨⟨hne, trivial⟩, sub_le_comm.mp hle⟩,
            fun ⟨⟨hne, _⟩, hle⟩ ↦ ⟨hne, sub_le_comm.mpr hle⟩⟩
        rw [← Finset.card_erase_of_mem (optimalArm_mem_nearOptimalSet (θ ω) a₁ hΔ), herase]
      rw [hcard_eq]
      refine and_congr_left fun _ ↦ ⟨fun heq b _ ↦ ?_, fun hall ↦ ?_⟩
      · have h1 := hopt ω b
        rw [heq, actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm] at h1; exact h1
      · by_contra hne
        have h2 := hopt ω a₁
        rw [actionMeanReward_stdBasisArm, actionMeanReward_stdBasisArm] at h2
        exact hω (optimalArm ω) a₁ hne
          (le_antisymm (hall (optimalArm ω) (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)) h2)
    rw [measureReal_congr h_ae_set]
    let Y_other : Ω → (OtherArms K a₁ → ℝ) := fun ω b ↦ (θ ω).ofLp b.1
    have hY_meas : Measurable Y_other :=
      Measurable.of_eval fun b ↦ measurable_euc_coord θ hθ_meas b.1
    let E : Set (ℝ × (OtherArms K a₁ → ℝ)) :=
      {p | (∀ b : OtherArms K a₁, p.2 b ≤ p.1) ∧
        (Finset.univ.filter fun b : OtherArms K a₁ ↦ p.1 - Δ ≤ p.2 b).card = k}
    have hE_meas : MeasurableSet E := by
      have h1 : MeasurableSet
          {p : ℝ × (OtherArms K a₁ → ℝ) | ∀ b : OtherArms K a₁, p.2 b ≤ p.1} := by
        rw [show {p : ℝ × (OtherArms K a₁ → ℝ) | ∀ b : OtherArms K a₁, p.2 b ≤ p.1} =
          ⋂ b : OtherArms K a₁, {p : ℝ × (OtherArms K a₁ → ℝ) | p.2 b ≤ p.1} by ext p; simp]
        exact MeasurableSet.iInter fun b ↦
          measurableSet_le ((measurable_pi_apply b).comp measurable_snd) measurable_fst
      have hcard_p : Measurable fun p : ℝ × (OtherArms K a₁ → ℝ) ↦
          (Finset.univ.filter fun b : OtherArms K a₁ ↦ p.1 - Δ ≤ p.2 b).card := by
        rw [show (fun p : ℝ × (OtherArms K a₁ → ℝ) ↦
              (Finset.univ.filter fun b : OtherArms K a₁ ↦ p.1 - Δ ≤ p.2 b).card) =
            fun p ↦ ∑ b : OtherArms K a₁, if p.1 - Δ ≤ p.2 b then 1 else 0 by
              ext p; simp only [Finset.card_filter]]
        exact Finset.measurable_sum _ fun b _ ↦ Measurable.ite
          (measurableSet_le (measurable_fst.sub measurable_const)
            ((measurable_pi_apply b).comp measurable_snd)) measurable_const measurable_const
      exact h1.inter (hcard_p (measurableSet_singleton k))
    have hpre_eq : {ω | (∀ b ∈ T, (θ ω).ofLp b ≤ (θ ω).ofLp a₁) ∧
        (T.filter fun b ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b).card = k} =
        {ω | ((θ ω).ofLp a₁, Y_other ω) ∈ E} := by
      ext ω; simp only [Set.mem_ofPred_eq, E, Y_other, T]
      refine and_congr ⟨fun h b ↦ h b.1 b.2, fun h b hb ↦ h ⟨b, hb⟩⟩ ?_
      have hcard_bij_eq :
          (Finset.univ.filter fun b : OtherArms K a₁ ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b.1).card =
            (T.filter fun b ↦ (θ ω).ofLp a₁ - Δ ≤ (θ ω).ofLp b).card := by
        refine Finset.card_bij (i := fun b _ ↦ b.1)
          (fun b hb ↦ Finset.mem_filter.mpr ⟨show b.1 ∈ T from b.2, (Finset.mem_filter.mp hb).2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun b hb ↦ ?_)
        obtain ⟨hbT, hlt⟩ := Finset.mem_filter.mp hb
        exact ⟨⟨b, hbT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      rw [hcard_bij_eq]
    rw [hpre_eq, gaussian_order_stat_slice_prob θ hθ_meas hθ_law hθ_indep a₁ E hE_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hslice_eq : Prod.mk x ⁻¹' E =
        ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (OtherArms K a₁)),
          (⋂ b ∈ S, {y : OtherArms K a₁ → ℝ | y b ∈ Set.Icc (x - Δ) x}) ∩
          (⋂ b ∈ (Finset.univ : Finset (OtherArms K a₁)) \ S,
            {y : OtherArms K a₁ → ℝ | y b ∈ Set.Iio (x - Δ)}) := by
      ext y; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_iInter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_sdiff,
        Finset.mem_univ, Set.mem_Icc, Set.mem_Iio]
      refine ⟨fun ⟨hle, hcard⟩ ↦ ⟨Finset.univ.filter fun b : OtherArms K a₁ ↦ x - Δ ≤ y b, hcard,
        fun b hb ↦ ⟨(Finset.mem_filter.mp hb).2, hle b⟩,
        fun b hb ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hb
          exact hb⟩, ?_⟩
      rintro ⟨S, hScard, hin, hout⟩
      refine ⟨fun b ↦ if hbS : b ∈ S then (hin b hbS).2 else by linarith [hout b hbS], ?_⟩
      have hfilter : (Finset.univ.filter fun b : OtherArms K a₁ ↦ x - Δ ≤ y b) = S := by
        ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hlt ↦ by by_contra hnotS; linarith [hout b hnotS], fun hbS ↦ (hin b hbS).1⟩
      rw [hfilter, hScard]
    have hbu_slice := measureReal_biUnion_finset (μ := P.map Y_other)
      (s := Finset.powersetCard k (Finset.univ : Finset (OtherArms K a₁)))
      (f := fun S ↦ (⋂ b ∈ S, {y : OtherArms K a₁ → ℝ | y b ∈ Set.Icc (x - Δ) x}) ∩
        (⋂ b ∈ (Finset.univ : Finset (OtherArms K a₁)) \ S,
          {y : OtherArms K a₁ → ℝ | y b ∈ Set.Iio (x - Δ)}))
      (fun S₁ _ S₂ _ hne_S ↦ by
        change Disjoint _ _; rw [Set.disjoint_left]; intro y hy1 hy2
        simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_Icc, Set.mem_Iio] at hy1 hy2
        apply hne_S; ext b
        refine ⟨fun hb1 ↦ ?_, fun hb2 ↦ ?_⟩
        · by_contra hb2
          have h := hy2.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb2⟩)
          change y b < x - Δ at h
          linarith [(hy1.1 b hb1).1]
        · by_contra hb1
          have h := hy1.2 b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb1⟩)
          change y b < x - Δ at h
          linarith [(hy2.1 b hb2).1])
      (fun S _ ↦ MeasurableSet.inter
        (Finset.measurableSet_biInter S fun b _ ↦
          measurableSet_Icc.preimage (measurable_pi_apply b))
        (Finset.measurableSet_biInter (Finset.univ \ S) fun b _ ↦
          measurableSet_Iio.preimage (measurable_pi_apply b)))
    rw [hslice_eq, hbu_slice]
    have hterm_S : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (OtherArms K a₁)),
        (P.map Y_other).real
          ((⋂ b ∈ S, {y : OtherArms K a₁ → ℝ | y b ∈ Set.Icc (x - Δ) x}) ∩
            (⋂ b ∈ (Finset.univ : Finset (OtherArms K a₁)) \ S,
              {y : OtherArms K a₁ → ℝ | y b ∈ Set.Iio (x - Δ)})) =
          (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) ^ k *
            (gaussianReal 0 1).real (Set.Iic (x - Δ)) ^ (K - 1 - k) := by
      intro S hS; obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
      let S' : Finset (Fin K) := S.map ⟨Subtype.val, Subtype.val_injective⟩
      let Sc' : Finset (Fin K) :=
        ((Finset.univ : Finset (OtherArms K a₁)) \ S).map ⟨Subtype.val, Subtype.val_injective⟩
      have hdisj_S : Disjoint S' Sc' := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_map.mp hi1
        obtain ⟨b₂, hb₂, heq⟩ := Finset.mem_map.mp hi2
        have : b₁ = b₂ := Subtype.ext heq.symm; subst this
        exact (Finset.mem_sdiff.mp hb₂).2 hb₁
      have hpre_Y : Y_other ⁻¹'
          ((⋂ b ∈ S, {y : OtherArms K a₁ → ℝ | y b ∈ Set.Icc (x - Δ) x}) ∩
            (⋂ b ∈ (Finset.univ : Finset (OtherArms K a₁)) \ S,
              {y : OtherArms K a₁ → ℝ | y b ∈ Set.Iio (x - Δ)})) =
          ⋂ i ∈ S' ∪ Sc', (fun ω ↦ (θ ω).ofLp i) ⁻¹'
            (if i ∈ S' then Set.Icc (x - Δ) x else Set.Iio (x - Δ)) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
          Y_other, S', Sc', Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩ i (⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩)
          · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨b, hb, rfl⟩ hn]; exact h1 b hb
          · have hnS : ¬∃ b' ∈ S, b'.1 = b.1 := by
              rintro ⟨b', hb', heq⟩; have : b' = b := Subtype.ext heq; subst this
              exact (Finset.mem_sdiff.mp hb).2 hb'
            rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hnS]; exact h2 b hb
        · intro hall; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
          · have h := hall b.1 (Or.inl ⟨b, hb, rfl⟩)
            rwa [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨b, hb, rfl⟩ hn] at h
          · have h := hall b.1 (Or.inr ⟨b, hb, rfl⟩)
            have hnS : ¬∃ b' ∈ S, b'.1 = b.1 := by
              rintro ⟨b', hb', heq⟩; have : b' = b := Subtype.ext heq; subst this
              exact (Finset.mem_sdiff.mp hb).2 hb'
            rwa [ite_eq_right_iff.mpr fun hy ↦ absurd hy hnS] at h
      have hmeas_slice : MeasurableSet
          ((⋂ b ∈ S, {y : OtherArms K a₁ → ℝ | y b ∈ Set.Icc (x - Δ) x}) ∩
            (⋂ b ∈ (Finset.univ : Finset (OtherArms K a₁)) \ S,
              {y : OtherArms K a₁ → ℝ | y b ∈ Set.Iio (x - Δ)})) :=
        MeasurableSet.inter
          (Finset.measurableSet_biInter S fun b _ ↦
          measurableSet_Icc.preimage (measurable_pi_apply b))
          (Finset.measurableSet_biInter (Finset.univ \ S) fun b _ ↦
            measurableSet_Iio.preimage (measurable_pi_apply b))
      have hmeas_ite : ∀ i ∈ S' ∪ Sc',
          MeasurableSet (if i ∈ S' then Set.Icc (x - Δ) x else Set.Iio (x - Δ)) := fun i _ ↦ by
        split_ifs
        · exact measurableSet_Icc
        · exact measurableSet_Iio
      rw [map_measureReal_apply hY_meas hmeas_slice, hpre_Y, Measure.real,
        hθ_indep.measure_inter_preimage_eq_mul (S' ∪ Sc') hmeas_ite,
        ENNReal.toReal_prod, Finset.prod_union hdisj_S]
      have hprod_eval : ∀ (U : Finset (Fin K)) (I_set : Set ℝ), MeasurableSet I_set →
          (∀ i ∈ U, (if i ∈ S' then Set.Icc (x - Δ) x else Set.Iio (x - Δ)) = I_set) →
          ∏ i ∈ U, (P ((fun ω ↦ (θ ω).ofLp i) ⁻¹'
            (if i ∈ S' then Set.Icc (x - Δ) x else Set.Iio (x - Δ)))).toReal =
            (gaussianReal 0 1).real I_set ^ U.card := by
        intro U I_set hI hU
        have h1 : ∀ i ∈ U, (P ((fun ω ↦ (θ ω).ofLp i) ⁻¹'
            (if i ∈ S' then Set.Icc (x - Δ) x else Set.Iio (x - Δ)))).toReal =
            (gaussianReal 0 1).real I_set := fun i hi ↦ by
          rw [hU i hi, ← Measure.real,
            ← map_measureReal_apply (measurable_euc_coord θ hθ_meas i) hI, (hθ_law i).map_eq]
        rw [Finset.prod_congr rfl h1, Finset.prod_const]
      have hIcc_Ioc : (gaussianReal 0 1).real (Set.Icc (x - Δ) x) =
          (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) := by
        have hunion : Set.Icc (x - Δ) x = {x - Δ} ∪ Set.Ioc (x - Δ) x := by
          ext z; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
          exact ⟨fun ⟨h1, h2⟩ ↦
              (eq_or_lt_of_le h1).elim (fun h ↦ Or.inl h.symm) fun hlt ↦ Or.inr ⟨hlt, h2⟩,
            fun h ↦ h.elim (fun heq ↦ ⟨heq.ge, by linarith⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
        rw [hunion, measureReal_union (by simp) measurableSet_Ioc,
          gaussianReal_singleton (x - Δ), zero_add]
      have hIio_Iic : (gaussianReal 0 1).real (Set.Iio (x - Δ)) =
          (gaussianReal 0 1).real (Set.Iic (x - Δ)) := by
        rw [← Set.Iio_union_right,
          measureReal_union (by simp) (measurableSet_singleton (x - Δ)),
          gaussianReal_singleton (x - Δ), add_zero]
      rw [hprod_eval S' (Set.Icc (x - Δ) x) measurableSet_Icc
          (fun i hi ↦ ite_eq_left_iff.mpr fun hn ↦ absurd hi hn),
        hprod_eval Sc' (Set.Iio (x - Δ)) measurableSet_Iio
          (fun i hi ↦
            ite_eq_right_iff.mpr fun hy ↦ absurd hy (Finset.disjoint_right.mp hdisj_S hi)),
        hIcc_Ioc, hIio_Iic]
      have hS'_card : S'.card = k := by simp [S', hScard]
      have hSc'_card : Sc'.card = K - 1 - k := by
        simp only [Sc', Finset.card_map, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
          Fintype.card_coe, hScard]
        rw [Finset.card_erase_of_mem (Finset.mem_univ a₁), Finset.card_univ, Fintype.card_fin]
      rw [hS'_card, hSc'_card]
    rw [Finset.sum_congr rfl hterm_S, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_coe, hT_card, nsmul_eq_mul, binomial_real_singleton]
    have hIic_decomp : (gaussianReal 0 1).real (Set.Iic (x - Δ)) =
        stdNormalCDF x - (gaussianReal 0 1).real (Set.Ioc (x - Δ) x) := by
      rw [stdNormalCDF_eq_measureReal_Iic, ← Set.Iic_union_Ioc_eq_Iic (by linarith : x - Δ ≤ x),
        measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]; ring
    have h1_sub : 1 - slabConditionalProb Δ x =
        (gaussianReal 0 1).real (Set.Iic (x - Δ)) / stdNormalCDF x := by
      rw [slabConditionalProb_def, hIic_decomp]; field_simp [ne_of_gt (stdNormalCDF_pos x)]
    have hΦ_ne : stdNormalCDF x ≠ 0 := ne_of_gt (stdNormalCDF_pos x)
    have hpow_eq :
        stdNormalCDF x ^ k * stdNormalCDF x ^ (K - 1 - k) = stdNormalCDF x ^ (K - 1) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    calc ((K - 1).choose k : ℝ) *
          ((gaussianReal 0 1).real (Set.Ioc (x - Δ) x) ^ k *
            (gaussianReal 0 1).real (Set.Iic (x - Δ)) ^ (K - 1 - k))
        = ((K - 1).choose k : ℝ) *
            ((gaussianReal 0 1).real (Set.Ioc (x - Δ) x) ^ k / stdNormalCDF x ^ k) *
            ((gaussianReal 0 1).real (Set.Iic (x - Δ)) ^ (K - 1 - k) /
              stdNormalCDF x ^ (K - 1 - k)) *
            (stdNormalCDF x ^ k * stdNormalCDF x ^ (K - 1 - k)) := by
          field_simp [pow_ne_zero k hΦ_ne, pow_ne_zero (K - 1 - k) hΦ_ne]
      _ = ((K - 1).choose k : ℝ) * slabConditionalProb Δ x ^ k *
            (1 - slabConditionalProb Δ x) ^ (K - 1 - k) * stdNormalCDF x ^ (K - 1) := by
          rw [hpow_eq, h1_sub, slabConditionalProb_def, div_pow, div_pow]
  have hpart : ∀ k : ℕ, k ≤ K - 1 →
      P.real {ω | (nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1 = k} =
        ∫ x : ℝ, ((ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) *
          ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1 := by
    intro k hk
    have hbu := measureReal_biUnion_finset (μ := P) (s := (Finset.univ : Finset (Fin K)))
      (f := fun a₁ ↦ {ω | optimalArm ω = a₁ ∧ (nearOptimalSet (θ ω) a₁ Δ).card - 1 = k})
      (fun _ _ _ _ hne_a ↦ by
        change Disjoint _ _; rw [Set.disjoint_left]; intro ω h1 h2
        exact hne_a (h1.1.symm.trans h2.1))
      (fun a₁ _ ↦ (hopt_meas (measurableSet_singleton a₁)).inter
        (((measurable_card_nearOptimalSet θ hθ_meas a₁ Δ).sub_const 1)
          (measurableSet_singleton k)))
    rw [show {ω | (nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1 = k} =
        ⋃ a₁ ∈ (Finset.univ : Finset (Fin K)),
          {ω | optimalArm ω = a₁ ∧ (nearOptimalSet (θ ω) a₁ Δ).card - 1 = k} by
            ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
            exact ⟨fun h ↦ ⟨optimalArm ω, Finset.mem_univ _, rfl, h⟩,
              fun ⟨a₁, _, ha₁, h⟩ ↦ ha₁ ▸ h⟩, hbu]
    rw [Finset.sum_congr rfl fun a₁ _ ↦ harm_slice a₁ k hk]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
  have hmeas_idx : Measurable fun ω ↦ (nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1 :=
    (measurable_card_nearOptimalSet_opt θ hθ_meas optimalArm hopt_meas Δ).sub_const 1
  have hsum_ω : (fun ω ↦ g ((nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1)) =
      fun ω ↦ ∑ k ∈ Finset.Iic (K - 1),
        {ω' | (nearOptimalSet (θ ω') (optimalArm ω') Δ).card - 1 = k}.indicator
          (fun _ ↦ g k) ω := by
    ext ω
    have hle_K : (nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1 ≤ K - 1 := by
      have := Finset.card_le_univ (nearOptimalSet (θ ω) (optimalArm ω) Δ)
      simp only [Fintype.card_fin] at this; omega
    rw [Finset.sum_eq_single (s := Finset.Iic (K - 1))
      ((nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1)]
    · simp
    · intro k _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_Iic.mpr hle_K) hnot
  simp_rw [hsum_ω]
  rw [integral_finset_sum_aux (s := Finset.Iic (K - 1))
    (f := fun k ω ↦ {ω' | (nearOptimalSet (θ ω') (optimalArm ω') Δ).card - 1 = k}.indicator
      (fun _ ↦ g k) ω)
    fun k _ ↦ (integrable_const (g k)).indicator (hmeas_idx (measurableSet_singleton k))]
  have hterm_ω : ∀ k ∈ Finset.Iic (K - 1),
      ∫ ω, {ω' | (nearOptimalSet (θ ω') (optimalArm ω') Δ).card - 1 = k}.indicator
        (fun _ ↦ g k) ω ∂P =
      (∫ x : ℝ, ((ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) *
        ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ∂gaussianReal 0 1) * g k := fun k hk ↦ by
    change ∫ ω, ((fun ω' ↦ (nearOptimalSet (θ ω') (optimalArm ω') Δ).card - 1) ⁻¹' {k}).indicator
      (fun _ ↦ g k) ω ∂P = _
    rw [integral_indicator (hmeas_idx (measurableSet_singleton k)), integral_const, smul_eq_mul,
      Measure.real, Measure.restrict_apply_univ, ← Measure.real]
    change P.real {ω | (nearOptimalSet (θ ω) (optimalArm ω) Δ).card - 1 = k} * g k = _
    rw [hpart k (Finset.mem_Iic.mp hk)]
  rw [Finset.sum_congr rfl hterm_ω]
  have hint_x : ∀ k ∈ Finset.Iic (K - 1),
      Integrable (fun x : ℝ ↦ ((ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) *
        ((K : ℝ) * stdNormalCDF x ^ (K - 1)) * g k) (gaussianReal 0 1) := by
    intro k _
    have hq_meas := measurable_slabConditionalProb Δ
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) ((K : ℝ) * |g k|)
      (Filter.Eventually.of_forall fun x ↦ ?_)
    · have hbin_fn : (fun x : ℝ ↦ (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) =
          fun x ↦ ((K - 1).choose k : ℝ) * slabConditionalProb Δ x ^ k *
            (1 - slabConditionalProb Δ x) ^ (K - 1 - k) := by
        ext x; exact binomial_real_singleton _ _ _
      rw [show (fun x : ℝ ↦ (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k} *
            ((K : ℝ) * stdNormalCDF x ^ (K - 1)) * g k) =
          fun x ↦ (((K - 1).choose k : ℝ) * slabConditionalProb Δ x ^ k *
            (1 - slabConditionalProb Δ x) ^ (K - 1 - k)) *
            ((K : ℝ) * stdNormalCDF x ^ (K - 1)) * g k by ext x; rw [congr_fun hbin_fn x]]
      exact (((measurable_const.mul (hq_meas.pow_const k)).mul
        ((measurable_const.sub hq_meas).pow_const (K - 1 - k))).mul
        (measurable_const.mul (measurable_stdNormalCDF.pow_const (K - 1)))).mul measurable_const
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hb1 : (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k} ≤ 1 := by
        rw [Measure.real]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one, ← measure_univ (μ := ProbabilityTheory.binomial (K - 1) _)];
              exact measure_mono (Set.subset_univ _))
      have hΦ0 : 0 ≤ stdNormalCDF x ^ (K - 1) := pow_nonneg (stdNormalCDF_nonneg x) _
      have hΦ1 : stdNormalCDF x ^ (K - 1) ≤ 1 :=
        pow_le_one₀ (stdNormalCDF_nonneg x) (stdNormalCDF_le_one x)
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg K) hΦ0)]
      have h12 : (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k} *
          ((K : ℝ) * stdNormalCDF x ^ (K - 1)) ≤ (K : ℝ) := by
        have hK0 : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
        calc (ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k} *
              ((K : ℝ) * stdNormalCDF x ^ (K - 1))
            ≤ 1 * ((K : ℝ) * 1) :=
              mul_le_mul hb1 (mul_le_mul_of_nonneg_left hΦ1 hK0) (mul_nonneg hK0 hΦ0) zero_le_one
          _ = (K : ℝ) := by ring
      exact mul_le_mul_of_nonneg_right h12 (abs_nonneg (g k))
  rw [Finset.sum_congr rfl (fun k _ ↦ (integral_mul_const (g k) _).symm),
    ← integral_finset_sum_aux (s := Finset.Iic (K - 1))
    (f := fun k x ↦ ((ProbabilityTheory.binomial (K - 1) (slabProbI Δ x)).real {k}) *
      ((K : ℝ) * stdNormalCDF x ^ (K - 1)) * g k) hint_x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_binomial g]; simp only [smul_eq_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [binomial_real_singleton]; ring


end GaussianBanditInformativeSet

end Papers.arxiv_2302_03319
