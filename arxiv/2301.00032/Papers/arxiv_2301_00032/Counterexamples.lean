module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aolin Xu, Peng Guan, "Bayesian Learning for
   Dynamic Inference", arXiv:2301.00032 (v1), https://arxiv.org/abs/2301.00032. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2301_00032.BellmanDefs
public import Papers.arxiv_2301_00032.Blackwell

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Non-Attainment Counterexamples and Continuous-Action Dynamic-Inference Models

This module formalizes two sets of genuine-carrier results for `arXiv:2301.00032v1` (*Bayesian
Learning for Dynamic Inference*, Aolin Xu and Peng Guan):

1. **Logistic non-attainment counterexamples on $\mathbb{R}$**: Under the smooth, strictly
   positive, globally bounded loss $(1 + e^{\hat y})^{-1} \in (0, 1)$ on standard Borel real
   spaces $W = Z = X = Y = \widehat{Y} = \mathbb{R}$, the risk infima and Bellman state values
   equal $0$, yet no measurable estimator, offline strategy, online strategy, or Bellman
   $\arg\min$ selector attains the infimum on non-compact $\widehat{Y} = \mathbb{R}$.
2. **Two-round continuous-action ($\widehat{Y} = \mathbb{R}$) active-steering witnesses**: On
   $W = Z = X = Y = \mathrm{Bool}$ and $\widehat{Y} = \mathbb{R}$ with bounded continuous
   contextual loss and symmetric Bernoulli$(1/2)$ parameter prior, explicit measurable strategies
   satisfy `IsOfflineBellmanOptimal` and `IsOnlineBellmanOptimal` while steering round-$2$
   observations away from the myopic single-round Bayes estimate.

## Main declarations

* `Papers.«arxiv-2301.00032».logisticTailLoss2`, `Papers.«arxiv-2301.00032».logisticTailLoss3`,
  `Papers.«arxiv-2301.00032».iInf_logisticTail`,
  `Papers.«arxiv-2301.00032».integral_logisticTail_pos`.
* `Papers.«arxiv-2301.00032».not_exists_isLeast_blackwell_logistic`,
  `Papers.«arxiv-2301.00032».not_exists_offlineBellmanOptimal_logistic`,
  `Papers.«arxiv-2301.00032».not_exists_isLeast_offlineInferenceLoss_logistic`,
  `Papers.«arxiv-2301.00032».not_exists_onlineBellmanOptimal_logistic`,
  `Papers.«arxiv-2301.00032».not_exists_isLeast_onlineInferenceLoss_logistic`,
  `Papers.«arxiv-2301.00032».logistic_nonattainment_twoRound_real`.
* `Papers.«arxiv-2301.00032».steeringLoss`, `Papers.«arxiv-2301.00032».steeringOfflineStrategy`,
  `Papers.«arxiv-2301.00032».steeringOnlineStrategy`,
  `Papers.«arxiv-2301.00032».isOfflineBellmanOptimal_steeringOfflineStrategy`,
  `Papers.«arxiv-2301.00032».isOnlineBellmanOptimal_steeringOnlineStrategy`.

## Source correspondence

* `BL_DI_v1.tex`, Section 2.2 (line 237): active observation steering vs. myopic estimation.
* `BL_DI_v1.tex`, Section 3: Eq. `eq:problem_LDI` (line 277), Lemma 3 (`lm:gen_Blackwell`, lines
  352–357), Theorem 2 (`th:Markov_LDI`, lines 452–455), Eqs. `eq:dp_LDI_V`–`eq:dp_LDI_policy`
  (lines 483–489), Theorem 3 (`th:opt_dp_LDI`, lines 500–508), and Corollary 1 (lines 549–555).
* `BL_DI_v1.tex`, Section 4: Eq. `eq:problem_onLDI` (line 595), Theorem 5 (`th:Markov_onLDI`,
  lines 780–783), Eqs. `eq:dp_onLDI_V`–`eq:dp_onLDI_policy` (lines 811–817), Theorem 6
  (`th:opt_dp_onLDI`, lines 828–836), and Corollary 2 (lines 891–897).

## Formalization notes

Provides compiling real-space counterexamples showing that unguarded $\min$ and $\arg\min$
operations over non-compact $\widehat{Y}$ need not be attained even for smooth bounded losses; see
`Papers/arxiv-2301.00032/README.md` (`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2301_00032

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

section LogisticLossReal

/-- Two-argument smooth bounded logistic tail loss $(y, \hat y) \mapsto (1 + e^{\hat y})^{-1}$. -/
def logisticTailLoss2 (p : ℝ × ℝ) : ℝ := (1 + Real.exp p.2)⁻¹

lemma logisticTailLoss2_def :
    logisticTailLoss2 = fun p : ℝ × ℝ ↦ (1 + Real.exp p.2)⁻¹ := by rfl

@[simp]
lemma logisticTailLoss2_apply (p : ℝ × ℝ) :
    logisticTailLoss2 p = (1 + Real.exp p.2)⁻¹ := by rfl

/-- Three-argument smooth bounded logistic tail loss
$(x, y, \hat y) \mapsto (1 + e^{\hat y})^{-1}$. -/
def logisticTailLoss3 (q : ℝ × ℝ × ℝ) : ℝ := (1 + Real.exp q.2.2)⁻¹

lemma logisticTailLoss3_def :
    logisticTailLoss3 = fun q : ℝ × ℝ × ℝ ↦ (1 + Real.exp q.2.2)⁻¹ := by rfl

@[simp]
lemma logisticTailLoss3_apply (q : ℝ × ℝ × ℝ) :
    logisticTailLoss3 q = (1 + Real.exp q.2.2)⁻¹ := by rfl

private lemma measurable_logisticScalar : Measurable (fun c : ℝ ↦ (1 + Real.exp c)⁻¹) :=
  (Continuous.inv₀ (continuous_const.add Real.continuous_exp) fun c ↦ by
    simp; linarith [Real.exp_pos c]).measurable

private lemma logisticScalar_bounds (c : ℝ) :
    0 < (1 + Real.exp c)⁻¹ ∧ (1 + Real.exp c)⁻¹ < 1 ∧ |(1 + Real.exp c)⁻¹| ≤ 1 := by
  have hp : 0 < (1 + Real.exp c)⁻¹ := by positivity
  have hlt : (1 + Real.exp c)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos c])
  exact ⟨hp, hlt, by rw [abs_of_pos hp]; exact hlt.le⟩

/-- Borel measurability of `logisticTailLoss2`. -/
@[fun_prop]
theorem measurable_logisticTailLoss2 : Measurable logisticTailLoss2 :=
  measurable_logisticScalar.comp measurable_snd

/-- Strict positivity of `logisticTailLoss2` on $\mathbb{R} \times \mathbb{R}$. -/
theorem logisticTailLoss2_pos (p : ℝ × ℝ) : 0 < logisticTailLoss2 p :=
  (logisticScalar_bounds p.2).1

/-- Uniform global bound $|\mathrm{logisticTailLoss2}(p)| \le 1$. -/
theorem abs_logisticTailLoss2_le_one (p : ℝ × ℝ) : |logisticTailLoss2 p| ≤ 1 :=
  (logisticScalar_bounds p.2).2.2

/-- Borel measurability of `logisticTailLoss3`. -/
@[fun_prop]
theorem measurable_logisticTailLoss3 : Measurable logisticTailLoss3 :=
  measurable_logisticScalar.comp (measurable_snd.comp measurable_snd)

/-- Strict positivity of `logisticTailLoss3` on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$. -/
theorem logisticTailLoss3_pos (q : ℝ × ℝ × ℝ) : 0 < logisticTailLoss3 q :=
  (logisticScalar_bounds q.2.2).1

/-- Uniform global bound $|\mathrm{logisticTailLoss3}(q)| \le 1$. -/
theorem abs_logisticTailLoss3_le_one (q : ℝ × ℝ × ℝ) : |logisticTailLoss3 q| ≤ 1 :=
  (logisticScalar_bounds q.2.2).2.2

private lemma mul_logisticScalar_lt {A v : ℝ} (hv : 0 < v) :
    A * (1 + Real.exp (A / v))⁻¹ < v := by
  have hexp : A / v < 1 + Real.exp (A / v) := by linarith [Real.add_one_le_exp (A / v)]
  rw [← div_eq_mul_inv, div_lt_iff₀ (by linarith [Real.exp_pos (A / v)])]
  have hmul := mul_lt_mul_of_pos_right hexp hv
  rwa [div_mul_cancel₀ A hv.ne', mul_comm] at hmul

private lemma sInf_eq_zero_and_not_isLeast {S : Set ℝ} {A : ℝ}
    (hpos : ∀ r ∈ S, 0 < r) (hmem : ∀ c : ℝ, A * (1 + Real.exp c)⁻¹ ∈ S) :
    sInf S = 0 ∧ ¬ ∃ v : ℝ, IsLeast S v := by
  have hbdd : BddBelow S := ⟨0, fun r hr ↦ (hpos r hr).le⟩
  have hsInf : sInf S = 0 := by
    refine le_antisymm ?_ (le_csInf ⟨_, hmem 0⟩ fun r hr ↦ (hpos r hr).le)
    by_contra hlt
    exact (csInf_le hbdd (hmem (A / sInf S))).not_gt (mul_logisticScalar_lt (lt_of_not_ge hlt))
  exact ⟨hsInf, fun ⟨v, hv_mem, hv_lb⟩ ↦
    (hv_lb (hmem (A / v))).not_gt (mul_logisticScalar_lt (hpos v hv_mem))⟩

/-- The infimum of $(1 + e^c)^{-1}$ over $c \in \mathbb{R}$ equals $0$. -/
theorem iInf_logisticTail : (⨅ c : ℝ, (1 + Real.exp c)⁻¹) = 0 := by
  rw [iInf]
  exact (sInf_eq_zero_and_not_isLeast (S := range fun c : ℝ ↦ (1 + Real.exp c)⁻¹) (A := 1)
    (by rintro _ ⟨c, rfl⟩; exact (logisticScalar_bounds c).1) (fun c ↦ ⟨c, by simp⟩)).1

private lemma integrable_logisticComp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    Integrable (fun ω ↦ (1 + Real.exp (g ω))⁻¹) μ :=
  Integrable.of_bound (measurable_logisticScalar.comp hg).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (logisticScalar_bounds _).2.2)

/-- On any probability space $(\Omega, P)$ and for any measurable map $g : \Omega \to \mathbb{R}$,
the expectation $\int (1 + e^{g(\omega)})^{-1}\,\mathrm{d}P(\omega)$ is strictly positive. -/
theorem integral_logisticTail_pos {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {g : Ω → ℝ} (hg : Measurable g) :
    0 < ∫ ω, (1 + Real.exp (g ω))⁻¹ ∂P := by
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (1 + Real.exp (g ω))⁻¹ :=
    Eventually.of_forall fun ω ↦ (logisticScalar_bounds (g ω)).1.le
  have hsupp : Function.support (fun ω ↦ (1 + Real.exp (g ω))⁻¹) = univ :=
    eq_univ_of_forall fun ω ↦ (logisticScalar_bounds (g ω)).1.ne'
  rw [integral_pos_iff_support_of_nonneg_ae hnonneg (integrable_logisticComp P hg), hsupp]
  simp

private lemma integrable_logisticFinSum {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} {g : Fin n → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) :
    Integrable (fun ω ↦ ∑ i : Fin n, (1 + Real.exp (g i ω))⁻¹) μ := by
  have hmeas : Measurable (fun ω ↦ ∑ i : Fin n, (1 + Real.exp (g i ω))⁻¹) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_logisticScalar.comp (hg i)
  refine Integrable.of_bound hmeas.aestronglyMeasurable (n : ℝ) (Eventually.of_forall fun _ ↦ ?_)
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ (logisticScalar_bounds _).1.le)]
  exact (Finset.sum_le_sum fun _ _ ↦ (logisticScalar_bounds _).2.1.le).trans_eq (by simp)

private lemma integral_logisticFinSum_pos {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {g : Fin n → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) :
    0 < ∫ ω, (∑ i : Fin n, (1 + Real.exp (g i ω))⁻¹) ∂μ := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine (integral_logisticTail_pos μ (hg i₀)).trans_le
    (integral_mono (integrable_logisticComp μ (hg i₀)) (integrable_logisticFinSum μ hg) fun ω ↦ ?_)
  exact Finset.single_le_sum (f := fun i : Fin n ↦ (1 + Real.exp (g i ω))⁻¹)
    (fun _ _ ↦ (logisticScalar_bounds _).1.le) (Finset.mem_univ i₀)

/-- Continuous Lebesgue probability measure on $(0, 1) \subseteq \mathbb{R}$. -/
def unitUniformReal : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

/-- `unitUniformReal` is a probability measure on $\mathbb{R}$. -/
scoped instance instIsProbabilityMeasureUnitUniformReal : IsProbabilityMeasure unitUniformReal :=
  ⟨by simp [unitUniformReal]⟩

end LogisticLossReal

section NonAttainmentTheorems

/-- Under `logisticTailLoss2` on $\mathbb{R} \times \mathbb{R}$, both `measurableRiskSet` and
`sufficientRiskSet` have infimum $0$, yet neither risk set contains a least element. -/
theorem not_exists_isLeast_blackwell_logistic {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X_rv : Ω → ℝ} {f : ℝ → ℝ}
    (hX : Measurable X_rv) (hf : Measurable f) :
    sInf (measurableRiskSet P X_rv f logisticTailLoss2) = 0 ∧
      sInf (sufficientRiskSet P X_rv f logisticTailLoss2) = 0 ∧
      (¬ ∃ v : ℝ, IsLeast (measurableRiskSet P X_rv f logisticTailLoss2) v) ∧
      (¬ ∃ v : ℝ, IsLeast (sufficientRiskSet P X_rv f logisticTailLoss2) v) := by
  have hpos_meas : ∀ r ∈ measurableRiskSet P X_rv f logisticTailLoss2, 0 < r := by
    intro r hr; rw [mem_measurableRiskSet_iff] at hr; rcases hr with ⟨g, hg, rfl⟩
    simpa only [logisticTailLoss2_apply] using
      integral_logisticTail_pos (g := fun ω ↦ g (X_rv ω)) P (hg.comp hX)
  have hconst_suff : ∀ c : ℝ,
      1 * (1 + Real.exp c)⁻¹ ∈ sufficientRiskSet P X_rv f logisticTailLoss2 := fun c ↦ by
    rw [mem_sufficientRiskSet_iff]; exact ⟨fun _ ↦ c, measurable_const, by simp⟩
  have hsub := sufficientRiskSet_subset_measurableRiskSet P X_rv hf logisticTailLoss2
  obtain ⟨hsInf_suff, hno_suff⟩ := sInf_eq_zero_and_not_isLeast
    (fun r hr ↦ hpos_meas r (hsub hr)) hconst_suff
  obtain ⟨hsInf_meas, hno_meas⟩ := sInf_eq_zero_and_not_isLeast hpos_meas
    (fun c ↦ hsub (hconst_suff c))
  exact ⟨hsInf_meas, hsInf_suff, hno_meas, hno_suff⟩

/-- Under `logisticTailLoss3`, the posterior expected single-round loss equals
$(1 + e^{\hat y})^{-1}$ for every Markov kernel `P_YXW`, belief $\pi$, and state $x$. -/
theorem posteriorExpectedLoss_logisticTailLoss3
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (π : ProbabilityMeasure ℝ) (x yhat : ℝ) :
    posteriorExpectedLoss P_YXW logisticTailLoss3 π x yhat = (1 + Real.exp yhat)⁻¹ := by
  simp [posteriorExpectedLoss_apply]

private lemma offlineOptQ_logistic_aux {n : ℕ}
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d → ∀ (π : ProbabilityMeasure ℝ) (x yhat : ℝ),
      offlineOptQ P_YXW K_X logisticTailLoss3 i π x yhat = (1 + Real.exp yhat)⁻¹
  | 0, i, _, π, x, yhat => by
      rw [offlineOptQ_of_last P_YXW K_X logisticTailLoss3 (by omega),
        posteriorExpectedLoss_logisticTailLoss3]
  | d + 1, i, _, π, x, yhat => by
      have hlt : i.1 + 1 < n := by omega
      rw [offlineOptQ_of_lt P_YXW K_X logisticTailLoss3 hlt,
        posteriorExpectedLoss_logisticTailLoss3]
      have hV : ∀ x' : ℝ, offlineOptV P_YXW K_X logisticTailLoss3 ⟨i.1 + 1, hlt⟩ π x' = 0 := by
        intro x'; rw [offlineOptV_def]
        simp_rw [offlineOptQ_logistic_aux P_YXW K_X d ⟨i.1 + 1, hlt⟩ (by simp; omega) π x',
          iInf_logisticTail]
      simp [hV]

/-- Under `logisticTailLoss3` on $\mathbb{R}$, $V^*_{m,i}(\pi, x) = 0$ in every round $i$. -/
theorem offlineOptV_logisticTailLoss3 {n : ℕ}
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ)
    (i : Fin n) (π : ProbabilityMeasure ℝ) (x : ℝ) :
    offlineOptV P_YXW K_X logisticTailLoss3 i π x = 0 := by
  rw [offlineOptV_def]
  simp_rw [offlineOptQ_logistic_aux P_YXW K_X (n - 1 - i.1) i rfl π x, iInf_logisticTail]

/-- For $n \ge 1$ rounds on $\mathbb{R}$ with `logisticTailLoss3`, no `MarkovOfflineStrategy`
satisfies `IsOfflineBellmanOptimal`. -/
theorem not_exists_offlineBellmanOptimal_logistic {n : ℕ} (hn : 0 < n)
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) :
    ¬ ∃ ψ_star : MarkovOfflineStrategy ℝ ℝ ℝ n,
      IsOfflineBellmanOptimal P_YXW K_X logisticTailLoss3 ψ_star := by
  rintro ⟨ψ_star, hopt⟩
  let π₀ : ProbabilityMeasure ℝ := unitUniformReal.toProbabilityMeasure
  let i₀ : Fin n := ⟨0, hn⟩
  set c := ψ_star.estimator i₀ (π₀, 0)
  have hle := (isOfflineBellmanOptimal_iff P_YXW K_X logisticTailLoss3 ψ_star).1 hopt i₀ π₀ 0
    (c + 1)
  rw [offlineOptQ_logistic_aux P_YXW K_X _ i₀ rfl,
    offlineOptQ_logistic_aux P_YXW K_X _ i₀ rfl] at hle
  exact hle.not_gt
    (inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.2 (lt_add_one c)]))

private lemma onlineOptQ_logistic_aux {n : ℕ}
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) :
    ∀ (d : ℕ) (i : Fin n), n - 1 - i.1 = d → ∀ (π : ProbabilityMeasure ℝ) (x yhat : ℝ),
      onlineOptQ P_YXW K_X logisticTailLoss3 i π x yhat = (1 + Real.exp yhat)⁻¹
  | 0, i, _, π, x, yhat => by
      rw [onlineOptQ_of_last P_YXW K_X logisticTailLoss3 (by omega),
        posteriorExpectedLoss_logisticTailLoss3]
  | d + 1, i, _, π, x, yhat => by
      have hlt : i.1 + 1 < n := by omega
      rw [onlineOptQ_of_lt P_YXW K_X logisticTailLoss3 hlt,
        posteriorExpectedLoss_logisticTailLoss3]
      have hV : ∀ (π' : ProbabilityMeasure ℝ) (x' : ℝ),
          onlineOptV P_YXW K_X logisticTailLoss3 ⟨i.1 + 1, hlt⟩ π' x' = 0 := by
        intro π' x'; rw [onlineOptV_def]
        simp_rw [onlineOptQ_logistic_aux P_YXW K_X d ⟨i.1 + 1, hlt⟩ (by simp; omega) π' x',
          iInf_logisticTail]
      simp [hV]

/-- Under `logisticTailLoss3` on $\mathbb{R}$, $V^*_i(\pi, x) = 0$ in every round $i$. -/
theorem onlineOptV_logisticTailLoss3 {n : ℕ}
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ)
    (i : Fin n) (π : ProbabilityMeasure ℝ) (x : ℝ) :
    onlineOptV P_YXW K_X logisticTailLoss3 i π x = 0 := by
  rw [onlineOptV_def]
  simp_rw [onlineOptQ_logistic_aux P_YXW K_X (n - 1 - i.1) i rfl π x, iInf_logisticTail]

/-- For $n \ge 1$ rounds on $\mathbb{R}$ with `logisticTailLoss3`, no `MarkovOnlineStrategy`
satisfies `IsOnlineBellmanOptimal`. -/
theorem not_exists_onlineBellmanOptimal_logistic {n : ℕ} (hn : 0 < n)
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) :
    ¬ ∃ ψ_star : MarkovOnlineStrategy ℝ ℝ ℝ n,
      IsOnlineBellmanOptimal P_YXW K_X logisticTailLoss3 ψ_star := by
  rintro ⟨ψ_star, hopt⟩
  let π₀ : ProbabilityMeasure ℝ := unitUniformReal.toProbabilityMeasure
  let i₀ : Fin n := ⟨0, hn⟩
  set c := ψ_star.estimator i₀ (π₀, 0)
  have hle := (isOnlineBellmanOptimal_iff P_YXW K_X logisticTailLoss3 ψ_star).1 hopt i₀ π₀ 0 (c + 1)
  rw [onlineOptQ_logistic_aux P_YXW K_X _ i₀ rfl,
    onlineOptQ_logistic_aux P_YXW K_X _ i₀ rfl] at hle
  exact hle.not_gt
    (inv_strictAnti₀ (by positivity) (by linarith [Real.exp_lt_exp.2 (lt_add_one c)]))

private lemma integral_compProd_logisticDirac (νX : Measure ℝ) [IsProbabilityMeasure νX]
    (κYZ : Kernel ℝ (ℝ × ℝ)) [IsMarkovKernel κYZ] (c : ℝ)
    (hκ : ∀ x, ∃ μY : Measure ℝ, IsProbabilityMeasure μY ∧ κYZ x = μY.prod (Measure.dirac c)) :
    (∫ xyz, (1 + Real.exp xyz.2.2)⁻¹ ∂(νX ⊗ₘ κYZ)) = (1 + Real.exp c)⁻¹ := by
  have hint : Integrable (fun xyz : ℝ × ℝ × ℝ ↦ (1 + Real.exp xyz.2.2)⁻¹) (νX ⊗ₘ κYZ) :=
    integrable_logisticComp (νX ⊗ₘ κYZ) (measurable_snd.comp measurable_snd)
  rw [Measure.integral_compProd hint]
  have hinner : ∀ x : ℝ, (∫ yz, (1 + Real.exp yz.2)⁻¹ ∂κYZ x) = (1 + Real.exp c)⁻¹ := fun x ↦ by
    obtain ⟨μY, _, hμY⟩ := hκ x
    have h1 := integral_map (μ := μY.prod (Measure.dirac c))
      measurable_snd.aemeasurable measurable_logisticScalar.aestronglyMeasurable
    rw [← Measure.snd, Measure.snd_prod, integral_dirac] at h1
    exact hμY ▸ h1.symm
  simp_rw [hinner]; simp

private lemma integral_map_snoc_logistic {Ω₀ Ω₁ : Type*} [MeasurableSpace Ω₀] [MeasurableSpace Ω₁]
    {k : ℕ} (μ₀ : Measure Ω₀) [IsProbabilityMeasure μ₀] (κ : Kernel Ω₀ (ℝ × ℝ × ℝ))
    [IsMarkovKernel κ] {proj : Ω₀ → Fin k → ℝ × ℝ × ℝ} {wrap : Ω₀ × (ℝ × ℝ × ℝ) → Ω₁}
    {g₁ : Fin (k + 1) → Ω₁ → ℝ} (hproj : Measurable proj) (hwrap : Measurable wrap)
    (hg₁ : ∀ i, Measurable (g₁ i))
    (hsnoc_eq : ∀ p i, g₁ i (wrap p) = (Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) (proj p.1) p.2 i).2.2)
    (c : ℝ) (hκ : ∀ ω₀, (∫ xyz, (1 + Real.exp xyz.2.2)⁻¹ ∂κ ω₀) = (1 + Real.exp c)⁻¹) :
    (∫ ω, (∑ i : Fin (k + 1), (1 + Real.exp (g₁ i ω))⁻¹) ∂((μ₀ ⊗ₘ κ).map wrap)) =
      (∫ ω₀, (∑ j : Fin k, (1 + Real.exp (proj ω₀ j).2.2)⁻¹) ∂μ₀) + (1 + Real.exp c)⁻¹ := by
  have hF : Measurable (fun ω : Ω₁ ↦ ∑ i : Fin (k + 1), (1 + Real.exp (g₁ i ω))⁻¹) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_logisticScalar.comp (hg₁ i)
  rw [integral_map hwrap.aemeasurable hF.aestronglyMeasurable]
  simp_rw [hsnoc_eq]
  have hsnoc : ∀ i : Fin (k + 1), Measurable (fun p : Ω₀ × (ℝ × ℝ × ℝ) ↦
      (Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) (proj p.1) p.2 i).2.2) := fun i ↦
    Fin.lastCases (by simp only [Fin.snoc_last]; exact
      (measurable_snd.comp measurable_snd).comp measurable_snd)
      (fun j ↦ by
        simp only [Fin.snoc_castSucc]
        exact (measurable_snd.comp measurable_snd).comp
          ((measurable_pi_apply j).comp (hproj.comp measurable_fst))) i
  rw [Measure.integral_compProd (integrable_logisticFinSum (μ₀ ⊗ₘ κ) hsnoc)]
  have hsplit : ∀ ω₀ : Ω₀,
      (∫ xyz, (∑ i : Fin (k + 1),
        (1 + Real.exp ((Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) (proj ω₀) xyz i).2.2))⁻¹) ∂κ ω₀) =
        (∑ j : Fin k, (1 + Real.exp (proj ω₀ j).2.2)⁻¹) + (1 + Real.exp c)⁻¹ := fun ω₀ ↦ by
    simp_rw [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    have hint_tail : Integrable (fun xyz : ℝ × ℝ × ℝ ↦ (1 + Real.exp xyz.2.2)⁻¹) (κ ω₀) :=
      integrable_logisticComp (κ ω₀) (measurable_snd.comp measurable_snd)
    rw [integral_add (integrable_const _) hint_tail,
      integral_const, probReal_univ, one_smul, hκ ω₀]
  simp_rw [hsplit]
  exact (integral_add (integrable_logisticFinSum μ₀ fun j ↦
      (measurable_snd.comp measurable_snd).comp ((measurable_pi_apply j).comp hproj))
    (integrable_const _)).trans (by simp)

private def constOfflineStrategy (m n : ℕ) (c : ℝ) : OfflineStrategy ℝ ℝ ℝ m n :=
  ⟨fun _ _ ↦ c, fun _ ↦ measurable_const⟩

private lemma offlineInferenceLoss_constOfflineStrategy {m : ℕ}
    (P_W : Measure ℝ) [IsProbabilityMeasure P_W] (P_ZW : Kernel ℝ (Fin m → ℝ)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure ℝ) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (c : ℝ) :
    ∀ {n : ℕ} (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) [∀ i, IsMarkovKernel (K_X i)],
      offlineInferenceLoss P_W P_ZW P_X1 P_YXW logisticTailLoss3
        (constOfflineStrategy m n c) K_X = (n : ℝ) * (1 + Real.exp c)⁻¹
  | 0, _, _ => by simp [offlineInferenceLoss_def]
  | k + 1, K_X, _ => by
      let μ_prev := offlineMeasure P_W P_ZW P_X1 P_YXW (constOfflineStrategy m (k + 1) c).init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      let κ : Kernel (OfflineSample ℝ ℝ ℝ ℝ ℝ m k) (ℝ × ℝ × ℝ) := offlineStepKernel P_X1 K_X P_YXW
        ((constOfflineStrategy m (k + 1) c).estimator (Fin.last k))
        ((constOfflineStrategy m (k + 1) c).measurable_estimator (Fin.last k))
      have hwrap : Measurable (fun p : OfflineSample ℝ ℝ ℝ ℝ ℝ m k × (ℝ × ℝ × ℝ) ↦
          (p.1.1, p.1.2.1, Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) p.1.2.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk <|
          ((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk <|
            Measurable.of_eval fun i ↦ Fin.lastCases (by simp [measurable_snd])
              (fun j ↦ by
                simp only [Fin.snoc_castSucc]
                exact (measurable_pi_apply j).comp
                  ((measurable_snd.comp measurable_snd).comp measurable_fst)) i
      have hinit : (constOfflineStrategy m (k + 1) c).init = constOfflineStrategy m k c := by
        ext i p; simp [constOfflineStrategy]
      rw [offlineInferenceLoss_def, offlineMeasure_succ]; simp only [logisticTailLoss3_apply]
      refine (integral_map_snoc_logistic μ_prev κ (proj := fun ω₀ ↦ ω₀.2.2)
        (measurable_snd.comp measurable_snd) hwrap measurable_offlineYHat
        (fun p i ↦ by simp [offlineYHat_apply]) c
        fun ω₀ ↦ by
          dsimp only [κ]; rw [offlineStepKernel_apply]
          exact integral_compProd_logisticDirac _ _ c fun x ↦
            ⟨P_YXW (x, ω₀.1), inferInstance, by simp [constOfflineStrategy]⟩).trans ?_
      have hprev := offlineInferenceLoss_constOfflineStrategy P_W P_ZW P_X1 P_YXW c
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      simp only [offlineInferenceLoss_def, logisticTailLoss3_apply, offlineYHat_apply] at hprev
      dsimp only [μ_prev]; rw [hinit, hprev, Nat.cast_add, Nat.cast_one]; ring

/-- For $n \ge 1$ rounds on $\mathbb{R}$ with `logisticTailLoss3`, the infimum of
`offlineInferenceLoss` over all `OfflineStrategy` strategies equals $0$, yet no strategy attains
the minimum. -/
theorem not_exists_isLeast_offlineInferenceLoss_logistic {m n : ℕ} (hn : 0 < n)
    (P_W : Measure ℝ) [IsProbabilityMeasure P_W] (P_ZW : Kernel ℝ (Fin m → ℝ)) [IsMarkovKernel P_ZW]
    (P_X1 : Measure ℝ) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) [∀ i, IsMarkovKernel (K_X i)] :
    sInf (range fun ψ : OfflineStrategy ℝ ℝ ℝ m n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW logisticTailLoss3 ψ K_X) = 0 ∧
      ¬ ∃ v : ℝ, IsLeast (range fun ψ : OfflineStrategy ℝ ℝ ℝ m n ↦
        offlineInferenceLoss P_W P_ZW P_X1 P_YXW logisticTailLoss3 ψ K_X) v :=
  sInf_eq_zero_and_not_isLeast (A := (n : ℝ))
    (by rintro r ⟨ψ, rfl⟩; dsimp only; rw [offlineInferenceLoss_def];
        simp only [logisticTailLoss3_apply];
        exact integral_logisticFinSum_pos _ hn measurable_offlineYHat)
    (fun c ↦ ⟨constOfflineStrategy m n c,
      offlineInferenceLoss_constOfflineStrategy P_W P_ZW P_X1 P_YXW c K_X⟩)

private def constOnlineStrategy (n : ℕ) (c : ℝ) : OnlineStrategy ℝ ℝ ℝ n :=
  ⟨fun _ _ ↦ c, fun _ ↦ measurable_const⟩

private lemma onlineInferenceLoss_constOnlineStrategy
    (P_W : Measure ℝ) [IsProbabilityMeasure P_W] (P_X1 : Measure ℝ) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW] (c : ℝ) :
    ∀ {n : ℕ} (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) [∀ i, IsMarkovKernel (K_X i)],
      onlineInferenceLoss P_W P_X1 P_YXW logisticTailLoss3
        (constOnlineStrategy n c) K_X = (n : ℝ) * (1 + Real.exp c)⁻¹
  | 0, _, _ => by simp [onlineInferenceLoss_def]
  | k + 1, K_X, _ => by
      let μ_prev := onlineMeasure P_W P_X1 P_YXW (constOnlineStrategy (k + 1) c).init
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      let κ : Kernel (OnlineSample ℝ ℝ ℝ ℝ k) (ℝ × ℝ × ℝ) := onlineStepKernel P_X1 K_X P_YXW
        ((constOnlineStrategy (k + 1) c).estimator (Fin.last k))
        ((constOnlineStrategy (k + 1) c).measurable_estimator (Fin.last k))
      have hwrap : Measurable (fun p : OnlineSample ℝ ℝ ℝ ℝ k × (ℝ × ℝ × ℝ) ↦
          (p.1.1, Fin.snoc (α := fun _ ↦ ℝ × ℝ × ℝ) p.1.2 p.2)) :=
        (measurable_fst.comp measurable_fst).prodMk <|
          Measurable.of_eval fun i ↦ Fin.lastCases (by simp [measurable_snd])
            (fun j ↦ by
              simp only [Fin.snoc_castSucc]
              exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)) i
      have hinit : (constOnlineStrategy (k + 1) c).init = constOnlineStrategy k c := by
        ext i p; simp [constOnlineStrategy]
      rw [onlineInferenceLoss_def, onlineMeasure_succ]; simp only [logisticTailLoss3_apply]
      refine (integral_map_snoc_logistic μ_prev κ (proj := fun ω₀ ↦ ω₀.2) measurable_snd hwrap
        measurable_onlineYHat (fun p i ↦ by simp [onlineYHat_apply]) c fun ω₀ ↦ by
          dsimp only [κ]; rw [onlineStepKernel_apply]
          exact integral_compProd_logisticDirac _ _ c fun x ↦
            ⟨P_YXW (x, ω₀.1), inferInstance, by simp [constOnlineStrategy]⟩).trans ?_
      have hprev := onlineInferenceLoss_constOnlineStrategy P_W P_X1 P_YXW c
        (fun j : Fin (k - 1) ↦ K_X ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.sub_le k 1)⟩)
      simp only [onlineInferenceLoss_def, logisticTailLoss3_apply, onlineYHat_apply] at hprev
      dsimp only [μ_prev]; rw [hinit, hprev, Nat.cast_add, Nat.cast_one]; ring

/-- For $n \ge 1$ rounds on $\mathbb{R}$ with `logisticTailLoss3`, the infimum of
`onlineInferenceLoss` over all `OnlineStrategy` strategies equals $0$, yet no strategy attains
the minimum. -/
theorem not_exists_isLeast_onlineInferenceLoss_logistic {n : ℕ} (hn : 0 < n)
    (P_W : Measure ℝ) [IsProbabilityMeasure P_W] (P_X1 : Measure ℝ) [IsProbabilityMeasure P_X1]
    (P_YXW : Kernel (ℝ × ℝ) ℝ) [IsMarkovKernel P_YXW]
    (K_X : Fin (n - 1) → Kernel (ℝ × ℝ) ℝ) [∀ i, IsMarkovKernel (K_X i)] :
    sInf (range fun ψ : OnlineStrategy ℝ ℝ ℝ n ↦
        onlineInferenceLoss P_W P_X1 P_YXW logisticTailLoss3 ψ K_X) = 0 ∧
      ¬ ∃ v : ℝ, IsLeast (range fun ψ : OnlineStrategy ℝ ℝ ℝ n ↦
        onlineInferenceLoss P_W P_X1 P_YXW logisticTailLoss3 ψ K_X) v :=
  sInf_eq_zero_and_not_isLeast (A := (n : ℝ))
    (by rintro r ⟨ψ, rfl⟩; dsimp only; rw [onlineInferenceLoss_def];
        simp only [logisticTailLoss3_apply];
        exact integral_logisticFinSum_pos _ hn measurable_onlineYHat)
    (fun c ↦ ⟨constOnlineStrategy n c,
      onlineInferenceLoss_constOnlineStrategy P_W P_X1 P_YXW c K_X⟩)

/-- Concrete unconditional two-round ($m = 1$, $n = 2$) continuous-$\mathbb{R}$ witness on
`unitUniformReal` simultaneously exhibiting non-attainment for Blackwell sufficiency, offline
dynamic inference, and online dynamic inference. -/
theorem logistic_nonattainment_twoRound_real :
    (¬ ∃ v : ℝ,
      IsLeast (measurableRiskSet unitUniformReal (id : ℝ → ℝ) (id : ℝ → ℝ) logisticTailLoss2) v) ∧
    (¬ ∃ ψ_star : MarkovOfflineStrategy ℝ ℝ ℝ 2,
      IsOfflineBellmanOptimal (Kernel.const (ℝ × ℝ) unitUniformReal)
        (fun _ : Fin 1 ↦ Kernel.const (ℝ × ℝ) unitUniformReal) logisticTailLoss3 ψ_star) ∧
    (¬ ∃ v : ℝ, IsLeast (range fun ψ : OfflineStrategy ℝ ℝ ℝ 1 2 ↦
      offlineInferenceLoss unitUniformReal
        (Kernel.const ℝ (Measure.dirac (fun _ : Fin 1 ↦ (0 : ℝ)))) unitUniformReal
        (Kernel.const (ℝ × ℝ) unitUniformReal) logisticTailLoss3 ψ
        (fun _ : Fin 1 ↦ Kernel.const (ℝ × ℝ) unitUniformReal)) v) ∧
    (¬ ∃ ψ_star : MarkovOnlineStrategy ℝ ℝ ℝ 2,
      IsOnlineBellmanOptimal (Kernel.const (ℝ × ℝ) unitUniformReal)
        (fun _ : Fin 1 ↦ Kernel.const (ℝ × ℝ) unitUniformReal) logisticTailLoss3 ψ_star) ∧
    (¬ ∃ v : ℝ, IsLeast (range fun ψ : OnlineStrategy ℝ ℝ ℝ 2 ↦
      onlineInferenceLoss unitUniformReal unitUniformReal (Kernel.const (ℝ × ℝ) unitUniformReal)
        logisticTailLoss3 ψ (fun _ : Fin 1 ↦ Kernel.const (ℝ × ℝ) unitUniformReal)) v) :=
  ⟨(not_exists_isLeast_blackwell_logistic unitUniformReal measurable_id measurable_id).2.2.1,
    not_exists_offlineBellmanOptimal_logistic (by decide) _ _,
    (not_exists_isLeast_offlineInferenceLoss_logistic (by decide) _ _ _ _ _).2,
    not_exists_onlineBellmanOptimal_logistic (by decide) _ _,
    (not_exists_isLeast_onlineInferenceLoss_logistic (by decide) _ _ _ _).2⟩

end NonAttainmentTheorems

section ContinuousSteeringModel

/-- Bounded continuous contextual loss on $\mathrm{Bool} \times \mathrm{Bool} \times \mathbb{R}$:
clamped squared estimation error plus an observation-state difficulty penalty ($0$ or $2$). -/
def steeringLoss (q : Bool × Bool × ℝ) : ℝ :=
  min 4 ((q.2.2 - if q.2.1 then 1 else 0) ^ 2) + if q.1 then 0 else 2

lemma steeringLoss_def :
    steeringLoss = fun q : Bool × Bool × ℝ ↦
      min 4 ((q.2.2 - if q.2.1 then 1 else 0) ^ 2) + if q.1 then 0 else 2 := by rfl

@[simp]
lemma steeringLoss_apply (x y : Bool) (yhat : ℝ) :
    steeringLoss (x, y, yhat) =
      min 4 ((yhat - if y then 1 else 0) ^ 2) + if x then 0 else 2 := by rfl

/-- Borel measurability of `steeringLoss` on $\mathrm{Bool} \times \mathrm{Bool} \times
\mathbb{R}$. -/
@[fun_prop]
theorem measurable_steeringLoss : Measurable steeringLoss := by
  have hy : Continuous (fun q : Bool × Bool × ℝ ↦ (if q.2.1 then (1 : ℝ) else 0)) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
      (continuous_fst.comp continuous_snd)
  have hx : Continuous (fun q : Bool × Bool × ℝ ↦ (if q.1 then (0 : ℝ) else 2)) :=
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then (0 : ℝ) else 2)).comp
      continuous_fst
  exact ((continuous_const.min (((continuous_snd.comp continuous_snd).sub hy).pow 2)).add
    hx).measurable

/-- Nonnegativity of `steeringLoss`. -/
theorem steeringLoss_nonneg (q : Bool × Bool × ℝ) : 0 ≤ steeringLoss q := by
  have h1 : 0 ≤ min (4 : ℝ) ((q.2.2 - if q.2.1 then 1 else 0) ^ 2) :=
    le_min (by norm_num) (sq_nonneg _)
  have h2 : (0 : ℝ) ≤ if q.1 then 0 else 2 := by cases q.1 <;> norm_num
  linarith [steeringLoss_apply q.1 q.2.1 q.2.2]

/-- Uniform global bound $|\mathrm{steeringLoss}(q)| \le 6$. -/
theorem abs_steeringLoss_le_six (q : Bool × Bool × ℝ) : |steeringLoss q| ≤ 6 := by
  rw [abs_of_nonneg (steeringLoss_nonneg q), steeringLoss_apply]
  have h2 : (if q.1 then (0 : ℝ) else 2) ≤ 2 := by cases q.1 <;> norm_num
  linarith [min_le_left (4 : ℝ) ((q.2.2 - if q.2.1 then 1 else 0) ^ 2)]

private def steeringNextObs (p : Bool × ℝ) : Bool :=
  @ite _ (1 ≤ p.2) (Classical.propDecidable _) true false

private lemma measurable_steeringNextObs : Measurable steeringNextObs := by
  let _ : DecidablePred fun p : Bool × ℝ ↦ 1 ≤ p.2 := fun _ ↦ Classical.propDecidable _
  exact Measurable.ite (measurableSet_Ici.preimage measurable_snd)
    measurable_const measurable_const

/-- Controlled observation transition kernel mapping $(x, \hat y) \in \mathrm{Bool} \times
\mathbb{R}$ deterministically to `true` when $\hat y \ge 1$ and to `false` when $\hat y < 1$. -/
def steeringStepKernel : Kernel (Bool × ℝ) Bool :=
  Kernel.deterministic steeringNextObs measurable_steeringNextObs

/-- `steeringStepKernel` is a Markov kernel. -/
scoped instance instIsMarkovKernelSteeringStepKernel : IsMarkovKernel steeringStepKernel := by
  unfold steeringStepKernel; infer_instance

@[simp]
lemma steeringStepKernel_apply_of_le (x : Bool) {yhat : ℝ} (h : 1 ≤ yhat) :
    steeringStepKernel (x, yhat) = Measure.dirac true := by
  rw [steeringStepKernel, Kernel.deterministic_apply]; simp [steeringNextObs, h]

@[simp]
lemma steeringStepKernel_apply_of_lt (x : Bool) {yhat : ℝ} (h : yhat < 1) :
    steeringStepKernel (x, yhat) = Measure.dirac false := by
  rw [steeringStepKernel, Kernel.deterministic_apply]; simp [steeringNextObs, not_le.2 h]

/-- Single-transition kernel family of the two-round steering model. -/
def steeringObsKernel : Fin 1 → Kernel (Bool × ℝ) Bool := fun _ ↦ steeringStepKernel

/-- Every step of `steeringObsKernel` is a Markov kernel. -/
scoped instance instIsMarkovKernelSteeringObsKernel (i : Fin 1) :
    IsMarkovKernel (steeringObsKernel i) := by dsimp [steeringObsKernel]; infer_instance

/-- Quantity-generation kernel $P_{Y|X,W}(x, w) = \delta_w$ on $\mathrm{Bool}$. -/
def steeringYXWKernel : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.snd measurable_snd

/-- `steeringYXWKernel` is a Markov kernel. -/
scoped instance instIsMarkovKernelSteeringYXWKernel : IsMarkovKernel steeringYXWKernel := by
  unfold steeringYXWKernel; infer_instance

@[simp]
lemma steeringYXWKernel_apply (xw : Bool × Bool) :
    steeringYXWKernel xw = Measure.dirac xw.2 := by
  rw [steeringYXWKernel, Kernel.deterministic_apply]

/-- Non-degenerate symmetric Bernoulli$(1/2)$ parameter prior on $W = \mathrm{Bool}$. -/
def steeringPrior : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

/-- `steeringPrior` is a probability measure on $\mathrm{Bool}$. -/
scoped instance instIsProbabilityMeasureSteeringPrior : IsProbabilityMeasure steeringPrior :=
  ⟨by simp [steeringPrior, ENNReal.inv_two_add_inv_two]⟩

/-- Uniform prior belief $\pi_0 \in \mathcal{P}(\mathrm{Bool})$ assigning mass $1/2$ to both
`true` and `false`. -/
def uniformBoolBelief : ProbabilityMeasure Bool := steeringPrior.toProbabilityMeasure

/-- Under `uniformBoolBelief`, $\{W = \mathrm{true}\}$ has probability $1/2$. -/
theorem uniformBoolBelief_real_true : (uniformBoolBelief : Measure Bool).real {true} = 1 / 2 := by
  have hmeas : (uniformBoolBelief : Measure Bool) = steeringPrior := rfl
  rw [hmeas, Measure.real_def]; simp [steeringPrior, ENNReal.toReal_inv]

private lemma measurable_boolBeliefTrueProb :
    Measurable (fun π : ProbabilityMeasure Bool ↦ (π : Measure Bool).real {true}) := by
  have h1 : Measurable (fun π : ProbabilityMeasure Bool ↦ (π : Measure Bool) {true}) := by
    simpa only [TauCeti.Probability.samplingKernel_apply] using
      Kernel.measurable_coe (TauCeti.Probability.samplingKernel Bool) (MeasurableSet.singleton true)
  simp only [Measure.real_def]; exact ENNReal.measurable_toReal.comp h1

private lemma boolBelief_real_le_one (π : ProbabilityMeasure Bool) :
    (π : Measure Bool).real {true} ≤ 1 :=
  (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ

private lemma boolBelief_real_false (π : ProbabilityMeasure Bool) :
    (π : Measure Bool).real {false} = 1 - (π : Measure Bool).real {true} := by
  have huniv : ({true} ∪ {false} : Set Bool) = univ := by ext b; cases b <;> simp
  have hadd := measureReal_union (by simp : Disjoint ({true} : Set Bool) {false})
    (MeasurableSet.singleton false) (μ := (π : Measure Bool))
  rw [huniv, probReal_univ] at hadd; linarith

private lemma posteriorExpectedLoss_steeringLoss (π : ProbabilityMeasure Bool)
    (x : Bool) (yhat : ℝ) :
    posteriorExpectedLoss steeringYXWKernel steeringLoss π x yhat =
      (π : Measure Bool).real {true} * min 4 ((yhat - 1) ^ 2) +
        (1 - (π : Measure Bool).real {true}) * min 4 (yhat ^ 2) + if x then 0 else 2 := by
  rw [posteriorExpectedLoss_apply]
  simp_rw [show ∀ w : Bool, (∫ y, steeringLoss (x, y, yhat) ∂steeringYXWKernel (x, w)) =
    steeringLoss (x, w, yhat) from fun _ ↦ by simp]
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, boolBelief_real_false, steeringLoss_apply, ↓reduceIte,
    Bool.false_eq_true, sub_zero]; ring

private lemma steeringBayesRisk_at_self {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    p * min 4 ((p - 1) ^ 2) + (1 - p) * min 4 (p ^ 2) = p * (1 - p) := by
  rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]; ring

private lemma steeringBayesRisk_le {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (yhat : ℝ) :
    p * (1 - p) ≤ p * min 4 ((yhat - 1) ^ 2) + (1 - p) * min 4 (yhat ^ 2) := by
  by_cases hlow : yhat < 0
  · nlinarith [le_min (by norm_num : (1 : ℝ) ≤ 4) (by nlinarith : 1 ≤ (yhat - 1) ^ 2),
      le_min (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg yhat), sq_nonneg p]
  · by_cases hhigh : 1 < yhat
    · nlinarith [le_min (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (yhat - 1)),
        le_min (by norm_num : (1 : ℝ) ≤ 4) (by nlinarith : 1 ≤ yhat ^ 2), sq_nonneg (1 - p)]
    · rw [min_eq_right (by nlinarith : (yhat - 1) ^ 2 ≤ 4),
        min_eq_right (by nlinarith : yhat ^ 2 ≤ 4)]
      nlinarith [sq_nonneg (yhat - p)]

private lemma iInf_steeringStageLoss {p c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    (⨅ yhat : ℝ, (p * min 4 ((yhat - 1) ^ 2) + (1 - p) * min 4 (yhat ^ 2) + c)) =
      p * (1 - p) + c :=
  le_antisymm
    ((ciInf_le ⟨p * (1 - p) + c, by
        rintro _ ⟨yhat, rfl⟩; linarith [steeringBayesRisk_le hp₀ hp₁ yhat]⟩
      p).trans_eq (by rw [steeringBayesRisk_at_self hp₀ hp₁]))
    (le_ciInf fun yhat ↦ by linarith [steeringBayesRisk_le hp₀ hp₁ yhat])

private lemma offlineOptV_steering_last (π : ProbabilityMeasure Bool) (x : Bool) :
    offlineOptV (n := 2) steeringYXWKernel steeringObsKernel steeringLoss (1 : Fin 2) π x =
      (π : Measure Bool).real {true} * (1 - (π : Measure Bool).real {true}) +
        if x then 0 else 2 := by
  rw [offlineOptV_def, show (1 : Fin 2) = Fin.last 1 from rfl]
  simp_rw [offlineOptQ_last, posteriorExpectedLoss_steeringLoss]
  exact iInf_steeringStageLoss measureReal_nonneg (boolBelief_real_le_one π)

private lemma onlineOptV_steering_last (π : ProbabilityMeasure Bool) (x : Bool) :
    onlineOptV (n := 2) steeringYXWKernel steeringObsKernel steeringLoss (1 : Fin 2) π x =
      (π : Measure Bool).real {true} * (1 - (π : Measure Bool).real {true}) +
        if x then 0 else 2 := by
  rw [onlineOptV_def, show (1 : Fin 2) = Fin.last 1 from rfl]
  simp_rw [onlineOptQ_last, posteriorExpectedLoss_steeringLoss]
  exact iInf_steeringStageLoss measureReal_nonneg (boolBelief_real_le_one π)

private lemma steeringRoundOne_le_of_le (π : ProbabilityMeasure Bool) (x : Bool)
    (vTrue : ℝ) {yhat : ℝ} (h : 1 ≤ yhat) :
    posteriorExpectedLoss steeringYXWKernel steeringLoss π x 1 + vTrue ≤
      posteriorExpectedLoss steeringYXWKernel steeringLoss π x yhat + vTrue := by
  rw [posteriorExpectedLoss_steeringLoss, posteriorExpectedLoss_steeringLoss,
    show min (4 : ℝ) (((1 : ℝ) - 1) ^ 2) = 0 by norm_num,
    show min (4 : ℝ) ((1 : ℝ) ^ 2) = 1 by norm_num]
  nlinarith [measureReal_nonneg (μ := (π : Measure Bool)) (s := {true}),
    boolBelief_real_le_one π, le_min (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg (yhat - 1)),
    le_min (by norm_num : (1 : ℝ) ≤ 4) (by nlinarith : 1 ≤ yhat ^ 2)]

private lemma steeringRoundOne_le_of_lt (π : ProbabilityMeasure Bool) (x : Bool)
    (vTrue yhat : ℝ) :
    posteriorExpectedLoss steeringYXWKernel steeringLoss π x 1 + vTrue ≤
      posteriorExpectedLoss steeringYXWKernel steeringLoss π x yhat + (vTrue + 2) := by
  rw [posteriorExpectedLoss_steeringLoss, posteriorExpectedLoss_steeringLoss,
    show min (4 : ℝ) (((1 : ℝ) - 1) ^ 2) = 0 by norm_num,
    show min (4 : ℝ) ((1 : ℝ) ^ 2) = 1 by norm_num]
  nlinarith [steeringBayesRisk_le measureReal_nonneg (boolBelief_real_le_one π) yhat,
    measureReal_nonneg (μ := (π : Measure Bool)) (s := {true}), boolBelief_real_le_one π]

private lemma steeringRoundOne_lt_half (vTrue : ℝ) :
    posteriorExpectedLoss steeringYXWKernel steeringLoss uniformBoolBelief true 1 + vTrue <
      posteriorExpectedLoss steeringYXWKernel steeringLoss uniformBoolBelief true (1 / 2) +
        (vTrue + 2) := by
  rw [posteriorExpectedLoss_steeringLoss, posteriorExpectedLoss_steeringLoss,
    uniformBoolBelief_real_true,
    show min (4 : ℝ) (((1 : ℝ) - 1) ^ 2) = 0 by norm_num,
    show min (4 : ℝ) ((1 : ℝ) ^ 2) = 1 by norm_num,
    show min (4 : ℝ) (((1 / 2 : ℝ) - 1) ^ 2) = 1 / 4 by norm_num,
    show min (4 : ℝ) ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  linarith

private lemma measurable_steeringEst (i : Fin 2) :
    Measurable (fun px : ProbabilityMeasure Bool × Bool ↦
      if i.1 = 0 then (1 : ℝ) else (px.1 : Measure Bool).real {true}) := by
  by_cases h : i.1 = 0 <;> simp only [h, ↓reduceIte]
  · exact measurable_const
  · exact measurable_boolBeliefTrueProb.comp measurable_fst

/-- Explicit two-round continuous-action ($\widehat{Y} = \mathbb{R}$) Markov offline strategy
choosing $\hat y_1 = 1$ in round $1$ and $\hat y_2(\pi, x) = \pi(\{\mathrm{true}\})$ in
round $2$. -/
def steeringOfflineStrategy : MarkovOfflineStrategy Bool Bool ℝ 2 :=
  ⟨fun i px ↦ if i.1 = 0 then 1 else (px.1 : Measure Bool).real {true}, measurable_steeringEst⟩

@[simp]
lemma steeringOfflineStrategy_estimator_zero (π : ProbabilityMeasure Bool) (x : Bool) :
    steeringOfflineStrategy.estimator 0 (π, x) = 1 := by rfl

@[simp]
lemma steeringOfflineStrategy_estimator_one (π : ProbabilityMeasure Bool) (x : Bool) :
    steeringOfflineStrategy.estimator 1 (π, x) = (π : Measure Bool).real {true} := by rfl

/-- Explicit two-round continuous-action ($\widehat{Y} = \mathbb{R}$) Markov online strategy
choosing $\hat y_1 = 1$ in round $1$ and $\hat y_2(\pi, x) = \pi(\{\mathrm{true}\})$ in
round $2$. -/
def steeringOnlineStrategy : MarkovOnlineStrategy Bool Bool ℝ 2 :=
  ⟨fun i px ↦ if i.1 = 0 then 1 else (px.1 : Measure Bool).real {true}, measurable_steeringEst⟩

@[simp]
lemma steeringOnlineStrategy_estimator_zero (π : ProbabilityMeasure Bool) (x : Bool) :
    steeringOnlineStrategy.estimator 0 (π, x) = 1 := by rfl

@[simp]
lemma steeringOnlineStrategy_estimator_one (π : ProbabilityMeasure Bool) (x : Bool) :
    steeringOnlineStrategy.estimator 1 (π, x) = (π : Measure Bool).real {true} := by rfl

private lemma offlineOptQ_steering_zero {π : ProbabilityMeasure Bool} {x b : Bool} {yhat : ℝ}
    (hker : steeringStepKernel (x, yhat) = Measure.dirac b) :
    offlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 π x yhat =
      posteriorExpectedLoss steeringYXWKernel steeringLoss π x yhat +
        ((π : Measure Bool).real {true} * (1 - (π : Measure Bool).real {true}) +
          if b then 0 else 2) := by
  rw [offlineOptQ_of_lt (n := 2) steeringYXWKernel steeringObsKernel steeringLoss
      (by decide : (0 : Fin 2).1 + 1 < 2)]
  change posteriorExpectedLoss _ _ π x yhat +
    (∫ x', offlineOptV (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 1 π x'
      ∂steeringStepKernel (x, yhat)) = _
  rw [hker, integral_dirac, offlineOptV_steering_last]

/-- `steeringOfflineStrategy` satisfies `IsOfflineBellmanOptimal` globally over $\widehat{Y} =
\mathbb{R}$ for every belief $\pi$ and state $x$. -/
theorem isOfflineBellmanOptimal_steeringOfflineStrategy :
    IsOfflineBellmanOptimal steeringYXWKernel steeringObsKernel steeringLoss
      steeringOfflineStrategy := by
  rw [isOfflineBellmanOptimal_iff]; intro i π x yhat
  rcases i with ⟨_ | _ | _, hk⟩
  · change offlineOptQ (n := 2) _ _ _ 0 π x (steeringOfflineStrategy.estimator 0 (π, x)) ≤
      offlineOptQ (n := 2) _ _ _ 0 π x yhat
    rw [steeringOfflineStrategy_estimator_zero,
      offlineOptQ_steering_zero (steeringStepKernel_apply_of_le x le_rfl)]
    simp only [↓reduceIte, add_zero]
    by_cases h : 1 ≤ yhat
    · rw [offlineOptQ_steering_zero (steeringStepKernel_apply_of_le x h)]
      simpa only [↓reduceIte, add_zero] using steeringRoundOne_le_of_le π x _ h
    · rw [offlineOptQ_steering_zero (steeringStepKernel_apply_of_lt x (not_le.1 h))]
      simpa only [Bool.false_eq_true, ↓reduceIte] using steeringRoundOne_le_of_lt π x _ yhat
  · change offlineOptQ (n := 2) _ _ _ (Fin.last 1) π x
        (steeringOfflineStrategy.estimator 1 (π, x)) ≤
      offlineOptQ (n := 2) _ _ _ (Fin.last 1) π x yhat
    rw [steeringOfflineStrategy_estimator_one, offlineOptQ_last, offlineOptQ_last,
      posteriorExpectedLoss_steeringLoss, posteriorExpectedLoss_steeringLoss,
      steeringBayesRisk_at_self measureReal_nonneg (boolBelief_real_le_one π)]
    linarith [steeringBayesRisk_le measureReal_nonneg (boolBelief_real_le_one π) yhat]
  · omega

/-- At `uniformBoolBelief`, the optimal round-$1$ offline estimate ($1$) differs strictly from the
myopic Bayes estimate ($1/2$) used in round $2$ and strictly lowers $Q^*_{m,1}$. -/
theorem steeringOfflineStrategy_active_steering :
    steeringOfflineStrategy.estimator 0 (uniformBoolBelief, true) ≠
      steeringOfflineStrategy.estimator 1 (uniformBoolBelief, true) ∧
    offlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 uniformBoolBelief true
        1 <
      offlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 uniformBoolBelief
        true (1 / 2) := by
  refine ⟨by rw [steeringOfflineStrategy_estimator_zero, steeringOfflineStrategy_estimator_one,
      uniformBoolBelief_real_true]; norm_num, ?_⟩
  rw [offlineOptQ_steering_zero (steeringStepKernel_apply_of_le true le_rfl),
    offlineOptQ_steering_zero
      (steeringStepKernel_apply_of_lt true (by norm_num : (1 / 2 : ℝ) < 1))]
  simpa only [↓reduceIte, Bool.false_eq_true, add_zero] using steeringRoundOne_lt_half _

private lemma onlineOptQ_steering_zero {π : ProbabilityMeasure Bool} {x b : Bool} {yhat : ℝ}
    (hker : steeringStepKernel (x, yhat) = Measure.dirac b) :
    onlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 π x yhat =
      posteriorExpectedLoss steeringYXWKernel steeringLoss π x yhat +
        ((∫ π', (π' : Measure Bool).real {true} * (1 - (π' : Measure Bool).real {true})
            ∂onlineBeliefNextKernel steeringYXWKernel (π, x)) +
          if b then 0 else 2) := by
  let ν := onlineBeliefNextKernel steeringYXWKernel (π, x)
  let g : ProbabilityMeasure Bool → ℝ := fun π' ↦
    (π' : Measure Bool).real {true} * (1 - (π' : Measure Bool).real {true})
  have hg_int : Integrable g ν := Integrable.of_bound
    (measurable_boolBeliefTrueProb.mul
      (measurable_const.sub measurable_boolBeliefTrueProb)).aestronglyMeasurable 1
    (Eventually.of_forall fun π' ↦ by
      have h0 : 0 ≤ (π' : Measure Bool).real {true} := measureReal_nonneg
      have h1 : (π' : Measure Bool).real {true} ≤ 1 := boolBelief_real_le_one π'
      rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp [g]; nlinarith)]; dsimp [g]; nlinarith)
  have h1 := hg_int.comp_fst (Measure.dirac b)
  have h2 := (Integrable.of_finite (f := fun z : Bool ↦ if z then (0 : ℝ) else 2)
    (μ := Measure.dirac b)).comp_snd ν
  rw [onlineOptQ_of_lt (n := 2) steeringYXWKernel steeringObsKernel steeringLoss
      (by decide : (0 : Fin 2).1 + 1 < 2)]
  change posteriorExpectedLoss _ _ π x yhat +
    (∫ s', onlineOptV (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 1 s'.1 s'.2
      ∂onlineBeliefObsKernel steeringYXWKernel steeringStepKernel ((π, x), yhat)) = _
  rw [onlineBeliefObsKernel_apply, hker]; simp_rw [onlineOptV_steering_last]
  congr 1
  change (∫ s', (g s'.1 + if s'.2 then (0 : ℝ) else 2) ∂(ν.prod (Measure.dirac b))) =
    (∫ π', g π' ∂ν) + if b then 0 else 2
  rw [integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
  simp only [integral_const, probReal_univ, one_smul, integral_dirac, add_right_inj]
  exact (integral_const (if b = true then (0 : ℝ) else 2)).trans
    (by simp only [ν, probReal_univ, one_smul])

/-- `steeringOnlineStrategy` satisfies `IsOnlineBellmanOptimal` globally over $\widehat{Y} =
\mathbb{R}$ for every belief $\pi$ and state $x$. -/
theorem isOnlineBellmanOptimal_steeringOnlineStrategy :
    IsOnlineBellmanOptimal steeringYXWKernel steeringObsKernel steeringLoss
      steeringOnlineStrategy := by
  rw [isOnlineBellmanOptimal_iff]; intro i π x yhat
  rcases i with ⟨_ | _ | _, hk⟩
  · change onlineOptQ (n := 2) _ _ _ 0 π x (steeringOnlineStrategy.estimator 0 (π, x)) ≤
      onlineOptQ (n := 2) _ _ _ 0 π x yhat
    rw [steeringOnlineStrategy_estimator_zero,
      onlineOptQ_steering_zero (steeringStepKernel_apply_of_le x le_rfl)]
    simp only [↓reduceIte, add_zero]
    by_cases h : 1 ≤ yhat
    · rw [onlineOptQ_steering_zero (steeringStepKernel_apply_of_le x h)]
      simpa only [↓reduceIte, add_zero] using steeringRoundOne_le_of_le π x _ h
    · rw [onlineOptQ_steering_zero (steeringStepKernel_apply_of_lt x (not_le.1 h))]
      simpa only [Bool.false_eq_true, ↓reduceIte] using steeringRoundOne_le_of_lt π x _ yhat
  · change onlineOptQ (n := 2) _ _ _ (Fin.last 1) π x
        (steeringOnlineStrategy.estimator 1 (π, x)) ≤
      onlineOptQ (n := 2) _ _ _ (Fin.last 1) π x yhat
    rw [steeringOnlineStrategy_estimator_one, onlineOptQ_last, onlineOptQ_last,
      posteriorExpectedLoss_steeringLoss, posteriorExpectedLoss_steeringLoss,
      steeringBayesRisk_at_self measureReal_nonneg (boolBelief_real_le_one π)]
    linarith [steeringBayesRisk_le measureReal_nonneg (boolBelief_real_le_one π) yhat]
  · omega

/-- At `uniformBoolBelief`, the optimal round-$1$ online estimate ($1$) differs strictly from the
myopic Bayes estimate ($1/2$) used in round $2$ and strictly lowers $Q^*_1$. -/
theorem steeringOnlineStrategy_active_steering :
    steeringOnlineStrategy.estimator 0 (uniformBoolBelief, true) ≠
      steeringOnlineStrategy.estimator 1 (uniformBoolBelief, true) ∧
    onlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 uniformBoolBelief true
        1 <
      onlineOptQ (n := 2) steeringYXWKernel steeringObsKernel steeringLoss 0 uniformBoolBelief
        true (1 / 2) := by
  refine ⟨by rw [steeringOnlineStrategy_estimator_zero, steeringOnlineStrategy_estimator_one,
      uniformBoolBelief_real_true]; norm_num, ?_⟩
  rw [onlineOptQ_steering_zero (steeringStepKernel_apply_of_le true le_rfl),
    onlineOptQ_steering_zero
      (steeringStepKernel_apply_of_lt true (by norm_num : (1 / 2 : ℝ) < 1))]
  simpa only [↓reduceIte, Bool.false_eq_true, add_zero] using steeringRoundOne_lt_half _

end ContinuousSteeringModel

end Papers.arxiv_2301_00032
