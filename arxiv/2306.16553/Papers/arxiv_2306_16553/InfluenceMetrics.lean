module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.Approximations

/-!
# Local and Global Error Functionals and Macro-Scale Influence Functions

This module formalizes the Section 3 micro-scale local error functional, macro-scale global error
functional, Remark 3.1 $\ell_1$ comparison inequalities, mean and empirical macro-scale influence
functions, and the Lipschitz hypothesis $(\mathbf{H}_\phi)$ for `arXiv:2306.16553v1`.

## Main declarations

* `Papers.«arxiv-2306.16553».localError`, `Papers.«arxiv-2306.16553».globalError`,
  `Papers.«arxiv-2306.16553».globalError_eq_sum_community`: local error
  $\mathcal{I}^N_{\mathrm{loc}}$, global error $\mathcal{I}^N$, and community-wise decomposition.
* `Papers.«arxiv-2306.16553».integral_l1Dist_empirical_mkvPublicOpinion_le`,
  `Papers.«arxiv-2306.16553».integral_l1Dist_approx_mkvPublicOpinion_le`: Remark 3.1 comparison
  bounds linking empirical community opinions, approximate opinions, and $P^{\mathrm{MKV}}$.
* `Papers.«arxiv-2306.16553».meanInfluence`, `Papers.«arxiv-2306.16553».empiricalInfluence`,
  `Papers.«arxiv-2306.16553».empiricalInfluenceSupNorm`,
  `Papers.«arxiv-2306.16553».IsLipschitzMeanInfluence`: macro-scale influence functions
  $\boldsymbol{\phi}$ and $\boldsymbol{\Phi}^N$, uniform $\ell_1$ deviation, unbiasedness,
  and Lipschitz hypothesis $(\mathbf{H}_\phi)$.

## Source correspondence

* Section 3 (`\label{sec-Estimate}`, lines 695--772, 822--852): local and global error
  functionals, mean influence $\boldsymbol{\phi}$, empirical influence `\eqref{eq-lfgn}`,
  uniform deviation $\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|$, hypothesis
  $(\mathbf{H}_\phi)$, and Remark 3.1.

## Formalization notes

None in the scope of this module.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

/-! ### Error functionals, Remark 3.1 bounds, and macro-scale influence functions -/

section ErrorsAndInfluence

/-- Micro-scale local error functional
$\mathcal{I}^N_{\mathrm{loc}}(\tilde{P}, T) =
\max_{n \in \mathrm{Fin}\,N} \mathbb{E}\bigl[\|\tilde{P}_n(T) - P^{\tilde{X}}(T)\|_1\bigr]$. -/
def localError {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (T : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦
    ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k|) ∂P

lemma localError_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (T : ℕ) :
    localError P χ Xtilde Ptilde T =
      Finset.univ.sup' Finset.univ_nonempty fun n : Fin N ↦
        ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k|) ∂P := rfl

lemma le_localError {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ)
    (T : ℕ) (n : Fin N) :
    ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k|) ∂P ≤
      localError P χ Xtilde Ptilde T :=
  Finset.le_sup' (fun m : Fin N ↦ ∫ ω, (∑ k : Fin K, |Ptilde T m ω k - empiricalCommunityOpinion
    (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k|) ∂P) (Finset.mem_univ n)

lemma localError_nonneg {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (T : ℕ) :
    0 ≤ localError P χ Xtilde Ptilde T :=
  (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (le_localError P χ Xtilde Ptilde T 0)

/-- When `Ptilde T n` does not depend on `n`, `localError` simplifies to the integral at `0`. -/
theorem localError_of_const_agent {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xtilde : ℕ → Fin N → Ω → Fin 2) (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ) (T : ℕ)
    (hconst : ∀ n : Fin N, Ptilde T n = Ptilde T 0) :
    localError P χ Xtilde Ptilde T =
      ∫ ω, (∑ k : Fin K, |Ptilde T 0 ω k - empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k|) ∂P :=
  Finset.sup'_eq_of_forall _ _ fun n _ ↦ by simp [hconst n]

/-- Macro-scale global error functional
$\mathcal{I}^N(\tilde{P}, T) =
\mathbb{E}\bigl[\frac{1}{N} \sum_{i=1}^N |\tilde{X}_i(T) - X^N_i(T)|\bigr]$. -/
def globalError {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) : ℝ :=
  ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)|) ∂P

lemma globalError_def {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) :
    globalError P Xfull Xtilde T =
      ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N,
        |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)|) ∂P := rfl

lemma globalError_nonneg {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) :
    0 ≤ globalError P Xfull Xtilde T :=
  integral_nonneg fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

lemma globalError_zero_of_eq {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xfull : ℕ → Fin N → Ω → Fin 2) (T : ℕ) :
    globalError P Xfull Xfull T = 0 := by simp [globalError_def]

lemma globalError_symm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (P : Measure Ω) (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) :
    globalError P Xfull Xtilde T = globalError P Xtilde Xfull T := by
  simp only [globalError_def, abs_sub_comm]

/-- Decomposition of `globalError` across communities `k : Fin K`. -/
theorem globalError_eq_sum_community {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (P : Measure Ω) (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) :
    globalError P Xfull Xtilde T =
      ∫ ω, ∑ k : Fin K, (N : ℝ)⁻¹ * ∑ i : Fin N,
        (if (χ i ω).community = k then
          |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)| else 0) ∂P := by
  rw [globalError_def]; congr 1 with ω; simp only [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; simp

private lemma empiricalCommunityOpinion_l1Dist_le_pointwise {Ω : Type*} {N K M₀ : ℕ}
    (χ : Fin N → Ω → AgentFeatures K M₀)
    (Xfull Xtilde : ℕ → Fin N → Ω → Fin 2) (T : ℕ) (ω : Ω) :
    ∑ k : Fin K, |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xfull T) ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k| ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)| := by
  have hterm (k : Fin K) :
      |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xfull T) ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k| ≤
        (N : ℝ)⁻¹ * ∑ i : Fin N,
          if (χ i ω).community = k then
            |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)| else 0 := by
    simp only [empiricalCommunityOpinion_def, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
    rw [← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      split_ifs <;> [rw [abs_sub_comm]; simp])
  calc
    ∑ k : Fin K, |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xfull T) ω k -
          empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (Xtilde T) ω k| ≤
        ∑ k : Fin K, (N : ℝ)⁻¹ * ∑ i : Fin N,
          (if (χ i ω).community = k then
            |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)| else 0) :=
      Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (Xtilde T i ω) - opinionVal (Xfull T i ω)| := by
      simp only [← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]; simp

private lemma integrable_opinion_diff {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P]
    {X₁ X₂ : Fin N → Ω → Fin 2} (h₁ : ∀ i, Measurable (X₁ i)) (h₂ : ∀ i, Measurable (X₂ i)) :
    Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)|)
      P := by
  refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
    (Eventually.of_forall fun ω ↦ ?_)
  · exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ continuous_abs.measurable.comp
      ((measurable_opinionVal.comp (h₁ i)).sub (measurable_opinionVal.comp (h₂ i))))
  · have hnn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N,
        |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)| :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases hN : N = 0
    · subst hN; simp
    · calc
        (N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (X₁ i ω) - opinionVal (X₂ i ω)| ≤
            (N : ℝ)⁻¹ * ∑ _i : Fin N, (1 : ℝ) := by
          gcongr with i; exact abs_opinionVal_sub_le_one _ _
        _ = 1 := by simp [inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN)]

private lemma integrable_empiricalCommunityOpinion_apply {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {χ : Fin N → Ω → AgentFeatures K M₀} (hχ : ∀ i, Measurable (χ i))
    {X : Fin N → Ω → Fin 2} (hX : ∀ i, Measurable (X i)) (k : Fin K) :
    Integrable (fun ω ↦ empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) X ω k) P :=
  Integrable.of_bound (measurable_empiricalCommunityOpinion_apply
    (fun i ↦ AgentFeatures.measurable_community.comp (hχ i)) hX k).aestronglyMeasurable 1
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg ((empiricalCommunityOpinion_mem_communitySimplex _ _ ω).1 k)]
      exact coord_le_one_of_mem_communitySimplex
        (empiricalCommunityOpinion_mem_communitySimplex _ _ ω) k)

private lemma integrable_mkvPublicOpinion_apply {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω)
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2) (T : ℕ) (k : Fin K) :
    Integrable (fun ω ↦ mkvPublicOpinion P c χ X0 B T ω k) P :=
  integrable_condExp (m := influencerFiltration X0 T) (m₀ := mΩ) (μ := P)
    (f := fun ω' ↦ if (χ 0 ω').community = k
      then opinionVal (mkvOpinion P c χ X0 B T 0 ω') else 0)

/-- Expected $\ell_1$ distance between the complete-information empirical community opinion
$P^N(T)$ and the McKean--Vlasov public opinion $P^{\mathrm{MKV}}(T)$ is bounded by
$\mathcal{I}^N(P^{\mathrm{MKV}}, T) + \mathcal{I}^N_{\mathrm{loc}}(P^{\mathrm{MKV}}, T)$. -/
theorem integral_l1Dist_empirical_mkvPublicOpinion_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t i, Measurable (B t i)) (T : ℕ) :
    ∫ ω, (∑ k : Fin K, |empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
        mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T +
        localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T := by
  have hfull_m (i : Fin N) := measurable_fullOpinion c hχ hX0 hB T i
  have hmkv_m (i : Fin N) := measurable_mkvOpinion P c hχ hX0 hB T i
  have h_emp_full (k : Fin K) : Integrable (fun ω ↦ empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k) P :=
    integrable_empiricalCommunityOpinion_apply (P := P) hχ hfull_m k
  have h_emp_mkv (k : Fin K) : Integrable (fun ω ↦ empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k) P :=
    integrable_empiricalCommunityOpinion_apply (P := P) hχ hmkv_m k
  have h_mkv (k : Fin K) := integrable_mkvPublicOpinion_apply P c χ X0 B T k
  have h_int_loc : Integrable (fun ω ↦ ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
        (mkvOpinion P c χ X0 B T) ω k|) P :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun k ω ↦ |mkvPublicOpinion P c χ X0 B T ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
          (mkvOpinion P c χ X0 B T) ω k|)
      fun k _ ↦ ((h_mkv k).sub (h_emp_mkv k)).abs
  have h_int_glob : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      |opinionVal (mkvOpinion P c χ X0 B T i ω) -
        opinionVal (fullOpinion c χ X0 B T i ω)|) P :=
    integrable_opinion_diff (P := P) hmkv_m hfull_m
  have h_int_lhs : Integrable (fun ω ↦ ∑ k : Fin K, |empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
      mkvPublicOpinion P c χ X0 B T ω k|) P :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun k ω ↦ |empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
        (fullOpinion c χ X0 B T) ω k - mkvPublicOpinion P c χ X0 B T ω k|)
      fun k _ ↦ ((h_emp_full k).sub (h_mkv k)).abs
  have hpt (ω : Ω) :
      (∑ k : Fin K, |empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
          mkvPublicOpinion P c χ X0 B T ω k|) ≤
        ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
          opinionVal (fullOpinion c χ X0 B T i ω)|) +
          ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k| := by
    have htri :
        (∑ k : Fin K, |empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
            mkvPublicOpinion P c χ X0 B T ω k|) ≤
          (∑ k : Fin K, |empiricalCommunityOpinion
              (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
              empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) +
            ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
              (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [abs_sub_comm (mkvPublicOpinion P c χ X0 B T ω k)]
      exact abs_sub_le _ _ _
    exact htri.trans (add_le_add_left
      (empiricalCommunityOpinion_l1Dist_le_pointwise χ (fullOpinion c χ X0 B)
        (mkvOpinion P c χ X0 B) T ω) _)
  calc
    ∫ ω, _ ∂P ≤ ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
          opinionVal (fullOpinion c χ X0 B T i ω)| +
        ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) ∂P :=
      integral_mono h_int_lhs (h_int_glob.add h_int_loc) hpt
    _ = globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T +
        ∫ ω, (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
          (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) ∂P :=
      integral_add h_int_glob h_int_loc
    _ ≤ _ := add_le_add le_rfl
      (by simpa [mkvApprox_apply] using
        le_localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T 0)

/-- For any approximate public opinion process `Ptilde` bounded by `1` and any agent `n`, the
expected $\ell_1$ distance between $\tilde{P}_n(T)$ and $P^{\mathrm{MKV}}(T)$ is bounded by
$\mathcal{I}^N_{\mathrm{loc}}(\tilde{P}, T) + \mathcal{I}^N(\tilde{P}, T) +
\mathcal{I}^N(P^{\mathrm{MKV}}, T) + \mathcal{I}^N_{\mathrm{loc}}(P^{\mathrm{MKV}}, T)$. -/
theorem integral_l1Dist_approx_mkvPublicOpinion_le {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (X0 : ℕ → Ω → Fin M₀ → Fin 2) (B : ℕ → Fin N → Ω → Fin 2)
    (Ptilde : ℕ → Fin N → Ω → Fin K → ℝ)
    (hχ : ∀ i, Measurable (χ i)) (hX0 : ∀ t, Measurable (X0 t))
    (hB : ∀ t i, Measurable (B t i)) (hPtilde : ∀ t i, Measurable (Ptilde t i))
    (hPtilde_bd : ∀ t i ω k, |Ptilde t i ω k| ≤ 1) (T : ℕ) (n : Fin N) :
    ∫ ω, (∑ k : Fin K, |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ∂P ≤
      localError P χ (approxOpinion c χ X0 B Ptilde) Ptilde T +
        globalError P (fullOpinion c χ X0 B) (approxOpinion c χ X0 B Ptilde) T +
        globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T +
        localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T := by
  have happrox_m (i : Fin N) := measurable_approxOpinion c hχ hX0 hB hPtilde T i
  have hfull_m (i : Fin N) := measurable_fullOpinion c hχ hX0 hB T i
  have hmkv_m (i : Fin N) := measurable_mkvOpinion P c hχ hX0 hB T i
  have h_emp_approx (k : Fin K) : Integrable (fun ω ↦ empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k) P :=
    integrable_empiricalCommunityOpinion_apply (P := P) hχ happrox_m k
  have h_emp_mkv (k : Fin K) : Integrable (fun ω ↦ empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k) P :=
    integrable_empiricalCommunityOpinion_apply (P := P) hχ hmkv_m k
  have h_Ptilde (k : Fin K) : Integrable (fun ω ↦ Ptilde T n ω k) P :=
    Integrable.of_bound ((measurable_pi_apply k).comp (hPtilde T n)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hPtilde_bd T n ω k)
  have h_mkv (k : Fin K) := integrable_mkvPublicOpinion_apply P c χ X0 B T k
  have h_lhs : Integrable
      (fun ω ↦ ∑ k : Fin K, |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) P :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun k ω ↦ |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|)
      fun k _ ↦ ((h_Ptilde k).sub (h_mkv k)).abs
  have h1 : Integrable (fun ω ↦ ∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
      (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) P :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun k ω ↦ |Ptilde T n ω k - empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|)
      fun k _ ↦ ((h_Ptilde k).sub (h_emp_approx k)).abs
  have h2 : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
        opinionVal (fullOpinion c χ X0 B T i ω)|) P :=
    integrable_opinion_diff (P := P) happrox_m hfull_m
  have h3 : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
      |opinionVal (mkvOpinion P c χ X0 B T i ω) -
        opinionVal (fullOpinion c χ X0 B T i ω)|) P :=
    integrable_opinion_diff (P := P) hmkv_m hfull_m
  have h4 : Integrable (fun ω ↦ ∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k -
      empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
        (mkvOpinion P c χ X0 B T) ω k|) P :=
    integrable_finsetSum (s := Finset.univ)
      (f := fun k ω ↦ |mkvPublicOpinion P c χ X0 B T ω k -
        empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community)
          (mkvOpinion P c χ X0 B T) ω k|)
      fun k _ ↦ ((h_mkv k).sub (h_emp_mkv k)).abs
  have hpt (ω : Ω) :
      (∑ k : Fin K, |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ≤
        (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
          ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
            opinionVal (fullOpinion c χ X0 B T i ω)|) +
          ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
            opinionVal (fullOpinion c χ X0 B T i ω)|) +
          (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) := by
    have htri :
        (∑ k : Fin K, |Ptilde T n ω k - mkvPublicOpinion P c χ X0 B T ω k|) ≤
          (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
              (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
            (∑ k : Fin K, |empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k -
                empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k|) +
            (∑ k : Fin K, |empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k -
                empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) +
            (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have ha := abs_sub_le (Ptilde T n ω k) (empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k)
        (mkvPublicOpinion P c χ X0 B T ω k)
      have hb := abs_sub_le (empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k)
        (empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k)
        (mkvPublicOpinion P c χ X0 B T ω k)
      have hc := abs_sub_le (empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (fullOpinion c χ X0 B T) ω k)
        (empiricalCommunityOpinion (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k)
        (mkvPublicOpinion P c χ X0 B T ω k)
      rw [abs_sub_comm (empiricalCommunityOpinion
        (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k)] at hc
      linarith
    have hb1 := empiricalCommunityOpinion_l1Dist_le_pointwise χ (approxOpinion c χ X0 B Ptilde)
      (fullOpinion c χ X0 B) T ω
    simp_rw [abs_sub_comm (opinionVal (fullOpinion c χ X0 B T _ ω))] at hb1
    have hb2 := empiricalCommunityOpinion_l1Dist_le_pointwise χ (fullOpinion c χ X0 B)
      (mkvOpinion P c χ X0 B) T ω
    linarith
  calc
    ∫ ω, _ ∂P ≤ ∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
          ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
            opinionVal (fullOpinion c χ X0 B T i ω)|) +
          ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
            opinionVal (fullOpinion c χ X0 B T i ω)|) +
          (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|)) ∂P :=
      integral_mono h_lhs (((h1.add h2).add h3).add h4) hpt
    _ = (∫ ω, (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) ∂P) +
          globalError P (fullOpinion c χ X0 B) (approxOpinion c χ X0 B Ptilde) T +
          globalError P (fullOpinion c χ X0 B) (mkvOpinion P c χ X0 B) T +
          (∫ ω, (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
            (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) ∂P) := by
      have ha :
          ∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|) +
              (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|)) ∂P =
            (∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
                ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                  opinionVal (fullOpinion c χ X0 B T i ω)|) +
                ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
                  opinionVal (fullOpinion c χ X0 B T i ω)|)) ∂P) +
              ∫ ω, (∑ k : Fin K, |mkvPublicOpinion P c χ X0 B T ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (mkvOpinion P c χ X0 B T) ω k|) ∂P :=
        integral_add ((h1.add h2).add h3) h4
      have hb :
          ∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|)) ∂P =
            (∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                  (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
                ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                  opinionVal (fullOpinion c χ X0 B T i ω)|)) ∂P) +
              ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (mkvOpinion P c χ X0 B T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|) ∂P :=
        integral_add (h1.add h2) h3
      have hc :
          ∫ ω, ((∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) +
              ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|)) ∂P =
            (∫ ω, (∑ k : Fin K, |Ptilde T n ω k - empiricalCommunityOpinion
                (fun i ω' ↦ (χ i ω').community) (approxOpinion c χ X0 B Ptilde T) ω k|) ∂P) +
              ∫ ω, ((N : ℝ)⁻¹ * ∑ i : Fin N, |opinionVal (approxOpinion c χ X0 B Ptilde T i ω) -
                opinionVal (fullOpinion c χ X0 B T i ω)|) ∂P :=
        integral_add h1 h2
      rw [ha, hb, hc]; rfl
    _ ≤ _ := by
      gcongr
      · exact le_localError P χ (approxOpinion c χ X0 B Ptilde) Ptilde T n
      · simpa [mkvApprox_apply] using
          le_localError P χ (mkvOpinion P c χ X0 B) (mkvApprox P c χ X0 B) T 0

/-- Macro-scale mean influence function
$\phi_k(p, x^0) = \mathbb{P}(c_{\kappa_0} \cdot p + c^0_0 \cdot x^0 > s_0,\; \kappa_0 = k)$. -/
def meanInfluence {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (k : Fin K) : ℝ :=
  P.real {ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold ∧ (f₀ ω).community = k}

lemma meanInfluence_def {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (k : Fin K) :
    meanInfluence P c f₀ p x0 k =
      P.real {ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold ∧ (f₀ ω).community = k} := rfl

/-- Summing `meanInfluence` over all communities `k` gives the total exceedance probability. -/
theorem sum_meanInfluence_eq {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsFiniteMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    {f₀ : Ω → AgentFeatures K M₀} (hf₀ : Measurable f₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) :
    ∑ k : Fin K, meanInfluence P c f₀ p x0 k =
      P.real {ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold} := by
  have hs_meas (k : Fin K) : MeasurableSet {ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold ∧
      (f₀ ω).community = k} :=
    (measurableSet_lt (AgentFeatures.measurable_threshold.comp hf₀)
      (measurable_opinionScore c hf₀ measurable_const measurable_const)).inter
      (measurableSet_eq_fun (AgentFeatures.measurable_community.comp hf₀) measurable_const)
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) (fun k ↦
      {ω | opinionScore c (f₀ ω) p x0 > (f₀ ω).threshold ∧ (f₀ ω).community = k}) := by
    intro k₁ _ k₂ _ hne
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro ω ⟨_, h1⟩ ⟨_, h2⟩
    exact hne (h1.symm.trans h2)
  simp only [meanInfluence_def]
  rw [← measureReal_biUnion_finset hdisj (fun k _ ↦ hs_meas k)]
  congr 1; ext ω; simp

/-- `meanInfluence` takes values in `communitySimplex K`. -/
theorem meanInfluence_mem_communitySimplex {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (c : Matrix (Fin K) (Fin K) ℝ)
    {f₀ : Ω → AgentFeatures K M₀} (hf₀ : Measurable f₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) :
    meanInfluence P c f₀ p x0 ∈ communitySimplex K := by
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  rw [sum_meanInfluence_eq P c hf₀ p x0]
  exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le

/-- `meanInfluence` depends only on the distribution of `f₀`. -/
theorem meanInfluence_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    {P : Measure Ω} (c : Matrix (Fin K) (Fin K) ℝ)
    {f₀ f₁ : Ω → AgentFeatures K M₀} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁)
    (hid : IdentDistrib f₀ f₁ P P) (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (k : Fin K) :
    meanInfluence P c f₀ p x0 k = meanInfluence P c f₁ p x0 k := by
  have hm : MeasurableSet {a : AgentFeatures K M₀ |
      opinionScore c a p x0 > a.threshold ∧ a.community = k} :=
    (measurableSet_lt AgentFeatures.measurable_threshold
      (measurable_opinionScore c measurable_id measurable_const measurable_const)).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  have hmap := congrArg (fun μ : Measure (AgentFeatures K M₀) ↦ μ.real
    {a | opinionScore c a p x0 > a.threshold ∧ a.community = k}) hid.map_eq
  simpa [meanInfluence_def, map_measureReal_apply hf₀ hm, map_measureReal_apply hf₁ hm] using hmap

/-- Empirical macro-scale influence function
$\Phi^N_k(p, x^0) = \frac{1}{N} \sum_{n=1}^N \mathbf{1}_{c_k \cdot p + c^0_n \cdot x^0 > s_n}
\mathbf{1}_{\kappa_n = k}$. -/
def empiricalInfluence {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (ω : Ω) (k : Fin K) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n : Fin N,
    if opinionScore c (χ n ω) p x0 > (χ n ω).threshold ∧ (χ n ω).community = k then 1 else 0

lemma empiricalInfluence_def {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (ω : Ω) (k : Fin K) :
    empiricalInfluence c χ p x0 ω k = (N : ℝ)⁻¹ * ∑ n : Fin N,
      if opinionScore c (χ n ω) p x0 > (χ n ω).threshold ∧ (χ n ω).community = k
      then 1 else 0 := rfl

/-- `empiricalInfluence` always lies in `communitySimplex K`. -/
theorem empiricalInfluence_mem_communitySimplex {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (ω : Ω) :
    empiricalInfluence c χ p x0 ω ∈ communitySimplex K := by
  refine ⟨fun _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  simp only [empiricalInfluence_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum : (∑ n : Fin N, ∑ k : Fin K,
      if opinionScore c (χ n ω) p x0 > (χ n ω).threshold ∧ (χ n ω).community = k
      then (1 : ℝ) else 0) ≤ (N : ℝ) := by
    calc
      ∑ n : Fin N, ∑ k : Fin K, _ ≤ ∑ _n : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        have hle (k : Fin K) :
            (if opinionScore c (χ n ω) p x0 > (χ n ω).threshold ∧ (χ n ω).community = k
              then (1 : ℝ) else 0) ≤ if (χ n ω).community = k then (1 : ℝ) else 0 := by
          split_ifs with h1 h2 <;> norm_num
          exact absurd h1.2 h2
        exact (Finset.sum_le_sum fun k _ ↦ hle k).trans (by simp)
      _ = (N : ℝ) := by simp
  by_cases hN : N = 0
  · subst hN; simp
  · calc
      (N : ℝ)⁻¹ * _ ≤ (N : ℝ)⁻¹ * (N : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr hN)

@[fun_prop] theorem measurable_empiricalInfluence {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) {χ : Fin N → Ω → AgentFeatures K M₀}
    (hχ : ∀ n, Measurable (χ n)) (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) :
    Measurable (empiricalInfluence c χ p x0) := by
  refine measurable_pi_iff.mpr fun k ↦ measurable_const.mul (Finset.measurable_sum _ fun n _ ↦ ?_)
  exact measurable_const.ite ((measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
    (measurable_opinionScore c (hχ n) measurable_const measurable_const)).inter
    (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ n)) measurable_const))
    measurable_const

/-- Monotonicity of `empiricalInfluence` in the community-wise score `∑ l, c k l * p l`. -/
theorem empiricalInfluence_mono_of_dot_le {Ω : Type*} {N K M₀ : ℕ}
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    {p q : Fin K → ℝ} {k : Fin K}
    (hdot : ∑ l : Fin K, c k l * p l ≤ ∑ l : Fin K, c k l * q l)
    (x0 : Fin M₀ → Fin 2) (ω : Ω) :
    empiricalInfluence c χ p x0 ω k ≤ empiricalInfluence c χ q x0 ω k := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg N))
  split_ifs with hp hq hq
  · exact le_rfl
  · exfalso; apply hq; refine ⟨lt_of_lt_of_le hp.1 ?_, hp.2⟩
    simp only [opinionScore_def, hp.2]; linarith
  · norm_num
  · exact le_rfl

/-- Unbiasedness of `empiricalInfluence` under identically distributed features:
$\mathbb{E}[\Phi^N_k(p, x^0)] = \phi_k(p, x^0)$. -/
theorem integral_empiricalInfluence_eq_meanInfluence {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] (P : Measure Ω) [IsFiniteMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ : ∀ n, Measurable (χ n)) (hident : ∀ n, IdentDistrib (χ n) (χ 0) P P)
    (p : Fin K → ℝ) (x0 : Fin M₀ → Fin 2) (k : Fin K) :
    ∫ ω, empiricalInfluence c χ p x0 ω k ∂P = meanInfluence P c (χ 0) p x0 k := by
  let A (n : Fin N) : Set Ω :=
    {ω | opinionScore c (χ n ω) p x0 > (χ n ω).threshold ∧ (χ n ω).community = k}
  have hAm (n : Fin N) : MeasurableSet (A n) :=
    (measurableSet_lt (AgentFeatures.measurable_threshold.comp (hχ n))
      (measurable_opinionScore c (hχ n) measurable_const measurable_const)).inter
      (measurableSet_eq_fun (AgentFeatures.measurable_community.comp (hχ n)) measurable_const)
  have hrew (ω : Ω) : empiricalInfluence c χ p x0 ω k =
      (N : ℝ)⁻¹ * ∑ n : Fin N, (A n).indicator (fun _ ↦ (1 : ℝ)) ω := by
    simp [empiricalInfluence_def, A, Set.indicator]
  simp_rw [hrew, integral_const_mul]
  rw [integral_finsetSum Finset.univ (f := fun n ω ↦ (A n).indicator (fun _ ↦ (1 : ℝ)) ω)
    fun n _ ↦ (integrable_const (1 : ℝ)).indicator (hAm n)]
  have hterm (n : Fin N) :
      ∫ ω, (A n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = meanInfluence P c (χ 0) p x0 k := by
    have hind : ∫ ω, (A n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = P.real (A n) := by
      simpa [smul_eq_mul] using integral_indicator_const (1 : ℝ) (hAm n)
    rw [hind, ← meanInfluence_def P c (χ n) p x0 k]
    exact meanInfluence_eq_of_identDistrib c (hχ n) (hχ 0) (hident n) p x0 k
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero (R := ℝ).mpr (NeZero.ne N)), one_mul]

/-- Uniform $\ell_1$ deviation
$\|\boldsymbol{\Phi}^N - \boldsymbol{\phi}\|(\omega) =
\sup_{p \in \mathcal{S}_K,\, x^0 \in \{0, 1\}^{M_0}}
\sum_{k=1}^K |\Phi^N_k(p, x^0)(\omega) - \phi_k(p, x^0)|$. -/
def empiricalInfluenceSupNorm {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (ω : Ω) : ℝ :=
  sSup {r : ℝ | ∃ p ∈ communitySimplex K, ∃ x0 : Fin M₀ → Fin 2,
    r = ∑ k : Fin K, |empiricalInfluence c χ p x0 ω k - meanInfluence P c (χ 0) p x0 k|}

lemma empiricalInfluenceSupNorm_def {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ} [NeZero N]
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (ω : Ω) :
    empiricalInfluenceSupNorm P c χ ω = sSup {r : ℝ | ∃ p ∈ communitySimplex K,
      ∃ x0 : Fin M₀ → Fin 2, r = ∑ k : Fin K,
        |empiricalInfluence c χ p x0 ω k - meanInfluence P c (χ 0) p x0 k|} := rfl

theorem empiricalInfluenceSupNorm_nonempty {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (χ : Fin N → Ω → AgentFeatures K M₀) (ω : Ω) :
    {r : ℝ | ∃ p ∈ communitySimplex K, ∃ x0 : Fin M₀ → Fin 2,
      r = ∑ k : Fin K, |empiricalInfluence c χ p x0 ω k -
        meanInfluence P c (χ 0) p x0 k|}.Nonempty :=
  ⟨_, 0, zero_mem_communitySimplex K, 0, rfl⟩

theorem empiricalInfluenceSupNorm_bddAbove {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ0 : Measurable (χ 0)) (ω : Ω) :
    BddAbove {r : ℝ | ∃ p ∈ communitySimplex K, ∃ x0 : Fin M₀ → Fin 2,
      r = ∑ k : Fin K, |empiricalInfluence c χ p x0 ω k -
        meanInfluence P c (χ 0) p x0 k|} :=
  ⟨2, fun _ ⟨p, _, x0, hr⟩ ↦ hr ▸ l1Dist_le_two_of_mem_communitySimplex
    (empiricalInfluence_mem_communitySimplex c χ p x0 ω)
    (meanInfluence_mem_communitySimplex P c hχ0 p x0)⟩

theorem le_empiricalInfluenceSupNorm {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ0 : Measurable (χ 0)) {p : Fin K → ℝ} (hp : p ∈ communitySimplex K)
    (x0 : Fin M₀ → Fin 2) (ω : Ω) :
    ∑ k : Fin K, |empiricalInfluence c χ p x0 ω k - meanInfluence P c (χ 0) p x0 k| ≤
      empiricalInfluenceSupNorm P c χ ω :=
  le_csSup (empiricalInfluenceSupNorm_bddAbove P c χ hχ0 ω) ⟨p, hp, x0, rfl⟩

theorem empiricalInfluenceSupNorm_nonneg {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ0 : Measurable (χ 0)) (ω : Ω) :
    0 ≤ empiricalInfluenceSupNorm P c χ ω :=
  (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).trans
    (le_empiricalInfluenceSupNorm P c χ hχ0 (zero_mem_communitySimplex K) 0 ω)

theorem empiricalInfluenceSupNorm_le_two {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) (χ : Fin N → Ω → AgentFeatures K M₀)
    (hχ0 : Measurable (χ 0)) (ω : Ω) :
    empiricalInfluenceSupNorm P c χ ω ≤ 2 :=
  csSup_le (empiricalInfluenceSupNorm_nonempty P c χ ω) fun _ ⟨p, _, x0, hr⟩ ↦
    hr ▸ l1Dist_le_two_of_mem_communitySimplex
      (empiricalInfluence_mem_communitySimplex c χ p x0 ω)
      (meanInfluence_mem_communitySimplex P c hχ0 p x0)

/-- Lipschitz hypothesis `(H_φ)` on the macro-scale mean influence function `meanInfluence`:
`0 < K_φ` and $\|\boldsymbol{\phi}(p, x^0) - \boldsymbol{\phi}(q, x^0)\|_1 \le K_\phi \|p - q\|_1$
for all $p, q \in \mathcal{S}_K$ and $x^0 \in \{0, 1\}^{M_0}$. -/
def IsLipschitzMeanInfluence {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (K_φ : ℝ) : Prop :=
  0 < K_φ ∧ ∀ p ∈ communitySimplex K, ∀ q ∈ communitySimplex K, ∀ x0 : Fin M₀ → Fin 2,
    ∑ k : Fin K, |meanInfluence P c f₀ p x0 k - meanInfluence P c f₀ q x0 k| ≤
      K_φ * ∑ k : Fin K, |p k - q k|

lemma isLipschitzMeanInfluence_def {Ω : Type*} [MeasurableSpace Ω] {K M₀ : ℕ}
    (P : Measure Ω) (c : Matrix (Fin K) (Fin K) ℝ)
    (f₀ : Ω → AgentFeatures K M₀) (K_φ : ℝ) :
    IsLipschitzMeanInfluence P c f₀ K_φ ↔
      0 < K_φ ∧ ∀ p ∈ communitySimplex K, ∀ q ∈ communitySimplex K, ∀ x0 : Fin M₀ → Fin 2,
        ∑ k : Fin K, |meanInfluence P c f₀ p x0 k - meanInfluence P c f₀ q x0 k| ≤
          K_φ * ∑ k : Fin K, |p k - q k| := Iff.rfl

end ErrorsAndInfluence

end Papers.arxiv_2306_16553
