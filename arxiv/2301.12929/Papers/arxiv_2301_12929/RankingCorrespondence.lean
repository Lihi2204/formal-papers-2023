module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anson Bastos, Kuldeep Singh, Abhishek
   Nadgeri, Johannes Hoffart, Toyotaro Suzumura, Manish Singh, "Can Persistent Homology provide
   an efficient alternative for Evaluation of Knowledge Graph Completion Methods?",
   arXiv:2301.12929 (v1), https://arxiv.org/abs/2301.12929. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12929.PermCalculus
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Probability.Moments.Variance

/-!
# Population Ranking Metrics, Theorem 4.2 / Theorem 7.2 Correspondence, and Empirical Bridge

Formalizes finite-sample and population Knowledge Graph Embedding (`KGE`) ranking metrics (`MR`,
`MRR`, `Hits@N`), the exact affine identity linking population `expectedMeanRank` to `PERM`,
strict monotonicity in the negative-score mean `m_ν`, Theorem 4.2 / Theorem 7.2
(`thm_corr_kp_ranking_main` / `thm_corr_kp_ranking_metrics_apndx`) establishing one-to-one
monotone correspondence between `KP` and all three ranking metrics on each consistent half-line,
the acyclic 0-dimensional death-count CDF identity, unbiasedness and finite-sample Chebyshev
concentration for `K` i.i.d. test evaluations, the equal-variance derivative cancellation note,
cutoff-boundary counterexamples, and a joint intended-domain witness.

## Main declarations

- **Finite-sample and population KGE ranking metrics**: `sampleRank`, `tripleRank_eq_sampleRank`,
  `rankingProdMeasure`, `expectedMeanRank`, `expectedMRR`, `expectedHitsAt`, together with
  measurability, monotonicity, and sharp range bounds.
- **Exact `expectedMeanRank ↔ PERM` identity and strict monotonicity**:
  `expectedMeanRank_eq_one_add_mul_prod_le`, `expectedMeanRank_gaussianReal`,
  `expectedMeanRank_gaussianReal_strictMono_mean_neg`,
  `expectedMRR_gaussianReal_strictAnti_mean_neg`, `expectedHitsAt_gaussianReal_pos`,
  `expectedHitsAt_gaussianReal_strictAnti_mean_neg`.
- **Theorem 4.2 / Theorem 7.2 (`thm_corr_kp_ranking_main` /
  `thm_corr_kp_ranking_metrics_apndx`)**: `thm_corr_kp_meanRank_upper`,
  `thm_corr_kp_mrr_upper`, `thm_corr_kp_hitsAt_upper`, `thm_corr_kp_ranking_upper`,
  `thm_corr_kp_meanRank_lower`, `thm_corr_kp_mrr_lower`, `thm_corr_kp_hitsAt_lower`,
  `thm_corr_kp_ranking_lower`.
- **Empirical-to-population bridge and acyclic 0D death-CDF**:
  `cdf_empirical_death_eq_acyclic_sublevel_deaths`, `meanRank_eq_avg_sampleRank`,
  `meanReciprocalRank_eq_avg_sampleRank`, `hitsAt_eq_avg_sampleRank`,
  `integral_avg_sampleRank_eq_expectedMeanRank`, `integral_avg_sampleMRR_eq_expectedMRR`,
  `integral_avg_sampleHitsAt_eq_expectedHitsAt`, `chebyshev_iid_Icc`, `chebyshev_empiricalHitsAt`,
  `chebyshev_empiricalMRR`, `chebyshev_empiricalMeanRank`.
- **Gradient note, boundary counterexample, and non-vacuity witness**:
  `kp_sq_var_deriv_sum_nonpos`, `equal_var_kp_sq_deriv_sum_eq_zero`,
  `counterexample_hitsAt_cutoff_boundary`, `rankingCorrespondence_nonvacuity_witness`.

## Source correspondence

- `main.tex` (`arXiv:2301.12929v1`):
  - `\label{thm_corr_kp_ranking_main}` (lines 461–464): correspondence of `KP` with `MR`, `MRR`,
    and `Hits@N` ("with high probability").
  - `\label{thm_corr_kp_ranking_metrics_apndx}` (lines 1065–1067): Gaussian mean-shift analysis
    across `m_ν ≥ m_μ` and `m_ν ≤ m_μ`.
  - Variance-gradient sum note (lines 918, 926–930): `kp_sq_var_deriv_sum_nonpos`,
    `equal_var_kp_sq_deriv_sum_eq_zero`.

## Formalization Notes

See `README.md#formalization-notes` for the half-line orientation (`m_ν ≤ m_μ`),
fixed-variance hypothesis, and the `Hits@N` cutoff condition `1 ≤ N ≤ M`.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12929

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

/-! ### 1. Finite-Sample and Population KGE Ranking Metrics -/

section RankingMetrics

/-- Pessimistically-tied rank `1 + |{i : Fin M | x ≤ y i}|` of a positive triple score `x`
against `M` negative candidate scores `y : Fin M → ℝ`. -/
def sampleRank {M : ℕ} (x : ℝ) (y : Fin M → ℝ) : ℕ :=
  1 + Finset.card (Finset.univ.filter fun i : Fin M ↦ x ≤ y i)

theorem sampleRank_def {M : ℕ} (x : ℝ) (y : Fin M → ℝ) :
    sampleRank x y = 1 + Finset.card (Finset.univ.filter fun i : Fin M ↦ x ≤ y i) := by rfl

/-- Every sample rank is at least `1`. -/
theorem one_le_sampleRank {M : ℕ} (x : ℝ) (y : Fin M → ℝ) : 1 ≤ sampleRank x y := by
  rw [sampleRank_def]
  omega

/-- Every sample rank against `M` negatives is at most `M + 1`. -/
theorem sampleRank_le_succ {M : ℕ} (x : ℝ) (y : Fin M → ℝ) : sampleRank x y ≤ M + 1 := by
  rw [sampleRank_def]
  have hle : (Finset.univ.filter fun i : Fin M ↦ x ≤ y i).card ≤ M := by
    calc (Finset.univ.filter fun i : Fin M ↦ x ≤ y i).card
        ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
      _ = M := Finset.card_fin M
  omega

/-- Increasing negative candidate scores can only increase (worsen) the sample rank. -/
theorem sampleRank_mono_y {M : ℕ} (x : ℝ) {y y' : Fin M → ℝ} (hy : ∀ i, y i ≤ y' i) :
    sampleRank x y ≤ sampleRank x y' := by
  rw [sampleRank_def, sampleRank_def]
  have hsub : (Finset.univ.filter fun i : Fin M ↦ x ≤ y i) ⊆
      Finset.univ.filter fun i : Fin M ↦ x ≤ y' i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hy i)
  exact Nat.add_le_add_left (Finset.card_le_card hsub) 1

/-- Increasing the positive triple score can only decrease (improve) the sample rank. -/
theorem sampleRank_anti_x {M : ℕ} {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) (y : Fin M → ℝ) :
    sampleRank x₂ y ≤ sampleRank x₁ y := by
  rw [sampleRank_def, sampleRank_def]
  have hsub : (Finset.univ.filter fun i : Fin M ↦ x₂ ≤ y i) ⊆
      Finset.univ.filter fun i : Fin M ↦ x₁ ≤ y i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hx.trans hi
  exact Nat.add_le_add_left (Finset.card_le_card hsub) 1

/-- Real-cast indicator-sum expansion of `sampleRank`. -/
theorem sampleRank_coe_eq_one_add_sum {M : ℕ} (x : ℝ) (y : Fin M → ℝ) :
    (sampleRank x y : ℝ) = 1 + ∑ i : Fin M, if x ≤ y i then (1 : ℝ) else 0 := by
  rw [sampleRank_def, Nat.cast_add, Nat.cast_one, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- `sampleRank` is measurable on the product space `ℝ × (Fin M → ℝ)`. -/
theorem measurable_sampleRank {M : ℕ} :
    Measurable (fun z : ℝ × (Fin M → ℝ) ↦ sampleRank z.1 z.2) := by
  have heq : (fun z : ℝ × (Fin M → ℝ) ↦ sampleRank z.1 z.2) =
      fun z ↦ 1 + ∑ i : Fin M, if z.1 ≤ z.2 i then (1 : ℕ) else 0 := by
    ext z
    rw [sampleRank_def, Finset.card_filter]
  rw [heq]
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hs : MeasurableSet {z : ℝ × (Fin M → ℝ) | z.1 ≤ z.2 i} :=
    measurableSet_le measurable_fst ((measurable_pi_apply i).comp measurable_snd)
  exact Measurable.ite hs measurable_const measurable_const

/-- Exact equivalence between `Defs.tripleRank` on a negative candidate pool `neg` and
`sampleRank` under any indexing bijection `e : Fin M ≃ neg`. -/
theorem tripleRank_eq_sampleRank {E R : Type*} {M : ℕ} (s : (E × R × E) → ℝ)
    (neg : Finset (E × R × E)) (e : Fin M ≃ neg) (τ : E × R × E) :
    tripleRank s neg τ = sampleRank (s τ) (fun i ↦ s (e i).1) := by
  rw [tripleRank_def, sampleRank_def]
  congr 1
  have hcoe : (↑neg : Set (E × R × E)) ∩ {τ' | s τ ≤ s τ'} =
      ↑(neg.filter fun τ' ↦ s τ ≤ s τ') := by
    ext τ'
    simp
  rw [hcoe, Set.ncard_coe_finset]
  symm
  refine Finset.card_nbij (fun i ↦ (e i).1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ ?_)
    (fun τ' hτ' ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨(e i).2, hi⟩
  · exact e.injective (Subtype.ext h)
  · simp only [Finset.mem_coe, Finset.mem_filter] at hτ'
    refine ⟨e.symm ⟨τ', hτ'.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply]
      exact hτ'.2
    · simp

/-- Joint sampling measure `μ ⊗ ν^{⊗ M}` on a positive triple score `x ~ μ` and `M` i.i.d.
negative candidate scores `y ~ ν^{⊗ M}`. -/
def rankingProdMeasure (M : ℕ) (μ ν : Measure ℝ) : Measure (ℝ × (Fin M → ℝ)) :=
  μ.prod (Measure.pi fun _ ↦ ν)

theorem rankingProdMeasure_def (M : ℕ) (μ ν : Measure ℝ) :
    rankingProdMeasure M μ ν = μ.prod (Measure.pi fun _ ↦ ν) := by rfl

instance instIsProbabilityMeasure_rankingProdMeasure (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (rankingProdMeasure M μ ν) := by
  rw [rankingProdMeasure_def]
  infer_instance

/-- Population Expected Mean Rank (`E[MR]`) for one positive score drawn from `μ` against `M`
i.i.d. negative scores drawn from `ν`. -/
def expectedMeanRank (M : ℕ) (μ ν : Measure ℝ) : ℝ :=
  ∫ z, (sampleRank z.1 z.2 : ℝ) ∂rankingProdMeasure M μ ν

theorem expectedMeanRank_def (M : ℕ) (μ ν : Measure ℝ) :
    expectedMeanRank M μ ν = ∫ z, (sampleRank z.1 z.2 : ℝ) ∂rankingProdMeasure M μ ν := by rfl

/-- Population Expected Mean Reciprocal Rank (`E[MRR]`). -/
def expectedMRR (M : ℕ) (μ ν : Measure ℝ) : ℝ :=
  ∫ z, ((sampleRank z.1 z.2 : ℝ))⁻¹ ∂rankingProdMeasure M μ ν

theorem expectedMRR_def (M : ℕ) (μ ν : Measure ℝ) :
    expectedMRR M μ ν = ∫ z, ((sampleRank z.1 z.2 : ℝ))⁻¹ ∂rankingProdMeasure M μ ν := by rfl

/-- Population Expected `Hits@N` (`P(sampleRank ≤ N)`). -/
def expectedHitsAt (M N : ℕ) (μ ν : Measure ℝ) : ℝ :=
  (rankingProdMeasure M μ ν).real {z | sampleRank z.1 z.2 ≤ N}

theorem expectedHitsAt_def (M N : ℕ) (μ ν : Measure ℝ) :
    expectedHitsAt M N μ ν = (rankingProdMeasure M μ ν).real {z | sampleRank z.1 z.2 ≤ N} := by
  rfl

private lemma measurable_sampleRank_coe {M : ℕ} :
    Measurable (fun z : ℝ × (Fin M → ℝ) ↦ (sampleRank z.1 z.2 : ℝ)) :=
  measurable_from_top.comp measurable_sampleRank

private lemma integrable_sampleRank_coe (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun z : ℝ × (Fin M → ℝ) ↦ (sampleRank z.1 z.2 : ℝ))
      (rankingProdMeasure M μ ν) := by
  refine Integrable.of_bound measurable_sampleRank_coe.aestronglyMeasurable ((M : ℝ) + 1) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast sampleRank_le_succ z.1 z.2

private lemma integrable_sampleRank_inv (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun z : ℝ × (Fin M → ℝ) ↦ ((sampleRank z.1 z.2 : ℝ))⁻¹)
      (rankingProdMeasure M μ ν) := by
  refine Integrable.of_bound measurable_sampleRank_coe.inv.aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_sampleRank z.1 z.2)

/-- For probability distributions `μ, ν`, `expectedMeanRank` lies in `[1, M + 1]`. -/
theorem expectedMeanRank_mem_Icc (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expectedMeanRank M μ ν ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) := by
  rw [expectedMeanRank_def, Set.mem_Icc]
  have hint := integrable_sampleRank_coe M μ ν
  refine ⟨?_, ?_⟩
  · have hmono : ∫ _ : ℝ × (Fin M → ℝ), (1 : ℝ) ∂rankingProdMeasure M μ ν ≤
        ∫ z, (sampleRank z.1 z.2 : ℝ) ∂rankingProdMeasure M μ ν :=
      integral_mono (integrable_const _) hint fun z ↦ by
        exact_mod_cast one_le_sampleRank z.1 z.2
    simpa using hmono
  · have hmono : ∫ z, (sampleRank z.1 z.2 : ℝ) ∂rankingProdMeasure M μ ν ≤
        ∫ _ : ℝ × (Fin M → ℝ), ((M : ℝ) + 1) ∂rankingProdMeasure M μ ν :=
      integral_mono hint (integrable_const _) fun z ↦ by
        exact_mod_cast sampleRank_le_succ z.1 z.2
    simpa using hmono

/-- For probability distributions `μ, ν`, `expectedMRR` lies in `(0, 1]`. -/
theorem expectedMRR_mem_Ioc (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expectedMRR M μ ν ∈ Set.Ioc (0 : ℝ) 1 := by
  rw [expectedMRR_def, Set.mem_Ioc]
  have hint := integrable_sampleRank_inv M μ ν
  refine ⟨?_, ?_⟩
  · have hpos_lb : (0 : ℝ) < ((M : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    have hmono : ∫ _ : ℝ × (Fin M → ℝ), ((M : ℝ) + 1)⁻¹ ∂rankingProdMeasure M μ ν ≤
        ∫ z, ((sampleRank z.1 z.2 : ℝ))⁻¹ ∂rankingProdMeasure M μ ν := by
      refine integral_mono (integrable_const _) hint fun z ↦ ?_
      have h1 : (0 : ℝ) < (sampleRank z.1 z.2 : ℝ) := by
        exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sampleRank z.1 z.2)
      have hle : (sampleRank z.1 z.2 : ℝ) ≤ (M : ℝ) + 1 := by
        exact_mod_cast sampleRank_le_succ z.1 z.2
      exact (inv_le_inv₀ (by positivity) h1).mpr hle
    have hconst : ∫ _ : ℝ × (Fin M → ℝ), ((M : ℝ) + 1)⁻¹ ∂rankingProdMeasure M μ ν =
        ((M : ℝ) + 1)⁻¹ := by simp
    linarith
  · have hmono : ∫ z, ((sampleRank z.1 z.2 : ℝ))⁻¹ ∂rankingProdMeasure M μ ν ≤
        ∫ _ : ℝ × (Fin M → ℝ), (1 : ℝ) ∂rankingProdMeasure M μ ν := by
      refine integral_mono hint (integrable_const _) fun z ↦ ?_
      exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_sampleRank z.1 z.2)
    simpa using hmono

/-- For probability distributions `μ, ν`, `expectedHitsAt` lies in `[0, 1]`. -/
theorem expectedHitsAt_mem_Icc (M N : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expectedHitsAt M N μ ν ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expectedHitsAt_def, Set.mem_Icc]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

/-- `expectedHitsAt` is monotone nondecreasing in the cutoff `N`. -/
theorem expectedHitsAt_mono_cutoff (M : ℕ) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    expectedHitsAt M N₁ μ ν ≤ expectedHitsAt M N₂ μ ν := by
  rw [expectedHitsAt_def, expectedHitsAt_def]
  have : IsFiniteMeasure (rankingProdMeasure M μ ν) := by
    rw [rankingProdMeasure_def]
    infer_instance
  exact measureReal_mono fun z (hz : sampleRank z.1 z.2 ≤ N₁) ↦ hz.trans hN

/-- At cutoff `N = 0`, `expectedHitsAt` vanishes identically because every rank is at least
`1`. -/
@[simp]
theorem expectedHitsAt_zero (M : ℕ) (μ ν : Measure ℝ) :
    expectedHitsAt M 0 μ ν = 0 := by
  rw [expectedHitsAt_def]
  have hempty : {z : ℝ × (Fin M → ℝ) | sampleRank z.1 z.2 ≤ 0} = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact one_le_sampleRank z.1 z.2
  rw [hempty, measureReal_empty]

/-- Above `M` (i.e., `M < N`, equivalently `M + 1 ≤ N`), `expectedHitsAt` saturates at `1`. -/
theorem expectedHitsAt_of_gt (M N : ℕ) (hN : M < N) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expectedHitsAt M N μ ν = 1 := by
  rw [expectedHitsAt_def]
  have huniv : {z : ℝ × (Fin M → ℝ) | sampleRank z.1 z.2 ≤ N} = Set.univ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (sampleRank_le_succ z.1 z.2).trans hN
  rw [huniv, probReal_univ]

end RankingMetrics

/-! ### 2. Exact `expectedMeanRank ↔ PERM` Identity and Strict Monotonicity -/

section ExactIdentityAndMonotonicity

/-- **Exact affine identity linking `expectedMeanRank` to the bivariate tail probability**:
`expectedMeanRank M μ ν = 1 + M * (μ ⊗ ν)(X ≤ Y)`. -/
theorem expectedMeanRank_eq_one_add_mul_prod_le (M : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    expectedMeanRank M μ ν = 1 + (M : ℝ) * (μ.prod ν).real {p : ℝ × ℝ | p.1 ≤ p.2} := by
  rw [expectedMeanRank_def]
  let f : Fin M → ℝ × (Fin M → ℝ) → ℝ :=
    fun i z ↦ if z.1 ≤ z.2 i then (1 : ℝ) else 0
  have hf_meas : ∀ i, Measurable (f i) := fun i ↦
    Measurable.ite (measurableSet_le measurable_fst ((measurable_pi_apply i).comp measurable_snd))
      measurable_const measurable_const
  have hf_int : ∀ i, Integrable (f i) (rankingProdMeasure M μ ν) := fun i ↦ by
    refine Integrable.of_bound (hf_meas i).aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    dsimp [f]
    split_ifs <;> norm_num
  have hsum_int : Integrable (fun z ↦ ∑ i : Fin M, f i z) (rankingProdMeasure M μ ν) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hf_int i
  have hcongr : (fun z : ℝ × (Fin M → ℝ) ↦ (sampleRank z.1 z.2 : ℝ)) =
      fun z ↦ (1 : ℝ) + ∑ i : Fin M, f i z := by
    ext z
    exact sampleRank_coe_eq_one_add_sum z.1 z.2
  rw [hcongr, integral_add (integrable_const _) hsum_int, integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_finsetSum Finset.univ fun i _ ↦ hf_int i]
  have hterm : ∀ i : Fin M,
      ∫ z, f i z ∂rankingProdMeasure M μ ν = (μ.prod ν).real {p : ℝ × ℝ | p.1 ≤ p.2} := by
    intro i
    let proj : ℝ × (Fin M → ℝ) → ℝ × ℝ := Prod.map id (Function.eval i)
    have hproj_meas : Measurable proj := measurable_id.prodMap (measurable_pi_apply i)
    have hmap : (rankingProdMeasure M μ ν).map proj = μ.prod ν := by
      rw [rankingProdMeasure_def]
      dsimp [proj]
      rw [← Measure.map_prod_map μ (Measure.pi fun _ ↦ ν) measurable_id (measurable_pi_apply i),
        Measure.map_id, (measurePreserving_eval (fun _ ↦ ν) i).map_eq]
    let g : ℝ × ℝ → ℝ := fun p ↦ if p.1 ≤ p.2 then (1 : ℝ) else 0
    have hg_meas : Measurable g :=
      Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        measurable_const measurable_const
    have hcomp : f i = fun z ↦ g (proj z) := by
      ext z
      rfl
    have h_int_map : ∫ z, g (proj z) ∂rankingProdMeasure M μ ν = ∫ p, g p ∂μ.prod ν := by
      rw [← hmap, integral_map hproj_meas.aemeasurable hg_meas.aestronglyMeasurable]
    rw [hcomp, h_int_map]
    have hs : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
      measurableSet_le measurable_fst measurable_snd
    have hg_ind : g = ({p : ℝ × ℝ | p.1 ≤ p.2}).indicator (fun _ ↦ (1 : ℝ)) := by
      ext p
      simp [g, Set.indicator_apply]
    rw [hg_ind, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

private lemma gaussianReal_prod_eq_diag_zero (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    ((gaussianReal mμ vμ).prod (gaussianReal mν vν)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hs : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  rcases ne_or_eq vν 0 with hvν | rfl
  · have : NullSingletonClass (gaussianReal mν vν) := nullSingletonClass_gaussianReal hvν
    rw [Measure.prod_apply hs]
    have hpre : ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := fun x ↦ by
      ext y
      simp [eq_comm]
    simp [hpre]
  · have hvμ : vμ ≠ 0 := by simpa using hv
    have : NullSingletonClass (gaussianReal mμ vμ) := nullSingletonClass_gaussianReal hvμ
    rw [Measure.prod_apply_symm hs]
    have hpre : ∀ y : ℝ, (fun x ↦ (x, y)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {y} := fun y ↦ by
      ext x
      simp
    simp [hpre]

/-- **Exact `expectedMeanRank ↔ PERM` identity for Gaussians**: when `v_μ + v_ν ≠ 0`, the
diagonal `{X = Y}` has measure `0`, so
`expectedMeanRank M (N(m_μ, v_μ)) (N(m_ν, v_ν)) = 1 + M * PERM(N(m_μ, v_μ), N(m_ν, v_ν))`. -/
theorem expectedMeanRank_gaussianReal (M : ℕ) (mμ mν : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal mν vν) =
      1 + (M : ℝ) * perm (gaussianReal mμ vμ) (gaussianReal mν vν) := by
  rw [expectedMeanRank_eq_one_add_mul_prod_le, perm_eq_prod_measureReal_lt]
  have hs_eq : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  have hpart : {p : ℝ × ℝ | p.1 ≤ p.2} =
      {p : ℝ × ℝ | p.1 < p.2} ∪ {p : ℝ × ℝ | p.1 = p.2} := by
    ext ⟨a, b⟩
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {p : ℝ × ℝ | p.1 < p.2} {p : ℝ × ℝ | p.1 = p.2} := by
    rw [Set.disjoint_left]
    intro p hlt heq
    exact hlt.ne heq
  have hdiag : ((gaussianReal mμ vμ).prod (gaussianReal mν vν)).real
      {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [measureReal_def, gaussianReal_prod_eq_diag_zero mμ mν hv, ENNReal.toReal_zero]
  rw [hpart, measureReal_union hdisj hs_eq, hdiag, add_zero]

/-- **Strict monotonicity of `expectedMeanRank` in `m_ν`** for `1 ≤ M` and `v_μ + v_ν ≠ 0`. -/
theorem expectedMeanRank_gaussianReal_strictMono_mean_neg {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ)
    {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    StrictMono (fun mν ↦ expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal mν vν)) := by
  intro m₁ m₂ hm
  dsimp only
  rw [expectedMeanRank_gaussianReal M mμ m₁ hv, expectedMeanRank_gaussianReal M mμ m₂ hv]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  linarith [mul_lt_mul_of_pos_left (strictMono_perm_mean_neg mμ hv hm) hMpos]

private lemma rankingProdMeasure_map_shift (M : ℕ) (mμ m₁ δ : ℝ) (vμ vν : ℝ≥0) :
    (rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal m₁ vν)).map
        (fun z : ℝ × (Fin M → ℝ) ↦ (z.1, fun i ↦ z.2 i + δ)) =
      rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal (m₁ + δ) vν) := by
  rw [rankingProdMeasure_def, rankingProdMeasure_def]
  have hshift_eq : (fun z : ℝ × (Fin M → ℝ) ↦ (z.1, fun i ↦ z.2 i + δ)) =
      Prod.map id (fun (y : Fin M → ℝ) i ↦ y i + δ) := rfl
  have hpi_meas : Measurable (fun (y : Fin M → ℝ) i ↦ y i + δ) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).add measurable_const
  rw [hshift_eq, ← Measure.map_prod_map _ _ measurable_id hpi_meas, Measure.map_id]
  congr 1
  rw [Measure.pi_map_pi (f := fun (_ : Fin M) (x : ℝ) ↦ x + δ) fun _ ↦ by fun_prop]
  congr 1
  funext _
  exact gaussianReal_map_add_const δ

private lemma gaussianReal_Ioo_pos_of_mem {m : ℝ} {v : ℝ≥0} {a b : ℝ} (hab : a < b)
    (hv_or : v ≠ 0 ∨ m ∈ Set.Ioo a b) : 0 < (gaussianReal m v) (Set.Ioo a b) := by
  rcases hv_or with hv | hm
  · simpa [EReal.preimage_coe_Ioo] using
      TauCeti.Probability.gaussianReal_preimage_Ioo_pos m hv (EReal.coe_lt_coe_iff.mpr hab)
  · rcases eq_or_ne v 0 with rfl | hv
    · rw [gaussianReal_zero_var, Measure.dirac_apply_of_mem hm]
      exact zero_lt_one
    · simpa [EReal.preimage_coe_Ioo] using
        TauCeti.Probability.gaussianReal_preimage_Ioo_pos m hv (EReal.coe_lt_coe_iff.mpr hab)

private lemma rankingProdMeasure_box_pos (M : ℕ) (μ ν : Measure ℝ) [IsProbabilityMeasure ν]
    {A : Set ℝ} {B : Fin M → Set ℝ} (hA : 0 < μ A) (hB : ∀ i, 0 < ν (B i)) :
    0 < rankingProdMeasure M μ ν (A ×ˢ Set.univ.pi B) := by
  rw [rankingProdMeasure_def, Measure.prod_prod, Measure.pi_pi]
  exact ENNReal.mul_pos hA.ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hB i).ne')

private lemma integral_lt_of_le_of_pos_measure {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hle : ∀ x, f x ≤ g x) {S : Set α} (hSpos : 0 < μ S)
    (hSlt : ∀ x ∈ S, f x < g x) :
    ∫ x, f x ∂μ < ∫ x, g x ∂μ := by
  have hdiff_nn : ∀ x, 0 ≤ g x - f x := fun x ↦ sub_nonneg.mpr (hle x)
  have hdiff_int : Integrable (fun x ↦ g x - f x) μ := hg.sub hf
  have h_nn : 0 ≤ ∫ x, (g x - f x) ∂μ := integral_nonneg hdiff_nn
  have h_ne : ∫ x, (g x - f x) ∂μ ≠ 0 := by
    intro h0
    have hae : ∀ᵐ x ∂μ, g x - f x = 0 :=
      (integral_eq_zero_iff_of_nonneg hdiff_nn hdiff_int).mp h0
    have hnull : μ {x | g x - f x ≠ 0} = 0 := ae_iff.mp hae
    have hsub : S ⊆ {x | g x - f x ≠ 0} := fun x hx ↦ sub_ne_zero.mpr (hSlt x hx).ne'
    have : μ S = 0 := measure_mono_null hsub hnull
    exact hSpos.ne' this
  have hpos : 0 < ∫ x, (g x - f x) ∂μ := lt_of_le_of_ne h_nn h_ne.symm
  rw [integral_sub hg hf] at hpos
  linarith

private lemma sampleRank_lt_of_witness {M : ℕ} {x : ℝ} {y : Fin M → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    {i₀ : Fin M} (hlo : y i₀ < x) (hhi : x ≤ y i₀ + δ) :
    sampleRank x y < sampleRank x (fun i ↦ y i + δ) := by
  rw [sampleRank_def, sampleRank_def]
  refine Nat.add_lt_add_left (Finset.card_lt_card ?_) 1
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i₀, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hhi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
      exact hlo
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (le_add_of_nonneg_right hδ)

/-- **Strict antitonicity of `expectedMRR` in `m_ν`** for `1 ≤ M` and `v_μ + v_ν ≠ 0`. -/
theorem expectedMRR_gaussianReal_strictAnti_mean_neg {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ)
    {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    StrictAnti (fun mν ↦ expectedMRR M (gaussianReal mμ vμ) (gaussianReal mν vν)) := by
  intro m₁ m₂ hm
  dsimp only
  set δ : ℝ := m₂ - m₁
  have hδ : 0 < δ := sub_pos.mpr hm
  have hm₂ : m₁ + δ = m₂ := by ring
  let P₁ := rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal m₁ vν)
  let P₂ := rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal m₂ vν)
  let T : ℝ × (Fin M → ℝ) → ℝ × (Fin M → ℝ) := fun z ↦ (z.1, fun i ↦ z.2 i + δ)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).add measurable_const)
  have hmap : P₁.map T = P₂ := by
    simpa [P₁, P₂, T, hm₂] using rankingProdMeasure_map_shift M mμ m₁ δ vμ vν
  let f₁ : ℝ × (Fin M → ℝ) → ℝ := fun z ↦ ((sampleRank z.1 z.2 : ℝ))⁻¹
  let f₂ : ℝ × (Fin M → ℝ) → ℝ := fun z ↦ ((sampleRank z.1 (fun i ↦ z.2 i + δ) : ℝ))⁻¹
  have hf₁_meas : Measurable f₁ := measurable_sampleRank_coe.inv
  have hf₂_meas : Measurable f₂ := (measurable_sampleRank_coe.comp hT_meas).inv
  have hf₁_int : Integrable f₁ P₁ := integrable_sampleRank_inv M _ _
  have hf₂_int : Integrable f₂ P₁ := by
    refine Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast one_le_sampleRank z.1 (fun i ↦ z.2 i + δ))
  have hmrr₂ : expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν) = ∫ z, f₂ z ∂P₁ := by
    rw [expectedMRR_def]
    change ∫ z, f₁ z ∂P₂ = ∫ z, f₂ z ∂P₁
    rw [← hmap, integral_map hT_meas.aemeasurable hf₁_meas.aestronglyMeasurable]
  rw [hmrr₂, expectedMRR_def]
  have hle : ∀ z, f₂ z ≤ f₁ z := fun z ↦ by
    dsimp [f₁, f₂]
    have h1 : (0 : ℝ) < (sampleRank z.1 z.2 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sampleRank z.1 z.2)
    have hr : (sampleRank z.1 z.2 : ℝ) ≤ (sampleRank z.1 (fun i ↦ z.2 i + δ) : ℝ) := by
      exact_mod_cast sampleRank_mono_y z.1 fun i ↦ le_add_of_nonneg_right hδ.le
    exact (inv_le_inv₀ (h1.trans_le hr) h1).mpr hr
  let i₀ : Fin M := ⟨0, hM⟩
  rcases eq_or_ne vν 0 with rfl | hvν
  · have hvμ : vμ ≠ 0 := by simpa using hv
    let A : Set ℝ := Set.Ioo m₁ (m₁ + δ)
    let B : Fin M → Set ℝ := fun _ ↦ {m₁}
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (lt_add_of_pos_right m₁ hδ) (Or.inl hvμ)
    have hB_pos : ∀ i, 0 < (gaussianReal m₁ 0) (B i) := fun _ ↦ by
      simp [B, gaussianReal_zero_var]
    have hbox_pos : 0 < P₁ box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    refine integral_lt_of_le_of_pos_measure hf₂_int hf₁_int hle hbox_pos ?_
    intro z hz
    obtain ⟨hx, hy⟩ := hz
    have hy0 : z.2 i₀ = m₁ := by simpa [B] using hy i₀ (Set.mem_univ i₀)
    have hlt : (sampleRank z.1 z.2 : ℝ) < (sampleRank z.1 (fun i ↦ z.2 i + δ) : ℝ) := by
      exact_mod_cast sampleRank_lt_of_witness hδ.le
        (by linarith [hx.1, hy0]) (by linarith [hx.2, hy0])
    have h1 : (0 : ℝ) < (sampleRank z.1 z.2 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sampleRank z.1 z.2)
    exact (inv_lt_inv₀ (h1.trans hlt) h1).mpr hlt
  · let A : Set ℝ := Set.Ioo (mμ - δ / 4) (mμ + δ / 4)
    let B : Fin M → Set ℝ := fun _ ↦ Set.Ioo (mμ - 3 * δ / 4) (mμ - δ / 4)
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
    have hB_pos : ∀ i, 0 < (gaussianReal m₁ vν) (B i) := fun _ ↦
      gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
    have hbox_pos : 0 < P₁ box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    refine integral_lt_of_le_of_pos_measure hf₂_int hf₁_int hle hbox_pos ?_
    intro z hz
    obtain ⟨hx, hy⟩ := hz
    have hy0 := hy i₀ (Set.mem_univ i₀)
    dsimp [B] at hy0
    dsimp [A] at hx
    have hlt : (sampleRank z.1 z.2 : ℝ) < (sampleRank z.1 (fun i ↦ z.2 i + δ) : ℝ) := by
      exact_mod_cast sampleRank_lt_of_witness hδ.le
        (by linarith [hx.1, hy0.2]) (by linarith [hx.2, hy0.1])
    have h1 : (0 : ℝ) < (sampleRank z.1 z.2 : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_sampleRank z.1 z.2)
    exact (inv_lt_inv₀ (h1.trans hlt) h1).mpr hlt

private lemma card_fin_filter_lt {k M : ℕ} (hk : k ≤ M) :
    (Finset.univ.filter fun i : Fin M ↦ i.1 < k).card = k := by
  have heq : (Finset.univ.filter fun i : Fin M ↦ i.1 < k).card = (Finset.range k).card := by
    refine Finset.card_nbij (fun i ↦ i.1) (fun i hi ↦ ?_) (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun n hn ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hi ⊢
      exact hi
    · simp only [Finset.mem_coe, Finset.mem_range] at hn
      refine ⟨⟨n, hn.trans_le hk⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hn
  simpa using heq

/-- For `1 ≤ N` and `v_μ + v_ν ≠ 0`, `expectedHitsAt` is strictly positive. -/
theorem expectedHitsAt_gaussianReal_pos (M N : ℕ) (hN : 1 ≤ N) (mμ mν : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) :
    0 < expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal mν vν) := by
  rw [expectedHitsAt_def]
  let P := rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal mν vν)
  let S : Set (ℝ × (Fin M → ℝ)) := {z | sampleRank z.1 z.2 ≤ N}
  have hfin : P S ≠ ∞ := measure_ne_top P S
  rcases eq_or_ne vν 0 with rfl | hvν
  · have hvμ : vμ ≠ 0 := by simpa using hv
    let A : Set ℝ := Set.Ioo mν (mν + 1)
    let B : Fin M → Set ℝ := fun _ ↦ {mν}
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvμ)
    have hB_pos : ∀ i, 0 < (gaussianReal mν 0) (B i) := fun _ ↦ by
      simp [B, gaussianReal_zero_var]
    have hbox_pos : 0 < P box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    have hsub : box ⊆ S := by
      intro z hz
      obtain ⟨hx, hy⟩ := hz
      have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have hyi : z.2 i = mν := by simpa [B] using hy i (Set.mem_univ i)
        linarith [hx.1, hyi]
      change sampleRank z.1 z.2 ≤ N
      rw [sampleRank_def, hfilt, Finset.card_empty, add_zero]
      exact hN
    exact ENNReal.toReal_pos (hbox_pos.trans_le (measure_mono hsub)).ne' hfin
  · let A : Set ℝ := Set.Ioo (mμ - 1) (mμ + 1)
    let B : Fin M → Set ℝ := fun i ↦
      if i.1 < min (N - 1) M then Set.Ioo (mμ + 1) (mμ + 2) else Set.Ioo (mμ - 2) (mμ - 1)
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
    have hB_pos : ∀ i, 0 < (gaussianReal mν vν) (B i) := fun i ↦ by
      dsimp [B]
      split_ifs
      · exact gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
      · exact gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
    have hbox_pos : 0 < P box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    have hsub : box ⊆ S := by
      intro z hz
      obtain ⟨hx, hy⟩ := hz
      dsimp [A] at hx
      have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i) =
          Finset.univ.filter fun i : Fin M ↦ i.1 < min (N - 1) M := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hyi := hy i (Set.mem_univ i)
        dsimp [B] at hyi
        split_ifs at hyi with hlt
        · exact ⟨fun _ ↦ hlt, fun _ ↦ by linarith [hx.2, hyi.1]⟩
        · refine ⟨fun hle ↦ ?_, fun hbad ↦ (hlt hbad).elim⟩
          exfalso
          linarith [hx.1, hyi.2, hle]
      change sampleRank z.1 z.2 ≤ N
      rw [sampleRank_def, hfilt, card_fin_filter_lt (min_le_right _ _)]
      omega
    exact ENNReal.toReal_pos (hbox_pos.trans_le (measure_mono hsub)).ne' hfin

/-- **Strict antitonicity of `expectedHitsAt` in `m_ν`** for `1 ≤ N ≤ M` and `v_μ + v_ν ≠ 0`. -/
theorem expectedHitsAt_gaussianReal_strictAnti_mean_neg {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M)
    (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0) :
    StrictAnti (fun mν ↦ expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal mν vν)) := by
  intro m₁ m₂ hm
  dsimp only
  set δ : ℝ := m₂ - m₁
  have hδ : 0 < δ := sub_pos.mpr hm
  have hm₂ : m₁ + δ = m₂ := by ring
  let P₁ := rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal m₁ vν)
  let P₂ := rankingProdMeasure M (gaussianReal mμ vμ) (gaussianReal m₂ vν)
  let T : ℝ × (Fin M → ℝ) → ℝ × (Fin M → ℝ) := fun z ↦ (z.1, fun i ↦ z.2 i + δ)
  have hT_meas : Measurable T :=
    measurable_fst.prodMk
      (measurable_pi_iff.mpr fun i ↦
        ((measurable_pi_apply i).comp measurable_snd).add measurable_const)
  have hmap : P₁.map T = P₂ := by
    simpa [P₁, P₂, T, hm₂] using rankingProdMeasure_map_shift M mμ m₁ δ vμ vν
  let A₁ : Set (ℝ × (Fin M → ℝ)) := {z | sampleRank z.1 z.2 ≤ N}
  let A₂ : Set (ℝ × (Fin M → ℝ)) := {z | sampleRank z.1 (fun i ↦ z.2 i + δ) ≤ N}
  have hA₁_meas : MeasurableSet A₁ := measurableSet_le measurable_sampleRank measurable_const
  have hA₂_meas : MeasurableSet A₂ :=
    measurableSet_le (measurable_sampleRank.comp hT_meas) measurable_const
  have hsub : A₂ ⊆ A₁ := fun z hz ↦
    (sampleRank_mono_y z.1 fun i ↦ le_add_of_nonneg_right hδ.le).trans hz
  have hpre : T ⁻¹' A₁ = A₂ := rfl
  have hhits₂ : expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν) = P₁.real A₂ := by
    rw [expectedHitsAt_def, measureReal_def]
    change P₂.real A₁ = (P₁ A₂).toReal
    rw [measureReal_def, ← hmap, Measure.map_apply hT_meas hA₁_meas, hpre]
  have hdiff_eq : P₁.real (A₁ \ A₂) = P₁.real A₁ - P₁.real A₂ :=
    measureReal_sdiff hsub hA₂_meas
  suffices hpos : 0 < P₁ (A₁ \ A₂) by
    have hpos_real : 0 < P₁.real (A₁ \ A₂) :=
      ENNReal.toReal_pos hpos.ne' (measure_ne_top P₁ _)
    rw [hhits₂, expectedHitsAt_def]
    change P₁.real A₂ < P₁.real A₁
    linarith
  rcases eq_or_ne vν 0 with rfl | hvν
  · have hvμ : vμ ≠ 0 := by simpa using hv
    let A : Set ℝ := Set.Ioo m₁ (m₁ + δ)
    let B : Fin M → Set ℝ := fun _ ↦ {m₁}
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (lt_add_of_pos_right m₁ hδ) (Or.inl hvμ)
    have hB_pos : ∀ i, 0 < (gaussianReal m₁ 0) (B i) := fun _ ↦ by
      simp [B, gaussianReal_zero_var]
    have hbox_pos : 0 < P₁ box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    have hbox_sub : box ⊆ A₁ \ A₂ := by
      intro z hz
      obtain ⟨hx, hy⟩ := hz
      refine ⟨?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _
          have hyi : z.2 i = m₁ := by simpa [B] using hy i (Set.mem_univ i)
          linarith [hx.1, hyi]
        change sampleRank z.1 z.2 ≤ N
        rw [sampleRank_def, hfilt, Finset.card_empty, add_zero]
        exact hN
      · have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i + δ) = Finset.univ := by
          rw [Finset.filter_eq_self]
          intro i _
          have hyi : z.2 i = m₁ := by simpa [B] using hy i (Set.mem_univ i)
          linarith [hx.2, hyi]
        change ¬ (sampleRank z.1 (fun i ↦ z.2 i + δ) ≤ N)
        rw [sampleRank_def, hfilt, Finset.card_fin]
        omega
    exact hbox_pos.trans_le (measure_mono hbox_sub)
  · let A : Set ℝ := Set.Ioo (mμ - δ / 4) (mμ + δ / 4)
    let B : Fin M → Set ℝ := fun i ↦
      if i.1 < N - 1 then Set.Ioo (mμ + δ / 4) (mμ + δ)
      else if i.1 = N - 1 then Set.Ioo (mμ - 3 * δ / 4) (mμ - δ / 4)
      else Set.Ioo (mμ - 2 * δ) (mμ - 5 * δ / 4)
    let box : Set (ℝ × (Fin M → ℝ)) := A ×ˢ Set.univ.pi B
    have hA_pos : 0 < (gaussianReal mμ vμ) A :=
      gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inr ⟨by linarith, by linarith⟩)
    have hB_pos : ∀ i, 0 < (gaussianReal m₁ vν) (B i) := fun i ↦ by
      dsimp [B]
      split_ifs
      · exact gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
      · exact gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
      · exact gaussianReal_Ioo_pos_of_mem (by linarith) (Or.inl hvν)
    have hbox_pos : 0 < P₁ box := rankingProdMeasure_box_pos M _ _ hA_pos hB_pos
    have hbox_sub : box ⊆ A₁ \ A₂ := by
      intro z hz
      obtain ⟨hx, hy⟩ := hz
      dsimp [A] at hx
      refine ⟨?_, ?_⟩
      · have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i) =
            Finset.univ.filter fun i : Fin M ↦ i.1 < N - 1 := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hyi := hy i (Set.mem_univ i)
          dsimp [B] at hyi
          split_ifs at hyi with h1 h2
          · exact ⟨fun _ ↦ h1, fun _ ↦ by linarith [hx.2, hyi.1]⟩
          · refine ⟨fun hle ↦ ?_, fun hbad ↦ (h1 hbad).elim⟩
            exfalso
            linarith [hx.1, hyi.2, hle]
          · refine ⟨fun hle ↦ ?_, fun hbad ↦ (h1 hbad).elim⟩
            exfalso
            linarith [hx.1, hyi.2, hle]
        change sampleRank z.1 z.2 ≤ N
        rw [sampleRank_def, hfilt, card_fin_filter_lt (by omega)]
        omega
      · have hfilt : (Finset.univ.filter fun i : Fin M ↦ z.1 ≤ z.2 i + δ) =
            Finset.univ.filter fun i : Fin M ↦ i.1 < N := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hyi := hy i (Set.mem_univ i)
          dsimp [B] at hyi
          split_ifs at hyi with h1 h2
          · exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith [hx.2, hyi.1]⟩
          · exact ⟨fun _ ↦ by omega, fun _ ↦ by linarith [hx.2, hyi.1]⟩
          · refine ⟨fun hle ↦ ?_, fun hbad ↦ by omega⟩
            exfalso
            linarith [hx.1, hyi.2, hle]
        change ¬ (sampleRank z.1 (fun i ↦ z.2 i + δ) ≤ N)
        rw [sampleRank_def, hfilt, card_fin_filter_lt hNM]
        omega
    exact hbox_pos.trans_le (measure_mono hbox_sub)

end ExactIdentityAndMonotonicity

/-! ### 3. Theorem 4.2 / Theorem 7.2: `KP` ↔ Population Ranking Correspondence -/

section Theorem42And72

private lemma corr_mono_mono {f g : ℝ → ℝ} {S : Set ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ S)
    (hm₂ : m₂ ∈ S) (hf : StrictMonoOn f S) (hg : StrictMono g) :
    (f m₁ < f m₂ ↔ g m₁ < g m₂) ∧ (f m₁ = f m₂ ↔ g m₁ = g m₂) := by
  have hg' := hg.strictMonoOn S
  refine ⟨(hf.lt_iff_lt hm₁ hm₂).trans (hg'.lt_iff_lt hm₁ hm₂).symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h12 : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd h (hf hm₁ hm₂ hlt).ne
      · rfl
      · exact absurd h (hf hm₂ hm₁ hgt).ne'
    rw [h12]
  · rw [hg.injective h]

private lemma corr_mono_anti {f g : ℝ → ℝ} {S : Set ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ S)
    (hm₂ : m₂ ∈ S) (hf : StrictMonoOn f S) (hg : StrictAnti g) :
    (f m₁ < f m₂ ↔ g m₂ < g m₁) ∧ (f m₁ = f m₂ ↔ g m₁ = g m₂) := by
  have hg' := hg.strictAntiOn S
  refine ⟨(hf.lt_iff_lt hm₁ hm₂).trans (hg'.lt_iff_gt hm₂ hm₁).symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h12 : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd h (hf hm₁ hm₂ hlt).ne
      · rfl
      · exact absurd h (hf hm₂ hm₁ hgt).ne'
    rw [h12]
  · rw [hg.injective h]

private lemma corr_anti_mono {f g : ℝ → ℝ} {S : Set ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ S)
    (hm₂ : m₂ ∈ S) (hf : StrictAntiOn f S) (hg : StrictMono g) :
    (f m₁ < f m₂ ↔ g m₂ < g m₁) ∧ (f m₁ = f m₂ ↔ g m₁ = g m₂) := by
  have hg' := hg.strictMonoOn S
  refine ⟨(hf.lt_iff_gt hm₁ hm₂).trans (hg'.lt_iff_lt hm₂ hm₁).symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h12 : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd h (hf hm₁ hm₂ hlt).ne'
      · rfl
      · exact absurd h (hf hm₂ hm₁ hgt).ne
    rw [h12]
  · rw [hg.injective h]

private lemma corr_anti_anti {f g : ℝ → ℝ} {S : Set ℝ} {m₁ m₂ : ℝ} (hm₁ : m₁ ∈ S)
    (hm₂ : m₂ ∈ S) (hf : StrictAntiOn f S) (hg : StrictAnti g) :
    (f m₁ < f m₂ ↔ g m₁ < g m₂) ∧ (f m₁ = f m₂ ↔ g m₁ = g m₂) := by
  have hg' := hg.strictAntiOn S
  refine ⟨(hf.lt_iff_gt hm₁ hm₂).trans (hg'.lt_iff_gt hm₁ hm₂).symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h12 : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd h (hf hm₁ hm₂ hlt).ne'
      · rfl
      · exact absurd h (hf hm₂ hm₁ hgt).ne
    rw [h12]
  · rw [hg.injective h]

/-- **Theorem 4.2 / Theorem 7.2 (upper half-line, `expectedMeanRank`)**: for `1 ≤ M`,
`v_μ + v_ν ≠ 0`, and `m_μ ≤ m₁, m₂`, `KP` has a strictly monotone increasing one-to-one
correspondence with `expectedMeanRank`. -/
theorem thm_corr_kp_meanRank_upper {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : mμ ≤ m₁) (hm₂ : mμ ≤ m₂) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_mono_mono hm₁ hm₂ (strictMonoOn_kp_mean_neg_Ici mμ vμ vν)
    (expectedMeanRank_gaussianReal_strictMono_mean_neg hM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 (upper half-line, `expectedMRR`)**: for `1 ≤ M`, `v_μ + v_ν ≠ 0`,
and `m_μ ≤ m₁, m₂`, `KP` has a strictly monotone decreasing one-to-one correspondence with
`expectedMRR`. -/
theorem thm_corr_kp_mrr_upper {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0)
    {m₁ m₂ : ℝ} (hm₁ : mμ ≤ m₁) (hm₂ : mμ ≤ m₂) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
        expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_mono_anti hm₁ hm₂ (strictMonoOn_kp_mean_neg_Ici mμ vμ vν)
    (expectedMRR_gaussianReal_strictAnti_mean_neg hM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 (upper half-line, `expectedHitsAt`)**: for `1 ≤ N ≤ M`,
`v_μ + v_ν ≠ 0`, and `m_μ ≤ m₁, m₂`, `KP` has a strictly monotone decreasing one-to-one
correspondence with `expectedHitsAt`. -/
theorem thm_corr_kp_hitsAt_upper {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : mμ ≤ m₁) (hm₂ : mμ ≤ m₂) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
        expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_mono_anti hm₁ hm₂ (strictMonoOn_kp_mean_neg_Ici mμ vμ vν)
    (expectedHitsAt_gaussianReal_strictAnti_mean_neg hN hNM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 combined (`thm_corr_kp_ranking_main` /
`thm_corr_kp_ranking_metrics_apndx`, upper half-line `m_μ ≤ m_ν`)**. -/
theorem thm_corr_kp_ranking_upper {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : mμ ≤ m₁) (hm₂ : mμ ≤ m₂) :
    ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν))) ∧
      ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
            expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν))) ∧
      ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
            expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν))) :=
  ⟨thm_corr_kp_meanRank_upper (hN.trans hNM) mμ hv hm₁ hm₂,
    thm_corr_kp_mrr_upper (hN.trans hNM) mμ hv hm₁ hm₂,
    thm_corr_kp_hitsAt_upper hN hNM mμ hv hm₁ hm₂⟩

/-- **Theorem 4.2 / Theorem 7.2 (lower half-line, `expectedMeanRank`)**: in the KGE regime
`m₁, m₂ ≤ m_μ` with `1 ≤ M` and `v_μ + v_ν ≠ 0`, increasing `KP` strictly decreases (improves)
`expectedMeanRank`. -/
theorem thm_corr_kp_meanRank_lower {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : m₁ ≤ mμ) (hm₂ : m₂ ≤ mμ) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_anti_mono hm₁ hm₂ (strictAntiOn_kp_mean_neg_Iic mμ vμ vν)
    (expectedMeanRank_gaussianReal_strictMono_mean_neg hM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 (lower half-line, `expectedMRR`)**: in the KGE regime
`m₁, m₂ ≤ m_μ` with `1 ≤ M` and `v_μ + v_ν ≠ 0`, `KP` has a strictly monotone increasing
one-to-one correspondence with `expectedMRR`. -/
theorem thm_corr_kp_mrr_lower {M : ℕ} (hM : 1 ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0} (hv : vμ + vν ≠ 0)
    {m₁ m₂ : ℝ} (hm₁ : m₁ ≤ mμ) (hm₂ : m₂ ≤ mμ) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_anti_anti hm₁ hm₂ (strictAntiOn_kp_mean_neg_Iic mμ vμ vν)
    (expectedMRR_gaussianReal_strictAnti_mean_neg hM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 (lower half-line, `expectedHitsAt`)**: in the KGE regime
`m₁, m₂ ≤ m_μ` with `1 ≤ N ≤ M` and `v_μ + v_ν ≠ 0`, `KP` has a strictly monotone increasing
one-to-one correspondence with `expectedHitsAt`. -/
theorem thm_corr_kp_hitsAt_lower {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : m₁ ≤ mμ) (hm₂ : m₂ ≤ mμ) :
    (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
      expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
        expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
      (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν)) :=
  corr_anti_anti hm₁ hm₂ (strictAntiOn_kp_mean_neg_Iic mμ vμ vν)
    (expectedHitsAt_gaussianReal_strictAnti_mean_neg hN hNM mμ hv)

/-- **Theorem 4.2 / Theorem 7.2 combined (`thm_corr_kp_ranking_main` /
`thm_corr_kp_ranking_metrics_apndx`, lower half-line `m_ν ≤ m_μ`)**. -/
theorem thm_corr_kp_ranking_lower {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) (mμ : ℝ) {vμ vν : ℝ≥0}
    (hv : vμ + vν ≠ 0) {m₁ m₂ : ℝ} (hm₁ : m₁ ≤ mμ) (hm₂ : m₂ ≤ mμ) :
    ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
          knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
        expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν) <
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedMeanRank M (gaussianReal mμ vμ) (gaussianReal m₂ vν))) ∧
      ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedMRR M (gaussianReal mμ vμ) (gaussianReal m₂ vν))) ∧
      ((knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) <
            expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν)) ∧
        (knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            knowledgePersistence (gaussianReal mμ vμ) (gaussianReal m₂ vν) ↔
          expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₁ vν) =
            expectedHitsAt M N (gaussianReal mμ vμ) (gaussianReal m₂ vν))) :=
  ⟨thm_corr_kp_meanRank_lower (hN.trans hNM) mμ hv hm₁ hm₂,
    thm_corr_kp_mrr_lower (hN.trans hNM) mμ hv hm₁ hm₂,
    thm_corr_kp_hitsAt_lower hN hNM mμ hv hm₁ hm₂⟩

end Theorem42And72

/-! ### 4. Empirical-to-Population Bridge and Acyclic 0D Death-CDF Identity -/

section EmpiricalBridge

/-- **Acyclic 0-dimensional death-CDF identity**: for any finite forest `G` with at least one
edge, the empirical CDF of the edge weights `w` at threshold `a` equals the normalized count
`( |V| - c((G_sub)_a) ) / |E(G)|` of 0-dimensional component deaths by scale `a`. -/
theorem cdf_empirical_death_eq_acyclic_sublevel_deaths {V : Type*} [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] [Nonempty G.edgeFinset]
    (hG : G.IsAcyclic) (w : Sym2 V → ℝ) (a : ℝ) :
    cdf (TauCeti.Probability.empiricalMeasureOfFintype (fun e : G.edgeFinset ↦ w e.1) :
        Measure ℝ) a =
      ((Nat.card V - Nat.card (weightedSublevelGraph G w a).ConnectedComponent : ℕ) : ℝ) /
        (G.edgeFinset.card : ℝ) := by
  let μEmp : Measure ℝ :=
    (TauCeti.Probability.empiricalMeasureOfFintype (fun e : G.edgeFinset ↦ w e.1) : Measure ℝ)
  rw [cdf_eq_real, measureReal_def,
    TauCeti.Probability.empiricalMeasureOfFintype_apply measurableSet_Iic, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Fintype.card_coe]
  have hsum_real : (∑ e : G.edgeFinset, (Set.Iic a).indicator (1 : ℝ → ℝ≥0∞) (w e.1)).toReal =
      (((G.edgeFinset.filter fun e ↦ w e ≤ a).card : ℕ) : ℝ) := by
    have h_ind : ∀ e : G.edgeFinset,
        ((Set.Iic a).indicator (1 : ℝ → ℝ≥0∞) (w e.1)).toReal =
          if w e.1 ≤ a then (1 : ℝ) else 0 := fun e ↦ by
      by_cases h : w e.1 ≤ a
      · simp [h]
      · simp [h]
    rw [ENNReal.toReal_sum (fun e _ ↦ by
      by_cases h : w e.1 ≤ a
      · simp [h]
      · simp [h])]
    simp_rw [h_ind]
    have hsum_eq : (∑ e : G.edgeFinset, if w e.1 ≤ a then (1 : ℝ) else 0) =
        ∑ e ∈ G.edgeFinset, if w e ≤ a then (1 : ℝ) else 0 := by
      rw [Finset.univ_eq_attach,
        Finset.sum_attach G.edgeFinset (fun e ↦ if w e ≤ a then (1 : ℝ) else 0)]
    rw [hsum_eq, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hedge_set : (↑(G.edgeFinset.filter fun e ↦ w e ≤ a) : Set (Sym2 V)) =
      (weightedSublevelGraph G w a).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, weightedSublevelGraph_adj]
  have hcard_eq : (G.edgeFinset.filter fun e ↦ w e ≤ a).card =
      Nat.card V - Nat.card (weightedSublevelGraph G w a).ConnectedComponent := by
    rw [← Set.ncard_coe_finset, hedge_set, acyclic_sublevel_deaths_eq_edge_count hG w a]
  rw [hsum_real, hcard_eq, inv_mul_eq_div]

/-- Exact equivalence between `Defs.meanRank` and the empirical average of `sampleRank` under
indexing bijections `eTest : Fin K ≃ test` and `eNeg : Fin M ≃ neg`. -/
theorem meanRank_eq_avg_sampleRank {E R : Type*} {K M : ℕ} (s : (E × R × E) → ℝ)
    (neg test : Finset (E × R × E)) (eTest : Fin K ≃ test) (eNeg : Fin M ≃ neg) :
    meanRank s neg test =
      (K : ℝ)⁻¹ * ∑ k : Fin K, (sampleRank (s (eTest k).1) (fun i ↦ s (eNeg i).1) : ℝ) := by
  rw [meanRank_def, div_eq_inv_mul, ← Fintype.card_coe test, ← Fintype.card_congr eTest,
    Fintype.card_fin]
  congr 1
  rw [← Finset.sum_attach test (fun τ ↦ (tripleRank s neg τ : ℝ)), ← Finset.univ_eq_attach]
  simpa [tripleRank_eq_sampleRank s neg eNeg] using
    (Equiv.sum_comp eTest (fun τ : test ↦ (tripleRank s neg τ.1 : ℝ))).symm

/-- Exact equivalence between `Defs.meanReciprocalRank` and the empirical average of
`(sampleRank)⁻¹`. -/
theorem meanReciprocalRank_eq_avg_sampleRank {E R : Type*} {K M : ℕ} (s : (E × R × E) → ℝ)
    (neg test : Finset (E × R × E)) (eTest : Fin K ≃ test) (eNeg : Fin M ≃ neg) :
    meanReciprocalRank s neg test =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ((sampleRank (s (eTest k).1) (fun i ↦ s (eNeg i).1) : ℝ))⁻¹ := by
  rw [meanReciprocalRank_def, div_eq_inv_mul, ← Fintype.card_coe test,
    ← Fintype.card_congr eTest, Fintype.card_fin]
  congr 1
  rw [← Finset.sum_attach test (fun τ ↦ ((tripleRank s neg τ : ℝ))⁻¹), ← Finset.univ_eq_attach]
  simpa [tripleRank_eq_sampleRank s neg eNeg] using
    (Equiv.sum_comp eTest (fun τ : test ↦ ((tripleRank s neg τ.1 : ℝ))⁻¹)).symm

/-- Exact equivalence between `Defs.hitsAt` and the empirical average of rank cutoff
indicators. -/
theorem hitsAt_eq_avg_sampleRank {E R : Type*} {K M : ℕ} (s : (E × R × E) → ℝ)
    (neg test : Finset (E × R × E)) (eTest : Fin K ≃ test) (eNeg : Fin M ≃ neg) (N : ℕ) :
    hitsAt s neg test N =
      (K : ℝ)⁻¹ * ∑ k : Fin K,
        (if sampleRank (s (eTest k).1) (fun i ↦ s (eNeg i).1) ≤ N then (1 : ℝ) else 0) := by
  rw [hitsAt_def, div_eq_inv_mul, ← Fintype.card_coe test, ← Fintype.card_congr eTest,
    Fintype.card_fin]
  congr 1
  have hcoe : (↑test : Set (E × R × E)) ∩ {τ | tripleRank s neg τ ≤ N} =
      ↑(test.filter fun τ ↦ tripleRank s neg τ ≤ N) := by
    ext τ
    simp
  have hcard : (test.filter fun τ ↦ tripleRank s neg τ ≤ N).card =
      (Finset.univ.filter fun k : Fin K ↦
        sampleRank (s (eTest k).1) (fun i ↦ s (eNeg i).1) ≤ N).card := by
    symm
    refine Finset.card_nbij (fun k ↦ (eTest k).1) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ ?_)
      (fun τ hτ ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact ⟨(eTest k).2, by rwa [tripleRank_eq_sampleRank s neg eNeg]⟩
    · exact eTest.injective (Subtype.ext h)
    · simp only [Finset.mem_coe, Finset.mem_filter] at hτ
      refine ⟨eTest.symm ⟨τ, hτ.1⟩, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply, ← tripleRank_eq_sampleRank s neg eNeg]
      exact hτ.2
  rw [hcoe, Set.ncard_coe_finset, hcard, Finset.card_filter, Nat.cast_sum]
  simp [Nat.cast_ite]

private lemma integral_avg_iid_eq {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {K : ℕ} (hK : 1 ≤ K) {g : α → ℝ} (hg : Integrable g Q) :
    ∫ ω : Fin K → α, (K : ℝ)⁻¹ * ∑ k : Fin K, g (ω k) ∂Measure.pi (fun _ ↦ Q) =
      ∫ x, g x ∂Q := by
  let P := Measure.pi (fun _ : Fin K ↦ Q)
  have hk_int : ∀ k : Fin K, Integrable (fun ω : Fin K → α ↦ g (ω k)) P := fun k ↦
    (measurePreserving_eval (fun _ ↦ Q) k).integrable_comp_of_integrable hg
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
  have heval : ∀ k : Fin K, ∫ ω : Fin K → α, g (ω k) ∂P = ∫ x, g x ∂Q := fun k ↦ by
    have hmp := measurePreserving_eval (fun _ ↦ Q) k
    change ∫ ω : Fin K → α, g (Function.eval k ω) ∂P = ∫ x, g x ∂Q
    rw [← hmp.map_eq,
      integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)]
  simp_rw [heval, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hK0]

/-- Unbiasedness of empirical `meanRank` over `K ≥ 1` i.i.d. test evaluations. -/
theorem integral_avg_sampleRank_eq_expectedMeanRank (K M : ℕ) (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ ω : Fin K → ℝ × (Fin M → ℝ),
        (K : ℝ)⁻¹ * ∑ k : Fin K, (sampleRank (ω k).1 (ω k).2 : ℝ)
      ∂Measure.pi (fun _ ↦ rankingProdMeasure M μ ν) = expectedMeanRank M μ ν := by
  rw [expectedMeanRank_def]
  exact integral_avg_iid_eq (rankingProdMeasure M μ ν) hK (integrable_sampleRank_coe M μ ν)

/-- Unbiasedness of empirical `MRR` over `K ≥ 1` i.i.d. test evaluations. -/
theorem integral_avg_sampleMRR_eq_expectedMRR (K M : ℕ) (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ ω : Fin K → ℝ × (Fin M → ℝ),
        (K : ℝ)⁻¹ * ∑ k : Fin K, ((sampleRank (ω k).1 (ω k).2 : ℝ))⁻¹
      ∂Measure.pi (fun _ ↦ rankingProdMeasure M μ ν) = expectedMRR M μ ν := by
  rw [expectedMRR_def]
  exact integral_avg_iid_eq (rankingProdMeasure M μ ν) hK (integrable_sampleRank_inv M μ ν)

private lemma measurable_hitsInd {M N : ℕ} :
    Measurable (fun z : ℝ × (Fin M → ℝ) ↦ if sampleRank z.1 z.2 ≤ N then (1 : ℝ) else 0) :=
  Measurable.ite (measurableSet_le measurable_sampleRank measurable_const)
    measurable_const measurable_const

private lemma integrable_hitsInd (M N : ℕ) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun z : ℝ × (Fin M → ℝ) ↦ if sampleRank z.1 z.2 ≤ N then (1 : ℝ) else 0)
      (rankingProdMeasure M μ ν) := by
  refine Integrable.of_bound measurable_hitsInd.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ ?_)
  split_ifs <;> norm_num

private lemma integral_hitsInd_eq_expectedHitsAt (M N : ℕ) (μ ν : Measure ℝ) :
    ∫ z : ℝ × (Fin M → ℝ), (if sampleRank z.1 z.2 ≤ N then (1 : ℝ) else 0)
      ∂rankingProdMeasure M μ ν = expectedHitsAt M N μ ν := by
  rw [expectedHitsAt_def]
  have hs : MeasurableSet {z : ℝ × (Fin M → ℝ) | sampleRank z.1 z.2 ≤ N} :=
    measurableSet_le measurable_sampleRank measurable_const
  have hind : (fun z : ℝ × (Fin M → ℝ) ↦ if sampleRank z.1 z.2 ≤ N then (1 : ℝ) else 0) =
      ({z : ℝ × (Fin M → ℝ) | sampleRank z.1 z.2 ≤ N}).indicator (fun _ ↦ (1 : ℝ)) := by
    ext z
    simp [Set.indicator_apply]
  rw [hind, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

/-- Unbiasedness of empirical `Hits@N` over `K ≥ 1` i.i.d. test evaluations. -/
theorem integral_avg_sampleHitsAt_eq_expectedHitsAt (K M N : ℕ) (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∫ ω : Fin K → ℝ × (Fin M → ℝ),
        (K : ℝ)⁻¹ * ∑ k : Fin K, (if sampleRank (ω k).1 (ω k).2 ≤ N then (1 : ℝ) else 0)
      ∂Measure.pi (fun _ ↦ rankingProdMeasure M μ ν) = expectedHitsAt M N μ ν := by
  rw [← integral_hitsInd_eq_expectedHitsAt M N μ ν]
  exact integral_avg_iid_eq (rankingProdMeasure M μ ν) hK (integrable_hitsInd M N μ ν)

/-- **Finite-sample Chebyshev concentration bound for `K` i.i.d. draws in `[a, b]`**:
for any measurable `g : α → ℝ` with values in `[a, b]`, the empirical average over `K ≥ 1` i.i.d.
draws satisfies `P(|avg - E[g]| ≥ ε) ≤ (b - a)² / (4 * K * ε²)`. -/
theorem chebyshev_iid_Icc {α : Type*} [MeasurableSpace α] (Q : Measure α)
    [IsProbabilityMeasure Q] {K : ℕ} (hK : 1 ≤ K) {a b : ℝ} {g : α → ℝ}
    (hg_meas : AEMeasurable g Q) (hg_bdd : ∀ x, g x ∈ Set.Icc a b) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin K ↦ Q)).real
        {ω : Fin K → α | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, g (ω k)) - ∫ x, g x ∂Q|} ≤
      (b - a) ^ 2 / (4 * (K : ℝ) * ε ^ 2) := by
  let P : Measure (Fin K → α) := Measure.pi (fun _ : Fin K ↦ Q)
  let avg : (Fin K → α) → ℝ := fun ω ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, g (ω k)
  have hg_lp : MemLp g 2 Q :=
    memLp_of_bounded (ae_of_all _ hg_bdd) hg_meas.aestronglyMeasurable 2
  have hg_int : Integrable g Q := hg_lp.integrable one_le_two
  have havg_int : ∫ ω, avg ω ∂P = ∫ x, g x ∂Q := integral_avg_iid_eq Q hK hg_int
  have havg_lp : MemLp avg 2 P := by
    have hsum : MemLp (fun ω : Fin K → α ↦ ∑ k : Fin K, g (ω k)) 2 P :=
      memLp_finsetSum Finset.univ fun k _ ↦
        hg_lp.comp_measurePreserving (measurePreserving_eval (fun _ ↦ Q) k)
    exact hsum.const_mul (K : ℝ)⁻¹
  have hvar_g : Var[g; Q] ≤ ((b - a) / 2) ^ 2 :=
    variance_le_sq_of_bounded (ae_of_all _ hg_bdd) hg_meas
  have hvar_sum : Var[∑ k : Fin K, fun ω : Fin K → α ↦ g (ω k); P] =
      ∑ _k : Fin K, Var[g; Q] :=
    variance_sum_pi (μ := fun _ : Fin K ↦ Q) (X := fun _ ↦ g) fun _ ↦ hg_lp
  have hvar_avg : Var[avg; P] = Var[g; Q] / (K : ℝ) := by
    have havg_eq : avg = fun ω ↦ (K : ℝ)⁻¹ * (∑ k : Fin K, fun ω ↦ g (ω k)) ω := by
      ext ω
      simp [avg]
    rw [havg_eq, variance_const_mul, hvar_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hK0]
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hvar_le : Var[avg; P] ≤ (b - a) ^ 2 / (4 * (K : ℝ)) := by
    rw [hvar_avg]
    calc Var[g; Q] / (K : ℝ)
        ≤ ((b - a) / 2) ^ 2 / (K : ℝ) := div_le_div_of_nonneg_right hvar_g hKpos.le
      _ = (b - a) ^ 2 / (4 * (K : ℝ)) := by ring
  have hcheb := meas_ge_le_variance_div_sq havg_lp hε
  rw [havg_int] at hcheb
  have hle_real : P.real {ω | ε ≤ |avg ω - ∫ x, g x ∂Q|} ≤ Var[avg; P] / ε ^ 2 := by
    rw [measureReal_def]
    calc (P {ω | ε ≤ |avg ω - ∫ x, g x ∂Q|}).toReal
        ≤ (ENNReal.ofReal (Var[avg; P] / ε ^ 2)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
      _ = Var[avg; P] / ε ^ 2 :=
          ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))
  calc P.real {ω | ε ≤ |avg ω - ∫ x, g x ∂Q|}
      ≤ Var[avg; P] / ε ^ 2 := hle_real
    _ ≤ ((b - a) ^ 2 / (4 * (K : ℝ))) / ε ^ 2 :=
        div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    _ = (b - a) ^ 2 / (4 * (K : ℝ) * ε ^ 2) := by ring

/-- **Chebyshev concentration for empirical `Hits@N`** (`main.tex` line 464, "with high
probability"): for `K ≥ 1` i.i.d. evaluations,
`P(|avgHitsAt - expectedHitsAt| ≥ ε) ≤ (4 * K * ε²)⁻¹`. -/
theorem chebyshev_empiricalHitsAt {K M N : ℕ} (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin K ↦ rankingProdMeasure M μ ν)).real
        {ω | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K,
            if sampleRank (ω k).1 (ω k).2 ≤ N then (1 : ℝ) else 0) -
          expectedHitsAt M N μ ν|} ≤
      (4 * (K : ℝ) * ε ^ 2)⁻¹ := by
  rw [← integral_hitsInd_eq_expectedHitsAt M N μ ν]
  have hbound := chebyshev_iid_Icc (rankingProdMeasure M μ ν) hK (a := 0) (b := 1)
    (measurable_hitsInd (M := M) (N := N)).aemeasurable
    (fun z ↦ by split_ifs <;> simp [Set.mem_Icc]) hε
  simpa [one_div] using hbound

/-- **Chebyshev concentration for empirical `MRR`**: for `K ≥ 1` i.i.d. evaluations,
`P(|avgMRR - expectedMRR| ≥ ε) ≤ (4 * K * ε²)⁻¹`. -/
theorem chebyshev_empiricalMRR {K M : ℕ} (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin K ↦ rankingProdMeasure M μ ν)).real
        {ω | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, ((sampleRank (ω k).1 (ω k).2 : ℝ))⁻¹) -
          expectedMRR M μ ν|} ≤
      (4 * (K : ℝ) * ε ^ 2)⁻¹ := by
  rw [expectedMRR_def]
  have hbound := chebyshev_iid_Icc (rankingProdMeasure M μ ν) hK (a := 0) (b := 1)
    (measurable_sampleRank_coe (M := M)).inv.aemeasurable
    (fun z ↦ show ((sampleRank z.1 z.2 : ℝ))⁻¹ ∈ Set.Icc (0 : ℝ) 1 from
      ⟨inv_nonneg.mpr (Nat.cast_nonneg _),
        inv_le_one_of_one_le₀ (by exact_mod_cast one_le_sampleRank z.1 z.2)⟩) hε
  simpa [one_div] using hbound

/-- **Chebyshev concentration for empirical `MeanRank`**: for `K ≥ 1` i.i.d. evaluations,
`P(|avgRank - expectedMeanRank| ≥ ε) ≤ M² / (4 * K * ε²)`. -/
theorem chebyshev_empiricalMeanRank {K M : ℕ} (hK : 1 ≤ K) (μ ν : Measure ℝ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi (fun _ : Fin K ↦ rankingProdMeasure M μ ν)).real
        {ω | ε ≤ |((K : ℝ)⁻¹ * ∑ k : Fin K, (sampleRank (ω k).1 (ω k).2 : ℝ)) -
          expectedMeanRank M μ ν|} ≤
      (M : ℝ) ^ 2 / (4 * (K : ℝ) * ε ^ 2) := by
  rw [expectedMeanRank_def]
  have hbound := chebyshev_iid_Icc (rankingProdMeasure M μ ν) hK (a := 1) (b := (M : ℝ) + 1)
    (measurable_sampleRank_coe (M := M)).aemeasurable
    (fun z ↦ show (sampleRank z.1 z.2 : ℝ) ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1) from
      ⟨by exact_mod_cast one_le_sampleRank z.1 z.2,
        by exact_mod_cast sampleRank_le_succ z.1 z.2⟩) hε
  simpa using hbound

end EmpiricalBridge

/-! ### 5. Equal-Variance Derivative Note, Cutoff Counterexample, and Non-Vacuity Witness -/

section NotesCounterexamplesWitness

/-- **Variance-gradient sum note** (`main.tex`, lines 918, 926–930): for arbitrary positive
variances `v₁ > 0` and `v₂ > 0`, the sum of the two variance partial derivatives of `W_2²` equals
`-((√v₁ - √v₂)² / (√v₁ * √v₂)) ≤ 0`, vanishing if and only if `v₁ = v₂`. -/
theorem kp_sq_var_deriv_sum_nonpos (mμ mν v₁ v₂ : ℝ) (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) :
    deriv (fun t ↦ (mμ - mν) ^ 2 + (√t - √v₂) ^ 2) v₁ +
        deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₁ - √t) ^ 2) v₂ =
      -((√v₁ - √v₂) ^ 2 / (√v₁ * √v₂)) ∧
      deriv (fun t ↦ (mμ - mν) ^ 2 + (√t - √v₂) ^ 2) v₁ +
        deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₁ - √t) ^ 2) v₂ ≤ 0 ∧
      (deriv (fun t ↦ (mμ - mν) ^ 2 + (√t - √v₂) ^ 2) v₁ +
        deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₁ - √t) ^ 2) v₂ = 0 ↔ v₁ = v₂) := by
  have hd₁_eq : (fun t ↦ (mμ - mν) ^ 2 + (√t - √v₂) ^ 2) =
      fun t ↦ (mμ - mν) ^ 2 + (√v₂ - √t) ^ 2 := by
    ext t
    ring
  have hd₁ : deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₂ - √t) ^ 2) v₁ = 1 - √v₂ / √v₁ :=
    (hasDerivAt_gaussianKPSq_var_neg mμ mν ⟨v₂, hv₂.le⟩ v₁ hv₁).deriv
  have hd₂ : deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₁ - √t) ^ 2) v₂ = 1 - √v₁ / √v₂ :=
    (hasDerivAt_gaussianKPSq_var_neg mμ mν ⟨v₁, hv₁.le⟩ v₂ hv₂).deriv
  have hs₁ : 0 < √v₁ := Real.sqrt_pos.mpr hv₁
  have hs₂ : 0 < √v₂ := Real.sqrt_pos.mpr hv₂
  have hsum : deriv (fun t ↦ (mμ - mν) ^ 2 + (√t - √v₂) ^ 2) v₁ +
      deriv (fun t ↦ (mμ - mν) ^ 2 + (√v₁ - √t) ^ 2) v₂ =
      -((√v₁ - √v₂) ^ 2 / (√v₁ * √v₂)) := by
    rw [hd₁_eq, hd₁, hd₂]
    field_simp [hs₁.ne', hs₂.ne']
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [hsum]
    exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) (mul_pos hs₁ hs₂).le)
  · rw [hsum, neg_eq_zero, div_eq_zero_iff]
    simp only [sq_eq_zero_iff, sub_eq_zero, (mul_pos hs₁ hs₂).ne', or_false,
      Real.sqrt_inj hv₁.le hv₂.le]

/-- **Equal-variance derivative cancellation note** (`main.tex`, lines 918, 926–930):
at equal positive variances `v > 0`, the variance-derivative sum
`(1 - √v / √v) + (1 - √v / √v)` vanishes identically. -/
theorem equal_var_kp_sq_deriv_sum_eq_zero (mμ mν v : ℝ) (hv : 0 < v) :
    deriv (fun t ↦ (mμ - mν) ^ 2 + (√t - √v) ^ 2) v +
        deriv (fun t ↦ (mμ - mν) ^ 2 + (√v - √t) ^ 2) v = 0 ∧
      (1 - √v / √v) + (1 - √v / √v) = 0 := by
  have hsqrt : √v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  refine ⟨(kp_sq_var_deriv_sum_nonpos mμ mν v v hv hv).2.2.mpr rfl, ?_⟩
  field_simp [hsqrt]
  ring

/-- **Cutoff boundary counterexample** (`README.md#formalization-notes`): strict correspondence with
`expectedHitsAt`
requires `1 ≤ N ≤ M`; at `N = 0` (`Hits@0 = 0`) and `N = M + 1` (`Hits@(M+1) = 1`),
distributions with strictly separated `KP` (`1 < 3`) collapse to identical `expectedHitsAt`
values. -/
theorem counterexample_hitsAt_cutoff_boundary :
    let μ := gaussianReal 2 1
    let ν₁ := gaussianReal 1 1
    let ν₂ := gaussianReal (-1) 1
    knowledgePersistence μ ν₁ < knowledgePersistence μ ν₂ ∧
      expectedHitsAt 5 0 μ ν₁ = expectedHitsAt 5 0 μ ν₂ ∧
      expectedHitsAt 5 6 μ ν₁ = expectedHitsAt 5 6 μ ν₂ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact strictAntiOn_kp_mean_neg_Iic 2 1 1 (by norm_num : (-1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) < 1)
  · simp
  · rw [expectedHitsAt_of_gt 5 6 (by omega), expectedHitsAt_of_gt 5 6 (by omega)]

/-- **Joint intended-domain non-vacuity witness** (`M = 10`, `N = 3`, `m_μ = 2`, `m₁ = 1`,
`m₂ = -1`, `v_μ = 1`, `v_ν = 1`): all hypotheses of `thm_corr_kp_ranking_lower` hold jointly,
with strict `KP` separation and strict ranking separations for `expectedMeanRank`,
`expectedMRR`, and `expectedHitsAt`, while `expectedHitsAt` and `expectedMRR` lie strictly in
`(0, 1]`. -/
theorem rankingCorrespondence_nonvacuity_witness :
    let μ := gaussianReal 2 1
    let ν₁ := gaussianReal 1 1
    let ν₂ := gaussianReal (-1) 1
    knowledgePersistence μ ν₁ < knowledgePersistence μ ν₂ ∧
      expectedMeanRank 10 μ ν₂ < expectedMeanRank 10 μ ν₁ ∧
      expectedMRR 10 μ ν₁ < expectedMRR 10 μ ν₂ ∧
      expectedHitsAt 10 3 μ ν₁ < expectedHitsAt 10 3 μ ν₂ ∧
      (0 < expectedHitsAt 10 3 μ ν₁ ∧ expectedHitsAt 10 3 μ ν₁ ≤ 1) ∧
      (0 < expectedMRR 10 μ ν₁ ∧ expectedMRR 10 μ ν₁ ≤ 1) := by
  dsimp only
  have hkp : knowledgePersistence (gaussianReal 2 1) (gaussianReal 1 1) <
      knowledgePersistence (gaussianReal 2 1) (gaussianReal (-1) 1) :=
    strictAntiOn_kp_mean_neg_Iic 2 1 1 (by norm_num : (-1 : ℝ) ≤ 2)
      (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1 : ℝ) < 1)
  have hcorr := thm_corr_kp_ranking_lower (M := 10) (N := 3) (by omega) (by omega)
    (mμ := 2) (vμ := 1) (vν := 1) (by norm_num) (m₁ := 1) (m₂ := -1)
    (by norm_num) (by norm_num)
  have hmr : expectedMeanRank 10 (gaussianReal 2 1) (gaussianReal (-1) 1) <
      expectedMeanRank 10 (gaussianReal 2 1) (gaussianReal 1 1) :=
    hcorr.1.1.mp hkp
  have hmrr : expectedMRR 10 (gaussianReal 2 1) (gaussianReal 1 1) <
      expectedMRR 10 (gaussianReal 2 1) (gaussianReal (-1) 1) :=
    hcorr.2.1.1.mp hkp
  have hhits : expectedHitsAt 10 3 (gaussianReal 2 1) (gaussianReal 1 1) <
      expectedHitsAt 10 3 (gaussianReal 2 1) (gaussianReal (-1) 1) :=
    hcorr.2.2.1.mp hkp
  have hhits_pos : 0 < expectedHitsAt 10 3 (gaussianReal 2 1) (gaussianReal 1 1) :=
    expectedHitsAt_gaussianReal_pos 10 3 (by omega) 2 1 (by norm_num)
  have hhits_le : expectedHitsAt 10 3 (gaussianReal 2 1) (gaussianReal 1 1) ≤ 1 :=
    (expectedHitsAt_mem_Icc 10 3 _ _).2
  have hmrr_mem := expectedMRR_mem_Ioc 10 (gaussianReal 2 1) (gaussianReal 1 1)
  exact ⟨hkp, hmr, hmrr, hhits, ⟨hhits_pos, hhits_le⟩, hmrr_mem.1, hmrr_mem.2⟩

end NotesCounterexamplesWitness

end Papers.arxiv_2301_12929
