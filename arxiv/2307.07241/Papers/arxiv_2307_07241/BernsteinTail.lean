module

/- Source paper attribution (adapted work): Adapted from "A universal right tail upper bound for
supercritical Galton-Watson processes with bounded offspring" by John Fernley and Emmanuel Jacob,
arXiv:2307.07241 (v2), https://arxiv.org/abs/2307.07241, Copyright © 2023 John Fernley and
Emmanuel Jacob, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode). Provided "as is" without warranties (see
Section 5 of CC BY 4.0). Modifications: adapted into an AI-generated Lean 4 formalization; no
endorsement by the original authors is implied. -/

public import «Papers».arxiv_2307_07241.ExploreTree

import PaperLib.Probability.Concentration.Bennett

/-!
# Conditional Bernstein Upper Tail Bound Given Few Internal Nodes

This module formalizes Lemma 2.2 of Fernley–Jacob (`arXiv:2307.07241v2`):
with `a = 8 * m / (m - 1)` and `1 ≤ r`, conditionally on the exploration tree having strictly
fewer than `r` internal nodes (`|i_T| < r`), the probability that `W_n ≥ 5 a d r` (and in
particular `W_n > 5 a d r`) is bounded by `exp (-(2 / 3) * r)`.

The proof decomposes `{|i_T| < r}` over the countable family of trees `T : ExploreTree` with
`T.numInternal < r`:
- When `|i_T| = 0` (`T = ExploreTree.leaf [] 0`), the root never triggers, so `W_n ≤ a d < 5 a d r`
  deterministically (bypassing `main.tex` lines 441–447, where the leaf-weight, variance, and mean
  bounds require `1 ≤ |i_T|`; see `README.md#formalization-notes`).
- When `1 ≤ |i_T| < r`, `iIndepFun.cond` and `cond_iInter` yield conditional mutual independence
  of the leaf subtrees and match each conditional marginal to `(gwTreeMeasure μ)[| B_{k_j}]`;
  bounded-offspring FKG (`gwTreeMeasure_integral_mul_le_of_bounded`) bounds conditional means by
  `m^{-k_j}` and conditional second moments by `m^{-k_j} (1 + d / (m - 1))`; and Bennett's
  inequality (`iIndepFun.measureReal_sum_ge_le_exp_bennettRate` and
  `exp_neg_bennettRate_le_exp_neg_bernstein`) gives `exp (-12 r / 17) ≤ exp (-2 r / 3)`.

## Main declarations

- `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le`:
  joint intersection bound `ℙ(W_n ≥ 5 a d r ∧ |i_T| < r) ≤ exp (-(2/3) * r) * ℙ(|i_T| < r)`.
- `Papers.arxiv_2307_07241.cond_gwTreeMeasure_martingale_ge_five_mul_le` (Lemma 2.2):
  conditional probability bound `ℙ[W_n ≥ 5 a d r | |i_T| < r] ≤ ENNReal.ofReal (exp (-(2/3) * r))`.

## Source correspondence

- `main.tex` (`arXiv:2307.07241v2`), Section 2:
  - Lemma 2.2: `Papers.arxiv_2307_07241.cond_gwTreeMeasure_martingale_ge_five_mul_le`,
    `Papers.arxiv_2307_07241.gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2307_07241

open ProbabilityTheory

/-! ### 1. Bounded-offspring FKG conditional moment bounds on non-triggering subtrees -/

section ConditionalMoments

private lemma ae_le_of_Ioi_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) :
    ∀ᵐ ω ∂gwTreeMeasure μ, ∀ u : List ℕ, ω u ≤ d := by
  rw [ae_all_iff]
  intro u
  rw [ae_iff, show {ω : List ℕ → ℕ | ¬ ω u ≤ d} = (fun ω ↦ ω u) ⁻¹' Ioi d from by
    ext ω; simp [mem_Ioi]]
  rw [← Measure.map_apply (measurable_pi_apply u) measurableSet_Ioi, gwTreeMeasure_map_eval, hμd]

private lemma ulamHarrisGenSize_le_pow_of_le {ω : List ℕ → ℕ} {d : ℕ} (hω : ∀ u, ω u ≤ d) :
    ∀ l : ℕ, ulamHarrisGenSize ω l ≤ d ^ l := by
  intro l
  induction l with
  | zero => simp
  | succ l ih =>
    rw [ulamHarrisGenSize_succ_eq_sum]
    calc ∑ u ∈ ulamHarrisGenFinset ω l, ω u
        ≤ ∑ _ ∈ ulamHarrisGenFinset ω l, d := Finset.sum_le_sum fun u _ ↦ hω u
      _ = ulamHarrisGenSize ω l * d := by simp [ulamHarrisGenSize_apply]
      _ ≤ d ^ l * d := Nat.mul_le_mul_right d ih
      _ = d ^ (l + 1) := (pow_succ d l).symm

private lemma gwMartingale_mono (μ : Measure ℕ) (l : ℕ) :
    Monotone (gwMartingale μ l) := by
  intro ω₁ ω₂ hle
  rw [gwMartingale_def, gwMartingale_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (ulamHarrisGenSize_mono hle l))
    (pow_nonneg (offspringMean_nonneg μ) l)

private lemma gwMartingale_sq_mono (μ : Measure ℕ) (l : ℕ) :
    Monotone (fun ω ↦ (gwMartingale μ l ω) ^ 2) := by
  intro ω₁ ω₂ hle
  exact pow_le_pow_left₀ (gwMartingale_nonneg μ l ω₁) (gwMartingale_mono μ l hle) 2

private lemma integrable_sq_gwMartingale_of_Ioi_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (l : ℕ) :
    Integrable (fun ω ↦ (gwMartingale μ l ω) ^ 2) (gwTreeMeasure μ) := by
  set m := offspringMean μ
  have hm_pos : 0 < m := by linarith
  refine Integrable.of_bound ((measurable_gwMartingale μ l).pow_const 2).aestronglyMeasurable
    (((d : ℝ) ^ l / m ^ l) ^ 2) ?_
  filter_upwards [ae_le_of_Ioi_eq_zero μ hμd] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (gwMartingale_nonneg μ l ω) ?_ 2
  rw [gwMartingale_def]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast ulamHarrisGenSize_le_pow_of_le hω l) (pow_nonneg hm_pos.le l)

private lemma setIntegral_nonTrigger_mono_bounded_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (a : ℝ) (k : ℕ) {f : (List ℕ → ℕ) → ℝ}
    (hmf : Measurable f) (hf_nn : ∀ ω, 0 ≤ f ω) (hf_mono : Monotone f)
    (hf_int : Integrable f (gwTreeMeasure μ))
    (hf_bdd : ∃ C, ∀ ω : List ℕ → ℕ, (∀ u, ω u ≤ d) → |f ω| ≤ C)
    (hf_fin : ∃ S : Finset (List ℕ), ∀ ω₁ ω₂ : List ℕ → ℕ,
      (∀ u ∈ S, ω₁ u = ω₂ u) → (∀ u, ω₁ u ≤ d) → (∀ u, ω₂ u ≤ d) → f ω₁ = f ω₂) :
    ∫ ω in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'}, f ω ∂gwTreeMeasure μ ≤
      (∫ ω, f ω ∂gwTreeMeasure μ) *
        (gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'} := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set B := {ω' : List ℕ → ℕ | ¬ gwTriggers a d m k ω'}
  let Bfin : ℕ → Set (List ℕ → ℕ) := fun G ↦
    ⋂ g ∈ Finset.range G, {ω' : List ℕ → ℕ |
      (ulamHarrisGenSize ω' (g + 1) : ℝ) ≤ a * (d : ℝ) * m ^ (k + g + 1)}
  have hB_meas : MeasurableSet B := (measurableSet_gwTriggers a d m k).compl
  have hBfin_meas : ∀ G, MeasurableSet (Bfin G) := fun G ↦
    MeasurableSet.iInter fun g ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_le (measurable_from_top.comp (measurable_ulamHarrisGenSize (g + 1)))
        measurable_const
  have hBfin_eq : (⋂ G : ℕ, Bfin G) = B := by
    ext ω
    simp only [Bfin, B, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq, gwTriggers_def,
      gwTriggersAt_def, not_exists, not_lt]
    exact ⟨fun h g ↦ h (g + 1) g (Nat.lt_succ_self g), fun h G g _ ↦ h g⟩
  have hBfin_anti : Antitone Bfin := fun G₁ G₂ hG ω hω ↦ by
    simp only [Bfin, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at hω ⊢
    exact fun g hg ↦ hω g (lt_of_lt_of_le hg hG)
  have h_step : ∀ G, ∫ ω in Bfin G, f ω ∂P ≤ (∫ ω, f ω ∂P) * P.real (Bfin G) := by
    intro G
    rw [← integral_indicator (hBfin_meas G)]
    have hmul_eq : (Bfin G).indicator f =
        fun ω ↦ f ω * (Bfin G).indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω; by_cases hω : ω ∈ Bfin G <;> simp [hω]
    rw [hmul_eq]
    have hg_anti : Antitone fun ω ↦ (Bfin G).indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω₁ ω₂ hle
      by_cases h2 : ω₂ ∈ Bfin G
      · have h1 : ω₁ ∈ Bfin G := by
          simp only [Bfin, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq] at h2 ⊢
          intro g hg
          exact (Nat.cast_le.mpr (ulamHarrisGenSize_mono hle (g + 1))).trans (h2 g hg)
        simp [h1, h2]
      · by_cases h1 : ω₁ ∈ Bfin G <;> simp [h1, h2]
    have hg_fin : ∃ S : Finset (List ℕ), ∀ ω₁ ω₂ : List ℕ → ℕ,
        (∀ u ∈ S, ω₁ u = ω₂ u) → (∀ u, ω₁ u ≤ d) → (∀ u, ω₂ u ≤ d) →
        (Bfin G).indicator (fun _ ↦ (1 : ℝ)) ω₁ =
          (Bfin G).indicator (fun _ ↦ (1 : ℝ)) ω₂ := by
      refine ⟨boundedWordsLT d (G + 1), fun ω₁ ω₂ h12 _ h2 ↦ ?_⟩
      have hiff : ω₁ ∈ Bfin G ↔ ω₂ ∈ Bfin G := by
        simp only [Bfin, Set.mem_iInter, Finset.mem_range, Set.mem_ofPred_eq]
        refine forall₂_congr fun g hg ↦ ?_
        have hsub : ∀ u ∈ boundedWordsLT d (g + 1), ω₁ u = ω₂ u := by
          intro u hu
          refine h12 u ?_
          simp only [boundedWordsLT, Finset.mem_biUnion, Finset.mem_range] at hu ⊢
          rcases hu with ⟨r, hr, hur⟩
          exact ⟨r, by omega, hur⟩
        rw [ulamHarrisGenSize_congr_boundedWordsLT h2 hsub]
      by_cases hω₁ : ω₁ ∈ Bfin G
      · simp [hω₁, hiff.mp hω₁]
      · simp [hω₁, mt hiff.mpr hω₁]
    have hfkg := gwTreeMeasure_integral_mul_le_of_bounded μ hμd hmf
      ((measurable_const).indicator (hBfin_meas G)) hf_mono hg_anti hf_bdd
      ⟨1, fun ω _ ↦ by by_cases hω : ω ∈ Bfin G <;> simp [hω]⟩ hf_fin hg_fin
    simpa [integral_indicator_const (1 : ℝ) (hBfin_meas G)] using hfkg
  have ht_int : Tendsto (fun G ↦ ∫ ω, (Bfin G).indicator f ω ∂P) atTop
      (𝓝 (∫ ω, B.indicator f ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun G ↦ (hmf.indicator (hBfin_meas G)).aestronglyMeasurable)
      hf_int (fun G ↦ Eventually.of_forall fun ω ↦ ?_) (Eventually.of_forall fun ω ↦ ?_)
    · by_cases hω : ω ∈ Bfin G
      · rw [Set.indicator_of_mem hω, Real.norm_of_nonneg (hf_nn ω)]
      · rw [Set.indicator_of_notMem hω, norm_zero]
        exact hf_nn ω
    · by_cases hω : ω ∈ B
      · have hall : ∀ G, ω ∈ Bfin G := fun G ↦ (hBfin_eq ▸ hω) |> (Set.mem_iInter.mp · G)
        exact tendsto_const_nhds.congr fun G ↦ by
          rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hall G)]
      · have hex : ∃ G₀, ω ∉ Bfin G₀ := by
          by_contra hall
          push Not at hall
          exact hω (hBfin_eq ▸ Set.mem_iInter.mpr hall)
        rcases hex with ⟨G₀, hG₀⟩
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨G₀, fun G hG ↦ ?_⟩)
        have hnot : ω ∉ Bfin G := fun hmem ↦ hG₀ (hBfin_anti hG hmem)
        rw [Set.indicator_of_notMem hω]
        exact (Set.indicator_of_notMem hnot (f := f)).symm
  have ht_meas : Tendsto (fun G ↦ (∫ ω, f ω ∂P) * P.real (Bfin G)) atTop
      (𝓝 ((∫ ω, f ω ∂P) * P.real B)) := by
    have ht := tendsto_measure_iInter_atTop (fun G ↦ (hBfin_meas G).nullMeasurableSet)
      hBfin_anti ⟨0, measure_ne_top P _⟩
    rw [hBfin_eq] at ht
    exact tendsto_const_nhds.mul
      ((ENNReal.continuousAt_toReal (measure_ne_top P _)).tendsto.comp ht)
  simp_rw [← integral_indicator (hBfin_meas _)] at h_step
  rw [← integral_indicator hB_meas]
  exact le_of_tendsto_of_tendsto ht_int ht_meas (Eventually.of_forall h_step)

private lemma setIntegral_nonTrigger_gwMartingale_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (a : ℝ) (k l : ℕ) :
    ∫ ω in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
        gwMartingale μ l ω ∂gwTreeMeasure μ ≤
      (gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'} := by
  have : HasFiniteOffspringMean μ := ⟨inferInstance, by
    have hae : ∀ᵐ x : ℕ ∂μ, (x : ℝ) ≤ (d : ℝ) := by
      rw [ae_iff]; rwa [show {x : ℕ | ¬ (x : ℝ) ≤ (d : ℝ)} = Ioi d from by ext x; simp]
    exact (integrable_const (d : ℝ)).mono' (by fun_prop) (by
      filter_upwards [hae] with x hx; rwa [Real.norm_of_nonneg (Nat.cast_nonneg x)])⟩
  have h1 := setIntegral_nonTrigger_mono_bounded_le μ hμd a k (f := gwMartingale μ l)
    (measurable_gwMartingale μ l) (gwMartingale_nonneg μ l) (gwMartingale_mono μ l)
    (integrable_gwMartingale μ l)
    ⟨(d : ℝ) ^ l / (offspringMean μ) ^ l, fun ω hω ↦ by
      rw [abs_of_nonneg (gwMartingale_nonneg μ l ω), gwMartingale_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ulamHarrisGenSize_le_pow_of_le hω l)
        (pow_nonneg (by linarith) l)⟩
    ⟨boundedWordsLT d l, fun ω₁ ω₂ h12 _ h2 ↦ by
      rw [gwMartingale_def, gwMartingale_def, ulamHarrisGenSize_congr_boundedWordsLT h2 h12]⟩
  rwa [integral_gwMartingale μ (by linarith) l, one_mul] at h1

private lemma setIntegral_nonTrigger_gwMartingale_sq_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (a : ℝ) (k l : ℕ) :
    ∫ ω in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
        (gwMartingale μ l ω) ^ 2 ∂gwTreeMeasure μ ≤
      (1 + (d : ℝ) / (offspringMean μ - 1)) *
        (gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'} := by
  have h1 := setIntegral_nonTrigger_mono_bounded_le μ hμd a k
    (f := fun ω ↦ (gwMartingale μ l ω) ^ 2)
    ((measurable_gwMartingale μ l).pow_const 2) (fun _ ↦ sq_nonneg _) (gwMartingale_sq_mono μ l)
    (integrable_sq_gwMartingale_of_Ioi_eq_zero μ hμd hm l)
    ⟨((d : ℝ) ^ l / (offspringMean μ) ^ l) ^ 2, fun ω hω ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]
      refine pow_le_pow_left₀ (gwMartingale_nonneg μ l ω) ?_ 2
      rw [gwMartingale_def]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ulamHarrisGenSize_le_pow_of_le hω l)
        (pow_nonneg (by linarith) l)⟩
    ⟨boundedWordsLT d l, fun ω₁ ω₂ h12 _ h2 ↦ by
      rw [gwMartingale_def, gwMartingale_def, ulamHarrisGenSize_congr_boundedWordsLT h2 h12]⟩
  exact h1.trans (mul_le_mul_of_nonneg_right
    (integral_sq_gwMartingale_le_of_Ioi_eq_zero μ hμd hm l) measureReal_nonneg)

end ConditionalMoments

/-! ### 2. Fixed-tree conditional Bennett bound and Lemma 2.2 -/

section BernsteinProof

private lemma two_le_of_Ioi_eq_zero' (μ : Measure ℕ) [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) : 2 ≤ d := by
  by_contra hlt
  push Not at hlt
  have hle1 : d ≤ 1 := by omega
  have hae : ∀ᵐ k : ℕ ∂μ, (k : ℝ) ≤ 1 := by
    have hae_d : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
      rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
    filter_upwards [hae_d] with k hk
    exact_mod_cast hk.trans hle1
  have hmean_le : offspringMean μ ≤ 1 := by
    rw [offspringMean_def]
    calc ∫ k : ℕ, (k : ℝ) ∂μ ≤ ∫ _ : ℕ, (1 : ℝ) ∂μ :=
          integral_mono_ae ((integrable_const (d : ℝ)).mono' (by fun_prop) (by
            have hae_d : ∀ᵐ k : ℕ ∂μ, k ≤ d := by
              rw [ae_iff]; rwa [show {k : ℕ | ¬ k ≤ d} = Ioi d from by ext k; simp [mem_Ioi]]
            filter_upwards [hae_d] with k hk
            rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]; exact Nat.cast_le.mpr hk))
            (integrable_const 1) hae
      _ = 1 := by simp
  linarith

private lemma cond_integral_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {s : Set Ω} (_hs : MeasurableSet s) (_hs_ne : P s ≠ 0) (f : Ω → ℝ) :
    ∫ ω, f ω ∂P[|s] = (P.real s)⁻¹ * ∫ ω in s, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]

private lemma inv_pow_mul_cond_integral_gwMartingale_le (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    (P : Measure (List ℕ → ℕ)) (m a : ℝ) (B : ℕ → Set (List ℕ → ℕ))
    (hP : P = gwTreeMeasure μ) (hm_eq : m = offspringMean μ)
    (hB : B = fun k ↦ {ω' | ¬ gwTriggers a d m k ω'}) (k l : ℕ) (hB_ne : P (B k) ≠ 0) :
    m ^ (-(k : ℤ)) * ∫ ω', gwMartingale μ l ω' ∂P[| B k] ≤ m ^ (-(k : ℤ)) := by
  subst hP; subst hm_eq; subst hB
  have hm0 : 0 ≤ offspringMean μ := by linarith
  have hB_meas : MeasurableSet {ω' : List ℕ → ℕ | ¬ gwTriggers a d (offspringMean μ) k ω'} :=
    (measurableSet_gwTriggers a d (offspringMean μ) k).compl
  have hB_pos : 0 < (gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hB_ne, measure_lt_top (gwTreeMeasure μ) _⟩
  rw [cond_integral_eq (gwTreeMeasure μ) hB_meas hB_ne]
  have hint_le := setIntegral_nonTrigger_gwMartingale_le μ hμd hm a k l
  have hdiv_le : ((gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'})⁻¹ *
      ∫ ω' in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
        gwMartingale μ l ω' ∂gwTreeMeasure μ ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hB_pos]
    exact hint_le
  exact mul_le_of_le_one_right (zpow_nonneg hm0 _) hdiv_le

private lemma inv_pow_mul_cond_integral_gwMartingale_sq_le (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    (P : Measure (List ℕ → ℕ)) (m a : ℝ) (B : ℕ → Set (List ℕ → ℕ))
    (hP : P = gwTreeMeasure μ) (hm_eq : m = offspringMean μ)
    (hB : B = fun k ↦ {ω' | ¬ gwTriggers a d m k ω'}) (k l : ℕ) (hB_ne : P (B k) ≠ 0) :
    ∫ ω', (m ^ (-(k : ℤ)) * gwMartingale μ l ω') ^ 2 ∂P[| B k] ≤
      m ^ (-(k : ℤ)) * (1 + (d : ℝ) / (m - 1)) := by
  subst hP; subst hm_eq; subst hB
  have hm_pos : 0 < offspringMean μ := by linarith
  have hm0 : 0 ≤ offspringMean μ := hm_pos.le
  have hB_meas : MeasurableSet {ω' : List ℕ → ℕ | ¬ gwTriggers a d (offspringMean μ) k ω'} :=
    (measurableSet_gwTriggers a d (offspringMean μ) k).compl
  have hB_pos : 0 < (gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'} := by
    rw [Measure.real, ENNReal.toReal_pos_iff]
    exact ⟨pos_iff_ne_zero.mpr hB_ne, measure_lt_top (gwTreeMeasure μ) _⟩
  rw [cond_integral_eq (gwTreeMeasure μ) hB_meas hB_ne]
  have hf_eq : (fun ω' ↦ ((offspringMean μ) ^ (-(k : ℤ)) * gwMartingale μ l ω') ^ 2) =
      fun ω' ↦ ((offspringMean μ) ^ (-(k : ℤ))) ^ 2 * (gwMartingale μ l ω') ^ 2 := by
    ext ω'; ring
  rw [hf_eq, integral_const_mul]
  have hfk := setIntegral_nonTrigger_gwMartingale_sq_le μ hμd hm a k l
  have h1 : ((gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'})⁻¹ *
      ∫ ω' in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
        (gwMartingale μ l ω') ^ 2 ∂gwTreeMeasure μ ≤ 1 + (d : ℝ) / (offspringMean μ - 1) := by
    rw [← div_eq_inv_mul, div_le_iff₀ hB_pos]
    exact hfk
  have hpow_le : ((offspringMean μ) ^ (-(k : ℤ))) ^ 2 ≤ (offspringMean μ) ^ (-(k : ℤ)) := by
    rw [sq]
    refine mul_le_of_le_one_right (zpow_nonneg hm0 _) ?_
    rw [zpow_neg, zpow_natCast, inv_le_one₀ (pow_pos hm_pos _)]
    exact one_le_pow₀ hm.le
  calc ((gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'})⁻¹ *
        (((offspringMean μ) ^ (-(k : ℤ))) ^ 2 *
          ∫ ω' in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
            (gwMartingale μ l ω') ^ 2 ∂gwTreeMeasure μ)
      = ((offspringMean μ) ^ (-(k : ℤ))) ^ 2 *
          (((gwTreeMeasure μ).real {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'})⁻¹ *
            ∫ ω' in {ω' | ¬ gwTriggers a d (offspringMean μ) k ω'},
              (gwMartingale μ l ω') ^ 2 ∂gwTreeMeasure μ) := by ring
    _ ≤ ((offspringMean μ) ^ (-(k : ℤ))) ^ 2 * (1 + (d : ℝ) / (offspringMean μ - 1)) :=
        mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _ ≤ (offspringMean μ) ^ (-(k : ℤ)) * (1 + (d : ℝ) / (offspringMean μ - 1)) :=
        mul_le_mul_of_nonneg_right hpow_le (by have := sub_pos.mpr hm; positivity)

private lemma integral_sub_sq_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω)
    [IsProbabilityMeasure Q] {f : Ω → ℝ} (hf2 : MemLp f 2 Q) (c : ℝ) :
    ∫ ω, (f ω - c) ^ 2 ∂Q ≤ ∫ ω, (f ω) ^ 2 ∂Q + (c ^ 2 - 2 * c * ∫ ω, f ω ∂Q) := by
  have hf1 : Integrable f Q := hf2.integrable one_le_two
  have hsub : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) Q :=
    hf2.integrable_sq.sub (hf1.const_mul _)
  rw [show (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω) ^ 2 - 2 * c * f ω + c ^ 2 from
      funext fun ω ↦ by ring,
    integral_add hsub (integrable_const _), integral_sub hf2.integrable_sq (hf1.const_mul _),
    integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

private lemma inv_pow_mul_gwMartingale_le_of_not_gwTriggers (μ : Measure ℕ)
    {a : ℝ} {d : ℕ} {m : ℝ} (hm : 1 < m) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (hm_eq : offspringMean μ = m) {k n : ℕ} (_hkn : k ≤ n) {ω' : List ℕ → ℕ}
    (hnt : ¬ gwTriggers a d m k ω') :
    m ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω' ≤ a * (d : ℝ) := by
  have hm_pos : 0 < m := by linarith
  cases hn : n - k with
  | zero =>
    rw [gwMartingale_zero, mul_one, zpow_neg, zpow_natCast]
    have hinv : (m ^ k)⁻¹ ≤ 1 := (inv_le_one₀ (pow_pos hm_pos k)).mpr (one_le_pow₀ hm.le)
    have hd_real : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    exact hinv.trans (by nlinarith)
  | succ g =>
    have hnt_g : ¬ gwTriggersAt a d m k g ω' := fun hg ↦ hnt ⟨g, hg⟩
    rw [gwTriggersAt_def, not_lt] at hnt_g
    rw [gwMartingale_def, hm_eq, zpow_neg, zpow_natCast, ← div_eq_inv_mul, div_div, ← pow_add,
      show g + 1 + k = k + g + 1 by omega, div_le_iff₀ (pow_pos hm_pos _)]
    exact hnt_g

private lemma fixed_tree_cond_indep_and_law (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {a : ℝ} (d : ℕ) {m : ℝ} (ha0 : 0 ≤ a) (hm0 : 0 ≤ m) (r : ℕ) (ω₀ : List ℕ → ℕ)
    (T : ExploreTree) (hT_eq : T = gwExploreDepth a d m r [] 0 ω₀) (hT_depth : T.depth < r)
    (hS_ne : gwTreeMeasure μ {ω | gwExploreDepth a d m r [] 0 ω = T} ≠ 0)
    (leafObs : Fin T.leaves.length → (List ℕ → ℕ) → ℝ)
    (hleafObs_meas : ∀ i, Measurable (leafObs i)) :
    iIndepFun (fun (x : Option (Fin T.leaves.length)) (ω : List ℕ → ℕ) ↦
      match x with
      | none => (0 : ℝ)
      | some i => leafObs i (ulamHarrisShift T.leaves[i.1].1 ω))
      (gwTreeMeasure μ)[| {ω | gwExploreDepth a d m r [] 0 ω = T}] ∧
    (∀ i : Fin T.leaves.length,
      (gwTreeMeasure μ) {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'} ≠ 0) ∧
    (∀ i : Fin T.leaves.length,
      ((gwTreeMeasure μ)[| {ω | gwExploreDepth a d m r [] 0 ω = T}]).map
          (fun ω ↦ leafObs i (ulamHarrisShift T.leaves[i.1].1 ω)) =
        ((gwTreeMeasure μ)[| {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'}]).map (leafObs i)) := by
  set P := gwTreeMeasure μ
  set S_T := {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T}
  have hnodup_leaves := leaves_nodup_fst_of_gwExploreDepth (d := d) ha0 hm0 r [] 0 ω₀
  have hpf_leaves := leaves_prefixFree_of_gwExploreDepth (d := d) ha0 hm0 r [] 0 ω₀
  have hdisj_exp := leaves_disjoint_exploredPairs_of_gwExploreDepth (d := d) ha0 hm0 r [] 0 ω₀
  rw [← hT_eq] at hnodup_leaves hpf_leaves hdisj_exp
  let κ := Option (Fin T.leaves.length)
  let ExpDom := {u : List ℕ // u ∈ T.exploredPairs.map Prod.fst}
  let dom : κ → Type := fun x ↦ match x with
    | none => ExpDom
    | some _ => List ℕ
  let φ : ∀ x : κ, dom x → List ℕ := fun x ↦ match x with
    | none => Subtype.val
    | some i => fun w ↦ T.leaves[i.1].1 ++ w
  have hφ_inj : ∀ x : κ, Function.Injective (φ x) := fun x ↦ match x with
    | none => Subtype.val_injective
    | some i => fun _ _ h ↦ List.append_cancel_left h
  have hφ_disj : Pairwise fun x₁ x₂ : κ ↦
      Disjoint (Set.range (φ x₁)) (Set.range (φ x₂)) := by
    intro x₁ x₂ hne
    rw [Set.disjoint_left]
    rintro z ⟨a₁, rfl⟩ ⟨a₂, ha₂⟩
    cases x₁ with
    | none =>
      cases x₂ with
      | none => exact hne rfl
      | some j =>
        rcases List.mem_map.mp a₁.2 with ⟨p, hp, hp_eq⟩
        exact hdisj_exp T.leaves[j.1] (List.getElem_mem j.2) p hp a₂ (ha₂.trans hp_eq.symm)
    | some i =>
      cases x₂ with
      | none =>
        rcases List.mem_map.mp a₂.2 with ⟨p, hp, hp_eq⟩
        exact hdisj_exp T.leaves[i.1] (List.getElem_mem i.2) p hp a₁ (ha₂.symm.trans hp_eq.symm)
      | some j =>
        have hij : i ≠ j := fun h ↦ hne (congrArg some h)
        have hfst_ne : T.leaves[i.1].1 ≠ T.leaves[j.1].1 := by
          have hpw := List.pairwise_iff_getElem.mp hnodup_leaves
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
          · have hne' := hpw i.1 j.1 (by simp) (by simp) hlt
            simp only [List.getElem_map] at hne'
            exact hne'
          · have hne' := hpw j.1 i.1 (by simp) (by simp) hlt
            simp only [List.getElem_map] at hne'
            exact hne'.symm
        have hj_ne : T.leaves[i.1] ≠ T.leaves[j.1] := fun h ↦ hfst_ne (congrArg Prod.fst h)
        rcases List.append_eq_append_iff.mp ha₂.symm with ⟨u, hpf, _⟩ | ⟨u, hpf, _⟩
        · exact hpf_leaves T.leaves[i.1] (List.getElem_mem i.2) T.leaves[j.1]
            (List.getElem_mem j.2) hj_ne ⟨u, hpf.symm⟩
        · exact hpf_leaves T.leaves[j.1] (List.getElem_mem j.2) T.leaves[i.1]
            (List.getElem_mem i.2) hj_ne.symm ⟨u, hpf.symm⟩
  have hind_base := iIndepFun_infinitePi_comp_of_pairwiseDisjoint
    (fun _ : List ℕ ↦ μ) φ hφ_inj hφ_disj
  let B : ℕ → Set (List ℕ → ℕ) := fun k ↦ {ω' | ¬ gwTriggers a d m k ω'}
  have hB_meas : ∀ k, MeasurableSet (B k) := fun k ↦ (measurableSet_gwTriggers a d m k).compl
  let Y : κ → (List ℕ → ℕ) → (List ℕ → ℕ) := fun x ω ↦ match x with
    | none => fun u ↦ if u ∈ T.exploredPairs.map Prod.fst then ω u else 0
    | some i => ulamHarrisShift T.leaves[i.1].1 ω
  let tSet : κ → Set (List ℕ → ℕ) := fun x ↦ match x with
    | none => {f | ∀ p ∈ T.exploredPairs, f p.1 = p.2}
    | some i => B T.leaves[i.1].2
  have htSet_meas : ∀ x : κ, MeasurableSet (tSet x) := fun x ↦ match x with
    | none => by
      rw [show tSet none = ⋂ p ∈ T.exploredPairs, (fun f : List ℕ → ℕ ↦ f p.1) ⁻¹' {p.2} from by
        ext f; simp [tSet]]
      exact MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun _ ↦
        (measurable_pi_apply p.1) (measurableSet_singleton p.2)
    | some i => hB_meas T.leaves[i.1].2
  have hY_meas : ∀ x : κ, Measurable (Y x) := fun x ↦ match x with
    | none => measurable_pi_iff.mpr fun u ↦ by
        dsimp [Y]; split_ifs
        · exact measurable_pi_apply u
        · exact measurable_const
    | some i => measurable_ulamHarrisShift T.leaves[i.1].1
  have hS_iInter : (⋂ x : κ, Y x ⁻¹' tSet x) = S_T := by
    ext ω
    rw [Set.mem_iInter]
    have hiff := gwExploreDepth_eq_iff_of_depth_lt ha0 hm0 r [] 0 ω₀ T hT_eq hT_depth ω
    change _ ↔ gwExploreDepth a d m r [] 0 ω = T
    rw [hiff]
    refine ⟨fun h ↦ ⟨fun p hp ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨h1, h2⟩ x ↦ ?_⟩
    · have hnone := h none
      simp only [Set.mem_preimage, Y, tSet, Set.mem_ofPred_eq] at hnone
      have hp_eq := hnone p hp
      simpa [List.mem_map_of_mem hp] using hp_eq
    · rcases List.mem_iff_getElem.mp hj with ⟨i, hi, rfl⟩
      exact h (some ⟨i, hi⟩)
    · cases x with
      | none =>
        simp only [Set.mem_preimage, Y, tSet, Set.mem_ofPred_eq]
        intro p hp
        simp [List.mem_map_of_mem hp, h1 p hp]
      | some i => exact h2 T.leaves[i.1] (List.getElem_mem i.2)
  have hY_ne_zero : ∀ x : κ, P (Y x ⁻¹' tSet x) ≠ 0 := fun x ↦ fun h0 ↦
    hS_ne (measure_mono_null (hS_iInter ▸ Set.iInter_subset (fun x ↦ Y x ⁻¹' tSet x) x) h0)
  have hB_ne_zero : ∀ i : Fin T.leaves.length, P (B T.leaves[i.1].2) ≠ 0 := fun i ↦ by
    have hne := hY_ne_zero (some i)
    have hmp := measurePreserving_ulamHarrisShift_gwTreeMeasure μ T.leaves[i.1].1
    change P ((ulamHarrisShift T.leaves[i.1].1) ⁻¹' B T.leaves[i.1].2) ≠ 0 at hne
    rwa [← Measure.map_apply (measurable_ulamHarrisShift _) (hB_meas _), hmp.map_eq] at hne
  let X : κ → (List ℕ → ℕ) → ℝ := fun x ω ↦ match x with
    | none => 0
    | some i => leafObs i (ulamHarrisShift T.leaves[i.1].1 ω)
  let ψ : ∀ x : κ, (dom x → ℕ) → ℝ × (List ℕ → ℕ) := fun x ↦ match x with
    | none => fun f ↦ (0, fun u ↦ if hu : u ∈ T.exploredPairs.map Prod.fst then f ⟨u, hu⟩ else 0)
    | some i => fun f ↦ (leafObs i f, f)
  have hψ_meas : ∀ x : κ, Measurable (ψ x) := fun x ↦ match x with
    | none => measurable_const.prodMk (measurable_pi_iff.mpr fun u ↦ by
        split_ifs
        · exact measurable_pi_apply _
        · exact measurable_const)
    | some i => (hleafObs_meas i).prodMk measurable_id
  have hXY_eq : ∀ x : κ, (fun ω ↦ (X x ω, Y x ω)) =
      ψ x ∘ (fun ω (u : dom x) ↦ ω (φ x u)) := fun x ↦ by
    ext ω
    · cases x with
      | none => rfl
      | some i =>
        simp only [ψ, X, Function.comp_apply]
        exact congrArg (leafObs i) (funext fun u ↦ ulamHarrisShift_apply _ _ u)
    · cases x with
      | none => rfl
      | some i =>
        simp only [ψ, Y, Function.comp_apply]
        exact ulamHarrisShift_apply _ _ _
  have hind_XY : iIndepFun (fun x ω ↦ (X x ω, Y x ω)) P := by
    have hcomp := hind_base.comp ψ hψ_meas
    rw [← gwTreeMeasure_def] at hcomp
    exact hcomp.congr fun x ↦ EventuallyEq.of_eq (hXY_eq x).symm
  have h_ind_Q : iIndepFun X P[| S_T] := by
    rw [← hS_iInter]
    exact iIndepFun.cond hY_meas hind_XY hY_ne_zero htSet_meas
  have h_law_leaf : ∀ i : Fin T.leaves.length,
      (P[| S_T]).map (X (some i)) = (P[| B T.leaves[i.1].2]).map (leafObs i) := by
    intro i
    ext A hA
    change (P[| S_T]).map (leafObs i ∘ ulamHarrisShift T.leaves[i.1].1) A = _
    rw [Measure.map_apply ((hleafObs_meas i).comp (measurable_ulamHarrisShift _)) hA,
      Measure.map_apply (hleafObs_meas i) hA]
    have hf_meas : MeasurableSet[MeasurableSpace.comap (X (some i)) inferInstance]
        ((X (some i)) ⁻¹' A) := ⟨A, hA, rfl⟩
    have hcond_eq := cond_iInter (s := ({some i} : Finset κ)) (f := fun _ ↦ X (some i) ⁻¹' A)
      hY_meas hind_XY
      (fun k hk ↦ by rw [Finset.mem_singleton.mp hk]; exact hf_meas)
      (fun k _ ↦ hY_ne_zero k) htSet_meas
    simp only [Finset.set_biInter_singleton, Finset.prod_singleton] at hcond_eq
    rw [← hS_iInter]
    change (P[| ⋂ x, Y x ⁻¹' tSet x]) (X (some i) ⁻¹' A) = _
    rw [hcond_eq]
    have hmp := measurePreserving_ulamHarrisShift_gwTreeMeasure μ T.leaves[i.1].1
    have hpre1 : Y (some i) ⁻¹' tSet (some i) =
        (ulamHarrisShift T.leaves[i.1].1) ⁻¹' (B T.leaves[i.1].2) := rfl
    have hpre2 : X (some i) ⁻¹' A =
        (ulamHarrisShift T.leaves[i.1].1) ⁻¹' (leafObs i ⁻¹' A) := rfl
    rw [ProbabilityTheory.cond_apply (hY_meas (some i) (htSet_meas (some i))),
      ProbabilityTheory.cond_apply (hB_meas _), hpre1, hpre2, ← Set.preimage_inter,
      ← Measure.map_apply (measurable_ulamHarrisShift _) (hB_meas _),
      ← Measure.map_apply (measurable_ulamHarrisShift _)
        ((hB_meas _).inter (hleafObs_meas i hA)), hmp.map_eq]
  exact ⟨h_ind_Q, hB_ne_zero, h_law_leaf⟩

private def bernsteinLeafMean (μ : Measure ℕ) (d n k : ℕ) : ℝ :=
  if k ≤ n then
    (offspringMean μ) ^ (-(k : ℤ)) *
      ∫ ω', gwMartingale μ (n - k) ω' ∂(gwTreeMeasure μ)[| {ω' | ¬ gwTriggers
        (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'}]
  else 0

private def bernsteinLeafObs (μ : Measure ℕ) (d n k : ℕ) (ω' : List ℕ → ℕ) : ℝ :=
  if k ≤ n then
    (offspringMean μ) ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω' - bernsteinLeafMean μ d n k
  else 0

private lemma measurable_bernsteinLeafObs (μ : Measure ℕ) (d n k : ℕ) :
    Measurable (bernsteinLeafObs μ d n k) := by
  unfold bernsteinLeafObs
  split_ifs
  · exact ((measurable_gwMartingale μ (n - k)).const_mul _).sub_const _
  · exact measurable_const

private lemma bernsteinLeafMean_nonneg (μ : Measure ℕ) (hm0 : 0 ≤ offspringMean μ) (d n k : ℕ) :
    0 ≤ bernsteinLeafMean μ d n k := by
  dsimp [bernsteinLeafMean]
  split_ifs
  · exact mul_nonneg (zpow_nonneg hm0 _) (integral_nonneg fun ω' ↦ gwMartingale_nonneg μ _ ω')
  · exact le_rfl

private lemma bernsteinLeafMean_le (μ : Measure ℕ) [IsProbabilityMeasure μ] {d : ℕ}
    (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) (n k : ℕ)
    (hB_ne : gwTreeMeasure μ {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'} ≠ 0) :
    bernsteinLeafMean μ d n k ≤ (offspringMean μ) ^ (-(k : ℤ)) := by
  have hm0 : 0 ≤ offspringMean μ := by linarith
  by_cases hkn : k ≤ n
  · have hc_eq : bernsteinLeafMean μ d n k = (offspringMean μ) ^ (-(k : ℤ)) *
        ∫ ω', gwMartingale μ (n - k) ω' ∂(gwTreeMeasure μ)[| {ω' | ¬ gwTriggers
          (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'}] := by
      dsimp only [bernsteinLeafMean]
      exact ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hkn)
    rw [hc_eq]
    exact inv_pow_mul_cond_integral_gwMartingale_le μ hμd hm (gwTreeMeasure μ) (offspringMean μ)
      (8 * offspringMean μ / (offspringMean μ - 1))
      (fun j ↦ {ω' | ¬ gwTriggers (8 * offspringMean μ / (offspringMean μ - 1)) d
        (offspringMean μ) j ω'}) rfl rfl rfl k (n - k) hB_ne
  · have hc_eq : bernsteinLeafMean μ d n k = 0 := by
      dsimp only [bernsteinLeafMean]
      exact ite_eq_right_iff.mpr fun hyes ↦ False.elim (hkn hyes)
    rw [hc_eq]
    exact zpow_nonneg hm0 _

private lemma bernsteinLeafObs_le_of_not_gwTriggers (μ : Measure ℕ) {d : ℕ} (hd1 : 1 ≤ d)
    (hm : 1 < offspringMean μ) (n k : ℕ) {ω' : List ℕ → ℕ}
    (hnt : ¬ gwTriggers (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω') :
    bernsteinLeafObs μ d n k ω' ≤ (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) := by
  have hm1 : 0 < offspringMean μ - 1 := sub_pos.mpr hm
  have ha1 : 1 ≤ 8 * offspringMean μ / (offspringMean μ - 1) := by
    rw [le_div_iff₀ hm1]; linarith
  dsimp [bernsteinLeafObs]
  split_ifs with hkn
  · have hW_le := inv_pow_mul_gwMartingale_le_of_not_gwTriggers μ hm ha1 hd1 rfl hkn hnt
    linarith [bernsteinLeafMean_nonneg μ (by linarith) d n k]
  · have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    positivity

private lemma abs_bernsteinLeafObs_le_of_not_gwTriggers (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hd1 : 1 ≤ d) (hm : 1 < offspringMean μ) (n k : ℕ)
    (hB_ne : gwTreeMeasure μ {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'} ≠ 0)
    {ω' : List ℕ → ℕ}
    (hnt : ¬ gwTriggers (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω') :
    |bernsteinLeafObs μ d n k ω'| ≤ (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) := by
  have hle := bernsteinLeafObs_le_of_not_gwTriggers μ hd1 hm n k hnt
  refine abs_le.mpr ⟨?_, hle⟩
  have hm1 : 0 < offspringMean μ - 1 := sub_pos.mpr hm
  have ha8 : 8 < 8 * offspringMean μ / (offspringMean μ - 1) := by
    rw [lt_div_iff₀ hm1]; linarith
  have hm0 : 0 ≤ offspringMean μ := by linarith
  dsimp [bernsteinLeafObs]
  split_ifs
  · have hprod_nn : 0 ≤ (offspringMean μ) ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω' :=
      mul_nonneg (zpow_nonneg hm0 _) (gwMartingale_nonneg μ _ _)
    have hc_le_1 : bernsteinLeafMean μ d n k ≤ 1 :=
      (bernsteinLeafMean_le μ hμd hm n k hB_ne).trans (by
        rw [zpow_neg, zpow_natCast, inv_le_one₀ (pow_pos (by linarith) k)]
        exact one_le_pow₀ hm.le)
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
    have h1_le : (1 : ℝ) ≤ (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) := by nlinarith
    linarith
  · have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have h_nn : 0 ≤ (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) := by positivity
    linarith

private lemma integral_bernsteinLeafObs_cond_eq_zero (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hd1 : 1 ≤ d) (hm : 1 < offspringMean μ) (n k : ℕ)
    (hB_ne : gwTreeMeasure μ {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'} ≠ 0) :
    ∫ ω', bernsteinLeafObs μ d n k ω' ∂(gwTreeMeasure μ)[| {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'}] = 0 := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  set B_k := {ω' : List ℕ → ℕ | ¬ gwTriggers a d m k ω'}
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have ha1 : 1 ≤ a := by dsimp [a]; rw [le_div_iff₀ hm1]; linarith
  have hm0 : 0 ≤ m := by linarith
  have hB_meas : MeasurableSet B_k := (measurableSet_gwTriggers a d m k).compl
  have : IsProbabilityMeasure P[| B_k] := cond_isProbabilityMeasure hB_ne
  by_cases hkn : k ≤ n
  · have hint : Integrable (fun ω' ↦ m ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω') P[| B_k] := by
      refine Integrable.of_bound
        ((measurable_gwMartingale μ _).const_mul _).aestronglyMeasurable (a * (d : ℝ)) ?_
      filter_upwards [ae_cond_mem hB_meas] with ω' hω'
      rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hm0 _) (gwMartingale_nonneg μ _ _))]
      exact inv_pow_mul_gwMartingale_le_of_not_gwTriggers μ hm ha1 hd1 rfl hkn hω'
    have hobs_eq : bernsteinLeafObs μ d n k =
        fun ω' ↦ m ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω' - bernsteinLeafMean μ d n k := by
      ext ω'
      dsimp only [bernsteinLeafObs]
      exact ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hkn)
    have hmean_eq : bernsteinLeafMean μ d n k =
        m ^ (-(k : ℤ)) * ∫ ω', gwMartingale μ (n - k) ω' ∂P[| B_k] := by
      dsimp only [bernsteinLeafMean]
      exact ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hkn)
    rw [hobs_eq, integral_sub hint (integrable_const _), integral_const_mul, integral_const,
      probReal_univ, one_smul, ← hmean_eq, sub_self]
  · have hobs_eq : bernsteinLeafObs μ d n k = fun _ ↦ (0 : ℝ) := by
      ext ω'
      dsimp only [bernsteinLeafObs]
      exact ite_eq_right_iff.mpr fun hyes ↦ False.elim (hkn hyes)
    rw [hobs_eq, integral_zero]

private lemma integral_bernsteinLeafObs_sq_cond_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hd1 : 1 ≤ d) (hm : 1 < offspringMean μ) (n k : ℕ)
    (hB_ne : gwTreeMeasure μ {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'} ≠ 0) :
    ∫ ω', (bernsteinLeafObs μ d n k ω') ^ 2 ∂(gwTreeMeasure μ)[| {ω' | ¬ gwTriggers
      (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ) k ω'}] ≤
      (offspringMean μ) ^ (-(k : ℤ)) * (1 + (d : ℝ) / (offspringMean μ - 1)) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  set B_k := {ω' : List ℕ → ℕ | ¬ gwTriggers a d m k ω'}
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have ha1 : 1 ≤ a := by dsimp [a]; rw [le_div_iff₀ hm1]; linarith
  have hm0 : 0 ≤ m := by linarith
  have hB_meas : MeasurableSet B_k := (measurableSet_gwTriggers a d m k).compl
  have : IsProbabilityMeasure P[| B_k] := cond_isProbabilityMeasure hB_ne
  by_cases hkn : k ≤ n
  · set f_k : (List ℕ → ℕ) → ℝ := fun ω' ↦ m ^ (-(k : ℤ)) * gwMartingale μ (n - k) ω'
    have hf_k_L2 : MemLp f_k 2 P[| B_k] := by
      refine MemLp.of_bound ((measurable_gwMartingale μ _).const_mul _).aestronglyMeasurable
        (a * (d : ℝ)) ?_
      filter_upwards [ae_cond_mem hB_meas] with ω' hω'
      rw [Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hm0 _) (gwMartingale_nonneg μ _ _))]
      exact inv_pow_mul_gwMartingale_le_of_not_gwTriggers μ hm ha1 hd1 rfl hkn hω'
    have hsub_le := integral_sub_sq_le_integral_sq P[| B_k] hf_k_L2 (bernsteinLeafMean μ d n k)
    have hc_eq : bernsteinLeafMean μ d n k = ∫ ω', f_k ω' ∂P[| B_k] := by
      dsimp only [bernsteinLeafMean, f_k]
      rw [ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hkn), integral_const_mul]
    have hvar_sub : (bernsteinLeafMean μ d n k) ^ 2 -
        2 * bernsteinLeafMean μ d n k * ∫ ω', f_k ω' ∂P[| B_k] ≤ 0 := by
      rw [← hc_eq]; nlinarith [sq_nonneg (bernsteinLeafMean μ d n k)]
    have hsq_raw : ∫ ω', (f_k ω') ^ 2 ∂P[| B_k] ≤ m ^ (-(k : ℤ)) * (1 + (d : ℝ) / (m - 1)) := by
      dsimp only [f_k]
      exact inv_pow_mul_cond_integral_gwMartingale_sq_le μ hμd hm P m a
        (fun j ↦ {ω' | ¬ gwTriggers a d m j ω'}) rfl rfl rfl k (n - k) hB_ne
    have hobs_eq : bernsteinLeafObs μ d n k = fun ω' ↦ f_k ω' - bernsteinLeafMean μ d n k := by
      ext ω'
      dsimp only [bernsteinLeafObs, f_k]
      exact ite_eq_left_iff.mpr fun hno ↦ False.elim (hno hkn)
    rw [hobs_eq]
    exact hsub_le.trans (by linarith)
  · have hobs_eq : bernsteinLeafObs μ d n k = fun _ ↦ (0 : ℝ) := by
      ext ω'
      dsimp only [bernsteinLeafObs]
      exact ite_eq_right_iff.mpr fun hyes ↦ False.elim (hkn hyes)
    rw [hobs_eq]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero]
    positivity

private lemma fixed_tree_bernstein_numInternal_zero_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (T : ExploreTree) (hnum0 : T.numInternal = 0)
    (hS_ne : gwTreeMeasure μ {ω |
      gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω = T} ≠ 0) :
    (gwTreeMeasure μ).real ({ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) *
        (r : ℝ) ≤ gwMartingale μ n ω} ∩
      {ω | gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω = T}) ≤
      Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) *
        (gwTreeMeasure μ).real {ω | gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1))
          d (offspringMean μ) r [] 0 ω = T} := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero' μ hμd hm
  have hd1 : 1 ≤ d := by omega
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < m := by linarith
  have ha8 : 8 < a := by dsimp [a]; rw [lt_div_iff₀ hm1]; linarith
  have ha0 : 0 ≤ a := by linarith
  have hm0 : 0 ≤ m := by linarith
  set S_T := {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T}
  have hS_nonempty : S_T.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hS_ne (by simp [S_T, hemp])
  rcases hS_nonempty with ⟨ω₀, hω₀⟩
  have hT_eq : T = gwExploreDepth a d m r [] 0 ω₀ := hω₀.symm
  have hT_depth : T.depth < r := by
    have hlt : T.numInternal < r := by rw [hnum0]; exact hr
    exact lt_of_le_of_lt T.depth_le_numInternal hlt
  have hsub_empty : {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} ∩ S_T = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hge hω
    have hT_ω : gwExploreDepth a d m r [] 0 ω = T := hω
    have hleaves_eq : T.leaves = [([], 0)] := by
      have hnone : gwBfsTrace a d m 0 (ulamHarrisShift [] ω) = none := by
        by_contra hne
        change gwBfsTrace a d m 0 (ulamHarrisShift [] ω) ≠ none at hne
        rw [← Option.isSome_iff_ne_none, Option.isSome_iff_exists] at hne
        rcases hne with ⟨tr, htr⟩
        have hr1 : r = (r - 1) + 1 := by omega
        have hT_node := hT_ω
        rw [hr1, gwExploreDepth_succ, htr] at hT_node
        rw [← hT_node, ExploreTree.numInternal_node] at hnum0
        omega
      have hr1 : r = (r - 1) + 1 := by omega
      have hT_leaf : T = ExploreTree.leaf [] 0 := by
        rw [← hT_ω, hr1, gwExploreDepth_succ, hnone]
      simp [hT_leaf]
    have hnt : ¬ gwTriggers a d m 0 (ulamHarrisShift [] ω) :=
      (gwExploreDepth_eq_iff_of_depth_lt ha0 hm0 r [] 0 ω₀ T hT_eq hT_depth ω).mp hω |>.2
        ([], 0) (by simp [hleaves_eq])
    have hW_le : gwMartingale μ n ω ≤ a * (d : ℝ) := by
      cases n with
      | zero =>
        rw [gwMartingale_zero]
        have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
        nlinarith
      | succ l =>
        rw [gwMartingale_def]
        have hnt_l : ¬ gwTriggersAt a d m 0 l (ulamHarrisShift [] ω) := fun hl ↦ hnt ⟨l, hl⟩
        rw [gwTriggersAt_def, ulamHarrisShift_nil, not_lt, zero_add] at hnt_l
        rw [div_le_iff₀ (pow_pos hm_pos (l + 1))]
        exact hnt_l
    have hr_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have had_pos : 0 < a * (d : ℝ) := mul_pos (by linarith) hd_pos
    nlinarith [had_pos]
  rw [hsub_empty, measureReal_empty]
  exact mul_nonneg (Real.exp_pos _).le measureReal_nonneg

private lemma list_filter_map_sum_le (l : List (List ℕ × ℕ)) (n : ℕ) (g : List ℕ × ℕ → ℝ) :
    ((l.filter fun j ↦ j.2 ≤ n).map g).sum ≤
      (l.map fun j ↦ if j.2 ≤ n then g j else 0).sum := by
  induction l with
  | nil => simp
  | cons j js ihjs =>
    by_cases hj : j.2 ≤ n
    · have hf : (j :: js).filter (fun j ↦ decide (j.2 ≤ n)) =
          j :: js.filter (fun j ↦ decide (j.2 ≤ n)) :=
        List.filter_cons_of_pos (decide_eq_true hj)
      have hi : (if j.2 ≤ n then g j else 0) = g j :=
        ite_eq_left_iff.mpr fun h ↦ False.elim (h hj)
      rw [hf, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, hi]
      exact add_le_add le_rfl ihjs
    · have hf : (j :: js).filter (fun j ↦ decide (j.2 ≤ n)) =
          js.filter (fun j ↦ decide (j.2 ≤ n)) :=
        List.filter_cons_of_neg (by simp [hj])
      have hi : (if j.2 ≤ n then g j else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ False.elim (hj h)
      rw [hf, List.map_cons, List.sum_cons, hi, zero_add]
      exact ihjs

private lemma fixed_tree_bernstein_event_sub (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {r : ℕ} (n : ℕ) (T : ExploreTree) (hT_lt : T.numInternal < r) (hnum_pos : 1 ≤ T.numInternal)
    (ω₀ : List ℕ → ℕ)
    (hT_eq : T = gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
      r [] 0 ω₀)
    (hT_bdd : T.IsBounded d)
    (hB_ne_zero : ∀ i : Fin T.leaves.length,
      gwTreeMeasure μ {ω' | ¬ gwTriggers (8 * offspringMean μ / (offspringMean μ - 1)) d
        (offspringMean μ) T.leaves[i.1].2 ω'} ≠ 0) :
    {ω | gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω = T} ∩
      {ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) * (r : ℝ) ≤
        gwMartingale μ n ω} ⊆
      {ω | (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) * (r : ℝ) ≤
        ∑ x ∈ Finset.image Option.some (Finset.univ : Finset (Fin T.leaves.length)),
          match x with
          | none => (0 : ℝ)
          | some i => bernsteinLeafObs μ d n T.leaves[i.1].2
              (ulamHarrisShift T.leaves[i.1].1 ω)} := by
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  set s : Finset (Option (Fin T.leaves.length)) := Finset.image some Finset.univ
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have hm_pos : 0 < m := by linarith
  have hm0 : 0 ≤ m := hm_pos.le
  have ha1 : 1 ≤ a := by dsimp [a]; rw [le_div_iff₀ hm1]; linarith
  have hd1 : 1 ≤ d := by
    have hd2 := two_le_of_Ioi_eq_zero' μ hμd hm; omega
  have hleaf_wt_sum : (T.leaves.map fun j ↦ m ^ (-(j.2 : ℤ))).sum ≤
      3 * a * (d : ℝ) * (T.numInternal : ℝ) := by
    rw [hT_eq]
    exact leafWeightSum_le_of_isBounded ha1 hm.le r [] 0 ω₀
      (by rw [← hT_eq]; exact hnum_pos) (by rw [← hT_eq]; exact hT_bdd)
  have hsum_cMean : ∑ i : Fin T.leaves.length, bernsteinLeafMean μ d n T.leaves[i.1].2 ≤
      3 * a * (d : ℝ) * (T.numInternal : ℝ) := by
    have h1 : ∑ i : Fin T.leaves.length, bernsteinLeafMean μ d n T.leaves[i.1].2 ≤
        ∑ i : Fin T.leaves.length, m ^ (-(T.leaves[i.1].2 : ℤ)) :=
      Finset.sum_le_sum fun i _ ↦ bernsteinLeafMean_le μ hμd hm n T.leaves[i.1].2 (hB_ne_zero i)
    have h2 : ∑ i : Fin T.leaves.length, m ^ (-(T.leaves[i.1].2 : ℤ)) =
        (T.leaves.map fun j ↦ m ^ (-(j.2 : ℤ))).sum :=
      Fin.sum_univ_fun_getElem T.leaves (fun j ↦ m ^ (-(j.2 : ℤ)))
    exact h1.trans (h2 ▸ hleaf_wt_sum)
  intro ω ⟨hωS, hωW⟩
  have hrec := ulamHarrisGenSize_le_exploreTree ha1 hd1 hm.le r [] 0 n ω (Nat.zero_le n)
  have hT_ω : gwExploreDepth a d m r [] 0 ω = T := hωS
  rw [hT_ω, ulamHarrisShift_nil] at hrec
  have hdiv := div_le_div_of_nonneg_right hrec (pow_nonneg hm0 n)
  have hW_n : gwMartingale μ n ω = (ulamHarrisGenSize ω n : ℝ) / m ^ n := gwMartingale_def μ n ω
  rw [Nat.sub_zero, ← hW_n, add_div, mul_div_assoc,
    div_self (pow_ne_zero n hm_pos.ne'), mul_one] at hdiv
  have hsum_filter : (((T.leaves.filter fun j ↦ j.2 ≤ n).map
      fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ)).sum) / m ^ n ≤
      ∑ i : Fin T.leaves.length, (bernsteinLeafObs μ d n T.leaves[i.1].2
        (ulamHarrisShift T.leaves[i.1].1 ω) + bernsteinLeafMean μ d n T.leaves[i.1].2) := by
    have hdiv_list : ∀ (l : List (List ℕ × ℕ)) (f : List ℕ × ℕ → ℝ),
        (l.map f).sum / m ^ n = (l.map fun j ↦ f j / m ^ n).sum := by
      intro l f
      induction l with
      | nil => simp
      | cons j js ihjs => simp [add_div, ihjs]
    rw [hdiv_list]
    have h1 := list_filter_map_sum_le T.leaves n
      (fun j ↦ (ulamHarrisGenSize (ulamHarrisShift j.1 ω) (n - j.2) : ℝ) / m ^ n)
    refine h1.trans_eq ?_
    rw [← Fin.sum_univ_fun_getElem T.leaves]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [bernsteinLeafObs]
    split_ifs with hjn
    · rw [gwMartingale_def, zpow_neg, zpow_natCast, inv_mul_eq_div, div_div, ← pow_add,
        show n - T.leaves[i.1].2 + T.leaves[i.1].2 = n by omega]
      change (ulamHarrisGenSize (ulamHarrisShift T.leaves[i.1].1 ω) (n - T.leaves[i.1].2) : ℝ) /
          m ^ n =
        (ulamHarrisGenSize (ulamHarrisShift T.leaves[i.1].1 ω) (n - T.leaves[i.1].2) : ℝ) /
            m ^ n - bernsteinLeafMean μ d n T.leaves[i.1].2 +
          bernsteinLeafMean μ d n T.leaves[i.1].2
      ring
    · dsimp only [bernsteinLeafMean]
      rw [ite_eq_right_iff.mpr fun hyes ↦ False.elim (hjn hyes), add_zero]
  have hsum_split : ∑ i : Fin T.leaves.length,
      (bernsteinLeafObs μ d n T.leaves[i.1].2 (ulamHarrisShift T.leaves[i.1].1 ω) +
        bernsteinLeafMean μ d n T.leaves[i.1].2) =
      (∑ x ∈ s, match x with
        | none => (0 : ℝ)
        | some i => bernsteinLeafObs μ d n T.leaves[i.1].2
            (ulamHarrisShift T.leaves[i.1].1 ω)) +
        ∑ i : Fin T.leaves.length, bernsteinLeafMean μ d n T.leaves[i.1].2 := by
    rw [Finset.sum_add_distrib, Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  have hT_le_r : (T.numInternal : ℝ) ≤ (r : ℝ) := by exact_mod_cast hT_lt.le
  have had_nn : 0 ≤ a * (d : ℝ) := by positivity
  have hW_le : gwMartingale μ n ω ≤ 4 * a * (d : ℝ) * (T.numInternal : ℝ) +
      ∑ x ∈ s, match x with
        | none => (0 : ℝ)
        | some i => bernsteinLeafObs μ d n T.leaves[i.1].2
            (ulamHarrisShift T.leaves[i.1].1 ω) := by
    linarith only [hdiv, hsum_filter, hsum_split, hsum_cMean]
  have h4_le : 4 * a * (d : ℝ) * (T.numInternal : ℝ) ≤ 4 * a * (d : ℝ) * (r : ℝ) := by
    have : 0 ≤ 4 * a * (d : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left hT_le_r this
  change 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω at hωW
  change a * (d : ℝ) * (r : ℝ) ≤ ∑ x ∈ s, _
  linarith only [hωW, hW_le, h4_le]

private lemma fixed_tree_bernstein_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) (T : ExploreTree) (hT_lt : T.numInternal < r)
    (hS_ne : gwTreeMeasure μ {ω |
      gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω = T} ≠ 0) :
    (gwTreeMeasure μ).real ({ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) *
        (r : ℝ) ≤ gwMartingale μ n ω} ∩
      {ω | gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω = T}) ≤
      Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) *
        (gwTreeMeasure μ).real {ω | gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1))
          d (offspringMean μ) r [] 0 ω = T} := by
  by_cases hnum0 : T.numInternal = 0
  · exact fixed_tree_bernstein_numInternal_zero_le μ hμd hm hr n T hnum0 hS_ne
  · set P := gwTreeMeasure μ
    set m := offspringMean μ
    set a := 8 * m / (m - 1)
    have hd2 : 2 ≤ d := two_le_of_Ioi_eq_zero' μ hμd hm
    have hd1 : 1 ≤ d := by omega
    have hm1 : 0 < m - 1 := sub_pos.mpr hm
    have hm_pos : 0 < m := by linarith
    have ha8 : 8 < a := by dsimp [a]; rw [lt_div_iff₀ hm1]; linarith
    have ha1 : 1 ≤ a := by linarith
    have ha0 : 0 ≤ a := by linarith
    have hm0 : 0 ≤ m := by linarith
    set S_T := {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T}
    have hS_meas : MeasurableSet S_T := measurableSet_gwExploreDepth_eq ha0 hm0 r [] 0 T
    have hS_nonempty : S_T.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      exact hS_ne (by simp [S_T, hemp])
    rcases hS_nonempty with ⟨ω₀, hω₀⟩
    have hT_eq : T = gwExploreDepth a d m r [] 0 ω₀ := hω₀.symm
    have hT_depth : T.depth < r := lt_of_le_of_lt T.depth_le_numInternal hT_lt
    have hT_bdd : T.IsBounded d := by
      by_contra hnb
      rw [ExploreTree.isBounded_iff] at hnb
      push Not at hnb
      rcases hnb with ⟨p, hp, hgt⟩
      have hsub : S_T ⊆ {ω | d < ω p.1} := fun ω hω ↦ by
        have heq := (gwExploreDepth_eq_iff_of_depth_lt ha0 hm0 r [] 0 ω₀ T hT_eq hT_depth ω).mp hω
        simpa [heq.1 p hp] using hgt
      refine hS_ne (measure_mono_null hsub ?_)
      change P ((fun ω : List ℕ → ℕ ↦ ω p.1) ⁻¹' Ioi d) = 0
      rw [← Measure.map_apply (measurable_pi_apply p.1) measurableSet_Ioi,
        gwTreeMeasure_map_eval, hμd]
    have hnum_pos : 1 ≤ T.numInternal := Nat.pos_of_ne_zero hnum0
    let κ := Option (Fin T.leaves.length)
    let leafObs : Fin T.leaves.length → (List ℕ → ℕ) → ℝ :=
      fun i ω' ↦ bernsteinLeafObs μ d n T.leaves[i.1].2 ω'
    let X : κ → (List ℕ → ℕ) → ℝ := fun x ω ↦ match x with
      | none => 0
      | some i => leafObs i (ulamHarrisShift T.leaves[i.1].1 ω)
    have hleafObs_meas : ∀ i, Measurable (leafObs i) :=
      fun i ↦ measurable_bernsteinLeafObs μ d n T.leaves[i.1].2
    have : IsProbabilityMeasure P[| S_T] := cond_isProbabilityMeasure hS_ne
    rcases fixed_tree_cond_indep_and_law μ d ha0 hm0 r ω₀ T hT_eq hT_depth hS_ne leafObs
        hleafObs_meas with ⟨h_ind_Q, hB_ne_zero, h_law_leaf⟩
    have hX_ae_le : ∀ i, ∀ᵐ ω ∂P[| S_T], X (some i) ω ≤ a * (d : ℝ) := fun i ↦ by
      filter_upwards [ae_cond_mem hS_meas] with ω hω
      have hmem_B : ¬ gwTriggers a d m T.leaves[i.1].2 (ulamHarrisShift T.leaves[i.1].1 ω) :=
        ((gwExploreDepth_eq_iff_of_depth_lt ha0 hm0 r [] 0 ω₀ T hT_eq hT_depth ω).mp hω).2
          T.leaves[i.1] (List.getElem_mem i.2)
      exact bernsteinLeafObs_le_of_not_gwTriggers μ hd1 hm n T.leaves[i.1].2 hmem_B
    have hX_ae_abs : ∀ i, ∀ᵐ ω ∂P[| S_T], |X (some i) ω| ≤ a * (d : ℝ) := fun i ↦ by
      filter_upwards [ae_cond_mem hS_meas] with ω hω
      have hmem_B : ¬ gwTriggers a d m T.leaves[i.1].2 (ulamHarrisShift T.leaves[i.1].1 ω) :=
        ((gwExploreDepth_eq_iff_of_depth_lt ha0 hm0 r [] 0 ω₀ T hT_eq hT_depth ω).mp hω).2
          T.leaves[i.1] (List.getElem_mem i.2)
      exact abs_bernsteinLeafObs_le_of_not_gwTriggers μ hμd hd1 hm n T.leaves[i.1].2
        (hB_ne_zero i) hmem_B
    have hX_L2 : ∀ i, MemLp (X (some i)) 2 P[| S_T] := fun i ↦
      MemLp.of_bound ((hleafObs_meas i).comp (measurable_ulamHarrisShift _)).aestronglyMeasurable
        (a * (d : ℝ)) (by simpa [Real.norm_eq_abs] using hX_ae_abs i)
    have hX_mean : ∀ i, (P[| S_T])[X (some i)] = 0 := fun i ↦ by
      have heq1 : ∫ ω, X (some i) ω ∂P[| S_T] = ∫ y : ℝ, y ∂((P[| S_T]).map (X (some i))) :=
        (integral_map ((hleafObs_meas i).comp (measurable_ulamHarrisShift _)).aemeasurable
          aestronglyMeasurable_id).symm
      have heq2 : ∫ ω', leafObs i ω' ∂P[| {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'}] =
          ∫ y : ℝ, y ∂((P[| {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'}]).map (leafObs i)) :=
        (integral_map (hleafObs_meas i).aemeasurable aestronglyMeasurable_id).symm
      rw [heq1, h_law_leaf i, ← heq2]
      exact integral_bernsteinLeafObs_cond_eq_zero μ hd1 hm n T.leaves[i.1].2 (hB_ne_zero i)
    have hX_sq_le : ∀ i, ∫ ω, (X (some i) ω) ^ 2 ∂P[| S_T] ≤
        m ^ (-(T.leaves[i.1].2 : ℤ)) * (1 + (d : ℝ) / (m - 1)) := fun i ↦ by
      have heq1 : ∫ ω, (X (some i) ω) ^ 2 ∂P[| S_T] =
          ∫ y : ℝ, y ^ 2 ∂((P[| S_T]).map (X (some i))) :=
        (integral_map ((hleafObs_meas i).comp (measurable_ulamHarrisShift _)).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      have heq2 : ∫ ω', (leafObs i ω') ^ 2 ∂P[| {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'}] =
          ∫ y : ℝ, y ^ 2 ∂((P[| {ω' | ¬ gwTriggers a d m T.leaves[i.1].2 ω'}]).map (leafObs i)) :=
        (integral_map (hleafObs_meas i).aemeasurable
          (continuous_pow 2).aestronglyMeasurable).symm
      rw [heq1, h_law_leaf i, ← heq2]
      exact integral_bernsteinLeafObs_sq_cond_le μ hμd hd1 hm n T.leaves[i.1].2 (hB_ne_zero i)
    let s : Finset κ := Finset.image some Finset.univ
    have hleaf_wt_sum : (T.leaves.map fun j ↦ m ^ (-(j.2 : ℤ))).sum ≤
        3 * a * (d : ℝ) * (T.numInternal : ℝ) := by
      rw [hT_eq]
      exact leafWeightSum_le_of_isBounded ha1 hm.le r [] 0 ω₀
        (by rw [← hT_eq]; exact hnum_pos) (by rw [← hT_eq]; exact hT_bdd)
    have hv_bound : ∑ x ∈ s, ∫ ω, (X x ω) ^ 2 ∂P[| S_T] ≤
        (3 / 8 : ℝ) * a ^ 2 * (d : ℝ) ^ 2 * (T.numInternal : ℝ) := by
      have hvar_factor : 1 + (d : ℝ) / (m - 1) ≤ (a / 8) * (d : ℝ) := by
        have hma : m / (m - 1) = a / 8 := by dsimp [a]; field_simp [hm1.ne', hm_pos.ne']
        rw [← hma]
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd1
        have hnum : (m - 1) + (d : ℝ) ≤ m * (d : ℝ) := by nlinarith only [hm, hd_ge1]
        calc 1 + (d : ℝ) / (m - 1) = ((m - 1) + (d : ℝ)) / (m - 1) := by field_simp [hm1.ne']
          _ ≤ (m * (d : ℝ)) / (m - 1) := div_le_div_of_nonneg_right hnum hm1.le
          _ = (m / (m - 1)) * (d : ℝ) := by ring
      have hs_eq : ∑ x ∈ s, ∫ ω, (X x ω) ^ 2 ∂P[| S_T] =
          ∑ i : Fin T.leaves.length, ∫ ω, (X (some i) ω) ^ 2 ∂P[| S_T] :=
        Finset.sum_image (fun _ _ _ _ h ↦ Option.some.inj h)
      have hs_le : ∑ i : Fin T.leaves.length, ∫ ω, (X (some i) ω) ^ 2 ∂P[| S_T] ≤
          (∑ i : Fin T.leaves.length, m ^ (-(T.leaves[i.1].2 : ℤ))) * (1 + (d : ℝ) / (m - 1)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hX_sq_le i
      have hsum_wt : ∑ i : Fin T.leaves.length, m ^ (-(T.leaves[i.1].2 : ℤ)) ≤
          3 * a * (d : ℝ) * (T.numInternal : ℝ) := by
        rw [Fin.sum_univ_fun_getElem T.leaves (fun j ↦ m ^ (-(j.2 : ℤ)))]
        exact hleaf_wt_sum
      calc ∑ x ∈ s, ∫ ω, (X x ω) ^ 2 ∂P[| S_T]
          = ∑ i : Fin T.leaves.length, ∫ ω, (X (some i) ω) ^ 2 ∂P[| S_T] := hs_eq
        _ ≤ (∑ i : Fin T.leaves.length, m ^ (-(T.leaves[i.1].2 : ℤ))) *
              (1 + (d : ℝ) / (m - 1)) := hs_le
        _ ≤ (3 * a * (d : ℝ) * (T.numInternal : ℝ)) * ((a / 8) * (d : ℝ)) :=
            mul_le_mul hsum_wt hvar_factor (by positivity) (by positivity)
        _ = (3 / 8 : ℝ) * a ^ 2 * (d : ℝ) ^ 2 * (T.numInternal : ℝ) := by ring
    have h_event_sub : S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} ⊆
        {ω | a * (d : ℝ) * (r : ℝ) ≤ ∑ x ∈ s, X x ω} :=
      fixed_tree_bernstein_event_sub μ hμd hm n T hT_lt hnum_pos ω₀ hT_eq hT_bdd hB_ne_zero
    have hcond_le_exp : (P[| S_T]).real {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} ≤
        Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) := by
      have hcond_mono : (P[| S_T]).real {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} ≤
          (P[| S_T]).real {ω | a * (d : ℝ) * (r : ℝ) ≤ ∑ x ∈ s, X x ω} := by
        rw [Measure.real, Measure.real]
        refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
        calc (P[| S_T]) {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}
            = (P[| S_T]) (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) := by
              rw [ProbabilityTheory.cond_inter_self hS_meas]
          _ ≤ (P[| S_T]) {ω | a * (d : ℝ) * (r : ℝ) ≤ ∑ x ∈ s, X x ω} :=
              measure_mono h_event_sub
      refine hcond_mono.trans ?_
      have hX_s_L2 : ∀ x ∈ s, MemLp (X x) 2 P[| S_T] := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hX_L2 i
      have hX_s_mean : ∀ x ∈ s, (P[| S_T])[X x] = 0 := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hX_mean i
      have hX_s_le : ∀ x ∈ s, ∀ᵐ ω ∂P[| S_T], X x ω ≤ a * (d : ℝ) := fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact hX_ae_le i
      have hb_pos : 0 < a * (d : ℝ) := by
        have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1; positivity
      have hε_pos : 0 < a * (d : ℝ) * (r : ℝ) := by
        have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr; positivity
      set v := ∑ x ∈ s, ∫ ω, (X x ω) ^ 2 ∂P[| S_T]
      have hv_nn : 0 ≤ v := Finset.sum_nonneg fun x _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h_ind_Q' : iIndepFun X P[| S_T] := h_ind_Q
      rcases hv_nn.eq_or_lt with hv0 | hv_pos
      · rw [h_ind_Q'.measureReal_sum_ge_eq_zero_of_sum_integral_sq_eq_zero hX_s_L2 hv0.symm hε_pos]
        exact (Real.exp_pos _).le
      · have hben := h_ind_Q'.measureReal_sum_ge_le_exp_bennettRate hX_s_L2 hX_s_mean hX_s_le
          hb_pos hv_pos hε_pos.le
        have hbern := exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hε_pos.le
        refine hben.trans (hbern.trans (Real.exp_le_exp.mpr ?_))
        set ε := a * (d : ℝ) * (r : ℝ)
        set b := a * (d : ℝ)
        have hden_pos : 0 < 2 * (v + b * ε / 3) := by positivity
        have hden_le : 2 * (v + b * ε / 3) ≤
            (a * (d : ℝ)) ^ 2 * ((3 / 4 : ℝ) * (T.numInternal : ℝ) + (2 / 3 : ℝ) * (r : ℝ)) := by
          have hv' : v ≤ (3 / 8 : ℝ) * a ^ 2 * (d : ℝ) ^ 2 * (T.numInternal : ℝ) := hv_bound
          calc 2 * (v + b * ε / 3)
              ≤ 2 * ((3 / 8 : ℝ) * a ^ 2 * (d : ℝ) ^ 2 * (T.numInternal : ℝ) +
                  (a * (d : ℝ)) * (a * (d : ℝ) * (r : ℝ)) / 3) := by linarith only [hv']
            _ = (a * (d : ℝ)) ^ 2 *
                  ((3 / 4 : ℝ) * (T.numInternal : ℝ) + (2 / 3 : ℝ) * (r : ℝ)) := by
                ring
        have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
        have hT_le_r : (T.numInternal : ℝ) ≤ (r : ℝ) := by exact_mod_cast hT_lt.le
        have hden_le2 : (a * (d : ℝ)) ^ 2 *
              ((3 / 4 : ℝ) * (T.numInternal : ℝ) + (2 / 3 : ℝ) * (r : ℝ)) ≤
            (a * (d : ℝ)) ^ 2 * ((17 / 12 : ℝ) * (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hT_le_r]) (sq_nonneg _)
        have hden_le3 : 2 * (v + b * ε / 3) ≤ (a * (d : ℝ)) ^ 2 * ((17 / 12 : ℝ) * (r : ℝ)) :=
          hden_le.trans hden_le2
        have hfrac : (12 / 17 : ℝ) * (r : ℝ) ≤ ε ^ 2 / (2 * (v + b * ε / 3)) := by
          have halg : (12 / 17 : ℝ) * (r : ℝ) =
              ε ^ 2 / ((a * (d : ℝ)) ^ 2 * ((17 / 12 : ℝ) * (r : ℝ))) := by
            dsimp [ε]; field_simp [hb_pos.ne', hr_pos.ne']
          rw [halg]
          exact div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le3
        calc -ε ^ 2 / (2 * (v + b * ε / 3))
            = -(ε ^ 2 / (2 * (v + b * ε / 3))) := neg_div _ _
          _ ≤ -((12 / 17 : ℝ) * (r : ℝ)) := neg_le_neg hfrac
          _ ≤ -(2 / 3 : ℝ) * (r : ℝ) := by linarith only [hr_pos]
    have hP_cond : P.real (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) =
        (P[| S_T]).real {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω} * P.real S_T := by
      rw [Measure.real, Measure.real, Measure.real, ProbabilityTheory.cond_apply hS_meas]
      have hmul : P (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) =
          (P S_T)⁻¹ * P (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) * P S_T := by
        calc P (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω})
            = (P S_T)⁻¹ * P S_T *
                P (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) := by
              rw [ENNReal.inv_mul_cancel hS_ne (measure_ne_top P S_T), one_mul]
          _ = (P S_T)⁻¹ * P (S_T ∩ {ω | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}) *
                P S_T := by ring
      conv_lhs => rw [hmul]
      rw [ENNReal.toReal_mul]
    rw [Set.inter_comm] at hP_cond
    rw [hP_cond]
    exact mul_le_mul_of_nonneg_right hcond_le_exp measureReal_nonneg

/-- Joint intersection bound corresponding to Lemma 2.2:
`ℙ(W_n ≥ 5 a d r ∧ |i_T| < r) ≤ exp (-(2 / 3) * r) * ℙ(|i_T| < r)`. -/
theorem gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le (μ : Measure ℕ)
    [IsProbabilityMeasure μ] {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (gwTreeMeasure μ).real ({ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) *
        (r : ℝ) ≤ gwMartingale μ n ω} ∩
      {ω | (gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω).numInternal < r}) ≤
      Real.exp (-(2 / 3 : ℝ) * (r : ℝ)) *
        (gwTreeMeasure μ).real {ω |
          (gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
            r [] 0 ω).numInternal < r} := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hm0 : 0 ≤ m := by linarith
  set A := {ω : List ℕ → ℕ | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}
  set B := {ω : List ℕ → ℕ | (gwExploreDepth a d m r [] 0 ω).numInternal < r}
  have hB_part : B = ⋃ T : {T : ExploreTree // T.numInternal < r},
      {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} := by
    ext ω
    simp only [B, Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨_, hT, rfl⟩ ↦ hT⟩
  have hAB_part : A ∩ B = ⋃ T : {T : ExploreTree // T.numInternal < r},
      (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1}) := by
    rw [hB_part, Set.inter_iUnion]
  have hdisj_B : Pairwise fun T₁ T₂ : {T : ExploreTree // T.numInternal < r} ↦
      Disjoint {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T₁.1}
        {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T₂.1} := by
    intro T₁ T₂ hne
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (Subtype.ext (h₁.symm.trans h₂))
  have hdisj_AB : Pairwise fun T₁ T₂ : {T : ExploreTree // T.numInternal < r} ↦
      Disjoint (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T₁.1})
        (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T₂.1}) :=
    hdisj_B.mono fun _ _ h ↦ h.mono Set.inter_subset_right Set.inter_subset_right
  have hmeas_T : ∀ T : {T : ExploreTree // T.numInternal < r},
      MeasurableSet {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} :=
    fun T ↦ measurableSet_gwExploreDepth_eq ha0 hm0 r [] 0 T.1
  have hmeas_A : MeasurableSet A :=
    measurableSet_le measurable_const (measurable_gwMartingale μ n)
  have hmeas_AB : ∀ T : {T : ExploreTree // T.numInternal < r},
      MeasurableSet (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1}) :=
    fun T ↦ hmeas_A.inter (hmeas_T T)
  have hP_AB : P (A ∩ B) = ∑' T : {T : ExploreTree // T.numInternal < r},
      P (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1}) := by
    rw [hAB_part, measure_iUnion hdisj_AB hmeas_AB]
  have hP_B : P B = ∑' T : {T : ExploreTree // T.numInternal < r},
      P {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} := by
    rw [hB_part, measure_iUnion hdisj_B hmeas_T]
  have hterm : ∀ T : {T : ExploreTree // T.numInternal < r},
      P (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1}) ≤
        ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (r : ℝ))) *
          P {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} := by
    intro T
    by_cases h0 : P {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} = 0
    · rw [measure_mono_null Set.inter_subset_right h0, h0, mul_zero]
    · have hreal := fixed_tree_bernstein_le μ hμd hm hr n T.1 T.2 h0
      rw [Measure.real, Measure.real] at hreal
      have h_enn := ENNReal.ofReal_le_ofReal hreal
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le,
        ENNReal.ofReal_toReal (measure_ne_top P _),
        ENNReal.ofReal_toReal (measure_ne_top P _)] at h_enn
      exact h_enn
  have hENN : P (A ∩ B) ≤ ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (r : ℝ))) * P B := by
    calc P (A ∩ B)
        = ∑' T : {T : ExploreTree // T.numInternal < r},
            P (A ∩ {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1}) := hP_AB
      _ ≤ ∑' T : {T : ExploreTree // T.numInternal < r},
            ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (r : ℝ))) *
              P {ω : List ℕ → ℕ | gwExploreDepth a d m r [] 0 ω = T.1} :=
          tsum_le_tsum hterm
      _ = ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (r : ℝ))) * P B := by
          rw [ENNReal.tsum_mul_left, ← hP_B]
  have hreal_final := ENNReal.toReal_mono (by
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top P B)) hENN
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal_final
  exact hreal_final

/-- Lemma 2.2: with `a = 8 * m / (m - 1)` and `1 ≤ r`, conditionally on the
exploration tree containing strictly fewer than `r` internal nodes, the probability of
`{W_n ≥ 5 a d r}` is at most `exp (-(2 / 3) * r)`. -/
theorem cond_gwTreeMeasure_martingale_ge_five_mul_le (μ : Measure ℕ) [IsProbabilityMeasure μ]
    {d : ℕ} (hμd : μ (Ioi d) = 0) (hm : 1 < offspringMean μ) {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (gwTreeMeasure μ)[{ω | 5 * (8 * offspringMean μ / (offspringMean μ - 1)) * (d : ℝ) *
        (r : ℝ) ≤ gwMartingale μ n ω} |
      {ω | (gwExploreDepth (8 * offspringMean μ / (offspringMean μ - 1)) d (offspringMean μ)
        r [] 0 ω).numInternal < r}] ≤
      ENNReal.ofReal (Real.exp (-(2 / 3 : ℝ) * (r : ℝ))) := by
  set P := gwTreeMeasure μ
  set m := offspringMean μ
  set a := 8 * m / (m - 1)
  have hm1 : 0 < m - 1 := sub_pos.mpr hm
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hm0 : 0 ≤ m := by linarith
  set A := {ω : List ℕ → ℕ | 5 * a * (d : ℝ) * (r : ℝ) ≤ gwMartingale μ n ω}
  set B := {ω : List ℕ → ℕ | (gwExploreDepth a d m r [] 0 ω).numInternal < r}
  have hB_meas : MeasurableSet B := by
    change MeasurableSet ((ExploreTree.numInternal ∘ gwExploreDepth a d m r [] 0) ⁻¹' Iio r)
    exact ((measurable_of_countable ExploreTree.numInternal).comp
      (measurable_gwExploreDepth ha0 hm0 r [] 0)) measurableSet_Iio
  by_cases hB0 : P B = 0
  · rw [ProbabilityTheory.cond_apply hB_meas, hB0, measure_mono_null Set.inter_subset_left hB0,
      mul_zero]
    exact bot_le
  · rw [ProbabilityTheory.cond_apply hB_meas, ← ENNReal.div_eq_inv_mul,
      ENNReal.div_le_iff_le_mul (Or.inl hB0) (Or.inl (measure_ne_top P B))]
    have hreal := gwTreeMeasure_real_martingale_ge_and_numInternal_lt_le μ hμd hm hr n
    rw [Measure.real, Measure.real, Set.inter_comm] at hreal
    have henn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal (measure_ne_top P _),
      ENNReal.ofReal_toReal (measure_ne_top P _)] at henn
    exact henn

end BernsteinProof

end Papers.arxiv_2307_07241
