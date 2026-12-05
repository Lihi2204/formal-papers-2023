module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.EstimatorMoments

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# General Multi-Group CVaR Threshold Testing and Appendix C Lemma 9

Formalization of Algorithm 1 (`alg:hypothesis_test`, independent per-group sample counts `Q_g`)
and Appendix C Lemma 9 (`lem:main_upper_general`) of `arXiv:2312.03867v2`, along with the shared
Chebyshev type-I / type-II reduction `chebyshev_cvar_null_alt` and `chebyshev_cvar_null_alt_tsum`.

## Main declarations
1. **Zero-CVaR variance identity & Chebyshev reduction**: `sum_mul_groupFairnessGap_sq`,
   `cvarFairness_eq_zero_imp_var_eq_zero`, `cvarFairness_le_one`, `chebyshev_cvar_null_alt`,
   `chebyshev_cvar_null_alt_tsum`.
2. **Independent multi-group sampling model & Algorithm 1**: `MultiGroupSample`, `finPiPMF`,
   `multiGroupSamplePMF`, `tsum_multiGroupSamplePMF_prod`, `cvarThresholdDecision`.
3. **Appendix C Lemma 9 (`lem:main_upper_general`)**: `cvar_upper_general_null_sharp`,
   `cvar_upper_general_null`, `cvar_upper_general_alt_sharp`, `cvar_upper_general_alt`.

## Source correspondence
* `main.tex`: `\label{alg:hypothesis_test}`.
* `theoretical.tex`: `\label{lem:main_upper_general}`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section ZeroFairnessAndChebyshevCore

private lemma L_mem_Icc {Z : Type*} {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) (z : Z) :
    L z ∈ Set.Icc (0 : ℝ) 1 := by rcases hL z with h | h <;> rw [h] <;> norm_num

/-- Variance identity `∑_g w_g Δ(g)^2 = ∑_g w_g E_g^2 - L̄(w)^2` for `w ∈ Δ^{|𝒢|}`. -/
lemma sum_mul_groupFairnessGap_sq {Z G : Type*} [Fintype Z] [Fintype G] {w : G → ℝ}
    (hw : IsProbDist w) (P : PMF Z) (group : Z → G) (L : Z → ℝ) :
    ∑ g : G, w g * groupFairnessGap P group L w g ^ 2 =
      ∑ g : G, w g * condGroupQoS P group L g ^ 2 - avgQualityOfService P group L w ^ 2 := by
  simp_rw [groupFairnessGap_def, sq_abs, sub_sq, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hw.sum_eq_one,
    show ∀ g : G, w g * (2 * condGroupQoS P group L g * avgQualityOfService P group L w) =
      2 * avgQualityOfService P group L w * (w g * condGroupQoS P group L g) from fun _ ↦ by ring,
    ← Finset.mul_sum, ← avgQualityOfService_def]; ring

/-- When `α < 1` and `∀ g, w g ≤ 1 - α`, `cvarFairness α w P group L = 0` implies
`∑_g w_g E_g^2 - L̄(w)^2 = 0`. -/
theorem cvarFairness_eq_zero_imp_var_eq_zero {Z G : Type*} [Fintype Z] [Fintype G] {α : ℝ}
    (hα : α < 1) {w : G → ℝ} (hw : IsProbDist w) (hw_le : ∀ g : G, w g ≤ 1 - α)
    {P : PMF Z} {group : Z → G} {L : Z → ℝ} (hcvar : cvarFairness α w P group L = 0) :
    ∑ g : G, w g * condGroupQoS P group L g ^ 2 - avgQualityOfService P group L w ^ 2 = 0 := by
  rw [← sum_mul_groupFairnessGap_sq hw P group L, cvarFairness_eq_of_lt_one hα] at *
  have hsup := (mul_eq_zero.mp hcvar).resolve_left (inv_ne_zero (sub_pos.mpr hα).ne')
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hle := (Finset.le_sup' (fun Q : Finset G ↦ ∑ x ∈ Q, w x * groupFairnessGap P group L w x)
    (by rw [mem_cvarFeasibleSubsets_iff, Finset.sum_singleton]; exact hw_le g)).trans_eq hsup
  rw [Finset.sum_singleton] at hle
  have hz := le_antisymm hle (mul_nonneg (hw.nonneg g) (groupFairnessGap_nonneg P group L w g))
  linear_combination groupFairnessGap P group L w g * hz

/-- Upper bound `cvarFairness α w P group L ≤ 1` for `α < 1`, `w ∈ Δ^{|𝒢|}`, and `L ∈ [0, 1]`. -/
lemma cvarFairness_le_one {Z G : Type*} [Fintype Z] [Fintype G] {α : ℝ} (hα : α < 1)
    {w : G → ℝ} (hw : IsProbDist w) {P : PMF Z} {group : Z → G} {L : Z → ℝ}
    (hL : ∀ z, L z ∈ Set.Icc (0 : ℝ) 1) : cvarFairness α w P group L ≤ 1 :=
  have _ : Nonempty G := hw.nonempty
  (cvarFairness_le_maxGapFairness (P := P) (group := group) hα hw hL).2.1.trans
    (cvarFairness_le_maxGapFairness (P := P) (group := group) hα hw hL).2.2

private lemma chebyshev_pair_union {Ω : Type*} (s : Finset Ω) (p : Ω → ℝ) (hp : ∀ ω ∈ s, 0 ≤ p ω)
    (F₁ F₂ : Ω → ℝ) (S μ t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (E : Ω → Prop)
    [DecidablePred E] (hE : ∀ ω ∈ s, E ω → t₁ ≤ |F₁ ω - S| ∨ t₂ ≤ |F₂ ω - μ|) :
    (∑ ω ∈ s, if E ω then p ω else 0) ≤
      (∑ ω ∈ s, p ω * (F₁ ω - S) ^ 2) / t₁ ^ 2 + (∑ ω ∈ s, p ω * (F₂ ω - μ) ^ 2) / t₂ ^ 2 := by
  have hb (X : Ω → ℝ) (m t : ℝ) (ht : 0 < t) : (∑ ω ∈ s, if t ≤ |X ω - m| then p ω else 0) ≤
      (∑ ω ∈ s, p ω * (X ω - m) ^ 2) / t ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun ω hω ↦ ?_; split_ifs with h
    · exact (le_div_iff₀ (sq_pos_of_pos ht)).mpr <|
        mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ ht.le h 2).trans_eq (sq_abs _)) (hp ω hω)
    · positivity [hp ω hω]
  refine (Finset.sum_le_sum fun ω hω ↦ ?_).trans
    (Finset.sum_add_distrib.le.trans (add_le_add (hb F₁ S t₁ ht₁) (hb F₂ μ t₂ ht₂)))
  by_cases h0 : E ω <;> by_cases h1 : t₁ ≤ |F₁ ω - S| <;> by_cases h2 : t₂ ≤ |F₂ ω - μ| <;>
    simp only [h0, h1, h2, ↓reduceIte]
  · linarith [hp ω hω]
  · linarith [hp ω hω]
  · linarith [hp ω hω]
  · exact absurd (hE ω hω h0) (not_or.mpr ⟨h1, h2⟩)
  · linarith [hp ω hω]
  · linarith [hp ω hω]
  · linarith [hp ω hω]
  · linarith [hp ω hω]

/-- Core Chebyshev type-I and type-II error bounds for `F₁ - F₂^2` vs threshold
`(1 - α) * ε^2 / 2` over any finite probability weight `p` on `s`. -/
lemma chebyshev_cvar_null_alt {Z G Ω : Type*} [Fintype Z] [Fintype G] (s : Finset Ω)
    (p : Ω → ℝ) (hp : ∀ ω ∈ s, 0 ≤ p ω) (F₁ F₂ : Ω → ℝ) (hF₂ : ∀ ω ∈ s, 0 ≤ F₂ ω)
    {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {P : PMF Z} {group : Z → G} {V₁ V₂ : ℝ}
    (hv1 : (∑ ω ∈ s, p ω * (F₁ ω - ∑ g : G, w g * condGroupQoS P group L g ^ 2) ^ 2) ≤ V₁)
    (hv2 : (∑ ω ∈ s, p ω * (F₂ ω - avgQualityOfService P group L w) ^ 2) ≤ V₂) :
    ((∀ g : G, w g ≤ 1 - α) → cvarFairness α w P group L = 0 →
      (∑ ω ∈ s, if (1 - α) * ε ^ 2 / 2 ≤ F₁ ω - F₂ ω ^ 2 then p ω else 0) ≤
        (16 * V₁ + 64 * V₂) / ((1 - α) ^ 2 * ε ^ 4)) ∧
    (0 ≤ α → ε ≤ cvarFairness α w P group L →
      (∑ ω ∈ s, if F₁ ω - F₂ ω ^ 2 < (1 - α) * ε ^ 2 / 2 then p ω else 0) ≤
        (36 * V₁ + 81 * V₂) / ((1 - α) ^ 2 * ε ^ 4)) := by
  set S := ∑ g : G, w g * condGroupQoS P group L g ^ 2
  set μ := avgQualityOfService P group L w; set c := (1 - α) * ε ^ 2
  have hμ := avgQualityOfService_mem_Icc (P := P) (group := group) (L_mem_Icc hL) hw
  have hc0 : 0 < c := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos hε)
  have hcomb (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
      (∑ ω ∈ s, p ω * (F₁ ω - S) ^ 2) / (c / k₁) ^ 2 +
        (∑ ω ∈ s, p ω * (F₂ ω - μ) ^ 2) / (c / k₂) ^ 2 =
      (k₁ ^ 2 * ∑ ω ∈ s, p ω * (F₁ ω - S) ^ 2 + k₂ ^ 2 * ∑ ω ∈ s, p ω * (F₂ ω - μ) ^ 2) /
        ((1 - α) ^ 2 * ε ^ 4) := by
    rw [show (1 - α) ^ 2 * ε ^ 4 = c ^ 2 by ring]; field_simp [hc0.ne', hk₁.ne', hk₂.ne']
  refine ⟨fun hw_le hcvar ↦ ?_, fun hα0 hcvar ↦ ?_⟩
  · have hz := cvarFairness_eq_zero_imp_var_eq_zero hα hw hw_le hcvar
    have hch := chebyshev_pair_union s p hp F₁ F₂ S μ (c / 4) (c / 8) (by positivity)
      (by positivity) (fun ω ↦ c / 2 ≤ F₁ ω - F₂ ω ^ 2) fun ω hω hev ↦ by
      rcases show c / 4 ≤ F₁ ω - S ∨ c / 4 ≤ μ ^ 2 - F₂ ω ^ 2 by
          by_contra hnot; push Not at hnot; linarith with h1 | h2
      · exact Or.inl (h1.trans (le_abs_self _))
      · refine Or.inr ?_; rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _)
        have : F₂ ω < μ := by by_contra hge; rw [not_lt] at hge; nlinarith [hF₂ ω hω, hμ.1]
        nlinarith [hF₂ ω hω, hμ.1, hμ.2]
    rw [hcomb 4 8 (by norm_num) (by norm_num)] at hch
    exact hch.trans (div_le_div_of_nonneg_right (by norm_num at *; linarith) (by positivity))
  · have hε1 : ε ≤ 1 := hcvar.trans (cvarFairness_le_one hα hw (L_mem_Icc hL))
    have hc1 : c ≤ 1 := (mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    have halt : c ≤ S - μ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hcvar 2) (sub_pos.mpr hα).le).trans
        (sum_sq_condGroupQoS_sub_avg_sq_ge_cvar hα hw P group L)
    have hch := chebyshev_pair_union s p hp F₁ F₂ S μ (c / 6) (c / 9) (by positivity)
      (by positivity) (fun ω ↦ F₁ ω - F₂ ω ^ 2 < c / 2) fun ω hω hev ↦ by
      rcases show c / 6 ≤ S - F₁ ω ∨ c / 3 < F₂ ω ^ 2 - μ ^ 2 by
          by_contra hnot; push Not at hnot; linarith with h1 | h2
      · exact Or.inl (le_trans h1 (by rw [abs_sub_comm]; exact le_abs_self _))
      · refine Or.inr (le_trans ?_ (le_abs_self _)); by_contra hlt; rw [not_le] at hlt
        have : μ < F₂ ω := by by_contra hle; rw [not_lt] at hle; nlinarith [hF₂ ω hω, hμ.1]
        nlinarith [hμ.2, show c ^ 2 ≤ c by nlinarith]
    rw [hcomb 6 9 (by norm_num) (by norm_num)] at hch
    exact hch.trans (div_le_div_of_nonneg_right (by norm_num at *; linarith) (by positivity))

private lemma chebyshev_pair_union_tsum {Ω : Type*} (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω)
    (hp_sum : Summable p) (F₁ F₂ : Ω → ℝ) {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |F₁ ω| ≤ C₁)
    (hC₂ : ∀ ω, |F₂ ω| ≤ C₂) (S μ t₁ t₂ : ℝ) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (E : Ω → Prop)
    [DecidablePred E] (hE : ∀ ω, E ω → t₁ ≤ |F₁ ω - S| ∨ t₂ ≤ |F₂ ω - μ|) :
    (∑' ω : Ω, if E ω then p ω else 0) ≤
      (∑' ω : Ω, p ω * (F₁ ω - S) ^ 2) / t₁ ^ 2 +
        (∑' ω : Ω, p ω * (F₂ ω - μ) ^ 2) / t₂ ^ 2 := by
  have hsum_ite (P : Ω → Prop) [DecidablePred P] :
      Summable fun ω ↦ if P ω then p ω else 0 :=
    .of_nonneg_of_le (fun ω ↦ by split_ifs <;> [exact hp ω; exact le_rfl])
      (fun ω ↦ by split_ifs <;> [exact le_rfl; exact hp ω]) hp_sum
  have hsum_sq (X : Ω → ℝ) {C : ℝ} (hX : ∀ ω, |X ω| ≤ C) (m : ℝ) :
      Summable fun ω ↦ p ω * (X ω - m) ^ 2 :=
    (hp_sum.mul_left ((C + |m|) ^ 2)).of_nonneg_of_le
      (fun ω ↦ mul_nonneg (hp ω) (sq_nonneg _)) fun ω ↦ by
      rw [mul_comm ((C + |m|) ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ (hp ω)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hX ω) le_rfl)) 2
  have hb (X : Ω → ℝ) {C : ℝ} (hX : ∀ ω, |X ω| ≤ C) (m t : ℝ) (ht : 0 < t) :
      (∑' ω : Ω, if t ≤ |X ω - m| then p ω else 0) ≤
        (∑' ω : Ω, p ω * (X ω - m) ^ 2) / t ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht), ← tsum_mul_right]
    refine ((hsum_ite _).mul_right _).tsum_le_tsum (fun ω ↦ ?_) (hsum_sq X hX m)
    split_ifs with h
    · exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ ht.le h 2).trans_eq (sq_abs _)) (hp ω)
    · rw [zero_mul]; exact mul_nonneg (hp ω) (sq_nonneg _)
  have hsum_sq1 := hsum_sq F₁ hC₁ S
  have hsum_sq2 := hsum_sq F₂ hC₂ μ
  have hle_pt : ∀ ω : Ω, (if E ω then p ω else 0) ≤
      (if t₁ ≤ |F₁ ω - S| then p ω else 0) + (if t₂ ≤ |F₂ ω - μ| then p ω else 0) :=
    fun ω ↦ by
      by_cases h0 : E ω <;> by_cases h1 : t₁ ≤ |F₁ ω - S| <;> by_cases h2 : t₂ ≤ |F₂ ω - μ| <;>
        simp only [h0, h1, h2, ↓reduceIte]
      · linarith [hp ω]
      · linarith [hp ω]
      · linarith [hp ω]
      · exact absurd (hE ω h0) (not_or.mpr ⟨h1, h2⟩)
      · linarith [hp ω]
      · linarith [hp ω]
      · linarith [hp ω]
      · linarith [hp ω]
  have hts := (hsum_ite E).tsum_le_tsum hle_pt ((hsum_ite _).add (hsum_ite _))
  rw [(hsum_ite _).tsum_add (hsum_ite _)] at hts
  exact hts.trans (add_le_add (hb F₁ hC₁ S t₁ ht₁) (hb F₂ hC₂ μ t₂ ht₂))

/-- Core Chebyshev type-I and type-II error bounds for `F₁ - F₂^2` vs threshold
`(1 - α) * ε^2 / 2` over any `Summable` nonnegative weight `p` on `Ω` with bounded `F₁, F₂`. -/
lemma chebyshev_cvar_null_alt_tsum {Z G Ω : Type*} [Fintype Z] [Fintype G]
    (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp_sum : Summable p)
    (F₁ F₂ : Ω → ℝ) {C₁ C₂ : ℝ} (hC₁ : ∀ ω, |F₁ ω| ≤ C₁) (hC₂ : ∀ ω, |F₂ ω| ≤ C₂)
    (hF₂ : ∀ ω, 0 ≤ F₂ ω) {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {P : PMF Z} {group : Z → G} {V₁ V₂ : ℝ}
    (hv1 : (∑' ω : Ω, p ω * (F₁ ω - ∑ g : G, w g * condGroupQoS P group L g ^ 2) ^ 2) ≤ V₁)
    (hv2 : (∑' ω : Ω, p ω * (F₂ ω - avgQualityOfService P group L w) ^ 2) ≤ V₂) :
    ((∀ g : G, w g ≤ 1 - α) → cvarFairness α w P group L = 0 →
      (∑' ω : Ω, if (1 - α) * ε ^ 2 / 2 ≤ F₁ ω - F₂ ω ^ 2 then p ω else 0) ≤
        (16 * V₁ + 64 * V₂) / ((1 - α) ^ 2 * ε ^ 4)) ∧
    (0 ≤ α → ε ≤ cvarFairness α w P group L →
      (∑' ω : Ω, if F₁ ω - F₂ ω ^ 2 < (1 - α) * ε ^ 2 / 2 then p ω else 0) ≤
        (36 * V₁ + 81 * V₂) / ((1 - α) ^ 2 * ε ^ 4)) := by
  classical
  set S := ∑ g : G, w g * condGroupQoS P group L g ^ 2
  set μ := avgQualityOfService P group L w; set c := (1 - α) * ε ^ 2
  have hμ := avgQualityOfService_mem_Icc (P := P) (group := group) (L_mem_Icc hL) hw
  have hc0 : 0 < c := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos hε)
  have hcomb (k₁ k₂ : ℝ) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
      (∑' ω : Ω, p ω * (F₁ ω - S) ^ 2) / (c / k₁) ^ 2 +
        (∑' ω : Ω, p ω * (F₂ ω - μ) ^ 2) / (c / k₂) ^ 2 =
      (k₁ ^ 2 * ∑' ω : Ω, p ω * (F₁ ω - S) ^ 2 + k₂ ^ 2 * ∑' ω : Ω, p ω * (F₂ ω - μ) ^ 2) /
        ((1 - α) ^ 2 * ε ^ 4) := by
    rw [show (1 - α) ^ 2 * ε ^ 4 = c ^ 2 by ring]; field_simp [hc0.ne', hk₁.ne', hk₂.ne']
  refine ⟨fun hw_le hcvar ↦ ?_, fun hα0 hcvar ↦ ?_⟩
  · have hz := cvarFairness_eq_zero_imp_var_eq_zero hα hw hw_le hcvar
    have hch := chebyshev_pair_union_tsum p hp hp_sum F₁ F₂ hC₁ hC₂ S μ (c / 4) (c / 8)
      (by positivity) (by positivity) (fun ω ↦ c / 2 ≤ F₁ ω - F₂ ω ^ 2) fun ω hev ↦ by
      rcases show c / 4 ≤ F₁ ω - S ∨ c / 4 ≤ μ ^ 2 - F₂ ω ^ 2 by
          by_contra hnot; push Not at hnot; linarith with h1 | h2
      · exact Or.inl (h1.trans (le_abs_self _))
      · refine Or.inr ?_; rw [abs_sub_comm]; refine le_trans ?_ (le_abs_self _)
        have : F₂ ω < μ := by by_contra hge; rw [not_lt] at hge; nlinarith [hF₂ ω, hμ.1]
        nlinarith [hF₂ ω, hμ.1, hμ.2]
    rw [hcomb 4 8 (by norm_num) (by norm_num)] at hch
    exact hch.trans (div_le_div_of_nonneg_right (by norm_num at *; linarith) (by positivity))
  · have hε1 : ε ≤ 1 := hcvar.trans (cvarFairness_le_one hα hw (L_mem_Icc hL))
    have hc1 : c ≤ 1 := (mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
    have halt : c ≤ S - μ ^ 2 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le hcvar 2) (sub_pos.mpr hα).le).trans
        (sum_sq_condGroupQoS_sub_avg_sq_ge_cvar hα hw P group L)
    have hch := chebyshev_pair_union_tsum p hp hp_sum F₁ F₂ hC₁ hC₂ S μ (c / 6) (c / 9)
      (by positivity) (by positivity) (fun ω ↦ F₁ ω - F₂ ω ^ 2 < c / 2) fun ω hev ↦ by
      rcases show c / 6 ≤ S - F₁ ω ∨ c / 3 < F₂ ω ^ 2 - μ ^ 2 by
          by_contra hnot; push Not at hnot; linarith with h1 | h2
      · exact Or.inl (le_trans h1 (by rw [abs_sub_comm]; exact le_abs_self _))
      · refine Or.inr (le_trans ?_ (le_abs_self _)); by_contra hlt; rw [not_le] at hlt
        have : μ < F₂ ω := by by_contra hle; rw [not_lt] at hle; nlinarith [hF₂ ω, hμ.1]
        nlinarith [hμ.2, show c ^ 2 ≤ c by nlinarith]
    rw [hcomb 6 9 (by norm_num) (by norm_num)] at hch
    exact hch.trans (div_le_div_of_nonneg_right (by norm_num at *; linarith) (by positivity))

end ZeroFairnessAndChebyshevCore

section MultiGroupSamplingAndLemma9

/-- Multi-group sample assigning each group `g : G` a count `M_g : ℕ` and values `Fin M_g → Z`. -/
abbrev MultiGroupSample (G Z : Type*) := G → Σ m : ℕ, Fin m → Z

/-- Product PMF on `Fin k → X` (`finPiPMF μ ω = ∏ i, μ i (ω i)`). -/
noncomputable def finPiPMF {X : Type*} : ∀ {k : ℕ}, (Fin k → PMF X) → PMF (Fin k → X)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, μ => (μ 0).bind fun x₀ ↦ (finPiPMF (fun j ↦ μ j.succ)).map fun xr ↦ Fin.cons x₀ xr

/-- Coordinatewise evaluation formula for `finPiPMF`. -/
lemma finPiPMF_apply {X : Type*} :
    ∀ {k : ℕ} (μ : Fin k → PMF X) (ω : Fin k → X), finPiPMF μ ω = ∏ i : Fin k, μ i (ω i)
  | 0, _, ω => by rw [Subsingleton.elim ω Fin.elim0]; simp [finPiPMF]
  | _ + 1, μ, ω => by
    simp only [finPiPMF, PMF.bind_apply, PMF.map_apply]; rw [tsum_eq_single (ω 0)]
    · rw [tsum_eq_single (Fin.tail ω)]
      · rw [ite_eq_left (Fin.cons_self_tail ω).symm, finPiPMF_apply, Fin.prod_univ_succ]; rfl
      · exact fun b hb ↦ ite_eq_right fun h ↦ hb (by simpa using (congrArg Fin.tail h).symm)
    · exact fun a ha ↦ by rw [tsum_eq_zero_iff.mpr fun b ↦ ite_eq_right fun h ↦ ha
        (by simpa using (congrArg (fun f ↦ f 0) h).symm), mul_zero]

/-- Independent per-group sampling PMF across all `g : G` (`alg:hypothesis_test`). -/
noncomputable def multiGroupSamplePMF {G Z : Type*} [Fintype G] (Q : G → PMF ℕ)
    (P_cond : G → PMF Z) : PMF (MultiGroupSample G Z) :=
  let e := Fintype.equivFin G
  (finPiPMF fun i ↦ groupSamplePMF (Q (e.symm i)) (P_cond (e.symm i))).map fun f g ↦ f (e g)

/-- Definitional unfolding lemma for `multiGroupSamplePMF`. -/
lemma multiGroupSamplePMF_def {G Z : Type*} [Fintype G] (Q : G → PMF ℕ) (P_cond : G → PMF Z) :
    multiGroupSamplePMF Q P_cond = let e := Fintype.equivFin G
      (finPiPMF fun i ↦ groupSamplePMF (Q (e.symm i)) (P_cond (e.symm i))).map
        fun f g ↦ f (e g) := by rfl

@[simp] lemma multiGroupSamplePMF_apply {G Z : Type*} [Fintype G] (Q : G → PMF ℕ)
    (P_cond : G → PMF Z) (ω : MultiGroupSample G Z) :
    multiGroupSamplePMF Q P_cond ω = ∏ g : G, groupSamplePMF (Q g) (P_cond g) (ω g) := by
  classical
  rw [multiGroupSamplePMF_def]; dsimp only
  rw [PMF.map_apply, tsum_eq_single (fun i ↦ ω ((Fintype.equivFin G).symm i))]
  · rw [ite_eq_left (funext fun g ↦ by simp), finPiPMF_apply]
    exact Equiv.prod_comp (Fintype.equivFin G).symm fun g ↦ groupSamplePMF (Q g) (P_cond g) (ω g)
  · exact fun f hf ↦ ite_eq_right fun hω ↦ hf <|
      funext fun i ↦ by simpa using (congrFun hω ((Fintype.equivFin G).symm i)).symm

/-- Real-valued probability mass evaluation for `multiGroupSamplePMF`. -/
lemma multiGroupSamplePMF_toReal_apply {G Z : Type*} [Fintype G] (Q : G → PMF ℕ)
    (P_cond : G → PMF Z) (ω : MultiGroupSample G Z) :
    (multiGroupSamplePMF Q P_cond ω).toReal =
      ∏ g : G, (groupSamplePMF (Q g) (P_cond g) (ω g)).toReal := by
  rw [multiGroupSamplePMF_apply, ENNReal.toReal_prod]

private lemma tsum_fin_pi_prod {α : Type*} :
    ∀ {k : ℕ} (φ : Fin k → α → ℝ), (∀ i : Fin k, Summable fun x ↦ ‖φ i x‖) →
      Summable (fun u : Fin k → α ↦ ‖∏ i : Fin k, φ i (u i)‖) ∧
        (∑' u : Fin k → α, ∏ i : Fin k, φ i (u i)) = ∏ i : Fin k, ∑' x : α, φ i x
  | 0, _, _ => ⟨Summable.of_finite, by simp⟩
  | k + 1, φ, hφ => by
    have ih := tsum_fin_pi_prod (fun j : Fin k ↦ φ j.succ) fun j ↦ hφ j.succ
    let e : (Fin (k + 1) → α) ≃ α × (Fin k → α) :=
      ⟨fun u ↦ (u 0, Fin.tail u), fun p ↦ Fin.cons p.1 p.2,
        fun u ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i,
        fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl)⟩
    have hmul_norm := (hφ 0).mul_norm ih.1
    have hnorm_eq : (fun u : Fin (k + 1) → α ↦ ‖∏ i : Fin (k + 1), φ i (u i)‖) =
        fun u ↦ ‖φ 0 (e u).1 * ∏ j : Fin k, φ j.succ ((e u).2 j)‖ := by
      ext u; simp [e, Fin.prod_univ_succ, Fin.tail]
    refine ⟨hnorm_eq ▸ (e.summable_iff (f := fun p : α × (Fin k → α) ↦
      ‖φ 0 p.1 * ∏ j : Fin k, φ j.succ (p.2 j)‖)).mpr hmul_norm, ?_⟩
    have hrew : ∀ u : Fin (k + 1) → α,
        (∏ i : Fin (k + 1), φ i (u i)) = φ 0 (e u).1 * ∏ j : Fin k, φ j.succ ((e u).2 j) :=
      fun u ↦ by simp [e, Fin.prod_univ_succ, Fin.tail]
    rw [tsum_congr hrew,
      e.tsum_eq (fun p : α × (Fin k → α) ↦ φ 0 p.1 * ∏ j : Fin k, φ j.succ (p.2 j)),
      ← tsum_mul_tsum_of_summable_norm (hφ 0) ih.1, ih.2, Fin.prod_univ_succ]

/-- Expectation of a bounded product over `multiGroupSamplePMF` factors as a product of
group expectations. -/
lemma tsum_multiGroupSamplePMF_prod {G Z : Type*} [Fintype G]
    (Q : G → PMF ℕ) (P_cond : G → PMF Z) (f : G → (Σ m : ℕ, Fin m → Z) → ℝ)
    {C : ℝ} (hf : ∀ g x, |f g x| ≤ C) :
    ∑' ω : MultiGroupSample G Z, (multiGroupSamplePMF Q P_cond ω).toReal * ∏ g : G, f g (ω g) =
      ∏ g : G, ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF (Q g) (P_cond g) x).toReal * f g x := by
  let eG := Fintype.equivFin G
  let eqv : (Fin (Fintype.card G) → Σ m : ℕ, Fin m → Z) ≃ MultiGroupSample G Z :=
    ⟨fun u g ↦ u (eG g), fun ω i ↦ ω (eG.symm i),
      fun u ↦ funext fun i ↦ by simp, fun ω ↦ funext fun g ↦ by simp⟩
  let φ : Fin (Fintype.card G) → (Σ m : ℕ, Fin m → Z) → ℝ := fun i x ↦
    (groupSamplePMF (Q (eG.symm i)) (P_cond (eG.symm i)) x).toReal * f (eG.symm i) x
  have hφ : ∀ i, Summable fun x ↦ ‖φ i x‖ := fun i ↦ by
    have hnorm : (fun x ↦ ‖φ i x‖) =
        fun x ↦ (groupSamplePMF (Q (eG.symm i)) (P_cond (eG.symm i)) x).toReal *
          |f (eG.symm i) x| := by
      ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    rw [hnorm]
    exact summable_pmf_toReal_mul (groupSamplePMF (Q (eG.symm i)) (P_cond (eG.symm i)))
      (fun x ↦ by rw [abs_abs]; exact hf (eG.symm i) x)
  have hrew : ∀ u, (multiGroupSamplePMF Q P_cond (eqv u)).toReal * ∏ g : G, f g (eqv u g) =
      ∏ i : Fin (Fintype.card G), φ i (u i) := fun u ↦ by
    rw [multiGroupSamplePMF_toReal_apply, ← Finset.prod_mul_distrib]
    exact (Equiv.prod_comp eG.symm fun g ↦
      (groupSamplePMF (Q g) (P_cond g) (eqv u g)).toReal * f g (eqv u g)).symm.trans
      (Finset.prod_congr rfl fun i _ ↦ by simp [eqv, φ])
  rw [← eqv.tsum_eq (fun ω ↦ (multiGroupSamplePMF Q P_cond ω).toReal * ∏ g : G, f g (ω g)),
    tsum_congr hrew, (tsum_fin_pi_prod φ hφ).2]
  exact Equiv.prod_comp eG.symm fun g ↦
    ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF (Q g) (P_cond g) x).toReal * f g x

/-- Total real probability mass of `groupSamplePMF Q P_g` is `1`. -/
lemma tsum_groupSamplePMF_toReal_eq_one {Z : Type*} (Q : PMF ℕ) (P_g : PMF Z) :
    (∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF Q P_g x).toReal) = 1 :=
  pmf_tsum_toReal_eq_one (groupSamplePMF Q P_g)

private lemma variance_sum_multiGroupSamplePMF {G Z : Type*} [Fintype G]
    (Q : G → PMF ℕ) (P_cond : G → PMF Z) (Y : G → (Σ m : ℕ, Fin m → Z) → ℝ) (μ : G → ℝ)
    {C : ℝ} (hY : ∀ g x, |Y g x - μ g| ≤ C)
    (hμ : ∀ g : G,
      ∑' x : Σ m : ℕ, Fin m → Z, (groupSamplePMF (Q g) (P_cond g) x).toReal * Y g x = μ g) :
    ∑' ω : MultiGroupSample G Z,
        (multiGroupSamplePMF Q P_cond ω).toReal * (∑ g : G, Y g (ω g) - ∑ g : G, μ g) ^ 2 =
      ∑ g : G, ∑' x : Σ m : ℕ, Fin m → Z,
        (groupSamplePMF (Q g) (P_cond g) x).toReal * (Y g x - μ g) ^ 2 := by
  classical
  by_cases hG : Nonempty G
  swap
  · have : IsEmpty G := not_nonempty_iff.mp hG
    simp [Finset.univ_eq_empty]
  obtain ⟨g₀⟩ := hG
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hY g₀ ⟨0, fun i ↦ Fin.elim0 i⟩)
  have h1 (g : G) : (∑' x : Σ m : ℕ, Fin m → Z,
      (groupSamplePMF (Q g) (P_cond g) x).toReal * (Y g x - μ g)) = 0 := by
    simp_rw [mul_sub]
    have hsY : Summable fun x ↦ (groupSamplePMF (Q g) (P_cond g) x).toReal * Y g x :=
      summable_pmf_toReal_mul (groupSamplePMF (Q g) (P_cond g)) (C := C + |μ g|) fun x ↦ by
        rw [show Y g x = (Y g x - μ g) + μ g by ring]
        exact (abs_add_le _ _).trans (add_le_add (hY g x) le_rfl)
    have hsμ : Summable fun x ↦ (groupSamplePMF (Q g) (P_cond g) x).toReal * μ g :=
      (pmf_summable_toReal _).mul_right (μ g)
    rw [hsY.tsum_sub hsμ, tsum_mul_right, hμ g, tsum_groupSamplePMF_toReal_eq_one, one_mul,
      sub_self]
  have hsum_pair (g₁ g₂ : G) : Summable fun ω : MultiGroupSample G Z ↦
      (multiGroupSamplePMF Q P_cond ω).toReal * ((Y g₁ (ω g₁) - μ g₁) * (Y g₂ (ω g₂) - μ g₂)) :=
    summable_pmf_toReal_mul (multiGroupSamplePMF Q P_cond) (C := C ^ 2) fun ω ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hY g₁ (ω g₁)) (hY g₂ (ω g₂)) (abs_nonneg _) hC0
  have hsum_inner (g₁ : G) : Summable fun ω : MultiGroupSample G Z ↦ ∑ g₂ : G,
      (multiGroupSamplePMF Q P_cond ω).toReal * ((Y g₁ (ω g₁) - μ g₁) * (Y g₂ (ω g₂) - μ g₂)) :=
    summable_sum fun g₂ _ ↦ hsum_pair g₁ g₂
  simp_rw [show ∀ ω : MultiGroupSample G Z, (multiGroupSamplePMF Q P_cond ω).toReal *
      (∑ g : G, Y g (ω g) - ∑ g : G, μ g) ^ 2 = ∑ g₁ : G, ∑ g₂ : G,
        (multiGroupSamplePMF Q P_cond ω).toReal * ((Y g₁ (ω g₁) - μ g₁) * (Y g₂ (ω g₂) - μ g₂))
    from fun ω ↦ by
      rw [← Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp_rw [Finset.mul_sum]]
  rw [Summable.tsum_finsetSum fun g₁ _ ↦ hsum_inner g₁]
  refine Finset.sum_congr rfl fun g₁ _ ↦ ?_
  rw [Summable.tsum_finsetSum fun g₂ _ ↦ hsum_pair g₁ g₂,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ g₁)]
  have hpair (g₂ : G) : (∑' ω : MultiGroupSample G Z,
      (multiGroupSamplePMF Q P_cond ω).toReal * ((Y g₁ (ω g₁) - μ g₁) * (Y g₂ (ω g₂) - μ g₂))) =
      if g₂ = g₁ then ∑' x, (groupSamplePMF (Q g₁) (P_cond g₁) x).toReal * (Y g₁ x - μ g₁) ^ 2
      else 0 := by
    let f : G → (Σ m : ℕ, Fin m → Z) → ℝ := fun g x ↦ if g = g₁ then
      (if g₂ = g₁ then (Y g₁ x - μ g₁) ^ 2 else Y g₁ x - μ g₁)
      else if g = g₂ then Y g₂ x - μ g₂ else 1
    have hf_bd : ∀ g x, |f g x| ≤ max 1 (max C (C ^ 2)) := fun g x ↦ by
      dsimp [f]; split_ifs
      · rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) (hY g₁ x) 2).trans
          ((le_max_right _ _).trans (le_max_right _ _))
      · exact (hY g₁ x).trans ((le_max_left _ _).trans (le_max_right _ _))
      · exact (hY g₂ x).trans ((le_max_left _ _).trans (le_max_right _ _))
      · rw [abs_one]; exact le_max_left _ _
    have hprod (φ : G → ℝ) (hφ : ∀ g, g ≠ g₁ → g ≠ g₂ → φ g = 1) :
        (∏ g : G, φ g) = if g₂ = g₁ then φ g₁ else φ g₁ * φ g₂ := by
      by_cases hg : g₂ = g₁
      · rw [ite_eq_left hg]
        exact Finset.prod_eq_single g₁ (fun g _ h ↦ hφ g h (hg ▸ h)) (by simp)
      · rw [ite_eq_right hg, ← Finset.prod_subset (Finset.subset_univ {g₁, g₂})
          fun g _ h ↦ hφ g (by aesop) (by aesop), Finset.prod_pair (Ne.symm hg)]
    simp_rw [show ∀ ω : MultiGroupSample G Z, (Y g₁ (ω g₁) - μ g₁) * (Y g₂ (ω g₂) - μ g₂) =
        ∏ g, f g (ω g) from fun ω ↦ (hprod (fun g ↦ f g (ω g)) fun g a b ↦
          by simp [f, a, b]).trans (by by_cases hg : g₂ = g₁ <;> simp [f, hg, sq]) |>.symm,
      tsum_multiGroupSamplePMF_prod Q P_cond f hf_bd]
    rw [hprod _ fun g a b ↦ by
      simp [f, a, b, tsum_groupSamplePMF_toReal_eq_one (Q g) (P_cond g)]]
    by_cases hg : g₂ = g₁ <;> simp [f, hg, h1 g₁]
  rw [hpair g₁, ite_eq_left rfl, Finset.sum_eq_zero fun g₂ hg₂ ↦ by
    rw [hpair g₂, ite_eq_right (Finset.ne_of_mem_erase hg₂)], add_zero]

/-- Threshold decision rule of Algorithm 1 (`alg:hypothesis_test`), returning `true` (`H₁`) iff
`cvarTestEstimator w p₁ p₂ L M z ≥ (1 - α) * ε ^ 2 / 2`. -/
noncomputable def cvarThresholdDecision {G Z : Type*} [Fintype G] (α ε : ℝ)
    (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (ω : MultiGroupSample G Z) : Bool :=
  decide ((1 - α) * ε ^ 2 / 2 ≤
    cvarTestEstimator w p₁ p₂ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2))

lemma cvarThresholdDecision_apply {G Z : Type*} [Fintype G] (α ε : ℝ)
    (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (ω : MultiGroupSample G Z) :
    cvarThresholdDecision α ε w p₁ p₂ L ω = decide ((1 - α) * ε ^ 2 / 2 ≤
      cvarTestEstimator w p₁ p₂ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2)) := by rfl

private lemma multiGroup_chebyshev_null_alt {G Z : Type*} [Fintype G] [Fintype Z]
    (Q : G → PMF ℕ) {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1) {P : PMF Z} {group : Z → G}
    (hg : ∀ g, 0 < groupMarginal P group g) (hp₁ : ∀ g, 0 < 1 - (Q g 0).toReal)
    (hp₂ : ∀ g, 0 < 1 - (Q g 0).toReal - (Q g 1).toReal) :
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
    ((∀ g : G, w g ≤ 1 - α) → cvarFairness α w P group L = 0 →
      (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = true
        then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
        (20 * ∑ g : G, w g ^ 2 / p₂ g + 80 * ∑ g : G, w g ^ 2 / p₁ g) /
          ((1 - α) ^ 2 * ε ^ 4)) ∧
    (0 ≤ α → ε ≤ cvarFairness α w P group L →
      (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = false
        then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
        (45 * ∑ g : G, w g ^ 2 / p₂ g + (405 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₁ g) /
          ((1 - α) ^ 2 * ε ^ 4)) := by
  intro p₁ p₂ P_cond
  have hvar (φ : ∀ m : ℕ, (Fin m → Z) → ℝ) (hφ_bd : ∀ m z, φ m z ∈ Set.Icc (0 : ℝ) 1)
      (p c : G → ℝ) (hp : ∀ g, 0 < p g) (hc_bd : ∀ g, c g ∈ Set.Icc (0 : ℝ) 1)
      (havg : ∀ g, ∑' x : Σ m : ℕ, Fin m → Z,
        (groupSamplePMF (Q g) (P_cond g) x).toReal * φ x.1 x.2 = c g * p g)
      (hv : ∀ g, ∑' x : Σ m : ℕ, Fin m → Z,
        (groupSamplePMF (Q g) (P_cond g) x).toReal * (φ x.1 x.2 - c g * p g) ^ 2 ≤
          (5 / 4 : ℝ) * p g) :
      ∑' ω : MultiGroupSample G Z, (multiGroupSamplePMF Q P_cond ω).toReal *
          ((∑ g : G, (w g / p g) * φ (ω g).1 (ω g).2) - ∑ g : G, w g * c g) ^ 2 ≤
        (5 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p g := by
    have hY_bd : ∀ g (x : Σ m : ℕ, Fin m → Z), |(w g / p g) * φ x.1 x.2 - w g * c g| ≤
        ∑ g' : G, w g' / p g' + ∑ g' : G, w g' := fun g x ↦ by
      have hdiv_nn : 0 ≤ w g / p g := div_nonneg (hw.nonneg g) (hp g).le
      have h1 : |(w g / p g) * φ x.1 x.2| ≤ ∑ g' : G, w g' / p g' := by
        rw [abs_mul, abs_of_nonneg hdiv_nn, abs_of_nonneg (hφ_bd x.1 x.2).1]
        exact ((mul_le_of_le_one_right hdiv_nn (hφ_bd x.1 x.2).2)).trans
          (Finset.single_le_sum (fun g' _ ↦ div_nonneg (hw.nonneg g') (hp g').le)
            (Finset.mem_univ g))
      have h2 : |w g * c g| ≤ ∑ g' : G, w g' := by
        rw [abs_mul, abs_of_nonneg (hw.nonneg g), abs_of_nonneg (hc_bd g).1]
        exact (mul_le_of_le_one_right (hw.nonneg g) (hc_bd g).2).trans
          (Finset.single_le_sum (fun g' _ ↦ hw.nonneg g') (Finset.mem_univ g))
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    rw [variance_sum_multiGroupSamplePMF Q P_cond (fun g x ↦ (w g / p g) * φ x.1 x.2)
      (fun g ↦ w g * c g) hY_bd fun g ↦ by
        simp_rw [mul_left_comm _ (w g / p g), tsum_mul_left, havg g]; field_simp [(hp g).ne'],
      Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ ↦ ?_; have hp_ne : p g ≠ 0 := (hp g).ne'
    simp_rw [show ∀ x : Σ m : ℕ, Fin m → Z, (groupSamplePMF (Q g) (P_cond g) x).toReal *
        ((w g / p g) * φ x.1 x.2 - w g * c g) ^ 2 = (w g / p g) ^ 2 *
          ((groupSamplePMF (Q g) (P_cond g) x).toReal * (φ x.1 x.2 - c g * p g) ^ 2)
      from fun _ ↦ by field_simp [hp_ne], tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (hv g) (sq_nonneg _)).trans_eq (by field_simp [hp_ne])
  have hcond_Icc : ∀ g : G, condGroupQoS P group L g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    rw [condGroupQoS_eq_sum_condGroupPMF (hg g)]
    exact ⟨Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg (L_mem_Icc hL z).1,
      (Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (L_mem_Icc hL z).2
        ENNReal.toReal_nonneg).trans_eq (by rw [Finset.sum_congr rfl fun _ _ ↦ mul_one _,
          (P_cond g).sum_toReal_eq_one])⟩
  have hv1 := hvar (secondOrderGroupEst L) (fun m z ↦ secondOrderGroupEst_mem_Icc hL m z)
    p₂ (fun g ↦ condGroupQoS P group L g ^ 2) hp₂
    (fun g ↦ ⟨sq_nonneg _, by nlinarith [(hcond_Icc g).1, (hcond_Icc g).2]⟩)
    (fun g ↦ by simpa [condGroupQoS_eq_sum_condGroupPMF (hg g)] using
      avg_secondOrderGroupEst (Q g) (P_cond g) hL)
    (fun g ↦ by simpa [condGroupQoS_eq_sum_condGroupPMF (hg g)] using
      var_secondOrderGroupEst (Q g) (P_cond g) hL)
  have hv2 := hvar (firstOrderGroupEst L) (fun m z ↦ firstOrderGroupEst_mem_Icc (L_mem_Icc hL) m z)
    p₁ (condGroupQoS P group L) hp₁ hcond_Icc
    (fun g ↦ by simpa [condGroupQoS_eq_sum_condGroupPMF (hg g)] using
      avg_firstOrderGroupEst (Q g) (P_cond g) L)
    (fun g ↦ by simpa [condGroupQoS_eq_sum_condGroupPMF (hg g)] using
      var_firstOrderGroupEst (Q g) (P_cond g) (L_mem_Icc hL))
  simp_rw [← secondOrderSumEst_def] at hv1
  simp_rw [← firstOrderSumEst_def, ← avgQualityOfService_def] at hv2
  have hF1_bd (ω : MultiGroupSample G Z) :
      |secondOrderSumEst w p₂ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2)| ≤ ∑ g : G, w g / p₂ g := by
    rw [secondOrderSumEst_def, abs_of_nonneg (Finset.sum_nonneg fun g _ ↦
      mul_nonneg (div_nonneg (hw.nonneg g) (hp₂ g).le)
        (secondOrderGroupEst_mem_Icc hL (ω g).1 (ω g).2).1)]
    exact Finset.sum_le_sum fun g _ ↦
      mul_le_of_le_one_right (div_nonneg (hw.nonneg g) (hp₂ g).le)
        (secondOrderGroupEst_mem_Icc hL (ω g).1 (ω g).2).2
  have hF2_nn (ω : MultiGroupSample G Z) : 0 ≤ firstOrderSumEst w p₁ L (fun g ↦ (ω g).1)
      (fun g ↦ (ω g).2) := by
    rw [firstOrderSumEst_def]
    exact Finset.sum_nonneg fun g _ ↦ mul_nonneg (div_nonneg (hw.nonneg g) (hp₁ g).le)
      (firstOrderGroupEst_mem_Icc (L_mem_Icc hL) (ω g).1 (ω g).2).1
  have hF2_bd (ω : MultiGroupSample G Z) :
      |firstOrderSumEst w p₁ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2)| ≤ ∑ g : G, w g / p₁ g := by
    rw [abs_of_nonneg (hF2_nn ω), firstOrderSumEst_def]
    exact Finset.sum_le_sum fun g _ ↦
      mul_le_of_le_one_right (div_nonneg (hw.nonneg g) (hp₁ g).le)
        (firstOrderGroupEst_mem_Icc (L_mem_Icc hL) (ω g).1 (ω g).2).2
  have hch := chebyshev_cvar_null_alt_tsum
    (fun ω ↦ (multiGroupSamplePMF Q P_cond ω).toReal) (fun _ ↦ ENNReal.toReal_nonneg)
    (pmf_summable_toReal _)
    (fun ω ↦ secondOrderSumEst w p₂ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2))
    (fun ω ↦ firstOrderSumEst w p₁ L (fun g ↦ (ω g).1) (fun g ↦ (ω g).2))
    hF1_bd hF2_bd hF2_nn hα hε hw hL hv1 hv2
  refine ⟨fun hw_le hcvar ↦ ?_, fun hα0 hcvar ↦ ?_⟩
  · simp_rw [cvarThresholdDecision_apply, decide_eq_true_eq, cvarTestEstimator_def]
    exact (hch.1 hw_le hcvar).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · simp_rw [cvarThresholdDecision_apply, decide_eq_false_iff_not, not_le, cvarTestEstimator_def]
    exact (hch.2 hα0 hcvar).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

private lemma div_add_le_general_upper {G : Type*} [Fintype G] {w p₁ p₂ : G → ℝ}
    (hp₁ : ∀ g, 0 < p₁ g) (hp₂ : ∀ g, 0 < p₂ g) {α ε C₁ C₂ : ℝ} (hC₁ : C₁ ≤ 64)
    (hC₂ : C₂ ≤ 128) :
    (C₁ * ∑ g : G, w g ^ 2 / p₂ g + C₂ * ∑ g : G, w g ^ 2 / p₁ g) / ((1 - α) ^ 2 * ε ^ 4) ≤
      ∑ g : G, 64 * w g ^ 2 / ((1 - α) ^ 2 * ε ^ 4 * p₂ g) +
        128 / ((1 - α) ^ 2 * ε ^ 4) * ∑ g : G, w g ^ 2 / p₁ g := by
  have h1 : 0 ≤ ∑ g, w g ^ 2 / p₂ g := Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _)
    (hp₂ g).le
  have h2 : 0 ≤ ∑ g, w g ^ 2 / p₁ g := Finset.sum_nonneg fun g _ ↦ div_nonneg (sq_nonneg _)
    (hp₁ g).le
  simp_rw [show ∀ g, 64 * w g ^ 2 / ((1 - α) ^ 2 * ε ^ 4 * p₂ g) =
      64 / ((1 - α) ^ 2 * ε ^ 4) * (w g ^ 2 / p₂ g) from fun g ↦ by rw [← div_div]; ring,
    ← Finset.mul_sum]
  rw [show 64 / ((1 - α) ^ 2 * ε ^ 4) * ∑ g, w g ^ 2 / p₂ g +
      128 / ((1 - α) ^ 2 * ε ^ 4) * ∑ g, w g ^ 2 / p₁ g =
    (64 * ∑ g, w g ^ 2 / p₂ g + 128 * ∑ g, w g ^ 2 / p₁ g) / ((1 - α) ^ 2 * ε ^ 4) by ring]
  exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)

/-- **Appendix C Lemma 9(a) (`lem:main_upper_general`, sharp constants)**: under
`cvarFairness α w P group L = 0` and `∀ g, w g ≤ 1 - α`, Algorithm 1 rejects `H₀` with probability
at most `(20 * ∑ w_g^2 / p₂_g + 80 * ∑ w_g^2 / p₁_g) / ((1 - α)^2 * ε^4)`. -/
theorem cvar_upper_general_null_sharp {G Z : Type*} [Fintype G] [Fintype Z]
    (Q : G → PMF ℕ) {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    (hw_le : ∀ g : G, w g ≤ 1 - α) {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    {P : PMF Z} {group : Z → G} (hg : ∀ g, 0 < groupMarginal P group g)
    (hp₁ : ∀ g, 0 < 1 - (Q g 0).toReal) (hp₂ : ∀ g, 0 < 1 - (Q g 0).toReal - (Q g 1).toReal)
    (hcvar : cvarFairness α w P group L = 0) :
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
    (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = true
      then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
      (20 * ∑ g : G, w g ^ 2 / p₂ g + 80 * ∑ g : G, w g ^ 2 / p₁ g) / ((1 - α) ^ 2 * ε ^ 4) :=
  (multiGroup_chebyshev_null_alt Q hα hε hw hL hg hp₁ hp₂).1 hw_le hcvar

/-- **Appendix C Lemma 9(a) (`lem:main_upper_general`, null hypothesis)**: paper-stated
`(64, 128)` bound under `cvarFairness α w P group L = 0` and `∀ g, w g ≤ 1 - α`. -/
theorem cvar_upper_general_null {G Z : Type*} [Fintype G] [Fintype Z]
    (Q : G → PMF ℕ) {α ε : ℝ} (hα : α < 1) (hε : 0 < ε) {w : G → ℝ} (hw : IsProbDist w)
    (hw_le : ∀ g : G, w g ≤ 1 - α) {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    {P : PMF Z} {group : Z → G} (hg : ∀ g, 0 < groupMarginal P group g)
    (hp₁ : ∀ g, 0 < 1 - (Q g 0).toReal) (hp₂ : ∀ g, 0 < 1 - (Q g 0).toReal - (Q g 1).toReal)
    (hcvar : cvarFairness α w P group L = 0) :
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
    (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = true
      then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
      ∑ g : G, 64 * w g ^ 2 / ((1 - α) ^ 2 * ε ^ 4 * p₂ g) +
        128 / ((1 - α) ^ 2 * ε ^ 4) * ∑ g : G, w g ^ 2 / p₁ g :=
  (cvar_upper_general_null_sharp Q hα hε hw hw_le hL hg hp₁ hp₂ hcvar).trans
    (div_add_le_general_upper hp₁ hp₂ (by norm_num) (by norm_num))

/-- **Appendix C Lemma 9(b) (`lem:main_upper_general`, sharp constants)**: under `0 ≤ α < 1` and
`ε ≤ cvarFairness α w P group L`, Algorithm 1 fails to reject `H₀` with probability at most
`(45 * ∑ w_g^2 / p₂_g + (405 / 4) * ∑ w_g^2 / p₁_g) / ((1 - α)^2 * ε^4)`. -/
theorem cvar_upper_general_alt_sharp {G Z : Type*} [Fintype G] [Fintype Z]
    (Q : G → PMF ℕ) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w : G → ℝ} (hw : IsProbDist w) {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    {P : PMF Z} {group : Z → G} (hg : ∀ g, 0 < groupMarginal P group g)
    (hp₁ : ∀ g, 0 < 1 - (Q g 0).toReal) (hp₂ : ∀ g, 0 < 1 - (Q g 0).toReal - (Q g 1).toReal)
    (hcvar : ε ≤ cvarFairness α w P group L) :
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
    (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = false
      then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
      (45 * ∑ g : G, w g ^ 2 / p₂ g + (405 / 4 : ℝ) * ∑ g : G, w g ^ 2 / p₁ g) /
        ((1 - α) ^ 2 * ε ^ 4) :=
  (multiGroup_chebyshev_null_alt Q hα1 hε hw hL hg hp₁ hp₂).2 hα0 hcvar

/-- **Appendix C Lemma 9(b) (`lem:main_upper_general`, alternative hypothesis)**: paper-stated
`(64, 128)` bound under `0 ≤ α < 1` and `ε ≤ cvarFairness α w P group L`. -/
theorem cvar_upper_general_alt {G Z : Type*} [Fintype G] [Fintype Z]
    (Q : G → PMF ℕ) {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hε : 0 < ε)
    {w : G → ℝ} (hw : IsProbDist w) {L : Z → ℝ} (hL : ∀ z, L z = 0 ∨ L z = 1)
    {P : PMF Z} {group : Z → G} (hg : ∀ g, 0 < groupMarginal P group g)
    (hp₁ : ∀ g, 0 < 1 - (Q g 0).toReal) (hp₂ : ∀ g, 0 < 1 - (Q g 0).toReal - (Q g 1).toReal)
    (hcvar : ε ≤ cvarFairness α w P group L) :
    let p₁ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal
    let p₂ : G → ℝ := fun g ↦ 1 - (Q g 0).toReal - (Q g 1).toReal
    let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
    (∑' ω : MultiGroupSample G Z, if cvarThresholdDecision α ε w p₁ p₂ L ω = false
      then (multiGroupSamplePMF Q P_cond ω).toReal else 0) ≤
      ∑ g : G, 64 * w g ^ 2 / ((1 - α) ^ 2 * ε ^ 4 * p₂ g) +
        128 / ((1 - α) ^ 2 * ε ^ 4) * ∑ g : G, w g ^ 2 / p₁ g :=
  (cvar_upper_general_alt_sharp Q hα0 hα1 hε hw hL hg hp₁ hp₂ hcvar).trans
    (div_add_le_general_upper hp₁ hp₂ (by norm_num) (by norm_num))

end MultiGroupSamplingAndLemma9

end Papers.arxiv_2312_03867
