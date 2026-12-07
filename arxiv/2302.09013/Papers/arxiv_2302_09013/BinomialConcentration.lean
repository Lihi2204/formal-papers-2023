module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.Hypergrid
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binomial Concentration and Weighted Log-Ratio Bounds

Moment generating function, complement symmetry, multiplicative Chernoff tail bounds, central
binomial band estimates, and weighted log-ratio lower bounds for the $\sigma$-Bernoulli subset
distribution $\mathcal{S}_\sigma$ (`bernoulliSubsetPMF`), supporting the reductions of
Xi Chen and Cassandra Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2302_09013.expectPMF_bernoulliSubsetPMF_exp_card`,
  `Papers.arxiv_2302_09013.map_compl_bernoulliSubsetPMF`,
  `Papers.arxiv_2302_09013.expectPMF_bernoulliSubsetPMF_comp_card`
- `Papers.arxiv_2302_09013.probEvent_bernoulliSubsetPMF_card_ge_two_mul_le`,
  `Papers.arxiv_2302_09013.probEvent_bernoulliSubsetPMF_card_ge_three_halves_le`,
  `Papers.arxiv_2302_09013.probEvent_bernoulliSubsetPMF_card_le_half_le`
- `Papers.arxiv_2302_09013.bernoulliBand`,
  `Papers.arxiv_2302_09013.bernoulliBand_def`,
  `Papers.arxiv_2302_09013.mem_bernoulliBand`,
  `Papers.arxiv_2302_09013.probEvent_bernoulliSubsetPMF_card_not_mem_bernoulliBand_le`,
  `Papers.arxiv_2302_09013.probEvent_bernoulliSubsetPMF_not_mem_bernoulliBand_le`,
  `Papers.arxiv_2302_09013.sum_bernoulliBand_mul_ge`,
  `Papers.arxiv_2302_09013.bernoulliBand_weight_succ_ge`
- `Papers.arxiv_2302_09013.weighted_div_log_pow_ge`

## Source correspondence

- Section 6 (`main.tex:1553-1573`, Theorem 1.5 and Theorem 1.1 concentration helpers):
  `bernoulliBand`, `probEvent_bernoulliSubsetPMF_not_mem_bernoulliBand_le`,
  `sum_bernoulliBand_mul_ge`, `bernoulliBand_weight_succ_ge`, `weighted_div_log_pow_ge`.

## Formalization Notes

None in this module; the logarithmic denominator in `weighted_div_log_pow_ge` uses
`Real.log (K / f t) + 1` with `1 ≤ K` to avoid the `Real.log 1 = 0` singularity at `f t = 1`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. MGF, complement symmetry, and cardinality decomposition -/

section MGFAndSymmetry

/-- Moment generating function of the subset size $|S|$ under the $\sigma$-Bernoulli subset
distribution $\mathcal{S}_\sigma$. -/
lemma expectPMF_bernoulliSubsetPMF_exp_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (τ : ℝ) :
    expectPMF (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) (fun S ↦ Real.exp (τ * (S.card : ℝ))) =
      (1 + σ * (Real.exp τ - 1)) ^ Fintype.card ι := by
  have hprod : ∏ _i : ι, (σ * Real.exp τ + (1 - σ)) =
      (1 + σ * (Real.exp τ - 1)) ^ Fintype.card ι := by
    rw [Finset.prod_const, Finset.card_univ]
    congr 1
    ring
  rw [← hprod, Finset.prod_add, expectPMF_def]
  have hpow : (univ : Finset ι).powerset = univ := by
    ext S; simp
  rw [hpow]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [toProbDist_bernoulliSubsetPMF hσ0 hσ1 S]
  simp only [Finset.prod_const, Finset.sdiff_eq_inter_compl, Finset.univ_inter]
  rw [mul_pow, ← Real.exp_nat_mul, mul_comm (S.card : ℝ) τ]
  ring

/-- Taking complements pushes the $\sigma$-Bernoulli subset distribution forward to the
$(1 - \sigma)$-Bernoulli subset distribution. -/
lemma map_compl_bernoulliSubsetPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1).map compl =
      bernoulliSubsetPMF (1 - σ) (sub_nonneg.mpr hσ1) (sub_le_self 1 hσ0) := by
  apply (probDistEquivPMF _).symm.injective
  ext S
  simp only [probDistEquivPMF_symm_apply]
  rw [toProbDist_map, toProbDist_bernoulliSubsetPMF (sub_nonneg.mpr hσ1) (sub_le_self 1 hσ0) S]
  have hfilt : univ.filter (fun T : Finset ι ↦ Tᶜ = S) = {Sᶜ} := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ by rw [← h, compl_compl], fun h ↦ by rw [h, compl_compl]⟩
  rw [hfilt, Finset.sum_singleton, toProbDist_bernoulliSubsetPMF hσ0 hσ1 Sᶜ, compl_compl,
    sub_sub_cancel, mul_comm]

/-- Expectation of any cardinality-dependent function under $\mathcal{S}_\sigma$ as a binomial
sum. -/
lemma expectPMF_bernoulliSubsetPMF_comp_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (g : ℕ → ℝ) :
    expectPMF (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) (fun S ↦ g S.card) =
      ∑ k : Fin (Fintype.card ι + 1),
        ((Fintype.card ι).choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (Fintype.card ι - k.1) * g k.1 := by
  rw [expectPMF_bernoulliSubsetPMF_eq_sum_card hσ0 hσ1]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hk : k.1 ≤ Fintype.card ι := Nat.le_of_lt_succ k.2
  rw [← expectPMF_const (uniformSubsetPMF k.1 hk) (g k.1), expectPMF_def, expectPMF_def]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [toProbDist_uniformSubsetPMF hk S]
  split_ifs with hcard
  · rw [hcard]
  · simp

end MGFAndSymmetry

/-! ### 2. Multiplicative Chernoff tail bounds -/

section ChernoffBounds

private lemma probEvent_bernoulliSubsetPMF_chernoff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (E : Finset (Finset ι)) (τ c : ℝ)
    (hE : ∀ S ∈ E, τ * c ≤ τ * (S.card : ℝ)) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) E ≤
      Real.exp (σ * (Fintype.card ι : ℝ) * (Real.exp τ - 1) - τ * c) := by
  set p := bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1
  have hbase_nonneg : 0 ≤ 1 + σ * (Real.exp τ - 1) := by
    have h1 : 1 + σ * (Real.exp τ - 1) = (1 - σ) + σ * Real.exp τ := by ring
    rw [h1]
    exact add_nonneg (sub_nonneg.mpr hσ1) (mul_nonneg hσ0 (Real.exp_pos τ).le)
  have hmgf_le : expectPMF p (fun S ↦ Real.exp (τ * (S.card : ℝ))) ≤
      Real.exp (σ * (Fintype.card ι : ℝ) * (Real.exp τ - 1)) := by
    rw [expectPMF_bernoulliSubsetPMF_exp_card hσ0 hσ1 τ]
    have h1 : 1 + σ * (Real.exp τ - 1) ≤ Real.exp (σ * (Real.exp τ - 1)) := by
      linarith [Real.add_one_le_exp (σ * (Real.exp τ - 1))]
    calc (1 + σ * (Real.exp τ - 1)) ^ Fintype.card ι
        ≤ (Real.exp (σ * (Real.exp τ - 1))) ^ Fintype.card ι :=
          pow_le_pow_left₀ hbase_nonneg h1 _
      _ = Real.exp ((Fintype.card ι : ℝ) * (σ * (Real.exp τ - 1))) :=
          (Real.exp_nat_mul _ _).symm
      _ = Real.exp (σ * (Fintype.card ι : ℝ) * (Real.exp τ - 1)) := by
          congr 1; ring
  have hmarkov : Real.exp (τ * c) * probEvent p E ≤
      expectPMF p (fun S ↦ Real.exp (τ * (S.card : ℝ))) := by
    rw [probEvent_def, expectPMF_def, Finset.mul_sum]
    calc ∑ S ∈ E, Real.exp (τ * c) * p.toProbDist S
        ≤ ∑ S ∈ E, p.toProbDist S * Real.exp (τ * (S.card : ℝ)) := by
          refine Finset.sum_le_sum fun S hS ↦ ?_
          rw [mul_comm (Real.exp (τ * c))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hE S hS)) (p.toProbDist_nonneg S)
      _ ≤ ∑ S : Finset ι, p.toProbDist S * Real.exp (τ * (S.card : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun S ↦
            mul_nonneg (p.toProbDist_nonneg S) (Real.exp_pos _).le
  have hcomb : Real.exp (τ * c) * probEvent p E ≤
      Real.exp (σ * (Fintype.card ι : ℝ) * (Real.exp τ - 1)) :=
    hmarkov.trans hmgf_le
  rw [Real.exp_sub]
  exact (le_div_iff₀ (Real.exp_pos (τ * c))).mpr (by rwa [mul_comm])

private lemma one_third_le_two_mul_log_two_sub_one : (1 / 3 : ℝ) ≤ 2 * Real.log 2 - 1 := by
  have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp2 : Real.exp 2 < (2 : ℝ) ^ 3 := by
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    rw [h2]
    nlinarith [Real.exp_pos 1]
  have hlog : (2 : ℝ) ≤ 3 * Real.log 2 := by
    have h := Real.log_le_log (Real.exp_pos 2) hexp2.le
    rw [Real.log_exp, Real.log_pow] at h
    simpa using h
  linarith

private lemma exp_one_third_le_seven_fifths : Real.exp (1 / 3 : ℝ) ≤ 7 / 5 := by
  have hexp1 : Real.exp 1 < (7 / 5 : ℝ) ^ 3 :=
    lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hpow : (Real.exp (1 / 3 : ℝ)) ^ 3 ≤ (7 / 5 : ℝ) ^ 3 := by
    rw [← Real.exp_nat_mul]
    have harg : (3 : ℕ) * (1 / 3 : ℝ) = 1 := by norm_num
    rw [harg]
    exact hexp1.le
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow

private lemma log_two_le_four_fifths : Real.log 2 ≤ 4 / 5 := by
  have hexp1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hpow : (2 : ℝ) ^ 5 ≤ Real.exp 4 := by
    have h4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h4]
    have h1 : (2 : ℝ) ^ 5 ≤ (2.7 : ℝ) ^ 4 := by norm_num
    have h2 : (2.7 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hexp1.le 4
    exact h1.trans h2
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

/-- Upper multiplicative Chernoff bound for $|S| \ge 2 \sigma |\iota|$ under
$\mathcal{S}_\sigma$. -/
lemma probEvent_bernoulliSubsetPMF_card_ge_two_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (univ.filter fun S ↦ 2 * σ * (Fintype.card ι : ℝ) ≤ (S.card : ℝ)) ≤
      Real.exp (-σ * (Fintype.card ι : ℝ) / 3) := by
  have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hch := probEvent_bernoulliSubsetPMF_chernoff (ι := ι) hσ0 hσ1
    (univ.filter fun S ↦ 2 * σ * (Fintype.card ι : ℝ) ≤ (S.card : ℝ))
    (Real.log 2) (2 * σ * (Fintype.card ι : ℝ)) fun S hS ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 hlog2_nonneg
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_log (by norm_num)]
  have hμ : 0 ≤ σ * (Fintype.card ι : ℝ) := mul_nonneg hσ0 (Nat.cast_nonneg _)
  have hc := one_third_le_two_mul_log_two_sub_one
  nlinarith

/-- Upper multiplicative Chernoff bound for $|S| \ge \frac{3}{2} \sigma |\iota|$ under
$\mathcal{S}_\sigma$. -/
lemma probEvent_bernoulliSubsetPMF_card_ge_three_halves_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (univ.filter fun S ↦ (3 / 2 : ℝ) * σ * (Fintype.card ι : ℝ) ≤ (S.card : ℝ)) ≤
      Real.exp (-σ * (Fintype.card ι : ℝ) / 10) := by
  have hch := probEvent_bernoulliSubsetPMF_chernoff (ι := ι) hσ0 hσ1
    (univ.filter fun S ↦ (3 / 2 : ℝ) * σ * (Fintype.card ι : ℝ) ≤ (S.card : ℝ))
    (1 / 3 : ℝ) ((3 / 2 : ℝ) * σ * (Fintype.card ι : ℝ)) fun S hS ↦
      mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hS).2 (by norm_num)
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  have hμ : 0 ≤ σ * (Fintype.card ι : ℝ) := mul_nonneg hσ0 (Nat.cast_nonneg _)
  have hc := exp_one_third_le_seven_fifths
  nlinarith

/-- Lower multiplicative Chernoff bound for $|S| \le \frac{1}{2} \sigma |\iota|$ under
$\mathcal{S}_\sigma$. -/
lemma probEvent_bernoulliSubsetPMF_card_le_half_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (univ.filter fun S ↦ (S.card : ℝ) ≤ (1 / 2 : ℝ) * σ * (Fintype.card ι : ℝ)) ≤
      Real.exp (-σ * (Fintype.card ι : ℝ) / 10) := by
  have hτ_nonpos : -Real.log 2 ≤ 0 := neg_nonpos.mpr (Real.log_nonneg (by norm_num))
  have hch := probEvent_bernoulliSubsetPMF_chernoff (ι := ι) hσ0 hσ1
    (univ.filter fun S ↦ (S.card : ℝ) ≤ (1 / 2 : ℝ) * σ * (Fintype.card ι : ℝ))
    (-Real.log 2) ((1 / 2 : ℝ) * σ * (Fintype.card ι : ℝ)) fun S hS ↦
      mul_le_mul_of_nonpos_left (Finset.mem_filter.mp hS).2 hτ_nonpos
  refine hch.trans (Real.exp_le_exp.mpr ?_)
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  have hμ : 0 ≤ σ * (Fintype.card ι : ℝ) := mul_nonneg hσ0 (Nat.cast_nonneg _)
  have hc := log_two_le_four_fifths
  nlinarith

end ChernoffBounds

/-! ### 3. Central binomial band and adjacent weight ratio -/

section BernoulliBand

/-- Central cardinality band around $\sigma n$ of half-width $\frac{1}{2} \min(\sigma, 1 - \sigma)
n$, intersected with $\{1, \dots, n - 1\}$. -/
noncomputable def bernoulliBand (n : ℕ) (σ : ℝ) : Finset ℕ :=
  (Finset.Icc 1 (n - 1)).filter fun t : ℕ ↦
    (σ - min σ (1 - σ) / 2) * (n : ℝ) ≤ (t : ℝ) ∧
      (t : ℝ) ≤ (σ + min σ (1 - σ) / 2) * (n : ℝ)

lemma bernoulliBand_def (n : ℕ) (σ : ℝ) :
    bernoulliBand n σ =
      (Finset.Icc 1 (n - 1)).filter fun t : ℕ ↦
        (σ - min σ (1 - σ) / 2) * (n : ℝ) ≤ (t : ℝ) ∧
          (t : ℝ) ≤ (σ + min σ (1 - σ) / 2) * (n : ℝ) := by rfl

@[simp, grind =]
lemma mem_bernoulliBand {n : ℕ} {σ : ℝ} {t : ℕ} :
    t ∈ bernoulliBand n σ ↔
      1 ≤ t ∧ t ≤ n - 1 ∧
        (σ - min σ (1 - σ) / 2) * (n : ℝ) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (σ + min σ (1 - σ) / 2) * (n : ℝ) := by
  rw [bernoulliBand_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

private lemma probEvent_bernoulliSubsetPMF_compl_filter {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (P : Finset ι → Prop) [DecidablePred P]
    [DecidablePred fun S : Finset ι ↦ P Sᶜ] :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1) (univ.filter fun S ↦ P Sᶜ) =
      probEvent (bernoulliSubsetPMF (ι := ι) (1 - σ) (sub_nonneg.mpr hσ1) (sub_le_self 1 hσ0))
        (univ.filter P) := by
  rw [probEvent_eq_expectPMF, probEvent_eq_expectPMF, ← map_compl_bernoulliSubsetPMF hσ0 hσ1,
    expectPMF_map]
  congr 1
  ext S
  simp

private lemma probEvent_subset_union_le {α : Type*} [DecidableEq α] (p : PMF α)
    {E E₁ E₂ : Finset α} (hsub : E ⊆ E₁ ∪ E₂) :
    probEvent p E ≤ probEvent p E₁ + probEvent p E₂ := by
  rw [probEvent_def, probEvent_def, probEvent_def]
  have h1 : ∑ x ∈ E, p.toProbDist x ≤ ∑ x ∈ E₁ ∪ E₂, p.toProbDist x :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ p.toProbDist_nonneg x
  have h2 := Finset.sum_union_inter (s₁ := E₁) (s₂ := E₂) (f := p.toProbDist)
  have h3 : 0 ≤ ∑ x ∈ E₁ ∩ E₂, p.toProbDist x :=
    Finset.sum_nonneg fun x _ ↦ p.toProbDist_nonneg x
  linarith

/-- Tail bound on `bernoulliSubsetPMF` landing outside `bernoulliBand`. -/
lemma probEvent_bernoulliSubsetPMF_card_not_mem_bernoulliBand_le {ι : Type*} [Fintype ι]
    [DecidableEq ι] {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlo : 5 ≤ σ * (Fintype.card ι : ℝ))
    (hhi : σ * (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) - 5) :
    probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (univ.filter fun S ↦ S.card ∉ bernoulliBand (Fintype.card ι) σ) ≤
      2 * Real.exp (-min σ (1 - σ) * (Fintype.card ι : ℝ) / 10) := by
  set n := Fintype.card ι
  set m := min σ (1 - σ)
  set p := bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by linarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hsub1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hnot_mem : ∀ S : Finset ι, S.card ∉ bernoulliBand n σ →
      (S.card : ℝ) ≤ (σ - m / 2) * (n : ℝ) ∨ (σ + m / 2) * (n : ℝ) ≤ (S.card : ℝ) := by
    intro S hS
    by_contra h
    push Not at h
    rcases h with ⟨h1, h2⟩
    have hmσ : m ≤ σ := min_le_left σ (1 - σ)
    have hm1σ : m ≤ 1 - σ := min_le_right σ (1 - σ)
    have hcard_ge1 : (1 : ℝ) ≤ (S.card : ℝ) := by
      have : (1 / 2 : ℝ) * σ * (n : ℝ) ≤ (σ - m / 2) * (n : ℝ) := by nlinarith
      linarith
    have hcard_le : (S.card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [hsub1]
      have : (σ + m / 2) * (n : ℝ) ≤ (n : ℝ) - (1 / 2 : ℝ) * (1 - σ) * (n : ℝ) := by nlinarith
      linarith
    have hmem : S.card ∈ bernoulliBand n σ := by
      rw [mem_bernoulliBand]
      exact ⟨by exact_mod_cast hcard_ge1, by exact_mod_cast hcard_le, h1.le, h2.le⟩
    exact hS hmem
  by_cases hle : σ ≤ 1 - σ
  · have hm : m = σ := min_eq_left hle
    set E₁ := univ.filter fun S : Finset ι ↦ (S.card : ℝ) ≤ (1 / 2 : ℝ) * σ * (n : ℝ)
    set E₂ := univ.filter fun S : Finset ι ↦ (3 / 2 : ℝ) * σ * (n : ℝ) ≤ (S.card : ℝ)
    have hsub : (univ.filter fun S : Finset ι ↦ S.card ∉ bernoulliBand n σ) ⊆ E₁ ∪ E₂ := by
      intro S hS
      rw [Finset.mem_union]
      rcases hnot_mem S (Finset.mem_filter.mp hS).2 with h1 | h2
      · left; rw [Finset.mem_filter]; exact ⟨mem_univ _, by rw [hm] at h1; linarith⟩
      · right; rw [Finset.mem_filter]; exact ⟨mem_univ _, by rw [hm] at h2; linarith⟩
    have hle_union := probEvent_subset_union_le p hsub
    have h1 := probEvent_bernoulliSubsetPMF_card_le_half_le (ι := ι) hσ0 hσ1
    have h2 := probEvent_bernoulliSubsetPMF_card_ge_three_halves_le (ι := ι) hσ0 hσ1
    rw [hm]
    linarith
  · push Not at hle
    have hm : m = 1 - σ := min_eq_right hle.le
    set E₁ := univ.filter fun S : Finset ι ↦
      (3 / 2 : ℝ) * (1 - σ) * (n : ℝ) ≤ (Sᶜ.card : ℝ)
    set E₂ := univ.filter fun S : Finset ι ↦
      (Sᶜ.card : ℝ) ≤ (1 / 2 : ℝ) * (1 - σ) * (n : ℝ)
    have hsub : (univ.filter fun S : Finset ι ↦ S.card ∉ bernoulliBand n σ) ⊆ E₁ ∪ E₂ := by
      intro S hS
      have hcompl : (Sᶜ.card : ℝ) = (n : ℝ) - (S.card : ℝ) := by
        rw [Finset.card_compl, Nat.cast_sub S.card_le_univ]
      rw [Finset.mem_union]
      rcases hnot_mem S (Finset.mem_filter.mp hS).2 with h1 | h2
      · left; rw [Finset.mem_filter]; exact ⟨mem_univ _, by rw [hm] at h1; linarith⟩
      · right; rw [Finset.mem_filter]; exact ⟨mem_univ _, by rw [hm] at h2; linarith⟩
    have hle_union := probEvent_subset_union_le p hsub
    have hE₁ : probEvent p E₁ ≤ Real.exp (-(1 - σ) * (n : ℝ) / 10) := by
      rw [probEvent_bernoulliSubsetPMF_compl_filter hσ0 hσ1
        (fun T : Finset ι ↦ (3 / 2 : ℝ) * (1 - σ) * (n : ℝ) ≤ (T.card : ℝ))]
      exact probEvent_bernoulliSubsetPMF_card_ge_three_halves_le (ι := ι)
        (sub_nonneg.mpr hσ1) (sub_le_self 1 hσ0)
    have hE₂ : probEvent p E₂ ≤ Real.exp (-(1 - σ) * (n : ℝ) / 10) := by
      rw [probEvent_bernoulliSubsetPMF_compl_filter hσ0 hσ1
        (fun T : Finset ι ↦ (T.card : ℝ) ≤ (1 / 2 : ℝ) * (1 - σ) * (n : ℝ))]
      exact probEvent_bernoulliSubsetPMF_card_le_half_le (ι := ι)
        (sub_nonneg.mpr hσ1) (sub_le_self 1 hσ0)
    rw [hm]
    linarith

private lemma sum_bernoulliBand_eq_fin_filter (n : ℕ) (σ : ℝ) (f : ℕ → ℝ) :
    ∑ t ∈ bernoulliBand n σ, ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)) * f t =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ),
        ((n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1)) * f k.1 := by
  refine Finset.sum_bij (fun t ht ↦ ⟨t, by have := (mem_bernoulliBand.mp ht).2.1; omega⟩)
    ?_ ?_ ?_ ?_
  · intro t ht
    exact Finset.mem_filter.mpr ⟨mem_univ _, ht⟩
  · intro t₁ _ t₂ _ h
    exact congrArg Fin.val h
  · intro k hk
    exact ⟨k.1, (Finset.mem_filter.mp hk).2, Fin.ext rfl⟩
  · intro t _; rfl

/-- Binomial probability mass outside `bernoulliBand (Fintype.card ι) σ` is at most
$2 \exp(-\min(\sigma, 1 - \sigma) |\iota| / 10)$. -/
lemma probEvent_bernoulliSubsetPMF_not_mem_bernoulliBand_le {ι : Type*} [Fintype ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlo : 5 ≤ σ * (Fintype.card ι : ℝ))
    (hhi : σ * (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) - 5) :
    1 - ∑ t ∈ bernoulliBand (Fintype.card ι) σ,
        ((Fintype.card ι).choose t : ℝ) * σ ^ t * (1 - σ) ^ (Fintype.card ι - t) ≤
      2 * Real.exp (-min σ (1 - σ) * (Fintype.card ι : ℝ) / 10) := by
  classical
  set n := Fintype.card ι
  have hsum_one : ∑ k : Fin (n + 1),
      ((n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1)) = 1 := by
    have h := expectPMF_bernoulliSubsetPMF_comp_card (ι := ι) hσ0 hσ1 (fun _ ↦ (1 : ℝ))
    simpa [expectPMF_const] using h.symm
  have hband : ∑ t ∈ bernoulliBand n σ,
      ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)) =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ),
        ((n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1)) := by
    simpa using sum_bernoulliBand_eq_fin_filter n σ (fun _ ↦ 1)
  have hprob : probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
      (univ.filter fun S ↦ S.card ∉ bernoulliBand n σ) =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∉ bernoulliBand n σ),
        ((n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1)) := by
    rw [probEvent_eq_expectPMF]
    have h := expectPMF_bernoulliSubsetPMF_comp_card (ι := ι) hσ0 hσ1
      (fun t ↦ if t ∉ bernoulliBand n σ then (1 : ℝ) else 0)
    have h' : expectPMF (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (fun S ↦ if S ∈ univ.filter (fun S : Finset ι ↦ S.card ∉ bernoulliBand n σ)
          then (1 : ℝ) else 0) =
        expectPMF (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
          (fun S ↦ if S.card ∉ bernoulliBand n σ then (1 : ℝ) else 0) := by
      congr 1; ext S; simp
    rw [h', h, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp [n]
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n + 1))))
    (p := fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ)
    (f := fun k : Fin (n + 1) ↦ (n.choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (n - k.1))
  have hdiff : 1 - ∑ t ∈ bernoulliBand n σ,
      ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)) =
      probEvent (bernoulliSubsetPMF (ι := ι) σ hσ0 hσ1)
        (univ.filter fun S ↦ S.card ∉ bernoulliBand n σ) := by
    rw [hband, hprob]
    linarith
  rw [hdiff]
  exact probEvent_bernoulliSubsetPMF_card_not_mem_bernoulliBand_le hσ0 hσ1 hlo hhi

/-- Restricting a binomial expectation of a bounded function `f t ≤ 1` to `bernoulliBand` loses at
most $2 \exp(-\min(\sigma, 1 - \sigma) |\iota| / 10)$. -/
lemma sum_bernoulliBand_mul_ge {ι : Type*} [Fintype ι]
    {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hlo : 5 ≤ σ * (Fintype.card ι : ℝ))
    (hhi : σ * (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) - 5)
    (f : ℕ → ℝ) (hf : ∀ t, f t ≤ 1) :
    (∑ k : Fin (Fintype.card ι + 1),
        ((Fintype.card ι).choose k.1 : ℝ) * σ ^ k.1 * (1 - σ) ^ (Fintype.card ι - k.1) * f k.1) -
      2 * Real.exp (-min σ (1 - σ) * (Fintype.card ι : ℝ) / 10) ≤
      ∑ t ∈ bernoulliBand (Fintype.card ι) σ,
        ((Fintype.card ι).choose t : ℝ) * σ ^ t * (1 - σ) ^ (Fintype.card ι - t) * f t := by
  classical
  set n := Fintype.card ι
  set w : ℕ → ℝ := fun t ↦ (n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hσ0 _))
      (pow_nonneg (sub_nonneg.mpr hσ1) _)
  have hsum_one : ∑ k : Fin (n + 1), w k.1 = 1 := by
    have h := expectPMF_bernoulliSubsetPMF_comp_card (ι := ι) hσ0 hσ1 (fun _ ↦ (1 : ℝ))
    simpa [w, expectPMF_const] using h.symm
  have hsplit_f := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n + 1))))
    (p := fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ) (f := fun k ↦ w k.1 * f k.1)
  have hsplit_w := Finset.sum_filter_add_sum_filter_not (s := (univ : Finset (Fin (n + 1))))
    (p := fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ) (f := fun k ↦ w k.1)
  have hband_f : ∑ t ∈ bernoulliBand n σ, w t * f t =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ), w k.1 * f k.1 :=
    sum_bernoulliBand_eq_fin_filter n σ f
  have hband_w : ∑ t ∈ bernoulliBand n σ, w t =
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∈ bernoulliBand n σ), w k.1 := by
    simpa using sum_bernoulliBand_eq_fin_filter n σ (fun _ ↦ 1)
  have htail_le : ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∉ bernoulliBand n σ), w k.1 * f k.1 ≤
      ∑ k ∈ univ.filter (fun k : Fin (n + 1) ↦ k.1 ∉ bernoulliBand n σ), w k.1 :=
    Finset.sum_le_sum fun k _ ↦ by
      simpa using mul_le_mul_of_nonneg_left (hf k.1) (hw_nonneg k.1)
  have htail_bound := probEvent_bernoulliSubsetPMF_not_mem_bernoulliBand_le (ι := ι) hσ0 hσ1 hlo hhi
  linarith

/-- Adjacent binomial weight comparison inside `bernoulliBand n σ`: shifting $t \mapsto t + 1$
preserves $t + 1 \le n$ and loses at most a constant factor $5/17$. -/
lemma bernoulliBand_weight_succ_ge {n t : ℕ} {σ : ℝ}
    (hlo : 5 ≤ σ * (n : ℝ)) (hhi : σ * (n : ℝ) ≤ (n : ℝ) - 5)
    (ht : t ∈ bernoulliBand n σ) :
    t + 1 ≤ n ∧
      (5 / 17 : ℝ) * ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t)) ≤
        (n.choose (t + 1) : ℝ) * σ ^ (t + 1) * (1 - σ) ^ (n - (t + 1)) := by
  have hn10 : (10 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hσ0 : 0 ≤ σ := by nlinarith
  have h1σ0 : 0 ≤ 1 - σ := by nlinarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  rcases mem_bernoulliBand.mp ht with ⟨_, ht_le, _, ht_upper⟩
  have hsucc_le : t + 1 ≤ n := by omega
  refine ⟨hsucc_le, ?_⟩
  have hchoose_nat : (t + 1) * n.choose (t + 1) = n.choose t * (n - t) := by
    rw [mul_comm, Nat.choose_succ_right_eq]
  have hchoose : ((t : ℝ) + 1) * (n.choose (t + 1) : ℝ) =
      (n.choose t : ℝ) * ((n : ℝ) - (t : ℝ)) := by
    have hcast : (((t + 1) * n.choose (t + 1) : ℕ) : ℝ) = ((n.choose t * (n - t) : ℕ) : ℝ) := by
      exact_mod_cast hchoose_nat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (le_trans (Nat.le_succ t) hsucc_le)] at hcast
    exact hcast
  have hsub_succ : n - t = (n - (t + 1)) + 1 := by omega
  have hpow_1σ : (1 - σ) ^ (n - t) = (1 - σ) ^ (n - (t + 1)) * (1 - σ) := by
    rw [hsub_succ, pow_succ]
  have hpow_σ : σ ^ (t + 1) = σ ^ t * σ := pow_succ σ t
  have hcommon_nonneg : 0 ≤ (n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - (t + 1)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hσ0 _)) (pow_nonneg h1σ0 _)
  have hmσ : min σ (1 - σ) ≤ σ := min_le_left σ (1 - σ)
  have hm1σ : min σ (1 - σ) ≤ 1 - σ := min_le_right σ (1 - σ)
  have ht1_le : (t : ℝ) + 1 ≤ (17 / 10 : ℝ) * σ * (n : ℝ) := by
    have h1 : (σ + min σ (1 - σ) / 2) * (n : ℝ) ≤ (3 / 2 : ℝ) * σ * (n : ℝ) := by nlinarith
    linarith
  have hnt_ge : (1 / 2 : ℝ) * (1 - σ) * (n : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
    have h1 : (σ + min σ (1 - σ) / 2) * (n : ℝ) ≤
        (n : ℝ) - (1 / 2 : ℝ) * (1 - σ) * (n : ℝ) := by nlinarith
    linarith
  have hratio : 5 * ((t : ℝ) + 1) * (1 - σ) ≤ 17 * ((n : ℝ) - (t : ℝ)) * σ := by
    have h1 : 5 * ((t : ℝ) + 1) * (1 - σ) ≤ (17 / 2 : ℝ) * σ * (1 - σ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right ht1_le h1σ0
      linarith
    have h2 : (17 / 2 : ℝ) * σ * (1 - σ) * (n : ℝ) ≤ 17 * ((n : ℝ) - (t : ℝ)) * σ := by
      have := mul_le_mul_of_nonneg_right hnt_ge hσ0
      linarith
    exact h1.trans h2
  have ht1_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  suffices hmul :
      17 * ((t : ℝ) + 1) * ((5 / 17 : ℝ) * ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t))) ≤
        17 * ((t : ℝ) + 1) *
          ((n.choose (t + 1) : ℝ) * σ ^ (t + 1) * (1 - σ) ^ (n - (t + 1))) by
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hlhs : 17 * ((t : ℝ) + 1) *
      ((5 / 17 : ℝ) * ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - t))) =
      (5 * ((t : ℝ) + 1) * (1 - σ)) *
        ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - (t + 1))) := by
    rw [hpow_1σ]; ring
  have hrhs : 17 * ((t : ℝ) + 1) *
      ((n.choose (t + 1) : ℝ) * σ ^ (t + 1) * (1 - σ) ^ (n - (t + 1))) =
      (17 * ((n : ℝ) - (t : ℝ)) * σ) *
        ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - (t + 1))) := by
    calc 17 * ((t : ℝ) + 1) *
          ((n.choose (t + 1) : ℝ) * σ ^ (t + 1) * (1 - σ) ^ (n - (t + 1)))
        = 17 * (((t : ℝ) + 1) * (n.choose (t + 1) : ℝ)) *
          (σ ^ (t + 1) * (1 - σ) ^ (n - (t + 1))) := by ring
      _ = 17 * ((n.choose t : ℝ) * ((n : ℝ) - (t : ℝ))) *
          (σ ^ t * σ * (1 - σ) ^ (n - (t + 1))) := by rw [hchoose, hpow_σ]
      _ = (17 * ((n : ℝ) - (t : ℝ)) * σ) *
          ((n.choose t : ℝ) * σ ^ t * (1 - σ) ^ (n - (t + 1))) := by ring
  rw [hlhs, hrhs]
  exact mul_le_mul_of_nonneg_right hratio hcommon_nonneg

end BernoulliBand

/-! ### 4. Weighted log-ratio lower bound -/

section WeightedLogRatio

/-- Threshold-splitting lower bound for weighted sums of $f(t) / (\log(K / f(t)) + 1)^{p}$,
avoiding the $\log(1) = 0$ singularity at $f(t) = 1$. -/
lemma weighted_div_log_pow_ge {γ : Type*} (s : Finset γ) (w f : γ → ℝ)
    {K : ℝ} (hK : 1 ≤ K) (p_exp : ℕ)
    (hw0 : ∀ t ∈ s, 0 ≤ w t) (hw1 : ∑ t ∈ s, w t ≤ 1)
    (hf0 : ∀ t ∈ s, 0 ≤ f t) (hf1 : ∀ t ∈ s, f t ≤ 1)
    (hu : 0 < ∑ t ∈ s, w t * f t) :
    (∑ t ∈ s, w t * f t) /
        (2 * (Real.log (2 * K / (∑ t ∈ s, w t * f t)) + 1) ^ p_exp) ≤
      ∑ t ∈ s, w t * (f t / (Real.log (K / f t) + 1) ^ p_exp) := by
  classical
  set u := ∑ t ∈ s, w t * f t
  set s_hi := s.filter fun t ↦ u / 2 ≤ f t
  set s_lo := s.filter fun t ↦ ¬ u / 2 ≤ f t
  have hu_le : u ≤ 1 := by
    calc u = ∑ t ∈ s, w t * f t := rfl
      _ ≤ ∑ t ∈ s, w t * 1 :=
        Finset.sum_le_sum fun t ht ↦ mul_le_mul_of_nonneg_left (hf1 t ht) (hw0 t ht)
      _ = ∑ t ∈ s, w t := by simp
      _ ≤ 1 := hw1
  have hlog_u_nonneg : 0 ≤ Real.log (2 * K / u) := by
    apply Real.log_nonneg
    rw [one_le_div hu]
    linarith
  have hden_u_pos : 0 < (Real.log (2 * K / u) + 1) ^ p_exp := by positivity
  have hlo_sum : ∑ t ∈ s_lo, w t * f t ≤ u / 2 := by
    have h1 : ∑ t ∈ s_lo, w t * f t ≤ ∑ t ∈ s_lo, w t * (u / 2) := by
      refine Finset.sum_le_sum fun t ht ↦ ?_
      rcases Finset.mem_filter.mp ht with ⟨hts, hlt⟩
      push Not at hlt
      exact mul_le_mul_of_nonneg_left hlt.le (hw0 t hts)
    have h2 : ∑ t ∈ s_lo, w t ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
        fun t ht _ ↦ hw0 t ht).trans hw1
    calc ∑ t ∈ s_lo, w t * f t
        ≤ ∑ t ∈ s_lo, w t * (u / 2) := h1
      _ = (∑ t ∈ s_lo, w t) * (u / 2) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (u / 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = u / 2 := one_mul _
  have hhi_sum : u / 2 ≤ ∑ t ∈ s_hi, w t * f t := by
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun t ↦ u / 2 ≤ f t)
      (fun t ↦ w t * f t)
    linarith
  have hterm_nonneg : ∀ t ∈ s, 0 ≤ w t * (f t / (Real.log (K / f t) + 1) ^ p_exp) := by
    intro t ht
    by_cases hft : f t = 0
    · simp [hft]
    · have hft_pos : 0 < f t := lt_of_le_of_ne (hf0 t ht) (Ne.symm hft)
      have hlog_nonneg : 0 ≤ Real.log (K / f t) := by
        apply Real.log_nonneg
        rw [one_le_div hft_pos]
        exact (hf1 t ht).trans hK
      have hden_pos : 0 < (Real.log (K / f t) + 1) ^ p_exp := by positivity
      exact mul_nonneg (hw0 t ht) (div_nonneg hft_pos.le hden_pos.le)
  have hhi_le :
      (∑ t ∈ s_hi, w t * f t) / (Real.log (2 * K / u) + 1) ^ p_exp ≤
        ∑ t ∈ s_hi, w t * (f t / (Real.log (K / f t) + 1) ^ p_exp) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    rcases Finset.mem_filter.mp ht with ⟨hts, hge⟩
    have hft_pos : 0 < f t := lt_of_lt_of_le (by positivity) hge
    have hK_div_pos : 0 < K / f t := div_pos (by linarith) hft_pos
    have hlog_nonneg : 0 ≤ Real.log (K / f t) := by
      apply Real.log_nonneg
      rw [one_le_div hft_pos]
      exact (hf1 t hts).trans hK
    have hdiv_le : K / f t ≤ 2 * K / u := by
      have h := div_le_div_of_nonneg_left (by linarith : (0 : ℝ) ≤ K)
        (by positivity : 0 < u / 2) hge
      have heq : K / (u / 2) = 2 * K / u := by ring
      rwa [heq] at h
    have hlog_le : Real.log (K / f t) ≤ Real.log (2 * K / u) :=
      Real.log_le_log hK_div_pos hdiv_le
    have hpow_le : (Real.log (K / f t) + 1) ^ p_exp ≤ (Real.log (2 * K / u) + 1) ^ p_exp :=
      pow_le_pow_left₀ (by linarith) (by linarith) p_exp
    have hden_pos : 0 < (Real.log (K / f t) + 1) ^ p_exp := by positivity
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hft_pos.le hden_pos hpow_le) (hw0 t hts)
  calc u / (2 * (Real.log (2 * K / u) + 1) ^ p_exp)
      = (u / 2) / (Real.log (2 * K / u) + 1) ^ p_exp := by ring
    _ ≤ (∑ t ∈ s_hi, w t * f t) / (Real.log (2 * K / u) + 1) ^ p_exp :=
        div_le_div_of_nonneg_right hhi_sum hden_u_pos.le
    _ ≤ ∑ t ∈ s_hi, w t * (f t / (Real.log (K / f t) + 1) ^ p_exp) := hhi_le
    _ ≤ ∑ t ∈ s, w t * (f t / (Real.log (K / f t) + 1) ^ p_exp) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
          fun t ht _ ↦ hterm_nonneg t ht

end WeightedLogRatio

end Papers.arxiv_2302_09013
