module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaëlle Candel, "The theoretical limits of
   biometry", arXiv:2312.00019 (v1), https://arxiv.org/abs/2312.00019. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00019.Defs
public import Mathlib.InformationTheory.Hamming

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.StochasticOrder

/-!
# Noisy Biometric Matching and Group Recognition Bounds

This module formalizes the sample-pair counting remark in Section 2 and all analytical claims
for noisy biometric matching in Section 4 (`\label{sec:noise}`) of Gaëlle Candel's
*The Theoretical Limits of Biometry* (`arXiv:2312.00019v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_00019.sample_pair_counts_ratio`: Ratio of inter-user to intra-user sample
  pairs across `n` users with `k` captures per user.
* `Papers.arxiv_2312_00019.hasLaw_hammingDist_noisyProbe`,
  `Papers.arxiv_2312_00019.hasLaw_hammingDist_templateMeasure`: Generative `Bin(k, p)` and
  `Bin(k, 1/2)` laws for intra-user and inter-user Hamming distances on `Template k`.
* `Papers.arxiv_2312_00019.interGtProb_eq_sum_choose`,
  `Papers.arxiv_2312_00019.userRecogProb_eq_sum_choose`,
  `Papers.arxiv_2312_00019.prob_strict_nearest_neighbor_eq_userRecogProb`: Combinatorial
  and measure-theoretic identities for single-user nearest-neighbor recognition
  (`\label{eq:noise_proba}`).
* `Papers.arxiv_2312_00019.acceptAllProb_eq_prod_sum`,
  `Papers.arxiv_2312_00019.acceptAllProb_zero_eq`,
  `Papers.arxiv_2312_00019.log_acceptAllProb_zero_bounds`: Group recognition product
  (`\label{eq:noise_proba_all}`, `\label{eq:product}`), noiseless `p = 0` specialization
  (`\label{eq:proba_zero}`), and logarithmic approximation bounds (`\label{eq:proba_cmp}`).
* `Papers.arxiv_2312_00019.antitoneOn_stepFactor`,
  `Papers.arxiv_2312_00019.acceptAllProb_coarse_bounds`,
  `Papers.arxiv_2312_00019.acceptAllProb_partition_bounds`: Factor antitonicity, coarse product
  bounds, and non-overlapping sub-product interval bounds (`\label{eq:approx_product}`).
* `Papers.arxiv_2312_00019.antitoneOn_acceptAllProb_N`,
  `Papers.arxiv_2312_00019.antitone_acceptAllProb_p`,
  `Papers.arxiv_2312_00019.monotone_interGtProb_k`,
  `Papers.arxiv_2312_00019.monotone_acceptAllProb_zero_k`: Parameter monotonicity properties.

## Source correspondence

* `template.tex`, Section `\label{related-works}` (lines 255–279).
* `template.tex`, Section `\label{sec:noise}` (lines 682–968),
  including Eqs. `\label{eq:noise_proba}`, `\label{eq:noise_proba_all}`, `\label{eq:proba_zero}`,
  `\label{eq:proba_cmp}`, `\label{eq:product}`, and `\label{eq:approx_product}`.
-/

public section

namespace Papers.arxiv_2312_00019

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal unitInterval

private theorem measureReal_coe_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset α) :
    μ.real (s : Set α) = ∑ x ∈ s, μ.real {x} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hdisj : Disjoint ({a} : Set α) (s : Set α) := Set.disjoint_singleton_left.mpr ha
      rw [Finset.coe_insert, Set.insert_eq, Measure.real_def,
        measure_union hdisj (Finset.measurableSet s),
        ENNReal.toReal_add (measure_ne_top μ {a}) (measure_ne_top μ (s : Set α)),
        ← Measure.real_def, ← Measure.real_def, ih, Finset.sum_insert ha]

private theorem measure_finset_sum_apply {ι α : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
        (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private theorem finset_prod_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc
    ∏ i ∈ s, f i ≤ ∏ _ ∈ s, (1 : ℝ) := finset_prod_le_prod s hf0 hf1
    _ = 1 := Finset.prod_const_one

/-! ### Section 2 Remark: Inter-User vs. Intra-User Sample Pair Counts -/

/-- For `n` enrolled users with `k` captures per user (`2 ≤ k`, `2 ≤ n`), the ratio of inter-user
sample pairs `(n * (n - 1) / 2) * k ^ 2` to intra-user sample pairs `n * k.choose 2` equals
`(n - 1) * k / (k - 1)` (`\label{related-works}`). -/
theorem sample_pair_counts_ratio {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) :
    (((n * (n - 1) / 2) * k ^ 2 : ℕ) : ℝ) / ((n * Nat.choose k 2 : ℕ) : ℝ) =
      (((n : ℝ) - 1) * (k : ℝ)) / ((k : ℝ) - 1) := by
  have h2n : 2 ∣ n * (n - 1) := Nat.even_mul_pred_self n |>.two_dvd
  have h2k : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hsub_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := Nat.cast_pred (by omega)
  have hsub_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_pred (by omega)
  rw [Nat.choose_two_right, Nat.cast_mul, Nat.cast_mul, Nat.cast_div h2n (by norm_num),
    Nat.cast_div h2k (by norm_num), Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hsub_n, hsub_k]
  field_simp [hk_ne, hn_ne, hk1_ne]

/-! ### Generative Hamming-Distance Laws under Binary Symmetric Noise -/

private theorem hammingDist_noisyProbe_eq_sum {k : ℕ} (t e : Template k) :
    hammingDist t (noisyProbe t e) = ∑ i : Fin k, if e i then (1 : ℕ) else 0 := by
  rw [hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [noisyProbe_apply]
  cases t i <;> cases e i <;> decide

private theorem hammingDist_template_eq_sum {k : ℕ} (w t' : Template k) :
    hammingDist w t' = ∑ i : Fin k, if (t' i != w i) then (1 : ℕ) else 0 := by
  rw [hammingDist, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases w i <;> cases t' i <;> decide

private theorem hasLaw_bool_indicator_bernoulli (p : unitInterval) :
    HasLaw (fun b : Bool ↦ if b then (1 : ℕ) else 0) Ber((1 : ℕ), 0, p)
      (bernoulliMeasure true false p) :=
  ⟨Measurable.of_discrete.aemeasurable,
    map_bernoulliMeasure' true false (measurable_of_countable _) p⟩

private theorem hasLaw_bool_bne_indicator_halfProb (b₀ : Bool) :
    HasLaw (fun b : Bool ↦ if (b != b₀) then (1 : ℕ) else 0) Ber((1 : ℕ), 0, halfProb)
      (bernoulliMeasure true false halfProb) := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [map_bernoulliMeasure' true false (measurable_of_countable _) halfProb]
  cases b₀
  · rfl
  · simp only [bne_self_eq_false, Bool.false_bne, ↓reduceIte, Bool.false_eq_true]
    rw [bernoulliMeasure_def, bernoulliMeasure_def, symm_halfProb, add_comm]

/-- Under i.i.d. `Bernoulli(p)` bit flips, the intra-user Hamming distance between an enrolled
template `t` and its noisy probe `noisyProbe t e` follows `Bin(k, p)`
(`\label{probability-distributions}`). -/
theorem hasLaw_hammingDist_noisyProbe {k : ℕ} (t : Template k) (p : unitInterval) :
    HasLaw (fun e : Template k ↦ hammingDist t (noisyProbe t e)) Bin(k, p)
      (bernoulliHomMeasure (Fin k) p) := by
  let X : Fin k → Template k → ℕ := fun i e ↦ if e i then 1 else 0
  have hindep_eval : iIndepFun (fun i (e : Template k) ↦ e i) (bernoulliHomMeasure (Fin k) p) := by
    rw [bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hindep : iIndepFun X (bernoulliHomMeasure (Fin k) p) :=
    hindep_eval.comp (fun (_ : Fin k) (b : Bool) ↦ if b then (1 : ℕ) else 0)
      (fun _ ↦ measurable_of_countable _)
  have hX : ∀ i : Fin k, HasLaw (X i) Ber((1 : ℕ), 0, p) (bernoulliHomMeasure (Fin k) p) :=
    fun i ↦ by
      have heval : HasLaw (fun e : Template k ↦ e i) (bernoulliMeasure true false p)
          (bernoulliHomMeasure (Fin k) p) := by
        refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
        rw [bernoulliHomMeasure_def]
        exact map_eval_bernoulliProdMeasure (fun _ ↦ p) i
      exact (hasLaw_bool_indicator_bernoulli p).comp heval
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  have hfun : (fun e : Template k ↦ ∑ i : Fin k, X i e) =
      fun e : Template k ↦ hammingDist t (noisyProbe t e) := by
    ext e
    exact (hammingDist_noisyProbe_eq_sum t e).symm
  rwa [Fintype.card_fin, hfun] at hsum

/-- Against any fixed probe `w`, an independent uniform random template `t'` drawn from
`templateMeasure k` has Hamming distance `hammingDist w t'` distributed as `Bin(k, 1/2)`
(`\label{probability-distributions}`). -/
theorem hasLaw_hammingDist_templateMeasure {k : ℕ} (w : Template k) :
    HasLaw (fun t' : Template k ↦ hammingDist w t') Bin(k, halfProb) (templateMeasure k) := by
  let X : Fin k → Template k → ℕ := fun i t' ↦ if (t' i != w i) then 1 else 0
  have hindep_eval : iIndepFun (fun i (t' : Template k) ↦ t' i) (templateMeasure k) := by
    rw [templateMeasure_def, bernoulliHomMeasure_def]
    exact iIndepFun_eval_bernoulliProdMeasure _
  have hindep : iIndepFun X (templateMeasure k) :=
    hindep_eval.comp (fun (i : Fin k) (b : Bool) ↦ if (b != w i) then (1 : ℕ) else 0)
      (fun _ ↦ measurable_of_countable _)
  have hX : ∀ i : Fin k, HasLaw (X i) Ber((1 : ℕ), 0, halfProb) (templateMeasure k) :=
    fun i ↦ by
      have heval : HasLaw (fun t' : Template k ↦ t' i) (bernoulliMeasure true false halfProb)
          (templateMeasure k) := by
        refine ⟨(measurable_pi_apply i).aemeasurable, ?_⟩
        rw [templateMeasure_def, bernoulliHomMeasure_def]
        exact map_eval_bernoulliProdMeasure (fun _ ↦ halfProb) i
      exact (hasLaw_bool_bne_indicator_halfProb (w i)).comp heval
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hindep hX
  have hfun : (fun t' : Template k ↦ ∑ i : Fin k, X i t') =
      fun t' : Template k ↦ hammingDist w t' := by
    ext t'
    exact (hammingDist_template_eq_sum w t').symm
  rwa [Fintype.card_fin, hfun] at hsum

/-- Exact intra-user Hamming distance point probability under `bernoulliHomMeasure (Fin k) p`. -/
theorem prob_hammingDist_noisyProbe_eq {k : ℕ} (t : Template k) (p : unitInterval) (d : ℕ) :
    (bernoulliHomMeasure (Fin k) p).real {e | hammingDist t (noisyProbe t e) = d} =
      binomEqProb k p d := by
  have hlaw := hasLaw_hammingDist_noisyProbe t p
  have hset : {e : Template k | hammingDist t (noisyProbe t e) = d} =
      (fun e : Template k ↦ hammingDist t (noisyProbe t e)) ⁻¹' {d} := rfl
  rw [binomEqProb_def, ← hlaw.map_eq, Measure.real_def, Measure.real_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton d), hset]

/-- Exact inter-user strict tail probability `P(hammingDist w t' > d) = interGtProb k d` under
`templateMeasure k`. -/
theorem prob_hammingDist_templateMeasure_gt {k : ℕ} (w : Template k) (d : ℕ) :
    (templateMeasure k).real {t' | d < hammingDist w t'} = interGtProb k d := by
  have hlaw := hasLaw_hammingDist_templateMeasure w
  have hset : {t' : Template k | d < hammingDist w t'} =
      (fun t' : Template k ↦ hammingDist w t') ⁻¹' Ioi d := rfl
  rw [interGtProb_def, binomGtProb_def, ← hlaw.map_eq, Measure.real_def, Measure.real_def,
    Measure.map_apply Measurable.of_discrete measurableSet_Ioi, hset]

/-! ### Single-User Nearest-Neighbor Recognition Probability -/

/-- Binomial upper-tail sum formula `a_d = (1 / 2^k) * ∑_{i=d+1}^k \binom{k}{i}`
(`\label{eq:noise_proba}`). -/
theorem interGtProb_eq_sum_choose (k d : ℕ) :
    interGtProb k d = (1 / (2 : ℝ) ^ k) * ∑ i ∈ Finset.Icc (d + 1) k, (k.choose i : ℝ) := by
  rw [interGtProb_def, binomGtProb_def, binomial_eq_sum_dirac,
    Measure.real_def, measure_finset_sum_apply]
  have hterm : ∀ i ∈ Finset.Iic k,
      ((ENNReal.ofReal ((k.choose i : ℝ) * (halfProb : ℝ) ^ i *
        (1 - (halfProb : ℝ)) ^ (k - i)) • Measure.dirac i) (Ioi d)) =
        ENNReal.ofReal (if d < i then (1 / (2 : ℝ) ^ k) * (k.choose i : ℝ) else 0) := by
    intro i hi
    have hik : i ≤ k := Finset.mem_Iic.mp hi
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' i measurableSet_Ioi]
    by_cases hdi : d < i
    · have hmem : i ∈ Ioi d := hdi
      simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdi h), coe_halfProb]
      congr 1
      have hpow : ((1 / 2 : ℝ) ^ i) * (1 - (1 / 2 : ℝ)) ^ (k - i) = 1 / (2 : ℝ) ^ k := by
        have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        rw [hhalf, ← pow_add, Nat.add_sub_of_le hik, one_div, inv_pow, one_div]
      calc
        (k.choose i : ℝ) * (1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i)
            = (k.choose i : ℝ) * ((1 / 2 : ℝ) ^ i * (1 - 1 / 2 : ℝ) ^ (k - i)) := by ring
        _ = (1 / (2 : ℝ) ^ k) * (k.choose i : ℝ) := by rw [hpow]; ring
    · have hmem : i ∉ Ioi d := hdi
      simp only [Set.indicator_of_notMem hmem, mul_zero,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hdi), ENNReal.ofReal_zero]
  rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ by positivity),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ ↦ by positivity), ← Finset.sum_filter,
    Finset.mul_sum]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_Icc]
  omega

/-- Expanded combinatorial formula for single-user nearest-neighbor recognition probability
`P(u; p, n)` (`\label{eq:noise_proba}`). -/
theorem userRecogProb_eq_sum_choose (k : ℕ) (p : unitInterval) (n : ℕ) :
    userRecogProb k p n =
      ∑ d ∈ Finset.range k,
        ((k.choose d : ℝ) * (p : ℝ) ^ d * (1 - (p : ℝ)) ^ (k - d)) *
          ((1 / (2 : ℝ) ^ k) * ∑ i ∈ Finset.Icc (d + 1) k, (k.choose i : ℝ)) ^ (n - 1) := by
  rw [userRecogProb_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [intraWeight_def, binomEqProb_apply, interGtProb_eq_sum_choose]

/-- Nonnegativity of `interGtProb k d`. -/
theorem interGtProb_nonneg (k d : ℕ) : 0 ≤ interGtProb k d := by
  rw [interGtProb_def, binomGtProb_def]
  exact measureReal_nonneg

/-- Upper bound `interGtProb k d ≤ 1`. -/
theorem interGtProb_le_one (k d : ℕ) : interGtProb k d ≤ 1 := by
  rw [interGtProb_def, binomGtProb_def, Measure.real_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one

private theorem binomial_real_Iic_eq_one (k : ℕ) (p : unitInterval) :
    (Bin(k, p)).real (Iic k) = 1 := by
  have hae : ∀ᵐ x ∂Bin(k, p), x ≤ k :=
    ae_le_of_hasLaw_binomial ⟨aemeasurable_id, Measure.map_id⟩
  have hcompl : Bin(k, p) (Iic k)ᶜ = 0 := by
    rw [ae_iff] at hae
    exact hae
  have hsum : Bin(k, p) (Iic k) + Bin(k, p) (Iic k)ᶜ = 1 := by
    rw [measure_add_measure_compl measurableSet_Iic, measure_univ]
  rw [hcompl, add_zero] at hsum
  rw [Measure.real_def, hsum, ENNReal.toReal_one]

/-- Sum of intra-user weights over `0 ≤ d < k` equals `1 - p^k`. -/
theorem sum_intraWeight_range (k : ℕ) (p : unitInterval) :
    ∑ d ∈ Finset.range k, intraWeight k p d = 1 - (p : ℝ) ^ k := by
  have htot : ∑ d ∈ Finset.Iic k, intraWeight k p d = 1 := by
    have h1 := binomial_real_Iic_eq_one k p
    have hset : (Iic k : Set ℕ) = ↑(Finset.Iic k) := by ext x; simp
    rw [hset, measureReal_coe_finset] at h1
    simpa only [intraWeight_def, binomEqProb_def] using h1
  have hsplit : ∑ d ∈ Finset.Iic k, intraWeight k p d =
      intraWeight k p k + ∑ d ∈ Finset.range k, intraWeight k p d := by
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, add_comm]
  have hk_term : intraWeight k p k = (p : ℝ) ^ k := by
    rw [intraWeight_def, binomEqProb_def, binomial_real_self]
  linarith

/-- Nonnegativity of single-user recognition probability `userRecogProb k p n`. -/
theorem userRecogProb_nonneg (k : ℕ) (p : unitInterval) (n : ℕ) :
    0 ≤ userRecogProb k p n := by
  rw [userRecogProb_def]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg ?_ (pow_nonneg (interGtProb_nonneg k d) _)
  rw [intraWeight_def, binomEqProb_def]
  exact measureReal_nonneg

/-- Upper bound `userRecogProb k p n ≤ 1`. -/
theorem userRecogProb_le_one (k : ℕ) (p : unitInterval) (n : ℕ) :
    userRecogProb k p n ≤ 1 := by
  rw [userRecogProb_def]
  calc
    ∑ d ∈ Finset.range k, intraWeight k p d * interGtProb k d ^ (n - 1)
        ≤ ∑ d ∈ Finset.range k, intraWeight k p d := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          have hw : 0 ≤ intraWeight k p d := by
            rw [intraWeight_def, binomEqProb_def]
            exact measureReal_nonneg
          have ha : interGtProb k d ^ (n - 1) ≤ 1 :=
            pow_le_one₀ (interGtProb_nonneg k d) (interGtProb_le_one k d)
          exact mul_le_of_le_one_right hw ha
    _ = 1 - (p : ℝ) ^ k := sum_intraWeight_range k p
    _ ≤ 1 := sub_le_self 1 (pow_nonneg p.2.1 k)

/-- Exact measure-theoretic characterization of `userRecogProb k p n` for `2 ≤ n`: under independent
noise `e ~ bernoulliHomMeasure (Fin k) p` and `n - 1` i.i.d. impostor templates drawn from
`templateMeasure k`, the probability that the noisy probe `noisyProbe t₀ e` is strictly closer to
`t₀` than to every impostor template equals `userRecogProb k p n` (`\label{eq:noise_proba}`). -/
theorem prob_strict_nearest_neighbor_eq_userRecogProb {k n : ℕ} (hn : 2 ≤ n) (t₀ : Template k)
    (p : unitInterval) :
    ((bernoulliHomMeasure (Fin k) p).prod
      (MeasureTheory.Measure.pi fun _ : Fin (n - 1) ↦ templateMeasure k)).real
        {ω | ∀ j : Fin (n - 1),
          hammingDist (noisyProbe t₀ ω.1) t₀ < hammingDist (noisyProbe t₀ ω.1) (ω.2 j)} =
      userRecogProb k p n := by
  let μ₁ := bernoulliHomMeasure (Fin k) p
  let μ₂ := MeasureTheory.Measure.pi (fun _ : Fin (n - 1) ↦ templateMeasure k)
  let E : Set (Template k × (Fin (n - 1) → Template k)) :=
    {ω | ∀ j : Fin (n - 1),
      hammingDist (noisyProbe t₀ ω.1) t₀ < hammingDist (noisyProbe t₀ ω.1) (ω.2 j)}
  have hslice : ∀ e : Template k,
      (μ₂ (Prod.mk e ⁻¹' E)).toReal =
        interGtProb k (hammingDist t₀ (noisyProbe t₀ e)) ^ (n - 1) := by
    intro e
    have hpre : Prod.mk e ⁻¹' E =
        (Set.univ : Set (Fin (n - 1))).pi
          (fun _ : Fin (n - 1) ↦
            {t' : Template k |
              hammingDist t₀ (noisyProbe t₀ e) < hammingDist (noisyProbe t₀ e) t'}) := by
      ext ts
      simp [E, hammingDist_comm]
    rw [hpre, Measure.pi_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.toReal_pow]
    congr 1
    exact prob_hammingDist_templateMeasure_gt (noisyProbe t₀ e) (hammingDist t₀ (noisyProbe t₀ e))
  have hprod : (μ₁.prod μ₂).real E =
      ∑ e : Template k,
        μ₁.real {e} * interGtProb k (hammingDist t₀ (noisyProbe t₀ e)) ^ (n - 1) := by
    rw [Measure.real_def, Measure.prod_apply MeasurableSet.of_discrete, lintegral_fintype,
      ENNReal.toReal_sum
        (fun e _ ↦ ENNReal.mul_ne_top (measure_ne_top μ₂ _) (measure_ne_top μ₁ {e}))]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, hslice e]
    rfl
  have hfiber : ∑ e : Template k,
      μ₁.real {e} * interGtProb k (hammingDist t₀ (noisyProbe t₀ e)) ^ (n - 1) =
      ∑ d ∈ Finset.Iic k,
        μ₁.real {e | hammingDist t₀ (noisyProbe t₀ e) = d} * interGtProb k d ^ (n - 1) := by
    have hmem : ∀ e ∈ (Finset.univ : Finset (Template k)),
        hammingDist t₀ (noisyProbe t₀ e) ∈ Finset.Iic k := by
      intro e _
      rw [Finset.mem_Iic]
      exact (hammingDist_le_card_fintype).trans_eq (Fintype.card_fin k)
    rw [← Finset.sum_fiberwise_of_maps_to hmem]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hconst : ∑ e ∈ (Finset.univ : Finset (Template k)).filter
        (fun e ↦ hammingDist t₀ (noisyProbe t₀ e) = d),
        μ₁.real {e} * interGtProb k (hammingDist t₀ (noisyProbe t₀ e)) ^ (n - 1) =
        (∑ e ∈ (Finset.univ : Finset (Template k)).filter
          (fun e ↦ hammingDist t₀ (noisyProbe t₀ e) = d), μ₁.real {e}) *
          interGtProb k d ^ (n - 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hd : hammingDist t₀ (noisyProbe t₀ e) = d := (Finset.mem_filter.mp he).2
      rw [hd]
    rw [hconst]
    congr 1
    have hset : ({e : Template k | hammingDist t₀ (noisyProbe t₀ e) = d} : Set (Template k)) =
        ↑((Finset.univ : Finset (Template k)).filter
          (fun e ↦ hammingDist t₀ (noisyProbe t₀ e) = d)) := by
      ext e; simp
    rw [hset, measureReal_coe_finset]
  have hprob_eq : ∀ d : ℕ,
      μ₁.real {e | hammingDist t₀ (noisyProbe t₀ e) = d} = binomEqProb k p d :=
    fun d ↦ prob_hammingDist_noisyProbe_eq t₀ p d
  rw [hprod, hfiber]
  simp_rw [hprob_eq]
  rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, userRecogProb_def]
  have hk_zero : interGtProb k k = 0 := by
    rw [interGtProb_eq_sum_choose]
    have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
    simp
  rw [hk_zero, zero_pow (by omega), mul_zero, add_zero]
  simp_rw [intraWeight_def]

/-! ### Group Recognition Product and `p = 0` Specialization -/

/-- Expanded sum-product representation of `acceptAllProb k p N` (`\label{eq:noise_proba_all}`,
`\label{eq:product}`). -/
theorem acceptAllProb_eq_prod_sum (k : ℕ) (p : unitInterval) (N : ℕ) :
    acceptAllProb k p N =
      ∏ i ∈ Finset.Icc 1 N,
        ∑ d ∈ Finset.range k, intraWeight k p d * interGtProb k d ^ (i - 1) := by
  rw [acceptAllProb_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [userRecogProb_def]

/-- Exact noiseless (`p = 0`) group acceptance probability `(1 - 1 / 2^k) ^ (N * (N - 1) / 2)` for
`1 ≤ k` (`\label{eq:proba_zero}`). -/
theorem acceptAllProb_zero_eq {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    acceptAllProb k 0 N = (1 - 1 / (2 : ℝ) ^ k) ^ (N * (N - 1) / 2) := by
  have hinter0 : interGtProb k 0 = 1 - 1 / (2 : ℝ) ^ k := by
    rw [interGtProb_def, binomGtProb_def]
    have hcompl : (Ioi (0 : ℕ)) = ({0} : Set ℕ)ᶜ := by ext m; simp [Nat.pos_iff_ne_zero]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero]
    simp only [coe_halfProb]
    norm_num [one_div_pow, one_div]
  have hstep0 : ∀ i : ℕ, userRecogProb k 0 i = (1 - 1 / (2 : ℝ) ^ k) ^ (i - 1) := by
    intro i
    rw [userRecogProb_def, Finset.sum_eq_single 0]
    · rw [intraWeight_def, binomEqProb_apply, hinter0]
      simp
    · intro d _ hd0
      rw [intraWeight_def, binomEqProb_apply]
      simp [hd0]
    · intro hnotmem
      exfalso
      exact hnotmem (Finset.mem_range.mpr (by omega))
  rw [acceptAllProb_def]
  simp_rw [hstep0]
  rw [Finset.prod_pow_eq_pow_sum]
  congr 1
  have hsum_id : ∑ i ∈ Finset.Icc 1 N, (i - 1) = ∑ j ∈ Finset.range N, j := by
    refine Finset.sum_nbij' (fun i ↦ i - 1) (fun j ↦ j + 1) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      omega
    · intro j _
      omega
    · intro _ _
      rfl
  rw [hsum_id, Finset.sum_range_id]

/-- First-order logarithmic approximation bounds for `Real.log (acceptAllProb k 0 N)` under the
parameterization `2 ^ k = x * N` (`\label{eq:proba_cmp}`). -/
theorem log_acceptAllProb_zero_bounds {k N : ℕ} {x : ℝ} (hk : 1 ≤ k) (hN : 1 ≤ N)
    (hx : 0 < x) (hT : (2 : ℝ) ^ k = x * (N : ℝ)) :
    -((N : ℝ) - 1) / (2 * x) - ((N : ℝ) - 1) / (2 * x * ((2 : ℝ) ^ k - 1)) ≤
      Real.log (acceptAllProb k 0 N) ∧
    Real.log (acceptAllProb k 0 N) ≤ -((N : ℝ) - 1) / (2 * x) := by
  let q : ℝ := 1 / (2 : ℝ) ^ k
  have h2k_ge : (2 : ℝ) ≤ (2 : ℝ) ^ k := by
    calc
      (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
  have h2k_pos : 0 < (2 : ℝ) ^ k := by linarith
  have h2k_sub_pos : 0 < (2 : ℝ) ^ k - 1 := by linarith
  have hq_pos : 0 < q := by positivity
  have hq_lt_one : q < 1 := by
    dsimp [q]
    rw [div_lt_one h2k_pos]
    linarith
  have h1mq_pos : 0 < 1 - q := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN1_nonneg : (0 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    linarith
  have h2n : 2 ∣ N * (N - 1) := Nat.even_mul_pred_self N |>.two_dvd
  have hcomb : (((N * (N - 1) / 2 : ℕ) : ℝ)) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
    rw [Nat.cast_div h2n (by norm_num), Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one]
    norm_num
  rw [acceptAllProb_zero_eq hk N, Real.log_pow, hcomb]
  have hlog_up : Real.log (1 - q) ≤ -q := by
    have h := Real.neg_log_one_sub_sub_nonneg hq_lt_one
    linarith
  have hlog_low : -q - q ^ 2 / (2 * (1 - q)) ≤ Real.log (1 - q) := by
    have h := Real.neg_log_one_sub_sub_le (le_of_lt hq_pos) hq_lt_one
    linarith
  have hc_nonneg : 0 ≤ (N : ℝ) * ((N : ℝ) - 1) / 2 := by positivity
  have hmain_id : ((N : ℝ) * ((N : ℝ) - 1) / 2) * (-q) = -((N : ℝ) - 1) / (2 * x) := by
    dsimp [q]
    rw [hT]
    field_simp [hx.ne', hN_pos.ne']
  have hrem_id : ((N : ℝ) * ((N : ℝ) - 1) / 2) * (q ^ 2 / (2 * (1 - q))) =
      ((N : ℝ) - 1) / (4 * x * ((2 : ℝ) ^ k - 1)) := by
    dsimp [q]
    have h1mq_eq : 1 - 1 / (2 : ℝ) ^ k = ((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k := by
      field_simp [h2k_pos.ne']
    rw [h1mq_eq]
    have hstep1 : ((N : ℝ) * ((N : ℝ) - 1) / 2) *
        ((1 / (2 : ℝ) ^ k) ^ 2 / (2 * (((2 : ℝ) ^ k - 1) / (2 : ℝ) ^ k))) =
        ((N : ℝ) * ((N : ℝ) - 1)) / (4 * (2 : ℝ) ^ k * ((2 : ℝ) ^ k - 1)) := by
      field_simp [h2k_pos.ne', h2k_sub_pos.ne']
      ring
    rw [hstep1, hT]
    field_simp [hx.ne', hN_pos.ne', h2k_sub_pos.ne']
  have hrem_le : ((N : ℝ) - 1) / (4 * x * ((2 : ℝ) ^ k - 1)) ≤
      ((N : ℝ) - 1) / (2 * x * ((2 : ℝ) ^ k - 1)) := by
    refine div_le_div_of_nonneg_left hN1_nonneg (by positivity) ?_
    have : 0 < x * ((2 : ℝ) ^ k - 1) := mul_pos hx h2k_sub_pos
    linarith
  refine ⟨?_, ?_⟩
  · calc
      -((N : ℝ) - 1) / (2 * x) - ((N : ℝ) - 1) / (2 * x * ((2 : ℝ) ^ k - 1))
          ≤ -((N : ℝ) - 1) / (2 * x) - ((N : ℝ) - 1) / (4 * x * ((2 : ℝ) ^ k - 1)) := by
            linarith
      _ = ((N : ℝ) * ((N : ℝ) - 1) / 2) * (-q - q ^ 2 / (2 * (1 - q))) := by
            linarith [hmain_id, hrem_id]
      _ ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * Real.log (1 - q) :=
            mul_le_mul_of_nonneg_left hlog_low hc_nonneg
  · calc
      ((N : ℝ) * ((N : ℝ) - 1) / 2) * Real.log (1 - q)
          ≤ ((N : ℝ) * ((N : ℝ) - 1) / 2) * (-q) :=
            mul_le_mul_of_nonneg_left hlog_up hc_nonneg
      _ = -((N : ℝ) - 1) / (2 * x) := hmain_id

/-! ### Factor Antitonicity and Partitioned Sub-Product Approximation Bounds -/

/-- Each group recognition step factor `stepFactor k p i = P(u; p, i)` is antitone in `i` for
`1 ≤ i` (`\label{how-to-compute-for-p-0}`). -/
theorem antitoneOn_stepFactor (k : ℕ) (p : unitInterval) :
    AntitoneOn (stepFactor k p) (Set.Ici 1) := by
  intro i _ j _ hij
  rw [stepFactor_def, stepFactor_def, userRecogProb_def, userRecogProb_def]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  have hw : 0 ≤ intraWeight k p d := by
    rw [intraWeight_def, binomEqProb_def]
    exact measureReal_nonneg
  refine mul_le_mul_of_nonneg_left ?_ hw
  exact pow_le_pow_of_le_one (interGtProb_nonneg k d) (interGtProb_le_one k d)
    (Nat.sub_le_sub_right hij 1)

private theorem stepFactor_nonneg (k : ℕ) (p : unitInterval) (i : ℕ) :
    0 ≤ stepFactor k p i := by
  rw [stepFactor_def]
  exact userRecogProb_nonneg k p i

private theorem acceptAllProb_nonneg (k : ℕ) (p : unitInterval) (N : ℕ) :
    0 ≤ acceptAllProb k p N := by
  rw [acceptAllProb_def]
  exact Finset.prod_nonneg fun i _ ↦ userRecogProb_nonneg k p i

/-- Coarse lower and upper bounds `f(N)^N ≤ P(Accept all) ≤ f(1)^N`
(`\label{how-to-compute-for-p-0}`). -/
theorem acceptAllProb_coarse_bounds (k : ℕ) (p : unitInterval) {N : ℕ} (hN : 1 ≤ N) :
    stepFactor k p N ^ N ≤ acceptAllProb k p N ∧ acceptAllProb k p N ≤ stepFactor k p 1 ^ N := by
  have hcard : (Finset.Icc 1 N).card = N := by simp
  have hrewrite : acceptAllProb k p N = ∏ i ∈ Finset.Icc 1 N, stepFactor k p i := by
    rw [acceptAllProb_def]
    refine Finset.prod_congr rfl fun i _ ↦ (stepFactor_def k p i).symm
  rw [hrewrite]
  refine ⟨?_, ?_⟩
  · calc
      stepFactor k p N ^ N = ∏ _ ∈ Finset.Icc 1 N, stepFactor k p N := by
        rw [Finset.prod_const, hcard]
      _ ≤ ∏ i ∈ Finset.Icc 1 N, stepFactor k p i := by
        refine finset_prod_le_prod _ (fun _ _ ↦ stepFactor_nonneg k p N) fun i hi ↦ ?_
        rw [Finset.mem_Icc] at hi
        exact antitoneOn_stepFactor k p hi.1 (by simp [hN]) hi.2
  · calc
      ∏ i ∈ Finset.Icc 1 N, stepFactor k p i
          ≤ ∏ _ ∈ Finset.Icc 1 N, stepFactor k p 1 := by
            refine finset_prod_le_prod _ (fun i _ ↦ stepFactor_nonneg k p i) fun i hi ↦ ?_
            rw [Finset.mem_Icc] at hi
            exact antitoneOn_stepFactor k p (by simp) hi.1 hi.1
      _ = stepFactor k p 1 ^ N := by
            rw [Finset.prod_const, hcard]

/-- Partitioned sub-product lower and upper bounds over any strictly increasing half-open grid
`1 = n_0 < n_1 < ... < n_z = N + 1` (`\label{eq:approx_product}`). -/
theorem acceptAllProb_partition_bounds (k : ℕ) (p : unitInterval) {N z : ℕ} {n : ℕ → ℕ}
    (hn0 : n 0 = 1) (hn_mono : StrictMono n) (hnz : n z = N + 1) :
    ∏ i ∈ Finset.range z, stepFactor k p (n (i + 1)) ^ (n (i + 1) - n i) ≤
      acceptAllProb k p N ∧
    acceptAllProb k p N ≤
      ∏ i ∈ Finset.range z, stepFactor k p (n i) ^ (n (i + 1) - n i) := by
  induction z generalizing N with
  | zero =>
      have hN0 : N = 0 := by omega
      subst hN0
      simp [acceptAllProb_def]
  | succ z ih =>
      have hn_ge_one : ∀ m : ℕ, 1 ≤ n m := fun m ↦ by
        calc
          1 = n 0 := hn0.symm
          _ ≤ n m := hn_mono.monotone (Nat.zero_le m)
      have hlt : n z < n (z + 1) := hn_mono (Nat.lt_succ_self z)
      have hnz_ge : 1 ≤ n z := hn_ge_one z
      let M := n z - 1
      have hM : n z = M + 1 := by omega
      obtain ⟨ih_low, ih_high⟩ := ih hM
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 M ∪ Finset.Ico (n z) (n (z + 1)) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ico (n z) (n (z + 1))) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [Finset.mem_Icc] at hj1
        rw [Finset.mem_Ico] at hj2
        omega
      have hprod_split : acceptAllProb k p N =
          acceptAllProb k p M * ∏ j ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p j := by
        rw [acceptAllProb_def, acceptAllProb_def, hsplit, Finset.prod_union hdisj]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ (stepFactor_def k p j).symm
      have hcard_ico : (Finset.Ico (n z) (n (z + 1))).card = n (z + 1) - n z := Nat.card_Ico _ _
      have hblock_low : stepFactor k p (n (z + 1)) ^ (n (z + 1) - n z) ≤
          ∏ j ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p j := by
        calc
          stepFactor k p (n (z + 1)) ^ (n (z + 1) - n z)
              = ∏ _ ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p (n (z + 1)) := by
                rw [Finset.prod_const, hcard_ico]
          _ ≤ ∏ j ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p j := by
                refine finset_prod_le_prod _
                  (fun _ _ ↦ stepFactor_nonneg k p (n (z + 1))) fun j hj ↦ ?_
                rw [Finset.mem_Ico] at hj
                exact antitoneOn_stepFactor k p
                  (le_trans hnz_ge hj.1) (hn_ge_one (z + 1)) (le_of_lt hj.2)
      have hblock_high : ∏ j ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p j ≤
          stepFactor k p (n z) ^ (n (z + 1) - n z) := by
        calc
          ∏ j ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p j
              ≤ ∏ _ ∈ Finset.Ico (n z) (n (z + 1)), stepFactor k p (n z) := by
                refine finset_prod_le_prod _
                  (fun j _ ↦ stepFactor_nonneg k p j) fun j hj ↦ ?_
                rw [Finset.mem_Ico] at hj
                exact antitoneOn_stepFactor k p hnz_ge (le_trans hnz_ge hj.1) hj.1
          _ = stepFactor k p (n z) ^ (n (z + 1) - n z) := by
                rw [Finset.prod_const, hcard_ico]
      rw [Finset.prod_range_succ, Finset.prod_range_succ, hprod_split]
      refine ⟨?_, ?_⟩
      · exact mul_le_mul ih_low hblock_low
          (pow_nonneg (stepFactor_nonneg k p (n (z + 1))) _)
          (acceptAllProb_nonneg k p M)
      · exact mul_le_mul ih_high hblock_high
          (Finset.prod_nonneg fun j _ ↦ stepFactor_nonneg k p j)
          (Finset.prod_nonneg fun i _ ↦ pow_nonneg (stepFactor_nonneg k p (n i)) _)

/-! ### Parameter Monotonicity and Non-Vacuity -/

/-- Group acceptance probability `acceptAllProb k p N` is antitone in the population size `N`. -/
theorem antitoneOn_acceptAllProb_N (k : ℕ) (p : unitInterval) :
    AntitoneOn (acceptAllProb k p) (Set.Ici 1) := by
  intro N₁ _ N₂ _ hN12
  rw [acceptAllProb_def, acceptAllProb_def]
  have hsub : Finset.Icc 1 N₁ ⊆ Finset.Icc 1 N₂ := Finset.Icc_subset_Icc_right hN12
  rw [← Finset.prod_sdiff hsub]
  refine mul_le_of_le_one_left
    (Finset.prod_nonneg fun i _ ↦ userRecogProb_nonneg k p i) ?_
  exact finset_prod_le_one _ (fun i _ ↦ userRecogProb_nonneg k p i)
    (fun i _ ↦ userRecogProb_le_one k p i)

private theorem userRecogProb_antitone_p (k i : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    userRecogProb k q i ≤ userRecogProb k p i := by
  rw [userRecogProb_def, userRecogProb_def]
  by_cases hi : i ≤ 1
  · have him : i - 1 = 0 := by omega
    simp only [him, pow_zero, mul_one, sum_intraWeight_range]
    exact sub_le_sub_left (pow_le_pow_left₀ p.2.1 hpq k) 1
  · have him : 1 ≤ i - 1 := by omega
    let b : ℕ → ℝ := fun d ↦ interGtProb k d ^ (i - 1)
    have hb_anti : Antitone b := by
      intro d₁ d₂ hd12
      refine pow_le_pow_left₀ (interGtProb_nonneg k d₂) ?_ (i - 1)
      rw [interGtProb_def, interGtProb_def, binomGtProb_def, binomGtProb_def]
      exact measureReal_mono (Ioi_subset_Ioi hd12)
    have hbk : b k = 0 := by
      dsimp [b]
      rw [interGtProb_eq_sum_choose]
      have hemp : Finset.Icc (k + 1) k = ∅ := Finset.Icc_eq_empty (by omega)
      simp [zero_pow (by omega : i - 1 ≠ 0)]
    have habel : ∀ r : unitInterval,
        ∑ d ∈ Finset.range k, intraWeight k r d * b d =
          ∑ j ∈ Finset.range k, (b j - b (j + 1)) * cdf Bin(ℝ, k, r) (j : ℝ) := by
      intro r
      have hext : ∑ d ∈ Finset.range k, intraWeight k r d * b d =
          ∑ d ∈ Finset.Iic k, intraWeight k r d * b d := by
        rw [← Nat.range_succ_eq_Iic, Finset.sum_range_succ, hbk, mul_zero, add_zero]
      have htelesc : ∀ d ∈ Finset.Iic k,
          b d = ∑ j ∈ Finset.Ico d k, (b j - b (j + 1)) := by
        intro d hd
        have hdk : d ≤ k := Finset.mem_Iic.mp hd
        rw [Finset.sum_Ico_eq_sub _ hdk, Finset.sum_range_sub' b k,
          Finset.sum_range_sub' b d, hbk]
        ring
      calc
        ∑ d ∈ Finset.range k, intraWeight k r d * b d
            = ∑ d ∈ Finset.Iic k, intraWeight k r d * b d := hext
        _ = ∑ d ∈ Finset.Iic k, intraWeight k r d * ∑ j ∈ Finset.Ico d k, (b j - b (j + 1)) := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              rw [htelesc d hd]
        _ = ∑ d ∈ Finset.Iic k, ∑ j ∈ Finset.range k,
              if d ≤ j then intraWeight k r d * (b j - b (j + 1)) else 0 := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have hdk : d ≤ k := Finset.mem_Iic.mp hd
              rw [Finset.mul_sum, ← Finset.sum_filter]
              congr 1
              ext j
              simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
              omega
        _ = ∑ j ∈ Finset.range k, ∑ d ∈ Finset.Iic k,
              if d ≤ j then intraWeight k r d * (b j - b (j + 1)) else 0 := Finset.sum_comm
        _ = ∑ j ∈ Finset.range k, (b j - b (j + 1)) * ∑ d ∈ Finset.Iic j, intraWeight k r d := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.le_of_lt (Finset.mem_range.mp hj)
              rw [← Finset.sum_filter, ← Finset.sum_mul, mul_comm]
              congr 1
              have hfilt : (Finset.Iic k).filter (fun d ↦ d ≤ j) = Finset.Iic j := by
                ext d
                simp only [Finset.mem_filter, Finset.mem_Iic]
                omega
              rw [hfilt]
        _ = ∑ j ∈ Finset.range k, (b j - b (j + 1)) * cdf Bin(ℝ, k, r) (j : ℝ) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              congr 1
              rw [Measure.cdf_map_natCast (Bin(k, r)) (Nat.cast_nonneg j), Nat.floor_natCast]
              have hset : (Iic j : Set ℕ) = ↑(Finset.Iic j) := by ext d; simp
              rw [hset, measureReal_coe_finset]
              simp_rw [intraWeight_def, binomEqProb_def]
    rw [habel q, habel p]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hdiff : 0 ≤ b j - b (j + 1) := sub_nonneg.mpr (hb_anti (Nat.le_succ j))
    exact mul_le_mul_of_nonneg_left
      (TauCeti.Probability.cdf_map_cast_binomial_le_of_le_prob k hpq (j : ℝ)) hdiff

/-- Group acceptance probability `acceptAllProb k p N` is antitone in the bit-flip noise
probability `p`. -/
theorem antitone_acceptAllProb_p (k N : ℕ) {p q : unitInterval} (hpq : p ≤ q) :
    acceptAllProb k q N ≤ acceptAllProb k p N := by
  rw [acceptAllProb_def, acceptAllProb_def]
  refine finset_prod_le_prod _ (fun i _ ↦ userRecogProb_nonneg k q i) fun i _ ↦ ?_
  exact userRecogProb_antitone_p k i hpq

/-- Inter-user strict tail probability `interGtProb k d` is monotone in template bit length `k`. -/
theorem monotone_interGtProb_k {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (d : ℕ) :
    interGtProb k₁ d ≤ interGtProb k₂ d := by
  rw [interGtProb_def, interGtProb_def, binomGtProb_def, binomGtProb_def]
  have htail (k : ℕ) : (Bin(k, halfProb)).real (Ioi d) = 1 - cdf Bin(ℝ, k, halfProb) (d : ℝ) := by
    have hcompl : (Ioi d : Set ℕ) = (Iic d : Set ℕ)ᶜ := by ext m; simp
    rw [hcompl, probReal_compl_eq_one_sub measurableSet_Iic,
      Measure.cdf_map_natCast (Bin(k, halfProb)) (Nat.cast_nonneg d), Nat.floor_natCast]
  rw [htail k₁, htail k₂]
  exact sub_le_sub_left
    (TauCeti.Probability.cdf_map_cast_binomial_le_of_le_trials hk halfProb (d : ℝ)) 1

/-- In the noiseless regime (`p = 0`), group acceptance probability `acceptAllProb k 0 N` is
monotone in template bit length `k` for `1 ≤ k₁`. -/
theorem monotone_acceptAllProb_zero_k {k₁ k₂ : ℕ} (hk1 : 1 ≤ k₁) (hk : k₁ ≤ k₂) (N : ℕ) :
    acceptAllProb k₁ 0 N ≤ acceptAllProb k₂ 0 N := by
  have hk2 : 1 ≤ k₂ := le_trans hk1 hk
  rw [acceptAllProb_zero_eq hk1 N, acceptAllProb_zero_eq hk2 N]
  refine pow_le_pow_left₀ ?_ ?_ _
  · have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k₁ := one_le_pow₀ (by norm_num)
    have hdiv : 1 / (2 : ℝ) ^ k₁ ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact h2k1
    linarith
  · refine sub_le_sub_left ?_ 1
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk)

/-- Non-vacuity check: for `k = 4`, `p = 1/10`, and `N = 3`, the group acceptance probability lies
strictly between `0` and `1`. -/
theorem exists_nontrivial_acceptAllProb :
    0 < acceptAllProb 4 ⟨1 / 10, by constructor <;> norm_num⟩ 3 ∧
      acceptAllProb 4 ⟨1 / 10, by constructor <;> norm_num⟩ 3 < 1 := by
  let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
  refine ⟨?_, ?_⟩
  · rw [acceptAllProb_def]
    refine Finset.prod_pos fun i hi ↦ ?_
    rw [userRecogProb_def]
    refine Finset.sum_pos' (fun d _ ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · rw [intraWeight_def, binomEqProb_def]
      exact mul_nonneg measureReal_nonneg (pow_nonneg (interGtProb_nonneg 4 d) _)
    · rw [intraWeight_def, binomEqProb_apply, interGtProb_eq_sum_choose]
      have hsum_pos : (0 : ℝ) < ∑ j ∈ Finset.Icc 1 4, ((4 : ℕ).choose j : ℝ) := by
        refine Finset.sum_pos (fun j hj ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
        exact Nat.cast_pos.mpr (Nat.choose_pos (Finset.mem_Icc.mp hj).2)
      have hw0 : (0 : ℝ) < ((4 : ℕ).choose 0 : ℝ) * (p : ℝ) ^ 0 * (1 - (p : ℝ)) ^ 4 := by
        dsimp [p]
        norm_num
      exact mul_pos hw0 (pow_pos (mul_pos (by positivity) hsum_pos) _)
  · have hcoarse := (acceptAllProb_coarse_bounds 4 p (by omega : 1 ≤ 3)).2
    have hstep1 : stepFactor 4 p 1 = 1 - (1 / 10 : ℝ) ^ 4 := by
      rw [stepFactor_def, userRecogProb_def]
      simp only [Nat.sub_self, pow_zero, mul_one, sum_intraWeight_range]
      rfl
    rw [hstep1] at hcoarse
    have hlt : (1 - (1 / 10 : ℝ) ^ 4) ^ 3 < 1 := by norm_num
    linarith

end Papers.arxiv_2312_00019
