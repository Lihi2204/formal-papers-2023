module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debamita Ghosh, Manjesh K. Hanawal, Nikola
   Zlatanov, "Learning Optimal Phase-Shifts of Holographic Metasurface Transceivers",
   arXiv:2301.03371 (v1), https://arxiv.org/abs/2301.03371. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubexponentialParam
public import Papers.arxiv_2301_03371.ChannelModel
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments
import TauCeti.Probability.Distributions.NoncentralChiSquared.Transforms

/-!
# Noncentral Chi-Squared Pilot Statistics and Sub-Exponential Concentration

This module formalizes the probability triangle inequality, the noncentral chi-squared
distribution of the scaled received pilot signal squared (RSS) and its multi-pilot sum,
sub-exponential random variables via `IsSubexponential` (aliasing canonical
`ProbabilityTheory.HasSubexponentialParamMGF`), the two-regime Bernstein/sub-exponential tail
bound for independent sums, the sub-exponential parameters of noncentral chi-squared variables,
and the repaired two-regime tail bound for i.i.d. noncentral chi-squared sample means.

## Main declarations

* `Papers.arxiv_2301_03371.prob_abs_sub_le_add_half`,
  `Papers.arxiv_2301_03371.prop_prob_ineq`: probability bound for `|X_n - X_m| ≥ ε` via an
  intermediate random variable `X`.
* `Papers.arxiv_2301_03371.noncentralityParam`, `Papers.arxiv_2301_03371.noncentralityParamNN`,
  `Papers.arxiv_2301_03371.lem_chi_dist_single`,
  `Papers.arxiv_2301_03371.lem_chi_dist_sum`: exact `χ²₂(λ₁)` law of `(2 / σ²) r(β₁, β₂)` and
  `χ²_{2n}(n λ₁)` law of the `n`-sample sum.
* `Papers.arxiv_2301_03371.IsSubexponential`: transparent abbreviation for canonical
  `ProbabilityTheory.HasSubexponentialParamMGF` with parameters `(ν, α)`.
* `Papers.arxiv_2301_03371.prop_sub_exp_tail_bound`: two-regime tail bound for a single
  sub-exponential random variable (Proposition 1, Appendix C).
* `Papers.arxiv_2301_03371.subExpMaxScale`, `Papers.arxiv_2301_03371.subExpRootSumSq`,
  `Papers.arxiv_2301_03371.isSubexponential_sum_centered`,
  `Papers.arxiv_2301_03371.thm_sub_exp_tail_bound`: closure of independent centered
  sub-exponential sums and two-regime tail bound.
* `Papers.arxiv_2301_03371.lem_XSubExp`: sub-exponential parameters `(2(p + 2a), 4)` for
  `χ²_p(a)` (`p ≥ 1`, `a ≥ 0`).
* `Papers.arxiv_2301_03371.cor_sub_exp_tail_bound_repaired`,
  `Papers.arxiv_2301_03371.cor_chiSq_two_sample_mean_tail`: repaired two-regime tail bound for
  i.i.d. sub-exponential and `χ²₂(a)` sample means.

## Source correspondence

* `Analysis.tex`: Section IV, Lemma 1, Lemma 2,
  Definition 1, Theorem 3,
  Corollary 1, and Lemma 3.
* `Appendix.tex`: Appendices A–E (proofs of Lemma 1, Lemma 2, Proposition 1
  `\label{prop:sub_exp_tail_bound}`, Theorem 3, Corollary 1, and Lemma 3).

## Formalization Notes

* In `Analysis.tex` (lines 215–223) and `Appendix.tex` (lines 73–86), Corollary 1 states only
  the small-deviation Gaussian regime `2 exp(-n t² / (8(2 + 2a)²))` for all `t > 0`, omitting
  the large-deviation exponential regime `2 exp(-n t / 8)` for `t ≥ (2 + 2a)²` from Theorem 3.
  `cor_sub_exp_tail_bound_repaired` and `cor_chiSq_two_sample_mean_tail` formalize the sharp
  two-regime bound `2 exp(-(n / 8) min(t² / (2 + 2a)², t))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2301_03371

/-! ### 1. Probability triangle inequality (Lemma 1) -/

/-- For any three real random variables `X₁, X₂, Y`,
`ℙ(|X₁ - X₂| ≥ ε) ≤ ℙ(|X₁ - Y| ≥ ε / 2) + ℙ(|X₂ - Y| ≥ ε / 2)`. -/
theorem prob_abs_sub_le_add_half {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X₁ X₂ Y : Ω → ℝ) (ε : ℝ) :
    μ.real {ω | ε ≤ |X₁ ω - X₂ ω|} ≤
      μ.real {ω | ε / 2 ≤ |X₁ ω - Y ω|} + μ.real {ω | ε / 2 ≤ |X₂ ω - Y ω|} := by
  have hsub : {ω | ε ≤ |X₁ ω - X₂ ω|} ⊆
      {ω | ε / 2 ≤ |X₁ ω - Y ω|} ∪ {ω | ε / 2 ≤ |X₂ ω - Y ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    have htri : |X₁ ω - X₂ ω| ≤ |X₁ ω - Y ω| + |X₂ ω - Y ω| :=
      (abs_sub_le (X₁ ω) (Y ω) (X₂ ω)).trans_eq (by rw [abs_sub_comm (Y ω) (X₂ ω)])
    by_cases h1 : ε / 2 ≤ |X₁ ω - Y ω|
    · exact Or.inl h1
    · push Not at h1
      exact Or.inr (by linarith)
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

/-- **Lemma 1 (`prop:prob_ineq`)**: For a sequence `{X_n}` and a random variable `Y` on the same
probability space, `ℙ(|X_n - X_m| ≥ ε) ≤ ℙ(|X_n - Y| ≥ ε / 2) + ℙ(|X_m - Y| ≥ ε / 2)`. -/
theorem prop_prob_ineq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (X : ℕ → Ω → ℝ) (Y : Ω → ℝ) (n m : ℕ) (ε : ℝ) :
    μ.real {ω | ε ≤ |X n ω - X m ω|} ≤
      μ.real {ω | ε / 2 ≤ |X n ω - Y ω|} + μ.real {ω | ε / 2 ≤ |X m ω - Y ω|} := by
  exact prob_abs_sub_le_add_half (μ := μ) (X n) (X m) Y ε

/-! ### 2. Noncentral chi-squared distribution of scaled RSS (Lemma 2) -/

/-- Noncentrality parameter `λ(β₁, β₂) = (2 / σ²) ‖√P H(β₁, β₂)‖²`. -/
def noncentralityParam (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) : ℝ :=
  (2 / σ_sq) * ‖((Real.sqrt P : ℝ) : ℂ) * farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2

/-- Definitional unfolding of `noncentralityParam`. -/
lemma noncentralityParam_def (F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ) :
    noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      (2 / σ_sq) *
        ‖((Real.sqrt P : ℝ) : ℂ) * farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2 := rfl

/-- `noncentralityParam` is nonnegative whenever `0 ≤ σ_sq`. -/
lemma noncentralityParam_nonneg {F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ} (hσ : 0 ≤ σ_sq) :
    0 ≤ noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ := by
  rw [noncentralityParam_def]
  positivity

/-- For `0 ≤ P`, `noncentralityParam` simplifies to `(2 / σ²) (P ‖H(β₁, β₂)‖²)`. -/
lemma noncentralityParam_eq_mul_norm_sq {F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ} (hP : 0 ≤ P) :
    noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ =
      (2 / σ_sq) * (P * ‖farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂‖ ^ 2) := by
  rw [noncentralityParam_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg P),
    mul_pow, Real.sq_sqrt hP]

/-- Nonnegative real (`ℝ≥0`) version of the noncentrality parameter `λ(β₁, β₂)`. -/
def noncentralityParamNN (F Lx Ly lam d₀ α₁ α₂ P : ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (β₁ β₂ : ℝ) : ℝ≥0 :=
  ⟨noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂, noncentralityParam_nonneg hσ⟩

/-- Coercion of `noncentralityParamNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_noncentralityParamNN (F Lx Ly lam d₀ α₁ α₂ P : ℝ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq)
    (β₁ β₂ : ℝ) :
    ((noncentralityParamNN F Lx Ly lam d₀ α₁ α₂ P hσ β₁ β₂ : ℝ≥0) : ℝ) =
      noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ := rfl

/-- **Lemma 2 (`lem:chi_dist`, single sample)**: Under `ζ = n₁ + j n₂` with independent
`n₁, n₂ ~ N(0, σ² / 2)`, the scaled RSS `(2 / σ²) r(β₁, β₂)` has noncentral chi-squared law
`χ²₂(λ₁)` with `λ₁ = (2 / σ²) ‖√P H(β₁, β₂)‖²`. -/
theorem lem_chi_dist_single {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁ β₂ : ℝ}
    (hP : 0 ≤ P) (hσ : 0 < σ_sq) {n₁ n₂ : Ω → ℝ}
    (hn₁ : HasLaw n₁ (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩) μ)
    (hn₂ : HasLaw n₂ (gaussianReal 0 ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩) μ)
    (hindep : IndepFun n₁ n₂ μ) :
    HasLaw
      (fun ω ↦ (2 / σ_sq) * receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂
        ((n₁ ω : ℂ) + (n₂ ω : ℂ) * Complex.I))
      (TauCeti.Probability.noncentralChiSquaredMeasure 2
        (noncentralityParamNN F Lx Ly lam d₀ α₁ α₂ P hσ.le β₁ β₂)) μ := by
  set H := farFieldChannel F Lx Ly lam d₀ α₁ α₂ β₁ β₂
  set a := Real.sqrt P * H.re
  set b := Real.sqrt P * H.im
  set s := Real.sqrt (2 / σ_sq)
  set v : ℝ≥0 := ⟨σ_sq / 2, div_nonneg hσ.le zero_le_two⟩
  have hs_sq : s ^ 2 = 2 / σ_sq := Real.sq_sqrt (by positivity)
  have hvar : NNReal.mk (s ^ 2) (sq_nonneg s) * v = 1 := by
    apply Subtype.ext
    change s ^ 2 * (σ_sq / 2) = 1
    rw [hs_sq]
    field_simp
  have hmap₁ : HasLaw (fun x : ℝ ↦ s * a + s * x) (gaussianReal (s * a) 1)
      (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v (s * a) s,
      mul_zero, add_zero, hvar]
  have hmap₂ : HasLaw (fun x : ℝ ↦ s * b + s * x) (gaussianReal (s * b) 1)
      (gaussianReal 0 v) := by
    refine ⟨by fun_prop, ?_⟩
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 v (s * b) s,
      mul_zero, add_zero, hvar]
  have hZ₁ : HasLaw (fun ω ↦ s * a + s * n₁ ω) (gaussianReal (s * a) 1) μ := hmap₁.fun_comp hn₁
  have hZ₂ : HasLaw (fun ω ↦ s * b + s * n₂ ω) (gaussianReal (s * b) 1) μ := hmap₂.fun_comp hn₂
  have hZ₁_sq : HasLaw (fun ω ↦ (s * a + s * n₁ ω) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖s * a‖₊ ^ 2)) μ :=
    (HasLaw.mk (by fun_prop)
      (TauCeti.Probability.gaussianReal_map_sq_noncentral (s * a))).fun_comp hZ₁
  have hZ₂_sq : HasLaw (fun ω ↦ (s * b + s * n₂ ω) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖s * b‖₊ ^ 2)) μ :=
    (HasLaw.mk (by fun_prop)
      (TauCeti.Probability.gaussianReal_map_sq_noncentral (s * b))).fun_comp hZ₂
  have hindep_sq : IndepFun (fun ω ↦ (s * a + s * n₁ ω) ^ 2) (fun ω ↦ (s * b + s * n₂ ω) ^ 2) μ :=
    hindep.comp (φ := fun x : ℝ ↦ (s * a + s * x) ^ 2) (ψ := fun x : ℝ ↦ (s * b + s * x) ^ 2)
      (by fun_prop) (by fun_prop)
  have hsum := hindep_sq.hasLaw_add_noncentralChiSquaredMeasure hZ₁_sq hZ₂_sq
    zero_le_one zero_le_one
  have hfun :
      ((fun ω ↦ (s * a + s * n₁ ω) ^ 2) + (fun ω ↦ (s * b + s * n₂ ω) ^ 2)) =
      fun ω ↦ (2 / σ_sq) * receivedSignalSq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂
        ((n₁ ω : ℂ) + (n₂ ω : ℂ) * Complex.I) := by
    funext ω
    simp only [Pi.add_apply]
    rw [receivedSignalSq_eq_add_sq F Lx Ly lam d₀ α₁ α₂ P β₁ β₂ (n₁ ω) (n₂ ω), ← hs_sq]
    dsimp [a, b]
    ring
  have hdeg : (1 : ℝ) + 1 = 2 := by norm_num
  have hnc : ‖s * a‖₊ ^ 2 + ‖s * b‖₊ ^ 2 =
      noncentralityParamNN F Lx Ly lam d₀ α₁ α₂ P hσ.le β₁ β₂ := by
    apply Subtype.ext
    change ((‖s * a‖₊ ^ 2 + ‖s * b‖₊ ^ 2 : ℝ≥0) : ℝ) =
      ((noncentralityParamNN F Lx Ly lam d₀ α₁ α₂ P hσ.le β₁ β₂ : ℝ≥0) : ℝ)
    rw [NNReal.coe_add, NNReal.coe_pow, NNReal.coe_pow, coe_nnNorm, coe_nnNorm,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, coe_noncentralityParamNN,
      noncentralityParam_eq_mul_norm_sq hP]
    dsimp [a, b]
    rw [Complex.sq_norm, Complex.normSq_apply, ← hs_sq]
    have hsqrtP : Real.sqrt P ^ 2 = P := Real.sq_sqrt hP
    calc
      (s * (Real.sqrt P * H.re)) ^ 2 + (s * (Real.sqrt P * H.im)) ^ 2
        = s ^ 2 * (Real.sqrt P ^ 2 * (H.re * H.re + H.im * H.im)) := by ring
      _ = s ^ 2 * (P * (H.re * H.re + H.im * H.im)) := by rw [hsqrtP]
  rwa [hfun, hdeg, hnc] at hsum

/-- A finite sum of independent noncentral chi-squared variables with common parameters `(k, l)`
(`k ≥ 0`) has noncentral chi-squared law with degree `n * k` and noncentrality `n * l`. -/
theorem hasLaw_sum_noncentralChiSquaredMeasure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {k : ℝ} {l : ℝ≥0}
    (hk : 0 ≤ k) (hindep : iIndepFun X μ)
    (hX : ∀ i : Fin n, HasLaw (X i) (TauCeti.Probability.noncentralChiSquaredMeasure k l) μ) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (TauCeti.Probability.noncentralChiSquaredMeasure ((n : ℝ) * k) (n • l)) μ := by
  classical
  have key : ∀ s : Finset (Fin n),
      HasLaw (fun ω ↦ ∑ i ∈ s, X i ω)
        (TauCeti.Probability.noncentralChiSquaredMeasure ((s.card : ℝ) * k) (s.card • l)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h0 : (fun ω : Ω ↦ ∑ i ∈ (∅ : Finset (Fin n)), X i ω) = fun _ ↦ (0 : ℝ) := by
        funext ω; simp
      rw [h0]
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_smul,
        TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
        TauCeti.Probability.chiSquaredMeasure_zero]
      exact hasLaw_dirac_of_ae_eq (Filter.Eventually.of_forall fun _ ↦ rfl)
    | @insert i s hi ih =>
      have hindep' : IndepFun (∑ j ∈ s, X j) (X i) μ :=
        hindep.indepFun_finsetSum_of_notMem₀ (fun j ↦ (hX j).aemeasurable) hi
      have ih' : HasLaw (∑ j ∈ s, X j)
          (TauCeti.Probability.noncentralChiSquaredMeasure ((s.card : ℝ) * k) (s.card • l)) μ := by
        convert ih using 1
        ext ω
        exact Finset.sum_apply ω s X
      have hsum := hindep'.hasLaw_add_noncentralChiSquaredMeasure ih' (hX i)
        (by positivity) hk
      have hfun : (fun ω ↦ ∑ j ∈ insert i s, X j ω) =
          (∑ j ∈ s, X j) + X i := by
        ext ω
        simp [Finset.sum_insert hi, Finset.sum_apply, add_comm]
      have hdeg : ((insert i s).card : ℝ) * k = (s.card : ℝ) * k + k := by
        rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
        ring
      have hnc : (insert i s).card • l = s.card • l + l := by
        rw [Finset.card_insert_of_notMem hi, succ_nsmul]
      rw [hfun, hdeg, hnc]
      exact hsum
  simpa using key Finset.univ

/-- **Lemma 2 (`lem:chi_dist`, multi-sample sum)**: If `X_1, …, X_n` are independent with
common law `χ²₂(λ₁)`, then `∑_{i=1}^n X_i ~ χ²_{2n}(n λ₁)`. -/
theorem lem_chi_dist_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} {X : Fin n → Ω → ℝ} {l : ℝ≥0}
    (hindep : iIndepFun X μ)
    (hX : ∀ i : Fin n, HasLaw (X i) (TauCeti.Probability.noncentralChiSquaredMeasure 2 l) μ) :
    HasLaw (fun ω ↦ ∑ i : Fin n, X i ω)
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (n : ℝ)) (n • l)) μ := by
  have h := hasLaw_sum_noncentralChiSquaredMeasure (by norm_num : (0 : ℝ) ≤ 2) hindep hX
  rwa [mul_comm (n : ℝ) 2] at h

/-! ### 3. Sub-exponential random variables and two-regime tail bound (Definition 1, Theorem 3) -/

/-- **Definition 1 (`defn:Subexponential`)**: A real random variable `X` with mean `μ = 𝔼[X]` is
sub-exponential with parameters `(ν, α)` (`ν ≥ 0`, `α > 0`) if `X` is integrable and for every
`|t| < α⁻¹`, `exp(t (X - μ))` is integrable with `𝔼[exp(t (X - μ))] ≤ exp(ν² t² / 2)`.
Transparent abbreviation for canonical `ProbabilityTheory.HasSubexponentialParamMGF`. -/
abbrev IsSubexponential {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (ν α : ℝ)
    (μ : Measure Ω) : Prop :=
  ProbabilityTheory.HasSubexponentialParamMGF X ν α μ

/-- Definitional unfolding of `IsSubexponential`. -/
lemma isSubexponential_def {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (ν α : ℝ)
    (μ : Measure Ω) :
    IsSubexponential X ν α μ ↔
      0 ≤ ν ∧ 0 < α ∧ Integrable X μ ∧
        (∀ t : ℝ, |t| < α⁻¹ → Integrable (fun ω ↦ Real.exp (t * (X ω - μ[X]))) μ) ∧
        ∀ t : ℝ, |t| < α⁻¹ → mgf (fun ω ↦ X ω - μ[X]) μ t ≤ Real.exp (ν ^ 2 * t ^ 2 / 2) :=
  ProbabilityTheory.hasSubexponentialParamMGF_iff

/-- Negation preserves the sub-exponential property with the same parameters `(ν, α)`. -/
theorem IsSubexponential.neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {ν α : ℝ} (h : IsSubexponential X ν α μ) :
    IsSubexponential (-X) ν α μ :=
  ProbabilityTheory.HasSubexponentialParamMGF.neg h

/-- Maximum scale parameter `b_* = max_{k} b_k` for a nonempty family (`1 ≤ n`). -/
def subExpMaxScale {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ b

/-- Definitional unfolding of `subExpMaxScale`. -/
lemma subExpMaxScale_def {n : ℕ} (hn : 1 ≤ n) (b : Fin n → ℝ) :
    subExpMaxScale hn b = Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ b := rfl

/-- Aggregate parameter `ν_* = √(∑_{k} ν_k²)`. -/
def subExpRootSumSq {n : ℕ} (ν : Fin n → ℝ) : ℝ :=
  Real.sqrt (∑ k : Fin n, (ν k) ^ 2)

/-- Definitional unfolding of `subExpRootSumSq`. -/
lemma subExpRootSumSq_def {n : ℕ} (ν : Fin n → ℝ) :
    subExpRootSumSq ν = Real.sqrt (∑ k : Fin n, (ν k) ^ 2) := rfl

/-- **Theorem 3 (`thm:sub_exp_tail_bound`, Part 1)**: The sum `∑_{k=1}^n (X_k - μ_k)` of
independent centered sub-exponential random variables is sub-exponential with parameters
`(ν_*, b_*)`. -/
theorem isSubexponential_sum_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {ν b : Fin n → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ k : Fin n, IsSubexponential (X k) (ν k) (b k) μ) :
    IsSubexponential (fun ω ↦ ∑ k : Fin n, (X k ω - μ[X k]))
      (subExpRootSumSq ν) (subExpMaxScale hn b) μ := by
  let Y : Fin n → Ω → ℝ := fun k ↦ (fun x ↦ x - μ[X k]) ∘ X k
  have hY_indep : iIndepFun Y μ :=
    hindep.comp (fun k x ↦ x - μ[X k]) fun _ ↦ measurable_id.sub_const _
  have hb_pos : 0 < subExpMaxScale hn b :=
    lt_of_lt_of_le (hX ⟨0, hn⟩).α_pos (Finset.le_sup' b (Finset.mem_univ ⟨0, hn⟩))
  exact ProbabilityTheory.HasSubexponentialParamMGF.sum_of_iIndepFun hY_indep hb_pos
    (fun k _ ↦ (hX k).center) fun k _ ↦ Finset.le_sup' b (Finset.mem_univ k)

/-- **Proposition 1 (`prop:sub_exp_tail_bound`, Appendix C)**: Two-regime Bernstein/sub-exponential
tail bound for a single sub-exponential random variable `X` with parameters `(ν, b)` and mean
`μ = 𝔼[X]`. -/
theorem prop_sub_exp_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} {ν b t : ℝ}
    (hX : IsSubexponential X ν b μ) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |X ω - μ[X]|} ≤
      if t ≤ ν ^ 2 / b then 2 * Real.exp (-t ^ 2 / (2 * ν ^ 2))
      else 2 * Real.exp (-t / (2 * b)) := by
  split_ifs with hreg
  · exact hX.measureReal_abs_sub_ge_le_of_le ht hreg
  · exact hX.measureReal_abs_sub_ge_le_of_ge (not_le.mp hreg).le

/-- **Theorem 3 (`thm:sub_exp_tail_bound`, Part 2)**: Two-regime Bernstein/sub-exponential tail
bound for the sample average `(1 / n) ∑_{k=1}^n (X_k - μ_k)` of independent sub-exponential
random variables (`1 ≤ n`). -/
theorem thm_sub_exp_tail_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {X : Fin n → Ω → ℝ} {ν b : Fin n → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ k : Fin n, IsSubexponential (X k) (ν k) (b k) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ k : Fin n, (X k ω - μ[X k])|} ≤
      if t ≤ (subExpRootSumSq ν) ^ 2 / ((n : ℝ) * subExpMaxScale hn b) then
        2 * Real.exp (-(n : ℝ) * t ^ 2 / (2 * ((subExpRootSumSq ν) ^ 2 / (n : ℝ))))
      else
        2 * Real.exp (-(n : ℝ) * t / (2 * subExpMaxScale hn b)) := by
  set S : Ω → ℝ := fun ω ↦ ∑ k : Fin n, (X k ω - μ[X k])
  set νStar := subExpRootSumSq ν
  set bStar := subExpMaxScale hn b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hS := isSubexponential_sum_centered hn hindep hX
  have hS_mean : μ[S] = 0 := by
    dsimp [S]
    rw [integral_finsetSum Finset.univ (f := fun k x ↦ X k x - μ[X k])
      (fun k _ ↦ (hX k).integrable.sub (integrable_const _))]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_sub (hX k).integrable (integrable_const _)]
    simp [integral_const]
  have hset : {ω | t ≤ |(1 / (n : ℝ)) * S ω|} = {ω | (n : ℝ) * t ≤ |S ω - μ[S]|} := by
    rw [hS_mean]
    ext ω
    simp only [sub_zero, mem_ofPred_eq, abs_mul, abs_of_pos (one_div_pos.mpr hn_pos)]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hn_pos.le
      have hcancel : (n : ℝ) * (1 / (n : ℝ) * |S ω|) = |S ω| := by field_simp
      linarith
    · intro h
      calc
        t = 1 / (n : ℝ) * ((n : ℝ) * t) := by field_simp
        _ ≤ 1 / (n : ℝ) * |S ω| := mul_le_mul_of_nonneg_left h (by positivity)
  rw [hset]
  have hprop := prop_sub_exp_tail_bound hS (mul_nonneg hn_pos.le ht)
  split_ifs with hreg
  · have hu_small : (n : ℝ) * t ≤ νStar ^ 2 / bStar := by
      rw [le_div_iff₀ hS.α_pos]
      rw [le_div_iff₀ (mul_pos hn_pos hS.α_pos)] at hreg
      linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_small h] at hprop
    have hexp : -((n : ℝ) * t) ^ 2 / (2 * νStar ^ 2) =
        -(n : ℝ) * t ^ 2 / (2 * (νStar ^ 2 / (n : ℝ))) := by
      field_simp
    rwa [hexp] at hprop
  · push Not at hreg
    have hu_large : νStar ^ 2 / bStar < (n : ℝ) * t := by
      rw [div_lt_iff₀ hS.α_pos]
      rw [div_lt_iff₀ (mul_pos hn_pos hS.α_pos)] at hreg
      linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu_large)] at hprop
    have hexp : -((n : ℝ) * t) / (2 * bStar) = -(n : ℝ) * t / (2 * bStar) := by ring
    rwa [hexp] at hprop

/-! ### 4. Sub-exponential parameters of noncentral chi-squared variables (Lemma 3 & Corollary 1) -/

private lemma neg_log_one_sub_sub_le_sq {u : ℝ} (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) - u ≤ u ^ 2 := by
  rcases le_or_gt 0 u with hu0 | hu0
  · have h1 := Real.neg_log_one_sub_sub_le hu0 (by linarith)
    have hden : (1 : ℝ) ≤ 2 * (1 - u) := by linarith
    exact h1.trans (div_le_self (sq_nonneg u) hden)
  · have hpos : 0 < 1 - u := by linarith
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one hpos.ne'] at hlog
    have hlog' : -Real.log (1 - u) ≤ u / (1 - u) := by
      convert hlog using 2
      ring
    have hident : u / (1 - u) - u = u ^ 2 / (1 - u) := by
      field_simp
      ring
    have hden : (1 : ℝ) ≤ 1 - u := by linarith
    linarith [div_le_self (sq_nonneg u) hden]

/-- **Lemma 3 (`lem:XSubExp`)**: If `X ~ χ²_p(a)` with `1 ≤ p` and `0 ≤ a`, then `X` is
sub-exponential with parameters `(2(p + 2a), 4)`. -/
theorem lem_XSubExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {p a : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a)
    (hX : HasLaw X (TauCeti.Probability.noncentralChiSquaredMeasure p ⟨a, ha⟩) μ) :
    IsSubexponential X (2 * (p + 2 * a)) 4 μ := by
  have hp0 : 0 ≤ p := by linarith
  set a_nn : ℝ≥0 := ⟨a, ha⟩
  have ha_coe : (a_nn : ℝ) = a := rfl
  have hmean : μ[X] = p + a := by
    have h := TauCeti.Probability.integral_of_hasLaw_noncentralChiSquaredMeasure (l := a_nn) hp0 hX
    rwa [ha_coe] at h
  have hintX : Integrable X μ :=
    hX.integrable (TauCeti.Probability.integrable_id_noncentralChiSquaredMeasure p a_nn)
  refine ⟨by positivity, by norm_num, hintX, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_half : t < 2⁻¹ := by
      have : t < (4 : ℝ)⁻¹ := (abs_lt.mp ht).2
      linarith
    have hint_exp : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
      hX.integrable_fun_comp
        (TauCeti.Probability.integrable_exp_mul_noncentralChiSquaredMeasure a_nn ht_half)
    have hfun : (fun ω ↦ Real.exp (t * (X ω - μ[X]))) =
        fun ω ↦ Real.exp (-t * μ[X]) * Real.exp (t * X ω) := by
      funext ω; rw [← Real.exp_add]; congr 1; ring
    rw [hfun]
    exact hint_exp.const_mul _
  · obtain ⟨ht_lo, ht_hi⟩ := abs_lt.mp ht
    have ht_half : t < 2⁻¹ := by linarith
    have hmgf_eq : mgf (fun ω ↦ X ω - μ[X]) μ t =
        Real.exp (-t * (p + a)) *
          mgf id (TauCeti.Probability.noncentralChiSquaredMeasure p a_nn) t := by
      rw [mgf, mgf, hmean]
      have h1 : (fun ω ↦ Real.exp (t * (X ω - (p + a)))) =
          (fun x : ℝ ↦ Real.exp (-t * (p + a)) * Real.exp (t * x)) ∘ X := by
        funext ω; simp only [Function.comp_apply]; rw [← Real.exp_add]; congr 1; ring
      rw [h1, hX.integral_comp (by fun_prop), integral_const_mul]
      simp [id_eq]
    rw [hmgf_eq, TauCeti.Probability.mgf_id_noncentralChiSquaredMeasure hp0 a_nn ht_half, ha_coe]
    have hb : 0 < 1 - 2 * t := by linarith
    rw [Real.rpow_def_of_pos hb, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlog : -Real.log (1 - 2 * t) - 2 * t ≤ (2 * t) ^ 2 :=
      neg_log_one_sub_sub_le_sq (by linarith)
    have hlog_mul : Real.log (1 - 2 * t) * -(p / 2) - p * t ≤ 2 * p * t ^ 2 := by
      have h1 : Real.log (1 - 2 * t) * -(p / 2) - p * t =
          (p / 2) * (-Real.log (1 - 2 * t) - 2 * t) := by ring
      rw [h1]
      nlinarith
    have hnc_mul : a * t / (1 - 2 * t) - t * a ≤ 4 * a * t ^ 2 := by
      have h1 : a * t / (1 - 2 * t) - t * a = 2 * a * t ^ 2 / (1 - 2 * t) := by
        rw [div_sub' hb.ne']
        congr 1
        ring
      rw [h1]
      have hden : (1 / 2 : ℝ) ≤ 1 - 2 * t := by linarith
      have h2 : 2 * a * t ^ 2 / (1 - 2 * t) ≤ 2 * a * t ^ 2 / (1 / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
      linarith
    have hquad : 1 ≤ p + 2 * a := by linarith
    have hsq_le : p + 2 * a ≤ (p + 2 * a) ^ 2 := by nlinarith
    have hsum_le : -t * (p + a) + (Real.log (1 - 2 * t) * -(p / 2) + a * t / (1 - 2 * t)) ≤
        2 * (p + 2 * a) * t ^ 2 := by
      linarith
    have hfinal : 2 * (p + 2 * a) * t ^ 2 ≤ (2 * (p + 2 * a)) ^ 2 * t ^ 2 / 2 := by
      have : 2 * (p + 2 * a) ^ 2 * t ^ 2 = (2 * (p + 2 * a)) ^ 2 * t ^ 2 / 2 := by ring
      nlinarith [sq_nonneg t]
    exact hsum_le.trans hfinal

/-- **Repaired Corollary 1 (`cor:sub_exp_tail_bound`)**: Sharp two-regime tail bound for the
sample average of `n ≥ 1` independent sub-exponential random variables with parameters
`(2(2 + 2a), 4)` and mean `2 + a`. -/
theorem cor_sub_exp_tail_bound_repaired {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ k : Fin n, IsSubexponential (X k) (2 * (2 + 2 * a)) 4 μ)
    (hmean : ∀ k : Fin n, μ[X k] = 2 + a) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ k : Fin n, (X k ω - (2 + a))|} ≤
      2 * Real.exp (-((n : ℝ) / 8) * min (t ^ 2 / (2 + 2 * a) ^ 2) t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have ha_pos : 0 < 2 + 2 * a := by linarith
  have hthm := thm_sub_exp_tail_bound hn hindep hX ht
  simp_rw [hmean] at hthm
  have hb_eq : subExpMaxScale hn (fun _ : Fin n ↦ (4 : ℝ)) = 4 := by
    rw [subExpMaxScale_def]
    exact Finset.sup'_const _ _
  have hν_sq : (subExpRootSumSq (fun _ : Fin n ↦ 2 * (2 + 2 * a))) ^ 2 =
      (n : ℝ) * (2 * (2 + 2 * a)) ^ 2 := by
    rw [subExpRootSumSq_def, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hthresh :
      (subExpRootSumSq (fun _ : Fin n ↦ 2 * (2 + 2 * a))) ^ 2 /
        ((n : ℝ) * subExpMaxScale hn (fun _ : Fin n ↦ (4 : ℝ))) = (2 + 2 * a) ^ 2 := by
    rw [hν_sq, hb_eq]
    field_simp
    ring
  rw [hthresh] at hthm
  split_ifs at hthm with hreg
  · have hmin : min (t ^ 2 / (2 + 2 * a) ^ 2) t = t ^ 2 / (2 + 2 * a) ^ 2 := by
      refine min_eq_left ?_
      rw [div_le_iff₀ (sq_pos_of_pos ha_pos)]
      nlinarith
    have hexp : -(n : ℝ) * t ^ 2 /
        (2 * ((subExpRootSumSq (fun _ : Fin n ↦ 2 * (2 + 2 * a))) ^ 2 / (n : ℝ))) =
        -((n : ℝ) / 8) * min (t ^ 2 / (2 + 2 * a) ^ 2) t := by
      rw [hν_sq, hmin]
      field_simp
      ring
    rwa [hexp] at hthm
  · push Not at hreg
    have hmin : min (t ^ 2 / (2 + 2 * a) ^ 2) t = t := by
      refine min_eq_right ?_
      rw [le_div_iff₀ (sq_pos_of_pos ha_pos)]
      nlinarith
    have hexp : -(n : ℝ) * t / (2 * subExpMaxScale hn (fun _ : Fin n ↦ (4 : ℝ))) =
        -((n : ℝ) / 8) * min (t ^ 2 / (2 + 2 * a) ^ 2) t := by
      rw [hb_eq, hmin]
      ring
    rwa [hexp] at hthm

/-- Two-regime tail bound for the sample mean of `n ≥ 1` independent `χ²₂(a)` random variables. -/
theorem cor_chiSq_two_sample_mean_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 ≤ a)
    {X : Fin n → Ω → ℝ} (hindep : iIndepFun X μ)
    (hX : ∀ k : Fin n, HasLaw (X k) (TauCeti.Probability.noncentralChiSquaredMeasure 2 ⟨a, ha⟩) μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ k : Fin n, X k ω - (2 + a)|} ≤
      2 * Real.exp (-((n : ℝ) / 8) * min (t ^ 2 / (2 + 2 * a) ^ 2) t) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  set a_nn : ℝ≥0 := ⟨a, ha⟩
  have ha_coe : (a_nn : ℝ) = a := rfl
  have hsub : ∀ k : Fin n, IsSubexponential (X k) (2 * (2 + 2 * a)) 4 μ :=
    fun k ↦ lem_XSubExp (by norm_num : (1 : ℝ) ≤ 2) ha (hX k)
  have hmean : ∀ k : Fin n, μ[X k] = 2 + a := by
    intro k
    have h := TauCeti.Probability.integral_of_hasLaw_noncentralChiSquaredMeasure
      (l := a_nn) (by norm_num : (0 : ℝ) ≤ 2) (hX k)
    rwa [ha_coe] at h
  have hcor := cor_sub_exp_tail_bound_repaired hn ha hindep hsub hmean ht
  have hsum_eq (ω : Ω) :
      (1 / (n : ℝ)) * ∑ k : Fin n, (X k ω - (2 + a)) =
        (1 / (n : ℝ)) * ∑ k : Fin n, X k ω - (2 + a) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hsum_eq] at hcor
  exact hcor

end Papers.arxiv_2301_03371
