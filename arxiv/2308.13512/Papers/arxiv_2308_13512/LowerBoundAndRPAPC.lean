module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kanas, Krzysztof Rzadca, "A
   Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items",
   arXiv:2308.13512, https://arxiv.org/abs/2308.13512. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2308_13512.Approximation
public import Papers.arxiv_2308_13512.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2308_13512.GammaInequality
import Papers.arxiv_2308_13512.StochasticOrder
import TauCeti.Probability.Distributions.Bernoulli.Cdf

/-!
# Any-Fit Lower Bound, First-Fit Rounded (FFR), and RPAP Combined (RPAPC)

This module formalizes Sections 7 and 8 of Tomasz Kanas and Krzysztof Rzadca,
*A Poisson-Based Approximation Algorithm for Stochastic Bin Packing of Bernoulli Items*
(`arXiv:2308.13512`), together with concrete intended-domain non-vacuity witnesses:

* Section 7:
  - `counterexampleCount`, `lem_counterexample_measure`, `lem_counterexample`
    (Lemma `lem:counterexample`, `main.tex:756`): for `α ∈ (0, 1 / 2]`, there exists
    `n = Ω(α⁻¹/²)` such that `n` independent `Ber(2α, 1)` items fit in a single bin with
    probability `≥ 1 - α`.
  - `epsSeq`, `anyFitItemX`, `anyFitItemY`, `anyFitPairItems`, `anyFit_run_pairItems`,
    `th_anyFit_lower_bound` (Section 7 Theorem, `main.tex:760`): every `StochasticAnyFitPacker α`
    has `Ω(α⁻¹/²)` approximation ratio (both absolute and for arbitrarily large `OPT`).
* Section 8:
  - `roundUpSize`, `roundedBinLaw`, `IsFFRViableBin`, `isViableBin_of_ffrViable`, `ffrPack`,
    `ffr_isViablePacking`: First-Fit Rounded (FFR) definition and soundness.
  - `rpapcSubgroupInsert`, `rpapcSubgroupPack`, `RPAPParams.rpapcPack`,
    `rpapc_isViablePacking`, `cor_rpapc` (Corollary `cor:rpapc`, `main.tex:831`): RPAP Combined
    (RPAPC) produces viable packings with approximation ratio at most RPAP's.
* Concrete intended-domain non-vacuity witnesses (`nonvacuity_rpap_and_rpapc`,
  `nonvacuity_anyFit_lower_bound`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal unitInterval

public section

namespace Papers.arxiv_2308_13512

/-! ### Auxiliary stochastic monotonicity and convolution lower bounds -/

/-- Decreasing activation probability and item size increases the CDF of a scaled Bernoulli law. -/
theorem cdf_scaledBernoulli_le_of_le {p₁ p₂ : I} (hp : (p₁ : ℝ) ≤ (p₂ : ℝ))
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (t : ℝ) :
    cdf (scaledBernoulliLaw p₂ s₂) t ≤ cdf (scaledBernoulliLaw p₁ s₁) t := by
  rw [scaledBernoulliLaw_eq_bernoulliMeasure, scaledBernoulliLaw_eq_bernoulliMeasure,
    TauCeti.Probability.cdf_bernoulliMeasure, TauCeti.Probability.cdf_bernoulliMeasure]
  have hp1_lo : 0 ≤ (p₁ : ℝ) := p₁.2.1
  have hp1_hi : (p₁ : ℝ) ≤ 1 := p₁.2.2
  have hp2_lo : 0 ≤ (p₂ : ℝ) := p₂.2.1
  have hp2_hi : (p₂ : ℝ) ≤ 1 := p₂.2.2
  split_ifs <;> linarith

private theorem scaledBernoulliLaw_real_Ici_zero (p : I) {s : ℝ} (hs : 0 ≤ s) :
    (scaledBernoulliLaw p s).real (Ici 0) = 1 := by
  rw [scaledBernoulliLaw_eq_bernoulliMeasure, Measure.real,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_mem p measurableSet_Ici hs le_rfl]
  simp

private theorem scaledBernoulliLaw_real_Ici_self (p : I) {s : ℝ} (hs : 0 < s) :
    (scaledBernoulliLaw p s).real (Ici s) = (p : ℝ) := by
  rw [scaledBernoulliLaw_eq_bernoulliMeasure, Measure.real,
    ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p measurableSet_Ici le_rfl
      (not_le.mpr hs)]
  simp

private theorem conv_real_Ici_ge {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (a b : ℝ) :
    μ.real (Ici a) * ν.real (Ici b) ≤ (μ ∗ ν).real (Ici (a + b)) := by
  have hprod : (μ.prod ν).real (Ici a ×ˢ Ici b) = μ.real (Ici a) * ν.real (Ici b) := by
    rw [Measure.real, Measure.real, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← hprod, Measure.conv, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Ici]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp ↦ ?_)
  simp only [mem_preimage, mem_Ici, mem_prod] at hp ⊢
  linarith [hp.1, hp.2]

private theorem conv_real_Ioi_ge {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {a b t : ℝ} (hab : t < a + b) :
    μ.real (Ici a) * ν.real (Ici b) ≤ (μ ∗ ν).real (Ioi t) := by
  have hprod : (μ.prod ν).real (Ici a ×ˢ Ici b) = μ.real (Ici a) * ν.real (Ici b) := by
    rw [Measure.real, Measure.real, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [← hprod, Measure.conv, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun p hp ↦ ?_)
  simp only [mem_preimage, mem_Ioi, mem_prod, mem_Ici] at hp ⊢
  linarith [hp.1, hp.2]

/-! ### Section 7: Lemma `lem:counterexample` (`main.tex:756`) -/

/-- Explicit block size `n(α) = max 1 ⌊(√2 / 4) * α⁻¹/²⌋` realizing `n = Ω(α⁻¹/²)` for
Lemma `lem:counterexample` and the Section 7 Any-Fit lower bound. -/
noncomputable def counterexampleCount (α : ℝ) : ℕ :=
  max 1 ⌊(Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹⌋₊

theorem one_le_counterexampleCount (α : ℝ) : 1 ≤ counterexampleCount α :=
  le_max_left _ _

theorem counterexampleCount_ge {α : ℝ} (hα0 : 0 < α) :
    (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ ≤ (counterexampleCount α : ℝ) := by
  set x := (Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹
  have hx_pos : 0 < x := by positivity
  by_cases hx2 : x < 2
  · have h1 : (1 : ℝ) ≤ (counterexampleCount α : ℝ) := by
      exact_mod_cast one_le_counterexampleCount α
    have : (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ = x / 2 := by dsimp [x]; ring
    linarith
  · push Not at hx2
    have hfl : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have hle : (⌊x⌋₊ : ℝ) ≤ (counterexampleCount α : ℝ) := by
      exact_mod_cast le_max_right 1 ⌊x⌋₊
    have : (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ = x / 2 := by dsimp [x]; ring
    linarith

theorem counterexampleCount_le_inv_sqrt {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    (counterexampleCount α : ℝ) ≤ (Real.sqrt α)⁻¹ := by
  have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hsq_le : Real.sqrt α ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have h1_le : 1 ≤ (Real.sqrt α)⁻¹ := (one_le_inv₀ hsq_pos).mpr hsq_le
  have hfl_le : (⌊(Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹⌋₊ : ℝ) ≤ (Real.sqrt α)⁻¹ := by
    have h1 := Nat.floor_le (show 0 ≤ (Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹ by positivity)
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hcoeff : Real.sqrt 2 / 4 ≤ 1 := by linarith
    have hmul : (Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹ ≤ 1 * (Real.sqrt α)⁻¹ :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    linarith
  unfold counterexampleCount
  rw [Nat.cast_max, Nat.cast_one]
  exact max_le h1_le hfl_le

private theorem log_inv_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.log (1 / (1 - u)) ≤ 2 * u := by
  have h1mu : 0 < 1 - u := by linarith
  have hdiv : 1 / (1 - u) ≤ 1 + 2 * u := by
    rw [div_le_iff₀ h1mu]
    nlinarith
  have hlog := Real.log_le_log (div_pos one_pos h1mu) hdiv
  have hlin : Real.log (1 + 2 * u) ≤ (1 + 2 * u) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  linarith

/-- Measure-level form of Lemma `lem:counterexample`: `counterexampleCount α` independent
`Ber(2α, 1)` items form a viable bin for every `α ∈ (0, 1 / 2]`. -/
theorem lem_counterexample_measure {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    let item : BernoulliItem := ⟨2 * α, 1, by linarith, by linarith, zero_lt_one, le_rfl⟩
    IsViableBin α (List.replicate (counterexampleCount α) item) := by
  intro item
  set n := counterexampleCount α
  by_cases hn1 : n = 1
  · rw [hn1, List.replicate_one]
    exact isViableBin_singleton hα0.le item
  · have hn_ge2 : 2 ≤ n := by
      have h1 := one_le_counterexampleCount α
      omega
    set x := (Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹
    have hfl_ge2 : 2 ≤ ⌊x⌋₊ := by
      have : n = max 1 ⌊x⌋₊ := rfl
      omega
    have hn_eq_fl : n = ⌊x⌋₊ := by
      have : n = max 1 ⌊x⌋₊ := rfl
      omega
    have hx_ge2 : 2 ≤ x := by
      have h1 : (2 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hfl_ge2
      have h2 := Nat.floor_le (show 0 ≤ x by positivity)
      linarith
    have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hsq_le : Real.sqrt α ≤ Real.sqrt 2 / 8 := by
      have hmul : 2 * Real.sqrt α ≤ x * Real.sqrt α :=
        mul_le_mul_of_nonneg_right hx_ge2 hsq_pos.le
      have hxmul : x * Real.sqrt α = Real.sqrt 2 / 4 := by
        dsimp [x]
        field_simp [ne_of_gt hsq_pos]
      linarith
    have hα_le_small : α ≤ 1 / 32 := by
      have hsq2 : (Real.sqrt α) ^ 2 ≤ (Real.sqrt 2 / 8) ^ 2 :=
        pow_le_pow_left₀ hsq_pos.le hsq_le 2
      rw [Real.sq_sqrt hα0.le, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq2
      linarith
    have h2α_le : 2 * α ≤ 1 / 2 := by linarith
    have hitem_prob : (item.prob : ℝ) = 2 * α := by
      rw [item.prob_coe]
    have h2α_lt1 : (item.prob : ℝ) < 1 := by
      rw [hitem_prob]
      linarith
    have hr_nonneg : 0 ≤ Real.log (1 / (1 - (item.prob : ℝ))) := by
      apply Real.log_nonneg
      rw [one_le_div (by linarith), hitem_prob]
      linarith
    let r : ℝ≥0 := ⟨Real.log (1 / (1 - (item.prob : ℝ))), hr_nonneg⟩
    have hr_le : (r : ℝ) ≤ 4 * α := by
      change Real.log (1 / (1 - (item.prob : ℝ))) ≤ 4 * α
      rw [hitem_prob]
      have h := log_inv_one_sub_le_two_mul (by linarith : 0 ≤ 2 * α) h2α_le
      linarith
    have hn_le_x : (n : ℝ) ≤ x := by
      rw [hn_eq_fl]
      exact Nat.floor_le (show 0 ≤ x by positivity)
    have hnr_le_q : (n : ℝ) * (r : ℝ) ≤ poissonCDFInv 2 (1 - α) := by
      have hmul : (n : ℝ) * (r : ℝ) ≤ x * (4 * α) :=
        mul_le_mul hn_le_x hr_le hr_nonneg (by positivity)
      have hx4 : x * (4 * α) = Real.sqrt (2 * α) := by
        dsimp [x]
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
        calc (Real.sqrt 2 / 4) * (Real.sqrt α)⁻¹ * (4 * α)
            = Real.sqrt 2 * ((Real.sqrt α)⁻¹ * α) := by ring
          _ = Real.sqrt 2 * ((Real.sqrt α)⁻¹ * Real.sqrt α * Real.sqrt α) := by
              rw [mul_assoc, ← hsq]
          _ = Real.sqrt 2 * Real.sqrt α := by
              rw [inv_mul_cancel₀ (ne_of_gt hsq_pos), one_mul]
      have hq := poissonCDFInv_two_ge_sqrt hα0 (by linarith)
      linarith
    rw [isViableBin_iff, overflowProb_eq]
    have hbin_eq : binLaw (List.replicate n item) =
        (List.replicate n item.law).foldr (· ∗ ·) (Measure.dirac 0) := by
      induction n with
      | zero => simp [binLaw_nil]
      | succ m ih => simp [List.replicate_succ, binLaw_cons, ih]
    have hpoi_eq : (List.replicate n (scaledPoissonLaw r 1)).foldr (· ∗ ·) (Measure.dirac 0) =
        scaledPoissonLaw (List.replicate n r).sum 1 := by
      have hfold := foldr_scaledPoissonLaw (List.replicate n r) 1
      have haux : ∀ k : ℕ,
          (List.replicate k (scaledPoissonLaw r 1)).foldr (· ∗ ·) (Measure.dirac 0) =
          (List.replicate k r).foldr (fun r' μ ↦ scaledPoissonLaw r' 1 ∗ μ) (Measure.dirac 0) := by
        intro k
        induction k with
        | zero => rfl
        | succ k ih => simp [List.replicate_succ, ih]
      rw [haux, hfold]
    have hcdf : cdf (scaledPoissonLaw (List.replicate n r).sum 1) 1 ≤
        cdf (binLaw (List.replicate n item)) 1 := by
      rw [hbin_eq, ← hpoi_eq]
      refine cdf_foldr_conv_le (by simp) ?_ ?_ ?_ 1
      · intro μ hμ
        rcases List.mem_replicate.mp hμ with ⟨_, rfl⟩
        infer_instance
      · intro ν hν
        rcases List.mem_replicate.mp hν with ⟨_, rfl⟩
        infer_instance
      · intro i hi₁ hi₂ t
        simp only [List.length_replicate] at hi₁ hi₂
        simp only [List.getElem_replicate, item.law_eq]
        exact cdf_scaledPoisson_le_scaledBernoulli h2α_lt1 le_rfl item.hs_pos.le le_rfl t
    have hpoi_over : (scaledPoissonLaw (List.replicate n r).sum 1).real (Ioi 1) ≤ α := by
      rw [scaledPoissonLaw_overflow_le_iff zero_lt_one hα0 (by linarith)]
      have hfl1 : ((⌊(1 : ℝ) / 1⌋₊ : ℝ) + 1) = 2 := by norm_num
      rw [hfl1]
      have hsum : ((List.replicate n r).sum : ℝ) = (n : ℝ) * (r : ℝ) := by
        rw [List.sum_replicate, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      rw [hsum]
      exact hnr_le_q
    have hbin_over : (binLaw (List.replicate n item)).real (Ioi 1) ≤
        (scaledPoissonLaw (List.replicate n r).sum 1).real (Ioi 1) := by
      rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
      linarith
    exact hbin_over.trans hpoi_over

/-- **Lemma `lem:counterexample` (`main.tex:756`)**: for every `α ∈ (0, 1 / 2]`, letting
`n = counterexampleCount α ≥ (√2 / 8) * α⁻¹/²`, any `n` independent random variables
`X₁, …, Xₙ ~ Ber(2α, 1)` satisfy `P(∑_{i=1}^n X_i ≤ 1) ≥ 1 - α`. -/
theorem lem_counterexample {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    {X : Fin (counterexampleCount α) → Ω → ℝ}
    (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) (scaledBernoulliLaw ⟨2 * α, by linarith, by linarith⟩ 1) P) :
    (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ ≤ (counterexampleCount α : ℝ) ∧
    1 - α ≤ P.real {ω | ∑ i : Fin (counterexampleCount α), X i ω ≤ 1} := by
  refine ⟨counterexampleCount_ge hα0, ?_⟩
  let item : BernoulliItem := ⟨2 * α, 1, by linarith, by linarith, zero_lt_one, le_rfl⟩
  let bin := List.replicate (counterexampleCount α) item
  have hviab : IsViableBin α bin := lem_counterexample_measure hα0 hα_half
  have hlen : bin.length = counterexampleCount α := List.length_replicate
  let e : Fin bin.length ≃ Fin (counterexampleCount α) := Fin.castOrderIso hlen |>.toEquiv
  have hX' : HasLaw (fun ω ↦ ∑ i : Fin bin.length, X (e i) ω) (binLaw bin) P := by
    refine hasLaw_sum_binLaw bin (fun i ↦ X (e i)) (hindep.precomp e.injective) fun i ↦ ?_
    have hget : bin[i] = item := by simp [bin]
    rw [hget, item.law_eq]
    have hprob_eq : item.prob = ⟨2 * α, by linarith, by linarith⟩ := by
      ext
      exact item.prob_coe
    rw [hprob_eq]
    exact hlaw (e i)
  have hsum_eq : (fun ω ↦ ∑ i : Fin bin.length, X (e i) ω) =
      (fun ω ↦ ∑ i : Fin (counterexampleCount α), X i ω) := by
    funext ω
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum_eq] at hX'
  have hprob_eq : P.real {ω | ∑ i : Fin (counterexampleCount α), X i ω ≤ 1} =
      (binLaw bin).real (Iic 1) := by
    have hset : {ω | ∑ i : Fin (counterexampleCount α), X i ω ≤ 1} =
        (fun ω ↦ ∑ i : Fin (counterexampleCount α), X i ω) ⁻¹' Iic 1 := rfl
    rw [hset, ← hX'.map_eq, Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable hX'.aemeasurable measurableSet_Iic]
  rw [hprob_eq]
  have hover : (binLaw bin).real (Ioi 1) ≤ α := by
    rwa [isViableBin_iff, overflowProb_eq] at hviab
  have hcompl : (binLaw bin).real (Ioi 1) = 1 - (binLaw bin).real (Iic 1) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

/-! ### Section 7: `Ω(α⁻¹/²)` lower bound for every Any-Fit algorithm (`main.tex:760`) -/

/-- Decreasing sequence `ε_m = √α * (7 / 8 + 1 / 2^(m + 2))` satisfying `ε_1 = √α` and
`ε_{m+1} = ε_m - √α / 2^(m + 3)` (Section 7, `main.tex:767`). -/
noncomputable def epsSeq (α : ℝ) (m : ℕ) : ℝ :=
  Real.sqrt α * (7 / 8 + 1 / (2 : ℝ) ^ (m + 2))

theorem epsSeq_one (α : ℝ) : epsSeq α 1 = Real.sqrt α := by
  unfold epsSeq
  norm_num

theorem epsSeq_succ (α : ℝ) (m : ℕ) :
    epsSeq α (m + 1) = epsSeq α m - Real.sqrt α / (2 : ℝ) ^ (m + 3) := by
  unfold epsSeq
  have hpow : (2 : ℝ) ^ (m + 3) = 2 * (2 : ℝ) ^ (m + 2) := by
    rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
    ring
  have hne : (2 : ℝ) ^ (m + 2) ≠ 0 := by positivity
  rw [show m + 1 + 2 = m + 3 by omega, hpow]
  field_simp [hne]
  ring

theorem epsSeq_strictAnti {α : ℝ} (hα0 : 0 < α) : StrictAnti (epsSeq α) := by
  intro m₁ m₂ hlt
  unfold epsSeq
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  have hpow : (2 : ℝ) ^ (m₁ + 2) < (2 : ℝ) ^ (m₂ + 2) :=
    pow_lt_pow_right₀ one_lt_two (by omega)
  have hdiv : 1 / (2 : ℝ) ^ (m₂ + 2) < 1 / (2 : ℝ) ^ (m₁ + 2) :=
    one_div_lt_one_div_of_lt (by positivity) hpow
  nlinarith

theorem epsSeq_bounds {α : ℝ} (hα0 : 0 < α) {m : ℕ} (hm : 1 ≤ m) :
    (7 / 8 : ℝ) * Real.sqrt α < epsSeq α m ∧ epsSeq α m ≤ Real.sqrt α := by
  have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
  constructor
  · unfold epsSeq
    have hpos : 0 < 1 / (2 : ℝ) ^ (m + 2) := by positivity
    nlinarith
  · rw [← epsSeq_one α]
    exact (epsSeq_strictAnti hα0).antitone hm

/-- The `i`-th large stochastic item `X_i ~ Ber(3α / 2, 1 - ε_{2i + 1})` in the Section 7
adversarial Any-Fit sequence (0-indexed). -/
noncomputable def anyFitItemX {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (i : ℕ) :
    BernoulliItem where
  p := (3 / 2) * α
  s := 1 - epsSeq α (2 * i + 1)
  hp_pos := by linarith
  hp_le := by linarith
  hs_pos := by
    have hle := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 1)).2
    have hsq : Real.sqrt α < 1 := by
      rw [Real.sqrt_lt' one_pos]
      linarith
    linarith
  hs_le := by
    have hpos : 0 < epsSeq α (2 * i + 1) := by
      have hlo := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 1)).1
      have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
      linarith
    linarith

/-- The `i`-th deterministic filler item `Y_i ~ Ber(1, ε_{2i + 2})` in the Section 7
adversarial Any-Fit sequence (0-indexed). -/
noncomputable def anyFitItemY {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (i : ℕ) :
    BernoulliItem where
  p := 1
  s := epsSeq α (2 * i + 2)
  hp_pos := zero_lt_one
  hp_le := le_rfl
  hs_pos := by
    have hlo := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 2)).1
    have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    linarith
  hs_le := by
    have hle := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 2)).2
    have hsq : Real.sqrt α ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    linarith

/-- The interleaved adversarial sequence `X_0, Y_0, X_1, Y_1, …, X_{t-1}, Y_{t-1}`. -/
noncomputable def anyFitPairItems {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) :
    ℕ → List BernoulliItem
  | 0 => []
  | t + 1 => anyFitPairItems hα0 hα_half t ++
      [anyFitItemX hα0 hα_half t, anyFitItemY hα0 hα_half t]

private theorem isViableBin_pairXY {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (i : ℕ) :
    IsViableBin α [anyFitItemX hα0 hα_half i, anyFitItemY hα0 hα_half i] := by
  refine isViableBin_of_sum_sizes_le_one hα0.le ?_
  have hlt : epsSeq α (2 * i + 2) < epsSeq α (2 * i + 1) :=
    epsSeq_strictAnti hα0 (by omega)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    anyFitItemX, anyFitItemY]
  linarith

private theorem not_isViableBin_pairXY_X {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    {i j : ℕ} (hij : i < j) :
    ¬ IsViableBin α [anyFitItemX hα0 hα_half i, anyFitItemY hα0 hα_half i,
      anyFitItemX hα0 hα_half j] := by
  rw [isViableBin_iff, overflowProb_eq, not_le]
  set Xi := anyFitItemX hα0 hα_half i
  set Yi := anyFitItemY hα0 hα_half i
  set Xj := anyFitItemX hα0 hα_half j
  have hlaw_eq : binLaw [Xi, Yi, Xj] = Xi.law ∗ (Yi.law ∗ Xj.law) := by
    simp [binLaw_cons, binLaw_nil]
  rw [hlaw_eq]
  have hgt : 1 < 0 + (Yi.s + Xj.s) := by
    have hlt : epsSeq α (2 * j + 1) < epsSeq α (2 * i + 2) :=
      epsSeq_strictAnti hα0 (by omega)
    dsimp only [Yi, Xj, anyFitItemY, anyFitItemX]
    linarith
  have h1 := conv_real_Ioi_ge (μ := Xi.law) (ν := Yi.law ∗ Xj.law) hgt
  have h2 := conv_real_Ici_ge (μ := Yi.law) (ν := Xj.law) Yi.s Xj.s
  have hXi : Xi.law.real (Ici 0) = 1 := by
    rw [Xi.law_eq]
    exact scaledBernoulliLaw_real_Ici_zero Xi.prob Xi.hs_pos.le
  have hYi : Yi.law.real (Ici Yi.s) = 1 := by
    rw [Yi.law_eq, scaledBernoulliLaw_real_Ici_self Yi.prob Yi.hs_pos, Yi.prob_coe]
    rfl
  have hXj : Xj.law.real (Ici Xj.s) = (3 / 2) * α := by
    rw [Xj.law_eq, scaledBernoulliLaw_real_Ici_self Xj.prob Xj.hs_pos, Xj.prob_coe]
    rfl
  rw [hXi, one_mul] at h1
  rw [hYi, hXj, one_mul] at h2
  linarith

private theorem not_isViableBin_pairXY_Y {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (i j : ℕ) :
    ¬ IsViableBin α [anyFitItemX hα0 hα_half i, anyFitItemY hα0 hα_half i,
      anyFitItemY hα0 hα_half j] := by
  rw [isViableBin_iff, overflowProb_eq, not_le]
  set Xi := anyFitItemX hα0 hα_half i
  set Yi := anyFitItemY hα0 hα_half i
  set Yj := anyFitItemY hα0 hα_half j
  have hlaw_eq : binLaw [Xi, Yi, Yj] = Xi.law ∗ (Yi.law ∗ Yj.law) := by
    simp [binLaw_cons, binLaw_nil]
  rw [hlaw_eq]
  have hgt : 1 < Xi.s + (Yi.s + Yj.s) := by
    have hhi := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 1)).2
    have hlo1 := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * i + 2)).1
    have hlo2 := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * j + 2)).1
    have hsq : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    dsimp only [Xi, Yi, Yj, anyFitItemX, anyFitItemY]
    linarith
  have h1 := conv_real_Ioi_ge (μ := Xi.law) (ν := Yi.law ∗ Yj.law) hgt
  have h2 := conv_real_Ici_ge (μ := Yi.law) (ν := Yj.law) Yi.s Yj.s
  have hXi : Xi.law.real (Ici Xi.s) = (3 / 2) * α := by
    rw [Xi.law_eq, scaledBernoulliLaw_real_Ici_self Xi.prob Xi.hs_pos, Xi.prob_coe]
    rfl
  have hYi : Yi.law.real (Ici Yi.s) = 1 := by
    rw [Yi.law_eq, scaledBernoulliLaw_real_Ici_self Yi.prob Yi.hs_pos, Yi.prob_coe]
    rfl
  have hYj : Yj.law.real (Ici Yj.s) = 1 := by
    rw [Yj.law_eq, scaledBernoulliLaw_real_Ici_self Yj.prob Yj.hs_pos, Yj.prob_coe]
    rfl
  rw [hYi, hYj, one_mul] at h2
  have hle1 : (3 / 2) * α * 1 ≤
      Xi.law.real (Ici Xi.s) * (Yi.law ∗ Yj.law).real (Ici (Yi.s + Yj.s)) := by
    rw [hXi]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  linarith

private theorem runFrom_append {α : ℝ} (A : StochasticAnyFitPacker α)
    (hist : List BernoulliItem) (bins : List (List BernoulliItem))
    (l₁ l₂ : List BernoulliItem) :
    A.runFrom hist bins (l₁ ++ l₂) = A.runFrom (hist ++ l₁) (A.runFrom hist bins l₁) l₂ := by
  induction l₁ generalizing hist bins with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, StochasticAnyFitPacker.runFrom_cons, ih, List.append_assoc,
      List.nil_append]

/-- Every `StochasticAnyFitPacker α` packs `anyFitPairItems hα0 hα_half t` into exactly `t`
paired bins `[[X_0, Y_0], …, [X_{t-1}, Y_{t-1}]]`. -/
theorem anyFit_run_pairItems {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (A : StochasticAnyFitPacker α) (t : ℕ) :
    A.run (anyFitPairItems hα0 hα_half t) =
      (List.range t).map (fun i ↦ [anyFitItemX hα0 hα_half i, anyFitItemY hα0 hα_half i]) := by
  induction t with
  | zero => simp [anyFitPairItems, StochasticAnyFitPacker.run_eq]
  | succ t ih =>
    set B := (List.range t).map (fun i ↦ [anyFitItemX hα0 hα_half i, anyFitItemY hα0 hα_half i])
    set Xt := anyFitItemX hα0 hα_half t
    set Yt := anyFitItemY hα0 hα_half t
    rw [anyFitPairItems, StochasticAnyFitPacker.run_eq, runFrom_append,
      ← StochasticAnyFitPacker.run_eq, ih]
    simp only [StochasticAnyFitPacker.runFrom_cons, StochasticAnyFitPacker.runFrom_nil,
      List.nil_append]
    have hstepX : A.step (anyFitPairItems hα0 hα_half t) B Xt = B ++ [[Xt]] := by
      rcases A.step_spec (anyFitPairItems hα0 hα_half t) B Xt with ⟨k, hk, hv, _⟩ | ⟨_, heq⟩
      · exfalso
        have hk' : k < t := by simpa [B] using hk
        have hget : B[k] = [anyFitItemX hα0 hα_half k, anyFitItemY hα0 hα_half k] := by
          simp [B]
        rw [hget] at hv
        exact not_isViableBin_pairXY_X hα0 hα_half hk' hv
      · exact heq
    rw [hstepX]
    have hstepY : A.step (anyFitPairItems hα0 hα_half t ++ [Xt]) (B ++ [[Xt]]) Yt =
        B ++ [[Xt, Yt]] := by
      rcases A.step_spec (anyFitPairItems hα0 hα_half t ++ [Xt]) (B ++ [[Xt]]) Yt with
        ⟨k, hk, hv, heq⟩ | ⟨hall, _⟩
      · have hlenB : B.length = t := by simp [B]
        have hk_le : k ≤ t := by
          simp only [List.length_append, hlenB, List.length_singleton] at hk
          omega
        rcases lt_or_eq_of_le hk_le with hlt | hkt
        · exfalso
          have hget : (B ++ [[Xt]])[k] =
              [anyFitItemX hα0 hα_half k, anyFitItemY hα0 hα_half k] := by
            rw [List.getElem_append_left (by omega)]
            simp [B]
          rw [hget] at hv
          exact not_isViableBin_pairXY_Y hα0 hα_half k t hv
        · subst hkt
          rw [heq]
          have hget : (B ++ [[Xt]])[k] = [Xt] := by
            rw [List.getElem_append_right (by omega)]
            simp [hlenB]
          rw [hget, ← hlenB]
          have hset : ∀ (ls : List (List BernoulliItem)) (a b : List BernoulliItem),
              (ls ++ [a]).set ls.length b = ls ++ [b] := by
            intro ls a b
            induction ls with
            | nil => rfl
            | cons x xs ih => simp [ih]
          exact hset B [Xt] [Xt, Yt]
      · exfalso
        have hmem : [Xt] ∈ B ++ [[Xt]] := List.mem_append_right B (List.mem_singleton_self [Xt])
        exact hall [Xt] hmem (isViableBin_pairXY hα0 hα_half t)
    rw [hstepY, List.range_succ, List.map_append, List.map_singleton]

private theorem perm_range_X_append_Y {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (t : ℕ) :
    ((List.range t).map (anyFitItemX hα0 hα_half) ++
      (List.range t).map (anyFitItemY hα0 hα_half)).Perm
      (anyFitPairItems hα0 hα_half t) := by
  induction t with
  | zero => simp [anyFitPairItems]
  | succ t ih =>
    simp only [anyFitPairItems, List.range_succ, List.map_append, List.map_singleton]
    have h1 : (((List.range t).map (anyFitItemX hα0 hα_half) ++ [anyFitItemX hα0 hα_half t]) ++
        ((List.range t).map (anyFitItemY hα0 hα_half) ++ [anyFitItemY hα0 hα_half t])).Perm
        (((List.range t).map (anyFitItemX hα0 hα_half) ++
          (List.range t).map (anyFitItemY hα0 hα_half)) ++
          [anyFitItemX hα0 hα_half t, anyFitItemY hα0 hα_half t]) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left _ ?_
      have hcomm : ([anyFitItemX hα0 hα_half t] ++
          (List.range t).map (anyFitItemY hα0 hα_half)).Perm
          ((List.range t).map (anyFitItemY hα0 hα_half) ++ [anyFitItemX hα0 hα_half t]) :=
        List.perm_append_comm
      simpa [List.append_assoc] using hcomm.append_right [anyFitItemY hα0 hα_half t]
    exact h1.trans (ih.append_right _)

private theorem flatten_blocks_range (K N : ℕ) :
    ((List.range K).map fun r ↦ (List.range N).map fun j ↦ r * N + j).flatten =
      List.range (K * N) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, ih, Nat.succ_mul, List.range_add]

private theorem optBins_pairItems_le {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (K : ℕ) :
    optBins α (anyFitPairItems hα0 hα_half (K * counterexampleCount α)) ≤ 2 * K := by
  set N := counterexampleCount α
  let bX : ℕ → List BernoulliItem :=
    fun r ↦ (List.range N).map fun j ↦ anyFitItemX hα0 hα_half (r * N + j)
  let bY : ℕ → List BernoulliItem :=
    fun r ↦ (List.range N).map fun j ↦ anyFitItemY hα0 hα_half (r * N + j)
  let packing := (List.range K).map bX ++ (List.range K).map bY
  have hlen : packing.length = 2 * K := by
    simp only [packing, List.length_append, List.length_map, List.length_range]
    omega
  have hperm : packing.flatten.Perm (anyFitPairItems hα0 hα_half (K * N)) := by
    have hflX : ((List.range K).map bX).flatten =
        (List.range (K * N)).map (anyFitItemX hα0 hα_half) := by
      have h1 := congr_arg (List.map (anyFitItemX hα0 hα_half)) (flatten_blocks_range K N)
      simpa [bX, List.map_flatten, List.map_map, Function.comp_def] using h1
    have hflY : ((List.range K).map bY).flatten =
        (List.range (K * N)).map (anyFitItemY hα0 hα_half) := by
      have h1 := congr_arg (List.map (anyFitItemY hα0 hα_half)) (flatten_blocks_range K N)
      simpa [bY, List.map_flatten, List.map_map, Function.comp_def] using h1
    rw [List.flatten_append, hflX, hflY]
    exact perm_range_X_append_Y hα0 hα_half (K * N)
  have hviab : ∀ b ∈ packing, IsViableBin α b := by
    intro b hb
    rcases List.mem_append.mp hb with hbX | hbY
    · rcases List.mem_map.mp hbX with ⟨r, _, rfl⟩
      let refItem : BernoulliItem := ⟨2 * α, 1, by linarith, by linarith, zero_lt_one, le_rfl⟩
      have href : IsViableBin α (List.replicate N refItem) :=
        lem_counterexample_measure hα0 hα_half
      rw [isViableBin_iff, overflowProb_eq] at href ⊢
      have hbin_eq : ∀ ls : List BernoulliItem,
          binLaw ls = (ls.map BernoulliItem.law).foldr (· ∗ ·) (Measure.dirac 0) := by
        intro ls
        induction ls with
        | nil => simp [binLaw_nil]
        | cons x xs ih => simp [binLaw_cons, ih]
      have hcdf : cdf (binLaw (List.replicate N refItem)) 1 ≤ cdf (binLaw (bX r)) 1 := by
        rw [hbin_eq, hbin_eq]
        refine cdf_foldr_conv_le (by simp [bX]) ?_ ?_ ?_ 1
        · intro μ hμ
          rcases List.mem_map.mp hμ with ⟨x, _, rfl⟩
          infer_instance
        · intro ν hν
          rcases List.mem_map.mp hν with ⟨x, _, rfl⟩
          infer_instance
        · intro i hi₁ hi₂ t
          simp only [List.length_map, List.length_replicate, bX, List.length_range] at hi₁ hi₂
          simp only [List.getElem_map, List.getElem_replicate, bX, List.getElem_range]
          rw [(anyFitItemX hα0 hα_half (r * N + i)).law_eq, refItem.law_eq]
          refine cdf_scaledBernoulli_le_of_le (by
            rw [(anyFitItemX hα0 hα_half (r * N + i)).prob_coe, refItem.prob_coe]
            change (3 / 2) * α ≤ 2 * α
            linarith)
            (anyFitItemX hα0 hα_half _).hs_pos.le (anyFitItemX hα0 hα_half _).hs_le t
      have hover_le :
          (binLaw (bX r)).real (Ioi 1) ≤ (binLaw (List.replicate N refItem)).real (Ioi 1) := by
        rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
          probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
        linarith
      exact hover_le.trans href
    · rcases List.mem_map.mp hbY with ⟨r, _, rfl⟩
      refine isViableBin_of_sum_sizes_le_one hα0.le ?_
      have hsum_le : ((bY r).map BernoulliItem.s).sum ≤ (N : ℝ) * Real.sqrt α := by
        have h1 : ((bY r).map BernoulliItem.s).sum ≤
            ((bY r).map fun _ ↦ Real.sqrt α).sum := by
          have aux : ∀ ls : List BernoulliItem, (∀ x ∈ ls, x.s ≤ Real.sqrt α) →
              (ls.map BernoulliItem.s).sum ≤ (ls.map fun _ ↦ Real.sqrt α).sum := by
            intro ls hls
            induction ls with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons]
              linarith [hls x List.mem_cons_self, ih fun y hy ↦ hls y (List.mem_cons_of_mem x hy)]
          refine aux (bY r) fun x hx ↦ ?_
          rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
          exact (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * (r * N + j) + 2)).2
        have h2 : ((bY r).map fun _ ↦ Real.sqrt α).sum = (N : ℝ) * Real.sqrt α := by
          rw [List.map_const', List.sum_replicate, nsmul_eq_mul]
          simp [bY]
        linarith
      have hNle := counterexampleCount_le_inv_sqrt hα0 hα_half
      have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
      have hmul : (N : ℝ) * Real.sqrt α ≤ (Real.sqrt α)⁻¹ * Real.sqrt α :=
        mul_le_mul_of_nonneg_right hNle hsq_pos.le
      rw [inv_mul_cancel₀ (ne_of_gt hsq_pos)] at hmul
      linarith
  have hopt := optBins_le_length ⟨hperm, hviab⟩
  omega

private theorem optBins_pairItems_ge {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2) (K : ℕ) :
    (7 * Real.sqrt 2 / 192) * (K : ℝ) ≤
      (optBins α (anyFitPairItems hα0 hα_half (K * counterexampleCount α)) : ℝ) := by
  set N := counterexampleCount α
  set items := anyFitPairItems hα0 hα_half (K * N)
  obtain ⟨optPack, hopt_viab, hopt_len⟩ := exists_opt_viablePacking hα0.le items
  have hsum_ge : (7 * Real.sqrt 2 / 64) * (K : ℝ) ≤ (items.map BernoulliItem.expected).sum := by
    have hperm := (perm_range_X_append_Y hα0 hα_half (K * N)).symm
    rw [(hperm.map BernoulliItem.expected).sum_eq, List.map_append, List.sum_append]
    have hX_nn : 0 ≤ (((List.range (K * N)).map (anyFitItemX hα0 hα_half)).map
        BernoulliItem.expected).sum := by
      refine List.sum_nonneg fun v hv ↦ ?_
      rcases List.mem_map.mp hv with ⟨x, _, rfl⟩
      rw [x.expected_eq]
      exact mul_nonneg x.hp_pos.le x.hs_pos.le
    have hY_ge : (K * N : ℝ) * ((7 / 8) * Real.sqrt α) ≤
        (((List.range (K * N)).map (anyFitItemY hα0 hα_half)).map
          BernoulliItem.expected).sum := by
      have aux : ∀ ls : List ℕ,
          (ls.length : ℝ) * ((7 / 8) * Real.sqrt α) ≤
            ((ls.map (anyFitItemY hα0 hα_half)).map BernoulliItem.expected).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons m ms ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
            List.map_cons, List.sum_cons]
          have hlo := (epsSeq_bounds hα0 (by omega : 1 ≤ 2 * m + 2)).1
          have hexp : (anyFitItemY hα0 hα_half m).expected = epsSeq α (2 * m + 2) := by
            rw [(anyFitItemY hα0 hα_half m).expected_eq]
            simp [anyFitItemY]
          linarith
      simpa using aux (List.range (K * N))
    have hNge := counterexampleCount_ge hα0
    have hsq_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hprod : (7 * Real.sqrt 2 / 64) * (K : ℝ) ≤
        (K : ℝ) * (N : ℝ) * ((7 / 8) * Real.sqrt α) := by
      have h1 : (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ * ((7 / 8) * Real.sqrt α) ≤
          (N : ℝ) * ((7 / 8) * Real.sqrt α) :=
        mul_le_mul_of_nonneg_right hNge (by positivity)
      have hcancel : (Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹ * ((7 / 8) * Real.sqrt α) =
          7 * Real.sqrt 2 / 64 := by
        field_simp [ne_of_gt hsq_pos]
        ring
      have h2 := mul_le_mul_of_nonneg_left (hcancel ▸ h1) (Nat.cast_nonneg K)
      linarith
    have hcast : ((K * N : ℕ) : ℝ) = (K : ℝ) * (N : ℝ) := Nat.cast_mul K N
    linarith
  have hsum_le : (items.map BernoulliItem.expected).sum ≤ 3 * (optBins α items : ℝ) := by
    have hperm_sum : (items.map BernoulliItem.expected).sum =
        (optPack.flatten.map BernoulliItem.expected).sum :=
      (hopt_viab.perm.symm.map BernoulliItem.expected).sum_eq
    have hfrac : (1 + α) / (1 - α) ≤ 3 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hbin_ub : ∀ b ∈ optPack, (b.map BernoulliItem.expected).sum ≤ 3 := fun b hb ↦
      (expectation_le_of_overflowProb_le (by linarith)
        ((isViableBin_iff α b).mp (hopt_viab.viable b hb))).trans hfrac
    rw [hperm_sum, ← hopt_len]
    clear hopt_viab hopt_len hperm_sum hsum_ge
    induction optPack with
    | nil => simp
    | cons b bs ih =>
      simp only [List.flatten_cons, List.map_append, List.sum_append, List.length_cons,
        Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have h1 := hbin_ub b List.mem_cons_self
      have h2 := ih fun b' hb' ↦ hbin_ub b' (List.mem_cons_of_mem b hb')
      linarith
  linarith

/-- **Section 7 Theorem (`main.tex:760`)**: every online Any-Fit algorithm for stochastic bin
packing of scaled Bernoulli items has `Ω(α⁻¹/²)` approximation ratio (both absolute and for
arbitrarily large `OPT`). Explicitly, for every `α ∈ (0, 1 / 2]`, every `StochasticAnyFitPacker α`,
and every lower threshold `B : ℕ`, there exists an input instance `items` with `B ≤ optBins α items`
and `0 < optBins α items` such that
`(A.run items).length ≥ (√2 / 16) * α⁻¹/² * optBins α items`. -/
theorem th_anyFit_lower_bound {α : ℝ} (hα0 : 0 < α) (hα_half : α ≤ 1 / 2)
    (A : StochasticAnyFitPacker α) (B : ℕ) :
    ∃ items : List BernoulliItem,
      0 < optBins α items ∧ B ≤ optBins α items ∧
      (Real.sqrt 2 / 16) * (Real.sqrt α)⁻¹ * (optBins α items : ℝ) ≤
        ((A.run items).length : ℝ) := by
  let K : ℕ := max 1 (⌈(B : ℝ) / (7 * Real.sqrt 2 / 192)⌉₊)
  have hK_pos : 1 ≤ K := le_max_left _ _
  let items := anyFitPairItems hα0 hα_half (K * counterexampleCount α)
  refine ⟨items, ?_, ?_, ?_⟩
  · have hge := optBins_pairItems_ge hα0 hα_half K
    have hK_rpos : (0 : ℝ) < (K : ℝ) := by
      exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hK_pos)
    have hpos : (0 : ℝ) < (optBins α items : ℝ) := by
      have hc : (0 : ℝ) < 7 * Real.sqrt 2 / 192 := by positivity
      linarith [mul_pos hc hK_rpos]
    exact_mod_cast hpos
  · have hge := optBins_pairItems_ge hα0 hα_half K
    have hc : (0 : ℝ) < 7 * Real.sqrt 2 / 192 := by positivity
    have hK_ge : (B : ℝ) / (7 * Real.sqrt 2 / 192) ≤ (K : ℝ) := by
      have h1 : (B : ℝ) / (7 * Real.sqrt 2 / 192) ≤
          (⌈(B : ℝ) / (7 * Real.sqrt 2 / 192)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(B : ℝ) / (7 * Real.sqrt 2 / 192)⌉₊ : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast le_max_right 1 _
      linarith
    have hB_le : (B : ℝ) ≤ (7 * Real.sqrt 2 / 192) * (K : ℝ) := by
      have := (div_le_iff₀ hc).mp hK_ge
      linarith
    exact_mod_cast (hB_le.trans hge)
  · have hrun : (A.run items).length = K * counterexampleCount α := by
      rw [anyFit_run_pairItems hα0 hα_half A (K * counterexampleCount α)]
      simp
    have hopt_le : (optBins α items : ℝ) ≤ 2 * (K : ℝ) := by
      exact_mod_cast optBins_pairItems_le hα0 hα_half K
    have hN_ge := counterexampleCount_ge hα0
    rw [hrun, Nat.cast_mul]
    have hcoeff_nn : 0 ≤ (Real.sqrt 2 / 16) * (Real.sqrt α)⁻¹ := by positivity
    calc (Real.sqrt 2 / 16) * (Real.sqrt α)⁻¹ * (optBins α items : ℝ)
        ≤ (Real.sqrt 2 / 16) * (Real.sqrt α)⁻¹ * (2 * (K : ℝ)) :=
          mul_le_mul_of_nonneg_left hopt_le hcoeff_nn
      _ = (K : ℝ) * ((Real.sqrt 2 / 8) * (Real.sqrt α)⁻¹) := by ring
      _ ≤ (K : ℝ) * (counterexampleCount α : ℝ) :=
          mul_le_mul_of_nonneg_left hN_ge (Nat.cast_nonneg K)

/-! ### Section 8: First-Fit Rounded (FFR) and RPAP Combined (RPAPC) (`cor:rpapc`) -/

/-- Round up a real size `s` to the least integer multiple `k * ε ≥ s` (`main.tex:819`). -/
noncomputable def roundUpSize (ε s : ℝ) : ℝ :=
  (⌈s / ε⌉₊ : ℝ) * ε

theorem le_roundUpSize {ε s : ℝ} (hε : 0 < ε) : s ≤ roundUpSize ε s := by
  unfold roundUpSize
  have h := Nat.le_ceil (s / ε)
  have hmul := mul_le_mul_of_nonneg_right h hε.le
  rwa [div_mul_cancel₀ s (ne_of_gt hε)] at hmul

theorem roundUpSize_min {ε s : ℝ} (hε : 0 < ε) {k : ℕ} :
    roundUpSize ε s ≤ (k : ℝ) * ε ↔ s ≤ (k : ℝ) * ε := by
  unfold roundUpSize
  rw [mul_le_mul_iff_left₀ hε, Nat.cast_le, Nat.ceil_le, div_le_iff₀ hε]

/-- Exact distribution of the independent sum of rounded scaled Bernoulli items
`X̂_i ~ Ber(p_i, roundUpSize ε s_i)` in a bin. -/
noncomputable def roundedBinLaw (ε : ℝ) : List BernoulliItem → Measure ℝ
  | [] => Measure.dirac 0
  | x :: xs => scaledBernoulliLaw x.prob (roundUpSize ε x.s) ∗ roundedBinLaw ε xs

instance instIsProbabilityMeasure_roundedBinLaw (ε : ℝ) (bin : List BernoulliItem) :
    IsProbabilityMeasure (roundedBinLaw ε bin) := by
  induction bin with
  | nil =>
    unfold roundedBinLaw
    infer_instance
  | cons x xs ih =>
    unfold roundedBinLaw
    infer_instance

/-- FFR viability predicate: the independent sum of `ε`-rounded items overflows `1` with
probability at most `α`. -/
def IsFFRViableBin (α ε : ℝ) (bin : List BernoulliItem) : Prop :=
  (roundedBinLaw ε bin).real (Ioi 1) ≤ α

/-- Rounding up sizes is stochastically conservative: every FFR-viable bin is genuinely viable. -/
theorem isViableBin_of_ffrViable {α ε : ℝ} (hε : 0 < ε) {bin : List BernoulliItem}
    (hffr : IsFFRViableBin α ε bin) :
    IsViableBin α bin := by
  have hcdf : ∀ t, cdf (roundedBinLaw ε bin) t ≤ cdf (binLaw bin) t := by
    clear hffr
    induction bin with
    | nil =>
      intro t
      rw [roundedBinLaw, binLaw_nil]
    | cons x xs ih =>
      intro t
      rw [roundedBinLaw, binLaw_cons, x.law_eq]
      exact cdf_conv_le_of_cdf_le
        (cdf_scaledBernoulli_le_of_le le_rfl x.hs_pos.le (le_roundUpSize hε)) ih t
  rw [isViableBin_iff, overflowProb_eq]
  rw [IsFFRViableBin] at hffr
  have h1 : (binLaw bin).real (Ioi 1) = 1 - cdf (binLaw bin) 1 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  have h2 : (roundedBinLaw ε bin).real (Ioi 1) = 1 - cdf (roundedBinLaw ε bin) 1 := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  linarith [hcdf 1]

/-- First-Fit Rounded (FFR) insertion step. -/
noncomputable def ffrInsert (α ε : ℝ) (item : BernoulliItem) :
    List (List BernoulliItem) → List (List BernoulliItem)
  | [] => [[item]]
  | b :: bs =>
    let _ := Classical.dec (IsFFRViableBin α ε (b ++ [item]))
    if IsFFRViableBin α ε (b ++ [item]) then
      (b ++ [item]) :: bs
    else
      b :: ffrInsert α ε item bs

/-- First-Fit Rounded (FFR) online algorithm (Section 8, `main.tex:819`). -/
noncomputable def ffrPack (α ε : ℝ) (items : List BernoulliItem) : List (List BernoulliItem) :=
  items.foldl (fun bins item ↦ ffrInsert α ε item bins) []

private theorem ffrInsert_perm (α ε : ℝ) (item : BernoulliItem) (bins : List (List BernoulliItem)) :
    (ffrInsert α ε item bins).flatten.Perm (bins.flatten ++ [item]) := by
  classical
  induction bins with
  | nil => simp [ffrInsert]
  | cons b bs ih =>
    unfold ffrInsert
    by_cases h : IsFFRViableBin α ε (b ++ [item])
    · simp only [h, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b List.perm_append_comm
    · simp only [h, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b ih

private theorem ffrInsert_viable {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (item : BernoulliItem)
    {bins : List (List BernoulliItem)} (hbins : ∀ b ∈ bins, IsViableBin α b) :
    ∀ b ∈ ffrInsert α ε item bins, IsViableBin α b := by
  classical
  induction bins with
  | nil =>
    intro b hb
    simp only [ffrInsert, List.mem_singleton] at hb
    subst hb
    exact isViableBin_singleton hα item
  | cons b₀ bs ih =>
    intro b hb
    unfold ffrInsert at hb
    by_cases h : IsFFRViableBin α ε (b₀ ++ [item])
    · simp only [h, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact isViableBin_of_ffrViable hε h
      · exact hbins b (List.mem_cons_of_mem b₀ hb)
    · simp only [h, ↓reduceIte, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact hbins b List.mem_cons_self
      · exact ih (fun b' hb' ↦ hbins b' (List.mem_cons_of_mem b₀ hb')) b hb

/-- First-Fit Rounded (FFR) always produces a viable packing for `α ≥ 0` and `ε > 0`. -/
theorem ffr_isViablePacking {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε) (items : List BernoulliItem) :
    IsViablePacking α items (ffrPack α ε items) := by
  have aux : ∀ (bins : List (List BernoulliItem)) (ls : List BernoulliItem),
      (∀ b ∈ bins, IsViableBin α b) →
      (ls.foldl (fun bs x ↦ ffrInsert α ε x bs) bins).flatten.Perm (bins.flatten ++ ls) ∧
      ∀ b ∈ ls.foldl (fun bs x ↦ ffrInsert α ε x bs) bins, IsViableBin α b := by
    intro bins ls hbins
    induction ls generalizing bins with
    | nil => exact ⟨by simp, hbins⟩
    | cons x xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨hperm, hviab⟩ := ih (ffrInsert α ε x bins) (ffrInsert_viable hα hε x hbins)
      refine ⟨hperm.trans ?_, hviab⟩
      simpa [List.append_assoc] using (ffrInsert_perm α ε x bins).append_right xs
  obtain ⟨hperm, hviab⟩ := aux [] items (by simp)
  exact ⟨by simpa [ffrPack] using hperm, hviab⟩

/-- RPAPC subgroup insertion step (Section 8, `main.tex:825–829`): inserts `item` into the first
open bin where either the RPAP deterministic weight sum stays `≤ 1` or the rounded-item bin is
FFR-viable; otherwise opens a new singleton bin. -/
noncomputable def rpapcSubgroupInsert (α ε : ℝ) (w : BernoulliItem → ℝ) (item : BernoulliItem) :
    List (List BernoulliItem) → List (List BernoulliItem)
  | [] => [[item]]
  | b :: bs =>
    let _ := Classical.dec ((b.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b ++ [item]))
    if (b.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b ++ [item]) then
      (b ++ [item]) :: bs
    else
      b :: rpapcSubgroupInsert α ε w item bs

/-- Pack a single subgroup with RPAPC. -/
noncomputable def rpapcSubgroupPack (α ε : ℝ) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) : List (List BernoulliItem) :=
  items.foldl (fun bins item ↦ rpapcSubgroupInsert α ε w item bins) []

/-- RPAP Combined (RPAPC, Section 8 of `arXiv:2308.13512`): classifies items into the same
subgroups as RPAP and packs each subgroup using `rpapcSubgroupPack`. -/
noncomputable def RPAPParams.rpapcPack (P : RPAPParams) (ε : ℝ) (items : List BernoulliItem) :
    RPAPParams.RPAPResult where
  confidentBins := rpapcSubgroupPack P.α ε (fun x ↦ x.s) (P.confidentItems items)
  minorBins := rpapcSubgroupPack P.α ε (fun x ↦ x.p * x.s / P.mu0) (P.minorItems items)
  standardBins := fun k ↦
    rpapcSubgroupPack P.α ε (fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k)
      (P.standardItems k items)

private theorem rpapcSubgroupInsert_perm (α ε : ℝ) (w : BernoulliItem → ℝ) (item : BernoulliItem)
    (bins : List (List BernoulliItem)) :
    (rpapcSubgroupInsert α ε w item bins).flatten.Perm (bins.flatten ++ [item]) := by
  classical
  induction bins with
  | nil => simp [rpapcSubgroupInsert]
  | cons b bs ih =>
    unfold rpapcSubgroupInsert
    by_cases h : (b.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b ++ [item])
    · simp only [h, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b List.perm_append_comm
    · simp only [h, ↓reduceIte, List.flatten_cons, List.append_assoc]
      exact List.Perm.append_left b ih

private theorem rpapcSubgroupPack_perm (α ε : ℝ) (w : BernoulliItem → ℝ)
    (items : List BernoulliItem) :
    (rpapcSubgroupPack α ε w items).flatten.Perm items := by
  have aux : ∀ (bins : List (List BernoulliItem)) (ls : List BernoulliItem),
      (ls.foldl (fun bs x ↦ rpapcSubgroupInsert α ε w x bs) bins).flatten.Perm
        (bins.flatten ++ ls) := by
    intro bins ls
    induction ls generalizing bins with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      refine (ih (rpapcSubgroupInsert α ε w x bins)).trans ?_
      simpa [List.append_assoc] using (rpapcSubgroupInsert_perm α ε w x bins).append_right xs
  simpa [rpapcSubgroupPack] using aux [] items

private theorem rpapcSubgroupInsert_pairwise {α ε : ℝ} {w : BernoulliItem → ℝ}
    {item : BernoulliItem} (hw : 0 ≤ w item) {bins : List (List BernoulliItem)}
    (hpw : bins.Pairwise fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum) :
    (rpapcSubgroupInsert α ε w item bins).Pairwise
      fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum := by
  classical
  induction bins with
  | nil => simp [rpapcSubgroupInsert]
  | cons b bs ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hb_bs, hbs_pw⟩
    unfold rpapcSubgroupInsert
    by_cases h : (b.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b ++ [item])
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, hbs_pw⟩
      have h1 := hb_bs b' hb'
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
      linarith
    · simp only [h, ↓reduceIte, List.pairwise_cons]
      have hnot_le : 1 < (b.map w).sum + w item := lt_of_not_ge (fun hle ↦ h (Or.inl hle))
      refine ⟨fun b' hb' ↦ ?_, ih hbs_pw⟩
      have hcase : ∀ (ls : List (List BernoulliItem)),
          (∀ c ∈ ls, 1 < (b.map w).sum + (c.map w).sum) →
          ∀ c ∈ rpapcSubgroupInsert α ε w item ls, 1 < (b.map w).sum + (c.map w).sum := by
        intro ls hls
        induction ls with
        | nil =>
          intro c hc
          simp only [rpapcSubgroupInsert, List.mem_singleton] at hc
          subst hc
          simpa using hnot_le
        | cons b₀ bs₀ ih₀ =>
          intro c hc
          unfold rpapcSubgroupInsert at hc
          by_cases h₀ : (b₀.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b₀ ++ [item])
          · simp only [h₀, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hc
            · have h1 := hls b₀ List.mem_cons_self
              simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
              linarith
            · exact hls c (List.mem_cons_of_mem b₀ hc)
          · simp only [h₀, ↓reduceIte, List.mem_cons] at hc
            rcases hc with rfl | hc
            · exact hls c List.mem_cons_self
            · exact ih₀ (fun c' hc' ↦ hls c' (List.mem_cons_of_mem b₀ hc')) c hc
      exact hcase bs hb_bs b' hb'

private theorem rpapcSubgroupPack_pairwise {α ε : ℝ} {w : BernoulliItem → ℝ}
    {items : List BernoulliItem} (hw : ∀ x ∈ items, 0 ≤ w x) :
    (rpapcSubgroupPack α ε w items).Pairwise
      fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum := by
  have aux : ∀ (bins : List (List BernoulliItem)) (ls : List BernoulliItem),
      (∀ x ∈ ls, 0 ≤ w x) →
      bins.Pairwise (fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum) →
      (ls.foldl (fun bs x ↦ rpapcSubgroupInsert α ε w x bs) bins).Pairwise
        fun b₁ b₂ ↦ 1 < (b₁.map w).sum + (b₂.map w).sum := by
    intro bins ls hls hpw
    induction ls generalizing bins with
    | nil => exact hpw
    | cons x xs ih =>
      exact ih _ (fun y hy ↦ hls y (List.mem_cons_of_mem x hy))
        (rpapcSubgroupInsert_pairwise (hls x List.mem_cons_self) hpw)
  exact aux [] items hw List.Pairwise.nil

private theorem rpapcSubgroupPack_viable {α ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    {w : BernoulliItem → ℝ} {Q : BernoulliItem → Prop}
    (hQ_viable : ∀ b : List BernoulliItem, (∀ x ∈ b, Q x) → (b.map w).sum ≤ 1 → IsViableBin α b)
    {items : List BernoulliItem} (hitems : ∀ x ∈ items, Q x) :
    ∀ b ∈ rpapcSubgroupPack α ε w items, IsViableBin α b := by
  have hstep : ∀ (bins : List (List BernoulliItem)) (item : BernoulliItem),
      Q item →
      (∀ b ∈ bins, IsViableBin α b ∧ ∀ x ∈ b, Q x) →
      ∀ b ∈ rpapcSubgroupInsert α ε w item bins, IsViableBin α b ∧ ∀ x ∈ b, Q x := by
    classical
    intro bins item hitem hbins
    induction bins with
    | nil =>
      intro b hb
      simp only [rpapcSubgroupInsert, List.mem_singleton] at hb
      subst hb
      exact ⟨isViableBin_singleton hα item, fun x hx ↦ by
        rcases List.mem_singleton.mp hx with rfl; exact hitem⟩
    | cons b₀ bs ih =>
      intro b hb
      unfold rpapcSubgroupInsert at hb
      by_cases h : (b₀.map w).sum + w item ≤ 1 ∨ IsFFRViableBin α ε (b₀ ++ [item])
      · simp only [h, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hb
        · have hallQ : ∀ x ∈ b₀ ++ [item], Q x := by
            intro x hx
            rcases List.mem_append.mp hx with hx | hx
            · exact (hbins b₀ List.mem_cons_self).2 x hx
            · rcases List.mem_singleton.mp hx with rfl; exact hitem
          refine ⟨?_, hallQ⟩
          rcases h with hwt | hffr
          · exact hQ_viable (b₀ ++ [item]) hallQ (by simpa using hwt)
          · exact isViableBin_of_ffrViable hε hffr
        · exact hbins b (List.mem_cons_of_mem b₀ hb)
      · simp only [h, ↓reduceIte, List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact hbins b List.mem_cons_self
        · exact ih (fun b' hb' ↦ hbins b' (List.mem_cons_of_mem b₀ hb')) b hb
  have aux : ∀ (bins : List (List BernoulliItem)) (ls : List BernoulliItem),
      (∀ x ∈ ls, Q x) →
      (∀ b ∈ bins, IsViableBin α b ∧ ∀ x ∈ b, Q x) →
      ∀ b ∈ ls.foldl (fun bs x ↦ rpapcSubgroupInsert α ε w x bs) bins,
        IsViableBin α b ∧ ∀ x ∈ b, Q x := by
    intro bins ls hls hbins
    induction ls generalizing bins with
    | nil => exact hbins
    | cons x xs ih =>
      exact ih _ (fun y hy ↦ hls y (List.mem_cons_of_mem x hy))
        (hstep bins x (hls x List.mem_cons_self) hbins)
  intro b hb
  exact (aux [] items hitems (by simp) b hb).1

/-- RPAPC preserves all valid input items up to permutation. -/
theorem RPAPParams.perm_flatten_rpapcPack (P : RPAPParams) (ε : ℝ)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    (P.allBins (P.rpapcPack ε items)).flatten.Perm items := by
  rw [P.allBins_eq_flatten, P.allSubgroups_eq]
  simp only [List.flatten_cons, List.flatten_append]
  have h1 : (P.rpapcPack ε items).confidentBins.flatten.Perm (P.confidentItems items) :=
    rpapcSubgroupPack_perm P.α ε (fun x ↦ x.s) (P.confidentItems items)
  have h2 : (P.rpapcPack ε items).minorBins.flatten.Perm (P.minorItems items) :=
    rpapcSubgroupPack_perm P.α ε (fun x ↦ x.p * x.s / P.mu0) (P.minorItems items)
  have h3 :
      (P.standardIndices.map fun k ↦ (P.rpapcPack ε items).standardBins k).flatten.flatten.Perm
        (P.standardIndices.map fun k ↦ P.standardItems k items).flatten := by
    have aux : ∀ ks : List ℕ,
        (ks.map fun k ↦ (P.rpapcPack ε items).standardBins k).flatten.flatten.Perm
          (ks.map fun k ↦ P.standardItems k items).flatten := by
      intro ks
      induction ks with
      | nil => simp
      | cons k ks ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatten_append]
        exact (rpapcSubgroupPack_perm P.α ε _ (P.standardItems k items)).append ih
    exact aux P.standardIndices
  have hall : ((P.rpapcPack ε items).confidentBins.flatten ++
      ((P.rpapcPack ε items).minorBins.flatten ++
        (P.standardIndices.map fun k ↦ (P.rpapcPack ε items).standardBins k).flatten.flatten)).Perm
      (P.confidentItems items ++ P.minorItems items ++
        (P.standardIndices.map fun k ↦ P.standardItems k items).flatten) := by
    simpa [List.append_assoc] using h1.append (h2.append h3)
  exact hall.trans (P.perm_subgroups_items hvalid)

/-- RPAPC always produces a viable packing for `ε > 0` and valid input items. -/
theorem rpapc_isViablePacking (P : RPAPParams) {ε : ℝ} (hε : 0 < ε)
    {items : List BernoulliItem} (hvalid : P.ValidItems items) :
    IsViablePacking P.α items (P.allBins (P.rpapcPack ε items)) := by
  refine ⟨P.perm_flatten_rpapcPack ε hvalid, ?_⟩
  intro b hb
  rw [P.allBins_eq_flatten, P.allSubgroups_eq, List.mem_flatten] at hb
  rcases hb with ⟨sg, hsg, hb_sg⟩
  simp only [List.mem_cons, List.mem_map] at hsg
  rcases hsg with rfl | rfl | ⟨k, hk, rfl⟩
  · refine rpapcSubgroupPack_viable P.hα_pos.le hε (Q := fun _ ↦ True)
      (fun bin _ hsum ↦ isViableBin_of_sum_sizes_le_one P.hα_pos.le hsum)
      (fun _ _ ↦ trivial) b hb_sg
  · refine rpapcSubgroupPack_viable P.hα_pos.le hε (Q := fun x ↦ P.isMinor x)
      (fun bin hmin hsum ↦ isViableBin_minor P
        (fun x hx ↦ ((P.isMinor_iff x).mp (hmin x hx)).2)
        (by
          have h1 : (bin.map BernoulliItem.expected).sum / P.mu0 =
              (bin.map fun x ↦ x.p * x.s / P.mu0).sum := by
            clear hmin hsum
            induction bin with
            | nil => simp
            | cons x xs ih =>
              simp only [List.map_cons, List.sum_cons, add_div, x.expected_eq, ih]
          rw [← h1] at hsum
          exact (div_le_one P.mu0_pos).mp hsum))
      (fun x hx ↦ ((P.mem_minorItems_iff items x).mp hx).2) b hb_sg
  · have hk_ge : P.kMin ≤ k := ((P.mem_standardIndices_iff k).mp hk).1
    have hk_pos : 1 ≤ k := P.kMin_pos.trans hk_ge
    refine rpapcSubgroupPack_viable P.hα_pos.le hε
      (Q := fun x ↦ P.isStandardIn k x ∧ x.s ≤ P.sMax)
      (fun bin hst hsum ↦ isViableBin_standard P hk_pos
        (fun x hx ↦ lt_of_le_of_lt ((P.isStandardIn_iff k x).mp (hst x hx).1).1 P.hpMax_lt)
        (fun x hx ↦ by
          have h1 := ((P.isStandardIn_iff k x).mp (hst x hx).1)
          have hbnd := P.standard_index_bounds h1.2.1 (hst x hx).2
          rw [h1.2.2] at hbnd
          exact hbnd.2.2.2)
        (by
          have h1 : (bin.map fun x ↦ Real.log (1 / (1 - x.p))).sum / P.lambdaK k =
              (bin.map fun x ↦ Real.log (1 / (1 - x.p)) / P.lambdaK k).sum := by
            clear hst hsum
            induction bin with
            | nil => simp
            | cons x xs ih => simp only [List.map_cons, List.sum_cons, add_div, ih]
          rw [← h1] at hsum
          exact (div_le_one (P.lambdaK_pos k)).mp hsum))
      (fun x hx ↦ by
        obtain ⟨hx_mem, hst⟩ := (P.mem_standardItems_iff k items x).mp hx
        exact ⟨hst, (P.validItems_iff items).mp hvalid x hx_mem⟩) b hb_sg

/-- **Corollary `cor:rpapc` (`main.tex:831`)**: RPAPC achieves an approximation constant at most
RPAP's: for every valid instance `items`,
`#(RPAPC bins) ≤ C * OPT + k_max - k_min + 3`. -/
theorem cor_rpapc (P : RPAPParams) (ε : ℝ) {items : List BernoulliItem}
    (hvalid : P.ValidItems items) :
    ((P.allBins (P.rpapcPack ε items)).length : ℝ) ≤
      P.approxConst * (optBins P.α items : ℝ) + ((P.kMax - P.kMin + 3 : ℕ) : ℝ) := by
  refine approx_ratio_of_subgroups P (P.rpapcPack ε items)
    (P.perm_flatten_rpapcPack ε hvalid) ?_
  intro sg hsg hm
  rw [P.allSubgroups_eq] at hsg
  simp only [List.mem_cons, List.mem_map] at hsg
  rcases hsg with rfl | rfl | ⟨k, hk, rfl⟩
  · have havg := lem_confident_mean_of_pairwise P hm
      (fun b hb x hx ↦ by
        have hfl := (rpapcSubgroupPack_perm P.α ε _ (P.confidentItems items)).subset
          (List.mem_flatten.mpr ⟨b, hb, hx⟩)
        exact ((P.mem_confidentItems_iff items x).mp hfl).2)
      (rpapcSubgroupPack_pairwise fun x _ ↦ x.hs_pos.le)
    have hle : P.muMin ≤ P.pMax / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤ P.pMax := min_le_left _ _
      linarith
    exact hle.trans havg.le
  · have havg := lem_minor_mean_of_pairwise P hm
      (rpapcSubgroupPack_pairwise fun x _ ↦
        div_nonneg (mul_nonneg x.hp_pos.le x.hs_pos.le) P.mu0_pos.le)
    have hle : P.muMin ≤ P.mu0 / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤ P.mu0 :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith
    exact hle.trans havg.le
  · have havg := lem_standard_mean_of_pairwise P hm
      (fun b hb x hx ↦ by
        have hfl := (rpapcSubgroupPack_perm P.α ε _ (P.standardItems k items)).subset
          (List.mem_flatten.mpr ⟨b, hb, hx⟩)
        obtain ⟨hx_mem, hst⟩ := (P.mem_standardItems_iff k items x).mp hfl
        exact ⟨hst, (P.validItems_iff items).mp hvalid x hx_mem⟩)
      (rpapcSubgroupPack_pairwise fun x hx ↦ by
        obtain ⟨_, hst⟩ := (P.mem_standardItems_iff k items x).mp hx
        have hp_lt : x.p < 1 := lt_of_le_of_lt ((P.isStandardIn_iff k x).mp hst).1 P.hpMax_lt
        apply div_nonneg _ (P.lambdaK_pos k).le
        apply Real.log_nonneg
        rw [one_le_div (by linarith)]
        linarith [x.hp_pos])
    have hkmin : P.kMin ≤ k := ((P.mem_standardIndices_iff k).mp hk).1
    have hlam := lambdaMin_le_lambdaK_div P hkmin
    have h1mp_pos : 0 < 1 - P.pMax := by linarith [P.hpMax_lt]
    have hle1 : P.muMin ≤ (1 - P.pMax) * P.lambdaMin / 2 := by
      rw [P.muMin_eq]
      have : min P.pMax (min P.mu0 ((1 - P.pMax) * P.lambdaMin)) ≤
          (1 - P.pMax) * P.lambdaMin :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith
    have hle2 : (1 - P.pMax) * P.lambdaMin / 2 ≤
        P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) := by
      have hmul := mul_le_mul_of_nonneg_left hlam h1mp_pos.le
      have heq : (1 - P.pMax) * (P.lambdaK k / ((k : ℝ) + 1)) / 2 =
          P.lambdaK k * (1 - P.pMax) / (2 * ((k : ℝ) + 1)) := by
        field_simp
      linarith
    exact (hle1.trans hle2).trans havg.le

/-! ### Concrete intended-domain non-vacuity witnesses -/

/-- Concrete optimal `RPAPParams` instance with `α = 1 / 10` and `s_max = 1`, witnessing that
all `RPAPParams` and Section 6.2 optimality hypotheses are jointly satisfiable. -/
private noncomputable def witnessRPAPParams : RPAPParams where
  α := 1 / 10
  sMax := 1
  pMax := optimalPMax (1 / 10) 1
  sMin := min (1 / 2) ((1 / 10) * (1 - optimalPMax (1 / 10) 1) ^ 2 / optimalPMax (1 / 10) 1)
  hα_pos := by norm_num
  hα_le := by norm_num
  hsMax_pos := zero_lt_one
  hsMax_le := le_rfl
  hpMax_pos := (optimalPMax_mem_Ioo (α := 1 / 10) (sMax := 1) (by norm_num) (by norm_num)).1
  hpMax_lt := (optimalPMax_mem_Ioo (α := 1 / 10) (sMax := 1) (by norm_num) (by norm_num)).2
  hsMin_pos := by
    have hmem := optimalPMax_mem_Ioo (α := 1 / 10) (sMax := 1) (by norm_num) (by norm_num)
    exact lt_min (by norm_num)
      (div_pos (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hmem.2]))) hmem.1)
  hsMin_lt := lt_of_le_of_lt (min_le_left _ _) (by norm_num)

/-- Joint non-vacuity witness for RPAP (`rpap_isViablePacking`, `th_approx_ratio`,
`approxConst_eq_optimal`) and RPAPC (`rpapc_isViablePacking`, `cor_rpapc`) on a non-degenerate
4-item instance containing confident, minor, and standard items. -/
theorem nonvacuity_rpap_and_rpapc :
    ∃ (P : RPAPParams) (A : RealAnyFitPacker BernoulliItem) (items : List BernoulliItem),
      items.length = 4 ∧
      P.ValidItems items ∧
      (P.confidentItems items).length = 2 ∧
      (P.minorItems items).length = 1 ∧
      P.approxConst = optimalApproxConst P.α P.sMax ∧
      IsViablePacking P.α items (P.allBins (P.rpapPack A items)) ∧
      ((P.allBins (P.rpapPack A items)).length : ℝ) ≤
        P.approxConst * (optBins P.α items : ℝ) + ((P.kMax - P.kMin + 3 : ℕ) : ℝ) ∧
      IsViablePacking P.α items (P.allBins (P.rpapcPack (1 / 100) items)) ∧
      ((P.allBins (P.rpapcPack (1 / 100) items)).length : ℝ) ≤
        P.approxConst * (optBins P.α items : ℝ) + ((P.kMax - P.kMin + 3 : ℕ) : ℝ) := by
  let P := witnessRPAPParams
  let xConf : BernoulliItem :=
    ⟨(1 + P.pMax) / 2, 3 / 5, by linarith [P.hpMax_pos], by linarith [P.hpMax_lt],
      by norm_num, by norm_num⟩
  let xMin : BernoulliItem :=
    ⟨P.pMax / 2, P.sMin / 2, by linarith [P.hpMax_pos], by linarith [P.hpMax_lt],
      by linarith [P.hsMin_pos], by linarith [P.hsMin_lt, P.hsMax_le]⟩
  let xStd : BernoulliItem :=
    ⟨P.pMax / 2, (P.sMin + 1) / 2, by linarith [P.hpMax_pos], by linarith [P.hpMax_lt],
      by linarith [P.hsMin_pos], by linarith [P.hsMin_lt, P.hsMax_le]⟩
  let items := [xConf, xConf, xMin, xStd]
  have hvalid : P.ValidItems items := by
    rw [P.validItems_iff]
    intro x _
    exact x.hs_le
  have hc1 : P.isConfident xConf := by
    rw [P.isConfident_iff]
    change P.pMax < (1 + P.pMax) / 2
    linarith [P.hpMax_lt]
  have hc_min : ¬ P.isConfident xMin := by
    rw [P.isConfident_iff]
    change ¬ (P.pMax < P.pMax / 2)
    linarith [P.hpMax_pos]
  have hc_std : ¬ P.isConfident xStd := by
    rw [P.isConfident_iff]
    change ¬ (P.pMax < P.pMax / 2)
    linarith [P.hpMax_pos]
  have hm_conf : ¬ P.isMinor xConf :=
    fun h ↦ not_lt.mpr ((P.isMinor_iff _).mp h).1 ((P.isConfident_iff _).mp hc1)
  have hm_min : P.isMinor xMin := by
    rw [P.isMinor_iff]
    exact ⟨by change P.pMax / 2 ≤ P.pMax; linarith [P.hpMax_pos],
      by change P.sMin / 2 ≤ P.sMin; linarith [P.hsMin_pos]⟩
  have hm_std : ¬ P.isMinor xStd := by
    rw [P.isMinor_iff]
    intro h
    have hs : (P.sMin + 1) / 2 ≤ P.sMin := h.2
    have hlt : P.sMin < 1 := P.hsMin_lt
    linarith
  have hconf_len : (P.confidentItems items).length = 2 := by
    dsimp only [items]
    rw [P.confidentItems_cons_of_pos hc1, P.confidentItems_cons_of_pos hc1,
      P.confidentItems_cons_of_neg hc_min, P.confidentItems_cons_of_neg hc_std,
      P.confidentItems_nil]
    rfl
  have hmin_len : (P.minorItems items).length = 1 := by
    dsimp only [items]
    rw [P.minorItems_cons_of_neg hm_conf, P.minorItems_cons_of_neg hm_conf,
      P.minorItems_cons_of_pos hm_min, P.minorItems_cons_of_neg hm_std,
      P.minorItems_nil]
    rfl
  have hopt : P.approxConst = optimalApproxConst P.α P.sMax :=
    approxConst_eq_optimal P rfl (min_le_right _ _)
  exact ⟨P, firstFitReal BernoulliItem, items, rfl, hvalid, hconf_len, hmin_len, hopt,
    rpap_isViablePacking P (firstFitReal BernoulliItem) hvalid,
    th_approx_ratio P (firstFitReal BernoulliItem) hvalid,
    rpapc_isViablePacking P (by norm_num) hvalid,
    cor_rpapc P (1 / 100) hvalid⟩

/-- Joint non-vacuity witness for the Section 7 Any-Fit lower bound (`th_anyFit_lower_bound`) on
`α = 1 / 10`, `A = firstFitStochastic (1 / 10)`, and `B = 2`. -/
theorem nonvacuity_anyFit_lower_bound :
    ∃ items : List BernoulliItem,
      0 < optBins (1 / 10) items ∧ 2 ≤ optBins (1 / 10) items ∧
      (Real.sqrt 2 / 16) * (Real.sqrt (1 / 10))⁻¹ * (optBins (1 / 10) items : ℝ) ≤
        (((firstFitStochastic (1 / 10)).run items).length : ℝ) :=
  th_anyFit_lower_bound (α := 1 / 10) (by norm_num) (by norm_num) (firstFitStochastic (1 / 10)) 2

end Papers.arxiv_2308_13512
