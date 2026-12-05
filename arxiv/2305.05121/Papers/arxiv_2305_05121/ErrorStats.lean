module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Bhalla, "Memory-Efficient Solutions
   to Large-Graph MST Problems", arXiv:2305.05121, https://arxiv.org/abs/2305.05121. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2305_05121.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Error-Rate Expectation, Variance, and Non-Independence Analysis (`arXiv:2305.05121`)

This module formalizes Section 3.6 (*Error Rate Statistics*, Equations (3.3)–(3.9),
`main.tex:942–985`)
of Arjun Bhalla, *"Memory-Efficient Solutions to Large-Graph MST Problems"* (`arXiv:2305.05121`),
including both the general probabilistic identities (Equations (3.3)–(3.9)) and a formal refutation
of the independence claim (`main.tex:973`) in the uniform-hash sequential Bloom filter model.

## Main results

- **Section 3.6.1 Expected Value (Equations (3.3)–(3.5), `main.tex:946–965`)**:
  - `expected_falsePositives_eq_sum_expected` (Eq. (3.3)): `μ[∑_{i=2}^n X_i] = ∑_{i=2}^n μ[X_i]`.
  - `expected_falsePositives_eq_sum_prob` (Eq. (3.4)): `μ[∑_{i=2}^n 1_{A_i}] = ∑_{i=2}^n μ.real
    A_i`.
  - `expected_falsePositives_bloomModel` (Eq. (3.5)): substitution of `p_i = bloomStepFP m k i`.
  - `bloomStepFP_mem_Ioo`, `bloomStepFP_strictMono`, `bloomStepFP_lt_exact_singleHash`.
- **Section 3.6.2 Variance (Equations (3.6)–(3.9), `main.tex:967–985`)**:
  - `variance_falsePositives_eq_sum_add_cov` (Eq. (3.6)): exact variance + off-diagonal covariances.
  - `variance_indicator_one_eq` (Eq. (3.8)): `Var[1_A; μ] = p (1 - p)` with `p = μ.real A`.
  - `variance_falsePositives_of_pairwise_indep` (Eqs. (3.7) & (3.9)): under pairwise independence,
    `Var[∑_{i=2}^n 1_{A_i}; μ] = ∑_{i=2}^n p_i (1 - p_i)`.
- **Uniform-Hash Sequential Bloom Filter Model & Refutation of Independence (`main.tex:973–985`)**:
  - `seqBloomFilterConditional_eq_ofList`: skipping `B.add` on a false positive leaves the Bloom
    filter
    identical to unconditional sequential insertion.
  - `seqFPEvent_zero_eq_empty` (`main.tex:950`): first insertion never causes a false positive.
  - `bloom_sequential_covariance_eq`: for every bucket size `m ≥ 2` (`k = 1, n = 3`) under uniform
    independent hashing, `cov[X₁, X₂; μ] = -(m - 1) / m³ < 0`.
  - `bloom_sequential_indicators_not_indep`: refutes `main.tex:973` (`¬ IndepFun X₁ X₂ μ`) for
    every `m ≥ 2`.
  - `bloom_sequential_variance_lt_sum_variance`: refutes Equations (3.7) & (3.9) in the uniform-hash
    model for every `m ≥ 2`, showing `Var[X₁ + X₂] = Var[X₁] + Var[X₂] - 2(m - 1)/m³ < Var[X₁] +
    Var[X₂]`.
-/

public section

namespace Papers.arxiv_2305_05121

/-! ### Asymptotic Per-Insertion False-Positive Formula (Equation (3.5), `main.tex:960–964`) -/

/-- **Equation (3.5)** (`main.tex:960–964`): asymptotic false-positive probability on the `i`-th
insertion (`i - 1` elements already inserted) into an `m`-bit Bloom filter with `k` hash
functions: `p_i = (1 - exp (-k (i - 1) / m)) ^ k`. -/
@[expose] noncomputable def bloomStepFP (m : ℝ) (k i : ℕ) : ℝ :=
  (1 - Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m))) ^ k

/-! ### General Expectation and Variance Identities (Equations (3.3)–(3.9), `main.tex:946–985`) -/

/-- When `X 1 = 0` (`main.tex:950`: the first insertion cannot cause a false positive), summing
over `i = 1..n` coincides with summing over `i = 2..n`. -/
theorem sum_falsePositives_from_two {Ω : Type*} (n : ℕ) (X : ℕ → Ω → ℝ)
    (h1 : ∀ ω, X 1 ω = 0) (ω : Ω) :
    ∑ i ∈ Finset.Icc 1 n, X i ω = ∑ i ∈ Finset.Icc 2 n, X i ω := by
  by_cases hn : 1 ≤ n
  · have hmem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    have herase : (Finset.Icc 1 n).erase 1 = Finset.Icc 2 n := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hmem, herase, h1 ω, zero_add]
  · have h1e : Finset.Icc 1 n = ∅ := by
      ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    have h2e : Finset.Icc 2 n = ∅ := by
      ext i; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [h1e, h2e]

section GeneralErrorStats

variable {Ω : Type*} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
  [MeasureTheory.IsProbabilityMeasure μ]

/-- Indicator functions of measurable sets lie in `L²(μ)` on any probability space. -/
private theorem memLp_indicator_one {A : Set Ω} (hA : MeasurableSet A) :
    MeasureTheory.MemLp (A.indicator (1 : Ω → ℝ)) 2 μ :=
  MeasureTheory.memLp_indicator_const 2 hA.nullMeasurableSet (1 : ℝ)
    (Or.inr (MeasureTheory.measure_ne_top μ A))

omit [MeasureTheory.IsProbabilityMeasure μ] in
/-- **Equation (3.3)** (`main.tex:952`): by linearity of expectation, the expected value of
`X = ∑_{i=2}^n X_i` equals `∑_{i=2}^n E[X_i]`. -/
theorem expected_falsePositives_eq_sum_expected (n : ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i ∈ Finset.Icc 2 n, MeasureTheory.Integrable (X i) μ) :
    ∫ ω, (∑ i ∈ Finset.Icc 2 n, X i ω) ∂μ = ∑ i ∈ Finset.Icc 2 n, ∫ ω, X i ω ∂μ :=
  MeasureTheory.integral_finsetSum (Finset.Icc 2 n) hX

/-- **Equation (3.4)** (`main.tex:957`): for indicator random variables `X_i = 1_{A_i}`,
`E[∑_{i=2}^n X_i] = ∑_{i=2}^n P(A_i)`. -/
theorem expected_falsePositives_eq_sum_prob (n : ℕ) (A : ℕ → Set Ω)
    (hA : ∀ i ∈ Finset.Icc 2 n, MeasurableSet (A i)) :
    ∫ ω, (∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) ∂μ =
      ∑ i ∈ Finset.Icc 2 n, μ.real (A i) := by
  rw [MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i hi => ?_
    exact MeasureTheory.integral_indicator_one (hA i hi)
  · intro i hi
    exact (memLp_indicator_one μ (hA i hi)).integrable one_le_two

/-- **Equation (3.5)** (`main.tex:964`): if each per-insertion false-positive event has probability
`p_i = bloomStepFP m k i`, then the expected total number of false positives is
`∑_{i=2}^n p_i`. -/
theorem expected_falsePositives_bloomModel (n k : ℕ) (m : ℝ) (A : ℕ → Set Ω)
    (hA : ∀ i ∈ Finset.Icc 2 n, MeasurableSet (A i))
    (hp : ∀ i ∈ Finset.Icc 2 n, μ.real (A i) = bloomStepFP m k i) :
    ∫ ω, (∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) ∂μ =
      ∑ i ∈ Finset.Icc 2 n, bloomStepFP m k i := by
  rw [expected_falsePositives_eq_sum_prob μ n A hA]
  exact Finset.sum_congr rfl hp

/-- Exact covariance of two indicator random variables:
`cov[1_A, 1_B; μ] = μ.real (A ∩ B) - μ.real A * μ.real B`. -/
theorem covariance_indicator_one_eq {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    ProbabilityTheory.covariance (A.indicator (1 : Ω → ℝ)) (B.indicator (1 : Ω → ℝ)) μ =
      μ.real (A ∩ B) - μ.real A * μ.real B := by
  rw [ProbabilityTheory.covariance_eq_sub (memLp_indicator_one μ hA) (memLp_indicator_one μ hB)]
  have hprod : (A.indicator (1 : Ω → ℝ)) * (B.indicator (1 : Ω → ℝ)) =
      (A ∩ B).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  rw [hprod, MeasureTheory.integral_indicator_one (hA.inter hB),
    MeasureTheory.integral_indicator_one hA, MeasureTheory.integral_indicator_one hB]

/-- **Equation (3.8)** (`main.tex:980`): for any indicator random variable `X = 1_A` with
`p = μ.real A`, `Var[X; μ] = p * (1 - p)`. -/
theorem variance_indicator_one_eq {A : Set Ω} (hA : MeasurableSet A) :
    ProbabilityTheory.variance (A.indicator (1 : Ω → ℝ)) μ =
      μ.real A * (1 - μ.real A) := by
  rw [← ProbabilityTheory.covariance_self (memLp_indicator_one μ hA).aemeasurable,
    covariance_indicator_one_eq μ hA hA, Set.inter_self]
  ring

/-- **Equation (3.6)** (`main.tex:970`): exact variance decomposition of `X = ∑_{i=2}^n X_i` into
individual variances plus off-diagonal pairwise covariances. -/
theorem variance_falsePositives_eq_sum_add_cov (s : Finset ℕ) (X : ℕ → Ω → ℝ)
    (hX : ∀ i ∈ s, MeasureTheory.MemLp (X i) 2 μ) :
    ProbabilityTheory.variance (fun ω => ∑ i ∈ s, X i ω) μ =
      (∑ i ∈ s, ProbabilityTheory.variance (X i) μ) +
        ∑ i ∈ s, ∑ j ∈ s.erase i, ProbabilityTheory.covariance (X i) (X j) μ := by
  rw [ProbabilityTheory.variance_fun_sum' hX, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase _ _ hi,
    ProbabilityTheory.covariance_self (hX i hi).aemeasurable]

/-- **Equations (3.7) and (3.9)** (`main.tex:975, 984`, conditional on pairwise independence):
when the indicator variables `X_i = 1_{A_i}` are pairwise independent,
`Var[∑_{i=2}^n X_i] = ∑_{i=2}^n Var[X_i] = ∑_{i=2}^n p_i (1 - p_i)`. -/
theorem variance_falsePositives_of_pairwise_indep (n : ℕ) (A : ℕ → Set Ω)
    (hA : ∀ i ∈ Finset.Icc 2 n, MeasurableSet (A i))
    (hindep : (Finset.Icc 2 n : Set ℕ).Pairwise fun i j =>
      ProbabilityTheory.IndepFun ((A i).indicator (1 : Ω → ℝ)) ((A j).indicator (1 : Ω → ℝ)) μ) :
    ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) μ =
        ∑ i ∈ Finset.Icc 2 n, ProbabilityTheory.variance ((A i).indicator (1 : Ω → ℝ)) μ ∧
      ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) μ =
        ∑ i ∈ Finset.Icc 2 n, μ.real (A i) * (1 - μ.real (A i)) := by
  have hmem : ∀ i ∈ Finset.Icc 2 n, MeasureTheory.MemLp ((A i).indicator (1 : Ω → ℝ)) 2 μ :=
    fun i hi => memLp_indicator_one μ (hA i hi)
  have hcov_zero : ∑ i ∈ Finset.Icc 2 n, ∑ j ∈ (Finset.Icc 2 n).erase i,
      ProbabilityTheory.covariance ((A i).indicator (1 : Ω → ℝ)) ((A j).indicator (1 : Ω → ℝ)) μ =
      0 := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    have hj_mem : j ∈ Finset.Icc 2 n := Finset.mem_of_mem_erase hj
    exact ProbabilityTheory.IndepFun.covariance_eq_zero (hindep hi hj_mem hne)
      (hmem i hi) (hmem j hj_mem)
  have h1 : ProbabilityTheory.variance
      (fun ω => ∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) μ =
      ∑ i ∈ Finset.Icc 2 n, ProbabilityTheory.variance ((A i).indicator (1 : Ω → ℝ)) μ := by
    rw [variance_falsePositives_eq_sum_add_cov μ (Finset.Icc 2 n) _ hmem, hcov_zero, add_zero]
  refine ⟨h1, ?_⟩
  rw [h1]
  exact Finset.sum_congr rfl fun i hi => variance_indicator_one_eq μ (hA i hi)

/-- Specialization of Equation (3.9) (`main.tex:984`) under pairwise independence and
`μ.real (A i) = bloomStepFP m k i`. -/
theorem variance_falsePositives_bloomModel_of_pairwise_indep (n k : ℕ) (m : ℝ) (A : ℕ → Set Ω)
    (hA : ∀ i ∈ Finset.Icc 2 n, MeasurableSet (A i))
    (hindep : (Finset.Icc 2 n : Set ℕ).Pairwise fun i j =>
      ProbabilityTheory.IndepFun ((A i).indicator (1 : Ω → ℝ)) ((A j).indicator (1 : Ω → ℝ)) μ)
    (hp : ∀ i ∈ Finset.Icc 2 n, μ.real (A i) = bloomStepFP m k i) :
    ProbabilityTheory.variance (fun ω => ∑ i ∈ Finset.Icc 2 n, (A i).indicator (1 : Ω → ℝ) ω) μ =
      ∑ i ∈ Finset.Icc 2 n, bloomStepFP m k i * (1 - bloomStepFP m k i) := by
  rw [(variance_falsePositives_of_pairwise_indep μ n A hA hindep).2]
  exact Finset.sum_congr rfl fun i hi => by rw [hp i hi]

end GeneralErrorStats

/-! ### Properties of `bloomStepFP` and Finite-Sample Approximation Gap -/

section BloomStepFPProps

/-- For `m > 0`, `k ≥ 1`, and `i ≥ 2`, the asymptotic false-positive rate `bloomStepFP m k i` lies
strictly inside `(0, 1)`. -/
theorem bloomStepFP_mem_Ioo {m : ℝ} {k i : ℕ} (hm : 0 < m) (hk : 1 ≤ k) (hi : 2 ≤ i) :
    0 < bloomStepFP m k i ∧ bloomStepFP m k i < 1 := by
  unfold bloomStepFP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hi_pos : (0 : ℝ) < (i : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
    linarith
  have harg_neg : -((k : ℝ) * ((i : ℝ) - 1) / m) < 0 :=
    neg_lt_zero.mpr (div_pos (mul_pos hk_pos hi_pos) hm)
  have hexp_pos : 0 < Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) < 1 := Real.exp_lt_one_iff.mpr harg_neg
  have hbase_pos : 0 < 1 - Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) := by linarith
  have hbase_lt1 : 1 - Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) < 1 := by linarith
  refine ⟨pow_pos hbase_pos k, ?_⟩
  exact pow_lt_one₀ hbase_pos.le hbase_lt1 (by omega)

/-- For `m > 0` and `k ≥ 1`, `bloomStepFP m k i` is strictly increasing for `i ≥ 1`. -/
theorem bloomStepFP_strictMono {m : ℝ} {k i j : ℕ} (hm : 0 < m) (hk : 1 ≤ k)
    (hi : 1 ≤ i) (hij : i < j) :
    bloomStepFP m k i < bloomStepFP m k j := by
  unfold bloomStepFP
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hi_ge1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hij_r : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  have harg_lt : -((k : ℝ) * ((j : ℝ) - 1) / m) < -((k : ℝ) * ((i : ℝ) - 1) / m) := by
    apply neg_lt_neg
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hk_pos) hm
  have hexp_lt : Real.exp (-((k : ℝ) * ((j : ℝ) - 1) / m)) <
      Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) := Real.exp_lt_exp.mpr harg_lt
  have hbase_nonneg : 0 ≤ 1 - Real.exp (-((k : ℝ) * ((i : ℝ) - 1) / m)) := by
    have : -((k : ℝ) * ((i : ℝ) - 1) / m) ≤ 0 :=
      neg_nonpos.mpr (div_nonneg (mul_nonneg hk_pos.le (by linarith)) hm.le)
    linarith [Real.exp_le_one_iff.mpr this]
  exact pow_lt_pow_left₀ (by linarith) hbase_nonneg (by omega)

/-- Finite-sample vs. asymptotic gap for single-hash (`k = 1`) Bloom filters (`main.tex:960`):
for `m ≥ 2` and `i ≥ 2`, Bloom's asymptotic formula `1 - exp(-(i-1)/m)` strictly underestimates
the exact finite-sample collision probability `1 - (1 - 1/m)^(i-1)`. -/
theorem bloomStepFP_lt_exact_singleHash {m i : ℕ} (hm : 2 ≤ m) (hi : 2 ≤ i) :
    bloomStepFP (m : ℝ) 1 i < 1 - (1 - (1 : ℝ) / (m : ℝ)) ^ (i - 1) := by
  unfold bloomStepFP
  simp only [Nat.cast_one, one_mul, pow_one]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have h1 : 1 - (1 : ℝ) / (m : ℝ) < Real.exp (-(1 : ℝ) / (m : ℝ)) := by
    have hne : (-(1 : ℝ) / (m : ℝ)) ≠ 0 := by
      have : (m : ℝ) ≠ 0 := hm_pos.ne'
      positivity
    have h := Real.add_one_lt_exp hne
    have heq : -(1 : ℝ) / (m : ℝ) + 1 = 1 - (1 : ℝ) / (m : ℝ) := by ring
    linarith
  have hbase_nonneg : 0 ≤ 1 - (1 : ℝ) / (m : ℝ) := by
    have : (1 : ℝ) / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith
    linarith
  have hpow : (1 - (1 : ℝ) / (m : ℝ)) ^ (i - 1) < (Real.exp (-(1 : ℝ) / (m : ℝ))) ^ (i - 1) :=
    pow_lt_pow_left₀ h1 hbase_nonneg (by omega)
  have hexp_pow : (Real.exp (-(1 : ℝ) / (m : ℝ))) ^ (i - 1) =
      Real.exp (-(((i : ℝ) - 1) / (m : ℝ))) := by
    rw [← Real.exp_nat_mul]
    congr 1
    have hi1 : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ i)
    rw [hi1]
    ring
  rw [hexp_pow] at hpow
  linarith

end BloomStepFPProps

/-! ### Uniform-Hash Sequential Bloom Filter and Refutation of Independence (`main.tex:973`) -/

section UniformHashModel

/-- Uniform probability measure over all hash-function assignments `Fin k → Fin n → Fin m`
modeling `k` independent uniform hash functions on `n` distinct keys into `m` buckets. -/
@[expose] noncomputable def uniformHashMeasure (n m k : ℕ) [NeZero m] :
    MeasureTheory.Measure (Fin k → Fin n → Fin m) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n → Fin m)).toMeasure

/-- `uniformHashMeasure` is a genuine probability measure. -/
theorem isProbabilityMeasure_uniformHashMeasure (n m k : ℕ) [NeZero m] :
    MeasureTheory.IsProbabilityMeasure (uniformHashMeasure n m k) := by
  unfold uniformHashMeasure
  infer_instance

/-- Bloom filter state after processing the first `r` elements `0, 1, ..., r - 1` under hash
assignment `ω`. -/
@[expose] def seqBloomFilter {n m k : ℕ} (ω : Fin k → Fin n → Fin m) (r : ℕ) : BloomFilter m :=
  BloomFilter.ofList ω ((List.finRange n).take r)

/-- Conditional sequential insertion matching Algorithm 1 (`if not B.contains(v): B.add(v)`):
adds element `x` only when `bf.contains ω x = false`. -/
@[expose] def seqBloomFilterConditional {n m k : ℕ} (ω : Fin k → Fin n → Fin m) :
    List (Fin n) → BloomFilter m
  | [] => BloomFilter.empty m
  | x :: xs =>
    let bf := seqBloomFilterConditional ω xs
    if bf.contains ω x then bf else bf.add ω x

/-- Skipping `B.add` when `B.contains` is already `true` (Algorithm 1, `main.tex:898–899`) yields
the exact same Bloom filter bit-array as unconditional insertion. -/
theorem seqBloomFilterConditional_eq_ofList {n m k : ℕ} (ω : Fin k → Fin n → Fin m)
    (xs : List (Fin n)) :
    seqBloomFilterConditional ω xs = BloomFilter.ofList ω xs := by
  induction xs with
  | nil => exact (BloomFilter.ofList_nil ω).symm
  | cons x xs ih =>
    simp only [seqBloomFilterConditional, BloomFilter.ofList_cons, ih]
    split_ifs with hcont
    · exact (BloomFilter.add_eq_self_of_contains _ ω hcont).symm
    · rfl

/-- Event that key `i : Fin n` triggers a false positive when queried against the Bloom filter
containing keys `0, ..., i - 1`. -/
@[expose] def seqFPEvent (n m k : ℕ) (i : Fin n) : Set (Fin k → Fin n → Fin m) :=
  {ω | (seqBloomFilter ω i.val).contains ω i = true}

/-- Indicator random variable `X_i ∈ {0, 1}` for a false positive at insertion `i : Fin n`. -/
@[expose] noncomputable def seqFPIndicator (n m k : ℕ) (i : Fin n) :
    (Fin k → Fin n → Fin m) → ℝ :=
  (seqFPEvent n m k i).indicator (1 : (Fin k → Fin n → Fin m) → ℝ)

/-- **First insertion has zero false positives (`main.tex:950`)**: for `0 < n` and `0 < k`,
key `0` never triggers a false positive in an empty Bloom filter. -/
theorem seqFPEvent_zero_eq_empty {n m k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    seqFPEvent n m k ⟨0, hn⟩ = ∅ := by
  ext ω
  simp only [seqFPEvent, seqBloomFilter, List.take_zero, BloomFilter.ofList_nil, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rw [BloomFilter.contains_empty_eq_false hk]
  decide

/-- Helper: real probability of an event under `uniformHashMeasure n m k` equals the fraction of
hash assignments in the event. -/
private theorem uniformHashMeasure_real_eq (n m k : ℕ) [NeZero m]
    (E : Set (Fin k → Fin n → Fin m)) [DecidablePred (· ∈ E)] :
    (uniformHashMeasure n m k).real E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ) / (Fintype.card (Fin k → Fin n → Fin m) : ℝ) := by
  have hmeas : MeasurableSet E := MeasurableSet.of_discrete
  rw [MeasureTheory.measureReal_def, uniformHashMeasure,
    Cslib.Probability.PMF.toMeasure_uniformOfFintype hmeas, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- Explicit characterization of `seqFPEvent 3 m 1 1`: key `1` collides with key `0`. -/
private theorem mem_seqFPEvent_3_1 (m : ℕ) (ω : Fin 1 → Fin 3 → Fin m) :
    ω ∈ seqFPEvent 3 m 1 1 ↔ ω 0 0 = ω 0 1 := by
  simp only [seqFPEvent, Set.mem_ofPred_eq, seqBloomFilter, BloomFilter.contains_ofList_eq_true_iff]
  have htake : (List.finRange 3).take (1 : Fin 3).val = [0] := by decide
  rw [htake]
  constructor
  · intro h
    rcases h 0 with ⟨x, hx, j', hj'⟩
    rw [List.mem_singleton] at hx
    subst hx
    rw [Fin.eq_zero j'] at hj'
    exact hj'
  · intro h j
    rw [Fin.eq_zero j]
    exact ⟨0, List.mem_singleton.mpr rfl, 0, h⟩

/-- Explicit characterization of `seqFPEvent 3 m 1 2`: key `2` collides with key `0` or key `1`. -/
private theorem mem_seqFPEvent_3_2 (m : ℕ) (ω : Fin 1 → Fin 3 → Fin m) :
    ω ∈ seqFPEvent 3 m 1 2 ↔ ω 0 0 = ω 0 2 ∨ ω 0 1 = ω 0 2 := by
  simp only [seqFPEvent, Set.mem_ofPred_eq, seqBloomFilter, BloomFilter.contains_ofList_eq_true_iff]
  have htake : (List.finRange 3).take (2 : Fin 3).val = [0, 1] := by decide
  rw [htake]
  constructor
  · intro h
    rcases h 0 with ⟨x, hx, j', hj'⟩
    rw [Fin.eq_zero j'] at hj'
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hj'
    · exact Or.inr hj'
  · rintro (h | h) j
    · rw [Fin.eq_zero j]
      exact ⟨0, by simp, 0, h⟩
    · rw [Fin.eq_zero j]
      exact ⟨1, by simp, 0, h⟩

/-- Bijection `(Fin 1 → Fin 3 → Fin m) ≃ Fin m × Fin m × Fin m` via `(ω 0 0, ω 0 1, ω 0 2)`. -/
private def hash3Equiv (m : ℕ) : (Fin 1 → Fin 3 → Fin m) ≃ Fin m × Fin m × Fin m where
  toFun ω := (ω 0 0, ω 0 1, ω 0 2)
  invFun t := fun _ i =>
    match i with
    | ⟨0, _⟩ => t.1
    | ⟨1, _⟩ => t.2.1
    | ⟨2, _⟩ => t.2.2
  left_inv ω := by
    funext j i
    rw [Fin.eq_zero j]
    fin_cases i <;> rfl
  right_inv t := by
    rcases t with ⟨a, b, c⟩
    rfl

private theorem card_hash3 (m : ℕ) : Fintype.card (Fin 1 → Fin 3 → Fin m) = m ^ 3 := by
  rw [Fintype.card_congr (hash3Equiv m)]
  simp [pow_three]

/-- Exact finite-sample probabilities for `n = 3, k = 1` under `uniformHashMeasure 3 m 1`:
`P(X₁ = 1) = 1 / m`, `P(X₂ = 1) = (2m - 1) / m²`, and `P(X₁ = 1 ∧ X₂ = 1) = 1 / m²`. -/
theorem bloom_sequential_singleHash_probs (m : ℕ) [NeZero m] :
    (uniformHashMeasure 3 m 1).real (seqFPEvent 3 m 1 1) = 1 / (m : ℝ) ∧
      (uniformHashMeasure 3 m 1).real (seqFPEvent 3 m 1 2) =
        (2 * (m : ℝ) - 1) / (m : ℝ) ^ 2 ∧
      (uniformHashMeasure 3 m 1).real (seqFPEvent 3 m 1 1 ∩ seqFPEvent 3 m 1 2) =
        1 / (m : ℝ) ^ 2 := by
  classical
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  -- Count via `hash3Equiv m`.
  have hcard1 : (Finset.univ.filter (· ∈ seqFPEvent 3 m 1 1)).card = m ^ 2 := by
    have hbij : (Finset.univ.filter (· ∈ seqFPEvent 3 m 1 1)).card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      refine Finset.card_bij (fun ω _ => (ω 0 0, ω 0 2)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ heq
        have h1' := (mem_seqFPEvent_3_1 m ω₁).mp (Finset.mem_filter.mp h₁).2
        have h2' := (mem_seqFPEvent_3_1 m ω₂).mp (Finset.mem_filter.mp h₂).2
        have ha : ω₁ 0 0 = ω₂ 0 0 := congrArg Prod.fst heq
        have hc : ω₁ 0 2 = ω₂ 0 2 := congrArg Prod.snd heq
        apply (hash3Equiv m).injective
        simp only [hash3Equiv, Equiv.coe_fn_mk, Prod.mk.injEq]
        exact ⟨ha, by rw [← h1', ← h2', ha], hc⟩
      · intro p _
        refine ⟨(hash3Equiv m).symm (p.1, p.1, p.2), ?_, rfl⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (mem_seqFPEvent_3_1 m _).mpr rfl⟩
    rw [hbij]
    simp [sq]
  have hcard_both : (Finset.univ.filter
      (· ∈ seqFPEvent 3 m 1 1 ∩ seqFPEvent 3 m 1 2)).card = m := by
    have hbij : (Finset.univ.filter
        (· ∈ seqFPEvent 3 m 1 1 ∩ seqFPEvent 3 m 1 2)).card =
        (Finset.univ : Finset (Fin m)).card := by
      refine Finset.card_bij (fun ω _ => ω 0 0) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro ω₁ h₁ ω₂ h₂ ha
        have ⟨h11, h12⟩ := (Finset.mem_filter.mp h₁).2
        have ⟨h21, h22⟩ := (Finset.mem_filter.mp h₂).2
        rw [mem_seqFPEvent_3_1] at h11 h21
        rw [mem_seqFPEvent_3_2] at h12 h22
        have hc1 : ω₁ 0 0 = ω₁ 0 2 := by
          rcases h12 with h | h
          · exact h
          · rw [h11, h]
        have hc2 : ω₂ 0 0 = ω₂ 0 2 := by
          rcases h22 with h | h
          · exact h
          · rw [h21, h]
        apply (hash3Equiv m).injective
        simp only [hash3Equiv, Equiv.coe_fn_mk, Prod.mk.injEq]
        exact ⟨ha, by rw [← h11, ← h21, ha], by rw [← hc1, ← hc2, ha]⟩
      · intro a _
        refine ⟨(hash3Equiv m).symm (a, a, a), ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, (mem_seqFPEvent_3_1 m _).mpr rfl,
          (mem_seqFPEvent_3_2 m _).mpr (Or.inl rfl)⟩
    rw [hbij]
    simp
  -- Count `seqFPEvent 3 m 1 2` via complement: `ω 0 2 ∉ {ω 0 0, ω 0 1}` has
  -- `m * (m - 1)` triples with `a = b` and `m * (m - 1) * (m - 2)` triples with `a ≠ b`,
  -- totaling `m * (m - 1) ^ 2` non-colliding triples, so `m^3 - m*(m-1)^2 = m*(2*m - 1)`.
  have hcard2 : (Finset.univ.filter (· ∈ seqFPEvent 3 m 1 2)).card = m * (2 * m - 1) := by
    let S0 : Finset (Fin 1 → Fin 3 → Fin m) := Finset.univ.filter (fun ω => ω 0 0 = ω 0 2)
    let S1 : Finset (Fin 1 → Fin 3 → Fin m) := Finset.univ.filter (fun ω => ω 0 1 = ω 0 2)
    have hunion : Finset.univ.filter (· ∈ seqFPEvent 3 m 1 2) = S0 ∪ S1 := by
      ext ω
      simp [S0, S1, mem_seqFPEvent_3_2]
    have hS0 : S0.card = m ^ 2 := by
      have hbij : S0.card = (Finset.univ : Finset (Fin m × Fin m)).card := by
        refine Finset.card_bij (fun ω _ => (ω 0 0, ω 0 1)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ω₁ h₁ ω₂ h₂ heq
          have h1' : ω₁ 0 0 = ω₁ 0 2 := (Finset.mem_filter.mp h₁).2
          have h2' : ω₂ 0 0 = ω₂ 0 2 := (Finset.mem_filter.mp h₂).2
          have ha : ω₁ 0 0 = ω₂ 0 0 := congrArg Prod.fst heq
          have hb : ω₁ 0 1 = ω₂ 0 1 := congrArg Prod.snd heq
          apply (hash3Equiv m).injective
          simp only [hash3Equiv, Equiv.coe_fn_mk, Prod.mk.injEq]
          exact ⟨ha, hb, by rw [← h1', ← h2', ha]⟩
        · intro p _
          refine ⟨(hash3Equiv m).symm (p.1, p.2, p.1), ?_, rfl⟩
          simp [S0, hash3Equiv]
      rw [hbij]; simp [sq]
    have hS1 : S1.card = m ^ 2 := by
      have hbij : S1.card = (Finset.univ : Finset (Fin m × Fin m)).card := by
        refine Finset.card_bij (fun ω _ => (ω 0 0, ω 0 1)) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro ω₁ h₁ ω₂ h₂ heq
          have h1' : ω₁ 0 1 = ω₁ 0 2 := (Finset.mem_filter.mp h₁).2
          have h2' : ω₂ 0 1 = ω₂ 0 2 := (Finset.mem_filter.mp h₂).2
          have ha : ω₁ 0 0 = ω₂ 0 0 := congrArg Prod.fst heq
          have hb : ω₁ 0 1 = ω₂ 0 1 := congrArg Prod.snd heq
          apply (hash3Equiv m).injective
          simp only [hash3Equiv, Equiv.coe_fn_mk, Prod.mk.injEq]
          exact ⟨ha, hb, by rw [← h1', ← h2', hb]⟩
        · intro p _
          refine ⟨(hash3Equiv m).symm (p.1, p.2, p.2), ?_, rfl⟩
          simp [S1, hash3Equiv]
      rw [hbij]; simp [sq]
    have hInter : (S0 ∩ S1).card = m := by
      have hEq : S0 ∩ S1 = Finset.univ.filter (· ∈ seqFPEvent 3 m 1 1 ∩ seqFPEvent 3 m 1 2) := by
        ext ω
        simp only [S0, S1, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_inter_iff, mem_seqFPEvent_3_1, mem_seqFPEvent_3_2]
        constructor
        · rintro ⟨h0, h1⟩
          exact ⟨h0.trans h1.symm, Or.inl h0⟩
        · rintro ⟨h01, h0 | h1⟩
          · exact ⟨h0, h01.symm.trans h0⟩
          · exact ⟨h01.trans h1, h1⟩
      rw [hEq, hcard_both]
    have hinc := Finset.card_union_add_card_inter S0 S1
    rw [← hunion, hS0, hS1, hInter] at hinc
    have hmul : m * (2 * m - 1) + m = m ^ 2 + m ^ 2 := by
      zify [hm_pos, show 1 ≤ 2 * m by omega]
      ring
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [uniformHashMeasure_real_eq, hcard1, card_hash3]
    push_cast
    field_simp
  · rw [uniformHashMeasure_real_eq, hcard2, card_hash3]
    have hsub : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      rfl
    rw [Nat.cast_mul, hsub]
    push_cast
    field_simp
  · rw [uniformHashMeasure_real_eq, hcard_both, card_hash3]
    push_cast
    field_simp

/-- **Exact negative covariance of sequential Bloom false-positive indicators (`main.tex:973`)**:
for every bucket size `m ≥ 2` (`k = 1, n = 3`) under uniform independent hashing,
`cov[X₁, X₂; μ] = -(m - 1) / m³ < 0`. -/
theorem bloom_sequential_covariance_eq (m : ℕ) [NeZero m] :
    ProbabilityTheory.covariance (seqFPIndicator 3 m 1 1) (seqFPIndicator 3 m 1 2)
        (uniformHashMeasure 3 m 1) =
      -(((m : ℝ) - 1) / (m : ℝ) ^ 3) := by
  have := isProbabilityMeasure_uniformHashMeasure 3 m 1
  have ⟨hp1, hp2, hpb⟩ := bloom_sequential_singleHash_probs m
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  unfold seqFPIndicator
  rw [covariance_indicator_one_eq (uniformHashMeasure 3 m 1)
    MeasurableSet.of_discrete MeasurableSet.of_discrete, hp1, hp2, hpb]
  field_simp
  ring

/-- **Refutation of the independence claim (`main.tex:973`)**: in the uniform-hash sequential
Bloom filter model (`n = 3, k = 1`), for every bucket size `m ≥ 2`, the false-positive indicators
`X₁` and `X₂` are **not** independent. -/
theorem bloom_sequential_indicators_not_indep {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ¬ ProbabilityTheory.IndepFun (seqFPIndicator 3 m 1 1) (seqFPIndicator 3 m 1 2)
      (uniformHashMeasure 3 m 1) := by
  intro hindep
  have := isProbabilityMeasure_uniformHashMeasure 3 m 1
  have hzero : ProbabilityTheory.covariance (seqFPIndicator 3 m 1 1) (seqFPIndicator 3 m 1 2)
      (uniformHashMeasure 3 m 1) = 0 :=
    ProbabilityTheory.IndepFun.covariance_eq_zero hindep
      (memLp_indicator_one _ MeasurableSet.of_discrete)
      (memLp_indicator_one _ MeasurableSet.of_discrete)
  rw [bloom_sequential_covariance_eq m] at hzero
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hneg : -(((m : ℝ) - 1) / (m : ℝ) ^ 3) < 0 := by
    have hnum : 0 < (m : ℝ) - 1 := by linarith
    have hden : 0 < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
    linarith [div_pos hnum hden]
  linarith

/-- **Refutation of Equations (3.7) and (3.9) (`main.tex:975, 984`) in the uniform-hash model**:
for every bucket size `m ≥ 2` (`k = 1, n = 3`), the true variance of `X₁ + X₂` is strictly smaller
than `Var[X₁] + Var[X₂]` by the exact covariance defect `2(m - 1) / m³`. -/
theorem bloom_sequential_variance_lt_sum_variance {m : ℕ} [NeZero m] (hm : 2 ≤ m) :
    ProbabilityTheory.variance
        (fun ω => seqFPIndicator 3 m 1 1 ω + seqFPIndicator 3 m 1 2 ω)
        (uniformHashMeasure 3 m 1) =
      ProbabilityTheory.variance (seqFPIndicator 3 m 1 1) (uniformHashMeasure 3 m 1) +
        ProbabilityTheory.variance (seqFPIndicator 3 m 1 2) (uniformHashMeasure 3 m 1) -
        2 * ((m : ℝ) - 1) / (m : ℝ) ^ 3 ∧
      ProbabilityTheory.variance
        (fun ω => seqFPIndicator 3 m 1 1 ω + seqFPIndicator 3 m 1 2 ω)
        (uniformHashMeasure 3 m 1) <
      ProbabilityTheory.variance (seqFPIndicator 3 m 1 1) (uniformHashMeasure 3 m 1) +
        ProbabilityTheory.variance (seqFPIndicator 3 m 1 2) (uniformHashMeasure 3 m 1) := by
  have := isProbabilityMeasure_uniformHashMeasure 3 m 1
  have hmem1 : MeasureTheory.MemLp (seqFPIndicator 3 m 1 1) 2 (uniformHashMeasure 3 m 1) :=
    memLp_indicator_one _ MeasurableSet.of_discrete
  have hmem2 : MeasureTheory.MemLp (seqFPIndicator 3 m 1 2) 2 (uniformHashMeasure 3 m 1) :=
    memLp_indicator_one _ MeasurableSet.of_discrete
  have hvar_add : ProbabilityTheory.variance
      (fun ω => seqFPIndicator 3 m 1 1 ω + seqFPIndicator 3 m 1 2 ω)
      (uniformHashMeasure 3 m 1) =
      ProbabilityTheory.variance (seqFPIndicator 3 m 1 1) (uniformHashMeasure 3 m 1) +
        2 * ProbabilityTheory.covariance (seqFPIndicator 3 m 1 1) (seqFPIndicator 3 m 1 2)
          (uniformHashMeasure 3 m 1) +
        ProbabilityTheory.variance (seqFPIndicator 3 m 1 2) (uniformHashMeasure 3 m 1) :=
    ProbabilityTheory.variance_fun_add hmem1 hmem2
  rw [hvar_add, bloom_sequential_covariance_eq m]
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpos : 0 < 2 * ((m : ℝ) - 1) / (m : ℝ) ^ 3 := by
    have hnum : 0 < 2 * ((m : ℝ) - 1) := by linarith
    have hden : 0 < (m : ℝ) ^ 3 := pow_pos (by linarith) 3
    exact div_pos hnum hden
  constructor
  · ring
  · linarith [show 2 * -(((m : ℝ) - 1) / (m : ℝ) ^ 3) = -(2 * ((m : ℝ) - 1) / (m : ℝ) ^ 3) by ring]

/-- **Joint non-vacuity witness for Equations (3.3)–(3.9)**: on the 4-element uniform
probability space
`Fin 2 × Fin 2` with the two independent coordinate events `A₂ = {(1, _)}` and `A₃ = {(_, 1)}`,
the pairwise-independence hypotheses of `variance_falsePositives_of_pairwise_indep` hold with
`E[X₂ + X₃] = 1` and `Var[X₂ + X₃] = 1/2`. -/
theorem errorStats_nonvacuity_witness :
    let μ : MeasureTheory.Measure (Fin 2 × Fin 2) :=
      (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × Fin 2)).toMeasure
    let A : ℕ → Set (Fin 2 × Fin 2) := fun i =>
      if i = 2 then {p | p.1 = 1} else if i = 3 then {p | p.2 = 1} else ∅
    MeasureTheory.IsProbabilityMeasure μ ∧
    (∀ i ∈ Finset.Icc 2 3, MeasurableSet (A i)) ∧
    ((Finset.Icc 2 3 : Set ℕ).Pairwise fun i j =>
      ProbabilityTheory.IndepFun ((A i).indicator (1 : Fin 2 × Fin 2 → ℝ))
        ((A j).indicator (1 : Fin 2 × Fin 2 → ℝ)) μ) ∧
    (∫ ω, (∑ i ∈ Finset.Icc 2 3, (A i).indicator (1 : Fin 2 × Fin 2 → ℝ) ω) ∂μ = 1) ∧
    (ProbabilityTheory.variance
      (fun ω => ∑ i ∈ Finset.Icc 2 3, (A i).indicator (1 : Fin 2 × Fin 2 → ℝ) ω) μ = 1 / 2) := by
  let μ : MeasureTheory.Measure (Fin 2 × Fin 2) :=
    (Cslib.Probability.PMF.uniformOfFintype (Fin 2 × Fin 2)).toMeasure
  let A : ℕ → Set (Fin 2 × Fin 2) := fun i =>
    if i = 2 then {p | p.1 = 1} else if i = 3 then {p | p.2 = 1} else ∅
  have hprob : MeasureTheory.IsProbabilityMeasure μ := by
    dsimp only [μ]; infer_instance
  have hreal : ∀ (E : Set (Fin 2 × Fin 2)) [DecidablePred (· ∈ E)],
      μ.real E = ((Finset.univ.filter (· ∈ E)).card : ℝ) / 4 := by
    intro E _
    rw [MeasureTheory.measureReal_def,
      Cslib.Probability.PMF.toMeasure_uniformOfFintype MeasurableSet.of_discrete,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      div_eq_mul_inv]
    norm_num
  have hA2_eq : A 2 = {p : Fin 2 × Fin 2 | p.1 = 1} := rfl
  have hA3_eq : A 3 = {p : Fin 2 × Fin 2 | p.2 = 1} := rfl
  have hA2 : μ.real (A 2) = 1 / 2 := by
    rw [hA2_eq, hreal]
    have hc : (Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 = 1)).card = 2 := by decide
    simpa [hc] using (by norm_num : (2 : ℝ) / 4 = 1 / 2)
  have hA3 : μ.real (A 3) = 1 / 2 := by
    rw [hA3_eq, hreal]
    have hc : (Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.2 = 1)).card = 2 := by decide
    simpa [hc] using (by norm_num : (2 : ℝ) / 4 = 1 / 2)
  have hindep23 : ProbabilityTheory.IndepFun
      ((A 2).indicator (1 : Fin 2 × Fin 2 → ℝ))
      ((A 3).indicator (1 : Fin 2 × Fin 2 → ℝ)) μ := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t _ _
    have hμ_eq : ∀ (E : Set (Fin 2 × Fin 2)) [DecidablePred (· ∈ E)],
        μ E = ((Finset.univ.filter (· ∈ E)).card : ENNReal) * (4 : ENNReal)⁻¹ := by
      intro E _
      rw [Cslib.Probability.PMF.toMeasure_uniformOfFintype MeasurableSet.of_discrete]
      norm_num
    classical
    have hpre : ∀ (E : Set (Fin 2 × Fin 2)) (u : Set ℝ),
        E.indicator (1 : Fin 2 × Fin 2 → ℝ) ⁻¹' u =
          if (1 : ℝ) ∈ u then (if (0 : ℝ) ∈ u then Set.univ else E)
          else (if (0 : ℝ) ∈ u then Eᶜ else ∅) := by
      intro E u
      ext p
      by_cases hp : p ∈ E <;> by_cases h1 : (1 : ℝ) ∈ u <;> by_cases h0 : (0 : ℝ) ∈ u <;>
        simp [hp, h1, h0]
    have hcard_one_two : ∀ (E F : Set (Fin 2 × Fin 2)) [DecidablePred (· ∈ E)]
        [DecidablePred (· ∈ F)],
        (Finset.univ.filter (· ∈ (E ∩ F : Set _))).card = 1 →
        (Finset.univ.filter (· ∈ E)).card = 2 →
        (Finset.univ.filter (· ∈ F)).card = 2 →
        μ (E ∩ F) = μ E * μ F := by
      intro E F _ _ hEF hE hF
      rw [hμ_eq (E ∩ F), hμ_eq E, hμ_eq F, hEF, hE, hF]
      simp only [Nat.cast_one, one_mul, Nat.cast_ofNat]
      rw [mul_mul_mul_comm, show (2 : ENNReal) * 2 = 4 by norm_num, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    rw [hpre (A 2) s, hpre (A 3) t, hA2_eq, hA3_eq]
    split_ifs <;> try simp only [Set.univ_inter, Set.inter_univ, Set.empty_inter, Set.inter_empty,
      MeasureTheory.measure_univ, MeasureTheory.measure_empty, one_mul, mul_one, zero_mul,
      mul_zero]
    · exact hcard_one_two {p | p.1 = 1} {p | p.2 = 1} (by decide) (by decide) (by decide)
    · exact hcard_one_two {p | p.1 = 1} {p | p.2 = 1}ᶜ (by decide) (by decide) (by decide)
    · exact hcard_one_two {p | p.1 = 1}ᶜ {p | p.2 = 1} (by decide) (by decide) (by decide)
    · exact hcard_one_two {p | p.1 = 1}ᶜ {p | p.2 = 1}ᶜ (by decide) (by decide) (by decide)
  have hpair : (Finset.Icc 2 3 : Set ℕ).Pairwise fun i j =>
      ProbabilityTheory.IndepFun ((A i).indicator (1 : Fin 2 × Fin 2 → ℝ))
        ((A j).indicator (1 : Fin 2 × Fin 2 → ℝ)) μ := by
    intro i hi j hj hne
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    have hi_cases : i = 2 ∨ i = 3 := by omega
    have hj_cases : j = 2 ∨ j = 3 := by omega
    rcases hi_cases with rfl | rfl <;> rcases hj_cases with rfl | rfl
    · exact absurd rfl hne
    · exact hindep23
    · exact hindep23.symm
    · exact absurd rfl hne
  refine ⟨hprob, fun _ _ => MeasurableSet.of_discrete, hpair, ?_, ?_⟩
  · rw [expected_falsePositives_eq_sum_prob μ 3 A (fun _ _ => MeasurableSet.of_discrete)]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide), hA2, hA3]
    norm_num
  · rw [(variance_falsePositives_of_pairwise_indep μ 3 A
      (fun _ _ => MeasurableSet.of_discrete) hpair).2]
    have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
    rw [hIcc, Finset.sum_pair (by decide), hA2, hA3]
    norm_num

end UniformHashModel

end Papers.arxiv_2305_05121
