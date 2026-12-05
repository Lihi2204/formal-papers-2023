module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cathy Yuanchen Li, Emily Wenger, Zeyuan
   Allen-Zhu, Francois Charton, Kristin Lauter, "SALSA VERDE: a machine learning attack on
   Learning With Errors with sparse small secrets", arXiv:2306.11641,
   https://arxiv.org/abs/2306.11641. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11641.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.UniformOn
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Variance Analysis, Gaussian Concentration, and the SALSA VERDE Scaling Law

Formalization of the variance calculations, Gaussian `68%` concentration threshold, uniform
standard deviation formulas, and recoverable Hamming-weight scaling laws of SALSA VERDE
(`arXiv:2306.11641`, §4 `main.tex:413–414` and §6 `main.tex:533–546`).

## Main results

* `Papers.arxiv_2306_11641.stddev_uniform_zero_q`,
  `Papers.arxiv_2306_11641.stddev_uniform_zero_alpha_q`,
  `Papers.arxiv_2306_11641.variance_discreteUniform_range`: exact continuous and discrete uniform
  standard deviations `q / √12`, `αq / √12`, and `((q^2 - 1) / 12)` (`main.tex:413–414,542–543`).
* `Papers.arxiv_2306_11641.variance_dotProduct_of_isTernary`,
  `Papers.arxiv_2306_11641.stddev_dotProduct_of_isTernary`,
  `Papers.arxiv_2306_11641.variance_dotProduct_binary_eq_ternary`: exact variance `h * σ_a^2`
  and standard deviation `√h * σ_a` for both binary and ternary secrets (`main.tex:538,545`).
* `Papers.arxiv_2306_11641.variance_noisyResidual_of_uncorrelated`,
  `Papers.arxiv_2306_11641.stddev_sub_le_add_stddev`: exact variance `h * σ_a^2 + σ_e^2` and
  subadditivity `σ(X - E) ≤ σ(X) + σ(E)` (`main.tex:538`).
* `Papers.arxiv_2306_11641.gaussianReal_one_sigma_eq_erf`,
  `Papers.arxiv_2306_11641.gaussianReal_half_q_iff_sigma_le`,
  `Papers.arxiv_2306_11641.erf_inv_sqrt_two_bounds`: exact `erf(1/√2)` concentration formula,
  equivalence with `σ ≤ q / 2`, and rigorous bounds `0.68 < erf(1/√2) < 0.69` (`main.tex:537`).
* `Papers.arxiv_2306_11641.scalingLaw_uniform_le_three`,
  `Papers.arxiv_2306_11641.scalingLaw_restricted_alpha`,
  `Papers.arxiv_2306_11641.scalingLaw_maxH_scale_inv_sq`,
  `Papers.arxiv_2306_11641.scalingLaw_salsa_alpha_values`: the `h ≤ 3` and `h ≤ 3 / α^2`
  scaling laws and concrete SALSA evaluations (`main.tex:539–545`).
-/

public section

namespace Papers.arxiv_2306_11641

open MeasureTheory ProbabilityTheory

/-! ### Uniform distribution variance and standard deviation (§4, §6, `main.tex:413–414,542–543`) -/

/-- The variance of the continuous uniform distribution on `(0, q]` is `q^2 / 12`
(`main.tex:413,542`). -/
theorem variance_uniform_zero_q {q : ℝ} (hq : 0 < q) :
    Var[id; TauCeti.Probability.uniformMeasure 0 q] = q ^ 2 / 12 := by
  simpa using TauCeti.Probability.variance_id_uniformMeasure hq

/-- The standard deviation of the continuous uniform distribution on `(0, q]` is `q / √12`
(`main.tex:414,542`). -/
theorem stddev_uniform_zero_q {q : ℝ} (hq : 0 < q) :
    Real.sqrt Var[id; TauCeti.Probability.uniformMeasure 0 q] = q / Real.sqrt 12 := by
  rw [variance_uniform_zero_q hq, Real.sqrt_div (sq_nonneg q), Real.sqrt_sq hq.le]

/-- The standard deviation of the continuous uniform distribution on `(0, αq]` is `αq / √12`
(`main.tex:543`). -/
theorem stddev_uniform_zero_alpha_q {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    Real.sqrt Var[id; TauCeti.Probability.uniformMeasure 0 (α * q)] = α * q / Real.sqrt 12 :=
  stddev_uniform_zero_q (mul_pos hα hq)

/-- Restricting uniform coordinates from `[0, q)` to `[0, αq)` yields exact reduction factor `α`
(`main.tex:413,543`). -/
theorem reductionFactor_uniform_alpha {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    Real.sqrt Var[id; TauCeti.Probability.uniformMeasure 0 (α * q)] /
      Real.sqrt Var[id; TauCeti.Probability.uniformMeasure 0 q] = α := by
  rw [stddev_uniform_zero_alpha_q hα hq, stddev_uniform_zero_q hq]
  have h12 : Real.sqrt 12 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hq0 : q ≠ 0 := hq.ne'
  field_simp

private lemma sum_range_nat_cast_real (q : ℕ) :
    ∑ k ∈ Finset.range q, (k : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma sum_range_sq_nat_cast_real (q : ℕ) :
    ∑ k ∈ Finset.range q, (k : ℝ) ^ 2 =
      (q : ℝ) * ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) / 6 := by
  induction q with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- The exact variance of the discrete uniform distribution on `{0, 1, ..., q - 1}` is
`(q^2 - 1) / 12` (strictly below the continuous approximation `q^2 / 12`). -/
theorem variance_discreteUniform_range {q : ℕ} (hq : 0 < q) :
    Var[fun k : ℕ ↦ (k : ℝ); uniformOn (Finset.range q : Set ℕ)] = ((q : ℝ) ^ 2 - 1) / 12 := by
  have hne : (Finset.range q : Set ℕ).Nonempty := ⟨0, by simp [hq]⟩
  have hfin : (Finset.range q : Set ℕ).Finite := Finset.finite_toSet _
  have : IsProbabilityMeasure (uniformOn (Finset.range q : Set ℕ)) :=
    isProbabilityMeasure_uniformOn hfin hne
  have hMem : MemLp (fun k : ℕ ↦ (k : ℝ)) 2 (uniformOn (Finset.range q : Set ℕ)) := by
    refine MemLp.of_bound (Finset.aemeasurable_uniformOn_finset _ _).aestronglyMeasurable
      (q : ℝ) ?_
    refine MeasureTheory.ae_iff.mpr ?_
    rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset_apply]
    simp only [Set.mem_ofPred_eq, not_le, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_range, not_lt]
    left
    intro k hk
    rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
    exact_mod_cast hk.le
  rw [variance_eq_sub hMem]
  have h1 : ∫ k : ℕ, (k : ℝ) ∂uniformOn (Finset.range q : Set ℕ) = ((q : ℝ) - 1) / 2 := by
    rw [Finset.integral_uniformOn_finset, Finset.card_range, smul_eq_mul, sum_range_nat_cast_real]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp
  have h2 :
      ∫ k : ℕ, ((fun k : ℕ ↦ (k : ℝ)) ^ 2) k ∂uniformOn (Finset.range q : Set ℕ) =
        ((q : ℝ) - 1) * (2 * (q : ℝ) - 1) / 6 := by
    have hsq : (fun k : ℕ ↦ ((fun k : ℕ ↦ (k : ℝ)) ^ 2) k) = fun k : ℕ ↦ (k : ℝ) ^ 2 := rfl
    rw [hsq, Finset.integral_uniformOn_finset, Finset.card_range, smul_eq_mul,
      sum_range_sq_nat_cast_real]
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    field_simp
  rw [h1, h2]
  ring

/-! ### Variance of `a · s` and `x = a · s - e` (§6, `main.tex:538,545`) -/

/-- Variance of a linear combination `∑ i, A_i * s_i` for pairwise uncorrelated coordinates `A_i`
with common variance `σ_a^2` (`main.tex:538`). -/
theorem variance_dotProduct_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ} {σ_a : ℝ}
    (hMem : ∀ i, MemLp (A i) 2 μ)
    (hUncorr : ∀ i j, i ≠ j → cov[A i, A j; μ] = 0)
    (hVar : ∀ i, Var[A i; μ] = σ_a ^ 2) (s : Fin n → ℤ) :
    Var[fun ω ↦ ∑ i : Fin n, A i ω * (s i : ℝ); μ] =
      (∑ i : Fin n, (s i : ℝ) ^ 2) * σ_a ^ 2 := by
  have hMemScaled : ∀ i, MemLp (fun ω ↦ A i ω * (s i : ℝ)) 2 μ :=
    fun i ↦ (hMem i).mul_const (s i : ℝ)
  rw [variance_fun_sum hMemScaled]
  have hcov : ∀ i j : Fin n,
      cov[fun ω ↦ A i ω * (s i : ℝ), fun ω ↦ A j ω * (s j : ℝ); μ] =
        if i = j then (s i : ℝ) ^ 2 * σ_a ^ 2 else 0 := by
    intro i j
    rw [covariance_mul_const_left, covariance_mul_const_right]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, covariance_self (hMem i).aestronglyMeasurable.aemeasurable, hVar i]
      ring
    · simp only [hij, ↓reduceIte, hUncorr i j hij]
      ring
  simp only [hcov, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]

/-- For any ternary (hence also binary) secret `s` with `h = hammingNorm s` nonzero entries, the
variance of `a · s` is `h * σ_a^2` (`main.tex:538,545`). -/
theorem variance_dotProduct_of_isTernary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ} {σ_a : ℝ}
    (hMem : ∀ i, MemLp (A i) 2 μ)
    (hUncorr : ∀ i j, i ≠ j → cov[A i, A j; μ] = 0)
    (hVar : ∀ i, Var[A i; μ] = σ_a ^ 2) {s : Fin n → ℤ} (hs : IsTernarySecret s) :
    Var[fun ω ↦ ∑ i : Fin n, A i ω * (s i : ℝ); μ] = (hammingNorm s : ℝ) * σ_a ^ 2 := by
  rw [variance_dotProduct_of_uncorrelated hMem hUncorr hVar s,
    sum_sq_real_eq_hammingNorm_of_isTernary hs]

/-- For any ternary (hence also binary) secret `s`, the standard deviation of `a · s` is
`√h * σ_a` (`main.tex:538,545`). -/
theorem stddev_dotProduct_of_isTernary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ} {σ_a : ℝ} (hσ : 0 ≤ σ_a)
    (hMem : ∀ i, MemLp (A i) 2 μ)
    (hUncorr : ∀ i j, i ≠ j → cov[A i, A j; μ] = 0)
    (hVar : ∀ i, Var[A i; μ] = σ_a ^ 2) {s : Fin n → ℤ} (hs : IsTernarySecret s) :
    Real.sqrt Var[fun ω ↦ ∑ i : Fin n, A i ω * (s i : ℝ); μ] =
      Real.sqrt (hammingNorm s : ℝ) * σ_a := by
  rw [variance_dotProduct_of_isTernary hMem hUncorr hVar hs,
    Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hσ]

/-- Binary and ternary secrets with the same number of nonzero entries `h` produce the exact same
variance for `a · s` (`main.tex:545`). -/
theorem variance_dotProduct_binary_eq_ternary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ} {σ_a : ℝ}
    (hMem : ∀ i, MemLp (A i) 2 μ)
    (hUncorr : ∀ i j, i ≠ j → cov[A i, A j; μ] = 0)
    (hVar : ∀ i, Var[A i; μ] = σ_a ^ 2)
    {s_b s_t : Fin n → ℤ} (hb : IsBinarySecret s_b) (ht : IsTernarySecret s_t)
    (hh : hammingNorm s_b = hammingNorm s_t) :
    Var[fun ω ↦ ∑ i : Fin n, A i ω * (s_b i : ℝ); μ] =
      Var[fun ω ↦ ∑ i : Fin n, A i ω * (s_t i : ℝ); μ] := by
  rw [variance_dotProduct_of_isTernary hMem hUncorr hVar hb.isTernarySecret,
    variance_dotProduct_of_isTernary hMem hUncorr hVar ht, hh]

/-- Cauchy–Schwarz inequality for covariance: `cov[X, Y; μ]^2 ≤ Var[X; μ] * Var[Y; μ]`. -/
theorem sq_covariance_le_mul_variance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    cov[X, Y; μ] ^ 2 ≤ Var[X; μ] * Var[Y; μ] := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * Var[X; μ] + 2 * t * cov[X, Y; μ] + Var[Y; μ] := by
    intro t
    have hnonneg : 0 ≤ Var[t • X + Y; μ] := variance_nonneg _ _
    rw [variance_add (hX.const_smul t) hY, variance_smul, covariance_smul_left] at hnonneg
    linarith
  by_cases hVx : Var[X; μ] = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * cov[X, Y; μ] + Var[Y; μ] := by
      intro t
      simpa [hVx] using hquad t
    by_contra hlt
    push Not at hlt
    rw [hVx, zero_mul] at hlt
    have hcov_ne : cov[X, Y; μ] ≠ 0 := by
      intro h0; rw [h0] at hlt; norm_num at hlt
    have hbad := hlin (-(Var[Y; μ] + 1) / (2 * cov[X, Y; μ]))
    have h2c : (2 : ℝ) * cov[X, Y; μ] ≠ 0 := mul_ne_zero (by norm_num) hcov_ne
    have hsimp :
        2 * (-(Var[Y; μ] + 1) / (2 * cov[X, Y; μ])) * cov[X, Y; μ] + Var[Y; μ] = -1 := by
      field_simp
      ring
    linarith
  · have hVxpos : 0 < Var[X; μ] := lt_of_le_of_ne (variance_nonneg X μ) (Ne.symm hVx)
    have hmin := hquad (-cov[X, Y; μ] / Var[X; μ])
    have hident :
        Var[X; μ] * ((-cov[X, Y; μ] / Var[X; μ]) ^ 2 * Var[X; μ] +
          2 * (-cov[X, Y; μ] / Var[X; μ]) * cov[X, Y; μ] + Var[Y; μ]) =
        Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by
      field_simp [hVx]
      ring
    have hprod : 0 ≤ Var[X; μ] * Var[Y; μ] - cov[X, Y; μ] ^ 2 := by
      rw [← hident]
      exact mul_nonneg hVxpos.le hmin
    linarith

/-- Triangle inequality for standard deviations: `√Var[X - Y] ≤ √Var[X] + √Var[Y]` without
requiring independence (`main.tex:538`). -/
theorem stddev_sub_le_add_stddev {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Real.sqrt Var[fun ω ↦ X ω - Y ω; μ] ≤
      Real.sqrt Var[X; μ] + Real.sqrt Var[Y; μ] := by
  have hcs := sq_covariance_le_mul_variance hX hY
  have habs : -cov[X, Y; μ] ≤ Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] := by
    have hsq : (-cov[X, Y; μ]) ^ 2 ≤ (Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ]) ^ 2 := by
      rw [neg_sq, mul_pow, Real.sq_sqrt (variance_nonneg X μ), Real.sq_sqrt (variance_nonneg Y μ)]
      exact hcs
    have hnn : 0 ≤ Real.sqrt Var[X; μ] * Real.sqrt Var[Y; μ] := by positivity
    nlinarith
  have hvar : Var[fun ω ↦ X ω - Y ω; μ] ≤ (Real.sqrt Var[X; μ] + Real.sqrt Var[Y; μ]) ^ 2 := by
    rw [variance_fun_sub hX hY]
    have hx := Real.sq_sqrt (variance_nonneg X μ)
    have hy := Real.sq_sqrt (variance_nonneg Y μ)
    nlinarith
  have hnn : 0 ≤ Real.sqrt Var[X; μ] + Real.sqrt Var[Y; μ] := by positivity
  calc Real.sqrt Var[fun ω ↦ X ω - Y ω; μ]
      ≤ Real.sqrt ((Real.sqrt Var[X; μ] + Real.sqrt Var[Y; μ]) ^ 2) := Real.sqrt_le_sqrt hvar
    _ = Real.sqrt Var[X; μ] + Real.sqrt Var[Y; μ] := Real.sqrt_sq hnn

/-- Exact variance `h * σ_a^2 + σ_e^2` and standard deviation upper bound `√h * σ_a + σ_e` for
the noisy residual `x = a · s - e` when `e` is uncorrelated with `a · s` (`main.tex:538`). -/
theorem variance_noisyResidual_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {n : ℕ} {A : Fin n → Ω → ℝ} {E : Ω → ℝ} {σ_a σ_e : ℝ}
    (hσa : 0 ≤ σ_a) (hσe : 0 ≤ σ_e)
    (hMemA : ∀ i, MemLp (A i) 2 μ) (hMemE : MemLp E 2 μ)
    (hUncorrA : ∀ i j, i ≠ j → cov[A i, A j; μ] = 0)
    (hVarA : ∀ i, Var[A i; μ] = σ_a ^ 2) (hVarE : Var[E; μ] = σ_e ^ 2)
    {s : Fin n → ℤ} (hs : IsTernarySecret s)
    (hUncorrE : cov[fun ω ↦ ∑ i : Fin n, A i ω * (s i : ℝ), E; μ] = 0) :
    Var[fun ω ↦ (∑ i : Fin n, A i ω * (s i : ℝ)) - E ω; μ] =
        (hammingNorm s : ℝ) * σ_a ^ 2 + σ_e ^ 2 ∧
      Real.sqrt Var[fun ω ↦ (∑ i : Fin n, A i ω * (s i : ℝ)) - E ω; μ] ≤
        Real.sqrt (hammingNorm s : ℝ) * σ_a + σ_e := by
  have hMemDot : MemLp (fun ω ↦ ∑ i : Fin n, A i ω * (s i : ℝ)) 2 μ := by
    classical
    have haux : ∀ t : Finset (Fin n), MemLp (fun ω ↦ ∑ i ∈ t, A i ω * (s i : ℝ)) 2 μ := by
      intro t
      induction t using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have hstep : (fun ω ↦ ∑ i ∈ insert a t, A i ω * (s i : ℝ)) =
            (fun ω ↦ A a ω * (s a : ℝ)) + (fun ω ↦ ∑ i ∈ t, A i ω * (s i : ℝ)) := by
          funext ω
          simp [Finset.sum_insert ha]
        rw [hstep]
        exact ((hMemA a).mul_const (s a : ℝ)).add ih
    exact haux Finset.univ
  have hvar : Var[fun ω ↦ (∑ i : Fin n, A i ω * (s i : ℝ)) - E ω; μ] =
      (hammingNorm s : ℝ) * σ_a ^ 2 + σ_e ^ 2 := by
    rw [variance_fun_sub hMemDot hMemE, hUncorrE,
      variance_dotProduct_of_isTernary hMemA hUncorrA hVarA hs, hVarE]
    ring
  refine ⟨hvar, ?_⟩
  have htri := stddev_sub_le_add_stddev hMemDot hMemE
  rw [stddev_dotProduct_of_isTernary hσa hMemA hUncorrA hVarA hs, hVarE,
    Real.sqrt_sq hσe] at htri
  exact htri

/-! ### Gaussian one-sigma mass (`> 68% > 67%`) and `σ_x ≤ q / 2` (`main.tex:537`) -/

/-- Centered Gaussian probability mass on `[-r, r]` equals `erf(r / (√2 * σ))`. -/
theorem gaussianReal_Icc_symm_eq_erf {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (-r) r) =
      TauCeti.Real.erf (r / (Real.sqrt 2 * σ)) := by
  let v : NNReal := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    intro h
    have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h
    exact hσ.ne' (sq_eq_zero_iff.mp h0)
  have hv_sqrt : Real.sqrt (v : ℝ) = σ := by
    change Real.sqrt (σ ^ 2) = σ
    exact Real.sqrt_sq hσ.le
  change (gaussianReal 0 v).real (Set.Icc (-r) r) = TauCeti.Real.erf (r / (Real.sqrt 2 * σ))
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 hv
    (by linarith) Set.Ioo_subset_Icc_self Set.Subset.rfl, hv_sqrt]
  simp only [sub_zero, neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Real.erf_neg]
  rw [div_div, mul_comm σ (Real.sqrt 2)]
  ring

/-- The probability that a zero-mean Gaussian with standard deviation `σ > 0` lies within one
standard deviation `[-σ, σ]` is `erf(1 / √2)` (`main.tex:537`). -/
theorem gaussianReal_one_sigma_eq_erf {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (-σ) σ) =
      TauCeti.Real.erf (1 / Real.sqrt 2) := by
  rw [gaussianReal_Icc_symm_eq_erf hσ hσ.le]
  have hσ0 : σ ≠ 0 := hσ.ne'
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  congr 1
  field_simp

/-- A zero-mean Gaussian with standard deviation `σ > 0` puts at least `erf(1/√2)` mass inside
`[-q/2, q/2]` if and only if `σ ≤ q / 2` (`main.tex:537`). -/
theorem gaussianReal_half_q_iff_sigma_le {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ) :
    σ ≤ q / 2 ↔
      TauCeti.Real.erf (1 / Real.sqrt 2) ≤
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc (-(q / 2)) (q / 2)) := by
  rw [gaussianReal_Icc_symm_eq_erf hσ (by positivity)]
  rw [TauCeti.Real.strictMono_erf.le_iff_le]
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hden : 0 < Real.sqrt 2 * σ := mul_pos h2 hσ
  rw [div_le_div_iff₀ h2 hden]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

private lemma exp_neg_ge_one_sub (u : ℝ) : 1 - u ≤ Real.exp (-u) := by
  have h := Real.add_one_le_exp (-u)
  linarith

private lemma exp_neg_le_quad {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt g (x - 1 + Real.exp (-x)) x := by
    intro x _
    have ha : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    convert (ha.fun_add hb).fun_sub h2 using 1
    norm_num
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      linarith [exp_neg_ge_one_sub x]
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

private lemma exp_neg_ge_cubic {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (1 - x + x ^ 2 / 2 - Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have ha : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (0 - 1) x :=
      (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    have hb : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 : ℕ) * x ^ (2 - 1) / 2) x :=
      (hasDerivAt_pow 2 x).div_const (2 : ℝ)
    have hc : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) ((3 : ℕ) * x ^ (3 - 1) / 6) x :=
      (hasDerivAt_pow 3 x).div_const (6 : ℝ)
    convert h1.fun_sub ((ha.fun_add hb).fun_sub hc) using 1
    norm_num
    ring
  have hmono : MonotoneOn g (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hderiv x hx0).deriv]
      linarith [exp_neg_le_quad hx0]
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  rw [hg0] at hge
  dsimp [g] at hge
  linarith

/-- Rigorous analytic bounds `0.68 < erf(1 / √2) < 0.69` verifying the Gaussian `68%` one-sigma
concentration rule (`main.tex:537`). -/
theorem erf_inv_sqrt_two_bounds :
    (68 : ℝ) / 100 < TauCeti.Real.erf (1 / Real.sqrt 2) ∧
      TauCeti.Real.erf (1 / Real.sqrt 2) < 69 / 100 := by
  set x : ℝ := 1 / Real.sqrt 2
  have hxpos : 0 < x := by positivity
  have hx2 : x ^ 2 = 1 / 2 := by
    dsimp [x]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hlo_int :
      ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) ≤
        ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on hxpos.le ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ ↦
        1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _
    · intro t _
      have h := exp_neg_ge_cubic (sq_nonneg t)
      linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring]
  have hhi_int :
      ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤
        ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2) := by
    refine intervalIntegral.integral_mono_on hxpos.le ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2).intervalIntegrable _ _
    · intro t _
      have h := exp_neg_le_quad (sq_nonneg t)
      linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring]
  have hlo_eval :
      ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) = (479 / 560 : ℝ) * x := by
    have hf : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3 + u ^ 5 / 10 - u ^ 7 / 42)
          (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) ((3 : ℕ) * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 10) ((5 : ℕ) * t ^ (5 - 1) / 10) t :=
        (hasDerivAt_pow 5 t).div_const (10 : ℝ)
      have h7 : HasDerivAt (fun u : ℝ ↦ u ^ 7 / 42) ((7 : ℕ) * t ^ (7 - 1) / 42) t :=
        (hasDerivAt_pow 7 t).div_const (42 : ℝ)
      convert ((h1.fun_sub h3).fun_add h5).fun_sub h7 using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6).intervalIntegrable
        0 x)]
    have hx3 : x ^ 3 = x * (1 / 2) := by rw [pow_succ, hx2]; ring
    have hx5 : x ^ 5 = x * (1 / 4) := by
      calc x ^ 5 = x * (x ^ 2) ^ 2 := by ring
        _ = x * (1 / 4) := by rw [hx2]; norm_num
    have hx7 : x ^ 7 = x * (1 / 8) := by
      calc x ^ 7 = x * (x ^ 2) ^ 3 := by ring
        _ = x * (1 / 8) := by rw [hx2]; norm_num
    rw [hx3, hx5, hx7]
    ring
  have hhi_eval :
      ∫ t in (0 : ℝ)..x, (1 - t ^ 2 + t ^ 4 / 2) = (103 / 120 : ℝ) * x := by
    have hf : ∀ t ∈ Set.uIcc (0 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ u - u ^ 3 / 3 + u ^ 5 / 10)
          (1 - t ^ 2 + t ^ 4 / 2) t := by
      intro t _
      have h1 : HasDerivAt (fun u : ℝ ↦ u) 1 t := hasDerivAt_id t
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 3) ((3 : ℕ) * t ^ (3 - 1) / 3) t :=
        (hasDerivAt_pow 3 t).div_const (3 : ℝ)
      have h5 : HasDerivAt (fun u : ℝ ↦ u ^ 5 / 10) ((5 : ℕ) * t ^ (5 - 1) / 10) t :=
        (hasDerivAt_pow 5 t).div_const (10 : ℝ)
      convert (h1.fun_sub h3).fun_add h5 using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf
      ((by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 + t ^ 4 / 2).intervalIntegrable 0 x)]
    have hx3 : x ^ 3 = x * (1 / 2) := by rw [pow_succ, hx2]; ring
    have hx5 : x ^ 5 = x * (1 / 4) := by
      calc x ^ 5 = x * (x ^ 2) ^ 2 := by ring
        _ = x * (1 / 4) := by rw [hx2]; norm_num
    rw [hx3, hx5]
    ring
  rw [TauCeti.Real.erf_def]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi_pos
  have hsqrt_2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hfac_pos : 0 < 2 / Real.sqrt Real.pi := by positivity
  constructor
  · have hstep : (2 / Real.sqrt Real.pi) * ((479 / 560 : ℝ) * x) ≤
        (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) :=
      mul_le_mul_of_nonneg_left (hlo_eval ▸ hlo_int) hfac_pos.le
    refine lt_of_lt_of_le ?_ hstep
    have hlhs_pos : 0 < (2 / Real.sqrt Real.pi) * ((479 / 560 : ℝ) * x) := by positivity
    have hsq : ((68 : ℝ) / 100) ^ 2 < ((2 / Real.sqrt Real.pi) * ((479 / 560 : ℝ) * x)) ^ 2 := by
      have hval : ((2 / Real.sqrt Real.pi) * ((479 / 560 : ℝ) * x)) ^ 2 =
          (479 : ℝ) ^ 2 / (2 * 280 ^ 2 * Real.pi) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hpi_pos.le, hx2]
        ring
      rw [hval, lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * 280 ^ 2 * Real.pi)]
      nlinarith [Real.pi_lt_d4]
    nlinarith
  · have hstep : (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤
        (2 / Real.sqrt Real.pi) * ((103 / 120 : ℝ) * x) :=
      mul_le_mul_of_nonneg_left (hhi_eval ▸ hhi_int) hfac_pos.le
    refine lt_of_le_of_lt hstep ?_
    have hrhs_pos : 0 < (2 / Real.sqrt Real.pi) * ((103 / 120 : ℝ) * x) := by positivity
    have hsq : ((2 / Real.sqrt Real.pi) * ((103 / 120 : ℝ) * x)) ^ 2 < ((69 : ℝ) / 100) ^ 2 := by
      have hval : ((2 / Real.sqrt Real.pi) * ((103 / 120 : ℝ) * x)) ^ 2 =
          (103 : ℝ) ^ 2 / (2 * 60 ^ 2 * Real.pi) := by
        rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hpi_pos.le, hx2]
        ring
      rw [hval, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * 60 ^ 2 * Real.pi)]
      nlinarith [Real.pi_gt_d4]
    nlinarith

/-- In particular, the Gaussian one-sigma mass exceeds SALSA VERDE's `67%` empirical `NoMod`
threshold (`main.tex:526,537`). -/
theorem sixty_seven_percent_lt_erf_inv_sqrt_two :
    (67 : ℝ) / 100 < TauCeti.Real.erf (1 / Real.sqrt 2) := by
  linarith [erf_inv_sqrt_two_bounds.1]

/-! ### Recoverable Hamming-weight scaling laws (§6, `main.tex:539–545`) -/

/-- Equivalent forms of the theoretical recoverability inequality `√h * σ_a ≤ q / 2`
(`main.tex:539`). -/
theorem scalingLaw_iff_sigma_le {h : ℕ} (hh : 0 < h) {σ_a q : ℝ} :
    Real.sqrt (h : ℝ) * σ_a ≤ q / 2 ↔ σ_a ≤ q / (2 * Real.sqrt (h : ℝ)) := by
  have hsh : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hh)
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.sqrt (h : ℝ))]
  constructor <;> intro hle <;> linarith

/-- Equivalent upper bound `h ≤ q^2 / (4 * σ_a^2)` on the recoverable Hamming weight. -/
theorem scalingLaw_iff_h_le {h : ℕ} {σ_a q : ℝ} (hσ : 0 < σ_a) (hq : 0 < q) :
    Real.sqrt (h : ℝ) * σ_a ≤ q / 2 ↔ (h : ℝ) ≤ q ^ 2 / (4 * σ_a ^ 2) := by
  have hden : 0 < 4 * σ_a ^ 2 := by positivity
  rw [le_div_iff₀ hden]
  have hlhs_nn : 0 ≤ Real.sqrt (h : ℝ) * σ_a := by positivity
  have hrhs_nn : 0 ≤ q / 2 := by positivity
  constructor
  · intro hle
    have hsq : (Real.sqrt (h : ℝ) * σ_a) ^ 2 ≤ (q / 2) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)] at hsq
    linarith
  · intro hle
    have hsq : (Real.sqrt (h : ℝ) * σ_a) ^ 2 ≤ (q / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg h)]
      linarith
    nlinarith

/-- Unpreprocessed SALSA scaling law: with uniform coordinates on `[0, q)` (`σ_a = q / √12`),
`√h * σ_a ≤ q / 2` holds if and only if `h ≤ 3` (`main.tex:542–543`). -/
theorem scalingLaw_uniform_le_three {h : ℕ} {q : ℝ} (hq : 0 < q) :
    Real.sqrt (h : ℝ) * (q / Real.sqrt 12) ≤ q / 2 ↔ h ≤ 3 := by
  have hσ : 0 < q / Real.sqrt 12 := by positivity
  rw [scalingLaw_iff_h_le hσ hq]
  have hval : q ^ 2 / (4 * (q / Real.sqrt 12) ^ 2) = 3 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    have hq0 : q ≠ 0 := hq.ne'
    field_simp
    norm_num
  rw [hval]
  exact_mod_cast Iff.rfl

/-- Restricted-range / reduced-variance scaling law: when `σ_a = αq / √12` (`α > 0`),
`√h * σ_a ≤ q / 2` holds if and only if `h ≤ 3 / α^2` (`main.tex:543–545`). -/
theorem scalingLaw_restricted_alpha {h : ℕ} {α q : ℝ} (hα : 0 < α) (hq : 0 < q) :
    Real.sqrt (h : ℝ) * (α * q / Real.sqrt 12) ≤ q / 2 ↔ (h : ℝ) ≤ 3 / α ^ 2 := by
  have hσ : 0 < α * q / Real.sqrt 12 := by positivity
  rw [scalingLaw_iff_h_le hσ hq]
  have hval : q ^ 2 / (4 * (α * q / Real.sqrt 12) ^ 2) = 3 / α ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 12)]
    have hq0 : q ≠ 0 := hq.ne'
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
    norm_num
  rw [hval]

/-- Scaling invariance: reducing the coordinate standard deviation by a factor `α > 0` increases
the theoretical maximal recoverable Hamming weight by a factor `1 / α^2` (`main.tex:545`). -/
theorem scalingLaw_maxH_scale_inv_sq {α σ_a q : ℝ} (hα : 0 < α) (hσ : 0 < σ_a) :
    q ^ 2 / (4 * (α * σ_a) ^ 2) = (1 / α ^ 2) * (q ^ 2 / (4 * σ_a ^ 2)) := by
  have hα0 : α ≠ 0 := hα.ne'
  have hσ0 : σ_a ≠ 0 := hσ.ne'
  field_simp

/-- Exact rational evaluations of `3 / α^2` at `α ∈ {0.6, 0.55, 0.5, 0.45}`, matching the
nearest-integer values `8, 10, 12, 15` reported in §6 (`main.tex:543`). -/
theorem scalingLaw_salsa_alpha_values :
    (3 : ℝ) / (6 / 10) ^ 2 = 25 / 3 ∧
      (3 : ℝ) / (55 / 100) ^ 2 = 1200 / 121 ∧
      (3 : ℝ) / (5 / 10) ^ 2 = 12 ∧
      (3 : ℝ) / (45 / 100) ^ 2 = 400 / 27 := by
  norm_num

end Papers.arxiv_2306_11641
