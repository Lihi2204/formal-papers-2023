module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Ishizaki, Taichi Ichimura,
   Takahiro Kawaguchi, Yuichiro Yano, Yuko Hanado, "Higher-Order Allan Variance for Atomic
   Clocks of Arbitrary Order: Mathematical Foundation", arXiv:2302.05556 (v1),
   https://arxiv.org/abs/2302.05556, DOI: https://doi.org/10.1088/1681-7575/ad02fe. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.StrongLaw
import TauCeti.Probability.Independence.InfinitePi

/-!
# Discrete-Time IID Gaussian Processes and Block Linear Aggregation

Measure-theoretic formalization of discrete-time scalar and vector independent and identically
distributed Gaussian processes, their automatic mean-zero and mutual-independence properties,
invariance under disjoint-block linear aggregation, and almost-sure strong law of large numbers
(`arXiv:2302.05556v1`, `manuscript4.0.tex`, Sections II.B, III,
and IV.B).

## Main declarations

- **Scalar and vector discrete-time IID Gaussian processes**:
  - `Papers.«arxiv-2302.05556».IsIIDGaussianProcess`,
    `Papers.«arxiv-2302.05556».isIIDGaussianProcess_iff`.
  - `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess`,
    `Papers.«arxiv-2302.05556».isIIDGaussianVecProcess_iff`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.crossMomentMatrix_eq_zero`.
- **Mean-zero property, mutual independence, and i.i.d. characterization**:
  - `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.isProbabilityMeasure`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.hasGaussianLaw`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.memLp_two`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.integrable`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.integral_eq_zero`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.variance_eq`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.covariance_eq_zero`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.iIndepFun`,
    `Papers.«arxiv-2302.05556».isIIDGaussianProcess_iff_iIndepFun`.
  - `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.isProbabilityMeasure`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.hasGaussianLaw`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integrable`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.coord_isIIDGaussianProcess`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.coord_hasGaussianLaw`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.coord_memLp_two`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_coord_eq_zero`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_eq_zero`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.iIndepFun`,
    `Papers.«arxiv-2302.05556».isIIDGaussianVecProcess_iff_iIndepFun`.
- **Disjoint-block linear aggregation**:
  - `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.blockLinear`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_blockLinear_eq_zero`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_blockLinear_sq_eq`.
- **Strong law of large numbers and non-vacuity witnesses**:
  - `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.strong_law_ae`,
    `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.strong_law_ae`.
  - `Papers.«arxiv-2302.05556».exists_nontrivial_isIIDGaussianProcess`,
    `Papers.«arxiv-2302.05556».exists_nontrivial_isIIDGaussianVecProcess`,
    `Papers.«arxiv-2302.05556».not_isIIDGaussianProcess_const_of_ne_zero`,
    `Papers.«arxiv-2302.05556».not_isIIDGaussianProcess_const_time`.

## Source correspondence

Corresponds to `arXiv:2302.05556v1` (`manuscript4.0.tex`):
- Section II.B (lines 303–313, discrete-time IID Gaussian process definition and equivalence with
  mean-zero mutually independent identically distributed Gaussian sequences):
  `Papers.«arxiv-2302.05556».IsIIDGaussianProcess`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.crossMomentMatrix_eq_zero`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.integral_eq_zero`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.iIndepFun`,
  `Papers.«arxiv-2302.05556».isIIDGaussianProcess_iff_iIndepFun`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_eq_zero`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.iIndepFun`,
  `Papers.«arxiv-2302.05556».isIIDGaussianVecProcess_iff_iIndepFun`.
- Section II.B (lines 317–335, almost-sure time-average convergence):
  `Papers.«arxiv-2302.05556».IsIIDGaussianProcess.strong_law_ae`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.strong_law_ae`.
- Sections III.A–III.B and IV.B (`\eqref{eq:YNKrep}`, `\label{thm:IIDG}`, `\label{thm:highallan}`,
  lines 468–475, 530–548, and 850–871, IID Gaussianity and second moment of disjoint-block linear
  combinations of discrete-time system noise):
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.blockLinear`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_blockLinear_eq_zero`,
  `Papers.«arxiv-2302.05556».IsIIDGaussianVecProcess.integral_blockLinear_sq_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_05556

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ProbabilityTheory Topology NNReal ENNReal

/-! ### 1. Scalar and vector discrete-time IID Gaussian processes -/

/-- A discrete-time real-valued stochastic process `f : ℕ → Ω → ℝ` is an independent and
identically distributed Gaussian process under `P` if it is jointly Gaussian, every time slice has
the same distribution as `f 0`, and distinct time slices satisfy $\mathbb{E}[f[k] f[k']] = 0$. -/
structure IsIIDGaussianProcess {Ω : Type*} [MeasurableSpace Ω]
    (f : ℕ → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- The discrete-time process is jointly Gaussian. -/
  isGaussianProcess : IsGaussianProcess f P
  /-- Every time slice has the same distribution as `f 0`. -/
  identDistrib : ∀ k : ℕ, IdentDistrib (f k) (f 0) P P
  /-- Distinct time slices satisfy $\mathbb{E}[f[k] f[k']] = 0$. -/
  crossMoment_eq_zero : ∀ ⦃k k' : ℕ⦄, k ≠ k' → ∫ ω, f k ω * f k' ω ∂P = 0

@[simp, grind =]
theorem isIIDGaussianProcess_iff {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsIIDGaussianProcess f P ↔
      IsGaussianProcess f P ∧
        (∀ k : ℕ, IdentDistrib (f k) (f 0) P P) ∧
        ∀ ⦃k k' : ℕ⦄, k ≠ k' → ∫ ω, f k ω * f k' ω ∂P = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A discrete-time vector-valued stochastic process `f : ℕ → Ω → Fin d → ℝ` is an independent
and identically distributed Gaussian process under `P` if it is jointly Gaussian, every time slice
has the same distribution as `f 0`, and distinct time slices satisfy
$\mathbb{E}[f[k] f[k']^{\mathsf{T}}] = 0$ entrywise. -/
structure IsIIDGaussianVecProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (f : ℕ → Ω → Fin d → ℝ) (P : Measure Ω) : Prop where
  /-- The discrete-time vector process is jointly Gaussian. -/
  isGaussianProcess : IsGaussianProcess f P
  /-- Every time slice has the same distribution as `f 0`. -/
  identDistrib : ∀ k : ℕ, IdentDistrib (f k) (f 0) P P
  /-- Distinct time slices satisfy $\mathbb{E}[f[k] f[k']^{\mathsf{T}}] = 0$ entrywise. -/
  crossMoment_eq_zero :
    ∀ ⦃k k' : ℕ⦄, k ≠ k' → ∀ i j : Fin d, ∫ ω, f k ω i * f k' ω j ∂P = 0

@[simp, grind =]
theorem isIIDGaussianVecProcess_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : ℕ → Ω → Fin d → ℝ} {P : Measure Ω} :
    IsIIDGaussianVecProcess f P ↔
      IsGaussianProcess f P ∧
        (∀ k : ℕ, IdentDistrib (f k) (f 0) P P) ∧
        ∀ ⦃k k' : ℕ⦄, k ≠ k' → ∀ i j : Fin d, ∫ ω, f k ω i * f k' ω j ∂P = 0 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Distinct time slices of an `IsIIDGaussianVecProcess` have zero cross-moment matrix
$\mathbb{E}[f[k] f[k']^{\mathsf{T}}] = 0$. -/
theorem IsIIDGaussianVecProcess.crossMomentMatrix_eq_zero {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : ℕ → Ω → Fin d → ℝ} {P : Measure Ω} (hf : IsIIDGaussianVecProcess f P) {k k' : ℕ}
    (hk : k ≠ k') :
    Matrix.of (fun i j ↦ ∫ ω, f k ω i * f k' ω j ∂P) = 0 := by
  ext i j
  simp [hf.crossMoment_eq_zero hk i j]

/-! ### 2. Mean-zero property, mutual independence, and i.i.d. characterization -/

section ScalarAPI

variable {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ} {P : Measure Ω}

/-- The underlying measure of a scalar `IsIIDGaussianProcess` is a probability measure. -/
theorem IsIIDGaussianProcess.isProbabilityMeasure (hf : IsIIDGaussianProcess f P) :
    IsProbabilityMeasure P :=
  hf.isGaussianProcess.isProbabilityMeasure

/-- Every marginal `f k` of a scalar `IsIIDGaussianProcess` has a Gaussian law. -/
theorem IsIIDGaussianProcess.hasGaussianLaw (hf : IsIIDGaussianProcess f P) (k : ℕ) :
    HasGaussianLaw (f k) P :=
  hf.isGaussianProcess.hasGaussianLaw_eval k

/-- Every marginal `f k` of a scalar `IsIIDGaussianProcess` belongs to $L^2(P)$. -/
theorem IsIIDGaussianProcess.memLp_two (hf : IsIIDGaussianProcess f P) (k : ℕ) :
    MemLp (f k) 2 P :=
  (hf.hasGaussianLaw k).memLp_two

/-- Every marginal `f k` of a scalar `IsIIDGaussianProcess` is integrable under `P`. -/
theorem IsIIDGaussianProcess.integrable (hf : IsIIDGaussianProcess f P) (k : ℕ) :
    Integrable (f k) P :=
  (hf.hasGaussianLaw k).integrable

/-- Every marginal `f k` of a scalar `IsIIDGaussianProcess` has the same variance as `f 0`. -/
theorem IsIIDGaussianProcess.variance_eq (hf : IsIIDGaussianProcess f P) (k : ℕ) :
    Var[f k; P] = Var[f 0; P] :=
  (hf.identDistrib k).variance_eq

/-- Identical distribution together with pairwise vanishing cross-moments forces every time slice
of a scalar `IsIIDGaussianProcess` to have expectation zero. -/
theorem IsIIDGaussianProcess.integral_eq_zero (hf : IsIIDGaussianProcess f P) (k : ℕ) :
    ∫ ω, f k ω ∂P = 0 := by
  have := hf.isProbabilityMeasure
  rw [(hf.identDistrib k).integral_eq]
  set μ : ℝ := ∫ ω, f 0 ω ∂P
  set σ2 : ℝ := ∫ ω, f 0 ω ^ 2 ∂P
  have hbound : ∀ K : ℕ, (K : ℝ) ^ 2 * μ ^ 2 ≤ (K : ℝ) * σ2 := by
    intro K
    let S : Ω → ℝ := ∑ i ∈ Finset.range K, f i
    have hS_lp : MemLp S 2 P := memLp_finsetSum' (Finset.range K) fun i _ ↦ hf.memLp_two i
    have hvar_nonneg : 0 ≤ Var[S; P] := variance_nonneg S P
    rw [variance_eq_sub hS_lp] at hvar_nonneg
    have hmean : P[S] = (K : ℝ) * μ := by
      change (∫ ω, (∑ i ∈ Finset.range K, f i) ω ∂P) = (K : ℝ) * μ
      simp_rw [Finset.sum_apply]
      rw [integral_finsetSum (Finset.range K) fun i _ ↦ hf.integrable i]
      have hconst : ∀ i ∈ Finset.range K, ∫ ω, f i ω ∂P = μ :=
        fun i _ ↦ (hf.identDistrib i).integral_eq
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsq : P[S ^ 2] = (K : ℝ) * σ2 := by
      have hexp : ∀ ω : Ω, (S ^ 2) ω =
          ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K, f i ω * f j ω := by
        intro ω
        simp only [S, Pi.pow_apply, Finset.sum_apply, sq, Finset.sum_mul_sum]
      change (∫ ω, (S ^ 2) ω ∂P) = (K : ℝ) * σ2
      simp_rw [hexp]
      have hint_mul (i j : ℕ) : Integrable (fun ω ↦ f i ω * f j ω) P :=
        (hf.memLp_two i).integrable_mul (hf.memLp_two j)
      rw [integral_finsetSum (Finset.range K) fun i _ ↦
        integrable_finsetSum (Finset.range K) fun j _ ↦ hint_mul i j]
      have hrow : ∀ i ∈ Finset.range K,
          (∫ ω, ∑ j ∈ Finset.range K, f i ω * f j ω ∂P) = σ2 := by
        intro i hi
        rw [integral_finsetSum (Finset.range K) fun j _ ↦ hint_mul i j]
        rw [Finset.sum_eq_single i]
        · simp_rw [← sq]
          exact ((hf.identDistrib i).sq).integral_eq
        · intro j _ hji
          exact hf.crossMoment_eq_zero hji.symm
        · intro hi_not
          exact False.elim (hi_not hi)
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsq, hmean, mul_pow] at hvar_nonneg
    linarith
  by_contra hμ
  have hμ2 : 0 < μ ^ 2 := sq_pos_of_ne_zero hμ
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (σ2 / μ ^ 2)
  let K : ℕ := max K₀ 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_max_right K₀ 1)
  have hK_gt : σ2 / μ ^ 2 < (K : ℝ) :=
    lt_of_lt_of_le hK₀ (Nat.cast_le.mpr (le_max_left K₀ 1))
  have hσ_lt : σ2 < (K : ℝ) * μ ^ 2 := (div_lt_iff₀ hμ2).mp hK_gt
  have hmul_lt : (K : ℝ) * σ2 < (K : ℝ) ^ 2 * μ ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_left hσ_lt hK_pos]
  linarith [hbound K]

/-- Distinct time slices of a scalar `IsIIDGaussianProcess` have zero covariance. -/
theorem IsIIDGaussianProcess.covariance_eq_zero (hf : IsIIDGaussianProcess f P) {k k' : ℕ}
    (h : k ≠ k') :
    cov[f k, f k'; P] = 0 := by
  have := hf.isProbabilityMeasure
  rw [covariance_eq_sub (hf.memLp_two k) (hf.memLp_two k')]
  change (∫ ω, f k ω * f k' ω ∂P) - (∫ ω, f k ω ∂P) * ∫ ω, f k' ω ∂P = 0
  rw [hf.crossMoment_eq_zero h, hf.integral_eq_zero k, zero_mul, sub_zero]

/-- The time slices of a scalar `IsIIDGaussianProcess` are mutually independent. -/
theorem IsIIDGaussianProcess.iIndepFun (hf : IsIIDGaussianProcess f P) :
    iIndepFun f P := by
  rw [iIndepFun_iff_finset]
  intro s
  exact (hf.isGaussianProcess.hasGaussianLaw s).iIndepFun_of_covariance_eq_zero fun i j hij ↦
    hf.covariance_eq_zero (Subtype.coe_ne_coe.mpr hij)

/-- A discrete-time scalar process `f` satisfies `IsIIDGaussianProcess f P` if and only if its
time slices are mutually independent, identically distributed with `f 0`, and `f 0` is a mean-zero
Gaussian random variable. -/
theorem isIIDGaussianProcess_iff_iIndepFun :
    IsIIDGaussianProcess f P ↔
      iIndepFun f P ∧
        (∀ k : ℕ, IdentDistrib (f k) (f 0) P P) ∧
        HasGaussianLaw (f 0) P ∧
        ∫ ω, f 0 ω ∂P = 0 := by
  constructor
  · intro hf
    exact ⟨hf.iIndepFun, hf.identDistrib, hf.hasGaussianLaw 0, hf.integral_eq_zero 0⟩
  · rintro ⟨hindep, hident, hgauss0, hmean0⟩
    have := hindep.isProbabilityMeasure
    have hgauss : ∀ k : ℕ, HasGaussianLaw (f k) P := fun k ↦
      { aemeasurable := (hident k).aemeasurable_fst
        isGaussian_map := by
          rw [(hident k).map_eq]
          exact hgauss0.isGaussian_map }
    refine ⟨⟨fun I ↦ (hindep.restrict I).hasGaussianLaw fun i ↦ hgauss i.1⟩, hident, ?_⟩
    intro k k' hkk'
    have hcov : cov[f k, f k'; P] = 0 :=
      (hindep.indepFun hkk').covariance_eq_zero (hgauss k).memLp_two (hgauss k').memLp_two
    rw [covariance_eq_sub (hgauss k).memLp_two (hgauss k').memLp_two] at hcov
    change (∫ ω, f k ω * f k' ω ∂P) - (∫ ω, f k ω ∂P) * ∫ ω, f k' ω ∂P = 0 at hcov
    rwa [(hident k).integral_eq, hmean0, zero_mul, sub_zero] at hcov

end ScalarAPI

section VectorAPI

variable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {f : ℕ → Ω → Fin d → ℝ} {P : Measure Ω}

/-- The underlying measure of an `IsIIDGaussianVecProcess` is a probability measure. -/
theorem IsIIDGaussianVecProcess.isProbabilityMeasure (hf : IsIIDGaussianVecProcess f P) :
    IsProbabilityMeasure P :=
  hf.isGaussianProcess.isProbabilityMeasure

/-- Every marginal `f k` of an `IsIIDGaussianVecProcess` has a Gaussian law on `Fin d → ℝ`. -/
theorem IsIIDGaussianVecProcess.hasGaussianLaw (hf : IsIIDGaussianVecProcess f P) (k : ℕ) :
    HasGaussianLaw (f k) P :=
  hf.isGaussianProcess.hasGaussianLaw_eval k

/-- Every marginal `f k` of an `IsIIDGaussianVecProcess` is Bochner integrable under `P`. -/
theorem IsIIDGaussianVecProcess.integrable (hf : IsIIDGaussianVecProcess f P) (k : ℕ) :
    Integrable (f k) P :=
  (hf.hasGaussianLaw k).integrable

/-- Every coordinate projection `fun k ω ↦ f k ω i` of an `IsIIDGaussianVecProcess` is a scalar
`IsIIDGaussianProcess`. -/
theorem IsIIDGaussianVecProcess.coord_isIIDGaussianProcess (hf : IsIIDGaussianVecProcess f P)
    (i : Fin d) :
    IsIIDGaussianProcess (fun k ω ↦ f k ω i) P where
  isGaussianProcess := hf.isGaussianProcess.comp_left fun _ ↦ ContinuousLinearMap.proj i
  identDistrib k := (hf.identDistrib k).comp (measurable_pi_apply i)
  crossMoment_eq_zero _ _ hk := hf.crossMoment_eq_zero hk i i

/-- Every coordinate `fun ω ↦ f k ω i` of an `IsIIDGaussianVecProcess` has a Gaussian law. -/
theorem IsIIDGaussianVecProcess.coord_hasGaussianLaw (hf : IsIIDGaussianVecProcess f P)
    (k : ℕ) (i : Fin d) :
    HasGaussianLaw (fun ω ↦ f k ω i) P :=
  (hf.coord_isIIDGaussianProcess i).hasGaussianLaw k

/-- Every coordinate `fun ω ↦ f k ω i` of an `IsIIDGaussianVecProcess` belongs to $L^2(P)$. -/
theorem IsIIDGaussianVecProcess.coord_memLp_two (hf : IsIIDGaussianVecProcess f P)
    (k : ℕ) (i : Fin d) :
    MemLp (fun ω ↦ f k ω i) 2 P :=
  (hf.coord_isIIDGaussianProcess i).memLp_two k

/-- Every coordinate `fun ω ↦ f k ω i` of an `IsIIDGaussianVecProcess` has expectation zero. -/
theorem IsIIDGaussianVecProcess.integral_coord_eq_zero (hf : IsIIDGaussianVecProcess f P)
    (k : ℕ) (i : Fin d) :
    ∫ ω, f k ω i ∂P = 0 :=
  (hf.coord_isIIDGaussianProcess i).integral_eq_zero k

/-- Every vector marginal `f k` of an `IsIIDGaussianVecProcess` has expectation zero. -/
theorem IsIIDGaussianVecProcess.integral_eq_zero (hf : IsIIDGaussianVecProcess f P) (k : ℕ) :
    ∫ ω, f k ω ∂P = 0 := by
  ext i
  have hproj := (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (hf.integrable k)
  simpa [Function.comp_def, hf.integral_coord_eq_zero k i] using hproj.symm

/-- The vector time slices of an `IsIIDGaussianVecProcess` are mutually independent. -/
theorem IsIIDGaussianVecProcess.iIndepFun (hf : IsIIDGaussianVecProcess f P) :
    iIndepFun f P := by
  have := hf.isProbabilityMeasure
  rw [iIndepFun_iff_finset]
  intro s
  have hgauss : HasGaussianLaw (fun ω (i : s) (r : Fin d) ↦ f i.1 ω r) P :=
    hf.isGaussianProcess.hasGaussianLaw s
  exact HasGaussianLaw.iIndepFun_of_covariance_eval
    (X := fun (i : s) (r : Fin d) ω ↦ f i.1 ω r) hgauss fun i j hij r l ↦ by
      rw [covariance_eq_sub (hf.coord_memLp_two i.1 r) (hf.coord_memLp_two j.1 l)]
      change (∫ ω, f i.1 ω r * f j.1 ω l ∂P) -
        (∫ ω, f i.1 ω r ∂P) * ∫ ω, f j.1 ω l ∂P = 0
      rw [hf.crossMoment_eq_zero (Subtype.coe_ne_coe.mpr hij) r l,
        hf.integral_coord_eq_zero i.1 r, zero_mul, sub_zero]

/-- A discrete-time vector process `f` satisfies `IsIIDGaussianVecProcess f P` if and only if its
time slices are mutually independent, identically distributed with `f 0`, and `f 0` is a mean-zero
Gaussian random vector. -/
theorem isIIDGaussianVecProcess_iff_iIndepFun :
    IsIIDGaussianVecProcess f P ↔
      iIndepFun f P ∧
        (∀ k : ℕ, IdentDistrib (f k) (f 0) P P) ∧
        HasGaussianLaw (f 0) P ∧
        ∫ ω, f 0 ω ∂P = 0 := by
  constructor
  · intro hf
    exact ⟨hf.iIndepFun, hf.identDistrib, hf.hasGaussianLaw 0, hf.integral_eq_zero 0⟩
  · rintro ⟨hindep, hident, hgauss0, hmean0⟩
    have := hindep.isProbabilityMeasure
    have hgauss : ∀ k : ℕ, HasGaussianLaw (f k) P := fun k ↦
      { aemeasurable := (hident k).aemeasurable_fst
        isGaussian_map := by
          rw [(hident k).map_eq]
          exact hgauss0.isGaussian_map }
    have hcoord0 : ∀ (k : ℕ) (i : Fin d), ∫ ω, f k ω i ∂P = 0 := by
      intro k i
      have hproj := (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm (hgauss k).integrable
      change (∫ ω, f k ω i ∂P) = (∫ ω, f k ω ∂P) i at hproj
      rw [hproj, (hident k).integral_eq, hmean0, Pi.zero_apply]
    refine ⟨⟨fun I ↦ (hindep.restrict I).hasGaussianLaw fun i ↦ hgauss i.1⟩, hident, ?_⟩
    intro k k' hkk' i j
    have hind_ij : (fun ω ↦ f k ω i) ⟂ᵢ[P] (fun ω ↦ f k' ω j) :=
      (hindep.indepFun hkk').comp (measurable_pi_apply i) (measurable_pi_apply j)
    have hlp_i : MemLp (fun ω ↦ f k ω i) 2 P := ((hgauss k).eval i).memLp_two
    have hlp_j : MemLp (fun ω ↦ f k' ω j) 2 P := ((hgauss k').eval j).memLp_two
    have hcov : cov[fun ω ↦ f k ω i, fun ω ↦ f k' ω j; P] = 0 :=
      hind_ij.covariance_eq_zero hlp_i hlp_j
    rw [covariance_eq_sub hlp_i hlp_j] at hcov
    change (∫ ω, f k ω i * f k' ω j ∂P) -
      (∫ ω, f k ω i ∂P) * ∫ ω, f k' ω j ∂P = 0 at hcov
    rwa [hcoord0 k i, zero_mul, sub_zero] at hcov

end VectorAPI

/-! ### 3. Disjoint-block linear aggregation -/

section BlockLinear

private lemma blockIndex_eq_add_sub {m : ℕ} (K : ℕ) (i : Fin (m + 1)) :
    (m + 1) * (K + 1) - 1 - i.1 = (m + 1) * K + (m - i.1) := by
  have hi : i.1 < m + 1 := i.2
  rw [mul_add_one]
  omega

private lemma blockIndex_injective {m : ℕ} (K : ℕ) :
    Function.Injective (fun i : Fin (m + 1) ↦ (m + 1) * (K + 1) - 1 - i.1) := by
  intro i j hij
  dsimp only at hij
  rw [blockIndex_eq_add_sub, blockIndex_eq_add_sub] at hij
  have hi : i.1 < m + 1 := i.2
  have hj : j.1 < m + 1 := j.2
  exact Fin.ext (by omega)

private lemma blockIndex_ne_of_ne {m K K' : ℕ} (hKK' : K ≠ K') (i j : Fin (m + 1)) :
    (m + 1) * (K + 1) - 1 - i.1 ≠ (m + 1) * (K' + 1) - 1 - j.1 := by
  rw [blockIndex_eq_add_sub, blockIndex_eq_add_sub]
  have hi : i.1 < m + 1 := i.2
  have hj : j.1 < m + 1 := j.2
  rcases lt_trichotomy K K' with hlt | rfl | hgt
  · have hmul : (m + 1) * K + (m + 1) ≤ (m + 1) * K' := by
      simpa [mul_add_one] using Nat.mul_le_mul_left (m + 1) hlt
    omega
  · exact False.elim (hKK' rfl)
  · have hmul : (m + 1) * K' + (m + 1) ≤ (m + 1) * K := by
      simpa [mul_add_one] using Nat.mul_le_mul_left (m + 1) hgt
    omega

private lemma dotProduct_mul_dotProduct_eq {Ω : Type*} {d : ℕ} (v : ℕ → Ω → Fin d → ℝ)
    (x y : Fin d → ℝ) (k k' : ℕ) :
    (fun ω : Ω ↦ (x ⬝ᵥ v k ω) * (y ⬝ᵥ v k' ω)) =
      fun ω ↦ ∑ r : Fin d, ∑ s : Fin d, (x r * y s) * (v k ω r * v k' ω s) := by
  ext ω
  simp only [dotProduct, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

variable {Ω : Type*} [MeasurableSpace Ω] {d N : ℕ} {v : ℕ → Ω → Fin d → ℝ} {P : Measure Ω}

private lemma integrable_dotProduct_mul_dotProduct (hv : IsIIDGaussianVecProcess v P)
    (x y : Fin d → ℝ) (k k' : ℕ) :
    Integrable (fun ω ↦ (x ⬝ᵥ v k ω) * (y ⬝ᵥ v k' ω)) P := by
  rw [dotProduct_mul_dotProduct_eq]
  exact integrable_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦
      ((hv.coord_memLp_two k r).integrable_mul (hv.coord_memLp_two k' s)).const_mul (x r * y s)

private lemma integral_dotProduct_mul_dotProduct (hv : IsIIDGaussianVecProcess v P)
    (x y : Fin d → ℝ) (k k' : ℕ) :
    (∫ ω, (x ⬝ᵥ v k ω) * (y ⬝ᵥ v k' ω) ∂P) =
      ∑ r : Fin d, ∑ s : Fin d, x r * y s * ∫ ω, v k ω r * v k' ω s ∂P := by
  have hint_rs (r s : Fin d) :
      Integrable (fun ω ↦ (x r * y s) * (v k ω r * v k' ω s)) P :=
    ((hv.coord_memLp_two k r).integrable_mul (hv.coord_memLp_two k' s)).const_mul (x r * y s)
  rw [dotProduct_mul_dotProduct_eq, integral_finsetSum Finset.univ fun r _ ↦
    integrable_finsetSum Finset.univ fun s _ ↦ hint_rs r s]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun s _ ↦ hint_rs r s]
  exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul (x r * y s) _

/-- Disjoint-block linear combinations
$K \mapsto \sum_{i = 0}^{N - 1} u_i^{\mathsf{T}} v[N (K + 1) - 1 - i]$
of an `IsIIDGaussianVecProcess` form a scalar `IsIIDGaussianProcess` for any $1 \le N$. -/
theorem IsIIDGaussianVecProcess.blockLinear (hv : IsIIDGaussianVecProcess v P) (hN : 1 ≤ N)
    (u : Fin N → Fin d → ℝ) :
    IsIIDGaussianProcess
      (fun (K : ℕ) (ω : Ω) ↦ ∑ i : Fin N, u i ⬝ᵥ v (N * (K + 1) - 1 - i.1) ω) P := by
  have := hv.isProbabilityMeasure
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hN
  let idx : ℕ → Fin (m + 1) → ℕ := fun K i ↦ (m + 1) * (K + 1) - 1 - i.1
  refine ⟨?_, ?_, ?_⟩
  · refine hv.isGaussianProcess.of_isGaussianProcess fun K ↦ ?_
    classical
    let I : Finset ℕ := Finset.univ.image (idx K)
    let L : (I → Fin d → ℝ) →L[ℝ] ℝ :=
      { toFun x := ∑ i : Fin (m + 1),
          u i ⬝ᵥ x ⟨idx K i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
        map_add' x y := by simp [dotProduct_add, Finset.sum_add_distrib]
        map_smul' c x := by simp [dotProduct_smul, Finset.mul_sum] }
    exact ⟨I, L, fun ω ↦ by simp [L, idx, Finset.restrict_def]⟩
  · intro K
    have hmap_tuple : ∀ K' : ℕ,
        P.map (fun ω (i : Fin (m + 1)) ↦ v (idx K' i) ω) =
          Measure.pi (fun _ : Fin (m + 1) ↦ P.map (v 0)) := by
      intro K'
      have hindK : ProbabilityTheory.iIndepFun (fun i : Fin (m + 1) ↦ v (idx K' i)) P :=
        hv.iIndepFun.precomp (blockIndex_injective K')
      rw [hindK.map_fun_eq_pi_map fun i ↦ hv.isGaussianProcess.aemeasurable (idx K' i)]
      congr 1
      funext i
      exact (hv.identDistrib (idx K' i)).map_eq
    have hident_tuple :
        IdentDistrib (fun ω (i : Fin (m + 1)) ↦ v (idx K i) ω)
          (fun ω (i : Fin (m + 1)) ↦ v (idx 0 i) ω) P P :=
      { aemeasurable_fst := aemeasurable_pi_iff.mpr fun i ↦
          hv.isGaussianProcess.aemeasurable (idx K i)
        aemeasurable_snd := aemeasurable_pi_iff.mpr fun i ↦
          hv.isGaussianProcess.aemeasurable (idx 0 i)
        map_eq := by rw [hmap_tuple K, hmap_tuple 0] }
    let Φ : (Fin (m + 1) → Fin d → ℝ) → ℝ := fun z ↦ ∑ i : Fin (m + 1), u i ⬝ᵥ z i
    have hΦ_meas : Measurable Φ := by
      simp only [Φ, dotProduct]
      fun_prop
    exact hident_tuple.comp hΦ_meas
  · intro K K' hKK'
    have hexp :
        (fun ω : Ω ↦
          (∑ i : Fin (m + 1), u i ⬝ᵥ v (idx K i) ω) *
            (∑ j : Fin (m + 1), u j ⬝ᵥ v (idx K' j) ω)) =
        fun ω ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (u i ⬝ᵥ v (idx K i) ω) * (u j ⬝ᵥ v (idx K' j) ω) := by
      ext ω
      rw [Finset.sum_mul_sum]
    rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_dotProduct_mul_dotProduct hv (u i) (u j) (idx K i) (idx K' j)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_dotProduct_mul_dotProduct hv (u i) (u j) (idx K i) (idx K' j)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_dotProduct_mul_dotProduct hv]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    rw [hv.crossMoment_eq_zero (blockIndex_ne_of_ne hKK' i j) r s, mul_zero]

/-- For $1 \le N$, every block-aggregated linear combination
$\sum_{i = 0}^{N - 1} u_i^{\mathsf{T}} v[N (K + 1) - 1 - i]$ of an `IsIIDGaussianVecProcess` has
expectation zero. -/
theorem IsIIDGaussianVecProcess.integral_blockLinear_eq_zero (hv : IsIIDGaussianVecProcess v P)
    (hN : 1 ≤ N) (u : Fin N → Fin d → ℝ) (K : ℕ) :
    ∫ ω, (∑ i : Fin N, u i ⬝ᵥ v (N * (K + 1) - 1 - i.1) ω) ∂P = 0 :=
  (hv.blockLinear hN u).integral_eq_zero K

/-- For $1 \le N$, the second moment of the block-aggregated linear combination
$\sum_{i = 0}^{N - 1} u_i^{\mathsf{T}} v[N (K + 1) - 1 - i]$ equals
$\sum_{i = 0}^{N - 1} u_i^{\mathsf{T}} Q_0 u_i$, where
$Q_0 = \mathbb{E}[v[0] v[0]^{\mathsf{T}}]$. -/
theorem IsIIDGaussianVecProcess.integral_blockLinear_sq_eq (hv : IsIIDGaussianVecProcess v P)
    (hN : 1 ≤ N) (u : Fin N → Fin d → ℝ) (K : ℕ) :
    (∫ ω, (∑ i : Fin N, u i ⬝ᵥ v (N * (K + 1) - 1 - i.1) ω) ^ 2 ∂P) =
      ∑ i : Fin N, u i ⬝ᵥ (Matrix.of (fun r s ↦ ∫ ω, v 0 ω r * v 0 ω s ∂P) *ᵥ u i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hN
  let idx : Fin (m + 1) → ℕ := fun i ↦ (m + 1) * (K + 1) - 1 - i.1
  have hexp :
      (fun ω : Ω ↦ (∑ i : Fin (m + 1), u i ⬝ᵥ v (idx i) ω) ^ 2) =
        fun ω ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          (u i ⬝ᵥ v (idx i) ω) * (u j ⬝ᵥ v (idx j) ω) := by
    ext ω
    rw [sq, Finset.sum_mul_sum]
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_dotProduct_mul_dotProduct hv (u i) (u j) (idx i) (idx j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_dotProduct_mul_dotProduct hv (u i) (u j) (idx i) (idx j)]
  rw [Finset.sum_eq_single i]
  · rw [integral_dotProduct_mul_dotProduct hv]
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
    have hident_rs :
        IdentDistrib (fun ω ↦ v (idx i) ω r * v (idx i) ω s)
          (fun ω ↦ v 0 ω r * v 0 ω s) P P :=
      (hv.identDistrib (idx i)).comp ((measurable_pi_apply r).mul (measurable_pi_apply s))
    rw [hident_rs.integral_eq]
    ring
  · intro j _ hji
    rw [integral_dotProduct_mul_dotProduct hv]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : idx i ≠ idx j := fun heq ↦ hji (blockIndex_injective K heq).symm
    rw [hv.crossMoment_eq_zero hne r s, mul_zero]
  · intro hi_not
    exact False.elim (hi_not (Finset.mem_univ i))

end BlockLinear

/-! ### 4. Strong law of large numbers for IID Gaussian processes -/

/-- Almost-sure strong law of large numbers for a scalar `IsIIDGaussianProcess`: the sample average
$\frac{1}{K} \sum_{k = 0}^{K - 1} f[k]$ converges almost surely to $\mathbb{E}[f[k_0]]$ for every
time index $k_0 \in \mathbb{N}$. -/
theorem IsIIDGaussianProcess.strong_law_ae {Ω : Type*} [MeasurableSpace Ω]
    {f : ℕ → Ω → ℝ} {P : Measure Ω} (hf : IsIIDGaussianProcess f P) (k₀ : ℕ) :
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f k ω)
        Filter.atTop (nhds (∫ ω', f k₀ ω' ∂P)) := by
  rw [(hf.identDistrib k₀).integral_eq]
  exact ProbabilityTheory.strong_law_ae f (hf.integrable 0)
    (fun _ _ hij ↦ hf.iIndepFun.indepFun hij) hf.identDistrib

/-- Almost-sure strong law of large numbers for a vector `IsIIDGaussianVecProcess`: the sample
average $\frac{1}{K} \sum_{k = 0}^{K - 1} f[k]$ converges almost surely to $\mathbb{E}[f[k_0]]$
for every time index $k_0 \in \mathbb{N}$. -/
theorem IsIIDGaussianVecProcess.strong_law_ae {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {f : ℕ → Ω → Fin d → ℝ} {P : Measure Ω} (hf : IsIIDGaussianVecProcess f P) (k₀ : ℕ) :
    ∀ᵐ ω ∂P,
      Filter.Tendsto (fun K : ℕ ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, f k ω)
        Filter.atTop (nhds (∫ ω', f k₀ ω' ∂P)) := by
  rw [(hf.identDistrib k₀).integral_eq]
  exact ProbabilityTheory.strong_law_ae f (hf.integrable 0)
    (fun _ _ hij ↦ hf.iIndepFun.indepFun hij) hf.identDistrib

/-! ### 5. Non-vacuity and sharpness witnesses -/

private lemma isIIDGaussianProcess_eval_infinitePi (v : ℝ≥0) :
    IsIIDGaussianProcess (fun k (ω : ℕ → ℝ) ↦ ω k)
      (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 v
  have hmap0 : P.map (fun ω : ℕ → ℝ ↦ ω 0) = gaussianReal 0 v :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 v) 0
  rw [isIIDGaussianProcess_iff_iIndepFun]
  refine ⟨TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 v),
    fun k ↦ Measure.identDistrib_eval_infinitePi (gaussianReal 0 v) k 0, ?_, ?_⟩
  · exact
      { aemeasurable := (measurable_pi_apply 0).aemeasurable
        isGaussian_map := by rw [hmap0]; infer_instance }
  · have heq := (integral_map (measurable_pi_apply 0).aemeasurable
      measurable_id'.aestronglyMeasurable (μ := P)).symm
    rw [heq, hmap0, integral_id_gaussianReal]

private lemma integral_sq_gaussianReal_zero_one : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have hvar0 : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 :=
    variance_of_integral_eq_zero measurable_id'.aemeasurable integral_id_gaussianReal
  rw [hvar0] at hvar
  exact_mod_cast hvar

/-- Explicit non-degenerate positive witness for `IsIIDGaussianProcess`: an infinite product of
standard normal laws `gaussianReal 0 1` carries a scalar `IsIIDGaussianProcess` of unit variance at
every time step. -/
theorem exists_nontrivial_isIIDGaussianProcess :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (f : ℕ → Ω → ℝ),
      IsIIDGaussianProcess f P ∧ ∀ k : ℕ, Var[f k; P] = 1 := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  refine ⟨ℕ → ℝ, inferInstance, P, fun k ω ↦ ω k, isIIDGaussianProcess_eval_infinitePi 1, ?_⟩
  intro k
  have hmap : P.map (fun ω : ℕ → ℝ ↦ ω k) = gaussianReal 0 1 :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) k
  rw [← variance_id_map (measurable_pi_apply k).aemeasurable, hmap, variance_id_gaussianReal,
    NNReal.coe_one]

/-- Explicit non-degenerate positive witness for `IsIIDGaussianVecProcess` in arbitrary dimension
`d : ℕ`, with identity covariance matrix $\mathbb{E}[v[0] v[0]^{\mathsf{T}}] = 1$. -/
theorem exists_nontrivial_isIIDGaussianVecProcess (d : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (v : ℕ → Ω → Fin d → ℝ),
      IsIIDGaussianVecProcess v P ∧
        Matrix.of (fun r s : Fin d ↦ ∫ ω, v 0 ω r * v 0 ω s ∂P) = 1 := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let P : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
  have hmp_coord : ∀ i : Fin d, μ.map (fun x : Fin d → ℝ ↦ x i) = gaussianReal 0 1 :=
    fun i ↦ (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) i).map_eq
  have hind_μ : iIndepFun (fun (i : Fin d) (x : Fin d → ℝ) ↦ x i) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hgauss_coord_μ : ∀ i : Fin d, HasGaussianLaw (fun x : Fin d → ℝ ↦ x i) μ := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      isGaussian_map := by rw [hmp_coord i]; infer_instance }
  have hgauss_id_μ : HasGaussianLaw (fun x : Fin d → ℝ ↦ x) μ :=
    hind_μ.hasGaussianLaw hgauss_coord_μ
  have hmap0 : P.map (fun ω : ℕ → Fin d → ℝ ↦ ω 0) = μ :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) 0
  have hgauss0 : HasGaussianLaw (fun ω : ℕ → Fin d → ℝ ↦ ω 0) P :=
    { aemeasurable := (measurable_pi_apply 0).aemeasurable
      isGaussian_map := by
        rw [hmap0]
        simpa [Measure.map_id] using hgauss_id_μ.isGaussian_map }
  have hmean_coord_μ : ∀ i : Fin d, (∫ x : Fin d → ℝ, x i ∂μ) = 0 := fun i ↦ by
    have heq := (integral_map (measurable_pi_apply i).aemeasurable
      measurable_id'.aestronglyMeasurable (μ := μ)).symm
    rw [heq, hmp_coord i, integral_id_gaussianReal]
  have hv : IsIIDGaussianVecProcess (fun k (ω : ℕ → Fin d → ℝ) ↦ ω k) P := by
    rw [isIIDGaussianVecProcess_iff_iIndepFun]
    refine ⟨TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ),
      fun k ↦ Measure.identDistrib_eval_infinitePi μ k 0, hgauss0, ?_⟩
    ext i
    have hproj := (ContinuousLinearMap.proj (R := ℝ) i).integral_comp_comm hgauss0.integrable
    have heval : (∫ ω : ℕ → Fin d → ℝ, ω 0 i ∂P) = ∫ x : Fin d → ℝ, x i ∂μ := by
      rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
        (measurable_pi_apply i).aestronglyMeasurable]
    change (∫ ω : ℕ → Fin d → ℝ, ω 0 i ∂P) = (∫ ω : ℕ → Fin d → ℝ, ω 0 ∂P) i at hproj
    rw [← hproj, heval, hmean_coord_μ i, Pi.zero_apply]
  refine ⟨ℕ → Fin d → ℝ, inferInstance, P, fun k ω ↦ ω k, hv, ?_⟩
  ext r s
  have heval_rs :
      (∫ ω : ℕ → Fin d → ℝ, ω 0 r * ω 0 s ∂P) = ∫ x : Fin d → ℝ, x r * x s ∂μ := by
    rw [← hmap0, integral_map (measurable_pi_apply 0).aemeasurable
      ((measurable_pi_apply r).mul (measurable_pi_apply s)).aestronglyMeasurable]
  rw [Matrix.of_apply, heval_rs]
  by_cases hrs : r = s
  · subst hrs
    simp only [Matrix.one_apply_eq, ← sq]
    have heval_sq := (integral_map (measurable_pi_apply r).aemeasurable
      (measurable_id'.pow_const 2).aestronglyMeasurable (μ := μ)).symm
    rw [heval_sq, hmp_coord r, integral_sq_gaussianReal_zero_one]
  · simp only [Matrix.one_apply_ne hrs]
    have hcov : cov[fun x : Fin d → ℝ ↦ x r, fun x : Fin d → ℝ ↦ x s; μ] = 0 :=
      (hind_μ.indepFun hrs).covariance_eq_zero
        (hgauss_coord_μ r).memLp_two (hgauss_coord_μ s).memLp_two
    rw [covariance_eq_sub (hgauss_coord_μ r).memLp_two (hgauss_coord_μ s).memLp_two] at hcov
    change (∫ x : Fin d → ℝ, x r * x s ∂μ) -
      (∫ x : Fin d → ℝ, x r ∂μ) * ∫ x : Fin d → ℝ, x s ∂μ = 0 at hcov
    rwa [hmean_coord_μ r, zero_mul, sub_zero] at hcov

/-- Negative sharpness witness: a constant process taking a nonzero value `c ≠ 0` on a probability
space is never an `IsIIDGaussianProcess`, even though it is jointly Gaussian and identically
distributed. -/
theorem not_isIIDGaussianProcess_const_of_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {c : ℝ} (hc : c ≠ 0) :
    ¬ IsIIDGaussianProcess (fun _ _ ↦ c) P := by
  intro hf
  have h0 := hf.integral_eq_zero 0
  simp [hc] at h0

/-- Negative sharpness witness: repeating a single standard Gaussian variable across all discrete
time steps is jointly Gaussian, identically distributed, and mean-zero, yet fails
`IsIIDGaussianProcess` due to nonvanishing cross-moments. -/
theorem not_isIIDGaussianProcess_const_time :
    ¬ IsIIDGaussianProcess (fun _ (x : ℝ) ↦ x) (gaussianReal 0 1) := by
  intro hf
  have h01 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 0 := hf.crossMoment_eq_zero zero_ne_one
  have h1 : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
    simpa only [sq] using integral_sq_gaussianReal_zero_one
  linarith

end Papers.arxiv_2302_05556

end
