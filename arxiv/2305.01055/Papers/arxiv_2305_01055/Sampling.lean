module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Greenstein, Nadav Hallak, "An Augmented
   Lagrangian Approach to Composite Problems with a Random Linear Operator", arXiv:2305.01055 (v2),
   https://arxiv.org/abs/2305.01055. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01055.Subgaussian
public import Papers.arxiv_2305_01055.BoundedHessian
public import Papers.arxiv_2305_01055.Algorithms
public import Mathlib.Probability.StrongLaw

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# Polynomial Sampling Schedules, Strong Law, and Concentration of Matrix Estimators

This module formalizes Section 4.2 (`L1116–1497`) and the Milestone 3 batch-sampling concentration
adaptations (`L2979–3058`) of `arXiv:2305.01055v2` under standard Lean axioms: entrywise $\ell_1$
matrix norm equivalence, polynomial sampling schedule asymptotics, unbiasedness and the almost-sure
Strong Law of Large Numbers for cumulative matrix sample means, Borel–Cantelli tail concentration
under bounded variance and sub-Gaussian entries for both cumulative and batch estimators, eventual
Gram minimum-eigenvalue sandwiching, and the unified Section 4 sampling-regime summary.

## Main declarations

- `Papers.«arxiv-2305.01055».matrixEntryL1Norm`,
  `Papers.«arxiv-2305.01055».opNorm_le_matrixEntryL1Norm`,
  `Papers.«arxiv-2305.01055».matrixEntryL1Norm_le_mul_opNorm`,
  `Papers.«arxiv-2305.01055».exists_lt_abs_entry_of_mul_lt_opNorm`:
  entrywise $\ell_1$ matrix norm $\|A\|_{1,1}$, two-sided equivalence with the induced $\ell_2$
  operator norm $\|A\|$, and pigeonhole entry extraction.
- `Papers.«arxiv-2305.01055».samplingSchedule_pos`,
  `Papers.«arxiv-2305.01055».monotone_samplingSchedule`,
  `Papers.«arxiv-2305.01055».strictMono_samplingSchedule`,
  `Papers.«arxiv-2305.01055».tendsto_samplingSchedule_atTop`,
  `Papers.«arxiv-2305.01055».eventually_batch_size_ge`,
  `Papers.«arxiv-2305.01055».exists_step_ratio_le`:
  asymptotic growth, monotonicity, batch-size lower bounds, and step-ratio $O(1/t)$ upper bounds
  for `samplingSchedule`.
- `Papers.«arxiv-2305.01055».expectedMatrix_sampleMeanMatrix`,
  `Papers.«arxiv-2305.01055».expectedMatrix_batchMeanMatrix`,
  `Papers.«arxiv-2305.01055».tendsto_sampleMeanMatrix_ae`:
  unbiasedness and almost-sure Strong Law of Large Numbers $\bar{M}^t \to \mathbb{E}[M]$.
- `Papers.«arxiv-2305.01055».variance_estimatorError_sampleMeanMatrix`,
  `Papers.«arxiv-2305.01055».boundedVar_estimatorError_infinitelyOften_eq_zero`,
  `Papers.«arxiv-2305.01055».boundedVar_batchError_infinitelyOften_eq_zero`:
  exact sample-mean variance identity and Borel–Cantelli concentration under bounded variance.
- `Papers.«arxiv-2305.01055».isSubgaussianRV_of_identDistrib`,
  `Papers.«arxiv-2305.01055».subgaussian_estimatorError_infinitelyOften_eq_zero`,
  `Papers.«arxiv-2305.01055».subgaussian_batchError_infinitelyOften_eq_zero`:
  sub-Gaussian law invariance, stretched-exponential summability, and Hoeffding–Borel–Cantelli
  concentration for cumulative and batch estimation errors.
- `Papers.«arxiv-2305.01055».gramMinEig_eventually_sandwich_ae`,
  `Papers.«arxiv-2305.01055».samplingRegime_summary`:
  almost-sure eventual $(1 \pm \epsilon)$-multiplicative Gram minimum-eigenvalue sandwich for all
  $\epsilon > 0$ and unified Section 4 regime summary.

## Source correspondence

Anchored to `main.tex` (`arXiv:2305.01055v2`):
- `\label{lem:1}` and `\eqref{eq:726}`–`\eqref{eq:1085}` (L1124–1222):
  `variance_estimatorError_sampleMeanMatrix`, `opNorm_le_matrixEntryL1Norm`,
  `matrixEntryL1Norm_le_mul_opNorm`, `boundedVar_estimatorError_infinitelyOften_eq_zero`.
- `\label{lem:2}` and `\eqref{eq:793}`–`\eqref{eq:794}` (L1224–1313):
  `subgaussian_estimatorError_infinitelyOften_eq_zero`.
- `\label{lem:3}` (L1319–1470): `gramMinEig_eventually_sandwich_ae`.
- `\label{definition:2}` and Remark (L1473–1479): `samplingSchedule` properties.
- Section 4 summary (L1481–1497): `samplingRegime_summary`.
- Milestone 3 schedule and batch-error bounds `\eqref{eq:1090}`, `\eqref{eq:1095}` (L2979–3058):
  `eventually_batch_size_ge`, `exists_step_ratio_le`,
  `boundedVar_batchError_infinitelyOften_eq_zero`,
  `subgaussian_batchError_infinitelyOften_eq_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2305_01055

/-! ### 1. Matrix Entrywise $\ell_1$ Norm and Operator Norm Equivalence -/

section MatrixEntryL1Norm

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, 0 ≤ f b := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hsum_nn : 0 ≤ ∑ b ∈ s, f b := Finset.sum_nonneg hfs
    have hih := ih hfs
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith

/-- Entrywise $\ell_1$ matrix norm $\|A\|_{1,1} = \sum_{i=1}^m \sum_{j=1}^n |A_{i,j}|$. -/
def matrixEntryL1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, |A i j|

theorem matrixEntryL1Norm_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryL1Norm A = ∑ i : Fin m, ∑ j : Fin n, |A i j| := by rfl

@[simp]
theorem matrixEntryL1Norm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ matrixEntryL1Norm A := by
  rw [matrixEntryL1Norm_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp]
theorem matrixEntryL1Norm_zero {m n : ℕ} :
    matrixEntryL1Norm (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
  simp [matrixEntryL1Norm_def]

/-- Upper bound $\|A\| \le \|A\|_{1,1}$ of the induced $\ell_2$ operator norm by the entrywise
$\ell_1$ norm. -/
theorem opNorm_le_matrixEntryL1Norm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ‖A‖ ≤ matrixEntryL1Norm A := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (matrixEntryL1Norm_nonneg A) fun v ↦ ?_
  have hcoord (i : Fin m) :
      |((Matrix.toEuclideanLin A v).ofLp i)| ≤ (∑ j : Fin n, |A i j|) * ‖v‖ := by
    have happly : (Matrix.toEuclideanLin A v).ofLp i = ∑ j : Fin n, A i j * v.ofLp j := by
      have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y.ofLp i)
        (Matrix.toLpLin_apply (p := 2) (q := 2) A v)
      exact h1.trans (by simp [Matrix.mulVec, dotProduct])
    rw [happly]
    calc |∑ j : Fin n, A i j * v.ofLp j|
        ≤ ∑ j : Fin n, |A i j * v.ofLp j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |A i j| * |v.ofLp j| := Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _
      _ ≤ ∑ j : Fin n, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
            (abs_nonneg _)
      _ = (∑ j : Fin n, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hsq : ‖Matrix.toEuclideanLin A v‖ ^ 2 ≤ (matrixEntryL1Norm A * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin m, ‖(Matrix.toEuclideanLin A v).ofLp i‖ ^ 2
        = ∑ i : Fin m, |((Matrix.toEuclideanLin A v).ofLp i)| ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
      _ ≤ ∑ i : Fin m, ((∑ j : Fin n, |A i j|) * ‖v‖) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
      _ = (∑ i : Fin m, (∑ j : Fin n, |A i j|) ^ 2) * ‖v‖ ^ 2 := by
          simp_rw [mul_pow]; exact (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i : Fin m, ∑ j : Fin n, |A i j|) ^ 2 * ‖v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (sq_nonneg _)
      _ = (matrixEntryL1Norm A * ‖v‖) ^ 2 := by rw [matrixEntryL1Norm_def, mul_pow]
  change ‖Matrix.toEuclideanLin A v‖ ≤ matrixEntryL1Norm A * ‖v‖
  have hrhs_nn : 0 ≤ matrixEntryL1Norm A * ‖v‖ :=
    mul_nonneg (matrixEntryL1Norm_nonneg A) (norm_nonneg v)
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hrhs_nn] using Real.sqrt_le_sqrt hsq

/-- Reverse norm equivalence bound $\|A\|_{1,1} \le m n \|A\|$. -/
theorem matrixEntryL1Norm_le_mul_opNorm {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryL1Norm A ≤ (m * n : ℝ) * ‖A‖ := by
  rw [matrixEntryL1Norm_def]
  calc ∑ i : Fin m, ∑ j : Fin n, |A i j|
      ≤ ∑ _i : Fin m, ∑ _j : Fin n, ‖A‖ := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum fun j _ ↦ by
          simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm A i j
    _ = (m * n : ℝ) * ‖A‖ := by simp [mul_assoc]

/-- Pigeonhole principle for `matrixEntryL1Norm`: if $\|A\|_{1,1} > m n \eta$, at least one entry
satisfies $|A_{i,j}| > \eta$. -/
theorem exists_lt_abs_entry_of_mul_lt_matrixEntryL1Norm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {η : ℝ} (h : (m * n : ℝ) * η < matrixEntryL1Norm A) :
    ∃ (i : Fin m) (j : Fin n), η < |A i j| := by
  by_contra! hle
  have hsum : matrixEntryL1Norm A ≤ (m * n : ℝ) * η := by
    rw [matrixEntryL1Norm_def]
    exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hle i j).trans_eq
      (by simp [mul_assoc])
  linarith

/-- Pigeonhole principle for the induced $\ell_2$ operator norm: if $\|A\| > m n \eta$, then at
least one entry satisfies $|A_{i,j}| > \eta$. -/
theorem exists_lt_abs_entry_of_mul_lt_opNorm {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {η : ℝ} (h : (m * n : ℝ) * η < ‖A‖) :
    ∃ (i : Fin m) (j : Fin n), η < |A i j| :=
  exists_lt_abs_entry_of_mul_lt_matrixEntryL1Norm (h.trans_le (opNorm_le_matrixEntryL1Norm A))

private lemma measureReal_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) (E : ι → Set Ω) :
    μ.real (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, μ.real (E i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le (E a) _).trans (add_le_add le_rfl ih)

private lemma measureReal_opNorm_gt_le_sum_entries {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m n : ℕ} (Δ : Ω → Matrix (Fin m) (Fin n) ℝ)
    {η C : ℝ} (hη : 0 ≤ η) (hC : (m * n : ℝ) ≤ C) :
    μ.real {ω | C * η < ‖Δ ω‖} ≤ ∑ i : Fin m, ∑ j : Fin n, μ.real {ω | η < |Δ ω i j|} := by
  have hsub : {ω | C * η < ‖Δ ω‖} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin m)), ⋃ j ∈ (Finset.univ : Finset (Fin n)),
        {ω | η < |Δ ω i j|} := fun ω hω ↦ by
    obtain ⟨i, j, hij⟩ := exists_lt_abs_entry_of_mul_lt_opNorm
      ((mul_le_mul_of_nonneg_right hC hη).trans_lt hω)
    exact Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion (Finset.mem_univ j) hij)
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans <|
    (measureReal_biUnion_finset_le μ Finset.univ _).trans
      (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le μ Finset.univ _)

end MatrixEntryL1Norm

/-! ### 2. Polynomial Sampling Schedule Asymptotics -/

section SamplingScheduleAsymptotics

private lemma rpow_add_one_sub_sandwich {x p : ℝ} (hx : 0 < x) (hp : 1 ≤ p) :
    p * x ^ (p - 1) ≤ (x + 1) ^ p - x ^ p ∧ (x + 1) ^ p - x ^ p ≤ p * (x + 1) ^ (p - 1) := by
  have hderiv (u : ℝ) (hu : u ∈ Set.Icc x (x + 1)) :
      HasDerivAt (fun z : ℝ ↦ z ^ p) (p * u ^ (p - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hx hu.1).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ ↦ z ^ p)
    (fun u : ℝ ↦ p * u ^ (p - 1)) (by linarith : x < x + 1)
    (fun u hu ↦ (hderiv u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ hderiv u ⟨hu.1.le, hu.2.le⟩)
  have hdiff : (x + 1) ^ p - x ^ p = p * c ^ (p - 1) := by
    rw [show (x + 1) - x = 1 by ring, div_one] at hslope; exact hslope.symm
  rw [hdiff]
  have hp0 : 0 ≤ p := by linarith
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp
  exact ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le hc.1.le hp1) hp0,
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.trans hc.1).le hc.2.le hp1) hp0⟩

private lemma samplingSchedule_eq_ceil {subGaussian : Bool} {ε a : ℝ} {t : ℕ} (ht0 : t ≠ 0) :
    samplingSchedule subGaussian ε a t =
      Nat.ceil (a * (t : ℝ) ^ (if subGaussian then 1 + ε else 2 + ε)) := by
  rw [samplingSchedule_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h ht0

/-- Positivity $\theta_t > 0$ of `samplingSchedule` for all $t > 0$ when $a > 0$. -/
theorem samplingSchedule_pos {subGaussian : Bool} {ε a : ℝ} {t : ℕ}
    (ha : 0 < a) (ht : 0 < t) : 0 < samplingSchedule subGaussian ε a t := by
  rw [samplingSchedule_eq_ceil ht.ne']
  exact Nat.ceil_pos.mpr (mul_pos ha (Real.rpow_pos_of_pos (Nat.cast_pos.mpr ht) _))

/-- Lower bound $a t^p \le \theta_t$ for $t \ge 1$. -/
theorem le_samplingSchedule_of_pos {subGaussian : Bool} {ε a : ℝ} {t : ℕ} (ht : 1 ≤ t) :
    a * (t : ℝ) ^ (if subGaussian then 1 + ε else 2 + ε) ≤
      (samplingSchedule subGaussian ε a t : ℝ) := by
  rw [samplingSchedule_eq_ceil (by omega)]; exact Nat.le_ceil _

/-- Upper bound $\theta_t < a t^p + 1$ for $t \ge 1$ and $a \ge 0$. -/
theorem samplingSchedule_lt_add_one {subGaussian : Bool} {ε a : ℝ} {t : ℕ}
    (ha : 0 ≤ a) (ht : 1 ≤ t) :
    (samplingSchedule subGaussian ε a t : ℝ) <
      a * (t : ℝ) ^ (if subGaussian then 1 + ε else 2 + ε) + 1 := by
  rw [samplingSchedule_eq_ceil (by omega)]
  exact Nat.ceil_lt_add_one (mul_nonneg ha (Real.rpow_nonneg (Nat.cast_nonneg t) _))

/-- Monotonicity of `samplingSchedule` for $\epsilon \ge 0$ and $a > 0$. -/
theorem monotone_samplingSchedule {subGaussian : Bool} {ε a : ℝ}
    (hε : 0 ≤ ε) (ha : 0 < a) : Monotone (samplingSchedule subGaussian ε a) := by
  intro s t hst
  rcases eq_or_ne s 0 with rfl | hs0
  · simp
  · rw [samplingSchedule_eq_ceil hs0, samplingSchedule_eq_ceil (by omega)]
    refine Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ ha.le)
    exact Real.rpow_le_rpow (Nat.cast_nonneg s) (Nat.cast_le.mpr hst)
      (by cases subGaussian <;> simp <;> linarith)

/-- Divergence $\theta_t \to \infty$ as $t \to \infty$ for $\epsilon > 0$ and $a > 0$. -/
theorem tendsto_samplingSchedule_atTop {subGaussian : Bool} {ε a : ℝ}
    (hε : 0 < ε) (ha : 0 < a) : Tendsto (samplingSchedule subGaussian ε a) atTop atTop := by
  let p : ℝ := if subGaussian then 1 + ε else 2 + ε
  have hp : 0 < p := by dsimp only [p]; cases subGaussian <;> simp <;> linarith
  have hreal : Tendsto (fun t : ℕ ↦ a * (t : ℝ) ^ p) atTop atTop :=
    Tendsto.const_mul_atTop ha ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  rw [Filter.tendsto_atTop]; intro N
  filter_upwards [hreal.eventually_ge_atTop (N : ℝ), Filter.eventually_ge_atTop 1] with t ht ht1
  exact Nat.cast_le.mp (ht.trans (le_samplingSchedule_of_pos ht1))

/-- Strict monotonicity $\theta_s < \theta_t$ ($s < t$) when $a \ge 1$ and $\epsilon > 0$
(including the default $a = 1$ in `\label{definition:2}`). -/
theorem strictMono_samplingSchedule {subGaussian : Bool} {ε a : ℝ}
    (hε : 0 < ε) (ha : 1 ≤ a) : StrictMono (samplingSchedule subGaussian ε a) := by
  refine strictMono_nat_of_lt_succ fun t ↦ ?_
  have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one ha
  rcases eq_or_ne t 0 with rfl | ht0
  · simpa using samplingSchedule_pos ha0 Nat.one_pos
  · have ht1 : 1 ≤ t := Nat.one_le_iff_ne_zero.mpr ht0
    let p : ℝ := if subGaussian then 1 + ε else 2 + ε
    have hp1 : 1 < p := by dsimp only [p]; cases subGaussian <;> simp <;> linarith
    have hpow : 1 ≤ (t : ℝ) ^ (p - 1) := (Real.one_rpow (p - 1)).symm.trans_le
      (Real.rpow_le_rpow zero_le_one (Nat.one_le_cast.mpr ht1) (sub_pos.mpr hp1).le)
    have hmvt := (rpow_add_one_sub_sandwich (Nat.cast_pos.mpr ht1) hp1.le).1
    have ha_mvt : a * (p * (t : ℝ) ^ (p - 1)) ≤ a * ((t : ℝ) + 1) ^ p - a * (t : ℝ) ^ p := by
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left hmvt ha0.le
    have hlt := samplingSchedule_lt_add_one (subGaussian := subGaussian) (ε := ε) ha0.le ht1
    have hge := le_samplingSchedule_of_pos (subGaussian := subGaussian) (ε := ε) (a := a)
      (Nat.le_add_left 1 t)
    change (samplingSchedule subGaussian ε a t : ℝ) < a * (t : ℝ) ^ p + 1 at hlt
    change a * ((t + 1 : ℕ) : ℝ) ^ p ≤ (samplingSchedule subGaussian ε a (t + 1) : ℝ) at hge
    rw [Nat.cast_add, Nat.cast_one] at hge
    have hpt : 1 < p * (t : ℝ) ^ (p - 1) := by nlinarith
    exact (Nat.cast_lt (α := ℝ)).mp (by nlinarith)

/-- Eventual positivity and polynomial growth $\theta_{t+1} - \theta_t \ge A_1 t^\kappa$ of the
round-$t{+}1$ batch size for every $a > 0$ and $\epsilon > 0$, where $\kappa = \epsilon$ in the
sub-Gaussian regime and $\kappa = 1 + \epsilon$ in the bounded-variance regime. -/
theorem eventually_batch_size_ge {subGaussian : Bool} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    let κ : ℝ := if subGaussian then ε else 1 + ε
    ∃ T₀ ≥ (1 : ℕ), ∃ A₁ > (0 : ℝ), ∀ t ≥ T₀,
      samplingSchedule subGaussian ε a t < samplingSchedule subGaussian ε a (t + 1) ∧
        A₁ * (t : ℝ) ^ κ ≤
          ((samplingSchedule subGaussian ε a (t + 1) -
            samplingSchedule subGaussian ε a t : ℕ) : ℝ) := by
  intro κ
  let p : ℝ := if subGaussian then 1 + ε else 2 + ε
  have hp_eq : p = 1 + κ := by dsimp only [p, κ]; cases subGaussian <;> simp; ring
  have hκ_pos : 0 < κ := by dsimp only [κ]; cases subGaussian <;> simp <;> linarith
  let A₁ : ℝ := a * (1 + κ) / 2; have hA₁ : 0 < A₁ := by positivity
  have htend : Tendsto (fun t : ℕ ↦ A₁ * (t : ℝ) ^ κ) atTop atTop :=
    Tendsto.const_mul_atTop hA₁ ((tendsto_rpow_atTop hκ_pos).comp tendsto_natCast_atTop_atTop)
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp (htend.eventually_ge_atTop 1)
  refine ⟨max T₁ 1, le_max_right T₁ 1, A₁, hA₁, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := (le_max_right T₁ 1).trans ht
  have htT₁ : 1 ≤ A₁ * (t : ℝ) ^ κ := hT₁ t ((le_max_left T₁ 1).trans ht)
  have hmvt := (rpow_add_one_sub_sandwich (Nat.cast_pos.mpr ht1) (by linarith : 1 ≤ p)).1
  rw [show p - 1 = κ by linarith, hp_eq] at hmvt
  have hhi := samplingSchedule_lt_add_one (subGaussian := subGaussian) (ε := ε) ha.le ht1
  have hlo := le_samplingSchedule_of_pos (subGaussian := subGaussian) (ε := ε) (a := a)
    (Nat.le_add_left 1 t)
  change (samplingSchedule subGaussian ε a t : ℝ) < a * (t : ℝ) ^ p + 1 at hhi
  change a * ((t + 1 : ℕ) : ℝ) ^ p ≤ (samplingSchedule subGaussian ε a (t + 1) : ℝ) at hlo
  rw [Nat.cast_add, Nat.cast_one] at hlo
  have ha_mvt : 2 * (A₁ * (t : ℝ) ^ κ) ≤ a * ((t : ℝ) + 1) ^ p - a * (t : ℝ) ^ p := by
    rw [← mul_sub, hp_eq,
      show 2 * (A₁ * (t : ℝ) ^ κ) = a * ((1 + κ) * (t : ℝ) ^ κ) by dsimp [A₁]; ring]
    exact mul_le_mul_of_nonneg_left hmvt ha.le
  have hlt_nat : samplingSchedule subGaussian ε a t < samplingSchedule subGaussian ε a (t + 1) :=
    (Nat.cast_lt (α := ℝ)).mp (by linarith)
  exact ⟨hlt_nat, by rw [Nat.cast_sub hlt_nat.le]; linarith⟩

/-- Global $O(1/t)$ upper bound `\eqref{eq:1090}` on the batch-weight ratio
$s_{t+1} = (\theta_{t+1} - \theta_t) / \theta_{t+1} \le A_2 / t$ for all $t \ge 1$. -/
theorem exists_step_ratio_le {subGaussian : Bool} {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ∃ A₂ > (0 : ℝ), ∀ t ≥ (1 : ℕ),
      (((samplingSchedule subGaussian ε a (t + 1) -
          samplingSchedule subGaussian ε a t : ℕ) : ℝ) /
        (samplingSchedule subGaussian ε a (t + 1) : ℝ)) ≤ A₂ / (t : ℝ) := by
  let κ : ℝ := if subGaussian then ε else 1 + ε
  let p : ℝ := if subGaussian then 1 + ε else 2 + ε
  have hp_eq : p = 1 + κ := by dsimp only [p, κ]; cases subGaussian <;> simp; ring
  have hκ_pos : 0 < κ := by dsimp only [κ]; cases subGaussian <;> simp <;> linarith
  let A₂ : ℝ := (a * (1 + κ) * (2 : ℝ) ^ κ + 1) / a
  refine ⟨A₂, by positivity, fun t ht1 ↦ ?_⟩
  have hmono := monotone_samplingSchedule (subGaussian := subGaussian) hε.le ha (Nat.le_succ t)
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  have ht1_cast : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht1
  have hmvt := (rpow_add_one_sub_sandwich ht_pos (by linarith : 1 ≤ p)).2
  rw [show p - 1 = κ by linarith, hp_eq] at hmvt
  have hrpow_two : ((t : ℝ) + 1) ^ κ ≤ (2 : ℝ) ^ κ * (t : ℝ) ^ κ :=
    (Real.rpow_le_rpow (by positivity) (by linarith) hκ_pos.le).trans_eq
      (Real.mul_rpow zero_le_two ht_pos.le)
  have hone_tk : 1 ≤ (t : ℝ) ^ κ :=
    (Real.one_rpow κ).symm.trans_le (Real.rpow_le_rpow zero_le_one ht1_cast hκ_pos.le)
  have hlo_t := le_samplingSchedule_of_pos (subGaussian := subGaussian) (ε := ε) (a := a) ht1
  have hhi_t1 := samplingSchedule_lt_add_one (subGaussian := subGaussian) (ε := ε) ha.le
    (Nat.le_add_left 1 t)
  have hlo_t1 := le_samplingSchedule_of_pos (subGaussian := subGaussian) (ε := ε) (a := a)
    (Nat.le_add_left 1 t)
  change a * (t : ℝ) ^ p ≤ (samplingSchedule subGaussian ε a t : ℝ) at hlo_t
  change (samplingSchedule subGaussian ε a (t + 1) : ℝ) < a * ((t + 1 : ℕ) : ℝ) ^ p + 1 at hhi_t1
  change a * ((t + 1 : ℕ) : ℝ) ^ p ≤ (samplingSchedule subGaussian ε a (t + 1) : ℝ) at hlo_t1
  rw [Nat.cast_add, Nat.cast_one] at hhi_t1 hlo_t1
  have hnum : ((samplingSchedule subGaussian ε a (t + 1) -
      samplingSchedule subGaussian ε a t : ℕ) : ℝ) ≤
      (a * (1 + κ) * (2 : ℝ) ^ κ + 1) * (t : ℝ) ^ κ := by
    rw [Nat.cast_sub hmono]
    have hstep : a * (((t : ℝ) + 1) ^ p - (t : ℝ) ^ p) ≤
        a * (1 + κ) * (2 : ℝ) ^ κ * (t : ℝ) ^ κ := by
      rw [hp_eq]
      exact (mul_le_mul_of_nonneg_left (hmvt.trans
        (mul_le_mul_of_nonneg_left hrpow_two (by positivity))) ha.le).trans_eq (by ring)
    linarith
  have hden : a * ((t : ℝ) * (t : ℝ) ^ κ) ≤
      (samplingSchedule subGaussian ε a (t + 1) : ℝ) := by
    calc a * ((t : ℝ) * (t : ℝ) ^ κ)
        = a * (t : ℝ) ^ p := by rw [hp_eq, Real.rpow_add ht_pos, Real.rpow_one]
      _ ≤ a * ((t : ℝ) + 1) ^ p :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht_pos.le (by linarith) (by linarith)) ha.le
      _ ≤ (samplingSchedule subGaussian ε a (t + 1) : ℝ) := hlo_t1
  have htk_ne : (t : ℝ) ^ κ ≠ 0 := (Real.rpow_pos_of_pos ht_pos κ).ne'
  exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans <|
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq
      (by dsimp only [A₂]; field_simp [ha.ne', ht_pos.ne', htk_ne])

/-- Convex-combination decomposition $\bar{M}^{t+1} = \frac{\theta_t}{\theta_{t+1}} \bar{M}^t +
\frac{\theta_{t+1} - \theta_t}{\theta_{t+1}} \hat{M}^{t+1}$ whenever $\theta_t < \theta_{t+1}$. -/
theorem sampleMeanMatrix_succ_eq_convex_comb {m n : ℕ} (M : ℕ → Matrix (Fin m) (Fin n) ℝ)
    {θ : ℕ → ℕ} {t : ℕ} (hlt : θ t < θ (t + 1)) :
    sampleMeanMatrix M θ (t + 1) =
      ((θ t : ℝ) / (θ (t + 1) : ℝ)) • sampleMeanMatrix M θ t +
        (((θ (t + 1) - θ t : ℕ) : ℝ) / (θ (t + 1) : ℝ)) • batchMeanMatrix M θ t := by
  have hpos_t1 : 0 < θ (t + 1) := Nat.zero_lt_of_lt hlt
  have hdiff_ne : ((θ (t + 1) - θ t : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hlt)
  have ht1_ne : (θ (t + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos_t1.ne'
  rw [sampleMeanMatrix_succ M hlt.le hpos_t1, batchMeanMatrix_def, smul_smul]
  congr 2; field_simp [hdiff_ne, ht1_ne]

end SamplingScheduleAsymptotics

/-! ### 3. Unbiasedness and Strong Law of Large Numbers for `sampleMeanMatrix` -/

section UnbiasednessAndSLLN

private lemma measurable_matrix_entry {m n : ℕ} (i : Fin m) (j : Fin n) :
    Measurable (fun A : Matrix (Fin m) (Fin n) ℝ ↦ A i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

private lemma identDistrib_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {M₁ M₂ : Ω → Matrix (Fin m) (Fin n) ℝ} (h : IdentDistrib M₁ M₂ μ μ) (i : Fin m) (j : Fin n) :
    IdentDistrib (fun ω ↦ M₁ ω i j) (fun ω ↦ M₂ ω i j) μ μ :=
  h.comp (measurable_matrix_entry i j)

private lemma indepFun_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {M₁ M₂ : Ω → Matrix (Fin m) (Fin n) ℝ} (h : IndepFun M₁ M₂ μ) (i : Fin m) (j : Fin n) :
    IndepFun (fun ω ↦ M₁ ω i j) (fun ω ↦ M₂ ω i j) μ :=
  h.comp (measurable_matrix_entry i j) (measurable_matrix_entry i j)

private lemma pairwise_indepFun_of_iIndepFun {Ω ι α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {f : ι → Ω → α}
    (h : ProbabilityTheory.iIndepFun f μ) : Pairwise (fun k l ↦ IndepFun (f k) (f l) μ) :=
  fun _ _ hne ↦ h.indepFun hne

private lemma integrable_sum_finset_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 : ∀ b ∈ s, Integrable (f b) μ := fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 (integrable_sum_finset_local s h2), ih h2]

private lemma expectedMatrix_finset_mean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {s : Finset ℕ} (hs : 0 < s.card) (hident : ∀ k ∈ s, IdentDistrib (MSeq k) M₀ μ μ)
    (hint : ∀ (i : Fin m) (j : Fin n), Integrable (fun ω ↦ M₀ ω i j) μ) :
    expectedMatrix μ (fun ω ↦ ((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) = expectedMatrix μ M₀ := by
  ext i j
  simp only [expectedMatrix_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hf_int : ∀ k ∈ s, Integrable (fun ω ↦ MSeq k ω i j) μ :=
    fun k hk ↦ (identDistrib_entry (hident k hk) i j).symm.integrable_snd (hint i j)
  rw [integral_const_mul, integral_sum_finset_local s hf_int,
    Finset.sum_congr rfl fun k hk ↦ (identDistrib_entry (hident k hk) i j).integral_eq,
    Finset.sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hs.ne')]

/-- Unbiasedness $\mathbb{E}[\bar{M}^t] = \mathbb{E}[M]$ of `sampleMeanMatrix` whenever
$\theta_t > 0$ and the sampled matrices in `Finset.Icc 1 (θ t)` share the distribution of $M_0$. -/
theorem expectedMatrix_sampleMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ} {t : ℕ} (hpos : 0 < θ t)
    (hident : ∀ k ∈ Finset.Icc 1 (θ t), IdentDistrib (MSeq k) M₀ μ μ)
    (hint : ∀ (i : Fin m) (j : Fin n), Integrable (fun ω ↦ M₀ ω i j) μ) :
    expectedMatrix μ (fun ω ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) = expectedMatrix μ M₀ := by
  have hcard : (Finset.Icc 1 (θ t)).card = θ t := by simp
  simpa [sampleMeanMatrix_def, hcard] using
    expectedMatrix_finset_mean (s := Finset.Icc 1 (θ t)) (by simpa [hcard] using hpos) hident hint

/-- Unbiasedness $\mathbb{E}[\hat{M}^{t+1}] = \mathbb{E}[M]$ of `batchMeanMatrix` whenever
$\theta_t < \theta_{t+1}$. -/
theorem expectedMatrix_batchMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ} {t : ℕ} (hlt : θ t < θ (t + 1))
    (hident : ∀ k ∈ Finset.Icc (θ t + 1) (θ (t + 1)), IdentDistrib (MSeq k) M₀ μ μ)
    (hint : ∀ (i : Fin m) (j : Fin n), Integrable (fun ω ↦ M₀ ω i j) μ) :
    expectedMatrix μ (fun ω ↦ batchMeanMatrix (fun k ↦ MSeq k ω) θ t) = expectedMatrix μ M₀ := by
  have hcard : (Finset.Icc (θ t + 1) (θ (t + 1))).card = θ (t + 1) - θ t := by
    rw [Nat.card_Icc]; omega
  simpa [batchMeanMatrix_def, hcard] using
    expectedMatrix_finset_mean (s := Finset.Icc (θ t + 1) (θ (t + 1)))
      (by simpa [hcard] using Nat.sub_pos_of_lt hlt) hident hint

private lemma sum_Icc_one_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (N : ℕ) :
    (∑ k ∈ Finset.Icc 1 N, f k) = ∑ k ∈ Finset.range N, f (k + 1) := by
  have hmap : Finset.Icc 1 N = (Finset.range N).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - 1, by omega, by omega⟩, fun ⟨a, ha, hka⟩ ↦ ⟨by omega, by omega⟩⟩
  rw [hmap, Finset.sum_map]; rfl

private lemma tendsto_sum_finset_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds 0)) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Almost-sure Strong Law of Large Numbers $\bar{M}^t \to \mathbb{E}[M]$ in the matrix operator
norm topology along any schedule $\theta_t \to \infty$, assuming pairwise independent identically
distributed samples with integrable entries. -/
theorem tendsto_sampleMeanMatrix_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ}
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hint : ∀ (i : Fin m) (j : Fin n), Integrable (fun ω ↦ M₀ ω i j) μ)
    (hθ : Tendsto θ atTop atTop) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) atTop
        (nhds (expectedMatrix μ M₀)) := by
  have hentry (i : Fin m) (j : Fin n) : ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t i j) atTop
        (nhds (expectedMatrix μ M₀ i j)) := by
    let X : ℕ → Ω → ℝ := fun k ω ↦ MSeq (k + 1) ω i j
    have hid0 : IdentDistrib (X 0) (fun ω ↦ M₀ ω i j) μ μ := identDistrib_entry (hident 0) i j
    have hintX0 : Integrable (X 0) μ := hid0.symm.integrable_snd (hint i j)
    have hindepX : Pairwise (Function.onFun (· ⟂ᵢ[μ] ·) X) :=
      fun _ _ hkl ↦ indepFun_entry (hindep (Nat.succ_ne_succ_iff.mpr hkl)) i j
    have hidentX : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ :=
      fun k ↦ (identDistrib_entry (hident k) i j).trans hid0.symm
    filter_upwards [ProbabilityTheory.strong_law_ae_real X hintX0 hindepX hidentX] with ω hω
    rw [show ∫ ω', X 0 ω' ∂μ = expectedMatrix μ M₀ i j by
      rw [expectedMatrix_apply, hid0.integral_eq]] at hω
    exact (hω.comp hθ).congr fun t ↦ by
      simp only [Function.comp_apply, sampleMeanMatrix_def, Matrix.smul_apply, Matrix.sum_apply,
        smul_eq_mul, sum_Icc_one_eq_sum_range_succ, X, div_eq_inv_mul]
  filter_upwards [Filter.eventually_all.mpr fun i ↦
    Filter.eventually_all.mpr fun j ↦ hentry i j] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hl1 : Tendsto
      (fun t ↦ matrixEntryL1Norm (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t - expectedMatrix μ M₀))
      atTop (nhds 0) := by
    simp_rw [matrixEntryL1Norm_def]
    refine tendsto_sum_finset_zero Finset.univ fun i _ ↦
      tendsto_sum_finset_zero Finset.univ fun j _ ↦ ?_
    have hsub := (hω i j).sub_const (expectedMatrix μ M₀ i j)
    rw [sub_self] at hsub; simpa [Matrix.sub_apply] using hsub.abs
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun _ ↦ opNorm_le_matrixEntryL1Norm _) hl1

/-- Mutual-independence specialization of `tendsto_sampleMeanMatrix_ae`. -/
theorem tendsto_sampleMeanMatrix_ae_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ}
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hint : ∀ (i : Fin m) (j : Fin n), Integrable (fun ω ↦ M₀ ω i j) μ)
    (hθ : Tendsto θ atTop atTop) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) atTop
        (nhds (expectedMatrix μ M₀)) :=
  tendsto_sampleMeanMatrix_ae (pairwise_indepFun_of_iIndepFun hindep) hident hint hθ

end UnbiasednessAndSLLN

/-! ### 4. Bounded-Variance Concentration (Lemma 4.1 & Batch-Error Companion) -/

section BoundedVarianceConcentration

private lemma borel_cantelli_matrix_opNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (Δ : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ)
    (r : ℕ → ℝ) (T₀ : ℕ) {C : ℝ} (hC : (n ^ 2 : ℝ) ≤ C) {B : ℕ → ℝ} (hB : Summable B)
    (hr : ∀ m : ℕ, 0 < r (m + T₀))
    (htail : ∀ m : ℕ,
      (∑ i : Fin n, ∑ j : Fin n, μ.real {ω | (r (m + T₀))⁻¹ < |Δ (m + T₀) ω i j|}) ≤ B m) :
    let A : ℕ → Set Ω := fun t ↦ {ω | C / r t < ‖Δ t ω‖}
    μ (infinitelyOften A) = 0 ∧
      μ.real (infinitelyOften A) = 0 ∧
      (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K, ‖Δ t ω‖ ≤ C / r t) := by
  intro A
  have hC' : (n * n : ℝ) ≤ C := by simpa [sq] using hC
  have hsum_shift : Summable (fun m : ℕ ↦ μ.real (A (m + T₀))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun m ↦ ?_) hB
    have hA_eq : A (m + T₀) = {ω | C * (r (m + T₀))⁻¹ < ‖Δ (m + T₀) ω‖} := by
      ext ω; simp [A, div_eq_mul_inv]
    rw [hA_eq]
    exact (measureReal_opNorm_gt_le_sum_entries μ (Δ (m + T₀))
      (inv_nonneg.mpr (hr m).le) hC').trans (htail m)
  obtain ⟨hm, hr0, hae⟩ := borel_cantelli_infinitelyOften ((summable_nat_add_iff T₀).mp hsum_shift)
  refine ⟨hm, hr0, ?_⟩
  filter_upwards [hae] with ω hω
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hω
  exact ⟨K, fun t ht ↦ not_lt.mp (hK t ht.le)⟩

private lemma memLp_sum_finset_local {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma variance_finset_mean_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {s : Finset ℕ} (hs : 0 < s.card)
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k ∈ s, IdentDistrib (MSeq k) M₀ μ μ)
    {i : Fin m} {j : Fin n} (hmem : MemLp (fun ω ↦ M₀ ω i j) 2 μ) :
    variance (fun ω ↦ estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j) μ =
      (s.card : ℝ)⁻¹ * variance (fun ω ↦ M₀ ω i j) μ := by
  have hk_lp : ∀ k ∈ s, MemLp (fun ω ↦ MSeq k ω i j) 2 μ :=
    fun k hk ↦ (identDistrib_entry (hident k hk) i j).symm.memLp_snd hmem
  have hmean_lp : MemLp (fun ω ↦ (s.card : ℝ)⁻¹ * ∑ k ∈ s, MSeq k ω i j) 2 μ :=
    (memLp_sum_finset_local s hk_lp).const_mul (s.card : ℝ)⁻¹
  have herr_eq : (fun ω ↦ estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j) =
      fun ω ↦ (s.card : ℝ)⁻¹ * (∑ k ∈ s, MSeq k ω i j) - expectedMatrix μ M₀ i j := by
    ext ω; simp [estimatorError_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  rw [herr_eq, ProbabilityTheory.variance_sub_const hmean_lp.aestronglyMeasurable,
    ProbabilityTheory.variance_const_mul, ProbabilityTheory.variance_fun_sum' hk_lp]
  have hcov : (∑ k ∈ s, ∑ l ∈ s,
      cov[fun ω ↦ MSeq k ω i j, fun ω ↦ MSeq l ω i j; μ]) =
      (s.card : ℝ) * variance (fun ω ↦ M₀ ω i j) μ := by
    have hinner (k : ℕ) (hk : k ∈ s) :
        (∑ l ∈ s, cov[fun ω ↦ MSeq k ω i j, fun ω ↦ MSeq l ω i j; μ]) =
          variance (fun ω ↦ M₀ ω i j) μ := by
      rw [Finset.sum_eq_single k]
      · rw [ProbabilityTheory.covariance_self (hk_lp k hk).aestronglyMeasurable.aemeasurable,
          (identDistrib_entry (hident k hk) i j).variance_eq]
      · exact fun l hl hlk ↦ (indepFun_entry (hindep hlk.symm) i j).covariance_eq_zero
          (hk_lp k hk) (hk_lp l hl)
      · exact fun hk_not ↦ absurd hk hk_not
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hcov]; field_simp [Nat.cast_ne_zero.mpr hs.ne']

private lemma chebyshev_finset_mean_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {s : Finset ℕ} (hs : 0 < s.card)
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k ∈ s, IdentDistrib (MSeq k) M₀ μ μ)
    (hlp : ∀ (i : Fin m) (j : Fin n), MemLp (fun ω ↦ M₀ ω i j) 2 μ)
    (i : Fin m) (j : Fin n) {η : ℝ} (hη : 0 < η) :
    μ.real {ω | η < |estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j|} ≤
      variance (fun ω ↦ M₀ ω i j) μ / ((s.card : ℝ) * η ^ 2) := by
  let Z : Ω → ℝ := fun ω ↦ estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j
  have hk_lp : ∀ k ∈ s, MemLp (fun ω ↦ MSeq k ω i j) 2 μ :=
    fun k hk ↦ (identDistrib_entry (hident k hk) i j).symm.memLp_snd (hlp i j)
  have hZ_lp : MemLp Z 2 μ := by
    have heq : Z = fun ω ↦ (s.card : ℝ)⁻¹ * (∑ k ∈ s, MSeq k ω i j) - expectedMatrix μ M₀ i j := by
      ext ω; simp [Z, estimatorError_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    rw [heq]; exact ((memLp_sum_finset_local s hk_lp).const_mul _).sub (memLp_const _)
  have hZ_mean : ∫ ω, Z ω ∂μ = 0 := by
    have hunb := congr_fun (congr_fun
      (expectedMatrix_finset_mean hs hident fun i' j' ↦ (hlp i' j').integrable one_le_two) i) j
    simp only [expectedMatrix_apply] at hunb
    have h1 : Integrable (fun ω ↦ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) i j) μ := by
      have heq : (fun ω ↦ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) i j) =
          fun ω ↦ (s.card : ℝ)⁻¹ * ∑ k ∈ s, MSeq k ω i j := by
        ext ω; simp [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      rw [heq]; exact ((memLp_sum_finset_local s hk_lp).const_mul _).integrable one_le_two
    dsimp only [Z]; simp_rw [estimatorError_apply]
    rw [integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul, hunb,
      expectedMatrix_apply, sub_self]
  have hsub : {ω | η < |Z ω|} ⊆ {ω | η ≤ |Z ω - ∫ ω', Z ω' ∂μ|} :=
    fun _ (hω : η < |Z _|) ↦ by simpa [hZ_mean] using hω.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((measure_mono hsub).trans (ProbabilityTheory.meas_ge_le_variance_div_sq hZ_lp hη))
  rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg Z μ) (sq_nonneg η)),
    ← measureReal_def] at hreal
  exact hreal.trans_eq (by
    dsimp only [Z]; rw [variance_finset_mean_entry hs hindep hident (hlp i j),
      inv_mul_eq_div, div_div])

private lemma icc_one_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {MSeq : ℕ → Ω → α} {M₀ : Ω → α}
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ) (N : ℕ) :
    ∀ k ∈ Finset.Icc 1 N, IdentDistrib (MSeq k) M₀ μ μ := fun k hk ↦ by
  simpa [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1] using hident (k - 1)

private lemma batch_card_and_identDistrib {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {MSeq : ℕ → Ω → α} {M₀ : Ω → α}
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ) {a b : ℕ} (hab : a < b) :
    (Finset.Icc (a + 1) b).card = b - a ∧ 0 < (Finset.Icc (a + 1) b).card ∧
      ∀ k ∈ Finset.Icc (a + 1) b, IdentDistrib (MSeq k) M₀ μ μ := by
  have hcard : (Finset.Icc (a + 1) b).card = b - a := by rw [Nat.card_Icc]; omega
  refine ⟨hcard, by rw [hcard]; exact Nat.sub_pos_of_lt hab, fun k hk ↦ ?_⟩
  have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
  simpa [Nat.sub_add_cancel hk1] using hident (k - 1)

private lemma rpow_mul_inv_sq_ge {x c q α β γ : ℝ} (hx : 0 < x)
    (hq : c * x ^ α ≤ q) (hexp : α = γ + 2 * β) :
    c * x ^ γ ≤ q * ((x ^ β)⁻¹) ^ 2 := by
  have hη2 : ((x ^ β)⁻¹) ^ 2 = (x ^ (2 * β))⁻¹ := by
    rw [inv_pow, ← Real.rpow_natCast (x ^ β) 2, ← Real.rpow_mul hx.le]
    congr 2; push_cast; ring
  have hpow : x ^ α = x ^ γ * x ^ (2 * β) := by rw [hexp, Real.rpow_add hx]
  have hp_ne : x ^ (2 * β) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  rw [hη2, show c * x ^ γ = (c * x ^ α) * (x ^ (2 * β))⁻¹ by rw [hpow]; field_simp [hp_ne]]
  exact mul_le_mul_of_nonneg_right hq (inv_nonneg.mpr (Real.rpow_nonneg hx.le _))

/-- Exact entrywise variance identity `\eqref{eq:730}` for the cumulative sample-mean error
$\delta_t = \bar{M}^t - \mathbb{E}[M]$: $\mathrm{Var}[[\delta_t]_{i,j}] =
\frac{1}{\theta_t}\mathrm{Var}[M_{i,j}]$ whenever $\theta_t > 0$. -/
theorem variance_estimatorError_sampleMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ} {t : ℕ} (hpos : 0 < θ t)
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    {i : Fin m} {j : Fin n} (hmem : MemLp (fun ω ↦ M₀ ω i j) 2 μ) :
    variance (fun ω ↦ estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j) μ =
      (θ t : ℝ)⁻¹ * variance (fun ω ↦ M₀ ω i j) μ := by
  have hcard : (Finset.Icc 1 (θ t)).card = θ t := by simp
  simpa [sampleMeanMatrix_def, hcard] using
    variance_finset_mean_entry (s := Finset.Icc 1 (θ t)) (by simpa [hcard] using hpos)
      hindep (icc_one_identDistrib hident (θ t)) hmem

/-- Exact entrywise variance identity for the batch estimator error $\hat{\delta}_{t+1} =
\hat{M}^{t+1} - \mathbb{E}[M]$ (`main.tex` L3034):
$\mathrm{Var}[[\hat{\delta}_{t+1}]_{i,j}] = \frac{1}{\theta_{t+1} - \theta_t}\mathrm{Var}[M_{i,j}]$
whenever $\theta_t < \theta_{t+1}$. -/
theorem variance_estimatorError_batchMeanMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin m) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin m) (Fin n) ℝ}
    {θ : ℕ → ℕ} {t : ℕ} (hlt : θ t < θ (t + 1))
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    {i : Fin m} {j : Fin n} (hmem : MemLp (fun ω ↦ M₀ ω i j) 2 μ) :
    variance (fun ω ↦ estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j) μ =
      ((θ (t + 1) - θ t : ℕ) : ℝ)⁻¹ * variance (fun ω ↦ M₀ ω i j) μ := by
  obtain ⟨hcard, hpos_s, hid_s⟩ := batch_card_and_identDistrib hident hlt
  simpa [batchMeanMatrix_def, hcard] using variance_finset_mean_entry hpos_s hindep hid_s hmem

/-- Lemma 4.1 (`\label{lem:1}`): under pairwise independent identically distributed samples with
finite entrywise second moments and polynomial schedule $\theta_t = \lceil a t^{2+\epsilon}\rceil$,
the event $\{\|\delta_t\| > C / t^{0.5 + 0.25\epsilon}\}$ occurs infinitely often with probability
$0$ for every $C \ge n^2$ (including $C = n^2$). -/
theorem boundedVar_estimatorError_infinitelyOften_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {ε a C : ℝ}
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hlp : ∀ (i j : Fin n), MemLp (fun ω ↦ M₀ ω i j) 2 μ)
    (hε : 0 < ε) (ha : 0 < a) (hC : (n ^ 2 : ℝ) ≤ C) :
    let θ := samplingSchedule false ε a
    let A : ℕ → Set Ω := fun t ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) <
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖}
    μ (infinitelyOften A) = 0 ∧ μ.real (infinitelyOften A) = 0 ∧ (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K,
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ≤
        C / ((t : ℝ) ^ (0.5 + 0.25 * ε))) := by
  intro θ A
  let V : ℝ := ∑ i : Fin n, ∑ j : Fin n, variance (fun ω ↦ M₀ ω i j) μ
  refine borel_cantelli_matrix_opNorm
    (fun t ω ↦ estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀)
    (fun t ↦ (t : ℝ) ^ (0.5 + 0.25 * ε)) 1 hC
    ((summable_one_div_rpow_one_add_half_mul hε).2.mul_left (V / a))
    (fun m ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.le_add_left 1 m)) _) fun m ↦ ?_
  set t : ℕ := m + 1; have ht1 : 1 ≤ t := Nat.le_add_left 1 m
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  let η : ℝ := ((t : ℝ) ^ (0.5 + 0.25 * ε))⁻¹; have hη_pos : 0 < η := by positivity
  have hcard : (Finset.Icc 1 (θ t)).card = θ t := by simp
  have hθ_ge : a * (t : ℝ) ^ (2 + ε) ≤ (θ t : ℝ) := by
    simpa [θ] using le_samplingSchedule_of_pos (subGaussian := false) (ε := ε) (a := a) ht1
  have hdenom : a * (t : ℝ) ^ (1 + 0.5 * ε) ≤ (θ t : ℝ) * η ^ 2 :=
    rpow_mul_inv_sq_ge ht_pos hθ_ge (by ring)
  calc (∑ i : Fin n, ∑ j : Fin n,
          μ.real {ω | η < |estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|})
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          variance (fun ω ↦ M₀ ω i j) μ / (a * (t : ℝ) ^ (1 + 0.5 * ε)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hcheb : μ.real {ω | η < |estimatorError μ
            (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|} ≤
            variance (fun ω ↦ M₀ ω i j) μ / ((θ t : ℝ) * η ^ 2) := by
          simpa [sampleMeanMatrix_def, hcard] using
            chebyshev_finset_mean_entry (s := Finset.Icc 1 (θ t))
              (by simpa [hcard] using samplingSchedule_pos ha ht1) hindep
              (icc_one_identDistrib hident (θ t)) hlp i j hη_pos
        exact hcheb.trans (div_le_div_of_nonneg_left (ProbabilityTheory.variance_nonneg _ _)
          (by positivity) hdenom)
    _ = (V / a) * (1 / ((t : ℝ) ^ (1 + 0.5 * ε))) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; dsimp only [V]; rw [mul_inv]; ring

/-- Mutual-independence corollary of `boundedVar_estimatorError_infinitelyOften_eq_zero`. -/
theorem boundedVar_estimatorError_infinitelyOften_eq_zero_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {ε a C : ℝ}
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hlp : ∀ (i j : Fin n), MemLp (fun ω ↦ M₀ ω i j) 2 μ)
    (hε : 0 < ε) (ha : 0 < a) (hC : (n ^ 2 : ℝ) ≤ C) :
    let θ := samplingSchedule false ε a
    let A : ℕ → Set Ω := fun t ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) <
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖}
    μ (infinitelyOften A) = 0 ∧ μ.real (infinitelyOften A) = 0 ∧ (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K,
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ≤
        C / ((t : ℝ) ^ (0.5 + 0.25 * ε))) :=
  boundedVar_estimatorError_infinitelyOften_eq_zero
    (pairwise_indepFun_of_iIndepFun hindep) hident hlp hε ha hC

/-- Bounded-variance batch-error companion (`main.tex` L3021–3044): under
$\theta_t = \lceil a t^{2+\epsilon}\rceil$, the batch estimation error
$\hat{\delta}_{t+1} = \hat{M}^{t+1} - \mathbb{E}[M]$ satisfies
$\mathbb{P}(\|\hat{\delta}_{t+1}\| > C / t^{0.25\epsilon}\text{ i.o.}) = 0$ for every $C \ge n^2$.
-/
theorem boundedVar_batchError_infinitelyOften_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {ε a C : ℝ}
    (hindep : Pairwise (fun k l ↦ IndepFun (MSeq k) (MSeq l) μ))
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hlp : ∀ (i j : Fin n), MemLp (fun ω ↦ M₀ ω i j) 2 μ)
    (hε : 0 < ε) (ha : 0 < a) (hC : (n ^ 2 : ℝ) ≤ C) :
    let θ := samplingSchedule false ε a
    let A : ℕ → Set Ω := fun t ↦
      {ω | C / ((t : ℝ) ^ (0.25 * ε)) <
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖}
    μ (infinitelyOften A) = 0 ∧
      μ.real (infinitelyOften A) = 0 ∧
      (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K,
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ≤
          C / ((t : ℝ) ^ (0.25 * ε))) := by
  intro θ A
  obtain ⟨T₀, hT₀_one, A₁, hA₁, hbatch⟩ := eventually_batch_size_ge (subGaussian := false) hε ha
  let V : ℝ := ∑ i : Fin n, ∑ j : Fin n, variance (fun ω ↦ M₀ ω i j) μ
  have hB : Summable (fun m : ℕ ↦ (V / A₁) * (1 / (((m + T₀ : ℕ) : ℝ) ^ (1 + 0.5 * ε)))) :=
    ((summable_nat_add_iff T₀).mpr (summable_one_div_rpow_one_add_half_mul hε).1).mul_left (V / A₁)
  refine borel_cantelli_matrix_opNorm
    (fun t ω ↦ estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀)
    (fun t ↦ (t : ℝ) ^ (0.25 * ε)) T₀ hC hB
    (fun m ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hT₀_one.trans (Nat.le_add_left T₀ m))) _)
    fun m ↦ ?_
  set t : ℕ := m + T₀; have htT₀ : T₀ ≤ t := Nat.le_add_left T₀ m
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (hT₀_one.trans htT₀)
  obtain ⟨hlt, hdiff_ge⟩ := hbatch t htT₀
  change θ t < θ (t + 1) at hlt
  change A₁ * (t : ℝ) ^ (1 + ε) ≤ ((θ (t + 1) - θ t : ℕ) : ℝ) at hdiff_ge
  let η : ℝ := ((t : ℝ) ^ (0.25 * ε))⁻¹; have hη_pos : 0 < η := by positivity
  obtain ⟨hcard, hpos_s, hid_s⟩ := batch_card_and_identDistrib hident hlt
  have hdenom : A₁ * (t : ℝ) ^ (1 + 0.5 * ε) ≤ ((θ (t + 1) - θ t : ℕ) : ℝ) * η ^ 2 :=
    rpow_mul_inv_sq_ge ht_pos hdiff_ge (by ring)
  calc (∑ i : Fin n, ∑ j : Fin n,
          μ.real {ω | η < |estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|})
      ≤ ∑ i : Fin n, ∑ j : Fin n,
          variance (fun ω ↦ M₀ ω i j) μ / (A₁ * (t : ℝ) ^ (1 + 0.5 * ε)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hcheb : μ.real {ω | η < |estimatorError μ
            (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|} ≤
            variance (fun ω ↦ M₀ ω i j) μ / (((θ (t + 1) - θ t : ℕ) : ℝ) * η ^ 2) := by
          simpa [batchMeanMatrix_def, hcard] using
            chebyshev_finset_mean_entry hpos_s hindep hid_s hlp i j hη_pos
        exact hcheb.trans (div_le_div_of_nonneg_left (ProbabilityTheory.variance_nonneg _ _)
          (by positivity) hdenom)
    _ = (V / A₁) * (1 / ((t : ℝ) ^ (1 + 0.5 * ε))) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; dsimp only [V]; rw [mul_inv]; ring

end BoundedVarianceConcentration

/-! ### 5. Sub-Gaussian Concentration (Lemma 4.2 & Batch-Error Companion) -/

section SubgaussianConcentration

/-- `IsSubgaussianRV` is invariant under `IdentDistrib`. -/
theorem isSubgaussianRV_of_identDistrib {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hXY : IdentDistrib X Y μ ν) (hX : IsSubgaussianRV μ X) : IsSubgaussianRV ν Y := by
  rw [isSubgaussianRV_iff] at hX ⊢
  obtain ⟨hXm, K, hK, hint, hle⟩ := hX
  have hcomp : IdentDistrib (fun ω ↦ Real.exp (X ω ^ 2 / K))
      (fun ω' ↦ Real.exp (Y ω' ^ 2 / K)) μ ν :=
    hXY.comp (u := fun u : ℝ ↦ Real.exp (u ^ 2 / K)) (by fun_prop)
  exact ⟨hXY.aestronglyMeasurable_snd hXm, K, hK, hcomp.integrable_snd hint,
    hcomp.integral_eq ▸ hle⟩

/-- Equal distribution preserves the $\psi_2$-Orlicz norm `subgaussianPsi2Norm`. -/
theorem subgaussianPsi2Norm_eq_of_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ}
    (hXY : IdentDistrib X Y μ μ) (hX : IsSubgaussianRV μ X) :
    subgaussianPsi2Norm μ X = subgaussianPsi2Norm μ Y := by
  rw [subgaussianPsi2Norm_eq_sInf hX,
    subgaussianPsi2Norm_eq_sInf (isSubgaussianRV_of_identDistrib hXY hX)]
  congr 1; ext t; refine and_congr_right fun _ ↦ ?_
  have hcomp : IdentDistrib (fun ω ↦ Real.exp (X ω ^ 2 / t ^ 2))
      (fun ω ↦ Real.exp (Y ω ^ 2 / t ^ 2)) μ μ :=
    hXY.comp (u := fun u : ℝ ↦ Real.exp (u ^ 2 / t ^ 2)) (by fun_prop)
  rw [hcomp.integrable_iff, hcomp.integral_eq]

/-- Summability of stretched-exponential series $\sum_{t=0}^\infty \exp(-c t^\alpha) < \infty$
for every $c > 0$ and $\alpha > 0$. -/
theorem summable_exp_neg_mul_rpow {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    Summable (fun t : ℕ ↦ Real.exp (-c * (t : ℝ) ^ α)) := by
  let k : ℕ := Nat.ceil (2 / α)
  have h2_le : 2 ≤ α * (k : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / α)) hα.le
    rwa [mul_div_cancel₀ 2 hα.ne'] at hmul
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable (fun m : ℕ ↦ 1 / (((m + 1 : ℕ) : ℝ) ^ (2 : ℝ))) :=
    (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun m ↦ ?_)
    (hp2.mul_left ((k.factorial : ℝ) / c ^ k))
  set t : ℕ := m + 1; have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr (Nat.le_add_left 1 m)
  have ht_pos : 0 < (t : ℝ) := by positivity
  let x : ℝ := c * (t : ℝ) ^ α; have hx_pos : 0 < x := by positivity
  have hexp_inv : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
    rw [Real.exp_neg, inv_eq_one_div]
    have hle := one_div_le_one_div_of_le
      (div_pos (pow_pos hx_pos k) (Nat.cast_pos.mpr k.factorial_pos))
      (Real.pow_div_factorial_le_exp x hx_pos.le k)
    rwa [one_div_div] at hle
  have hxk : c ^ k * (t : ℝ) ^ (2 : ℝ) ≤ x ^ k := by
    dsimp only [x]; rw [mul_pow, ← Real.rpow_natCast ((t : ℝ) ^ α) k, ← Real.rpow_mul ht_pos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 h2_le)
      (pow_nonneg hc.le k)
  exact (by dsimp only [x]; ring_nf : Real.exp (-c * (t : ℝ) ^ α) = Real.exp (-x)).trans_le <|
    hexp_inv.trans <| (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hxk).trans_eq
      (by ring)

private lemma subgaussian_finset_mean_entry_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {s : Finset ℕ} (hs : 0 < s.card)
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k ∈ s, IdentDistrib (MSeq k) M₀ μ μ)
    (hsubG_s : ∀ k ∈ s, ∀ (i j : Fin n), IsSubgaussianRV μ (fun ω ↦ MSeq k ω i j))
    (i j : Fin n) {η : ℝ} (hη : 0 ≤ η) :
    let σMaxSq : ℝ := 1 + ∑ i' : Fin n, ∑ j' : Fin n,
      subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2
    μ.real {ω | η < |estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j|} ≤
      2 * Real.exp (-(generalHoeffdingConst / σMaxSq) * ((s.card : ℝ) * η ^ 2)) := by
  intro σMaxSq
  let μ_ij : ℝ := expectedMatrix μ M₀ i j
  let X : ℕ → Ω → ℝ := fun k ω ↦ (s.card : ℝ)⁻¹ * (MSeq k ω i j - μ_ij)
  have hmean_k (k : ℕ) (hk : k ∈ s) : ∫ ω, MSeq k ω i j ∂μ = μ_ij :=
    (identDistrib_entry (hident k hk) i j).integral_eq.trans (expectedMatrix_apply μ M₀ i j).symm
  have hcent_subG (k : ℕ) (hk : k ∈ s) : IsSubgaussianRV μ (fun ω ↦ MSeq k ω i j - μ_ij) := by
    rw [← hmean_k k hk]; exact (hsubG_s k hk i j).sub_integral
  have hX_indep : ProbabilityTheory.iIndepFun X μ :=
    hindep.comp (fun _ A ↦ (s.card : ℝ)⁻¹ * (A i j - μ_ij)) fun _ ↦
      ((measurable_matrix_entry i j).sub_const μ_ij).const_mul _
  have hX_subG : ∀ k ∈ s, IsSubgaussianRV μ (X k) :=
    fun k hk ↦ (hcent_subG k hk).const_mul (s.card : ℝ)⁻¹
  have hX_mean : ∀ k ∈ s, ∫ ω, X k ω ∂μ = 0 := fun k hk ↦ by
    dsimp only [X]; rw [integral_const_mul,
      integral_sub (hsubG_s k hk i j).integrable (integrable_const _), integral_const,
      probReal_univ, one_smul, hmean_k k hk, sub_self, mul_zero]
  have hcard_pos : 0 < (s.card : ℝ) := Nat.cast_pos.mpr hs
  have hsum_X (ω : Ω) : ∑ k ∈ s, X k ω =
      estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j := by
    dsimp only [X, μ_ij]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      inv_mul_cancel_left₀ hcard_pos.ne']
    simp [estimatorError_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  let σ₀ : ℝ := subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i j - μ_ij)
  have hX_norm (k : ℕ) (hk : k ∈ s) : subgaussianPsi2Norm μ (X k) = (s.card : ℝ)⁻¹ * σ₀ := by
    dsimp only [X, σ₀]; rw [subgaussianPsi2Norm_const_mul, abs_of_pos (inv_pos.mpr hcard_pos)]
    congr 1; exact subgaussianPsi2Norm_eq_of_identDistrib
      ((identDistrib_entry (hident k hk) i j).comp (measurable_id.sub_const μ_ij))
      (hcent_subG k hk)
  rcases eq_or_lt_of_le (subgaussianPsi2Norm_nonneg μ (fun ω ↦ M₀ ω i j - μ_ij)) with hσ0 | hσ_pos
  · have hall_ae : ∀ k ∈ s, ∀ᵐ ω ∂μ, X k ω = 0 := fun k hk ↦
      (subgaussianPsi2Norm_eq_zero_iff_ae_eq_zero (hX_subG k hk)).mp
        (by rw [hX_norm k hk]; dsimp only [σ₀]; rw [← hσ0, mul_zero])
    have hsum_ae : ∀ᵐ ω ∂μ, ∑ k ∈ s, X k ω = 0 := by
      filter_upwards [(Filter.eventually_all_finset s).mpr hall_ae] with _ hω
      exact Finset.sum_eq_zero hω
    have hnull : μ {ω | η < |estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j|} =
        0 := measure_mono_null (t := {ω | ∑ k ∈ s, X k ω ≠ 0}) (fun ω hω hz ↦ by
      change η < |estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j| at hω
      rw [← hsum_X ω, hz, abs_zero] at hω; linarith) (ae_iff.mp hsum_ae)
    simp only [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · rw [show {ω | η < |estimatorError μ (((s.card : ℝ)⁻¹) • ∑ k ∈ s, MSeq k ω) M₀ i j|} =
        {ω | η < |∑ k ∈ s, X k ω|} by ext ω; simp [hsum_X]]
    refine (general_hoeffding_ineq hX_indep hX_subG hX_mean hη).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hsum_sq : (∑ k ∈ s, subgaussianPsi2Norm μ (X k) ^ 2) = (s.card : ℝ)⁻¹ * σ₀ ^ 2 := by
      rw [Finset.sum_congr rfl fun k hk ↦ by rw [hX_norm k hk], Finset.sum_const, nsmul_eq_mul,
        mul_pow]; field_simp [hcard_pos.ne']
    let fEntry : Fin n → Fin n → ℝ := fun i' j' ↦
      subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2
    have hσ₀_le : σ₀ ^ 2 ≤ σMaxSq := by
      have h1 : fEntry i j ≤ ∑ j' : Fin n, fEntry i j' :=
        Finset.single_le_sum (f := fEntry i) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ j' : Fin n, fEntry i j') ≤ ∑ i' : Fin n, ∑ j' : Fin n, fEntry i' j' :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin n, fEntry i' j')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      dsimp only [σMaxSq, σ₀, μ_ij, fEntry] at h1 h2 ⊢; linarith
    have hσ₀_pos : 0 < σ₀ ^ 2 := sq_pos_of_pos hσ_pos
    rw [hsum_sq, show -generalHoeffdingConst * η ^ 2 / ((s.card : ℝ)⁻¹ * σ₀ ^ 2) =
        -(generalHoeffdingConst / σ₀ ^ 2) * ((s.card : ℝ) * η ^ 2) by
      field_simp [hcard_pos.ne', hσ₀_pos.ne']]
    have hdiv_le := div_le_div_of_nonneg_left generalHoeffdingConst_pos.le hσ₀_pos hσ₀_le
    have hprod_nn : 0 ≤ (s.card : ℝ) * η ^ 2 := by positivity
    nlinarith

/-- Lemma 4.2 (`\label{lem:2}`): under mutually independent identically distributed matrices with
sub-Gaussian entries and near-linear schedule $\theta_t = \lceil a t^{1+\epsilon}\rceil$, the event
$\{\|\delta_t\| > C / t^{0.5 + 0.25\epsilon}\}$ occurs infinitely often with probability $0$ for
every $C \ge n^2$. -/
theorem subgaussian_estimatorError_infinitelyOften_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {ε a C : ℝ}
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hsubG : HasSubgaussianEntries μ MSeq)
    (hε : 0 < ε) (ha : 0 < a) (hC : (n ^ 2 : ℝ) ≤ C) :
    let θ := samplingSchedule true ε a
    let A : ℕ → Set Ω := fun t ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) <
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖}
    μ (infinitelyOften A) = 0 ∧ μ.real (infinitelyOften A) = 0 ∧ (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K,
      ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ≤
        C / ((t : ℝ) ^ (0.5 + 0.25 * ε))) := by
  intro θ A
  let σMaxSq : ℝ := 1 + ∑ i' : Fin n, ∑ j' : Fin n,
    subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2
  have hσMax_pos : 0 < σMaxSq := by
    have hnn : 0 ≤ ∑ i' : Fin n, ∑ j' : Fin n,
        subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [σMaxSq]; linarith
  let cExp : ℝ := (generalHoeffdingConst / σMaxSq) * a
  have hcExp : 0 < cExp := mul_pos (div_pos generalHoeffdingConst_pos hσMax_pos) ha
  have hB : Summable (fun m : ℕ ↦
      (2 * (n ^ 2 : ℝ)) * Real.exp (-cExp * ((m + 1 : ℕ) : ℝ) ^ (0.5 * ε))) :=
    ((summable_nat_add_iff 1).mpr (summable_exp_neg_mul_rpow hcExp (by positivity))).mul_left _
  refine borel_cantelli_matrix_opNorm
    (fun t ω ↦ estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀)
    (fun t ↦ (t : ℝ) ^ (0.5 + 0.25 * ε)) 1 hC hB
    (fun m ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.le_add_left 1 m)) _) fun m ↦ ?_
  set t : ℕ := m + 1; have ht1 : 1 ≤ t := Nat.le_add_left 1 m
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr ht1
  let η : ℝ := ((t : ℝ) ^ (0.5 + 0.25 * ε))⁻¹; have hη_pos : 0 < η := by positivity
  have hcard : (Finset.Icc 1 (θ t)).card = θ t := by simp
  have hθ_ge : a * (t : ℝ) ^ (1 + ε) ≤ (θ t : ℝ) := by
    simpa [θ] using le_samplingSchedule_of_pos (subGaussian := true) (ε := ε) (a := a) ht1
  have hprod_ge : a * (t : ℝ) ^ (0.5 * ε) ≤ (θ t : ℝ) * η ^ 2 :=
    rpow_mul_inv_sq_ge ht_pos hθ_ge (by ring)
  have hc_pos : 0 < generalHoeffdingConst / σMaxSq := div_pos generalHoeffdingConst_pos hσMax_pos
  calc (∑ i : Fin n, ∑ j : Fin n,
          μ.real {ω | η < |estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|})
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * Real.exp (-cExp * (t : ℝ) ^ (0.5 * ε)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have htail : μ.real {ω | η < |estimatorError μ
            (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|} ≤
            2 * Real.exp (-(generalHoeffdingConst / σMaxSq) * ((θ t : ℝ) * η ^ 2)) := by
          simpa [sampleMeanMatrix_def, hcard, σMaxSq] using
            subgaussian_finset_mean_entry_tail (s := Finset.Icc 1 (θ t))
              (by simpa [hcard] using samplingSchedule_pos ha ht1) hindep
              (icc_one_identDistrib hident (θ t))
              (fun k _ i' j' ↦ hasSubgaussianEntries_iff.mp hsubG k i' j') i j hη_pos.le
        exact htail.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [cExp]; nlinarith)) zero_le_two)
    _ = (2 * (n ^ 2 : ℝ)) * Real.exp (-cExp * (t : ℝ) ^ (0.5 * ε)) := by simp [sq]; ring

/-- Sub-Gaussian batch-error companion (`main.tex` L3004–3019): under sub-Gaussian entries and
$\theta_t = \lceil a t^{1+\epsilon}\rceil$, the batch estimation error
$\hat{\delta}_{t+1} = \hat{M}^{t+1} - \mathbb{E}[M]$ satisfies
$\mathbb{P}(\|\hat{\delta}_{t+1}\| > C / t^{0.25\epsilon}\text{ i.o.}) = 0$ for every $C \ge n^2$.
-/
theorem subgaussian_batchError_infinitelyOften_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    {ε a C : ℝ}
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hsubG : HasSubgaussianEntries μ MSeq)
    (hε : 0 < ε) (ha : 0 < a) (hC : (n ^ 2 : ℝ) ≤ C) :
    let θ := samplingSchedule true ε a
    let A : ℕ → Set Ω := fun t ↦
      {ω | C / ((t : ℝ) ^ (0.25 * ε)) <
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖}
    μ (infinitelyOften A) = 0 ∧
      μ.real (infinitelyOften A) = 0 ∧
      (∀ᵐ ω ∂μ, ∃ K : ℕ, ∀ t > K,
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ≤
          C / ((t : ℝ) ^ (0.25 * ε))) := by
  intro θ A
  obtain ⟨T₀, hT₀_one, A₁, hA₁, hbatch⟩ := eventually_batch_size_ge (subGaussian := true) hε ha
  let σMaxSq : ℝ := 1 + ∑ i' : Fin n, ∑ j' : Fin n,
    subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2
  have hσMax_pos : 0 < σMaxSq := by
    have hnn : 0 ≤ ∑ i' : Fin n, ∑ j' : Fin n,
        subgaussianPsi2Norm μ (fun ω ↦ M₀ ω i' j' - expectedMatrix μ M₀ i' j') ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [σMaxSq]; linarith
  let cExp : ℝ := (generalHoeffdingConst / σMaxSq) * A₁
  have hcExp : 0 < cExp := mul_pos (div_pos generalHoeffdingConst_pos hσMax_pos) hA₁
  have hB : Summable (fun m : ℕ ↦
      (2 * (n ^ 2 : ℝ)) * Real.exp (-cExp * ((m + T₀ : ℕ) : ℝ) ^ (0.5 * ε))) :=
    ((summable_nat_add_iff T₀).mpr (summable_exp_neg_mul_rpow hcExp (by positivity))).mul_left _
  refine borel_cantelli_matrix_opNorm
    (fun t ω ↦ estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀)
    (fun t ↦ (t : ℝ) ^ (0.25 * ε)) T₀ hC hB
    (fun m ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hT₀_one.trans (Nat.le_add_left T₀ m))) _)
    fun m ↦ ?_
  set t : ℕ := m + T₀; have htT₀ : T₀ ≤ t := Nat.le_add_left T₀ m
  have ht_pos : 0 < (t : ℝ) := Nat.cast_pos.mpr (hT₀_one.trans htT₀)
  obtain ⟨hlt, hdiff_ge⟩ := hbatch t htT₀
  change θ t < θ (t + 1) at hlt
  change A₁ * (t : ℝ) ^ ε ≤ ((θ (t + 1) - θ t : ℕ) : ℝ) at hdiff_ge
  let η : ℝ := ((t : ℝ) ^ (0.25 * ε))⁻¹; have hη_pos : 0 < η := by positivity
  obtain ⟨hcard, hpos_s, hid_s⟩ := batch_card_and_identDistrib hident hlt
  have hprod_ge : A₁ * (t : ℝ) ^ (0.5 * ε) ≤ ((θ (t + 1) - θ t : ℕ) : ℝ) * η ^ 2 :=
    rpow_mul_inv_sq_ge ht_pos hdiff_ge (by ring)
  have hc_pos : 0 < generalHoeffdingConst / σMaxSq := div_pos generalHoeffdingConst_pos hσMax_pos
  calc (∑ i : Fin n, ∑ j : Fin n,
          μ.real {ω | η < |estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|})
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, 2 * Real.exp (-cExp * (t : ℝ) ^ (0.5 * ε)) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have htail : μ.real {ω | η < |estimatorError μ
            (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀ i j|} ≤
            2 * Real.exp (-(generalHoeffdingConst / σMaxSq) *
              (((θ (t + 1) - θ t : ℕ) : ℝ) * η ^ 2)) := by
          simpa [batchMeanMatrix_def, hcard, σMaxSq] using
            subgaussian_finset_mean_entry_tail hpos_s hindep hid_s
              (fun k _ i' j' ↦ hasSubgaussianEntries_iff.mp hsubG k i' j') i j hη_pos.le
        exact htail.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [cExp]; nlinarith)) zero_le_two)
    _ = (2 * (n ^ 2 : ℝ)) * Real.exp (-cExp * (t : ℝ) ^ (0.5 * ε)) := by simp [sq]; ring

end SubgaussianConcentration

/-! ### 6. Lemma 4.3 Eigenvalue Sandwich and Unified Section 4 Regime Summary -/

section EigenvalueSandwichAndSummary

private lemma measureReal_eq_one_of_ae_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : Set Ω} (hS : ∀ᵐ ω ∂μ, ω ∈ S) : μ.real S = 1 := by
  have hnull : μ Sᶜ = 0 := ae_iff.mp hS
  have huniv : μ S = 1 := le_antisymm prob_le_one <|
    (by rw [Set.union_compl_self, measure_univ] : (1 : ℝ≥0∞) = μ (S ∪ Sᶜ)).trans_le <|
      (measure_union_le S Sᶜ).trans_eq (by rw [hnull, add_zero])
  simp [measureReal_def, huniv]

/-- Surjectivity of $\mathbb{E}[M]$ (`HasSurjectiveBoundedVar`, `\label{assum:1}`) implies
$\sigma = \lambda_{\min}(\mathbb{E}[M]^T \mathbb{E}[M]) > 0$ (`HasFullRankExpectation`,
`\label{corollary:1}`) on square matrices. -/
theorem HasSurjectiveBoundedVar.hasFullRankExpectation {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] {μ : Measure Ω} {M : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : HasSurjectiveBoundedVar μ M) : HasFullRankExpectation μ M := by
  rw [hasFullRankExpectation_iff]
  have hinj : Function.Injective (expectedMatrix μ M).toEuclideanLin :=
    LinearMap.injective_iff_surjective.mpr (hasSurjectiveBoundedVar_iff.mp h).1
  obtain ⟨u, hu1, hu_eq⟩ := exists_unit_norm_sq_eq_gramMinEig (expectedMatrix μ M)
  have hu_ne : u ≠ 0 := fun hu0 ↦ by rw [hu0, norm_zero] at hu1; norm_num at hu1
  rw [← hu_eq]
  exact sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hu_ne (hinj (by simpa using h0)))

/-- Deterministic eventual $(1 \pm \epsilon)$-multiplicative sandwich for
$\lambda_{\min}((\bar{M}^k)^T \bar{M}^k)$, valid for every $\epsilon > 0$ (extending
`gramMinEig_eventually_sandwich_of_tendsto` from $0 < \epsilon < 1$ to all $\epsilon > 0$). -/
theorem gramMinEig_eventually_sandwich_of_pos {m n : ℕ} [NeZero n]
    {A : Matrix (Fin m) (Fin n) ℝ} {MBar : ℕ → Matrix (Fin m) (Fin n) ℝ}
    (hσ : 0 < gramMinEig A) (htend : Tendsto MBar atTop (nhds A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K > (0 : ℕ), ∀ k > K,
      (1 - ε) * gramMinEig A ≤ gramMinEig (MBar k) ∧
        gramMinEig (MBar k) ≤ (1 + ε) * gramMinEig A ∧
        (1 - ε) * gramMinEig (MBar k) ≤ gramMinEig A ∧
        gramMinEig A ≤ (1 + ε) * gramMinEig (MBar k) := by
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε'0 : 0 < ε' := lt_min (half_pos hε) (by norm_num)
  have hε'1 : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le : ε' ≤ ε := (min_le_left _ _).trans (by linarith)
  obtain ⟨K, hK0, hK⟩ := gramMinEig_eventually_sandwich_of_tendsto hσ htend hε'0 hε'1
  refine ⟨K, hK0, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hK k hk
  have hσ_nn : 0 ≤ gramMinEig A := hσ.le
  have hMk_nn : 0 ≤ gramMinEig (MBar k) := gramMinEig_nonneg (MBar k)
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Lemma 4.3 (`\label{lem:3}`) and Section 4 summary (`main.tex` L1489–1496): if
$\sigma = \lambda_{\min}(\mathbb{E}[M]^T \mathbb{E}[M]) > 0$ and $\bar{M}^t \to \mathbb{E}[M]$
almost surely, then for every $\epsilon > 0$, almost surely (and with probability $1$) there exists
$K > 0$ such that all four $(1 \pm \epsilon)$-multiplicative eigenvalue bounds hold for $k > K$. -/
theorem gramMinEig_eventually_sandwich_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ} {MBar : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ}
    (hfull : HasFullRankExpectation μ M₀)
    (htend : ∀ᵐ ω ∂μ, Tendsto (fun t ↦ MBar t ω) atTop (nhds (expectedMatrix μ M₀)))
    {ε : ℝ} (hε : 0 < ε) :
    let σ := gramMinEig (expectedMatrix μ M₀)
    let S : Set Ω := {ω | ∃ K > (0 : ℕ), ∀ k > K,
      (1 - ε) * σ ≤ gramMinEig (MBar k ω) ∧
        gramMinEig (MBar k ω) ≤ (1 + ε) * σ ∧
        (1 - ε) * gramMinEig (MBar k ω) ≤ σ ∧
        σ ≤ (1 + ε) * gramMinEig (MBar k ω)}
    (∀ᵐ ω ∂μ, ω ∈ S) ∧ μ.real S = 1 := by
  intro σ S
  have hae : ∀ᵐ ω ∂μ, ω ∈ S := by
    filter_upwards [htend] with ω hω
    exact gramMinEig_eventually_sandwich_of_pos (hasFullRankExpectation_iff.mp hfull) hω hε
  exact ⟨hae, measureReal_eq_one_of_ae_local hae⟩

/-- Unified Section 4 sampling-regime summary (`main.tex` L1481–1497): under i.i.d. sampling with
`samplingSchedule subGaussian ε a`, `HasSurjectiveBoundedVar μ M₀` (plus `HasSubgaussianEntries`
when `subGaussian = true`), simultaneously establishes:
1. almost-sure convergence $\bar{M}^t \to \mathbb{E}[M]$;
2. $\mathbb{P}(\|\delta_t\| > C / t^{0.5 + 0.25\epsilon}\text{ i.o.}) = 0$ for all $C \ge n^2$;
3. $\mathbb{P}(\|\hat{\delta}_{t+1}\| > C / t^{0.25\epsilon}\text{ i.o.}) = 0$ for all $C \ge n^2$;
4. almost-sure (and probability-$1$) square-summability $\sum_{t=0}^\infty \|\delta_t\|^2 < \infty$;
5. almost-sure eventual $(1 \pm \epsilon_{\mathrm{eig}})$-multiplicative Gram minimum-eigenvalue
   sandwich for every $\epsilon_{\mathrm{eig}} > 0$. -/
theorem samplingRegime_summary {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {MSeq : ℕ → Ω → Matrix (Fin n) (Fin n) ℝ} {M₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    (subGaussian : Bool) {ε a : ℝ}
    (hindep : ProbabilityTheory.iIndepFun MSeq μ)
    (hident : ∀ k : ℕ, IdentDistrib (MSeq (k + 1)) M₀ μ μ)
    (hassum1 : HasSurjectiveBoundedVar μ M₀)
    (hassum4 : subGaussian = true → HasSubgaussianEntries μ MSeq)
    (hε : 0 < ε) (ha : 0 < a) :
    let θ := samplingSchedule subGaussian ε a
    let σ := gramMinEig (expectedMatrix μ M₀)
    (∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) atTop
        (nhds (expectedMatrix μ M₀))) ∧
    (∀ {C : ℝ}, (n ^ 2 : ℝ) ≤ C →
      μ (infinitelyOften (fun t ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) <
        ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖})) = 0) ∧
    (∀ {C : ℝ}, (n ^ 2 : ℝ) ≤ C →
      μ (infinitelyOften (fun t ↦ {ω | C / ((t : ℝ) ^ (0.25 * ε)) <
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖})) = 0) ∧
    ((∀ᵐ ω ∂μ,
        Summable (fun t : ℕ ↦
          ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ^ 2)) ∧
      μ.real {ω | Summable (fun t : ℕ ↦
        ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖ ^ 2)} = 1) ∧
    (∀ {ε_eig : ℝ}, 0 < ε_eig →
      ∀ᵐ ω ∂μ, ∃ K > (0 : ℕ), ∀ k > K,
        (1 - ε_eig) * σ ≤ gramMinEig (sampleMeanMatrix (fun l ↦ MSeq l ω) θ k) ∧
          gramMinEig (sampleMeanMatrix (fun l ↦ MSeq l ω) θ k) ≤ (1 + ε_eig) * σ ∧
          (1 - ε_eig) * gramMinEig (sampleMeanMatrix (fun l ↦ MSeq l ω) θ k) ≤ σ ∧
          σ ≤ (1 + ε_eig) * gramMinEig (sampleMeanMatrix (fun l ↦ MSeq l ω) θ k)) := by
  intro θ σ
  have hlp : ∀ (i j : Fin n), MemLp (fun ω ↦ M₀ ω i j) 2 μ :=
    (hasSurjectiveBoundedVar_iff.mp hassum1).2
  have hslln : ∀ᵐ ω ∂μ,
      Tendsto (fun t ↦ sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) atTop
        (nhds (expectedMatrix μ M₀)) :=
    tendsto_sampleMeanMatrix_ae_of_iIndepFun hindep hident
      (fun i j ↦ (hlp i j).integrable one_le_two) (tendsto_samplingSchedule_atTop hε ha)
  have hio_cum : ∀ {C : ℝ}, (n ^ 2 : ℝ) ≤ C →
      μ (infinitelyOften (fun t ↦ {ω | C / ((t : ℝ) ^ (0.5 + 0.25 * ε)) <
        ‖estimatorError μ (sampleMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖})) = 0 := fun hC ↦ by
    cases subGaussian with
    | false =>
      exact (boundedVar_estimatorError_infinitelyOften_eq_zero_of_iIndepFun
        hindep hident hlp hε ha hC).1
    | true =>
      exact (subgaussian_estimatorError_infinitelyOften_eq_zero
        hindep hident (hassum4 rfl) hε ha hC).1
  have hio_batch : ∀ {C : ℝ}, (n ^ 2 : ℝ) ≤ C →
      μ (infinitelyOften (fun t ↦ {ω | C / ((t : ℝ) ^ (0.25 * ε)) <
        ‖estimatorError μ (batchMeanMatrix (fun k ↦ MSeq k ω) θ t) M₀‖})) = 0 := fun hC ↦ by
    cases subGaussian with
    | false =>
      exact (boundedVar_batchError_infinitelyOften_eq_zero
        (pairwise_indepFun_of_iIndepFun hindep) hident hlp hε ha hC).1
    | true =>
      exact (subgaussian_batchError_infinitelyOften_eq_zero
        hindep hident (hassum4 rfl) hε ha hC).1
  exact ⟨hslln, hio_cum, hio_batch,
    ae_summable_norm_sq_of_measure_infinitelyOften_eq_zero hε
      (hio_cum (le_rfl : (n ^ 2 : ℝ) ≤ (n ^ 2 : ℝ))),
    fun hε_eig ↦ (gramMinEig_eventually_sandwich_ae hassum1.hasFullRankExpectation hslln
      hε_eig).1⟩

end EigenvalueSandwichAndSummary

end Papers.arxiv_2305_01055
