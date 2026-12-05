module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangfeng Wang, Hongteng Xu, Moyi Yang,
   "Decentralized Entropic Optimal Transport for Distributed Distribution Comparison",
   arXiv:2301.12065, https://arxiv.org/abs/2301.12065. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12065.ApproxErrorRepair
public import Papers.arxiv_2301_12065.DualExistence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# End-to-End Decentralized EOT Error Bound (Theorem 3, `thm:error-bound`)

This file bridges the sample-based dual objective `sampleDualObj` (`eq:sample-eot`) to the
continuous/measure-theoretic entropic optimal transport cost `TauCeti.entropicTransportCost` on
local empirical measures and proves Theorem 3 (`thm:error-bound`, `main.tex:972-992`,
`eq:expect-error-bound2`, `main.tex:1273-1280`) of Wang, Xu, and Yang (`arXiv:2301.12065`).

## Main definitions

* `Papers.arxiv_2301_12065.empSrcMeasure`, `Papers.arxiv_2301_12065.empTgtMeasure`:
  uniform local empirical probability measures on each source agent `i` and target agent `j`.

## Main results

* `Papers.arxiv_2301_12065.commLiteralDualObj_emp_eq_sampleDualObj`,
  `Papers.arxiv_2301_12065.optSampleDualObj_eq_surrogateLiteralEOT_emp`: exact identity between
  the sample dual problem (`eq:sample-eot`) and the measure-theoretic communication-protocol
  surrogate EOT on empirical measures.
* `Papers.arxiv_2301_12065.thm_error_bound_explicit`: explicit high-probability total error
  bound (`eq:expect-error-bound2`, `main.tex:1276`) valid for all `P ≥ 1`, `t ≥ 1`, `δ ∈ (0, 1]`.
* `Papers.arxiv_2301_12065.thm_error_bound`: simplified asymptotic form
  (`eq:expect-error-bound`, `main.tex:979`) with explicit constants `C₁, C₂, C₃` when
  `P ≥ log(2 (N + M) / δ)`.
* `Papers.arxiv_2301_12065.thm_error_bound_euclidean`: self-contained end-to-end instantiation
  for the Euclidean squared-cost Gibbs GIP kernel `euclideanGibbsG`, automatically constructing the
  compact box `dualBox B₀`, projection `dualBoxProj B₀`, and all constants from the data radius
  `R_data` and protocol floors `m₀, m_E`.
* `Papers.arxiv_2301_12065.thm_error_bound_nonvacuity`: concrete 2-source, 2-target agent
  witness in `EuclideanSpace ℝ (Fin 2)`.
-/

namespace Papers.arxiv_2301_12065

open Cslib.MachineLearning.OnlineLearning.OCO MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

noncomputable section

public section

/-! ### Local empirical measures and bridge to `TauCeti.entropicTransportCost` -/

/-- Local uniform empirical probability measure on source agent `i`'s `N i` samples in
`SrcIdx N`. -/
def empSrcMeasure {I : ℕ} (N : Fin I → ℕ) (i : Fin I) : Measure (SrcIdx N) :=
  ENNReal.ofReal ((N i : ℝ)⁻¹) • ∑ n : Fin (N i), Measure.dirac ⟨i, n⟩

/-- Local uniform empirical probability measure on target agent `j`'s `M j` samples in
`TgtIdx M`. -/
def empTgtMeasure {J : ℕ} (M : Fin J → ℕ) (j : Fin J) : Measure (TgtIdx M) :=
  ENNReal.ofReal ((M j : ℝ)⁻¹) • ∑ m : Fin (M j), Measure.dirac ⟨j, m⟩

/-- Every `Σ i : Fin I, Fin (N i)` inherits the discrete measurable space. -/
private theorem discreteMeasurableSpace_sigma {I : ℕ} (N : Fin I → ℕ) :
    DiscreteMeasurableSpace (Σ i : Fin I, Fin (N i)) := by
  refine ⟨fun s ↦ ?_⟩
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  change MeasurableSet (Sigma.mk a ⁻¹' s)
  exact MeasurableSet.of_discrete

/-- Helper for evaluating a finite sum of measures on a set. -/
private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (ν : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, ν k) A = ∑ k ∈ s, ν k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- `empSrcMeasure N i` is a probability measure whenever `N i > 0`. -/
theorem isProbabilityMeasure_empSrcMeasure {I : ℕ} {N : Fin I → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin I) : IsProbabilityMeasure (empSrcMeasure N i) := by
  refine ⟨?_⟩
  unfold empSrcMeasure
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNi.le),
    inv_mul_cancel₀ hNi.ne', ENNReal.ofReal_one]

/-- `empTgtMeasure M j` is a probability measure whenever `M j > 0`. -/
theorem isProbabilityMeasure_empTgtMeasure {J : ℕ} {M : Fin J → ℕ} (hM : ∀ j, 0 < M j)
    (j : Fin J) : IsProbabilityMeasure (empTgtMeasure M j) := by
  refine ⟨?_⟩
  unfold empTgtMeasure
  rw [smul_apply, smul_eq_mul, finset_sum_measure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hMj : (0 : ℝ) < M j := Nat.cast_pos.mpr (hM j)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (inv_nonneg.mpr hMj.le),
    inv_mul_cancel₀ hMj.ne', ENNReal.ofReal_one]

/-- Expectation under `empSrcMeasure N i` is the empirical average over `Fin (N i)`. -/
theorem integral_empSrcMeasure {I : ℕ} {N : Fin I → ℕ} (hN : ∀ i, 0 < N i)
    (i : Fin I) (f : SrcIdx N → ℝ) :
    ∫ a, f a ∂(empSrcMeasure N i) = ((N i : ℝ)⁻¹) * ∑ n : Fin (N i), f ⟨i, n⟩ := by
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have hNi : (0 : ℝ) < N i := Nat.cast_pos.mpr (hN i)
  unfold empSrcMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hNi.le), smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_dirac]

/-- Expectation under `empTgtMeasure M j` is the empirical average over `Fin (M j)`. -/
theorem integral_empTgtMeasure {J : ℕ} {M : Fin J → ℕ} (hM : ∀ j, 0 < M j)
    (j : Fin J) (g : TgtIdx M → ℝ) :
    ∫ b, g b ∂(empTgtMeasure M j) = ((M j : ℝ)⁻¹) * ∑ m : Fin (M j), g ⟨j, m⟩ := by
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  have hMj : (0 : ℝ) < M j := Nat.cast_pos.mpr (hM j)
  unfold empTgtMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hMj.le), smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_dirac]

/-- Expectation under the product `(empSrcMeasure N i).prod (empTgtMeasure M j)` is the double
empirical average over `Fin (N i) × Fin (M j)`. -/
theorem integral_empSrcMeasure_prod_empTgtMeasure {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j) (i : Fin I) (j : Fin J)
    (h : SrcIdx N × TgtIdx M → ℝ) :
    ∫ z, h z ∂((empSrcMeasure N i).prod (empTgtMeasure M j)) =
      (((N i : ℝ) * (M j : ℝ))⁻¹) *
        ∑ n : Fin (N i), ∑ m : Fin (M j), h (⟨i, n⟩, ⟨j, m⟩) := by
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  have : IsProbabilityMeasure (empSrcMeasure N i) := isProbabilityMeasure_empSrcMeasure hN i
  have : IsProbabilityMeasure (empTgtMeasure M j) := isProbabilityMeasure_empTgtMeasure hM j
  rw [integral_prod h Integrable.of_finite, integral_empSrcMeasure hN i]
  simp_rw [integral_empTgtMeasure hM j, ← Finset.mul_sum]
  ring

/-- Every real-valued function on a finite type with discrete measurable space is bounded and
measurable. -/
private theorem isBoundedMeasurable_of_finite {α : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (f : α → ℝ) : IsBoundedMeasurable f := by
  have := Fintype.ofFinite α
  refine ⟨measurable_of_finite f, ∑ a : α, |f a|, fun a ↦ ?_⟩
  exact Finset.single_le_sum (fun a' _ ↦ abs_nonneg (f a')) (Finset.mem_univ a)

/-- Exact identity between `commLiteralDualObj` on local empirical measures and the sample-based
dual objective `sampleDualObj` (`eq:sample-eot`, `main.tex:779`). -/
theorem commLiteralDualObj_emp_eq_sampleDualObj {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {c : SrcIdx N × TgtIdx M → ℝ≥0∞} (hc_fin : ∀ z, c z ≠ ∞)
    {ε : ℝ≥0} {K : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK : ∀ a b, K a b = Real.exp (-(c (a, b)).toReal / (ε : ℝ)))
    (E : Fin I → Fin J → ℝ) (u : SrcIdx N → ℝ) (v : TgtIdx M → ℝ) :
    commLiteralDualObj c ε E (empSrcMeasure N) (empTgtMeasure M) u v =
      sampleDualObj (ε : ℝ) K E u v := by
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  rw [commLiteralDualObj_eq_sum, sampleDualObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have : IsProbabilityMeasure (empSrcMeasure N i) := isProbabilityMeasure_empSrcMeasure hN i
  have : IsProbabilityMeasure (empTgtMeasure M j) := isProbabilityMeasure_empTgtMeasure hM j
  have hlit : literalDualValue c ε (empSrcMeasure N i) (empTgtMeasure M j) u v =
      (((N i : ℝ) * (M j : ℝ))⁻¹) * localSampleObj (ε : ℝ) K u v i j := by
    rw [literalDualValue_eq_integral (hexp := Integrable.of_finite), integral_empSrcMeasure hN i,
      integral_empTgtMeasure hM j, integral_empSrcMeasure_prod_empTgtMeasure hN hM i j,
      localSampleObj_eq_sum]
    have hgibbs : ∀ n m, TauCeti.entropicGibbsFactor c ε u v (⟨i, n⟩, ⟨j, m⟩) =
        Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / (ε : ℝ)) * K ⟨i, n⟩ ⟨j, m⟩ := by
      intro n m
      rw [TauCeti.entropicGibbsFactor_of_ne_top (hc_fin _), hK ⟨i, n⟩ ⟨j, m⟩, ← Real.exp_add]
      congr 1
      ring
    simp_rw [hgibbs]
    have hNi : (N i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hN i).ne'
    have hMj : (M j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hM j).ne'
    have hU : (N i : ℝ)⁻¹ * ∑ n : Fin (N i), u ⟨i, n⟩ =
        ((N i : ℝ) * (M j : ℝ))⁻¹ * ∑ n : Fin (N i), ∑ _m : Fin (M j), u ⟨i, n⟩ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      field_simp [hNi, hMj]
    have hV : (M j : ℝ)⁻¹ * ∑ m : Fin (M j), v ⟨j, m⟩ =
        ((N i : ℝ) * (M j : ℝ))⁻¹ * ∑ _n : Fin (N i), ∑ m : Fin (M j), v ⟨j, m⟩ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNi, hMj]
    have hloc_split : ∑ n : Fin (N i), ∑ m : Fin (M j),
        (u ⟨i, n⟩ + v ⟨j, m⟩ -
          (ε : ℝ) * Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / (ε : ℝ)) * K ⟨i, n⟩ ⟨j, m⟩) =
        (∑ n : Fin (N i), ∑ _m : Fin (M j), u ⟨i, n⟩) +
        (∑ _n : Fin (N i), ∑ m : Fin (M j), v ⟨j, m⟩) -
        (ε : ℝ) * ∑ n : Fin (N i), ∑ m : Fin (M j),
          Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / (ε : ℝ)) * K ⟨i, n⟩ ⟨j, m⟩ := by
      have h1 : ∀ n : Fin (N i), ∑ m : Fin (M j),
          (u ⟨i, n⟩ + v ⟨j, m⟩ -
            (ε : ℝ) * Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / (ε : ℝ)) * K ⟨i, n⟩ ⟨j, m⟩) =
          (∑ _m : Fin (M j), u ⟨i, n⟩) + (∑ m : Fin (M j), v ⟨j, m⟩) -
          (ε : ℝ) * ∑ m : Fin (M j),
            Real.exp ((u ⟨i, n⟩ + v ⟨j, m⟩) / (ε : ℝ)) * K ⟨i, n⟩ ⟨j, m⟩ := by
        intro n
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun m _ ↦ by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hU, hV, hloc_split]
    ring
  rw [hlit]
  ring

/-- The optimal sample dual objective `optSampleDualObj` equals `surrogateLiteralEOT` on the local
empirical measures. -/
theorem optSampleDualObj_eq_surrogateLiteralEOT_emp {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {c : SrcIdx N × TgtIdx M → ℝ≥0∞} (hc_fin : ∀ z, c z ≠ ∞)
    {ε : ℝ≥0} {K : Matrix (SrcIdx N) (TgtIdx M) ℝ}
    (hK : ∀ a b, K a b = Real.exp (-(c (a, b)).toReal / (ε : ℝ)))
    (E : Fin I → Fin J → ℝ) :
    optSampleDualObj (ε : ℝ) K E =
      surrogateLiteralEOT c ε E (empSrcMeasure N) (empTgtMeasure M) := by
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  rw [optSampleDualObj_eq_sSup, surrogateLiteralEOT_eq_sSup]
  congr 1
  ext r
  constructor
  · rintro ⟨u, v, rfl⟩
    exact ⟨u, v, isBoundedMeasurable_of_finite u, isBoundedMeasurable_of_finite v,
      commLiteralDualObj_emp_eq_sampleDualObj hN hM hc_fin hK E u v⟩
  · rintro ⟨u, v, _, _, rfl⟩
    exact ⟨u, v, (commLiteralDualObj_emp_eq_sampleDualObj hN hM hc_fin hK E u v).symm⟩

/-- Exact relation between the paper's literal storage EOT `surrogateLiteralEOT` and
`TauCeti.entropicTransportCost` on the mixture empirical distributions:
`surrogateLiteralEOT = (TauCeti.entropicTransportCost).toReal - ε`. -/
theorem surrogateLiteralEOT_storage_emp_eq_sub {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {c : SrcIdx N × TgtIdx M → ℝ≥0∞} {B : ℝ≥0} (hcB : ∀ z, c z ≤ B)
    {ε : ℝ≥0} (hε : ε ≠ 0) {p : Fin I → ℝ} {q : Fin J → ℝ}
    (hp : IsSimplex p) (hq : IsSimplex q) :
    surrogateLiteralEOT c ε (storageProtocol p q) (empSrcMeasure N) (empTgtMeasure M) =
      (TauCeti.entropicTransportCost c ε
        (mixtureMeasure p (empSrcMeasure N)) (mixtureMeasure q (empTgtMeasure M))).toReal -
      (ε : ℝ) := by
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  have : ∀ i, IsProbabilityMeasure (empSrcMeasure N i) := isProbabilityMeasure_empSrcMeasure hN
  have : ∀ j, IsProbabilityMeasure (empTgtMeasure M j) := isProbabilityMeasure_empTgtMeasure hM
  have hP := hp.isCommProtocol_storage hq
  rw [surrogateLiteralEOT_eq_sub hP (empSrcMeasure N) (empTgtMeasure M)
    (bddAbove_commDualObj (measurable_of_finite c) hcB hε hP (empSrcMeasure N) (empTgtMeasure M)),
    surrogateEOT_storage_eq_entropicTransportCost (measurable_of_finite c) hcB hε hp hq
      (empSrcMeasure N) (empTgtMeasure M)]

/-! ### Theorem 3 (`thm:error-bound`, `main.tex:972-992, 1273-1280`) -/

/-- Literal entropic optimal transport distance `W_ε^{lit}(μ, γ) = W_ε^{norm}(μ, γ) - ε` between
the empirical mixture distributions `μ = ∑_i p_i μ_i` and `γ = ∑_j q_j γ_j` stored across the
source and target agents. -/
@[expose] def empLiteralEOT {I J : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (c : SrcIdx N × TgtIdx M → ℝ≥0∞) (ε : ℝ≥0) (p : Fin I → ℝ) (q : Fin J → ℝ) : ℝ :=
  (TauCeti.entropicTransportCost c ε
    (mixtureMeasure p (empSrcMeasure N)) (mixtureMeasure q (empTgtMeasure M))).toReal - (ε : ℝ)

/-- Expected absolute error `𝔼_{ξ_0,…,ξ_{t-1}} |F_ε(z̄^t; K, E) - W|` of the MRBCD ergodic
average against a target value `W`. -/
@[expose] def mrbcdExpectedError {I J L t : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    (hI : 0 < I) (hJ : 0 < J) (proj : DualSpace N M → DualSpace N M) (η : ℕ → ℝ) (ε : ℝ)
    (K : Matrix (SrcIdx N) (TgtIdx M) ℝ) (E : Fin I → Fin J → ℝ)
    (z₀ : DualSpace N M) (W : ℝ) : ℝ :=
  ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
    |dualObj ε K E (mrbcdAvg proj η ε K z₀ ξs) - W|

/-- **Theorem 3 (`thm:error-bound`, explicit form `eq:expect-error-bound2`, `main.tex:1276`)**:
combining Lemma 1 (`le_algorithm_error`), kernel sensitivity
(`optSampleDualObj_lipschitz_in_kernel`), Theorem 2 (`thm_kernel_approx_frobenius`), and repaired
Theorem 1 (`approx_error_repaired_literal`), for every `P > 0`, `t > 0`, and `δ ∈ (0, 1]`, with
probability at least `1 - δ` over the random Gaussian projections `ω_1, …, ω_P ~ N(0, I)`, the
expected decentralized EOT error satisfies
`𝔼 |F_ε(z̄^t; K̂(ω), E) - W_ε^{lit}(μ, γ)| ≤ I J ((√t + L_F) R₀² + √t R²) / t`
`  + (ε / k_min) · kernelApproxBound G N_tot M_tot P δ + protocolErrorConst B ε m₀ · σ`. -/
theorem thm_error_bound_explicit {I J L t P : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t) (hP : 0 < P)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {c : SrcIdx N × TgtIdx M → ℝ≥0∞} {B ε : ℝ≥0} (hcB : ∀ z, c z ≤ B) (hε : ε ≠ 0)
    {p : Fin I → ℝ} {q : Fin J → ℝ} {E : Fin I → Fin J → ℝ}
    (hp : IsPosSimplex p) (hq : IsPosSimplex q) (hE : IsCommProtocol E)
    {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hm₀_le : ∀ i j, m₀ ≤ p i * q j) (hσ : protocolMismatch E p q ≤ σ)
    {g : ℝ → ℝ → ℝ → ℝ} {G k_min δ : ℝ} (hG : 0 ≤ G) (hkmin : 0 < k_min)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {x : SrcIdx N → F} {y : TgtIdx M → F} (hx : ∀ a, x a ≠ 0) (hy : ∀ b, y b ≠ 0)
    (hlip : ∀ a b φ₁ φ₂, |g φ₁ ‖x a‖ ‖y b‖ - g φ₂ ‖x a‖ ‖y b‖| ≤ G * |φ₁ - φ₂|)
    (hg_gibbs : ∀ a b, gipKernel g (x a) (y b) = Real.exp (-(c (a, b)).toReal / (ε : ℝ)))
    (hg_lo : ∀ a b φ, 0 ≤ φ → k_min ≤ g φ ‖x a‖ ‖y b‖)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hProj : IsPythagoreanProjection C proj) {z₀ : DualSpace N M} (hz₀ : z₀ ∈ C)
    {R₀ R L_F : ℝ} (hL_F : 0 ≤ L_F)
    (hOpt_in : ∀ ω : Fin P → F, ∃ zstar ∈ C,
      ‖z₀ - zstar‖ ≤ R₀ ∧
      (∀ z : DualSpace N M,
        dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E z ≤
          dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E zstar) ∧
      optSampleDualObj (ε : ℝ) (approxKernelMatrix g ω x y) E =
        dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E zstar)
    (hGrad_bd : ∀ (ω : Fin P → F), ∀ z ∈ C, ∀ ξ : MRBCDStep I J L,
      ‖mrbcdStochGrad N M (ε : ℝ) (approxKernelMatrix g ω x y) z ξ‖ ≤ (L : ℝ) * R) :
    let η : ℕ → ℝ := fun _ ↦ 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F))
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F |
        mrbcdExpectedError (L := L) (t := t) hI hJ proj η (ε : ℝ)
            (approxKernelMatrix g ω x y) E z₀ (empLiteralEOT c ε p q) ≤
          ((I * J : ℕ) : ℝ) *
            ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) +
          ((ε : ℝ) / k_min) *
            kernelApproxBound G (Fintype.card (SrcIdx N)) (Fintype.card (TgtIdx M)) P δ +
          protocolErrorConst B ε m₀ * σ} := by
  intro η
  have : DiscreteMeasurableSpace (SrcIdx N) := discreteMeasurableSpace_sigma N
  have : DiscreteMeasurableSpace (TgtIdx M) := discreteMeasurableSpace_sigma M
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have hc_fin : ∀ z, c z ≠ ∞ := fun z ↦ ne_top_of_le_ne_top ENNReal.coe_ne_top (hcB z)
  have : ∀ i, IsProbabilityMeasure (empSrcMeasure N i) := isProbabilityMeasure_empSrcMeasure hN
  have : ∀ j, IsProbabilityMeasure (empTgtMeasure M j) := isProbabilityMeasure_empTgtMeasure hM
  let W_lit := empLiteralEOT c ε p q
  let K : Matrix (SrcIdx N) (TgtIdx M) ℝ := gipKernelMatrix g x y
  have hK_gibbs : ∀ a b, K a b = Real.exp (-(c (a, b)).toReal / (ε : ℝ)) := fun a b ↦ by
    simpa [K] using hg_gibbs a b
  have hK_lo : ∀ a b, k_min ≤ K a b := fun a b ↦ by
    simp only [K, gipKernelMatrix_apply, gipKernel_apply]
    exact hg_lo a b (InnerProductGeometry.angle (x a) (y b)) (InnerProductGeometry.angle_nonneg _ _)
  have hT1 : |optSampleDualObj (ε : ℝ) K E - W_lit| ≤ protocolErrorConst B ε m₀ * σ := by
    rw [optSampleDualObj_eq_surrogateLiteralEOT_emp hN hM hc_fin hK_gibbs E]
    have hW : W_lit =
        surrogateLiteralEOT c ε (storageProtocol p q) (empSrcMeasure N) (empTgtMeasure M) :=
      (surrogateLiteralEOT_storage_emp_eq_sub hN hM hcB hε hp.isSimplex hq.isSimplex).symm
    rw [hW]
    exact approx_error_repaired_literal (measurable_of_finite c) hcB hε hp hq hE
      (empSrcMeasure N) (empTgtMeasure M) hm₀ hm₀_le hσ
  have hT2 := thm_kernel_approx_frobenius hG hP hδ0 hδ1 hx hy hlip
  refine hT2.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq, mrbcdExpectedError]
  let Khat : Matrix (SrcIdx N) (TgtIdx M) ℝ := approxKernelMatrix g ω x y
  have hKhat_lo : ∀ a b, k_min ≤ Khat a b := fun a b ↦ by
    simp only [Khat, approxKernelMatrix_apply, approxKernel_apply]
    exact hg_lo a b (approxAngle ω (x a) (y b)) (approxAngle_nonneg ω (x a) (y b))
  have hKhat_nn : ∀ a b, 0 ≤ Khat a b := fun a b ↦ hkmin.le.trans (hKhat_lo a b)
  obtain ⟨zstar, hzstar_C, hzstar_R₀, hzstar_opt, hzstar_sup⟩ := hOpt_in ω
  have hL1 := le_algorithm_error hI hJ hL ht hεpos hKhat_nn hE hC hProj hz₀ hzstar_C
    (fun z _ ↦ hzstar_opt z) hzstar_R₀ hL_F (hGrad_bd ω)
  have hKern : |optSampleDualObj (ε : ℝ) Khat E - optSampleDualObj (ε : ℝ) K E| ≤
      ((ε : ℝ) / k_min) *
        kernelApproxBound G (Fintype.card (SrcIdx N)) (Fintype.card (TgtIdx M)) P δ := by
    have hlipK := optSampleDualObj_lipschitz_in_kernel hεpos hkmin hE hN hM hK_lo hKhat_lo
    exact hlipK.trans (mul_le_mul_of_nonneg_left hω (div_nonneg hεpos.le hkmin.le))
  have htri : ∀ ξs : Fin t → MRBCDStep I J L,
      |dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs) - W_lit| ≤
      |dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs) - dualObj (ε : ℝ) Khat E zstar| +
      |optSampleDualObj (ε : ℝ) Khat E - optSampleDualObj (ε : ℝ) K E| +
      |optSampleDualObj (ε : ℝ) K E - W_lit| := by
    intro ξs
    rw [hzstar_sup]
    have h1 := abs_sub_le
      (dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs))
      (dualObj (ε : ℝ) Khat E zstar) W_lit
    have h2 := abs_sub_le (dualObj (ε : ℝ) Khat E zstar) (optSampleDualObj (ε : ℝ) K E) W_lit
    linarith
  calc ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
          |dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs) - W_lit|
      ≤ ∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
          (|dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs) -
              dualObj (ε : ℝ) Khat E zstar| +
            |optSampleDualObj (ε : ℝ) Khat E - optSampleDualObj (ε : ℝ) K E| +
            |optSampleDualObj (ε : ℝ) K E - W_lit|) :=
        Finset.sum_le_sum fun ξs _ ↦
          mul_le_mul_of_nonneg_left (htri ξs) (mrbcdTrajWeight_nonneg hI hJ hE ξs)
    _ = (∑ ξs : Fin t → MRBCDStep I J L, mrbcdTrajWeight hI hJ E ξs *
          |dualObj (ε : ℝ) Khat E (mrbcdAvg proj η (ε : ℝ) Khat z₀ ξs) -
            dualObj (ε : ℝ) Khat E zstar|) +
        |optSampleDualObj (ε : ℝ) Khat E - optSampleDualObj (ε : ℝ) K E| +
        |optSampleDualObj (ε : ℝ) K E - W_lit| := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_mrbcdTrajWeight hI hJ hE, one_mul]
    _ ≤ ((I * J : ℕ) : ℝ) *
          ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) +
        ((ε : ℝ) / k_min) *
          kernelApproxBound G (Fintype.card (SrcIdx N)) (Fintype.card (TgtIdx M)) P δ +
        protocolErrorConst B ε m₀ * σ := by
        linarith [hL1, hKern, hT1]

/-- **Theorem 3 (`thm:error-bound`, simplified asymptotic form `eq:expect-error-bound`,
`main.tex:979, 1278`)**:
under the hypotheses of `thm_error_bound_explicit` together with the regime
`log(2 (N_tot + M_tot) / δ) ≤ P` (under which the `O(log / P)` term in `kernelApproxBound` is
dominated by `O(√((1 / P) log))`), with probability at least `1 - δ`,
`𝔼 |F_ε(z̄^t; K̂(ω), E) - W_ε^{lit}(μ, γ)|`
`  ≤ C₁ (I J / √t) + C₂ (N_tot + M_tot) √((1 / P) log(2 (N_tot + M_tot) / δ)) + C₃ σ`
with explicit constants `C₁, C₂, C₃` independent of `t, P, δ`. -/
theorem thm_error_bound {I J L t P : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t) (hP : 0 < P)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {c : SrcIdx N × TgtIdx M → ℝ≥0∞} {B ε : ℝ≥0} (hcB : ∀ z, c z ≤ B) (hε : ε ≠ 0)
    {p : Fin I → ℝ} {q : Fin J → ℝ} {E : Fin I → Fin J → ℝ}
    (hp : IsPosSimplex p) (hq : IsPosSimplex q) (hE : IsCommProtocol E)
    {m₀ σ : ℝ} (hm₀ : 0 < m₀) (hm₀_le : ∀ i j, m₀ ≤ p i * q j) (hσ : protocolMismatch E p q ≤ σ)
    {g : ℝ → ℝ → ℝ → ℝ} {G k_min δ : ℝ} (hG : 0 ≤ G) (hkmin : 0 < k_min)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hP_log : Real.log (2 * ((Fintype.card (SrcIdx N) + Fintype.card (TgtIdx M) : ℕ) : ℝ) / δ) ≤
      (P : ℝ))
    {x : SrcIdx N → F} {y : TgtIdx M → F} (hx : ∀ a, x a ≠ 0) (hy : ∀ b, y b ≠ 0)
    (hlip : ∀ a b φ₁ φ₂, |g φ₁ ‖x a‖ ‖y b‖ - g φ₂ ‖x a‖ ‖y b‖| ≤ G * |φ₁ - φ₂|)
    (hg_gibbs : ∀ a b, gipKernel g (x a) (y b) = Real.exp (-(c (a, b)).toReal / (ε : ℝ)))
    (hg_lo : ∀ a b φ, 0 ≤ φ → k_min ≤ g φ ‖x a‖ ‖y b‖)
    {C : Set (DualSpace N M)} (hC : Convex ℝ C) {proj : DualSpace N M → DualSpace N M}
    (hProj : IsPythagoreanProjection C proj) {z₀ : DualSpace N M} (hz₀ : z₀ ∈ C)
    {R₀ R L_F : ℝ} (hL_F : 0 ≤ L_F)
    (hOpt_in : ∀ ω : Fin P → F, ∃ zstar ∈ C,
      ‖z₀ - zstar‖ ≤ R₀ ∧
      (∀ z : DualSpace N M,
        dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E z ≤
          dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E zstar) ∧
      optSampleDualObj (ε : ℝ) (approxKernelMatrix g ω x y) E =
        dualObj (ε : ℝ) (approxKernelMatrix g ω x y) E zstar)
    (hGrad_bd : ∀ (ω : Fin P → F), ∀ z ∈ C, ∀ ξ : MRBCDStep I J L,
      ‖mrbcdStochGrad N M (ε : ℝ) (approxKernelMatrix g ω x y) z ξ‖ ≤ (L : ℝ) * R) :
    let η : ℕ → ℝ := fun _ ↦ 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + L_F))
    let N_tot := Fintype.card (SrcIdx N)
    let M_tot := Fintype.card (TgtIdx M)
    let C₁ := (1 + L_F) * R₀ ^ 2 + R ^ 2
    let C₂ := ((ε : ℝ) / k_min) * G * (Real.sqrt (32 * Real.pi ^ 2) + 8 * Real.pi / 3)
    let C₃ := protocolErrorConst B ε m₀
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F |
        mrbcdExpectedError (L := L) (t := t) hI hJ proj η (ε : ℝ)
            (approxKernelMatrix g ω x y) E z₀ (empLiteralEOT c ε p q) ≤
          C₁ * (((I * J : ℕ) : ℝ) / Real.sqrt (t : ℝ)) +
          C₂ * ((N_tot + M_tot : ℕ) : ℝ) *
            Real.sqrt ((1 / (P : ℝ)) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)) +
          C₃ * σ} := by
  intro η N_tot M_tot C₁ C₂ C₃
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  have htpos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hsqt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr htpos
  have hsqt1 : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := by
    have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (t : ℝ) := Real.sqrt_le_sqrt ht1
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP
  have hNM_pos : 0 < N_tot + M_tot := by
    have h1 : 0 < N_tot := Fintype.card_pos_iff.mpr ⟨⟨⟨0, hI⟩, ⟨0, hN ⟨0, hI⟩⟩⟩⟩
    omega
  have hNM1 : (1 : ℝ) ≤ ((N_tot + M_tot : ℕ) : ℝ) := by exact_mod_cast hNM_pos
  have hlog_nn : 0 ≤ Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
  have hterm1 : ((I * J : ℕ) : ℝ) *
      ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) ≤
      C₁ * (((I * J : ℕ) : ℝ) / Real.sqrt (t : ℝ)) := by
    have hsq : Real.sqrt (t : ℝ) ^ 2 = (t : ℝ) := Real.sq_sqrt htpos.le
    have hnum : (Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2 ≤
        C₁ * Real.sqrt (t : ℝ) := by
      dsimp only [C₁]
      have hdiff_nn : 0 ≤ L_F * R₀ ^ 2 * (Real.sqrt (t : ℝ) - 1) :=
        mul_nonneg (mul_nonneg hL_F (sq_nonneg R₀)) (by linarith)
      linarith
    have hIJnn : (0 : ℝ) ≤ ((I * J : ℕ) : ℝ) := Nat.cast_nonneg _
    have hdiv : ((I * J : ℕ) : ℝ) *
        ((Real.sqrt (t : ℝ) + L_F) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) ≤
        ((I * J : ℕ) : ℝ) * (C₁ * Real.sqrt (t : ℝ)) / (t : ℝ) := by
      gcongr
    have heq : ((I * J : ℕ) : ℝ) * (C₁ * Real.sqrt (t : ℝ)) / (t : ℝ) =
        C₁ * (((I * J : ℕ) : ℝ) / Real.sqrt (t : ℝ)) := by
      field_simp [htpos.ne', hsqt.ne']
      rw [hsq]
    linarith
  have hterm2 : ((ε : ℝ) / k_min) * kernelApproxBound G N_tot M_tot P δ ≤
      C₂ * ((N_tot + M_tot : ℕ) : ℝ) *
        Real.sqrt ((1 / (P : ℝ)) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)) := by
    set u : ℝ := (1 / (P : ℝ)) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)
    have hu_nn : 0 ≤ u := by positivity
    have hu_le1 : u ≤ 1 := by
      dsimp only [u]
      rw [one_div, inv_mul_eq_div, div_le_one hPpos]
      exact hP_log
    have hsqrt_u_le1 : Real.sqrt u ≤ 1 := by
      calc Real.sqrt u ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hu_le1
        _ = 1 := Real.sqrt_one
    have hu_le_sqrt : u ≤ Real.sqrt u := by
      calc u = Real.sqrt u * Real.sqrt u := (Real.mul_self_sqrt hu_nn).symm
        _ ≤ Real.sqrt u * 1 := mul_le_mul_of_nonneg_left hsqrt_u_le1 (Real.sqrt_nonneg u)
        _ = Real.sqrt u := mul_one _
    have hpart1 : Real.sqrt ((32 * Real.pi ^ 2 / (P : ℝ)) *
        Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)) =
        Real.sqrt (32 * Real.pi ^ 2) * Real.sqrt u := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 32 * Real.pi ^ 2)]
      congr 1
      dsimp only [u]
      ring
    have hpart2 : (8 * Real.pi / (3 * (P : ℝ))) *
        Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ) ≤
        (8 * Real.pi / 3) * Real.sqrt u := by
      have heq : (8 * Real.pi / (3 * (P : ℝ))) *
          Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ) = (8 * Real.pi / 3) * u := by
        dsimp only [u]
        ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hu_le_sqrt (by positivity)
    rw [kernelApproxBound_eq, hpart1]
    have hfac : 0 ≤ ((ε : ℝ) / k_min) * (G * ((N_tot + M_tot : ℕ) : ℝ)) := by positivity
    have hsum : Real.sqrt (32 * Real.pi ^ 2) * Real.sqrt u +
        (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ) ≤
        (Real.sqrt (32 * Real.pi ^ 2) + 8 * Real.pi / 3) * Real.sqrt u := by
      linarith
    calc ((ε : ℝ) / k_min) * (G * ((N_tot + M_tot : ℕ) : ℝ) *
          (Real.sqrt (32 * Real.pi ^ 2) * Real.sqrt u +
            (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)))
        = (((ε : ℝ) / k_min) * (G * ((N_tot + M_tot : ℕ) : ℝ))) *
            (Real.sqrt (32 * Real.pi ^ 2) * Real.sqrt u +
              (8 * Real.pi / (3 * (P : ℝ))) * Real.log (2 * ((N_tot + M_tot : ℕ) : ℝ) / δ)) := by
          ring
      _ ≤ (((ε : ℝ) / k_min) * (G * ((N_tot + M_tot : ℕ) : ℝ))) *
            ((Real.sqrt (32 * Real.pi ^ 2) + 8 * Real.pi / 3) * Real.sqrt u) :=
          mul_le_mul_of_nonneg_left hsum hfac
      _ = C₂ * ((N_tot + M_tot : ℕ) : ℝ) * Real.sqrt u := by
          dsimp only [C₂]
          ring
  have hexp := thm_error_bound_explicit hI hJ hL ht hP hN hM hcB hε hp hq hE hm₀ hm₀_le hσ
    hG hkmin hδ0 hδ1 hx hy hlip hg_gibbs hg_lo hC hProj hz₀ hL_F hOpt_in hGrad_bd
  refine hexp.trans (measureReal_mono fun ω hω ↦ ?_)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [hω, hterm1, hterm2]

/-! ### Self-contained Euclidean end-to-end instantiation and non-vacuity -/

/-- **Self-contained Euclidean end-to-end instantiation of Theorem 3 (`thm:error-bound`)**:
for nonzero bounded data vectors `‖x_a‖, ‖y_b‖ ≤ R_data`, squared Euclidean cost
`c(a, b) = ‖x_a - y_b‖²`, the Euclidean Gibbs GIP kernel `euclideanGibbsG ε`, positive storage
protocol `p_i q_j ≥ m₀ > 0`, and positive communication protocol `E_{ij} ≥ m_E > 0`, this theorem
automatically constructs the compact box `dualBox B₀`, clamping projection `dualBoxProj B₀`,
and every constant (`B`, `k_min`, `G`, `R₀`, `R`) with zero unverified side hypotheses. -/
theorem thm_error_bound_euclidean {I J L t P : ℕ} {N : Fin I → ℕ} {M : Fin J → ℕ}
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (hI : 0 < I) (hJ : 0 < J) (hL : 0 < L) (ht : 0 < t) (hP : 0 < P)
    (hN : ∀ i, 0 < N i) (hM : ∀ j, 0 < M j)
    {ε : ℝ≥0} (hε : ε ≠ 0) {R_data m₀ m_E σ δ : ℝ}
    (hm₀ : 0 < m₀) (hmE : 0 < m_E) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {p : Fin I → ℝ} {q : Fin J → ℝ} {E : Fin I → Fin J → ℝ}
    (hp : IsPosSimplex p) (hq : IsPosSimplex q) (hE : IsCommProtocol E)
    (hm₀_le : ∀ i j, m₀ ≤ p i * q j) (hE_lo : ∀ i j, m_E ≤ E i j)
    (hσ : protocolMismatch E p q ≤ σ)
    {x : SrcIdx N → F} {y : TgtIdx M → F}
    (hx : ∀ a, x a ≠ 0) (hy : ∀ b, y b ≠ 0)
    (hx_bd : ∀ a, ‖x a‖ ≤ R_data) (hy_bd : ∀ b, ‖y b‖ ≤ R_data) :
    let c : SrcIdx N × TgtIdx M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖x z.1 - y z.2‖ ^ 2)
    let B : ℝ := (2 * R_data) ^ 2
    let k_min : ℝ := Real.exp (-B / (ε : ℝ))
    let G : ℝ := 2 * R_data ^ 2 / (ε : ℝ)
    let B₀ : ℝ := (ε : ℝ) * (|Real.log (m_E * k_min)| + |Real.log (1 / m_E ^ 2)|)
    let R₀ : ℝ := B₀ * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ)
    let R : ℝ := Real.sqrt 2 * (1 + Real.exp (2 * B₀ / (ε : ℝ)))
    let η : ℕ → ℝ := fun _ ↦ 1 / ((L : ℝ) * (Real.sqrt (t : ℝ) + 1))
    1 - δ ≤ (Measure.pi fun _ : Fin P ↦ stdGaussian F).real
      {ω : Fin P → F |
        mrbcdExpectedError (L := L) (t := t) hI hJ (dualBoxProj B₀) η (ε : ℝ)
            (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) E 0 (empLiteralEOT c ε p q) ≤
          ((I * J : ℕ) : ℝ) *
            ((Real.sqrt (t : ℝ) + 1) * R₀ ^ 2 + Real.sqrt (t : ℝ) * R ^ 2) / (t : ℝ) +
          ((ε : ℝ) / k_min) *
            kernelApproxBound G (Fintype.card (SrcIdx N)) (Fintype.card (TgtIdx M)) P δ +
          protocolErrorConst B ε m₀ * σ} := by
  intro c B k_min G B₀ R₀ R η
  have hεpos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hε)
  let Bnn : ℝ≥0 := ⟨B, sq_nonneg _⟩
  have hBnn_coe : (Bnn : ℝ) = B := rfl
  have hcB : ∀ z : SrcIdx N × TgtIdx M, c z ≤ (Bnn : ℝ≥0∞) := fun z ↦ by
    have hnorm : ‖x z.1 - y z.2‖ ≤ 2 * R_data :=
      (norm_sub_le (x z.1) (y z.2)).trans (by linarith [hx_bd z.1, hy_bd z.2])
    have hsq : ‖x z.1 - y z.2‖ ^ 2 ≤ B :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    calc c z = ENNReal.ofReal (‖x z.1 - y z.2‖ ^ 2) := rfl
      _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hsq
      _ = (Bnn : ℝ≥0∞) := by rw [← hBnn_coe, ENNReal.ofReal_coe_nnreal]
  have hG_nn : 0 ≤ G := by positivity
  have hkmin_pos : 0 < k_min := Real.exp_pos _
  have hB₀_nn : 0 ≤ B₀ := by positivity
  have hlip : ∀ a b φ₁ φ₂,
      |euclideanGibbsG (ε : ℝ) φ₁ ‖x a‖ ‖y b‖ - euclideanGibbsG (ε : ℝ) φ₂ ‖x a‖ ‖y b‖| ≤
        G * |φ₁ - φ₂| := fun a b φ₁ φ₂ ↦
    euclideanGibbsG_lipschitz hεpos (norm_nonneg _) (norm_nonneg _) (hx_bd a) (hy_bd b) φ₁ φ₂
  have hg_gibbs : ∀ a b, gipKernel (euclideanGibbsG (ε : ℝ)) (x a) (y b) =
      Real.exp (-(c (a, b)).toReal / (ε : ℝ)) := fun a b ↦ by
    rw [gipKernel_euclideanGibbsG]
    congr 1
    simp only [c, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hg_lo : ∀ a b φ, 0 ≤ φ → k_min ≤ euclideanGibbsG (ε : ℝ) φ ‖x a‖ ‖y b‖ := fun a b φ _ ↦ by
    have hadd : (‖x a‖ + ‖y b‖) ^ 2 ≤ B :=
      pow_le_pow_left₀ (by positivity) (by linarith [hx_bd a, hy_bd b]) 2
    have hexp_le : k_min ≤ Real.exp (-((‖x a‖ + ‖y b‖) ^ 2) / (ε : ℝ)) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hadd) hεpos.le)
    exact hexp_le.trans (exp_neg_add_sq_le_euclideanGibbsG hεpos (norm_nonneg _) (norm_nonneg _) φ)
  have hg_hi : ∀ a b φ, euclideanGibbsG (ε : ℝ) φ ‖x a‖ ‖y b‖ ≤ 1 := fun a b φ ↦
    euclideanGibbsG_le_one hεpos (norm_nonneg _) (norm_nonneg _) φ
  have hOpt_in : ∀ ω : Fin P → F, ∃ zstar ∈ dualBox B₀,
      ‖(0 : DualSpace N M) - zstar‖ ≤ R₀ ∧
      (∀ z : DualSpace N M,
        dualObj (ε : ℝ) (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) E z ≤
          dualObj (ε : ℝ) (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) E zstar) ∧
      optSampleDualObj (ε : ℝ) (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) E =
        dualObj (ε : ℝ) (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) E zstar := by
    intro ω
    obtain ⟨zstar, hzstar_box, hzstar_opt, hzstar_sup⟩ :=
      exists_optSampleDualObj_in_dualBox hI hJ hεpos hmE hkmin_pos hE hE_lo hN hM
        (K := approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y)
        (fun a b ↦ by
          simp only [approxKernelMatrix_apply, approxKernel_apply]
          exact hg_lo a b _ (approxAngle_nonneg ω (x a) (y b)))
        (fun a b ↦ by
          simp only [approxKernelMatrix_apply, approxKernel_apply]
          exact hg_hi a b _)
    refine ⟨zstar, hzstar_box, ?_, hzstar_opt, hzstar_sup⟩
    rw [zero_sub, norm_neg]
    exact norm_le_of_mem_dualBox hB₀_nn hzstar_box
  have hGrad_bd : ∀ (ω : Fin P → F), ∀ z ∈ dualBox B₀, ∀ ξ : MRBCDStep I J L,
      ‖mrbcdStochGrad N M (ε : ℝ) (approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) z ξ‖ ≤
        (L : ℝ) * R := by
    intro ω z hz ξ
    have h := norm_mrbcdStochGrad_le_on_dualBox hN hM hεpos
      (K := approxKernelMatrix (euclideanGibbsG (ε : ℝ)) ω x y) (B := B₀) (k_max := 1)
      (fun a b ↦ by
        simp only [approxKernelMatrix_apply, approxKernel_apply]
        exact (hkmin_pos.trans_le (hg_lo a b _ (approxAngle_nonneg ω (x a) (y b)))).le)
      (fun a b ↦ by
        simp only [approxKernelMatrix_apply, approxKernel_apply]
        exact hg_hi a b _) hz ξ
    simpa only [mul_one] using h
  simpa only [hBnn_coe] using thm_error_bound_explicit hI hJ hL ht hP hN hM hcB hε hp hq hE
    hm₀ hm₀_le hσ hG_nn hkmin_pos hδ0 hδ1 hx hy hlip hg_gibbs hg_lo
    (convex_dualBox B₀) (isPythagoreanProjection_dualBoxProj hB₀_nn) (zero_mem_dualBox hB₀_nn)
    zero_le_one hOpt_in hGrad_bd

/-- Non-degenerate 2-source, 2-target agent witness in `EuclideanSpace ℝ (Fin 2)` satisfying every
hypothesis of Theorem 3 (`thm_error_bound_euclidean`) simultaneously. -/
theorem thm_error_bound_nonvacuity :
    let N : Fin 2 → ℕ := fun _ ↦ 1
    let M : Fin 2 → ℕ := fun _ ↦ 1
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let q : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let E : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 3 / 10 else 2 / 10
    ∃ (x : SrcIdx N → EuclideanSpace ℝ (Fin 2)) (y : TgtIdx M → EuclideanSpace ℝ (Fin 2))
      (B₀ R₀ R : ℝ),
      0 < B₀ ∧ 0 < R ∧
      0 < protocolMismatch E p q ∧
      x ⟨0, ⟨0, by norm_num⟩⟩ ≠ x ⟨1, ⟨0, by norm_num⟩⟩ ∧
      y ⟨0, ⟨0, by norm_num⟩⟩ ≠ y ⟨1, ⟨0, by norm_num⟩⟩ ∧
      let c : SrcIdx N × TgtIdx M → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖x z.1 - y z.2‖ ^ 2)
      let η : ℕ → ℝ := fun _ ↦ 1 / (1 * (Real.sqrt 4 + 1))
      1 - (1 / 10 : ℝ) ≤
        (Measure.pi fun _ : Fin 10 ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))).real
          {ω |
            mrbcdExpectedError (L := 1) (t := 4) (by norm_num) (by norm_num) (dualBoxProj B₀) η 1
                (approxKernelMatrix (euclideanGibbsG 1) ω x y) E 0 (empLiteralEOT c 1 p q) ≤
              ((2 * 2 : ℕ) : ℝ) * ((Real.sqrt 4 + 1) * R₀ ^ 2 + Real.sqrt 4 * R ^ 2) / 4 +
              (1 / Real.exp (-8 / 1)) * kernelApproxBound 4 2 2 10 (1 / 10) +
              protocolErrorConst 8 1 (1 / 4) * (1 / 5)} := by
  intro N M p q E
  let x : SrcIdx N → EuclideanSpace ℝ (Fin 2) := fun a ↦
    WithLp.toLp 2 (if a.1 = 0 then ![1, 0] else ![1, 1])
  let y : TgtIdx M → EuclideanSpace ℝ (Fin 2) := fun b ↦
    WithLp.toLp 2 (if b.1 = 0 then ![0, 1] else ![-1, 1])
  have hp : IsPosSimplex p := ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  have hq : IsPosSimplex q := ⟨fun _ ↦ by norm_num [q], by simp [q]⟩
  have hE : IsCommProtocol E := ⟨fun i j ↦ by dsimp only [E]; split_ifs <;> norm_num, by
    simp [E, Fin.sum_univ_two]; norm_num⟩
  have hσ_eq : protocolMismatch E p q = 1 / 5 := by
    rw [protocolMismatch_eq]
    simp [E, p, q, Fin.sum_univ_two]
    norm_num
  have hxne : x ⟨0, ⟨0, by norm_num⟩⟩ ≠ x ⟨1, ⟨0, by norm_num⟩⟩ := by
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    norm_num [x] at h1
  have hyne : y ⟨0, ⟨0, by norm_num⟩⟩ ≠ y ⟨1, ⟨0, by norm_num⟩⟩ := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [y] at h0
  have hx0 : ∀ a, x a ≠ 0 := by
    intro ⟨i, n⟩ h
    fin_cases i
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num [x] at h0
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      norm_num [x] at h0
  have hy0 : ∀ b, y b ≠ 0 := by
    intro ⟨j, m⟩ h
    fin_cases j
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num [y] at h1
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      norm_num [y] at h1
  have hx_bd : ∀ a, ‖x a‖ ≤ Real.sqrt 2 := by
    intro ⟨i, n⟩
    rw [EuclideanSpace.norm_eq]
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, x]
      norm_num
  have hy_bd : ∀ b, ‖y b‖ ≤ Real.sqrt 2 := by
    intro ⟨j, m⟩
    rw [EuclideanSpace.norm_eq]
    fin_cases j <;>
    · simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, y]
      norm_num
  have hB8 : (2 * Real.sqrt 2) ^ 2 = 8 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hG4 : 2 * (Real.sqrt 2) ^ 2 / (1 : ℝ) = 4 := by
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have hcardN : Fintype.card (SrcIdx N) = 2 := by simp [N]
  have hcardM : Fintype.card (TgtIdx M) = 2 := by simp [M]
  let B₀ : ℝ := |Real.log ((2 / 10 : ℝ) * Real.exp (-8 / 1))| +
    |Real.log ((1 : ℝ) / (2 / 10) ^ 2)|
  let R₀ : ℝ := B₀ * Real.sqrt (Fintype.card (SrcIdx N ⊕ TgtIdx M) : ℝ)
  let R : ℝ := Real.sqrt 2 * (1 + Real.exp (2 * B₀ / 1))
  have hB₀_pos : 0 < B₀ := by
    have hlog_pos : 0 < Real.log ((1 : ℝ) / (2 / 10) ^ 2) := Real.log_pos (by norm_num)
    have h1 : 0 ≤ |Real.log ((2 / 10 : ℝ) * Real.exp (-8 / 1))| := abs_nonneg _
    have h2 : 0 < |Real.log ((1 : ℝ) / (2 / 10) ^ 2)| := abs_pos.mpr hlog_pos.ne'
    dsimp only [B₀]
    linarith
  have hR_pos : 0 < R := by positivity
  have hmain := thm_error_bound_euclidean (I := 2) (J := 2) (L := 1) (t := 4) (P := 10)
    (N := N) (M := M) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by norm_num [N]) (fun _ ↦ by norm_num [M]) (ε := 1) one_ne_zero
    (R_data := Real.sqrt 2) (m₀ := 1 / 4) (m_E := 2 / 10) (σ := 1 / 5) (δ := 1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hp hq hE (fun _ _ ↦ by norm_num [p, q])
    (fun i j ↦ by dsimp only [E]; split_ifs <;> norm_num)
    (by rw [hσ_eq]) hx0 hy0 hx_bd hy_bd
  refine ⟨x, y, B₀, R₀, R, hB₀_pos, hR_pos, by rw [hσ_eq]; norm_num, hxne, hyne, ?_⟩
  simpa only [hB8, hG4, hcardN, hcardM, NNReal.coe_one, Nat.cast_one, Nat.cast_ofNat,
    one_mul, B₀, R₀, R] using hmain

end

end

end Papers.arxiv_2301_12065
