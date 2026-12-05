module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dang Qua Nguyen, Taejoon Kim, "On the Stability of Approximate Message Passing with Independent
Measurement Ensembles", arXiv:2305.08754 (v4), https://arxiv.org/abs/2305.08754. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2305_08754/README.md. -/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_08754.EmpiricalStatistics
public import Papers.arxiv_2305_08754.LindebergMomentBounds
public import Papers.arxiv_2305_08754.TriangularArraySLLN
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Moments

/-! # Independent Measurement Ensembles and Matrix-Vector Asymptotic Gaussianity for AMP
Formalization of the independent measurement ensemble $\mathcal{I}$, Gaussian/Rademacher/mixed
witnesses, rescaled transpose invariance, Pareto counterexample, coordinatewise and empirical-law
Gaussian weak convergence for $\mathbf{A}\mathbf{v}$ and $\mathbf{A}^{\mathsf{T}}\mathbf{m}$, and
Rosenthal + SLLN almost sure quadratic-norm convergence (`arXiv:2305.08754v4`), proved under
standard Lean axioms.
## Main declarations and source correspondence
* `IsIndependentEntriesMatrix`, `IsIndependentMeasurementMatrix`–
  `isIndependentMeasurementMatrix_transpose_scaled`: Sec. III.A.2
  (`MainResult.tex` ll. 51–56).
* `exists_probMeasure_mean_zero_var_one_not_integrable_rpow`: Sec. III.B, Prop. 4 (ll. 69–77).
* `exists_independentEntries_not_tendsto_empiricalLaw_mulVec`,
  `tendsto_probabilityMeasure_mulVec_entry`, `tendsto_probabilityMeasure_empiricalLaw_mulVec`,
  `ae_tendsto_vecInner_mulVec_self`, `tendsto_probabilityMeasure_empiricalLaw_transpose_mulVec`,
  `ae_tendsto_vecInner_transpose_mulVec_self`: Sec. III.B, Prop. 5 (ll. 80–90),
  App. E, Sec. IV Step 2c, & App. H Step 4c. -/

@[expose] public section

namespace Papers.arxiv_2305_08754

open Filter MeasureTheory ProbabilityTheory Real Set
open TauCeti.Probability (rademacherMeasure integral_rademacherMeasure
  integrable_rademacherMeasure integral_id_rademacherMeasure
  integral_sq_gaussianReal integral_withDensity_ofReal)
open scoped ENNReal Matrix NNReal Topology

/-! ### Part A: Independent Measurement Ensemble, Witnesses, and Pareto Counterexample -/

/-- A random matrix `A` satisfies the literal Section III.A.2
independent-entries assumption if its entries are integrable and square-integrable, mutually
independent, have zero mean, and have variance $n^{-1}$ (without a uniform higher-moment
bound). -/
def IsIndependentEntriesMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (A : Ω → Matrix (Fin n) (Fin N) ℝ) : Prop :=
  (∀ i j, Integrable (fun ω ↦ A ω i j) P) ∧
  (∀ i j, Integrable (fun ω ↦ (A ω i j) ^ 2) P) ∧
  iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
  (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹)

/-- Defining formula for `IsIndependentEntriesMatrix`. -/
theorem isIndependentEntriesMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (A : Ω → Matrix (Fin n) (Fin N) ℝ) :
    IsIndependentEntriesMatrix P A =
      ((∀ i j, Integrable (fun ω ↦ A ω i j) P) ∧
      (∀ i j, Integrable (fun ω ↦ (A ω i j) ^ 2) P) ∧
      iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
      (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹)) := rfl

/-- Unfolding equivalence for `IsIndependentEntriesMatrix`. -/
@[simp, grind =]
theorem isIndependentEntriesMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {A : Ω → Matrix (Fin n) (Fin N) ℝ} :
    IsIndependentEntriesMatrix P A ↔
      (∀ i j, Integrable (fun ω ↦ A ω i j) P) ∧
      (∀ i j, Integrable (fun ω ↦ (A ω i j) ^ 2) P) ∧
      iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
      (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹) := Iff.rfl

/-- A random matrix `A` belongs to the repaired independent measurement ensemble `(α, M)` if its
entries are a.e. strongly measurable and mutually independent with mean `0`, variance $n^{-1}$, and
uniformly bounded $(2+2\alpha)$-th absolute moment $\le M \, n^{-(1+\alpha)}$. -/
def IsIndependentMeasurementMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (α M : ℝ) (A : Ω → Matrix (Fin n) (Fin N) ℝ) : Prop :=
  (∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) P) ∧
  iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
  (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹) ∧
  (∀ i j, Integrable (fun ω ↦ |A ω i j| ^ (2 + 2 * α)) P ∧
    ∫ ω, |A ω i j| ^ (2 + 2 * α) ∂P ≤ M * (n : ℝ) ^ (-(1 + α)))

/-- Defining formula for `IsIndependentMeasurementMatrix`. -/
theorem isIndependentMeasurementMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (α M : ℝ) (A : Ω → Matrix (Fin n) (Fin N) ℝ) :
    IsIndependentMeasurementMatrix P α M A =
      ((∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) P) ∧
      iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
      (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹) ∧
      (∀ i j, Integrable (fun ω ↦ |A ω i j| ^ (2 + 2 * α)) P ∧
        ∫ ω, |A ω i j| ^ (2 + 2 * α) ∂P ≤ M * (n : ℝ) ^ (-(1 + α)))) := rfl

/-- Unfolding equivalence for `IsIndependentMeasurementMatrix`. -/
@[simp, grind =]
theorem isIndependentMeasurementMatrix_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n N : ℕ} {α M : ℝ} {A : Ω → Matrix (Fin n) (Fin N) ℝ} :
    IsIndependentMeasurementMatrix P α M A ↔
      (∀ i j, AEStronglyMeasurable (fun ω ↦ A ω i j) P) ∧
      iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ A ω p.1 p.2) P ∧
      (∀ i j, ∫ ω, A ω i j ∂P = 0) ∧ (∀ i j, ∫ ω, (A ω i j) ^ 2 ∂P = (n : ℝ)⁻¹) ∧
      (∀ i j, Integrable (fun ω ↦ |A ω i j| ^ (2 + 2 * α)) P ∧
        ∫ ω, |A ω i j| ^ (2 + 2 * α) ∂P ≤ M * (n : ℝ) ^ (-(1 + α))) := Iff.rfl

/-- Every `IsIndependentMeasurementMatrix` with `0 ≤ α` over a finite measure space satisfies
`IsIndependentEntriesMatrix` (`Section~\ref{definitionA}`). -/
theorem IsIndependentMeasurementMatrix.to_isIndependentEntriesMatrix
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n N : ℕ} {α M : ℝ} (hα : 0 ≤ α) {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) :
    IsIndependentEntriesMatrix P A := by
  have hint1 (i : Fin n) (j : Fin N) : Integrable (fun ω ↦ A ω i j) P := by
    have h1 := integrable_norm_rpow_of_le (hA.1 i j) zero_le_one (by linarith : (0 : ℝ) ≤ 2 + 2 * α)
      (by linarith : (1 : ℝ) ≤ 2 + 2 * α) (by simpa [Real.norm_eq_abs] using (hA.2.2.2.2 i j).1)
    exact (integrable_norm_iff (hA.1 i j)).mp (by simpa [Real.norm_eq_abs] using h1)
  have hint2 (i : Fin n) (j : Fin N) : Integrable (fun ω ↦ (A ω i j) ^ 2) P := by
    have h2 := integrable_norm_rpow_of_le (hA.1 i j) (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith : (0 : ℝ) ≤ 2 + 2 * α) (by linarith : (2 : ℝ) ≤ 2 + 2 * α)
      (by simpa [Real.norm_eq_abs] using (hA.2.2.2.2 i j).1)
    exact (integrable_norm_iff ((hA.1 i j).pow 2)).mp <|
      h2.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])
  exact ⟨hint1, hint2, hA.2.1, hA.2.2.1, hA.2.2.2.1⟩

/-- Rescaling independent zero-mean unit-variance entries by `(Real.sqrt n)⁻¹` (`1 ≤ n`) yields an
independent measurement matrix. -/
theorem isIndependentMeasurementMatrix_of_scaled {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {n N : ℕ} (hn : 1 ≤ n) {α M : ℝ} (B : Ω → Matrix (Fin n) (Fin N) ℝ)
    (hmeas : ∀ i j, AEStronglyMeasurable (fun ω ↦ B ω i j) P)
    (hindep : iIndepFun (fun p : Fin n × Fin N ↦ fun ω ↦ B ω p.1 p.2) P)
    (hmean : ∀ i j, ∫ ω, B ω i j ∂P = 0) (hvar : ∀ i j, ∫ ω, (B ω i j) ^ 2 ∂P = 1)
    (hmom : ∀ i j, Integrable (fun ω ↦ |B ω i j| ^ (2 + 2 * α)) P ∧
      ∫ ω, |B ω i j| ^ (2 + 2 * α) ∂P ≤ M) :
    IsIndependentMeasurementMatrix P α M (fun ω i j ↦ (Real.sqrt n)⁻¹ * B ω i j) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun i j ↦ (hmeas i j).const_mul _, hindep.comp (fun _ x ↦ (√n)⁻¹ * x)
    (fun _ ↦ by fun_prop), fun i j ↦ by rw [integral_const_mul, hmean i j, mul_zero],
    fun i j ↦ by rw [show (fun ω ↦ ((√n)⁻¹ * B ω i j) ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * (B ω i j) ^ 2
      by ext; rw [mul_pow, inv_pow, sq_sqrt hn0.le], integral_const_mul, hvar i j, mul_one],
    fun i j ↦ ⟨(integrable_rpow_abs_inv_sqrt_mul_iff hn (fun ω ↦ B ω i j) α).mpr (hmom i j).1,
      (integral_rpow_abs_inv_sqrt_mul_eq P hn (fun ω ↦ B ω i j) α).symm ▸
        mul_le_mul_of_nonneg_right (hmom i j).2 (by positivity)⟩⟩

private lemma integrable_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ} (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) P) :
    Integrable (fun ω ↦ |f ω| ^ p) P := by
  simpa only [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

private lemma isIndependentMeasurementMatrix_of_pi {n N : ℕ} (hn : 1 ≤ n) {α M : ℝ}
    (μ : Fin n × Fin N → Measure ℝ) [∀ p, IsProbabilityMeasure (μ p)]
    (hmean : ∀ p, ∫ x, x ∂(μ p) = 0) (hvar : ∀ p, ∫ x, x ^ 2 ∂(μ p) = 1)
    (hmom : ∀ p, Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * α)) (μ p) ∧
      ∫ x : ℝ, |x| ^ (2 + 2 * α) ∂(μ p) ≤ M) :
    IsIndependentMeasurementMatrix (Measure.pi μ) α M (fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)) :=
  have hint (p) (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (μ p)) :
      ∫ ω, f (ω p) ∂(Measure.pi μ) = ∫ x, f x ∂(μ p) := by
    have hmp := measurePreserving_eval μ p
    rw [← hmp.map_eq, integral_map (measurable_pi_apply p).aemeasurable (hmp.map_eq.symm ▸ hf)]
  isIndependentMeasurementMatrix_of_scaled (Measure.pi μ) hn (fun ω i j ↦ ω (i, j))
    (fun _ _ ↦ (measurable_pi_apply _).aestronglyMeasurable) (iIndepFun_pi (X := fun _ x ↦ x)
      fun _ ↦ aemeasurable_id) (fun i j ↦ (hint (i, j) _ aestronglyMeasurable_id).trans (hmean _))
    (fun i j ↦ (hint (i, j) _ (by fun_prop)).trans (hvar _)) (fun i j ↦
      ⟨(measurePreserving_eval μ (i, j)).integrable_comp_of_integrable (hmom _).1,
        (hint (i, j) _ (hmom _).1.aestronglyMeasurable).le.trans (hmom _).2⟩)

/-- Standard Gaussian product ensemble witness (`1 ≤ n`, `0 < α`). -/
theorem isIndependentMeasurementMatrix_gaussian {n N : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    IsIndependentMeasurementMatrix (Measure.pi (fun _ : Fin n × Fin N ↦ gaussianReal 0 1)) α
      (∫ x : ℝ, |x| ^ (2 + 2 * α) ∂gaussianReal 0 1) (fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)) :=
  isIndependentMeasurementMatrix_of_pi hn _ (fun _ ↦ integral_id_gaussianReal)
    (fun _ ↦ by simpa using integral_sq_gaussianReal 0 1) (fun _ ↦ ⟨integrable_rpow_of_memLp
      (by linarith) (memLp_id_gaussianReal' (μ := 0) (v := 1) _ ENNReal.ofReal_ne_top), le_rfl⟩)

/-- Rademacher product ensemble witness (`1 ≤ n`). -/
theorem isIndependentMeasurementMatrix_rademacher {n N : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    IsIndependentMeasurementMatrix (Measure.pi (fun _ : Fin n × Fin N ↦ rademacherMeasure)) α 1
      (fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)) :=
  isIndependentMeasurementMatrix_of_pi hn _ (fun _ ↦ integral_id_rademacherMeasure) (fun _ ↦ by
    simp) (fun _ ↦ ⟨integrable_rademacherMeasure _, by rw [integral_rademacherMeasure]; norm_num⟩)

/-- Non-i.i.d. mixed ensemble witness with alternating Rademacher and Gaussian rows. -/
theorem isIndependentMeasurementMatrix_mixed {n N : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    IsIndependentMeasurementMatrix (Measure.pi (fun p : Fin n × Fin N ↦
        if p.1.val % 2 = 0 then rademacherMeasure else gaussianReal 0 1))
      α (max 1 (∫ x : ℝ, |x| ^ (2 + 2 * α) ∂gaussianReal 0 1))
      (fun ω i j ↦ (Real.sqrt n)⁻¹ * ω (i, j)) :=
  have : ∀ p : Fin n × Fin N, IsProbabilityMeasure
      (if p.1.val % 2 = 0 then rademacherMeasure else gaussianReal 0 1) :=
    fun p ↦ by split_ifs <;> infer_instance
  isIndependentMeasurementMatrix_of_pi hn _
    (fun p ↦ by split_ifs <;> [exact integral_id_rademacherMeasure;
      exact integral_id_gaussianReal])
    (fun p ↦ by split_ifs <;> [simp; simpa using integral_sq_gaussianReal 0 1])
    (fun p ↦ by split_ifs <;> [exact ⟨integrable_rademacherMeasure _, by
        rw [integral_rademacherMeasure]; norm_num⟩;
      exact ⟨integrable_rpow_of_memLp (by linarith) (memLp_id_gaussianReal' (μ := 0) (v := 1)
        _ ENNReal.ofReal_ne_top), le_max_right _ _⟩])

/-- Symmetrized Pareto counterexample showing mean `0` and variance `1` do not imply
integrability of $|x|^{2+2\alpha}$ for $\alpha \ge 1$. -/
theorem exists_probMeasure_mean_zero_var_one_not_integrable_rpow :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ measureMean μ = 0 ∧ measureVariance μ = 1 ∧
      ∀ α : ℝ, 1 ≤ α → ¬ Integrable (fun x : ℝ ↦ |x| ^ (2 + 2 * α)) μ := by
  let ρ (x : ℝ) := 3 * x ^ (-4 : ℝ)
  let ν₀ := (volume.restrict (Ioi (1 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (ρ x))
  have hρm : Measurable ρ := measurable_const.mul (measurable_id.pow_const (-4 : ℝ))
  have hρn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] ρ := (ae_restrict_mem measurableSet_Ioi).mono
    fun _ (hx : 1 < _) ↦ mul_nonneg (by norm_num) (rpow_nonneg (zero_le_one.trans hx.le) _)
  have : IsProbabilityMeasure ν₀ := ⟨by rw [withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt
      (by norm_num : (-4 : ℝ) < -1) zero_lt_one).const_mul 3) hρn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-4 : ℝ) < -1) zero_lt_one]; norm_num⟩
  let f (p : ℝ × ℝ) := (√3)⁻¹ * p.2 * p.1; let μ := (ν₀.prod rademacherMeasure).map f
  have hfm : Measurable f := by fun_prop
  have hm0 : measureMean μ = 0 := by
    rw [measureMean_def, show (fun x : ℝ ↦ x) = id from rfl, integral_map hfm.aemeasurable
      aestronglyMeasurable_id, show (fun p : ℝ × ℝ ↦ id (f p)) = fun p ↦ ((√3)⁻¹ * p.1) * p.2 by
        ext; dsimp [f]; ring, integral_prod_mul (fun x : ℝ ↦ (√3)⁻¹ * x) (fun y : ℝ ↦ y),
      integral_id_rademacherMeasure, mul_zero]
  refine ⟨μ, inferInstance, hm0, ?_, fun α hα hint ↦ ?_⟩
  · rw [measureVariance_def, hm0, integral_map hfm.aemeasurable (by fun_prop),
      show (fun p : ℝ × ℝ ↦ (f p - 0) ^ 2) = fun p ↦ ((3 : ℝ)⁻¹ * p.1 ^ 2) * p.2 ^ 2 by
        ext; dsimp [f]; rw [sub_zero, mul_pow, mul_pow, inv_pow, sq_sqrt (by norm_num)]; ring,
      integral_prod_mul (fun x : ℝ ↦ (3 : ℝ)⁻¹ * x ^ 2) (fun y : ℝ ↦ y ^ 2), show ∫ x : ℝ,
        x ^ 2 ∂rademacherMeasure = 1 by simp, mul_one, integral_withDensity_ofReal
      hρm.aemeasurable hρn, setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ by
        simp only [smul_eq_mul, ρ]; rw [show 3 * x ^ (-4 : ℝ) * ((3 : ℝ)⁻¹ * x ^ 2) = x ^ (-4 : ℝ)
          * x ^ (2 : ℝ) by rw [rpow_two]; ring, ← rpow_add (zero_lt_one.trans hx),
          show (-4 : ℝ) + 2 = -2 by norm_num],
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one]; norm_num
  have hpm : Measurable (fun x : ℝ ↦ |x| ^ (2 + 2 * α)) := by fun_prop
  let c3 := ((√3)⁻¹) ^ (2 + 2 * α)
  have heq : ∫⁻ x, ENNReal.ofReal (|x| ^ (2 + 2 * α)) ∂μ =
      (∫⁻ x, ENNReal.ofReal (|x| ^ (2 + 2 * α)) ∂ν₀) * ENNReal.ofReal c3 := by
    rw [lintegral_map hpm.ennreal_ofReal hfm, show (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|f p| ^
        (2 + 2 * α))) = fun p ↦ ENNReal.ofReal (|p.1| ^ (2 + 2 * α)) * ENNReal.ofReal (c3 *
        |p.2| ^ (2 + 2 * α)) by ext p; dsimp [f, c3]; rw [← ENNReal.ofReal_mul (by positivity),
          abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (sqrt_pos.mpr (by norm_num))), mul_rpow
          (by positivity) (abs_nonneg _), mul_rpow (by positivity) (abs_nonneg _)]; congr 1; ring,
      lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (|x| ^ (2 + 2 * α))) (g := fun y : ℝ ↦
        ENNReal.ofReal (c3 * |y| ^ (2 + 2 * α))) hpm.ennreal_ofReal.aemeasurable
        (measurable_const.mul hpm).ennreal_ofReal.aemeasurable]
    congr 1; rw [← ofReal_integral_eq_lintegral_ofReal ((integrable_rademacherMeasure _).const_mul
      _) (.of_forall fun _ ↦ by positivity), integral_const_mul, integral_rademacherMeasure]
    norm_num
  have hge3 : ∫⁻ x, ENNReal.ofReal (|x| ^ (2 + 2 * α)) ∂ν₀ = ⊤ := top_unique <| by
    rw [lintegral_withDensity_eq_lintegral_mul _ hρm.ennreal_ofReal hpm.ennreal_ofReal, ← show
      (∫⁻ _ : ℝ in Ioi (1 : ℝ), (3 : ℝ≥0∞)) = ⊤ by rw [setLIntegral_const, volume_Ioi,
        ENNReal.mul_top (by norm_num)]]
    refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
    have hx0 : 0 < x := zero_lt_one.trans hx; dsimp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    change (3 : ℝ) ≤ (3 * x ^ (-4 : ℝ)) * |x| ^ (2 + 2 * α); rw [abs_of_pos hx0]
    nlinarith [rpow_le_rpow_of_exponent_le hx.le (by linarith : (4 : ℝ) ≤ 2 + 2 * α),
      rpow_nonneg hx0.le (-4 : ℝ), show x ^ (-4 : ℝ) * x ^ (4 : ℝ) = 1 by
        rw [← rpow_add hx0, neg_add_cancel, rpow_zero]]
  rw [hge3, ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at heq
  exact (heq ▸ hint.lintegral_lt_top).false

/-! ### Part B: Empirical Law Gaussian Limit and Rosenthal Almost-Sure Norm Convergence -/

private lemma rpow_le_1_add {x p q : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) : |x| ^ q ≤ 1 + |x| ^ p := by
  rcases le_or_gt |x| 1 with h | h
  · linarith [(rpow_le_rpow (abs_nonneg _) h hq0).trans_eq (one_rpow _),
      rpow_nonneg (abs_nonneg x) p]
  · linarith [rpow_le_rpow_of_exponent_le h.le hqp]

private lemma memLp_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {n N : ℕ} {α M q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 + 2 * α) {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) (i : Fin n) (j : Fin N) :
    MemLp (fun ω ↦ A ω i j) (ENNReal.ofReal q) P :=
  (integrable_norm_rpow_iff (hA.1 i j) (ENNReal.ofReal_pos.mpr hq0).ne'
    ENNReal.ofReal_ne_top).mp <| by
      rw [ENNReal.toReal_ofReal hq0.le]
      simpa [Real.norm_eq_abs] using integrable_norm_rpow_of_le (hA.1 i j) hq0.le
        (hq0.le.trans hq) hq (by simpa [Real.norm_eq_abs] using (hA.2.2.2.2 i j).1)

private lemma norm_charFun_sum_sub_exp_le {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ι → Ω → ℝ} {α : ℝ} (hα : 0 < α)
    (hind : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 2 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hint : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (2 + 2 * α)) P) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let V := ∑ i : ι, ∫ ω, (X i ω) ^ 2 ∂P; let L := ∑ i : ι, ∫ ω, |X i ω| ^ (2 + 2 * α) ∂P
    ‖charFun (P.map (fun ω ↦ ∑ i : ι, X i ω)) t - Complex.exp (-(t ^ 2 * V / 2))‖ ≤
      |t| ^ 3 * ε * V / 6 + t ^ 2 * ((ε ^ (2 * α))⁻¹ * L) +
        t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L) * V) / 8 := by
  intro V L
  have hpc : charFun (P.map (fun ω ↦ ∑ i : ι, X i ω)) t = ∏ i : ι, charFun (P.map (X i)) t := by
    simpa [Finset.prod_apply] using congr_fun ((hind.restrict
      Finset.univ).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ (hmem i).aemeasurable) t
  have hpe : Complex.exp (-(t ^ 2 * V / 2)) = ∏ i : ι, Complex.exp (-(t ^ 2 * (∫ ω,
      (X i ω) ^ 2 ∂P) / 2)) := by rw [← Complex.exp_sum]; congr 1; dsimp [V]; push_cast
                                  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  have htr : ∑ i : ι, ∫ ω in {ω | ε < |X i ω|}, (X i ω) ^ 2 ∂P ≤ (ε ^ (2 * α))⁻¹ * L :=
    (Finset.sum_le_sum fun i _ ↦ setIntegral_sq_le_inv_rpow_mul_integral_rpow hα hε (hmem i)
      (hint i)).trans_eq (Finset.mul_sum _ _ _).symm
  have hsq : ∑ i : ι, (∫ ω, (X i ω) ^ 2 ∂P) ^ 2 ≤ (ε ^ 2 + (ε ^ (2 * α))⁻¹ * L) * V := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [sq]; refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ ↦ sq_nonneg _)
    linarith [integral_sq_le_sq_add_setIntegral_abs_gt (hmem i) ε, Finset.single_le_sum (f :=
      fun j : ι ↦ ∫ ω in {ω | ε < |X j ω|}, (X j ω) ^ 2 ∂P) (fun _ _ ↦ integral_nonneg fun _ ↦
      sq_nonneg _) (Finset.mem_univ i)]
  rw [hpc, hpe]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub Finset.univ (fun _ _ ↦ norm_charFun_le_one t)
    fun i _ ↦ ?_).trans ?_
  · rw [show Complex.exp (-(t ^ 2 * (∫ ω, (X i ω) ^ 2 ∂P) / 2)) = ((Real.exp (-(t ^ 2 * (∫ ω,
        (X i ω) ^ 2 ∂P) / 2)) : ℝ) : ℂ) by rw [Complex.ofReal_exp]; push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    nlinarith [sq_nonneg t, show 0 ≤ ∫ ω, (X i ω) ^ 2 ∂P from integral_nonneg fun _ ↦ sq_nonneg _]
  · refine (Finset.sum_le_sum fun i _ ↦ norm_charFun_map_sub_exp_le (hmem i) (hmean i) t hε).trans
      ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum]; dsimp [V]; gcongr

private lemma tendsto_prob_of_lyap {μ : ℕ → Measure ℝ} [∀ N, IsProbabilityMeasure (μ N)]
    {V L : ℕ → ℝ} {v : ℝ≥0} {α : ℝ} (hV0 : ∀ N, 0 ≤ V N) (hV : Tendsto V atTop (𝓝 (v : ℝ)))
    (hL : Tendsto L atTop (𝓝 0)) (hbd : ∀ N (t : ℝ) {ε : ℝ}, 0 < ε →
      ‖charFun (μ N) t - Complex.exp (-(t ^ 2 * V N / 2))‖ ≤ |t| ^ 3 * ε * V N / 6 +
        t ^ 2 * ((ε ^ (2 * α))⁻¹ * L N) + t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L N) * V N) / 8) :
    Tendsto (β := ProbabilityMeasure ℝ) (fun N ↦ ⟨μ N, inferInstance⟩) atTop
      (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simp only [ProbabilityMeasure.coe_mk, charFun_gaussianReal]
  have hd0 : Tendsto (fun N ↦ charFun (μ N) t - Complex.exp (-(t ^ 2 * V N / 2))) atTop (𝓝 0) :=
    by rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]; intro δ hδ
       let C := (|t| ^ 3 / 6 + t ^ 4 / 8) * ((v : ℝ) + 1); let ε := min 1 (δ / (4 * (C + 1)))
       have hε : 0 < ε := lt_min zero_lt_one (by positivity)
       have hε2 : ε ^ 2 ≤ ε := by nlinarith [min_le_left (1 : ℝ) (δ / (4 * (C + 1)))]
       have hεC : ε * C ≤ δ / 4 := (mul_le_mul_of_nonneg_right (min_le_right _ _)
         (by positivity)).trans (by rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
           (by norm_num : (0 : ℝ) < 4)]; linarith)
       have ht1 : Tendsto (fun N ↦ t ^ 2 * ((ε ^ (2 * α))⁻¹ * L N)) atTop (𝓝 0) := by
         simpa using (hL.const_mul (ε ^ (2 * α))⁻¹).const_mul (t ^ 2)
       have ht2 : Tendsto (fun N ↦ t ^ 4 * ((ε ^ (2 * α))⁻¹ * L N * V N) / 8) atTop (𝓝 0) := by
         simpa [div_eq_mul_inv] using
           (((hL.const_mul (ε ^ (2 * α))⁻¹).mul hV).const_mul (t ^ 4)).mul_const (8 : ℝ)⁻¹
       filter_upwards [(tendsto_order.mp hV).2 ((v : ℝ) + 1) (by linarith),
         (tendsto_order.mp ht1).2 (δ / 3) (by positivity),
         (tendsto_order.mp ht2).2 (δ / 3) (by positivity)] with N hnV hnL1 hnL2
       rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
       have h1 : |t| ^ 3 * ε * V N / 6 + t ^ 4 * (ε ^ 2 * V N) / 8 ≤ ε * C :=
         (add_le_add (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnV.le
             (by positivity)) (by norm_num)) (div_le_div_of_nonneg_right
             (mul_le_mul_of_nonneg_left (mul_le_mul hε2 hnV.le (hV0 N) hε.le) (by positivity))
             (by norm_num))).trans_eq (by dsimp [C]; ring)
       linarith [hbd N t hε]
  have hexp : Tendsto (fun N ↦ Complex.exp (-(t ^ 2 * V N / 2))) atTop
      (𝓝 (Complex.exp (-((v : ℝ) : ℂ) * t ^ 2 / 2))) := by
    have h1 := ((by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (-(t ^ 2 * (x : ℂ) / 2))).tendsto (v : ℝ)).comp hV
    rwa [show -(t ^ 2 * ((v : ℝ) : ℂ) / 2) = -((v : ℝ) : ℂ) * t ^ 2 / 2 by ring] at h1
  simpa [neg_div] using hd0.add hexp

private lemma tendsto_atTop_of_div {n N_dim : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hN : Tendsto N_dim atTop atTop) (hrat : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop
      (𝓝 ρ)) : Tendsto n atTop atTop := by
  rw [tendsto_atTop]; intro b; obtain ⟨M, hM⟩ := exists_nat_gt ((2 / ρ) * (b : ℝ))
  filter_upwards [(tendsto_order.mp hrat).1 (ρ / 2) (half_lt_self hρ),
    hN.eventually (eventually_ge_atTop (max M 1))] with N hratN hNN
  have hM_le : (M : ℝ) ≤ (N_dim N : ℝ) := by exact_mod_cast (le_max_left M 1).trans hNN
  have h1 := mul_lt_mul_of_pos_left (hM.trans_le hM_le) (half_pos hρ)
  rw [← mul_assoc, div_mul_div_cancel₀ two_ne_zero, div_self hρ.ne', one_mul] at h1
  exact le_of_lt (by exact_mod_cast h1.trans ((lt_div_iff₀ (Nat.cast_pos.mpr
    ((le_max_right M 1).trans hNN))).mp hratN))

private lemma scaled_entry_sum_props {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M q : ℝ} (hq0 : 0 < q) (hq : q ≤ 2 + 2 * α)
    {A : Ω → Matrix (Fin n) (Fin N) ℝ} (hA : IsIndependentMeasurementMatrix P α M A)
    (idx : ι → Fin n × Fin N) (hidx : Function.Injective idx) (w : ι → ℝ) :
    iIndepFun (fun k ω ↦ w k * A ω (idx k).1 (idx k).2) P ∧
    (∀ k, MemLp (fun ω ↦ w k * A ω (idx k).1 (idx k).2) (ENNReal.ofReal q) P) ∧
    (∀ k, Integrable (fun ω ↦ |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α)) P) ∧
    (∀ k, ∫ ω, w k * A ω (idx k).1 (idx k).2 ∂P = 0) ∧
    (∑ k : ι, ∫ ω, (w k * A ω (idx k).1 (idx k).2) ^ 2 ∂P = (n : ℝ)⁻¹ * ∑ k : ι, (w k) ^ 2) ∧
    (∑ k : ι, ∫ ω, |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α) ∂P ≤
      max M 0 * (n : ℝ) ^ (-(1 + α)) * ∑ k : ι, |w k| ^ (2 + 2 * α)) := by
  have hp (k) : (fun ω ↦ |w k * A ω (idx k).1 (idx k).2| ^ (2 + 2 * α)) =
      fun ω ↦ |w k| ^ (2 + 2 * α) * |A ω (idx k).1 (idx k).2| ^ (2 + 2 * α) := by
    ext; rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _)]
  refine ⟨(hA.2.1.precomp hidx).comp (fun k x ↦ w k * x) (fun _ ↦ by fun_prop),
    fun k ↦ (memLp_entry hq0 hq hA _ _).const_mul _, fun k ↦ hp k ▸ (hA.2.2.2.2 _ _).1.const_mul _,
    fun k ↦ by rw [integral_const_mul, hA.2.2.1 _ _, mul_zero], ?_,
    (Finset.sum_le_sum fun k _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm⟩
  · simp_rw [mul_pow, integral_const_mul, hA.2.2.2.1, mul_comm _ (n : ℝ)⁻¹, ← Finset.mul_sum]
  · rw [hp k, integral_const_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
      ((hA.2.2.2.2 _ _).2.trans (mul_le_mul_of_nonneg_right (le_max_left M 0) (by positivity)))
      (by positivity)

private lemma mulVec_row_charFun_limits {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)] {n N_dim : ℕ → ℕ}
    {ρ α M s₀ C_v : ℝ} (hρ : 0 < ρ) (hα : 1 < α) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N)) (v : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv_sq : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 (s₀ ^ 2)))
    (hv_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ C_v) :
    let V N := (n N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (v N j) ^ 2
    let L N := max M 0 * (n N : ℝ) ^ (-(1 + α)) * vecLpSum (2 + 2 * α) (v N)
    Tendsto V atTop (𝓝 ((Real.toNNReal (s₀ ^ 2 / ρ) : ℝ≥0) : ℝ)) ∧ Tendsto L atTop (𝓝 0) ∧
    ∀ N (i : Fin (n N)) (t : ℝ) {ε : ℝ}, 0 < ε → ‖charFun ((P N).map (fun ω ↦
      ((A N ω).mulVec (v N)) i)) t - Complex.exp (-(t ^ 2 * V N / 2))‖ ≤
        |t| ^ 3 * ε * V N / 6 + t ^ 2 * ((ε ^ (2 * α))⁻¹ * L N) +
          t ^ 4 * ((ε ^ 2 + (ε ^ (2 * α))⁻¹ * L N) * V N) / 8 := by
  intro V L; have hα0 : 0 < α := zero_lt_one.trans hα
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_of_div hρ hN_dim hratio
  refine ⟨?_, ?_, fun N i t {ε} hε ↦ ?_⟩
  · rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg s₀) hρ.le), div_eq_inv_mul]
    refine ((hratio.inv₀ hρ.ne').mul hv_sq).congr' ?_
    filter_upwards [hN_dim.eventually (eventually_ge_atTop 1)] with N hN1
    dsimp [V]; rw [vecSecondMoment_def]; field_simp [(Nat.cast_pos.mpr hN1).ne']
  · let K := max M 0 * max C_v 0
    have hdom : Tendsto (fun N ↦ K * ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * (n N : ℝ) ^ (-α))
        atTop (𝓝 0) := by
      simpa using ((hratio.inv₀ hρ.ne').const_mul K).mul
        (((tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop).comp hn_top)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (mul_nonneg (le_max_right M 0)
      (by positivity)) (vecLpSum_nonneg _ _)) ?_ hdom
    filter_upwards [hv_lp, hn_top.eventually (eventually_ge_atTop 1),
      hN_dim.eventually (eventually_ge_atTop 1)] with N hvlp hn1 hN1
    have hnp : (0 : ℝ) < n N := Nat.cast_pos.mpr hn1
    have hNp : (0 : ℝ) < N_dim N := Nat.cast_pos.mpr hN1
    have hlp : vecLpSum (2 + 2 * α) (v N) ≤ max C_v 0 * (N_dim N : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left (hvlp.trans (le_max_left C_v 0)) hNp.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNp.ne', one_mul, mul_comm (N_dim N : ℝ)] at hm
    calc L N ≤ max M 0 * (n N : ℝ) ^ (-(1 + α)) * (max C_v 0 * (N_dim N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlp (mul_nonneg (le_max_right M 0) (by positivity))
      _ = K * ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * (n N : ℝ) ^ (-α) := by
          dsimp [K]; rw [show (n N : ℝ) ^ (-(1 + α)) = (n N : ℝ)⁻¹ * (n N : ℝ) ^ (-α) by
            rw [← rpow_neg_one (n N : ℝ), ← rpow_add hnp]; congr 1; ring, inv_div, div_eq_mul_inv]
          ring
  · rcases scaled_entry_sum_props two_pos (by linarith : (2 : ℝ) ≤ 2 + 2 * α) (hA N)
      (fun j ↦ (i, j)) (fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2) (v N) with
      ⟨hXi, hXL2, hXint, hX0, hVeq, hLle⟩
    rw [show (fun ω ↦ ((A N ω).mulVec (v N)) i) = fun ω ↦ ∑ j : Fin (N_dim N), v N j * A N ω i j
      by ext; simp [Matrix.mulVec, dotProduct, mul_comm]]; dsimp only [V]; rw [← hVeq]
    refine (norm_charFun_sum_sub_exp_le hα0 hXi (fun j ↦ by simpa using hXL2 j) hX0 hXint t
      hε).trans ?_
    have hL_eq : ∑ j, ∫ ω, |v N j * A N ω (i, j).1 (i, j).2| ^ (2 + 2 * α) ∂P N ≤ L N :=
      hLle.trans_eq (by dsimp [L]; rw [vecLpSum_def])
    rw [hVeq]; gcongr

/-- Coordinatewise Gaussian central limit theorem for `ω ↦ ((A N ω).mulVec (v N)) (i N)`. -/
theorem tendsto_probabilityMeasure_mulVec_entry
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} {ρ α M s₀ C_v : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N)) (v : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv_sq : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 (s₀ ^ 2)))
    (hv_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ C_v)
    (i : (N : ℕ) → Fin (n N)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨(P N).map (fun ω ↦ ((A N ω).mulVec (v N)) (i N)), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal (s₀ ^ 2 / ρ)), inferInstance⟩) :=
  let ⟨hV, hL, hrow⟩ := mulVec_row_charFun_limits hρ hα hN_dim hratio A hA v hv_sq hv_lp
  tendsto_prob_of_lyap (α := α) (fun _ ↦ by positivity) hV hL fun N t {ε} ↦ hrow N (i N) t

/-- Empirical-law Gaussian weak convergence of `empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))`
to `gaussianReal 0 (Real.toNNReal (s₀ ^ 2 / ρ))`. -/
theorem tendsto_probabilityMeasure_empiricalLaw_mulVec
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} (hn_pos : ∀ N, 0 < n N) {ρ α M s₀ C_v : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N)) (v : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv_sq : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 (s₀ ^ 2)))
    (hv_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ C_v) :
    have : ∀ N, IsProbabilityMeasure
        (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) := fun N ↦
      isProbabilityMeasure_empiricalLaw (hn_pos N) fun i ↦ Finset.aemeasurable_fun_sum
        Finset.univ fun j _ ↦ ((hA N).1 i j).aemeasurable.mul_const (v N j)
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N)), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal (s₀ ^ 2 / ρ)), inferInstance⟩) := by
  have : ∀ N, IsProbabilityMeasure (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) :=
    fun N ↦ isProbabilityMeasure_empiricalLaw (hn_pos N) fun i ↦ Finset.aemeasurable_fun_sum
      Finset.univ fun j _ ↦ ((hA N).1 i j).aemeasurable.mul_const (v N j)
  rcases mulVec_row_charFun_limits hρ hα hN_dim hratio A hA v hv_sq hv_lp with ⟨hV, hL, hrow⟩
  refine tendsto_prob_of_lyap (α := α) (fun _ ↦ by positivity) hV hL fun N t {ε} hε ↦ ?_
  have hnr : (0 : ℝ) < n N := Nat.cast_pos.mpr (hn_pos N)
  let V_N : ℝ := (n N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (v N j) ^ 2
  have hce : charFun (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) t = ((n N : ℝ)⁻¹ : ℂ) *
      ∑ i : Fin (n N), charFun ((P N).map (fun ω ↦ ((A N ω).mulVec (v N)) i)) t := by
    simp only [charFun_apply_real, empiricalLaw_def]; rw [integral_smul_measure,
      integral_finsetSum_measure fun i _ ↦ (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (.of_forall fun x ↦ by rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) *
        Complex.I by push_cast; ring]; exact (Complex.norm_exp_ofReal_mul_I _).le)]
    simp [Complex.real_smul]
  rw [show charFun (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) t -
      Complex.exp (-(t ^ 2 * V_N / 2)) = (((n N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ i : Fin (n N),
      (charFun ((P N).map (fun ω ↦ ((A N ω).mulVec (v N)) i)) t - Complex.exp (-(t ^ 2 *
      V_N / 2))) by rw [hce, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Complex.ofReal_inv, mul_sub, ← mul_assoc, show ((n N :
          ℝ)⁻¹ : ℂ) * (n N : ℂ) = 1 from by exact_mod_cast inv_mul_cancel₀ hnr.ne', one_mul],
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnr.le)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    hrow N i t hε)) (inv_nonneg.mpr hnr.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hnr.ne', one_mul]

private lemma integrable_mulVec_sq_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M κ : ℝ} (hα : 1 < α) (hκ0 : 0 < κ)
    (hκ_le : 4 + 2 * κ ≤ 2 + 2 * α) {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) (v : Fin N → ℝ) (i : Fin n) :
    let Y ω := ((A ω).mulVec v) i; let V := (n : ℝ)⁻¹ * ∑ j : Fin N, (v j) ^ 2
    let L := max M 0 * (n : ℝ) ^ (-(1 + α)) * vecLpSum (2 + 2 * α) v; let p := 2 + 2 * α
    Integrable (fun ω ↦ |Y ω ^ 2 - V| ^ (2 + κ)) P ∧ ∫ ω, Y ω ^ 2 - V ∂P = 0 ∧
    ∫ ω, |Y ω ^ 2 - V| ^ (2 + κ) ∂P ≤
      (2 : ℝ) ^ (1 + κ) * (1 + rosenthalMaxConst p * max (V ^ (p / 2)) L + V ^ (2 + κ)) := by
  intro Y V L p
  rcases scaled_entry_sum_props (by linarith : 0 < p) le_rfl hA (fun j ↦ (i, j))
      (fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2) v with ⟨hXi, hXLp, _, hX0, hV_eq, hL_le⟩
  have hYe : Y = fun ω ↦ ∑ j : Fin N, v j * A ω i j := by
    ext; simp [Y, Matrix.mulVec, dotProduct, mul_comm]
  have hp2 : 2 ≤ p := by dsimp [p]; linarith
  have hXL2 (j) : MemLp (fun ω ↦ v j * A ω i j) 2 P :=
    (hXLp j).mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)
  have hYLp : MemLp Y (ENNReal.ofReal p) P := hYe ▸ memLp_finsetSum Finset.univ fun j _ ↦ hXLp j
  have hYL2 : MemLp Y 2 P := hYLp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hp2)
  have hYp : Integrable (fun ω ↦ |Y ω| ^ p) P := integrable_rpow_of_memLp (by linarith) hYLp
  have hpt (ω) : |Y ω ^ 2 - V| ^ (2 + κ) ≤ (2 : ℝ) ^ (1 + κ) * ((1 + |Y ω| ^ p) + V ^ (2 + κ)) :=
    by have hVn : 0 ≤ V := by positivity
       have h1 := rpow_le_rpow (abs_nonneg _) (abs_sub (Y ω ^ 2) V) (by linarith : 0 ≤ 2 + κ)
       have h2 := NNReal.coe_le_coe.mpr (NNReal.rpow_add_le_mul_rpow_add_rpow
         ⟨|Y ω ^ 2|, abs_nonneg _⟩ ⟨V, hVn⟩ (by linarith : (1 : ℝ) ≤ 2 + κ))
       simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_ofNat] at h2
       rw [abs_of_nonneg hVn] at h1
       have hpowY : |Y ω ^ 2| ^ (2 + κ) ≤ 1 + |Y ω| ^ p := by
         rw [abs_sq, ← sq_abs, ← rpow_two, ← rpow_mul (abs_nonneg _),
           show 2 * (2 + κ) = 4 + 2 * κ by ring]; exact rpow_le_1_add (by linarith) hκ_le
       exact (h1.trans (by rwa [show 2 + κ - 1 = 1 + κ by ring] at h2)).trans
         (mul_le_mul_of_nonneg_left (add_le_add hpowY le_rfl) (by positivity))
  have h1Y : Integrable (fun ω ↦ 1 + |Y ω| ^ p) P := (integrable_const (1 : ℝ)).add hYp
  have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ (1 + κ) * ((1 + |Y ω| ^ p) + V ^ (2 + κ))) P :=
    (h1Y.add (integrable_const _)).const_mul _
  have hintc : Integrable (fun ω ↦ |Y ω ^ 2 - V| ^ (2 + κ)) P := hdom.mono'
    ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)).comp_aestronglyMeasurable
      ((hYL2.aestronglyMeasurable.pow 2).sub aestronglyMeasurable_const))
    (.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt ω)
  have hY2e : ∫ ω, Y ω ^ 2 ∂P = V := hYe ▸ (integral_sq_sum_eq hXi hX0 hXL2).trans hV_eq
  refine ⟨hintc, by rw [integral_sub hYL2.integrable_sq (integrable_const V), hY2e,
    integral_const, probReal_univ, one_smul, sub_self], (integral_mono hintc hdom hpt).trans ?_⟩
  rw [integral_const_mul, integral_add h1Y (integrable_const (V ^ (2 + κ))),
    integral_add (integrable_const (1 : ℝ)) hYp, integral_const, integral_const, probReal_univ,
    one_smul, one_smul]
  have hYb : ∫ ω, |Y ω| ^ p ∂P ≤ rosenthalMaxConst p * max (V ^ (p / 2)) L := by
    rw [hYe]; refine (integral_rpow_sum_rosenthal hp2 hXi hX0 hXLp).trans ?_
    rw [hV_eq]; exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (hL_le.trans_eq
      (by dsimp [L, p]; rw [vecLpSum_def]))) (rosenthalMaxConst_nonneg hp2)
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hYb) le_rfl) (by positivity)

private lemma iIndepFun_matrix_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n N : ℕ} {α M : ℝ} {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) :
    iIndepFun (fun i : Fin n ↦ fun ω j ↦ A ω i j) P := by
  let ν : Fin n × Fin N → Measure ℝ := fun p ↦ P.map (fun ω ↦ A ω p.1 p.2)
  have hae (q : Fin n × Fin N) : AEMeasurable (fun ω ↦ A ω q.1 q.2) P :=
    (hA.1 q.1 q.2).aemeasurable
  have : ∀ q, IsProbabilityMeasure (ν q) := fun q ↦ ⟨by rw [Measure.map_apply_of_aemeasurable
    (hae q) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let e := (MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin N ↦ ℝ)
    (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm.trans (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hmpe : MeasurePreserving e (Measure.pi ν) (Measure.pi fun i : Fin n ↦ Measure.pi
      fun j : Fin N ↦ ν (i, j)) := (TauCeti.measurePreserving_piCurry fun i j ↦ ν (i, j)).comp
    ((MeasureTheory.measurePreserving_piCongrLeft ν
      (Equiv.sigmaEquivProd (Fin n) (Fin N))).symm _)
  refine (iIndepFun_iff_map_fun_eq_pi_map fun i ↦ AEMeasurable.of_eval fun j ↦ hae (i, j)).mpr ?_
  rw [show (fun ω (i : Fin n) (j : Fin N) ↦ A ω i j) =
      e ∘ (fun ω (q : Fin n × Fin N) ↦ A ω q.1 q.2) from rfl,
    ← e.measurable.aemeasurable.map_map_of_aemeasurable (AEMeasurable.of_eval hae),
    hA.2.1.map_fun_eq_pi_map hae, hmpe.map_eq]
  exact congrArg Measure.pi (funext fun i ↦ (hA.2.1.precomp (g := fun j ↦ (i, j))
    (fun _ _ h ↦ (Prod.mk.injEq i _ i _).mp h |>.2)).map_fun_eq_pi_map (fun j ↦ hae (i, j))
    |>.symm)

/-- Almost sure convergence
$\langle \mathbf{A}(N)\mathbf{v}(N), \mathbf{A}(N)\mathbf{v}(N) \rangle \to s_0^2 / \rho$ via
Rosenthal's inequality across columns and the triangular-array SLLN across independent rows. -/
theorem ae_tendsto_vecInner_mulVec_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} {ρ α M s₀ C_v c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N)) (v : (N : ℕ) → Fin (N_dim N) → ℝ)
    (hv_sq : Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 (s₀ ^ 2)))
    (hv_lp : ∀ᶠ N in atTop, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ C_v) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ vecInner ((A N ω).mulVec (v N)) ((A N ω).mulVec (v N)))
      atTop (𝓝 (s₀ ^ 2 / ρ)) := by
  let V N := (n N : ℝ)⁻¹ * ∑ j : Fin (N_dim N), (v N j) ^ 2; let κ := min (1 / 2) (α - 1)
  have hκ0 : 0 < κ := lt_min (by norm_num) (by linarith)
  have hκ1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hκ_le : 4 + 2 * κ ≤ 2 + 2 * α := by linarith [min_le_right (1 / 2 : ℝ) (α - 1)]
  let X : ℕ → ℕ → Ω → ℝ := fun N m ω ↦
    if h : m < n N then (((A N ω).mulVec (v N)) ⟨m, h⟩) ^ 2 - V N else 0
  rcases mulVec_row_charFun_limits (Ω := fun _ ↦ Ω) (P := fun _ ↦ P)
      hρ hα hN_dim hratio A hA v hv_sq hv_lp with ⟨hV_lim, hL_lim, _⟩
  rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg s₀) hρ.le)] at hV_lim
  let p := 2 + 2 * α
  let B := (2 : ℝ) ^ (1 + κ) * (1 + rosenthalMaxConst p * max ((s₀ ^ 2 / ρ + 1) ^ (p / 2)) 1 +
    (s₀ ^ 2 / ρ + 1) ^ (2 + κ))
  have hrb : ∀ N m (hm : m < n N), Integrable (fun ω ↦ |X N m ω| ^ (2 + κ)) P ∧
      ∫ ω, X N m ω ∂P = 0 ∧ ∫ ω, |X N m ω| ^ (2 + κ) ∂P ≤ (2 : ℝ) ^ (1 + κ) *
        (1 + rosenthalMaxConst p * max (V N ^ (p / 2))
          (max M 0 * (n N : ℝ) ^ (-(1 + α)) * vecLpSum p (v N))
          + V N ^ (2 + κ)) := fun N m hm ↦ by
    simpa only [X, hm, ↓reduceDIte] using
      integrable_mulVec_sq_bound hα hκ0 hκ_le (hA N) (v N) ⟨m, hm⟩
  have hXi N : iIndepFun ((Finset.range (n N)).restrict (X N)) P := by
    refine (((iIndepFun_matrix_rows (hA N)).comp (fun _ r ↦ (∑ j : Fin (N_dim N), r j * v N j) ^ 2
      - V N) fun _ ↦ ((Finset.measurable_fun_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul
      measurable_const).pow_const 2).sub measurable_const).precomp
      (g := fun m : Finset.range (n N) ↦ (⟨m.1, Finset.mem_range.mp m.2⟩ : Fin (n N))) fun _ _ h
      ↦ Subtype.ext (congrArg Fin.val h)).congr fun m ↦ .of_forall fun ω ↦ ?_
    simp [X, Finset.mem_range.mp m.2, Matrix.mulVec, dotProduct]
  have hXm N m (hm : m < n N) : AEStronglyMeasurable (X N m) P := by
    simp only [X, hm, ↓reduceDIte]
    exact ((Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((hA N).1 ⟨m, hm⟩ j).mul_const (v N j)).pow 2).sub aestronglyMeasurable_const
  have hXmom : ∀ᶠ N : ℕ in atTop,
      (n N : ℝ)⁻¹ * ∑ m ∈ Finset.range (n N), ∫ ω, |X N m ω| ^ (2 + κ) ∂P ≤ B := by
    filter_upwards [(tendsto_order.mp hV_lim).2 (s₀ ^ 2 / ρ + 1) (by linarith),
      (tendsto_order.mp hL_lim).2 1 zero_lt_one,
      (tendsto_atTop_of_div hρ hN_dim hratio).eventually (eventually_ge_atTop 1)]
      with N hVN hLN hn1
    have hn_pos : (0 : ℝ) < n N := Nat.cast_pos.mpr hn1
    have hV_nn : 0 ≤ V N := by positivity
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm ↦
      (hrb N m (Finset.mem_range.mp hm)).2.2.trans (mul_le_mul_of_nonneg_left (add_le_add
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max (rpow_le_rpow hV_nn hVN.le
          (by positivity)) hLN.le) (rosenthalMaxConst_nonneg (by linarith))))
        (rpow_le_rpow hV_nn hVN.le (by linarith))) (by positivity)))
      (inv_nonneg.mpr hn_pos.le)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hn_pos.ne', one_mul]
  filter_upwards [ae_tendsto_row_avg_zero_of_avg_moment_le_const hc₀ hκ0 hκ1 hn_lin hXi hXm
    (fun N m hm ↦ (hrb N m hm).2.1) (fun N m hm ↦ (hrb N m hm).1) hXmom] with ω hω
  refine (by simpa using hω.add hV_lim : Tendsto (fun N ↦ ((n N : ℝ)⁻¹ *
    ∑ m ∈ Finset.range (n N), X N m ω) + V N) atTop (𝓝 (s₀ ^ 2 / ρ))).congr' ?_
  filter_upwards [(tendsto_atTop_of_div hρ hN_dim hratio).eventually
    (eventually_ge_atTop 1)] with N hn1
  have hfin : ∑ m ∈ Finset.range (n N), X N m ω =
      (∑ i : Fin (n N), (((A N ω).mulVec (v N)) i) ^ 2) - (n N : ℝ) * V N := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ X N m ω), Finset.sum_congr rfl
        (f := fun i : Fin (n N) ↦ X N i.1 ω) (g := fun i : Fin (n N) ↦ ((A N ω).mulVec (v N) i)
          ^ 2 - V N) (fun i _ ↦ by simp [X, i.isLt]), Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hfin, mul_sub, ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hn1).ne', one_mul,
    sub_add_cancel, vecInner_def]; simp only [sq]

/-! ### Part C: Rescaled Transpose Ensemble and Adjoint Matrix-Vector Limits -/

/-- Rescaled transpose invariance of $\mathcal{I}$: if `A : Ω → Matrix (Fin n) (Fin N) ℝ` belongs
to `IsIndependentMeasurementMatrix P α M` with `0 < n` and `0 < N`, then
`ω ↦ √(n / N) • (A ω)ᵀ` belongs to `IsIndependentMeasurementMatrix P α M`. -/
theorem isIndependentMeasurementMatrix_transpose_scaled
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n N : ℕ} (hn : 0 < n) (hN : 0 < N)
    {α M : ℝ} {A : Ω → Matrix (Fin n) (Fin N) ℝ}
    (hA : IsIndependentMeasurementMatrix P α M A) :
    IsIndependentMeasurementMatrix P α M
      (fun ω ↦ Real.sqrt ((n : ℝ) / (N : ℝ)) • (A ω)ᵀ) := by
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let c : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  have hc : 0 < c := Real.sqrt_pos.mpr (div_pos hnp hNp)
  have hc_pow : c ^ (2 + 2 * α) = (n : ℝ) ^ (1 + α) * (N : ℝ) ^ (-(1 + α)) := by
    dsimp [c]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (div_nonneg hnp.le hNp.le),
      show (1 / 2 : ℝ) * (2 + 2 * α) = 1 + α by ring,
      Real.div_rpow hnp.le hNp.le, div_eq_mul_inv, Real.rpow_neg hNp.le]
  have hfn (j : Fin N) (i : Fin n) :
      (fun ω ↦ |c * A ω i j| ^ (2 + 2 * α)) =
        fun ω ↦ c ^ (2 + 2 * α) * |A ω i j| ^ (2 + 2 * α) := by
    ext ω; rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  refine ⟨fun j i ↦ (hA.1 i j).const_mul c, ?_,
    fun j i ↦ by simp [Matrix.transpose_apply, integral_const_mul, hA.2.2.1 i j],
    fun j i ↦ ?_, fun j i ↦ ?_⟩
  · exact ((hA.2.1.precomp (Equiv.prodComm (Fin N) (Fin n)).injective).comp
      (fun _ x ↦ c * x) (fun _ ↦ by fun_prop)).congr fun p ↦ .of_forall fun _ ↦ rfl
  · simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [show (fun ω ↦ (c * A ω i j) ^ 2) = fun ω ↦ c ^ 2 * (A ω i j) ^ 2 by ext; ring,
      integral_const_mul, hA.2.2.2.1 i j, Real.sq_sqrt (div_nonneg hnp.le hNp.le)]
    field_simp [hnp.ne', hNp.ne']
  · simp only [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
    rw [hfn j i]
    refine ⟨(hA.2.2.2.2 i j).1.const_mul _, ?_⟩
    rw [integral_const_mul]
    calc c ^ (2 + 2 * α) * ∫ ω, |A ω i j| ^ (2 + 2 * α) ∂P
        ≤ c ^ (2 + 2 * α) * (M * (n : ℝ) ^ (-(1 + α))) :=
          mul_le_mul_of_nonneg_left (hA.2.2.2.2 i j).2 (by positivity)
      _ = M * ((n : ℝ) ^ (1 + α) * (n : ℝ) ^ (-(1 + α))) * (N : ℝ) ^ (-(1 + α)) := by
          rw [hc_pow]; ring
      _ = M * (N : ℝ) ^ (-(1 + α)) := by
          rw [← Real.rpow_add hnp, add_neg_cancel, Real.rpow_zero, mul_one]

/-- Empirical-law Gaussian weak convergence of `empiricalLaw (P N) (fun ω ↦ (A N ω)ᵀ.mulVec (m N))`
to `gaussianReal 0 (Real.toNNReal (Γ ^ 2))`. -/
theorem tendsto_probabilityMeasure_empiricalLaw_transpose_mulVec
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : (N : ℕ) → Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {n N_dim : ℕ → ℕ} (hn_pos : ∀ N, 0 < n N) (hN_pos : ∀ N, 0 < N_dim N)
    {ρ α M Γ C_m : ℝ} (hρ : 0 < ρ) (hα : 1 < α)
    (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix (P N) α M (A N))
    (m : (N : ℕ) → Fin (n N) → ℝ)
    (hm_sq : Tendsto (fun N ↦ vecSecondMoment (m N)) atTop (𝓝 (Γ ^ 2)))
    (hm_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (m N) ≤ C_m) :
    have : ∀ N, IsProbabilityMeasure
        (empiricalLaw (P N) (fun ω ↦ (A N ω)ᵀ.mulVec (m N))) := fun N ↦
      isProbabilityMeasure_empiricalLaw (hN_pos N) fun j ↦ Finset.aemeasurable_fun_sum
        Finset.univ fun i _ ↦ ((hA N).1 i j).aemeasurable.mul_const (m N i)
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun N ↦ ⟨empiricalLaw (P N) (fun ω ↦ (A N ω)ᵀ.mulVec (m N)), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (Real.toNNReal (Γ ^ 2)), inferInstance⟩) := by
  let c (N : ℕ) : ℝ := Real.sqrt ((n N : ℝ) / (N_dim N : ℝ))
  let B (N : ℕ) (ω : Ω N) : Matrix (Fin (N_dim N)) (Fin (n N)) ℝ := c N • (A N ω)ᵀ
  let v' (N : ℕ) : Fin (n N) → ℝ := (c N)⁻¹ • m N
  have hc_pos (N : ℕ) : 0 < c N :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hn_pos N)) (Nat.cast_pos.mpr (hN_pos N)))
  have hB (N : ℕ) : IsIndependentMeasurementMatrix (P N) α M (B N) :=
    isIndependentMeasurementMatrix_transpose_scaled (hn_pos N) (hN_pos N) (hA N)
  have hmul (N : ℕ) (ω : Ω N) : (B N ω).mulVec (v' N) = (A N ω)ᵀ.mulVec (m N) := by
    simp [B, v', Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ (hc_pos N).ne']
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_of_div hρ hN_dim hratio
  have hratio' : Tendsto (fun N ↦ (N_dim N : ℝ) / (n N : ℝ)) atTop (𝓝 ρ⁻¹) := by
    simpa [inv_div] using hratio.inv₀ hρ.ne'
  have hv'_sq : Tendsto (fun N ↦ vecSecondMoment (v' N)) atTop (𝓝 ((Γ / Real.sqrt ρ) ^ 2)) := by
    have hlim : Tendsto (fun N ↦ ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * vecSecondMoment (m N))
        atTop (𝓝 (ρ⁻¹ * Γ ^ 2)) := (hratio.inv₀ hρ.ne').mul hm_sq
    rw [show ρ⁻¹ * Γ ^ 2 = (Γ / Real.sqrt ρ) ^ 2 by
      rw [div_pow, Real.sq_sqrt hρ.le, div_eq_inv_mul]] at hlim
    refine hlim.congr fun N ↦ ?_
    have hnn : 0 ≤ (n N : ℝ) / (N_dim N : ℝ) := by positivity
    simp only [v', vecSecondMoment_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, c,
      inv_pow, Real.sq_sqrt hnn]; ring
  have hv'_lp : ∀ᶠ N in atTop,
      (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v' N) ≤ (ρ / 2) ^ (-(1 + α)) * max C_m 0 := by
    filter_upwards [hm_lp, (tendsto_order.mp hratio).1 (ρ / 2) (half_lt_self hρ)] with N hml hrat
    have hscale : vecLpSum (2 + 2 * α) (v' N) =
        ((n N : ℝ) / (N_dim N : ℝ)) ^ (-(1 + α)) * vecLpSum (2 + 2 * α) (m N) := by
      have hrat_pos : 0 < (n N : ℝ) / (N_dim N : ℝ) := (half_pos hρ).trans hrat
      rw [vecLpSum_def, vecLpSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v', Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hc_pos N)),
        Real.mul_rpow (inv_nonneg.mpr (hc_pos N).le) (abs_nonneg _)]
      congr 1; dsimp [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hrat_pos.le, ← Real.rpow_mul hrat_pos.le]
      congr 1; ring
    have hrpow_le : ((n N : ℝ) / (N_dim N : ℝ)) ^ (-(1 + α)) ≤ (ρ / 2) ^ (-(1 + α)) := by
      rw [Real.rpow_neg ((half_pos hρ).trans hrat).le, Real.rpow_neg (half_pos hρ).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hρ) _)
        (Real.rpow_le_rpow (half_pos hρ).le hrat.le (by linarith))
    rw [hscale, mul_left_comm]
    exact mul_le_mul hrpow_le (hml.trans (le_max_left C_m 0))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (vecLpSum_nonneg _ _)) (by positivity)
  have hmain := tendsto_probabilityMeasure_empiricalLaw_mulVec hN_pos (inv_pos.mpr hρ) hα hn_top
    hratio' B hB v' hv'_sq hv'_lp
  have hvar_eq : (Γ / Real.sqrt ρ) ^ 2 / ρ⁻¹ = Γ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hρ.le, div_inv_eq_mul, div_mul_cancel₀ _ hρ.ne']
  simp_rw [hmul, hvar_eq] at hmain
  exact hmain

/-- Almost sure convergence $\langle \mathbf{A}(N)^{\mathsf{T}}\mathbf{m}(N),
\mathbf{A}(N)^{\mathsf{T}}\mathbf{m}(N) \rangle \to \Gamma^2$. -/
theorem ae_tendsto_vecInner_transpose_mulVec_self
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n N_dim : ℕ → ℕ} (hn_pos : ∀ N, 0 < n N) (hN_pos : ∀ N, 0 < N_dim N)
    {ρ α M Γ C_m c₀ : ℝ}
    (hρ : 0 < ρ) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hn_lin : ∀ᶠ N : ℕ in atTop, c₀ * (N : ℝ) ≤ (n N : ℝ)) (hN_dim : Tendsto N_dim atTop atTop)
    (hratio : Tendsto (fun N ↦ (n N : ℝ) / (N_dim N : ℝ)) atTop (𝓝 ρ))
    (A : (N : ℕ) → Ω → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
    (hA : ∀ N, IsIndependentMeasurementMatrix P α M (A N))
    (m : (N : ℕ) → Fin (n N) → ℝ)
    (hm_sq : Tendsto (fun N ↦ vecSecondMoment (m N)) atTop (𝓝 (Γ ^ 2)))
    (hm_lp : ∀ᶠ N in atTop, (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (m N) ≤ C_m) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N ↦ vecInner ((A N ω)ᵀ.mulVec (m N)) ((A N ω)ᵀ.mulVec (m N)))
      atTop (𝓝 (Γ ^ 2)) := by
  let c (N : ℕ) : ℝ := Real.sqrt ((n N : ℝ) / (N_dim N : ℝ))
  let B (N : ℕ) (ω : Ω) : Matrix (Fin (N_dim N)) (Fin (n N)) ℝ := c N • (A N ω)ᵀ
  let v' (N : ℕ) : Fin (n N) → ℝ := (c N)⁻¹ • m N
  have hc_pos (N : ℕ) : 0 < c N :=
    Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (hn_pos N)) (Nat.cast_pos.mpr (hN_pos N)))
  have hB (N : ℕ) : IsIndependentMeasurementMatrix P α M (B N) :=
    isIndependentMeasurementMatrix_transpose_scaled (hn_pos N) (hN_pos N) (hA N)
  have hmul (N : ℕ) (ω : Ω) : (B N ω).mulVec (v' N) = (A N ω)ᵀ.mulVec (m N) := by
    simp [B, v', Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      inv_mul_cancel₀ (hc_pos N).ne']
  have hn_top : Tendsto n atTop atTop := tendsto_atTop_of_div hρ hN_dim hratio
  have hratio' : Tendsto (fun N ↦ (N_dim N : ℝ) / (n N : ℝ)) atTop (𝓝 ρ⁻¹) := by
    simpa [inv_div] using hratio.inv₀ hρ.ne'
  have hN_lin : ∀ᶠ N : ℕ in atTop, (c₀ / (2 * ρ)) * (N : ℝ) ≤ (N_dim N : ℝ) := by
    filter_upwards [hn_lin, (tendsto_order.mp hratio).2 (2 * ρ) (by linarith)] with N hnl hru
    have hNp : (0 : ℝ) < N_dim N := Nat.cast_pos.mpr (hN_pos N)
    have h1 : c₀ * (N : ℝ) ≤ 2 * ρ * (N_dim N : ℝ) :=
      hnl.trans ((div_lt_iff₀ hNp).mp hru).le
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity : 0 < 2 * ρ)).mpr (by linarith)
  have hv'_sq : Tendsto (fun N ↦ vecSecondMoment (v' N)) atTop (𝓝 ((Γ / Real.sqrt ρ) ^ 2)) := by
    have hlim : Tendsto (fun N ↦ ((n N : ℝ) / (N_dim N : ℝ))⁻¹ * vecSecondMoment (m N))
        atTop (𝓝 (ρ⁻¹ * Γ ^ 2)) := (hratio.inv₀ hρ.ne').mul hm_sq
    rw [show ρ⁻¹ * Γ ^ 2 = (Γ / Real.sqrt ρ) ^ 2 by
      rw [div_pow, Real.sq_sqrt hρ.le, div_eq_inv_mul]] at hlim
    refine hlim.congr fun N ↦ ?_
    have hnn : 0 ≤ (n N : ℝ) / (N_dim N : ℝ) := by positivity
    simp only [v', vecSecondMoment_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, c,
      inv_pow, Real.sq_sqrt hnn]; ring
  have hv'_lp : ∀ᶠ N in atTop,
      (n N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v' N) ≤ (ρ / 2) ^ (-(1 + α)) * max C_m 0 := by
    filter_upwards [hm_lp, (tendsto_order.mp hratio).1 (ρ / 2) (half_lt_self hρ)] with N hml hrat
    have hscale : vecLpSum (2 + 2 * α) (v' N) =
        ((n N : ℝ) / (N_dim N : ℝ)) ^ (-(1 + α)) * vecLpSum (2 + 2 * α) (m N) := by
      have hrat_pos : 0 < (n N : ℝ) / (N_dim N : ℝ) := (half_pos hρ).trans hrat
      rw [vecLpSum_def, vecLpSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [v', Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr (hc_pos N)),
        Real.mul_rpow (inv_nonneg.mpr (hc_pos N).le) (abs_nonneg _)]
      congr 1; dsimp [c]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hrat_pos.le, ← Real.rpow_mul hrat_pos.le]
      congr 1; ring
    have hrpow_le : ((n N : ℝ) / (N_dim N : ℝ)) ^ (-(1 + α)) ≤ (ρ / 2) ^ (-(1 + α)) := by
      rw [Real.rpow_neg ((half_pos hρ).trans hrat).le, Real.rpow_neg (half_pos hρ).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (half_pos hρ) _)
        (Real.rpow_le_rpow (half_pos hρ).le hrat.le (by linarith))
    rw [hscale, mul_left_comm]
    exact mul_le_mul hrpow_le (hml.trans (le_max_left C_m 0))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (vecLpSum_nonneg _ _)) (by positivity)
  have hmain := ae_tendsto_vecInner_mulVec_self (inv_pos.mpr hρ) hα (div_pos hc₀ (by positivity))
    hN_lin hn_top hratio' B hB v' hv'_sq hv'_lp
  have hvar_eq : (Γ / Real.sqrt ρ) ^ 2 / ρ⁻¹ = Γ ^ 2 := by
    rw [div_pow, Real.sq_sqrt hρ.le, div_inv_eq_mul, div_mul_cancel₀ _ hρ.ne']
  simp_rw [hmul, hvar_eq] at hmain
  exact hmain

private noncomputable def ps6Weight (j : ℕ) : ℝ := (2 * (4 : ℝ) ^ j)⁻¹

private lemma ps6Weight_pos (j : ℕ) : 0 < ps6Weight j := by dsimp [ps6Weight]; positivity

private lemma ps6Weight_le_half (j : ℕ) : ps6Weight j ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  dsimp [ps6Weight]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith

private noncomputable def ps6ColNu (j : ℕ) : Measure ℝ :=
  ENNReal.ofReal (ps6Weight j) • Measure.dirac ((2 : ℝ) ^ j) +
  ENNReal.ofReal (ps6Weight j) • Measure.dirac (-((2 : ℝ) ^ j)) +
  ENNReal.ofReal (1 - 2 * ps6Weight j) • Measure.dirac 0

private instance instIsProbabilityMeasure_ps6ColNu (j : ℕ) : IsProbabilityMeasure (ps6ColNu j) := by
  constructor
  have hw0 : 0 ≤ ps6Weight j := (ps6Weight_pos j).le
  have h00 : 0 ≤ 1 - 2 * ps6Weight j := by linarith [ps6Weight_le_half j]
  simp only [ps6ColNu, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hw0 hw0, ← ENNReal.ofReal_add (add_nonneg hw0 hw0) h00,
    show ps6Weight j + ps6Weight j + (1 - 2 * ps6Weight j) = 1 by ring, ENNReal.ofReal_one]

private lemma integrable_ps6ColNu (j : ℕ) (φ : ℝ → ℝ) : Integrable φ (ps6ColNu j) :=
  (((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)).add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)

private lemma integral_ps6ColNu (j : ℕ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂(ps6ColNu j) = ps6Weight j * φ ((2 : ℝ) ^ j) +
      ps6Weight j * φ (-((2 : ℝ) ^ j)) + (1 - 2 * ps6Weight j) * φ 0 := by
  have hw0 : 0 ≤ ps6Weight j := (ps6Weight_pos j).le
  have h00 : 0 ≤ 1 - 2 * ps6Weight j := by linarith [ps6Weight_le_half j]
  have hid (z : ℝ) (w : ℝ) : Integrable φ (ENNReal.ofReal w • Measure.dirac z) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi12 : Integrable φ (ENNReal.ofReal (ps6Weight j) • Measure.dirac ((2 : ℝ) ^ j) +
      ENNReal.ofReal (ps6Weight j) • Measure.dirac (-((2 : ℝ) ^ j))) :=
    (hid _ _).add_measure (hid _ _)
  rw [ps6ColNu, integral_add_measure hi12 (hid _ _), integral_add_measure (hid _ _) (hid _ _)]
  simp only [integral_smul_measure, ENNReal.toReal_ofReal hw0, ENNReal.toReal_ofReal h00,
    integral_dirac, smul_eq_mul]

/-- Non-i.i.d. bounded-entry counterexample refuting literal Proposition 5 (`\label{ps6}`,
`MainResult.tex:80-87`) under `Section~\ref{definitionA}` (`IsIndependentEntriesMatrix`) alone:
entries supported on $\{\pm 2^j, 0\}$ with zero mean and variance $(N+1)^{-1}$ satisfy every
`definitionA` hypothesis and $\mathbf{v}(N) = \mathbf{1}$ satisfies $s_0 = 1$, $\rho = 1$, and
uniform boundedness of $\frac{1}{N}\|\mathbf{v}\|_{2+2\alpha}^{2+2\alpha}$, yet
$\widehat{\mathbf{A}(N)\mathbf{v}(N)} \Rightarrow \delta_0 \neq \mathcal{N}(0, 1)$. -/
theorem exists_independentEntries_not_tendsto_empiricalLaw_mulVec (α : ℝ) :
    ∃ (Ω : ℕ → Type) (_ : ∀ N, MeasurableSpace (Ω N))
      (P : (N : ℕ) → Measure (Ω N)) (_ : ∀ N, IsProbabilityMeasure (P N))
      (n N_dim : ℕ → ℕ) (ρ s₀ C_v : ℝ)
      (A : (N : ℕ) → Ω N → Matrix (Fin (n N)) (Fin (N_dim N)) ℝ)
      (v : (N : ℕ) → Fin (N_dim N) → ℝ),
      0 < ρ ∧ 0 < s₀ ∧ Tendsto N_dim atTop atTop ∧
      (∀ N, 0 < n N ∧ 0 < N_dim N ∧ (n N : ℝ) / (N_dim N : ℝ) = ρ) ∧
      (∀ N, IsIndependentEntriesMatrix (P N) (A N)) ∧
      Tendsto (fun N ↦ vecSecondMoment (v N)) atTop (𝓝 (s₀ ^ 2)) ∧
      (∀ N, (N_dim N : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ C_v) ∧
      (∀ N, IsProbabilityMeasure (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N)))) ∧
      ∃ (μ_emp : ℕ → ProbabilityMeasure ℝ) (μ_dirac μ_gauss : ProbabilityMeasure ℝ),
        (∀ N, (μ_emp N : Measure ℝ) = empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) ∧
        (μ_dirac : Measure ℝ) = Measure.dirac 0 ∧
        (μ_gauss : Measure ℝ) = gaussianReal 0 (Real.toNNReal (s₀ ^ 2 / ρ)) ∧
        Tendsto μ_emp atTop (𝓝 μ_dirac) ∧
        ¬ Tendsto μ_emp atTop (𝓝 μ_gauss) := by
  let Ω (N : ℕ) : Type := Fin (N + 1) × Fin (N + 1) → ℝ
  let P (N : ℕ) : Measure (Ω N) :=
    Measure.pi fun p : Fin (N + 1) × Fin (N + 1) ↦ ps6ColNu p.2.val
  let A (N : ℕ) (ω : Ω N) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    fun i j ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ω (i, j)
  let v (N : ℕ) : Fin (N + 1) → ℝ := fun _ ↦ 1
  have hP_inst (N : ℕ) : IsProbabilityMeasure (P N) := by dsimp [P]; infer_instance
  have hA (N : ℕ) : IsIndependentEntriesMatrix (P N) (A N) := by
    have hmp (p : Fin (N + 1) × Fin (N + 1)) :
        MeasurePreserving (fun ω : Ω N ↦ ω p) (P N) (ps6ColNu p.2.val) :=
      measurePreserving_eval (fun q : Fin (N + 1) × Fin (N + 1) ↦ ps6ColNu q.2.val) p
    have hint1 (i j : Fin (N + 1)) : Integrable (fun ω : Ω N ↦ A N ω i j) (P N) :=
      ((hmp (i, j)).integrable_comp_of_integrable
        (integrable_ps6ColNu _ fun x ↦ x)).const_mul _
    have hint2 (i j : Fin (N + 1)) : Integrable (fun ω : Ω N ↦ (A N ω i j) ^ 2) (P N) := by
      have hrew : (fun ω : Ω N ↦ (A N ω i j) ^ 2) =
          fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (ω (i, j)) ^ 2 := by
        ext ω; dsimp [A]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      rw [hrew]
      exact ((hmp (i, j)).integrable_comp_of_integrable
        (integrable_ps6ColNu _ fun x ↦ x ^ 2)).const_mul _
    have hind : iIndepFun (fun (p : Fin (N + 1) × Fin (N + 1)) (ω : Ω N) ↦ A N ω p.1 p.2) (P N) :=
      (iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id).comp
        (fun _ x ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * x) (fun _ ↦ by fun_prop)
    have hmean (i j : Fin (N + 1)) : ∫ ω, A N ω i j ∂(P N) = 0 := by
      have h0 : ∫ x : ℝ, x ∂(ps6ColNu j.val) = 0 := by rw [integral_ps6ColNu]; ring
      calc ∫ ω, A N ω i j ∂(P N)
          = (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∫ ω, ω (i, j) ∂(P N) :=
            integral_const_mul _ _
        _ = (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∫ x : ℝ, x ∂((P N).map (fun ω ↦ ω (i, j))) := by
            rw [integral_map (hmp (i, j)).measurable.aemeasurable
              (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)]
        _ = 0 := by rw [(hmp (i, j)).map_eq, h0, mul_zero]
    have hvar (i j : Fin (N + 1)) : ∫ ω, (A N ω i j) ^ 2 ∂(P N) = ((N + 1 : ℕ) : ℝ)⁻¹ := by
      have h2 : ∫ x : ℝ, x ^ 2 ∂(ps6ColNu j.val) = 1 := by
        rw [integral_ps6ColNu]
        have h4 : (2 * ps6Weight j.val) * ((2 : ℝ) ^ j.val) ^ 2 = 1 := by
          dsimp [ps6Weight]
          have hpow : ((2 : ℝ) ^ j.val) ^ 2 = (4 : ℝ) ^ j.val := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          rw [hpow, show 2 * (2 * (4 : ℝ) ^ j.val)⁻¹ = ((4 : ℝ) ^ j.val)⁻¹ by ring,
            inv_mul_cancel₀ (by positivity)]
        linarith
      have hrew : (fun ω : Ω N ↦ (A N ω i j) ^ 2) =
          fun ω ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * (ω (i, j)) ^ 2 := by
        ext ω; dsimp [A]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
      rw [hrew, integral_const_mul]
      calc ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ ω, (ω (i, j)) ^ 2 ∂(P N)
          = ((N + 1 : ℕ) : ℝ)⁻¹ * ∫ x : ℝ, x ^ 2 ∂((P N).map (fun ω ↦ ω (i, j))) := by
            rw [integral_map (hmp (i, j)).measurable.aemeasurable
              (continuous_pow 2).aestronglyMeasurable]
        _ = ((N + 1 : ℕ) : ℝ)⁻¹ := by rw [(hmp (i, j)).map_eq, h2, mul_one]
    exact ⟨hint1, hint2, hind, hmean, hvar⟩
  have hlaw_prob (N : ℕ) :
      IsProbabilityMeasure (empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) :=
    isProbabilityMeasure_empiricalLaw (Nat.succ_pos N) fun i ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hA N).1 i j).aemeasurable.mul_const (v N j)
  let μ_emp (N : ℕ) : ProbabilityMeasure ℝ :=
    ⟨empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N)), hlaw_prob N⟩
  let dirac0 : ProbabilityMeasure ℝ := ⟨Measure.dirac 0, inferInstance⟩
  let gauss1 : ProbabilityMeasure ℝ :=
    ⟨gaussianReal 0 (Real.toNNReal ((1 : ℝ) ^ 2 / 1)), inferInstance⟩
  have hconv_dirac : Tendsto μ_emp atTop (𝓝 dirac0) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun φ ↦ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcont0 := Metric.continuous_iff.mp φ.continuous 0 (ε / 3) (by positivity)
    rcases hcont0 with ⟨δ, hδ, hδ_lt⟩
    let Mφ : ℝ := ‖φ‖ + 1
    have hMφ : 0 < Mφ := by positivity
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (9 * Mφ) by positivity)
      (by norm_num : (1 / 4 : ℝ) < 1)
    have hN_ev : ∃ N₀ : ℕ, ∀ N ≥ N₀,
        (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ K < δ := by
      have ht : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ K)
          atTop (𝓝 0) := by
        have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        simpa using (tendsto_inv_atTop_zero.comp hsqrt_top).mul_const ((2 : ℝ) ^ K)
      exact eventually_atTop.mp ((tendsto_order.mp ht).2 δ hδ)
    rcases hN_ev with ⟨N₀, hN₀⟩
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hsqrt_lt : (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * (2 : ℝ) ^ K < δ := hN₀ N hN
    have hsupp : ∀ᵐ ω ∂(P N), ∀ i j : Fin (N + 1),
        ω (i, j) = (2 : ℝ) ^ j.val ∨ ω (i, j) = -((2 : ℝ) ^ j.val) ∨ ω (i, j) = 0 := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      have hmp := measurePreserving_eval (fun q : Fin (N + 1) × Fin (N + 1) ↦ ps6ColNu q.2.val)
        (i, j)
      have hae0 : ∀ᵐ x : ℝ ∂(ps6ColNu j.val),
          x = (2 : ℝ) ^ j.val ∨ x = -((2 : ℝ) ^ j.val) ∨ x = 0 := by
        rw [ae_iff]
        have hsub : {x : ℝ | ¬(x = (2 : ℝ) ^ j.val ∨ x = -((2 : ℝ) ^ j.val) ∨ x = 0)} =
            ({(2 : ℝ) ^ j.val, -((2 : ℝ) ^ j.val), (0 : ℝ)} : Set ℝ)ᶜ := by
          ext x; simp [not_or]
        have hm : MeasurableSet
            ({(2 : ℝ) ^ j.val, -((2 : ℝ) ^ j.val), (0 : ℝ)} : Set ℝ)ᶜ :=
          ((measurableSet_singleton _).union
            ((measurableSet_singleton _).union (measurableSet_singleton _))).compl
        rw [hsub]
        simp [ps6ColNu, hm]
      exact hmp.quasiMeasurePreserving.ae hae0
    have hrow_diff (i : Fin (N + 1)) :
        |∫ ω, φ (((A N ω).mulVec (v N)) i) ∂(P N) - φ 0| < ε := by
      let Bad : Set (Ω N) :=
        ⋃ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val), {ω | ω (i, j) ≠ 0}
      have hBad_meas : MeasurableSet Bad :=
        MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
          (measurableSet_singleton 0).compl.preimage (measurable_pi_apply (i, j))
      have hBad_le : (P N).real Bad ≤ (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K := by
        have hbu := measureReal_biUnion_finset_le (μ := P N)
          (s := Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val))
          (f := fun j ↦ {ω : Ω N | ω (i, j) ≠ 0})
        have hpt (j : Fin (N + 1)) : (P N).real {ω : Ω N | ω (i, j) ≠ 0} ≤ (1 / 4 : ℝ) ^ j.val := by
          have hmp := measurePreserving_eval (fun q : Fin (N + 1) × Fin (N + 1) ↦ ps6ColNu q.2.val)
            (i, j)
          have hpre : {ω : Ω N | ω (i, j) ≠ 0} = (fun ω ↦ ω (i, j)) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
          rw [measureReal_def, hpre, hmp.measure_preimage
            (measurableSet_singleton 0).compl.nullMeasurableSet]
          have hmeas_c : (ps6ColNu j.val) ({0}ᶜ : Set ℝ) ≤
              ENNReal.ofReal ((1 / 4 : ℝ) ^ j.val) := by
            have h0c : Measure.dirac (0 : ℝ) ({0}ᶜ : Set ℝ) = 0 := by
              rw [Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
              simp
            simp only [ps6ColNu, add_apply, smul_apply, smul_eq_mul, h0c, mul_zero, add_zero]
            have h1 : Measure.dirac ((2 : ℝ) ^ j.val) ({0}ᶜ : Set ℝ) ≤ 1 := prob_le_one
            have h2 : Measure.dirac (-((2 : ℝ) ^ j.val)) ({0}ᶜ : Set ℝ) ≤ 1 := prob_le_one
            calc ENNReal.ofReal (ps6Weight j.val) * Measure.dirac ((2 : ℝ) ^ j.val) {0}ᶜ +
                  ENNReal.ofReal (ps6Weight j.val) * Measure.dirac (-((2 : ℝ) ^ j.val)) {0}ᶜ
                ≤ ENNReal.ofReal (ps6Weight j.val) * 1 + ENNReal.ofReal (ps6Weight j.val) * 1 :=
                  add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
                    (mul_le_mul_of_nonneg_left h2 (by positivity))
              _ = ENNReal.ofReal ((1 / 4 : ℝ) ^ j.val) := by
                  simp only [mul_one,
                    ← ENNReal.ofReal_add (ps6Weight_pos _).le (ps6Weight_pos _).le]
                  congr 1; dsimp [ps6Weight]
                  rw [one_div, inv_pow]; ring
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_c).trans_eq
            (ENNReal.toReal_ofReal (by positivity))
        have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val),
            (P N).real {ω : Ω N | ω (i, j) ≠ 0} ≤
            ∑ k ∈ Finset.Ico K (K + (N + 1)), (1 / 4 : ℝ) ^ k := by
          calc ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val),
                (P N).real {ω : Ω N | ω (i, j) ≠ 0}
              ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val),
                  (1 / 4 : ℝ) ^ j.val := Finset.sum_le_sum fun j _ ↦ hpt j
            _ ≤ ∑ k ∈ Finset.Ico K (K + (N + 1)), (1 / 4 : ℝ) ^ k := by
                have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val),
                    (1 / 4 : ℝ) ^ j.val ≤ ∑ k ∈ Finset.Ico K (max K (N + 1)), (1 / 4 : ℝ) ^ k := by
                  have him : Finset.image (fun j : Fin (N + 1) ↦ j.val)
                      (Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val)) ⊆
                      Finset.Ico K (max K (N + 1)) := by
                    intro k hk
                    rcases Finset.mem_image.mp hk with ⟨j, hj, rfl⟩
                    exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2,
                      lt_of_lt_of_le j.isLt (le_max_right _ _)⟩
                  calc ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val),
                        (1 / 4 : ℝ) ^ j.val
                      = ∑ k ∈ Finset.image (fun j : Fin (N + 1) ↦ j.val)
                          (Finset.univ.filter (fun j : Fin (N + 1) ↦ K ≤ j.val)),
                          (1 / 4 : ℝ) ^ k := by
                        rw [Finset.sum_image]
                        intro a _ b _ h; exact Fin.ext h
                    _ ≤ ∑ k ∈ Finset.Ico K (max K (N + 1)), (1 / 4 : ℝ) ^ k :=
                        Finset.sum_le_sum_of_subset_of_nonneg him fun _ _ _ ↦ by positivity
                exact hbij.trans (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.Ico_subset_Ico_right (max_le (Nat.le_add_right K (N + 1))
                    (Nat.le_add_left (N + 1) K))) fun _ _ _ ↦ by positivity)
        refine hbu.trans (hsum_le.trans ?_)
        rw [Finset.sum_Ico_eq_sum_range, show K + (N + 1) - K = N + 1 by omega]
        have hgeom : ∀ m : ℕ, ∑ t ∈ Finset.range m, (1 / 4 : ℝ) ^ t ≤ 4 / 3 := fun m ↦ by
          have hid : (∑ t ∈ Finset.range m, (1 / 4 : ℝ) ^ t) * (3 / 4 : ℝ) =
              1 - (1 / 4 : ℝ) ^ m := by
            induction m with
            | zero => simp
            | succ m ih => rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
          have hnn : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
          linarith
        have hfact : ∑ t ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ (K + t) =
            (1 / 4 : ℝ) ^ K * ∑ t ∈ Finset.range (N + 1), (1 / 4 : ℝ) ^ t := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ pow_add _ K t
        rw [hfact, mul_comm ((1 / 4 : ℝ) ^ K)]
        exact mul_le_mul_of_nonneg_right (hgeom (N + 1)) (by positivity)
      let Y (ω : Ω N) : ℝ := ((A N ω).mulVec (v N)) i
      have hYm : Measurable Y := by
        simpa [Y, A, Matrix.mulVec, dotProduct] using
          Finset.measurable_fun_sum Finset.univ fun j _ ↦
            (measurable_const.mul (measurable_pi_apply (i, j))).mul measurable_const
      have hφY_int : Integrable (fun ω ↦ φ (Y ω)) (P N) :=
        (integrable_const ‖φ‖).mono' (φ.continuous.measurable.comp hYm).aestronglyMeasurable
          (.of_forall fun ω ↦ by simpa only [Real.norm_eq_abs] using φ.norm_coe_le_norm (Y ω))
      have hdom_int : Integrable (fun ω ↦ ε / 3 + Bad.indicator (fun _ ↦ 2 * Mφ) ω) (P N) :=
        (integrable_const _).add ((integrable_const (2 * Mφ)).indicator hBad_meas)
      have hae_bd : ∀ᵐ ω ∂(P N), |φ (Y ω) - φ 0| ≤
          ε / 3 + Bad.indicator (fun _ ↦ 2 * Mφ) ω := by
        refine hsupp.mono fun ω hω ↦ ?_
        by_cases hbad : ω ∈ Bad
        · rw [Set.indicator_of_mem hbad]
          have hbd1 : |φ (Y ω) - φ 0| ≤ 2 * ‖φ‖ := by
            calc |φ (Y ω) - φ 0| ≤ |φ (Y ω)| + |φ 0| := abs_sub _ _
              _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _)
              _ = 2 * ‖φ‖ := by ring
          have hnn : 0 ≤ ε / 3 := by positivity
          dsimp [Mφ]; linarith
        · rw [Set.indicator_of_notMem hbad]
          have hnot_bad : ∀ j : Fin (N + 1), K ≤ j.val → ω (i, j) = 0 := fun j hj ↦ by
            by_contra hne
            exact hbad (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, hne⟩)
          have hsum_abs : |∑ j : Fin (N + 1), ω (i, j)| ≤ (2 : ℝ) ^ K := by
            have hpt (j : Fin (N + 1)) : |ω (i, j)| ≤ if j.val < K then (2 : ℝ) ^ j.val else 0 := by
              split_ifs with hlt
              · rcases hω i j with h | h | h
                · rw [h, abs_of_pos (by positivity)]
                · rw [h, abs_neg, abs_of_pos (by positivity)]
                · rw [h, abs_zero]; positivity
              · rw [hnot_bad j (not_lt.mp hlt), abs_zero]
            have hsum_range : ∑ t ∈ Finset.range K, (2 : ℝ) ^ t ≤ (2 : ℝ) ^ K := by
              have hid : ∀ m : ℕ, ∑ t ∈ Finset.range m, (2 : ℝ) ^ t + 1 = (2 : ℝ) ^ m := fun m ↦ by
                induction m with
                | zero => simp
                | succ m ih => rw [Finset.sum_range_succ, pow_succ]; linarith
              linarith [hid K]
            have hbi : ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < K),
                (2 : ℝ) ^ j.val ≤ ∑ t ∈ Finset.range K, (2 : ℝ) ^ t := by
              calc ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < K),
                    (2 : ℝ) ^ j.val
                  = ∑ t ∈ Finset.image (fun j : Fin (N + 1) ↦ j.val)
                      (Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < K)),
                      (2 : ℝ) ^ t := by
                    rw [Finset.sum_image]
                    intro a _ b _ h; exact Fin.ext h
                _ ≤ ∑ t ∈ Finset.range K, (2 : ℝ) ^ t := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht ↦ ?_)
                      fun _ _ _ ↦ by positivity
                    rcases Finset.mem_image.mp ht with ⟨j, hj, rfl⟩
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            calc |∑ j : Fin (N + 1), ω (i, j)|
                ≤ ∑ j : Fin (N + 1), |ω (i, j)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin (N + 1), (if j.val < K then (2 : ℝ) ^ j.val else 0) :=
                  Finset.sum_le_sum fun j _ ↦ hpt j
              _ = ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ j.val < K),
                    (2 : ℝ) ^ j.val := by
                  rw [← Finset.sum_filter]
              _ ≤ (2 : ℝ) ^ K := hbi.trans hsum_range
          have hY_lt : |Y ω| < δ := by
            have hY_eq : Y ω = (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ * ∑ j : Fin (N + 1), ω (i, j) := by
              dsimp [Y, A, v, Matrix.mulVec, dotProduct]
              simp_rw [mul_one, ← Finset.mul_sum]
            rw [hY_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
            exact (mul_le_mul_of_nonneg_left hsum_abs (by positivity)).trans_lt hsqrt_lt
          have hφ_lt := hδ_lt (Y ω) (by simpa [Real.dist_eq] using hY_lt)
          rw [Real.dist_eq] at hφ_lt
          linarith
      have hdiff_int : |∫ ω, φ (Y ω) ∂(P N) - φ 0| ≤
          ∫ ω, |φ (Y ω) - φ 0| ∂(P N) := by
        have hc : ∫ _ : Ω N, φ 0 ∂(P N) = φ 0 := by simp [integral_const, probReal_univ]
        conv_lhs => rw [← hc, ← integral_sub hφY_int (integrable_const (φ 0))]
        exact abs_integral_le_integral_abs
      have hint_mono : ∫ ω, |φ (Y ω) - φ 0| ∂(P N) ≤
          ε / 3 + 2 * Mφ * (P N).real Bad := by
        have h1 : ∫ ω, |φ (Y ω) - φ 0| ∂(P N) ≤
            ∫ ω, (ε / 3 + Bad.indicator (fun _ ↦ 2 * Mφ) ω) ∂(P N) :=
          integral_mono_ae (hφY_int.sub (integrable_const _)).norm hdom_int hae_bd
        have h2 : ∫ ω, (ε / 3 + Bad.indicator (fun _ ↦ 2 * Mφ) ω) ∂(P N) =
            ε / 3 + 2 * Mφ * (P N).real Bad := by
          rw [integral_add (integrable_const _) ((integrable_const (2 * Mφ)).indicator hBad_meas),
            integral_const, probReal_univ, one_smul, integral_indicator hBad_meas,
            setIntegral_const, smul_eq_mul, mul_comm _ (2 * Mφ)]
        exact h1.trans_eq h2
      have hbd_eps : ε / 3 + 2 * Mφ * (P N).real Bad < ε := by
        have hmul : 2 * Mφ * (P N).real Bad ≤ 2 * Mφ * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hBad_le (by positivity)
        have hlt : 2 * Mφ * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K) < (8 / 27 : ℝ) * ε := by
          have h1 : 2 * Mφ * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ K) <
              2 * Mφ * ((4 / 3 : ℝ) * (ε / (9 * Mφ))) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hK (by norm_num)) (by positivity)
          refine h1.trans_eq ?_
          field_simp [hMφ.ne']; ring
        linarith
      exact hdiff_int.trans_lt (hint_mono.trans_lt hbd_eps)
    have hemp_int : ∫ x : ℝ, φ x ∂(empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N))) =
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
          ∫ ω, φ (((A N ω).mulVec (v N)) i) ∂(P N) := by
      have hm (i : Fin (N + 1)) : AEMeasurable (fun ω ↦ ((A N ω).mulVec (v N)) i) (P N) :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
          ((hA N).1 i j).aemeasurable.mul_const (v N j)
      have hint_map (i : Fin (N + 1)) :
          Integrable (φ : ℝ → ℝ) ((P N).map (fun ω ↦ ((A N ω).mulVec (v N)) i)) :=
        (integrable_map_measure φ.continuous.measurable.aestronglyMeasurable (hm i)).mpr <|
          (integrable_const ‖φ‖).mono'
            (φ.continuous.measurable.comp_aemeasurable (hm i)).aestronglyMeasurable
            (.of_forall fun ω ↦ by
              simpa only [Real.norm_eq_abs, Function.comp_apply] using φ.norm_coe_le_norm _)
      rw [empiricalLaw_def, integral_smul_measure, integral_finsetSum_measure fun i _ ↦ hint_map i]
      simp only [ENNReal.toReal_inv, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦
        integral_map (hm i) φ.continuous.measurable.aestronglyMeasurable
    have h0_avg : φ 0 = ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (N + 1), φ 0 := by
      have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ hNp, one_mul]
    rw [Real.dist_eq, show (μ_emp N : Measure ℝ) =
        empiricalLaw (P N) (fun ω ↦ (A N ω).mulVec (v N)) from rfl,
      show (dirac0 : Measure ℝ) = Measure.dirac 0 from rfl,
      integral_dirac, hemp_int]
    conv_lhs => enter [1, 2]; rw [h0_avg]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), ← Finset.sum_sub_distrib]
    have htri : ((N + 1 : ℕ) : ℝ)⁻¹ * |∑ i : Fin (N + 1),
        (∫ ω, φ (((A N ω).mulVec (v N)) i) ∂(P N) - φ 0)| ≤
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
          |∫ ω, φ (((A N ω).mulVec (v N)) i) ∂(P N) - φ 0| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hlt_avg : ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1),
        |∫ ω, φ (((A N ω).mulVec (v N)) i) ∂(P N) - φ 0| <
        ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (N + 1), ε :=
      mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        hrow_diff i) (by positivity)
    refine htri.trans_lt (hlt_avg.trans_eq ?_)
    have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hNp, one_mul]
  have hsq : Tendsto (fun N : ℕ ↦ vecSecondMoment (v N)) atTop (𝓝 ((1 : ℝ) ^ 2)) := by
    refine tendsto_const_nhds.congr fun N ↦ ?_
    have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [v, vecSecondMoment_def, one_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).symm
  have hlp (N : ℕ) : ((N + 1 : ℕ) : ℝ)⁻¹ * vecLpSum (2 + 2 * α) (v N) ≤ 1 := by
    have hNp : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [v, vecLpSum_def, abs_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact (inv_mul_cancel₀ hNp).le
  refine ⟨Ω, inferInstance, P, hP_inst, fun N ↦ N + 1, fun N ↦ N + 1, 1, 1, 1, A, v,
    one_pos, one_pos, tendsto_add_atTop_nat 1,
    fun N ↦ ⟨Nat.succ_pos N, Nat.succ_pos N, div_self (by positivity)⟩, hA, hsq, hlp,
    hlaw_prob, μ_emp, dirac0, gauss1, fun _ ↦ rfl, rfl, rfl, hconv_dirac, fun hbad ↦ ?_⟩
  have heq_pm : dirac0 = gauss1 := tendsto_nhds_unique hconv_dirac hbad
  have heq : Measure.dirac (0 : ℝ) = gaussianReal 0 1 := by
    have h := congrArg ProbabilityMeasure.toMeasure heq_pm
    simpa [dirac0, gauss1] using h
  have hchar := congr_fun (congr_arg charFun heq) 1
  rw [charFun_dirac, charFun_gaussianReal] at hchar
  have hre := congrArg Complex.re hchar
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, Complex.one_re,
    Complex.ofReal_one, one_mul, NNReal.coe_one, one_pow, mul_one, zero_sub] at hre
  rw [show -((1 : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_exp,
    Complex.ofReal_re] at hre
  have hlt : Real.exp (-1 / 2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

end Papers.arxiv_2305_08754
