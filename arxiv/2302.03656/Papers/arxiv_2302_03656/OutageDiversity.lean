module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Revealing the Impact of SIC in NOMA-ISAC", arXiv:2302.03656 (v1),
   https://arxiv.org/abs/2302.03656. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_03656/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2302_03656.ChannelModel
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Asymptotics.Theta
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus

/-!
# Rayleigh Channel Matrix Ensemble and Outage Probability Diversity Orders

Formalizes the independent Rayleigh fading channel matrix ensemble and the high-SNR outage
probability (OP) decay rates `Θ(p_c^{-M K})` and diversity orders `M K` for the communication
sum-rate under C-SIC and S-SIC in uplink NOMA-ISAC (Ouyang, Liu, Yang, `arXiv:2302.03656v1`,
Sections II-A, III-A2 Theorem 2, and III-B1 Theorem 4).

## Main declarations

* `colsToMatrix`, `rayleighChannelMatrixMeasure`, `stdRayleighChannelMatrixMeasure`,
  `map_mul_diagonal_sqrt_stdRayleighChannelMatrixMeasure`: Rayleigh channel matrix laws and
  right-diagonal variance scaling.
* `posSemidef_ofReal_smul_mul_conjTranspose`, `iIndepFun_norm_sq_stdProperComplexGaussian`,
  `posDef_one_add_smul_mul_conjTranspose`, `posDef_det_re_le_det_re`, `posDef_det_re_le_prod_diag`:
  Loewner determinant monotonicity, Hadamard's inequality, and norm-square independence.
* `outageProbCSIC`, `outageProbCSIC_bounds`, `outageProbCSIC_pos`, `outageProbCSIC_isTheta_rpow`,
  `tendsto_neg_log_outageProbCSIC_div_log`, `outageProbSSIC`, `outageProbSSIC_sandwich`,
  `outageProbSSIC_isTheta_rpow`, `tendsto_neg_log_outageProbSSIC_div_log`: C-SIC and S-SIC outage
  probabilities, finite-SNR bounds, `Θ(p_c^{-M K})` decay, and diversity order `M K`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Asymptotics ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

namespace Papers.arxiv_2302_03656

/-! ### 1. Rayleigh Fading Channel Matrix Ensemble -/

/-- Reshapes a `K`-tuple of `M`-dimensional column vectors into an `M × K` complex matrix. -/
def colsToMatrix (M K : ℕ) (cols : Fin K → Fin M → ℂ) : Matrix (Fin M) (Fin K) ℂ :=
  Matrix.of fun m k ↦ cols k m

/-- Definitional unfolding of `colsToMatrix`. -/
theorem colsToMatrix_def (M K : ℕ) (cols : Fin K → Fin M → ℂ) :
    colsToMatrix M K cols = Matrix.of fun m k ↦ cols k m := (rfl)

/-- Entrywise evaluation of `colsToMatrix`. -/
@[simp, grind =]
theorem colsToMatrix_apply (M K : ℕ) (cols : Fin K → Fin M → ℂ) (m : Fin M) (k : Fin K) :
    colsToMatrix M K cols m k = cols k m := (rfl)

/-- `colsToMatrix M K` is Borel measurable. -/
theorem measurable_colsToMatrix (M K : ℕ) : Measurable (colsToMatrix M K) := by
  unfold colsToMatrix; fun_prop

/-- The law of an `M × K` Rayleigh fading channel matrix `H` whose columns `h_k` are
independent proper complex Gaussian vectors `CN(0, α_k I_M)`. -/
def rayleighChannelMatrixMeasure (M : ℕ) {K : ℕ} (α : Fin K → ℝ) :
    Measure (Matrix (Fin M) (Fin K) ℂ) :=
  (Measure.pi fun k : Fin K ↦ TauCeti.Probability.properComplexGaussianMeasure 0
    ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map (colsToMatrix M K)

/-- Definitional unfolding of `rayleighChannelMatrixMeasure`. -/
theorem rayleighChannelMatrixMeasure_def (M : ℕ) {K : ℕ} (α : Fin K → ℝ) :
    rayleighChannelMatrixMeasure M α =
      (Measure.pi fun k : Fin K ↦ TauCeti.Probability.properComplexGaussianMeasure 0
        ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).map (colsToMatrix M K) := (rfl)

/-- `rayleighChannelMatrixMeasure M α` is a probability measure for any variance vector `α`. -/
instance isProbabilityMeasure_rayleighChannelMatrixMeasure (M : ℕ) {K : ℕ} (α : Fin K → ℝ) :
    IsProbabilityMeasure (rayleighChannelMatrixMeasure M α) := by
  rw [rayleighChannelMatrixMeasure_def]; infer_instance

/-- The standard `M × K` Rayleigh fading channel matrix law with i.i.d. `CN(0, 1)` entries. -/
def stdRayleighChannelMatrixMeasure (M K : ℕ) : Measure (Matrix (Fin M) (Fin K) ℂ) :=
  rayleighChannelMatrixMeasure M (fun _ : Fin K ↦ 1)

/-- Definitional unfolding of `stdRayleighChannelMatrixMeasure`. -/
theorem stdRayleighChannelMatrixMeasure_def (M K : ℕ) :
    stdRayleighChannelMatrixMeasure M K =
      rayleighChannelMatrixMeasure M (fun _ : Fin K ↦ 1) := (rfl)

/-- Scaling the columns of a standard Rayleigh matrix on the right by `diag(√α_1, ..., √α_K)`
produces the Rayleigh channel law with path-loss variances `α_1, ..., α_K`. -/
theorem map_mul_diagonal_sqrt_stdRayleighChannelMatrixMeasure (M : ℕ) {K : ℕ}
    {α : Fin K → ℝ} (hα : ∀ k, 0 ≤ α k) :
    (stdRayleighChannelMatrixMeasure M K).map
        (fun H ↦ H * Matrix.diagonal fun k ↦ (Real.sqrt (α k) : ℂ)) =
      rayleighChannelMatrixMeasure M α := by
  let d : Fin K → ℂ := fun k ↦ (Real.sqrt (α k) : ℂ)
  have hmeas_mul : Measurable fun H : Matrix (Fin M) (Fin K) ℂ ↦ H * Matrix.diagonal d :=
    measurable_pi_iff.mpr fun m ↦ measurable_pi_iff.mpr fun k ↦ by
      simp only [Matrix.mul_diagonal]; fun_prop
  have hmeas_col (k : Fin K) :
      Measurable fun z : Fin M → ℂ ↦ (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z :=
    measurable_pi_iff.mpr fun m ↦ by
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]; fun_prop
  rw [stdRayleighChannelMatrixMeasure_def, rayleighChannelMatrixMeasure_def,
    rayleighChannelMatrixMeasure_def, Measure.map_map hmeas_mul (measurable_colsToMatrix M K)]
  simp only [Complex.ofReal_one, one_smul]
  have hcomp : ((fun H : Matrix (Fin M) (Fin K) ℂ ↦ H * Matrix.diagonal d) ∘ colsToMatrix M K) =
      colsToMatrix M K ∘ fun cols k ↦ (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ cols k := by
    ext cols m k; simp only [Function.comp_apply, colsToMatrix, Matrix.mul_diagonal,
      Matrix.of_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; ring
  have hmeas_pi : Measurable fun cols : Fin K → Fin M → ℂ ↦
      fun k ↦ (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ cols k :=
    measurable_pi_iff.mpr fun k ↦ (hmeas_col k).comp (measurable_pi_apply k)
  have hpi : (Measure.pi fun k : Fin K ↦
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        fun z : Fin M → ℂ ↦ (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z) =
      (Measure.pi fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1).map
        fun cols k ↦ (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ cols k :=
    (Measure.pi_map_pi fun k ↦ (hmeas_col k).aemeasurable).symm
  rw [hcomp, ← Measure.map_map (measurable_colsToMatrix M K) hmeas_pi, ← hpi]; congr 2; funext k
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
    Matrix.PosSemidef.one (d k • (1 : Matrix (Fin M) (Fin M) ℂ)) 0
  simp only [Matrix.mulVec_zero, add_zero] at haff; rw [haff]; congr 1
  have hd_sq : d k * star (d k) = (α k : ℂ) := by
    change (Real.sqrt (α k) : ℂ) * star (Real.sqrt (α k) : ℂ) = (α k : ℂ)
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt (hα k)]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul]; rw [mul_comm, hd_sq]

/-- For `c ≥ 0`, scaling `H * Hᴴ` by `(c : ℂ)` yields a positive semidefinite Hermitian matrix. -/
theorem posSemidef_ofReal_smul_mul_conjTranspose {M K : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (H : Matrix (Fin M) (Fin K) ℂ) : ((c : ℂ) • (H * Hᴴ)).PosSemidef :=
  posSemidef_ofReal_smul hc (Matrix.posSemidef_self_mul_conjTranspose H)

/-- The squared moduli `‖z_m‖²` of the coordinates of a standard proper complex Gaussian vector
`z ~ CN(0, I_M)` are mutually independent. -/
theorem iIndepFun_norm_sq_stdProperComplexGaussian (M : ℕ) :
    iIndepFun (fun m : Fin M ↦ fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2)
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1) := by
  let μ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1
  let L : (Fin M → ℂ) →L[ℝ] (Fin M → Fin 2 → ℝ) :=
    ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.pi fun i : Fin 2 ↦
      if i = 0 then Complex.reCLM.comp (ContinuousLinearMap.proj m)
      else Complex.imCLM.comp (ContinuousLinearMap.proj m)
  have hgauss : HasGaussianLaw (fun z : Fin M → ℂ ↦ fun m : Fin M ↦ ![(z m).re, (z m).im]) μ := by
    have hL : (L : (Fin M → ℂ) → (Fin M → Fin 2 → ℝ)) = fun z m ↦ ![(z m).re, (z m).im] := by
      ext z m i; fin_cases i <;> simp [L]
    rw [← hL]; exact (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun L
  have hind_pair : iIndepFun (fun m : Fin M ↦ fun z : Fin M → ℂ ↦ ![(z m).re, (z m).im]) μ := by
    refine hgauss.iIndepFun_of_covariance_eval fun m₁ m₂ hm k₁ k₂ ↦ ?_
    have hcov := ProbabilityTheory.covariance_eval_multivariateGaussian
      (μ := TauCeti.complexToRealEuclidean (Fin M) 0)
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).2 Matrix.PosSemidef.one)
    have hmap :=
      TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure (0 : Fin M → ℂ) 1
    have hcov_map (x y : Fin M ⊕ Fin M) :
        covariance (fun z : Fin M → ℂ ↦ (TauCeti.complexToRealEuclidean (Fin M) z).ofLp x)
          (fun z : Fin M → ℂ ↦ (TauCeti.complexToRealEuclidean (Fin M) z).ofLp y) μ =
          TauCeti.Probability.complexGaussianRealCovariance 1 x y := by
      have h := hcov x y; rw [← hmap, covariance_map (by fun_prop) (by fun_prop) (by fun_prop)] at h
      exact h
    fin_cases k₁ <;> fin_cases k₂
    · simpa [TauCeti.complexToRealEuclidean_apply, hm] using hcov_map (.inl m₁) (.inl m₂)
    · simpa [TauCeti.complexToRealEuclidean_apply, hm] using hcov_map (.inl m₁) (.inr m₂)
    · simpa [TauCeti.complexToRealEuclidean_apply, hm] using hcov_map (.inr m₁) (.inl m₂)
    · simpa [TauCeti.complexToRealEuclidean_apply, hm] using hcov_map (.inr m₁) (.inr m₂)
  have heq : (fun m : Fin M ↦ fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) =
      fun m ↦ (fun v : Fin 2 → ℝ ↦ v 0 ^ 2 + v 1 ^ 2) ∘
        (fun z : Fin M → ℂ ↦ ![(z m).re, (z m).im]) := by
    ext m z; simp [Complex.sq_norm, Complex.normSq_apply, ← pow_two]
  rw [heq]; exact hind_pair.comp (fun _ ↦ fun v : Fin 2 → ℝ ↦ v 0 ^ 2 + v 1 ^ 2) fun _ ↦ by fun_prop

private theorem rayleigh_measureReal_forall_norm_sq_lt {M K : ℕ} {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) {u : ℝ} (hu : 0 ≤ u) :
    (rayleighChannelMatrixMeasure M α).real
      {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < u} =
      ∏ k : Fin K, (1 - Real.exp (-(u / α k))) ^ M := by
  have hcol (k : Fin K) :
      (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ)
          ((α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).real
        {z : Fin M → ℂ | ∀ m : Fin M, ‖z m‖ ^ 2 < u} = (1 - Real.exp (-(u / α k))) ^ M := by
    let μ₀ := TauCeti.Probability.properComplexGaussianMeasure (0 : Fin M → ℂ) 1
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin M → ℂ)
      Matrix.PosSemidef.one ((Real.sqrt (α k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) 0
    have ha_sq : ((Real.sqrt (α k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) * 1 *
        ((Real.sqrt (α k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ =
        (α k : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) := by
      have hsq : (Real.sqrt (α k) : ℂ) * star (Real.sqrt (α k) : ℂ) = (α k : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hα k).le]
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, smul_smul]; rw [mul_comm, hsq]
    simp only [Matrix.mulVec_zero, add_zero, ha_sq] at haff
    have hmeas_set : MeasurableSet {z : Fin M → ℂ | ∀ m : Fin M, ‖z m‖ ^ 2 < u} := by
      have heq : {z : Fin M → ℂ | ∀ m : Fin M, ‖z m‖ ^ 2 < u} =
          ⋂ m : Fin M, (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ⁻¹' Set.Iio u := by ext z; simp
      rw [heq]; exact MeasurableSet.iInter fun m ↦ measurableSet_Iio.preimage (by fun_prop)
    have hmeas_scale : Measurable fun z : Fin M → ℂ ↦
        ((Real.sqrt (α k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z :=
      measurable_pi_iff.mpr fun m ↦ by
        simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply]; fun_prop
    rw [← haff, map_measureReal_apply hmeas_scale hmeas_set]
    have hpre : ((fun z : Fin M → ℂ ↦
          ((Real.sqrt (α k) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ z) ⁻¹'
          {z : Fin M → ℂ | ∀ m : Fin M, ‖z m‖ ^ 2 < u}) =
          ⋂ m : Fin M, (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ⁻¹' Set.Iio (u / α k) := by
      ext z; simp only [mem_preimage, mem_ofPred_eq, Matrix.smul_mulVec, Matrix.one_mulVec,
        Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hα k).le, mem_iInter,
        mem_Iio, lt_div_iff₀' (hα k)]
    have hind_eq : μ₀ (⋂ m : Fin M, (fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ⁻¹' Set.Iio (u / α k)) =
        ∏ m : Fin M, μ₀ ((fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ⁻¹' Set.Iio (u / α k)) :=
      (iIndepFun_norm_sq_stdProperComplexGaussian M).meas_iInter
        (fun m ↦ measurableSet_Iio.preimage (comap_measurable _))
    have hcoord (m : Fin M) :
        μ₀.real ((fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) ⁻¹' Set.Iio (u / α k)) =
          1 - Real.exp (-(u / α k)) := by
      have hmeas_m : Measurable fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2 := by fun_prop
      rw [measureReal_def, ← Measure.map_apply hmeas_m measurableSet_Iio]
      have hlaw := TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure
        (0 : Fin M → ℂ) Matrix.PosSemidef.one m
      simp only [Pi.zero_apply, sub_zero, Matrix.one_apply_eq, Complex.one_re, one_mul] at hlaw
      have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
      rw [show (μ₀.map fun z : Fin M → ℂ ↦ ‖z m‖ ^ 2) = expMeasure 1 from
          hlaw.trans Measure.map_id', ← measureReal_def,
        show Set.Iio (u / α k) = Set.Iic (u / α k) \ {u / α k} from Set.Iic_sdiff_right.symm,
        measureReal_sdiff (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
          (measurableSet_singleton _) (measure_ne_top _ _),
        measureReal_def (s := {u / α k}), measure_singleton, ENNReal.toReal_zero, sub_zero,
        ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
        TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one (u / α k),
        ite_eq_left (div_nonneg hu (hα k).le), one_mul]
    rw [hpre, measureReal_def, hind_eq]
    simp_rw [ENNReal.toReal_prod, ← measureReal_def, hcoord, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  have hmeas_mat : MeasurableSet {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < u} := by
    have heq : {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < u} =
        ⋂ m : Fin M, ⋂ k : Fin K,
          (fun H : Matrix (Fin M) (Fin K) ℂ ↦ ‖H m k‖ ^ 2) ⁻¹' Set.Iio u := by ext H; simp
    rw [heq]; exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun k ↦
      measurableSet_Iio.preimage (by fun_prop)
  rw [rayleighChannelMatrixMeasure_def,
    map_measureReal_apply (measurable_colsToMatrix M K) hmeas_mat]
  have hpre : (colsToMatrix M K ⁻¹'
      {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < u}) =
      Set.univ.pi fun k : Fin K ↦ {z : Fin M → ℂ | ∀ m : Fin M, ‖z m‖ ^ 2 < u} := by
    ext cols; simp only [mem_preimage, mem_ofPred_eq, mem_univ_pi, colsToMatrix, Matrix.of_apply]
    exact forall_comm
  rw [hpre, measureReal_def, Measure.pi_pi]; simp_rw [ENNReal.toReal_prod, ← measureReal_def, hcol]

/-! ### 2. Matrix Determinant Bounds & Outage Probability Diversity Orders -/

/-- For `p ≥ 0`, `I_M + p H Hᴴ` is Hermitian positive definite. -/
theorem posDef_one_add_smul_mul_conjTranspose {M K : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (H : Matrix (Fin M) (Fin K) ℂ) :
    ((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).PosDef :=
  Matrix.PosDef.one.add_posSemidef (posSemidef_ofReal_smul_mul_conjTranspose hp H)

private theorem finset_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' := Finset.mem_insert_self a s
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a ha') (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a ha').trans (hfg a ha'))

private theorem finset_prod_lt_prod {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i < g i) : ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simpa using hfg a (Finset.mem_insert_self a ∅)
    · exact mul_lt_mul'' (hfg a (Finset.mem_insert_self a _))
        (ih hs' (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
          (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
        (hf a (Finset.mem_insert_self a _))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem one_add_sum_le_prod_one_add {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have _ := hf a (Finset.mem_insert_self a s); have _ := Finset.sum_nonneg hs0
    rw [Finset.sum_insert ha, Finset.prod_insert ha]; nlinarith [ih hs0]

private theorem one_add_trace_re_le_det_re {M : ℕ} {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.PosSemidef) : 1 + B.trace.re ≤ ((1 : Matrix (Fin M) (Fin M) ℂ) + B).det.re := by
  have hA : (1 + B).PosDef := Matrix.PosDef.one.add_posSemidef hB
  let hH := hA.isHermitian
  have heig (m : Fin M) : 1 ≤ hH.eigenvalues m := by
    rw [hH.eigenvalues_eq m]; let v : Fin M → ℂ := ⇑(hH.eigenvectorBasis m)
    have hv : (star v ⬝ᵥ v).re = 1 := by
      have hinner : inner ℂ (hH.eigenvectorBasis m) (hH.eigenvectorBasis m) = (1 : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1 m]; simp
      rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
      simpa [v, dotProduct_comm] using congrArg Complex.re hinner
    have hsplit : (star v ⬝ᵥ ((1 + B) *ᵥ v)).re = (star v ⬝ᵥ v).re + (star v ⬝ᵥ (B *ᵥ v)).re := by
      rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Complex.add_re]
    have hBv := hB.re_dotProduct_nonneg v; simp only [RCLike.re_to_complex] at hBv ⊢; linarith
  have htr : (1 + B).trace.re = ∑ m : Fin M, hH.eigenvalues m := by
    simpa using congrArg Complex.re hH.trace_eq_sum_eigenvalues
  have hdet : (1 + B).det.re = ∏ m : Fin M, hH.eigenvalues m := by
    have hd := congrArg Complex.re hH.det_eq_prod_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at hd
    rw [← Complex.ofReal_prod, Complex.ofReal_re] at hd; exact hd
  have hsum_sub : ∑ m : Fin M, (hH.eigenvalues m - 1) = B.trace.re := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← htr]; simp [Matrix.trace_add]
  rw [hdet, ← hsum_sub]
  simpa using one_add_sum_le_prod_one_add Finset.univ fun m _ ↦ sub_nonneg.mpr (heig m)

private theorem one_add_mul_sum_norm_sq_le_det_re {M K : ℕ} {p : ℝ} (hp : 0 ≤ p)
    (H : Matrix (Fin M) (Fin K) ℂ) :
    1 + p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2 ≤
      ((1 : Matrix (Fin M) (Fin M) ℂ) + (p : ℂ) • (H * Hᴴ)).det.re := by
  have htr : ((p : ℂ) • (H * Hᴴ)).trace.re = p * ∑ m : Fin M, ∑ k : Fin K, ‖H m k‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; rw [← Complex.mul_re, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  rw [← htr]; exact one_add_trace_re_le_det_re (posSemidef_ofReal_smul_mul_conjTranspose hp H)

/-- Loewner determinant monotonicity for complex Hermitian matrices: if `A` is positive definite
and `B - A` is positive semidefinite, then `Re(det A) ≤ Re(det B)`. -/
theorem posDef_det_re_le_det_re {M : ℕ} {A B : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) (hBA : (B - A).PosSemidef) : A.det.re ≤ B.det.re :=
  (hA.posSemidef.det_le_det (Matrix.le_iff.mpr hBA)).1

/-- Hadamard's determinant inequality for complex positive definite matrices:
`Re(det A) ≤ ∏ m, Re(A m m)`. -/
theorem posDef_det_re_le_prod_diag {M : ℕ} {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.PosDef) : A.det.re ≤ ∏ m : Fin M, (A m m).re :=
  hA.posSemidef.re_det_le_prod_re_diag

/-- Outage probability of the communication sum-rate under communications-centric SIC (C-SIC). -/
def outageProbCSIC (M : ℕ) {K : ℕ} (α : Fin K → ℝ) (p_c targetRate : ℝ) : ℝ :=
  (rayleighChannelMatrixMeasure M α).real
    {H | Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) <
      targetRate}

/-- Definitional unfolding of `outageProbCSIC`. -/
theorem outageProbCSIC_def (M : ℕ) {K : ℕ} (α : Fin K → ℝ) (p_c targetRate : ℝ) :
    outageProbCSIC M α p_c targetRate =
      (rayleighChannelMatrixMeasure M α).real
        {H | Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) <
          targetRate} := (rfl)

/-- Outage probability of the communication sum-rate under sensing-centric SIC (S-SIC). -/
def outageProbSSIC (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ)
    (p_c targetRate : ℝ) : ℝ :=
  (rayleighChannelMatrixMeasure M α).real
    {H | (1 / (L : ℝ)) * ∑ l : Fin L,
      Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
        ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) < targetRate}

/-- Definitional unfolding of `outageProbSSIC`. -/
theorem outageProbSSIC_def (M : ℕ) {K L : ℕ} (α : Fin K → ℝ) (ϱ_sq : Fin L → ℝ)
    (p_c targetRate : ℝ) :
    outageProbSSIC M α ϱ_sq p_c targetRate =
      (rayleighChannelMatrixMeasure M α).real
        {H | (1 / (L : ℝ)) * ∑ l : Fin L,
          Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) +
            ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) < targetRate} := (rfl)

/-- Finite-SNR product upper and lower bounds for the C-SIC outage probability. -/
theorem outageProbCSIC_bounds {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) {p_c targetRate : ℝ} (hp : 0 < p_c) (hR : 0 < targetRate) :
    (∏ k : Fin K,
        (1 - Real.exp (-(((2 : ℝ) ^ (targetRate / M) - 1) / ((M : ℝ) * K) / (α k * p_c)))) ^ M) ≤
      outageProbCSIC M α p_c targetRate ∧
    outageProbCSIC M α p_c targetRate ≤
      ∏ k : Fin K, (1 - Real.exp (-(((2 : ℝ) ^ targetRate - 1) / (α k * p_c)))) ^ M := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩; have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have h1_lt_2R : 1 < (2 : ℝ) ^ targetRate := Real.one_lt_rpow (by norm_num) hR
  have h1_lt_2RM : 1 < (2 : ℝ) ^ (targetRate / M) :=
    Real.one_lt_rpow (by norm_num) (div_pos hR hM_pos)
  let δ := ((2 : ℝ) ^ (targetRate / M) - 1) / ((M : ℝ) * K)
  have hδ_pos : 0 < δ := div_pos (by linarith) (mul_pos hM_pos hK_pos)
  have hsub_lo : {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < δ / p_c} ⊆
      {H | Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) <
        targetRate} := by
    intro H hH; simp only [Set.mem_ofPred_eq] at hH ⊢
    have hA := posDef_one_add_smul_mul_conjTranspose hp.le H
    have hdet_pos : 0 < (1 + (p_c : ℂ) • (H * Hᴴ)).det.re := by
      simpa using (RCLike.pos_iff.mp hA.det_pos).1
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hdet_pos]
    have hdiag (m : Fin M) :
        (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)) m m).re <
          (2 : ℝ) ^ (targetRate / M) := by
      have hre : (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)) m m).re =
          1 + p_c * ∑ k : Fin K, ‖H m k‖ ^ 2 := by
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul,
          Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
        congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Complex.mul_re, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re]
      rw [hre]
      have hsum_lt : ∑ k : Fin K, ‖H m k‖ ^ 2 < (K : ℝ) * (δ / p_c) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ ↦ hH m k
      have hK_mul : p_c * ((K : ℝ) * (δ / p_c)) ≤ (2 : ℝ) ^ (targetRate / M) - 1 := by
        have heq : p_c * ((K : ℝ) * (δ / p_c)) = ((2 : ℝ) ^ (targetRate / M) - 1) / M := by
          dsimp [δ]; field_simp [hp.ne', hK_pos.ne', hM_pos.ne']
        rw [heq]; exact div_le_self (by linarith) (by exact_mod_cast hM)
      nlinarith
    have hprod_lt := finset_prod_lt_prod Finset.univ Finset.univ_nonempty
      (fun m _ ↦ (RCLike.nonneg_iff.mp hA.posSemidef.diag_nonneg).1) (fun m _ ↦ hdiag m)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), div_mul_cancel₀ _ hM_pos.ne'] at hprod_lt
    exact (posDef_det_re_le_prod_diag hA).trans_lt hprod_lt
  have hsub_hi :
      {H | Real.logb 2 (((1 : Matrix (Fin M) (Fin M) ℂ) + (p_c : ℂ) • (H * Hᴴ)).det.re) <
        targetRate} ⊆
      {H : Matrix (Fin M) (Fin K) ℂ | ∀ m k, ‖H m k‖ ^ 2 < ((2 : ℝ) ^ targetRate - 1) / p_c} := by
    intro H hH m k; simp only [Set.mem_ofPred_eq] at hH
    have hA := posDef_one_add_smul_mul_conjTranspose hp.le H
    have hdet_pos : 0 < (1 + (p_c : ℂ) • (H * Hᴴ)).det.re := by
      simpa using (RCLike.pos_iff.mp hA.det_pos).1
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hdet_pos] at hH
    have hle : ‖H m k‖ ^ 2 ≤ ∑ m' : Fin M, ∑ k' : Fin K, ‖H m' k'‖ ^ 2 :=
      (Finset.single_le_sum (f := fun k' ↦ ‖H m k'‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun m' ↦ ∑ k' : Fin K, ‖H m' k'‖ ^ 2)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m))
    have hsum_lt :
        ∑ m' : Fin M, ∑ k' : Fin K, ‖H m' k'‖ ^ 2 < ((2 : ℝ) ^ targetRate - 1) / p_c := by
      rw [lt_div_iff₀' hp]; linarith [one_add_mul_sum_norm_sq_le_det_re hp.le H]
    exact hle.trans_lt hsum_lt
  refine ⟨?_, ?_⟩
  · have h1 := measureReal_mono hsub_lo (measure_ne_top (rayleighChannelMatrixMeasure M α) _)
    rw [rayleigh_measureReal_forall_norm_sq_lt hα (div_nonneg hδ_pos.le hp.le)] at h1
    exact (le_of_eq (Finset.prod_congr rfl fun k _ ↦ by congr 3; dsimp [δ]; ring)).trans h1
  · have h2 := measureReal_mono hsub_hi (measure_ne_top (rayleighChannelMatrixMeasure M α) _)
    rw [rayleigh_measureReal_forall_norm_sq_lt hα (div_nonneg (by linarith) hp.le)] at h2
    exact h2.trans (le_of_eq (Finset.prod_congr rfl fun k _ ↦ by congr 3; ring))

/-- Positivity of the C-SIC outage probability for `M, K ≥ 1`, `α_k > 0`, `p_c > 0`, and `R > 0`. -/
theorem outageProbCSIC_pos {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) {p_c targetRate : ℝ} (hp : 0 < p_c) (hR : 0 < targetRate) :
    0 < outageProbCSIC M α p_c targetRate := by
  refine lt_of_lt_of_le (Finset.prod_pos fun k _ ↦ pow_pos ?_ M)
    (outageProbCSIC_bounds hM hK hα hp hR).1
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos (div_pos
    (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hR (by positivity))))
    (by positivity)) (mul_pos (hα k) hp))))

/-- **Outage probability `Θ(p_c^{-M K})` decay under C-SIC**: for `M, K ≥ 1`, positive path losses
`α_k > 0`, and positive target rate `R > 0`, the C-SIC outage probability is asymptotically
proportional to `p_c^{-M K}` as `p_c → ∞`. -/
theorem outageProbCSIC_isTheta_rpow {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) {α : Fin K → ℝ}
    (hα : ∀ k, 0 < α k) {targetRate : ℝ} (hR : 0 < targetRate) :
    (fun p_c ↦ outageProbCSIC M α p_c targetRate) =Θ[atTop]
      (fun p_c ↦ p_c ^ (-(M * K : ℝ))) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  let δ := ((2 : ℝ) ^ (targetRate / M) - 1) / ((M : ℝ) * K); let η := (2 : ℝ) ^ targetRate - 1
  have hδ_pos : 0 < δ :=
    div_pos (sub_pos.mpr (Real.one_lt_rpow (by norm_num) (div_pos hR hM_pos)))
      (mul_pos hM_pos hK_pos)
  have hη_pos : 0 < η := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hR)
  let C₁ := ∏ k : Fin K, (δ / (2 * α k)) ^ M; let C₂ := ∏ k : Fin K, (η / α k) ^ M
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun k _ ↦ pow_pos (div_pos hδ_pos (by linarith [hα k])) M
  let B : ℝ := max 1 (Finset.univ.sup' Finset.univ_nonempty fun k : Fin K ↦ δ / α k)
  have hev : ∀ᶠ p_c in atTop,
      C₁ * p_c ^ (-(M * K : ℝ)) ≤ outageProbCSIC M α p_c targetRate ∧
      outageProbCSIC M α p_c targetRate ≤ C₂ * p_c ^ (-(M * K : ℝ)) := by
    filter_upwards [eventually_ge_atTop B] with p_c hpB
    have hp : 0 < p_c := zero_lt_one.trans_le ((le_max_left _ _).trans hpB)
    obtain ⟨hlo, hhi⟩ := outageProbCSIC_bounds hM hK hα hp hR
    have hprod_mul (c : Fin K → ℝ) :
        (∏ k : Fin K, (c k) ^ M) * p_c ^ (-(M * K : ℝ)) = ∏ k : Fin K, (c k * p_c⁻¹) ^ M := by
      have hrpow : (p_c⁻¹ ^ M) ^ (Finset.univ : Finset (Fin K)).card = p_c ^ (-(M * K : ℝ)) := by
        rw [Finset.card_univ, Fintype.card_fin, ← pow_mul, Real.rpow_neg hp.le,
          ← Real.rpow_natCast, Nat.cast_mul, Real.inv_rpow hp.le]
      rw [← hrpow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun k _ ↦ (mul_pow _ _ M).symm
    refine ⟨?_, ?_⟩
    · refine ((hprod_mul _).le.trans (finset_prod_le_prod Finset.univ
        (fun k _ ↦ pow_nonneg (mul_nonneg (div_nonneg hδ_pos.le (by linarith [hα k]))
          (inv_nonneg.mpr hp.le)) M) fun k _ ↦ ?_)).trans hlo
      have hxk0 : 0 ≤ δ / (α k * p_c) := div_nonneg hδ_pos.le (mul_pos (hα k) hp).le
      have hxk1 : δ / (α k * p_c) ≤ 1 := by
        rw [div_le_one (mul_pos (hα k) hp), ← div_le_iff₀' (hα k)]
        exact (Finset.le_sup' (fun k : Fin K ↦ δ / α k) (Finset.mem_univ k)).trans
          ((le_max_right _ _).trans hpB)
      have hsum := Real.sum_le_exp_of_nonneg hxk0 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hsum
      have heq : δ / (2 * α k) * p_c⁻¹ = (δ / (α k * p_c)) / 2 := by field_simp
      rw [heq, Real.exp_neg]
      have hinv : (Real.exp (δ / (α k * p_c)))⁻¹ ≤ 1 - (δ / (α k * p_c)) / 2 := by
        rw [inv_le_comm₀ (Real.exp_pos _) (by linarith), inv_le_iff_one_le_mul₀' (by linarith)]
        have hpoly : 1 ≤ (1 - (δ / (α k * p_c)) / 2) *
            (1 + δ / (α k * p_c) + (δ / (α k * p_c)) ^ 2 / 2) := by
          nlinarith [sq_nonneg (δ / (α k * p_c)), sq_nonneg (1 - δ / (α k * p_c))]
        nlinarith [hpoly, hsum]
      exact pow_le_pow_left₀ (div_nonneg hxk0 (by norm_num)) (by linarith) M
    · refine hhi.trans ((hprod_mul _).symm.le.trans' (finset_prod_le_prod Finset.univ
        (fun k _ ↦ pow_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (div_nonneg hη_pos.le (mul_pos (hα k) hp).le)))) M) fun k _ ↦ ?_))
      have hterm : 1 - Real.exp (-(η / (α k * p_c))) ≤ η / α k * p_c⁻¹ := by
        have heq : η / α k * p_c⁻¹ = η / (α k * p_c) := by field_simp
        rw [heq]; linarith [Real.add_one_le_exp (-(η / (α k * p_c)))]
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg hη_pos.le (mul_pos (hα k) hp).le)))) hterm M
  have hnonneg (p_c : ℝ) : 0 ≤ outageProbCSIC M α p_c targetRate := measureReal_nonneg
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨C₂, ?_⟩, Asymptotics.isBigO_iff.mpr ⟨C₁⁻¹, ?_⟩⟩
  · filter_upwards [hev, eventually_gt_atTop 0] with p_c ⟨_, hhi⟩ hp
    rwa [Real.norm_of_nonneg (hnonneg p_c), Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le]
  · filter_upwards [hev, eventually_gt_atTop 0] with p_c ⟨hlo, _⟩ hp
    rw [Real.norm_of_nonneg (hnonneg p_c), Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le,
      inv_mul_eq_div, le_div_iff₀' hC₁_pos]; exact hlo

/-- **Outage diversity order `M K` under C-SIC**: `-log P_c^c(p_c) / log p_c → M K` as `p_c → ∞`. -/
theorem tendsto_neg_log_outageProbCSIC_div_log {M K : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {targetRate : ℝ} (hR : 0 < targetRate) :
    Tendsto (fun p_c ↦ -Real.log (outageProbCSIC M α p_c targetRate) / Real.log p_c)
      atTop (𝓝 ((M * K : ℝ))) := by
  have htheta := outageProbCSIC_isTheta_rpow hM hK hα hR
  obtain ⟨c₁, hc₁, h1⟩ := htheta.isBigO_symm.exists_pos
  obtain ⟨c₂, hc₂, h2⟩ := htheta.isBigO.exists_pos
  rw [Asymptotics.isBigOWith_iff] at h1 h2
  have hlim (c : ℝ) : Tendsto (fun p_c : ℝ ↦ (M * K : ℝ) + Real.log c / Real.log p_c)
      atTop (𝓝 ((M * K : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hlim c₂⁻¹) (hlim c₁) ?_ ?_
  · filter_upwards [h2, eventually_gt_atTop 1] with p_c hp2 hp1
    have hp0 : 0 < p_c := zero_lt_one.trans hp1
    have hr_pos : 0 < p_c ^ (-(M * K : ℝ)) := Real.rpow_pos_of_pos hp0 _
    have hop_pos := outageProbCSIC_pos hM hK hα hp0 hR
    rw [Real.norm_of_nonneg hop_pos.le, Real.norm_of_nonneg hr_pos.le] at hp2
    have hlog_le := Real.log_le_log hop_pos hp2
    rw [Real.log_mul hc₂.ne' hr_pos.ne', Real.log_rpow hp0, Real.log_inv, neg_div,
      le_div_iff₀ (Real.log_pos hp1), add_mul, neg_mul,
      div_mul_cancel₀ _ (Real.log_pos hp1).ne'] at *; linarith
  · filter_upwards [h1, eventually_gt_atTop 1] with p_c hp1_b hp1
    have hp0 : 0 < p_c := zero_lt_one.trans hp1
    have hr_pos : 0 < p_c ^ (-(M * K : ℝ)) := Real.rpow_pos_of_pos hp0 _
    have hop_pos := outageProbCSIC_pos hM hK hα hp0 hR
    rw [Real.norm_of_nonneg hop_pos.le, Real.norm_of_nonneg hr_pos.le] at hp1_b
    have h1' := Real.log_le_log hr_pos hp1_b
    rw [Real.log_rpow hp0, Real.log_mul hc₁.ne' hop_pos.ne'] at h1'
    rw [div_le_iff₀ (Real.log_pos hp1), add_mul, div_mul_cancel₀ _ (Real.log_pos hp1).ne']; linarith

private lemma inf_sup_ge_one {L : ℕ} (hL : 1 ≤ L) {ϱ_sq : Fin L → ℝ} (hϱ : ∀ l, 1 ≤ ϱ_sq l) :
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    1 ≤ Finset.univ.inf' Finset.univ_nonempty ϱ_sq ∧
    1 ≤ Finset.univ.sup' Finset.univ_nonempty ϱ_sq := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  refine ⟨?_, (hϱ ⟨0, hL⟩).trans (Finset.le_sup' ϱ_sq (Finset.mem_univ ⟨0, hL⟩))⟩
  obtain ⟨l₀, _, hl₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty ϱ_sq
  rw [hl₀]; exact hϱ l₀

/-- **Sandwich inequality between S-SIC and C-SIC outage probabilities**: for `L ≥ 1`, `p_c ≥ 0`,
and `1 ≤ ϱ_l^2`, the S-SIC outage probability is sandwiched between the C-SIC outage probabilities
at `p_c / min_l ϱ_l^2` and `p_c / max_l ϱ_l^2`. -/
theorem outageProbSSIC_sandwich (M : ℕ) {K L : ℕ} (hL : 1 ≤ L) (α : Fin K → ℝ) {ϱ_sq : Fin L → ℝ}
    (hϱ : ∀ l, 1 ≤ ϱ_sq l) {p_c : ℝ} (hp : 0 ≤ p_c) (targetRate : ℝ) :
    have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    outageProbCSIC M α (p_c / Finset.univ.inf' Finset.univ_nonempty ϱ_sq) targetRate ≤
      outageProbSSIC M α ϱ_sq p_c targetRate ∧
    outageProbSSIC M α ϱ_sq p_c targetRate ≤
      outageProbCSIC M α (p_c / Finset.univ.sup' Finset.univ_nonempty ϱ_sq) targetRate := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩; obtain ⟨hϱ_min_ge, hϱ_max_ge⟩ := inf_sup_ge_one hL hϱ
  let ϱ_min := Finset.univ.inf' Finset.univ_nonempty ϱ_sq
  let ϱ_max := Finset.univ.sup' Finset.univ_nonempty ϱ_sq
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hmono_logb (H : Matrix (Fin M) (Fin K) ℂ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc : c₁ ≤ c₂) :
      Real.logb 2 ((1 + (c₁ : ℂ) • (H * Hᴴ)).det.re) ≤
        Real.logb 2 ((1 + (c₂ : ℂ) • (H * Hᴴ)).det.re) := by
    have hA₁ := posDef_one_add_smul_mul_conjTranspose hc₁ H
    have hdiff : ((1 + (c₂ : ℂ) • (H * Hᴴ)) - (1 + (c₁ : ℂ) • (H * Hᴴ))).PosSemidef := by
      have heq : (1 + (c₂ : ℂ) • (H * Hᴴ)) - (1 + (c₁ : ℂ) • (H * Hᴴ)) =
          ((c₂ - c₁ : ℝ) : ℂ) • (H * Hᴴ) := by push_cast; rw [sub_smul]; abel
      rw [heq]; exact posSemidef_ofReal_smul_mul_conjTranspose (sub_nonneg.mpr hc) H
    exact Real.logb_le_logb_of_le (by norm_num) (RCLike.pos_iff.mp hA₁.det_pos).1
      (posDef_det_re_le_det_re hA₁ hdiff)
  refine ⟨measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _),
    measureReal_mono (fun H hH ↦ ?_) (measure_ne_top _ _)⟩
  · have hle_sum : ∑ l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) ≤
        (L : ℝ) * Real.logb 2 ((1 + ((p_c / ϱ_min : ℝ) : ℂ) • (H * Hᴴ)).det.re) := by
      calc ∑ l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re)
          ≤ ∑ _l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_min : ℝ) : ℂ) • (H * Hᴴ)).det.re) :=
            Finset.sum_le_sum fun l _ ↦ hmono_logb H (div_nonneg hp (by linarith [hϱ l]))
              (div_le_div_of_nonneg_left hp (by linarith) (Finset.inf'_le ϱ_sq (Finset.mem_univ l)))
        _ = (L : ℝ) * Real.logb 2 ((1 + ((p_c / ϱ_min : ℝ) : ℂ) • (H * Hᴴ)).det.re) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hle_sum (one_div_nonneg.mpr hL_pos.le)
    rw [← mul_assoc, one_div_mul_cancel hL_pos.ne', one_mul] at hmul; exact hmul.trans_lt hH
  · have hge_sum : (L : ℝ) * Real.logb 2 ((1 + ((p_c / ϱ_max : ℝ) : ℂ) • (H * Hᴴ)).det.re) ≤
        ∑ l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) := by
      calc (L : ℝ) * Real.logb 2 ((1 + ((p_c / ϱ_max : ℝ) : ℂ) • (H * Hᴴ)).det.re)
          = ∑ _l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_max : ℝ) : ℂ) • (H * Hᴴ)).det.re) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ l : Fin L, Real.logb 2 ((1 + ((p_c / ϱ_sq l : ℝ) : ℂ) • (H * Hᴴ)).det.re) :=
            Finset.sum_le_sum fun l _ ↦ hmono_logb H (div_nonneg hp (by linarith))
              (div_le_div_of_nonneg_left hp (by linarith [hϱ l])
                (Finset.le_sup' ϱ_sq (Finset.mem_univ l)))
    have hmul := mul_le_mul_of_nonneg_left hge_sum (one_div_nonneg.mpr hL_pos.le)
    rw [← mul_assoc, one_div_mul_cancel hL_pos.ne', one_mul] at hmul; exact hmul.trans_lt hH

/-- **Outage probability `Θ(p_c^{-M K})` decay under S-SIC**: for `M, K, L ≥ 1`, `α_k > 0`,
`ϱ_l^2 ≥ 1`, and `R > 0`, the S-SIC outage probability satisfies `P_c^s(p_c) = Θ(p_c^{-M K})`. -/
theorem outageProbSSIC_isTheta_rpow {M K L : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {ϱ_sq : Fin L → ℝ} (hϱ : ∀ l, 1 ≤ ϱ_sq l)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    (fun p_c ↦ outageProbSSIC M α ϱ_sq p_c targetRate) =Θ[atTop]
      (fun p_c ↦ p_c ^ (-(M * K : ℝ))) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩; obtain ⟨hϱ_min_ge, hϱ_max_ge⟩ := inf_sup_ge_one hL hϱ
  let ϱ_min := Finset.univ.inf' Finset.univ_nonempty ϱ_sq
  let ϱ_max := Finset.univ.sup' Finset.univ_nonempty ϱ_sq
  have hϱ_min_pos : 0 < ϱ_min := zero_lt_one.trans_le hϱ_min_ge
  have hϱ_max_pos : 0 < ϱ_max := zero_lt_one.trans_le hϱ_max_ge
  have htheta_csic := outageProbCSIC_isTheta_rpow hM hK hα hR
  have hrpow_div (c : ℝ) (hc : 0 < c) :
      (fun p_c : ℝ ↦ (p_c / c) ^ (-(M * K : ℝ))) =Θ[atTop] (fun p_c ↦ p_c ^ (-(M * K : ℝ))) := by
    refine ⟨Asymptotics.isBigO_iff.mpr ⟨c ^ (M * K : ℝ), ?_⟩,
      Asymptotics.isBigO_iff.mpr ⟨c ^ (-(M * K : ℝ)), ?_⟩⟩
    · filter_upwards [eventually_gt_atTop 0] with p_c hp
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hp.le hc.le) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.div_rpow hp.le hc.le,
        Real.rpow_neg hc.le, div_inv_eq_mul, mul_comm]
    · filter_upwards [eventually_gt_atTop 0] with p_c hp
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hp.le hc.le) _),
        Real.norm_of_nonneg (Real.rpow_nonneg hp.le _), Real.div_rpow hp.le hc.le,
        div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', mul_one]
  have hlo_theta := (htheta_csic.comp_tendsto (Filter.tendsto_id.atTop_div_const hϱ_min_pos)).trans
    (hrpow_div ϱ_min hϱ_min_pos)
  have hhi_theta := (htheta_csic.comp_tendsto (Filter.tendsto_id.atTop_div_const hϱ_max_pos)).trans
    (hrpow_div ϱ_max hϱ_max_pos)
  have hcsic_nn (r : ℝ) : 0 ≤ outageProbCSIC M α r targetRate := measureReal_nonneg
  have hssic_nn (r : ℝ) : 0 ≤ outageProbSSIC M α ϱ_sq r targetRate := measureReal_nonneg
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hhi_theta.isBigO.bound; rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 0] with p_c hpC hp0; dsimp [Function.comp_apply] at hpC
    rw [abs_of_nonneg (hcsic_nn _), Real.norm_of_nonneg (hssic_nn p_c)] at *
    exact (outageProbSSIC_sandwich M hL α hϱ hp0.le targetRate).2.trans hpC
  · obtain ⟨C, hC⟩ := hlo_theta.isBigO_symm.bound; rw [Asymptotics.isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 0] with p_c hpC hp0; dsimp [Function.comp_apply] at hpC
    have hr_pos : 0 < p_c ^ (-(M * K : ℝ)) := Real.rpow_pos_of_pos hp0 _
    rw [abs_of_nonneg hr_pos.le, abs_of_nonneg (hcsic_nn _)] at hpC
    rw [Real.norm_of_nonneg hr_pos.le, Real.norm_of_nonneg (hssic_nn p_c)]
    have hs1 := (outageProbSSIC_sandwich M hL α hϱ hp0.le targetRate).1
    exact hpC.trans (mul_le_mul_of_nonneg_left hs1 (by nlinarith [hcsic_nn (p_c / ϱ_min)]))

/-- **Outage diversity order `M K` under S-SIC**: `-log P_c^s(p_c) / log p_c → M K` as `p_c → ∞`. -/
theorem tendsto_neg_log_outageProbSSIC_div_log {M K L : ℕ} (hM : 1 ≤ M) (hK : 1 ≤ K) (hL : 1 ≤ L)
    {α : Fin K → ℝ} (hα : ∀ k, 0 < α k) {ϱ_sq : Fin L → ℝ} (hϱ : ∀ l, 1 ≤ ϱ_sq l)
    {targetRate : ℝ} (hR : 0 < targetRate) :
    Tendsto (fun p_c ↦ -Real.log (outageProbSSIC M α ϱ_sq p_c targetRate) / Real.log p_c)
      atTop (𝓝 ((M * K : ℝ))) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩; obtain ⟨hϱ_min_ge, hϱ_max_ge⟩ := inf_sup_ge_one hL hϱ
  let ϱ_min := Finset.univ.inf' Finset.univ_nonempty ϱ_sq
  let ϱ_max := Finset.univ.sup' Finset.univ_nonempty ϱ_sq
  have hϱ_min_pos : 0 < ϱ_min := zero_lt_one.trans_le hϱ_min_ge
  have hϱ_max_pos : 0 < ϱ_max := zero_lt_one.trans_le hϱ_max_ge
  have hlim_csic (c : ℝ) (hc : 0 < c) :
      Tendsto (fun p_c : ℝ ↦ -Real.log (outageProbCSIC M α (p_c / c) targetRate) / Real.log p_c)
        atTop (𝓝 ((M * K : ℝ))) := by
    have h1 := (tendsto_neg_log_outageProbCSIC_div_log hM hK hα hR).comp
      (Filter.tendsto_id.atTop_div_const hc)
    have h2 : Tendsto (fun p_c : ℝ ↦ Real.log (p_c / c) / Real.log p_c) atTop (𝓝 1) := by
      have heq : ∀ᶠ p_c : ℝ in atTop,
          Real.log (p_c / c) / Real.log p_c = 1 - Real.log c / Real.log p_c := by
        filter_upwards [eventually_gt_atTop 1] with p_c hp1
        rw [Real.log_div (zero_lt_one.trans hp1).ne' hc.ne', sub_div,
          div_self (Real.log_pos hp1).ne']
      refine Tendsto.congr' (Filter.EventuallyEq.symm heq) ?_
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hmul := h1.mul h2; rw [mul_one] at hmul; refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 c)] with p_c hpc
    have hlog_div_ne : Real.log (p_c / c) ≠ 0 :=
      (Real.log_pos ((one_lt_div hc).mpr ((le_max_right _ _).trans_lt hpc))).ne'
    dsimp [Function.comp_apply]; field_simp [hlog_div_ne]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim_csic ϱ_max hϱ_max_pos) (hlim_csic ϱ_min hϱ_min_pos) ?_ ?_
  · filter_upwards [eventually_gt_atTop (max 1 ϱ_max)] with p_c hpc
    have hp1 : 1 < p_c := (le_max_left _ _).trans_lt hpc
    have hs := outageProbSSIC_sandwich M hL α hϱ (zero_lt_one.trans hp1).le targetRate
    rw [div_le_div_iff_of_pos_right (Real.log_pos hp1), neg_le_neg_iff]
    exact Real.log_le_log ((outageProbCSIC_pos hM hK hα
      (div_pos (zero_lt_one.trans hp1) hϱ_min_pos) hR).trans_le hs.1) hs.2
  · filter_upwards [eventually_gt_atTop (max 1 ϱ_min)] with p_c hpc
    have hp1 : 1 < p_c := (le_max_left _ _).trans_lt hpc
    have hs := (outageProbSSIC_sandwich M hL α hϱ (zero_lt_one.trans hp1).le targetRate).1
    rw [div_le_div_iff_of_pos_right (Real.log_pos hp1), neg_le_neg_iff]
    exact Real.log_le_log
      (outageProbCSIC_pos hM hK hα (div_pos (zero_lt_one.trans hp1) hϱ_min_pos) hR) hs

end Papers.arxiv_2302_03656
