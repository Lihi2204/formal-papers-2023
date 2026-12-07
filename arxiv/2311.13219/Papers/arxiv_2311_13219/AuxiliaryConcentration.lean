module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Distributions.HermiteCovariance
public import PaperLib.Probability.Moments.OrliczPsiNorm
public import PaperLib.Statistics.HighDimensional.SubgaussianMatrixRIP
public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Papers.arxiv_2311_13219.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2311_13219.GaussianProduct
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Dirac

/-!
# Canonical Gaussian-Rademacher Laws and Auxiliary Concentration Inequalities

Product probability measures for Gaussian sensing matrices and Rademacher signs, 1D/2D projection
laws, orthogonal-projection independence, empirical CDF/quantile concentration, sub-exponential
Bernstein concentration, isotropic sub-Gaussian covariance concentration, upper nuclear-norm RIP,
fixed positive-semidefinite $\ell_1$ concentration, and counterexamples to uncalibrated bounds.

## Main declarations

* `stdGaussianVecMeasure`, `stdGaussianMatrixMeasure`, `stdRademacherVecMeasure`,
  `phaseLiftJointMeasure`, `map_dotProduct_stdGaussianVecMeasure_of_unit`,
  `map_pair_dotProduct_stdGaussianVecMeasure`, `indepFun_dotProduct_one_sub_rankOneLift_mulVec`,
  `indepFun_rowProj_one_sub_rankOneLift_phaseLiftJointMeasure`.
* `measureReal_empiricalCdfOfFintype_ge_le`, `measureReal_empiricalCdfOfFintype_le_le`,
  `lemma8_quantile_weak_concentration`, `lemma8_quantile_strict_of_noAtoms`,
  `lemma8_strict_counterexample_dirac`, `lemma9_bernstein_subexponential`.
* `sum_rankOneLift_eq_transpose_mul`, `lemma10_subgaussian_isotropic_covariance`,
  `lemma10_stdGaussian_covariance`, `lemma10_literal_gaussian_counterexample`,
  `lemma11_upperNuclearRIP`, `measureL1_posSemidef_le_of_fixed`,
  `lemma11_literal_rate_counterexample`.
-/

public section
noncomputable section

open Complex Filter Matrix MeasureTheory Metric ProbabilityTheory Real Set
open TauCeti.Probability (cdf_dirac chiSquaredMeasure chiSquaredMeasure_eq_withDensity
  chiSquaredPDF chiSquaredPDF_of_nonneg empiricalMeasureOfFintype empiricalMeasureOfFintype_apply
  isProbabilityMeasure_chiSquaredMeasure rademacherMeasure)
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2311_13219

/-! ### 1. Canonical Probability Measures and Gaussian Projection / Independence Laws -/

/-- Standard Gaussian product measure $\mathcal{N}(0, I_n)$ on $\mathrm{Fin}\,n \to \mathbb{R}$. -/
def stdGaussianVecMeasure (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
theorem stdGaussianVecMeasure_def (n : ℕ) :
    stdGaussianVecMeasure n = Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by rfl

/-- Standard i.i.d. Gaussian sensing matrix measure with independent $\mathcal{N}(0, I_n)$ rows. -/
def stdGaussianMatrixMeasure (m n : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ : Fin m ↦ stdGaussianVecMeasure n
theorem stdGaussianMatrixMeasure_def (m n : ℕ) :
    stdGaussianMatrixMeasure m n = Measure.pi fun _ : Fin m ↦ stdGaussianVecMeasure n := by rfl

/-- Product Rademacher measure on $\mathrm{Fin}\,m \to \mathbb{R}$ with i.i.d. $\pm 1$ entries. -/
def stdRademacherVecMeasure (m : ℕ) : Measure (Fin m → ℝ) :=
  Measure.pi fun _ : Fin m ↦ rademacherMeasure
theorem stdRademacherVecMeasure_def (m : ℕ) :
    stdRademacherVecMeasure m = Measure.pi fun _ : Fin m ↦ rademacherMeasure := by rfl

/-- Joint law coupling an i.i.d. Gaussian sensing matrix with an independent Rademacher vector. -/
def phaseLiftJointMeasure (m n : ℕ) : Measure ((Fin m → Fin n → ℝ) × (Fin m → ℝ)) :=
  (stdGaussianMatrixMeasure m n).prod (stdRademacherVecMeasure m)
theorem phaseLiftJointMeasure_def (m n : ℕ) : phaseLiftJointMeasure m n =
    (stdGaussianMatrixMeasure m n).prod (stdRademacherVecMeasure m) := by rfl

instance isProbabilityMeasure_stdGaussianVecMeasure (n : ℕ) :
    IsProbabilityMeasure (stdGaussianVecMeasure n) := by
  rw [stdGaussianVecMeasure_def]; infer_instance
instance isProbabilityMeasure_stdGaussianMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (stdGaussianMatrixMeasure m n) := by
  rw [stdGaussianMatrixMeasure_def]; infer_instance
instance isProbabilityMeasure_stdRademacherVecMeasure (m : ℕ) :
    IsProbabilityMeasure (stdRademacherVecMeasure m) := by
  rw [stdRademacherVecMeasure_def]; infer_instance
instance isProbabilityMeasure_phaseLiftJointMeasure (m n : ℕ) :
    IsProbabilityMeasure (phaseLiftJointMeasure m n) := by
  rw [phaseLiftJointMeasure_def]; infer_instance

/-- Coordinates of `v` are mutually independent under `stdGaussianVecMeasure n`. -/
theorem iIndepFun_eval_stdGaussianVecMeasure (n : ℕ) :
    iIndepFun (fun (j : Fin n) (v : Fin n → ℝ) ↦ v j) (stdGaussianVecMeasure n) := by
  rw [stdGaussianVecMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Each coordinate `v ↦ v j` has law `gaussianReal 0 1` under `stdGaussianVecMeasure n`. -/
@[simp] theorem map_eval_stdGaussianVecMeasure (n : ℕ) (j : Fin n) :
    (stdGaussianVecMeasure n).map (fun v : Fin n → ℝ ↦ v j) = gaussianReal 0 1 := by
  rw [stdGaussianVecMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal (0 : ℝ) 1) j).map_eq

/-- Coordinates of `ε` are mutually independent under `stdRademacherVecMeasure m`. -/
theorem iIndepFun_eval_stdRademacherVecMeasure (m : ℕ) :
    iIndepFun (fun (i : Fin m) (ε : Fin m → ℝ) ↦ ε i) (stdRademacherVecMeasure m) := by
  rw [stdRademacherVecMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id

/-- Each coordinate `ε ↦ ε i` has law `rademacherMeasure` under `stdRademacherVecMeasure m`. -/
@[simp] theorem map_eval_stdRademacherVecMeasure (m : ℕ) (i : Fin m) :
    (stdRademacherVecMeasure m).map (fun ε : Fin m → ℝ ↦ ε i) = rademacherMeasure := by
  rw [stdRademacherVecMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin m ↦ rademacherMeasure) i).map_eq

private lemma measurable_dotProduct_left {n : ℕ} (x : Fin n → ℝ) :
    Measurable (fun v : Fin n → ℝ ↦ dotProduct v x) := by
  simp only [dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul measurable_const
private lemma integral_cexp_dotProduct_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    ∫ v : Fin n → ℝ, cexp (↑(dotProduct v x) * I) ∂(stdGaussianVecMeasure n) =
      cexp (-((dotProduct x x : ℝ) : ℂ) / 2) := by
  rw [stdGaussianVecMeasure_def, show (fun v : Fin n → ℝ ↦ cexp (↑(dotProduct v x) * I)) =
      fun v : Fin n → ℝ ↦ ∏ j : Fin n, cexp (↑(x j) * ↑(v j) * I) by
    ext v; simp only [dotProduct, ofReal_sum, Finset.sum_mul, Complex.exp_sum, ofReal_mul]
    exact Finset.prod_congr rfl fun j _ ↦ by ring_nf,
    integral_fintype_prod_eq_prod (f := fun (j : Fin n) (u : ℝ) ↦ cexp (↑(x j) * ↑u * I))]
  have hfac : ∀ j : Fin n, (∫ u : ℝ, cexp (↑(x j) * ↑u * I) ∂gaussianReal 0 1) =
      cexp (-((x j : ℂ) ^ 2) / 2) := fun j ↦ by
    rw [← charFun_apply_real, charFun_gaussianReal]; simp only [ofReal_zero, mul_zero, zero_mul,
      zero_sub, NNReal.coe_one, ofReal_one, one_mul]; congr 1; ring
  simp_rw [hfac, ← Complex.exp_sum, dotProduct_self_eq_sum_sq, ofReal_sum]
  congr 1; simp only [neg_div, Finset.sum_neg_distrib, Finset.sum_div, ofReal_pow]

/-- Under `stdGaussianVecMeasure n`, `v ↦ dotProduct v x` has centered Gaussian law
`gaussianReal 0 (Real.toNNReal (dotProduct x x))`. -/
theorem map_dotProduct_stdGaussianVecMeasure {n : ℕ} (x : Fin n → ℝ) :
    (stdGaussianVecMeasure n).map (fun v ↦ dotProduct v x) =
      gaussianReal (0 : ℝ) (Real.toNNReal (dotProduct x x)) := by
  have hmeas := measurable_dotProduct_left x
  have : IsProbabilityMeasure ((stdGaussianVecMeasure n).map (fun v ↦ dotProduct v x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (gaussianReal (0 : ℝ) (Real.toNNReal (dotProduct x x))) :=
    instIsProbabilityMeasureGaussianReal 0 _
  apply Measure.ext_of_charFun; ext t
  rw [charFun_gaussianReal, charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop),
    show (fun v : Fin n → ℝ ↦ cexp (↑t * ↑(dotProduct v x) * I)) =
      fun v : Fin n → ℝ ↦ cexp (↑(dotProduct v (t • x)) * I) by
      ext v; rw [dotProduct_smul, smul_eq_mul, ofReal_mul],
    integral_cexp_dotProduct_stdGaussianVecMeasure (t • x)]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_zero, mul_zero, zero_mul,
    zero_sub, Real.coe_toNNReal _ (dotProduct_self_nonneg x), ofReal_mul]; congr 1; ring

/-- **1D unit Gaussian projection law**: for unit `x`, `v ↦ dotProduct v x` has law
`gaussianReal 0 1` under `stdGaussianVecMeasure n`. -/
theorem map_dotProduct_stdGaussianVecMeasure_of_unit {n : ℕ} {x : Fin n → ℝ}
    (hx : dotProduct x x = 1) :
    (stdGaussianVecMeasure n).map (fun v ↦ dotProduct v x) = gaussianReal 0 1 := by
  rw [map_dotProduct_stdGaussianVecMeasure x, hx, Real.toNNReal_one]

/-- Cauchy-Schwarz correlation bound: for unit vectors `x, y`, `dotProduct x y ∈ [-1, 1]`. -/
theorem dotProduct_mem_Icc_of_unit {n : ℕ} {x y : Fin n → ℝ} (hx : dotProduct x x = 1)
    (hy : dotProduct y y = 1) : dotProduct x y ∈ Icc (-1 : ℝ) 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [← dotProduct_self_eq_sum_sq, ← dotProduct_self_eq_sum_sq, hx, hy, mul_one,
    show ∑ i : Fin n, x i * y i = dotProduct x y from rfl, ← sq_abs] at hcs
  exact abs_le.mp ((sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by linarith))

/-- **2D correlated Gaussian projection law**: for unit vectors `x, y : Fin n → ℝ`,
`v ↦ (dotProduct v x, dotProduct v y)` has law `bivariateStdGaussian (dotProduct x y)`. -/
theorem map_pair_dotProduct_stdGaussianVecMeasure {n : ℕ} {x y : Fin n → ℝ}
    (hx : dotProduct x x = 1) (hy : dotProduct y y = 1) :
    (stdGaussianVecMeasure n).map (fun v ↦ (dotProduct v x, dotProduct v y)) =
      bivariateStdGaussian (dotProduct x y) := by
  have hρ := dotProduct_mem_Icc_of_unit hx hy
  have hmeas := (measurable_dotProduct_left x).prodMk (measurable_dotProduct_left y)
  have : IsProbabilityMeasure
      ((stdGaussianVecMeasure n).map (fun v ↦ (dotProduct v x, dotProduct v y))) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  apply Measure.ext_of_charFunDual; ext L; let s : ℝ := L (1, 0); let t : ℝ := L (0, 1)
  have hL : ∀ a b : ℝ, L (a, b) = s * a + t * b := fun a b ↦ by
    rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul, smul_eq_mul, smul_eq_mul, mul_comm a, mul_comm b]
  rw [charFunDual_apply, integral_map hmeas.aemeasurable (by fun_prop),
    charFunDual_bivariateStdGaussian hρ L,
    show (fun v : Fin n → ℝ ↦ cexp (↑(L (dotProduct v x, dotProduct v y)) * I)) =
      fun v : Fin n → ℝ ↦ cexp (↑(dotProduct v (s • x + t • y)) * I) by
      ext v; rw [hL, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul],
    integral_cexp_dotProduct_stdGaussianVecMeasure (s • x + t • y),
    show dotProduct (s • x + t • y) (s • x + t • y) = s ^ 2 + 2 * dotProduct x y * s * t + t ^ 2 by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hx,
        hy, dotProduct_comm y x]; ring]; push_cast; congr 1; ring

private lemma strongDual_pi_eq_dotProduct {n : ℕ} (f : StrongDual ℝ (Fin n → ℝ)) (u : Fin n → ℝ) :
    f u = dotProduct u (fun j ↦ f (Pi.single j 1)) := by
  conv_lhs => rw [show u = ∑ j : Fin n, u j • Pi.single j (1 : ℝ) by ext k; simp [Pi.single_apply]]
  simp [map_sum, map_smul, dotProduct, smul_eq_mul]

/-- **Orthogonal projection independence**: for unit `x₀ : Fin n → ℝ`, `v ↦ dotProduct v x₀` and
`v ↦ (1 - rankOneLift x₀).mulVec v` are independent under `stdGaussianVecMeasure n`. -/
theorem indepFun_dotProduct_one_sub_rankOneLift_mulVec {n : ℕ} {x₀ : Fin n → ℝ}
    (hx₀ : dotProduct x₀ x₀ = 1) :
    IndepFun (fun v ↦ dotProduct v x₀) (fun v ↦ (1 - rankOneLift x₀).mulVec v)
      (stdGaussianVecMeasure n) := by
  set X : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v x₀
  set Y : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ (1 - rankOneLift x₀).mulVec v
  have hXm : Measurable X := measurable_dotProduct_left x₀
  have hYm : Measurable Y := measurable_pi_iff.mpr fun j ↦ by
    simp only [Y, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  rw [indepFun_iff_charFunDual_prod hXm.aemeasurable hYm.aemeasurable]; intro L
  set L₁ : StrongDual ℝ ℝ := L.comp (.inl ℝ ℝ (Fin n → ℝ))
  set L₂ : StrongDual ℝ (Fin n → ℝ) := L.comp (.inr ℝ ℝ (Fin n → ℝ))
  set u₁ : Fin n → ℝ := (L₁ 1) • x₀
  set u₂ : Fin n → ℝ := (1 - rankOneLift x₀).mulVec (fun j ↦ L₂ (Pi.single j 1))
  have hPsymm : (1 - rankOneLift x₀)ᵀ = 1 - rankOneLift x₀ := by
    rw [transpose_sub, transpose_one, (isSymm_rankOneLift x₀).eq]
  have hL₁ : ∀ v : Fin n → ℝ, L₁ (X v) = dotProduct v u₁ := fun v ↦ by
    have h1 : L₁ (X v) = X v * L₁ 1 := by
      conv_lhs => rw [show X v = X v • (1 : ℝ) by simp]
      rw [map_smul, smul_eq_mul]
    rw [h1, dotProduct_smul, smul_eq_mul, mul_comm]
  have hL₂ : ∀ v : Fin n → ℝ, L₂ (Y v) = dotProduct v u₂ := fun v ↦ by
    rw [strongDual_pi_eq_dotProduct L₂ (Y v), dotProduct_comm, dotProduct_mulVec,
      ← mulVec_transpose, hPsymm, dotProduct_comm]
  have hLpair : ∀ v : Fin n → ℝ, L (X v, Y v) = dotProduct v (u₁ + u₂) := fun v ↦ by
    rw [show ((X v, Y v) : ℝ × (Fin n → ℝ)) = ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ) (X v) +
        ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ) (Y v) by simp, map_add,
      show L (ContinuousLinearMap.inl ℝ ℝ (Fin n → ℝ) (X v)) = L₁ (X v) from rfl,
      show L (ContinuousLinearMap.inr ℝ ℝ (Fin n → ℝ) (Y v)) = L₂ (Y v) from rfl,
      hL₁ v, hL₂ v, dotProduct_add]
  have horth : dotProduct u₁ u₂ = 0 := by
    dsimp only [u₁, u₂]; rw [smul_dotProduct, dotProduct_mulVec, ← mulVec_transpose,
      hPsymm, one_sub_rankOneLift_mulVec_self hx₀, zero_dotProduct, smul_zero]
  rw [charFunDual_apply, integral_map (hXm.prodMk hYm).aemeasurable (by fun_prop),
    charFunDual_apply, integral_map hXm.aemeasurable (by fun_prop),
    charFunDual_apply, integral_map hYm.aemeasurable (by fun_prop)]
  simp_rw [hLpair, hL₁, hL₂, integral_cexp_dotProduct_stdGaussianVecMeasure, ← Complex.exp_add]
  congr 1; rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm u₂ u₁, horth]
  push_cast; ring

/-- Rows `a ↦ a i` are mutually independent under `stdGaussianMatrixMeasure m n`. -/
theorem iIndepFun_rows_stdGaussianMatrixMeasure (m n : ℕ) :
    iIndepFun (fun (i : Fin m) (a : Fin m → Fin n → ℝ) ↦ a i) (stdGaussianMatrixMeasure m n) := by
  rw [stdGaussianMatrixMeasure_def]
  exact iIndepFun_pi (X := fun _ ↦ (id : (Fin n → ℝ) → (Fin n → ℝ))) fun _ ↦ aemeasurable_id

/-- Each row `a ↦ a i` has law `stdGaussianVecMeasure n` under `stdGaussianMatrixMeasure m n`. -/
@[simp] theorem map_row_stdGaussianMatrixMeasure (m n : ℕ) (i : Fin m) :
    (stdGaussianMatrixMeasure m n).map (fun a : Fin m → Fin n → ℝ ↦ a i) =
      stdGaussianVecMeasure n := by
  rw [stdGaussianMatrixMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin m ↦ stdGaussianVecMeasure n) i).map_eq

private lemma map_row_comp_stdGaussianMatrixMeasure {m n : ℕ} (i : Fin m) {α : Type*}
    [MeasurableSpace α] {f : (Fin n → ℝ) → α} (hf : Measurable f) :
    (stdGaussianMatrixMeasure m n).map (fun a ↦ f (a i)) = (stdGaussianVecMeasure n).map f := by
  change (stdGaussianMatrixMeasure m n).map (f ∘ fun a : Fin m → Fin n → ℝ ↦ a i) = _
  rw [← Measure.map_map hf (measurable_pi_apply i), map_row_stdGaussianMatrixMeasure]

/-- Under `phaseLiftJointMeasure m n`, `Prod.fst` has law `stdGaussianMatrixMeasure m n`. -/
@[simp] theorem map_fst_phaseLiftJointMeasure (m n : ℕ) :
    (phaseLiftJointMeasure m n).map Prod.fst = stdGaussianMatrixMeasure m n := by
  rw [phaseLiftJointMeasure_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Under `phaseLiftJointMeasure m n`, `Prod.snd` has law `stdRademacherVecMeasure m`. -/
@[simp] theorem map_snd_phaseLiftJointMeasure (m n : ℕ) :
    (phaseLiftJointMeasure m n).map Prod.snd = stdRademacherVecMeasure m := by
  rw [phaseLiftJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul]

/-- Under `phaseLiftJointMeasure m n`, `Prod.fst` and `Prod.snd` are independent. -/
theorem indepFun_fst_snd_phaseLiftJointMeasure (m n : ℕ) :
    IndepFun Prod.fst Prod.snd (phaseLiftJointMeasure m n) := by
  rw [phaseLiftJointMeasure_def]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

private lemma measurePreserving_rowPair_phaseLiftJointMeasure (m n : ℕ) :
    MeasurePreserving (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ fun i : Fin m ↦ (p.1 i, p.2 i))
      (phaseLiftJointMeasure m n)
      (Measure.pi fun _ : Fin m ↦ (stdGaussianVecMeasure n).prod rademacherMeasure) := by
  rw [phaseLiftJointMeasure_def, stdGaussianMatrixMeasure_def, stdRademacherVecMeasure_def]
  exact (measurePreserving_arrowProdEquivProdArrow (Fin n → ℝ) ℝ (Fin m)
    (fun _ ↦ stdGaussianVecMeasure n) (fun _ ↦ rademacherMeasure)).symm

/-- Each row-sign pair `p ↦ (p.1 i, p.2 i)` has law
`(stdGaussianVecMeasure n).prod rademacherMeasure` under `phaseLiftJointMeasure m n`. -/
@[simp] theorem map_rowPair_phaseLiftJointMeasure (m n : ℕ) (i : Fin m) :
    (phaseLiftJointMeasure m n).map (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 i)) =
      (stdGaussianVecMeasure n).prod rademacherMeasure :=
  ((measurePreserving_eval
    (fun _ : Fin m ↦ (stdGaussianVecMeasure n).prod rademacherMeasure) i).comp
    (measurePreserving_rowPair_phaseLiftJointMeasure m n)).map_eq

/-- Row-sign pairs `i ↦ (p.1 i, p.2 i)` are mutually independent under
`phaseLiftJointMeasure m n`. -/
theorem iIndepFun_rowPair_phaseLiftJointMeasure (m n : ℕ) :
    iIndepFun (fun (i : Fin m) (p : (Fin m → Fin n → ℝ) × (Fin m → ℝ)) ↦ (p.1 i, p.2 i))
      (phaseLiftJointMeasure m n) := by
  have hpi := iIndepFun_pi (μ := fun _ : Fin m ↦ (stdGaussianVecMeasure n).prod rademacherMeasure)
    (X := fun _ ↦ (id : (Fin n → ℝ) × ℝ → (Fin n → ℝ) × ℝ)) fun _ ↦ aemeasurable_id
  have hmp := measurePreserving_rowPair_phaseLiftJointMeasure m n
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢; intro S sets hsets
  let T : Set (Fin m → (Fin n → ℝ) × ℝ) := ⋂ i ∈ S, (fun q ↦ q i) ⁻¹' sets i
  have hTm : MeasurableSet T :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ measurable_pi_apply i (hsets i hi)
  rw [show (⋂ i ∈ S, (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ (p.1 i, p.2 i)) ⁻¹' sets i) =
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ fun i : Fin m ↦ (p.1 i, p.2 i)) ⁻¹' T by
    ext p; simp [T], hmp.measure_preimage hTm.nullMeasurableSet]
  exact (hpi S hsets).trans (Finset.prod_congr rfl fun i hi ↦
    (hmp.measure_preimage (measurable_pi_apply i (hsets i hi)).nullMeasurableSet).symm)

/-- **Joint row-wise orthogonal projection independence**: for unit `x₀ : Fin n → ℝ`, under
`phaseLiftJointMeasure m n`, `p ↦ fun i ↦ (dotProduct (p.1 i) x₀, p.2 i)` is independent of
`p ↦ fun i ↦ (1 - rankOneLift x₀).mulVec (p.1 i)`. -/
theorem indepFun_rowProj_one_sub_rankOneLift_phaseLiftJointMeasure (m : ℕ) {n : ℕ}
    {x₀ : Fin n → ℝ} (hx₀ : dotProduct x₀ x₀ = 1) :
    IndepFun
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ fun i : Fin m ↦ (dotProduct (p.1 i) x₀, p.2 i))
      (fun p : (Fin m → Fin n → ℝ) × (Fin m → ℝ) ↦ fun i : Fin m ↦
        (1 - rankOneLift x₀).mulVec (p.1 i)) (phaseLiftJointMeasure m n) := by
  let U : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v x₀
  let W : (Fin n → ℝ) → (Fin n → ℝ) := fun v ↦ (1 - rankOneLift x₀).mulVec v
  have hUm : Measurable U := measurable_dotProduct_left x₀
  have hWm : Measurable W := measurable_pi_iff.mpr fun j ↦ by
    simp only [W, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum Finset.univ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  let μV := stdGaussianVecMeasure n; let μR := rademacherMeasure
  have : IsProbabilityMeasure (μV.map U) :=
    (Measure.isProbabilityMeasure_map_iff hUm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (μV.map W) :=
    (Measure.isProbabilityMeasure_map_iff hWm.aemeasurable).2 inferInstance
  have hindUW : μV.map (fun v ↦ (U v, W v)) = (μV.map U).prod (μV.map W) :=
    (indepFun_iff_map_prod_eq_prod_map_map hUm.aemeasurable hWm.aemeasurable).mp
      (indepFun_dotProduct_one_sub_rankOneLift_mulVec hx₀)
  have h1 : MeasurePreserving (Prod.map (fun v ↦ (U v, W v)) (id : ℝ → ℝ)) (μV.prod μR)
      (((μV.map U).prod (μV.map W)).prod μR) :=
    MeasurePreserving.prod ⟨hUm.prodMk hWm, hindUW⟩ (MeasurePreserving.id μR)
  have h2 := ((measurePreserving_prodAssoc (μV.map U) μR (μV.map W)).symm.comp
    (MeasurePreserving.prod (MeasurePreserving.id (μV.map U))
      (Measure.measurePreserving_swap (μ := μV.map W) (ν := μR)))).comp
    (measurePreserving_prodAssoc (μV.map U) (μV.map W) μR)
  have hmp_all := (measurePreserving_arrowProdEquivProdArrow (ℝ × ℝ) (Fin n → ℝ) (Fin m)
    (fun _ ↦ (μV.map U).prod μR) (fun _ ↦ μV.map W)).comp ((measurePreserving_pi _ _ fun _ ↦
      (h2.comp h1 : MeasurePreserving (fun q : (Fin n → ℝ) × ℝ ↦ ((U q.1, q.2), W q.1))
        (μV.prod μR) (((μV.map U).prod μR).prod (μV.map W)))).comp
      (measurePreserving_rowPair_phaseLiftJointMeasure m n))
  let F₁ : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → Fin m → ℝ × ℝ := fun p i ↦ (U (p.1 i), p.2 i)
  let F₂ : (Fin m → Fin n → ℝ) × (Fin m → ℝ) → Fin m → Fin n → ℝ := fun p i ↦ W (p.1 i)
  have hF₁m : Measurable F₁ := measurable_pi_iff.mpr fun i ↦
    (hUm.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)
  have hF₂m : Measurable F₂ := measurable_pi_iff.mpr fun i ↦
    hWm.comp ((measurable_pi_apply i).comp measurable_fst)
  have hpair_eq : (phaseLiftJointMeasure m n).map (fun p ↦ (F₁ p, F₂ p)) =
      (Measure.pi fun _ : Fin m ↦ (μV.map U).prod μR).prod
        (Measure.pi fun _ : Fin m ↦ μV.map W) := hmp_all.map_eq
  rw [indepFun_iff_map_prod_eq_prod_map_map hF₁m.aemeasurable hF₂m.aemeasurable, hpair_eq,
    show (phaseLiftJointMeasure m n).map F₁ = _ by
      change (phaseLiftJointMeasure m n).map (Prod.fst ∘ fun p ↦ (F₁ p, F₂ p)) = _
      rw [← Measure.map_map measurable_fst (hF₁m.prodMk hF₂m), hpair_eq, Measure.map_fst_prod,
        measure_univ, one_smul],
    show (phaseLiftJointMeasure m n).map F₂ = _ by
      change (phaseLiftJointMeasure m n).map (Prod.snd ∘ fun p ↦ (F₁ p, F₂ p)) = _
      rw [← Measure.map_map measurable_snd (hF₁m.prodMk hF₂m), hpair_eq, Measure.map_snd_prod,
        measure_univ, one_smul]]

private lemma measureReal_compl_ge_of_subset {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B G : Set Ω} (hBm : MeasurableSet B) {p : ℝ} (hB : μ.real B ≤ p)
    (hsub : Bᶜ ⊆ G) : 1 - p ≤ μ.real G :=
  (by rw [measureReal_compl hBm, probReal_univ]; linarith : 1 - p ≤ μ.real Bᶜ).trans
    (measureReal_mono hsub)

/-! ### 2. Empirical CDF and Quantile Concentration (App. A.1 Lemma 9) + Dirac Counterexample -/

section EmpiricalQuantileConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Measure ℝ} [IsProbabilityMeasure Q] {m : ℕ} [NeZero m] {ξ : Fin m → Ω → ℝ}

omit [IsProbabilityMeasure Q] in
private lemma measureReal_bernoulli_avg_ge_le {A : Set ℝ} (hA : MeasurableSet A)
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | Q.real A + ε ≤ ((m : ℝ)⁻¹) * ∑ i : Fin m, A.indicator (1 : ℝ → ℝ) (ξ i ω)} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  let W : Fin m → Ω → ℝ := fun i ω ↦ A.indicator (1 : ℝ → ℝ) (ξ i ω)
  let Z : Fin m → Ω → ℝ := fun i ω ↦ W i ω - Q.real A
  have hmean : ∀ i : Fin m, μ[W i] = Q.real A := fun i ↦ by
    have hW : W i = (ξ i ⁻¹' A).indicator (1 : Ω → ℝ) := by
      ext ω; by_cases h : ξ i ω ∈ A <;> simp [W, h]
    rw [hW, integral_indicator_one ((hξ i) hA), ← map_measureReal_apply (hξ i) hA, hlaw i]
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      HasSubgaussianMGF (Z i) ((1 / 4 : ℝ≥0)) μ := fun i _ ↦ by
    have h1 := hasSubgaussianMGF_of_mem_Icc (a := (0 : ℝ)) (b := 1) (X := W i) (μ := μ)
      ((measurable_const.indicator hA).comp (hξ i)).aemeasurable
      (ae_of_all _ fun ω ↦ by by_cases h : ξ i ω ∈ A <;> simp [W, h])
    rwa [hmean i, show ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 4 : ℝ≥0) by ext; norm_num] at h1
  have hZ_indep : iIndepFun Z μ := hindep.comp (fun _ x ↦ A.indicator (1 : ℝ → ℝ) x - Q.real A)
    (fun _ ↦ (measurable_const.indicator hA).sub measurable_const)
  rw [show {ω | Q.real A + ε ≤ ((m : ℝ)⁻¹) * ∑ i : Fin m, W i ω} =
      {ω | (m : ℝ) * ε ≤ ∑ i : Fin m, Z i ω} by
    ext ω; simp only [mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos]; constructor <;> intro h <;> linarith]
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hZ_indep hsubG
    (mul_nonneg hm_pos.le hε)).trans_eq ?_
  congr 1; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    NNReal.coe_mul, NNReal.coe_natCast, show (((1 / 4 : ℝ≥0) : ℝ)) = 1 / 4 by norm_num]
  field_simp [hm_pos.ne']; ring
private lemma measureReal_bernoulli_avg_le_le {A : Set ℝ} (hA : MeasurableSet A)
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q)
    {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ((m : ℝ)⁻¹) * ∑ i : Fin m, A.indicator (1 : ℝ → ℝ) (ξ i ω) ≤ Q.real A - ε} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have hcompl := measureReal_bernoulli_avg_ge_le hA.compl hξ hindep hlaw hε
  have hQA : Q.real Aᶜ = 1 - Q.real A := by rw [measureReal_compl hA, probReal_univ]
  have hsum : ∀ ω : Ω, ((m : ℝ)⁻¹) * ∑ i : Fin m, Aᶜ.indicator (1 : ℝ → ℝ) (ξ i ω) =
      1 - ((m : ℝ)⁻¹) * ∑ i : Fin m, A.indicator (1 : ℝ → ℝ) (ξ i ω) := fun ω ↦ by
    have hind : ∀ i : Fin m, Aᶜ.indicator (1 : ℝ → ℝ) (ξ i ω) =
        1 - A.indicator (1 : ℝ → ℝ) (ξ i ω) := fun i ↦ by by_cases h : ξ i ω ∈ A <;> simp [h]
    simp_rw [hind, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_sub, inv_mul_cancel₀ hm_pos.ne']
  convert hcompl using 2
  ext ω; simp only [mem_ofPred_eq, hQA, hsum ω]; constructor <;> intro h <;> linarith

/-- Upper Hoeffding tail bound for the empirical CDF of `m` i.i.d. samples from `Q`. -/
theorem measureReal_empiricalCdfOfFintype_ge_le (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | cdf Q t + ε ≤ empiricalCdfOfFintype (fun i ↦ ξ i ω) t} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) := by
  simpa only [empiricalCdfOfFintype_apply, Fintype.card_fin, ← cdf_eq_real Q] using
    measureReal_bernoulli_avg_ge_le (A := Iic t) measurableSet_Iic hξ hindep hlaw hε

/-- Strict upper Hoeffding tail bound for the empirical CDF of `m` i.i.d. samples from `Q`. -/
theorem measureReal_empiricalCdfOfFintype_gt_le (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | cdf Q t + ε < empiricalCdfOfFintype (fun i ↦ ξ i ω) t} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) :=
  (measureReal_mono (s₁ := {ω | cdf Q t + ε < empiricalCdfOfFintype (fun i ↦ ξ i ω) t})
    fun _ h ↦ le_of_lt (mem_ofPred_eq.mp h)).trans
    (measureReal_empiricalCdfOfFintype_ge_le hξ hindep hlaw t hε)

/-- Lower Hoeffding tail bound for the empirical CDF of `m` i.i.d. samples from `Q`. -/
theorem measureReal_empiricalCdfOfFintype_le_le (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | empiricalCdfOfFintype (fun i ↦ ξ i ω) t ≤ cdf Q t - ε} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) := by
  simpa only [empiricalCdfOfFintype_apply, Fintype.card_fin, ← cdf_eq_real Q] using
    measureReal_bernoulli_avg_le_le (A := Iic t) measurableSet_Iic hξ hindep hlaw hε

/-- Strict lower Hoeffding tail bound for the empirical CDF of `m` i.i.d. samples from `Q`. -/
theorem measureReal_empiricalCdfOfFintype_lt_le (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q) (t : ℝ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | empiricalCdfOfFintype (fun i ↦ ξ i ω) t < cdf Q t - ε} ≤
      rexp (-2 * (m : ℝ) * ε ^ 2) :=
  (measureReal_mono (s₁ := {ω | empiricalCdfOfFintype (fun i ↦ ξ i ω) t < cdf Q t - ε})
    fun _ h ↦ le_of_lt (mem_ofPred_eq.mp h)).trans
    (measureReal_empiricalCdfOfFintype_le_le hξ hindep hlaw t hε)

/-- **Repaired weak empirical quantile concentration**: for any probability measure `Q` on `ℝ`,
`m ≥ 1`, `0 ≤ ε`, `0 < η - ε`, and `η + ε < 1`, the empirical quantile at level `η` lies in
`[Q.quantile (η - ε), Q.quantile (η + ε)]` with probability at least `1 - 2 * exp (-2 m ε²)`. -/
theorem lemma8_quantile_weak_concentration (hξ : ∀ i, Measurable (ξ i))
    (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q) {η ε : ℝ} (hε : 0 ≤ ε)
    (hη_lo : 0 < η - ε) (hη_hi : η + ε < 1) :
    1 - 2 * rexp (-2 * (m : ℝ) * ε ^ 2) ≤ μ.real {ω |
      Q.quantile (η - ε) ≤ (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η ∧
      (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η ≤ Q.quantile (η + ε)} := by
  have hη0 : 0 < η := by linarith
  have hη1 : η < 1 := by linarith
  let q_lo : ℝ := Q.quantile (η - ε); let q_hi : ℝ := Q.quantile (η + ε)
  let E₁ : Set Ω := {ω | Q.real (Iio q_lo) + ε ≤
    ((m : ℝ)⁻¹) * ∑ i : Fin m, (Iio q_lo).indicator (1 : ℝ → ℝ) (ξ i ω)}
  let E₂ : Set Ω := {ω | empiricalCdfOfFintype (fun i ↦ ξ i ω) q_hi ≤ cdf Q q_hi - ε}
  have hE₁m : MeasurableSet E₁ := measurableSet_le measurable_const (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.indicator measurableSet_Iio).comp (hξ i)))
  have hE₂m : MeasurableSet E₂ := measurableSet_le
    ((measurable_empiricalCdfOfFintype_apply q_hi).comp (measurable_pi_iff.mpr hξ)) measurable_const
  refine measureReal_compl_ge_of_subset (hE₁m.union hE₂m) ((measureReal_union_le E₁ E₂).trans (by
    linarith [measureReal_bernoulli_avg_ge_le (A := Iio q_lo) measurableSet_Iio hξ hindep hlaw hε,
      measureReal_empiricalCdfOfFintype_le_le hξ hindep hlaw q_hi hε])) fun ω hω ↦ ?_
  rw [mem_compl_iff, mem_union, not_or] at hω
  let P_hat : Measure ℝ := (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ)
  refine ⟨?_, ?_⟩
  · by_contra hlt; push Not at hlt
    have hP_Iio : P_hat.real (Iio q_lo) =
        ((m : ℝ)⁻¹) * ∑ i : Fin m, (Iio q_lo).indicator (1 : ℝ → ℝ) (ξ i ω) := by
      rw [Measure.real, empiricalMeasureOfFintype_apply measurableSet_Iio, Fintype.card_fin,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        ENNReal.toReal_sum (fun i _ ↦ by by_cases hi : ξ i ω < q_lo <;> simp [hi])]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hi : ξ i ω < q_lo <;> simp [hi]
    have hη_le := (P_hat.le_cdf_quantile hη1).trans
      ((cdf_eq_real P_hat _).trans_le (measureReal_mono (Iic_subset_Iio.mpr hlt)))
    exact hω.1 (show Q.real (Iio q_lo) + ε ≤ _ by
      rw [← hP_Iio]; linarith [Q.measureReal_Iio_quantile_le hη_lo])
  · rw [P_hat.quantile_le_iff hη0 hη1]; by_contra hlt; push Not at hlt
    exact hω.2 (show empiricalCdfOfFintype (fun i ↦ ξ i ω) q_hi ≤ cdf Q q_hi - ε by
      rw [empiricalCdfOfFintype_def]; linarith [Q.le_cdf_quantile hη_hi])

/-- **Strict empirical quantile concentration for atomless distributions** (`1 - 2 e^{-2 m ε²}`):
under `[NullSingletonClass Q]`, `0 ≤ ε`, `0 < η - ε`, and `η + ε < 1`, the strict quantile
bracketing holds with probability at least `1 - 2 * exp (-2 m ε²)`. -/
theorem lemma8_quantile_strict_two_of_noAtoms [NullSingletonClass Q]
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q)
    {η ε : ℝ} (hε : 0 ≤ ε) (hη_lo : 0 < η - ε) (hη_hi : η + ε < 1) :
    1 - 2 * rexp (-2 * (m : ℝ) * ε ^ 2) ≤ μ.real {ω |
      Q.quantile (η - ε) < (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η ∧
      (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η < Q.quantile (η + ε)} := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      mul_one]; linarith [measureReal_nonneg (μ := μ) (s := {ω |
        Q.quantile (η - 0) < (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η ∧
        (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η < Q.quantile (η + 0)})]
  · have hη0 : 0 < η := by linarith
    have hη1 : η < 1 := by linarith
    let q_lo : ℝ := Q.quantile (η - ε); let q_hi : ℝ := Q.quantile (η + ε)
    have hcdf_lo : cdf Q q_lo = η - ε := Q.cdf_quantile_of_noAtoms hη_lo (by linarith)
    have hcdf_hi : cdf Q q_hi = η + ε := Q.cdf_quantile_of_noAtoms (by linarith) hη_hi
    let E₁ : Set Ω := {ω | cdf Q q_lo + ε ≤ empiricalCdfOfFintype (fun i ↦ ξ i ω) q_lo}
    let E₂ : Set Ω := {ω | empiricalCdfOfFintype (fun i ↦ ξ i ω) q_hi ≤ cdf Q q_hi - ε}
    let N : Set Ω := ⋃ i : Fin m, {ω | ξ i ω = q_hi}; have hξm := measurable_pi_iff.mpr hξ
    have hE₁m : MeasurableSet E₁ := measurableSet_le measurable_const
      ((measurable_empiricalCdfOfFintype_apply q_lo).comp hξm)
    have hE₂m : MeasurableSet E₂ := measurableSet_le
      ((measurable_empiricalCdfOfFintype_apply q_hi).comp hξm) measurable_const
    have hNm : MeasurableSet N :=
      MeasurableSet.iUnion fun i ↦ measurableSet_eq_fun (hξ i) measurable_const
    have hN_real : μ.real N = 0 := by
      have hN0 : μ N = 0 := measure_iUnion_null fun i ↦ by
        have hs : (μ.map (ξ i)) {q_hi} = 0 := by rw [hlaw i]; exact measure_singleton q_hi
        rwa [Measure.map_apply (hξ i) (measurableSet_singleton q_hi)] at hs
      simp [Measure.real, hN0]
    have hunion_le : μ.real (E₁ ∪ E₂ ∪ N) ≤ 2 * rexp (-2 * (m : ℝ) * ε ^ 2) := by
      have h1 := (measureReal_union_le (E₁ ∪ E₂) N).trans
        (add_le_add (measureReal_union_le E₁ E₂) hN_real.le)
      linarith [measureReal_empiricalCdfOfFintype_ge_le hξ hindep hlaw q_lo hε,
        measureReal_empiricalCdfOfFintype_le_le hξ hindep hlaw q_hi hε]
    refine measureReal_compl_ge_of_subset ((hE₁m.union hE₂m).union hNm) hunion_le fun ω hω ↦ ?_
    rw [mem_compl_iff, mem_union, mem_union, not_or, not_or] at hω; obtain ⟨⟨hω1, hω2⟩, hωN⟩ := hω
    let P_hat : Measure ℝ := (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ)
    refine ⟨?_, ?_⟩
    · rw [P_hat.lt_quantile_iff hη0 hη1]; by_contra hge; push Not at hge
      exact hω1 (show cdf Q q_lo + ε ≤ empiricalCdfOfFintype (fun i ↦ ξ i ω) q_lo by
        rw [hcdf_lo, empiricalCdfOfFintype_def]; linarith)
    · by_contra hge; push Not at hge
      let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin m ↦ |ξ i ω - q_hi|)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
        abs_pos.mpr (sub_ne_zero.mpr fun hi ↦ hωN (mem_iUnion.mpr ⟨i, hi⟩))
      let x : ℝ := q_hi - δ / 2; have hx_lt : x < q_hi := by dsimp [x]; linarith
      have hcdf_eq : cdf P_hat x = cdf P_hat q_hi := by
        change empiricalCdfOfFintype (fun i ↦ ξ i ω) x = empiricalCdfOfFintype (fun i ↦ ξ i ω) q_hi
        rw [empiricalCdfOfFintype_apply, empiricalCdfOfFintype_apply]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hle_iff : ξ i ω ≤ x ↔ ξ i ω ≤ q_hi := ⟨fun h ↦ h.trans hx_lt.le, fun h ↦ by
          have hdist : δ ≤ |ξ i ω - q_hi| := Finset.inf'_le _ (Finset.mem_univ i)
          rw [abs_of_nonpos (sub_nonpos.mpr h)] at hdist; dsimp [x]; linarith⟩
        by_cases hi : ξ i ω ≤ q_hi
        · rw [indicator_of_mem (mem_Iic.mpr (hle_iff.mpr hi)), indicator_of_mem (mem_Iic.mpr hi)]
        · rw [indicator_of_notMem (mt (fun hx ↦ hle_iff.mp (mem_Iic.mp hx)) hi),
            indicator_of_notMem (mt mem_Iic.mp hi)]
      have hlt_η : cdf P_hat q_hi < η := by
        have := (P_hat.lt_quantile_iff hη0 hη1).mp (hx_lt.trans_le hge); rwa [hcdf_eq] at this
      exact hω2 (show empiricalCdfOfFintype (fun i ↦ ξ i ω) q_hi ≤ cdf Q q_hi - ε by
        rw [hcdf_hi, empiricalCdfOfFintype_def]; linarith)

/-- **Strict empirical quantile concentration for atomless distributions** (`1 - 4 e^{-2 m ε²}`):
under `[NullSingletonClass Q]`, `0 ≤ ε`, `0 < η - ε`, and `η + ε < 1`, the strict quantile
bracketing holds with probability at least `1 - 4 * exp (-2 m ε²)`. -/
theorem lemma8_quantile_strict_of_noAtoms [NullSingletonClass Q]
    (hξ : ∀ i, Measurable (ξ i)) (hindep : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = Q)
    {η ε : ℝ} (hε : 0 ≤ ε) (hη_lo : 0 < η - ε) (hη_hi : η + ε < 1) :
    1 - 4 * rexp (-2 * (m : ℝ) * ε ^ 2) ≤ μ.real {ω |
      Q.quantile (η - ε) < (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η ∧
      (empiricalMeasureOfFintype (fun i ↦ ξ i ω) : Measure ℝ).quantile η < Q.quantile (η + ε)} :=
  (by linarith [Real.exp_pos (-2 * (m : ℝ) * ε ^ 2)] :
    1 - 4 * rexp (-2 * (m : ℝ) * ε ^ 2) ≤ 1 - 2 * rexp (-2 * (m : ℝ) * ε ^ 2)).trans
    (lemma8_quantile_strict_two_of_noAtoms hξ hindep hlaw hε hη_lo hη_hi)

/-- **Dirac atom counterexample to unguarded strict quantile concentration**: for
`Q = Measure.dirac 0`, `m = 16`, `η = 1 / 2`, and `ε = 1 / 4`, the strict quantile event under
`Q^{\otimes 16}` has probability `0`, whereas `1 - 4 * exp (-2 * 16 * (1 / 4)²) > 0`. -/
theorem lemma8_strict_counterexample_dirac :
    let Q : Measure ℝ := Measure.dirac 0
    let μ : Measure (Fin 16 → ℝ) := Measure.pi fun _ : Fin 16 ↦ Q
    let η : ℝ := 1 / 2; let ε : ℝ := 1 / 4
    μ.real {ω : Fin 16 → ℝ |
      Q.quantile (η - ε) < (empiricalMeasureOfFintype ω : Measure ℝ).quantile η ∧
      (empiricalMeasureOfFintype ω : Measure ℝ).quantile η < Q.quantile (η + ε)} = 0 ∧
    0 < 1 - 4 * rexp (-2 * (16 : ℝ) * ε ^ 2) := by
  dsimp only; have hq_dirac : ∀ u : ℝ, 0 < u → u < 1 → (Measure.dirac (0 : ℝ)).quantile u = 0 := by
    intro u hu0 hu1; apply le_antisymm
    · rw [Measure.quantile_le_iff _ hu0 hu1, cdf_dirac]; simp [hu1.le]
    · by_contra hneg; push Not at hneg
      have hle := Measure.le_cdf_quantile (Measure.dirac (0 : ℝ)) hu1
      rw [cdf_dirac, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hneg h).elim] at hle; linarith
  have hlo := hq_dirac ((1 / 2 : ℝ) - 1 / 4) (by norm_num) (by norm_num)
  have hhi := hq_dirac ((1 / 2 : ℝ) + 1 / 4) (by norm_num) (by norm_num); refine ⟨?_, ?_⟩
  · rw [show {ω : Fin 16 → ℝ |
        (Measure.dirac (0 : ℝ)).quantile ((1 / 2 : ℝ) - 1 / 4) <
          (empiricalMeasureOfFintype ω : Measure ℝ).quantile (1 / 2) ∧
        (empiricalMeasureOfFintype ω : Measure ℝ).quantile (1 / 2) <
          (Measure.dirac (0 : ℝ)).quantile ((1 / 2 : ℝ) + 1 / 4)} = ∅ by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, hlo, hhi]
      exact fun ⟨h1, h2⟩ ↦ lt_asymm h1 h2, measureReal_empty]
  · rw [show -2 * (16 : ℝ) * (1 / 4 : ℝ) ^ 2 = -2 by norm_num]
    have hexp1 : (5 / 2 : ℝ) < rexp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp2 : (4 : ℝ) < rexp 2 := by
      have hsq := mul_lt_mul hexp1 hexp1.le (by positivity) (by positivity)
      rw [← Real.exp_add, one_add_one_eq_two] at hsq; linarith
    have hexp_neg2 : rexp (-2) < 1 / 4 := by
      rw [Real.exp_neg]
      exact ((inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2).trans_eq (by norm_num)
    linarith

end EmpiricalQuantileConcentration

/-! ### 3. Non-Centered Sub-Exponential Bernstein Concentration (App. A.1 Lemma 10) -/

/-- Explicit universal exponent constant `1 / 48` for $\psi_1$-Orlicz Bernstein concentration. -/
def bernsteinSubexpConst : ℝ := 1 / 48
theorem bernsteinSubexpConst_def : bernsteinSubexpConst = 1 / 48 := by rfl
@[simp] theorem bernsteinSubexpConst_pos : 0 < bernsteinSubexpConst := by
  rw [bernsteinSubexpConst_def]; norm_num

/-- **Non-centered sub-exponential Bernstein inequality**: for `N ≥ 1`, independent real random
variables `X₁, …, X_N` with centered $\psi_1$-Orlicz norms bounded by `K > 0`, and any `t ≥ 0`,
`ℙ(|N⁻¹ ∑ᵢ (Xᵢ - 𝔼[Xᵢ])| ≥ t) ≤ 2 exp (-bernsteinSubexpConst * N * min (t² / K², t / K))`. -/
theorem lemma9_bernstein_subexponential {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hindep : iIndepFun X μ) {K : ℝ} (hK : 0 < K)
    (hmem : ∀ i, MemOrliczPsi 1 (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ)
    (hle : ∀ i, psiOrliczNorm 1 (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
      2 * rexp (-bernsteinSubexpConst * (N : ℝ) * min (t ^ 2 / K ^ 2) (t / K)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, min_self,
      mul_zero, Real.exp_zero, mul_one]; exact measureReal_le_one.trans one_le_two
  · have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let Y : Fin N → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
    have hY_meas : ∀ i, AEStronglyMeasurable (Y i) μ :=
      fun i ↦ (hX i).sub aestronglyMeasurable_const
    have hY_indep : iIndepFun Y μ :=
      hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ measurable_id.sub measurable_const)
    have hY_mean : ∀ i, ∫ ω, Y i ω ∂μ = 0 := fun i ↦ by
      have hX_int : Integrable (X i) μ := by
        rw [show X i = fun ω ↦ Y i ω + ∫ ω', X i ω' ∂μ by ext ω; dsimp [Y]; ring]
        exact ((hmem i).integrable zero_lt_one (hY_meas i)).add (integrable_const _)
      dsimp [Y]; rw [integral_sub hX_int (integrable_const _), integral_const, probReal_univ,
        one_smul, sub_self]
    have hY_lux : ∀ i, eLuxemburgNorm (expPowerYoung 1) (Y i) μ ≤ ENNReal.ofReal K := fun i ↦ by
      rw [eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm, ← ENNReal.ofReal_toReal (hmem i)]
      exact ENNReal.ofReal_le_ofReal (hle i)
    rw [show {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, Y i ω|} =
        {ω | (N : ℝ) * t ≤ |∑ i : Fin N, Y i ω|} by
      ext ω; simp only [mem_ofPred_eq, one_div]
      rw [abs_mul, abs_inv, abs_of_pos hN_pos, inv_mul_eq_div, le_div_iff₀ hN_pos, mul_comm]]
    refine (ProbabilityTheory.iIndepFun.measureReal_abs_sum_ge_le_of_hasSubexponentialMGF
      (s := Finset.univ) hY_indep (by positivity : 0 < 3 * K)
      (fun i _ ↦ hasSubexponentialMGF_of_eLuxemburgNorm_expPowerYoung_one hK (hY_meas i)
        (hY_mean i) (hY_lux i)) (fun i _ ↦ hY_mean i) (mul_pos hN_pos ht_pos)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    rw [Finset.card_univ, Fintype.card_fin, bernsteinSubexpConst_def,
      show -((N : ℝ) * t) ^ 2 / (4 * ((N : ℝ) * (3 * K) ^ 2 + 3 * K * ((N : ℝ) * t))) =
        -((N : ℝ) * t ^ 2 / (36 * K ^ 2 + 12 * K * t)) by field_simp [hN_pos.ne']; ring]
    have hden2 : 0 < 36 * K ^ 2 + 12 * K * t := by positivity
    rcases le_total t K with htK | hKt
    · have h1 : (1 / 48 : ℝ) * (N : ℝ) * (t ^ 2 / K ^ 2) ≤
          (N : ℝ) * t ^ 2 / (36 * K ^ 2 + 12 * K * t) := by
        rw [show (1 / 48 : ℝ) * (N : ℝ) * (t ^ 2 / K ^ 2) =
            ((N : ℝ) * t ^ 2) / (48 * K ^ 2) by ring]
        exact div_le_div_of_nonneg_left (by positivity) hden2
          (by nlinarith [mul_nonneg hK.le (sub_nonneg.mpr htK)])
      nlinarith [min_le_left (t ^ 2 / K ^ 2) (t / K), hN_pos]
    · have h1 : (1 / 48 : ℝ) * (N : ℝ) * (t / K) ≤ (N : ℝ) * t ^ 2 / (36 * K ^ 2 + 12 * K * t) := by
        rw [show (1 / 48 : ℝ) * (N : ℝ) * (t / K) = ((N : ℝ) * t) / (48 * K) by ring,
          div_le_div_iff₀ (by positivity) hden2]
        nlinarith [mul_nonneg (mul_pos hN_pos (mul_pos ht_pos hK)).le (sub_nonneg.mpr hKt)]
      nlinarith [min_le_right (t ^ 2 / K ^ 2) (t / K), hN_pos]

/-- Centered specialization of `lemma9_bernstein_subexponential` when every `X i` has zero mean. -/
theorem lemma9_bernstein_subexponential_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N) {X : Fin N → Ω → ℝ}
    (hX : ∀ i, AEStronglyMeasurable (X i) μ) (hindep : iIndepFun X μ)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = 0) {K : ℝ} (hK : 0 < K) (hmem : ∀ i, MemOrliczPsi 1 (X i) μ)
    (hle : ∀ i, psiOrliczNorm 1 (X i) μ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, X i ω|} ≤
      2 * rexp (-bernsteinSubexpConst * (N : ℝ) * min (t ^ 2 / K ^ 2) (t / K)) := by
  simpa only [hmean, sub_zero] using lemma9_bernstein_subexponential hN hX hindep hK
    (fun i ↦ by simpa only [hmean i, sub_zero] using hmem i)
    (fun i ↦ by simpa only [hmean i, sub_zero] using hle i) ht

/-- Existential universal-constant formulation of `lemma9_bernstein_subexponential`. -/
theorem exists_lemma9_bernstein_subexponential :
    ∃ c_B : ℝ, 0 < c_B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {N : ℕ}, 1 ≤ N → ∀ {X : Fin N → Ω → ℝ},
      (∀ i, AEStronglyMeasurable (X i) μ) → iIndepFun X μ → ∀ {K : ℝ}, 0 < K →
      (∀ i, MemOrliczPsi 1 (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ) →
      (∀ i, psiOrliczNorm 1 (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ) μ ≤ K) → ∀ {t : ℝ}, 0 ≤ t →
        μ.real {ω | t ≤ |(1 / (N : ℝ)) * ∑ i : Fin N, (X i ω - ∫ ω', X i ω' ∂μ)|} ≤
          2 * rexp (-c_B * (N : ℝ) * min (t ^ 2 / K ^ 2) (t / K)) :=
  ⟨bernsteinSubexpConst, bernsteinSubexpConst_pos,
    fun {_} _ {_} _ {_} hN {_} hX hindep {_} hK hmem hle {_} ht ↦
      lemma9_bernstein_subexponential hN hX hindep hK hmem hle ht⟩

/-! ### 4. Sub-Gaussian Isotropic Covariance Concentration (App. A.1 Lemma 11) + Counterexample -/

/-- Sum of rank-one lifts of the rows of `M : Matrix (Fin N) (Fin n) ℝ` equals `Mᵀ * M`. -/
theorem sum_rankOneLift_eq_transpose_mul {N n : ℕ} (M : Matrix (Fin N) (Fin n) ℝ) :
    (∑ i : Fin N, rankOneLift (M i)) = Mᵀ * M := by
  ext j k; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]

/-- Sample-complexity constant `C_K = 96 * (K ^ 2 + 2)` in sub-Gaussian covariance concentration. -/
def covSubgaussianConstC (K : ℝ) : ℝ := 96 * (K ^ 2 + 2)
theorem covSubgaussianConstC_def (K : ℝ) : covSubgaussianConstC K = 96 * (K ^ 2 + 2) := by rfl
@[simp] theorem covSubgaussianConstC_pos (K : ℝ) : 0 < covSubgaussianConstC K := by
  rw [covSubgaussianConstC_def]; positivity

/-- Tail-rate constant `c_K = 1 / (48 * (K ^ 2 + 2)) ^ 2` in sub-Gaussian covariance bounds. -/
def covSubgaussianConstc (K : ℝ) : ℝ := 1 / (48 * (K ^ 2 + 2)) ^ 2
theorem covSubgaussianConstc_def (K : ℝ) :
    covSubgaussianConstc K = 1 / (48 * (K ^ 2 + 2)) ^ 2 := by rfl
@[simp] theorem covSubgaussianConstc_pos (K : ℝ) : 0 < covSubgaussianConstc K := by
  rw [covSubgaussianConstc_def]; positivity

private lemma dotProduct_rankOneLift_mulVec {n : ℕ} (v u : Fin n → ℝ) :
    dotProduct u ((rankOneLift v).mulVec u) = (dotProduct v u) ^ 2 := by
  rw [rankOneLift_def, vecOuter_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm v u, sq]
private lemma eLuxemburgNorm_expPowerYoung_eq_eOrliczPsiNorm {Ω : Type*} [MeasurableSpace Ω]
    (α : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    eLuxemburgNorm (expPowerYoung α) X μ = eOrliczPsiNorm α X μ := by
  simp only [eLuxemburgNorm_def, eOrliczPsiNorm_def, expPowerYoung_apply, psiOrlicz_def,
    NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs]
private lemma inv_log_two_le_two : 1 / Real.log 2 ≤ 2 := by
  have hexp12_lt : rexp (1 / 2) < 2 := by
    refine (sq_lt_sq₀ (Real.exp_nonneg _) zero_le_two).mp ?_
    rw [sq, ← Real.exp_add, add_halves]; linarith [Real.exp_one_lt_d9]
  rw [div_le_iff₀ (Real.log_pos one_lt_two)]
  linarith [(Real.lt_log_iff_exp_lt zero_lt_two).mpr hexp12_lt]
private lemma eLuxemburgNorm_sq_sub_one_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : AEStronglyMeasurable Y μ) {K : ℝ} (hK : 0 < K)
    (hmem : MemOrliczPsi 2 Y μ) (hle : psiOrliczNorm 2 Y μ ≤ K) :
    eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Y ω ^ 2 - 1) μ ≤ ENNReal.ofReal (K ^ 2 + 2) := by
  have hY2 : eLuxemburgNorm (expPowerYoung 2) Y μ ≤ ENNReal.ofReal K := by
    rw [eLuxemburgNorm_expPowerYoung_eq_eOrliczPsiNorm, ← ENNReal.ofReal_toReal hmem]
    exact ENNReal.ofReal_le_ofReal hle
  have hmul : eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Y ω ^ 2) μ ≤
      eLuxemburgNorm (expPowerYoung 2) Y μ * eLuxemburgNorm (expPowerYoung 2) Y μ := by
    simpa only [sq] using eLuxemburgNorm_expPowerYoung_one_mul_le hY hY
  have hsq : eLuxemburgNorm (expPowerYoung 1) (fun ω ↦ Y ω ^ 2) μ ≤ ENNReal.ofReal (K ^ 2) :=
    hmul.trans ((mul_le_mul' hY2 hY2).trans_eq (by rw [← ENNReal.ofReal_mul hK.le, ← sq]))
  have hc1 : eLuxemburgNorm (expPowerYoung 1) (fun _ : Ω ↦ (-1 : ℝ)) μ ≤ ENNReal.ofReal 2 :=
    (eLuxemburgNorm_expPowerYoung_one_const (-1 : ℝ)).trans
      (ENNReal.ofReal_le_ofReal (by rw [abs_neg, abs_one]; exact inv_log_two_le_two))
  rw [show (fun ω : Ω ↦ Y ω ^ 2 - 1) = (fun ω ↦ Y ω ^ 2) + (fun _ ↦ (-1 : ℝ)) by
    ext ω; simp [sub_eq_add_neg]]
  exact (eLuxemburgNorm_add_le (isYoungFunction_expPowerYoung le_rfl) (hY.pow 2)
    aestronglyMeasurable_const).trans
    ((add_le_add hsq hc1).trans_eq (ENNReal.ofReal_add (sq_nonneg K) zero_le_two).symm)
private lemma dotProduct_eigenvectorBasis_self {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.IsHermitian) (k : Fin n) :
    dotProduct (⇑(hX.eigenvectorBasis k)) (⇑(hX.eigenvectorBasis k)) = 1 := by
  have h1 : ⟪hX.eigenvectorBasis k, hX.eigenvectorBasis k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hX.eigenvectorBasis.orthonormal.1 k, one_pow]
  rw [PiLp.inner_apply] at h1
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using h1
private lemma dotProduct_ofLp_self_of_norm_eq_one {n : ℕ} {u : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) : dotProduct u.ofLp u.ofLp = 1 := by
  have hsq := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at hsq
  rw [dotProduct_self_eq_sum_sq]; simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
private lemma spectralNorm_isSymm_le_two_mul_of_isCover {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) {N_cov : Finset (EuclideanSpace ℝ (Fin n))}
    (hN_sub : (N_cov : Set (EuclideanSpace ℝ (Fin n))) ⊆ sphere 0 1)
    (hcover : IsCover (1 / 4 : ℝ≥0) (sphere (0 : EuclideanSpace ℝ (Fin n)) 1) N_cov)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ N_cov, |dotProduct u.ofLp (B *ᵥ u.ofLp)| ≤ M) :
    spectralNorm B ≤ 2 * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(Subsingleton.elim B 0 : B = 0), show spectralNorm (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 by
      simpa using spectralNorm_smul 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)]; positivity
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hHerm : B.IsHermitian := by
      rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hB
    obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image Finset.univ
      (fun k : Fin n ↦ |hHerm.eigenvalues k|) Finset.univ_nonempty
    let b := hHerm.eigenvectorBasis
    have hinner_eq : ∀ p q : EuclideanSpace ℝ (Fin n),
        ⟪p, B.toEuclideanLin q⟫_ℝ = dotProduct p.ofLp (B *ᵥ q.ofLp) := fun p q ↦ by
      rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
    have hrepr_B : ∀ (w : EuclideanSpace ℝ (Fin n)) (k : Fin n),
        b.repr (B.toEuclideanLin w) k = hHerm.eigenvalues k * b.repr w k := fun w k ↦ by
      rw [b.repr_apply_apply, b.repr_apply_apply, hinner_eq]
      have hsym : dotProduct (b k).ofLp (B *ᵥ w.ofLp) = dotProduct (B *ᵥ (b k).ofLp) w.ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose, hB.eq, dotProduct_comm]
      have h2 : ⟪b k, w⟫_ℝ = dotProduct (b k).ofLp w.ofLp := by
        rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
      rw [h2, hsym, hHerm.mulVec_eigenvectorBasis k, smul_dotProduct, smul_eq_mul]
    have hspec_le : spectralNorm B ≤ |hHerm.eigenvalues k₀| := by
      rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_le_iff (abs_nonneg _)]; intro w
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp ?_
      rw [← b.repr.norm_map (B.toEuclideanLin w), ← b.repr.norm_map w, mul_pow,
        EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [hrepr_B w k, Real.norm_eq_abs, abs_mul, mul_pow, Real.norm_eq_abs, sq_abs (b.repr w k)]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (abs_nonneg _) (hk₀_max k (Finset.mem_univ k)) 2) (sq_nonneg _)
    let u : EuclideanSpace ℝ (Fin n) := b k₀; have hu_norm : ‖u‖ = 1 := b.orthonormal.1 k₀
    obtain ⟨v, hvN, huv⟩ := hcover.exists_norm_sub_le (by simp [hu_norm] : u ∈ sphere 0 1)
    have hv_norm : ‖v‖ = 1 := by simpa using hN_sub hvN
    have huBu : |dotProduct u.ofLp (B *ᵥ u.ofLp)| = |hHerm.eigenvalues k₀| := by
      rw [show B *ᵥ u.ofLp = hHerm.eigenvalues k₀ • u.ofLp from hHerm.mulVec_eigenvectorBasis k₀,
        dotProduct_smul, smul_eq_mul, dotProduct_eigenvectorBasis_self hHerm k₀, mul_one]
    let T := LinearMap.toContinuousLinearMap B.toEuclideanLin
    have hpert := T.abs_real_inner_sub_le hu_norm.le hv_norm.le
      (by simpa using huv : ‖u - v‖ ≤ 1 / 4) (by simpa using huv : ‖u - v‖ ≤ 1 / 4)
    change |⟪u, B.toEuclideanLin u⟫_ℝ - ⟪v, B.toEuclideanLin v⟫_ℝ| ≤ 2 * (1 / 4) * ‖T‖ at hpert
    rw [hinner_eq u u, hinner_eq v v, show ‖T‖ = spectralNorm B by
      rw [spectralNorm_eq_matrix_spectralNorm, Matrix.spectralNorm_def]] at hpert
    have htri := (abs_sub_abs_le_abs_sub _ _).trans hpert; rw [huBu] at htri; linarith [hM v hvN]

/-- **Sub-Gaussian isotropic covariance concentration**: for any `K > 0`, `N ≥ 1`, `n : ℕ`,
independent isotropic random vectors `A : Fin N → Ω → Fin n → ℝ` with unit-direction $\psi_2$ Orlicz
norm at most `K`, and every `t ≥ 0`, setting `δ = covSubgaussianConstC K * √(n / N) + t / √N`,
`spectralNorm ((1 / N) • ∑ᵢ aᵢ aᵢᵀ - 1) ≤ max δ (δ²)` holds with probability at least
`1 - 2 * exp (-covSubgaussianConstc K * t²)`. -/
theorem lemma10_subgaussian_isotropic_covariance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {K : ℝ} (hK : 0 < K) {N n : ℕ} (hN : 1 ≤ N)
    {A : Fin N → Ω → Fin n → ℝ} (hA : ∀ i, Measurable (A i)) (hindep : iIndepFun A μ)
    (hiso : ∀ i : Fin N, ∀ u : Fin n → ℝ, ∫ ω, (dotProduct (A i ω) u) ^ 2 ∂μ = dotProduct u u)
    (hsubG : ∀ i : Fin N, ∀ u : Fin n → ℝ, dotProduct u u = 1 →
      MemOrliczPsi 2 (fun ω ↦ dotProduct (A i ω) u) μ ∧
        psiOrliczNorm 2 (fun ω ↦ dotProduct (A i ω) u) μ ≤ K) {t : ℝ} (ht : 0 ≤ t) :
    let δ : ℝ := covSubgaussianConstC K * √((n : ℝ) / (N : ℝ)) + t / √(N : ℝ)
    1 - 2 * rexp (-covSubgaussianConstc K * t ^ 2) ≤ μ.real {ω |
      spectralNorm ((1 / (N : ℝ)) • ∑ i : Fin N, rankOneLift (A i ω) - 1) ≤ max δ (δ ^ 2)} := by
  intro δ; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCK_pos : 0 < covSubgaussianConstC K := covSubgaussianConstC_pos K
  have hδ_nonneg : 0 ≤ δ := by dsimp [δ]; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show {ω : Ω | spectralNorm ((1 / (N : ℝ)) • ∑ i : Fin N, rankOneLift (A i ω) - 1) ≤
        max δ (δ ^ 2)} = univ by
      ext ω; simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [(Subsingleton.elim _ 0 : ((1 / (N : ℝ)) • ∑ i, rankOneLift (A i ω) - 1 :
        Matrix (Fin 0) (Fin 0) ℝ) = 0), show spectralNorm (0 : Matrix (Fin 0) (Fin 0) ℝ) = 0 by
        simpa using spectralNorm_smul 0 (0 : Matrix (Fin 0) (Fin 0) ℝ)]
      exact hδ_nonneg.trans (le_max_left _ _), probReal_univ]
    linarith [Real.exp_pos (-covSubgaussianConstc K * t ^ 2)]
  · obtain ⟨N_cov, hN_sub, hcover, hcard⟩ :=
      exists_finset_isCover_sphere_euclideanSpace n (η := (1 / 4 : ℝ≥0)) (by norm_num)
    have hcard9 : (N_cov.card : ℝ) ≤ (9 : ℝ) ^ n := hcard.trans_eq (by norm_num)
    let K₁ : ℝ := K ^ 2 + 2; have hK₁_pos : 0 < K₁ := by positivity
    let cK : ℝ := covSubgaussianConstc K; have hcK_pos : 0 < cK := covSubgaussianConstc_pos K
    let x : ℝ := (n : ℝ) * Real.log 9 + cK * t ^ 2
    have hlog9_pos : 0 < Real.log 9 := Real.log_pos (by norm_num)
    have hx_pos : 0 < x := by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn; dsimp [x]; positivity
    let B (ω : Ω) : Matrix (Fin n) (Fin n) ℝ := (1 / (N : ℝ)) • ∑ i : Fin N, rankOneLift (A i ω) - 1
    let thr : ℝ := 12 * K₁ * (√(x / N) + x / N)
    let Z (u : Fin n → ℝ) (i : Fin N) (ω : Ω) : ℝ := (dotProduct (A i ω) u) ^ 2 - 1
    have hZm (u : Fin n → ℝ) (i : Fin N) : Measurable (Z u i) :=
      (((measurable_dotProduct_left u).comp (hA i)).pow_const 2).sub measurable_const
    let E (u : EuclideanSpace ℝ (Fin n)) : Set Ω :=
      {ω | thr < |dotProduct u.ofLp ((B ω) *ᵥ u.ofLp)|}
    have hB_quad : ∀ u ∈ N_cov, ∀ ω : Ω, dotProduct u.ofLp ((B ω) *ᵥ u.ofLp) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, Z u.ofLp i ω := fun u hu ω ↦ by
      have hu_unit := dotProduct_ofLp_self_of_norm_eq_one (by simpa using hN_sub hu)
      dsimp only [B, Z]; rw [sub_mulVec, one_mulVec, dotProduct_sub, hu_unit, smul_mulVec,
        dotProduct_smul, smul_eq_mul, one_div, sum_mulVec, dotProduct_sum]
      simp_rw [dotProduct_rankOneLift_mulVec, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, mul_sub,
        inv_mul_cancel₀ hN_pos.ne']
    have hE_meas : ∀ u ∈ N_cov, MeasurableSet (E u) := fun u hu ↦ by
      rw [show E u = {ω | thr < |(N : ℝ)⁻¹ * ∑ i : Fin N, Z u.ofLp i ω|} by
        ext ω; simp only [E, mem_ofPred_eq, hB_quad u hu ω]]
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hZm u.ofLp i)))
    have hE_tail : ∀ u ∈ N_cov, μ.real (E u) ≤ 2 * rexp (-x) := fun u hu ↦ by
      have hu_unit := dotProduct_ofLp_self_of_norm_eq_one (by simpa using hN_sub hu)
      have hZ_indep : iIndepFun (Z u.ofLp) μ :=
        hindep.comp (fun _ v ↦ (dotProduct v u.ofLp) ^ 2 - 1)
          (fun _ ↦ ((measurable_dotProduct_left u.ofLp).pow_const 2).sub measurable_const)
      have hZ_mean : ∀ i, ∫ ω, Z u.ofLp i ω ∂μ = 0 := fun i ↦ by
        obtain ⟨hm2, _⟩ := hsubG i u.ofLp hu_unit
        have hint2 : Integrable (fun ω ↦ (dotProduct (A i ω) u.ofLp) ^ 2) μ := by
          simpa using (hm2.memLp two_pos
            ((measurable_dotProduct_left u.ofLp).comp (hA i)).aestronglyMeasurable 2).integrable_sq
        dsimp [Z]; rw [integral_sub hint2 (integrable_const 1), hiso i u.ofLp, hu_unit,
          integral_const, probReal_univ, one_smul, sub_self]
      have hZ_norm : ∀ i, eLuxemburgNorm (expPowerYoung 1) (Z u.ofLp i) μ ≤
          ENNReal.ofReal K₁ := fun i ↦ eLuxemburgNorm_sq_sub_one_le
        ((measurable_dotProduct_left u.ofLp).comp (hA i)).aestronglyMeasurable hK
        (hsubG i u.ofLp hu_unit).1 (hsubG i u.ofLp hu_unit).2
      rw [show E u = {ω | thr < |(N : ℝ)⁻¹ * ∑ i : Fin N, Z u.ofLp i ω|} by
        ext ω; simp only [E, mem_ofPred_eq, hB_quad u hu ω]]
      exact bernstein_orliczPsi1_tail hN hK₁_pos hx_pos hZ_indep
        (fun i ↦ (hZm u.ofLp i).aestronglyMeasurable) hZ_mean hZ_norm
    let Bad : Set Ω := ⋃ u ∈ N_cov, E u
    have hBad_le : μ.real Bad ≤ 2 * rexp (-cK * t ^ 2) := by
      have h9exp : (9 : ℝ) ^ n * rexp (-x) = rexp (-cK * t ^ 2) := by
        rw [show (9 : ℝ) ^ n = rexp ((n : ℝ) * Real.log 9) by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)], ← Real.exp_add]
        congr 1; dsimp [x]; ring
      calc μ.real Bad ≤ (N_cov.card : ℝ) * (2 * rexp (-x)) :=
            (measureReal_biUnion_finset_le _ _).trans
              ((Finset.sum_le_sum fun u hu ↦ hE_tail u hu).trans_eq (by simp [nsmul_eq_mul]))
        _ ≤ (9 : ℝ) ^ n * (2 * rexp (-x)) := mul_le_mul_of_nonneg_right hcard9 (by positivity)
        _ = 2 * rexp (-cK * t ^ 2) := by rw [← mul_left_comm, h9exp]
    have h2thr_le : 2 * thr ≤ max δ (δ ^ 2) := by
      let M₀ : ℝ := 24 * K₁; have hM₀_ge1 : 1 ≤ M₀ := by dsimp [M₀, K₁]; nlinarith [sq_nonneg K]
      let u₀ : ℝ := √(x / N); have hu₀_nn : 0 ≤ u₀ := Real.sqrt_nonneg _
      have h2thr_eq : 2 * thr = M₀ * (u₀ + u₀ ^ 2) := by
        dsimp [thr, M₀, u₀]; rw [Real.sq_sqrt (div_nonneg hx_pos.le hN_pos.le)]; ring
      let w : ℝ := 2 * M₀ * u₀; have hw_nn : 0 ≤ w := by positivity
      have hw_max : M₀ * (u₀ + u₀ ^ 2) ≤ max w (w ^ 2) := by
        rcases le_total w 1 with hw1 | hw1
        · have hu₀_le1 : u₀ ≤ 1 := by dsimp [w] at hw1; nlinarith
          exact (by dsimp [w]; nlinarith [mul_nonneg hu₀_nn (sub_nonneg.mpr hu₀_le1)] :
            M₀ * (u₀ + u₀ ^ 2) ≤ w).trans (le_max_left _ _)
        · have h2 : M₀ * u₀ ^ 2 ≤ 2 * M₀ ^ 2 * u₀ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_right hM₀_ge1 (sq_nonneg u₀), sq_nonneg (M₀ * u₀)]
          exact (by dsimp [w] at hw1 ⊢; nlinarith : M₀ * (u₀ + u₀ ^ 2) ≤ w ^ 2).trans
            (le_max_right _ _)
      have hlog9_le4 : Real.log 9 ≤ 4 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        calc (9 : ℝ) ≤ (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (rexp 1) ^ 4 :=
              pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
          _ = rexp 4 := by rw [← Real.exp_nat_mul]; norm_num
      have hsqrt_log9 : √(Real.log 9) ≤ 2 := (Real.sqrt_le_sqrt hlog9_le4).trans_eq
        (by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two])
      have hw_le_δ : w ≤ δ := by
        dsimp [w, u₀, x]; rw [add_div]
        have hsub_add : √((n : ℝ) * Real.log 9 / N + cK * t ^ 2 / N) ≤
            √((n : ℝ) * Real.log 9 / N) + √(cK * t ^ 2 / N) := by
          refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_
          rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
            Real.sq_sqrt (by positivity)]
          linarith [mul_nonneg (Real.sqrt_nonneg ((n : ℝ) * Real.log 9 / N))
            (Real.sqrt_nonneg (cK * t ^ 2 / N))]
        have hpart1 : 2 * M₀ * √((n : ℝ) * Real.log 9 / N) ≤
            covSubgaussianConstC K * √((n : ℝ) / N) := by
          rw [show (n : ℝ) * Real.log 9 / N = Real.log 9 * ((n : ℝ) / N) by ring,
            Real.sqrt_mul hlog9_pos.le, ← mul_assoc, covSubgaussianConstC_def]
          exact mul_le_mul_of_nonneg_right (by dsimp [M₀, K₁]; nlinarith) (Real.sqrt_nonneg _)
        have hpart2 : 2 * M₀ * √(cK * t ^ 2 / N) = t / √N := by
          have hcK_eq : cK = (2 * M₀)⁻¹ ^ 2 := by
            dsimp [cK, M₀, K₁]; rw [covSubgaussianConstc_def, one_div, ← inv_pow]; congr 1; ring
          rw [hcK_eq, show (2 * M₀)⁻¹ ^ 2 * t ^ 2 / N = ((2 * M₀)⁻¹ * t / √N) ^ 2 by
            rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le], Real.sqrt_sq (by positivity)]
          field_simp [show 2 * M₀ ≠ 0 by positivity]
        nlinarith [mul_le_mul_of_nonneg_left hsub_add (by positivity : 0 ≤ 2 * M₀)]
      exact h2thr_eq.trans_le (hw_max.trans (max_le_max hw_le_δ (pow_le_pow_left₀ hw_nn hw_le_δ 2)))
    refine measureReal_compl_ge_of_subset (N_cov.measurableSet_biUnion fun u hu ↦ hE_meas u hu)
      hBad_le fun ω hω ↦ ?_
    have hω_all : ∀ u ∈ N_cov, |dotProduct u.ofLp ((B ω) *ᵥ u.ofLp)| ≤ thr := fun u hu ↦ by
      by_contra hgt; push Not at hgt; exact hω (mem_biUnion hu hgt)
    have hB_symm : (B ω).IsSymm := by
      dsimp [B]; rw [Matrix.IsSymm, transpose_sub, transpose_one, transpose_smul, transpose_sum]
      congr 2; exact Finset.sum_congr rfl fun i _ ↦ (isSymm_rankOneLift (A i ω)).eq
    exact (spectralNorm_isSymm_le_two_mul_of_isCover hB_symm hN_sub hcover
      (by dsimp [thr]; positivity) hω_all).trans h2thr_le

private lemma stdGaussianMatrix_row_dotProduct_sq_integral {N n : ℕ} (i : Fin N) (u : Fin n → ℝ) :
    ∫ a, (dotProduct (a i) u) ^ 2 ∂stdGaussianMatrixMeasure N n = dotProduct u u := by
  have hm : Measurable (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u) :=
    (measurable_dotProduct_left u).comp (measurable_pi_apply i)
  have hmap : (stdGaussianMatrixMeasure N n).map (fun a ↦ dotProduct (a i) u) =
      gaussianReal 0 (Real.toNNReal (dotProduct u u)) := by
    rw [map_row_comp_stdGaussianMatrixMeasure i (measurable_dotProduct_left u),
      map_dotProduct_stdGaussianVecMeasure]
  have hvar := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal (dotProduct u u))
  rw [variance_eq_integral aemeasurable_id] at hvar
  simp only [id_eq, integral_id_gaussianReal, sub_zero,
    Real.coe_toNNReal _ (dotProduct_self_nonneg u)] at hvar
  exact (integral_map hm.aemeasurable (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    (μ := stdGaussianMatrixMeasure N n)).symm.trans (by rw [hmap]; exact hvar)
private lemma stdGaussianMatrix_row_dotProduct_subG {N n : ℕ} (i : Fin N) {u : Fin n → ℝ}
    (hu : dotProduct u u = 1) :
    MemOrliczPsi 2 (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u) (stdGaussianMatrixMeasure N n) ∧
    psiOrliczNorm 2 (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u)
      (stdGaussianMatrixMeasure N n) ≤ √(8 / 3) ∧
    Integrable (fun a : Fin N → Fin n → ℝ ↦ (dotProduct (a i) u) ^ 2)
      (stdGaussianMatrixMeasure N n) := by
  have hm : Measurable (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u) :=
    (measurable_dotProduct_left u).comp (measurable_pi_apply i)
  have hmap : (stdGaussianMatrixMeasure N n).map (fun a ↦ dotProduct (a i) u) =
      gaussianReal 0 1 := by
    rw [map_row_comp_stdGaussianMatrixMeasure i (measurable_dotProduct_left u),
      map_dotProduct_stdGaussianVecMeasure_of_unit hu]
  have he_eq : eOrliczPsiNorm 2 (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u)
      (stdGaussianMatrixMeasure N n) = eOrliczPsiNorm 2 (fun x : ℝ ↦ x) (gaussianReal 0 1) := by
    simp only [eOrliczPsiNorm_def]; congr 1; ext c; congr 1; ext _
    rw [← hmap, lintegral_map _ hm]; simp only [psiOrlicz_def]; fun_prop
  have hm2 : MemOrliczPsi 2 (fun a : Fin N → Fin n → ℝ ↦ dotProduct (a i) u)
      (stdGaussianMatrixMeasure N n) := by
    rw [memOrliczPsi_iff, he_eq]; exact memOrliczPsi_two_id_gaussianReal
  refine ⟨hm2, ?_, by simpa using (hm2.memLp two_pos hm.aestronglyMeasurable 2).integrable_sq⟩
  rw [psiOrliczNorm_def, he_eq, ← psiOrliczNorm_def]; exact psiOrliczNorm_two_id_gaussianReal_le

/-- **Standard Gaussian covariance specialization**: for `N ≥ 1`, `n : ℕ`, and `t ≥ 0`, under
`stdGaussianMatrixMeasure N n` with `K = √(8 / 3)`, setting
`δ = covSubgaussianConstC (√(8 / 3)) * √(n / N) + t / √N`, the sample covariance satisfies
`spectralNorm ((1 / N) • ∑ᵢ aᵢ aᵢᵀ - 1) ≤ max δ (δ²)` with probability at least
`1 - 2 * exp (-covSubgaussianConstc (√(8 / 3)) * t²)`. -/
theorem lemma10_stdGaussian_covariance {N n : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 ≤ t) :
    let K₀ : ℝ := √(8 / 3)
    let δ : ℝ := covSubgaussianConstC K₀ * √((n : ℝ) / (N : ℝ)) + t / √(N : ℝ)
    1 - 2 * rexp (-covSubgaussianConstc K₀ * t ^ 2) ≤ (stdGaussianMatrixMeasure N n).real
      {a | spectralNorm ((1 / (N : ℝ)) • ∑ i : Fin N, rankOneLift (a i) - 1) ≤ max δ (δ ^ 2)} :=
  lemma10_subgaussian_isotropic_covariance (Real.sqrt_pos.mpr (by norm_num)) hN
    (fun i ↦ measurable_pi_apply i) (iIndepFun_rows_stdGaussianMatrixMeasure N n)
    stdGaussianMatrix_row_dotProduct_sq_integral
    (fun i _ hu ↦ ⟨(stdGaussianMatrix_row_dotProduct_subG i hu).1,
      (stdGaussianMatrix_row_dotProduct_subG i hu).2.1⟩) ht

private lemma factorial_le_pow_mul_exp (m : ℕ) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ≤ (m : ℝ) ^ (m + 1) * rexp (1 - (m : ℝ)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp
    · have hstep1 : (m : ℝ) / ((m : ℝ) + 1) ≤ rexp (-(1 / ((m : ℝ) + 1))) := by
        have h := Real.add_one_le_exp (-(1 / ((m : ℝ) + 1)))
        rwa [show -(1 / ((m : ℝ) + 1)) + 1 = (m : ℝ) / ((m : ℝ) + 1) by
          field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring] at h
      have hpow : ((m : ℝ) / ((m : ℝ) + 1)) ^ (m + 1) ≤ rexp (-1) :=
        (pow_le_pow_left₀ (by positivity) hstep1 (m + 1)).trans_eq (by
          rw [← Real.exp_nat_mul]; congr 1
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity])
      have hm_pow : (m : ℝ) ^ (m + 1) ≤ ((m : ℝ) + 1) ^ (m + 1) * rexp (-1) := by
        rw [div_pow] at hpow
        exact ((div_le_iff₀ (by positivity : (0 : ℝ) < ((m : ℝ) + 1) ^ (m + 1))).mp hpow).trans_eq
          (mul_comm _ _)
      calc ((m + 1).factorial : ℝ)
          = ((m : ℝ) + 1) * (m.factorial : ℝ) := by rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ ((m : ℝ) + 1) * ((m : ℝ) ^ (m + 1) * rexp (1 - (m : ℝ))) :=
            mul_le_mul_of_nonneg_left (ih hm1) (by positivity)
        _ ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) ^ (m + 1) * rexp (-1) * rexp (1 - (m : ℝ))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hm_pow (Real.exp_nonneg _)) (by positivity)
        _ = ((m + 1 : ℕ) : ℝ) ^ (m + 2) * rexp (1 - ((m + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc (((m : ℝ) + 1) ^ (m + 1)), ← Real.exp_add]; push_cast; ring_nf
private lemma chiSquaredMeasure_even_real_Ioc_ge {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    (1 / (m : ℝ)) * ((a / 2) / (m : ℝ)) ^ m * rexp ((m : ℝ) - 1 - (a + 2) / 2) ≤
      (chiSquaredMeasure (2 * ((m : ℝ) + 1))).real (Ioc a (a + 2)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let ν : ℝ := 2 * ((m : ℝ) + 1); have hν_pos : 0 < ν := by dsimp [ν]; positivity
  let c_low : ℝ := (a ^ m * rexp (-(a + 2) / 2)) / ((2 : ℝ) ^ (m + 1) * (m.factorial : ℝ))
  have hc_low_nn : 0 ≤ c_low := by dsimp [c_low]; positivity
  have hpt : ∀ x ∈ Ioc a (a + 2), ENNReal.ofReal c_low ≤ chiSquaredPDF ν x := fun x ⟨hax, _⟩ ↦ by
    have hx_pos : 0 < x := ha.trans hax
    rw [chiSquaredPDF_of_nonneg hx_pos.le]; refine ENNReal.ofReal_le_ofReal ?_
    have hν1 : ν / 2 = (m : ℝ) + 1 := by dsimp [ν]; ring
    rw [show ν / 2 - 1 = (m : ℝ) by rw [hν1]; ring, Real.rpow_natCast,
      show Real.Gamma (ν / 2) = (m.factorial : ℝ) by rw [hν1, Real.Gamma_nat_eq_factorial m],
      show ν / 2 = ((m + 1 : ℕ) : ℝ) by rw [hν1]; push_cast; ring, Real.rpow_natCast]
    exact div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ ha.le hax.le m) (Real.exp_le_exp.mpr (by linarith))
        (Real.exp_nonneg _) (pow_nonneg hx_pos.le m)) (by positivity)
  have hmeas_ge : ENNReal.ofReal (2 * c_low) ≤ (chiSquaredMeasure ν) (Ioc a (a + 2)) := by
    rw [chiSquaredMeasure_eq_withDensity hν_pos, withDensity_apply _ measurableSet_Ioc]
    calc ENNReal.ofReal (2 * c_low) = ENNReal.ofReal c_low * ENNReal.ofReal ((a + 2) - a) := by
          rw [← ENNReal.ofReal_mul hc_low_nn]; congr 1; ring
      _ = ∫⁻ _ in Ioc a (a + 2), ENNReal.ofReal c_low := by rw [setLIntegral_const, Real.volume_Ioc]
      _ ≤ ∫⁻ x in Ioc a (a + 2), chiSquaredPDF ν x := setLIntegral_mono' measurableSet_Ioc hpt
  have _ : IsProbabilityMeasure (chiSquaredMeasure ν) :=
    isProbabilityMeasure_chiSquaredMeasure hν_pos.le
  refine le_trans ?_ ((ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_ge))
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [show 2 * c_low = ((a / 2) ^ m / (m.factorial : ℝ)) * rexp (-(a + 2) / 2) by
    dsimp [c_low]; rw [pow_succ', div_pow]; field_simp [hfac_pos.ne']]
  have hinv_fac : ((m : ℝ) ^ (m + 1) * rexp (1 - (m : ℝ)))⁻¹ ≤ (m.factorial : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) hfac_pos).mpr (factorial_le_pow_mul_exp m hm)
  calc (1 / (m : ℝ)) * ((a / 2) / (m : ℝ)) ^ m * rexp ((m : ℝ) - 1 - (a + 2) / 2)
      = (a / 2) ^ m * (((m : ℝ) ^ (m + 1) * rexp (1 - (m : ℝ)))⁻¹) * rexp (-(a + 2) / 2) := by
        rw [div_pow, pow_succ, mul_inv, show rexp ((m : ℝ) - 1 - (a + 2) / 2) =
          (rexp (1 - (m : ℝ)))⁻¹ * rexp (-(a + 2) / 2) by
            rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring]; field_simp [hm_pos.ne']
    _ ≤ (a / 2) ^ m * (m.factorial : ℝ)⁻¹ * rexp (-(a + 2) / 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hinv_fac (by positivity)) (Real.exp_nonneg _)
    _ = ((a / 2) ^ m / (m.factorial : ℝ)) * rexp (-(a + 2) / 2) := by ring
private lemma measureReal_le_one_sub_chiSquared_Ioc {N : ℕ} {a : ℝ} {G : Set (Fin N → Fin 1 → ℝ)}
    (hdisj : ∀ A ∈ G, ∑ i : Fin N, (A i 0) ^ 2 ∈ Ioc a (a + 2) → False) :
    (stdGaussianMatrixMeasure N 1).real G ≤
      1 - (chiSquaredMeasure (N : ℝ)).real (Ioc a (a + 2)) := by
  let S_fn : (Fin N → Fin 1 → ℝ) → ℝ := fun A ↦ ∑ i : Fin N, (A i 0) ^ 2
  have hS_meas : Measurable S_fn := Finset.measurable_sum Finset.univ fun i _ ↦
    (((measurable_pi_apply 0).comp (measurable_pi_apply i)).pow_const 2)
  have hindep : iIndepFun (fun (i : Fin N) (A : Fin N → Fin 1 → ℝ) ↦ A i 0)
      (stdGaussianMatrixMeasure N 1) := (iIndepFun_rows_stdGaussianMatrixMeasure N 1).comp
    (fun _ (v : Fin 1 → ℝ) ↦ v 0) (fun _ ↦ measurable_pi_apply 0)
  have hlaw : ∀ i : Fin N, HasLaw (fun A : Fin N → Fin 1 → ℝ ↦ A i 0) (gaussianReal 0 1)
      (stdGaussianMatrixMeasure N 1) := fun i ↦
    ⟨((measurable_pi_apply 0).comp (measurable_pi_apply i)).aemeasurable, by
      rw [map_row_comp_stdGaussianMatrixMeasure i (measurable_pi_apply 0),
        map_eval_stdGaussianVecMeasure]⟩
  have hmap : (stdGaussianMatrixMeasure N 1).map S_fn = chiSquaredMeasure (N : ℝ) := by
    simpa [S_fn, Fintype.card_fin] using
      (TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hindep hlaw).map_eq
  refine (measureReal_mono (s₂ := (S_fn ⁻¹' Ioc a (a + 2))ᶜ) fun A hA hBad ↦
    hdisj A hA hBad).trans_eq ?_
  rw [measureReal_compl (hS_meas measurableSet_Ioc), probReal_univ,
    ← map_measureReal_apply hS_meas measurableSet_Ioc, hmap]
private lemma exp_nat_lt_pow (m : ℕ) (hm : 1 ≤ m) : rexp (m : ℝ) < (68 / 25 : ℝ) ^ m := by
  have he1 : rexp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  rw [show (m : ℝ) = (m : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact pow_lt_pow_left₀ he1 (Real.exp_nonneg 1) (by omega)

/-- **Counterexample to the literal uncalibrated Gaussian specialization** ($C = 1$,
$e^{-t^2 / 2}$): at `N = 100`, `n = 1`, and `t = 6`, where `δ_lit = √(1 / 100) + 6 / √100 = 7 / 10`,
the event `spectralNorm ((1 / 100) • ∑ᵢ aᵢ aᵢᵀ - 1) ≤ max δ_lit (δ_lit²)` has probability strictly
less than `1 - 2 * exp (-t² / 2)`. -/
theorem lemma10_literal_gaussian_counterexample :
    let δ_lit : ℝ := √((1 : ℝ) / 100) + (6 : ℝ) / √100
    (stdGaussianMatrixMeasure 100 1).real
      {A | spectralNorm ((1 / 100 : ℝ) • ∑ i : Fin 100, rankOneLift (A i) - 1) ≤
        max δ_lit (δ_lit ^ 2)} < 1 - 2 * rexp (-(6 : ℝ) ^ 2 / 2) := by
  intro δ_lit; have hδ_eq : max δ_lit (δ_lit ^ 2) = 7 / 10 := by
    have h100 : √(100 : ℝ) = 10 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [show δ_lit = 7 / 10 by
      dsimp [δ_lit]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one, h100]; norm_num]; norm_num
  have hle := measureReal_le_one_sub_chiSquared_Ioc (N := 100) (a := 170)
    (G := {A | spectralNorm ((1 / 100 : ℝ) • ∑ i : Fin 100, rankOneLift (A i) - 1) ≤
      max δ_lit (δ_lit ^ 2)}) fun A hA ⟨h170, _⟩ ↦ by
      rw [mem_ofPred_eq, hδ_eq] at hA
      let B := ((1 / 100 : ℝ) • ∑ i : Fin 100, rankOneLift (A i) - 1 : Matrix (Fin 1) (Fin 1) ℝ)
      have hquad := abs_dotProduct_mulVec_le_spectralNorm B (fun _ ↦ 1)
      have hBu : dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) (B.mulVec (fun _ ↦ 1)) =
          (1 / 100 : ℝ) * (∑ i : Fin 100, (A i 0) ^ 2) - 1 := by
        simp [B, dotProduct, Matrix.mulVec, Matrix.sum_apply, sq]
      rw [show dotProduct (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ 1) = 1 by simp [dotProduct], mul_one,
        hBu] at hquad
      linarith [le_abs_self ((1 / 100 : ℝ) * (∑ i : Fin 100, (A i 0) ^ 2) - 1)]
  have hchi_gt : 2 * rexp (-18) < (chiSquaredMeasure (100 : ℕ)).real (Ioc 170 (170 + 2)) := by
    have hge := chiSquaredMeasure_even_real_Ioc_ge (m := 49) (by omega) (a := 170) (by norm_num)
    rw [show ((49 : ℕ) : ℝ) = 49 by norm_num, show (170 : ℝ) / 2 / 49 = 85 / 49 by norm_num,
      show (49 : ℝ) - 1 - (170 + 2) / 2 = -38 by norm_num,
      show (2 : ℝ) * (49 + 1) = (100 : ℕ) by norm_num] at hge
    have hexp20 : 2 * rexp 20 < (1 / 49 : ℝ) * (85 / 49 : ℝ) ^ 49 :=
      calc 2 * rexp 20 < 2 * (68 / 25 : ℝ) ^ 20 := mul_lt_mul_of_pos_left
            (by simpa only [Nat.cast_ofNat] using exp_nat_lt_pow 20 (by omega)) zero_lt_two
        _ < (1 / 49 : ℝ) * (85 / 49 : ℝ) ^ 49 := by norm_num
    have hmul := mul_lt_mul_of_pos_right hexp20 (Real.exp_pos (-38))
    rw [mul_assoc, ← Real.exp_add, show (20 : ℝ) + -38 = -18 by norm_num] at hmul
    exact hmul.trans_le hge
  exact hle.trans_lt (by
    rw [show -(6 : ℝ) ^ 2 / 2 = -18 by norm_num]; exact sub_lt_sub_left hchi_gt 1)

/-! ### 5. Upper Nuclear-Norm RIP (App. A.1 Lemma 12) & Fixed-PSD Eq. (42) + Counterexample -/

/-- **Deterministic covariance-to-nuclear-RIP bridge**: if `m ≥ 1` and
`spectralNorm ((1 / m) • ∑ᵢ aᵢ aᵢᵀ - 1) ≤ δ`, then `HasUpperNuclearRIP a (1 + δ)` holds. -/
theorem hasUpperNuclearRIP_of_spectralNorm_sub_one_le {m n : ℕ} (hm : 1 ≤ m)
    {a : Fin m → Fin n → ℝ} {δ : ℝ}
    (hspec : spectralNorm ((1 / (m : ℝ)) • ∑ i : Fin m, rankOneLift (a i) - 1) ≤ δ) :
    HasUpperNuclearRIP a (1 + δ) := by
  let B : Matrix (Fin n) (Fin n) ℝ := (1 / (m : ℝ)) • ∑ i : Fin m, rankOneLift (a i)
  have hunit_le : ∀ u : Fin n → ℝ, dotProduct u u = 1 →
      (1 / (m : ℝ)) * ∑ i : Fin m, (dotProduct (a i) u) ^ 2 ≤ 1 + δ := fun u hu ↦ by
    have hdiff := abs_dotProduct_mulVec_sub_le_spectralNorm B 1 u
    have hBu :
        dotProduct u (B.mulVec u) = (1 / (m : ℝ)) * ∑ i : Fin m, (dotProduct (a i) u) ^ 2 := by
      dsimp [B]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, sum_mulVec, dotProduct_sum]; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ dotProduct_rankOneLift_mulVec (a i) u
    rw [hu, mul_one, one_mulVec, hu, hBu] at hdiff
    linarith [(le_abs_self _).trans (hdiff.trans hspec)]
  rw [hasUpperNuclearRIP_iff]; intro X hX
  have hHerm : X.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hX
  have hpt : ∀ i : Fin m, |measureOp a X i| ≤
      ∑ k : Fin n, |hHerm.eigenvalues k| * (dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 :=
    fun i ↦ by
      rw [measureOp_eq_matInner, isHermitian_matInner_eq_sum_eigenvalues hHerm (rankOneLift (a i))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [dotProduct_rankOneLift_mulVec, abs_mul, abs_of_nonneg (sq_nonneg (dotProduct (a i) _))]
  calc (1 / (m : ℝ)) * measureL1 a X ≤ (1 / (m : ℝ)) * ∑ i : Fin m, ∑ k : Fin n,
          |hHerm.eigenvalues k| * (dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 := by
        rw [measureL1_def]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpt i)
          (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm; positivity)
    _ = ∑ k : Fin n, |hHerm.eigenvalues k| *
          ((1 / (m : ℝ)) * ∑ i : Fin m, (dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.mul_sum]; ring
    _ ≤ ∑ k : Fin n, |hHerm.eigenvalues k| * (1 + δ) := Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left (hunit_le _ (dotProduct_eigenvectorBasis_self hHerm k))
          (abs_nonneg _)
    _ = (1 + δ) * X.traceNorm := by
        rw [← Finset.sum_mul, mul_comm, hHerm.traceNorm_eq_sum_abs_eigenvalues]

/-- Explicit sample-complexity constant `C_rip` for `HasUpperNuclearRIP` under Gaussian sensing. -/
def upperNuclearRIPConstC : ℝ := (2 * covSubgaussianConstC (√(8 / 3))) ^ 2
theorem upperNuclearRIPConstC_def :
    upperNuclearRIPConstC = (2 * covSubgaussianConstC (√(8 / 3))) ^ 2 := by rfl
@[simp] theorem upperNuclearRIPConstC_pos : 0 < upperNuclearRIPConstC := by
  have := covSubgaussianConstC_pos (√(8 / 3)); rw [upperNuclearRIPConstC_def]; positivity

/-- Explicit tail-exponent constant `c_rip` for `HasUpperNuclearRIP` under Gaussian sensing. -/
def upperNuclearRIPConstc : ℝ := covSubgaussianConstc (√(8 / 3)) / 4
theorem upperNuclearRIPConstc_def :
    upperNuclearRIPConstc = covSubgaussianConstc (√(8 / 3)) / 4 := by rfl
@[simp] theorem upperNuclearRIPConstc_pos : 0 < upperNuclearRIPConstc := by
  have := covSubgaussianConstc_pos (√(8 / 3)); rw [upperNuclearRIPConstc_def]; positivity

/-- **Repaired upper nuclear-norm RIP concentration**: for any `m ≥ 1`, `n : ℕ`, and
`δ ∈ (0, 1]` satisfying `upperNuclearRIPConstC * n / δ² ≤ m`, under `stdGaussianMatrixMeasure m n`,
`HasUpperNuclearRIP a (1 + δ)` holds with probability at least
`1 - 2 * exp (-upperNuclearRIPConstc * m * δ²)`. -/
theorem lemma11_upperNuclearRIP {m n : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1)
    (hm_ge : upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ)) :
    1 - 2 * rexp (-upperNuclearRIPConstc * (m : ℝ) * δ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real {a | HasUpperNuclearRIP a (1 + δ)} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hδ_pos : 0 < δ := hδ.1
  let K₀ : ℝ := √(8 / 3); let C₀ : ℝ := covSubgaussianConstC K₀
  have hC₀_pos : 0 < C₀ := covSubgaussianConstC_pos K₀; let t : ℝ := √(m : ℝ) * (δ / 2)
  have hcov := lemma10_stdGaussian_covariance (N := m) (n := n) hm (by positivity : 0 ≤ t)
  dsimp only at hcov; let δ_cov : ℝ := C₀ * √((n : ℝ) / (m : ℝ)) + t / √(m : ℝ)
  have hratio : (n : ℝ) / (m : ℝ) ≤ (δ / (2 * C₀)) ^ 2 := by
    rw [upperNuclearRIPConstC_def] at hm_ge
    have h1 := (div_le_iff₀ (sq_pos_of_pos hδ_pos)).mp hm_ge
    rw [div_pow, div_le_div_iff₀ hm_pos (by positivity)]; linarith
  have hpart1 : C₀ * √((n : ℝ) / (m : ℝ)) ≤ δ / 2 := (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_sqrt hratio).trans_eq (Real.sqrt_sq (by positivity))) hC₀_pos.le).trans_eq
    (by field_simp [hC₀_pos.ne'])
  have hpart2 : t / √(m : ℝ) = δ / 2 := by
    dsimp [t]; rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hm_pos).ne']
  have hδ_cov_le : δ_cov ≤ δ := by dsimp [δ_cov]; linarith
  have hmax_le : max δ_cov (δ_cov ^ 2) ≤ δ := by
    have hle1 : δ_cov ≤ 1 := hδ_cov_le.trans hδ.2
    have hnn : 0 ≤ δ_cov := by dsimp [δ_cov]; positivity
    exact max_le hδ_cov_le ((by nlinarith : δ_cov ^ 2 ≤ δ_cov).trans hδ_cov_le)
  change 1 - 2 * rexp (-covSubgaussianConstc K₀ * t ^ 2) ≤ (stdGaussianMatrixMeasure m n).real
    {a | spectralNorm ((1 / (m : ℝ)) • ∑ i, rankOneLift (a i) - 1) ≤ max δ_cov (δ_cov ^ 2)} at hcov
  rw [show -covSubgaussianConstc K₀ * t ^ 2 = -upperNuclearRIPConstc * (m : ℝ) * δ ^ 2 by
    dsimp [t, K₀]; rw [mul_pow, Real.sq_sqrt hm_pos.le, upperNuclearRIPConstc_def]; ring] at hcov
  exact hcov.trans (measureReal_mono fun a ha ↦
    hasUpperNuclearRIP_of_spectralNorm_sub_one_le hm ((mem_ofPred_eq.mp ha).trans hmax_le))

/-- Specialization of `lemma11_upperNuclearRIP` to `δ ∈ (0, 1 / 2)`. -/
theorem lemma11_upperNuclearRIP_of_mem_Ioo {m n : ℕ} (hm : 1 ≤ m) {δ : ℝ}
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) (hm_ge : upperNuclearRIPConstC * (n : ℝ) / δ ^ 2 ≤ (m : ℝ)) :
    1 - 2 * rexp (-upperNuclearRIPConstc * (m : ℝ) * δ ^ 2) ≤
      (stdGaussianMatrixMeasure m n).real {a | HasUpperNuclearRIP a (1 + δ)} :=
  lemma11_upperNuclearRIP hm ⟨hδ.1, by linarith [hδ.2]⟩ hm_ge

/-- Dimension-free universal exponent `3 / 3136` for fixed positive-semidefinite concentration. -/
def fixedPSDConcConst : ℝ := 3 / 3136
theorem fixedPSDConcConst_def : fixedPSDConcConst = 3 / 3136 := by rfl
@[simp] theorem fixedPSDConcConst_pos : 0 < fixedPSDConcConst := by
  rw [fixedPSDConcConst_def]; norm_num

private lemma eLuxemburgNorm_finsetSum_le {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (s : Finset ι) (f : ι → Ω → ℝ)
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    eLuxemburgNorm Φ (fun ω ↦ ∑ i ∈ s, f i ω) μ ≤ ∑ i ∈ s, eLuxemburgNorm Φ (f i) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [show (fun _ : Ω ↦ (0 : ℝ)) = (0 : Ω → ℝ) from rfl,
      eLuxemburgNorm_zero_of_map_zero hΦ.map_zero]
  | insert i s his ih =>
    rw [show (fun ω ↦ ∑ j ∈ insert i s, f j ω) = f i + fun ω ↦ ∑ j ∈ s, f j ω by
      ext ω; simp [Finset.sum_insert his], Finset.sum_insert his]
    exact (eLuxemburgNorm_add_le hΦ (hf i (Finset.mem_insert_self i s))
      (Finset.aestronglyMeasurable_fun_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).trans
      (add_le_add le_rfl (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

/-- **Dimension-free fixed positive-semidefinite $\ell_1$ measurement concentration**: for any fixed
positive-semidefinite matrix `X : Matrix (Fin n) (Fin n) ℝ`, `m ≥ 1`, and `δ ∈ (0, 1]`, with NO
sample-size requirement relative to `n`,
`(1 / m) * measureL1 a X ≤ (1 + δ) * X.traceNorm` holds under `stdGaussianMatrixMeasure m n`
with probability at least `1 - 2 * exp (-fixedPSDConcConst * m * δ²)`. -/
theorem measureL1_posSemidef_le_of_fixed {m n : ℕ} (hm : 1 ≤ m)
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.PosSemidef) {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    1 - 2 * rexp (-fixedPSDConcConst * (m : ℝ) * δ ^ 2) ≤ (stdGaussianMatrixMeasure m n).real
      {a | (1 / (m : ℝ)) * measureL1 a X ≤ (1 + δ) * X.traceNorm} := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hHerm := hX.isHermitian
  rcases eq_or_lt_of_le (Matrix.traceNorm_nonneg X) with htr0 | htr_pos
  · obtain rfl := Matrix.traceNorm_eq_zero_iff.mp htr0.symm
    rw [show {a : Fin m → Fin n → ℝ |
        (1 / (m : ℝ)) * measureL1 a 0 ≤ (1 + δ) * traceNorm (0 : Matrix (Fin n) (Fin n) ℝ)} =
        univ by ext a; simp [measureL1_def, measureOp_apply], probReal_univ]
    linarith [Real.exp_pos (-fixedPSDConcConst * (m : ℝ) * δ ^ 2)]
  · let μ := stdGaussianMatrixMeasure m n
    let qForm : (Fin n → ℝ) → ℝ := fun v ↦ dotProduct v (X.mulVec v) - X.traceNorm
    have hq_meas : Measurable qForm := by
      simp only [qForm, dotProduct, Matrix.mulVec]
      exact (Finset.measurable_fun_sum Finset.univ fun j _ ↦ (measurable_pi_apply j).mul
        (Finset.measurable_fun_sum Finset.univ fun l _ ↦
          measurable_const.mul (measurable_pi_apply l))).sub measurable_const
    let Z : Fin m → (Fin m → Fin n → ℝ) → ℝ := fun i a ↦ measureOp a X i - X.traceNorm
    have hZ_eq : ∀ i, Z i = qForm ∘ fun a : Fin m → Fin n → ℝ ↦ a i := fun i ↦ by
      ext a; simp [Z, qForm]
    have hZ_meas : ∀ i : Fin m, Measurable (Z i) := fun i ↦ by
      rw [hZ_eq i]; exact hq_meas.comp (measurable_pi_apply i)
    have hZ_indep : iIndepFun Z μ := by
      simpa only [← hZ_eq] using
        (iIndepFun_rows_stdGaussianMatrixMeasure m n).comp (fun _ ↦ qForm) (fun _ ↦ hq_meas)
    have htr_eq : ∑ k : Fin n, hHerm.eigenvalues k = X.traceNorm := by
      rw [hHerm.traceNorm_eq_sum_abs_eigenvalues]
      exact Finset.sum_congr rfl fun k _ ↦ (abs_of_nonneg (hX.eigenvalues_nonneg k)).symm
    have hZ_spec : ∀ (i : Fin m) (a : Fin m → Fin n → ℝ), Z i a = ∑ k : Fin n, hHerm.eigenvalues k *
        ((dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 - 1) := fun i a ↦ by
      dsimp [Z]; rw [measureOp_eq_matInner, isHermitian_matInner_eq_sum_eigenvalues hHerm, ← htr_eq,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [dotProduct_rankOneLift_mulVec]; ring
    have hZ_mean : ∀ i : Fin m, ∫ a, Z i a ∂μ = 0 := fun i ↦ by
      have hint : ∀ k : Fin n, Integrable (fun a : Fin m → Fin n → ℝ ↦
          hHerm.eigenvalues k * ((dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 - 1)) μ :=
        fun k ↦ (((stdGaussianMatrix_row_dotProduct_subG i
          (dotProduct_eigenvectorBasis_self hHerm k)).2.2).sub (integrable_const 1)).const_mul _
      simp_rw [hZ_spec i]; rw [integral_finsetSum Finset.univ fun k _ ↦ hint k]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, integral_sub (stdGaussianMatrix_row_dotProduct_subG i
        (dotProduct_eigenvectorBasis_self hHerm k)).2.2 (integrable_const 1),
        stdGaussianMatrix_row_dotProduct_sq_integral, dotProduct_eigenvectorBasis_self hHerm k,
        integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    let K : ℝ := (14 / 3) * X.traceNorm; have hK_pos : 0 < K := by positivity
    have hZ_lux : ∀ i : Fin m, eLuxemburgNorm (expPowerYoung 1) (Z i) μ ≤
        ENNReal.ofReal K := fun i ↦ by
      rw [show Z i = fun a ↦ ∑ k : Fin n, hHerm.eigenvalues k *
        ((dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 - 1) from funext (hZ_spec i)]
      refine (eLuxemburgNorm_finsetSum_le (isYoungFunction_expPowerYoung le_rfl) Finset.univ _
        fun k _ ↦ (((((measurable_dotProduct_left _).comp (measurable_pi_apply i)).pow_const 2).sub
          measurable_const).const_mul _).aestronglyMeasurable).trans ?_
      have hterm : ∀ k : Fin n, eLuxemburgNorm (expPowerYoung 1)
          (fun a : Fin m → Fin n → ℝ ↦ hHerm.eigenvalues k *
            ((dotProduct (a i) ⇑(hHerm.eigenvectorBasis k)) ^ 2 - 1)) μ ≤
          ENNReal.ofReal (hHerm.eigenvalues k * (14 / 3)) := fun k ↦ by
        obtain ⟨hm2, hle2, _⟩ := stdGaussianMatrix_row_dotProduct_subG (N := m) i
          (dotProduct_eigenvectorBasis_self hHerm k)
        have hsq1 := eLuxemburgNorm_sq_sub_one_le
          ((measurable_dotProduct_left _).comp (measurable_pi_apply i)).aestronglyMeasurable
          (Real.sqrt_pos.mpr (by norm_num)) hm2 hle2
        rw [Real.sq_sqrt (by norm_num), show (8 / 3 : ℝ) + 2 = 14 / 3 by norm_num] at hsq1
        rw [eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm,
          eOrliczPsiNorm_const_mul zero_lt_one, abs_of_nonneg (hX.eigenvalues_nonneg k),
          ← eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm,
          ENNReal.ofReal_mul (hX.eigenvalues_nonneg k)]
        exact mul_le_mul_of_nonneg_left hsq1 zero_le
      refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (hX.eigenvalues_nonneg k)
        (by norm_num), ← Finset.sum_mul, htr_eq, mul_comm]
    have hmem : ∀ i : Fin m, MemOrliczPsi 1 (Z i) μ := fun i ↦ by
      rw [memOrliczPsi_iff, ← eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hZ_lux i)
    have hle_psi : ∀ i : Fin m, psiOrliczNorm 1 (Z i) μ ≤ K := fun i ↦ by
      rw [psiOrliczNorm_def, ← eLuxemburgNorm_expPowerYoung_one_eq_eOrliczPsiNorm]
      exact ENNReal.toReal_le_of_le_ofReal hK_pos.le (hZ_lux i)
    let t : ℝ := δ * X.traceNorm; have ht_nn : 0 ≤ t := mul_nonneg hδ.1.le htr_pos.le
    let Bad : Set (Fin m → Fin n → ℝ) := {a | t < |(1 / (m : ℝ)) * ∑ i : Fin m, Z i a|}
    have hBad_meas : MeasurableSet Bad := measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_const.mul
        (Finset.measurable_fun_sum Finset.univ fun i _ ↦ hZ_meas i)))
    have hBad_le : μ.real Bad ≤ 2 * rexp (-fixedPSDConcConst * (m : ℝ) * δ ^ 2) := by
      refine ((measureReal_mono (s₁ := Bad) fun _ h ↦ le_of_lt (mem_ofPred_eq.mp h)).trans
        (lemma9_bernstein_subexponential_centered hm (fun i ↦ (hZ_meas i).aestronglyMeasurable)
          hZ_indep hZ_mean hK_pos hmem hle_psi ht_nn)).trans_eq ?_
      congr 2; have hratio : t / K = (3 / 14) * δ := by dsimp [t, K]; field_simp [htr_pos.ne']
      rw [← div_pow, hratio, min_eq_left (by nlinarith [hδ.1, hδ.2]), bernsteinSubexpConst_def,
        fixedPSDConcConst_def]; ring
    refine measureReal_compl_ge_of_subset hBad_meas hBad_le fun a ha ↦ ?_
    simp only [mem_ofPred_eq]; have hle_t : |(1 / (m : ℝ)) * ∑ i : Fin m, Z i a| ≤ t :=
      not_lt.mp (show ¬ t < |(1 / (m : ℝ)) * ∑ i : Fin m, Z i a| from ha)
    have hL1_eq : measureL1 a X = ∑ i : Fin m, measureOp a X i := by
      rw [measureL1_def]; refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg ?_
      rw [measureOp_eq_matInner, isHermitian_matInner_eq_sum_eigenvalues hHerm (rankOneLift (a i))]
      exact Finset.sum_nonneg fun k _ ↦ by
        rw [dotProduct_rankOneLift_mulVec]; exact mul_nonneg (hX.eigenvalues_nonneg k) (sq_nonneg _)
    have hsum_eq :
        (1 / (m : ℝ)) * ∑ i : Fin m, Z i a = (1 / (m : ℝ)) * measureL1 a X - X.traceNorm := by
      simp_rw [Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← hL1_eq]; field_simp [hm_pos.ne']
    rw [hsum_eq] at hle_t; linarith [(le_abs_self _).trans hle_t, show t = δ * X.traceNorm from rfl]

/-- **Counterexample to the literal linear-in-`δ` rate in Lemma 12**
(`Adversarial_PhaseLift.tex:1269`): at `n = 1`,
`δ = 1 / 4 ∈ (0, 1 / 2)`, and `m = 640 ≥ 20 * δ⁻² * n = 320`, `HasUpperNuclearRIP a (1 + δ)` under
`stdGaussianMatrixMeasure 640 1` has probability strictly less than `1 - 2 * exp (-m * δ / 8)`. -/
theorem lemma11_literal_rate_counterexample :
    let δ : ℝ := 1 / 4
    δ ∈ Ioo (0 : ℝ) (1 / 2) ∧ 20 * δ⁻¹ ^ 2 * (1 : ℝ) ≤ (640 : ℝ) ∧
      (stdGaussianMatrixMeasure 640 1).real {a | HasUpperNuclearRIP a (1 + δ)} <
        1 - 2 * rexp (-(640 : ℝ) * δ / 8) := by
  intro δ; refine ⟨by dsimp [δ]; constructor <;> norm_num, by dsimp [δ]; norm_num, ?_⟩
  have hle := measureReal_le_one_sub_chiSquared_Ioc (N := 640) (a := 800)
    (G := {a | HasUpperNuclearRIP a (1 + δ)}) fun a ha ⟨h800, _⟩ ↦ by
      have h1 := (hasUpperNuclearRIP_iff.mp ha) (1 : Matrix (Fin 1) (Fin 1) ℝ) isSymm_one
      have hL1 : measureL1 a (1 : Matrix (Fin 1) (Fin 1) ℝ) = ∑ i : Fin 640, (a i 0) ^ 2 := by
        rw [measureL1_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [measureOp_apply, one_mulVec]; simp [dotProduct, ← sq]
      have htr1 : traceNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
        have hid : (1 : Matrix (Fin 1) (Fin 1) ℝ) = rankOneLift (fun _ : Fin 1 ↦ 1) := by
          ext i j; rw [Subsingleton.elim i j, one_apply_eq]; simp
        rw [hid, traceNorm_rankOneLift]; simp
      rw [hL1, htr1, mul_one] at h1; dsimp [δ] at h1; linarith
  have hchi_gt : 2 * rexp (-20) < (chiSquaredMeasure (640 : ℕ)).real (Ioc 800 (800 + 2)) := by
    have hge := chiSquaredMeasure_even_real_Ioc_ge (m := 319) (by omega) (a := 800) (by norm_num)
    rw [show ((319 : ℕ) : ℝ) = 319 by norm_num, show (800 : ℝ) / 2 / 319 = 400 / 319 by norm_num,
      show (319 : ℝ) - 1 - (800 + 2) / 2 = -83 by norm_num,
      show (2 : ℝ) * (319 + 1) = (640 : ℕ) by norm_num] at hge
    have hexp63 : 2 * rexp 63 < (1 / 319 : ℝ) * (400 / 319 : ℝ) ^ 319 := by
      have h315 : (309 / 100 : ℝ) ^ 63 ≤ ((400 / 319 : ℝ) ^ 5) ^ 63 :=
        pow_le_pow_left₀ (by norm_num) (by norm_num : (309 / 100 : ℝ) ≤ (400 / 319) ^ 5) 63
      have h319 : (309 / 100 : ℝ) ^ 63 ≤ (400 / 319 : ℝ) ^ 319 := by
        rw [show (319 : ℕ) = 5 * 63 + 4 by norm_num, pow_add, pow_mul]
        calc (309 / 100 : ℝ) ^ 63 = (309 / 100 : ℝ) ^ 63 * 1 := (mul_one _).symm
          _ ≤ ((400 / 319 : ℝ) ^ 5) ^ 63 * (400 / 319 : ℝ) ^ 4 :=
              mul_le_mul h315 (by norm_num) zero_le_one (by positivity)
      calc 2 * rexp 63 < 2 * (68 / 25 : ℝ) ^ 63 := mul_lt_mul_of_pos_left
            (by simpa only [Nat.cast_ofNat] using exp_nat_lt_pow 63 (by omega)) zero_lt_two
        _ < (1 / 319 : ℝ) * (309 / 100 : ℝ) ^ 63 := by norm_num
        _ ≤ (1 / 319 : ℝ) * (400 / 319 : ℝ) ^ 319 := mul_le_mul_of_nonneg_left h319 (by norm_num)
    have hmul := mul_lt_mul_of_pos_right hexp63 (Real.exp_pos (-83))
    rw [mul_assoc, ← Real.exp_add, show (63 : ℝ) + -83 = -20 by norm_num] at hmul
    exact hmul.trans_le hge
  exact hle.trans_lt (by
    rw [show -(640 : ℝ) * δ / 8 = -20 by dsimp [δ]; norm_num]; exact sub_lt_sub_left hchi_gt 1)

end Papers.arxiv_2311_13219
end
