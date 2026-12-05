module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhiting Ma, Juntao Huang, Wen-An Yong,
"Uniform accuracy of implicit-explicit backward differentiation formulas (IMEX-BDF) for linear
hyperbolic relaxation systems", arXiv:2310.05342v1, https://arxiv.org/abs/2310.05342v1,
DOI: https://doi.org/10.1090/mcom/4111 (Mathematics of Computation). Original paper copyright
(c) 2025 Zhiting Ma, Juntao Huang, Wen-An Yong, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2310_05342.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Algebra.Field.Periodic
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Periodic Sobolev Spaces and Fourier-Galerkin Spectral Projection

Smooth $2\pi$-periodic vector fields on `EuclideanSpace ℝ (Fin d)`, spatial $L^2$ and weighted
energy forms, periodic Sobolev $H^s$ norms, symmetric-matrix periodic integration by parts, 1D
periodic Sobolev embedding $H^1 \hookrightarrow L^\infty$, Fourier modes, trigonometric
polynomials $P_N$, the real Fourier-Galerkin projection $\mathcal{P}_N$, Bernstein's spectral
inverse inequality, and $H^s$ projection error bounds.

## Main declarations

* `Papers.arxiv_2310_05342.IsPeriodicSmooth`, `Papers.arxiv_2310_05342.periodicL2Inner`,
  `Papers.arxiv_2310_05342.periodicL2Norm`, `Papers.arxiv_2310_05342.periodicWeightedInner`,
  `Papers.arxiv_2310_05342.periodicWeightedNormSq`,
  `Papers.arxiv_2310_05342.periodicSobolevNorm`
* `Papers.arxiv_2310_05342.periodicL2Inner_toEuclideanLin_deriv_eq_zero`,
  `Papers.arxiv_2310_05342.norm_apply_le_periodicSobolevNorm_one`
* `Papers.arxiv_2310_05342.modeCoeff`, `Papers.arxiv_2310_05342.IsTrigPoly`,
  `Papers.arxiv_2310_05342.fourierProj`,
  `Papers.arxiv_2310_05342.periodicL2Norm_deriv_sq_le_of_isTrigPoly`,
  `Papers.arxiv_2310_05342.periodicL2Norm_sub_fourierProj_sq_le`,
  `Papers.arxiv_2310_05342.periodicL2Norm_sub_fourierProj_sq_le_sobolev`

## Source correspondence

* `arXiv:2310.05342v1`, Section `\label{sec:2-constant}` (`main.tex` lines 415–438, 467–473,
  638–642, 826–831, 985–995): $P_N$, symmetric-matrix periodic integration
  by parts, 1D Sobolev inequality, and Fourier projection approximation.

## Formalization Notes

None.
-/

public section
open Matrix WithLp MeasureTheory Set Complex intervalIntegral
open scoped ComplexConjugate

namespace Papers.arxiv_2310_05342

local notation:max "Vec[" d "]" => EuclideanSpace ℝ (Fin d)
local notation:max "Field[" d "]" => ℝ → EuclideanSpace ℝ (Fin d)

/-! ### Smooth $2\pi$-Periodic Vector Fields -/

private lemma continuous_sum_apply {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℝ → E} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => exact continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (by simp)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_apply {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, Continuous (g i)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∑ i ∈ s, g i x) =
      ∑ i ∈ s, ∫ x in (0 : ℝ)..(2 * Real.pi), g i x := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hc := continuous_sum_apply s fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add ((hg a (by simp)).intervalIntegrable (μ := volume) _ _)
      (hc.intervalIntegrable (μ := volume) _ _), ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Smooth ($C^\infty$) spatial vector fields `ℝ → EuclideanSpace ℝ (Fin d)` of period $2\pi$. -/
def IsPeriodicSmooth {d : ℕ} (u : Field[d]) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ Function.Periodic u (2 * Real.pi)

section PeriodicSmooth
variable {d : ℕ} {u v : Field[d]}
theorem isPeriodicSmooth_def (u : Field[d]) :
    IsPeriodicSmooth u = (ContDiff ℝ (⊤ : ℕ∞) u ∧ Function.Periodic u (2 * Real.pi)) := by rfl
@[simp, grind =] theorem isPeriodicSmooth_iff (u : Field[d]) :
    IsPeriodicSmooth u ↔ ContDiff ℝ (⊤ : ℕ∞) u ∧ Function.Periodic u (2 * Real.pi) := by rfl
theorem IsPeriodicSmooth.contDiff (hu : IsPeriodicSmooth u) : ContDiff ℝ (⊤ : ℕ∞) u := by exact hu.1
theorem IsPeriodicSmooth.periodic (hu : IsPeriodicSmooth u) :
    Function.Periodic u (2 * Real.pi) := by exact hu.2
theorem IsPeriodicSmooth.continuous (hu : IsPeriodicSmooth u) : Continuous u := by
  exact hu.1.continuous
theorem IsPeriodicSmooth.differentiable (hu : IsPeriodicSmooth u) : Differentiable ℝ u := by
  exact hu.1.differentiable (by simp)
theorem IsPeriodicSmooth.const (c : Vec[d]) : IsPeriodicSmooth (fun _ ↦ c) := by
  exact ⟨contDiff_const, fun _ ↦ rfl⟩
theorem isPeriodicSmooth_zero : IsPeriodicSmooth (0 : Field[d]) := by
  exact IsPeriodicSmooth.const 0
theorem IsPeriodicSmooth.add (hu : IsPeriodicSmooth u) (hv : IsPeriodicSmooth v) :
    IsPeriodicSmooth (u + v) := by exact ⟨hu.1.add hv.1, hu.2.add hv.2⟩
theorem IsPeriodicSmooth.neg (hu : IsPeriodicSmooth u) : IsPeriodicSmooth (-u) := by
  exact ⟨hu.1.neg, fun x ↦ by simp [hu.2 x]⟩
theorem IsPeriodicSmooth.sub (hu : IsPeriodicSmooth u) (hv : IsPeriodicSmooth v) :
    IsPeriodicSmooth (u - v) := by exact ⟨hu.1.sub hv.1, hu.2.sub hv.2⟩
theorem IsPeriodicSmooth.smul (c : ℝ) (hu : IsPeriodicSmooth u) : IsPeriodicSmooth (c • u) := by
  exact ⟨contDiff_const.smul hu.1, hu.2.smul c⟩
theorem IsPeriodicSmooth.sum {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hf : ∀ i ∈ s, IsPeriodicSmooth (f i)) : IsPeriodicSmooth (fun x ↦ ∑ i ∈ s, f i x) := by
  exact ⟨ContDiff.sum fun i hi ↦ (hf i hi).1, fun x ↦ Finset.sum_congr rfl fun i hi ↦ (hf i hi).2 x⟩
theorem IsPeriodicSmooth.deriv (hu : IsPeriodicSmooth u) : IsPeriodicSmooth (deriv u) := by
  exact ⟨by simpa using hu.1.deriv', hu.2.deriv⟩
theorem IsPeriodicSmooth.iteratedDeriv (hu : IsPeriodicSmooth u) (m : ℕ) :
    IsPeriodicSmooth (iteratedDeriv m u) := by
  induction m with | zero => simpa using hu | succ m ih => rw [iteratedDeriv_succ]; exact ih.deriv
theorem IsPeriodicSmooth.toEuclideanLin {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : IsPeriodicSmooth u) :
    IsPeriodicSmooth (fun x ↦ Matrix.toEuclideanLin M (u x)) := by
  exact ⟨(Matrix.toEuclideanLin M).toContinuousLinearMap.contDiff.comp hu.1,
    fun x ↦ by simp [hu.2 x]⟩
theorem IsPeriodicSmooth.equilPart {n r : ℕ} (hr : r ≤ n) {u : Field[n]}
    (hu : IsPeriodicSmooth u) : IsPeriodicSmooth (fun x ↦ equilPart hr (u x)) := by
  exact ⟨(Papers.arxiv_2310_05342.equilPart hr).contDiff.comp hu.1, fun x ↦ by simp [hu.2 x]⟩
theorem IsPeriodicSmooth.stiffPart {n r : ℕ} (hr : r ≤ n) {u : Field[n]}
    (hu : IsPeriodicSmooth u) : IsPeriodicSmooth (fun x ↦ stiffPart hr (u x)) := by
  exact ⟨(Papers.arxiv_2310_05342.stiffPart hr).contDiff.comp hu.1, fun x ↦ by simp [hu.2 x]⟩
theorem IsPeriodicSmooth.combineParts {n r : ℕ} (hr : r ≤ n) {v : Field[n - r]} {w : Field[r]}
    (hv : IsPeriodicSmooth v) (hw : IsPeriodicSmooth w) :
    IsPeriodicSmooth (fun x ↦ combineParts hr (v x) (w x)) := by
  refine ⟨(contDiff_piLp 2).mpr fun k ↦ ?_, fun x ↦ by simp [hv.2 x, hw.2 x]⟩
  rcases (finSplitEquiv hr).surjective k with ⟨i | j, rfl⟩
  · simpa only [combineParts_apply_inl] using (contDiff_piLp 2).mp hv.1 i
  · simpa only [combineParts_apply_inr] using (contDiff_piLp 2).mp hw.1 j
end PeriodicSmooth

/-! ### Spatial $L^2$ Inner Product, $L^2$ Norm, Weighted Energy & $H^s$ Norm -/

/-- Normalized spatial $L^2(0, 2\pi)$ inner product. -/
noncomputable def periodicL2Inner {d : ℕ} (u v : Field[d]) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), inner ℝ (u x) (v x)
/-- Normalized spatial $L^2(0, 2\pi)$ norm $\|u\| = \sqrt{\langle u, u \rangle}$. -/
noncomputable def periodicL2Norm {d : ℕ} (u : Field[d]) : ℝ := Real.sqrt (periodicL2Inner u u)
/-- Matrix-weighted spatial $L^2(0, 2\pi)$ bilinear form. -/
noncomputable def periodicWeightedInner {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (u v : Field[d]) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Matrix.weightedInner H (u x) (v x)
/-- Matrix-weighted spatial quadratic energy $\|u\|_H^2 = (u, u)_H$. -/
noncomputable def periodicWeightedNormSq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (u : Field[d]) : ℝ := periodicWeightedInner H u u
/-- Periodic Sobolev $H^s(0, 2\pi)$ norm. -/
noncomputable def periodicSobolevNorm {d : ℕ} (s : ℕ) (u : Field[d]) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (s + 1), periodicL2Norm (iteratedDeriv j u) ^ 2)

section SpatialNormsExplicit
variable {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ) (s : ℕ) (c : ℝ) (u v : Field[d])
theorem periodicL2Inner_def : periodicL2Inner u v =
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), inner ℝ (u x) (v x) := by rfl
theorem periodicL2Norm_def : periodicL2Norm u = Real.sqrt (periodicL2Inner u u) := by rfl
theorem periodicWeightedInner_def : periodicWeightedInner H u v =
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Matrix.weightedInner H (u x) (v x) := by rfl
theorem periodicWeightedNormSq_def :
    periodicWeightedNormSq H u = periodicWeightedInner H u u := by rfl
theorem periodicSobolevNorm_def : periodicSobolevNorm s u =
    Real.sqrt (∑ j ∈ Finset.range (s + 1), periodicL2Norm (iteratedDeriv j u) ^ 2) := by rfl
theorem periodicWeightedInner_eq_periodicL2Inner : periodicWeightedInner H u v =
    periodicL2Inner u (fun x ↦ Matrix.toEuclideanLin H (v x)) := by
  simp only [periodicWeightedInner_def, periodicL2Inner_def, Matrix.weightedInner_def]
theorem periodicL2Inner_comm : periodicL2Inner u v = periodicL2Inner v u := by
  simp only [periodicL2Inner_def, real_inner_comm]
@[simp] theorem periodicL2Inner_zero_left : periodicL2Inner 0 v = 0 := by simp [periodicL2Inner_def]
@[simp] theorem periodicL2Inner_zero_right : periodicL2Inner u 0 = 0 := by
  simp [periodicL2Inner_def]
@[simp] theorem periodicL2Inner_neg_left : periodicL2Inner (-u) v = -periodicL2Inner u v := by
  simp [periodicL2Inner_def, intervalIntegral.integral_neg]
@[simp] theorem periodicL2Inner_neg_right : periodicL2Inner u (-v) = -periodicL2Inner u v := by
  simp [periodicL2Inner_def, intervalIntegral.integral_neg]
theorem periodicL2Inner_smul_left : periodicL2Inner (c • u) v = c * periodicL2Inner u v := by
  simp only [periodicL2Inner_def, Pi.smul_apply, real_inner_smul_left,
    intervalIntegral.integral_const_mul]
  ring
theorem periodicL2Inner_smul_right : periodicL2Inner u (c • v) = c * periodicL2Inner u v := by
  rw [periodicL2Inner_comm, periodicL2Inner_smul_left, periodicL2Inner_comm]
theorem periodicL2Inner_self_nonneg : 0 ≤ periodicL2Inner u u := by
  exact mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (integral_nonneg Real.two_pi_pos.le fun _ _ ↦ real_inner_self_nonneg)
theorem periodicL2Norm_nonneg : 0 ≤ periodicL2Norm u := by exact Real.sqrt_nonneg _
theorem periodicL2Norm_sq : periodicL2Norm u ^ 2 = periodicL2Inner u u := by
  exact Real.sq_sqrt (periodicL2Inner_self_nonneg u)
@[simp] theorem periodicL2Norm_zero : periodicL2Norm (0 : Field[d]) = 0 := by
  simp [periodicL2Norm_def]
@[simp] theorem periodicL2Norm_neg : periodicL2Norm (-u) = periodicL2Norm u := by
  simp [periodicL2Norm_def]
theorem periodicL2Norm_smul : periodicL2Norm (c • u) = |c| * periodicL2Norm u := by
  rw [periodicL2Norm_def, periodicL2Inner_smul_left, periodicL2Inner_smul_right, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← periodicL2Norm_def]
theorem periodicSobolevNorm_nonneg : 0 ≤ periodicSobolevNorm s u := by exact Real.sqrt_nonneg _
theorem periodicSobolevNorm_sq : periodicSobolevNorm s u ^ 2 =
    ∑ j ∈ Finset.range (s + 1), periodicL2Norm (iteratedDeriv j u) ^ 2 := by
  exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp] theorem periodicSobolevNorm_zero_eq_periodicL2Norm :
    periodicSobolevNorm 0 u = periodicL2Norm u := by
  rw [periodicSobolevNorm_def, Finset.sum_range_one, iteratedDeriv_zero,
    Real.sqrt_sq (periodicL2Norm_nonneg u)]
theorem periodicSobolevNorm_deriv_le :
    periodicSobolevNorm s (deriv u) ≤ periodicSobolevNorm (s + 1) u := by
  rw [← sq_le_sq₀ (periodicSobolevNorm_nonneg s _) (periodicSobolevNorm_nonneg (s + 1) u),
    periodicSobolevNorm_sq, periodicSobolevNorm_sq,
    Finset.sum_range_succ' (fun k ↦ periodicL2Norm (iteratedDeriv k u) ^ 2) (s + 1)]
  have hs : (∑ j ∈ Finset.range (s + 1), periodicL2Norm (iteratedDeriv j (deriv u)) ^ 2) =
      ∑ j ∈ Finset.range (s + 1), periodicL2Norm (iteratedDeriv (j + 1) u) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [iteratedDeriv_succ']
  linarith [sq_nonneg (periodicL2Norm (iteratedDeriv 0 u))]
end SpatialNormsExplicit

section SpatialNorms
variable {d : ℕ} {u u₁ u₂ v v₁ v₂ : Field[d]}
theorem periodicL2Inner_add_left (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hv : Continuous v) :
    periodicL2Inner (u₁ + u₂) v = periodicL2Inner u₁ v + periodicL2Inner u₂ v := by
  simp only [periodicL2Inner_def, Pi.add_apply, inner_add_left]
  rw [integral_add ((hu₁.inner hv).intervalIntegrable _ _)
    ((hu₂.inner hv).intervalIntegrable _ _), mul_add]
theorem periodicL2Inner_add_right (hu : Continuous u) (hv₁ : Continuous v₁)
    (hv₂ : Continuous v₂) :
    periodicL2Inner u (v₁ + v₂) = periodicL2Inner u v₁ + periodicL2Inner u v₂ := by
  rw [periodicL2Inner_comm, periodicL2Inner_add_left hv₁ hv₂ hu,
    periodicL2Inner_comm v₁, periodicL2Inner_comm v₂]
theorem periodicL2Inner_sub_left (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) (hv : Continuous v) :
    periodicL2Inner (u₁ - u₂) v = periodicL2Inner u₁ v - periodicL2Inner u₂ v := by
  rw [sub_eq_add_neg, periodicL2Inner_add_left hu₁ hu₂.neg hv, periodicL2Inner_neg_left,
    sub_eq_add_neg]
theorem periodicL2Inner_sub_right (hu : Continuous u) (hv₁ : Continuous v₁)
    (hv₂ : Continuous v₂) :
    periodicL2Inner u (v₁ - v₂) = periodicL2Inner u v₁ - periodicL2Inner u v₂ := by
  rw [periodicL2Inner_comm, periodicL2Inner_sub_left hv₁ hv₂ hu,
    periodicL2Inner_comm v₁, periodicL2Inner_comm v₂]
theorem periodicL2Inner_sum_left {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hf : ∀ i ∈ s, Continuous (f i)) (hv : Continuous v) :
    periodicL2Inner (fun x ↦ ∑ i ∈ s, f i x) v = ∑ i ∈ s, periodicL2Inner (f i) v := by
  simp only [periodicL2Inner_def, sum_inner]
  rw [integral_sum_apply s fun i hi ↦ (hf i hi).inner hv, Finset.mul_sum]
theorem periodicL2Inner_sum_right {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hu : Continuous u) (hf : ∀ i ∈ s, Continuous (f i)) :
    periodicL2Inner u (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, periodicL2Inner u (f i) := by
  rw [periodicL2Inner_comm, periodicL2Inner_sum_left s hf hu]
  exact Finset.sum_congr rfl fun i _ ↦ periodicL2Inner_comm (f i) u
private lemma periodicL2Norm_add_smul_sq (hu : Continuous u) (hv : Continuous v) (t : ℝ) :
    periodicL2Norm (u + t • v) ^ 2 =
      periodicL2Inner u u + 2 * t * periodicL2Inner u v + t ^ 2 * periodicL2Inner v v := by
  have htv : Continuous (t • v) := hv.const_smul t
  rw [periodicL2Norm_sq, periodicL2Inner_add_left hu htv (hu.add htv),
    periodicL2Inner_add_right hu hu htv, periodicL2Inner_add_right htv hu htv,
    periodicL2Inner_smul_right, periodicL2Inner_smul_left, periodicL2Inner_smul_left,
    periodicL2Inner_smul_right, periodicL2Inner_comm v u]; ring

/-- Cauchy-Schwarz inequality for the spatial $L^2(0, 2\pi)$ inner product. -/
theorem abs_periodicL2Inner_le (hu : Continuous u) (hv : Continuous v) :
    |periodicL2Inner u v| ≤ periodicL2Norm u * periodicL2Norm v := by
  have hd : discrim (periodicL2Inner v v) (2 * periodicL2Inner u v) (periodicL2Inner u u) ≤ 0 :=
    discrim_le_zero fun t ↦ by
      have h0 := sq_nonneg (periodicL2Norm (u + t • v))
      rw [periodicL2Norm_add_smul_sq hu hv t] at h0
      linarith [show periodicL2Inner v v * (t * t) + 2 * periodicL2Inner u v * t +
        periodicL2Inner u u = periodicL2Inner u u + 2 * t * periodicL2Inner u v +
        t ^ 2 * periodicL2Inner v v by ring]
  rw [discrim] at hd
  have hsq : periodicL2Inner u v ^ 2 ≤ (periodicL2Norm u * periodicL2Norm v) ^ 2 := by
    rw [mul_pow, periodicL2Norm_sq, periodicL2Norm_sq]; nlinarith
  simpa [abs_of_nonneg (mul_nonneg (periodicL2Norm_nonneg u) (periodicL2Norm_nonneg v))] using
    sq_le_sq.mp hsq

/-- Triangle inequality for the spatial $L^2(0, 2\pi)$ norm. -/
theorem periodicL2Norm_add_le (hu : Continuous u) (hv : Continuous v) :
    periodicL2Norm (u + v) ≤ periodicL2Norm u + periodicL2Norm v := by
  rw [← sq_le_sq₀ (periodicL2Norm_nonneg _)
    (add_nonneg (periodicL2Norm_nonneg u) (periodicL2Norm_nonneg v)),
    show u + v = u + (1 : ℝ) • v by ext x i; simp, periodicL2Norm_add_smul_sq hu hv 1,
    ← periodicL2Norm_sq, ← periodicL2Norm_sq]
  linarith [(le_abs_self _).trans (abs_periodicL2Inner_le hu hv)]
theorem periodicL2Norm_sub_le (hu : Continuous u) (hv : Continuous v) :
    periodicL2Norm (u - v) ≤ periodicL2Norm u + periodicL2Norm v := by
  simpa [sub_eq_add_neg] using periodicL2Norm_add_le hu hv.neg
theorem periodicL2Norm_sum_le {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    periodicL2Norm (fun x ↦ ∑ i ∈ s, f i x) ≤ ∑ i ∈ s, periodicL2Norm (f i) := by
  classical induction s using Finset.induction_on with
  | empty => change periodicL2Norm 0 ≤ 0; simp
  | insert a s ha ih =>
    have hc := continuous_sum_apply s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [show (fun x ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x by
      ext x i; simp [Finset.sum_insert ha], Finset.sum_insert ha]
    exact (periodicL2Norm_add_le (hf a (by simp)) hc).trans
      (add_le_add_right (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) _)

private lemma avg_integral_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x ≤ g x) :
    (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), f x) ≤
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x :=
  mul_le_mul_of_nonneg_left (integral_mono_on Real.two_pi_pos.le
    (hf.intervalIntegrable (μ := volume) _ _) (hg.intervalIntegrable (μ := volume) _ _)
    fun x _ ↦ hfg x) (inv_nonneg.mpr Real.two_pi_pos.le)
private lemma const_mul_periodicL2Norm_sq (c : ℝ) (u : Field[d]) : c * periodicL2Norm u ^ 2 =
    (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), c * inner ℝ (u x) (u x) := by
  rw [periodicL2Norm_sq, periodicL2Inner_def, intervalIntegral.integral_const_mul]; ring

theorem periodicL2Norm_le_of_norm_le (hu : Continuous u) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x, ‖u x‖ ≤ B) : periodicL2Norm u ≤ B := by
  rw [← sq_le_sq₀ (periodicL2Norm_nonneg u) hB, periodicL2Norm_sq, periodicL2Inner_def]
  refine (avg_integral_mono (g := fun _ ↦ B ^ 2) (hu.inner hu) continuous_const
    fun x ↦ ?_).trans ?_
  · rw [real_inner_self_eq_norm_sq]; exact sq_le_sq₀ (norm_nonneg _) hB |>.mpr (h x)
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [Real.pi_ne_zero]; exact le_rfl

/-- Orthogonal conservative/stiff decomposition of the periodic $L^2$ norm squared. -/
theorem periodicL2Norm_sq_eq_equilPart_add_stiffPart {n r : ℕ} (hr : r ≤ n) {u : Field[n]}
    (hu : Continuous u) : periodicL2Norm u ^ 2 =
      periodicL2Norm (fun x ↦ equilPart hr (u x)) ^ 2 +
        periodicL2Norm (fun x ↦ stiffPart hr (u x)) ^ 2 := by
  simp only [periodicL2Norm_sq, periodicL2Inner_def, inner_eq_equilPart_add_stiffPart hr]
  have he := (equilPart hr).continuous.comp hu; have hs := (stiffPart hr).continuous.comp hu
  rw [integral_add ((he.inner he).intervalIntegrable _ _) ((hs.inner hs).intervalIntegrable _ _),
    mul_add]

/-- Operator norm bound for matrix multiplication in the spatial $L^2(0, 2\pi)$ norm. -/
theorem periodicL2Norm_toEuclideanLin_le {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : Continuous u) :
    periodicL2Norm (fun x ↦ Matrix.toEuclideanLin M (u x)) ≤
      ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ * periodicL2Norm u := by
  set L := (toEuclideanLin M).toContinuousLinearMap
  have h0 := mul_nonneg (norm_nonneg L) (periodicL2Norm_nonneg u)
  rw [← sq_le_sq₀ (periodicL2Norm_nonneg _) h0, mul_pow, const_mul_periodicL2Norm_sq,
    periodicL2Norm_sq, periodicL2Inner_def]
  refine avg_integral_mono ((L.continuous.comp hu).inner (L.continuous.comp hu))
    (continuous_const.mul (hu.inner hu)) fun x ↦ ?_
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow]
  exact sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (L.le_opNorm (u x))

theorem periodicWeightedInner_comm {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (u v : Field[d]) : periodicWeightedInner H u v = periodicWeightedInner H v u := by
  simp only [periodicWeightedInner_def]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simpa only [star_trivial] using
    Matrix.weightedInner_conj_symm (Matrix.isHermitian_iff_isSymm.mpr hH) (u x) (v x)
theorem periodicWeightedNormSq_nonneg {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (u : Field[d]) : 0 ≤ periodicWeightedNormSq H u := by
  refine mul_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)
    (integral_nonneg Real.two_pi_pos.le fun x _ ↦ ?_)
  rw [Matrix.weightedInner_def, ← Matrix.weightedNorm_sq_of_posSemidef hH]
  exact sq_nonneg _

/-- Lower Rayleigh quotient bound for `periodicWeightedNormSq H u` when $H$ is SPD. -/
theorem minEigenvalue_mul_periodicL2Norm_sq_le [Nonempty (Fin d)] {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) (hu : Continuous u) :
    hH.isHermitian.minEigenvalue * periodicL2Norm u ^ 2 ≤ periodicWeightedNormSq H u := by
  simp only [const_mul_periodicL2Norm_sq, periodicWeightedNormSq_def, periodicWeightedInner_def,
    Matrix.weightedInner_def]
  exact avg_integral_mono (continuous_const.mul (hu.inner hu))
    (hu.inner ((toEuclideanLin H).toContinuousLinearMap.continuous.comp hu)) fun x ↦ by
      simpa only [real_inner_self_eq_norm_sq, RCLike.re_to_real] using
        hH.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner (u x)

/-- Upper Rayleigh quotient bound for `periodicWeightedNormSq H u` when $H$ is SPD. -/
theorem periodicWeightedNormSq_le_maxEigenvalue_mul [Nonempty (Fin d)]
    {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef) (hu : Continuous u) :
    periodicWeightedNormSq H u ≤ hH.isHermitian.maxEigenvalue * periodicL2Norm u ^ 2 := by
  simp only [const_mul_periodicL2Norm_sq, periodicWeightedNormSq_def, periodicWeightedInner_def,
    Matrix.weightedInner_def]
  exact avg_integral_mono
    (hu.inner ((toEuclideanLin H).toContinuousLinearMap.continuous.comp hu))
    (continuous_const.mul (hu.inner hu)) fun x ↦ by
      simpa only [real_inner_self_eq_norm_sq, RCLike.re_to_real] using
        hH.isHermitian.re_inner_le_maxEigenvalue_mul_norm_sq (u x)

/-- Block-diagonal decomposition of `periodicWeightedInner` into conservative and stiff blocks. -/
theorem periodicWeightedInner_blockDiagMatrix {n r : ℕ} (hr : r ≤ n)
    (A₁ : Matrix (Fin (n - r)) (Fin (n - r)) ℝ) (A₂ : Matrix (Fin r) (Fin r) ℝ)
    {u v : Field[n]} (hu : Continuous u) (hv : Continuous v) :
    periodicWeightedInner (blockDiagMatrix hr A₁ A₂) u v =
      periodicWeightedInner A₁ (fun x ↦ equilPart hr (u x)) (fun x ↦ equilPart hr (v x)) +
        periodicWeightedInner A₂ (fun x ↦ stiffPart hr (u x)) (fun x ↦ stiffPart hr (v x)) := by
  simp only [periodicWeightedInner_def, Matrix.weightedInner_def,
    inner_toEuclideanLin_blockDiagMatrix]
  have he : Continuous fun x ↦
      inner ℝ (equilPart hr (u x)) (toEuclideanLin A₁ (equilPart hr (v x))) :=
    ((equilPart hr).continuous.comp hu).inner
      ((toEuclideanLin A₁).toContinuousLinearMap.continuous.comp
        ((equilPart hr).continuous.comp hv))
  have hs : Continuous fun x ↦
      inner ℝ (stiffPart hr (u x)) (toEuclideanLin A₂ (stiffPart hr (v x))) :=
    ((stiffPart hr).continuous.comp hu).inner
      ((toEuclideanLin A₂).toContinuousLinearMap.continuous.comp
        ((stiffPart hr).continuous.comp hv))
  rw [integral_add (he.intervalIntegrable _ _) (hs.intervalIntegrable _ _), mul_add]

theorem periodicWeightedInner_lowerRightBlock {n r : ℕ} (hr : r ≤ n)
    (S : Matrix (Fin r) (Fin r) ℝ) (u v : Field[n]) :
    periodicWeightedInner (lowerRightBlock hr S) u v =
      periodicWeightedInner S (fun x ↦ stiffPart hr (u x)) (fun x ↦ stiffPart hr (v x)) := by
  simp only [periodicWeightedInner_def, Matrix.weightedInner_def,
    inner_toEuclideanLin_lowerRightBlock]
theorem periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm {j s : ℕ} (hjs : j ≤ s) (u : Field[d]) :
    periodicL2Norm (iteratedDeriv j u) ≤ periodicSobolevNorm s u := by
  rw [← sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicSobolevNorm_nonneg s u),
    periodicSobolevNorm_sq]
  exact Finset.single_le_sum (f := fun k ↦ periodicL2Norm (iteratedDeriv k u) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_range.mpr (by omega))
theorem periodicSobolevNorm_mono {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (u : Field[d]) :
    periodicSobolevNorm s₁ u ≤ periodicSobolevNorm s₂ u := by
  rw [← sq_le_sq₀ (periodicSobolevNorm_nonneg s₁ u) (periodicSobolevNorm_nonneg s₂ u),
    periodicSobolevNorm_sq, periodicSobolevNorm_sq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ sq_nonneg _

/-- Periodic integration by parts for symmetric matrices. -/
theorem periodicL2Inner_toEuclideanLin_deriv_eq_zero {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.IsSymm) (hu : IsPeriodicSmooth u) :
    periodicL2Inner u (fun x ↦ Matrix.toEuclideanLin S (deriv u x)) = 0 := by
  set L := (toEuclideanLin S).toContinuousLinearMap
  let φ : ℝ → ℝ := fun x ↦ inner ℝ (u x) (L (u x))
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt φ (2 * inner ℝ (u x) (L (deriv u x))) x := fun x _ ↦ by
    have hux := (hu.differentiable x).hasDerivAt
    have hinn : HasDerivAt φ (inner ℝ (u x) (L (deriv u x)) + inner ℝ (deriv u x) (L (u x))) x :=
      hux.inner ℝ (L.hasFDerivAt.comp_hasDerivAt x hux)
    have hsym : inner ℝ (deriv u x) (L (u x)) = inner ℝ (u x) (L (deriv u x)) := by
      simpa [L, Matrix.weightedInner_def, star_trivial] using
        Matrix.weightedInner_conj_symm (Matrix.isHermitian_iff_isSymm.mpr hS) (deriv u x) (u x)
    rwa [show inner ℝ (u x) (L (deriv u x)) + inner ℝ (deriv u x) (L (u x)) =
      2 * inner ℝ (u x) (L (deriv u x)) by linarith] at hinn
  have hc : Continuous (fun x ↦ 2 * inner ℝ (u x) (L (deriv u x))) :=
    continuous_const.mul (hu.continuous.inner (L.continuous.comp hu.deriv.continuous))
  have hftc := integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable (μ := volume) _ _)
  have hper : u (2 * Real.pi) = u 0 := by simpa using hu.2 0
  have h0 : φ (2 * Real.pi) - φ 0 = 0 := by simp [φ, hper]
  rw [h0, intervalIntegral.integral_const_mul] at hftc; dsimp [L] at hftc
  rw [periodicL2Inner_def, show ∫ x in (0 : ℝ)..(2 * Real.pi),
    inner ℝ (u x) (toEuclideanLin S (deriv u x)) = 0 by linarith, mul_zero]

private lemma avg_norm_le_periodicL2Norm (hu : Continuous u) :
    (2 * Real.pi)⁻¹ * (∫ x in (0 : ℝ)..(2 * Real.pi), ‖u x‖) ≤ periodicL2Norm u := by
  set m := (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u x‖; have h2pi := Real.two_pi_pos
  have hm0 : 0 ≤ m := mul_nonneg (inv_nonneg.mpr h2pi.le)
    (integral_nonneg h2pi.le fun _ _ ↦ norm_nonneg _)
  have hm := avg_integral_mono (f := fun x ↦ 2 * m * ‖u x‖)
    (g := fun x ↦ m ^ 2 + inner ℝ (u x) (u x)) (continuous_const.mul hu.norm)
    (continuous_const.add (hu.inner hu)) fun x ↦ by
      rw [real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg (‖u x‖ - m)]
  rw [intervalIntegral.integral_const_mul, integral_add intervalIntegrable_const
    ((hu.inner hu).intervalIntegrable _ _), intervalIntegral.integral_const, sub_zero,
    smul_eq_mul, mul_add] at hm
  have h1 : (2 * Real.pi)⁻¹ * (2 * m * ∫ x in (0 : ℝ)..(2 * Real.pi), ‖u x‖) = 2 * m ^ 2 := by
    dsimp [m]; ring
  have h2 : (2 * Real.pi)⁻¹ * (2 * Real.pi * m ^ 2) = m ^ 2 := by field_simp [h2pi.ne']
  rw [← sq_le_sq₀ hm0 (periodicL2Norm_nonneg u)]
  linarith [periodicL2Norm_sq u, periodicL2Inner_def u u]

/-- One-dimensional periodic Sobolev embedding $H^1 \hookrightarrow L^\infty$. -/
theorem norm_apply_le_periodicSobolevNorm_one (hu : IsPeriodicSmooth u) (x : ℝ) :
    ‖u x‖ ≤ Real.sqrt (1 + 4 * Real.pi ^ 2) * periodicSobolevNorm 1 u := by
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hu.periodic.exists_mem_Ico₀ Real.two_pi_pos x
  rw [hx₀_eq]; have hx₀ : x₀ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ico_subset_Icc_self hx₀_mem
  have h2pi := Real.two_pi_pos; set I_du := ∫ ξ in (0 : ℝ)..(2 * Real.pi), ‖deriv u ξ‖
  have hdu0 : 0 ≤ I_du := integral_nonneg h2pi.le fun _ _ ↦ norm_nonneg _
  have hpt : ∀ y ∈ Icc (0 : ℝ) (2 * Real.pi), ‖u x₀‖ - I_du ≤ ‖u y‖ := fun y hy ↦ by
    have hftc : ∫ ξ in y..x₀, deriv u ξ = u x₀ - u y :=
      integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ (hu.differentiable ξ).hasDerivAt)
        (hu.deriv.continuous.intervalIntegrable _ _)
    have hsub : uIoc y x₀ ⊆ uIoc (0 : ℝ) (2 * Real.pi) := by
      rw [uIoc, uIoc_of_le h2pi.le]; exact Ioc_subset_Ioc (le_min hy.1 hx₀.1) (max_le hy.2 hx₀.2)
    have hm := abs_integral_mono_interval (μ := volume) hsub
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (hu.deriv.continuous.norm.intervalIntegrable _ _)
    rw [abs_of_nonneg hdu0] at hm
    have hux : ‖u x₀‖ ≤ ‖u y‖ + ‖∫ ξ in y..x₀, deriv u ξ‖ := by
      simpa [show u x₀ = u y + ∫ ξ in y..x₀, deriv u ξ by rw [hftc]; abel] using
        norm_add_le (u y) (∫ ξ in y..x₀, deriv u ξ)
    linarith [(norm_integral_le_abs_integral_norm (μ := volume)).trans hm]
  have hint := mul_le_mul_of_nonneg_left (integral_mono_on h2pi.le
    (intervalIntegrable_const (μ := volume))
    (hu.continuous.norm.intervalIntegrable (μ := volume) _ _) hpt) (inv_nonneg.mpr h2pi.le)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ h2pi.ne'] at hint
  have hm2 := mul_le_mul_of_nonneg_left (avg_norm_le_periodicL2Norm hu.deriv.continuous) h2pi.le
  rw [mul_inv_cancel_left₀ h2pi.ne'] at hm2
  have hlin : ‖u x₀‖ ≤ periodicL2Norm u + 2 * Real.pi * periodicL2Norm (deriv u) := by
    linarith [avg_norm_le_periodicL2Norm hu.continuous]
  rw [← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (periodicSobolevNorm_nonneg 1 u)), mul_pow,
    Real.sq_sqrt (by positivity), periodicSobolevNorm_sq, Finset.sum_range_succ,
    Finset.sum_range_one, iteratedDeriv_zero, iteratedDeriv_one]
  have hlin0 := add_nonneg (periodicL2Norm_nonneg u)
    (mul_nonneg h2pi.le (periodicL2Norm_nonneg (deriv u)))
  nlinarith [sq_le_sq₀ (norm_nonneg (u x₀)) hlin0 |>.mpr hlin,
    sq_nonneg (2 * Real.pi * periodicL2Norm u - periodicL2Norm (deriv u))]
end SpatialNorms

/-! ### Fourier Coefficients, Trigonometric Polynomials $P_N$, and Projection $\mathcal{P}_N$ -/

/-- $k$-th complex Fourier coefficient on $[0, 2\pi]$ of the $i$-th component of $u$. -/
noncomputable def modeCoeff {d : ℕ} (u : Field[d]) (k : ℤ) (i : Fin d) : ℂ :=
  fourierCoeffOn Real.two_pi_pos (fun x ↦ (u x i : ℂ)) k

section FourierModes
variable {d : ℕ} {u v : Field[d]}
theorem modeCoeff_def (u : Field[d]) (k : ℤ) (i : Fin d) :
    modeCoeff u k i = fourierCoeffOn Real.two_pi_pos (fun x ↦ (u x i : ℂ)) k := by rfl
private lemma cont_comp_proj (hu : Continuous u) (i : Fin d) : Continuous (fun x ↦ (u x i : ℂ)) :=
  Complex.continuous_ofReal.comp ((EuclideanSpace.proj i).continuous.comp hu)
private lemma fourierCoeffOn_finset_sum {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ j ∈ s, Continuous (g j)) (k : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun x ↦ ∑ j ∈ s, g j x) k =
      ∑ j ∈ s, fourierCoeffOn Real.two_pi_pos (g j) k := by
  classical induction s using Finset.induction_on with
  | empty => simp [fourierCoeffOn_eq_integral]
  | insert a s ha ih =>
    have hc := continuous_sum_apply s fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert ha]
    rw [TauCeti.fourierCoeffOn_add Real.two_pi_pos
      ((hg a (by simp)).intervalIntegrable (μ := volume) _ _)
      (hc.intervalIntegrable (μ := volume) _ _) k,
      ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]
private lemma modeCoeff_smul (c : ℝ) (u : Field[d]) (k : ℤ) (i : Fin d) :
    modeCoeff (c • u) k i = (c : ℂ) * modeCoeff u k i := by
  simpa [modeCoeff_def] using
    fourierCoeffOn.const_mul (fun x ↦ (u x i : ℂ)) (c : ℂ) k Real.two_pi_pos
private lemma modeCoeff_add (hu : Continuous u) (hv : Continuous v) (k : ℤ) (i : Fin d) :
    modeCoeff (u + v) k i = modeCoeff u k i + modeCoeff v k i := by
  simpa [modeCoeff_def] using TauCeti.fourierCoeffOn_add Real.two_pi_pos
    ((cont_comp_proj hu i).intervalIntegrable (μ := volume) _ _)
    ((cont_comp_proj hv i).intervalIntegrable (μ := volume) _ _) k
private lemma modeCoeff_sub (hu : Continuous u) (hv : Continuous v) (k : ℤ) (i : Fin d) :
    modeCoeff (u - v) k i = modeCoeff u k i - modeCoeff v k i := by
  rw [sub_eq_add_neg, modeCoeff_add hu hv.neg,
    show modeCoeff (-v) k i = -modeCoeff v k i by simpa using modeCoeff_smul (-1) v k i,
    sub_eq_add_neg]
private lemma modeCoeff_sum {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hf : ∀ j ∈ s, Continuous (f j)) (k : ℤ) (i : Fin d) :
    modeCoeff (fun x ↦ ∑ j ∈ s, f j x) k i = ∑ j ∈ s, modeCoeff (f j) k i := by
  have heq : (fun x ↦ ((∑ j ∈ s, f j x) i : ℂ)) = fun x ↦ ∑ j ∈ s, (f j x i : ℂ) := by ext x; simp
  rw [modeCoeff_def, heq, fourierCoeffOn_finset_sum s (fun j x ↦ (f j x i : ℂ))
    fun j hj ↦ cont_comp_proj (hf j hj) i]; rfl
private lemma modeCoeff_toEuclideanLin {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : Continuous u) (k : ℤ) (i : Fin d₁) :
    modeCoeff (fun x ↦ toEuclideanLin M (u x)) k i =
      ∑ j : Fin d₂, (M i j : ℂ) * modeCoeff u k j := by
  have hcomp : (fun x ↦ ((toEuclideanLin M (u x)) i : ℂ)) =
      fun x ↦ ∑ j : Fin d₂, (M i j : ℂ) * (u x j : ℂ) := by
    ext x; simp [Matrix.toLpLin_apply, mulVec, dotProduct]
  rw [modeCoeff_def, hcomp, fourierCoeffOn_finset_sum Finset.univ
    (fun j x ↦ (M i j : ℂ) * (u x j : ℂ)) fun j _ ↦ continuous_const.mul (cont_comp_proj hu j)]
  exact Finset.sum_congr rfl fun j _ ↦ fourierCoeffOn.const_mul _ _ _ _
private lemma modeCoeff_const (c : Vec[d]) (k : ℤ) (i : Fin d) :
    modeCoeff (fun _ ↦ c) k i = if k = 0 then (c i : ℂ) else 0 := by
  have heq : (fun _ : ℝ ↦ (c i : ℂ)) =
      fun t : ℝ ↦ (c i : ℂ) * fourier 0 (t : AddCircle (2 * Real.pi - 0)) := by ext t; simp
  rw [modeCoeff_def, heq, fourierCoeffOn.const_mul,
    TauCeti.fourierCoeffOn_fourier Real.two_pi_pos 0 k]; by_cases hk : k = 0 <;> simp [hk]
private lemma modeCoeff_neg (u : Field[d]) (k : ℤ) (i : Fin d) :
    modeCoeff u (-k) i = conj (modeCoeff u k i) := by
  simp only [modeCoeff_def, fourierCoeffOn_eq_integral, neg_neg, real_smul, ofReal_div,
    ofReal_one, sub_zero, smul_eq_mul, map_mul, map_div₀, map_one, conj_ofReal]
  rw [← intervalIntegral_conj]; congr 1
  exact integral_congr fun x _ ↦ by rw [map_mul, conj_ofReal, ← fourier_neg, neg_neg]
private lemma memLp_comp_ofReal (hu : Continuous u) (i : Fin d) :
    MemLp (fun x ↦ (u x i : ℂ)) 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
  ((cont_comp_proj hu i).continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_uIcc
    measurableSet_Ioc (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).mono_exponent le_top
private lemma summable_modeCoeff_sq (hu : Continuous u) (i : Fin d) :
    Summable (fun k : ℤ ↦ ‖modeCoeff u k i‖ ^ 2) :=
  (hasSum_sq_fourierCoeffOn Real.two_pi_pos (memLp_comp_ofReal hu i)).summable

/-- Parseval `tsum` identity for smooth $2\pi$-periodic vector fields. -/
theorem tsum_modeCoeff_sq (hu : IsPeriodicSmooth u) :
    (∑ i : Fin d, ∑' k : ℤ, ‖modeCoeff u k i‖ ^ 2) = periodicL2Norm u ^ 2 := by
  have h_each (i : Fin d) : (∑' k : ℤ, ‖modeCoeff u k i‖ ^ 2) =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), (u x i) ^ 2 := by
    simpa [modeCoeff_def, sub_zero, smul_eq_mul, sq_abs] using
      tsum_sq_fourierCoeffOn Real.two_pi_pos (memLp_comp_ofReal hu.continuous i)
  have hg : ∀ i ∈ (Finset.univ : Finset (Fin d)), Continuous (fun x ↦ (u x i) ^ 2) :=
    fun i _ ↦ ((EuclideanSpace.proj i).continuous.comp hu.continuous).pow 2
  simp_rw [h_each]; rw [periodicL2Norm_sq, periodicL2Inner_def, ← Finset.mul_sum,
    ← integral_sum_apply Finset.univ hg]
  congr 1; exact integral_congr fun x _ ↦ by rw [PiLp.inner_apply]; simp [sq]

/-- Parseval `HasSum` identity for smooth $2\pi$-periodic vector fields. -/
theorem hasSum_modeCoeff_sq (hu : IsPeriodicSmooth u) :
    HasSum (fun k : ℤ ↦ ∑ i : Fin d, ‖modeCoeff u k i‖ ^ 2) (periodicL2Norm u ^ 2) := by
  rw [← tsum_modeCoeff_sq hu]
  exact hasSum_sum fun i _ ↦ (summable_modeCoeff_sq hu.continuous i).hasSum

private lemma periodicL2Norm_sq_le_of_modeCoeff {C : ℝ} (hu : IsPeriodicSmooth u)
    (hv : IsPeriodicSmooth v)
    (h : ∀ (k : ℤ) (i : Fin d), ‖modeCoeff u k i‖ ^ 2 ≤ C * ‖modeCoeff v k i‖ ^ 2) :
    periodicL2Norm u ^ 2 ≤ C * periodicL2Norm v ^ 2 := by
  rw [← tsum_modeCoeff_sq hu, ← tsum_modeCoeff_sq hv, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← tsum_mul_left]
  exact (summable_modeCoeff_sq hu.continuous i).tsum_le_tsum (h · i)
    ((summable_modeCoeff_sq hv.continuous i).mul_left C)

private lemma iteratedDeriv_comp_clm (L : Vec[d] →L[ℝ] ℂ) (hu : IsPeriodicSmooth u) (m : ℕ) :
    iteratedDeriv m (fun x ↦ L (u x)) = fun x ↦ L (iteratedDeriv m u x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    ext x; rw [iteratedDeriv_succ, ih, iteratedDeriv_succ]
    exact (L.hasFDerivAt.comp_hasDerivAt x
      (((hu.iteratedDeriv m).differentiable x).hasDerivAt)).deriv
private lemma fourierCoeffOn_congr_right {a b₁ b₂ : ℝ} (h₁ : a < b₁) (h₂ : a < b₂)
    (hb : b₁ = b₂) (f : ℝ → ℂ) (k : ℤ) : fourierCoeffOn h₁ f k = fourierCoeffOn h₂ f k := by
  subst hb; rfl

/-- Fourier coefficient of the $m$-th spatial derivative of a smooth $2\pi$-periodic field. -/
theorem modeCoeff_iteratedDeriv (hu : IsPeriodicSmooth u) (m : ℕ) (k : ℤ) (i : Fin d) :
    modeCoeff (iteratedDeriv m u) k i = (Complex.I * (k : ℂ)) ^ m * modeCoeff u k i := by
  let L : Vec[d] →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  have hL_eq : (fun x ↦ ((iteratedDeriv m u x) i : ℂ)) =
      iteratedDeriv m (fun x ↦ (u x i : ℂ)) := by
    simpa [L] using (iteratedDeriv_comp_clm L hu m).symm
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hf_cd : ContDiff ℝ m (fun x ↦ (u x i : ℂ)) :=
    (L.contDiff.comp hu.contDiff).of_le (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
  have htau := TauCeti.fourierCoeffOn_iteratedDeriv (hT := hT) hf_cd
    (fun x ↦ by simp [hu.periodic x]) 0 k le_rfl
  rw [modeCoeff_def, hL_eq,
    fourierCoeffOn_congr_right Real.two_pi_pos (lt_add_of_pos_right 0 hT.out) (zero_add _).symm,
    htau, fourierCoeffOn_congr_right (lt_add_of_pos_right 0 hT.out) Real.two_pi_pos (zero_add _),
    ← modeCoeff_def]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]
theorem modeCoeff_deriv (hu : IsPeriodicSmooth u) (k : ℤ) (i : Fin d) :
    modeCoeff (deriv u) k i = Complex.I * (k : ℂ) * modeCoeff u k i := by
  simpa using modeCoeff_iteratedDeriv hu 1 k i
theorem norm_modeCoeff_iteratedDeriv_sq (hu : IsPeriodicSmooth u) (m : ℕ) (k : ℤ) (i : Fin d) :
    ‖modeCoeff (iteratedDeriv m u) k i‖ ^ 2 =
      (k.natAbs : ℝ) ^ (2 * m) * ‖modeCoeff u k i‖ ^ 2 := by
  rw [modeCoeff_iteratedDeriv hu m k i, norm_mul, mul_pow, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_intCast, ← pow_mul, mul_comm m 2, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.cast_natCast]
private lemma eq_of_modeCoeff_eq (hu : IsPeriodicSmooth u) (hv : IsPeriodicSmooth v)
    (h : ∀ (k : ℤ) (i : Fin d), modeCoeff u k i = modeCoeff v k i) : u = v := by
  ext x i
  obtain ⟨y, hy_mem, hy_eq⟩ := (hu.periodic.sub hv.periodic).exists_mem_Ico₀ Real.two_pi_pos x
  have hyc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
    (cont_comp_proj hu.continuous i).continuousOn (cont_comp_proj hv.continuous i).continuousOn
    (fun k ↦ h k i) (Ico_subset_Icc_self hy_mem)
  have hxy : u x i - v x i = u y i - v y i := by
    simpa [Pi.sub_apply] using congr_arg (fun w : Vec[d] ↦ w i) hy_eq
  linarith [Complex.ofReal_injective hyc]
end FourierModes

/-- Trigonometric polynomial space $P_N = \mathrm{span}\{e^{i k x} \mid -N \le k \le N\}$. -/
def IsTrigPoly {d : ℕ} (N : ℕ) (u : Field[d]) : Prop :=
  IsPeriodicSmooth u ∧ ∀ (k : ℤ) (i : Fin d), N < k.natAbs → modeCoeff u k i = 0

section TrigPoly
variable {d N : ℕ} {u v : Field[d]}
theorem isTrigPoly_def (N : ℕ) (u : Field[d]) : IsTrigPoly N u =
    (IsPeriodicSmooth u ∧ ∀ (k : ℤ) (i : Fin d), N < k.natAbs → modeCoeff u k i = 0) := by rfl
@[simp, grind =] theorem isTrigPoly_iff (N : ℕ) (u : Field[d]) : IsTrigPoly N u ↔
    IsPeriodicSmooth u ∧ ∀ (k : ℤ) (i : Fin d), N < k.natAbs → modeCoeff u k i = 0 := by rfl
theorem IsTrigPoly.isPeriodicSmooth (hu : IsTrigPoly N u) : IsPeriodicSmooth u := by exact hu.1
theorem IsTrigPoly.continuous (hu : IsTrigPoly N u) : Continuous u := by exact hu.1.continuous
theorem IsTrigPoly.const (N : ℕ) (c : Vec[d]) : IsTrigPoly N (fun _ ↦ c) := by
  refine ⟨IsPeriodicSmooth.const c, fun k i hk ↦ ?_⟩
  rw [modeCoeff_const]; split_ifs with h0
  · subst h0; simp at hk
  · rfl
theorem isTrigPoly_zero (N : ℕ) : IsTrigPoly N (0 : Field[d]) := by
  exact IsTrigPoly.const N 0
theorem IsTrigPoly.add (hu : IsTrigPoly N u) (hv : IsTrigPoly N v) : IsTrigPoly N (u + v) := by
  exact ⟨hu.1.add hv.1, fun k i hk ↦ by
    rw [modeCoeff_add hu.continuous hv.continuous, hu.2 k i hk, hv.2 k i hk, add_zero]⟩
theorem IsTrigPoly.smul (c : ℝ) (hu : IsTrigPoly N u) : IsTrigPoly N (c • u) := by
  exact ⟨hu.1.smul c, fun k i hk ↦ by rw [modeCoeff_smul, hu.2 k i hk, mul_zero]⟩
theorem IsTrigPoly.neg (hu : IsTrigPoly N u) : IsTrigPoly N (-u) := by
  simpa using hu.smul (-1 : ℝ)
theorem IsTrigPoly.sub (hu : IsTrigPoly N u) (hv : IsTrigPoly N v) : IsTrigPoly N (u - v) := by
  simpa [sub_eq_add_neg] using hu.add hv.neg
theorem IsTrigPoly.sum {ι : Type*} (s : Finset ι) {f : ι → Field[d]}
    (hf : ∀ j ∈ s, IsTrigPoly N (f j)) : IsTrigPoly N (fun x ↦ ∑ j ∈ s, f j x) := by
  exact ⟨IsPeriodicSmooth.sum s fun j hj ↦ (hf j hj).1, fun k i hk ↦ by
    rw [modeCoeff_sum s (fun j hj ↦ (hf j hj).continuous)]
    exact Finset.sum_eq_zero fun j hj ↦ (hf j hj).2 k i hk⟩
theorem IsTrigPoly.deriv (hu : IsTrigPoly N u) : IsTrigPoly N (deriv u) := by
  exact ⟨hu.1.deriv, fun k i hk ↦ by rw [modeCoeff_deriv hu.1, hu.2 k i hk, mul_zero]⟩
theorem IsTrigPoly.iteratedDeriv (hu : IsTrigPoly N u) (m : ℕ) :
    IsTrigPoly N (iteratedDeriv m u) := by
  exact ⟨hu.1.iteratedDeriv m, fun k i hk ↦ by
    rw [modeCoeff_iteratedDeriv hu.1, hu.2 k i hk, mul_zero]⟩
theorem IsTrigPoly.toEuclideanLin {d₁ d₂ : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : IsTrigPoly N u) :
    IsTrigPoly N (fun x ↦ Matrix.toEuclideanLin M (u x)) := by
  refine ⟨hu.1.toEuclideanLin M, fun k i hk ↦ ?_⟩
  rw [modeCoeff_toEuclideanLin M hu.continuous]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hu.2 k j hk, mul_zero]
theorem IsTrigPoly.equilPart {n r : ℕ} (hr : r ≤ n) {u : Field[n]} (hu : IsTrigPoly N u) :
    IsTrigPoly N (fun x ↦ equilPart hr (u x)) := by
  refine ⟨hu.1.equilPart hr, fun k i hk ↦ ?_⟩
  simpa only [modeCoeff_def, equilPart_apply] using hu.2 k (finSplitEquiv hr (Sum.inl i)) hk
theorem IsTrigPoly.stiffPart {n r : ℕ} (hr : r ≤ n) {u : Field[n]} (hu : IsTrigPoly N u) :
    IsTrigPoly N (fun x ↦ stiffPart hr (u x)) := by
  refine ⟨hu.1.stiffPart hr, fun k j hk ↦ ?_⟩
  simpa only [modeCoeff_def, stiffPart_apply] using hu.2 k (finSplitEquiv hr (Sum.inr j)) hk
theorem IsTrigPoly.combineParts {n r : ℕ} (hr : r ≤ n) {v : Field[n - r]} {w : Field[r]}
    (hv : IsTrigPoly N v) (hw : IsTrigPoly N w) :
    IsTrigPoly N (fun x ↦ combineParts hr (v x) (w x)) := by
  refine ⟨hv.1.combineParts hr hw.1, fun k m hk ↦ ?_⟩
  rcases (finSplitEquiv hr).surjective m with ⟨i | j, rfl⟩
  · simpa only [modeCoeff_def, combineParts_apply_inl] using hv.2 k i hk
  · simpa only [modeCoeff_def, combineParts_apply_inr] using hw.2 k j hk
end TrigPoly

/-- Real Fourier-Galerkin truncation $\mathcal{P}_N u$ onto $P_N$. -/
noncomputable def fourierProj {d : ℕ} (N : ℕ) (u : Field[d]) (x : ℝ) : Vec[d] :=
  toLp 2 fun i ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (modeCoeff u k i * fourier k (x : AddCircle (2 * Real.pi))).re

section FourierProjExplicit
variable {d : ℕ} (N : ℕ) (c : ℝ) (u : Field[d]) (x : ℝ) (k : ℤ) (i : Fin d)
theorem fourierProj_def : fourierProj N u x = toLp 2 fun i ↦ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    (modeCoeff u k i * fourier k (x : AddCircle (2 * Real.pi))).re := by rfl
@[simp, grind =] theorem fourierProj_apply : fourierProj N u x i =
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (modeCoeff u k i * fourier k (x : AddCircle (2 * Real.pi))).re := by rfl
private lemma ofReal_fourierProj_apply :
    (fourierProj N u x i : ℂ) = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      modeCoeff u k i * fourier k (x : AddCircle (2 * Real.pi)) := by
  set S : ℂ := ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    modeCoeff u k i * fourier k (x : AddCircle (2 * Real.pi))
  have hconj : conj S = S := by
    simp only [S, map_sum, map_mul, ← modeCoeff_neg, ← fourier_neg]
    refine Finset.sum_bij (fun k _ ↦ -k) ?_ (fun _ _ _ _ h ↦ neg_inj.mp h) ?_ fun _ _ ↦ rfl
    · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
    · intro b hb; refine ⟨-b, ?_, neg_neg b⟩; simp only [Finset.mem_Icc] at hb ⊢; omega
  rw [fourierProj_apply, ← Complex.re_sum]; exact Complex.conj_eq_iff_re.mp hconj

/-- Fourier coefficients of $\mathcal{P}_N u$ truncate cleanly at frequency $N$. -/
theorem modeCoeff_fourierProj :
    modeCoeff (fourierProj N u) k i = if k.natAbs ≤ N then modeCoeff u k i else 0 := by
  have heq : (fun x : ℝ ↦ (fourierProj N u x i : ℂ)) =
      fun x : ℝ ↦ ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        modeCoeff u m i * fourier m (x : AddCircle (2 * Real.pi - 0)) := by
    ext y; rw [ofReal_fourierProj_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [fourier_coe_apply, fourier_coe_apply, sub_zero]
  rw [modeCoeff_def, heq, fourierCoeffOn_finset_sum (Finset.Icc (-(N : ℤ)) (N : ℤ))
    (fun m y ↦ modeCoeff u m i * fourier m (y : AddCircle (2 * Real.pi - 0))) fun m _ ↦
      continuous_const.mul ((fourier m).continuous.comp (AddCircle.continuous_mk' _))]
  simp only [fourierCoeffOn.const_mul, TauCeti.fourierCoeffOn_fourier]
  have hmem : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) ↔ k.natAbs ≤ N := by rw [Finset.mem_Icc]; omega
  split_ifs with hk
  · rw [Finset.sum_eq_single k (fun m _ hmk ↦ by simp [Pi.single_eq_of_ne' hmk])
      (fun hnot ↦ False.elim (hnot (hmem.mpr hk)))]; simp
  · exact Finset.sum_eq_zero fun m hm ↦ by
      simp [Pi.single_eq_of_ne' (fun h : m = k ↦ hk (hmem.mp (h ▸ hm)))]

/-- The Fourier-Galerkin projection $\mathcal{P}_N u$ belongs to $P_N$. -/
theorem isTrigPoly_fourierProj : IsTrigPoly N (fourierProj N u) := by
  refine ⟨⟨(contDiff_piLp 2).mpr fun j ↦ ?_, fun y ↦ ?_⟩, fun m j hm ↦ ?_⟩
  · simp only [fourierProj_apply]
    refine ContDiff.sum fun m _ ↦ Complex.reCLM.contDiff.comp (contDiff_const.mul ?_)
    have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * Complex.ofRealCLM y /
          ((2 * Real.pi : ℝ) : ℂ)) :=
      (contDiff_const.mul Complex.ofRealCLM.contDiff).div_const _
    have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (y : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ))) := Complex.contDiff_exp.comp hlin
    simpa only [fourier_coe_apply] using hcomp
  · apply PiLp.ext; intro j; simp only [fourierProj_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [AddCircle.coe_add_period]
  · rw [modeCoeff_fourierProj]; split_ifs with hle <;> [omega; rfl]
@[simp] theorem fourierProj_zero : fourierProj N (0 : Field[d]) = 0 := by
  ext y j; simp [fourierProj_apply, modeCoeff_def, fourierCoeffOn_eq_integral]
theorem fourierProj_smul : fourierProj N (c • u) = c • fourierProj N u := by
  ext y j; simp only [fourierProj_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
    Finset.mul_sum, modeCoeff_smul, mul_assoc]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Complex.mul_re]
theorem fourierProj_neg : fourierProj N (-u) = -fourierProj N u := by
  simpa using fourierProj_smul N (-1 : ℝ) u
end FourierProjExplicit

section FourierProjection
variable {d N s : ℕ} {u v : Field[d]}
/-- The Fourier-Galerkin projection acts as the identity on $P_N$. -/
theorem fourierProj_eq_self_of_isTrigPoly (hu : IsTrigPoly N u) : fourierProj N u = u := by
  refine eq_of_modeCoeff_eq (isTrigPoly_fourierProj N u).1 hu.1 fun k i ↦ ?_
  rw [modeCoeff_fourierProj]; split_ifs with hk
  · rfl
  · exact (hu.2 k i (not_le.mp hk)).symm
@[simp] theorem fourierProj_idem (N : ℕ) (u : Field[d]) :
    fourierProj N (fourierProj N u) = fourierProj N u := by
  exact fourierProj_eq_self_of_isTrigPoly (isTrigPoly_fourierProj N u)
theorem fourierProj_add (N : ℕ) (hu : Continuous u) (hv : Continuous v) :
    fourierProj N (u + v) = fourierProj N u + fourierProj N v := by
  ext x i; simp only [fourierProj_apply, Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib,
    modeCoeff_add hu hv, add_mul, Complex.add_re]
theorem fourierProj_sub (N : ℕ) (hu : Continuous u) (hv : Continuous v) :
    fourierProj N (u - v) = fourierProj N u - fourierProj N v := by
  rw [sub_eq_add_neg, fourierProj_add N hu hv.neg, fourierProj_neg, sub_eq_add_neg]
theorem fourierProj_sum {ι : Type*} (N : ℕ) (t : Finset ι) {f : ι → Field[d]}
    (hf : ∀ j ∈ t, Continuous (f j)) :
    fourierProj N (fun x ↦ ∑ j ∈ t, f j x) = fun x ↦ ∑ j ∈ t, fourierProj N (f j) x := by
  refine eq_of_modeCoeff_eq (isTrigPoly_fourierProj N _).1
    (IsPeriodicSmooth.sum t fun j _ ↦ (isTrigPoly_fourierProj N (f j)).1) fun k i ↦ ?_
  rw [modeCoeff_fourierProj, modeCoeff_sum t hf,
    modeCoeff_sum t fun j _ ↦ (isTrigPoly_fourierProj N (f j)).continuous]
  simp only [modeCoeff_fourierProj]; split_ifs <;> simp

/-- $\mathcal{P}_N$ commutes with spatial multiplication by any constant matrix $M$. -/
theorem fourierProj_toEuclideanLin {d₁ d₂ : ℕ} (N : ℕ) (M : Matrix (Fin d₁) (Fin d₂) ℝ)
    {u : Field[d₂]} (hu : Continuous u) :
    fourierProj N (fun x ↦ Matrix.toEuclideanLin M (u x)) =
      fun x ↦ Matrix.toEuclideanLin M (fourierProj N u x) := by
  refine eq_of_modeCoeff_eq (isTrigPoly_fourierProj N _).1
    ((isTrigPoly_fourierProj N u).1.toEuclideanLin M) fun k i ↦ ?_
  rw [modeCoeff_fourierProj, modeCoeff_toEuclideanLin M hu,
    modeCoeff_toEuclideanLin M (isTrigPoly_fourierProj N u).continuous]
  simp only [modeCoeff_fourierProj]; split_ifs <;> simp

/-- $\mathcal{P}_N$ commutes with spatial differentiation on smooth $2\pi$-periodic fields. -/
theorem deriv_fourierProj (N : ℕ) (hu : IsPeriodicSmooth u) :
    deriv (fourierProj N u) = fourierProj N (deriv u) := by
  refine eq_of_modeCoeff_eq (isTrigPoly_fourierProj N u).1.deriv
    (isTrigPoly_fourierProj N (deriv u)).1 fun k i ↦ ?_
  rw [modeCoeff_deriv (isTrigPoly_fourierProj N u).1,
    modeCoeff_fourierProj, modeCoeff_fourierProj, modeCoeff_deriv hu]; split_ifs <;> simp

theorem iteratedDeriv_fourierProj (N : ℕ) (hu : IsPeriodicSmooth u) (m : ℕ) :
    iteratedDeriv m (fourierProj N u) = fourierProj N (iteratedDeriv m u) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ, ih, deriv_fourierProj N (hu.iteratedDeriv m), ← iteratedDeriv_succ]
theorem equilPart_fourierProj {n r : ℕ} (hr : r ≤ n) (N : ℕ) (u : Field[n]) (x : ℝ) :
    equilPart hr (fourierProj N u x) = fourierProj N (fun y ↦ equilPart hr (u y)) x := by
  ext i; simp only [equilPart_apply, fourierProj_apply, modeCoeff_def]
theorem stiffPart_fourierProj {n r : ℕ} (hr : r ≤ n) (N : ℕ) (u : Field[n]) (x : ℝ) :
    stiffPart hr (fourierProj N u x) = fourierProj N (fun y ↦ stiffPart hr (u y)) x := by
  ext j; simp only [stiffPart_apply, fourierProj_apply, modeCoeff_def]
theorem combineParts_fourierProj {n r : ℕ} (hr : r ≤ n) (N : ℕ) (v : Field[n - r])
    (w : Field[r]) (x : ℝ) :
    combineParts hr (fourierProj N v x) (fourierProj N w x) =
      fourierProj N (fun y ↦ combineParts hr (v y) (w y)) x := by
  ext m; rcases (finSplitEquiv hr).surjective m with ⟨i | j, rfl⟩
  · simp only [combineParts_apply_inl, fourierProj_apply, modeCoeff_def]
  · simp only [combineParts_apply_inr, fourierProj_apply, modeCoeff_def]

/-- $L^2$-orthogonality of the Fourier truncation error $u - \mathcal{P}_N u$ against $P_N$. -/
theorem periodicL2Inner_sub_fourierProj_of_isTrigPoly (hu : IsPeriodicSmooth u)
    (hv : IsTrigPoly N v) : periodicL2Inner (u - fourierProj N u) v = 0 := by
  set w := u - fourierProj N u
  have hPu := isTrigPoly_fourierProj N u; have hw : IsPeriodicSmooth w := hu.sub hPu.1
  have hdisj (c : ℝ) (k : ℤ) (i : Fin d) : ‖modeCoeff (w + c • v) k i‖ ^ 2 =
      ‖modeCoeff w k i‖ ^ 2 + ‖(c : ℂ) * modeCoeff v k i‖ ^ 2 := by
    rw [modeCoeff_add hw.continuous (hv.continuous.const_smul c), modeCoeff_smul,
      modeCoeff_sub hu.continuous hPu.continuous, modeCoeff_fourierProj]
    by_cases hk : k.natAbs ≤ N
    · simp [hk]
    · simp [hk, hv.2 k i (not_le.mp hk)]
  have hnorm_eq : periodicL2Norm (w + (1 : ℝ) • v) ^ 2 =
      periodicL2Norm (w + (-1 : ℝ) • v) ^ 2 := by
    rw [← tsum_modeCoeff_sq (hw.add (hv.1.smul 1)), ← tsum_modeCoeff_sq (hw.add (hv.1.smul (-1)))]
    refine Finset.sum_congr rfl fun i _ ↦ tsum_congr fun k ↦ ?_
    rw [hdisj 1 k i, hdisj (-1) k i]; simp
  rw [periodicL2Norm_add_smul_sq hw.continuous hv.continuous 1,
    periodicL2Norm_add_smul_sq hw.continuous hv.continuous (-1)] at hnorm_eq; linarith

/-- Self-adjointness of $\mathcal{P}_N$ in the spatial $L^2(0, 2\pi)$ inner product. -/
theorem periodicL2Inner_fourierProj_eq (N : ℕ) (hu : IsPeriodicSmooth u)
    (hv : IsPeriodicSmooth v) :
    periodicL2Inner (fourierProj N u) v = periodicL2Inner u (fourierProj N v) := by
  have hPu := isTrigPoly_fourierProj N u; have hPv := isTrigPoly_fourierProj N v
  have h1 := periodicL2Inner_sub_fourierProj_of_isTrigPoly hu hPv
  have h2 := periodicL2Inner_sub_fourierProj_of_isTrigPoly hv hPu
  rw [periodicL2Inner_sub_left hu.continuous hPu.continuous hPv.continuous] at h1
  rw [periodicL2Inner_sub_left hv.continuous hPv.continuous hPu.continuous,
    periodicL2Inner_comm v, periodicL2Inner_comm (fourierProj N v)] at h2; linarith

/-- Pythagorean identity for the Fourier-Galerkin projection onto $P_N$. -/
theorem periodicL2Norm_sub_sq_eq_orthog (hu : IsPeriodicSmooth u) (hv : IsTrigPoly N v) :
    periodicL2Norm (u - v) ^ 2 =
      periodicL2Norm (u - fourierProj N u) ^ 2 + periodicL2Norm (fourierProj N u - v) ^ 2 := by
  set a := u - fourierProj N u; set b := fourierProj N u - v
  have ha : Continuous a := hu.continuous.sub (isTrigPoly_fourierProj N u).continuous
  have hb : IsTrigPoly N b := (isTrigPoly_fourierProj N u).sub hv
  rw [show u - v = a + (1 : ℝ) • b by ext x i; simp [a, b],
    periodicL2Norm_add_smul_sq ha hb.continuous 1,
    periodicL2Inner_sub_fourierProj_of_isTrigPoly hu hb, ← periodicL2Norm_sq, ← periodicL2Norm_sq]
  ring

theorem periodicL2Norm_fourierProj_le (N : ℕ) (hu : IsPeriodicSmooth u) :
    periodicL2Norm (fourierProj N u) ≤ periodicL2Norm u := by
  have hp := periodicL2Norm_sub_sq_eq_orthog hu (isTrigPoly_zero N)
  simp only [sub_zero] at hp; rw [← sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicL2Norm_nonneg _)]
  linarith [sq_nonneg (periodicL2Norm (u - fourierProj N u))]

/-- Spectral inverse (Bernstein) inequality $\|\partial_x u\|^2 \le N^2 \|u\|^2$ on $P_N$. -/
theorem periodicL2Norm_deriv_sq_le_of_isTrigPoly (hu : IsTrigPoly N u) :
    periodicL2Norm (deriv u) ^ 2 ≤ (N : ℝ) ^ 2 * periodicL2Norm u ^ 2 := by
  refine periodicL2Norm_sq_le_of_modeCoeff hu.1.deriv hu.1 fun k i ↦ ?_
  rw [← iteratedDeriv_one, norm_modeCoeff_iteratedDeriv_sq hu.1 1 k i, mul_one]
  by_cases hk : k.natAbs ≤ N
  · have hc : (k.natAbs : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
      sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) |>.mpr (Nat.cast_le.mpr hk)
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  · simp [hu.2 k i (not_le.mp hk)]

/-- Spectral $L^2$ approximation bound by the $s$-th spatial derivative for $N > 0$. -/
theorem periodicL2Norm_sub_fourierProj_sq_le (hN : 0 < N) (hu : IsPeriodicSmooth u) :
    periodicL2Norm (u - fourierProj N u) ^ 2 ≤
      1 / (N : ℝ) ^ (2 * s) * periodicL2Norm (iteratedDeriv s u) ^ 2 := by
  refine periodicL2Norm_sq_le_of_modeCoeff (hu.sub (isTrigPoly_fourierProj N u).1)
    (hu.iteratedDeriv s) fun k i ↦ ?_
  rw [modeCoeff_sub hu.continuous (isTrigPoly_fourierProj N u).continuous,
    modeCoeff_fourierProj, norm_modeCoeff_iteratedDeriv_sq hu s k i]
  split_ifs with hk
  · rw [sub_self, norm_zero, zero_pow two_ne_zero]; positivity
  · rw [sub_zero, ← mul_assoc, one_div_mul_eq_div]
    have hN_pos : (0 : ℝ) < (N : ℝ) ^ (2 * s) := pow_pos (Nat.cast_pos.mpr hN) (2 * s)
    have hpow : (N : ℝ) ^ (2 * s) ≤ (k.natAbs : ℝ) ^ (2 * s) :=
      pow_le_pow_left₀ (Nat.cast_nonneg N) (Nat.cast_le.mpr (not_le.mp hk).le) (2 * s)
    have hdiv : 1 ≤ (k.natAbs : ℝ) ^ (2 * s) / (N : ℝ) ^ (2 * s) := by
      rw [le_div_iff₀ hN_pos, one_mul]; exact hpow
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hdiv (sq_nonneg ‖modeCoeff u k i‖)

/-- Spectral $L^2$ approximation bound in the periodic Sobolev $H^s$ norm for $N > 0$. -/
theorem periodicL2Norm_sub_fourierProj_sq_le_sobolev (hN : 0 < N) (hu : IsPeriodicSmooth u) :
    periodicL2Norm (u - fourierProj N u) ^ 2 ≤
      1 / (N : ℝ) ^ (2 * s) * periodicSobolevNorm s u ^ 2 := by
  refine (periodicL2Norm_sub_fourierProj_sq_le (s := s) hN hu).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sq_le_sq₀ (periodicL2Norm_nonneg _) (periodicSobolevNorm_nonneg s u) |>.mpr
    (periodicL2Norm_iteratedDeriv_le_periodicSobolevNorm le_rfl u)
end FourierProjection

end Papers.arxiv_2310_05342
