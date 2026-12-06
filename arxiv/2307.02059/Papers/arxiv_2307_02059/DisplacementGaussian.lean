module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fattah Sakuldee, Behnam Tonekaboni, "Noise
   Decoupling for State Transfer in Continuous Variable Systems", arXiv:2307.02059 (v1),
   https://arxiv.org/abs/2307.02059v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02059.DisplacementDecoupling
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Gaussian Displacement Covariance, Double-Integral Formulas, and CPP Extremes

Gaussian noise covariance matrices, double-integral filter representations, 2D Gaussian Fourier
inversion, and Compound Poisson Process (CPP) extreme regimes for `arXiv:2307.02059v1`
(Sec. 3.3, `main.tex:324–370`, Eqs. `(41)–(49)`):

* Alternating piecewise-constant filter kernel `altStepFn` (Eq. `(47)`), interval-integral sum
  representation `sum_altSign_intervalIntegral_eq`, and complex quadrature identities matching
  Eqs. `(44)–(46)` (`re_mul_re_eq_complex`, `im_mul_im_eq_complex`, `sym_re_im_eq_complex`).
* Second-moment matrix `dispCovMatrix`, positive semidefiniteness `posSemidef_dispCovMatrix`,
  covariance coincidence for mean-zero noise, and double-integral path covariance theorems
  `dispCovMatrix_path_00`, `dispCovMatrix_path_11`, `dispCovMatrix_path_01` (Eqs. `(43)–(46)`).
* Exact 2D Gaussian inverse Fourier transform `phaseFourierInv_gaussianMatrix` and total integral
  `2π` (`integral_gaussianMatrix_inv_eq_two_pi`), separating the filter `f_n` from the normalized
  probability density `(2π)⁻¹ f_n` (repaired Eq. `(48)`).
* Probabilistic derivations of both CPP extreme regimes (Eq. `(49)`): full jumps `N(|λ|) = n` via
  `iIndepFun` characteristic functions (`charFun_altSum_gaussianJumps`,
  `map_altSum_gaussianJumps`, `dispCovMatrix_altSum_gaussianJumps`,
  `cpp_extreme_full_jumps_filter`) and zero jumps `N(|λ|) = 0` (`cpp_extreme_zero_jumps_sum`,
  `cpp_extreme_zero_jumps_odd_filter`), plus a joint `Measure.pi` witness
  (`witness_iidGaussianJumps`) and `charFun_cpp_gaussianJumps`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2307_02059.altStepFn`, `sum_altSign_intervalIntegral_eq`
* `Papers.arxiv_2307_02059.dispCovMatrix`, `posSemidef_dispCovMatrix`
* `Papers.arxiv_2307_02059.dispCovMatrix_path_00`, `dispCovMatrix_path_11`,
  `dispCovMatrix_path_01`
* `Papers.arxiv_2307_02059.phaseFourierInv_gaussianMatrix`,
  `integral_gaussianMatrix_inv_eq_two_pi`
* `Papers.arxiv_2307_02059.cpp_extreme_full_jumps_filter`,
  `cpp_extreme_zero_jumps_odd_filter`, `witness_iidGaussianJumps`, `charFun_cpp_gaussianJumps`

## Source correspondence

* `sec:displacement-noise` (`main.tex:324–357`, Eqs. `(41)–(48)`): `altStepFn`,
  `sum_altSign_intervalIntegral_eq`, `re_mul_re_eq_complex`, `im_mul_im_eq_complex`,
  `sym_re_im_eq_complex`, `dispCovMatrix`, `posSemidef_dispCovMatrix`, `dispCovMatrix_path_00`,
  `dispCovMatrix_path_11`, `dispCovMatrix_path_01`, `phaseFourierInv_gaussianMatrix`,
  `integral_gaussianMatrix_inv_eq_two_pi`.
* `sec:displacement-noise` (`main.tex:360–370`, Eq. `(49)`): `charFun_altSum_gaussianJumps`,
  `map_altSum_gaussianJumps`, `dispCovMatrix_altSum_gaussianJumps`,
  `cpp_extreme_full_jumps_filter`, `cpp_extreme_zero_jumps_sum`,
  `cpp_extreme_zero_jumps_odd_filter`, `witness_iidGaussianJumps`, `charFun_cpp_gaussianJumps`.

## Formalization Notes

* Eq. `(42)` (`\label{eq:f_s-GausNoise-beta-Matrix}`, `main.tex:327`) defines
  `f_n(α₀) = 𝔉⁻¹[exp(-½ β₀ᵀ Σ_n β₀)]`, whose exact value (proved in
  `phaseFourierInv_gaussianMatrix`) is `(det Σ_n)^(-1/2) exp(-½ α₀ᵀ Σ_n⁻¹ α₀)` with total
  integral `2π` (`integral_gaussianMatrix_inv_eq_two_pi`), matching Eq. `(38)` and Eq. `(40)`.
  Eq. `(48)` (`\label{eq:f-Gauss-normal}`, `main.tex:356`), `main.tex:362`, and Eq. `(49)`
  (`main.tex:367`) include an extra `(2π)⁻¹` factor, which gives the normalized probability density
  `κ_n = (2π)⁻¹ f_n`.
-/

public section
noncomputable section

namespace Papers.arxiv_2307_02059

open MeasureTheory Filter Topology ContinuousLinearMap Matrix ProbabilityTheory TauCeti
open scoped ENNReal FourierTransform InnerProductSpace NNReal Real

/-! ### Gaussian covariance `Σ_n` and 2D Gaussian Fourier inversion (`main.tex:324–357`) -/

section GaussianCovariance

/-- Alternating piecewise-constant filter kernel `F_n(t)` on `(ℓ_0, ℓ_n]` taking value
`altSign k` (`-1` for even `k`, `+1` for odd `k`) on `(ℓ_k, ℓ_{k+1}]`
(Sec. 3.3, `main.tex:347–352`, Eq. `(47)`). -/
def altStepFn {n : ℕ} (ℓ : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin n, (Set.Ioc (ℓ k.castSucc) (ℓ k.succ)).indicator (fun _ ↦ altSign k.val) t

theorem altStepFn_def {n : ℕ} (ℓ : Fin (n + 1) → ℝ) (t : ℝ) :
    altStepFn ℓ t =
      ∑ k : Fin n, (Set.Ioc (ℓ k.castSucc) (ℓ k.succ)).indicator (fun _ ↦ altSign k.val) t :=
  altStepFn.eq_1 ℓ t

theorem altStepFn_eq_of_mem_Ioc {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    {k : Fin n} {t : ℝ} (ht : t ∈ Set.Ioc (ℓ k.castSucc) (ℓ k.succ)) :
    altStepFn ℓ t = altSign k.val := by
  rw [altStepFn_def, Finset.sum_eq_single k]
  · simp [Set.indicator_of_mem ht]
  · intro j _ hjk
    have hj_not : t ∉ Set.Ioc (ℓ j.castSucc) (ℓ j.succ) := by
      intro htj
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : ℓ j.succ ≤ ℓ k.castSucc := hℓ (Fin.succ_le_castSucc_iff.mpr hlt)
        linarith [ht.1, htj.2]
      · have hle : ℓ k.succ ≤ ℓ j.castSucc := hℓ (Fin.succ_le_castSucc_iff.mpr hgt)
        linarith [ht.2, htj.1]
    simp [Set.indicator_of_notMem hj_not]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Integral form of the alternating signed increment sum (`main.tex:339–343`, Eqs. `(44)–(46)`):
`∑ k, altSign k * ∫_{ℓ_k}^{ℓ_{k+1}} α = ∫_{ℓ_0}^{ℓ_n} F_n(t) α(t) dt`. -/
theorem sum_altSign_intervalIntegral_eq {n : ℕ} (α : ℝ → ℂ) {ℓ : Fin (n + 1) → ℝ}
    (hℓ : Monotone ℓ)
    (hint : ∀ k : Fin n, IntervalIntegrable α volume (ℓ k.castSucc) (ℓ k.succ)) :
    ∑ k : Fin n, (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α t =
      ∫ t in ℓ 0..ℓ (Fin.last n), (altStepFn ℓ t : ℂ) * α t := by
  have hpiece : ∀ k : Fin n,
      (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α t =
        ∫ t in ℓ k.castSucc..ℓ k.succ, (altStepFn ℓ t : ℂ) * α t := fun k ↦ by
    rw [← intervalIntegral.integral_const_mul]
    have hle : ℓ k.castSucc ≤ ℓ k.succ := hℓ (Fin.castSucc_le_succ k)
    rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [altStepFn_eq_of_mem_Ioc hℓ ht]
  have hint_step : ∀ k : Fin n,
      IntervalIntegrable (fun t ↦ (altStepFn ℓ t : ℂ) * α t) volume (ℓ k.castSucc) (ℓ k.succ) :=
    fun k ↦ by
      have hle : ℓ k.castSucc ≤ ℓ k.succ := hℓ (Fin.castSucc_le_succ k)
      have hconst := (hint k).const_mul (altSign k.val : ℂ)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle] at hconst ⊢
      refine hconst.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      rw [altStepFn_eq_of_mem_Ioc hℓ ht]
  let a : ℕ → ℝ := fun i ↦ if hi : i ≤ n then ℓ ⟨i, Nat.lt_succ_of_le hi⟩ else 0
  have ha0 : a 0 = ℓ 0 := by simp [a]
  have han : a n = ℓ (Fin.last n) := by simp [a]; rfl
  have hsum_range : ∑ k : Fin n,
      ∫ t in ℓ k.castSucc..ℓ k.succ, (altStepFn ℓ t : ℂ) * α t =
      ∑ k ∈ Finset.range n, ∫ t in a k..a (k + 1), (altStepFn ℓ t : ℂ) * α t := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_le : k.val ≤ n := k.isLt.le
    have hk1_le : k.val + 1 ≤ n := k.isLt
    have h1 : a k.val = ℓ k.castSucc := by simp [a, hk_le]; rfl
    have h2 : a (k.val + 1) = ℓ k.succ := by simp [a, hk1_le]; rfl
    rw [h1, h2]
  simp_rw [hpiece]
  rw [hsum_range, ← ha0, ← han]
  exact intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦ by
    have hk1 : k + 1 ≤ n := hk
    have h1 : a k = ℓ (Fin.castSucc ⟨k, hk⟩) := by simp [a, hk.le]
    have h2 : a (k + 1) = ℓ (Fin.succ ⟨k, hk⟩) := by simp [a, hk1]
    rw [h1, h2]
    exact hint_step ⟨k, hk⟩

/-- Complex-algebra identity matching `main.tex:339`, Eq. `(44)`:
`(1/4)(α α' + α* α' + α α'* + (α α')*) = Re(α) Re(α')`. -/
theorem re_mul_re_eq_complex (α α' : ℂ) :
    (4 : ℂ)⁻¹ * (α * α' + star α * α' + α * star α' + star (α * α')) =
      (α.re * α'.re : ℂ) := by
  apply Complex.ext <;> simp
  all_goals ring

/-- Complex-algebra identity matching `main.tex:341`, Eq. `(45)`:
`-(1/4)(α α' - α* α' - α α'* + (α α')*) = Im(α) Im(α')`. -/
theorem im_mul_im_eq_complex (α α' : ℂ) :
    -(4 : ℂ)⁻¹ * (α * α' - star α * α' - α * star α' + star (α * α')) =
      (α.im * α'.im : ℂ) := by
  apply Complex.ext <;> simp
  ring

/-- Complex-algebra identity matching `main.tex:343`, Eq. `(46)`:
`-(i/4)(α α' - (α α')*) = (1/2)(Re(α) Im(α') + Im(α) Re(α'))`. -/
theorem sym_re_im_eq_complex (α α' : ℂ) :
    -(Complex.I / 4) * (α * α' - star (α * α')) =
      (2⁻¹ * (α.re * α'.im + α.im * α'.re) : ℂ) := by
  apply Complex.ext <;> simp
  ring

/-- 2×2 second-moment / displacement covariance matrix `Σ = ![![𝔼[X₁²], 𝔼[X₁X₂]], ![𝔼[X₁X₂],
𝔼[X₂²]]]` (`main.tex:335`, Eq. `(43)`). -/
def dispCovMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ![![∫ ω, (X ω).1 * (X ω).1 ∂μ, ∫ ω, (X ω).1 * (X ω).2 ∂μ],
    ![∫ ω, (X ω).1 * (X ω).2 ∂μ, ∫ ω, (X ω).2 * (X ω).2 ∂μ]]

theorem dispCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    dispCovMatrix μ X =
      ![![∫ ω, (X ω).1 * (X ω).1 ∂μ, ∫ ω, (X ω).1 * (X ω).2 ∂μ],
        ![∫ ω, (X ω).1 * (X ω).2 ∂μ, ∫ ω, (X ω).2 * (X ω).2 ∂μ]] :=
  dispCovMatrix.eq_1 μ X

@[simp]
theorem dispCovMatrix_apply_00 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    dispCovMatrix μ X 0 0 = ∫ ω, (X ω).1 * (X ω).1 ∂μ := by rw [dispCovMatrix_def]; rfl

@[simp]
theorem dispCovMatrix_apply_01 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    dispCovMatrix μ X 0 1 = ∫ ω, (X ω).1 * (X ω).2 ∂μ := by rw [dispCovMatrix_def]; rfl

@[simp]
theorem dispCovMatrix_apply_10 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    dispCovMatrix μ X 1 0 = ∫ ω, (X ω).1 * (X ω).2 ∂μ := by rw [dispCovMatrix_def]; rfl

@[simp]
theorem dispCovMatrix_apply_11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ × ℝ) :
    dispCovMatrix μ X 1 1 = ∫ ω, (X ω).2 * (X ω).2 ∂μ := by rw [dispCovMatrix_def]; rfl

/-- `dispCovMatrix μ X` is always positive semidefinite for any second-moment integrable `X`. -/
theorem posSemidef_dispCovMatrix {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ × ℝ)
    (h11 : Integrable (fun ω ↦ (X ω).1 * (X ω).1) μ)
    (h12 : Integrable (fun ω ↦ (X ω).1 * (X ω).2) μ)
    (h22 : Integrable (fun ω ↦ (X ω).2 * (X ω).2) μ) :
    (dispCovMatrix μ X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hquad : star v ⬝ᵥ (dispCovMatrix μ X *ᵥ v) =
        ∫ ω, (v 0 * (X ω).1 + v 1 * (X ω).2) ^ 2 ∂μ := by
      have hexp : ∀ ω : Ω, (v 0 * (X ω).1 + v 1 * (X ω).2) ^ 2 =
          (v 0 * v 0) * ((X ω).1 * (X ω).1) + (2 * v 0 * v 1) * ((X ω).1 * (X ω).2) +
            (v 1 * v 1) * ((X ω).2 * (X ω).2) := fun ω ↦ by ring
      simp_rw [hexp]
      have hint1 : Integrable (fun ω ↦
          (v 0 * v 0) * ((X ω).1 * (X ω).1) + (2 * v 0 * v 1) * ((X ω).1 * (X ω).2)) μ :=
        (h11.const_mul _).add (h12.const_mul _)
      rw [integral_add hint1 (h22.const_mul _),
        integral_add (h11.const_mul _) (h12.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
        dispCovMatrix_apply_00, dispCovMatrix_apply_01, dispCovMatrix_apply_10,
        dispCovMatrix_apply_11]
      ring
    rw [hquad]
    exact integral_nonneg fun ω ↦ sq_nonneg _

/-- For balanced (zero-mean) square-integrable noise, `dispCovMatrix` coincides entrywise with
`ProbabilityTheory.covariance`. -/
theorem dispCovMatrix_eq_covariance_of_mean_zero {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → ℝ × ℝ)
    (h1 : MemLp (fun ω ↦ (X ω).1) 2 μ) (h2 : MemLp (fun ω ↦ (X ω).2) 2 μ)
    (hm1 : μ[fun ω ↦ (X ω).1] = 0) (hm2 : μ[fun ω ↦ (X ω).2] = 0) :
    dispCovMatrix μ X =
      ![![cov[fun ω ↦ (X ω).1, fun ω ↦ (X ω).1; μ],
          cov[fun ω ↦ (X ω).1, fun ω ↦ (X ω).2; μ]],
        ![cov[fun ω ↦ (X ω).1, fun ω ↦ (X ω).2; μ],
          cov[fun ω ↦ (X ω).2, fun ω ↦ (X ω).2; μ]]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [covariance_eq_sub, h1, h2, hm1, hm2]

private lemma posDef_finTwo_entries {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    0 < S 0 0 ∧ 0 < S 1 1 ∧ S 1 0 = S 0 1 ∧ 0 < S.det := by
  have hsym : S 1 0 = S 0 1 := by
    have h := congrFun (congrFun hS.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have h00 : 0 < S 0 0 := by
    have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos hv
  have h11 : 0 < S 1 1 := by
    have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hS.dotProduct_mulVec_pos hv
  exact ⟨h00, h11, hsym, hS.det_pos⟩

private lemma inv_finTwo (S : Matrix (Fin 2) (Fin 2) ℝ) :
    S⁻¹ = (S.det)⁻¹ • ![![S 1 1, -S 0 1], ![-S 1 0, S 0 0]] := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv]
  rfl

/-- Exact 2D Gaussian inverse Fourier transform (`main.tex:327, 356`, Eq. `(42)` to repaired
Eq. `(48)`, retaining the exact `2π` normalization matching Eqs. `(38)` and `(40)`): for any 2×2
positive-definite matrix `S`,
`𝔉⁻¹[q ↦ exp(-½ qᵀ S q)](x₀, p₀) = (det S)^(-1/2) exp(-½ (x₀, p₀)ᵀ S⁻¹ (x₀, p₀))`. -/
theorem phaseFourierInv_gaussianMatrix {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (x₀ p₀ : ℝ) :
    phaseFourierInv
        (fun q ↦ Complex.exp
          (-((q.1 * (S *ᵥ ![q.1, q.2]) 0 + q.2 * (S *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)))
        x₀ p₀ =
      ((Real.sqrt S.det : ℝ) : ℂ)⁻¹ *
        Complex.exp
          (-((x₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 0 + p₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 1) / 2 : ℝ)) := by
  obtain ⟨hA_pos, _, hsym, hD_pos⟩ := posDef_finTwo_entries hS
  set A : ℝ := S 0 0
  set B : ℝ := S 1 1
  set C : ℝ := S 0 1
  set D : ℝ := S.det
  have hD_eq : D = A * B - C ^ 2 := by
    rw [show D = S.det from rfl, Matrix.det_fin_two, hsym]; ring
  let F : ℝ × ℝ → ℂ := fun q ↦
    Complex.exp (-Complex.I * ((x₀ * q.1 + p₀ * q.2 : ℝ) : ℂ)) *
      Complex.exp (-((q.1 * (S *ᵥ ![q.1, q.2]) 0 + q.2 * (S *ᵥ ![q.1, q.2]) 1) / 2 : ℝ))
  have hF_u : ∀ v : ℝ, (fun u : ℝ ↦ F (u, v)) = fun u : ℝ ↦
      Complex.exp ((-(A / 2 : ℝ) : ℂ) * (u : ℂ) ^ 2 +
        (-Complex.I * (x₀ : ℂ) - (C : ℂ) * (v : ℂ)) * (u : ℂ) +
        ((-(B / 2 : ℝ) : ℂ) * (v : ℂ) ^ 2 - Complex.I * (p₀ : ℂ) * (v : ℂ))) := fun v ↦
    funext fun u ↦ by
      simp only [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsym]
      rw [← Complex.exp_add]
      congr 1
      change -Complex.I * ((x₀ * u + p₀ * v : ℝ) : ℂ) +
        (-(((u * (A * u + C * v) + v * (C * u + B * v)) / 2 : ℝ) : ℂ)) = _
      push_cast; ring
  have hF_norm : ∀ u v : ℝ, ‖F (u, v)‖ =
      Real.exp (-(A / 2) * (u + C / A * v) ^ 2) *
        Real.exp (-(D / (2 * A)) * v ^ 2) := fun u v ↦ by
    simp only [F, norm_mul, Complex.norm_exp]
    have hre1 : (-Complex.I * ((x₀ * u + p₀ * v : ℝ) : ℂ)).re = 0 := by simp
    have hre2 : (-((u * (S *ᵥ ![u, v]) 0 + v * (S *ᵥ ![u, v]) 1) / 2 : ℝ) : ℂ).re =
        -((u * (A * u + C * v) + v * (C * u + B * v)) / 2) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hsym, A, B, C]
    rw [hre1, Real.exp_zero, one_mul, hre2, ← Real.exp_add]
    congr 1; rw [hD_eq]; field_simp [hA_pos.ne']; ring
  have hF_cont : Continuous F := by
    refine Continuous.mul ?_ (Complex.continuous_exp.comp (Continuous.neg ?_))
    · exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd))))
    · refine Complex.continuous_ofReal.comp ?_
      have hm0 : Continuous (fun q : ℝ × ℝ ↦ (S *ᵥ ![q.1, q.2]) 0) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
      have hm1 : Continuous (fun q : ℝ × ℝ ↦ (S *ᵥ ![q.1, q.2]) 1) := by
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; fun_prop
      exact ((continuous_fst.mul hm0).add (continuous_snd.mul hm1)).div_const 2
  have hF_int_u : ∀ v : ℝ, Integrable (fun u ↦ F (u, v)) volume := fun v ↦ by
    rw [hF_u v]
    exact integrable_cexp_quadratic' (b := (-(A / 2 : ℝ) : ℂ)) (by simp [hA_pos]) _ _
  have hF_norm_int_v : Integrable (fun v : ℝ ↦ ∫ u : ℝ, ‖F (u, v)‖) volume := by
    have hnorm_u : ∀ v : ℝ, ∫ u : ℝ, ‖F (u, v)‖ =
        Real.sqrt (Real.pi / (A / 2)) * Real.exp (-(D / (2 * A)) * v ^ 2) := fun v ↦ by
      simp_rw [hF_norm]
      rw [integral_mul_const, integral_add_right_eq_self (fun u ↦ Real.exp (-(A / 2) * u ^ 2)),
        integral_gaussian]
    simp_rw [hnorm_u]
    exact (integrable_exp_neg_mul_sq (div_pos hD_pos (mul_pos two_pos hA_pos))).const_mul _
  have hF_prod_int : Integrable F (volume.prod volume) :=
    (integrable_prod_iff' hF_cont.aestronglyMeasurable).2
      ⟨ae_of_all volume fun v ↦ hF_int_u v, hF_norm_int_v⟩
  have hswap : ∫ q : ℝ × ℝ, F q = ∫ v : ℝ, ∫ u : ℝ, F (u, v) := by
    rw [← integral_prod_symm (fun q : ℝ × ℝ ↦ F q) hF_prod_int]; rfl
  have hint_u : ∀ v : ℝ, ∫ u : ℝ, F (u, v) =
      ((Real.pi / (A / 2) : ℂ) ^ (1 / 2 : ℂ)) *
        Complex.exp ((-(D / (2 * A) : ℝ) : ℂ) * (v : ℂ) ^ 2 +
          (Complex.I * ((C / A * x₀ - p₀ : ℝ) : ℂ)) * (v : ℂ) +
          (-(x₀ ^ 2 / (2 * A) : ℝ) : ℂ)) := fun v ↦ by
    rw [hF_u v, integral_cexp_quadratic (b := (-(A / 2 : ℝ) : ℂ)) (by simp [hA_pos])]
    congr 1
    · congr 1; simp
    · congr 1
      have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
      have hDc : (D : ℂ) = (A : ℂ) * B - C ^ 2 := by exact_mod_cast hD_eq
      push_cast; rw [hDc]; field_simp [hAc]; ring_nf; simp only [Complex.I_sq]; ring
  rw [phaseFourierInv_def]
  change ((2 * Real.pi : ℂ)⁻¹) * ∫ q : ℝ × ℝ, F q = _
  rw [hswap]
  simp_rw [hint_u]
  have hb2 : (-(D / (2 * A) : ℝ) : ℂ).re < 0 := by
    rw [Complex.neg_re, Complex.ofReal_re, neg_lt_zero]
    exact div_pos hD_pos (mul_pos two_pos hA_pos)
  rw [integral_const_mul, integral_cexp_quadratic hb2]
  have hpre : ((2 * Real.pi : ℂ)⁻¹) *
      (((Real.pi / (A / 2) : ℂ) ^ (1 / 2 : ℂ)) *
        ((Real.pi / -(-(D / (2 * A) : ℝ) : ℂ)) ^ (1 / 2 : ℂ))) =
      ((Real.sqrt D : ℝ) : ℂ)⁻¹ := by
    have hc1 : (Real.pi / (A / 2) : ℂ) = ((2 * Real.pi / A : ℝ) : ℂ) := by push_cast; ring
    have hc2 : (Real.pi / -(-(D / (2 * A) : ℝ) : ℂ)) = ((2 * Real.pi * A / D : ℝ) : ℂ) := by
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hA_pos.ne', Complex.ofReal_ne_zero.mpr hD_pos.ne']
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hc1, hc2, hhalf,
      ← Complex.ofReal_cpow (div_pos (mul_pos two_pos Real.pi_pos) hA_pos).le,
      ← Complex.ofReal_cpow (div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hA_pos) hD_pos).le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hreal : (2 * Real.pi)⁻¹ *
        (Real.sqrt (2 * Real.pi / A) * Real.sqrt (2 * Real.pi * A / D)) = (Real.sqrt D)⁻¹ := by
      rw [← Real.sqrt_mul (div_pos (mul_pos two_pos Real.pi_pos) hA_pos).le]
      have hprod : (2 * Real.pi / A) * (2 * Real.pi * A / D) = (2 * Real.pi) ^ 2 / D := by
        field_simp [hA_pos.ne', hD_pos.ne']
      rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_pos two_pos Real.pi_pos).le]
      field_simp [Real.pi_ne_zero, (Real.sqrt_pos.2 hD_pos).ne']
    exact_mod_cast hreal
  have hexp_fin : (-(x₀ ^ 2 / (2 * A) : ℝ) : ℂ) -
      (Complex.I * ((C / A * x₀ - p₀ : ℝ) : ℂ)) ^ 2 / (4 * (-(D / (2 * A) : ℝ) : ℂ)) =
      (-((x₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 0 + p₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 1) / 2 : ℝ) : ℂ) := by
    rw [inv_finTwo S]
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
    rw [show S 1 1 = B from rfl, show S 0 1 = C from rfl, show S 0 0 = A from rfl,
      show S.det = D from rfl]
    have hAc : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_pos.ne'
    have hBc : (B : ℂ) = (D + C ^ 2) / A := by
      have hB_eq : B = (D + C ^ 2) / A := by rw [hD_eq]; field_simp [hA_pos.ne']; ring
      exact_mod_cast hB_eq
    push_cast; rw [hBc]; field_simp [hAc, hDc]; simp only [Complex.I_sq]; ring
  rw [← mul_assoc _ _ (Complex.exp _), ← mul_assoc ((2 * Real.pi : ℂ)⁻¹), hpre, hexp_fin]

/-- Total integral of the unnormalized Gaussian filter `(det S)^(-1/2) exp(-½ qᵀ S⁻¹ q)` over
`ℝ²` equals `2π`, so dividing by `2π` gives a probability density (`main.tex:356`, Eq. `(48)`). -/
theorem integral_gaussianMatrix_inv_eq_two_pi {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    ∫ q : ℝ × ℝ,
        ((Real.sqrt S.det : ℝ) : ℂ)⁻¹ *
          Complex.exp
            (-((q.1 * (S⁻¹ *ᵥ ![q.1, q.2]) 0 + q.2 * (S⁻¹ *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)) =
      (2 * Real.pi : ℂ) := by
  have hpf := phaseFourierInv_gaussianMatrix hS.inv 0 0
  have h0 : phaseFourierInv
      (fun q ↦ Complex.exp
        (-((q.1 * (S⁻¹ *ᵥ ![q.1, q.2]) 0 + q.2 * (S⁻¹ *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)))
      0 0 = ((Real.sqrt S.det : ℝ) : ℂ) := by
    rw [hpf, Matrix.det_nonsing_inv S, Ring.inverse_eq_inv, Real.sqrt_inv]
    simp [Complex.ofReal_inv]
  rw [phaseFourierInv_def] at h0
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsq_ne : (Real.sqrt S.det : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hS.det_pos).ne'
  have hint : ∫ q : ℝ × ℝ, Complex.exp
      (-((q.1 * (S⁻¹ *ᵥ ![q.1, q.2]) 0 + q.2 * (S⁻¹ *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)) =
      (2 * Real.pi : ℂ) * (Real.sqrt S.det : ℂ) := by
    have h0' : ((2 * Real.pi : ℂ)⁻¹) * ∫ q : ℝ × ℝ, Complex.exp
        (-((q.1 * (S⁻¹ *ᵥ ![q.1, q.2]) 0 + q.2 * (S⁻¹ *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)) =
        (Real.sqrt S.det : ℂ) := by
      simpa using h0
    rw [← mul_inv_cancel_left₀ h2pi_ne (∫ q : ℝ × ℝ, _), h0']
  rw [integral_const_mul, hint, mul_left_comm, inv_mul_cancel₀ hsq_ne, mul_one]

/-- Link between `ProbabilityTheory.charFun (multivariateGaussian 0 S)` on
`EuclideanSpace ℝ (Fin 2)` and the quadratic Gaussian exponent in
`phaseFourierInv_gaussianMatrix`. -/
theorem charFun_multivariateGaussian_phaseCoord {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (q : ℝ × ℝ) :
    charFun (multivariateGaussian 0 S) (WithLp.toLp 2 ![q.1, q.2]) =
      Complex.exp (-((q.1 * (S *ᵥ ![q.1, q.2]) 0 + q.2 * (S *ᵥ ![q.1, q.2]) 1) / 2 : ℝ)) := by
  rw [charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  push_cast
  ring

/-- Scalar multiple `c • 1` of the 2×2 identity matrix is positive definite for `0 < c`. -/
theorem posDef_smul_one_finTwo {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hsum : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      apply hv; ext i; fin_cases i <;> assumption
    have hval : star v ⬝ᵥ ((c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ v) =
        c * (v 0 ^ 2 + v 1 ^ 2) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hval]
    exact mul_pos hc hsum

/-- Isotropic 2D Gaussian inverse Fourier transform for `S = c • 1`. -/
theorem phaseFourierInv_gaussianMatrix_iso {c : ℝ} (hc : 0 < c) (x₀ p₀ : ℝ) :
    phaseFourierInv (fun q ↦ Complex.exp (-((q.1 ^ 2 + q.2 ^ 2) * c / 2 : ℝ))) x₀ p₀ =
      ((c : ℝ) : ℂ)⁻¹ * Complex.exp (-((x₀ ^ 2 + p₀ ^ 2) / (2 * c) : ℝ)) := by
  let S : Matrix (Fin 2) (Fin 2) ℝ := c • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hS : S.PosDef := posDef_smul_one_finTwo hc
  have hmat : ∀ q : ℝ × ℝ, q.1 * (S *ᵥ ![q.1, q.2]) 0 + q.2 * (S *ᵥ ![q.1, q.2]) 1 =
      (q.1 ^ 2 + q.2 ^ 2) * c := fun q ↦ by
    simp only [S, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hd : S.det = c ^ 2 := by simp [S, sq]
  have hdet : Real.sqrt S.det = c := by rw [hd, Real.sqrt_sq hc.le]
  have hinv : S⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [inv_finTwo S]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [S, hd] <;> field_simp [hc.ne']
  have hquad_inv : x₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 0 + p₀ * (S⁻¹ *ᵥ ![x₀, p₀]) 1 =
      (x₀ ^ 2 + p₀ ^ 2) / c := by
    rw [hinv]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hc.ne']
  have h := phaseFourierInv_gaussianMatrix hS x₀ p₀
  simp_rw [hmat] at h
  rw [h, hdet, hquad_inv]
  congr 2; push_cast; ring

end GaussianCovariance

/-! ### Double-integral path covariance formulas (`main.tex:339–344`, Eqs. `(44)–(46)`) -/

section DoubleIntegralCovariance

private lemma intervalIntegrable_dispPath_gauss (α : ℝ → ℂ) {n : ℕ} (ℓ : Fin (n + 1) → ℝ)
    (hint : ∀ k : Fin n, IntervalIntegrable α volume (ℓ k.castSucc) (ℓ k.succ)) :
    IntervalIntegrable α volume (ℓ 0) (ℓ (Fin.last n)) := by
  induction n with
  | zero => exact IntervalIntegrable.refl
  | succ m ih =>
    have h0 : (Fin.castSucc (0 : Fin (m + 1)) : Fin (m + 2)) = 0 := rfl
    have hprev : IntervalIntegrable α volume (ℓ 0) (ℓ (Fin.last m).castSucc) := by
      rw [← h0]
      exact ih (fun k ↦ ℓ k.castSucc) fun k ↦ by
        rw [← Fin.succ_castSucc]
        exact hint k.castSucc
    exact hprev.trans (hint (Fin.last m))

private lemma abs_altStepFn_le_one {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ) (t : ℝ) :
    |altStepFn ℓ t| ≤ 1 := by
  by_cases hmem : ∃ k : Fin n, t ∈ Set.Ioc (ℓ k.castSucc) (ℓ k.succ)
  · obtain ⟨k, hk⟩ := hmem
    rw [altStepFn_eq_of_mem_Ioc hℓ hk, altSign_def, abs_pow, abs_neg, abs_one, one_pow]
  · push Not at hmem
    rw [altStepFn_def]
    simp only [Set.indicator_of_notMem (hmem _), Finset.sum_const_zero, abs_zero, zero_le_one]

private lemma measurable_altStepFn {n : ℕ} (ℓ : Fin (n + 1) → ℝ) : Measurable (altStepFn ℓ) := by
  unfold altStepFn
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact measurable_const.indicator measurableSet_Ioc

private lemma quasiMeasurePreserving_id_fst {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (ν : Measure α) [IsFiniteMeasure ν] :
    QuasiMeasurePreserving (fun p : Ω × α × α ↦ (p.1, p.2.1)) (μ.prod (ν.prod ν)) (μ.prod ν) :=
  (QuasiMeasurePreserving.id μ).prodMap Measure.quasiMeasurePreserving_fst

private lemma quasiMeasurePreserving_id_snd {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (μ : Measure Ω) (ν : Measure α) [IsFiniteMeasure ν] :
    QuasiMeasurePreserving (fun p : Ω × α × α ↦ (p.1, p.2.2)) (μ.prod (ν.prod ν)) (μ.prod ν) :=
  (QuasiMeasurePreserving.id μ).prodMap Measure.quasiMeasurePreserving_snd

private lemma integrable_triple_norm {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    {α : Ω → ℝ → ℂ} (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    let ν : Measure ℝ := volume.restrict I
    Integrable (fun p : Ω × ℝ × ℝ ↦ ‖α p.1 p.2.1‖ * ‖α p.1 p.2.2‖) (μ.prod (ν.prod ν)) := by
  intro I ν
  have _instFin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hα_nu : AEStronglyMeasurable (Function.uncurry α) (μ.prod ν) :=
    hmeas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  have hm1 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ ‖α p.1 p.2.1‖) (μ.prod (ν.prod ν)) :=
    hα_nu.norm.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_fst μ ν)
  have hm2 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ ‖α p.1 p.2.2‖) (μ.prod (ν.prod ν)) :=
    hα_nu.norm.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_snd μ ν)
  refine (integrable_prod_iff (hm1.mul hm2)).mpr ⟨?_, ?_⟩
  · refine ae_of_all μ fun ω ↦ ?_
    have hint_I : Integrable (α ω) ν := by
      have hi := intervalIntegrable_dispPath_gauss (α ω) ℓ (hint ω)
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (hℓ (Fin.zero_le _))).mp hi
    exact hint_I.norm.mul_prod hint_I.norm
  · have heq : (fun ω ↦ ∫ q : ℝ × ℝ, ‖‖α ω q.1‖ * ‖α ω q.2‖‖ ∂(ν.prod ν)) =
        fun ω ↦ (∫ t in I, ‖α ω t‖) ^ 2 := by
      funext ω
      have hpos : ∀ q : ℝ × ℝ, ‖‖α ω q.1‖ * ‖α ω q.2‖‖ = ‖α ω q.1‖ * ‖α ω q.2‖ := fun q ↦
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      simp_rw [hpos]
      rw [integral_prod_mul (μ := ν) (ν := ν) (fun t ↦ ‖α ω t‖) (fun t ↦ ‖α ω t‖), ← sq]
    change Integrable (fun ω ↦ ∫ q : ℝ × ℝ, ‖‖α ω q.1‖ * ‖α ω q.2‖‖ ∂(ν.prod ν)) μ
    rw [heq]; exact hmem.integrable_sq

private lemma path_doubleIntegral_real {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    {α : Ω → ℝ → ℂ} (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ)
    (f₁ f₂ : Ω → ℝ → ℝ)
    (hmf₁ : AEStronglyMeasurable (Function.uncurry f₁)
      (μ.prod (volume.restrict (Set.Ioc (ℓ 0) (ℓ (Fin.last n))))))
    (hmf₂ : AEStronglyMeasurable (Function.uncurry f₂)
      (μ.prod (volume.restrict (Set.Ioc (ℓ 0) (ℓ (Fin.last n))))))
    (hb₁ : ∀ ω t, |f₁ ω t| ≤ ‖α ω t‖) (hb₂ : ∀ ω t, |f₂ ω t| ≤ ‖α ω t‖) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    ∫ ω, (∫ t in I, altStepFn ℓ t * f₁ ω t) * (∫ t' in I, altStepFn ℓ t' * f₂ ω t') ∂μ =
      ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' * ∫ ω, f₁ ω t * f₂ ω t' ∂μ := by
  intro I
  let ν : Measure ℝ := volume.restrict I
  have _instFin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let G : Ω × ℝ × ℝ → ℝ :=
    fun p ↦ (altStepFn ℓ p.2.1 * altStepFn ℓ p.2.2) * (f₁ p.1 p.2.1 * f₂ p.1 p.2.2)
  have hH_int := integrable_triple_norm μ hℓ hmeas hint hmem
  have hm_step1 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ altStepFn ℓ p.2.1)
      (μ.prod (ν.prod ν)) :=
    ((measurable_altStepFn ℓ).comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
  have hm_step2 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ altStepFn ℓ p.2.2)
      (μ.prod (ν.prod ν)) :=
    ((measurable_altStepFn ℓ).comp (measurable_snd.comp measurable_snd)).aestronglyMeasurable
  have hm_f1 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ f₁ p.1 p.2.1) (μ.prod (ν.prod ν)) :=
    hmf₁.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_fst μ ν)
  have hm_f2 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ f₂ p.1 p.2.2) (μ.prod (ν.prod ν)) :=
    hmf₂.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_snd μ ν)
  have hG_meas : AEStronglyMeasurable G (μ.prod (ν.prod ν)) :=
    (hm_step1.mul hm_step2).mul (hm_f1.mul hm_f2)
  have hG_int : Integrable G (μ.prod (ν.prod ν)) := by
    refine hH_int.mono' hG_meas (ae_of_all _ fun p ↦ ?_)
    dsimp only [G]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul (abs_altStepFn_le_one hℓ p.2.1) (abs_altStepFn_le_one hℓ p.2.2)
      (abs_nonneg _) zero_le_one)
      (mul_le_mul (hb₁ p.1 p.2.1) (hb₂ p.1 p.2.2) (abs_nonneg _) (norm_nonneg _))
      (by positivity) (by positivity)).trans_eq (by ring)
  have hL : ∫ ω, (∫ t in I, altStepFn ℓ t * f₁ ω t) *
      (∫ t' in I, altStepFn ℓ t' * f₂ ω t') ∂μ =
      ∫ ω, ∫ q : ℝ × ℝ, G (ω, q) ∂(ν.prod ν) ∂μ := by
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    have heq : (fun q : ℝ × ℝ ↦ G (ω, q)) =
        fun q : ℝ × ℝ ↦ (altStepFn ℓ q.1 * f₁ ω q.1) * (altStepFn ℓ q.2 * f₂ ω q.2) := by
      funext q; dsimp only [G]; ring
    change (∫ t in I, altStepFn ℓ t * f₁ ω t) * (∫ t' in I, altStepFn ℓ t' * f₂ ω t') =
        ∫ q : ℝ × ℝ, G (ω, q) ∂(ν.prod ν)
    rw [heq, integral_prod_mul (μ := ν) (ν := ν)
      (fun t ↦ altStepFn ℓ t * f₁ ω t) (fun t' ↦ altStepFn ℓ t' * f₂ ω t')]
  rw [hL, ← integral_prod G hG_int, integral_prod_symm G hG_int]
  have hswap_inner : ∫ q : ℝ × ℝ, ∫ ω, G (ω, q) ∂μ ∂(ν.prod ν) =
      ∫ q : ℝ × ℝ, altStepFn ℓ q.1 * altStepFn ℓ q.2 * ∫ ω, f₁ ω q.1 * f₂ ω q.2 ∂μ ∂(ν.prod ν) :=
    integral_congr_ae (ae_of_all (ν.prod ν) fun q ↦ by simp only [G, integral_const_mul])
  rw [hswap_inner]
  have hq_int : Integrable
      (fun q : ℝ × ℝ ↦ altStepFn ℓ q.1 * altStepFn ℓ q.2 * ∫ ω, f₁ ω q.1 * f₂ ω q.2 ∂μ)
      (ν.prod ν) :=
    hG_int.integral_prod_right.congr (ae_of_all (ν.prod ν) fun q ↦ by
      simp only [G, integral_const_mul])
  exact integral_prod _ hq_int

private lemma altSum_re_im_eq {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    {α : ℝ → ℂ} (hint : ∀ k : Fin n, IntervalIntegrable α volume (ℓ k.castSucc) (ℓ k.succ)) :
    let S : ℂ := ∑ k : Fin n, (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α t
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    S.re = ∫ t in I, altStepFn ℓ t * (α t).re ∧
      S.im = ∫ t in I, altStepFn ℓ t * (α t).im := by
  intro S I
  have hS_eq : S = ∫ t in I, (altStepFn ℓ t : ℂ) * α t := by
    dsimp only [S]
    rw [sum_altSign_intervalIntegral_eq α hℓ hint,
      intervalIntegral.integral_of_le (hℓ (Fin.zero_le (Fin.last n)))]
  have hint_I : Integrable (fun t ↦ (altStepFn ℓ t : ℂ) * α t) (volume.restrict I) := by
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (hℓ (Fin.zero_le (Fin.last n)))).mp (intervalIntegrable_dispPath_gauss α ℓ hint)
    refine hi.bdd_mul (c := (1 : ℝ)) ((Complex.continuous_ofReal.measurable.comp
      (measurable_altStepFn ℓ)).aestronglyMeasurable) (ae_of_all _ fun t ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_altStepFn_le_one hℓ t
  have hre : S.re = ∫ t in I, altStepFn ℓ t * (α t).re := by
    rw [hS_eq, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_I]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Complex.reCLM_apply])
  have him : S.im = ∫ t in I, altStepFn ℓ t * (α t).im := by
    rw [hS_eq, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_I]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp [Complex.imCLM_apply])
  exact ⟨hre, him⟩

private lemma integrable_path_inner_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    {α : Ω → ℝ → ℂ} (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ)
    (f₁ f₂ : Ω → ℝ → ℝ)
    (hmf₁ : AEStronglyMeasurable (Function.uncurry f₁)
      (μ.prod (volume.restrict (Set.Ioc (ℓ 0) (ℓ (Fin.last n))))))
    (hmf₂ : AEStronglyMeasurable (Function.uncurry f₂)
      (μ.prod (volume.restrict (Set.Ioc (ℓ 0) (ℓ (Fin.last n))))))
    (hb₁ : ∀ ω t, |f₁ ω t| ≤ ‖α ω t‖) (hb₂ : ∀ ω t, |f₂ ω t| ≤ ‖α ω t‖) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    let ν : Measure ℝ := volume.restrict I
    Integrable (fun q : ℝ × ℝ ↦
        altStepFn ℓ q.1 * altStepFn ℓ q.2 * ∫ ω, f₁ ω q.1 * f₂ ω q.2 ∂μ) (ν.prod ν) ∧
      ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν), Integrable (fun ω ↦ f₁ ω q.1 * f₂ ω q.2) μ := by
  intro I ν
  have _instFin : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hH := integrable_triple_norm μ hℓ hmeas hint hmem
  have hpair_ae : ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν),
      Integrable (fun ω ↦ ‖α ω q.1‖ * ‖α ω q.2‖) μ :=
    (integrable_prod_iff' hH.aestronglyMeasurable).mp hH |>.1
  have hf1 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ f₁ p.1 p.2.1) (μ.prod (ν.prod ν)) :=
    hmf₁.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_fst μ ν)
  have hf2 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ f₂ p.1 p.2.2) (μ.prod (ν.prod ν)) :=
    hmf₂.comp_quasiMeasurePreserving (quasiMeasurePreserving_id_snd μ ν)
  have hm_prod : AEStronglyMeasurable (fun p : (ℝ × ℝ) × Ω ↦ f₁ p.2 p.1.1 * f₂ p.2 p.1.2)
      ((ν.prod ν).prod μ) := by
    have hf12 : AEStronglyMeasurable (fun p : Ω × ℝ × ℝ ↦ f₁ p.1 p.2.1 * f₂ p.1 p.2.2)
        (μ.prod (ν.prod ν)) := hf1.mul hf2
    exact hf12.prod_swap
  have hm_ω_ae : ∀ᵐ q : ℝ × ℝ ∂(ν.prod ν), AEStronglyMeasurable (fun ω ↦ f₁ ω q.1 * f₂ ω q.2) μ :=
    hm_prod.prodMk_left
  have hm1 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ altStepFn ℓ q.1) (ν.prod ν) :=
    ((measurable_altStepFn ℓ).comp measurable_fst).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ altStepFn ℓ q.2) (ν.prod ν) :=
    ((measurable_altStepFn ℓ).comp measurable_snd).aestronglyMeasurable
  have hm3 : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ ∫ ω, f₁ ω q.1 * f₂ ω q.2 ∂μ) (ν.prod ν) :=
    hm_prod.integral_prod_right'
  refine ⟨hH.integral_prod_right.mono' ((hm1.mul hm2).mul hm3) ?_, ?_⟩
  · filter_upwards [hpair_ae] with q hq
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |altStepFn ℓ q.1| * |altStepFn ℓ q.2| * |∫ ω, f₁ ω q.1 * f₂ ω q.2 ∂μ|
        ≤ 1 * 1 * ∫ ω, ‖f₁ ω q.1 * f₂ ω q.2‖ ∂μ := by
          gcongr
          · exact abs_altStepFn_le_one hℓ q.1
          · exact abs_altStepFn_le_one hℓ q.2
          · exact (Real.norm_eq_abs _).symm.le.trans (norm_integral_le_integral_norm _)
      _ ≤ ∫ ω, ‖α ω q.1‖ * ‖α ω q.2‖ ∂μ := by
          rw [one_mul, one_mul]
          refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ norm_nonneg _) hq
            (ae_of_all _ fun ω ↦ ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul (hb₁ ω q.1) (hb₂ ω q.2) (abs_nonneg _) (norm_nonneg _)
  · filter_upwards [hm_ω_ae, hpair_ae] with q hmq hq
    refine hq.mono' hmq (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hb₁ ω q.1) (hb₂ ω q.2) (abs_nonneg _) (norm_nonneg _)

private lemma ofReal_integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) :
    ((∫ x, f x ∂μ : ℝ) : ℂ) = ∫ x, (f x : ℂ) ∂μ := by
  simpa using (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := f)).symm

private lemma isFiniteMeasure_restrict_Ioc (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩

private lemma aestronglyMeasurable_re_restrict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Set ℝ) {α : Ω → ℝ → ℂ}
    (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume)) :
    AEStronglyMeasurable (fun p : Ω × ℝ ↦ (α p.1 p.2).re) (μ.prod (volume.restrict I)) :=
  Complex.reCLM.continuous.comp_aestronglyMeasurable
    (hmeas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

private lemma aestronglyMeasurable_im_restrict {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (I : Set ℝ) {α : Ω → ℝ → ℂ}
    (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume)) :
    AEStronglyMeasurable (fun p : Ω × ℝ ↦ (α p.1 p.2).im) (μ.prod (volume.restrict I)) :=
  Complex.imCLM.continuous.comp_aestronglyMeasurable
    (hmeas.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self))

/-- Double-integral formula for the `(0, 0)` covariance entry `A_n`
(`main.tex:339`, Eq. `(44)`), proved from `sum_altSign_intervalIntegral_eq`, `re_mul_re_eq_complex`,
and Fubini on `μ.prod ((volume.restrict I).prod (volume.restrict I))`. -/
theorem dispCovMatrix_path_00 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    (α : Ω → ℝ → ℂ) (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    let S : Ω → ℂ := fun ω ↦
      ∑ k : Fin n, (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α ω t
    let X : Ω → ℝ × ℝ := fun ω ↦ ((S ω).re, (S ω).im)
    dispCovMatrix μ X 0 0 =
        ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
          ∫ ω, (α ω t).re * (α ω t').re ∂μ ∧
      ((dispCovMatrix μ X 0 0 : ℝ) : ℂ) =
        (4 : ℂ)⁻¹ * ∫ t in I, ∫ t' in I, ((altStepFn ℓ t * altStepFn ℓ t' : ℝ) : ℂ) *
          ∫ ω, (α ω t * α ω t' + star (α ω t) * α ω t' +
            α ω t * star (α ω t') + star (α ω t * α ω t')) ∂μ := by
  intro I S X
  let ν : Measure ℝ := volume.restrict I
  have _instFin : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc (ℓ 0) (ℓ (Fin.last n))
  have hre_meas := aestronglyMeasurable_re_restrict μ I hmeas
  have hreal : dispCovMatrix μ X 0 0 =
      ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
        ∫ ω, (α ω t).re * (α ω t').re ∂μ := by
    rw [dispCovMatrix_apply_00]
    have hSre : ∀ ω, (X ω).1 = ∫ t in I, altStepFn ℓ t * (α ω t).re := fun ω ↦
      (altSum_re_im_eq hℓ (hint ω)).1
    simp_rw [hSre]
    exact path_doubleIntegral_real μ hℓ hmeas hint hmem (fun ω t ↦ (α ω t).re)
      (fun ω t ↦ (α ω t).re) hre_meas hre_meas
      (fun ω t ↦ Complex.abs_re_le_norm _) (fun ω t ↦ Complex.abs_re_le_norm _)
  refine ⟨hreal, ?_⟩
  rw [hreal]
  obtain ⟨hreal_int, hω_int⟩ := integrable_path_inner_prod μ hℓ hmeas hint hmem
    (fun ω t ↦ (α ω t).re) (fun ω t ↦ (α ω t).re) hre_meas hre_meas
    (fun ω t ↦ Complex.abs_re_le_norm _) (fun ω t ↦ Complex.abs_re_le_norm _)
  have hof : ((∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
      ∫ ω, (α ω t).re * (α ω t').re ∂μ : ℝ) : ℂ) =
      ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, (α ω q.1).re * (α ω q.2).re ∂μ : ℝ) : ℂ) ∂(ν.prod ν) := by
    rw [← integral_prod _ hreal_int, ofReal_integral]
    exact integral_congr_ae (ae_of_all (ν.prod ν) fun q ↦ Complex.ofReal_mul _ _)
  rw [hof]
  have hcongr : ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ((∫ ω, (α ω q.1).re * (α ω q.2).re ∂μ : ℝ) : ℂ) ∂(ν.prod ν) =
      (4 : ℂ)⁻¹ * ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 + star (α ω q.1) * α ω q.2 +
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ ∂(ν.prod ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hω_int] with q _
    rw [ofReal_integral]
    have heq_w : (fun ω ↦ (((α ω q.1).re * (α ω q.2).re : ℝ) : ℂ)) =
        fun ω ↦ (4 : ℂ)⁻¹ * (α ω q.1 * α ω q.2 + star (α ω q.1) * α ω q.2 +
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) :=
      funext fun ω ↦ by
        rw [Complex.ofReal_mul]
        exact (re_mul_re_eq_complex (α ω q.1) (α ω q.2)).symm
    rw [heq_w, integral_const_mul]; ring
  rw [hcongr]
  have hcomp_int : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ∫ ω, (α ω q.1 * α ω q.2 + star (α ω q.1) * α ω q.2 +
        α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ) (ν.prod ν) := by
    have h4 : (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 + star (α ω q.1) * α ω q.2 +
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ) =ᵐ[ν.prod ν]
        fun q : ℝ × ℝ ↦ (4 : ℂ) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          ((∫ ω, (α ω q.1).re * (α ω q.2).re ∂μ : ℝ) : ℂ)) := by
      filter_upwards [hω_int] with q _
      rw [ofReal_integral]
      have heq_w : (fun ω ↦ (((α ω q.1).re * (α ω q.2).re : ℝ) : ℂ)) =
          fun ω ↦ (4 : ℂ)⁻¹ * (α ω q.1 * α ω q.2 + star (α ω q.1) * α ω q.2 +
            α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) :=
        funext fun ω ↦ by
          rw [Complex.ofReal_mul]
          exact (re_mul_re_eq_complex (α ω q.1) (α ω q.2)).symm
      rw [heq_w, integral_const_mul]; ring
    have hreal_c : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, (α ω q.1).re * (α ω q.2).re ∂μ : ℝ) : ℂ)) (ν.prod ν) :=
      (hreal_int.ofReal).congr (ae_of_all (ν.prod ν) fun q ↦ Complex.ofReal_mul _ _)
    exact (hreal_c.const_mul (4 : ℂ)).congr h4.symm
  rw [integral_prod _ hcomp_int]

/-- Double-integral formula for the `(1, 1)` covariance entry `B_n`
(`main.tex:341`, Eq. `(45)`), proved from `sum_altSign_intervalIntegral_eq`, `im_mul_im_eq_complex`,
and Fubini on `μ.prod ((volume.restrict I).prod (volume.restrict I))`. -/
theorem dispCovMatrix_path_11 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    (α : Ω → ℝ → ℂ) (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    let S : Ω → ℂ := fun ω ↦
      ∑ k : Fin n, (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α ω t
    let X : Ω → ℝ × ℝ := fun ω ↦ ((S ω).re, (S ω).im)
    dispCovMatrix μ X 1 1 =
        ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
          ∫ ω, (α ω t).im * (α ω t').im ∂μ ∧
      ((dispCovMatrix μ X 1 1 : ℝ) : ℂ) =
        -(4 : ℂ)⁻¹ * ∫ t in I, ∫ t' in I, ((altStepFn ℓ t * altStepFn ℓ t' : ℝ) : ℂ) *
          ∫ ω, (α ω t * α ω t' - star (α ω t) * α ω t' -
            α ω t * star (α ω t') + star (α ω t * α ω t')) ∂μ := by
  intro I S X
  let ν : Measure ℝ := volume.restrict I
  have _instFin : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc (ℓ 0) (ℓ (Fin.last n))
  have him_meas := aestronglyMeasurable_im_restrict μ I hmeas
  have hreal : dispCovMatrix μ X 1 1 =
      ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
        ∫ ω, (α ω t).im * (α ω t').im ∂μ := by
    rw [dispCovMatrix_apply_11]
    have hSim : ∀ ω, (X ω).2 = ∫ t in I, altStepFn ℓ t * (α ω t).im := fun ω ↦
      (altSum_re_im_eq hℓ (hint ω)).2
    simp_rw [hSim]
    exact path_doubleIntegral_real μ hℓ hmeas hint hmem (fun ω t ↦ (α ω t).im)
      (fun ω t ↦ (α ω t).im) him_meas him_meas
      (fun ω t ↦ Complex.abs_im_le_norm _) (fun ω t ↦ Complex.abs_im_le_norm _)
  refine ⟨hreal, ?_⟩
  rw [hreal]
  obtain ⟨hreal_int, hω_int⟩ := integrable_path_inner_prod μ hℓ hmeas hint hmem
    (fun ω t ↦ (α ω t).im) (fun ω t ↦ (α ω t).im) him_meas him_meas
    (fun ω t ↦ Complex.abs_im_le_norm _) (fun ω t ↦ Complex.abs_im_le_norm _)
  have hof : ((∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
      ∫ ω, (α ω t).im * (α ω t').im ∂μ : ℝ) : ℂ) =
      ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, (α ω q.1).im * (α ω q.2).im ∂μ : ℝ) : ℂ) ∂(ν.prod ν) := by
    rw [← integral_prod _ hreal_int, ofReal_integral]
    exact integral_congr_ae (ae_of_all (ν.prod ν) fun q ↦ Complex.ofReal_mul _ _)
  rw [hof]
  have hcongr : ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ((∫ ω, (α ω q.1).im * (α ω q.2).im ∂μ : ℝ) : ℂ) ∂(ν.prod ν) =
      -(4 : ℂ)⁻¹ * ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1) * α ω q.2 -
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ ∂(ν.prod ν) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hω_int] with q _
    rw [ofReal_integral]
    have heq_w : (fun ω ↦ (((α ω q.1).im * (α ω q.2).im : ℝ) : ℂ)) =
        fun ω ↦ -(4 : ℂ)⁻¹ * (α ω q.1 * α ω q.2 - star (α ω q.1) * α ω q.2 -
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) :=
      funext fun ω ↦ by
        rw [Complex.ofReal_mul]
        exact (im_mul_im_eq_complex (α ω q.1) (α ω q.2)).symm
    rw [heq_w, integral_const_mul]; ring
  rw [hcongr]
  have hcomp_int : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1) * α ω q.2 -
        α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ) (ν.prod ν) := by
    have h4 : (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1) * α ω q.2 -
          α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) ∂μ) =ᵐ[ν.prod ν]
        fun q : ℝ × ℝ ↦ (-4 : ℂ) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          ((∫ ω, (α ω q.1).im * (α ω q.2).im ∂μ : ℝ) : ℂ)) := by
      filter_upwards [hω_int] with q _
      rw [ofReal_integral]
      have heq_w : (fun ω ↦ (((α ω q.1).im * (α ω q.2).im : ℝ) : ℂ)) =
          fun ω ↦ -(4 : ℂ)⁻¹ * (α ω q.1 * α ω q.2 - star (α ω q.1) * α ω q.2 -
            α ω q.1 * star (α ω q.2) + star (α ω q.1 * α ω q.2)) :=
        funext fun ω ↦ by
          rw [Complex.ofReal_mul]
          exact (im_mul_im_eq_complex (α ω q.1) (α ω q.2)).symm
      rw [heq_w, integral_const_mul]; ring
    have hreal_c : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, (α ω q.1).im * (α ω q.2).im ∂μ : ℝ) : ℂ)) (ν.prod ν) :=
      (hreal_int.ofReal).congr (ae_of_all (ν.prod ν) fun q ↦ Complex.ofReal_mul _ _)
    exact (hreal_c.const_mul (-4 : ℂ)).congr h4.symm
  rw [integral_prod _ hcomp_int]

/-- Double-integral formula for the off-diagonal covariance entry `C_n`
(`main.tex:343`, Eq. `(46)`), proved from `sum_altSign_intervalIntegral_eq`,
`sym_re_im_eq_complex`, Fubini, and `(t, t')`-swap symmetry. -/
theorem dispCovMatrix_path_01 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} {ℓ : Fin (n + 1) → ℝ} (hℓ : Monotone ℓ)
    (α : Ω → ℝ → ℂ) (hmeas : AEStronglyMeasurable (Function.uncurry α) (μ.prod volume))
    (hint : ∀ ω, ∀ k : Fin n, IntervalIntegrable (α ω) volume (ℓ k.castSucc) (ℓ k.succ))
    (hmem : MemLp (fun ω ↦ ∫ t in Set.Ioc (ℓ 0) (ℓ (Fin.last n)), ‖α ω t‖) 2 μ) :
    let I : Set ℝ := Set.Ioc (ℓ 0) (ℓ (Fin.last n))
    let S : Ω → ℂ := fun ω ↦
      ∑ k : Fin n, (altSign k.val : ℂ) * ∫ t in ℓ k.castSucc..ℓ k.succ, α ω t
    let X : Ω → ℝ × ℝ := fun ω ↦ ((S ω).re, (S ω).im)
    dispCovMatrix μ X 0 1 =
        2⁻¹ * ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
          ∫ ω, ((α ω t).re * (α ω t').im + (α ω t).im * (α ω t').re) ∂μ ∧
      ((dispCovMatrix μ X 0 1 : ℝ) : ℂ) =
        -(Complex.I / 4) * ∫ t in I, ∫ t' in I, ((altStepFn ℓ t * altStepFn ℓ t' : ℝ) : ℂ) *
          ∫ ω, (α ω t * α ω t' - star (α ω t * α ω t')) ∂μ := by
  intro I S X
  let ν : Measure ℝ := volume.restrict I
  have _instFin : IsFiniteMeasure ν := isFiniteMeasure_restrict_Ioc (ℓ 0) (ℓ (Fin.last n))
  have hre_meas := aestronglyMeasurable_re_restrict μ I hmeas
  have him_meas := aestronglyMeasurable_im_restrict μ I hmeas
  have hSre : ∀ ω, (X ω).1 = ∫ t in I, altStepFn ℓ t * (α ω t).re := fun ω ↦
    (altSum_re_im_eq hℓ (hint ω)).1
  have hSim : ∀ ω, (X ω).2 = ∫ t in I, altStepFn ℓ t * (α ω t).im := fun ω ↦
    (altSum_re_im_eq hℓ (hint ω)).2
  have hm_step : AEStronglyMeasurable (fun p : Ω × ℝ ↦ altStepFn ℓ p.2) (μ.prod ν) :=
    (measurable_altStepFn ℓ).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd
  have hm_X1 : AEStronglyMeasurable (fun ω ↦ (X ω).1) μ := by
    simp_rw [hSre]
    have hmul_re : AEStronglyMeasurable (fun p : Ω × ℝ ↦ altStepFn ℓ p.2 * (α p.1 p.2).re)
        (μ.prod ν) := hm_step.mul hre_meas
    exact hmul_re.integral_prod_right'
  have hm_X2 : AEStronglyMeasurable (fun ω ↦ (X ω).2) μ := by
    simp_rw [hSim]
    have hmul_im : AEStronglyMeasurable (fun p : Ω × ℝ ↦ altStepFn ℓ p.2 * (α p.1 p.2).im)
        (μ.prod ν) := hm_step.mul him_meas
    exact hmul_im.integral_prod_right'
  have hint_I : ∀ ω, Integrable (fun t ↦ ‖α ω t‖) ν := fun ω ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (hℓ (Fin.zero_le _))).mp
      (intervalIntegrable_dispPath_gauss (α ω) ℓ (hint ω))).norm
  have hbound_X1 : ∀ ω, |(X ω).1| ≤ ∫ t in I, ‖α ω t‖ := fun ω ↦ by
    rw [hSre]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all ν fun t ↦ by
          change (0 : ℝ) ≤ ‖altStepFn ℓ t * (α ω t).re‖
          exact norm_nonneg _)
        (hint_I ω) (ae_of_all ν fun t ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_altStepFn_le_one hℓ t) (Complex.abs_re_le_norm _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hbound_X2 : ∀ ω, |(X ω).2| ≤ ∫ t in I, ‖α ω t‖ := fun ω ↦ by
    rw [hSim]
    refine (norm_integral_le_integral_norm _).trans
      (integral_mono_of_nonneg (ae_of_all ν fun t ↦ by
          change (0 : ℝ) ≤ ‖altStepFn ℓ t * (α ω t).im‖
          exact norm_nonneg _)
        (hint_I ω) (ae_of_all ν fun t ↦ ?_))
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_altStepFn_le_one hℓ t) (Complex.abs_im_le_norm _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hi_X12 : Integrable (fun ω ↦ (X ω).1 * (X ω).2) μ := by
    refine hmem.integrable_sq.mono' (hm_X1.mul hm_X2) (ae_of_all μ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, sq]
    exact mul_le_mul (hbound_X1 ω) (hbound_X2 ω) (abs_nonneg _) (integral_nonneg fun _ ↦ by
      positivity)
  have hi_X21 : Integrable (fun ω ↦ (X ω).2 * (X ω).1) μ :=
    hi_X12.congr (ae_of_all μ fun ω ↦ mul_comm _ _)
  have hri : ∫ ω, (X ω).1 * (X ω).2 ∂μ =
      ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
        ∫ ω, (α ω t).re * (α ω t').im ∂μ := by
    simp_rw [hSre, hSim]
    exact path_doubleIntegral_real μ hℓ hmeas hint hmem (fun ω t ↦ (α ω t).re)
      (fun ω t ↦ (α ω t).im) hre_meas him_meas
      (fun ω t ↦ Complex.abs_re_le_norm _) (fun ω t ↦ Complex.abs_im_le_norm _)
  have hir : ∫ ω, (X ω).2 * (X ω).1 ∂μ =
      ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
        ∫ ω, (α ω t).im * (α ω t').re ∂μ := by
    simp_rw [hSre, hSim]
    exact path_doubleIntegral_real μ hℓ hmeas hint hmem (fun ω t ↦ (α ω t).im)
      (fun ω t ↦ (α ω t).re) him_meas hre_meas
      (fun ω t ↦ Complex.abs_im_le_norm _) (fun ω t ↦ Complex.abs_re_le_norm _)
  obtain ⟨hint_ri, hω_ri⟩ := integrable_path_inner_prod μ hℓ hmeas hint hmem
    (fun ω t ↦ (α ω t).re) (fun ω t ↦ (α ω t).im) hre_meas him_meas
    (fun ω t ↦ Complex.abs_re_le_norm _) (fun ω t ↦ Complex.abs_im_le_norm _)
  obtain ⟨hint_ir, hω_ir⟩ := integrable_path_inner_prod μ hℓ hmeas hint hmem
    (fun ω t ↦ (α ω t).im) (fun ω t ↦ (α ω t).re) him_meas hre_meas
    (fun ω t ↦ Complex.abs_im_le_norm _) (fun ω t ↦ Complex.abs_re_le_norm _)
  have hreal_int : Integrable (fun q : ℝ × ℝ ↦ altStepFn ℓ q.1 * altStepFn ℓ q.2 *
      ∫ ω, ((α ω q.1).re * (α ω q.2).im + (α ω q.1).im * (α ω q.2).re) ∂μ) (ν.prod ν) := by
    refine (hint_ri.add hint_ir).congr ?_
    filter_upwards [hω_ri, hω_ir] with q h1 h2
    dsimp only [Pi.add_apply]
    rw [← mul_add, ← integral_add h1 h2]
  have hreal : dispCovMatrix μ X 0 1 =
      2⁻¹ * ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
        ∫ ω, ((α ω t).re * (α ω t').im + (α ω t).im * (α ω t').re) ∂μ := by
    rw [dispCovMatrix_apply_01]
    have hsplit : (fun ω ↦ (X ω).1 * (X ω).2) =
        fun ω ↦ (2⁻¹ : ℝ) * ((X ω).1 * (X ω).2 + (X ω).2 * (X ω).1) := funext fun ω ↦ by ring
    conv_lhs => rw [hsplit, integral_const_mul, integral_add hi_X12 hi_X21]
    rw [hri, hir, ← integral_prod _ hint_ri, ← integral_prod _ hint_ir, ← integral_add hint_ri
      hint_ir]
    congr 1
    rw [← integral_prod _ hreal_int]
    refine integral_congr_ae ?_
    filter_upwards [hω_ri, hω_ir] with q h1 h2
    rw [← mul_add, ← integral_add h1 h2]
  refine ⟨hreal, ?_⟩
  rw [hreal]
  have hof_prod : ((∫ q : ℝ × ℝ, altStepFn ℓ q.1 * altStepFn ℓ q.2 *
      ∫ ω, ((α ω q.1).re * (α ω q.2).im + (α ω q.1).im * (α ω q.2).re) ∂μ
      ∂(ν.prod ν) : ℝ) : ℂ) =
      ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
          (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ) ∂(ν.prod ν) := by
    rw [ofReal_integral]
    refine integral_congr_ae (ae_of_all (ν.prod ν) fun q ↦ ?_)
    exact Complex.ofReal_mul _ _
  have hof : ((2⁻¹ * ∫ t in I, ∫ t' in I, altStepFn ℓ t * altStepFn ℓ t' *
      ∫ ω, ((α ω t).re * (α ω t').im + (α ω t).im * (α ω t').re) ∂μ : ℝ) : ℂ) =
      (2⁻¹ : ℂ) * ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
          (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ) ∂(ν.prod ν) := by
    rw [Complex.ofReal_mul, ← integral_prod _ hreal_int, hof_prod]
    congr 1
    simp
  rw [hof]
  have hcongr : (2⁻¹ : ℂ) * ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
        (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ) ∂(ν.prod ν) =
      -(Complex.I / 4) * ∫ q : ℝ × ℝ, ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ ∂(ν.prod ν) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hω_ri, hω_ir] with q _ _
    have heq_ω : (fun ω ↦ ((2⁻¹ : ℂ) *
        (((α ω q.1).re * (α ω q.2).im + (α ω q.1).im * (α ω q.2).re : ℝ) : ℂ))) =
        fun ω ↦ -(Complex.I / 4) * (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) :=
      funext fun ω ↦ by
        rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_mul]
        exact (sym_re_im_eq_complex (α ω q.1) (α ω q.2)).symm
    have h1 : (2⁻¹ : ℂ) * ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
        (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ) =
        -(Complex.I / 4) * ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ := by
      rw [ofReal_integral, ← integral_const_mul]
      conv_lhs => rw [heq_ω]
      exact integral_const_mul (-(Complex.I / 4)) _
    calc (2⁻¹ : ℂ) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
            (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ))
        = ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) * ((2⁻¹ : ℂ) *
          ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
            (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ)) := by ring
      _ = ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          (-(Complex.I / 4) * ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ) := by
          rw [h1]
      _ = -(Complex.I / 4) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ) := by ring
  rw [hcongr]
  have hcomp_int : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
      ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ) (ν.prod ν) := by
    have hmul : (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ) =ᵐ[ν.prod ν]
        fun q : ℝ × ℝ ↦ (2 * Complex.I) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
          ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
            (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ)) := by
      filter_upwards [hω_ri, hω_ir] with q _ _
      have heq_w : (fun ω ↦ (((α ω q.1).re * (α ω q.2).im +
          (α ω q.1).im * (α ω q.2).re : ℝ) : ℂ)) =
          fun ω ↦ (-(Complex.I / 2)) * (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) :=
        funext fun ω ↦ by
          have h := (sym_re_im_eq_complex (α ω q.1) (α ω q.2)).symm
          have h2 : (2 : ℂ) * (2⁻¹ * ((α ω q.1).re * (α ω q.2).im +
              (α ω q.1).im * (α ω q.2).re : ℂ)) =
              (2 : ℂ) * (-(Complex.I / 4) * (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2))) :=
            congrArg ((2 : ℂ) * ·) h
          push_cast at h2 ⊢
          linear_combination h2
      have hof_ω : ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
          (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ) =
          -(Complex.I / 2) * ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ := by
        rw [ofReal_integral]
        conv_lhs => rw [heq_w]
        exact integral_const_mul (-(Complex.I / 2)) _
      rw [hof_ω]
      have hi2 : (2 * Complex.I) * -(Complex.I / 2) = 1 := by
        calc (2 * Complex.I) * -(Complex.I / 2) = -(Complex.I * Complex.I) := by ring
          _ = -(-1) := by rw [Complex.I_mul_I]
          _ = 1 := by norm_num
      calc ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
            ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ
          = ((2 * Complex.I) * -(Complex.I / 2)) *
            (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
              ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ) := by rw [hi2, one_mul]
        _ = (2 * Complex.I) * (((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
            (-(Complex.I / 2) * ∫ ω, (α ω q.1 * α ω q.2 - star (α ω q.1 * α ω q.2)) ∂μ)) := by
            ring
    have hreal_c : Integrable (fun q : ℝ × ℝ ↦ ((altStepFn ℓ q.1 * altStepFn ℓ q.2 : ℝ) : ℂ) *
        ((∫ ω, ((α ω q.1).re * (α ω q.2).im +
          (α ω q.1).im * (α ω q.2).re) ∂μ : ℝ) : ℂ)) (ν.prod ν) :=
      (hreal_int.ofReal).congr (ae_of_all (ν.prod ν) fun q ↦ Complex.ofReal_mul _ _)
    exact (hreal_c.const_mul (2 * Complex.I)).congr hmul.symm
  rw [integral_prod _ hcomp_int]

end DoubleIntegralCovariance

/-! ### Compound Poisson Process extreme regimes (`main.tex:360–370`, Eq. `(49)`) -/

section CompoundPoissonExtremes

/-- Characteristic function of the alternating sum `∑ k : Fin n, altSign k • ξ k` of
independent Gaussian step vectors `ξ k ~ 𝒩(0, (δℓ σ₀)² I₂)` equals that of
`𝒩(0, n (δℓ σ₀)² I₂)` (`main.tex:360–365`, Eq. `(49)` first extreme `N(|λ|) = n`). -/
theorem charFun_altSum_gaussianJumps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (n : ℕ) (δℓ σ₀ : ℝ)
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin 2))
    (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ k : Fin n,
      Measure.map (ξ k) μ = multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hMeas : ∀ k : Fin n, AEMeasurable (ξ k) μ)
    (t : EuclideanSpace ℝ (Fin 2)) :
    charFun (Measure.map (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω) μ) t =
      charFun (multivariateGaussian 0
        (((n : ℝ) * (δℓ * σ₀) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) t := by
  let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω
  have hS_meas : AEMeasurable S μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((continuous_const_smul (altSign k.val)).measurable).comp_aemeasurable (hMeas k)
  rw [charFun_apply]
  have hmap : ∫ x : EuclideanSpace ℝ (Fin 2), Complex.exp (inner ℝ x t * Complex.I)
      ∂(Measure.map S μ) =
      ∫ ω, Complex.exp (inner ℝ (S ω) t * Complex.I) ∂μ := by
    refine integral_map hS_meas ?_
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  have hsum_exp : (fun ω ↦ Complex.exp (inner ℝ (S ω) t * Complex.I)) =
      fun ω ↦ ∏ k : Fin n, Complex.exp (inner ℝ (ξ k ω) (altSign k.val • t) * Complex.I) := by
    funext ω
    dsimp only [S]
    rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, ← real_inner_smul_right]
  have hf_meas : ∀ k : Fin n, AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (inner ℝ x (altSign k.val • t) * Complex.I))
      (Measure.map (ξ k) μ) := fun k ↦
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
  have hprod := hIndep.integral_fun_prod_comp hMeas hf_meas
  rw [hmap, hsum_exp, hprod]
  have hfactor : ∀ k : Fin n,
      (∫ ω, Complex.exp (inner ℝ (ξ k ω) (altSign k.val • t) * Complex.I) ∂μ) =
        Complex.exp (-((((t.ofLp ⬝ᵥ t.ofLp) * (δℓ * σ₀) ^ 2) / 2 : ℝ) : ℂ)) := fun k ↦ by
    have hmap_k :
        ∫ ω, Complex.exp (inner ℝ (ξ k ω) (altSign k.val • t) * Complex.I) ∂μ =
          charFun (Measure.map (ξ k) μ) (altSign k.val • t) := by
      rw [charFun_apply]
      exact (integral_map (hMeas k) (hf_meas k)).symm
    rw [hmap_k, hLaw k]
    have hPSD : ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg _)
    rw [charFun_multivariateGaussian hPSD]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    congr 2
    have hdot : (altSign k.val • t).ofLp ⬝ᵥ
        (((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (altSign k.val • t).ofLp) =
        (t.ofLp ⬝ᵥ t.ofLp) * (δℓ * σ₀) ^ 2 := by
      have hsq : altSign k.val * altSign k.val = 1 := by
        rw [altSign_def, ← mul_pow, neg_one_mul, neg_neg, one_pow]
      have hsl : (altSign k.val • t).ofLp = altSign k.val • t.ofLp := rfl
      rw [hsl]
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_dotProduct,
        smul_eq_mul]
      calc (δℓ * σ₀) ^ 2 * (altSign k.val * (altSign k.val * (t.ofLp ⬝ᵥ t.ofLp)))
          = (altSign k.val * altSign k.val) * ((t.ofLp ⬝ᵥ t.ofLp) * (δℓ * σ₀) ^ 2) := by ring
        _ = (t.ofLp ⬝ᵥ t.ofLp) * (δℓ * σ₀) ^ 2 := by rw [hsq, one_mul]
    rw [hdot]; push_cast; ring
  simp_rw [hfactor, Finset.prod_const, Finset.card_fin, ← Complex.exp_nsmul, nsmul_eq_mul]
  have hPSD_n : (((n : ℝ) * (δℓ * σ₀) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  rw [charFun_multivariateGaussian hPSD_n]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  congr 1; push_cast; ring

/-- Exact law of `∑ k : Fin n, altSign k • ξ k`:
`multivariateGaussian 0 ((n * (δℓ * σ₀)²) • 1)`. -/
theorem map_altSum_gaussianJumps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (δℓ σ₀ : ℝ)
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin 2))
    (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ k : Fin n,
      Measure.map (ξ k) μ = multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hMeas : ∀ k : Fin n, AEMeasurable (ξ k) μ) :
    Measure.map (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω) μ =
      multivariateGaussian 0 (((n : ℝ) * (δℓ * σ₀) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω
  have hS_meas : AEMeasurable S μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((continuous_const_smul (altSign k.val)).measurable).comp_aemeasurable (hMeas k)
  have _instProb : IsProbabilityMeasure (Measure.map S μ) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).mpr inferInstance
  exact Measure.ext_of_charFun (funext fun t ↦ charFun_altSum_gaussianJumps μ n δℓ σ₀ ξ hIndep
    hLaw hMeas t)

/-- If `Y : Ω → EuclideanSpace ℝ (Fin 2)` has law `multivariateGaussian 0 V` (`V.PosSemidef`),
then `dispCovMatrix μ (fun ω ↦ (Y ω 0, Y ω 1)) = V`. -/
theorem dispCovMatrix_eq_of_map_multivariateGaussian {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : Ω → EuclideanSpace ℝ (Fin 2))
    (hMeas : AEMeasurable Y μ) {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef)
    (hLaw : Measure.map Y μ = multivariateGaussian 0 V) :
    dispCovMatrix μ (fun ω ↦ ((Y ω).ofLp 0, (Y ω).ofLp 1)) = V := by
  have hmem : ∀ i : Fin 2, MemLp (fun ω ↦ (Y ω).ofLp i) 2 μ := fun i ↦ by
    have hproj : MemLp (EuclideanSpace.proj (𝕜 := ℝ) i) 2 (multivariateGaussian 0 V) :=
      IsGaussian.memLp_dual (multivariateGaussian 0 V) (EuclideanSpace.proj i) 2 (by simp)
    rw [← hLaw] at hproj
    exact (memLp_map_measure_iff (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
      hMeas).mp hproj
  have hmean : ∀ i : Fin 2, μ[fun ω ↦ (Y ω).ofLp i] = 0 := fun i ↦ by
    have heq : μ[fun ω ↦ (Y ω).ofLp i] =
        ∫ x : EuclideanSpace ℝ (Fin 2), x.ofLp i ∂(Measure.map Y μ) :=
      (integral_map hMeas (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable).symm
    rw [heq, hLaw, TauCeti.Probability.integral_eval_multivariateGaussian]
    rfl
  have hcov : ∀ i j : Fin 2, cov[fun ω ↦ (Y ω).ofLp i, fun ω ↦ (Y ω).ofLp j; μ] = V i j :=
    fun i j ↦ by
      have hev : ∀ k : Fin 2, (⇑(EuclideanSpace.proj (𝕜 := ℝ) k)) =
          fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp k := fun _ ↦ rfl
      have hc := covariance_map_fun
        (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
        (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable hMeas
      simp only [hev] at hc
      rw [hLaw, covariance_eval_multivariateGaussian hV i j] at hc
      exact hc.symm
  have hsym : V 0 1 = V 1 0 := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hV.isHermitian.eq 0) 1).symm
  rw [dispCovMatrix_eq_covariance_of_mean_zero μ _ (hmem 0) (hmem 1) (hmean 0) (hmean 1)]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hcov, hsym]

/-- `dispCovMatrix` of `∑ k : Fin n, altSign k • ξ k` equals `(n * δℓ² * σ₀²) • I₂`
(`main.tex:360–365`). -/
theorem dispCovMatrix_altSum_gaussianJumps {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (δℓ σ₀ : ℝ)
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin 2))
    (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ k : Fin n,
      Measure.map (ξ k) μ = multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hMeas : ∀ k : Fin n, AEMeasurable (ξ k) μ) :
    let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω
    dispCovMatrix μ (fun ω ↦ ((S ω).ofLp 0, (S ω).ofLp 1)) =
      ((n : ℝ) * δℓ ^ 2 * σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro S
  have hS_meas : AEMeasurable S μ :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      ((continuous_const_smul (altSign k.val)).measurable).comp_aemeasurable (hMeas k)
  have hV : (((n : ℝ) * (δℓ * σ₀) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have h := dispCovMatrix_eq_of_map_multivariateGaussian μ S hS_meas hV
    (map_altSum_gaussianJumps μ n δℓ σ₀ ξ hIndep hLaw hMeas)
  simpa [mul_pow, mul_assoc] using h

/-- Compound Poisson Process first extreme (`N(|λ|) = n`, i.i.d. Gaussian jumps at every step,
`main.tex:362–365`): deriving the covariance matrix `Σ = (n δℓ² σ₀²) I₂` and normalized filter
`(2π)⁻¹ 𝔉⁻¹[charFun (Measure.map S μ)]` directly from the jump law. -/
theorem cpp_extreme_full_jumps_filter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) {δℓ σ₀ : ℝ} (hδ : δℓ ≠ 0) (hσ : σ₀ ≠ 0)
    (ξ : Fin n → Ω → EuclideanSpace ℝ (Fin 2))
    (hIndep : iIndepFun ξ μ)
    (hLaw : ∀ k : Fin n,
      Measure.map (ξ k) μ = multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    (hMeas : ∀ k : Fin n, AEMeasurable (ξ k) μ) (x₀ p₀ : ℝ) :
    let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ k ω
    let covMat : Matrix (Fin 2) (Fin 2) ℝ := dispCovMatrix μ (fun ω ↦ ((S ω).ofLp 0, (S ω).ofLp 1))
    covMat.PosDef ∧
      ((2 * Real.pi : ℂ)⁻¹) *
          phaseFourierInv (fun q ↦ charFun (Measure.map S μ) (WithLp.toLp 2 ![q.1, q.2])) x₀ p₀ =
        ((2 * Real.pi * (n : ℝ) * δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (-((x₀ ^ 2 + p₀ ^ 2) / (2 * (n : ℝ) * δℓ ^ 2 * σ₀ ^ 2) : ℝ)) := by
  intro S covMat
  have hCov_eq : covMat = ((n : ℝ) * δℓ ^ 2 * σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
    dispCovMatrix_altSum_gaussianJumps μ n δℓ σ₀ ξ hIndep hLaw hMeas
  have hv : 0 < (n : ℝ) * δℓ ^ 2 * σ₀ ^ 2 :=
    mul_pos (mul_pos (Nat.cast_pos.mpr hn) (sq_pos_of_ne_zero hδ)) (sq_pos_of_ne_zero hσ)
  have hCov_pos : covMat.PosDef := hCov_eq ▸ posDef_smul_one_finTwo hv
  refine ⟨hCov_pos, ?_⟩
  have hlaw_S : Measure.map S μ = multivariateGaussian 0 covMat := by
    rw [hCov_eq, show (n : ℝ) * δℓ ^ 2 * σ₀ ^ 2 = (n : ℝ) * (δℓ * σ₀) ^ 2 by ring]
    exact map_altSum_gaussianJumps μ n δℓ σ₀ ξ hIndep hLaw hMeas
  have hcf : (fun q : ℝ × ℝ ↦ charFun (Measure.map S μ) (WithLp.toLp 2 ![q.1, q.2])) =
      fun q : ℝ × ℝ ↦ Complex.exp
        (-((q.1 ^ 2 + q.2 ^ 2) * ((n : ℝ) * δℓ ^ 2 * σ₀ ^ 2) / 2 : ℝ)) := by
    funext q
    rw [hlaw_S, charFun_multivariateGaussian_phaseCoord hCov_pos.posSemidef q, hCov_eq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2; push_cast; ring
  rw [hcf, phaseFourierInv_gaussianMatrix_iso hv x₀ p₀, ← mul_assoc]
  congr 1
  · rw [← mul_inv, show (2 * (Real.pi : ℂ)) * (((n : ℝ) * δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * (n : ℝ) * δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ) by push_cast; ring]
  · congr 2; push_cast; ring

/-- Constant jump path sum identity for the CPP second extreme `N(|λ|) = 0` (`main.tex:365–370`,
Eq. `(49)`): `∑ k : Fin n, altSign k • α₁ = if Even n then 0 else -α₁`. -/
theorem cpp_extreme_zero_jumps_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) (α₁ : V) :
    (∑ k : Fin n, altSign k.val • α₁) = if Even n then 0 else -α₁ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
    rcases Nat.even_or_odd m with hm | hm
    · have hm1 : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
      simp only [hm, ↓reduceIte, hm1, zero_add, altSign_def]
      rw [hm.add_one.neg_one_pow, neg_one_smul]
    · have hm_not : ¬ Even m := Nat.not_even_iff_odd.mpr hm
      have hm1 : Even (m + 1) := hm.add_one
      simp only [hm_not, ↓reduceIte, hm1, altSign_def]
      rw [hm1.neg_one_pow, one_smul, neg_add_cancel]

/-- Even-`n` zero-jump extreme (`N(|λ|) = 0`, `Even n`): the alternating sum vanishes identically,
so its distribution is `dirac 0` and its characteristic function is `1` (corresponding to
`f_n = 2π δ`). -/
theorem charFun_altSum_singleJump_even {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : Even n) (ξ₁ : Ω → EuclideanSpace ℝ (Fin 2)) :
    (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω) = (fun _ ↦ 0) ∧
      Measure.map (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω) μ = Measure.dirac 0 ∧
      ∀ t : EuclideanSpace ℝ (Fin 2),
        charFun (Measure.map (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω) μ) t = 1 := by
  have hS0 : (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω) = fun _ ↦ 0 := by
    funext ω; simp [cpp_extreme_zero_jumps_sum n (ξ₁ ω), hn]
  have hmap : Measure.map (fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω) μ = Measure.dirac 0 := by
    rw [hS0, Measure.map_const, measure_univ, one_smul]
  refine ⟨hS0, hmap, fun t ↦ ?_⟩
  rw [hmap, charFun_dirac]; simp

/-- Odd-`n` zero-jump law (`N(|λ|) = 0`, `Odd n`): `∑ k, altSign k • ξ₁ = -ξ₁` retains law
`multivariateGaussian 0 ((δℓ σ₀)² • 1)` and covariance `(δℓ² σ₀²) • 1`. -/
theorem map_altSum_singleJump_odd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : Odd n) (δℓ σ₀ : ℝ)
    (ξ₁ : Ω → EuclideanSpace ℝ (Fin 2)) (hMeas : AEMeasurable ξ₁ μ)
    (hLaw : Measure.map ξ₁ μ =
      multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :
    let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω
    Measure.map S μ =
        multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      dispCovMatrix μ (fun ω ↦ ((S ω).ofLp 0, (S ω).ofLp 1)) =
        (δℓ ^ 2 * σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro S
  have hS_eq : S = fun ω ↦ -ξ₁ ω := by
    funext ω; dsimp only [S]
    rw [cpp_extreme_zero_jumps_sum n (ξ₁ ω)]
    simp [Nat.not_even_iff_odd.mpr hn]
  have hS_meas : AEMeasurable S μ := hS_eq ▸ hMeas.neg
  have _instProb : IsProbabilityMeasure (Measure.map S μ) :=
    (Measure.isProbabilityMeasure_map_iff hS_meas).mpr inferInstance
  have hPSD : ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  have hmap : Measure.map S μ =
      multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply]
    have hcont : ∀ v : EuclideanSpace ℝ (Fin 2), AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (inner ℝ x v * Complex.I))
        (Measure.map ξ₁ μ) := fun _ ↦ (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).aestronglyMeasurable
    have hm1 : ∫ x : EuclideanSpace ℝ (Fin 2), Complex.exp (inner ℝ x t * Complex.I)
        ∂(Measure.map S μ) = ∫ ω, Complex.exp (inner ℝ (-ξ₁ ω) t * Complex.I) ∂μ := by
      rw [integral_map hS_meas]
      · simp [S, hS_eq]
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
            continuous_const)).aestronglyMeasurable
    have hm2 : ∫ ω, Complex.exp (inner ℝ (-ξ₁ ω) t * Complex.I) ∂μ =
        charFun (Measure.map ξ₁ μ) (-t) := by
      rw [charFun_apply, integral_map hMeas (hcont (-t))]
      refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
      simp only [inner_neg_left, inner_neg_right]
    rw [hm1, hm2, hLaw, charFun_multivariateGaussian hPSD, charFun_multivariateGaussian hPSD]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
    have hneg_dot : (-t).ofLp ⬝ᵥ (((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (-t).ofLp) =
        t.ofLp ⬝ᵥ (((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ t.ofLp) := by
      have hneg : (-t).ofLp = -t.ofLp := rfl
      rw [hneg, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    rw [hneg_dot]
  have hcov := dispCovMatrix_eq_of_map_multivariateGaussian μ S hS_meas hPSD hmap
  refine ⟨hmap, ?_⟩; simpa [mul_pow] using hcov

/-- Compound Poisson Process second extreme (`N(|λ|) = 0`, `Odd n`, `main.tex:367–370`,
Eq. `(49)`): deriving the normalized Gaussian filter directly from `map_altSum_singleJump_odd`. -/
theorem cpp_extreme_zero_jumps_odd_filter {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : Odd n) {δℓ σ₀ : ℝ} (hδ : δℓ ≠ 0) (hσ : σ₀ ≠ 0)
    (ξ₁ : Ω → EuclideanSpace ℝ (Fin 2)) (hMeas : AEMeasurable ξ₁ μ)
    (hLaw : Measure.map ξ₁ μ =
      multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (x₀ p₀ : ℝ) :
    let S : Ω → EuclideanSpace ℝ (Fin 2) := fun ω ↦ ∑ k : Fin n, altSign k.val • ξ₁ ω
    let covMat : Matrix (Fin 2) (Fin 2) ℝ := dispCovMatrix μ (fun ω ↦ ((S ω).ofLp 0, (S ω).ofLp 1))
    covMat.PosDef ∧
      ((2 * Real.pi : ℂ)⁻¹) *
          phaseFourierInv (fun q ↦ charFun (Measure.map S μ) (WithLp.toLp 2 ![q.1, q.2])) x₀ p₀ =
        ((2 * Real.pi * δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ)⁻¹ *
          Complex.exp (-((x₀ ^ 2 + p₀ ^ 2) / (2 * δℓ ^ 2 * σ₀ ^ 2) : ℝ)) := by
  intro S covMat
  obtain ⟨hlaw_S, hCov_eq⟩ := map_altSum_singleJump_odd μ hn δℓ σ₀ ξ₁ hMeas hLaw
  have hv : 0 < δℓ ^ 2 * σ₀ ^ 2 := mul_pos (sq_pos_of_ne_zero hδ) (sq_pos_of_ne_zero hσ)
  have hCov_pos : covMat.PosDef := by
    dsimp only [covMat, S]; rw [hCov_eq]; exact posDef_smul_one_finTwo hv
  refine ⟨hCov_pos, ?_⟩
  have hcf : (fun q : ℝ × ℝ ↦ charFun (Measure.map S μ) (WithLp.toLp 2 ![q.1, q.2])) =
      fun q : ℝ × ℝ ↦ Complex.exp (-((q.1 ^ 2 + q.2 ^ 2) * (δℓ ^ 2 * σ₀ ^ 2) / 2 : ℝ)) := by
    funext q
    have hPSD : ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (sq_nonneg _)
    rw [hlaw_S, charFun_multivariateGaussian_phaseCoord hPSD q]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 2; push_cast; ring
  rw [hcf, phaseFourierInv_gaussianMatrix_iso hv x₀ p₀, ← mul_assoc]
  congr 1
  · rw [← mul_inv, show (2 * (Real.pi : ℂ)) * ((δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ) =
      ((2 * Real.pi * δℓ ^ 2 * σ₀ ^ 2 : ℝ) : ℂ) by push_cast; ring]
  · congr 2; push_cast; ring

/-- Concrete canonical `Measure.pi` witness inhabiting `cpp_extreme_full_jumps_filter`
and `dispCovMatrix_altSum_gaussianJumps` on `Ω := Fin n → EuclideanSpace ℝ (Fin 2)`. -/
theorem witness_iidGaussianJumps (n : ℕ) (δℓ σ₀ : ℝ) :
    let μ : Measure (Fin n → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi (fun _ : Fin n ↦
        multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ)))
    let ξ : Fin n → (Fin n → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ ω k
    IsProbabilityMeasure μ ∧ iIndepFun ξ μ ∧
      (∀ k : Fin n, Measure.map (ξ k) μ =
        multivariateGaussian 0 ((δℓ * σ₀) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))) ∧
      (∀ k : Fin n, AEMeasurable (ξ k) μ) := by
  intro μ ξ
  refine ⟨inferInstance, iIndepFun_pi fun _ ↦ measurable_id.aemeasurable, fun k ↦ ?_,
    fun k ↦ (measurable_pi_apply k).aemeasurable⟩
  change Measure.map (Function.eval k) μ = _
  rw [Measure.pi_map_eval _ k]; simp

/-- Compound Poisson Process jump-sum characteristic function via `compoundPoissonMeasure`
with rate `r : ℝ≥0` and i.i.d. isotropic Gaussian jump law `𝒩(0, σ₀² I₂)` (`main.tex:360`). -/
theorem charFun_cpp_gaussianJumps (r : ℝ≥0) (σ₀ : ℝ) (t : EuclideanSpace ℝ (Fin 2)) :
    let μJ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian 0 ((σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
    charFun (TauCeti.Probability.compoundPoissonMeasure r μJ) t =
      Complex.exp ((r : ℂ) * (Complex.exp (-((‖t‖ ^ 2 * σ₀ ^ 2) / 2 : ℝ)) - 1)) := by
  intro μJ
  have hPSD : ((σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg _)
  rw [TauCeti.Probability.charFun_compoundPoissonMeasure r μJ t,
    charFun_multivariateGaussian hPSD]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  have hdot : t.ofLp ⬝ᵥ (((σ₀ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ t.ofLp) =
      ‖t‖ ^ 2 * σ₀ ^ 2 := by
    have hnorm : ‖t‖ ^ 2 = t.ofLp ⬝ᵥ t.ofLp := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, dotProduct, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    rw [hnorm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, mul_comm]
  rw [hdot]; push_cast; ring

end CompoundPoissonExtremes

end Papers.arxiv_2307_02059
