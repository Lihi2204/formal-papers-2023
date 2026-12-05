module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Papers.arxiv_2307_09419.Defs
public import Papers.arxiv_2307_09419.LogIntegrals

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Chebyshev–Volterra Collocation Matrix, Quadrature Weights, and Local Solvability

Formalizes the collocation discretization of Section 2 of M. R. A. Sakran, *On the Approximate
Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
Polynomials* (`arXiv:2307.09419v1`):

1. Subinterval logarithmic integral reduction (`integral_log_mul_chebThirdApprox`,
   `integral_log_mul_chebThirdApproxCorr`).
2. Collocation matrix `cMatrixEntry` and degree-`< ν` corrected matrix `cMatrixEntryCorr`,
   matrix-vector identities (`integral_log_mul_chebThirdApprox_eq_cMatrix`,
   `integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr`), exact polynomial product integration
   (`integral_log_mul_poly_eq_cMatrixCorr`), and uniform logarithmic bounds
   (`abs_logChebMoment_le`, `exists_bound_sum_abs_cMatrixEntryCorr`,
   `exists_bound_sum_abs_cMatrixEntry`).
3. Non-singular quadrature weights `bWeight` and corrected weights `bWeightCorr`, shifted
   Chebyshev-III integrals (`integral_V_two_mul_sub_one_zero_one`), and exact polynomial quadrature
   (`integral_poly_eq_bWeightCorr`).
4. Discrete Chebyshev–Volterra scheme (`IsDiscreteChebyshevVIESol`), linear specialization
   (`IsDiscreteLinearChebyshevVIESol`), corrected product-integration linear scheme
   (`IsProductIntLinearChebyshevVIESol`), local contraction solvability
   (`existsUnique_linearStep_of_contraction`), global step-by-step unique solvability
   (`existsUnique_isDiscreteLinearChebyshevVIESol_of_step_bound`,
   `existsUnique_isProductIntLinearChebyshevVIESol_of_step_bound`), and mesh-diameter solvability
   (`exists_hMax_bound_isDiscreteLinearChebyshevVIESol`).

## Main declarations

* Integral reduction: `Papers.«arxiv-2307.09419».integral_log_mul_chebThirdApprox`,
  `Papers.«arxiv-2307.09419».integral_log_mul_chebThirdApproxCorr`.
* Collocation matrix `C` and bounds: `Papers.«arxiv-2307.09419».cMatrixEntry`,
  `Papers.«arxiv-2307.09419».cMatrixEntry_def`, `Papers.«arxiv-2307.09419».cMatrixEntryCorr`,
  `Papers.«arxiv-2307.09419».cMatrixEntryCorr_def`,
  `Papers.«arxiv-2307.09419».cMatrixEntry_zero_col`,
  `Papers.«arxiv-2307.09419».cMatrixEntryCorr_zero_col`,
  `Papers.«arxiv-2307.09419».cMatrixEntry_zero_row`,
  `Papers.«arxiv-2307.09419».cMatrixEntryCorr_zero_row`,
  `Papers.«arxiv-2307.09419».integral_log_mul_chebThirdApprox_eq_cMatrix`,
  `Papers.«arxiv-2307.09419».integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr`,
  `Papers.«arxiv-2307.09419».integral_log_mul_poly_eq_cMatrixCorr`,
  `Papers.«arxiv-2307.09419».abs_logChebMoment_le`,
  `Papers.«arxiv-2307.09419».exists_bound_sum_abs_cMatrixEntryCorr`,
  `Papers.«arxiv-2307.09419».exists_bound_sum_abs_cMatrixEntry`.
* Quadrature weights `b_{ν k}`: `Papers.«arxiv-2307.09419».bWeight`,
  `Papers.«arxiv-2307.09419».bWeight_def`, `Papers.«arxiv-2307.09419».bWeightCorr`,
  `Papers.«arxiv-2307.09419».bWeightCorr_def`, `Papers.«arxiv-2307.09419».bWeight_zero`,
  `Papers.«arxiv-2307.09419».bWeightCorr_zero`,
  `Papers.«arxiv-2307.09419».integral_V_two_mul_sub_one_zero_one`,
  `Papers.«arxiv-2307.09419».integral_poly_eq_bWeightCorr`,
  `Papers.«arxiv-2307.09419».sum_bWeight_one_ne_one`.
* Discrete schemes and solvability: `Papers.«arxiv-2307.09419».IsDiscreteChebyshevVIESol`,
  `Papers.«arxiv-2307.09419».isDiscreteChebyshevVIESol_def`,
  `Papers.«arxiv-2307.09419».isDiscreteChebyshevVIESol_iff`,
  `Papers.«arxiv-2307.09419».IsDiscreteLinearChebyshevVIESol`,
  `Papers.«arxiv-2307.09419».isDiscreteLinearChebyshevVIESol_def`,
  `Papers.«arxiv-2307.09419».isDiscreteLinearChebyshevVIESol_iff`,
  `Papers.«arxiv-2307.09419».IsProductIntLinearChebyshevVIESol`,
  `Papers.«arxiv-2307.09419».isProductIntLinearChebyshevVIESol_def`,
  `Papers.«arxiv-2307.09419».isProductIntLinearChebyshevVIESol_iff`,
  `Papers.«arxiv-2307.09419».existsUnique_linearStep_of_contraction`,
  `Papers.«arxiv-2307.09419».existsUnique_isDiscreteLinearChebyshevVIESol_of_step_bound`,
  `Papers.«arxiv-2307.09419».eq_on_Iic_of_isDiscreteLinearChebyshevVIESol_of_step_bound`,
  `Papers.«arxiv-2307.09419».existsUnique_isProductIntLinearChebyshevVIESol_of_step_bound`,
  `Papers.«arxiv-2307.09419».eq_on_Iic_of_isProductIntLinearChebyshevVIESol_of_step_bound`,
  `Papers.«arxiv-2307.09419».exists_hMax_bound_isDiscreteLinearChebyshevVIESol`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`, Section 2):
  - Eq. (5) (lines 72–74): `integral_log_mul_chebThirdApprox`,
    `integral_log_mul_chebThirdApproxCorr`.
  - Eqs. (17)–(18) (lines 146–153): `cMatrixEntry`, `cMatrixEntryCorr`,
    `integral_log_mul_chebThirdApprox_eq_cMatrix`,
    `integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr`.
  - Eqs. (19)–(20) (lines 160–175): `IsDiscreteChebyshevVIESol`,
    `IsDiscreteLinearChebyshevVIESol`, `IsProductIntLinearChebyshevVIESol`.
  - Eq. (21) (line 171): `bWeight`, `bWeightCorr`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_09419

open scoped Polynomial NNReal

/-! ### Section 1: Eq. (5) Logarithmic Integral Reduction -/

section Eq5Reduction

private lemma intervalIntegrable_log_mul_W_shift (h η : ℝ) (r : ℕ) :
    IntervalIntegrable
      (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η))
      MeasureTheory.volume 0 (1 - η) := by
  have heq : (fun t : ℝ ↦ Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)) =
      fun t : ℝ ↦ Real.log (h / 2 * t) *
        ((Polynomial.Chebyshev.W ℝ r).comp (Polynomial.X + Polynomial.C η)).eval t := by
    ext t; simp
  rw [heq]
  exact intervalIntegrable_log_mul_poly (h / 2) 0 (1 - η)
    ((Polynomial.Chebyshev.W ℝ r).comp (Polynomial.X + Polynomial.C η))

private lemma integral_log_mul_sum_V_eq_logChebMoment {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (S : Finset ℕ) (a : ℕ → ℝ) {j : ℕ} (hj : j ≤ ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) *
          ∑ r ∈ S, a r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1) =
      (h / 2) * ∑ r ∈ S,
        (-1 : ℝ) ^ r * a r * logChebMoment h (chebLobattoEta ν j) r := by
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · have hβ_pos : 0 < chebLobattoBeta ν j := chebLobattoBeta_pos hν hj1 hj
    let c : ℝ := x₀ + chebLobattoBeta ν j * h
    let g : ℝ → ℝ := fun y ↦
      Real.log y * ∑ r ∈ S, a r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * ((c - y) - x₀) - 1)
    have hsub : (∫ x in x₀..c, Real.log (c - x) *
          ∑ r ∈ S, a r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)) =
        ∫ y in (0 : ℝ)..(c - x₀), g y := by
      have heq : (fun x : ℝ ↦ Real.log (c - x) *
            ∑ r ∈ S, a r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)) =
          fun x : ℝ ↦ g (c - x) := by ext x; simp [g]
      rw [heq, intervalIntegral.integral_comp_sub_left g c, sub_self]
    have hcx_sub : c - x₀ = chebLobattoBeta ν j * h := by dsimp only [c]; ring
    have hcx_pos : 0 < c - x₀ := by rw [hcx_sub]; exact mul_pos hβ_pos hh
    have h2β_pos : 0 < 2 * chebLobattoBeta ν j := mul_pos two_pos hβ_pos
    have h2β_eq : 2 * chebLobattoBeta ν j = 1 - chebLobattoEta ν j := by
      rw [chebLobattoBeta_eq_one_sub_eta_div_two]; ring
    have hmul : (∫ y in (0 : ℝ)..(c - x₀), g y) =
        (h / 2) * ∫ t in (0 : ℝ)..(1 - chebLobattoEta ν j), g ((h / 2) * t) := by
      have h1 := intervalIntegral.integral_comp_mul_left g (a := (0 : ℝ)) (b := 1) hcx_pos.ne'
      rw [mul_zero, mul_one, smul_eq_mul] at h1
      have h2 := intervalIntegral.integral_comp_div (fun u : ℝ ↦ g ((c - x₀) * u))
        (a := (0 : ℝ)) (b := 2 * chebLobattoBeta ν j) h2β_pos.ne'
      rw [zero_div, div_self h2β_pos.ne', smul_eq_mul] at h2
      have hg_arg : (fun t : ℝ ↦ g ((c - x₀) * (t / (2 * chebLobattoBeta ν j)))) =
          fun t : ℝ ↦ g ((h / 2) * t) := by
        ext t; congr 1; rw [hcx_sub]; field_simp [hβ_pos.ne']
      rw [hg_arg, h2β_eq] at h2
      calc ∫ y in (0 : ℝ)..(c - x₀), g y
          = (c - x₀) * ∫ u in (0 : ℝ)..1, g ((c - x₀) * u) := by
              rw [h1, ← mul_assoc, mul_inv_cancel₀ hcx_pos.ne', one_mul]
        _ = ((c - x₀) / (1 - chebLobattoEta ν j)) *
              ∫ t in (0 : ℝ)..(1 - chebLobattoEta ν j), g ((h / 2) * t) := by
              have hη_ne : 1 - chebLobattoEta ν j ≠ 0 := h2β_eq ▸ h2β_pos.ne'
              rw [h2]; field_simp [hη_ne]
        _ = (h / 2) * ∫ t in (0 : ℝ)..(1 - chebLobattoEta ν j), g ((h / 2) * t) := by
              rw [hcx_sub, ← h2β_eq]; field_simp [hβ_pos.ne']
    have hintegrand : (fun t : ℝ ↦ g ((h / 2) * t)) =
        fun t : ℝ ↦ ∑ r ∈ S, ((-1 : ℝ) ^ r * a r) *
          (Real.log (h / 2 * t) *
            (Polynomial.Chebyshev.W ℝ r).eval (t + chebLobattoEta ν j)) := by
      ext t; dsimp only [g]
      have harg : 2 / h * (c - h / 2 * t - x₀) - 1 = -(t + chebLobattoEta ν j) := by
        dsimp only [c]; rw [chebLobattoBeta_eq_one_sub_eta_div_two]; field_simp [hh.ne']; ring
      simp_rw [harg, Polynomial.Chebyshev.V_eval_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hint : ∀ r ∈ S, IntervalIntegrable
        (fun t : ℝ ↦ ((-1 : ℝ) ^ r * a r) *
          (Real.log (h / 2 * t) *
            (Polynomial.Chebyshev.W ℝ r).eval (t + chebLobattoEta ν j)))
        MeasureTheory.volume 0 (1 - chebLobattoEta ν j) :=
      fun r _ ↦ (intervalIntegrable_log_mul_W_shift h (chebLobattoEta ν j) r).const_mul _
    change (∫ x in x₀..c, Real.log (c - x) *
        ∑ r ∈ S, a r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)) = _
    rw [hsub, hmul, hintegrand, intervalIntegral.integral_finsetSum hint]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← logChebMoment_def]

/-- Eq. (5) integral reduction for `chebThirdApprox`. -/
theorem integral_log_mul_chebThirdApprox {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : ℕ → ℝ) {j : ℕ} (hj : j ≤ ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) * chebThirdApprox ν x₀ h u x =
      (h / 2) * ∑ r ∈ Finset.range (ν + 1),
        (-1 : ℝ) ^ r * chebThirdCoeff ν u r * logChebMoment h (chebLobattoEta ν j) r := by
  simp_rw [chebThirdApprox_def]
  exact integral_log_mul_sum_V_eq_logChebMoment hν x₀ hh (Finset.range (ν + 1))
    (chebThirdCoeff ν u) hj

/-- Eq. (5) integral reduction for the corrected degree-`< ν` interpolant `chebThirdApproxCorr`. -/
theorem integral_log_mul_chebThirdApproxCorr {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : ℕ → ℝ) {j : ℕ} (hj : j ≤ ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) * chebThirdApproxCorr ν x₀ h u x =
      (h / 2) * ∑ r ∈ Finset.range ν,
        (-1 : ℝ) ^ r * chebThirdCoeff ν u r * logChebMoment h (chebLobattoEta ν j) r := by
  simp_rw [chebThirdApproxCorr_def]
  exact integral_log_mul_sum_V_eq_logChebMoment hν x₀ hh (Finset.range ν) (chebThirdCoeff ν u) hj

end Eq5Reduction

/-! ### Section 2: Collocation Matrix `C`, Exact Product Integration, and Uniform Bounds -/

section CollocationMatrix

/-- Entry `c_{jk}` of the logarithmic collocation matrix `C` (Eq. (18)) on `[0, h]`. -/
def cMatrixEntry (ν : ℕ) (h : ℝ) (j k : ℕ) : ℝ :=
  (1 - chebLobattoEta ν k) /
      (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
    ∑ r ∈ Finset.range (ν + 1),
      (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)

/-- Definitional unfolding of `cMatrixEntry`. -/
theorem cMatrixEntry_def (ν : ℕ) (h : ℝ) (j k : ℕ) :
    cMatrixEntry ν h j k =
      (1 - chebLobattoEta ν k) /
          (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        ∑ r ∈ Finset.range (ν + 1),
          (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) := rfl

/-- Corrected collocation matrix entry `c_{jk}^{corr}` summed over `r ∈ range ν`. -/
def cMatrixEntryCorr (ν : ℕ) (h : ℝ) (j k : ℕ) : ℝ :=
  (1 - chebLobattoEta ν k) /
      (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
    ∑ r ∈ Finset.range ν,
      (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)

/-- Definitional unfolding of `cMatrixEntryCorr`. -/
theorem cMatrixEntryCorr_def (ν : ℕ) (h : ℝ) (j k : ℕ) :
    cMatrixEntryCorr ν h j k =
      (1 - chebLobattoEta ν k) /
          (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        ∑ r ∈ Finset.range ν,
          (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) := rfl

@[simp, grind =]
theorem cMatrixEntry_zero_col (ν : ℕ) (h : ℝ) (j : ℕ) : cMatrixEntry ν h j 0 = 0 := by
  simp [cMatrixEntry_def]

@[simp, grind =]
theorem cMatrixEntryCorr_zero_col (ν : ℕ) (h : ℝ) (j : ℕ) : cMatrixEntryCorr ν h j 0 = 0 := by
  simp [cMatrixEntryCorr_def]

@[simp, grind =]
theorem cMatrixEntry_zero_row (ν : ℕ) (h : ℝ) (k : ℕ) : cMatrixEntry ν h 0 k = 0 := by
  simp [cMatrixEntry_def]

@[simp, grind =]
theorem cMatrixEntryCorr_zero_row (ν : ℕ) (h : ℝ) (k : ℕ) : cMatrixEntryCorr ν h 0 k = 0 := by
  simp [cMatrixEntryCorr_def]

private lemma doublePrimeSum_eq_sum_range {ν : ℕ} (hν : 1 ≤ ν) (g : ℕ → ℝ) :
    doublePrimeSum ν g =
      ∑ k ∈ Finset.range (ν + 1),
        (1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) * g k := by
  have hw0 : (1 / (1 + (if (0 : ℕ) = 0 then (1 : ℝ) else 0) +
      (if (0 : ℕ) = ν then 1 else 0))) = 1 / 2 := by
    simp [show (0 : ℕ) ≠ ν by omega]; norm_num
  have hwnu : (1 / (1 + (if ν = 0 then (1 : ℝ) else 0) +
      (if ν = ν then 1 else 0))) = 1 / 2 := by
    simp [show ν ≠ 0 by omega]; norm_num
  have hw_mid : ∀ k ∈ Finset.Ioo 0 ν,
      (1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) = 1 := fun k hk ↦ by
    rw [Finset.mem_Ioo] at hk; simp [show k ≠ 0 by omega, show k ≠ ν by omega]
  have hrange : Finset.range ν = insert 0 (Finset.Ioo 0 ν) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
  rw [Finset.sum_range_succ, hrange, Finset.sum_insert (by simp), hw0, hwnu, doublePrimeSum_def]
  have hmid : ∑ k ∈ Finset.Ioo 0 ν,
      (1 / (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0))) * g k =
      ∑ k ∈ Finset.Ioo 0 ν, g k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hw_mid k hk, one_mul]
  rw [hmid]

private lemma chebThirdCoeff_eq_sum_range {ν : ℕ} (hν : 1 ≤ ν) (u : ℕ → ℝ) (r : ℕ) :
    chebThirdCoeff ν u r =
      ∑ k ∈ Finset.range (ν + 1),
        (1 / ((ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0)))) *
          ((1 - chebLobattoEta ν k) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k) := by
  rw [chebThirdCoeff_def, doublePrimeSum_eq_sum_range hν, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hν0 : (ν : ℝ) ≠ 0 := by positivity
  have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
    split_ifs <;> positivity
  field_simp [hν0, hd]

private lemma half_mul_sum_chebThirdCoeff_eq {ν : ℕ} (hν : 1 ≤ ν) (h : ℝ) (u : ℕ → ℝ)
    (S : Finset ℕ) (α : ℕ → ℝ) :
    (h / 2) * ∑ r ∈ S, (-1 : ℝ) ^ r * chebThirdCoeff ν u r * α r =
      h * ∑ k ∈ Finset.range (ν + 1),
        ((1 - chebLobattoEta ν k) /
            (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
          ∑ r ∈ S,
            (-1 : ℝ) ^ r * α r *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)) * u k := by
  have h1 : ∑ r ∈ S, (-1 : ℝ) ^ r * chebThirdCoeff ν u r * α r =
      ∑ k ∈ Finset.range (ν + 1), ∑ r ∈ S,
        (-1 : ℝ) ^ r *
          ((1 / ((ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0)))) *
            ((1 - chebLobattoEta ν k) *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k)) * α r := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [chebThirdCoeff_eq_sum_range hν, Finset.mul_sum, Finset.sum_mul]
  rw [h1, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hν0 : (ν : ℝ) ≠ 0 := by positivity
  have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
    split_ifs <;> positivity
  field_simp [hν0, hd]

/-- Eq. (17) matrix representation for `chebThirdApprox` using `cMatrixEntry`. -/
theorem integral_log_mul_chebThirdApprox_eq_cMatrix {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) {j : ℕ} (hj : j ≤ ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) * chebThirdApprox ν x₀ h u x =
      h * ∑ k ∈ Finset.range (ν + 1), cMatrixEntry ν h j k * u k := by
  rw [integral_log_mul_chebThirdApprox hν x₀ hh u hj,
    half_mul_sum_chebThirdCoeff_eq hν h u (Finset.range (ν + 1))
      (fun r ↦ logChebMoment h (chebLobattoEta ν j) r)]
  simp only [cMatrixEntry_def]

/-- Eq. (17) matrix representation for `chebThirdApproxCorr` using `cMatrixEntryCorr`. -/
theorem integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (u : ℕ → ℝ) {j : ℕ} (hj : j ≤ ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) * chebThirdApproxCorr ν x₀ h u x =
      h * ∑ k ∈ Finset.range (ν + 1), cMatrixEntryCorr ν h j k * u k := by
  rw [integral_log_mul_chebThirdApproxCorr hν x₀ hh u hj,
    half_mul_sum_chebThirdCoeff_eq hν h u (Finset.range ν)
      (fun r ↦ logChebMoment h (chebLobattoEta ν j) r)]
  simp only [cMatrixEntryCorr_def]

/-- Exact logarithmic product integration via `cMatrixEntryCorr` for polynomials of degree `< ν`. -/
theorem integral_log_mul_poly_eq_cMatrixCorr {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : j ≤ ν) {p : ℝ[X]} (hp : p.degree < ν) :
    ∫ x in x₀..(x₀ + chebLobattoBeta ν j * h),
        Real.log (x₀ + chebLobattoBeta ν j * h - x) * p.eval x =
      h * ∑ k ∈ Finset.range (ν + 1),
        cMatrixEntryCorr ν h j k * p.eval (x₀ + chebLobattoBeta ν k * h) := by
  have hrepro : (fun x : ℝ ↦ Real.log (x₀ + chebLobattoBeta ν j * h - x) * p.eval x) =
      fun x : ℝ ↦ Real.log (x₀ + chebLobattoBeta ν j * h - x) *
        chebThirdApproxCorr ν x₀ h (fun k ↦ p.eval (x₀ + chebLobattoBeta ν k * h)) x := by
    ext x; rw [chebThirdApproxCorr_eq_of_degree_lt hν hh.ne' hp x]
  rw [hrepro]
  exact integral_log_mul_chebThirdApproxCorr_eq_cMatrixCorr hν x₀ hh _ hj

private lemma abs_eval_U_le_of_mem_Icc (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval x| ≤ (n : ℝ) + 1 := by
  let θ : ℝ := Real.arccos x
  rw [← Real.cos_arccos hx.1 hx.2]
  by_cases hsin : Real.sin θ = 0
  · have hcos_sq : (Real.cos θ) ^ 2 = 1 := by
      have hsq := Real.sin_sq_add_cos_sq θ
      rw [hsin, zero_pow two_ne_zero, zero_add] at hsq; exact hsq
    rcases sq_eq_one_iff.mp hcos_sq with h1 | hm1
    · rw [h1, Polynomial.Chebyshev.U_eval_one, abs_of_nonneg (by positivity)]; simp
    · rw [hm1, Polynomial.Chebyshev.U_eval_neg_one, Int.cast_negOnePow_natCast,
        abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (by positivity)]; simp
  · induction n with
    | zero => simp
    | succ k ih =>
      have hsin_step :
          (Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval (Real.cos θ) =
            (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ +
              Real.cos (((k : ℝ) + 1) * θ) := by
        apply mul_right_cancel₀ hsin
        have hU0 := Polynomial.Chebyshev.U_real_cos θ (k : ℤ)
        have hU1 := Polynomial.Chebyshev.U_real_cos θ ((k + 1 : ℕ) : ℤ)
        rw [show (((k + 1 : ℕ) : ℤ) + 1 : ℝ) * θ = ((k : ℝ) + 1) * θ + θ by push_cast; ring]
          at hU1
        rw [show ((k : ℤ) + 1 : ℝ) * θ = ((k : ℝ) + 1) * θ by push_cast; ring] at hU0
        rw [hU1, Real.sin_add, ← hU0]; ring
      rw [hsin_step]
      have htri := abs_add_le
        ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ)
        (Real.cos (((k : ℝ) + 1) * θ))
      have hterm1 : |(Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.cos θ| ≤
          (k : ℝ) + 1 := by
        rw [abs_mul]
        exact (mul_le_mul ih (Real.abs_cos_le_one θ) (abs_nonneg _) (by positivity)).trans_eq
          (mul_one _)
      have hterm2 := Real.abs_cos_le_one (((k : ℝ) + 1) * θ)
      push_cast; linarith

private lemma abs_eval_W_le_of_mem_Icc (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.W ℝ r).eval x| ≤ 2 * (r : ℝ) + 1 := by
  cases r with
  | zero => simp
  | succ k =>
    rw [Polynomial.Chebyshev.W_eq_U_add, Polynomial.eval_add]
    have htri := abs_add_le
      ((Polynomial.Chebyshev.U ℝ ((k + 1 : ℕ) : ℤ)).eval x)
      ((Polynomial.Chebyshev.U ℝ (k : ℤ)).eval x)
    have h1 := abs_eval_U_le_of_mem_Icc (k + 1) hx
    have h0 := abs_eval_U_le_of_mem_Icc k hx
    push_cast at htri h1 ⊢; linarith

private lemma abs_eval_V_le_of_mem_Icc (r : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Polynomial.Chebyshev.V ℝ r).eval x| ≤ 2 * (r : ℝ) + 1 := by
  have heq : (Polynomial.Chebyshev.V ℝ r).eval x =
      (-1 : ℝ) ^ r * (Polynomial.Chebyshev.W ℝ r).eval (-x) := by
    simpa [neg_neg] using Polynomial.Chebyshev.V_eval_neg ℝ r (-x)
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_eval_W_le_of_mem_Icc r ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Explicit uniform bound on `logChebMoment`: for `0 < h` and `η ∈ [-1, 1]`,
`|I_r(h, η)| ≤ 2 * (2 * r + 1) * (1 + |log h|)`. -/
theorem abs_logChebMoment_le_const {h η : ℝ} (hh : 0 < h) (hη : η ∈ Set.Icc (-1 : ℝ) 1)
    (r : ℕ) :
    |logChebMoment h η r| ≤ 2 * (2 * (r : ℝ) + 1) * (1 + |Real.log h|) := by
  have h0_le : 0 ≤ 1 - η := sub_nonneg.mpr hη.2
  have h_le_two : 1 - η ≤ 2 := by linarith [hη.1]
  let M_W : ℝ := 2 * (r : ℝ) + 1
  let g : ℝ → ℝ := fun t ↦ (|Real.log h| - Real.log (t / 2)) * M_W
  have hf_int := intervalIntegrable_log_mul_W_shift h η r
  have hg_int_two : IntervalIntegrable g MeasureTheory.volume 0 2 := by
    have heq : g = fun t : ℝ ↦
        |Real.log h| * M_W - Real.log ((1 / 2 : ℝ) * t) * (Polynomial.C M_W).eval t := by
      ext t; dsimp only [g]; rw [show (1 / 2 : ℝ) * t = t / 2 by ring, Polynomial.eval_C]; ring
    rw [heq]
    exact intervalIntegrable_const.sub
      (intervalIntegrable_log_mul_poly (1 / 2) 0 2 (Polynomial.C M_W))
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 (1 - η) :=
    hg_int_two.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2) ▸ ⟨h0_le, h_le_two⟩))
  have hpoint : ∀ t ∈ Set.Ioo (0 : ℝ) (1 - η),
      |Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)| ≤ g t := by
    intro t ht
    have ht_half_pos : 0 < t / 2 := half_pos ht.1
    have hlog_nonpos : Real.log (t / 2) ≤ 0 :=
      Real.log_nonpos ht_half_pos.le (by linarith [ht.2, h_le_two])
    have hlog_eq : Real.log (h / 2 * t) = Real.log h + Real.log (t / 2) := by
      rw [show h / 2 * t = h * (t / 2) by ring]; exact Real.log_mul hh.ne' ht_half_pos.ne'
    have hlog_abs : |Real.log (h / 2 * t)| ≤ |Real.log h| - Real.log (t / 2) := by
      rw [hlog_eq]
      calc |Real.log h + Real.log (t / 2)| ≤ |Real.log h| + |Real.log (t / 2)| := abs_add_le _ _
        _ = |Real.log h| - Real.log (t / 2) := by rw [abs_of_nonpos hlog_nonpos]; ring
    have hW := abs_eval_W_le_of_mem_Icc r (x := t + η)
      ⟨by linarith [hη.1, ht.1], by linarith [ht.2]⟩
    rw [abs_mul]
    exact mul_le_mul hlog_abs hW (abs_nonneg _) (by linarith [abs_nonneg (Real.log h)])
  have hg_nonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) 2)] g := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr (MeasureTheory.ae_of_all _ ?_)
    intro t ht
    have hlog_nonpos : Real.log (t / 2) ≤ 0 :=
      Real.log_nonpos (half_pos ht.1).le (by linarith [ht.2])
    exact mul_nonneg (by linarith [abs_nonneg (Real.log h)]) (by dsimp [M_W]; positivity)
  have hcalc_two : ∫ t in (0 : ℝ)..2, g t = 2 * M_W * (1 + |Real.log h|) := by
    have hsplit : g = fun t : ℝ ↦
        |Real.log h| * M_W - M_W * (Real.log ((1 / 2 : ℝ) * t) * t ^ 0) := by
      ext t; dsimp only [g]; rw [pow_zero, mul_one, show (1 / 2 : ℝ) * t = t / 2 by ring]; ring
    have hlog_int : IntervalIntegrable (fun t : ℝ ↦ Real.log ((1 / 2 : ℝ) * t) * t ^ 0)
        MeasureTheory.volume 0 2 := by
      convert intervalIntegrable_log_mul_poly (1 / 2) 0 2 (Polynomial.X ^ 0); simp
    rw [hsplit, intervalIntegral.integral_sub intervalIntegrable_const (hlog_int.const_mul M_W),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_log_mul_pow (1 / 2) 2 (by norm_num) (by norm_num) 0]
    norm_num; ring
  rw [logChebMoment_def]
  calc |∫ t in (0 : ℝ)..(1 - η),
        Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)|
      ≤ ∫ t in (0 : ℝ)..(1 - η),
          |Real.log (h / 2 * t) * (Polynomial.Chebyshev.W ℝ r).eval (t + η)| :=
        intervalIntegral.abs_integral_le_integral_abs h0_le
    _ ≤ ∫ t in (0 : ℝ)..(1 - η), g t :=
        intervalIntegral.integral_mono_on_of_le_Ioo h0_le hf_int.norm hg_int hpoint
    _ ≤ ∫ t in (0 : ℝ)..2, g t :=
        intervalIntegral.integral_mono_interval le_rfl h0_le h_le_two hg_nonneg hg_int_two
    _ = 2 * (2 * (r : ℝ) + 1) * (1 + |Real.log h|) := hcalc_two

/-- Existence of a uniform logarithmic bound on `logChebMoment h η r` for `0 < h` and
`η ∈ [-1, 1]`. -/
theorem abs_logChebMoment_le (r : ℕ) :
    ∃ M > 0, ∀ {h η : ℝ}, 0 < h → η ∈ Set.Icc (-1 : ℝ) 1 →
      |logChebMoment h η r| ≤ M * (1 + |Real.log h|) :=
  ⟨2 * (2 * (r : ℝ) + 1), by positivity, fun hh hη ↦ abs_logChebMoment_le_const hh hη r⟩

private lemma exists_bound_sum_abs_cMatrix_aux (ν : ℕ) (S : Finset ℕ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ j : ℕ,
      (∑ k ∈ Finset.range (ν + 1),
        |(1 - chebLobattoEta ν k) /
            (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
          ∑ r ∈ S,
            (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)|) ≤
        C * (1 + |Real.log h|) := by
  let B : ℝ := ∑ r ∈ S, 2 * (2 * (r : ℝ) + 1) ^ 2
  refine ⟨((ν : ℝ) + 1) * (B + 1), by positivity, fun {h} hh j ↦ ?_⟩
  have hsum_le : ∀ k ∈ Finset.range (ν + 1),
      |(1 - chebLobattoEta ν k) /
          (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        ∑ r ∈ S,
          (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)| ≤
        (B + 1) * (1 + |Real.log h|) := by
    intro k _
    have hpref : |(1 - chebLobattoEta ν k) /
        (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0)))| ≤ 1 := by
      rcases Nat.eq_zero_or_pos ν with rfl | hν
      · simp
      · have heta := chebLobattoEta_mem_Icc ν k
        have hν1 : (1 : ℝ) ≤ (ν : ℝ) := by exact_mod_cast hν
        have hfac : (1 : ℝ) ≤ 1 + (if k = 0 then (1 : ℝ) else 0) +
            (if k = ν then 1 else 0) := by split_ifs <;> norm_num
        have hden_ge : 2 ≤ 2 * (ν : ℝ) *
            (1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0)) := by nlinarith
        rw [abs_of_nonneg (div_nonneg (by linarith [heta.2]) (by linarith))]
        exact (div_le_one (by linarith)).mpr (by linarith [heta.1])
    have hinner : |∑ r ∈ S, (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
          (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)| ≤
        B * (1 + |Real.log h|) := by
      calc |∑ r ∈ S, (-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)|
          ≤ ∑ r ∈ S, |(-1 : ℝ) ^ r * logChebMoment h (chebLobattoEta ν j) r *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ S, 2 * (2 * (r : ℝ) + 1) ^ 2 * (1 + |Real.log h|) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hI := abs_logChebMoment_le_const hh (chebLobattoEta_mem_Icc ν j) r
            have hV := abs_eval_V_le_of_mem_Icc r (chebLobattoNode_mem_Icc ν k)
            rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            exact (mul_le_mul hI hV (abs_nonneg _) (by positivity)).trans_eq (by ring)
        _ = B * (1 + |Real.log h|) := by rw [← Finset.sum_mul]
    rw [abs_mul]
    calc _ ≤ 1 * (B * (1 + |Real.log h|)) := mul_le_mul hpref hinner (abs_nonneg _) zero_le_one
      _ ≤ (B + 1) * (1 + |Real.log h|) := by nlinarith [abs_nonneg (Real.log h)]
  calc _ ≤ ∑ _k ∈ Finset.range (ν + 1), (B + 1) * (1 + |Real.log h|) :=
        Finset.sum_le_sum hsum_le
    _ = ((ν : ℝ) + 1) * (B + 1) * (1 + |Real.log h|) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Uniform logarithmic `ℓ¹`-row bound for `cMatrixEntryCorr`. -/
theorem exists_bound_sum_abs_cMatrixEntryCorr (ν : ℕ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ j ≤ ν,
      ∑ k ∈ Finset.range (ν + 1), |cMatrixEntryCorr ν h j k| ≤ C * (1 + |Real.log h|) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_sum_abs_cMatrix_aux ν (Finset.range ν)
  exact ⟨C, hC, fun hh j _ ↦ by simpa only [cMatrixEntryCorr_def] using hbound hh j⟩

/-- Uniform logarithmic `ℓ¹`-row bound for `cMatrixEntry`. -/
theorem exists_bound_sum_abs_cMatrixEntry (ν : ℕ) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ j ≤ ν,
      ∑ k ∈ Finset.range (ν + 1), |cMatrixEntry ν h j k| ≤ C * (1 + |Real.log h|) := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_sum_abs_cMatrix_aux ν (Finset.range (ν + 1))
  exact ⟨C, hC, fun hh j _ ↦ by simpa only [cMatrixEntry_def] using hbound hh j⟩

end CollocationMatrix

/-! ### Section 3: Quadrature Weights `b_{ν k}` (Eq. (21)) and Exact Polynomial Quadrature -/

section QuadratureWeights

/-- Quadrature weight `b_{ν k}` from Eq. (21), summed over `r ∈ Finset.Icc 1 ν`. -/
def bWeight (ν k : ℕ) : ℝ :=
  (1 - chebLobattoEta ν k) /
      (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
    (2 + ∑ r ∈ Finset.Icc 1 ν,
      (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / ((r : ℝ) * ((r : ℝ) + 1))) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k))

/-- Definitional unfolding of `bWeight`. -/
theorem bWeight_def (ν k : ℕ) :
    bWeight ν k =
      (1 - chebLobattoEta ν k) /
          (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        (2 + ∑ r ∈ Finset.Icc 1 ν,
          (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / ((r : ℝ) * ((r : ℝ) + 1))) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)) := rfl

/-- Corrected quadrature weight `b_{ν k}^{corr}` summed over `r ∈ Finset.Ico 1 ν`. -/
def bWeightCorr (ν k : ℕ) : ℝ :=
  (1 - chebLobattoEta ν k) /
      (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
    (2 + ∑ r ∈ Finset.Ico 1 ν,
      (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / ((r : ℝ) * ((r : ℝ) + 1))) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k))

/-- Definitional unfolding of `bWeightCorr`. -/
theorem bWeightCorr_def (ν k : ℕ) :
    bWeightCorr ν k =
      (1 - chebLobattoEta ν k) /
          (2 * (ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        (2 + ∑ r ∈ Finset.Ico 1 ν,
          (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / ((r : ℝ) * ((r : ℝ) + 1))) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)) := rfl

@[simp, grind =]
theorem bWeight_zero (ν : ℕ) : bWeight ν 0 = 0 := by simp [bWeight_def]

@[simp, grind =]
theorem bWeightCorr_zero (ν : ℕ) : bWeightCorr ν 0 = 0 := by simp [bWeightCorr_def]

/-- Exact integral on `[0, 1]` of the shifted third-kind Chebyshev polynomial `V_r(2 * t - 1)`. -/
theorem integral_V_two_mul_sub_one_zero_one (r : ℕ) :
    ∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1) =
      if r = 0 then 1
      else ((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / (2 * (r : ℝ) * ((r : ℝ) + 1)) := by
  have hlink : (∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)) =
      (1 / 2 : ℝ) * (-1 : ℝ) ^ r * chebFourthShiftIntegral (-1) r := by
    let g : ℝ → ℝ := fun y ↦ (Polynomial.Chebyshev.V ℝ r).eval (1 - 2 * y)
    have hsub : (∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)) =
        ∫ y in (0 : ℝ)..1, g y := by
      have heq : (fun t : ℝ ↦ (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)) =
          fun t : ℝ ↦ g (1 - t) := by ext t; dsimp only [g]; congr 1; ring
      rw [heq, intervalIntegral.integral_comp_sub_left g 1, sub_self, sub_zero]
    have hneg : g =
        fun y : ℝ ↦ (-1 : ℝ) ^ r * (Polynomial.Chebyshev.W ℝ r).eval (2 * y + (-1)) := by
      ext y; dsimp only [g]
      rw [show 1 - 2 * y = -(2 * y + (-1)) by ring, Polynomial.Chebyshev.V_eval_neg]
    have hmul : (∫ y in (0 : ℝ)..1, (Polynomial.Chebyshev.W ℝ r).eval (2 * y + (-1))) =
        (1 / 2 : ℝ) * chebFourthShiftIntegral (-1) r := by
      have hcomp := intervalIntegral.integral_comp_mul_left
        (fun s : ℝ ↦ (Polynomial.Chebyshev.W ℝ r).eval (s + (-1)))
        (a := (0 : ℝ)) (b := 1) (by norm_num : (2 : ℝ) ≠ 0)
      rw [mul_zero, mul_one, smul_eq_mul] at hcomp
      rw [hcomp, show (2 : ℝ) = 1 - (-1 : ℝ) by norm_num, ← chebFourthShiftIntegral_def]; ring
    rw [hsub, hneg, intervalIntegral.integral_const_mul, hmul]; ring
  rw [hlink]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [chebFourthShiftIntegral_zero]; norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have hQ := chebFourthShiftIntegral_eq hr (-1)
    rw [Polynomial.Chebyshev.W_eval_neg_one, Polynomial.Chebyshev.W_eval_neg_one,
      Polynomial.Chebyshev.W_eval_neg_one] at hQ
    have hpow_p : (-1 : ℝ) ^ (r + 1) = -(-1 : ℝ) ^ r := by rw [pow_succ]; ring
    have hpow_m : (-1 : ℝ) ^ (r - 1) = -(-1 : ℝ) ^ r := by
      have hs : r = (r - 1) + 1 := by omega
      conv_rhs => rw [hs, pow_succ]
      ring
    rw [hpow_p, hpow_m] at hQ
    have hQ_clean : 2 * (r : ℝ) * ((r : ℝ) + 1) * chebFourthShiftIntegral (-1) r =
        2 * (2 * (r : ℝ) + 1) - 2 * (-1 : ℝ) ^ r := by linarith
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
    have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by rw [← mul_pow]; norm_num
    apply mul_left_cancel₀ (show 2 * (r : ℝ) * ((r : ℝ) + 1) ≠ 0 by positivity)
    calc 2 * (r : ℝ) * ((r : ℝ) + 1) *
          ((1 / 2 : ℝ) * (-1 : ℝ) ^ r * chebFourthShiftIntegral (-1) r)
        = (1 / 2 : ℝ) * (-1 : ℝ) ^ r *
            (2 * (r : ℝ) * ((r : ℝ) + 1) * chebFourthShiftIntegral (-1) r) := by ring
      _ = (1 / 2 : ℝ) * (-1 : ℝ) ^ r * (2 * (2 * (r : ℝ) + 1) - 2 * (-1 : ℝ) ^ r) := by
          rw [hQ_clean]
      _ = (-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1 := by linear_combination -hsq
      _ = 2 * (r : ℝ) * ((r : ℝ) + 1) *
            (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))) := by
          field_simp [hr0, hr1]

/-- Exact quadrature via `bWeightCorr`: for `1 ≤ ν`, `0 < h`, and `p.degree < ν`,
`∫ x in x₀..(x₀ + h), p.eval x = h * ∑ k, bWeightCorr ν k * p.eval (x₀ + β_k * h)`. -/
theorem integral_poly_eq_bWeightCorr {ν : ℕ} (hν : 1 ≤ ν) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    {p : ℝ[X]} (hp : p.degree < ν) :
    ∫ x in x₀..(x₀ + h), p.eval x =
      h * ∑ k ∈ Finset.range (ν + 1),
        bWeightCorr ν k * p.eval (x₀ + chebLobattoBeta ν k * h) := by
  let u : ℕ → ℝ := fun k ↦ p.eval (x₀ + chebLobattoBeta ν k * h)
  have hrepro : (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ chebThirdApproxCorr ν x₀ h u x := by
    ext x; exact (chebThirdApproxCorr_eq_of_degree_lt hν hh.ne' hp x).symm
  have hsub : (∫ x in x₀..(x₀ + h), chebThirdApproxCorr ν x₀ h u x) =
      h * ∫ t in (0 : ℝ)..1, chebThirdApproxCorr ν x₀ h u (x₀ + h * t) := by
    have h1 := intervalIntegral.integral_comp_add_left
      (fun y : ℝ ↦ chebThirdApproxCorr ν x₀ h u y) (a := (0 : ℝ)) (b := h) x₀
    rw [add_zero] at h1
    have h2 := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦ chebThirdApproxCorr ν x₀ h u (x₀ + y)) (a := (0 : ℝ)) (b := 1) hh.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at h2
    rw [← h1, h2, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul]
  have harg : ∀ t : ℝ, chebThirdApproxCorr ν x₀ h u (x₀ + h * t) =
      ∑ r ∈ Finset.range ν,
        chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1) := by
    intro t; rw [chebThirdApproxCorr_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_; congr 2; field_simp [hh.ne']; ring
  have hint : ∀ r ∈ Finset.range ν, IntervalIntegrable
      (fun t : ℝ ↦ chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1))
      MeasureTheory.volume 0 1 := fun r _ ↦
    (((Polynomial.Chebyshev.V ℝ r).continuous.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).const_mul _).intervalIntegrable
      0 1
  have hstep1 : (∫ x in x₀..(x₀ + h), p.eval x) =
      h * ∑ r ∈ Finset.range ν, chebThirdCoeff ν u r *
        ∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1) := by
    rw [hrepro, hsub]; simp_rw [harg]; rw [intervalIntegral.integral_finsetSum hint]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_const_mul _ _
  have hweight_sum : ∀ k : ℕ,
      (1 - chebLobattoEta ν k) /
          ((ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0))) *
        ∑ r ∈ Finset.range ν,
          (∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) =
        bWeightCorr ν k := by
    intro k
    have hrange : Finset.range ν = insert 0 (Finset.Ico 1 ν) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hsplit_r : ∑ r ∈ Finset.range ν,
        (∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)) *
          (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) =
        1 + ∑ r ∈ Finset.Ico 1 ν,
          (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) := by
      rw [hrange, Finset.sum_insert (by simp), integral_V_two_mul_sub_one_zero_one 0]
      simp only [↓reduceIte, Polynomial.Chebyshev.V_zero, Polynomial.eval_one, mul_one]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      rw [integral_V_two_mul_sub_one_zero_one r, ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    have h2_sum : (2 : ℝ) *
        (1 + ∑ r ∈ Finset.Ico 1 ν,
          (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / (2 * (r : ℝ) * ((r : ℝ) + 1))) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)) =
        2 + ∑ r ∈ Finset.Ico 1 ν,
          (((-1 : ℝ) ^ r * (2 * (r : ℝ) + 1) - 1) / ((r : ℝ) * ((r : ℝ) + 1))) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) := by
      rw [mul_add, mul_one, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_Ico] at hr
      have hr0 : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hr0, hr1]
    rw [hsplit_r, bWeightCorr_def, ← h2_sum]
    have hν0 : (ν : ℝ) ≠ 0 := by positivity
    have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
      split_ifs <;> positivity
    field_simp [hν0, hd]
  rw [hstep1]; congr 1
  calc ∑ r ∈ Finset.range ν, chebThirdCoeff ν u r *
        ∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1)
      = ∑ r ∈ Finset.range ν, ∑ k ∈ Finset.range (ν + 1),
          (1 / ((ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0)))) *
            ((1 - chebLobattoEta ν k) *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k) *
            ∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [chebThirdCoeff_eq_sum_range hν, Finset.sum_mul]
    _ = ∑ k ∈ Finset.range (ν + 1), ∑ r ∈ Finset.range ν,
          (1 / ((ν : ℝ) * (1 + (if k = 0 then 1 else 0) + (if k = ν then 1 else 0)))) *
            ((1 - chebLobattoEta ν k) *
              (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k) *
            ∫ t in (0 : ℝ)..1, (Polynomial.Chebyshev.V ℝ r).eval (2 * t - 1) := Finset.sum_comm
    _ = ∑ k ∈ Finset.range (ν + 1), bWeightCorr ν k * u k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← hweight_sum k, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ ↦ by
            have hν0 : (ν : ℝ) ≠ 0 := by positivity
            have hd : 1 + (if k = 0 then (1 : ℝ) else 0) + (if k = ν then 1 else 0) ≠ 0 := by
              split_ifs <;> positivity
            field_simp [hν0, hd]

/-- Witness showing that at `ν = 1`, `∑ k ∈ Finset.range 2, bWeight 1 k = 0 ≠ 1`. -/
theorem sum_bWeight_one_ne_one :
    ∑ k ∈ Finset.range (1 + 1), bWeight 1 k = 0 ∧ (0 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  rw [Finset.sum_range_succ, Finset.sum_range_one, bWeight_zero, zero_add, bWeight_def,
    Finset.Icc_self, Finset.sum_singleton, chebLobattoNode_self le_rfl]
  simp; norm_num

end QuadratureWeights

/-! ### Section 4: Discrete Chebyshev–Volterra Schemes and Local Unique Solvability -/

section DiscreteSchemes

/-- Discrete Chebyshev–Volterra collocation scheme (Eq. (20)) on a mesh partition `P` of
`[0, X]`. -/
def IsDiscreteChebyshevVIESol {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (k : ℝ → ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) : Prop :=
  u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
    (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
    ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
      u i j = f (P.collocPoint ν i j) +
        (∑ l : Fin P.N,
          if (l : ℕ) < (i : ℕ) then
            P.step l * ∑ m ∈ Finset.range (ν + 1),
              bWeight ν m * Real.log (P.collocPoint ν i j - P.collocPoint ν l m) *
                k (P.collocPoint ν i j) (P.collocPoint ν l m) (u l m)
          else 0) +
        P.step i * ∑ m ∈ Finset.range (ν + 1),
          cMatrixEntry ν (P.step i) j m *
            k (P.collocPoint ν i j) (P.collocPoint ν i m) (u i m)

/-- Definitional unfolding of `IsDiscreteChebyshevVIESol`. -/
theorem isDiscreteChebyshevVIESol_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (k : ℝ → ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsDiscreteChebyshevVIESol P ν f k u =
      (u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
        (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
        ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
          u i j = f (P.collocPoint ν i j) +
            (∑ l : Fin P.N,
              if (l : ℕ) < (i : ℕ) then
                P.step l * ∑ m ∈ Finset.range (ν + 1),
                  bWeight ν m * Real.log (P.collocPoint ν i j - P.collocPoint ν l m) *
                    k (P.collocPoint ν i j) (P.collocPoint ν l m) (u l m)
              else 0) +
            P.step i * ∑ m ∈ Finset.range (ν + 1),
              cMatrixEntry ν (P.step i) j m *
                k (P.collocPoint ν i j) (P.collocPoint ν i m) (u i m)) := rfl

/-- Characterization of `IsDiscreteChebyshevVIESol`. -/
theorem isDiscreteChebyshevVIESol_iff {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (k : ℝ → ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsDiscreteChebyshevVIESol P ν f k u ↔
      u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
        (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
        ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
          u i j = f (P.collocPoint ν i j) +
            (∑ l : Fin P.N,
              if (l : ℕ) < (i : ℕ) then
                P.step l * ∑ m ∈ Finset.range (ν + 1),
                  bWeight ν m * Real.log (P.collocPoint ν i j - P.collocPoint ν l m) *
                    k (P.collocPoint ν i j) (P.collocPoint ν l m) (u l m)
              else 0) +
            P.step i * ∑ m ∈ Finset.range (ν + 1),
              cMatrixEntry ν (P.step i) j m *
                k (P.collocPoint ν i j) (P.collocPoint ν i m) (u i m) := Iff.rfl

/-- Specialization of `IsDiscreteChebyshevVIESol` to the linear kernel `k x s z = K x s * z`. -/
def IsDiscreteLinearChebyshevVIESol {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) : Prop :=
  IsDiscreteChebyshevVIESol P ν f (fun x s z ↦ K x s * z) u

/-- Definitional unfolding of `IsDiscreteLinearChebyshevVIESol`. -/
theorem isDiscreteLinearChebyshevVIESol_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsDiscreteLinearChebyshevVIESol P ν f K u =
      IsDiscreteChebyshevVIESol P ν f (fun x s z ↦ K x s * z) u := rfl

/-- Characterization of `IsDiscreteLinearChebyshevVIESol` in expanded form. -/
@[simp, grind =]
theorem isDiscreteLinearChebyshevVIESol_iff {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsDiscreteLinearChebyshevVIESol P ν f K u ↔
      u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
        (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
        ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
          u i j = f (P.collocPoint ν i j) +
            (∑ l : Fin P.N,
              if (l : ℕ) < (i : ℕ) then
                P.step l * ∑ m ∈ Finset.range (ν + 1),
                  bWeight ν m * Real.log (P.collocPoint ν i j - P.collocPoint ν l m) *
                    (K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m)
              else 0) +
            P.step i * ∑ m ∈ Finset.range (ν + 1),
              cMatrixEntry ν (P.step i) j m *
                (K (P.collocPoint ν i j) (P.collocPoint ν i m) * u i m) := Iff.rfl

/-- Corrected product-integration linear Chebyshev–Volterra scheme using exact logarithmic
integrals of `chebThirdApproxCorr` on history subintervals and `cMatrixEntryCorr` locally. -/
def IsProductIntLinearChebyshevVIESol {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) : Prop :=
  u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
    (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
    ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
      u i j = f (P.collocPoint ν i j) +
        (∑ l : Fin P.N,
          if (l : ℕ) < (i : ℕ) then
            ∫ s in (P.x l.castSucc)..(P.x l.succ),
              Real.log (P.collocPoint ν i j - s) *
                chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                  (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m) s
          else 0) +
        P.step i * ∑ m ∈ Finset.range (ν + 1),
          cMatrixEntryCorr ν (P.step i) j m *
            (K (P.collocPoint ν i j) (P.collocPoint ν i m) * u i m)

/-- Definitional unfolding of `IsProductIntLinearChebyshevVIESol`. -/
theorem isProductIntLinearChebyshevVIESol_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsProductIntLinearChebyshevVIESol P ν f K u =
      (u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
        (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
        ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
          u i j = f (P.collocPoint ν i j) +
            (∑ l : Fin P.N,
              if (l : ℕ) < (i : ℕ) then
                ∫ s in (P.x l.castSucc)..(P.x l.succ),
                  Real.log (P.collocPoint ν i j - s) *
                    chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                      (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m) s
              else 0) +
            P.step i * ∑ m ∈ Finset.range (ν + 1),
              cMatrixEntryCorr ν (P.step i) j m *
                (K (P.collocPoint ν i j) (P.collocPoint ν i m) * u i m)) := rfl

/-- Characterization of `IsProductIntLinearChebyshevVIESol`. -/
@[simp, grind =]
theorem isProductIntLinearChebyshevVIESol_iff {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsProductIntLinearChebyshevVIESol P ν f K u ↔
      u ⟨0, P.one_le_N⟩ 0 = f 0 ∧
        (∀ i : Fin P.N, (h_succ : (i : ℕ) + 1 < P.N) → u ⟨(i : ℕ) + 1, h_succ⟩ 0 = u i ν) ∧
        ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν →
          u i j = f (P.collocPoint ν i j) +
            (∑ l : Fin P.N,
              if (l : ℕ) < (i : ℕ) then
                ∫ s in (P.x l.castSucc)..(P.x l.succ),
                  Real.log (P.collocPoint ν i j - s) *
                    chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
                      (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m) s
              else 0) +
            P.step i * ∑ m ∈ Finset.range (ν + 1),
              cMatrixEntryCorr ν (P.step i) j m *
                (K (P.collocPoint ν i j) (P.collocPoint ν i m) * u i m) := Iff.rfl

/-- Local unique solvability of the `ν × ν` linear collocation system on a single subinterval via
`ContractingWith.exists_fixedPoint` on `Fin ν → ℝ`. -/
theorem existsUnique_linearStep_of_contraction {ν : ℕ} (hν : 1 ≤ ν) {h k₀ : ℝ}
    (hh : 0 < h) (hk₀ : 0 ≤ k₀) (C Kval : ℕ → ℕ → ℝ)
    (hK : ∀ j ∈ Finset.Icc 1 ν, ∀ m ∈ Finset.Icc 1 ν, |Kval j m| ≤ k₀)
    (hcontr :
      h * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |C j m|)) < 1)
    (rhs : Fin ν → ℝ) :
    ∃! v : Fin ν → ℝ,
      ∀ j : Fin ν,
        v j = rhs j + h * ∑ m : Fin ν, C ((j : ℕ) + 1) ((m : ℕ) + 1) *
          Kval ((j : ℕ) + 1) ((m : ℕ) + 1) * v m := by
  let S_sup : ℝ := (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
    (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |C j m|)
  let L : ℝ := h * k₀ * S_sup
  have hS_nonneg : 0 ≤ S_sup :=
    le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.le_sup' (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |C j m|)
        (Finset.mem_Icc.mpr ⟨le_rfl, hν⟩))
  have hL_nonneg : 0 ≤ L := mul_nonneg (mul_nonneg hh.le hk₀) hS_nonneg
  let K_contr : ℝ≥0 := ⟨L, hL_nonneg⟩
  have hK_lt : K_contr < 1 := by exact_mod_cast hcontr
  let T : (Fin ν → ℝ) → (Fin ν → ℝ) := fun v j ↦
    rhs j + h * ∑ m : Fin ν, C ((j : ℕ) + 1) ((m : ℕ) + 1) *
      Kval ((j : ℕ) + 1) ((m : ℕ) + 1) * v m
  have hLip : LipschitzWith K_contr T := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    refine (dist_pi_le_iff (mul_nonneg hL_nonneg dist_nonneg)).mpr fun j ↦ ?_
    have hj_mem : (j : ℕ) + 1 ∈ Finset.Icc 1 ν := Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩
    have hsum_abs : ∑ m : Fin ν, |C ((j : ℕ) + 1) ((m : ℕ) + 1)| ≤ S_sup := by
      have heq : ∑ m : Fin ν, |C ((j : ℕ) + 1) ((m : ℕ) + 1)| =
          ∑ m ∈ Finset.Icc 1 ν, |C ((j : ℕ) + 1) m| := by
        refine Finset.sum_bij (fun (m : Fin ν) _ ↦ (m : ℕ) + 1)
          (fun m _ ↦ Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩)
          (fun _ _ _ _ hm ↦ Fin.ext (by omega))
          (fun m hm ↦ ⟨⟨m - 1, by rw [Finset.mem_Icc] at hm; omega⟩, Finset.mem_univ _,
            by rw [Finset.mem_Icc] at hm; simp; omega⟩)
          (fun _ _ ↦ rfl)
      rw [heq]
      exact Finset.le_sup' (fun i ↦ ∑ m ∈ Finset.Icc 1 ν, |C i m|) hj_mem
    have hdiff : dist (T v₁ j) (T v₂ j) =
        |h * ∑ m : Fin ν, C ((j : ℕ) + 1) ((m : ℕ) + 1) *
          Kval ((j : ℕ) + 1) ((m : ℕ) + 1) * (v₁ m - v₂ m)| := by
      rw [Real.dist_eq]; congr 1; dsimp only [T]
      rw [← sub_sub, add_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_pos hh]
    calc h * |∑ m : Fin ν, C ((j : ℕ) + 1) ((m : ℕ) + 1) *
          Kval ((j : ℕ) + 1) ((m : ℕ) + 1) * (v₁ m - v₂ m)|
        ≤ h * ∑ m : Fin ν, |C ((j : ℕ) + 1) ((m : ℕ) + 1) *
            Kval ((j : ℕ) + 1) ((m : ℕ) + 1) * (v₁ m - v₂ m)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le
      _ ≤ h * ∑ m : Fin ν, |C ((j : ℕ) + 1) ((m : ℕ) + 1)| * (k₀ * dist v₁ v₂) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ ↦ ?_) hh.le
          have hm_mem : (m : ℕ) + 1 ∈ Finset.Icc 1 ν := Finset.mem_Icc.mpr ⟨by omega, m.isLt⟩
          have hKm := hK ((j : ℕ) + 1) hj_mem ((m : ℕ) + 1) hm_mem
          have hdm : |v₁ m - v₂ m| ≤ dist v₁ v₂ := by
            rw [← Real.dist_eq]; exact dist_le_pi_dist v₁ v₂ m
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hKm hdm (abs_nonneg _) hk₀) (abs_nonneg _)
      _ = (h * k₀ * ∑ m : Fin ν, |C ((j : ℕ) + 1) ((m : ℕ) + 1)|) * dist v₁ v₂ := by
          rw [← Finset.sum_mul]; ring
      _ ≤ (K_contr : ℝ) * dist v₁ v₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_abs (mul_nonneg hh.le hk₀)) dist_nonneg
  have hcw : ContractingWith K_contr T := ⟨hK_lt, hLip⟩
  have : Nonempty (Fin ν → ℝ) := ⟨0⟩
  obtain ⟨v, hv_fix, _⟩ := hcw.exists_fixedPoint 0 (edist_ne_top _ _)
  refine ⟨v, fun j ↦ (congrFun hv_fix j).symm, fun v' hv' ↦ ?_⟩
  refine hcw.fixedPoint_unique' ?_ hv_fix
  ext j; exact (hv' j).symm

private lemma sum_range_succ_eq_zero_add_fin {ν : ℕ} (g : ℕ → ℝ) :
    ∑ m ∈ Finset.range (ν + 1), g m = g 0 + ∑ m : Fin ν, g ((m : ℕ) + 1) := by
  rw [Finset.sum_range_succ', add_comm, Fin.sum_univ_eq_sum_range (fun m ↦ g (m + 1)) ν]

private def PrefixLinearScheme {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (Cmat : ℝ → ℕ → ℕ → ℝ) (hist : Fin P.N → ℕ → (Fin P.N → ℕ → ℝ) → ℝ)
    (n : ℕ) (hn : n ≤ P.N) (u : Fin P.N → ℕ → ℝ) : Prop :=
  (0 < n → u ⟨0, P.one_le_N⟩ 0 = f 0) ∧
    (∀ i : Fin P.N, (hi : (i : ℕ) + 1 < n) →
      u ⟨(i : ℕ) + 1, hi.trans_le hn⟩ 0 = u i ν) ∧
    ∀ i : Fin P.N, (i : ℕ) < n → ∀ j, 1 ≤ j → j ≤ ν →
      u i j = f (P.collocPoint ν i j) + hist i j u +
        P.step i * ∑ m ∈ Finset.range (ν + 1),
          Cmat (P.step i) j m * (K (P.collocPoint ν i j) (P.collocPoint ν i m) * u i m)

private lemma prefixLinearScheme_mono {X : ℝ} {P : MeshPartition X} {ν : ℕ} {f : ℝ → ℝ}
    {K : ℝ → ℝ → ℝ} {Cmat : ℝ → ℕ → ℕ → ℝ} {hist : Fin P.N → ℕ → (Fin P.N → ℕ → ℝ) → ℝ}
    {n : ℕ} {hn : n + 1 ≤ P.N} {u : Fin P.N → ℕ → ℝ}
    (hu : PrefixLinearScheme P ν f K Cmat hist (n + 1) hn u) :
    PrefixLinearScheme P ν f K Cmat hist n (Nat.le_of_succ_le hn) u :=
  ⟨fun h0 ↦ hu.1 (Nat.lt_succ_of_lt h0), fun i' hi' ↦ hu.2.1 i' (Nat.lt_succ_of_lt hi'),
   fun i' hi' ↦ hu.2.2 i' (Nat.lt_succ_of_lt hi')⟩

private lemma global_prefix_step_solvable {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (Cmat : ℝ → ℕ → ℕ → ℝ) (hC_zero : ∀ h j, Cmat h j 0 = 0)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |Cmat (P.step i) j m|)) < 1)
    (hist : Fin P.N → ℕ → (Fin P.N → ℕ → ℝ) → ℝ)
    (hhist_dep : ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν → ∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      (∀ l : Fin P.N, (l : ℕ) < (i : ℕ) → ∀ m ≤ ν, u₁ l m = u₂ l m) →
      hist i j u₁ = hist i j u₂) :
    ∀ (n : ℕ) (hn : n ≤ P.N),
      (∃ u : Fin P.N → ℕ → ℝ, PrefixLinearScheme P ν f K Cmat hist n hn u ∧
        ∀ i : Fin P.N, ∀ j, (n ≤ (i : ℕ) ∨ ν < j) → u i j = 0) ∧
      (∀ u₁ u₂ : Fin P.N → ℕ → ℝ, PrefixLinearScheme P ν f K Cmat hist n hn u₁ →
        PrefixLinearScheme P ν f K Cmat hist n hn u₂ →
        ∀ i : Fin P.N, (i : ℕ) < n → ∀ j ≤ ν, u₁ i j = u₂ i j) := by
  intro n hn
  induction n with
  | zero =>
    refine ⟨⟨fun _ _ ↦ 0, ⟨fun h0 ↦ absurd h0 (Nat.not_lt_zero 0),
      fun _ hi ↦ absurd hi (Nat.not_lt_zero _), fun _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩,
      fun _ _ _ ↦ rfl⟩, fun _ _ _ _ _ hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨⟨u₀, hu₀_pre, hu₀_zero⟩, huniq⟩ := ih (Nat.le_of_succ_le hn)
    let i₀ : Fin P.N := ⟨n, hn⟩
    let v₀ : ℝ := if hn0 : n = 0 then f 0 else u₀ ⟨n - 1, by omega⟩ ν
    let rhs : Fin ν → ℝ := fun j ↦ f (P.collocPoint ν i₀ ((j : ℕ) + 1)) +
      hist i₀ ((j : ℕ) + 1) u₀
    have hK_loc : ∀ j ∈ Finset.Icc 1 ν, ∀ m ∈ Finset.Icc 1 ν,
        |K (P.collocPoint ν i₀ j) (P.collocPoint ν i₀ m)| ≤ k₀ := fun j _ m _ ↦
      hK _ (P.collocPoint_mem_Icc ν i₀ j) _ (P.collocPoint_mem_Icc ν i₀ m)
    obtain ⟨v, hv_eq, _⟩ := existsUnique_linearStep_of_contraction hν (P.step_pos i₀) hk₀
      (Cmat (P.step i₀)) (fun j m ↦ K (P.collocPoint ν i₀ j) (P.collocPoint ν i₀ m))
      hK_loc (hstep i₀) rhs
    classical
    let u₁ : Fin P.N → ℕ → ℝ := fun i j ↦
      if (i : ℕ) < n then u₀ i j
      else if (i : ℕ) = n then
        if j = 0 then v₀
        else if hj : 1 ≤ j ∧ j ≤ ν then v ⟨j - 1, by omega⟩ else 0
      else 0
    have hu₁_lt : ∀ l : Fin P.N, (l : ℕ) < n → ∀ m : ℕ, u₁ l m = u₀ l m := fun l hl m ↦ by
      dsimp only [u₁]; split_ifs; rfl
    have hu₁_i0_zero : u₁ i₀ 0 = v₀ := by dsimp only [u₁, i₀]; simp
    have hu₁_i0_pos : ∀ (j : ℕ) (hj1 : 1 ≤ j) (hjν : j ≤ ν),
        u₁ i₀ j = v ⟨j - 1, by omega⟩ := fun j hj1 hjν ↦ by
      dsimp only [u₁, i₀]; split_ifs <;> first | rfl | omega
    refine ⟨⟨u₁, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · intro _
      by_cases hn0 : n = 0
      · subst hn0; have hi0_eq : (⟨0, P.one_le_N⟩ : Fin P.N) = i₀ := by ext; rfl
        rw [hi0_eq, hu₁_i0_zero]; dsimp only [v₀]; simp
      · rw [hu₁_lt _ (Nat.pos_of_ne_zero hn0)]; exact hu₀_pre.1 (Nat.pos_of_ne_zero hn0)
    · intro i hi
      by_cases hin : (i : ℕ) + 1 < n
      · rw [hu₁_lt _ hin, hu₁_lt _ (Nat.lt_of_succ_lt hin)]; exact hu₀_pre.2.1 i hin
      · have hidx : (⟨(i : ℕ) + 1, hi.trans_le hn⟩ : Fin P.N) = i₀ := by
          ext; dsimp only [i₀]; omega
        have hi_prev : i = ⟨n - 1, by omega⟩ := by ext; simp; omega
        rw [hidx, hu₁_i0_zero, hu₁_lt i (by omega), hi_prev]
        dsimp only [v₀]; simp [show n ≠ 0 by omega]
    · intro i hi j hj1 hjν
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | hin
      · have hhist := hhist_dep i j hj1 hjν u₁ u₀ fun l hl m _ ↦ hu₁_lt l (hl.trans hin) m
        rw [hu₁_lt i hin, hhist, hu₀_pre.2.2 i hin j hj1 hjν]
        congr 2; refine Finset.sum_congr rfl fun m _ ↦ by rw [hu₁_lt i hin m]
      · have hi_eq : i = i₀ := Fin.ext hin
        subst hi_eq
        have hhist := hhist_dep i₀ j hj1 hjν u₁ u₀ fun l hl m _ ↦ hu₁_lt l hl m
        rw [hu₁_i0_pos j hj1 hjν, hhist]
        let jf : Fin ν := ⟨j - 1, by omega⟩
        have hvj := hv_eq jf
        dsimp only [rhs] at hvj
        rw [show (jf : ℕ) + 1 = j by simp [jf]; omega] at hvj
        rw [hvj]
        congr 2; rw [sum_range_succ_eq_zero_add_fin, hC_zero, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hu₁_i0_pos ((m : ℕ) + 1) (by omega) m.isLt]
        have hm_fin : (⟨(m : ℕ) + 1 - 1, by omega⟩ : Fin ν) = m := by ext; simp
        rw [hm_fin]; ring
    · intro i j hij
      dsimp only [u₁]
      rcases hij with hin | hjν
      · split_ifs <;> first | rfl | omega
      · split_ifs
        · exact hu₀_zero i j (Or.inr hjν)
        · omega
        · omega
        · rfl
        · rfl
    · intro u₁' u₂' h1 h2 i hi j hjν
      have hagree_prev := huniq u₁' u₂' (prefixLinearScheme_mono h1) (prefixLinearScheme_mono h2)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hin | hin
      · exact hagree_prev i hin j hjν
      · have hi_eq : i = i₀ := Fin.ext hin
        subst hi_eq
        rcases Nat.eq_zero_or_pos j with rfl | hj1
        · by_cases hn0 : n = 0
          · subst hn0; have hi0_eq : i₀ = ⟨0, P.one_le_N⟩ := by ext; rfl
            rw [hi0_eq, h1.1 Nat.zero_lt_one, h2.1 Nat.zero_lt_one]
          · let iprev : Fin P.N := ⟨n - 1, by omega⟩
            have hi_succ : (iprev : ℕ) + 1 < n + 1 := by simp [iprev]; omega
            have hidx : (⟨(iprev : ℕ) + 1, hi_succ.trans_le hn⟩ : Fin P.N) = i₀ := by
              ext; simp [iprev, i₀]; omega
            rw [← hidx, h1.2.1 iprev hi_succ, h2.2.1 iprev hi_succ]
            exact hagree_prev iprev (by simp [iprev]; omega) ν le_rfl
        · let rhs' : Fin ν → ℝ := fun jf ↦
            f (P.collocPoint ν i₀ ((jf : ℕ) + 1)) + hist i₀ ((jf : ℕ) + 1) u₁'
          obtain ⟨v', _, hv'_uniq⟩ := existsUnique_linearStep_of_contraction hν (P.step_pos i₀) hk₀
            (Cmat (P.step i₀)) (fun a b ↦ K (P.collocPoint ν i₀ a) (P.collocPoint ν i₀ b))
            hK_loc (hstep i₀) rhs'
          have hsolve : ∀ u' : Fin P.N → ℕ → ℝ,
              (∀ j', 1 ≤ j' → j' ≤ ν →
                u' i₀ j' = f (P.collocPoint ν i₀ j') + hist i₀ j' u' +
                  P.step i₀ * ∑ m ∈ Finset.range (ν + 1),
                    Cmat (P.step i₀) j' m *
                      (K (P.collocPoint ν i₀ j') (P.collocPoint ν i₀ m) * u' i₀ m)) →
              (∀ l : Fin P.N, (l : ℕ) < n → ∀ m ≤ ν, u' l m = u₁' l m) →
              (fun jf : Fin ν ↦ u' i₀ ((jf : ℕ) + 1)) = v' := by
            intro u' hu'_step hu'_agree
            refine hv'_uniq (fun jf ↦ u' i₀ ((jf : ℕ) + 1)) fun jf ↦ ?_
            have hstep_jf := hu'_step ((jf : ℕ) + 1) (by omega) jf.isLt
            have hhist_eq := hhist_dep i₀ ((jf : ℕ) + 1) (by omega) jf.isLt u' u₁' hu'_agree
            dsimp only
            rw [hstep_jf, hhist_eq, sum_range_succ_eq_zero_add_fin, hC_zero, zero_mul, zero_add]
            dsimp only [rhs']; congr 1; congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
          have hv1 := hsolve u₁' (fun j' ↦ h1.2.2 i₀ (Nat.lt_succ_self n) j')
            (fun _ _ _ _ ↦ rfl)
          have hv2 := hsolve u₂' (fun j' ↦ h2.2.2 i₀ (Nat.lt_succ_self n) j')
            (fun l hl m hm ↦ (hagree_prev l hl m hm).symm)
          have hv12 := congrFun (hv1.trans hv2.symm) ⟨j - 1, by omega⟩
          simpa [show j - 1 + 1 = j by omega] using hv12

private theorem existsUnique_and_eq_of_general_scheme {X : ℝ} (P : MeshPartition X)
    {ν : ℕ} (hν : 1 ≤ ν) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (Cmat : ℝ → ℕ → ℕ → ℝ) (hC_zero : ∀ h j, Cmat h j 0 = 0)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |Cmat (P.step i) j m|)) < 1)
    (hist : Fin P.N → ℕ → (Fin P.N → ℕ → ℝ) → ℝ)
    (hhist_dep : ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν → ∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      (∀ l : Fin P.N, (l : ℕ) < (i : ℕ) → ∀ m ≤ ν, u₁ l m = u₂ l m) →
      hist i j u₁ = hist i j u₂) :
    (∃! u : Fin P.N → ℕ → ℝ,
      PrefixLinearScheme P ν f K Cmat hist P.N le_rfl u ∧
      ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0) ∧
    (∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      PrefixLinearScheme P ν f K Cmat hist P.N le_rfl u₁ →
      PrefixLinearScheme P ν f K Cmat hist P.N le_rfl u₂ →
      ∀ i : Fin P.N, ∀ j ≤ ν, u₁ i j = u₂ i j) := by
  obtain ⟨⟨u, hu_pre, hu_zero⟩, huniq⟩ :=
    global_prefix_step_solvable P hν f K hk₀ hK Cmat hC_zero hstep hist hhist_dep P.N le_rfl
  have hagree : ∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      PrefixLinearScheme P ν f K Cmat hist P.N le_rfl u₁ →
      PrefixLinearScheme P ν f K Cmat hist P.N le_rfl u₂ →
      ∀ i : Fin P.N, ∀ j ≤ ν, u₁ i j = u₂ i j :=
    fun u₁ u₂ h1 h2 i j hjν ↦ huniq u₁ u₂ h1 h2 i i.isLt j hjν
  refine ⟨⟨u, ⟨hu_pre, fun i j hj ↦ hu_zero i j (Or.inr hj)⟩, fun u' ⟨hu'_pre, hu'_zero⟩ ↦ ?_⟩,
    hagree⟩
  ext i j
  by_cases hjν : j ≤ ν
  · exact hagree u' u hu'_pre hu_pre i j hjν
  · have hgt : ν < j := Nat.lt_of_not_ge hjν
    rw [hu'_zero i j hgt, hu_zero i j (Or.inr hgt)]

private def discreteHist {X : ℝ} (P : MeshPartition X) (ν : ℕ) (K : ℝ → ℝ → ℝ)
    (i : Fin P.N) (j : ℕ) (u : Fin P.N → ℕ → ℝ) : ℝ :=
  ∑ l : Fin P.N, if (l : ℕ) < (i : ℕ) then
    P.step l * ∑ m ∈ Finset.range (ν + 1),
      bWeight ν m * Real.log (P.collocPoint ν i j - P.collocPoint ν l m) *
        (K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m)
  else 0

private lemma discreteHist_dep {X : ℝ} (P : MeshPartition X) (ν : ℕ) (K : ℝ → ℝ → ℝ) :
    ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν → ∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      (∀ l : Fin P.N, (l : ℕ) < (i : ℕ) → ∀ m ≤ ν, u₁ l m = u₂ l m) →
      discreteHist P ν K i j u₁ = discreteHist P ν K i j u₂ := by
  intro i j _ _ u₁ u₂ hu; refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hlt
  · congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; rw [hu l hlt m (Nat.lt_succ_iff.mp hm)]
  · rfl

private def prodIntHist {X : ℝ} (P : MeshPartition X) (ν : ℕ) (K : ℝ → ℝ → ℝ)
    (i : Fin P.N) (j : ℕ) (u : Fin P.N → ℕ → ℝ) : ℝ :=
  ∑ l : Fin P.N, if (l : ℕ) < (i : ℕ) then
    ∫ s in (P.x l.castSucc)..(P.x l.succ),
      Real.log (P.collocPoint ν i j - s) *
        chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
          (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u l m) s
  else 0

private lemma prodIntHist_dep {X : ℝ} (P : MeshPartition X) (ν : ℕ) (K : ℝ → ℝ → ℝ) :
    ∀ i : Fin P.N, ∀ j, 1 ≤ j → j ≤ ν → ∀ u₁ u₂ : Fin P.N → ℕ → ℝ,
      (∀ l : Fin P.N, (l : ℕ) < (i : ℕ) → ∀ m ≤ ν, u₁ l m = u₂ l m) →
      prodIntHist P ν K i j u₁ = prodIntHist P ν K i j u₂ := by
  intro i j _ _ u₁ u₂ hu; refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with hlt
  · have happrox : chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
        (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u₁ l m) =
        chebThirdApproxCorr ν (P.x l.castSucc) (P.step l)
          (fun m ↦ K (P.collocPoint ν i j) (P.collocPoint ν l m) * u₂ l m) := by
      ext s; simp only [chebThirdApproxCorr_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [chebThirdCoeff_eq_of_eq_on_Ioc fun m _ hmν ↦ by rw [hu l hlt m hmν]]
    rw [happrox]
  · rfl

private lemma isDiscreteLinear_iff_prefix {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsDiscreteLinearChebyshevVIESol P ν f K u ↔
      PrefixLinearScheme P ν f K (cMatrixEntry ν) (discreteHist P ν K) P.N le_rfl u := by
  rw [isDiscreteLinearChebyshevVIESol_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ h1, h2, fun i _ j ↦ h3 i j⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1 P.one_le_N, h2, fun i j ↦ h3 i i.isLt j⟩⟩

private lemma isProductIntLinear_iff_prefix {X : ℝ} (P : MeshPartition X) (ν : ℕ) (f : ℝ → ℝ)
    (K : ℝ → ℝ → ℝ) (u : Fin P.N → ℕ → ℝ) :
    IsProductIntLinearChebyshevVIESol P ν f K u ↔
      PrefixLinearScheme P ν f K (cMatrixEntryCorr ν) (prodIntHist P ν K) P.N le_rfl u := by
  rw [isProductIntLinearChebyshevVIESol_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun _ ↦ h1, h2, fun i _ j ↦ h3 i j⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1 P.one_le_N, h2, fun i j ↦ h3 i i.isLt j⟩⟩

/-- Global unique solvability of `IsDiscreteLinearChebyshevVIESol` (Eq. (20)) under the
subinterval contraction step bound. -/
theorem existsUnique_isDiscreteLinearChebyshevVIESol_of_step_bound
    {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntry ν (P.step i) j m|)) < 1) :
    ∃! u : Fin P.N → ℕ → ℝ,
      IsDiscreteLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0 := by
  have hmain := (existsUnique_and_eq_of_general_scheme P hν f K hk₀ hK
    (cMatrixEntry ν) (cMatrixEntry_zero_col ν) hstep
    (discreteHist P ν K) (discreteHist_dep P ν K)).1
  simpa only [← isDiscreteLinear_iff_prefix] using hmain

/-- Any two solutions of `IsDiscreteLinearChebyshevVIESol` under the subinterval contraction
step bound agree at all collocation indices `j ≤ ν`. -/
theorem eq_on_Iic_of_isDiscreteLinearChebyshevVIESol_of_step_bound
    {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntry ν (P.step i) j m|)) < 1)
    {u₁ u₂ : Fin P.N → ℕ → ℝ}
    (hu₁ : IsDiscreteLinearChebyshevVIESol P ν f K u₁)
    (hu₂ : IsDiscreteLinearChebyshevVIESol P ν f K u₂) :
    ∀ i : Fin P.N, ∀ j ≤ ν, u₁ i j = u₂ i j :=
  (existsUnique_and_eq_of_general_scheme P hν f K hk₀ hK
    (cMatrixEntry ν) (cMatrixEntry_zero_col ν) hstep
    (discreteHist P ν K) (discreteHist_dep P ν K)).2
    u₁ u₂ ((isDiscreteLinear_iff_prefix P ν f K u₁).mp hu₁)
    ((isDiscreteLinear_iff_prefix P ν f K u₂).mp hu₂)

/-- Global unique solvability of `IsProductIntLinearChebyshevVIESol` under the subinterval
contraction step bound. -/
theorem existsUnique_isProductIntLinearChebyshevVIESol_of_step_bound
    {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntryCorr ν (P.step i) j m|)) < 1) :
    ∃! u : Fin P.N → ℕ → ℝ,
      IsProductIntLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0 := by
  have hmain := (existsUnique_and_eq_of_general_scheme P hν f K hk₀ hK
    (cMatrixEntryCorr ν) (cMatrixEntryCorr_zero_col ν) hstep
    (prodIntHist P ν K) (prodIntHist_dep P ν K)).1
  simpa only [← isProductIntLinear_iff_prefix] using hmain

/-- Any two solutions of `IsProductIntLinearChebyshevVIESol` under the subinterval contraction
step bound agree at all collocation indices `j ≤ ν`. -/
theorem eq_on_Iic_of_isProductIntLinearChebyshevVIESol_of_step_bound
    {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀)
    (hK : ∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀)
    (hstep : ∀ i : Fin P.N,
      P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntryCorr ν (P.step i) j m|)) < 1)
    {u₁ u₂ : Fin P.N → ℕ → ℝ}
    (hu₁ : IsProductIntLinearChebyshevVIESol P ν f K u₁)
    (hu₂ : IsProductIntLinearChebyshevVIESol P ν f K u₂) :
    ∀ i : Fin P.N, ∀ j ≤ ν, u₁ i j = u₂ i j :=
  (existsUnique_and_eq_of_general_scheme P hν f K hk₀ hK
    (cMatrixEntryCorr ν) (cMatrixEntryCorr_zero_col ν) hstep
    (prodIntHist P ν K) (prodIntHist_dep P ν K)).2
    u₁ u₂ ((isProductIntLinear_iff_prefix P ν f K u₁).mp hu₁)
    ((isProductIntLinear_iff_prefix P ν f K u₂).mp hu₂)

/-- Mesh-diameter existence theorem: given `1 ≤ ν` and `k₀ ≥ 0`, there exists `δ > 0` such that
on every mesh partition `P` with `P.hMax ≤ δ` and every `K` bounded by `k₀` on `[0, X] × [0, X]`,
the discrete linear Chebyshev–Volterra scheme (Eq. (20)) has a unique zero-extended solution. -/
theorem exists_hMax_bound_isDiscreteLinearChebyshevVIESol {ν : ℕ} (hν : 1 ≤ ν)
    {k₀ : ℝ} (hk₀ : 0 ≤ k₀) :
    ∃ δ > 0, ∀ {X : ℝ} (P : MeshPartition X), P.hMax ≤ δ →
      ∀ (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ),
        (∀ x ∈ Set.Icc 0 X, ∀ s ∈ Set.Icc 0 X, |K x s| ≤ k₀) →
        ∃! u : Fin P.N → ℕ → ℝ,
          IsDiscreteLinearChebyshevVIESol P ν f K u ∧ ∀ i : Fin P.N, ∀ j, ν < j → u i j = 0 := by
  obtain ⟨C, hC, hbound⟩ := exists_bound_sum_abs_cMatrixEntry ν
  have htend : Filter.Tendsto (fun h : ℝ ↦ h * (1 - Real.log h)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 0) := by
    have hid : Filter.Tendsto (fun h : ℝ ↦ h) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) :=
      (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hlog : Filter.Tendsto (fun h : ℝ ↦ h * Real.log h)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_mul_log.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    have heq : (fun h : ℝ ↦ h * (1 - Real.log h)) = fun h : ℝ ↦ h - h * Real.log h := by
      ext h; ring
    rw [heq]; simpa only [sub_zero] using hid.sub hlog
  have hev : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), h * (1 - Real.log h) < 1 / ((k₀ + 1) * C) :=
    htend.eventually (gt_mem_nhds (by positivity))
  obtain ⟨b, hb_pos, hb_sub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hev
  refine ⟨min b 1, lt_min hb_pos zero_lt_one, fun {X} P hP f K hK ↦ ?_⟩
  refine existsUnique_isDiscreteLinearChebyshevVIESol_of_step_bound P hν f K hk₀ hK fun i ↦ ?_
  have hi_pos : 0 < P.step i := P.step_pos i
  have hi_le_b : P.step i ≤ b := (P.step_le_hMax i).trans (hP.trans (min_le_left b 1))
  have hi_le_1 : P.step i ≤ 1 := (P.step_le_hMax i).trans (hP.trans (min_le_right b 1))
  have hlog_nonpos : Real.log (P.step i) ≤ 0 := Real.log_nonpos hi_pos.le hi_le_1
  have hstep_small : P.step i * (1 + |Real.log (P.step i)|) < 1 / ((k₀ + 1) * C) := by
    rw [abs_of_nonpos hlog_nonpos, show 1 + -Real.log (P.step i) = 1 - Real.log (P.step i) by ring]
    exact hb_sub ⟨hi_pos, hi_le_b⟩
  have hsup_le : (Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
      (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntry ν (P.step i) j m|) ≤
      C * (1 + |Real.log (P.step i)|) := by
    refine Finset.sup'_le _ _ fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    calc ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntry ν (P.step i) j m|
        ≤ ∑ m ∈ Finset.range (ν + 1), |cMatrixEntry ν (P.step i) j m| :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega))
            (fun _ _ _ ↦ abs_nonneg _)
      _ ≤ C * (1 + |Real.log (P.step i)|) := hbound hi_pos j hj.2
  calc P.step i * k₀ *
        ((Finset.Icc 1 ν).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hν⟩⟩
          (fun j ↦ ∑ m ∈ Finset.Icc 1 ν, |cMatrixEntry ν (P.step i) j m|))
      ≤ P.step i * k₀ * (C * (1 + |Real.log (P.step i)|)) :=
        mul_le_mul_of_nonneg_left hsup_le (mul_nonneg hi_pos.le hk₀)
    _ ≤ (k₀ + 1) * C * (P.step i * (1 + |Real.log (P.step i)|)) := by
        have hnn : 0 ≤ C * (P.step i * (1 + |Real.log (P.step i)|)) := by positivity
        nlinarith
    _ < (k₀ + 1) * C * (1 / ((k₀ + 1) * C)) :=
        mul_lt_mul_of_pos_left hstep_small (by positivity)
    _ = 1 := by
        have hne : (k₀ + 1) * C ≠ 0 := by positivity
        field_simp [hne]

end DiscreteSchemes

end Papers.arxiv_2307_09419
