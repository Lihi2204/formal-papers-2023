module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seth D. Axen, "Efficiently generating
   inverse-Wishart matrices and their Cholesky factors", arXiv:2310.15884 (v1),
   https://arxiv.org/abs/2310.15884v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15884.TriangularJacobians
public import TauCeti.Probability.Distributions.Chi.Basic
public import TauCeti.Probability.Distributions.Wishart.Bartlett
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Order.Interval.Finset.Fin
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Bartlett Decompositions for Cholesky-Wishart and Cholesky-Inverse-Wishart Factors

This module formalizes the Bartlett decompositions for the upper Cholesky factors of Wishart and
inverse-Wishart random matrices from Section 3 of Seth D. Axen, *Efficiently generating
inverse-Wishart matrices and their Cholesky factors* (`arXiv:2310.15884v1`).

In 0-based indexing $i, j \in \mathrm{Fin}\ m$ (corresponding to $1$-based indices
$i_{\mathrm{paper}} = i.1 + 1$ and $j_{\mathrm{paper}} = j.1 + 1$ in the source paper), using the
canonical standard chi law `TauCeti.Probability.chiMeasure k 1`:
* For $U_A = Z U_\Sigma$, the upper-triangular random matrix $Z$ has independent entries with
  $z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $z_{jj} \sim \chi_{n - j.1}$ (matching
  $\chi_{n + 1 - j_{\mathrm{paper}}}$) if and only if
  $U_A \sim \mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$.
* For $U_B = Z^{-1} U_\Omega$, the upper-triangular random matrix $Z$ has independent entries with
  $z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and
  $z_{jj} \sim \chi_{n - m + j.1 + 1}$ (matching $\chi_{n - m + j_{\mathrm{paper}}}$) if and only
  if $U_B \sim \mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$.

## Main declarations

* `Papers.arxiv_2310_15884.upperBartlettCoordinateMeasure`,
  `upperBartlettCoordinatePDFReal`: the coordinate measures and densities of the standard upper
  Bartlett factor $Z$ for the Cholesky-Wishart distribution.
* `upperRightMulJacobian_mul_cholWishartPDFReal_eq_prod_upperBartlettCoordinatePDFReal`:
  pointwise factorization of the Cholesky-Wishart density under $U_A = Z U_\Sigma$ into the
  product of upper Bartlett coordinate densities.
* `Papers.arxiv_2310_15884.map_upperRightMul_pi_upperBartlettCoordinateMeasure`,
  `map_upperRightMul_inv_cholWishartMeasure`, `wishart_bartlett_measure_iff`,
  `wishart_bartlett_iff`: measure-level and random-variable-level upper Bartlett decomposition for
  $\mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$.
* `Papers.arxiv_2310_15884.invBartlettCoordinateMeasure`, `invBartlettCoordinatePDFReal`: the
  coordinate measures and densities of the upper Bartlett factor $Z$ for the
  Cholesky-inverse-Wishart distribution.
* `upperLeftDivJacobian_mul_cholInvWishartPDFReal_eq_prod_invBartlettCoordinatePDFReal`:
  pointwise factorization of the Cholesky-inverse-Wishart density and Jacobian determinant under
  $U_B = Z^{-1} U_\Omega$ into the product of inverse-Wishart Bartlett coordinate densities.
* `Papers.arxiv_2310_15884.map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure`,
  `map_upperLeftDivInvCoordinates_cholInvWishartMeasure`, `invWishart_bartlett_measure_iff`,
  `invWishart_bartlett_iff`: measure-level and random-variable-level Bartlett decomposition for
  $\mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$.

## Source correspondence

* Section 3.1, Theorem `\label{thm:wishartbartlett}`:
  `upperBartlettCoordinateMeasure`, `map_upperRightMul_pi_upperBartlettCoordinateMeasure`,
  `map_upperRightMul_inv_cholWishartMeasure`, `wishart_bartlett_measure_iff`,
  `wishart_bartlett_iff`.
* Section 3.2, Theorem `\label{thm:invwishartbartlett}` and its proof:
  `invBartlettCoordinateMeasure`,
  `upperLeftDivJacobian_mul_cholInvWishartPDFReal_eq_prod_invBartlettCoordinatePDFReal`,
  `map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure`,
  `upperLeftDivCoordinates_mem_posDiagUpperRegion_iff`,
  `map_upperLeftDivInvCoordinates_cholInvWishartMeasure`,
  `invWishart_bartlett_measure_iff`, `invWishart_bartlett_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2310_15884

variable {m : ℕ} {n : ℝ}

/-! ### Shared upper-triangular product-density and independence infrastructure -/

private theorem sigmaFinite_chiMeasure_one (k : ℝ) :
    SigmaFinite (TauCeti.Probability.chiMeasure k 1) := by
  by_cases hk : 0 ≤ k
  · have _ := TauCeti.Probability.isProbabilityMeasure_chiMeasure hk zero_lt_one
    infer_instance
  · rw [TauCeti.Probability.chiMeasure_of_neg (not_le.1 hk)]
    infer_instance

/-- A product over the upper-triangular positions of a quantity that depends only on the column
index `j = ij.1.2` and whether the position is diagonal collapses to a product over the columns:
column `j` has one diagonal position `(j, j)` and `j.1` strictly upper positions `(i, j)` with
`i < j`. -/
theorem prod_upperTriangle_ite {M : Type*} [CommMonoid M] {m : ℕ} (F G : Fin m → M) :
    (∏ ij : TauCeti.upperTriangle m, if ij.1.1 = ij.1.2 then F ij.1.2 else G ij.1.2) =
      ∏ j : Fin m, F j * G j ^ (j : ℕ) := by
  classical
  rw [← Finset.prod_subtype (p := fun q : Fin m × Fin m ↦ q.1 ≤ q.2)
      ({q : Fin m × Fin m | q.1 ≤ q.2} : Finset _) (fun _ ↦ by simp)
      (fun q : Fin m × Fin m ↦ if q.1 = q.2 then F q.2 else G q.2),
    Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hsplit : ∀ i : Fin m, (if i ≤ j then (if i = j then F j else G j) else 1) =
      (if i = j then F j else 1) * (if i < j then G j else 1) := by
    intro i
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, h.ne, h]
    · simp
    · simp [not_le.2 h, h.ne', asymm h]
  rw [Finset.prod_congr rfl fun i _ ↦ hsplit i, Finset.prod_mul_distrib, ← Finset.prod_filter,
    ← Finset.prod_filter, Finset.filter_gt_eq_Iio]
  simp [Finset.filter_eq']

/-- The product of the Gaussian exponential factors $\exp(-z_{ij}^2 / 2)$ over all upper-triangular
positions equals $\exp(-\lVert Z \rVert^2 / 2)$. -/
theorem prod_upperTriangle_exp_neg_sq_div_two (z : TauCeti.upperTriangle m → ℝ) :
    (∏ ij : TauCeti.upperTriangle m, Real.exp (-z ij ^ 2 / 2)) =
      Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) := by
  rw [← Real.exp_sum, frobenius_norm_sq_upperTriangleMatrix]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- On the positive-diagonal region `posDiagUpperRegion m`, the product over all upper-triangular
positions of standard chi densities on the diagonal (with positive degrees of freedom `k j` at
column `j`) and standard Gaussian densities above the diagonal factors into the product of the
column normalizing constants, the Frobenius-norm Gaussian kernel $\exp(-\lVert Z \rVert^2 / 2)$,
and the diagonal power product $\prod_{j=1}^m z_{jj}^{k_j - 1}$. -/
theorem prod_upperTriangle_chiPDFReal_ite_gaussianPDFReal {k : Fin m → ℝ}
    (hk : ∀ j : Fin m, 0 < k j) {z : TauCeti.upperTriangle m → ℝ}
    (hz : z ∈ posDiagUpperRegion m) :
    (∏ ij : TauCeti.upperTriangle m,
        if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (k ij.1.2) 1 (z ij)
        else gaussianPDFReal 0 1 (z ij)) =
      (∏ j : Fin m,
          (2 : ℝ) ^ (1 - k j / 2) / Real.Gamma (k j / 2) * (√(2 * π))⁻¹ ^ j.1) *
        Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
        ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (k j - 1) := by
  have hpos : ∀ j : Fin m, 0 < z ⟨(j, j), le_rfl⟩ := mem_posDiagUpperRegion.1 hz
  have hfac : ∀ ij : TauCeti.upperTriangle m,
      (if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (k ij.1.2) 1 (z ij)
        else gaussianPDFReal 0 1 (z ij)) =
        (if ij.1.1 = ij.1.2 then
            (2 : ℝ) ^ (1 - k ij.1.2 / 2) / Real.Gamma (k ij.1.2 / 2) *
              z ⟨(ij.1.2, ij.1.2), le_rfl⟩ ^ (k ij.1.2 - 1)
          else (√(2 * π))⁻¹) * Real.exp (-z ij ^ 2 / 2) := by
    intro ij
    split_ifs with h
    · have hij : ij = ⟨(ij.1.2, ij.1.2), le_rfl⟩ := Subtype.ext (Prod.ext h rfl)
      rw [hij, TauCeti.Probability.chiPDFReal_of_pos (hk ij.1.2) zero_lt_one (hpos ij.1.2)]
      simp only [div_one]
    · simp [gaussianPDFReal_def]
  rw [Finset.prod_congr rfl fun ij _ ↦ hfac ij, Finset.prod_mul_distrib,
    prod_upperTriangle_exp_neg_sq_div_two,
    prod_upperTriangle_ite
      (fun j ↦ (2 : ℝ) ^ (1 - k j / 2) / Real.Gamma (k j / 2) *
        z ⟨(j, j), le_rfl⟩ ^ (k j - 1))
      (fun _ ↦ (√(2 * π))⁻¹)]
  have hcol : ∀ j : Fin m,
      (2 : ℝ) ^ (1 - k j / 2) / Real.Gamma (k j / 2) *
          z ⟨(j, j), le_rfl⟩ ^ (k j - 1) * (√(2 * π))⁻¹ ^ (j : ℕ) =
        ((2 : ℝ) ^ (1 - k j / 2) / Real.Gamma (k j / 2) * (√(2 * π))⁻¹ ^ j.1) *
          z ⟨(j, j), le_rfl⟩ ^ (k j - 1) :=
    fun _ ↦ by ring
  rw [Finset.prod_congr rfl fun j _ ↦ hcol j, Finset.prod_mul_distrib]
  ring

/-- Outside `posDiagUpperRegion m`, at least one diagonal coordinate is nonpositive, so the
product of chi-and-Gaussian coordinate densities vanishes. -/
theorem prod_ofReal_chiPDFReal_ite_gaussianPDFReal_of_notMem (k : Fin m → ℝ)
    {z : TauCeti.upperTriangle m → ℝ} (hz : z ∉ posDiagUpperRegion m) :
    (∏ ij : TauCeti.upperTriangle m,
        ENNReal.ofReal
          (if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (k ij.1.2) 1 (z ij)
           else gaussianPDFReal 0 1 (z ij))) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.1 (mem_posDiagUpperRegion.not.1 hz)
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨(j, j), le_rfl⟩ : TauCeti.upperTriangle m)) ?_
  simp [TauCeti.Probability.chiPDFReal_of_nonpos (not_lt.1 hj)]

/-- One column of Bartlett normalizing constants: the chi normalizer for degree of freedom
$n - j$ multiplied by $j$ standard Gaussian normalizers $(\sqrt{2\pi})^{-j}$ equals
$2 / (2^{n/2} \pi^{j/2} \Gamma((n - j)/2))$. -/
private theorem upperBartlett_col_const (n : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (1 - (n - j) / 2) / Real.Gamma ((n - j) / 2) * (√(2 * π))⁻¹ ^ j =
      2 / (2 ^ (n / 2) * π ^ ((j : ℝ) / 2) * Real.Gamma (n / 2 - (j : ℝ) / 2)) := by
  have h2 : (0 : ℝ) < 2 := two_pos
  have hsqrt : √(2 * π) ^ j = 2 ^ ((j : ℝ) / 2) * π ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.mul_rpow h2.le pi_pos.le]
    ring_nf
  have hexp : (1 : ℝ) - (n - j) / 2 = 1 + (j : ℝ) / 2 - n / 2 := by ring
  have hpow : (2 : ℝ) ^ (1 - (n - j) / 2) = 2 * 2 ^ ((j : ℝ) / 2) / 2 ^ (n / 2) := by
    rw [hexp, Real.rpow_sub h2, Real.rpow_add h2, Real.rpow_one]
  rw [inv_pow, hsqrt, hpow, sub_div n (j : ℝ) 2]
  have : (0 : ℝ) < 2 ^ ((j : ℝ) / 2) := by positivity
  have : (0 : ℝ) < π ^ ((j : ℝ) / 2) := by positivity
  have : (0 : ℝ) < 2 ^ (n / 2) := by positivity
  rcases eq_or_ne (Real.Gamma (n / 2 - (j : ℝ) / 2)) 0 with hΓ | _
  · simp [hΓ]
  · field_simp

/-- The product of the upper Bartlett normalizing constants over all columns $j \in \mathrm{Fin}\ m$
with degrees of freedom $k_j = n - j.1$ equals $2^m / (2^{nm/2} \Gamma_m(n/2))$. -/
theorem prod_upperBartlett_normalizer (m : ℕ) (n : ℝ) :
    (∏ j : Fin m,
        (2 : ℝ) ^ (1 - (n - j.1) / 2) / Real.Gamma ((n - j.1) / 2) * (√(2 * π))⁻¹ ^ j.1) =
      (2 : ℝ) ^ m / ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) := by
  rw [Finset.prod_congr rfl fun j _ ↦ by simpa using upperBartlett_col_const n j.1]
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  have htwo : ((2 : ℝ) ^ (n / 2)) ^ m = (2 : ℝ) ^ (n * (m : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
    ring_nf
  rw [htwo, TauCeti.multivariateGamma_eq_prod, Finset.prod_mul_distrib]
  ring

/-- The product of the inverse-Wishart Bartlett normalizing constants over all columns
$j \in \mathrm{Fin}\ m$ with degrees of freedom $k_j = n - m + j.1 + 1$ also equals
$2^m / (2^{nm/2} \Gamma_m(n/2))$, since reversing the order of the chi factors via `Fin.revPerm`
maps $n - m + (m - 1 - j.1) + 1$ to $n - j.1$. -/
theorem prod_invBartlett_normalizer (m : ℕ) (n : ℝ) :
    (∏ j : Fin m,
        (2 : ℝ) ^ (1 - (n - (m : ℝ) + (j.1 : ℝ) + 1) / 2) /
          Real.Gamma ((n - (m : ℝ) + (j.1 : ℝ) + 1) / 2) * (√(2 * π))⁻¹ ^ j.1) =
      (2 : ℝ) ^ m / ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) := by
  rw [Finset.prod_mul_distrib, ← Equiv.prod_comp Fin.revPerm, ← prod_upperBartlett_normalizer m n,
    Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hrev : ((Fin.revPerm j).1 : ℝ) = (m : ℝ) - (j.1 : ℝ) - 1 := by
    change ((Fin.rev j).1 : ℝ) = _
    rw [Fin.val_rev, Nat.cast_sub j.isLt]
    push_cast
    ring
  have hexp : n - (m : ℝ) + ((Fin.revPerm j).1 : ℝ) + 1 = n - (j.1 : ℝ) := by
    rw [hrev]
    ring
  rw [hexp]

/-- Equivalence between joint independence plus marginal laws of an upper-triangular random
coordinate vector `Z` (with standard Gaussian strictly upper entries and diagonal marginal laws
`ν j`) and `HasLaw Z (Measure.pi ...)` for the corresponding product coordinate measure. -/
theorem iIndepFun_and_hasLaw_upperTriangle_iff_hasLaw_pi
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ν : Fin m → Measure ℝ) [∀ j, IsProbabilityMeasure (ν j)]
    {Z : Ω → TauCeti.upperTriangle m → ℝ} :
    (iIndepFun (fun (ij : TauCeti.upperTriangle m) (ω : Ω) ↦ Z ω ij) P ∧
      (∀ i j : Fin m, (h : i < j) →
        HasLaw (fun ω ↦ Z ω ⟨(i, j), h.le⟩) (gaussianReal 0 1) P) ∧
      (∀ j : Fin m,
        HasLaw (fun ω ↦ Z ω ⟨(j, j), le_rfl⟩) (ν j) P)) ↔
      HasLaw Z
        (Measure.pi fun ij : TauCeti.upperTriangle m ↦
          if ij.1.1 = ij.1.2 then ν ij.1.2 else gaussianReal 0 1) P := by
  set μ : TauCeti.upperTriangle m → Measure ℝ :=
    fun ij ↦ if ij.1.1 = ij.1.2 then ν ij.1.2 else gaussianReal 0 1
  have hμ_prob : ∀ ij, IsProbabilityMeasure (μ ij) := by
    intro ij
    dsimp only [μ]
    split_ifs <;> infer_instance
  constructor
  · rintro ⟨hindep, hoff, hdiag⟩
    have hcoord : ∀ ij : TauCeti.upperTriangle m, HasLaw (fun ω ↦ Z ω ij) (μ ij) P := by
      rintro ⟨⟨i, j⟩, hij⟩
      change i ≤ j at hij
      dsimp only [μ]
      rcases lt_or_eq_of_le hij with hlt | rfl
      · rw [ite_eq_right hlt.ne]
        exact hoff i j hlt
      · rw [ite_eq_left rfl]
        exact hdiag i
    exact hindep.hasLaw_pi hcoord
  · intro hZ_law
    have hP : IsProbabilityMeasure P := hZ_law.isProbabilityMeasure
    have hcoord : ∀ ij : TauCeti.upperTriangle m, HasLaw (fun ω ↦ Z ω ij) (μ ij) P :=
      fun ij ↦ (measurePreserving_eval μ ij).hasLaw.fun_comp hZ_law
    refine ⟨(iIndepFun_iff_hasLaw_pi_pi hcoord).2 hZ_law, fun i j hlt ↦ ?_, fun j ↦ ?_⟩
    · have h := hcoord ⟨(i, j), hlt.le⟩
      dsimp only [μ] at h
      rwa [ite_eq_right hlt.ne] at h
    · have h := hcoord ⟨(j, j), le_rfl⟩
      dsimp only [μ] at h
      rwa [ite_eq_left rfl] at h

/-! ### Section 3.1: Upper Bartlett decomposition for the Cholesky-Wishart distribution -/

/-- The coordinate measure at the on-or-above-diagonal position `ij` of the standard upper Bartlett
factor $Z$ of degree `n`: at a diagonal position `(j, j)` it is
`TauCeti.Probability.chiMeasure (n - j.1) 1` (matching $\chi_{n + 1 - j_{\mathrm{paper}}}$ in
1-based indexing $j_{\mathrm{paper}} = j.1 + 1$), and at a strictly upper position `(i, j)`
($i < j$) it is `gaussianReal 0 1`. -/
def upperBartlettCoordinateMeasure (n : ℝ) (ij : TauCeti.upperTriangle m) : Measure ℝ :=
  if ij.1.1 = ij.1.2 then TauCeti.Probability.chiMeasure (n - ij.1.2) 1 else gaussianReal 0 1

@[simp]
theorem upperBartlettCoordinateMeasure_of_eq (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 = ij.1.2) :
    upperBartlettCoordinateMeasure n ij = TauCeti.Probability.chiMeasure (n - ij.1.2) 1 :=
  ite_eq_left h

@[simp]
theorem upperBartlettCoordinateMeasure_of_ne (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 ≠ ij.1.2) :
    upperBartlettCoordinateMeasure n ij = gaussianReal 0 1 :=
  ite_eq_right h

private theorem upperBartlett_degreesOfFreedom_pos (hn : (m : ℝ) - 1 < n) (j : Fin m) :
    0 < n - (j.1 : ℝ) := by
  have hj : (j.1 : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  linarith

/-- For $n > m - 1$, `upperBartlettCoordinateMeasure` agrees with
`TauCeti.Probability.bartlettCoordinateMeasure` at the transposed lower-triangular index
`⟨(ij.1.2, ij.1.1), ij.2⟩`. -/
theorem upperBartlettCoordinateMeasure_eq_bartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n)
    (ij : TauCeti.upperTriangle m) :
    upperBartlettCoordinateMeasure n ij =
      TauCeti.Probability.bartlettCoordinateMeasure n ⟨(ij.1.2, ij.1.1), ij.2⟩ := by
  by_cases h : ij.1.1 = ij.1.2
  · have h' : (⟨(ij.1.2, ij.1.1), ij.2⟩ : TauCeti.lowerTriangle m).1.1 =
        (⟨(ij.1.2, ij.1.1), ij.2⟩ : TauCeti.lowerTriangle m).1.2 := h.symm
    have hk : 0 < n - (ij.1.2 : ℝ) := upperBartlett_degreesOfFreedom_pos hn ij.1.2
    rw [upperBartlettCoordinateMeasure_of_eq n h,
      TauCeti.Probability.bartlettCoordinateMeasure_of_eq n h',
      TauCeti.Probability.chiMeasure_eq_withDensity hk,
      ← withDensity_indicator measurableSet_Ioi]
    congr 1
    funext t
    by_cases ht : 0 < t
    · rw [Set.indicator_of_mem ht, TauCeti.Probability.chiPDF_of_pos hk zero_lt_one ht]
      simp only [div_one]
    · rw [Set.indicator_of_notMem ht, TauCeti.Probability.chiPDF_of_nonpos (not_lt.1 ht)]
  · have h' : (⟨(ij.1.2, ij.1.1), ij.2⟩ : TauCeti.lowerTriangle m).1.1 ≠
        (⟨(ij.1.2, ij.1.1), ij.2⟩ : TauCeti.lowerTriangle m).1.2 := Ne.symm h
    rw [upperBartlettCoordinateMeasure_of_ne n h,
      TauCeti.Probability.bartlettCoordinateMeasure_of_ne n h']

/-- The real density of `upperBartlettCoordinateMeasure n ij` with respect to Lebesgue measure. -/
def upperBartlettCoordinatePDFReal (n : ℝ) (ij : TauCeti.upperTriangle m) (t : ℝ) : ℝ :=
  if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (n - ij.1.2) 1 t else gaussianPDFReal 0 1 t

@[simp]
theorem upperBartlettCoordinatePDFReal_of_eq (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 = ij.1.2) (t : ℝ) :
    upperBartlettCoordinatePDFReal n ij t = TauCeti.Probability.chiPDFReal (n - ij.1.2) 1 t :=
  ite_eq_left h

@[simp]
theorem upperBartlettCoordinatePDFReal_of_ne (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 ≠ ij.1.2) (t : ℝ) :
    upperBartlettCoordinatePDFReal n ij t = gaussianPDFReal 0 1 t :=
  ite_eq_right h

@[fun_prop]
theorem measurable_upperBartlettCoordinatePDFReal (n : ℝ) (ij : TauCeti.upperTriangle m) :
    Measurable (upperBartlettCoordinatePDFReal n ij) := by
  unfold upperBartlettCoordinatePDFReal
  split_ifs
  · exact TauCeti.Probability.measurable_chiPDFReal (n - ij.1.2) 1
  · exact measurable_gaussianPDFReal 0 1

theorem upperBartlettCoordinateMeasure_eq_withDensity (hn : (m : ℝ) - 1 < n)
    (ij : TauCeti.upperTriangle m) :
    upperBartlettCoordinateMeasure n ij =
      volume.withDensity fun t ↦ ENNReal.ofReal (upperBartlettCoordinatePDFReal n ij t) := by
  unfold upperBartlettCoordinateMeasure upperBartlettCoordinatePDFReal
  split_ifs
  · rw [TauCeti.Probability.chiMeasure_eq_withDensity
      (upperBartlett_degreesOfFreedom_pos hn ij.1.2)]
    congr 1
    funext t
    exact TauCeti.Probability.chiPDF_eq_ofReal _ 1 t
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]

/-- Every upper Bartlett coordinate measure is $\sigma$-finite. -/
instance instSigmaFiniteUpperBartlettCoordinateMeasure (n : ℝ) (ij : TauCeti.upperTriangle m) :
    SigmaFinite (upperBartlettCoordinateMeasure n ij) := by
  unfold upperBartlettCoordinateMeasure
  split_ifs
  · exact sigmaFinite_chiMeasure_one _
  · infer_instance

theorem upperBartlettCoordinatePDFReal_nonneg (n : ℝ)
    (ij : TauCeti.upperTriangle m) (t : ℝ) :
    0 ≤ upperBartlettCoordinatePDFReal n ij t := by
  unfold upperBartlettCoordinatePDFReal
  split_ifs
  · exact TauCeti.Probability.chiPDFReal_nonneg _ 1 t
  · exact (gaussianPDFReal_pos 0 1 t one_ne_zero).le

/-- For $n > m - 1$, every upper Bartlett coordinate measure is a probability measure. -/
theorem isProbabilityMeasure_upperBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n)
    (ij : TauCeti.upperTriangle m) :
    IsProbabilityMeasure (upperBartlettCoordinateMeasure n ij) := by
  by_cases h : ij.1.1 = ij.1.2
  · rw [upperBartlettCoordinateMeasure_of_eq n h]
    exact TauCeti.Probability.isProbabilityMeasure_chiMeasure
      (upperBartlett_degreesOfFreedom_pos hn ij.1.2).le zero_lt_one
  · rw [upperBartlettCoordinateMeasure_of_ne n h]
    infer_instance

/-- For $n > m - 1$, the product of the upper Bartlett coordinate measures is Lebesgue measure on
the upper-triangular coordinate space weighted by the product of the coordinate densities. -/
theorem pi_upperBartlettCoordinateMeasure_eq_withDensity (hn : (m : ℝ) - 1 < n) :
    Measure.pi (upperBartlettCoordinateMeasure (m := m) n) =
      volume.withDensity fun z ↦
        ∏ ij : TauCeti.upperTriangle m,
          ENNReal.ofReal (upperBartlettCoordinatePDFReal n ij (z ij)) := by
  have hsigma : ∀ ij : TauCeti.upperTriangle m,
      SigmaFinite (volume.withDensity fun t ↦
        ENNReal.ofReal (upperBartlettCoordinatePDFReal n ij t)) := by
    intro ij
    rw [← upperBartlettCoordinateMeasure_eq_withDensity hn ij]
    infer_instance
  rw [funext (upperBartlettCoordinateMeasure_eq_withDensity hn), volume_pi,
    TauCeti.pi_withDensity _ fun ij ↦
      (measurable_upperBartlettCoordinatePDFReal n ij).ennreal_ofReal]

/-- For $n > m - 1$, the product of the upper Bartlett coordinate measures assigns zero mass to the
complement of `posDiagUpperRegion m`. -/
theorem pi_upperBartlettCoordinateMeasure_compl_posDiagUpperRegion (hn : (m : ℝ) - 1 < n) :
    Measure.pi (upperBartlettCoordinateMeasure (m := m) n) (posDiagUpperRegion m)ᶜ = 0 := by
  rw [pi_upperBartlettCoordinateMeasure_eq_withDensity hn,
    withDensity_apply _ (measurableSet_posDiagUpperRegion m).compl]
  refine setLIntegral_eq_zero (measurableSet_posDiagUpperRegion m).compl fun z hz ↦ ?_
  exact prod_ofReal_chiPDFReal_ite_gaussianPDFReal_of_notMem (fun j : Fin m ↦ n - j.1) hz

/-- For $n > m - 1$, restricting `Measure.pi (upperBartlettCoordinateMeasure n)` to
`posDiagUpperRegion m` leaves it unchanged. -/
theorem restrict_posDiagUpperRegion_pi_upperBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n) :
    (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).restrict (posDiagUpperRegion m) =
      Measure.pi (upperBartlettCoordinateMeasure (m := m) n) :=
  Measure.restrict_eq_self_of_ae_mem <| by
    rw [ae_iff]
    exact pi_upperBartlettCoordinateMeasure_compl_posDiagUpperRegion hn

/-- Pointwise density factorization for the upper Bartlett decomposition $U_A = Z U_\Sigma$:
for $n > m - 1$ and $z \in \mathrm{posDiagUpperRegion}\ m$, the Jacobian determinant
$\prod_{j=1}^m (u_\Sigma)_{jj}^j$ of right multiplication by $U_\Sigma$ times the Cholesky-Wishart
density at $Z U_\Sigma$ equals the product of the upper Bartlett coordinate densities at $Z$. -/
theorem upperRightMulJacobian_mul_cholWishartPDFReal_eq_prod_upperBartlettCoordinatePDFReal
    (hn : (m : ℝ) - 1 < n) (U_S : PosDiagUpperTriangular m) {z : TauCeti.upperTriangle m → ℝ}
    (hz : z ∈ posDiagUpperRegion m) :
    (∏ j : Fin m, U_S.1 j j ^ (j.1 + 1)) *
        cholWishartPDFReal n U_S (upperRightMul m U_S.1 z) =
      ∏ ij : TauCeti.upperTriangle m, upperBartlettCoordinatePDFReal n ij (z ij) := by
  have hpos : ∀ j : Fin m, 0 < z ⟨(j, j), le_rfl⟩ := mem_posDiagUpperRegion.1 hz
  have hu : upperRightMul m U_S.1 z ∈ posDiagUpperRegion m :=
    (upperRightMul_mem_posDiagUpperRegion_iff U_S).2 hz
  have hnorm : upperTriangleMatrix m (upperRightMul m U_S.1 z) * U_S.1⁻¹ =
      upperTriangleMatrix m z := by
    rw [upperTriangleMatrix_upperRightMul U_S.2.1, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ U_S.isUnit_det, Matrix.mul_one]
  have hdiag : (∏ j : Fin m, U_S.1 j j ^ (j.1 + 1)) *
        (∏ j : Fin m, (upperRightMul m U_S.1 z ⟨(j, j), le_rfl⟩) ^ (n - (j.1 : ℝ) - 1)) =
      U_S.1.det ^ n * ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1) := by
    have hnn : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ U_S.1 j j :=
      fun j _ ↦ (U_S.2.2 j).le
    rw [U_S.det_eq_prod_diag, ← Real.finsetProd_rpow _ _ hnn,
      mul_comm (∏ j : Fin m, U_S.1 j j ^ n), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [upperRightMul_diag U_S.2.1, Real.mul_rpow (hpos j).le (U_S.2.2 j).le,
      mul_left_comm (U_S.1 j j ^ (j.1 + 1)), ← Real.rpow_natCast (U_S.1 j j) (j.1 + 1),
      ← Real.rpow_add (U_S.2.2 j)]
    have hexp : ((j.1 + 1 : ℕ) : ℝ) + (n - (j.1 : ℝ) - 1) = n := by
      push_cast
      ring
    rw [hexp]
  have hdet_ne : U_S.1.det ^ n ≠ 0 := (Real.rpow_pos_of_pos U_S.det_pos n).ne'
  rw [cholWishartPDFReal_of_mem n U_S hu, hnorm,
    show upperBartlettCoordinatePDFReal n = fun ij t ↦
      if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (n - ij.1.2) 1 t
      else gaussianPDFReal 0 1 t from rfl,
    prod_upperTriangle_chiPDFReal_ite_gaussianPDFReal
      (fun j : Fin m ↦ upperBartlett_degreesOfFreedom_pos hn j) hz,
    prod_upperBartlett_normalizer]
  calc
    (∏ j : Fin m, U_S.1 j j ^ (j.1 + 1)) *
        ((2 : ℝ) ^ m /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n *
              TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ∏ j : Fin m, upperRightMul m U_S.1 z ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1))
      = (2 : ℝ) ^ m /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * U_S.1.det ^ n *
              TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ((∏ j : Fin m, U_S.1 j j ^ (j.1 + 1)) *
            ∏ j : Fin m, upperRightMul m U_S.1 z ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1)) := by
          ring
    _ = ((2 : ℝ) ^ m * U_S.1.det ^ n) /
            (((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
              U_S.1.det ^ n) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1) := by
          rw [hdiag]
          ring
    _ = (2 : ℝ) ^ m /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (n - (j.1 : ℝ) - 1) := by
          rw [mul_div_mul_right _ _ hdet_ne]

/-- **Forward upper Bartlett pushforward for the Cholesky-Wishart distribution**:
for $n > m - 1$ and $U_\Sigma \in \mathrm{PosDiagUpperTriangular}(m)$, right multiplication
$Z \mapsto Z U_\Sigma$ pushes forward the product of the upper Bartlett coordinate measures to
`cholWishartMeasure n U_S`. -/
theorem map_upperRightMul_pi_upperBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map (upperRightMul m U_S.1) =
      cholWishartMeasure n U_S := by
  rw [cholWishartMeasure_eq_restrict_withDensity hn U_S,
    ← map_upperRightMul_withDensity_mul_posDiagUpperRegion U_S
      (measurable_cholWishartPDF n U_S),
    ← restrict_posDiagUpperRegion_pi_upperBartlettCoordinateMeasure hn,
    pi_upperBartlettCoordinateMeasure_eq_withDensity hn,
    restrict_withDensity (measurableSet_posDiagUpperRegion m)]
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem (measurableSet_posDiagUpperRegion m)] with z hz
  rw [← ENNReal.ofReal_prod_of_nonneg fun ij _ ↦
      upperBartlettCoordinatePDFReal_nonneg n ij (z ij),
    cholWishartPDF_def,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ pow_nonneg (U_S.2.2 j).le _),
    upperRightMulJacobian_mul_cholWishartPDFReal_eq_prod_upperBartlettCoordinatePDFReal hn U_S hz]

/-- Right multiplication by $U_\Sigma^{-1}$ is a left inverse to right multiplication by
$U_\Sigma$ on upper-triangular coordinates. -/
@[simp]
theorem upperRightMul_inv_comp_upperRightMul (U_S : PosDiagUpperTriangular m) :
    (upperRightMul m U_S.1⁻¹).comp (upperRightMul m U_S.1) =
      ContinuousLinearMap.id ℝ (TauCeti.upperTriangle m → ℝ) := by
  rw [← upperRightMul_mul U_S.2.1 U_S.1⁻¹, Matrix.mul_nonsing_inv _ U_S.isUnit_det,
    upperRightMul_one]

/-- Right multiplication by $U_\Sigma$ is a right inverse to right multiplication by
$U_\Sigma^{-1}$ on upper-triangular coordinates. -/
@[simp]
theorem upperRightMul_comp_upperRightMul_inv (U_S : PosDiagUpperTriangular m) :
    (upperRightMul m U_S.1).comp (upperRightMul m U_S.1⁻¹) =
      ContinuousLinearMap.id ℝ (TauCeti.upperTriangle m → ℝ) := by
  have hinv : U_S.1⁻¹.IsUpperTriangular :=
    isUpperTriangular_inv_of_isUpperTriangular U_S.2.1 U_S.isUnit_det
  rw [← upperRightMul_mul hinv U_S.1, Matrix.nonsing_inv_mul _ U_S.isUnit_det,
    upperRightMul_one]

/-- **Inverse upper Bartlett pushforward for the Cholesky-Wishart distribution**:
for $n > m - 1$ and $U_\Sigma \in \mathrm{PosDiagUpperTriangular}(m)$, right multiplication
$U_A \mapsto U_A U_\Sigma^{-1}$ pushes forward `cholWishartMeasure n U_S` to the product of the
upper Bartlett coordinate measures. -/
theorem map_upperRightMul_inv_cholWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) :
    (cholWishartMeasure n U_S).map (upperRightMul m U_S.1⁻¹) =
      Measure.pi (upperBartlettCoordinateMeasure (m := m) n) := by
  rw [← map_upperRightMul_pi_upperBartlettCoordinateMeasure hn U_S,
    Measure.map_map (upperRightMul m U_S.1⁻¹).continuous.measurable
      (upperRightMul m U_S.1).continuous.measurable]
  change (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)).map
      ⇑((upperRightMul m U_S.1⁻¹).comp (upperRightMul m U_S.1)) = _
  rw [upperRightMul_inv_comp_upperRightMul, ContinuousLinearMap.coe_id', Measure.map_id]

/-- **Measure-level upper Bartlett characterization of the Cholesky-Wishart distribution**:
for $n > m - 1$, $U_\Sigma \in \mathrm{PosDiagUpperTriangular}(m)$, and any measure $\mu$ on
upper-triangular coordinates, $\mu$ is the product of the upper Bartlett coordinate measures if and
only if its pushforward under $Z \mapsto U_A = Z U_\Sigma$ is `cholWishartMeasure n U_S`. -/
theorem wishart_bartlett_measure_iff (hn : (m : ℝ) - 1 < n)
    (U_S : PosDiagUpperTriangular m) (μ : Measure (TauCeti.upperTriangle m → ℝ)) :
    μ = Measure.pi (upperBartlettCoordinateMeasure (m := m) n) ↔
      μ.map (upperRightMul m U_S.1) = cholWishartMeasure n U_S := by
  constructor
  · rintro rfl
    exact map_upperRightMul_pi_upperBartlettCoordinateMeasure hn U_S
  · intro hmap
    calc
      μ = (μ.map (upperRightMul m U_S.1)).map (upperRightMul m U_S.1⁻¹) := by
        rw [Measure.map_map (upperRightMul m U_S.1⁻¹).continuous.measurable
            (upperRightMul m U_S.1).continuous.measurable]
        change μ = μ.map ⇑((upperRightMul m U_S.1⁻¹).comp (upperRightMul m U_S.1))
        rw [upperRightMul_inv_comp_upperRightMul, ContinuousLinearMap.coe_id', Measure.map_id]
      _ = Measure.pi (upperBartlettCoordinateMeasure (m := m) n) := by
        rw [hmap, map_upperRightMul_inv_cholWishartMeasure hn U_S]

/-- **Upper Bartlett decomposition for the Cholesky-Wishart distribution**:
for $n > m - 1$, $U_\Sigma \in \mathrm{PosDiagUpperTriangular}(m)$, and any random upper-triangular
coordinate vector $Z$, the entries of $Z$ are mutually independent with
$z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $z_{jj} \sim \chi_{n - j.1}$ (matching
$\chi_{n + 1 - j_{\mathrm{paper}}}$) if and only if
$U_A = Z U_\Sigma \sim \mathrm{chol}\mathcal{W}_m(n, U_\Sigma)$. -/
theorem wishart_bartlett_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (U_S : PosDiagUpperTriangular m)
    {Z : Ω → TauCeti.upperTriangle m → ℝ} :
    (iIndepFun (fun (ij : TauCeti.upperTriangle m) (ω : Ω) ↦ Z ω ij) P ∧
      (∀ i j : Fin m, (h : i < j) →
        HasLaw (fun ω ↦ Z ω ⟨(i, j), h.le⟩) (gaussianReal 0 1) P) ∧
      (∀ j : Fin m,
        HasLaw (fun ω ↦ Z ω ⟨(j, j), le_rfl⟩)
          (TauCeti.Probability.chiMeasure (n - j.1) 1) P)) ↔
      HasLaw (fun ω ↦ upperRightMul m U_S.1 (Z ω)) (cholWishartMeasure n U_S) P := by
  have hχ : ∀ j : Fin m, IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n - j.1) 1) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_chiMeasure
      (upperBartlett_degreesOfFreedom_pos hn j).le zero_lt_one
  rw [iIndepFun_and_hasLaw_upperTriangle_iff_hasLaw_pi
    (fun j : Fin m ↦ TauCeti.Probability.chiMeasure (n - j.1) 1)]
  change HasLaw Z (Measure.pi (upperBartlettCoordinateMeasure (m := m) n)) P ↔ _
  constructor
  · intro hZ_law
    have hUA : AEMeasurable (fun ω ↦ upperRightMul m U_S.1 (Z ω)) P :=
      (upperRightMul m U_S.1).continuous.measurable.comp_aemeasurable hZ_law.aemeasurable
    refine ⟨hUA, ?_⟩
    change P.map (upperRightMul m U_S.1 ∘ Z) = cholWishartMeasure n U_S
    rw [← AEMeasurable.map_map_of_aemeasurable
        (upperRightMul m U_S.1).continuous.aemeasurable hZ_law.aemeasurable,
      hZ_law.map_eq, map_upperRightMul_pi_upperBartlettCoordinateMeasure hn U_S]
  · intro hUA_law
    have hZeq : Z = fun ω ↦ upperRightMul m U_S.1⁻¹ (upperRightMul m U_S.1 (Z ω)) := by
      funext ω
      change Z ω = ((upperRightMul m U_S.1⁻¹).comp (upperRightMul m U_S.1)) (Z ω)
      rw [upperRightMul_inv_comp_upperRightMul, ContinuousLinearMap.id_apply]
    have hZ : AEMeasurable Z P := by
      rw [hZeq]
      exact (upperRightMul m U_S.1⁻¹).continuous.measurable.comp_aemeasurable
        hUA_law.aemeasurable
    refine ⟨hZ, (wishart_bartlett_measure_iff hn U_S (P.map Z)).2 ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable
      (upperRightMul m U_S.1).continuous.aemeasurable hZ]
    exact hUA_law.map_eq

/-! ### Section 3.2: Bartlett decomposition for the Cholesky-inverse-Wishart distribution -/

/-- The coordinate measure at the on-or-above-diagonal position `ij` of the inverse-Wishart upper
Bartlett factor $Z$ of degree `n`: at a diagonal position `(j, j)` it is
`TauCeti.Probability.chiMeasure (n - (m : ℝ) + (j.1 : ℝ) + 1) 1` (matching
$\chi_{n - m + j_{\mathrm{paper}}}$ in 1-based indexing $j_{\mathrm{paper}} = j.1 + 1$), and at a
strictly upper position `(i, j)` ($i < j$) it is `gaussianReal 0 1`. -/
def invBartlettCoordinateMeasure (n : ℝ) (ij : TauCeti.upperTriangle m) : Measure ℝ :=
  if ij.1.1 = ij.1.2 then TauCeti.Probability.chiMeasure (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1
  else gaussianReal 0 1

@[simp]
theorem invBartlettCoordinateMeasure_of_eq (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 = ij.1.2) :
    invBartlettCoordinateMeasure n ij =
      TauCeti.Probability.chiMeasure (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1 :=
  ite_eq_left h

@[simp]
theorem invBartlettCoordinateMeasure_of_ne (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 ≠ ij.1.2) :
    invBartlettCoordinateMeasure n ij = gaussianReal 0 1 :=
  ite_eq_right h

private theorem invBartlett_degreesOfFreedom_pos (hn : (m : ℝ) - 1 < n) (j : Fin m) :
    0 < n - (m : ℝ) + (j.1 : ℝ) + 1 := by
  have hj : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg j.1
  linarith

/-- The real density of `invBartlettCoordinateMeasure n ij` with respect to Lebesgue measure. -/
def invBartlettCoordinatePDFReal (n : ℝ) (ij : TauCeti.upperTriangle m) (t : ℝ) : ℝ :=
  if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1 t
  else gaussianPDFReal 0 1 t

@[simp]
theorem invBartlettCoordinatePDFReal_of_eq (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 = ij.1.2) (t : ℝ) :
    invBartlettCoordinatePDFReal n ij t =
      TauCeti.Probability.chiPDFReal (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1 t :=
  ite_eq_left h

@[simp]
theorem invBartlettCoordinatePDFReal_of_ne (n : ℝ) {ij : TauCeti.upperTriangle m}
    (h : ij.1.1 ≠ ij.1.2) (t : ℝ) :
    invBartlettCoordinatePDFReal n ij t = gaussianPDFReal 0 1 t :=
  ite_eq_right h

@[fun_prop]
theorem measurable_invBartlettCoordinatePDFReal (n : ℝ) (ij : TauCeti.upperTriangle m) :
    Measurable (invBartlettCoordinatePDFReal n ij) := by
  unfold invBartlettCoordinatePDFReal
  split_ifs
  · exact TauCeti.Probability.measurable_chiPDFReal (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1
  · exact measurable_gaussianPDFReal 0 1

theorem invBartlettCoordinateMeasure_eq_withDensity (hn : (m : ℝ) - 1 < n)
    (ij : TauCeti.upperTriangle m) :
    invBartlettCoordinateMeasure n ij =
      volume.withDensity fun t ↦ ENNReal.ofReal (invBartlettCoordinatePDFReal n ij t) := by
  unfold invBartlettCoordinateMeasure invBartlettCoordinatePDFReal
  split_ifs
  · rw [TauCeti.Probability.chiMeasure_eq_withDensity (invBartlett_degreesOfFreedom_pos hn ij.1.2)]
    congr 1
    funext t
    exact TauCeti.Probability.chiPDF_eq_ofReal _ 1 t
  · rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def]

/-- Every inverse-Wishart Bartlett coordinate measure is $\sigma$-finite. -/
instance instSigmaFiniteInvBartlettCoordinateMeasure (n : ℝ) (ij : TauCeti.upperTriangle m) :
    SigmaFinite (invBartlettCoordinateMeasure n ij) := by
  unfold invBartlettCoordinateMeasure
  split_ifs
  · exact sigmaFinite_chiMeasure_one _
  · infer_instance

theorem invBartlettCoordinatePDFReal_nonneg (n : ℝ)
    (ij : TauCeti.upperTriangle m) (t : ℝ) :
    0 ≤ invBartlettCoordinatePDFReal n ij t := by
  unfold invBartlettCoordinatePDFReal
  split_ifs
  · exact TauCeti.Probability.chiPDFReal_nonneg _ 1 t
  · exact (gaussianPDFReal_pos 0 1 t one_ne_zero).le

/-- For $n > m - 1$, every inverse-Wishart Bartlett coordinate measure is a probability measure. -/
theorem isProbabilityMeasure_invBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n)
    (ij : TauCeti.upperTriangle m) :
    IsProbabilityMeasure (invBartlettCoordinateMeasure n ij) := by
  by_cases h : ij.1.1 = ij.1.2
  · rw [invBartlettCoordinateMeasure_of_eq n h]
    exact TauCeti.Probability.isProbabilityMeasure_chiMeasure
      (invBartlett_degreesOfFreedom_pos hn ij.1.2).le zero_lt_one
  · rw [invBartlettCoordinateMeasure_of_ne n h]
    infer_instance

/-- For $n > m - 1$, the product of the inverse-Wishart Bartlett coordinate measures is Lebesgue
measure on the upper-triangular coordinate space weighted by the product of the coordinate
densities. -/
theorem pi_invBartlettCoordinateMeasure_eq_withDensity (hn : (m : ℝ) - 1 < n) :
    Measure.pi (invBartlettCoordinateMeasure (m := m) n) =
      volume.withDensity fun z ↦
        ∏ ij : TauCeti.upperTriangle m,
          ENNReal.ofReal (invBartlettCoordinatePDFReal n ij (z ij)) := by
  have hsigma : ∀ ij : TauCeti.upperTriangle m,
      SigmaFinite (volume.withDensity fun t ↦
        ENNReal.ofReal (invBartlettCoordinatePDFReal n ij t)) := by
    intro ij
    rw [← invBartlettCoordinateMeasure_eq_withDensity hn ij]
    infer_instance
  rw [funext (invBartlettCoordinateMeasure_eq_withDensity hn), volume_pi,
    TauCeti.pi_withDensity _ fun ij ↦
      (measurable_invBartlettCoordinatePDFReal n ij).ennreal_ofReal]

/-- For $n > m - 1$, the product of the inverse-Wishart Bartlett coordinate measures assigns zero
mass to the complement of `posDiagUpperRegion m`. -/
theorem pi_invBartlettCoordinateMeasure_compl_posDiagUpperRegion (hn : (m : ℝ) - 1 < n) :
    Measure.pi (invBartlettCoordinateMeasure (m := m) n) (posDiagUpperRegion m)ᶜ = 0 := by
  rw [pi_invBartlettCoordinateMeasure_eq_withDensity hn,
    withDensity_apply _ (measurableSet_posDiagUpperRegion m).compl]
  refine setLIntegral_eq_zero (measurableSet_posDiagUpperRegion m).compl fun z hz ↦ ?_
  exact prod_ofReal_chiPDFReal_ite_gaussianPDFReal_of_notMem
    (fun j : Fin m ↦ n - (m : ℝ) + (j.1 : ℝ) + 1) hz

/-- For $n > m - 1$, restricting `Measure.pi (invBartlettCoordinateMeasure n)` to
`posDiagUpperRegion m` leaves it unchanged. -/
theorem restrict_posDiagUpperRegion_pi_invBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n) :
    (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).restrict (posDiagUpperRegion m) =
      Measure.pi (invBartlettCoordinateMeasure (m := m) n) :=
  Measure.restrict_eq_self_of_ae_mem <| by
    rw [ae_iff]
    exact pi_invBartlettCoordinateMeasure_compl_posDiagUpperRegion hn

/-- **Pointwise density factorization for the inverse-Wishart Bartlett decomposition**
$U_B = Z^{-1} U_\Omega$: for $n > m - 1$ and $z \in \mathrm{posDiagUpperRegion}\ m$, the Jacobian
determinant $(\prod_{j=1}^m (u_\Omega)_{jj}^j) |Z|^{-(m+1)}$ of $Z \mapsto U_B = Z^{-1} U_\Omega$
multiplied by the Cholesky-inverse-Wishart density at $Z^{-1} U_\Omega$ equals the product of the
inverse-Wishart Bartlett coordinate densities at $Z$:
$$p_Z(Z \mid n) = p_{U_B}(Z^{-1} U_\Omega \mid n, U_\Omega) |J_{U_B}(Z)|
  = \left(\prod_{j=1}^m \chi_{n-m+j}(z_{jj})\right)
    \left(\prod_{j=2}^m \prod_{i=1}^{j-1} \mathcal{N}(z_{ij} \mid 0, 1)\right).$$ -/
theorem upperLeftDivJacobian_mul_cholInvWishartPDFReal_eq_prod_invBartlettCoordinatePDFReal
    (hn : (m : ℝ) - 1 < n) (U_Ω : PosDiagUpperTriangular m) {z : TauCeti.upperTriangle m → ℝ}
    (hz : z ∈ posDiagUpperRegion m) :
    ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
        (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1))) *
        cholInvWishartPDFReal n U_Ω (upperLeftDivCoordinates m U_Ω.1 z) =
      ∏ ij : TauCeti.upperTriangle m, invBartlettCoordinatePDFReal n ij (z ij) := by
  have hpos : ∀ j : Fin m, 0 < z ⟨(j, j), le_rfl⟩ := mem_posDiagUpperRegion.1 hz
  have hu : upperLeftDivCoordinates m U_Ω.1 z ∈ posDiagUpperRegion m :=
    upperLeftDivCoordinates_mem_posDiagUpperRegion U_Ω hz
  have hz_unit : IsUnit (upperTriangleMatrix m z).det := isUnit_det_upperTriangleMatrix hz
  have hnorm : U_Ω.1 * (upperTriangleMatrix m (upperLeftDivCoordinates m U_Ω.1 z))⁻¹ =
      upperTriangleMatrix m z := by
    rw [upperTriangleMatrix_upperLeftDivCoordinates U_Ω.2.1 hz_unit, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ hz_unit, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ U_Ω.isUnit_det, Matrix.one_mul]
  have hnn_z : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ z ⟨(j, j), le_rfl⟩ :=
    fun j _ ↦ (hpos j).le
  have hnn_U : ∀ j ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ U_Ω.1 j j :=
    fun j _ ↦ (U_Ω.2.2 j).le
  have hdetZ : (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1)) =
      ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1)) := by
    rw [det_upperTriangleMatrix, Real.finsetProd_rpow _ _ hnn_z]
  have hdetU : U_Ω.1.det ^ n = ∏ j : Fin m, U_Ω.1 j j ^ n := by
    rw [U_Ω.det_eq_prod_diag, Real.finsetProd_rpow _ _ hnn_U]
  have hdiag : (∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) * U_Ω.1.det ^ n *
        (∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1))) *
        (∏ j : Fin m,
          (upperLeftDivCoordinates m U_Ω.1 z ⟨(j, j), le_rfl⟩) ^ (-(n + (j.1 : ℝ) + 1))) =
      ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) + (j.1 : ℝ) + 1 - 1) := by
    rw [hdetU, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hzj : 0 < z ⟨(j, j), le_rfl⟩ := hpos j
    have hUj : 0 < U_Ω.1 j j := U_Ω.2.2 j
    rw [upperLeftDivCoordinates_diag U_Ω.2.1 hz_unit j,
      Real.mul_rpow (inv_nonneg.2 hzj.le) hUj.le,
      Real.inv_rpow hzj.le, ← Real.rpow_neg hzj.le, neg_neg]
    have hU_one : U_Ω.1 j j ^ (j.1 + 1) * U_Ω.1 j j ^ n *
        U_Ω.1 j j ^ (-(n + (j.1 : ℝ) + 1)) = 1 := by
      rw [← Real.rpow_natCast (U_Ω.1 j j) (j.1 + 1), ← Real.rpow_add hUj, ← Real.rpow_add hUj]
      have hexpU : ((j.1 + 1 : ℕ) : ℝ) + n + -(n + (j.1 : ℝ) + 1) = 0 := by
        push_cast
        ring
      rw [hexpU, Real.rpow_zero]
    have hz_pow : z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1)) *
        z ⟨(j, j), le_rfl⟩ ^ (n + (j.1 : ℝ) + 1) =
        z ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) + (j.1 : ℝ) + 1 - 1) := by
      rw [← Real.rpow_add hzj]
      congr 1
      ring
    calc
      U_Ω.1 j j ^ (j.1 + 1) * U_Ω.1 j j ^ n * z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1)) *
          (z ⟨(j, j), le_rfl⟩ ^ (n + (j.1 : ℝ) + 1) * U_Ω.1 j j ^ (-(n + (j.1 : ℝ) + 1)))
        = (U_Ω.1 j j ^ (j.1 + 1) * U_Ω.1 j j ^ n * U_Ω.1 j j ^ (-(n + (j.1 : ℝ) + 1))) *
            (z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1)) *
              z ⟨(j, j), le_rfl⟩ ^ (n + (j.1 : ℝ) + 1)) := by ring
      _ = z ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) + (j.1 : ℝ) + 1 - 1) := by
          rw [hU_one, one_mul, hz_pow]
  rw [cholInvWishartPDFReal_of_mem n U_Ω hu, hnorm, hdetZ,
    show invBartlettCoordinatePDFReal n = fun ij t ↦
      if ij.1.1 = ij.1.2 then TauCeti.Probability.chiPDFReal (n - (m : ℝ) + (ij.1.2 : ℝ) + 1) 1 t
      else gaussianPDFReal 0 1 t from rfl,
    prod_upperTriangle_chiPDFReal_ite_gaussianPDFReal
      (fun j : Fin m ↦ invBartlett_degreesOfFreedom_pos hn j) hz,
    prod_invBartlett_normalizer]
  calc
    ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
        (∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1)))) *
        ((2 : ℝ) ^ m * U_Ω.1.det ^ n /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ∏ j : Fin m,
            upperLeftDivCoordinates m U_Ω.1 z ⟨(j, j), le_rfl⟩ ^ (-(n + (j.1 : ℝ) + 1)))
      = (2 : ℝ) ^ m /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ((∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) * U_Ω.1.det ^ n *
            (∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (-((m : ℝ) + 1))) *
            ∏ j : Fin m,
              upperLeftDivCoordinates m U_Ω.1 z ⟨(j, j), le_rfl⟩ ^ (-(n + (j.1 : ℝ) + 1))) := by
          ring
    _ = (2 : ℝ) ^ m /
            ((2 : ℝ) ^ (n * (m : ℝ) / 2) * TauCeti.multivariateGamma m (n / 2)) *
          Real.exp (-‖upperTriangleMatrix m z‖ ^ 2 / 2) *
          ∏ j : Fin m, z ⟨(j, j), le_rfl⟩ ^ (n - (m : ℝ) + (j.1 : ℝ) + 1 - 1) := by
          rw [hdiag]

/-- **Forward Bartlett pushforward for the Cholesky-inverse-Wishart distribution**:
for $n > m - 1$ and $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, the transformation
$Z \mapsto U_B = Z^{-1} U_\Omega$ (`upperLeftDivCoordinates m U_Ω.1`) pushes forward the product of
the inverse-Wishart Bartlett coordinate measures to `cholInvWishartMeasure n U_Ω`. -/
theorem map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    (Measure.pi (invBartlettCoordinateMeasure (m := m) n)).map
        (upperLeftDivCoordinates m U_Ω.1) =
      cholInvWishartMeasure n U_Ω := by
  rw [cholInvWishartMeasure_eq_restrict_withDensity hn U_Ω,
    ← map_upperLeftDivCoordinates_withDensity_mul_posDiagUpperRegion U_Ω
      (measurable_cholInvWishartPDF n U_Ω),
    ← restrict_posDiagUpperRegion_pi_invBartlettCoordinateMeasure hn,
    pi_invBartlettCoordinateMeasure_eq_withDensity hn,
    restrict_withDensity (measurableSet_posDiagUpperRegion m)]
  refine congrArg (Measure.map _) (withDensity_congr_ae ?_)
  filter_upwards [ae_restrict_mem (measurableSet_posDiagUpperRegion m)] with z hz
  have hJ_pos : 0 ≤ (∏ j : Fin m, U_Ω.1 j j ^ (j.1 + 1)) *
      (upperTriangleMatrix m z).det ^ (-((m : ℝ) + 1)) :=
    mul_nonneg (Finset.prod_nonneg fun j _ ↦ pow_nonneg (U_Ω.2.2 j).le _)
      (Real.rpow_nonneg (det_upperTriangleMatrix_pos hz).le _)
  rw [← ENNReal.ofReal_prod_of_nonneg fun ij _ ↦
      invBartlettCoordinatePDFReal_nonneg n ij (z ij),
    cholInvWishartPDF_def,
    ← ENNReal.ofReal_mul hJ_pos,
    upperLeftDivJacobian_mul_cholInvWishartPDFReal_eq_prod_invBartlettCoordinatePDFReal hn U_Ω hz]

/-- `upperInvCoordinates m r` lies in `posDiagUpperRegion m` if and only if `r` lies in
`posDiagUpperRegion m` (without any prior invertibility hypothesis on `r`). -/
theorem upperInvCoordinates_mem_posDiagUpperRegion_iff
    {r : TauCeti.upperTriangle m → ℝ} :
    upperInvCoordinates m r ∈ posDiagUpperRegion m ↔ r ∈ posDiagUpperRegion m := by
  refine ⟨fun h ↦ mem_posDiagUpperRegion.2 fun i ↦ ?_, upperInvCoordinates_mem_posDiagUpperRegion⟩
  have hi : 0 < upperInvCoordinates m r ⟨(i, i), le_rfl⟩ := mem_posDiagUpperRegion.1 h i
  by_cases hr : IsUnit (upperTriangleMatrix m r).det
  · rw [upperInvCoordinates_diag hr i] at hi
    exact inv_pos.1 hi
  · rw [upperInvCoordinates_apply, Matrix.nonsing_inv_apply_not_isUnit _ hr,
      Matrix.zero_apply] at hi
    exact (lt_irrefl 0 hi).elim

/-- For any $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$ and any coordinate vector `z`
(with no prior hypotheses on `z`), `upperLeftDivCoordinates m U_Ω.1 z` lies in
`posDiagUpperRegion m` if and only if `z` lies in `posDiagUpperRegion m`. -/
theorem upperLeftDivCoordinates_mem_posDiagUpperRegion_iff (U_Ω : PosDiagUpperTriangular m)
    {z : TauCeti.upperTriangle m → ℝ} :
    upperLeftDivCoordinates m U_Ω.1 z ∈ posDiagUpperRegion m ↔ z ∈ posDiagUpperRegion m := by
  rw [upperLeftDivCoordinates_def, upperRightMul_mem_posDiagUpperRegion_iff,
    upperInvCoordinates_mem_posDiagUpperRegion_iff]

/-- For any $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$ and any coordinate vector `u`
(with no prior hypotheses on `u`), `upperLeftDivInvCoordinates m U_Ω.1 u` lies in
`posDiagUpperRegion m` if and only if `u` lies in `posDiagUpperRegion m`. -/
theorem upperLeftDivInvCoordinates_mem_posDiagUpperRegion_iff (U_Ω : PosDiagUpperTriangular m)
    {u : TauCeti.upperTriangle m → ℝ} :
    upperLeftDivInvCoordinates m U_Ω.1 u ∈ posDiagUpperRegion m ↔ u ∈ posDiagUpperRegion m := by
  rw [upperLeftDivInvCoordinates_def, upperLeftMul_mem_posDiagUpperRegion_iff,
    upperInvCoordinates_mem_posDiagUpperRegion_iff]

@[simp]
theorem preimage_upperLeftDivCoordinates_posDiagUpperRegion (U_Ω : PosDiagUpperTriangular m) :
    upperLeftDivCoordinates m U_Ω.1 ⁻¹' posDiagUpperRegion m = posDiagUpperRegion m := by
  ext z
  exact upperLeftDivCoordinates_mem_posDiagUpperRegion_iff U_Ω

/-- `cholInvWishartMeasure n U_Ω` assigns zero mass to the complement of `posDiagUpperRegion m`. -/
theorem cholInvWishartMeasure_compl_posDiagUpperRegion (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    cholInvWishartMeasure n U_Ω (posDiagUpperRegion m)ᶜ = 0 := by
  rw [cholInvWishartMeasure_eq_withDensity hn U_Ω,
    withDensity_apply _ (measurableSet_posDiagUpperRegion m).compl]
  exact setLIntegral_eq_zero (measurableSet_posDiagUpperRegion m).compl fun u hu ↦
    cholInvWishartPDF_of_notMem n U_Ω hu

/-- **Inverse Bartlett pushforward for the Cholesky-inverse-Wishart distribution**:
for $n > m - 1$ and $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, the inverse transformation
$U_B \mapsto Z = U_\Omega U_B^{-1}$ (`upperLeftDivInvCoordinates m U_Ω.1`) pushes forward
`cholInvWishartMeasure n U_Ω` to the product of the inverse-Wishart Bartlett coordinate
measures. -/
theorem map_upperLeftDivInvCoordinates_cholInvWishartMeasure (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) :
    (cholInvWishartMeasure n U_Ω).map (upperLeftDivInvCoordinates m U_Ω.1) =
      Measure.pi (invBartlettCoordinateMeasure (m := m) n) := by
  rw [← map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure hn U_Ω,
    Measure.map_map (measurable_upperLeftDivInvCoordinates U_Ω.1)
      (measurable_upperLeftDivCoordinates U_Ω.1)]
  have hae : ∀ᵐ z ∂Measure.pi (invBartlettCoordinateMeasure (m := m) n),
      z ∈ posDiagUpperRegion m := by
    rw [ae_iff]
    exact pi_invBartlettCoordinateMeasure_compl_posDiagUpperRegion hn
  have hcongr : upperLeftDivInvCoordinates m U_Ω.1 ∘ upperLeftDivCoordinates m U_Ω.1
      =ᵐ[Measure.pi (invBartlettCoordinateMeasure (m := m) n)] id :=
    hae.mono fun z hz ↦
      upperLeftDivInvCoordinates_upperLeftDivCoordinates
        U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hz)
  rw [Measure.map_congr hcongr, Measure.map_id]

/-- **Unconditional measure-level Bartlett characterization of the Cholesky-inverse-Wishart
distribution**: for $n > m - 1$, $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, and any measure
$\mu$ on upper-triangular coordinates (with no prior support hypothesis on $\mu$), $\mu$ is the
product of the inverse-Wishart Bartlett coordinate measures if and only if its pushforward under
$Z \mapsto U_B = Z^{-1} U_\Omega$ is `cholInvWishartMeasure n U_Ω`. -/
theorem invWishart_bartlett_measure_iff (hn : (m : ℝ) - 1 < n)
    (U_Ω : PosDiagUpperTriangular m) (μ : Measure (TauCeti.upperTriangle m → ℝ)) :
    μ = Measure.pi (invBartlettCoordinateMeasure (m := m) n) ↔
      μ.map (upperLeftDivCoordinates m U_Ω.1) = cholInvWishartMeasure n U_Ω := by
  constructor
  · rintro rfl
    exact map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure hn U_Ω
  · intro hmap
    have hcompl : μ (posDiagUpperRegion m)ᶜ = 0 := by
      have hpre : upperLeftDivCoordinates m U_Ω.1 ⁻¹' (posDiagUpperRegion m)ᶜ =
          (posDiagUpperRegion m)ᶜ := by
        rw [Set.preimage_compl, preimage_upperLeftDivCoordinates_posDiagUpperRegion]
      rw [← hpre, ← Measure.map_apply (measurable_upperLeftDivCoordinates U_Ω.1)
          (measurableSet_posDiagUpperRegion m).compl,
        hmap, cholInvWishartMeasure_compl_posDiagUpperRegion hn U_Ω]
    have hae : ∀ᵐ z ∂μ, z ∈ posDiagUpperRegion m := by
      rw [ae_iff]
      exact hcompl
    have hcongr : upperLeftDivInvCoordinates m U_Ω.1 ∘ upperLeftDivCoordinates m U_Ω.1
        =ᵐ[μ] id :=
      hae.mono fun z hz ↦
        upperLeftDivInvCoordinates_upperLeftDivCoordinates
          U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hz)
    calc
      μ = μ.map (upperLeftDivInvCoordinates m U_Ω.1 ∘ upperLeftDivCoordinates m U_Ω.1) := by
        rw [Measure.map_congr hcongr, Measure.map_id]
      _ = (μ.map (upperLeftDivCoordinates m U_Ω.1)).map
            (upperLeftDivInvCoordinates m U_Ω.1) := by
        rw [Measure.map_map (measurable_upperLeftDivInvCoordinates U_Ω.1)
          (measurable_upperLeftDivCoordinates U_Ω.1)]
      _ = Measure.pi (invBartlettCoordinateMeasure (m := m) n) := by
        rw [hmap, map_upperLeftDivInvCoordinates_cholInvWishartMeasure hn U_Ω]

/-- **Bartlett decomposition for the Cholesky-inverse-Wishart distribution**:
for $n > m - 1$, $U_\Omega \in \mathrm{PosDiagUpperTriangular}(m)$, and any random upper-triangular
coordinate vector $Z$, the entries of $Z$ are mutually independent with
$z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $z_{jj} \sim \chi_{n - m + j.1 + 1}$ (matching
$\chi_{n - m + j_{\mathrm{paper}}}$) if and only if
$U_B = Z^{-1} U_\Omega \sim \mathrm{chol}\mathcal{W}^{-1}_m(n, U_\Omega)$. -/
theorem invWishart_bartlett_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (hn : (m : ℝ) - 1 < n) (U_Ω : PosDiagUpperTriangular m)
    {Z : Ω → TauCeti.upperTriangle m → ℝ} :
    (iIndepFun (fun (ij : TauCeti.upperTriangle m) (ω : Ω) ↦ Z ω ij) P ∧
      (∀ i j : Fin m, (h : i < j) →
        HasLaw (fun ω ↦ Z ω ⟨(i, j), h.le⟩) (gaussianReal 0 1) P) ∧
      (∀ j : Fin m,
        HasLaw (fun ω ↦ Z ω ⟨(j, j), le_rfl⟩)
          (TauCeti.Probability.chiMeasure (n - (m : ℝ) + (j.1 : ℝ) + 1) 1) P)) ↔
      HasLaw (fun ω ↦ upperLeftDivCoordinates m U_Ω.1 (Z ω)) (cholInvWishartMeasure n U_Ω) P := by
  have hχ : ∀ j : Fin m,
      IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n - (m : ℝ) + (j.1 : ℝ) + 1) 1) :=
    fun j ↦ TauCeti.Probability.isProbabilityMeasure_chiMeasure
      (invBartlett_degreesOfFreedom_pos hn j).le zero_lt_one
  rw [iIndepFun_and_hasLaw_upperTriangle_iff_hasLaw_pi
    (fun j : Fin m ↦ TauCeti.Probability.chiMeasure (n - (m : ℝ) + (j.1 : ℝ) + 1) 1)]
  change HasLaw Z (Measure.pi (invBartlettCoordinateMeasure (m := m) n)) P ↔ _
  constructor
  · intro hZ_law
    have hUB : AEMeasurable (fun ω ↦ upperLeftDivCoordinates m U_Ω.1 (Z ω)) P :=
      (measurable_upperLeftDivCoordinates U_Ω.1).comp_aemeasurable hZ_law.aemeasurable
    refine ⟨hUB, ?_⟩
    change P.map (upperLeftDivCoordinates m U_Ω.1 ∘ Z) = cholInvWishartMeasure n U_Ω
    rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_upperLeftDivCoordinates U_Ω.1).aemeasurable hZ_law.aemeasurable,
      hZ_law.map_eq, map_upperLeftDivCoordinates_pi_invBartlettCoordinateMeasure hn U_Ω]
  · intro hUB_law
    have hcompl : P (Z ⁻¹' (posDiagUpperRegion m)ᶜ) = 0 := by
      have hpre : (fun ω ↦ upperLeftDivCoordinates m U_Ω.1 (Z ω)) ⁻¹'
          (posDiagUpperRegion m)ᶜ = Z ⁻¹' (posDiagUpperRegion m)ᶜ := by
        change Z ⁻¹' (upperLeftDivCoordinates m U_Ω.1 ⁻¹' (posDiagUpperRegion m)ᶜ) = _
        rw [Set.preimage_compl, preimage_upperLeftDivCoordinates_posDiagUpperRegion]
      rw [← hpre, ← Measure.map_apply_of_aemeasurable hUB_law.aemeasurable
          (measurableSet_posDiagUpperRegion m).compl,
        hUB_law.map_eq, cholInvWishartMeasure_compl_posDiagUpperRegion hn U_Ω]
    have hae : ∀ᵐ ω ∂P, Z ω ∈ posDiagUpperRegion m := by
      rw [ae_iff]
      exact hcompl
    have hZeq : (fun ω ↦ upperLeftDivInvCoordinates m U_Ω.1
        (upperLeftDivCoordinates m U_Ω.1 (Z ω))) =ᵐ[P] Z :=
      hae.mono fun ω hω ↦
        upperLeftDivInvCoordinates_upperLeftDivCoordinates
          U_Ω.2.1 U_Ω.isUnit_det (isUnit_det_upperTriangleMatrix hω)
    have hZ : AEMeasurable Z P :=
      ((measurable_upperLeftDivInvCoordinates U_Ω.1).comp_aemeasurable
        hUB_law.aemeasurable).congr hZeq
    refine ⟨hZ, (invWishart_bartlett_measure_iff hn U_Ω (P.map Z)).2 ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable
      (measurable_upperLeftDivCoordinates U_Ω.1).aemeasurable hZ]
    exact hUB_law.map_eq

end Papers.arxiv_2310_15884
