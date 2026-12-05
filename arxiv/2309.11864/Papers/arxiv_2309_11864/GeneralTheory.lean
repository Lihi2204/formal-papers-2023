module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "A Golub-Welsch version
   for simultaneous Gaussian quadrature", arXiv:2309.11864v1, https://arxiv.org/abs/2309.11864,
   DOI: https://doi.org/10.1007/s11075-024-01767-2. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.HermitePade
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Hessenberg
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.LeftEigenvector
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.NearestNeighbor
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.Recurrence
public import PaperLib.Analysis.OrthogonalPolynomials.MultipleOrthogonal.SimultaneousQuadrature

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# General Theory of Multiple Orthogonal Polynomials and Simultaneous Gaussian Quadrature

Lean 4 formalization of Sections 2, 2.1, 3, 4, and 5 of Walter Van Assche,
*A Golub-Welsch version for simultaneous Gaussian quadrature* (`arXiv:2309.11864v1`), proved
under standard Lean axioms:

1. **Classical Multiple Orthogonal Measure Families (Section 2.1)**:
   - `multipleHermiteMeasure` with weight `exp (-x^2 + c * x)` on `ℝ` and finite moments
     (`hasFiniteMoments_multipleHermiteMeasure`).
   - `multipleLaguerreFirstMeasure` with weight `x^α exp (-x)` on `(0, ∞)` and finite moments
     for `-1 < α` (`hasFiniteMoments_multipleLaguerreFirstMeasure`).
   - `multipleLaguerreSecondMeasure` with weight `x^α exp (-c * x)` on `(0, ∞)`, finite moments
     (`hasFiniteMoments_multipleLaguerreSecondMeasure`), explicit moments
     `Γ(k + α + 1) / c^(k + α + 1)` (`integral_pow_multipleLaguerreSecondMeasure`), and
     normality at `![1, 1]` (`isNormalMultiIndex_multipleLaguerreSecondPair`).
   - `jacobiPineiroMeasure` with weight `x^α (1 - x)^β` on `(0, 1)`, finite moments
     (`hasFiniteMoments_jacobiPineiroMeasure`), explicit Beta/Gamma moments
     (`integral_pow_jacobiPineiroMeasure`), and normality at `![1, 1]`
     (`isNormalMultiIndex_jacobiPineiroPair`).
2. **Multiple Orthogonality & Hermite–Padé Theory (Section 2)**:
   `multipleOrthogonal_hermitePade_theory` bundling the Type II and Type I normality
   `List.TFAE` characterizations, stepline biorthogonality, and Type II/I Hermite–Padé Cauchy
   integral remainders and Stolz-sector asymptotics.
3. **Simultaneous Gaussian Quadrature (Section 3)**:
   `borges_simultaneous_quadrature` bundling Borges' exactness at `![m, m]`, `![m + 1, m]`, and
   general `![n, m]`, Hermite–Padé partial-fraction decomposition and rational approximation
   order, and the Cauchy contour integral error formula.
4. **Stepline Recurrences & Banded Hessenberg Theory (Section 4)**:
   `stepline_two_recurrence_and_hessenberg` bundling the `r = 2` Filipuk–Haneczok–Van Assche
   stepline formulas, four-term Type II and Type I stepline recurrences, right eigenvector
   characterization, Mahler's determinant relation, and left eigenvector characterization.
5. **Non-Symmetric Golub–Welsch Theory & Concrete Instantiation (Section 5)**:
   `golubWelsch_simultaneous_quadrature` and its concrete instantiation
   `golubWelsch_multipleLaguerreSecond_witness` on
   `![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2]`.

## Main declarations

* `Papers.arxiv_2309_11864.multipleHermiteMeasure`,
  `Papers.arxiv_2309_11864.multipleHermiteMeasure_def`,
  `Papers.arxiv_2309_11864.multipleHermiteMeasure_apply`,
  `Papers.arxiv_2309_11864.hasFiniteMoments_multipleHermiteMeasure`.
* `Papers.arxiv_2309_11864.multipleLaguerreFirstMeasure`,
  `Papers.arxiv_2309_11864.multipleLaguerreFirstMeasure_def`,
  `Papers.arxiv_2309_11864.multipleLaguerreFirstMeasure_apply`,
  `Papers.arxiv_2309_11864.hasFiniteMoments_multipleLaguerreFirstMeasure`.
* `Papers.arxiv_2309_11864.multipleLaguerreSecondMeasure`,
  `Papers.arxiv_2309_11864.multipleLaguerreSecondMeasure_def`,
  `Papers.arxiv_2309_11864.multipleLaguerreSecondMeasure_apply`,
  `Papers.arxiv_2309_11864.hasFiniteMoments_multipleLaguerreSecondMeasure`,
  `Papers.arxiv_2309_11864.integral_pow_multipleLaguerreSecondMeasure`,
  `Papers.arxiv_2309_11864.isNormalMultiIndex_multipleLaguerreSecondPair`.
* `Papers.arxiv_2309_11864.jacobiPineiroMeasure`,
  `Papers.arxiv_2309_11864.jacobiPineiroMeasure_def`,
  `Papers.arxiv_2309_11864.jacobiPineiroMeasure_apply`,
  `Papers.arxiv_2309_11864.hasFiniteMoments_jacobiPineiroMeasure`,
  `Papers.arxiv_2309_11864.integral_pow_jacobiPineiroMeasure`,
  `Papers.arxiv_2309_11864.isNormalMultiIndex_jacobiPineiroPair`.
* `Papers.arxiv_2309_11864.multipleOrthogonal_hermitePade_theory`.
* `Papers.arxiv_2309_11864.borges_simultaneous_quadrature`.
* `Papers.arxiv_2309_11864.stepline_two_recurrence_and_hessenberg`.
* `Papers.arxiv_2309_11864.golubWelsch_simultaneous_quadrature`.
* `Papers.arxiv_2309_11864.isNormalMultiIndex_multipleLaguerreSecond_zero_one_two_stepline`,
  `Papers.arxiv_2309_11864.golubWelsch_multipleLaguerreSecond_witness`.

## Source correspondence

`main.tex` (`arXiv:2309.11864v1`):
* Section 2:
  `Papers.arxiv_2309_11864.multipleOrthogonal_hermitePade_theory`.
* Section 2.1:
  `Papers.arxiv_2309_11864.multipleHermiteMeasure`,
  `Papers.arxiv_2309_11864.multipleLaguerreFirstMeasure`,
  `Papers.arxiv_2309_11864.multipleLaguerreSecondMeasure`,
  `Papers.arxiv_2309_11864.jacobiPineiroMeasure`,
  `Papers.arxiv_2309_11864.isNormalMultiIndex_multipleLaguerreSecondPair`,
  `Papers.arxiv_2309_11864.isNormalMultiIndex_jacobiPineiroPair`.
* Section 3:
  `Papers.arxiv_2309_11864.borges_simultaneous_quadrature`.
* Section 4 (`\label{sec4}`, `\label{nearrecP}`–`\label{C1C2}`):
  `Papers.arxiv_2309_11864.stepline_two_recurrence_and_hessenberg`.
* Section 5 (`\label{sec5}`, `\label{CDx-xj}`–`\label{CDxjxj}`):
  `Papers.arxiv_2309_11864.golubWelsch_simultaneous_quadrature`,
  `Papers.arxiv_2309_11864.golubWelsch_multipleLaguerreSecond_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2309_11864

open Asymptotics Bornology Complex Finset MeasureTheory PaperLib.ProbabilityTheory Polynomial
  ProbabilityTheory Real Set
open scoped Matrix Topology

/-! ### Section 2.1: Classical Multiple Orthogonal Measure Families -/

/-- Multiple Hermite weight measure `exp (-x^2 + c * x) dx` on `ℝ`. -/
def multipleHermiteMeasure (c : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2 + c * x))

/-- Definitional unfolding of `multipleHermiteMeasure`. -/
lemma multipleHermiteMeasure_def (c : ℝ) :
    multipleHermiteMeasure c =
      volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-x ^ 2 + c * x)) := by
  rfl

/-- Set-evaluation formula for `multipleHermiteMeasure`. -/
@[simp, grind =]
lemma multipleHermiteMeasure_apply (c : ℝ) (s : Set ℝ) :
    multipleHermiteMeasure c s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (-x ^ 2 + c * x)) := by
  rw [multipleHermiteMeasure_def, withDensity_apply']

private lemma integrable_pow_mul_exp_neg_sq (j : ℕ) :
    Integrable (fun u : ℝ ↦ u ^ j * Real.exp (-u ^ 2)) volume := by
  have hIoi : IntegrableOn (fun u : ℝ ↦ u ^ j * Real.exp (-u ^ 2)) (Ioi 0) volume := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul_sq zero_lt_one (by linarith : (-1 : ℝ) < j)
    refine h0.congr_fun (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast, neg_one_mul]
  have hIio : IntegrableOn (fun u : ℝ ↦ u ^ j * Real.exp (-u ^ 2)) (Iio 0) volume := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_sq, neg_preimage, neg_Iio, neg_zero]
    have hneg : (fun u : ℝ ↦ (-u) ^ j * Real.exp (-u ^ 2)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ j * (u ^ j * Real.exp (-u ^ 2)) := by
      ext u; rw [neg_pow]; ring
    rw [hneg]
    exact hIoi.const_mul ((-1 : ℝ) ^ j)
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  exact ⟨hIio, hIoi⟩

/-- Every multiple Hermite measure `multipleHermiteMeasure c` has finite moments of all orders. -/
theorem hasFiniteMoments_multipleHermiteMeasure (c : ℝ) :
    HasFiniteMoments (multipleHermiteMeasure c) := by
  rw [hasFiniteMoments_iff]
  intro k
  rw [multipleHermiteMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (by fun_prop) (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
  have hsquare : (fun x : ℝ ↦ Real.exp (-x ^ 2 + c * x) • x ^ k) =
      fun x : ℝ ↦ Real.exp (c ^ 2 / 4) * (Real.exp (-(x - c / 2) ^ 2) * x ^ k) := by
    ext x
    rw [smul_eq_mul, ← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [hsquare]
  refine Integrable.const_mul ?_ _
  let g : ℝ → ℝ := fun u ↦ Real.exp (-u ^ 2) * (u + c / 2) ^ k
  have hg : Integrable g volume := by
    have hexpand : g = fun u : ℝ ↦ ∑ j ∈ Finset.range (k + 1),
        ((c / 2) ^ (k - j) * (k.choose j : ℝ)) * (u ^ j * Real.exp (-u ^ 2)) := by
      ext u
      simp only [g, add_pow, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hexpand]
    exact integrable_finsetSum _ fun j _ ↦ (integrable_pow_mul_exp_neg_sq j).const_mul _
  simpa [g] using hg.comp_sub_right (c / 2)

/-- Multiple Laguerre weight measure of the first kind `x^α exp (-x) dx` on `(0, ∞)`. -/
def multipleLaguerreFirstMeasure (α : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-x) else 0)

/-- Definitional unfolding of `multipleLaguerreFirstMeasure`. -/
lemma multipleLaguerreFirstMeasure_def (α : ℝ) :
    multipleLaguerreFirstMeasure α =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-x) else 0) := by
  rfl

/-- Set-evaluation formula for `multipleLaguerreFirstMeasure`. -/
@[simp, grind =]
lemma multipleLaguerreFirstMeasure_apply (α : ℝ) (s : Set ℝ) :
    multipleLaguerreFirstMeasure α s =
      ∫⁻ x in s, ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-x) else 0) := by
  rw [multipleLaguerreFirstMeasure_def, withDensity_apply']

/-- Multiple Laguerre weight measure of the second kind `x^α exp (-c * x) dx` on `(0, ∞)`. -/
def multipleLaguerreSecondMeasure (α c : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦ ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-c * x) else 0)

/-- Definitional unfolding of `multipleLaguerreSecondMeasure`. -/
lemma multipleLaguerreSecondMeasure_def (α c : ℝ) :
    multipleLaguerreSecondMeasure α c =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-c * x) else 0) := by
  rfl

/-- Set-evaluation formula for `multipleLaguerreSecondMeasure`. -/
@[simp, grind =]
lemma multipleLaguerreSecondMeasure_apply (α c : ℝ) (s : Set ℝ) :
    multipleLaguerreSecondMeasure α c s =
      ∫⁻ x in s, ENNReal.ofReal (if 0 < x then x ^ α * Real.exp (-c * x) else 0) := by
  rw [multipleLaguerreSecondMeasure_def, withDensity_apply']

private lemma laguerreWeight_measurable (α c : ℝ) :
    Measurable fun x : ℝ ↦ if 0 < x then x ^ α * Real.exp (-c * x) else 0 :=
  Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma laguerreWeight_nonneg (α c x : ℝ) :
    0 ≤ if 0 < x then x ^ α * Real.exp (-c * x) else 0 := by
  split_ifs with hx
  · exact mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_pos _).le
  · exact le_rfl

/-- Every multiple Laguerre measure of the second kind has finite moments when `-1 < α` and
`0 < c`. -/
theorem hasFiniteMoments_multipleLaguerreSecondMeasure {α c : ℝ} (hα : -1 < α) (hc : 0 < c) :
    HasFiniteMoments (multipleLaguerreSecondMeasure α c) := by
  rw [hasFiniteMoments_iff]
  intro k
  rw [multipleLaguerreSecondMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (laguerreWeight_measurable α c).aemeasurable (ae_of_all _ (laguerreWeight_nonneg α c))]
  have hfun : (fun x : ℝ ↦ (if 0 < x then x ^ α * Real.exp (-c * x) else 0) • x ^ k) =
      (Ioi (0 : ℝ)).indicator fun x : ℝ ↦ x ^ ((k : ℝ) + α) * Real.exp (-c * x ^ (1 : ℝ)) := by
    ext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, smul_eq_mul, ite_eq_left hx, Real.rpow_one,
        ← Real.rpow_natCast x k, Real.rpow_add hx]
      ring
    · rw [indicator_of_notMem hx, smul_eq_mul, ite_eq_right hx, zero_mul]
  rw [hfun, integrable_indicator_iff measurableSet_Ioi]
  exact integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (k : ℝ) + α) (b := c)
    (by linarith) one_pos hc

/-- Explicit `k`-th moment of `multipleLaguerreSecondMeasure α c` for `-1 < α` and `0 < c`:
`∫ x, x^k dμ = Γ(k + α + 1) / c^(k + α + 1)`. -/
theorem integral_pow_multipleLaguerreSecondMeasure {α c : ℝ} (hα : -1 < α) (hc : 0 < c)
    (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(multipleLaguerreSecondMeasure α c) =
      Real.Gamma ((k : ℝ) + α + 1) / c ^ ((k : ℝ) + α + 1) := by
  rw [multipleLaguerreSecondMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (laguerreWeight_measurable α c).aemeasurable (ae_of_all _ (laguerreWeight_nonneg α c))]
  have hfun : (fun x : ℝ ↦ (if 0 < x then x ^ α * Real.exp (-c * x) else 0) • x ^ k) =
      (Ioi (0 : ℝ)).indicator fun x : ℝ ↦
        x ^ (((k : ℝ) + α + 1) - 1) * Real.exp (-(c * x)) := by
    ext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx, smul_eq_mul, ite_eq_left hx, add_sub_cancel_right,
        ← Real.rpow_natCast x k, Real.rpow_add hx, neg_mul]
      ring
    · rw [indicator_of_notMem hx, smul_eq_mul, ite_eq_right hx, zero_mul]
  rw [hfun, integral_indicator measurableSet_Ioi,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < (k : ℝ) + α + 1) hc,
    one_div, Real.inv_rpow hc.le, div_eq_mul_inv, mul_comm]

/-- Every multiple Laguerre measure of the first kind has finite moments when `-1 < α`. -/
theorem hasFiniteMoments_multipleLaguerreFirstMeasure {α : ℝ} (hα : -1 < α) :
    HasFiniteMoments (multipleLaguerreFirstMeasure α) := by
  have heq : multipleLaguerreFirstMeasure α = multipleLaguerreSecondMeasure α 1 := by
    simp [multipleLaguerreFirstMeasure_def, multipleLaguerreSecondMeasure_def]
  rw [heq]
  exact hasFiniteMoments_multipleLaguerreSecondMeasure hα zero_lt_one

/-- Jacobi–Piñeiro weight measure `x^α (1 - x)^β dx` supported on `(0, 1)`. -/
def jacobiPineiroMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun x : ℝ ↦
    ENNReal.ofReal (if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0)

/-- Definitional unfolding of `jacobiPineiroMeasure`. -/
lemma jacobiPineiroMeasure_def (α β : ℝ) :
    jacobiPineiroMeasure α β =
      volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0) := by
  rfl

/-- Set-evaluation formula for `jacobiPineiroMeasure`. -/
@[simp, grind =]
lemma jacobiPineiroMeasure_apply (α β : ℝ) (s : Set ℝ) :
    jacobiPineiroMeasure α β s =
      ∫⁻ x in s, ENNReal.ofReal (if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0) := by
  rw [jacobiPineiroMeasure_def, withDensity_apply']

private lemma jacobiPineiroWeight_measurable (α β : ℝ) :
    Measurable fun x : ℝ ↦ if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0 :=
  Measurable.ite measurableSet_Ioo (by fun_prop) measurable_const

private lemma jacobiPineiroWeight_nonneg (α β x : ℝ) :
    0 ≤ if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0 := by
  split_ifs with hx
  · exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _)
  · exact le_rfl

private lemma jacobiPineiroWeight_mul_pow_eq_indicator (α β : ℝ) (k : ℕ) :
    (fun x : ℝ ↦ (if 0 < x ∧ x < 1 then x ^ α * (1 - x) ^ β else 0) • x ^ k) =
      (Ioo (0 : ℝ) 1).indicator fun x : ℝ ↦
        x ^ (((k : ℝ) + α + 1) - 1) * (1 - x) ^ ((β + 1) - 1) := by
  ext x
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem hx, smul_eq_mul, ite_eq_left (Set.mem_Ioo.mp hx),
      add_sub_cancel_right, add_sub_cancel_right, ← Real.rpow_natCast x k, Real.rpow_add hx.1]
    ring
  · rw [indicator_of_notMem hx, smul_eq_mul, ite_eq_right (by simpa [Set.mem_Ioo] using hx),
      zero_mul]

/-- Every Jacobi–Piñeiro measure has finite moments when `-1 < α` and `-1 < β`. -/
theorem hasFiniteMoments_jacobiPineiroMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    HasFiniteMoments (jacobiPineiroMeasure α β) := by
  rw [hasFiniteMoments_iff]
  intro k
  rw [jacobiPineiroMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff
    (jacobiPineiroWeight_measurable α β).aemeasurable
    (ae_of_all _ (jacobiPineiroWeight_nonneg α β)),
    jacobiPineiroWeight_mul_pow_eq_indicator α β k, integrable_indicator_iff measurableSet_Ioo]
  exact (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := (k : ℝ) + α + 1)
    (b := β + 1)).mpr ⟨by linarith, by linarith⟩

/-- Explicit `k`-th moment of `jacobiPineiroMeasure α β` for `-1 < α` and `-1 < β`:
`∫ x, x^k dμ = Γ(k + α + 1) * Γ(β + 1) / Γ(k + α + β + 2)`. -/
theorem integral_pow_jacobiPineiroMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    ∫ x : ℝ, x ^ k ∂(jacobiPineiroMeasure α β) =
      Real.Gamma ((k : ℝ) + α + 1) * Real.Gamma (β + 1) /
        Real.Gamma ((k : ℝ) + α + β + 2) := by
  have ha : 0 < (k : ℝ) + α + 1 := by linarith
  have hb : 0 < β + 1 := by linarith
  rw [jacobiPineiroMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (jacobiPineiroWeight_measurable α β).aemeasurable
    (ae_of_all _ (jacobiPineiroWeight_nonneg α β)),
    jacobiPineiroWeight_mul_pow_eq_indicator α β k, integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb, ProbabilityTheory.beta]
  congr 2
  ring

private lemma mopMomentMatrix_one_one_det (μ : Fin 2 → Measure ℝ) :
    (mopMomentMatrix μ ![1, 1]).det =
      (∫ x : ℝ, x ^ 0 ∂(μ 0)) * (∫ x : ℝ, x ^ 1 ∂(μ 1)) -
        (∫ x : ℝ, x ^ 1 ∂(μ 0)) * (∫ x : ℝ, x ^ 0 ∂(μ 1)) := by
  have hn : multiIndexNorm ![1, 1] = 2 := by simp
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.reindex (finCongr hn) (finCongr hn) (mopMomentMatrix μ ![1, 1])
  have hM_det : M.det = (mopMomentMatrix μ ![1, 1]).det := Matrix.det_reindex_self _ _
  have hentry (j k : Fin 2) : M j k = ∫ x : ℝ, x ^ (k : ℕ) ∂(μ j) := by
    have hs : multiIndexEquiv ![1, 1] ⟨j, ⟨0, by fin_cases j <;> simp⟩⟩ = (finCongr hn).symm j := by
      fin_cases j <;> ext <;> simp [multiIndexEquiv_def, finSigmaFinEquiv_apply]
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [← hs, mopMomentMatrix_def]
    simp
  rw [← hM_det, Matrix.det_fin_two, hentry 0 0, hentry 1 1, hentry 0 1, hentry 1 0]
  simp only [Fin.val_zero, Fin.val_one]

/-- Concrete normality witness for a pair of multiple Laguerre measures of the second kind
at multi-index `![1, 1]` whenever `-1 < α`, `0 < c₁`, `0 < c₂`, and `c₁ ≠ c₂`. -/
theorem isNormalMultiIndex_multipleLaguerreSecondPair {α c₁ c₂ : ℝ} (hα : -1 < α)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc : c₁ ≠ c₂) :
    IsNormalMultiIndex
      ![multipleLaguerreSecondMeasure α c₁, multipleLaguerreSecondMeasure α c₂] ![1, 1] := by
  let μ : Fin 2 → Measure ℝ :=
    ![multipleLaguerreSecondMeasure α c₁, multipleLaguerreSecondMeasure α c₂]
  have hμ : ∀ j : Fin 2, HasFiniteMoments (μ j) := fun j ↦ by
    fin_cases j
    · exact hasFiniteMoments_multipleLaguerreSecondMeasure hα hc₁
    · exact hasFiniteMoments_multipleLaguerreSecondMeasure hα hc₂
  refine isNormalMultiIndex_iff.mpr ⟨hμ, ?_⟩
  rw [mopMomentMatrix_one_one_det μ]
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_pow_multipleLaguerreSecondMeasure hα hc₁,
    integral_pow_multipleLaguerreSecondMeasure hα hc₂,
    Nat.cast_zero, zero_add, Nat.cast_one]
  have hα1 : 0 < α + 1 := by linarith
  have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos hα1).ne'
  have hc₁p : c₁ ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hc₁ _).ne'
  have hc₂p : c₂ ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hc₂ _).ne'
  have hG2 : Real.Gamma (1 + α + 1) = (α + 1) * Real.Gamma (α + 1) := by
    rw [show 1 + α + 1 = (α + 1) + 1 by ring, Real.Gamma_add_one hα1.ne']
  have hr1 : c₁ ^ (1 + α + 1) = c₁ ^ (α + 1) * c₁ := by
    rw [show 1 + α + 1 = (α + 1) + 1 by ring, Real.rpow_add_one hc₁.ne']
  have hr2 : c₂ ^ (1 + α + 1) = c₂ ^ (α + 1) * c₂ := by
    rw [show 1 + α + 1 = (α + 1) + 1 by ring, Real.rpow_add_one hc₂.ne']
  rw [hG2, hr1, hr2]
  have hfac :
      Real.Gamma (α + 1) / c₁ ^ (α + 1) * ((α + 1) * Real.Gamma (α + 1) / (c₂ ^ (α + 1) * c₂)) -
        (α + 1) * Real.Gamma (α + 1) / (c₁ ^ (α + 1) * c₁) *
          (Real.Gamma (α + 1) / c₂ ^ (α + 1)) =
        (α + 1) * Real.Gamma (α + 1) ^ 2 * (c₁ - c₂) /
          (c₁ ^ (α + 1) * c₂ ^ (α + 1) * c₁ * c₂) := by
    field_simp
  rw [hfac]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero hα1.ne' (pow_ne_zero 2 hG)) (sub_ne_zero.mpr hc))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hc₁p hc₂p) hc₁.ne') hc₂.ne')

/-- Concrete normality witness for a Jacobi–Piñeiro pair at multi-index `![1, 1]` whenever
`-1 < α₁`, `-1 < α₂`, `α₁ ≠ α₂`, and `-1 < β`. -/
theorem isNormalMultiIndex_jacobiPineiroPair {α₁ α₂ β : ℝ} (hα₁ : -1 < α₁) (hα₂ : -1 < α₂)
    (hα : α₁ ≠ α₂) (hβ : -1 < β) :
    IsNormalMultiIndex ![jacobiPineiroMeasure α₁ β, jacobiPineiroMeasure α₂ β] ![1, 1] := by
  let μ : Fin 2 → Measure ℝ := ![jacobiPineiroMeasure α₁ β, jacobiPineiroMeasure α₂ β]
  have hμ : ∀ j : Fin 2, HasFiniteMoments (μ j) := fun j ↦ by
    fin_cases j
    · exact hasFiniteMoments_jacobiPineiroMeasure hα₁ hβ
    · exact hasFiniteMoments_jacobiPineiroMeasure hα₂ hβ
  refine isNormalMultiIndex_iff.mpr ⟨hμ, ?_⟩
  rw [mopMomentMatrix_one_one_det μ]
  simp only [μ, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_pow_jacobiPineiroMeasure hα₁ hβ, integral_pow_jacobiPineiroMeasure hα₂ hβ,
    Nat.cast_zero, zero_add, Nat.cast_one]
  have h1 : 0 < α₁ + 1 := by linarith
  have h2 : 0 < α₂ + 1 := by linarith
  have hb : 0 < β + 1 := by linarith
  have h1b : 0 < α₁ + β + 2 := by linarith
  have h2b : 0 < α₂ + β + 2 := by linarith
  have hG1 : Real.Gamma (1 + α₁ + 1) = (α₁ + 1) * Real.Gamma (α₁ + 1) := by
    rw [show 1 + α₁ + 1 = (α₁ + 1) + 1 by ring, Real.Gamma_add_one h1.ne']
  have hG2 : Real.Gamma (1 + α₂ + 1) = (α₂ + 1) * Real.Gamma (α₂ + 1) := by
    rw [show 1 + α₂ + 1 = (α₂ + 1) + 1 by ring, Real.Gamma_add_one h2.ne']
  have hG1b : Real.Gamma (1 + α₁ + β + 2) = (α₁ + β + 2) * Real.Gamma (α₁ + β + 2) := by
    rw [show 1 + α₁ + β + 2 = (α₁ + β + 2) + 1 by ring, Real.Gamma_add_one h1b.ne']
  have hG2b : Real.Gamma (1 + α₂ + β + 2) = (α₂ + β + 2) * Real.Gamma (α₂ + β + 2) := by
    rw [show 1 + α₂ + β + 2 = (α₂ + β + 2) + 1 by ring, Real.Gamma_add_one h2b.ne']
  rw [hG1, hG2, hG1b, hG2b]
  have hg1 : Real.Gamma (α₁ + 1) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hg2 : Real.Gamma (α₂ + 1) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  have hgb : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos hb).ne'
  have hg1b : Real.Gamma (α₁ + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos h1b).ne'
  have hg2b : Real.Gamma (α₂ + β + 2) ≠ 0 := (Real.Gamma_pos_of_pos h2b).ne'
  have hfac :
      Real.Gamma (α₁ + 1) * Real.Gamma (β + 1) / Real.Gamma (α₁ + β + 2) *
          ((α₂ + 1) * Real.Gamma (α₂ + 1) * Real.Gamma (β + 1) /
            ((α₂ + β + 2) * Real.Gamma (α₂ + β + 2))) -
        (α₁ + 1) * Real.Gamma (α₁ + 1) * Real.Gamma (β + 1) /
            ((α₁ + β + 2) * Real.Gamma (α₁ + β + 2)) *
          (Real.Gamma (α₂ + 1) * Real.Gamma (β + 1) / Real.Gamma (α₂ + β + 2)) =
        Real.Gamma (α₁ + 1) * Real.Gamma (α₂ + 1) * Real.Gamma (β + 1) ^ 2 *
            ((α₂ - α₁) * (β + 1)) /
          (Real.Gamma (α₁ + β + 2) * Real.Gamma (α₂ + β + 2) *
            (α₁ + β + 2) * (α₂ + β + 2)) := by
    field_simp
    ring
  rw [hfac]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hg1 hg2) (pow_ne_zero 2 hgb))
      (mul_ne_zero (sub_ne_zero.mpr hα.symm) hb.ne'))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero hg1b hg2b) h1b.ne') h2b.ne')

/-! ### Section 2: Normality, Stepline Biorthogonality, and Hermite–Padé Approximation -/

/-- Bundled Type I/II normality characterizations, stepline biorthogonality, and Hermite–Padé
integral remainder and Stolz-sector asymptotic formulas for finite-moment measure tuples. -/
theorem multipleOrthogonal_hermitePade_theory {r : ℕ} {μ : Fin r → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) :
    (∀ n : Fin r → ℕ,
      [ (mopMomentMatrix μ n).det ≠ 0,
        ∃! P : ℝ[X], P.Monic ∧ P.natDegree = multiIndexNorm n ∧ IsTypeIIMOP μ n P,
        ∀ P : ℝ[X], IsTypeIIMOP μ n P → P ∈ Polynomial.degreeLT ℝ (multiIndexNorm n) → P = 0
      ].TFAE) ∧
    (∀ n : Fin r → ℕ, 1 ≤ multiIndexNorm n →
      [ (mopMomentMatrix μ n).det ≠ 0,
        ∃! A : Fin r → ℝ[X], IsNormalizedTypeIMOP μ n A,
        ∀ A : Fin r → ℝ[X], IsTypeIMOP μ n A →
          typeIPairing μ A (fun x ↦ x ^ (multiIndexNorm n - 1)) = 0 → A = 0
      ].TFAE) ∧
    (1 ≤ r → ∀ {k ℓ : ℕ}, 1 ≤ ℓ → IsNormalMultiIndex μ (steplineIndex r k) →
      IsNormalMultiIndex μ (steplineIndex r ℓ) →
      typeIPairing μ (typeIMOP μ (steplineIndex r ℓ))
          (typeIIMOP μ (steplineIndex r k)).eval =
        if ℓ = k + 1 then 1 else 0) ∧
    (∀ {n : Fin r → ℕ} {P : ℝ[X]}, IsTypeIIMOP μ n P → ∀ (j : Fin r),
      (∀ {z : ℂ}, z.im ≠ 0 →
        P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z =
          ∫ x : ℝ, ((P.eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂(μ j)) ∧
      (∀ {δ : ℝ}, 0 < δ →
        (fun z : ℂ ↦ P.aeval z * cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z)
          =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
          (fun z : ℂ ↦ ‖z‖⁻¹ ^ (n j + 1)))) ∧
    (∀ {n : Fin r → ℕ} {A : Fin r → ℝ[X]}, 1 ≤ multiIndexNorm n → IsTypeIMOP μ n A →
      (∀ {z : ℂ}, z.im ≠ 0 →
        (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
            (typeINumeratorPoly μ A).aeval z =
          ∑ j : Fin r, ∫ x : ℝ, (((A j).eval x : ℝ) : ℂ) * (z - (x : ℂ))⁻¹ ∂(μ j)) ∧
      (∀ {δ : ℝ}, 0 < δ →
        (fun z : ℂ ↦ (∑ j : Fin r, (A j).aeval z * cauchyTransform (μ j) z) -
            (typeINumeratorPoly μ A).aeval z)
          =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
          (fun z : ℂ ↦ ‖z‖⁻¹ ^ multiIndexNorm n))) :=
  ⟨fun n ↦ isNormalMultiIndex_tfae hμ n,
   fun _ hn ↦ isNormalMultiIndex_tfae_of_one_le hμ hn,
   fun hr _ _ hℓ hk hℓn ↦ typeIPairing_stepline hr hℓ hk hℓn,
   fun hP j ↦ ⟨fun hz ↦ typeII_cauchy_error_eq_integral hμ _ j hz,
     fun hδ ↦ typeII_cauchy_error_isBigO_sector hμ hP j hδ⟩,
   fun hn hA ↦ ⟨fun hz ↦ typeI_cauchy_error_eq_integral hμ _ hz,
     fun hδ ↦ typeI_cauchy_error_isBigO_sector hμ hn hA hδ⟩⟩

/-! ### Section 3: Simultaneous Gaussian Quadrature (Borges) -/

/-- Bundled simultaneous Gaussian quadrature results for two finite-moment measures: Borges
exactness at `![m, m]`, `![m + 1, m]`, and general `![n, m]`, Hermite–Padé partial-fraction
decomposition and sectorial rational order, and the Cauchy contour integral error formula. -/
theorem borges_simultaneous_quadrature {μ : Fin 2 → Measure ℝ}
    (hμ : ∀ j, HasFiniteMoments (μ j)) :
    (∀ {m : ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm ![m, m]) → ℝ},
      P.Monic → P.natDegree = multiIndexNorm ![m, m] → Function.Injective x →
      (∀ k, P.eval (x k) = 0) → IsTypeIIMOP μ ![m, m] P → ∀ (j : Fin 2) {f : ℝ[X]},
      f.degree < (3 * m : ℕ) →
      ∫ t : ℝ, f.eval t ∂(μ j) =
        ∑ k : Fin (multiIndexNorm ![m, m]), simultaneousQuadWeight (μ j) P (x k) * f.eval (x k)) ∧
    (∀ {m : ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm ![m + 1, m]) → ℝ},
      P.Monic → P.natDegree = multiIndexNorm ![m + 1, m] → Function.Injective x →
      (∀ k, P.eval (x k) = 0) → IsTypeIIMOP μ ![m + 1, m] P →
      (∀ {f : ℝ[X]}, f.degree < (3 * m + 2 : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 0) =
          ∑ k : Fin (multiIndexNorm ![m + 1, m]),
            simultaneousQuadWeight (μ 0) P (x k) * f.eval (x k)) ∧
      (∀ {f : ℝ[X]}, f.degree < (3 * m + 1 : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 1) =
          ∑ k : Fin (multiIndexNorm ![m + 1, m]),
            simultaneousQuadWeight (μ 1) P (x k) * f.eval (x k))) ∧
    (∀ {n m : ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm ![n, m]) → ℝ},
      P.Monic → P.natDegree = multiIndexNorm ![n, m] → Function.Injective x →
      (∀ k, P.eval (x k) = 0) → IsTypeIIMOP μ ![n, m] P →
      (∀ {f : ℝ[X]}, f.degree < (2 * n + m : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 0) =
          ∑ k : Fin (multiIndexNorm ![n, m]),
            simultaneousQuadWeight (μ 0) P (x k) * f.eval (x k)) ∧
      (∀ {f : ℝ[X]}, f.degree < (n + 2 * m : ℕ) →
        ∫ t : ℝ, f.eval t ∂(μ 1) =
          ∑ k : Fin (multiIndexNorm ![n, m]),
            simultaneousQuadWeight (μ 1) P (x k) * f.eval (x k))) ∧
    (∀ {n : Fin 2 → ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm n) → ℝ},
      P.Monic → P.natDegree = multiIndexNorm n → Function.Injective x →
      (∀ k, P.eval (x k) = 0) → ∀ (j : Fin 2),
      (∀ {z : ℂ}, (∀ k, z ≠ (x k : ℂ)) →
        (typeIINumeratorPoly μ P j).aeval z / P.aeval z =
          ∑ k : Fin (multiIndexNorm n),
            (simultaneousQuadWeight (μ j) P (x k) : ℂ) / (z - (x k : ℂ))) ∧
      (IsTypeIIMOP μ n P → ∀ {δ : ℝ}, 0 < δ →
        (fun z : ℂ ↦ cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z)
          =O[cobounded ℂ ⊓ Filter.principal {z : ℂ | δ * ‖z‖ ≤ |z.im|}]
          (fun z : ℂ ↦ ‖z‖⁻¹ ^ (multiIndexNorm n + n j + 1)))) ∧
    (∀ (j : Fin 2) {R r₀ : ℝ}, 0 ≤ R → (∀ᵐ t : ℝ ∂(μ j), |t| ≤ R) → R < r₀ →
      ∀ {n : Fin 2 → ℕ} {P : ℝ[X]} {x : Fin (multiIndexNorm n) → ℝ},
      P.Monic → P.natDegree = multiIndexNorm n → Function.Injective x →
      (∀ k, P.eval (x k) = 0) → (∀ k, (x k : ℂ) ∈ Metric.ball (0 : ℂ) r₀) →
      ∀ {g : ℂ → ℂ}, DiffContOnCl ℂ g (Metric.ball (0 : ℂ) r₀) →
      (∫ t : ℝ, g (t : ℂ) ∂(μ j)) -
          ∑ k : Fin (multiIndexNorm n),
            (simultaneousQuadWeight (μ j) P (x k) : ℂ) * g (x k) =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ •
          ∮ z in C(0, r₀),
            g z * (cauchyTransform (μ j) z - (typeIINumeratorPoly μ P j).aeval z / P.aeval z)) := by
  refine ⟨fun hPm hPd hx hroot hP j _ hf ↦
      simultaneousQuad_exact_borges_even hμ hPm hPd hx hroot hP j hf,
    fun hPm hPd hx hroot hP ↦
      ⟨fun hf ↦ simultaneousQuad_exact_borges_odd_fst hμ hPm hPd hx hroot hP hf,
       fun hf ↦ simultaneousQuad_exact_borges_odd_snd hμ hPm hPd hx hroot hP hf⟩,
    fun hPm hPd hx hroot hP ↦ simultaneousQuad_exact_two hμ hPm hPd hx hroot hP,
    fun {_ P x} hPm hPd hx hroot j ↦ ?_,
    fun j R r₀ hR hsupp hr {_ P x} hPm hPd hx hroot hx_ball _ hg ↦ ?_⟩
  · have hnodal : P = C (1 : ℝ) * Lagrange.nodal Finset.univ x := by
      rw [map_one, one_mul]
      exact (eq_nodal_of_monic_injective_roots hPm hPd hx hroot).1
    exact ⟨fun hz ↦ typeIINumeratorPoly_aeval_div_eq_sum j (hμ j) one_ne_zero hx hnodal hz,
      fun hP {_} hδ ↦ typeII_rational_error_isBigO_sector hμ hPm hPd hP j hδ⟩
  · let _ := isFiniteMeasure_of_hasFiniteMoments (hμ j)
    have hnodal : P = C (1 : ℝ) * Lagrange.nodal Finset.univ x := by
      rw [map_one, one_mul]
      exact (eq_nodal_of_monic_injective_roots hPm hPd hx hroot).1
    exact simultaneousQuad_error_eq_circleIntegral j hR hsupp hr one_ne_zero hx hnodal hx_ball hg

/-! ### Section 4: Stepline Recurrences, Banded Hessenberg Matrix, and Mahler's Relation -/

/-- Bundled `r = 2` stepline recurrence and banded Hessenberg spectral theory:
Filipuk–Haneczok–Van Assche explicit stepline coefficients, four-term Type II and Type I
stepline recurrences, right eigenvector characterization, Mahler's determinant relation, and
left eigenvector characterization. -/
theorem stepline_two_recurrence_and_hessenberg {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    (∀ k : ℕ, (∀ m ≤ 2 * k + 1, IsNormalMultiIndex μ (steplineIndex 2 m)) →
      (1 ≤ k → IsNormalMultiIndex μ ![k - 1, k]) →
      steplineRecCoeff μ (2 * k) 0 = nnCoeffB μ ![k, k] 0 ∧
      (1 ≤ k → steplineRecCoeff μ (2 * k) 1 = nnCoeffA μ ![k, k] 0 + nnCoeffA μ ![k, k] 1 ∧
        steplineRecCoeff μ (2 * k) 2 =
          nnCoeffA μ ![k, k] 0 * (nnCoeffB μ ![k - 1, k - 1] 0 - nnCoeffB μ ![k - 1, k - 1] 1))) ∧
    (∀ k : ℕ, (∀ m ≤ 2 * k + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) →
      (1 ≤ k → IsNormalMultiIndex μ ![k + 1, k - 1]) →
      steplineRecCoeff μ (2 * k + 1) 0 = nnCoeffB μ ![k + 1, k] 1 ∧
      steplineRecCoeff μ (2 * k + 1) 1 = nnCoeffA μ ![k + 1, k] 0 + nnCoeffA μ ![k + 1, k] 1 ∧
      (1 ≤ k → steplineRecCoeff μ (2 * k + 1) 2 =
        nnCoeffA μ ![k + 1, k] 1 *
          (nnCoeffB μ ![k, k - 1] 1 - nnCoeffB μ ![k, k - 1] 0))) ∧
    (X * typeIIMOP μ (steplineIndex 2 N) =
      typeIIMOP μ (steplineIndex 2 (N + 1)) +
        C (steplineRecCoeff μ N 0) * typeIIMOP μ (steplineIndex 2 N) +
        C (steplineRecCoeff μ N 1) * typeIIMOP μ (steplineIndex 2 (N - 1)) +
        C (steplineRecCoeff μ N 2) * typeIIMOP μ (steplineIndex 2 (N - 2))) ∧
    ((fun i : Fin 2 ↦ X * typeIMOP μ (steplineIndex 2 N) i) =
      fun i : Fin 2 ↦
        typeIMOP μ (steplineIndex 2 (N - 1)) i +
          C (steplineRecCoeff μ (N - 1) 0) * typeIMOP μ (steplineIndex 2 N) i +
          C (steplineRecCoeff μ N 1) * typeIMOP μ (steplineIndex 2 (N + 1)) i +
          C (steplineRecCoeff μ (N + 1) 2) * typeIMOP μ (steplineIndex 2 (N + 2)) i) ∧
    ((bandedHessenberg 2 (steplineRecCoeff μ) N).charpoly = typeIIMOP μ (steplineIndex 2 N) ∧
      (∀ x : ℝ, bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ
            (fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x) +
          Pi.single ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
            ((typeIIMOP μ (steplineIndex 2 N)).eval x) =
        x • fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x) ∧
      (∀ x : ℝ, (typeIIMOP μ (steplineIndex 2 N)).eval x = 0 →
        (fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x) ≠ 0 ∧
        bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ
            (fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x) =
          x • fun k : Fin N ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x)) ∧
    (∃ c₃ : ℝ, c₃ ≠ 0 ∧
      typeIMOP μ (steplineIndex 2 (N + 1)) 0 * typeIMOP μ (steplineIndex 2 (N + 2)) 1 -
        typeIMOP μ (steplineIndex 2 (N + 2)) 0 * typeIMOP μ (steplineIndex 2 (N + 1)) 1 =
      C c₃ * typeIIMOP μ (steplineIndex 2 N)) ∧
    ((∀ {x : ℝ}, (typeIIMOP μ (steplineIndex 2 N)).eval x = 0 →
        ∃ C₁ C₂ : ℝ, (C₁ ≠ 0 ∨ C₂ ≠ 0) ∧
          C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
            C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x = 0 ∧
          C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x +
            C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x = 0 ∧
          (fun k : Fin N ↦
            C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
              C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ≠ 0 ∧
          (fun k : Fin N ↦
            C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
              C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ᵥ*
            bandedHessenberg 2 (steplineRecCoeff μ) N =
          x • fun k : Fin N ↦
            C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
              C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x) ∧
      (∀ (x : ℝ) (u : Fin N → ℝ),
        u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u ↔
          ∃ C₁ C₂ : ℝ,
            C₁ * (typeIMOP μ (steplineIndex 2 (N + 1)) 0).eval x +
              C₂ * (typeIMOP μ (steplineIndex 2 (N + 1)) 1).eval x = 0 ∧
            C₁ * (typeIMOP μ (steplineIndex 2 (N + 2)) 0).eval x +
              C₂ * (typeIMOP μ (steplineIndex 2 (N + 2)) 1).eval x = 0 ∧
            u = fun k : Fin N ↦
              C₁ * (typeIMOP μ (steplineIndex 2 (k + 1)) 0).eval x +
                C₂ * (typeIMOP μ (steplineIndex 2 (k + 1)) 1).eval x)) := by
  have hnN : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  refine ⟨fun k hnk hsub ↦ ⟨steplineRecCoeff_zero_even k hnk hsub, fun hk ↦
      ⟨steplineRecCoeff_one_even hk hnk (hsub hk), steplineRecCoeff_two_even hk hnk (hsub hk)⟩⟩,
    fun k hnk hsub ↦ ⟨steplineRecCoeff_zero_odd k hnk hsub,
      steplineRecCoeff_one_odd k hnk hsub, fun hk ↦ steplineRecCoeff_two_odd hk hnk (hsub hk)⟩,
    ?_, ?_, ?_, mahler_relation_stepline_two N hn, ?_⟩
  · have h := stepline_recurrence_typeII (r := 2) (by omega) N (fun m hm ↦ hn m (by omega))
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, ← add_assoc] at h
    exact h
  · have h := stepline_recurrence_typeI (r := 2) (by omega) hN hn
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.add_zero, show N + 1 - 1 = N by omega, show N + 2 - 1 = N + 1 by omega,
      ← add_assoc] at h
    exact h
  · refine ⟨bandedHessenberg_charpoly (by omega) N hnN,
      fun x ↦ bandedHessenberg_mulVec_typeIIMOP (by omega) hN hnN x, fun x hx ↦ ⟨?_, ?_⟩⟩
    · intro hv0
      have hv0' := congrFun hv0 ⟨0, hN⟩
      simp [steplineIndex_zero, typeIIMOP_zero] at hv0'
    · exact ((bandedHessenberg_mulVec_eq_smul_iff (by omega) hN hnN x _).mpr
        ⟨1, (one_smul ℝ _).symm, by simp [hx]⟩)
  · refine ⟨fun hx ↦ ?_, fun x u ↦ vecMul_bandedHessenberg_two_eq_smul_iff hN hn x u⟩
    obtain ⟨C₁, C₂, hC, h1, h2⟩ := exists_left_eigenvector_coeffs N hn hx
    exact ⟨C₁, C₂, hC, h1, h2,
      left_eigenvector_ne_zero_of_coeffs hN (fun m hm ↦ hn m (by omega)) hC h1,
      left_eigenvector_of_coeffs hN hn h1 h2⟩

/-! ### Section 5: Non-Symmetric Golub–Welsch Theorem and Non-Vacuity Witness -/

/-- **Golub–Welsch theorem for simultaneous Gaussian quadrature (`r = 2`)**:
(a) `x` is a real right or left eigenvalue of `H_N` if and only if `P_N(x) = 0`;
(b) the base `2 × 2` Type I and Type II matrices satisfy `A * D = 1` and `A⁻¹ = D`;
(c) at every simple root `x` of `P_N`, any nonzero left eigenvector `u` and normalized right
eigenvector `v` (`v 0 = 1`) satisfy `dotProduct u v ≠ 0` and determine the simultaneous
Gaussian quadrature weights for both `μ 0` and `μ 1` (`2 ≤ N` and `N = 1`). -/
theorem golubWelsch_simultaneous_quadrature {μ : Fin 2 → Measure ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hn : ∀ m ≤ N + 2, IsNormalMultiIndex μ (steplineIndex 2 m)) :
    (∀ x : ℝ,
      ((∃ v : Fin N → ℝ, v ≠ 0 ∧ bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v) ↔
        (typeIIMOP μ (steplineIndex 2 N)).eval x = 0) ∧
      ((∃ u : Fin N → ℝ, u ≠ 0 ∧ u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u) ↔
        (typeIIMOP μ (steplineIndex 2 N)).eval x = 0)) ∧
    (steplineTypeIMatrix μ * steplineTypeIIMomentMatrix μ = 1 ∧
      (steplineTypeIMatrix μ)⁻¹ = steplineTypeIIMomentMatrix μ) ∧
    (∀ {x : ℝ} {u v : Fin N → ℝ},
      (typeIIMOP μ (steplineIndex 2 N)).eval x = 0 →
      (typeIIMOP μ (steplineIndex 2 N)).derivative.eval x ≠ 0 →
      u ≠ 0 →
      u ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) N = x • u →
      v ⟨0, hN⟩ = 1 →
      bandedHessenberg 2 (steplineRecCoeff μ) N *ᵥ v = x • v →
      dotProduct u v ≠ 0 ∧
        simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 N)) x =
          (steplineTypeIIMomentMatrix μ 0 0 * u ⟨0, hN⟩) / dotProduct u v ∧
        (∀ hN2 : 2 ≤ N,
          simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 N)) x =
            (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, hN⟩ +
              steplineTypeIIMomentMatrix μ 1 1 * u ⟨1, hN2⟩) / dotProduct u v) ∧
        (N = 1 →
          simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 N)) x =
            (steplineTypeIIMomentMatrix μ 1 0 * u ⟨0, hN⟩) / dotProduct u v)) := by
  have hnN : ∀ m ≤ N, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  have hn2 : ∀ m ≤ 2, IsNormalMultiIndex μ (steplineIndex 2 m) := fun m hm ↦ hn m (by omega)
  refine ⟨fun x ↦ ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨steplineTypeIMatrix_mul_steplineTypeIIMomentMatrix hn2, inv_steplineTypeIMatrix hn2⟩,
    fun {x u v} hx hx' hu_ne hu hv0 hv ↦ ?_⟩
  · rintro ⟨v, hv_ne, hv⟩
    obtain ⟨α, rfl, hαP⟩ := (bandedHessenberg_mulVec_eq_smul_iff (by omega) hN hnN x v).mp hv
    have hα0 : α ≠ 0 := fun h ↦ hv_ne (by simp [h])
    exact (mul_eq_zero.mp hαP).resolve_left hα0
  · intro hx
    refine ⟨fun k ↦ (typeIIMOP μ (steplineIndex 2 k)).eval x, ?_, ?_⟩
    · intro h0
      have h0' := congrFun h0 ⟨0, hN⟩
      simp [steplineIndex_zero, typeIIMOP_zero] at h0'
    · exact (bandedHessenberg_mulVec_eq_smul_iff (by omega) hN hnN x _).mpr
        ⟨1, (one_smul ℝ _).symm, by simp [hx]⟩
  · rintro ⟨u, hu_ne, hu⟩
    exact typeIIMOP_eval_eq_zero_of_vecMul_eq_smul (by omega) hN hnN hu_ne hu
  · intro hx
    obtain ⟨C₁, C₂, hC, h1, h2⟩ := exists_left_eigenvector_coeffs N hn hx
    exact ⟨_, left_eigenvector_ne_zero_of_coeffs hN hn2 hC h1,
      left_eigenvector_of_coeffs hN hn h1 h2⟩
  · have hv_ne : v ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [h0] using hv0.symm)
    refine ⟨dotProduct_left_right_eigenvector_ne_zero (by omega) hN hnN hx hx' hu_ne hu hv_ne hv,
      simultaneousQuadWeight_eq_golubWelsch_fst hN hn hx hx' hu_ne hu hv0 hv,
      fun hN2 ↦ simultaneousQuadWeight_eq_golubWelsch_snd hN2 hn hx hx' hu_ne hu hv0 hv,
      fun hN1 ↦ ?_⟩
    subst hN1
    exact simultaneousQuadWeight_eq_golubWelsch_snd_one hn hx hx' hu_ne hu hv0 hv

/-! #### Non-vacuity instantiation on Laguerre II pair `(0, 1)` and `(0, 2)` -/

private lemma multipleLaguerreSecondMeasure_zero_eq_smul_gammaMeasure {c : ℝ} (hc : 0 < c) :
    multipleLaguerreSecondMeasure 0 c = ENNReal.ofReal c⁻¹ • gammaMeasure 1 c := by
  rw [multipleLaguerreSecondMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
  by_cases hpos : 0 < x
  · rw [ite_eq_left hpos, TauCeti.Probability.gammaPDFReal_of_nonneg hpos.le, Real.rpow_zero,
      one_mul, Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, neg_mul]
  · have hlt : x < 0 := lt_of_le_of_ne (not_lt.mp hpos) hx
    rw [ite_eq_right hpos, gammaPDFReal, ite_eq_right (not_le.mpr hlt), mul_zero]

private lemma hasFiniteMoments_smul_measure {r : ℕ} {μ ν : Fin r → Measure ℝ}
    {s : Fin r → ℝ} (hs : ∀ j, 0 < s j) (hν : ∀ j, ν j = ENNReal.ofReal (s j) • μ j)
    (hμ : ∀ j, HasFiniteMoments (μ j)) (j : Fin r) : HasFiniteMoments (ν j) := by
  rw [hasFiniteMoments_iff]
  intro k
  rw [hν j, integrable_smul_measure (ENNReal.ofReal_pos.mpr (hs j)).ne' ENNReal.ofReal_ne_top]
  exact (hasFiniteMoments_iff.mp (hμ j)) k

private lemma isNormalMultiIndex_smul_measure {r : ℕ} {μ ν : Fin r → Measure ℝ}
    {s : Fin r → ℝ} (hs : ∀ j, 0 < s j) (hν : ∀ j, ν j = ENNReal.ofReal (s j) • μ j)
    {n : Fin r → ℕ} (hn : IsNormalMultiIndex μ n) : IsNormalMultiIndex ν n := by
  have hn' := isNormalMultiIndex_iff.mp hn
  refine isNormalMultiIndex_iff.mpr ⟨hasFiniteMoments_smul_measure hs hν hn'.1, ?_⟩
  let d : Fin (multiIndexNorm n) → ℝ := fun i ↦ s ((multiIndexEquiv n).symm i).1
  have hmat : mopMomentMatrix ν n = Matrix.diagonal d * mopMomentMatrix μ n := by
    ext i k
    obtain ⟨⟨j, m⟩, rfl⟩ := (multiIndexEquiv n).surjective i
    rw [mopMomentMatrix_def, Matrix.diagonal_mul, mopMomentMatrix_def, hν j, integral_smul_measure,
      ENNReal.toReal_ofReal (hs j).le, smul_eq_mul]
    simp only [d, Equiv.symm_apply_apply]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hs _).ne') hn'.2

private lemma typeIIMOP_eq_of_smul_measure {r : ℕ} {μ ν : Fin r → Measure ℝ}
    {s : Fin r → ℝ} (hs : ∀ j, 0 < s j) (hν : ∀ j, ν j = ENNReal.ofReal (s j) • μ j)
    {n : Fin r → ℕ} (hn : IsNormalMultiIndex μ n) :
    typeIIMOP ν n = typeIIMOP μ n := by
  have hν_norm := isNormalMultiIndex_smul_measure hs hν hn
  refine (eq_typeIIMOP_of_isTypeIIMOP hν_norm (monic_typeIIMOP μ n) ?_).symm
  rw [isTypeIIMOP_iff_of_hasFiniteMoments (isNormalMultiIndex_iff.mp hν_norm).1]
  refine ⟨(isTypeIIMOP_typeIIMOP hn).mem_degreeLE, fun j k hk ↦ ?_⟩
  rw [hν j, integral_smul_measure, ENNReal.toReal_ofReal (hs j).le, smul_eq_mul,
    (isTypeIIMOP_typeIIMOP hn).integral_mul_pow hk, mul_zero]

private lemma typeIMOP_eq_of_smul_measure {r : ℕ} {μ ν : Fin r → Measure ℝ}
    {s : Fin r → ℝ} (hs : ∀ j, 0 < s j) (hν : ∀ j, ν j = ENNReal.ofReal (s j) • μ j)
    {n : Fin r → ℕ} (hpos : 1 ≤ multiIndexNorm n) (hn : IsNormalMultiIndex μ n) :
    typeIMOP ν n = fun j ↦ C (s j)⁻¹ * typeIMOP μ n j := by
  have hν_norm := isNormalMultiIndex_smul_measure hs hν hn
  have hν_mom := (isNormalMultiIndex_iff.mp hν_norm).1
  let A : Fin r → ℝ[X] := fun j ↦ C (s j)⁻¹ * typeIMOP μ n j
  have hA_norm : IsNormalizedTypeIMOP ν n A := by
    rw [isNormalizedTypeIMOP_iff_of_hasFiniteMoments hν_mom hpos,
      isTypeIMOP_iff_of_hasFiniteMoments hν_mom]
    have hμA := isNormalizedTypeIMOP_typeIMOP hn hpos
    refine ⟨⟨fun j ↦ ?_, fun k hk ↦ ?_⟩, ?_⟩
    · dsimp only [A]
      rw [← smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (typeIMOP_mem_degreeLT μ n j)
    · have hterm (j : Fin r) :
          ∫ x : ℝ, (A j).eval x * x ^ k ∂(ν j) =
            ∫ x : ℝ, (typeIMOP μ n j).eval x * x ^ k ∂(μ j) := by
        rw [hν j, integral_smul_measure, ENNReal.toReal_ofReal (hs j).le, smul_eq_mul]
        have hfun : (fun x : ℝ ↦ (A j).eval x * x ^ k) =
            fun x : ℝ ↦ (s j)⁻¹ * ((typeIMOP μ n j).eval x * x ^ k) := by
          ext x; simp only [A, eval_mul, eval_C]; ring
        rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (hs j).ne', one_mul]
      simp_rw [hterm]
      exact hμA.isTypeIMOP.sum_integral_mul_pow hk
    · have hterm (j : Fin r) :
          ∫ x : ℝ, (A j).eval x * x ^ (multiIndexNorm n - 1) ∂(ν j) =
            ∫ x : ℝ, (typeIMOP μ n j).eval x * x ^ (multiIndexNorm n - 1) ∂(μ j) := by
        rw [hν j, integral_smul_measure, ENNReal.toReal_ofReal (hs j).le, smul_eq_mul]
        have hfun : (fun x : ℝ ↦ (A j).eval x * x ^ (multiIndexNorm n - 1)) =
            fun x : ℝ ↦ (s j)⁻¹ * ((typeIMOP μ n j).eval x * x ^ (multiIndexNorm n - 1)) := by
          ext x; simp only [A, eval_mul, eval_C]; ring
        rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (hs j).ne', one_mul]
      simp_rw [hterm]
      exact hμA.sum_integral_mul_top
  exact (eq_typeIMOP_of_isNormalizedTypeIMOP hν_norm hA_norm).symm

private lemma steplineRecCoeff_eq_of_smul_measure {r : ℕ} (hr : 1 ≤ r)
    {μ ν : Fin r → Measure ℝ} {s : Fin r → ℝ} (hs : ∀ j, 0 < s j)
    (hν : ∀ j, ν j = ENNReal.ofReal (s j) • μ j) {n j : ℕ}
    (hn : ∀ m ≤ n + 1, IsNormalMultiIndex μ (steplineIndex r m)) :
    steplineRecCoeff ν n j = steplineRecCoeff μ n j := by
  rw [steplineRecCoeff_def, steplineRecCoeff_def]
  split_ifs with hjn
  · have hpos : 1 ≤ multiIndexNorm (steplineIndex r (n - j + 1)) := by
      rw [multiIndexNorm_steplineIndex hr]; omega
    rw [typeIIMOP_eq_of_smul_measure hs hν (hn n (by omega)),
      typeIMOP_eq_of_smul_measure hs hν hpos (hn (n - j + 1) (by omega)),
      typeIPairing_def, typeIPairing_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hν i, integral_smul_measure, ENNReal.toReal_ofReal (hs i).le, smul_eq_mul]
    have hfun : (fun x : ℝ ↦ (X * typeIIMOP μ (steplineIndex r n)).eval x *
        (C (s i)⁻¹ * typeIMOP μ (steplineIndex r (n - j + 1)) i).eval x) =
        fun x : ℝ ↦ (s i)⁻¹ * ((X * typeIIMOP μ (steplineIndex r n)).eval x *
          (typeIMOP μ (steplineIndex r (n - j + 1)) i).eval x) := by
      ext x; simp only [eval_mul, eval_C]; ring
    rw [hfun, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ (hs i).ne', one_mul]
  · rfl

private lemma multipleLaguerreSecond_zero_one_two_eq :
    ∀ j : Fin 2,
      ![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2] j =
        ENNReal.ofReal (![(1 : ℝ), 1 / 2] j) • ![gammaMeasure 1 1, gammaMeasure 1 2] j := by
  intro j
  fin_cases j
  · simpa using multipleLaguerreSecondMeasure_zero_eq_smul_gammaMeasure one_pos
  · simpa using multipleLaguerreSecondMeasure_zero_eq_smul_gammaMeasure two_pos

/-- Stepline normality (`m ≤ 4`) for the multiple Laguerre pair of the second kind
`![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2]`. -/
theorem isNormalMultiIndex_multipleLaguerreSecond_zero_one_two_stepline (m : ℕ) (hm : m ≤ 4) :
    IsNormalMultiIndex
      ![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2]
      (steplineIndex 2 m) :=
  isNormalMultiIndex_smul_measure (fun j ↦ by fin_cases j <;> norm_num)
    multipleLaguerreSecond_zero_one_two_eq (isNormalMultiIndex_gamma_one_two_stepline m hm)

/-- Direct non-vacuity instantiation of `golubWelsch_simultaneous_quadrature` at `N = 2`
on `![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2]`: verifies
`H_2 = ![![1, 1], ![1, 2]]`, `A⁻¹ = D = ![![1, 0], ![1 / 2, -1 / 4]]`, and evaluates the
simultaneous Gaussian quadrature weights at both eigenvalues `(3 ± √5) / 2`. -/
theorem golubWelsch_multipleLaguerreSecond_witness (k : Fin 2) :
    let μ : Fin 2 → Measure ℝ :=
      ![multipleLaguerreSecondMeasure 0 1, multipleLaguerreSecondMeasure 0 2]
    let x : ℝ := ![((3 - Real.sqrt 5) / 2), ((3 + Real.sqrt 5) / 2)] k
    let v : Fin 2 → ℝ := ![1, x - 1]
    typeIIMOP μ (steplineIndex 2 2) = X ^ 2 - C 3 * X + 1 ∧
      bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![1, 1], ![1, 2]] ∧
      (steplineTypeIMatrix μ)⁻¹ = Matrix.of ![![1, 0], ![1 / 2, -(1 / 4)]] ∧
      bandedHessenberg 2 (steplineRecCoeff μ) 2 *ᵥ v = x • v ∧
      v ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 2 = x • v ∧
      dotProduct v v = 1 + x ∧
      dotProduct v v ≠ 0 ∧
      simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 2)) x = 1 / (1 + x) ∧
      simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 2)) x =
        (3 - x) / (4 * (1 + x)) := by
  intro μ x v
  let μγ : Fin 2 → Measure ℝ := ![gammaMeasure 1 1, gammaMeasure 1 2]
  have hs : ∀ j : Fin 2, 0 < (![(1 : ℝ), 1 / 2] j) := fun j ↦ by fin_cases j <;> norm_num
  have hν : ∀ j : Fin 2, μ j = ENNReal.ofReal (![(1 : ℝ), 1 / 2] j) • μγ j :=
    multipleLaguerreSecond_zero_one_two_eq
  have hn : ∀ m ≤ 4, IsNormalMultiIndex μ (steplineIndex 2 m) :=
    isNormalMultiIndex_multipleLaguerreSecond_zero_one_two_stepline
  have hgw_γ := golubWelsch_gamma_one_two_witness k
  dsimp only at hgw_γ
  have hP2_eq : typeIIMOP μ (steplineIndex 2 2) = X ^ 2 - C 3 * X + 1 := by
    rw [typeIIMOP_eq_of_smul_measure hs hν (isNormalMultiIndex_gamma_one_two_stepline 2 (by omega)),
      steplineIndex_two_even 1]
    exact typeIIMOP_gamma_one_two
  have hH2 : bandedHessenberg 2 (steplineRecCoeff μ) 2 = Matrix.of ![![1, 1], ![1, 2]] := by
    rw [← hgw_γ.1]
    ext i j
    simp only [bandedHessenberg_apply]
    split_ifs with h1 h2
    · rfl
    · rw [steplineRecCoeff_eq_of_smul_measure (by omega) hs hν
        (fun m hm ↦ isNormalMultiIndex_gamma_one_two_stepline m (by omega))]
    · rfl
  have hD_eq : steplineTypeIIMomentMatrix μ = Matrix.of ![![1, 0], ![1 / 2, -(1 / 4)]] := by
    have hDγ := steplineTypeIIMomentMatrix_gamma_one_two
    ext i j
    rw [steplineTypeIIMomentMatrix_apply,
      typeIIMOP_eq_of_smul_measure hs hν
        (isNormalMultiIndex_gamma_one_two_stepline (j : ℕ) (by omega)),
      hν i, integral_smul_measure, ENNReal.toReal_ofReal (hs i).le, smul_eq_mul,
      ← steplineTypeIIMomentMatrix_apply, hDγ]
    fin_cases i <;> fin_cases j <;> norm_num
  obtain ⟨_, ⟨_, hinv⟩, hweights⟩ := golubWelsch_simultaneous_quadrature (μ := μ) (N := 2)
    (by omega) hn
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hx_sq : x ^ 2 = 3 * x - 1 := by
    fin_cases k
    · change ((3 - Real.sqrt 5) / 2) ^ 2 = 3 * ((3 - Real.sqrt 5) / 2) - 1; nlinarith
    · change ((3 + Real.sqrt 5) / 2) ^ 2 = 3 * ((3 + Real.sqrt 5) / 2) - 1; nlinarith
  have hx_root : (typeIIMOP μ (steplineIndex 2 2)).eval x = 0 := by
    rw [hP2_eq]; simp; linarith [hx_sq]
  have hx_deriv : (typeIIMOP μ (steplineIndex 2 2)).derivative.eval x ≠ 0 := by
    have hder : (X ^ 2 - C 3 * X + 1 : ℝ[X]).derivative = 2 * X - C 3 := by
      simp [derivative_sub, derivative_add]; ring
    rw [hP2_eq, hder]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X, eval_C]
    have hsq5 : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    fin_cases k
    · intro h0; change 2 * ((3 - Real.sqrt 5) / 2) - 3 = 0 at h0; apply hsq5; linarith
    · intro h0; change 2 * ((3 + Real.sqrt 5) / 2) - 3 = 0 at h0; apply hsq5; linarith
  have hv0 : v ⟨0, by omega⟩ = 1 := rfl
  have hv1 : v ⟨1, by omega⟩ = x - 1 := rfl
  have hv_ne : v ≠ 0 :=
    fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [v] using congrFun h0 0)
  have hv_eig : bandedHessenberg 2 (steplineRecCoeff μ) 2 *ᵥ v = x • v := by
    rw [hH2]; ext i; fin_cases i
    · simp [v, Matrix.mulVec, dotProduct]
    · simp [v, Matrix.mulVec, dotProduct]; linarith [hx_sq]
  have hu_eig : v ᵥ* bandedHessenberg 2 (steplineRecCoeff μ) 2 = x • v := by
    rw [hH2]; ext i; fin_cases i
    · simp [v, Matrix.vecMul, dotProduct]
    · simp [v, Matrix.vecMul, dotProduct]; linarith [hx_sq]
  have hdot : dotProduct v v = 1 + x := by
    simp only [v, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    linarith [hx_sq]
  obtain ⟨hdot_ne, hw0, hw1, _⟩ :=
    hweights hx_root hx_deriv hv_ne hu_eig hv0 hv_eig
  have h1x : 1 + x ≠ 0 := hdot ▸ hdot_ne
  have hw0' : simultaneousQuadWeight (μ 0) (typeIIMOP μ (steplineIndex 2 2)) x = 1 / (1 + x) := by
    rw [hw0, hD_eq, hv0, hdot]
    simp
  have hw1' : simultaneousQuadWeight (μ 1) (typeIIMOP μ (steplineIndex 2 2)) x =
      (3 - x) / (4 * (1 + x)) := by
    rw [hw1 le_rfl, hD_eq, hv0, hv1, hdot]
    simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [h1x]
    ring
  exact ⟨hP2_eq, hH2, hinv.trans hD_eq, hv_eig, hu_eig, hdot, hdot_ne, hw0', hw1'⟩

end Papers.arxiv_2309_11864
end
