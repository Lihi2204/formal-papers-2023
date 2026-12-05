module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v1), https://arxiv.org/abs/2306.00722v1, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.Cosmology
public import Papers.arxiv_2306_00722.FundamentalTensor
public import Papers.arxiv_2306_00722.LightCone
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
import TauCeti.LinearAlgebra.QuadraticForm.PosDef
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Signature Analysis of Modified Unicorn Spacetime Metrics

Signature classification and determinant analysis of the fundamental tensor $g_{\mu\nu}$ for the
modified unicorn spacetime metrics $F(x, y)$ from Heefer, Pfeifer, Reggio, and Fuster,
*A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v1`), Sec. 4.2.2
(Proposition 4 and light-cone interior remarks) and Appendix A, proved under standard Lean axioms.

## Main declarations

- **Unimodular congruence**: `fundamentalQuadForm`, `reducedFundamentalQuadForm`,
  `reducedFundamentalQuadForm_eq_sum_squares`, `reducedCongruenceEquiv`,
  `isometryEquiv_reducedFundamentalQuadForm`, `isometryEquiv_fundamentalQuadForm`.
- **Proposition 4 & light-cone interior**: `nondegenerate_fundamentalQuadForm`,
  `sigPos_fundamentalQuadForm`, `sigNeg_fundamentalQuadForm`,
  `posDef_fundamentalMatrix_of_posDef_or_negDef`, `IsLorentzianSpatialForm`,
  `lorentzianSpacelikeSet`, `lorentzianTimelikeSet`, `fundamentalQuadForm_of_sig_*`,
  `fundamentalQuadForm_of_lorentzian_*`, `splitSignature_inside_lightCone_of_sig_two_one`,
  `posDef_inside_lightCone_of_negDef`.
- **Appendix A determinant & Cases 1--3**: `det_unicornReducedMetric`,
  `det_fundamentalMatrix_modifiedUnicornMetric`, `det_fundamentalMatrix_weightedSumSquares`,
  `det_fundamentalMatrix_neg_iff_lorentzian_sig`,
  `det_fundamentalMatrix_neg_iff_isLorentzianSpatialForm_and_spacelike`, `appendixAUpperBlock`,
  `appendixA_case1_fundamentalMatrix`, `appendixA_case2_fundamentalMatrix`,
  `appendixA_case2_exp_sign_counterexample`, `appendixA_case3_fundamentalMatrix`.

## Source correspondence & errata

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v1`), Sec. 4.2.2 Proposition 4
  (lines 391--403) and Appendix A (lines 602--667).
- **Erratum**: In Appendix A, Case 2 (line 642), the scalar prefactor prints
  `e^{2 |y^0| / (|y^0| + \varepsilon |y^1|)}` where `\phi(\hat y) = -\varepsilon (y^1)^2` at
  `y^2 = y^3 = 0` gives `\mathrm{sgn}(\phi)\sqrt{|\phi|} = -\varepsilon |y^1|` and denominator
  `|y^0| - \varepsilon |y^1|` (witnessed in `appendixA_case2_exp_sign_counterexample`). Positivity
  of the prefactor and Proposition 4 are unaffected.
-/

public section

open Filter Set Matrix QuadraticForm

namespace Papers.arxiv_2306_00722

/-! ### 1. Fundamental Tensor Quadratic Form and Unimodular Congruence -/

section Congruence

private lemma sign_sq_of_ne {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · rw [Real.sign_of_neg h]; norm_num
  · exact absurd rfl hr
  · rw [Real.sign_of_pos h]; norm_num

private lemma sign_mul_self_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, *]

private lemma sign_smul_spatialQuadMatrix_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (i : Fin 3) :
    ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k * y k.succ =
      unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i := by
  have hs_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have h1 : ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ =
      Real.sqrt |ϕ (spatialVec y)| * unicornSpatialGrad ϕ y i := by
    rw [unicornSpatialGrad_def, mul_div_cancel₀ _ hs_ne]
  have hsum : ∑ k : Fin 3, Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k * y k.succ =
      Real.sign (ϕ (spatialVec y)) * ∑ k : Fin 3, spatialQuadMatrix ϕ i k * y k.succ := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, h1, ← sign_mul_unicornSignedRoot ϕ y]
  linear_combination unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i * sign_sq_of_ne hϕy

private lemma spatial_grad_orth_mul_add {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (z : Fin 3 → ℝ)
    (hz : ∑ i : Fin 3, unicornSpatialGrad ϕ y i * z i = 0) (c : ℝ) :
    (Real.sign (ϕ (spatialVec y)) • ϕ) (z + c • spatialVec y) =
      (c * unicornSignedRoot ϕ y) ^ 2 + (Real.sign (ϕ (spatialVec y)) • ϕ) z := by
  set ε := Real.sign (ϕ (spatialVec y))
  have hsymm : ∀ i j : Fin 3, spatialQuadMatrix ϕ j i = spatialQuadMatrix ϕ i j :=
    fun i j ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j
  have hcross : ∑ i : Fin 3, ∑ j : Fin 3, ε * spatialQuadMatrix ϕ i j * z i * y j.succ = 0 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ε * spatialQuadMatrix ϕ i j * z i * y j.succ
        = ∑ i : Fin 3, z i * ∑ j : Fin 3, ε * spatialQuadMatrix ϕ i j * y j.succ :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = unicornSignedRoot ϕ y * ∑ i : Fin 3, unicornSpatialGrad ϕ y i * z i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [sign_smul_spatialQuadMatrix_mul_spatial hϕy i]; ring
      _ = 0 := by rw [hz, mul_zero]
  have hy_quad : ε * ϕ (spatialVec y) = unicornSignedRoot ϕ y ^ 2 := by
    rw [unicornSignedRoot_sq, sign_mul_self_abs]
  simp only [smul_apply, smul_eq_mul]
  rw [quad_eq_sum_spatialQuadMatrix ϕ (z + c • spatialVec y), quad_eq_sum_spatialQuadMatrix ϕ z]
  have hexp : ε * ∑ i : Fin 3, ∑ j : Fin 3,
        spatialQuadMatrix ϕ i j * (z + c • spatialVec y) i * (z + c • spatialVec y) j =
      ε * (∑ i : Fin 3, ∑ j : Fin 3, spatialQuadMatrix ϕ i j * z i * z j) +
        2 * c * (∑ i : Fin 3, ∑ j : Fin 3, ε * spatialQuadMatrix ϕ i j * z i * y j.succ) +
        c ^ 2 * (ε * ϕ (spatialVec y)) := by
    rw [quad_eq_sum_spatialQuadMatrix ϕ (spatialVec y)]
    simp only [Pi.add_apply, Pi.smul_apply, spatialVec_apply, smul_eq_mul, Fin.sum_univ_three]
    rw [hsymm 1 0, hsymm 2 0, hsymm 2 1]; ring
  rw [hexp, hcross, hy_quad]; ring

private lemma spatial_grad_orth_proj {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (v : Fin 4 → ℝ) :
    let ξ := ∑ i : Fin 3, unicornSpatialGrad ϕ y i * v i.succ
    ∑ i : Fin 3, unicornSpatialGrad ϕ y i * (v i.succ - (ξ / unicornSignedRoot ϕ y) * y i.succ) =
      0 := by
  intro ξ
  have hexp : ∑ i : Fin 3, unicornSpatialGrad ϕ y i *
        (v i.succ - (ξ / unicornSignedRoot ϕ y) * y i.succ) =
      ξ - (ξ / unicornSignedRoot ϕ y) * ∑ i : Fin 3, unicornSpatialGrad ϕ y i * y i.succ := by
    simp only [ξ, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, sum_unicornSpatialGrad_mul_spatial hϕy,
    div_mul_cancel₀ _ (unicornSignedRoot_ne_zero hϕy), sub_self]

/-- Quadratic form `v ↦ g_{μν}(x, y) v^μ v^ν` of `modifiedUnicornMetric f ϕ x` at `y`. -/
noncomputable def fundamentalQuadForm (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).toQuadraticForm'

/-- Definitional formula for `fundamentalQuadForm`. -/
theorem fundamentalQuadForm_def (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) :
    fundamentalQuadForm f ϕ x y =
      (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).toQuadraticForm' := by
  rfl

/-- Pointwise evaluation of `fundamentalQuadForm`. -/
@[simp, grind =]
theorem fundamentalQuadForm_apply (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x y : EuclideanSpace ℝ (Fin 4)) (v : Fin 4 → ℝ) :
    fundamentalQuadForm f ϕ x y v =
      v ⬝ᵥ FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y *ᵥ v := by
  rw [fundamentalQuadForm_def, Matrix.toQuadraticForm'_apply]

/-- Quadratic form `v ↦ g̃_{μν}(y) v^μ v^ν` of `unicornReducedMetric ϕ y`. -/
noncomputable def reducedFundamentalQuadForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : QuadraticForm ℝ (Fin 4 → ℝ) :=
  (unicornReducedMetric ϕ y).toQuadraticForm'

/-- Definitional formula for `reducedFundamentalQuadForm`. -/
theorem reducedFundamentalQuadForm_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    reducedFundamentalQuadForm ϕ y = (unicornReducedMetric ϕ y).toQuadraticForm' := by rfl

/-- Pointwise evaluation of `reducedFundamentalQuadForm`. -/
@[simp, grind =]
theorem reducedFundamentalQuadForm_apply (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (v : Fin 4 → ℝ) :
    reducedFundamentalQuadForm ϕ y v = v ⬝ᵥ unicornReducedMetric ϕ y *ᵥ v := by
  rw [reducedFundamentalQuadForm_def, Matrix.toQuadraticForm'_apply]

/-- Scalar factorization of `fundamentalQuadForm` on `unicornSmoothDomain ϕ`. -/
theorem fundamentalQuadForm_eq_smul (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain ϕ) :
    fundamentalQuadForm f ϕ x y =
      (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y)) •
        reducedFundamentalQuadForm ϕ y := by
  rw [fundamentalQuadForm_def, reducedFundamentalQuadForm_def,
    fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Matrix.toQuadraticForm'_smul]

/-- Symmetry of `fundamentalMatrix (modifiedUnicornMetric f ϕ x) y` on `unicornSmoothDomain ϕ`. -/
theorem isSymm_fundamentalMatrix_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).IsSymm := by
  rw [fundamentalMatrix_modifiedUnicornMetric f ϕ x hy]
  exact (isSymm_unicornReducedMetric ϕ y).smul _

/-- Coordinate-free completion of squares for `reducedFundamentalQuadForm ϕ y`. -/
theorem reducedFundamentalQuadForm_eq_sum_squares (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (v : Fin 4 → ℝ) :
    let t := |y 0|
    let s := unicornSignedRoot ϕ y
    let D := unicornDenom ϕ y
    let σ := Real.sign (y 0)
    let ε := Real.sign (ϕ (spatialVec y))
    let u := unicornSpatialGrad ϕ y
    let r := Real.sqrt (t ^ 2 + s ^ 2)
    let ξ := ∑ i : Fin 3, u i * v i.succ
    let w : Fin 3 → ℝ := fun i ↦ v i.succ - (ξ / s) * y i.succ
    reducedFundamentalQuadForm ϕ y v =
      (D / r * v 0) ^ 2 + ((r / D) * ξ + (2 * s ^ 2 * σ / (D * r)) * v 0) ^ 2 +
        (ε • ϕ) w := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hD⟩
  intro t s D σ ε u r ξ w
  have hs_ne : s ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hr2_pos : 0 < t ^ 2 + s ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_ne_zero hs_ne)
  have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr hr2_pos).ne'
  have hr_sq : r ^ 2 = t ^ 2 + s ^ 2 := Real.sq_sqrt hr2_pos.le
  have hσ_sq : σ ^ 2 = 1 := sign_sq_of_ne hy0
  have hD_eq : D = t + s := unicornDenom_eq_abs_add_unicornSignedRoot ϕ y
  have hquad_split : (ε • ϕ) (fun i ↦ v i.succ) = ξ ^ 2 + (ε • ϕ) w := by
    have hv_sp : (fun i : Fin 3 ↦ v i.succ) = w + (ξ / s) • spatialVec y := by
      ext i; simp [w, spatialVec_apply]
    rw [hv_sp, spatial_grad_orth_mul_add hϕy w (spatial_grad_orth_proj hϕy v) (ξ / s),
      div_mul_cancel₀ _ hs_ne]
  have hlhs : reducedFundamentalQuadForm ϕ y v =
      ((t ^ 2 + 4 * t * s + 5 * s ^ 2) / D ^ 2) * v 0 ^ 2 +
        (4 * s ^ 2 * σ / D ^ 2) * v 0 * ξ +
        (ε • ϕ) (fun i ↦ v i.succ) - (2 * t * s / D ^ 2) * ξ ^ 2 := by
    rw [reducedFundamentalQuadForm_apply]
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, unicornReducedMetric_zero_zero,
      unicornReducedMetric_zero_succ, unicornReducedMetric_succ_zero,
      unicornReducedMetric_succ_succ, smul_apply, smul_eq_mul]
    rw [quad_eq_sum_spatialQuadMatrix ϕ (fun i ↦ v i.succ)]
    have hf1' : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    have hf1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
    have hf2 : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
    simp only [t, s, D, σ, ε, u, ξ, Fin.sum_univ_three, hf1', hf1, hf2]; ring
  rw [hlhs, hquad_split]
  have hts_ne : t + s ≠ 0 := hD_eq ▸ hD
  have hkey : ((t ^ 2 + 4 * t * s + 5 * s ^ 2) / D ^ 2) * v 0 ^ 2 +
        (4 * s ^ 2 * σ / D ^ 2) * v 0 * ξ + ξ ^ 2 - (2 * t * s / D ^ 2) * ξ ^ 2 =
      (D / r * v 0) ^ 2 + ((r / D) * ξ + (2 * s ^ 2 * σ / (D * r)) * v 0) ^ 2 := by
    rw [hD_eq]; field_simp [hts_ne, hr_ne]; rw [hr_sq]
    linear_combination -4 * s ^ 4 * v 0 ^ 2 * hσ_sq
  linarith

private noncomputable def congruenceMap (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (sgn c0 : ℝ) (v : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let s := unicornSignedRoot ϕ y
  let D := unicornDenom ϕ y
  let r := Real.sqrt (|y 0| ^ 2 + s ^ 2)
  let ξ := ∑ k : Fin 3, unicornSpatialGrad ϕ y k * v k.succ
  Fin.cons (c0 * v 0) (fun i ↦ (v i.succ - (ξ / s) * y i.succ) +
    ((c0⁻¹ * ξ + sgn * (2 * s ^ 2 * Real.sign (y 0) / (D * r)) * v 0) / s) * y i.succ)

private lemma congruenceMap_left_inv {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (sgn c0 : ℝ)
    (hsgn : sgn = 1 ∨ sgn = -1) (hc0 : c0 ≠ 0) (v : Fin 4 → ℝ) :
    congruenceMap ϕ y (-sgn) c0⁻¹ (congruenceMap ϕ y sgn c0 v) = v := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hD⟩
  set s := unicornSignedRoot ϕ y; set D := unicornDenom ϕ y
  set u := unicornSpatialGrad ϕ y; set r := Real.sqrt (|y 0| ^ 2 + s ^ 2)
  have hs_ne : s ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hr_ne : r ≠ 0 :=
    (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs_ne))).ne'
  let ξ : ℝ := ∑ k : Fin 3, u k * v k.succ
  let η : ℝ := c0⁻¹ * ξ + sgn * (2 * s ^ 2 * Real.sign (y 0) / (D * r)) * v 0
  have hfwd0 : congruenceMap ϕ y sgn c0 v 0 = c0 * v 0 := rfl
  have hfwds : ∀ i : Fin 3,
      congruenceMap ϕ y sgn c0 v i.succ = (v i.succ - (ξ / s) * y i.succ) + (η / s) * y i.succ :=
    fun _ ↦ rfl
  have hη_sum : ∑ k : Fin 3, u k * congruenceMap ϕ y sgn c0 v k.succ = η := by
    simp_rw [hfwds, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsum1 : ∑ k : Fin 3, u k * (ξ / s * y k.succ) = ξ := by
      simp_rw [← mul_assoc, mul_comm (u _) (ξ / s), mul_assoc, ← Finset.mul_sum]
      rw [show (∑ k : Fin 3, u k * y k.succ) = s from sum_unicornSpatialGrad_mul_spatial hϕy,
        div_mul_cancel₀ _ hs_ne]
    have hsum2 : ∑ k : Fin 3, u k * (η / s * y k.succ) = η := by
      simp_rw [← mul_assoc, mul_comm (u _) (η / s), mul_assoc, ← Finset.mul_sum]
      rw [show (∑ k : Fin 3, u k * y k.succ) = s from sum_unicornSpatialGrad_mul_spatial hϕy,
        div_mul_cancel₀ _ hs_ne]
    rw [hsum1, hsum2]; change (ξ - ξ) + η = η; ring
  ext μ; refine Fin.cases ?_ (fun i ↦ ?_) μ
  · simp only [congruenceMap, Fin.cons_zero]
    change c0⁻¹ * (c0 * v 0) = v 0; field_simp [hc0]
  · simp only [congruenceMap, Fin.cons_succ]
    change (congruenceMap ϕ y sgn c0 v i.succ -
        ((∑ k : Fin 3, u k * congruenceMap ϕ y sgn c0 v k.succ) / s) * y i.succ) +
      (((c0⁻¹⁻¹ * (∑ k : Fin 3, u k * congruenceMap ϕ y sgn c0 v k.succ) +
        -sgn * (2 * s ^ 2 * Real.sign (y 0) / (D * r)) * congruenceMap ϕ y sgn c0 v 0) / s)) *
        y i.succ = v i.succ
    rw [hη_sum, hfwd0, hfwds, inv_inv]
    have hback : c0 * η + -sgn * (2 * s ^ 2 * Real.sign (y 0) / (D * r)) * (c0 * v 0) = ξ := by
      dsimp only [η]; rcases hsgn with rfl | rfl <;> field_simp [hc0, hD, hr_ne] <;> ring
    rw [hback]; ring

/-- Explicit unimodular linear equivalence `T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)` carrying
`reducedFundamentalQuadForm ϕ y` to `unicornNullForm (sgn(ϕ(ŷ)) • ϕ)`. -/
noncomputable def reducedCongruenceEquiv (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ unicornSmoothDomain ϕ) :
    (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun := congruenceMap ϕ y 1
    (unicornDenom ϕ y / Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2))
  map_add' v₁ v₂ := by
    ext μ; refine Fin.cases ?_ (fun i ↦ ?_) μ <;>
      simp only [congruenceMap, Pi.add_apply, Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_three] <;>
      ring
  map_smul' c v := by
    ext μ; refine Fin.cases ?_ (fun i ↦ ?_) μ <;>
      simp only [congruenceMap, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Fin.cons_zero,
        Fin.cons_succ, Fin.sum_univ_three] <;> ring
  invFun := congruenceMap ϕ y (-1)
    (unicornDenom ϕ y / Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2))⁻¹
  left_inv v := by
    rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hD⟩
    have hr_ne : Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (unicornSignedRoot_ne_zero hϕy)))).ne'
    exact congruenceMap_left_inv hy 1 _ (Or.inl rfl) (div_ne_zero hD hr_ne) v
  right_inv q := by
    rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hD⟩
    have hr_ne : Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (sq_pos_of_ne_zero (unicornSignedRoot_ne_zero hϕy)))).ne'
    simpa only [neg_neg, inv_inv] using
      congruenceMap_left_inv hy (-1) _ (Or.inr rfl) (inv_ne_zero (div_ne_zero hD hr_ne)) q

/-- Time component of `reducedCongruenceEquiv`. -/
@[simp, grind =]
theorem reducedCongruenceEquiv_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ unicornSmoothDomain ϕ) (v : Fin 4 → ℝ) :
    reducedCongruenceEquiv ϕ y hy v 0 =
      (unicornDenom ϕ y / Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2)) * v 0 := by rfl

/-- Spatial component of `reducedCongruenceEquiv`. -/
@[simp, grind =]
theorem reducedCongruenceEquiv_succ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (hy : y ∈ unicornSmoothDomain ϕ)
    (v : Fin 4 → ℝ) (i : Fin 3) :
    reducedCongruenceEquiv ϕ y hy v i.succ =
      let t := |y 0|
      let s := unicornSignedRoot ϕ y
      let D := unicornDenom ϕ y
      let σ := Real.sign (y 0)
      let u := unicornSpatialGrad ϕ y
      let r := Real.sqrt (t ^ 2 + s ^ 2)
      let ξ := ∑ k : Fin 3, u k * v k.succ
      (v i.succ - (ξ / s) * y i.succ) +
        (((r / D) * ξ + (2 * s ^ 2 * σ / (D * r)) * v 0) / s) * y i.succ := by
  change congruenceMap ϕ y 1
      (unicornDenom ϕ y / Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2)) v i.succ = _
  simp only [congruenceMap, Fin.cons_succ, inv_div, one_mul]

/-- Pulling back `unicornNullForm (sgn(ϕ(ŷ)) • ϕ)` along `reducedCongruenceEquiv` recovers
`reducedFundamentalQuadForm ϕ y`. -/
theorem unicornNullForm_reducedCongruenceEquiv (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) (v : Fin 4 → ℝ) :
    unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ) (reducedCongruenceEquiv ϕ y hy v) =
      reducedFundamentalQuadForm ϕ y v := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  set s := unicornSignedRoot ϕ y; set u := unicornSpatialGrad ϕ y
  set ξ := ∑ k : Fin 3, u k * v k.succ
  set w : Fin 3 → ℝ := fun i ↦ v i.succ - (ξ / s) * y i.succ
  set η := (Real.sqrt (|y 0| ^ 2 + s ^ 2) / unicornDenom ϕ y) * ξ +
    (2 * s ^ 2 * Real.sign (y 0) / (unicornDenom ϕ y * Real.sqrt (|y 0| ^ 2 + s ^ 2))) * v 0
  have hs_ne : s ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hsp : (fun i : Fin 3 ↦ reducedCongruenceEquiv ϕ y hy v i.succ) =
      w + (η / s) • spatialVec y := by ext i; simp [w, η, s, u, ξ, spatialVec_apply]
  rw [unicornNullForm_apply, reducedCongruenceEquiv_zero, hsp,
    spatial_grad_orth_mul_add hϕy w (spatial_grad_orth_proj hϕy v) (η / s),
    div_mul_cancel₀ _ hs_ne, reducedFundamentalQuadForm_eq_sum_squares ϕ hy v]
  dsimp only [s, u, ξ, w, η]; ring

/-- Explicit quadratic-form isometry between `reducedFundamentalQuadForm ϕ y` and
`unicornNullForm (sgn(ϕ(ŷ)) • ϕ)` on `unicornSmoothDomain ϕ`. -/
noncomputable def isometryEquiv_reducedFundamentalQuadForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    (reducedFundamentalQuadForm ϕ y).IsometryEquiv
      (unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)) where
  toLinearEquiv := reducedCongruenceEquiv ϕ y hy
  map_app' v := unicornNullForm_reducedCongruenceEquiv ϕ hy v

/-- Explicit quadratic-form isometry between `fundamentalQuadForm f ϕ x y` and
`unicornNullForm (sgn(ϕ(ŷ)) • ϕ)` when `f(x^0) ≠ 0` and `y ∈ unicornSmoothDomain ϕ`. -/
noncomputable def isometryEquiv_fundamentalQuadForm {f : ℝ → ℝ}
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ) :
    (fundamentalQuadForm f ϕ x y).IsometryEquiv
      (unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)) := by
  let α : ℝ := |f (x 0)| * Real.exp (|y 0| / unicornDenom ϕ y)
  have hα_ne : α ≠ 0 := mul_ne_zero (abs_ne_zero.mpr hf) (Real.exp_ne_zero _)
  let sc : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := (Units.mk0 α hα_ne) • LinearEquiv.refl ℝ (Fin 4 → ℝ)
  refine { toLinearEquiv := (reducedCongruenceEquiv ϕ y hy).trans sc, map_app' := fun v ↦ ?_ }
  have hα_sq : α ^ 2 = f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) := by
    dsimp only [α]; rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; ring
  change unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)
      (α • reducedCongruenceEquiv ϕ y hy v) = fundamentalQuadForm f ϕ x y v
  rw [QuadraticMap.map_smul, smul_eq_mul, unicornNullForm_reducedCongruenceEquiv ϕ hy v,
    fundamentalQuadForm_eq_smul f ϕ x hy, smul_apply, smul_eq_mul, ← sq, hα_sq]

end Congruence

/-! ### 2. Master Signature Formulas, Proposition 4, and Light-Cone Interior Remarks -/

section Proposition4

private lemma neg_one_smul_quadForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    (-1 : ℝ) • ϕ = -ϕ := by
  ext v; simp

/-- Nondegeneracy equivalence for `fundamentalQuadForm f ϕ x y` on `unicornSmoothDomain ϕ`. -/
theorem nondegenerate_fundamentalQuadForm {f : ℝ → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ) :
    (fundamentalQuadForm f ϕ x y).Nondegenerate ↔ ϕ.Nondegenerate := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  rw [(isometryEquiv_fundamentalQuadForm ϕ hf hy).nondegenerate_iff,
    nondegenerate_unicornNullForm]
  rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg hneg, neg_one_smul_quadForm, QuadraticMap.nondegenerate_neg]
  · exact absurd hzero hϕy
  · rw [Real.sign_of_pos hpos, one_smul]

/-- Master positive signature formula for `fundamentalQuadForm f ϕ x y`. -/
theorem sigPos_fundamentalQuadForm {f : ℝ → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ) :
    sigPos (fundamentalQuadForm f ϕ x y) =
      sigPos (Real.sign (ϕ (spatialVec y)) • ϕ) + 1 := by
  have heq : (fundamentalQuadForm f ϕ x y).Equivalent
      (unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)) :=
    ⟨isometryEquiv_fundamentalQuadForm ϕ hf hy⟩
  rw [heq.sigPos_eq, sigPos_unicornNullForm]

/-- Master negative signature formula for `fundamentalQuadForm f ϕ x y`. -/
theorem sigNeg_fundamentalQuadForm {f : ℝ → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ) :
    sigNeg (fundamentalQuadForm f ϕ x y) =
      sigNeg (Real.sign (ϕ (spatialVec y)) • ϕ) := by
  have heq : (fundamentalQuadForm f ϕ x y).Equivalent
      (unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)) :=
    ⟨isometryEquiv_fundamentalQuadForm ϕ hf hy⟩
  rw [heq.sigNeg_eq, sigNeg_unicornNullForm]

/-- Signature indices of `fundamentalQuadForm` when `0 < ϕ(spatialVec y)`. -/
theorem sig_fundamentalQuadForm_of_pos {f : ℝ → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hpos : 0 < ϕ (spatialVec y)) :
    sigPos (fundamentalQuadForm f ϕ x y) = sigPos ϕ + 1 ∧
      sigNeg (fundamentalQuadForm f ϕ x y) = sigNeg ϕ := by
  rw [sigPos_fundamentalQuadForm ϕ hf hy, sigNeg_fundamentalQuadForm ϕ hf hy,
    Real.sign_of_pos hpos, one_smul]
  exact ⟨rfl, rfl⟩

/-- Signature indices of `fundamentalQuadForm` when `ϕ(spatialVec y) < 0`. -/
theorem sig_fundamentalQuadForm_of_neg {f : ℝ → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hneg : ϕ (spatialVec y) < 0) :
    sigPos (fundamentalQuadForm f ϕ x y) = sigNeg ϕ + 1 ∧
      sigNeg (fundamentalQuadForm f ϕ x y) = sigPos ϕ := by
  rw [sigPos_fundamentalQuadForm ϕ hf hy, sigNeg_fundamentalQuadForm ϕ hf hy,
    Real.sign_of_neg hneg, neg_one_smul_quadForm, sigPos_neg, sigNeg_neg]
  exact ⟨rfl, rfl⟩

private lemma posDef_unicornNullForm_of_posDef {ψ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hψ : ψ.PosDef) : (unicornNullForm ψ).PosDef := by
  intro v hv; rw [unicornNullForm_apply]
  by_cases hv0 : v 0 = 0
  · have hv_sp : (fun i : Fin 3 ↦ v i.succ) ≠ 0 := fun hsp ↦
      hv (by ext μ; refine Fin.cases hv0 (fun i ↦ congr_fun hsp i) μ)
    linarith [sq_nonneg (v 0), hψ (fun i ↦ v i.succ) hv_sp]
  · linarith [sq_pos_of_ne_zero hv0, hψ.nonneg (fun i ↦ v i.succ)]

/-- If `ϕ` is positive definite or negative definite, `f(x^0) ≠ 0`, and
`y ∈ unicornSmoothDomain ϕ`, then `fundamentalMatrix` is positive definite (`sigPos = 4`,
`sigNeg = 0`). -/
theorem posDef_fundamentalMatrix_of_posDef_or_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ) (hdef : ϕ.PosDef ∨ (-ϕ).PosDef) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).PosDef ∧
      sigPos (fundamentalQuadForm f ϕ x y) = 4 ∧
      sigNeg (fundamentalQuadForm f ϕ x y) = 0 := by
  have hsp_ne : spatialVec y ≠ 0 :=
    fun h0 ↦ (mem_unicornSmoothDomain_iff.mp hy).2.1 (by simp [h0])
  have hnull_pos : (unicornNullForm (Real.sign (ϕ (spatialVec y)) • ϕ)).PosDef := by
    rcases hdef with hpos | hneg
    · rw [Real.sign_of_pos (hpos (spatialVec y) hsp_ne), one_smul]
      exact posDef_unicornNullForm_of_posDef hpos
    · have hy_neg : ϕ (spatialVec y) < 0 := by
        have h1 := hneg (spatialVec y) hsp_ne; simp only [neg_apply] at h1; linarith
      rw [Real.sign_of_neg hy_neg, neg_one_smul_quadForm]
      exact posDef_unicornNullForm_of_posDef hneg
  let e := isometryEquiv_fundamentalQuadForm ϕ hf hy
  have hquad_pos : (fundamentalQuadForm f ϕ x y).PosDef := fun v hv ↦ by
    rw [← e.map_app v]; exact hnull_pos (e v) (e.toLinearEquiv.map_ne_zero_iff.mpr hv)
  obtain ⟨hsneg, hrad⟩ := (QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot _).mp
    hquad_pos
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr hrad)
  rw [Module.finrank_fin_fun] at hsum
  exact ⟨Matrix.PosDef.of_toQuadraticForm'
    (isSymm_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy) hquad_pos, by omega, hsneg⟩

/-- Positive definiteness of `fundamentalMatrix` when `ϕ` is positive definite. -/
theorem posDef_fundamentalMatrix_of_posDef {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hpos : ϕ.PosDef) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).PosDef :=
  (posDef_fundamentalMatrix_of_posDef_or_negDef hf hy (Or.inl hpos)).1

/-- Positive definiteness of `fundamentalMatrix` when `ϕ` is negative definite (`(-ϕ).PosDef`). -/
theorem posDef_fundamentalMatrix_of_negDef {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hneg : (-ϕ).PosDef) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).PosDef :=
  (posDef_fundamentalMatrix_of_posDef_or_negDef hf hy (Or.inr hneg)).1

/-- Positive definiteness of `fundamentalMatrix` for `cosmologicalSpatialForm`. -/
theorem posDef_fundamentalMatrix_cosmologicalSpatialForm {f : ℝ → ℝ}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0)
    (hy : y ∈ unicornSmoothDomain cosmologicalSpatialForm) :
    (FinslerGeometry.fundamentalMatrix
      (modifiedUnicornMetric f cosmologicalSpatialForm x) y).PosDef :=
  posDef_fundamentalMatrix_of_negDef hf hy neg_cosmologicalSpatialForm_posDef

/-- Bridge between `TauCeti.Manifold.IsSpacelikeVec ϕ.polarBilin` and `0 < ϕ v`. -/
theorem isSpacelikeVec_polarBilin_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    TauCeti.Manifold.IsSpacelikeVec ϕ.polarBilin v ↔ 0 < ϕ v := by
  rw [TauCeti.Manifold.isSpacelikeVec_iff, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, two_nsmul]
  constructor <;> (intro h; linarith)

/-- Bridge between `TauCeti.Manifold.IsTimelikeVec ϕ.polarBilin` and `ϕ v < 0`. -/
theorem isTimelikeVec_polarBilin_iff (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (v : Fin 3 → ℝ) :
    TauCeti.Manifold.IsTimelikeVec ϕ.polarBilin v ↔ ϕ v < 0 := by
  rw [TauCeti.Manifold.isTimelikeVec_iff, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar_self, two_nsmul]
  constructor <;> (intro h; linarith)

private lemma equiv_minkowskiMostlyPlus_of_sig {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (hp : sigPos (fundamentalQuadForm f ϕ x y) = 3)
    (hn : sigNeg (fundamentalQuadForm f ϕ x y) = 1) :
    (fundamentalQuadForm f ϕ x y).Equivalent minkowskiFormMostlyPlus :=
  (QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
    ((nondegenerate_fundamentalQuadForm ϕ hf hy).mpr hϕ)
    nondegenerate_minkowskiFormMostlyPlus).mpr
    ⟨hp.trans sigPos_minkowskiFormMostlyPlus.symm, hn.trans sigNeg_minkowskiFormMostlyPlus.symm⟩

private lemma equiv_splitSignature_of_sig {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (hp : sigPos (fundamentalQuadForm f ϕ x y) = 2)
    (hn : sigNeg (fundamentalQuadForm f ϕ x y) = 2) :
    (fundamentalQuadForm f ϕ x y).Equivalent splitSignatureForm :=
  (QuadraticForm.equivalent_iff_sigPos_eq_and_sigNeg_eq
    ((nondegenerate_fundamentalQuadForm ϕ hf hy).mpr hϕ) nondegenerate_splitSignatureForm).mpr
    ⟨hp.trans sigPos_splitSignatureForm.symm, hn.trans sigNeg_splitSignatureForm.symm⟩

/-- For spatial signature `(+, +, -)` and `0 < ϕ(spatialVec y)`, `fundamentalQuadForm` has
mostly-plus Lorentzian signature `(3, 1)` (`Equivalent minkowskiFormMostlyPlus`). -/
theorem fundamentalQuadForm_of_sig_two_one_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1)
    (hy : y ∈ unicornSmoothDomain ϕ) (hsp : 0 < ϕ (spatialVec y)) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 3 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 1) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent minkowskiFormMostlyPlus := by
  obtain ⟨hp, hn⟩ := sig_fundamentalQuadForm_of_pos ϕ hf hy hsp
  rw [hsig.1] at hp; rw [hsig.2] at hn
  exact ⟨⟨hp, hn⟩, equiv_minkowskiMostlyPlus_of_sig hf hϕ hy hp hn⟩

/-- For spatial signature `(+, +, -)` and `ϕ(spatialVec y) < 0`, `fundamentalQuadForm` has split
signature `(2, 2)` (`Equivalent splitSignatureForm`). -/
theorem fundamentalQuadForm_of_sig_two_one_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1)
    (hy : y ∈ unicornSmoothDomain ϕ) (htm : ϕ (spatialVec y) < 0) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 2 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 2) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent splitSignatureForm := by
  obtain ⟨hp, hn⟩ := sig_fundamentalQuadForm_of_neg ϕ hf hy htm
  rw [hsig.2] at hp; rw [hsig.1] at hn
  exact ⟨⟨hp, hn⟩, equiv_splitSignature_of_sig hf hϕ hy hp hn⟩

/-- For spatial signature `(-, -, +)` and `ϕ(spatialVec y) < 0` (`S(ϕ)`), `fundamentalQuadForm`
has mostly-plus Lorentzian signature `(3, 1)` (`Equivalent minkowskiFormMostlyPlus`). -/
theorem fundamentalQuadForm_of_sig_one_two_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 1 ∧ sigNeg ϕ = 2)
    (hy : y ∈ unicornSmoothDomain ϕ) (hsp : ϕ (spatialVec y) < 0) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 3 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 1) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent minkowskiFormMostlyPlus := by
  obtain ⟨hp, hn⟩ := sig_fundamentalQuadForm_of_neg ϕ hf hy hsp
  rw [hsig.2] at hp; rw [hsig.1] at hn
  exact ⟨⟨hp, hn⟩, equiv_minkowskiMostlyPlus_of_sig hf hϕ hy hp hn⟩

/-- For spatial signature `(-, -, +)` and `0 < ϕ(spatialVec y)` (`T(ϕ)`), `fundamentalQuadForm`
has split signature `(2, 2)` (`Equivalent splitSignatureForm`). -/
theorem fundamentalQuadForm_of_sig_one_two_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 1 ∧ sigNeg ϕ = 2)
    (hy : y ∈ unicornSmoothDomain ϕ) (htm : 0 < ϕ (spatialVec y)) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 2 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 2) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent splitSignatureForm := by
  obtain ⟨hp, hn⟩ := sig_fundamentalQuadForm_of_pos ϕ hf hy htm
  rw [hsig.1] at hp; rw [hsig.2] at hn
  exact ⟨⟨hp, hn⟩, equiv_splitSignature_of_sig hf hϕ hy hp hn⟩

/-- Predicate asserting that `ϕ` is a nondegenerate 3D Lorentzian quadratic form (`(2, 1)` or
`(1, 2)`). -/
def IsLorentzianSpatialForm (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) : Prop :=
  ϕ.Nondegenerate ∧ ((sigPos ϕ = 2 ∧ sigNeg ϕ = 1) ∨ (sigPos ϕ = 1 ∧ sigNeg ϕ = 2))

/-- Definitional formula for `IsLorentzianSpatialForm`. -/
theorem isLorentzianSpatialForm_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    IsLorentzianSpatialForm ϕ =
      (ϕ.Nondegenerate ∧ ((sigPos ϕ = 2 ∧ sigNeg ϕ = 1) ∨ (sigPos ϕ = 1 ∧ sigNeg ϕ = 2))) := by
  rfl

/-- Unfolding characterization of `IsLorentzianSpatialForm`. -/
@[simp, grind =]
theorem isLorentzianSpatialForm_iff {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} :
    IsLorentzianSpatialForm ϕ ↔
      ϕ.Nondegenerate ∧ ((sigPos ϕ = 2 ∧ sigNeg ϕ = 1) ∨ (sigPos ϕ = 1 ∧ sigNeg ϕ = 2)) := by
  rfl

/-- `lorentzSpatialForm` satisfies `IsLorentzianSpatialForm`. -/
theorem isLorentzianSpatialForm_lorentzSpatialForm :
    IsLorentzianSpatialForm lorentzSpatialForm := by
  have hnd : lorentzSpatialForm.Nondegenerate := by
    rw [lorentzSpatialForm_def]
    refine QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ ?_
    fin_cases i <;> exact (by norm_num : _ ≠ (0 : ℝ)).isUnit.isRegular
  have hp : sigPos lorentzSpatialForm = 2 := by
    have hset : {i : Fin 3 | 0 < (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i} =
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; fin_cases i <;> norm_num
    rw [lorentzSpatialForm_def, QuadraticForm.sigPos_weightedSumSquares, hset,
      Set.ncard_coe_finset]; decide
  have hn : sigNeg lorentzSpatialForm = 1 := by
    have hset : {i : Fin 3 | (![(1 : ℝ), 1, -1] : Fin 3 → ℝ) i < 0} =
        (({2} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; fin_cases i <;> norm_num
    rw [lorentzSpatialForm_def, QuadraticForm.sigNeg_weightedSumSquares, hset,
      Set.ncard_coe_finset]; decide
  exact ⟨hnd, Or.inl ⟨hp, hn⟩⟩

/-- Set `S(ϕ)` of `ϕ`-spacelike vectors in `Fin 3 → ℝ` for a 3D Lorentzian form `ϕ`. -/
def lorentzianSpacelikeSet (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {v | (sigPos ϕ = 2 ∧ 0 < ϕ v) ∨ (sigNeg ϕ = 2 ∧ ϕ v < 0)}

/-- Definitional formula for `lorentzianSpacelikeSet`. -/
theorem lorentzianSpacelikeSet_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    lorentzianSpacelikeSet ϕ = {v | (sigPos ϕ = 2 ∧ 0 < ϕ v) ∨ (sigNeg ϕ = 2 ∧ ϕ v < 0)} := by
  rfl

/-- Membership characterization of `lorentzianSpacelikeSet`. -/
@[simp, grind =]
theorem mem_lorentzianSpacelikeSet_iff {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {v : Fin 3 → ℝ} :
    v ∈ lorentzianSpacelikeSet ϕ ↔ (sigPos ϕ = 2 ∧ 0 < ϕ v) ∨ (sigNeg ϕ = 2 ∧ ϕ v < 0) := by
  rfl

/-- In signature `(+, +, -)`, `lorentzianSpacelikeSet ϕ` equals
`{v | TauCeti.Manifold.IsSpacelikeVec ϕ.polarBilin v}`. -/
theorem lorentzianSpacelikeSet_of_sig_two_one {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1) :
    lorentzianSpacelikeSet ϕ = {v | TauCeti.Manifold.IsSpacelikeVec ϕ.polarBilin v} := by
  ext v; change v ∈ lorentzianSpacelikeSet ϕ ↔ TauCeti.Manifold.IsSpacelikeVec ϕ.polarBilin v
  rw [mem_lorentzianSpacelikeSet_iff, isSpacelikeVec_polarBilin_iff, hsig.1, hsig.2]; simp

/-- Set `T(ϕ)` of `ϕ`-timelike vectors in `Fin 3 → ℝ` for a 3D Lorentzian form `ϕ`. -/
def lorentzianTimelikeSet (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) : Set (Fin 3 → ℝ) :=
  {v | (sigPos ϕ = 2 ∧ ϕ v < 0) ∨ (sigNeg ϕ = 2 ∧ 0 < ϕ v)}

/-- Definitional formula for `lorentzianTimelikeSet`. -/
theorem lorentzianTimelikeSet_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    lorentzianTimelikeSet ϕ = {v | (sigPos ϕ = 2 ∧ ϕ v < 0) ∨ (sigNeg ϕ = 2 ∧ 0 < ϕ v)} := by
  rfl

/-- Membership characterization of `lorentzianTimelikeSet`. -/
@[simp, grind =]
theorem mem_lorentzianTimelikeSet_iff {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {v : Fin 3 → ℝ} :
    v ∈ lorentzianTimelikeSet ϕ ↔ (sigPos ϕ = 2 ∧ ϕ v < 0) ∨ (sigNeg ϕ = 2 ∧ 0 < ϕ v) := by
  rfl

/-- In signature `(+, +, -)`, `lorentzianTimelikeSet ϕ` equals
`{v | TauCeti.Manifold.IsTimelikeVec ϕ.polarBilin v}`. -/
theorem lorentzianTimelikeSet_of_sig_two_one {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1) :
    lorentzianTimelikeSet ϕ = {v | TauCeti.Manifold.IsTimelikeVec ϕ.polarBilin v} := by
  ext v; change v ∈ lorentzianTimelikeSet ϕ ↔ TauCeti.Manifold.IsTimelikeVec ϕ.polarBilin v
  rw [mem_lorentzianTimelikeSet_iff, isTimelikeVec_polarBilin_iff, hsig.1, hsig.2]; simp

/-- Unified Lorentzian spacelike signature theorem across `(+, +, -)` and `(-, -, +)`. -/
theorem fundamentalQuadForm_of_lorentzian_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hL : IsLorentzianSpatialForm ϕ) (hy : y ∈ unicornSmoothDomain ϕ)
    (hsp : spatialVec y ∈ lorentzianSpacelikeSet ϕ) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 3 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 1) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent minkowskiFormMostlyPlus := by
  rcases hL with ⟨hϕ, hsig | hsig⟩
  · exact fundamentalQuadForm_of_sig_two_one_spacelike hf hϕ hsig hy
      (hsp.elim And.right fun h ↦ absurd h.1 (by omega))
  · exact fundamentalQuadForm_of_sig_one_two_spacelike hf hϕ hsig hy
      (hsp.elim (fun h ↦ absurd h.1 (by omega)) And.right)

/-- Unified Lorentzian timelike signature theorem across `(+, +, -)` and `(-, -, +)`. -/
theorem fundamentalQuadForm_of_lorentzian_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hL : IsLorentzianSpatialForm ϕ) (hy : y ∈ unicornSmoothDomain ϕ)
    (htm : spatialVec y ∈ lorentzianTimelikeSet ϕ) :
    (sigPos (fundamentalQuadForm f ϕ x y) = 2 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 2) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent splitSignatureForm := by
  rcases hL with ⟨hϕ, hsig | hsig⟩
  · exact fundamentalQuadForm_of_sig_two_one_timelike hf hϕ hsig hy
      (htm.elim And.right fun h ↦ absurd h.1 (by omega))
  · exact fundamentalQuadForm_of_sig_one_two_timelike hf hϕ hsig hy
      (htm.elim (fun h ↦ absurd h.1 (by omega)) And.right)

/-- Inside the cone interior `{y | (y^0)² + ϕ(ŷ) < 0}` for spatial signature `(+, +, -)`,
every `y` with `y^0 ≠ 0` lies in `unicornSmoothDomain ϕ` and `fundamentalQuadForm` has split
signature `(2, 2)`. -/
theorem splitSignature_inside_lightCone_of_sig_two_one {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1)
    (hy0 : y 0 ≠ 0) (hcone : y 0 ^ 2 + ϕ (spatialVec y) < 0) :
    y ∈ unicornSmoothDomain ϕ ∧
      (sigPos (fundamentalQuadForm f ϕ x y) = 2 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 2) ∧
      (fundamentalQuadForm f ϕ x y).Equivalent splitSignatureForm := by
  have htm : ϕ (spatialVec y) < 0 := by linarith [sq_nonneg (y 0)]
  have hy : y ∈ unicornSmoothDomain ϕ := mem_unicornSmoothDomain_iff.mpr
    ⟨hy0, htm.ne, by rw [ne_eq, unicornDenom_eq_zero_iff]; exact hcone.ne⟩
  exact ⟨hy, fundamentalQuadForm_of_sig_two_one_timelike hf hϕ hsig hy htm⟩

/-- Inside the timelike cone interior `{y | 0 < (y^0)² + ϕ(ŷ)}` for negative-definite `ϕ`,
every `y` with `spatialVec y ≠ 0` lies in `unicornSmoothDomain ϕ` and `fundamentalMatrix` is
positive definite (`sigPos = 4`, `sigNeg = 0`). -/
theorem posDef_inside_lightCone_of_negDef {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hneg : (-ϕ).PosDef) (hsp : spatialVec y ≠ 0)
    (hcone : 0 < y 0 ^ 2 + ϕ (spatialVec y)) :
    y ∈ unicornSmoothDomain ϕ ∧
      (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).PosDef ∧
      sigPos (fundamentalQuadForm f ϕ x y) = 4 ∧
      sigNeg (fundamentalQuadForm f ϕ x y) = 0 := by
  have hϕ_neg : ϕ (spatialVec y) < 0 := by
    have h1 := hneg (spatialVec y) hsp; simp only [neg_apply] at h1; linarith
  have hy0_sq : 0 < y 0 ^ 2 := by linarith
  have hy : y ∈ unicornSmoothDomain ϕ := mem_unicornSmoothDomain_iff.mpr
    ⟨fun h0 ↦ by simp [h0] at hy0_sq, hϕ_neg.ne,
      by rw [ne_eq, unicornDenom_eq_zero_iff]; exact hcone.ne'⟩
  exact ⟨hy, posDef_fundamentalMatrix_of_posDef_or_negDef hf hy (Or.inr hneg)⟩

end Proposition4

/-! ### 3. Appendix A Determinant Formula and Sign Characterization -/

section DeterminantAnalysis

private lemma eq_of_isSymm_of_toQuadraticForm'_eq {n : Type*} [Fintype n] [DecidableEq n]
    {A B : Matrix n n ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hQ : ∀ v : n → ℝ, A.toQuadraticForm' v = B.toQuadraticForm' v) : A = B := by
  have hpol : ∀ (M : Matrix n n ℝ), M.IsSymm → ∀ i j : n,
      M.toQuadraticForm' (Pi.single i 1 + Pi.single j 1) -
        M.toQuadraticForm' (Pi.single i 1) - M.toQuadraticForm' (Pi.single j 1) = 2 * M i j := by
    intro M hM i j
    simp only [Matrix.toQuadraticForm'_apply, mulVec_add, add_dotProduct, dotProduct_add,
      mulVec_single_one]
    have hij : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ M.col j = M i j := by simp
    have hji : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ M.col i = M j i := by simp
    have hii : (Pi.single i (1 : ℝ) : n → ℝ) ⬝ᵥ M.col i = M i i := by simp
    have hjj : (Pi.single j (1 : ℝ) : n → ℝ) ⬝ᵥ M.col j = M j j := by simp
    rw [hij, hji, hii, hjj, Matrix.IsSymm.apply hM i j]; ring
  ext i j
  linarith [hpol A hA i j, hpol B hB i j, hQ (Pi.single i 1 + Pi.single j 1),
    hQ (Pi.single i 1), hQ (Pi.single j 1)]

private lemma toQuadraticForm'_conj {n : Type*} [Fintype n] [DecidableEq n]
    (P M : Matrix n n ℝ) (v : n → ℝ) :
    M.toQuadraticForm' (P *ᵥ v) = (Pᵀ * M * P).toQuadraticForm' v := by
  symm; rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]

private lemma exists_pos_mul_neg_one_pow_sigNeg {n : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : G.IsSymm) (hnd : G.toQuadraticForm'.Nondegenerate) :
    ∃ c : ℝ, 0 < c ∧ G.det = c * (-1 : ℝ) ^ sigNeg G.toQuadraticForm' := by
  let d : Fin n → ℝ := fun i ↦ if i.val < sigNeg G.toQuadraticForm' then (-1 : ℝ) else 1
  obtain ⟨e₀⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg G.toQuadraticForm' hnd
  let reidx : (Fin n → ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (Fin n → ℝ)) → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Module.finrank_fin_fun ℝ))
  let e : G.toQuadraticForm'.IsometryEquiv (QuadraticMap.weightedSumSquares ℝ d) :=
    { toLinearEquiv := e₀.toLinearEquiv.trans reidx.symm
      map_app' := fun v ↦ by
        rw [← e₀.map_app v, QuadraticMap.weightedSumSquares_apply,
          QuadraticMap.weightedSumSquares_apply]
        exact Equiv.sum_comp (finCongr (Module.finrank_fin_fun ℝ)).symm fun j ↦
          (if j.val < sigNeg G.toQuadraticForm' then (-1 : ℝ) else 1) * (e₀ v j * e₀ v j) }
  let P := LinearMap.toMatrix' e.toLinearMap; let Q := LinearMap.toMatrix' e.symm.toLinearMap
  have hPQ : P * Q = 1 := by
    rw [← LinearMap.toMatrix'_mul,
      show (e.toLinearMap : Module.End ℝ (Fin n → ℝ)) * e.symm.toLinearMap = LinearMap.id from
        LinearMap.ext e.apply_symm_apply, LinearMap.toMatrix'_id]
  have hP_ne : P.det ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg Matrix.det hPQ
    rw [Matrix.det_mul, Matrix.det_one, h0, zero_mul] at h1; norm_num at h1
  have hsymm_rhs : (Pᵀ * Matrix.diagonal d * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hmat_eq : G = Pᵀ * Matrix.diagonal d * P :=
    eq_of_isSymm_of_toQuadraticForm'_eq hG hsymm_rhs fun v ↦ by
      rw [← toQuadraticForm'_conj, LinearMap.toMatrix'_mulVec, Matrix.toQuadraticForm'_diagonal]
      exact (e.map_app v).symm
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate G.toQuadraticForm' hnd
  rw [Module.finrank_fin_fun] at hsum
  have hle : sigNeg G.toQuadraticForm' ≤ n := by omega
  have hprod : (∏ i : Fin n, d i) = (-1 : ℝ) ^ sigNeg G.toQuadraticForm' := by
    have hfilter : (Finset.univ.filter fun i : Fin n ↦ i.val < sigNeg G.toQuadraticForm').card =
        sigNeg G.toQuadraticForm' := by
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < sigNeg G.toQuadraticForm').image
          Fin.val = Finset.range (sigNeg G.toQuadraticForm') := by
        ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        exact ⟨fun ⟨i, hi, hm⟩ ↦ hm ▸ hi, fun hm ↦ ⟨⟨m, lt_of_lt_of_le hm hle⟩, hm, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
    simp only [d, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hfilter]
  refine ⟨P.det ^ 2, sq_pos_of_ne_zero hP_ne, ?_⟩
  rw [congr_arg Matrix.det hmat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, hprod]; ring

/-- Determinant of `unicornReducedMetric ϕ y` on `unicornSmoothDomain ϕ`. -/
theorem det_unicornReducedMetric (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    (unicornReducedMetric ϕ y).det =
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ).det := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨_, hϕy, hD⟩
  set ε := Real.sign (ϕ (spatialVec y))
  let P : Matrix (Fin 4) (Fin 4) ℝ :=
    LinearMap.toMatrix' (reducedCongruenceEquiv ϕ y hy).toLinearMap
  let N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) ν)
      (fun i ↦ Fin.cases 0 (fun j ↦ ε * spatialQuadMatrix ϕ i j) ν) μ
  have hN00 : N 0 0 = 1 := rfl
  have hN0s : ∀ j : Fin 3, N 0 j.succ = 0 := fun _ ↦ rfl
  have hNs0 : ∀ i : Fin 3, N i.succ 0 = 0 := fun _ ↦ rfl
  have hNss : ∀ i j : Fin 3, N i.succ j.succ = ε * spatialQuadMatrix ϕ i j := fun _ _ ↦ rfl
  have hN_symm : N.IsSymm := by
    ext μ ν
    refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;>
      try (simp [hN0s, hNs0]; done)
    simp only [Matrix.transpose_apply, hNss]
    rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j]
  have hPNP_symm : (Pᵀ * N * P).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      hN_symm.eq, Matrix.mul_assoc]
  have hN_quad : ∀ w : Fin 4 → ℝ, N.toQuadraticForm' w = unicornNullForm (ε • ϕ) w := fun w ↦ by
    rw [Matrix.toQuadraticForm'_apply, unicornNullForm_apply, smul_apply, smul_eq_mul,
      quad_eq_sum_spatialQuadMatrix ϕ (fun i ↦ w i.succ)]
    simp only [dotProduct, mulVec, Fin.sum_univ_succ, hN00, hN0s, hNs0, hNss, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have hf1' : (Fin.succ (0 : Fin 1) : Fin 2) = 1 := rfl
    have hf1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
    have hf2 : (Fin.succ (1 : Fin 2) : Fin 3) = 2 := rfl
    simp only [hf1', hf1, hf2]; ring
  have hmat_eq : unicornReducedMetric ϕ y = Pᵀ * N * P :=
    eq_of_isSymm_of_toQuadraticForm'_eq (isSymm_unicornReducedMetric ϕ y) hPNP_symm fun v ↦ by
      rw [← toQuadraticForm'_conj, LinearMap.toMatrix'_mulVec, hN_quad]
      exact (unicornNullForm_reducedCongruenceEquiv ϕ hy v).symm
  have hP_det : P.det = 1 := by
    set s := unicornSignedRoot ϕ y; set D := unicornDenom ϕ y
    set u := unicornSpatialGrad ϕ y; set r := Real.sqrt (|y 0| ^ 2 + s ^ 2)
    have hs_ne : s ≠ 0 := unicornSignedRoot_ne_zero hϕy
    have hr_ne : r ≠ 0 :=
      (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hs_ne))).ne'
    have hP00 : P 0 0 = D / r := by simp [P, LinearMap.toMatrix'_apply, D, r, s]
    have hP0s : ∀ j : Fin 3, P 0 j.succ = 0 := fun j ↦ by
      simp [P, LinearMap.toMatrix'_apply, Fin.succ_ne_zero]
    have hPss : ∀ i j : Fin 3,
        P i.succ j.succ = (if i = j then 1 else 0) + ((r / D - 1) / s) * y i.succ * u j := by
      intro i j
      have hξj : ∑ k : Fin 3, u k * (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) k.succ = u j := by
        have hfun : ∀ k : Fin 3,
            u k * (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) k.succ = if k = j then u k else 0 :=
          fun k ↦ by split_ifs with h <;> simp [h, Fin.succ_inj]
        simp [hfun]
      have hij : (Pi.single j.succ (1 : ℝ) : Fin 4 → ℝ) i.succ = if i = j then 1 else 0 := by
        split_ifs with h <;> simp [h, Fin.succ_inj]
      change reducedCongruenceEquiv ϕ y hy (Pi.single j.succ 1) i.succ = _
      rw [reducedCongruenceEquiv_succ]; dsimp only
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm 1, hξj, hij]
      dsimp only [s, D, u, r] at hD hs_ne ⊢
      field_simp [hD, hs_ne]; ring
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hP0s, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, hP00]
    have hdet3 : (P.submatrix Fin.succ Fin.succ).det = 1 + ((r / D - 1) / s) *
        (u 0 * y (Fin.succ 0) + u 1 * y (Fin.succ 1) + u 2 * y (Fin.succ 2)) := by
      rw [Matrix.det_fin_three]; simp only [Matrix.submatrix_apply, hPss]
      have h10 : ((1 : Fin 3) = 0) = False := by decide
      have h01 : ((0 : Fin 3) = 1) = False := by decide
      have h20 : ((2 : Fin 3) = 0) = False := by decide
      have h02 : ((0 : Fin 3) = 2) = False := by decide
      have h21 : ((2 : Fin 3) = 1) = False := by decide
      have h12 : ((1 : Fin 3) = 2) = False := by decide
      simp only [Fin.isValue, h10, h01, h20, h02, h21, h12, ↓reduceIte]; ring
    have hsum_y := sum_unicornSpatialGrad_mul_spatial hϕy
    simp only [Fin.sum_univ_three] at hsum_y
    rw [hdet3, hsum_y]; field_simp [hD, hr_ne, hs_ne]; ring
  have hN_det : N.det = ε * (spatialQuadMatrix ϕ).det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have hsub : N.submatrix Fin.succ Fin.succ = ε • spatialQuadMatrix ϕ := by
      ext i j; exact hNss i j
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hN0s, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, hN00, hsub, Matrix.det_smul, Fintype.card_fin]
    linear_combination ε * (spatialQuadMatrix ϕ).det * sign_sq_of_ne hϕy
  rw [hmat_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hP_det, hN_det]; ring

/-- General coordinate-free determinant formula for `fundamentalMatrix` on
`unicornSmoothDomain ϕ`. -/
theorem det_fundamentalMatrix_modifiedUnicornMetric (f : ℝ → ℝ)
    (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (x : EuclideanSpace ℝ (Fin 4))
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ unicornSmoothDomain ϕ) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det =
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ).det * f (x 0) ^ 8 *
        Real.exp (8 * |y 0| / unicornDenom ϕ y) := by
  rw [fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Matrix.det_smul, Fintype.card_fin,
    det_unicornReducedMetric ϕ hy, mul_pow, ← Real.exp_nat_mul]
  rw [show ((4 : ℕ) : ℝ) * (2 * |y 0| / unicornDenom ϕ y) = 8 * |y 0| / unicornDenom ϕ y by
    norm_num; ring]
  ring

/-- `spatialQuadMatrix (weightedSumSquares ℝ ε)` equals `Matrix.diagonal ε`. -/
theorem spatialQuadMatrix_weightedSumSquares (ε : Fin 3 → ℝ) :
    spatialQuadMatrix (QuadraticMap.weightedSumSquares ℝ ε) = Matrix.diagonal ε := by
  ext i j
  rw [spatialQuadMatrix_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  simp only [QuadraticMap.weightedSumSquares_apply, Pi.add_apply, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring
  · rw [Matrix.diagonal_apply_ne _ hij]
    fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three]

/-- Determinant of `spatialQuadMatrix (weightedSumSquares ℝ ε)`. -/
theorem det_spatialQuadMatrix_weightedSumSquares (ε : Fin 3 → ℝ) :
    (spatialQuadMatrix (QuadraticMap.weightedSumSquares ℝ ε)).det = ε 0 * ε 1 * ε 2 := by
  rw [spatialQuadMatrix_weightedSumSquares, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Diagonal determinant formula for `fundamentalMatrix` with `ϕ = weightedSumSquares ℝ ε`. -/
theorem det_fundamentalMatrix_weightedSumSquares (f : ℝ → ℝ) (ε : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain (QuadraticMap.weightedSumSquares ℝ ε)) :
    (FinslerGeometry.fundamentalMatrix
        (modifiedUnicornMetric f (QuadraticMap.weightedSumSquares ℝ ε) x) y).det =
      Real.sign (QuadraticMap.weightedSumSquares ℝ ε (spatialVec y)) *
        ε 0 * ε 1 * ε 2 * f (x 0) ^ 8 *
        Real.exp (8 * |y 0| / unicornDenom (QuadraticMap.weightedSumSquares ℝ ε) y) := by
  rw [det_fundamentalMatrix_modifiedUnicornMetric f _ x hy,
    det_spatialQuadMatrix_weightedSumSquares]; ring

private lemma exists_pos_mul_det_spatialQuadMatrix {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    (hϕ : ϕ.Nondegenerate) :
    ∃ c : ℝ, 0 < c ∧ (spatialQuadMatrix ϕ).det = c * (-1 : ℝ) ^ sigNeg ϕ := by
  have hQ : (spatialQuadMatrix ϕ).toQuadraticForm' = ϕ := by
    ext v; rw [Matrix.toQuadraticForm'_apply, ← quad_eq_dotProduct_spatialQuadMatrix]
  simpa only [hQ] using
    exists_pos_mul_neg_one_pow_sigNeg (isSymm_spatialQuadMatrix ϕ) (by rwa [hQ])

private lemma f_pow_eight_mul_exp_pos {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) :
    0 < f (x 0) ^ 8 * Real.exp (8 * |y 0| / unicornDenom ϕ y) :=
  mul_pos (by have h := pow_pos (sq_pos_of_ne_zero hf) 4; ring_nf at h ⊢; exact h)
    (Real.exp_pos _)

/-- When `ϕ` is positive definite, `f(x^0) ≠ 0`, and `y ∈ unicornSmoothDomain ϕ`, `0 < det g`. -/
theorem det_fundamentalMatrix_pos_of_posDef {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hpos : ϕ.PosDef) :
    0 < (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det :=
  (posDef_fundamentalMatrix_of_posDef hf hy hpos).det_pos

/-- When `ϕ` is negative definite (`(-ϕ).PosDef`), `f(x^0) ≠ 0`, and `y ∈ unicornSmoothDomain ϕ`,
`0 < det g`. -/
theorem det_fundamentalMatrix_pos_of_negDef {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf : f (x 0) ≠ 0) (hy : y ∈ unicornSmoothDomain ϕ)
    (hneg : (-ϕ).PosDef) :
    0 < (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det :=
  (posDef_fundamentalMatrix_of_negDef hf hy hneg).det_pos

/-- For spatial signature `(+, +, -)` and `0 < ϕ(spatialVec y)`, `det g < 0`. -/
theorem det_fundamentalMatrix_neg_of_sig_two_one_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1)
    (hy : y ∈ unicornSmoothDomain ϕ) (hsp : 0 < ϕ (spatialVec y)) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det < 0 := by
  obtain ⟨c, hc, hdet⟩ := exists_pos_mul_det_spatialQuadMatrix hϕ
  rw [hsig.2, pow_one] at hdet
  rw [det_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Real.sign_of_pos hsp, one_mul,
    mul_assoc, hdet]
  exact mul_neg_of_neg_of_pos (by linarith) (f_pow_eight_mul_exp_pos hf)

/-- For spatial signature `(+, +, -)` and `ϕ(spatialVec y) < 0`, `0 < det g`. -/
theorem det_fundamentalMatrix_pos_of_sig_two_one_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 2 ∧ sigNeg ϕ = 1)
    (hy : y ∈ unicornSmoothDomain ϕ) (htm : ϕ (spatialVec y) < 0) :
    0 < (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det := by
  obtain ⟨c, hc, hdet⟩ := exists_pos_mul_det_spatialQuadMatrix hϕ
  rw [hsig.2, pow_one] at hdet
  rw [det_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Real.sign_of_neg htm, mul_assoc, hdet]
  exact mul_pos (by linarith) (f_pow_eight_mul_exp_pos hf)

/-- For spatial signature `(-, -, +)` and `ϕ(spatialVec y) < 0`, `det g < 0`. -/
theorem det_fundamentalMatrix_neg_of_sig_one_two_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 1 ∧ sigNeg ϕ = 2)
    (hy : y ∈ unicornSmoothDomain ϕ) (hsp : ϕ (spatialVec y) < 0) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det < 0 := by
  obtain ⟨c, hc, hdet⟩ := exists_pos_mul_det_spatialQuadMatrix hϕ
  rw [hsig.2] at hdet; norm_num at hdet
  rw [det_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Real.sign_of_neg hsp, mul_assoc, hdet]
  exact mul_neg_of_neg_of_pos (by linarith) (f_pow_eight_mul_exp_pos hf)

/-- For spatial signature `(-, -, +)` and `0 < ϕ(spatialVec y)`, `0 < det g`. -/
theorem det_fundamentalMatrix_pos_of_sig_one_two_timelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hsig : sigPos ϕ = 1 ∧ sigNeg ϕ = 2)
    (hy : y ∈ unicornSmoothDomain ϕ) (htm : 0 < ϕ (spatialVec y)) :
    0 < (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det := by
  obtain ⟨c, hc, hdet⟩ := exists_pos_mul_det_spatialQuadMatrix hϕ
  rw [hsig.2] at hdet; norm_num at hdet
  rw [det_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, Real.sign_of_pos htm, one_mul,
    mul_assoc, hdet]
  exact mul_pos hc (f_pow_eight_mul_exp_pos hf)

/-- A 4D modified unicorn fundamental tensor (`ϕ` nondegenerate, `f(x^0) ≠ 0`,
`y ∈ unicornSmoothDomain ϕ`) has `det g < 0` if and only if `fundamentalQuadForm` has Lorentzian
signature `(3, 1)` or `(1, 3)`. -/
theorem det_fundamentalMatrix_neg_iff_lorentzian_sig {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det < 0 ↔
      (sigPos (fundamentalQuadForm f ϕ x y) = 3 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 1) ∨
        (sigPos (fundamentalQuadForm f ϕ x y) = 1 ∧ sigNeg (fundamentalQuadForm f ϕ x y) = 3) := by
  have hnd := (nondegenerate_fundamentalQuadForm ϕ hf hy).mpr hϕ
  obtain ⟨c, hc, hdet⟩ := exists_pos_mul_neg_one_pow_sigNeg
    (isSymm_fundamentalMatrix_modifiedUnicornMetric f ϕ x hy)
    (fundamentalQuadForm_def f ϕ x y ▸ hnd)
  rw [← fundamentalQuadForm_def] at hdet
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate _ hnd
  rw [Module.finrank_fin_fun] at hsum
  set p := sigPos (fundamentalQuadForm f ϕ x y); set q := sigNeg (fundamentalQuadForm f ϕ x y)
  have hcases : (p = 4 ∧ q = 0) ∨ (p = 3 ∧ q = 1) ∨ (p = 2 ∧ q = 2) ∨
      (p = 1 ∧ q = 3) ∨ (p = 0 ∧ q = 4) := by omega
  rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
  · simp [hp, hq, hdet, not_lt.mpr hc.le]
  · simp [hp, hq, hdet, hc]
  · simp [hp, hq, hdet, hc.le]
  · have hneg : c * (-1 : ℝ) ^ 3 < 0 := by nlinarith
    simp [hp, hq, hdet, hneg]
  · have hnn : ¬ c * (-1 : ℝ) ^ 4 < 0 := by
      rw [show (-1 : ℝ) ^ 4 = 1 by norm_num, mul_one]; exact not_lt.mpr hc.le
    simp [hp, hq, hdet, hnn]

/-- For `ϕ` nondegenerate, `f(x^0) ≠ 0`, and `y ∈ unicornSmoothDomain ϕ`, `det g < 0` holds if and
only if `IsLorentzianSpatialForm ϕ` and `spatialVec y ∈ lorentzianSpacelikeSet ϕ`. -/
theorem det_fundamentalMatrix_neg_iff_isLorentzianSpatialForm_and_spacelike {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    (FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y).det < 0 ↔
      IsLorentzianSpatialForm ϕ ∧ spatialVec y ∈ lorentzianSpacelikeSet ϕ := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate ϕ hϕ
  rw [Module.finrank_fin_fun] at hsum
  have hcases : (sigPos ϕ = 3 ∧ sigNeg ϕ = 0) ∨ (sigPos ϕ = 2 ∧ sigNeg ϕ = 1) ∨
      (sigPos ϕ = 1 ∧ sigNeg ϕ = 2) ∨ (sigPos ϕ = 0 ∧ sigNeg ϕ = 3) := by omega
  rcases hcases with ⟨hp, hn⟩ | hsig | hsig | ⟨hp, hn⟩
  · have hd := det_fundamentalMatrix_pos_of_posDef hf hy
      ((posDef_iff_nondegenerate_and_sigPos_eq_three_and_sigNeg_eq_zero ϕ).mpr ⟨hϕ, hp, hn⟩)
    simp [isLorentzianSpatialForm_iff, hp, hn, not_lt.mpr hd.le]
  · rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
    · have hd := det_fundamentalMatrix_pos_of_sig_two_one_timelike hf hϕ hsig hy hneg
      simp [isLorentzianSpatialForm_iff, mem_lorentzianSpacelikeSet_iff, hϕ, hsig.1, hsig.2,
        not_lt.mpr hneg.le, not_lt.mpr hd.le]
    · exact absurd hzero hϕy
    · have hd := det_fundamentalMatrix_neg_of_sig_two_one_spacelike hf hϕ hsig hy hpos
      simp [isLorentzianSpatialForm_iff, mem_lorentzianSpacelikeSet_iff, hϕ, hsig.1, hsig.2,
        hpos, hd]
  · rcases lt_trichotomy (ϕ (spatialVec y)) 0 with hneg | hzero | hpos
    · have hd := det_fundamentalMatrix_neg_of_sig_one_two_spacelike hf hϕ hsig hy hneg
      simp [isLorentzianSpatialForm_iff, mem_lorentzianSpacelikeSet_iff, hϕ, hsig.1, hsig.2,
        hneg, hd]
    · exact absurd hzero hϕy
    · have hd := det_fundamentalMatrix_pos_of_sig_one_two_timelike hf hϕ hsig hy hpos
      simp [isLorentzianSpatialForm_iff, mem_lorentzianSpacelikeSet_iff, hϕ, hsig.1, hsig.2,
        not_lt.mpr hpos.le, not_lt.mpr hd.le]
  · have hd := det_fundamentalMatrix_pos_of_negDef hf hy
      ((negDef_iff_nondegenerate_and_sigPos_eq_zero_and_sigNeg_eq_three ϕ).mpr ⟨hϕ, hp, hn⟩)
    simp [isLorentzianSpatialForm_iff, hp, hn, not_lt.mpr hd.le]

end DeterminantAnalysis

/-! ### 4. Appendix A Canonical Block Evaluations (Cases 1--3) and Sign Counterexample -/

section AppendixABlocks

/-- Upper-left `2 × 2` block `M_{ab}` (`a, b ∈ {0, 1}`) of `unicornReducedMetric ϕ y`. -/
noncomputable def appendixAUpperBlock (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (unicornReducedMetric ϕ y).submatrix (Fin.castAdd 2) (Fin.castAdd 2)

/-- Definitional formula for `appendixAUpperBlock`. -/
theorem appendixAUpperBlock_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) :
    appendixAUpperBlock ϕ y =
      (unicornReducedMetric ϕ y).submatrix (Fin.castAdd 2) (Fin.castAdd 2) := by rfl

/-- Entrywise evaluation of `appendixAUpperBlock`. -/
@[simp, grind =]
theorem appendixAUpperBlock_apply (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (a b : Fin 2) :
    appendixAUpperBlock ϕ y a b = unicornReducedMetric ϕ y (Fin.castAdd 2 a) (Fin.castAdd 2 b) := by
  rfl

private lemma weightedSumSquares_aligned_block {f : ℝ → ℝ} {a₁ a₂ a₃ : ℝ}
    (ha₁ : a₁ ^ 2 = 1) {x y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain (QuadraticMap.weightedSumSquares ℝ ![a₁, a₂, a₃]))
    (hy2 : y 2 = 0) (hy3 : y 3 = 0) :
    let ϕ := QuadraticMap.weightedSumSquares ℝ ![a₁, a₂, a₃]
    FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
        (Real.exp (2 * |y 0| / (|y 0| + a₁ * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![a₁ * a₂, a₁ * a₃])) ∧
      appendixAUpperBlock ϕ y 1 1 = (y 0 ^ 2 + y 1 ^ 2) / (|y 0| + a₁ * |y 1|) ^ 2 ∧
      (appendixAUpperBlock ϕ y).PosDef ∧
      (appendixAUpperBlock ϕ y).det = 1 := by
  intro ϕ
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, hD⟩
  have hϕ_val : ϕ (spatialVec y) = a₁ * y 1 ^ 2 := by
    simp only [ϕ, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Fin.isValue,
      spatialVec_apply]
    change a₁ * (y 1 * y 1) + a₂ * (y 2 * y 2) + a₃ * (y 3 * y 3) = a₁ * y 1 ^ 2
    rw [hy2, hy3]; ring
  have hy1 : y 1 ≠ 0 := fun h0 ↦ hϕy (by rw [hϕ_val, h0]; ring)
  have ha₁_cases : a₁ = 1 ∨ a₁ = -1 := sq_eq_one_iff.mp ha₁
  have hsgn_ϕ : Real.sign (ϕ (spatialVec y)) = a₁ := by
    rw [hϕ_val]; rcases ha₁_cases with rfl | rfl
    · simp [Real.sign_of_pos (sq_pos_of_ne_zero hy1)]
    · rw [neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr (sq_pos_of_ne_zero hy1))]
  have hsqrt_ϕ : Real.sqrt |ϕ (spatialVec y)| = |y 1| := by
    have ha₁_abs : |a₁| = 1 := by rcases ha₁_cases with rfl | rfl <;> norm_num
    rw [hϕ_val, abs_mul, ha₁_abs, one_mul, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq_eq_abs]
  have hs_val : unicornSignedRoot ϕ y = a₁ * |y 1| := by
    rw [unicornSignedRoot_def, hsgn_ϕ, hsqrt_ϕ]
  have hD_val : unicornDenom ϕ y = |y 0| + a₁ * |y 1| := by
    rw [unicornDenom_eq_abs_add_unicornSignedRoot, hs_val]
  have hu0 : unicornSpatialGrad ϕ y 0 = a₁ * (y 1 / |y 1|) := by
    rw [unicornSpatialGrad_def, spatialQuadMatrix_weightedSumSquares, hsqrt_ϕ, Fin.sum_univ_three,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide),
      Matrix.diagonal_apply_ne _ (by decide)]
    change (a₁ * y 1 + 0 * y 2 + 0 * y 3) / |y 1| = a₁ * (y 1 / |y 1|); ring
  have hu0_sq : unicornSpatialGrad ϕ y 0 ^ 2 = 1 := by
    rw [hu0, mul_pow, ha₁, one_mul, div_pow, sq_abs, div_self (sq_pos_of_ne_zero hy1).ne']
  have hu1 : unicornSpatialGrad ϕ y 1 = 0 := by
    rw [unicornSpatialGrad_def, spatialQuadMatrix_weightedSumSquares, Fin.sum_univ_three,
      Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (by decide)]
    change (0 * y 1 + a₂ * y 2 + 0 * y 3) / _ = 0; rw [hy2]; ring
  have hu2 : unicornSpatialGrad ϕ y 2 = 0 := by
    rw [unicornSpatialGrad_def, spatialQuadMatrix_weightedSumSquares, Fin.sum_univ_three,
      Matrix.diagonal_apply_ne _ (by decide), Matrix.diagonal_apply_ne _ (by decide),
      Matrix.diagonal_apply_eq]
    change (0 * y 1 + 0 * y 2 + a₃ * y 3) / _ = 0; rw [hy3]; ring
  have hD_ne : |y 0| + a₁ * |y 1| ≠ 0 := hD_val ▸ hD
  have hM11 : appendixAUpperBlock ϕ y 1 1 = (y 0 ^ 2 + y 1 ^ 2) / (|y 0| + a₁ * |y 1|) ^ 2 := by
    change unicornReducedMetric ϕ y (0 : Fin 3).succ (0 : Fin 3).succ = _
    rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares, hsgn_ϕ, hs_val,
      hD_val, show Matrix.diagonal ![a₁, a₂, a₃] 0 0 = a₁ by simp, ← sq_abs (y 0),
      ← sq_abs (y 1)]
    field_simp [hD_ne]
    linear_combination ((|y 0| + a₁ * |y 1|) ^ 2 + |y 1| ^ 2) * ha₁ -
      2 * |y 0| * (a₁ * |y 1|) * hu0_sq
  have hM_det : (appendixAUpperBlock ϕ y).det = 1 := by
    rw [Matrix.det_fin_two, hM11]
    have hM00 : appendixAUpperBlock ϕ y 0 0 =
        (|y 0| ^ 2 + 4 * |y 0| * (a₁ * |y 1|) + 5 * (a₁ * |y 1|) ^ 2) /
          (|y 0| + a₁ * |y 1|) ^ 2 := by
      change unicornReducedMetric ϕ y 0 0 = _; rw [unicornReducedMetric_zero_zero, hs_val, hD_val]
    have hM01 : appendixAUpperBlock ϕ y 0 1 =
        (2 * (a₁ * |y 1|) ^ 2 * Real.sign (y 0) / (|y 0| + a₁ * |y 1|) ^ 2) *
          unicornSpatialGrad ϕ y 0 := by
      change unicornReducedMetric ϕ y 0 (0 : Fin 3).succ = _
      rw [unicornReducedMetric_zero_succ, hs_val, hD_val]
    have hM10 : appendixAUpperBlock ϕ y 1 0 = appendixAUpperBlock ϕ y 0 1 := by
      change unicornReducedMetric ϕ y (0 : Fin 3).succ 0 =
        unicornReducedMetric ϕ y 0 (0 : Fin 3).succ
      rw [unicornReducedMetric_succ_zero, unicornReducedMetric_zero_succ]
    have hy1_sq : y 1 ^ 2 = (a₁ * |y 1|) ^ 2 := by rw [mul_pow, ha₁, one_mul, sq_abs]
    rw [hM00, hM10, hM01, ← sq_abs (y 0), hy1_sq]
    have hσ_sq : Real.sign (y 0) ^ 2 = 1 := sign_sq_of_ne hy0
    field_simp [hD_ne]
    linear_combination -4 * (a₁ * |y 1|) ^ 4 * Real.sign (y 0) ^ 2 * hu0_sq -
      4 * (a₁ * |y 1|) ^ 4 * hσ_sq
  have hM_symm : (appendixAUpperBlock ϕ y).IsSymm := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [appendixAUpperBlock_apply, Matrix.IsSymm.apply (isSymm_unicornReducedMetric ϕ y)]
  have hM_pos : (appendixAUpperBlock ϕ y).PosDef := by
    refine Matrix.PosDef.of_toQuadraticForm' hM_symm fun v hv ↦ ?_
    have h00 : appendixAUpperBlock ϕ y 0 0 = unicornReducedMetric ϕ y 0 0 := rfl
    have h01 : appendixAUpperBlock ϕ y 0 1 = unicornReducedMetric ϕ y 0 1 := rfl
    have h10 : appendixAUpperBlock ϕ y 1 0 = unicornReducedMetric ϕ y 1 0 := rfl
    have h11' : appendixAUpperBlock ϕ y 1 1 = unicornReducedMetric ϕ y 1 1 := rfl
    let v4 : Fin 4 → ℝ := ![v 0, v 1, 0, 0]
    have hq_eq : (appendixAUpperBlock ϕ y).toQuadraticForm' v =
        reducedFundamentalQuadForm ϕ y v4 := by
      rw [Matrix.toQuadraticForm'_apply, reducedFundamentalQuadForm_apply]
      simp only [dotProduct, mulVec, Fin.sum_univ_four, Fin.sum_univ_two, Fin.isValue, h00, h01,
        h10, h11', v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    rw [hq_eq, reducedFundamentalQuadForm_eq_sum_squares ϕ hy v4]; dsimp only
    have hξ4 : ∑ k : Fin 3, unicornSpatialGrad ϕ y k * v4 k.succ =
        unicornSpatialGrad ϕ y 0 * v 1 := by simp [v4, Fin.sum_univ_three, hu1, hu2]
    have hw0 : (fun i : Fin 3 ↦ v4 i.succ -
        ((∑ k : Fin 3, unicornSpatialGrad ϕ y k * v4 k.succ) / unicornSignedRoot ϕ y) *
          y i.succ) = 0 := by
      ext i; rw [hξ4, hs_val]; fin_cases i
      · change v 1 - unicornSpatialGrad ϕ y 0 * v 1 / (a₁ * |y 1|) * y 1 = 0; rw [hu0]
        have habs1 : |y 1| ≠ 0 := abs_ne_zero.mpr hy1
        rcases ha₁_cases with rfl | rfl <;> field_simp [habs1] <;> rw [sq_abs] <;> ring
      · change (0 : ℝ) - _ * y 2 = 0; simp [hy2]
      · change (0 : ℝ) - _ * y 3 = 0; simp [hy3]
    rw [hw0, map_zero, add_zero, hξ4]
    set r := Real.sqrt (|y 0| ^ 2 + unicornSignedRoot ϕ y ^ 2)
    have hr_ne : r ≠ 0 := (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (unicornSignedRoot_ne_zero hϕy)))).ne'
    have hv4_0 : v4 0 = v 0 := rfl
    rw [hv4_0]
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun hv1 ↦ hv (by ext a; fin_cases a <;> simp [hv0, hv1])
      have hu0_ne : unicornSpatialGrad ϕ y 0 ≠ 0 := fun h0 ↦ by
        rw [h0] at hu0_sq; norm_num at hu0_sq
      rw [hv0]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_add, add_zero]
      exact sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hr_ne hD) (mul_ne_zero hu0_ne hv1))
    · linarith [sq_pos_of_ne_zero (mul_ne_zero (div_ne_zero hD hr_ne) hv0),
        sq_nonneg (r / unicornDenom ϕ y * (unicornSpatialGrad ϕ y 0 * v 1) +
          2 * unicornSignedRoot ϕ y ^ 2 * Real.sign (y 0) / (unicornDenom ϕ y * r) * v 0)]
  have hred_eq : unicornReducedMetric ϕ y =
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
          (Matrix.diagonal ![a₁ * a₂, a₁ * a₃])) := by
    ext μ ν
    obtain ⟨μ', rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective μ
    obtain ⟨ν', rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective ν
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply]
    rcases μ' with a | a <;> rcases ν' with b | b
    · rw [finSumFinEquiv_apply_left, finSumFinEquiv_apply_left]; rfl
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; fin_cases a <;> fin_cases b
      · change unicornReducedMetric ϕ y 0 (Fin.succ 1) = 0
        rw [unicornReducedMetric_zero_succ, hu1, mul_zero]
      · change unicornReducedMetric ϕ y 0 (Fin.succ 2) = 0
        rw [unicornReducedMetric_zero_succ, hu2, mul_zero]
      · change unicornReducedMetric ϕ y (Fin.succ 0) (Fin.succ 1) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu1]
      · change unicornReducedMetric ϕ y (Fin.succ 0) (Fin.succ 2) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu2]
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; fin_cases a <;> fin_cases b
      · change unicornReducedMetric ϕ y (Fin.succ 1) 0 = 0
        rw [unicornReducedMetric_succ_zero, hu1, mul_zero]
      · change unicornReducedMetric ϕ y (Fin.succ 1) (Fin.succ 0) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu1]
      · change unicornReducedMetric ϕ y (Fin.succ 2) 0 = 0
        rw [unicornReducedMetric_succ_zero, hu2, mul_zero]
      · change unicornReducedMetric ϕ y (Fin.succ 2) (Fin.succ 0) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu2]
    · rw [Matrix.fromBlocks_apply₂₂]; fin_cases a <;> fin_cases b
      · change unicornReducedMetric ϕ y (Fin.succ 1) (Fin.succ 1) = a₁ * a₂
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]
        simp [hsgn_ϕ, hu1]
      · change unicornReducedMetric ϕ y (Fin.succ 1) (Fin.succ 2) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu1, hu2]
      · change unicornReducedMetric ϕ y (Fin.succ 2) (Fin.succ 1) = 0
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]; simp [hu2, hu1]
      · change unicornReducedMetric ϕ y (Fin.succ 2) (Fin.succ 2) = a₁ * a₃
        rw [unicornReducedMetric_succ_succ, spatialQuadMatrix_weightedSumSquares]
        simp [hsgn_ϕ, hu2]
  refine ⟨?_, hM11, hM_pos, hM_det⟩
  rw [fundamentalMatrix_modifiedUnicornMetric f ϕ x hy, hD_val, hred_eq, mul_comm (f (x 0) ^ 2)]

/-- Canonical aligned block evaluation for Lorentzian `ϕ = ε (y^1)² + ε (y^2)² - ε (y^3)²`
(`ε² = 1`) at `y = (y^0, y^1, 0, 0) ∈ unicornSmoothDomain ϕ`. -/
theorem appendixA_case1_fundamentalMatrix (f : ℝ → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain (QuadraticMap.weightedSumSquares ℝ ![ε, ε, -ε]))
    (hy2 : y 2 = 0) (hy3 : y 3 = 0) :
    let ϕ := QuadraticMap.weightedSumSquares ℝ ![ε, ε, -ε]
    FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
        (Real.exp (2 * |y 0| / (|y 0| + ε * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![(1 : ℝ), -1])) ∧
      appendixAUpperBlock ϕ y 1 1 = (y 0 ^ 2 + y 1 ^ 2) / (|y 0| + ε * |y 1|) ^ 2 ∧
      (appendixAUpperBlock ϕ y).PosDef ∧
      (appendixAUpperBlock ϕ y).det = 1 := by
  obtain ⟨hmat, h11, hpos, hdet⟩ :=
    weightedSumSquares_aligned_block (f := f) (x := x) hε hy hy2 hy3
  have hdiag : ![ε * ε, ε * -ε] = ![(1 : ℝ), -1] := by ext k; fin_cases k <;> simp [← sq, hε]
  rw [hdiag] at hmat; exact ⟨hmat, h11, hpos, hdet⟩

/-- Canonical aligned block evaluation for Lorentzian `ϕ = -ε (y^1)² + ε (y^2)² + ε (y^3)²`
(`ε² = 1`) at `y = (y^0, y^1, 0, 0) ∈ unicornSmoothDomain ϕ`. -/
theorem appendixA_case2_fundamentalMatrix (f : ℝ → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain (QuadraticMap.weightedSumSquares ℝ ![-ε, ε, ε]))
    (hy2 : y 2 = 0) (hy3 : y 3 = 0) :
    let ϕ := QuadraticMap.weightedSumSquares ℝ ![-ε, ε, ε]
    FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
        (Real.exp (2 * |y 0| / (|y 0| - ε * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![(-1 : ℝ), -1])) ∧
      appendixAUpperBlock ϕ y 1 1 = (y 0 ^ 2 + y 1 ^ 2) / (|y 0| - ε * |y 1|) ^ 2 ∧
      (appendixAUpperBlock ϕ y).PosDef ∧
      (appendixAUpperBlock ϕ y).det = 1 := by
  obtain ⟨hmat, h11, hpos, hdet⟩ :=
    weightedSumSquares_aligned_block (f := f) (x := x) (by rw [neg_sq, hε]) hy hy2 hy3
  have hdiag : ![-ε * ε, -ε * ε] = ![(-1 : ℝ), -1] := by
    ext k; fin_cases k <;> simp [neg_mul, ← sq, hε]
  have hsub : |y 0| + -ε * |y 1| = |y 0| - ε * |y 1| := by ring
  rw [hdiag, hsub] at hmat; rw [hsub] at h11; exact ⟨hmat, h11, hpos, hdet⟩

/-- Genuine-carrier counterexample showing that at `ε = 1`, `ϕ = weightedSumSquares ℝ ![-1, 1, 1]`,
`f = 1`, `x = 0`, and `y = (2, 1, 0, 0) ∈ unicornSmoothDomain ϕ`, the printed Case 2 prefactor
`exp(2 |y^0| / (|y^0| + ε |y^1|))` differs from `exp(2 |y^0| / (|y^0| - ε |y^1|))`. -/
theorem appendixA_case2_exp_sign_counterexample :
    let ϕ := QuadraticMap.weightedSumSquares ℝ ![(-1 : ℝ), 1, 1]
    let f : ℝ → ℝ := fun _ ↦ 1
    let x : EuclideanSpace ℝ (Fin 4) := 0
    let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![(2 : ℝ), 1, 0, 0]
    IsLorentzianSpatialForm ϕ ∧
      y ∈ unicornSmoothDomain ϕ ∧
      spatialVec y ∈ lorentzianTimelikeSet ϕ ∧
      y 2 = 0 ∧ y 3 = 0 ∧
      Real.exp (2 * |y 0| / (|y 0| - 1 * |y 1|)) ≠
        Real.exp (2 * |y 0| / (|y 0| + 1 * |y 1|)) ∧
      FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y ≠
        (Real.exp (2 * |y 0| / (|y 0| + 1 * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![(-1 : ℝ), -1])) := by
  intro ϕ f x y
  have hy0 : y 0 = 2 := rfl; have hy1 : y 1 = 1 := rfl
  have hy2 : y 2 = 0 := rfl; have hy3 : y 3 = 0 := rfl
  have hϕ_val : ϕ (spatialVec y) = -1 := by
    simp only [ϕ, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three, Fin.isValue,
      spatialVec_apply]
    change (-1 : ℝ) * (y 1 * y 1) + 1 * (y 2 * y 2) + 1 * (y 3 * y 3) = -1
    rw [hy1, hy2, hy3]; norm_num
  have hnd : ϕ.Nondegenerate := QuadraticMap.nondegenerate_weightedSumSquares fun i ↦ by
    fin_cases i <;> exact (by norm_num : _ ≠ (0 : ℝ)).isUnit.isRegular
  have hp : sigPos ϕ = 2 := by
    have hset : {i : Fin 3 | 0 < (![(-1 : ℝ), 1, 1] : Fin 3 → ℝ) i} =
        (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; fin_cases i <;> norm_num
    rw [QuadraticForm.sigPos_weightedSumSquares, hset, Set.ncard_coe_finset]; decide
  have hn : sigNeg ϕ = 1 := by
    have hset : {i : Fin 3 | (![(-1 : ℝ), 1, 1] : Fin 3 → ℝ) i < 0} =
        (({0} : Finset (Fin 3)) : Set (Fin 3)) := by ext i; fin_cases i <;> norm_num
    rw [QuadraticForm.sigNeg_weightedSumSquares, hset, Set.ncard_coe_finset]; decide
  have hden : unicornDenom ϕ y = 1 := by
    rw [unicornDenom_def, hy0, hϕ_val, Real.sign_of_neg (by norm_num : (-1 : ℝ) < 0)]; norm_num
  have hy : y ∈ unicornSmoothDomain ϕ := by
    rw [mem_unicornSmoothDomain_iff, hy0, hϕ_val, hden]; norm_num
  have hexp_ne : Real.exp (2 * |y 0| / (|y 0| - 1 * |y 1|)) ≠
      Real.exp (2 * |y 0| / (|y 0| + 1 * |y 1|)) := fun heq ↦ by
    have hinj := Real.exp_injective heq; rw [hy0, hy1] at hinj; norm_num at hinj
  refine ⟨⟨hnd, Or.inl ⟨hp, hn⟩⟩, hy, ?_, hy2, hy3, hexp_ne, ?_⟩
  · rw [mem_lorentzianTimelikeSet_iff, hp, hϕ_val]; exact Or.inl ⟨rfl, by norm_num⟩
  · intro hmat_bad
    have hmat_true : FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
        (Real.exp (2 * |y 0| / (|y 0| - 1 * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![(-1 : ℝ), -1])) := by
      simpa [ϕ] using (appendixA_case2_fundamentalMatrix f (ε := 1) (by norm_num) x hy hy2 hy3).1
    rw [hmat_true] at hmat_bad
    have h22 := congr_fun (congr_fun hmat_bad 2) 2
    have hblk : (Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
          (Matrix.diagonal ![(-1 : ℝ), -1]))) 2 2 = -1 := by
      have hs2 : (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 := by decide
      rw [Matrix.reindex_apply, Matrix.submatrix_apply, hs2]; simp
    simp only [Matrix.smul_apply, smul_eq_mul, hblk, f] at h22
    exact hexp_ne (by linarith)

/-- Canonical aligned block evaluation for positive- or negative-definite
`ϕ = ε (y^1)² + ε (y^2)² + ε (y^3)²` (`ε² = 1`) at
`y = (y^0, y^1, 0, 0) ∈ unicornSmoothDomain ϕ`. -/
theorem appendixA_case3_fundamentalMatrix (f : ℝ → ℝ) {ε : ℝ} (hε : ε ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin 4)) {y : EuclideanSpace ℝ (Fin 4)}
    (hy : y ∈ unicornSmoothDomain (QuadraticMap.weightedSumSquares ℝ ![ε, ε, ε]))
    (hy2 : y 2 = 0) (hy3 : y 3 = 0) :
    let ϕ := QuadraticMap.weightedSumSquares ℝ ![ε, ε, ε]
    FinslerGeometry.fundamentalMatrix (modifiedUnicornMetric f ϕ x) y =
        (Real.exp (2 * |y 0| / (|y 0| + ε * |y 1|)) * f (x 0) ^ 2) •
          Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks (appendixAUpperBlock ϕ y) 0 0
              (Matrix.diagonal ![(1 : ℝ), 1])) ∧
      appendixAUpperBlock ϕ y 1 1 = (y 0 ^ 2 + y 1 ^ 2) / (|y 0| + ε * |y 1|) ^ 2 ∧
      (appendixAUpperBlock ϕ y).PosDef ∧
      (appendixAUpperBlock ϕ y).det = 1 := by
  obtain ⟨hmat, h11, hpos, hdet⟩ :=
    weightedSumSquares_aligned_block (f := f) (x := x) hε hy hy2 hy3
  have hdiag : ![ε * ε, ε * ε] = ![(1 : ℝ), 1] := by ext k; fin_cases k <;> simp [← sq, hε]
  rw [hdiag] at hmat; exact ⟨hmat, h11, hpos, hdet⟩

end AppendixABlocks

end Papers.arxiv_2306_00722
