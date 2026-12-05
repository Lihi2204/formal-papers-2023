module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2308_01736.VectorDerivative

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Clifford Analysis, Cauchy–Riemann Specialization, and Grade-by-Grade CCR Equations

General Clifford Analysis and the grade-by-grade Clifford–Cauchy–Riemann (CCR) system on
`CliffordAlgebra (TauCeti.realCliffordForm p q)` for C. J. Robson, *Self-Dual Maxwell Fields from
Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras* (2025) 35:7):

1. **Three-dimensional cross-product duality and Section 1.1 counterexamples**: exact relationship
   between `vecWedge` and `crossProduct` (`⨯₃`) in `Cℓ(3, 0)` (`a ∧ b = (a × b) I = -(a × b) I⁻¹`),
   together with concrete counterexamples to the unhalved / unswapped Section 1.1 formulas.
2. **Two-dimensional `Spin(2) ≅ ℂ` Cauchy–Riemann specialization and Hodge vs wave harmonicity**:
   even-subalgebra fields `u + I v` in `Cℓ(2, 0)`, exact vector-derivative formula, sharp
   Cauchy–Riemann equivalence (`u_x = v_y`, `u_y = -v_x`), equivalence between degree-`k`
   monogenic fields and Hodge-harmonic (closed and coclosed) degree-`k` fields, and strict
   inclusion into wave/Laplace-harmonic (`∂² z = 0`) degree-`k` fields on `ℝ^{p,q}` (`p + q ≥ 1`).
3. **General Clifford–Cauchy–Riemann (CCR) system and parity/duality properties**: grade-by-grade
   CCR predicate `IsCliffordCauchyRiemann`, exact equivalence
   `IsMonogenic p q z ↔ IsCliffordCauchyRiemann p q z` across all signatures `(p, q)`, even/odd
   sector decoupling, dual-partner reformulations (`f_k = g_{n - k} I⁻¹`), and concrete
   counterexamples to the printed index exclusion `i ∉ {1, n - 1}` and signless half-dual equation.

## Main declarations

- `vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar`,
  `vecWedge_three_zero_eq_neg_realDual_crossProduct`
- `spinTwoField`, `vecDeriv_spinTwoField`,
  `isMonogenic_spinTwoField_iff`
- `IsMonogenicOfGrade`, `IsHodgeHarmonicOfGrade`,
  `IsWaveHarmonicOfGrade`,
  `isMonogenicOfGrade_iff_isHodgeHarmonicOfGrade`,
  `isWaveHarmonicOfGrade_of_isMonogenicOfGrade`
- `IsCliffordCauchyRiemann`,
  `isMonogenic_iff_isCliffordCauchyRiemann`,
  `isMonogenic_iff_evenPart_and_oddPart`,
  `dualPartnerGrade`, `isCliffordCauchyRiemann_iff_dualPartner`,
  `ccr_half_dual_wedge`, `ccr_even_dim_middle_wedge`

## Source correspondence

- `CliffordMaxwell.tex`:
  - Section 1.1 (line 213): `vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar`,
    `vecWedge_three_zero_eq_neg_realDual_crossProduct`.
  - Section 1.2 (lines 232–245): `spinTwoField`, `vecDeriv_spinTwoField`,
    `isMonogenic_spinTwoField_iff`, `isMonogenicOfGrade_iff_isHodgeHarmonicOfGrade`,
    `isWaveHarmonicOfGrade_of_isMonogenicOfGrade`.
  - Section 2 (lines 298–314):
    `IsCliffordCauchyRiemann`, `isMonogenic_iff_isCliffordCauchyRiemann`,
    `vecDerivDot_gradeProj_zero_eq_zero`, `vecDerivWedge_gradeProj_top_eq_zero`.
  - Section 2.1 (lines 315–331):
    `isMonogenic_iff_evenPart_and_oddPart`, `isCliffordCauchyRiemann_iff_evenPart_and_oddPart`,
    `dualPartnerGrade`, `isCliffordCauchyRiemann_iff_dualPartner`, `ccr_half_dual_wedge`,
    `ccr_even_dim_middle_wedge`.

## Formalization Notes

- Section 1.1, lines 186, 199–200, 208–209, 213: concrete counterexamples on `Cℓ(3, 1)` and
  `Cℓ(3, 0)` are proved in `counterexample_sec1_vecDot_ne_commutator`,
  `counterexample_sec1_vecWedge_ne_commutator`, `counterexample_sec1_duality_wedge_noswap`,
  `counterexample_sec1_duality_dot_noswap`, and `counterexample_sec1_crossProduct_realDual`.
- Section 1.2, lines 239 and 243–245: line 239 prints `u_y = v_x` after
  deriving `u_y + v_x = 0` on line 235 (`counterexample_sec1_cauchy_riemann_sign`), and
  Theorem 1.1 identifies monogenic degree-`k` fields with `∂²`-harmonic forms rather than
  closed-and-coclosed (Hodge-harmonic) forms (`counterexample_thm1_1_waveHarmonic_not_monogenic`).
- Section 2, line 310 and Section 2.1, lines 325 and 329: line 310 writes `i ≠ {1, n - 1}`
  instead of `0 < i < n`
  (`counterexample_sec2_ccr_index_exclusion`), and lines 325/329 omit the minus sign in
  `∂ ∧ f_{i-1} = -(∂ ∧ g_{n-(i+1)}) I⁻¹` (`counterexample_sec2_half_dual_sign`).
-/

public section

noncomputable section

open scoped Matrix symmDiff

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Basis Non-Degeneracy, `Cℓ(3, 0)` Cross-Product Duality, and Section 1.1 Checks -/

section BasisHelpers

/-- Every orthogonal basis blade `basis (realCliffordForm p q) (Pi.basisFun ℝ _) s` is nonzero. -/
theorem basis_realCliffordForm_ne_zero (p q : ℕ) (s : Finset (Fin (p + q))) :
    basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) s ≠ 0 := by
  intro h
  have hrepr := congrArg
    (fun x ↦ (basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q)))).repr x s) h
  rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_zero, Finsupp.coe_zero,
    Pi.zero_apply] at hrepr
  exact one_ne_zero hrepr

/-- Every standard coordinate generator `stdVec p q i` is nonzero. -/
theorem stdVec_ne_zero (p q : ℕ) (i : Fin (p + q)) : stdVec p q i ≠ 0 := by
  have hb : basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) {i} = stdVec p q i := by
    rw [basis_singleton, Pi.basisFun_apply, stdVec_def]
  rw [← hb]
  exact basis_realCliffordForm_ne_zero p q {i}

/-- Distinct standard coordinate generators have nonzero product `stdVec p q i * stdVec p q j`. -/
theorem stdVec_mul_stdVec_ne_zero {p q : ℕ} {i j : Fin (p + q)} (hij : i < j) :
    stdVec p q i * stdVec p q j ≠ 0 := by
  have hb : basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) {i, j} =
      stdVec p q i * stdVec p q j := by
    rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm p q)
        (fun x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact hij),
      basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, stdVec_def, stdVec_def]
  rw [← hb]
  exact basis_realCliffordForm_ne_zero p q {i, j}

/-- Fréchet partial derivative of a coordinate projection `y ↦ y j` in direction `Pi.single i 1`. -/
theorem fderiv_coord_single {n : ℕ} (j i : Fin n) (x : Fin n → ℝ) :
    fderiv ℝ (fun y : Fin n → ℝ ↦ y j) x (Pi.single i 1) =
      (Pi.single i (1 : ℝ) : Fin n → ℝ) j := by
  let P : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
  change fderiv ℝ P x (Pi.single i 1) = (Pi.single i (1 : ℝ) : Fin n → ℝ) j
  rw [P.fderiv]
  rfl

end BasisHelpers

section CrossProductThreeZero

/-- Explicit ordered product formula for the canonical pseudoscalar `I = e₀ e₁ e₂` in `Cℓ(3, 0)`. -/
theorem realPseudoscalar_three_zero_eq_mul :
    realPseudoscalar 3 0 = stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2 := by
  have huniv : (Finset.univ : Finset (Fin (3 + 0))) = {0, 1, 2} := by decide
  rw [realPseudoscalar_def, huniv,
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 0) (by decide),
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 0) (by decide),
    basis_singleton]
  simp only [Pi.basisFun_apply, ← stdVec_def, mul_assoc]

/-- In `Cℓ(3, 0)`, the pseudoscalar satisfies `I² = -1`. -/
theorem realPseudoscalar_three_zero_sq :
    realPseudoscalar 3 0 * realPseudoscalar 3 0 = -1 := by
  have hexp : ((3 + 0).choose 2 + 0) = 3 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- In `Cℓ(3, 0)`, the inverse pseudoscalar satisfies `I⁻¹ = -I`. -/
theorem realPseudoscalarInv_three_zero :
    realPseudoscalarInv 3 0 = -realPseudoscalar 3 0 := by
  have hexp : ((3 + 0).choose 2 + 0) = 3 := by decide
  rw [realPseudoscalarInv_eq_smul, hexp]
  norm_num

private lemma stdVec_three_zero_sq (i : Fin (3 + 0)) :
    stdVec 3 0 i * stdVec 3 0 i = 1 := by
  rw [stdVec_sq, realCliffordWeight_of_lt (by omega), map_one]

/-- **Sharp three-dimensional cross-product duality in `Cℓ(3, 0)`**: for all `a, b : Fin 3 → ℝ`,
`a ∧ b = (a × b) * I` (where `I = e₀ e₁ e₂` satisfies `I² = -1`). -/
theorem vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar (a b : Fin 3 → ℝ) :
    vecWedge (realCliffordForm 3 0) a (ι (realCliffordForm 3 0) b) =
      ι (realCliffordForm 3 0) (a ⨯₃ b) * realPseudoscalar 3 0 := by
  let b3 := Pi.basisFun ℝ (Fin 3)
  conv_lhs => rw [← b3.sum_repr a, ← b3.sum_repr b]
  conv_rhs => rw [← b3.sum_repr a, ← b3.sum_repr b]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul,
    smul_mul_assoc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  simp only [b3, Pi.basisFun_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have hcross : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = 0 := cross_self _
    rw [hcross, map_zero, zero_mul]
    have hcomm := vecWedge_ι_eq_half_commutator (Q := realCliffordForm 3 0)
      (Pi.single 0 1) (Pi.single 0 1)
    rw [sub_self, smul_zero] at hcomm
    exact hcomm
  · have hcross : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    have h20 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 0) (by decide)
    have h21 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 1) (by decide)
    calc stdVec 3 0 0 * stdVec 3 0 1
        = stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 2) * stdVec 3 0 2 := by
          simp only [mul_assoc, stdVec_three_zero_sq, mul_one]
      _ = stdVec 3 0 0 * (-(stdVec 3 0 2 * stdVec 3 0 1)) * stdVec 3 0 2 := by
          rw [h21, neg_neg]
      _ = -(stdVec 3 0 0 * stdVec 3 0 2) * stdVec 3 0 1 * stdVec 3 0 2 := by
          simp only [mul_neg, neg_mul, mul_assoc]
      _ = stdVec 3 0 2 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          simp only [← h20, mul_assoc]
  · have hcross : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = -Pi.single 1 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, map_neg, neg_mul,
      vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    have h10 := stdVec_mul_swap (p := 3) (q := 0) (i := 1) (j := 0) (by decide)
    calc stdVec 3 0 0 * stdVec 3 0 2
        = (stdVec 3 0 0 * stdVec 3 0 1) * stdVec 3 0 1 * stdVec 3 0 2 := by
          simp only [mul_assoc, stdVec_three_zero_sq, mul_one]
      _ = (-(stdVec 3 0 1 * stdVec 3 0 0)) * stdVec 3 0 1 * stdVec 3 0 2 := by
          rw [h10, neg_neg]
      _ = -(stdVec 3 0 1 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2)) := by
          simp only [neg_mul, mul_assoc]
  · have hcross : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = -Pi.single 2 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, map_neg, neg_mul,
      vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    have h10 := stdVec_mul_swap (p := 3) (q := 0) (i := 1) (j := 0) (by decide)
    have h20 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 0) (by decide)
    have h21 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 1) (by decide)
    calc stdVec 3 0 1 * stdVec 3 0 0
        = -(stdVec 3 0 0 * stdVec 3 0 1 * (stdVec 3 0 2 * stdVec 3 0 2)) := by
          rw [stdVec_three_zero_sq, mul_one, ← h10]
      _ = -(stdVec 3 0 2 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2)) := by
          congr 1
          calc stdVec 3 0 0 * stdVec 3 0 1 * (stdVec 3 0 2 * stdVec 3 0 2)
              = stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 2) * stdVec 3 0 2 := by
                simp only [mul_assoc]
            _ = stdVec 3 0 0 * (-(stdVec 3 0 2 * stdVec 3 0 1)) * stdVec 3 0 2 := by
                rw [h21, neg_neg]
            _ = -(stdVec 3 0 0 * stdVec 3 0 2) * stdVec 3 0 1 * stdVec 3 0 2 := by
                simp only [mul_neg, neg_mul, mul_assoc]
            _ = stdVec 3 0 2 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
                simp only [← h20, mul_assoc]
  · have hcross : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = 0 := cross_self _
    rw [hcross, map_zero, zero_mul]
    have hcomm := vecWedge_ι_eq_half_commutator (Q := realCliffordForm 3 0)
      (Pi.single 1 1) (Pi.single 1 1)
    rw [sub_self, smul_zero] at hcomm
    exact hcomm
  · have hcross : (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = Pi.single 0 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    calc stdVec 3 0 1 * stdVec 3 0 2
        = (stdVec 3 0 0 * stdVec 3 0 0) * (stdVec 3 0 1 * stdVec 3 0 2) := by
          rw [stdVec_three_zero_sq, one_mul]
      _ = stdVec 3 0 0 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          simp only [mul_assoc]
  · have hcross : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = Pi.single 1 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    have h20 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 0) (by decide)
    have h10 := stdVec_mul_swap (p := 3) (q := 0) (i := 1) (j := 0) (by decide)
    calc stdVec 3 0 2 * stdVec 3 0 0
        = -(stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 1) * stdVec 3 0 2) := by
          rw [stdVec_three_zero_sq, mul_one, ← h20]
      _ = stdVec 3 0 1 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
          calc -(stdVec 3 0 0 * (stdVec 3 0 1 * stdVec 3 0 1) * stdVec 3 0 2)
              = -((stdVec 3 0 0 * stdVec 3 0 1) * stdVec 3 0 1 * stdVec 3 0 2) := by
                simp only [mul_assoc]
            _ = -((-(stdVec 3 0 1 * stdVec 3 0 0)) * stdVec 3 0 1 * stdVec 3 0 2) := by
                rw [h10, neg_neg]
            _ = stdVec 3 0 1 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2) := by
                simp only [neg_mul, neg_neg, mul_assoc]
  · have hcross : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = -Pi.single 0 1 := by
      ext k; fin_cases k <;> simp [cross_apply]
    rw [hcross, map_neg, neg_mul,
      vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      realPseudoscalar_three_zero_eq_mul, ← stdVec_def 3 0 0, ← stdVec_def 3 0 1,
      ← stdVec_def 3 0 2]
    have h21 := stdVec_mul_swap (p := 3) (q := 0) (i := 2) (j := 1) (by decide)
    calc stdVec 3 0 2 * stdVec 3 0 1
        = -((stdVec 3 0 0 * stdVec 3 0 0) * (stdVec 3 0 1 * stdVec 3 0 2)) := by
          rw [stdVec_three_zero_sq, one_mul, ← h21]
      _ = -(stdVec 3 0 0 * (stdVec 3 0 0 * stdVec 3 0 1 * stdVec 3 0 2)) := by
          simp only [mul_assoc]
  · have hcross : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = 0 := cross_self _
    rw [hcross, map_zero, zero_mul]
    have hcomm := vecWedge_ι_eq_half_commutator (Q := realCliffordForm 3 0)
      (Pi.single 2 1) (Pi.single 2 1)
    rw [sub_self, smul_zero] at hcomm
    exact hcomm

/-- **Right-inverse duality form of the 3D cross product**: in `Cℓ(3, 0)` where `I⁻¹ = -I`,
`a ∧ b = -((a × b) * I⁻¹) = -realDual 3 0 (ι (a × b))`. -/
theorem vecWedge_three_zero_eq_neg_realDual_crossProduct (a b : Fin 3 → ℝ) :
    vecWedge (realCliffordForm 3 0) a (ι (realCliffordForm 3 0) b) =
      -realDual 3 0 (ι (realCliffordForm 3 0) (a ⨯₃ b)) := by
  rw [vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar, realDual_apply,
    realPseudoscalarInv_three_zero, mul_neg, neg_neg]

/-- Counterexample in `Cℓ(3, 1)` showing `a · b ≠ a b - b a` for `a = b = e₀`. -/
theorem counterexample_sec1_vecDot_ne_commutator :
    vecDot (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 0) ≠
      stdVec 3 1 0 * stdVec 3 1 0 - stdVec 3 1 0 * stdVec 3 1 0 := by
  rw [sub_self, stdVec_def, vecDot_ι, QuadraticMap.associated_eq_self_apply,
    realCliffordForm_apply_single, realCliffordWeight_of_lt (by decide), one_pow, mul_one,
    map_one, ← basis_empty (Q := realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))]
  exact basis_realCliffordForm_ne_zero 3 1 ∅

/-- Counterexample in `Cℓ(3, 1)` showing `a ∧ b ≠ a b - b a` (missing factor `1/2`) for
`a = e₀, b = e₁`. -/
theorem counterexample_sec1_vecWedge_ne_commutator :
    vecWedge (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 1) ≠
      stdVec 3 1 0 * stdVec 3 1 1 - stdVec 3 1 1 * stdVec 3 1 0 := by
  have hswap := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
  have hwedge : vecWedge (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 1) =
      stdVec 3 1 0 * stdVec 3 1 1 := by
    rw [stdVec_def, vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      ← stdVec_def, ← stdVec_def]
  rw [hwedge, hswap, sub_neg_eq_add]
  intro h
  have hzero : stdVec 3 1 0 * stdVec 3 1 1 = 0 :=
    add_left_cancel (h.symm.trans (add_zero _).symm)
  exact stdVec_mul_stdVec_ne_zero (by decide) hzero

/-- Counterexample in `Cℓ(3, 1)` showing `a ∧ (B I⁻¹) ≠ (a ∧ B) I⁻¹` (duality must swap `∧` and
`·`) for `a = e₀` and `B = 1`. -/
theorem counterexample_sec1_duality_wedge_noswap :
    vecWedge (realCliffordForm 3 1) (Pi.single 0 1) (realDual 3 1 1) ≠
      realDual 3 1 (vecWedge (realCliffordForm 3 1) (Pi.single 0 1) 1) := by
  rw [vecWedge_realDual, ← map_one (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))),
    vecDot_algebraMap, map_zero, vecWedge_algebraMap, one_smul, ← stdVec_def]
  intro h
  exact stdVec_ne_zero 3 1 0 ((realDual 3 1).injective (by simpa using h.symm))

/-- Counterexample in `Cℓ(3, 1)` showing `a · (B I⁻¹) ≠ (a · B) I⁻¹` for `a = B = e₀`. -/
theorem counterexample_sec1_duality_dot_noswap :
    vecDot (realCliffordForm 3 1) (Pi.single 0 1) (realDual 3 1 (stdVec 3 1 0)) ≠
      realDual 3 1 (vecDot (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 0)) := by
  rw [vecDot_realDual]
  have hwedge : vecWedge (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 0) = 0 := by
    have hc := vecWedge_ι_eq_half_commutator (Q := realCliffordForm 3 1)
      (Pi.single 0 1) (Pi.single 0 1)
    rw [sub_self, smul_zero] at hc
    simpa [stdVec_def] using hc
  have hdot : vecDot (realCliffordForm 3 1) (Pi.single 0 1) (stdVec 3 1 0) = 1 := by
    rw [stdVec_def, vecDot_ι, QuadraticMap.associated_eq_self_apply,
      realCliffordForm_apply_single, realCliffordWeight_of_lt (by decide), one_pow, mul_one,
      map_one]
  rw [hwedge, map_zero, hdot]
  intro h
  have h1 : (1 : CliffordAlgebra (realCliffordForm 3 1)) = 0 :=
    (realDual 3 1).injective (by simpa using h.symm)
  rw [← basis_empty (Q := realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))] at h1
  exact basis_realCliffordForm_ne_zero 3 1 ∅ h1

/-- Counterexample in `Cℓ(3, 0)` showing `a ∧ b ≠ (a × b) * I⁻¹` for `a = e₀, b = e₁` because
`I² = -1` gives `I⁻¹ = -I`. -/
theorem counterexample_sec1_crossProduct_realDual :
    vecWedge (realCliffordForm 3 0) (Pi.single 0 1) (stdVec 3 0 1) ≠
      realDual 3 0 (ι (realCliffordForm 3 0)
        ((Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1)) := by
  have hneg := vecWedge_three_zero_eq_neg_realDual_crossProduct
    (Pi.single 0 1) (Pi.single 1 1)
  rw [← stdVec_def 3 0 1] at hneg
  have hne : vecWedge (realCliffordForm 3 0) (Pi.single 0 1) (stdVec 3 0 1) ≠ 0 := by
    rw [stdVec_def, vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
      ← stdVec_def, ← stdVec_def]
    exact stdVec_mul_stdVec_ne_zero (by decide)
  intro heq
  rw [← heq] at hneg
  have h2 : (2 : ℝ) • vecWedge (realCliffordForm 3 0) (Pi.single 0 1) (stdVec 3 0 1) = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hneg
  exact hne ((isUnit_of_invertible (2 : ℝ)).smul_eq_zero.mp h2)

end CrossProductThreeZero

/-! ### 2. `Spin(2) ≅ ℂ` Cauchy–Riemann Specialization and Theorem 1.1 (Hodge vs Wave Harmonic) -/

section SpinTwoCauchyRiemann

/-- Explicit ordered product formula `I = e₀ e₁` for the pseudoscalar in `Cℓ(2, 0)`. -/
theorem realPseudoscalar_two_zero_eq_mul :
    realPseudoscalar 2 0 = stdVec 2 0 0 * stdVec 2 0 1 := by
  have huniv : (Finset.univ : Finset (Fin (2 + 0))) = {0, 1} := by decide
  rw [realPseudoscalar_def, huniv,
    basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 2 0) (by decide),
    basis_singleton, Pi.basisFun_apply, Pi.basisFun_apply, stdVec_def, stdVec_def]

/-- In `Cℓ(2, 0)`, the bivector pseudoscalar satisfies `I² = -1`. -/
theorem realPseudoscalar_two_zero_sq :
    realPseudoscalar 2 0 * realPseudoscalar 2 0 = -1 := by
  have hexp : ((2 + 0).choose 2 + 0) = 1 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- Generic `Spin(2)`-valued field `u(x) + v(x) • I` in `Cℓ(2, 0)`. -/
def spinTwoField (u v : (Fin (2 + 0) → ℝ) → ℝ) (x : Fin (2 + 0) → ℝ) :
    CliffordAlgebra (realCliffordForm 2 0) :=
  algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 0)) (u x) + v x • realPseudoscalar 2 0

/-- Defining formula for `spinTwoField`. -/
theorem spinTwoField_def (u v : (Fin (2 + 0) → ℝ) → ℝ) (x : Fin (2 + 0) → ℝ) :
    spinTwoField u v x =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 0)) (u x) +
        v x • realPseudoscalar 2 0 := by rfl

/-- `spinTwoField u v` takes values in the even subalgebra `evenOdd (realCliffordForm 2 0) 0`. -/
theorem spinTwoField_mem_evenOdd_zero (u v : (Fin (2 + 0) → ℝ) → ℝ) (x : Fin (2 + 0) → ℝ) :
    spinTwoField u v x ∈ evenOdd (realCliffordForm 2 0) 0 := by
  refine add_mem
    (gradeSubmodule_le_evenOdd_zero (by decide) (algebraMap_mem_gradeSubmodule_zero (u x))) ?_
  refine Submodule.smul_mem _ _ (gradeSubmodule_le_evenOdd_zero (k := 2) (by decide) ?_)
  have hcard : (Finset.univ : Finset (Fin (2 + 0))).card = 2 := by decide
  simpa [realPseudoscalar_def, hcard] using
    basis_mem_gradeSubmodule (Q := realCliffordForm 2 0)
      (b := Pi.basisFun ℝ (Fin (2 + 0))) Finset.univ

private lemma repr_empty_spinTwoField (u v : (Fin (2 + 0) → ℝ) → ℝ) (x : Fin (2 + 0) → ℝ) :
    (basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0)))).repr (spinTwoField u v x) ∅ =
      u x := by
  have hempty_ne_univ : (∅ : Finset (Fin (2 + 0))) ≠ Finset.univ := by decide
  have h1 : algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 0)) (u x) =
      u x • basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0))) ∅ := by
    rw [basis_empty, Algebra.smul_def, mul_one]
  rw [spinTwoField_def, h1, realPseudoscalar_def, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hempty_ne_univ,
    smul_eq_mul, mul_one, smul_eq_mul, mul_zero, add_zero]

private lemma repr_univ_spinTwoField (u v : (Fin (2 + 0) → ℝ) → ℝ) (x : Fin (2 + 0) → ℝ) :
    (basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0)))).repr
        (spinTwoField u v x) Finset.univ = v x := by
  have huniv_ne_empty : (Finset.univ : Finset (Fin (2 + 0))) ≠ ∅ := by decide
  have h1 : algebraMap ℝ (CliffordAlgebra (realCliffordForm 2 0)) (u x) =
      u x • basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0))) ∅ := by
    rw [basis_empty, Algebra.smul_def, mul_one]
  rw [spinTwoField_def, h1, realPseudoscalar_def, map_add, map_smul, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_eq_of_ne huniv_ne_empty, Finsupp.single_eq_same,
    smul_eq_mul, mul_zero, smul_eq_mul, mul_one, zero_add]

/-- `spinTwoField u v` is differentiable iff both real component functions `u` and `v` are
differentiable. -/
theorem differentiable_spinTwoField_iff {u v : (Fin (2 + 0) → ℝ) → ℝ} :
    Differentiable ℝ (spinTwoField u v) ↔ Differentiable ℝ u ∧ Differentiable ℝ v := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ ?_⟩
  · let L₀ : CliffordAlgebra (realCliffordForm 2 0) →ₗ[ℝ] ℝ :=
      (Finsupp.lapply (∅ : Finset (Fin (2 + 0)))) ∘ₗ
        (basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0)))).repr.toLinearMap
    let L₂ : CliffordAlgebra (realCliffordForm 2 0) →ₗ[ℝ] ℝ :=
      (Finsupp.lapply (Finset.univ : Finset (Fin (2 + 0)))) ∘ₗ
        (basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0)))).repr.toLinearMap
    have hu : u = fun x ↦ L₀.toContinuousLinearMap (spinTwoField u v x) := by
      ext x; exact (repr_empty_spinTwoField u v x).symm
    have hv : v = fun x ↦ L₂.toContinuousLinearMap (spinTwoField u v x) := by
      ext x; exact (repr_univ_spinTwoField u v x).symm
    exact ⟨hu ▸ L₀.toContinuousLinearMap.differentiable.comp h,
      hv ▸ L₂.toContinuousLinearMap.differentiable.comp h⟩
  · have hfun : spinTwoField u v =
        fun x ↦ u x • (1 : CliffordAlgebra (realCliffordForm 2 0)) +
          v x • realPseudoscalar 2 0 := by
      ext x; simp [spinTwoField_def, Algebra.smul_def]
    rw [hfun]
    exact (hu.smul_const 1).add (hv.smul_const (realPseudoscalar 2 0))

/-- **Vector derivative of a `Spin(2)` field `u + I v`**:
`∂(u + I v) = (u_x - v_y) e₀ + (u_y + v_x) e₁`. -/
theorem vecDeriv_spinTwoField {u v : (Fin (2 + 0) → ℝ) → ℝ} {x : Fin (2 + 0) → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    vecDeriv 2 0 (spinTwoField u v) x =
      (fderiv ℝ u x (Pi.single 0 1) - fderiv ℝ v x (Pi.single 1 1)) • stdVec 2 0 0 +
        (fderiv ℝ u x (Pi.single 1 1) + fderiv ℝ v x (Pi.single 0 1)) • stdVec 2 0 1 := by
  have hfun : spinTwoField u v =
      fun y ↦ u y • (1 : CliffordAlgebra (realCliffordForm 2 0)) +
        v y • realPseudoscalar 2 0 := by
    ext y; simp [spinTwoField_def, Algebra.smul_def]
  have hu' : DifferentiableAt ℝ (fun y ↦ u y • (1 : CliffordAlgebra (realCliffordForm 2 0))) x :=
    hu.smul_const 1
  have hv' : DifferentiableAt ℝ (fun y ↦ v y • realPseudoscalar 2 0) x :=
    hv.smul_const (realPseudoscalar 2 0)
  have hrec0 : stdRecipVec 2 0 0 = stdVec 2 0 0 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
  have hrec1 : stdRecipVec 2 0 1 = stdVec 2 0 1 := by
    rw [stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
  have he0I : stdVec 2 0 0 * realPseudoscalar 2 0 = stdVec 2 0 1 := by
    rw [realPseudoscalar_two_zero_eq_mul, ← mul_assoc, stdVec_sq,
      realCliffordWeight_of_lt (by decide), map_one, one_mul]
  have he1I : stdVec 2 0 1 * realPseudoscalar 2 0 = -stdVec 2 0 0 := by
    rw [realPseudoscalar_two_zero_eq_mul, ← mul_assoc,
      stdVec_mul_swap (p := 2) (q := 0) (i := 1) (j := 0) (by decide), neg_mul, mul_assoc,
      stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, mul_one]
  rw [hfun, vecDeriv_add hu' hv', vecDeriv_smul_const hu, vecDeriv_smul_const hv, mul_one,
    Fin.sum_univ_two, Fin.sum_univ_two, hrec0, hrec1, add_mul, smul_mul_assoc, smul_mul_assoc,
    he0I, he1I, smul_neg]
  module

/-- **Sharp Cauchy–Riemann characterization in `Cℓ(2, 0)`**: `u + I v` is monogenic if and only if
`u` and `v` are differentiable and satisfy `u_x = v_y` and `u_y = -v_x` everywhere. -/
theorem isMonogenic_spinTwoField_iff (u v : (Fin (2 + 0) → ℝ) → ℝ) :
    IsMonogenic 2 0 (spinTwoField u v) ↔
      Differentiable ℝ u ∧ Differentiable ℝ v ∧
        ∀ x, fderiv ℝ u x (Pi.single 0 1) = fderiv ℝ v x (Pi.single 1 1) ∧
          fderiv ℝ u x (Pi.single 1 1) = -fderiv ℝ v x (Pi.single 0 1) := by
  rw [isMonogenic_iff, differentiable_spinTwoField_iff]
  refine ⟨fun ⟨⟨hu, hv⟩, hzero⟩ ↦ ⟨hu, hv, fun x ↦ ?_⟩,
    fun ⟨hu, hv, hcr⟩ ↦ ⟨⟨hu, hv⟩, fun x ↦ ?_⟩⟩
  · have hx := hzero x
    rw [vecDeriv_spinTwoField (hu x) (hv x)] at hx
    let b := basis (realCliffordForm 2 0) (Pi.basisFun ℝ (Fin (2 + 0)))
    have hb0 : stdVec 2 0 0 = b {0} := by rw [basis_singleton, Pi.basisFun_apply, stdVec_def]
    have hb1 : stdVec 2 0 1 = b {1} := by rw [basis_singleton, Pi.basisFun_apply, stdVec_def]
    rw [hb0, hb1] at hx
    have hc0 := congrArg (fun z ↦ b.repr z {0}) hx
    have hc1 := congrArg (fun z ↦ b.repr z {1}) hx
    have hne01 : ({0} : Finset (Fin (2 + 0))) ≠ {1} := by decide
    simp only [map_add, map_smul, map_zero, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.coe_zero, Pi.zero_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne hne01, Finsupp.single_eq_of_ne hne01.symm, smul_eq_mul,
      mul_one, mul_zero, add_zero, zero_add] at hc0 hc1
    exact ⟨sub_eq_zero.mp hc0, eq_neg_of_add_eq_zero_left hc1⟩
  · obtain ⟨h1, h2⟩ := hcr x
    rw [vecDeriv_spinTwoField (hu x) (hv x)]
    rw [h1, h2]
    simp

/-- Counterexample to the sign typo `u_y = v_x` in `Cℓ(2, 0)`: `u(x, y) = y`, `v(x, y) = x`
satisfies `u_x = v_y = 0` and `u_y = v_x = 1`, yet `∂(u + I v) = 2 e₁ ≠ 0`. -/
theorem counterexample_sec1_cauchy_riemann_sign :
    let u : (Fin (2 + 0) → ℝ) → ℝ := fun x ↦ x 1
    let v : (Fin (2 + 0) → ℝ) → ℝ := fun x ↦ x 0
    Differentiable ℝ u ∧ Differentiable ℝ v ∧
      (∀ x, fderiv ℝ u x (Pi.single 0 1) = fderiv ℝ v x (Pi.single 1 1) ∧
        fderiv ℝ u x (Pi.single 1 1) = fderiv ℝ v x (Pi.single 0 1)) ∧
      ¬ IsMonogenic 2 0 (spinTwoField u v) := by
  dsimp only
  have hu : Differentiable ℝ (fun x : Fin (2 + 0) → ℝ ↦ x 1) := differentiable_apply 1
  have hv : Differentiable ℝ (fun x : Fin (2 + 0) → ℝ ↦ x 0) := differentiable_apply 0
  refine ⟨hu, hv, fun x ↦ ?_, fun hmon ↦ ?_⟩
  · rw [fderiv_coord_single, fderiv_coord_single, fderiv_coord_single, fderiv_coord_single]
    have h01 : (Pi.single 0 (1 : ℝ) : Fin (2 + 0) → ℝ) 1 = 0 :=
      Pi.single_eq_of_ne (by decide) 1
    have h10 : (Pi.single 1 (1 : ℝ) : Fin (2 + 0) → ℝ) 0 = 0 :=
      Pi.single_eq_of_ne (by decide) 1
    rw [h01, h10, Pi.single_eq_same, Pi.single_eq_same]
    exact ⟨rfl, rfl⟩
  · have hcr := ((isMonogenic_spinTwoField_iff _ _).mp hmon).2.2 0
    have h2 := hcr.2
    rw [fderiv_coord_single, fderiv_coord_single, Pi.single_eq_same, Pi.single_eq_same] at h2
    norm_num at h2

end SpinTwoCauchyRiemann

section HarmonicVsMonogenic

/-- A field `z : ℝ^{p,q} → Cℓ(p, q)` is **monogenic of homogeneous grade `k`** if `z(x)` lies in
`gradeSubmodule (realCliffordForm p q) k` for every `x` and `IsMonogenic p q z` holds. -/
def IsMonogenicOfGrade (p q k : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) : Prop :=
  (∀ x, z x ∈ gradeSubmodule (realCliffordForm p q) k) ∧ IsMonogenic p q z

/-- A field `z : ℝ^{p,q} → Cℓ(p, q)` is **Hodge-harmonic (closed and coclosed) of grade `k`** if
it takes values in `gradeSubmodule (realCliffordForm p q) k`, is differentiable, and satisfies
both `∂ · z = 0` and `∂ ∧ z = 0` everywhere. -/
def IsHodgeHarmonicOfGrade (p q k : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) : Prop :=
  (∀ x, z x ∈ gradeSubmodule (realCliffordForm p q) k) ∧
    Differentiable ℝ z ∧
    (∀ x, vecDerivDot p q z x = 0) ∧
    (∀ x, vecDerivWedge p q z x = 0)

/-- A field `z : ℝ^{p,q} → Cℓ(p, q)` is **wave/Laplace-harmonic of grade `k`** if it takes values
in `gradeSubmodule (realCliffordForm p q) k`, is `C²`, and satisfies `∂² z = 0` everywhere. -/
def IsWaveHarmonicOfGrade (p q k : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) : Prop :=
  (∀ x, z x ∈ gradeSubmodule (realCliffordForm p q) k) ∧
    ContDiff ℝ 2 z ∧
    (∀ x, vecDerivSq p q z x = 0)

/-- **Equivalence of homogeneous monogenic fields and closed-and-coclosed fields**: for every
signature `(p, q)` and grade `k`, `IsMonogenicOfGrade p q k z ↔ IsHodgeHarmonicOfGrade p q k z`. -/
theorem isMonogenicOfGrade_iff_isHodgeHarmonicOfGrade (p q k : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsMonogenicOfGrade p q k z ↔ IsHodgeHarmonicOfGrade p q k z := by
  dsimp only [IsMonogenicOfGrade, IsHodgeHarmonicOfGrade]
  rw [isMonogenic_iff]
  refine ⟨fun ⟨hgrade, hdiff, hmon⟩ ↦ ⟨hgrade, hdiff, fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hgrade, hdiff, hdot, hwedge⟩ ↦ ⟨hgrade, hdiff, fun x ↦ ?_⟩⟩
  · have hproj : (fun y ↦ gradeProj (realCliffordForm p q) k (z y)) = z :=
      funext fun y ↦ gradeProj_eq_self_of_mem (hgrade y)
    rcases k with _ | k'
    · rw [← hproj, vecDerivDot_def]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [fderiv_linearMap_comp (gradeProj (realCliffordForm p q) 0) (hdiff x)]
      exact vecDot_eq_zero_of_mem_zero (gradeProj_mem_gradeSubmodule 0 _) _
    · have hk0 := hmon x
      have hgk : gradeProj (realCliffordForm p q) k' (vecDeriv p q z x) = 0 := by simp [hk0]
      rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, map_add,
        gradeProj_vecDerivDot k' (hdiff x), hproj] at hgk
      have hgw : gradeProj (realCliffordForm p q) k' (vecDerivWedge p q z x) = 0 := by
        rw [vecDerivWedge_def, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hmem :
            fderiv ℝ z x (Pi.single i 1) ∈ gradeSubmodule (realCliffordForm p q) (k' + 1) := by
          rw [← hproj, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) (k' + 1)) (hdiff x)]
          exact gradeProj_mem_gradeSubmodule (k' + 1) _
        exact gradeProj_eq_zero_of_mem (by omega) (vecWedge_mem_gradeSubmodule hmem _)
      rw [hgw, add_zero] at hgk
      exact hgk
  · have hproj : (fun y ↦ gradeProj (realCliffordForm p q) k (z y)) = z :=
      funext fun y ↦ gradeProj_eq_self_of_mem (hgrade y)
    have hgk : gradeProj (realCliffordForm p q) (k + 1)
        (vecDerivDot p q z x + vecDerivWedge p q z x) = 0 := by
      rw [← vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hmon x, map_zero]
    rw [map_add, gradeProj_succ_vecDerivWedge k (hdiff x), hproj] at hgk
    have hgd : gradeProj (realCliffordForm p q) (k + 1) (vecDerivDot p q z x) = 0 := by
      rw [gradeProj_vecDerivDot (k + 1) (hdiff x)]
      have hz2 : (fun y ↦ gradeProj (realCliffordForm p q) (k + 2) (z y)) = fun _ ↦ 0 :=
        funext fun y ↦ gradeProj_eq_zero_of_mem (by omega) (hgrade y)
      rw [hz2, vecDerivDot_const]
    rw [hgd, zero_add] at hgk
    exact hgk
  · rw [vecDeriv_eq_vecDerivDot_add_vecDerivWedge, hdot x, hwedge x, add_zero]

/-- Every `C²` monogenic field of grade `k` is wave/Laplace-harmonic (`∂² z = 0`) of grade `k`. -/
theorem isWaveHarmonicOfGrade_of_isMonogenicOfGrade {p q k : ℕ}
    {z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hz2 : ContDiff ℝ 2 z) (hmon : IsMonogenicOfGrade p q k z) :
    IsWaveHarmonicOfGrade p q k z :=
  ⟨hmon.1, hz2, vecDerivSq_eq_zero_of_isMonogenic hmon.2⟩

/-- **Counterexample to the converse of `∂ z = 0 → ∂² z = 0` on unconfined `ℝ^{p,q}`**: whenever
`0 < p + q` and `s : Finset (Fin (p + q))` is any basis blade index set of grade `s.card`, the
linearly growing field `z(x) = x₀ • e_s` is smooth and satisfies `∂² z = 0` everywhere, yet is not
monogenic (`∂ z(0) = e⁰ * e_s ≠ 0`). -/
theorem counterexample_thm1_1_waveHarmonic_not_monogenic {p q : ℕ} (hpq : 0 < p + q)
    (s : Finset (Fin (p + q))) :
    let i₀ : Fin (p + q) := ⟨0, hpq⟩
    let B := basis (realCliffordForm p q) (Pi.basisFun ℝ (Fin (p + q))) s
    let z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q) := fun x ↦ x i₀ • B
    IsWaveHarmonicOfGrade p q s.card z ∧ ¬ IsMonogenicOfGrade p q s.card z := by
  intro i₀ B z
  have hcoord : ContDiff ℝ 2 (fun x : Fin (p + q) → ℝ ↦ x i₀) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (p + q) ↦ ℝ) i₀).contDiff
  have hz2 : ContDiff ℝ 2 z := hcoord.smul contDiff_const
  have hvd : ∀ x, vecDeriv p q z x = stdRecipVec p q i₀ * B := fun x ↦ by
    rw [vecDeriv_smul_const (differentiable_apply i₀ x) B]
    have hsum : (∑ i : Fin (p + q),
        fderiv ℝ (fun y : Fin (p + q) → ℝ ↦ y i₀) x (Pi.single i 1) • stdRecipVec p q i) =
        stdRecipVec p q i₀ := by
      rw [Finset.sum_eq_single i₀]
      · rw [fderiv_coord_single, Pi.single_eq_same, one_smul]
      · intro i _ hi
        rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hi), zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
    rw [hsum]
  refine ⟨⟨fun x ↦ Submodule.smul_mem _ _ (basis_mem_gradeSubmodule s), hz2, fun x ↦ ?_⟩,
    fun hmon ↦ ?_⟩
  · rw [vecDerivSq_def, show vecDeriv p q z = fun _ ↦ stdRecipVec p q i₀ * B from funext hvd,
      vecDeriv_const]
  · have hmon' := (isMonogenic_iff p q z).mp hmon.2
    have h0 := hmon'.2 0
    rw [hvd 0] at h0
    have hmul : stdVec p q i₀ * (stdRecipVec p q i₀ * B) = B := by
      rw [← mul_assoc, stdRecipVec_eq_smul, mul_smul_comm, stdVec_sq, Algebra.smul_def,
        ← map_mul, realCliffordWeight_mul_self, map_one, one_mul]
    have hB0 : B = 0 := by
      have hm := congrArg (stdVec p q i₀ * ·) h0
      rwa [mul_zero, hmul] at hm
    exact basis_realCliffordForm_ne_zero p q s hB0

end HarmonicVsMonogenic

/-! ### 3. General Clifford–Cauchy–Riemann (CCR) Equations, Parity Split, and Duality -/

section CliffordCauchyRiemann

/-- The **Clifford–Cauchy–Riemann (CCR) equations** for a multivector field
`z : ℝ^{p,q} → Cℓ(p, q)` (`n = p + q`), decomposing `∂ z = 0` grade by grade:
- grade `0`: `∂ · ⟨z⟩₁ = 0`,
- interior grades `0 < i < p + q`: `∂ · ⟨z⟩_{i + 1} = -∂ ∧ ⟨z⟩_{i - 1}`,
- top grade `p + q`: `∂ ∧ ⟨z⟩_{p + q - 1} = 0`. -/
def IsCliffordCauchyRiemann (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) : Prop :=
  Differentiable ℝ z ∧
    (∀ x, vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) 1 (z y)) x = 0) ∧
    (∀ i : ℕ, 0 < i → i < p + q → ∀ x,
      vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) (i + 1) (z y)) x =
        -vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) (i - 1) (z y)) x) ∧
    (∀ x, vecDerivWedge p q
      (fun y ↦ gradeProj (realCliffordForm p q) (p + q - 1) (z y)) x = 0)

/-- Defining equivalence for `IsCliffordCauchyRiemann`. -/
theorem isCliffordCauchyRiemann_iff (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsCliffordCauchyRiemann p q z ↔
      Differentiable ℝ z ∧
        (∀ x, vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) 1 (z y)) x = 0) ∧
        (∀ i : ℕ, 0 < i → i < p + q → ∀ x,
          vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) (i + 1) (z y)) x =
            -vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) (i - 1) (z y)) x) ∧
        (∀ x, vecDerivWedge p q
          (fun y ↦ gradeProj (realCliffordForm p q) (p + q - 1) (z y)) x = 0) := Iff.rfl

/-- Boundary divergence identity `∂ · ⟨z⟩₀ = 0` (the divergence of a scalar component vanishes). -/
theorem vecDerivDot_gradeProj_zero_eq_zero {p q : ℕ}
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) (x : Fin (p + q) → ℝ) :
    vecDerivDot p q (fun y ↦ gradeProj (realCliffordForm p q) 0 (z y)) x = 0 := by
  by_cases hz : DifferentiableAt ℝ
      (fun y ↦ gradeProj (realCliffordForm p q) 0 (z y)) x
  · rw [vecDerivDot_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hidem : (fun y ↦ gradeProj (realCliffordForm p q) 0 (z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) 0
          (gradeProj (realCliffordForm p q) 0 (z y)) := by
      ext y; simp
    rw [hidem, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) 0) hz]
    exact vecDot_eq_zero_of_mem_zero (gradeProj_mem_gradeSubmodule 0 _) _
  · simp [vecDerivDot_def, fderiv_zero_of_not_differentiableAt hz]

/-- Boundary exterior-derivative identity `∂ ∧ ⟨z⟩_{p + q} = 0` (the exterior derivative of a
top-grade component vanishes). -/
theorem vecDerivWedge_gradeProj_top_eq_zero {p q : ℕ}
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) (p + q) (z y)) x = 0 := by
  by_cases hz : DifferentiableAt ℝ
      (fun y ↦ gradeProj (realCliffordForm p q) (p + q) (z y)) x
  · rw [vecDerivWedge_def]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hidem : (fun y ↦ gradeProj (realCliffordForm p q) (p + q) (z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) (p + q)
          (gradeProj (realCliffordForm p q) (p + q) (z y)) := by
      ext y; simp
    rw [hidem, fderiv_linearMap_comp (gradeProj (realCliffordForm p q) (p + q)) hz]
    have hmem : gradeProj (realCliffordForm p q) (p + q)
        (fderiv ℝ (fun y ↦ gradeProj (realCliffordForm p q) (p + q) (z y)) x (Pi.single i 1)) ∈
        gradeSubmodule (realCliffordForm p q) (Fintype.card (Fin (p + q))) := by
      simp
    exact vecWedge_eq_zero_of_mem_top (Pi.basisFun ℝ (Fin (p + q))) hmem _
  · simp [vecDerivWedge_def, fderiv_zero_of_not_differentiableAt hz]

/-- **Main CCR Equivalence Theorem**: in any real Clifford algebra `Cℓ(p, q)`, a multivector field
`z` is monogenic (`∂ z = 0`) if and only if it satisfies `IsCliffordCauchyRiemann p q z`. -/
theorem isMonogenic_iff_isCliffordCauchyRiemann (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsMonogenic p q z ↔ IsCliffordCauchyRiemann p q z := by
  rw [isMonogenic_iff, isCliffordCauchyRiemann_iff]
  refine ⟨fun ⟨hz, hmon⟩ ↦ ⟨hz, fun x ↦ ?_, fun i hi0 hilt x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hz, h0, hint, htop⟩ ↦ ⟨hz, fun x ↦ ?_⟩⟩
  · have h := congrArg (gradeProj (realCliffordForm p q) 0) (hmon x)
    rwa [map_zero, gradeProj_zero_vecDeriv (hz x)] at h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hi0)
    have h := congrArg (gradeProj (realCliffordForm p q) (k + 1)) (hmon x)
    rw [map_zero, gradeProj_succ_vecDeriv k (hz x)] at h
    exact eq_neg_of_add_eq_zero_left h
  · rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpqpos
    · rw [vecDerivWedge_def]
      exact Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hpq0 ▸ i)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpqpos)
      have hsub : p + q - 1 = m := by omega
      have h := congrArg (gradeProj (realCliffordForm p q) (m + 1)) (hmon x)
      rw [map_zero, gradeProj_succ_vecDeriv m (hz x)] at h
      have hhigh : (fun y ↦ gradeProj (realCliffordForm p q) (m + 2) (z y)) = fun _ ↦ 0 :=
        funext fun y ↦ gradeProj_eq_zero_of_card_lt (Pi.basisFun ℝ (Fin (p + q)))
          (by rw [Fintype.card_fin]; omega) (z y)
      rw [hhigh, vecDerivDot_const, zero_add, ← hsub] at h
      exact h
  · rw [eq_zero_iff_forall_le_gradeProj_eq_zero (Pi.basisFun ℝ (Fin (p + q))), Fintype.card_fin]
    intro k hk
    rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpqpos
    · rw [vecDeriv_def]
      have hv : (∑ i : Fin (p + q), stdRecipVec p q i * fderiv ℝ z x (Pi.single i 1)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Fin.elim0 (hpq0 ▸ i)
      rw [hv, map_zero]
    · rcases k with _ | k'
      · rw [gradeProj_zero_vecDeriv (hz x), h0 x]
      · rw [gradeProj_succ_vecDeriv k' (hz x)]
        by_cases hklt : k' + 1 < p + q
        · have hi := hint (k' + 1) (Nat.succ_pos k') hklt x
          simp only [Nat.add_sub_cancel] at hi
          rw [hi, neg_add_cancel]
        · have hsub : k' = p + q - 1 := by omega
          have hhigh : (fun y ↦ gradeProj (realCliffordForm p q) (k' + 2) (z y)) = fun _ ↦ 0 :=
            funext fun y ↦ gradeProj_eq_zero_of_card_lt (Pi.basisFun ℝ (Fin (p + q)))
              (by rw [Fintype.card_fin]; omega) (z y)
          rw [hhigh, vecDerivDot_const, zero_add, hsub, htop x]

/-- Counterexample in `Cℓ(3, 1)` (`n = 4`) to the printed index exclusion `i ≠ {1, n - 1}`:
`z(x) = x₀ • 1` is smooth and satisfies `∂ · f₁ = 0`, `∂ ∧ f₃ = 0`, and every interior CCR
equation with `i ∉ {1, 3}` (namely `i = 2`), yet is not monogenic because `i = 1`
(`∂ · f₂ = -∂ ∧ f₀`) fails. -/
theorem counterexample_sec2_ccr_index_exclusion :
    let z : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
      fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (x 0)
    Differentiable ℝ z ∧
      (∀ x, vecDerivDot 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) x = 0) ∧
      (∀ i : ℕ, 0 < i → i < 3 + 1 → i ≠ 1 → i ≠ 3 → ∀ x,
        vecDerivDot 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) (i + 1) (z y)) x =
          -vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) (i - 1) (z y)) x) ∧
      (∀ x, vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 3 (z y)) x = 0) ∧
      ¬ IsMonogenic 3 1 z := by
  intro z
  have hz : Differentiable ℝ z := by
    have hfun : z = fun x ↦ x 0 • (1 : CliffordAlgebra (realCliffordForm 3 1)) := by
      ext x; simp [z, Algebra.smul_def]
    rw [hfun]
    exact (differentiable_apply 0).smul_const 1
  have hgsucc : ∀ k : ℕ, (fun y ↦ gradeProj (realCliffordForm 3 1) (k + 1) (z y)) = fun _ ↦ 0 :=
    fun k ↦ funext fun y ↦ gradeProj_succ_algebraMap k (y 0)
  refine ⟨hz, fun x ↦ by rw [hgsucc 0, vecDerivDot_const],
    fun i hi0 hilt hi1 hi3 x ↦ ?_, fun x ↦ by rw [hgsucc 2, vecDerivWedge_const], fun hmon ↦ ?_⟩
  · have hi2 : i = 2 := by omega
    subst hi2
    rw [hgsucc 2, hgsucc 0, vecDerivDot_const, vecDerivWedge_const, neg_zero]
  · have hccr := (isMonogenic_iff_isCliffordCauchyRiemann 3 1 z).mp hmon
    have h1 := hccr.2.2.1 1 (by decide) (by decide) 0
    rw [hgsucc 1, vecDerivDot_const] at h1
    have hg0 : (fun y ↦ gradeProj (realCliffordForm 3 1) 0 (z y)) = z :=
      funext fun y ↦ gradeProj_zero_algebraMap (y 0)
    rw [Nat.sub_self, hg0] at h1
    have hvd : vecDeriv 3 1 z 0 = stdVec 3 1 0 := by
      have hsmul : z = fun y ↦ y 0 • (1 : CliffordAlgebra (realCliffordForm 3 1)) := by
        ext y; simp [z, Algebra.smul_def]
      rw [hsmul, vecDeriv_smul_const (differentiable_apply 0 0), mul_one, Finset.sum_eq_single 0]
      · rw [fderiv_coord_single, Pi.single_eq_same, one_smul, stdRecipVec_eq_smul,
          realCliffordWeight_of_lt (by decide), one_smul]
      · intro j _ hj
        rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hj), zero_smul]
      · intro hnot
        exact absurd (Finset.mem_univ 0) hnot
    have hvw : vecDerivWedge 3 1 z 0 = stdVec 3 1 0 := by
      dsimp only [z]
      rw [← vecDeriv_algebraMap_eq_vecDerivWedge (differentiable_apply 0 0)]
      exact hvd
    rw [hvw] at h1
    exact stdVec_ne_zero 3 1 0 (neg_eq_zero.mp h1.symm)

/-! #### Even / Odd Sector Separation -/

/-- **Even/Odd Decoupling of Monogenicity**: `z` is monogenic if and only if its even part
`evenPart ∘ z` and odd part `oddPart ∘ z` are each independently monogenic. -/
theorem isMonogenic_iff_evenPart_and_oddPart (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsMonogenic p q z ↔
      IsMonogenic p q (fun x ↦ evenPart (realCliffordForm p q) (z x)) ∧
        IsMonogenic p q (fun x ↦ oddPart (realCliffordForm p q) (z x)) := by
  simp only [isMonogenic_iff]
  refine ⟨fun ⟨hz, hmon⟩ ↦ ⟨⟨differentiable_linearMap_comp (evenPart _) hz, fun x ↦ ?_⟩,
      ⟨differentiable_linearMap_comp (oddPart _) hz, fun x ↦ ?_⟩⟩,
    fun ⟨⟨he_diff, he_mon⟩, ⟨ho_diff, ho_mon⟩⟩ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · rw [← oddPart_vecDeriv (hz x), hmon x, map_zero]
  · rw [← evenPart_vecDeriv (hz x), hmon x, map_zero]
  · have hsum : z = fun x ↦ evenPart (realCliffordForm p q) (z x) +
        oddPart (realCliffordForm p q) (z x) :=
      funext fun x ↦ (evenPart_add_oddPart (z x)).symm
    rw [hsum]
    exact he_diff.add ho_diff
  · have hsum : z = fun x ↦ evenPart (realCliffordForm p q) (z x) +
        oddPart (realCliffordForm p q) (z x) :=
      funext fun x ↦ (evenPart_add_oddPart (z x)).symm
    rw [hsum, vecDeriv_add (he_diff x) (ho_diff x), he_mon x, ho_mon x, add_zero]

/-- **Even/Odd Decoupling of the CCR System**: `z` satisfies the CCR equations if and only if
`evenPart ∘ z` and `oddPart ∘ z` each satisfy the CCR equations. -/
theorem isCliffordCauchyRiemann_iff_evenPart_and_oddPart (p q : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsCliffordCauchyRiemann p q z ↔
      IsCliffordCauchyRiemann p q (fun x ↦ evenPart (realCliffordForm p q) (z x)) ∧
        IsCliffordCauchyRiemann p q (fun x ↦ oddPart (realCliffordForm p q) (z x)) := by
  simp only [← isMonogenic_iff_isCliffordCauchyRiemann]
  exact isMonogenic_iff_evenPart_and_oddPart p q z

/-! #### Dual CCR Reformulations (`f_k = g_{n - k} * I⁻¹`) -/

/-- Grade-`m` blade `g_m(x) = ⟨z(x) * I⟩_m` of the dual partner multivector `g = z * I`, so that
`⟨z(x)⟩_k = g_{p + q - k}(x) * I⁻¹ = realDual p q (dualPartnerGrade p q (p + q - k) z x)` for
every `k ≤ p + q`. -/
def dualPartnerGrade (p q m : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) : CliffordAlgebra (realCliffordForm p q) :=
  gradeProj (realCliffordForm p q) m ((realDual p q).symm (z x))

/-- Defining formula for `dualPartnerGrade`. -/
theorem dualPartnerGrade_def (p q m : ℕ)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    dualPartnerGrade p q m z x =
      gradeProj (realCliffordForm p q) m ((realDual p q).symm (z x)) := by rfl

/-- Reconstruction of `⟨z⟩_k` from `dualPartnerGrade p q (p + q - k) z`:
`g_{p + q - k} * I⁻¹ = ⟨z⟩_k` for all `k ≤ p + q`. -/
theorem realDual_dualPartnerGrade (p q : ℕ) {k : ℕ} (hk : k ≤ p + q)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q))
    (x : Fin (p + q) → ℝ) :
    realDual p q (dualPartnerGrade p q (p + q - k) z x) =
      gradeProj (realCliffordForm p q) k (z x) := by
  have hgr := gradeProj_realDual p q hk ((realDual p q).symm (z x))
  rw [(realDual p q).apply_symm_apply] at hgr
  exact hgr.symm

/-- **Full Dual CCR System** (`f_k = g_{n - k} I⁻¹`): for `1 ≤ p + q`, `IsCliffordCauchyRiemann`
is equivalent to the dualized system
- `(∂ ∧ g_{n - 1}) I⁻¹ = 0`,
- `(∂ ∧ g_{n - (i + 1)}) I⁻¹ = -(∂ · g_{n - (i - 1)}) I⁻¹` for `0 < i < n`,
- `(∂ · g₁) I⁻¹ = 0`. -/
theorem isCliffordCauchyRiemann_iff_dualPartner {p q : ℕ} (hpq : 1 ≤ p + q)
    (z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)) :
    IsCliffordCauchyRiemann p q z ↔
      Differentiable ℝ z ∧
        (∀ x, realDual p q (vecDerivWedge p q (dualPartnerGrade p q (p + q - 1) z) x) = 0) ∧
        (∀ i : ℕ, 0 < i → i < p + q → ∀ x,
          realDual p q (vecDerivWedge p q (dualPartnerGrade p q (p + q - (i + 1)) z) x) =
            -realDual p q (vecDerivDot p q (dualPartnerGrade p q (p + q - (i - 1)) z) x)) ∧
        (∀ x, realDual p q (vecDerivDot p q (dualPartnerGrade p q 1 z) x) = 0) := by
  rw [isCliffordCauchyRiemann_iff]
  refine ⟨fun ⟨hz, h0, hint, htop⟩ ↦ ⟨hz, fun x ↦ ?_, fun i hi0 hilt x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨hz, hd0, hdint, hdtop⟩ ↦ ⟨hz, fun x ↦ ?_, fun i hi0 hilt x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hd : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - 1) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - 1) ∘ₗ (realDual p q).symm.toLinearMap) (hz x)
    rw [← vecDerivDot_realDual hd]
    have hfun : (fun y ↦ realDual p q (dualPartnerGrade p q (p + q - 1) z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) 1 (z y) :=
      funext fun y ↦ realDual_dualPartnerGrade p q hpq z y
    rw [hfun]
    exact h0 x
  · have hd1 : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - (i + 1)) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - (i + 1)) ∘ₗ (realDual p q).symm.toLinearMap)
        (hz x)
    have hd2 : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - (i - 1)) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - (i - 1)) ∘ₗ (realDual p q).symm.toLinearMap)
        (hz x)
    rw [← vecDerivDot_realDual hd1, ← vecDerivWedge_realDual hd2]
    have hf1 : (fun y ↦ realDual p q (dualPartnerGrade p q (p + q - (i + 1)) z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) (i + 1) (z y) :=
      funext fun y ↦ realDual_dualPartnerGrade p q (by omega) z y
    have hf2 : (fun y ↦ realDual p q (dualPartnerGrade p q (p + q - (i - 1)) z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) (i - 1) (z y) :=
      funext fun y ↦ realDual_dualPartnerGrade p q (by omega) z y
    rw [hf1, hf2]
    exact hint i hi0 hilt x
  · have hd : DifferentiableAt ℝ (dualPartnerGrade p q 1 z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) 1 ∘ₗ (realDual p q).symm.toLinearMap) (hz x)
    rw [← vecDerivWedge_realDual hd]
    have hsub : 1 = p + q - (p + q - 1) := by omega
    have hfun : (fun y ↦ realDual p q (dualPartnerGrade p q 1 z y)) =
        fun y ↦ gradeProj (realCliffordForm p q) (p + q - 1) (z y) := by
      ext y
      conv_lhs => rw [hsub]
      exact realDual_dualPartnerGrade p q (Nat.sub_le _ _) z y
    rw [hfun]
    exact htop x
  · have hd : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - 1) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - 1) ∘ₗ (realDual p q).symm.toLinearMap) (hz x)
    have hfun : (fun y ↦ gradeProj (realCliffordForm p q) 1 (z y)) =
        fun y ↦ realDual p q (dualPartnerGrade p q (p + q - 1) z y) :=
      funext fun y ↦ (realDual_dualPartnerGrade p q hpq z y).symm
    rw [hfun, vecDerivDot_realDual hd]
    exact hd0 x
  · have hd1 : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - (i + 1)) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - (i + 1)) ∘ₗ (realDual p q).symm.toLinearMap)
        (hz x)
    have hd2 : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - (i - 1)) z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) (p + q - (i - 1)) ∘ₗ (realDual p q).symm.toLinearMap)
        (hz x)
    have hf1 : (fun y ↦ gradeProj (realCliffordForm p q) (i + 1) (z y)) =
        fun y ↦ realDual p q (dualPartnerGrade p q (p + q - (i + 1)) z y) :=
      funext fun y ↦ (realDual_dualPartnerGrade p q (by omega) z y).symm
    have hf2 : (fun y ↦ gradeProj (realCliffordForm p q) (i - 1) (z y)) =
        fun y ↦ realDual p q (dualPartnerGrade p q (p + q - (i - 1)) z y) :=
      funext fun y ↦ (realDual_dualPartnerGrade p q (by omega) z y).symm
    rw [hf1, hf2, vecDerivDot_realDual hd1, vecDerivWedge_realDual hd2]
    exact hdint i hi0 hilt x
  · have hd : DifferentiableAt ℝ (dualPartnerGrade p q 1 z) x :=
      differentiableAt_linearMap_comp
        (gradeProj (realCliffordForm p q) 1 ∘ₗ (realDual p q).symm.toLinearMap) (hz x)
    have hsub : 1 = p + q - (p + q - 1) := by omega
    have hfun : (fun y ↦ gradeProj (realCliffordForm p q) (p + q - 1) (z y)) =
        fun y ↦ realDual p q (dualPartnerGrade p q 1 z y) := by
      ext y
      conv_rhs => rw [hsub]
      exact (realDual_dualPartnerGrade p q (Nat.sub_le _ _) z y).symm
    rw [hfun, vecDerivWedge_realDual hd]
    exact hdtop x

/-- **Sharp Half-Dualized CCR Identity**: for any CCR solution `z` and `0 < i < p + q`,
`∂ ∧ ⟨z⟩_{i - 1} = -(∂ ∧ g_{p + q - (i + 1)}) * I⁻¹`. -/
theorem ccr_half_dual_wedge {p q : ℕ}
    {z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hccr : IsCliffordCauchyRiemann p q z) {i : ℕ} (hi0 : 0 < i) (hilt : i < p + q)
    (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) (i - 1) (z y)) x =
      -realDual p q (vecDerivWedge p q (dualPartnerGrade p q (p + q - (i + 1)) z) x) := by
  have hd : DifferentiableAt ℝ (dualPartnerGrade p q (p + q - (i + 1)) z) x :=
    differentiableAt_linearMap_comp
      (gradeProj (realCliffordForm p q) (p + q - (i + 1)) ∘ₗ (realDual p q).symm.toLinearMap)
      (hccr.1 x)
  have hf1 : (fun y ↦ gradeProj (realCliffordForm p q) (i + 1) (z y)) =
      fun y ↦ realDual p q (dualPartnerGrade p q (p + q - (i + 1)) z y) :=
    funext fun y ↦ (realDual_dualPartnerGrade p q (by omega) z y).symm
  have hint := hccr.2.2.1 i hi0 hilt x
  rw [hf1, vecDerivDot_realDual hd] at hint
  exact neg_inj.mp (by simpa using hint.symm)

/-- **Even-Dimension Middle-Grade Half-Dualized CCR Identity**: when `p + q = 2 * m` (`0 < m`),
`∂ ∧ ⟨z⟩_{m - 1} = -(∂ ∧ g_{m - 1}) * I⁻¹`. -/
theorem ccr_even_dim_middle_wedge {p q m : ℕ} (hdim : p + q = 2 * m) (hm : 0 < m)
    {z : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    (hccr : IsCliffordCauchyRiemann p q z) (x : Fin (p + q) → ℝ) :
    vecDerivWedge p q (fun y ↦ gradeProj (realCliffordForm p q) (m - 1) (z y)) x =
      -realDual p q (vecDerivWedge p q (dualPartnerGrade p q (m - 1) z) x) := by
  have h := ccr_half_dual_wedge hccr hm (by omega) x
  have hsub : p + q - (m + 1) = m - 1 := by omega
  rwa [hsub] at h

/-- Counterexample in `Cℓ(3, 1)` (`n = 4, n/2 - 1 = 1`) to the omitted minus sign in
`∂ ∧ f_{n/2 - 1} = (∂ ∧ g_{n/2 - 1}) I⁻¹`: the linear odd monogenic field
`z(x) = x₁ e₀ + x₂ e₀ e₁ e₂` satisfies `IsCliffordCauchyRiemann 3 1 z`, yet
`∂ ∧ f₁ = -e₀ e₁ ≠ +e₀ e₁ = (∂ ∧ g₁) I⁻¹`. -/
theorem counterexample_sec2_half_dual_sign :
    let B₃ := stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2
    let z : (Fin (3 + 1) → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
      fun x ↦ x 1 • stdVec 3 1 0 + x 2 • B₃
    IsCliffordCauchyRiemann 3 1 z ∧
      vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) 0 ≠
        realDual 3 1 (vecDerivWedge 3 1 (dualPartnerGrade 3 1 1 z) 0) := by
  intro B₃ z
  have hz : Differentiable ℝ z :=
    ((differentiable_apply 1).smul_const (stdVec 3 1 0)).add
      ((differentiable_apply 2).smul_const B₃)
  have hsum_single : ∀ (j : Fin (3 + 1)) (x : Fin (3 + 1) → ℝ),
      (∑ i : Fin (3 + 1),
        fderiv ℝ (fun y : Fin (3 + 1) → ℝ ↦ y j) x (Pi.single i 1) • stdRecipVec 3 1 i) =
      stdRecipVec 3 1 j := fun j x ↦ by
    rw [Finset.sum_eq_single j]
    · rw [fderiv_coord_single, Pi.single_eq_same, one_smul]
    · intro i _ hij
      rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hij), zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ j) hnot
  have hmon : IsMonogenic 3 1 z := by
    rw [isMonogenic_iff]
    refine ⟨hz, fun x ↦ ?_⟩
    rw [vecDeriv_add ((differentiable_apply 1 x).smul_const _)
        ((differentiable_apply 2 x).smul_const _),
      vecDeriv_smul_const (differentiable_apply 1 x),
      vecDeriv_smul_const (differentiable_apply 2 x),
      hsum_single 1 x, hsum_single 2 x,
      stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul,
      stdRecipVec_eq_smul, realCliffordWeight_of_lt (by decide), one_smul]
    have h10 := stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide)
    have h20 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 0) (by decide)
    have h21 := stdVec_mul_swap (p := 3) (q := 1) (i := 2) (j := 1) (by decide)
    have he2B : stdVec 3 1 2 * B₃ = stdVec 3 1 0 * stdVec 3 1 1 := by
      dsimp only [B₃]
      calc stdVec 3 1 2 * (stdVec 3 1 0 * stdVec 3 1 1 * stdVec 3 1 2)
          = (stdVec 3 1 2 * stdVec 3 1 0) * stdVec 3 1 1 * stdVec 3 1 2 := by
            simp only [mul_assoc]
        _ = -(stdVec 3 1 0 * (stdVec 3 1 2 * stdVec 3 1 1) * stdVec 3 1 2) := by
            rw [h20]; simp only [neg_mul, mul_assoc]
        _ = stdVec 3 1 0 * stdVec 3 1 1 * (stdVec 3 1 2 * stdVec 3 1 2) := by
            rw [h21]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = stdVec 3 1 0 * stdVec 3 1 1 := by
            rw [stdVec_sq, realCliffordWeight_of_lt (by decide), map_one, mul_one]
    rw [h10, he2B, neg_add_cancel]
  have hccr := (isMonogenic_iff_isCliffordCauchyRiemann 3 1 z).mp hmon
  refine ⟨hccr, ?_⟩
  have hB3_grade : B₃ ∈ gradeSubmodule (realCliffordForm 3 1) 3 := by
    have hcard : ({0, 1, 2} : Finset (Fin (3 + 1))).card = 3 := by decide
    have hb : basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1))) {0, 1, 2} = B₃ := by
      rw [basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
        basis_insert_of_forall_lt (isOrthoᵢ_associated_realCliffordForm 3 1) (by decide),
        basis_singleton]
      simp only [B₃, Pi.basisFun_apply, ← stdVec_def, mul_assoc]
    rw [← hb, ← hcard]
    exact basis_mem_gradeSubmodule {0, 1, 2}
  have hg1 : (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) =
      fun y ↦ y 1 • stdVec 3 1 0 := by
    ext y
    dsimp only [z]
    rw [map_add, map_smul, map_smul, stdVec_def, gradeProj_one_ι, ← stdVec_def,
      gradeProj_eq_zero_of_mem (by decide) hB3_grade, smul_zero, add_zero]
  have hwedge_ne : vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) 0 ≠ 0 := by
    rw [hg1, vecDerivWedge_smul_const (differentiable_apply 1 0), Finset.sum_eq_single 1]
    · rw [fderiv_coord_single, Pi.single_eq_same, one_smul, recipVec_def,
        realCliffordWeight_of_lt (by decide), one_smul, stdVec_def,
        vecWedge_ι_of_isOrtho (isOrtho_realCliffordForm_single (by decide) 1 1),
        ← stdVec_def, ← stdVec_def,
        stdVec_mul_swap (p := 3) (q := 1) (i := 1) (j := 0) (by decide), neg_ne_zero]
      exact stdVec_mul_stdVec_ne_zero (by decide)
    · intro i _ hi
      rw [fderiv_coord_single, Pi.single_eq_of_ne (Ne.symm hi), zero_smul]
    · intro hnot
      exact absurd (Finset.mem_univ 1) hnot
  have hmid := ccr_even_dim_middle_wedge (p := 3) (q := 1) (m := 2) (by decide) (by decide) hccr 0
  simp only [Nat.reduceSub] at hmid
  intro heq
  rw [← heq] at hmid
  have h2 : (2 : ℝ) •
      vecDerivWedge 3 1 (fun y ↦ gradeProj (realCliffordForm 3 1) 1 (z y)) 0 = 0 := by
    rw [two_smul]
    exact add_eq_zero_iff_eq_neg.mpr hmid
  exact hwedge_ne ((isUnit_of_invertible (2 : ℝ)).smul_eq_zero.mp h2)

end CliffordCauchyRiemann

end Papers.arxiv_2308_01736

end
