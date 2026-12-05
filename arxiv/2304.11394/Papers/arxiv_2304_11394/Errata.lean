module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11394.FieldEquations
public import Papers.arxiv_2304_11394.SpinStatistics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verified Counterexamples for Source Discrepancies

This module provides machine-checked counterexamples on the paper's canonical carriers for six of
the seven source discrepancies documented under `## Formalization Notes` in
`Papers/arxiv_2304_11394/README.md` for Zixuan Feng, *Spin Statistics and Field Equations for any
Spin* (`arXiv:2304.11394v1`); Erratum 5 (`L1082–L1092`) is proved in `ExamplesProca.lean`
(`erratum_spin1_ladder_inconsistent`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `erratum_lie_algebra_commutator_sigma4`: counterexample to the commutator form of the `(1/2, 0)`
  infinitesimal covariance law for `σ^ρ` (`main.tex:405`), alongside its repaired sesquilinear law.
* `erratum_spinSum_formula_missing_sign`: counterexample showing that the un-signed rest-frame
  contraction `m⁻¹ ∑ μ, p_μ σ^μ` evaluates to `-σ^0 ≠ σ^0` under metric `diag(-1, 1, 1, 1)`
  (`main.tex:579`), demonstrating the missing `(-1)^{2K}` factor.
* `uScalar`, `isIsometricRestIntertwiner_uScalar`, `erratum_spin_statistics_unimodular_required`,
  `erratum_spin_statistics_unimodular_via_theorem`: massive scalar counterexample (`c = 2`) showing
  that Theorem 3.2 (`main.tex:678–679`) requires the unit-modulus constraint `‖c‖ = 1`.
* `uSinglet`, `isIsometricRestIntertwiner_uSinglet`, `erratum_swapIntertwiner_singlet_sign`,
  `erratum_swapIntertwiner_all_singlet_intertwiners`, `erratum_prop_4_2_singlet_sign`: explicit
  spin-0 singlet inside `(1/2, 1/2)` showing that every isometric singlet intertwiner satisfies
  `Ω_{1/2,1/2} u = -u ≠ u`, refuting `Ω_{CD} u^{CD}(0) = u^{DC}(0)` (`main.tex:903`) and the
  unadjusted sign in Proposition 4.2 (`main.tex:934`).
* `paperRawVecT`, `paperRawVecTMatrix`, `erratum_raw_vec_T_not_symmetric`,
  `erratum_raw_vec_T_not_traceless`, `erratum_raw_vec_T_not_symmetric_tensor`,
  `erratum_raw_vec_T_not_traceless_tensor`: verification that `g^{μσ} g^{νρ}` (`main.tex:1153`)
  is neither symmetric nor Minkowski-traceless in `(μ, ρ)`.
* `restTransverseProcaWave`, `restTransverseProcaWave_lorenz`,
  `restTransverseProcaWave_kleinGordon`, `restTransverseProcaWave_proca_repaired`,
  `erratum_proca_plus_sign_fails`: rest-frame transverse massive spin-1 plane wave satisfying the
  Lorenz condition, the massive Klein–Gordon equation, and the repaired Proca equation
  `∂_μ(∂^μ B^ν - ∂^ν B^μ) - m² B^ν = 0`, while violating the `+ m²` Proca sign printed at
  `main.tex:1195` under metric `diag(-1, 1, 1, 1)`.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Erratum 1: Section 2.2 (`L405–L416`).
  * Erratum 2: Section 3 (`L559`, `L579`).
  * Erratum 3: Section 3 (`L662`, `L678–L679`).
  * Erratum 4: Section 4.1 (`L903`, `L934`, `L945`).
  * Erratum 6: Section 4.2 (`L1153`).
  * Erratum 7: Section 4.2 (`L1195`).
-/

public section

noncomputable section

open Matrix Complex TauCeti
open scoped Matrix ComplexConjugate

namespace Papers.arxiv_2304_11394

/-! ### Private Coordinate Helpers for `restMomentum` -/

private lemma restMomentum_zero {m : ℝ} (hm : 0 ≤ m) : restMomentum m 0 = m := by
  rw [← massShellVec_zero hm, massShellVec_zero_coord, massShellEnergy_zero hm]

private lemma restMomentum_one {m : ℝ} (hm : 0 ≤ m) : restMomentum m 1 = 0 := by
  rw [← spatialPart_apply_zero (restMomentum m), ← massShellVec_zero hm, spatialPart_massShellVec]
  rfl

private lemma restMomentum_two {m : ℝ} (hm : 0 ≤ m) : restMomentum m 2 = 0 := by
  rw [← spatialPart_apply_one (restMomentum m), ← massShellVec_zero hm, spatialPart_massShellVec]
  rfl

private lemma restMomentum_three {m : ℝ} (hm : 0 ≤ m) : restMomentum m 3 = 0 := by
  rw [← spatialPart_apply_two (restMomentum m), ← massShellVec_zero hm, spatialPart_massShellVec]
  rfl

/-! ### 1. Erratum 1: Commutator vs. Sesquilinear Infinitesimal Covariance of `σ^ρ` -/

/-- For the `(1/2, 0)` boost generator `J^{01} = -(i/2) σ^1`, the commutator law
`i [J^{μν}, σ^ρ] = -g^{ρμ} σ^ν + g^{ρν} σ^μ` fails at `(μ, ν, ρ) = (0, 1, 0)`: the left-hand side
vanishes because `σ^0 = I`, whereas the right-hand side equals `σ^1 ≠ 0`. -/
theorem erratum_lie_algebra_commutator_sigma4 :
    Complex.I • (lorentzGenHalfZero 0 1 * sigma4 0 - sigma4 0 * lorentzGenHalfZero 0 1) ≠
      -(minkowskiMetric 0 0 : ℂ) • sigma4 1 + (minkowskiMetric 0 1 : ℂ) • sigma4 0 := by
  intro h
  have h01 := congrFun₂ h 0 1
  simp [sigma4_zero, sigma4_one, minkowskiMetric_apply, TauCeti.minkowskiDual_def,
    pauli_apply] at h01

/-- Contrast with Erratum 1: the repaired sesquilinear law holds verbatim at `(0, 1, 0)`. -/
theorem erratum_lie_algebra_commutator_sigma4_repair :
    Complex.I • (lorentzGenHalfZero 0 1 * sigma4 0 - sigma4 0 * (lorentzGenHalfZero 0 1)ᴴ) =
      -(minkowskiMetric 0 0 : ℂ) • sigma4 1 + (minkowskiMetric 0 1 : ℂ) • sigma4 0 :=
  lorentzGenHalfZero_sesquilinear_sigma4 0 1 0

/-! ### 2. Erratum 2: Missing `(-1)^{2K}` Sign in Mass-Shell Momentum Contraction -/

/-- Under the mostly-plus metric `g = diag(-1, 1, 1, 1)`, at rest `p = (m, 0, 0, 0)` we have
`p_0 = -m`, so the un-signed rank-1 contraction `m⁻¹ ∑ μ, p_μ σ^μ` equals `-σ^0`. -/
theorem erratum_spinSum_formula_rest_value {m : ℝ} (hm : 0 < m) :
    ((m : ℂ)⁻¹) • (∑ μ : Fin 4, (lowerIndex (massShellVec m 0) μ : ℂ) • sigma4 μ) =
      -sigma4 0 := by
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [massShellVec_zero hm.le, Fin.sum_univ_four]
  simp only [lowerIndex_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide,
    restMomentum_zero hm.le, restMomentum_one hm.le, restMomentum_two hm.le,
    restMomentum_three hm.le, Complex.ofReal_zero, zero_smul, add_zero]
  rw [Complex.ofReal_neg, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hmC, one_smul]

/-- Counterexample to the un-signed mass-shell polynomial formula at `K = 1/2` (`2K = 1`) and rest
momentum `p = (m, 0, 0, 0)`: `m⁻¹ ∑ μ, p_μ σ^μ ≠ σ^0`. -/
theorem erratum_spinSum_formula_missing_sign {m : ℝ} (hm : 0 < m) :
    ((m : ℂ)⁻¹) • (∑ μ : Fin 4, (lowerIndex (massShellVec m 0) μ : ℂ) • sigma4 μ) ≠
      sigma4 0 := by
  rw [erratum_spinSum_formula_rest_value hm]
  intro h
  have h00 := congrFun₂ h 0 0
  simp [sigma4_zero] at h00
  norm_num at h00

/-- Inserting the missing factor `(-1)^{2K} = (-1)^1` restores the rest-frame value `σ^0`. -/
theorem erratum_spinSum_formula_repaired {m : ℝ} (hm : 0 < m) :
    ((-1 : ℂ) ^ (1 : ℕ) * (m : ℂ)⁻¹) •
        (∑ μ : Fin 4, (lowerIndex (massShellVec m 0) μ : ℂ) • sigma4 μ) =
      sigma4 0 := by
  rw [mul_smul, erratum_spinSum_formula_rest_value hm]
  simp

/-! ### 3. Erratum 3: Necessity of `‖c‖ = 1` in the Spin-Statistics Theorem -/

/-- Canonical scalar `(0, 0)` rest-frame intertwiner on `Fin 1 × Fin 1` by `Fin 1` with entry `1`.
-/
def uScalar : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `uScalar`. -/
theorem uScalar_def : uScalar = Matrix.of fun (_ : Fin 1 × Fin 1) (_ : Fin 1) ↦ (1 : ℂ) := by
  rfl

@[simp]
theorem uScalar_apply (p : Fin 1 × Fin 1) (q : Fin 1) : uScalar p q = 1 := by
  rfl

/-- `uScalar` is an isometric rest-frame intertwiner for the massive scalar field `(0, 0)`, `j = 0`.
-/
theorem isIsometricRestIntertwiner_uScalar : IsIsometricRestIntertwiner 0 0 0 uScalar := by
  refine ⟨fun U ↦ ?_, ?_⟩
  · ext ⟨a, b⟩ q
    have ha : a = 0 := Fin.eq_zero a
    have hb : b = 0 := Fin.eq_zero b
    have hq : q = 0 := Fin.eq_zero q
    subst ha; subst hb; subst hq
    simp [Matrix.mul_apply, repABMatrix_apply, repSpinMatrix_zero, uScalar_apply,
      Fintype.sum_prod_type]
  · ext p q
    have hp : p = 0 := Fin.eq_zero p
    have hq : q = 0 := Fin.eq_zero q
    subst hp; subst hq
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, uScalar_apply]

/-- Counterexample showing that `‖c‖ = 1` cannot be omitted from Theorem 3.2: for the massive
scalar field `(0, 0)` with bosonic sign `σ = 1`, `κ = 1`, and `c = 2` (so `λ = (-1)^0 κ c = 2`),
microscopic causality on the concrete Fock free field fails. -/
theorem erratum_spin_statistics_unimodular_required {m : ℝ} (hm : 0 < m) :
    ¬ SatisfiesMicroscopicCausality hm uScalar uScalar 1 1 2 1 2 := by
  rw [satisfiesMicroscopicCausality_iff hm isIsometricRestIntertwiner_uScalar
    isIsometricRestIntertwiner_uScalar (Or.inl rfl)]
  norm_num

/-- Equal-time variant of `erratum_spin_statistics_unimodular_required`: the scalar field with
`σ = 1`, `κ = 1`, and `λ = 2` also violates equal-time microscopic causality. -/
theorem erratum_spin_statistics_unimodular_equalTime_required {m : ℝ} (hm : 0 < m) :
    ¬ SatisfiesEqualTimeCausality hm uScalar uScalar 1 1 2 1 2 := by
  rw [satisfiesEqualTimeCausality_iff hm isIsometricRestIntertwiner_uScalar
    isIsometricRestIntertwiner_uScalar]
  norm_num

/-- Direct corollary of the repaired `spin_statistics_theorem`: the scalar configuration with
`σ = 1`, `κ = 1`, and `λ = 2 = (-1)^0 * 1 * 2` satisfies the un-constrained ratio relation with
`c = 2`, yet fails microscopic causality because `‖2‖ ≠ 1`. -/
theorem erratum_spin_statistics_unimodular_via_theorem {m : ℝ} (hm : 0 < m) :
    (1 : ℂ) = (-1 : ℂ) ^ (0 : ℕ) ∧
      (∃ c : ℂ, ∀ _ : Unit, (2 : ℂ) = (-1 : ℂ) ^ (0 : ℕ) * 1 * c) ∧
      ¬ (∀ _ _ : Unit,
        SatisfiesMicroscopicCausality hm uScalar uScalar 1 1 2 1 2) := by
  refine ⟨by norm_num, ⟨2, fun _ ↦ by norm_num⟩, ?_⟩
  intro hAll
  have hcg : IsClebschGordanHalfInt 0 0 0 := example_massive_scalar_boson.1
  have hrep := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ hcg)
    (fun _ ↦ uScalar) (fun _ ↦ isIsometricRestIntertwiner_uScalar) 1 (Or.inl rfl)
    (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ one_ne_zero)).mp hAll
  rcases hrep.2 with ⟨c, hc_norm, hc_eq⟩
  have hc2 : c = 2 := by
    have h0 := hc_eq ()
    simpa using h0.symm
  rw [hc2] at hc_norm
  norm_num at hc_norm

/-! ### 4. Erratum 4: Intrinsic Minus Sign on the `(1/2, 1/2)` Spin-0 Singlet -/

/-- Explicit isometric spin-0 singlet intertwiner inside `(1/2, 1/2)`, with nonzero entries
`(0, 1) ↦ 1 / √2` and `(1, 0) ↦ -1 / √2`. -/
def uSinglet : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ :=
  Matrix.of fun p _ ↦
    if p = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else if p = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
    else 0

/-- Definitional unfolding of `uSinglet`. -/
theorem uSinglet_def :
    uSinglet = Matrix.of fun (p : Fin 2 × Fin 2) (_ : Fin 1) ↦
      if p = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if p = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := by
  rfl

@[simp]
theorem uSinglet_apply (p : Fin 2 × Fin 2) (q : Fin 1) :
    uSinglet p q =
      if p = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if p = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0 := by
  rfl

private lemma inv_sqrt_two_ne_zero : (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Non-vacuity witness: `uSinglet` is an isometric rest-frame `SU(2)`-intertwiner from spin `0`
into `(1/2, 1/2)`. -/
theorem isIsometricRestIntertwiner_uSinglet : IsIsometricRestIntertwiner 1 1 0 uSinglet := by
  refine ⟨fun U ↦ ?_, ?_⟩
  · let A : Matrix.SpecialLinearGroup (Fin 2) ℂ := Matrix.specialUnitaryGroup.toSL U
    have hdet : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 1 -
        (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]
      exact A.2
    ext ⟨i, j⟩ q
    have hq : q = 0 := Fin.eq_zero q
    subst hq
    simp only [Matrix.mul_apply, repABMatrix_apply, conjTransposeInvSL_toSL, repSpinMatrix_one,
      repSpinMatrix_zero, Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
      Matrix.one_apply_eq, mul_one, uSinglet_apply]
    change (∑ x : Fin 2, ∑ y : Fin 2,
        (A : Matrix (Fin 2) (Fin 2) ℂ) i x * (A : Matrix (Fin 2) (Fin 2) ℂ) j y *
          (if (x, y) = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
            else if (x, y) = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) =
      if (i, j) = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else if (i, j) = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0
    simp only [Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, ↓reduceIte, mul_zero, zero_add, add_zero, mul_neg]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      zero_ne_one, one_ne_zero, and_self, and_false, false_and, ↓reduceIte]
    · ring
    · linear_combination (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * hdet
    · linear_combination -((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ * hdet)
    · ring
  · ext p q
    have hp : p = 0 := Fin.eq_zero p
    have hq : q = 0 := Fin.eq_zero q
    subst hp; subst hq
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      uSinglet_apply, Matrix.one_apply_eq]
    change (∑ x : Fin 2, ∑ y : Fin 2,
        star (if (x, y) = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          else if (x, y) = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0) *
        (if (x, y) = (0, 1) then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
          else if (x, y) = (1, 0) then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else 0)) = 1
    simp only [Fin.sum_univ_two, Prod.mk.injEq, Fin.isValue, zero_ne_one, one_ne_zero, and_self,
      and_false, false_and, ↓reduceIte, star_zero, mul_zero, zero_add, add_zero, star_neg,
      neg_mul_neg]
    have hstar : star (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by simp
    rw [hstar, inv_sqrt_two_mul_self]
    norm_num

/-- On the explicit spin-0 singlet `uSinglet`, the factor-swap matrix acts by `-1`, refuting
`Ω_{CD} u^{CD}(0) = u^{DC}(0)`. -/
theorem erratum_swapIntertwiner_singlet_sign :
    swapIntertwiner 1 1 * uSinglet = (-1 : ℂ) • uSinglet ∧
      swapIntertwiner 1 1 * uSinglet ≠ uSinglet := by
  have hneg : swapIntertwiner 1 1 * uSinglet = (-1 : ℂ) • uSinglet := by
    ext ⟨i, j⟩ q
    have hq : q = 0 := Fin.eq_zero q
    subst hq
    simp only [Matrix.mul_apply, swapIntertwiner_apply, uSinglet_apply, Matrix.smul_apply,
      smul_eq_mul, Fintype.sum_prod_type]
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨hneg, ?_⟩
  intro heq
  have h01 := congrFun₂ (hneg.symm.trans heq) (0, 1) 0
  simp only [Matrix.smul_apply, smul_eq_mul, uSinglet_apply, ↓reduceIte, neg_one_mul] at h01
  have h2 : (2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = 0 := by
    calc (2 : ℂ) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹
        = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ + (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by ring
      _ = -(((Real.sqrt 2 : ℝ) : ℂ))⁻¹ + (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by
            conv_lhs => arg 1; rw [← h01]
      _ = 0 := neg_add_cancel _
  exact (mul_ne_zero (by norm_num) inv_sqrt_two_ne_zero) h2

/-- Intrinsic sign obstruction: for EVERY isometric spin-0 singlet intertwiner `u` inside
`(1/2, 1/2)`, we have `Ω_{1/2, 1/2} u = -u` and `Ω_{1/2, 1/2} u ≠ u`. -/
theorem erratum_swapIntertwiner_all_singlet_intertwiners
    {u : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ}
    (hu : IsIsometricRestIntertwiner 1 1 0 u) :
    swapIntertwiner 1 1 * u = (-1 : ℂ) • u ∧ swapIntertwiner 1 1 * u ≠ u := by
  obtain ⟨η, hη_norm, hη_eq⟩ :=
    exists_unit_phase_swapIntertwiner_mul isIsometricRestIntertwiner_uSinglet hu
  have hη_ne : η ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hη_norm
    norm_num at hη_norm
  have hscale : η • (swapIntertwiner 1 1 * u) = η • ((-1 : ℂ) • u) := by
    calc η • (swapIntertwiner 1 1 * u)
        = swapIntertwiner 1 1 * (η • u) := (Matrix.mul_smul _ _ _).symm
      _ = swapIntertwiner 1 1 * (swapIntertwiner 1 1 * uSinglet) := by rw [← hη_eq]
      _ = swapIntertwiner 1 1 * ((-1 : ℂ) • uSinglet) := by
            rw [erratum_swapIntertwiner_singlet_sign.1]
      _ = (-1 : ℂ) • (swapIntertwiner 1 1 * uSinglet) := Matrix.mul_smul _ _ _
      _ = (-1 : ℂ) • (η • u) := by rw [hη_eq]
      _ = η • ((-1 : ℂ) • u) := smul_comm _ _ _
  have hneg : swapIntertwiner 1 1 * u = (-1 : ℂ) • u := by
    have hinv := congrArg (fun M ↦ η⁻¹ • M) hscale
    simpa [smul_smul, inv_mul_cancel₀ hη_ne] using hinv
  refine ⟨hneg, ?_⟩
  intro heq
  have hu0 : u = 0 := by
    have h2 : (2 : ℂ) • u = 0 := by
      calc (2 : ℂ) • u = u + u := by rw [two_smul]
        _ = (-1 : ℂ) • u + u := by rw [← hneg, heq]
        _ = 0 := by simp
    have hinv := congrArg (fun M ↦ (2 : ℂ)⁻¹ • M) h2
    simpa [smul_smul] using hinv
  have h1 := congrFun₂ hu.2 0 0
  simp [hu0] at h1

/-- Exact phase-adjusted relation for the spin-0 singlet: `η = -1` produces an overall minus sign
in Proposition 4.2 for every 3-momentum `p`. -/
theorem twistedSpinSum_uSinglet_eq_neg {m : ℝ} (hm : 0 < m) (p : Fin 3 → ℝ) :
    twistedSpinSum hm uSinglet uSinglet p =
      -(((2 * m : ℂ)⁻¹) • (spinSum hm uSinglet uSinglet p * (swapIntertwiner 1 1)ᴴ)) := by
  have h := twistedSpinSum_eq_phase_mul_spinSum_mul_swap hm uSinglet (η := -1) (by simp)
    erratum_swapIntertwiner_singlet_sign.1 p
  simpa [div_eq_mul_inv, neg_smul] using h

/-- Counterexample to the unadjusted Proposition 4.2 identity (`η = 1`): at rest `p = 0` for the
`(1/2, 1/2)` spin-0 singlet `uSinglet`, `Π(0) ≠ (2m)⁻¹ π(0) Ωᴴ` (they differ by `-1` and are
nonzero). -/
theorem erratum_prop_4_2_singlet_sign {m : ℝ} (hm : 0 < m) :
    twistedSpinSum hm uSinglet uSinglet 0 ≠
      ((2 * m : ℂ)⁻¹) • (spinSum hm uSinglet uSinglet 0 * (swapIntertwiner 1 1)ᴴ) := by
  intro heq
  have hneg := twistedSpinSum_uSinglet_eq_neg hm 0
  rw [← heq] at hneg
  have h01 := congrFun₂ hneg (0, 1) (0, 1)
  simp only [twistedSpinSum_zero, Matrix.neg_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_one, uSinglet_apply, ↓reduceIte] at h01
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ = (((Real.sqrt 2 : ℝ) : ℂ))⁻¹ := by simp
  rw [hstar, inv_sqrt_two_mul_self] at h01
  norm_num at h01

/-! ### 6. Erratum 6: Unsymmetrized, Non-Traceless Candidate `g^{μσ} g^{νρ}` -/

/-- The raw rank-2 tensor `(T^{μρ})^{νσ} = g^{μσ} g^{νρ}` printed in Section 4.2. -/
def paperRawVecT (μ ρ ν σ : Fin 4) : ℂ :=
  (minkowskiMetric μ σ : ℂ) * (minkowskiMetric ν ρ : ℂ)

/-- Definitional unfolding of `paperRawVecT`. -/
theorem paperRawVecT_def (μ ρ ν σ : Fin 4) :
    paperRawVecT μ ρ ν σ = (minkowskiMetric μ σ : ℂ) * (minkowskiMetric ν ρ : ℂ) := by
  rfl

@[simp]
theorem paperRawVecT_apply (μ ρ ν σ : Fin 4) :
    paperRawVecT μ ρ ν σ = (minkowskiMetric μ σ : ℂ) * (minkowskiMetric ν ρ : ℂ) := by
  rfl

/-- Matrix-valued rank-2 tensor packaging `paperRawVecT` for testing `IsSymmetricTensor` and
`IsMinkowskiTraceless`. -/
def paperRawVecTMatrix (μ : Fin 2 → Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ν σ ↦ paperRawVecT (μ 0) (μ 1) ν σ

/-- Definitional unfolding of `paperRawVecTMatrix`. -/
theorem paperRawVecTMatrix_def (μ : Fin 2 → Fin 4) :
    paperRawVecTMatrix μ = Matrix.of fun ν σ ↦ paperRawVecT (μ 0) (μ 1) ν σ := by
  rfl

@[simp]
theorem paperRawVecTMatrix_apply (μ : Fin 2 → Fin 4) (ν σ : Fin 4) :
    paperRawVecTMatrix μ ν σ = paperRawVecT (μ 0) (μ 1) ν σ := by
  rfl

/-- `paperRawVecT` fails symmetry in `(μ, ρ)`: at `(ν, σ) = (1, 0)`, exchanging `(0, 1)` sends
`-1` to `0`. -/
theorem erratum_raw_vec_T_not_symmetric :
    paperRawVecT 0 1 1 0 ≠ paperRawVecT 1 0 1 0 := by
  simp [paperRawVecT_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_def]

/-- `paperRawVecT` fails Minkowski tracelessness in `(μ, ρ)`: at `(ν, σ) = (0, 0)`, the Minkowski
trace equals `-1 ≠ 0`. -/
theorem erratum_raw_vec_T_not_traceless :
    ∑ μ : Fin 4, (minkowskiMetric μ μ : ℂ) * paperRawVecT μ μ 0 0 ≠ 0 := by
  rw [Fin.sum_univ_four]
  simp [paperRawVecT_apply, minkowskiMetric_apply, TauCeti.minkowskiDual_def]

/-- `paperRawVecTMatrix` does not satisfy `IsSymmetricTensor`. -/
theorem erratum_raw_vec_T_not_symmetric_tensor : ¬ IsSymmetricTensor paperRawVecTMatrix := by
  intro hsym
  have h := congrFun₂ (hsym (Equiv.swap (0 : Fin 2) 1) ![0, 1]) 1 0
  have hcomp0 : ((![0, 1] : Fin 2 → Fin 4) ∘ Equiv.swap (0 : Fin 2) 1) 0 = 1 := rfl
  have hcomp1 : ((![0, 1] : Fin 2 → Fin 4) ∘ Equiv.swap (0 : Fin 2) 1) 1 = 0 := rfl
  simp only [paperRawVecTMatrix_apply, hcomp0, hcomp1, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact erratum_raw_vec_T_not_symmetric h.symm

/-- `paperRawVecTMatrix` does not satisfy `IsMinkowskiTraceless`. -/
theorem erratum_raw_vec_T_not_traceless_tensor : ¬ IsMinkowskiTraceless paperRawVecTMatrix := by
  intro htr
  have h := congrFun₂ (htr le_rfl ![0, 0]) 0 0
  simp [Fin.sum_univ_four, minkowskiMetric_apply, TauCeti.minkowskiDual_def] at h

/-! ### 7. Erratum 7: Mass-Term Sign in the Proca Equation under `(-, +, +, +)` Metric -/

/-- Rest-frame transverse massive spin-1 plane wave polarized along `ν = 3`:
`B^3(x) = exp(i p · x)` with `p = (m, 0, 0, 0)` and `B^ν(x) = 0` for `ν ≠ 3`. -/
def restTransverseProcaWave (m : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) : ℂ :=
  if ν = 3 then Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) else 0

/-- Definitional unfolding of `restTransverseProcaWave`. -/
theorem restTransverseProcaWave_def (m : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    restTransverseProcaWave m x ν =
      if ν = 3 then Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) else 0 := by
  rfl

@[simp]
theorem restTransverseProcaWave_apply (m : ℝ) (x : Fin 4 → ℝ) (ν : Fin 4) :
    restTransverseProcaWave m x ν =
      if ν = 3 then Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) else 0 := by
  rfl

private lemma partialDeriv_zero_fn (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun _ ↦ (0 : ℂ)) x = 0 := by
  rw [partialDeriv_def]
  exact deriv_const (x μ) (0 : ℂ)

private lemma partialDeriv_restTransverseProcaWave_three (m : ℝ) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ restTransverseProcaWave m y 3) x =
      Complex.I * (minkowskiMetric μ μ * restMomentum m μ : ℂ) *
        Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) := by
  have hfn : (fun y ↦ restTransverseProcaWave m y 3) =
      fun y ↦ (1 : ℂ) * Complex.exp (Complex.I * (minkowskiDot (restMomentum m) y : ℂ)) := by
    funext y
    simp [restTransverseProcaWave_apply]
  rw [hfn, partialDeriv_exp_pos]
  simp

private lemma partialDeriv_restTransverseProcaWave_three_ne_zero {m : ℝ} (hm : 0 ≤ m)
    {μ : Fin 4} (hμ : μ ≠ 0) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ restTransverseProcaWave m y 3) x = 0 := by
  rw [partialDeriv_restTransverseProcaWave_three]
  fin_cases μ
  · exact absurd rfl hμ
  · simp [restMomentum_one hm]
  · simp [restMomentum_two hm]
  · simp [restMomentum_three hm]

private lemma partialDeriv_restTransverseProcaWave_ne_three (m : ℝ) (μ : Fin 4) {ν : Fin 4}
    (hν : ν ≠ 3) (x : Fin 4 → ℝ) :
    partialDeriv μ (fun y ↦ restTransverseProcaWave m y ν) x = 0 := by
  have hfn : (fun y ↦ restTransverseProcaWave m y ν) = fun _ ↦ (0 : ℂ) := by
    funext y
    simp [restTransverseProcaWave_apply, hν]
  rw [hfn]
  exact partialDeriv_zero_fn μ x

/-- `restTransverseProcaWave m` satisfies the Lorenz condition `∂_μ B^μ = 0`. -/
theorem restTransverseProcaWave_lorenz {m : ℝ} (hm : 0 < m) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, partialDeriv μ (fun y ↦ restTransverseProcaWave m y μ) x = 0 := by
  rw [Fin.sum_univ_four,
    partialDeriv_restTransverseProcaWave_ne_three m 0 (by decide) x,
    partialDeriv_restTransverseProcaWave_ne_three m 1 (by decide) x,
    partialDeriv_restTransverseProcaWave_ne_three m 2 (by decide) x,
    partialDeriv_restTransverseProcaWave_three_ne_zero hm.le (by decide) x]
  simp

/-- `restTransverseProcaWave m` satisfies the massive Klein–Gordon equation
`∂_μ ∂^μ B^ν = +m² B^ν` under metric `g = diag(-1, 1, 1, 1)`. -/
theorem restTransverseProcaWave_kleinGordon {m : ℝ} (hm : 0 < m) (x : Fin 4 → ℝ) (ν : Fin 4) :
    ∑ μ : Fin 4,
        partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
            partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y) x =
      (m : ℂ) ^ 2 * restTransverseProcaWave m x ν := by
  by_cases hν : ν = 3
  · subst hν
    rw [Fin.sum_univ_four]
    have h1 : (fun y ↦ (minkowskiMetric 1 1 : ℂ) *
        partialDeriv 1 (fun z ↦ restTransverseProcaWave m z 3) y) = fun _ ↦ 0 := by
      funext y
      rw [partialDeriv_restTransverseProcaWave_three_ne_zero hm.le (by decide) y, mul_zero]
    have h2 : (fun y ↦ (minkowskiMetric 2 2 : ℂ) *
        partialDeriv 2 (fun z ↦ restTransverseProcaWave m z 3) y) = fun _ ↦ 0 := by
      funext y
      rw [partialDeriv_restTransverseProcaWave_three_ne_zero hm.le (by decide) y, mul_zero]
    have h3 : (fun y ↦ (minkowskiMetric 3 3 : ℂ) *
        partialDeriv 3 (fun z ↦ restTransverseProcaWave m z 3) y) = fun _ ↦ 0 := by
      funext y
      rw [partialDeriv_restTransverseProcaWave_three_ne_zero hm.le (by decide) y, mul_zero]
    have h0 : (fun y ↦ (minkowskiMetric 0 0 : ℂ) *
        partialDeriv 0 (fun z ↦ restTransverseProcaWave m z 3) y) =
        fun y ↦ (Complex.I * (m : ℂ)) *
          Complex.exp (Complex.I * (minkowskiDot (restMomentum m) y : ℂ)) := by
      funext y
      rw [partialDeriv_restTransverseProcaWave_three]
      simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, restMomentum_zero hm.le]
    rw [h0, h1, h2, h3, partialDeriv_zero_fn, partialDeriv_zero_fn, partialDeriv_zero_fn,
      partialDeriv_exp_pos]
    simp only [minkowskiMetric_apply, TauCeti.minkowskiDual_def, restMomentum_zero hm.le,
      Fin.isValue, ↓reduceIte, add_zero, restTransverseProcaWave_apply]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc Complex.I * (((-1 : ℝ) : ℂ) * (m : ℂ)) *
            (Complex.I * (m : ℂ) *
              Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)))
        = -(Complex.I ^ 2) * (m : ℂ) ^ 2 *
            Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) := by
              push_cast; ring
      _ = (m : ℂ) ^ 2 * Complex.exp (Complex.I * (minkowskiDot (restMomentum m) x : ℂ)) := by
            rw [hI2]; ring
  · simp only [restTransverseProcaWave_apply, hν, ↓reduceIte, partialDeriv_zero_fn, mul_zero,
      Finset.sum_const_zero]

/-- `restTransverseProcaWave m` satisfies the repaired Proca equation
`∂_μ(∂^μ B^ν - ∂^ν B^μ) - m² B^ν = 0` for all `x` and `ν`. -/
theorem restTransverseProcaWave_proca_repaired {m : ℝ} (hm : 0 < m)
    (x : Fin 4 → ℝ) (ν : Fin 4) :
    (∑ μ : Fin 4,
        partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
              partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y -
            (minkowskiMetric ν ν : ℂ) *
              partialDeriv ν (fun z ↦ restTransverseProcaWave m z μ) y) x) -
      (m : ℂ) ^ 2 * restTransverseProcaWave m x ν = 0 := by
  have hcross : ∀ μ : Fin 4,
      partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
              partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y -
            (minkowskiMetric ν ν : ℂ) *
              partialDeriv ν (fun z ↦ restTransverseProcaWave m z μ) y) x =
        partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
            partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y) x := by
    intro μ
    by_cases hμ : μ = 3
    · subst hμ
      by_cases hν : ν = 0
      · subst hν
        have hfn1 : (fun y ↦ (minkowskiMetric 3 3 : ℂ) *
            partialDeriv 3 (fun z ↦ restTransverseProcaWave m z 0) y) = fun _ ↦ 0 := by
          funext y
          rw [partialDeriv_restTransverseProcaWave_ne_three m 3 (by decide) y, mul_zero]
        have hfn2 : (fun y ↦ (minkowskiMetric 3 3 : ℂ) *
            partialDeriv 3 (fun z ↦ restTransverseProcaWave m z 0) y -
            (minkowskiMetric 0 0 : ℂ) *
              partialDeriv 0 (fun z ↦ restTransverseProcaWave m z 3) y) =
            fun y ↦ (-(Complex.I * (m : ℂ))) *
              Complex.exp (Complex.I * (minkowskiDot (restMomentum m) y : ℂ)) := by
          funext y
          rw [partialDeriv_restTransverseProcaWave_ne_three m 3 (by decide) y,
            partialDeriv_restTransverseProcaWave_three]
          simp [minkowskiMetric_apply, TauCeti.minkowskiDual_def, restMomentum_zero hm.le]
        rw [hfn1, hfn2, partialDeriv_zero_fn, partialDeriv_exp_pos]
        simp [restMomentum_three hm.le]
      · have hfn : (fun y ↦ (minkowskiMetric 3 3 : ℂ) *
            partialDeriv 3 (fun z ↦ restTransverseProcaWave m z ν) y -
            (minkowskiMetric ν ν : ℂ) *
              partialDeriv ν (fun z ↦ restTransverseProcaWave m z 3) y) =
            fun y ↦ (minkowskiMetric 3 3 : ℂ) *
              partialDeriv 3 (fun z ↦ restTransverseProcaWave m z ν) y := by
          funext y
          rw [partialDeriv_restTransverseProcaWave_three_ne_zero hm.le hν y, mul_zero, sub_zero]
        rw [hfn]
    · have hfn : (fun y ↦ (minkowskiMetric μ μ : ℂ) *
          partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y -
          (minkowskiMetric ν ν : ℂ) *
            partialDeriv ν (fun z ↦ restTransverseProcaWave m z μ) y) =
          fun y ↦ (minkowskiMetric μ μ : ℂ) *
            partialDeriv μ (fun z ↦ restTransverseProcaWave m z ν) y := by
        funext y
        rw [partialDeriv_restTransverseProcaWave_ne_three m ν hμ y, mul_zero, sub_zero]
      rw [hfn]
  simp_rw [hcross]
  rw [restTransverseProcaWave_kleinGordon hm, sub_self]

/-- Counterexample to the `+ m²` Proca equation printed under metric `g = diag(-1, 1, 1, 1)`:
for any `m > 0`, the on-shell transverse massive spin-1 plane wave `restTransverseProcaWave m`
evaluates the printed Proca operator at `x = 0, ν = 3` to `2 m² ≠ 0`. -/
theorem erratum_proca_plus_sign_fails {m : ℝ} (hm : 0 < m) :
    (∑ μ : Fin 4,
        partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
              partialDeriv μ (fun z ↦ restTransverseProcaWave m z 3) y -
            (minkowskiMetric 3 3 : ℂ) *
              partialDeriv 3 (fun z ↦ restTransverseProcaWave m z μ) y) 0) +
      (m : ℂ) ^ 2 * restTransverseProcaWave m 0 3 ≠ 0 := by
  have hrep := restTransverseProcaWave_proca_repaired hm 0 3
  have hsum :
      (∑ μ : Fin 4,
        partialDeriv μ
          (fun y ↦ (minkowskiMetric μ μ : ℂ) *
              partialDeriv μ (fun z ↦ restTransverseProcaWave m z 3) y -
            (minkowskiMetric 3 3 : ℂ) *
              partialDeriv 3 (fun z ↦ restTransverseProcaWave m z μ) y) 0) =
      (m : ℂ) ^ 2 * restTransverseProcaWave m 0 3 := sub_eq_zero.mp hrep
  rw [hsum]
  have hB0 : restTransverseProcaWave m 0 3 = 1 := by
    simp [restTransverseProcaWave_apply, minkowskiDot_eq]
  rw [hB0, mul_one]
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (m : ℂ) ^ 2 + (m : ℂ) ^ 2 = (2 : ℂ) * (m : ℂ) ^ 2 := by ring
  rw [h2]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hmC)

end Papers.arxiv_2304_11394
