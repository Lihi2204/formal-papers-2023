module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Correa, Andreas Fring, Octavio
   Quintana, "Infinite affine, hyperbolic and Lorentzian Weyl groups with their associated
   Calogero models", arXiv:2307.02613, https://arxiv.org/abs/2307.02613, DOI:
   https://doi.org/10.1088/1751-8121/ad1d8f. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02613.A3Invariants

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# `(A₃)_{-2}` Bipartite Eigenbasis and Vanishing of Odd-Degree Weyl Invariants (§3.1)

This module formalizes the `ℂ⁶` Coxeter/Cartan eigenbasis and odd-degree vanishing theorem from
Subsection 3.1 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Complexified coordinate action**: lifts `IsA3WeylInvariant P` algebraically from `ℝ⁶` to `ℂ⁶`
   (`a3ExtCoordReflC`, `a3WeylInvariant_sigmaL'_sigmaMinus`).
2. **`(σ_{L'}, σ_-)` eigenbasis `a3EigVec`**: constructs the six eigenvectors `q₀, …, q₅` of
   `σ_{L'}` with eigenvalues `μ = (z₁², z₂², -1, -1, z₂⁻², z₁⁻²)` (Eqs. (657–662)) and proves
   linear independence (`a3EigVec_linearIndependent`) and surjectivity (`a3EigVec_surjective`).
3. **Vanishing of all odd-degree invariants**: proves every homogeneous odd-degree Weyl invariant
   vanishes identically (`a3Invariant_odd`), and exports the exponent constraints for degree `4`.

## Source correspondence

* `LorentzianWeyl.tex` §3.1 (Eqs. (657–667)).
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Matrix MvPolynomial
open scoped Matrix

/-! ### Complexified coordinate reflections and invariance lifting -/

private lemma map_intCast_refl_sqC (i : Fin 6) :
    (Matrix.reflMatrix a3ExtCartanMatrix i).map (Int.cast : ℤ → ℂ) *
      (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast = 1 := by
  have h : (Matrix.reflMatrix a3ExtCartanMatrix i *
      Matrix.reflMatrix a3ExtCartanMatrix i).map (Int.cast : ℤ → ℂ) =
      (1 : Matrix (Fin 6) (Fin 6) ℂ) := by
    rw [a3ExtReflMatrix_sq i]
    ext a b
    simp [Matrix.one_apply]
  rw [← h]
  ext a b
  simp [Matrix.mul_apply]

/-- Complexified simple coordinate reflection `σ_i` on `Fin 6 → ℂ`. -/
noncomputable def a3ExtCoordReflC (i : Fin 6) : (Fin 6 → ℂ) ≃ₗ[ℂ] (Fin 6 → ℂ) where
  toFun z := (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ z
  invFun z := (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ z
  map_add' x y := Matrix.mulVec_add _ x y
  map_smul' c x := Matrix.mulVec_smul _ c x
  left_inv z := by
    dsimp only; rw [Matrix.mulVec_mulVec, map_intCast_refl_sqC i, Matrix.one_mulVec]
  right_inv z := by
    dsimp only; rw [Matrix.mulVec_mulVec, map_intCast_refl_sqC i, Matrix.one_mulVec]

theorem a3ExtCoordReflC_apply (i : Fin 6) (z : Fin 6 → ℂ) :
    a3ExtCoordReflC i z = (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast *ᵥ z := (rfl)

theorem a3WeylInvariant_complex {P : MvPolynomial (Fin 6) ℝ} (hinv : IsA3WeylInvariant P) :
    ∀ (i : Fin 6) (z : Fin 6 → ℂ),
      (P.map (algebraMap ℝ ℂ)).eval (a3ExtCoordReflC i z) = (P.map (algebraMap ℝ ℂ)).eval z := by
  intro i z
  let linR : Fin 6 → MvPolynomial (Fin 6) ℝ := fun k ↦
    ∑ j : Fin 6, MvPolynomial.C (((Matrix.reflMatrix a3ExtCartanMatrix i) k j : ℤ) : ℝ) * X j
  have heval_aevalR : ∀ (Q : MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ),
      (MvPolynomial.aeval linR Q).eval x = Q.eval (a3ExtCoordRefl i x) := by
    intro Q x
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k ih =>
      simp only [map_mul, aeval_X, eval_X, ih, linR, map_sum, eval_C, a3ExtCoordRefl_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
  have hpolyR : MvPolynomial.aeval linR P = P := by
    apply MvPolynomial.funext
    intro x
    rw [heval_aevalR]
    exact (isA3WeylInvariant_iff_simpleRefl P).mp hinv i x
  let linC : Fin 6 → MvPolynomial (Fin 6) ℂ := fun k ↦
    ∑ j : Fin 6, MvPolynomial.C (((Matrix.reflMatrix a3ExtCartanMatrix i) k j : ℤ) : ℂ) * X j
  have hlin_map : ∀ k : Fin 6, (linR k).map (algebraMap ℝ ℂ) = linC k := by
    intro k
    simp only [linR, linC, map_sum, map_mul, map_X, map_intCast]
  have hcomm : ∀ (Q : MvPolynomial (Fin 6) ℝ),
      (MvPolynomial.aeval linR Q).map (algebraMap ℝ ℂ) =
        MvPolynomial.aeval linC (Q.map (algebraMap ℝ ℂ)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k ih => simp only [map_mul, aeval_X, map_X, ih, hlin_map]
  have hpolyC : MvPolynomial.aeval linC (P.map (algebraMap ℝ ℂ)) = P.map (algebraMap ℝ ℂ) := by
    have hmap := congrArg (MvPolynomial.map (algebraMap ℝ ℂ)) hpolyR
    rwa [hcomm P] at hmap
  have hevC : ∀ (Q : MvPolynomial (Fin 6) ℂ),
      (MvPolynomial.aeval linC Q).eval z = Q.eval (a3ExtCoordReflC i z) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p k ih =>
      simp only [map_mul, aeval_X, eval_X, ih, linC, map_sum, eval_C, a3ExtCoordReflC_apply,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
  rw [← hevC (P.map (algebraMap ℝ ℂ)), hpolyC]

theorem a3WeylInvariant_sigmaL'_sigmaMinus {P : MvPolynomial (Fin 6) ℝ}
    (hinv : IsA3WeylInvariant P) (z : Fin 6 → ℂ) :
    (P.map (algebraMap ℝ ℂ)).eval (sigmaL'MatC *ᵥ z) = (P.map (algebraMap ℝ ℂ)).eval z ∧
      (P.map (algebraMap ℝ ℂ)).eval (sigmaMinusMatC *ᵥ z) = (P.map (algebraMap ℝ ℂ)).eval z := by
  have hplus (x : Fin 6 → ℂ) :
      sigmaPlusMatC *ᵥ x = a3ExtCoordReflC 1 (a3ExtCoordReflC 3 (a3ExtCoordReflC 5 x)) := by
    rw [sigmaPlusMatC_def, sigmaPlusMat_def]
    simp only [a3ExtCoordReflC_apply, Matrix.mulVec_mulVec]
    congr 1
    ext a b
    simp [Matrix.mul_apply, mul_assoc]
  have hminus (x : Fin 6 → ℂ) :
      sigmaMinusMatC *ᵥ x = a3ExtCoordReflC 0 (a3ExtCoordReflC 2 (a3ExtCoordReflC 4 x)) := by
    rw [sigmaMinusMatC_def, sigmaMinusMat_def]
    simp only [a3ExtCoordReflC_apply, Matrix.mulVec_mulVec]
    congr 1
    ext a b
    simp [Matrix.mul_apply, mul_assoc]
  have hL (x : Fin 6 → ℂ) :
      sigmaL'MatC *ᵥ x = sigmaMinusMatC *ᵥ (sigmaPlusMatC *ᵥ x) := by
    rw [sigmaL'MatC_def, sigmaMinusMatC_def, sigmaPlusMatC_def, sigmaL'Mat_def]
    rw [Matrix.mulVec_mulVec]
    congr 1
    ext a b
    simp [Matrix.mul_apply]
  have hi := a3WeylInvariant_complex hinv
  have hm (x : Fin 6 → ℂ) :
      (P.map (algebraMap ℝ ℂ)).eval (sigmaMinusMatC *ᵥ x) = (P.map (algebraMap ℝ ℂ)).eval x := by
    rw [hminus, hi 0, hi 2, hi 4]
  have hp (x : Fin 6 → ℂ) :
      (P.map (algebraMap ℝ ℂ)).eval (sigmaPlusMatC *ᵥ x) = (P.map (algebraMap ℝ ℂ)).eval x := by
    rw [hplus, hi 1, hi 3, hi 5]
  exact ⟨by rw [hL, hm, hp], hm z⟩

/-! ### Complex eigenbasis `Q` and eigenvalue parameters -/

/-- Hyperbolic Coxeter eigenvalue parameter `z₁ = (y₁ + √(√3 - 1)) / 2 > 1`. -/
noncomputable def a3Z1Real : ℝ := (a3Y1 + Real.sqrt (Real.sqrt 3 - 1)) / 2

private lemma sqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma a3Z1Real_props :
    1 < a3Z1Real ∧ a3Z1Real ^ 2 - a3Y1 * a3Z1Real + 1 = 0 := by
  have hy1 := a3Y1_bounds.1
  have hs3 : (1 : ℝ) < Real.sqrt 3 := sqrt3_gt1
  have hs : Real.sqrt (Real.sqrt 3 - 1) ^ 2 = Real.sqrt 3 - 1 :=
    Real.sq_sqrt (by linarith)
  have hy1sq : a3Y1 ^ 2 = 3 + Real.sqrt 3 := by
    rw [a3Y1_def]; exact Real.sq_sqrt (by linarith)
  have hzgt : 1 < a3Z1Real := by
    dsimp [a3Z1Real]
    have hnn : 0 ≤ Real.sqrt (Real.sqrt 3 - 1) := Real.sqrt_nonneg _
    linarith
  refine ⟨hzgt, ?_⟩
  dsimp [a3Z1Real]
  have heq : 4 * ((a3Y1 + Real.sqrt (Real.sqrt 3 - 1)) / 2) ^ 2 -
      4 * a3Y1 * ((a3Y1 + Real.sqrt (Real.sqrt 3 - 1)) / 2) + 4 =
      Real.sqrt (Real.sqrt 3 - 1) ^ 2 - a3Y1 ^ 2 + 4 := by ring
  rw [hs, hy1sq] at heq
  linarith

/-- Complexified hyperbolic eigenvalue parameter `z₁ = a3Z1Real`. -/
noncomputable def a3Z1 : ℂ := (a3Z1Real : ℂ)

/-- Complex unit-circle eigenvalue parameter `z₂ = exp(i θ₂)`. -/
noncomputable def a3Z2 : ℂ := Complex.exp (Complex.I * (a3Theta2Real : ℂ))

theorem a3Z1_props :
    a3Z1 ≠ 0 ∧ a3Z1 + a3Z1⁻¹ = (a3Y1 : ℂ) ∧ 1 < ‖a3Z1 ^ 2‖ := by
  obtain ⟨hzgt, hquad⟩ := a3Z1Real_props
  have hzneR : a3Z1Real ≠ 0 := by linarith
  have hzne : a3Z1 ≠ 0 := Complex.ofReal_ne_zero.mpr hzneR
  have hquadC : a3Z1 ^ 2 - (a3Y1 : ℂ) * a3Z1 + 1 = 0 := by
    dsimp [a3Z1]; exact_mod_cast hquad
  have hsum : a3Z1 + a3Z1⁻¹ = (a3Y1 : ℂ) := by
    apply mul_right_cancel₀ hzne
    calc
      (a3Z1 + a3Z1⁻¹) * a3Z1 = a3Z1 ^ 2 + 1 := by field_simp [hzne]
      _ = (a3Y1 : ℂ) * a3Z1 := by linear_combination hquadC
  have hnorm : 1 < ‖a3Z1 ^ 2‖ := by
    dsimp [a3Z1]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  exact ⟨hzne, hsum, hnorm⟩

theorem a3Z2_props :
    a3Z2 ≠ 0 ∧ a3Z2 + a3Z2⁻¹ = (a3Y2 : ℂ) ∧ ‖a3Z2‖ = 1 := by
  have hz2 : a3Z2 ≠ 0 := Complex.exp_ne_zero _
  have hz2_sum : a3Z2 + a3Z2⁻¹ = (a3Y2 : ℂ) := by
    dsimp [a3Z2]
    rw [← Complex.exp_neg]
    have hcos : 2 * Complex.cos (a3Theta2Real : ℂ) = (a3Y2 : ℂ) := by
      rw [← Complex.ofReal_cos, a3Theta2Real_def,
        Real.cos_arccos (by linarith [a3Y2_bounds.1]) (by linarith [a3Y2_bounds.2.1])]
      push_cast; ring
    rw [Complex.cos, mul_div_cancel₀ _ (by norm_num : (2 : ℂ) ≠ 0)] at hcos
    simpa only [show (a3Theta2Real : ℂ) * Complex.I = Complex.I * (a3Theta2Real : ℂ) by ring,
      show -(a3Theta2Real : ℂ) * Complex.I = -(Complex.I * (a3Theta2Real : ℂ)) by ring] using hcos
  have hnorm : ‖a3Z2‖ = 1 := by
    dsimp [a3Z2]
    simp
  exact ⟨hz2, hz2_sum, hnorm⟩

theorem a3Z2_zpow_ne_one {n : ℤ} (hn : n ≠ 0) : a3Z2 ^ n ≠ 1 := by
  intro heq
  dsimp [a3Z2] at heq
  rw [← Complex.exp_int_mul] at heq
  rw [Complex.exp_eq_one_iff] at heq
  obtain ⟨m, hm⟩ := heq
  have hmR : (n : ℝ) * a3Theta2Real = 2 * (m : ℝ) * Real.pi := by
    have hmC : ((n : ℝ) * a3Theta2Real : ℂ) = (2 * (m : ℝ) * Real.pi : ℂ) := by
      refine mul_left_cancel₀ Complex.I_ne_zero ?_
      calc
        Complex.I * ((n : ℝ) * a3Theta2Real : ℂ) = (n : ℂ) * (Complex.I * a3Theta2Real) := by
          push_cast; ring
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = Complex.I * (2 * (m : ℝ) * Real.pi : ℂ) := by push_cast; ring
    exact_mod_cast hmC
  have hnat : (n.natAbs : ℝ) * (2 * a3Theta2Real) =
      ((if 0 ≤ n then 4 * m else -(4 * m)) : ℤ) * Real.pi := by
    rcases le_or_gt 0 n with hge | hlt
    · simp only [hge, ↓reduceIte]
      have hcast : (n.natAbs : ℝ) = (n : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) (Int.natAbs_of_nonneg hge)
      rw [hcast]
      push_cast
      linarith
    · have hnot : ¬(0 ≤ n) := not_le.mpr hlt
      simp only [hnot, ↓reduceIte]
      have hcast : (n.natAbs : ℝ) = -(n : ℝ) := by
        simpa using congrArg (Int.cast : ℤ → ℝ) (Int.ofNat_natAbs_of_nonpos hlt.le)
      rw [hcast]
      push_cast
      linarith
  exact a3Theta2_irrational_mul_pi n.natAbs _ (Int.natAbs_ne_zero.mpr hn) hnat

/-- The six explicit `ℂ⁶` eigenvectors `q₀, …, q₅` of `σ_{L'}` and `σ_-` (Eq. (622)). -/
noncomputable def a3EigVec (j : Fin 6) : Fin 6 → ℂ :=
  let v1 : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY a3Y1 k : ℂ)
  let v2 : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY a3Y2 k : ℂ)
  match j with
  | 0 => a3Z1 • qMinusVec v1 + qPlusVec v1
  | 1 => a3Z2 • qMinusVec v2 + qPlusVec v2
  | 2 => fun k ↦ (a3EigVec2B k : ℂ)
  | 3 => fun k ↦ (a3EigVec2A k : ℂ)
  | 4 => (-a3Z2⁻¹) • qMinusVec v2 - qPlusVec v2
  | 5 => (-a3Z1⁻¹) • qMinusVec v1 - qPlusVec v1

theorem a3EigVec_def (j : Fin 6) :
    a3EigVec j =
      let v1 : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY a3Y1 k : ℂ)
      let v2 : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY a3Y2 k : ℂ)
      match j with
      | 0 => a3Z1 • qMinusVec v1 + qPlusVec v1
      | 1 => a3Z2 • qMinusVec v2 + qPlusVec v2
      | 2 => fun k ↦ (a3EigVec2B k : ℂ)
      | 3 => fun k ↦ (a3EigVec2A k : ℂ)
      | 4 => (-a3Z2⁻¹) • qMinusVec v2 - qPlusVec v2
      | 5 => (-a3Z1⁻¹) • qMinusVec v1 - qPlusVec v1 := (rfl)

/-- The six `σ_{L'}` eigenvalues `μ = (z₁², z₂², -1, -1, z₂⁻², z₁⁻²)`. -/
noncomputable def a3EigMu (j : Fin 6) : ℂ :=
  match j with
  | 0 => a3Z1 ^ 2
  | 1 => a3Z2 ^ 2
  | 2 => -1
  | 3 => -1
  | 4 => (a3Z2 ^ 2)⁻¹
  | 5 => (a3Z1 ^ 2)⁻¹

theorem a3EigMu_def (j : Fin 6) :
    a3EigMu j =
      match j with
      | 0 => a3Z1 ^ 2 | 1 => a3Z2 ^ 2 | 2 => -1
      | 3 => -1 | 4 => (a3Z2 ^ 2)⁻¹ | 5 => (a3Z1 ^ 2)⁻¹ := (rfl)

private lemma a3Cartan_eigC {y : ℝ} (hy : y ^ 4 - 6 * y ^ 2 + 6 = 0) {z : ℂ}
    (hz : z + z⁻¹ = (y : ℂ)) :
    (a3ExtCartanMatrix.map Int.cast) *ᵥ (fun k ↦ (a3CartanEigVecOfY y k : ℂ)) =
      (2 - (z + z⁻¹)) • (fun k ↦ (a3CartanEigVecOfY y k : ℂ)) := by
  have hr := a3CartanEigVecOfY_isEig hy
  rw [hz]
  ext k
  have hk := congrArg (fun r : ℝ ↦ (r : ℂ)) (congrFun hr k)
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.map_apply, Pi.smul_apply,
    smul_eq_mul] at hk ⊢
  push_cast at hk ⊢
  exact hk

private lemma a3EigVec2_sigma :
    sigmaPlusMatC *ᵥ (fun k ↦ (a3EigVec2B k : ℂ)) = (fun k ↦ (a3EigVec2B k : ℂ)) ∧
      sigmaMinusMatC *ᵥ (fun k ↦ (a3EigVec2B k : ℂ)) = -(fun k ↦ (a3EigVec2B k : ℂ)) ∧
      sigmaPlusMatC *ᵥ (fun k ↦ (a3EigVec2A k : ℂ)) = -(fun k ↦ (a3EigVec2A k : ℂ)) ∧
      sigmaMinusMatC *ᵥ (fun k ↦ (a3EigVec2A k : ℂ)) = (fun k ↦ (a3EigVec2A k : ℂ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    rw [sigmaPlusMatC_def, sigmaPlusMat_eq]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3EigVec2B_def]
  · ext k
    rw [sigmaMinusMatC_def, sigmaMinusMat_eq]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3EigVec2B_def]
  · ext k
    rw [sigmaPlusMatC_def, sigmaPlusMat_eq]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3EigVec2A_def]
  · ext k
    rw [sigmaMinusMatC_def, sigmaMinusMat_eq]
    fin_cases k <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, a3EigVec2A_def]

theorem a3EigVec_sigmaL'_eig (j : Fin 6) :
    sigmaL'MatC *ᵥ a3EigVec j = a3EigMu j • a3EigVec j := by
  have ⟨hz1, hz1s, _⟩ := a3Z1_props
  have ⟨hz2, hz2s, _⟩ := a3Z2_props
  have h1 := sigmaL'MatC_eigenvector_of_cartan hz1
    (a3Cartan_eigC a3Y1_bounds.2 hz1s)
  have h2 := sigmaL'MatC_eigenvector_of_cartan hz2
    (a3Cartan_eigC a3Y2_bounds.2.2 hz2s)
  have ⟨hpB, hmB, hpA, hmA⟩ := a3EigVec2_sigma
  have hL : sigmaL'MatC = sigmaMinusMatC * sigmaPlusMatC := by
    rw [sigmaL'MatC_def, sigmaMinusMatC_def, sigmaPlusMatC_def, sigmaL'Mat_def]
    ext a b; simp [Matrix.mul_apply]
  fin_cases j
  · exact h1.1
  · exact h2.1
  · dsimp [a3EigVec, a3EigMu]
    rw [hL, ← Matrix.mulVec_mulVec, hpB, hmB]; simp
  · dsimp [a3EigVec, a3EigMu]
    rw [hL, ← Matrix.mulVec_mulVec, hpA, Matrix.mulVec_neg, hmA]; simp
  · exact h2.2.1
  · exact h1.2.1

private lemma sigmaMinusMatC_sq : sigmaMinusMatC * sigmaMinusMatC = 1 := by
  have hz : sigmaMinusMat * sigmaMinusMat = 1 := sigmaMinusMat_sq
  ext a b
  have hk := congrArg (fun r : ℤ ↦ (r : ℂ)) (congrFun (congrFun hz a) b)
  simp only [sigmaMinusMatC_def, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hk ⊢
  push_cast at hk ⊢
  simpa [apply_ite (Int.cast : ℤ → ℂ)] using hk

theorem a3EigVec_sigmaMinus :
    sigmaMinusMatC *ᵥ a3EigVec 0 = -a3EigVec 5 ∧
    sigmaMinusMatC *ᵥ a3EigVec 5 = -a3EigVec 0 ∧
    sigmaMinusMatC *ᵥ a3EigVec 1 = -a3EigVec 4 ∧
    sigmaMinusMatC *ᵥ a3EigVec 4 = -a3EigVec 1 ∧
    sigmaMinusMatC *ᵥ a3EigVec 2 = -a3EigVec 2 ∧
    sigmaMinusMatC *ᵥ a3EigVec 3 = a3EigVec 3 := by
  have ⟨hz1, hz1s, _⟩ := a3Z1_props
  have ⟨hz2, hz2s, _⟩ := a3Z2_props
  have h05 := (sigmaL'MatC_eigenvector_of_cartan hz1
    (a3Cartan_eigC a3Y1_bounds.2 hz1s)).2.2
  have h14 := (sigmaL'MatC_eigenvector_of_cartan hz2
    (a3Cartan_eigC a3Y2_bounds.2.2 hz2s)).2.2
  have ⟨_, hmB, _, hmA⟩ := a3EigVec2_sigma
  have h50 : sigmaMinusMatC *ᵥ a3EigVec 5 = -a3EigVec 0 := by
    have := congrArg (fun v ↦ sigmaMinusMatC *ᵥ v) h05
    rw [Matrix.mulVec_mulVec, sigmaMinusMatC_sq, Matrix.one_mulVec, Matrix.mulVec_neg] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  have h41 : sigmaMinusMatC *ᵥ a3EigVec 4 = -a3EigVec 1 := by
    have := congrArg (fun v ↦ sigmaMinusMatC *ᵥ v) h14
    rw [Matrix.mulVec_mulVec, sigmaMinusMatC_sq, Matrix.one_mulVec, Matrix.mulVec_neg] at this
    exact neg_eq_iff_eq_neg.mp this.symm
  exact ⟨h05, h50, h14, h41, hmB, hmA⟩

private lemma a3EigVec_nonzero_coords :
    a3EigVec 0 1 ≠ 0 ∧ a3EigVec 1 1 ≠ 0 ∧ a3EigVec 2 0 = -1 ∧
      a3EigVec 3 3 = 1 ∧ a3EigVec 4 1 ≠ 0 ∧ a3EigVec 5 1 ≠ 0 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy1sq : a3Y1 ^ 2 = 3 + Real.sqrt 3 := by
    rw [a3Y1_def]; exact Real.sq_sqrt (by linarith [sqrt3_gt1])
  have hy2sq : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
    rw [a3Y2_def]; exact Real.sq_sqrt (by linarith [hs3_lt])
  have hne1 : (4 * a3Y1 ^ 2 - 6 : ℝ) ≠ 0 := by
    have := sqrt3_gt1; linarith
  have hne2 : (4 * a3Y2 ^ 2 - 6 : ℝ) ≠ 0 := by
    intro h0
    have hsq : Real.sqrt 3 = 3 / 2 := by linarith
    have h := congrArg (· ^ 2) hsq
    rw [hs3] at h
    norm_num at h
  have hne1C : (4 * (a3Y1 : ℂ) ^ 2 - 6 : ℂ) ≠ 0 := by exact_mod_cast hne1
  have hne2C : (4 * (a3Y2 : ℂ) ^ 2 - 6 : ℂ) ≠ 0 := by exact_mod_cast hne2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [a3EigVec, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def] using hne1C
  · simpa [a3EigVec, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def] using hne2C
  · simp [a3EigVec, a3EigVec2B_def]
  · simp [a3EigVec, a3EigVec2A_def]
  · simpa [a3EigVec, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def] using
      neg_ne_zero.mpr hne2C
  · simpa [a3EigVec, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def] using
      neg_ne_zero.mpr hne1C

private lemma a3EigMu_distinct :
    a3EigMu 0 ≠ a3EigMu 1 ∧ a3EigMu 0 ≠ -1 ∧ a3EigMu 0 ≠ a3EigMu 4 ∧ a3EigMu 0 ≠ a3EigMu 5 ∧
    a3EigMu 1 ≠ -1 ∧ a3EigMu 1 ≠ a3EigMu 4 ∧ a3EigMu 1 ≠ a3EigMu 5 ∧
    a3EigMu 4 ≠ -1 ∧ a3EigMu 4 ≠ a3EigMu 5 ∧ a3EigMu 5 ≠ -1 := by
  have ⟨hz1, _, hn1⟩ := a3Z1_props
  have ⟨hz2, _, hn2⟩ := a3Z2_props
  have hn0 : 1 < ‖a3EigMu 0‖ := hn1
  have hn5 : ‖a3EigMu 5‖ < 1 := by
    dsimp [a3EigMu]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hn1
  have hn1' : ‖a3EigMu 1‖ = 1 := by dsimp [a3EigMu]; simp [hn2]
  have hn4' : ‖a3EigMu 4‖ = 1 := by dsimp [a3EigMu]; simp [hn2]
  have hnneg : ‖(-1 : ℂ)‖ = 1 := by simp
  have hne_01 : a3EigMu 0 ≠ a3EigMu 1 := fun h ↦ by rw [h, hn1'] at hn0; linarith
  have hne_0n : a3EigMu 0 ≠ -1 := fun h ↦ by rw [h, hnneg] at hn0; linarith
  have hne_04 : a3EigMu 0 ≠ a3EigMu 4 := fun h ↦ by rw [h, hn4'] at hn0; linarith
  have hne_05 : a3EigMu 0 ≠ a3EigMu 5 := fun h ↦ by rw [h] at hn0; linarith
  have hne_15 : a3EigMu 1 ≠ a3EigMu 5 := fun h ↦ by rw [← h, hn1'] at hn5; linarith
  have hne_45 : a3EigMu 4 ≠ a3EigMu 5 := fun h ↦ by rw [← h, hn4'] at hn5; linarith
  have hne_5n : a3EigMu 5 ≠ -1 := fun h ↦ by rw [h, hnneg] at hn5; linarith
  have hne_1n : a3EigMu 1 ≠ -1 := by
    intro h
    dsimp [a3EigMu] at h
    have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
      have hm := congrArg (· ^ 2) h
      rw [neg_one_sq, ← pow_mul] at hm
      exact_mod_cast hm
    exact a3Z2_zpow_ne_one (by decide) h4
  have hne_4n : a3EigMu 4 ≠ -1 := by
    intro h
    dsimp [a3EigMu] at h
    have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
      have hsq : a3Z2 ^ 2 = -1 := (inv_eq_iff_eq_inv.mp h).trans (by norm_num)
      have hm := congrArg (· ^ 2) hsq
      rw [neg_one_sq, ← pow_mul] at hm
      exact_mod_cast hm
    exact a3Z2_zpow_ne_one (by decide) h4
  have hne_14 : a3EigMu 1 ≠ a3EigMu 4 := by
    intro h
    dsimp [a3EigMu] at h
    have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
      have hm := congrArg (· * a3Z2 ^ 2) h
      have hne0 : a3Z2 ^ 2 ≠ 0 := pow_ne_zero 2 hz2
      rw [inv_mul_cancel₀ hne0, ← pow_add, show (2 + 2 : ℕ) = 4 by rfl] at hm
      exact_mod_cast hm
    exact a3Z2_zpow_ne_one (by decide) h4
  exact ⟨hne_01, hne_0n, hne_04, hne_05, hne_1n, hne_14, hne_15, hne_4n, hne_45, hne_5n⟩

/-- The six eigenvectors `a3EigVec 0..5` form a `ℂ`-linearly independent family in `ℂ⁶`. -/
theorem a3EigVec_linearIndependent : LinearIndependent ℂ a3EigVec := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let T (m : ℂ) (v : Fin 6 → ℂ) : Fin 6 → ℂ := sigmaL'MatC *ᵥ v - m • v
  have hT (m : ℂ) (f : Fin 6 → ℂ) :
      T m (∑ j : Fin 6, f j • a3EigVec j) =
        ∑ j : Fin 6, (f j * (a3EigMu j - m)) • a3EigVec j := by
    dsimp [T]
    rw [Matrix.mulVec_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, a3EigVec_sigmaL'_eig, smul_smul, smul_smul, ← sub_smul]
    congr 1; ring
  have h4 (k₁ k₂ k₃ k₄ : ℂ) :
      ∑ j : Fin 6, (c j * ((a3EigMu j - k₁) * (a3EigMu j - k₂) *
        (a3EigMu j - k₃) * (a3EigMu j - k₄))) • a3EigVec j = 0 := by
    have h := congrArg (fun v ↦ T k₄ (T k₃ (T k₂ (T k₁ v)))) hc
    have ht0 (m : ℂ) : T m 0 = 0 := by dsimp [T]; simp
    rw [ht0, ht0, ht0, ht0] at h
    rw [hT, hT, hT, hT] at h
    simpa only [mul_assoc] using h
  have ⟨h01, h0n, h04, h05, h1n, h14, h15, h4n, h45, h5n⟩ := a3EigMu_distinct
  have ⟨hq0, hq1, hq2, hq3, hq4, hq5⟩ := a3EigVec_nonzero_coords
  have hc0 : c 0 = 0 := by
    have h := h4 (a3EigMu 1) (-1) (a3EigMu 4) (a3EigMu 5)
    rw [Finset.sum_eq_single 0] at h
    · have h1 := congrFun h 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rcases mul_eq_zero.mp h1 with hprod | hq
      · rcases mul_eq_zero.mp hprod with hc0' | hfac
        · exact hc0'
        · exfalso
          simp only [mul_eq_zero, sub_eq_zero] at hfac
          rcases hfac with ((hf | hf) | hf) | hf
          · exact h01 hf
          · exact h0n hf
          · exact h04 hf
          · exact h05 hf
      · exact absurd hq hq0
    · intro j _ hj0
      fin_cases j <;> dsimp only at hj0 ⊢ <;>
        first | exact absurd rfl hj0 | simp [a3EigMu]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hc1 : c 1 = 0 := by
    have h := h4 (a3EigMu 0) (-1) (a3EigMu 4) (a3EigMu 5)
    rw [Finset.sum_eq_single 1] at h
    · have h1 := congrFun h 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rcases mul_eq_zero.mp h1 with hprod | hq
      · rcases mul_eq_zero.mp hprod with hc1' | hfac
        · exact hc1'
        · exfalso
          simp only [mul_eq_zero, sub_eq_zero] at hfac
          rcases hfac with ((hf | hf) | hf) | hf
          · exact h01.symm hf
          · exact h1n hf
          · exact h14 hf
          · exact h15 hf
      · exact absurd hq hq1
    · intro j _ hj1
      fin_cases j <;> dsimp only at hj1 ⊢ <;>
        first | exact absurd rfl hj1 | simp [a3EigMu]
    · intro h0; exact absurd (Finset.mem_univ 1) h0
  have hc4 : c 4 = 0 := by
    have h := h4 (a3EigMu 0) (a3EigMu 1) (-1) (a3EigMu 5)
    rw [Finset.sum_eq_single 4] at h
    · have h1 := congrFun h 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rcases mul_eq_zero.mp h1 with hprod | hq
      · rcases mul_eq_zero.mp hprod with hc4' | hfac
        · exact hc4'
        · exfalso
          simp only [mul_eq_zero, sub_eq_zero] at hfac
          rcases hfac with ((hf | hf) | hf) | hf
          · exact h04.symm hf
          · exact h14.symm hf
          · exact h4n hf
          · exact h45 hf
      · exact absurd hq hq4
    · intro j _ hj4
      fin_cases j <;> dsimp only at hj4 ⊢ <;>
        first | exact absurd rfl hj4 | simp [a3EigMu]
    · intro h0; exact absurd (Finset.mem_univ 4) h0
  have hc5 : c 5 = 0 := by
    have h := h4 (a3EigMu 0) (a3EigMu 1) (-1) (a3EigMu 4)
    rw [Finset.sum_eq_single 5] at h
    · have h1 := congrFun h 1
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rcases mul_eq_zero.mp h1 with hprod | hq
      · rcases mul_eq_zero.mp hprod with hc5' | hfac
        · exact hc5'
        · exfalso
          simp only [mul_eq_zero, sub_eq_zero] at hfac
          rcases hfac with ((hf | hf) | hf) | hf
          · exact h05.symm hf
          · exact h15.symm hf
          · exact h5n hf
          · exact h45.symm hf
      · exact absurd hq hq5
    · intro j _ hj5
      fin_cases j <;> dsimp only at hj5 ⊢ <;>
        first | exact absurd rfl hj5 | simp [a3EigMu]
    · intro h0; exact absurd (Finset.mem_univ 5) h0
  have h23 : c 2 • a3EigVec 2 + c 3 • a3EigVec 3 = 0 := by
    simpa [Fin.sum_univ_six, hc0, hc1, hc4, hc5] using hc
  have hc2 : c 2 = 0 := by
    have hk := congrFun h23 0
    have h30 : a3EigVec 3 0 = 0 := by simp [a3EigVec, a3EigVec2A_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hq2, h30, mul_zero,
      add_zero, mul_neg, mul_one, neg_eq_zero] at hk
    exact hk
  have hc3 : c 3 = 0 := by
    have hk := congrFun h23 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc2, zero_mul, zero_add,
      hq3, mul_one] at hk
    exact hk
  intro i; fin_cases i <;> assumption

/-- Complex eigenbasis of `ℂ⁶` built from `a3EigVec 0..5` (Eq. (657)). -/
noncomputable def a3EigVecBasis : Module.Basis (Fin 6) ℂ (Fin 6 → ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank a3EigVec_linearIndependent (by simp)

private lemma a3EigVecBasis_coe (j : Fin 6) : a3EigVecBasis j = a3EigVec j :=
  congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j

theorem a3EigVec_surjective (z : Fin 6 → ℂ) :
    ∃ w : Fin 6 → ℂ, ∑ j : Fin 6, w j • a3EigVec j = z := by
  refine ⟨fun j ↦ a3EigVecBasis.repr z j, ?_⟩
  have h := a3EigVecBasis.sum_repr z
  simpa only [a3EigVecBasis_coe] using h

/-! ### Pullback exponent constraints and vanishing of odd-degree invariants -/

/-- Linear coordinate change `x_i = ∑_j Q_{ij} w_j` as polynomials in `ℂ[w]`. -/
noncomputable def a3EigLinearForm : Fin 6 → MvPolynomial (Fin 6) ℂ :=
  fun i ↦ ∑ j : Fin 6, MvPolynomial.C (a3EigVec j i) * MvPolynomial.X j

theorem a3EigLinearForm_eval (w : Fin 6 → ℂ) (i : Fin 6) :
    (a3EigLinearForm i).eval w = (∑ j : Fin 6, w j • a3EigVec j) i := by
  simp [a3EigLinearForm, mul_comm]

private lemma eval_aeval_self {σ τ R : Type*} [CommSemiring R]
    (L : σ → MvPolynomial τ R) (w : τ → R) (P : MvPolynomial σ R) :
    (MvPolynomial.aeval L P).eval w = P.eval (fun i ↦ (L i).eval w) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private lemma aeval_linear_isHomogeneous {σ τ R : Type*} [CommSemiring R]
    (L : σ → MvPolynomial τ R) (hL : ∀ i, (L i).IsHomogeneous 1)
    {φ : MvPolynomial σ R} {n : ℕ} (hφ : φ.IsHomogeneous n) :
    (MvPolynomial.aeval L φ).IsHomogeneous n := by
  rw [φ.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ n fun d hd ↦ ?_
  have hdeg_w : Finsupp.weight 1 d = n := hφ (mem_support_iff.mp hd)
  have hdeg : d.degree = n := by
    rw [Finsupp.degree_eq_weight_one]; exact hdeg_w
  rw [show MvPolynomial.monomial d (φ.coeff d) =
      MvPolynomial.C (φ.coeff d) * ∏ i ∈ d.support, MvPolynomial.X i ^ d i by
    rw [MvPolynomial.monomial_eq]; simp [Finsupp.prod]]
  simp only [map_mul, aeval_C, map_prod, map_pow, aeval_X, algebraMap_eq]
  have hprod : (∏ i ∈ d.support, L i ^ d i).IsHomogeneous n := by
    have hn : n = ∑ i ∈ d.support, (1 * d i) := by
      simp only [one_mul]; rw [← hdeg]; rfl
    rw [hn]
    refine IsHomogeneous.prod d.support (fun i ↦ L i ^ d i) (fun i ↦ 1 * d i) fun i _ ↦ ?_
    exact (hL i).pow (d i)
  simpa only [zero_add] using (isHomogeneous_C _ _).mul hprod

private lemma coeff_aeval_C_mul_X {σ R : Type*} [CommRing R] (μ : σ → R)
    (Q : MvPolynomial σ R) (a : σ →₀ ℕ) :
    (MvPolynomial.aeval (fun j ↦ MvPolynomial.C (μ j) * MvPolynomial.X j) Q).coeff a =
      Q.coeff a * a.prod (fun j k ↦ μ j ^ k) := by
  classical
  have hmon (b : σ →₀ ℕ) (c : R) :
      MvPolynomial.aeval (fun j ↦ MvPolynomial.C (μ j) * MvPolynomial.X j)
          (MvPolynomial.monomial b c) =
        MvPolynomial.monomial b (c * b.prod (fun j k ↦ μ j ^ k)) := by
    rw [show MvPolynomial.monomial b c =
        MvPolynomial.C c * b.prod (fun j k ↦ MvPolynomial.X j ^ k) by
      simp [monomial_eq]]
    simp only [map_mul, aeval_C, algebraMap_eq, map_finsuppProd, map_pow, aeval_X, mul_pow]
    rw [Finsupp.prod_mul, ← mul_assoc]
    have hC : (b.prod fun j k ↦ (MvPolynomial.C (μ j) : MvPolynomial σ R) ^ k) =
        MvPolynomial.C (b.prod fun j k ↦ μ j ^ k) := by
      simp_rw [← C_pow, ← map_finsuppProd]
    rw [hC, ← C_mul, monomial_eq]
  rw [Q.as_sum, map_sum]
  rw [Finset.sum_congr rfl fun b _ ↦ hmon b (Q.coeff b), MvPolynomial.coeff_sum]
  simp_rw [coeff_monomial]
  rw [Finset.sum_eq_single a]
  · simp [Finsupp.prod]
  · intro b _ hba; simp [hba]
  · intro ha
    have hc : Q.coeff a = 0 := notMem_support_iff.mp ha
    simp [hc]

theorem a3Weyl_pullback_exponents {P : MvPolynomial (Fin 6) ℝ} {n : ℕ}
    (hdeg : P.IsHomogeneous n) (hinv : IsA3WeylInvariant P) :
    let PW := MvPolynomial.aeval a3EigLinearForm (P.map (algebraMap ℝ ℂ))
    PW.IsHomogeneous n ∧
      (∀ a ∈ PW.support, a 0 = a 5 ∧ a 1 = a 4 ∧ Even (a 2 + a 3)) ∧
      (MvPolynomial.aeval (fun j : Fin 6 ↦ match j with
        | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1 | 5 => -X 0) PW = PW) := by
  intro PW
  have hPC_deg : (P.map (algebraMap ℝ ℂ)).IsHomogeneous n := hdeg.map (algebraMap ℝ ℂ)
  have hL_deg : ∀ i : Fin 6, (a3EigLinearForm i).IsHomogeneous 1 := by
    intro i
    refine IsHomogeneous.sum _ _ 1 fun j _ ↦ ?_
    rw [show (1 : ℕ) = 0 + 1 by rfl]
    exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _)
  have hPW_deg : PW.IsHomogeneous n := aeval_linear_isHomogeneous _ hL_deg hPC_deg
  have heval_PW (w : Fin 6 → ℂ) :
      PW.eval w = (P.map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) := by
    dsimp [PW]
    rw [eval_aeval_self]
    rw [show (fun i ↦ (a3EigLinearForm i).eval w) = ∑ j : Fin 6, w j • a3EigVec j by
      ext i; exact a3EigLinearForm_eval w i]
  have hscale_eval (w : Fin 6 → ℂ) :
      PW.eval (fun j ↦ a3EigMu j * w j) = PW.eval w := by
    rw [heval_PW, heval_PW]
    have hs : ∑ j : Fin 6, (a3EigMu j * w j) • a3EigVec j =
        sigmaL'MatC *ᵥ (∑ j : Fin 6, w j • a3EigVec j) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, a3EigVec_sigmaL'_eig, smul_smul, mul_comm]
    rw [hs]
    exact (a3WeylInvariant_sigmaL'_sigmaMinus hinv _).1
  have hscale_poly : MvPolynomial.aeval (fun j ↦ MvPolynomial.C (a3EigMu j) * X j) PW = PW := by
    apply MvPolynomial.funext
    intro w
    rw [eval_aeval_self]
    simpa [map_mul, eval_C, eval_X] using hscale_eval w
  have hsminus_poly : MvPolynomial.aeval (fun j : Fin 6 ↦ match j with
      | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1 | 5 => -X 0) PW = PW := by
    apply MvPolynomial.funext
    intro w
    rw [eval_aeval_self]
    have hs : sigmaMinusMatC *ᵥ (∑ j : Fin 6, w j • a3EigVec j) =
        ∑ j : Fin 6, ![(-w 5 : ℂ), -w 4, -w 2, w 3, -w 1, -w 0] j • a3EigVec j := by
      have ⟨h05, h50, h14, h41, h2, h3⟩ := a3EigVec_sigmaMinus
      rw [Matrix.mulVec_sum, Fin.sum_univ_six, Fin.sum_univ_six]
      simp only [Matrix.mulVec_smul, h05, h50, h14, h41, h2, h3, smul_neg, neg_smul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      abel
    have hev_s : (fun j : Fin 6 ↦ MvPolynomial.eval w (match j with
        | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1 | 5 => -X 0)) =
        fun j : Fin 6 ↦ ![(-w 5 : ℂ), -w 4, -w 2, w 3, -w 1, -w 0] j := by
      ext j; fin_cases j <;> simp
    rw [hev_s, heval_PW, ← hs, heval_PW]
    exact (a3WeylInvariant_sigmaL'_sigmaMinus hinv _).2
  refine ⟨hPW_deg, fun a ha ↦ ?_, hsminus_poly⟩
  have hc := congrArg (fun Q : MvPolynomial (Fin 6) ℂ ↦ Q.coeff a) hscale_poly
  rw [coeff_aeval_C_mul_X] at hc
  have hprod : a.prod (fun j k ↦ a3EigMu j ^ k) = 1 :=
    mul_left_cancel₀ (mem_support_iff.mp ha) (by simpa only [mul_one] using hc)
  have hprod_fin : ∏ j : Fin 6, a3EigMu j ^ a j = 1 := by
    have : a.prod (fun j k ↦ a3EigMu j ^ k) = ∏ j : Fin 6, a3EigMu j ^ a j :=
      Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [Finsupp.notMem_support_iff.mp hj]
    rwa [← this]
  have ⟨hz1, _, hz1_gt⟩ := a3Z1_props
  have ⟨hz2, _, hz2_norm⟩ := a3Z2_props
  have ha05 : a 0 = a 5 := by
    have hnorm := congrArg (fun x : ℂ ↦ ‖x‖) hprod_fin
    simp only [norm_prod, norm_pow, norm_one] at hnorm
    have hn1 : ‖a3EigMu 1‖ = 1 := by dsimp [a3EigMu]; simp [hz2_norm]
    have hn2 : ‖a3EigMu 2‖ = 1 := by dsimp [a3EigMu]; simp
    have hn3 : ‖a3EigMu 3‖ = 1 := by dsimp [a3EigMu]; simp
    have hn4 : ‖a3EigMu 4‖ = 1 := by dsimp [a3EigMu]; simp [hz2_norm]
    have hn5 : ‖a3EigMu 5‖ = ‖a3EigMu 0‖⁻¹ := by dsimp [a3EigMu]; simp
    rw [Fin.prod_univ_six, hn1, hn2, hn3, hn4, one_pow, one_pow, one_pow, one_pow,
      mul_one, mul_one, mul_one, hn5, inv_pow] at hnorm
    have h0_gt1 : 1 < ‖a3EigMu 0‖ := hz1_gt
    have hpow_ne : ‖a3EigMu 0‖ ^ a 5 ≠ 0 := pow_ne_zero _ (by linarith)
    have hmul := congrArg (· * ‖a3EigMu 0‖ ^ a 5) hnorm
    simp only [mul_one, one_mul, mul_assoc, inv_mul_cancel₀ hpow_ne] at hmul
    exact (pow_right_strictMono₀ h0_gt1).injective hmul
  have ha14 : a 1 = a 4 := by
    have hc_prod : a3EigMu 0 ^ a 0 * a3EigMu 5 ^ a 5 = 1 := by
      rw [← ha05]; dsimp [a3EigMu]; rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hz1), one_pow]
    have hrem : a3EigMu 1 ^ a 1 * (-1 : ℂ) ^ (a 2 + a 3) * a3EigMu 4 ^ a 4 = 1 := by
      rw [Fin.prod_univ_six] at hprod_fin
      have hm2 : a3EigMu 2 = -1 := rfl
      have hm3 : a3EigMu 3 = -1 := rfl
      simp only [hm2, hm3, mul_assoc, ← pow_add] at hprod_fin
      linear_combination hprod_fin - a3EigMu 1 ^ a 1 * (-1 : ℂ) ^ (a 2 + a 3) *
        a3EigMu 4 ^ a 4 * hc_prod
    have hsign : ((-1 : ℂ) ^ (a 2 + a 3)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h4 : a3Z2 ^ (4 * ((a 1 : ℤ) - (a 4 : ℤ))) = 1 := by
      have hz2ne : a3Z2 ≠ 0 := hz2
      calc
        a3Z2 ^ (4 * ((a 1 : ℤ) - (a 4 : ℤ))) =
            a3Z2 ^ ((2 * (a 1 : ℤ) - 2 * (a 4 : ℤ)) * 2) := by ring_nf
        _ = (a3Z2 ^ (2 * (a 1 : ℤ) - 2 * (a 4 : ℤ))) ^ 2 := by
          rw [_root_.zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
        _ = ((a3Z2 ^ 2) ^ a 1 * (a3Z2 ^ 2)⁻¹ ^ a 4) ^ 2 := by
          congr 1
          rw [zpow_sub₀ hz2ne, div_eq_mul_inv, _root_.zpow_mul, _root_.zpow_mul,
            show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, zpow_natCast,
            ← inv_pow]
        _ = (a3EigMu 1 ^ a 1 * (-1 : ℂ) ^ (a 2 + a 3) * a3EigMu 4 ^ a 4) ^ 2 := by
          symm
          dsimp [a3EigMu]
          rw [mul_pow, mul_pow, hsign, mul_one, ← mul_pow]
        _ = 1 := by rw [hrem, one_pow]
    by_contra hne
    have hneZ : 4 * ((a 1 : ℤ) - (a 4 : ℤ)) ≠ 0 := by omega
    exact a3Z2_zpow_ne_one hneZ h4
  have heven23 : Even (a 2 + a 3) := by
    have hc05 : a3EigMu 0 ^ a 0 * a3EigMu 5 ^ a 5 = 1 := by
      rw [← ha05]; dsimp [a3EigMu]; rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hz1), one_pow]
    have hc14 : a3EigMu 1 ^ a 1 * a3EigMu 4 ^ a 4 = 1 := by
      rw [← ha14]; dsimp [a3EigMu]; rw [← mul_pow, mul_inv_cancel₀ (pow_ne_zero 2 hz2), one_pow]
    rw [Fin.prod_univ_six] at hprod_fin
    have hpow1 : (-1 : ℂ) ^ (a 2 + a 3) = 1 := by
      have hm2 : a3EigMu 2 = -1 := rfl
      have hm3 : a3EigMu 3 = -1 := rfl
      simp only [hm2, hm3, mul_assoc, ← pow_add] at hprod_fin
      calc
        (-1 : ℂ) ^ (a 2 + a 3) =
            (a3EigMu 0 ^ a 0 * a3EigMu 5 ^ a 5) * (a3EigMu 1 ^ a 1 * a3EigMu 4 ^ a 4) *
              (-1 : ℂ) ^ (a 2 + a 3) := by rw [hc05, hc14, one_mul, one_mul]
        _ = 1 := by linear_combination hprod_fin
    rcases Nat.even_or_odd (a 2 + a 3) with hev | ⟨k, hk⟩
    · exact hev
    · exfalso
      rw [hk, pow_add, pow_mul] at hpow1
      norm_num at hpow1
  exact ⟨ha05, ha14, heven23⟩

/-- Every odd-degree homogeneous polynomial invariant under `W((A₃)_{-2})` vanishes identically
(§3.1, line 667). -/
theorem a3Invariant_odd {n : ℕ} (hn : Odd n) {P : MvPolynomial (Fin 6) ℝ}
    (hdeg : P.IsHomogeneous n) (hinv : IsA3WeylInvariant P) : P = 0 := by
  obtain ⟨hPW_deg, hsupp, _⟩ := a3Weyl_pullback_exponents hdeg hinv
  let PW := MvPolynomial.aeval a3EigLinearForm (P.map (algebraMap ℝ ℂ))
  have hPW0 : PW = 0 := by
    ext a
    by_contra hne
    have ha : a ∈ PW.support := mem_support_iff.mpr (by simpa using hne)
    obtain ⟨h05, h14, h23⟩ := hsupp a ha
    have hdeg_a : Finsupp.weight 1 a = n := hPW_deg (mem_support_iff.mp ha)
    have hsum : ∑ i : Fin 6, a i = n := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_a
    rw [Fin.sum_univ_six] at hsum
    rcases h23 with ⟨k, hk⟩
    have hev : Even n := ⟨a 0 + a 1 + k, by omega⟩
    exact Nat.not_odd_iff_even.mpr hev hn
  have hPC0 : P.map (algebraMap ℝ ℂ) = 0 := by
    apply MvPolynomial.funext
    intro z
    obtain ⟨w, hw⟩ := a3EigVec_surjective z
    have hev : PW.eval w = (P.map (algebraMap ℝ ℂ)).eval z := by
      dsimp [PW]
      rw [eval_aeval_self]
      rw [show (fun i ↦ (a3EigLinearForm i).eval w) = ∑ j : Fin 6, w j • a3EigVec j by
        ext i; exact a3EigLinearForm_eval w i, hw]
    rw [← hev, hPW0, map_zero, map_zero]
  apply MvPolynomial.funext
  intro x
  have hc := congrArg (fun Q : MvPolynomial (Fin 6) ℂ ↦ Q.eval (fun k ↦ (x k : ℂ))) hPC0
  have hev_real : ∀ (Q : MvPolynomial (Fin 6) ℝ),
      (Q.map (algebraMap ℝ ℂ)).eval (fun k ↦ (x k : ℂ)) = ((Q.eval x : ℝ) : ℂ) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
    | mul_X p k ih => simp only [map_mul, map_X, eval_X, ih, Complex.ofReal_mul]
  rw [hev_real P, map_zero] at hc
  exact_mod_cast hc

end Papers.arxiv_2307_02613
