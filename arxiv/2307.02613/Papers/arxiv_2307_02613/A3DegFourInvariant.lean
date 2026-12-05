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

public import Papers.arxiv_2307_02613.A3Eigenbasis

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Degree-4 `(A₃)_{-2}` Weyl Invariants and Eq. (665) Erratum (§3.1)

This module completes Subsection 3.1 of Correa–Fring–Quintana (`arXiv:2307.02613`):

1. **Eigenbasis expansion of `I_2` & Case-1 erratum**: computes the exact quadratic invariant
   `a3QuadInvariant` on the `ℂ⁶` eigenbasis `a3EigVec` and gives a Case-1 counterexample
   (`eq665_printed_counterexample`) showing Eq. (665) omits `w_4`.
2. **Degree-4 uniqueness (`a3Invariant_deg_four`)**: proves every homogeneous degree-`4` invariant
   under `W((A₃)_{-2})` is a real scalar multiple of `a3QuadInvariant ^ 2` (`I_4 ∈ ℝ · I_2^2`) by
   expressing every `⟨σ_{L'}, σ_-⟩`-invariant degree-`4` monomial in the 10-element quadratic
   product basis `{Q_a Q_b}` and verifying invertibility on 10 explicit roots in `W(e_0)` via an
   integer matrix certificate `deg4InvCertZ * deg4EvalMatZ = 96 • 1`.

## Source correspondence

* `LorentzianWeyl.tex` §3.1 (Eqs. (663–667)).

## Formalization Notes

* Eq. (665): prints `I_2(w)` omitting the fourth eigenbasis coordinate `w_4` (`a3EigVec2A =
  (0, 0, 0, 1, 0, -1)`), evaluating to `0` at `v_4` instead of `4`.
-/

public section

namespace Papers.arxiv_2307_02613

open LinearMap Matrix MvPolynomial
open scoped Matrix

/-! ### Complexified Cartan bilinear form on the `σ_{L'}` eigenbasis -/

private lemma sqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private noncomputable def a3BilinC (x y : Fin 6 → ℂ) : ℂ :=
  ∑ i : Fin 6, ∑ j : Fin 6, (a3ExtCartanMatrix i j : ℂ) * x i * y j

private lemma a3BilinC_symm (x y : Fin 6 → ℂ) : a3BilinC x y = a3BilinC y x := by
  dsimp [a3BilinC]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [a3ExtCartanMatrix_isSymm.apply j i]
  ring

private lemma a3BilinC_add_left (x₁ x₂ y : Fin 6 → ℂ) :
    a3BilinC (x₁ + x₂) y = a3BilinC x₁ y + a3BilinC x₂ y := by
  dsimp [a3BilinC]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma a3BilinC_add_right (x y₁ y₂ : Fin 6 → ℂ) :
    a3BilinC x (y₁ + y₂) = a3BilinC x y₁ + a3BilinC x y₂ := by
  rw [a3BilinC_symm, a3BilinC_add_left, a3BilinC_symm y₁, a3BilinC_symm y₂]

private lemma a3BilinC_smul_left (c : ℂ) (x y : Fin 6 → ℂ) :
    a3BilinC (c • x) y = c * a3BilinC x y := by
  dsimp [a3BilinC]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma a3BilinC_smul_right (c : ℂ) (x y : Fin 6 → ℂ) :
    a3BilinC x (c • y) = c * a3BilinC x y := by
  rw [a3BilinC_symm, a3BilinC_smul_left, a3BilinC_symm]

private lemma a3BilinC_neg_right (x y : Fin 6 → ℂ) :
    a3BilinC x (-y) = -a3BilinC x y := by
  simpa using a3BilinC_smul_right (-1) x y

private lemma a3BilinC_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 6 → ℂ) (y : Fin 6 → ℂ) :
    a3BilinC (∑ i ∈ s, f i) y = ∑ i ∈ s, a3BilinC (f i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [a3BilinC]
  | insert a s has ih => rw [Finset.sum_insert has, a3BilinC_add_left, ih, Finset.sum_insert has]

private lemma a3BilinC_sum_right {ι : Type*} (s : Finset ι) (x : Fin 6 → ℂ) (f : ι → Fin 6 → ℂ) :
    a3BilinC x (∑ i ∈ s, f i) = ∑ i ∈ s, a3BilinC x (f i) := by
  rw [a3BilinC_symm, a3BilinC_sum_left]
  exact Finset.sum_congr rfl fun i _ ↦ a3BilinC_symm _ _

private lemma a3Refl_preserves_cartan (i : Fin 6) :
    (Matrix.reflMatrix a3ExtCartanMatrix i)ᵀ * a3ExtCartanMatrix *
      Matrix.reflMatrix a3ExtCartanMatrix i = a3ExtCartanMatrix := by
  have hK : a3ExtCartanMatrix = Matrix.of fun a b : Fin 6 ↦
      match a.val, b.val with
      | 0, 0 => 2 | 0, 1 => -1
      | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
      | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 2, 5 => -1
      | 3, 2 => -1 | 3, 3 => 2 | 3, 4 => -1
      | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => -1
      | 5, 2 => -1 | 5, 4 => -1 | 5, 5 => 2
      | _, _ => 0 := by ext a b; exact a3ExtCartanMatrix_apply a b
  rw [hK]
  fin_cases i <;> decide

private lemma a3BilinC_refl (i : Fin 6) (x y : Fin 6 → ℂ) :
    a3BilinC (a3ExtCoordReflC i x) (a3ExtCoordReflC i y) = a3BilinC x y := by
  have hM : ((Matrix.reflMatrix a3ExtCartanMatrix i).map (Int.cast : ℤ → ℂ))ᵀ *
      a3ExtCartanMatrix.map Int.cast *
      (Matrix.reflMatrix a3ExtCartanMatrix i).map Int.cast =
      a3ExtCartanMatrix.map Int.cast := by
    have hz := a3Refl_preserves_cartan i
    ext a b
    have hk := congrArg (fun r : ℤ ↦ (r : ℂ)) (congrFun (congrFun hz a) b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at hk ⊢
    push_cast at hk ⊢
    exact hk
  have hsym : (a3ExtCartanMatrix.map (Int.cast : ℤ → ℂ))ᵀ = a3ExtCartanMatrix.map Int.cast := by
    ext a b; simp [Matrix.transpose_apply, a3ExtCartanMatrix_isSymm.apply a b]
  have hform (u v : Fin 6 → ℂ) :
      a3BilinC u v = u ⬝ᵥ (a3ExtCartanMatrix.map Int.cast *ᵥ v) := by
    simp only [a3BilinC, dotProduct, Matrix.mulVec, Matrix.map_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hform, hform]
  simp only [a3ExtCoordReflC_apply]
  rw [Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.mulVec_mulVec, Matrix.transpose_mul, hsym, hM,
    dotProduct_comm, dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]

private lemma a3BilinC_sigmaMinus (x y : Fin 6 → ℂ) :
    a3BilinC (sigmaMinusMatC *ᵥ x) (sigmaMinusMatC *ᵥ y) = a3BilinC x y := by
  have hm (w : Fin 6 → ℂ) :
      sigmaMinusMatC *ᵥ w = a3ExtCoordReflC 0 (a3ExtCoordReflC 2 (a3ExtCoordReflC 4 w)) := by
    rw [sigmaMinusMatC_def, sigmaMinusMat_def]
    simp only [a3ExtCoordReflC_apply, Matrix.mulVec_mulVec]
    congr 1; ext a b; simp [Matrix.mul_apply, mul_assoc]
  rw [hm, hm, a3BilinC_refl, a3BilinC_refl, a3BilinC_refl]

private lemma a3BilinC_sigmaL' (x y : Fin 6 → ℂ) :
    a3BilinC (sigmaL'MatC *ᵥ x) (sigmaL'MatC *ᵥ y) = a3BilinC x y := by
  have h1 (u v : Fin 6 → ℂ) :
      a3BilinC (sigmaPlusMatC *ᵥ u) (sigmaPlusMatC *ᵥ v) = a3BilinC u v := by
    have hp (w : Fin 6 → ℂ) :
        sigmaPlusMatC *ᵥ w = a3ExtCoordReflC 1 (a3ExtCoordReflC 3 (a3ExtCoordReflC 5 w)) := by
      rw [sigmaPlusMatC_def, sigmaPlusMat_def]
      simp only [a3ExtCoordReflC_apply, Matrix.mulVec_mulVec]
      congr 1; ext a b; simp [Matrix.mul_apply, mul_assoc]
    rw [hp, hp, a3BilinC_refl, a3BilinC_refl, a3BilinC_refl]
  have hL (w : Fin 6 → ℂ) : sigmaL'MatC *ᵥ w = sigmaMinusMatC *ᵥ (sigmaPlusMatC *ᵥ w) := by
    rw [sigmaL'MatC_def, sigmaMinusMatC_def, sigmaPlusMatC_def, sigmaL'Mat_def]
    rw [Matrix.mulVec_mulVec]
    congr 1; ext a b; simp [Matrix.mul_apply]
  rw [hL, hL, a3BilinC_sigmaMinus, h1]

private lemma a3BilinC_eig_kill {i j : Fin 6} (hne : a3EigMu i * a3EigMu j ≠ 1) :
    a3BilinC (a3EigVec i) (a3EigVec j) = 0 := by
  have h := a3BilinC_sigmaL' (a3EigVec i) (a3EigVec j)
  rw [a3EigVec_sigmaL'_eig, a3EigVec_sigmaL'_eig, a3BilinC_smul_left, a3BilinC_smul_right,
    ← mul_assoc] at h
  have hmul : (a3EigMu i * a3EigMu j - 1) * a3BilinC (a3EigVec i) (a3EigVec j) = 0 := by
    rw [sub_mul, one_mul, h, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne)

private lemma a3BilinC_eig2_values :
    a3BilinC (a3EigVec 2) (a3EigVec 2) = 6 ∧
    a3BilinC (a3EigVec 3) (a3EigVec 3) = 4 ∧
    a3BilinC (a3EigVec 2) (a3EigVec 3) = 0 := by
  have h22 : a3BilinC (a3EigVec 2) (a3EigVec 2) = 6 := by
    dsimp [a3BilinC]; rw [a3EigVec_def, a3EigVec2B_def]
    simp [Fin.sum_univ_six, a3ExtCartanMatrix_apply]; norm_num
  have h33 : a3BilinC (a3EigVec 3) (a3EigVec 3) = 4 := by
    dsimp [a3BilinC]; rw [a3EigVec_def, a3EigVec2A_def]
    simp [Fin.sum_univ_six, a3ExtCartanMatrix_apply]; norm_num
  have h23 : a3BilinC (a3EigVec 2) (a3EigVec 3) = 0 := by
    have h := a3BilinC_sigmaMinus (a3EigVec 2) (a3EigVec 3)
    have ⟨_, _, _, _, hm2, hm3⟩ := a3EigVec_sigmaMinus
    rw [hm2, hm3] at h
    have hneg : a3BilinC (-a3EigVec 2) (a3EigVec 3) = -a3BilinC (a3EigVec 2) (a3EigVec 3) := by
      simpa using a3BilinC_smul_left (-1) (a3EigVec 2) (a3EigVec 3)
    rw [hneg] at h
    have h2 : 2 * a3BilinC (a3EigVec 2) (a3EigVec 3) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact ⟨h22, h33, h23⟩

private lemma a3BilinC_pair_formula {y : ℝ} (hy : y ^ 4 - 6 * y ^ 2 + 6 = 0)
    {z : ℂ} (hz : z ≠ 0) (hzs : z + z⁻¹ = (y : ℂ)) :
    let v : Fin 6 → ℂ := fun k ↦ (a3CartanEigVecOfY y k : ℂ)
    a3BilinC (z • qMinusVec v + qPlusVec v) ((-z⁻¹) • qMinusVec v - qPlusVec v) =
      168 * (y : ℂ) ^ 2 - 216 := by
  intro v
  have hsum : a3BilinC (z • qMinusVec v + qPlusVec v) ((-z⁻¹) • qMinusVec v - qPlusVec v) =
      -(a3BilinC (qMinusVec v) (qMinusVec v) + (y : ℂ) * a3BilinC (qMinusVec v) (qPlusVec v) +
        a3BilinC (qPlusVec v) (qPlusVec v)) := by
    rw [a3BilinC_add_left, sub_eq_add_neg, a3BilinC_add_right, a3BilinC_add_right,
      a3BilinC_smul_left, a3BilinC_smul_left, a3BilinC_smul_right, a3BilinC_neg_right,
      a3BilinC_smul_right, a3BilinC_neg_right,
      show a3BilinC (qPlusVec v) (qMinusVec v) =
        a3BilinC (qMinusVec v) (qPlusVec v) from a3BilinC_symm _ _]
    have hzz : z * -z⁻¹ = -1 := by field_simp [hz]
    have hyC : z + z⁻¹ = (y : ℂ) := hzs
    linear_combination a3BilinC (qMinusVec v) (qMinusVec v) * hzz -
      a3BilinC (qMinusVec v) (qPlusVec v) * hyC
  rw [hsum]
  have hyC : (y : ℂ) ^ 4 - 6 * (y : ℂ) ^ 2 + 6 = 0 := by exact_mod_cast hy
  have hmm : a3BilinC (qMinusVec v) (qMinusVec v) =
      2 * (v 0 ^ 2 + v 2 ^ 2 + v 4 ^ 2) := by
    dsimp [a3BilinC]; rw [qMinusVec_def]
    simp [Fin.sum_univ_six, a3ExtCartanMatrix_apply]; ring
  have hpp : a3BilinC (qPlusVec v) (qPlusVec v) =
      2 * (v 1 ^ 2 + v 3 ^ 2 + v 5 ^ 2) := by
    dsimp [a3BilinC]; rw [qPlusVec_def]
    simp [Fin.sum_univ_six, a3ExtCartanMatrix_apply]; ring
  have hmp : a3BilinC (qMinusVec v) (qPlusVec v) =
      -(v 0 * v 1 + v 2 * v 1 + v 2 * v 3 + v 2 * v 5 + v 4 * v 3 + v 4 * v 5) := by
    dsimp [a3BilinC]; rw [qMinusVec_def, qPlusVec_def]
    simp [Fin.sum_univ_six, a3ExtCartanMatrix_apply]; ring
  rw [hmm, hpp, hmp]
  dsimp [v]; rw [a3CartanEigVecOfY_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  linear_combination (38 * (y : ℂ) ^ 2) * hyC

private lemma a3BilinC_cross_nonzero :
    a3BilinC (a3EigVec 0) (a3EigVec 5) = 168 * (a3Y1 : ℂ) ^ 2 - 216 ∧
    a3BilinC (a3EigVec 1) (a3EigVec 4) = 168 * (a3Y2 : ℂ) ^ 2 - 216 ∧
    (168 * (a3Y1 : ℂ) ^ 2 - 216) ≠ 0 ∧
    (168 * (a3Y2 : ℂ) ^ 2 - 216) ≠ 0 := by
  have ⟨hz1, hz1s, _⟩ := a3Z1_props
  have ⟨hz2, hz2s, _⟩ := a3Z2_props
  have h05 : a3BilinC (a3EigVec 0) (a3EigVec 5) = 168 * (a3Y1 : ℂ) ^ 2 - 216 := by
    rw [a3EigVec_def 0, a3EigVec_def 5]
    exact a3BilinC_pair_formula a3Y1_bounds.2 hz1 hz1s
  have h14 : a3BilinC (a3EigVec 1) (a3EigVec 4) = 168 * (a3Y2 : ℂ) ^ 2 - 216 := by
    rw [a3EigVec_def 1, a3EigVec_def 4]
    exact a3BilinC_pair_formula a3Y2_bounds.2.2 hz2 hz2s
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_lt3 : Real.sqrt 3 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hy1sq : a3Y1 ^ 2 = 3 + Real.sqrt 3 := by
    rw [a3Y1_def]; exact Real.sq_sqrt (by linarith [sqrt3_gt1])
  have hy2sq : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
    rw [a3Y2_def]; exact Real.sq_sqrt (by linarith [hs3_lt3])
  have hne1 : (168 * a3Y1 ^ 2 - 216 : ℝ) ≠ 0 := by
    rw [hy1sq]; have := sqrt3_gt1; linarith
  have hne2 : (168 * a3Y2 ^ 2 - 216 : ℝ) ≠ 0 := by
    intro h0
    rw [hy2sq] at h0
    have hsq : Real.sqrt 3 = 12 / 7 := by linarith
    have h := congrArg (· ^ 2) hsq
    rw [hs3] at h
    norm_num at h
  exact ⟨h05, h14, by exact_mod_cast hne1, by exact_mod_cast hne2⟩

private lemma a3EigMu_prod_ne_one :
    ∀ i j : Fin 6, i ≠ j →
      ¬(i = 0 ∧ j = 5) → ¬(i = 5 ∧ j = 0) →
      ¬(i = 1 ∧ j = 4) → ¬(i = 4 ∧ j = 1) →
      ¬(i = 2 ∧ j = 3) → ¬(i = 3 ∧ j = 2) →
      a3EigMu i * a3EigMu j ≠ 1 := by
  have ⟨hz1, _, hn1⟩ := a3Z1_props
  have ⟨hz2, _, hn2⟩ := a3Z2_props
  have hnorm0 : 1 < ‖a3EigMu 0‖ := by rw [a3EigMu_def]; exact hn1
  have hnorm1 : ‖a3EigMu 1‖ = 1 := by rw [a3EigMu_def]; simp [hn2]
  have hnorm4 : ‖a3EigMu 4‖ = 1 := by rw [a3EigMu_def]; simp [hn2]
  have hnorm2 : ‖a3EigMu 2‖ = 1 := by rw [a3EigMu_def]; simp
  have hnorm3 : ‖a3EigMu 3‖ = 1 := by rw [a3EigMu_def]; simp
  have hnorm5 : ‖a3EigMu 5‖ < 1 := by
    rw [a3EigMu_def, norm_inv]; exact inv_lt_one_of_one_lt₀ hn1
  have hz2_pow4 : ∀ x : ℂ, (x = a3Z2 ^ 2 * (-1 : ℂ) ∨ x = (-1 : ℂ) * a3Z2 ^ 2) → x ≠ 1 := by
    rintro x (rfl | rfl) hx
    · have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
        have hm := congrArg (· ^ 2) hx
        rw [mul_pow, neg_one_sq, mul_one, one_pow, ← pow_mul] at hm
        exact_mod_cast hm
      exact a3Z2_zpow_ne_one (by decide) h4
    · have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
        have hm := congrArg (· ^ 2) hx
        rw [mul_pow, neg_one_sq, one_mul, one_pow, ← pow_mul] at hm
        exact_mod_cast hm
      exact a3Z2_zpow_ne_one (by decide) h4
  have hz2inv_pow4 : ∀ x : ℂ,
      (x = (a3Z2 ^ 2)⁻¹ * (-1 : ℂ) ∨ x = (-1 : ℂ) * (a3Z2 ^ 2)⁻¹) → x ≠ 1 := by
    rintro x (rfl | rfl) hx
    · have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
        have hm := congrArg (· ^ 2) hx
        rw [mul_pow, neg_one_sq, mul_one, one_pow, inv_pow, ← pow_mul] at hm
        exact_mod_cast inv_eq_one.mp hm
      exact a3Z2_zpow_ne_one (by decide) h4
    · have h4 : a3Z2 ^ (4 : ℤ) = 1 := by
        have hm := congrArg (· ^ 2) hx
        rw [mul_pow, neg_one_sq, one_mul, one_pow, inv_pow, ← pow_mul] at hm
        exact_mod_cast inv_eq_one.mp hm
      exact a3Z2_zpow_ne_one (by decide) h4
  intro i j hij h05 h50 h14 h41 h23 h32 heq
  have hnorm := congrArg (fun x : ℂ ↦ ‖x‖) heq
  rw [norm_mul, norm_one] at hnorm
  have hk : ∀ k : Fin 6, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := fun k ↦ by
    fin_cases k <;> simp
  rcases hk i with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hk j with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try exact absurd rfl hij) <;>
    (try exact absurd ⟨rfl, rfl⟩ h05) <;>
    (try exact absurd ⟨rfl, rfl⟩ h50) <;>
    (try exact absurd ⟨rfl, rfl⟩ h14) <;>
    (try exact absurd ⟨rfl, rfl⟩ h41) <;>
    (try exact absurd ⟨rfl, rfl⟩ h23) <;>
    (try exact absurd ⟨rfl, rfl⟩ h32) <;>
    (try (simp only [hnorm1, hnorm2, hnorm3, hnorm4, one_mul, mul_one] at hnorm; linarith)) <;>
    · rw [a3EigMu_def, a3EigMu_def] at heq
      first
      | exact hz2_pow4 _ (Or.inl rfl) heq
      | exact hz2_pow4 _ (Or.inr rfl) heq
      | exact hz2inv_pow4 _ (Or.inl rfl) heq
      | exact hz2inv_pow4 _ (Or.inr rfl) heq

private lemma a3BilinC_diag_vanish (i : Fin 6) (hi : i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 5) :
    a3BilinC (a3EigVec i) (a3EigVec i) = 0 := by
  apply a3BilinC_eig_kill
  have ⟨hz1, _, hn1⟩ := a3Z1_props
  have ⟨hz2, _, hn2⟩ := a3Z2_props
  rcases hi with rfl | rfl | rfl | rfl
  · intro heq
    have hnorm := congrArg (fun x : ℂ ↦ ‖x‖) heq
    rw [norm_mul, norm_one] at hnorm
    have hn0 : 1 < ‖a3EigMu 0‖ := by rw [a3EigMu_def]; exact hn1
    nlinarith
  · intro heq
    rw [a3EigMu_def, ← pow_add] at heq
    have h4 : a3Z2 ^ (4 : ℤ) = 1 := by exact_mod_cast heq
    exact a3Z2_zpow_ne_one (by decide) h4
  · intro heq
    rw [a3EigMu_def, ← mul_inv, inv_eq_one, ← pow_add] at heq
    have h4 : a3Z2 ^ (4 : ℤ) = 1 := by exact_mod_cast heq
    exact a3Z2_zpow_ne_one (by decide) h4
  · intro heq
    have hnorm := congrArg (fun x : ℂ ↦ ‖x‖) heq
    rw [norm_mul, norm_one] at hnorm
    have hn5 : ‖a3EigMu 5‖ < 1 := by
      rw [a3EigMu_def, norm_inv]; exact inv_lt_one_of_one_lt₀ hn1
    have hn5_nn : 0 ≤ ‖a3EigMu 5‖ := norm_nonneg _
    nlinarith

private lemma a3BilinC_vanish_off_pairs :
    ∀ i j : Fin 6,
      ¬((i = 0 ∧ j = 5) ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 4) ∨ (i = 4 ∧ j = 1) ∨
        (i = 2 ∧ j = 2) ∨ (i = 3 ∧ j = 3)) →
      a3BilinC (a3EigVec i) (a3EigVec j) = 0 := by
  intro i j hnot
  by_cases hij : i = j
  · subst hij; exact a3BilinC_diag_vanish i (by fin_cases i <;> simp at hnot ⊢)
  · by_cases h23 : (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
    · rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact a3BilinC_eig2_values.2.2
      · rw [a3BilinC_symm]; exact a3BilinC_eig2_values.2.2
    · exact a3BilinC_eig_kill (a3EigMu_prod_ne_one i j hij
        (fun h ↦ hnot (Or.inl h)) (fun h ↦ hnot (Or.inr (Or.inl h)))
        (fun h ↦ hnot (Or.inr (Or.inr (Or.inl h))))
        (fun h ↦ hnot (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        (fun h ↦ h23 (Or.inl h)) (fun h ↦ h23 (Or.inr h)))

private lemma a3BilinC_QMap (w : Fin 6 → ℂ) :
    let x := ∑ j : Fin 6, w j • a3EigVec j
    a3BilinC x x =
      2 * (168 * (a3Y1 : ℂ) ^ 2 - 216) * (w 0 * w 5) +
        2 * (168 * (a3Y2 : ℂ) ^ 2 - 216) * (w 1 * w 4) +
        6 * w 2 ^ 2 + 4 * w 3 ^ 2 := by
  intro x
  dsimp [x]
  rw [a3BilinC_sum_left]
  simp_rw [a3BilinC_sum_right, a3BilinC_smul_left, a3BilinC_smul_right]
  have ⟨h05, h14, _, _⟩ := a3BilinC_cross_nonzero
  have h50 : a3BilinC (a3EigVec 5) (a3EigVec 0) = 168 * (a3Y1 : ℂ) ^ 2 - 216 := by
    rw [a3BilinC_symm, h05]
  have h41 : a3BilinC (a3EigVec 4) (a3EigVec 1) = 168 * (a3Y2 : ℂ) ^ 2 - 216 := by
    rw [a3BilinC_symm, h14]
  have ⟨h22, h33, _⟩ := a3BilinC_eig2_values
  simp only [Fin.sum_univ_six]
  simp_rw [a3BilinC_vanish_off_pairs 0 0 (by decide), a3BilinC_vanish_off_pairs 0 1 (by decide),
    a3BilinC_vanish_off_pairs 0 2 (by decide), a3BilinC_vanish_off_pairs 0 3 (by decide),
    a3BilinC_vanish_off_pairs 0 4 (by decide), a3BilinC_vanish_off_pairs 1 0 (by decide),
    a3BilinC_vanish_off_pairs 1 1 (by decide), a3BilinC_vanish_off_pairs 1 2 (by decide),
    a3BilinC_vanish_off_pairs 1 3 (by decide), a3BilinC_vanish_off_pairs 1 5 (by decide),
    a3BilinC_vanish_off_pairs 2 0 (by decide), a3BilinC_vanish_off_pairs 2 1 (by decide),
    a3BilinC_vanish_off_pairs 2 3 (by decide), a3BilinC_vanish_off_pairs 2 4 (by decide),
    a3BilinC_vanish_off_pairs 2 5 (by decide), a3BilinC_vanish_off_pairs 3 0 (by decide),
    a3BilinC_vanish_off_pairs 3 1 (by decide), a3BilinC_vanish_off_pairs 3 2 (by decide),
    a3BilinC_vanish_off_pairs 3 4 (by decide), a3BilinC_vanish_off_pairs 3 5 (by decide),
    a3BilinC_vanish_off_pairs 4 0 (by decide), a3BilinC_vanish_off_pairs 4 2 (by decide),
    a3BilinC_vanish_off_pairs 4 3 (by decide), a3BilinC_vanish_off_pairs 4 4 (by decide),
    a3BilinC_vanish_off_pairs 4 5 (by decide), a3BilinC_vanish_off_pairs 5 1 (by decide),
    a3BilinC_vanish_off_pairs 5 2 (by decide), a3BilinC_vanish_off_pairs 5 3 (by decide),
    a3BilinC_vanish_off_pairs 5 4 (by decide), a3BilinC_vanish_off_pairs 5 5 (by decide),
    h05, h14, h22, h33, h41, h50]
  ring

/-- Case-1 counterexample to printed Eq. (665): evaluating `I_2` at `w = (0, 0, 0, 1, 0, 0)` (the
4th eigenbasis vector `a3EigVec 3 = a3EigVec2A = (0, 0, 0, 1, 0, -1)`) yields `4 ≠ 0`, whereas Eq.
(665) omits `w_4` and evaluates to `0` at `w_1 = w_2 = w_3 = w_5 = w_6 = 0`. -/
theorem eq665_printed_counterexample :
    a3QuadInvariant.eval a3EigVec2A = 4 ∧
      (Complex.I * ((0 : ℂ) ^ 2 - 4 * (3 + 2 * Real.sqrt 3) * (0 * 0) -
        4 * (3 - 2 * Real.sqrt 3) * (0 * 0))) ≠ 4 := by
  constructor
  · have hC := a3BilinC_QMap (fun j : Fin 6 ↦ if j = 3 then 1 else 0)
    have hx : (∑ j : Fin 6, (if j = (3 : Fin 6) then (1 : ℂ) else 0) • a3EigVec j) =
        fun k ↦ (a3EigVec2A k : ℂ) := by
      rw [Finset.sum_eq_single 3]
      · simp [a3EigVec_def]
      · intro j _ hj; simp [hj]
      · intro h3; exact absurd (Finset.mem_univ 3) h3
    rw [hx] at hC
    have h4C : a3BilinC (fun k ↦ (a3EigVec2A k : ℂ)) (fun k ↦ (a3EigVec2A k : ℂ)) = 4 := by
      simpa using hC
    have heval : (a3QuadInvariant.eval a3EigVec2A : ℂ) =
        a3BilinC (fun k ↦ (a3EigVec2A k : ℂ)) (fun k ↦ (a3EigVec2A k : ℂ)) := by
      rw [a3QuadInvariant_def]
      simp only [map_sum, map_mul, eval_C, eval_X]
      dsimp [a3BilinC]
      push_cast; rfl
    exact_mod_cast heval.trans h4C
  · norm_num

/-! ### Degree-4 uniqueness (`I_4 ∈ ℝ · I_2^2`) via 4-quadratic basis and root certificate -/

private def sigmaL'MatInv : Matrix (Fin 6) (Fin 6) ℤ := sigmaPlusMat * sigmaMinusMat

private def a3B1Mat : Matrix (Fin 6) (Fin 6) ℤ :=
  a3ExtCartanMatrix * (sigmaL'Mat + sigmaL'MatInv + (2 : ℤ) • 1)

private noncomputable def a3BasisQuad (a : Fin 4) : MvPolynomial (Fin 6) ℝ :=
  match a with
  | 0 => a3QuadInvariant
  | 1 => ∑ i : Fin 6, ∑ j : Fin 6, MvPolynomial.C (a3B1Mat i j : ℝ) * X i * X j
  | 2 => (-X 0 + X 2 - X 4) ^ 2
  | 3 => (X 3 - X 5) ^ 2

private lemma a3B1_QMap (w : Fin 6 → ℂ) :
    ((a3BasisQuad 1).map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) =
      2 * (a3Y1 : ℂ) ^ 2 * (168 * (a3Y1 : ℂ) ^ 2 - 216) * (w 0 * w 5) +
        2 * (a3Y2 : ℂ) ^ 2 * (168 * (a3Y2 : ℂ) ^ 2 - 216) * (w 1 * w 4) := by
  let x : Fin 6 → ℂ := ∑ j : Fin 6, w j • a3EigVec j
  have hsLinv_eig (j : Fin 6) :
      (sigmaL'MatInv.map Int.cast : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ a3EigVec j =
        (a3EigMu j)⁻¹ • a3EigVec j := by
    have hmu : a3EigMu j ≠ 0 := by
      have ⟨hz1, _, _⟩ := a3Z1_props
      have ⟨hz2, _, _⟩ := a3Z2_props
      fin_cases j <;> simp [a3EigMu_def, hz1, hz2]
    have h1 := a3EigVec_sigmaL'_eig j
    have h2 := congrArg (fun v ↦ (sigmaL'MatInv.map Int.cast : Matrix (Fin 6) (Fin 6) ℂ) *ᵥ v) h1
    have hinv2 : sigmaL'MatInv * sigmaL'Mat = 1 := by
      rw [sigmaL'Mat_def]; dsimp [sigmaL'MatInv]
      rw [mul_assoc, ← mul_assoc sigmaMinusMat, sigmaMinusMat_sq, one_mul, sigmaPlusMat_sq]
    have hinv2C : (sigmaL'MatInv.map Int.cast : Matrix (Fin 6) (Fin 6) ℂ) * sigmaL'MatC = 1 := by
      ext a b
      have hk := congrArg (fun r : ℤ ↦ (r : ℂ)) (congrFun (congrFun hinv2 a) b)
      simp only [sigmaL'MatC_def, Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hk ⊢
      push_cast at hk ⊢
      simpa [apply_ite (Int.cast : ℤ → ℂ)] using hk
    rw [Matrix.mulVec_mulVec, hinv2C, Matrix.one_mulVec, Matrix.mulVec_smul] at h2
    have h3 := congrArg (fun v ↦ (a3EigMu j)⁻¹ • v) h2
    rw [smul_smul, inv_mul_cancel₀ hmu, one_smul] at h3
    exact h3.symm
  have hev_form : ((a3BasisQuad 1).map (algebraMap ℝ ℂ)).eval x =
      a3BilinC x (sigmaL'MatC *ᵥ x + sigmaL'MatInv.map Int.cast *ᵥ x + (2 : ℂ) • x) := by
    dsimp [a3BasisQuad, a3BilinC, a3B1Mat]
    simp only [map_sum, map_mul, MvPolynomial.map_X, eval_X, map_intCast]
    have hrow : ∀ i k : Fin 6,
        ((a3ExtCartanMatrix * (sigmaL'Mat + sigmaL'MatInv + (2 : ℤ) • 1)) i k : ℂ) =
          ∑ m : Fin 6, (a3ExtCartanMatrix i m : ℂ) *
            ((sigmaL'MatC m k) + (sigmaL'MatInv.map Int.cast) m k +
              if m = k then (2 : ℂ) else 0) := by
      intro i k
      simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Int.cast_sum, Int.cast_mul, Int.cast_add,
        Int.cast_ite, Int.cast_ofNat, Int.cast_zero, sigmaL'MatC_def, Matrix.map_apply]
    simp_rw [hrow]
    trans ∑ i : Fin 6, ∑ m : Fin 6, (a3ExtCartanMatrix i m : ℂ) * x i *
        (∑ k : Fin 6, ((sigmaL'MatC m k + (sigmaL'MatInv.map Int.cast) m k +
          if m = k then (2 : ℂ) else 0) * x k))
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1
      have hite : ∑ k : Fin 6, (if m = k then (2 : ℂ) else 0) * x k = (2 : ℂ) * x m := by
        simp [ite_mul]
      dsimp [Matrix.mulVec, dotProduct]
      simp only [Matrix.map_apply, sigmaL'MatC_def]
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hite]
  rw [hev_form]
  have hy_eig : ∀ j : Fin 6,
      sigmaL'MatC *ᵥ a3EigVec j + sigmaL'MatInv.map Int.cast *ᵥ a3EigVec j +
        (2 : ℂ) • a3EigVec j =
      (match j with
        | 0 => (a3Y1 : ℂ) ^ 2 | 1 => (a3Y2 : ℂ) ^ 2 | 2 => 0
        | 3 => 0 | 4 => (a3Y2 : ℂ) ^ 2 | 5 => (a3Y1 : ℂ) ^ 2) • a3EigVec j := by
    intro j
    rw [a3EigVec_sigmaL'_eig, hsLinv_eig, ← add_smul, ← add_smul]
    congr 1
    have ⟨hz1, hz1s, _⟩ := a3Z1_props
    have ⟨hz2, hz2s, _⟩ := a3Z2_props
    have hsq1 : a3Z1 ^ 2 + (a3Z1⁻¹) ^ 2 + 2 = (a3Z1 + a3Z1⁻¹) ^ 2 := by
      rw [add_sq, mul_assoc, mul_inv_cancel₀ hz1, mul_one]; ring
    have hsq2 : a3Z2 ^ 2 + (a3Z2⁻¹) ^ 2 + 2 = (a3Z2 + a3Z2⁻¹) ^ 2 := by
      rw [add_sq, mul_assoc, mul_inv_cancel₀ hz2, mul_one]; ring
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by fin_cases j <;> simp
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [a3EigMu_def]; dsimp only; rw [← inv_pow, hsq1, hz1s]
    · rw [a3EigMu_def]; dsimp only; rw [← inv_pow, hsq2, hz2s]
    · rw [a3EigMu_def]; dsimp only; norm_num
    · rw [a3EigMu_def]; dsimp only; norm_num
    · rw [a3EigMu_def]; dsimp only; rw [inv_inv, ← inv_pow, add_comm (a3Z2⁻¹ ^ 2), hsq2, hz2s]
    · rw [a3EigMu_def]; dsimp only; rw [inv_inv, ← inv_pow, add_comm (a3Z1⁻¹ ^ 2), hsq1, hz1s]
  have hvec : sigmaL'MatC *ᵥ x + sigmaL'MatInv.map Int.cast *ᵥ x + (2 : ℂ) • x =
      ∑ j : Fin 6, (w j * match j with
        | 0 => (a3Y1 : ℂ) ^ 2 | 1 => (a3Y2 : ℂ) ^ 2 | 2 => 0
        | 3 => 0 | 4 => (a3Y2 : ℂ) ^ 2 | 5 => (a3Y1 : ℂ) ^ 2) • a3EigVec j := by
    dsimp [x]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.smul_sum, smul_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show ((2 : ℂ) * w j) • a3EigVec j = w j • ((2 : ℂ) • a3EigVec j) by
        rw [smul_smul, mul_comm], ← smul_add, ← smul_add, hy_eig j, smul_smul]
  rw [hvec]
  dsimp [x]
  rw [a3BilinC_sum_left]
  simp_rw [a3BilinC_sum_right, a3BilinC_smul_left, a3BilinC_smul_right]
  have ⟨h05, h14, _, _⟩ := a3BilinC_cross_nonzero
  have h50 : a3BilinC (a3EigVec 5) (a3EigVec 0) = 168 * (a3Y1 : ℂ) ^ 2 - 216 := by
    rw [a3BilinC_symm, h05]
  have h41 : a3BilinC (a3EigVec 4) (a3EigVec 1) = 168 * (a3Y2 : ℂ) ^ 2 - 216 := by
    rw [a3BilinC_symm, h14]
  simp only [Fin.sum_univ_six, mul_zero, zero_mul]
  simp_rw [a3BilinC_vanish_off_pairs 0 0 (by decide), a3BilinC_vanish_off_pairs 0 1 (by decide),
    a3BilinC_vanish_off_pairs 0 4 (by decide), a3BilinC_vanish_off_pairs 1 0 (by decide),
    a3BilinC_vanish_off_pairs 1 1 (by decide), a3BilinC_vanish_off_pairs 1 5 (by decide),
    a3BilinC_vanish_off_pairs 2 0 (by decide), a3BilinC_vanish_off_pairs 2 1 (by decide),
    a3BilinC_vanish_off_pairs 2 4 (by decide), a3BilinC_vanish_off_pairs 2 5 (by decide),
    a3BilinC_vanish_off_pairs 3 0 (by decide), a3BilinC_vanish_off_pairs 3 1 (by decide),
    a3BilinC_vanish_off_pairs 3 4 (by decide), a3BilinC_vanish_off_pairs 3 5 (by decide),
    a3BilinC_vanish_off_pairs 4 0 (by decide), a3BilinC_vanish_off_pairs 4 4 (by decide),
    a3BilinC_vanish_off_pairs 4 5 (by decide), a3BilinC_vanish_off_pairs 5 1 (by decide),
    a3BilinC_vanish_off_pairs 5 4 (by decide), a3BilinC_vanish_off_pairs 5 5 (by decide),
    h05, h14, h41, h50]
  ring

private lemma a3U3U4_QMap (w : Fin 6 → ℂ) :
    ((a3BasisQuad 2).map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) = 9 * w 2 ^ 2 ∧
      ((a3BasisQuad 3).map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) =
        4 * w 3 ^ 2 := by
  have hq4 (j : Fin 6) :
      -(a3EigVec j 0) + a3EigVec j 2 - a3EigVec j 4 = if j = 2 then 3 else 0 := by
    fin_cases j
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]; ring
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]; ring
    · simp [a3EigVec_def, a3EigVec2B_def]; norm_num
    · simp [a3EigVec_def, a3EigVec2A_def]
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]; ring
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]; ring
  have hq3 (j : Fin 6) :
      a3EigVec j 3 - a3EigVec j 5 = if j = 3 then 2 else 0 := by
    fin_cases j
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]
    · simp [a3EigVec_def, a3EigVec2B_def]
    · simp [a3EigVec_def, a3EigVec2A_def]; norm_num
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]
    · simp [a3EigVec_def, qMinusVec_def, qPlusVec_def, a3CartanEigVecOfY_def]
  constructor
  · dsimp [a3BasisQuad]
    simp only [map_pow, map_sub, map_add, map_neg, MvPolynomial.map_X, eval_X,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hlin : -(∑ j : Fin 6, w j * a3EigVec j 0) + (∑ j : Fin 6, w j * a3EigVec j 2) -
        (∑ j : Fin 6, w j * a3EigVec j 4) =
        ∑ j : Fin 6, w j * (-(a3EigVec j 0) + a3EigVec j 2 - a3EigVec j 4) := by
      simp only [mul_add, mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_neg_distrib]
    rw [hlin]; simp [hq4]; ring
  · dsimp [a3BasisQuad]
    simp only [map_pow, map_sub, MvPolynomial.map_X, eval_X, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    have hlin : (∑ j : Fin 6, w j * a3EigVec j 3) - (∑ j : Fin 6, w j * a3EigVec j 5) =
        ∑ j : Fin 6, w j * (a3EigVec j 3 - a3EigVec j 5) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hlin]; simp [hq3]; ring

private def deg4BasisPairs : Fin 10 → Fin 4 × Fin 4
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (0, 3)
  | 4 => (1, 1) | 5 => (1, 2) | 6 => (1, 3)
  | 7 => (2, 2) | 8 => (2, 3) | 9 => (3, 3)

private def deg4OrbitRoots : Fin 10 → Fin 6 → ℤ
  | 0 => ![1, 0, 0, 0, 0, 0]
  | 1 => ![0, 1, 0, 0, 0, 0]
  | 2 => ![1, 1, 1, 1, 0, 0]
  | 3 => ![0, 0, 1, 0, 0, 0]
  | 4 => ![0, 1, 1, 1, 0, 0]
  | 5 => ![1, 1, 2, 1, 0, 1]
  | 6 => ![1, 1, 1, 1, 2, 1]
  | 7 => ![0, 0, 0, 1, 0, 0]
  | 8 => ![1, 1, 3, 1, 1, 2]
  | 9 => ![1, 1, 2, 3, 2, 1]

private lemma a3ExtCartanMatrix_explicit :
    a3ExtCartanMatrix = Matrix.of fun i j : Fin 6 ↦
      match i.val, j.val with
      | 0, 0 => 2 | 0, 1 => -1
      | 1, 0 => -1 | 1, 1 => 2 | 1, 2 => -1
      | 2, 1 => -1 | 2, 2 => 2 | 2, 3 => -1 | 2, 5 => -1
      | 3, 2 => -1 | 3, 3 => 2 | 3, 4 => -1
      | 4, 3 => -1 | 4, 4 => 2 | 4, 5 => -1
      | 5, 2 => -1 | 5, 4 => -1 | 5, 5 => 2
      | _, _ => 0 := by
  ext i j; exact a3ExtCartanMatrix_apply i j

private lemma deg4OrbitRoots_in_orbit (k : Fin 10)
    {P : MvPolynomial (Fin 6) ℝ} (hinv : IsA3WeylInvariant P) :
    P.eval (fun j ↦ (deg4OrbitRoots k j : ℝ)) = P.eval (Pi.single 0 1) := by
  have hs := (isA3WeylInvariant_iff_simpleRefl P).mp hinv
  have hstep : ∀ (i : Fin 6) (u v : Fin 6 → ℤ),
      Matrix.reflMatrix a3ExtCartanMatrix i *ᵥ u = v →
      P.eval (fun j ↦ (v j : ℝ)) = P.eval (fun j ↦ (u j : ℝ)) := by
    intro i u v huv
    have hr : a3ExtCoordRefl i (fun j ↦ (u j : ℝ)) = fun j ↦ (v j : ℝ) := by
      ext j
      have hj := congrArg (fun z : ℤ ↦ (z : ℝ)) (congrFun huv j)
      simp only [a3ExtCoordRefl_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
        Matrix.map_apply] at hj ⊢
      push_cast at hj ⊢; exact hj
    rw [← hr, hs i]
  have e0 : (fun j : Fin 6 ↦ ((![1, 0, 0, 0, 0, 0] : Fin 6 → ℤ) j : ℝ)) = Pi.single 0 1 := by
    ext j; fin_cases j <;> simp
  fin_cases k <;> dsimp [deg4OrbitRoots]
  · rw [e0]
  · rw [hstep 0 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 3 ![1, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 1 ![0, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![0, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 0 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 3 ![0, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![0, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 0 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 2 ![1, 1, 1, 1, 0, 1] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 5 ![1, 1, 1, 1, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 3 ![1, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 4 ![1, 1, 1, 1, 0, 1] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 5 ![1, 1, 1, 1, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 3 ![1, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 2 ![0, 0, 1, 1, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 3 ![0, 0, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![0, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![0, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 0 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 2 ![1, 1, 1, 1, 1, 2] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 5 ![1, 1, 1, 1, 1, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 4 ![1, 1, 1, 1, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 3 ![1, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]
  · rw [hstep 3 ![1, 1, 2, 1, 2, 1] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 4 ![1, 1, 2, 1, 0, 1] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 1, 1, 0, 1] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 5 ![1, 1, 1, 1, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 3 ![1, 1, 1, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 2 ![1, 1, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide),
      hstep 1 ![1, 0, 0, 0, 0, 0] _ (by rw [a3ExtCartanMatrix_explicit]; decide), e0]

private def deg4EvalMatZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![4, 4, 2, 0, 4, 2, 0, 1, 0, 0],
    ![4, 8, 0, 0, 16, 0, 0, 0, 0, 0],
    ![4, 0, 0, 2, 0, 0, 0, 0, 0, 1],
    ![4, 12, 2, 0, 36, 6, 0, 1, 0, 0],
    ![4, 0, 2, 2, 0, 0, 0, 1, 1, 1],
    ![4, -4, 2, 0, 4, -2, 0, 1, 0, 0],
    ![4, -8, 8, 0, 16, -16, 0, 16, 0, 0],
    ![4, 8, 0, 2, 16, 0, 4, 0, 0, 1],
    ![4, -8, 2, 2, 16, -4, -4, 1, 1, 1],
    ![4, -28, 2, 8, 196, -14, -56, 1, 4, 16]]

private def deg4InvCertZ : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of ![
    ![-48, 24, 24, 12, 24, 36, 0, -24, -24, 0],
    ![36, 0, -12, -12, -12, -24, 0, 12, 12, 0],
    ![184, -60, -72, -48, -72, -72, -4, 72, 72, 0],
    ![136, -48, 0, -26, -88, -122, 0, 48, 104, -4],
    ![-6, 0, 0, 3, 0, 3, 0, 0, 0, 0],
    ![-48, 0, 24, 24, 24, 24, 0, -24, -24, 0],
    ![-48, 0, 0, 12, 24, 36, 0, 0, -24, 0],
    ![-104, 24, 48, 36, 48, 36, 8, -48, -48, 0],
    ![-264, 96, 0, 60, 192, 108, 0, -96, -96, 0],
    ![-80, 0, 0, 4, 80, 100, 0, 0, -112, 8]]

private lemma deg4_cert_mul : deg4InvCertZ * deg4EvalMatZ = (96 : ℤ) • 1 := by decide

private lemma deg4Basis_eval_root (k l : Fin 10) :
    ((a3BasisQuad (deg4BasisPairs l).1 * a3BasisQuad (deg4BasisPairs l).2).eval
      (fun j ↦ (deg4OrbitRoots k j : ℝ))) = (deg4EvalMatZ k l : ℝ) := by
  let qZ (a : Fin 4) (x : Fin 6 → ℤ) : ℤ := match a with
    | 0 => ∑ i : Fin 6, ∑ j : Fin 6, a3ExtCartanMatrix i j * x i * x j
    | 1 => ∑ i : Fin 6, ∑ j : Fin 6, a3B1Mat i j * x i * x j
    | 2 => (-x 0 + x 2 - x 4) ^ 2
    | 3 => (x 3 - x 5) ^ 2
  have hq : ∀ a : Fin 4,
      (a3BasisQuad a).eval (fun j ↦ (deg4OrbitRoots k j : ℝ)) =
        (qZ a (deg4OrbitRoots k) : ℝ) := by
    intro a
    fin_cases a
    · dsimp [a3BasisQuad, qZ]; rw [a3QuadInvariant_def]
      simp only [eval_sum, eval_mul, eval_C, eval_X]; push_cast; rfl
    · dsimp [a3BasisQuad, qZ]
      simp only [eval_sum, eval_mul, eval_C, eval_X]; push_cast; rfl
    · dsimp [a3BasisQuad, qZ]
      simp only [map_pow, map_sub, map_add, map_neg, eval_X]; push_cast; rfl
    · dsimp [a3BasisQuad, qZ]
      simp only [map_pow, map_sub, eval_X]; push_cast; rfl
  rw [map_mul, hq, hq]
  norm_cast
  dsimp [qZ, a3B1Mat, sigmaL'MatInv]
  rw [sigmaL'Mat_def, sigmaMinusMat_eq, sigmaPlusMat_eq, a3ExtCartanMatrix_explicit]
  fin_cases k <;> fin_cases l <;> decide

/-- Every degree-4 homogeneous polynomial invariant under `W((A₃)_{-2})` is a real scalar multiple
of `a3QuadInvariant ^ 2` (`I_4 ∈ ℝ · I_2^2`, §3.1, line 667). -/
theorem a3Invariant_deg_four {P : MvPolynomial (Fin 6) ℝ}
    (hdeg : P.IsHomogeneous 4) (hinv : IsA3WeylInvariant P) :
    P = (P.eval (Pi.single 0 1) / 4) • a3QuadInvariant ^ 2 := by
  let c : ℝ := P.eval (Pi.single 0 1) / 4
  let R : MvPolynomial (Fin 6) ℝ := P - c • a3QuadInvariant ^ 2
  have hQ2_inv : IsA3WeylInvariant (a3QuadInvariant ^ 2) := by
    rw [isA3WeylInvariant_iff_simpleRefl]
    intro i x
    have hq := (isA3WeylInvariant_iff_simpleRefl a3QuadInvariant).mp
      a3QuadInvariant_isA3WeylInvariant i x
    simp only [map_pow, hq]
  have hRdeg : R.IsHomogeneous 4 := by
    refine hdeg.sub ?_
    rw [Algebra.smul_def, algebraMap_eq, sq]
    simpa only [zero_add] using (isHomogeneous_C _ _).mul
      (a3QuadInvariant_isHomogeneous.mul a3QuadInvariant_isHomogeneous)
  have hRinv : IsA3WeylInvariant R := by
    rw [isA3WeylInvariant_iff_simpleRefl]
    intro i x
    have hp := (isA3WeylInvariant_iff_simpleRefl P).mp hinv i x
    have hq2 := (isA3WeylInvariant_iff_simpleRefl (a3QuadInvariant ^ 2)).mp hQ2_inv i x
    simp only [R, map_sub, smul_eq_C_mul, map_mul, eval_C, hp, hq2]
  have hR_e0 : R.eval (Pi.single 0 1) = 0 := by
    simp [R, c, smul_eq_C_mul, a3QuadInvariant_eval_single 0]; ring
  obtain ⟨hPW_deg, hsupp, hsmin⟩ := a3Weyl_pullback_exponents hRdeg hRinv
  let RW := MvPolynomial.aeval a3EigLinearForm (R.map (algebraMap ℝ ℂ))
  have ha_even : ∀ a ∈ RW.support,
      a 0 = a 5 ∧ a 1 = a 4 ∧ Even (a 2) ∧ Even (a 3) := by
    intro a ha
    have ⟨h05, h14, h23⟩ := hsupp a ha
    have hmon_map : ∀ b ∈ RW.support,
        MvPolynomial.aeval (fun j : Fin 6 ↦ (match j with
          | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1
          | 5 => -X 0 : MvPolynomial (Fin 6) ℂ))
          (MvPolynomial.monomial b (RW.coeff b)) =
          MvPolynomial.monomial b (RW.coeff b * (-1 : ℂ) ^ b 2) := by
      intro b hb
      have ⟨hb05, hb14, _⟩ := hsupp b hb
      rw [show MvPolynomial.monomial b (RW.coeff b) =
          MvPolynomial.C (RW.coeff b) * ∏ j : Fin 6, MvPolynomial.X j ^ b j by
        rw [monomial_eq]
        congr 1
        exact Finset.prod_subset (Finset.subset_univ b.support) fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.mp hj]]
      simp only [map_mul, aeval_C, map_prod, map_pow, aeval_X, algebraMap_eq]
      rw [Fin.prod_univ_six]
      have hnegX (i : Fin 6) (k : ℕ) : (-MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) ^ k =
          MvPolynomial.C ((-1 : ℂ) ^ k) * MvPolynomial.X i ^ k := by
        rw [show (-MvPolynomial.X i : MvPolynomial (Fin 6) ℂ) =
          MvPolynomial.C (-1 : ℂ) * MvPolynomial.X i by simp, mul_pow, ← C_pow]
      dsimp only
      rw [hnegX, hnegX, hnegX, hnegX, hnegX]
      have hsign : ((-1 : ℂ) ^ b 0 * (-1 : ℂ) ^ b 1 * (-1 : ℂ) ^ b 2 *
          (-1 : ℂ) ^ b 4 * (-1 : ℂ) ^ b 5) = (-1 : ℂ) ^ b 2 := by
        rw [hb05, hb14]
        have hp5 : (-1 : ℂ) ^ b 5 * (-1 : ℂ) ^ b 5 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        have hp4 : (-1 : ℂ) ^ b 4 * (-1 : ℂ) ^ b 4 = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        linear_combination (-1 : ℂ) ^ b 2 * (-1 : ℂ) ^ b 4 * (-1 : ℂ) ^ b 4 * hp5 +
          (-1 : ℂ) ^ b 2 * hp4
      have hprodX' : ((MvPolynomial.X 5 : MvPolynomial (Fin 6) ℂ) ^ b 0 *
            MvPolynomial.X 4 ^ b 1 * MvPolynomial.X 2 ^ b 2 *
            MvPolynomial.X 3 ^ b 3 * MvPolynomial.X 1 ^ b 4 * MvPolynomial.X 0 ^ b 5) =
          ∏ j : Fin 6, MvPolynomial.X j ^ b j := by
        rw [Fin.prod_univ_six, hb05, hb14]; ring
      calc
        C (RW.coeff b) * ((C ((-1 : ℂ) ^ b 0) * X 5 ^ b 0) * (C ((-1 : ℂ) ^ b 1) * X 4 ^ b 1) *
            (C ((-1 : ℂ) ^ b 2) * X 2 ^ b 2) * X 3 ^ b 3 *
            (C ((-1 : ℂ) ^ b 4) * X 1 ^ b 4) * (C ((-1 : ℂ) ^ b 5) * X 0 ^ b 5))
          = C (RW.coeff b * ((-1 : ℂ) ^ b 0 * (-1 : ℂ) ^ b 1 * (-1 : ℂ) ^ b 2 *
              (-1 : ℂ) ^ b 4 * (-1 : ℂ) ^ b 5)) *
              (X 5 ^ b 0 * X 4 ^ b 1 * X 2 ^ b 2 * X 3 ^ b 3 * X 1 ^ b 4 * X 0 ^ b 5) := by
              simp only [C_mul]; ring
        _ = C (RW.coeff b * (-1 : ℂ) ^ b 2) * ∏ j : Fin 6, X j ^ b j := by
              rw [hsign, hprodX']
        _ = MvPolynomial.monomial b (RW.coeff b * (-1 : ℂ) ^ b 2) := by
              rw [monomial_eq]
              congr 1; symm
              exact Finset.prod_subset (Finset.subset_univ b.support) fun j _ hj ↦ by
                simp [Finsupp.notMem_support_iff.mp hj]
    have hcoeff := congrArg (fun Q : MvPolynomial (Fin 6) ℂ ↦ Q.coeff a) hsmin
    have hsum_lhs :
        (MvPolynomial.aeval (fun j : Fin 6 ↦ (match j with
          | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1
          | 5 => -X 0 : MvPolynomial (Fin 6) ℂ)) RW).coeff a =
          RW.coeff a * (-1 : ℂ) ^ a 2 := by
      conv_lhs => rw [RW.as_sum, map_sum]
      rw [Finset.sum_congr rfl hmon_map, MvPolynomial.coeff_sum]
      simp_rw [coeff_monomial]
      rw [Finset.sum_ite_eq' RW.support a]
      simp [ha]
    change (MvPolynomial.aeval (fun j : Fin 6 ↦ (match j with
      | 0 => -X 5 | 1 => -X 4 | 2 => -X 2 | 3 => X 3 | 4 => -X 1
      | 5 => -X 0 : MvPolynomial (Fin 6) ℂ)) RW).coeff a = RW.coeff a at hcoeff
    rw [hsum_lhs] at hcoeff
    have hpow2 : (-1 : ℂ) ^ a 2 = 1 :=
      mul_left_cancel₀ (mem_support_iff.mp ha) (by simpa only [mul_one] using hcoeff)
    have ha2 : Even (a 2) := by
      rcases Nat.even_or_odd (a 2) with hev | ⟨k, hk⟩
      · exact hev
      · exfalso; rw [hk, pow_add, pow_mul] at hpow2; norm_num at hpow2
    have ha3 : Even (a 3) := (Nat.even_add.mp h23).mp ha2
    exact ⟨h05, h14, ha2, ha3⟩
  let QW (u : Fin 4) : MvPolynomial (Fin 6) ℂ :=
    MvPolynomial.aeval a3EigLinearForm ((a3BasisQuad u).map (algebraMap ℝ ℂ))
  have hQW_eval (u : Fin 4) (w : Fin 6 → ℂ) :
      (QW u).eval w =
        ((a3BasisQuad u).map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) := by
    dsimp [QW]
    have hev_a : ∀ (Q : MvPolynomial (Fin 6) ℂ),
        (MvPolynomial.aeval a3EigLinearForm Q).eval w =
          Q.eval (fun i ↦ (a3EigLinearForm i).eval w) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C r => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]
    rw [hev_a, show (fun i ↦ (a3EigLinearForm i).eval w) = ∑ j : Fin 6, w j • a3EigVec j from
      funext fun i ↦ a3EigLinearForm_eval w i]
  let α₀ : ℂ := 2 * (168 * (a3Y1 : ℂ) ^ 2 - 216)
  let α₁ : ℂ := 2 * (168 * (a3Y2 : ℂ) ^ 2 - 216)
  have ⟨_, _, hne0, hne1⟩ := a3BilinC_cross_nonzero
  have hα₀ : α₀ ≠ 0 := mul_ne_zero (by norm_num) hne0
  have hα₁ : α₁ ≠ 0 := mul_ne_zero (by norm_num) hne1
  have hdiffY : (a3Y1 : ℂ) ^ 2 - (a3Y2 : ℂ) ^ 2 ≠ 0 := by
    have hs3_lt3 : Real.sqrt 3 < 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hy1 : a3Y1 ^ 2 = 3 + Real.sqrt 3 := by
      rw [a3Y1_def]; exact Real.sq_sqrt (by linarith [sqrt3_gt1])
    have hy2 : a3Y2 ^ 2 = 3 - Real.sqrt 3 := by
      rw [a3Y2_def]; exact Real.sq_sqrt (by linarith [hs3_lt3])
    have hneR : a3Y1 ^ 2 - a3Y2 ^ 2 ≠ 0 := by
      rw [hy1, hy2, show (3 + Real.sqrt 3) - (3 - Real.sqrt 3) = 2 * Real.sqrt 3 by ring]
      positivity
    exact_mod_cast hneR
  have hQW0 : QW 0 = MvPolynomial.C α₀ * (X 0 * X 5) + MvPolynomial.C α₁ * (X 1 * X 4) +
      MvPolynomial.C 6 * X 2 ^ 2 + MvPolynomial.C 4 * X 3 ^ 2 := by
    apply MvPolynomial.funext; intro w
    rw [hQW_eval 0 w]
    have hev : ((a3BasisQuad 0).map (algebraMap ℝ ℂ)).eval (∑ j : Fin 6, w j • a3EigVec j) =
        a3BilinC (∑ j : Fin 6, w j • a3EigVec j) (∑ j : Fin 6, w j • a3EigVec j) := by
      dsimp [a3BasisQuad, a3BilinC]
      rw [a3QuadInvariant_def]
      simp only [map_sum, map_mul, MvPolynomial.map_X, eval_X, map_intCast]
    rw [hev, a3BilinC_QMap]
    dsimp [α₀, α₁]
    simp only [map_add, map_mul, eval_C, eval_X, map_pow]
  have hQW1 : QW 1 = MvPolynomial.C ((a3Y1 : ℂ) ^ 2 * α₀) * (X 0 * X 5) +
      MvPolynomial.C ((a3Y2 : ℂ) ^ 2 * α₁) * (X 1 * X 4) := by
    apply MvPolynomial.funext; intro w
    rw [hQW_eval 1 w, a3B1_QMap]
    dsimp [α₀, α₁]
    simp only [map_add, map_mul, eval_C, eval_X]; ring
  have hQW2 : QW 2 = MvPolynomial.C 9 * X 2 ^ 2 := by
    apply MvPolynomial.funext; intro w
    rw [hQW_eval 2 w, (a3U3U4_QMap w).1]
    simp [map_mul, eval_C, map_pow, eval_X]
  have hQW3 : QW 3 = MvPolynomial.C 4 * X 3 ^ 2 := by
    apply MvPolynomial.funext; intro w
    rw [hQW_eval 3 w, (a3U3U4_QMap w).2]
    simp [map_mul, eval_C, map_pow, eval_X]
  let W (u : Fin 4) : MvPolynomial (Fin 6) ℂ :=
    match u with | 0 => X 0 * X 5 | 1 => X 1 * X 4 | 2 => X 2 ^ 2 | 3 => X 3 ^ 2
  have hS : QW 0 - MvPolynomial.C (2 / 3 : ℂ) * QW 2 - QW 3 =
      MvPolynomial.C α₀ * W 0 + MvPolynomial.C α₁ * W 1 := by
    apply MvPolynomial.funext; intro w
    rw [hQW0, hQW2, hQW3]
    dsimp [W]
    simp only [map_sub, map_add, map_mul, map_pow, eval_C, eval_X]
    ring
  let D₀ : ℂ := α₀ * ((a3Y1 : ℂ) ^ 2 - (a3Y2 : ℂ) ^ 2)
  let D₁ : ℂ := α₁ * ((a3Y1 : ℂ) ^ 2 - (a3Y2 : ℂ) ^ 2)
  have hD₀ : D₀ ≠ 0 := mul_ne_zero hα₀ hdiffY
  have hD₁ : D₁ ≠ 0 := mul_ne_zero hα₁ hdiffY
  let T : Fin 4 → Fin 4 → ℂ := ![
    ![D₀⁻¹ * (-(a3Y2 : ℂ) ^ 2), D₀⁻¹, D₀⁻¹ * ((2 / 3 : ℂ) * (a3Y2 : ℂ) ^ 2),
      D₀⁻¹ * (a3Y2 : ℂ) ^ 2],
    ![D₁⁻¹ * ((a3Y1 : ℂ) ^ 2), -D₁⁻¹, D₁⁻¹ * (-(2 / 3 : ℂ) * (a3Y1 : ℂ) ^ 2),
      D₁⁻¹ * (-(a3Y1 : ℂ) ^ 2)],
    ![0, 0, (1 / 9 : ℂ), 0],
    ![0, 0, 0, (1 / 4 : ℂ)]]
  have hW_span : ∀ u : Fin 4, W u = ∑ v : Fin 4, MvPolynomial.C (T u v) * QW v := by
    intro u
    apply MvPolynomial.funext; intro w
    have hD₀' : α₀ * ((a3Y1 : ℂ) ^ 2 - (a3Y2 : ℂ) ^ 2) ≠ 0 := hD₀
    have hD₁' : α₁ * ((a3Y1 : ℂ) ^ 2 - (a3Y2 : ℂ) ^ 2) ≠ 0 := hD₁
    have hu : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by fin_cases u <;> simp
    rcases hu with rfl | rfl | rfl | rfl <;>
      · simp only [Fin.isValue, map_mul, eval_X, _root_.mul_inv_rev, mul_neg, neg_mul, one_div,
          cons_val', cons_val_fin_one, cons_val_zero, Fin.sum_univ_four, map_neg,
          hQW0, cons_val_one, hQW1, cons_val, hQW2, hQW3, map_add, eval_C, map_pow, W, T, D₀, D₁]
        first | done | (field_simp [hD₀', hD₁']; ring)
  let QSpan : Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    Submodule.span ℂ (Set.range fun l : Fin 10 ↦
      QW (deg4BasisPairs l).1 * QW (deg4BasisPairs l).2)
  have hQpair_mem (u v : Fin 4) : QW u * QW v ∈ QSpan := by
    have hmem (l : Fin 10) : QW (deg4BasisPairs l).1 * QW (deg4BasisPairs l).2 ∈ QSpan :=
      Submodule.subset_span ⟨l, rfl⟩
    fin_cases u <;> fin_cases v
    · exact hmem 0
    · exact hmem 1
    · exact hmem 2
    · exact hmem 3
    · rw [mul_comm]; exact hmem 1
    · exact hmem 4
    · exact hmem 5
    · exact hmem 6
    · rw [mul_comm]; exact hmem 2
    · rw [mul_comm]; exact hmem 5
    · exact hmem 7
    · exact hmem 8
    · rw [mul_comm]; exact hmem 3
    · rw [mul_comm]; exact hmem 6
    · rw [mul_comm]; exact hmem 8
    · exact hmem 9
  have hWpair_mem (u v : Fin 4) : W u * W v ∈ QSpan := by
    rw [hW_span u, hW_span v, Finset.sum_mul]
    refine Submodule.sum_mem _ fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun q _ ↦ ?_
    rw [show (MvPolynomial.C (T u p) * QW p) * (MvPolynomial.C (T v q) * QW q) =
        (T u p * T v q) • (QW p * QW q) by simp [smul_eq_C_mul, C_mul]; ring]
    exact Submodule.smul_mem _ _ (hQpair_mem p q)
  have hmon_mem : ∀ a ∈ RW.support, MvPolynomial.monomial a (RW.coeff a) ∈ QSpan := by
    intro a ha
    have ⟨ha05, ha14, ⟨k₂, hk₂⟩, ⟨k₃, hk₃⟩⟩ := ha_even a ha
    have hdeg_a : Finsupp.weight 1 a = 4 := hPW_deg (mem_support_iff.mp ha)
    have hsum4 : ∑ i : Fin 6, a i = 4 := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hdeg_a
    rw [Fin.sum_univ_six, ha05, ha14, hk₂, hk₃] at hsum4
    have hsum2 : a 5 + a 4 + k₂ + k₃ = 2 := by omega
    have hex_uv : ∃ u v : Fin 4,
        W 0 ^ a 5 * W 1 ^ a 4 * W 2 ^ k₂ * W 3 ^ k₃ = W u * W v := by
      have hk0 : a 5 ≤ 2 := by omega
      have hk1 : a 4 ≤ 2 := by omega
      have hk2 : k₂ ≤ 2 := by omega
      have hk3' : k₃ ≤ 2 := by omega
      interval_cases a 5 <;> interval_cases a 4 <;> interval_cases k₂ <;> interval_cases k₃ <;>
        (try omega)
      · exact ⟨3, 3, by ring⟩
      · exact ⟨2, 3, by ring⟩
      · exact ⟨2, 2, by ring⟩
      · exact ⟨1, 3, by ring⟩
      · exact ⟨1, 2, by ring⟩
      · exact ⟨1, 1, by ring⟩
      · exact ⟨0, 3, by ring⟩
      · exact ⟨0, 2, by ring⟩
      · exact ⟨0, 1, by ring⟩
      · exact ⟨0, 0, by ring⟩
    obtain ⟨u, v, huv⟩ := hex_uv
    have hmon_eq : MvPolynomial.monomial a (RW.coeff a) = RW.coeff a • (W u * W v) := by
      rw [← huv, show MvPolynomial.monomial a (RW.coeff a) =
          RW.coeff a • ∏ j : Fin 6, MvPolynomial.X j ^ a j by
        rw [smul_eq_C_mul, monomial_eq]
        congr 1
        exact Finset.prod_subset (Finset.subset_univ a.support) fun j _ hj ↦ by
          simp [Finsupp.notMem_support_iff.mp hj]]
      congr 1
      rw [Fin.prod_univ_six, ha05, ha14, hk₂, hk₃]
      dsimp [W]
      rw [← pow_mul, ← pow_mul]
      ring
    rw [hmon_eq]
    exact Submodule.smul_mem _ _ (hWpair_mem u v)
  have hRW_mem : RW ∈ QSpan := by
    rw [RW.as_sum]
    exact Submodule.sum_mem _ hmon_mem
  rw [Submodule.mem_span_range_iff_exists_fun] at hRW_mem
  obtain ⟨d, hd⟩ := hRW_mem
  have heval_aeval : ∀ (Q : MvPolynomial (Fin 6) ℂ) (w : Fin 6 → ℂ),
      (MvPolynomial.aeval a3EigLinearForm Q).eval w =
        Q.eval (fun i ↦ (a3EigLinearForm i).eval w) := by
    intro Q w
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]
  have heval_map : ∀ (Q : MvPolynomial (Fin 6) ℝ) (x : Fin 6 → ℝ),
      (Q.map (algebraMap ℝ ℂ)).eval (fun j ↦ (x j : ℂ)) = ((Q.eval x : ℝ) : ℂ) := by
    intro Q x
    induction Q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq, Complex.ofReal_add]
    | mul_X p i ih => simp only [map_mul, map_X, eval_X, ih, Complex.ofReal_mul]
  have hRC_eq : R.map (algebraMap ℝ ℂ) =
      ∑ l : Fin 10, d l • ((a3BasisQuad (deg4BasisPairs l).1).map (algebraMap ℝ ℂ) *
        (a3BasisQuad (deg4BasisPairs l).2).map (algebraMap ℝ ℂ)) := by
    apply MvPolynomial.funext; intro z
    obtain ⟨w, hw⟩ := a3EigVec_surjective z
    have hRW_eval : RW.eval w = (R.map (algebraMap ℝ ℂ)).eval z := by
      dsimp [RW]
      rw [heval_aeval, show (fun i ↦ (a3EigLinearForm i).eval w) = ∑ j : Fin 6, w j • a3EigVec j
        from funext fun i ↦ a3EigLinearForm_eval w i, hw]
    rw [← hRW_eval, ← hd]
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hQW_eval, hQW_eval, hw]
  have hmat_zero : (deg4EvalMatZ.map (Int.cast : ℤ → ℂ)) *ᵥ d = 0 := by
    ext k
    have hk := congrArg (fun Q : MvPolynomial (Fin 6) ℂ ↦
      Q.eval (fun j ↦ (deg4OrbitRoots k j : ℂ))) hRC_eq
    have hlhs : (R.map (algebraMap ℝ ℂ)).eval (fun j ↦ (deg4OrbitRoots k j : ℂ)) = 0 := by
      have hreal := deg4OrbitRoots_in_orbit k hRinv
      rw [hR_e0] at hreal
      rw [show (fun j : Fin 6 ↦ (deg4OrbitRoots k j : ℂ)) =
          fun j ↦ (((deg4OrbitRoots k j : ℤ) : ℝ) : ℂ) by ext j; simp]
      rw [heval_map, hreal, Complex.ofReal_zero]
    rw [hlhs] at hk
    simp only [map_sum, smul_eq_C_mul, map_mul, eval_C] at hk
    have hbasis (l : Fin 10) :
        ((a3BasisQuad (deg4BasisPairs l).1).map (algebraMap ℝ ℂ)).eval
            (fun j ↦ (deg4OrbitRoots k j : ℂ)) *
          ((a3BasisQuad (deg4BasisPairs l).2).map (algebraMap ℝ ℂ)).eval
            (fun j ↦ (deg4OrbitRoots k j : ℂ)) =
          (deg4EvalMatZ k l : ℂ) := by
      have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) (deg4Basis_eval_root k l)
      rw [map_mul, Complex.ofReal_mul] at hc
      rw [show (fun j : Fin 6 ↦ (deg4OrbitRoots k j : ℂ)) =
          fun j ↦ (((deg4OrbitRoots k j : ℤ) : ℝ) : ℂ) by ext j; simp,
        heval_map, heval_map, hc]
      norm_cast
    simp_rw [hbasis] at hk
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
    simpa [mul_comm] using hk.symm
  have hd_zero : d = 0 := by
    have hm := congrArg (fun v ↦ (deg4InvCertZ.map (Int.cast : ℤ → ℂ)) *ᵥ v) hmat_zero
    have hcertC : (deg4InvCertZ.map (Int.cast : ℤ → ℂ)) *
        (deg4EvalMatZ.map (Int.cast : ℤ → ℂ)) = (96 : ℂ) • 1 := by
      have hz := deg4_cert_mul
      ext a b
      have hk := congrArg (fun r : ℤ ↦ (r : ℂ)) (congrFun (congrFun hz a) b)
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero] at hk ⊢
      push_cast at hk ⊢
      simpa [apply_ite (Int.cast : ℤ → ℂ)] using hk
    rw [Matrix.mulVec_mulVec, hcertC, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hm
    ext l
    have hl := congrFun hm l
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hl
    exact (mul_eq_zero.mp hl).resolve_left (by norm_num)
  rw [hd_zero] at hRC_eq
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hRC_eq
  have hR0 : R = 0 := by
    apply MvPolynomial.funext; intro x
    have hc := congrArg (fun Q : MvPolynomial (Fin 6) ℂ ↦ Q.eval (fun j ↦ (x j : ℂ))) hRC_eq
    rw [heval_map, map_zero] at hc
    exact_mod_cast hc
  exact sub_eq_zero.mp hR0

end Papers.arxiv_2307_02613
