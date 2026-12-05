/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaotian Dai, Zhenyun Qin, "Bell Polynomial
   Approach and Wronskian Technique to Good Boussinesq Equation", arXiv:2305.06853 (v1),
   https://arxiv.org/abs/2305.06853. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06853.BellFoundations
public import PaperLib.LinearAlgebra.Matrix.PluckerDeterminants

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# N-Order Wronskian Determinant Solutions of the Good Boussinesq Equation (`arXiv:2305.06853v1`)

Formalization of Section 4 of Xiaotian Dai and Zhenyun Qin, *"Bell Polynomial Approach and
Wronskian Technique to Good Boussinesq Equation"* (`arXiv:2305.06853v1`), proved under standard
Lean axioms:

1. **Wronskian Determinant Representation**:
   Equivalence `wronskian2D_eq_det_partialX` between `IntegrablePDE.wronskian2D` and the determinant
   of iterated spatial partial derivatives `(∂ₓ^[j] ψ_i)`.
2. **Plücker Four-Term Identity and Determinant Differentiation (`Lemma 4.1`–`Lemma 4.2`)**:
   Four-term Plücker quadratic identity `lemma401_plucker_four` for augmented `n × (n - 2)`
   matrices and row/column/cofactor determinant derivative identities
   `lemma402_sum_det_deriv_row_col_cofactor`.
3. **Differential Determinant Identities (`\label{eq404}`–`\label{eq405}`)**:
   Third-order (`wronskian_eq404`, `4 ≤ n`) and fourth-order (`wronskian_eq405`, `5 ≤ n`) linear
   relations for Wronskian column-shifted determinants under `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i`.
4. **Lax Pair Reduction (`\label{eq406}`–`\label{eq407}`)**:
   Predicate `IsWronskianBoussinesqCondition` (`∂ₜ ψ_i = -∂ₓ² ψ_i` and `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i`)
   and equivalence `laxPair_zero_reduction` with the spectral-parameter Lax pair at
   `u = 0, ∂ₓ⁻¹ u_t = 0, λ = 0`.
5. **N-Order Wronskian Solutions (`Theorem 4.3`, `\label{eq408}`–`\label{eq410}`)**:
   Proof `theorem403_wronskian_solves_bilinearBoussinesq` that `F = wronskian2D ψ` solves the
   bilinear Boussinesq equation `(D_t^2 - D_x^2 + (1 / 3) D_x^4) F · F = 0` for every order
   `n : ℕ` (via direct low-order determinant expansions for `n ≤ 4` and the Plücker four-term
   identity for `5 ≤ n`), yielding Good Boussinesq solutions `u = 2 (ln W(ψ₁, …, ψₙ))_{xx}`
   (`wronskian_isGoodBoussinesqSolution`) together with an explicit positive two-component
   exponential witness (`exists_nondegenerate_wronskian_goodBoussinesqSolution`).

## Main declarations

* `Papers.arxiv_2305_06853.wronskian2D_eq_det_partialX`.
* `Papers.arxiv_2305_06853.lemma401_plucker_four`,
  `Papers.arxiv_2305_06853.lemma402_sum_det_deriv_row_col_cofactor`.
* `Papers.arxiv_2305_06853.wronskian_eq404`,
  `Papers.arxiv_2305_06853.wronskian_eq405`.
* `Papers.arxiv_2305_06853.IsWronskianBoussinesqCondition`,
  `Papers.arxiv_2305_06853.laxPair_zero_reduction`.
* `Papers.arxiv_2305_06853.theorem403_wronskian_solves_bilinearBoussinesq`,
  `Papers.arxiv_2305_06853.wronskian_isGoodBoussinesqSolution`,
  `Papers.arxiv_2305_06853.exists_nondegenerate_wronskian_goodBoussinesqSolution`.

## Source correspondence

* `main.tex` (`arXiv:2305.06853v1`), Section 4
  (`\label{eq401}`–`\label{eq410}`, Lemma 4.1, Lemma 4.2, Theorem 4.3).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06853

open TauCeti IntegrablePDE
open scoped ContDiff

/-! ### 1. Wronskian Determinant Representation and Algebraic Preliminaries -/

section WronskianPrelims

private lemma iteratedDeriv_slice_fst_eq_partialX_iterate {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) (p : ℝ × ℝ) :
    iteratedDeriv k (fun x ↦ f (x, p.2)) p.1 = (∂ₓ^[k] f) p := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hdiff : DifferentiableAt ℝ (fun x ↦ (∂ₓ^[k] f) (x, p.2)) p.1 :=
      ((contDiff_partialX_iterate hf k).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) p.1
    have hfun : iteratedDeriv k (fun x ↦ f (x, p.2)) = fun x ↦ (∂ₓ^[k] f) (x, p.2) :=
      funext fun x ↦ ih (x, p.2)
    calc deriv (iteratedDeriv k (fun x ↦ f (x, p.2))) p.1
        = deriv (fun x ↦ (∂ₓ^[k] f) (x, p.2)) p.1 := by rw [hfun]
      _ = (∂ₓ^[k + 1] f) p := by
          rw [Function.iterate_succ_apply', partialX_def, hdiff.hasDerivAt.deriv]

/-- Representation of the two-variable Wronskian determinant in terms of iterated spatial
partial derivatives `(∂ₓ^[j] ψ_i) p`. -/
theorem wronskian2D_eq_det_partialX {n : ℕ} {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i)) (p : ℝ × ℝ) :
    wronskian2D ψ p = (Matrix.of fun i j : Fin n ↦ (∂ₓ^[j.1] (ψ i)) p).det := by
  rw [wronskian2D_def, colDet2D_def, colDet_def]
  congr 1; ext i j
  exact iteratedDeriv_slice_fst_eq_partialX_iterate (hψ i) j.1 p

/-- Plücker four-term quadratic determinant identity for an `n × (n - 2)` matrix `M` augmented
by four column vectors `a, b, c, d`. -/
theorem lemma401_plucker_four {R : Type*} [CommRing R] {n : ℕ} (hn : 2 ≤ n)
    (M : Matrix (Fin n) (Fin (n - 2)) R) (a b c d : Fin n → R) :
    (Matrix.pluckerAugment n M a b).det * (Matrix.pluckerAugment n M c d).det -
      (Matrix.pluckerAugment n M a c).det * (Matrix.pluckerAugment n M b d).det +
      (Matrix.pluckerAugment n M a d).det * (Matrix.pluckerAugment n M b c).det = 0 :=
  Matrix.det_plucker_four hn M a b c d

/-- Differentiation of a matrix determinant via row-wise, column-wise, and cofactor-weighted
iterated derivative sums. -/
theorem lemma402_sum_det_deriv_row_col_cofactor {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℝ → Matrix n n ℝ) (l : ℕ) (x : ℝ) :
    (∑ k, ((A x).updateRow k fun j ↦ iteratedDeriv l (fun y ↦ A y k j) x).det =
      ∑ k, ((A x).updateCol k fun i ↦ iteratedDeriv l (fun y ↦ A y i k) x).det) ∧
    (∑ k, ((A x).updateRow k fun j ↦ iteratedDeriv l (fun y ↦ A y k j) x).det =
      ∑ i, ∑ j, Matrix.cofactorEntry (A x) i j * iteratedDeriv l (fun y ↦ A y i j) x) :=
  ⟨Matrix.sum_det_updateRow_iteratedDeriv_eq_updateCol A l x,
    Matrix.sum_det_updateRow_iteratedDeriv A l x⟩

/-- Third-order linear differential relation among shifted Wronskian determinants for `4 ≤ n`
when each component satisfies `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i`. -/
theorem wronskian_eq404 {n : ℕ} (hn : 4 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hode : ∀ i q, ∂ₓ^[3] (ψ i) q = (3 / 4 : ℝ) * ∂ₓ (ψ i) q) (p : ℝ × ℝ) :
    colDet2D (hatCols ![n - 2, n - 1, n]) ψ p -
      colDet2D (hatCols ![n - 1, n + 1]) ψ p +
      colDet2D (hatCols ![n + 2]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n]) ψ p = 0 :=
  wronskian2D_third_order_rel hn hψ hode p

/-- Fourth-order linear differential relation among shifted Wronskian determinants for `5 ≤ n`
when each component satisfies `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i`. -/
theorem wronskian_eq405 {n : ℕ} (hn : 5 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hode : ∀ i q, ∂ₓ^[3] (ψ i) q = (3 / 4 : ℝ) * ∂ₓ (ψ i) q) (p : ℝ × ℝ) :
    colDet2D (hatCols ![n - 3, n - 2, n - 1, n]) ψ p -
      colDet2D (hatCols ![n, n + 1]) ψ p +
      colDet2D (hatCols ![n + 3]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n - 1, n]) ψ p -
      (3 / 4 : ℝ) * colDet2D (hatCols ![n + 1]) ψ p = 0 :=
  wronskian2D_fourth_order_rel hn hψ hode p

end WronskianPrelims

/-! ### 2. Lax Pair Reduction and Wronskian Linear System -/

section LaxReduction

/-- Linear system satisfied by Wronskian generating functions `ψ_i : ℝ × ℝ → ℝ` of the Good
Boussinesq equation: smoothness, `∂ₜ ψ_i = -∂ₓ² ψ_i`, and `∂ₓ³ ψ_i = (3 / 4) ∂ₓ ψ_i`. -/
def IsWronskianBoussinesqCondition {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) : Prop :=
  (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
    (∀ i p, ∂ₜ (ψ i) p = -(∂ₓ^[2] (ψ i) p)) ∧
    (∀ i p, ∂ₓ^[3] (ψ i) p = (3 / 4 : ℝ) * ∂ₓ (ψ i) p)

/-- Definitional formula for `IsWronskianBoussinesqCondition`. -/
theorem isWronskianBoussinesqCondition_def {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) :
    IsWronskianBoussinesqCondition ψ ↔
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
        (∀ i p, ∂ₜ (ψ i) p = -(∂ₓ^[2] (ψ i) p)) ∧
        (∀ i p, ∂ₓ^[3] (ψ i) p = (3 / 4 : ℝ) * ∂ₓ (ψ i) p) :=
  Iff.rfl

/-- Unfolding lemma for `IsWronskianBoussinesqCondition`. -/
@[simp]
theorem isWronskianBoussinesqCondition_iff {n : ℕ} (ψ : Fin n → ℝ × ℝ → ℝ) :
    IsWronskianBoussinesqCondition ψ ↔
      (∀ i, ContDiff ℝ ∞ (ψ i)) ∧
        (∀ i p, ∂ₜ (ψ i) p = -(∂ₓ^[2] (ψ i) p)) ∧
        (∀ i p, ∂ₓ^[3] (ψ i) p = (3 / 4 : ℝ) * ∂ₓ (ψ i) p) :=
  Iff.rfl

/-- Setting the potential `u = 0`, antiderivative `uInt = 0`, and spectral parameter `λ = 0` in
the Lax pair of the Good Boussinesq equation reduces it equivalently to `∂ₜ ψ = -∂ₓ² ψ` and
`∂ₓ³ ψ = (3 / 4) ∂ₓ ψ`. -/
theorem laxPair_zero_reduction {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    ((∀ p, ∂ₓ^[2] ψ p + ∂ₜ ψ p + ((0 : ℝ × ℝ → ℝ) p - (0 : ℝ)) * ψ p = 0) ∧
      (∀ p, ∂ₓ^[3] ψ p + (3 * (0 : ℝ × ℝ → ℝ) p + 3 * (0 : ℝ) - 3) * ∂ₓ ψ p -
        3 * (0 : ℝ × ℝ → ℝ) p * ψ p - 3 * ∂ₓ (∂ₜ ψ) p = 0)) ↔
    ((∀ p, ∂ₜ ψ p = -(∂ₓ^[2] ψ p)) ∧ (∀ p, ∂ₓ^[3] ψ p = (3 / 4 : ℝ) * ∂ₓ ψ p)) := by
  have hcomm (ht : ∀ q, ∂ₜ ψ q = -(∂ₓ^[2] ψ q)) (p : ℝ × ℝ) :
      ∂ₓ (∂ₜ ψ) p = -(∂ₓ^[3] ψ p) := by
    have hfun : ∂ₜ ψ = fun q ↦ -(∂ₓ^[2] ψ q) := funext ht
    have hdiff : DifferentiableAt ℝ (fun x ↦ ∂ₓ^[2] ψ (x, p.2)) p.1 :=
      ((contDiff_partialX_iterate hψ 2).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp) p.1
    rw [hfun, partialX_def]
    have hd : deriv (fun x ↦ -(∂ₓ^[2] ψ (x, p.2))) p.1 =
        -deriv (fun x ↦ ∂ₓ^[2] ψ (x, p.2)) p.1 := hdiff.hasDerivAt.neg.deriv
    rw [hd]
    rfl
  constructor
  · rintro ⟨h1, h2⟩
    have ht : ∀ p, ∂ₜ ψ p = -(∂ₓ^[2] ψ p) := fun p ↦ by
      have hp := h1 p
      simp only [Pi.zero_apply, sub_self, zero_mul, add_zero] at hp
      exact eq_neg_of_add_eq_zero_right hp
    refine ⟨ht, fun p ↦ ?_⟩
    have hp := h2 p
    simp only [Pi.zero_apply, mul_zero, add_zero, zero_sub] at hp
    rw [hcomm ht p] at hp
    linarith
  · rintro ⟨ht, hx⟩
    refine ⟨fun p ↦ ?_, fun p ↦ ?_⟩
    · simp only [Pi.zero_apply, sub_self, zero_mul, add_zero]
      linarith [ht p]
    · simp only [Pi.zero_apply, mul_zero, add_zero, zero_sub]
      rw [hcomm ht p]
      linarith [hx p]

end LaxReduction

/-! ### 3. N-Order Wronskian Determinant Solutions -/

section WronskianSolutions

private lemma partialX_iterate_zero (k : ℕ) : ∂ₓ^[k] (0 : ℝ × ℝ → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext q; exact partialX_zero q

private lemma partialT_iterate_zero (k : ℕ) : ∂ₜ^[k] (0 : ℝ × ℝ → ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext q; exact partialT_zero q

private lemma partialX_iterate_add_three_eq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hode : ∀ q, ∂ₓ^[3] f q = (3 / 4 : ℝ) * ∂ₓ f q) (c : ℕ) (p : ℝ × ℝ) :
    ∂ₓ^[c + 3] f p = (3 / 4 : ℝ) * ∂ₓ^[c + 1] f p := by
  have h1 : ∂ₓ^[c + 3] f = ∂ₓ^[c] (∂ₓ^[3] f) := Function.iterate_add_apply ∂ₓ c 3 f
  have h2 : ∂ₓ^[3] f = fun q ↦ (3 / 4 : ℝ) * ∂ₓ f q := funext hode
  rw [h1, h2, partialX_iterate_const_mul c (3 / 4 : ℝ) hf.partialX]
  simp [Function.iterate_add_apply]

private lemma colDet2D_reduce_three {n : ℕ} (cols : Fin n → ℕ) (m : Fin n) (c : ℕ)
    (hcol : cols m = c + 3) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hode : ∀ i q, ∂ₓ^[3] (ψ i) q = (3 / 4 : ℝ) * ∂ₓ (ψ i) q) (p : ℝ × ℝ) :
    colDet2D cols ψ p =
      (3 / 4 : ℝ) * colDet2D (Function.update cols m (c + 1)) ψ p := by
  rw [colDet2D_def, colDet_def, colDet2D_def, colDet_def]
  have hmat : (Matrix.of fun i j ↦ iteratedDeriv (cols j) (fun x ↦ ψ i (x, p.2)) p.1) =
      ((Matrix.of fun i j ↦ iteratedDeriv (Function.update cols m (c + 1) j)
        (fun x ↦ ψ i (x, p.2)) p.1).updateCol m
        ((3 / 4 : ℝ) • fun i ↦ iteratedDeriv (c + 1) (fun x ↦ ψ i (x, p.2)) p.1)) := by
    ext i j
    by_cases hjm : j = m
    · subst hjm
      simp only [Matrix.of_apply, hcol, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul]
      rw [iteratedDeriv_slice_fst_eq_partialX_iterate (hψ i) (c + 3) p,
        iteratedDeriv_slice_fst_eq_partialX_iterate (hψ i) (c + 1) p]
      exact partialX_iterate_add_three_eq (hψ i) (hode i) c p
    · simp [Matrix.updateCol_ne hjm, Function.update_of_ne hjm]
  rw [hmat, Matrix.det_updateCol_smul]
  have hcol_m : ((Matrix.of fun i j ↦ iteratedDeriv (Function.update cols m (c + 1) j)
      (fun x ↦ ψ i (x, p.2)) p.1).updateCol m
      (fun i ↦ iteratedDeriv (c + 1) (fun x ↦ ψ i (x, p.2)) p.1)) =
      (Matrix.of fun i j ↦ iteratedDeriv (Function.update cols m (c + 1) j)
        (fun x ↦ ψ i (x, p.2)) p.1) := by
    ext i j
    by_cases hjm : j = m
    · subst hjm; simp
    · simp [Matrix.updateCol_ne hjm]
  rw [hcol_m]

private lemma wronskian2D_solves_n0 {ψ : Fin 0 → ℝ × ℝ → ℝ} (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF : wronskian2D ψ = fun _ ↦ (1 : ℝ) := funext fun q ↦ wronskian2D_zero_dim ψ q
  rw [hF, bilinearBoussinesqOp_self_eq contDiff_const p]
  have hx1 : ∂ₓ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 := funext fun q ↦ partialX_const 1 q
  have ht1 : ∂ₜ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = 0 := funext fun q ↦ partialT_const 1 q
  have hx2 : ∂ₓ^[2] (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hx1, partialX_zero]
  have hx3 : ∂ₓ^[3] (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, hx1]
    change ∂ₓ^[2] (0 : ℝ × ℝ → ℝ) p = 0
    rw [partialX_iterate_zero]; rfl
  have hx4 : ∂ₓ^[4] (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, hx1]
    change ∂ₓ^[3] (0 : ℝ × ℝ → ℝ) p = 0
    rw [partialX_iterate_zero]; rfl
  have ht2 : ∂ₜ^[2] (fun _ : ℝ × ℝ ↦ (1 : ℝ)) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, ht1, partialT_zero]
  rw [hx1, ht1, hx2, hx3, hx4, ht2]
  simp

private lemma wronskian2D_solves_n1 {ψ : Fin 1 → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF : wronskian2D ψ = ψ 0 := by
    ext q
    rw [wronskian2D_def, colDet2D_def, colDet_def, Matrix.det_fin_one]
    simp
  rw [hF, bilinearBoussinesqOp_self_eq (hψ.1 0) p]
  have hx3 : ∂ₓ^[3] (ψ 0) p = (3 / 4 : ℝ) * ∂ₓ (ψ 0) p := hψ.2.2 0 p
  have hx4 : ∂ₓ^[4] (ψ 0) p = (3 / 4 : ℝ) * ∂ₓ^[2] (ψ 0) p :=
    partialX_iterate_add_three_eq (hψ.1 0) (hψ.2.2 0) 1 p
  have ht1 : ∂ₜ (ψ 0) p = -(∂ₓ^[2] (ψ 0) p) := hψ.2.1 0 p
  have ht2 : ∂ₜ^[2] (ψ 0) p = (3 / 4 : ℝ) * ∂ₓ^[2] (ψ 0) p := by
    have hfun : ∂ₜ (ψ 0) = fun q ↦ -(∂ₓ^[2] (ψ 0) q) := funext (hψ.2.1 0)
    rw [Function.iterate_succ_apply', Function.iterate_one, hfun, partialT_def]
    have hd : deriv (fun t ↦ -(∂ₓ^[2] (ψ 0) (p.1, t))) p.2 =
        -deriv (fun t ↦ ∂ₓ^[2] (ψ 0) (p.1, t)) p.2 := deriv.neg
    rw [hd]
    have hcomm : deriv (fun t ↦ ∂ₓ^[2] (ψ 0) (p.1, t)) p.2 = ∂ₓ^[2] (∂ₜ (ψ 0)) p :=
      partialT_partialX_iterate_comm (hψ.1 0) 2 p
    have hneg : ∂ₓ^[2] (fun q ↦ -(∂ₓ^[2] (ψ 0) q)) p = -(∂ₓ^[4] (ψ 0) p) := by
      have hm := congrFun
        (partialX_iterate_const_mul 2 (-1 : ℝ) (contDiff_partialX_iterate (hψ.1 0) 2)) p
      simpa using hm
    rw [hcomm, hfun, hneg, neg_neg, hx4]
  rw [hx3, hx4, ht1, ht2]
  ring

private lemma wronskian2D_solves_n2 {ψ : Fin 2 → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF_smooth : ContDiff ℝ ∞ (wronskian2D ψ) := contDiff_wronskian2D hψ.1
  rw [bilinearBoussinesqOp_self_eq hF_smooth p]
  have hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q) := hψ.2.1
  let w01 := colDet2D ![0, 1] ψ p
  let w02 := colDet2D ![0, 2] ψ p
  let w12 := colDet2D ![1, 2] ψ p
  have hF0 : wronskian2D ψ p = w01 := by
    rw [wronskian2D_def]; congr 1; ext j; fin_cases j <;> rfl
  have hred03 (q : ℝ × ℝ) : colDet2D ![0, 3] ψ q = (3 / 4 : ℝ) * colDet2D ![0, 1] ψ q := by
    have h := colDet2D_reduce_three ![0, 3] 1 0 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![0, 3] : Fin 2 → ℕ) 1 1 = ![0, 1] := by
      ext j; fin_cases j <;> rfl
    rwa [hu] at h
  have hred13 (q : ℝ × ℝ) : colDet2D ![1, 3] ψ q = 0 := by
    have h := colDet2D_reduce_three ![1, 3] 1 0 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![1, 3] : Fin 2 → ℕ) 1 1 = ![1, 1] := by
      ext j; fin_cases j <;> rfl
    have h0 : colDet2D (![1, 1] : Fin 2 → ℕ) ψ q = 0 :=
      colDet2D_eq_zero_of_eq (by decide : (0 : Fin 2) ≠ 1) rfl ψ q
    rw [hu, h0] at h
    simpa using h
  have hred32 (q : ℝ × ℝ) : colDet2D ![3, 2] ψ q = (3 / 4 : ℝ) * colDet2D ![1, 2] ψ q := by
    have h := colDet2D_reduce_three ![3, 2] 0 0 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![3, 2] : Fin 2 → ℕ) 0 1 = ![1, 2] := by
      ext j; fin_cases j <;> rfl
    rwa [hu] at h
  have hred14 (q : ℝ × ℝ) : colDet2D ![1, 4] ψ q = (3 / 4 : ℝ) * colDet2D ![1, 2] ψ q := by
    have h := colDet2D_reduce_three ![1, 4] 1 1 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![1, 4] : Fin 2 → ℕ) 1 2 = ![1, 2] := by
      ext j; fin_cases j <;> rfl
    rwa [hu] at h
  have hFx_fn : ∂ₓ (wronskian2D ψ) = colDet2D ![0, 2] ψ := by
    ext q
    rw [partialX_wronskian2D (by decide) hψ.1 q]
    congr 1; ext j; fin_cases j <;> rfl
  have hFxx_fn : ∂ₓ^[2] (wronskian2D ψ) =
      fun q ↦ colDet2D ![1, 2] ψ q + (3 / 4 : ℝ) * colDet2D ![0, 1] ψ q := by
    ext q
    rw [partialX_two_wronskian2D (by decide) hψ.1 q]
    have h1 : hatCols (![1, 2] : Fin 2 → ℕ) = ![1, 2] := by ext j; fin_cases j <;> rfl
    have h2 : hatCols (![3] : Fin 1 → ℕ) = ![0, 3] := by ext j; fin_cases j <;> rfl
    rw [h1, h2, hred03 q]
  have hFxxx_fn : ∂ₓ^[3] (wronskian2D ψ) = fun q ↦ (3 / 4 : ℝ) * colDet2D ![0, 2] ψ q := by
    ext q
    rw [Function.iterate_succ_apply', hFxx_fn,
      partialX_add (contDiff_colDet2D ![1, 2] hψ.1)
        (contDiff_const.mul (contDiff_colDet2D ![0, 1] hψ.1)) q,
      partialX_const_mul (3 / 4 : ℝ) (contDiff_colDet2D ![0, 1] hψ.1) q,
      partialX_colDet2D ![1, 2] hψ.1 q, Fin.sum_univ_two]
    have hu0 : Function.update (![1, 2] : Fin 2 → ℕ) 0 (![1, 2] 0 + 1) = ![2, 2] := by
      ext j; fin_cases j <;> rfl
    have hu1 : Function.update (![1, 2] : Fin 2 → ℕ) 1 (![1, 2] 1 + 1) = ![1, 3] := by
      ext j; fin_cases j <;> rfl
    have h0 : colDet2D (![2, 2] : Fin 2 → ℕ) ψ q = 0 :=
      colDet2D_eq_zero_of_eq (by decide : (0 : Fin 2) ≠ 1) rfl ψ q
    have hw01_eq : colDet2D ![0, 1] ψ = wronskian2D ψ := by
      ext r; rw [wronskian2D_def]; congr 1; ext j; fin_cases j <;> rfl
    rw [hu0, hu1, h0, hred13 q, hw01_eq, hFx_fn]
    ring
  have hFxxxx : ∂ₓ^[4] (wronskian2D ψ) p = (3 / 4 : ℝ) * w12 + (9 / 16 : ℝ) * w01 := by
    rw [Function.iterate_succ_apply', hFxxx_fn,
      partialX_const_mul (3 / 4 : ℝ) (contDiff_colDet2D ![0, 2] hψ.1) p, ← hFx_fn]
    change (3 / 4 : ℝ) * ∂ₓ^[2] (wronskian2D ψ) p = _
    rw [hFxx_fn]; dsimp [w12, w01]; ring
  have hFt_fn : ∂ₜ (wronskian2D ψ) =
      fun q ↦ colDet2D ![1, 2] ψ q - (3 / 4 : ℝ) * colDet2D ![0, 1] ψ q := by
    ext q
    rw [partialT_wronskian2D (by decide) hψ.1 hpde q]
    have h1 : hatCols (![1, 2] : Fin 2 → ℕ) = ![1, 2] := by ext j; fin_cases j <;> rfl
    have h2 : hatCols (![3] : Fin 1 → ℕ) = ![0, 3] := by ext j; fin_cases j <;> rfl
    rw [h1, h2, hred03 q]
  have hdt12 : ∂ₜ (colDet2D ![1, 2] ψ) p = -(3 / 2 : ℝ) * w12 := by
    rw [partialT_colDet2D_of_neg_xx ![1, 2] hψ.1 hpde p, Fin.sum_univ_two]
    have hu0 : Function.update (![1, 2] : Fin 2 → ℕ) 0 (![1, 2] 0 + 2) = ![3, 2] := by
      ext j; fin_cases j <;> rfl
    have hu1 : Function.update (![1, 2] : Fin 2 → ℕ) 1 (![1, 2] 1 + 2) = ![1, 4] := by
      ext j; fin_cases j <;> rfl
    rw [hu0, hu1, hred32 p, hred14 p]
    dsimp [w12]; ring
  have hFtt : ∂ₜ^[2] (wronskian2D ψ) p = -(9 / 4 : ℝ) * w12 + (9 / 16 : ℝ) * w01 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hFt_fn,
      partialT_sub (contDiff_colDet2D ![1, 2] hψ.1)
        (contDiff_const.mul (contDiff_colDet2D ![0, 1] hψ.1)) p,
      partialT_const_mul (3 / 4 : ℝ) (contDiff_colDet2D ![0, 1] hψ.1) p, hdt12]
    have hw01_eq : colDet2D ![0, 1] ψ = wronskian2D ψ := by
      ext q; rw [wronskian2D_def]; congr 1; ext j; fin_cases j <;> rfl
    rw [hw01_eq, hFt_fn]
    dsimp [w12, w01]; ring
  have hFx : ∂ₓ (wronskian2D ψ) p = w02 := by rw [hFx_fn]
  have hFxx : ∂ₓ^[2] (wronskian2D ψ) p = w12 + (3 / 4 : ℝ) * w01 := by rw [hFxx_fn]
  have hFxxx : ∂ₓ^[3] (wronskian2D ψ) p = (3 / 4 : ℝ) * w02 := by rw [hFxxx_fn]
  have hFt : ∂ₜ (wronskian2D ψ) p = w12 - (3 / 4 : ℝ) * w01 := by rw [hFt_fn]
  rw [hF0, hFx, hFxx, hFxxx, hFxxxx, hFt, hFtt]
  ring

private lemma wronskian2D_solves_n3 {ψ : Fin 3 → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF_smooth : ContDiff ℝ ∞ (wronskian2D ψ) := contDiff_wronskian2D hψ.1
  rw [bilinearBoussinesqOp_self_eq hF_smooth p]
  have hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q) := hψ.2.1
  have hFx_fn : ∂ₓ (wronskian2D ψ) = 0 := by
    ext q
    rw [partialX_wronskian2D (by decide) hψ.1 q]
    have hcols : hatCols (![3] : Fin 1 → ℕ) = ![0, 1, 3] := by ext j; fin_cases j <;> rfl
    rw [hcols]
    have h := colDet2D_reduce_three ![0, 1, 3] 2 0 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![0, 1, 3] : Fin 3 → ℕ) 2 1 = ![0, 1, 1] := by
      ext j; fin_cases j <;> rfl
    have h0 : colDet2D (![0, 1, 1] : Fin 3 → ℕ) ψ q = 0 :=
      colDet2D_eq_zero_of_eq (by decide : (1 : Fin 3) ≠ 2) rfl ψ q
    rw [hu, h0] at h
    simpa using h
  have hFxx : ∂ₓ^[2] (wronskian2D ψ) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hFx_fn, partialX_zero]
  have hFxxx : ∂ₓ^[3] (wronskian2D ψ) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_one, hFx_fn]
    change ∂ₓ^[2] (0 : ℝ × ℝ → ℝ) p = 0
    rw [partialX_iterate_zero]; rfl
  have hFxxxx : ∂ₓ^[4] (wronskian2D ψ) p = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', Function.iterate_one, hFx_fn]
    change ∂ₓ^[3] (0 : ℝ × ℝ → ℝ) p = 0
    rw [partialX_iterate_zero]; rfl
  have hFt_fn : ∂ₜ (wronskian2D ψ) = fun q ↦ -(3 / 2 : ℝ) * wronskian2D ψ q := by
    ext q
    rw [partialT_wronskian2D (by decide) hψ.1 hpde q]
    have h1 : hatCols (![2, 3] : Fin 2 → ℕ) = ![0, 2, 3] := by ext j; fin_cases j <;> rfl
    have h2 : hatCols (![4] : Fin 1 → ℕ) = ![0, 1, 4] := by ext j; fin_cases j <;> rfl
    have hd1 : colDet2D ![0, 2, 3] ψ q = -(3 / 4 : ℝ) * wronskian2D ψ q := by
      have h := colDet2D_reduce_three ![0, 2, 3] 2 0 (by decide) hψ.1 hψ.2.2 q
      have hu : Function.update (![0, 2, 3] : Fin 3 → ℕ) 2 1 = ![0, 2, 1] := by
        ext j; fin_cases j <;> rfl
      have hswap := colDet2D_swap ![0, 2, 1] (by decide : (1 : Fin 3) ≠ 2) ψ q
      have hsw : (![0, 2, 1] : Fin 3 → ℕ) ∘ Equiv.swap 1 2 = ![0, 1, 2] := by
        ext j; fin_cases j <;> rfl
      have hw : colDet2D ![0, 1, 2] ψ q = wronskian2D ψ q := by
        rw [wronskian2D_def]; congr 1; ext j; fin_cases j <;> rfl
      rw [hsw, hw] at hswap
      rw [hu] at h
      linarith
    have hd2 : colDet2D ![0, 1, 4] ψ q = (3 / 4 : ℝ) * wronskian2D ψ q := by
      have h := colDet2D_reduce_three ![0, 1, 4] 2 1 (by decide) hψ.1 hψ.2.2 q
      have hu : Function.update (![0, 1, 4] : Fin 3 → ℕ) 2 2 = ![0, 1, 2] := by
        ext j; fin_cases j <;> rfl
      have hw : colDet2D ![0, 1, 2] ψ q = wronskian2D ψ q := by
        rw [wronskian2D_def]; congr 1; ext j; fin_cases j <;> rfl
      rw [hu, hw] at h
      exact h
    rw [h1, h2, hd1, hd2]
    ring
  have hFtt : ∂ₜ^[2] (wronskian2D ψ) p = (9 / 4 : ℝ) * wronskian2D ψ p := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hFt_fn,
      partialT_const_mul (-(3 / 2 : ℝ)) hF_smooth p, hFt_fn]
    ring
  rw [hFx_fn, hFxx, hFxxx, hFxxxx, hFt_fn, hFtt]
  simp; ring

private lemma wronskian2D_solves_n4 {ψ : Fin 4 → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF : wronskian2D ψ = 0 := by
    ext q
    rw [wronskian2D_def]
    have hcols : (Fin.val : Fin 4 → ℕ) = ![0, 1, 2, 3] := by ext j; fin_cases j <;> rfl
    rw [hcols]
    have h := colDet2D_reduce_three ![0, 1, 2, 3] 3 0 (by decide) hψ.1 hψ.2.2 q
    have hu : Function.update (![0, 1, 2, 3] : Fin 4 → ℕ) 3 1 = ![0, 1, 2, 1] := by
      ext j; fin_cases j <;> rfl
    have h0 : colDet2D (![0, 1, 2, 1] : Fin 4 → ℕ) ψ q = 0 :=
      colDet2D_eq_zero_of_eq (by decide : (1 : Fin 4) ≠ 3) rfl ψ q
    rw [hu, h0] at h
    simpa using h
  rw [hF]
  change bilinearBoussinesqOp (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) p = 0
  rw [bilinearBoussinesqOp_self_eq contDiff_const p]
  have hx0 : (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = 0 := rfl
  rw [hx0, partialX_zero, partialT_zero, partialX_iterate_zero, partialX_iterate_zero,
    partialX_iterate_zero, partialT_iterate_zero]
  simp

private lemma colDet2D_hatCols2_eq_det_pluckerAugment {n : ℕ} (hn : 2 ≤ n)
    (ψ : Fin n → ℝ × ℝ → ℝ) (p : ℝ × ℝ) (u v : ℕ) :
    colDet2D (hatCols ![u, v] hn) ψ p =
      (Matrix.pluckerAugment n
        (Matrix.of fun i (j : Fin (n - 2)) ↦ iteratedDeriv j.1 (fun x ↦ ψ i (x, p.2)) p.1)
        (fun i ↦ iteratedDeriv u (fun x ↦ ψ i (x, p.2)) p.1)
        (fun i ↦ iteratedDeriv v (fun x ↦ ψ i (x, p.2)) p.1) hn).det := by
  rw [colDet2D_def, colDet_def]
  congr 1; ext i j
  rw [Matrix.of_apply, Matrix.pluckerAugment_apply (hn := hn), hatCols_apply]
  by_cases hj : j.val < n - 2
  · rw [dite_eq_left hj]
    have hidx : (finCongr (by omega : n - 2 + 2 = n)).symm j =
        Fin.castAdd 2 ⟨j.val, hj⟩ := Fin.ext (by simp)
    rw [hidx, Fin.append_left]; rfl
  · rw [dite_eq_right hj]
    have hidx : (finCongr (by omega : n - 2 + 2 = n)).symm j =
        Fin.natAdd (n - 2) ⟨j.val - (n - 2), by omega⟩ := Fin.ext (by simp; omega)
    rw [hidx, Fin.append_right]
    have hsub : j.val - (n - 2) = 0 ∨ j.val - (n - 2) = 1 := by omega
    rcases hsub with h0 | h1
    · have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext h0
      simp only [hk, Matrix.cons_val_zero]
    · have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext h1
      simp only [hk, Matrix.cons_val_one]; rfl

private lemma wronskian2D_solves_ge5 {n : ℕ} (hn : 5 ≤ n) {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  have hF_smooth : ContDiff ℝ ∞ (wronskian2D ψ) := contDiff_wronskian2D hψ.1
  have hpde : ∀ i q, ∂ₜ (ψ i) q = -(∂ₓ (∂ₓ (ψ i)) q) := hψ.2.1
  have hn2 : 2 ≤ n := by omega
  rw [bilinearBoussinesqOp_self_eq hF_smooth p,
    partialX_wronskian2D (by omega) hψ.1 p,
    partialX_two_wronskian2D (by omega) hψ.1 p,
    partialX_three_wronskian2D (by omega) hψ.1 p,
    partialX_four_wronskian2D hn hψ.1 p,
    partialT_wronskian2D (by omega) hψ.1 hpde p,
    partialT_two_wronskian2D (by omega) hψ.1 hpde p]
  have h404 := wronskian2D_third_order_rel (by omega : 4 ≤ n) hψ.1 hψ.2.2 p
  have h405 := wronskian2D_fourth_order_rel hn hψ.1 hψ.2.2 p
  let M : Matrix (Fin n) (Fin (n - 2)) ℝ :=
    Matrix.of fun i (j : Fin (n - 2)) ↦ iteratedDeriv j.1 (fun x ↦ ψ i (x, p.2)) p.1
  let c (k : ℕ) : Fin n → ℝ := fun i ↦ iteratedDeriv k (fun x ↦ ψ i (x, p.2)) p.1
  have hpl := Matrix.det_plucker_four hn2 M (c (n - 2)) (c (n - 1)) (c n) (c (n + 1))
  have hw0 : wronskian2D ψ p =
      (Matrix.pluckerAugment n M (c (n - 2)) (c (n - 1)) hn2).det := by
    rw [← colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p (n - 2) (n - 1),
      wronskian2D_def]
    congr 1; ext j
    rw [hatCols_apply]
    split_ifs with hj
    · rfl
    · have hsub : j.val - (n - 2) = 0 ∨ j.val - (n - 2) = 1 := by omega
      rcases hsub with h0 | h1
      · have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext h0
        simp [hk]; omega
      · have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext h1
        simp [hk]; omega
  have hwn : colDet2D (hatCols ![n] (by omega)) ψ p =
      (Matrix.pluckerAugment n M (c (n - 2)) (c n) hn2).det := by
    rw [← colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p (n - 2) n]
    congr 1; ext j
    rw [hatCols_apply, hatCols_apply]
    by_cases hj1 : j.val < n - 2
    · rw [dite_eq_left (by omega : j.val < n - 1), dite_eq_left hj1]
    · by_cases hj2 : j.val < n - 1
      · rw [dite_eq_left hj2, dite_eq_right hj1]
        have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        simp [hk]; omega
      · rw [dite_eq_right hj2, dite_eq_right hj1]
        have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        simp [hk]
  have hwn1 : colDet2D (hatCols ![n + 1] (by omega)) ψ p =
      (Matrix.pluckerAugment n M (c (n - 2)) (c (n + 1)) hn2).det := by
    rw [← colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p (n - 2) (n + 1)]
    congr 1; ext j
    rw [hatCols_apply, hatCols_apply]
    by_cases hj1 : j.val < n - 2
    · rw [dite_eq_left (by omega : j.val < n - 1), dite_eq_left hj1]
    · by_cases hj2 : j.val < n - 1
      · rw [dite_eq_left hj2, dite_eq_right hj1]
        have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
        simp [hk]; omega
      · rw [dite_eq_right hj2, dite_eq_right hj1]
        have hk : (⟨j.val - (n - 2), by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
        simp [hk]
  have hwm1n : colDet2D (hatCols ![n - 1, n] (by omega)) ψ p =
      (Matrix.pluckerAugment n M (c (n - 1)) (c n) hn2).det :=
    colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p (n - 1) n
  have hwm1n1 : colDet2D (hatCols ![n - 1, n + 1] (by omega)) ψ p =
      (Matrix.pluckerAugment n M (c (n - 1)) (c (n + 1)) hn2).det :=
    colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p (n - 1) (n + 1)
  have hwnn1 : colDet2D (hatCols ![n, n + 1] (by omega)) ψ p =
      (Matrix.pluckerAugment n M (c n) (c (n + 1)) hn2).det :=
    colDet2D_hatCols2_eq_det_pluckerAugment hn2 ψ p n (n + 1)
  simp only [hw0, hwn, hwn1, hwm1n, hwm1n1, hwnn1] at h404 h405 ⊢
  linear_combination
    (8 / 3 : ℝ) * (Matrix.pluckerAugment n M (c (n - 2)) (c (n - 1)) hn2).det * h405 -
      (8 / 3 : ℝ) * (Matrix.pluckerAugment n M (c (n - 2)) (c n) hn2).det * h404 +
      8 * hpl

/-- Every Wronskian determinant `F = wronskian2D ψ` constructed from functions satisfying the
reduced Lax linear system solves the bilinear Boussinesq equation across all orders `n : ℕ`. -/
theorem theorem403_wronskian_solves_bilinearBoussinesq {n : ℕ} {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (p : ℝ × ℝ) :
    bilinearBoussinesqOp (wronskian2D ψ) (wronskian2D ψ) p = 0 := by
  match n with
  | 0 => exact wronskian2D_solves_n0 p
  | 1 => exact wronskian2D_solves_n1 hψ p
  | 2 => exact wronskian2D_solves_n2 hψ p
  | 3 => exact wronskian2D_solves_n3 hψ p
  | 4 => exact wronskian2D_solves_n4 hψ p
  | n + 5 => exact wronskian2D_solves_ge5 (by omega) hψ p

/-- If `ψ` satisfies the Wronskian linear system and `W(ψ₁, …, ψₙ) > 0` everywhere, then
`u = 2 (ln W(ψ₁, …, ψₙ))_{xx}` is a smooth solution of the Good Boussinesq equation. -/
theorem wronskian_isGoodBoussinesqSolution {n : ℕ} {ψ : Fin n → ℝ × ℝ → ℝ}
    (hψ : IsWronskianBoussinesqCondition ψ) (hpos : ∀ p, 0 < wronskian2D ψ p) :
    IsGoodBoussinesqSolution (fun p ↦ 2 * ∂ₓ^[2] (fun q ↦ Real.log (wronskian2D ψ q)) p) :=
  isGoodBoussinesqSolution_of_bilinear (contDiff_wronskian2D hψ.1) hpos
    (theorem403_wronskian_solves_bilinearBoussinesq hψ)

/-- Non-vacuity witness: there exists a two-component family `ψ : Fin 2 → ℝ × ℝ → ℝ` of
exponential wave functions satisfying `IsWronskianBoussinesqCondition ψ` with strictly positive
Wronskian `wronskian2D ψ > 0`, generating a smooth Good Boussinesq solution. -/
theorem exists_nondegenerate_wronskian_goodBoussinesqSolution :
    ∃ ψ : Fin 2 → ℝ × ℝ → ℝ,
      IsWronskianBoussinesqCondition ψ ∧
      (∀ p, 0 < wronskian2D ψ p) ∧
      IsGoodBoussinesqSolution (fun p ↦ 2 * ∂ₓ^[2] (fun q ↦ Real.log (wronskian2D ψ q)) p) := by
  let k : ℝ := Real.sqrt 3 / 2
  have hk2 : k ^ 2 = 3 / 4 := by
    dsimp [k]; rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  let e0 : ℝ × ℝ → ℝ := fun q ↦ Real.exp (k * q.1 + (-(3 / 4 : ℝ)) * q.2 + 0)
  let e1 : ℝ × ℝ → ℝ := fun q ↦ Real.exp ((-k) * q.1 + (-(3 / 4 : ℝ)) * q.2 + 0)
  let ψ : Fin 2 → ℝ × ℝ → ℝ := ![fun q ↦ -e0 q, e1]
  have he0_smooth : ContDiff ℝ ∞ e0 :=
    Real.contDiff_exp.comp (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)).add contDiff_const)
  have he1_smooth : ContDiff ℝ ∞ e1 :=
    Real.contDiff_exp.comp (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)).add contDiff_const)
  have he0_x (q : ℝ × ℝ) : ∂ₓ e0 q = k * e0 q := partialX_exp_affine k (-(3 / 4 : ℝ)) 0 q
  have he1_x (q : ℝ × ℝ) : ∂ₓ e1 q = (-k) * e1 q := partialX_exp_affine (-k) (-(3 / 4 : ℝ)) 0 q
  have he0_t (q : ℝ × ℝ) : ∂ₜ e0 q = -(3 / 4 : ℝ) * e0 q :=
    partialT_exp_affine k (-(3 / 4 : ℝ)) 0 q
  have he1_t (q : ℝ × ℝ) : ∂ₜ e1 q = -(3 / 4 : ℝ) * e1 q :=
    partialT_exp_affine (-k) (-(3 / 4 : ℝ)) 0 q
  have hψ0_x (q : ℝ × ℝ) : ∂ₓ (ψ 0) q = -k * e0 q := by
    have hfun : ψ 0 = fun r ↦ (-1 : ℝ) * e0 r := by ext r; simp [ψ]
    rw [hfun, partialX_const_mul (-1 : ℝ) he0_smooth q, he0_x q]; ring
  have hψ1_x (q : ℝ × ℝ) : ∂ₓ (ψ 1) q = -k * e1 q := by
    have hfun : ψ 1 = e1 := rfl
    rw [hfun, he1_x q]
  have hψ0_xx (q : ℝ × ℝ) : ∂ₓ^[2] (ψ 0) q = -(3 / 4 : ℝ) * e0 q := by
    have hfun : ∂ₓ (ψ 0) = fun r ↦ (-k) * e0 r := funext hψ0_x
    rw [Function.iterate_succ_apply', Function.iterate_one, hfun,
      partialX_const_mul (-k) he0_smooth q, he0_x q]
    calc (-k) * (k * e0 q) = -(k ^ 2) * e0 q := by ring
      _ = -(3 / 4 : ℝ) * e0 q := by rw [hk2]
  have hψ1_xx (q : ℝ × ℝ) : ∂ₓ^[2] (ψ 1) q = (3 / 4 : ℝ) * e1 q := by
    have hfun : ∂ₓ (ψ 1) = fun r ↦ (-k) * e1 r := funext hψ1_x
    rw [Function.iterate_succ_apply', Function.iterate_one, hfun,
      partialX_const_mul (-k) he1_smooth q, he1_x q]
    calc (-k) * ((-k) * e1 q) = k ^ 2 * e1 q := by ring
      _ = (3 / 4 : ℝ) * e1 q := by rw [hk2]
  have hψ0_xxx (q : ℝ × ℝ) : ∂ₓ^[3] (ψ 0) q = (3 / 4 : ℝ) * ∂ₓ (ψ 0) q := by
    have hfun : ∂ₓ^[2] (ψ 0) = fun r ↦ (-(3 / 4 : ℝ)) * e0 r := funext hψ0_xx
    rw [Function.iterate_succ_apply', hfun,
      partialX_const_mul (-(3 / 4 : ℝ)) he0_smooth q, he0_x q, hψ0_x q]
    ring
  have hψ1_xxx (q : ℝ × ℝ) : ∂ₓ^[3] (ψ 1) q = (3 / 4 : ℝ) * ∂ₓ (ψ 1) q := by
    have hfun : ∂ₓ^[2] (ψ 1) = fun r ↦ (3 / 4 : ℝ) * e1 r := funext hψ1_xx
    rw [Function.iterate_succ_apply', hfun,
      partialX_const_mul (3 / 4 : ℝ) he1_smooth q, he1_x q, hψ1_x q]
  have hcond : IsWronskianBoussinesqCondition ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact he0_smooth.neg
      · exact he1_smooth
    · intro i p; rcases i with ⟨_ | _ | _, hi⟩
      · have hfun : ψ 0 = fun r ↦ (-1 : ℝ) * e0 r := by ext r; simp [ψ]
        change ∂ₜ (ψ 0) p = -(∂ₓ^[2] (ψ 0) p)
        rw [hfun, partialT_const_mul (-1 : ℝ) he0_smooth p, he0_t p, ← hfun, hψ0_xx p]; ring
      · have hfun : ψ 1 = e1 := rfl
        change ∂ₜ (ψ 1) p = -(∂ₓ^[2] (ψ 1) p)
        rw [hfun, he1_t p, ← hfun, hψ1_xx p, hfun]; ring
      · omega
    · intro i p; rcases i with ⟨_ | _ | _, hi⟩
      · exact hψ0_xxx p
      · exact hψ1_xxx p
      · omega
  have hpos : ∀ p, 0 < wronskian2D ψ p := by
    intro p
    rw [wronskian2D_eq_det_partialX hcond.1 p, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    change 0 < ψ 0 p * ∂ₓ (ψ 1) p - ∂ₓ (ψ 0) p * ψ 1 p
    have h0 : ψ 0 p = -e0 p := rfl
    have h1 : ψ 1 p = e1 p := rfl
    rw [h0, h1, hψ0_x p, hψ1_x p]
    have hprod : e0 p * e1 p = Real.exp (-(3 / 2 : ℝ) * p.2) := by
      dsimp [e0, e1]
      rw [← Real.exp_add]
      congr 1; ring
    have hval : (-e0 p) * (-k * e1 p) - (-k * e0 p) * e1 p =
        Real.sqrt 3 * Real.exp (-(3 / 2 : ℝ) * p.2) := by
      calc (-e0 p) * (-k * e1 p) - (-k * e0 p) * e1 p = 2 * k * (e0 p * e1 p) := by ring
        _ = Real.sqrt 3 * Real.exp (-(3 / 2 : ℝ) * p.2) := by dsimp [k]; rw [hprod]; ring
    rw [hval]
    exact mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.exp_pos _)
  exact ⟨ψ, hcond, hpos, wronskian_isGoodBoussinesqSolution hcond hpos⟩

end WronskianSolutions

end Papers.arxiv_2305_06853
