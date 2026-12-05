/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.MultiBreatherAlgebra

/-!
# Sylvester Commutator Identities for Unscaled Multi-Breather Matrices

This module formalizes the Sylvester diagonal matrices $D_L$, $D_R$, rank-one all-ones trace
factorization, derivative matrices $\partial_z M_s$, $\partial_t M_s$, and the three Sylvester
commutator identities underlying Theorem 1 in Jinbing Chen and Dmitry E. Pelinovsky, *Bright and
dark breathers of the Benjamin–Ono equation on the traveling periodic background*
(`arXiv:2312.10268v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_10268.sylvesterDiagL`, `Papers.arxiv_2312_10268.sylvesterDiagR`,
  `Papers.arxiv_2312_10268.allOnesMat`: Sylvester diagonal matrices and rank-one matrix $J$.
- `Papers.arxiv_2312_10268.trace_mul_allOnesMat` and
  `Papers.arxiv_2312_10268.trace_mul_allOnesMat_mul_allOnesMat`: rank-one trace
  factorization $\mathrm{Tr}(X J Y J) = \mathrm{Tr}(X J) \mathrm{Tr}(Y J)$.
- `Papers.arxiv_2312_10268.unscaledDerivZParamC`,
  `Papers.arxiv_2312_10268.unscaledDerivTParamC`: derivative matrices $\partial_z M_s$,
  $\partial_t M_s$.
- `Papers.arxiv_2312_10268.sylvester_unscaled_diff`,
  `Papers.arxiv_2312_10268.sylvester_deriv_z_param`,
  `Papers.arxiv_2312_10268.sylvester_deriv_t_param`: Sylvester Identities I–III.

## Source correspondence

- `BObreathersRev.tex`, lines 157–187 (Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-- Left Sylvester diagonal matrix $D_L = \mathrm{diag}(c_0 + k, c_1, \dots, c_N)$. -/
@[expose] noncomputable def sylvesterDiagL {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases ((c0 k φ + k : ℝ) : ℂ) (fun j ↦ (c j : ℂ)))

/-- Right Sylvester diagonal matrix $D_R = \mathrm{diag}(c_0 - k, c_1, \dots, c_N)$. -/
@[expose] noncomputable def sylvesterDiagR {N : ℕ} (k φ : ℝ) (c : Fin N → ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases ((c0 k φ - k : ℝ) : ℂ) (fun j ↦ (c j : ℂ)))

/-- The $m \times m$ rank-one all-ones matrix $J_{ab} = 1$. -/
@[expose] def allOnesMat (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun _ _ ↦ 1

/-- Trace of `X * J` equals the sum of all entries of `X`. -/
theorem trace_mul_allOnesMat {m : ℕ} (X : Matrix (Fin m) (Fin m) ℂ) :
    (X * allOnesMat m).trace = ∑ a : Fin m, ∑ b : Fin m, X a b := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOnesMat]

/-- Rank-one trace factorization `Tr(X * J * Y * J) = Tr(X * J) * Tr(Y * J)`. -/
theorem trace_mul_allOnesMat_mul_allOnesMat {m : ℕ} (X Y : Matrix (Fin m) (Fin m) ℂ) :
    (X * allOnesMat m * Y * allOnesMat m).trace =
      (X * allOnesMat m).trace * (Y * allOnesMat m).trace := by
  rw [trace_mul_allOnesMat, trace_mul_allOnesMat]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOnesMat, Matrix.of_apply, mul_one]
  calc ∑ i : Fin m, ∑ k : Fin m, ∑ l : Fin m, (∑ r : Fin m, X i r) * Y l k
      = ∑ i : Fin m, (∑ r : Fin m, X i r) * (∑ k : Fin m, ∑ l : Fin m, Y l k) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ a : Fin m, ∑ b : Fin m, X a b) * (∑ i : Fin m, ∑ j : Fin m, Y i j) := by
        rw [← Finset.sum_mul]; congr 1; exact Finset.sum_comm

/-- Spatial/complex derivative matrix $\partial_z M_s(z, t)$. -/
@[expose] noncomputable def unscaledDerivZParamC {N : ℕ} (k φ ξ₀ : ℝ) (s : ℝ) (z : ℂ) (t : ℝ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases
    (I * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
    (fun _ ↦ -I))

/-- Definitional unfolding of `unscaledDerivZParamC`. -/
theorem unscaledDerivZParamC_def {N : ℕ} (k φ ξ₀ : ℝ) (s : ℝ) (z : ℂ) (t : ℝ) :
    unscaledDerivZParamC (N := N) k φ ξ₀ s z t =
      Matrix.diagonal (Fin.cases
        (I * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
        (fun _ ↦ -I)) := rfl

/-- Temporal derivative matrix $\partial_t M_s(z, t)$. -/
@[expose] noncomputable def unscaledDerivTParamC {N : ℕ} (k φ ξ₀ : ℝ) (c : Fin N → ℝ)
    (s : ℝ) (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal (Fin.cases
    (-I * (c0 k φ : ℂ) *
      Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
    (fun j ↦ I * (c j : ℂ)))

/-- Definitional unfolding of `unscaledDerivTParamC`. -/
theorem unscaledDerivTParamC_def {N : ℕ} (k φ ξ₀ : ℝ) (c : Fin N → ℝ)
    (s : ℝ) (z : ℂ) (t : ℝ) :
    unscaledDerivTParamC k φ ξ₀ c s z t =
      Matrix.diagonal (Fin.cases
        (-I * (c0 k φ : ℂ) *
          Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
        (fun j ↦ I * (c j : ℂ))) := rfl

/-- **Sylvester Identity I**: $D_L M' - M D_R = 2 J$. -/
theorem sylvester_unscaled_diff {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (z : ℂ) (t : ℝ) :
    sylvesterDiagL k φ c * multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t -
      multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t * sylvesterDiagR k φ c =
      (2 : ℂ) • allOnesMat (N + 1) := by
  ext a b
  rw [Matrix.sub_apply]
  dsimp only [sylvesterDiagL, sylvesterDiagR]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
  refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
  · simp only [multiBreatherUnscaledMatM'C_def, multiBreatherUnscaledMatMC_def, allOnesMat,
      Matrix.of_apply, Fin.cases_zero, smul_eq_mul, mul_one]
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hc₀ : (c0 k φ : ℂ) * (Real.sinh φ : ℂ) = (k : ℂ) * (Real.cosh φ : ℂ) := by
      exact_mod_cast c0_mul_sinh hφ
    have hsh : (Real.sinh φ : ℂ) = (Complex.exp (φ : ℂ) - Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_sinh]; rfl
    have hch : (Real.cosh φ : ℂ) = (Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) / 2 := by
      rw [Complex.ofReal_cosh]; rfl
    let E := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t)
    have h1 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) =
        E * Complex.exp (φ : ℂ) := Complex.exp_add _ _
    have h2 : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) =
        E * Complex.exp (-(φ : ℂ)) := by rw [sub_eq_add_neg, Complex.exp_add]
    rw [h1, h2]
    have htrig : (c0 k φ : ℂ) * (Complex.exp (-(φ : ℂ)) - Complex.exp (φ : ℂ)) +
        (k : ℂ) * (Complex.exp (-(φ : ℂ)) + Complex.exp (φ : ℂ)) = 0 := by
      calc _ = -2 * ((c0 k φ : ℂ) * ((Complex.exp (φ : ℂ) - Complex.exp (-(φ : ℂ))) / 2)) +
              2 * ((k : ℂ) * ((Complex.exp (φ : ℂ) + Complex.exp (-(φ : ℂ))) / 2)) := by ring
        _ = -2 * ((c0 k φ : ℂ) * (Real.sinh φ : ℂ)) +
              2 * ((k : ℂ) * (Real.cosh φ : ℂ)) := by rw [← hsh, ← hch]
        _ = 0 := by rw [hc₀]; ring
    push_cast at hk_ne ⊢; field_simp [hk_ne]
    linear_combination E * htrig
  · intro m
    simp only [multiBreatherUnscaledMatM'C_def, multiBreatherUnscaledMatMC_def, allOnesMat,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, smul_eq_mul, mul_one]
    have hne := Complex.ofReal_ne_zero.mpr (k_add_c0_sub_ne_zero hk hc_gap m)
    push_cast at hne ⊢; field_simp [hne]; ring
  · intro j
    simp only [multiBreatherUnscaledMatM'C_def, multiBreatherUnscaledMatMC_def, allOnesMat,
      Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, smul_eq_mul, mul_one]
    have hne := Complex.ofReal_ne_zero.mpr (k_add_c_sub_c0_ne_zero hk hc_gap j)
    push_cast at hne ⊢; field_simp [hne]; ring
  · intro j m
    simp only [multiBreatherUnscaledMatM'C_def, multiBreatherUnscaledMatMC_def, allOnesMat,
      Matrix.of_apply, Fin.cases_succ, smul_eq_mul, mul_one]
    split_ifs with hjm
    · subst hjm
      have hcj := Complex.ofReal_ne_zero.mpr (hc_pos m).ne'
      push_cast at hcj ⊢; field_simp [hcj]; ring
    · have hne := Complex.ofReal_ne_zero.mpr (c_sub_ne_zero hc_inj hjm)
      push_cast at hne ⊢; field_simp [hne]

/-- **Sylvester Identity II**: $D_L M_s - M_s D_R - 2 J = -2 i \partial_z M_s$. -/
theorem sylvester_deriv_z_param {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|)
    (hc_inj : Function.Injective c) (s : ℝ) (z : ℂ) (t : ℝ) :
    sylvesterDiagL k φ c * multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t -
      multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t * sylvesterDiagR k φ c -
      (2 : ℂ) • allOnesMat (N + 1) =
      (-2 * I) • unscaledDerivZParamC (N := N) k φ ξ₀ s z t := by
  ext a b
  rw [Matrix.sub_apply, Matrix.sub_apply]
  dsimp only [sylvesterDiagL, sylvesterDiagR]
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, Matrix.smul_apply]
  refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
  · simp only [multiBreatherUnscaledParamC_def, allOnesMat, unscaledDerivZParamC,
      Matrix.of_apply, Matrix.diagonal_apply_eq, Fin.cases_zero, smul_eq_mul, mul_one]
    have hkne := Complex.ofReal_ne_zero.mpr hk.ne'
    push_cast at hkne ⊢; field_simp [hkne]
    rw [I_sq]; ring
  · intro m
    have h0m : (0 : Fin (N + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
    simp only [multiBreatherUnscaledParamC_def, allOnesMat, unscaledDerivZParamC, Matrix.of_apply,
      Matrix.diagonal_apply, h0m, ↓reduceIte, Fin.cases_zero, Fin.cases_succ, smul_eq_mul, mul_one]
    have hne := Complex.ofReal_ne_zero.mpr (k_add_c0_sub_ne_zero hk hc_gap m)
    push_cast at hne ⊢; field_simp [hne]; ring
  · intro j
    simp only [multiBreatherUnscaledParamC_def, allOnesMat, unscaledDerivZParamC, Matrix.of_apply,
      Matrix.diagonal_apply, Fin.succ_ne_zero j, ↓reduceIte, Fin.cases_zero, Fin.cases_succ,
      smul_eq_mul, mul_one]
    have hne := Complex.ofReal_ne_zero.mpr (k_add_c_sub_c0_ne_zero hk hc_gap j)
    push_cast at hne ⊢; field_simp [hne]; ring
  · intro j m
    by_cases hjm : j = m
    · subst hjm
      simp only [multiBreatherUnscaledParamC_def, allOnesMat, unscaledDerivZParamC,
        Matrix.of_apply, Matrix.diagonal_apply_eq, Fin.cases_succ, ↓reduceIte, smul_eq_mul,
        mul_one]
      have hI : I * I = (-1 : ℂ) := I_mul_I
      linear_combination -2 * hI
    · have hm_ne_j : m ≠ j := Ne.symm hjm
      have hne' : m.succ ≠ j.succ := fun h ↦ hm_ne_j (Fin.succ_inj.mp h)
      simp only [multiBreatherUnscaledParamC_def, allOnesMat, unscaledDerivZParamC,
        Matrix.of_apply, Matrix.diagonal_apply, hne', hm_ne_j, ↓reduceIte, Fin.cases_succ,
        smul_eq_mul, mul_one]
      have hcne' := Complex.ofReal_ne_zero.mpr (c_sub_ne_zero hc_inj hm_ne_j)
      push_cast at hcne' ⊢; field_simp [hcne']; ring

/-- **Sylvester Identity III**:
$D_L^2 M_s - M_s D_R^2 - 2(D_L J + J D_R) = 4 i \partial_t M_s$. -/
theorem sylvester_deriv_t_param {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|)
    (hc_inj : Function.Injective c) (s : ℝ) (z : ℂ) (t : ℝ) :
    sylvesterDiagL k φ c ^ 2 * multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t -
      multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t * sylvesterDiagR k φ c ^ 2 -
      (2 : ℂ) • (sylvesterDiagL k φ c * allOnesMat (N + 1) +
        allOnesMat (N + 1) * sylvesterDiagR k φ c) =
      (4 * I) • unscaledDerivTParamC k φ ξ₀ c s z t := by
  have h1 := sylvester_deriv_z_param ξ₀ x₀ hk hc_gap hc_inj s z t
  have hL : sylvesterDiagL k φ c * unscaledDerivZParamC (N := N) k φ ξ₀ s z t +
      unscaledDerivZParamC (N := N) k φ ξ₀ s z t * sylvesterDiagR k φ c =
      (-2 : ℂ) • unscaledDerivTParamC k φ ξ₀ c s z t := by
    ext a b
    rw [Matrix.add_apply]
    dsimp only [sylvesterDiagL, sylvesterDiagR]
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply]
    refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
    · simp only [unscaledDerivZParamC, unscaledDerivTParamC, Matrix.diagonal_apply_eq,
        Fin.cases_zero, smul_eq_mul]
      push_cast; ring
    · intro m
      have h0m : (0 : Fin (N + 1)) ≠ m.succ := (Fin.succ_ne_zero m).symm
      simp only [unscaledDerivZParamC, unscaledDerivTParamC, Matrix.diagonal_apply, h0m,
        ↓reduceIte, Fin.cases_zero, Fin.cases_succ, smul_eq_mul]
      ring
    · intro j
      simp only [unscaledDerivZParamC, unscaledDerivTParamC,
        Matrix.diagonal_apply, Fin.succ_ne_zero j, ↓reduceIte, Fin.cases_zero, Fin.cases_succ,
        smul_eq_mul]
      ring
    · intro j m
      by_cases hjm : j = m
      · subst hjm
        simp only [unscaledDerivZParamC, unscaledDerivTParamC, Matrix.diagonal_apply_eq,
          Fin.cases_succ, smul_eq_mul]
        ring
      · have hne' : m.succ ≠ j.succ := fun h ↦ hjm (Fin.succ_inj.mp h).symm
        simp only [unscaledDerivZParamC, unscaledDerivTParamC, Matrix.diagonal_apply, hne',
          ↓reduceIte, Fin.cases_succ, smul_eq_mul]
        ring
  let DL := sylvesterDiagL k φ c
  let DR := sylvesterDiagR k φ c
  let M := multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t
  let J := allOnesMat (N + 1)
  have hcomm : DL * M - M * DR =
      (2 : ℂ) • J + (-2 * I) • unscaledDerivZParamC (N := N) k φ ξ₀ s z t :=
    sub_eq_iff_eq_add'.mp h1
  calc DL ^ 2 * M - M * DR ^ 2 - (2 : ℂ) • (DL * J + J * DR)
      = DL * (DL * M - M * DR) + (DL * M - M * DR) * DR - (2 : ℂ) • (DL * J + J * DR) := by
        simp only [sq, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]; abel
    _ = DL * ((2 : ℂ) • J + (-2 * I) • unscaledDerivZParamC (N := N) k φ ξ₀ s z t) +
          ((2 : ℂ) • J + (-2 * I) • unscaledDerivZParamC (N := N) k φ ξ₀ s z t) * DR -
          (2 : ℂ) • (DL * J + J * DR) := by rw [hcomm]
    _ = (-2 * I) • (DL * unscaledDerivZParamC (N := N) k φ ξ₀ s z t +
          unscaledDerivZParamC (N := N) k φ ξ₀ s z t * DR) := by
        ext a b
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
        ring
    _ = (4 * I) • unscaledDerivTParamC k φ ξ₀ c s z t := by
        rw [hL, smul_smul]; congr 1; ring

end Papers.arxiv_2312_10268

end
