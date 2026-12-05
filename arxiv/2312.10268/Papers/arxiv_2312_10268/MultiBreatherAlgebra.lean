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

public import Papers.arxiv_2312_10268.PeriodicAndSolitary
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Algebraic Theory of General Multi-Breather Determinants

This module formalizes the Theorem 1 $(N + 1) \times (N + 1)$ multi-breather matrices $F, F'$,
the unscaled matrices $M, M'$, row-scaling determinant factorization, block Schur complement, and
conjugation symmetry from Section 4 and Theorem 1 of Jinbing Chen and Dmitry E. Pelinovsky,
*Bright and dark breathers of the Benjamin–Ono equation on the traveling periodic background*
(`arXiv:2312.10268v1`), proved entirely under standard Lean axioms. Matsuno's multi-periodic
matrices, the degeneration limit, and Sylvester identities live in `MatsunoMultiPeriodic.lean`,
`MatsunoDegeneration.lean`, and `MultiBreatherSylvester.lean`.

## Main declarations

- `Papers.arxiv_2312_10268.multiBreatherMatFC`, `multiBreatherMatF'C`, `multiBreatherFC`,
  `multiBreatherF'C`, `multiBreatherF`, `multiBreatherF'`: the $(N + 1) \times (N + 1)$ matrices
  $F$, $F'$ and their determinants from Theorem 1, stated with direct 1-to-1 binders.
- `Papers.arxiv_2312_10268.multiBreatherUnscaledMatMC`, `multiBreatherUnscaledMatM'C`,
  `multiBreatherUnscaledParamC`, `multiBreatherFC_eq_rowScale_mul_det`: the unscaled matrices
  $M$, $M'$ and row-scaling determinant identity $\det F = k (\prod_j c_j) \det M$.
- `Papers.arxiv_2312_10268.schurComplementZero`, `multiBreatherFC_eq_conj_F'C`,
  `multiBreatherF'_eq_conj`: block Schur complement and conjugation symmetry
  $\det F'(x, t) = (-1)^N e^{i k \xi - \phi} \overline{\det F(x, t)}$.

## Source correspondence

- `BObreathersRev.tex`, lines 157–187 (Theorem 1 matrices $F, F'$)
  and lines 507–511 (row scaling and Eq. (25) conjugation formula).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real Matrix
open scoped ComplexConjugate

/-! ### 1. Admissible Speed Identities and Multi-Breather Matrices -/

/-- Spectral-gap positivity `(c₀ - c_j)² - k² > 0` for admissible speeds `|c_j - c₀| > k`. -/
theorem gap_sq_pos {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    0 < (c0 k φ - c j) ^ 2 - k ^ 2 := by
  have hgap : k < |c0 k φ - c j| := by rw [abs_sub_comm]; exact hc_gap j
  have hsq : k ^ 2 < |c0 k φ - c j| ^ 2 := pow_lt_pow_left₀ hgap hk.le (by decide)
  rw [sq_abs] at hsq; linarith

/-- Nonvanishing of `k + c₀ - c_j` for `0 < k` and `|c_j - c₀| > k`. -/
theorem k_add_c0_sub_ne_zero {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    k + c0 k φ - c j ≠ 0 := by
  intro h0
  have h := gap_sq_pos hk hc_gap j
  have hfac : (c0 k φ - c j) ^ 2 - k ^ 2 = (k + c0 k φ - c j) * (c0 k φ - c j - k) := by ring
  rw [hfac, h0, zero_mul] at h; exact lt_irrefl 0 h

/-- Nonvanishing of `k + c_j - c₀` for `0 < k` and `|c_j - c₀| > k`. -/
theorem k_add_c_sub_c0_ne_zero {N : ℕ} {k φ : ℝ} {c : Fin N → ℝ}
    (hk : 0 < k) (hc_gap : ∀ j, k < |c j - c0 k φ|) (j : Fin N) :
    k + c j - c0 k φ ≠ 0 := by
  intro h0
  have h := gap_sq_pos hk hc_gap j
  have hfac : (c0 k φ - c j) ^ 2 - k ^ 2 = -(k + c j - c0 k φ) * (k + c0 k φ - c j) := by ring
  rw [hfac, h0, neg_zero, zero_mul] at h; exact lt_irrefl 0 h

/-- Distinct speed pairs satisfy `c_j - c_m ≠ 0`. -/
theorem c_sub_ne_zero {N : ℕ} {c : Fin N → ℝ} (hc_inj : Function.Injective c)
    {j m : Fin N} (hjm : j ≠ m) : c j - c m ≠ 0 :=
  sub_ne_zero.mpr (hc_inj.ne hjm)

/-- Complex-extended $(N + 1) \times (N + 1)$ multi-breather matrix $F(z, t)$. -/
@[expose] noncomputable def multiBreatherMatFC {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun a b ↦
    Fin.cases
      (Fin.cases
        (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)))
        (fun m ↦ (2 * k / (k + c0 k φ - c m) : ℝ)) b)
      (fun j ↦ Fin.cases
        (2 * c j / (k + c j - c0 k φ) : ℝ)
        (fun m ↦ if j = m then
            -I * (c j : ℂ) * twCoordC (c j) (x₀ j) z t - 1 -
              (2 * k * c j / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
          else (2 * c j / (c j - c m) : ℝ)) b) a

/-- Definitional unfolding of `multiBreatherMatFC`. -/
theorem multiBreatherMatFC_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherMatFC k φ ξ₀ c x₀ z t =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases
            (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)))
            (fun m ↦ (2 * k / (k + c0 k φ - c m) : ℝ)) b)
          (fun j ↦ Fin.cases
            (2 * c j / (k + c j - c0 k φ) : ℝ)
            (fun m ↦ if j = m then
                -I * (c j : ℂ) * twCoordC (c j) (x₀ j) z t - 1 -
                  (2 * k * c j / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
              else (2 * c j / (c j - c m) : ℝ)) b) a := rfl

/-- Complex-extended $(N + 1) \times (N + 1)$ multi-breather matrix $F'(z, t)$. -/
@[expose] noncomputable def multiBreatherMatF'C {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun a b ↦
    Fin.cases
      (Fin.cases
        (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
        (fun m ↦ (2 * k / (k + c0 k φ - c m) : ℝ)) b)
      (fun j ↦ Fin.cases
        (2 * c j / (k + c j - c0 k φ) : ℝ)
        (fun m ↦ if j = m then
            -I * (c j : ℂ) * twCoordC (c j) (x₀ j) z t + 1 -
              (2 * k * c j / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
          else (2 * c j / (c j - c m) : ℝ)) b) a

/-- Definitional unfolding of `multiBreatherMatF'C`. -/
theorem multiBreatherMatF'C_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherMatF'C k φ ξ₀ c x₀ z t =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases
            (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)))
            (fun m ↦ (2 * k / (k + c0 k φ - c m) : ℝ)) b)
          (fun j ↦ Fin.cases
            (2 * c j / (k + c j - c0 k φ) : ℝ)
            (fun m ↦ if j = m then
                -I * (c j : ℂ) * twCoordC (c j) (x₀ j) z t + 1 -
                  (2 * k * c j / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
              else (2 * c j / (c j - c m) : ℝ)) b) a := rfl

/-- Real-line restriction $F(x, t)$ of `multiBreatherMatFC`. -/
@[expose] noncomputable def multiBreatherMatF {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (x t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  multiBreatherMatFC k φ ξ₀ c x₀ (x : ℂ) t

/-- Definitional unfolding of `multiBreatherMatF`. -/
theorem multiBreatherMatF_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (x t : ℝ) :
    multiBreatherMatF k φ ξ₀ c x₀ x t = multiBreatherMatFC k φ ξ₀ c x₀ (x : ℂ) t := rfl

/-- Real-line restriction $F'(x, t)$ of `multiBreatherMatF'C`. -/
@[expose] noncomputable def multiBreatherMatF' {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (x t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  multiBreatherMatF'C k φ ξ₀ c x₀ (x : ℂ) t

/-- Definitional unfolding of `multiBreatherMatF'`. -/
theorem multiBreatherMatF'_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (x t : ℝ) :
    multiBreatherMatF' k φ ξ₀ c x₀ x t = multiBreatherMatF'C k φ ξ₀ c x₀ (x : ℂ) t := rfl

/-- Complexified Hirota determinant $f(z, t) = \det F(z, t)$. -/
@[expose] noncomputable def multiBreatherFC {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  (multiBreatherMatFC k φ ξ₀ c x₀ z t).det

/-- Definitional unfolding of `multiBreatherFC`. -/
theorem multiBreatherFC_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherFC k φ ξ₀ c x₀ z t = (multiBreatherMatFC k φ ξ₀ c x₀ z t).det := rfl

/-- Complexified Hirota determinant $f'(z, t) = \det F'(z, t)$. -/
@[expose] noncomputable def multiBreatherF'C {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : ℂ :=
  (multiBreatherMatF'C k φ ξ₀ c x₀ z t).det

/-- Definitional unfolding of `multiBreatherF'C`. -/
theorem multiBreatherF'C_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ c x₀ z t = (multiBreatherMatF'C k φ ξ₀ c x₀ z t).det := rfl

/-- Real-line Hirota determinant $f(x, t) = \det F(x, t)$. -/
@[expose] noncomputable def multiBreatherF {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (x t : ℝ) : ℂ :=
  (multiBreatherMatF k φ ξ₀ c x₀ x t).det

/-- Definitional unfolding of `multiBreatherF`. -/
theorem multiBreatherF_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (x t : ℝ) :
    multiBreatherF k φ ξ₀ c x₀ x t = (multiBreatherMatF k φ ξ₀ c x₀ x t).det := rfl

/-- Real-line Hirota determinant $f'(x, t) = \det F'(x, t)$. -/
@[expose] noncomputable def multiBreatherF' {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (x t : ℝ) : ℂ :=
  (multiBreatherMatF' k φ ξ₀ c x₀ x t).det

/-- Definitional unfolding of `multiBreatherF'`. -/
theorem multiBreatherF'_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ) (x t : ℝ) :
    multiBreatherF' k φ ξ₀ c x₀ x t = (multiBreatherMatF' k φ ξ₀ c x₀ x t).det := rfl

/-- Parametric unscaled $(N + 1) \times (N + 1)$ matrix unifying $M$ ($s = 1$) and $M'$
($s = -1$). -/
@[expose] noncomputable def multiBreatherUnscaledParamC {N : ℕ} (k φ ξ₀ : ℝ)
    (c x₀ : Fin N → ℝ) (s : ℝ) (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun a b ↦
    Fin.cases
      (Fin.cases
        ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ))) / (k : ℂ))
        (fun m ↦ (2 / (k + c0 k φ - c m) : ℝ)) b)
      (fun j ↦ Fin.cases
        (2 / (k + c j - c0 k φ) : ℝ)
        (fun m ↦ if j = m then
            -I * twCoordC (c j) (x₀ j) z t - (s * (c j)⁻¹ : ℝ) -
              (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
          else (2 / (c j - c m) : ℝ)) b) a

/-- Definitional unfolding of `multiBreatherUnscaledParamC`. -/
theorem multiBreatherUnscaledParamC_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (s : ℝ) (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases
            ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ))) / (k : ℂ))
            (fun m ↦ (2 / (k + c0 k φ - c m) : ℝ)) b)
          (fun j ↦ Fin.cases
            (2 / (k + c j - c0 k φ) : ℝ)
            (fun m ↦ if j = m then
                -I * twCoordC (c j) (x₀ j) z t - (s * (c j)⁻¹ : ℝ) -
                  (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
              else (2 / (c j - c m) : ℝ)) b) a := rfl

/-- Unscaled $(N + 1) \times (N + 1)$ complex multi-breather matrix $M(z, t)$. -/
@[expose] noncomputable def multiBreatherUnscaledMatMC {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 z t

/-- Explicit entrywise unfolding of `multiBreatherUnscaledMatMC`. -/
theorem multiBreatherUnscaledMatMC_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases
            ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))) / (k : ℂ))
            (fun m ↦ (2 / (k + c0 k φ - c m) : ℝ)) b)
          (fun j ↦ Fin.cases
            (2 / (k + c j - c0 k φ) : ℝ)
            (fun m ↦ if j = m then
                -I * twCoordC (c j) (x₀ j) z t - ((c j)⁻¹ : ℝ) -
                  (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
              else (2 / (c j - c m) : ℝ)) b) a := by
  ext a b; refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b <;>
    simp [multiBreatherUnscaledMatMC, multiBreatherUnscaledParamC_def]

/-- Unscaled $(N + 1) \times (N + 1)$ complex multi-breather matrix $M'(z, t)$. -/
@[expose] noncomputable def multiBreatherUnscaledMatM'C {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) z t

/-- Explicit entrywise unfolding of `multiBreatherUnscaledMatM'C`. -/
theorem multiBreatherUnscaledMatM'C_def {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases
            ((1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))) / (k : ℂ))
            (fun m ↦ (2 / (k + c0 k φ - c m) : ℝ)) b)
          (fun j ↦ Fin.cases
            (2 / (k + c j - c0 k φ) : ℝ)
            (fun m ↦ if j = m then
                -I * twCoordC (c j) (x₀ j) z t + ((c j)⁻¹ : ℝ) -
                  (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
              else (2 / (c j - c m) : ℝ)) b) a := by
  ext a b; refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b <;>
    simp [multiBreatherUnscaledMatM'C, multiBreatherUnscaledParamC_def, sub_eq_add_neg]

/-- Identification of `multiBreatherUnscaledMatMC` with the `s = 1` slice of
`multiBreatherUnscaledParamC`. -/
theorem multiBreatherUnscaledMatMC_eq_param {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t =
      multiBreatherUnscaledParamC k φ ξ₀ c x₀ 1 z t := rfl

/-- Identification of `multiBreatherUnscaledMatM'C` with the `s = -1` slice of
`multiBreatherUnscaledParamC`. -/
theorem multiBreatherUnscaledMatM'C_eq_param {N : ℕ} (k φ ξ₀ : ℝ) (c x₀ : Fin N → ℝ)
    (z : ℂ) (t : ℝ) :
    multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t =
      multiBreatherUnscaledParamC k φ ξ₀ c x₀ (-1) z t := rfl

/-- Row-scaling diagonal vector `(k, c₁, ..., c_N)` relating `M`, `M'` to `F`, `F'`. -/
@[expose] noncomputable def multiBreatherRowScale {N : ℕ} (k : ℝ) (c : Fin N → ℝ) :
    Fin (N + 1) → ℂ :=
  Fin.cases (k : ℂ) (fun j ↦ (c j : ℂ))

/-- Definitional unfolding of `multiBreatherRowScale`. -/
theorem multiBreatherRowScale_def {N : ℕ} (k : ℝ) (c : Fin N → ℝ) :
    multiBreatherRowScale k c = Fin.cases (k : ℂ) (fun j ↦ (c j : ℂ)) := rfl

private theorem matF_eq_diag_mul_aux {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (s : ℝ) (z : ℂ) (t : ℝ) :
    Matrix.of (fun a b ↦
      Fin.cases
        (Fin.cases
          (1 + Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (s * φ : ℂ)))
          (fun m ↦ (2 * k / (k + c0 k φ - c m) : ℝ)) b)
        (fun j ↦ Fin.cases
          (2 * c j / (k + c j - c0 k φ) : ℝ)
          (fun m ↦ if j = m then
              -I * (c j : ℂ) * twCoordC (c j) (x₀ j) z t - (s : ℂ) -
                (2 * k * c j / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ)
            else (2 * c j / (c j - c m) : ℝ)) b) a) =
      Matrix.diagonal (multiBreatherRowScale k c) *
        multiBreatherUnscaledParamC k φ ξ₀ c x₀ s z t := by
  ext a b; rw [Matrix.diagonal_mul]
  refine Fin.cases ?_ ?_ a
  · refine Fin.cases ?_ ?_ b
    · simp only [multiBreatherRowScale_def, multiBreatherUnscaledParamC_def, Matrix.of_apply,
        Fin.cases_zero]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hk.ne')).symm
    · intro m
      simp only [multiBreatherRowScale_def, multiBreatherUnscaledParamC_def, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ]
      push_cast; ring
  · intro j; refine Fin.cases ?_ ?_ b
    · simp only [multiBreatherRowScale_def, multiBreatherUnscaledParamC_def, Matrix.of_apply,
        Fin.cases_zero, Fin.cases_succ]
      push_cast; ring
    · intro m
      simp only [multiBreatherRowScale_def, multiBreatherUnscaledParamC_def, Matrix.of_apply,
        Fin.cases_succ]
      split_ifs with hjm
      · subst hjm
        have hcj : (c j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hc_pos j).ne'
        push_cast; field_simp [hcj]
      · push_cast; ring

/-- Row-scaling factorization `F(z, t) = diag(k, c₁, ..., c_N) * M(z, t)`. -/
theorem multiBreatherMatFC_eq_diagonal_mul {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (z : ℂ) (t : ℝ) :
    multiBreatherMatFC k φ ξ₀ c x₀ z t =
      Matrix.diagonal (multiBreatherRowScale k c) *
        multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t := by
  rw [multiBreatherUnscaledMatMC_eq_param, ← matF_eq_diag_mul_aux ξ₀ x₀ hk hc_pos 1 z t]
  simp [multiBreatherMatFC_def]

/-- Row-scaling factorization `F'(z, t) = diag(k, c₁, ..., c_N) * M'(z, t)`. -/
theorem multiBreatherMatF'C_eq_diagonal_mul {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (z : ℂ) (t : ℝ) :
    multiBreatherMatF'C k φ ξ₀ c x₀ z t =
      Matrix.diagonal (multiBreatherRowScale k c) *
        multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t := by
  rw [multiBreatherUnscaledMatM'C_eq_param, ← matF_eq_diag_mul_aux ξ₀ x₀ hk hc_pos (-1) z t]
  simp [multiBreatherMatF'C_def, sub_eq_add_neg]

/-- Row-scaling determinant identity $\det F(z, t) = k (\prod_j c_j) \det M(z, t)$. -/
theorem multiBreatherFC_eq_rowScale_mul_det {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (z : ℂ) (t : ℝ) :
    multiBreatherFC k φ ξ₀ c x₀ z t =
      (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ z t).det := by
  rw [multiBreatherFC_def, multiBreatherMatFC_eq_diagonal_mul ξ₀ x₀ hk hc_pos, Matrix.det_mul,
    Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [multiBreatherRowScale_def, mul_assoc]

/-- Row-scaling determinant identity $\det F'(z, t) = k (\prod_j c_j) \det M'(z, t)$. -/
theorem multiBreatherF'C_eq_rowScale_mul_det {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (z : ℂ) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ c x₀ z t =
      (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t).det := by
  rw [multiBreatherF'C_def, multiBreatherMatF'C_eq_diagonal_mul ξ₀ x₀ hk hc_pos, Matrix.det_mul,
    Matrix.det_diagonal, Fin.prod_univ_succ]
  simp [multiBreatherRowScale_def, mul_assoc]

/-- Real-line row-scaling determinant identity $\det F(x, t) = k (\prod_j c_j) \det M(x, t)$. -/
theorem multiBreatherF_eq_rowScale_mul_det {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (x t : ℝ) :
    multiBreatherF k φ ξ₀ c x₀ x t =
      (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (x : ℂ) t).det :=
  multiBreatherFC_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos (x : ℂ) t

/-- Real-line row-scaling determinant identity $\det F'(x, t) = k (\prod_j c_j) \det M'(x, t)$. -/
theorem multiBreatherF'_eq_rowScale_mul_det {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hc_pos : ∀ j, 0 < c j) (x t : ℝ) :
    multiBreatherF' k φ ξ₀ c x₀ x t =
      (k : ℂ) * (∏ j : Fin N, (c j : ℂ)) *
        (multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ (x : ℂ) t).det :=
  multiBreatherF'C_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos (x : ℂ) t

/-! ### 2. Block Schur Complement and Conjugation Symmetry -/

/-- Canonical equivalence `(Fin 1 ⊕ Fin N) ≃ Fin (N + 1)` splitting index `0` from `1..N`. -/
@[expose] def finOneSumEquiv (N : ℕ) : Fin 1 ⊕ Fin N ≃ Fin (N + 1) where
  toFun := Sum.elim (fun _ ↦ 0) Fin.succ
  invFun := Fin.cases (Sum.inl 0) Sum.inr
  left_inv x := by
    rcases x with i | j
    · rw [Subsingleton.elim i 0]; rfl
    · rfl
  right_inv a := Fin.cases rfl (fun _ ↦ rfl) a

/-- Schur complement of entry `(0, 0)` in a matrix on `Fin (N + 1)`. -/
@[expose] noncomputable def schurComplementZero {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j m ↦ A j.succ m.succ - A j.succ 0 * (A 0 0)⁻¹ * A 0 m.succ

/-- Definitional unfolding of `schurComplementZero`. -/
theorem schurComplementZero_def {N : ℕ} (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) :
    schurComplementZero A =
      Matrix.of fun j m ↦ A j.succ m.succ - A j.succ 0 * (A 0 0)⁻¹ * A 0 m.succ := rfl

/-- Determinant factorization $\det A = A_{00} \det S$ whenever $A_{00} \neq 0$. -/
theorem det_eq_zero_zero_mul_det_schurComplementZero {N : ℕ}
    (A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (hA00 : A 0 0 ≠ 0) :
    A.det = A 0 0 * (schurComplementZero A).det := by
  let A₁₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ A 0 0
  let A₁₂ : Matrix (Fin 1) (Fin N) ℂ := Matrix.of fun _ m ↦ A 0 m.succ
  let A₂₁ : Matrix (Fin N) (Fin 1) ℂ := Matrix.of fun j _ ↦ A j.succ 0
  let A₂₂ : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j m ↦ A j.succ m.succ
  let inv11 : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (A 0 0)⁻¹
  let _ : Invertible A₁₁ :=
    { invOf := inv11
      invOf_mul_self := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [A₁₁, inv11, Matrix.mul_apply, inv_mul_cancel₀ hA00]
      mul_invOf_self := by
        ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [A₁₁, inv11, Matrix.mul_apply, mul_inv_cancel₀ hA00] }
  have hsub : A.submatrix (finOneSumEquiv N) (finOneSumEquiv N) =
      Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂ := by
    ext x y; rcases x with i | j <;> rcases y with r | m <;>
      simp [finOneSumEquiv, A₁₁, A₁₂, A₂₁, A₂₂]
  rw [← Matrix.det_submatrix_equiv_self (finOneSumEquiv N) A, hsub,
    Matrix.det_fromBlocks₁₁ A₁₁ A₁₂ A₂₁ A₂₂]
  have hdet11 : A₁₁.det = A 0 0 := by simp [A₁₁]
  have hschur : A₂₂ - A₂₁ * ⅟A₁₁ * A₁₂ = schurComplementZero A := by
    ext j m; change A₂₂ j m - (A₂₁ * inv11 * A₁₂) j m = _
    simp [A₂₂, A₂₁, A₁₂, inv11, schurComplementZero_def, Matrix.mul_apply, mul_assoc]
  rw [hdet11, hschur]

/-- Complexified conjugation symmetry: for all $z \in \mathbb{C}$ with $\mathrm{Im}\, z \ge 0$
and $t \in \mathbb{R}$,
$\det F'(z, t) = (-1)^N e^{i k \xi(z, t) - \phi} \overline{\det F(\bar z, t)}$. -/
theorem multiBreatherF'C_eq_conj_FC {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : 0 ≤ z.im) (t : ℝ) :
    multiBreatherF'C k φ ξ₀ c x₀ z t =
      (-1 : ℂ) ^ N *
        Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) *
        conj (multiBreatherFC k φ ξ₀ c x₀ (conj z) t) := by
  rw [multiBreatherF'C_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos,
    multiBreatherFC_eq_rowScale_mul_det ξ₀ x₀ hk hc_pos]
  let M := multiBreatherUnscaledMatMC k φ ξ₀ c x₀ (conj z) t
  let M' := multiBreatherUnscaledMatM'C k φ ξ₀ c x₀ z t
  let w : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t + (φ : ℂ))
  let w' : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ))
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hw_ne : 1 + w ≠ 0 := by
    have hcz : (conj z).im ≤ 0 := by simpa using neg_nonpos.mpr hz
    simpa [w, periodicFC_def] using periodicFC_ne_zero_of_im_le (ξ₀ := ξ₀) hk hφ hcz t
  have hw'_ne : 1 + w' ≠ 0 := by
    simpa [w', periodicF'C_def] using periodicF'C_ne_zero_of_im_ge (ξ₀ := ξ₀) hk hφ hz t
  have hM00 : M 0 0 = (1 + w) / (k : ℂ) := by
    have h := congrArg (fun A ↦ A 0 0) (multiBreatherUnscaledMatMC_def k φ ξ₀ c x₀ (conj z) t)
    simpa [M, w] using h
  have hM'00 : M' 0 0 = (1 + w') / (k : ℂ) := by
    have h := congrArg (fun A ↦ A 0 0) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)
    simpa [M', w'] using h
  have hM00_ne : M 0 0 ≠ 0 := by rw [hM00]; exact div_ne_zero hw_ne hk_ne
  have hM'00_ne : M' 0 0 ≠ 0 := by rw [hM'00]; exact div_ne_zero hw'_ne hk_ne
  rw [det_eq_zero_zero_mul_det_schurComplementZero M hM00_ne,
    det_eq_zero_zero_mul_det_schurComplementZero M' hM'00_ne]
  have hconj_w : conj w = w'⁻¹ := by
    dsimp only [w, w']; rw [← Complex.exp_conj, ← Complex.exp_neg]; congr 1
    simp [twCoordC_def, map_add, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
  have hw'_ne_zero : w' ≠ 0 := Complex.exp_ne_zero _
  have h00_rel : M' 0 0 = w' * conj (M 0 0) := by
    rw [hM00, hM'00, map_div₀, map_add, map_one, hconj_w, Complex.conj_ofReal]
    field_simp [hk_ne, hw'_ne_zero]; ring
  have hinv_sum : (M' 0 0)⁻¹ + conj ((M 0 0)⁻¹) = (k : ℂ) := by
    rw [hM00, hM'00, map_inv₀, map_div₀, map_add, map_one, hconj_w, Complex.conj_ofReal]
    calc ((1 + w') / (k : ℂ))⁻¹ + ((1 + w'⁻¹) / (k : ℂ))⁻¹
        = (k : ℂ) / (1 + w') + (k : ℂ) * w' / (w' * (1 + w'⁻¹)) := by
          rw [inv_div, inv_div]; congr 1; field_simp [hw'_ne_zero]
      _ = (k : ℂ) * (1 + w') / (1 + w') := by
          rw [show w' * (1 + w'⁻¹) = 1 + w' by
            rw [mul_add, mul_one, mul_inv_cancel₀ hw'_ne_zero, add_comm]]; ring
      _ = (k : ℂ) := mul_div_cancel_right₀ _ hw'_ne
  let lam : Fin N → ℂ := fun j ↦ ((k + c0 k φ - c j) / (k + c j - c0 k φ) : ℝ)
  have hlam_ne : ∀ j, lam j ≠ 0 := fun j ↦
    Complex.ofReal_ne_zero.mpr
      (div_ne_zero (k_add_c0_sub_ne_zero hk hc_gap j) (k_add_c_sub_c0_ne_zero hk hc_gap j))
  let S := schurComplementZero M
  let S' := schurComplementZero M'
  have hS_rel : Matrix.diagonal (fun j ↦ (lam j)⁻¹) * S' * Matrix.diagonal lam = -Sᴴ := by
    ext j m
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, Matrix.conjTranspose_apply]
    have hS'jm : S' j m = M' j.succ m.succ - M' j.succ 0 * (M' 0 0)⁻¹ * M' 0 m.succ :=
      (congrArg (fun A ↦ A j m) (schurComplementZero_def M')).trans (Matrix.of_apply _ j m)
    have hSmj : S m j = M m.succ j.succ - M m.succ 0 * (M 0 0)⁻¹ * M 0 j.succ :=
      (congrArg (fun A ↦ A m j) (schurComplementZero_def M)).trans (Matrix.of_apply _ m j)
    rw [hS'jm, hSmj]
    have hMj0 : ∀ r : Fin N, M r.succ 0 = ((2 / (k + c r - c0 k φ) : ℝ) : ℂ) := fun r ↦ by
      have h := congrArg (fun A ↦ A r.succ 0)
        (multiBreatherUnscaledMatMC_def k φ ξ₀ c x₀ (conj z) t)
      simpa only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero] using h
    have hM0m : ∀ r : Fin N, M 0 r.succ = ((2 / (k + c0 k φ - c r) : ℝ) : ℂ) := fun r ↦ by
      have h := congrArg (fun A ↦ A 0 r.succ)
        (multiBreatherUnscaledMatMC_def k φ ξ₀ c x₀ (conj z) t)
      simpa only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using h
    have hM'j0 : M' j.succ 0 = M j.succ 0 := by
      rw [hMj0 j]
      have h := congrArg (fun A ↦ A j.succ 0) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)
      simpa only [Matrix.of_apply, Fin.cases_succ, Fin.cases_zero] using h
    have hM'0m : M' 0 m.succ = M 0 m.succ := by
      rw [hM0m m]
      have h := congrArg (fun A ↦ A 0 m.succ) (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)
      simpa only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ] using h
    rw [hM'j0, hM'0m, hMj0 j, hM0m m, hMj0 m, hM0m j]
    have ha_j := Complex.ofReal_ne_zero.mpr (k_add_c0_sub_ne_zero hk hc_gap j)
    have hb_j := Complex.ofReal_ne_zero.mpr (k_add_c_sub_c0_ne_zero hk hc_gap j)
    have ha_m := Complex.ofReal_ne_zero.mpr (k_add_c0_sub_ne_zero hk hc_gap m)
    have hb_m := Complex.ofReal_ne_zero.mpr (k_add_c_sub_c0_ne_zero hk hc_gap m)
    by_cases hjm : j = m
    · subst hjm
      rw [show ∀ q : ℂ, (lam j)⁻¹ * q * lam j = q from fun q ↦ by
        rw [mul_comm _ q, mul_assoc, inv_mul_cancel₀ (hlam_ne j), mul_one]]
      have hMjj : M j.succ j.succ = -I * twCoordC (c j) (x₀ j) (conj z) t -
          ((c j)⁻¹ : ℝ) - (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) := by
        have h := congrArg (fun A ↦ A j.succ j.succ)
          (multiBreatherUnscaledMatMC_def k φ ξ₀ c x₀ (conj z) t)
        simpa only [Matrix.of_apply, Fin.cases_succ, ↓reduceIte] using h
      have hM'jj : M' j.succ j.succ = -I * twCoordC (c j) (x₀ j) z t +
          ((c j)⁻¹ : ℝ) - (2 * k / ((c0 k φ - c j) ^ 2 - k ^ 2) : ℝ) := by
        have h := congrArg (fun A ↦ A j.succ j.succ)
          (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)
        simpa only [Matrix.of_apply, Fin.cases_succ, ↓reduceIte] using h
      have htw_conj : conj (twCoordC (c j) (x₀ j) (conj z) t) = twCoordC (c j) (x₀ j) z t := by
        simp [twCoordC_def, map_sub, map_mul, Complex.conj_ofReal]
      rw [hM'jj, hMjj, Complex.star_def]
      simp only [map_sub, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, htw_conj]
      have hgap_ne := Complex.ofReal_ne_zero.mpr (gap_sq_pos hk hc_gap j).ne'
      have hinv_conj : conj (M 0 0)⁻¹ = (k : ℂ) - (M' 0 0)⁻¹ := eq_sub_of_add_eq' hinv_sum
      rw [hinv_conj]
      apply eq_neg_of_add_eq_zero_left
      push_cast at ha_j hb_j hgap_ne ⊢
      field_simp [ha_j, hb_j, hgap_ne, hM'00_ne]
      ring
    · have hmj : m ≠ j := Ne.symm hjm
      have hM'jm : M' j.succ m.succ = ((2 / (c j - c m) : ℝ) : ℂ) := by
        have h := congrArg (fun A ↦ A j.succ m.succ)
          (multiBreatherUnscaledMatM'C_def k φ ξ₀ c x₀ z t)
        simpa only [Matrix.of_apply, Fin.cases_succ, hjm, ↓reduceIte] using h
      have hMmj : M m.succ j.succ = ((2 / (c m - c j) : ℝ) : ℂ) := by
        have h := congrArg (fun A ↦ A m.succ j.succ)
          (multiBreatherUnscaledMatMC_def k φ ξ₀ c x₀ (conj z) t)
        simpa only [Matrix.of_apply, Fin.cases_succ, hmj, ↓reduceIte] using h
      rw [hM'jm, hMmj]
      dsimp only [lam]
      have hcmj := Complex.ofReal_ne_zero.mpr (c_sub_ne_zero hc_inj hjm)
      have hcmj' := Complex.ofReal_ne_zero.mpr (c_sub_ne_zero hc_inj hmj)
      rw [Complex.star_def]
      simp only [map_sub, map_mul, Complex.conj_ofReal]
      apply eq_neg_of_add_eq_zero_left
      push_cast at ha_j hb_j ha_m hb_m hcmj hcmj' ⊢
      have h_alg : ∀ (p q : ℂ), p + q = (k : ℂ) →
          ((k : ℂ) + c0 k φ - c j)⁻¹ * ((k : ℂ) + c j - c0 k φ) *
            ((2 : ℂ) / ((c j : ℂ) - c m) -
              (2 : ℂ) / ((k : ℂ) + c j - c0 k φ) * p * ((2 : ℂ) / ((k : ℂ) + c0 k φ - c m))) *
            (((k : ℂ) + c0 k φ - c m) / ((k : ℂ) + c m - c0 k φ)) +
            ((2 : ℂ) / ((c m : ℂ) - c j) -
              (2 : ℂ) / ((k : ℂ) + c m - c0 k φ) * q * ((2 : ℂ) / ((k : ℂ) + c0 k φ - c j))) =
            0 := fun p q hpq ↦ by
        have hq : q = (k : ℂ) - p := eq_sub_of_add_eq' hpq
        rw [hq]
        field_simp [ha_j, hb_j, ha_m, hb_m, hcmj, hcmj']
        ring
      have h_main := h_alg (M' 0 0)⁻¹ (conj (M 0 0)⁻¹) hinv_sum
      simpa only [div_eq_mul_inv, mul_inv, inv_inv] using h_main
  have hdet_S' : S'.det = (-1 : ℂ) ^ N * conj S.det := by
    have hdet_conj : (Matrix.diagonal (fun j ↦ (lam j)⁻¹) * S' * Matrix.diagonal lam).det =
        S'.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      have hprod : (∏ j : Fin N, (lam j)⁻¹) * (∏ j : Fin N, lam j) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun j _ ↦ inv_mul_cancel₀ (hlam_ne j)
      linear_combination S'.det * hprod
    rw [← hdet_conj, hS_rel, Matrix.det_neg, Fintype.card_fin, Matrix.det_conjTranspose]; rfl
  change (k : ℂ) * (∏ j, (c j : ℂ)) * (M' 0 0 * S'.det) =
    (-1 : ℂ) ^ N * w' * conj ((k : ℂ) * (∏ j, (c j : ℂ)) * (M 0 0 * S.det))
  rw [h00_rel, hdet_S']; simp only [map_mul, map_prod, Complex.conj_ofReal]; ring

/-- Conjugation symmetry: for all $(x, t) \in \mathbb{R} \times \mathbb{R}$,
$\det F'(x, t) = (-1)^N e^{i k \xi - \phi} \overline{\det F(x, t)}$. -/
theorem multiBreatherF'_eq_conj {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c) (x t : ℝ) :
    multiBreatherF' k φ ξ₀ c x₀ x t =
      (-1 : ℂ) ^ N *
        Complex.exp (I * (k : ℂ) * (twCoord (c0 k φ) ξ₀ x t : ℂ) - (φ : ℂ)) *
        conj (multiBreatherF k φ ξ₀ c x₀ x t) := by
  simpa [multiBreatherF_def, multiBreatherMatF_def, multiBreatherF'_def, multiBreatherMatF'_def,
    ← multiBreatherFC_def, ← multiBreatherF'C_def, twCoordC_ofReal] using
    multiBreatherF'C_eq_conj_FC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj (z := (x : ℂ)) (by simp) t

/-- Lower-half-plane conjugation symmetry for `multiBreatherFC` via `multiBreatherF'C`. -/
theorem multiBreatherFC_eq_conj_F'C {N : ℕ} {k φ : ℝ} (ξ₀ : ℝ) {c : Fin N → ℝ}
    (x₀ : Fin N → ℝ) (hk : 0 < k) (hφ : 0 < φ) (hc_pos : ∀ j, 0 < c j)
    (hc_gap : ∀ j, k < |c j - c0 k φ|) (hc_inj : Function.Injective c)
    {z : ℂ} (hz : z.im ≤ 0) (t : ℝ) :
    multiBreatherFC k φ ξ₀ c x₀ z t =
      (-1 : ℂ) ^ N *
        Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
        conj (multiBreatherF'C k φ ξ₀ c x₀ (conj z) t) := by
  have hz' : 0 ≤ (conj z).im := by simpa using neg_nonneg.mpr hz
  have h := congrArg conj (multiBreatherF'C_eq_conj_FC ξ₀ x₀ hk hφ hc_pos hc_gap hc_inj hz' t)
  simp only [map_mul, map_pow, map_neg, map_one, starRingEnd_self_apply] at h
  have hexp : conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t - (φ : ℂ))) =
      Complex.exp (-I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) := by
    rw [← Complex.exp_conj]; congr 1
    simp [twCoordC_def, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have heq : Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
      conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t - (φ : ℂ))) = 1 := by
    rw [hexp, ← Complex.exp_add]
    have h0 : I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ) +
        (-I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t - (φ : ℂ)) = 0 := by ring
    rw [h0, Complex.exp_zero]
  have hsign : (-1 : ℂ) ^ N * (-1 : ℂ) ^ N = 1 := by
    rw [← mul_pow]; simp
  have hlhs : (-1 : ℂ) ^ N * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
      conj (multiBreatherF'C k φ ξ₀ c x₀ (conj z) t) =
      multiBreatherFC k φ ξ₀ c x₀ z t := by
    rw [h]
    calc (-1 : ℂ) ^ N * Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
          ((-1 : ℂ) ^ N *
            conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t - (φ : ℂ))) *
            multiBreatherFC k φ ξ₀ c x₀ z t)
        = ((-1 : ℂ) ^ N * (-1 : ℂ) ^ N) *
            (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ)) *
              conj (Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ (conj z) t - (φ : ℂ)))) *
            multiBreatherFC k φ ξ₀ c x₀ z t := by ring
      _ = multiBreatherFC k φ ξ₀ c x₀ z t := by rw [hsign, heq, one_mul, one_mul]
  exact hlhs.symm

end Papers.arxiv_2312_10268

end
