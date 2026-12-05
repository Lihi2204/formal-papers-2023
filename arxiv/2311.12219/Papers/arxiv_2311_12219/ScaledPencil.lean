/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.Subpencil
public import Mathlib.Data.Sigma.Basic

/-!
# Scaled Matrix Pencil, Three-Block Permutations, and Deflated Block Structure

This module formalizes the Lidskii--Moro--Burke--Overton--Xu scaling transformations `L(z)` and
`R(z)` (`(\ref{deflr})`), the scaled polynomial pencil `\mu U(z) - V(z)` (`(\ref{abuv})`), the
three-block index carrier `HatIdx s \rho` with row/column permutations `\Pi_L, \Pi_R`, the
elimination matrix `G` (`(\ref{defg})`), the three-block deflated pencil `\mu \wh U(z) - \wh V(z)`
(`(\ref{whuv})` and `(\ref{uvuv})`), analyticity, and the nine block projections for Hongguo Xu's
*Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Sections 2–3).

## Main declarations

* `Papers.arxiv_2311_12219.expScaleL`, `Papers.arxiv_2311_12219.expScaleR`,
  `Papers.arxiv_2311_12219.scaledExpB`, `Papers.arxiv_2311_12219.jordanScaleL`,
  `Papers.arxiv_2311_12219.jordanScaleR`, `Papers.arxiv_2311_12219.scaledU`,
  `Papers.arxiv_2311_12219.scaledV`,
  `Papers.arxiv_2311_12219.jordanScaleL_mul_pencil_mul_jordanScaleR`:
  diagonal scaling matrices `L(z), R(z)` and exact polynomial pencil identity `(\ref{abuv})`.
* `Papers.arxiv_2311_12219.HatIdx1`, `Papers.arxiv_2311_12219.HatIdx2`,
  `Papers.arxiv_2311_12219.HatIdx3`, `Papers.arxiv_2311_12219.HatIdx`,
  `Papers.arxiv_2311_12219.hatPermL`, `Papers.arxiv_2311_12219.hatPermR`,
  `Papers.arxiv_2311_12219.hatG`, `Papers.arxiv_2311_12219.det_hatG`:
  three-block index splitting, permutations `\Pi_L, \Pi_R`, and elimination shear `G`.
* `Papers.arxiv_2311_12219.hatPencilU`, `Papers.arxiv_2311_12219.hatPencilV`,
  `Papers.arxiv_2311_12219.pencilCharPoly_hatPencil_eq`,
  `Papers.arxiv_2311_12219.hatBlock11`–`Papers.arxiv_2311_12219.hatBlock33`,
  `Papers.arxiv_2311_12219.hatMatrix_eq_fromBlocks`,
  `Papers.arxiv_2311_12219.analyticAt_hatBlocks`:
  three-block transformed pencil `\mu \wh U(z) - \wh V(z)`, characteristic polynomial identity,
  and analyticity of all nine block projections.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{deflr})`–`(\ref{abuv})` (`lines 505-645`): `jordanScaleL`, `jordanScaleR`, `scaledU`,
  `scaledV`, `jordanScaleL_mul_pencil_mul_jordanScaleR`.
* `(\ref{defg})`–`(\ref{whuv})` (`lines 650-760`): `HatIdx`, `hatPermL`, `hatPermR`, `hatG`,
  `hatPencilU`, `hatPencilV`, `pencilCharPoly_hatPencil_eq`, `hatBlock11`–`hatBlock33`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial
open scoped Matrix Matrix.Norms.Elementwise

/-! ### 1. Diagonal scaling matrices `L(z), R(z)` and polynomial pencil `U(z), V(z)` -/

section DiagonalScaling

/-- Left scaling exponent `-expScaleL ρ i l` of `z` in `L_i(z)` (`lines 507-510`). -/
def expScaleL {k : ℕ} (ρ i : Fin k) (l : Fin (i.1 + 1)) : ℕ :=
  if l.1 < i.1 - ρ.1 then 0 else l.1 - (i.1 - ρ.1) + 1

/-- Definitional unfolding of `expScaleL`. -/
theorem expScaleL_def {k : ℕ} (ρ i : Fin k) (l : Fin (i.1 + 1)) :
    expScaleL ρ i l = if l.1 < i.1 - ρ.1 then 0 else l.1 - (i.1 - ρ.1) + 1 := by rfl

/-- Right scaling exponent `expScaleR ρ j m` of `z` in `R_j(z)` (`lines 514-518`). -/
def expScaleR {k : ℕ} (ρ j : Fin k) (m : Fin (j.1 + 1)) : ℕ :=
  m.1 - (j.1 - ρ.1)

/-- Definitional unfolding of `expScaleR`. -/
theorem expScaleR_def {k : ℕ} (ρ j : Fin k) (m : Fin (j.1 + 1)) :
    expScaleR ρ j m = m.1 - (j.1 - ρ.1) := by rfl

/-- `expScaleL ρ i l ≤ ρ.1 + 1` for every subblock `l`. -/
theorem expScaleL_le_succ {k : ℕ} (ρ i : Fin k) (l : Fin (i.1 + 1)) :
    expScaleL ρ i l ≤ ρ.1 + 1 := by
  rw [expScaleL_def]
  have hl : l.1 ≤ i.1 := Nat.lt_succ_iff.mp l.isLt
  split_ifs <;> omega

/-- `expScaleL ρ i l = ρ.1 + 1` if and only if `ρ ≤ i` and `l = Fin.last i.1`. -/
theorem expScaleL_eq_succ_iff {k : ℕ} (ρ i : Fin k) (l : Fin (i.1 + 1)) :
    expScaleL ρ i l = ρ.1 + 1 ↔ ρ ≤ i ∧ l = Fin.last i.1 := by
  rw [expScaleL_def, Fin.ext_iff, Fin.val_last]
  have hl : l.1 ≤ i.1 := Nat.lt_succ_iff.mp l.isLt
  have hle : ρ ≤ i ↔ ρ.1 ≤ i.1 := Iff.rfl
  rw [hle]
  by_cases hlt : l.1 < i.1 - ρ.1
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h; exact absurd h.symm (Nat.zero_ne_add_one ρ.1).symm
    · rintro ⟨hρ, hl_eq⟩
      have hsub : i.1 - ρ.1 ≤ i.1 := Nat.sub_le i.1 ρ.1
      omega
  · simp only [hlt, ↓reduceIte]
    constructor
    · intro h
      have h1 : l.1 - (i.1 - ρ.1) = ρ.1 := Nat.succ_inj.mp h
      have h2 : i.1 - ρ.1 ≤ l.1 := Nat.le_of_not_lt hlt
      exact ⟨by omega, by omega⟩
    · rintro ⟨hρ, hl_eq⟩
      have h2 : i.1 - ρ.1 ≤ l.1 := Nat.le_of_not_lt hlt
      omega

/-- `expScaleR ρ j m = 0` if and only if `m.1 ≤ j.1 - ρ.1`. -/
theorem expScaleR_eq_zero_iff {k : ℕ} (ρ j : Fin k) (m : Fin (j.1 + 1)) :
    expScaleR ρ j m = 0 ↔ m.1 ≤ j.1 - ρ.1 := by
  rw [expScaleR_def]
  omega

/-- Exponent of `z` on the `(i, l), (j, m)` subblock of `L_i (z^(ρ+1) B_{ij}) R_j`. -/
def scaledExpB {k : ℕ} (ρ i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) : ℕ :=
  (ρ.1 + 1 - expScaleL ρ i l) + expScaleR ρ j m

/-- Definitional unfolding of `scaledExpB`. -/
theorem scaledExpB_def {k : ℕ} (ρ i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    scaledExpB ρ i j l m = (ρ.1 + 1 - expScaleL ρ i l) + expScaleR ρ j m := by rfl

/-- `scaledExpB ρ i j l m = 0` iff `ρ ≤ i`, `l = Fin.last i.1`, and `m.1 ≤ j.1 - ρ.1`. -/
theorem scaledExpB_eq_zero_iff {k : ℕ} (ρ i j : Fin k) (l : Fin (i.1 + 1)) (m : Fin (j.1 + 1)) :
    scaledExpB ρ i j l m = 0 ↔ (ρ ≤ i ∧ l = Fin.last i.1) ∧ m.1 ≤ j.1 - ρ.1 := by
  have hle := expScaleL_le_succ ρ i l
  rw [scaledExpB_def, Nat.add_eq_zero_iff, Nat.sub_eq_zero_iff_le]
  rw [show ρ.1 + 1 ≤ expScaleL ρ i l ↔ expScaleL ρ i l = ρ.1 + 1 by omega]
  rw [expScaleL_eq_succ_iff, expScaleR_eq_zero_iff]

/-- Left diagonal scaling matrix `L(z)` (`(\ref{deflr})`). -/
noncomputable def jordanScaleL {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  Matrix.diagonal fun p ↦ z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ))

/-- Definitional unfolding of `jordanScaleL`. -/
theorem jordanScaleL_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    jordanScaleL s ρ z = Matrix.diagonal fun p ↦ z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) := by rfl

/-- Entrywise formula for `jordanScaleL`. -/
@[simp, grind =]
theorem jordanScaleL_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) (p q : JordanIdx s) :
    jordanScaleL s ρ z p q =
      if p = q then z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) else 0 := by
  rw [jordanScaleL_def, Matrix.diagonal_apply]

/-- Right diagonal scaling matrix `R(z)` (`(\ref{deflr})`). -/
def jordanScaleR {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  Matrix.diagonal fun q ↦ z ^ expScaleR ρ q.1 q.2.1

/-- Definitional unfolding of `jordanScaleR`. -/
theorem jordanScaleR_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    jordanScaleR s ρ z = Matrix.diagonal fun q ↦ z ^ expScaleR ρ q.1 q.2.1 := by rfl

/-- Entrywise formula for `jordanScaleR`. -/
@[simp, grind =]
theorem jordanScaleR_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) (p q : JordanIdx s) :
    jordanScaleR s ρ z p q = if p = q then z ^ expScaleR ρ p.1 p.2.1 else 0 := by
  rw [jordanScaleR_def, Matrix.diagonal_apply]

/-- `jordanScaleL s ρ z` is invertible whenever `z ≠ 0`. -/
theorem isUnit_jordanScaleL {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (jordanScaleL s ρ z) := by
  rw [isUnit_iff_isUnit_det, jordanScaleL_def, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ zpow_ne_zero _ hz

/-- `jordanScaleR s ρ z` is invertible whenever `z ≠ 0`. -/
theorem isUnit_jordanScaleR {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (jordanScaleR s ρ z) := by
  rw [isUnit_iff_isUnit_det, jordanScaleR_def, det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun q _ ↦ pow_ne_zero _ hz

/-- `jordanScaleR s ρ` is analytic everywhere on `ℂ`. -/
theorem analyticAt_jordanScaleR {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z₀ : ℂ) :
    AnalyticAt ℂ (jordanScaleR s ρ) z₀ := by
  rw [analyticAt_iff]
  intro p q
  simp only [jordanScaleR_apply]
  split_ifs <;> fun_prop

/-- Scaled pencil matrix `U(z) = U + z E_U` (`(\ref{abuv})`). -/
def scaledU {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  Matrix.diagonal fun p ↦ if p.2.1.1 < p.1.1 - ρ.1 then z else 1

/-- Definitional unfolding of `scaledU`. -/
theorem scaledU_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) :
    scaledU s ρ z = Matrix.diagonal fun p ↦ if p.2.1.1 < p.1.1 - ρ.1 then z else 1 := by rfl

/-- Entrywise formula for `scaledU`. -/
@[simp, grind =]
theorem scaledU_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z : ℂ) (p q : JordanIdx s) :
    scaledU s ρ z p q = if p = q then (if p.2.1.1 < p.1.1 - ρ.1 then z else 1) else 0 := by
  rw [scaledU_def, Matrix.diagonal_apply]

/-- Scaled pencil matrix `V(z) = V + E_V(z)` for a holomorphic matrix family `M` (`(\ref{abuv})`).
-/
def scaledV {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) :
    Matrix (JordanIdx s) (JordanIdx s) ℂ :=
  Matrix.of fun p q ↦ jordanNilp s p q + z ^ scaledExpB ρ p.1 q.1 p.2.1 q.2.1 * M z p q

/-- Definitional unfolding of `scaledV`. -/
theorem scaledV_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) :
    scaledV s ρ M z =
      Matrix.of fun p q ↦
        jordanNilp s p q + z ^ scaledExpB ρ p.1 q.1 p.2.1 q.2.1 * M z p q := by rfl

/-- Entrywise formula for `scaledV`. -/
@[simp, grind =]
theorem scaledV_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) (p q : JordanIdx s) :
    scaledV s ρ M z p q =
      jordanNilp s p q + z ^ scaledExpB ρ p.1 q.1 p.2.1 q.2.1 * M z p q := by rfl

/-- `scaledU s ρ` is analytic at every `z₀ : ℂ`. -/
theorem analyticAt_scaledU {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (z₀ : ℂ) :
    AnalyticAt ℂ (scaledU s ρ) z₀ := by
  rw [analyticAt_iff]
  intro p q
  simp only [scaledU_apply]
  split_ifs <;> fun_prop

/-- `scaledV s ρ M` is analytic at `z₀` whenever `M` is analytic at `z₀`. -/
theorem analyticAt_scaledV {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ} {z₀ : ℂ} (hM : AnalyticAt ℂ M z₀) :
    AnalyticAt ℂ (scaledV s ρ M) z₀ := by
  rw [analyticAt_iff]
  intro p q
  simp only [scaledV_apply]
  have hMp := analyticAt_iff.mp hM p q
  fun_prop

/-- Fundamental scaling identity `(\ref{abuv})`: for `z ≠ 0`,
`L(z) (z μ I - (N + z^{ρ+1} M(z))) R(z) = μ U(z) - V(z)`. -/
theorem jordanScaleL_mul_pencil_mul_jordanScaleR {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) {z : ℂ} (hz : z ≠ 0) (μ : ℂ) :
    jordanScaleL s ρ z * (z • μ • (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ) -
        (jordanNilp s + z ^ (ρ.1 + 1) • M z)) * jordanScaleR s ρ z =
      μ • scaledU s ρ z - scaledV s ρ M z := by
  ext p q
  rw [jordanScaleL_def, jordanScaleR_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    scaledU_apply, scaledV_apply, smul_eq_mul]
  have hU_diag : ∀ r : JordanIdx s,
      z ^ (-(expScaleL ρ r.1 r.2.1 : ℤ)) * (z * μ) * z ^ expScaleR ρ r.1 r.2.1 =
        μ * (if r.2.1.1 < r.1.1 - ρ.1 then z else 1) := by
    intro r
    rw [expScaleL_def, expScaleR_def]
    have hr_le : r.2.1.1 ≤ r.1.1 := Nat.lt_succ_iff.mp r.2.1.isLt
    split_ifs with hlt
    · have hr0 : r.2.1.1 - (r.1.1 - ρ.1) = 0 := by omega
      simp [hr0, mul_comm]
    · have hexp : -(↑(r.2.1.1 - (r.1.1 - ρ.1) + 1) : ℤ) + 1 +
          (↑(r.2.1.1 - (r.1.1 - ρ.1)) : ℤ) = 0 := by omega
      calc
        z ^ (-(↑(r.2.1.1 - (r.1.1 - ρ.1) + 1) : ℤ)) * (z * μ) *
            z ^ (r.2.1.1 - (r.1.1 - ρ.1))
          = μ * (z ^ (-(↑(r.2.1.1 - (r.1.1 - ρ.1) + 1) : ℤ)) * z ^ (1 : ℤ) *
              z ^ (↑(r.2.1.1 - (r.1.1 - ρ.1)) : ℤ)) := by
            rw [zpow_one, zpow_natCast]; ring
        _ = μ * z ^ (-(↑(r.2.1.1 - (r.1.1 - ρ.1) + 1) : ℤ) + 1 +
              (↑(r.2.1.1 - (r.1.1 - ρ.1)) : ℤ)) := by
            rw [← zpow_add₀ hz, ← zpow_add₀ hz]
        _ = μ * 1 := by rw [hexp, zpow_zero]
  have hN_ent :
      z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) * jordanNilp s p q *
          z ^ expScaleR ρ q.1 q.2.1 = jordanNilp s p q := by
    rw [jordanNilp_apply]
    split_ifs with hcond
    · obtain ⟨hj, hl, _⟩ := hcond
      have hjv : p.1.1 = q.1.1 := congrArg Fin.val hj
      rw [expScaleL_def, expScaleR_def, show q.1.1 - ρ.1 = p.1.1 - ρ.1 from by rw [hjv]]
      split_ifs with hlt
      · have hq0 : q.2.1.1 - (p.1.1 - ρ.1) = 0 := by omega
        simp [hq0]
      · have hexp : -(↑(p.2.1.1 - (p.1.1 - ρ.1) + 1) : ℤ) +
            (↑(q.2.1.1 - (p.1.1 - ρ.1)) : ℤ) = 0 := by omega
        calc
          z ^ (-(↑(p.2.1.1 - (p.1.1 - ρ.1) + 1) : ℤ)) * 1 *
              z ^ (q.2.1.1 - (p.1.1 - ρ.1))
            = z ^ (-(↑(p.2.1.1 - (p.1.1 - ρ.1) + 1) : ℤ)) *
                z ^ (↑(q.2.1.1 - (p.1.1 - ρ.1)) : ℤ) := by
              rw [mul_one, zpow_natCast]
          _ = z ^ (-(↑(p.2.1.1 - (p.1.1 - ρ.1) + 1) : ℤ) +
                (↑(q.2.1.1 - (p.1.1 - ρ.1)) : ℤ)) := (zpow_add₀ hz _ _).symm
          _ = 1 := by rw [hexp, zpow_zero]
    · simp
  have hM_ent :
      z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) * (z ^ (ρ.1 + 1) * M z p q) *
          z ^ expScaleR ρ q.1 q.2.1 =
        z ^ scaledExpB ρ p.1 q.1 p.2.1 q.2.1 * M z p q := by
    have hle := expScaleL_le_succ ρ p.1 p.2.1
    have hexp : -(expScaleL ρ p.1 p.2.1 : ℤ) + (↑(ρ.1 + 1) : ℤ) +
        (expScaleR ρ q.1 q.2.1 : ℤ) = (scaledExpB ρ p.1 q.1 p.2.1 q.2.1 : ℤ) := by
      rw [scaledExpB_def]; omega
    calc
      z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) * (z ^ (ρ.1 + 1) * M z p q) *
          z ^ expScaleR ρ q.1 q.2.1
        = (z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ)) * z ^ (↑(ρ.1 + 1) : ℤ) *
            z ^ (↑(expScaleR ρ q.1 q.2.1) : ℤ)) * M z p q := by
          simp only [zpow_natCast]; ring
      _ = z ^ (-(expScaleL ρ p.1 p.2.1 : ℤ) + (↑(ρ.1 + 1) : ℤ) +
            (expScaleR ρ q.1 q.2.1 : ℤ)) * M z p q := by
          rw [← zpow_add₀ hz, ← zpow_add₀ hz]
      _ = z ^ scaledExpB ρ p.1 q.1 p.2.1 q.2.1 * M z p q := by
          rw [hexp, zpow_natCast]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, mul_one, mul_sub, sub_mul, mul_add, add_mul]
    rw [hU_diag p, hN_ent, hM_ent]
  · simp only [hpq, ↓reduceIte, mul_zero, zero_sub]
    rw [mul_neg, neg_mul, mul_add, add_mul, hN_ent, hM_ent]

end DiagonalScaling

/-! ### 2. Three-block index types, permutations `\Pi_L, \Pi_R`, and elimination `G` -/

section ThreeBlockIndices

/-- Block-1 index type (`j < ρ`) of `V_{11} = diag(N_1, ..., N_{ρ-1})`. -/
structure HatIdx1 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type where
  /-- Jordan block index `j < ρ`. -/
  blk : { j : Fin k // j < ρ }
  /-- Subblock index within the `(blk.1.1 + 1)`-sized Jordan block. -/
  sub : Fin (blk.1.1 + 1)
  /-- Multiplicity copy index within `Fin (s blk.1)`. -/
  rep : Fin (s blk.1)

/-- Definitional equivalence between `HatIdx1 s ρ` and its dependent sigma-product representation.
-/
@[expose] def hatIdx1Equiv {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    HatIdx1 s ρ ≃ (j : { j : Fin k // j < ρ }) × Fin (j.1.1 + 1) × Fin (s j.1) where
  toFun p := ⟨p.blk, p.sub, p.rep⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqHatIdx1 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    DecidableEq (HatIdx1 s ρ) :=
  Equiv.decidableEq (hatIdx1Equiv s ρ)

instance instFintypeHatIdx1 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Fintype (HatIdx1 s ρ) :=
  Fintype.ofEquiv _ (hatIdx1Equiv s ρ).symm

/-- Block-2 index type (`j = ρ`) of `\Theta_\rho`. -/
@[ext]
structure HatIdx2 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type where
  /-- Subblock index within the `(ρ.1 + 1)`-sized Jordan block. -/
  sub : Fin (ρ.1 + 1)
  /-- Multiplicity copy index within `Fin (s ρ)`. -/
  rep : Fin (s ρ)

/-- Definitional equivalence between `HatIdx2 s ρ` and `Fin (ρ.1 + 1) × Fin (s ρ)`. -/
@[expose] def hatIdx2Equiv {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    HatIdx2 s ρ ≃ Fin (ρ.1 + 1) × Fin (s ρ) where
  toFun p := ⟨p.sub, p.rep⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqHatIdx2 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    DecidableEq (HatIdx2 s ρ) :=
  Equiv.decidableEq (hatIdx2Equiv s ρ)

instance instFintypeHatIdx2 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Fintype (HatIdx2 s ρ) :=
  Fintype.ofEquiv _ (hatIdx2Equiv s ρ).symm

/-- Bottom-subblock index type of `HatIdx3` carrying subblock rows `0 .. i.1 - 1` (left) and
subblock columns `1 .. j.1` (right) for `i, j > ρ`. -/
structure HatIdx3Bot {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type where
  /-- Jordan block index `ρ < i`. -/
  blk : { i : Fin k // ρ < i }
  /-- Reduced subblock index inside `Fin blk.1.1`. -/
  sub : Fin blk.1.1
  /-- Multiplicity copy index within `Fin (s blk.1)`. -/
  rep : Fin (s blk.1)

/-- Definitional equivalence between `HatIdx3Bot s ρ` and its dependent sigma-product
representation. -/
@[expose] def hatIdx3BotEquiv {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    HatIdx3Bot s ρ ≃ (i : { i : Fin k // ρ < i }) × Fin i.1.1 × Fin (s i.1) where
  toFun p := ⟨p.blk, p.sub, p.rep⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqHatIdx3Bot {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    DecidableEq (HatIdx3Bot s ρ) :=
  Equiv.decidableEq (hatIdx3BotEquiv s ρ)

instance instFintypeHatIdx3Bot {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    Fintype (HatIdx3Bot s ρ) :=
  Fintype.ofEquiv _ (hatIdx3BotEquiv s ρ).symm

/-- Block-3 index type (`TailSuccTopIdx s ρ ⊕ HatIdx3Bot s ρ`) for `U_{33}` and `V_{33}`. -/
abbrev HatIdx3 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type :=
  TailSuccTopIdx s ρ ⊕ HatIdx3Bot s ρ

/-- Full three-block index type `HatIdx1 ⊕ HatIdx2 ⊕ HatIdx3`. -/
abbrev HatIdx {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Type :=
  HatIdx1 s ρ ⊕ HatIdx2 s ρ ⊕ HatIdx3 s ρ

/-- Left block-row permutation equivalence `\Pi_L : HatIdx s ρ ≃ JordanIdx s` (`lines 650-653`). -/
@[expose] def hatPermL {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : HatIdx s ρ ≃ JordanIdx s where
  toFun
    | .inl ⟨j, l, u⟩ => ⟨j.1, l, u⟩
    | .inr (.inl ⟨l, u⟩) => ⟨ρ, l, u⟩
    | .inr (.inr (.inl ⟨i, u⟩)) => ⟨i.1, Fin.last i.1.1, u⟩
    | .inr (.inr (.inr ⟨i, l, u⟩)) => ⟨i.1, Fin.castSucc l, u⟩
  invFun p :=
    if hlt : p.1 < ρ then .inl ⟨⟨p.1, hlt⟩, p.2.1, p.2.2⟩
    else if heq : p.1 = ρ then
      .inr (.inl ⟨p.2.1.cast (congrArg (· + 1) (congrArg Fin.val heq)),
        p.2.2.cast (congrArg s heq)⟩)
    else
      have hgt : ρ < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      if hlast : p.2.1.1 = p.1.1 then
        .inr (.inr (.inl ⟨⟨p.1, hgt⟩, p.2.2⟩))
      else
        .inr (.inr (.inr ⟨⟨p.1, hgt⟩,
          ⟨p.2.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.1.isLt) hlast⟩, p.2.2⟩))
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, l, u⟩ | ⟨l, u⟩ | ⟨⟨i, hi⟩, u⟩ | ⟨⟨i, hi⟩, l, u⟩
    · simp [hj]
    · simp
    · have hn : ¬ i < ρ := not_lt.mpr hi.le
      have hne : i ≠ ρ := hi.ne'
      simp [hn, hne]
    · have hn : ¬ i < ρ := not_lt.mpr hi.le
      have hne : i ≠ ρ := hi.ne'
      have hl : l.1 ≠ i.1 := l.isLt.ne
      simp [hn, hne, hl]
  right_inv p := by
    rcases p with ⟨j, l, u⟩
    by_cases hlt : j < ρ
    · simp [hlt]
    · by_cases heq : j = ρ
      · subst heq; simp
      · simp only [hlt, ↓reduceDIte, heq]
        split_ifs with hlast
        · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hlast.symm) rfl))
        · rfl

/-- Right block-col permutation equivalence `\Pi_R : HatIdx s ρ ≃ JordanIdx s` (`lines 653-657`). -/
@[expose] def hatPermR {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : HatIdx s ρ ≃ JordanIdx s where
  toFun
    | .inl ⟨j, l, u⟩ => ⟨j.1, l, u⟩
    | .inr (.inl ⟨l, u⟩) => ⟨ρ, l, u⟩
    | .inr (.inr (.inl ⟨j, u⟩)) => ⟨j.1, 0, u⟩
    | .inr (.inr (.inr ⟨j, m, u⟩)) => ⟨j.1, m.succ, u⟩
  invFun p :=
    if hlt : p.1 < ρ then .inl ⟨⟨p.1, hlt⟩, p.2.1, p.2.2⟩
    else if heq : p.1 = ρ then
      .inr (.inl ⟨p.2.1.cast (congrArg (· + 1) (congrArg Fin.val heq)),
        p.2.2.cast (congrArg s heq)⟩)
    else
      have hgt : ρ < p.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      if hm0 : p.2.1.1 = 0 then
        .inr (.inr (.inl ⟨⟨p.1, hgt⟩, p.2.2⟩))
      else
        .inr (.inr (.inr ⟨⟨p.1, hgt⟩,
          ⟨p.2.1.1 - 1,
            Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hm0) Nat.one_pos)
              (Nat.lt_succ_iff.mp p.2.1.isLt)⟩,
          p.2.2⟩))
  left_inv x := by
    rcases x with ⟨⟨j, hj⟩, l, u⟩ | ⟨l, u⟩ | ⟨⟨j, hj⟩, u⟩ | ⟨⟨j, hj⟩, m, u⟩
    · simp [hj]
    · simp
    · have hn : ¬ j < ρ := not_lt.mpr hj.le
      have hne : j ≠ ρ := hj.ne'
      simp [hn, hne]
    · have hn : ¬ j < ρ := not_lt.mpr hj.le
      have hne : j ≠ ρ := hj.ne'
      simp [hn, hne]
  right_inv p := by
    rcases p with ⟨j, l, u⟩
    by_cases hlt : j < ρ
    · simp [hlt]
    · by_cases heq : j = ρ
      · subst heq; simp
      · simp only [hlt, ↓reduceDIte, heq]
        split_ifs with hm0
        · exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext hm0.symm) rfl))
        · refine Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext ?_) rfl))
          simp only [Fin.val_succ]; omega

@[simp, grind =]
theorem hatPermL_apply_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx1 s ρ) :
    hatPermL s ρ (.inl p) = ⟨p.blk.1, p.sub, p.rep⟩ := rfl

@[simp, grind =]
theorem hatPermL_apply_inr_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx2 s ρ) :
    hatPermL s ρ (.inr (.inl p)) = ⟨ρ, p.sub, p.rep⟩ := rfl

@[simp, grind =]
theorem hatPermL_apply_inr_inr_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (p : TailSuccTopIdx s ρ) :
    hatPermL s ρ (.inr (.inr (.inl p))) = ⟨p.1.1, Fin.last p.1.1.1, p.2⟩ := rfl

@[simp, grind =]
theorem hatPermL_apply_inr_inr_inr {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx3Bot s ρ) :
    hatPermL s ρ (.inr (.inr (.inr p))) = ⟨p.blk.1, Fin.castSucc p.sub, p.rep⟩ := rfl

@[simp, grind =]
theorem hatPermR_apply_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx1 s ρ) :
    hatPermR s ρ (.inl p) = ⟨p.blk.1, p.sub, p.rep⟩ := rfl

@[simp, grind =]
theorem hatPermR_apply_inr_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx2 s ρ) :
    hatPermR s ρ (.inr (.inl p)) = ⟨ρ, p.sub, p.rep⟩ := rfl

@[simp, grind =]
theorem hatPermR_apply_inr_inr_inl {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k)
    (p : TailSuccTopIdx s ρ) :
    hatPermR s ρ (.inr (.inr (.inl p))) = ⟨p.1.1, 0, p.2⟩ := rfl

@[simp, grind =]
theorem hatPermR_apply_inr_inr_inr {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p : HatIdx3Bot s ρ) :
    hatPermR s ρ (.inr (.inr (.inr p))) = ⟨p.blk.1, p.sub.succ, p.rep⟩ := rfl

/-- Block elimination matrix `G` (`(\ref{defg})`) on `HatIdx s ρ`. -/
noncomputable def hatG {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ :=
  Matrix.of fun p q ↦
    if p = q then 1
    else match p, q with
    | .inr (.inr (.inl ⟨i, u⟩)), .inl ⟨j, l, v⟩ =>
        if l.1 = 0 then jordanG Ξ Ξc D ρ j.1 ⟨i, u⟩ v else 0
    | .inr (.inr (.inl ⟨i, u⟩)), .inr (.inl ⟨l, v⟩) =>
        if l.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ v else 0
    | _, _ => 0

/-- Definitional unfolding of `hatG`. -/
theorem hatG_def {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatG Ξ Ξc D ρ = Matrix.of fun p q ↦
      if p = q then 1
      else match p, q with
      | .inr (.inr (.inl ⟨i, u⟩)), .inl ⟨j, l, v⟩ =>
          if l.1 = 0 then jordanG Ξ Ξc D ρ j.1 ⟨i, u⟩ v else 0
      | .inr (.inr (.inl ⟨i, u⟩)), .inr (.inl ⟨l, v⟩) =>
          if l.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ v else 0
      | _, _ => 0 := by rfl

/-- Entrywise formula for `hatG`. -/
@[simp, grind =]
theorem hatG_apply {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p q : HatIdx s ρ) :
    hatG Ξ Ξc D ρ p q =
      if p = q then 1
      else match p, q with
      | .inr (.inr (.inl ⟨i, u⟩)), .inl ⟨j, l, v⟩ =>
          if l.1 = 0 then jordanG Ξ Ξc D ρ j.1 ⟨i, u⟩ v else 0
      | .inr (.inr (.inl ⟨i, u⟩)), .inr (.inl ⟨l, v⟩) =>
          if l.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ v else 0
      | _, _ => 0 := by rfl

/-- `hatG Ξ Ξc D ρ` has determinant `1` and is always a unit. -/
theorem det_hatG {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : (hatG Ξ Ξc D ρ).det = 1 := by
  let e : (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ⊕ HatIdx3 s ρ ≃ HatIdx s ρ :=
    Equiv.sumAssoc _ _ _
  have hdet : (hatG Ξ Ξc D ρ).det = ((hatG Ξ Ξc D ρ).submatrix e e).det :=
    (det_submatrix_equiv_self e _).symm
  let C : Matrix (HatIdx3 s ρ) (HatIdx1 s ρ ⊕ HatIdx2 s ρ) ℂ :=
    Matrix.of fun i j ↦ hatG Ξ Ξc D ρ (.inr (.inr i)) (Sum.elim .inl (.inr ∘ .inl) j)
  have hblk : (hatG Ξ Ξc D ρ).submatrix e e = fromBlocks 1 0 C 1 := by
    ext (i | i) (j | j)
    · rcases i with i | i <;> rcases j with j | j <;> simp [e, Matrix.one_apply]
    · rcases i with i | i <;> rcases j with j | j <;> simp [e]
    · rcases j with j | j <;> simp [e, C]
    · rcases i with i | i <;> rcases j with j | j <;> simp [e, Matrix.one_apply]
  rw [hdet, hblk, det_fromBlocks_zero₁₂, det_one, det_one, mul_one]

/-- `hatG Ξ Ξc D ρ` is always invertible. -/
theorem isUnit_hatG {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    {k : ℕ} {s : Fin k → ℕ} (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : IsUnit (hatG Ξ Ξc D ρ) := by
  rw [isUnit_iff_isUnit_det, det_hatG]
  exact isUnit_one

end ThreeBlockIndices

/-! ### 3. Three-block deflated pencil `\mu \wh U(z) - \wh V(z)` and block slices -/

section DeflatedPencil

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Transformed pencil matrix `\wh U(z) = \Pi_L U(z) \Pi_R G` (`(\ref{uvuv})`). -/
noncomputable def hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ :=
  (scaledU s ρ z).submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ

/-- Definitional unfolding of `hatPencilU`. -/
theorem hatPencilU_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatPencilU Ξ Ξc D ρ z =
      (scaledU s ρ z).submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ := by rfl

/-- Transformed pencil matrix `\wh V(z) = \Pi_L V(z) \Pi_R G` (`(\ref{uvuv})`). -/
noncomputable def hatPencilV (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) :
    Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ :=
  (scaledV s ρ M z).submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ

/-- Definitional unfolding of `hatPencilV`. -/
theorem hatPencilV_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) :
    hatPencilV Ξ Ξc D ρ M z =
      (scaledV s ρ M z).submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ := by rfl

/-- Analyticity of `hatPencilU` at every `z₀ : ℂ`. -/
theorem analyticAt_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z₀ : ℂ) :
    AnalyticAt ℂ (hatPencilU Ξ Ξc D ρ) z₀ := by
  have hsub : AnalyticAt ℂ (fun z ↦
      (scaledU s ρ z).submatrix (hatPermL s ρ) (hatPermR s ρ)) z₀ := by
    rw [analyticAt_iff]
    intro p q
    exact analyticAt_iff.mp (analyticAt_scaledU s ρ z₀) (hatPermL s ρ p) (hatPermR s ρ q)
  exact analyticAt_fun_mul hsub analyticAt_const

/-- Analyticity of `hatPencilV` at `z₀` whenever `M` is analytic at `z₀`. -/
theorem analyticAt_hatPencilV (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) {M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ} {z₀ : ℂ}
    (hM : AnalyticAt ℂ M z₀) :
    AnalyticAt ℂ (hatPencilV Ξ Ξc D ρ M) z₀ := by
  have hsub : AnalyticAt ℂ (fun z ↦
      (scaledV s ρ M z).submatrix (hatPermL s ρ) (hatPermR s ρ)) z₀ := by
    rw [analyticAt_iff]
    intro p q
    exact analyticAt_iff.mp (analyticAt_scaledV s ρ hM) (hatPermL s ρ p) (hatPermR s ρ q)
  exact analyticAt_fun_mul hsub analyticAt_const

omit [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc] in
/-- Characteristic polynomial identity equating `pencilCharPoly (scaledU s ρ z) (scaledV s ρ M z)`
(up to nonzero sign) with `pencilCharPoly (hatPencilU Ξ Ξc D ρ z) (hatPencilV Ξ Ξc D ρ M z)`. -/
theorem pencilCharPoly_hatPencil_eq (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
    (M : ℂ → Matrix (JordanIdx s) (JordanIdx s) ℂ) (z : ℂ) :
    ∃ signDet : ℂ, signDet ≠ 0 ∧
      pencilCharPoly (hatPencilU Ξ Ξc D ρ z) (hatPencilV Ξ Ξc D ρ M z) =
        Polynomial.C signDet * pencilCharPoly (scaledU s ρ z) (scaledV s ρ M z) := by
  let P : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ :=
    (1 : Matrix (JordanIdx s) (JordanIdx s) ℂ).submatrix (hatPermL s ρ) (hatPermR s ρ)
  have hsub_mul : ∀ A : Matrix (JordanIdx s) (JordanIdx s) ℂ,
      A.submatrix (hatPermL s ρ) (hatPermR s ρ) =
        P * A.submatrix (hatPermR s ρ) (hatPermR s ρ) := by
    intro A
    ext i j
    simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((hatPermR s ρ).symm (hatPermL s ρ i))]
    · simp
    · intro x _ hx
      have hne : hatPermL s ρ i ≠ hatPermR s ρ x := fun h ↦
        hx ((Equiv.symm_apply_eq (hatPermR s ρ)).mpr h).symm
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let e : Equiv.Perm (HatIdx s ρ) := (hatPermL s ρ).trans (hatPermR s ρ).symm
  have hP_eq : P = (1 : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ).submatrix e id := by
    ext i j
    simp only [P, e, Matrix.submatrix_apply, Matrix.one_apply, id_eq, Equiv.trans_apply]
    by_cases hij : (hatPermR s ρ).symm (hatPermL s ρ i) = j
    · have hij' : hatPermL s ρ i = hatPermR s ρ j := (Equiv.symm_apply_eq (hatPermR s ρ)).mp hij
      simp [hij']
    · have hij' : hatPermL s ρ i ≠ hatPermR s ρ j :=
        fun h ↦ hij ((Equiv.symm_apply_eq (hatPermR s ρ)).mpr h)
      simp [hij, hij']
  have hP_det : P.det ≠ 0 := by
    rw [hP_eq, Matrix.det_permute e, det_one, mul_one]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hU_eq : hatPencilU Ξ Ξc D ρ z =
      P * (scaledU s ρ z).submatrix (hatPermR s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ := by
    rw [hatPencilU_def, hsub_mul (scaledU s ρ z)]
  have hV_eq : hatPencilV Ξ Ξc D ρ M z =
      P * (scaledV s ρ M z).submatrix (hatPermR s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ := by
    rw [hatPencilV_def, hsub_mul (scaledV s ρ M z)]
  refine ⟨P.det * (hatG Ξ Ξc D ρ).det, mul_ne_zero hP_det (by rw [det_hatG]; exact one_ne_zero), ?_⟩
  rw [hU_eq, hV_eq, pencilCharPoly_mul_left_right]
  congr 1
  simp only [pencilCharPoly_def]
  rw [← det_submatrix_equiv_self (hatPermR s ρ)]
  congr 1

end DeflatedPencil

section HatBlocks

variable {k : ℕ} {s : Fin k → ℕ} {ρ : Fin k}

/-- Slice `(1,1)` projection for `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock11 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx1 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inl i) (.inl j)

/-- `(1,2)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock12 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx1 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inl i) (.inr (.inl j))

/-- `(1,3)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock13 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx1 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inl i) (.inr (.inr j))

/-- `(2,1)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock21 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx2 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inl i)) (.inl j)

/-- `(2,2)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock22 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx2 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inl i)) (.inr (.inl j))

/-- `(2,3)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock23 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx2 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inl i)) (.inr (.inr j))

/-- `(3,1)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock31 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx3 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inr i)) (.inl j)

/-- `(3,2)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock32 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inr i)) (.inr (.inl j))

/-- `(3,3)` block projection of `Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ`. -/
def hatBlock33 (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) : Matrix (HatIdx3 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun i j ↦ M (.inr (.inr i)) (.inr (.inr j))

@[simp, grind =]
theorem hatBlock11_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i j : HatIdx1 s ρ) :
    hatBlock11 M i j = M (.inl i) (.inl j) := by rfl

@[simp, grind =]
theorem hatBlock12_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx1 s ρ)
    (j : HatIdx2 s ρ) : hatBlock12 M i j = M (.inl i) (.inr (.inl j)) := by rfl

@[simp, grind =]
theorem hatBlock13_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx1 s ρ)
    (j : HatIdx3 s ρ) : hatBlock13 M i j = M (.inl i) (.inr (.inr j)) := by rfl

@[simp, grind =]
theorem hatBlock21_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx2 s ρ)
    (j : HatIdx1 s ρ) : hatBlock21 M i j = M (.inr (.inl i)) (.inl j) := by rfl

@[simp, grind =]
theorem hatBlock22_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i j : HatIdx2 s ρ) :
    hatBlock22 M i j = M (.inr (.inl i)) (.inr (.inl j)) := by rfl

@[simp, grind =]
theorem hatBlock23_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx2 s ρ)
    (j : HatIdx3 s ρ) : hatBlock23 M i j = M (.inr (.inl i)) (.inr (.inr j)) := by rfl

@[simp, grind =]
theorem hatBlock31_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx3 s ρ)
    (j : HatIdx1 s ρ) : hatBlock31 M i j = M (.inr (.inr i)) (.inl j) := by rfl

@[simp, grind =]
theorem hatBlock32_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i : HatIdx3 s ρ)
    (j : HatIdx2 s ρ) : hatBlock32 M i j = M (.inr (.inr i)) (.inr (.inl j)) := by rfl

@[simp, grind =]
theorem hatBlock33_apply (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) (i j : HatIdx3 s ρ) :
    hatBlock33 M i j = M (.inr (.inr i)) (.inr (.inr j)) := by rfl

/-- Reconstruction of `M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ` from its nine blocks. -/
theorem hatMatrix_eq_fromBlocks (M : Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ) :
    M = fromBlocks (hatBlock11 M) (fromCols (hatBlock12 M) (hatBlock13 M))
      (fromRows (hatBlock21 M) (hatBlock31 M))
      (fromBlocks (hatBlock22 M) (hatBlock23 M) (hatBlock32 M) (hatBlock33 M)) := by
  ext (i | i | i) (j | j | j) <;> simp

/-- Analyticity transfer to all nine block projections of an analytic `HatIdx` matrix family. -/
theorem analyticAt_hatBlocks {F : ℂ → Matrix (HatIdx s ρ) (HatIdx s ρ) ℂ} {z₀ : ℂ}
    (hF : AnalyticAt ℂ F z₀) :
    AnalyticAt ℂ (fun z ↦ hatBlock11 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock12 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock13 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock21 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock22 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock23 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock31 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock32 (F z)) z₀ ∧
    AnalyticAt ℂ (fun z ↦ hatBlock33 (F z)) z₀ := by
  have hEnt := analyticAt_iff.mp hF
  refine ⟨analyticAt_iff.mpr fun i j ↦ hEnt (.inl i) (.inl j),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inl i) (.inr (.inl j)),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inl i) (.inr (.inr j)),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inl i)) (.inl j),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inl i)) (.inr (.inl j)),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inl i)) (.inr (.inr j)),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inr i)) (.inl j),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inr i)) (.inr (.inl j)),
    analyticAt_iff.mpr fun i j ↦ hEnt (.inr (.inr i)) (.inr (.inr j))⟩

end HatBlocks

end Papers.arxiv_2311_12219
