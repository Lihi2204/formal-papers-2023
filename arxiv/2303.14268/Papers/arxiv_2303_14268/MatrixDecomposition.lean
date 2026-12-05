module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasha Almughrabi, "Bergman Kernels of Two
   Dimensional Monomial Polyhedra", arXiv:2303.14268, https://arxiv.org/abs/2303.14268. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hermite Matrix Decomposition for Two-Dimensional Monomial Polyhedra

This module formalizes the integer matrix preliminaries from Section 2 of Rasha Almughrabi's
*Bergman Kernels of Two Dimensional Monomial Polyhedra* (`arXiv:2303.14268v3`), proved under
standard Lean axioms:

* `gcd_mulVec_of_det_eq_one`: unimodular `2 × 2` integer matrices preserve the greatest common
  divisor of integer column vectors.
* `existsUnique_hermiteDecomposition`: existence and uniqueness of the Hermite-type unimodular
  left factor `L` reducing a positive-determinant `2 × 2` integer matrix `A` with coprime columns
  to upper-triangular form `H`.
* `hermiteL`, `hermiteQuotH`, `hermiteH`: canonical decomposition factors and their specification
  and uniqueness API.

## Source correspondence

In `paperv3.tex`:
* Lemma 2 (`\label{lemma}`, lines 276-291): `gcd_mulVec_of_det_eq_one`.
* Proposition 1 (`\label{prop1,LA=H}`, lines 294-451): `existsUnique_hermiteDecomposition`,
  `hermiteL`, `hermiteQuotH`, `hermiteH`.
-/

public section

namespace Papers.arxiv_2303_14268

open Matrix

/-- Lemma 2: multiplication by a `2 × 2` integer matrix of determinant `1`
preserves the greatest common divisor of a pair of integers. -/
theorem gcd_mulVec_of_det_eq_one {Λ : Matrix (Fin 2) (Fin 2) ℤ} (hdet : Λ.det = 1)
    {v w : Fin 2 → ℤ} (hv : v = Λ *ᵥ w) :
    Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1) := by
  have hv0 : v 0 = Λ 0 0 * w 0 + Λ 0 1 * w 1 := by
    simp only [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : v 1 = Λ 1 0 * w 0 + Λ 1 1 * w 1 := by
    simp only [hv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hdet' : Λ 0 0 * Λ 1 1 - Λ 0 1 * Λ 1 0 = 1 := by
    rwa [← Matrix.det_fin_two]
  have hw0 : w 0 = Λ 1 1 * v 0 - Λ 0 1 * v 1 := by
    calc
      w 0 = (Λ 0 0 * Λ 1 1 - Λ 0 1 * Λ 1 0) * w 0 := by rw [hdet', one_mul]
      _ = Λ 1 1 * (Λ 0 0 * w 0 + Λ 0 1 * w 1) - Λ 0 1 * (Λ 1 0 * w 0 + Λ 1 1 * w 1) := by ring
      _ = Λ 1 1 * v 0 - Λ 0 1 * v 1 := by rw [hv0, hv1]
  have hw1 : w 1 = -Λ 1 0 * v 0 + Λ 0 0 * v 1 := by
    calc
      w 1 = (Λ 0 0 * Λ 1 1 - Λ 0 1 * Λ 1 0) * w 1 := by rw [hdet', one_mul]
      _ = -Λ 1 0 * (Λ 0 0 * w 0 + Λ 0 1 * w 1) + Λ 0 0 * (Λ 1 0 * w 0 + Λ 1 1 * w 1) := by ring
      _ = -Λ 1 0 * v 0 + Λ 0 0 * v 1 := by rw [hv0, hv1]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Int.dvd_gcd ?_ ?_
    · rw [hw0]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [hw1]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  · refine Int.dvd_gcd ?_ ?_
    · rw [hv0]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
    · rw [hv1]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

/-- Proposition 1: for any `2 × 2` integer matrix `A` with positive
determinant and coprime columns, there is a unique pair `(l₁, l₂) ∈ ℤ × ℤ` forming a unimodular
left multiplier `L = !![l₁, l₂; -A 1 0, A 0 0]` such that `L * A = !![1, h; 0, A.det]` with
`0 ≤ h < A.det`, `gcd h A.det = 1`, and `L.det = 1`. -/
theorem existsUnique_hermiteDecomposition {A : Matrix (Fin 2) (Fin 2) ℤ}
    (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    ∃! l : ℤ × ℤ,
      let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![l.1, l.2], ![-A 1 0, A 0 0]]
      let h := l.1 * A 0 1 + l.2 * A 1 1
      L * A = Matrix.of ![![1, h], ![0, A.det]] ∧
        0 ≤ h ∧ h < A.det ∧ Nat.gcd h.natAbs A.det.natAbs = 1 ∧ L.det = 1 := by
  have hgcd0 : Int.gcd (A 0 0) (A 1 0) = 1 := hcol0
  have hbez := Int.gcd_eq_gcd_ab (A 0 0) (A 1 0)
  rw [hgcd0] at hbez
  set α : ℤ := Int.gcdA (A 0 0) (A 1 0)
  set γ : ℤ := Int.gcdB (A 0 0) (A 1 0)
  have hαβ : α * A 0 0 + γ * A 1 0 = 1 := by
    simp only [Nat.cast_one] at hbez
    linarith
  set h₁ : ℤ := α * A 0 1 + γ * A 1 1
  set q : ℤ := h₁ / A.det
  set h : ℤ := h₁ % A.det
  have hdiv : h₁ = q * A.det + h := by
    have := Int.mul_ediv_add_emod h₁ A.det
    linarith [mul_comm A.det q]
  have hh_nonneg : 0 ≤ h := Int.emod_nonneg h₁ (ne_of_gt hdet)
  have hh_lt : h < A.det := Int.emod_lt_of_pos h₁ hdet
  set l₁ : ℤ := α + q * A 1 0
  set l₂ : ℤ := γ - A 0 0 * q
  set L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![l₁, l₂], ![-A 1 0, A 0 0]]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [L, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc
      (α + q * A 1 0) * A 0 0 - (γ - A 0 0 * q) * (-A 1 0)
          = α * A 0 0 + γ * A 1 0 := by ring
      _ = 1 := hαβ
  have hh_eq : l₁ * A 0 1 + l₂ * A 1 1 = h := by
    have hAdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
    calc
      l₁ * A 0 1 + l₂ * A 1 1
          = (α + q * A 1 0) * A 0 1 + (γ - A 0 0 * q) * A 1 1 := rfl
      _ = (α * A 0 1 + γ * A 1 1) - q * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by ring
      _ = h₁ - q * A.det := by rw [← hAdet]
      _ = h := by linarith
  have hLA : L * A = Matrix.of ![![1, l₁ * A 0 1 + l₂ * A 1 1], ![0, A.det]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [L, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.of_apply];
        dsimp)
    · calc
        l₁ * A 0 0 + l₂ * A 1 0
            = (α + q * A 1 0) * A 0 0 + (γ - A 0 0 * q) * A 1 0 := rfl
        _ = α * A 0 0 + γ * A 1 0 := by ring
        _ = 1 := hαβ
    · ring
    · ring
  have hgcd_h : Nat.gcd (l₁ * A 0 1 + l₂ * A 1 1).natAbs A.det.natAbs = 1 := by
    have hv : ![l₁ * A 0 1 + l₂ * A 1 1, A.det] = L *ᵥ ![A 0 1, A 1 1] := by
      ext i
      fin_cases i <;> simp [L, Matrix.mulVec, Matrix.det_fin_two]
      ring
    have hstep := gcd_mulVec_of_det_eq_one hL_det hv
    simpa [Int.gcd_def] using hstep.trans hcol1
  refine ⟨(l₁, l₂), ⟨hLA, by rwa [hh_eq], by rwa [hh_eq], hgcd_h, hL_det⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨hxLA, hx0, hxlt, -, -⟩
  have hx_eq : x * A 0 0 + y * A 1 0 = 1 := by
    have h00 := congr_fun (congr_fun hxLA 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00
  set n : ℤ := l₂ * (x - l₁) - l₁ * (y - l₂)
  have hl12 : l₁ * A 0 0 + l₂ * A 1 0 = 1 := by
    calc
      l₁ * A 0 0 + l₂ * A 1 0 = (α + q * A 1 0) * A 0 0 + (γ - A 0 0 * q) * A 1 0 := rfl
      _ = α * A 0 0 + γ * A 1 0 := by ring
      _ = 1 := hαβ
  have hdiff : A 0 0 * (x - l₁) + A 1 0 * (y - l₂) = 0 := by linarith
  have hx_param : x = l₁ + n * A 1 0 := by
    calc
      x = l₁ + (l₁ * A 0 0 + l₂ * A 1 0) * (x - l₁) := by rw [hl12]; ring
      _ = l₁ + l₂ * A 1 0 * (x - l₁) + l₁ * (A 0 0 * (x - l₁)) := by ring
      _ = l₁ + l₂ * A 1 0 * (x - l₁) + l₁ * (-A 1 0 * (y - l₂)) := by
        have : A 0 0 * (x - l₁) = -A 1 0 * (y - l₂) := by linarith
        rw [this]
      _ = l₁ + n * A 1 0 := by simp only [n]; ring
  have hy_param : y = l₂ - n * A 0 0 := by
    calc
      y = l₂ + (l₁ * A 0 0 + l₂ * A 1 0) * (y - l₂) := by rw [hl12]; ring
      _ = l₂ + l₁ * A 0 0 * (y - l₂) + l₂ * (A 1 0 * (y - l₂)) := by ring
      _ = l₂ + l₁ * A 0 0 * (y - l₂) + l₂ * (-A 0 0 * (x - l₁)) := by
        have : A 1 0 * (y - l₂) = -A 0 0 * (x - l₁) := by linarith
        rw [this]
      _ = l₂ - n * A 0 0 := by simp only [n]; ring
  have hhx_eq : x * A 0 1 + y * A 1 1 = h - n * A.det := by
    have hAdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
    rw [hx_param, hy_param, ← hh_eq, hAdet]
    ring
  have hn_zero : n = 0 := by
    rw [hhx_eq] at hx0 hxlt
    have hlo : -A.det < n * A.det := by linarith
    have hhi : n * A.det < A.det := by linarith
    have hn1 : n < 1 := by
      by_contra hge
      push Not at hge
      have : A.det ≤ n * A.det := by nlinarith
      linarith
    have hn2 : -1 < n := by
      by_contra hle
      push Not at hle
      have : n * A.det ≤ -A.det := by nlinarith
      linarith
    omega
  simp [hx_param, hy_param, hn_zero]

/-- The canonical unimodular left multiplier `L` from Proposition 1.
When `0 < A.det` and both columns of `A` are coprime, `hermiteL A` is the unique matrix of the
form `!![l₁, l₂; -A 1 0, A 0 0]` reducing `A` to Hermite upper-triangular form. -/
noncomputable def hermiteL (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  if h : 0 < A.det ∧ Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1 ∧
      Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1 then
    let l := Classical.choose (existsUnique_hermiteDecomposition h.1 h.2.1 h.2.2)
    Matrix.of ![![l.1, l.2], ![-A 1 0, A 0 0]]
  else
    Matrix.of ![![0, 0], ![-A 1 0, A 0 0]]

theorem hermiteL_def (A : Matrix (Fin 2) (Fin 2) ℤ) :
    hermiteL A =
      if h : 0 < A.det ∧ Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1 ∧
          Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1 then
        let l := Classical.choose (existsUnique_hermiteDecomposition h.1 h.2.1 h.2.2)
        Matrix.of ![![l.1, l.2], ![-A 1 0, A 0 0]]
      else
        Matrix.of ![![0, 0], ![-A 1 0, A 0 0]] := by
  rw [hermiteL]

@[simp]
theorem hermiteL_10 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteL A 1 0 = -A 1 0 := by
  rw [hermiteL_def]
  split_ifs <;> simp

@[simp]
theorem hermiteL_11 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteL A 1 1 = A 0 0 := by
  rw [hermiteL_def]
  split_ifs <;> simp

/-- The upper-right integer entry `h = l₁ b + l₂ d` of the Hermite form `H = L * A` from
Proposition 1. -/
noncomputable def hermiteQuotH (A : Matrix (Fin 2) (Fin 2) ℤ) : ℤ :=
  hermiteL A 0 0 * A 0 1 + hermiteL A 0 1 * A 1 1

theorem hermiteQuotH_def (A : Matrix (Fin 2) (Fin 2) ℤ) :
    hermiteQuotH A = hermiteL A 0 0 * A 0 1 + hermiteL A 0 1 * A 1 1 := by
  rw [hermiteQuotH]

/-- The upper-triangular Hermite normal form matrix `H = !![1, h; 0, A.det]` from
Proposition 1. -/
noncomputable def hermiteH (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of ![![1, hermiteQuotH A], ![0, A.det]]

theorem hermiteH_def (A : Matrix (Fin 2) (Fin 2) ℤ) :
    hermiteH A = Matrix.of ![![1, hermiteQuotH A], ![0, A.det]] := by
  rw [hermiteH]

@[simp]
theorem hermiteH_00 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteH A 0 0 = 1 := by
  rw [hermiteH_def]; simp

@[simp]
theorem hermiteH_01 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteH A 0 1 = hermiteQuotH A := by
  rw [hermiteH_def]; simp

@[simp]
theorem hermiteH_10 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteH A 1 0 = 0 := by
  rw [hermiteH_def]; simp

@[simp]
theorem hermiteH_11 (A : Matrix (Fin 2) (Fin 2) ℤ) : hermiteH A 1 1 = A.det := by
  rw [hermiteH_def]; simp

private lemma hermiteL_spec {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    hermiteL A * A = hermiteH A ∧
      0 ≤ hermiteQuotH A ∧ hermiteQuotH A < A.det ∧
        Nat.gcd (hermiteQuotH A).natAbs A.det.natAbs = 1 ∧ (hermiteL A).det = 1 := by
  have hcond : 0 < A.det ∧ Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1 ∧
      Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1 := ⟨hdet, hcol0, hcol1⟩
  have hspec := (Classical.choose_spec (existsUnique_hermiteDecomposition hdet hcol0 hcol1)).1
  set l := Classical.choose (existsUnique_hermiteDecomposition hdet hcol0 hcol1)
  have hL_eq : hermiteL A = Matrix.of ![![l.1, l.2], ![-A 1 0, A 0 0]] := by
    rw [hermiteL_def, dite_eq_left hcond]
  have h00 : hermiteL A 0 0 = l.1 := by rw [hL_eq]; simp
  have h01 : hermiteL A 0 1 = l.2 := by rw [hL_eq]; simp
  have hh_eq : hermiteQuotH A = l.1 * A 0 1 + l.2 * A 1 1 := by
    rw [hermiteQuotH_def, h00, h01]
  rw [hL_eq, hermiteH_def, hh_eq]
  exact hspec

/-- Matrix identity `L * A = H` from Proposition 1. -/
theorem hermiteL_mul {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    hermiteL A * A = hermiteH A :=
  (hermiteL_spec hdet hcol0 hcol1).1

/-- Determinant `(hermiteL A).det = 1` from Proposition 1. -/
theorem det_hermiteL {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    (hermiteL A).det = 1 :=
  (hermiteL_spec hdet hcol0 hcol1).2.2.2.2

/-- Nonnegativity `0 ≤ hermiteQuotH A` from Proposition 1. -/
theorem hermiteQuotH_nonneg {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    0 ≤ hermiteQuotH A :=
  (hermiteL_spec hdet hcol0 hcol1).2.1

/-- Strict upper bound `hermiteQuotH A < A.det` from Proposition 1. -/
theorem hermiteQuotH_lt {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    hermiteQuotH A < A.det :=
  (hermiteL_spec hdet hcol0 hcol1).2.2.1

/-- Coprimality `gcd (hermiteQuotH A) A.det = 1` from Proposition 1. -/
theorem gcd_hermiteQuotH_det {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    Nat.gcd (hermiteQuotH A).natAbs A.det.natAbs = 1 :=
  (hermiteL_spec hdet hcol0 hcol1).2.2.2.1

/-- Bézout relation `l₁ * A 0 0 + l₂ * A 1 0 = 1` from the `(0, 0)` entry of `L * A = H`. -/
theorem hermiteL_00_mul_add_01_mul {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    hermiteL A 0 0 * A 0 0 + hermiteL A 0 1 * A 1 0 = 1 := by
  have h00 := congr_fun (congr_fun (hermiteL_mul hdet hcol0 hcol1) 0) 0
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using h00

/-- Factorization `A = (hermiteL A).adjugate * hermiteH A` (`A = L⁻¹ H`, Eq. `\eqref{decomp}`). -/
theorem adjugate_hermiteL_mul_hermiteH {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1) :
    (hermiteL A).adjugate * hermiteH A = A := by
  rw [← hermiteL_mul hdet hcol0 hcol1, ← Matrix.mul_assoc,
    Matrix.adjugate_mul, det_hermiteL hdet hcol0 hcol1, one_smul, one_mul]

/-- Uniqueness characterization of `hermiteL`: any `(l₁, l₂)` satisfying the Hermite
decomposition conditions equals the canonical entries of `hermiteL A`. -/
theorem hermiteL_eq_of_spec {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1)
    {l₁ l₂ : ℤ}
    (hspec :
      let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![l₁, l₂], ![-A 1 0, A 0 0]]
      let h := l₁ * A 0 1 + l₂ * A 1 1
      L * A = Matrix.of ![![1, h], ![0, A.det]] ∧
        0 ≤ h ∧ h < A.det ∧ Nat.gcd h.natAbs A.det.natAbs = 1 ∧ L.det = 1) :
    hermiteL A = Matrix.of ![![l₁, l₂], ![-A 1 0, A 0 0]] := by
  have hcond : 0 < A.det ∧ Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1 ∧
      Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1 := ⟨hdet, hcol0, hcol1⟩
  have huniq := (Classical.choose_spec (existsUnique_hermiteDecomposition hdet hcol0 hcol1)).2
  have hl : (l₁, l₂) = Classical.choose (existsUnique_hermiteDecomposition hdet hcol0 hcol1) :=
    huniq (l₁, l₂) hspec
  rw [hermiteL_def, dite_eq_left hcond, ← hl]

/-- Uniqueness characterization of `hermiteQuotH`. -/
theorem hermiteQuotH_eq_of_spec {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : 0 < A.det)
    (hcol0 : Nat.gcd (A 0 0).natAbs (A 1 0).natAbs = 1)
    (hcol1 : Nat.gcd (A 0 1).natAbs (A 1 1).natAbs = 1)
    {l₁ l₂ : ℤ}
    (hspec :
      let L : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![l₁, l₂], ![-A 1 0, A 0 0]]
      let h := l₁ * A 0 1 + l₂ * A 1 1
      L * A = Matrix.of ![![1, h], ![0, A.det]] ∧
        0 ≤ h ∧ h < A.det ∧ Nat.gcd h.natAbs A.det.natAbs = 1 ∧ L.det = 1) :
    hermiteQuotH A = l₁ * A 0 1 + l₂ * A 1 1 := by
  rw [hermiteQuotH_def, hermiteL_eq_of_spec hdet hcol0 hcol1 hspec]
  simp

end Papers.arxiv_2303_14268
