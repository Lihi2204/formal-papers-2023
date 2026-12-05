module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurycy Chwiłka, Jan Karbowski, "Explicit
   mutual information for simple networks and neurons with lognormal activities",
   arXiv:2307.00017 (v1), https://arxiv.org/abs/2307.00017, DOI:
   https://doi.org/10.1103/PhysRevE.109.014117. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetric Tridiagonal Toeplitz and Kac–Murdock–Szegő Matrices

This module formalizes the tridiagonal Toeplitz and Kac–Murdock–Szegő (KMS) covariance matrix
determinants, explicit inverses, all-ones quadratic forms, and large-dimension asymptotics used in
Sections III and IV and Appendix A of Chwiłka and Karbowski, *Explicit mutual information for
simple networks and neurons with lognormal activities*. All proofs use standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.00017».symmTridiag`, `Papers.«arxiv-2307.00017».thetaRec`,
  `Papers.«arxiv-2307.00017».thetaRec_eq_closedForm`, `Papers.«arxiv-2307.00017».thetaRec_two_mul`,
  `Papers.«arxiv-2307.00017».thetaRec_neg_two_mul`,
  `Papers.«arxiv-2307.00017».thetaRec_pos_of_two_mul_abs_lt`,
  `Papers.«arxiv-2307.00017».det_symmTridiag_eq_thetaRec`
* `Papers.«arxiv-2307.00017».symmTridiagInv`,
  `Papers.«arxiv-2307.00017».symmTridiag_mul_symmTridiagInv`,
  `Papers.«arxiv-2307.00017».inv_symmTridiag_eq`,
  `Papers.«arxiv-2307.00017».symmTridiagInv_zero_zero`,
  `Papers.«arxiv-2307.00017».symmTridiagInv_last_last`,
  `Papers.«arxiv-2307.00017».tendsto_thetaRec_ratio`
* `Papers.«arxiv-2307.00017».allOnesQuadForm`,
  `Papers.«arxiv-2307.00017».allOnesQuadForm_symmTridiagInv`,
  `Papers.«arxiv-2307.00017».allOnesQuadForm_symmTridiagInv_two`,
  `Papers.«arxiv-2307.00017».allOnesQuadForm_symmTridiagInv_isBigO`
* `Papers.«arxiv-2307.00017».kmsMatrix`, `Papers.«arxiv-2307.00017».kmsInv`,
  `Papers.«arxiv-2307.00017».kmsMatrix_mul_kmsInv`, `Papers.«arxiv-2307.00017».inv_kmsMatrix_eq`,
  `Papers.«arxiv-2307.00017».allOnesQuadForm_kmsInv`
-/

@[expose] public section

namespace Papers.arxiv_2307_00017

open scoped Matrix

private theorem sum_fin_ite_eq {n : ℕ} (a : Fin n) (v : ℝ) :
    (∑ k : Fin n, if k = a then v else 0) = v := by
  simp

private theorem sum_fin_dite_eq {n : ℕ} (P : Prop) [Decidable P] (a : P → Fin n) (v : P → ℝ) :
    (∑ k : Fin n, if h : P then if k = a h then v h else 0 else 0) =
      if h : P then v h else 0 := by
  split_ifs with h <;> simp

private theorem sum_fin_tridiag_support {n iv : ℕ} (hiv : iv < n) (f : Fin n → ℝ)
    (hf : ∀ k : Fin n, (k : ℕ) ≠ iv → (k : ℕ) + 1 ≠ iv → iv + 1 ≠ (k : ℕ) → f k = 0) :
    (∑ k : Fin n, f k) =
      f ⟨iv, hiv⟩ +
      (if h : 0 < iv then f ⟨iv - 1, by omega⟩ else 0) +
      (if h : iv + 1 < n then f ⟨iv + 1, h⟩ else 0) := by
  have hdecomp : ∀ k : Fin n, f k =
      (if k = ⟨iv, hiv⟩ then f ⟨iv, hiv⟩ else 0) +
      (if h : 0 < iv then if k = ⟨iv - 1, by omega⟩ then f ⟨iv - 1, by omega⟩ else 0 else 0) +
      (if h : iv + 1 < n then if k = ⟨iv + 1, h⟩ then f ⟨iv + 1, h⟩ else 0 else 0) := by
    intro k
    obtain ⟨kv, hkv⟩ := k
    by_cases h0 : kv = iv
    · subst h0
      have hne1 : ∀ h : 0 < kv, (⟨kv, hkv⟩ : Fin n) ≠ ⟨kv - 1, by omega⟩ := fun _ h ↦ by
        have := Fin.mk.inj h; omega
      have hne2 : ∀ h : kv + 1 < n, (⟨kv, hkv⟩ : Fin n) ≠ ⟨kv + 1, h⟩ := fun _ h ↦ by
        have := Fin.mk.inj h; omega
      have hp1 : (if h : 0 < kv then
          if (⟨kv, hkv⟩ : Fin n) = ⟨kv - 1, by omega⟩ then f ⟨kv - 1, by omega⟩ else 0
        else 0) = 0 := by
        by_cases h : 0 < kv
        · rw [dite_eq_left h, ite_eq_right (hne1 h)]
        · rw [dite_eq_right h]
      have hp2 : (if h : kv + 1 < n then
          if (⟨kv, hkv⟩ : Fin n) = ⟨kv + 1, h⟩ then f ⟨kv + 1, h⟩ else 0
        else 0) = 0 := by
        by_cases h : kv + 1 < n
        · rw [dite_eq_left h, ite_eq_right (hne2 h)]
        · rw [dite_eq_right h]
      simp only [↓reduceIte, hp1, hp2, add_zero]
    · have hne0 : (⟨kv, hkv⟩ : Fin n) ≠ ⟨iv, hiv⟩ := fun h ↦ h0 (Fin.mk.inj h)
      have hne1 : ∀ h : 0 < iv, kv + 1 ≠ iv → (⟨kv, hkv⟩ : Fin n) ≠ ⟨iv - 1, by omega⟩ :=
        fun _ hne h ↦ hne (by have := Fin.mk.inj h; omega)
      have hne2 : ∀ h : iv + 1 < n, iv + 1 ≠ kv → (⟨kv, hkv⟩ : Fin n) ≠ ⟨iv + 1, h⟩ :=
        fun _ hne h ↦ hne (by have := Fin.mk.inj h; omega)
      by_cases h1 : kv + 1 = iv
      · have hi0 : 0 < iv := by omega
        have heq1 : (⟨kv, hkv⟩ : Fin n) = ⟨iv - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have hp1 : (if h : 0 < iv then
            if (⟨kv, hkv⟩ : Fin n) = ⟨iv - 1, by omega⟩ then f ⟨iv - 1, by omega⟩ else 0
          else 0) = f ⟨iv - 1, by omega⟩ := by
          rw [dite_eq_left hi0, heq1]
          simp only [↓reduceIte]
        have hp2 : (if h : iv + 1 < n then
            if (⟨kv, hkv⟩ : Fin n) = ⟨iv + 1, h⟩ then f ⟨iv + 1, h⟩ else 0
          else 0) = 0 := by
          by_cases h : iv + 1 < n
          · rw [dite_eq_left h, ite_eq_right (hne2 h (by omega))]
          · rw [dite_eq_right h]
        rw [ite_eq_right hne0, hp1, hp2, zero_add, add_zero, heq1]
      · by_cases h2 : iv + 1 = kv
        · have hin : iv + 1 < n := by omega
          have heq2 : (⟨kv, hkv⟩ : Fin n) = ⟨iv + 1, hin⟩ := Fin.ext (by dsimp only; omega)
          have hp1 : (if h : 0 < iv then
              if (⟨kv, hkv⟩ : Fin n) = ⟨iv - 1, by omega⟩ then f ⟨iv - 1, by omega⟩ else 0
            else 0) = 0 := by
            by_cases h : 0 < iv
            · rw [dite_eq_left h, ite_eq_right (hne1 h h1)]
            · rw [dite_eq_right h]
          have hp2 : (if h : iv + 1 < n then
              if (⟨kv, hkv⟩ : Fin n) = ⟨iv + 1, h⟩ then f ⟨iv + 1, h⟩ else 0
            else 0) = f ⟨iv + 1, hin⟩ := by
            rw [dite_eq_left hin, heq2]
            simp only [↓reduceIte]
          rw [ite_eq_right hne0, hp1, hp2, zero_add, zero_add, heq2]
        · have hp1 : (if h : 0 < iv then
              if (⟨kv, hkv⟩ : Fin n) = ⟨iv - 1, by omega⟩ then f ⟨iv - 1, by omega⟩ else 0
            else 0) = 0 := by
            by_cases h : 0 < iv
            · rw [dite_eq_left h, ite_eq_right (hne1 h h1)]
            · rw [dite_eq_right h]
          have hp2 : (if h : iv + 1 < n then
              if (⟨kv, hkv⟩ : Fin n) = ⟨iv + 1, h⟩ then f ⟨iv + 1, h⟩ else 0
            else 0) = 0 := by
            by_cases h : iv + 1 < n
            · rw [dite_eq_left h, ite_eq_right (hne2 h h2)]
            · rw [dite_eq_right h]
          rw [hf ⟨kv, hkv⟩ h0 h1 h2, ite_eq_right hne0, hp1, hp2, zero_add, zero_add]
  rw [Finset.sum_congr rfl fun k _ ↦ hdecomp k]
  simp only [Finset.sum_add_distrib, sum_fin_ite_eq]
  rw [sum_fin_dite_eq, sum_fin_dite_eq]

private theorem natAbs_sub_nat (a b : ℕ) :
    Int.natAbs ((a : ℤ) - (b : ℤ)) = if b ≤ a then a - b else b - a := by
  split_ifs <;> omega

/-! ### 1. Symmetric tridiagonal Toeplitz matrix and recurrence `θ_m(t, s)` -/

section SymmTridiag

/-- The `n × n` symmetric tridiagonal Toeplitz matrix with diagonal entries `t` and
super- and sub-diagonal entries `s`. -/
def symmTridiag (n : ℕ) (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then t
    else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then s
    else 0

/-- Definitional equation for `symmTridiag`. -/
theorem symmTridiag_def (n : ℕ) (t s : ℝ) :
    symmTridiag n t s =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) = j then t
        else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then s
        else 0 := rfl

/-- Entrywise evaluation of `symmTridiag`. -/
@[simp]
theorem symmTridiag_apply (n : ℕ) (t s : ℝ) (i j : Fin n) :
    symmTridiag n t s i j =
      if (i : ℕ) = j then t
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then s
      else 0 := rfl

/-- `symmTridiag n t s` is symmetric. -/
@[simp]
theorem symmTridiag_transpose (n : ℕ) (t s : ℝ) :
    (symmTridiag n t s)ᵀ = symmTridiag n t s := by
  ext i j
  rw [Matrix.transpose_apply, symmTridiag_apply, symmTridiag_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem symmTridiag_eq_tridiagonalMatrix (n : ℕ) (t s : ℝ) :
    symmTridiag n t s = Matrix.tridiagonalMatrix (fun _ ↦ s) (fun _ ↦ t) (fun _ ↦ s) n := by
  ext i j
  rw [symmTridiag_apply, Matrix.tridiagonalMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The three-term determinant recurrence `θ_m(t, s)` with `θ_0 = 1`, `θ_1 = t`, and
`θ_{m + 2} = t * θ_{m + 1} - s ^ 2 * θ_m` (Eq. (A2)). -/
def thetaRec (t s : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => t
  | m + 2 => t * thetaRec t s (m + 1) - s ^ 2 * thetaRec t s m

/-- Definitional equation for `thetaRec`. -/
theorem thetaRec_def (t s : ℝ) (m : ℕ) :
    thetaRec t s m = match m with
      | 0 => 1
      | 1 => t
      | k + 2 => t * thetaRec t s (k + 1) - s ^ 2 * thetaRec t s k := by
  cases m with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Base value `θ_0(t, s) = 1`. -/
@[simp]
theorem thetaRec_zero (t s : ℝ) : thetaRec t s 0 = 1 := rfl

/-- Base value `θ_1(t, s) = t`. -/
@[simp]
theorem thetaRec_one (t s : ℝ) : thetaRec t s 1 = t := rfl

/-- Step recurrence `θ_{m + 2}(t, s) = t * θ_{m + 1}(t, s) - s ^ 2 * θ_m(t, s)`. -/
@[simp]
theorem thetaRec_add_two (t s : ℝ) (m : ℕ) :
    thetaRec t s (m + 2) = t * thetaRec t s (m + 1) - s ^ 2 * thetaRec t s m := rfl

private theorem thetaRec_eq_lucasU (t s : ℝ) (m : ℕ) :
    thetaRec t s m = LinearRecurrence.lucasU t (s ^ 2) (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [thetaRec_one, LinearRecurrence.lucasU_add_two, LinearRecurrence.lucasU_one,
      LinearRecurrence.lucasU_zero]
    ring
  | more k ih0 ih1 =>
    calc
      thetaRec t s (k + 2) = t * thetaRec t s (k + 1) - s ^ 2 * thetaRec t s k :=
        thetaRec_add_two t s k
      _ = t * LinearRecurrence.lucasU t (s ^ 2) ((k + 1) + 1) -
            s ^ 2 * LinearRecurrence.lucasU t (s ^ 2) (k + 1) := by rw [ih0, ih1]
      _ = LinearRecurrence.lucasU t (s ^ 2) ((k + 1) + 2) :=
        (LinearRecurrence.lucasU_add_two t (s ^ 2) (k + 1)).symm

/-- Closed-form Binet formula for `θ_m(t, s)` when `4 * s ^ 2 < t ^ 2` (Eqs. (15) and (A4)). -/
theorem thetaRec_eq_closedForm {t s : ℝ} (hdisc : 4 * s ^ 2 < t ^ 2) (m : ℕ) :
    thetaRec t s m =
      ((t + Real.sqrt (t ^ 2 - 4 * s ^ 2)) ^ (m + 1) -
        (t - Real.sqrt (t ^ 2 - 4 * s ^ 2)) ^ (m + 1)) /
        (2 ^ (m + 1) * Real.sqrt (t ^ 2 - 4 * s ^ 2)) := by
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hD_sq : D ^ 2 = t ^ 2 - 4 * s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  set α : ℝ := (t + D) / 2
  set β : ℝ := (t - D) / 2
  have hsum : α + β = t := by dsimp [α, β]; ring
  have hprod : α * β = s ^ 2 := by
    calc
      α * β = (t ^ 2 - D ^ 2) / 4 := by dsimp [α, β]; ring
      _ = s ^ 2 := by rw [hD_sq]; ring
  have hdiff : α - β = D := by dsimp [α, β]; ring
  have hlucas := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β (m + 1)
  rw [hsum, hprod, hdiff, ← thetaRec_eq_lucasU] at hlucas
  have hpow : α ^ (m + 1) - β ^ (m + 1) =
      ((t + D) ^ (m + 1) - (t - D) ^ (m + 1)) / 2 ^ (m + 1) := by
    dsimp [α, β]
    rw [div_pow, div_pow, sub_div]
  rw [hpow] at hlucas
  rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ two_ne_zero) hD_pos.ne')]
  calc
    thetaRec t s m * (2 ^ (m + 1) * D) = (D * thetaRec t s m) * 2 ^ (m + 1) := by ring
    _ = ((t + D) ^ (m + 1) - (t - D) ^ (m + 1)) / 2 ^ (m + 1) * 2 ^ (m + 1) := by rw [hlucas]
    _ = (t + D) ^ (m + 1) - (t - D) ^ (m + 1) :=
        div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)

/-- Repeated-root boundary evaluation `θ_m(2 * s, s) = (m + 1) * s ^ m`. -/
theorem thetaRec_two_mul (s : ℝ) (m : ℕ) :
    thetaRec (2 * s) s m = (m + 1 : ℝ) * s ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [thetaRec_one]
    norm_num
  | more k ih0 ih1 =>
    rw [thetaRec_add_two, ih0, ih1]
    push_cast
    ring

/-- Repeated-root boundary evaluation `θ_m(-2 * s, s) = (m + 1) * (-s) ^ m`. -/
theorem thetaRec_neg_two_mul (s : ℝ) (m : ℕ) :
    thetaRec (-2 * s) s m = (m + 1 : ℝ) * (-s) ^ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [thetaRec_one]
    norm_num
  | more k ih0 ih1 =>
    rw [thetaRec_add_two, ih0, ih1]
    push_cast
    ring

private theorem four_mul_sq_lt_sq_of_two_mul_abs_lt {t s : ℝ} (ht : 2 * |s| < t) :
    4 * s ^ 2 < t ^ 2 := by
  have h1 : 0 ≤ 2 * |s| := by positivity
  have h2 : (2 * |s|) ^ 2 < t ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg h1, abs_of_pos (h1.trans_lt ht)]; exact ht)
  calc
    4 * s ^ 2 = (2 * |s|) ^ 2 := by rw [mul_pow, sq_abs]; norm_num
    _ < t ^ 2 := h2

private theorem discriminant_props_of_two_mul_abs_lt {t s : ℝ} (ht : 2 * |s| < t) :
    4 * s ^ 2 < t ^ 2 ∧ 0 < t ∧ 0 < Real.sqrt (t ^ 2 - 4 * s ^ 2) ∧
      Real.sqrt (t ^ 2 - 4 * s ^ 2) ^ 2 = t ^ 2 - 4 * s ^ 2 ∧
      Real.sqrt (t ^ 2 - 4 * s ^ 2) ≤ t := by
  have hdisc : 4 * s ^ 2 < t ^ 2 := four_mul_sq_lt_sq_of_two_mul_abs_lt ht
  have ht_pos : 0 < t := (by positivity : (0 : ℝ) ≤ 2 * |s|).trans_lt ht
  have hD_pos : 0 < Real.sqrt (t ^ 2 - 4 * s ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hD_sq : Real.sqrt (t ^ 2 - 4 * s ^ 2) ^ 2 = t ^ 2 - 4 * s ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hD_le : Real.sqrt (t ^ 2 - 4 * s ^ 2) ≤ t := by nlinarith [sq_nonneg s]
  exact ⟨hdisc, ht_pos, hD_pos, hD_sq, hD_le⟩

/-- Positivity of `θ_m(t, s)` in the strictly diagonally dominant regime `2 * |s| < t`. -/
theorem thetaRec_pos_of_two_mul_abs_lt {t s : ℝ} (ht : 2 * |s| < t) (m : ℕ) :
    0 < thetaRec t s m := by
  obtain ⟨hdisc, ht_pos, hD_pos, _, hD_le⟩ := discriminant_props_of_two_mul_abs_lt ht
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  rw [thetaRec_eq_closedForm hdisc]
  refine div_pos (sub_pos.mpr ?_) (mul_pos (pow_pos two_pos _) hD_pos)
  exact pow_lt_pow_left₀ (by linarith) (sub_nonneg.mpr hD_le) (Nat.succ_ne_zero m)

/-- Determinant of the `n × n` symmetric tridiagonal Toeplitz matrix equals `θ_n(t, s)`. -/
theorem det_symmTridiag_eq_thetaRec (n : ℕ) (t s : ℝ) :
    (symmTridiag n t s).det = thetaRec t s n := by
  rw [symmTridiag_eq_tridiagonalMatrix]
  refine Matrix.det_tridiagonalMatrix_eq_of_threeTerm (thetaRec_zero t s)
    (fun _ ↦ thetaRec_one t s) fun k _ ↦ ?_
  rw [thetaRec_add_two]
  ring

end SymmTridiag

/-! ### 2. Explicit inverse of `symmTridiag` and large-`n` diagonal ratio -/

section SymmTridiagInverse

/-- Explicit symmetric inverse of `symmTridiag n t s` when `θ_n(t, s) ≠ 0` (Eqs. (A1) & (A5)). -/
noncomputable def symmTridiagInv (n : ℕ) (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) ≤ j then
      (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * s ^ ((j : ℕ) - (i : ℕ)) *
        thetaRec t s i * thetaRec t s (n - 1 - j) / thetaRec t s n
    else
      (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * s ^ ((i : ℕ) - (j : ℕ)) *
        thetaRec t s j * thetaRec t s (n - 1 - i) / thetaRec t s n

/-- Definitional equation for `symmTridiagInv`. -/
theorem symmTridiagInv_def (n : ℕ) (t s : ℝ) :
    symmTridiagInv n t s =
      Matrix.of fun i j : Fin n ↦
        if (i : ℕ) ≤ j then
          (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * s ^ ((j : ℕ) - (i : ℕ)) *
            thetaRec t s i * thetaRec t s (n - 1 - j) / thetaRec t s n
        else
          (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * s ^ ((i : ℕ) - (j : ℕ)) *
            thetaRec t s j * thetaRec t s (n - 1 - i) / thetaRec t s n := rfl

/-- Entrywise evaluation of `symmTridiagInv`. -/
@[simp]
theorem symmTridiagInv_apply (n : ℕ) (t s : ℝ) (i j : Fin n) :
    symmTridiagInv n t s i j =
      if (i : ℕ) ≤ j then
        (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) * s ^ ((j : ℕ) - (i : ℕ)) *
          thetaRec t s i * thetaRec t s (n - 1 - j) / thetaRec t s n
      else
        (-1 : ℝ) ^ ((j : ℕ) + (i : ℕ)) * s ^ ((i : ℕ) - (j : ℕ)) *
          thetaRec t s j * thetaRec t s (n - 1 - i) / thetaRec t s n := rfl

/-- `symmTridiagInv n t s` is symmetric. -/
@[simp]
theorem symmTridiagInv_transpose (n : ℕ) (t s : ℝ) :
    (symmTridiagInv n t s)ᵀ = symmTridiagInv n t s := by
  ext i j
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  rw [Matrix.transpose_apply, symmTridiagInv_apply, symmTridiagInv_apply]
  dsimp only
  split_ifs <;> first
    | rfl
    | ((have heq : iv = jv := by omega); subst heq; rfl)

private theorem thetaRec_add_identity (t s : ℝ) (a b : ℕ) :
    thetaRec t s (a + b + 2) =
      thetaRec t s (a + 1) * thetaRec t s (b + 1) - s ^ 2 * thetaRec t s a * thetaRec t s b := by
  induction a using Nat.twoStepInduction with
  | zero =>
    rw [zero_add, zero_add, thetaRec_one, thetaRec_zero, thetaRec_add_two]
    ring
  | one =>
    have hidx1 : 1 + b + 2 = (b + 1) + 2 := by ac_rfl
    have hidx2 : (b + 1) + 1 = b + 2 := rfl
    rw [hidx1, thetaRec_add_two, hidx2, thetaRec_add_two, thetaRec_add_two,
      thetaRec_one, thetaRec_zero]
    ring
  | more k ih0 ih1 =>
    have hidx0 : (k + 2) + b + 2 = ((k + 1) + b + 2) + 1 := by ac_rfl
    have hidx1 : (k + 1) + b + 2 = (k + b + 2) + 1 := by ac_rfl
    calc
      thetaRec t s ((k + 2) + b + 2) =
          t * thetaRec t s ((k + 1) + b + 2) - s ^ 2 * thetaRec t s (k + b + 2) := by
        rw [hidx0, hidx1]
        exact thetaRec_add_two t s (k + b + 2)
      _ = t * (thetaRec t s ((k + 1) + 1) * thetaRec t s (b + 1) -
            s ^ 2 * thetaRec t s (k + 1) * thetaRec t s b) -
          s ^ 2 * (thetaRec t s (k + 1) * thetaRec t s (b + 1) -
            s ^ 2 * thetaRec t s k * thetaRec t s b) := by rw [ih0, ih1]
      _ = (t * thetaRec t s ((k + 1) + 1) - s ^ 2 * thetaRec t s (k + 1)) * thetaRec t s (b + 1) -
          s ^ 2 * (t * thetaRec t s (k + 1) - s ^ 2 * thetaRec t s k) * thetaRec t s b := by ring
      _ = thetaRec t s ((k + 2) + 1) * thetaRec t s (b + 1) -
          s ^ 2 * thetaRec t s (k + 2) * thetaRec t s b := by
        rw [← thetaRec_add_two t s (k + 1), ← thetaRec_add_two t s k]

private theorem symmTridiag_diag (n : ℕ) (t s : ℝ) (i : Fin n) :
    symmTridiag n t s i i = t := by
  simp [symmTridiag_apply]

private theorem symmTridiag_sub {n : ℕ} (t s : ℝ) {iv : ℕ} (hiv : iv < n) (hi0 : 0 < iv) :
    symmTridiag n t s ⟨iv, hiv⟩ ⟨iv - 1, by omega⟩ = s := by
  rw [symmTridiag_apply]
  dsimp only
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem symmTridiag_sup {n : ℕ} (t s : ℝ) {iv : ℕ} (hiv : iv < n) (hin : iv + 1 < n) :
    symmTridiag n t s ⟨iv, hiv⟩ ⟨iv + 1, hin⟩ = s := by
  rw [symmTridiag_apply]
  dsimp only
  split_ifs <;> first | rfl | (exfalso; omega)

private theorem symmTridiag_mul_symmTridiagInv_mul_theta (n : ℕ) (t s : ℝ)
    (hdet : thetaRec t s n ≠ 0) (i j : Fin n) :
    (∑ k : Fin n, symmTridiag n t s i k * (thetaRec t s n * symmTridiagInv n t s k j)) =
      if i = j then thetaRec t s n else 0 := by
  obtain ⟨iv, hiv⟩ := i
  obtain ⟨jv, hjv⟩ := j
  have hB : ∀ a b : Fin n, thetaRec t s n * symmTridiagInv n t s a b =
      if (a : ℕ) ≤ b then
        (-1 : ℝ) ^ ((a : ℕ) + (b : ℕ)) * s ^ ((b : ℕ) - (a : ℕ)) *
          thetaRec t s a * thetaRec t s (n - 1 - b)
      else
        (-1 : ℝ) ^ ((b : ℕ) + (a : ℕ)) * s ^ ((a : ℕ) - (b : ℕ)) *
          thetaRec t s b * thetaRec t s (n - 1 - a) := by
    intro a b
    rw [symmTridiagInv_apply]
    split_ifs <;> exact mul_div_cancel₀ _ hdet
  rw [sum_fin_tridiag_support hiv _ (fun k hk0 hk1 hk2 ↦ by
    rw [symmTridiag_apply, ite_eq_right hk0.symm,
      ite_eq_right (not_or.mpr ⟨hk2, hk1⟩), zero_mul])]
  rw [symmTridiag_diag]
  by_cases hij : (⟨iv, hiv⟩ : Fin n) = ⟨jv, hjv⟩
  · have hijv : iv = jv := Fin.mk.inj hij
    subst hijv
    simp only [↓reduceIte]
    by_cases hi0 : 0 < iv <;> by_cases hin : iv + 1 < n
    · rw [dite_eq_left hi0, dite_eq_left hin, symmTridiag_sub t s hiv hi0,
        symmTridiag_sup t s hiv hin, hB, hB, hB]
      dsimp only
      have hle1 : iv - 1 ≤ iv := by omega
      have hle2 : iv ≤ iv := le_rfl
      have hnotle : ¬ (iv + 1 ≤ iv) := by omega
      simp only [hle1, hle2, hnotle, ↓reduceIte]
      have hpow1 : (-1 : ℝ) ^ (iv - 1 + iv) = -1 := by
        rw [show iv - 1 + iv = 2 * (iv - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      have hpow2 : (-1 : ℝ) ^ (iv + iv) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hpow3 : (-1 : ℝ) ^ (iv + (iv + 1)) = -1 := by
        rw [show iv + (iv + 1) = 2 * iv + 1 by omega, pow_add, pow_mul]; norm_num
      have hsub1 : iv - (iv - 1) = 1 := by omega
      have hsub2 : iv - iv = 0 := Nat.sub_self _
      have hsub3 : iv + 1 - iv = 1 := by omega
      have hidx_n1 : n - 1 - iv = (n - 1 - (iv + 1)) + 1 := by omega
      have hrec : thetaRec t s (iv + 1) =
          t * thetaRec t s iv - s ^ 2 * thetaRec t s (iv - 1) := by
        have := thetaRec_add_two t s (iv - 1)
        rwa [show iv - 1 + 1 = iv by omega, show iv - 1 + 2 = iv + 1 by omega] at this
      rw [hpow1, hpow2, hpow3, hsub1, hsub2, hsub3]
      symm
      calc
        thetaRec t s n = thetaRec t s (iv + (n - 1 - (iv + 1)) + 2) := by
          congr 1; omega
        _ = thetaRec t s (iv + 1) * thetaRec t s ((n - 1 - (iv + 1)) + 1) -
              s ^ 2 * thetaRec t s iv * thetaRec t s (n - 1 - (iv + 1)) :=
          thetaRec_add_identity t s iv (n - 1 - (iv + 1))
        _ = (t * thetaRec t s iv - s ^ 2 * thetaRec t s (iv - 1)) * thetaRec t s (n - 1 - iv) -
              s ^ 2 * thetaRec t s iv * thetaRec t s (n - 1 - (iv + 1)) := by
          rw [hrec, ← hidx_n1]
        _ = t * ((-1) ^ 0 * s ^ 0 * thetaRec t s iv * thetaRec t s (n - 1 - iv)) +
              s * (-1 * s ^ 1 * thetaRec t s (iv - 1) * thetaRec t s (n - 1 - iv)) +
              s * (-1 * s ^ 1 * thetaRec t s iv * thetaRec t s (n - 1 - (iv + 1))) := by
          ring
    · rw [dite_eq_left hi0, dite_eq_right hin, add_zero, symmTridiag_sub t s hiv hi0, hB, hB]
      dsimp only
      have hle1 : iv - 1 ≤ iv := by omega
      have hle2 : iv ≤ iv := le_rfl
      simp only [hle1, hle2, ↓reduceIte]
      have hpow1 : (-1 : ℝ) ^ (iv - 1 + iv) = -1 := by
        rw [show iv - 1 + iv = 2 * (iv - 1) + 1 by omega, pow_add, pow_mul]; norm_num
      have hpow2 : (-1 : ℝ) ^ (iv + iv) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      have hsub1 : iv - (iv - 1) = 1 := by omega
      have hsub2 : iv - iv = 0 := Nat.sub_self _
      have hn0 : n - 1 - iv = 0 := by omega
      rw [hpow1, hpow2, hsub1, hsub2, hn0]
      simp only [pow_one, pow_zero, thetaRec_zero, mul_one]
      have hi_eq : iv = (iv - 1) + 1 := by omega
      symm
      calc
        thetaRec t s n = thetaRec t s ((iv - 1) + 2) := by congr 1; omega
        _ = t * thetaRec t s ((iv - 1) + 1) - s ^ 2 * thetaRec t s (iv - 1) :=
          thetaRec_add_two t s (iv - 1)
        _ = t * (1 * thetaRec t s iv) + s * (-1 * s * thetaRec t s (iv - 1)) := by
          rw [← hi_eq]; ring
    · rw [dite_eq_right hi0, dite_eq_left hin, add_zero, symmTridiag_sup t s hiv hin, hB, hB]
      dsimp only
      have hi_eq : iv = 0 := by omega
      subst hi_eq
      have hnotle : ¬ (1 ≤ 0) := by decide
      simp only [zero_add, le_refl, hnotle, ↓reduceIte, Nat.sub_zero, Nat.sub_self,
        pow_zero, pow_one, thetaRec_zero, one_mul, mul_one]
      have hn1_eq : n - 1 = (n - 2) + 1 := by omega
      symm
      calc
        thetaRec t s n = thetaRec t s ((n - 2) + 2) := by congr 1; omega
        _ = t * thetaRec t s ((n - 2) + 1) - s ^ 2 * thetaRec t s (n - 2) :=
          thetaRec_add_two t s (n - 2)
        _ = t * thetaRec t s (n - 1) + s * (-1 * s * thetaRec t s (n - 1 - 1)) := by
          rw [← hn1_eq, show n - 1 - 1 = n - 2 by omega]; ring
    · rw [dite_eq_right hi0, dite_eq_right hin, add_zero, add_zero, hB]
      dsimp only
      have hi_eq : iv = 0 := by omega
      have hn_eq : n = 1 := by omega
      subst hi_eq hn_eq
      simp
  · have hne : iv ≠ jv := fun h ↦ hij (Fin.ext h)
    simp only [hij, ↓reduceIte]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hin : iv + 1 < n := by omega
      by_cases hi0 : 0 < iv
      · rw [dite_eq_left hi0, dite_eq_left hin, symmTridiag_sub t s hiv hi0,
          symmTridiag_sup t s hiv hin, hB, hB, hB]
        dsimp only
        have hle1 : iv - 1 ≤ jv := by omega
        have hle2 : iv ≤ jv := by omega
        have hle3 : iv + 1 ≤ jv := by omega
        simp only [hle1, hle2, hle3, ↓reduceIte]
        have hidx1 : iv - 1 + jv = iv + jv - 1 := by omega
        have hidx2 : iv + jv = (iv + jv - 1) + 1 := by omega
        have hidx3 : iv + 1 + jv = (iv + jv - 1) + 2 := by omega
        have hpow1 : (-1 : ℝ) ^ (iv - 1 + jv) = (-1 : ℝ) ^ (iv + jv - 1) :=
          congrArg _ hidx1
        have hpow2 : (-1 : ℝ) ^ (iv + jv) = - (-1 : ℝ) ^ (iv + jv - 1) := by
          have hstep : (-1 : ℝ) ^ (iv + jv) = (-1 : ℝ) ^ ((iv + jv - 1) + 1) :=
            congrArg _ hidx2
          rw [hstep, pow_succ]
          ring
        have hpow3 : (-1 : ℝ) ^ (iv + 1 + jv) = (-1 : ℝ) ^ (iv + jv - 1) := by
          have hstep : (-1 : ℝ) ^ (iv + 1 + jv) = (-1 : ℝ) ^ ((iv + jv - 1) + 2) :=
            congrArg _ hidx3
          rw [hstep, pow_add]
          norm_num
        have hs1 : s ^ (jv - (iv - 1)) = s ^ (jv - (iv + 1)) * s ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hs2 : s ^ (jv - iv) = s ^ (jv - (iv + 1)) * s := by
          rw [← pow_succ]; congr 1; omega
        have hrec : thetaRec t s (iv + 1) =
            t * thetaRec t s iv - s ^ 2 * thetaRec t s (iv - 1) := by
          have := thetaRec_add_two t s (iv - 1)
          rwa [show iv - 1 + 1 = iv by omega, show iv - 1 + 2 = iv + 1 by omega] at this
        rw [hpow1, hpow2, hpow3, hs1, hs2, hrec]
        ring
      · rw [dite_eq_right hi0, dite_eq_left hin, add_zero, symmTridiag_sup t s hiv hin, hB, hB]
        dsimp only
        have hi_eq : iv = 0 := by omega
        subst hi_eq
        have hj1 : 1 ≤ jv := by omega
        simp only [zero_add, Nat.zero_le, hj1, ↓reduceIte, Nat.sub_zero, thetaRec_zero,
          thetaRec_one, mul_one]
        have hpow3 : (-1 : ℝ) ^ (1 + jv) = - (-1 : ℝ) ^ jv := by
          rw [add_comm, pow_succ]; ring
        have hs2 : s ^ jv = s * s ^ (jv - 1) := by
          have hsub : (jv - 1) + 1 = jv := Nat.sub_add_cancel hj1
          conv_lhs => rw [← hsub, pow_succ']
        rw [hpow3, hs2]
        ring
    · have hi0 : 0 < iv := by omega
      have hterm1 : thetaRec t s n * symmTridiagInv n t s ⟨iv - 1, by omega⟩ ⟨jv, hjv⟩ =
          (-1 : ℝ) ^ (jv + (iv - 1)) * s ^ (iv - 1 - jv) *
            thetaRec t s jv * thetaRec t s (n - 1 - (iv - 1)) := by
        rw [hB]
        dsimp only
        split_ifs with hle
        · have heq : iv - 1 = jv := by omega
          subst heq
          simp
        · rfl
      by_cases hin : iv + 1 < n
      · rw [dite_eq_left hi0, dite_eq_left hin, symmTridiag_sub t s hiv hi0,
          symmTridiag_sup t s hiv hin, hterm1, hB, hB]
        dsimp only
        have hnot1 : ¬ (iv ≤ jv) := by omega
        have hnot3 : ¬ (iv + 1 ≤ jv) := by omega
        simp only [hnot1, hnot3, ↓reduceIte]
        have hidx1 : jv + (iv - 1) = jv + iv - 1 := by omega
        have hidx2 : jv + iv = (jv + iv - 1) + 1 := by omega
        have hidx3 : jv + (iv + 1) = (jv + iv - 1) + 2 := by omega
        have hpow1 : (-1 : ℝ) ^ (jv + (iv - 1)) = (-1 : ℝ) ^ (jv + iv - 1) :=
          congrArg _ hidx1
        have hpow2 : (-1 : ℝ) ^ (jv + iv) = - (-1 : ℝ) ^ (jv + iv - 1) := by
          have hstep : (-1 : ℝ) ^ (jv + iv) = (-1 : ℝ) ^ ((jv + iv - 1) + 1) :=
            congrArg _ hidx2
          rw [hstep, pow_succ]
          ring
        have hpow3 : (-1 : ℝ) ^ (jv + (iv + 1)) = (-1 : ℝ) ^ (jv + iv - 1) := by
          have hstep : (-1 : ℝ) ^ (jv + (iv + 1)) = (-1 : ℝ) ^ ((jv + iv - 1) + 2) :=
            congrArg _ hidx3
          rw [hstep, pow_add]
          norm_num
        have hs2 : s ^ (iv - jv) = s ^ (iv - 1 - jv) * s := by
          rw [← pow_succ]; congr 1; omega
        have hs3 : s ^ (iv + 1 - jv) = s ^ (iv - 1 - jv) * s ^ 2 := by
          rw [← pow_add]; congr 1; omega
        have hrec : thetaRec t s (n - 1 - (iv - 1)) =
            t * thetaRec t s (n - 1 - iv) - s ^ 2 * thetaRec t s (n - 1 - (iv + 1)) := by
          have := thetaRec_add_two t s (n - 1 - (iv + 1))
          rwa [show n - 1 - (iv + 1) + 1 = n - 1 - iv by omega,
            show n - 1 - (iv + 1) + 2 = n - 1 - (iv - 1) by omega] at this
        rw [hpow1, hpow2, hpow3, hs2, hs3, hrec]
        ring
      · rw [dite_eq_left hi0, dite_eq_right hin, add_zero, symmTridiag_sub t s hiv hi0,
          hterm1, hB]
        dsimp only
        have hnot1 : ¬ (iv ≤ jv) := by omega
        simp only [hnot1, ↓reduceIte]
        have hn0 : n - 1 - iv = 0 := by omega
        have hn1 : n - 1 - (iv - 1) = 1 := by omega
        have hidx2 : jv + iv = (jv + (iv - 1)) + 1 := by omega
        have hpow2 : (-1 : ℝ) ^ (jv + iv) = - (-1 : ℝ) ^ (jv + (iv - 1)) := by
          have hstep : (-1 : ℝ) ^ (jv + iv) = (-1 : ℝ) ^ ((jv + (iv - 1)) + 1) :=
            congrArg _ hidx2
          rw [hstep, pow_succ]
          ring
        have hs2 : s ^ (iv - jv) = s * s ^ (iv - 1 - jv) := by
          have hsub : (iv - 1 - jv) + 1 = iv - jv := by omega
          conv_lhs => rw [← hsub, pow_succ']
        rw [hn0, hn1, thetaRec_zero, thetaRec_one, hpow2, hs2]
        ring

/-- Right-inverse identity `symmTridiag n t s * symmTridiagInv n t s = 1` when `θ_n(t, s) ≠ 0`. -/
theorem symmTridiag_mul_symmTridiagInv {n : ℕ} {t s : ℝ} (hdet : thetaRec t s n ≠ 0) :
    symmTridiag n t s * symmTridiagInv n t s = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h := symmTridiag_mul_symmTridiagInv_mul_theta n t s hdet i j
  have hsum :
      (∑ k : Fin n, symmTridiag n t s i k * (thetaRec t s n * symmTridiagInv n t s k j)) =
        thetaRec t s n * ∑ k : Fin n, symmTridiag n t s i k * symmTridiagInv n t s k j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum] at h
  split_ifs at h ⊢
  · exact mul_left_cancel₀ hdet (h.trans (mul_one _).symm)
  · exact (mul_eq_zero.mp h).resolve_left hdet

/-- Explicit matrix inverse `(symmTridiag n t s)⁻¹ = symmTridiagInv n t s` when `θ_n(t, s) ≠ 0`. -/
theorem inv_symmTridiag_eq {n : ℕ} {t s : ℝ} (hdet : thetaRec t s n ≠ 0) :
    (symmTridiag n t s)⁻¹ = symmTridiagInv n t s :=
  Matrix.inv_eq_right_inv (symmTridiag_mul_symmTridiagInv hdet)

/-- Top-left corner entry `(0, 0)` of `symmTridiagInv n t s` for `0 < n`. -/
theorem symmTridiagInv_zero_zero {n : ℕ} (hn : 0 < n) (t s : ℝ) :
    symmTridiagInv n t s ⟨0, hn⟩ ⟨0, hn⟩ = thetaRec t s (n - 1) / thetaRec t s n := by
  simp [symmTridiagInv_apply]

/-- Bottom-right corner entry `(n - 1, n - 1)` of `symmTridiagInv n t s` for `0 < n`. -/
theorem symmTridiagInv_last_last {n : ℕ} (hn : 0 < n) (t s : ℝ) :
    symmTridiagInv n t s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      thetaRec t s (n - 1) / thetaRec t s n := by
  rw [symmTridiagInv_apply]
  simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, thetaRec_zero, mul_one]
  have hpow : (-1 : ℝ) ^ (n - 1 + (n - 1)) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [hpow, one_mul]

/-- Large-`n` limit of the corner inverse entry `θ_{n - 1}(t, s) / θ_n(t, s)` when `2 * |s| < t`. -/
theorem tendsto_thetaRec_ratio {t s : ℝ} (ht : 2 * |s| < t) :
    Filter.Tendsto (fun n : ℕ ↦ thetaRec t s (n - 1) / thetaRec t s n)
      Filter.atTop (nhds (2 / (t + Real.sqrt (t ^ 2 - 4 * s ^ 2)))) := by
  obtain ⟨hdisc, ht_pos, hD_pos, _, hD_le⟩ := discriminant_props_of_two_mul_abs_lt ht
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  set r : ℝ := (t - D) / (t + D)
  have hr_nonneg : 0 ≤ r := div_nonneg (sub_nonneg.mpr hD_le) (by linarith)
  have hr_lt_one : r < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have htD_ne : t + D ≠ 0 := by linarith
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ 1 - r ^ n) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one)
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ 1 - r ^ (n + 1)) Filter.atTop (nhds 1) :=
    hlim1.comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_quot : Filter.Tendsto (fun n : ℕ ↦ (2 / (t + D)) * ((1 - r ^ n) / (1 - r ^ (n + 1))))
      Filter.atTop (nhds (2 / (t + D))) := by
    simpa using tendsto_const_nhds.mul (hlim1.div hlim2 one_ne_zero)
  refine hlim_quot.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hnum := thetaRec_eq_closedForm hdisc (n - 1)
  have hden := thetaRec_eq_closedForm hdisc n
  have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
  rw [hn1] at hnum
  rw [hnum, hden]
  change (2 / (t + D)) * ((1 - r ^ n) / (1 - r ^ (n + 1))) =
      ((t + D) ^ n - (t - D) ^ n) / (2 ^ n * D) /
        (((t + D) ^ (n + 1) - (t - D) ^ (n + 1)) / (2 ^ (n + 1) * D))
  have hr_pow : ∀ k : ℕ, (t - D) ^ k = (t + D) ^ k * r ^ k := by
    intro k
    dsimp [r]
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ htD_ne)]
  have h1r_ne : 1 - r ^ (n + 1) ≠ 0 := by
    have hrpow_lt : r ^ (n + 1) < 1 := pow_lt_one₀ hr_nonneg hr_lt_one (Nat.succ_ne_zero n)
    linarith
  rw [hr_pow n, hr_pow (n + 1)]
  field_simp [htD_ne, hD_pos.ne', h1r_ne]
  ring

end SymmTridiagInverse

/-! ### 3. Quadratic form with the all-ones vector (repaired Eq. (17) & asymptotics) -/

section AllOnesQuadForm

/-- Sum of all entries `1ᵀ M 1 = ∑ i, ∑ j, M i j` of an `n × n` real matrix `M`. -/
def allOnesQuadForm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, M i j

/-- Definitional equation for `allOnesQuadForm`. -/
theorem allOnesQuadForm_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    allOnesQuadForm M = ∑ i : Fin n, ∑ j : Fin n, M i j := rfl

/-- Transposing a matrix preserves its all-ones quadratic form. -/
@[simp]
theorem allOnesQuadForm_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    allOnesQuadForm Mᵀ = allOnesQuadForm M := by
  simp only [allOnesQuadForm_def, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem symmTridiag_mulVec_ones {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) (i : Fin n) :
    (symmTridiag n t s).mulVec (fun _ ↦ 1) i =
      (t + 2 * s) - s * ((if (i : ℕ) = 0 then 1 else 0) + (if (i : ℕ) = n - 1 then 1 else 0)) := by
  obtain ⟨iv, hiv⟩ := i
  rw [Matrix.mulVec, dotProduct, sum_fin_tridiag_support hiv _ (fun j hj0 hj1 hj2 ↦ by
    rw [symmTridiag_apply, ite_eq_right hj0.symm,
      ite_eq_right (not_or.mpr ⟨hj2, hj1⟩), zero_mul]), symmTridiag_diag, mul_one]
  by_cases hi0 : iv = 0
  · rw [dite_eq_right (by omega), dite_eq_left (by omega),
      symmTridiag_sup t s hiv (by omega), mul_one]
    dsimp only; simp only [hi0, show (0 : ℕ) ≠ n - 1 by omega, ↓reduceIte]; ring
  · by_cases hil : iv = n - 1
    · rw [dite_eq_left (by omega), dite_eq_right (by omega),
        symmTridiag_sub t s hiv (by omega), mul_one]
      dsimp only; simp only [hil, show n - 1 ≠ 0 by omega, ↓reduceIte]; ring
    · rw [dite_eq_left (by omega), dite_eq_left (by omega),
        symmTridiag_sub t s hiv (by omega), symmTridiag_sup t s hiv (by omega), mul_one]
      dsimp only; simp only [hi0, hil, ↓reduceIte]; ring

private theorem sum_symmTridiagInv_col_zero {n : ℕ} (hn : 0 < n) (t s : ℝ) :
    (∑ i : Fin n, symmTridiagInv n t s i ⟨0, hn⟩) =
      (∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) / thetaRec t s n := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symmTridiagInv_apply]
  by_cases hi0 : (i : ℕ) = 0
  · simp [hi0, div_eq_mul_inv]
  · simp only [show ¬ ((i : ℕ) ≤ 0) by omega, ↓reduceIte, zero_add, Nat.sub_zero,
      thetaRec_zero, mul_one, div_eq_mul_inv]
    rw [neg_pow]; ring

private theorem sum_symmTridiagInv_col_last {n : ℕ} (hn : 0 < n) (t s : ℝ) :
    (∑ i : Fin n, symmTridiagInv n t s i ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) =
      (∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) / thetaRec t s n := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  rw [← Equiv.sum_comp (Fin.revPerm)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [symmTridiagInv_apply]
  have hrev_val : (Fin.revPerm i : ℕ) = n - 1 - (i : ℕ) := by
    change (i.rev : ℕ) = n - 1 - (i : ℕ); rw [Fin.val_rev]; omega
  simp only [show (Fin.revPerm i : ℕ) ≤ n - 1 by omega, ↓reduceIte, div_eq_mul_inv]
  have hpow : (-1 : ℝ) ^ ((n - 1 - (i : ℕ)) + (n - 1)) = (-1 : ℝ) ^ (i : ℕ) := by
    rw [show (n - 1 - (i : ℕ)) + (n - 1) = 2 * (n - 1 - (i : ℕ)) + (i : ℕ) by omega,
      pow_add, pow_mul]
    norm_num
  rw [hrev_val, show n - 1 - (n - 1 - (i : ℕ)) = (i : ℕ) by omega, Nat.sub_self, hpow,
    thetaRec_zero, mul_one, neg_pow]
  ring

private theorem allOnesQuadForm_symmTridiagInv_eq_sum {n : ℕ} (hn : 2 ≤ n) {t s : ℝ}
    (ht2s : t + 2 * s ≠ 0) (hdet : thetaRec t s n ≠ 0) :
    allOnesQuadForm (symmTridiagInv n t s) =
      (n : ℝ) / (t + 2 * s) +
        (2 * s * ∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) /
          ((t + 2 * s) * thetaRec t s n) := by
  have hn_pos : 0 < n := by omega
  have hinv_left : symmTridiagInv n t s * symmTridiag n t s = 1 := by
    rw [← symmTridiagInv_transpose, ← symmTridiag_transpose, ← Matrix.transpose_mul,
      symmTridiag_mul_symmTridiagInv hdet, Matrix.transpose_one]
  have hones : ∀ i : Fin n,
      (symmTridiagInv n t s).mulVec ((symmTridiag n t s).mulVec (fun _ ↦ 1)) i = 1 := by
    intro i
    rw [Matrix.mulVec_mulVec, hinv_left, Matrix.one_mulVec]
  have hrow : ∀ i : Fin n,
      (t + 2 * s) * (∑ j : Fin n, symmTridiagInv n t s i j) -
        s * (symmTridiagInv n t s i ⟨0, hn_pos⟩ +
          symmTridiagInv n t s i ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩) = 1 := by
    intro i
    have hi := hones i
    rw [Matrix.mulVec, dotProduct] at hi
    simp_rw [symmTridiag_mulVec_ones hn t s] at hi
    have hsplit :
        (∑ j : Fin n, symmTridiagInv n t s i j *
          ((t + 2 * s) - s * ((if (j : ℕ) = 0 then 1 else 0) +
            (if (j : ℕ) = n - 1 then 1 else 0)))) =
        (t + 2 * s) * (∑ j : Fin n, symmTridiagInv n t s i j) -
          s * (∑ j : Fin n, if (j : ℕ) = 0 then symmTridiagInv n t s i j else 0) -
          s * (∑ j : Fin n, if (j : ℕ) = n - 1 then symmTridiagInv n t s i j else 0) := by
      have hterm : ∀ j : Fin n,
          symmTridiagInv n t s i j *
            ((t + 2 * s) - s * ((if (j : ℕ) = 0 then 1 else 0) +
              (if (j : ℕ) = n - 1 then 1 else 0))) =
          (t + 2 * s) * symmTridiagInv n t s i j -
            s * (if (j : ℕ) = 0 then symmTridiagInv n t s i j else 0) -
            s * (if (j : ℕ) = n - 1 then symmTridiagInv n t s i j else 0) := by
        intro j; split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hz : (∑ j : Fin n, if (j : ℕ) = 0 then symmTridiagInv n t s i j else 0) =
        symmTridiagInv n t s i ⟨0, hn_pos⟩ := by
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
      · simp
      · intro j _ hj; have : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hl : (∑ j : Fin n, if (j : ℕ) = n - 1 then symmTridiagInv n t s i j else 0) =
        symmTridiagInv n t s i ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩ := by
      rw [Finset.sum_eq_single ⟨n - 1, Nat.sub_lt hn_pos zero_lt_one⟩]
      · simp
      · intro j _ hj; have : (j : ℕ) ≠ n - 1 := fun h ↦ hj (Fin.ext h); simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsplit, hz, hl] at hi
    linarith
  have hsum_rows := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ ↦ hrow i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hsum_rows
  rw [← allOnesQuadForm_def, sum_symmTridiagInv_col_zero hn_pos t s,
    sum_symmTridiagInv_col_last hn_pos t s] at hsum_rows
  have hsolve : (t + 2 * s) * allOnesQuadForm (symmTridiagInv n t s) =
      (n : ℝ) + 2 * s * (∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) /
        thetaRec t s n := by
    ring_nf at hsum_rows ⊢
    linarith
  refine mul_left_cancel₀ ht2s ?_
  calc
    (t + 2 * s) * allOnesQuadForm (symmTridiagInv n t s) =
        (n : ℝ) + 2 * s * (∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) /
          thetaRec t s n := hsolve
    _ = (t + 2 * s) * ((n : ℝ) / (t + 2 * s) +
          (2 * s * ∑ k ∈ Finset.range n, (-s) ^ k * thetaRec t s (n - 1 - k)) /
            ((t + 2 * s) * thetaRec t s n)) := by
        field_simp [ht2s, hdet]

private theorem geom_sum_neg_mul_pow (a s : ℝ) (n : ℕ) :
    (a + s) * (∑ k ∈ Finset.range n, (-s) ^ k * a ^ (n - k)) = a * (a ^ n - (-s) ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hm_sub : m + 1 - m = 1 := by omega
    have hsplit :
        (∑ k ∈ Finset.range m, (-s) ^ k * a ^ (m + 1 - k)) =
          a * ∑ k ∈ Finset.range m, (-s) ^ k * a ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [show m + 1 - k = (m - k) + 1 by omega, pow_succ]
      ring
    rw [hm_sub, pow_one, hsplit]
    calc
      (a + s) * (a * (∑ k ∈ Finset.range m, (-s) ^ k * a ^ (m - k)) + (-s) ^ m * a) =
          a * ((a + s) * ∑ k ∈ Finset.range m, (-s) ^ k * a ^ (m - k)) +
            (a + s) * (-s) ^ m * a := by ring
      _ = a * (a * (a ^ m - (-s) ^ m)) + (a + s) * (-s) ^ m * a := by rw [ih]
      _ = a * (a ^ (m + 1) - (-s) ^ (m + 1)) := by
        rw [pow_succ a m, pow_succ (-s) m]
        ring

/-- Exact closed-form quadratic form `1ᵀ (symmTridiag n t s)⁻¹ 1` (repaired Eq. (17)). -/
theorem allOnesQuadForm_symmTridiagInv {n : ℕ} {t s : ℝ} (hdisc : 4 * s ^ 2 < t ^ 2)
    (ht2s : t + 2 * s ≠ 0) (hdet : thetaRec t s n ≠ 0) :
    allOnesQuadForm (symmTridiagInv n t s) =
      (n : ℝ) / (t + 2 * s) +
        (s / (2 ^ n * (t + 2 * s) ^ 2 * Real.sqrt (t ^ 2 - 4 * s ^ 2) * thetaRec t s n)) *
          ((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * Real.sqrt (t ^ 2 - 4 * s ^ 2) +
            (t + Real.sqrt (t ^ 2 - 4 * s ^ 2)) ^ n *
              (t + 2 * s + Real.sqrt (t ^ 2 - 4 * s ^ 2)) -
            (t - Real.sqrt (t ^ 2 - 4 * s ^ 2)) ^ n *
              (t + 2 * s - Real.sqrt (t ^ 2 - 4 * s ^ 2))) := by
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hD_sq : D ^ 2 = t ^ 2 - 4 * s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  cases n with
  | zero =>
    rw [allOnesQuadForm_def]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.cast_zero, zero_div, zero_add, pow_zero,
      pow_one, mul_one]
    ring
  | succ m =>
    cases m with
    | zero =>
      rw [allOnesQuadForm_def, Fin.sum_univ_one, Fin.sum_univ_one, symmTridiagInv_apply]
      simp only [le_refl, ↓reduceIte, Fin.val_zero, add_zero, Nat.sub_self, pow_zero, thetaRec_zero,
        thetaRec_one, mul_one, zero_add, Nat.cast_one, pow_one]
      have ht_ne : t ≠ 0 := by simpa using hdet
      field_simp [ht_ne, ht2s, hD_pos.ne']
      ring_nf
    | succ k =>
      have hn2 : 2 ≤ k + 2 := by omega
      rw [allOnesQuadForm_symmTridiagInv_eq_sum hn2 ht2s hdet]
      congr 1
      by_cases hs : s = 0
      · simp [hs]
      · set α : ℝ := (t + D) / 2
        set β : ℝ := (t - D) / 2
        have hfactors : (t + 2 * s + D) * (t + 2 * s - D) = 4 * s * (t + 2 * s) := by
          calc
            (t + 2 * s + D) * (t + 2 * s - D) = (t + 2 * s) ^ 2 - D ^ 2 := by ring
            _ = (t + 2 * s) ^ 2 - (t ^ 2 - 4 * s ^ 2) := by rw [hD_sq]
            _ = 4 * s * (t + 2 * s) := by ring
        have hsum_closed :
            D * ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j) =
              (∑ j ∈ Finset.range (k + 2), (-s) ^ j * α ^ (k + 2 - j)) -
                (∑ j ∈ Finset.range (k + 2), (-s) ^ j * β ^ (k + 2 - j)) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjm : j < k + 2 := Finset.mem_range.mp hj
          rw [thetaRec_eq_closedForm hdisc]
          have hsub_idx : k + 2 - 1 - j + 1 = k + 2 - j := by omega
          rw [hsub_idx]
          change D * ((-s) ^ j * (((t + D) ^ (k + 2 - j) - (t - D) ^ (k + 2 - j)) /
              (2 ^ (k + 2 - j) * D))) =
            (-s) ^ j * α ^ (k + 2 - j) - (-s) ^ j * β ^ (k + 2 - j)
          have hpow_α : α ^ (k + 2 - j) = (t + D) ^ (k + 2 - j) / 2 ^ (k + 2 - j) := by
            dsimp [α]; rw [div_pow]
          have hpow_β : β ^ (k + 2 - j) = (t - D) ^ (k + 2 - j) / 2 ^ (k + 2 - j) := by
            dsimp [β]; rw [div_pow]
          rw [hpow_α, hpow_β]
          calc
            D * ((-s) ^ j * (((t + D) ^ (k + 2 - j) - (t - D) ^ (k + 2 - j)) /
                (2 ^ (k + 2 - j) * D))) =
              (-s) ^ j * ((D * ((t + D) ^ (k + 2 - j) - (t - D) ^ (k + 2 - j))) /
                (D * 2 ^ (k + 2 - j))) := by ring
            _ = (-s) ^ j * (((t + D) ^ (k + 2 - j) - (t - D) ^ (k + 2 - j)) / 2 ^ (k + 2 - j)) := by
              rw [mul_div_mul_left _ _ hD_pos.ne']
            _ = (-s) ^ j * ((t + D) ^ (k + 2 - j) / 2 ^ (k + 2 - j)) -
                  (-s) ^ j * ((t - D) ^ (k + 2 - j) / 2 ^ (k + 2 - j)) := by
              rw [sub_div, mul_sub]
        have hgeom1 := geom_sum_neg_mul_pow α s (k + 2)
        have hgeom2 := geom_sum_neg_mul_pow β s (k + 2)
        have hα_prod : α * (β + s) = s * (t + 2 * s + D) / 2 := by
          calc
            α * (β + s) = ((t ^ 2 - D ^ 2) + 2 * s * (t + D)) / 4 := by dsimp [α, β]; ring
            _ = s * (t + 2 * s + D) / 2 := by rw [hD_sq]; ring
        have hβ_prod : β * (α + s) = s * (t + 2 * s - D) / 2 := by
          calc
            β * (α + s) = ((t ^ 2 - D ^ 2) + 2 * s * (t - D)) / 4 := by dsimp [α, β]; ring
            _ = s * (t + 2 * s - D) / 2 := by rw [hD_sq]; ring
        have h4_prod : 4 * (α + s) * (β + s) = 4 * s * (t + 2 * s) := by
          have : 4 * (α + s) * (β + s) = (t + 2 * s + D) * (t + 2 * s - D) := by
            dsimp [α, β]; ring
          rw [this, hfactors]
        have hmaster :
            4 * s * (t + 2 * s) * D *
              ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j) =
            (2 * s / 2 ^ (k + 2)) *
              ((-1 : ℝ) ^ (k + 2 + 1) * 2 ^ (k + 2 + 1) * s ^ (k + 2) * D +
                (t + D) ^ (k + 2) * (t + 2 * s + D) -
                (t - D) ^ (k + 2) * (t + 2 * s - D)) := by
          calc
            4 * s * (t + 2 * s) * D *
                ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j) =
              (4 * (α + s) * (β + s)) *
                (D * ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j)) := by
              rw [h4_prod]; ring
            _ = 4 * (β + s) *
                  ((α + s) * ∑ j ∈ Finset.range (k + 2), (-s) ^ j * α ^ (k + 2 - j)) -
                4 * (α + s) *
                  ((β + s) * ∑ j ∈ Finset.range (k + 2), (-s) ^ j * β ^ (k + 2 - j)) := by
              rw [hsum_closed]; ring
            _ = 4 * (β + s) * (α * (α ^ (k + 2) - (-s) ^ (k + 2))) -
                4 * (α + s) * (β * (β ^ (k + 2) - (-s) ^ (k + 2))) := by rw [hgeom1, hgeom2]
            _ = 4 * (α * (β + s)) * α ^ (k + 2) - 4 * (β * (α + s)) * β ^ (k + 2) -
                4 * (α * (β + s) - β * (α + s)) * (-s) ^ (k + 2) := by ring
            _ = 2 * s * (t + 2 * s + D) * ((t + D) / 2) ^ (k + 2) -
                2 * s * (t + 2 * s - D) * ((t - D) / 2) ^ (k + 2) -
                4 * s * D * (-s) ^ (k + 2) := by rw [hα_prod, hβ_prod]; dsimp [α, β]; ring
            _ = (2 * s / 2 ^ (k + 2)) *
                ((-1 : ℝ) ^ (k + 2 + 1) * 2 ^ (k + 2 + 1) * s ^ (k + 2) * D +
                  (t + D) ^ (k + 2) * (t + 2 * s + D) -
                  (t - D) ^ (k + 2) * (t + 2 * s - D)) := by
              rw [div_pow, div_pow, neg_pow, pow_succ (-1 : ℝ) (k + 2),
                pow_succ (2 : ℝ) (k + 2)]
              field_simp [pow_ne_zero (k + 2) (two_ne_zero (α := ℝ))]
              ring
        have h2pow_ne : (2 : ℝ) ^ (k + 2) ≠ 0 := pow_ne_zero _ two_ne_zero
        have hcommon_ne : 2 * (t + 2 * s) ^ 2 * D * thetaRec t s (k + 2) ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht2s)) hD_pos.ne') hdet
        refine mul_right_cancel₀ hcommon_ne ?_
        calc
          (2 * s * ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j)) /
              ((t + 2 * s) * thetaRec t s (k + 2)) *
              (2 * (t + 2 * s) ^ 2 * D * thetaRec t s (k + 2)) =
            4 * s * (t + 2 * s) * D *
              ∑ j ∈ Finset.range (k + 2), (-s) ^ j * thetaRec t s (k + 2 - 1 - j) := by
            field_simp [ht2s, hdet]
            ring
          _ = (2 * s / 2 ^ (k + 2)) *
                ((-1 : ℝ) ^ (k + 2 + 1) * 2 ^ (k + 2 + 1) * s ^ (k + 2) * D +
                  (t + D) ^ (k + 2) * (t + 2 * s + D) -
                  (t - D) ^ (k + 2) * (t + 2 * s - D)) := hmaster
          _ = (s / (2 ^ (k + 2) * (t + 2 * s) ^ 2 * D * thetaRec t s (k + 2))) *
                ((-1 : ℝ) ^ (k + 2 + 1) * 2 ^ (k + 2 + 1) * s ^ (k + 2) * D +
                  (t + D) ^ (k + 2) * (t + 2 * s + D) -
                  (t - D) ^ (k + 2) * (t + 2 * s - D)) *
                (2 * (t + 2 * s) ^ 2 * D * thetaRec t s (k + 2)) := by
            field_simp [h2pow_ne, ht2s, hD_pos.ne', hdet]

/-- Exact `n = 2` specialization `1ᵀ (symmTridiag 2 t s)⁻¹ 1 = 2 / (t + s)`. -/
theorem allOnesQuadForm_symmTridiagInv_two {t s : ℝ} (hps : t + s ≠ 0) (hms : t - s ≠ 0) :
    allOnesQuadForm (symmTridiagInv 2 t s) = 2 / (t + s) := by
  rw [allOnesQuadForm_def]
  simp_rw [Fin.sum_univ_two]
  have hnot : ¬ (1 ≤ 0) := by decide
  simp only [symmTridiagInv_apply, Fin.val_zero, Fin.val_one, le_refl, zero_le_one, hnot,
    ↓reduceIte, Nat.sub_zero, Nat.sub_self, zero_add, add_zero, pow_zero, pow_one, thetaRec_zero,
    thetaRec_one, mul_one]
  have hθ2 : thetaRec t s 2 = (t + s) * (t - s) := by
    rw [thetaRec_add_two, thetaRec_one, thetaRec_zero]; ring
  rw [hθ2]
  field_simp [hps, hms]
  rw [thetaRec_one]
  ring

private theorem two_pow_mul_thetaRec_ge_pow {t s : ℝ} (ht : 2 * |s| < t) (n : ℕ) :
    (t + Real.sqrt (t ^ 2 - 4 * s ^ 2)) ^ n ≤ 2 ^ n * thetaRec t s n := by
  obtain ⟨hdisc, ht_pos, hD_pos, _, hD_le⟩ := discriminant_props_of_two_mul_abs_lt ht
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  rw [thetaRec_eq_closedForm hdisc]
  have hgeom : (t + D) ^ (n + 1) - (t - D) ^ (n + 1) =
      2 * D * ∑ k ∈ Finset.range (n + 1), (t + D) ^ k * (t - D) ^ (n - k) := by
    have := geom_sum₂_mul (t + D) (t - D) (n + 1)
    have hdiff : (t + D) - (t - D) = 2 * D := by ring
    have hsub : ∀ k ∈ Finset.range (n + 1), n + 1 - 1 - k = n - k := by
      intro k _; omega
    rw [hdiff, Finset.sum_congr rfl fun k hk ↦ by rw [hsub k hk]] at this
    linarith
  rw [hgeom]
  have hsum_ge : (t + D) ^ n ≤ ∑ k ∈ Finset.range (n + 1), (t + D) ^ k * (t - D) ^ (n - k) := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hnonneg : 0 ≤ ∑ k ∈ Finset.range n, (t + D) ^ k * (t - D) ^ (n - k) :=
      Finset.sum_nonneg fun k _ ↦
        mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
    linarith
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  calc
    (t + D) ^ n ≤ ∑ k ∈ Finset.range (n + 1), (t + D) ^ k * (t - D) ^ (n - k) := hsum_ge
    _ = 2 ^ n * ((2 * D * ∑ k ∈ Finset.range (n + 1), (t + D) ^ k * (t - D) ^ (n - k)) /
          (2 ^ (n + 1) * D)) := by
      rw [pow_succ (2 : ℝ) n]
      field_simp [h2pow_ne, hD_pos.ne']

/-- Large-`n` `O(1)` error bound for `1ᵀ (symmTridiag n t s)⁻¹ 1 - n / (t + 2 * s)` when
`2 * |s| < t` (repaired asymptotic of Eq. (17)). -/
theorem allOnesQuadForm_symmTridiagInv_isBigO {t s : ℝ} (ht : 2 * |s| < t) :
    (fun n : ℕ ↦ allOnesQuadForm (symmTridiagInv n t s) - (n : ℝ) / (t + 2 * s))
      =O[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  have hdisc : 4 * s ^ 2 < t ^ 2 := four_mul_sq_lt_sq_of_two_mul_abs_lt ht
  have ht_pos : 0 < t := (by positivity : (0 : ℝ) ≤ 2 * |s|).trans_lt ht
  have ht2s_pos : 0 < t + 2 * s := by
    have : -|s| ≤ s := neg_abs_le s
    linarith
  set D : ℝ := Real.sqrt (t ^ 2 - 4 * s ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hdisc)
  have hD_sq : D ^ 2 = t ^ 2 - 4 * s ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdisc.le)
  have hD_le : D ≤ t := by nlinarith [sq_nonneg s]
  set C : ℝ := (|s| / ((t + 2 * s) ^ 2 * D)) * (2 * D + |t + 2 * s + D| + |t + 2 * s - D|)
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun n ↦ ?_)
  have hdet : thetaRec t s n ≠ 0 := (thetaRec_pos_of_two_mul_abs_lt ht n).ne'
  rw [allOnesQuadForm_symmTridiagInv hdisc ht2s_pos.ne' hdet]
  have h2pow_ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsub :
      (n : ℝ) / (t + 2 * s) +
        (s / (2 ^ n * (t + 2 * s) ^ 2 * D * thetaRec t s n)) *
          ((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
            (t + D) ^ n * (t + 2 * s + D) -
            (t - D) ^ n * (t + 2 * s - D)) -
        (n : ℝ) / (t + 2 * s) =
      (s / ((t + 2 * s) ^ 2 * D)) *
        (((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
          (t + D) ^ n * (t + 2 * s + D) -
          (t - D) ^ n * (t + 2 * s - D)) / (2 ^ n * thetaRec t s n)) := by
    field_simp [ht2s_pos.ne', hD_pos.ne', hdet, h2pow_ne]
    ring
  rw [hsub, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_one, mul_one]
  have hden_pos : 0 < 2 ^ n * thetaRec t s n :=
    mul_pos (pow_pos two_pos n) (thetaRec_pos_of_two_mul_abs_lt ht n)
  have hden_ge : (t + D) ^ n ≤ 2 ^ n * thetaRec t s n := two_pow_mul_thetaRec_ge_pow ht n
  have hpow_pos : 0 < (t + D) ^ n := pow_pos (by linarith) n
  have h2s_le : 2 * |s| ≤ t + D := by linarith
  have htmD_le : t - D ≤ t + D := by linarith
  have h1 : |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D| / (2 ^ n * thetaRec t s n) ≤ 2 * D := by
    have habs : |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D| = 2 * D * (2 * |s|) ^ n := by
      rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (pow_pos two_pos _), abs_pow, abs_of_pos hD_pos, pow_succ (2 : ℝ) n, mul_pow]
      ring
    rw [habs, div_le_iff₀ hden_pos]
    calc
      2 * D * (2 * |s|) ^ n ≤ 2 * D * (t + D) ^ n := by gcongr
      _ ≤ 2 * D * (2 ^ n * thetaRec t s n) := by gcongr
  have h2 : |(t + D) ^ n * (t + 2 * s + D)| / (2 ^ n * thetaRec t s n) ≤ |t + 2 * s + D| := by
    rw [abs_mul, abs_of_pos hpow_pos, div_le_iff₀ hden_pos]
    calc
      (t + D) ^ n * |t + 2 * s + D| ≤ (2 ^ n * thetaRec t s n) * |t + 2 * s + D| :=
        mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
      _ = |t + 2 * s + D| * (2 ^ n * thetaRec t s n) := mul_comm _ _
  have h3 : |(t - D) ^ n * (t + 2 * s - D)| / (2 ^ n * thetaRec t s n) ≤ |t + 2 * s - D| := by
    rw [abs_mul, abs_pow, abs_of_nonneg (sub_nonneg.mpr hD_le), div_le_iff₀ hden_pos]
    calc
      (t - D) ^ n * |t + 2 * s - D| ≤ (t + D) ^ n * |t + 2 * s - D| := by gcongr
      _ ≤ (2 ^ n * thetaRec t s n) * |t + 2 * s - D| :=
        mul_le_mul_of_nonneg_right hden_ge (abs_nonneg _)
      _ = |t + 2 * s - D| * (2 ^ n * thetaRec t s n) := mul_comm _ _
  have hnum_le :
      |((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
        (t + D) ^ n * (t + 2 * s + D) -
        (t - D) ^ n * (t + 2 * s - D)) / (2 ^ n * thetaRec t s n)| ≤
      2 * D + |t + 2 * s + D| + |t + 2 * s - D| := by
    rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have htri :
        |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
          (t + D) ^ n * (t + 2 * s + D) -
          (t - D) ^ n * (t + 2 * s - D)| ≤
        |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D| +
          |(t + D) ^ n * (t + 2 * s + D)| +
          |(t - D) ^ n * (t + 2 * s - D)| := by
      calc
        |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
            (t + D) ^ n * (t + 2 * s + D) -
            (t - D) ^ n * (t + 2 * s - D)| ≤
          |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D +
            (t + D) ^ n * (t + 2 * s + D)| +
            |(t - D) ^ n * (t + 2 * s - D)| := abs_sub _ _
        _ ≤ |(-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D| +
              |(t + D) ^ n * (t + 2 * s + D)| +
              |(t - D) ^ n * (t + 2 * s - D)| := by
            linarith [abs_add_le ((-1 : ℝ) ^ (n + 1) * 2 ^ (n + 1) * s ^ n * D)
              ((t + D) ^ n * (t + 2 * s + D))]
    have h1' := (div_le_iff₀ hden_pos).mp h1
    have h2' := (div_le_iff₀ hden_pos).mp h2
    have h3' := (div_le_iff₀ hden_pos).mp h3
    linarith
  have hpre_eq : |s / ((t + 2 * s) ^ 2 * D)| = |s| / ((t + 2 * s) ^ 2 * D) := by
    rw [abs_div, abs_of_pos (mul_pos (sq_pos_of_pos ht2s_pos) hD_pos)]
  rw [hpre_eq]
  exact mul_le_mul_of_nonneg_left hnum_le (div_nonneg (abs_nonneg _)
    (mul_nonneg (sq_nonneg _) hD_pos.le))

end AllOnesQuadForm

/-! ### 4. Kac–Murdock–Szegő matrix, explicit inverse (Eq. (18)), and quadratic form (Eq. (19)) -/

section KMSMatrix

/-- The `n × n` Kac–Murdock–Szegő (KMS) covariance matrix with entries `σSq * γ ^ |i - j|`. -/
def kmsMatrix (n : ℕ) (σSq γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦ σSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Definitional equation for `kmsMatrix`. -/
theorem kmsMatrix_def (n : ℕ) (σSq γ : ℝ) :
    kmsMatrix n σSq γ =
      Matrix.of fun i j : Fin n ↦ σSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := rfl

/-- Entrywise evaluation of `kmsMatrix`. -/
@[simp]
theorem kmsMatrix_apply (n : ℕ) (σSq γ : ℝ) (i j : Fin n) :
    kmsMatrix n σSq γ i j = σSq * γ ^ Int.natAbs ((i : ℤ) - (j : ℤ)) := rfl

/-- Explicit tridiagonal inverse of the `n × n` Kac–Murdock–Szegő matrix (Eq. (18)). -/
noncomputable def kmsInv (n : ℕ) (σSq γ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  if n ≤ 1 then
    Matrix.of fun _ _ : Fin n ↦ 1 / σSq
  else
    Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then
        (1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
          (if (i : ℕ) = n - 1 then 1 else 0))) / (σSq * (1 - γ ^ 2))
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then
        -γ / (σSq * (1 - γ ^ 2))
      else
        0

/-- Definitional equation for `kmsInv`. -/
theorem kmsInv_def (n : ℕ) (σSq γ : ℝ) :
    kmsInv n σSq γ =
      if n ≤ 1 then
        Matrix.of fun _ _ : Fin n ↦ 1 / σSq
      else
        Matrix.of fun i j : Fin n ↦
          if (i : ℕ) = j then
            (1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
              (if (i : ℕ) = n - 1 then 1 else 0))) / (σSq * (1 - γ ^ 2))
          else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then
            -γ / (σSq * (1 - γ ^ 2))
          else
            0 := rfl

/-- Entrywise evaluation of `kmsInv` when `2 ≤ n`. -/
theorem kmsInv_apply_of_two_le {n : ℕ} (hn : 2 ≤ n) (σSq γ : ℝ) (i j : Fin n) :
    kmsInv n σSq γ i j =
      if (i : ℕ) = j then
        (1 + γ ^ 2 * (1 - (if (i : ℕ) = 0 then 1 else 0) -
          (if (i : ℕ) = n - 1 then 1 else 0))) / (σSq * (1 - γ ^ 2))
      else if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then
        -γ / (σSq * (1 - γ ^ 2))
      else
        0 := by
  have hnot : ¬ (n ≤ 1) := by omega
  simp [kmsInv_def, hnot]

/-- Right-inverse identity `kmsMatrix n σSq γ * kmsInv n σSq γ = 1` for `σSq ≠ 0` and
`1 - γ ^ 2 ≠ 0`. -/
theorem kmsMatrix_mul_kmsInv {n : ℕ} {σSq γ : ℝ} (hσ : σSq ≠ 0) (hγ : 1 - γ ^ 2 ≠ 0) :
    kmsMatrix n σSq γ * kmsInv n σSq γ = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · ext i; exact Fin.elim0 i
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hn1 : n ≤ 1
  · have hn_eq : n = 1 := by omega
    subst hn_eq
    simp [kmsInv_def, kmsMatrix_apply, Fin.eq_zero i, Fin.eq_zero j, mul_inv_cancel₀ hσ]
  · have hn2 : 2 ≤ n := by omega
    obtain ⟨iv, hiv⟩ := i
    obtain ⟨jv, hjv⟩ := j
    rw [sum_fin_tridiag_support hjv _ (fun k hk0 hk1 hk2 ↦ by
      rw [kmsInv_apply_of_two_le hn2, ite_eq_right hk0,
        ite_eq_right (not_or.mpr ⟨hk1, hk2⟩), mul_zero])]
    by_cases hj0 : 0 < jv <;> by_cases hjn : jv + 1 < n
    · rw [dite_eq_left hj0, dite_eq_left hjn]
      simp only [kmsMatrix_apply, kmsInv_apply_of_two_le hn2]
      have hj_ne0 : jv ≠ 0 := by omega
      have hj_nen : jv ≠ n - 1 := by omega
      have hne1 : ¬ (jv - 1 = jv) := by omega
      have hne2 : ¬ (jv + 1 = jv) := by omega
      have hord1 : jv - 1 + 1 = jv ∨ jv + 1 = jv - 1 := Or.inl (by omega)
      simp only [hj_ne0, hj_nen, hne1, hne2, hord1, or_true, ↓reduceIte, natAbs_sub_nat]
      by_cases hij : (⟨iv, hiv⟩ : Fin n) = ⟨jv, hjv⟩
      · have hijv : iv = jv := Fin.mk.inj hij
        subst hijv
        have hle1 : iv - 1 ≤ iv := by omega
        have hle2 : iv ≤ iv := le_rfl
        have hnot3 : ¬ (iv + 1 ≤ iv) := by omega
        simp only [hle1, hle2, hnot3, ↓reduceIte]
        have hd1 : iv - (iv - 1) = 1 := by omega
        have hd2 : iv - iv = 0 := Nat.sub_self _
        have hd3 : iv + 1 - iv = 1 := by omega
        rw [hd1, hd2, hd3]
        simp only [pow_one, pow_zero]
        field_simp [hσ, hγ]
        ring
      · have hne_ij : iv ≠ jv := fun h ↦ hij (Fin.ext h)
        simp only [hij, ↓reduceIte]
        rcases Nat.lt_or_gt_of_ne hne_ij with hlt | hgt
        · set m := jv - iv
          have hm1 : 1 ≤ m := by omega
          have hnot2 : ¬ (jv ≤ iv) := by omega
          have hnot3 : ¬ (jv + 1 ≤ iv) := by omega
          simp only [hnot2, hnot3, ↓reduceIte]
          have hgam1 : γ ^ (if jv - 1 ≤ iv then iv - (jv - 1) else jv - 1 - iv) = γ ^ (m - 1) := by
            split_ifs <;> · congr 1; omega
          have hd3 : jv + 1 - iv = m + 1 := by omega
          rw [hgam1, hd3]
          have hp2 : γ ^ m = γ ^ (m - 1) * γ := by rw [← pow_succ]; congr 1; omega
          have hp3 : γ ^ (m + 1) = γ ^ (m - 1) * γ ^ 2 := by rw [← pow_add]; congr 1; omega
          rw [hp2, hp3]
          field_simp [hσ, hγ]
          ring
        · set m := iv - jv
          have hm1 : 1 ≤ m := by omega
          have hle1 : jv - 1 ≤ iv := by omega
          have hle2 : jv ≤ iv := by omega
          have hle3 : jv + 1 ≤ iv := by omega
          simp only [hle1, hle2, hle3, ↓reduceIte]
          have hd1 : iv - (jv - 1) = m + 1 := by omega
          have hd3 : iv - (jv + 1) = m - 1 := by omega
          rw [hd1, hd3]
          have hp1 : γ ^ (m + 1) = γ ^ (m - 1) * γ ^ 2 := by rw [← pow_add]; congr 1; omega
          have hp2 : γ ^ m = γ ^ (m - 1) * γ := by rw [← pow_succ]; congr 1; omega
          rw [hp1, hp2]
          field_simp [hσ, hγ]
          ring
    · rw [dite_eq_left hj0, dite_eq_right hjn, add_zero]
      simp only [kmsMatrix_apply, kmsInv_apply_of_two_le hn2]
      have hj_eq : jv = n - 1 := by omega
      subst hj_eq
      have hj_ne0 : n - 1 ≠ 0 := by omega
      have hne1 : ¬ (n - 1 - 1 = n - 1) := by omega
      have hord1 : n - 1 - 1 + 1 = n - 1 ∨ n - 1 + 1 = n - 1 - 1 := Or.inl (by omega)
      simp only [hj_ne0, hne1, hord1, ↓reduceIte, natAbs_sub_nat]
      by_cases hij : (⟨iv, hiv⟩ : Fin n) = ⟨n - 1, hjv⟩
      · have hijv : iv = n - 1 := Fin.mk.inj hij
        subst hijv
        have hle1 : n - 1 - 1 ≤ n - 1 := by omega
        have hle2 : n - 1 ≤ n - 1 := le_rfl
        simp only [hle1, hle2, ↓reduceIte]
        have hd1 : n - 1 - (n - 1 - 1) = 1 := by omega
        have hd2 : n - 1 - (n - 1) = 0 := Nat.sub_self _
        rw [hd1, hd2]
        simp only [pow_one, pow_zero]
        field_simp [hσ, hγ]
        ring
      · have hne_ij : iv ≠ n - 1 := fun h ↦ hij (Fin.ext h)
        simp only [hij, ↓reduceIte]
        set m := (n - 1) - iv
        have hm1 : 1 ≤ m := by omega
        have hnot2 : ¬ (n - 1 ≤ iv) := by omega
        simp only [hnot2, ↓reduceIte]
        have hgam1 :
            γ ^ (if n - 1 - 1 ≤ iv then iv - (n - 1 - 1) else n - 1 - 1 - iv) = γ ^ (m - 1) := by
          split_ifs <;> · congr 1; omega
        rw [hgam1]
        have hp2 : γ ^ m = γ ^ (m - 1) * γ := by
          have hsub : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
          conv_lhs => rw [← hsub, pow_succ]
        rw [hp2]
        field_simp [hσ, hγ]
        ring
    · rw [dite_eq_right hj0, dite_eq_left hjn, add_zero]
      simp only [kmsMatrix_apply, kmsInv_apply_of_two_le hn2]
      have hj_eq : jv = 0 := by omega
      subst hj_eq
      have hj_nen : (0 : ℕ) ≠ n - 1 := by omega
      have hne2 : ¬ ((1 : ℕ) = 0) := by omega
      have hnot1 : ¬ (1 ≤ 0) := by decide
      simp only [hj_nen, hne2, or_true, ↓reduceIte, natAbs_sub_nat]
      by_cases hij : (⟨iv, hiv⟩ : Fin n) = ⟨0, hjv⟩
      · have hijv : iv = 0 := Fin.mk.inj hij
        subst hijv
        simp only [le_refl, zero_add, hnot1, ↓reduceIte, Nat.sub_self, Nat.sub_zero,
          pow_zero, pow_one]
        field_simp [hσ, hγ]
        ring
      · have hne_ij : iv ≠ 0 := fun h ↦ hij (Fin.ext h)
        simp only [hij, ↓reduceIte]
        set m := iv
        have hm1 : 1 ≤ m := by omega
        have hle1 : 0 ≤ m := Nat.zero_le _
        have hle2 : 0 + 1 ≤ m := by omega
        simp only [hle1, hle2, ↓reduceIte, Nat.sub_zero]
        have hp1 : γ ^ m = γ ^ (m - 1) * γ := by
          have hsub : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
          conv_lhs => rw [← hsub, pow_succ]
        rw [hp1]
        field_simp [hσ, hγ]
        ring
    · omega

/-- Explicit matrix inverse `(kmsMatrix n σSq γ)⁻¹ = kmsInv n σSq γ` for `σSq ≠ 0` and
`1 - γ ^ 2 ≠ 0`. -/
theorem inv_kmsMatrix_eq {n : ℕ} {σSq γ : ℝ} (hσ : σSq ≠ 0) (hγ : 1 - γ ^ 2 ≠ 0) :
    (kmsMatrix n σSq γ)⁻¹ = kmsInv n σSq γ :=
  Matrix.inv_eq_right_inv (kmsMatrix_mul_kmsInv hσ hγ)

/-- Quadratic form `1ᵀ (kmsMatrix n σSq γ)⁻¹ 1 = (n * (1 - γ) + 2 * γ) / (σSq * (1 + γ))` for
`1 ≤ n` (Eq. (19)). -/
theorem allOnesQuadForm_kmsInv {n : ℕ} (hn : 1 ≤ n) {σSq γ : ℝ} (hσ : σSq ≠ 0)
    (hγ : 1 - γ ^ 2 ≠ 0) :
    allOnesQuadForm (kmsInv n σSq γ) = ((n : ℝ) * (1 - γ) + 2 * γ) / (σSq * (1 + γ)) := by
  have h1mγ : 1 - γ ≠ 0 := fun h ↦ hγ (by nlinarith)
  have h1pγ : 1 + γ ≠ 0 := fun h ↦ hγ (by nlinarith)
  by_cases hn1 : n = 1
  · subst hn1
    rw [allOnesQuadForm_def, Fin.sum_univ_one, Fin.sum_univ_one, kmsInv_def]
    simp only [le_refl, ↓reduceIte, Matrix.of_apply, Nat.cast_one, one_mul]
    field_simp [hσ, h1pγ]
    ring
  · have hn2 : 2 ≤ n := by omega
    rw [allOnesQuadForm_def]
    have hsplit_row : ∀ i : Fin n,
        (∑ j : Fin n, kmsInv n σSq γ i j) =
          kmsInv n σSq γ i i +
          (if h : 0 < (i : ℕ) then kmsInv n σSq γ i ⟨(i : ℕ) - 1, by omega⟩ else 0) +
          (if h : (i : ℕ) + 1 < n then kmsInv n σSq γ i ⟨(i : ℕ) + 1, h⟩ else 0) := by
      intro i
      obtain ⟨iv, hiv⟩ := i
      exact sum_fin_tridiag_support hiv _ (fun j hj0 hj1 hj2 ↦ by
        rw [kmsInv_apply_of_two_le hn2, ite_eq_right hj0.symm,
          ite_eq_right (not_or.mpr ⟨hj2, hj1⟩)])
    rw [Finset.sum_congr rfl fun i _ ↦ hsplit_row i]
    simp only [Finset.sum_add_distrib]
    have hdiag : (∑ i : Fin n, kmsInv n σSq γ i i) =
        ((n : ℝ) + γ ^ 2 * ((n : ℝ) - 2)) / (σSq * (1 - γ ^ 2)) := by
      simp_rw [kmsInv_apply_of_two_le hn2]
      simp only [↓reduceIte, div_eq_mul_inv, ← Finset.sum_mul]
      congr 1
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
      have hz : (∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hl : (∑ i : Fin n, (if (i : ℕ) = n - 1 then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp
        · intro i _ hi; have : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hz, hl]
      ring
    have hsub_sum :
        (∑ i : Fin n, if h : 0 < (i : ℕ) then kmsInv n σSq γ i ⟨(i : ℕ) - 1, by omega⟩ else 0) =
          ((n : ℝ) - 1) * (-γ / (σSq * (1 - γ ^ 2))) := by
      have hterm : ∀ i : Fin n,
          (if h : 0 < (i : ℕ) then kmsInv n σSq γ i ⟨(i : ℕ) - 1, by omega⟩ else 0) =
            (1 - if (i : ℕ) = 0 then (1 : ℝ) else 0) * (-γ / (σSq * (1 - γ ^ 2))) := by
        intro i
        obtain ⟨iv, hiv⟩ := i
        by_cases hi : 0 < iv
        · have hi0 : iv ≠ 0 := by omega
          rw [dite_eq_left hi, kmsInv_apply_of_two_le hn2]
          have hne : ¬ (iv = iv - 1) := by omega
          have hord : iv + 1 = iv - 1 ∨ iv - 1 + 1 = iv := Or.inr (by omega)
          simp [hi0, hne, hord]
        · have hi0 : iv = 0 := by omega
          rw [dite_eq_right hi]
          simp [hi0]
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hz : (∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · simp
        · intro i _ hi; have : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hz]
    have hsup_sum :
        (∑ i : Fin n, if h : (i : ℕ) + 1 < n then kmsInv n σSq γ i ⟨(i : ℕ) + 1, h⟩ else 0) =
          ((n : ℝ) - 1) * (-γ / (σSq * (1 - γ ^ 2))) := by
      have hterm : ∀ i : Fin n,
          (if h : (i : ℕ) + 1 < n then kmsInv n σSq γ i ⟨(i : ℕ) + 1, h⟩ else 0) =
            (1 - if (i : ℕ) = n - 1 then (1 : ℝ) else 0) * (-γ / (σSq * (1 - γ ^ 2))) := by
        intro i
        obtain ⟨iv, hiv⟩ := i
        by_cases hi : iv + 1 < n
        · have hin : iv ≠ n - 1 := by omega
          rw [dite_eq_left hi, kmsInv_apply_of_two_le hn2]
          simp [hin]
        · have hin : iv = n - 1 := by omega
          rw [dite_eq_right hi]
          simp [hin]
      simp_rw [hterm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hl : (∑ i : Fin n, (if (i : ℕ) = n - 1 then (1 : ℝ) else 0)) = 1 := by
        rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
        · simp
        · intro i _ hi; have : (i : ℕ) ≠ n - 1 := fun h ↦ hi (Fin.ext h); simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hl]
    rw [hdiag, hsub_sum, hsup_sum]
    field_simp [hσ, hγ, h1pγ]
    ring

end KMSMatrix

end Papers.arxiv_2307_00017
