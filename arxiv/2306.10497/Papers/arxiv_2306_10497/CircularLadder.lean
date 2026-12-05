module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, Mohammad Farrokhi Derakhshandeh
   Ghouchan, "Explicit formulas for matrices associated to ladder, circular ladder, and Mobius
   ladder graphs", arXiv:2306.10497, https://arxiv.org/abs/2306.10497v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10497.Sequences
public import Papers.arxiv_2306_10497.Graphs

import PaperLib.Analysis.Matrix.PrincipalPivot.Basic

/-!
# Moore–Penrose Inverses, Effective Resistance, and Kirchhoff Index of Circular Ladder Graphs

This module formalizes Section 4 (`Circular ladder graph`) of Azimi and Farrokhi Derakhshandeh
Ghouchan, *Explicit formulas for matrices associated to ladder, circular ladder, and Mobius ladder
graphs* (`arXiv:2306.10497`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2306_10497.boolSign`, `Papers.arxiv_2306_10497.clRatio`: vertex-rail sign
  convention and circular-ladder sequence ratio `(a_{n + 1} - a_n) / (a_{n + 1} + a_n - 2)`.
* `Papers.arxiv_2306_10497.circularLadderH`,
  `Papers.arxiv_2306_10497.circularLadderQ_pinv_eq`,
  `Papers.arxiv_2306_10497.circularLadderQ_pinv_spoke`,
  `Papers.arxiv_2306_10497.circularLadderQ_pinv_rim`: explicit Moore–Penrose inverse `Q⁺` of
  the oriented incidence matrix `Q(CL_n)` for all `1 ≤ n`.
* `Papers.arxiv_2306_10497.circularLadder_effectiveResistance`,
  `Papers.arxiv_2306_10497.circularLadderSimple_effectiveResistance`: closed-form effective
  resistance in `CL_n`.
* `Papers.arxiv_2306_10497.circularLadder_kirchhoffIndex`,
  `Papers.arxiv_2306_10497.circularLadderSimple_kirchhoffIndex`,
  `Papers.arxiv_2306_10497.circularLadderBoxProd_kirchhoffIndex`: Kirchhoff index of `CL_n`
  and `C_n □ P_2`.
* `Papers.arxiv_2306_10497.circularLadderLPlus`,
  `Papers.arxiv_2306_10497.circularLadder_laplacian_pinv_eq`,
  `Papers.arxiv_2306_10497.circularLadder_laplacian_pinv_apply`,
  `Papers.arxiv_2306_10497.circularLadderSimple_laplacian_pinv_eq`: Moore–Penrose inverse
  `L⁺` of the Laplacian matrix `L(CL_n)`.

## Source correspondence

* `main.tex` (Section 4, `arXiv:2306.10497`):
  * Theorem `\label{circular ladder: mpinv}` (`main.tex:497-504`): `circularLadderH`,
    `circularLadderH_mulVec_one`, `circularLadderQ_mul_circularLadderH`,
    `isSymm_circularLadderH_mul_circularLadderQ`, `circularLadderQ_pinv_eq`,
    `circularLadderQ_pinv_spoke`, `circularLadderQ_pinv_rim`.
  * Corollary `\label{circular ladder: resistance}` (`main.tex:577-580`):
    `circularLadder_effectiveResistance`, `circularLadderSimple_effectiveResistance`.
  * Corollary `\label{circular ladder: Kirchhoff index}` (`main.tex:604-607`):
    `circularLadder_kirchhoffIndex`, `circularLadderSimple_kirchhoffIndex`,
    `circularLadderBoxProd_kirchhoffIndex`.
  * Corollary `\label{circular ladder: mpinv of laplacian matrix}` (`main.tex:613-617`):
    `circularLadderLPlus`, `circularLadder_laplacian_pinv_eq`,
    `circularLadder_laplacian_pinv_apply`, `circularLadderSimple_laplacian_pinv_eq`.

## Formalization Notes

None for the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2306_10497

open ElectricalNetwork Matrix SimpleGraph
open scoped BigOperators

/-! ### 1. Signs, Sequence Ratios, and Private Algebraic Helpers -/

/-- Sign convention `±1` for the two rails of a circular ladder vertex. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

/-- Definitional formula for `boolSign`. -/
theorem boolSign_def (b : Bool) : boolSign b = if b then 1 else -1 := by rfl

/-- `boolSign true = 1`. -/
@[simp] theorem boolSign_true : boolSign true = 1 := by rfl

/-- `boolSign false = -1`. -/
@[simp] theorem boolSign_false : boolSign false = -1 := by rfl

/-- Squaring `boolSign b` yields `1`. -/
theorem boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by cases b <;> norm_num

/-- `boolSign b * boolSign b = 1`. -/
theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by cases b <;> norm_num

/-- Circular-ladder ratio `(a_{n + 1} - a_n) / (a_{n + 1} + a_n - 2)`. -/
noncomputable def clRatio (n : ℕ) : ℝ :=
  ((seqA (n + 1) - seqA n : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)

/-- Definitional formula for `clRatio`. -/
theorem clRatio_def (n : ℕ) :
    clRatio n = ((seqA (n + 1) - seqA n : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  rfl

section PrivateAlgebra

private lemma cl_denom_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) ≠ 0 := by
  exact_mod_cast seqA_add_sub_two_ne_zero hn

private lemma seqA_casorati (p q : ℕ) :
    seqA p * seqA (p + q + 1) - seqA (p + 1) * seqA (p + q) = seqA (q + 1) - seqA q := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hp := seqA_add_two p; have hq := seqA_add_two (p + q)
    rw [show p + 1 + q + 1 = p + q + 2 by omega, show p + 1 + q = p + q + 1 by omega,
      show p + 1 + 1 = p + 2 by omega, hq, hp]
    linear_combination ih

private lemma seqA_twisted_casorati (k t : ℕ) :
    (seqA k - seqA (k + 1)) * seqA (t + k + 1) +
        (3 * seqA (k + 1) - seqA k) * seqA (t + k) = 2 * seqA t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := seqA_add_two k; have ht := seqA_add_two (t + k)
    rw [show t + (k + 1) + 1 = t + k + 2 by omega, show t + (k + 1) = t + k + 1 by omega,
      show k + 1 + 1 = k + 2 by omega, hk, ht]
    linear_combination ih

private lemma sum_range_two_mul_add_one (m : ℕ) :
    ∑ k ∈ Finset.range m, (2 * (k : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma sum_range_id_real {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have h := congrArg (Nat.cast (R := ℝ)) (Finset.sum_range_id_mul_two n)
  push_cast [Nat.cast_sub hn] at h; linarith

private lemma sum_range_sq_real (n : ℕ) :
    ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 = ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) / 6 := by
  suffices h : 6 * ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 =
      ((n : ℝ) - 1) * (n : ℝ) * (2 * (n : ℝ) - 1) by linarith
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma fin_neg_val {n : ℕ} [NeZero n] {x : Fin n} (hx : x ≠ 0) : (-x).val = n - x.val := by
  rw [Fin.val_neg, ite_eq_right_iff]; intro h; exact absurd h hx

private lemma fin_neg_one_val {n : ℕ} [NeZero n] (hn : 1 ≤ n) : ((-1 : Fin n) : ℕ) = n - 1 := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [Subsingleton.elim (-1 : Fin 1) 0]; rfl
  · have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hlt
    have hne : (1 : Fin n) ≠ 0 := fun h ↦ by
      have hv := congrArg Fin.val h; rw [h1] at hv; exact Nat.one_ne_zero hv
    rw [fin_neg_val hne, h1]

private lemma fin_sub_one_val {n : ℕ} [NeZero n] {x : Fin n} (hx : x ≠ 0) :
    (x - 1).val = x.val - 1 := by
  have hx0 : 1 ≤ x.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
  have h1 : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt (lt_of_le_of_lt hx0 x.isLt)
  have h := congrArg Fin.val (sub_add_cancel x 1); rw [Fin.val_add, h1] at h
  by_cases hlt : (x - 1).val + 1 < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hle : (x - 1).val + 1 = n := by omega
    rw [hle, Nat.mod_self] at h; exact absurd (Fin.ext h.symm) hx

private def finMod (n k : ℕ) (hn : 1 ≤ n) : Fin n := ⟨k % n, Nat.mod_lt _ (by omega)⟩

private lemma finMod_zero {n : ℕ} [NeZero n] (hn : 1 ≤ n) : finMod n 0 hn = 0 := by
  ext; simp [finMod]

private lemma finMod_add_one {n k : ℕ} [NeZero n] (hn : 1 ≤ n) :
    finMod n (k + 1) hn = finMod n k hn + 1 := by
  ext; simp [finMod, Fin.val_add, Nat.add_mod]

private lemma finMod_eq_mk {n k : ℕ} (hn : 1 ≤ n) (hk : k < n) :
    finMod n k hn = ⟨k, hk⟩ := by
  ext; simp [finMod, Nat.mod_eq_of_lt hk]

private lemma finMod_sub_finMod_val {n k t : ℕ} [NeZero n] (hn : 1 ≤ n) (hk : k < t)
    (ht : t < n) : (finMod n k hn - finMod n t hn).val = n - t + k := by
  have hkt : finMod n k hn - finMod n t hn = -finMod n (t - k) hn := by
    rw [eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, sub_eq_zero]; ext
    simp [finMod, Fin.val_add, Nat.mod_eq_of_lt (by omega : k < n),
      Nat.mod_eq_of_lt (by omega : t - k < n), Nat.add_sub_cancel' hk.le, Nat.mod_eq_of_lt ht]
  have hne : finMod n (t - k) hn ≠ 0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [finMod, Nat.mod_eq_of_lt (by omega : t - k < n)] at hv
    omega
  rw [hkt, fin_neg_val hne]; simp [finMod, Nat.mod_eq_of_lt (by omega : t - k < n)]; omega

private noncomputable def clSpokeKernel (n t : ℕ) : ℝ :=
  ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * clRatio n -
    ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4

private noncomputable def clRimKernel (n t : ℕ) (s : ℝ) : ℝ :=
  -s * ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * clRatio n +
    (s * (seqA (t + 1) : ℝ) + 1) / 4 - (2 * (t : ℝ) + 1) / (4 * (n : ℝ))

private lemma clSpokeKernel_eq_seqS {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    clSpokeKernel n t =
      ((seqS t + seqS (n - t) : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  have hd : ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) ≠ 0 := cl_denom_ne_zero hn
  rw [clSpokeKernel, clRatio_def, eq_div_iff hd]
  have hcas := seqA_casorati t (n - t); rw [Nat.add_sub_cancel' ht] at hcas
  have hs1 := two_mul_seqS_eq_sub t; have hs2 := two_mul_seqS_eq_sub (n - t)
  have hreal :
      (((seqA (t + 1) + seqA t : ℤ) : ℝ) * ((seqA (n + 1) - seqA n : ℤ) : ℝ) -
          ((seqA (t + 1) - seqA t : ℤ) : ℝ) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) =
        4 * ((seqS t + seqS (n - t) : ℤ) : ℝ) := by
    exact_mod_cast (by linarith :
      (seqA (t + 1) + seqA t) * (seqA (n + 1) - seqA n) -
        (seqA (t + 1) - seqA t) * (seqA (n + 1) + seqA n - 2) = 4 * (seqS t + seqS (n - t)))
  field_simp [hd]; linarith

private lemma clSpokeKernel_symm {n t : ℕ} (hn : 1 ≤ n) (ht : t ≤ n) :
    clSpokeKernel n (n - t) = clSpokeKernel n t := by
  rw [clSpokeKernel_eq_seqS hn (Nat.sub_le n t), clSpokeKernel_eq_seqS hn ht,
    Nat.sub_sub_self ht, add_comm]

private lemma clSpokeKernel_sub_diff {n t : ℕ} (hn : 1 ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) :
    clSpokeKernel n t - clSpokeKernel n (t - 1) =
      ((seqA t - seqA (n - t + 1) : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  rw [clSpokeKernel_eq_seqS hn htn, clSpokeKernel_eq_seqS hn (by omega)]
  have hs1 := seqS_succ (t - 1); rw [show t - 1 + 1 = t by omega] at hs1
  have hs2 := seqS_succ (n - t); have hsub : n - (t - 1) = n - t + 1 := by omega
  have hcast :
      (((seqS t + seqS (n - t) : ℤ) : ℝ) - ((seqS (t - 1) + seqS (n - (t - 1)) : ℤ) : ℝ)) =
        ((seqA t - seqA (n - t + 1) : ℤ) : ℝ) := by
    rw [hsub]; exact_mod_cast (by linarith :
      seqS t + seqS (n - t) - (seqS (t - 1) + seqS (n - t + 1)) = seqA t - seqA (n - t + 1))
  rw [← sub_div, hcast]

private lemma clSpokeKernel_zero_sub_pred {n : ℕ} (hn : 1 ≤ n) :
    clSpokeKernel n 0 - clSpokeKernel n (n - 1) =
      ((seqA n - 1 : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  rw [clSpokeKernel_eq_seqS hn (Nat.zero_le n), clSpokeKernel_eq_seqS hn (Nat.sub_le n 1),
    Nat.sub_zero, Nat.sub_sub_self hn, seqS_zero, seqS_one, zero_add]
  have hs := seqS_succ (n - 1); rw [show n - 1 + 1 = n by omega] at hs
  have hcast : (((seqS n : ℤ) : ℝ) - ((seqS (n - 1) + 1 : ℤ) : ℝ)) = ((seqA n - 1 : ℤ) : ℝ) := by
    exact_mod_cast (by linarith : seqS n - (seqS (n - 1) + 1) = seqA n - 1)
  rw [← sub_div, hcast]

private lemma clRimKernel_diff_spoke_aux {n u : ℕ} (hn : 1 ≤ n) (hu : u < n) :
    -((2 * seqA (u + 1) - seqA u : ℤ) : ℝ) / 2 * clRatio n + (seqA (u + 1) : ℝ) / 2 =
      ((seqA (n - u) - seqA (u + 1) : ℤ) : ℝ) / ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) := by
  have hd : ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ) ≠ 0 := cl_denom_ne_zero hn
  rw [clRatio_def, eq_div_iff hd]
  have htw := seqA_twisted_casorati u (n - u); rw [Nat.sub_add_cancel hu.le] at htw
  have hreal :
      (-((2 * seqA (u + 1) - seqA u : ℤ) : ℝ) * ((seqA (n + 1) - seqA n : ℤ) : ℝ) +
          (seqA (u + 1) : ℝ) * ((seqA (n + 1) + seqA n - 2 : ℤ) : ℝ)) =
        2 * ((seqA (n - u) - seqA (u + 1) : ℤ) : ℝ) := by
    exact_mod_cast (by linarith :
      -(2 * seqA (u + 1) - seqA u) * (seqA (n + 1) - seqA n) +
        seqA (u + 1) * (seqA (n + 1) + seqA n - 2) = 2 * (seqA (n - u) - seqA (u + 1)))
  field_simp [hd]; linarith

private lemma clRimKernel_neg_symm {n r : ℕ} (hn : 1 ≤ n) (hr : r < n) (s : ℝ) :
    clRimKernel n (n - 1 - r) s + clRimKernel n r s = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 := clRimKernel_diff_spoke_aux hn (show n - 1 - r < n by omega)
  have h2 := clRimKernel_diff_spoke_aux hn hr
  rw [show n - 1 - r + 1 = n - r by omega, show n - (n - 1 - r) = r + 1 by omega] at h1
  have hlin :
      -((2 * seqA (n - r) - seqA (n - 1 - r) : ℤ) : ℝ) / 2 * clRatio n + (seqA (n - r) : ℝ) / 2 +
        (-((2 * seqA (r + 1) - seqA r : ℤ) : ℝ) / 2 * clRatio n + (seqA (r + 1) : ℝ) / 2) = 0 := by
    rw [h1, h2]; push_cast; ring
  have hcast : ((n - 1 - r : ℕ) : ℝ) = (n : ℝ) - 1 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub hn, Nat.cast_one]
  rw [clRimKernel, clRimKernel, show n - 1 - r + 1 = n - r by omega, hcast]
  field_simp [hn0]; linear_combination 2 * (n : ℝ) * s * hlin

private lemma clRimKernel_step_symm {n k m : ℕ} (hn : 1 ≤ n) (hkm : k + m + 2 = n) (s : ℝ) :
    clRimKernel n (k + 1) s - clRimKernel n k s =
      clRimKernel n (m + 1) s - clRimKernel n m s := by
  have hd' : (seqA (n + 1) : ℝ) + (seqA n : ℝ) - 2 ≠ 0 := by
    exact_mod_cast seqA_add_sub_two_ne_zero hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2 := seqA_add_two k; have hm2 := seqA_add_two m
  have hk' : 2 * seqA (k + 2) - seqA (k + 1) - (2 * seqA (k + 1) - seqA k) =
      seqA (k + 2) + seqA (k + 1) := by linarith
  have hm' : 2 * seqA (m + 2) - seqA (m + 1) - (2 * seqA (m + 1) - seqA m) =
      seqA (m + 2) + seqA (m + 1) := by linarith
  have hcas_k := seqA_casorati (k + 1) (m + 1); have hcas_m := seqA_casorati (m + 1) (k + 1)
  rw [show k + 1 + (m + 1) = n by omega, show k + 1 + 1 = k + 2 by omega,
    show m + 1 + 1 = m + 2 by omega] at hcas_k
  rw [show m + 1 + (k + 1) = n by omega, show m + 1 + 1 = m + 2 by omega,
    show k + 1 + 1 = k + 2 by omega] at hcas_m
  have hreal :
      -(((2 * (seqA (k + 2) : ℝ) - seqA (k + 1)) - (2 * seqA (k + 1) - seqA k)) *
            ((seqA (n + 1) : ℝ) - seqA n)) +
          ((seqA (k + 2) : ℝ) - seqA (k + 1)) * ((seqA (n + 1) : ℝ) + seqA n - 2) =
        -(((2 * (seqA (m + 2) : ℝ) - seqA (m + 1)) - (2 * seqA (m + 1) - seqA m)) *
            ((seqA (n + 1) : ℝ) - seqA n)) +
          ((seqA (m + 2) : ℝ) - seqA (m + 1)) * ((seqA (n + 1) : ℝ) + seqA n - 2) := by
    exact_mod_cast (by rw [hk', hm']; linear_combination -2 * hcas_k + 2 * hcas_m :
      -((2 * seqA (k + 2) - seqA (k + 1) - (2 * seqA (k + 1) - seqA k)) *
            (seqA (n + 1) - seqA n)) +
          (seqA (k + 2) - seqA (k + 1)) * (seqA (n + 1) + seqA n - 2) =
        -((2 * seqA (m + 2) - seqA (m + 1) - (2 * seqA (m + 1) - seqA m)) *
            (seqA (n + 1) - seqA n)) +
          (seqA (m + 2) - seqA (m + 1)) * (seqA (n + 1) + seqA n - 2))
  rw [clRimKernel, clRimKernel, clRimKernel, clRimKernel, clRatio_def]
  push_cast; rw [show k + 1 + 1 = k + 2 by omega, show m + 1 + 1 = m + 2 by omega]
  field_simp [hd', hn0]; linear_combination s * (n : ℝ) * hreal

private lemma sum_range_clRimKernel {n t : ℕ} (hn : 1 ≤ n) (s : ℝ) :
    ∑ k ∈ Finset.range t, clRimKernel n k s =
      -s * ((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) / 8 * clRatio n +
        s * ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 8 + (t : ℝ) / 4 - (t : ℝ) ^ 2 / (4 * (n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ∑ k ∈ Finset.range t, ((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) =
      ((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) / 2 := by
    have hs1 : 2 * ∑ k ∈ Finset.range t, seqS (k + 1) = seqA (t + 1) - 1 := by
      have h := two_mul_sum_range_seqS (t + 1)
      rw [Finset.sum_range_succ', seqS_zero, add_zero] at h
      exact h
    have hs0 := two_mul_sum_range_seqS t
    have hcongr : ∑ k ∈ Finset.range t, (2 * seqA (k + 1) - seqA k) =
        ∑ k ∈ Finset.range t, (seqS (k + 1) + seqS k) :=
      Finset.sum_congr rfl fun k _ ↦ two_mul_seqA_succ_sub k
    have hreal : 2 * ∑ k ∈ Finset.range t, ((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) =
        ((seqA (t + 1) + seqA t - 2 : ℤ) : ℝ) := by
      exact_mod_cast (by rw [hcongr, Finset.sum_add_distrib, mul_add, hs1, hs0]; ring :
        2 * ∑ k ∈ Finset.range t, (2 * seqA (k + 1) - seqA k) = seqA (t + 1) + seqA t - 2)
    linarith
  have h2 : ∑ k ∈ Finset.range t, (seqA (k + 1) : ℝ) = ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 2 := by
    have hreal : 2 * ∑ k ∈ Finset.range t, (seqA (k + 1) : ℝ) =
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) := by
      exact_mod_cast (by rw [← seqS_eq_sum_range, two_mul_seqS_eq_sub] :
        2 * ∑ k ∈ Finset.range t, seqA (k + 1) = seqA (t + 1) - seqA t)
    linarith
  have hcongr : ∑ k ∈ Finset.range t, clRimKernel n k s =
      ∑ k ∈ Finset.range t, ((-s * clRatio n / 4) * ((2 * seqA (k + 1) - seqA k : ℤ) : ℝ) +
        (s / 4) * (seqA (k + 1) : ℝ) + (1 / 4 : ℝ) - (1 / (4 * (n : ℝ))) * (2 * (k : ℝ) + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [clRimKernel]; ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h1, h2, sum_range_two_mul_add_one t,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [hn0]; ring

end PrivateAlgebra

/-! ### 2. Candidate Inverse `circularLadderH` and `Q⁺` Characterization -/

/-- Explicit candidate Moore–Penrose inverse `H` of `circularLadderQ n`. -/
noncomputable def circularLadderH (n : ℕ) :
    Matrix (CircularLadderEdge n) (CircularLadderVertex n) ℝ :=
  Matrix.of fun e v ↦ match e with
    | .inl j => boolSign v.2 *
        (((seqA ((j - v.1).val + 1) + seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n -
          ((seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4)
    | .inr (.inl j) => -(boolSign v.2) *
          ((2 * seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n +
        (boolSign v.2 * (seqA ((j - v.1).val + 1) : ℝ) + 1) / 4 -
        (2 * ((j - v.1).val : ℝ) + 1) / (4 * (n : ℝ))
    | .inr (.inr j) => -(-boolSign v.2) *
          ((2 * seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n +
        ((-boolSign v.2) * (seqA ((j - v.1).val + 1) : ℝ) + 1) / 4 -
        (2 * ((j - v.1).val : ℝ) + 1) / (4 * (n : ℝ))

/-- Definitional formula for `circularLadderH`. -/
theorem circularLadderH_def (n : ℕ) :
    circularLadderH n = Matrix.of fun e v ↦ match e with
      | .inl j => boolSign v.2 *
          (((seqA ((j - v.1).val + 1) + seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n -
            ((seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4)
      | .inr (.inl j) => -(boolSign v.2) *
            ((2 * seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n +
          (boolSign v.2 * (seqA ((j - v.1).val + 1) : ℝ) + 1) / 4 -
          (2 * ((j - v.1).val : ℝ) + 1) / (4 * (n : ℝ))
      | .inr (.inr j) => -(-boolSign v.2) *
            ((2 * seqA ((j - v.1).val + 1) - seqA (j - v.1).val : ℤ) : ℝ) / 4 * clRatio n +
          ((-boolSign v.2) * (seqA ((j - v.1).val + 1) : ℝ) + 1) / 4 -
          (2 * ((j - v.1).val : ℝ) + 1) / (4 * (n : ℝ)) := by
  rfl

/-- Spoke entry formula for `circularLadderH n`. -/
@[simp] theorem circularLadderH_inl (n : ℕ) (j i : Fin n) (b : Bool) :
    circularLadderH n (.inl j) (i, b) =
      boolSign b * (((seqA ((j - i).val + 1) + seqA (j - i).val : ℤ) : ℝ) / 4 * clRatio n -
        ((seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 4) := by
  rfl

/-- Top-rim entry formula for `circularLadderH n`. -/
@[simp] theorem circularLadderH_inr_inl (n : ℕ) (j i : Fin n) (b : Bool) :
    circularLadderH n (.inr (.inl j)) (i, b) =
      -(boolSign b) * ((2 * seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 4 *
          clRatio n +
        (boolSign b * (seqA ((j - i).val + 1) : ℝ) + 1) / 4 -
        (2 * ((j - i).val : ℝ) + 1) / (4 * (n : ℝ)) := by
  rfl

/-- Bottom-rim entry formula for `circularLadderH n`. -/
@[simp] theorem circularLadderH_inr_inr (n : ℕ) (j i : Fin n) (b : Bool) :
    circularLadderH n (.inr (.inr j)) (i, b) =
      -(-boolSign b) * ((2 * seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 4 *
          clRatio n +
        ((-boolSign b) * (seqA ((j - i).val + 1) : ℝ) + 1) / 4 -
        (2 * ((j - i).val : ℝ) + 1) / (4 * (n : ℝ)) := by
  rfl

/-- Unified rim entry formula for `circularLadderH n`. -/
theorem circularLadderH_rim (n : ℕ) (j i : Fin n) (b b' : Bool) :
    circularLadderH n (if b' then .inr (.inl j) else .inr (.inr j)) (i, b) =
      -(boolSign b * boolSign b') *
          ((2 * seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 4 * clRatio n +
        (boolSign b * boolSign b' * (seqA ((j - i).val + 1) : ℝ) + 1) / 4 -
        (2 * ((j - i).val : ℝ) + 1) / (4 * (n : ℝ)) := by
  cases b' <;> simp

private lemma circularLadderH_inl_eq_kernel (n : ℕ) (j i : Fin n) (b : Bool) :
    circularLadderH n (.inl j) (i, b) = boolSign b * clSpokeKernel n (j - i).val := by
  rw [circularLadderH_inl, clSpokeKernel]

private lemma circularLadderH_inr_inl_eq_kernel (n : ℕ) (j : Fin n) (v : CircularLadderVertex n) :
    circularLadderH n (.inr (.inl j)) v = clRimKernel n (j - v.1).val (boolSign v.2) := by
  rcases v with ⟨i, b⟩; rw [circularLadderH_inr_inl, clRimKernel]

private lemma circularLadderH_inr_inr_eq_kernel (n : ℕ) (j : Fin n) (v : CircularLadderVertex n) :
    circularLadderH n (.inr (.inr j)) v = clRimKernel n (j - v.1).val (-boolSign v.2) := by
  rcases v with ⟨i, b⟩; rw [circularLadderH_inr_inr, clRimKernel]

/-- The row sums of `circularLadderH n` vanish: `H *ᵥ 1 = 0`. -/
theorem circularLadderH_mulVec_one {n : ℕ} (hn : 1 ≤ n) :
    circularLadderH n *ᵥ (1 : CircularLadderVertex n → ℝ) = 0 := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrim_sum : ∀ (j : Fin n) (sgn : ℝ),
      ∑ v : CircularLadderVertex n, clRimKernel n (j - v.1).val (sgn * boolSign v.2) = 0 := by
    intro j sgn
    rw [Fintype.sum_prod_type]
    have hpair : ∀ i : Fin n,
        ∑ b : Bool, clRimKernel n (j - i).val (sgn * boolSign b) =
          1 / 2 - (2 * ((j - i).val : ℝ) + 1) / (2 * (n : ℝ)) := fun i ↦ by
      rw [Fintype.sum_bool, boolSign_true, boolSign_false, clRimKernel, clRimKernel]; ring
    simp_rw [hpair]
    rw [Fintype.sum_equiv (Equiv.subLeft j)
      (fun i : Fin n ↦ 1 / 2 - (2 * ((j - i).val : ℝ) + 1) / (2 * (n : ℝ)))
      (fun t : Fin n ↦ 1 / 2 - (2 * (t.val : ℝ) + 1) / (2 * (n : ℝ))) (fun _ ↦ rfl),
      Fin.sum_univ_eq_sum_range (fun t ↦ 1 / 2 - (2 * (t : ℝ) + 1) / (2 * (n : ℝ))),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.sum_div,
      sum_range_two_mul_add_one]
    field_simp [hn0]; ring
  ext e
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.zero_apply]
  rcases e with j | j | j
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Fintype.sum_bool, circularLadderH_inl_eq_kernel, circularLadderH_inl_eq_kernel,
      boolSign_true, boolSign_false]; ring
  · simp_rw [circularLadderH_inr_inl_eq_kernel]; simpa using hrim_sum j 1
  · simp_rw [circularLadderH_inr_inr_eq_kernel]; simpa using hrim_sum j (-1)

/-- Cut-projector identity `Q(CL_n) * H = I - (2n)⁻¹ • J` for all `1 ≤ n`. -/
theorem circularLadderQ_mul_circularLadderH {n : ℕ} (hn : 1 ≤ n) :
    circularLadderQ n * circularLadderH n =
      1 - ((2 * (n : ℝ))⁻¹) • allOnesMatrix (CircularLadderVertex n) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd' : (seqA (n + 1) : ℝ) + (seqA n : ℝ) - 2 ≠ 0 := by
    exact_mod_cast seqA_add_sub_two_ne_zero hn
  ext ⟨i₀, b₀⟩ ⟨i₁, b₁⟩
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    allOnesMatrix_apply, smul_eq_mul, mul_one, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsub_sum : ∀ f : Fin n → ℝ, (∑ j : Fin n, if i₀ = j + 1 then f j else 0) = f (i₀ - 1) :=
    fun f ↦ (Finset.sum_eq_single (f := fun j ↦ if i₀ = j + 1 then f j else 0) (i₀ - 1)
      (fun j _ hj ↦ ite_eq_right_iff.mpr fun (h : i₀ = j + 1) ↦
        absurd (eq_sub_of_add_eq h.symm) hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (sub_add_cancel i₀ 1).symm h)
  have hQ_dot :
      (∑ j : Fin n, circularLadderQ n (i₀, b₀) (.inl j) * circularLadderH n (.inl j) (i₁, b₁) +
        (∑ j : Fin n, circularLadderQ n (i₀, b₀) (.inr (.inl j)) *
            circularLadderH n (.inr (.inl j)) (i₁, b₁) +
          ∑ j : Fin n, circularLadderQ n (i₀, b₀) (.inr (.inr j)) *
            circularLadderH n (.inr (.inr j)) (i₁, b₁))) =
        (boolSign b₀ * boolSign b₁) * clSpokeKernel n (i₀ - i₁).val +
          clRimKernel n (i₀ - i₁).val (boolSign b₀ * boolSign b₁) -
          clRimKernel n ((i₀ - 1) - i₁).val (boolSign b₀ * boolSign b₁) := by
    cases b₀
    · simp only [circularLadderQ_apply, clSrc_inl, clTgt_inl, clSrc_inr_inl,
        clTgt_inr_inl_add_one, clSrc_inr_inr, clTgt_inr_inr_add_one, Prod.mk.injEq,
        Bool.false_eq_true, and_false, ↓reduceIte, zero_sub, sub_zero, zero_mul,
        Finset.sum_const_zero, neg_mul, Finset.sum_neg_distrib, and_true, ite_mul, one_mul,
        sub_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
      rw [hsub_sum, circularLadderH_inl_eq_kernel, circularLadderH_inr_inr_eq_kernel,
        circularLadderH_inr_inr_eq_kernel, boolSign_false, neg_one_mul]; ring
    · simp only [circularLadderQ_apply, clSrc_inl, clTgt_inl, clSrc_inr_inl,
        clTgt_inr_inl_add_one, clSrc_inr_inr, clTgt_inr_inr_add_one, Prod.mk.injEq,
        Bool.true_eq_false, and_false, ↓reduceIte, sub_zero, zero_mul,
        Finset.sum_const_zero, add_zero, and_true, ite_mul, one_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]
      rw [hsub_sum, circularLadderH_inl_eq_kernel, circularLadderH_inr_inl_eq_kernel,
        circularLadderH_inr_inl_eq_kernel, boolSign_true, one_mul]; ring
  rw [hQ_dot]; set s := boolSign b₀ * boolSign b₁
  by_cases hi : i₀ = i₁
  · subst hi
    have hdiag : ((i₀ - i₀ : Fin n) : ℕ) = 0 := by simp
    have hpred : (((i₀ - 1) - i₀ : Fin n) : ℕ) = n - 1 := by
      rw [sub_sub_cancel_left]; exact fin_neg_one_val hn
    have hrec_r :
        (2 : ℝ) * (seqA n : ℝ) - (seqA (n - 1) : ℝ) = (seqA (n + 1) : ℝ) - 2 * seqA n := by
      have h := seqA_add_two (n - 1)
      rw [show n - 1 + 2 = n + 1 by omega, show n - 1 + 1 = n by omega] at h
      exact_mod_cast (by linarith : 2 * seqA n - seqA (n - 1) = seqA (n + 1) - 2 * seqA n)
    have hsq_r :
        (((seqA (n + 1) : ℝ) + seqA n) ^ 2) = 3 * ((seqA (n + 1) : ℝ) - seqA n) ^ 2 + 4 := by
      exact_mod_cast seqA_add_sq_eq n
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    have hnum : s * clSpokeKernel n (i₀ - i₀).val + clRimKernel n (i₀ - i₀).val s -
        clRimKernel n ((i₀ - 1) - i₀).val s = s / 2 + 1 / 2 - (2 * (n : ℝ))⁻¹ := by
      rw [hdiag, hpred, clSpokeKernel, clRimKernel, clRimKernel, clRatio_def,
        show n - 1 + 1 = n by omega, hcast_n, seqA_zero, seqA_one]
      push_cast; rw [hrec_r]; field_simp [hd', hn0]; linear_combination -s * (n : ℝ) * hsq_r
    rw [hnum]
    by_cases hb : b₀ = b₁
    · subst hb; simp [show s = 1 by simp [s, boolSign_mul_self]]; ring
    · have hsneg : s = -1 := by cases b₀ <;> cases b₁ <;> simp_all [s]
      have hne : ((i₀, b₀) : CircularLadderVertex n) ≠ (i₀, b₁) := fun h ↦ hb (congrArg Prod.snd h)
      simp [hsneg, hne]; ring
  · have hne_uv : ((i₀, b₀) : CircularLadderVertex n) ≠ (i₁, b₁) := fun h ↦
      hi (congrArg Prod.fst h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne_uv), zero_sub]
    have hsub_ne : i₀ - i₁ ≠ 0 := sub_ne_zero.mpr hi
    have h1_le : 1 ≤ (i₀ - i₁).val := Nat.pos_of_ne_zero fun h ↦ hsub_ne (Fin.ext h)
    have ht_pred : (((i₀ - 1) - i₁ : Fin n) : ℕ) = (i₀ - i₁).val - 1 := by
      rw [sub_right_comm]; exact fin_sub_one_val hsub_ne
    set t' := (i₀ - i₁).val - 1
    have ht_eq : (i₀ - i₁).val = t' + 1 := (Nat.sub_add_cancel h1_le).symm
    have ha_r : (seqA (t' + 2) : ℝ) = 4 * (seqA (t' + 1) : ℝ) - seqA t' := by
      exact_mod_cast seqA_add_two t'
    rw [ht_pred, ht_eq, clSpokeKernel, clRimKernel, clRimKernel, clRatio_def]
    push_cast; rw [show t' + 1 + 1 = t' + 2 by omega, ha_r]; field_simp [hd', hn0]; ring

/-- Symmetry of the row-space projector: `(H * Q(CL_n))ᵀ = H * Q(CL_n)` for `1 ≤ n`. -/
theorem isSymm_circularLadderH_mul_circularLadderQ {n : ℕ} (hn : 1 ≤ n) :
    (circularLadderH n * circularLadderQ n)ᵀ = circularLadderH n * circularLadderQ n := by
  have : NeZero n := ⟨by omega⟩
  have hHQ : ∀ e₁ e₂ : CircularLadderEdge n,
      (circularLadderH n * circularLadderQ n) e₁ e₂ =
        circularLadderH n e₁ (clSrc e₂) - circularLadderH n e₁ (clTgt e₂) := fun e₁ e₂ ↦ by
    rw [Matrix.mul_apply]; simp_rw [circularLadderQ_apply, mul_sub, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  have hsp_rim : ∀ (j₁ j₂ : Fin n) (b₂ : Bool),
      (circularLadderH n * circularLadderQ n) (.inl j₁)
          (if b₂ then .inr (.inl j₂) else .inr (.inr j₂)) =
        (circularLadderH n * circularLadderQ n)
          (if b₂ then .inr (.inl j₂) else .inr (.inr j₂)) (.inl j₁) := by
    intro j₁ j₂ b₂; rw [hHQ, hHQ]
    have hL :
        circularLadderH n (.inl j₁) (clSrc (if b₂ then .inr (.inl j₂) else .inr (.inr j₂))) -
            circularLadderH n (.inl j₁) (clTgt (if b₂ then .inr (.inl j₂) else .inr (.inr j₂))) =
          boolSign b₂ * (clSpokeKernel n (j₁ - j₂).val - clSpokeKernel n (j₁ - (j₂ + 1)).val) := by
      cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, clSrc_inr_inr, clTgt_inr_inr_add_one,
        clSrc_inr_inl, clTgt_inr_inl_add_one, circularLadderH_inl_eq_kernel, boolSign_false,
        boolSign_true] <;> ring
    have hR :
        circularLadderH n (if b₂ then .inr (.inl j₂) else .inr (.inr j₂)) (clSrc (.inl j₁)) -
            circularLadderH n (if b₂ then .inr (.inl j₂) else .inr (.inr j₂)) (clTgt (.inl j₁)) =
          boolSign b₂ *
            (-((2 * seqA ((j₂ - j₁).val + 1) - seqA (j₂ - j₁).val : ℤ) : ℝ) / 2 * clRatio n +
              (seqA ((j₂ - j₁).val + 1) : ℝ) / 2) := by
      cases b₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, clSrc_inl, clTgt_inl,
        circularLadderH_inr_inl_eq_kernel, circularLadderH_inr_inr_eq_kernel, clRimKernel,
        boolSign_true, boolSign_false] <;> ring
    rw [hL, hR]; congr 1
    by_cases hj : j₁ = j₂
    · subst hj
      have h2 : (j₁ - (j₁ + 1)).val = n - 1 := by
        rw [sub_add_eq_sub_sub, sub_self, zero_sub]; exact fin_neg_one_val hn
      rw [sub_self, Fin.val_zero, h2, clSpokeKernel_zero_sub_pred hn]
      simpa using (clRimKernel_diff_spoke_aux hn (show 0 < n by omega)).symm
    · have hne : j₁ - j₂ ≠ 0 := sub_ne_zero.mpr hj
      have h1_le : 1 ≤ (j₁ - j₂).val := Nat.pos_of_ne_zero fun h ↦ hne (Fin.ext h)
      have hpred : (j₁ - (j₂ + 1)).val = (j₁ - j₂).val - 1 := by
        rw [sub_add_eq_sub_sub]; exact fin_sub_one_val hne
      have hneg : (j₂ - j₁).val = n - (j₁ - j₂).val := by
        rw [← neg_sub j₁ j₂]; exact fin_neg_val hne
      rw [hpred, clSpokeKernel_sub_diff hn h1_le (j₁ - j₂).isLt.le, hneg]
      have haux := clRimKernel_diff_spoke_aux hn (show n - (j₁ - j₂).val < n by omega)
      rw [show n - (n - (j₁ - j₂).val) = (j₁ - j₂).val by omega] at haux; exact haux.symm
  have hrim_rim : ∀ (j₁ j₂ : Fin n) (b₁ b₂ : Bool),
      (circularLadderH n * circularLadderQ n)
          (if b₁ then .inr (.inl j₁) else .inr (.inr j₁))
          (if b₂ then .inr (.inl j₂) else .inr (.inr j₂)) =
        (circularLadderH n * circularLadderQ n)
          (if b₂ then .inr (.inl j₂) else .inr (.inr j₂))
          (if b₁ then .inr (.inl j₁) else .inr (.inr j₁)) := by
    intro j₁ j₂ b₁ b₂
    have hside : ∀ (ja jb : Fin n) (ba bb : Bool),
        (circularLadderH n * circularLadderQ n)
            (if ba then .inr (.inl ja) else .inr (.inr ja))
            (if bb then .inr (.inl jb) else .inr (.inr jb)) =
          clRimKernel n (ja - jb).val (boolSign ba * boolSign bb) -
            clRimKernel n (ja - (jb + 1)).val (boolSign ba * boolSign bb) := fun ja jb ba bb ↦ by
      rw [hHQ]; cases ba <;> cases bb <;> simp only [Bool.false_eq_true, ↓reduceIte, clSrc_inr_inl,
        clTgt_inr_inl_add_one, clSrc_inr_inr, clTgt_inr_inr_add_one,
        circularLadderH_inr_inl_eq_kernel, circularLadderH_inr_inr_eq_kernel, boolSign_true,
        boolSign_false, mul_one, mul_neg, neg_neg]
    rw [hside j₁ j₂ b₁ b₂, hside j₂ j₁ b₂ b₁, mul_comm (boolSign b₂) (boolSign b₁)]
    by_cases hj : j₁ = j₂
    · subst hj; rfl
    · have hne1 : j₁ - j₂ ≠ 0 := sub_ne_zero.mpr hj
      have hne2 : j₂ - j₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hj)
      have hp1 : (j₁ - (j₂ + 1)).val = (j₁ - j₂).val - 1 := by
        rw [sub_add_eq_sub_sub]; exact fin_sub_one_val hne1
      have hp2 : (j₂ - (j₁ + 1)).val = (j₂ - j₁).val - 1 := by
        rw [sub_add_eq_sub_sub]; exact fin_sub_one_val hne2
      have hneg : (j₂ - j₁).val = n - (j₁ - j₂).val := by
        rw [← neg_sub j₁ j₂]; exact fin_neg_val hne1
      have h1_le1 : 1 ≤ (j₁ - j₂).val := Nat.pos_of_ne_zero fun h ↦ hne1 (Fin.ext h)
      have h1_le2 : 1 ≤ (j₂ - j₁).val := Nat.pos_of_ne_zero fun h ↦ hne2 (Fin.ext h)
      rw [hp1, hp2, (Nat.sub_add_cancel h1_le1).symm, (Nat.sub_add_cancel h1_le2).symm]
      exact clRimKernel_step_symm hn (by omega) (boolSign b₁ * boolSign b₂)
  ext e₁ e₂; rw [Matrix.transpose_apply]
  rcases e₁ with j₁ | j₁ | j₁ <;> rcases e₂ with j₂ | j₂ | j₂
  · rw [hHQ, hHQ]; simp only [clSrc_inl, clTgt_inl, circularLadderH_inl_eq_kernel, boolSign_true,
      boolSign_false, one_mul, neg_mul, sub_neg_eq_add]
    by_cases hj : j₁ = j₂
    · subst hj; rfl
    · have hneg : (j₂ - j₁).val = n - (j₁ - j₂).val := by
        rw [← neg_sub j₁ j₂]; exact fin_neg_val (sub_ne_zero.mpr hj)
      rw [hneg, clSpokeKernel_symm hn (j₁ - j₂).isLt.le]
  · exact (hsp_rim j₁ j₂ true).symm
  · exact (hsp_rim j₁ j₂ false).symm
  · exact hsp_rim j₂ j₁ true
  · exact hrim_rim j₂ j₁ true true
  · exact hrim_rim j₂ j₁ false true
  · exact hsp_rim j₂ j₁ false
  · exact hrim_rim j₂ j₁ true false
  · exact hrim_rim j₂ j₁ false false

/-- **Theorem**: the Moore–Penrose pseudoinverse of `Q(CL_n)`
equals `circularLadderH n` for all `1 ≤ n`. -/
theorem circularLadderQ_pinv_eq {n : ℕ} (hn : 1 ≤ n) :
    (circularLadderQ n).pinv = circularLadderH n := by
  have hQH := circularLadderQ_mul_circularLadderH hn
  have hH1 := circularLadderH_mulVec_one hn
  have hJQ : allOnesMatrix (CircularLadderVertex n) * circularLadderQ n = 0 := by
    ext u e; rw [Matrix.mul_apply, Matrix.zero_apply]
    simp_rw [allOnesMatrix_apply, one_mul, circularLadderQ_apply]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']; simp
  have hHJ : circularLadderH n * allOnesMatrix (CircularLadderVertex n) = 0 := by
    ext e v
    simpa [Matrix.mul_apply, allOnesMatrix_apply, Matrix.mulVec, dotProduct] using congrFun hH1 e
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [hQH, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hJQ, smul_zero, sub_zero]
  · rw [Matrix.mul_assoc, hQH, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hHJ, smul_zero,
      sub_zero]
  · rw [hQH, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sub,
      Matrix.transpose_one, Matrix.transpose_smul]
    have hJ :
        (allOnesMatrix (CircularLadderVertex n))ᵀ = allOnesMatrix (CircularLadderVertex n) := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (isHermitian_allOnesMatrix (V := CircularLadderVertex n)).eq
    rw [hJ]
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_circularLadderH_mul_circularLadderQ hn

/-- Paper-form spoke entry of `Q(CL_n)⁺` matching `ε q⁺_{f_{i+t}, u_i^ε}`. -/
theorem circularLadderQ_pinv_spoke {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : ℕ} (ht : t < n)
    (b : Bool) :
    boolSign b * (circularLadderQ n).pinv (.inl (i + ⟨t, ht⟩)) (i, b) =
      ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 4 * clRatio n -
        ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 := by
  have : NeZero n := ⟨by omega⟩
  rw [circularLadderQ_pinv_eq hn, circularLadderH_inl, add_sub_cancel_left,
    Fin.val_mk, ← mul_assoc, boolSign_mul_self, one_mul]

/-- Paper-form rim entry of `Q(CL_n)⁺` matching `q⁺_{e_{i+t}^{ε'}, u_i^ε}`. -/
theorem circularLadderQ_pinv_rim {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : ℕ} (ht : t < n)
    (b b' : Bool) :
    (circularLadderQ n).pinv
        (if b' then .inr (.inl (i + ⟨t, ht⟩)) else .inr (.inr (i + ⟨t, ht⟩))) (i, b) =
      -(boolSign b * boolSign b') * ((2 * seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 * clRatio n +
        (boolSign b * boolSign b' * (seqA (t + 1) : ℝ) + 1) / 4 -
        (2 * (t : ℝ) + 1) / (4 * (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [circularLadderQ_pinv_eq hn, circularLadderH_rim, add_sub_cancel_left]

/-! ### 3. Effective Resistance -/

private lemma circularLadder_rim_walk_sum {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : ℕ} (ht : t < n)
    (b b' bEdge : Bool) :
    ∑ k ∈ Finset.range t,
        (circularLadderH n
            (if bEdge then .inr (.inl (i + finMod n k hn))
              else .inr (.inr (i + finMod n k hn)))
            (i, b) -
          circularLadderH n
            (if bEdge then .inr (.inl (i + finMod n k hn))
              else .inr (.inr (i + finMod n k hn)))
            (i + ⟨t, ht⟩, b')) =
      ∑ k ∈ Finset.range t, clRimKernel n k (boolSign b * boolSign bEdge) +
        ∑ k ∈ Finset.range t, clRimKernel n k (boolSign b' * boolSign bEdge) := by
  have : NeZero n := ⟨by omega⟩
  have h1 : ∀ k ∈ Finset.range t,
      circularLadderH n
          (if bEdge then .inr (.inl (i + finMod n k hn)) else .inr (.inr (i + finMod n k hn)))
          (i, b) =
        clRimKernel n k (boolSign b * boolSign bEdge) := fun k hk ↦ by
    have hval : ((i + finMod n k hn - i : Fin n) : ℕ) = k := by
      rw [add_sub_cancel_left]; simp [finMod, Nat.mod_eq_of_lt ((Finset.mem_range.mp hk).trans ht)]
    cases bEdge <;> simp only [Bool.false_eq_true, ↓reduceIte, circularLadderH_inr_inr_eq_kernel,
      circularLadderH_inr_inl_eq_kernel, hval, boolSign_false, boolSign_true, mul_neg, mul_one]
  have h2 : ∀ k ∈ Finset.range t,
      circularLadderH n
          (if bEdge then .inr (.inl (i + finMod n k hn)) else .inr (.inr (i + finMod n k hn)))
          (i + ⟨t, ht⟩, b') =
        -clRimKernel n (t - 1 - k) (boolSign b' * boolSign bEdge) := fun k hk ↦ by
    have hkt : k < t := Finset.mem_range.mp hk
    have hsub : (i + finMod n k hn) - (i + ⟨t, ht⟩) = finMod n k hn - finMod n t hn := by
      rw [finMod_eq_mk hn ht]; abel
    have hval : ((i + finMod n k hn - (i + ⟨t, ht⟩) : Fin n) : ℕ) = n - 1 - (t - 1 - k) := by
      rw [hsub, finMod_sub_finMod_val hn hkt ht]; omega
    have heq := eq_neg_of_add_eq_zero_left
      (clRimKernel_neg_symm hn (show t - 1 - k < n by omega) (boolSign b' * boolSign bEdge))
    cases bEdge
    · simp only [Bool.false_eq_true, ↓reduceIte, circularLadderH_inr_inr_eq_kernel, hval,
        boolSign_false, mul_neg, mul_one]
      simp only [boolSign_false, mul_neg, mul_one] at heq; exact heq
    · simp only [↓reduceIte, circularLadderH_inr_inl_eq_kernel, hval, boolSign_true, mul_one]
      simp only [boolSign_true, mul_one] at heq; exact heq
  rw [Finset.sum_sub_distrib, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2,
    Finset.sum_neg_distrib, sub_neg_eq_add,
    ← Finset.sum_range_reflect (fun k ↦ clRimKernel n k (boolSign b' * boolSign bEdge)) t]

/-- **Corollary**: effective resistance between any two
vertices `u_i^ε` and `u_{i+t}^{ε'}` (`0 ≤ t < n`) in `circularLadderNet n`. -/
theorem circularLadder_effectiveResistance {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : ℕ}
    (ht : t < n) (b b' : Bool) :
    (circularLadderNet n).effectiveResistance (i, b) (i + ⟨t, ht⟩, b') =
      -(boolSign b * boolSign b') *
          (((seqA (t + 1) + seqA t : ℤ) : ℝ) - boolSign b * boolSign b' * 2) / 4 * clRatio n +
        boolSign b * boolSign b' * ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 +
        (t : ℝ) / 2 - (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have : NeZero n := ⟨by omega⟩
  have hconn := circularLadderMultigraph_connected hn; rw [circularLadderMultigraph_def] at hconn
  rw [circularLadderNet_def]
  have htf : (⟨t, ht⟩ : Fin n) = finMod n t hn := (finMod_eq_mk hn ht).symm
  by_cases hbb : b = b'
  · subst hbb
    let vs : ℕ → CircularLadderVertex n := fun k ↦ (i + finMod n k hn, b)
    let es : ℕ → CircularLadderEdge n := fun k ↦
      if b then .inr (.inl (i + finMod n k hn)) else .inr (.inr (i + finMod n k hn))
    have hv0 : vs 0 = (i, b) := by simp [vs, finMod_zero]
    have hvt : vs t = (i + ⟨t, ht⟩, b) := by simp [vs, htf]
    have hstep : ∀ k < t, clSrc (es k) = vs k ∧ clTgt (es k) = vs (k + 1) := fun k _ ↦ by
      cases b <;> simp only [vs, es, Bool.false_eq_true, ↓reduceIte, clSrc_inr_inr,
        clTgt_inr_inr_add_one, clSrc_inr_inl, clTgt_inr_inl_add_one, finMod_add_one, add_assoc,
        and_self]
    rw [orientedWalkResistance_forward hconn t vs es hv0 hvt hstep]
    simp_rw [← circularLadderQ_def, circularLadderQ_pinv_eq hn]
    rw [circularLadder_rim_walk_sum hn i ht b b b, boolSign_mul_self, sum_range_clRimKernel hn 1]
    push_cast; ring
  · have hb_ne : boolSign b * boolSign b' = -1 := by cases b <;> cases b' <;> simp_all
    cases b <;> cases b'
    · exact absurd rfl hbb
    · let vs : ℕ → CircularLadderVertex n := fun k ↦ match k with
        | 0 => (i, false) | k + 1 => (i + finMod n k hn, true)
      let es : ℕ → CircularLadderEdge n := fun k ↦ match k with
        | 0 => .inl i | k + 1 => .inr (.inl (i + finMod n k hn))
      let sgns : ℕ → ℝ := fun k ↦ match k with | 0 => 1 | _ + 1 => -1
      have hv0 : vs 0 = (i, false) := rfl
      have hvt : vs (t + 1) = (i + ⟨t, ht⟩, true) := by simp [vs, htf]
      have hstep : ∀ k < t + 1,
          (sgns k = 1 ∧ clTgt (es k) = vs k ∧ clSrc (es k) = vs (k + 1)) ∨
          (sgns k = -1 ∧ clSrc (es k) = vs k ∧ clTgt (es k) = vs (k + 1)) := fun k _ ↦ by
        cases k with
        | zero =>
          left; simp only [vs, es, sgns, clTgt_inl, clSrc_inl, finMod_zero, add_zero, and_self]
        | succ m =>
          right; simp only [vs, es, sgns, clSrc_inr_inl, clTgt_inr_inl_add_one, finMod_add_one,
            add_assoc, and_self]
      rw [effectiveResistance_eq_sum_pinv_signedWalk hconn (t + 1) vs es sgns hv0 hvt hstep,
        Finset.sum_range_succ']
      simp_rw [← circularLadderQ_def, circularLadderQ_pinv_eq hn]
      change (∑ k ∈ Finset.range t, (-1 : ℝ) * (circularLadderH n (.inr (.inl (i + finMod n k hn)))
          (i + ⟨t, ht⟩, true) - circularLadderH n (.inr (.inl (i + finMod n k hn))) (i, false))) +
        (1 : ℝ) * (circularLadderH n (.inl i) (i + ⟨t, ht⟩, true) -
          circularLadderH n (.inl i) (i, false)) = _
      simp_rw [neg_one_mul, neg_sub, one_mul]
      have hrim := circularLadder_rim_walk_sum hn i ht false true true
      simp only [↓reduceIte, boolSign_false, boolSign_true, mul_one] at hrim
      have hsp1 : circularLadderH n (.inl i) (i + ⟨t, ht⟩, true) = clSpokeKernel n t := by
        rw [circularLadderH_inl_eq_kernel, boolSign_true, one_mul,
          show (i - (i + ⟨t, ht⟩) : Fin n) = -⟨t, ht⟩ by abel]
        by_cases ht0 : t = 0
        · subst ht0; simp
        · rw [fin_neg_val (fun h ↦ ht0 (congrArg Fin.val h)), Fin.val_mk,
            clSpokeKernel_symm hn ht.le]
      have hsp0 : circularLadderH n (.inl i) (i, false) = -clSpokeKernel n 0 := by
        rw [circularLadderH_inl_eq_kernel, sub_self, Fin.val_zero, boolSign_false, neg_one_mul]
      rw [hrim, sum_range_clRimKernel hn (-1), sum_range_clRimKernel hn 1, hsp1, hsp0,
        sub_neg_eq_add, clSpokeKernel, clSpokeKernel, seqA_zero, seqA_one, hb_ne]
      push_cast; ring
    · let vs : ℕ → CircularLadderVertex n := fun k ↦
        if k ≤ t then (i + finMod n k hn, true) else (i + ⟨t, ht⟩, false)
      let es : ℕ → CircularLadderEdge n := fun k ↦
        if k < t then .inr (.inl (i + finMod n k hn)) else .inl (i + ⟨t, ht⟩)
      have hv0 : vs 0 = (i, true) := by
        simp only [vs, Nat.zero_le, ↓reduceIte, finMod_zero, add_zero]
      have hvt : vs (t + 1) = (i + ⟨t, ht⟩, false) := by
        simp only [vs, show ¬ (t + 1 ≤ t) by omega, ↓reduceIte]
      have hstep : ∀ k < t + 1, clSrc (es k) = vs k ∧ clTgt (es k) = vs (k + 1) := fun k hk ↦ by
        by_cases hkt : k < t
        · have hk1 : k + 1 ≤ t := hkt
          simp only [vs, es, hkt, hkt.le, hk1, ↓reduceIte, clSrc_inr_inl, clTgt_inr_inl_add_one,
            finMod_add_one, add_assoc, and_self]
        · have hkeq : k = t := by omega
          rw [hkeq]
          simp only [vs, es, le_refl, lt_irrefl, ↓reduceIte, show ¬ (t + 1 ≤ t) by omega,
            clSrc_inl, clTgt_inl, htf, and_self]
      rw [orientedWalkResistance_forward hconn (t + 1) vs es hv0 hvt hstep, Finset.sum_range_succ]
      simp_rw [← circularLadderQ_def, circularLadderQ_pinv_eq hn]
      have hcongr :
          ∑ k ∈ Finset.range t,
              (circularLadderH n (es k) (i, true) - circularLadderH n (es k) (i + ⟨t, ht⟩, false)) =
            ∑ k ∈ Finset.range t,
              (circularLadderH n (.inr (.inl (i + finMod n k hn))) (i, true) -
                circularLadderH n (.inr (.inl (i + finMod n k hn))) (i + ⟨t, ht⟩, false)) :=
        Finset.sum_congr rfl fun k hk ↦ by simp only [es, Finset.mem_range.mp hk, ↓reduceIte]
      have hest : es t = .inl (i + ⟨t, ht⟩) := by simp only [es, lt_irrefl, ↓reduceIte]
      have hrim := circularLadder_rim_walk_sum hn i ht true false true
      simp only [↓reduceIte, boolSign_true, boolSign_false, mul_one] at hrim
      have hsp1 : circularLadderH n (.inl (i + ⟨t, ht⟩)) (i, true) = clSpokeKernel n t := by
        rw [circularLadderH_inl_eq_kernel, add_sub_cancel_left, Fin.val_mk, boolSign_true, one_mul]
      have hsp0 :
          circularLadderH n (.inl (i + ⟨t, ht⟩)) (i + ⟨t, ht⟩, false) = -clSpokeKernel n 0 := by
        rw [circularLadderH_inl_eq_kernel, sub_self, Fin.val_zero, boolSign_false, neg_one_mul]
      rw [hcongr, hest, hrim, sum_range_clRimKernel hn 1, sum_range_clRimKernel hn (-1), hsp1, hsp0,
        sub_neg_eq_add, clSpokeKernel, clSpokeKernel, seqA_zero, seqA_one, hb_ne]
      push_cast; ring
    · exact absurd rfl hbb

/-- Simple-graph form of `circularLadder_effectiveResistance` for `3 ≤ n`. -/
theorem circularLadderSimple_effectiveResistance {n : ℕ} (hn : 3 ≤ n) (i : Fin n)
    {t : ℕ} (ht : t < n) (b b' : Bool) :
    (circularLadderSimpleGraph n).effectiveResistance 1 (i, b) (i + ⟨t, ht⟩, b') =
      -(boolSign b * boolSign b') *
          (((seqA (t + 1) + seqA t : ℤ) : ℝ) - boolSign b * boolSign b' * 2) / 4 * clRatio n +
        boolSign b * boolSign b' * ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 4 +
        (t : ℝ) / 2 - (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  rw [← circularLadderResistance_eq_simple hn]
  exact circularLadder_effectiveResistance (by omega) i ht b b'

/-! ### 4. Kirchhoff Index -/

/-- **Corollary**: Kirchhoff index of
`circularLadderNet n` for all `1 ≤ n`. -/
theorem circularLadder_kirchhoffIndex {n : ℕ} (hn : 1 ≤ n) :
    (circularLadderNet n).kirchhoffIndex =
      (n : ℝ) ^ 2 * clRatio n + (1 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [ResistorNetwork.kirchhoffIndex_def, Fintype.sum_prod_type]
  have hrow : ∀ (i : Fin n) (b : Bool),
      ∑ v : CircularLadderVertex n, (circularLadderNet n).effectiveResistance (i, b) v =
        (n : ℝ) * clRatio n + ((n : ℝ) ^ 2 - 1) / 6 := fun i b ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_equiv (Equiv.subRight i)
      (fun j : Fin n ↦ ∑ b' : Bool, (circularLadderNet n).effectiveResistance (i, b) (j, b'))
      (fun t : Fin n ↦ ∑ b' : Bool, (circularLadderNet n).effectiveResistance (i, b) (i + t, b'))
      (fun j ↦ by simp)]
    have hpair : ∀ t : Fin n,
        ∑ b' : Bool, (circularLadderNet n).effectiveResistance (i, b) (i + t, b') =
          clRatio n + (t.val : ℝ) - (t.val : ℝ) ^ 2 / (n : ℝ) := fun t ↦ by
      rw [Fintype.sum_bool]
      have hT := circularLadder_effectiveResistance hn i t.isLt b true
      have hF := circularLadder_effectiveResistance hn i t.isLt b false
      rw [Fin.eta t t.isLt] at hT hF; rw [hT, hF]; cases b <;> simp <;> ring
    simp_rw [hpair, Fin.sum_univ_eq_sum_range (fun t ↦ clRatio n + (t : ℝ) - (t : ℝ) ^ 2 / (n : ℝ))]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, ← Finset.sum_div, sum_range_id_real hn, sum_range_sq_real n]
    field_simp [hn0]; ring
  have hrow_const : ∀ i : Fin n,
      ∑ b : Bool, ∑ v : CircularLadderVertex n, (circularLadderNet n).effectiveResistance (i, b) v =
        2 * ((n : ℝ) * clRatio n + ((n : ℝ) ^ 2 - 1) / 6) := fun i ↦ by
    rw [Fintype.sum_bool, hrow i true, hrow i false]; ring
  simp_rw [hrow_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Simple-graph Kirchhoff index of `circularLadderSimpleGraph n` for `3 ≤ n`. -/
theorem circularLadderSimple_kirchhoffIndex {n : ℕ} (hn : 3 ≤ n) :
    (circularLadderSimpleGraph n).kirchhoffIndex =
      (n : ℝ) ^ 2 * clRatio n + (1 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  rw [← circularLadderKirchhoff_eq_simple hn]; exact circularLadder_kirchhoffIndex (by omega)

/-- Box-product Kirchhoff index of `C_n □ P_2` for `3 ≤ n`. -/
theorem circularLadderBoxProd_kirchhoffIndex {n : ℕ} (hn : 3 ≤ n) :
    ((cycleGraph n).boxProd (pathGraph 2)).kirchhoffIndex =
      (n : ℝ) ^ 2 * clRatio n + (1 / 6 : ℝ) * (n : ℝ) * ((n : ℝ) ^ 2 - 1) := by
  rw [(circularLadderSimpleIsoBoxProd n).kirchhoffIndex_eq]
  exact circularLadderSimple_kirchhoffIndex hn

/-! ### 5. Laplacian Pseudoinverse -/

/-- Explicit candidate Moore–Penrose inverse `L⁺` of the Laplacian matrix `L(CL_n)`. -/
noncomputable def circularLadderLPlus (n : ℕ) :
    Matrix (CircularLadderVertex n) (CircularLadderVertex n) ℝ :=
  Matrix.of fun u v ↦
    (boolSign u.2 * boolSign v.2) *
        ((seqA ((v.1 - u.1).val + 1) + seqA (v.1 - u.1).val : ℤ) : ℝ) / 8 * clRatio n -
      (boolSign u.2 * boolSign v.2) *
        ((seqA ((v.1 - u.1).val + 1) - seqA (v.1 - u.1).val : ℤ) : ℝ) / 8 -
      ((v.1 - u.1).val : ℝ) / 4 + ((v.1 - u.1).val : ℝ) ^ 2 / (4 * (n : ℝ)) +
      ((n : ℝ) - (n : ℝ)⁻¹) / 24

/-- Definitional formula for `circularLadderLPlus`. -/
theorem circularLadderLPlus_def (n : ℕ) :
    circularLadderLPlus n = Matrix.of fun u v ↦
      (boolSign u.2 * boolSign v.2) *
          ((seqA ((v.1 - u.1).val + 1) + seqA (v.1 - u.1).val : ℤ) : ℝ) / 8 * clRatio n -
        (boolSign u.2 * boolSign v.2) *
          ((seqA ((v.1 - u.1).val + 1) - seqA (v.1 - u.1).val : ℤ) : ℝ) / 8 -
        ((v.1 - u.1).val : ℝ) / 4 + ((v.1 - u.1).val : ℝ) ^ 2 / (4 * (n : ℝ)) +
        ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by
  rfl

/-- Entrywise formula for `circularLadderLPlus n`. -/
@[simp] theorem circularLadderLPlus_apply (n : ℕ) (i j : Fin n) (b b' : Bool) :
    circularLadderLPlus n (i, b) (j, b') =
      (boolSign b * boolSign b') * ((seqA ((j - i).val + 1) + seqA (j - i).val : ℤ) : ℝ) / 8 *
          clRatio n -
        (boolSign b * boolSign b') * ((seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 8 -
        ((j - i).val : ℝ) / 4 + ((j - i).val : ℝ) ^ 2 / (4 * (n : ℝ)) +
        ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by
  rfl

/-- Symmetry `(circularLadderLPlus n)ᵀ = circularLadderLPlus n` for all `n : ℕ`. -/
theorem circularLadderLPlus_transpose (n : ℕ) :
    (circularLadderLPlus n)ᵀ = circularLadderLPlus n := by
  ext ⟨i, b⟩ ⟨j, b'⟩
  have hn : 1 ≤ n := Nat.one_le_of_lt i.isLt
  have : NeZero n := ⟨by omega⟩
  rw [Matrix.transpose_apply, circularLadderLPlus_apply, circularLadderLPlus_apply,
    mul_comm (boolSign b') (boolSign b)]
  by_cases hij : i = j
  · subst hij; rfl
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hneg : (i - j).val = n - (j - i).val := by
      rw [← neg_sub j i]; exact fin_neg_val (sub_ne_zero.mpr (Ne.symm hij))
    have hsym := clSpokeKernel_symm hn (j - i).isLt.le; rw [clSpokeKernel, clSpokeKernel] at hsym
    have hsub_cast : ((n - (j - i).val : ℕ) : ℝ) = (n : ℝ) - ((j - i).val : ℝ) := by
      rw [Nat.cast_sub (j - i).isLt.le]
    rw [hneg, hsub_cast]
    have hsp :
        (boolSign b * boolSign b') *
            (((seqA (n - (j - i).val + 1) + seqA (n - (j - i).val) : ℤ) : ℝ) / 8 * clRatio n -
              ((seqA (n - (j - i).val + 1) - seqA (n - (j - i).val) : ℤ) : ℝ) / 8) =
          (boolSign b * boolSign b') *
            (((seqA ((j - i).val + 1) + seqA (j - i).val : ℤ) : ℝ) / 8 * clRatio n -
              ((seqA ((j - i).val + 1) - seqA (j - i).val : ℤ) : ℝ) / 8) := by
      congr 1; linarith
    have hpoly :
        -((n : ℝ) - ((j - i).val : ℝ)) / 4 + ((n : ℝ) - ((j - i).val : ℝ)) ^ 2 / (4 * (n : ℝ)) =
          -((j - i).val : ℝ) / 4 + ((j - i).val : ℝ) ^ 2 / (4 * (n : ℝ)) := by
      field_simp [hn0]; ring
    linarith

private lemma laplacianMatrix_pinv_eq_of_effectiveResistance {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {N : ResistorNetwork V} (hconn : N.Connected) {M : Matrix V V ℝ}
    (hrow : ∀ u : V, ∑ v : V, M u v = 0)
    (hres : ∀ u v : V, M u u + M v v - 2 * M u v = N.effectiveResistance u v) :
    N.laplacianMatrix.pinv = M := by
  let P := N.laplacianMatrix.pinv
  have hP_herm : P = N.laplacianMatrix.hermitianPseudoInverse :=
    (N.isHermitian_laplacianMatrix).pinv_eq_hermitianPseudoInverse
  have hP_row : ∀ u : V, ∑ v : V, P u v = 0 := fun u ↦ by
    have hm := congrFun (congrFun N.hermitianPseudoInverse_laplacianMatrix_mul_allOnes u) u
    simpa [P, hP_herm, Matrix.mul_apply, allOnesMatrix_apply] using hm
  have hP_res : ∀ u v : V, P u u + P v v - 2 * P u v = N.effectiveResistance u v := fun u v ↦ by
    rw [hP_herm, ← N.mpEffectiveResistance_eq_entry,
      N.mpEffectiveResistance_eq_effectiveResistance_of_connected hconn]
  have hD_row : ∀ u : V, ∑ v : V, (M u v - P u v) = 0 := fun u ↦ by
    rw [Finset.sum_sub_distrib, hrow u, hP_row u, sub_zero]
  have hD_res : ∀ u v : V, 2 * (M u v - P u v) = (M u u - P u u) + (M v v - P v v) := fun u v ↦ by
    linarith [hres u v, hP_res u v]
  have hD_diag_sum :
      ∀ u : V, (Fintype.card V : ℝ) * (M u u - P u u) + ∑ v : V, (M v v - P v v) = 0 := fun u ↦ by
    have hsum : ∑ v : V, 2 * (M u v - P u v) = ∑ v : V, ((M u u - P u u) + (M v v - P v v)) :=
      Finset.sum_congr rfl fun v _ ↦ hD_res u v
    rw [← Finset.mul_sum, hD_row u, mul_zero, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul] at hsum; exact hsum.symm
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htrace : ∑ v : V, (M v v - P v v) = 0 := by
    have hsum :
        ∑ u : V, ((Fintype.card V : ℝ) * (M u u - P u u) + ∑ v : V, (M v v - P v v)) =
          ∑ _u : V, (0 : ℝ) :=
      Finset.sum_congr rfl fun u _ ↦ hD_diag_sum u
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Finset.sum_const_zero] at hsum
    exact (mul_eq_zero.mp (by linarith :
      2 * (Fintype.card V : ℝ) * ∑ v : V, (M v v - P v v) = 0)).resolve_left
      (mul_ne_zero two_ne_zero hcard)
  have hdiag : ∀ u : V, M u u - P u u = 0 := fun u ↦ by
    have h := hD_diag_sum u; rw [htrace, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left hcard
  ext u v; have h2 := hD_res u v; rw [hdiag u, hdiag v, add_zero] at h2; linarith

/-- **Corollary**: Moore–Penrose inverse
of `L(CL_n) = Q(CL_n) * Q(CL_n)ᵀ` for all `1 ≤ n`. -/
theorem circularLadder_laplacian_pinv_eq {n : ℕ} (hn : 1 ≤ n) :
    (circularLadderQ n * (circularLadderQ n)ᵀ).pinv = circularLadderLPlus n := by
  have : NeZero n := ⟨by omega⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL : circularLadderQ n * (circularLadderQ n)ᵀ = (circularLadderNet n).laplacianMatrix := by
    rw [circularLadderQ_def, circularLadderNet_def, toResistorNetwork_laplacianMatrix]
  rw [hL]
  refine laplacianMatrix_pinv_eq_of_effectiveResistance (circularLadderNet_connected hn) ?_ ?_
  · intro ⟨i, b⟩
    rw [Fintype.sum_prod_type, Fintype.sum_equiv (Equiv.subRight i)
      (fun j : Fin n ↦ ∑ b' : Bool, circularLadderLPlus n (i, b) (j, b'))
      (fun t : Fin n ↦ ∑ b' : Bool, circularLadderLPlus n (i, b) (i + t, b'))
      (fun j ↦ by simp)]
    have hpair : ∀ t : Fin n,
        ∑ b' : Bool, circularLadderLPlus n (i, b) (i + t, b') =
          -(t.val : ℝ) / 2 + (t.val : ℝ) ^ 2 / (2 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 12 :=
      fun t ↦ by
        rw [Fintype.sum_bool, circularLadderLPlus_apply, circularLadderLPlus_apply,
          add_sub_cancel_left]
        cases b <;> simp <;> ring
    simp_rw [hpair, Fin.sum_univ_eq_sum_range (fun t ↦
      -(t : ℝ) / 2 + (t : ℝ) ^ 2 / (2 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 12),
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h1' : ∑ k ∈ Finset.range n, -(k : ℝ) / 2 = -((∑ k ∈ Finset.range n, (k : ℝ)) / 2) := by
      simp_rw [neg_div, Finset.sum_neg_distrib, ← Finset.sum_div]
    have h2' : ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 / (2 * (n : ℝ)) =
        (∑ k ∈ Finset.range n, (k : ℝ) ^ 2) / (2 * (n : ℝ)) := by
      rw [← Finset.sum_div]
    rw [h1', h2', sum_range_id_real hn, sum_range_sq_real n]; field_simp [hn0]; ring
  · intro ⟨i, b⟩ ⟨j, b'⟩
    have ht_lt : (j - i).val < n := (j - i).isLt
    have hj_eq : j = i + ⟨(j - i).val, ht_lt⟩ := by ext; simp [Fin.eta]
    rw [hj_eq, circularLadder_effectiveResistance hn i ht_lt b b',
      circularLadderLPlus_apply, circularLadderLPlus_apply, circularLadderLPlus_apply]
    simp only [sub_self, Fin.val_zero, add_sub_cancel_left, Fin.val_mk,
      boolSign_mul_self, seqA_zero]
    rw [seqA_one]; cases b <;> cases b' <;> simp <;> ring

/-- Paper-form entrywise formula for `(Q(CL_n) * Q(CL_n)ᵀ)⁺` for all `1 ≤ n`. -/
theorem circularLadder_laplacian_pinv_apply {n : ℕ} (hn : 1 ≤ n) (i : Fin n) {t : ℕ} (ht : t < n)
    (b b' : Bool) :
    (circularLadderQ n * (circularLadderQ n)ᵀ).pinv (i, b) (i + ⟨t, ht⟩, b') =
      (boolSign b * boolSign b') * ((seqA (t + 1) + seqA t : ℤ) : ℝ) / 8 * clRatio n -
        (boolSign b * boolSign b') * ((seqA (t + 1) - seqA t : ℤ) : ℝ) / 8 -
        (t : ℝ) / 4 + (t : ℝ) ^ 2 / (4 * (n : ℝ)) + ((n : ℝ) - (n : ℝ)⁻¹) / 24 := by
  have : NeZero n := ⟨by omega⟩
  rw [circularLadder_laplacian_pinv_eq hn, circularLadderLPlus_apply, add_sub_cancel_left,
    Fin.val_mk]

/-- Simple-graph Laplacian pseudoinverse identity `((circularLadderSimpleGraph n).lapMatrix ℝ)⁺ =
circularLadderLPlus n` for `3 ≤ n`. -/
theorem circularLadderSimple_laplacian_pinv_eq {n : ℕ} (hn : 3 ≤ n) :
    ((circularLadderSimpleGraph n).lapMatrix ℝ).pinv = circularLadderLPlus n := by
  rw [← circularLadderQ_mul_transpose_eq_lapMatrix hn]
  exact circularLadder_laplacian_pinv_eq (by omega)

end Papers.arxiv_2306_10497
