/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v1), https://arxiv.org/abs/2305.12038v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.Galerkin1DBasis

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bilinear 1D Pairing and Exact Element/Global Mass, Convection, and Stiffness Integrals

This module formalizes the bilinear `L²` pairing `(f, g) = ∫₀^L f g dx`, uniform-mesh
cell-splitting integrability/integral lemmas, and exact element-interior and global mass,
convection, and stiffness integrals for the 1D `P₁` hat basis on `[0, L]` with `N ≥ 1` elements,
building on `Papers.arxiv_2305_12038.Galerkin1DBasis`.

## Main declarations

* Bilinear pairing & cell-splitting helpers: `inner1D`, `inner1D_def`,
  `intervalIntegrable_uniformMesh_of_cells`, `sum_intervalIntegral_uniformMesh_cells`,
  `integral_sub_div`, `integral_sub_right_div`.
* Cell-wise and global integrability: `intervalIntegrable_hatDeriv_cell`,
  `intervalIntegrable_hatBasisFun_mul_hatDeriv_cell`, `intervalIntegrable_hatDeriv_mul_cell`,
  `intervalIntegrable_hatBasisFun_mul_hatDeriv`, `intervalIntegrable_hatDeriv_mul`.
* Element-interior and global inner-product integrals: `integral_cell_hatBasisFun_mul`,
  `integral_cell_hatBasisFun_mul_hatDeriv`, `integral_cell_hatDeriv_mul`,
  `integral_hatBasisFun_mul`, `integral_hatBasisFun_mul_hatDeriv`, `integral_hatDeriv_mul`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v1`, Section 2.3 & Appendix A):
  * : `inner1D`.
  * , , : `integral_hatBasisFun_mul`,
    `integral_hatBasisFun_mul_hatDeriv`, `integral_hatDeriv_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2305_12038

/-! ### Bilinear 1D Pairing, Element Integrals, and Global Mass/Convection/Stiffness Integrals -/

section Integrals

/-- Bilinear 1D `L²` pairing `(f, g) = ∫₀^L f(x) g(x) dx` for complex-valued functions on
`[0, L]` (without conjugation, matching Eq. `(f, g) = ∫₀^L f g dx`). -/
def inner1D (L : ℝ) (f g : ℝ → ℂ) : ℂ := ∫ x in (0 : ℝ)..L, f x * g x

/-- Definitional unfolding of `inner1D`. -/
theorem inner1D_def (L : ℝ) (f g : ℝ → ℂ) :
    inner1D L f g = ∫ x in (0 : ℝ)..L, f x * g x := rfl

/-- If `f : ℝ → E` is `IntervalIntegrable` on each uniform cell `[x_k, x_{k + 1}]` for `k < N`,
then `f` is `IntervalIntegrable` on `[0, L]`. -/
theorem intervalIntegrable_uniformMesh_of_cells {E : Type*} [NormedAddCommGroup E]
    {L : ℝ} {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E}
    (hf : ∀ k : ℕ, k < N →
      IntervalIntegrable f volume
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    IntervalIntegrable f volume 0 L := by
  have hprefix : ∀ m : ℕ, m ≤ N →
      IntervalIntegrable f volume
        (Real.uniformMeshNode 0 L N 0) (Real.uniformMeshNode 0 L N m) := by
    intro m hm
    induction m with
    | zero => exact IntervalIntegrable.refl
    | succ m ih => exact (ih (by omega)).trans (hf m (by omega))
  have hN0 := hprefix N le_rfl
  rwa [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 L (by omega)] at hN0

/-- Cell-splitting identity for interval integrals on `[0, L]`: when `f` is integrable on every
cell `[x_k, x_{k + 1}]`, `∫₀^L f = ∑_{k = 0}^{N - 1} ∫_{x_k}^{x_{k + 1}} f`. -/
theorem sum_intervalIntegral_uniformMesh_cells {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {L : ℝ} {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E}
    (hf : ∀ k : ℕ, k < N →
      IntervalIntegrable f volume
        (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1))) :
    ∫ x in (0 : ℝ)..L, f x =
      ∑ k ∈ Finset.range N,
        ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1), f x := by
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k ↦ Real.uniformMeshNode 0 L N k) (f := f) (μ := volume) (n := N) hf
  rw [Real.uniformMeshNode_zero, Real.uniformMeshNode_self 0 L (by omega)] at hsum
  exact hsum.symm

private lemma cell_geom_facts {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    0 < L / N ∧
      Real.uniformMeshNode 0 L N k ≤ Real.uniformMeshNode 0 L N (k + 1) ∧
      Real.uniformMeshNode 0 L N (k + 1) - Real.uniformMeshNode 0 L N k = L / N :=
  ⟨by simpa [uniformMeshStep_zero_left] using Real.uniformMeshStep_pos hL hN,
    Real.uniformMeshNode_mono hL.le N (Nat.le_succ k),
    by rw [Real.uniformMeshNode_succ_sub 0 L N k, uniformMeshStep_zero_left]⟩

private lemma integral_sub_sq_div {a b h : ℝ} (hab : b - a = h) (hh : 0 < h) :
    ∫ x in a..b, ((x - a) / h) ^ 2 = h / 3 := by
  have hder : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ (t - a) ^ 3 / (3 * h ^ 2)) (((x - a) / h) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h2 : HasDerivAt (fun t ↦ (t - a) ^ 3 / (3 * h ^ 2))
        (((3 : ℕ) * (x - a) ^ (3 - 1) * 1) / (3 * h ^ 2)) x :=
      (h1.pow 3).div_const (3 * h ^ 2)
    rw [show (((3 : ℕ) * (x - a) ^ (3 - 1) * 1) / (3 * h ^ 2) : ℝ) = ((x - a) / h) ^ 2 by
      push_cast; field_simp [hh.ne']] at h2
    exact h2
  have hint : IntervalIntegrable (fun x ↦ ((x - a) / h) ^ 2) volume a b :=
    (by fun_prop : Continuous fun x ↦ ((x - a) / h) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hab, sub_self]
  field_simp [hh.ne']; ring

private lemma integral_sub_right_sq_div {a b h : ℝ} (hab : b - a = h) (hh : 0 < h) :
    ∫ x in a..b, ((b - x) / h) ^ 2 = h / 3 := by
  have hder : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ -((b - t) ^ 3) / (3 * h ^ 2)) (((b - x) / h) ^ 2) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ b - t) (-1) x := (hasDerivAt_id x).const_sub b
    have h2 : HasDerivAt (fun t ↦ -((b - t) ^ 3) / (3 * h ^ 2))
        (-((3 : ℕ) * (b - x) ^ (3 - 1) * (-1)) / (3 * h ^ 2)) x :=
      ((h1.pow 3).neg).div_const (3 * h ^ 2)
    rw [show (-((3 : ℕ) * (b - x) ^ (3 - 1) * (-1)) / (3 * h ^ 2) : ℝ) = ((b - x) / h) ^ 2 by
      push_cast; field_simp [hh.ne']] at h2
    exact h2
  have hint : IntervalIntegrable (fun x ↦ ((b - x) / h) ^ 2) volume a b :=
    (by fun_prop : Continuous fun x ↦ ((b - x) / h) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, sub_self,
    show b - a = h from hab]
  field_simp [hh.ne']; ring

private lemma integral_sub_right_mul_sub_div {a b h : ℝ} (hab : b - a = h) (hh : 0 < h) :
    ∫ x in a..b, ((b - x) / h) * ((x - a) / h) = h / 6 := by
  have hder : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ (t - a) ^ 2 / (2 * h) - (t - a) ^ 3 / (3 * h ^ 2))
        (((b - x) / h) * ((x - a) / h)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1 : HasDerivAt (fun t ↦ (t - a) ^ 2 / (2 * h))
        (((2 : ℕ) * (x - a) ^ (2 - 1) * 1) / (2 * h)) x :=
      (hlin.pow 2).div_const (2 * h)
    have h2 : HasDerivAt (fun t ↦ (t - a) ^ 3 / (3 * h ^ 2))
        (((3 : ℕ) * (x - a) ^ (3 - 1) * 1) / (3 * h ^ 2)) x :=
      (hlin.pow 3).div_const (3 * h ^ 2)
    have hsub := h1.sub h2
    have heq : (((2 : ℕ) * (x - a) ^ (2 - 1) * 1) / (2 * h) -
        ((3 : ℕ) * (x - a) ^ (3 - 1) * 1) / (3 * h ^ 2) : ℝ) =
        ((b - x) / h) * ((x - a) / h) := by
      rw [show b = a + h by linarith]
      push_cast; field_simp [hh.ne']; ring
    rwa [heq] at hsub
  have hint : IntervalIntegrable (fun x ↦ ((b - x) / h) * ((x - a) / h)) volume a b :=
    (by fun_prop : Continuous fun x ↦ ((b - x) / h) * ((x - a) / h)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hab, sub_self]
  field_simp [hh.ne']; ring

/-- Integral of `(x - a) / h` over `[a, b]` when `b - a = h > 0`. -/
theorem integral_sub_div {a b h : ℝ} (hab : b - a = h) (hh : 0 < h) :
    ∫ x in a..b, (x - a) / h = h / 2 := by
  have hder : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ (t - a) ^ 2 / (2 * h)) ((x - a) / h) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id x).sub_const a
    have h1 : HasDerivAt (fun t ↦ (t - a) ^ 2 / (2 * h))
        (((2 : ℕ) * (x - a) ^ (2 - 1) * 1) / (2 * h)) x :=
      (hlin.pow 2).div_const (2 * h)
    rw [show (((2 : ℕ) * (x - a) ^ (2 - 1) * 1) / (2 * h) : ℝ) = (x - a) / h by
      push_cast; field_simp [hh.ne']] at h1
    exact h1
  have hint : IntervalIntegrable (fun x ↦ (x - a) / h) volume a b :=
    (by fun_prop : Continuous fun x ↦ (x - a) / h).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hab, sub_self]
  field_simp [hh.ne']; ring

/-- Integral of `(b - x) / h` over `[a, b]` when `b - a = h > 0`. -/
theorem integral_sub_right_div {a b h : ℝ} (hab : b - a = h) (hh : 0 < h) :
    ∫ x in a..b, (b - x) / h = h / 2 := by
  have hder : ∀ x ∈ uIcc a b,
      HasDerivAt (fun t ↦ -((b - t) ^ 2) / (2 * h)) ((b - x) / h) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun t ↦ b - t) (-1) x := (hasDerivAt_id x).const_sub b
    have h1 : HasDerivAt (fun t ↦ -((b - t) ^ 2) / (2 * h))
        (-((2 : ℕ) * (b - x) ^ (2 - 1) * (-1)) / (2 * h)) x :=
      ((hlin.pow 2).neg).div_const (2 * h)
    rw [show (-((2 : ℕ) * (b - x) ^ (2 - 1) * (-1)) / (2 * h) : ℝ) = (b - x) / h by
      push_cast; field_simp [hh.ne']] at h1
    exact h1
  have hint : IntervalIntegrable (fun x ↦ (b - x) / h) volume a b :=
    (by fun_prop : Continuous fun x ↦ (b - x) / h).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, sub_self,
    show b - a = h from hab]
  field_simp [hh.ne']; ring

/-- Cell-wise integrability of `hatDeriv L N A` on `[x_k, x_{k + 1}]`. -/
theorem intervalIntegrable_hatDeriv_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (_hN : 1 ≤ N)
    (A k : ℕ) :
    IntervalIntegrable (hatDeriv L N A) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
  let c : ℝ := if A = k + 1 then 1 / (L / N) else if A = k then -(1 / (L / N)) else 0
  refine intervalIntegrable_const (c := c).congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx
  exact (hatDeriv_eq_on_cell hL A k hx).symm

/-- Cell-wise integrability of `hatBasisFun 0 L N A * hatDeriv L N B` on `[x_k, x_{k + 1}]`. -/
theorem intervalIntegrable_hatBasisFun_mul_hatDeriv_cell {L : ℝ} (hL : 0 < L) {N : ℕ}
    (_hN : 1 ≤ N) (A B k : ℕ) :
    IntervalIntegrable (fun x ↦ Real.hatBasisFun 0 L N A x * hatDeriv L N B x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
  let c : ℝ := if B = k + 1 then 1 / (L / N) else if B = k then -(1 / (L / N)) else 0
  have hcont : Continuous (fun x ↦ Real.hatBasisFun 0 L N A x * c) :=
    (Real.continuous_hatBasisFun 0 L N A).mul continuous_const
  refine (hcont.intervalIntegrable _ _).congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx
  exact congrArg (Real.hatBasisFun 0 L N A x * ·) (hatDeriv_eq_on_cell hL B k hx).symm

/-- Cell-wise integrability of `hatDeriv L N A * hatDeriv L N B` on `[x_k, x_{k + 1}]`. -/
theorem intervalIntegrable_hatDeriv_mul_cell {L : ℝ} (hL : 0 < L) {N : ℕ} (_hN : 1 ≤ N)
    (A B k : ℕ) :
    IntervalIntegrable (fun x ↦ hatDeriv L N A x * hatDeriv L N B x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := by
  let cA : ℝ := if A = k + 1 then 1 / (L / N) else if A = k then -(1 / (L / N)) else 0
  let cB : ℝ := if B = k + 1 then 1 / (L / N) else if B = k then -(1 / (L / N)) else 0
  refine intervalIntegrable_const (c := cA * cB).congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_le (Real.uniformMeshNode_mono hL.le N (Nat.le_succ k))] at hx
  exact congrArg₂ (· * ·) (hatDeriv_eq_on_cell hL A k hx).symm
    (hatDeriv_eq_on_cell hL B k hx).symm

/-- Global integrability of `hatBasisFun 0 L N A * hatDeriv L N B` on `[0, L]`. -/
theorem intervalIntegrable_hatBasisFun_mul_hatDeriv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A B : ℕ) :
    IntervalIntegrable (fun x ↦ Real.hatBasisFun 0 L N A x * hatDeriv L N B x) volume 0 L :=
  intervalIntegrable_uniformMesh_of_cells hN fun k _ ↦
    intervalIntegrable_hatBasisFun_mul_hatDeriv_cell hL hN A B k

/-- Global integrability of `hatDeriv L N A * hatDeriv L N B` on `[0, L]`. -/
theorem intervalIntegrable_hatDeriv_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N) (A B : ℕ) :
    IntervalIntegrable (fun x ↦ hatDeriv L N A x * hatDeriv L N B x) volume 0 L :=
  intervalIntegrable_uniformMesh_of_cells hN fun k _ ↦
    intervalIntegrable_hatDeriv_mul_cell hL hN A B k

/-- Exact element-interior mass integral `∫_{x_k}^{x_{k + 1}} N_A(x) N_B(x) dx`. -/
theorem integral_cell_hatBasisFun_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A B k : ℕ) :
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B x =
      if (A = k ∧ B = k) ∨ (A = k + 1 ∧ B = k + 1) then (L / N) / 3
      else if (A = k ∧ B = k + 1) ∨ (A = k + 1 ∧ B = k) then (L / N) / 6
      else 0 := by
  obtain ⟨hh, hle, hdiff⟩ := cell_geom_facts hL hN k
  have hk_ne : k ≠ k + 1 := by omega
  rcases eq_or_ne A (k + 1) with hA1 | hA1
  · rcases eq_or_ne B (k + 1) with hB1 | hB1
    · rw [ite_eq_left (Or.inr ⟨hA1, hB1⟩)]
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans (integral_sub_sq_div hdiff hh)
      rw [uIcc_of_le hle] at hx
      rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
        ite_eq_left hA1, ite_eq_left hB1, sq]
    · rcases eq_or_ne B k with hB0 | hB0
      · rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_left (Or.inr ⟨hA1, hB0⟩)]
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
          (integral_sub_right_mul_sub_div hdiff hh)
        rw [uIcc_of_le hle] at hx
        rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
          ite_eq_left hA1, ite_eq_right hB1, ite_eq_left hB0, mul_comm]
      · rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega)]
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le hle] at hx
        rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
          ite_eq_right hB1, ite_eq_right hB0, mul_zero]
  · rcases eq_or_ne A k with hA0 | hA0
    · rcases eq_or_ne B (k + 1) with hB1 | hB1
      · rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega),
          ite_eq_left (Or.inl ⟨hA0, hB1⟩)]
        refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
          (integral_sub_right_mul_sub_div hdiff hh)
        rw [uIcc_of_le hle] at hx
        rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
          ite_eq_right hA1, ite_eq_left hA0, ite_eq_left hB1]
      · rcases eq_or_ne B k with hB0 | hB0
        · rw [ite_eq_left (Or.inl ⟨hA0, hB0⟩)]
          refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
            (integral_sub_right_sq_div hdiff hh)
          rw [uIcc_of_le hle] at hx
          rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
            ite_eq_right hA1, ite_eq_left hA0, ite_eq_right hB1, ite_eq_left hB0, sq]
        · rw [ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega),
            ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega)]
          refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [uIcc_of_le hle] at hx
          rw [hatBasisFun_eq_on_cell hL hN A k hx, hatBasisFun_eq_on_cell hL hN B k hx,
            ite_eq_right hB1, ite_eq_right hB0, mul_zero]
    · rw [ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega),
        ite_eq_right (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> omega)]
      refine (intervalIntegral.integral_congr fun x hx ↦ ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le hle] at hx
      rw [hatBasisFun_eq_on_cell hL hN A k hx, ite_eq_right hA1, ite_eq_right hA0, zero_mul]

/-- Exact element-interior convection integral `∫_{x_k}^{x_{k + 1}} N_A(x) N_B'(x) dx`. -/
theorem integral_cell_hatBasisFun_mul_hatDeriv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A B k : ℕ) :
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
      if (A = k ∨ A = k + 1) ∧ B = k + 1 then (1 : ℝ) / 2
      else if (A = k ∨ A = k + 1) ∧ B = k then -((1 : ℝ) / 2)
      else 0 := by
  obtain ⟨hh, hle, hdiff⟩ := cell_geom_facts hL hN k
  rcases eq_or_ne A (k + 1) with hA1 | hA1
  · rcases eq_or_ne B (k + 1) with hB1 | hB1
    · rw [ite_eq_left ⟨Or.inr hA1, hB1⟩]
      have hc : ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
          ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            ((x - Real.uniformMeshNode 0 L N k) / (L / N)) * (1 / (L / N)) :=
        intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
          rw [hatBasisFun_eq_on_cell hL hN A k ⟨hx.1.le, hx.2.le⟩, hatDeriv_eq_on_cell hL B k hx,
            ite_eq_left hA1, ite_eq_left hB1]
      rw [hc, intervalIntegral.integral_mul_const, integral_sub_div hdiff hh]
      field_simp [hh.ne']
    · rcases eq_or_ne B k with hB0 | hB0
      · rw [ite_eq_right (fun h ↦ hB1 h.2), ite_eq_left ⟨Or.inr hA1, hB0⟩]
        have hc : ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
            ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
              ((x - Real.uniformMeshNode 0 L N k) / (L / N)) * (-(1 / (L / N))) :=
          intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
            rw [hatBasisFun_eq_on_cell hL hN A k ⟨hx.1.le, hx.2.le⟩,
              hatDeriv_eq_on_cell hL B k hx, ite_eq_left hA1, ite_eq_right hB1, ite_eq_left hB0]
        rw [hc, intervalIntegral.integral_mul_const, integral_sub_div hdiff hh]
        field_simp [hh.ne']
      · rw [ite_eq_right (fun h ↦ hB1 h.2), ite_eq_right (fun h ↦ hB0 h.2)]
        refine (intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_).trans
          intervalIntegral.integral_zero
        rw [hatDeriv_eq_on_cell hL B k hx, ite_eq_right hB1, ite_eq_right hB0, mul_zero]
  · rcases eq_or_ne A k with hA0 | hA0
    · rcases eq_or_ne B (k + 1) with hB1 | hB1
      · rw [ite_eq_left ⟨Or.inl hA0, hB1⟩]
        have hc : ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
            Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
            ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
              ((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N)) * (1 / (L / N)) :=
          intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
            rw [hatBasisFun_eq_on_cell hL hN A k ⟨hx.1.le, hx.2.le⟩,
              hatDeriv_eq_on_cell hL B k hx, ite_eq_right hA1, ite_eq_left hA0, ite_eq_left hB1]
        rw [hc, intervalIntegral.integral_mul_const, integral_sub_right_div hdiff hh]
        field_simp [hh.ne']
      · rcases eq_or_ne B k with hB0 | hB0
        · rw [ite_eq_right (fun h ↦ hB1 h.2), ite_eq_left ⟨Or.inl hA0, hB0⟩]
          have hc : ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
              Real.hatBasisFun 0 L N A x * hatDeriv L N B x =
              ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
                ((Real.uniformMeshNode 0 L N (k + 1) - x) / (L / N)) * (-(1 / (L / N))) :=
            intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ by
              rw [hatBasisFun_eq_on_cell hL hN A k ⟨hx.1.le, hx.2.le⟩,
                hatDeriv_eq_on_cell hL B k hx, ite_eq_right hA1, ite_eq_left hA0,
                ite_eq_right hB1, ite_eq_left hB0]
          rw [hc, intervalIntegral.integral_mul_const, integral_sub_right_div hdiff hh]
          field_simp [hh.ne']
        · rw [ite_eq_right (fun h ↦ hB1 h.2), ite_eq_right (fun h ↦ hB0 h.2)]
          refine (intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_).trans
            intervalIntegral.integral_zero
          rw [hatDeriv_eq_on_cell hL B k hx, ite_eq_right hB1, ite_eq_right hB0, mul_zero]
    · rw [ite_eq_right (by rintro ⟨h | h, _⟩ <;> omega),
        ite_eq_right (by rintro ⟨h | h, _⟩ <;> omega)]
      refine (intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [hatBasisFun_eq_on_cell hL hN A k ⟨hx.1.le, hx.2.le⟩, ite_eq_right hA1,
        ite_eq_right hA0, zero_mul]

/-- Exact element-interior stiffness integral `∫_{x_k}^{x_{k + 1}} N_A'(x) N_B'(x) dx`. -/
theorem integral_cell_hatDeriv_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    (A B k : ℕ) :
    ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
      hatDeriv L N A x * hatDeriv L N B x =
      if (A = k ∧ B = k) ∨ (A = k + 1 ∧ B = k + 1) then 1 / (L / N)
      else if (A = k ∧ B = k + 1) ∨ (A = k + 1 ∧ B = k) then -(1 / (L / N))
      else 0 := by
  obtain ⟨hh, hle, hdiff⟩ := cell_geom_facts hL hN k
  have hcongr :
      ∫ x in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
        hatDeriv L N A x * hatDeriv L N B x =
        ∫ _ in Real.uniformMeshNode 0 L N k..Real.uniformMeshNode 0 L N (k + 1),
          (if A = k + 1 then 1 / (L / N) else if A = k then -(1 / (L / N)) else 0) *
          (if B = k + 1 then 1 / (L / N) else if B = k then -(1 / (L / N)) else 0) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hle fun x hx ↦ ?_
    rw [hatDeriv_eq_on_cell hL A k hx, hatDeriv_eq_on_cell hL B k hx]
  rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hdiff]
  have hk_ne : k ≠ k + 1 := by omega
  rcases eq_or_ne A (k + 1) with hA1 | hA1
  · rcases eq_or_ne B (k + 1) with hB1 | hB1
    · rw [hA1, hB1, ite_eq_left rfl, ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
      field_simp [hh.ne']
    · rcases eq_or_ne B k with hB0 | hB0
      · rw [hA1, hB0, ite_eq_left rfl, ite_eq_right hk_ne, ite_eq_left rfl,
          ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
        field_simp [hh.ne']
      · have hnot1 : ¬ ((A = k ∧ B = k) ∨ (A = k + 1 ∧ B = k + 1)) := by
          rintro (⟨_, h0⟩ | ⟨_, h1⟩)
          · exact hB0 h0
          · exact hB1 h1
        have hnot2 : ¬ ((A = k ∧ B = k + 1) ∨ (A = k + 1 ∧ B = k)) := by
          rintro (⟨_, h1⟩ | ⟨_, h0⟩)
          · exact hB1 h1
          · exact hB0 h0
        rw [ite_eq_right hB1, ite_eq_right hB0, ite_eq_right hnot1, ite_eq_right hnot2]
        ring
  · rcases eq_or_ne A k with hA0 | hA0
    · rcases eq_or_ne B (k + 1) with hB1 | hB1
      · rw [hA0, hB1, ite_eq_right hk_ne, ite_eq_left rfl, ite_eq_left rfl,
          ite_eq_right (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> omega),
          ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
        field_simp [hh.ne']
      · rcases eq_or_ne B k with hB0 | hB0
        · rw [hA0, hB0, ite_eq_right hk_ne, ite_eq_left rfl,
            ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
          field_simp [hh.ne']
        · have hnot1 : ¬ ((A = k ∧ B = k) ∨ (A = k + 1 ∧ B = k + 1)) := by
            rintro (⟨_, h0⟩ | ⟨_, h1⟩)
            · exact hB0 h0
            · exact hB1 h1
          have hnot2 : ¬ ((A = k ∧ B = k + 1) ∨ (A = k + 1 ∧ B = k)) := by
            rintro (⟨_, h1⟩ | ⟨_, h0⟩)
            · exact hB1 h1
            · exact hB0 h0
          rw [ite_eq_right hB1, ite_eq_right hB0, ite_eq_right hnot1, ite_eq_right hnot2]
          ring
    · have hnot1 : ¬ ((A = k ∧ B = k) ∨ (A = k + 1 ∧ B = k + 1)) := by
        rintro (⟨h0, _⟩ | ⟨h1, _⟩)
        · exact hA0 h0
        · exact hA1 h1
      have hnot2 : ¬ ((A = k ∧ B = k + 1) ∨ (A = k + 1 ∧ B = k)) := by
        rintro (⟨h0, _⟩ | ⟨h1, _⟩)
        · exact hA0 h0
        · exact hA1 h1
      rw [ite_eq_right hA1, ite_eq_right hA0, ite_eq_right hnot1, ite_eq_right hnot2]
      ring

private lemma sum_range_interior_pair {N A : ℕ} (hA1 : 1 ≤ A) (hAN : A < N) (f : ℕ → ℝ)
    (hf : ∀ k ∈ Finset.range N, k ≠ A - 1 → k ≠ A → f k = 0) :
    ∑ k ∈ Finset.range N, f k = f (A - 1) + f A := by
  have hm1 : A - 1 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
  have hm2 : A ∈ (Finset.range N).erase (A - 1) :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr hAN⟩
  rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
  have hzero : ∑ k ∈ ((Finset.range N).erase (A - 1)).erase A, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hk
    exact hf k hk.2.2 hk.2.1 hk.1
  rw [hzero, add_zero]

private lemma combine_adj_cell_diagonal_offdiag {A B : ℕ} (hA1 : 1 ≤ A) (d o : ℝ) :
    (if (A = A - 1 ∧ B = A - 1) ∨ (A = A - 1 + 1 ∧ B = A - 1 + 1) then d
     else if (A = A - 1 ∧ B = A - 1 + 1) ∨ (A = A - 1 + 1 ∧ B = A - 1) then o else 0) +
    (if (A = A ∧ B = A) ∨ (A = A + 1 ∧ B = A + 1) then d
     else if (A = A ∧ B = A + 1) ∨ (A = A + 1 ∧ B = A) then o else 0) =
      if B = A then 2 * d
      else if B + 1 = A ∨ A + 1 = B then o
      else 0 := by
  have hAm1 : A - 1 + 1 = A := Nat.sub_add_cancel hA1
  by_cases hBA : B = A
  · rw [ite_eq_left hBA, hBA, ite_eq_left (Or.inr ⟨hAm1.symm, hAm1.symm⟩),
      ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
    ring
  · by_cases hBm : B + 1 = A
    · have hB : B = A - 1 := by omega
      rw [ite_eq_right hBA, ite_eq_left (Or.inl hBm), hB,
        ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
        ite_eq_left (Or.inr ⟨hAm1.symm, rfl⟩),
        ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
        ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega), add_zero]
    · by_cases hBp : A + 1 = B
      · have hB : B = A + 1 := hBp.symm
        rw [ite_eq_right hBA, ite_eq_left (Or.inr hBp), hB,
          ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_right (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> omega),
          ite_eq_left (Or.inl ⟨rfl, rfl⟩), zero_add]
      · have hb1 : B ≠ A - 1 := by omega
        have hb2 : B ≠ A + 1 := by omega
        simp [hBA, hBm, hBp, hb1, hb2, hAm1, show A ≠ A - 1 by omega]

/-- Global mass matrix integral (Eq. `A6`): for interior node `1 ≤ A < N` and any
`B : Fin (N + 1)`, `(N_A, N_B)` equals `(2/3)h` if `B = A`, `(1/6)h` if `B = A ± 1`, and `0`
otherwise. -/
theorem integral_hatBasisFun_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A : ℕ} (hA1 : 1 ≤ A) (hAN : A < N) (B : Fin (N + 1)) :
    ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B.1 x =
      if B.1 = A then 2 / 3 * (L / N)
      else if B.1 + 1 = A ∨ A + 1 = B.1 then 1 / 6 * (L / N)
      else 0 := by
  have hint : ∀ k : ℕ, k < N → IntervalIntegrable
      (fun x ↦ Real.hatBasisFun 0 L N A x * Real.hatBasisFun 0 L N B.1 x) volume
      (Real.uniformMeshNode 0 L N k) (Real.uniformMeshNode 0 L N (k + 1)) := fun k _ ↦
    ((Real.continuous_hatBasisFun 0 L N A).mul
      (Real.continuous_hatBasisFun 0 L N B.1)).intervalIntegrable _ _
  rw [sum_intervalIntegral_uniformMesh_cells hN hint]
  simp_rw [integral_cell_hatBasisFun_mul hL hN A B.1]
  rw [sum_range_interior_pair hA1 hAN _ (fun k _ hk1 hk0 ↦ by
    simp [hk0.symm, show A ≠ k + 1 by omega])]
  rw [combine_adj_cell_diagonal_offdiag hA1 ((L / N) / 3) ((L / N) / 6)]
  split_ifs <;> ring

/-- Global convection matrix integral (Eq. `A7`): for interior node `1 ≤ A < N` and any
`B : Fin (N + 1)`, `(N_A, N_B')` equals `1 / 2` if `B = A + 1`, `-1 / 2` if `B + 1 = A`, and `0`
otherwise. -/
theorem integral_hatBasisFun_mul_hatDeriv {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A : ℕ} (hA1 : 1 ≤ A) (hAN : A < N) (B : Fin (N + 1)) :
    ∫ x in (0 : ℝ)..L, Real.hatBasisFun 0 L N A x * hatDeriv L N B.1 x =
      if B.1 = A + 1 then (1 : ℝ) / 2
      else if B.1 + 1 = A then -((1 : ℝ) / 2)
      else 0 := by
  rw [sum_intervalIntegral_uniformMesh_cells hN fun k _ ↦
    intervalIntegrable_hatBasisFun_mul_hatDeriv_cell hL hN A B.1 k]
  simp_rw [integral_cell_hatBasisFun_mul_hatDeriv hL hN A B.1]
  rw [sum_range_interior_pair hA1 hAN _ (fun k _ hk1 hk0 ↦ by
    simp [hk0.symm, show A ≠ k + 1 by omega])]
  have hAm1 : A - 1 + 1 = A := Nat.sub_add_cancel hA1
  by_cases hBp : B.1 = A + 1
  · simp [hBp, hAm1, show A + 1 ≠ A - 1 by omega]
  · by_cases hBm : B.1 + 1 = A
    · have hB : B.1 = A - 1 := by omega
      simp [hB, hAm1, show A - 1 ≠ A by omega]
    · by_cases hBA : B.1 = A
      · simp [hBA, hAm1, show A ≠ A - 1 by omega]
      · have hb1 : B.1 ≠ A - 1 := by omega
        simp [hBp, hBm, hBA, hb1, hAm1]

/-- Global stiffness matrix integral (Eq. `A8`): for interior node `1 ≤ A < N` and any
`B : Fin (N + 1)`, `(N_A', N_B')` equals `2 / h` if `B = A`, `-(1 / h)` if `B = A ± 1`, and `0`
otherwise. -/
theorem integral_hatDeriv_mul {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 1 ≤ N)
    {A : ℕ} (hA1 : 1 ≤ A) (hAN : A < N) (B : Fin (N + 1)) :
    ∫ x in (0 : ℝ)..L, hatDeriv L N A x * hatDeriv L N B.1 x =
      if B.1 = A then 2 / (L / N)
      else if B.1 + 1 = A ∨ A + 1 = B.1 then -(1 / (L / N))
      else 0 := by
  rw [sum_intervalIntegral_uniformMesh_cells hN fun k _ ↦
    intervalIntegrable_hatDeriv_mul_cell hL hN A B.1 k]
  simp_rw [integral_cell_hatDeriv_mul hL hN A B.1]
  rw [sum_range_interior_pair hA1 hAN _ (fun k _ hk1 hk0 ↦ by
    simp [hk0.symm, show A ≠ k + 1 by omega])]
  rw [combine_adj_cell_diagonal_offdiag hA1 (1 / (L / N)) (-(1 / (L / N)))]
  split_ifs <;> ring

end Integrals

end Papers.arxiv_2305_12038

end
