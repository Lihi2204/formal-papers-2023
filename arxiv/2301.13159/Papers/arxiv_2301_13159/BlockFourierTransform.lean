module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhana Kuncheva and Ognyan Kounchev,
"Spectral properties of the Laplacian of temporal networks following a constant block Jacobi
model", arXiv:2301.13159 (v1), https://arxiv.org/abs/2301.13159. Original paper copyright (c)
2023 Zhana Kuncheva and Ognyan Kounchev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2301_13159.Defs

import PaperLib.FieldTheory.Minpoly.Charpoly
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Block Discrete Fourier Transform and Spectral Decomposition of Periodic Block Jacobi Matrices

Formalizes Section 3.1 of Kuncheva and Kounchev (`arXiv:2301.13159v1`) in
`Papers.arxiv_2301_13159` under standard Lean axioms: three-term cyclic block recurrence
(`\label{ABreduced}`–`\label{ABreducedDETAIL}`), block DFT/inverse DFT (`\label{ABreducedE}`–
`\label{B+coskA}`), unitary block diagonalization, Theorem 1, fiber reflection symmetry (Eq.
12), and repaired odd/even-`T` parity laws.
-/

public section

namespace Papers.arxiv_2301_13159

open Finset Matrix Polynomial

/-! ### 1. Block Recurrence Equivalence and Block Discrete Fourier Transform -/

section BlockRecurrence

private lemma periodicBlockJacobi_mulVec_apply {T : ℕ} [NeZero T] {V R : Type*} [Fintype V]
    [Semiring R] (B C : Matrix V V R) (ψ : Fin T × V → R) (j : Fin T) (u : V) :
    (periodicBlockJacobi T B C *ᵥ ψ) (j, u) =
      (C *ᵥ fun v ↦ ψ (j - 1, v)) u + (B *ᵥ fun v ↦ ψ (j, v)) u +
        (C *ᵥ fun v ↦ ψ (j + 1, v)) u := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]
  simp only [periodicBlockJacobi_apply, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct]
  rw [add_comm _ (∑ x : V, B u x * ψ (j, x)), add_assoc]

/-- Equivalence between `periodicBlockJacobi T B C *ᵥ ψ = lam • ψ` and the `T` periodic three-term
block recurrence equations. -/
theorem periodicBlockJacobi_mulVec_eq_smul_iff {T : ℕ} [NeZero T] {V R : Type*} [Fintype V]
    [Semiring R] (B C : Matrix V V R) (ψ : Fin T × V → R) (lam : R) :
    periodicBlockJacobi T B C *ᵥ ψ = lam • ψ ↔
      ∀ j : Fin T,
        C *ᵥ (fun v ↦ ψ (j - 1, v)) + B *ᵥ (fun v ↦ ψ (j, v)) +
            C *ᵥ (fun v ↦ ψ (j + 1, v)) =
          lam • fun v ↦ ψ (j, v) := by
  rw [funext_iff, Prod.forall]
  refine ⟨fun h j ↦ funext fun u ↦ ?_, fun h j u ↦ ?_⟩
  · simpa only [periodicBlockJacobi_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using h j u
  · simpa only [periodicBlockJacobi_mulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      using congrFun (h j) u

end BlockRecurrence

section BlockDFT

private lemma sum_exp_root_of_unity {T : ℕ} [NeZero T] (r : ℤ) :
    ∑ k : Fin T, Complex.exp (Complex.I * (r : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) =
      if (T : ℤ) ∣ r then (T : ℂ) else 0 := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hT_real : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  let ζ : ℂ := Complex.exp (Complex.I * (r : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)))
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
      Complex.exp (Complex.I * (r : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)))),
    Finset.sum_congr rfl fun (k : ℕ) _ ↦ show
      Complex.exp (Complex.I * (r : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) = ζ ^ k by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring]
  by_cases hdvd : (T : ℤ) ∣ r
  · obtain ⟨q, rfl⟩ := hdvd
    have hζ : ζ = 1 := by
      dsimp [ζ]
      rw [show Complex.I * (((T : ℤ) * q : ℤ) : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)) =
        (q : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hT_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : ζ ≠ 1 := fun h1 ↦ by
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h1
      have him := congrArg Complex.im hq
      rw [show Complex.I * (r : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)) =
          (((r : ℝ) * (2 * Real.pi / (T : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show (q : ℂ) * (2 * Real.pi * Complex.I) =
          (((q : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.mul_I_im, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_re] at him
      have hmulT := congrArg (· * (T : ℝ)) him
      rw [show (r : ℝ) * (2 * Real.pi / (T : ℝ)) * (T : ℝ) = (r : ℝ) * (2 * Real.pi) by
        field_simp [hT_real]] at hmulT
      have heq : (r : ℝ) = (q : ℝ) * (T : ℝ) :=
        mul_right_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) (by linarith)
      exact hdvd ⟨q, Int.cast_injective
        (show (r : ℝ) = (((T : ℤ) * q : ℤ) : ℝ) by push_cast; linarith)⟩
    have hpowT : ζ ^ T = 1 := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul,
        show (T : ℂ) * (Complex.I * (r : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ))) =
          (r : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hT_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζ_ne, hpowT, sub_self, zero_div]

private lemma sum_exp_sub_mul_fin {T : ℕ} [NeZero T] (j p : Fin T) :
    ∑ k : Fin T, Complex.exp (Complex.I * ((j : ℂ) - (p : ℂ)) * (k : ℂ) *
      (2 * Real.pi / (T : ℝ))) = if j = p then (T : ℂ) else 0 := by
  have hdvd : ((T : ℤ) ∣ ((j : ℤ) - (p : ℤ))) ↔ j = p := by
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨0, by simp⟩⟩
    have hT0 : (0 : ℤ) < (T : ℤ) := Int.natCast_pos.mpr (NeZero.pos T)
    have hj := j.isLt; have hp := p.isLt
    have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with _ | _ <;> nlinarith
    subst hq0; exact Fin.ext (by omega)
  have h := sum_exp_root_of_unity (T := T) ((j : ℤ) - (p : ℤ))
  simp only [hdvd] at h
  rw [← h]; exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl

/-- Block Discrete Fourier Transform sending `ψ : Fin T × V → ℂ` to its `k`-th frequency slice. -/
@[expose] noncomputable def blockDFT {V : Type*} (T : ℕ) (ψ : Fin T × V → ℂ) (k : Fin T) :
    V → ℂ :=
  fun u ↦ ∑ j : Fin T,
    Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * ψ (j, u)

/-- Definitional expansion of `blockDFT`. -/
theorem blockDFT_def {V : Type*} (T : ℕ) (ψ : Fin T × V → ℂ) (k : Fin T) :
    blockDFT T ψ k = fun u ↦ ∑ j : Fin T,
      Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * ψ (j, u) := rfl

@[simp, grind =] theorem blockDFT_apply {V : Type*} (T : ℕ) (ψ : Fin T × V → ℂ) (k : Fin T)
    (u : V) :
    blockDFT T ψ k u = ∑ j : Fin T,
      Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * ψ (j, u) := rfl

private lemma exp_phase_add_one {T : ℕ} [NeZero T] (j k : Fin T) :
    Complex.exp (-Complex.I * (((j + 1 : Fin T) : ℕ) : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) =
      Complex.exp (-Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) *
        Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  rcases eq_or_ne T 1 with rfl | hT1
  · have hj0 : j = 0 := Subsingleton.elim _ _; subst hj0; simp [Fin.eq_zero k]
  · have h1val : ((1 : Fin T) : ℕ) = 1 :=
      Fin.val_one' (n := T) ▸ Nat.mod_eq_of_lt (by have := NeZero.pos T; omega)
    by_cases hlt : (j : ℕ) + 1 < T
    · rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      push_cast; rw [← Complex.exp_add]; congr 1; ring
    · have hj : (j : ℕ) + 1 = T := by have := j.isLt; omega
      have hval : ((j + 1 : Fin T) : ℕ) = 0 := by rw [Fin.val_add, h1val, hj, Nat.mod_self]
      rw [hval, Nat.cast_zero, ← Complex.exp_add]
      simp only [mul_zero, zero_mul, Complex.exp_zero]
      rw [show -Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ)) +
          -Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)) =
          ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          have hjC : (j : ℂ) + 1 = (T : ℂ) := by exact_mod_cast hj
          rw [show -Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ)) +
              -Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)) =
            -Complex.I * ((j : ℂ) + 1) * (k : ℂ) * (2 * (Real.pi : ℂ) / (T : ℂ)) by push_cast; ring,
            hjC]; push_cast; field_simp [hT_ne],
        Complex.exp_int_mul_two_pi_mul_I]

/-- One-indexed shift formulation of `blockDFT` corresponding to `ψ (j + 1, u)`. -/
theorem blockDFT_apply_succ_mod {V : Type*} (T : ℕ) [NeZero T] (ψ : Fin T × V → ℂ) (k : Fin T)
    (u : V) :
    blockDFT T ψ k u =
      Complex.exp (-Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) *
        ∑ j : Fin T,
          Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) *
            ψ (j + 1, u) := by
  have hshift := Fintype.sum_equiv (Equiv.addRight (1 : Fin T))
    (fun j : Fin T ↦ Complex.exp (-Complex.I * ((j + 1 : Fin T) : ℂ) * (k : ℂ) *
      (2 * Real.pi / (T : ℝ))) * ψ (j + 1, u))
    (fun j : Fin T ↦ Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) *
      (2 * Real.pi / (T : ℝ))) * ψ (j, u)) (fun _ ↦ rfl)
  rw [blockDFT_apply, ← hshift, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [exp_phase_add_one, mul_assoc]

/-- Inverse Block Discrete Fourier Transform reconstructing `Fin T × V → ℂ` from slices. -/
@[expose] noncomputable def blockInvDFT {V : Type*} (T : ℕ) (φ : Fin T → V → ℂ) :
    Fin T × V → ℂ :=
  fun q ↦ (T : ℂ)⁻¹ *
    ∑ k : Fin T, φ k q.2 * Complex.exp (Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)))

/-- Definitional expansion of `blockInvDFT`. -/
theorem blockInvDFT_def {V : Type*} (T : ℕ) (φ : Fin T → V → ℂ) :
    blockInvDFT T φ = fun q ↦ (T : ℂ)⁻¹ *
      ∑ k : Fin T, φ k q.2 *
        Complex.exp (Complex.I * (q.1 : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) := rfl

@[simp, grind =] theorem blockInvDFT_apply {V : Type*} (T : ℕ) (φ : Fin T → V → ℂ) (j : Fin T)
    (u : V) :
    blockInvDFT T φ (j, u) = (T : ℂ)⁻¹ *
      ∑ k : Fin T, φ k u *
        Complex.exp (Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) := rfl

/-- Fourier inversion for `blockDFT`: `blockInvDFT T (blockDFT T ψ) = ψ` when `[NeZero T]`. -/
@[simp] theorem blockInvDFT_blockDFT {V : Type*} (T : ℕ) [NeZero T] (ψ : Fin T × V → ℂ) :
    blockInvDFT T (blockDFT T ψ) = ψ := by
  ext ⟨j, u⟩
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hexp_mul (p k : Fin T) :
      Complex.exp (-Complex.I * (p : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) * ψ (p, u) *
          Complex.exp (Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) =
        ψ (p, u) * Complex.exp (Complex.I * ((j : ℂ) - (p : ℂ)) * (k : ℂ) *
          (2 * Real.pi / (T : ℝ))) := by
    rw [mul_right_comm, mul_comm _ (ψ (p, u)), mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [blockInvDFT_apply, blockDFT_apply, Finset.sum_mul, hexp_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_sub_mul_fin, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq_of_mem _ _ _ (Finset.mem_univ j), mul_comm (ψ (j, u)),
    inv_mul_cancel_left₀ hT_ne]

/-- Fourier inversion in the frequency domain: `blockDFT T (blockInvDFT T φ) = φ`. -/
@[simp] theorem blockDFT_blockInvDFT {V : Type*} (T : ℕ) [NeZero T] (φ : Fin T → V → ℂ) :
    blockDFT T (blockInvDFT T φ) = φ := by
  ext k u
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
  have hexp_mul (j m : Fin T) :
      Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) *
          ((T : ℂ)⁻¹ * (φ m u *
            Complex.exp (Complex.I * (j : ℂ) * (m : ℂ) * (2 * Real.pi / (T : ℝ))))) =
        (T : ℂ)⁻¹ * φ m u *
          Complex.exp (Complex.I * ((m : ℂ) - (k : ℂ)) * (j : ℂ) *
            (2 * Real.pi / (T : ℝ))) := by
    calc _ = (T : ℂ)⁻¹ * φ m u *
          (Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) *
            Complex.exp (Complex.I * (j : ℂ) * (m : ℂ) * (2 * Real.pi / (T : ℝ)))) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; ring
  simp_rw [blockDFT_apply, blockInvDFT_apply, Finset.mul_sum, hexp_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_exp_sub_mul_fin, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq_of_mem' _ _ _ (Finset.mem_univ k), mul_right_comm, inv_mul_cancel₀ hT_ne,
    one_mul]

private lemma blockDFT_shift_sub_one {V : Type*} {T : ℕ} [NeZero T] (ψ : Fin T × V → ℂ)
    (k : Fin T) :
    blockDFT T (fun q ↦ ψ (q.1 - 1, q.2)) k =
      Complex.exp (-Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) • blockDFT T ψ k := by
  ext u; rw [blockDFT_apply, Pi.smul_apply, smul_eq_mul, blockDFT_apply, Finset.mul_sum]
  rw [← Fintype.sum_equiv (Equiv.addRight (1 : Fin T))
    (fun j : Fin T ↦ Complex.exp (-Complex.I * (((j + 1 : Fin T) : ℕ) : ℂ) * (k : ℂ) *
      (2 * Real.pi / (T : ℝ))) * ψ ((j + 1) - 1, u))
    (fun j : Fin T ↦ Complex.exp (-Complex.I * (j : ℂ) * (k : ℂ) *
      (2 * Real.pi / (T : ℝ))) * ψ (j - 1, u)) (fun _ ↦ rfl)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [add_sub_cancel_right, exp_phase_add_one]; ring

private lemma blockDFT_shift_add_one {V : Type*} {T : ℕ} [NeZero T] (ψ : Fin T × V → ℂ)
    (k : Fin T) :
    blockDFT T (fun q ↦ ψ (q.1 + 1, q.2)) k =
      Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) • blockDFT T ψ k := by
  ext u
  rw [blockDFT_apply, Pi.smul_apply, smul_eq_mul, blockDFT_apply_succ_mod, ← mul_assoc,
    ← Complex.exp_add]
  simp

private lemma exp_neg_I_add_exp_I_eq_two_cos (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * (θ : ℂ)) =
      (2 * Real.cos θ : ℝ) := by
  rw [show -Complex.I * (θ : ℂ) = (-θ : ℝ) * Complex.I by push_cast; ring,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, Complex.exp_mul_I, Complex.exp_mul_I]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_cos]
  ring

private lemma blockDFT_linear_blockMul {T : ℕ} {V : Type*} [Fintype V]
    (M : Matrix V V ℂ) (φ : Fin T → V → ℂ) (k : Fin T) :
    blockDFT T (fun q ↦ (M *ᵥ φ q.1) q.2) k = M *ᵥ blockDFT T (fun q ↦ φ q.1 q.2) k := by
  ext u; simp only [blockDFT_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Intertwining identity between the periodic constant block Jacobi operator and its Fourier
fibers under `blockDFT`. -/
theorem blockDFT_periodicBlockJacobi_map_mulVec {T : ℕ} [NeZero T] {V : Type*} [Fintype V]
    (B C : Matrix V V ℝ) (ψ : Fin T × V → ℂ) (k : Fin T) :
    blockDFT T ((periodicBlockJacobi T B C).map Complex.ofReal *ᵥ ψ) k =
      (jacobiFiber T B C k).map Complex.ofReal *ᵥ blockDFT T ψ k := by
  have hmat : (periodicBlockJacobi T B C).map Complex.ofReal =
      periodicBlockJacobi T (B.map Complex.ofReal) (C.map Complex.ofReal) := by
    ext ⟨t, i⟩ ⟨p, l⟩; simp only [Matrix.map_apply, periodicBlockJacobi_apply]; split_ifs <;> simp
  have hadd :
      blockDFT T ((periodicBlockJacobi T B C).map Complex.ofReal *ᵥ ψ) k =
        blockDFT T (fun q ↦ (C.map Complex.ofReal *ᵥ fun v ↦ ψ (q.1 - 1, v)) q.2) k +
          blockDFT T (fun q ↦ (B.map Complex.ofReal *ᵥ fun v ↦ ψ (q.1, v)) q.2) k +
          blockDFT T (fun q ↦ (C.map Complex.ofReal *ᵥ fun v ↦ ψ (q.1 + 1, v)) q.2) k := by
    ext u; simp only [blockDFT_apply, Pi.add_apply, hmat, periodicBlockJacobi_mulVec_apply, mul_add,
      Finset.sum_add_distrib]
  rw [hadd,
    blockDFT_linear_blockMul (C.map Complex.ofReal) (fun j v ↦ ψ (j - 1, v)) k,
    blockDFT_linear_blockMul (B.map Complex.ofReal) (fun j v ↦ ψ (j, v)) k,
    blockDFT_linear_blockMul (C.map Complex.ofReal) (fun j v ↦ ψ (j + 1, v)) k,
    blockDFT_shift_sub_one ψ k, blockDFT_shift_add_one ψ k, Matrix.mulVec_smul,
    Matrix.mulVec_smul,
    show (jacobiFiber T B C k).map Complex.ofReal = B.map Complex.ofReal +
      ((2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) : ℝ) : ℂ) •
        C.map Complex.ofReal by ext u v; simp [jacobiFiber_apply],
    Matrix.add_mulVec, Matrix.smul_mulVec, add_right_comm, ← add_smul,
    show Complex.exp (-Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) +
        Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ))) =
      (2 * Real.cos ((k : ℝ) * (2 * Real.pi / (T : ℝ))) : ℝ) by
      rw [show -Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ)) =
          -Complex.I * (((k : ℝ) * (2 * Real.pi / (T : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        show Complex.I * (k : ℂ) * (2 * Real.pi / (T : ℝ)) =
          Complex.I * (((k : ℝ) * (2 * Real.pi / (T : ℝ)) : ℝ) : ℂ) by push_cast; ring,
        exp_neg_I_add_exp_I_eq_two_cos], add_comm]

/-- Equivalence between the complex eigenvector equation for `periodicBlockJacobi T B C` and
the fiberwise eigenvector equations under `blockDFT`. -/
theorem periodicBlockJacobi_map_mulVec_eq_smul_iff_blockDFT {T : ℕ} [NeZero T] {V : Type*}
    [Fintype V] (B C : Matrix V V ℝ) (ψ : Fin T × V → ℂ) (lam : ℂ) :
    (periodicBlockJacobi T B C).map Complex.ofReal *ᵥ ψ = lam • ψ ↔
      ∀ k : Fin T, (jacobiFiber T B C k).map Complex.ofReal *ᵥ blockDFT T ψ k =
        lam • blockDFT T ψ k := by
  have hlin (ψ' : Fin T × V → ℂ) (k : Fin T) :
      blockDFT T (lam • ψ') k = lam • blockDFT T ψ' k := by
    ext u; simp only [blockDFT_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ⟨fun h k ↦ by rw [← blockDFT_periodicBlockJacobi_map_mulVec, h, hlin], fun h ↦ ?_⟩
  have hbd :
      blockDFT T ((periodicBlockJacobi T B C).map Complex.ofReal *ᵥ ψ) = blockDFT T (lam • ψ) := by
    ext k u; rw [blockDFT_periodicBlockJacobi_map_mulVec, hlin]; exact congrFun (h k) u
  simpa [blockInvDFT_blockDFT] using congrArg (blockInvDFT T) hbd

/-- The unitary block-Fourier matrix on `Fin T × V`. -/
@[expose] noncomputable def unitaryBlockDFT (T : ℕ) (V : Type*) [DecidableEq V] :
    Matrix (Fin T × V) (Fin T × V) ℂ :=
  Matrix.of fun kq jr ↦
    if kq.2 = jr.2 then
      (Real.sqrt (T : ℝ) : ℂ)⁻¹ *
        Complex.exp (-Complex.I * (jr.1 : ℂ) * (kq.1 : ℂ) * (2 * Real.pi / (T : ℝ)))
    else 0

/-- Definitional expansion of `unitaryBlockDFT`. -/
theorem unitaryBlockDFT_def (T : ℕ) (V : Type*) [DecidableEq V] :
    unitaryBlockDFT T V = Matrix.of fun kq jr ↦
      if kq.2 = jr.2 then
        (Real.sqrt (T : ℝ) : ℂ)⁻¹ *
          Complex.exp (-Complex.I * (jr.1 : ℂ) * (kq.1 : ℂ) * (2 * Real.pi / (T : ℝ)))
      else 0 := rfl

private lemma unitaryBlockDFT_mulVec_apply (T : ℕ) (V : Type*) [Fintype V] [DecidableEq V]
    (ψ : Fin T × V → ℂ) (k : Fin T) (u : V) :
    (unitaryBlockDFT T V *ᵥ ψ) (k, u) = (Real.sqrt (T : ℝ) : ℂ)⁻¹ * blockDFT T ψ k u := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [unitaryBlockDFT_def, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, mul_assoc, ← Finset.mul_sum, blockDFT_apply]

private lemma star_unitaryBlockDFT_entry (T : ℕ) (V : Type*) [DecidableEq V]
    (k j : Fin T) (u v : V) :
    (unitaryBlockDFT T V)ᴴ (j, v) (k, u) =
      if u = v then
        (Real.sqrt (T : ℝ) : ℂ)⁻¹ *
          Complex.exp (Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)))
      else 0 := by
  rw [Matrix.conjTranspose_apply, unitaryBlockDFT_def, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    simp only [↓reduceIte, star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.exp_conj, show (starRingEnd ℂ)
        (-Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ))) =
        Complex.I * (j : ℂ) * (k : ℂ) * (2 * Real.pi / (T : ℝ)) by
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_natCast, map_div₀,
        map_ofNat, Complex.conj_ofReal], mul_comm]
  · simp [huv]

private lemma inv_sqrt_T_mul_inv_sqrt_T {T : ℕ} :
    ((Real.sqrt (T : ℝ) : ℂ)⁻¹) * ((Real.sqrt (T : ℝ) : ℂ)⁻¹) = (T : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (Nat.cast_nonneg T), Complex.ofReal_inv, Complex.ofReal_natCast]

/-- Left unitarity: `(unitaryBlockDFT T V)ᴴ * unitaryBlockDFT T V = 1`. -/
theorem unitaryBlockDFT_conjTranspose_mul (T : ℕ) [NeZero T] (V : Type*) [Fintype V]
    [DecidableEq V] :
    (unitaryBlockDFT T V)ᴴ * unitaryBlockDFT T V = 1 := by
  ext ⟨j, v⟩ ⟨p, w⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum (k : Fin T) :
      ∑ u : V, (unitaryBlockDFT T V)ᴴ (j, v) (k, u) * unitaryBlockDFT T V (k, u) (p, w) =
        if v = w then (T : ℂ)⁻¹ *
          Complex.exp (Complex.I * ((j : ℂ) - (p : ℂ)) * (k : ℂ) *
            (2 * Real.pi / (T : ℝ))) else 0 := by
    rw [Finset.sum_eq_single v
      (fun u _ huv ↦ by
        rw [star_unitaryBlockDFT_entry]
        split_ifs with h
        · exact (huv h).elim
        · exact zero_mul _)
      (fun hv ↦ (hv (Finset.mem_univ v)).elim),
      star_unitaryBlockDFT_entry, unitaryBlockDFT_def, Matrix.of_apply]
    simp only [↓reduceIte]
    by_cases hvw : v = w
    · subst hvw; simp only [↓reduceIte]
      rw [mul_mul_mul_comm, inv_sqrt_T_mul_inv_sqrt_T, ← Complex.exp_add]; congr 2; ring
    · simp [hvw]
  simp_rw [hsum]
  by_cases hvw : v = w
  · subst hvw
    simp only [↓reduceIte, ← Finset.mul_sum, sum_exp_sub_mul_fin]
    have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne T)
    by_cases hjp : j = p
    · subst hjp; simp [inv_mul_cancel₀ hT_ne]
    · simp [hjp, show (j, v) ≠ (p, v) from fun h ↦ hjp (congrArg Prod.fst h)]
  · simp [hvw, show (j, v) ≠ (p, w) from fun h ↦ hvw (congrArg Prod.snd h)]

/-- Right unitarity: `unitaryBlockDFT T V * (unitaryBlockDFT T V)ᴴ = 1`. -/
theorem unitaryBlockDFT_mul_conjTranspose (T : ℕ) [NeZero T] (V : Type*) [Fintype V]
    [DecidableEq V] :
    unitaryBlockDFT T V * (unitaryBlockDFT T V)ᴴ = 1 :=
  mul_eq_one_comm.mp (unitaryBlockDFT_conjTranspose_mul T V)

/-- Exact unitary block-diagonalization of `(periodicBlockJacobi T B C).map Complex.ofReal` by
`unitaryBlockDFT T V`. -/
theorem unitaryBlockDFT_mul_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] (B C : Matrix V V ℝ) :
    unitaryBlockDFT T V * (periodicBlockJacobi T B C).map Complex.ofReal *
        (unitaryBlockDFT T V)ᴴ =
      (Matrix.blockDiagonal fun k : Fin T ↦ (jacobiFiber T B C k).map Complex.ofReal).submatrix
        Prod.swap Prod.swap := by
  have hcol (q : Fin T × V) :
      (unitaryBlockDFT T V * (periodicBlockJacobi T B C).map Complex.ofReal *
          (unitaryBlockDFT T V)ᴴ) *ᵥ Pi.single q 1 =
        ((Matrix.blockDiagonal fun k : Fin T ↦ (jacobiFiber T B C k).map Complex.ofReal).submatrix
          Prod.swap Prod.swap) *ᵥ Pi.single q 1 := by
    rcases q with ⟨m, w⟩; ext ⟨k, u⟩
    let φ : Fin T → V → ℂ := fun p v ↦ if p = m then if v = w then 1 else 0 else 0
    have hsqrt_ne : (Real.sqrt (T : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos T))).ne'
    have hF_eq : ((unitaryBlockDFT T V)ᴴ *ᵥ Pi.single (m, w) (1 : ℂ)) =
        (Real.sqrt (T : ℝ) : ℂ) • blockInvDFT T φ := by
      ext ⟨j, v⟩
      rw [Matrix.mulVec_single_one, Matrix.col_apply, star_unitaryBlockDFT_entry,
        Pi.smul_apply, smul_eq_mul, blockInvDFT_apply,
        Finset.sum_eq_single m (fun p _ hp ↦ by simp [φ, hp])
          (fun hm ↦ (hm (Finset.mem_univ m)).elim),
        show (Real.sqrt (T : ℝ) : ℂ)⁻¹ = (Real.sqrt (T : ℝ) : ℂ) * (T : ℂ)⁻¹ by
          rw [← inv_sqrt_T_mul_inv_sqrt_T, ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul]]
      by_cases hvw : v = w
      · subst hvw; simp only [φ, ↓reduceIte, one_mul]; ring
      · have hwv : w ≠ v := Ne.symm hvw; simp [φ, hvw, hwv]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hF_eq,
      Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
      unitaryBlockDFT_mulVec_apply, blockDFT_periodicBlockJacobi_map_mulVec, blockDFT_blockInvDFT,
      ← mul_assoc, mul_inv_cancel₀ hsqrt_ne, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.submatrix_apply, Prod.swap_prod_mk, Prod.swap_prod_mk,
      Matrix.blockDiagonal_apply]
    by_cases hkm : k = m
    · subst hkm; simp [Matrix.mulVec, dotProduct, φ]
    · have hφk : φ k = 0 := by ext v; simp [φ, hkm]
      simp [hkm, hφk]
  ext ⟨k, u⟩ ⟨m, w⟩
  simpa [Matrix.mulVec_single_one] using congrFun (hcol (m, w)) (k, u)

end BlockDFT

/-! ### 2. Spectrum and Characteristic Polynomial (Theorem 1) -/

section SpectrumAndCharpoly

private lemma charpoly_unitary_conj {Q : Type*} [Fintype Q] [DecidableEq Q]
    (U A : Matrix Q Q ℂ) (hU : U * Uᴴ = 1) :
    (U * A * Uᴴ).charpoly = A.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, mul_eq_one_comm.mp hU, Matrix.one_mul]

/-- Characteristic polynomial factorization for a periodic constant block Jacobi matrix:
`(periodicBlockJacobi T B C).charpoly = ∏ k : Fin T, (jacobiFiber T B C k).charpoly`. -/
theorem charpoly_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V] [DecidableEq V]
    (B C : Matrix V V ℝ) :
    (periodicBlockJacobi T B C).charpoly = ∏ k : Fin T, (jacobiFiber T B C k).charpoly := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  have hmapL : (periodicBlockJacobi T B C).charpoly.map Complex.ofRealHom =
      ((periodicBlockJacobi T B C).map Complex.ofReal).charpoly :=
    (Matrix.charpoly_map (periodicBlockJacobi T B C) Complex.ofRealHom).symm
  rw [hmapL, ← charpoly_unitary_conj (unitaryBlockDFT T V)
      ((periodicBlockJacobi T B C).map Complex.ofReal) (unitaryBlockDFT_mul_conjTranspose T V),
    unitaryBlockDFT_mul_periodicBlockJacobi]
  change (Matrix.reindex (Equiv.prodComm V (Fin T)) (Equiv.prodComm V (Fin T))
    (Matrix.blockDiagonal fun k : Fin T ↦ (jacobiFiber T B C k).map Complex.ofReal)).charpoly = _
  rw [Matrix.charpoly_reindex, Matrix.charpoly_blockDiagonal, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun k _ ↦ Matrix.charpoly_map (jacobiFiber T B C k) Complex.ofRealHom

/-- Complex spectrum decomposition of `(periodicBlockJacobi T B C).map Complex.ofReal` as the union
of the complex spectra of its Fourier fibers. -/
theorem spectrum_complex_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] (B C : Matrix V V ℝ) :
    spectrum ℂ ((periodicBlockJacobi T B C).map Complex.ofReal) =
      ⋃ k : Fin T, spectrum ℂ ((jacobiFiber T B C k).map Complex.ofReal) := by
  ext z
  have hmapL : ((periodicBlockJacobi T B C).map Complex.ofReal).charpoly =
      (periodicBlockJacobi T B C).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (periodicBlockJacobi T B C) Complex.ofRealHom
  have hmapF (k : Fin T) : ((jacobiFiber T B C k).map Complex.ofReal).charpoly =
      (jacobiFiber T B C k).charpoly.map Complex.ofRealHom :=
    Matrix.charpoly_map (jacobiFiber T B C k) Complex.ofRealHom
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, hmapL, charpoly_periodicBlockJacobi,
    Polynomial.map_prod, Polynomial.isRoot_prod]
  simp only [Set.mem_iUnion, Matrix.mem_spectrum_iff_isRoot_charpoly, hmapF, Finset.mem_univ,
    true_and]

/-- Real spectrum decomposition of `periodicBlockJacobi T B C` as the union of the real spectra
of its Fourier fibers. -/
theorem spectrum_real_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] (B C : Matrix V V ℝ) :
    spectrum ℝ (periodicBlockJacobi T B C) = ⋃ k : Fin T, spectrum ℝ (jacobiFiber T B C k) := by
  ext μ
  simp only [Set.mem_iUnion, Matrix.mem_spectrum_iff_isRoot_charpoly,
    charpoly_periodicBlockJacobi, Polynomial.isRoot_prod, Finset.mem_univ, true_and]

/-- Additive decomposition of algebraic multiplicity via `rootMultiplicity` across all Fourier
fibers. -/
theorem rootMultiplicity_charpoly_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] (B C : Matrix V V ℝ) (μ : ℝ) :
    (periodicBlockJacobi T B C).charpoly.rootMultiplicity μ =
      ∑ k : Fin T, (jacobiFiber T B C k).charpoly.rootMultiplicity μ := by
  rw [charpoly_periodicBlockJacobi]
  have hprod_ne : ∀ s : Finset (Fin T), (∏ k ∈ s, (jacobiFiber T B C k).charpoly) ≠ 0 :=
    fun s ↦ Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Matrix.charpoly_monic _).ne_zero
  induction (Finset.univ : Finset (Fin T)) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (hprod_ne s)),
      ih]

private lemma isSymm_periodicBlockJacobi {T : ℕ} [NeZero T] {V R : Type*} [AddCommMonoid R]
    {B C : Matrix V V R} (hB : B.IsSymm) (hC : C.IsSymm) :
    (periodicBlockJacobi T B C).IsSymm := by
  ext ⟨q₁, q₂⟩ ⟨r₁, r₂⟩
  have h1 : (q₁ = r₁) ↔ (r₁ = q₁) := eq_comm
  have h2 : (q₁ = r₁ - 1) ↔ (r₁ = q₁ + 1) :=
    ⟨fun h ↦ by rw [h, sub_add_cancel], fun h ↦ by rw [h, add_sub_cancel_right]⟩
  have h3 : (q₁ = r₁ + 1) ↔ (r₁ = q₁ - 1) :=
    ⟨fun h ↦ by rw [h, add_sub_cancel_right], fun h ↦ by rw [h, sub_add_cancel]⟩
  simp only [Matrix.transpose_apply, periodicBlockJacobi_apply, hB.apply r₂ q₂, hC.apply r₂ q₂,
    h1, h2, h3]
  rw [add_comm (if r₁ = q₁ then _ else _), add_assoc, add_comm]

private lemma isSymm_jacobiFiber {T : ℕ} {V : Type*} {B C : Matrix V V ℝ}
    (hB : B.IsSymm) (hC : C.IsSymm) (k : Fin T) :
    (jacobiFiber T B C k).IsSymm :=
  hB.add (hC.smul _)

private lemma finrank_eigenspace_eq_rootMultiplicity_of_isHermitian {Q : Type*} [Fintype Q]
    [DecidableEq Q] {A : Matrix Q Q ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' A) μ) =
      A.charpoly.rootMultiplicity μ := by
  have hcard := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := Q)) μ
  have heq_eig : (Module.End.eigenspace (Matrix.toLin' A) μ) ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin A) μ :=
    { toFun u := ⟨WithLp.toLp 2 u.1, Module.End.mem_eigenspace_iff.mpr (WithLp.ofLp_injective 2
        (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.toLin'_apply] using
          Module.End.mem_eigenspace_iff.mp u.2))⟩
      invFun w := ⟨w.1.ofLp, by
        rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)⟩
      map_add' _ _ := by ext; rfl
      map_smul' _ _ := by ext; rfl
      left_inv _ := by ext; rfl
      right_inv _ := by ext; rfl }
  rw [heq_eig.finrank_eq, ← hcard, ← Polynomial.count_roots,
    show A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val by
      simpa [RCLike.ofReal_real_eq_id] using hA.roots_charpoly_eq_eigenvalues₀,
    Multiset.count_map, show Multiset.filter (fun x ↦ μ = hA.eigenvalues₀ x) Finset.univ.val =
      (Finset.univ.filter fun x ↦ hA.eigenvalues₀ x = μ).val by
      rw [Finset.filter_val]; exact Multiset.filter_congr fun _ _ ↦ eq_comm,
    Finset.card_def]; rfl

/-- Geometric multiplicity decomposition for real symmetric `B, C`: the dimension of the
`μ`-eigenspace of `periodicBlockJacobi T B C` equals the sum of the dimensions of the
`μ`-eigenspaces of its Fourier fibers. -/
theorem finrank_eigenspace_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] {B C : Matrix V V ℝ} (hB : B.IsSymm) (hC : C.IsSymm) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (periodicBlockJacobi T B C)) μ) =
      ∑ k : Fin T,
        Module.finrank ℝ (Module.End.eigenspace (Matrix.toLin' (jacobiFiber T B C k)) μ) := by
  have hL : (periodicBlockJacobi T B C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_periodicBlockJacobi hB hC)
  have hF (k : Fin T) : (jacobiFiber T B C k).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_jacobiFiber hB hC k)
  rw [finrank_eigenspace_eq_rootMultiplicity_of_isHermitian hL μ,
    rootMultiplicity_charpoly_periodicBlockJacobi]
  exact Finset.sum_congr rfl fun k _ ↦
    (finrank_eigenspace_eq_rootMultiplicity_of_isHermitian (hF k) μ).symm

/-- Multiset equality of eigenvalues (with multiplicities) for real symmetric `B, C`. -/
theorem multiset_eigenvalues_periodicBlockJacobi (T : ℕ) [NeZero T] {V : Type*} [Fintype V]
    [DecidableEq V] {B C : Matrix V V ℝ}
    (hL : (periodicBlockJacobi T B C).IsHermitian)
    (hMk : ∀ k : Fin T, (jacobiFiber T B C k).IsHermitian) :
    Finset.univ.val.map hL.eigenvalues =
      ∑ k : Fin T, Finset.univ.val.map (hMk k).eigenvalues := by
  have hprod_ne : (∏ k : Fin T, (jacobiFiber T B C k).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (Matrix.charpoly_monic _).ne_zero
  simp_rw [show Finset.univ.val.map hL.eigenvalues = (periodicBlockJacobi T B C).charpoly.roots by
      simpa [RCLike.ofReal_real_eq_id] using hL.roots_charpoly_eq_eigenvalues.symm,
    show ∀ k : Fin T, Finset.univ.val.map (hMk k).eigenvalues =
      (jacobiFiber T B C k).charpoly.roots from fun k ↦ by
      simpa [RCLike.ofReal_real_eq_id] using (hMk k).roots_charpoly_eq_eigenvalues.symm]
  rw [charpoly_periodicBlockJacobi, Polynomial.roots_prod _ _ hprod_ne]
  clear hprod_ne
  induction (Finset.univ : Finset (Fin T)) using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.insert_val_of_notMem ha, Multiset.cons_bind, Finset.sum_insert ha, ih]

end SpectrumAndCharpoly

/-! ### 3. Fiber Reflection Symmetry and Multiplicity Parity -/

section FiberSymmetryAndParity

/-- Fiber reflection symmetry (Eq. 12): for `k : Fin T` with `0 < k.val`, the `(T - k)`-th Fourier
fiber equals the `k`-th Fourier fiber. -/
theorem jacobiFiber_sub_eq {T : ℕ} {V : Type*} (B C : Matrix V V ℝ) (k : Fin T)
    (hk : 0 < k.val) :
    jacobiFiber T B C ⟨T - k.val, Nat.sub_lt k.pos hk⟩ = jacobiFiber T B C k := by
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr k.pos).ne'
  rw [jacobiFiber_def, jacobiFiber_def,
    show ((⟨T - k.val, Nat.sub_lt k.pos hk⟩ : Fin T) : ℝ) * (2 * Real.pi / (T : ℝ)) =
      2 * Real.pi - (k : ℝ) * (2 * Real.pi / (T : ℝ)) by
      simp only; rw [Nat.cast_sub k.isLt.le]; field_simp [hT_ne],
    Real.cos_two_pi_sub]

private lemma prod_split_half {T : ℕ} [NeZero T] {V : Type*} [Fintype V] [DecidableEq V]
    (B C : Matrix V V ℝ) (s : Finset (Fin T))
    (hlo : s.filter (fun k : Fin T ↦ 2 * k.val < T) =
      Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T))
    (hhi : s.filter (fun k : Fin T ↦ ¬(2 * k.val < T)) =
      Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ T < 2 * k.val)) :
    (∏ k ∈ s, (jacobiFiber T B C k).charpoly) =
      (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
        (jacobiFiber T B C k).charpoly) ^ 2 := by
  have hpair :
      (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ T < 2 * k.val),
          (jacobiFiber T B C k).charpoly) =
        ∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
          (jacobiFiber T B C k).charpoly :=
    Finset.prod_bij
      (fun k hk ↦ ⟨T - k.val, Nat.sub_lt (NeZero.pos T) (Finset.mem_filter.mp hk).2.1⟩)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by dsimp; omega, by have := (Finset.mem_filter.mp hk).2; dsimp; omega⟩)
      (fun k₁ _ k₂ _ heq ↦ Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega))
      (fun m hm ↦ ⟨⟨T - m.val, Nat.sub_lt (NeZero.pos T) (Finset.mem_filter.mp hm).2.1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by have := (Finset.mem_filter.mp hm).2; dsimp; omega,
          by have := (Finset.mem_filter.mp hm).2; dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
      (fun k hk ↦
        congrArg Matrix.charpoly (jacobiFiber_sub_eq B C k (Finset.mem_filter.mp hk).2.1).symm)
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun k : Fin T ↦ 2 * k.val < T),
    hlo, hhi, hpair, sq]

/-- Sharp characteristic polynomial factorization for odd `T`: the `k = 0` fiber separates from
the squared product of all paired fibers `0 < k.val ∧ 2 * k.val < T`. -/
theorem charpoly_periodicBlockJacobi_of_odd {T : ℕ} [NeZero T] (hT : Odd T) {V : Type*}
    [Fintype V] [DecidableEq V] (B C : Matrix V V ℝ) :
    (periodicBlockJacobi T B C).charpoly =
      (jacobiFiber T B C 0).charpoly *
        (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
          (jacobiFiber T B C k).charpoly) ^ 2 := by
  rw [charpoly_periodicBlockJacobi,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ (jacobiFiber T B C k).charpoly)
      (Finset.mem_univ 0)]
  congr 1
  exact prod_split_half B C (Finset.univ.erase 0)
    (by ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
      and_true, Fin.ext_iff, Fin.val_zero]; omega)
    (by ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
      and_true, Fin.ext_iff, Fin.val_zero]; rcases hT with ⟨m, rfl⟩; omega)

/-- Sharp characteristic polynomial factorization for even `T`: the unpaired `k = 0` and Nyquist
`k = T / 2` fibers separate from the squared product of all paired fibers
`0 < k.val ∧ 2 * k.val < T`. -/
theorem charpoly_periodicBlockJacobi_of_even {T : ℕ} [NeZero T] (hT : Even T) {V : Type*}
    [Fintype V] [DecidableEq V] (B C : Matrix V V ℝ) :
    (periodicBlockJacobi T B C).charpoly =
      (jacobiFiber T B C 0).charpoly *
        (jacobiFiber T B C ⟨T / 2, Nat.div_lt_self (NeZero.pos T) (by omega)⟩).charpoly *
        (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
          (jacobiFiber T B C k).charpoly) ^ 2 := by
  rw [charpoly_periodicBlockJacobi]
  let khalf : Fin T := ⟨T / 2, Nat.div_lt_self (NeZero.pos T) (by omega)⟩
  have hkhalf_ne_zero : khalf ≠ 0 := by
    rcases hT with ⟨m, rfl⟩; have := NeZero.pos (m + m); simp [Fin.ext_iff, khalf]; omega
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ (jacobiFiber T B C k).charpoly)
      (Finset.mem_univ 0),
    ← Finset.mul_prod_erase ((Finset.univ : Finset (Fin T)).erase 0)
      (fun k ↦ (jacobiFiber T B C k).charpoly)
      (Finset.mem_erase.mpr ⟨hkhalf_ne_zero, Finset.mem_univ _⟩), ← mul_assoc]
  congr 1
  exact prod_split_half B C (((Finset.univ : Finset (Fin T)).erase 0).erase khalf)
    (by ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
      and_true, Fin.ext_iff, Fin.val_zero, khalf]; rcases hT with ⟨m, rfl⟩; omega)
    (by ext k; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
      and_true, Fin.ext_iff, Fin.val_zero, khalf]; rcases hT with ⟨m, rfl⟩; omega)

private lemma even_finrank_eigenspace_of_charpoly_eq {T : ℕ} [NeZero T] {V : Type*}
    [Fintype V] [DecidableEq V] {B C : Matrix V V ℝ} (hB : B.IsSymm) (hC : C.IsSymm)
    {p : ℝ[X]} (hp : p ≠ 0) {μ : ℝ} (hμ : ¬p.IsRoot μ)
    (hcp : (periodicBlockJacobi T B C).charpoly = p *
      (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
        (jacobiFiber T B C k).charpoly) ^ 2) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (periodicBlockJacobi T B C)) μ)) := by
  have hL : (periodicBlockJacobi T B C).IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (isSymm_periodicBlockJacobi hB hC)
  have hq : (∏ k ∈ Finset.univ.filter (fun k : Fin T ↦ 0 < k.val ∧ 2 * k.val < T),
      (jacobiFiber T B C k).charpoly) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun (k : Fin T) _ ↦ (Matrix.charpoly_monic _).ne_zero
  rw [finrank_eigenspace_eq_rootMultiplicity_of_isHermitian hL μ, hcp,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hp (pow_ne_zero 2 hq)),
    Polynomial.rootMultiplicity_eq_zero hμ, zero_add, sq,
    Polynomial.rootMultiplicity_mul (mul_ne_zero hq hq), ← two_mul]
  exact even_two_mul _

/-- Repaired multiplicity parity for odd `T`: for real symmetric `B, C`, every `μ` outside the
spectrum of the unpaired `k = 0` fiber has even multiplicity in `periodicBlockJacobi T B C`. -/
theorem even_finrank_eigenspace_periodicBlockJacobi_of_odd {T : ℕ} [NeZero T] (hT : Odd T)
    {V : Type*} [Fintype V] [DecidableEq V] {B C : Matrix V V ℝ} (hB : B.IsSymm)
    (hC : C.IsSymm) {μ : ℝ} (hμ : μ ∉ spectrum ℝ (jacobiFiber T B C 0)) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (periodicBlockJacobi T B C)) μ)) :=
  even_finrank_eigenspace_of_charpoly_eq hB hC (Matrix.charpoly_monic _).ne_zero
    (mt Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ)
    (charpoly_periodicBlockJacobi_of_odd hT B C)

/-- Repaired multiplicity parity for even `T`: for real symmetric `B, C`, every `μ` outside the
spectra of the unpaired `k = 0` and Nyquist `k = T / 2` fibers has even multiplicity in
`periodicBlockJacobi T B C`. -/
theorem even_finrank_eigenspace_periodicBlockJacobi_of_even {T : ℕ} [NeZero T] (hT : Even T)
    {V : Type*} [Fintype V] [DecidableEq V] {B C : Matrix V V ℝ} (hB : B.IsSymm)
    (hC : C.IsSymm) {μ : ℝ} (hμ0 : μ ∉ spectrum ℝ (jacobiFiber T B C 0))
    (hμh : μ ∉ spectrum ℝ (jacobiFiber T B C ⟨T / 2, Nat.div_lt_self (NeZero.pos T) (by omega)⟩)) :
    Even (Module.finrank ℝ
      (Module.End.eigenspace (Matrix.toLin' (periodicBlockJacobi T B C)) μ)) :=
  even_finrank_eigenspace_of_charpoly_eq hB hC
    (mul_ne_zero (Matrix.charpoly_monic _).ne_zero (Matrix.charpoly_monic _).ne_zero)
    (fun hroot ↦ (mul_eq_zero.mp (by simpa [Polynomial.IsRoot] using hroot)).elim
      (mt Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ0)
      (mt Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμh))
    (charpoly_periodicBlockJacobi_of_even hT B C)

end FiberSymmetryAndParity

end Papers.arxiv_2301_13159
